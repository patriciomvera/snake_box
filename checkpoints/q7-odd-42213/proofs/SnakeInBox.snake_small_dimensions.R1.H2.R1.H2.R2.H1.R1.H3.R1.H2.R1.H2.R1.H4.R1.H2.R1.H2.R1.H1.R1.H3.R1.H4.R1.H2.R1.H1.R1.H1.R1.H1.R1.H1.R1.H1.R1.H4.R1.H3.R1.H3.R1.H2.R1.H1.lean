import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2690463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436374118) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 647245) (lf 1941739)) (node (node (lf 684626317392527492) (lf 125358553464916) (lf 684626317392527492) (lf 684626317392527492)) (lf 62125695672361) (lf 132505178595473) (lf 1007715)) (node (lf 10268893331) (lf 8254890043) (lf 6376087635) (lf 141303352131776)) (node (lf 417827) (lf 106115691421857) (lf 123710025212065) (lf 3178861))) (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 44533509398537) (lf 15772418144) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766697) (lf 14430150867) (lf 1728691)) (node (lf 972865490711134356) (lf 68723570860085) (lf 68725987057741) (lf 3277083)) (node (lf 88255274414894044026257412) (lf 811075) (lf 6913040483) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 131953475846196) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 6376005711) (lf 62129856897071)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 990910679573217476) (lf 68727732019293)) (node (lf 12684796045) (lf 12953559221) (lf 16980386013) (lf 3211569)) (node (lf 56627600613383) (lf 125907840311429) (lf 1062977070778040516) (lf 12080840756))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 16040714383) (lf 62129856716849)) (node (lf 14295408787) (lf 270245118056103956) (lf 8191327264458147414166) (lf 1153060609606779068)) (node (lf 6509830161) (lf 516155) (lf 778331) (lf 3244363)) (node (lf 22542605918217) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 12080930868)))) (node (node (node (node (lf 155655) (lf 1925283) (lf 155655) (lf 155655)) (lf 385069) (lf 1695949) (lf 1941613)) (node (node (lf 13758505101) (lf 131955623329876) (lf 13758505101) (lf 13758505101)) (lf 35737416572945) (lf 132506252353681) (lf 811059)) (node (lf 14429659287) (lf 4501284810151336230938) (lf 14832853147) (lf 3227907)) (node (lf 1466531) (lf 141300197744801) (lf 123709890961617) (lf 3211631))) (node (node (node (lf 2483101701) (lf 131952670539816) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 7315628109) (lf 139104396091597)) (node (node (lf 7674566190327676371080) (lf 15301697636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 14430134419) (lf 2023639)) (node (lf 1269787) (lf 68723570810925) (lf 12839492372788973043788) (lf 3309861)) (node (lf 99517145063557) (lf 1859779) (lf 1876069) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 116561118134336) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 5302181903) (lf 7449927727)) (node (lf 14161207443) (lf 12148170899) (lf 990910679573102740) (lf 68727664771132)) (node (lf 990895282853200020) (lf 16980123837) (lf 16980353229) (lf 3178813)) (node (lf 11745435815) (lf 1026932878448541828) (lf 1062977070777794724) (lf 14228324436))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 62128917192783) (lf 62129655382064)) (node (lf 14295441557) (lf 99517749035156) (lf 9076798001593970114710) (lf 7449862207)) (node (lf 12953329817) (lf 105565935583406) (lf 123710025195735) (lf 3178833)) (node (lf 22542538801160) (lf 127008023044231) (lf 132506789404901) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (lf 876591) (lf 1695939) (lf 68727060930637)) (node (node (lf 918828891648401540) (lf 126458199326806) (lf 918828891648401540) (lf 918828891648401540)) (lf 91880723694654925561987088) (lf 1728595) (lf 2023651)) (node (lf 119307280507029) (lf 12819325083) (lf 16846119067) (lf 3350935)) (node (lf 55528357437477) (lf 1153027620231151776) (lf 141302345441441) (lf 3342703))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 14832738501) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 51132995625029) (lf 8389615675)) (node (lf 14698373275) (lf 11658900734477227950124) (lf 139103053766869) (lf 3309863)) (node (lf 125906229502117) (lf 6778691653) (lf 59380406698020) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 126456722931776) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 14027448519) (lf 132507192058031)) (node (lf 46732801122323) (lf 1482805) (lf 51682885648454) (lf 141304224768221)) (node (lf 6375612443) (lf 16980091053) (lf 6510338139) (lf 3350935)) (node (lf 15503532199) (lf 6912860231) (lf 60480052543526) (lf 15436284006))) (node (node (node (lf 9740061023700435124228) (lf 1597547) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416622121) (lf 62128917192781) (lf 141303419314353)) (node (lf 12147925125) (lf 16577257623) (lf 123709622493337) (lf 7382745150)) (node (lf 15101075617) (lf 35738356162593) (lf 1843297) (lf 3195229)) (node (lf 128104447402149) (lf 5436399685) (lf 128108541542568) (lf 14228414548)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 1925339) (lf 68726792429613)) (node (node (lf 113261375774854) (lf 138552827412566) (lf 113261375774854) (lf 113261375774854)) (lf 132503030849705) (lf 6107619411) (lf 2056403)) (node (lf 119307280490633) (lf 9224227824150620029082) (lf 68725987057755) (lf 3227925)) (node (lf 55528894341157) (lf 1597507) (lf 9445746397716005126304) (lf 10201726992))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 5570207763) (lf 16107044971) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 50583239802948) (lf 16980598971)) (node (lf 12684845197) (lf 12685107381) (lf 139103322218709) (lf 3244331)) (node (lf 8412490009117514285188) (lf 55531042021381) (lf 130307766132933) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 14966972615) (lf 1076488969238724782)) (node (lf 10268876947) (lf 33538661720085) (lf 119311441748167) (lf 141304224653501)) (node (lf 423372451980984334) (lf 4362592315) (lf 6510338127) (lf 3227975)) (node (lf 15503515783) (lf 6912794631) (lf 135805324288167) (lf 16912679036))) (node (node (node (lf 84122371432581) (lf 16912449603) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446959) (lf 62128917192721) (lf 8892402629997261095088)) (node (lf 7822230218758660702340) (lf 135251876954262) (lf 1794139) (lf 141303419248833)) (node (lf 123708011454609) (lf 292768064666468384) (lf 53332622934048) (lf 3162467)) (node (lf 97318121808009) (lf 5369282628) (lf 893035) (lf 15033720928))))) (node (node (node (node (node (lf 155653) (lf 876579) (lf 155653) (lf 155653)) (lf 1044928033423917192) (lf 745551) (lf 1958123)) (node (node (lf 756683911430455428) (lf 126458065109076) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416605713) (lf 132506252353741) (lf 1007699)) (node (lf 118207768879251) (lf 4228341811) (lf 4501428942933745877018) (lf 3162371)) (node (lf 811043) (lf 141300197744829) (lf 123710025179345) (lf 3244397))) (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 7315529805) (lf 139104396091621)) (node (node (lf 97316510998665) (lf 131956428636256) (lf 97316510998665) (lf 97316510998665)) (lf 97318390276241) (lf 14698586323) (lf 1126035161941164210)) (node (lf 972861642219094152) (lf 35738221977645) (lf 68725718556749) (lf 3326235)) (node (lf 99517413531813) (lf 1614019) (lf 106993846205060452603936802) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 7449747535) (lf 7584211023)) (node (lf 12013707411) (lf 11289668610479358230546) (lf 990910679573217428) (lf 68726792364093)) (node (lf 14832279693) (lf 139101174472885) (lf 139103053717709) (lf 3260721)) (node (lf 56628003266567) (lf 125908377182341) (lf 1062977070778040484) (lf 12886147136))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 1712209) (lf 62129789829200)) (node (lf 117110136283283) (lf 32988905898004) (lf 9076798002144061571222) (lf 1139548160517701820)) (node (lf 6510092321) (lf 516143) (lf 6376054863) (lf 3260747)) (node (lf 26940786663433) (lf 127008023109831) (lf 9076843046387410583718) (lf 12885426211)))) (node (node (node (node (lf 548871) (lf 16107044899) (lf 548871) (lf 548871)) (lf 368675) (lf 1679555) (lf 68727060930661)) (node (node (lf 112711552868493) (lf 138552693194836) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 1080987069898670284) (lf 679987)) (node (lf 14429642899) (lf 12819341499) (lf 16846151899) (lf 3252619)) (node (lf 1859747) (lf 106115557105825) (lf 141302345474265) (lf 3244399))) (node (node (node (lf 4630585349) (lf 138549740404776) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 14027432133) (lf 139104396091565)) (node (node (lf 7674638247921714299016) (lf 15772450916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 14698569875) (lf 2056315)) (node (lf 1270064576834265106) (lf 11658630518499585720364) (lf 123709890978005) (lf 3326245)) (node (lf 125906229469349) (lf 1613893) (lf 59930162520101) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 117660629778496) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 7449862223) (lf 7449731119)) (node (lf 14161240211) (lf 1532083) (lf 1761367) (lf 563017030879117372)) (node (lf 990895282853200012) (lf 12685058221) (lf 9298167940976811344076) (lf 3195197)) (node (lf 96218610196615) (lf 1026937276495052932) (lf 1892455) (lf 14362542166))) (node (node (node (lf 2751537159) (lf 15435874371) (lf 2751537159) (lf 2751537159)) (lf 16040452239) (lf 53331750412305) (lf 132507192107217)) (node (lf 99516071190661) (lf 846776247694688404) (lf 123709622509781) (lf 8188182622)) (node (lf 15100813465) (lf 1581121) (lf 123710025162959) (lf 3211601)) (node (lf 26391030841352) (lf 963883583311200390) (lf 128108608659625) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 483363) (lf 1794255) (lf 68727060930605)) (node (node (lf 1171471) (lf 14362173526) (lf 1171471) (lf 1171471)) (lf 91882494582086001678942224) (lf 5839167571) (lf 2023635)) (node (lf 88520954929289) (lf 16845889723) (lf 9224371956933029675162) (lf 3211529)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3252619))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 15906480325) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 51132995624981) (lf 1007707)) (node (lf 119859250946194) (lf 106115557187765) (lf 14832853205) (lf 3326247)) (node (lf 125905692565637) (lf 5704818693) (lf 55531914428452) (lf 9664552976))) (node (node (node (lf 4764917767) (lf 12885778496) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 14966989007) (lf 132507191861423)) (node (lf 46732801122309) (lf 33538661834789) (lf 51682885648406) (lf 141304224768189)) (node (lf 4228128791) (lf 9298023808194401697964) (lf 6510338139) (lf 3227973)) (node (lf 11745419399) (lf 5302181895) (lf 56631426072614) (lf 1245291))) (node (node (node (lf 84122371432583) (lf 1925315) (lf 84122371432583) (lf 84122371432583)) (lf 26941189333009) (lf 7584096337) (lf 132506789224625)) (node (lf 14295408773) (lf 104465551376534) (lf 123159866687700) (lf 141304224686305)) (node (lf 106113677861009) (lf 35738221944865) (lf 53332690051153) (lf 3277149)) (node (lf 97318121824393) (lf 4765294601) (lf 131957033582760) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 1053962173398220994) (lf 68726792233005)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 5839151123) (lf 2056371)) (node (lf 119307817394313) (lf 1548349) (lf 68725718605909) (lf 3277077)) (node (lf 55528894275589) (lf 565315) (lf 9445746397715736690848) (lf 9663963152))) (node (node (node (lf 10000375941) (lf 126455917625396) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 1812127763) (lf 16108052592) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320592) (lf 50583239802900) (lf 16846119099)) (node (lf 14832328845) (lf 139100906021045) (lf 15101305045) (lf 3309867)) (node (lf 8412526040113556504708) (lf 97926681115943859833552900) (lf 130307766132901) (lf 1245219))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 16040714439) (lf 1974385)) (node (lf 99516071190675) (lf 32988906012708) (lf 122610110881991) (lf 139104127525053)) (node (lf 423372451980951566) (lf 4362592303) (lf 6510338127) (lf 3342663)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 128108608413863) (lf 11274616867))) (node (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688721) (lf 101553901350691461298487312) (lf 9445818464107209818288)) (node (lf 1237015) (lf 135252682260630) (lf 6376104027) (lf 141304157569248)) (node (lf 1335331) (lf 35738289045536) (lf 53332622835744) (lf 3228003)) (node (lf 128104984289417) (lf 4698177544) (lf 909419) (lf 15301640227))))) (node (node (node (node (node (lf 286725) (lf 1925155) (lf 286725) (lf 286725)) (lf 1044931881915957384) (lf 876635) (lf 1925347)) (node (node (lf 9731940485) (lf 14227955796) (lf 9731940485) (lf 9731940485)) (lf 62126769446957) (lf 123709085556881) (lf 1007667)) (node (lf 10268893319) (lf 4228341787) (lf 14967087323) (lf 3187075)) (node (lf 1351843) (lf 106115691323553) (lf 141302345490649) (lf 3309933))) (node (node (node (lf 1089541) (lf 11275165736) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 6241755205) (lf 132507057823949)) (node (node (lf 114910844559497) (lf 138553498501216) (lf 114910844559497) (lf 114910844559497)) (lf 132503030833321) (lf 14295916691) (lf 16577781975)) (node (lf 972865490711134344) (lf 68723839311925) (lf 12839366271999406669900) (lf 3178789)) (node (lf 95119098552453) (lf 1630403) (lf 15504023779) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 6375989319) (lf 7584210991)) (node (lf 14161191059) (lf 1482931) (lf 972894631594852500) (lf 68727664902236)) (node (lf 846764701211852940) (lf 12953559213) (lf 14832804045) (lf 3326257)) (node (lf 10846892702916925472774) (lf 1026937276964839618) (lf 1044961022799544484) (lf 1245251))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 6510223439) (lf 62129789829168)) (node (lf 10268876933) (lf 103366241173668) (lf 9076770979996205891734) (lf 1153060608667254972)) (node (lf 53330676293649) (lf 12953575611) (lf 778327) (lf 3293515)) (node (lf 26940786647049) (lf 118211393151111) (lf 9076870068535266164902) (lf 12886237248)))) (node (node (node (node (lf 286739) (lf 16107462768) (lf 286739) (lf 286739)) (lf 483373) (lf 1794253) (lf 62129722662989)) (node (node (lf 11610988677) (lf 123159664394326) (lf 11610988677) (lf 11610988677)) (lf 62125695639569) (lf 1008921229322190992) (lf 67076786634802)) (node (lf 14429642887) (lf 12685107355) (lf 14967070875) (lf 3293443)) (node (lf 1351717) (lf 869299194305052832) (lf 141302345474257) (lf 3285391))) (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 14832771277) (lf 139104127590605)) (node (node (lf 7674638256168252850316) (lf 131956697071716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 8043744303020015894674) (lf 1024123)) (node (lf 12550627475) (lf 11658900736126696767540) (lf 139103322218715) (lf 3211559)) (node (lf 125905424130181) (lf 5704884293) (lf 59930162274341) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 123158187999296) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 7449731087) (lf 110620845065368920025317422)) (node (lf 7748434236364146507923) (lf 1466515) (lf 47834326425623) (lf 68726725247036)) (node (lf 990895282853150860) (lf 139100905971885) (lf 1826911) (lf 3244349)) (node (lf 127005338443943) (lf 1630279) (lf 61029808136231) (lf 15033630816))) (node (node (node (lf 2751537157) (lf 15436636262) (lf 2751537157) (lf 2751537157)) (lf 8781505959783715618958) (lf 6510223437) (lf 141303419363537)) (node (lf 117108257235077) (lf 103366241058964) (lf 119311441764505) (lf 8188182590)) (node (lf 12953329809) (lf 35738356260913) (lf 123160269373646) (lf 3277139)) (node (lf 26391030824968) (lf 1035941177349128326) (lf 132506789404841) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 1925327) (lf 62129722466349)) (node (node (lf 113809185431687) (lf 15772336214) (lf 113809185431687) (lf 113809185431687)) (lf 91882494649641645491191824) (lf 6107603027) (lf 2023603)) (node (lf 119307280507017) (lf 12550824091) (lf 1810525) (lf 3293449)) (node (lf 55528894308389) (lf 1153027620231053472) (lf 8302034753247350751392) (lf 3187075))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 46734814781461) (lf 1007675)) (node (lf 12684894363) (lf 12953559227) (lf 16980353243) (lf 3162411)) (node (lf 125906229436549) (lf 6778560517) (lf 486444291670442020) (lf 15771762704))) (node (node (node (lf 4765048839) (lf 15772155968) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 16040730831) (lf 131407143362735)) (node (lf 1243022085866012676) (lf 33538661834773) (lf 47834259308566) (lf 139105067180253)) (node (lf 6375612439) (lf 1564735) (lf 6510338135) (lf 3293509)) (node (lf 15503581351) (lf 6912925767) (lf 60480052314150) (lf 1925272))) (node (node (node (lf 92918464454791) (lf 16107044931) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 6510223377) (lf 9445818464107210014928)) (node (lf 14295670933) (lf 135252682358950) (lf 123159866687640) (lf 141304224686273)) (node (lf 123705863905425) (lf 35738289143856) (lf 53332690051105) (lf 3342685)) (node (lf 128104984289447) (lf 5436399625) (lf 131957033566376) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 44533509398543) (lf 126458870415456) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607919) (lf 6107586579) (lf 1859795)) (node (lf 720660063086346376) (lf 35738222026805) (lf 53332555767885) (lf 3293461)) (node (lf 88253503491431971867082756) (lf 581699) (lf 9445746396616225063072) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 1695823) (lf 7584211047)) (node (node (lf 3422740499) (lf 16912449643) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 46734747664404) (lf 1135045110511911098)) (node (lf 10805747853) (lf 16980091067) (lf 139103322218701) (lf 3326251)) (node (lf 1368103) (lf 125908377247941) (lf 128108474179749) (lf 1335448))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 16040845519) (lf 62129856946257)) (node (lf 117108257235091) (lf 32988906012692) (lf 122609976533143) (lf 1153060609606910172)) (node (lf 1318945) (lf 4362592303) (lf 794719) (lf 3162443)) (node (lf 1384489) (lf 47834057990151) (lf 9076870068535266394310) (lf 11275624488))) (node (node (node (lf 92919001325701) (lf 117661971955796) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605737) (lf 132506252353743) (lf 9445818464106941382832)) (node (lf 5838659603) (lf 1107989973884518550) (lf 6241869907) (lf 141304157569216)) (node (lf 303139) (lf 35738154827808) (lf 53332488618016) (lf 3309923)) (node (lf 792726454291169416) (lf 5369282568) (lf 876643) (lf 15302156388))))) (node (node (node (node (node (lf 548869) (lf 1335403) (lf 548869) (lf 548869)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 11611021453) (lf 15772319828) (lf 11611021453) (lf 11611021453)) (lf 62125695672337) (lf 132505178579089) (lf 811091)) (node (lf 118207768879239) (lf 8254906427) (lf 16846135515) (lf 3195139)) (node (lf 1368227) (lf 141300197744817) (lf 141302345490593) (lf 3342701))) (node (node (node (lf 1409359877) (lf 15771959336) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 7315497029) (lf 132507057823917)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 14698602707) (lf 2023655)) (node (lf 972865490711117960) (lf 68723839311917) (lf 12839492374438441861196) (lf 3195173)) (node (lf 125905692598437) (lf 1728707) (lf 8634112179769926238370) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 7449731143) (lf 7449927759)) (node (lf 10403111059) (lf 12550840499) (lf 990909030104334484) (lf 68727664902204)) (node (lf 990879889287708812) (lf 139101174472877) (lf 16980353237) (lf 3227955)) (node (lf 10847144907794593103878) (lf 954875284410613892) (lf 1062975421309026468) (lf 1597592))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226767) (lf 7583965263) (lf 62129789599792)) (node (lf 12147957909) (lf 103366241173652) (lf 9076798002144061472918) (lf 8255299647)) (node (lf 10805780625) (lf 12953575599) (lf 778319) (lf 3342667)) (node (lf 26391030841380) (lf 127007486173319) (lf 9076870067985174806694) (lf 548899)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449571) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385059) (lf 1925325) (lf 62129722662957)) (node (node (lf 13758472325) (lf 125358687682646) (lf 13758472325) (lf 13758472325)) (lf 62126769446929) (lf 1080978823360118928) (lf 2056439)) (node (lf 963853893275631750) (lf 16845873339) (lf 14698569883) (lf 3326211)) (node (lf 29140078370853) (lf 1153027620231151792) (lf 123709890896033) (lf 3309935))) (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 15906513101) (lf 139104127590573)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 1744981) (lf 8389615707)) (node (lf 14698111123) (lf 11658900736126696767532) (lf 15101305051) (lf 3227943)) (node (lf 99517413499013) (lf 6778626117) (lf 59380406698052) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 125357211287616) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 4058707078566841466894) (lf 132507192058063)) (node (lf 1220629) (lf 12550824083) (lf 52232641372183) (lf 141304224768237)) (node (lf 4228128795) (lf 16980091061) (lf 53332690034775) (lf 3326269)) (node (lf 11342766215) (lf 5839118407) (lf 60480052543558) (lf 15302066276))) (node (node (node (lf 2751602697) (lf 1925187) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 7583965261) (lf 141303419314385)) (node (lf 117110136316053) (lf 12819259559) (lf 123709622509721) (lf 8188051518)) (node (lf 15100813457) (lf 35738356260897) (lf 122610177982670) (lf 3178845)) (node (lf 97318121824421) (lf 1035945575395639430) (lf 132506789388457) (lf 14227767331)))) (node (node (node (node (lf 1597573) (lf 11274838056) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 1794243) (lf 68726792429645)) (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 5704933395) (lf 2056419)) (node (lf 119307817394325) (lf 16845856923) (lf 53332555817045) (lf 3178773)) (node (lf 55528088969221) (lf 1153027620096835744) (lf 9445746397716005191840) (lf 3219847))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 3422724115) (lf 138553901154406) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320616) (lf 51132995510293) (lf 16980599003)) (node (lf 14832378011) (lf 139101174472891) (lf 123709890928845) (lf 3195179)) (node (lf 6641602578041397330052) (lf 55531042086981) (lf 59380406452260) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 14027448463) (lf 1080995317913600174)) (node (lf 1243039678052057092) (lf 29140480991253) (lf 51682885550102) (lf 139105067180221)) (node (lf 4228079639) (lf 4362592315) (lf 6510338135) (lf 3211591)) (node (lf 127005338427527) (lf 5839052807) (lf 131407277777063) (lf 16107372656))) (node (node (node (lf 92919001325703) (lf 16107724912) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622097) (lf 7583965201) (lf 9445818464107210014896)) (node (lf 117110136283269) (lf 135252682358934) (lf 123159866671256) (lf 141304224555201)) (node (lf 123708011454617) (lf 35738289143840) (lf 53332622934096) (lf 3318163)) (node (lf 128104447402121) (lf 5436383241) (lf 1925227) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 44532435656713) (lf 15033262176) (lf 44532435656713) (lf 44532435656713)) (lf 132503030849681) (lf 102157552558725185994768402) (lf 1859763)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 68725987057749) (lf 3326229)) (node (lf 88255274378863047984037892) (lf 680003) (lf 1859683) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 5436465223) (lf 62129856897103)) (node (node (lf 3025491222364862709779) (lf 16913358972) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959857203) (lf 50583239688212) (lf 2072701)) (node (lf 12684894357) (lf 106115557138605) (lf 15101305037) (lf 3178801)) (node (lf 56628003282983) (lf 117111747289221) (lf 130307497435301) (lf 11275534376))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 14966972559) (lf 62129856946225)) (node (lf 12147925139) (lf 29140413874196) (lf 9076798002144061571270) (lf 1153060609606910140)) (node (lf 4362346513) (lf 532543) (lf 6376087639) (lf 3195211)) (node (lf 26940786663461) (lf 56630687883271) (lf 9076870068535266394278) (lf 12080021539))) (node (node (node (lf 92919001391241) (lf 123159530176596) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 123709085573265) (lf 9445818463007429755056)) (node (lf 5838659591) (lf 4228358203) (lf 8255152219) (lf 141304157438144)) (node (lf 319523) (lf 106115691421873) (lf 141302345490653) (lf 3342691)) (node (lf 1044931881915957412) (lf 5369266184) (lf 1007723) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b8a461c3d509a1 0x1a5417d48c58a8e 0xd2c17642f385e6 0xbda0d7c0f1035e) (w 0x1ab437742fb858a 0x232624984d2918f 0x232e36286830971 0x4ca466c6830ddd)) (q (w 0x10d404848cf843e 0x234e2ab84d691a3 0xe3246ac34105cd 0x1a7c2ef48d783e6) (w 0x18f437648d98d2a 0x188c02183c891b7 0x1adc36e84c10986 0xc3409948dd8946))) (q (q (w 0x134a46fc147029a 0x1a6426148e18d16 0x1ab436448e38dba 0x138434984e691cb) (w 0x210c311883889c3 0x188c44044e79082 0x1b72473c8891116 0x16842e748e98d1e)) (q (w 0x23b607784c291d7 0x16ca477c7970ebd 0x188c2e048f18d0e 0x23d635686ea91e7) (w 0x134447bc6830dd5 0x23ee35686ec91f3 0x68c0d588ab044d 0x1a5417348fd830a)))) (q (q (q (w 0x2406073811c91ff 0x472481c2a1044d 0x1824371490582d2 0x1a042d949078a2a) (w 0x242e31186e49213 0x101c39d87770ec9 0x73c17c490d842a 0x38c16482e6921f)) (q (w 0x112422688f89223 0x11361aa82f68893 0x1cf2489c31b0dc1 0x49239ec2150e22) (w 0x1284261491582d2 0x246616682f6922f 0x1b8248dc6890b65 0x1ae4113491d869e))) (q (q (w 0x24862aa857a923f 0x248e07380e91065 0x130a492c63d0de1 0xb1417349278a8e) (w 0x24ae11b82269253 0xb9a496c6a70bc9 0x24c607a892f869e 0x24ba499c1c905e5)) (q (w 0x24d607a892f858a 0x1f6249bc2bd05bd 0x5dc41649398a3e 0x5dc425493b906e) (w 0x5a4426493d911a 0x161c370493f82d6 0x6140c382028b0f 0x250e30486e49283))))) (q (q (q (q (w 0x1bba4a2c16b0249 0x188c33a49478d66 0x1a4c35082f89293 0x253634286ee9297) (w 0x164a4a7c6b70a25 0x1a2c25e49518a7a 0x1cee39d821492a7 0x106a4aac5411239)) (q (w 0x167422c85050862 0x4bc28949578b36 0x1aa417c45138956 0x256e0c3818912b3) (w 0x25760b48349072d 0x18244afc6ad0d8d 0x258e072812692c3 0x13424b2c6bb0d45))) (q (q (w 0x58c2bc49678aaa 0x1e224b5c55512d3 0x1934477c40711de 0x25be0c681e692db) (w 0x58c4b8c35f06f5 0x25d6037879892e7 0x1ce44bbc7930e11 0xd341134979801e)) (q (w 0xd7c463497b8676 0x3c4bb876092fb 0x14842bb4977880e 0x260634085b092ff) (w 0xde24c1c2c505d1 0x170a4c2c6e30636 0xd4411349878c5a 0x98c04c433d867a)))) (q (q (q (w 0x262e0ca85b29313 0x332387c7110e1d 0x1a1c2d747118592 0x1a8a4c7c4b9131b) (w 0x129c35d89918596 0x265606f892e9327 0xd544cbc6ab0ddd 0x266e0ca81e69333)) (q (w 0x24ba4cec2cb044d 0x15344be499f81e2 0x268e35686c49343 0xb7a4d2c6b70d45) (w 0x6542db49a7831a 0x26ae1b283909353 0x19d24d6c3b1109d 0x19d431c867d0476))) (q (q (w 0x19f630986c68c73 0x12e24d7c4790af5 0x1c2400749b18762 0x124c25d47098e16) (w 0x98412c838e8e17 0xb7c34584ba9367 0x26de0de81e8936b 0x26e613082590725)) (q (w 0x15e24ddc3b107f5 0x129c4b249bd8aba 0x26fe1d8883892cb 0x1b124e0c73d0f21) (w 0x267417b49c3884e 0xf2a4cec18703aa 0xb1417249c5808a 0xb2c18986a2938f)))))) (q (q (q (q (q (w 0x7540c38227133a 0x272e162883e9393 0x1bb24e6c1cd044d 0x11cc1fe49cf86aa) (w 0x274e15680b093a3 0x271a4bcc9790429 0x11cc1fc49d58362 0x1ce639c821493af)) (q (w 0x276625d86830d89 0x101a4edc6810b5d 0xccc11347618ec2 0x277e1a0892893bb) (w 0x89a4f0c18d1305 0x1b224f1c34b0672 0x279e25c89e58d06 0xbaa4f4c3b107f1))) (q (q (w 0x266a4f5c91d0d36 0x254c16f49ed8516 0x27c602082e693df 0x5324f9c23d05cd) (w 0x18bc2e149f5810a 0x27e628e84b893ef 0x1c0e3828703001d 0xc62382c0fb09ad)) (q (w 0x15542bc43198596 0xfae1d283ea93f7 0x95c32683591381 0x130a4e0c6eb0dde) (w 0xf0c2e249fd8a2a 0x280606788d493ff 0x7a2501c60b0d89 0x15342714a05832a)))) (q (q (q (w 0x282604380ac940f 0xbda505c6850d91 0xaac0564a0d857a 0x28461e184c8941f) (w 0x231a509c35f06ed 0x155440e4a158aba 0x129416686a2942f 0x27ee28c89fa9433)) (q (w 0x122a365c6ad0d95 0x286e05380af0112 0xda250ec0790151 0x3ec08e4a1f825a) (w 0x288e03483fc9443 0x1a8a512c4a109c5 0x1b1a18ac317062a 0x47218bc6130652))) (q (q (w 0x21450e4a2780d2 0xc361868352943b 0x2772514c28906f9 0xd1411349dd867e) (w 0x19143754335866a 0x171421985c29457 0x28be1d584c8945b 0x170a518c4510b29)) (q (w 0xd7c3774a338c12 0x16c251bc565146b 0x28ee16f8a398d12 0xf5451ec56509ad) (w 0x135434385ce947f 0x1a6c11b82e49483 0x1baa521c23b0dbe 0x8641b44a458c7a))))) (q (q (q (q (w 0x440874a47842e 0x15ac26f4a498026 0x29360b883949497 0x13924f8c9f1138d) (w 0x293e354810b0952 0x29461d888f10979 0x1b12529c1710299 0x295e2d78a558d02)) (q (w 0x29661a188bf13b9 0x175252dc3ab0b8d 0xb9252ec3d50c7a 0x297e10c82c70372) (w 0x2986031806505f1 0x532531c45b0cad 0x19244864a65847e 0x1a1c2e94a678c8e))) (q (q (w 0x29ae2d285de94d3 0x492536c26103b5 0x29845364a6f80b6 0x42427282f905ee) (w 0x49c01b82e894db 0x18f42e74a7181d6 0xe5c1b3833494e7 0xcd44d54a75872a)) (q (w 0x29d4154829d044e 0x29e631e866494ef 0x173a53dc1790b31 0xfc425c4a7d8d02) (w 0x256e084895a94ff 0x15ac2cd4a6d94da 0x14fc2ce4a8188fa 0x14bc2cb4a838906)))) (q (q (q (w 0x182c3634a858ad2 0x2a261e685e6950f 0xd544634a8b8c76 0x2a3e30585b6951b) (w 0xbe2548c5651131 0x1bba549c1bd01f6 0xd40904a958d02 0x39c1764a97824a)) (q (w 0x2a6e12c83949533 0xd941b382a9044d 0xbd254ec391072e 0xf5426b4a9f83aa) (w 0x2a8e1e685d29543 0x1bdc552c5410dc1 0x2aa61b28226954f 0x16ca555c4eb1449))) (q (q (w 0xdc1764aad8756 0x188c36f4aaf806a 0x2ace36f88be9563 0x2ad6444863d1105) (w 0x174255bc565118d 0x96c4954ab98c7a 0x2aee02e85e29257 0xb9c17682c71255)) (q (w 0x3bc2624abd872e 0x2b062b288c8957f 0xffa561c69f05c9 0x128455f4ac588ee) (w 0x2b26217859c958f 0x178a387c70f001d 0x2b2e2d285e90d4a 0xffa566c23b0b8d))))))) (q (q (q (q (q (q (w 0xd5455b4acf80de 0xd9c54d82f495a3 0x42456088949537 0x76417c4ad381f6) (w 0x2a44464889895ab 0xda2548c0fb0212 0x6d41744ad78616 0x2b6e13282f495b3)) (q (w 0xb1417d826105f1 0x1a3c35c822715bb 0x11dc31e866695bf 0x2b8e2d085d095c3) (w 0xbea54fc6a7153d 0x2b7456b4ae58d4e 0x27cc1744ad785f6 0x2b9e1aa82f293e7))) (q (q (w 0xa243db4ae9837a 0xf544284aeb8516 0x2bbe12c82f295db 0xf54578c5a10ba5) (w 0x2bd635586e295e7 0x1ab451b4af78c12 0xb1456b82e695f3 0x1ee414688c095af)) (q (w 0x1ea4146888895f7 0x16c02f80a695fb 0x22b414687ae95ff 0x2c0e29c84c29603) (w 0x2c161a38337044d 0xe52583c5a50bb9 0x179a577c36715de 0xe42624b098c76)))) (q (q (q (w 0x2c3634b85c69617 0x2af434d86010dbd 0x2af61a1839105ce 0x6e2587c3b1115d) (w 0x2342588c03d047e 0x17c4c448d1807e 0x2c460c28b109313 0x196235ec6070d79)) (q (w 0xe941f646598c06 0x169e1d485a687db 0x12b21e2c3a30789 0xe8c1e344ad874e) (w 0xf261d183c8878f 0x76a1e5c3a30795 0xe941f741db830e 0x195e301865687df))) (q (q (w 0x18d2319c6010c65 0x180431b46358c02 0x6e60c281b88c6f 0x6ea0dbc185036d) (w 0xe8c4e241bb830a 0x2b1e2768ac6938b 0x298a495c1851255 0x39c46a4a638c06)) (q (w 0x18862fc862091ab 0x187230fc5f90c3d 0x5fc0e2461d8bf2 0x71e0bf81c6838b) (w 0x127a161c1810585 0xe6c1dd449f873e 0xf861ce83e08777 0x19320cec17d0339))))) (q (q (q (q (w 0x17f42d1464d8bf6 0x67e0be819e8b47 0x28720d0c17d0341 0xd345214a1d82ce) (w 0x255e1d189569487 0x297a4cec6a71339 0x105c46e4a5f8446 0x11262b1844891bb)) (q (w 0x2722533c5fb14cd 0x1c3400749c98d4e 0x3e383800e8e1b 0x852383c7350429) (w 0x1d1c16142158e6e 0x1cd63ae84068587 0x101a39bc75f080d 0x1d9420347478ec6))) (q (q (w 0x101e3b384068ebb 0x168a24fc76d093d 0x1dfc2d1475f8ef6 0x1d963be85a28ec7) (w 0x1c1a2d1c7790b45 0x1e5439a47078f2a 0x168e3ca85a28e6b 0x1d2a393c7970e4d)) (q (w 0x1e5c3b8474b8f2e 0x3e3cb800e8ecf 0x1cda10ac7970429 0x1e4c38c47378f2e) (w 0x1cbe3c9872e8e33 0x1d623a9c7930ea5 0x1e4c16147598f26 0x1d7e3c9875e8587)))) (q (q (q (w 0x1d1a3a1c78d0e85 0x1ddc38a47478f1a 0x1c763bb871c8e2b 0x1c323aac7770ea9) (w 0x1ddc3ae470d8eee 0x1cae3a8872a8ebb 0x1cca391c7510e45 0x1d4438f47338ea2)) (q (w 0x1d3e3a8874e8e3f 0x8a3a2c7510e89 0x1044011475190e6 0xe9e1d380228823) (w 0x8a1d1c3a30045 0x21c4011476d8fd2 0xe661cc80228ee3 0x8a1d2c3a50045))) (q (q (w 0x102c01143a98752 0x105e20b80228817 0x8a3bbc8190045 0x2174011477990d2) (w 0x1df642380228ef7 0x8a3bfc87b0045 0x2184011478d90ee 0x1e5643680228f27)) (q (w 0x8a3cbc7c70045 0x20c401147c790ca 0x8e3d380228fd3 0x106a010c0210835) (w 0x5c20d47a78fda 0x7600e841a802f 0x1d4220dc8090f4d 0x62c2d347519012)))))) (q (q (q (q (q (w 0x1db60bd876c8b4f 0xe623b8c8070ee1 0x62c1d443998fd6 0x1d8e0c187628753) (w 0x168a3b2c1830ec9 0x60c3af45a38306 0x1dde3ee87768ebf 0x1dea3bcc7fd0ef1)) (q (w 0x1f943be477b8fe2 0x1dfe408877e8efb 0x1e4a3c6c80d0f19 0x20043ca47938fea) (w 0x1e5e3de87968f2b 0x1fa23d3c7f90f8d 0x1e7401147c78fc2 0x1e764ce82f28047))) (q (q (w 0x233a3f4c40d11b9 0x1aa453647ed8032 0x206634482de900f 0x1df2418c1951475) (w 0xb6a423c1050202 0x21860ca885d9236 0x219616082bf12f1 0x21a617182dd0326)) (q (w 0xba44f980370371 0x41408083a290db 0x21ce03781ec90e3 0x178a43bca3905b5) (w 0x233e0e8887b8d4e 0x237631284830ce9 0x246e31a82450dc1 0x130c26484330d32)))) (q (q (q (w 0xaea471c53911c6 0xf5441d499d84b6 0x126c1eb87089473 0x20ea51dc4d309ae) (w 0xdea536c8410c7a 0x6a41744b13851e 0x252c0e783a6962b 0x246e48d86dc962f)) (q (w 0xe8a58cc47d0b25 0x13244768b1b894a 0x4140808776963b 0x41408087c6963f) (w 0x2c8e23b86689643 0xb6a592c1d10bbd 0xa9c5544b27832a 0x2aa61cb83910536))) (q (q (w 0xa6c594c3670729 0x15e2595caa9160a 0xeac2634b2d8a2a 0x2a1c3428b26965f) (w 0xb1c02082e49663 0x290c12d822714be 0x290e55e83970722 0x297e1768b110299)) (q (w 0x25da52aca550b61 0xffa4bbc497092a 0x6342d94abd88e6 0x12e4067868705da) (w 0x90431a4b33897e 0x2cde4a982dc966b 0x1b94370823b123d 0x6fc0e08978923f))))) (q (q (q (q (w 0x2ce631d866492f3 0x290a59dc28b12e1 0x9040dc4a438686 0x1a6c17282e70082) (w 0x89a59ec6e50dc2 0xe3259fc2a70536 0x195c2f34b4186aa 0x2d162a889469687)) (q (w 0x11c62348471080d 0x1b8a5a3c0df0ef5 0x1a642724b498d36 0x15f448386689697) (w 0x2d362a98578920f 0xcc25a7c6ab0dc1 0xdf2198c7070e92 0x17ec3324b518516))) (q (q (w 0x5f40f34b538bf2 0x145c2034b5582fe 0x1d743c2862096af 0x2d6e24a84ba96b3) (w 0x12e25aec0cf0979 0x145c5a64b5f8a2e 0x2d8628a8942969b 0x14a25b1c6b90dc1)) (q (w 0x1bba5b2c7350ede 0x2d9e27186ab0a9a 0x2da62a380f50985 0x1df2539c5a114e5) (w 0x2dae00b801d0042 0x198c57bcaf70dd5 0x2dbe04280b096db 0x12ea5b8c3b107fd)))) (q (q (q (w 0x198a5b9c6e30a2a 0xd843774b758c12 0x2de635a855d16ef 0x2dee2fc85fb0cc5) (w 0x5f40c185b10ff5 0x2dfe099814a96fb 0x16ba5c0c51f1345 0xe8443388790c16)) (q (w 0x1b1c45e4b838736 0x2a1a5c2c5f90bfe 0x182c5c04b878d5a 0xcae3a4832a9703) (w 0xe5a5c4c3010e0e 0x17fc5c44b8b8df6 0xbaa5c4c6cd0d8a 0xfc1e44b8d858a))) (q (q (w 0x5345c7c4c7086a 0xd6c1bd4b9181ea 0x2e5635886c89727 0x2c4417586a11721) (w 0x182c4d14b11829a 0x93c12886ec9723 0xe7c1cd84b8972f 0x93c12886f09733)) (q (w 0x187a5cec2951737 0x2e7e2fc87350f02 0x2e8614a87070e7d 0x1da25d1c02f0b6d) (w 0x8bc30f4ba58e6a 0x2ea62fe85b0974f 0x2eae0bf817d03d1 0x2eb630b83b7131d)))))))) (q (q (q (q (q (q (q (w 0x295a5d7c31f1729 0x174a52bc617083e 0x9345714bb180a6 0x16842d84bb384a2) (w 0x111422585ce976b 0x1460288bb0976f 0x2e8a5d8c5a10b5d 0x25ec1754ba3832e)) (q (w 0x2eee1a189c69773 0x2ef621284290b6d 0x21e443a86f51089 0x2f061a78b8c977f) (w 0x1e1a5e1c69b0dc1 0x2e9e2fc8ba70e7a 0x2f162ff85fb0dd5 0x2f1e1ac86b50ddd))) (q (q (w 0x16ba5e4c34105d9 0x12842634bcb8852 0x2f3e30486dc979b 0x15642bd84430dd5) (w 0x2ea62fc8ba897a3 0x1a325e9c35906ed 0x1b1a5eac6c10b56 0x11941fe4bd793b6)) (q (w 0x2f6e02283a297b3 0x2f4a5eec6c30b6d 0x12cc3464bd3863e 0x2f8601681e897bf) (w 0x5c010801d0ef1 0x2f961aa8a1497c7 0x29625f3c6a905f5 0x231a52cc3431022)))) (q (q (q (w 0xd543774be98a9a 0x2f6e0c28bda97d7 0x23925b5c85516d5 0x108c4c74bed8636) (w 0x1e2c3264bef883e 0x2fce2ac86ee97e3 0x1bb25fac37b1089 0x6f417e4bf78d6a)) (q (w 0x108c4654bf981f6 0x1e1430e4bfb883e 0x2ffe11a8bfd8eba 0x1cea600c7910c99) (w 0x2f02601c27104fa 0x7542ef4bc181ea 0x743c94c058ca2 0x301e44a8021002e))) (q (q (w 0x30261a080f51251 0x12e2605cbc71219 0x1ae43714c0d892a 0x30463c7864c981f) (w 0x1baa609c4910971 0xf342704c158c76 0x306635c86de982f 0x89c4bd862b0dbd)) (q (w 0x2a8e55184e892f7 0x306e2ac85510eb9 0x30762ac85510ec1 0x27aa5afc49516bd) (w 0x182c3344c1f869e 0x308e228848a9843 0x3096154829d044d 0x309e599831b13cd))))) (q (q (q (q (w 0xe92614c29f0159 0x1abc3624c2b81c6 0x169e30285a6985b 0x236a617c2410dc5) (w 0x141c35e4c318d5a 0x2b8c0ef86649867 0x12a41d34c358b62 0x30e6044814c986f)) (q (w 0x30ee07a89e305cd 0x30d62d0863d1869 0x15ea61ec4550cad 0x67261fc3f9088a) (w 0x119461f4c418e56 0x9de13b8b92987f 0x16ba5c9cbb306f5 0xf225d9c3af0c2e))) (q (q (w 0x2edc2bd4c438866 0x110c21f85ce988b 0xfe2622cc45188f 0x15ea624c39d0736) (w 0x8cc0ce455b8ab6 0x313619286c69897 0x14ac06080170749 0x18c26084c50a6e)) (q (w 0x116426e83ea989f 0x31c09944dd80c6 0x314618986bc818f 0xbca629c0c90959) (w 0x39c1734c5581f6 0x316631e866298af 0x199262dc1430151 0x16042c34c5d8c16)))) (q (q (q (w 0x161e37986dc8b03 0x1b7262fc5390991 0x8ec15c4c618c46 0x2ca211dc3970dca) (w 0x2a7419b8b05184a 0x309e1d88c2698c7 0x48256ac6a715a9 0x1741f64c658212)) (q (w 0x138c272856b18cf 0x31ae30485c898d3 0x48a55dc05b1575 0x16ba636c2f900b6) (w 0x4242714c6f8c12 0x31ce37a8c6298e3 0x139263ac4730af5 0x19a263bc1091296))) (q (q (w 0x11641f64c7988f2 0x18fc1e885ce98f7 0xd7c2ae892498fb 0x48402c812698ff) (w 0x320e4f981b89903 0x1b8a642c0870161 0x1ad44864c878c5e 0x1bc437784470c8a)) (q (w 0xa9c1c64c8989a2 0x29a653488c29917 0xd5407d82f3037a 0xf544638c8d9542) (w 0x32460398090991f 0x324e06c80e50eed 0x170a490c1631241 0x12442694c958b4a)))))) (q (q (q (q (q (w 0x39403c811c992f 0x2b6e1348ada9933 0x1dda64dc4a109c9 0x1840ed4c9d81be) (w 0x328615986fa993f 0x113a651c6430dd5 0x190c1e784498892 0x32962758916889f)) (q (w 0x2caa653c5390dc9 0xd2c4ea4b2b82f2 0x32ae0788ad89953 0x12f264dc10d1935) (w 0xec425f498d931a 0x32760788c9c995b 0x32be27d85010975 0x32c631d835511f5))) (q (q (w 0x32ce26080430985 0x258a65ac5a507d9 0x147c5cc4cb780fa 0xb9c1648bda9733) (w 0xd042638cb985da 0xe741fd4cbb81ea 0x5ac2cb4cbd8736 0x33064b3885e997f)) (q (w 0x23b2661c161135d 0xe744eb48ed89e2 0xe6c2d749d78736 0x5bc2ca4cc58742) (w 0x1bcc2448598998f 0xe7c1ce89669993 0x28c62b58a309997 0xfea047c08f11bd)))) (q (q (q (w 0x57c4b84ccd80d2 0xe6c1ce8ccc999f 0x334e23183f899a3 0x262a66ac6a509c9) (w 0x218a66bc3a10736 0x330627884ed1982 0x257266cc3490dc9 0x135442f4cdb855e)) (q (w 0x337e2df84c699bb 0x21aa670c3150d79 0x18b43714ce395e2 0x534019811e99cb) (w 0xc440994ce781ca 0x138c22c84e499d3 0x33b603f811c99d7 0x33be26184310989))) (q (q (w 0x138a678c28906f5 0x18d2679c4df00c6 0xf942704cf58866 0x33de31185c287cb) (w 0x1a3267cc3c70b89 0x18a41e44cfb8d56 0x5ac0934cfd8c46 0x3406074892699ff)) (q (w 0x47a681c4a109da 0x34161cd839f16ba 0x15da683c6990dc1 0x2b243724d0988c6) (w 0x1bdc0bb85969593 0x343629d84c29a17 0x332687c2af0cfd 0x40c06d82c90952))))) (q (q (q (q (w 0x344e25284c29a23 0xf9260cc6231831 0x34562b583e5820e 0x253a68bc5a50b89) (w 0x1a6436e494f8ad2 0x3466215842f0982 0x199a33ec3270cf9 0x34761478d1b88ee)) (q (w 0x199a68fc2450c6d 0xc9416d4d218516 0x121c04480b09a47 0x34961a7890a890f) (w 0x19da693c7190e99 0x7742f84d298ca6 0x1dc03e83989a57 0x3bc27689169a5b))) (q (q (w 0x34be1aa82fc922f 0x21e2698c4a709c5 0x275c43a86231732 0x34d60b387a49a67) (w 0xe6c1ce83f908ea 0x131269ccd051a6f 0x216a69dc4a101d2 0x34e60848d3b1a72)) (q (w 0x34e4431816b1a09 0x34160848d3b10b6 0x341269cc2cd05f1 0x15942684cd199a2) (w 0x217c1cf839d1a0b 0x7441014cd199a2 0x31b60828c6c9a77 0x337269ec16b0241)))) (q (q (q (w 0xe7466ec0fb0212 0x5ac4314d3f873e 0x1b8c30486689a83 0x13b4699885a9a87) (w 0x34ce6688ccb10be 0x217a6a2c0cf0239 0x351e43184ef1a0a 0x33441cf839d1a66)) (q (w 0x351a699c5a50b82 0x21d41cf839d13ae 0x12f40ba8d449a8f 0xe746604d458f4a) (w 0x17a46a34d49873e 0x2fd2699ccd11a66 0xbcc0ae816906aa 0x1bcc4854bf5823a))) (q (q (w 0x352e35482fc9a8f 0x1c5603887150e61 0x1c0f180a1038a 0x6f412a8bf50016) (w 0x174c2e78c49019e 0xe7465e8069097a 0x35361d0839b073e 0x216a6a7cbeb05e5)) (q (w 0xe7c1ce8d4d1982 0x21ac69f8cd11983 0x6f42e94d339a66 0x338e0e88ce29a9b) (w 0xb5c3464d51837a 0x3556282856c9aa7 0x138c27284590982 0x1aa42b884ed0942))))))) (q (q (q (q (q (q (w 0x355e665885f0212 0x33c43c892f105d 0xe7c25e8b9919ae 0x205a5ccc85b0736) (w 0x6f41ce8b9919c6 0x7f41378bf499c7 0x12f42d980cf031a 0x205c17c82cd1a5a)) (q (w 0xe6c1cf8b9919c6 0x1aa46ab885b0742 0x219c665885f0212 0x1941f64b999a66) (w 0x338e0738ad697eb 0xbda699cb991a81 0x2d7408e4d418d42 0x32f46998d3f00d2))) (q (q (w 0xe6c1cf84f110b6 0x2e666688b9910c6 0xbe2668c5390981 0x3bc1744d3383a2) (w 0xe402181229aaf 0x16c02e8c769ab3 0x33340914d5b8d52 0x3524074839b073a)) (q (w 0x35261ce8d50999b 0x3332512c6a91449 0x9a41134ccd9a7e 0x69c17c82f30596) (w 0x354643787eb03a2 0x12f40678d370239 0xe6c1cf8cbd00d2 0x21c469bcccd10b6)))) (q (q (q (w 0x35126aecb990fd6 0xe7c65e806900de 0x3516666885b0736 0x218c5cc87eb10e2) (w 0x34b41014d5d9aba 0x177c17c8d51059a 0x21c46ae881703a2 0x16943538b990fd6)) (q (w 0x35466a288629a5b 0x11469d8d45102d 0x34b65cc8d2d0072 0x34fc6968d3710c5) (w 0x330666081209a5b 0x21141bd82891a69 0xbcc0ae816906aa 0x174c06781bd1982))) (q (q (w 0xe7c1ce8d3f097a 0x333442d83a10736 0xe7466e8d369a6b 0x36c1744cdd873e) (w 0xe7c5ae4d378356 0x2d76666885b0736 0x21c45ae816b1981 0x34b44358b990fd6)) (q (w 0x80a3f5ccdd10c6 0xe7401c80451a9a 0x34d440b8b990742 0x1fae3f58d2d10d6) (w 0x19040e284770e29 0x32f42e785d31892 0x17bc2f5887510d6 0x2c003839d03ba))))) (q (q (q (q (w 0x3542003c7eb0742 0x17a443a89d71a7e 0x1c40b8d3510d6 0x4c46f40078fd6) (w 0xf2c005c03f0086 0x1c1e28431081a 0x1c560b58b99199a 0x1e923f5c16b0239)) (q (w 0x7f423a88750562 0x205c6a48c4913ae 0xe443389c519ae 0x2e6466680070796) (w 0x20ba38ac71510c6 0x271402187151306 0x33345cc80070796 0xc1e1838374800f))) (q (q (w 0x33238ac72f038d 0x1f12097c4ab025e 0xb145004007800e 0x5c010877a8957) (w 0x30da3d2c887003a 0x1a9427084e307d2 0x364072877a8f8b 0x275e12f8656938b)) (q (w 0x28060d582c705c9 0xbd214bc2971205 0x1a941f549038d4e 0x101a2f0c5df0bc2) (w 0x26425aec42909f6 0x1140db49918d4e 0x30de2e0823d1733 0x173c2e982550389)))) (q (q (q (w 0x32f62d288ce9893 0x33061a486f50dc9 0x303e113833d181d 0x333606880d30e1d) (w 0x1e5a66bc51f13cd 0x1f5400b801d0042 0x1294071871099bb 0x14b4253894e9a5b)) (q (w 0xf401981fc929f 0x10401a81fc9a6b 0x219643282dc806b 0x15ea69dc3290d91) (w 0x48269fc47502c2 0x13bc2704d4589e6 0x18c42e34d498212 0x32f62f58cbc8c63))) (q (q (w 0x354634b83490dbd 0xca416d82330d99 0x85c10f83528d9b 0x357e2aa88c89abb) (w 0x35860be81811a45 0x1fc3ed4d638fbe 0x4243f94d658f36 0x4ac04e81589acf)) (q (w 0x1c843cd897106be 0x10fc210874702ce 0x13444908579169a 0x1f9c109800d0926) (w 0x134a04ec5571006 0x15941af8721919a 0x35ae3048b7c9ad3 0x1db46b6c0eb15b1)))))) (q (q (q (q (q (w 0x35be16281050202 0x2aa6b8c0f10ed9 0x174a055c0af027a 0x4f60c1817f07aa) (w 0x2df63fd860b16f9 0x338a6b9c2c511a9 0x2df66b98b7d1ade 0x1392647c555191d)) (q (w 0x284c3f14d758212 0x35e655c87fe9aef 0x17a42f78a6103b5 0x2df42a6880b09d2) (w 0x2b7417c8355118e 0x124c3f986a905f6 0x1ab43468491058a 0x2df66b781810306))) (q (q (w 0x131c6bdc51511c9 0xb9c2de8d7d8636 0x2df43f780ef1aae 0x1ab43468491058a) (w 0xb9a5bec1810306 0x1fba6bec0ef1afa 0x16cc1d58d7d0762 0x1a342488b7d0ff6)) (q (w 0xb140c1817d0302 0xec42d94b7d8d5a 0x2c5607b8b149afb 0x1eea487c10d121d) (w 0x5f46be4b7d96fa 0x24c43f74d7f8306 0x17bc3fd8d7f1263 0x36065be880f058a)))) (q (q (q (w 0x360e5be8935101d 0x35fc3fd85eb1af1 0x36044058d830fde 0x338a6bcc18302fe) (w 0x1ffc09e87f30d52 0x202c1b58d6f0bd2 0x35e43ed8b550516 0x35e66bf87fa99c7)) (q (w 0x1f8a671c7bb19c6 0x1eec1628ce311aa 0x2df440782c51262 0x2df61458b549263) (w 0x338e08281010ed9 0x1ffc354813d0fe5 0x2b043f74d818d4e 0x42467187f3162a))) (q (q (w 0xbb26c1c2c501f6 0x2b74402817b13c6 0x2b5a6c2cd811b06 0x36140d1822706ca) (w 0xbec56e880502f6 0x1db26c2cd811b06 0x36146c3c0db01d6 0x36046c182f9039e)) (q (w 0x37c6b84d83858a 0x2ab655684c69b0b 0x28fa6c1cd830f75 0x1fcc51fc2f301f6) (w 0x362635387ff0d52 0x1e6c6c5c1670239 0x2d540f4828900d2 0xbc43dd89df0fc6))))) (q (q (q (q (w 0x360c3ed817d02fe 0x231c497880e85e3 0xbc46c483550aca 0x1c82178c6a90fe6) (w 0x2bca390c3550aca 0xbd40ea87ff02fe 0x1fcc6b787fb0e42 0x2b7407d87bb0212)) (q (w 0x29aa178c2f1058a 0x18c6b8472183aa 0x2b6c56e85e50182 0x24c416286a703aa) (w 0xf3403345e585e2 0x99c0f485d300d2 0x3ac671876d05e6 0x5f40bf87bb01b6))) (q (q (w 0x17943ff82f10306 0x36122f2cd830fb6 0xbc617885e503a6 0x1e6a2f2c6090b61) (w 0x39c08e816700de 0x5f40bf81e900d2 0x24a2498cd830fb6 0x1fcc6b487e313ba)) (q (w 0x3ec08281091b0e 0xbc4402817b1262 0x23de47b84d285e3 0x1eea498c16d0719) (w 0x356c09242f185e2 0x35be29c891694d7 0x2eaa6b8c6a105d1 0x843b64d8380d2)))) (q (q (q (w 0x361e00b8d85803a 0x1b8a6c4c1b113ed 0x109c1fc4d8d8636 0x127e3a3849e9b1f) (w 0x1a326c8c433078d 0x364e0c181810926 0x2ae60c1817f1571 0x365635685550dd5)) (q (w 0x127a6c9c6ad1b25 0x116c1f5449f89fa 0x1dc08e4d978bbe 0xb343b64d99820a) (w 0x366408e82f900fa 0x234a6cdc6a703a2 0xf341f78d9b01f6 0x8121f7cd990996))) (q (q (w 0x182c40582af0bda 0x32f40e887fb0b62 0x1f42ab8aa10ffe 0x60c0be80fb19c6) (w 0x49c27887f707de 0x7a43ed48d380fa 0x5fc08e8d9b00d2 0x196c5c54d9b82fa)) (q (w 0x9bc093829509e2 0x2eac5aa806900de 0x83e3f1820f0416 0x338c10788d30fb5) (w 0x1afc09e87ff1b36 0x1c6c3a187e302d2 0xb7c16d831b01ae 0x3400280e91ac2))))))))) (q (q (q (q (q (q (q (q (w 0xbc43ef87ef02fa 0xbc46b1420f8302 0x1d0e6cb88ce8e37 0x83e6c9820f0f75) (w 0x35e2469c9ab052d 0x250a4d5c6f318c2 0xd241c849438636 0xd541af87e30dee)) (q (w 0x1cd432185630de2 0x13fc21285270ede 0x200c3f384bb097a 0x26ac405816b0ae2) (w 0x1a3435587bb0a82 0x203c24981830302 0x91c31a4d61841e 0x244c16d4d638872))) (q (q (w 0xbc43ef817d0302 0x16942f58d969b27 0x1fec0e886a7197a 0x366409e8d7f0ffe) (w 0x1bdc3f18b7d0fb6 0x202c6b080cf1b26 0x132c0b585411356 0x1a34355820f101e)) (q (w 0x1eec24981830302 0x1ffc65e87fa9357 0x4f609e8d7f07de 0xfbe08e80fb1abd) (w 0xfba09ec13d0fed 0x1fdc09e87db1b06 0x1f8a09ec9ab0f76 0x2760ae8169013a)))) (q (q (q (w 0x1f7c0be818105bd 0x4f406783ef85e2 0x1eec4d587f7013a 0x4f62aa8576813b) (w 0x60416d831b1549 0x26ae17887df02fa 0xc6c6afc5470dc1 0x360e34c84c69ac3)) (q (w 0x2c0a517c0cf145d 0x341e27885391a0e 0x20140bd81691539 0x16d43fd4d938636) (w 0x1b9448583ab0c12 0x358434c8547098e 0x1fbc18d818302fa 0x33c107880f013a))) (q (q (w 0x1bbc1b78c748b6b 0x203c6b086ab0aaa 0x367604e87ef041e 0x141978d2701ad) (w 0x82e109820b001a 0x2742da880b1b3a 0x60416d82df041e 0x84e17887df02fa)) (q (w 0x341a2dac4530b39 0x1fdc16d831b01d2 0x203c0be81810426 0x1f7c04e87ef041e) (w 0x338a109c7bb05e2 0x33c093812100fa 0x2743f784f107de 0x202c5be87db02d6))))) (q (q (q (q (w 0x203c37b86f30fc6 0x84e10987bb041e 0x82e04e820f0415 0x1264671c6b30d19) (w 0x14a2683c1830302 0x24844b485298842 0x1c7c3ba85551a0e 0xfbc16d820b01ae)) (q (w 0x140c082130fee 0x274107817d001a 0x259a002c2f10fbe 0x2765e8843f0d06) (w 0x19a2105c6a70e41 0x23da107c4290842 0x3ec34f84d71516 0x155435382f305ea))) (q (q (w 0x11640e883ec8427 0x15a46738d848e3f 0x1fcc402854102d6 0x20146c34d07800a) (w 0x2d8618d8b609a4f 0x341a6b3c0051acd 0x15040b5856b1592 0x26ac347869909c6)) (q (w 0xb6c18d80050fe6 0x60417887df02fa 0x109425b849e9357 0x15dc1fc868d0c86) (w 0x13942a683cd0dd6 0x1a3c34c86ab09c6 0x1f9c0c1800d0302 0x11cc00287f31006)))) (q (q (q (w 0x47c1e68a22801b 0x15f42a6815d09c2 0x3437085150aee 0xc6c4d587f708e6) (w 0x359c16f82db019e 0x143f9817d0302 0x202c006c2f10fbe 0x5ec0b48c62893f)) (q (w 0x48224fc49f100a 0x281a3f3c3ef019e 0x1f43b68d3f0952 0xa243ed81231ab6) (w 0x5740b3837b0f36 0x33c4d587f70fce 0x143f986a907de 0x1f8a3f3c49f0fc6))) (q (q (w 0x359c3f3849f06be 0x1f9e02283c6893f 0x1b942e185c10a92 0x89c35c89909007) (w 0x18ec2ee872109b2 0x200c304862f0cc6 0x1aa455c87ff0b4a 0x35fc3fd880502f6)) (q (w 0xc6c27787f708e6 0x1fbc0be818105b6 0x143f9849f09da 0x200a26cc2f10fbe) (w 0x136440547218d2e 0xc6c3908ab089b3 0x1fec26c862305b6 0x127c27687ef1afe)))))) (q (q (q (q (q (w 0x143f9817d0302 0x127e3dd82f10fbe 0x136631484830cfd 0x342768d7f0fdd) (w 0x143f985eb0ff6 0x9bc4ae400d893e 0x2df40f387e30cff 0x343ed817d02fe)) (q (w 0x202a006c7bb1016 0x3600687ff1572 0x2c5a390c53d1591 0x35ac36f48038952) (w 0x138c18d86991562 0x5f40c08d6705b6 0xbc43ef80050fe6 0x305c2e94991801a))) (q (q (w 0x264435287ff1ace 0x143f9818302fe 0x1a6455187fe9323 0xc6c3fd8ab10bd2) (w 0x5fc08482db1afe 0x1f7c0c1817d0302 0x3604006849f05e2 0x143f984ed0fde)) (q (w 0x17bc6bc449f9322 0x12842758b029323 0x127e24f87ba9357 0x1fec0b18b2d1215) (w 0x1fcc68187ef1afe 0x127c2a6800d000a 0x1f8a503c31b0f76 0x1eec0068a071b26)))) (q (q (q (w 0x1f7c0be880f05b6 0x35da503c18105e2 0x1b940ae81770636 0x14f431484830b3a) (w 0x13bc2b585691a4e 0x127c3dd8a070fee 0x143f9880f001a 0x13ac261400d8e36)) (q (w 0xcd4469449f8a76 0x20140bd8aef14ea 0x9bc18d839682f7 0x6040bf81e705b6) (w 0x1c6e17887df02fa 0x5a438d817b0fb5 0x1eec00687e31ace 0x2ae46cd87fe801b))) (q (q (w 0x1c043dd8d6702d2 0x60440582df019e 0x3417887df02fa 0x12cc67d86e282f7) (w 0x1c6e0c181810a2a 0x59408e8b551ac9 0x359c4de815d06e6 0xc6c38d80cf0fee)) (q (w 0x188c0c0817d05b6 0x1f8c1f78d7f0ff6 0x5ec17887df0dea 0x13b43f7800d09de) (w 0x5ee00287f30f76 0x118c4c882af0cf1 0x7a41ff863b0fb6 0x4743ff80690ba2))))) (q (q (q (q (w 0x1b1425a86091b36 0x1bfc1f780cf0d1a 0x6040bf86ad0df6 0x1eec6b3818302fa) (w 0x1fdc407851f001a 0x320bfc15d001b 0x15f423a879b02ce 0x1fdc28f87bb02fe)) (q (w 0x13bc3f7817b101e 0x143f987bb09da 0x138c38f82f8801b 0x1db42548a4f059a) (w 0x1aa40918d5b00fa 0x3400287f31ace 0x161f780cf0f76 0x1e6c6b38167023d))) (q (q (w 0x1a4006806f0f76 0x1f6c16f80cf1756 0xbc43ef8181000a 0xe843b2400582fa) (w 0x5ee1d0875e801b 0x168a0bec3a10ec5 0x10b468c417f8742 0x60e3548c9a8303)) (q (w 0x2d72178c6a9121d 0x14c43f443a18bf2 0x168e2918bac87df 0x9da38dc6a918ed) (w 0x104c3f6427782be 0x1d7e0778b1c8e3f 0x2caa3b1c5f916b1 0x158c22747658dee)))) (q (q (q (w 0x1db61648d36889f 0x295a3cdc42117dd 0x148c5fd47bb8842 0x113e233844e8fb7) (w 0x12e23efc1a31775 0x1ac4bb8ccd16ae 0xfe41fd846d08ca 0x101a3f1c00501a6)) (q (w 0x262a3f4c5170a3a 0x150469247ed8b42 0x27ac34c8cde8fdf 0xd3c2a386e10dca) (w 0x11462147f381ea 0x27ac3728699098e 0x151c07a834f123a 0x1acc6a984bc8fef))) (q (q (w 0xa40268b9f12ee 0xfe41fd84230466 0x16bc2d98a7315e2 0x26a23fdc0050b42) (w 0x1ffe43089b116c2 0x1b94402cd630299 0x203e0cd82de9017 0x1b922d3c5a70d45)) (q (w 0x10c43f348d38866 0x12f466687e8921f 0xf2248ec0051362 0x264667780450b7a) (w 0x16844f5c3d50b9d 0xfe42488b2e940f 0x22ac5f14a2389a2 0x18ac1a686e494af))))))) (q (q (q (q (q (q (w 0x2ac634384ba9547 0x80a55cc04d0389 0x1352564c077039e 0x18342d74b1d87aa) (w 0x30aa595c687075e 0x270c25c4b5581ee 0x1c5c06a4b578a46 0x6825acc0050e06)) (q (w 0x9fc23d4b5d8456 0x36c0904b618502 0x320c6ab4b7d8206 0x5dc0934bab81de) (w 0x3bc4ef4bad89e2 0x2f8e3058b2293bf 0x2a1a5f7c1610af1 0x8cc30f4bfb9302))) (q (q (w 0x305e34385b30b5e 0x7400b80210045 0x16d42cb4c2b8f6a 0x12fc1d989768b6b) (w 0x1436186110976 0x318e2a086e29887 0x31de241853f0b31 0x13f627e85010aed)) (q (w 0x320e12682550ccd 0x334264dc6831945 0x12dc4d44ca389d6 0x6543058a551062) (w 0x16402e84e099df 0xfb42b584e299f7 0x643548a4f0216 0x109c307890c9a0f)))) (q (q (q (w 0x346600285b30b62 0x3496359855f0dd5 0x142af85631219 0x121423f80169a4f) (w 0x354e34e84c69a6f 0x35962bd84210af1 0x299a4e0c0051381 0x144344a67800a)) (q (w 0x25e6002897890d3 0x3a381c0050e05 0x144bb400f800a 0x1c3e002870e92ef) (w 0x1c32384c0050e11 0x1439d470d800a 0x1cf6002873c8e77 0x1c1a39cc0050e71))) (q (q (w 0x1410a4707800a 0x28ee0028a3a842b 0x302a5c4c0051711 0x144864c0b800a) (w 0x300e0028c02921b 0xcc25d0c0051741 0x145d34331800a 0x32260028c88974f)) (q (w 0x3332432c00510c9 0x11944864005800a 0x1dc0e78204999b 0x24341d785ae9acf) (w 0x190c32388b49ad7 0x14a43a387729aef 0xd7c0b183769af3 0x3606386873a9aff))))) (q (q (q (q (w 0x177a6c2c8d905f1 0x361e2d281d10bd6 0x364e44781951039 0x19e26cdc4750f71) (w 0x72417c4d9d8cb2 0x1b8c607868f0d36 0x90411b86789b3f 0x1ce439781c49b43)) (q (w 0x369623986669b47 0x8400b801d0f4d 0x1c3c2034da79142 0x152429a8cdc9b53) (w 0x11941e783f89b57 0x36be0b683929b5b 0x12a4354810b09c5 0x10c621888d29b63))) (q (q (w 0x1672469c69b0db9 0x5326d9c17709de 0x27326dac247048a 0x33ec08f49cd830e) (w 0x42417b4db7820e 0x28926dcc6a10d26 0x1dbc2924a258212 0x11043314dbb8e6a)) (q (w 0x13426dec6430dd6 0x5f26dfc563079e 0x37061ea83d7000a 0x19326e1c0b516b1) (w 0xeb46d44dc584a2 0x34ce3538d329b8f 0x1b926e4c1bd1511 0x37363008dcb8a82)))) (q (q (q (w 0x1ed41598cef1175 0x65413781ed00de 0xdfc1c38dcd117e 0x37360e885e699df) (w 0x16745f18541117d 0xabc615848f1176 0x9bc6778827055a 0xe1420c8415081e)) (q (w 0x181c36f4be3870e 0x2fa42cd4cef8c02 0x1054207848f1b9f 0x17043f385c29ba3) (w 0x103c6e885e91ba7 0xe141aa86050c02 0x22ac67788bf095e 0x2f8e1c3837f17c6))) (q (q (w 0x1814300840f1ba5 0x1f5456981249ba3 0x22fc5f18dcf014a 0xe1c1c2835519de) (w 0xc8448640a586fe 0x17dc32288e50aa2 0x184c2bb844b10de 0x2acc5f1c51f0c22)) (q (w 0x22ec2398da50cd2 0xe1c300860704de 0x2dc452b4dcf86fe 0x11d403786750bd2) (w 0x373c1598c2b091a 0xe1c3008603104e 0x106420784151b4e 0x33bc5f188be96e3)))))) (q (q (q (q (q (w 0x22ec23a8da50cd2 0x2dc415682af1856 0x369c1bf838704de 0x2dc620c840f082a) (w 0x22fa5f1c6a71b0d 0x180428a851f0dca 0x2960528b709b9f 0xd546e9c555118d)) (q (w 0x10545f28da69bab 0x33bc45f8419081e 0x165a5f2c38706fe 0xd545f48dd78a76) (w 0x376e02e83ea9bb3 0x22fc1c28dd917c9 0xdfc052888719de 0x172445540a5870e))) (q (q (w 0x180c3538b2497cb 0xe1c6774dd98c0a 0x2adc44a4ddd86fe 0xd545b887d509de) (w 0x2dc66ee88bf014a 0x13c444a8dd51b4d 0x106420a840f09da 0x106420a840f19ba)) (q (w 0x37860ca81ec9bbf 0x22fc5b88ddf110d 0x2afa052c0a51bba 0x32041738cb90d42) (w 0x1942ee4abf81de 0x18143018b718bbe 0x76453085e69973 0x1d426eec6050c06)))) (q (q (q (w 0xb9c3518ddf818a 0x3774302860713e2 0x1a9c052883f06fe 0x378c05289ca9bc7) (w 0x378e34a89f0814b 0x22fa6f2c10905f1 0x15944638de799de 0x4140928d5b112a)) (q (w 0xdfc1c3838506aa 0x37ae06c81209bd3 0x3040934ded8202 0x37b43a84def824a) (w 0x1d426f4c3851bd2 0x2a826f6c101020a 0x159454b8df181f6 0x2944598109112a))) (q (q (w 0x2961c28de9152e 0x22826f4c63d1b49 0x2adc2ae8c0709de 0x103c67788bf118e) (w 0xe1c1aa8419082a 0x106466e80a506fe 0x369a052c40f082a 0x1584533437f8aba)) (q (w 0x296a6f9c6ed118e 0x18040f683ff031a 0x42466e4df58c0a 0xbcc1fd83d5180e) (w 0x6340de85c70756 0x105420781ed03d6 0x1bc30286010832 0x30ac41380a504de))))) (q (q (q (q (w 0x103c20c84150566 0x37e62ae85769bef 0x6342e185cb0be5 0x209c302860103ce) (w 0x1146f68cdc9bf7 0x105420785f30b86 0x172c30286010832 0x17026fec1bd05e6)) (q (w 0x18143008dfd0be6 0x2941378dfb0b96 0x33ba6fbc8ab1bee 0xc6c6bd4dfb8692) (w 0x37fe309890c9bfb 0x8841798d5b03b5 0x42405289150b96 0x262c5f3883e922b))) (q (q (w 0x245427688870762 0x209c2d080a50212 0x10646038cdd1bee 0x49248ac40f082a) (w 0xc8439d4e018212 0xb961a082e49c07 0xb1417d8c9f05e9 0x378e1a08de2993f)) (q (w 0x327c6f181b905c9 0x294110821b058a 0xb966fb85a90b96 0x9bc0f381bd147d) (w 0x37dc0ca8915014a 0xb96172883f104e 0x1a8a48ac0ed1759 0x181430384a10d52)))) (q (q (q (w 0x9bc68d4c9f858a 0x106420a82ad1856 0xabc45d863d081e 0x1a9c2ee42e585ca) (w 0xf343824d1b8c0a 0x1a9c2f3870585fa 0x105420c8cdc9bc7 0x231445f4df7881e)) (q (w 0x381e35385de9c0b 0x1b72704c195107d 0x3782705c6010c0e 0x17a452b8e0d80de) (w 0x295e20c8415081e 0x383e2e18b990b81 0x384630286010436 0x384e1728dd91165))) (q (q (w 0x266c0c685c31155 0x209c30081bd03ce 0x9bc7098e070c0a 0xb9445986050c06) (w 0x385624d868c9c27 0x9bc1598a571855 0x22cc20c8415081e 0x28f444a4e1785ca)) (q (w 0x179c07d8109079a 0x181430186a705e6 0x37dc17288b3014a 0x386e072811c9c33) (w 0x387648a888715a6 0x387e3a88ded1231 0xf0c08e8ad3110d 0x5cc45585c70086)))))))) (q (q (q (q (q (q (q (w 0xae40c6819500d2 0x86c70b81e703d6 0x209c30286010442 0x76470f826f037a) (w 0xb944598e190bb2 0x17660528df71c26 0x42470bc10507d5 0x7d435382f30bce)) (q (w 0x10543018e130bb2 0xb9445980a50c0a 0x1bc0f545d99bee 0x17d41598c2b1c27) (w 0x106420a840f04de 0xbec6f68d6d037a 0x240c0e888270d4e 0x37dc2ec883f058a))) (q (q (w 0x30ae17288b3014a 0x30ac2ee83cd1479 0xbec07d8109112a 0x29430286030d4e) (w 0x20fc6fb82e51166 0x1b8c45f40a58bb2 0x29ba2ecc51505cb 0xd7c1ba4a3d80c2)) (q (w 0x181c24886a294df 0x5d47004c2b8c0a 0x37de0f580690faa 0x6f46fb8af91129) (w 0x209c13786050bbe 0x19d442a86f3117e 0xadc30186010912 0x88410d80a5056a)))) (q (q (q (w 0x180c68d4df78d4e 0x105426583ea9a37 0x386627787d49c03 0x32e47008e21912a) (w 0x346e68d8df70d4e 0x18041d583b117c9 0x37de137897297cb 0x29442a8d1b1142)) (q (w 0x39406c83a49a37 0x332700c167023e 0x3646a58a1f943e 0x1e41d284a9059a) (w 0xad440481091c02 0x176c05282210436 0x38063ea83e91a36 0x373c41f834f117d))) (q (q (w 0x25dc25c891d0a3e 0x1ac036846d08ca 0x221c1d883fb07f2 0x386445087d509da) (w 0x21bc2fb83cd1c02 0x17a44558671104e 0x29410d82b71a36 0x373c5994e018442)) (q (w 0x221c1ba83b10636 0xb1417b8d5706aa 0x79c0c68195107e 0x215413787d50212) (w 0x2872599c8ab014a 0x13bc52787511312 0x76433982b5082a 0x179c0de8b331142))))) (q (q (q (q (w 0x1a9c30286031c02 0x86c15b86710bd2 0x209c68d8221014a 0xb145d546738faa) (w 0xec441f88871667 0x209c0f683fb032a 0xc946f34bab9156 0x1a2c6824dcf8636)) (q (w 0x2ccc41f8dcf05b6 0x11046d44d058faa 0xfe405a842109f6 0x12f425c84d109aa) (w 0x21bc2fb84930762 0x2ccc7048d049bcf 0x2eac0368de7110e 0xf341f580110092))) (q (q (w 0x29442a826f082a 0x1f5444a88ab104e 0x341605b8bd49757 0xec425e80cf05d1) (w 0xb146158d57110e 0x79c0c68195107e 0x1f545d585e7037a 0x181430186a70ce6)) (q (w 0x22ac338882704de 0x86c15b8d1b0bd2 0x2152339c221014a 0x33ba5d5c0a502c6) (w 0x182c1bc88bf0636 0x11cc33386690dd2 0x17b445588bb0e02 0x2eac339826f0bd6)))) (q (q (q (w 0x2c9445080a510aa 0x180c2aa88950d4a 0xde645086730c0a 0x145430586dd117d) (w 0x11cc38085770cd2 0x17ac2f688ab1176 0x29413786010c0e 0x37641bc88a10ce6)) (q (w 0x3c41d243798ce6 0xc9463188be964b 0x328e2508ca29757 0x346e29c84a11965) (w 0x138a6f3c1090fa9 0xc6c5d54e019296 0x379c70c8e009757 0x19cc35381d106f2))) (q (q (w 0x20fc5d583749c33 0x377417982c506aa 0x179c70c83eb00c6 0x181c1bc86a703a2) (w 0x181430084150c06 0x19cc052885504de 0xde42a68d4e86f3 0xf342a684d10d06)) (q (w 0x2254032837909ba 0x4943ea4bab87d2 0xbcc1aa837b02ba 0x136c0e88dd903f6) (w 0x105426e8bab07d6 0x19cc052885504de 0x1a9c6e6437986f2 0x19cc26ec6050c06)))))) (q (q (q (q (q (w 0x15fc36f437986f2 0x231c18d88bf0dc6 0x9bc300860706ea 0x15fe2a680a510aa) (w 0x22ec3808c311565 0x22840b287b50562 0x29442a86010c0e 0x20fa339c3791166)) (q (w 0x318c62b88bf064a 0x1a5430086070faa 0x1a044f54ab38636 0xac445d863d11b6) (w 0x2eae1bc88b30f6a 0x2ace0528ab310a9 0x15542bc88c70bb1 0xc6c55988a10ce6))) (q (q (w 0x1aa444a86010c0e 0x29442a826f06ea 0x18f41ea8a408bb3 0x1762339c3791166) (w 0x1766052885506be 0x181c18d83251c09 0xaf417a4ab38c02 0xd542e1818d05b6)) (q (w 0x9bc302860106ea 0x37426e6c0a510aa 0x21542ec8dcd1566 0xb6425f4dcd814a) (w 0x31141b78bf29bb3 0xde445980a510aa 0x19040e18ae297e7 0x17dc4868977173e)))) (q (q (q (w 0x236a0e1c49510de 0x1dbc45d870706ba 0x2fcc45085270de6 0x145421486e50386) (w 0x12f425f8683092a 0x16cc2d782d90336 0x22cc2d086010bee 0xc74191831b06f2)) (q (w 0x2acc4438325117e 0xec40e1c0a510aa 0x29442a8ab3110e 0x9bc5378dcd1156) (w 0x2c725f9c0a510aa 0xb1417c8c2b01f6 0x30ae44a83791166 0x30aa622c02d0339))) (q (q (w 0x30ae5f9883f0bb2 0x373611882350b61 0x30ac1628de705f1 0x17662ec8bf3107e) (w 0x230a5f9c2571219 0xec0a44c2b919a 0x14546844ddd8296 0xec42e088aa9a13)) (q (w 0x1dac23d83f90756 0x13445ab855f0e6e 0x13c444384931b7e 0x18042fb83d50faa) (w 0x1ab4450886f0c0a 0x228471083791166 0x22ac5638e089bcf 0xeac5f285c9110e))))) (q (q (q (q (w 0x18040f683fb031a 0x172457888aa97cb 0x3816300818d03c2 0x9bc5f280690249) (w 0xf344d084e097cb 0x1f54084817517ca 0x22525f2c0a510aa 0x379c3568be5146e)) (q (w 0x122433a86f3117e 0x215445086030c02 0xad404d82b70cb6 0x209c110821b014a) (w 0xc9c48645d98bb2 0x37dc42a4be5863e 0x1fb22ecc5d9014a 0xf545344de78762))) (q (q (w 0x37de06c875094d3 0x3826357851b0d89 0x22fc1928a99107d 0x9bc1ba831b19de) (w 0x233270cc0a510aa 0xbca710c0fb15ce 0x252c2744e238212 0x389e137837a9c4b)) (q (w 0x13bc2bf86a91c01 0x25cc45087d50212 0x15fe052885504de 0x38062728c67023d) (w 0x29442a835f0afd 0xdd418d8c568aff 0xd7c052885504de 0x315e05288550faa)))) (q (q (q (w 0x9bc3388dcf14dd 0x21542ec8c57107e 0xd5462a4c57814a 0x2eac339c67318ab) (w 0x22ec15d82b70136 0x294110821b18ae 0x225262bc57f112a 0x26c15b857f1756)) (q (w 0x29410d82210576 0x1ba405a8aa08137 0x78403585d50e12 0x171c1d583d507f6) (w 0xd641ae88ab0e72 0x6340c98195031e 0x373c16d82dd06ea 0xadc33882c5107e))) (q (q (w 0x17dc110821b104e 0x9bc43786050c02 0x21541bc88b30bb2 0xaf42bf8895014a) (w 0x57c1be41e198ae 0x29442a826f0577 0x7860f082b10f6a 0x19c40f08dcf1395)) (q (w 0x29442a85d918ae 0x22ec339809a83c3 0x26e2bf889503c2 0x78602d81f303b5) (w 0x1960ed80650305 0x18040fa81ef0b85 0x28da0f9c09b0c0a 0xf542e9857f8d02))))))) (q (q (q (q (q (q (w 0x29442a809b037a 0x22fa2ecc3791166 0xfb468d84df1342 0x1aa468381cf0ea2) (w 0x12840528855082a 0xde404d84eb00ca 0x19ce2ec88950442 0x1bfc28a86e91309)) (q (w 0x59433a857d0af6 0xac43da848d08ea 0x22ac571863d1176 0x180c30381f503e6) (w 0x9bc3008415081e 0x19cc450809b037a 0xde445980a510aa 0x19427687d48ce7))) (q (q (w 0x8842ec88950ce6 0x1e42032c09b06f2 0x7bc2e445d98e7a 0x19c42ce467383ea) (w 0x5d408f8c5b0b92 0x79c244818d0faa 0xf1c3398827056a 0x86c008806100be)) (q (w 0x2941378601081e 0xde404d81e1037a 0x76a02fc0650442 0x884455805f03e6) (w 0x350202fc3790136 0x1f5408484e506d2 0x1aa411080a5044a 0x2fd402f8af3112a)))) (q (q (q (w 0x6f41bc88b3082a 0x7cc455405f8136 0xadc31e8ae303e7 0x88410d805f1176) (w 0xde4459809b037a 0xf5444a405f814a 0x2bc43ea82b589de 0x26c0de81f300be)) (q (w 0x38620f9c3791166 0x381426886710dd2 0x22541e385d50926 0x6343ea84ef056a) (w 0x76c0f581e70022 0x17c0f98827056e 0x9bc20782210436 0x22cc04d81bd014a))) (q (q (w 0x2284032888706f2 0x6341e385c680bf 0x209c0ed81e70022 0x1804207822103ea) (w 0x26c0de826f0c0a 0x1946e8806506f2 0x7cc0e188aa83e7 0x7d6320890c8387)) (q (w 0xffc389816500e1 0x70c236800f06fa 0x24740cd8977092e 0x7741d883d90b66) (w 0x221c137886f0bee 0x2b8c22385a100ca 0x29442a805f15e2 0xde445981f31156))))) (q (q (q (q (w 0x266c413809b037a 0x22ac04d81bd04de 0x58c02f41c383e6 0xb92338c0a510aa) (w 0x33c65685150a3e 0x221c300860705da 0x17c0f988ab00ca 0x26c0f781c3107e)) (q (w 0xc6c338837c85cb 0x29442a826f05ca 0x57448087d485cb 0x8841bc809b03c2) (w 0x1fa4374857883c3 0xdec12b82ff0e7a 0x1840c881e106fa 0xb9441381db03ce))) (q (q (w 0x17dc11081c3107e 0x194443826f10de 0x17c5788ae3088e 0x7cc45580a510aa) (w 0x26c0de83791166 0x1861928d7e80bf 0x299a032c70d0e61 0x11cc2bb409b8a32)) (q (w 0x29ca0e1c555014b 0x17c52641e187aa 0xb9614687b483e7 0x4821bcc35f0de1) (w 0x1834486467181d2 0x2a5c6fb46738c1e 0x356c3a846758242 0x12f248ec125152e)))) (q (q (q (w 0x1040db49858762 0x293628c85769397 0x2d12571c51f184d 0x312c2d74bab86aa) (w 0xafc16d4c4b8b66 0x156432386ea98af 0x341e28d8c0c98b7 0x157c2684dcf8762)) (q (w 0x1e026e8c3d50932 0x2e9423d4df78e0e 0x7041ef8af0974b 0x38161ac8bf687bf) (w 0x1804303834f18c5 0x37ee37b8dfa98c7 0x179a70cc14f0a05 0x14ec2634e298d4e))) (q (q (w 0x38b6657890c9c57 0x38be22086430ccd 0x1454718c3490dc5 0x38d614583749c67) (w 0x38de35784fb0d89 0x38e635883210d8d 0x14e47054e3b921a 0x38f61a4838e9c17)) (q (w 0x1b9271fc6450e71 0x8b44864e418636 0x391601387089c87 0xbcc723c06307d5) (w 0x392620a81d109ba 0x171a725c6ad1489 0xdd247ec8ab11fa 0x393e1938e4d850a)))))) (q (q (q (q (q (w 0x3946333822f0cc5 0x394e3a387730a4d 0x394a72ac3af07f1 0x14742be4e57884a) (w 0x181430085c69cb3 0x23f61d588fc9cb7 0x198a72ec6111b75 0x397e30886c50842)) (q (w 0x22ca730c44507f1 0x11047304e638d4a 0xd741ac873a9cc3 0x297652e88b29ccb) (w 0x22fa733ca7d11b5 0x6f452e4c6398c6 0x39a617d82f30d4e 0x318c735caf910a9))) (q (q (w 0x4241b482fa9cdb 0x88473688950d52 0x2d5a736c7d5044a 0x1be445d4e6f8926) (w 0x5dc02f83951cd2 0x35b44554e698faa 0xc6c6f688bb150e 0xe541c68e690df2)) (q (w 0x5dc356805f15a2 0x2472734c2c50faa 0x2254277810916fa 0x24763ea81771cd2) (w 0x1d42734c3410719 0x1f540928a9719f6 0x318c48e8e6c99f7 0x318e06c87d4923b)))) (q (q (q (w 0x22ca736c0e50fa9 0x1bc52b83fd07aa 0x118c24487b50512 0x180c37986770cf6) (w 0x22ca738c05f0c02 0x266c6f381bd1c0e 0x221c72d88ab0bea 0x103c30184f1078e)) (q (w 0x6dc41387d50c0a 0x20fc10d81dd0516 0x2b9c46d4e078cb6 0x27ac2ea8681037a) (w 0xad63ea863d056a 0x381c0f58e6d144d 0x13740de88270516 0xad445986a70bce))) (q (q (w 0x181420a860307d6 0x19d4265891d0faa 0x1fea26ec8550faa 0xec44f58af30b9a) (w 0x124c45985a11b7e 0x17bc44385ed1156 0x39c433b8e0b104e 0x18042fb86030de6)) (q (w 0x247441f805f10de 0x6ec0fe4675917e 0x76465c85eb00ee 0x381c45988270d4e) (w 0x1f5402f821b056a 0x22ca15ac011123a 0x209c1448ae11c52 0x17403980770f6a))))) (q (q (q (q (w 0x137415a8125147a 0x21543ea86050c06 0x132401c8126856b 0x221c29c84f101da) (w 0x1f5415a8ad31bda 0x215433a88bb117e 0xa3c4b842b59142 0x1f540ae81750f6a)) (q (w 0x19d445d82b509bb 0x387a15ac8a110aa 0x49454b8d5b06d2 0x2154112822109ba) (w 0x1f5408486a909de 0x1bc6fa85f089bb 0x19d6413828914ae 0x4846ad8ddf18d1))) (q (q (w 0x1aa42778125152e 0x17b40b587d50212 0x118c24487b50cea 0x22ec37986770cf6) (w 0x17c300860309ba 0x247441f88550faa 0x228445f82b5112a 0x137601c84c8856b)) (q (w 0xad233acc630ea1 0x36c467d47fb9cd6 0x13bc084816b1342 0x22843ea87fb112a) (w 0x101a15ac2b510aa 0x150466c47fb888e 0x6dc2e349eb8dee 0x1804207821b078e)))) (q (q (q (w 0xb940f54a578c0a 0x295c70e806900f2 0x22ec54388ab104e 0xe3418d81f30df2) (w 0x2474356817700be 0x221c56982f3037a 0x1f546fd88bf09e2 0xb947248a5c85cb)) (q (w 0x221c56982f3037a 0x1be445d84cb09e2 0x37ec45f8ad103e6 0x28f433a42e58faa) (w 0x1f541798a970242 0x28460798a10923b 0x24745698ded110e 0x2a1c28a88ab05ca))) (q (q (w 0x1be418d88bb0d92 0x17c56881f3071a 0x37ec45f86ad02ee 0x356c33a41f38faa) (w 0x4240928a970242 0x5dc0f9889509de 0x7ce45082b50faa 0x2b4c6f68b15110d)) (q (w 0x175215ac2c50faa 0x532172c2f3037a 0x122433d4675807e 0xb1446a87d49143) (w 0x295e28a81c2923b 0x9f41388d651999 0x25cc0b18921168a 0x21bc2fb8a5d86be)))))))))) (q (q (q (w 0x2b4e0f98555178e 0x2b9e2bd84750f69 0x2152569cad3104d 0x30aa569cad3123a) (w 0x7cc631c55506be 0xb1415a8d331166 0x39c6a242b595a6 0x221c46480fb02d2)) (q (w 0x1f5415a885513be 0x7cc2aa84cb0ae2 0x2b4e34085d0856b 0x2432634c63d148a) (w 0x2e6c6b28cb98886 0x24843788b450646 0xd7c6bf897302c6 0x155443785f7178e))) (q (q (w 0xad615a883f03e6 0x33ee3838749065d 0x22fa6efc3490df5 0x196c6ef4ded8dea) (w 0x237a6efc1f30ae2 0x76470f8013010a 0x22cc07486a70426 0x147c6478515110e)) (q (w 0x22ec37a88bf11ca 0xe341ca831b1bbe 0x106469f87b502e6 0x21540f9855500be) (w 0x6efc7d5056a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,990911778010693765),(6,222108194734179),(7,1769950938648330244),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,792726454291046533),(40,56631425687559),(47,1925297),(48,68725986828341),(50,1328598175166021636),(71,66498963782546636447826053),(77,2535576054278599099717986134999084),(78,436896998047211552),(82,62128917299292),(85,7674638250120938897544),(99,119859250946199),(151,986386184996552851),(158,53332488675408),(189,218259904036963),(190,224307217989731),(191,213861857525859),(192,9445872495206566863053),(193,972895731307823239),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(215,12148121733),(219,810742502202318980),(220,1026915284316102788),(221,1026919682631049348),(225,62128917282903),(226,1324083581899038726),(227,1324114368627269638),(237,1035923583082487942),(240,62129320009815),(249,1925216),(250,18777597050402363529304283675741339692),(261,1071984270167023791),(263,62128648724528),(265,1040435978668089431),(266,1769972931565568044),(285,42540427909024748703890405990354649232),(315,4362461201),(331,8633945523490613698722),(346,15771295809),(349,35738154827793),(353,1787960941393371154),(370,855766399955296326),(376,118209446748295),(377,12752044182),(381,135252682383510),(387,553978492321488944),(390,9298023808193998979227),(394,1108009767241474203),(395,563017031214342189),(396,1126004373065261210),(405,14314961665113761153068),(408,37480611392548597437677612),(410,1053948428361777314),(414,1139539361270186146),(444,7382745153),(447,1008926177124515935),(460,80273342496835),(464,15053034108739421585474),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(477,11953940565911115702276),(482,125358554316997),(483,116561924366468),(484,125358017388676),(485,125358554259588),(495,463926292795170823),(496,12027736550504854511622),(498,8191327264457945718919),(501,117661570228358),(502,126457663250566),(503,9445872508950864920789),(515,15053020595190753755202),(517,923326993851793540),(520,932334193106534532),(523,986377388634980484),(525,119860593524899),(536,1153060606586691772),(548,4058707082415199346758),(550,135251876823103),(551,7584014415),(568,123314603042287727034376258),(579,8892253978219376681096),(591,1013428127954256020),(597,12953493525),(598,981902380739747986),(620,77380587593332632860598448),(622,8117540287059636330629),(624,999917878962077846),(627,8744567407048492089396),(638,53332421533776),(649,1126021967399051411),(660,12839492372788973043793),(685,53331683303456),(703,6644490305),(704,9335178524913900683425),(707,9335178533710866424028),(721,68726255427661),(723,9224480048822248685746),(730,9445746396616225054880),(748,1652879341253935148),(752,71939646596776409689276550),(754,130298906689572),(782,13429734148748914294828),(783,13429788193594314162220),(784,13429788191944442740780),(792,8449626711987856973988),(793,1135039063399366860),(794,1080994217999302828),(795,1135039063399170220),(796,5192920853161189796119410466488524),(806,13503521126143398363182),(811,131957436039342),(812,131407076245678),(824,972894628239057046),(825,2292182188181463838263381710028846),(826,8117454704923626340485),(830,563017031214440493),(831,1153060605781024817),(862,138555311210682),(869,68726725247036),(870,563000534513369133),(897,1751936540138848260),(898,74356280566222827522080855),(899,1751958533056086060),(900,1787965337157812228),(901,50583374045204),(902,1823994134176776196),(903,1842008532686258180),(904,7748447747163028619411),(906,1787985130246430726),(908,3252501),(909,972895730300928153),(910,3318037),(911,113811198795911),(912,77380587521266241387331744),(913,3350811),(915,3219749),(917,3350821),(919,3252519),(921,3350823),(922,14352044320389790793794),(923,14499618272979467206722),(924,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(929,609136625549358436971187585158),(930,3350833),(931,14794766178158820032578),(933,3219773),(935,3350845),(936,129202415255684),(937,3252549),(938,3318085),(940,3252551),(942,14942340130748496445506),(943,544758907138954726934582444164),(944,14610298737421724516418),(945,307042076661112988414421516332),(946,9335106467317849276561),(947,3219805),(950,1031423831812808851),(952,80273342496875),(955,756685010740740136),(956,1026900988382969956),(957,954843394345042004),(958,864771401797632064),(959,1134987379439861884),(966,1080944183911415920),(969,963850593599782998),(970,1035908187637710950),(971,83572682702980),(973,55531042119757),(974,1053969319149797526),(978,981901280825409620),(979,1008886589873487968),(989,68726255394893),(994,69823657410009289765077124),(995,810728206269186100),(1005,68725181653069),(1007,1139516820744937641),(1009,2150175604046954945973990468165653),(1011,116561924366501),(1012,123314344747336099095494722),(1013,1013394038865428616),(1014,463926291520200745),(1015,9445872508951536083125),(1017,1153060608197435573),(1019,1153060608130326709),(1021,123314529255307582965866562),(1023,633901768398830479985848262697),(1025,7933050304136087781508),(1026,72544293960510362747142292),(1027,69521204589670400624230553),(1029,633901773527669423098173849748),(1031,454892702778163205),(1036,54429382639636),(1048,486444288650321940),(1059,864775251229179968),(1070,454900949786730532),(1072,454900949786730537),(1074,2150098844208105591415719610859524),(1076,2150098844208105591415721020260358),(1078,8412530547011919970441),(1080,887298197302730884),(1081,26391030824977),(1083,486444289120182308),(1085,1044962122311188646),(1104,77380144857966263972266129),(1121,56631157776466),(1122,1139548160517644476),(1123,8389378110),(1124,51682885672982),(1125,563009333223923780),(1126,6308913214),(1127,1044962122311188649),(1128,108313439240333),(1129,1153060608667254963),(1130,106115020243097),(1131,58337681405923517195878537),(1132,1071984270166614182),(1133,67077793439806),(1134,77380144857964065217847501),(1135,8117549265121833009292),(1136,51682885394454),(1137,633901773527669425848832401556),(1138,8389361724),(1139,8744711522236567945300),(1140,1153060609405583580),(1141,60480052568134),(1142,8302025742199402438809),(1143,13540387581146570522690),(1144,55530907795492),(1145,9335137996365948010692),(1146,8389509214),(1147,60479448473622),(1148,60479448473670),(1149,8389509182),(1150,4787230566591430161049923623878725),(1151,135802303979668),(1152,815239503753166984),(1153,127006345150630),(1154,869278850789572744),(1155,626473224678613065226743316512),(1156,67626743660580),(1157,9445872508951536042172),(1158,262470492037476332793191841836),(1159,121510263562405),(1160,117110606307475),(1161,1153060609606778941),(1162,8301994206003068993669),(1163,990910129817165977),(1164,135252682129555),(1165,77380587633869427754893516),(1166,15772164277),(1167,633901773306272447823716139170),(1168,53332153073729),(1169,84122639433780),(1170,62129319952446),(1171,1139529467276443796),(1172,12617949332),(1173,1053947328648847525),(1174,1071984270166769830),(1175,16980025492),(1176,869299194305052817),(1177,104465350074518),(1178,16980287669),(1179,98409847750676),(1180,1134990675491397717),(1181,6641553030194527731764),(1182,7895931627206777421888),(1183,88520954478656),(1184,127554691555464),(1185,1153060607592603709),(1186,1013428673683046536),(1187,6308978750),(1188,77380587593335931865440464),(1189,14161330326),(1190,6308741171),(1191,1139534415481462938),(1192,77380587521269540660576461),(1193,46733808001044),(1194,1153060609606820021),(1195,633896030576569881606447734944),(1196,118209446723734),(1197,14429741209),(1198,1153060605781213337),(1199,8389492796),(1200,15905824828),(1201,972865490711019653),(1202,9076816018191838306482),(1203,53332153090118),(1204,53332622934081),(1205,53332488675393),(1206,2271904730338006202848682145497134),(1207,90712930852902),(1208,4362469408),(1209,6510092336),(1210,83572547723273),(1211,262468981064678267941168398340),(1212,2150190453584585897409895756611588),(1213,5192923331761462141452026243301538),(1214,8389378113),(1215,563003286044147789),(1216,67627213692964),(1217,12148048020),(1218,55531042127892),(1219,9335097462319832735908),(1220,13825794191),(1221,454917442998018089),(1222,486444290798026772),(1223,486444291267928132),(1224,70427898945374174525563028),(1225,1108009767845683387),(1226,16980025491),(1227,16845094974),(1228,16845889630),(1229,454892702644117542),(1230,8855301951524280041616),(1231,16980025477),(1232,14966300737),(1233,8389492828),(1234,9335160511064878760114),(1235,90713266470932),(1236,486444289657053225),(1237,1139534415213011092),(1238,1026926273861558336),(1239,508960090515308561),(1240,55531511914578),(1241,1153027620096827559),(1242,414377898519330836),(1243,91811972677640),(1244,9445602263833211363488),(1245,55531042029576),(1246,6510313504),(1247,1026919676791791668),(1248,302091223419751159162976346156),(1249,563017029805252677),(1250,954847243642388564),(1251,12617949348),(1252,70730683861146836583899286),(1253,810742502202318997),(1254,8634116660276118233255),(1255,12818792558),(1256,62128917102600),(1257,62871263824369476659413128),(1258,125906699329709),(1259,131957436039345),(1260,563009333223923732),(1261,67627213692996),(1262,8633945525140149616802),(1263,117110941851801),(1264,12147916837),(1265,1053946228801650850),(1266,68725651431484),(1267,563000536661000252),(1268,55531042111558),(1269,139104060448961),(1270,4169419059958408093734),(1271,382843355278901268),(1272,103366241173637),(1273,99517749108884),(1274,8117414157133011886213),(1275,9335097462319832473764),(1276,436895898602676292),(1277,563003285842878496),(1278,972894631594459229),(1279,8560320698775009263749),(1280,1031427681311695017),(1281,563017031214735452),(1282,454892702174330888),(1283,60480052568151),(1284,7674638263316085088398),(1285,68725651243059),(1286,135252682129459),(1287,72845455256526777146785932),(1288,1031445275444158597),(1289,4362567712),(1290,8389402686),(1291,963862685744357416),(1292,1126035161941188755),(1293,594278926303732231058777817224),(1294,936832844864536709),(1295,519992851986659190216317894803),(1296,720660062952030231),(1297,66498779058364432614293574),(1298,999917878962200729),(1299,720660063086346249),(1300,292766963879641105),(1301,67077793366063),(1302,1044961022799618212),(1303,990910679572062229),(1304,68010194893611054185111712),(1305,1044961022799282285),(1306,8188051521),(1307,8187994177),(1308,1035926876180766772),(1309,14647138180723541983236),(1310,972869339471618183),(1311,104464745554007),(1312,495452589698629654),(1313,5192923326925279062997258722361504),(1314,67077793439838),(1315,12886466733),(1316,117657945956485),(1317,74357239914028594649227462),(1318,563003286044237904),(1319,118761685827731),(1320,55531041751060),(1321,8302025731202809495692),(1322,563009333827960868),(1323,121503618965591),(1324,869298644079460476),(1325,1062975421308764229),(1326,262472608248006008349324165161),(1327,68916889132202542184530068),(1328,135253286338695),(1329,131957435981998),(1330,8117414164280978440340),(1331,33551491928950896100589612),(1332,56631157776422),(1333,7969961801733610061959),(1334,1080990366486618164),(1335,4362567728),(1336,7969808689242353901701),(1337,62129320009798),(1338,9445786914166779691168),(1339,9445818461905300504736),(1340,62129655570480),(1341,77379554490089513994952849),(1342,67627347927110),(1343,414377900465856583),(1344,77380144799408473029337248),(1345,9445818456959042035872),(1346,9445746396066469306528),(1347,563017031214735420),(1348,9076870067985174544455),(1349,9076838540034976899143),(1350,12818817118),(1351,563012082606833700),(1352,1134991228871344213),(1353,135251875913751),(1354,6644547646),(1355,972865490711134341),(1356,103366241058969),(1357,9445840957362442461344),(1358,77380144839928223479644320),(1359,127006345150639),(1360,56631157776406),(1361,9445872508950931742893),(1362,1153060609606820028),(1363,1139548159779283132),(1364,77379886400860856299815057),(1365,9076811516241478590614),(1366,66498779337617297264885796),(1367,103366240837765),(1368,54432000286740),(1369,1058463014783000629),(1370,1080990368634101844),(1371,8389320766),(1372,1324083581899038729),(1373,9076843046387410083975),(1374,62128917086216),(1375,7969952809929397239961),(1376,5839167510),(1377,124807187701924),(1378,62126970511368),(1379,968391031027835033),(1380,1044928033289609351),(1381,8892371100950437871782),(1382,8449626707038779580580),(1383,43985028849681),(1384,12818817111),(1385,67627347927078),(1386,127005539614855),(1387,1107991073597341844),(1388,1031423832416747653),(1389,135255970693295),(1390,135252078354582),(1391,76473819410092127646138518),(1392,62129319575569),(1393,815220258809585749),(1394,127006345175190),(1395,1058425083779596320),(1396,10066845735),(1397,1080943079768596521),(1398,1035933473250533440),(1399,1153027619224289430),(1400,56631627399206),(1401,56631627538470),(1402,1139540462862303355),(1403,9335043396576530505822),(1404,8389320769),(1405,9298239956233342033961),(1406,8855391997672062066729),(1407,6494006103054195196039),(1408,8855464055267173736489),(1409,9335065929974743187604),(1410,9335106449725394895010),(1411,9076870068535266418886),(1412,9076838540037124833391),(1413,7969952822021810364549),(1414,1130533264211607716),(1415,1135032458745126981),(1416,564567156693371961605902041236),(1417,508942496181780497),(1418,959366238378991749),(1419,7785287196512965771396),(1420,77380144799411771899838671),(1421,7859263343234412232836),(1422,56630687973398),(1423,756688860172288040),(1424,810732055700734004),(1425,62129655119889),(1426,7342619381939397869702),(1427,454896551270432809),(1428,1153027619291521184),(1429,62129185644621),(1430,121502545199136),(1431,990909030103941189),(1432,4612194980714644938793),(1433,8412674663849263308932),(1434,1080994217999302821),(1435,382843355748802580),(1436,131399223705648),(1437,62126769381408),(1438,77380587534779238151790760),(1439,8633945523490613641361),(1440,869298093987987519),(1441,609139043400997661833436709030),(1442,6510305342),(1443,7822234720708013883476),(1444,1139540462862303411),(1445,9261373529272213880982),(1446,53332421550112),(1447,1153060607593250939),(1448,508942496047636512),(1449,7584178224),(1450,7859209291242790887558),(1451,563017029335531597),(1452,2435204416456364179460),(1453,50583642480660),(1454,10773348927599706152964),(1455,53332421550148),(1456,831924723608170158329017245737),(1457,1153060607593251003),(1458,307041169708493863709275947074),(1459,75869171951797976918310974),(1460,1139529467276443829),(1461,981897982156210240),(1462,76472675504756587238244432),(1463,7674638256168252801157),(1464,9076870068535266394247),(1465,76473782525615021933346836),(1466,130299712094288),(1467,8188051515),(1468,794683),(1469,7584178256),(1470,7969961813278951940243),(1471,66498963705999737238995084),(1472,563012082607071317),(1473,138553766846531),(1474,16912310332),(1475,68727060865084),(1476,37782916774043436552929324),(1477,76171182081789450612244640),(1478,103366241058964),(1479,8412706206641659478157),(1480,68727060865116),(1481,3800484178484821090336),(1482,68725651243067),(1483,8187682863),(1484,887308094182588581),(1485,6308634671),(1486,91882494784757880850841616),(1487,307042983687519092713074475052),(1488,277330607695589446404865884176),(1489,486444287844851717),(1490,2271892347914856037619194541916176),(1491,307042983687456031321362907180),(1492,7181475876),(1493,12818587739),(1494,8301994206003069091976),(1495,68725651284027),(1496,59380540940356),(1497,68726255534157),(1498,59380540940324),(1499,56631426277455),(1500,626468388717372965990725599380),(1501,139101174407332),(1502,55531578957860),(1503,1157493281471881280),(1504,139102516584612),(1505,1153060607593250995),(1506,876638),(1507,6308765755),(1508,106115020128404),(1509,454917444675936324),(1510,990910129817288852),(1511,1153060609606778989),(1512,67076719501344),(1513,68723839295520),(1514,37782953708079925550268453),(1515,563009333827764284),(1516,53331616120840),(1517,108312969494662),(1518,4612140933121606918180),(1519,4501446957881608257557),(1520,184668476852469765),(1521,130857387729065),(1522,2535563670948496279326200072478766),(1523,118210252152982),(1524,14966300734),(1525,12818792542),(1526,12684599388),(1527,53332622934033),(1528,14610325770565971460142),(1529,2251609936497372893390938420232236),(1530,126457663250599),(1531,7382483003),(1532,1107989973883478039),(1533,4612194984565687156772),(1534,2271899778577775274351287710793772),(1535,2271899778577775274351287710793789),(1536,15053047628335000698926),(1537,14905446628855839596585),(1538,9076883579334148505775),(1539,981902380337037398),(1540,14295769269),(1541,2150168177918171692144604718940204),(1542,50583642480708),(1543,76473266007791356970631330),(1544,14905473675745324285998),(1545,116004651442244),(1546,16040018014),(1547,110016824881920224040419396),(1548,9445872508951535780027),(1549,14942340134597927993410),(1550,14610298741271156064322),(1551,9445872497403442266260),(1552,563012082606932016),(1553,1080987069898653895),(1554,8892384591956164354210),(1555,815220258809544789),(1556,72845455265533976401526924),(1557,56631157776446),(1558,68726725247067),(1559,9335178522162772680869),(1560,68727060881470),(1561,138555311235258),(1562,508966138433806377),(1563,584377824689863841435209760933),(1564,8117490733720645304465),(1565,8634035592734449189026),(1566,131957436063918),(1567,53331616104480),(1568,15089670863666976956420),(1569,20771479616327491387610388546950692870),(1570,10773132750418941878293),(1571,56631426162767),(1572,10847149439983603220486),(1573,88255311515560969450618884),(1574,563017030878896181),(1575,38884482953724090928020864300525830295),(1576,138555311210687),(1577,981902380739747991),(1578,11140587543),(1579,32989308690468),(1580,62129655570512),(1581,67077122302031),(1582,563012083211083824),(1583,9335065929974743072916),(1584,9445872513900143747292),(1585,56631359103041),(1586,972895727750684820),(1587,126457663250569),(1588,62129319952422),(1589,1044961020786016365),(1590,9076770959651415163015),(1591,130298906689604),(1592,9076798002144061571225),(1593,9335137997463043195040),(1594,62128917299232),(1595,9445818456959444689056),(1596,508966138030718993),(1597,126458804101254),(1598,62129319985231),(1599,62129319977025),(1600,972865490711117959),(1601,62127776063527),(1602,7674638263316085088392),(1603,9335178527112722612397),(1604,18777495608639855208526839753340338220),(1605,7121298999746791473297),(1606,463922444504711231),(1607,68726389743703),(1608,61661563169435711748235396),(1609,756688860038086696),(1610,1062977070912282788),(1611,116004785676310),(1612,720660063086321797),(1613,62128715882575),(1614,815243901531111464),(1615,129207046414517),(1616,9482761484151062667409),(1617,1139534415213011140),(1618,1013430876867567764),(1619,9445872506202488479932),(1620,15369412781),(1621,125906229543045),(1622,55531511914516),(1623,52232909922324),(1624,16040583293),(1625,990910679573217413),(1626,1031449123063652486),(1627,972870438983245957),(1628,2251609936497483573855380341899308),(1629,8117526774614507036806),(1630,127008962560169),(1631,9445746397716005191833),(1632,1139543212715376833),(1633,62128917299217),(1634,7248584771),(1635,8302034753247350751377),(1636,76473450434700800018350225),(1637,6510272579),(1638,2150175605558518084890695901233196),(1639,4362469393),(1640,9335065929974743187652),(1641,14026326084),(1642,8523368657784919343254),(1643,563003285440069692),(1644,1153060608667254977),(1645,9445872508949119705241),(1646,119860593524888),(1647,71637304411861567680061588),(1648,76171588009256407979933851),(1649,53882177339442),(1650,9335178527112722751676),(1651,66498889919009148279898245),(1652,119859586490514),(1653,9076770979996205965462),(1654,6235720156976914792593),(1655,140754468823228),(1656,292768063391268881),(1657,9076798002144061571207),(1658,1080994217999245484),(1659,9335137996365948010660),(1660,70126147164364328817426564),(1661,37480611406061045989883948),(1662,1139543212782297220),(1663,1013428673683030152),(1664,1139529467276443801),(1665,139102651064473),(1666,309517956776590750106926620691),(1667,68725584339012),(1668,121510061416542),(1669,76472860125378542650794137),(1670,1013428677710069908),(1671,77380144848956864553558185),(1672,968373436022988947),(1673,990910679572709523),(1674,8302007728900203028615),(1675,1044962122512498852),(1676,18777495625973433720823837405930176548),(1677,9335065929974877429893),(1678,62129789476881),(1679,1135039063399170237),(1680,508967236401635369),(1681,562985691106394148),(1682,7382720599),(1683,262472003526792244406432153644),(1684,77380144848956864486310063),(1685,128108541542441),(1686,959366236768223379),(1687,1107983376009314367),(1688,9076798003793396162710),(1689,127005539770518),(1690,792726454290980997),(1691,8634089656273022886021),(1692,135251071516819),(1693,563017029805056045),(1694,1013428673683046548),(1695,6510329873),(1696,135254091743382),(1697,76473782453557429774450736),(1698,67707742059733873673289876),(1699,9335137994716412084412),(1700,1013431976379072665),(1701,968378385436033174),(1702,91816133935174),(1703,91269532434526),(1704,1153060608667312321),(1705,1022438075987951764),(1706,123160269398222),(1707,959366238378950809),(1708,972885831676248197),(1709,972895727280791687),(1710,1135012671898681519),(1711,1153060609606721724),(1712,1153060609606721597),(1713,131957302001805),(1714,53332622811168),(1715,1044931881915850887),(1716,5839003670),(1717,17946728128607861300258957993254961196),(1718,1031423832416788613),(1719,9335065929424987136153),(1720,116010624778388),(1721,12953493657),(1722,9076770979996205891737),(1723,131956831281231),(1724,2515281262251981731508037960171586),(1725,14832083004),(1726,55531914567716),(1727,6510092348),(1728,262463237744553761983627837444),(1729,1130524467044843668),(1730,9076870068535265902742),(1731,1108016365720871081),(1732,9335097462319832539309),(1733,689133216293068936),(1734,1139548160517701693),(1735,59928753053766),(1736,130306356584580),(1737,8412679160296561352741),(1738,68726859505751),(1739,609136625549358436973200851078),(1740,761196308224704647),(1741,1134986279256858705),(1742,596758434119235748101247860910),(1743,5132034008152693178367945173385366),(1744,8892402627796626940069),(1745,32038674249289998237229062),(1746,62129789739056),(1747,1008926177124515936),(1748,262470492037476332790507159556),(1749,139103053660312),(1750,53332153065540),(1751,9445602264933595480209),(1752,122060287959187),(1753,77379554481079565961142425),(1754,1067474069577007252),(1755,67103352950413652806238343),(1756,118211661512857),(1757,262472305979671137239970709570),(1758,67077793480783),(1759,5839142991),(1760,247617931981227830882779701269),(1761,2435204417556077133828),(1762,13503521126143398363185),(1763,2150158272886700103058918511525892),(1764,9076870067985173766183),(1765,1153060608667295932),(1766,55531914371117),(1767,68726255476821),(1768,6912958551),(1769,68725987008574),(1770,105011749855319),(1771,9445746397715736731808),(1772,3394583752918373408805),(1773,117661570228361),(1774,990895282853200005),(1775,15772139607),(1776,454892702644117512),(1777,589329282504707858800415850583),(1778,1108003717779865753),(1779,463926292661051433),(1780,62129319977008),(1781,972865490711134355),(1782,1157557611157528700),(1783,972865490711109768),(1784,83020040880215),(1785,309521885859214903958502326316),(1787,1643872141999194156),(1788,6510313552),(1790,14832607357),(1791,20771479616327491572077834781940203566),(1792,40878426359450087458638480498427609236),(1793,122106119944511073196294188),(1794,7382507579),(1796,68726725238869),(1798,454892702644117521),(1799,71335183677961894102401192),(1800,1058473471150293160),(1801,26391030841361),(1802,549493036447842323),(1803,963883583310864535),(1804,36875705900513246224834593),(1805,720660063086248069),(1807,9076856534641404854404),(1808,91265774018583),(1809,118210252030105),(1810,9076798001593164546198),(1811,97311141642272),(1813,1013427028241186964),(1814,17614197983535865760865219207527497748),(1815,62128782958640),(1816,1139548160517701825),(1817,1139548160517480541),(1818,508942496182009897),(1819,68726725271643),(1820,68726724976693),(1821,20771378196846996932004104412875571244),(1822,1153060605781328048),(1823,14610330274165867102252),(1824,1153060608667254845),(1825,2150158270771006118243477641109550),(1826,14647012043646870560774),(1827,117661570228375),(1829,68727060881502),(1830,508942496182009901),(1831,563012080190865453),(1832,62129789599789),(1833,307041169819187842248950251586),(1834,55530706542662),(1835,307041169819187842248950194242),(1836,436895898468458528),(1837,129207985799332),(1838,20771479616327491793506325358654898242),(1839,563017031214809165),(1840,6375989316),(1841,135805458374758),(1842,1819512527936544812),(1843,508967237945180222),(1844,869299193835290784),(1847,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690463,get4 s2690463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37d645d86f512b9 0x18043038e330385 0x375445f8df503e6 0x7cc3ea805f1bbe) (w 0x243215ac2b510aa 0x1f470d4dd58a32 0x15ec23487e89bbf 0x7cc43785f70af2)) (q (w 0x94c12b85d09beb 0x381e0b181f29bf7 0x48a705c92f117d 0x35fc0f94e1b81da) (w 0xe41e34e1d90aa 0x48408e84ed1c53 0x2b9a207c7d5081e 0x171c207815d02e6))) (q (q (w 0x33c0c681951156 0x181430082dd05b6 0xad444a81f30faa 0xbdc41f82bd1c3a) (w 0x1f5408486a917ce 0x38ce41382b5112a 0x392602f815d1cd1 0x221c33d851f1bd9)) (q (w 0x118c23c89171176 0x39242bc857b0a2a 0x1f5402f86010c06 0xd54719447983e6) (w 0x2b8c47e8cd69bdb 0x1ed40b9838d14b2 0x8844ef888708f2 0x17c3028601044a)))) (q (q (q (w 0xad444a835503e6 0x89670e87d51bda 0x1f416e80cf1209 0xbdc0e782bd1c3e) (w 0xd5408486a905e6 0x1f546f682b5112a 0x896112883f1c3a 0x47403f8d3f0f69)) (q (w 0x33c0f987d502ba 0x1ed40b98cec88f3 0x11e42bd847511fb 0x11e606787d503e6) (w 0x1f52482c91d1c39 0xe24677491d82d2 0x22ac72d840f0702 0xb6c067818d032a))) (q (q (w 0x231c45f894d05ba 0x387415a88951c66 0x241441f8827044a 0xad444a87d50212) (w 0x103e69f88fc8703 0x29c274803b1005 0x7f40e8898917ea 0x34fc3da817300fe)) (q (w 0x106420a88090ada 0x1f540f9857100be 0xb840c6840f0d52 0x25343ea81f308f2) (w 0x20fc11282b5112a 0x42470e8381120a 0x89615a88950faa 0x15e428f80e71c15))))) (q (q (q (q (w 0x1f5464f88871c0e 0x20fc15a889503e6 0x181c2488b7285c3 0x9c45d343818c02) (w 0x179c0de81e713da 0x12e43f1851d079a 0x16dc45986871032 0x6541d88de71316)) (q (w 0x21bc30285f70c06 0x2d14533440f83e6 0x22ec2f488b30de2 0x15dc1b7846d08e6) (w 0x384437185150af2 0xc6c43786010c0e 0x398c207447983e6 0x225423c88ab1bce))) (q (q (w 0xc7419182d1056a 0x2acc4438325117e 0x215441382e1044a 0x7f415e89a6881f) (w 0x1dc02f81cf05e2 0x3643a884798faa 0x22543ea80cf01ca 0x73c70f45f7856a)) (q (w 0x287a300c7d505e6 0x1d442548603859a 0x88635486010442 0x37d40dd85ef1175) (w 0x359c00281fd02ba 0x1dc6cc8479039e 0x21bc10d82210092 0x86e3ea82d100be)))) (q (q (q (w 0x1f540ae816715cd 0x1f408e422183e6 0x86e11087d50436 0x86a110c3b3097d) (w 0x221c15a88950bee 0x215417082251566 0x22543ea8109081e 0xfa4274421b856a)) (q (w 0x39406c83810ea2 0xe02170c7d5019e 0x15dc1ff84e9096e 0x1a44e88473079a) (w 0x249445982e1023a 0x231c45f86f51176 0xe341cb83550ada 0x106420a86a9123a))) (q (q (w 0x22542b887d500be 0x86c112831b056a 0x8d4334405f83e6 0x10542b68a248437) (w 0x13b40f985710832 0x225402f88870faa 0x1454052405f856a 0x1f54084805e844b)) (q (w 0x19c202fc2b5112a 0x15740f942b582d2 0xec4478405f80be 0xb8628f88e483e7) (w 0x370a1c0c0d30e11 0x2324268840f80a6 0x255220ac0070926 0x2f2c25c44198de6)))))) (q (q (q (q (q (w 0x150460f4479876e 0x111c47a45f78de6 0x1abc3644601888a 0x373c20346058a36) (w 0x186436346078e1e 0x7b412681c68ce3 0x14fc5b5475183d2 0x1540f447b58a5e)) (q (w 0xd0c37b8b3c8fab 0x1b8c35586ea8fc7 0x1fbe37987ee9007 0x71a404c6b10d8d) (w 0x2d740d081eb0412 0x1ccc3a841a18ea2 0x198c45c4819880e 0x20fe1378392904f))) (q (q (w 0x68242ac28b03d5 0x3c386872d0e52 0x221e11881ec90df 0x214a44ac28f0cd1) (w 0x22ae2fc85ff189a 0x1d42459c5cd0de1 0x111c48648bb8b9a 0x22fe1ce88f5178a)) (q (w 0x23c6191819905c5 0x1bbc37884ff0ff5 0xbf23fdc70d1cca 0xe4c347891f1372) (w 0x23f602f86f70dc2 0x23d44638257117d 0x241628d8329117f 0x297a338c3270ce1)))) (q (q (q (w 0xd0452f491d8696 0x124c4c2495581ce 0x26e627f8a36934f 0x1d84392872f0341) (w 0x17340e349ed8e6a 0x1ccc0d04a1f83ce 0x2ace073892e8343 0x2b9e42c8ae3905a)) (q (w 0x5fc0be87250341 0x1a3427f89ec82ff 0x5fe43780bd02fe 0x36a20d0c31f1011) (w 0x230a404c3b3079e 0xf3c0bf49ed8926 0x14c21284930766 0x124c26889ed07e6))) (q (q (w 0x12ec25e80071192 0x2d4a0bfc9a70926 0x2f140bf49a78516 0x1fee38787fa82ff) (w 0x1ce24f6cab310b1 0x5a44aa47158e2a 0x2d760b4838c92ab 0x2dce6348ae91249)) (q (w 0x2b7a5e5c9ed0f85 0x7642f14adf80be 0x1b844cc8390983f 0x1aac5f582f69333) (w 0x61c1134c9f8d1e 0xbdc17c836506ce 0x9c5f04ced80be 0x9c01681ec97c3))))) (q (q (q (q (w 0x359e35f8bca99df 0x1d740f487311175 0x10542238027005a 0x2164291851b11ea) (w 0x5fc00388531ace 0x232424984d100a6 0x1d441af88b29177 0x9c413e87390e5e)) (q (w 0x9c0168cef03d2 0x2f1c459cdc300a6 0x5fc00388bb178a 0x232424984d100a6) (w 0x17fc2fe868c9177 0xb44255817e9acf 0x198a255c2d11176 0x12e245dc43f088e))) (q (q (w 0x37b624984d107e6 0x12e4268802f081d 0x103e00384931192 0x12ae25582d102fe) (w 0x37d60c7832305c5 0xb8c0f6836d1299 0x381e015803105be 0xc8c0f382550e71)) (q (w 0xd7c1ba86f105b2 0x344384870d1806 0x1fea705c00701a6 0x12f46fa84251c0e) (w 0x14c00388b28ff7 0x5fc41e882d178e 0x232424984d10956 0x63c11682e29167)))) (q (q (q (w 0x2dde35a8b769c0f 0x38467038b9b0e71 0x1bbc22386b3080d 0xfcc0f64e1d8de2) (w 0x38741b18739031e 0x7b2708cb771c22 0x10947084e1f845e 0x1c3c38484bb097a)) (q (w 0x232424984d100a6 0x38ce5e28e11800e 0x9c41b6873d1c39 0x1acc2238e5286db) (w 0x7aa724c6ef0de2 0x1cbc1f983d5038e 0xdb4724835d0e72 0x3f4719436d978e))) (q (q (w 0x29143a84e339192 0x351c39c88570e5e 0xafc18d822d049a 0x7a4426884f0d0a) (w 0x1fec16f82e303da 0xc0c983b90056 0x12ec25e85151c66 0x124c2688053000e)) (q (w 0x215a001cbc51192 0xcf43788d470c8a 0x213c39c824b06c6 0x15043f28195031e) (w 0x8d41974e5b80be 0x2532731c5b710c2 0xcbc39c82db06c6 0x188c33d4e698e9a))))))) (q (q (q (q (q (q (w 0x1e8c42b84890de6 0x287c137827f0502 0x215a50fc2090c76 0xb6c331831b1a8e) (w 0x149c34284290842 0x39a450f8d250dd6 0x2ddc72d8e63109e 0x124c2688053096e)) (q (w 0x1d345e286bf1192 0xf543a84a1f8a82 0x37b45bb8e5b1cc7 0x124c2688053143e) (w 0x382a50fcbc51192 0x2f1450f8ded978e 0x1cb400287750e12 0x134402980d1001e))) (q (q (w 0xc06988c90926 0x37046714a1f800e 0x124c1d883ad1012 0x37b44264ce381a2) (w 0x22cc5e28003143e 0x232424984d100a6 0x105433f8cee8007 0x5fc41b86f70f82)) (q (w 0x23f233fc0030956 0x2fac47e4a1f9786 0x1bdc370869b0d56 0x15041a481710f7a) (w 0x2a7247ec8c901f6 0x2f0e02f88ad0ffa 0x1b84347869b19d9 0x1b940bb8bc30c5e)))) (q (q (q (w 0x3f47084bc38dee 0x71a72dc8c91bdb 0x8545e1872d148a 0xafc18d822d049a) (w 0xb8c0f681e90d0a 0x64c1dc802b05be 0x14c07d8bc51c66 0x145425e88c909a2)) (q (w 0x472719c4930976 0x34942034e6b82ee 0x1d440f483db0b9a 0x1ffc1db8e6b00d2) (w 0x39ae37b8493032a 0x17c3fe8c731159 0x2f0e1a48bc29cdb 0xd8c738c6450de1))) (q (q (w 0x14545e18b770e72 0x63c16b8ce30972 0x1cb45e28e6b0e12 0x1406880d3001e) (w 0x124c2688053019e 0x398a739c8c901f6 0x34c007872d07e6 0x124c268805301a2)) (q (w 0x10a42934e759192 0x71c2e68a791a4a 0x39a4104828103ce 0x12e428a8bc316ee) (w 0x2f147358e731cea 0x33c1b586bf01f6 0x1cb400287750e12 0x134402980d3001e))))) (q (q (q (q (w 0x38cc06888c90926 0xec43ff4775800e 0xc3ba88fc8fff 0x64c6f647758cfe) (w 0x253247ec89f1192 0xb7c1f981e915d2 0x232426880fb11fa 0x351247ec493097a)) (q (w 0x232407d84cb095e 0x23f449f80cf15d3 0x19fc3ba836b0f9a 0x181c43740038006) (w 0x6f40f483d5005a 0x20f408e82f300d2 0xd542238177019e 0x1ab446388f516ae))) (q (q (w 0x20dc42180b51166 0x12ac003817f0f82 0x124c268805301f6 0x2162255c0031192) (w 0x2324268805306da 0x124c25d84bd084a 0x22fa1b6c2dd178a 0xb741b6851b0642)) (q (w 0x64c0c78e110582 0x12f421284d1000e 0xdb65e284930976 0xafc3fd890510b1) (w 0xdb416f82e30582 0x13440298007178a 0x12ec25e84251192 0x23d445e436d8926)))) (q (q (q (w 0x23d419746078bf6 0x1cbc3a487510b9a 0x93470387390e0e 0xb8c0f481ed057e) (w 0x14c0c9802b05be 0x124c25e88c909a2 0xdb41b58e5b0cff 0x146c281436d8c0e)) (q (w 0x2d5c0ab84470ec2 0x1dd635688c711ea 0x181c5bb8e0b10b2 0x14c06980d10e12) (w 0x1acc3b0486f800e 0x12e41ff868d0842 0x1a41e78ce31b82 0x22943ec8177023a))) (q (q (w 0x34438480cf0926 0x22fa459c00701a6 0x1ab43028b7716ae 0x63c16b82d91166) (w 0x14c30380fb032a 0x2324268836d10de 0x1a473148b38926 0x22943ec8177023a)) (q (w 0x1cb443788b30eea 0x34c0688709001e 0x3ec003836d019e 0x232424984d100a6) (w 0xe00184ab0c0e 0x1f021b6cbcb1059 0x54c2bd44ab925e 0x1cdc303ce1d087e)))))) (q (q (q (q (q (w 0x230c3a8872d0e66 0xb425c8b5f0a3a 0x1c20a8027005e 0x124c2688053178a) (w 0x5fe001817f1192 0x105635a82ff0ddd 0x7ac73282550de1 0x1d3c1f98b9b065e)) (q (w 0x2f143f4875d121a 0x105428f851d0a2e 0x384416082dd079e 0x13440038193031e) (w 0x2f1424984bb097a 0x1fec33f8e1087e7 0x12ec1f982df0582 0x13440298bc5000e))) (q (q (w 0x1fa21f9c8c90926 0x181e5e2851d0c0e 0x19fe0a9841f1c39 0x181c25c85790aee) (w 0x2f1400383f3000a 0x232424984d100a6 0x1cd2001c00302fe 0x1094293876f079e)) (q (w 0xfce3ae800c82ff 0x1ce2293c3cf07aa 0x1d823bac28104ea 0x315a3fdc5230a36) (w 0xd6c39c486f8642 0x1ccc0e348b386ae 0x22fe1e783d5080e 0x216247ece6d109d)))) (q (q (q (w 0x17c41687e51772 0xeb41eb8808920b 0x135402787d49013 0x159400147d581fe) (w 0x1bcc37a884c8007 0x2f0e3118cc09773 0x38bc27d820f1ca5 0x2f2e6c682dc841f)) (q (w 0x210262bc2c10e1d 0x17026e0c8370de6 0x17a42e04ded8d2e 0x382e01383fe9c0f) (w 0x2104703c5a51c0d 0x139e41c883b09ce 0x255a113c05f044d 0x17c3ce495780be))) (q (q (w 0x272602f89c88f3b 0x278a19ec05f0679 0x17c4ee49e380be 0xcd602f833493bb) (w 0x29d231cc05f0c71 0x17c4954a7580be 0x2a7602f8a9c9257 0x5a582c05f1609)) (q (w 0x17c521401780be 0x2aa602f8aa89487 0x2cfa48fc05f123d 0x17c00e4b3f80be) (w 0x8602f8020803b 0x30ea4bdc05f12f5 0x17c6124c3b80be 0x313e02f8c4e984b))))) (q (q (q (q (w 0x29da639c05f18e5 0x17c3b24a7780be 0xa5e02f82968ecb 0x34da607c05f181d) (w 0x17c6cf4d3780be 0x17e02f89cc9b3f 0x2d624e6c4211c15 0x27741764b59800e)) (q (w 0x384628f870a9c17 0x19a2719c0170f8d 0x94c47d4e5b8516 0x1c1c1954e6384aa) (w 0x39a6080877e8657 0x5c010801d0f29 0x39b600187be9cd7 0x38ca739c6b10655))) (q (q (w 0x39d60108e33803a 0x17bc0d386270b85 0x39e602583fc9cef 0x39ee00b80210eed) (w 0xe5c1c88365052d 0x2c1414b8b289cfb 0x312219bce7d066e 0x214023405180a2)) (q (w 0x2ca634282da808f 0x1cea68bc5eb1a2d 0x135273fc31d0646 0x16842d94e8187ae) (w 0x21c04486349d07 0x345a742c14d0dc6 0xeac4d68d178356 0x2476654891c9d0f)))) (q (q (q (w 0x32a61e68cbd1471 0x3a2606c80e50f4d 0x3a2e14c82a5044d 0x2142746c725033d) (w 0x3fc7404e8f997a 0x3a460d589c69d03 0x3842749c171066d 0x5746a2440f881e)) (q (w 0x1c2c06785791d2b 0x3ec2b884cb095e 0x2acc4094e979192 0x3a6e11e86e49d33) (w 0x2bb274ec0fb1191 0x12e4576c4d11d0e 0x3c43cb4e878926 0x1abc2814e9f81be))) (q (q (w 0x1ebc3b680229d43 0x3a8e03b807f00fa 0x3a9644e8cbd1135 0xb7425e82c11011) (w 0x34ca753c6050926 0x1fec25c4ea9859a 0x3aae24983cf1012 0xdf41bb82831165)) (q (w 0x1c24755428382be 0x181475380d101a6 0x22ce0298007064a 0xa0e13b8e7f0505) (w 0x89a73dc01d1cf5 0x147c74b4ea786ca 0x39f45778b049d2f 0x3ab632086669d57)))))))) (q (q (q (q (q (q (q (w 0x233a757c2c51a65 0x103a758cd330d3e 0x204a207c5550a3e 0xc73688151ae6) (w 0x3ace25587d89ae7 0x1792207c0cf081e 0x1f7c6cf85a1031a 0x1f643e887cf1776)) (q (w 0xd047488eaf0f7a 0x155446480fb0f86 0x103c25d85151c22 0x103e3e08d730926) (w 0x20426cfc69f05e9 0x23fa708c1851776 0xbcc17d81c913ba 0x231c1aa80cf0f7a))) (q (q (w 0x3aca75ac8c901f6 0x35cc2b28eb5019e 0x3ade07e88089d6b 0x12f424984d10736) (w 0x124c38588c90a36 0x3a4e37b8e929d73 0x1f3475dc7bd0fb2 0x3ad475c840f1ae6)) (q (w 0x103e3e087c30aca 0x1df2293c5270d19 0xbb417381a90592 0x3a9e1b38ea69d6b) (w 0xe3275ec169081d 0x30420fcc2ed03f2 0x7e2608c75d158a 0xd5407d811d0682)))) (q (q (q (w 0x159475e88c71192 0x33b20fccd73081e 0x24bc1628d991cd2 0xbb40d481a311fe) (w 0xd9c548893291ff 0x7e447f834314b2 0x39c6b9840f1d7a 0x3a5c49f41f9881e)) (q (w 0x103c4f68565081e 0x11dc32648ff83f2 0x95c3c783ff0f46 0x1d74034807f07aa) (w 0x4742688dbf11ea 0x3ec737851b096e 0x231c75c88c91d0e 0x159400384930d5a))) (q (q (w 0x7e447f8d73081e 0x1dc74e811c94b3 0x296442c834f1d6a 0x103c2b281f911fe) (w 0x2bb425e48ff9ae6 0x7e447f80cf0926 0x20b20fcc5651ae6 0x7ec49648ff82d2)) (q (w 0xd5431d838d11ae 0x39f20fdc8c711ea 0x1f840fd88430dee 0x146c25b8c1083f7) (w 0x23d44728e6f04ae 0x1c35688c71d72 0x124c26883d51b7e 0x1bdc75548d78aca))))) (q (q (q (q (w 0x7ec18d88d71086 0x1fc1e68a390f42 0x3ec08e84d100d2 0x20b43f084931192) (w 0x103c2b288ff15d2 0x6ea0fdc1f91ae6 0x235e0fe82050bde 0x1f1c03b84f30249)) (q (w 0x232407d80e501b2 0x103c47f84cb095e 0x7e42b281fb1ae6 0x1f8407d8eaa94b3) (w 0x210c52c86f71582 0x23fc0fd80cf1d72 0x103c2b281f9105a 0xecc6e341f99ae6))) (q (q (w 0x1a9c1ea882283f7 0x3ec073836b15ae 0x39b42b288c909a2 0x103e0fc80030926) (w 0xfea47fc6450dd9 0x12e1eb84d50096 0x392252cc42107fd 0x7ec25c8dc3139a)) (q (w 0xe7451b835f0d66 0x2d457c84d100a6 0x15942498dbf1192 0x242475149cd83f2) (w 0xb42bd8475146e 0x370c25b812302ba 0x15c44b484f31a8a 0x3ec26584af139a)))) (q (q (q (w 0x23242688053073a 0x7e4249840f0aca 0x1ab428d85269213 0x3922293c39d0926) (w 0xe7457c896986be 0x15c474a857a939b 0x12f421283f1139a 0x132c25789090e16)) (q (w 0x232407d849309a2 0x7e607381f90aca 0x3ec1ea8eaf0fa1 0x103c24984d11192) (w 0x11e20fcc1f90aca 0x298c6c3440f8b42 0x2a52385c6a7197a 0xb417985b306aa))) (q (q (w 0x32a46e181d11072 0x7e4409882f1472 0x12f4268805301f6 0xc2b288c90926) (w 0x134465489be9213 0x7e400188130926 0x22ba0fcc5651212 0x8cc16d48fd91fa)) (q (w 0x1bb46e283749213 0x1bcc23e8598939b 0x2a5637c8a769523 0xdd2172c35505c9) (w 0xb042934ac1972e 0x149e1d8839b1012 0x1fea574c6450cc9 0x12e406880d30e12)))))) (q (q (q (q (q (w 0x146c2934aed897a 0x149e57686ad1cde 0x134402988f5088e 0x3602608c493000e) (w 0x34ec20a80d101a6 0x95c60888e50976 0x232426888f500a6 0x124c35688c7000e)) (q (w 0x2962608c56503f2 0xa0c038ce1d00e2 0x35ce0038ca986be 0x61c4288e93116d) (w 0xbcc1ea8d8183a2 0x296470e4d8786aa 0x5ac08e80691b0e 0x1c2438787131ae6))) (q (q (w 0x34c029800f0e1a 0x12f426880cf01a2 0xc24988c901f6 0x1c608856503f2) (w 0x35ce2f68eb094b3 0x24fc0b382830f59 0x1c34384870f0c0e 0x34406980531a8a)) (q (w 0x3ec25e84d1019e 0x124c26584af1192 0x2964003856503f2 0x1c4c65487c294b3) (w 0x1c34384870f1d26 0x14c3ec87bd001e 0x12f426880d101a6 0xc24980071192)))) (q (q (q (w 0x2964608856503f2 0x14c38786069953 0x12f426880d101a6 0x7e424980071192) (w 0x32a43e646078aca 0x25a252cca590c0e 0x15c44b4c4250736 0x353a654c49309a2)) (q (w 0xe6c0bf8d810d66 0x32a407d83d50ae2 0x159424988c909a2 0x37b20bfca591822) (w 0x304663085ef0c46 0x1594249896909a1 0x124c26883f11242 0x145c75b49698aca))) (q (q (w 0xe6c1d883d51d4a 0x13441e6817f14b2 0x5fe2b288c90926 0x28da52cca670de1) (w 0x5a46394ca98d66 0x336e37a8cda9a9f 0x387434281570a05 0xeb46df8ce303f6)) (q (w 0x14c00280d10972 0x55e24984bb09a2 0x5fc00385651192 0x1c4c038417f83f2) (w 0x1c34007835f0506 0x34406980050e12 0x7e44598969097a 0x124c2688053102e))))) (q (q (q (q (w 0x1594001817f1192 0x124c6df852680e3 0x8ee582823a8507 0x1d9437b8c7315de) (w 0x20540bb82831056 0x1f7440b81f900e2 0x134402980fb1cda 0xc0bf88c90926)) (q (w 0x7e40ab85150aca 0xc0bf88c9102e 0x8c40cf40718aca 0xb0439582df05ba) (w 0xecc1d888090fd2 0x12dc28b84931b7e 0x159426888170c0e 0x7e42498071103e))) (q (q (w 0x19fa0abc00302fe 0x12ec2bc8577000a 0x1c440f81570972 0x1344029881703f2) (w 0xc0bf88c90926 0x10841fc40038aca 0x17fc2b286ea80e3 0x178a001c0030bf6)) (q (w 0x298c2ef41579b2e 0x7e6239892082ff 0xb144f98ced15ad 0x108611a832a8507) (w 0x376c102449384ae 0x181e012870c8a4f 0x177a33fc1a713ed 0x12242ce47138ca2)))) (q (q (q (w 0x194c33d48098de6 0x23263798c609167 0x170a4b4c63d14f9 0x2a62671c6230bde) (w 0x18bc1134a99869e 0x2b0c4fb82269b03 0x81c12c834f1402 0x276c5014a018406)) (q (w 0x1f403b877e9587 0x10bc2b785929b0f 0x246c36e8409081a 0x6ac4a08a009b2f) (w 0x28065cb8ae89283 0x17142e180431b21 0x370e3088dfe9b23 0x3716297853f0041))) (q (q (w 0x20b268cc6811a31 0x110c3324dc78692 0x1dc1d44ded8cd2 0x17bc4a08ce300fa) (w 0x38ca4a0c1ab0eda 0x39d26ffc52f1b8a 0x149a719c52d0a7a 0xb2c46c845b1d16)) (q (w 0x149e0e88d331ae6 0x2ba2560c35d1581 0x2ce42ef4d7384f2 0xc60188b369673) (w 0x174a724ca610749 0xe32734c3fb009a 0x146c4864e6d866a 0xc6c5a04e6f8a46))))))) (q (q (q (q (q (q (w 0x3a1e6fb861c9cfb 0x16726edc45b1bb5 0x14fc66e4e938906 0x3a5e08082f89d2b) (w 0x7fa74ec1991219 0xbca751c185030e 0x7445f1870b04d2 0x3aae23784069d4b)) (q (w 0x12ea758c65b0e01 0x249272bc4bd1cae 0xc6c0a64eb586be 0x18ac753838e9d6f) (w 0x11bc7294eb9855e 0x614671880c9d7b 0xe4412d891e99c7 0x3ec5b94ebf94ea))) (q (q (w 0x1bc5624ec189a6 0x3b1623a8ace9d87 0x274264fc69b193d 0x1cbc3ba4ec780de) (w 0x7ea764c75103da 0x92c19e41fb8736 0xb8c4a188308737 0x2a961a48aa49d97)) (q (w 0x1bbc32286431a31 0x149a68ccb770de2 0x3a8c0e882050226 0x3a9c080879c9d9b) (w 0x5fe0bf85e29d9f 0x7443ef8ea71205 0x1f7c7534ed1858a 0x20602c80808fbf)))) (q (q (q (w 0x89a769cc191849 0x1a9c6c24ed58c56 0x99412c86769b0b 0x383c11b85c284cb) (w 0x1adc29a86e29daf 0x1bac1ac8a669db3 0x1aac51b4edb8dde 0x32562f48c949dbb)) (q (w 0x383a76fc6b91b01 0x21a2770c6dd0d2e 0x1940e34ee386ba 0x1b8476f86e480cb) (w 0x3a6c4fb4edf867a 0x1ba433349f78c5e 0x3b9603589d09d37 0xb6a0fac63f03e9))) (q (q (w 0x3944fa4ee7831e 0x1436286813293eb 0x32e065850f0959 0x2712256c06b03d5) (w 0xb1458a49c581d2 0x28962768a24962b 0x346a6b6c2c51ad9 0x1bcc26c4d1b89d6)) (q (w 0x338e0c58ce289b3 0x25da602c6a71809 0x8bc5d34977873e 0x139e35f84e6974f) (w 0x3b3a54ac1711529 0x15746614ecf803e 0x370e2fc8dc29dd3 0x3ae2339c5f90ce5))))) (q (q (q (q (w 0x17ec0fa4eb98dea 0x149e2f6852683eb 0x387245fc3d7117d 0x2f144e04e1d873a) (w 0x83e5a9820e9383 0x22fa3f9c7f30fed 0x2f1470e47f7873a 0x2d4e2fc8c42917f)) (q (w 0x310e237806d1b51 0x1b8437286b91da9 0x365a70ec33d1b53 0xbf276ac6b70a5a) (w 0x391a775c68f0d36 0x2f8c65e852708b6 0x3bb611a86649c8f 0x310e1fc8c4307f5))) (q (q (w 0x12e2777c6b31219 0x1e408f4ef1841e 0x3bd656988da9de7 0xbda77bc2290e71) (w 0x325277cc6910d3e 0x1bc261bc5a5186e 0x1a7c31d82fd06aa 0xf3407d85e3125a)) (q (w 0x1554353896709a6 0x3bf674f892e9df7 0x2d8e1a78b63044d 0x1c2a77fc6970dc1) (w 0x654765470b84d2 0xb8c0cd88649d97 0x1340e3419b91e2 0x188c61b8d4691e3)))) (q (q (q (w 0x12944934f018bd2 0xd245544f0381c2 0x1ef40ae81610f32 0x33662a38cd89e0b) (w 0x247a783c0410991 0x327a48fc3930536 0x151c3bd4f098aaa 0x3c2e00f80150036)) (q (w 0x3c360c4818705f1 0x3c3e42088311159 0xddc16e83551419 0x3c4604e857a941b) (w 0xbf2789c2bf05bd 0xc6c5094f15857a 0x1f3a78cc6e11e2f 0x8f41718c95032a))) (q (q (w 0x3c6e31586e30636 0x1bc413884431815 0x1e741aa837b168a 0x145478c87011e36) (w 0x3c242bc857b1aca 0x1f4c00385710aaa 0x58c3df87c31bea 0x111c5f94f098f86)) (q (w 0x135c47b8499119a 0x15545e38d6509a6 0x3ec0b187d3000e 0x1f043e18df51e12) (w 0x75478a4bf38f7e 0xd1c58282dd1d4e 0x89a784c6a70636 0xbf43178f1583aa)))))) (q (q (q (q (q (w 0x1bbc41883550f9e 0x1a6c35586b90c12 0x1ef43df86e10dca 0x31d43eb4f198d4e) (w 0x15e428a8f190dea 0x1ef45f98f090aaa 0x151c78c4f1b8f82 0x1f243de8f090aaa)) (q (w 0x151c3e44f198006 0x95c3834f1d8006 0xcbc4a688030e92 0xb7c304860f082a) (w 0x1afc0ca883105c6 0x1bc454589668e93 0x1e5c0ec8153119a 0x169427a8a111e06))) (q (q (w 0x15c426587490f9e 0x1f2435387d30f7e 0x3c242aa836b0006 0x3c743e087bd01f6) (w 0x3c6c78c86f50fae 0x1d265f987c101f6 0x105412b8a3b0e71 0x63c0c988f7119a)) (q (w 0x134c47082df05ba 0x1efc3e985550e92 0x3c3a3a4c0070f82 0xdec315862f0516) (w 0xbdc17c83551392 0x1b9434c869b0c12 0x2a2e3538eff0dc2 0x18bc2318e5b1e1d)))) (q (q (q (w 0x15344e485990c56 0x1a6434d8c9f05f2 0x329c77f86e10c12 0x1d424e4c5390d4e) (w 0x3cc0a64bf38326 0x64c3864f09810a 0x27243df4f0f9cfe 0x75476f49c98f86)) (q (w 0xaf40ca82f90f9e 0x272418d82dd05c6 0x1a9c3e087bd0f7e 0x1f243a487cd0a72) (w 0x3c3a4e4c0fb0006 0x1a1437882df0c8a 0x54c51b856506ea 0xa2c4b880ff01fa))) (q (q (w 0x2724787c6f30fae 0x1f043e987bf000e 0x27263e187490f9a 0x3c3c3e18a8b0f7d) (w 0x27240ae8a0d0636 0x1f4c3df800701f6 0x1f2429c86a70f82 0x1f0c3a487cd0006)) (q (w 0x283676e86e09393 0x27263e189c91ad1 0x75432a85651bc5 0x18b4753822719ba) (w 0x1adc41887cf0c5e 0x1b84304869b0d72 0x1efc3e08ca71dfe 0x1f3429c87bd0dee))))) (q (q (q (q (w 0x27241a480030f92 0x96c11347498e92 0x30f422885e69393 0x74435387429517) (w 0x3c3e07984c68e87 0x16c278cc2851cc9 0x6b44ff4f1b974e 0x23643824f1d8b4a)) (q (w 0x1bac1aa863b125a 0x155477d8683119a 0xe9446747058d4e 0x1c2c5f148cf8752) (w 0x66e73f819a8e17 0x3bee1bb8f1906f9 0x28ec24c8b2b0ec1 0x11bc72a4f1989a6))) (q (q (w 0x133e267855f0eba 0x350a72ac685146d 0xb726a1c31b06e6 0x1a7c4814f1f857e) (w 0xf3431d83550bce 0x134c26b88f7119a 0x3c8e2b28f218d4e 0x2a242684f2583a2)) (q (w 0x2a2637888cd0c76 0xbe41aa869f0aca 0x3c9407d8f2785e6 0x1d263a481d10d4e) (w 0xdf2792c5ed1081 0x3ca619182e30456 0xfaa795c4731cb5 0x178c2ef845b003a)))) (q (q (q (w 0x1adc263805f077a 0x169434786990d72 0x30546f14f2d8bd6 0x2fac34b869b0d56) (w 0x18ec47c4beb8d56 0x23e665e8be3079a 0x332243bc19510ed 0x3ec7904c1582de)) (q (w 0x7401083a29993 0x378e1e183bd0836 0x1c12797c1d51c39 0x3cba798c5ed03a2) (w 0xf246c14f2f830e 0xe741cf84d09e67 0x28ec2238bf0873b 0x22fa1cfc4d711ee))) (q (q (w 0x5c475f48bf86aa 0x2344753891e91ef 0x360c1a4814d1b6a 0x1bdc0b889eb0dc2) (w 0x2faa468c5470692 0x1bdc47b4bf183aa 0x300a47bc5390692 0x3cd61be837706b2)) (q (w 0x3c2474280891e65 0x39d2799c547029a 0x134a79bc5310a86 0x1b7279cc55f0932) (w 0x35a5bac63b16ea 0x3cee00387030e2e 0x3b243e78cbd0f7d 0x3cec01680271a32))))))))) (q (q (q (q (q (q (q (q (w 0x2d407f84d1079a 0xd7c6b486830d66 0x1f4c00385cb146e 0x38fa764c56516ee) (w 0x11bc33486670c2a 0x28ea30ac7610eea 0x1f0a3bac70901fe 0x33c76488d191a2)) (q (w 0xc3e487bd0e92 0xb416d4e3f8fae 0x3fc6b08ec99e76 0x35a44a686ab016a) (w 0xc3e4835f146e 0x1bcc46885650f82 0x1d2406787cd1c7e 0x234600187c90f7a))) (q (q (w 0x2af405a80271e75 0xf5c24883ab09a6 0x145451184c30992 0x132c23984f50386) (w 0x15542b887c9019e 0xc3a488d10fae 0x1ccc45f82fc87af 0xffc3a881bd08da)) (q (w 0x3cec016802717c2 0x3a0426980fb016a 0x1a8424883ab12ce 0x33c2a389270992) (w 0x13d42aa80030f92 0x1a9c2b885cb0996 0x1d263a48f310f7e 0x25121ebc8d107ae)))) (q (q (q (w 0x322245fc10500ee 0x11bc37788cd0d66 0xf5a468cd4306de 0x3ec791492781d2) (w 0x1a9c0e882f9128b 0x18242dc8b3897c3 0xdd26b0c8c51e66 0x8c6b0831b1dc6)) (q (w 0xa2c7618df5030e 0x1a643b88777074e 0x35861d584a50d3a 0x118c6f1845d0b29) (w 0x1741ff85f50bce 0x76408f80691576 0x13241d586a7020a 0xfc46f4e3f89e2))) (q (q (w 0x3cec05a8d689d03 0x35843bb828b19de 0x1c001804b1c7e 0xeac34e84910d4e) (w 0x5ac74086a117c2 0x132426184a50946 0x1e32025c53909e2 0x2f84740804b1c7e)) (q (w 0x1a7435084c902d6 0x14e426184a3094a 0xa3c3cf404b89e2 0x40475440b58516) (w 0x2f8607d8d688eef 0x1c2c2638a4719e9 0x34cc179894b11a6 0x33d62a3836b03a2))))) (q (q (q (q (w 0xdd4355832311a1 0x15941af8a3712e2 0x33d440f828b1ac3 0x228c44f80070a8e) (w 0xf5c025870117c2 0x19a025c92706d6 0x2c144cc406788c2 0x1bdc2a68aef1e1a)) (q (w 0x33d63be81771a16 0x19e1f380670bcd 0x342e27886a718d9 0x33d271fcec30f45) (w 0x14e43538d0b1ab2 0x317c58184a50d42 0x15942694cf589e2 0x124467a80fb1a17))) (q (q (w 0xf5c27889271606 0x1a9c79349278096 0x37407687a699eb 0x226c1d7898a9d03) (w 0x1a0435985a51912 0x327c46686ef0d46 0x8a417b83550aca 0x1c76784a5059a)) (q (w 0x74440f889f0d4e 0xa343d64c8999ea 0x3aa6034807903d6 0x5cc3d6828d1c25) (w 0x32243d38ea9023a 0x3a040e8881f037a 0x32264518cf503b2 0x134c24c8a3b0c29)))) (q (q (q (w 0x74464d881f19eb 0x2ddc0128f2109a6 0x41408087a70aca 0x228c4268c8901f6) (w 0x1c0258927113e 0x36341ba404b87ae 0xf5c0018922924f 0x12946ac87c69913)) (q (w 0xf5c2788c5f1606 0x322458186a118da 0x20dc1eb84f10d4e 0x12446854c6d8096) (w 0x31b407d8b211966 0x12c41b853909e2 0x291c4ce404b87ae 0x25343558bca933b))) (q (q (w 0x33c7654bcb8dde 0xe9c1d18cd098db 0x7400b80210836 0x16742da83ef0906) (w 0x322637984f10a72 0xf5c0258d0b82d6 0x226c30488769ab3 0x2cba6c6cc610dba)) (q (w 0x3b2c4308b2f819e 0x3a060ca85b09c27 0x3aa630486231136 0x1b8c5e5831b1d91) (w 0x3fc35586811d52 0x35a451b894d01fa 0x207c001835f0aca 0x132c3fc8be10a4e)))))) (q (q (q (q (q (w 0x28bc1714bcb8a8e 0x1cf46004a2f90c2 0x17b41578ecc9803 0x3b26753879c9d53) (w 0xf5c5e58d4f1099 0x2f2e0258d590ff2 0x2f2c41b8d0b07ad 0x2344713404b8096)) (q (w 0x6346b484cf03fa 0x33c6b982df0336 0x1246cc80770c12 0x1a6c3bd83550dc6) (w 0x34cc6ef82f3057a 0xc8c18d8885000e 0x113c3bb81d10006 0x744179870b1102))) (q (q (w 0x66e001888917c2 0xa2c44280071ac1 0x66c40d80031112 0x66e001887f0a82) (w 0x366408e807d0ef5 0x34cc15e82dd019e 0xa2c53744cf8eee 0x66c267881b11a3)) (q (w 0x12c4198be11112 0x16c20cdc00307ae 0x220430481950afe 0xc6c2a0890b0dca) (w 0x2c9a267c6f30006 0x14f43f3457f9caa 0x17a47808c950b82 0x15fc47388810b4a)))) (q (q (q (w 0x196c293881b099e 0x1afc2658be10336 0x12c419887f0fe2 0x1fc419b419b8006) (w 0x296a267c6f70006 0x16945918ec30c12 0x21cc0c681951102 0x1fc43b287a915fa)) (q (w 0x133c40d888910fe 0x31cc001883310fe 0x12c3f8819b1092 0x21fc1eb816b0006) (w 0x202a0cdc0030096 0x22ca267c0e90a8e 0xe2e58286db0716 0xe3a293c1951769))) (q (q (w 0x17a461b457f855e 0x1a8417a46db8c46 0x2cbc4d448738d26 0x12443438aac9167) (w 0x2ab61a48d5e94b7 0x318460886b71bc5 0x226c293889c95fb 0x3222293c837103e)) (q (w 0x1a646c64b2f82ee 0xeac4d44bcb9c26 0x1a6430484c71823 0xc6c37086e5186f) (w 0x2f2e76580cf1796 0x1a6434485e50b0d 0x65429c8e13164e 0x329c61b86e08bcb))))) (q (q (q (q (w 0x3b2c06785e50636 0x188c66c45e58a72 0x2a4422e867a986f 0x272c2634d5988fa) (w 0x3bc17349cb8b8e 0x317c0228d569abf 0x3bc27882c51666 0x65c1da85b29667)) (q (w 0x36365828da8832f 0x1fe41a48eb91981 0x9b422b838a9b33 0xcdc0e48ea70afe) (w 0x369c3298217055e 0x9b63fc85430a62 0xf5426b8a9315e5 0x2274347869b0aca))) (q (q (w 0x132c75c8ea90dbe 0x2c1415783970ff2 0x9b644d87f904da 0xe2e29885431b4d) (w 0x19fc7458d29044d 0x17bc31186970d72 0x2a4e50387d08ca7 0x24cc524808111ad)) (q (w 0xabc3b28ea70392 0x342c3e14081842e 0x194e3298afc91af 0x106c00e83a30981) (w 0x1a6407680dd0302 0x365c471859d1daa 0x238e29c84f102ee 0x16d2499c7f31081)))) (q (q (q (w 0x179a524c4f102ee 0xf9e32a81d707ce 0x238e29c8a4911c5 0x2e7a694c41b074d) (w 0x2c9c5da83af1b9a 0x365e2d081950fda 0x2d8a6d4c17718e5 0x1f543864aa39546)) (q (w 0xafc160802f1806 0x2c9c43082e30d16 0x31ca5b1c1951752 0x1e7c3df8c0382e6) (w 0x15743ee88151a7e 0x12643238d969bbf 0x389e4618a070d16 0x15746ef839d0d7e))) (q (q (w 0x5cc3cf4ddf8cb6 0x20543a48d3f18e6 0x1d262ae87dd1046 0x34fc3d88c030fa1) (w 0x39546a783d69cab 0x3cea6a7c2d10aba 0x182407e8ba39746 0x296c36e87d509a6)) (q (w 0x3cbc0748ecb17d6 0x353c42883d70a8e 0xb440ca855d0006 0x20045f58aac9a9f) (w 0x1d246a781870fca 0x1d266ef82d10aba 0x157c2038c571b2d 0xf7c7138427076a))))))) (q (q (q (q (q (q (w 0x10f444e85270fda 0x207c5e5838b0336 0x1afc3a48863113e 0x2ab21c5c2d10cb6) (w 0x3ec46683551dd6 0x29a455088c3037a 0x34fc3d743df8aaa 0xf7c45383d71806)) (q (w 0x226c3fe884f0aaa 0x244a1c5c2d10716 0x151c7978d7f17d6 0x2e8a1efc8230aaa) (w 0x3fc6b28b9b174e 0x58c07e89731d96 0xc35f85471ad2 0x2972293c555178e))) (q (q (w 0x149a3a4c555178a 0x36fc4e045278cb6 0x318c29383de9227 0x151c5e543df8716) (w 0x1d221efc3df103e 0x2084293c555178e 0xe2c1ef889b10ce 0x1e8460187c08717)) (q (w 0x1fcc3f0882d1a7e 0x20da1efc38b0aaa 0xf7c1c587498fe6 0x2976138837a87bf) (w 0x126435988c31381 0x204c41785269747 0x1d241c583df0fe6 0x18245da438b8716)))) (q (q (q (w 0x149e3f9882c87bf 0x359404e8ca91af1 0x29723a4c5790af6 0x336440a4a5d86ba) (w 0x29a45fc8aa0974f 0xb4436d8cd910a2 0x242c347862311a6 0x318435586ef06aa)) (q (w 0x28e46694bcb8aaa 0x272c61283ab0cf6 0xd0c1a386db0fc2 0x1a6434b890b0c46) (w 0x20b24e5cc610d72 0x18ec5e589cb069e 0x318448586ab0dd6 0x272e1c585470aaa))) (q (q (w 0x272c2a38edd18c1 0x30dc1c549cb8716 0x2fe614f82269797 0x272c5e58a371099) (w 0x151c1c58c610d56 0x272e1a488148717 0x21dc5e5c349109d 0x23c40f34c578636)) (q (w 0x272c62b8dc698c7 0x75c1f549cb8c12 0x75e2fa85df0bba 0x20545228b051046) (w 0x315e26587dd1052 0x2f2e18d8e131795 0x1f8453681d71609 0x18ec62b8bcb105a))))) (q (q (q (q (w 0x1a6435585550dd6 0x272c36e868f0d2e 0x75e1c5834f0996 0x2e9c5e58cd91059) (w 0x102448d86d70d32 0x151c1c581d7069e 0x246e0b9891e83af 0x1e7c4d7815d099d)) (q (w 0x247e41487dd1236 0x208c48f87f307ad 0x1aac3778a4506aa 0x132c50b88290dc2) (w 0x3b2a48fc8150a8e 0x246c1eb48b39166 0x29144d788a70f5e 0x1aac2aa87fd115a))) (q (q (w 0x246c3d047fd8dc2 0x1f8453689af07ae 0x18243fe88b31082 0xd5437586990dca) (w 0x1b8435585550dde 0x1ff40ae89988ffb 0x75c48f87f30aaa 0x149a3fec5470716)) (q (w 0x1b8430486991166 0x1ff42a3884f0dca 0x75e1c581d7123e 0x21d44568b631081) (w 0x34943ae45278516 0x1ff61be8efb0cc2 0x1ff441487f30a4d 0xdf42bd8d65013a)))) (q (q (q (w 0x58c2aa8bc51996 0x149e1c581d70636 0x31d40ae84cf0f7d 0x133e2658829142e) (w 0x31d445688b31265 0x1b9437086090d32 0x155426785790a2a 0xe2c0eb852702c6)) (q (w 0x133e1a78dc683af 0x149e52286831d81 0x1ff616883d710a2 0x7545f58b750bcd) (w 0xf5442885a50d4e 0x3a42398a23079a 0x1f942aa85471dbe 0xd2442b85550ffa))) (q (q (w 0x1ff6267838b03ae 0x31d2459c6831185 0x11d43db491f8aaa 0x1bbc1aa891b1267) (w 0x15ec28a86e10d56 0x15543eb880d0af2 0x155463a838b0ffa 0x26be0ec89029237)) (q (w 0x272e0ae85471d7d 0xc4e58f0b1331 0x246c3fe815d0aaa 0x89c5f888509237) (w 0x18bc35586b9148a 0x1f942aa86e50dc2 0x1ff448d88570a8e 0x1d720ebc1d70716)))))) (q (q (q (q (q (w 0x3594732809d1746 0xdf413e83770af6 0x22e443a831b0aaa 0x75c1c581631052) (w 0x1ff60eb8163123e 0x15542bc85151419 0x75c0b181d70ffa 0x1ff607784c683af)) (q (w 0x29e430485f31dc1 0x1a645e748758b96 0x227243bce1310ee 0x21dc44d804b10ea) (w 0xc6c3f98351106e 0x228c1a4884d0516 0x151c0eb881f0716 0x22742b28a4490eb))) (q (q (w 0x228c37086ab0096 0x1fcc43a838b03ae 0x1a645c7404b8a8e 0x75e402814d118a) (w 0xd242a380e902d2 0x205437a87bf0717 0x1d22402c5710096 0x209440b80030d7e)) (q (w 0x20140b184cb142e 0x28ec07e8774900b 0x133c588882c8eeb 0xfc43d1886102ce) (w 0x3a42a3884f08ea 0xcb40cc875090eb 0x1e443a582150e66 0x230c1fa864d0f12)))) (q (q (q (w 0x1054269896700a6 0x259c12b88750aaa 0x35e424c8b451a4a 0x35942bc857b013a) (w 0x15544298bbf0006 0x213c40286bf0cb6 0x14e2b8804b0dea 0x2d9204ec1531689)) (q (w 0xfd440c432d977a 0x274196857708da 0x259c26988c31b7e 0x2b8c0ca8a5b0faa) (w 0xc2a380e900a6 0x196c2aa8853177e 0x1bd442788050d7e 0x1bd43e185710096))) (q (q (w 0x2af2029c5710096 0x1c02196c06d076a 0x14c2b8804b0716 0x18fc1ed88ea8e97) (w 0x14c3a587d68c7f 0x18f457b8c348ea3 0xd2449a83d70fa2 0x20143a587510a8e)) (q (w 0x14c2b8804b0e02 0x14e2aa874b0f9e 0xc35f8b6512d5 0x23c23a5c00700a6) (w 0x1d2a3a8c1e70e66 0x27023a5c0531952 0x1e460c886810b42 0x10a45de84250b5e))))) (q (q (q (q (w 0x16bc3c885b69033 0x20642bb8423083e 0x196c40280530e96 0x58c788441f978a) (w 0x12c3808053083e 0x1554029836b0ae2 0x3d41a78a5e883f 0x26e45b2474b8a8e)) (q (w 0xc35f8f110af2 0x155443388a900a6 0x107e0298163083e 0x35923c8c5551e21) (w 0x14c2aa841f02c6 0x200c31d867880a7 0x17a42d286db1dae 0xa7c607441f8c46))) (q (q (w 0x17a464a86791b42 0x11d446187a310a2 0x35e424c8d250c76 0x2efc02986230006) (w 0x3c4437a88530fca 0x15ec23185790a2a 0x12c35f865b0aaa 0x95c326429f8ae2)) (q (w 0x1a0c46688058dd6 0x534043879c9033 0x15c4380816d01d2 0x1edc45a83490fae) (w 0x145423984751186 0x3ec5a283550e02 0x3c446bc849909a6 0xa7c2bd8579178a)))) (q (q (q (w 0xc1ce85710096 0x3a4264429f8d7e 0xa7e2aa829e90cf 0xa7e14f85551ac9) (w 0x12645a2815309a5 0x233243ac4cb142e 0x21de40a83491682 0x21dc48dca2109a5)) (q (w 0x19a455e826f00d2 0x21d45b28429084a 0x70c227847301d2 0x205437a8a171052) (w 0xc26586bf104a 0xa7c0ae85710096 0x28c3db4875800e 0x21c41c68ec5023a))) (q (q (w 0x131c1aa83ab0786 0x21de4068491119a 0x1e34317862d1921 0x47450c86e30066) (w 0x3ec2d286a7193e 0x21dc46184d3116a 0x151c1a480e9029a 0x33d243bc6f502ba)) (q (w 0xfe403684cd16ee 0x12645b28425157a 0x17ca48fc473000e 0x6342e385c90b4a) (w 0x19a40f683ab0c12 0x25ae146806f159e 0x1b45bb87750c29 0x1c5b28425157a)))))))) (q (q (q (q (q (q (w 0x2f142398577089e 0x134c04e86bf0006 0x11cc2bb844f123e 0xc35f8bc510ee) (w 0x12c43a829f00a6 0xe7a04ec5550ae2 0x288c03683d5099a 0x1a0c375825707fe)) (q (w 0x124426383ab119a 0x20640a98aa0873f 0xe7c236875d0f1e 0x233426383ab1b5a) (w 0xe7e00384910932 0x1a9c20f866d0bb9 0x215c2f486bf13da 0x230c1e688510b4a))) (q (q (w 0x151c074839f09a2 0xa7c02985710096 0x3ac404e885310ea 0x155404e85710096) (w 0x12c37a87d7013b 0x16e4462429f8ae2 0x1a4c34c84c90bba 0x2db45b480f50c76)) (q (w 0x1f441a485a507ae 0x149c48f84d1079a 0x2f142bb8515089e 0x1efc23980030d7e) (w 0x15542b884cb09ea 0x1f0c04e8053053e 0x1bd4414409d813a 0x14426b429f902a)))) (q (q (q (w 0x14646183d50d0e 0x208c20f82d11d31 0x9f4443837c873f 0x230c1fa839f1382) (w 0x35e424c84ff09a2 0x14c00186bf08ca 0x12c1b58701000e 0x14545e28d650ae2)) (q (w 0x15ec231809d0af2 0x15c40258eb10aaa 0x24b21cfc09d06d6 0x2d9220fc5e903b2) (w 0x359400186bf1e22 0x1e5a266cbc5073a 0x28443e8863b083e 0x12644618d251e06))) (q (q (w 0x14542b884cb09ea 0x133424c84d1079a 0x15c402587010af2 0x2741cf836b00a6) (w 0x14e04e81630aaa 0x18f4692409d99b6 0x27604e838a873f 0x14a21c5c3630de1)) (q (w 0x14424c872d0ece 0x6f4710441f9186 0x214453488c31542 0x316c3b044cd9e62) (w 0x14434184990e5e 0x1d22294cbc51186 0x13340b18bc5000e 0x27402980030d7e))))) (q (q (q (q (w 0x59c24c891a8b73 0x22e40038b6501d2 0x119423a87b700fe 0xc35f874998ea) (w 0x15ec6b285b900a6 0x21c409147678af2 0x9478c48198992 0xf3c08e80fb108e)) (q (w 0x151c074807f1446 0x213c42b87a308e6 0x14c0b1816110a6 0x5742dc809d000e) (w 0x1bd4687409d8ece 0x1d9e723883a8b73 0xc8c33c826f06f9 0x133469289c10c76))) (q (q (w 0x1d9c5e28b6509fe 0x118c232841f0b72 0x1afc2bd85791aca 0x1c0ee80030996) (w 0x338c4a086230bde 0x336c266441f8cb6 0x11b451144cd80a6 0x13323b3c3d50a52)) (q (w 0x274029841f02c6 0x15e46b28748883f 0x1d9c45a44cd8af6 0x7742a380e911f2) (w 0x107c04e800700a6 0xe344008ea68e93 0x32f43d882ad010e 0xd240a6815d02c2)))) (q (q (q (w 0x288c1e683d51d1e 0x11cc2bb851501d2 0x13340ae809d0e92 0x1afc0018053083e) (w 0x1afc20f84cd02c6 0x209a04ec0530006 0xeea20fc5f90bf6 0xae1fe83f90056)) (q (w 0x2d9204ec5550139 0x149c3eb44cd8852 0x1f446b285288e93 0x1c294c2d107ae) (w 0x27402981dd0aaa 0x73c6f882f28ecf 0x2c5407187d10f2e 0x1f042558ed10fbe))) (q (q (w 0x14c3e185550f7a 0x31cc3a44827813a 0x1d9c1eb815d0fa2 0x1f0c2aa882705a2) (w 0x14a23a4c09d0f7a 0x274003805303ba 0x14c49a87c080a7 0x1d240b18555013a)) (q (w 0x1f7c37a857e80a7 0xf5c3e8409d8686 0x10bc21585c08a53 0x1d2637a8cd88aff) (w 0x115457e85430919 0x1bd42dc8c030cee 0x196c6718623055e 0x20542f2884e8a87)))))) (q (q (q (q (q (w 0x2ee46448b2f1276 0x1f3c2f287c08b73 0x16e65dc85b90f7e 0x1bcc3df85e50f9d) (w 0x1d9e37987f28bcb 0x22ca2f2c5e50f81 0x2ee43efca370aca 0x14c44e80530096)) (q (w 0x209e49f8c888097 0x14c2dc8c370f85 0x12c02988270de6 0x17922dcc04b0ece) (w 0x23222f2c04b1a16 0x12c29c85e51dba 0x12c37987f30b72 0x16e62b285268097))) (q (q (w 0x14c44e85e59146 0x78442748278096 0x1244668487590ae 0x15341fc88c30756) (w 0x13c42ce859708c6 0x21de1ea853902ee 0x21dc443c5b90fad 0x23e62dc88569167)) (q (w 0x1d9424748b39166 0x2924278859d0302 0x14a4400853902ee 0x209c02588b310a2) (w 0x1bdc47c88508303 0x209c02581811167 0x209c02588b30fe6 0x22ce27885948303)))) (q (q (q (w 0x165248dc7df0301 0x14e46b0491f82ea 0x22d414588b110d6 0x24d4599883a926b) (w 0x209c0c0891b1046 0x24d648d87d10096 0x21ac29c8d611075 0x208c45a828b1162)) (q (w 0x209c48d804b0302 0xd3c38f81489283 0x5d423f80af056e 0x1d7c3d8809500e6) (w 0xf0c6c48de31d86 0x317c34e84a30756 0x13c44a080ef11da 0xdac29c85f30fa2))) (q (q (w 0x22d440088230302 0x24d402588271236 0x60637b88e28097 0x21345dc826d1b31) (w 0x78444d426d80a6 0x1f3413680531146 0x235a0f0c04b00a6 0x132c040426d965e)) (q (w 0x27429c87bd1b1a 0x1f0c3de80531772 0x2060f0804b04da 0x204265818110e9) (w 0x18f4549409d83c2 0x20404e87cf0fae 0x3dc3cb40818fbe 0x6061428a78813b))))) (q (q (q (w 0x338c29c86531191 0x17bc2a141e18cb6 0x21343e680530bca 0x9b6040804b00a6) (w 0x21da0f0cbb903c1 0x2040f088f90dee 0x78444380530096 0x14c025808104da)) (q (w 0x32dc3ca40818fbe 0x13c445f816b1e06 0x14c44e87d10096 0xd9418c404b8102) (w 0x14c0cd804a8103 0x14c3e68ab303c3 0x9b61ae837480a7 0xade3718b3505d5))) (q (q (w 0xc660f0876700a5 0x7843f985910e95 0x10cc371454380a6 0x1a64350834f056e) (w 0x78429c8b0318be 0x3d402983190a86 0x6145e042b783c2 0x6c0c587428633)) (w 0x7444a28eae8a87 0xade15b81e10096 0x1a6c3508cdf0dc5 0x16461a18d5f05da)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,15089819494550180372486),(3,67),(5,990911778010693765),(6,222108194734179),(7,1769950938648330244),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(21,11953940565911384195142),(24,3136216737647807332357),(26,792726454291046533),(35,7231862348606625349765),(37,139103657697367),(40,1324114921604702248),(41,139103255044183),(47,1040433780048076967),(48,68725986828341),(50,30830043577577798159613956),(51,609136323133350497794323972231),(56,51132458647620),(64,1126006022332702874),(71,66498963782546636447826053),(77,2535576054278599099717986134999084),(78,7859128210505707176070),(82,62128917299292),(85,7674638250120938897544),(90,756683909819277361),(99,119859250946199),(101,117661972979867),(151,986386184996552851),(158,53332488675408),(171,74357498236005668575559814),(189,218259904036963),(190,224307217989731),(191,74357793388417197140197542),(192,508966138433511469),(193,972895731307823239),(203,55531914207237),(205,1139537711398125655),(206,10773132750418941878276),(207,10773348923201055662084),(208,68726725025851),(215,12148121733),(219,810742502202318980),(220,1026915284316102788),(221,1026919682631049348),(225,62128917282903),(226,1324083581899038726),(227,1324114368627269638),(235,626470203840285503489622409364),(237,1035923583082487942),(240,139102516576343),(249,55531042136100),(250,279808000370424893023302664236),(252,62128917241921),(253,32039855016569794759639046),(261,1071984270167023791),(263,37480869804611960046108720),(265,1040435978668089431),(266,1769972931565568044),(269,508950742452011053),(272,50583239294981),(274,121503618965598),(275,102266259734690),(285,42540427909024748703827352296633925776),(306,9445818463007429484711),(310,35738154827823),(315,4362461201),(321,135252078149780),(331,869296994543542434),(335,9482765956958927716392),(346,972894630453649558),(347,139103523479639),(349,35738154827793),(353,1787960941393371154),(368,68725986992188),(370,675600424157888575),(376,118209446748295),(377,12752044182),(381,135252682383510),(387,553978492321488944),(390,9298023808193998979227),(394,1108009767241474203),(395,563017031214342189),(396,139102516584611),(405,32038895677780574549164076),(406,508962289739964421),(408,37480611392548597437677612),(410,106115557081250),(411,9445872482559229968544),(414,139100905914530),(438,105561438289972),(444,7382745153),(447,1008926177124515935),(448,119989023840511190087385094),(453,7382745135),(460,80273342496835),(461,139100905816111),(462,6308945987),(463,62129319927895),(464,15053034108739421585474),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(477,11953940565911115702276),(482,125358554316997),(483,116561924366468),(484,125358017388676),(485,125358554259588),(491,1139537711398584407),(495,130299040931876),(496,12027736550504854511622),(498,8191327264457945718919),(499,9076838540037728886919),(501,117661570228358),(502,126457663250566),(503,9445872508950864920789),(505,262474119626695511910847709250),(515,15053020595190753755202),(517,923326993851793540),(519,463926292661289037),(520,932334193106534532),(522,6308732987),(523,986377388634980484),(524,1139548160853287093),(525,119860593524899),(527,16107003984),(528,32947139582506186584784942),(536,1153060606586691772),(548,4058707082415199346758),(550,135251876823103),(551,7584014415),(568,123314603042287727034376258),(572,454917444139106381),(579,8892253978219376681096),(585,274855635860936928313903366196),(591,1013428127954256020),(597,139098422673460),(598,26391030841351),(614,307042076882487434695424983106),(615,139100905013300),(620,9335137996365679403184),(622,8117540287059636330629),(624,999917878962077846),(627,76471790025011701868167220),(638,53332421533776),(646,122608030015634),(649,1126021967399051411),(659,62129319952471),(660,1139509671972618327),(673,1044962121505644707),(685,53331683303456),(703,1044961022799651021),(704,9335178524913900683425),(707,9335178533710866424028),(712,626466878999102121887061450900),(721,68726255427661),(723,9224480048822248685746),(730,9445746396616225054880),(732,7584145495),(748,1652879341253935148),(752,71939646596776409689276550),(763,9335137992514435580052),(768,8389255239),(769,63475689939775532546818195),(770,68725584339004),(771,1824030971037630470),(778,980482667179540401472563265577),(782,13429734148748914294828),(783,13429788193594314162220),(784,13429788191944442740780),(792,8449626711987856973988),(793,1135039063399366860),(794,1080994217999302828),(795,1135039063399170220),(796,633901471333153050184327495884),(799,508963389520404559),(806,13503521126143398363182),(811,131957436039342),(812,131407076245678),(824,563017030409134125),(825,279807395833728110513388732462),(826,8117454704923626340485),(830,563017031214440493),(831,9335097462319832473769),(862,138555311210682),(869,68726725247036),(870,563000534513369133),(877,76473450461726243993059496),(897,1751936540138848260),(898,1044962118283829335),(899,1751958533056086060),(900,1787965337157812228),(901,1080990919531421865),(902,1823994134176776196),(903,1842008532686258180),(904,7748447747163028619411),(905,74357830281905344559308966),(906,32040297616812779986280454),(908,3252501),(909,972895730300928153),(910,3318037),(912,77380587521266241387331744),(913,3350811),(915,3219749),(917,3350821),(919,3252519),(921,3350823),(922,14352044320389790793794),(923,14499618272979467206722),(924,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(929,8560329705974331154566),(930,3350833),(931,14794766178158820032578),(932,1139543212715319489),(935,3350845),(936,123616428407584943495217161),(937,3252549),(938,3318085),(940,3252551),(942,14942340130748496445506),(944,14610298737421724516418),(945,307042076661112988414421516332),(946,1139534413736198289),(950,1031423831812808851),(952,80273342496875),(954,1787980734951604228),(955,127004935659667),(956,1026900988382969956),(957,954843394345042004),(958,864771401797632064),(959,1134987379439861884),(966,1080944183911415920),(968,53332153065504),(969,963850593599782998),(970,1035908187637710950),(971,83572682702980),(973,55531042119757),(974,127006345101462),(978,981901280825409620),(979,1008886589873487968),(986,1013431426019229760),(989,68726255394893),(994,69823657410009289765077124),(995,810728206269186100),(1002,391858250309730311),(1005,68725181653069),(1007,6912925761),(1009,76472970819353782246613160),(1011,116561924366501),(1012,123314344747336099095494722),(1013,1013394038865428616),(1014,463926291520200745),(1015,1139543212245655733),(1019,32039855025575894637199399),(1021,119688268305299409180672066),(1022,8117526774614708363417),(1023,77380586962747861326274601),(1025,9335115471767988977758),(1026,110621214004751794283593791),(1027,69521204589670400624230553),(1028,76473450434699700238286993),(1029,633901773527669423098173849748),(1031,454892702778163205),(1036,544758907138869153593524551812),(1048,486444288650321940),(1055,9445602264933595349041),(1059,864775251229179968),(1066,508942494772543496),(1070,454900949786730532),(1072,454900949786730537),(1074,2150098844208105591415719610859524),(1075,990910679573102745),(1076,2150098844208105591415721020260358),(1078,8412530547011919970441),(1079,68723436593188),(1080,887298197302730884),(1081,14161526950),(1085,1044962122311188646),(1091,131951596724311),(1098,508966136890007569),(1104,77380144857966263972266129),(1109,105561505751093),(1113,68010268698600648087961753),(1117,62129655373895),(1121,56631157776466),(1122,1139548160517644476),(1123,8389378110),(1124,9335178533710396661980),(1125,563009333223923780),(1126,6308913214),(1127,70126220694607953212260484),(1128,62126769537065),(1129,1153060608667254963),(1130,106115020243097),(1132,1071984270166614182),(1133,67077793439806),(1134,77380144857964065217847501),(1135,8117549265121833009292),(1136,51682885394454),(1138,8389361724),(1139,8744711522236567945300),(1140,1153060609405583580),(1141,60480052568134),(1142,8302025742199402438809),(1143,13540387581146570522690),(1144,1324114368627269641),(1145,9335137996365948010692),(1146,8389509214),(1147,1139534415078629538),(1149,8389509182),(1150,8412435941729172750400),(1151,67077793103919),(1152,815239503753166984),(1153,127006345150630),(1154,475422778704764485921533329460),(1155,626473224678613065226743316512),(1156,490925348289396781),(1157,9445872508951536042172),(1158,262470492037476332793191841836),(1159,121510263562405),(1160,117110606307475),(1161,302091223272141173928258707500),(1162,8301994206003068993669),(1163,990910129817165977),(1164,135252682129555),(1166,8117382639083788173460),(1167,68010268698602297355346065),(1168,53332153073729),(1169,84122639433780),(1170,62129319952446),(1171,76473782525632612777050160),(1172,12617949332),(1173,105015844151461),(1174,1071984270166769830),(1175,16980025492),(1176,869299194305052817),(1177,1080943082923106385),(1179,98409847750676),(1180,1134990675491397717),(1181,6641553030194527731764),(1182,7895931627206777421888),(1183,88520954478656),(1185,1153060607592603709),(1186,127004734316631),(1187,6308978750),(1188,77380587593335931865440464),(1189,14161330326),(1190,6308741171),(1191,1139534415481462938),(1192,77380587521269540660576461),(1193,46733808001044),(1194,8412706195644597207193),(1195,77379554463061318557016224),(1196,118209446723734),(1197,14429741209),(1198,1153060605781213337),(1199,8389492796),(1200,15905824828),(1201,972865490711019653),(1202,9076816018191838306482),(1203,53332153090118),(1204,67627549253702),(1205,72543998542330374631268369),(1206,2271904730338006202848682145497134),(1207,90712930852902),(1208,4362469408),(1209,6510092336),(1210,83572547723273),(1211,32039670540121858879045636),(1212,2150190453584585897409895756611588),(1213,633901773896662832675353378978),(1214,8389378113),(1215,563003286044147789),(1216,67627213692964),(1217,12148048020),(1218,55531042127892),(1219,9335097462319832735908),(1220,13825794191),(1221,454917442998018089),(1222,486444290798026772),(1223,486444291267928132),(1224,70427898945374174525563028),(1225,1108009767845683387),(1226,16980025491),(1227,16845094974),(1229,454892702644117542),(1230,1080969476504428688),(1231,16980025477),(1232,14966300737),(1233,8389492828),(1234,9335160511064878760114),(1235,62129588150313),(1236,486444289657053225),(1237,1139534415213011092),(1238,1026926273861558336),(1239,127006345150599),(1240,55531511914578),(1241,1153027620096827559),(1242,414377898519330836),(1243,91811972677640),(1245,55531042029576),(1246,6510313504),(1247,1026919676791791668),(1249,563017029805252677),(1250,84122639843412),(1251,12617949348),(1252,860289795288826018),(1254,906208985126926689974234890300),(1255,12818792558),(1256,62128917102600),(1257,62871263824369476659413128),(1258,125906699329709),(1259,131957436039345),(1260,563009333223923732),(1261,67627213692996),(1262,869298644079460514),(1263,117110941851801),(1264,12147916837),(1265,103915996954786),(1266,68725651431484),(1267,563000536661000252),(1268,55531042111558),(1269,139104060448961),(1271,382843355278901268),(1272,103366241173637),(1273,99517749108884),(1274,8117414157133347430533),(1275,77380587552798587014054061),(1276,436895898602676292),(1277,563003285842878496),(1278,972894631594459229),(1279,8560320698775009263749),(1280,67077793480751),(1281,563017031214735452),(1282,454892702174330888),(1283,60480052568151),(1284,7674638263316085088398),(1285,68725651243059),(1287,72845455256526777146785932),(1289,4362567712),(1290,8389402686),(1292,1126035161941188755),(1293,594278926303732231058777817224),(1294,936832844864536709),(1295,42540427871886547525338012638814404758),(1297,66498779058364432614293574),(1298,122060220833945),(1299,720660063086346249),(1300,292766963879641105),(1301,67077793366063),(1302,1044961022799618212),(1303,544758907138594382882588139556),(1304,68010194893611054185111712),(1305,1044961022799282285),(1306,8188051521),(1307,8187994177),(1308,1035926876180766772),(1310,972869339471618183),(1311,104464745554007),(1312,495452589698629654),(1313,633901773084789917900367741088),(1314,67077793439838),(1315,12886466733),(1317,74357239914028594649227462),(1318,563003286044237904),(1319,118761685827731),(1320,55531041751060),(1321,8302025731202809495692),(1322,563009333827960868),(1323,121503618965591),(1324,255044061170305523542269575212),(1326,35737282355232),(1328,135253286338695),(1329,131957435981998),(1330,8117414164280978440340),(1331,33551491928950896100589612),(1333,7969961801733610061959),(1334,1080990366486618164),(1335,4362567728),(1336,7969808689242353901701),(1337,62129320009798),(1338,1153027619291414688),(1339,1153054008711332000),(1340,62129655570480),(1341,77379554490089513994952849),(1342,67627347927110),(1343,414377900465856583),(1344,77380144799408473029337248),(1345,9445818456959042035872),(1346,9445746396066469306528),(1347,563017031214735420),(1348,74357461319966529617059902),(1349,609139043400997663483308130470),(1350,12818817118),(1351,563012082606833700),(1352,76473450434700800018735264),(1354,132506252222626),(1355,972865490711134341),(1356,139100368961689),(1357,9445840957362442461344),(1358,9445818439364976591008),(1359,127006345150639),(1360,56631157776406),(1361,77380587593326032837787810),(1362,1153060609606820033),(1363,1139548159779283132),(1364,9445602263832338890897),(1365,9076811516241478590614),(1366,1153060609606721729),(1367,103366240837765),(1368,54432000286740),(1369,16980025497),(1370,1080990368634101844),(1371,8389320766),(1372,1324083581899038729),(1373,9076843046387410083975),(1374,62128917086216),(1375,7969952809929397239961),(1376,67074571862063),(1377,4612194984565687418948),(1378,62126970511368),(1379,968391031027835033),(1380,1044928033289609351),(1381,8892371100950437871782),(1382,8449626707038779580580),(1384,12818817111),(1385,67627347927078),(1386,127005539614855),(1387,1107991073597341844),(1388,1031423832416747653),(1389,135255970693295),(1390,135252078354582),(1391,9335183004320849477782),(1392,62129319575569),(1394,127006345175190),(1395,864775249416683572),(1396,62129655119919),(1397,1080943079768596521),(1398,2535563669437486587768802113921030),(1399,1153027619224289430),(1400,56631627399206),(1401,56631627538470),(1402,1139540462862303355),(1403,9335043396576530505822),(1404,8389320769),(1405,9298239956233342033961),(1407,6494006103054195196039),(1408,8855464055267173736489),(1410,1139516821281816738),(1411,9076870068535266418886),(1412,9076838540037124833391),(1413,7969952822021810364549),(1414,1130533264211607716),(1415,1135032458745126981),(1417,508942496181780497),(1418,117110136447109),(1419,7785287196512965771396),(1420,77380144799411771899838671),(1421,7859263343234412232836),(1422,56630687973398),(1423,756688860172288040),(1424,810732055700734004),(1425,62129655119889),(1426,7342619381939397869702),(1427,454896551270432809),(1428,67623992074276),(1429,62129185644621),(1430,121502545199136),(1432,4612194980714644938793),(1435,382843355748802580),(1436,609136625549358410579149946928),(1437,62126769381408),(1438,77380587534779238151790760),(1439,869296994543485073),(1441,609139043400997661833436709030),(1442,6510305342),(1443,7822234720708013883476),(1444,1139540462862303411),(1445,9261373529272213880982),(1446,53332421550112),(1447,1153060607593250939),(1448,508942496047636512),(1449,2535581007851702181243768159764486),(1450,7859209291242790887558),(1451,563017029335531597),(1452,234198726703366148),(1453,50583642480660),(1454,869299194305052825),(1455,53332421550148),(1456,831924723608170158329017245737),(1458,307041169708493863709275947074),(1459,75869171951797976918310974),(1461,981897982156210240),(1463,7674638256168252801157),(1464,9076870068535266394247),(1465,82470956228702),(1467,770107),(1468,794683),(1469,7584178256),(1470,7969961813278951940243),(1471,66498963705999737238995084),(1472,563012082607071317),(1473,138553766846531),(1474,16912310332),(1475,68727060865084),(1476,37782916774043436552929324),(1477,76171182081789450612244640),(1478,103366241058964),(1480,68727060865116),(1481,3800484178484821090336),(1482,68725651243067),(1483,8187682863),(1484,887308094182588581),(1485,6308634671),(1486,91882494784757880850841616),(1487,307042983687519092713074475052),(1488,277330607695589446404865884176),(1490,2271892347914856037619194541916176),(1492,7181475876),(1493,12818587739),(1494,8301994206003069091976),(1495,68725651284027),(1496,59380540940356),(1497,68726255534157),(1498,59380540940324),(1499,56631426277455),(1501,139101174407332),(1502,55531578957860),(1505,1139543212245614785),(1506,876638),(1507,6308765755),(1508,106115020128404),(1510,990910129817288852),(1512,67076719501344),(1513,68723839295520),(1514,37782953708079925550268453),(1515,563009333827764284),(1516,53331616120840),(1517,108312969494662),(1518,4612140933121606918180),(1519,4501446957881608257557),(1520,10134151233),(1521,130857387729065),(1522,2535563670948496279326200072478766),(1523,118210252152982),(1524,14966300734),(1526,12684599388),(1527,53332622934033),(1529,88859811116179601865359365),(1530,126457663250599),(1531,7382483003),(1532,8892168410377017901201),(1533,4612194984565687156772),(1534,2271899778577775274351287710793772),(1535,2271899778577775274351287710793789),(1536,277332120402588641210264829996),(1537,9335137974920974377105),(1538,1085495069049110703),(1539,981902380337037398),(1540,14295769269),(1541,2150168177918171692144604718940204),(1542,50583642480708),(1543,9335115471767049961634),(1544,887268506998317097),(1545,116004651442244),(1546,9335137992517187502225),(1547,110016824881920224040419396),(1548,9445872508951535780027),(1549,14942340134597927993410),(1550,14610298741271156064322),(1551,9076843046387410583687),(1552,563012082606932016),(1553,1080987069898653895),(1554,1085473625552068770),(1555,815220258809544789),(1556,72845455265533976401526924),(1557,56631157776446),(1558,68726725247067),(1559,9335178522162772680869),(1560,68727060881470),(1561,138555311235258),(1562,508966138433806377),(1564,8117490733720645304465),(1565,959366238379032738),(1566,131957436063918),(1567,53331616104480),(1568,15089670863666976956420),(1569,18777495598732707489532599266479063046),(1570,10773132750418941878293),(1571,56631426162767),(1572,10847149439983603220486),(1573,88255311515560969450618884),(1574,563017030878896181),(1575,4564077015301645584507787325751447),(1576,138555311210687),(1577,981902380739747991),(1578,11140587543),(1580,62129655570512),(1581,67077122302031),(1582,563012083211083824),(1583,9335065929974743072916),(1584,9445872513900143747292),(1585,88859811093664354722414601),(1586,972895727750684820),(1587,126457663250569),(1588,62129319952422),(1589,1044961020786016365),(1590,77380587498711402630520873),(1591,130298906689604),(1592,9076798002144061571225),(1593,1139543209829220512),(1594,62128917299232),(1595,9445818456959444689056),(1596,508966138030718993),(1597,126458804101254),(1598,62129319985231),(1599,62129319977025),(1600,972865490711117959),(1601,62127776063527),(1602,7674638263316085088392),(1603,9335178527112722612397),(1605,7121298999746791473297),(1606,463922444504711231),(1607,68726389743703),(1609,756688860038086696),(1610,1085497268072390820),(1611,116004785676310),(1612,720660063086321797),(1613,62128715882575),(1614,815243901531111464),(1615,16845553758),(1616,9482761484151062667409),(1617,1139534415213011140),(1618,1013430876867567764),(1619,9445872506202488479932),(1621,125906229543045),(1622,55531511914516),(1623,52232909922324),(1624,16040583293),(1625,990910679573217413),(1626,1031449123063652486),(1628,2251609936497483573855380341899308),(1629,8117526774614507036806),(1630,127008962560169),(1631,9445746397716005191833),(1632,1139543212715376833),(1633,62128917299217),(1634,7248584771),(1635,8302034753247350751377),(1636,1040422783521898583),(1638,2150175605558518084890695901233196),(1639,4362469393),(1642,8523368657784919343254),(1643,563003285440069692),(1644,1153060608667197633),(1645,1139543209829277849),(1646,119860593524888),(1648,76171588009256407979933851),(1650,9335178527112722751676),(1651,66498889919009148279898245),(1652,119859586490514),(1653,9076770979996205965462),(1654,1107991623152009366),(1655,26391030702085),(1656,292768063391268881),(1657,9076798002144061571207),(1659,9335137996365948010660),(1660,70126147164364328817426564),(1661,37480611406061045989883948),(1662,1139543212782297220),(1663,1013428673683030152),(1664,1139529467276443801),(1665,139102651064473),(1666,309517956776590750106926620691),(1667,68725584339012),(1668,121510061416542),(1669,1139543211977121945),(1670,1013428677710069908),(1672,968373436022988947),(1673,990910679572709523),(1674,8302007728900203028615),(1675,1040457421158785193),(1676,279806489139381420537086984228),(1677,1139534415213011077),(1678,62129789476881),(1679,1135039063399170237),(1680,508967236401635369),(1681,562985691106394148),(1682,7382720599),(1683,262472003526792244406432153644),(1684,65894242622850078675615876),(1685,128108541542441),(1686,959366236768223379),(1687,1107983376009314367),(1688,9076798003793396162710),(1689,127005539770518),(1690,792726454290980997),(1691,1013429776952729733),(1692,135251071516819),(1693,563017029805056045),(1694,1013428673683046548),(1695,6510329873),(1696,135254091743382),(1697,626473225859204676597299257377),(1698,67707742059733873673289876),(1699,9335137994716412084412),(1700,1013431976379072665),(1701,968378385436033174),(1702,91816133935174),(1704,1153060608667312321),(1705,1022438075987951764),(1706,123160269398222),(1707,959366238378950809),(1708,5192923329041194539364670300881056),(1709,972895727280791687),(1710,1135012671898681519),(1711,959370086871089305),(1713,131957302001805),(1714,53332622811168),(1715,7181320242),(1716,5839003670),(1717,17946728128607861300258957993254961196),(1718,125906229338245),(1719,9335065929424987136153),(1720,116010624778388),(1721,62129655259183),(1722,9076770979996205891737),(1723,131956831281231),(1725,14832083004),(1726,55531914567716),(1727,6510092348),(1728,9335119980315284979874),(1729,1130524467044843668),(1730,1071984270166507670),(1731,9297920205609078169724),(1733,689133216293068936),(1734,77380587593326033643094178),(1735,59928753053766),(1736,8560320698774942154901),(1737,8412679160296561352741),(1738,68726859505751),(1741,1134986279256858705),(1742,596758434119235748101247860910),(1743,135255165485222),(1745,32038674249289998237229062),(1746,62129789739056),(1747,1008926177124515936),(1748,9335137992515240870041),(1749,139103053660312),(1751,9445602264933595480209),(1752,122060287959187),(1753,77379554481079565961142425),(1754,1067474069577007252),(1755,67103352950413652806238343),(1756,118211661512857),(1757,262472305979671137239970709570),(1758,67077793480783),(1759,5839142991),(1760,9482765963555997745204),(1761,309519165997544756919495245870),(1762,123709890871443),(1764,9076870067985173766183),(1765,1153060608667295932),(1766,55531914371117),(1767,68726255476821),(1768,6912958551),(1769,68725987008574),(1770,20771337609745775615891122542405337132),(1771,9445746397715736731808),(1772,3394583752918373408805),(1773,131406002446473),(1774,990895282853200005),(1776,454892702644117512),(1777,1031444175731146949),(1778,1108003717779865753),(1779,463926292661051433),(1780,62129319977008),(1781,972865490711134355),(1782,62129655373872),(1783,972865490711109768),(1785,309521885859214903958502326316),(1786,292763115857453076),(1787,1643872141999194156),(1788,6510313552),(1789,56631426015279),(1790,14832607357),(1791,8302030241950336450612),(1792,40878426359450087458638480498427609236),(1793,122106119944511073196294188),(1794,7382507579),(1795,1085497268072390852),(1796,68726725238869),(1797,7121258459652959781012),(1798,454892702644117521),(1799,71335183677961894102401192),(1800,106115020120188),(1802,549493036447842323),(1803,963883583310864535),(1804,36875705900513246224834593),(1805,7969952790685863182469),(1806,9445872508950931685538),(1807,490917101146767368),(1809,118210252030105),(1810,9076798001593164546198),(1812,116561924366473),(1813,1013427028241186964),(1814,17614197983535865760865219207527497748),(1815,62128782958640),(1816,1139548160517701825),(1817,9335065932723052249140),(1818,508942496182009897),(1819,68726725271643),(1820,68726724976693),(1821,20771378196846996932004104412875571244),(1822,1153060605781328048),(1823,7084198304777780068393),(1824,1153060608667254845),(1825,2150158270771006118243477641109550),(1826,14647012043646870560774),(1828,9076694398458353827972),(1829,68727060881502),(1830,508942496182009901),(1831,563012080190865453),(1832,62129789599789),(1833,307041169819187842248950251586),(1835,2515281263158676100723159224303636),(1836,436895898468458528),(1837,508966136890007593),(1838,20771479616327491793506325358654898242),(1839,563017031214809165),(1840,6375989316),(1841,8388993063),(1842,1819512527936544812),(1843,508967237945180222),(1844,463924642387099655),(1845,1035947774888738918),(1846,7121298993149788831904),(1847,2535563671855448907461402672087084),(1848,62128715710511),(1849,309522188201296226113074610220),(1850,981897982156111924),(1851,1085493419445690537),(1852,43985162919943),(1853,981897982156013608),(1854,869291495843684413),(1855,14905446628856040955950),(1856,486444291670319145),(1857,56631627382820),(1858,5132068672287477190466749028532369),(1859,277331515939669825596911108140),(1860,1008890439170834528),(1862,14315123785353289572356),(1864,125906699329705),(1865,77380144799410672119685280),(1866,1013431426824650904),(1867,1107983376009339027),(1869,508958990064410672),(1870,17614319690372888063741565640496234533),(1871,99516004081798),(1872,4612109407376003186714),(1873,127555161366691),(1874,1080990919531241622),(1875,106115691282594),(1877,123314603042283878139674690),(1878,508963388110798895),(1879,127005741097110),(1881,83572816838708),(1882,62129319952449),(1883,990879888884990013),(1885,1013416030373085308),(1886,2515298597341762042045660530327618),(1889,62126970707985),(1890,53330877685777),(1891,508960088904769553),(1892,1040437628338716822),(1893,77380587498685011130130452),(1897,633901773564567400001813487778),(1900,139104060399804),(1901,302088502893881115386365616172),(1903,9445872502353861918882),(1906,508960088904769543),(1907,270245118056177705),(1908,7584096273),(1910,508967235126427693),(1911,304565289076457720656460890156),(1912,2515298594319410563487744236470320),(1913,65287897906426778783719557),(1914,508967237945114662),(1915,1783520567308533806),(1916,15235268758),(1918,139100368863366),(1919,1153060608063275196),(1920,626470506182461410585037144232),(1922,9445872482558088585249),(1923,8117540287062857785477),(1924,8117526762517664243845),(1925,139103053307988),(1926,16510115990),(1927,990909030104334469),(1929,32439150084116),(1930,1040433780048060578),(1931,12684107808),(1933,2515296119950599907164331102814244),(1934,8560329707623531487365),(1935,32989308690452),(1936,1040422779696635926),(1938,8597223168829962453044),(1940,292763115857379348),(1941,508966138030858281),(1942,42041926823505998320409213427078471828),(1946,14905446628855973748768),(1947,9335047913926496256052),(1948,6107619350),(1949,378313914779222020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690463 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179637185bf05d5 0xd3c48285bf0dc5 0xf0c3be8b6b07ce 0x1a8425284a3077a) (w 0x164462f86930d32 0x1afc27880ef11da 0xf9e16885390b4a 0x12aa2c8c3c30b8d)) (q (w 0x14c0f083e705a2 0x78407a804b056e 0x12ae1a785e487cf 0x23b462f86990d42) (w 0x16fe29c84f101de 0x16422f2c34f03c1 0x3f46b44591836a 0x92c478872d001e))) (q (q (w 0x16ec59c400f8b96 0x89c35c86e30c12 0x1b403581bd001e 0xa2c35381ed03ce) (w 0x351c02585a50fae 0x1efc003818d0a72 0x2e340f082b70362 0xf9c0f085bf0bca)) (q (w 0x78407a82b700a6 0x802007c1e10632 0x89c55d88d904be 0xb2416383a300be) (w 0x3cb4255405f8d2a 0x17c02985390996 0x19fc0f081ab1a2e 0x169400785eb1e3a)))) (q (q (q (w 0x1a8a029c04b056e 0x3d4029405f8d4e 0x17ac265854303c2 0x3e02582b7001e) (w 0x149a025c60919b1 0x1c1c39f40538aaa 0x396c2d681ec83c3 0xade239828b157a)) (q (w 0x22a218cc9471a31 0x11cc20f43e79d02 0x6546be441f9172 0x150e07b8ad88957) (w 0x16fe25084eb09bd 0x138c277855d113d 0x1aa417b86a10a9a 0x17fc4e78bc50212))) (q (q (w 0x188c4f545e58bf6 0x194e3278b068bff 0x179644985e50fa5 0x1c38487fb1e75) (w 0x1c7e2cf85c28cff 0x18723a5c10905f9 0xfbc2474427884e 0x32fa1f7c40d0826)) (q (w 0x33cc1f6475f8a5a 0x253c09a86e087db 0x1d9e29686b70b2e 0x1d9c3f9c0030f95) (w 0xfbc3e447678ebe 0x2124007884a87df 0x1d7c0b783ee904f 0x1d9c29685970b26))))) (q (q (q (q (w 0x26fc4c6883887df 0x18ac1a386e48b27 0x1adc1a486e08c57 0x20d23afc52d0dee) (w 0x6ea3b3c8330006 0x21d610281fd0b76 0x3c43bc0030ef5 0x66c29388829153)) (q (w 0x1fc245fc003001e 0x27aa46bc7f50006 0x238e0ca8bb50c12 0x20ca47cc3371485) (w 0x1bdc5524905801e 0x6c475383909237 0x1ea249acbbb0686 0x3b4c59f888915c2))) (q (q (w 0xd541a4839304de 0x17fc4418ab50dda 0x1bdc49a83d7001e 0x17fe48d86b90d56) (w 0x206c44088e31105 0x23e448283d7066e 0xf5e00786f70bfe 0xf5a2ffc00f0fe1)) (q (w 0x2a9a1ebc5ff02e2 0xae44d982f50d1e 0x6c4753838f1da6 0x2eec16283430dee) (w 0xe3e35f8e110eca 0x106a2ffc8f70f91 0xd240b884310b6a 0x1fc42758ca30a72)))) (q (q (q (w 0x2a42471c6f70fea 0x238c2ff48f78ad6 0x2ec21ebc75f07ae 0x2b4c37645ff8762) (w 0x23e635f8eba91c7 0x24162e1823f1c1d 0x1f0248dc7f307ad 0x1bdc3df87cf1d96)) (q (w 0x1f8e47c85410fc6 0x202c21c88f719b9 0x5c43f180cf029a 0x1bdc2a0834913d6) (w 0x5223f1c91b0ebe 0x3a9c07c8a1f018e 0x1d7c20d8021002e 0xf5c47c838f095e))) (q (q (w 0x27ac317862d02e2 0x1bdc1a486e10d72 0x52401d809081f3 0x114427480c70296) (w 0x3e42b5859908fe 0x18b431786990d72 0xd244f581710dc2 0x246c354875f0dee)) (q (w 0x179c0c38f148077 0xec3f140f98b4a 0xe3e1b188fe8077 0x1fd201dc5410075) (w 0x1aa46ba43d792b6 0x2bbc084856e8dc3 0x16742478721160a 0x1d7c37b85970b6a)))))) (q (q (q (q (q (w 0xec3b28da902ee 0x301c00187a4891f 0x225c59187aa8adf 0x159445f475f8006) (w 0x1e962b8887d1112 0x234c36e868f1535 0x9bc3d2875f0c12 0xd9c1c883950686)) (q (w 0x1d9424784ef0476 0x5dc37b8da9066e 0x256c46b423b8076 0xf5a11dc03b0476) (w 0x8ec278848f001e 0xfba01dc5410076 0x1a3c5a5423b8ad2 0x156432186f0866f))) (q (q (w 0x43408583a28687 0xb2c14b836887af 0xa5e17982f904b6 0x2d9a1f7c3291dcd) (w 0x101a247c68f0d32 0x3d4652468f8a32 0xb3408580cc8dbb 0xe9c26f475f8952)) (q (w 0x39cc3624765874a 0xc42547a58d96 0x25aa405c8270fc7 0x1e1c310482788ee) (w 0x248c17346218e7a 0x361245fc2d10636 0x85c0ea879d04d2 0x23de192837491af)))) (q (q (q (w 0x24321c8c3350721 0x11dc3d648f99766 0x10242158d9c9237 0x2b2403e88ce926b) (w 0x233e3bb81d10406 0x2506001800f10fd 0x12ae25586871309 0x26660c3818b0bc5)) (q (w 0x26ce41a800f0ecd 0x32524dcc2af1d45 0x18ec47d49c18c46 0x61c00d81569397) (w 0x109403841578316 0x22a457c881080e3 0x6c00a801f0efa 0x27b62148dba939f))) (q (q (w 0x61c0c483690e95 0x1b2a10ec223043a 0x355a3a5c4c90a2a 0x1392506c1850312) (w 0x1aa40848a2518f6 0x1d2a508c4ed0942 0xfe23a5c3ab0b5a 0x171a50bcc4707a2)) (q (w 0x1aa410e4a1f8c5a 0x7c00d80150f26 0x61431185c6843b 0xc941704a218316) (w 0x28ee222890c85c3 0x8763de89cf0439 0x1c221c0c0d10701 0x125c25d49cf87b2))))) (q (q (q (q (w 0x11d41fe4a4381a2 0x30c462a8a409493 0x2b4451f4a5b8c7a 0x256c3fa88a91022) (w 0x61c00d8015003e 0x6145164a3f8f7a 0x256c3de418b8316 0x7860f08290945b)) (q (w 0xa461d686111195 0x30b252fc6a909bd 0x14ec2644a698a32 0x15a429585969523) (w 0x182c1d88bd69527 0x1b7629d86dc9537 0x2b440c381891205 0x7c00a88a91022))) (q (q (w 0xf5452d4aa58036 0x20440c38aa50f2a 0x6c00f80151152 0x296c516879294b7) (w 0x28b600d801f002a 0xa4252dc6110d89 0x13bc1bf42918a46 0x102c20884170eca)) (q (w 0x1044277856c86ff 0x2a965168765882e 0xe9c1d286a909c9 0x2a965528109145a) (w 0x42455286a909d1 0x1e5c51683a7074a 0x15341bf8796954b 0x2aee28f8576954f)))) (q (q (q (w 0x36d42e3823d14c9 0x16dc16c8bd6847b 0x2b32532c3b1130a 0x7442fa4ac9846e) (w 0x301a566c5e70bba 0x102c2088aa50386 0x131a567ca2d082e 0xe8c5678515138a)) (q (w 0x301c001877b074e 0x105c2058411154a 0x219a567c797145a 0x1e5c5678da709e2) (w 0x2a9460380030ef6 0xe8c20b840b0822 0x2b3c6d3853b145a 0x2a9460380030ef6))) (q (q (w 0x28b420b840b0822 0x2a462788a9090cf 0x82567c68309a9 0x16941f186a30a22) (w 0x17142f48d1e95c3 0xf0c0da8591171a 0x129418a4ae38b4a 0x190c47a4afd9a5a)) (q (w 0x1e4a583ce2f1607 0x1e4a588c0db01d6 0x1faa591c101020a 0x1cc3c947eb81ce) (w 0x1f43c94b2f80f2 0x1ab41984b3380ee 0x37ec5c943018602 0x282c59343318b42))))))) (q (q (q (q (q (q (w 0x5960b28a289417 0x12e2514c2890575 0x14842be41f383e6 0xf8c329457d88da) (w 0x26464c884c48ca7 0x29a59ac0451e0d 0xcd222bc0b108ae 0xa2c47b429b8536)) (q (w 0x116c22e84e091ef 0x1a941f18a4a9673 0x2d0629b8e929497 0x2d2e62487330741) (w 0x2d8e11a822f06f9 0x4ca5b3c5a510f5 0xc340a645098a12 0x1b479d4147828e))) (q (q (w 0x2da62338ebc861b 0x130a5b5c5691a61 0x3a42614b6d8a66 0x2a460748a9096eb) (w 0x2e36116822b05c5 0x10602080c30749 0x49c26180391635 0x5ac29d8a911902)) (q (w 0x2e3e0af8cf09637 0x1414229842d1ce9 0x2e8e49184c29727 0x2e9e241847d1bfd) (w 0x2ece242847f1ce9 0x23e206853f011d 0x2a5a5dccaf91069 0x9ac04c4bbf82d6)))) (q (q (q (w 0x2f063218e6e84d7 0x2f2e08381030f8d 0x2af45e7c06b07c1 0x26125f5c47313d2) (w 0x3a4c73a4bf1982e 0x305e11d8a811c66 0x30b623e84831ce9 0x165a61bc16f0b39)) (q (w 0x311e5408c771bfe 0x23d2624c60b1869 0x18ec47a4c558aca 0x370c29286c498af) (w 0x1dcc1b183610a4b 0x159c2b086ad0e8e 0x1dce1ec83fa8e8f 0x39ba0aac155118d))) (q (q (w 0x8ac5da4c5f86c2 0x60a63dc60f14f2 0xcd41c94c8987d2 0x329623986629923) (w 0x20e2654c2810cd1 0xa6c5544cb79406 0x144435e429b94ea 0x3b4a18ac3150d46)) (q (w 0x33214ec29d160a 0x1a9432940cd859e 0x194e2ae8c74859f 0x9aa491c9230245) (w 0x13c43b3426b88c2 0x13b426f4a7589de 0x118c6fc44df8942 0x334641b8ccb8a2a))))) (q (q (q (q (w 0x1aa46384cd38a82 0x337e2168dfe98e3 0x19a42d688271071 0xa3403781ed158a) (w 0x23e2671c8411026 0x1abc358827b050e 0x182c50186690d02 0x9ec5f1883884f7)) (q (w 0x10f4231883d105e 0x338c23f87a108aa 0x118c66f847f0f42 0x334c42188410a2a) (w 0x9ec52b883684f7 0x1a9426f42879082 0x104c2a58287106a 0x2e4c13d848b1846))) (q (q (w 0x2e9c3e08cd3085a 0xeb425f427b99a2 0x2e4c2c48c46850f 0x332c41b858d0b1e) (w 0xd5441f882c89bf 0x30c418d8d1d0cce 0x2ecc3d088e514da 0x118c2c6858f0a5e)) (q (w 0x20ec26f88410a2a 0x9ee669884304f6 0x104c2a584a114bd 0x2e4c13d848b1846) (w 0x9ee66984df085a 0x104c2a584ed0f81 0x137c13d85890916 0x20da13dccd3085a)))) (q (q (q (w 0xc419813d0a76 0x1454231827b106a 0x10b63a9802a84f7 0x37da26fc63d1ccd) (w 0x152e5cf861f0c96 0x152c1a186450ce5 0x152e2d785b30466 0x1bbc35585411191)) (q (w 0x210c01d882d06be 0xde62ae83788b13 0x1e7214ec6f50539 0x3904509458d9916) (w 0x192e18d8d7e8b1f 0x14743a9c79b1bf1 0x23e64ed86ee907f 0x29624edc2b31b5d))) (q (q (w 0xeb44fc4a57978e 0xb3e2f482ce93f3 0x1ad4416835d0e79 0x111c37886eb1982) (w 0x1e1c2bb83f90a2a 0x2e7c30f855908ca 0x1afc32d883d105e 0x16bc119883f0c12)) (q (w 0x1bba41fcb5f1afa 0xfe42b98805900a 0x1e2406a800907c2 0x1d8439b87170eb2) (w 0x111c1fc4a598e6a 0x297e2ac84650dd6 0x401383e107f5 0x297c3b08a590eb2)))))) (q (q (q (q (q (w 0x16844fc89b1130a 0x2d7c41f86810d0e 0x132c41e882f137e 0x20fe41c865b1366) (w 0x12842768f371745 0x27e64d9883f1066 0x39d40ae86290b1d 0x38cc11d8c17105a)) (q (w 0x20dc6e08a750076 0x163e32d89b313f2 0xfe41ff804f07c1 0x1564232857693f3) (w 0x1b1424988f494b3 0x1ab446388e505fe 0x29b603d8b6e8927 0x165a0e1c1c31081))) (q (q (w 0xbca13dc59b04f6 0xfa466a4b93951a 0xb3408582f89747 0x1be44504ba78d52) (w 0x37468648a18566 0x3b45854bb38f8e 0x13b42508bb31617 0x305e01c8a909767)) (q (w 0x60a26ec0ed09b9 0x13b45d9818380ba 0x293c1f18d549767 0x15c42768a11144a) (w 0x12843e380dd0986 0x13b40c14c2389da 0x60c5858c228307 0x20da0c1c4ed0942)))) (q (q (q (w 0x24320c1c1831766 0xacc05845538aa6 0x12bc4914bb382e6 0x60e08484ed0306) (w 0x1f02118c2310b6d 0x37ec37649238306 0x274e0bc89d29847 0x39d2623c6f91681)) (q (w 0x2f32645c5690ad6 0x11942ad4bcd8786 0x332e13486568ab7 0x5ac00980e5011d) (w 0xfc21a83c6811f 0xec4305898c807f 0x414080877a931b 0xc2c11c89c899a3))) (q (q (w 0x1392669c1fd1393 0x310a633cceb18ce 0x1762621c4990936 0x231c402841504ae) (w 0x1766356855f1a4a 0xd5e1ad83570e0d 0xd6e44580031131 0x21e643c800f10b5)) (q (w 0x82c134c26905f9 0xb9a66ac6a703aa 0x2b9266fc2c50616 0x3260628cdf0192) (w 0x2b9266fc10b07d5 0xc3c18989290182 0x169435380c90d46 0x37c17540c9858a))))) (q (q (q (q (w 0x89c0d885c3048a 0x7c16285a503aa 0x30417c4ce38192 0x33c63538ce3058a) (w 0x6c42e1824505d5 0x89c66f8cd499e7 0x177c22d8cf119e6 0x7c0648ce310f6)) (q (w 0xb142d286a70032 0x6d46c88ad88193 0x28b44e0880c88b7 0xc43f4cdf830a) (w 0x33c666f881099c7 0x16940d88d9119e5 0x298443d4cf3858a 0xb142d286a703b2))) (q (q (w 0x3436001879299eb 0x116c0648cf50ef6 0xe8a22dc2c50b4a 0x30ea4ffc5c513fe) (w 0x55c2d28c05058a 0x27fa67ac6a708b6 0x17740ec83a5036a 0x55c06485a50bbe)) (q (w 0x1e32687c6a708b6 0x27fc0da8d1790ce 0x18c66a8a629a33 0x169468c81d910f6) (w 0x116c0ab80c9058a 0x55e67a8d0f0d4e 0x6d45ed8ac70f2d 0x16940ab80c913fe)))) (q (q (q (w 0x30cc48b87bc88b7 0x1a8c22d822319be 0x169416281570942 0xfa460f445b8d4e) (w 0x193c31b487b8d4e 0xbac2e180170676 0xe8c0218bdb0782 0x2a9c37540438b4a)) (q (w 0x6d41d386a30d56 0x89c4b280430b8a 0x26640ea863b19e6 0xb1435385e30bba) (w 0x55c43d845b0192 0x1b5c31b40438b4a 0x89c35181d50e26 0xbac00b8965094e))) (q (q (w 0x17142e18d910782 0x1a9c67983a5036a 0x21ec22d80c9058a 0x55c02183e30b4a) (w 0x6140c58cf88087 0x21ec22d8043002a 0x2032021c5a502ae 0x129c4d240c9945a)) (q (w 0x5c1e08a1e82af 0x32ac724418b836a 0x32435382c5174e 0x116e02185db0bd2) (w 0x1a9c530810f05f1 0x3a5c724410f858a 0x1af2253c2c51ada 0xc4e18986bd925e)))))))) (q (q (q (q (q (q (q (w 0x1a8c18980c11649 0xbe41f5841318a6 0xb142d2890314c2 0x10c2f480c90bb6) (w 0x1f5a189c45b0d4e 0x1a9c06485db094e 0x277222dc0430bd2 0x43c488890306ce)) (q (w 0x2adc415410f858a 0xd5400783750516 0xc4c2f582c505ea 0x116c02185db0d4e) (w 0x38ac27a445b8636 0x124417589910b7a 0x3ec03184d516aa 0x116c25383cd058a))) (q (q (w 0x17a406485db0626 0xb1417c86a70086 0x1f2c02186a70bb6 0x3242ed86a7094e) (w 0x43c3e180430bd2 0x17a406485db094e 0x43e18986a70086 0x16442838437002d)) (q (w 0x1514263445b979a 0x42c6968ae1077a 0x2d54351845b074a 0x43c1f483e30942) (w 0xb142d286a70626 0x43e02185e90192 0x34b457e85110d79 0xb1425086a30216)))) (q (q (q (w 0x1e32189c6a70b4a 0x10dc68f445b954a 0x6d42c882eb0daa 0x11746654437979a) (w 0x13a42f38d4b094f 0x141e353810d03b2 0xc4a21bc0f7086d 0x141c21b845b01c6)) (q (w 0x169435384a10d46 0x43c02185e9058a 0x3e40ea82688627 0x32416286a7044e) (w 0x9a608780430bd2 0x277407ccadb01f1 0x1a9c49489f30666 0x10c2f480c9058a))) (q (q (w 0x3e41134437821e 0x27cc283c30f08b7 0x17a406482c51222 0x2864071810f0086) (w 0xb9a288c5a50d4e 0x1a9c35189f30a0e 0x17a406482c50b4a 0x89a283c10f0086)) (q (w 0x1a9c22d45bd95b6 0x10c2f480c9058a 0x2be43ec445b821e 0xc4c3e5800f0bb7) (w 0x215444b46bd8f86 0x87c32b46d5903a 0x6c60d886308daf 0x17a435381d91685))))) (q (q (q (q (w 0x87c204810f0086 0x16941de81b108b6 0x1e3614586648c63 0x18c41d38d6d0d79) (w 0x17a406484370a0e 0x16f2283c5110086 0x102c0ec85e70dae 0xb14353850701ee)) (q (w 0x43c02185e90192 0xef40d884090a22 0x27744ea44098b4a 0x31543ec45079d4e) (w 0x18ec18987cb001e 0x169408781d90bce 0x41456a43138d4e 0xc4e16283130b7b))) (q (q (w 0xbac317833b08b5 0x3dc0da859115c6 0x169420483131a2e 0x144402185e9058a) (w 0x26bc56d85068627 0x10c2f480c9058a 0x169435381d90bce 0x2b742834409821e)) (q (w 0x17a406486a715ca 0xcfc07c445b8086 0x345c4f8833313ba 0x10dc204845b0182) (w 0x17a406482c50d4e 0x1f5a07cc10f0086 0x3c468b43338212 0xb141998ad5067f)))) (q (q (q (w 0x2b52199c0430bd2 0x2b6468b8409821a 0x10c2f482c50666 0xc4c4448003112e) (w 0x1d7a199c0430bd2 0x13a428580df19c2 0xccc08584a90d46 0x1a9c4448003112e)) (q (w 0x10c2f482c50b4a 0x1d7a199c313021e 0x1f2c21bc4a9062a 0x116e00182c50d4e) (w 0x1a9c22d810115ad 0x345a22dc0f90b4a 0x17a41628d6d0b7a 0x4343f9450b8086))) (q (q (w 0x17a41628ad91a2e 0x144622d850b0086 0x16462f38ccb05f9 0x345c03481bd00ce) (w 0x6340da81ed03ce 0x17a416285a50d4e 0x9a2033c10f0086 0x19c17583390696)) (q (w 0xa2c162845b0a22 0x1a9c21b40678666 0xbf219cc2c50b4a 0xd2e0ec85e71962) (w 0x207419c850b0f7d 0x10c2f5800300ce 0xc4c28587c880cf 0xce408087c88673)))))) (q (q (q (q (q (w 0x1a9c0338ad70626 0x119c5a9406781f2 0xd54690866506ea 0x7642f382fd0c76) (w 0x1c3ec8e9f0092 0xa2c06782c50d4e 0x36c28543398f92 0x20ac1a58c9c886f)) (q (w 0xb142d286a70672 0x17ac1998313021e 0xcce03384370086 0xc3e5810d1d3d) (w 0x19c21b83330f92 0x4243e140678626 0xc4c42480031096 0x37c19f433381f2))) (q (q (w 0xcfe21b8ad68673 0x1a9c03383330f86 0xce4175406781f2 0xcce68b81b5069e) (w 0x10c2f482c5021a 0x1fcc3e4434b80ce 0x206c001881c886f 0x142c1a5843688b7)) (q (w 0x40421b434b8626 0xd2e189834b0216 0xd2c07c86a7067d 0xd3421881b0867f) (w 0x16142b582690042 0x1a8c27484f70d72 0x10dc0ab84a9149e 0x43c189834b067e)))) (q (q (q (w 0x1a9c2d282c500ce 0x345c0ec85908363 0xcfc21b81570316 0x17a408783130696) (w 0x169416280670086 0x21220abc1b10d4e 0x1acc72b88890f1a 0x162c371418b8dda)) (q (w 0x62c3df42698dbe 0x18242dd82eb019e 0xbf41a7835504d2 0x1afc162863b0bae) (w 0x15c421e84cb0bca 0x1a9c27484910d32 0x55c2b584e1000e 0x19c1a5833f086e))) (q (q (w 0x43c2f4831301f2 0xcca07cc0430bd6 0x3e40c5c5e703b2 0x19c02185e9021e) (w 0x6c435385a5058a 0x13dc59c818a81f3 0xcfc21b815701f2 0x17a408783130696)) (q (w 0x169416280670086 0x1702021c1b10d4e 0xec44c740679bc6 0x125428d8ea081f3) (w 0x112c27d896c821f 0x1bbc37682510cbe 0x10a435f8b8506ea 0xc9447286ad189a))))) (q (q (q (q (w 0x374076841082af 0x14ac29b8e7a8317 0x9a6165892a8363 0x108204ec0e30139) (w 0x243c4e042eb85fe 0x23ba189c6231c0e 0x239436389cd0852 0x1ab436484fb0d5a)) (q (w 0xcce47d88c70896 0x15e42bd85191999 0x15042ca433f9aca 0xd3631689268697) (w 0x26fc41c867311f1 0x1acc4868285069a 0x1bbc32286430d56 0x38cc20e835f0de2))) (q (q (w 0x15342b58c8b178e 0x248c419882f107a 0x10865b58d36869b 0xd3453a87c50696) (w 0xfc4778434b8fc2 0xdd411786c68863 0xed41fc44f7864e 0x1d7422784430c3a)) (q (w 0x108c6c743b58bf6 0x1c22285c0711346 0x24341da84431cf2 0x135c26884990936) (w 0x1ce4693878711ea 0x23d21dac73b0e7a 0x1616463851184ae 0x3222c5ca210191)))) (q (q (q (w 0x42459145919372 0x1060c280408b77 0x27d204ec0ef0139 0x150460a45d782ce) (w 0x141e1b385068c63 0x188235ec6f51b19 0x41453546218bf2 0xbae2fc82ea8daf)) (q (w 0x35623c6c5fb1801 0x10cc49a47f38de6 0x7ce1d881f28867 0xa5a1cec39d0ee9) (w 0x1a9c56642979e1a 0xdfe2a6837e8eeb 0xc62406cceb1c01 0x77441343199752))) (q (q (w 0x2a412e8098904f 0x1bf42ce40a98162 0xcd4098808084bb 0xb3409740818d76) (w 0x4c600b8d16825f 0xfce6b383f30d19 0x1cd43b786ad0a49 0x1aee28f86c88a4b)) (q (w 0x1b861d283a70dc1 0x1abe35784fb0d91 0x21223b7c46d1cb1 0x110c3c647e38fc6) (w 0x15dc53382570cba 0x1f1242ac8c711ea 0x1bcc65348ef8a9a 0x24460708d12921f))))))) (q (q (q (q (q (q (w 0x30a21e0c3c11c0d 0x121473549178912 0xc0078882924f 0x220c68187d09257) (w 0x1f4249ac92b1122 0x15a44a7850f18e2 0x249a287c0031122 0x18b421d492788fe)) (q (w 0x26c425c88a70756 0x23343598d771ca6 0x22c443586ef0de2 0x21441af841d0d7e) (w 0x15ac73580890dee 0x249c2ca859d0a9a 0x15042b888090a1e 0x10ee001889102de))) (q (q (w 0x10ec287c4ef0fa1 0x165221dc0031122 0x24d2435c47f0ad6 0x24ac448443b8876) (w 0x24ae0b587d0924f 0x57c50947218e42 0xc6c1a48851126b 0x1c8621d87b10e42)) (q (w 0x1c84735892b0b69 0x1c8649385410476 0x1bcc45a828f199d 0x1ec439086f710a2) (w 0xa3e493850f0876 0x23d221dc42514b5 0x89a221c4430882 0x4346a5450f9cee)))) (q (q (q (w 0x24ae192837c8e43 0x143e34f82cb0a1d 0x206a4a7c33d1189 0x17524b2c82b001e) (w 0x3ada4c8c25304ae 0x13bc1ad49998a2a 0x2c3c1ff49a589e2 0x26940758cfe935f)) (q (w 0x3ac06d877e934b 0x2c2c3508a709373 0x1e4039877e939b 0x41c081877e93ab) (w 0x3bc4088b1a93bb 0x1ee24fac8a509e2 0x192c6af49ff82ce 0x192e4fa8859058a))) (q (q (w 0xf542aa8c8d1855 0xb1446a864a93eb 0x3ac06d8e488c97 0x59c0a44a1f858a) (w 0x15ec28a8d9b01ce 0x89c188830b0af2 0x1aa417b8add148e 0x22644088109058a)) (q (w 0x58c325888b0006 0x1c42510c55d10b2 0xbb40918d87026a 0xd0451041359ae2) (w 0x44c4d288a5145b 0xc44c813513ba 0x4d6176864b1116 0x4d40938b7d1b0d))))) (q (q (q (q (w 0x192c44580031132 0x366c3b689ae826b 0x222c034807f1b0e 0x28b417649a58c96) (w 0x226409a84ef114a 0x4d6325888b0006 0x4724d7c1691441 0x22644ee89af134a)) (q (w 0x6a4325888b0006 0x13bc69e49a5826a 0x6a44ee89a5114a 0x222c0018899026a) (w 0x125c0fd41358c96 0x39c09a49a5892a 0x12fc4d284ba826b 0x25661628958934b))) (q (q (w 0x2264083890100b6 0x2406325888b0006 0x26e408486a90505 0x222c00188991202) (w 0xa244ff464b8c96 0x192c415815d12e2 0x192c0b4813510b2 0x26142148976826b)) (q (w 0x2e92325c3b1097e 0x333a480c51b0a46 0x248c41949af8512 0x27fe07481269373) (w 0x288630c8dcd12bd 0x28b62aa85190925 0x210252dc5550b09 0x298e420866908e6)))) (q (q (q (w 0x132c4d98b931085 0x1ab433e4a6b81f6 0x192c3418a5e94e3 0x4740678593130a) (w 0x1a4035810902e6 0xec41968abd0f82 0xec41b89231066 0x210c4d985a9107a)) (q (w 0x1a341808306954b 0x2fac2d0864103ea 0x25dc3878759016e 0x111c32584070ec2) (w 0x20cc1d889e916be 0x183430787c10306 0xcb472d8d2100d6 0x20bc41e8473056e))) (q (q (w 0xa2c42189b30996 0x47c067864a83eb 0xade034806d00d6 0x210c4d9834d1a91) (w 0x47c06785928603 0x26ec2338069056e 0x5d418083cd07f2 0x1f041d88a750212)) (q (w 0x210c4d985a9107a 0x2a9441681f5106e 0x7d642189b31372 0xade42189231365) (w 0xadc41983b11d85 0x25f20fac1f50f42 0x2ba43dd890d1c6e 0x29c40d08dbd1cb6)))))) (q (q (q (q (q (w 0x182c417883d0d5a 0xcaa15bc28b03ea 0xffa180cb87082a 0x2ef43dd843b03ca) (w 0x1ab44d185631b76 0x182c71b882f107a 0x14544d1430783ea 0x20dc49d84f10b2a)) (q (w 0x1f04305854d08e6 0xcb60fa82b708c6 0x2a440c883ab151d 0x2e1c57484150656) (w 0x19a41968a63106e 0x196c41e84cb0ece 0x1f040fa82b70c16 0x101c3a881ec865b))) (q (q (w 0xbfc1958dbd0322 0x1ab45c388c71456 0x3824417883d0a46 0x60c41982b70c16) (w 0x7d43e0832d106a 0x20ca1a6c1f51722 0x2e4221dc1831702 0x24ec53a85950a2a)) (q (w 0xd342a6843b106e 0xcb441a866908c6 0x1f040fa82b70c16 0x10545e588ee865b) (w 0x1454737831b0bae 0x1ab46de8b89170e 0x20bc41e87e114ea 0x9d40fa883b0c16)))) (q (q (q (w 0xcb414687a10502 0xadc25787670f82 0x20dc28f87a4869b 0xadc305883d069a) (w 0xcb4140827503ea 0x10ee5c881f4869b 0x24340f288bb13a1 0x20f434086b10b62)) (q (w 0xcb41408275105e 0x10ec290860b14d2 0x155420a443b83ea 0x20f421d8a870656) (w 0x20d4196828104ea 0x1f041a688330306 0xc0221dc1f5056e 0x60c41a843b060e))) (q (q (w 0x9d4140834d1066 0x20f415b87c1065a 0x31240fa42b783ea 0xf3c5ec41f5856e) (w 0xc061df84c8856f 0x1b12155c2ab17f1 0x1ab465b43079cde 0xd360b189bc865b)) (q (w 0xd321dfc1f51081 0x1874704434d8a3e 0x1b2221dc787080e 0xbae35689a305d6) (w 0x24322c9c087141d 0x15ac6a446419c0a 0xefa3d2c3e30ea3 0xd2a3ddc8390b1e))))) (q (q (q (q (w 0x210441387a102ea 0x38cc3dd8f011366 0xec084882d0f4a 0x7743e086a71366) (w 0x4241e087c48697 0x1be446e43c18c4a 0x268447a882d0c76 0x1f842f483c10a9a)) (q (w 0x13bc5b587a51cea 0xf0635387c10212 0xb342a68a8d05ed 0x1b5c54b87c70f8a) (w 0x42435387e11276 0x1eee41b87c109de 0x1bf413dc16b04f5 0xf043dd836b1342))) (q (q (w 0xd2c42187c109de 0x2be442143c1906e 0x7645c948bb8696 0x2c8409080dd0f8e) (w 0x325a46ec7c109e2 0xf0c54b84c501f6 0x24ec2b288dd01da 0xc41984f11176)) (q (w 0x210c3e083c1106a 0x24521e0c8370696 0x3b2428a8b2109ba 0xe5418d82a90d92) (w 0x24ec1aa86f9153a 0x1f8457c8ab7105a 0x60c41a86ad106e 0x21043e08a750f82)))) (q (q (q (w 0x210c1e0883903ea 0x2e92262c8370696 0xfe46e7806f0886 0xf3420e89bf1376) (w 0x26845b584e11cea 0x1d9c08487a50f76 0x7d453a84c51066 0xd2c42183c11072)) (q (w 0x1a9c417883d106e 0xd34419434b8f82 0x20fc1df434d8696 0x1ba41bd43bf9072) (w 0xa2c2398d2118ea 0x8a44b686408783 0x27041d58b99187e 0x2d341e0884109ce))) (q (q (w 0x20bc41e8a5d0ede 0x16a441981dd0b96 0xd2c41983bf02c6 0xf041a688428783) (w 0x147c2ae8492869b 0xd2c41e83bf1086 0x321a1dfc34d1066 0x145428f8843099e)) (q (w 0x210a1e0cc9f0aee 0xaa4601867918ae 0x21043d085e90c4e 0xf04231847308ea) (w 0x1d9c0848ec90aba 0x20cc1a6882d077e 0xd361a587c10fc2 0x171c28a86270385))))))))) (q (q (q (q (q (q (q (q (w 0x3b41e181b3098e 0xbcc35081d90f8e 0x327c1aa8a1905ee 0x20d42aa86a7118e) (w 0x60c4d988430696 0x70e1a685a50f82 0x296447284150f19 0x25b41d58a5e877f)) (q (w 0xefc28a8521098e 0xb340ec87c701da 0xbcc6ca8a5b0d42 0x28b4463835505ee) (w 0x8a40e1883903ea 0x20bc41e87e11d92 0x20d42aa86a70b96 0x26cc42186ad0696))) (q (q (w 0x1f041b5834d0306 0x36541ee878c8387 0x126c39c870909ae 0x231c269836106c6) (w 0x20bc41e883903ea 0x145424941f58aaa 0x20f42698491098e 0x210c41a83c30aaa)) (q (w 0xefe07681831366 0x6441e0c6870b61 0x20e40fa84d30c32 0x3ec5908025077e) (w 0x15542e5836b0386 0x26cc421834b106a 0x6463e0834d0306 0x1ab40c88a371059)))) (q (q (q (w 0x60c41a89b31086 0x84a0c8c7c1069a 0x3c920e1c555151a 0x18ec5f18d85065a) (w 0xbcc28f83550dda 0x20d40c181091066 0x7443e086ad0386 0x143a0e1c1911026)) (q (w 0x1f842f6883f11ae 0x42469981831066 0x64440987c11366 0x1dd425384e883eb) (w 0x11cc41c89e9079a 0x1a7c0fa88410e16 0x20cc69982f31296 0x210c4d981830212))) (q (q (w 0x7443e086a70386 0x48a0c1c1911026 0xfa43e3807d006a 0x1a9c084871b052e) (w 0x64440981d10eee 0x1f040c1883714ea 0x7d656882f28387 0x20d40c8881303a2)) (q (w 0xa5e0e189b31086 0x2c8403e80ed19fd 0x29d40e18767052e 0x6444098183106e) (w 0x2d5c53341838f82 0x5d42ca8515175e 0x158427b8b8f0f42 0x20bc40988fb118e))))) (q (q (q (q (w 0x64635684ef06be 0x1f840c88bbf162d 0x30b46d881831076 0x13bc271849116d6) (w 0x9ea0c8c6a90212 0x13bc0c888431b82 0x6463e085710cb6 0x268442185890b1d)) (q (w 0x6443e0856b0a9a 0x35fc1168a568323 0x2d34417835f12e6 0x60c41d81630ede) (w 0x20dc2ae8191106e 0x64625787670322 0xf342a68d49106d 0x20ec26f892518fe))) (q (q (w 0x1d9c3e0835f0306 0x64625781911082 0x210a0e1c0e51de5 0x20cc49189b31772) (w 0x9442ea41918322 0x9ee4c8837b049a 0x14842bb84230d89 0x60c647883a852f)) (q (w 0xcb626589b31086 0x124a1a5c55d1a7d 0x248c419851f107a 0x15740c8832d106a) (w 0x4245b98840869b 0x20b441d87e11806 0x15743e081830322 0xd2c3d0834d1086)))) (q (q (q (w 0x29aa196c32d106a 0x230c55086871a9a 0x60c41d8a390aca 0xefe3548835069b) (w 0x2a5c3e380c518cd 0x24ec36b8121024a 0x6440c184ef0212 0xd3441a87c1106e)) (q (w 0x317a062c32d077e 0x184c65441838ace 0xcb636d890a8323 0x7821a6c53b198d) (w 0x7863318667045e 0x32e21dfc6f31291 0x2ddc6b2857b045a 0x284c1bc8b9b168a))) (q (q (w 0xde61af816306f6 0x270a1eecd831559 0x13ac5494493884a 0x129e00188808937) (w 0x1bcc4a844c5801e 0x134e3498ad6899f 0x112c48688ff17f9 0x345a270c8c70dda)) (q (w 0x25a452244e39746 0xc0629b830089cf 0x44e08a81131399 0x312287c2c51aad) (w 0x38468b43418682 0xc845ca458981e6 0x1a4e0b88dd68b1f 0x14543618c110991)))))) (q (q (q (q (q (w 0xe4657783908e17 0x345a3b3c2c11c29 0x16723d0c10d0216 0xbca282c59b0a0a) (w 0x106a02cc05b00b2 0xc441441b8a0a 0x5c463b459b9122 0x124c24a8bfc8f77)) (q (w 0x8d40ca84bb097e 0x1ab44ec86c9136a 0x1f1e2f688ce8f83 0xa5c42a814f021d) (w 0x157446384150af2 0x147c4d182350d5a 0x514284814c8fc3 0x30240624509868a))) (q (q (w 0x20b64bd80c49027 0xca44af823305c5 0xd841b1890c905f 0x20d6604835a9067) (w 0x239241bc1350fb1 0x223241cc8c71cfa 0x1d34197483b9282 0x1316262888e8e9b)) (q (w 0x282204dc5210135 0x85c61e865708c2 0x297473f8f3488c3 0x18de31b8e0e907b) (w 0x1c2a41fc6851899 0x65452a8831019e 0x20c6515890c8e17 0x1cf2420c4850b39)))) (q (q (q (w 0x33c4f04843864e 0x21561d8898d151e 0x165245dc83f05b9 0x65451744218842) (w 0x233e29d8b749187 0x237646185151415 0x138a477c367153d 0x3bf406244e38f42)) (q (w 0x40403c88669247 0x24ee09081271902 0x2fea4a0c39d0e71 0x14bc00b49498c16) (w 0x3a542ce49518a7e 0xf8c49645058a0a 0x3c45a3459d8c9e 0x24b63ed890c8c9f))) (q (q (w 0xe9a4b4c541186d 0x25ce08f81c300e6 0x38ea4bdc60b1585 0x12cc53249a1862e) (w 0x25ee305897b131a 0x35aa4c6c1071a2d 0x26343e249b39b9a 0x263408187c4931b)) (q (w 0x26362518b6c8f8b 0x182c5eb874b1291 0x39e07380c48e97 0x206a4a4c9811899) (w 0x5c69449818762 0x8400e81309373 0x21060b788408263 0x26e24dec9e30189))))) (q (q (q (q (w 0x152409849b9803a 0x153434949bf8a6a 0xca448486c69387 0x244629d89109213) (w 0x2e424e6c4951219 0x14fc42049d19cde 0x27862b48e7a93b3 0x39ea4f1c7dd1529)) (q (w 0x378c26049e99506 0x283e01d882a9417 0x31250ccabf0189 0x1f8447249f193e2) (w 0x43c48647e18a3e 0x8d41b1814f0886 0x1b242bc8577052e 0x147c35689a3118e))) (q (q (w 0x39ea087c55d16ee 0x8942634a2b8476 0x12441d584b51036 0x13f45b24225819e) (w 0x12d641288170aee 0x197425a84b30aed 0xb7411285af0c1a 0xec5dd881f018a)) (q (w 0x2e1c181882b0d1a 0x190c35a84150dde 0x105415f82db031a 0x19742bb85170ce6) (w 0x205c37586450c86 0x1acc373854a844b 0x9bc1c643038d6a 0xc0c378866706aa)))) (q (q (q (w 0x209440b82db0b5a 0x8941a486850c1a 0xc0e2bd815d1056 0x12d63228b9b0ccd) (w 0xdac412830319f6 0xc0e11286b50c1e 0x11a432e838b0ce5 0x89435986b50606)) (q (w 0x27ac40f4225902e 0x896304882b044a 0x2074181cd030f7d 0x20ac112881b12ca) (w 0x2ffc4d142258c16 0x1ab428f850b0d76 0x201227ec5590aa2 0x11942b987370f12))) (q (q (w 0xde62ae83788a97 0x25922d6c825102e 0x153449246e78006 0x3d607a80c48f13) (w 0x3124b2c0e90f7d 0x14f474946dd8dba 0x133a516ca811cf6 0xb2406244cf8906)) (q (w 0x28be28c85788593 0xc0251cc68b1211 0x199a52bc4f101da 0xdea531c645172e) (w 0x3c4424a659d36 0x1bd43154a6b917a 0x29c61198a788c57 0xdf4626822b1651))))))) (q (q (q (q (q (q (w 0x64253ac32316c6 0x2a0e486852508e6 0x310c1f980bd09a9 0xfd41fb87091322) (w 0x298c30a8e5f18ba 0x8443228b9711fe 0x1b4035844f0d5a 0x22cc44f40bd800e)) (q (w 0x107c0b984630a9a 0x214c5bd87b3178a 0x196c3e989a7110a 0x5f43b3421180de) (w 0x396c195873d1352 0x397c237863d1952 0x185454187090926 0x257c4d185150422))) (q (q (w 0x113c35680bd1b86 0x2f6003806d00d6 0x16141fa81911281 0x101424c855f09a2) (w 0x2a4205ec06d017a 0x1b2418d853b0cea 0x68c062417d81da 0x84617480c48347)) (q (w 0x3120d7c1af0189 0xb9c06242e985f6 0x3be07780c485cf 0x312176c2ed0189) (w 0x37c06240f181e2 0x36e06d80c481bf 0x312071c0e30189 0x3dc06240eb81d6)))) (q (q (q (w 0x6a60d480c481ef 0x312162c2c50189 0xcec06242c7858e 0x6ae0d580c485f7) (w 0x6da0dac1b50189 0xb440dd41b785a2 0xcae16883528377 0x31219dc34f0189)) (q (w 0x271c062434f925e 0xfd64cf80c486a7 0x312202c9830189 0x27cc0624499955e) (w 0x135656b80c489a3 0x3122afcadd0189 0x21b4062467595b2 0x1ece5f380c48ecf))) (q (q (w 0x312436cbbb0189 0x30ec06248b39252 0x24be59e80c49253 0x312476c8ed0189) (w 0x32ec06249419a22 0x26466b780c49307 0x3124cfc2d11ab9 0x1db406247118e22)) (q (w 0x1fbe3f780c48edb 0x3124d3c9df0189 0x2c5406249c7984e 0x27ce6b680c493bf) (w 0x312541cadf0189 0x10640624a879566 0x17de2fb80c48833 0x3124aac9550189))))) (q (q (q (q (w 0xa0c0624a8f9792 0x235646a80c48507 0x312549ce9f0189 0x382c0624a9d9d5e) (w 0x2a9e74880c4954b 0x31248ec91d0189 0xb447074a999532 0x26564ca80c4955b)) (q (w 0x66a36dc2d10db5 0xb44294419b85a2 0x2a8e55180c48a53 0x21d245fc8bf0189) (w 0xb44482487585a2 0x283650680c4920b 0x51a3f5c7eb0189 0x1ff4062414785a2))) (q (q (w 0x141e28380c48ffb 0x31204ec09d0189 0x150c06243398672 0x10e02180c48a87) (w 0x312196c2d10659 0x4d4062495992b2 0x287e50f80c4826b 0x312287c50f0189)) (q (w 0x2c440624837906e 0x20d641a80c4955f 0x312269c4d30189 0x193c06241138226) (w 0xb4616886368c9f 0x203a062c8550189 0x4721dcc3b912a6 0x1fc4e946378b76)))) (q (q (q (w 0x215614681ec901f 0x233418c84791d39 0x191432186ef0d02 0x28044d044798de2) (w 0x1ab43058dbd1c12 0x274e54a889692a7 0x1fd444985a312a6 0xec1ad887d10be)) (q (w 0x159c2b088329403 0x110c30083fc9067 0x34c01882e29567 0x54e0a981548063) (w 0x3a9465e80630e85 0x209a0aac5eb0b4a 0x37241fe47438cb6 0x16942e3482783d6))) (q (q (w 0x2afc1d58aec957f 0x1694413806b12ee 0x18ec31e865d1122 0x634304885f1126) (w 0x25dc57648278326 0x2dba55fc06b07ee 0xb2c2dd8b2f167e 0x6f417a82f3059a)) (q (w 0xd542318abf03d6 0x64c41388fb0cce 0xa4442f87f51126 0x18f438a4827960e) (w 0x1b455f8a630cce 0x21bc0f381ed009a 0x2ba44d04abf8d5a 0x2c1c55f88271c12)))))) (q (q (q (q (q (w 0x1d0c3d586ad062e 0x217c1488953111e 0x36f44d048279126 0x2fb2561c6ad1c12) (w 0x23ec1aa838d0306 0x2e5c561865f11ea 0x60e42f889304de 0x197e35683170522)) (q (w 0x22442f98a3314f1 0x2afc34886a7031a 0x223c32f8b07104e 0x224c4a983170f96) (w 0xa4432d817110be 0xd6c0ee86ad10fa 0x23543e5465f8076 0x2a9a32fc65f058a))) (q (q (w 0x21f4062888f0682 0x197c40e803b06b6 0x1ab418b8182818b 0xe340a086368307) (w 0x203c156807f14da 0xd5423184770f56 0x60c31e8c310cce 0x280444781551122)) (q (w 0x197c40e80c50f96 0xec1ad887d0522 0xb8a062c65b02e2 0x3144e94183831e) (w 0x1fd454a40c58fea 0x28f40c5465f912e 0x5f20c5c12105e6 0x3b45d684dd0a2a)))) (q (q (q (w 0x1fd4062818b0b76 0x5f601d88990d5a 0x13761b5893d111a 0x1a4606284f10d25) (w 0x364c0de85a51515 0x1bc146885503d6 0x14ec2ca847f0f56 0x1a9c34883831432)) (q (w 0x231c31e854d1122 0x314278881d11f6 0xd9c1aa865f0cb6 0x26ca348c03b1132) (w 0x182c5c3859f1c72 0x55444787750ac2 0x224c26e84510d22 0x22641b5893d10be))) (q (q (w 0x196c06284f10076 0x224432286430c76 0x556446865f0c7a 0x1ddc59980e91759) (w 0x197c31e8891018a 0x1376074898c88a3 0x224c292841d180e 0x223427884af10be)) (q (w 0x1b22292c6450c86 0x14941908e391cba 0x224c2a6859502aa 0x12bc1b5893d10be) (w 0x10c29d864309e2 0x197c356863d1122 0x223401d8899018a 0x5f41b0852482ab))))) (q (q (q (q (w 0x24f40aa88c706aa 0xec44c84f106d6 0x556446865f018a 0x295c26085bb1a81) (w 0xd540be81311bc6 0x55427c8561118e 0x13c41b5893d0a76 0xec44c865b018a)) (q (w 0x197c31e88910d4e 0x1c2c4094155911a 0x554447860b170e 0x13c432f8451103a) (w 0x223401d8899018a 0xbfc5cb8e4282ab 0x257c6de86651c6e 0x1ab472f88f511f6))) (q (q (w 0x23d472f874682fb 0x224c356815511f6 0xec44c865f10be 0x55644680c5095e) (w 0x5bc12c8263015d 0x1284505416f937a 0x13c458d425989d6 0xb2c6c0894e88a3)) (q (w 0xc7c42144c18d36 0x18f4305817c8a4b 0x1a4637087968cbf 0x1ab46f94693843a) (w 0x79c117895e8e8f 0x328a3bbc18f0652 0x203e4878d1b19fa 0x328c6758b6b1bc5)))) (q (q (q (w 0x134a413c4a109d6 0x842421cc710212 0xb1440346958d2a 0x49406c8b2e900f) (w 0x6540f948558242 0x142610c8508921f 0x7ca49ec18f1c3d 0x102a4e9c3b117ba)) (q (w 0x1e32500c0e501b2 0x10a430e4a0b8ace 0x28ce1458de89433 0x212a52bc0ef1165) (w 0x372c44c49a7934e 0x2a2545c31b064a 0x237c209840d0916 0x4c00880e5010a))) (q (q (w 0x3942dd440d82ce 0x2b1e4f985ba957f 0xb9a566c18d0421 0x223256bc33b01ce) (w 0x224c2288ad986f2 0x269c077885f0fea 0xc6c07388b2934f 0x574073811c9167)) (q (w 0x1db459988b31426 0x41455784048edb 0x2b323b6c1ab0eda 0x1a459781e90592) (w 0x1a40f54aaf823a 0xd5417981bd0fd6 0xa240b28375111a 0x99c48b889682cb)))))))) (q (q (q (q (q (q (q (w 0x6f40f682f30516 0x2cbc38889bd0272 0xb9c557818d00d2 0x101408e8d4509a6) (w 0xdac3fa80e702ce 0x2b1c0b287ab058a 0x269c459876d103a 0x1c4616288d482cb)) (q (w 0x5960b2876d9096 0x21bc71c81951431 0x9d475647eb841a 0x23560b087989167) (w 0x269e25284a31371 0x233a3d9c7a10f65 0x311a467c4eb0942 0x128424f49b982e2))) (q (q (w 0x233e46787be893f 0x2adc1aa8b1f0315 0x5d41a6845f143a 0x233c40e86e70fba) (w 0x2eb20c5c7bf08fe 0x2a441d58ac500d2 0x1be441487bf01d2 0x62c3cf81710b6a)) (q (w 0x2be440a418b8a76 0x233c40e86e70316 0x278c51b88148317 0x233c40e86e70d5a) (w 0x10ac4d384c293c7 0x1efc0d880e90992 0xc6c529442b8316 0x378c21a88210e96)))) (q (q (q (w 0x132426184a3134e 0x278c414818b0362 0x2594467881d0dce 0x1efc0b5825c886b) (w 0x278c0c581b1001e 0x10d421588cf103a 0x62c27887be8317 0x6c6027870e8317)) (q (w 0x9760c585ad103d 0x10ae12e88131029 0x243423584690525 0x2f4c1ab824f0e7e) (w 0x24ac1bb8d65145e 0xc940b1892114ea 0x75473643578aae 0x208c37d82130566))) (q (q (w 0xd543cf8c8f0536 0x20540b48ab71a7e 0x1f74412855706ae 0x207c00786e7102e) (w 0x62e21587bf0316 0x2d121abc551145d 0x2ff43838c1b0a22 0x187452c87810f0a)) (q (w 0x12844fe442b8d86 0x20743df84ed01d2 0x5a463244358316 0x10d43648325102a) (w 0x20743df84ed01d2 0x30e221ac6ad0316 0x10d440944698a8a 0x10d412e8814886b))))) (q (q (q (q (w 0xd240b68f0884bb 0xc0c41544358a8e 0x62e0c5881d04ba 0x38c212ec63d1949) (w 0xec40f825d0c12 0x368a12eca450d56 0xc7478f430380aa 0x97475a881488d7)) (q (w 0x284a12ece4b1056 0xc6c51684a382ba 0x1bcc6a384ef0476 0x20ac40e85ad103e) (w 0x206c3df897d0006 0x144612e88290316 0x165c540848313c1 0x1be40bb84ef1b66))) (q (q (w 0x20a422d87bf0b5b 0x144440a818b04ba 0x1cfe5e1882a8dcf 0x1d2e40a8bc31051) (w 0xa5c17f82350855 0x231c35d851f1346 0x207c39f842b8d5a 0x20a428888150dce)) (q (w 0x206c40b882504ba 0x39c212ec5a90316 0x1ab4507451186ba 0x214078814c8dcf) (w 0x233e37985988e7f 0xefc196825f1545 0x17a42bf86f309b2 0x25f440a425f8b4a)))) (q (q (q (w 0x206c001881d0b5a 0x28aa196c7bf0316 0xcb441586f304be 0xc40e82cf09de) (w 0x208c0c5881b0fba 0x1d2a12fc7bf04ba 0x207c215882b06f2 0x16a440b882504be)) (q (w 0x97e32d818b1036 0x2102196c4731575 0x4245b58e7b0dfa 0x13bc43586bf0d4a) (w 0x20a4196881f02ea 0x97c22d87bf1036 0xdac0c5825d1046 0x10c19282ba877f))) (q (q (w 0x20a41df879f016a 0xaee12e882304be 0xbdc54b80c309c5 0x1a946dc81090242) (w 0x20540bb88c706aa 0xcb440f84ef0576 0x97c414845b0f7e 0x974411818b1036)) (q (w 0x1aac32183f28187 0x31d215dc6e31006 0xc6c726432d82c6 0x233432182bb121a) (w 0x1acc28886f1129a 0x1074316835f0dde 0x1e945b58e7b178e 0x16a440b882509de)))))) (q (q (q (q (q (w 0x30c41588290d4a 0x97c22d87bf0212 0x20540c5825d1046 0xaec196881e8577) (w 0x97e12f8829102a 0x3b2464f8347190d 0x30c415810904be 0x62c3ee87bf08b6)) (q (w 0x207a061c25d1046 0x1574061425d8aba 0x5f43228ac284bf 0x264c73d42bb8a16) (w 0x1f74317862d044e 0x20aa196c6a50b4a 0x10c105832d0576 0x206c40b88251052))) (q (q (w 0x17741f183cd0316 0xaee30486a50b4a 0x16941058993044d 0x189c3128e7b0d4a) (w 0x17741f187dd0576 0x1efa105c6a50b4a 0x2f6c6d882bb89de 0x153410585c10b86)) (q (w 0x2dc412f881f0186 0xb42105c6a50b4a 0x15fc3368657042e 0x5ac2ca859708aa) (w 0x153435f87bf09de 0x97c40f85a50186 0x1b6c6a342d18416 0x198c3048aac865b)))) (q (q (q (w 0x165432b8463042e 0x34743cf817510d6 0x1efc277803b102a 0xb44415832d1052) (w 0x207c2d280c30a9a 0x10c105863b04be 0x1cc083811c8417 0x123c6a1882a85a3)) (q (w 0x424277815706ea 0x347453287bf0dd2 0x205c3cf80b508ee 0x5d421087c4816b) (w 0x1efc352810909de 0x30c2a687dd016a 0x82c2f488290b96 0x30c12e88150086))) (q (q (w 0x21bc018819e816b 0x1d746e187290642 0x15842b3838f1342 0x20ac14886ad062e) (w 0x205c412825d0076 0x206c2f488290b52 0x30c05a80430316 0x1d5c4fc40b58416)) (q (w 0x82e277891e833f 0x97640a86f714f5 0x11dc3cf820b0f7d 0x18f4117866708c6) (w 0x9c24b89ce845f 0x12fc25c83ff07f2 0x18841d083ad08de 0x370c11787390e7a))))) (q (q (q (q (w 0x206c2a68817104a 0x60412e422f8316 0x11bc23b890d0f3e 0x5f4331882b08c6) (w 0x153440b8825045e 0x15742b0881f0c7a 0x2d441185a90186 0x2fda0c0c0c30ace)) (q (w 0x8be1b088230c7a 0x18f45318c8315a5 0x1bb4373881484bb 0x11bc47d87631ae6) (w 0x824411863d102e 0x159c2b0855d103e 0x2d4117818106c6 0x60412e85a90186))) (q (q (w 0x60605a8823045e 0x1bb441586ab1191 0x604414836311f6 0x8be05a88230c92) (w 0x8be117825f103d 0xcb61d6846d07f1 0x1efc277816b1459 0x207c46486b70de6)) (q (w 0x97e0c0882904be 0x15343df84ef197d 0x380c5ac43a18186 0xffc24b80270e1a) (w 0x2ff41d6846d16ae 0x268c1ec8235134a 0x156428f86bb09fa 0x39121dfc6ad0aa2)))) (q (q (q (w 0x142c24b83ff07b2 0x187425f84b90fb6 0xff2210c9a3084e 0x111422085d51572) (w 0x148c27d8e6f14ce 0x1ce43c3872d0842 0xc7c1938525042a 0x3a1c2258e04884f)) (q (w 0xd7c27b444197fa 0x23942918441088b 0x2054213895f0d5e 0xefc40f83a10df2) (w 0x8bc12f882b0d5a 0x205c41281811052 0x30c2d4818b1036 0x101a05ac0b51046))) (q (q (w 0x2b4a0c0c5610ace 0x2072117cb97049a 0x2d606180b50aca 0x145447283251085) (w 0x13bc2b5836b016a 0x15ac27783e51926 0x14bc73d85411056 0x206a061c0b50a7e)) (q (w 0x207212fc18b0006 0x23ea061c25f0186 0x42c27443a18c92 0x1efa1dfc6a90952) (w 0x324c63240c38186 0x15ac3df84ef07ca 0x20540b88003103a 0x14fc2978e7b0186))))))) (q (q (q (q (w 0x30e05a818b1036 0x206c40b8825021d 0xf96061881f0316 0x37e2213c6850d99) (w 0x30c40f851508e6 0xe044d24455816a 0x13f628a8df888b7 0x14be05a80c3103e)) (q (w 0x205414f829d0cf5 0x18ec297846306f2 0x188c40b87dd104a 0xf9441584551052) (w 0x173a14fc0c3103e 0x1bac340868314fe 0x13f40c5881b0aba 0x30c40f8515053e))) (q (q (w 0x115441482cf1046 0x2d429a85491cf6 0xf94001881d1056 0x20aa05ac18b1036) (w 0x208428a85411722 0x36f44e840c3816a 0x1ab433e81a11ae6 0x1cdc0cf429f8c16)) (q (w 0xf962398b68833f 0x1ce44c28381150d 0xfe42888c9b009e 0x119c7308e0507fe) (w 0xa7c41589810c86 0x62c40d80b51042 0x1baa22ac825102e 0x19cc3598c0d09f6)))) (q (q (w 0x3814331866704f2 0x312c068870e89fb 0x35f42d780290c96 0x1d6c2ee87270b3e) (w 0x208c4fc86a50eae 0xf3427e863b0c7a 0x20941ff83f9009e 0x132c0c5881b102e)) (w 0x27ec0b51042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,15089819494550180372486),(3,67),(5,990911778010693765),(6,222108194734179),(7,16980287575),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(21,11953940565911384195142),(24,46733271146501),(26,792726454291046533),(29,16980385985),(31,14228693133),(32,896314743211597958),(33,15504023604),(35,7231862348606625349765),(37,1153060607123529837),(40,1324114921604702248),(41,62129319977047),(44,12751806599),(47,1126026915603955890),(48,68725986828341),(50,30830043577577798159613956),(51,71335183677961896652873934),(56,6241755206),(64,986394433817002146),(71,123708816695429),(77,309518561313305554164122075180),(78,117107988676660),(82,62128917299292),(84,62871743399174749788635270),(85,7674638250120938897544),(90,15369306152),(94,37783101218977171030482953),(97,1013431423468445736),(98,1013427578131193942),(99,119859250946199),(100,1966243),(101,117661972979867),(102,7748474768760792842387),(109,84122639949876),(111,10000425012),(113,117107988783156),(115,10268876852),(117,84122639835188),(119,117108257234996),(120,10000310324),(122,14295408692),(123,117107988668468),(124,59380406648917),(135,563008234047840322),(137,7859002109165579575348),(151,120406590783635),(152,131956026753228),(154,138548733771828),(158,53332488675408),(163,623988277804234894565006475317),(169,8388878359),(170,963876433397809238),(171,4612145421877625995317),(178,1031441972680376372),(183,557135888794662534491845754932),(189,218259904036963),(190,4612194985665668923458),(191,74357793388417197140197542),(192,1837526928459399234),(193,270245117720600596),(197,14295564328),(200,563012081197359145),(203,55531914207237),(205,1139537705760907317),(206,10773132750418941878276),(207,2150187984959095424155178775380034),(208,68726725025851),(209,95119098552372),(212,92919806599220),(213,125905424130100),(215,11610923060),(216,15089756444153048276996),(218,125905155432500),(219,774711505958502453),(220,1026915284316102788),(221,1026915284114505781),(225,7969714099905612619909),(226,1324083581899038726),(227,1324114368627269638),(235,626470203840285503489622409364),(237,1035923583082487942),(240,2292184664060767528668248936874000),(249,55531511914532),(250,91269532459095),(252,62128917241921),(253,32039855016569794759639046),(261,68010268698601747599532177),(263,37480869804611960046108720),(264,97867541938228),(265,1040435978668089431),(266,1769972931565568044),(269,508950742452011053),(270,1573027),(272,50583239294981),(274,3914921035514148528832973214490664),(275,102266259734690),(279,60480052142127),(280,486444289657118765),(285,9445872500154771898583),(286,69219342092158518741434516),(300,69219305198682468769243342),(302,62129319837743),(303,11275001896),(306,9445818463007429484711),(308,105015374389413),(309,16040190086),(310,35738154827823),(315,4362461201),(317,463909248888594464),(321,135249997758516),(323,50583239761940),(327,139103657795686),(328,68727060734029),(331,563017030140936269),(333,1153027618351874193),(334,9335137994714264248482),(335,37783101304554911611502657),(341,1085469776657268881),(346,972894630453649558),(347,53332153065480),(349,1013429227599757352),(353,1787960941393371154),(354,1466420),(355,12550823988),(356,12013690932),(359,1085494519158989007),(360,7932820611758059298951),(368,563003285440045109),(370,675600424157888575),(371,103366039601204),(372,135252682129460),(373,4612100384781706362926),(374,103365100077108),(376,118209446748295),(377,12752044182),(381,139100906020916),(384,8302007727800557142149),(385,32039153918680209994088487),(387,20771662155538044174073443522212905004),(390,3099237663514006986758),(393,9335137995816192155860),(394,9298267022916855414939),(395,563017031214342189),(396,4169419075902199283748),(405,9298023808194401632309),(406,53332018831430),(408,463926291318824992),(409,309518863655463425418335862844),(410,106115557081250),(411,1130522268155822230),(412,131951395651636),(413,16980090932),(414,139100905914530),(415,2535563673064706714421764238442528),(416,12953559092),(417,62128917176382),(421,794641),(422,8302034751048126169233),(423,16979755060),(425,12617809972),(427,68725987041312),(429,138552828133500),(438,105561438289972),(444,58280626372673),(447,609131485068645592466734481503),(448,14647097636781151133702),(453,7382745135),(455,8188207151),(456,9445602264931850518678),(460,80273342496835),(461,139100905816111),(462,218259367059460),(463,62129319927895),(464,68726389456943),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(474,20771398479255693815495819495978942508),(476,454910295165534213),(477,11953940565911115702276),(479,122060220711059),(480,59380406575140),(482,125358554316997),(483,116561924366468),(484,125358017388676),(485,125358554259588),(491,968382232652865668),(494,77380587498746593379098772),(495,130299040931876),(496,12027736550504854511622),(498,37480869849646856606982210),(499,8412201745201760739369),(501,117661570228358),(502,609136020754362200886062203079),(503,562979093835259945),(505,2474706541639984282934696663859250),(506,16979632180),(514,11007066164),(515,15053020595190753755202),(516,127008022872199),(517,923326993851793540),(518,72543814309098812754428037),(519,463926292661289037),(520,932334193106534532),(522,6308732987),(523,986377388634980484),(524,1139548160853286964),(525,633893310161398325467837391008),(527,16107004001),(528,65970322397441042945659710237697392684),(531,563017579560869933),(533,309518863655454435263457697858),(534,14647165200672978731078),(536,20605326084664611336091607932326133808),(537,72846340956972236466946222),(538,1139527816666292357),(539,14363033752),(541,67793163363561775000773786327532978220),(544,152464613262206035820603251584587484479532),(545,8389271631),(546,68727664549933),(548,4058707082415199346758),(550,135251876823103),(551,7584014415),(552,1013427025019609236),(554,50780529636451173425053736),(555,7637744768020833730696),(557,982956431121395484359301439494),(560,8855513612460160712849),(564,7859236316688711581841),(565,35738087759892),(568,123314603042287727034376258),(572,18777495625972224795035747974415597621),(579,8892253978219376681096),(583,1130522268155428926),(585,68727664648261),(588,103363288014900),(589,9445746396066402181280),(591,123709488275604),(593,10805059644),(595,125358553464919),(597,454910295165706260),(598,26391030841351),(602,62128715857967),(608,9335083942721703231650),(610,139103523487844),(614,307042076882487434695424983106),(615,9335137992517187469517),(616,97868145918004),(617,950365084558983220),(618,1107991071516950580),(620,9335137996365679403184),(622,120411020501145),(623,62129319755838),(624,170161456398450072011575910210939197538348),(625,72544072545535535401287812),(627,62129319952454),(635,563017027993190445),(638,4706051393043134000179908325154856),(642,77379554463061319026475160),(643,1031430430359044148),(644,7121222423158285549708),(645,8389238854),(646,122608030015634),(647,117108995465268),(648,62128715735087),(649,1126021967399051411),(658,15089999660526313381934),(659,62129319952471),(660,1139494275454263349),(673,1031441424602669108),(677,20272998828069695564858565632446791746),(681,2150175607069564678944540112306220),(685,6510207008),(687,135251675496500),(695,981902380739707084),(702,68725986926624),(704,9335178524913900683425),(706,8389378095),(707,9335178533710866424028),(708,131955690741894),(709,139103590449315),(710,69822587381744580758257809),(711,68725651234869),(712,127556302217379),(713,8892267487368991350926),(717,126458200227942),(718,8892375605649576943782),(721,68726255427661),(723,9224480048822248685746),(730,9445746396616225054880),(732,7584145495),(733,84122774044758),(734,127005539639431),(735,9076811516241478590662),(747,990895282383364229),(748,2535578531065556493629093774336044),(749,138548666359873),(752,71939646596776409689276550),(754,876630),(763,9335137992513294598196),(767,59380540940373),(768,8389255239),(769,63475689939775532546818195),(770,68725584339004),(771,1824030971037630470),(778,980482667179540401472563265577),(782,13429734148748914294828),(783,13429788193594314162220),(784,37480722248663321169739820),(789,1139543211641413805),(792,1139543211977195665),(793,1135039063399366860),(794,1080994217999302828),(795,5903647235703032545366),(796,633901471333153050184327495884),(799,508963389520404559),(800,2231327526893721222966991303065644),(805,269902968825057839341090422788),(806,13503521126143398363182),(807,954845043612090420),(809,7584096288),(812,131407076245678),(815,4612194983466310082626),(824,563017030409134125),(825,279807395833728110513388732462),(826,1031422181135917108),(830,563017031214440493),(831,309517049787010546424902369284),(839,1010196854899879905402200621122),(840,7969961802832651796612),(841,7969961819325326213252),(842,135800693096500),(855,68725852823612),(862,9335137989766461898914),(869,68726725247036),(874,72543445139993318931087368),(875,972895727750684807),(878,123709488275508),(880,65289927088808932613865604),(897,1751936540138848260),(898,1044962118283829335),(899,1751958533056086060),(900,1787965337157812228),(901,534854476883351220476549963817),(902,1823994134176776196),(903,1842008532686258180),(904,12953264180),(905,74357830281905344559308966),(906,32040297616812779986280454),(908,3252501),(909,972895730300928153),(910,3318037),(911,1062977070777532515),(912,968378385436033159),(913,3350811),(917,3350821),(919,3252519),(921,3350823),(922,14352044320389790793794),(923,14499618272979467206722),(924,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(927,8117414157132810461236),(929,125901665017873),(930,3350833),(931,37782732234546205602299948),(932,1139543212715319489),(934,14610379787920225026092),(935,3350845),(936,1013428127551504537),(937,454916894853079117),(938,3318085),(940,3252551),(942,14942340130748496445506),(943,118207835963539),(944,14610298737421724516418),(945,307042076661112988414421516332),(946,552186849679823315194916946052),(947,8412517030714137452596),(950,963854438668697652),(951,53332018831392),(952,80273342496875),(953,56629412298759),(954,8855509139100794634438),(955,562979093499682854),(956,1026900988382969956),(957,954843394345042004),(958,864771401797632064),(959,1134987379439861884),(964,122603130642494),(966,33854018585804027250196524),(968,53332153065504),(969,963850593599782998),(970,1035908187637710950),(971,83572682702980),(973,55531042119757),(974,127006345101462),(976,131955824976004),(978,1040455223410811033),(979,1008886589873487968),(985,1080982120820670516),(986,1013431426019229760),(989,9445818456959444689089),(992,20771459326486016259859031747656491028),(994,594281042514392541241344729220),(995,8892371067961666191513),(1002,391858250309730311),(1005,68725181653069),(1007,6912925761),(1008,68725986992194),(1009,117661972824128),(1011,116561924366501),(1012,123314344747336099095494722),(1013,110016861775403971802210345),(1014,463926291520200745),(1015,1139543212245655604),(1017,626470506366910834173971660960),(1019,32039855025575894637199399),(1021,119688268305299409180672066),(1022,8117526774614708133940),(1023,77380586962747861326274601),(1026,13503566162689428013134),(1027,69521204589670399953018932),(1028,76473450434699700238286993),(1029,139102583783488),(1030,4990042280206309504203040901742740),(1031,9335137992516717682876),(1033,14295769140),(1036,544758907138869153593524551812),(1043,76473634920157584555679894),(1046,633901773896662832674883518516),(1047,68723033874452),(1048,20273019110476881106567781597416210476),(1049,3911137627376896696364),(1050,1135024766794563636),(1051,16912449588),(1052,7121235933955623731292),(1053,139103255052384),(1054,14905446628855503986720),(1055,563009331411722291),(1056,9445746396616225038481),(1057,67103352950431244992282676),(1059,864775251229179968),(1066,65289890186313586208546902),(1070,454900949786730532),(1072,454900949786730537),(1074,2150098844208105591415719610859524),(1075,80273342496881),(1076,2150098844208105591415721020260358),(1077,68010194893611054184792209),(1078,139101174267956),(1079,68723436593188),(1080,887298197302730884),(1081,14161526950),(1082,586836777703774454947576315957),(1083,954843394345042007),(1084,68175560081475),(1085,1044962122311327879),(1091,131951596724311),(1098,508966136890007569),(1104,8892402629996791210129),(1108,1139490979067232343),(1109,105561505751093),(1113,508963388110790697),(1117,4612172442925298786324),(1119,801724851949117492),(1121,66498890031566697129222185),(1122,1139548160517644476),(1123,8389378110),(1124,9335178533710396661980),(1125,563009333223923780),(1127,76473450434700800018743456),(1128,62126769537065),(1129,1153060608667254963),(1130,83572548182049),(1131,127558852403350),(1132,1071984270166614182),(1133,67077793439806),(1134,65289853135170858488602665),(1135,8117549265121833009292),(1136,51682885394454),(1137,60480052248614),(1138,8389361724),(1139,8744711522236567945300),(1140,1153060609405583580),(1141,60480052568134),(1142,8302025742199402209332),(1143,127006546477231),(1144,1324114368627269641),(1145,9335137996365948010692),(1146,8389509214),(1147,4612194960923569856553),(1148,486444291402006590),(1149,8389509182),(1150,8412435941729172750400),(1151,67077793103919),(1152,20771459326487225480858085001590751248),(1153,127006345150630),(1154,71335183677961893296840757),(1155,626473224678613065226743316512),(1156,563017027187785773),(1157,9445872508951536042172),(1158,262470492037476332793191841836),(1159,454914145603985449),(1160,123709555384467),(1161,302091223272141173928258707500),(1162,8301994206003068993669),(1163,72846082454832482526281868),(1164,135252682129555),(1165,1008885488952279121),(1166,8117346607537453170740),(1169,139098422558772),(1170,62129319952446),(1171,139103657705574),(1172,959364588843057204),(1173,562985691106377760),(1174,20771337592412197324946041076980236332),(1175,77380587534779238151684148),(1176,869299194305052817),(1177,1080943082923106385),(1178,4362567697),(1179,98409847750676),(1180,1134990675491397717),(1181,7969714099905478402161),(1182,490921499461754888),(1183,88520954478656),(1184,968358592548855860),(1185,1153060607592603709),(1186,127004734316631),(1187,6308978750),(1188,4612172462716843630628),(1189,14161330326),(1190,6308741171),(1191,9335178530960543432866),(1192,123709890871429),(1193,309519165886913835922100863029),(1194,8412706195643724668980),(1195,77379554463061318557016224),(1196,118208641286196),(1197,14429741209),(1198,1153060605781213337),(1199,8389492796),(1200,15905824828),(1201,972865490711019653),(1203,53332153090118),(1204,9445872500154570506385),(1205,72543998542330374631268369),(1206,2271904730338006202848682145497134),(1207,90712930852902),(1208,4362469408),(1209,4381522934052738583677898633396369),(1210,83572547723273),(1211,32039670540121858879045636),(1212,2150190453584585897409895756611588),(1213,4612194980716322783285),(1215,563003286044147789),(1216,954855486757838888),(1217,8117526774614506651700),(1218,55531042127892),(1219,9335097462319832735908),(1220,13825794191),(1221,454917442998018089),(1222,120411020501140),(1223,486444291267928132),(1224,9335065929424986906676),(1226,16979746868),(1227,16845094974),(1228,720657313635737661),(1229,454892702644117542),(1230,1080969476504428688),(1231,1135012671898640437),(1232,170161456479584663999728471862468642512942),(1233,8389492828),(1234,3911124121526621863942),(1236,486444289657053225),(1237,1139534415213011092),(1238,1026926273861558336),(1239,4362412049),(1240,55531511914578),(1241,17946728128607861300258957993456386094),(1242,414377898519330836),(1243,91811972677640),(1244,8892344072205713907905),(1245,55531042029576),(1246,103915527094324),(1247,139104328851662),(1248,1139543212379906212),(1249,9445746394417000357983),(1250,84122639843412),(1251,563005484933226548),(1252,105016045478050),(1253,16040042558),(1254,2150145892881844370974055009206316),(1255,14647178704324095262724),(1256,20771479608898339994623588610886451244),(1257,563005484463267876),(1258,9297848144166682435708),(1259,131957436039345),(1260,1153045214162165905),(1261,9445818439365111021713),(1262,9298127371192272715900),(1263,117109330845748),(1266,68725651431484),(1267,563000536661000252),(1268,5192893613643884288452806634111016),(1269,139104060448961),(1270,269902968640626434002379194434),(1271,382843355278901268),(1272,103366039478324),(1273,125904350126132),(1274,6913007703),(1275,77380587552798587014054061),(1276,12027736550504988786756),(1277,563003285842878496),(1279,972894628239057032),(1280,923326994321678470),(1281,563017031214735452),(1282,454892702174330888),(1283,60480052568151),(1284,7674638263316085088398),(1285,33854018585813373099032620),(1286,117108928356404),(1288,1035946126090641542),(1289,4362567712),(1290,8389402686),(1291,56631426146372),(1293,594278926303732231058777817224),(1295,9076694389661656850484),(1296,68726255534125),(1297,66498779058364432614293574),(1298,122060220833945),(1299,720660063086346249),(1300,35738154770449),(1302,42540427911502140862199011841653604392),(1304,68010194893611054185111712),(1305,508963389251788841),(1306,8188051521),(1307,8187994177),(1308,563017029201076269),(1309,2150170653798176453410861072367660),(1310,972869339471618183),(1311,1335399),(1312,495452589698629654),(1313,50583239565331),(1314,67077793439838),(1315,12886466733),(1316,53331011706888),(1317,8523409190731657134287),(1318,563003286044237904),(1319,118761685827731),(1320,55531041751060),(1322,563009333827960868),(1323,117110606078004),(1324,6510313551),(1325,68725987008559),(1326,35737282355232),(1327,67076719501380),(1328,135253286338695),(1329,67077793251375),(1331,33551491928950896100589612),(1332,68726725288027),(1333,68176902283348),(1334,7674638261117061832837),(1335,4362567728),(1336,508963385963290661),(1337,62129320009798),(1338,562985691106353184),(1339,1153054008711332000),(1340,62129655570480),(1342,67627347927110),(1344,77380144799408473029337248),(1345,9335182999372375965748),(1346,9445746396066469306528),(1347,16979796020),(1348,74357461319966529617059902),(1349,633896635039470614642577350709),(1350,12818817118),(1351,106113879146548),(1352,123709353918617),(1353,83572884029492),(1354,132506252222626),(1355,972865490711134341),(1356,139099228020788),(1357,563012082606972988),(1358,127004935634996),(1359,127006345150639),(1360,56631157776406),(1362,7121226928957875716148),(1363,125906699231284),(1364,9445602263832338890897),(1365,9076811516241478590614),(1368,54432000286740),(1369,8389255176),(1370,1080990368634101844),(1371,8389320766),(1374,62128917086216),(1375,84122774184022),(1376,67074571862063),(1379,1031408437441511476),(1380,1031448572636569773),(1381,8892371100950437871782),(1383,67625804152854),(1384,12818817111),(1386,127005539614855),(1387,139100167544884),(1388,8265105173622024585281),(1395,864775249416683572),(1397,1080943079768596521),(1400,56631627399206),(1401,56631627538470),(1402,1139540462862303355),(1403,9335043396576530505822),(1404,8389320769),(1405,9298239956233342033961),(1407,6494006103054195196039),(1408,8855464055267173736489),(1409,68727060807759),(1410,1139516821281816738),(1411,68727060684848),(1412,9076838540037124833391),(1414,1130533264211607716),(1415,1135032458745126981),(1417,508942496181780497),(1420,77380144799411771899838671),(1422,56630687973398),(1427,454896551270432809),(1429,62129185644621),(1430,121502545199136),(1432,4612194980714644938793),(1434,990910679572848773),(1435,382843355748802580),(1437,62126769381408),(1440,77380144799408472895103136),(1442,6510305342),(1444,1139540462862303411),(1445,18112820773423618009964136054577758214),(1446,53332421550112),(1447,1153060607593250939),(1448,508942496047636512),(1451,563017029335531597),(1452,234198726703366148),(1453,50583642480660),(1454,869299194305052825),(1455,53332421550148),(1456,831924723608170158329017245737),(1458,307041169708493863709275947074),(1459,1044962122512515238),(1460,307043285808320561773151920194),(1461,9076811514592278274198),(1465,82470956228702),(1467,770107),(1468,794683),(1471,66498963705999737238995084),(1473,138553766846531),(1475,68727060865084),(1477,76171182081789450612244640),(1478,29140346839060),(1479,35738288988177),(1480,68727060865116),(1483,8187682863),(1485,6308634671),(1486,91882494784757880850841616),(1487,307042983687519092713074475052),(1488,277330607695589446404865884176),(1490,2271892347914856037619194541916176),(1491,14429765779),(1493,12818587739),(1496,59380540940356),(1497,72845455346594921403482248),(1498,59380540940324),(1499,56631426277455),(1502,55531578957860),(1504,20771479621279251839931340023090495532),(1505,1139543212245614785),(1506,876638),(1507,6308765755),(1510,8449599695888791535749),(1511,98531217821735768159494153),(1512,67076719501344),(1513,68723839295520),(1514,37782953708079925550268453),(1515,563009333827764284),(1517,108312969494662),(1519,4501446957881608257557),(1520,10134151233),(1521,130857387729065),(1522,2535563670948496279326200072478766),(1524,14966300734),(1526,12684599388),(1527,53332622934033),(1528,901257829432690476438627319828),(1529,88859811116179601865359365),(1530,126457663250599),(1531,7382483003),(1534,2271899778577775274351287710793772),(1537,9335137974920974377105),(1538,1085495069049110703),(1539,981902380337037398),(1541,2150168177918171692144604718940204),(1543,9335115471767049961634),(1545,116004651442244),(1547,1013427024415498373),(1548,9445872508951535780027),(1549,14942340134597927993410),(1550,14610298741271156064322),(1552,563012082606932016),(1553,549499634591744047),(1554,1085473625552068770),(1559,9335178522162772680869),(1560,68727060881470),(1562,508966138433806377),(1564,8117490733720645304465),(1568,15089670863666976956420),(1570,10773132750418941878293),(1573,88255311515560969450618884),(1574,563017030878896181),(1575,4564077015301645584507787325751447),(1576,138555311210687),(1577,981902380739747991),(1580,62129655570512),(1581,67077122302031),(1582,563012083211083824),(1584,9445872513900143747292),(1585,88859811093664354722414601),(1586,972895727750684820),(1588,62129319952422),(1589,1044961020786016365),(1590,77380587498711402630520873),(1591,130298906689604),(1593,1139543209829220512),(1594,62128917299232),(1596,508966138030718993),(1597,62129320009773),(1598,62129319985231),(1600,972865490711117959),(1601,62127776063527),(1602,7674638263316085088392),(1603,9335178527112722612397),(1604,1040450275608535175),(1607,68726389743703),(1608,77378373754329416970027168),(1610,1085497268072390820),(1612,720660063086321797),(1613,62128715882575),(1615,16845553758),(1616,9482761484151062667409),(1617,1139534415213011140),(1618,62129789829217),(1620,508966136889843753),(1622,55531511914516),(1623,52232909922324),(1625,990910679573217413),(1626,1031449123063652486),(1632,1139543212715376833),(1633,62128917299217),(1634,7248584771),(1636,1040422783521898583),(1637,131957436039359),(1639,4362469393),(1640,954847243776589908),(1641,57733181517058012800630920),(1643,563003285440069692),(1644,1153060608667197633),(1645,1139543209829277849),(1646,119860593524888),(1649,123159530176599),(1650,9335178527112722751676),(1651,66498889919009148279898245),(1652,119859586490514),(1653,9076770979996205965462),(1654,1107991623152009366),(1655,26391030702085),(1656,127008962273404),(1659,9335137996365948010660),(1661,37480611406061045989883948),(1664,1139529467276443801),(1665,139102651064473),(1666,309517956776590750106926620691),(1667,68725584339012),(1668,121510061416542),(1669,1139543211977121945),(1670,963850593599782997),(1674,8302007728900203028615),(1675,131951194325124),(1677,1139534415213011077),(1678,62129789476881),(1680,508967236401635369),(1681,562985691106394148),(1682,7382720599),(1683,262472003526792244406432153644),(1685,128108541542441),(1687,1107983376009314367),(1690,792726454290980997),(1692,135251071516819),(1693,563017029805056045),(1695,6510329873),(1697,626473225859204676597299257377),(1699,9335137994716412084412),(1700,1013431976379072665),(1704,1153060608667312321),(1705,1022438075987951764),(1706,123160269398222),(1709,972895727280791687),(1713,131957302001805),(1716,5839003670),(1721,62129655259183),(1725,14832083004),(1726,55531914567716),(1733,689133216293068936),(1737,8412679160296561352741),(1738,68726859505751),(1741,1134986279256858705),(1743,135255165485222),(1746,62129789739056),(1749,139103053660312),(1752,122060287959187),(1753,77379554481079565961142425),(1754,1067474069577007252),(1755,67103352950413652806238343),(1757,262472305979671137239970709570),(1758,67077793480783),(1759,5839142991),(1761,309519165997544756919495245870),(1762,123709890871443),(1768,6912958551),(1769,68725987008574),(1770,20771337609745775615891122542405337132),(1772,3394583752918373408805),(1773,131406002446473),(1774,990895282853200005),(1776,454892702644117512),(1777,1031444175731146949),(1778,1108003717779865753),(1779,463926292661051433),(1781,972865490711134355),(1782,62129655373872),(1783,972865490711109768),(1786,292763115857453076),(1789,56631426015279),(1790,14832607357),(1794,7382507579),(1795,1085497268072390852),(1796,68726725238869),(1798,454892702644117521),(1803,963883583310864535),(1804,36875705900513246224834593),(1805,7969952790685863182469),(1806,9445872508950931685538),(1809,118210252030105),(1810,9076798001593164546198),(1812,116561924366473),(1814,17614197983535865760865219207527497748),(1818,508942496182009897),(1819,68726725271643),(1820,68726724976693),(1822,1153060605781328048),(1823,7084198304777780068393),(1828,9076694398458353827972),(1829,68727060881502),(1830,508942496182009901),(1831,563012080190865453),(1832,62129789599789),(1833,307041169819187842248950251586),(1835,2515281263158676100723159224303636),(1837,508966136890007593),(1839,563017031214809165),(1840,6375989316),(1841,8388993063),(1842,1819512527936544812),(1844,463924642387099655),(1846,7121298993149788831904),(1847,2535563671855448907461402672087084),(1855,14905446628856040955950),(1857,56631627382820),(1858,5132068672287477190466749028532369),(1859,277331515939669825596911108140),(1860,1008890439170834528),(1862,14315123785353289572356),(1875,106115691282594),(1877,123314603042283878139674690),(1881,83572816838708),(1882,62129319952449),(1886,2515298597341762042045660530327618),(1889,62126970707985),(1890,53330877685777),(1891,508960088904769553),(1892,1040437628338716822),(1900,139104060399804),(1901,302088502893881115386365616172),(1903,9445872502353861918882),(1906,508960088904769543),(1908,7584096273),(1910,508967235126427693),(1911,304565289076457720656460890156),(1914,508967237945114662),(1915,1783520567308533806),(1916,15235268758),(1919,1153060608063275196),(1922,9445872482558088585249),(1924,8117526762517664243845),(1925,139103053307988),(1927,990909030104334469),(1929,32439150084116),(1931,12684107808),(1933,2515296119950599907164331102814244),(1935,32989308690452),(1936,1040422779696635926),(1940,292763115857379348),(1941,508966138030858281),(1948,6107619350),(1949,378313914779222020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690463 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1444486835f128d 0x30c105854d178e 0x11bc23b881f0f3e 0x115427e846308e6) (w 0x17d44c08817104a 0x2d4410818b0cb6 0x66454c40c38f7e 0x30c30785b7031a)) (q (w 0x209414f882b0f7e 0x62c40d8981102e 0x2a3a061c0b51042 0xfe2105c0cf031a) (w 0x11cc55e87e90362 0x344415803b103e 0x2614016820b12f6 0x16dc34086871b7a))) (q (q (w 0x205c41285af01f2 0x20840c5881b1302 0x82e0618815016a 0x156460e83810c95) (w 0x20942d58029044a 0x18340c5881b102e 0x1d82112c0b51042 0x16cc1c0868114be)) (q (w 0x205c412822513de 0x2af40278b5f0c1a 0x20844c0847307f2 0x8960c5881b016a) (w 0x7cc28a89550f7d 0x62c40d80b51042 0x1efc07382ec88ab 0x207c1128455031a)))) (q (q (q (w 0x182c415834913d6 0x30c40a820b0c12 0xee2061c0b51042 0x634741420b81a6) (w 0xb416c8c40844b 0x7cc5af84bf080e 0x239452c86170c32 0x2094415851f1346)) (q (w 0x2d44108981102e 0x1c0a1dcc18b1036 0xcb439283ff009e 0x125c5cf819d0f36) (w 0x26c411a819d805a 0x2d7c4c78a5903e6 0x1cac62285b6865b 0x115628e87e9173e))) (q (q (w 0x1aac3408c6f0dc5 0x8c611a823089fb 0x1cd422a878117e1 0x145428e84fd14be) (w 0x8c418d8b5f0d7e 0x115419684be88ab 0x37640f9432d8d7e 0x2e7c3408a5e88ab)) (q (w 0x16ba297c5b70b66 0x1a0c3438a5f173e 0x147429782d9097a 0x1afc118832d08aa) (w 0x152c4fc432d96be 0x17fc2d787570d02 0x15fe28e8b9f0e6e 0xf4c30f83810f05))))) (q (q (q (q (w 0x119434083f90b5e 0x165628e857f14be 0x263c52c8753173d 0x2cdc42e81990b2a) (w 0x2d7c2658817104a 0x62c40d80b51042 0x12fc0ce89b08b5b 0x6765af898f14b2)) (q (w 0x14542bf84fd14bd 0x6765af86bf033a 0x67e52f854b033d 0x16bc07c86810a3a) (w 0x67207ccb5f0bfe 0x1a040cf419d8466 0x16cc74181f3177a 0x16b419d80f9033a))) (q (q (w 0x205c4128b5f065a 0x2d441089810996 0x1afc0c5881b0186 0x8ec516419d8772) (w 0x1bcc3df816b09de 0x208430b819f9056 0x207c0618829016a 0x144c2432d833a)) (q (w 0x13c4fc86870eb6 0xfe41ff85ff0b5e 0x206c40b832d0f36 0x20840c589810996) (w 0x24ba196c401016a 0x20ac37985410676 0x20840c5881b0b46 0x207c0618829016a)))) (q (q (q (w 0x27a2196c32d033a 0x12545cf43b99502 0x100659b84bd064a 0x125425989e5173d) (w 0x1a3427f8b9e8aff 0xb5c2bf84b917aa 0x8ce119840105b2 0xb425e8491100d)) (q (w 0x341c203872b1896 0x8cc07385f71056 0x285c0c687bf09de 0x172c2d08bb11d06) (w 0x260440d8817104a 0x20a405a88210316 0xcb40ce881f0186 0xa41f089ba8803))) (q (q (w 0x1cac3ab8c4b0002 0x35f424a84070e6e 0x10fc4dd40298d0e 0x39c093443f87fe) (w 0x1a43df816b09de 0x205c4128029087e 0x62c4c084cb1036 0x67440f80b51042)) (q (w 0x352014c401065a 0x312c394871d1a0a 0xb44c084b90b5e 0x207c0c685f71056) (w 0x20844c280cf033a 0x20a40c5881b016a 0xc6c176402d8186 0x260401685ab17ae)))))) (q (q (q (q (q (w 0x207c0c685f71056 0xa44c280cf033a 0x62c40d80b51042 0x352016c0c31052) (w 0x1c643ac83e10012 0xcec37240098ff6 0x2841be40d58de6 0x41f040a1813e)) (q (w 0x11ec05089bb0012 0x1cdc3ac876b13f2 0xfe2004cd070ff6 0x274c00486010886) (w 0x16dc30480d51056 0x261425c8515005a 0x206c40b88250052 0x20840c589810996))) (q (q (w 0x207c0618829016a 0x26200832d033a 0x16ac36082d717bd 0x2f5c42e8b3713ce) (w 0x62c4c0881b064a 0x67c00480b51042 0x67440f80c31052 0x1be454283b88013)) (q (w 0x207c0b880c31052 0x2440a82bb033a 0x2072004c19d103e 0x326a004c00904be) (w 0x33c4c240299cc2 0x13402a89ba805b 0x132443884d28143 0x143c07788ed166a)))) (q (q (q (w 0x30e31e8d1c816b 0x1e5a06ac1dd12d5 0xbd20c5c2f10216 0xd74693419d99a6) (w 0x30c47258e5f1c0a 0x67e356867d0c7a 0x97e3ec8af90f85 0x10b215dc4411db5)) (q (w 0x112216bc761174a 0xcb622186470ac6 0x10da1dcc0030f91 0x97e265825f001e) (w 0xb1454e89df0315 0xa2c75387c28317 0x15d437189070482 0x124425d85150ae6))) (q (q (w 0x1ef42a684e90d32 0xb1417b8b730d52 0x10063e483530d52 0xec3e1828b03cd) (w 0x25640de84010f9a 0x3bd2200c353031a 0xfc0a6442d8c7a 0x1b8c1c48697047a)) (q (w 0x76a21fc62f0dca 0x92435181a70b4a 0x6416684a9174e 0x4ee35481330276) (w 0x5140438bef0f31 0x1b441c383890276 0x3b6401d87cd0aba 0x10dc21f85150c5e))))) (q (q (q (q (w 0xd947538367160a 0xf1c586413b8f7a 0x1f5a224c23f011a 0x114c22e89250cf6) (w 0x43420484e90fa2 0x9240d984111c92 0x1d7c2248509070a 0xec3e6855d06aa)) (q (w 0x1aa421f8dab0a92 0x1b7c34d8699086e 0x2c14753862f0276 0x2b220d9c3670f7a) (w 0x4dc0098397078e 0x4ec6a881b30266 0xd9476c843f0a92 0x3a9c3178367160a))) (q (q (w 0x235463a41378f7a 0xe243eb814d010e 0x4dc2a38cd90d7a 0x1f342ae8367160a) (w 0x1ef4753862f0076 0x52c2f98904826f 0x1a5c3e582f10812 0x130400787970266)) (q (w 0x3cc2a380e1118a 0x26d2070ced90f7a 0x14540a18249031a 0x3843e489970dc6) (w 0xd541c383890dea 0x15741b38b0506ca 0x18bc283803b0f9a 0x4dc06787bd1d4e)))) (q (q (q (w 0x4de782857881c3 0x3b7c28a803b0f9a 0x1f342ae836701c2 0x13f2070c7bd0076) (w 0x1bbc2bb8b65075e 0x151c2398b450686 0x1afc3e98007095e 0x21b209dc7d70aba)) (q (w 0x2d1418c8479031a 0x4ec3e4814396f2 0x1f4c00386f50fae 0xd9c3de8b0506aa) (w 0x1f3c01d87cd0aba 0x50c3eb414b81c2 0x1f3c2ae87d3000e 0x4da0a1c03b0f9a))) (q (q (w 0x15740a1862b0a2a 0x4de3e4803b0f9a 0x157409d8b2d0c55 0x3c143e7803b0f9a) (w 0x52c09b803b0f9a 0xd9c1aa8b0501c2 0x1f62070c7bd1d4e 0x13ac4e180e1151a)) (q (w 0x4dc55b87ca826f 0x4de07087d906aa 0x4dc09dca150f99 0x4de07087d906aa) (w 0x1f5a0a1cab70fb1 0x28543e686f90cbe 0xd543e980070fa2 0x3843ec87cf026e))))))) (q (q (q (q (q (q (w 0xc0431982488297 0x138c0d280351a6a 0x13ac25081d1174e 0x14543858982806b) (w 0xd400489a312be 0x13ac3eb8c890c16 0x1f3c50a87cd0df2 0x1f2c0a584a10fb2)) (q (w 0x4dc1c183870286 0x3843de8ea706aa 0x313c1e187a0806b 0x13ac5258aab0b7e) (w 0x15342b287cb0942 0x4de35387bd118e 0x189c2f489cb0ced 0x1f3409b86f9184a))) (q (q (w 0x16fa09bc7bd142a 0x1aa425084eb07da 0x159433d87cb08fa 0x23ec463863b0a9a) (w 0x1ef437c8c250c4e 0x50c61887d68287 0x1f6401a81370fa2 0xd943de8ea701c2)) (q (w 0x4ec3ec403586aa 0xd60708355006a 0x1f4c09bc007021d 0x3843ec80350f92) (w 0x50e3de8a948277 0x4ee09d814b8f9a 0x27e434684b10d91 0x343ac82bf0642)))) (q (q (q (w 0x1d743b0890d0cba 0x30c447f86ed1342 0x231c2b385610522 0x1c001813b0fae) (w 0x1f2435682290fa6 0xd428385a90fb2 0xd543de8ea701c2 0x4ee4e98860801b)) (q (w 0x182c4d1852312a5 0x2a920d9c7d3000e 0x1ef40d182f11526 0x102419c4301858a) (w 0x14543e88171123a 0xc0400489a3186a 0x1f5c30581b3058a 0x1f2400187cb0286))) (q (q (w 0x43c3e641b38f9e 0xd43e4800d0366 0xd9c75380e10fb2 0x363e987bd000e) (w 0x9dc23d83b113f1 0x1cdc4b687590ed6 0x159c2b086170ec2 0xc46388fb1346)) (q (w 0x172c3e9800706f2 0xd600687c306aa 0x1a3416180b70975 0xc7c39c8a670a02) (w 0x192430b8619064a 0x231c47d89a311ca 0x1c01a87d10b42 0x343e183550fa6))))) (q (q (q (q (w 0x17c433c40358d5a 0x1e64149848903ba 0xdd40af860904de 0x1d042928bd30342) (w 0x288439b84071cde 0x23ec31d86470c92 0x1f4c00387d10b42 0x16a43eb87c306aa)) (q (w 0x147c3e6851b0a46 0xec448089f8816f 0x1fec4b6875904ee 0x172c46388fb0896) (w 0x148c28d8003016e 0x1f4c00380350a3e 0xd600687c306aa 0x1c2e581570085))) (q (q (w 0x3860d08306816f 0x149439c87870841 0x2ff20d9c31f0d86 0x6cc47286af0a46) (w 0x1bb4323864901c2 0x1f4c00384f70dde 0x1f3c05b87d10d5a 0x343e18355006a)) (q (w 0xb1407a82e6806b 0x1f0c364831b064a 0xd43e486ad001a 0x1f2c36e87cc816f) (w 0xc9418f825f0136 0x36ea070c7c3000e 0xddc4af84290aea 0x191c05b84fb01c2)))) (q (q (q (w 0x1c46388fb09ee 0x343e183550fa6 0x2de01a87c90d5a 0x62c176896f0011) (w 0x1f2c07a8b9704aa 0xc7c193825f0f1a 0xccc22581570636 0x1f4c00388c711f6)) (q (w 0x2dc3e886ad0f86 0x341aa80350f92 0x243429087cc806b 0x68471b87c90dba) (w 0x1f3c305829f1722 0x97c0218e4f0f96 0x18f432281570fa2 0xd446388fb0896))) (q (q (w 0x1f0c1aa87d3000e 0x1e845554035801a 0x3865538008816f 0x62e19f855b0aa5) (w 0x6c20d9c30b0655 0x6c61ff83f9004e 0xfe4013804f16b1 0xc3d5402787fe)) (q (w 0x11e4746404f8f52 0x2534383803105b6 0x13e41b8828506e6 0x2f1c2888e5b0cd2) (w 0x21042a684630262 0x224c2cb89690b6a 0x9de32d815d10be 0x182413b81631119)))))) (q (q (q (q (q (w 0xa4e23b889484ef 0xdd437783231ddd 0x15343228bc706be 0x37b4231846f0b32) (w 0x217c44986650cd2 0x1eac13b84f302ba 0xb0e25786090526 0x11fc2cc845f015d)) (q (w 0x91c4c488748603 0xc0453680b1015e 0x7f2123c00900fe 0x166c5f186350482) (w 0x2432d84af0c7a 0x12144c483078c76 0x574004807f0602 0x3b7c0e583068617))) (q (q (w 0x29c0428d63082e 0x4c435b85130616 0x118c2c184850cc6 0x196c30487f5048e) (w 0x574004807f0602 0x13cc161826f0516 0x1eac257843704ee 0x1f1a0e5c6090526)) (q (w 0x91e4938009031a 0x17fc4d485b7086e 0x225c311888f0762 0x182425787f50396) (w 0x223c1d880f88397 0x225c3798623111a 0x3e6304885f1126 0x16bc343802d1d09)))) (q (q (q (w 0x18da016c88f0762 0x83c51a427780fe 0x15c413b80090516 0x5741b5885f0e02) (w 0x1a0406787ab0cb6 0xa4c35f86870972 0x17a161c4af086e 0x2da4359868d057a)) (q (w 0x17e42f88930972 0x12b4035805507f5 0x249c2d2805f12ee 0x396c6f6846f14f2) (w 0x224c35f828b1e56 0x9de13b800880bf 0x21406582c300be 0x34c0a68149086e))) (q (q (w 0x1eac01684af019e 0x1b64367865b0526 0x72c07c815d0c12 0x37b42398ebc80bf) (w 0x12f41b98d43092a 0x1afc02f8b37097e 0x1b3c304885f1126 0x1bba02fc1cb01f2)) (q (w 0x37b448686b3195e 0xdcc1b7831d0646 0x13e462940cb9ae6 0x37d40de890d05fa) (w 0x2f8c35180090daa 0xd5449385a50d4e 0xdd453c863b07ee 0x217c44986650cd2))))) (q (q (q (q (w 0xafc15e8d730cb6 0x38b44a642c385ba 0x36f41618371050a 0x32c16e8685057e) (w 0x12bc42f88931ae6 0xa4c3d5802d075a 0x1b6436780f90cb6 0x17c0ae86090396)) (q (w 0x32e0678276805b 0xfdc0f682d911a1 0x175c065828b1cb6 0x1eac02f802d086e) (w 0x72c36c80f90526 0xb6257815d0c12 0x28d202fc1610f55 0x212c3798c610d56))) (q (q (w 0x9bc4b840cb8076 0x188c01d884b0fe6 0x233c2a680ca81f3 0x3e460380cb8906) (w 0x1bcc2a08c610d6e 0xaac0af87aa81f3 0x1ae40658c070fe6 0x1bcc3fa8c610d6e)) (q (w 0x3e4311803b1096 0x57478b40cb8a82 0x32e01d884b0196 0x32e06585411a8d) (w 0x67417c807d0b75 0xcf40c68d930392 0x1b9447488d310ba 0x150444787f51516)))) (q (q (q (w 0x26a412385b681f3 0x2a1c07c86090bfe 0x21f41d886f30fea 0x32e065888f1a16) (w 0xad207cc0070fc1 0x81c004419d820e 0x81e28387b28397 0x22112c3b10449)) (q (w 0x28fc40041ab8356 0x36c1648210848f 0x9de23989328423 0x5cc142c1090239) (w 0x4242af429384ee 0x49c01b8d168557 0x110c51142b59902 0x1dc00442c38ac6))) (q (q (w 0xc0616285bc80ef 0x36ca183c1031bd5 0x1142185c53f0906 0x189c33d431981d2) (w 0xce64ad86e08657 0x1ec2101c2030011 0x6544a443659a7e 0xbfe17f8bf686df)) (q (w 0x12ac259845510c1 0x241c1c7ff0762 0xe262118620870b 0x6544cd88f103d9) (w 0xf0e63181ec872f 0xfb6239860b18b1 0x3342210c61118b1 0x1f32211c8711522)))))))) (q (q (q (q (q (q (q (w 0x39c26a443782c6 0x1d9c55b8164887f 0x13a221c4ef058a 0x13c403f844982be) (w 0x574073812109de 0x110c1b881ec88a3 0x1a540c684510012 0x5741b58121087e)) (q (w 0x1a4543813501ce 0x110e001842286e3 0xdac10e89f3158e 0x110e22185ba88a3) (w 0x110c03c81130891 0xdac10e83710212 0x122420980a880f3 0x145444b808511be))) (q (q (w 0x57c4e3829f009e 0x2be42f2888f10fa 0xdac10e80070886 0x4140848a87026a) (w 0x13c408e84510202 0x39c0ae8079024e 0xd7c463813480f3 0x58c446883b0aca)) (q (w 0x2232054c0790212 0x1a9c354889d0fbe 0x1e40548163087e 0x245c3eb407986d6) (w 0xc6c4de8a9b04c6 0x5ba054c0850932 0x14543eb873f0912 0x1f4c00389c7053e)))) (q (q (q (w 0xdac10e87c90152 0x4343cb86750f9e 0xd417482f50216 0x574162834f106e) (w 0x1b74354815f0f32 0x10dc1b5825f0f96 0x10043eb40a980f2 0x26f441b8a830832)) (q (w 0x157c0048035148e 0xbc453087d105d2 0x33c5498409021a 0x1f2c35486dd0152) (w 0xb1421b825f043a 0x2ec203cc07906d6 0xb0a054c6170926 0xd541bb4113879e))) (q (q (w 0x5be2a68630824f 0x23ca12fcb0d0dc5 0xe641bc42638bde 0xe143bc429f8ee2) (w 0x1dec27686e08587 0xb0e45487930586 0x177c4ab866b1929 0x1be40bb86a51596)) (q (w 0x1ef410e824709de 0x61c5ed83a91a2e 0x17a412342f18746 0xbc61d18d1705e2) (w 0x87427589b91a2d 0xbc41e583c90746 0x624481824685e3 0x3c3bf8ad1030e))))) (q (q (q (q (w 0x21dc1d182f10f26 0x16420c4c2f10f26 0xbc6123821d0bda 0x8a19cc4ed0671) (w 0xc6c1e48ec508d2 0x21840b484af138a 0xbc400481890f4e 0x28341d587791a2e)) (q (w 0xe8c10e87bd0796 0x2f441ab8c0a86e3 0x182464a824686af 0x91a1e5c51f1196) (w 0xf2c1d1837119e2 0x2f6c1d58d170ef6 0xe8c1b881890f4e 0xfcc05c81b08797))) (q (q (w 0x14642a582d5080e 0x18244d1895f0a42 0x283464a86ad14be 0x16a43de8a3f048e) (w 0x10663548d2e8803 0x1dc443384011a2d 0xf2c5ed83ab0732 0xe8c1b881890f4e)) (q (w 0x296c3ac8bce8803 0x24343b083ff07f2 0x38e429085190a96 0x20bc52f86091346) (w 0x283464a80090d5a 0x1ef451f824705e2 0x1dc44338d170802 0xf2c5ed83ab0732)))) (q (q (q (w 0x6243d383710746 0x1d241bc87e48803 0x345c20088110c46 0xe8c1e583990ee2) (w 0x6260c487a706e2 0x17fa1b8c00f0f25 0x3a43cb43a38c96 0x1bd40c48f0b07ba)) (q (w 0xf721e5c7f11a2e 0xf2c3bf43dd8a8e 0xbc41c243cb843a 0x6242c587790e22) (w 0xf2c3cb8d170dea 0x1dfa178c77f043a 0x1e5c3bf83711a06 0x1af4684832a86e3))) (q (q (w 0xde42ae877d0dea 0x8dc17883990ee2 0x188c0c483a90b8e 0x196410b877f1a2e) (w 0x171c70381b7042e 0xea468b82630c46 0xbc4208877f0312 0x1bd414f877c846f)) (q (w 0x33743bf8d170586 0xbc4208840b082e 0x336c3be4237846e 0x33743bf8d17053e) (w 0xbc4208840b082e 0x13bc3704237846e 0x15bc11b87a719ba 0x1044205841706e2)))))) (q (q (q (q (q (w 0xc43c423785e2 0xa7e0018a6a84c7 0x193a161c01f05e1 0x1c4457342f181ea) (w 0x20611180808657 0x32620e1c1670385 0x1c44269422382ce 0xa6e0b6829a86e3)) (q (w 0x3a1a1c2c0c90f89 0x1c4442143cb8bf2 0x10de19288be8803 0x2ff221fc5fb12d9) (w 0x94411744438bf2 0x9460b38854845f 0x2d2224c3251175 0x147c48040b58e22))) (q (q (w 0x114e3568ac088a3 0xcb222ac16712e5 0x100c2ec432d87b6 0x100e38588dc87b7) (w 0x22150c2a10011 0xa9400442a38546 0x6960d28008854b 0x220d1c1a30011)) (q (w 0xabc00442ad855a 0x117e2f78008855f 0x2223bc5eb0011 0xac4004447d8bda) (w 0x7be0f780088563 0x2214cc2990011 0x1f4004407f80fe 0x1ee03d800880fb)))) (q (q (q (w 0x2203ac0750011 0x7dc00441a98352 0x7260e4800883ef 0x220e6c1cd0011) (w 0x69c00441d183a2 0x6b60d68008834f 0x220f8c1f10011 0x7fc00441cf839e)) (q (w 0x7f60fe800883ff 0x22102c2050011 0x7740ed40098402 0x6e60ee81b883b7) (w 0xae20dbc1dd036d 0x7742f9420183ba 0x20e0ee80828573 0x13820eec01916fd))) (q (q (w 0x196c06a44998bf2 0x1dfc11b8a8681ab 0x1e5a258c797046f 0x1d943cb44c18b76) (w 0xe9c1d284c109d2 0x130635486910996 0x134e194893d12bd 0x6da270c1ab0b89)) (q (w 0x9062e085c50482 0x81227dc1d10bc5 0x62454844fd855e 0x14063248c2289ff) (w 0x1712289c1cf0ef9 0x11f40ff453f88be 0x152e0c28187048e 0x154e0b48ea71cd9))))) (q (q (q (q (w 0x13c43c98c8f0f4d 0x1e4a2b1c4b109da 0x1de42b186e115e6 0x1e522b1c1bd030a) (w 0x15be0d3856303a2 0x1df22bfc83f1a45 0x1384304857f0aa6 0x7243ca856300ce)) (q (w 0xea4258856f03a2 0x7bc2088417031a 0x7be0c4818503e2 0x1e4a0f8c0b91e75) (w 0x138651f84c113ea 0x5122b1c6cb0961 0x158c18d838d19d2 0x3a40b484c70a2a))) (q (q (w 0xabc102807f0122 0xe9c20b857f0efa 0x7bc0d386090c4a 0x14fc2e08185031a) (w 0xea40c48d1708be 0x145409e40918962 0x62435284c70f26 0x1bac1bf879283df)) (q (w 0x7bc2ee863b1b2a 0x1ab41d283a70752 0x13043c941ef8962 0x1e543bc863b140e) (w 0x38e44d9895e86ff 0xabc33c860914d2 0x14041bf86390dfe 0x7bc3ca85a118b6)))) (q (q (q (w 0x1dc41cc86ad01d2 0x1de425886bf1a2e 0x15c4205848d0122 0x8e01184750822) (w 0x1e546478a110f25 0x6ec0e5437f8962 0x7bc23180b1010e 0xac403f80e902ce)) (q (w 0x345c1bf847d0046 0xabc2a540238122 0x2a443d34091843a 0x345c048802303df) (w 0xce43c940238312 0xbc3ea8f3a8673 0x2184171868b0582 0x12bc1bfc195164e))) (q (q (w 0x17a42708794874b 0x345c1d481890482 0x7be0c481ef0046 0x102e27f84e10f4d) (w 0x295430b8a59087d 0x1b0c1e08dbe8823 0x36541ed84110f1a 0x21bc194840b14b6)) (q (w 0xe6427f87a7074a 0xce425888670ee2 0x8c0f78779032a 0x14545f68a570047) (w 0x8741d384b10ffa 0x8e0c480230e22 0x8740f7c4c11a19 0xce6011877b0e22))))))) (q (q (q (q (q (q (w 0x91c2f48c6b1345 0xc3c984c1030a 0x12c40c48d170a3e 0xe663bc80230ef6) (w 0x1784312866b0835 0xb3c0bb86f90b92 0x61c123821d0bd2 0x1e4c26084ef030a)) (q (w 0x1de41cc87a70006 0x1dec1d481891a2e 0xec409d41858046 0x6543bd84b10277) (w 0x61601181850672 0x7cc66b82d91959 0x13ea0c3c3b10a3e 0x7bc3bd41898d4e))) (q (q (w 0x345c0c280910046 0x1722048c7970047 0x744179418592c2 0x9bc6f082ae83df) (w 0x23046908858843b 0xce65d38090848f 0x1f419c4037806e 0xe663548de48673)) (q (w 0x395a1d1c3d10745 0x1acc37883a58ace 0x298c48643a78d06 0x1ab429085590ae6) (w 0xa9414c82268753 0x72412d82f28783 0x7cc4cc886084b7 0x2421edc1950762)))) (q (q (q (w 0x1f403b81f71a72 0xfac031879c83ef 0x2b2031c1891d4e 0x6da02bc0b100ae) (w 0x257c44c403d807a 0x102e06e812087d7 0x242208c07d1229 0x4166f78125020a)) (q (w 0x242205c1010815 0x245220bc10500b2 0x2adc1aa8417182e 0x105e0bb84f10816) (w 0x2fca20dcd530b8d 0xbca05ec001017a 0xe7405e81d1128a 0xd5439c872f0fa2))) (q (q (w 0x2adc7258585062e 0x2ddc5e280030d5a 0x3c3e4448d8aca 0xc24684b18fb2) (w 0xd5434f8a88891b 0x3c8407d82f305f2 0x242263c6a703a2 0x131a082c10500ee)) (q (w 0x1b40f544e18aca 0x39fc19187150e1a 0xa2c71a80fd01fe 0x15941af8d690a22) (w 0x1cbc05e839c89f7 0x1ab42c283170e72 0x2f1427d880b10b2 0x2f6265856516ee))))) (q (q (q (q (w 0xe74000806d17e5 0x191477b40018e5e 0x349479c80fb1d92 0x2ddc5e280010c2a) (w 0x2f432d80c90aca 0xc227800709c2 0x1bec14d8364817b 0x220c0648417113a)) (q (w 0x231c1af88510006 0x249c45b865b0aca 0x16e424680bd0996 0x3260d681fe817b) (w 0x1b5c1b2c0d90121 0x337220bcc65152e 0x100a227c52b0a6e 0xd7c0ab44038c16))) (q (q (w 0x73c08682f2891b 0x13fe1918e4c89f7 0xd92280c07f0249 0x42409281211ab6) (w 0x33609680cc86cb 0x4b62a283bd0991 0x386a1dec1a90a1d 0xb2c1e044c980fa)) (q (w 0x2fd2295c399040a 0x6a4176445988b2 0x74419c453781d6 0xbdc13081da8a7f) (w 0x986166810b174e 0xbcc17c82690409 0x18f417284de84d3 0x20ec57c88a485cb)))) (q (q (q (w 0x1594028454b8996 0x374428584070e66 0x227c43183d50ac7 0x132c41d88a5065a) (w 0x1d842b2839c8adf 0xcb41ea850b1ba2 0x218c265883b114a 0x2d84486439d913e)) (q (w 0x7a41fe81ed037e 0x1da40c9806d10de 0xe74431889f0e6a 0xcb41ea8dd10a16) (w 0x15bc265883b114a 0xe762a5884d0e22 0x2272202c1ab0809 0x2292270c39d09c2))) (q (q (w 0x7d6265883b03ea 0x22943888af91099 0x7d22b7c4cb1076 0x1e320fac89d1992) (w 0x135c1f78447017a 0x161447a856f11c2 0xe74270856516ee 0x111e265883b114a)) (q (w 0xb3439d86070f4d 0x3f476482f70452 0x76422380fb01fe 0x2ddc426835503ea) (w 0x159451b8ab70b0a 0x1ab444f87f910c6 0x22941ce889d0d4e 0x81207ec4cb1076)))))) (q (q (q (q (q (w 0x266a07fc1d108fa 0x7d613a8c5d04aa 0x2d9a1cec3211e3d 0x2d42223c1d108ee) (w 0x138603c82c5086e 0xe82134c2690405 0x37ec51d435d86ba 0x299c37688eb11ea)) (q (w 0x16c21d0c6ad0b42 0x25722b7c6190332 0x6c1614573855e 0x11646d842c3802a) (w 0x46c19c8091149e 0x1c4a08dc07700fa 0x2420e6c47d039a 0x5e00b801d0042))) (q (q (w 0x1f9a010c53d0a5a 0xf042e08cf709b2 0x242c630830f0d2e 0x117c31186bf0586) (w 0xc3e2b58b188587 0xa642cf8c6f0ced 0x73623e8651039a 0x6da14cc03b1091)) (q (w 0x324219cc9f7008a 0x2d0400b43c182e2 0x102c208810488b3 0x1162082c4f102ee) (w 0x102e2758a810936 0x2a04542830b002d 0x1f4048430b82ee 0x2624053407780ee)))) (q (q (q (w 0x72c102823f08ae 0x1da053c07f0546 0x36c26a4205859a 0x1d40fe423f8202) (w 0x4344ac4075839e 0x1fc64242a3839e 0x126e07e888c88b3 0x135606884b70361)) (q (w 0x22f210dc22d0435 0xa3c45b44d99156 0x22404a8130851f 0x1f62098c057015e) (w 0x5a44b1452d8076 0xe741e584488a7b 0x37b449686688893 0xab4498457f9c12))) (q (q (w 0x924217848a8b07 0x10be04380b108ae 0x9a2245c49b0f99 0x21ec0e881090a7e) (w 0xe622c5c4770b4a 0x25ea2c8c1d111b2 0x1f5c3e785978762 0x156c3ae883c8b33)) (q (w 0x1c0b18b4d0ede 0x16ae0e084ac8b47 0x30e22d6c3d91dc9 0xe0443245b382ce) (w 0x1ac1e983fc8b6b 0x163c39c43d388ce 0x119e0038a430e12 0xf6e1ed80cf0955))))) (q (q (q (q (w 0x14322dcc26f1715 0x76a163c2c70592 0x33bc11042c9842e 0x62e2be818a8443) (w 0x1fdc2a7c54f1499 0xdea2dfc4731906 0xba22e2c8f700f2 0x94c47845d98212)) (q (w 0x94e0ca899b03da 0x1b2436385230795 0x178638887ce8bbb 0x1a2415f83b71e35) (w 0xede0ca8b2710c2 0x62a2f0c5e1109d 0xc9c1be424f849e 0x6c04845e384fa))) (q (q (w 0x286a00ac01f002a 0x6b40e5401b82da 0x3ce0798bcc803f 0x17ae10684431c71) (w 0x7c4304871f0d19 0xafc71c818d0326 0x7c6437839d0d62 0x242011c0ed0045)) (q (w 0x215a076c7a11232 0x107c32985ed86f2 0x1dc61781fc8bdf 0x56405d812a8be3) (w 0x286c1aa809302b6 0x1c8c03f82ad0b06 0x1dbc2bd840704ee 0xd242ae8b790ab6)))) (q (q (q (w 0x194c44488c11172 0x5a427c84130ae2 0x1f8444440938bde 0xe8a049c0930ca6) (w 0x194c3eb40bb87b2 0xefa049c0070126 0x1a403b83fd079a 0x13a422e85e68257)) (q (w 0x7441cc894b0d3e 0x5661f186a50212 0x12a408180d90199 0x21c11380850982) (w 0x4c405780b1012e 0x59c1bc8857055a 0x15ec231827700fe 0x1f5c00a88b90aba))) (q (q (w 0x24c00b80070ca6 0x2c415685ec8127 0x9dc03f808902ce 0x22e42ae857b08c6) (w 0x24c00386530fae 0x14ac5d380768127 0x15ca04bc47d03a2 0x2e6c1bd40af8dea)) (q (w 0x4c63ae8c0b1cca 0x1a2440283d91cd1 0x12dc11582db0d0a 0xc8c794837d000a) (w 0x1e3c20385790262 0x2d342bd84650eba 0x117c0dd41318ede 0x144c03a852b02b7))))))))) (q (q (q (q (q (q (q (q (w 0x1fc14280d90982 0x1d600a82b102ce 0xac40588085010e 0x8ae3d1807f02ce) (w 0x4740a08ea70b05 0x2ecc042808713ba 0x5a405787b900fe 0x118c115837d802a)) (q (w 0xec447c422b8af6 0x276c30487cf06aa 0x1bd41a48cc11216 0x8ac3e187990fb2) (w 0x119428a84510262 0x2f142bd857908ea 0x1c049865b0aba 0x8ae44283788263))) (q (q (w 0x4242c181410239 0x2bc44588c706aa 0xac4058822b1092 0x11d43d4807f02ce) (w 0x1f242ae857b08c6 0x24e04980070262 0x276a098c85b0455 0x13020a0c6f50692)) (q (w 0x1fc111828501b2 0x394142422b802a 0xbdc16680770122 0x1ec21d1c6a909f6) (w 0x8ae0e881cf0456 0x3944d280490981 0xefe00a80cf01b2 0x213a22ec1630125)))) (q (q (q (w 0x2dcc23c88510b16 0x4243548bc510ae 0x17c2260c6ef0d6a 0x299c5c5822b174e) (w 0x3a9c11482a1068a 0x14542b881610982 0x1bc464f851d0a2e 0xe8c1aa86ef0d6a)) (q (w 0x542ba815d0212 0x8ae22e80070126 0x1e8c523822300e9 0x5740b081090746) (w 0x3a9c33780a680eb 0xe8c53b837d0f72 0x1d405781610212 0x117400a851f02ba))) (q (q (w 0xa4a053c22b0126 0x8ae13b885700fe 0x1d4157883906f9 0x118c23a84730456) (w 0x17941df855d0aee 0x29c52c815d0996 0x235203ac45d0126 0x29e3e1800d0b06)) (q (w 0x1f0c28f87d90692 0xd2447287d88457 0x8ac053c0a70636 0x24c22e80750f86) (w 0x2ef40c6842e80eb 0x22045b281f70f52 0x321c1a1859102c2 0xd244448ab50542))))) (q (q (q (q (w 0x58c4248c731d4e 0x327c378888b0c76 0x15c428a8575118e 0x1aa442d888502ba) (w 0x541aa8b450212 0x1ea423184588457 0xa842ae81610aee 0x8ac0b188491d4e)) (q (w 0x540ae81090746 0x1d603a80930f92 0x101c25c84d50979 0x10741e8806d12ee) (w 0xf1c5af83f907fe 0x2bfc0ed40938756 0xbe41b38387010e 0x76e34f8ef919da))) (q (q (w 0x1794115c00706f1 0x24a149c4cb04ef 0x24e2e185c1008a 0xc142a885170a05) (w 0x1d8c4bb86b517ee 0xffc1d683b30c42 0x167c63e85d103c6 0x329472886090126)) (q (w 0x16b431e88b31b4a 0x24e23985a9000e 0x16cc0c680cf13dd 0xeac1e38549130e) (w 0x88c0ed81e38482 0xd2408481670536 0x1f440edc0150d52 0x1d0c04987b110a2)))) (q (q (q (w 0x24e26585e500ea 0x1f5c0ed834b0f6d 0x1d415c809310ae 0xa6c3dc40938526) (w 0x18f42398743048e 0x24c37d88b71182 0x1f8400a80750ae2 0x15745b94093800e)) (q (w 0xbfc67d41db8212 0x379c0ed87ce848f 0x4240b48a2683b7 0x1f443808abd019e) (w 0x229c1c183b10956 0x22ba0edc57103b6 0xc163f088b71bce 0x76c45a8de71159))) (q (q (w 0x1d40038093060a 0x76e0848d8a8127 0xf0a182caf71949 0x24343978281031e) (w 0x147418286430c2a 0x15dc25a85150a2e 0xa06239855d16f2 0x10644a643058692)) (q (w 0xf4c2da4367857a 0xb6c0c78739121a 0x147401881d506ce 0x12d418d833d0a2e) (w 0x15745bc82810aee 0x11cc2e584cb0bca 0x1d40038109002a 0x168c3e140318126)))))) (q (q (q (q (q (w 0x1c018830500ea 0x24c2e584cb0bca 0xde442c403180ea 0x11cc06a87b90536) (w 0xc437d87e1002a 0x179403a80070ae2 0x9340f440d58996 0x634034878d03da)) (q (w 0x92422b86f114b2 0x21c1aa8515137e 0x8a43178c87054e 0x5a4764858d193e) (w 0x34fc42b87b70692 0x172c2ae85a316f2 0x33aa126c109002a 0x1f5a140c4bb0922))) (q (q (w 0x2302126c075049a 0x1c06a824d0fc2 0x24e04984cb0bca 0x13543408a5f0fd1) (w 0x654255898b03e6 0xc43f088af161e 0x179403a800708e6 0x14ba018c0930996)) (q (w 0x16dc5af8861046a 0x6541d881f3177a 0x1c01888ad030e 0x26da018c09300ea) (w 0x17941bc409380d2 0x8f401e825e81ab 0x1b8c0a68697007e 0x61e0fd8c12807b)))) (q (q (q (w 0xfc19e8a010299 0x17a47038c0510f6 0x8d600a86290b4a 0x188c11a87e71c0d) (w 0x1ee211ac3131382 0x8f600a87a318e6 0x63c12f839b1219 0x6da126c015031a)) (q (w 0xcbc2eb825f0452 0x93612682e30636 0x2cdc12fc18f065d 0x135412683ab13de) (w 0x147c28a87e90e9e 0x29f2126c51d0a2e 0xc1662d864707a2 0x2432126c6230499))) (q (q (w 0x33b2197ca670716 0x8f41268859126e 0x15ec26a815d11fa 0x9363f4851f0cb6) (w 0xdf63d181690479 0xe1e03581c103d1 0x2e344f783f703d9 0x63c1268387000a)) (q (w 0x2de469f832f0452 0x147428b8de70aba 0x132c2f280070fd2 0xa4c08486a90062) (w 0xe1a126c075060a 0x1d84197845b031e 0x1acc70c8b44865f 0x15e4236832f092a))))) (q (q (q (q (w 0xcbe2ae8b790aee 0xf341ec818709d1 0xc14126832e830f 0x132c2f28075000e) (w 0xb7412f82de849b 0x7ac0c78b9c84bf 0xfec02a8ec503d2 0x97c25b800500d6)) (q (w 0x157440286850d6a 0x1d743a787450f1e 0x196c26585e50fd2 0x97e28e85170a3e) (w 0x5411a8c0310a1 0x8dc06c814c85bf 0x21ec1a28223010e 0x22dc2d285e91d92))) (q (q (w 0x5408482df10b2 0x16541188860846f 0x145c28f83b10956 0x8dc0b0823c8463) (w 0x15ec0ae823111fa 0x147c12f855908ca 0x179403a80070a2a 0xa4c018865b0996)) (q (w 0x9ac33c4237849a 0x3b2443d86270b26 0x22dc15985a50bd2 0xdf447e82df10b2) (w 0x15e4231847502ba 0x243c2ae842b0aee 0x424149824d046e 0x132c2f28075000e)))) (q (q (q (w 0x8de00a80310cb6 0x1f643e78bc30f85 0x147c11880d5047b 0x35632d85e50a2a) (w 0x1f0c3cc800d0281 0x15dc23a82318fb2 0x243c115855d0856 0x1d4003823701aa)) (q (w 0xc432d84cb0bca 0xfbc59383ca8063 0x16345b9888281ab 0x1f243d4815d0212) (w 0x8de2ae8cc318ea 0x93632282751b49 0x212411bc355046d 0x3c4c67d425f8062))) (q (q (w 0x1ac036886503ca 0x10a455e8ca90cd2 0x2d141a18b65084a 0x1c35f834904be) (w 0x11cc1498849110a 0x79603a8031049a 0xea412fcb031219 0x20bc2908519073a)) (q (w 0x221400381e51116 0x79603a8031049a 0x21241a482371111 0x76c3e442378062) (w 0x3b1455e87a900d2 0x2d141a18b6483b7 0x221400386bf046e 0x79406781db084a))))))) (q (q (q (q (q (q (w 0x1d401882931112 0x15745bc825e846f 0x8dc44585190322 0x79406781db084a) (w 0x1c4448473049a 0x646018888500ea 0xf3467d8b0905fd 0xb6c0de827304fe)) (q (w 0x1a240f481ed07fa 0x16c403784751106 0x5040ca87a9176a 0x3a9c30488e71dfe) (w 0x18ac66086f50692 0x196c42488850d7e 0x94c0154141802a 0x18041828d3f052a))) (q (q (w 0x306c396874108ca 0x1cec10a890d0eaa 0x22141b1839d105e 0x1464290865b142a) (w 0xb4416680908057 0x4240b482f70446 0x157469f87c90f52 0xeec52f41db8d52)) (q (w 0x1e140c984430eaa 0xc843f5886f164e 0x1ab410682bf1c72 0x76a0f2c5190a42) (w 0x33c018884906aa 0x504445802b142a 0x1d400382930322 0xae28a80310d52)))) (q (q (q (w 0x1f4204bc015012d 0x6b4004414181d2 0x11fc24280168013 0x1bcc09f840a8323) (w 0x105a09fc9ab101e 0x76e277816b0212 0x133c11d830f002d 0x5d4280420d8de6)) (q (w 0x8ee49c87c8846f 0x13f20c1c3290305 0xcd405881c90cde 0xa6c784808500f6) (w 0x1ee00a82af02da 0x2c62b4856b04b1 0xf8c04889d70191 0x62443d8ba70bbe))) (q (q (w 0x11dc35485a503a2 0x5b63228bc08193 0x162a129c0151529 0x1be418542598d4a) (w 0x14cc00b425f89de 0xca439c42758a8a 0xeb4221427f8642 0x12ec25f86c5092a)) (q (w 0x89e00a82268527 0x26f214ac0150679 0x5419a42df802a 0xc2e00a8aa885ff) (w 0x24a2187c0151059 0x54612432f802a 0xcf600a8c72866b 0x3a9a1a1c015181d))))) (q (q (q (q (w 0x5470e437d802a 0xea600a86bc8737 0x3b221d9c0151805 0x5440c43bb802a) (w 0xf0e00a83d6877f 0x141a14dc0150535 0x5414e43c7802a 0xf4600a89c8853b)) (q (w 0x253a1ebc0151c91 0x5450f43f7802a 0x105e00a845487ff 0xe4218cc0150631) (w 0x542114391802a 0x2d600a80b48833 0x81a031c01500c5 0x541e04207802a))) (q (q (w 0x5600a85528783 0x15c056826b1141 0xe541be8243048a 0x1be424481790616) (w 0x1be40b8840a82f3 0x4fc37982c2848b 0x37403b426b8a82 0x48c02081fc8617)) (q (w 0x10603b899d07d2 0xaf615e844d1299 0x49409080d900ed 0x2034254841681b3) (w 0x102e2778d14872b 0xcf220ec2d903e5 0x8bc0f5433d82d2 0xb2417c4423837e)))) (q (q (q (w 0x10cc71442c999da 0x189c0d381cb0b92 0x18a0d3c217054a 0x5fc2ef82170caa) (w 0x169423b86a703a2 0x1464290883080c7 0x177a10bc6ad0aaa 0xa962d281d108ee)) (q (w 0x74423e8d9f0311 0xacc1c641898d4e 0x75446c88ee884b 0x1b1a0eac2ff0ca2) (w 0x10ae35688e513da 0x31c13384130035 0x21c08e8311044e 0x5a403f82ad0b06))) (q (q (w 0x20c5a485bc8037 0x4746da808d010e 0xe32046c14d0776 0xacc063c08706fa) (w 0xbe4102826884cf 0x816353847d03a2 0x22011c0dd0045 0x40403b400988be)) (q (w 0x40606c89ff01bb 0x111a217c4f102d6 0x15c04c4433879a 0x267c11c80871412) (w 0x5e202bc14d028e 0x105c26140998566 0x104c00584191222 0x2a4427884af02d6)))))) (q (q (q (q (q (w 0x1fc4ff414781d2 0xc643e1417982ea 0x104e22988688473 0x1d720cbc19712f1) (w 0x1cec29085191b7a 0x1ab41908b910c16 0x11361168eec8833 0x115632185590dd5)) (q (w 0x18a22cc6a70549 0x10d437d40638192 0x1e8477487990536 0x7bc10987cb00ea) (w 0x1f343eb87c3001a 0x1c3e8837903a2 0x782064c7cd0fa6 0x18f43e98ee916f2))) (q (q (w 0x11cc064825d06f2 0x1c3eb87d30f9a 0x84e01888888193 0x163222ec0310f91) (w 0x1e6421a83490f42 0x58c3e18ee9001a 0x1f2c22e865302ba 0x1f5c3e687d90a52)) (q (w 0x25fc6ea44358fa2 0x11542ae8b79014a 0x1c21a86ad062e 0x1f3412684730fa6) (w 0x133221ac7d70192 0x157452280a50d66 0x329418287d3000e 0x1f2c22e84af0c7a)))) (q (q (q (w 0x1f343eb843500a6 0x306c0f8873a88ab 0xfb42108e4b0f9e 0x1f2c22e84af08aa) (w 0x18f402982b91ca2 0x93421a85cb0b5a 0x1f5c3e987cd08e6 0x1d6a029c0c9000e)) (q (w 0x22da064c9f90362 0x32242c441b1924e 0xec42541f19356 0xfb60a88308849b) (w 0xc8415f8b7706c2 0x29c417144218d5a 0xa644454435971a 0x173c18185d08533))) (q (q (w 0x936126889888ab 0x175221ac44d0869 0x21a20e0c3d90382 0x18f421a4247848e) (w 0x7c627581f0886b 0x1f2428a84eb1965 0x1f3c2cc87a11722 0x74403181ef10e6)) (q (w 0x1f2c29687d7006a 0x1f5a031c0530fa2 0x18e03181ef817a 0xe9634186b30749) (w 0x18ec1af83a70dd9 0x1f4c0038571054a 0x1f640f887c90d4a 0x14c3e880630f86))))) (q (q (q (q (w 0x12fc0148e52874f 0x26141d88b2b092a 0x1c2b883a70f9e 0x7c43e487d70fa6) (w 0xa602987d10fb2 0x243423783ad07f1 0x1bb437886b30ace 0x92c702835f09fe)) (q (w 0x111c0bf863b079a 0x1c2d28477054a 0x74435287d70fa6 0x18c3e181f10f92) (w 0x1902152c0530fa2 0x159c064846f0cc2 0x11e2064c2790ac2 0xd7c5bb86ef0d66))) (q (q (w 0xdd4107841c874f 0xd7c27f83a70192 0x34415287cf0762 0x1f640f887c90052) (w 0x1f4c00380530ae2 0x1f5c03187c30fa2 0x1f0c003848d0f96 0x10cc1da402980c6)) (q (w 0xd6433e87cf0c22 0x1ab45c3895f08a6 0x1f443e9800702ae 0x14a43ec83250fae) (w 0xa603187c30052 0x328c68d83c3104d 0x1a0c72b40638d52 0x3ad41d288da8193)))) (q (q (q (w 0x1f4c003857106be 0xa963eb852d0f86 0xc0c3878eab04b9 0x137c2b0856700aa) (w 0xd7c75a84ff085a 0x1f2415280d101a6 0x1f4c00387cf00c6 0x14b43e18e050fb2)) (q (w 0xa43e5863d00a6 0xfdc3e442a58fae 0x1aac34186090972 0x35cc28883f1041e) (w 0x92c12e822f071e 0x31ec2d08a7308aa 0x1f643e18e05054a 0x1c02985710a5a))) (q (q (w 0xa43eb863d0fa6 0x397c18b8832845f 0x392c3568c31054b 0x18f43e98007045e) (w 0xa2117c0290fae 0x2432014c22f110e 0x15842b3820f050e 0x12ea107c38f0dde)) (q (w 0x1a0c3598d4307ca 0x1c2b8820f0d56 0x25c42a084ff0fa6 0x38d418e87d90516) (w 0x1f0c3eb802906be 0xda2117c0530a5a 0x1e7438a83110496 0x214043804d0f42)))))))) (q (q (q (q (q (q (w 0x5340a481ed03ce 0xc7411780cf05b2 0x5743cc85410636 0x25c466784ff1c6a) (w 0xa2c0f887c906be 0x14c29687d90f86 0x1f4401487d30fae 0x2c465980b6809b)) (q (w 0x100c52587cf089e 0x1a943eb84eb0942 0x5b45ad890c810b 0x1cf40c088f50c86) (w 0xafc1f940b1873a 0x1ab446384990ace 0x20cc0b688f4816f 0x181425980b706c2))) (q (q (w 0x1ab418b88e512be 0xf4c4e6868c816f 0x9fc16a838102f6 0xe3c05880b70642) (w 0x165c14886ad062e 0x13404287c90163 0x1f5c00380530f96 0x7bc3e880290fa6)) (q (w 0x10b40df873c809b 0x3ad41af818109fe 0x18f46908e0508de 0xa43e987d7000e) (w 0x14c29687c3009a 0x14e00184b08053 0x18f461882a51c95 0x1f5c042c0070d5a)))) (q (q (q (w 0xa6014804d0fa6 0x13644e80751121 0x2de43f807510f9 0x5ee3d680750f55) (w 0xdc43d869f0811 0x11f415784fd03fe 0x4fc014403783a2 0x1bcc18982c283df)) (q (w 0x8be2b4801683e3 0xf9a13fc28f1139 0x222a143c5f90bfa 0x18644af428f8062) (w 0x398c0f542918652 0x227a152c6ad172e 0x163a161c5fb1b2a 0x15a16ace3913da))) (q (q (w 0x23ea189c0170112 0xb521c7c64906c6 0xc845bb86af0ace 0xe7612287cc85ab) (w 0x1f4401480370f85 0x1f4c11540378f96 0x2cdc4a185ae874b 0x1f3c4c283b10d0e)) (q (w 0x840f787c903e2 0x11f40e8859d0de6 0xe943e641ef8052 0x12320f7c1ef076b) (w 0x7bc3ec43d3800e 0x1f2c01b87d107a6 0x19c29883a883df 0x26ac1bc87cc80cf))))) (q (q (q (q (w 0x33c3e587d3000e 0xe6a0f7c03703de 0x15043e783b1039a 0x1d43e681f10de6) (w 0x1a9401481ef0f92 0x1f620e6c7cb0fa2 0xdc00381cd091a 0x6246ed88d8806f)) (q (w 0x74400680ff1206 0x132c3e182af08fa 0x62601b80290fa2 0xdc0c485290bb5) (w 0x1bd40068e3c806f 0xa43e182af0fb2 0x73612280288313 0x23d40c5809b014d))) (q (q (w 0x2de450a855d06c6 0xdc3e187d3000e 0x6243e180290296 0xa409f83b4814f) (w 0xdda0f7c7d90297 0x39945e3830902a2 0xf6422d870d0e72 0x1a2c34180b907f2)) (q (w 0x1e6c2148b370496 0x8cc18d8295081e 0x35f43048a170dca 0x16842ff820b0762) (w 0x1bcc13585410f9e 0x7bc3e480750f9a 0x1c014865b0fb2 0xdc05387cb0fa6)))) (q (q (q (w 0x24342ba8bd28173 0x1ab462d85191816 0xd7c16a874682a3 0x10a43e98007095e) (w 0x1ab4626832511ca 0x35f45db823283df 0x3b6c22085a10762 0x5440f787c90c0a)) (q (w 0xc944728c4d0852 0x29c05c835d0d5a 0x1f4c00380290cb6 0xb3467640a7806e) (w 0x15ba05cc6a90216 0xe40c241f18b42 0x1f3c22f81ad0396 0x13ec05c809103e2))) (q (q (w 0xabc0c48329001a 0x1f2c01b80290f86 0x174a01cc0a70452 0x52c01c4185939e) (w 0xec4741414b8f96 0x1f3413587cf0332 0xa40a587c900ea 0x52e01b80a70f96)) (q (w 0x52c3ec86ad0889 0x158a01cc0a70072 0x1f4c00380a7865a 0xe400184b107aa) (w 0x28e44b34037806e 0x374421540398d5a 0x52e1928003065a 0x17a43118c0500cd)))))) (q (q (q (w 0xf72033c2cf0b4a 0x218417183ab019e 0x1bd403387cf032a 0x19e01b845d0052) (w 0x14b43e6834b0461 0xce20c4c0290f86 0x27043118e070042 0x1bcc16785a50bd2)) (q (w 0x14e463689aa8333 0x6643e783830f92 0x66601b80290de6 0x6263ec8189076a) (w 0x23d41d58a5f0f19 0x28542ae824106c6 0x17a413a80f316f2 0xa432d82cf0b4a))) (q (q (w 0x1f440c4845d0d5a 0xa9438340f3806e 0x3cec06b806b0e2e 0xb8c43082c1005e) (w 0xbe0ca886f05b6 0x1ab45cb8e631335 0xe5c69f8ba081af 0x35c10a872d0aba)) (w 0x3cc3e7819510de 0xdc3e980290cb6 0x79c7d10312 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14647174213370261184553),(1,712789),(2,15089819494550180372486),(3,67),(4,72846230033291969760895016),(5,990911778010693765),(6,12953575576),(7,16980287575),(10,869291496784101529),(11,14631420108),(13,39881383611200374558147644641512628264),(14,119860593524871),(15,8560320671282050932776),(16,139103322218702),(17,117108257235078),(19,360325357074817042),(20,16107372597),(21,968390474627522613),(22,5132036479801309560133410617729057),(23,309517050082185494644845281321),(24,968390474627457077),(26,12819038333),(27,10200981544),(28,4612122915424696705069),(29,16980385985),(30,42041622582407463009852172294735437865),(31,14228693133),(32,179610424033883472845050755049269296054615488198737960),(33,15504023604),(35,7231862348606625349765),(37,1153060607123529837),(38,69521499724005401292087336),(39,117661972430864),(40,1324114921604702248),(41,10201563223),(43,41875144512382976470661920173086310453),(44,12751806599),(47,963849491604750369),(48,68725986828341),(49,1139536614907371733),(50,30830043577577798159613956),(51,626467483277454393926379601973),(56,6241755206),(58,968390474627194920),(59,84122438541352),(60,4362502177),(61,72845898158546673212629032),(62,84121834528808),(63,84122371432488),(64,120409476784302),(65,648593671881523241),(66,563012082942664757),(70,42041521148068362909510988687584952361),(71,123708816695429),(72,9798992004),(73,91818415169572),(75,1085494518218956840),(76,132506252222609),(77,309518561313305554164122075180),(78,117107988676660),(80,55531041775623),(82,62128917299292),(83,37782843036619383207641128),(84,563017030543646797),(85,7674638250120938897544),(87,1139543209829146664),(88,309519165886918339521057038377),(90,8302025743848870977588),(91,8265096155427519242280),(92,118210453405843),(93,32040334703977153670840324),(94,7584014389),(97,62129319714833),(98,1013427578131193942),(99,7121289985949594427533),(100,2515323356142547736137610650206228),(101,76473450434696397474938945),(102,945858736152543379),(106,20771459333908819869865572055300554793),(107,563005482315669545),(108,972865490711134248),(109,84122639949876),(110,84122774085672),(111,10000425012),(112,125906698272808),(113,117107988783156),(115,10268876852),(117,84122639835188),(118,9076879066385920082052),(119,117108257234996),(120,10000310324),(121,64985371073905218445287468),(122,14295408692),(123,117107988668468),(124,8389402709),(126,123155570753623),(127,1085494515601571880),(128,972894628239056936),(130,1013427027099983912),(135,563008234047840322),(137,8117526740525082402895),(141,8486470636347233214504),(147,105007723020320),(149,8191322726768759668776),(150,1031443076219510932),(151,120406590783635),(152,116554742792257),(154,138548733771828),(155,68726591070293),(157,4612140928722553610276),(158,53332488675408),(159,1139543211977138389),(160,126458132602982),(161,132506252222616),(163,8302025742199200882833),(165,309517050156026528979491495989),(168,20771337624602265566537622682125844524),(169,8388878359),(170,963876433397809238),(171,4612145421877625995317),(172,1040449725315358760),(173,72846377589229610902921256),(178,1031441972680376372),(182,2535581008456939921866618655162412),(183,1139543211976564831),(188,8302007727797067456552),(189,67707667966472115531874320),(190,4612194985665668923458),(191,74357793388417197140197542),(192,1837526928459399234),(193,562979093499682836),(194,119989688067420179673530372),(195,2743293865887137450399032222002529951497642002),(196,1040449721624133685),(197,309517049934530476161894809632),(200,123709689569425),(203,17614360282432820491487934760056315922),(204,9335092956520443478069),(205,1139537705760907317),(206,7969961830873352577159),(207,37783101304556011257348161),(208,68726725025851),(209,95118829191208),(210,95118829854760),(211,72846340956985431613087784),(212,90718635196456),(213,125905154768936),(215,11610923060),(216,126458199507046),(217,9298023809294114586677),(218,125905155432500),(219,774709854475821097),(220,1026915284114505769),(221,1026915284114505781),(224,60480052076551),(225,972861642219069573),(226,1324083581899038726),(227,1324114368627269638),(228,11745419304),(230,8302003224200124497973),(231,11208286248),(232,15503515688),(234,1085495069048840381),(235,626470203840285503489622409364),(237,15101255833),(238,66498963705999737238945927),(240,2292184664060767528668248936874000),(241,2821360087704362187155406328392908793725755433),(242,2535578528345141326566107820498985),(247,527408400528867294985593462828),(248,563006585048571949),(249,55531511914532),(250,4612194980714175127593),(251,9076847507100983697448),(252,62128917241921),(253,32039855016569794759639046),(254,792724804889280552),(255,1044931881714614312),(256,8855234388183684874281),(257,1044926384022028328),(258,1085494514058182696),(259,8855468597905705697332),(262,76473450434700800018809047),(263,1382812278881451666335488093253134697565093908),(264,90170222338100),(265,8855405545856218964021),(266,1769972931565568044),(267,20771479608897131363992418155317641260),(269,62127776178221),(270,8892199935569643872264),(272,414377898183827461),(273,84122707042437),(274,90716622331989),(275,12483674284),(277,7114334273),(279,1013432526134952140),(280,1085451081402023952),(282,626470506182461405086941970585),(283,8302007694811517296680),(284,123709353885760),(285,1135023664531251293),(286,8892321519017231417408),(287,1107991071718268980),(291,168798333027826365888117643663586082586630),(294,1013427572224737344),(295,2535563673063673683242837822767136),(296,7969957294285490626646),(297,16175079617),(300,1040457422433624104),(301,97318524338216),(302,62129319837743),(303,1085491219684401305),(304,9076834030386760695849),(305,8322211907),(306,9445818463007429484711),(307,8892199941620918001805),(308,9076843010648181899304),(310,35738154827823),(315,6510264385),(317,463909248888594464),(319,126452159529056),(320,609131789255698564513322934292),(321,135249997758516),(322,968361891083747464),(323,125351506649129),(327,9298127403626053509173),(328,68726255165485),(329,20771662165439751357913012604575776788),(331,563017030140936269),(332,1013426472713093184),(333,17181450385),(334,1139543212245393585),(335,8322375767),(336,106114751766568),(337,118206560108584),(338,68722631188488),(341,1108003717578432564),(342,106114751537192),(343,132504104607784),(344,132503030603816),(346,72543518913499502723891346),(347,53332153065480),(348,131957033582633),(349,1360497921723630225098650810869934575212412972),(350,135249997316147),(353,123153691795543),(354,1466420),(355,122607560253492),(356,74357424277866195322978345),(359,1085494519158989007),(360,7932820611758059298951),(363,152464114680003253823547980636583344226320),(367,12685000756),(368,563003285440045109),(370,82470956228678),(371,103366039601204),(372,135252682129460),(373,4612100384781706362926),(374,103365100077108),(376,81922609545268),(377,12752044182),(381,139100906020916),(383,12953559214),(384,127003861770292),(385,32039153918680209994088487),(386,6913007695),(387,972895727750684819),(389,959350843269783592),(390,3099237663514006986758),(391,77380587633869974691758132),(393,41875144537142382235932288834870583349),(394,9298267022916855414939),(395,563017031214342189),(396,15101239449),(405,84120961548340),(406,68726389661775),(407,117109935161396),(408,463926291318824992),(409,309518863655463425418335862844),(410,132504104681649),(411,1130522268155822230),(413,16980090932),(414,139104395731097),(415,2535563673064706714421764238442528),(416,12953559092),(417,1139540462862188716),(421,794641),(422,8302034751048126169233),(423,16979755060),(425,12617809972),(427,170161456337580558466008478801594526564384),(429,138552828133500),(430,68726389481519),(434,972895727750684804),(435,968365189416861747),(438,105561438289972),(439,4612172462716843630633),(440,950343644082241588),(444,58280626372673),(446,12953575596),(447,3726634162240425992233),(448,14647097636781151133702),(450,72544072572557683256926340),(451,56627600588807),(452,37480722248666069948809260),(453,7382745135),(455,8389451823),(456,1153027620230922390),(458,4990042280206309279019211041177745),(460,118209446723737),(461,1153060609002799278),(462,8892299034558830149728),(463,62129319927895),(464,2535563674878353806357027938058284),(465,7932955723595506696232),(466,10201342017),(467,279806489139381417788307939381),(473,1139543209829146769),(475,2515296119950120219758071837474857),(476,14228324439),(477,127006546428054),(478,959350842195345448),(479,66498890031595290337804420),(480,9445746381771072995502),(481,118210721669252),(482,125358554316997),(483,125907034955828),(484,125358017388676),(485,33853944789819433645621292),(488,12819341489),(489,68726322372661),(491,1107994921686679684),(493,5903588663065930276905),(495,130299040931876),(496,12027736550504854511622),(501,1135024761089998908),(502,36875742658876360848982049),(503,562979093835259945),(506,16979632180),(511,1107994920008982580),(512,8191327264454321799220),(514,125904013918248),(515,15053020595190753755202),(517,1013428127551135879),(518,72543814309098812754428037),(520,8301994206003068969000),(521,20771337532985030035273861553694343174),(522,6308732987),(523,65289779474322297157992593),(524,20771479608898340437291400435272630316),(525,71335072956957909446852756),(527,16107004001),(528,68723436593185),(529,56628003282952),(530,8892199942722308800657),(531,563017579560869933),(534,62129319690278),(535,123709353566248),(536,20605326084664611336091607932326133808),(538,508963386298834964),(539,6567730009708702474301),(541,67793163363561775000773786327532978220),(543,277332120254960645426268094510),(544,152464613262206035820603251584587484479532),(545,277331515718263861816842534956),(547,127008962560040),(548,2535578529251208416403032958664724),(550,62129789444141),(552,2535578531065224425210870703341584),(553,68723839303727),(554,272378848977474111987511558184),(555,7637744768020833730696),(556,130857387728936),(558,968390478318542901),(559,132506789388328),(560,8855513612460160712849),(563,2535563671553217339956758638018564),(564,7859236316688711581841),(565,35738087759892),(568,123314603042287727034376258),(571,128108608659496),(574,132506789404712),(579,8892253978219376681096),(581,15034138720),(583,1130522268155428926),(585,68727664648261),(589,123159664861280),(591,123709488275604),(593,10805059644),(595,125358553464919),(597,454910295165706260),(598,26391030841351),(600,83571205922900),(610,139103523487844),(611,126999901954088),(612,7969952790685863157800),(616,97868145918004),(617,562979093499682824),(618,123616096532843496311529493),(620,138551350878261),(622,120411020501145),(623,62129319755838),(624,46246024795230935064150057),(625,72544072545535535401287812),(627,62129319952454),(635,563017027993190445),(637,118210251776040),(638,8892375584755567099944),(639,508942496181952557),(642,77379554463061319026475160),(644,7121222423158285549708),(645,8389238854),(646,122608030015634),(647,117108995465268),(658,15089999660526313381934),(659,62129319952471),(662,123708011380860),(667,846760851511083048),(670,972883632652877957),(671,8523364120095532040232),(673,1031441424602669108),(677,123151745474625),(679,563003285842878544),(687,135251675496500),(702,68725986926624),(703,20771479613851611308985580402705285164),(704,9335178524913900683425),(706,8389378095),(707,9335178533710866424028),(711,68725651234869),(717,126458200227942),(723,9224480048822248685746),(725,56628070391815),(729,8117490733720175542417),(730,65965089436714193438302656806399295492),(732,76171182081789450612113457),(733,84122774044758),(735,309519165886895822623103049767),(738,4612194960923569815593),(747,990895282383364229),(748,1108003718585065524),(750,2535603291679657116643798167175212),(752,125351036977204),(753,562985690569449504),(754,876630),(757,2535578529251724983796537707946037),(768,8389255239),(769,63475689939775532546818195),(770,68725584339004),(782,13429734148748914294828),(799,508963389520404559),(806,13503521126143398363182),(824,563017030409134125),(825,279807395833728110513388732462),(831,309517049787010546424902369284),(839,1010196854899879905402200621122),(841,7969961819325326213252),(875,972895727750684807),(878,123709488275508),(898,1044962118283829335),(902,1823994134176776196),(903,1842008532686258180),(904,12953264180),(906,32040297616812779986280454),(909,972895730300928153),(912,968378385436033159),(921,3350823),(924,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(927,8117414157132810461236),(929,125901665017873),(932,1139543212715319489),(934,14610379787920225026092),(936,1013428127551504537),(942,14942340130748496445506),(943,118207835963539),(944,14610298737421724516418),(950,963854438668697652),(953,56629412298759),(954,8855509139100794634438),(955,562979093499682854),(964,122603130642494),(966,33854018585804027250196524),(968,53332153065504),(971,83572682702980),(978,1040455223410811033),(979,1008886589873487968),(985,1080982120820670516),(986,1013431426019229760),(989,9445818456959444689089),(992,20771459326486016259859031747656491028),(1005,68725181653069),(1007,6912925761),(1008,68725986992194),(1009,117661972824128),(1014,463926291520200745),(1015,1139543212245655604),(1019,32039855025575894637199399),(1028,76473450434699700238286993),(1033,14295769140),(1047,68723033874452),(1049,3911137627376896696364),(1050,1135024766794563636),(1052,7121235933955623731292),(1053,139103255052384),(1054,14905446628855503986720),(1059,864775251229179968),(1076,2150098844208105591415721020260358),(1077,68010194893611054184792209),(1078,139101174267956),(1079,68723436593188),(1081,14161526950),(1085,1044962122311327879),(1121,66498890031566697129222185),(1123,8389378110),(1124,9335178533710396661980),(1131,127558852403350),(1133,67077793439806),(1135,8117549265121833009292),(1137,60480052248614),(1138,8389361724),(1143,127006546477231),(1146,8389509214),(1149,8389509182),(1153,127006345150630),(1156,563017027187785773),(1158,262470492037476332793191841836),(1159,454914145603985449),(1160,123709555384467),(1161,302091223272141173928258707500),(1165,1008885488952279121),(1169,139098422558772),(1171,139103657705574),(1173,562985691106377760),(1178,4362567697),(1181,7969714099905478402161),(1183,88520954478656),(1184,968358592548855860),(1189,14161330326),(1190,6308741171),(1192,123709890871429),(1196,118208641286196),(1199,8389492796),(1201,972865490711019653),(1208,4362469408),(1210,83572547723273),(1211,32039670540121858879045636),(1212,2150190453584585897409895756611588),(1220,13825794191),(1221,454917442998018089),(1222,120411020501140),(1224,9335065929424986906676),(1226,16979746868),(1229,454892702644117542),(1233,8389492828),(1234,3911124121526621863942),(1238,1026926273861558336),(1239,4362412049),(1242,414377898519330836),(1245,55531042029576),(1247,139104328851662),(1250,84122639843412),(1256,20771479608898339994623588610886451244),(1258,9297848144166682435708),(1260,1153045214162165905),(1261,9445818439365111021713),(1266,68725651431484),(1272,103366039478324),(1273,125904350126132),(1274,6913007703),(1277,563003285842878496),(1279,972894628239057032),(1281,563017031214735452),(1282,454892702174330888),(1285,33854018585813373099032620),(1289,4362567712),(1290,8389402686),(1297,66498779058364432614293574),(1298,122060220833945),(1300,35738154770449),(1304,68010194893611054185111712),(1305,508963389251788841),(1310,972869339471618183),(1312,495452589698629654),(1313,50583239565331),(1314,67077793439838),(1315,12886466733),(1316,53331011706888),(1319,118761685827731),(1320,55531041751060),(1323,117110606078004),(1325,68725987008559),(1326,35737282355232),(1332,68726725288027),(1335,4362567728),(1338,562985691106353184),(1340,62129655570480),(1347,16979796020),(1352,123709353918617),(1353,83572884029492),(1355,972865490711134341),(1356,139099228020788),(1359,127006345150639),(1360,56631157776406),(1368,54432000286740),(1369,8389255176),(1370,1080990368634101844),(1371,8389320766),(1375,84122774184022),(1381,8892371100950437871782),(1383,67625804152854),(1386,127005539614855),(1387,139100167544884),(1388,8265105173622024585281),(1397,1080943079768596521),(1400,56631627399206),(1402,1139540462862303355),(1404,8389320769),(1405,9298239956233342033961),(1408,8855464055267173736489),(1411,68727060684848),(1417,508942496181780497),(1422,56630687973398),(1427,454896551270432809),(1432,4612194980714644938793),(1435,382843355748802580),(1437,62126769381408),(1444,1139540462862303411),(1445,18112820773423618009964136054577758214),(1446,53332421550112),(1447,1153060607593250939),(1448,508942496047636512),(1451,563017029335531597),(1454,869299194305052825),(1458,307041169708493863709275947074),(1461,9076811514592278274198),(1465,82470956228702),(1467,770107),(1468,794683),(1473,138553766846531),(1475,68727060865084),(1479,35738288988177),(1480,68727060865116),(1483,8187682863),(1488,277330607695589446404865884176),(1491,14429765779),(1493,12818587739),(1498,59380540940324),(1502,55531578957860),(1507,6308765755),(1513,68723839295520),(1520,10134151233),(1522,2535563670948496279326200072478766),(1524,14966300734),(1538,1085495069049110703),(1548,9445872508951535780027),(1552,563012082606932016),(1560,68727060881470),(1562,508966138433806377),(1574,563017030878896181),(1576,138555311210687),(1588,62129319952422),(1594,62128917299232),(1596,508966138030718993),(1597,62129320009773),(1604,1040450275608535175),(1607,68726389743703),(1616,9482761484151062667409),(1617,1139534415213011140),(1626,1031449123063652486),(1633,62128917299217),(1634,7248584771),(1636,1040422783521898583),(1637,131957436039359),(1639,4362469393),(1640,954847243776589908),(1644,1153060608667197633),(1646,119860593524888),(1649,123159530176599),(1650,9335178527112722751676),(1651,66498889919009148279898245),(1653,9076770979996205965462),(1655,26391030702085),(1664,1139529467276443801),(1677,1139534415213011077),(1685,128108541542441),(1693,563017029805056045),(1695,6510329873),(1700,1013431976379072665),(1706,123160269398222),(1725,14832083004),(1726,55531914567716),(1738,68726859505751),(1741,1134986279256858705),(1746,62129789739056),(1752,122060287959187),(1755,67103352950413652806238343),(1758,67077793480783),(1759,5839142991),(1761,309519165997544756919495245870),(1762,123709890871443),(1768,6912958551),(1769,68725987008574),(1774,990895282853200005),(1776,454892702644117512),(1777,1031444175731146949),(1779,463926292661051433),(1786,292763115857453076),(1790,14832607357),(1794,7382507579),(1798,454892702644117521),(1803,963883583310864535),(1809,118210252030105),(1810,9076798001593164546198),(1818,508942496182009897),(1820,68726724976693),(1822,1153060605781328048),(1823,7084198304777780068393),(1829,68727060881502),(1833,307041169819187842248950251586),(1839,563017031214809165),(1847,2535563671855448907461402672087084),(1860,1008890439170834528),(1881,83572816838708),(1882,62129319952449),(1889,62126970707985),(1890,53330877685777),(1891,508960088904769553),(1900,139104060399804),(1901,302088502893881115386365616172),(1908,7584096273),(1924,8117526762517664243845),(1927,990909030104334469),(1931,12684107808),(1949,378313914779222020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690463 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc1ac85210795 0xccc62688e508a6 0x117425780f3064a 0x1f4c00380290cb6) (w 0x1f440c486ad006e 0x2b2c26d850481e7 0x5c0de84830f76 0xcd44ba808103d6)) (q (w 0x30141e0826f0566 0x16942f48171001a 0x1f4401b87cf059e 0x3cc3e680290df2) (w 0x73409d87c88103 0x62401b8081032a 0x20607987cd0fa2 0xc94079c35f0665))) (q (q (w 0xa432d80810f86 0x1f440c487d3000e 0xa431187488103 0x2ed209dc7cb08ba) (w 0x4ec3e781950096 0x14b437a87cd08ba 0x1f2c04080370052 0x5bc3cc404b8fb2)) (q (w 0xc6c1af8a290dde 0x15042c386e50d56 0x1f246f387cf0c46 0xe943e686f3027e) (w 0x1f0c01b80810052 0x12e3e587d90096 0x266a09dc1e50b1d 0xf2c343849d032e)))) (q (q (q (w 0x1d7404d89a30a06 0x23d414b814f1742 0x15740c58d3f0e76 0xc1409d838f142a) (w 0x1f4c00380290cb6 0x12c3568081006e 0xa4257839d0f96 0x377204dc7c30f96)) (q (w 0x3ec04880bf0252 0x1c8405984970a2a 0x6f44bc846705fa 0xb2c1c0819305a6) (w 0xcd42d581ed03d6 0x276c1c9897504de 0x196c2ee87390636 0x1ab43e980070052))) (q (q (w 0x2046f386a9001a 0x159c22140b3806e 0x38e45bb85230a36 0x1be41c780b30b1e) (w 0x11746f387cd02e2 0x196c3e1809b0f92 0x20401b80070052 0xaea04dc04b0f96)) (q (w 0x7bc3e48de70c0a 0x3134472842902a2 0x196c04d832506ba 0xdc3e980070052) (w 0x1f2c02586ad0102 0x7b403782308097 0xe943e18067045a 0x1f2c01481990f9a))))) (q (q (q (q (w 0x1f6401b804b031e 0x33641ef823c80cf 0x1bd43e6845d0a8e 0x1f2c01487c30a5a) (w 0x1f6401b804b031e 0x29ba033c0670fa2 0xdc025827d0646 0x191c47a406780ce)) (q (w 0x1cc40c0867f038e 0x1b1c386870f0c36 0x1ac03682c11a76 0xfbc3bb86ad0652) (w 0x824033818309a6 0xdc3e980070096 0x18040a984d68097 0x365409d833f0f1a))) (q (q (w 0xc0038a5b0aaa 0xd84000873880cf 0x1f4c55b856506c6 0xdc02580030962) (w 0x1ac03680648103 0x82426987770582 0x1c35680811212 0xdc02580030962)) (q (w 0x296c09d873a80cb 0x108c486406d8006 0x142c16b85eb00de 0x65443783a08103) (w 0x142c3ae806d0102 0xf540018dd1065a 0xe403782d680db 0x142c03681f109a6)))) (q (q (q (w 0xf540018dd1065a 0xc258806500db 0x1c3e980370096 0x22ba014c0290cb6) (w 0xe2a01bc89b0076 0x934446404b8aba 0x20614c887e80cb 0xa6204dc29f0bc9)) (q (w 0x20ec0328003001e 0x6fc1b188e28167 0x10d412340bf8c92 0x148434741298c7a) (w 0x53e2138d3a827f 0x1062062c0c51095 0x1ab418b8b3103ea 0x634304841a82a3))) (q (q (w 0x163c4378e390a2a 0x5be192841282a7 0xc5a0c1c82f0891 0x1920c4c3ef0d0a) (w 0x32e24d88990196 0x41c03b853d0121 0x3ca0c5c0d90206 0x3ce1928893000e)) (q (w 0x3cc42581050189 0xa424d88970196 0x63e04b802881e7 0x2dac271808f002d) (w 0x744084894b174e 0x1a9401484ef0f4a 0x63e079818f032b 0x1c1af815704fd)))))) (q (q (q (q (q (w 0x55c12f885082af 0x3cc014818f116a 0x227404b88a2831f 0x25e01480f3031e) (w 0x182c62683190189 0x258a079c0290d5a 0xa406c85bb00fa 0x7f407281ba832f)) (q (w 0xda403b825b023a 0xbe452382cb059a 0x394a0ccc02905e6 0x6b600381f3177a) (w 0x11c1378ccf009d 0xf140d6818d03fa 0x16ec0888115011e 0xe9c2b385610332))) (q (q (w 0x5ac0cb84f110fa 0x224c00386a703a2 0x3cc44c803b00ca 0x2244014849b111e) (w 0x1041794047812e 0x2e9c11b83990e36 0xa427781d10212 0x55c04b865b06d6)) (q (w 0x6540234041808e 0x242047c0970cb6 0x2ad408181070822 0xca432289d101b2) (w 0x257c0be8dbd0642 0x22c4277865b000e 0x22dc30586ad02ee 0x229c42880290076)))) (q (q (q (w 0x11c04b8041011e 0x2c4c0b3817a8083 0xa14091815d09da 0x332c3ba83e91d12) (w 0xbcc34f807706aa 0x4240ac8399174e 0x25c32d802903a2 0x23e020889d008e)) (q (w 0x7f41f481a50121 0x332c03b82a10eea 0x388c5d383bb0d3e 0x74408481590732) (w 0x5a401440d98052 0x23c06c884c81e7 0x196c0238041113a 0x385c46b4041812e))) (q (q (w 0x1164223817f0caa 0x11dc01486a703a2 0x63c32d88910b4a 0x62c01440478082) (w 0x11a04bc177011f 0x3660c7865b032a 0x3640ab809710a1 0x11e014804709de)) (q (w 0x11c24d82591139 0x812020c0290082 0x11e020802917c2 0x3c0238af91181) (w 0x57c1bd40478082 0xd7c13782b1009e 0x814668807d01fe 0xc26580471112))))) (q (q (q (q (w 0x27fa023c0410052 0x414423807d127e 0xa407e84f1040a 0x25c0828856812f) (w 0x13f204bc02901fa 0x11f40e8820501ba 0x11c04b88890fc6 0x10401480030996)) (q (w 0x11c05e8040808f 0x4841858124808f 0x24d43d840978052 0x3f42cd84f102f2) (w 0x132c0d883250052 0x214206cc0470082 0x11c2cd80d9020a 0xa402084cb01fa))) (q (q (w 0x42429f8122808f 0x13b464480d98046 0x172c13b804681bb 0x3fe26c822a81fb) (w 0x3f400785cb008e 0x155426340fd86d6 0x23a081c5cb008e 0x374425408f82d2)) (q (w 0x81408a84fc81bb 0x41e0e8802908fa 0x1bec63a829b00bd 0x5a40cb8107112e) (w 0x172c02385710aba 0xa407e810301ba 0x13b4047405f8d7e 0x3f408180dd00be)))) (q (q (q (w 0x1f42dd405f8052 0x37423e820509fa 0x74401480fd0206 0x53400d814880fb) (w 0x3a42a383490f56 0x225c63a815d02c2 0x15c444c855d00fa 0x40c06e85cb008e)) (q (w 0x6e02f802901fa 0x6c276819d01b1 0xa407e810301ba 0x17e1bc87e28037) (w 0x172c08183d31095 0x1f404d805e80fb 0x6c2e58047000e 0xa40b4819680bf))) (q (q (w 0x15c402f810309e6 0x1d400d85cb008e 0x6e2e580470036 0xdda02fc1010051) (w 0x2f4c53a892b049e 0x1c458804702c6 0x16ea03ec3250036 0x151c0b3811d081a)) (q (w 0x1f4428409b81d2 0x10bc014407d8036 0xa403e8c8f0936 0x366089843e80fb) (w 0xabc41c85150a32 0x3cc0a080bd116a 0x374c47a8257052e 0x6c2aa86ad000e))))))) (q (q (q (q (q (q (w 0xbcc0e482fe81bb 0x323c06e40fd96ba 0xa403e81050936 0x3763ef81b080fb) (w 0x1f442c801b00fa 0x27d424d4101801e 0x1f40d88101020a 0x9dc03ec01b0052)) (q (w 0x13c4251805e8203 0x1f41928101111a 0x145403d405f8052 0xab407e88390b76) (w 0x392c3d58355112e 0x5a42ae8d3f142a 0x212c0aa801b1122 0x17e03e802900be))) (q (q (w 0x5e444b80c30f55 0x40444680cb09e2 0x1f4448802900be 0x1fc04d407b8036) (w 0x157469f87ab0766 0x1ec425824d00ca 0xa402f807d1132 0x1ee09b888280bf)) (q (w 0x18602f80610fc5 0x1f8c44280070295 0x17c03080470006 0x1f8c00d80dc80c3) (w 0x11a030c05f00c2 0x17c00d88b100f6 0x1c1ea80a6808f 0x17c0018885008e)))) (q (q (q (w 0xc4fa8080808f 0x1841b580470362 0x1cf2023c01b00be 0x284c0c0842109ee) (w 0xc94356800706be 0x1b24291889300c3 0x1ab443e832508a6 0xfea03dc04700be)) (q (w 0x13541ec8451013e 0x20bc2038005096e 0x392c76d864714ea 0x148c28d807b11ea) (w 0x224444980070d92 0x17c356887d064a 0x126a002c0470036 0x31403dc02901f2))) (q (q (w 0x11c02f887d000a 0x1f6449822a800b 0x10c412e409f808e 0x236c181868304f2) (w 0x3ad421684df09fe 0x224c43e800706be 0x32c44b863d1c0a 0x22440148005013e)) (q (w 0x27e00d805f008e 0x225c1d98d3f009d 0x11c2053c7e30052 0x1acc02a81c50e66) (w 0x139c634804b03c2 0x29c31e8cc3148a 0x224c003855d16f2 0x1941ad801b1122))))) (q (q (q (q (w 0x1402f8047013e 0xd7c03088c6800b 0xc9462688e50852 0x23c01440478d5a) (w 0x3a41df404b800a 0x1324675811b1aaa 0x13b42508097144a 0x1aa400d857100ea)) (q (w 0x17e00280290212 0x7f41348a4702b5 0x73c27d88a300c3 0x3947448b1304de) (w 0x48c4b8835f0f5a 0x46c49f816b02ce 0x6c265819702ba 0x1401481090d52))) (q (q (w 0x117c0cc406580be 0xa1474481cf04d2 0x1401481090d52 0x73c03084fa811f) (w 0xa408486a90022 0x7241b44011800a 0x12a45d380cd05ee 0x226a030c6a9059a)) (q (w 0x2600481fd044a 0x2ea00fc45f003d 0x16846be8af105b2 0x240de801f1136) (w 0x4403087a7004a 0x45c4b8837704de 0x1794084808f02ba 0x13b443f84cb0082)))) (q (q (q (w 0xa4277884d06be 0x26002806500be 0x42403b811900c1 0x3892008c0050052) (w 0x10b41e6854d037a 0x2445182e516e6 0x13bc426835f0022 0xa408486a900ca)) (q (w 0x14265805f0082 0x226a008c04b0013 0x7f422f818d14a2 0x33c74481cf04d2) (w 0x4243548169050a 0x2bc014401f855e 0x31442d340418012 0xb34254812f034e))) (q (q (w 0xdf403b811903ee 0x1040b483a3003e 0x1d400481090d52 0xa427684ef016e) (w 0x6c00280110996 0x23ec06486ec803f 0xe8c1428355019e 0x2dc2f2800702d2)) (q (w 0x2dcc2b085670c7a 0x13400f88a30212 0x1d4004801b0996 0x1400884ef09da) (w 0x246c09540098052 0x2dcc2a6800900fe 0x13403a801f1146 0x132c00884ef09da)))))) (q (q (q (q (q (w 0x1401481090036 0xa426e856c800b 0x1aa408484a119d6 0x130a004c029144a) (w 0x2122008c0231aaa 0x2400dc03106f2 0x2626585e5000e 0x7e4d2843d0039)) (q (w 0x1eb40e1816706c9 0xa4084835f171e 0x26004884d000a 0x8e002827104d9) (w 0x13b42f280070035 0x6e00484cb0052 0x2ac40c981df0309 0xf428a89b51486))) (q (q (w 0x228c11a8623113a 0x1ce418d828b114a 0x29745098971008e 0x1eb40b385e5000e) (w 0xa4265835f171e 0x12ac44d8df508d6 0x83a020c00510fe 0x188c4518701169e)) (q (w 0x59c003803d0097 0xa41af8b8f0f5a 0x22944268df508d6 0x1443f84ab1136) (w 0x243412a84ac809b 0x125421e89770dda 0x88400b83ad0d06 0x152429a84bf0976)))) (q (q (q (w 0xdcc452804d0a2a 0x21fc003831b064a 0x21346fa846b06be 0xeb40c0404d800a) (w 0xb7459b873d129a 0x37d4020804d0046 0x142f2800708d6 0x6c426835f10fe)) (q (w 0x132c014800909da 0x28411a889a8083 0xe1c45181e9113a 0xb6414588a500d6) (w 0x284c4b880470e1a 0x17940038a5d107a 0xd7c5c787ad02ce 0x34401480050996))) (q (q (w 0x12e2026c87f01a6 0x1a0c1f081fb00e2 0x1bb42b385610302 0x1c3c12a875b0de2) (w 0x7b44bc806b0e2a 0xc741b982d903ce 0x142f280070646 0x17e06980d106be)) (q (w 0x2f1a030c06b0ee5 0xd7c15f86b507da 0x191c1d6847a80cb 0xf640e0806107fa) (w 0x8542da876b00d6 0x8d444e80650e72 0xedc45188a51136 0xdd471a804704fa))))) (q (q (q (q (w 0x34c026805f0046 0x2e3c3d681670082 0x142f2800706be 0x6c43f84cb109a) (w 0x106014800909da 0x7424080950155 0x228c31184871db2 0xda2026c26f0516)) (q (w 0xbe417b86b903a6 0x11ac0258b490dc6 0x1c024816f114a 0x14255889b1bea) (w 0x7a025c84d06be 0x12428a85490a6a 0x226c026804a803f 0x5bc452801f0956))) (q (q (w 0x3a246fa80070092 0x2e3c3d680cf0052 0x7e002884d06be 0x37d4003802310d1) (w 0xc6c00f404b800a 0x46474480490096 0x21fc02080cf022e 0x24276801b109a)) (q (w 0xa435481090bca 0x16cc00b40098996 0xa40b584ef10d6 0x87c21c83428037) (w 0x36dc286801d0432 0x6c04180190816 0x1504673814d0292 0x6c3d28dc4803f)))) (q (q (q (w 0x2e3c3dc839513aa 0x1aa45b5800506be 0x5ac2778109023e 0x7c192831b0052) (w 0x1aa45b580050636 0x5ac2778109023e 0x3714189401f8052 0x6441ca89d50f4a)) (q (w 0x179451480470f72 0x47c3548b6b0996 0xa40b584ef0212 0x14004801f0046) (w 0xedc46487ae8083 0x1afc00287a915d6 0xedc2d288ac8097 0x222416684a90d46))) (q (q (w 0xe5403988090d26 0xdd471a804b0386 0x47c1af8a29091e 0x42424f816b09de) (w 0x7c01186a90052 0x1042a086bf000a 0x13bc1b2401f8012 0x7c072800902d6)) (q (w 0x32d4351401f8052 0x36c416684a90ad6 0xbf2011c6a9149e 0x52435081330622) (w 0x17402d87b509ca 0x1aa45b580190816 0x13bc2b8893f023e 0x145414040418212)))))))) (q (q (q (q (q (q (q (w 0x24fc2778ce712a2 0x1aa400f80090ae2 0x12025c0290212 0x424277811f0106) (w 0xa94233404d8052 0x1e9416c8851070e 0x339c4a8804b0a2a 0x24fc42984ef004a)) (q (w 0xa408480090ae2 0x1400f806909a6 0x15ac3da40258636 0x2440268db10036) (w 0x2dac18d8041004a 0x127c42484ef023e 0x15c449f86a90212 0x7c42c80090052))) (q (q (w 0x1a840d98720804b 0x10446f84e50486 0x2dac00c805d00b6 0x424277811f0d52) (w 0xa40048571127e 0x1ab401286c90a2a 0x237a025c01f10b2 0x15a009c0130066)) (q (w 0x64400d886b0272 0x4c048804d0ebe 0x9436485150096 0x47c5b588590d5a) (w 0x24fc354810909de 0x2400f80290ae2 0x10400d8082804b 0x942a08013000a)))) (q (q (q (w 0x4243548b6b023e 0x242b8893f09de 0x213a00dc01f0052 0x10e434e8b270b8e) (w 0x15342728367007e 0x17402d88df003a 0x127c00c840b1b6e 0x6c1a881b70636)) (q (w 0x942a08013000a 0x4243548b6b023e 0x242b8893f09de 0x213a00cc01f0052) (w 0x27644dd86d30046 0xf3451880170106 0x6c00c8091149e 0x212401285410026))) (q (q (w 0x1408f849f00d2 0x24fc08486a916d6 0x24277801f0ae2 0x2acc21d40138052) (w 0x1bc3a182a50e7a 0xd9200cc005000e 0x24fc277801301ca 0x7c01480090ae2)) (q (w 0x2240ee8e888013 0x1b8c3d6803d0d72 0xec00287430c5a 0x5c00483490052) (w 0x1eb2009c65b137e 0xec41ed8ec30112 0x1400b80131136 0x42009c0090076))))) (q (q (q (q (w 0x1284512819d19d6 0x4608486a909da 0xecc109802b0149 0xa3c2ae8d3f0f52) (w 0xa42b880110062 0xcf4451401b8012 0xb2200ec0290012 0x78c067869f05a2)) (q (w 0x1c1a482230252 0x179408486a906d6 0x196c00282b90996 0x1eb4004802902e6) (w 0x379c0e0889b0e86 0x1444e80bf0c7a 0xdac4528081003a 0x24c2f3401f8012))) (q (q (w 0x9241f18457031a 0xa9c04384610026 0x1d0c31787ad1db2 0x196c00286a90b4a) (w 0x5a408483bb068e 0x232009c0090052 0x12ac48780cf0a2a 0x140b48013006e)) (q (w 0xeec1a3836b0102 0x2445280290212 0x2294008801d003e 0x4e004801b0052) (w 0xff4378866103d5 0xf342a681bd06aa 0x36c45d388c101da 0x20c0488099149e)))) (q (q (q (w 0x2a5c09286d700d2 0x4c0bb84ef0076 0x4243548009000a 0x328441c40138052) (w 0x5a401583910f52 0x28542ae83551a7e 0x242b880110062 0x4c35f80290212)) (q (w 0x1f0403083808037 0x6473787390926 0x2acc6f386ad000e 0x66002806f09a6) (w 0x38e42b085230885 0x134c00c8b770b1e 0xe3c003806f1566 0x39ba00cc0051bce))) (q (q (w 0x2ddc41c864707de 0xe3c00388f5057a 0x1354417401d800a 0x11442f5890d0302) (w 0x15842b380070a46 0x61c285890c803f 0x7c521814f0b1e 0x742a685670ac2)) (q (w 0x226c00c87ad0566 0x14003838f1bce 0x132c2f281090d52 0xa4004801302d2) (w 0x148c2c740199146 0x76003878d087e 0x16942f4887b1d11 0x35c034889b023a)))))) (q (q (q (q (q (w 0x159c2b0801d054a 0xe341aa88c711f6 0xeec11482a9068a 0x144518019113a) (w 0xa400481690212 0x21405840198026 0x1c008887f0032 0x179400480050052)) (q (w 0x4600d80130996 0x262400b808b0159 0x2e45d383e3054e 0x2440c88a4f04c2) (w 0x2a5c09286d70106 0x440bb84ef16d6 0x4243548009000a 0xdfc00240098052))) (q (q (w 0x34ec28c87f68023 0x1b403380390eee 0x296c3568005000e 0xfbc3458dbe8027) (w 0x43c587390c9a 0x23d42c2800700da 0x6600288c706c2 0xf541e780010ec1)) (q (w 0x29428a85211446 0xa406588968037 0x1f424d401d8012 0x212a00fc0090052) (w 0x2264014801f067a 0x2444b80238012 0xae0b9893a804b 0xa4004822b0935)))) (q (q (q (w 0x53405180c68063 0xc442583490136 0x224c3a187ab02ce 0xa407480050cb6) (w 0xce00488990a8e 0x212c0b4834903ad 0x3a42a38033003e 0x196c00488990052)) (q (w 0x96004887d004a 0x16ec20b8ccf0f55 0x2444680898d0016 0x13c40b580e91522) (w 0x21f444c85390052 0x14004824d0516 0x2e0128571003a 0x8c44b8ee90935))) (q (q (w 0x942012c0090052 0xa4004802b157e 0x225c012804f09e6 0x12bc00f87e30046) (w 0x83a011c0090016 0xc7402f802d15ea 0x25c471a84ff0636 0xa2c449800706be)) (q (w 0x15c400e8005018a 0x8c00584af0a82 0x3cea005c0091132 0x134c1608cef00d6) (w 0x60c1e580d504fa 0x23944af813b0a42 0xc94002800708a6 0x7600584af0b52))))) (q (q (q (q (w 0x223c1b78619005d 0x224c00284af003a 0x7600583250012 0x2400e82e110f9) (w 0x1ac186401d8016 0x35441784d30582 0xe3418d83eb0796 0x285414b835506c6)) (q (w 0x1ab40b486bf0aba 0x1c002800b0276 0xd2c3d582b30052 0x2444b801d1096) (w 0x1eaa011c4af0b52 0xc6c69f8355084a 0xa44017855d142a 0x224c2578023111e))) (q (q (w 0x212c0b488970016 0x14004801d0052 0x7403d887c803b 0xa4004849b0016) (w 0x8e37d829a803b 0x9632d800b0d7e 0x95402a81530e29 0x7ac1d585cd111e)) (q (w 0x3b147638c211b4a 0x943d5828d00de 0x7c42584730312 0x2c449800501d2) (w 0x7401480090936 0x743f0887c803b 0x2c01480070936 0x114c023401d8012)))) (q (q (q (w 0x15c40aa884b064a 0x244498029003a 0xdac07f400b8016 0x2c00780090936) (w 0x26bc002401d8052 0x7e005800f0f72 0x244a012c98d1bc5 0x1fb419186810d0e)) (q (w 0x9445788c31316 0x12240a3834d0a9a 0x14ec27883ab003e 0x14460801d1522) (w 0xa4074800b001e 0x240fc849a803b 0x1200fc0290016 0xa454883ab1d86))) (q (q (w 0xb629d81468057 0xc6c2348f090791 0xb401288af1186 0x14ec278802b0f72) (w 0x7400f816b1522 0x3c002802901d2 0x2be4005401d8016 0x129418a401d803a)) (q (w 0x540a282ef0a12 0x1ee41598267071a 0x1c140ea8c051a7e 0x6c435385e90b4a) (w 0x2304079855513ea 0x74007800910b2 0x5601480e90016 0x1ab42aa82970025))))))) (q (q (q (q (q (q (w 0x2c16180138016 0xa4004849b002a 0x143a187b8802b 0x6a00fc00b001e) (w 0x142a780070aae 0x11cc00f801b8016 0xa432d841f01d2 0x960118858803f)) (q (w 0x11cc00d800b001e 0x5432d841f003e 0x3a4004849b003a 0x2eac1c640158052) (w 0x87418d813d16ca 0x1bc00883af056e 0x22bc6cd80f31d8a 0x1c42c88c10f72))) (q (q (w 0x1400582870006 0x292413987f68037 0xebc2a78de1140a 0x213c762847500de) (w 0x1400582870f46 0x3c009801a803f 0x140058287003a 0x3c00988588037)) (q (w 0x54002800b050e 0x7401480090936 0x4114874c8057 0xc6c20a838d06fa) (w 0xacc008855513ea 0x1400188c1115e 0x740b3800b001e 0xac00980290036)))) (q (q (q (w 0xa1c01480090936 0x2162000c005002a 0x38344574011803e 0x4e0028afb0f72) (w 0x1bc30885bf03d5 0x1ebc5808c791d8e 0x14005865b050e 0x308418d85b88037)) (q (w 0x3cc009801b1662 0x11cc32d80050022 0x4601480090936 0x4e002800702a1) (w 0x940098023109d 0xa1c000865b0022 0x740078005002a 0x2c01480090936))) (q (q (w 0x62000c0290632 0xc2002c00b0aca 0x2c0018001110a 0x66c3ef859a8023) (w 0x2c00480010ae2 0x2c00180011116 0x460058af90022 0xa43f1833d1111)) (q (w 0x400880091116 0x2c05e800b0006 0x2444280048013 0x2f400580030002) (w 0x42414140018016 0x260008a86800b 0x1f64005c001026a 0x150c07180908023))))) (q (q (q (q (w 0x416282a3080a 0x5619d80e08027 0x81a00cc0010022 0xa7471e401b81ee) (w 0x1f0a00ec00d0dea 0x1f4c003801d06f2 0x1f0c00d8eb2803f 0x1f4400f87d71466)) (q (w 0x2c00c80110086 0x18c3e640198002 0x66008800b0032 0x1f2a00dc0011025) (w 0x44007800b0032 0x21b40da82068017 0x400a40198002 0x417d8c18802b))) (q (q (w 0x40b287ca803f 0x1ccc028843e8047 0x296c161813f0a32 0x365414b85790f22) (w 0x9635685710aaa 0xd417981cf0139 0xa6000800b080a 0xae00081ab0a1d)) (q (w 0x27942258b4b0d8d 0x1245208acf0d0e 0x27455083d5163a 0x101407d87d10636) (w 0xac014804301c2 0x4c01180070016 0x3bc00240138002 0x1e5a002c0010d52)))) (q (q (q (w 0xd4174810b021a 0xb143548543000a 0xa600080230016 0x362015cdfd0169) (w 0x214428a851909c2 0x15544fa88e5052e 0x12bc3568d9514b6 0x295c18d871101de)) (q (w 0x4021800b0002 0x6845a8861c805b 0x101c48687850a4a 0x178c13d89fb0eba) (w 0x337403c843d0afa 0x3d4096898d0f86 0x1f4c00585a91026 0x4c01687d107aa))) (q (q (w 0x13d40008043000e 0x4c003848b005a 0xaa016c0290996 0xae0008a5709e2) (w 0x37442858bd31219 0x178c1ea827b065a 0x1c40987c300f2 0xac3e880010fa6)) (q (w 0x4c0058043005a 0x162005c0010052 0x73c0ff820307a2 0x43b687ca8027) (w 0x2a6407382b48053 0x41a0402b8002 0xbe00081ae805b 0xbb2018c00105cd)))))) (q (q (q (q (q (w 0x406d40338002 0xde00080ea806b 0xcea01cc0010589 0x41a7403d8002) (w 0x1060008352807f 0xb7a023c00107e9 0x426840498002 0x136000855e8097)) (q (w 0xcba027c001061d 0x44f840518002 0x15e000894080ab 0x27ca02cc0010fdd) (w 0x41b6405b8002 0x17e000832a80bb 0x2a4a030c0010505 0x44ca40638002))) (q (q (w 0x19e000892280cb 0xf1a034c0010db9 0x4021406b8002 0x1b600089588087) (w 0xffa037c00105d5 0x428740718002 0x1d6000883480e7 0xbc203bc00106e1)) (q (w 0x44c8407b8002 0x1fe00080de80fb 0x3ba040c00101cd 0x407840838002) (w 0x21e000873e810b 0x1002044c00115ad 0x43d9408b8002 0x23e00081aa811b)))) (q (q (q (w 0x9a049c0010e21 0x418040278002 0x25e00081a8812b 0x2d203cc00100f1) (w 0x40d140998002 0x27600082aa8137 0x38204fc0010421 0x420240a18002)) (q (w 0x2960008a568147 0x1382053c0010a6d 0x411f40ab8002 0x2be00082a2815b) (w 0x1782058c0010779 0x42ec40b58002 0x600082c6816f 0x14944af86050881))) (q (q (w 0xc9c50540bb8876 0xccc46388fb063e 0x16cc1178384817b 0x21ac04084ef0bae) (w 0x5c3558ce4817f 0x842a685690dde 0x2160428090802f 0x1f6c1498497004d)) (q (w 0x2ec2918b570926 0x23ec46384f70c8e 0x13bc05f40278d5a 0x117c00940bb82ea) (w 0x2c44487c9138a 0x4e05180a1011e 0x23c02d809f0121 0x18e05180af00c6))))) (q (q (q (q (w 0x23e03180030045 0x22140cf40138026 0x220c031887d10b6 0x4c00a888b0086) (w 0x1f8a009c08f0016 0x4c050800b005a 0xde443f401380c6 0x2c42d84cb0bca)) (q (w 0xf5c19b804e802b 0x16ec05684ef013a 0x1aa4265803900b6 0x5200fc6f3003e) (w 0x2c445888900b2 0x29e42268388802b 0x2d4452e8e050cce 0x4c14580790b52))) (q (q (w 0x2c44180150c7a 0x10dc09340158086 0x1aa403c8039016e 0x5600587c9002a) (w 0x17941bc80090f99 0xb600880070996 0x5a027c0590021 0x24401e8d490816)) (q (w 0x2dc05683d706aa 0x1aa41b5803900b6 0xb402788c10fae 0xa2c03c8970802f) (w 0x5e00b8013005b 0x43c1af80271139 0x16a400384cb0bca 0x1e400a8a5d0086)))) (q (q (q (w 0x2d343e6404f8026 0x15fc1aa8dc3016e 0x13c14585c5160e 0x132c2f286a9000e) (w 0x5452e8bd30bc6 0x3522027c01300f2 0x1aa401c805b07ae 0x2b41aa8be900b3)) (q (w 0x9a02dc6a9016e 0x1c26585e506be 0x10c52e85a90fa2 0x13c02d8079002a) (w 0x1e459d836b0026 0x249a009c0170026 0x10c005835b0fbe 0x8a00ac0130046))) (q (q (w 0x4e00a801315f2 0x212400ac0930f91 0x2e009800b002f 0x24c42687e100bd) (w 0x9e00580070026 0x74027c7e10021 0x9c3e187d70f9a 0x7600580070026)) (q (w 0x215c00f805b10b1 0x1f5a00fc0130126 0x7c02dc7c30286 0x13a00ec013003a) (w 0x9c3e187cd0032 0x196c00580070026 0x1e2402c4019803a 0x2dc056885106aa))))))))) (q (q (q (q (q (q (w 0x1aa400980430126 0x184c4198c68803f 0x1ab40be81bd1cbe 0x14b431e82f51862) (w 0x7c3e187d100d6 0x1794354801d0032 0x4c02180390046 0xc0054013800e)) (q (w 0x143e6400b8026 0x4e13b887f111a 0x212442580050f85 0x3c5c05240058026) (w 0x89a009c0790f96 0x15c01983110136 0x1240538091006a 0x1f3404e80b7015e))) (q (q (w 0x180c04840198d52 0x59c111807705a2 0x27405b81090102 0xdec14487ad0d52) (w 0x1f3405b83550032 0x24200cc0790d52 0x6200ec065008e 0x1f8402e401984ee)) (q (w 0x1400c884d108a 0x217c4498ad8800b 0x1f22002c0051096 0x2bc00e40198036) (w 0x25c05c8090803b 0x6200fc0af0136 0x21200cc0050126 0x7e00f803300fe)))) (q (q (q (w 0x1f8408680670021 0xe4354800d05ee 0x1f32011c093000e 0x33c52840278126) (w 0x8c0134035831a 0xdac01480050032 0x4240304005800a 0x4400480528033)) (q (w 0x242013c0050047 0x25435380b1015a 0x92021c00b114e 0x2142012c00700f2) (w 0x15540128c8f098e 0x42012c005004e 0x2162013c005001e 0x4c4424400f801e))) (q (q (w 0x9e0028003004e 0xa5c52d85e306ad 0xb0c03c85550d5a 0x21ca023c007000a) (w 0x3c3c695860904ca 0x6e454f895f008a 0x1cc02580510636 0x1bc28a8039014a)) (q (w 0x231c47a835504ae 0x11c42b87c30106 0x1bfc00280250aaa 0x11600580270d7e) (w 0x9c02280470fc5 0x9601280050996 0x24c1dc40458036 0x12600584a6808f))))) (q (q (q (q (w 0x940028045008d 0x2c26288ae804b 0x1f3c2938042808b 0x86a021c00b0aaa) (w 0x105414b890d08e6 0x95c2fd8b8714d2 0x15546de88c711ea 0x11e30580070d5a)) (q (w 0x9c01280050086 0x213c05587ce8087 0x10c25780470016 0x10e0138025000a) (w 0xc47a84c71569 0x280a023c65b0aaa 0x1e42f18359042e 0x1f8c4638047110a))) (q (q (w 0x182c5c18dbd0006 0x1afc35680430092 0x142aa84cb004e 0x6c013c00b004a) (w 0x7646648ad48087 0x149c493807b0072 0x132c1ad8555007e 0x10c01280050006)) (q (w 0x2d411d8b90807f 0x2c35f809306d6 0x940138043007e 0x942a5884c804b) (w 0x14671801b000a 0x1d440104005804a 0x27400c839b00e2 0x1f3c35480050de6)))) (q (q (q (w 0x2c45688af111e 0x8426580448043 0x9603480048043 0x231c2a680810115) (w 0x2dc1aa800509de 0x223c01087cf0d52 0x2be401040278016 0x6c4274021804e)) (q (w 0x9c00188810042 0x1f43eb40218016 0x32c3e54027912e 0x1aa41e1804c807f) (w 0xe6c01f8d1b1946 0x4429c80270de6 0x10dc6bd40278ae2 0x943e584f10132))) (q (q (w 0x1425780270072 0x8340008148804f 0x204032816b0056 0x13bc2a0803d0112) (w 0xfc44b4001800a 0x10401a80308057 0x401e80390f92 0x15c4008802b0042)) (q (w 0x2432000c027000a 0x112c2b080bd0152 0x25c447d88c7172e 0x1ab43388bd306be) (w 0x1c2f280790042 0x76c00240018002 0x9e00080290043 0x268c29180690f91)))))) (q (q (q (q (q (w 0x16a015c0050c2e 0x60008005004e 0xa640598075001d 0x3e00184cb0ae2) (w 0x457c80230001 0x9e00780048047 0x8c00282530471 0xd400a87e2806b)) (q (w 0x8c00080030996 0x215c04987d68003 0x28f2000c0010046 0x2446a483370b02) (w 0x1b401e803700e2 0x1aa40848019015a 0x7200ac00509de 0x400487cb1676))) (q (q (w 0xc9c0b6400980f2 0xfac4d1817d063e 0x223c009860b10fa 0x442f280070002) (w 0x2f92009c00b0012 0x1f2428d86450c86 0x944d1817d12be 0x843e7860b0056)) (q (w 0x179400480110026 0x1e00580070002 0xcc463d8e0508a9 0x26000863d0b42) (w 0x4401d80150f85 0x1c002824d000a 0xc1c15a80328023 0x1f0c277816b0102)))) (q (q (q (w 0x4e000865b000a 0x1f0c4d680bb1c7d 0x5c000865b10a2 0x56005800500d2) (w 0x6600580070169 0xc6c057801f0025 0x4e000860b12be 0x21c01782010719)) (q (w 0x1f44046817111de 0x432d8005001a 0x4c00a80930072 0x1794662817d0c7a) (w 0x268c28a895f0636 0x4400080190c16 0x1c014400d800e 0x19cc61a4007801a))) (q (q (w 0x2431f839f1c0a 0xa7c13180790662 0x132c000863d008a 0x1c002800f000e) (w 0x24404a80528013 0xc6c01880550182 0xbe403c835506ee 0x140e8800f1206)) (q (w 0x240d886a70072 0x2002c0070996 0x1a002c005005a 0x2be4002c005004e) (w 0x2c05a8009800e 0x29400d87c28017 0x2c5c3831b002e 0xc00480050002))))) (w 0xe 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h52 h58 h59 h60 h63 h64 h78 h91 h92 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z189 u100 100),Z4116,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1195,Z2047,(R u57 Z2923 57)⟩,⟨(R u91 Z541 91),(R u21 Z1456 21),(R u37 Z2287 37),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1635,Z2465,Z3810⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u37 Z1907 37),Z2778⟩,⟨⟨Z372,Z4136,Z372,Z372⟩,Z1219,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨(R Z614 u92 92),Z1507,Z2343,Z3446⟩,⟨Z908,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2813⟩,⟨⟨(R u65 Z434 65),Z4163,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),(R Z2164 u122 122),Z3166⟩,⟨(R u78 Z714 78),(R u78 Z1538 78),(R u78 Z2371 78),Z3546⟩,⟨Z946,Z1757,(R Z2588 u122 122),(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u101 Z2000 101),Z2869⟩,⟨(R u78 Z492 78),(R (R Z1313 u58 58) u154 154),Z2218,(R Z3207 u122 122)⟩,⟨(R u15 Z786 15),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z2398 15) 63),Z3665⟩,⟨Z992,Z1791,Z2643,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u101 Z1889 101),Z2753⟩,⟨⟨(R u78 Z288 78),Z4120,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1199,Z2057,(R u57 Z2927 57)⟩,⟨(R u91 Z548 91),(R Z1470 u157 157),(R u101 Z2311 101),Z3321⟩,⟨(R u85 (R u65 Z873 65) 85),Z1642,Z2472,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u37 Z1913 37),Z2793⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,Z1223,(R u121 Z2106 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z618,Z1518,(R Z2354 u14 14),Z3495⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),Z2541,Z3907⟩⟩,⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z1128,(R u37 Z1971 37),(R u63 Z2824 63)⟩,⟨(R u65 Z447 65),(R u121 Z1271 121),(R Z2169 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z720 78),(R u78 Z1542 78),(R u78 Z2375 78),Z3598⟩,⟨(R u91 Z967 91),(R Z1761 u100 100),(R Z2593 u122 122),(R Z3929 u12 12)⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u85 Z1170 85),Z2019,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z498 78),(R (R Z1338 u92 92) u122 122),Z2222,(R u63 Z3231 63)⟩,⟨(R u78 Z815 78),(R (R Z1603 u79 79) u127 127),Z2409,Z3689⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1811,Z2674,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R u101 Z1894 101),Z2767⟩,⟨⟨(R Z296 u69 69),Z4126,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1203,Z2064,(R u121 Z2936 121)⟩,⟨Z595,(R u85 Z1487 85),(R u101 Z2322 101),Z3328⟩,⟨Z896,(R Z1655 u92 92),Z2480,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1936 101),Z2798⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,Z1227,Z2122,(R u57 Z3112 57)⟩,⟨(R u78 Z654 78),(R Z1525 u14 14),Z2361,Z3505⟩,⟨Z927,(R u36 Z1726 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4072,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R u101 Z1985 101),Z2839⟩,⟨Z469,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3187⟩,⟨(R u15 Z728 15),(R u78 Z1546 78),(R u63 Z2385 63),Z3613⟩,⟨(R u91 Z971 91),(R u36 Z1771 36),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4093,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1187,Z2025,Z2903⟩,⟨(R u78 Z502 78),(R u91 Z1387 91),Z2262,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z819 78),Z1614,Z2435,Z3743⟩,⟨Z1019,(R u36 Z1819 36),(R (R Z2697 u100 100) u124 124),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u101 Z1901 101),Z2771⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4131,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1215,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨Z606,Z1496,Z2332,Z3415⟩,⟨Z901,Z1659,Z2485,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z2804⟩,⟨⟨(R u1 Z415 1),Z4154,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1231,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u78 Z705 78),(R u78 Z1532 78),Z2367,Z3521⟩,⟨Z932,Z1732,Z2579,Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R Z2858 u127 127)⟩,⟨(R u78 Z486 78),Z1305,Z2198,Z3199⟩,⟨(R (R u15 Z748 15) u143 143),(R u63 Z1557 63),(R u63 Z2390 63),Z3645⟩,⟨(R u91 Z982 91),(R u36 Z1775 36),Z2629,(R Z3938 u12 12)⟩⟩,⟨⟨⟨Z178,Z4099,Z178,Z178⟩,Z1191,Z2031,Z2908⟩,⟨Z509,(R (R u91 Z1391 91) u92 92),Z2276,Z3310⟩,⟨Z823,(R (R Z1630 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3765⟩,⟨Z1027,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4005,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u92 92),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z190 u100 100),Z4117,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1196,Z2051,(R u57 Z2924 57)⟩,⟨Z542,(R u21 Z1458 21),(R Z2299 u173 173),Z3317⟩,⟨(R u21 (R u1 Z849 1) 21),Z1636,Z2466,Z3813⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u37 Z1908 37),Z2790⟩,⟨⟨Z391,Z4137,Z391,Z391⟩,Z1220,(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z615 u92 92),Z1511,Z2346,Z3449⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),Z2511,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R u63 Z2814 63)⟩,⟨(R u65 Z440 65),(R Z1256 u27 27),(R Z2166 u122 122),Z3178⟩,⟨(R u78 Z715 78),Z1539,Z2372,Z3548⟩,⟨Z955,Z1758,(R Z2589 u122 122),(R Z3925 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z495,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,(R Z3209 u122 122)⟩,⟨(R u15 Z787 15),(R u63 (R u15 Z1573 15) 63),(R u63 Z2399 63),Z3666⟩,⟨Z995,Z1808,Z2644,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4009,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1045 21),(R u101 Z1890 101),Z2764⟩,⟨⟨Z289,Z4122,Z289,Z289⟩,Z1200,(R Z2058 u100 100),(R u57 Z2928 57)⟩,⟨(R u91 Z554 91),(R u85 Z1475 85),(R u101 Z2316 101),Z3322⟩,⟨(R u85 (R u65 Z875 65) 85),Z1646,Z2473,Z3821⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u101 Z1932 101),Z2794⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,Z1224,(R u121 Z2109 121),Z3105⟩,⟨(R (R Z643 u5 5) u14 14),(R Z1521 u14 14),Z2356,Z3496⟩,⟨Z924,Z1712,Z2548,Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4069,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u37 Z1972 37),(R u63 Z2826 63)⟩,⟨(R u65 Z450 65),(R u121 (R u91 Z1274 91) 121),Z2170,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u78 Z721 78),(R u78 Z1543 78),Z2376,Z3599⟩,⟨Z968,(R Z1762 u100 100),Z2594,(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4089,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1171 85),Z2020,Z2888⟩,⟨Z499,(R Z1339 u122 122),Z2250,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z816 78),Z1606,Z2413,Z3690⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1813 u100 100),Z2677,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1053 21),(R u101 Z1895 101),Z2768⟩,⟨⟨Z300,Z4127,Z300,Z300⟩,Z1205,(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨Z596,(R u85 Z1488 85),Z2325,Z3352⟩,⟨Z897,Z1656,Z2482,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u101 Z1937 101),Z2800⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,Z1228,Z2124,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,(R u78 Z2362 78),Z3506⟩,⟨Z928,(R u36 Z1727 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3912⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4073,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),(R u101 Z1986 101),Z2842⟩,⟨Z479,Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3188⟩,⟨(R u15 Z730 15),Z1548,(R u15 Z2386 15),Z3635⟩,⟨(R u91 Z979 91),(R u36 Z1772 36),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3934 u12 12)⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,Z1188,(R u36 Z2028 36),Z2904⟩,⟨(R u78 Z503 78),(R (R u91 Z1388 91) u92 92),(R (R Z2270 u100 100) u124 124),Z3304⟩,⟨Z820,Z1620,Z2437,Z3746⟩,⟨Z1021,(R u36 Z1822 36),(R (R Z2698 u100 100) u124 124),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),Z2773⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,Z1216,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨Z609,Z1500,Z2335,Z3417⟩,⟨Z903,(R u37 (R u1 Z1666 1) 37),Z2486,Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),Z1957,Z2806⟩,⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1232,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u78 Z706 78),Z1533,(R u78 Z2368 78),Z3524⟩,⟨Z934,Z1737,Z2580,(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z2859⟩,⟨Z488,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2201,Z3204⟩,⟨(R (R u15 Z749 15) u143 143),(R u15 Z1561 15),(R u15 Z2391 15),Z3651⟩,⟨Z985,Z1782,Z2630,Z3981⟩⟩,⟨⟨⟨Z179,Z4100,Z179,Z179⟩,Z1192,Z2035,Z2909⟩,⟨Z512,(R (R u91 Z1392 91) u92 92),(R u37 Z2278 37),(R (R Z3311 u124 124) u127 127)⟩,⟨Z830,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3769⟩,⟨Z1034,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2716 21) 37),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1040 u92 92),(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u78 Z284 78),Z4118,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1197,Z2052,(R u57 Z2925 57)⟩,⟨(R u91 Z546 91),(R u21 Z1461 21),(R u101 Z2304 101),Z3318⟩,⟨(R u85 (R u65 Z862 65) 85),Z1640,Z2467,Z3816⟩⟩,⟨⟨⟨Z35,Z4028,Z35,Z35⟩,(R u85 Z1073 85),(R u37 Z1910 37),Z2791⟩,⟨⟨Z398,Z4139,Z398,Z398⟩,Z1221,(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨(R Z616 u92 92),Z1513,(R Z2351 u14 14),Z3488⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u63 Z2815 63)⟩,⟨(R u65 Z441 65),(R u121 (R u91 Z1265 91) 121),(R Z2167 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z718 78),(R u78 Z1540 78),(R u78 Z2373 78),Z3551⟩,⟨(R Z957 u27 27),(R Z1759 u100 100),(R Z2591 u122 122),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R u36 Z2016 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z496 78),(R (R Z1336 u92 92) u122 122),Z2220,(R Z3210 u122 122)⟩,⟨Z797,(R u91 Z1580 91),(R u63 (R u15 Z2401 15) 63),Z3668⟩,⟨Z1001,Z1809,Z2645,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1046 21),(R u101 Z1891 101),Z2765⟩,⟨⟨(R u78 Z290 78),Z4124,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1201,(R Z2059 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u91 Z558 91),(R u85 Z1481 85),(R u101 Z2317 101),Z3325⟩,⟨Z883,(R Z1653 u92 92),Z2475,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1933 101),Z2796⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,Z1225,Z2112,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z650 78),(R Z1523 u14 14),Z2358,Z3500⟩,⟨Z925,(R u36 Z1723 36),Z2560,Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4070,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z2829⟩,⟨Z455,(R u121 (R u91 Z1277 91) 121),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z723 78),Z1544,Z2382,Z3601⟩,⟨Z969,Z1765,Z2613,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4090,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1180,(R u36 Z2022 36),Z2893⟩,⟨Z500,(R (R Z1340 u92 92) u122 122),Z2253,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z817 78),Z1608,(R (R Z2432 u79 79) u127 127),Z3703⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1814 u100 100),Z2680,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4019,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),Z2769⟩,⟨⟨Z333,Z4128,Z333,Z333⟩,Z1206,(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨Z600,(R u85 Z1490 85),Z2329,Z3357⟩,⟨Z898,(R Z1657 u92 92),Z2483,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),Z2802⟩,⟨⟨(R u1 Z408 1),Z4150,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1229,Z2126,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z700 78),(R u78 Z1529 78),(R u78 Z2365 78),Z3517⟩,⟨Z929,(R u36 Z1728 36),(R (R Z2566 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R u101 Z1987 101),Z2851⟩,⟨(R (R Z480 u12 12) u14 14),Z1294,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3192⟩,⟨(R u15 Z731 15),Z1553,(R u63 Z2388 63),Z3639⟩,⟨(R u91 Z980 91),(R u36 Z1773 36),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3935 u12 12)⟩⟩,⟨⟨⟨Z173,Z4095,Z173,Z173⟩,Z1189,(R u36 Z2029 36),Z2906⟩,⟨(R u78 Z504 78),(R (R u91 Z1389 91) u92 92),(R (R Z2274 u100 100) u124 124),Z3305⟩,⟨Z821,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2439,Z3749⟩,⟨Z1022,(R u36 Z1825 36),(R (R Z2699 u100 100) u124 124),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),Z1905,Z2776⟩,⟨⟨Z363,Z4134,Z363,Z363⟩,Z1217,(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨(R Z612 u92 92),Z1501,Z2340,Z3418⟩,⟨Z904,(R u37 (R u1 Z1672 1) 37),Z2487,Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),Z1958,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3155 u127 127)⟩,⟨(R u78 Z708 78),(R u78 Z1536 78),Z2369,Z3525⟩,⟨Z936,Z1755,Z2583,(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R u101 Z1998 101),Z2862⟩,⟨Z489,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2214,(R Z3205 u122 122)⟩,⟨Z777,(R u63 Z1562 63),(R u63 (R u15 Z2392 15) 63),Z3661⟩,⟨Z989,Z1783,Z2641,Z3982⟩⟩,⟨⟨⟨Z181,Z4114,Z181,Z181⟩,Z1193,Z2045,Z2910⟩,⟨(R u15 Z525 15),(R u91 Z1393 91),(R u37 Z2281 37),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨(R Z1036 u92 92),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4007,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1041 u92 92),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u78 Z287 78),Z4119,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1198,Z2053,(R u57 Z2926 57)⟩,⟨Z547,(R u21 Z1462 21),(R u101 Z2310 101),Z3319⟩,⟨(R u85 (R u65 Z868 65) 85),Z1641,Z2471,Z3817⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4029,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),Z2792⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,Z1222,(R u121 Z2102 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z617 u92 92),Z1515,(R Z2353 u14 14),Z3489⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),Z2537,Z3905⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R u63 Z2823 63)⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),(R Z2168 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z719 78),Z1541,(R u78 Z2374 78),Z3557⟩,⟨(R Z962 u27 27),(R Z1760 u100 100),(R Z2592 u122 122),(R Z3927 u12 12)⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,(R u85 Z1169 85),(R u36 Z2017 36),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z497 78),(R (R Z1337 u92 92) u122 122),Z2221,(R u63 Z3226 63)⟩,⟨(R u78 Z814 78),(R u91 Z1584 91),(R u63 (R u15 Z2402 15) 63),Z3670⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1810,Z2646,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4013,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1049 21),(R u101 Z1892 101),Z2766⟩,⟨⟨(R u78 Z291 78),Z4125,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1202,(R Z2060 u100 100),(R u121 Z2935 121)⟩,⟨(R Z560 u79 79),(R u85 Z1482 85),(R u101 Z2320 101),Z3327⟩,⟨Z894,(R Z1654 u92 92),Z2476,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2797⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,Z1226,Z2117,(R u57 Z3111 57)⟩,⟨(R u78 Z651 78),(R Z1524 u14 14),(R u78 Z2359 78),Z3501⟩,⟨Z926,(R u36 Z1724 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4071,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R Z1983 u167 167),Z2838⟩,⟨Z459,(R u121 Z1280 121),Z2188,Z3186⟩,⟨(R u15 Z727 15),(R u78 Z1545 78),Z2383,Z3604⟩,⟨(R u91 Z970 91),(R u36 Z1770 36),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4092,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1182,(R u36 Z2023 36),Z2902⟩,⟨Z501,(R u91 Z1378 91),Z2256,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z818 78),Z1609,(R (R Z2434 u79 79) u127 127),Z3742⟩,⟨Z1016,(R Z1815 u100 100),Z2686,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u101 Z1898 101),Z2770⟩,⟨⟨Z336,Z4129,Z336,Z336⟩,Z1213,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z604,(R u85 Z1493 85),Z2330,Z3412⟩,⟨Z899,(R Z1658 u92 92),Z2484,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),Z2803⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1230,Z2135,(R u121 Z3137 121)⟩,⟨(R u78 Z701 78),Z1530,Z2366,Z3519⟩,⟨Z930,Z1729,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R Z2856 u127 127)⟩,⟨(R (R Z481 u12 12) u14 14),Z1296,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3193⟩,⟨(R u15 Z736 15),(R u15 Z1556 15),(R u15 Z2389 15),Z3644⟩,⟨Z981,(R u36 Z1774 36),Z2627,(R Z3936 u12 12)⟩⟩,⟨⟨⟨Z175,Z4096,Z175,Z175⟩,Z1190,(R u36 Z2030 36),Z2907⟩,⟨Z505,(R (R u91 Z1390 91) u92 92),(R (R Z2275 u100 100) u124 124),Z3306⟩,⟨Z822,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨Z1025,(R u36 Z1831 36),Z2700,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u37 Z1906 37),Z2777⟩,⟨⟨Z371,Z4135,Z371,Z371⟩,Z1218,Z2086,(R u121 Z2943 121)⟩,⟨Z613,Z1504,Z2341,Z3420⟩,⟨Z906,(R u37 (R u1 Z1677 1) 37),Z2488,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2812⟩,⟨⟨(R Z429 u137 137),Z4159,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1242 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u78 Z709 78),Z1537,(R u78 Z2370 78),Z3545⟩,⟨Z943,Z1756,Z2586,(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u101 Z1999 101),Z2863⟩,⟨(R u78 Z491 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2217,(R Z3206 u122 122)⟩,⟨(R u15 Z785 15),(R u63 (R u15 Z1563 15) 63),(R u63 Z2394 63),Z3663⟩,⟨Z990,Z1785,Z2642,Z3983⟩⟩,⟨⟨⟨Z184,Z4115,Z184,Z184⟩,Z1194,Z2046,Z2911⟩,⟨(R u15 Z530 15),(R u21 Z1449 21),(R u37 Z2284 37),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2464,Z3774⟩,⟨(R Z1037 u92 92),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
