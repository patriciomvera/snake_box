import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2693848 : Store4 := (node (node (node (node (node (lf 57349) (lf 846777897163571364) (lf 778331) (lf 3441009)) (node (lf 7674638247921714299016) (lf 141300197744825) (lf 7584194605) (lf 12080930868)) (node (lf 55528357437477) (lf 1695939) (lf 16846119099) (lf 16644595832)) (node (lf 11879686309) (lf 6107586579) (lf 3359031) (lf 11879686309))) (node (node (lf 4630683653) (lf 136351858458792) (lf 141302345474209) (lf 3506553)) (node (lf 5704425477) (lf 565315) (lf 132507192058063) (lf 16107462768)) (node (lf 2751782919) (lf 15906480325) (lf 141303956119745) (lf 15772450916)) (node (lf 16040468655) (lf 990910679573217428) (lf 3293509) (lf 16040468655))) (node (node (lf 11208302727) (lf 4094074925) (lf 130307497435301) (lf 3506559)) (node (lf 120409073901723) (lf 15369543813) (lf 1153054011731837136) (lf 13087703092)) (node (lf 1333091880732508168) (lf 16040730831) (lf 3383707) (lf 1333091880732508168)) (node (lf 62125695639569) (lf 12765570287955625000986) (lf 3473749) (lf 62125695639569))) (node (node (lf 1155085) (lf 516127) (lf 1071983720075411622) (lf 92369580261406)) (node (lf 8191210140627843072142) (lf 13356277897) (lf 1859763) (lf 15772155968)) (node (lf 1433773) (lf 14027448465) (lf 3309863) (lf 1433773)) (node (lf 8855301943827497320592) (lf 6510321741) (lf 3539297) (lf 8855301943827497320592)))) (node (node (node (lf 1335429) (lf 846777897163456660) (lf 123710025097375) (lf 3359091)) (node (lf 10134659219) (lf 141300197728441) (lf 132507057823917) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1925339) (lf 25502122044) (lf 14227955796)) (node (lf 15906218149) (lf 1744981) (lf 3506487) (lf 15906218149))) (node (node (lf 11074084997) (lf 12819325083) (lf 9445746397716005191840) (lf 3375485)) (node (lf 117110136283269) (lf 1614019) (lf 1076488969238724782) (lf 105564391079976)) (node (lf 88859811084653856798556166) (lf 8707854109071898083468) (lf 141303352131776) (lf 15772467302)) (node (lf 8781505959783715618958) (lf 6376022087) (lf 3342663) (lf 8781505959783715618958))) (node (node (lf 11208417415) (lf 106115557138605) (lf 1062975421309026468) (lf 92368640737296)) (node (lf 4093861909) (lf 8412670172895966150788) (lf 1153054011731607728) (lf 126455917625396)) (node (lf 101716705222821) (lf 16040845519) (lf 3408153) (lf 101716705222821)) (node (lf 106114751783057) (lf 14967070875) (lf 3408215) (lf 106114751783057))) (node (node (lf 87420906365063) (lf 105565935583390) (lf 1925227) (lf 13087522846)) (node (lf 123708011454609) (lf 14564335753) (lf 2039929) (lf 14228676692)) (node (lf 1433763) (lf 132506252353741) (lf 3457321) (lf 1433763)) (node (lf 417811) (lf 761933) (lf 3457381) (lf 417811)))) (node (node (node (lf 1597575) (lf 20804157478) (lf 1585320401457348688) (lf 3506547)) (node (lf 7748434236364146507923) (lf 141300197630113) (lf 1957999) (lf 15033720928)) (node (lf 125905424130181) (lf 6241787981) (lf 7449862207) (lf 125359358771296)) (node (lf 3288719399) (lf 12544200348022960848916) (lf 3408193) (lf 3288719399))) (node (node (lf 13221798021) (lf 4362575931) (lf 1859683) (lf 3473789)) (node (lf 10604437638) (lf 1613893) (lf 1657386792662171728) (lf 123156577386536)) (node (lf 127005338427527) (lf 7449747535) (lf 3252619) (lf 16108052592)) (node (lf 62126769446959) (lf 22952001606) (lf 3293515) (lf 62126769446959))) (node (node (lf 2751537157) (lf 4362592315) (lf 61029808136231) (lf 13087408144)) (node (lf 6241624085) (lf 12027736546106338197510) (lf 679987) (lf 136351522422836)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 3522841) (lf 6789194545579406164104)) (node (lf 106114751766673) (lf 53332555817045) (lf 3539287) (lf 106114751766673))) (node (node (lf 96217938911367) (lf 35738356260913) (lf 1941739) (lf 126454441230366)) (node (lf 417827) (lf 118760544960648) (lf 3080313) (lf 15302418532)) (node (lf 1925307) (lf 132506252353681) (lf 3244331) (lf 1925307)) (node (lf 33538661720085) (lf 1826911) (lf 3424615) (lf 33538661720085)))) (node (node (node (lf 1409359877) (lf 136902151184565) (lf 141302345490653) (lf 3408249)) (node (lf 172037) (lf 9445602264933595480224) (lf 7584210991) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 210014103650366) (lf 131956428636256)) (node (lf 7449468967) (lf 121510599237829) (lf 3522881) (lf 7449468967))) (node (node (lf 4764803079) (lf 4362575925) (lf 1603340847750594628) (lf 3383707)) (node (lf 18790645768) (lf 14295867589) (lf 141303419363537) (lf 131952670539816)) (node (lf 26940786663461) (lf 7449731087) (lf 3416479) (lf 26940786663461)) (node (lf 62126769446957) (lf 16711885013) (lf 3244369) (lf 62126769446957))) (node (node (lf 9731907717) (lf 4362592303) (lf 1612349146650951718) (lf 15771762704)) (node (lf 1288081174635470874) (lf 127007486173319) (lf 2023635) (lf 123158187999296)) (node (lf 828759099802173576) (lf 62128917192721) (lf 3178789) (lf 828759099802173576)) (node (lf 132504104607889) (lf 761947) (lf 3408225) (lf 132504104607889))) (node (node (lf 1187857) (lf 175926223011888) (lf 7584194661) (lf 136350046027806)) (node (lf 1466531) (lf 1695949) (lf 140754200477880) (lf 1597547)) (node (lf 7315267629) (lf 6107603027) (lf 3391797) (lf 7315267629)) (node (lf 1387141674136010772) (lf 794719) (lf 3211631) (lf 1387141674136010772))))) (node (node (node (node (lf 9518817198302440767492) (lf 846777897163571348) (lf 778319) (lf 3457393)) (node (lf 7674638256168252850316) (lf 141300197744817) (lf 7315693645) (lf 12885426211)) (node (lf 55528894308389) (lf 1794255) (lf 7315628093) (lf 123159530176596)) (node (lf 11879686285) (lf 14698586323) (lf 3408183) (lf 11879686285))) (node (node (lf 4630814725) (lf 136352328261800) (lf 141302345375905) (lf 3539321)) (node (lf 5704687637) (lf 581699) (lf 132507192058031) (lf 16643981347)) (node (lf 6912548903) (lf 15906611405) (lf 141303419248833) (lf 131956697071716)) (node (lf 16040452263) (lf 972894631594852500) (lf 3342661) (lf 16040452263))) (node (node (lf 13355786375) (lf 499765) (lf 129757741859012) (lf 3539327)) (node (lf 102265185853586) (lf 125908377247941) (lf 1153054011731837104) (lf 116560312827956)) (node (lf 1333091880732491784) (lf 14966972615) (lf 3457297) (lf 1333091880732491784)) (node (lf 62126769446929) (lf 14967087323) (lf 3490133) (lf 62126769446929))) (node (node (lf 94567664820356) (lf 106115691405471) (lf 1108012517094375590) (lf 98966650126366)) (node (lf 106113677910161) (lf 14027382921) (lf 1728691) (lf 131954281152576)) (node (lf 1417379) (lf 132506252353743) (lf 3326247) (lf 1417379)) (node (lf 1466419) (lf 794717) (lf 3375461) (lf 1466419)))) (node (node (node (lf 1597573) (lf 4228276263) (lf 122610177917086) (lf 3391859)) (node (lf 10403094675) (lf 141300197728433) (lf 1080994218402152620) (lf 14227767331)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 208914457788476) (lf 15772319828)) (node (lf 12684992653) (lf 1531274456545771588) (lf 3522871) (lf 12684992653))) (node (node (lf 13221568645) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 3391869)) (node (lf 98966046916740) (lf 1630403) (lf 1974385) (lf 11274838056)) (node (lf 96218610196615) (lf 1695823) (lf 3162371) (lf 131956831289446)) (node (lf 1450033) (lf 188022797254726) (lf 3162443) (lf 1450033))) (node (node (lf 13356032135) (lf 105565801365676) (lf 129757741613220) (lf 98965710602256)) (node (lf 6241624091) (lf 1630279) (lf 1153054011597390000) (lf 12080472116)) (node (lf 97318121808009) (lf 16040714383) (lf 3424537) (lf 97318121808009)) (node (lf 132504104607919) (lf 14698569883) (lf 3424599) (lf 132504104607919))) (node (node (lf 96217938927759) (lf 105565935485086) (lf 893035) (lf 116558836432926)) (node (lf 123158188531856) (lf 118761216065732) (lf 3080313) (lf 15033172035)) (node (lf 1532079) (lf 16175079633) (lf 3522857) (lf 1532079)) (node (lf 12550840499) (lf 123709890978005) (lf 3539301) (lf 12550840499)))) (node (node (node (lf 1335443) (lf 20804255782) (lf 193520556818524) (lf 3539315)) (node (lf 1220629) (lf 7121298999747529801888) (lf 7584211047) (lf 15301640227)) (node (lf 99517413499013) (lf 7315529805) (lf 25636487262) (lf 126458870415456)) (node (lf 4228259887) (lf 1531274456545656852) (lf 3440961) (lf 4228259887))) (node (node (lf 7231862348606289805445) (lf 4094124085) (lf 6913040483) (lf 3506557)) (node (lf 18790645768) (lf 55531042086981) (lf 1657386792662171696) (lf 126455112319016)) (node (lf 783718705347707014) (lf 6375989319) (lf 3293443) (lf 16643981419)) (node (lf 62125695688721) (lf 188022797254726) (lf 3342667) (lf 62125695688721))) (node (node (lf 2751602697) (lf 4362592303) (lf 1612349146651181126) (lf 116557896908816)) (node (lf 6241624077) (lf 15503843527) (lf 203416228479026) (lf 12885450816)) (node (lf 828759099802173604) (lf 62127843434513) (lf 3440925) (lf 828759099802173604)) (node (lf 132504104607917) (lf 6510321755) (lf 3440987) (lf 132504104607917))) (node (node (lf 113810124955783) (lf 1441187619047702576) (lf 1958123) (lf 10604077086)) (node (lf 811043) (lf 118761216065672) (lf 3080313) (lf 15435874371)) (node (lf 1053944579064430754) (lf 8855446076609906966672) (lf 3309867) (lf 1053944579064430754)) (node (lf 1387141674136125476) (lf 6510338139) (lf 3457383) (lf 1387141674136125476)))) (node (node (node (lf 2483101701) (lf 136901614280873) (lf 123710025179297) (lf 3424633)) (node (lf 434197) (lf 9445602264933327044768) (lf 7449927759) (lf 1335403)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 210014103650366) (lf 136354475212896)) (node (lf 7449600047) (lf 121510599237781) (lf 3547567) (lf 7449600047))) (node (node (lf 4765048839) (lf 4362575917) (lf 1603340847750594596) (lf 3408255)) (node (lf 2293768) (lf 15369609413) (lf 141303419347153) (lf 136350717116456)) (node (lf 26940786647049) (lf 100949364644900102929432590) (lf 3449251) (lf 26940786647049)) (node (lf 62125695672337) (lf 16711950553) (lf 3375445) (lf 62125695672337))) (node (node (lf 11342520453) (lf 4362592287) (lf 13208364209366475784230) (lf 131951059927056)) (node (lf 7010483411371519295630) (lf 1035941177349128326) (lf 2023603) (lf 125357211287616)) (node (lf 828759099802157192) (lf 12396644407632502292496) (lf 3227941) (lf 828759099802157192)) (node (lf 7084346957107568115856) (lf 6510321749) (lf 3440993) (lf 7084346957107568115856))) (node (node (lf 10035389090457605734408) (lf 106115691421873) (lf 62129722662989) (lf 11274616867)) (node (lf 1859747) (lf 1679555) (lf 1153058410315055288) (lf 16107044931)) (node (lf 4094009381) (lf 5704933395) (lf 3424565) (lf 4094009381)) (node (lf 101716973740197) (lf 6510338079) (lf 3342703) (lf 101716973740197))))) (node (node (node (node (lf 1106053) (lf 828761849185206420) (lf 778271) (lf 3482023)) (node (lf 7674638256168252850312) (lf 106115557171377) (lf 7315693613) (lf 12886237248)) (node (lf 55528088969221) (lf 1925327) (lf 25502253148) (lf 125358553464916)) (node (lf 15906250925) (lf 14295916691) (lf 3424567) (lf 15906250925))) (node (node (lf 9463472261) (lf 4228358203) (lf 9445746397716005191888) (lf 3187075)) (node (lf 5704687637) (lf 680003) (lf 131407143362735) (lf 16644333688)) (node (lf 6912598055) (lf 14832738445) (lf 141303889133792) (lf 136354743648356)) (node (lf 16040583343) (lf 990909030104334484) (lf 3227975) (lf 16040583343))) (node (node (lf 11208351879) (lf 499757) (lf 129757741858980) (lf 86871082516496)) (node (lf 119859250970779) (lf 117111747289221) (lf 1085498367919390896) (lf 123157382692916)) (node (lf 101716168335525) (lf 16040714439) (lf 3522833) (lf 101716168335525)) (node (lf 106114751783081) (lf 16846135515) (lf 3539285) (lf 106114751783081))) (node (node (lf 112161729937549) (lf 106115691307167) (lf 1108016365720617126) (lf 105563719991326)) (node (lf 123705863954577) (lf 14564335813) (lf 1126035161941164210) (lf 136352327729216)) (node (lf 1532077) (lf 15101206733) (lf 3375401) (lf 1532077)) (node (lf 434227) (lf 6241820749) (lf 3391845) (lf 434227)))) (node (node (node (lf 1204359) (lf 170428463464486) (lf 1843297) (lf 3424627)) (node (lf 10403111059) (lf 106115288670369) (lf 1080994218401956012) (lf 14228414548)) (node (lf 99517145063557) (lf 1679437) (lf 208914457788476) (lf 131955623329876)) (node (lf 15906349229) (lf 1531274456545771540) (lf 3350935) (lf 15906349229))) (node (node (lf 11074183301) (lf 1548349) (lf 9445746397715736690848) (lf 3416479)) (node (lf 10604437650) (lf 1728707) (lf 62129856946257) (lf 13087604776)) (node (lf 127005338443943) (lf 5436465223) (lf 3187075) (lf 136354877866086)) (node (lf 35737416622121) (lf 22952001618) (lf 3195211) (lf 35737416622121))) (node (node (lf 1122313) (lf 1564735) (lf 1892455) (lf 105562780467216)) (node (lf 4093812749) (lf 6912860231) (lf 811091) (lf 15772057652)) (node (lf 101716168319113) (lf 8781650092566125265038) (lf 3473689) (lf 101716168319113)) (node (lf 106114751766697) (lf 9224371956933029675162) (lf 3473751) (lf 106114751766697))) (node (node (lf 113810124972175) (lf 105015844126878) (lf 909419) (lf 123155906297886)) (node (lf 303139) (lf 972891882010476680) (lf 3080313) (lf 15033983072)) (node (lf 1925295) (lf 15101206673) (lf 3162411) (lf 1925295)) (node (lf 12148170899) (lf 123709890928845) (lf 3359079) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 170428463464486) (lf 193520556818512) (lf 3252619)) (node (lf 172051) (lf 9445602264933595545776) (lf 62129856897103) (lf 15302156388)) (node (lf 125906229502117) (lf 6241755205) (lf 25636487230) (lf 15033262176)) (node (lf 7449485359) (lf 119311307530389) (lf 3473729) (lf 7449485359))) (node (node (lf 1105927) (lf 499771) (lf 15504023779) (lf 3539325)) (node (lf 18790645768) (lf 11953868503918561476612) (lf 1657386792661942320) (lf 11275165736)) (node (lf 1035923583015338118) (lf 7449731143) (lf 3326211) (lf 16644923512)) (node (lf 62125695672361) (lf 15101272277) (lf 3359055) (lf 62125695672361))) (node (node (lf 9731907719) (lf 4362592287) (lf 1612349146651181094) (lf 123154966773776)) (node (lf 1279072875734843412) (lf 13893165191) (lf 2056439) (lf 13087801408)) (node (lf 792726454291169416) (lf 62128917192781) (lf 3522845) (lf 792726454291169416)) (node (lf 106114751733905) (lf 6510321755) (lf 3318163) (lf 106114751733905))) (node (node (lf 113811198828687) (lf 175926223028284) (lf 1925347) (lf 15771877406)) (node (lf 1351843) (lf 118761216049288) (lf 141303956299961) (lf 15436636262)) (node (lf 3288703013) (lf 1728595) (lf 3326251) (lf 3288703013)) (node (lf 1387141674136125460) (lf 6510338139) (lf 3506535) (lf 1387141674136125460)))) (node (node (node (lf 4630585349) (lf 136902151184553) (lf 141302345490641) (lf 3449251)) (node (lf 696341) (lf 9445602263833815416992) (lf 7449927727) (lf 1925283)) (node (lf 1368103) (lf 15906513101) (lf 141303956250849) (lf 126459138850916)) (node (lf 11879702695) (lf 121510330671253) (lf 3178821) (lf 11879702695))) (node (node (lf 9597689991) (lf 4362575917) (lf 1603336999258325028) (lf 3441023)) (node (lf 18790645768) (lf 15369674949) (lf 141303419347121) (lf 105565196386356)) (node (lf 1333091880732508196) (lf 14027448519) (lf 3514795) (lf 1333091880732508196)) (node (lf 35737416572945) (lf 6376104027) (lf 3391829) (lf 35737416572945))) (node (node (lf 11342585993) (lf 516155) (lf 1108016365720846534) (lf 136349106503696)) (node (lf 8191075032088930599054) (lf 14027382981) (lf 2056419) (lf 126456722931776)) (node (lf 385069) (lf 15101206735) (lf 3309861) (lf 385069)) (node (lf 8855301943827497320616) (lf 6510321749) (lf 3490145) (lf 8855301943827497320616))) (node (node (lf 97317584773257) (lf 141300197744829) (lf 62129722662957) (lf 11275624488)) (node (lf 1351717) (lf 1794253) (lf 136905708208312) (lf 16107724912)) (node (lf 7315234853) (lf 745555) (lf 3506485) (lf 7315234853)) (node (lf 99517816152213) (lf 6510338127) (lf 3375473) (lf 99517816152213))))) (node (node (node (node (lf 1204357) (lf 846776247694688404) (lf 123710025195679) (lf 3539313)) (node (lf 1204243) (lf 106115557171361) (lf 132507057823949) (lf 1335363)) (node (lf 88253503491431971867082756) (lf 1794243) (lf 25502253116) (lf 126458065109076)) (node (lf 12684992677) (lf 14698569875) (lf 3473719) (lf 12684992677))) (node (node (lf 10000343173) (lf 12685107355) (lf 8302034753247350751392) (lf 3219847)) (node (lf 117110136283283) (lf 811075) (lf 1080995317913600174) (lf 98967321215016)) (node (lf 6912532487) (lf 15906480269) (lf 141303889002688) (lf 15435915366)) (node (lf 16040452239) (lf 990910679573102740) (lf 3293511) (lf 16040452239))) (node (node (lf 13355835527) (lf 106115557187765) (lf 125909249589412) (lf 10939924496)) (node (lf 119859250946194) (lf 125908377182341) (lf 9445818464107209818288) (lf 125356405981236)) (node (lf 101716705222823) (lf 13893165199) (lf 3375385) (lf 101716705222823)) (node (lf 132503030849705) (lf 14832853147) (lf 3359063) (lf 132503030849705))) (node (node (lf 112161729912964) (lf 105565935583406) (lf 9076870067985174806694) (lf 10603749406)) (node (lf 123708011454623) (lf 14564237449) (lf 16712130791) (lf 14227767363)) (node (lf 1925293) (lf 16174948557) (lf 3424553) (lf 1925293)) (node (lf 483379) (lf 761941) (lf 3424613) (lf 483379)))) (node (node (node (lf 1335431) (lf 20804255794) (lf 1585320401457348688) (lf 3473779)) (node (lf 14161240211) (lf 141300197695665) (lf 1067481769849749676) (lf 15033172003)) (node (lf 125906229469349) (lf 5436448837) (lf 208914457788476) (lf 136353669906516)) (node (lf 15906218125) (lf 1531270608053633044) (lf 3375425) (lf 15906218125))) (node (node (lf 13221666949) (lf 4362575931) (lf 9445746396616225063072) (lf 3441021)) (node (lf 10134634630) (lf 1859779) (lf 62129856946225) (lf 116559507521576)) (node (lf 127004935774343) (lf 6376005711) (lf 3227907) (lf 16107044971)) (node (lf 62125695688745) (lf 22951903302) (lf 3244363) (lf 62125695688745))) (node (node (lf 2751537159) (lf 4362592315) (lf 56631493189671) (lf 9664225296)) (node (lf 6241296397) (lf 6912794631) (lf 811059) (lf 131953475846196)) (node (lf 101716705222793) (lf 1712209) (lf 3490073) (lf 101716705222793)) (node (lf 132503030833321) (lf 1810525) (lf 3490135) (lf 132503030833321))) (node (node (lf 113811198713999) (lf 1581121) (lf 876643) (lf 125354929586206)) (node (lf 319523) (lf 114362498449544) (lf 3080313) (lf 15301640259)) (node (lf 1532067) (lf 16174948497) (lf 3195179) (lf 1532067)) (node (lf 1482805) (lf 123160135155916) (lf 3408231) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 106115288703145) (lf 193520556802128) (lf 3375481)) (node (lf 3556941843) (lf 9445602264933595545760) (lf 7584211023) (lf 15435874339)) (node (lf 125906229436549) (lf 7315497029) (lf 25636356158) (lf 15772418144)) (node (lf 4228243495) (lf 121510330785989) (lf 3506497) (lf 4228243495))) (node (node (lf 2617319431) (lf 4362575925) (lf 1876069) (lf 3359103)) (node (lf 2293780) (lf 11953940561512599404548) (lf 1657386792527724592) (lf 15771959336)) (node (lf 1384489) (lf 7449862223) (lf 3350935) (lf 136355548954736)) (node (lf 35737416605713) (lf 136904298930389) (lf 3178833) (lf 35737416605713))) (node (node (lf 11342520455) (lf 532543) (lf 1612345298024710182) (lf 125353990062096)) (node (lf 1279072875734843404) (lf 15503777927) (lf 2023651) (lf 116561118134336)) (node (lf 828755251310133384) (lf 53331750395921) (lf 3522847) (lf 828755251310133384)) (node (lf 132504104607913) (lf 6241869909) (lf 3375457) (lf 132504104607913))) (node (node (lf 927837190414786694) (lf 175926223028272) (lf 1941613) (lf 131951999451166)) (node (lf 1368227) (lf 12175328519692063703106) (lf 140754200477912) (lf 1925187)) (node (lf 4094042157) (lf 696403) (lf 3375413) (lf 4094042157)) (node (lf 1387137825643986964) (lf 6510338127) (lf 3539303) (lf 1387137825643986964)))) (node (node (node (lf 2483200005) (lf 105565532881064) (lf 141302345474257) (lf 3473785)) (node (lf 3556941829) (lf 1597507) (lf 110620845065368920025317422) (lf 16107044899)) (node (lf 3154452519) (lf 14832738501) (lf 141303956250817) (lf 15301697636)) (node (lf 12819243183) (lf 990910679573217476) (lf 3227973) (lf 12819243183))) (node (node (lf 10134560903) (lf 532541) (lf 1603340847750348836) (lf 3473791)) (node (lf 1269787) (lf 14295801989) (lf 132507057660081) (lf 12080144436)) (node (lf 1333088032240467976) (lf 14966989007) (lf 3547567) (lf 1333088032240467976)) (node (lf 62126769446953) (lf 6376087635) (lf 3424597) (lf 62126769446953))) (node (node (lf 756683911430455428) (lf 516143) (lf 1108016365720846502) (lf 10940039198)) (node (lf 8191210140627843104910) (lf 14564253893) (lf 1859795) (lf 12885778496)) (node (lf 10994736881380318609442) (lf 16174948559) (lf 3211559) (lf 10994736881380318609442)) (node (lf 8855234388183685070992) (lf 6510321741) (lf 3514795) (lf 8855234388183685070992))) (node (node (lf 7674566190327676371080) (lf 106115691389105) (lf 7584194637) (lf 12080021539)) (node (lf 29140078370853) (lf 1925325) (lf 140754200232120) (lf 16643981379)) (node (lf 7315365933) (lf 679955) (lf 3522869) (lf 7315365933)) (node (lf 101716973625493) (lf 6510338079) (lf 3408241) (lf 101716973625493))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa12ac25504e9 0x176a39cc2cd07ee 0x145a39dc54b0c3a 0xddc1d6473d84c2) (w 0x1d0631685e48e7f 0x171c1d847438bfe 0x7d23a2c5470a82 0x171a3a3c1e50146)) (q (w 0x18e42c047498c72 0x18aa3a6c5470e97 0x1d462ec874f8c5a 0xf7c3a9c4130a0a) (w 0x138422f47558906 0x124c28a475789b6 0x1d6e3a485468eb3 0x1d7629d863d0a2d))) (q (q (w 0x101c185475f8b96 0x13441d647618812 0x1d960f2820e8ec7 0x18da3b3c3770719) (w 0x1dae31487698c72 0xddc202875f0759 0x2a415f83a28edb 0x1dc63a785fe8edf)) (q (w 0x7d23b9c4b10a0a 0x86c27e47758136 0x98c13281728eef 0x1de6219845284c7) (w 0x1dee36883b90d85 0x1df637283b90dad 0x13bc31b86390c2d 0x14ec30d84f08eff)))) (q (q (q (w 0x16ea2edc5db0a77 0x1b923c0c5c70c72 0x1e0e38d867901ce 0x154e2bd861d0aa5) (w 0x16b23c2c62d0b21 0x18e42eb45ad8c4e 0x134a3c4c6370f0f 0x13f2304c5410c12)) (q (w 0x18dc28b478b89ce 0x1e3e2c7878d8a82 0x17322bdc61d0af5 0x15da3c8c5f30c0a) (w 0x18b42de47938e96 0x1e1e3c385c68f2b 0x14222eec5df0bb9 0x18742df47978c66))) (q (q (w 0x1e6629e86408b7f 0x13c23cdc2b9073d 0x16f43cec5390c32 0x5ca3cfc377071e) (w 0x3d4085810f0e42 0x1e8e12b85168f43 0x163a3d2c21b09fd 0x14ec2c947a78c72)) (q (w 0xbca3d5c2770f53 0x163c13b47ad86d6 0x18a23d7c6370a82 0x1d2c2c747b18c72) (w 0x1ed60e681728f67 0x7dc3cec79d0af1 0xae41d347b783ca 0x1eee12b82768f73))))) (q (q (q (q (w 0x160410647bd8f52 0x1f060f281f68f7f 0x16c23e1c6390bf9 0x57c17b85730baa) (w 0x29c0f682028f8b 0xce619c85128f8f 0x15d60af85370ae9 0xbca3e4c3f90829)) (q (w 0x5ca3e5c2f10636 0x18b42bc47cd8302 0x1a9438080168f9f 0x1e9e3d386368e03) (w 0x1dca3d7c7af0a31 0x177c2e147738926 0x1f4610d84f88b87 0x18623e9c61d0c35))) (q (q (w 0x18e42f647d58f2a 0x57a3ecc5e30faf 0x1f0c31b45738ae6 0x14523edc4b50f87) (w 0xd1425447dd8f86 0x1f8619084c08fbf 0x197e32f8669002d 0x84a334c1d702b1)) (q (w 0x1ecc13a47e384ae 0x7d42bd862e8fcb 0x26c1f182430a12 0x1874317457b83ca) (w 0x1fa612b82748fcf 0x7d42bc85390b22 0xf8c284457983ca 0x1fb626285288fd7)))) (q (q (q (w 0x14223f7c4770a0d 0x95c10647f1879e 0x1fd62c782748fe7 0x164a3c2c7850c55) (w 0x12323fbc5670c3a 0x14fc2e847f98642 0x111a3fdc58b0766 0xfe41d547fd857a)) (q (w 0xbdc2d685f88fff 0x1d742c245ad893e 0x18742e545f9841a 0xeac3aec63d0b97) (w 0x18f430e85849003 0x200e30a852e8b0b 0x110c22381890919 0x6140c4815a900b))) (q (q (w 0x18742b34807891a 0xc40185ae8acf 0x18ac284480385ee 0x1d4428448098a72) (w 0x20360f281f29017 0x1efa407c6150b5d 0x133c10647bf8a82 0x204e0f2820c9023)) (q (w 0x99a40ac7890a2d 0x99e07080dd0452 0x1fe229ac5370a69 0x56c2238185097a) (w 0x12f610d810f088a 0x17941c584cd0871 0x173a29bc5390b7a 0x1fe62c485e58bbe)))))) (q (q (q (q (q (w 0x104a057c08d015d 0x175c209481787f2 0xeac2e3c5c70a82 0x206e12b88129033) (w 0x1d462828751082d 0x104a40ec6290a11 0x614260480b9016 0x1304247881f8992)) (q (w 0x208e3c285069043 0x842412c23904f2 0x120428348278ff2 0x20ae1f184129053) (w 0x1d3c2a4482d8bae 0x20c62578506905f 0x13e22a8c53f0aa1 0x6ac3dd483389ce))) (q (q (w 0x16fe2df862e906b 0x14be298852f0005 0x2ea298c3f91031 0xc5c282481980a6) (w 0x20e611f8274906f 0x162a2b5c53f0ad5 0x147c367483b8a7e 0x20f636386bd08f2)) (q (w 0x15fa41fc0a30f81 0x11dc282453f8a7e 0x15c62b8815e8aff 0x210628285bf0719) (w 0x5ca2d7c5af05ed 0x18143014843848e 0x150431b87a28c07 0x21162c982768c6f)))) (q (q (q (w 0x211e05e873b082d 0x2ea424c3dd0825 0x15223a6c2130e9a 0x2f41c7884b8f2a) (w 0x14b42958002909b 0xf761ee83928a57 0xe32296c2610425 0x213e2a485390b7a)) (q (w 0x15de1d787490aed 0x15a241fc377107e 0x21462a685698c0a 0x214e05b875b075d) (w 0x1e64289485586ee 0x209c1d747998b9e 0x2da42bc1e5104f 0x216e1c688599096))) (q (q (w 0x1fa442ec8090b21 0x152e30e854a90bf 0x24c05b48618b26 0x2196268821090c7) (w 0x4ca433c09b0179 0x21a6025813381ee 0x2ea435c3b909ed 0xee427e486d809a)) (q (w 0x219643283ae90df 0x2ea438c2c7088d 0x217a439c27910c2 0x14c243ac23f07c6) (w 0x162410884d107c6 0xfe41d885cf0a7a 0x1412298c11d0596 0x11e429cc5390c56))))) (q (q (q (q (w 0x173e1f185048a7b 0x15062a085810421 0x18ae1d887870829 0x2be06f80af01c1) (w 0x205a3c3c23f10bd 0x18e42b248178bae 0x9843b645818b02 0x21de23c85048edb)) (q (w 0x21e624082410a0d 0x210a43dc1bd04f1 0x5ac12548438492 0x1f0c259487d82c2) (w 0x1e4c0fa487f8a26 0x9dc3d982129103 0x111c19084448f67 0x215604e88549107))) (q (q (w 0x145a442c56b0279 0x10ea443c40504b6 0x16fc2844889899e 0x90c05283e70ece) (w 0x16fe3ee84b2814b 0x1f761d784cd08a5 0xa6c14b81c91085 0x2741f387669117)) (q (w 0x223624985128ecf 0x144a447c3e70719 0x187431e47db8fb6 0x139c21a84629123) (w 0x22563f385e69127 0x17b205ac84f0169 0x11e422a85070f62 0xd1425347b18866)))) (q (q (q (w 0x126c24e87c4909f 0x22661f38508912f 0x13f244dc4cd08ad 0x1874300489d8776) (w 0x1f12300c5f10966 0x120412e825f0802 0x1454289832f0626 0x17f431e84b50966)) (q (w 0x17b42f886390c3a 0x1166249812308b2 0x17b623c860108a9 0x17b2300c4930f61) (w 0x1cf22f6c4330926 0x18f428d47b1880a 0x12ca44fc5f10c3a 0x124c22948a18e86))) (q (q (w 0x229624984b29147 0x166c267858b0429 0x1ec444f864308aa 0x10ba10ac261080a) (w 0x18742f3458b86ca 0x224644885f08bcf 0x1b0436687610cc5 0xa740e982628ec3)) (q (w 0x18142f948a7852e 0x22a623c85068be7 0xa6a2f4c6050bd1 0x9244218263033a) (w 0xa740e882629157 0x1ac0d448ad852e 0x210c45582630392 0x118a455c8ad0492))))))) (q (q (q (q (q (q (w 0x186a457c11d0596 0x186e27585090fce 0x185a3f3c89b075d 0xf9c30d489b8e92) (w 0x13ac44d83ac9163 0x22d63bf85169167 0xddc27587d50719 0x1c3424987068fab)) (q (w 0x22e61bb8706916f 0x118a0cfc19f0f99 0x16f444747cd8086 0xddc27586190c5a) (w 0x226e44d84ea8b7b 0x22ee2828771096d 0x22f622284e10401 0x132245fc4e10409))) (q (q (w 0xc9c03348c186d6 0x14d629a80029187 0x2316116824d052d 0x115210ac4930429) (w 0x185c27548c78866 0x232e16b82f29193 0x23360df81bd0cb5 0x2b22ccc59b0b31)) (q (w 0xa6a056c0b1001a 0x17c2058c0e704c6 0x10d422e45f18c3a 0x155e2cd8556919f) (w 0xbb2468c3bb09fd 0x203c2cf48d38596 0xa7215bc2b705ee 0x145a407c24903a6)))) (q (q (q (w 0x11cc25448d5880a 0xb6e15582da8953 0x4d2164c2a90591 0x11cc253413581ee) (w 0x1236238848c894f 0x123a245c4710915 0x3d408d448f88e2 0x46607a81188237)) (q (w 0x67a3efc4730fbd 0x11cc427419f81ea 0x235e28e88d0909f 0xb42094c0ef0251) (w 0x3b408342d18546 0xad615082b4820f 0x42224fc46d093d 0x139c44e410981da))) (q (q (w 0x201e238880691b3 0xce2456c0e31159 0x11b444b43398806 0x22ae07188aa912f) (w 0x57a001c5330005 0x15bc0af45338ada 0x15b62d582f682bf 0xbda2b7c5b105ed)) (q (w 0x16d419d42f78b66 0xf062e983c08677 0x134a2d5c60b09a5 0x184c26945b18c1a) (w 0x16d630884d28b67 0xcea269c60f09a5 0x18b42d5433b8c72 0x150e30285428b57))))) (q (q (q (q (w 0x153a2d8c61d0b61 0x166c2aa454f8bbe 0x15162cd85448aab 0x15b2299c6250a65) (w 0x189c0af456d8c4a 0x156e30a855a82bf 0x16922cdc6150b3d 0x17542d0459f8c2a)) (q (w 0x16962ea85a68b43 0x15ba001c5d50005 0x16342b1456f8baa 0xc0618080168ac7) (w 0x5a156c2ad002d 0x1be400b42a98552 0xa7e14f80168b1b 0x5a155c2ab002d))) (q (q (w 0xbec00b42af855e 0xc1e183801685f7 0x5a2d3c6ad002d 0x1ba400b45d38de2) (w 0x177e36a80168bab 0x5a302c6fd002d 0x1bb400b460b8dea 0x183e36080168c1b)) (q (w 0xc2a00bc651002d 0x1a241854015802a 0x2e005830a8c23 0x1842008c0110615) (w 0x1a6c2c6430b8d3a 0xa7e343829e8b1b 0x169a157c0fb055d 0x1a542e945a78cfa)))) (q (q (q (w 0x175634685d48ba7 0x18122efc6850bbd 0x1a6430546058d42 0x1836348860c8c17) (w 0x5a307c6810c1d 0x11dc22440178c8e 0x184e3d482788c23 0x18561b582bd05e9)) (q (w 0x2c00880150e01 0x22240f9461d8e6a 0x18d4317853f0bce 0x189608184790a0e) (w 0x189e321883b041d 0x36445480cb0a09 0x190c31d85570e9e 0x11e420282610f62))) (q (q (w 0x18b613087648197 0x1b2231cc1ed0409 0x812323c6cf0926 0x1d7c39f4651821a) (w 0x1a760f1820e8d13 0xad2356c02d0401 0x1d3c45446c18b3a 0x6fc13c85910dab)) (q (w 0xdec1bc88028dd3 0x1bc642583928ddb 0x1bd60e881c902e5 0x10cc249812308a9) (w 0x1bf61fa85168df3 0x1ea61a8835505ed 0x231a401c0990179 0x6fc13c484b8246)))))) (q (q (q (q (q (w 0x11ac23684b29113 0x3bc076813c91b7 0x1cd437a865c91bb 0x1e2420946f58d4a) (w 0x1bf61e883f50dfa 0x187a46fc1e9041d 0xfd420948e18ad2 0x104a1e8c3d111c7)) (q (w 0x13441074815902a 0xf561ea88e291cb 0x25405b48e78f52 0x23ae091845691d3) (w 0x23b605380a9053d 0xa477c2570da5 0x10cc45148f1812a 0x4400a85de91e7))) (q (q (w 0x48410848f58016 0x11ac23684b091ef 0x3cc21d869291f3 0x155c06c48fb81da) (w 0x1bbc23c843881b3 0x173a2abc2a1054e 0x93414c48fd88f2 0x18643a788fc91ff)) (q (w 0x14415a490189e6 0x1422481c143087e 0x65428a4905846a 0xa841c549078326) (w 0x24c05e4909854a 0x16de2b685b69217 0x84a486c46f0875 0x1412487c1930322)))) (q (q (q (w 0x3b409f491188d6 0x5dc287491381de 0x120c1598536922b 0x245e11885088a6f) (w 0x6460ca8191118d 0x28602880a10179 0x10ec48cc5e90c3d 0x188a48dc43309e2)) (q (w 0x13c405d891d8aa2 0x24862198438923f 0x248e18a8319087d 0x13ca492c2510a2d) (w 0xcc42894927923a 0x2432494c3fd082a 0x5dc283490d88d6 0xc4154492b890a))) (q (q (w 0x24be02780ba925b 0x9d2498c01f027d 0x174a499c24f045e 0x24d600580150022) (w 0x2da48ac1791229 0x249c05b49378a9e 0x15342b48140924f 0x24b607a892c9273)) (q (w 0xfba47ac6e111e9 0x141249dc3a3063e 0x17ec24f43138626 0x24fe2cc87ba927b) (w 0x1e1648b87851265 0x1fde13b87f70281 0x9d248bc59904e9 0x24943e2478f8f1e))))) (q (q (q (q (w 0x218643080bc924b 0x24ce13b86370b1d 0x14144a0c8950871 0x79c107430f861e) (w 0xc3e241830e9287 0x10cc425833508ad 0x124428949458246 0x252618183ee928f)) (q (w 0x17da430c86104ed 0x208c13a494b9076 0x1efe3df85649047 0x16244a6c54f0165) (w 0x214642880ba929f 0x69442149518282 0x38c45688ab1116 0xd5e1ab8416834b))) (q (q (w 0x74e0e981cb02e5 0x222e07c80f50401 0x1c2c33581a50ca5 0x69432b48ab8d1a) (w 0x4430241a58e42 0x83a456c731002a 0xaaa4a9c58f0e96 0x1541794955814e)) (q (w 0x25662c7883892af 0x4ca31bc2570c6e 0x256e231845d0346 0xbca422c54b1089) (w 0x1b5a4aec05506de 0xac175495f90ea 0xb24175496185e6 0x24ce12b893292c7)))) (q (q (q (w 0x143a4b2c0a70745 0x1ab41014967845a 0x25a6091813c8d5b 0x84a4b5c1230bd9) (w 0x4e4259494b9296 0x4e6301843b118e 0x1e2620987890a25 0x1be42f9863f0a25)) (q (w 0x6fc4b5496d8926 0x25be1a084a692d7 0x114a4b8c9090dcd 0x20a4b9c331065a) (w 0x9e24bac085004a 0x5f408341b7836e 0x176e2ed841282fb 0x18824bbc2390a0d))) (q (q (w 0xf8c3a949798bba 0x25f628f84fe92f7 0x19a4bfc3b909fd 0x960418085004a) (w 0x2606204835d0859 0x21fa4c1c5ab0c75 0x5ac135487f8926 0xd0c16d426984d2)) (q (w 0x16fe23c85be84d7 0x112a3f8c22d0fe1 0x1043e6498588ee 0x175c3a483ac8f9b) (w 0xf8c2ed49878826 0x225644a850e8bb7 0x14c622e853108bd 0x14c24c4c4350885)))))))) (q (q (q (q (q (q (q (w 0x144a4c5c4e7086a 0xce419d498d892e 0xcee3c884528673 0x12c23c8c79108ad) (w 0x124c44687c38f86 0xed415e839e931f 0x1d243eb87dc9323 0x264e1a784b48fbb)) (q (w 0x14524cac36b0995 0x10cc21d49979122 0xfcc1be89869333 0x245413c498787a6) (w 0x1dfc28a4915847a 0x26761b5842c9337 0xefe1de83bf0719 0xa8c44dc89b075d))) (q (q (w 0x8a40cf499f854a 0x185a0cfc29d052e 0x7940fa49a18e96 0x269612b820e9347) (w 0x160a49bc9370af9 0x148421449a78b56 0xe7c01783a09353 0x161c2f984569357)) (q (w 0x1bc637880b6935b 0x8fc4d7c3e710bd 0x26ce1ed89089363 0x82410181ed1259) (w 0x23be4d488ee936b 0x10144dbc75f0765 0x26ae1dc89aa9373 0xa7a1eec09d07b9)))) (q (q (q (w 0xee44d583a10116 0x1d7a1e3c3c70796 0x26ae1fc83cb84ae 0x18a413988310a29) (w 0x16ac30485910c76 0xa9c15281e50472 0x12444c5483184ae 0x221c20288009377)) (q (w 0xeba400c2a50546 0x21224dec2a50546 0x27405b484987f2 0x26f44dfc5d10aa2) (w 0x24261f389089383 0xf1e1e389c10dcd 0x270e11683e30c35 0xf1c4e2c99f0dfd))) (q (q (w 0xf763ca83dc878f 0x13bc31185990fd1 0x13b448c84388fd3 0x95c30487f49233) (w 0x8e40f282a7054a 0x24263ca89088feb 0x1bba4e3c2d308b9 0x272607e8117087a)) (q (w 0x272e0f581ed018d 0x207206cc0d90ba1 0xa940f282390c12 0xa8c4dc481d854e) (w 0x3641d949b9854a 0x36620282a50546 0x273600a800b053d 0x10d44ad49cf86c6))))) (q (q (q (q (w 0x274e0c4811893a3 0x275615382a311d5 0x8224e7c369139d 0x714058419f833e) (w 0x89c1248843018a 0x31637b8687033e 0x258a0cfc2bd0745 0x8fc3f4422792c2)) (q (w 0x275e21a87fc92c7 0x1d7a4ecc2bd0895 0xa9415187ff07f2 0x1bc604e86f093b7) (w 0x3524eec2190d59 0x80a06ac1f50aa6 0x139c27b41f58432 0x90c04d80d48aa7))) (q (q (w 0x24ec1d040d583ca 0xafc4e480329277 0xee449d808f055a 0x1d0415382a10d0e) (w 0x154405d804d0b92 0x17442aa80d700c2 0x23b415182a5075e 0xf8c05f80d50d7e)) (q (w 0x272c0fa40618dd6 0x184116823f0da6 0x2fc06a86bf11da 0x1bfc1e386eb07c6) (w 0x79435f4061933e 0x254c13a408f8b56 0x155611f86d281af 0x1552476c22d13ba)))) (q (q (q (w 0x23b414f808b03ea 0x78c0f2822d0d7e 0xa9c15286090a12 0xf6c2e186330b76) (w 0x1bfc37386eb1366 0x273a030c061133e 0x260c3d141f58dee 0x79415382a507e2)) (q (w 0x1d6444884528aab 0x170e15382a30926 0x23b62e1878b0de5 0x1e8c3698219011d) (w 0xa942f785f30c7e 0x1554369408f854e 0x1aac10d821d0d7e 0x23e1f8808f13aa))) (q (q (w 0x24c35580c50da5 0xe3c4ea87a30d7e 0x1e542f9864103ca 0x17242e685e50b56) (w 0xedc20d86e70756 0xa94151808f09fe 0xfc428e82a70542 0x3161dd84f6811f)) (q (w 0x147404786f309ce 0x1b9c4df83ae811f 0x106e15282a3076e 0x155610c87870da5) (w 0x10941e780d50d7e 0x106c06ac51d017e 0x23e0fa808f11ae 0x362476c25711d9)))))) (q (q (q (q (q (w 0xcec4de40d984c2 0x13ec27386f30926 0x1b4a19dc2a70546 0x106c19d852111da) (w 0x27542a986f28677 0x1afc0f285ab0bde 0x87429082190d56 0x9da476c2a7054a)) (q (w 0x24ee2ab85eb0b32 0x124422f811d0f65 0x10d449f86430a2a 0x139c35581bf1276) (w 0x170c35f86f30436 0x23b436982570fea 0x23c37d841b0676 0x267c37f83c700c2))) (q (q (w 0xa9415183b280c3 0x7942da85e5011f 0xcee1f882a7054a 0xa9c15281e50b69) (w 0x16d61f683a6878f 0x1afa3fac2190d7d 0x20c436948ed878e 0x26fe12b85c2927f)) (q (w 0x12c24e4c51d09ed 0x26ca3a1c4390e86 0x86447647818f02 0x23b41e586d291db) (w 0xfe427384fd0bca 0xf2e15282a30ffe 0x23b60df82571275 0x1174098896f05e5)))) (q (q (q (w 0x23b421a88930f9a 0xb5c46c821b0d56 0x1afc49dc6fb09ce 0x148437d86d31062) (w 0x154c1e586eb0a3a 0x1e041d7406180c2 0xa9415183b90dce 0x1baa3c0c0610797)) (q (w 0x1843c088318776 0x1bec4df86d280c3 0x8423c0c51d0a42 0x3405549b39076) (w 0x2fc06c49cb800a 0xfc44db40bf8cce 0x1bec1b588d701aa 0x95c15282a30b86))) (q (q (w 0xdac19d842c81ab 0x36445186fa81b3 0xa8c0f284d30be6 0x13fa06cc2a7054a) (w 0x39c06c86bf0432 0x1e0405f80d50da6 0x18437986eb1062 0xf1c3fa86d2817f)) (q (w 0xebc4ed85e504ae 0x215a06ac2a50546 0x87435f86ab0246 0x36615282a30432) (w 0x276a19dc2bd0885 0x36436983c784ae 0x2fc03086f309fe 0xebc1ee85c881b3))))) (q (q (q (q (w 0xa8c06c83b90dce 0x36605f82a1054a 0x1b4c1eec3f90f45 0xa8c3ff875d0a3e) (w 0xfe444644d3854a 0x1bec3ff875d0f03 0x36415282a309a6 0x18603086f3017e)) (q (w 0x20e205fc0ab0745 0x36627786230b32 0x2712269c3e70de1 0xd94213406180c2) (w 0x1d76049879e8de3 0x193c04e80531099 0x1fd615082a501ca 0x2ea0fac01103e9))) (q (q (w 0x13448f47ff8aa2 0x20e63a489bc9063 0x7d2426c0111399 0x21320fac3630dee) (w 0x63c246484d8dee 0x228e1c2819e90af 0x109a4dbc435088d 0x101c42649bd8812)) (q (w 0x1fec31649cd8812 0x24fe49f86fa8ff7 0x25c24e7c51d0a42 0x1ee24b8c3cf07da) (w 0x270437380b70126 0x17242a8879512e2 0x1bea4b8c08f0ba2 0xfc44b845c38b86)))) (q (q (q (w 0x270611e882892e3 0x117c4edc11d0425 0x124437784e7086a 0x1d6428a88a90de6) (w 0x16443b4874b0e9e 0x95c11f82750b1e 0x147429086fb0da6 0x16ea4efc99f0dfe)) (q (w 0x1b9c04e83911072 0x277c21283cf07da 0xe4615082a512e2 0x1b4c41cc1e51349) (w 0x1aac10d821d0d7e 0x1bcc249845b0246 0x17bc15382a309ce 0xa942d985ab1076))) (q (q (w 0x199a153c1e5054e 0xa8c203845b8ff6 0x116a3fdc3f1054a 0xa8c3fd884d0812) (w 0x1f8a22dc3f1054a 0x48c04785d11076 0x86c10c86ab0da6 0x23e1f8845b0d7e)) (q (w 0x26c029894f0421 0x87c09180e90c9e 0x116e35f81e50d56 0x87436983cf1039) (w 0x1afc4cf86ff08b6 0x109421683cf0aaa 0xe442a986f3011e 0x1bfc27f899f0dfe))))))) (q (q (q (q (q (q (w 0x2734333408f933e 0x634246445b9002 0x24ec16989d0831b 0x13f410d86ab11da) (w 0x170c37984e70df6 0x1b4c4e786bf04ae 0x1bfc047851d0a42 0xf142134555933e)) (q (w 0x7b41c387f509ca 0xaf416086e7053e 0x199c2aa884d1276 0x1bdc21a88051002) (w 0x13f410d86ab11da 0x1bcc27386fb08b6 0x273c35f82570b86 0xe4428e85210da6))) (q (q (w 0x23e4cf86ff011e 0x201449d82dd12b5 0x87c4df88ed0de6 0x13dc27e85210da6) (w 0x1bfc37b836b0df6 0xb7609b808f133e 0x13da1c3c35d1099 0x137426f83cd083e)) (q (w 0x23c1c3806105ba 0x17ba16ec99f0dfe 0xfac37389d51212 0x136427383cd0de6) (w 0x267c37f806109aa 0xb76047838705ba 0x101c33382611371 0x23c16e833f109a)))) (q (q (q (w 0x86c3fd86be85bb 0x267c4e486fe870f 0x87449f86be8723 0x267c37f83910436) (w 0x1bfc27d82dd0d56 0x1ddc35f4391933e 0x267c37f8391139e 0x1afa1c8c2dd0d56)) (q (w 0x1aac3d284ff054e 0x267c37f839105ba 0x1b9c05286be854f 0xf3427f83eb0436) (w 0x18415386fb03ea 0x135416e86ab011e 0x267c37f839109b2 0x108c47785c280c3))) (q (q (w 0x23c030851d083e 0x1bfc1c884e70de6 0xe1c27f4061933e 0x18419f841d109a) (w 0x267c37f82dd0d56 0x106c0478365011e 0x155a030c99f0dfe 0x144c37984911316)) (q (w 0x17943a086410f02 0xa9415183ab0b92 0x23e03086eb07f2 0x29603083cb0dd5) (w 0x7d603083c70dd5 0x1bac05280d509fd 0x7d4369851f00c2 0x13e2030c08f0df6))))) (q (q (q (q (w 0x1844e2408f8432 0x29608e815280c3 0xbca06ac2bd05d5 0xfec20941f585a6) (w 0xa9e121861a854b 0x110a16ec1a10951 0xcfe26f844713a6 0x143a1c3c36b05e9)) (q (w 0xd3c2154391846e 0x1d8c10843c587e2 0x2c00a85d4878f 0x8021e5c70b0022) (w 0x1ed21fdc10f03d6 0xddc44d441b838a 0xd1402182da88b7 0xb2227cc2eb05ea))) (q (q (w 0x1f12017c02f073a 0x13da1cec25d04be 0xc408c44fb876e 0x15561ed87888a1f) (w 0x31a2abc3db1011 0xd9400842298452 0x2c45645c386ba 0x90c3f545c98e62)) (q (w 0x199e1f6879a8c9f 0xec1d746d389be 0x185c41d87490422 0x160446e46f38c46) (w 0x147434f81bf0fe6 0x20ec32183dc8eef 0x17941fc873e87bb 0x1a2c10885890f37)))) (q (q (q (w 0x1d242eb88488f6b 0x1fae1fc87e38e7e 0x21823fac8d90d2d 0x173a3fdc053037a) (w 0x11e447d85e90c62 0x200623c843a8bd3 0x19422f4c5e90d25 0x27449346518152)) (q (w 0x13bc48e80bc8d27 0x212602980bc903b 0x1fce07880ef0fe5 0x842426c4e30409) (w 0x3c407784f11342 0x13fc1dc87b490c3 0x1ff23dac0f101de 0x43c45e489b89be))) (q (q (w 0x1a8e43086a2915b 0x1452430c89f08a9 0x22f612b889f8b0a 0x1a0a46cc52111a1) (w 0x1fd23f9c8d90fe6 0x234428e869f0926 0x20ec32182570a2a 0x1fce46c86830fe6)) (q (w 0x1a0c10d87770cf5 0x3c407787f30432 0x3c41bb85aa8eef 0x1343d645ab81e6) (w 0x1a7c22b89130596 0x13ec27386970eb2 0x95c2d5868b076e 0x1a0c10d867b01e6)))))) (q (q (q (q (q (w 0x17cc2b485830432 0x84441d86430b0e 0x1ddc07880ef0fe6 0x3c4077821081e7) (w 0x3cc2f4868e8b0f 0x3bc4d986428b57 0xfe428940ef81e2 0x3cc34780ef0bd3)) (q (w 0x16aa33dc49301df 0x124433d86971316 0x3be079868f01de 0x1ed21eec3dd0b0d) (w 0x864077869f0a3e 0x1a0a077c0f30d1e 0x3cc34780ef07ba 0x91c1fd40ef8d46))) (q (q (w 0x13448540f3842e 0xf7627886230aa2 0x3b41fdc09b03ed 0x3c4077867f0f9e) (w 0x3be15e83a481db 0x160a078c31d0885 0x10ba076c58701da 0xbc22c3c36b076a)) (q (w 0xd0425445ab8596 0x10b233dc4c30996 0x2244446467f86e2 0xc9e19388568d07) (w 0x1b4a017c31f005d 0xed430a468b876a 0x14c627385308c2b 0xc3a29bc3e50a6d)))) (q (q (q (w 0x1a540d2430f8622 0x1a3e17c8948834b 0x118623084d708c9 0x119635d805d0cb9) (w 0x1a5e35d80570e01 0x1a7e076809911e1 0x1a8e09181e51365 0x6440cd87bf0279)) (q (w 0x15920c8c84b0246 0x1b4e09181e50a82 0xc15a837b0b65 0x10f421d801d062e) (w 0x4fc01c86a30bd6 0x1842b985a10da6 0x644219812308ae 0x212c236810303ca))) (q (q (w 0xe042d9419181da 0xad437685b286f7 0x3b418b85af0b36 0x14ac1bc86c08703) (w 0xc5c1c0837b0b66 0x1a8c2f5843d0876 0x212c236894500c2 0x48c22b813f0072)) (q (w 0xf1a1bdc0ed0866 0xeba1c0c74b0e92 0xdac215445786fe 0x2dc3ad873e8a57) (w 0x16ce40884548b43 0x24d2351c1a112dd 0xed421246d38e42 0x25e420b46ed86d6))))) (q (q (q (q (w 0x2a44aa475b89d6 0xe9416f83a08eef 0x7a410847b58eee 0xcc19280648f7f) (w 0x22544cc40658732 0x2c00a80168733 0x9ca3e7c6590022 0x1fce12b81e512a6)) (q (w 0x10ec18b847d0f89 0x144a3fac0ed087a 0x101428948118802 0x16a62d482d090af) (w 0x3b420084030f89 0x225626f83a49123 0x225a22cc0ed08b1 0x3b429a489781da))) (q (q (w 0x14be076852e8a6b 0x15ca001c0ed0005 0x3b42ba457381da 0x15c607685708aeb) (w 0x57a299c0ed0a65 0x3b4492415f81da 0x1f1607687c491bb 0x4a2076c0ed0739)) (q (w 0x15ca1cec0030ac2 0x245c32148ed8006 0x6240c084c491df 0x10cc24988608303) (w 0x2c008860c90c3 0x1152478c717002a 0x23ee3eb8211099e 0x188c30b89099076)))) (q (q (q (w 0x245e08181f69227 0x1f144cd81991025 0x8cc1f283d701da 0xcbc258491d8482) (w 0x1da424b8513124b 0x24d630f86030c2e 0x24ee1fb83f30b5d 0xe9244cc74f1131)) (q (w 0x159c31e43a58152 0x124c0918515027a 0x24fe07e84448acf 0x11c441987290ace) (w 0x10141d6494588ea 0x253e41d87649293 0x254e23a84730a61 0x254c4aac3bb0e2d))) (q (q (w 0x25c61dc870a92a7 0xa0c13f895309fd 0x11cc1b584c092a7 0x11c419d497988e2) (w 0x764398433b88ea 0x253c311498b8cb2 0x254c39a824d09da 0x4743ab8200929f)) (q (w 0x11cc0a1814101fa 0x1d5e39a84f311c2 0x1d5a470c69d0401 0x75c3e786b700a6) (w 0xc1417f81ab03b2 0x253c366827f0612 0x20023abc95304f6 0x83c07e86d3099e))))))))) (q (q (q (q (q (q (q (q (w 0x188c41d88e10676 0x1cd427586190e82 0x9fc17f83050612 0x1cc44a786cd049a) (w 0x1d5e4a9827b0eae 0x200622f804b08b9 0x16f2470c47508e6 0x167c16845bd8126)) (q (w 0x16f4101499f8b5e 0x254c39a827b04fe 0x1d5c385894f0d9a 0x83408e845e8b7b) (w 0x11cc27886231076 0x78c26d824d08ea 0x16f62de89530e6a 0x1d5e27688850c45))) (q (q (w 0x1452409c1231025 0x14c4c54885912e 0x48c4cd81410926 0x188c2b5824d0356) (w 0x253e2de872909e2 0x1ada4a9c7690eb1 0x1d6439881d7129e 0x93427586170ed2)) (q (w 0x16fa4a7c5bd0e52 0x9340d5898b8926 0x8024d9c5bd0e52 0x78c36689dd0236) (w 0x15943a5820d1026 0x1adc0b381230282 0x1adc0298437049a 0x1cc40ec81d70f9e)))) (q (q (q (w 0xc2413f81ab1366 0x16f439482ff060a 0x83613d894f0e6a 0x9ee249889f0ec9) (w 0x1cc422287a10d9a 0x11c40b8816d03ae 0x16f4394824d08ea 0x4f22dec20d0e42)) (q (w 0x204e23a8471127e 0x110a44fc24d1289 0x1cc426084ff05ca 0x1c842de86b7113e) (w 0xa0c4a78735041a 0x11c423981ab04fe 0xb9427f420d88ea 0x1114260850f0432))) (q (q (w 0x11cc0b3851f0886 0x25a213fc47508e2 0x3f427586230ad6 0x11d423881ab088a) (w 0x9fe13f87350d6e 0xd6a141c8130d6d 0x48c14145b78b6e 0xa0e35b87210356)) (q (w 0x14842dec78111e1 0x1da430f84f30e6a 0xbfc14185650ad2 0x9fc3988309060a) (w 0x38c33a42838e42 0x144c11683ff052e 0x1da41ed84930c36 0x1cd438584eb0c2e))))) (q (q (q (q (w 0x1fc63f88296913f 0x124c25a83c50a25 0x1d3c3b486030fe2 0x13c430c86170c3e) (w 0x1cd444f871701d2 0xe2c01082b6878b 0x11a41bb87d51022 0x10ac1e784930dee)) (q (w 0x11fc1a783f1065e 0x124c45284b50a26 0x185c3b486190f2a 0x1cc4278861f0c06) (w 0x1da42de87350e16 0xf1414684f10c2e 0xc2418282ff0356 0x5b40b381df041a))) (q (q (w 0xa0c390827f0e62 0xaf422440218e6a 0xf163b48780851b 0xed421645bd8c2e) (w 0x144c25a83f1069e 0x185c30f87690c06 0x1cd439880e909da 0x23c42de84ec8f03)) (q (w 0x1cd401084930f02 0xc2418282ff0356 0x1cc40b6816703be 0x86141872104fe) (w 0x77e38583f90aa9 0x12043e245bd8676 0x1cc424985bc8f03 0x204a13fc72104fe)))) (q (q (q (w 0x48c0f282110b02 0x1c5c46882190d9a 0xa0c35b81ab04fe 0x231a010c7210042) (w 0x1f5c1c082130a22 0x14c0a085650e96 0x1cc40ec87cf0246 0xbfc0d581230bda)) (q (w 0x8435b8309060a 0x1c2c1da87168043 0xa0e288821284ff 0x1d1c051891d0725) (w 0x112c3fe82b10e16 0x12d41a984790e42 0x14fc3ca8603114a 0x188c30c861f1076))) (q (q (w 0x11c4234849309da 0x1b3439a86f708ea 0x6ac0a48217043a 0xc2418281d50f9e) (w 0x840eb873105fe 0xee40ef88f08b03 0xc1417f84ff0776 0x10aa0efc4930612)) (q (w 0x215c33a80e70fe2 0xfc41a783590e2e 0x1da4301888d096a 0x186430b861f0e9e) (w 0x77c39a849309d6 0x1f3c0eb87310b02 0xbfc184830503aa 0x77e0d5820d0042)))))) (q (q (q (q (q (w 0x23c41ac83f90fb5 0xc2418282ff0a42 0x8c0fc45bd8926 0x1f543cf8503056e) (w 0x1c2c36680a3077e 0xd4c390833b115a 0x229425a847908fe 0x1e543b48603111a)) (q (w 0x186430b861f0a7e 0x16f439a84eb0c46 0x124c37b847108d2 0x16040ef828b0e62) (w 0x840ea81d70f9e 0xc2418282ff0356 0x842a987288043 0x7e6074842e83bf))) (q (q (w 0x1c5c29083bb03bd 0x1ca423a84730a62 0x264c21641df8042 0x19d410780e70a22) (w 0xec43d884d107e2 0x1d243b48603075e 0x188c30b861f1076 0x1dc057435389de)) (q (w 0xc140b6813303aa 0x1240704581841a 0x19d40738581008a 0xf1c3d885bd87e2) (w 0x20ec3a48769023a 0xb2c311861708c2 0x1ca40d5835309de 0x1cc4239820d0042)))) (q (q (q (w 0xd4e0ef873512f2 0x4743cfc2cb08c1 0x185c3a483810762 0xd4c47883f909de) (w 0xc1418481df0e6a 0x11cc010872905fe 0x4741fc838086a7 0x9fa3e7c47308c2)) (q (w 0x1d241d8845b07f2 0x1cd416584eb0c2e 0x16f438b427f83be 0x20ec3e783810a5a) (w 0x47427886230c2e 0x1ca41a9827f08c2 0x1cd4239820d0042 0x14c0a0427f83be))) (q (q (w 0xd4e29a85a88283 0x16da2d4c3cf0a09 0x1bdc23483d707b6 0x16f623c84b28b6f) (w 0x83c29185110e62 0xebc1fc84d10e2e 0x20ec3a486030762 0x13b431186170c3e)) (q (w 0x116c385833b0da6 0x9fc0d584610596 0x1cd4010872908e6 0xbfc182830903be) (w 0x1d5c08186cc88b7 0x6ac369811b0402 0xc240ef873502ce 0xa3c14582ff060a))))) (q (q (q (q (w 0x1426d811d04fe 0x1adc22d816d0266 0xac43ae820285ff 0x1114221870b0232) (w 0x4cc00282ff0676 0x11c40b6816709b6 0x1cd413f828f0516 0xbfe22d847503be)) (q (w 0xbfc184c8e10265 0x84394816d08b6 0xe041f8858085ff 0x19d4148811d025e) (w 0x9fc3b482ff0f62 0x2ba22dc0210e52 0xb5c1d8807707e2 0x19d422d84610596))) (q (q (w 0x5b43a487690f62 0x83417f81d50522 0x84394847304fe 0x77c39a88c9060a) (w 0x111428784428043 0x1de23a847102ce 0x1c5c28e83710981 0x11c42398531015f)) (q (w 0x6ac3de41d588ea 0x1cd4106c6e103bf 0x840ed81dd03aa 0x24ca0eac16d02ce) (w 0x26ac1d8427f87f2 0x1e84222429187f2 0x11c40b8816d0e42 0x1ef439a417188ea)))) (q (q (q (w 0x11d4239853105ff 0x8437087170356 0x116e47283ae860b 0x185c3a486231076) (w 0x836010820c8a1f 0x139c22f81471139 0x11d4239820d0e6a 0x41a0a3c30503aa)) (q (w 0x5fc21d401f803e 0x66c3e241d582f6 0x8341dd8734860b 0x1b840d5827e8b03) (w 0x160438b87578042 0x1d764c587308b03 0x6ac36682370fe5 0x1d7211bc0210dc2))) (q (q (w 0x13fc13f87170a3a 0x95c11b821b02e2 0x51c39486e10356 0x8410687350b02) (w 0x11cc3ab80ae828f 0x51c0ee81db08e2 0x2be0b6802102ce 0x1b8405781df0e69)) (q (w 0xb3c3f340218042 0x51e2ad8570815f 0x17ea0b3c4db0401 0xed43d641718aea) (w 0x11d4238844483b7 0x139c184845e83bb 0x26643ec819083bf 0x11cc0ef41918206))))))) (q (q (q (q (q (q (w 0x6420b6c47502da 0x11e431282410466 0x1ca403b87210323 0x87436686b702da) (w 0x1f943b241df8432 0x1b34106c23904ae 0x1cc40ef86e10436 0x11c423980210986)) (q (w 0x1c8407e81dc846f 0x1ca409185ed0ace 0x8dc35b816d037e 0x1cc40ef86e104ae) (w 0x11c423980210986 0xc262a380b6846f 0x18f42e5873f12e1 0x1ca424983f90bd2))) (q (q (w 0x130c39884750a62 0x13fc23884730042 0x8dc468455b846e 0x266211bc55b0e2e) (w 0x54c39080fd08f2 0x47409186b70676 0x20ec01087630422 0x172c31d87410c86)) (q (w 0xfe424985e90c7a 0x11d423985310e52 0x148438b851f0e62 0x1554385455b846e) (w 0x1ca424983f90ab6 0x11cc29087170a62 0x8dc28f873108ea 0x147c0ef87308aab)))) (q (q (q (w 0x14620efc555046e 0x95c4d587630c4e 0x3f40a9451987f2 0x9ee12b827a8aab) (w 0x11cc22f811d1035 0x1bf4442455b88ea 0x14dc3b4891504ae 0x17642eb85990e9e)) (q (w 0x13141a784170bc2 0xf6c29487290f0a 0x11c4239840d0a62 0x8dc01086f708ea) (w 0x21bc38581df0dc2 0x1fb229bc4fd12aa 0x1c8422183bb05ca 0x11d423884730a6e))) (q (q (w 0x13f40ef82370042 0x1d8c22885f885cb 0x14641fc89ab0522 0x155421d451984ae) (w 0x11e44c581bf0d6e 0x18ec3a080210866 0x43c0ee45378eb2 0x48c39086cd0d6e)) (q (w 0x84c08e853704f6 0x1cc43ac86431076 0x95c28c87170a3a 0x8dc17284e70e52) (w 0x1b82172c1df0dc2 0x14c439481df0a32 0x262a29bc47508e6 0x1adc12b8729037e))))) (q (q (q (q (w 0x77c370821b02da 0x1c5c28e873105ca 0x1ca22aac2370a6e 0x20ec2ad858184f6) (w 0x1b3411c88a90c6a 0x13d40ef86e10aaa 0x1c5c28e873105ca 0x159a2aac2370a6e)) (q (w 0x1adc12b8729037e 0x77c370821b02da 0x1c5c28e873105ca 0x77407e82370a6e) (w 0x16020b6c5550e42 0x1b3403b814508be 0x155439081dd02da 0x14dc38b851d0e62))) (q (q (w 0x77c37082e509ea 0x1de23a8473046e 0x4e20a2c2430c49 0x18bc31887d70bce) (w 0x1f1209cc4330c52 0x9c43ac416d844a 0x17f431f88a90966 0x17bc3eb85f30e9e)) (q (w 0x1f120eec49308f2 0x189a0efc47d08f6 0x16143ac42378ec6 0xb961f1875a84e3) (w 0x8423884730985 0xb408c44758e62 0x13d61fc83b088f7 0xd3c03b82e50e69)))) (q (q (q (w 0x11c42398021098a 0x1cc437085230e2e 0x15563a7864e8a6f 0x5f621e817d0871) (w 0x11d221cc3d30825 0xdac29345378a6e 0x842388473098a 0x14dc398807704de)) (q (w 0x1dc17f447188ea 0xbfe23886b7037e 0x11d63e282251335 0x5ec0a180530b6d) (w 0x1bdc23483d70f8a 0xf940b645278622 0x12bc282850707ae 0x11a445a8513092e))) (q (q (w 0x5b603b87350dee 0x14de03b88b10e69 0x156e3e2809d077d 0x159e37b8469044a) (w 0x160623f83e50a09 0xe322b3c5670a6d 0x1f141bc83c10192 0x120429b8503044a)) (q (w 0x22d43e986f708d2 0x1e5428984970932 0x13cc30b87690c32 0x32623880770e6a) (w 0x141c25b82250a4d 0x3221bcc4710a0a 0x126424b837908fe 0x1d3c2b588b50a26)))))) (q (q (q (q (q (w 0x187c30186170ed2 0x1cd427986230c32 0x156a064c47100ee 0x126429b8503120a) (w 0x11a425b84b50902 0x187c301874f0dee 0x11c427986190f2a 0xde606480770e6a)) (q (w 0x97c37b84690ab5 0x12b44cd8537044a 0x13cc30c87950902 0xf0603b873508e2) (w 0xf04281c3e70a09 0x13cc30c874f06f2 0xde606480770e6a 0xf0619784970969))) (q (q (w 0x3241e0858106f1 0x186430f86030e9e 0x11c403b873509e6 0x11e419d87208193) (w 0xf643e2433b88e2 0x91437b846906f3 0x141c25b82250622 0x126424b833b0a0a)) (q (w 0x1da43a788b50a26 0x186430f86030c2e 0x11c403b873509e6 0xcec38544b58e16) (w 0x149e35b80c90677 0xc4411a82450f89 0x12cc25b83bd0932 0xf0429385050a0e)))) (q (q (q (w 0x1bdc23480c9096a 0x186430f86030e9e 0x11c403b873509e6 0x100c2b340c98d6e) (w 0x5b4257847f1336 0x1da43ca81b5035e 0x13cc30c874f0c2e 0x140c23880770e6a)) (q (w 0x1cd427986190e9e 0xef4076416d80ee 0x6d437b84690c36 0x12bc289899b08fe) (w 0x13cc30b87690192 0x1dc39a84710d6e 0x2f402880028783 0x15cc497869f11d2))) (q (q (w 0x1bdc23483c1044a 0x266c0da81af0aa2 0x13cc31180c9095e 0x1dc39a86b708e2) (w 0x1da425785130806 0x1dc39a84f30c2e 0x14121e0c0c908e2 0x13cc30c874f07b2)) (q (w 0x15ba25ac0770e6a 0x8942b984b507d2 0x6bc37b8469116a 0x141c2828935036a) (w 0x1cd427986190e9e 0x12d635b847100ee 0x109a281c2350f89 0x12d41f883b506da))))) (q (q (q (q (w 0x5b438583c10b52 0x3240e0865901d2 0x18643a782ff0dc2 0x1cd423886b709e6) (w 0x1ea2064c71700ee 0x94412c875b0aea 0x9dc1e8817f07b6 0x166437b84690c26)) (q (w 0x13cc31085dd0c46 0x5b603b873508e2 0x11c420784ad0a25 0x15c4090852e85ff) (w 0xf4612e85148783 0x12d603b875b0e69 0x19644cd80e311fd 0x1b8425a8359095a))) (q (q (w 0x1034292802102da 0x19d430d822d0956 0x17741ed82ff07fe 0x13cc30b87690c42) (w 0x5b603b873508e2 0x5b40d784af08e9 0x186c17f83f507fa 0x1da437b846907b6)) (q (w 0x13cc31085dd0c2e 0x11fc24080770e6a 0x1d3c2e7833b08e2 0x1adc06484f30c32) (w 0x1412064c0770e6a 0x8cc283416d877a 0xa660738298835f 0x11cc44684610e51)))) (q (q (q (w 0xec4165811d08e2 0x185c3a487690702 0xbfe03b873509de 0x20a219dc7691119) (w 0xdc43243bd845a 0x57c2af40398072 0xec09481e707eb 0x266c109820f0932)) (q (w 0x95c4e0850f0eb2 0x11c4064813708d2 0x188c41d80770e6a 0x185c3b486190e9e) (w 0x3b41de829287ff 0x8437b8469049a 0xec09443bd88e2 0x1d644cd82130932))) (q (q (w 0xbdc2b183bd0a1e 0x32409b86f708d2 0x20ec03b873508e2 0x1da430c874f0c46) (w 0xbfc20084030c2e 0x80c126869c877b 0xffc27944738526 0x141a1ffc0770e6a)) (q (w 0x11cc1de822d08fe 0x84202867501ce 0x188c41d847105fe 0x32410b86190e9e) (w 0xffc37080b70126 0x188c2a887170d9a 0x8603b873509e6 0x11fc28283110961)))))))) (q (q (q (q (q (q (q (w 0x187c30186190e9e 0x32443c80ec8193 0x11a420184010a22 0x1d3c23882ff0dee) (w 0x188c41d87650c32 0x1dc39a84f30042 0x1de1fa81288043 0x8601083f905fd)) (q (w 0x94612c82510ae5 0x105217fc371098d 0xf7c1ab43bd91ce 0x2be09380ae86af) (w 0xeba093c04f0171 0x144a1fac535059e 0x141a1ffc333066a 0xacc1c54469890a))) (q (q (w 0x11c602981428567 0x13c1d7803b027d 0x11d612b851488e7 0x2e4199801d056d) (w 0xc5439f83bf075e 0xade1bb838d071e 0x14541c6c4510425 0xefe199835304ae)) (q (w 0x24c2234c23d08d1 0x11bc30440198032 0xcb419a84b088df 0x12be1128516865b) (w 0xb4225ac3450981 0x840b944c78246 0x98e010826282e7 0x201225ec0210979)))) (q (q (q (w 0x8442145258042 0x14de01088208a4f 0x2c22adc021114d 0x8400540b18042) (w 0x4601080108017 0x74a00ac0210029 0x8420d41d38042 0x8601085c28837)) (q (w 0xa4a2b1c20b0c11 0x2c30745678356 0x16a6074867e8b03 0x148c0eb880f0161) (w 0x5400885808b6f 0x2c00a85a68b03 0x17be219843c8b87 0x5ca2fcc10f136d))) (q (q (w 0x73e0aa81c7039e 0x170a2fdc31d05dd 0x13e446045c38022 0x106c0ad460983ae) (w 0x1452079c10f01e6 0x1264259441b8932 0x159e12685668c4b 0x2232313c84f08bd)) (q (w 0x1b22327c5e50c82 0x196644685131376 0x210233ac7711151 0x11e433fc3e7013a) (w 0x128e251845e8d3b 0x223a35bc791075d 0x1b361bb809d10b2 0x216a370c4090c39))))) (q (q (q (q (w 0x179415b46f7813a 0x160c2c487950a9e 0xbf617e840a856f 0x18a22c1c51d09fd) (w 0x241c31246fd92a6 0x5d60ba84b28c4b 0x2960d580fd0149 0x1c2e0f389830a29)) (q (w 0xfdc1a882cd0c55 0x111415d818c86a3 0x135c0b384470c57 0x1c5e087889d11ae) (w 0x1e02173c2e70979 0xf9c05a44bd88fe 0x121444840b5809a 0x1ca642280ba8e43))) (q (q (w 0x9da37bc3770ded 0x1e4c3b241b18362 0xb6a398c2570e8e 0xcf617882f5067a) (w 0x111a39ac49108c1 0x265c463475789ae 0x1dc60ce81348ebb 0x1f123c0c11d0421)) (q (w 0x105a1ebc3e507ae 0xda421743e586b2 0x1e461dd899c8f0b 0x1e4e07a80f702a5) (w 0x2123d0c2cb0e69 0x51c08447a980da 0x51e3eb837a8213 0x12941a4834b04cd)))) (q (q (q (w 0x178c2b5814686f7 0x10cc081843b0bd6 0x24e405c414783ca 0x1f3e25084608f7b) (w 0x111a3e9c0e70cc1 0x2232160c2c1022e 0x189c23147d58c86 0x8860f782208c4f)) (q (w 0x271a3e7c2d30f9d 0x67426147d98942 0x4743d0419d8346 0x1e8645089988987) (w 0x7ca3edc7f90759 0x14743c840ff81fe 0xd4e151835283e7 0x267a079c21701e5))) (q (q (w 0x85c2db47918546 0x12f623584bc8b6f 0x1920efc46b03bd 0x97438540658736) (w 0x1c2e48687f488d7 0x1c5a151c2a3077d 0x90c44c43bf8436 0x16de07385b68e2f)) (q (w 0x1e42370c4070dc1 0x30411547e58242 0x15062a085468183 0x209a167c2cf0765) (w 0x224a35bc6b7099e 0x1be23f3c2d70262 0x1ca23f6c1231296 0x134177472980a6)))))) (q (q (q (q (q (w 0x1f6c29647f18176 0x161410947db880a 0x152c01c80ba8b0b 0x163c2c9874b0e92) (w 0x1fd61ae89bc8fe7 0x1e422d5c2b10b55 0x1d1405b47f9866a 0x15442f087c88e8b)) (q (w 0xb41d347c9817a 0xb1e1638871100b 0x382182c3350609 0xeaa409c40900da) (w 0x6e412847998f32 0x8bc11d85728373 0x9d40dc8278845f 0x12443cf850e8373))) (q (q (w 0x276c3b4851509de 0x1e7e464823b8e96 0x57a40dc37f0739 0xe742af837f08de) (w 0xe40bd82250252 0x2e44d181970036 0x14fc3a487650422 0x188c30b883b0aa2)) (q (w 0x1840f287b709de 0x65e261851282bf 0x206a1cec4f50702 0x1e341c083ad04be) (w 0xe72237c0610e92 0xe761fc87490ed2 0xec1d843098612 0xbf617c82fc8abf)))) (q (q (q (w 0x206e03d85450bc1 0x1d241c0855f08dd 0xe0c18582aa88df 0xb5c15f82b9070a) (w 0xbcc17a83a105a6 0x3dc156455f8772 0x137c1c284630f9a 0xe841d3802b05c2)) (q (w 0xae27383b90abe 0x10042afc37d0759 0x6fc0e186489043 0x192446686b88c93) (w 0xc6c1a080109053 0x21062ba893c8637 0x13c2421c383073d 0x59413648459226))) (q (q (w 0x6448b426d82c2 0x26642f5856b0a7e 0x48c0f28103028e 0x84426689ac8033) (w 0x1e042314147904e 0x1adc26881468bd7 0x1ade0498926828f 0x51a3c0c09b1345)) (q (w 0x154443341478246 0x2aa413c4f10c46 0xd9421240898112 0x22043b24425876a) (w 0x216618582ac8ecb 0xd8e1b184090859 0x105a432c099016d 0x8dc28b43e187c2))))) (q (q (q (q (w 0x1d7e13082378ebe 0x92433c2bf0749 0x119a012c0830316 0x222c340418b89b2) (w 0x1d7e202875e90f3 0x200a1aac35507c1 0xb343bc43e180a2 0x66c24f4495892a)) (q (w 0x137c224449f8a26 0x13940fe80ee8ef3 0x8bc12981b083fb 0x6e20d8c56f0372) (w 0xb2c2f541b9845e 0x7d61b081f489cb 0x1ea20d8c3550361 0xaf4177436186c2))) (q (q (w 0x13341d484528bd7 0x6760ce866888a7 0x1ff23d4c00b0559 0x1aa2401c0f501f6) (w 0x1a7c11747d38fa6 0xbd402182ea845f 0x1da42b185149103 0x2dc34f81b8910b)) (q (w 0x1a7e44d89908373 0x1f74445c5110761 0x13cc30b850f0e92 0x5360a682f4911f) (w 0x37a238c1c108e1 0x934233834b0692 0x84410780c7023a 0x78c27081ed03d6)))) (q (q (q (w 0x95c11d41e389b6 0x226643180ee88cf 0x25da44dc4a1119d 0x1dfc289489d8ed6) (w 0x79c25e85068eff 0xf0608f83c0897b 0x227e20383eb084d 0x115407e84310889)) (q (w 0x4f62b485f3027a 0x115612f81250eb9 0x117e22f886908b9 0x156c058824703a5) (w 0x135c2924247901e 0x1d76029881c8ab7 0x1e02407c7411241 0x219429a47818486))) (q (q (w 0x164c3a5854b11be 0x3a404248698b1e 0x229627388ce9143 0x21c207fc24101fd) (w 0x1f12120c117117e 0x268448748a787d2 0x23b2456c7ab09de 0x219405d81e7006e)) (q (w 0x1544456820f0426 0x13bc311883b11be 0x14ec3178506806f 0x1d960f287648a77) (w 0x162a456c51d0aa5 0x3d4441458b87da 0x58c222848d01f6 0x142a441c0fb01ea))))))) (q (q (q (q (q (q (w 0x13cc30c874f07c6 0x3c00980090e02 0x8b410348b188f2 0x3d407c86811162) (w 0x24ec45948b18126 0xf7c26682b50b36 0x1a1c29c843f0876 0x14ea21fc7410d36)) (q (w 0x13cc30c843f03e2 0x11e445880a3013e 0x3c00980090e02 0xbdc1e9850483e3) (w 0x3bc1ba873907ea 0xc34191874f0e92 0x11dc24686190c2e 0xaf4305844909de))) (q (q (w 0x27c04b85d513ae 0x2400981630146 0x1a1c07d80f5001e 0x1122051c0930d36) (w 0x8b407d82bd0fde 0xfd607a80f9040e 0x1d3c1fa85570d19 0x81c11684f30c32)) (q (w 0x7c434a80a30d02 0x3d407c84ab0126 0x3c00980090e02 0xac430885048147) (w 0x3ec07a83db0726 0x112423b85ce83e3 0x1d3c0f885d5057a 0x3d427586190f2a)))) (q (q (q (w 0x4c004870101f6 0x1862051c0a3001e 0x1a520f8c4f30a72 0x1d3c2e740a38146) (w 0x28a1c9c4f30c32 0x4c00487011202 0xf8c4b340a3801e 0xfd607a80f90402)) (q (w 0x55c3c9805d03c1 0x9fe0df827e887f 0x1112224c5190c15 0x174a29cc0fb01ea) (w 0x24009853908f2 0x10fa29cc477001e 0x5a407b80f502c6 0xfee0f283fa887f))) (q (q (w 0xfd4049882f016d 0x3d407c8219040a 0x21fc3c5869887eb 0x1e4c2ea81ab0772) (w 0x3c00480130d9a 0x28c10e83f90146 0x14c4427895a8aaf 0x169c00c869909ce)) (q (w 0x3ec00780090026 0xfd4307855702d2 0x12ac44185390ba6 0x28c00780090026) (w 0x154443681548033 0x141c41286350356 0x86c30780f701ea 0x14e4374867d087e))))) (q (q (q (q (w 0x12ac05188830ba6 0x3c00480190bbe 0x642ef823f0026 0x6600780090026) (w 0x28e290821d11a1 0x13ec165883f0d19 0x3c07d84e712b6 0xfd40c8860a87eb)) (q (w 0x86430781030a42 0x6434880a30b4e 0x13fc009800f0012 0x6434885210776) (w 0x3c00480130ba6 0x189a00cc4ab1106 0x5a407d80f70956 0x92c43c419189ce))) (q (q (w 0x169a0b7c16f02c6 0x182c0b7821b12d6 0x4c00c85df0322 0x92e0f7800f0012) (w 0x11e424986750965 0x64413d860a87eb 0x2400980190bbe 0x4c125860f001e)) (q (w 0x1a5200cc00f0012 0x6625580191106 0x1a520c8c3eb0851 0x3ec07a88a9051a) (w 0x1d3c116850708ee 0x6438084eb0c32 0x3ee009800f0012 0x3d407c8863040d)))) (q (q (q (w 0x3ec27686230aa2 0x6438086930baa 0x3ee00780130012 0x9e2125c3cf10bd) (w 0xfac18542798386 0x14fc3c0427b87da 0x183c146c4ed0c46 0x2400c870101f6)) (q (w 0x129a00cc00f0026 0x3ee231845d0346 0x1492185c83b0fa9 0xbec15482af0956) (w 0xdb400b443f8032 0x10fc0a285d28a63 0xfde1fb87c4828b 0x10541e981b30376))) (q (q (w 0xd641f28357096e 0xf7c1e983f68367 0x12dc3ad8415032a 0xd3c17741958962) (w 0x5c02e82ab0552 0x18643a781af0366 0x18842ee861f0c06 0x163414f847909e2)) (q (w 0x5160a285a70032 0x51425b892b0329 0x18842ee829f0b1a 0x1d3c0d7861f0c06) (w 0x23c423c84f10c32 0xc1c1dc83b50e02 0x51600c82fb0602 0xdca055c1ef0155)))))) (q (q (q (q (q (w 0x65617582f100ba 0x7bc15682a9017d 0x149436940bf8032 0xabc25580bf028a) (w 0xbec18083070552 0x1b342ea40bf8032 0x51205fc0bf028b 0xbac0ca841f073e)) (q (w 0xaac15484ab0f4a 0x6417d8301055a 0x51205fc0bf0c1e 0x174a05fc0bf0772) (w 0x186425585250a7a 0x17541da88f107c6 0xabc15484eb0d9a 0xc0418380bf0e02))) (q (q (w 0xe8a0a2c01905f6 0x1b342ea81450d6e 0xab415480bf0e02 0x14c417640bf8032) (w 0xfbc40e804d00a6 0xaa418383a30126 0x169c15682fb0556 0xfba0a2c6930baa)) (q (w 0x6417d8307076a 0x1a4c2ea80bf028a 0x1adc07741458032 0x1a4c2ea82ad028a) (w 0x21dc2e941458032 0x13b430c874f028a 0x656273895a828b 0x18a43eb86f90c16)))) (q (q (q (w 0x2fc2d382ab10ee 0x51430e85250ba6 0xaa417d8301060e 0x2fe25582af0032) (w 0x17520a2c3b9073d 0xab41e7814507ce 0x6be05f80190552 0xe7c1f183b511e1)) (q (w 0x6bc38086930baa 0xab415480bf079e 0x6417d8301060e 0x91431287c4817f) (w 0x22a41f483d9046a 0x3c60788524835f 0x91428341b385d6 0x148c1b881f88377))) (q (q (w 0x141449a81ae83f3 0x1da430c874f08f2 0x6be30f86030c2e 0xd5e1bb85770e8d) (w 0x8d412283d9114d 0xf4e273886e86e7 0x26020a1c8510285 0xc440243f781ce)) (q (w 0x10fe15e833e8063 0x67a298c4870885 0xfb43c2443f887e 0x155e1c289648a73) (w 0x25c04f82330781 0x8443e0880d01fe 0x25e0f2883b0a7e 0xbca07fc3330f21))))) (q (q (q (q (w 0x29c1d045778096 0x354363459b870a 0x173e1fc880a8b4f 0x1d241c088af0761) (w 0xb0e16185b48c1f 0xfd61fa88c51315 0x8b412686fd0a0d 0xfd40d5829d0536)) (q (w 0xda43b0429b88f2 0x149214ec429085e 0x136426b8667057a 0xfd607e87a086d3) (w 0x16d639e876b10ed 0x2182308c6cd0d85 0xdfc4d3462584ae 0xf1a33ec1e90f7e))) (q (q (w 0x1a06091864f0616 0x16ce41d85f10b65 0x89c073831f0539 0x1f6c165866305d6) (w 0xeec1b58123028e 0x1a9c36183770a42 0x13fc1db8610853b 0x11ea308c521043a)) (q (w 0x12443fe819f103e 0x190c39f851b0d86 0x14b42c4883b0bca 0x14c223dc261080a) (w 0x7cc3b085318576 0xdac23d866301ce 0x31426c84d70776 0x70409e447b8a42)))) (q (q (w 0x1dcc32585c108ee 0xf3c1a7836d0716 0x6cc4d4842d0562 0x1a0416580e707e2) (w 0x1b0c0a3866306ee 0x1b3c3238369042a 0x48c06284d708f6 0x1b2435385210776)) (w 0x13d8c22 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(12,1335409),(15,10773132750418941878293),(16,123709689569415),(18,62871669742819887916654734),(21,9187519001181854236820),(23,125359158239381),(24,990910679572848773),(27,4464589483686459064364),(28,188037292171271),(48,67),(50,547235089448939859843935699077),(59,262474118076930293647676858374),(68,98966181159044),(71,1153058410314866869),(75,15975357785680413794340),(80,153937332477957),(81,136904298733737),(82,828755243457372197),(85,81923415244853),(86,1294487),(87,196835533447175),(88,633893309312739995191319216287),(90,75322251427860),(95,80273342496881),(96,75565944255605904046964895),(98,140754200477921),(100,207265526038605),(101,7584129055),(106,1031443076219535558),(107,35738289143858),(108,8120705086),(118,32039854985043497655459884),(119,1031445275242807444),(120,1080989819818614980),(121,8449478080004202184840),(125,9076879075184429613254),(127,32040297783470157602545670),(131,10773132750418941878276),(132,262473513614020486333089488900),(140,810742502202318980),(141,1026915284316102788),(147,153934379515911),(148,10847144907794660253702),(153,95668787273862),(154,126455515504774),(156,115154353777909426801123369),(158,75264118804732595198656564),(160,1333091880732508177),(161,26391030824968),(162,1121517267790217412),(163,6912786473),(166,7969930296329575407781),(175,544991633561944084),(179,1112492474403037348),(182,208914457813083),(183,105565465632820),(184,1652879341253935148),(185,102266259734690),(186,13577312605488510509093),(190,881501563282706316697627066372),(192,1085498366040055973),(197,8781690634858644684966),(198,131957301805245),(200,77379554490088964776173728),(202,9187519004479382159494),(203,1720502057557352487),(206,633898146602478980841933709448),(207,1031443076219551892),(210,633894216007104708911106392080),(215,1697919189040013378),(216,7140200496266596183360915615793217),(219,1441187618913361937),(220,792366254119457978484775043078),(221,25502253101),(231,72844643581776435227148424),(233,1085473625552068770),(234,1603336999258267693),(237,1085491219550224520),(238,1616854395546017857),(239,279807395833728110513388732462),(241,6288118971324262689966701105381535),(248,8121057372),(249,1121528813467713696),(250,1040450275071107208),(252,8892344074404938391697),(254,5071211536631588105249930264092837),(262,532533),(266,62129319493663),(272,136351858360373),(275,8412688191693260423366),(276,119859586490514),(279,32038969482772916761436166),(283,770110),(285,227064654274622),(288,8449568153646822228101),(291,5192893613642961807120188782674079),(293,14831591484),(296,1819512527936544812),(298,175926223011871),(305,869299742987010207),(307,67102467322050530428240014),(308,12886466718),(309,126458804101254),(310,12819210398),(312,170981642264638),(316,1441214007528095761),(317,1013431426489106595),(319,62128917061673),(321,170431752167462),(326,991285),(328,6510133313),(332,77379554359468630784475295),(333,77378373727299019018657893),(334,41377109994088654410478675232117547060),(335,80273342496835),(337,945879885270251829097664659460),(338,193520556802079),(339,8120926261),(340,887298196832829572),(341,896305396087570564),(342,950348591616016516),(343,124804368744580),(345,12544240884268099321933),(346,1459212463857246212),(347,11474352250389128560660),(352,125909249466501),(353,8449622214436684669076),(355,8449626720235536687237),(356,1026937276964839556),(359,1540287703718445063),(360,1468229558850871302),(365,126457663250566),(366,131407076245681),(370,8120967248),(371,636376444274583190549269225641),(379,15053020595190753755202),(381,923326993851793540),(382,14966956190),(383,77380144857966263972266129),(384,932334193106534532),(386,2251609936497299083896645445173292),(387,986377388634980484),(388,15502942228),(389,170981642264670),(391,55531914534989),(393,208913383956557),(397,1076480171736342663),(403,16108069005),(406,1657386792527716423),(412,124835684683130417812463686),(413,227056735281246),(414,1035946674705465478),(415,8449559153044570308740),(424,62129319977039),(425,3763487110841554223108),(426,193521630584909),(427,46733942292533),(432,7637744768021773295752),(433,77380144799408472492081311),(436,9113772562232270061781),(441,3911128621277153566766),(444,262471398731841043765072871468),(445,72241841050086833722220694),(448,27716730918),(451,1085491219751534728),(454,1396176914292990014),(456,1711427238203236405),(457,8121057377),(460,3984960646214394019876),(462,27717853281),(466,8117526774614708363397),(478,123323420617485105863835714),(479,1121522216397611177),(480,262463237744544753136515039236),(482,227056735281249),(483,188037292867622),(485,981901280825409620),(488,25636487227),(489,136904701550776),(490,23623114843),(491,262471398990104467996261335084),(494,10000343161),(496,18790817797),(498,1585329197751697425),(506,49872359518719451366989872),(507,9445746394416597704863),(509,20669964324),(511,25636233287),(525,210014304714799),(530,9445746397716005167309),(540,193520556818523),(543,69218973125743050730143876),(548,8486159873128128061505),(553,1612349146651156563),(554,60480052568111),(555,22951804947),(556,34156065577766149566103593),(557,188037292671038),(559,9076870067985174610088),(560,130857387475110),(562,1116968032187777040),(563,227064654274625),(564,208913987805229),(565,60479716868155),(567,1860042727505592324),(568,1333127614860394513),(569,12618906056989763469319),(570,25636487233),(581,131957302001836),(582,131957301805228),(583,130307430383788),(586,1612350795918647375),(591,115465919294318281243607103),(593,9076883578784056729766),(595,131957436039342),(596,131407076245678),(599,210013029638203),(602,9445818463005819134151),(606,940868585332058372524084715566),(609,127001042673703),(611,12027628455864977121286),(617,696388),(626,11438089338217015337010),(634,22952026182),(636,1076486769275961540),(637,1153058410315129045),(641,262470492037476332793393168428),(647,25300615230),(652,6913007681),(658,1080989819818574020),(659,869298644079460514),(661,9445818456959444811936),(662,20804059167),(663,1787965337157812228),(664,132506520928461),(665,1751958533056086060),(666,1842008532686258180),(667,9445818464106672947404),(668,77380144799408472895103136),(669,8121057340),(670,229255758520412),(671,3547445),(672,18858000422),(673,3481873),(674,3547409),(677,3449113),(679,3514649),(680,3547417),(681,140754200355032),(682,27985190965),(683,972894630655205523),(685,1112521064725446852),(687,22952001627),(689,1860040527677218855),(691,7121289990347640266801),(692,3481897),(693,3547433),(694,14352044320389790793794),(695,14942340130748496445506),(696,1783483730447679532),(697,1819512527466643500),(698,1842030525603495980),(699,972891879929610375),(700,35738154868756),(701,794677),(703,25503309916),(704,981897982156111924),(705,1121528813467664568),(706,25703202854),(707,9445818456959310536864),(709,9445746394417000456352),(710,80273342496875),(716,3547457),(717,990910679572979859),(719,3252551),(720,6308929556),(722,3318087),(723,65289853509022961927749684),(724,77380144799411771631214737),(725,118756383187013),(726,2271904730338006202848682145497134),(727,14610298737421724516418),(728,231453774987314),(729,15976776443755646926886),(730,508962289539055647),(731,72846082535908822301819039),(734,1657386792662114352),(735,508967237810896944),(737,981897982156013608),(739,188572754493532),(740,1080983771162443888),(741,3449175),(743,6510313532),(745,1026900988382969956),(746,954843394345042004),(749,8120967262),(750,3514721),(751,864771401797632064),(754,3514711),(755,3449189),(756,25636487265),(757,1031441426616467592),(758,508963389520085030),(759,1603338098971279396),(760,3449191),(761,3481959),(764,1040457421158785193),(765,1067465824917815432),(768,508963389520183334),(769,3481969),(770,1080944183911415920),(772,5192893615155299817389226427162793),(773,1035908187637710950),(774,1008886589873487968),(775,1860121901538230366),(776,9187491964738468126772),(777,66524816048176),(778,1085493419378909320),(781,8120926268),(782,1117012568181407864),(786,4169428086951623794726),(787,9076879075184429351078),(789,8855468603953288552612),(790,20804182047),(795,770113),(796,828761848245551251),(803,1080990366486618164),(804,756683909819277361),(807,188573828309086),(808,7859141737249454235781),(812,945861454095721036509874995252),(815,711649014467035166),(819,1013428677710069965),(820,8892199939422498898056),(826,202867479453756),(829,9445818463007295275182),(830,6576979987),(831,7248453714),(832,62129319952425),(833,197369921331294),(836,6308929598),(837,124809670992077),(839,15034196175),(841,991317),(843,9150242661430939549736),(846,62129185661010),(847,1031448024491663524),(849,131957436063921),(854,846777897163571333),(864,1747442840008957956),(870,85),(874,229255758520380),(880,9150598493085333971064),(884,508962287592636457),(886,9445818456959444811989),(888,8302034753247350726816),(889,207263445172231),(890,9150454357554480742416),(891,753749),(892,1612350795918647337),(896,1116972980930379896),(901,59152937974807478921969944492704645156),(907,27985092661),(912,269902968825102874240939933742),(916,292768063861104657),(920,46733606748213),(922,127006881923183),(925,2892057),(926,25636356127),(927,22952001621),(928,3416421),(929,34156213174253781957345348),(930,6308806676),(932,3383639),(933,3383607),(934,4161060872),(935,3416445),(936,59380138213456),(937,59380138229852),(938,55531847532621),(939,135805055565988),(940,210014305050686),(941,66526963794000),(942,66523205107729),(943,31),(944,8302039248048467902494),(945,22952001587),(946,34088887427092),(947,2785365),(948,3383679),(949,3137917),(950,696351),(951,972894631594729605),(952,126455716831366),(954,169328817643570),(955,7859209291242790887558),(956,1062975420302393508),(957,977380083239649332),(958,977386680309416000),(959,8121073758),(961,9150310206077084893214),(963,753729),(964,60479649857628),(965,136904701575352),(966,27716730942),(967,51681409089596),(968,32040297760945562395926534),(971,28723347516),(972,60479448432710),(973,28790497365),(974,2531449),(975,15503138878),(976,34156213174254881670037540),(977,25636356161),(978,1153058408301502633),(979,3137857),(980,65894242622850079749456006),(981,66524816064560),(982,1085491219751551112),(983,495447640419844144),(984,3129375),(985,35738289045542),(986,66498779337645340180627590),(987,66524010545172),(988,990910679573176468),(989,21475369008),(990,216195324652453896),(991,20804059155),(992,169328347742228),(993,1724940787072729168),(994,262470492037476332793191841836),(995,959370087072440467),(996,53331682820104),(997,118761014739080),(998,1108012517093875847),(999,132506654990502),(1000,1153058410314768553),(1001,8301791526421677801502),(1003,3383655),(1004,1108018014988288207),(1006,227056533954630),(1007,131407076188334),(1008,9445818464105330745541),(1009,6510329941),(1010,262474119257666047147430453287),(1011,1121523316177625223),(1012,8120705084),(1013,794709),(1014,508963389520199721),(1016,153945588154564),(1017,2629639),(1018,8302025743848468381855),(1019,2398355979150169522184),(1020,33551602663466231138934790),(1021,292768063391170577),(1022,125909249728676),(1023,3547144),(1024,1108016365720846471),(1025,15369674915),(1027,8855504620654807031944),(1028,27985150012),(1029,53332622934076),(1031,1878060425154437188),(1032,25636487259),(1033,68009715161141307633746065),(1034,53332622934078),(1035,27649646684),(1036,18790817809),(1037,13023761630398553096200),(1038,8120336392),(1040,2801755),(1041,59377990484028),(1042,59377990410288),(1043,8120606728),(1044,1080956279209861169),(1045,23623114846),(1046,27649646686),(1048,1122425),(1049,140754200355000),(1050,21476286529),(1051,208913383923781),(1052,20804280373),(1053,3547447),(1054,77682671415708310233940020),(1056,277332120402588641210264829996),(1057,990912329042010308),(1058,66527836299302),(1059,436899746758688776),(1060,153934379515921),(1061,1612349146651205673),(1062,950360688592978068),(1063,131957435981998),(1065,5503500308),(1066,696390),(1067,25636487199),(1068,65894242622850078675615876),(1069,50583239802900),(1070,21542699068),(1071,6174548028),(1073,2293909),(1074,2293765),(1075,990909030104211589),(1076,1842148723640483846),(1077,140754200477909),(1078,2293897),(1079,136905708183736),(1080,1031448573777313925),(1081,35738154827784),(1082,794689),(1083,208914793406556),(1085,1441187618913329169),(1086,12886450351),(1088,118761216049287),(1090,1860047125820882983),(1091,25636118559),(1092,1441214007528095785),(1093,188023938007103),(1094,210014305050718),(1095,8121016390),(1096,32040039443471537401085996),(1097,1121523316177813670),(1098,1022438075987951764),(1099,33551491928950896100589612),(1100,1261133804510814418),(1101,9076883578784258318534),(1102,210563725008949),(1103,68010158000121807321170079),(1104,68009752068149049088393352),(1105,1031443076219043987),(1106,1121527164602982598),(1108,208914793406524),(1109,633889380303826250389373829136),(1110,1121528813870391512),(1114,8120942654),(1115,1080990368634101844),(1116,126458065109075),(1117,508966137695436848),(1118,20871757889),(1119,1022418282630906004),(1120,1153054011731746992),(1121,130303671771268),(1123,1612349146651205670),(1124,3375225),(1125,1040450275138142343),(1126,1080943079768596521),(1128,140754200305848),(1129,972891881875767367),(1130,25636093983),(1131,136905372737720),(1132,136904298733752),(1133,202317723689008),(1134,63472786966907651102848931733105393708),(1137,193520556802139),(1141,1612345298024710185),(1143,210560839303228),(1144,1008926177124515936),(1145,1612350795918647366),(1146,981897982156210240),(1147,170427658084359),(1148,202317723689040),(1149,1860157077789138982),(1150,208914793406561),(1153,59157218046033487466132137862582575140),(1156,1950285695185379366),(1157,18791702536),(1158,195720251220004),(1160,25502244956),(1164,544994935318528068),(1165,544994935452770340),(1167,991240),(1168,1603340847884836932),(1169,1603336998922854436),(1170,13577312605488510918735),(1172,210030344020047),(1173,208913987674157),(1174,108312969494662),(1175,18790817799),(1179,2531348),(1181,14610298741271156064322),(1184,1715930838434857028),(1185,20804255803),(1187,25637544030),(1188,22951903263),(1190,28789866504),(1192,26391030841352),(1195,972891882010058887),(1196,27649384510),(1198,1085486270740832391),(1199,116561118240852),(1200,118761216065669),(1201,991297),(1206,508963389520461865),(1207,131957436063918),(1209,1612345298024800335),(1210,7674638256168252850309),(1213,7248552030),(1214,1121528812863496376),(1215,140754200207544),(1216,9445746394416597434527),(1218,125907236061293),(1219,794715),(1220,129757876101316),(1221,508963389520199728),(1222,210014304976975),(1223,508966138433749072),(1224,1031448024491663570),(1226,1153054011597529264),(1228,1603340847884836900),(1229,8121073726),(1233,169328817643540),(1234,20804280370),(1235,170980635459634),(1239,5704785980),(1240,696385),(1242,7268863942938726662278),(1249,12684566625),(1253,12080816263),(1259,127008962683044),(1260,129757741752484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693848,get4 s2693848 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693848 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93411681ab0531 0x1fb430085ed0cc6 0x7ca0d9c123042a 0x14b4331876101ce) (w 0x124442585f71076 0xdac14e86670a6e 0x1b1c26c81b30d9e 0x48c1dd813d09ee)) (q (w 0x1b2429086110d4e 0x6ce2278884827b 0x1da443b86590d8d 0x7ce2ec85d70e9e) (w 0x103c1a788770b4d 0x242431441f383e6 0x4842a042998c6a 0x50214ec4d1125e))) (q (q (w 0x172c1e341418382 0x17a4321863d1076 0x7641b784c90922 0x1b3c2a388190c96) (w 0x1b2409186810702 0xfe410e86a70aa6 0xcb43c8438b8da2 0x7cc44983df107a)) (q (w 0xdf416588f7023a 0x13d43b183c70d86 0x1b24365873f075a 0x1b1a196c3f90d02) (w 0x1794320865911fa 0x24c09343c787f2 0xf7c4c683a10f22 0x20ec0f98643079e)))) (q (q (q (w 0x1b0c1ba837d0596 0x1cfc1d684f5065a 0x18a42a385fd078e 0x1b3c34086c9073a) (w 0x9bc365838b0a3e 0x1b441fc821d0d4e 0x190c2d9863c83e7 0xcb427f437d8a2a)) (q (w 0xcec18586290bfa 0x9bc36783f90c9e 0x1b444be81f30da2 0x1e2c364430b83e6) (w 0xc2e36881f30616 0x248427a805d0b55 0xd643a085cb0c96 0x17a44c7863b0c7a))) (q (q (w 0x12ac323847907f2 0x1b1c0f9878b0d92 0xc2e368830b0d4e 0x110c2ad83230289) (w 0x136436686c3057a 0x12ac18584fd09ae 0x1b3a0a2c1f30da2 0x1b440f9814512fa)) (q (w 0x7ce11685ce828b 0xc2e1fc87e30ef5 0x51211bc3f9046d 0x148406241458616) (w 0x1b14368813d09ce 0x121c4c440c5828a 0x5160d584c4827b 0x1e1a088c1110ff9))))) (q (q (q (q (w 0x137c292430b879e 0x38c0358024865b 0x127c28b40258392 0xe2e20285b48677) (w 0xf1e02b82d50bd5 0xbfe0ec852305fd 0x1602227c80f0bfd 0x148c29c447b87da)) (q (w 0x127e0d784ec890f 0xdc3f4817704ed 0x13cc311859904ae 0x9de1f5847a82ef) (w 0x113e249844f0965 0xcec257819b02e1 0x5c620088110a2e 0x1b5a00ec01d0569))) (q (q (w 0x1a4c38142b5847e 0x111c43882a88677 0x13ce05f860488f7 0x1a8223dc47b022e) (w 0x21ec32d40198032 0x1eba296c6b90dc6 0x1b4212dc25b080a 0xe8a29cc6c30d26)) (q (w 0xe22adc3831396 0x185c3a486231076 0x9cc0bc85068b13 0x66c289423d847a) (w 0xfb430e45a78a2e 0x217413945ab87d6 0x204a2d9c257047e 0xfb421245b581ca)))) (q (q (q (w 0x9060548240884b 0x3522e0c3b50ccd 0x11b442040d58772 0x91e29182468bb3) (w 0x1ca21b4c3b906d1 0xc0c0f145eb837a 0x12440ec88c083c7 0x4f615d813c8607)) (q (w 0x181624781610951 0x13ca308c7e10a6d 0x147c047461d8016 0x221c3d38254811f) (w 0x1b9434986d684ab 0x12b419885d88c97 0x144c20788970336 0x90c3ba419b916a))) (q (q (w 0x149416c889a895b 0xc8c1c182ad0022 0x10d41d383a30aae 0x95c477847485b3) (w 0xebc07f83ac8a4b 0x193e10d878a81ff 0x79c105823d0781 0x95c107821303d2)) (q (w 0xcbc28943c180c2 0x101c0c8432f8662 0x26541a486048323 0x76c06a814f0a6e) (w 0x17041b583b70aa6 0x54a198c4fb09b2 0x1c2c25980fd0356 0x70c3dd41df83be)))))) (q (q (q (q (q (w 0x23604680de8c0b 0x37e175831f044d 0xdf218fc86d05e5 0x1966091837d8926) (w 0x199e1c183eb1321 0xfe4343c4510a25 0xfe43404695911e 0x6f60de87f68d03)) (q (w 0x194632884e30edd 0x110a041c3250105 0xef2192c2bb0bf6 0xef629785351276) (w 0xbca0bbc06102ed 0x10cc48c453585aa 0x8b407e83988bf7 0xe6623c8203040a))) (q (q (w 0x1d0424281d50a0d 0x177421c41d58e9e 0x169a21cc3f90c42 0x15b436045a787f2) (w 0x1a6e16b89568d33 0x1a8635f86cb035d 0x35e11881e701ad 0x8c63a5874908b5)) (q (w 0xbda162c2c5074d 0x217c3f9886907d2 0x100c200823f04ea 0x1afc36582570c6e) (w 0x314353c6bd08b7 0xf9c2d940c589d2 0x1ade02d82f48b67 0x137c19f80290ff9)))) (q (q (q (w 0x1b4e2cc88888d83 0x161e29180e70b0d 0x15fa37ec1af0d8d 0xc4c207457f879e) (w 0x9dc378431387be 0x1b121efc3b50b02 0x31436888c9073a 0x1da434a8380881f)) (q (w 0x103c36484ef0c2e 0x31436886c507f2 0x63e0c788c2881f 0x148c06286ed0a71) (w 0x14e22c0c40f0d4e 0xfc439e86630b0e 0x13b430b87690b02 0x31436886a7081e))) (q (q (w 0xed41fb82768b03 0x1a4c3af86c30cc6 0x160420786a70a46 0x1b3a1fbc0c50da2) (w 0xe022c0c3f70d42 0x1cd408e82838506 0x13b4311883b0c2e 0x185a2c3c0c50da2)) (q (w 0xa0e311883b0506 0x6ee44884810375 0x97c3a787690a26 0x32430c861704ba) (w 0x161c34ac4ed1336 0xfdc36786bf0d96 0x6ea2c3c0c50da2 0x97406486bf0d96))))) (q (q (q (q (w 0x18643a7899b04be 0x13b430b87690a26 0x6ee32386cf0193 0x161c06286d107ee) (w 0xf7c33386fc8b0f 0x1b3c35f86cb05a6 0x39c207858707ee 0x2354331845b0d7a)) (q (w 0x185c3b4840f0a72 0x1b4445a83f109da 0x160436343df818a 0x9dc1d583751322) (w 0xb2c20782d30a72 0x13b430b87490b0e 0xf7c28880c50da2 0x1b3c06286d10192))) (q (q (w 0x1b441fb81bb07ee 0x32629380c5818a 0x20da0ddc36b0c11 0x12c1784277862a) (w 0xf7e14188448757 0xfb416243f789e2 0x103e1fc83ac858b 0x13d222dc8d90e31)) (q (w 0x1d24293c38108a2 0xf8c41587890bae 0xf4c395853987f2 0x151c40c43d38432) (w 0x10422c0c3f90702 0x134442d43fd87fa 0x26c49b84ac8b0f 0x1b34381460983ca)))) (q (q (q (w 0x18d429f89a28c8f 0x19ec174819c8cc7 0x1aba0cec1d70996 0x15440ce88ab1032) (w 0x20542f0847704c2 0xfe41f1882b0ea6 0x25f446b86cd0e06 0x86428f897f1066)) (q (w 0x147e1fc8814833b 0x676304819d0189 0x116c1e987eb0e19 0x3121e9c219033a) (w 0x25a1e9c3d30c12 0xffc1d840978206 0xed4349870c87ff 0xf4c146873688b7))) (q (q (w 0x19ee1f687b8851b 0x81c1d7802911a5 0x186c30b822d0e92 0x17241e7835d09de) (w 0x138c1ba8383074e 0x2a43b782bf058a 0x3fa014c6930e1a 0x5c426784cd0de6)) (q (w 0x3f424185ef087a 0x1d243b482070a0a 0x8b412287410e9e 0x13bc30d86190c2e) (w 0xac439185c90656 0x228c1e783eb07da 0x29c0f6859b0aae 0x1a4c386802909e6))))))) (q (q (q (q (q (q (w 0x1cdc14680c50e5e 0xaf4176402987a6 0x384241803f0e46 0x1454408824d01da) (w 0x186c2828491048a 0x102403983cf069a 0x8419582d50fea 0x1c3437d872f0b92)) (q (w 0x1d3c3af86770d26 0x13bc30b87690c32 0xfac43183a081ff 0x1a4c38685c101fe) (w 0x5c627786230aa2 0x3fc1f883ed084d 0xdd41c183ad0042 0x13bc30b874902e2))) (q (q (w 0x1cdc01486930e1a 0x1d7c33b402987a6 0xb5417540ff81ce 0x116c07f802882e3) (w 0x20aa014c3d30e6e 0x13bc31085dd07f2 0xa438c83d30e6e 0x12c02082ec8053)) (q (w 0xa363ce83fa81ff 0xa32162c323091d 0xf0c217428d81fa 0x1a4c34643c3885a) (w 0x116e1da867a885f 0xe842cd80310559 0x1414189819a8063 0x10e43a787690bba)))) (q (q (q (w 0x8d430c86170c42 0xf8c30d84eb048a 0x17bc18b801c8337 0x1da42f443179236) (w 0x7fc16c89888873 0x139c4eb82bd0582 0x17e216cc78b086a 0x19aa173c43505ce)) (q (w 0x171c1d8425584aa 0x17262ff85bc8b8f 0xd4a2fcc6490f75 0xebc19984e503d2) (w 0x1d2430781270142 0xe3c2e285bb0aa2 0xddc030844d056e 0xbcc25c896e824f))) (q (q (w 0x224c0ca81a30082 0x139c04741a3886a 0x7b40538206811f 0xe9c054821e83d3) (w 0xade1f9855e843f 0xbca127c24f01ad 0xd4e17884610636 0x19921c7c1bf0b65)) (q (w 0xee416c444d8ebe 0x12e63e688ca85b3 0x13961fc839d1059 0x12f20d1c1a31149) (w 0x1da43a7820f0836 0x9cc2c785910e96 0x100c11f825700c2 0x9ce0df86370802))))) (q (q (q (q (w 0x215206fc1a301bd 0x109c06f841b8596 0xfc432d80e506da 0x1db434485eb0cee) (w 0x193c12b82730e1a 0x139c27e82190a52 0x23d206fc0c50aa6 0x1b6a072c36506ba)) (q (w 0xddc20d81a30d3a 0x193c06f86d70dc6 0x154c27384fd0432 0x26c435740df818a) (w 0x86432780df0d52 0x37e06284e709fa 0x151c41d80a10781 0x8c42e8858f0c52))) (q (q (w 0x2861bb8257075e 0xb2c17582b109a5 0x17ac32a836f0142 0x1c0c38a86b104ae) (w 0x193c06f851d0db2 0x139c27e82190aa6 0x2ca050c0c509ca 0x124428986430aa2)) (q (w 0xbcc026804108c2 0xe84279809305ae 0xfc420c841d0b36 0x20a43d940df8ede) (w 0x32c33241a384ae 0xdb40d186e30db6 0x118408e804105e6 0x34061816b094e)))) (q (q (q (w 0x108c13340c385ae 0x104098804505e6 0x1d0a0b5c2d70092 0x9ce37186db08f2) (w 0x16642fc823f0a59 0xdb413984750c86 0x7042de4273869e 0x1aa437186db0c9a)) (q (w 0x15343b4860308ea 0x13405983c18a8e 0x1244139869b05e6 0x24c061816b08c2) (w 0x10c41d082b1079a 0x3ec1f5884309ba 0x6416c82d70022 0x22b432780df0b82))) (q (q (w 0x139c27e82190142 0x52061c0c50aa6 0x30c279859b07d6 0x2843b785c1115a) (w 0x1bc09940c3818a 0x1492037c461069a 0x250443b40df847e 0x37c37186db08f2)) (q (w 0xf3c20c806f0922 0x65402f859b0862 0x8642a9864f09e6 0x6416c84e709fa) (w 0xbac15882f3115a 0x1b6a037c2d306ba 0x37c33286e30716 0x12441e7842106f6)))))) (q (q (q (q (q (w 0x3ec48583a081f7 0x10423084910782 0x134037869b007e 0x30c1ae82d305e6) (w 0x13f410c85530ede 0x22b400c82d909ce 0x1be062864f0142 0x12e401580a90559)) (q (w 0x30e1c284df09ce 0xd941ae80210f51 0xfb4169800a81f7 0x12e406182ad032a) (w 0x137c1c1838501f6 0x139c456801900de 0x1be05080c50c9e 0x1e22061c00b10b1))) (q (q (w 0x9ce248816b87f2 0xb2c2ef82910c19 0x86418586d88523 0x205a16cc4e709fa) (w 0x3141e782d9073a 0x95c3fd42d980de 0x1ba438c430b8caa 0x1ac411f830b12ba)) (q (w 0xaa4049871105ae 0x210c3b783a1057a 0x1b64348859b0706 0x193c27384fd0432) (w 0xfc02483528617 0x99c12d866c86a7 0x12941a580eb119a 0x4434d83490f9e)))) (q (q (q (w 0x12441cf82b90636 0x1b64231846109be 0x1ac427384fd0432 0x3ae18583530c9e) (w 0x441af81f50345 0x47402082f30f96 0x13f410c86d901d6 0x3ae185864f09ce)) (q (w 0x65430684df0edd 0x3ae2cd864f01d6 0x3aa0d1c2bf043d 0x68c2cd860d05ae) (w 0x193c27384fd0432 0x7d6049830881d7 0x137c1c1831b08b9 0x139c0fa83a1074e))) (q (q (w 0x87c0fa802a843f 0xabc0ca402b81d6 0x8640d1859b0056 0xae32784e709fa) (w 0x68c01582d70521 0x28403782d90b36 0x193c27384fd0432 0x8fc354402b818a)) (q (w 0x1fc0c1806680df 0x4430e4067810a 0xb9c3e8407f802a 0x21601580c509ce) (w 0x83a050c23f1045 0x3ae12b84d1117a 0xaa0c1c9b10db1 0x1c0a0c1c1830776))))) (q (q (q (q (w 0xee401581830776 0xee401541838056 0x7d61f488908347 0x87e454837310ed) (w 0xddc047869d0e31 0x60c06281a30e06 0x262423b867e84b7 0x2143f3819505be)) (q (w 0xddc12d8711086a 0x6560d187030056 0xbbc158809d024d 0x4cc427896f0f9a) (w 0x21431386b108be 0x1c540478711086a 0x139c0c181a30e06 0xddc34e8195018a))) (q (q (w 0x23c38c81a30e06 0xac1dd80c50306 0x21600880c28057 0x1fa015c4e50055) (w 0x1824015408f86ca 0x212439d83e48057 0x90c33185068187 0x86c06241278136)) (q (w 0x60e3b588a88267 0x8340624195911a 0x21bc072814c8347 0xda433382bd0d3e) (w 0x1b6c1e783e70dae 0x18ec3a788a90a12 0x68c36e888d0486 0xeec051802b018a)))) (q (q (q (w 0x17c44b9821e81cb 0x18f422a898f0e9e 0x223421984790c76 0x1b7436f86db0926) (w 0x166c00b414d80c2 0x258402e80570ca6 0x1cfc1d982cb05e6 0x1664249860501d6)) (q (w 0x1e8c31e85cb0c86 0x836454871c81d7 0x18ec3a780eb047e 0x107420c814d0f46) (w 0xac07287a5077e 0x3ae1dd80a307e2 0x28c07586370dc5 0x2944c540eb87e2))) (q (q (w 0x95c23c86251332 0x296446863b0e82 0x8b41ab82550dad 0x31422081cf0456) (w 0x13dc26d84d50f4a 0x12c1658387001e 0x147413480570f5a 0x3ac25583d30776)) (q (w 0x132c0a48444839f 0x4420383c9039e 0x135c1b588d70592 0xe1c002851d09ee) (w 0x52607583bb00ae 0x184426581a10fbd 0x1eb40a482bb0642 0x14740158057070e)))))))) (q (q (q (q (q (q (q (w 0x526075836b0776 0x3141f8889d0a25 0xeec075851d0f4a 0x73c2d086d6839f) (w 0xf2405680910126 0x5a41548015080e 0x124425484770642 0x25840a788c1132a)) (q (w 0x52413587ad05d6 0x12ac1e983f10056 0x136c26c88d706d6 0xeec075851d09ee) (w 0x1eb40a788c08123 0x235c04883430692 0x246075851d0776 0x6840b0848f1329))) (q (q (w 0x89c29b87df015b 0x53c1c3414986d6 0x53e1b584c90c22 0x18540a780ad0951) (w 0x9ac1a185c100ae 0x244435833109b2 0x147401583bb11ae 0x11ac0ef409181d6)) (q (w 0x10cc05284530802 0x125422a88c7023a 0x180c31d874103ba 0x29624984750c7e) (w 0x2b610d80a70c71 0x3ae09384790db5 0x53e316826104e1 0x160c38280a50e19)))) (q (q (q (w 0x1b9c1dd821b077e 0xac38380a30dae 0x1b3405186d70346 0x120423f80ec814b) (w 0x26c09384010eca 0x1b7c37180e50486 0x28c03080c50346 0xfb41f5807f0656)) (q (w 0x7840ac40e5814a 0x21f40c38067026a 0xe8c4da80ad05c2 0x86c32887770602) (w 0xeec051802b01ca 0xd1c16a835d0032 0x2941f683eb00fe 0x2b607586e280cf))) (q (q (w 0x396056823910bd 0x1e9427d80c506d2 0x28c1dd80670842 0x1b6a033c0a5079e) (w 0x217c36e86e30732 0x86c0f687c7045a 0xbc18080e5018a 0xbac06a896100ae)) (q (w 0xf3c00c802b05e6 0xe5c35b84f2805f 0xbc16a8067070a 0xfb41f5807f06ba) (w 0xbe05283bb0146 0x2b404982390af1 0xe1406283a11322 0x16c02b84f30b36))))) (q (q (q (q (w 0xbd41c280fa80cf 0x35615e86671322 0x11a406b81f510bd 0x1d3c3ac849d0e46) (w 0x11d423685170b22 0x95c13a858f0ed2 0x35c106872a81af 0x95c13a85910e9e)) (q (w 0x35e030802b047e 0x180c08e83d103bd 0x18c414c87690bce 0x86c10f86290c5e) (w 0x100c20080c508aa 0x53405684930866 0x1b7436f86e30db6 0xac03380d501ae))) (q (q (w 0x28c00c83bb00c2 0x1eb200cc0a5005e 0x14340268477096a 0x14fc2a786350166) (w 0x90c04d84ad0afa 0x3143c388f503ca 0x1e9421283cf07d6 0x6428e836b0dda)) (q (w 0x24405283bb0146 0x1fc01085348033 0x1acc0a780c48043 0xbe015821907a6) (w 0x170a033c2190189 0x1f4c0c8848706c6 0x1aba048c26f0cc2 0xeec21483cf0dee)))) (q (q (q (w 0x2342051c52101ce 0x18ec38b80c50432 0x1abc05183f1111a 0x67435c802b0d66) (w 0x162c2e140a38a42 0xeec4c080a30322 0x2342051c52101ce 0x28c3308521005e)) (q (w 0x4541248200805f 0x2961f1816a8147 0xac35984930d62 0xbe0ce86b9005e) (w 0x242056c6ad0189 0x1a4c35783b50ebe 0x24601786bb0a46 0x169c18984af0f89))) (q (q (w 0x1da435a86ab07f2 0x5fc31085dd0c2e 0x18643a785050c36 0x1ac401786bb09de) (w 0x177447140b38122 0x13bc04886b10c42 0xff206bc02f0d76 0x1ac406b80b3065e)) (q (w 0x177430b87690122 0xbc35d84ef0c42 0x24604886b107c6 0x223c22981b31089) (w 0x1da43eb8493111a 0xb44445850e8167 0xa0c09485610b4a 0x2cc34a8499092e)))))) (q (q (q (q (q (w 0x35e27786170e92 0xec23785110a1d 0x1a5406b82830002 0x1aac27786170166) (w 0x1ae401786bb0d6a 0x5d421d40018122 0x1da423a403b88fa 0x1bc4d740918c2e)) (q (w 0x146435940d78d52 0xbc06b40e58056 0x3ae0f680c481af 0xfda07dc5190d51) (w 0x7fc0ac41278246 0x44c062412982aa 0x42e08580c48227 0x31209ac2010189))) (q (q (w 0x80c062414d840a 0x58612480c4829f 0x3120b4c2070189 0x29c06241758412) (w 0x2a605480c4814f 0x3120c3c1ff0189 0x43406241a1842e 0x68e0fd80c4821b)) (q (w 0x3120d9c1eb0189 0x454062410f821e 0x45e08b80c4822b 0x31208cc1ef0231) (w 0x1dbc06241cf917e 0x6960d280c483bb 0x3120efc1ef067d 0x1ddc06241e18f6a)))) (q (q (q (w 0x7b61d280c483d7 0x3120b3c1670189 0x16dc06240f381e6 0x7ee16080c483eb) (w 0x3120fec1fd0189 0x90406241e383c6 0x80612380c483ff 0x312044c1ef0111)) (q (w 0x1f1c06242038aae 0x81e23d80c4840b 0x272a104c1ef0ab5 0x7bc360420d83de) (w 0x86642680c4842f 0x3120f4c1e90189 0xc4062421b90ce 0x7be0f7843e8063))) (q (q (w 0x312051c0a30189 0xac38340c58252 0xd7404741298e1e 0x87e1168168811f) (w 0x10d417582d7040d 0x137c0cf42278406 0xbd402181eb040e 0x1de2115c20305d6)) (q (w 0x2a401983a3064e 0xce1018701022e 0x111a012c0250191 0x6c0844117839e) (w 0x14fc10881f7024a 0x2652084c1e51076 0x1b8a0e7c52303ae 0x7d436b40298052))))) (q (q (q (q (w 0x1a3413082570cd6 0x9bc15a827483cb 0x79427786230b32 0x6dc12841e58e1a) (w 0x115c1298003045e 0x1d2431185990a1e 0x114438341b78c2e 0xe041ce83b10a26)) (q (w 0x13bc30b87490ed2 0x65c1d841f587f2 0x65e3b487490702 0xf2c28081b30181) (w 0x12840e98221061a 0x1304265829701da 0x142423b822d02fe 0x100421583cf0a0a))) (q (q (w 0x39c0cb83f10806 0x119c12686d70a46 0x1b9c34687090f3e 0xdac3af866b09d2) (w 0x74e09183de8183 0x1d3c06041f78e0e 0x13bc30c861703ee 0x3060fa8703026e)) (q (w 0x148c0e7857f0a55 0x20ec41c81e483ef 0x251a0f2c4ef0c46 0x75c0fb88c107e2) (w 0x79436b852301ce 0x19ac25581f50e06 0x1da430c874f0ebe 0x65a0f2c4ef0c2e)))) (q (q (q (w 0x13bc30b879f0a22 0x1b9c0fbc69503eb 0x185c05987070e12 0x79435740b389de) (w 0x2ce059870d0182 0x462060c4cf11d5 0x110c1d1802d0312 0xb626b84d90eae)) (q (w 0x1d620c4c10f0895 0x95c1be41838306 0x806073820083cb 0x1cb432e81c108b1) (w 0x217c36c42218e66 0x15ec38d819d0486 0xbac026882706d6 0x6761e782bd05e2))) (q (q (w 0x1a3c16d828d13ad 0x148c0dd422f833a 0x67c013805e8377 0x6ec216821701d2) (w 0x18541b582bd04d6 0x1f426441bb8a46 0xf74451407d885a 0x8bc30a88030556)) (q (w 0x85c0cf4241833a 0x85e15e805b004e 0x8be11786150482 0x131431a84770721) (w 0x4641fd814b0a7e 0xd140dd81810dca 0xb6c17182170d1e 0x6741e782bd067a))))))) (q (q (q (q (q (q (w 0x1c6a08cc22f01fa 0x46416985ab0b9e 0x8bc0ce83cf0486 0x11dc0d588248233) (w 0x18ec44386788297 0xf3c210880901ba 0x52c26441818486 0x22404586e50302)) (q (w 0xd140cf82ab0376 0xb8c10b83470d1e 0xcf413582db09be 0x4644eb87fd0896) (w 0x8bc0ce82bd1006 0x1474016886a8113 0xb6c34782bd0032 0xb60ce80890056))) (q (q (w 0x15c298861507dd 0x8240cf81ef09be 0xaf40168005041a 0xe1416380aa805b) (w 0xb41cf83a709be 0xd7c1e3402d857a 0xe1404281df055a 0x5c2044c2bd1006)) (q (w 0xfba045c01106be 0xab4175839f06d6 0x80c40182ab05f6 0x220208cc2bd005a) (w 0x772045c08b06ce 0x4620a5c1fb09be 0xb40a582bd0116 0x19543ae86b08117)))) (q (q (q (w 0x5c61a7875b0233 0x1c6c20b873b016d 0x24c33381710303 0xdbc1a783cf033e) (w 0x200c0a583071102 0xaf4016839f0406 0x112a0b8c08b0706 0x13dc27e84bb030e)) (q (w 0x62425f80c4833b 0x674021804b02e2 0x52c183888109ae 0xe0c0cf82031006) (w 0x10e15e802d0116 0x199c40e87c90e35 0x135c0ce834f0126 0x1341c1819f1102))) (q (q (w 0x22c183804305e2 0xb410188030296 0x14c4234043857a 0x5c638d865d0d76) (w 0x25fc0b887510231 0x43c0c384770976 0xdbc02187fd0886 0x24c1e78881069e)) (q (w 0xe0c183819f073e 0x80c0a5808b0cce 0xb615e8803005a 0x212021c34f05c9) (w 0x422042c3850706 0x1f0405c817b0466 0x10dc04d815f1346 0x14fc2a881370e2a))))) (q (q (q (q (w 0xed402184ef0c46 0xa8c0db408b805a 0x2dc48f88650b12 0x55408e87bf0702) (w 0x3cc0c486d9097e 0x15443b4808b021e 0x13bc31186171076 0x1bac17482bd1006)) (q (w 0x10c1b786550e2a 0x2062045c02d076a 0x195427786230aa2 0xed402186b106de) (w 0x141a021c08b005a 0x90c1fd80fd130a 0x188c30c853f0e9e 0x312045c2bd09de))) (q (q (w 0x3cc02586d9106a 0x29c306805705de 0xaf440180ef03da 0x142a05cc02d076a) (w 0x2e41e7839b043e 0x188c30c85990e9e 0x11dc016804309de 0x1ff427082bd0312)) (q (w 0x43a021c08b021e 0x1ff429881110112 0x10e02184df0706 0x22624481150895) (w 0x11dc0f883cf1131 0xaf426b84d90886 0x2e627786230aa2 0x42635881d30e25)))) (q (q (q (w 0x5cc30681310945 0x7f40778501014e 0x23c404281f1079e 0x26243ec81fb08ee) (w 0x42421a89d7027a 0x22c04484ef0172 0xed415e88030086 0x11dc1c98043805a)) (q (w 0x13d4343846e8117 0x1da43a483f90702 0x13bc3db8617013e 0x3f402181370312) (w 0x27e15e808b0896 0xadc28981210ff1 0xe042ee831309ea 0x18843a787490ed2))) (q (q (w 0x1c9c27786190c2e 0x1aca05cc3f9024e 0x27c05c800101f6 0x10c15e808b1312) (w 0x22e24881448087 0x20204fc05701e5 0x1541778047031e 0x48c2c0865d03b2)) (q (w 0x1c6c401809f0d76 0x1cb415e844b076a 0xb41dc800513ae 0x21d43be40478086) (w 0x1c6c1c480470103 0xb41dc8043076a 0x1c6c1c48080808f 0xb41da83b90086)))))) (q (q (q (q (q (w 0xa2413984c88103 0x29c064814d0396 0x2e6270871b03d2 0x16040d389750cb9) (w 0xa1c14281230992 0x5a435d80c90512 0x1c040ff80a90342 0x11c1f180810172)) (q (w 0x1cb41da871b1006 0xb41dc804313ae 0x86a023c7fd09c2 0x7cc0f4406580ca) (w 0x1aea040c3e30e02 0x178404f85511032 0xfe443a84150dca 0x19741a788030102))) (q (q (w 0xed41dc80430e36 0x11c1b782e900ca 0xaf404487fd09be 0xfe438d4047805a) (w 0xb41dc8043076a 0xb2c2a887f080cb 0xf8c20985c70bc2 0xed438d82bd00ca)) (q (w 0x20601683b90086 0x17841a780650821 0xdbc32e88190aa2 0x11c08786bb0102) (w 0x10c1da83b90e36 0x10c38d83e3005a 0x11e01683b50772 0x10c1da857b0e35)))) (q (q (q (w 0xb6023802d0772 0x1cb2023c75f0cf1 0x1da428940658d02 0x2f42aa85488103) (w 0x21ca044c09b009a 0x70c34b81e9045a 0x1aec232805b021e 0x2e6026802d0e6e)) (q (w 0x33e03d80cf07c9 0x152c2a185dd1092 0x6fc2c985950b2e 0x206c1f240fb86b2) (w 0x3361ac80d1019a 0x1534069854300f5 0x9e406680bd0186 0x30e0df835901f6))) (q (q (w 0x50a066c3550779 0x1b940df81e901fa 0xf8449780cc81a3 0x164c2cb854b0bba) (w 0x21c068822d1112 0x197402c80550e02 0x1bfc37280b90186 0xb439b804d0e66)) (q (w 0x1ac04140878112 0x38c06480250392 0x3f414e8472804b 0xa9433c802503d2) (w 0x17c07782e9079e 0x200c00383850406 0x4dc0438089057a 0x15a42a38749006a))))) (q (q (q (q (w 0x33a003c92f0a9a 0x16432e83590382 0x15342a1800709e6 0xd541de8035125e) (w 0x1cdc02687330dfe 0x26404a8093005a 0x1c3ff85e0800f 0x6d42ba4007809a)) (q (w 0x254417b819303ce 0x48c1a8874d0422 0x941ce872c804b 0x1d2c39986ff130e) (w 0x15442f083550a8e 0x1cdc0268007017a 0x29c08b4007805a 0x16c08781a10e02))) (q (q (w 0x21c0038001013e 0x1e15e88030112 0x19740e081230f79 0x13cc11380550e5a) (w 0x24c01380ab0d2e 0x13439b82bd1006 0xb4333808f076a 0x67a012c0070e36)) (q (w 0xaf401282c3065a 0x1c38d802d076a 0x1344a68796804b 0x90c1cf83cf0136) (w 0xaf40128203070a 0x1e003871b076a 0xf841aa80950779 0x962a385d7016e)))) (q (q (q (w 0x29c07783230319 0x9e0168385040a 0x1c0401a839d0049 0x10d40fd8443004e) (w 0x1aec39986ff057a 0x1cdc003880301e6 0x3cc35d8065005a 0xb439b80071006)) (q (w 0x16ac16a8032804b 0xb4333808f05da 0x9e1da8007057a 0x1bfc21380e90441) (w 0x3041084033876a 0x17442e6883b0be6 0xdd401983f10766 0x1cb409180271322))) (q (q (w 0x23c17682270596 0x9438d83b50cce 0xaf440180f30d76 0x96003802d0e6e) (w 0xed4333808f0455 0xb4019c2bd1006 0x24c1ba8852806b 0x1aea032c3a7073e)) (q (w 0x43c2e8822d0da6 0xe5410c83af029e 0x6c2035c4e306ea 0x15441f985970bc2) (w 0x24c05b87450a9e 0x1bfc1a8806b01de 0x1b9401687370e66 0x19401a871b004a))))))))) (q (q (q (q (q (q (q (q (w 0xb2c15e82d70e5a 0x22541c2820680cb 0x200c03281eb03c2 0x201a032c02d057a) (w 0xb415e8189063a 0x1ac13f86ba80d7 0xb439b82bd05de 0x1c6c01286e5000e)) (q (w 0x1b92032c065006a 0xb439b802504fe 0x201a012c0350e36 0x9435d81890646) (w 0x1c01682bd00ca 0xe6c1d58700804b 0x5a40f480c50152 0xc8c246818d030a))) (q (q (w 0x43c0c487fd09c2 0xd6003802d057a 0xe6c115834f0301 0x200c0c681690126) (w 0x9c1e7802d057a 0x45424640658646 0x196191802d00ca 0x1ae27081a30ff9)) (q (w 0x175a041c2cb028d 0xf3c1a78417078a 0x21e39b871b0e5a 0x1cb4043808305dd) (w 0x1ac0328443086a 0x94003802d057a 0x9e01a86bb004e 0x68401ac6810d75)))) (q (q (q (w 0x165c2f081b10dca 0xd444c3854f0aa2 0x1cb439986ff016e 0x94049818713ae) (w 0x1cb2012c02d0e6e 0xd60168737006a 0xbbc19283410109 0x200c10382d71002)) (q (w 0xe1426c802d057a 0xd408787fc80cb 0x94077889500ca 0x960138007057a) (w 0x9438d83b501a9 0x1e0038803004e 0x16b2012c3f90335 0x1ad40bb40278abe))) (q (q (w 0x1aa2000c0010d52 0x1acc249802f0a4a 0xd600086bb0056 0x435d851d0dd9) (w 0x1aa401a86b90496 0x1bc00086bb005e 0xd600086bb005e 0x1aec01780e50d51)) (q (w 0xd601a86b10002 0xfc401786370d51 0xbe00086bb006a 0xd63d5808b0a29) (w 0x1abc00080d70d75 0x1a0c4794001805e 0x126c2018338805f 0xd32032c769065e))))) (q (q (q (q (w 0x1f0c28a406b80ea 0x1d60ad800080df 0x1eca041c10f0001 0x48c10a4085823e) (w 0x10c38140878cde 0x2260ab80008087 0x1762045c6690001 0x26e28b8475066e)) (q (w 0x27e24182770bf5 0x16a40fc834904f5 0x5ba05cc52305fe 0x14c00b80b90446) (w 0x13b43118097123e 0xae41da85d3091e 0x13cc274842f1006 0x58c000829f0b1a))) (q (q (w 0x20d426440178552 0x163c32185150922 0x25e109874b1076 0x182c342812304ae) (w 0x1a94015851d07a6 0x2fc279836b002e 0x73c00bc2a90002 0x58c27982bd091e)) (q (w 0xd205cc2b90552 0x13bc30b876904ae 0xdac00b80190e02 0x123c05c868509e6) (w 0xaf415c82a902c6 0x1a9400c8016806b 0xaa401a85d50d26 0x10f4266840e802f)))) (q (q (q (w 0x1d2430c87410206 0x5a200cc4f10c2e 0x154400c88631386 0xf4c38084f10c46) (w 0x3e449682b1017e 0x5c30685d30552 0x24a41ea88dc8033 0x5e40c9848307f2)) (q (w 0x184c29d8275006b 0x8fc2cc87690bba 0x13bc31186170c42 0x18342e9829f0b1a) (w 0xaa400c8685002e 0x1a9401584488173 0xaa400c86850172 0x55200cc0170c1a))) (q (q (w 0x24b427981d71062 0x6400082a901ee 0x184c01a853a8033 0x64342823f01b2) (w 0x185c31087690bba 0xaa414f858d09d6 0x6600b860d0ba6 0x2fc1e985190d09)) (q (w 0xac30580170c1a 0x6615480190d4a 0x11dc282879b0c65 0x18342ea83db088a) (w 0xabc4968019002e 0x5c15e8018802f 0x661b5808e802f 0xc201ac3b50b15)))))) (q (q (q (q (q (w 0x127422a403181ea 0x2e61508698811f 0x19203ec37100f9 0x7340004065859a) (w 0x3060858000817b 0x2061c1c50001 0x87400040c583ae 0x33e0d08000819b)) (q (w 0x2068c1c70001 0x15c000405d80ba 0x356086800080af 0x206bc12b0001) (w 0x4bc00040d9825a 0x16e02d800081c7 0x2072c1330001 0x54400040ef82a6))) (q (q (w 0x60ac800081e7 0x17a07ac1370235 0x2fc1e9405f826e 0x3dc153870081ef) (w 0x5c05583a7079e 0x3ee11c861a81f3 0xe8c28e84d910d5 0xe9c1e780fb0e02)) (q (w 0x177c00b84f30156 0x1832055c3b501f2 0x1cc2055c0ab0af6 0x177c05585d50472) (w 0x1a4c2ea40f781ee 0x9ac03e40ab8156 0x2ac07b870080fb 0xbac03e805e8157)))) (q (q (q (w 0xeec07282f509f2 0x2ac00b88d706d6 0x5e279851d0056 0x18341e985190bbd) (w 0xac30580bf002e 0x66404d40178e02 0x17e107821303ce 0x10b203ec693002d)) (q (w 0xed41b5852301ce 0x197c30685df07e2 0x1ec41ce8467032e 0x1da403e85d509e6) (w 0x26e00b84ef0c2e 0x207205cc0b902f9 0x5c055801f0036 0x6c18b80ba8037))) (q (q (w 0x15b42ae859d0172 0x2ac2c6829f0ade 0x1d04311855100fa 0x1d3c04f843303aa) (w 0x26c30580650c32 0x208400b84f10c2e 0x5c27886170e92 0xc4c19a80268037)) (q (w 0xfe42d385e909ea 0x11d4234805e803f 0x1e7c305402784ae 0x17e00d8017024e) (w 0x26e30581f5002d 0x27e24183e903e1 0x24ac080859d1205 0x27c448856d090a))))) (q (q (q (q (w 0x26c408877f0806 0x49c02f825f04ba 0x1d043a787690036 0x188c30c86170ad6) (w 0x5c2c6829f09e2 0x175200bc5d300fa 0x13cc00b807d005a 0x1ccc1e986de802f)) (q (w 0x17e06782948037 0x118203ec3e90a09 0x13f204dc2d701c6 0x135c078409f81ca) (w 0x2ae15e84fd0456 0x20ec3a78769004d 0x9e31186190c2e 0xfa41ec8485112d))) (q (q (w 0x1d43b880888173 0xebc19983ac817f 0x96424e851481e3 0x3e609181e481ef) (w 0x1040b980c100e9 0x18c194404181ae 0x28e06780a280c7 0x54008800b002d)) (q (w 0x62005c1910812 0xed4216842907d6 0x2c1a4840a8023 0x121c21683c30a6e) (w 0x5741298036802b 0x2fa01bc0af0372 0x2025c0890096 0x1412044c0d101b2)))) (q (q (q (w 0x5a057c61b02fe 0x260098009001e 0x8b404186d50e21 0x29c0758205029a) (w 0x4e06684fe801f 0x5ca037c49300dd 0x2413140bf8012 0x32600480c8819b)) (q (w 0x802058c0090161 0x2411540d18012 0x2ae00480aa81d7 0x1d0a004c0090081) (w 0xba020c3150622 0x102017c2cd0806 0xed400a40418632 0x2fe05e80be802b))) (q (q (w 0x3ee17986a30001 0xb2c16984590e59 0x1f72081c7330dfe 0x148400941098926) (w 0x15c00b40138776 0x149c21c405b80b6 0x1e62085c3f90e92 0x436201849b059a)) (q (w 0x43e175888105b5 0x1c5205fc0c3017d 0x2a088c46d0bd2 0x2e1da8011006a) (w 0x120c490401181ce 0x100c4c6403584ee 0x45e2288474822b 0x27a03dc54500f5))))))) (q (q (q (q (q (q (w 0x1d5c437409f8c12 0x18240728083057a 0xce30480328233 0x46e03084930d29) (w 0x1d3c030810b003d 0x185c3b487490c32 0x7e27786210bba 0x44400f80430e31)) (q (w 0x13bc30b87690712 0x25401c83bc8087 0x2dc04c891f1222 0x20ec03083e306aa) (w 0x18643a786230aa2 0x18842ee86170e92 0xbba01cc04309de 0x123402d831d0096))) (q (q (w 0x1b6406780a3001e 0x1ff438984e1006e 0x18415e89d913ae 0x182438a84ab0106) (w 0x1d243eb80430072 0x186430b85990aa2 0xca007c4ef0c46 0x1824003800f005a)) (q (w 0x115c07884c6801f 0x167c297837f0f7e 0xb4014403380c2 0x1034088801e806f) (w 0x7e27786170ed2 0x44414183130fc9 0x103421c84f507f2 0x1da43a486190e9e)))) (q (q (q (w 0xe631085dd0c2e 0x23e2021c47f00f9 0x16e402185af06b6 0x14c02780510066) (w 0x20ec0308039123e 0x180c30c874f0c46 0x45441081270c3e 0x185c3b48749006e)) (q (w 0x1c4b1800f09de 0x3e08c80078c12 0xaf407586670031 0x1d6438c80198c12) (w 0x48c109883b0c86 0x643894037846e 0x8dc003802b006e 0x1c01683b904ae))) (q (q (w 0x1d2c47d400f801e 0x1c1dc80aa806f 0x1b7401cc0670c12 0x1c015802d0a72) (w 0x1b62021c609001e 0x13a41c4877d0032 0xb40038039000e 0x1e304800f0086)) (q (w 0x1502007c6930166 0x1c3a00cc0b70b0e 0x3c003802d8d9a 0x1fac003895e8073) (w 0x5a021c03907a6 0x292025c05500b2 0xac2558007116e 0x10e02180390fd6))))) (q (q (q (q (w 0x4d202cc6090225 0x18240a640958c12 0x28e304814e8133 0x582033c60900cd) (w 0x18240b440a58c12 0x3ae30481748157 0x2a2053c609014d 0x182408340a98c12)) (q (w 0x41e30481b281e3 0x692064c6090191 0x1824056410b8c12 0x4463048166815b) (w 0x812089c60903c5 0x182401841158c12 0x34630480d08063 0x20a072c60901c9))) (q (q (w 0x182406740838c12 0x35630480d4819f 0x17a060c6090181 0x1824004405f8c12) (w 0x44431587568013 0x2ae07e80aa8233 0x47e00380430c8d 0x235a090c9b10e1d)) (q (w 0x1c090812b81ca 0x25a090c11f001e 0x1c3c094851d0246 0x4844d8836b04ae) (w 0x25e08f800f000e 0x62090c0cf01a1 0x4ac091809d07ce 0x6600386d70c96)))) (q (q (q (w 0x1c00783d30059 0x6608f80970032 0x4b636e802b0c95 0x31403a809d0169) (w 0x1d61bb8083019e 0x206428d83030cb9 0x1e342f285470c82 0x148c13084051292)) (q (w 0x10ac1e786f6813b 0x27433c87830dc2 0x1cb41bb813d00ea 0x4b4291836b07a6) (w 0x6400780070252 0x6608f80970086 0x1c00c89b10e19 0x1d9a00cc0190052))) (q (q (w 0x48c24980370b76 0x27c26b81188087 0x1c38783bb01ca 0x47c00786cd0106) (w 0x13fa03ac0190956 0x1b5c041c52100ce 0x1c3c09483bb01f2 0x1d41c78097800e)) (q (w 0x2760078019023e 0xeec04180430259 0x47c03a80970072 0x27400c8007001e) (w 0xdc2b28140800f 0x29c0548016801f 0xe6067808a8033 0x33c05e80c101e5)))))) (q (q (q (q (q (w 0x2a406a80ea8087 0xe203ac115002e 0x25ea041c05701c6 0x14c0de408b88f2) (w 0x126c07640978caa 0x173c0b5851f048a 0xfe44c3875507c6 0x21d436d86df00c2)) (q (w 0x1b9204ec6dd000e 0x27e1fc88750bb6 0x27c43a802b0139 0x8941228304813b) (w 0x1d5440a87890b8e 0xfe41f189871016 0x18400f87330e4a 0x7e04e83d3000e))) (q (q (w 0x1c37780250e49 0x9600f83f90116 0xfe438e83c51059 0xfe404580070056) (w 0x9a00fc01f004a 0x95c23a8231071a 0x1da4311883b0e22 0x7c36c84ef0c2e)) (q (w 0x45c1094025800e 0x95c3a587690462 0x408380088117 0x24c02680750146) (w 0x2dc05d81ab045a 0x1b6412b87bb04ea 0x151c2c780e5003e 0x1b6401587130116)))) (q (q (q (w 0xb2c18f4009803e 0x25c0a383b906de 0x22c2a380090246 0xac38986d904ae) (w 0x1c64012871b003e 0x4741ef4009803e 0x13bc48f804d0072 0xe61f48720804b)) (q (w 0x1bac388861b0a0e 0x13bc30c874f0e2a 0x1d2049c007003e 0x97c049822d0106) (w 0x7d411d819707a2 0x1c6406780250e26 0x13bc30b87690012 0x2ba012c01f0e36))) (q (q (w 0x15c42d781011246 0x13c02880328107 0x97c2018083123e 0x7d411d819707a2) (w 0x188c41d87150dd6 0x1da430c874f0e82 0x13bc30b87491042 0x7c09387130e22)) (q (w 0x7c38d8025000e 0x127a004c00907a6 0x1c4400487150dd6 0x158a012c007003e) (w 0x20446387590752 0x10cc3eb87690212 0x1c6c01587130926 0x7c0048711004a))))) (q (q (q (q (w 0xf642814081800e 0x21dc454803b0082 0x20431485e30bfa 0xbc38a86eb011e) (w 0xac38984930866 0x7c38880250e36 0xcec004c0070012 0xacc4484025803e)) (q (w 0xddc38a86eb07ae 0x7c38880090e06 0x269c4d2403b800e 0x7c004870306ee) (w 0x3dc09285848083 0x8f402081e70076 0x4342c786290b76 0x1b64045863704ae))) (q (q (w 0xac389843307a6 0x1c441bb80250e36 0x1c00f80090e06 0x2438183770d3a) (w 0x26003801f0e22 0x1c143af80110cdd 0x258c36d85230d26 0x7e00387230012)) (q (w 0x2562012c0e509fd 0x9409182130e96 0x1c74004851d076e 0x9600382570056) (w 0x1c9401286cd0e09 0x960038723003e 0x1c9401283d30db5 0x17a00fc007003e)))) (q (q (q (w 0x252012c0a504da 0x143a01dc0ad01ea 0x95c141802708a2 0x9e00f84ef0122) (w 0x1f7403b4041889a 0x1334288821103aa 0xec412f825d09a2 0x20ec30c850f075e)) (q (w 0x13bc30b87490c46 0xb2c0ed405f803e 0x247c026858900be 0x9c32586df00bf) (w 0x1de06784ef0012 0x19cc3e280ed1285 0x75400f875f011e 0x20ec219803500ca))) (q (q (w 0x18643a787410c46 0x185c3a4882100c2 0xa5201ac01f09de 0x13412680890192) (w 0x1d7c338891f0f3e 0xd406280090a46 0x215c33940358082 0x17c004404d88da)) (q (w 0x34401386df09de 0x1dc0598009006a 0xe43c740358d26 0x8fc127885f1046) (w 0x7c12b86ff0e66 0x17e00f808f0073 0x8c410984c30a29 0x1cb44ac874b0ed2)))))))) (q (q (q (q (q (q (w 0x17e01a825700be 0xb1424782fd0dd9 0x1c004836b0996 0x1c3c0628523004a) (w 0x2409086790eda 0x9601a805f0dca 0x41409f801d0bdd 0x15d42b985a30006)) (q (w 0x7629180108007 0x5201ac48300f9 0x14c322837101d2 0x2429187b1123e) (w 0x185c3b48041000e 0x7436f401589da 0x16bc20183fe8083 0x13c02880330082))) (q (q (w 0x24410891f006a 0x18643a786231076 0x13b430b87690e92 0x2cc00a8061003e) (w 0x560128693004e 0x6b40424033808e 0x5401282570072 0x1b9400e8032804b)) (q (w 0xb40048015004a 0x240958015802a 0x14dc24880de803b 0xdac43584d90b82) (w 0x1c00480150a3a 0x184416e8994804b 0x52417c810f0642 0x147401583bb06d6)))) (q (q (q (w 0x940048015005b 0xb3c0014025800e 0x97c12e84d11122 0x84c10881010906) (w 0x20ec2f285ef1242 0x17dc2fa85650bc6 0x13e442580370562 0x48c29b867d0922)) (q (w 0x136436e85c10866 0xdac43583d30036 0x1474274802b003e 0xe240128061003a) (w 0x1c0048015076e 0x1c01680088007 0x1cda001c0150006 0xc0148003004e))) (q (q (w 0x217c05c8524802b 0x1bec11f824f1046 0x7c00a802b0e56 0xc01482570006) (w 0x1c38e80f90007 0x14cc2ac80f0802b 0x7624f80028037 0x17f41f4892501d9)) (q (w 0x5b43eb88771256 0x25b437c81390bda 0x11e424986590246 0x8c00d401f8006) (w 0x46c0fb871c8037 0x18400380030e3e 0x33c07385668047 0x1b7c02688db0a2a))))) (q (q (q (q (w 0x6bc001800908da 0x185c30f87690c06 0x11e429d84ed045a 0x1844b180030046) (w 0x236c09d891e804b 0x1d04030801d121a 0x8c30f86030c32 0x76012800309e2)) (q (w 0x52011c0cb0005 0x1c00e87250056 0x17441a8000802b 0x18141098657023a) (w 0x1d6432185991076 0x95c38e801501ca 0x7400187250056 0x3ec04d4015800e))) (q (q (w 0xc25580e305ae 0x95c050402580ae 0x5600a800308f2 0x124c227801b0f41) (w 0xde429e401b8006 0x1d64037863b061e 0x6c0d58293049a 0x8c11a82450f06)) (q (w 0x184004840d045a 0x11e437280cf0e66 0x1c940478433005e 0x1c00e80150006) (w 0x1f5c22985b0804f 0x1804314862f0416 0xa64548183032a 0xc2498433004e)))) (q (q (q (w 0x9e003801d0e4a 0xb6071805b0085 0x1da449188910a25 0x17fc2fe87410a7a) (w 0x12442df84b304be 0x41c04a80fd0136 0x33414981ab017e 0x11e40678733005a)) (q (w 0x1c001801d0e4a 0x961da8024805f 0x4543c1802f0cf1 0x8c11a824500ea) (w 0x1c94030840d045a 0x1b9406780270e5a 0x1c00e8009002a 0xa4c01680cc805f))) (q (q (w 0xb60678075022a 0x641da803101dd 0xd3c1da84268063 0x144c25885ab07e2) (w 0x1c40d48491094a 0x7439284790012 0x1aa019c0070006 0x107c2d582d3094a)) (q (w 0x2422d80310dc2 0xcc00c80d9003a 0x29406c82650162 0x24067802d0192) (w 0x3240128074805b 0x33c004802d0186 0x180c3d887830cf2 0x22a431486310ed2)))))) (q (q (q (q (w 0x1034013872d005e 0x1b9439280030012 0x960038015003a 0x1c3c013c3770cfd) (w 0x1c9423c8025005b 0x960038003003a 0x35c010840704cd 0x42e08049008a)) (q (w 0x12ac437805709b2 0x941db80e50006 0x6ac1fa40218012 0x124c03a80210222) (w 0x5400186db08f2 0x1c01280e510de 0xc24980288043 0x108c2bb40298866))) (q (q (w 0x39402b84ff0002 0x1d400d81ab0042 0xa41168235048a 0x11e404780230cca) (w 0x39400186db0dbe 0x540128009076e 0x940048013000e 0x400986dc8003)) (q (w 0x24012802b002a 0x1b5c23c80268003 0x4c00380030db6 0x5401280010012) (w 0x1a402a88a08003 0x234025401386da 0x1fc1b085b500da 0x4c00c845b0dc2)))) (w 0xc255836d113e 0x6e00483b5003a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,40),(1,112),(3,229),(4,224),(5,1153045213960470687),(7,4169459613244970024977),(8,1153045213960741023),(9,8301904124665075474567),(10,65),(11,9798992004),(12,14295408774),(13,614082641906742088502368002193),(14,121),(15,477438192128639017),(17,827423),(19,884821),(21,2040039),(22,136353669906540),(29,8412562075508517732393),(44,11611185285),(48,67),(49,584374197137547174707463323780),(51,16711688377),(61,15975240682192081354760),(63,131956026753228),(67,8412426928482000076841),(76,101167016476820),(85,103366039601189),(102,106115691282591),(117,103366442385556),(127,972891881876021383),(129,74961038664435828714242089),(131,1532083),(133,77379665039929772560121872),(137,93700274348249801383215263),(138,117110606332051),(197,8781690634858644684966),(276,119859586490514),(333,77378373727299019018657893),(557,123709353992340),(568,1333127614860394513),(581,131957302001836),(670,229255758520412),(693,3547433),(735,508967237810896944),(736,123709354033357),(740,1873559574775898160),(826,202867479453756),(831,7248453714),(837,124809670992077),(880,9150598493085333971064),(890,9150454357554480742416),(961,9150310206077084893214),(1053,3547447),(1083,208914793406556),(1103,68010158000121807321170079),(1116,126458065109075),(1117,508966137695436848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693848 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x22ec30380d300f5 0x1722010c003096e 0xf3c1a6853d0922 0x1b8403f842700e6) (w 0x7439284ab0572 0x241da889f0006 0x122c0314025800e 0x31c370841902ca)) (q (w 0xf401f80db01c2 0x12ac44f802505da 0x704004800b076a 0x34001801d0cba) (w 0x19d2002c007000a 0xc23c84b70042 0x1616b80048043 0x15ac08980ab08e1))) (q (q (w 0xf3c43b86351076 0x1b8403f84270206 0x227c002801908b6 0x14c0e08021069e) (w 0xa3c144801b0cba 0x12ac1da800b0502 0x2401186790006 0xa6003801d0e4a)) (q (w 0x3ac08a8059002d 0x6c00c827d019a 0x70432e80138026 0x2c00e80030356) (w 0x62c2e040178012 0x124406e86e10d16 0x3fc2df803d007e 0x8a4012824d05da)))) (q (q (q (w 0x1c9400682d7000a 0xed444f8003003a 0x262002c0070012 0x15ac089847101fa) (w 0xf3c43b86351076 0x1b8403f84270206 0x227c002801908b6 0x19740298021069e)) (q (w 0x8c33c80030956 0x241da801d0e4a 0x4c0054005800e 0x41c01d400d8012) (w 0x340e886f50516 0xa400b800500f2 0x8c3c186790016 0x7c39686e5081a))) (q (q (w 0x1c9400480010e66 0x1c00e801500c2 0x1c9423c802c800b 0x1c00e80050006) (w 0x1b7c00f86dc800b 0x400a80610db6 0x2e00380050056 0x1c00180870e39)) (q (w 0x19cc00f8670801b 0x184008800d0046 0x2c290802b0002 0x42a008c009000a) (w 0x342498123001e 0x1e00380030e3a 0x4401180270cd5 0x24290800708f2))))) (q (q (w 0x14015800b00ce 0x19fa006c0030002 0x39c14d87071172 0x40038479001a) (w 0x1484033802b0006 0x4400480050016 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h43 h44 h52 h58 h59 h62 h63 h64 h100 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693848 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1336 u122 122),(R u63 (R u43 Z2394 43) 63),Z3828⟩,⟨Z402,Z1639,(R u62 Z2768 62),Z3984⟩,⟨Z896,(R u101 Z1894 101),(R u121 Z3150 121),Z4098⟩,⟨(R u85 Z1103 85),(R u57 Z2083 57),Z3572,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1444 u76 76) u91 91),Z2477,Z3863⟩,⟨(R u12 Z474 12),(R u37 (R u1 Z1666 1) 37),Z2838,Z4010⟩,⟨(R u27 Z944 27),(R u101 Z1937 101),Z3309,Z4143⟩,⟨(R u85 Z1159 85),(R Z2166 u122 122),Z3639,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u62 Z1518 62),Z2586,Z3885⟩,⟨Z660,(R u100 Z1754 100),(R Z2906 u116 116),Z4037⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1987 101),Z3341,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1201,(R Z2299 u61 61),Z3712,Z1201⟩⟩,⟨⟨Z247,(R u63 (R u27 Z1572 27) 63),(R Z2643 u116 116),Z3963⟩,⟨Z775,(R u100 Z1848 100),(R u121 Z2943 121),Z4074⟩,⟨(R u85 Z1060 85),(R u100 Z2044 100),Z3505,(R u85 Z1060 85)⟩,⟨Z1232,(R u14 Z2344 14),Z3764,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1340 u122 122),Z2417,Z3833⟩,⟨(R u65 Z434 65),Z1645,Z2792,Z3992⟩,⟨Z906,(R u101 Z1901 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4118⟩,⟨(R u85 Z1109 85),Z2117,Z3578,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1487 85),Z2484,Z3873⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),(R Z2858 u127 127),Z4019⟩,⟨Z959,Z1957,(R (R Z3314 u126 126) u127 127),Z4149⟩,⟨Z1180,(R u43 Z2181 43),Z3651,Z1180⟩⟩,⟨⟨(R u65 Z128 65),Z1537,(R Z2592 u122 122),Z3900⟩,⟨(R u14 Z677 14),Z1763,(R Z2910 u116 116),Z4043⟩,⟨Z1026,(R u101 Z1998 101),Z3433,Z1026⟩,⟨Z1216,(R u101 Z2317 101),Z3718,Z1216⟩⟩,⟨⟨Z331,(R (R Z1602 u91 91) u127 127),Z2700,Z3968⟩,⟨Z823,(R u100 Z1862 100),Z3052,Z4082⟩,⟨(R u85 Z1065 85),Z2051,Z3512,(R u85 Z1065 85)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u62 (R u14 Z2349 14) 62),Z3780,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z2457 u16 16) u44 44),Z3840⟩,⟨Z455,Z1652,Z2806,Z4000⟩,⟨Z925,(R u37 Z1907 37),(R u63 Z3231 63),Z4133⟩,⟨(R u21 Z1130 21),(R Z2142 u58 58),Z3615,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u62 Z1504 62),Z2488,Z3877⟩,⟨(R (R (R Z563 u76 76) u91 91) u107 107),Z1712,(R (R Z2880 u52 52) u64 64),Z4025⟩,⟨Z981,(R u37 Z1961 37),Z3322,Z4155⟩,⟨Z1191,(R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59),Z3668,Z1191⟩⟩,⟨⟨(R u12 Z155 12),(R u63 Z1557 63),Z2613,Z3905⟩,⟨(R u14 Z690 14),(R Z1788 u36 36),(R u57 Z2928 57),Z4047⟩,⟨Z1036,Z2019,Z3439,Z1036⟩,⟨Z1222,Z2330,Z3724,Z1222⟩⟩,⟨⟨Z343,Z1608,(R u101 (R u85 Z2736 85) 101),Z3974⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1868 100) u116 116),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4088⟩,⟨(R u85 Z1073 85),Z2057,Z3521,(R u85 Z1073 85)⟩,⟨Z1305,Z2382,Z3787,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1433,Z2464,Z3859⟩,⟨(R u14 (R u12 Z470 12) 14),Z1656,(R u63 Z2815 63),Z4004⟩,⟨Z930,(R u37 Z1913 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4137⟩,⟨(R u21 Z1142 21),Z2154,Z3619,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u62 Z1513 62),(R (R Z2562 u52 52) u58 58),Z3881⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u100 Z1749 100),Z2893,Z4030⟩,⟨Z990,(R u37 Z1974 37),Z3331,Z990⟩,⟨Z1197,(R u100 Z2263 100),Z3691,Z1197⟩⟩,⟨⟨(R u100 Z180 100),(R u63 Z1562 63),(R (R Z2619 u52 52) u59 59),Z3913⟩,⟨(R (R Z747 u11 11) u16 16),Z1810,(R u121 Z2937 121),Z4070⟩,⟨(R Z1040 u116 116),Z2031,Z3488,(R Z1040 u116 116)⟩,⟨Z1228,(R u62 (R u14 Z2339 14) 62),Z3759,Z1228⟩⟩,⟨⟨Z353,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u62 Z2764 62),Z3978⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R (R Z3100 u116 116) u122 122),Z4093⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3564,(R u21 Z1080 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u63 (R u43 Z2388 43) 63),Z3820,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1337 u122 122),(R u63 (R u43 Z2399 43) 63),Z3829⟩,⟨Z403,Z1641,(R u62 Z2770 62),Z3987⟩,⟨Z898,(R u101 Z1895 101),(R u62 Z3178 62),Z4115⟩,⟨(R u85 Z1105 85),(R u121 Z2096 121),Z3574,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1445 u76 76) u91 91),Z2481,Z3864⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1672 1) 37),Z2839,Z4011⟩,⟨(R u27 Z945 27),(R u101 Z1939 101),Z3310,Z4144⟩,⟨(R u85 Z1168 85),(R Z2167 u122 122),Z3641,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u62 (R u14 Z1519 14) 62),(R (R Z2588 u116 116) u122 122),Z3886⟩,⟨(R (R Z665 u69 69) u78 78),Z1755,(R Z2907 u116 116),Z4039⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1995 101),Z3395,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1202,(R u101 Z2304 101),Z3713,Z1202⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1582,(R Z2644 u116 116),Z3964⟩,⟨Z811,(R u100 Z1851 100),(R u121 Z2944 121),Z4075⟩,⟨(R u85 Z1061 85),Z2045,Z3506,(R u85 Z1061 85)⟩,⟨Z1235,(R u62 (R u14 Z2345 14) 62),Z3775,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1352 27),(R (R Z2434 u107 107) u127 127),Z3835⟩,⟨(R u65 Z437 65),Z1647,(R Z2801 u126 126),Z3995⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4119⟩,⟨(R u85 Z1110 85),(R (R Z2138 u44 44) u58 58),Z3579,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1496,Z2485,Z3874⟩,⟨(R (R Z506 u76 76) u78 78),(R u101 (R u65 Z1698 65) 101),Z2859,Z4020⟩,⟨Z968,Z1958,Z3317,Z4150⟩,⟨Z1182,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3661,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1550 u78 78) u126 126),(R (R Z2593 u116 116) u122 122),Z3901⟩,⟨(R u14 Z681 14),Z1765,(R Z2911 u116 116),Z4044⟩,⟨Z1027,(R u101 Z2000 101),Z3434,Z1027⟩,⟨Z1217,(R u101 Z2320 101),Z3719,Z1217⟩⟩,⟨⟨Z334,(R (R Z1604 u91 91) u127 127),(R u37 (R u21 Z2710 21) 37),Z3970⟩,⟨(R (R Z829 u76 76) u78 78),(R (R u100 Z1865 100) u116 116),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4085⟩,⟨(R u85 Z1066 85),(R u100 Z2054 100),Z3515,(R u85 Z1066 85)⟩,⟨(R u121 Z1268 121),Z2356,Z3783,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3841⟩,⟨Z459,Z1653,(R u63 Z2811 63),Z4001⟩,⟨Z926,(R u37 Z1908 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4134⟩,⟨(R u21 Z1131 21),(R (R Z2143 u44 44) u58 58),Z3616,(R u21 Z1131 21)⟩⟩,⟨⟨Z87,(R u62 Z1507 62),(R u57 Z2490 57),Z3878⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1729,(R (R Z2881 u52 52) u64 64),Z4027⟩,⟨(R Z983 u91 91),(R u37 Z1969 37),Z3325,Z4156⟩,⟨Z1192,(R (R u43 (R Z2196 u11 11) 43) u59 59),Z3670,Z1192⟩⟩,⟨⟨(R u12 Z158 12),(R u27 Z1558 27),(R (R Z2615 u52 52) u59 59),Z3907⟩,⟨(R u14 Z691 14),(R u100 Z1797 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4065⟩,⟨(R Z1037 u116 116),Z2021,Z3454,(R Z1037 u116 116)⟩,⟨Z1223,(R u62 Z2332 62),Z3737,Z1223⟩⟩,⟨⟨Z344,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3975⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1869 100) u116 116),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4089⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2061,Z3524,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u43 Z2383 43),Z3789,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1435,Z2468,Z3860⟩,⟨(R u14 (R u12 Z471 12) 14),Z1657,(R u63 Z2823 63),Z4007⟩,⟨Z932,(R u101 Z1932 101),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4138⟩,⟨(R u21 Z1144 21),Z2156,Z3620,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u14 Z1514 14),(R (R Z2563 u52 52) u58 58),Z3882⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u100 Z1750 100),Z2899,Z4031⟩,⟨Z1001,Z1983,Z3333,Z1001⟩,⟨Z1198,(R u100 Z2266 100),Z3707,Z1198⟩⟩,⟨⟨(R u100 Z183 100),(R u63 Z1563 63),(R Z2620 u59 59),Z3914⟩,⟨Z771,(R Z1817 u107 107),(R u121 Z2938 121),Z4071⟩,⟨(R Z1041 u116 116),(R Z2033 u36 36),Z3491,(R Z1041 u116 116)⟩,⟨Z1229,(R u62 Z2341 62),Z3760,Z1229⟩⟩,⟨⟨(R Z379 u16 16),Z1634,Z2765,Z3981⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R Z3101 u122 122),Z4095⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),Z3566,(R u21 Z1081 21)⟩,⟨Z1316,(R u43 Z2389 43),Z3825,Z1316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1338 u122 122),(R u63 (R u43 Z2401 43) 63),Z3830⟩,⟨Z404,Z1643,(R u62 Z2771 62),Z3988⟩,⟨Z899,(R u101 Z1896 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4116⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),Z3575,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1449 21),Z2482,Z3866⟩,⟨(R u14 Z478 14),(R u37 (R u1 Z1677 1) 37),Z2851,Z4012⟩,⟨(R u27 Z954 27),(R u101 Z1940 101),(R (R Z3311 u126 126) u127 127),Z4145⟩,⟨(R u85 Z1170 85),(R Z2168 u122 122),Z3645,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u62 (R u14 Z1520 14) 62),(R (R Z2589 u116 116) u122 122),Z3897⟩,⟨(R (R Z668 u69 69) u78 78),Z1756,(R Z2908 u116 116),Z4041⟩,⟨Z1017,(R u101 Z1996 101),Z3399,Z1017⟩,⟨Z1213,(R u101 Z2310 101),Z3715,Z1213⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1587,(R Z2645 u116 116),Z3966⟩,⟨Z812,(R u100 Z1855 100),(R (R u121 Z2945 121) u122 122),Z4076⟩,⟨(R u85 Z1062 85),(R u100 Z2048 100),Z3508,(R u85 Z1062 85)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u62 Z2346 62),Z3776,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2435,Z3837⟩,⟨(R u65 Z443 65),Z1649,(R Z2803 u126 126),Z3996⟩,⟨Z923,Z1905,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4120⟩,⟨(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),Z3613,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1500,Z2486,Z3875⟩,⟨(R (R (R Z561 u76 76) u91 91) u107 107),(R u101 (R u65 Z1703 65) 101),Z2862,Z4021⟩,⟨Z969,(R u37 Z1959 37),Z3318,Z4151⟩,⟨Z1187,(R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59),Z3663,Z1187⟩⟩,⟨⟨Z141,Z1553,Z2594,Z3903⟩,⟨(R u14 Z688 14),(R u43 Z1782 43),(R u57 Z2926 57),Z4045⟩,⟨Z1029,Z2009,Z3436,Z1029⟩,⟨Z1219,Z2325,Z3721,Z1219⟩⟩,⟨⟨Z335,(R (R Z1605 u91 91) u127 127),(R u37 (R u21 Z2716 21) 37),Z3972⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1866 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4086⟩,⟨(R u85 Z1068 85),(R u100 Z2055 100),Z3517,(R u85 Z1068 85)⟩,⟨(R u121 Z1271 121),Z2366,Z3784,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3854⟩,⟨(R u14 (R u12 Z460 12) 14),Z1654,Z2812,Z4002⟩,⟨Z927,(R u37 Z1910 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4135⟩,⟨(R u21 Z1133 21),Z2147,Z3617,(R u21 Z1133 21)⟩⟩,⟨⟨Z88,(R u62 (R u14 Z1510 14) 62),(R u121 Z2516 121),Z3879⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R Z1734 u36 36),(R (R Z2884 u52 52) u64 64),Z4028⟩,⟨(R Z988 u91 91),(R u37 Z1970 37),Z3327,Z4157⟩,⟨Z1195,(R u100 Z2260 100),Z3680,Z1195⟩⟩,⟨⟨(R u100 Z174 100),(R u27 Z1559 27),(R (R Z2616 u52 52) u59 59),Z3909⟩,⟨(R (R u14 Z694 14) u16 16),(R u100 Z1798 100),(R u121 Z2935 121),Z4066⟩,⟨(R Z1038 u116 116),Z2025,Z3458,(R Z1038 u116 116)⟩,⟨Z1225,(R u14 Z2333 14),Z3756,Z1225⟩⟩,⟨⟨Z346,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3976⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1870 100) u116 116),Z3085,Z4090⟩,⟨(R u21 Z1077 21),Z2064,Z3525,(R u21 Z1077 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u63 Z2385 63),Z3791,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1438,Z2469,Z3861⟩,⟨(R u14 (R u12 Z472 12) 14),Z1658,(R u63 Z2824 63),Z4008⟩,⟨Z936,(R u101 Z1934 101),Z3307,Z4141⟩,⟨(R u85 Z1156 85),Z2161,Z3632,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u62 Z1515 62),(R (R Z2565 u52 52) u58 58),Z3883⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u100 Z1752 100),Z2900,Z4035⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1985 101),Z3337,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1199,(R u37 Z2278 37),Z3708,Z1199⟩⟩,⟨⟨(R u100 Z186 100),(R u63 (R u27 Z1566 27) 63),(R Z2641 u116 116),Z3915⟩,⟨Z772,(R u100 Z1845 100),(R u121 Z2939 121),Z4072⟩,⟨(R u21 Z1044 21),(R u100 Z2042 100),Z3495,(R u21 Z1044 21)⟩,⟨Z1230,(R u14 Z2342 14),Z3762,Z1230⟩⟩,⟨⟨Z396,Z1636,Z2766,Z3982⟩,⟨Z883,(R u101 Z1891 101),(R (R Z3102 u116 116) u122 122),Z4096⟩,⟨(R u21 Z1083 21),(R u57 (R u43 Z2076 43) 57),Z3569,(R u21 Z1083 21)⟩,⟨Z1322,(R u63 Z2390 63),Z3826,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1339 u122 122),Z2412,Z3832⟩,⟨Z406,Z1644,Z2791,Z3991⟩,⟨Z904,(R u101 Z1898 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4117⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),Z3577,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1481 85),Z2483,Z3868⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),(R Z2856 u127 127),Z4017⟩,⟨(R u27 Z956 27),(R u101 Z1941 101),(R (R Z3313 u126 126) u127 127),Z4148⟩,⟨(R u85 Z1171 85),(R Z2169 u122 122),Z3649,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1527,(R (R Z2591 u116 116) u122 122),Z3899⟩,⟨(R (R Z669 u69 69) u78 78),Z1758,Z2909,Z4042⟩,⟨Z1020,(R u101 Z1997 101),Z3432,Z1020⟩,⟨Z1215,(R u101 Z2311 101),Z3716,Z1215⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1601 u91 91) u127 127),Z2646,Z3967⟩,⟨Z813,(R u100 Z1859 100),(R u121 Z3027 121),Z4081⟩,⟨(R u85 Z1064 85),(R u100 Z2049 100),Z3510,(R u85 Z1064 85)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u62 (R u14 Z2348 14) 62),Z3778,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3839⟩,⟨(R u65 Z450 65),Z1650,(R Z2804 u126 126),Z3999⟩,⟨Z924,(R u37 Z1906 37),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4121⟩,⟨(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),Z3614,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u14 Z1503 14),Z2487,Z3876⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),(R u101 (R u65 Z1704 65) 101),Z2863,Z4023⟩,⟨Z972,(R u37 Z1960 37),Z3321,Z4154⟩,⟨Z1189,(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),Z3665,Z1189⟩⟩,⟨⟨(R u12 Z149 12),(R u27 Z1554 27),Z2610,Z3904⟩,⟨(R u14 Z689 14),(R u43 Z1785 43),(R u57 Z2927 57),Z4046⟩,⟨Z1032,Z2011,Z3437,Z1032⟩,⟨Z1221,Z2329,Z3722,Z1221⟩⟩,⟨⟨Z336,Z1606,(R u37 (R u21 Z2719 21) 37),Z3973⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1867 100) u116 116),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4087⟩,⟨(R u85 Z1069 85),(R u100 Z2056 100),Z3519,(R u85 Z1069 85)⟩,⟨Z1288,(R (R Z2379 u78 78) u126 126),Z3786,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1431,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3858⟩,⟨(R u12 Z462 12),Z1655,(R u63 Z2814 63),Z4003⟩,⟨Z929,(R u37 Z1911 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4136⟩,⟨(R u21 Z1140 21),Z2148,Z3618,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u14 Z1512 14),Z2541,Z3880⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R Z1735 u36 36),(R (R Z2885 u52 52) u64 64),Z4029⟩,⟨Z989,(R u37 Z1972 37),Z3328,Z4162⟩,⟨Z1196,Z2261,Z3689,Z1196⟩⟩,⟨⟨(R u100 Z177 100),(R u63 (R u27 Z1560 27) 63),(R (R Z2618 u52 52) u59 59),Z3910⟩,⟨(R (R u14 Z695 14) u16 16),(R u100 Z1801 100),(R u121 Z2936 121),Z4068⟩,⟨(R Z1039 u116 116),Z2026,Z3467,(R Z1039 u116 116)⟩,⟨Z1226,(R u62 Z2335 62),Z3758,Z1226⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2753,Z3977⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3099 u116 116) u122 122),Z4092⟩,⟨(R u21 Z1078 21),(R u57 (R u43 Z2067 43) 57),Z3563,(R u21 Z1078 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u43 Z2387 43),Z3792,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1441 u76 76) u91 91),Z2475,Z3862⟩,⟨(R u12 Z473 12),Z1659,Z2829,Z4009⟩,⟨(R u27 Z941 27),(R u101 Z1936 101),Z3308,Z4142⟩,⟨(R u85 Z1157 85),(R Z2164 u122 122),Z3635,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u62 (R u14 Z1516 14) 62),(R (R Z2567 u52 52) u58 58),Z3884⟩,⟨Z618,(R u100 Z1753 100),Z2901,Z4036⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1986 101),Z3339,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1200,(R u37 Z2287 37),Z3710,Z1200⟩⟩,⟨⟨(R Z188 u76 76),(R u63 (R u27 Z1571 27) 63),(R Z2642 u116 116),Z3962⟩,⟨Z774,(R u100 Z1846 100),(R u121 Z2942 121),Z4073⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2043 100),Z3500,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1231,(R u62 Z2343 62),Z3763,Z1231⟩⟩,⟨⟨Z401,Z1637,(R u62 Z2767 62),Z3983⟩,⟨Z894,(R u101 Z1892 101),(R (R Z3104 u116 116) u122 122),Z4097⟩,⟨(R u21 Z1085 21),(R u57 (R u43 Z2080 43) 57),Z3570,(R u21 Z1085 21)⟩,⟨Z1328,(R u63 Z2392 63),Z3827,Z1328⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
