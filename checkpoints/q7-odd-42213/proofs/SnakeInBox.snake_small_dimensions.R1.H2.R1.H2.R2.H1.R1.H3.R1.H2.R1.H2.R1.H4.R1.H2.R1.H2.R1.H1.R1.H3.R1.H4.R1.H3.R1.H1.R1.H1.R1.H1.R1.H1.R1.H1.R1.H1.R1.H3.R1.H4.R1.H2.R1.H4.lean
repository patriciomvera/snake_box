import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2753218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767331) (lf 57349) (lf 57349)) (lf 1368103) (lf 6241755205) (lf 1067481769849749676)) (node (node (lf 2751602697) (lf 139652204838996) (lf 2751602697) (lf 2751602697)) (lf 11611185293) (lf 121510330785989) (lf 139105067180253)) (node (lf 46730922074117) (lf 12416606375) (lf 12839492372788972978204) (lf 3162407)) (node (lf 7969822190145161576596) (lf 1614019) (lf 1876069) (lf 13087408144))) (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 1695823) (lf 7449976913)) (node (node (lf 9887797121271134789636) (lf 136354877866086) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 119311441748167) (lf 141304358887647)) (node (lf 117108525703317) (lf 16711622809) (lf 139103053717661) (lf 3277119)) (node (lf 990879889489084564) (lf 125908377182341) (lf 1062977070777794724) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 125356405981236) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 13893165199) (lf 2056403)) (node (lf 360314359609655304) (lf 401449) (lf 14564384921) (lf 3162371)) (node (lf 47830836387863) (lf 483357) (lf 14967038159) (lf 3244381)) (node (lf 319523) (lf 127008023044231) (lf 1044962122311188646) (lf 116558702215196))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 5839151123) (lf 8523833435)) (node (lf 14161191059) (lf 1532083) (lf 16846135515) (lf 3178773)) (node (lf 13745371906056) (lf 4228243487) (lf 17248788689) (lf 3244399)) (node (lf 88255274378863047984037892) (lf 745551) (lf 1958123) (lf 14362001438)))) (node (node (node (node (lf 286727) (lf 15301640227) (lf 286727) (lf 286727)) (lf 10846892702916925472774) (lf 3984911095072614285324) (lf 7449927759)) (node (node (lf 92918464454791) (lf 15772336214) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 990910679573217476) (lf 139105000063196)) (node (lf 46732801122309) (lf 12416508055) (lf 16980353243) (lf 3309863)) (node (lf 1269787) (lf 1613893) (lf 59380406698020) (lf 126453501706256))) (node (node (node (lf 872488965) (lf 117659019165736) (lf 872488965) (lf 872488965)) (lf 26391030841352) (lf 6375989319) (lf 7382859856)) (node (node (lf 112710479126669) (lf 16644923512) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 122609976631495) (lf 140204578693311)) (node (lf 99516339626117) (lf 136901614182553) (lf 69825364451415) (lf 3293509)) (node (lf 34636696838159) (lf 1630279) (lf 60480052543558) (lf 10201423896))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 1712209) (lf 1728691)) (node (lf 7674638256168252850316) (lf 97318390276241) (lf 16711884953) (lf 3252619)) (node (lf 10256524826167014998022) (lf 434221) (lf 140202699579599) (lf 3211615)) (node (lf 1368227) (lf 5436399685) (lf 128108608659625) (lf 10469859356))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 14698602707) (lf 17114833147)) (node (lf 14161240211) (lf 3557187621) (lf 16846119067) (lf 3326229)) (node (lf 1677885448) (lf 69823216607263) (lf 17248755873) (lf 3187075)) (node (lf 125905692598437) (lf 1679555) (lf 8389501029) (lf 1925150)))) (node (node (node (node (lf 9518817198302440767492) (lf 876579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11342766215) (lf 14027432077) (lf 69826438291535)) (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 990910679573102740) (lf 69827243663423)) (node (lf 86321931657363) (lf 101167016493206) (lf 14832804045) (lf 3244331)) (node (lf 102265051635858) (lf 5704818693) (lf 130307766132933) (lf 85772107743256))) (node (node (node (lf 1409392645) (lf 15771959336) (lf 1409392645) (lf 1409392645)) (lf 128104447402121) (lf 7449731087) (lf 1007715)) (node (node (lf 9961593105863934074886) (lf 17047576702) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719377) (lf 999917878962176150) (lf 1153061709118423230)) (node (lf 6641530511650192507012) (lf 483379) (lf 52232641437727) (lf 3342663)) (node (lf 423372451913875478) (lf 5839052807) (lf 495452590436827174) (lf 139648178307096))) (node (node (node (lf 1543577607) (lf 14228676692) (lf 1543577607) (lf 1543577607)) (lf 483363) (lf 14027448465) (lf 140754200363224)) (node (lf 1543675923) (lf 97318323159184) (lf 6241869907) (lf 3326211)) (node (lf 10268893319) (lf 1024045) (lf 14967087265) (lf 3162467)) (node (lf 29140078370853) (lf 5369282628) (lf 136355080093864) (lf 139648446742556))) (node (node (node (lf 22541666164743) (lf 17047249022) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 1744981) (lf 17114816699)) (node (lf 29138736029715) (lf 29140413874196) (lf 51133398294557) (lf 3277079)) (node (lf 119307280507017) (lf 139650796044462) (lf 1153043565163184288) (lf 83572547584016)) (node (lf 99517413499013) (lf 1925327) (lf 8389500973) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 16912449571) (lf 1597573) (lf 1597573)) (lf 15503515783) (lf 15906611405) (lf 140203773452463)) (node (node (lf 756688309476966532) (lf 138553766936676) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819243183) (lf 51682885648406) (lf 69827176415294)) (node (lf 117108525670547) (lf 12416622745) (lf 14832738461) (lf 3277107)) (node (lf 1286173) (lf 97926681115943859833552900) (lf 1062977070778040516) (lf 92369177608216))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 128105521225897) (lf 16040730831) (lf 811059)) (node (lf 113261375783055) (lf 3288703017) (lf 14564384981) (lf 17249067261)) (node (lf 1237015) (lf 12550824091) (lf 12913148743045081579550) (lf 3260747)) (node (lf 10805813393) (lf 98531217821735768159698950) (lf 127008828350631) (lf 92369446043676))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 5839167571) (lf 2056315)) (node (lf 3025491222364862709779) (lf 11289668610479358230546) (lf 8255168603) (lf 3178765)) (node (lf 14429642887) (lf 11658900732827557789724) (lf 17248805025) (lf 3260781)) (node (lf 55528088969221) (lf 647245) (lf 909419) (lf 12080021534))) (node (node (node (lf 1677795333) (lf 14227955796) (lf 1677795333) (lf 1677795333)) (lf 892973) (lf 50583239802900) (lf 8389615725)) (node (lf 15944596496389) (lf 828761849185206420) (lf 68725718556701) (lf 3227941)) (node (lf 119309428007061) (lf 565315) (lf 6913040483) (lf 10939924496)) (node (lf 6641602578041397330052) (lf 1679437) (lf 139104127590605) (lf 548899))))) (node (node (node (node (node (lf 155653) (lf 14228414548) (lf 155653) (lf 155653)) (lf 25841275035655) (lf 7315497029) (lf 1135037413930401964)) (node (node (lf 2751668233) (lf 125358687682646) (lf 2751668233) (lf 2751668233)) (lf 15906218149) (lf 117112149942421) (lf 1153060609606910172)) (node (lf 46732801155093) (lf 12416606359) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 7969822186296669536392) (lf 1630403) (lf 55531981545509) (lf 116557896908816))) (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 5436465223) (lf 7449976881)) (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 119311441748119) (lf 141304358887615)) (node (lf 99516071190661) (lf 101716973658265) (lf 139103053652125) (lf 3350935)) (node (lf 990879889489084556) (lf 954875284410613892) (lf 1892455) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 8560118005452542083208) (lf 16040845519) (lf 2056371)) (node (lf 6493974569610265067656) (lf 3288670225) (lf 16711885013) (lf 3187075)) (node (lf 47830433718279) (lf 1024059) (lf 17114587351) (lf 3277149)) (node (lf 417827) (lf 963883583311200390) (lf 1071984270166769830) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 1597547) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 14430150867) (lf 8523833403)) (node (lf 10403111059) (lf 1466515) (lf 16846151899) (lf 3227925)) (node (lf 1677901844) (lf 8523341871) (lf 17248788641) (lf 3285391)) (node (lf 88255274414894044026257412) (lf 745539) (lf 1925347) (lf 15301640222)))) (node (node (node (node (lf 548871) (lf 15302156388) (lf 548871) (lf 548871)) (lf 10847144907794593103878) (lf 14027432133) (lf 7449927727)) (node (node (lf 92919001325703) (lf 136353804124246) (lf 92919001325703) (lf 92919001325703)) (lf 3288719399) (lf 990910679573217428) (lf 140754468831452)) (node (lf 83417800140907063963435012) (lf 12819161239) (lf 14832853149) (lf 3326247)) (node (lf 17044376608787) (lf 5704884293) (lf 55531914428452) (lf 136349106503696))) (node (node (node (lf 1409359877) (lf 125355600674856) (lf 1409359877) (lf 1409359877)) (lf 26391030824968) (lf 7449731143) (lf 7382859824)) (node (node (lf 112710479093893) (lf 16912449643) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 118211661586583) (lf 140203773386943)) (node (lf 117108525670533) (lf 1116994424494424216) (lf 52232909938719) (lf 3342661)) (node (lf 52231030431767) (lf 5839118407) (lf 60480052543526) (lf 15771828248))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 663631) (lf 137454121795762)) (node (lf 7674638256168252850312) (lf 97318457409704) (lf 1117012018962530456) (lf 3260675)) (node (lf 10256777031044682629126) (lf 434205) (lf 1144036915530088654) (lf 3244383)) (node (lf 1466531) (lf 4765294601) (lf 136904835915945) (lf 15771861020))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 14430134419) (lf 16980599003)) (node (lf 7748434236364146507923) (lf 3557187605) (lf 9224371956933029675162) (lf 3162391)) (node (lf 101715631349911) (lf 11732696719070832476190) (lf 1153043565163249872) (lf 3219847)) (node (lf 99517145063557) (lf 1794253) (lf 7315693645) (lf 16643981342)))) (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 15503532199) (lf 14832738501) (lf 69826438291503)) (node (node (lf 92919001391241) (lf 15301697636) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 1761367) (lf 69826438225983)) (node (lf 99516071190675) (lf 104465954029718) (lf 16980353237) (lf 3260715)) (node (lf 119857237680274) (lf 6778560517) (lf 130307766132901) (lf 10200793112))) (node (node (node (lf 2483200005) (lf 136350717116456) (lf 2483200005) (lf 2483200005)) (lf 101716168319113) (lf 4058707078566841466894) (lf 1007699)) (node (node (lf 96216999387271) (lf 138555109113976) (lf 96216999387271) (lf 96216999387271)) (lf 401455) (lf 972895731106496662) (lf 1153061708313116862)) (node (lf 7822122132367603810436) (lf 483355) (lf 69825364418591) (lf 3162443)) (node (lf 423372451913875470) (lf 6912794631) (lf 131407277777095) (lf 10469228572))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 14027432081) (lf 140754200363192)) (node (lf 1812111379) (lf 1466419) (lf 8255152219) (lf 3350935)) (node (lf 118207768879239) (lf 1024029) (lf 17248805081) (lf 3228003)) (node (lf 55528357437477) (lf 4698177544) (lf 136355080077480) (lf 286750))) (node (node (node (lf 1677795335) (lf 117661971955796) (lf 1677795335) (lf 1677795335)) (lf 368677) (lf 51132995624981) (lf 16846119099)) (node (lf 46730922074131) (lf 101716973625493) (lf 68725718605853) (lf 3293463)) (node (lf 119309428007063) (lf 516145) (lf 1153043564894748832) (lf 85771570872336)) (node (lf 125906229502117) (lf 1794243) (lf 7315497005) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 14832738445) (lf 131407143362735)) (node (node (lf 756688309946753158) (lf 139653278580836) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879702671) (lf 47834259308566) (lf 69826371108926)) (node (lf 117110136283283) (lf 16711622837) (lf 16980353181) (lf 3309875)) (node (lf 1946329101) (lf 125908377247941) (lf 1062977070778040484) (lf 98966247473176))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 128105521160329) (lf 14027448463) (lf 679987)) (node (lf 113261375774854) (lf 401453) (lf 136903762043093) (lf 17249067257)) (node (lf 17044108140563) (lf 16845856923) (lf 12913288357382577569822) (lf 3293515)) (node (lf 10805780625) (lf 127008023109831) (lf 131407143297191) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 6107603027) (lf 8523849851)) (node (lf 10134659219) (lf 1482931) (lf 4501428942933745877018) (lf 3162383)) (node (lf 963853893275631750) (lf 1564735) (lf 14832836817) (lf 3309933)) (node (lf 55528894341157) (lf 630851) (lf 876643) (lf 548894))) (node (node (node (lf 2751537157) (lf 15772319828) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 46734747664404) (lf 8389615709)) (node (lf 29139004497941) (lf 99517749035156) (lf 68725718491165) (lf 3260709)) (node (lf 119309428072601) (lf 581699) (lf 106993846205060452603936802) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 139104127590573) (lf 1597475))))) (node (node (node (node (node (lf 548869) (lf 14362001443) (lf 548869) (lf 548869)) (lf 56628003282983) (lf 7315628109) (lf 1957999)) (node (node (lf 79790579942186610048679940) (lf 126458199326806) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218125) (lf 121510599237781) (lf 140754468946156)) (node (lf 46731190509573) (lf 12819308711) (lf 12839492372788570325020) (lf 3227943)) (node (lf 7969822190145161576584) (lf 1728707) (lf 59930162274341) (lf 117657408552976))) (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030841380) (lf 6376005711) (lf 7449747505)) (node (node (lf 95117487743109) (lf 139653412798566) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 122610110881991) (lf 140204578824415)) (node (lf 117108257235077) (lf 136901614280873) (lf 9298154428528259072156) (lf 3178821)) (node (lf 990879889489035404) (lf 1026932878448541828) (lf 56631493189671) (lf 125354526933016))) (node (node (node (lf 13221601413) (lf 12080472116) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123400) (lf 14966972559) (lf 1859795)) (node (lf 7674566190327676371080) (lf 401425) (lf 14564368537) (lf 3195139)) (node (lf 47830836371475) (lf 8389091381) (lf 17114587343) (lf 3293533)) (node (lf 811043) (lf 1035941177349128326) (lf 1071983720075411622) (lf 125354795368476))) (node (node (node (lf 13355835527) (lf 1925315) (lf 13355835527) (lf 13355835527)) (lf 1925307) (lf 14698586323) (lf 8255135803)) (node (lf 12013723795) (lf 12550824083) (lf 14967070875) (lf 3277077)) (node (lf 13745371906056) (lf 8523341855) (lf 17248755921) (lf 3252619)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 2056427) (lf 15435874334)))) (node (node (node (node (lf 286739) (lf 15435874339) (lf 286739) (lf 286739)) (lf 11745435815) (lf 14832771277) (lf 8523735119)) (node (node (lf 84122371432581) (lf 138552827412566) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 972894631594852500) (lf 2089087)) (node (lf 83418980732527781374738436) (lf 104465954128038) (lf 139103053766869) (lf 3162411)) (node (lf 102814874558611) (lf 6778626117) (lf 59380406452260) (lf 138548129792016))) (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 5302181903) (lf 7382630448)) (node (node (lf 112711552966797) (lf 16913358972) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 122609976533143) (lf 1153061709118554334)) (node (lf 117110136348821) (lf 1531963) (lf 69825364451359) (lf 3211591)) (node (lf 279240221072211982) (lf 6912860231) (lf 56631426072614) (lf 136349643374616))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 663629) (lf 2039929)) (node (lf 7674638256168252833928) (lf 97318457409680) (lf 1794139) (lf 3293443)) (node (lf 10268893331) (lf 1024053) (lf 14967087321) (lf 3318163)) (node (lf 1859747) (lf 5436399625) (lf 136904835899561) (lf 136349911810076))) (node (node (node (lf 7305658333200028598407) (lf 16913031292) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 401453) (lf 14698569875) (lf 16980598971)) (node (lf 1220629) (lf 29140480991253) (lf 1810525) (lf 3211543)) (node (lf 119307817394327) (lf 17114325179) (lf 999920078052524192) (lf 3277179)) (node (lf 125906229469349) (lf 1695939) (lf 7315693613) (lf 16912449566)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 684626317392527492) (lf 15772450916) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468967) (lf 52232641372183) (lf 69827176546398)) (node (lf 117108257235091) (lf 104465551376534) (lf 14832803997) (lf 3309867)) (node (lf 119859250954395) (lf 55531042086981) (lf 128108474179749) (lf 10200834072))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (lf 128105521160357) (lf 14027448519) (lf 1007667)) (node (node (lf 113809185431687) (lf 139654620758136) (lf 113809185431687) (lf 113809185431687)) (lf 3288719377) (lf 999917878962077846) (lf 1148555359906676926)) (node (lf 7822230218758660702340) (lf 12819325083) (lf 69825364353055) (lf 3195211)) (node (lf 88521223381137) (lf 56630687948871) (lf 131407277777063) (lf 10469269532))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 114912791199888) (lf 140754200232120)) (node (lf 3422724115) (lf 3959857203) (lf 6241869851) (lf 3211529)) (node (lf 14429659287) (lf 8389042205) (lf 14967054497) (lf 3309923)) (node (lf 29139809902597) (lf 5369282568) (lf 1925227) (lf 1335326))) (node (node (node (lf 2751537159) (lf 125358553464916) (lf 2751537159) (lf 2751537159)) (lf 7315234853) (lf 51132995510293) (lf 9372081034554964132026)) (node (lf 46731190509587) (lf 101167217918116) (lf 68725718556749) (lf 3178789)) (node (lf 101715631349909) (lf 507952) (lf 1153042465383121056) (lf 9663922192)) (node (lf 125905692565637) (lf 1925339) (lf 68726792429645) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 17046683683) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 15906480269) (lf 1076488969238724782)) (node (node (lf 756688309946753156) (lf 15435915366) (lf 756688309946753156) (lf 756688309946753156)) (lf 16040468655) (lf 51682885550102) (lf 141304358985967)) (node (lf 86321931657349) (lf 12416524441) (lf 139103053717709) (lf 3244349)) (node (lf 6241361941) (lf 117111747289221) (lf 1044961022799544484) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 14966972615) (lf 67076786634802)) (node (lf 44533509398537) (lf 3288702993) (lf 119311441764505) (lf 17249050873)) (node (lf 47830433718291) (lf 1126004372998078618) (lf 14967070935) (lf 3342667)) (node (lf 1335331) (lf 118211393151111) (lf 1071984270166999238) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 15436636262) (lf 9597689991) (lf 9597689991)) (lf 1433763) (lf 5704933395) (lf 8389615707)) (node (lf 10403094675) (lf 12550840499) (lf 14967087323) (lf 3244303)) (node (lf 1253401) (lf 4228341791) (lf 17248788697) (lf 3342701)) (node (lf 55528894275589) (lf 745549) (lf 1007723) (lf 1597470))) (node (node (node (lf 22541666230281) (lf 136353669906516) (lf 22541666230281) (lf 22541666230281)) (lf 11879686285) (lf 414377900465750036) (lf 8389501021)) (node (lf 46731190542357) (lf 101167217803412) (lf 12839352759550854397980) (lf 3309861)) (node (lf 6789122479188201341064) (lf 680003) (lf 15504023779) (lf 98965710602256)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 130307497500845) (lf 1335363))))) (node (node (node (node (node (lf 155655) (lf 14362632278) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 7315496973) (lf 8523735143)) (node (node (lf 84122371432583) (lf 14362173526) (lf 84122371432583) (lf 84122371432583)) (lf 1062946280693858444) (lf 119311307415701) (lf 140754468946140)) (node (lf 46732801187861) (lf 12819308695) (lf 14832853205) (lf 3260711)) (node (lf 7969822190145161560200) (lf 1859779) (lf 59380406698052) (lf 125353990062096))) (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 22542538801160) (lf 7449747535) (lf 7315529777)) (node (node (lf 95118293082253) (lf 16643981419) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 119311441649815) (lf 140204578824383)) (node (lf 117110136316053) (lf 136901614280857) (lf 1826911) (lf 3227973)) (node (lf 34636696870935) (lf 1026937276495052932) (lf 61029808136231) (lf 126454038577176))) (node (node (node (lf 11074183301) (lf 15772057652) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034107016) (lf 16040714383) (lf 1859763)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 136903762026649) (lf 3227907)) (node (lf 47830836371463) (lf 8389091357) (lf 140202699612375) (lf 3342685)) (node (lf 1351843) (lf 1035945575395639430) (lf 136904835916005) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 14295916691) (lf 114248139091603012690067514)) (node (lf 14161207443) (lf 1482805) (lf 14698569883) (lf 3293461)) (node (lf 1677901832) (lf 69823216705567) (lf 14564335777) (lf 3162491)) (node (lf 95119098552453) (lf 1695949) (lf 1941613) (lf 876574)))) (node (node (node (node (lf 548883) (lf 15436374118) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 15906513101) (lf 8523735087)) (node (node (lf 92918464454789) (lf 139652339056726) (lf 92918464454789) (lf 92918464454789)) (lf 3288719375) (lf 990909030104334484) (lf 69827243663455)) (node (lf 83418980840616371454885892) (lf 104465954128022) (lf 121510733455517) (lf 3195179)) (node (lf 120407060603027) (lf 6778691653) (lf 125909316706469) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 11275165736) (lf 4630585349) (lf 4630585349)) (lf 128104447402149) (lf 7449862223) (lf 7248412720)) (node (node (lf 918828892453707908) (lf 17046683755) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 999917878962176198) (lf 1153061709118554302)) (node (lf 117110136283269) (lf 516155) (lf 69825364418639) (lf 3293511)) (node (lf 423355409148067854) (lf 6912925767) (lf 60480052314150) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (lf 876591) (lf 663569) (lf 141303956054201)) (node (lf 1204243) (lf 97318457376912) (lf 6376104027) (lf 3318163)) (node (lf 118207768879251) (lf 368669) (lf 17248805085) (lf 3342687)) (node (lf 1351717) (lf 5436383241) (lf 128108541542568) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 3288702989) (lf 8043744303020015894674) (lf 17114816731)) (node (lf 15944596496403) (lf 3557072917) (lf 68725718605909) (lf 3227927)) (node (lf 101715094462601) (lf 17114325167) (lf 1153043565163249824) (lf 3342715)) (node (lf 125905424130181) (lf 1794255) (lf 8389501005) (lf 17046683678)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (lf 15503581351) (lf 13758931085) (lf 140203773452495)) (node (node (lf 756683911430455428) (lf 136354743648356) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 51682885648454) (lf 69827176546366)) (node (lf 99516339626131) (lf 12416622761) (lf 16980353229) (lf 3326251)) (node (lf 119859250946194) (lf 55531042021381) (lf 130307497435301) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (lf 101716705222793) (lf 14966989007) (lf 811091)) (node (node (lf 113811198713999) (lf 139654889193596) (lf 113811198713999) (lf 113811198713999)) (lf 3288703017) (lf 999917328870719638) (lf 141304359002361)) (node (lf 7822230220957683957892) (lf 16845889723) (lf 12913288357382577635406) (lf 3244363)) (node (lf 10805813401) (lf 56630687883271) (lf 128108608413863) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 15301640259) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 1728595) (lf 136904768684216)) (node (lf 3422740499) (lf 3557187603) (lf 6376087635) (lf 3293449)) (node (lf 14429642899) (lf 8388976669) (lf 17248805073) (lf 3342691)) (node (lf 55528894308389) (lf 5369266184) (lf 893035) (lf 11274616862))) (node (node (node (lf 22541666164741) (lf 126458065109076) (lf 22541666164741) (lf 22541666164741)) (lf 368653) (lf 50583239802948) (lf 2072701)) (node (lf 46732801122323) (lf 101167217918100) (lf 51132995575837) (lf 3195173)) (node (lf 101715094446217) (lf 1597507) (lf 1859683) (lf 9663963152)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 110016824868412175078228012) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 17046986878) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 8707854109071898083468) (lf 1144045712696787118)) (node (node (lf 1155085) (lf 15772467302) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 122610110882003) (lf 141304358985919)) (node (lf 99516339658901) (lf 16711622825) (lf 121510330736797) (lf 3277117)) (node (lf 121506572230797) (lf 125907840311429) (lf 1062975421309026468) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 16040714439) (lf 2056419)) (node (lf 360314359609671688) (lf 3288670225) (lf 16711885015) (lf 141304291885304)) (node (lf 17044108140551) (lf 483381) (lf 17114587355) (lf 3178845)) (node (lf 303139) (lf 127007486173319) (lf 1071984270166999206) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 876611) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 6107619411) (lf 8389615675)) (node (lf 12013707411) (lf 12148170899) (lf 14832853203) (lf 3293455)) (node (lf 13745439023113) (lf 8523341883) (lf 14832836769) (lf 3211631)) (node (lf 88253503491431971867082756) (lf 647235) (lf 1941739) (lf 14227767326))) (node (node (node (lf 1677860873) (lf 138552693194836) (lf 1677860873) (lf 1677860873)) (lf 15906250925) (lf 50583239688212) (lf 68727664902236)) (node (lf 29138736029701) (lf 12819308723) (lf 12839492372788973043740) (lf 3326245)) (node (lf 7969714099905612644488) (lf 811075) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 139104127393965) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125a333c5dd0ccd 0x14843e648b9875e 0x4a40f882fc9177 0x22f616d830e83e3) (w 0x4a445fc1eb05f9 0x230e32d86989183 0x11da462c4590931 0x1632463c67f0c66)) (q (w 0x1a62464c5e9071e 0x152425748cb8c66 0x233e32385be919b 0x1ab2468c6070d2d) (w 0x19a434148d38c82 0x235e22c847891ab 0x16a2383c7630e0d 0x49c24548d98af2))) (q (q (w 0x23763b5873491b7 0x1a1a3acc7630eb1 0xc9c41948df8cd2 0x1ae446f48e18646) (w 0x239631b858a91c7 0x125c473c6330d29 0x2084194884891d3 0x19a434248e191c2)) (q (w 0x7b444a826691d7 0xcf2476c1c703ca 0x1bb40a448ef8cda 0x1eec09387c091e3) (w 0x1b3e36786f291e7 0x1bce42681271101 0xf9438a874d0e75 0x84418848f584aa)))) (q (q (q (w 0x23e616f82f691ef 0x10c447448fb8236 0x79417e442d885a 0x954369871691fb) (w 0x23fe231848a8e2f 0x162a480c2110625 0xd6c1ba49038c72 0x241e3b286ee920b)) (q (w 0x23cc08f81211079 0x2426290848a91e7 0x242e18c831d1041 0x1d2a486c31d0f71) (w 0x99a377c6ef0eca 0x21a4012474b84f6 0xc744174869902e 0x244610985c2921f))) (q (q (w 0x1e92489c36d04cd 0xc9432949158bd2 0x24662ac8686922f 0x11ea48dc5e70d15) (w 0x6dc0bf491d88b2 0x24863308698923f 0x13aa491c6490621 0x18ec23d49258cd6)) (q (w 0x1c5638a8254924f 0x1a1a494c51311c5 0x4b417b492b8a36 0x11b40c784ea925b) (w 0x1f543ee8024831f 0x7240e5831088db 0x1f7616d82f68fab 0x21c40a8814d0049))))) (q (q (q (q (w 0x24c61d0848c925f 0x24ce190831b0f35 0x195a49ac11d030d 0xd343d749378636) (w 0x24ee0e782249273 0xdd249ec4ed0911 0xc14359493f86ca 0x250e33486ac9283)) (q (w 0x1b1a4a2c0810ee1 0x4438889478eca 0x167414186029293 0xa0c123494b8b32) (w 0x1cda123c60304fe 0x251e1f28011128e 0xbe24a6c3a11295 0x17e42cd494f85b6))) (q (q (w 0x254e0eb858a92a3 0x3aa368c6d30da1 0x18dc2c346d385be 0x192a4abc47712ab) (w 0x11a4339895985c2 0x23e608b88f88ce7 0x99a4adc1d70449 0x4a43ee495d85c2)) (q (w 0x258632d867e92bf 0x25024b1c66b0c95 0x25963288653094a 0x194c1e1843d1281) (w 0x25064b2806b0706 0xdd24b2c4bb0ca1 0x16dc4a049678582 0x19c413349418b76)))) (q (q (q (w 0x25ae160822892d3 0x59a4b6c08307a9 0xe3c23b496f8272 0x25ce07e87ba92e3) (w 0x1b1e36486c70021 0x1b26178863b08f1 0x5a24bac5e90cfd 0x17a42c349778106)) (q (w 0x25ee18d884c92f3 0x21024bec08307a5 0x4e40b1497f871e 0x260e201867e9303) (w 0xc3a4c2c2ab06e9 0x261e0e4821712ba 0x11fa4c4c04b074d 0xb6c17a498b81da))) (q (q (w 0x83e1078266931b 0x26324a4c94904a9 0xc6c4a7498f83e6 0x264e1a688209323) (w 0x161a388c71104a9 0x1cdc1f249958c62 0x265e1c783d08e6f 0x1a1c4ccc64305f5)) (q (w 0x26762fe859a9337 0xbda4adc2c112b5 0xf404c499f808e 0x268e08182f09343) (w 0x6924b9c10312e5 0xc6c4c649a58146 0x20c03f877a934f 0x26ae18d88bc9353)))))) (q (q (q (q (q (w 0x11ea4d6c5fb0b35 0x18d434c49af8712 0x1b0c36080109363 0x1b0e04182268d83) (w 0x1f424b4c5e512d1 0x70c4d149b386a6 0xd943ec49b5837e 0xd944b349b786ea)) (q (w 0x26ee33486ae9373 0x5a21e1c3830785 0x118c25849bd80f2 0x27061d0859c937f) (w 0x12424e1c31b0fb9 0xd2c3e749c58742 0x119c171864a938f 0x272e04680c49393))) (q (q (w 0x1a624e6c4c70cad 0xce432549cf86ca 0x1bc0be43398676 0xf9446e874893a3) (w 0x19c41b686b491bb 0x273619089cc93a7 0x195a4eac3210cad 0x39c23749d7864e)) (q (w 0x276e190865293b3 0x25aa4eec31b0ca5 0x84c41b89df8106 0x276c4a089e18f62) (w 0x22da4a0c5b70402 0x278e35e89db869a 0x10542cd49e59282 0x13244eb49e78b3a)))) (q (q (q (w 0x27ae041822893d3 0x27824f6c5e70c55 0x8044f2884d13d2 0x25064a086bb0b6e) (w 0x273a4f0c4630919 0x18e42c449cf8a66 0x276432549e585e2 0x17941fa85e310ca)) (q (w 0x8400e815a87eb 0x126c31b85a893b3 0x27be27c88d693d3 0xf524f8c4bf0ca9) (w 0x181c34a49f3889e 0x27de261865493eb 0x27e612b825906e1 0x171c4fdc57d0b81))) (q (q (w 0x27fe05381a493fb 0x12ba500c61904cd 0x267c4d34a038a82 0x14f4257499f85b6) (w 0x11ac2594a0588d2 0x55c4344a0782ae 0x282e0a087de9413 0xbd2506c44f0ef9)) (q (w 0x283e12c82dd03f6 0x2846034806b0621 0x263406d804710d1 0x187a509c2db05ee) (w 0xa040d24a15887e 0x184430988f4942f 0x286e2be85be9433 0x248c187829f0435))))) (q (q (q (q (w 0x1840c24a1d8c92 0x288631885a8943f 0x11ea511c3c908ed 0x1f52512c45912fe) (w 0x142c2b74a2782aa 0xea42e24a298a7a 0x1632516c6051457 0x14cc3f64a2f879e)) (q (w 0xc42518c88d116e 0x602519c4b30b6e 0x195a51ac1850076 0x47c17e4a378b8e) (w 0x28ee22783d69473 0x190c17b4a3d8102 0x29061d7849c947f 0x16f2521c4b9137d))) (q (q (w 0x181c43b4a458c0a 0x1d2e14c874a948f 0x1232524c0630b81 0xfc2ce4a4b824e) (w 0x293e2078574949b 0x12d2368c6d10021 0x9fc2cf4a518a86 0x295604083d694a7)) (q (w 0x1e3a52bc2190621 0xebc2d74a598586 0x244e1b7891294b7 0xc3252ec1f705f1) (w 0xa7c1884a5f8542 0x99c530c2db117a 0x181c3164a638cda 0x15e42d54a65889e)))) (q (q (q (w 0x29a62a184b094cf 0x804535c35b0625 0x29be303862a94db 0x18ba538c563030d) (w 0x244c45e4a73889e 0x29de02181a494eb 0xebc53cc5790b59 0x29f632d89ce94f7)) (q (w 0x122a53fc0670619 0x149c2b74a818a26 0x29161d48a449507 0x1a5a542c5910d05) (w 0xd4c3e34a878cb6 0x18fc2cf4a899146 0x2a361c788989517 0x7ea547c5331185))) (q (q (w 0x2a460e380430502 0x187233ac5e50ce9 0xe0c1e2461d8bc2 0x15fe1c3857e878b) (w 0xe8a237c38508dd 0xe041d243a38702 0xe9e1c083a6874b 0xf1a10dc1c90435)) (q (w 0x178430f43c78706 0x18062ef86008c3f 0x7ea301c5df0c05 0x71c0fc41fb838e) (w 0x7f60e381fc83f3 0x26220ffc1c703fd 0x71c3a549898702 0x28562f08a148e97))))))) (q (q (q (q (q (q (w 0x8222fbc5d70bed 0x70410542098382 0xb660e182d88417 0xee21ccc3790731) (w 0x6fc0ef43b986f6 0x18562ec861483bf 0x7822bdc5db0af5 0x6fc0f141e1837e)) (q (w 0x24be40f892e83c7 0x91a4cfc31b133d 0x98c50742478bbe 0x10b6297842c941f) (w 0x4250cc5d91431 0x1b1400846cd8d9a 0x4636580108d8b 0x952365c70d04a9))) (q (q (w 0x1c4c12a470d8e1e 0x1c3e38c82d884ab 0xf9216cc71b05b1 0x1cd41f247138e66) (w 0x1c6e39c83e48e33 0xf92399c73b07c9 0x1d4c2bd43e58e7a 0x1ce63ab857a8e6b)) (q (w 0x15ea39dc7550af5 0x1db4333457b8ea2 0x1d463b786668e7b 0x1b6a333c7670ccd) (w 0x1da437546db8ed2 0x1c063b487008dd7 0x1c4a365c7690d95 0x1da42bd47138ed2)))) (q (q (q (w 0x199e3b486668af7 0x1b1237bc76b0ded 0x1dac38646c58ed6 0x1c663b587188e1b) (w 0x1be2371c7650dc5 0x1d9438246f98eca 0x1c9e3b287268e0b 0x1bea39ac7650e69)) (q (w 0x1d8c00846fb8ec6 0x9563b182548023 0x1b5a38dc7630e35 0x1d3436f46d78e9a) (w 0x1b9e3a686e68dbf 0x1cba394c74d0e51 0x1d343a2472f8e9a 0x1b363a686cc8e8b))) (q (q (w 0x1bfa399c74d0e65 0x1c8c38546ff8e46 0x1ba639186e88e17 0x92391c8650049) (w 0xe1401243ed87da 0xe061c08024870b 0x923a6c7fb0049 0xddc012475390c6)) (q (w 0xe0e1c1802486ef 0x921c3c3870049 0xfcc01243e987d2 0x1d56412802487e7) (w 0x923abc8590049 0x21b4012476390a2 0x1d9e43880248ecb 0x923b4c8550049))))) (q (q (q (q (w 0x1e7c012476b90ba 0x1dbe41d80248edb 0x923c0c7810049 0x8c1fb40258f7e) (w 0x1e7e3ff83f68047 0xfda00cc01907ed 0x20543cf401f803e 0x1c8e40a872287ef)) (q (w 0x1d322bfc1cd0afd 0x204c3a941bd837a 0xdde3fe83768e9b 0x1ce21c3c1cd070d) (w 0x71439d4739838a 0x15ee0e2857a8e77 0x1d5239ac1c50e69 0x202c3ab47538fe6))) (q (q (w 0x1d5e40187628eab 0x1d9a3b1c81b0ec9 0x201c3b44765903e 0x1da6407876a8ecf) (w 0x1dba3b5c7970ed9 0x1de43c0476d8fee 0x963db80248edf 0xbc23bcc9870625)) (q (w 0x75c4f247818c72 0x1efe2f3859e8f3f 0x1fee1a5834d0f9d 0x6400f802310d1) (w 0x5341c047ff9152 0x84c2e0480b82a2 0x122c3208686901f 0xb3241dc513104b)))) (q (q (q (w 0xb7c17c42cd8532 0xc3a42ac1ed10a3 0x41c23d48599226 0x454092875290bb) (w 0x21962f48a7290c7 0xebc421486d858a 0x11841d886c690e3 0x1cca454c499093a)) (q (w 0x210a4c3c5310a56 0xe3c44d49e58c0e 0x2a5616283749527 0x1eea54bc1eb05f1) (w 0x2a6e1a68a9986a6 0x2a7649182110709 0x1d4a54fc51311bd 0x1db2550c151029a))) (q (q (w 0xbd2551c151029a 0x283c16e8aa5808e 0xbf454881a4941f 0x1624318867e954f) (w 0x117422d89469553 0x2aae07e847e928f 0x18dc17e81cf0b15 0x2ab623f847701da)) (q (w 0x2522557c2830c01 0x1ac2558c205040e 0x24fc3ef4ab38cd2 0x2ade302862a956b) (w 0xbdc023828303f5 0x1a2c343864305ea 0xb7450782f69573 0x2aee03780cc85bb)))))) (q (q (q (q (q (w 0x1d5a55ec5eb07c9 0x190c3444abf822e 0x2b0e32084b29583 0x2ad2562c0f902d1) (w 0x17643154ac78582 0x6fc1124ac98bae 0x13c1c34acb8382 0x52c00886f0959b)) (q (w 0x1ccc3ad85f6959f 0x2b46076847a8eb7 0x2b4e079813b02c5 0xbea56ac4190c01) (w 0x95438f4ad7839e 0x44372471f86b2 0x2b6e49f87b295b3 0xe9256ec60714cd))) (q (q (w 0x149c34c4adf8096 0x2b8e49f87e095c3 0x1a1a572c12d0915 0x3bc3664ae78832) (w 0x2bae30385a895d3 0xe3c1eb4aed8af2 0x7c3b24aef8106 0x11e2578c8b10032)) (q (w 0x18a2579c68909da 0xd9c34c4af58bce 0x1c409f816686cf 0x2be6041816695ef) (w 0x21aa57dc1590ec9 0xde41bf885712f2 0x105c02283a495fb 0x2bfe09681a5091e)))) (q (q (q (w 0x2822580c5dd0cfd 0xa4434b4a0982b2 0xde423b4b03851a 0xa4434d4b0586fa) (w 0xb6c17d4b07851a 0x2c2e01a858c9613 0x2c02586c5db0b11 0x6fc1134b018bae)) (q (w 0xe544ab4b0f8382 0x265433f4b118bea 0x2c562fa83fb1627 0x2c2256ccad9021d) (w 0x1642d64b17839e 0xa441458a669633 0x1dc08081689637 0x10a421785a8963b))) (q (q (w 0x2c6602b8b18963f 0x2c2a590c5790b0d 0x10142c64b0b83b2 0x3bc2814b238802) (w 0x1c6c363874301e6 0x176434a45038e6e 0x198c34c4b258bba 0x10142c34b2786be)) (q (w 0x2cae2bc8b189653 0x6ca596c463091d 0x175c58643338666 0x2cbe0688ad8961b) (w 0x6b2598c04b0701 0xbea146c28d051e 0xcc113428f81da 0x76403b822a9667))))) (q (q (q (q (w 0x2cde0978762966b 0x12d2598c1c71661 0xffc4ab4b398a4e 0xea459c4b3b87f6) (w 0x2cf61b083749673 0x161a59fc1ab06e9 0x1a5a5a0c5d70bb6 0xffc4634b438cc6)) (q (w 0xc2c25b4b4587f6 0xd444a44b478d6a 0xab415b87149293 0x2d2e0968b089693) (w 0x8c00c801f0ecd 0x1c841b54b4d9112 0x2d4650484b0969f 0x1a225a9c45b08ed))) (q (q (w 0xb7433a4b558cda 0x123420983a485bb 0x5408d8b578916 0x1f74507837096b3) (w 0x7ea507c9ab14c2 0x2d6e18d898d133e 0x2bdc5698b1d0d8d 0x2d7600c83a495ef)) (q (w 0x2bc6458802315e1 0x2d7e23184bb0915 0x1ad25b0c6b711d5 0x1ab44584b63887e) (w 0x71c17a4b658bca 0x17845b24b678396 0x4e41d484b696cb 0x4b4097802496d3)))) (q (q (q (w 0x2db608d838296d7 0x15fa5b5c11b16d5 0x1f5450e457f8bc6 0x2a9417b4a1d8956) (w 0x2dbe152861c954b 0x2d825b8cab31286 0x138433a4ae795ce 0x2dd60ac84b496e7)) (q (w 0x1a525bbc46b0709 0x2a40d24b798cb6 0x1a1414189a696f7 0x2df635b866916b6) (w 0x2dfe548864905f5 0x2cf25c0c4390c3d 0x2c6c1ba42b18562 0xe342fa85869707))) (q (q (w 0x2e1e37c81de970b 0xee25c4c4150749 0x2e2e1eb83d100e6 0x161a5c6c3a907a1) (w 0x5a25c7c37906fe 0x73c17c4b91879e 0xdec1bc83d09727 0x2e5e2a384ae972b)) (q (w 0x16fa5ccc27503bd 0x250634685bd1282 0x16cc5cdc43f0789 0x10f425683c2973b) (w 0xcdc33a44ad80d2 0x39c237469f8d3e 0x32c01c80ae81cf 0x4e41894b9f8192)))))))) (q (q (q (q (q (q (q (w 0x47c17b4ba18402 0x2e963038b789747 0x19525d3c6bd0ca9 0x17a43154ba98d76) (w 0x24662a889189757 0x2e9a5d6c527092d 0x144c2484baf8992 0x2ece1c783d29763)) (q (w 0x15045dac0630789 0x29225dbc4b10966 0x13245d44a4980c2 0xc4403081829773) (w 0x2ef60aa84b09777 0x12ca5dfc08d030d 0x16a25e0c1551246 0x1a6a5e1c609075a))) (q (q (w 0x17c0c34bc58c0e 0x3b44e84bc78302 0x1d4a4e8c47b07ae 0x16625e4c111023a) (w 0x297a5e5c5c70afa 0x118c2594a5f854a 0x2f3e08b8752979b 0x2f46097811b0ea5)) (q (w 0x26aa5e9c21913f9 0x1a1a53fc2db14fe 0x2aaa5eac6690d6e 0x19c10d4aab871e) (w 0x2f662e3865297af 0x1b425edc60d0d29 0xf94454813d0286 0x10b42194bdd8e6e)))) (q (q (q (w 0x10ce30683ab085b 0x12225efc57912f1 0x297c4b44be18712 0x2f8e48986b30d62) (w 0x23fa5f2c38f0b15 0x1fc51d48ff8972 0x2fa6289868a97cf 0x29725f5c07f13e5)) (q (w 0x5645e64bed8252 0x2fc60ac8a0e97df 0x16225f9c95508f5 0x4a45e74bf58af2) (w 0x133c26b8478979f 0x24740af849a89af 0x2fde1bc837d06f6 0x2fe6302835b150d))) (q (q (w 0xde41be810308f5 0x2ff62be864a97f7 0x2ffe24480490915 0x24d2600c57d0789) (w 0x3ec0b14c038122 0xde41bd83d2980b 0x302626288da980f 0xdec605c1390935)) (q (w 0x7b417e4c0d86fa 0x2ae05581a4981f 0x30461be837b0935 0x304e011801906ed) (w 0x30561bf837912a5 0x171260bc28303f1 0x20c6034c198c2e 0x30762cb848e9837))))) (q (q (q (q (w 0x5fa60fc5210d11 0x308608e81a50072 0x24aa611c6250d35 0x11442b94c258d7a) (w 0x12c421e84b2984f 0x30ae25d84b09853 0x1232616c32705ed 0xdd2617c48b0826)) (q (w 0xcd43584c31857e 0x171c328433b8676 0x30d64b388229867 0x124261bc5330fb5) (w 0x1aec3284c398a22 0x12bc03484b09877 0x13962728196987b 0x6ca61fc4150c01))) (q (q (w 0xef425a41b38162 0x118c25d8c3c9883 0x311633c85869887 0x15ba623c3a30b39) (w 0xd3441c4c49836e 0x3136293856a9897 0x2e92627c07f02cd 0x2dbc3584c518a66)) (q (w 0x192417b4c538d5a 0x242262bca4b18ab 0x316623184bd0242 0x1a2a62dc6411879) (w 0x11ac0754a4f949e 0x31760a7811305be 0x304a62fc4670915 0x3102609c861003e)))) (q (q (q (w 0x318e2a08c6182a6 0x1672632c2850c05 0x14f44924c678afa 0x14fc33784ea924b) (w 0x31a661e838289d7 0x31ae24486410d05 0x18b2636c40b081e 0x30f2637c2c5089e)) (q (w 0x172c32b4c7188d2 0x31d6160862c98e7 0x31de045809106ed 0x8a263cc3c5095d) (w 0x11a42584c7b8402 0x31fe288848898fb 0x84c5db4c8188c6 0x31dc171846b0622))) (q (q (w 0x305c2cc4c8382aa 0x1ef2642c6450b3a 0x90a643c1210696 0x5445dd4c898426) (w 0x322e0db81809777 0x60a646c35b12cd 0xdf4603806f15a2 0x10f46094ad186f2)) (q (w 0x122425984b109ba 0x304e0aa84631902 0x32060c281bb0efd 0x5546098ad1109d) (w 0x119c0488a9c9827 0x323e3fe848d0306 0x6ec5ca844f0efd 0x323c08a8c77030a)))))) (q (q (q (q (q (w 0x3202568cad1109e 0x208c603806f0102 0x304c4298c0b15a2 0x214a568c37d06f6) (w 0xdec09c81550936 0x241418a4c0b86fa 0x6ec643817e9827 0x301c03780810efe)) (q (w 0xc6441c831d1046 0xbbc1154c8195a2 0x5fc03782c1190f 0x1ef423d80ed036e) (w 0xdf4640884f10ba 0x20e418e882306f2 0x2b466058ad10632 0xf7c29d86ef0291))) (q (q (w 0x3e1f1800f0016 0x6ec0be831d1869 0x2e54037844f0efe 0x125c00781ab180e) (w 0xdec48e80ed0936 0x1a340ae837906fa 0x213c26088531816 0x5f21efcad1098a)) (q (w 0x30dc24b46ef81da 0x214a61ac37d06f6 0x21bc5688c350982 0x6ec37743df87be) (w 0xc52377c77f08f6 0xd6c348863d05a6 0x1c22348c37f06fa 0x82436bc0850dae)))) (q (q (q (w 0x2c0028221017a 0xa543488375017b 0x16b42d48b950402 0x5741bf837b180e) (w 0x125c59f800e8d23 0xdec26088530936 0xa5405e815d06fa 0x301c2d685a9172a)) (q (w 0x5741bf837b0d22 0x2f62638654801f 0xc7441c8c151045 0x144c24446918632) (w 0x2b4635c88d48eff 0x84c1884b3f8a26 0x30d609382f8982b 0x60a61bc1270fb9))) (q (q (w 0x25a640c03f0092 0x60c0c081bb1906 0x320e1ef81551902 0x18603080631781) (w 0xdec0c1806f07a5 0x48454d4c8f86f2 0x312a647cc8f024e 0x312e2628c8f0632)) (q (w 0x15b2647c1b71535 0x14cc24b4c918a4e 0xd2c3de8c5910a6 0x21ac3ed837d06f6) (w 0xc6461b4c939896 0x3256471886e986f 0x144c61b88391926 0x214a625cc4b10d6))))) (q (q (q (q (w 0x302c6254c0d981a 0xb8415282669897 0x84c0f483110626 0x1bba649c8610ffa) (w 0xdf4603806f0102 0x1bbe625884f06f2 0x325e1ef87fd1016 0x324c1718c770485)) (q (w 0x208c10985bf0622 0xf7c3fe880b192e 0x1bbc4114c778afa 0x31dc01f804b1912) (w 0x60263bcc0b07be 0x6743de400f801e 0x11dc076800f036e 0xde41be8c0b08f6))) (q (q (w 0x31dc42d8c4b109e 0x82422786d6801f 0x16a42d68b950c16 0x8742e4885b180e) (w 0xdfc005800506f6 0x1bba002c00f02ba 0x1600288231816 0x4c6408c831819)) (q (w 0x312c00283a70092 0x26244a7400f87be 0x312c00283a70092 0x6dc0be46d787be) (w 0x304442e81390f7a 0x130442986d71072 0x213c1bc837d001e 0x141d38049007e)))) (q (q (q (w 0x1ab2002c3df1896 0x1a44002400f8a86 0xdfc1bd8aea874f 0x82c177822487bf) (w 0x11ec18e88230016 0x1418c883906f2 0x1c041be8c4b109e 0x183c2fb862a8d23)) (q (w 0xf6c1ef86910492 0xc7441182c1074e 0x1d0c3ac8c95000a 0xf6c43585010e7e) (w 0x41c23b84ed07c6 0x20e41be837908f6 0x312c42780050632 0x1418c8839069a))) (q (q (w 0xe9e382820a800b 0x126a1edc28103f1 0xdec42987db0282 0x12e4002879d06fa) (w 0x1a4618b8c0e87c7 0x1a4436bcc1b1045 0xdfc58b858a8ddf 0x11ec0768bfb1072)) (q (w 0x143ce837d06f2 0x215a380c3e3109e 0x11ec07687010dde 0xf8c4278bfb1072) (w 0x143ce837906fa 0x1460d879c87c7 0x6401187568ddf 0x2dda380c87b003e))))))) (q (q (q (q (q (q (w 0x1d6625a84b10782 0x126a42bc29d0c3d 0x133c1f2485d88b2 0x130c3284989880a) (w 0x2dde02581f895d7 0x16a42d682950411 0x302e2be880e972b 0x113433f840107a1)) (q (w 0x2d541334c0d8bde 0x3dc08486d096ab 0x7c011876a981f 0x1b4a60dc7ab0032) (w 0x2492625c4670236 0x26ea492c50908d2 0xec11e4c779226 0x11a45cb4c83808e))) (q (q (w 0x79c1648240972f 0x130425a4c93811e 0x17f42cf4c9582aa 0x302e2e48c0a992f) (w 0x18f264cc34d0fe9 0x101c0504c9b88ae 0x101e0aa88048143 0x14cc1b288cb0931)) (q (w 0x2b2e1608aca993b 0xc3264fc0ed0fb9 0xe3c23d4ca18426 0x7041d785ac9947) (w 0x2b2c3f84ca5838a 0x32a60aa84b2994f 0x7060df81c10d85 0x23da361c12f152d)))) (q (q (q (w 0xc5c3ee48f782b2 0x32ae4c08310952f 0x46c3ca81bd0422 0xc5c54b80ed024e) (w 0x32b64008ca705b6 0x32b40978a97194d 0xc5c6534cad9002 0x32c62a18c94995f)) (q (w 0x32ce0e281bf17c9 0x202465ac1ed05e9 0x32b465782db1966 0x3f40b14ca7994e) (w 0xc5c16d8cb4995b 0xc5c09188be995f 0x5440a681bc917f 0x32de18b898c996b))) (q (q (w 0x1f4c65cc1411939 0x1ad429384988fa7 0x286e10b8a1a9977 0x126265ec0ed02c5) (w 0x15440c048e791ce 0x32fe32482f88aa3 0xf42660c1f31359 0x10541d14cc38806)) (q (w 0x331e25f8ba8998b 0x2aa2664c6bb0ca5 0x10fc1e14ccb8bd2 0x22c0be4ccd8b7e) (w 0x329c64c4ccf82a2 0x334630286289933 0x302a669cccd101d 0xc7c32b4cd58752))))) (q (q (q (q (w 0x329c4da87f499af 0x336e1a587b499b3 0x329c3fa8cdd836e 0x6fc08382f099bf) (w 0x338665387f50386 0x1a6c47383650291 0x199c389860d0a5e 0x1004280873f0dd6)) (q (w 0x2423c847b09a6 0x20443fc8251001a 0x7140e1863d19b2 0x266708c9908b2) (w 0x3620e82850c01 0x302c2be85c91999 0x32cc40688090426 0x1fc418e8ccf194a))) (q (q (w 0x337c00480ed1596 0x2666c87950926 0x1fd40df81c305e1 0xc845d741c5994e) (w 0x199e35e8aea84a3 0x20ea3fcc641091d 0x10dc2ba4809898a 0x6040488cb4901b)) (q (w 0x13140e280ed030e 0x337418e80091002 0x329c3fa8acb0fe2 0x198431e48118f2a) (w 0x1f4e3e988109597 0x206400489291001 0x263e9881d1932 0x1f4e21e82130789)))) (q (q (q (w 0x101a408c31f0ca5 0x145c52744078012 0x118c25c8a80903b 0x26d425c8800949f) (w 0x329c3fa8009100a 0x26d42608794936b 0xc424dac009100a 0x281c17184b10fa6)) (q (w 0x18404881bd08d6 0x2014203831d0306 0x20620dec9b50012 0x1ed42318c991212) (w 0x1e5466c80fb1002 0x2440280ed037a 0x71465387f5136a 0x5fc0da8cda8013))) (q (q (w 0x2043ca8777080e 0x2c3c03789b50382 0x243f882f101da 0x6fc65387f50386) (w 0x16002879c8013 0x1cd20dec37f0e75 0xdfc39c41bf86fe 0x70e1bf857a8383)) (q (w 0x29fa0e2c41d18c9 0x118c61544078636 0x1cd65fd80048af7 0x31b239ccbf70009) (w 0x175c4c4473b881a 0x1e5618e8cce8eef 0x2b9a3cec4f51621 0x175c3ad47b58cd2)))))) (q (q (q (q (q (w 0x10ce29784328eb7 0x2723e9c31b141d 0xb4204dc09b0026 0x2d6204ec2cf04ae) (w 0x1adc3da42cf88ce 0x1ed61fe8b3a85a3 0x2d123f8c3fd1629 0x112c21947f589ea)) (q (w 0x200618d8bf08867 0x201620984170345 0x2ba240cc57912a5 0x307207cc00901f2) (w 0x1a1c345899b0c82 0x123a4a9c12d0a42 0x1a2c3208283187e 0x4b44c4c6871336))) (q (q (w 0x20c4a2499b8a42 0x3600681a4928b 0x77417849b58d16 0x29fe22c8970941f) (w 0x192a573c6b91285 0x10543454ae98afe 0x2c5618d8654961f 0x2cee230813d0935)) (q (w 0x16541d24b45875e 0xebc2d44b598096 0x192a5f8c579175f 0x14c1044bf78cd2) (w 0x30ae1918ba297f7 0x90a632c13d0931 0x1d92636c08b0422 0x4da64cc153029e)))) (q (q (q (w 0x14ea652c01b0026 0x22bc653c7190e92 0xebc24d4cb390de 0xe342f58586996b) (w 0x4bc5b64ccf8c6e 0x336623484b696db 0x260e27a898308ed 0x11e423b80351291)) (q (w 0xa5430a49498012 0x1b04370810a99b7 0x9ac0f14cdd8012 0x2efe0918bbe99bf) (w 0x33860a781130301 0x2802671c69d0c95 0x33962e28a018bc2 0x251a406c80d0add))) (q (q (w 0x17bc23c847f0722 0x1a22673c0090cfa 0x150c25b4ce98a36 0xa2c14a862c99d7) (w 0x2f6e3198bda99db 0xb3a677c4b90efd 0x12d242ac11b10aa 0x23d2678c05f00c6)) (q (w 0x162c2c484030bda 0x14a434a4cf38012 0x14ac24c4cf58cc2 0x14bc47a4cf78282) (w 0x6267cc0090a52 0x123a67dc45308a2 0x5040b34cfd8c8a 0x28660048a1899ff))))) (q (q (q (q (w 0x1b02558c0091561 0x2400846c18012 0x1b1600486c48023 0x1b424a3c009128d) (w 0x2436346d18012 0x1b3600486cc8d8f 0x1c5a38ac0090e29 0x2438847178012)) (q (w 0x1b2e00486ca8e23 0x952386c0090e19 0x2445442558012 0x2b3e0048ace9153) (w 0x2d2247ac00911e9 0x2438f4b498012 0x2bde0048af68e3f 0x2b62281c0090a05))) (q (q (w 0x245974ad98012 0x2f760048bdc965f 0x1d4a004c009181d 0x173466b4c0f8232) (w 0x340e1c685869a03 0x4744344d0591ea 0x34c0d84d078222 0x172c66b4d0981a2)) (q (w 0x343646783109a17 0x15f410985c90b7d 0x2b761008adc9a1f 0x822688c6cd0df9) (w 0x1a6a689c7110e0a 0x12fc5d34d158a5e 0x346636883e49a2f 0x346e23581570961)))) (q (q (q (w 0xbc2587c413161d 0xa140d24d1d83ae 0x83e0e4820e850b 0x5fa530c31914c1) (w 0x26fa678c15319e2 0x1cfc27e49bf82aa 0x10d422a44fd8e26 0x34860fa85a09a3f)) (q (w 0x183434a84250c51 0x14bc1d584969a47 0xec400481c09a4b 0x1b144784d27875e) (w 0x34a60a0816291e3 0x34ae10a83c10b81 0x2572696c0d119b9 0x25761898859041a))) (q (q (w 0x34be091831914b9 0x3462698c9130d69 0xc5c3614d338716 0x34de10985c49a6b) (w 0x34e62ef85e50d09 0x16f269dc1d70455 0x1c8a69ec5bf00d6 0x2a9417b864b01c2)) (q (w 0x1f2a69fc5e30bca 0x3506076811f13de 0x61a6a1c1550621 0x23426a2c18501b6) (w 0x40c0b24d478cb6 0x352e28988d49a93 0xc3a6a6c5f111e9 0x61a5ebc30d17ae))))))))) (q (q (q (q (q (q (q (q (w 0x1241d14d4f824a 0x177c2f286829aa3 0x166c5bb85989aa7 0x355608e817c96ef) (w 0x1c8a6abc1510785 0x287a391c1130246 0xd943f4406780ce 0x35660aa8184943f)) (q (w 0x1f2a6adc93f0fd1 0x118c6774d5d99d2 0x144c2318bfe99df 0x358649184b09abf) (w 0x358e2f185e11a6d 0x35964688631175d 0x21ec456845915e5 0x1f2c076812706a6))) (q (q (w 0x17941918c2b05ee 0x73c5f24af38bbe 0x17942a186b49857 0x287c4584d678bc2) (w 0xc526b5cd671ad3 0xb6c1864d6d9302 0x9cc13c85889adf 0x11402481a49ae3)) (q (w 0x17842f2800e9ae7 0x35d60818d28801f 0x22e26bbc34d1159 0xb5c5584d799196) (w 0xd4447a4d7b85aa 0xe3c40c4d7d8686 0x360610e82ca9aff 0x77c6c1c6f90e21)))) (q (q (q (w 0x1974277867e9b0b 0x4b41a987ca9b0f 0x362e1a688469b13 0x17842f2835b0d5d) (w 0x363e29987e89b1b 0x8aa6c8c923096d 0x2ed40bf4d938106 0x19f438f4bb58966)) (q (w 0x13041d788889b2b 0x36660aa8a509b2f 0x1f2a6cdc60b11e9 0x17a45fa4d9d8a36) (w 0xaec47a4d9f839e 0x368e36687089b43 0x181c5f84da5972a 0x36a60a088c49b4f))) (q (q (w 0x23d26d5c7e910f6 0x1a0a6d6c5ed0bd6 0xb046ad4daf8a9a 0x36c603283c49ab7) (w 0x7e26d9c1cf0b3d 0x2e642c34db5808e 0x1cac1cc4b998b16 0x13bc5a94db78da2)) (q (w 0x14a424b4db9871e 0x8aa6ddc3af08be 0x2e526dec1d3056e 0x36fe2bc8b2b092a) (w 0x37060ec83970b15 0x18ba6e1c35f1685 0x125a6e2c5eb0f6a 0x33a26e3c42317b6))))) (q (q (q (q (w 0xc326e4c5df0bca 0x356c4184dcb8402 0x373604183d69ab7 0x18ba3e5cdc90f95) (w 0x1ae469c4dc98582 0x1fa269ccd5b1162 0x37464628dcf8282 0x1c4465d84610d8d)) (q (w 0xd0c0a0807700e2 0x17943f4836119fe 0xd6c43085d50bc2 0x374c6b388889ba7) (w 0x356c458835106b6 0x34e445688310f56 0x34e641882c106ea 0x356e32e84cf0cfd))) (q (q (w 0x359e09e81430da1 0x125c44f83a91ac5 0x198422f89f51ba7 0x343c44a4dd59a72) (w 0x183447a889f0bd6 0x18bc31682790c0e 0x34e443085d50bc2 0x1f2e1a787ca9baf)) (q (w 0x371c3e5844d11e9 0x21842ea8dd51bae 0x36323e5c35f06c6 0x1f2c4588d8d8d72) (w 0x232c3038dd28f97 0x36aa6e3cd390d36 0x371c45886b91a96 0x1f2e3d585df0f96)))) (q (q (q (w 0x22b26a5c5131aa5 0xd6c6b547cb8f96 0x35ae30787109aa7 0x1f2c4448d5306e9) (w 0x50c68985aa8f97 0x181c4fa88e70c62 0x10cc66788f49aa7 0x343c1d48895092e)) (q (w 0x37546a9889f1ac6 0x21842ea85e106be 0x22c43d58d39043a 0x354c6e94dab9b1a) (w 0x8742ea8b271196 0x21ea6a9c7ab1a72 0x22c435c8dd11a96 0xaec1598dab1aa6))) (q (q (w 0x22f26a9c8ad0f56 0x36346b44dab862e 0x343c68188949ad3 0x1834311889f11ea) (w 0x2c9c31886610c0e 0x17542f086990d36 0xacc15d8d3910c2 0x3e35c800e9a07)) (q (w 0x3c4588d691a05 0x22b43e58d531112 0x340e0158ad88f97 0xd341a9805508c2) (w 0x50424e849902c6 0x374443087e919fe 0x34fa6a9c7ab0f96 0x34fe18b82db11ee)))))) (q (q (q (q (q (w 0x1f2c69c834d108e 0x25e23e5cd531112 0x167a6a9c579071e 0x1ab2476c89511da) (w 0x35a62f085e50d72 0x22c26c6c4050c51 0x1f2c2938d691b1e 0xacc38a4d8f915a)) (q (w 0x35761a58d5c9b8f 0x177c2f28d3f108e 0x363c44488ad1a72 0x34fe69f8d389b1f) (w 0x227a6e8c2b311e9 0xe244764d639ac6 0x133c6ad8b530bd2 0x178c2ef826504c2))) (q (q (w 0x23b66c787cb1a72 0x11d437f81df0b19 0x14bc1a8867f07ca 0x87443085d50cb6) (w 0x1eac08087cb1a72 0x37426e9cd8f0bd2 0x14c41a1837506a2 0x22c435a87e906b6)) (q (w 0x17542f085e51ba6 0x23b43e5852710c2 0x3b434888950f3a 0x17566c788471a72) (w 0x22242ea8dcf02c5 0x2a5c69c45d58f56 0x1f2e1fe862e8f57 0x21ec6c78d890f55)))) (q (q (q (w 0x18a22eac5d5108e 0x1eae2f7867f07fa 0x17543f4c34d1b1d 0x1fa442345d59a7e) (w 0xd7c38a45d58baa 0x288446847e986c6 0xb04579883090c3 0x287c16d85d506ea)) (q (w 0x5541b888bc91db 0x99413088ed1112 0x9862ea83190d1a 0x29e439186911129) (w 0x22562ea82010422 0x21ea476c4591305 0x260e2ea81271a82 0x211c2ef85e51ab9))) (q (q (w 0x234250fc8ad04c2 0x61a535c20114d6 0xb1449f4af3807e 0x34fe1b883149a73) (w 0x12426a0c08702fd 0x9846c54d5d807e 0x10ac1f24261943e 0x271609589c4943f)) (q (w 0x17541d48d971ac5 0xc4c10085ae9ac7 0x1ae46d78ae69b13 0x363e2ef85e10bca) (w 0x20c4100806f12d5 0x15a42aa8b649063 0x305444a889e96cb 0xc440be88311ac6))))) (q (q (q (q (w 0x20c616d85d50632 0xf0c44f830b19c9 0x4e40a88cb51976 0x22b44c18b651062) (w 0x17842f2825b1b1e 0x178c1f88265102a 0x21ec22c84931162 0x154212dc5d5098a)) (q (w 0xc6416d8d6907ea 0x17942ef86830baa 0x11e407686b91a96 0x352c276887b08b2) (w 0x177c2f286b90d06 0x260c17b42658926 0x175418c8265115a 0x984458825b05b6))) (q (q (w 0xd2c6ce868a84b7 0x211c6bb86b90bbe 0x96e12d82611162 0xb6c508872305ed) (w 0x17542608d990632 0x222400788ad1b16 0x3e13088b104b6 0x27d412dc6310b55)) (q (w 0x2446aa42618c0e 0xa4c14b85aa84cb 0xfc61c78aac8617 0x1b1a1fac38f11c9) (w 0x50c0b245518212 0x16c11445d580e2 0x10bc212862c8bbf 0x178e1a787e88bc3)))) (q (q (q (w 0x125c2f2c0591a59 0x1c8e0028459118a 0x18ac3da85ed19f1 0xd7c1b186930c5a) (w 0x10a424d48159592 0x211e35c8ab29063 0xa4c19782730e29 0xdd4114822b0d9a)) (q (w 0x126a43dc15f0286 0x22266b386d1076e 0x217244ac4cf16a5 0x81c1db822900a2) (w 0x22b619882d8913f 0xe5423b87770b0d 0x126c21484d90e6e 0x40422c887b118a))) (q (q (w 0x22b431e85dd01e6 0x116444486cd0d8e 0x15e444f80f30202 0xdd41978d949113) (w 0x2e3c53c8dbd040a 0xdec42f8b050e72 0x11da444c0fd1112 0x18f2458c3951652)) (q (w 0x23962ee82530e1e 0x40436683430e29 0x134c31e498381e6 0x1c6c3a18500955b) (w 0x135c3a385008e37 0xde424d84971ace 0x116423c847b0802 0x2d961f085009653))))))) (q (q (q (q (q (q (w 0x1f5a6a5c4591945 0xb044444d559a52 0x177a444cd4b05ce 0x359c368849b00e2) (w 0x82c12683588bbf 0xd660af8dbd0452 0x59a472c5db11c9 0x1c426b1c14300e2)) (q (w 0x23944c14d698686 0x40422c81430022 0x260e15682b701e6 0x4447282c110f5) (w 0x231424b814306f6 0x35de079810108b2 0x1c7438182c106b1 0xd660a186c70d8a))) (q (q (w 0x1ed45a084cf0a05 0x2bbc1c789710762 0x126c214810108b2 0x3cc080845906b2) (w 0x352c44480fd1aee 0x239443d435985ce 0x11640a189830022 0xf92281c0f30202)) (q (w 0x177c1c78db91682 0x1e74079810108b2 0x140c24d84290582 0x352c6bb845906b2) (w 0xcbc38f435985ce 0x36f411483750526 0xdfc39c82c112f2 0xb9c1ac885f06f2)))) (q (q (q (w 0x1f5a1accd4b01fa 0x36e41f245038282 0x1c761ac85028bbf 0x20dc39cccb90fad) (w 0x146c444c8e310f7 0x177e36885de9307 0x177c02a8cff0fad 0x10a44c188350f3a)) (q (w 0x116438e88c50936 0x20bc41180f30202 0xd646a580fd0f72 0x8ac145820a86b3) (w 0x1f411545df844e 0x1cfc214871280fb 0x100426b85011652 0x1c7622c847908f6))) (q (q (w 0xb624c1c05b044d 0x18f4125c1e30496 0x1c0c37e84d30bbe 0x70404183ab17ba) (w 0x4f46b386c50d9a 0x100424b837b0286 0x1a2432c86949653 0x444728b2897bb)) (q (w 0x125c1bd8143027a 0x11e423d83af163a 0x231422c849705ce 0x35de124820a9653) (w 0x177c66f81e30452 0x363e13981e29b17 0x1c0c37e83af1b15 0x4040af86c50d9a))))) (q (q (q (q (w 0x4f41ac82e71652 0x125c1bd88c50286 0x10941f24b2988b2 0x359c00888e512da) (w 0x2c7424a813d06f2 0x135c2ea84790802 0x116423d82e71652 0xb041154b2982c6)) (q (w 0x1b3437e8d8f1b2b 0x4041ac82e70286 0x1f6c594815f01e6 0xcc431e4d978282) (w 0x1c0c37e8d8a9b33 0xec46cec6c50d9a 0xf926d7c083075e 0x36bc24d4dcf8716))) (q (q (w 0x116408080f31822 0xb9c1ac8b291b2e 0x2ca60418cfe86b3 0x365e1138cdf0451) (w 0x35526d7c02f02d1 0xd642814dd186b2 0x1f5c1e58cfe8a07 0xd6422c85030936)) (q (w 0x1b4402a81669ba7 0x10a4417882307ca 0x20d26eac4cf0936 0x13b46ea84f51112) (w 0x3cc0808dd308ee 0x116428188c51ba2 0x178c1ba435986b2 0x5a2281cb271692)))) (q (q (q (w 0x169c34d45e38796 0x374608187d89113 0x2de4592842b11e9 0x34a43ec4dd386f6) (w 0x375e0a087d89bab 0xb626ecccff0fb1 0x2ca46e842d98d9a 0x196c47683e49bb7)) (q (w 0x376a476c5290a5e 0x287a6edc97706b2 0x1fa434c869b09a6 0xa5c6e94a1f8d9a) (w 0x58a6e9cb791186 0x40c6aa4ddd9ace 0xd661ac8ddb1042 0x362a10fc21f14cd))) (q (q (w 0x1c4c39b86f50e0a 0xbc01b8d949aab 0x37863858d8a9bbf 0x47c6f1c3190fb9) (w 0x70437a8de09bcb 0x134c6aa4de18386 0x367406b8de10c7a 0x11641d583cb075e)) (q (w 0x355602c8401000a 0x35526f3c3190621 0x116424b88c51bbe 0xe441d58d189aab) (w 0x11e46aa847a9bd3 0x352e1ac8d4b08b2 0x352c6aac2c11591 0x287e3688a1e9a97)))))) (q (q (q (q (q (w 0x37ae1da820511e9 0x1f426f6c3a70e21 0x37943d94def9bca 0x9845368bc49be3) (w 0x298e0078a6284c3 0x3462536c2190b81 0x37ce08284f109ee 0x8aa599c02b1665)) (q (w 0xb046fac02b0066 0x1eba391c7231bef 0xd944444df98632 0x1b3c38281490bbe) (w 0xab415b8b490e22 0xac0198df5044e 0x379a15bc05901a2 0xeac6f9488985b6))) (q (q (w 0x1c8c082801111ca 0x125c02c80d1000a 0x18f2391c8c508b2 0x1dd26fdc5dd0bb6) (w 0xd643914dfd8376 0x10ac3144dff9a96 0xb9c6ff4e018846 0xb9c47285029bff)) (q (w 0x125c02c80110d9a 0x2d241ba48e5800a 0x34b406888e49c07 0x146ff8477006a) (w 0x231422c849700b2 0x23961ac82e71a96 0xbc411583731361 0x1c426ffc02f006e)))) (q (q (q (w 0xbbc1a48225052a 0x23c45a483650d36 0x42407b86c70d9a 0x37fc50f4e05800a) (w 0x287e23d83490802 0xadc69686cd0a05 0x2c9c0688059000a 0x23941ac8d4b108a)) (q (w 0xade4628459092e 0xf921b3c66306cd 0x1a6c34c842b0cc2 0xab41b987170a07) (w 0x1984215871a91cb 0x8a26ffc6990d36 0x1c141e583af0416 0x23946ff83630e22))) (q (q (w 0x2c9c1a488e58696 0x231424b8059000a 0x11ec2008b250cee 0x3812703c45908f2) (w 0x349c5654e09964e 0x11641c7838b1bd2 0x38247034e0b81ee 0x1641ac82b7164a)) (q (w 0x381e4628459092e 0x367601a838f1b39 0x177a704c60f0d35 0x2392706c3cb075e) (w 0x231424b8059164e 0x116423c847b0802 0xd146e948e5964a 0x140e888e509de))))) (q (q (q (q (w 0x11e423d8401092e 0xb5c50f434588b2 0x14592834505e2 0x11e4462849700b2) (w 0x2de4455434588b2 0xd9c70248e58bb2 0x42407b88f111ca 0x125c1a2800500b2)) (q (w 0xadc70388c508b2 0x1c142ef42b786b2 0xd1611387111bd6 0x6f426982e90c79) (w 0x75c36683af1bd2 0x1004002845903aa 0x1c0c70648e580b2 0x287e02c80050d8a))) (q (q (w 0xf8426a81b30291 0xdcc1a286df0d9e 0x8ac1458b49057e 0xb5450f802f044e) (w 0x141a488e505e2 0x11e423d80590802 0x6ce4628459092e 0x167c2f383c90c5d)) (q (w 0x18f42bb83890fc6 0x75c0e7845909a6 0xeac38942d5855a 0xd1620085010e7e) (w 0x18f438883af037d 0xd341a284d305aa 0x1422c834b067e 0x6f20e8c1d103ae)))) (q (q (q (w 0xeac1d782d58e66 0xd1433d863d07c3 0x6f431e44d58802 0x5140e882f08d9f) (w 0x11e423d81b305ae 0x35544628459092e 0x1d420d9c3591a96 0x74631e833f09a6)) (q (w 0xae4157c2af0e21 0x13d427787368573 0xd741b0871089a7 0xebc1e58d9c8ea3) (w 0x116417581d091cb 0x1469380050012 0xbae1ec8b6483a3 0x7461a6805903a1))) (q (q (w 0x1c441e68ced12b5 0x20642ef8349067e 0x11d40e881d71682 0x42436287030d8e) (w 0x74600280d100b2 0x1b1438182ef1c19 0x16400280d10212 0xd6422c81d108ee)) (q (w 0x116424b81b3056e 0x1c8c23b41d1918a 0xd64002845911ca 0x125c02c81b301a2) (w 0x6ce0e888c508b2 0x7463f6851b0f65 0x179215bcdcf08ed 0x231423b8497006a)))))))) (q (q (q (q (q (q (q (w 0x36ca2f2c00508b2 0xb5c34482f10c7e 0x1c8e1c484ed0292 0x1c8c50fc05107a9) (w 0x146c3e44495892a 0xe2c1d88de88e47 0x126c0a3800896cb 0x11641c58b6507ca)) (q (w 0x349e298852b01ee 0x260a6a5c66b15e1 0x144113498380aa 0x260e4c1849b00ae) (w 0x135c200834b0e35 0x17846aa847908f6 0x100c3174d9d8582 0x10143e54dcf87f6))) (q (q (w 0x349c23b87cb8e36 0x41c2f084590a56 0x74447187ee9ba7 0xf6e02183da9bd3) (w 0x41c6f44deb8b3e 0x178426787ca9bd3 0x374c6f487ec8f97 0x260a6e9c2c1000a)) (q (w 0x1d6a6f4c00905de 0x178431784030692 0x37a41f24e058582 0x11dc2948e0507f6) (w 0x367408387cb1ba6 0x11641608d550bc2 0x36760d98359000a 0xc326e9c1470935)))) (q (q (q (w 0xf526f4c1cb0392 0xb5c3684e0580ea 0x1e7c17883970eee 0x381e0eb847908f6) (w 0x10a429888f10935 0xbc4703839705ae 0x75c002845908f6 0x2c8c26785009c0f)) (q (w 0x243a3838f08ee 0x75c4c18e07020e 0xd6400284591b3a 0x10bc63a47478366) (w 0x28642d74d9d884a 0x1d240a282050a76 0x1c6447a86d1037e 0x1d1a50cc3e50e6e))) (q (q (w 0x52424d4747869a 0xf9437884290a62 0x1422c80090022 0xf4a008c0f70212) (w 0x362a703c3b100ea 0x362e24d8cb50796 0x22b2706c6d101ae 0x1bf43848e0d0006)) (q (w 0x135c002873307ca 0x116423c847b0802 0x1c1e38385de8007 0x23c43788037005e) (w 0x126c2d480d70292 0xc214842f0a62 0x116423d8639000a 0x92e37e824a8007))))) (q (q (q (q (w 0x1ccc21484251c09 0x1c00089830496 0x11ec26b84010006 0xd64002845908f2) (w 0xe6aa87470366 0x3660c5814501b1 0xbc11583411691 0x14ec06c86d1006e)) (q (w 0x1c641f2871b0e92 0x1f2a06cc4010e66 0x3620c5c0050582 0x1b3a06cc0051b3a) (w 0x8aa125c68f0c0e 0x18ac1e7875b04ea 0x1ccc160824b18ea 0x1406c852f1bf6))) (q (q (w 0x135c0018dfb06b2 0x11e423d84010366 0x374c29d40d988b2 0x92e38c87490762) (w 0x126a347c7290df9 0x1b3e2148425143e 0x1d46cb80570935 0x1ccc37e83b1115b)) (q (w 0x36450fc0010d9e 0x11e423d84d70802 0xd6400284591bf6 0xe00187470366) (w 0x3666aa819d0315 0x212c0c5cdf90fb9 0x14c450f8d189b2f 0x1c246c54dd38a56)))) (q (q (q (w 0x287c6c5c0d10dfa 0x14ac01a8dd3130e 0x35546e7c2c11b9e 0x116406c8477000a) (w 0x23c4472849a81b3 0x239601a800508b2 0x1ae433489050d61 0x149c06c82c10fde)) (q (w 0x239206cc0ed1b2e 0xe2c50f87331b16 0x362e0028459006a 0x362c23b819d0f95) (w 0x14cc3ec4e058582 0x253c0e789829c1f 0x37ec18c80d505b2 0x3b400282530f52))) (q (q (w 0x37ce07a8df2929f 0x1422c8d551c09 0x36429785290a66 0x38165c9898281b3) (w 0x1d1c0d9835901b1 0x186457340038006 0x384601583d681b3 0x36ca709c5fb03f1)) (q (w 0x3c1334db38bce 0x2536007894c84cf 0x252a3bcc00f0ef1 0x3c3a5494b801e) (w 0x244e00789128e97 0x216253ac00f14e9 0x3c00c4859801e 0x7e007801e8033)))))) (q (q (q (q (q (w 0x2d72011c00f0045 0x3c5f14b5d801e 0x31de0078c7697c7 0x33ea5aac00f16a9) (w 0x3c6984cfb801e 0x83e007820e9a63 0x3842007c00f12b9 0xa4430a495d87fa)) (q (w 0x385613a81e29c23 0x70c31e83310e1d 0x356c70a86f50df6 0x376c5808d8b09b2) (w 0x1c01a84750006 0x6cc3a386cf1306 0x3782198c459043a 0x35424d863d0796))) (q (q (w 0x376c22c88e501a2 0x136401a821d0e8e 0x376c3a381b31b16 0x23c2367c331043a) (w 0x2112387c00501a2 0x1c3c41848e5929e 0x23940d983310d9e 0x8746ed8747006a)) (q (w 0x10a4456433188b2 0x1b8437287130df6 0x1c000810b11ca 0x3440854007800a) (w 0x141f286e9196a 0x1bec66f46cf806a 0x33743728983113e 0x143a384590216)))) (q (q (q (w 0x1db2372c21d1bb6 0xc6417b46e98032 0x1d1c6e781b28df7 0x87423b8ddb000a) (w 0x34465a483188b2 0xd4c41883310dca 0xcc622c8477006a 0x18f411285a50379)) (q (w 0xd4433d8b4903c6 0x134c39986f90686 0x34b406a849b0852 0x143a3845919ba) (w 0x8740d984cf1bb6 0x13d40038df709ea 0x6cc22c8331099e 0xd4c10e8ddb0e8e))) (q (q (w 0x37ec16986fa800f 0x116400387a9108a 0x3b410e87471bb6 0x1c440df863c800f) (w 0xcc61a1867b037b 0x8942d2c29306e9 0x70415686ff03c6 0x19ec31e83510662)) (q (w 0xf5411083748663 0x81412a872106d6 0x23c406b83310b5e 0x10a4212842f0936) (w 0xd0c0028a1f194e 0x135424d40d786a2 0x1bf438481451c1a 0x14c44c38dd307ca))))) (q (q (q (q (w 0x1d1c0028a1f01ae 0x6cc26b847b1bb6 0x1c23c84f513de 0x11ea06bc21d08b2) (w 0x81622c80071bbe 0x126c1a183511431 0x1c2c706863d07c2 0x14bc32d88ed0dfe)) (q (w 0x1d1c50f820501ae 0x135c23d8ddb000a 0x1c23c84f50366 0x2e8a06bc21d08b2) (w 0x37ec3e482d30632 0x116406b87a9108a 0x1c4f787471bb6 0xe10e8003043a))) (q (q (w 0x1e11480510935 0xcc6e085790bbd 0x35e08580010056 0x2d242148203000d) (w 0x1b8437387130d96 0x1e002810b19ba 0xa085ca7f0005 0x19f42c64203871e)) (q (w 0x23d45a48b3c840b 0x329c10281d30686 0x34424d84290e66 0x1c1406b4205899e) (w 0x1c1c37840d78dc6 0x260c66e81490056 0xd0c0034221800a 0x2364110803303a6)))) (q (q (q (w 0x10a421785310936 0x11ec10280d709a6 0x143a384590406 0x133c001879d1bb6) (w 0x1e10e81b30216 0x380a06bc5e90b19 0x35c0e987e90686 0x1e7429787330406)) (q (w 0x1c08584cf0006 0x8740d98ddb000a 0x1c27c8970800f 0x1f22003c00308b2) (w 0xc640e784f91472 0x1ea44228b0d1602 0x8743a38ddb000e 0x37cc23d40078006))) (q (q (w 0x81629987928407 0x1ec4110c8e30f5d 0xf5c1118dc48663 0x37cc38d8b230f6a) (w 0x376c00284751c0e 0x14c400384cf0006 0x1fb4651821d0366 0x1c085800308b2)) (q (w 0x3b47028df28447 0x8746ed800508b2 0x36744718def1946 0x116411182db0632) (w 0x42c27683310006 0x8746ed81b3000e 0x18143da8c748447 0x381c6f98a2486d7))))))) (q (q (q (q (q (q (w 0x2b9c1b5871b12fe 0x212c42687d90a62 0x376c00287470446 0x1c00185810a4e) (w 0x8740d9810b099e 0xb0440a8374800f 0xc6ed80050366 0x1d8a001c007043a)) (q (w 0x7c3b440078046 0xa085c0190046 0xd643cc40039aaa 0x93410441b38006) (w 0x9361d4849a8447 0xf421acc10308f1 0x1ba21b5c429084a 0xbe21f0c023003e))) (q (q (w 0x14ea26ac1cb038e 0x1d4a33dc3d907ba 0x1e4a372c0190046 0x2c645ca46e79ba2) (w 0x1b4402a849a8dd3 0x1bee1a687ec8de3 0x1bfe18c83170365 0x1c1e3d7834d0f35)) (q (w 0x3cc0a086f119fd 0x172463346f188b2 0x6400f80068e17 0x1c8629887d8800f) (w 0x1cce19f83490e29 0x1d1e65386f107c9 0x109424d815f07a9 0x1ee23a3c7470852)))) (q (q (q (w 0x1bfc17b479d86a6 0x235c07687b585b6 0x2c143a387070f93 0x235c22c8477006a) (w 0x1c1e22c84770716 0x235c383852b0dcd 0x16044bf47078f92 0x1f244c94747869a)) (q (w 0x335442148158006 0x3d406886cf0936 0x116439b824b0d8e 0x1b3e1c58841006a) (w 0x2c143ec85310a56 0x11dc3e4874702ba 0x1c1c40a88d708b2 0x3b446b4707869a))) (q (q (w 0x160454684768e8f 0x1a4240ac70708b2 0x20d440a88990e8e 0x1fb240ac0030e0e) (w 0x212c23c84771a4e 0x1164383886b102a 0x20560768a968e0f 0x1a12418c3b10935)) (q (w 0x41c3cd489f8bf6 0x1e92456c9730f22 0x1802472c8410206 0x69434480a70152) (w 0x27be0db87b2929f 0x286635c851b11bd 0x287e0dc8a950ee1 0x289646b8a191159))))) (q (q (q (q (w 0x14ac4bf85810d9d 0xc41087d90a62 0x1f24512815d000a 0x116423b88d70e0e) (w 0x19dc0e888de8d9f 0x2a543b941d18d72 0x742582c1b70376 0x11dc36781071a4e)) (q (w 0x28940ae800511ae 0x1b3e3e4870708b2 0x11e423b8d270fdd 0x1f24367886f109a) (w 0x84418646cf88b2 0x7b4300891307d2 0x32dc3448b6703ca 0x19a416d88f912be))) (q (q (w 0x1f260f6870a8e0f 0x1bc669481010de1 0x263c5534c6787ca 0x2a845f68aa6931f) (w 0x47c0db898f14ea 0xc3f981b30f72 0x1f92553c6ff05b6 0xc4460a82010b5e)) (q (w 0x10a4217885d0272 0x13d426787db194e 0x13b427c8aa70d9e 0x217616d86ff0d9e) (w 0x27660e489d90621 0x7945f6c9850479 0x17c186835b1226 0xb6c4ec815b0422)))) (q (q (q (w 0x34a43b582110622 0x2a5c07681170252 0x1b3c27684f9154e 0x124c16d86ff10ba) (w 0x1ef4633879093b3 0x23f647e891298cf 0x217429889d918cd 0x1b3c27c84f5099e)) (q (w 0x23041d7876890bb 0x4e40a682130936 0xb6c47e8dab061a 0x6dc3ca84d5023e) (w 0x276637f8459023e 0x319e16d88fd0619 0x8041098a7b0f8d 0x1edc34887c518ce))) (q (q (w 0x33561088de698cf 0x48c0128cdf82a2 0x21744ec8c670226 0x1b3c27684f9154e) (w 0x20d242ec6ff05b6 0x34a2553c00311c6 0x1c1e38387ed102a 0x1fb240ac8e30f9d)) (q (w 0x3f44718c679a52 0x1bfc1988707102a 0x5746cb4331954e 0x48c66f87628e0f) (w 0xcc447187070226 0x13b416d885d154e 0x1bc465343318d9e 0x1bc636784cf07ca)))))) (q (q (q (q (q (w 0x13d441c879b0e42 0x77a40ac3310d9e 0x21042f4858d06a2 0x9c1d488711816) (w 0x208409c8aa30936 0x283650683d690bb 0x21740be806f0126 0x21c242ec821063a)) (q (w 0x126c66fc3a91816 0xe4412586d1028a 0x208422c885d12fe 0x1eec40a81b70006) (w 0x133c65383e509f2 0x1b3c26986f909ea 0x8f2125c3311072 0x191c4bf81e914a6))) (q (q (w 0x22c18983111226 0x2a8c3b683890422 0x3b4088811d08f6 0x92a42ec31d0fee) (w 0x1eec40a885d0e42 0x2084367845909f2 0x212a125c3310006 0x13b4198824b11c6)) (q (w 0x544480424b8d9e 0x20561a6824a8663 0x1c72480c2e70dcd 0x349e23d871d9b5e) (w 0x11ea6c5c2c50f95 0x14ec200874f0012 0x78229dc4cf194e 0x1cd46934d978dea)))) (q (q (q (w 0x116440a87930206 0x35d41254d278496 0x35d440a82209aeb 0x88636784ed1a4e) (w 0x886110834b0495 0xf5c1e880550a75 0x51c418453b86d6 0x7460e887ec9063)) (q (w 0x1b1436a8d8b0109 0x42407b883107ae 0x1c6c1fe840108f6 0x116440a81d10a62) (w 0x57400284cf0006 0xd2c367824b0442 0x14c43f741d18496 0x3054460892e8443))) (q (q (w 0x15e45ca424b85b6 0x20c412588a5075e 0x1ec408f86911136 0x32cc26986f10e0a) (w 0x116442686ff0442 0x21bc0018837099e 0x1b3c27c87d109ea 0x302c452424b83a2)) (q (w 0x126c65a83a90de3 0xe4454986c7028a 0x205622c883110de 0x11ea125c34d0495) (w 0x884076871b0802 0x133c22c81990fba 0x744125886f0d9e 0x32bc44d42218dfe))))) (q (q (q (q (w 0x1b1445287031b7e 0x50c09e802f182a 0x11ec0b181690272 0x1bfc11087d101fa) (w 0xc41b845905b6 0x8860e8886f0f62 0x744437824b0e39 0xd2c22c810308f6)) (q (w 0x7443d88221109a 0x11644188df28443 0x205423d471d90de 0x1fbc001883708b2) (w 0x133c29887370e3a 0x8846f784f70fde 0x1c760e8886f0d9e 0x6dc40ac34b0fa1))) (q (q (w 0x88438e884d1063 0xbbc59148c183a2 0x11ec4528c0b1136 0x133c38d8401196a) (w 0x4e424d83a910de 0x20dc125871d109a 0x116436781d10006 0x74438e884d0696)) (q (w 0xff420089d09967 0xd2c18e886f0e36 0x213426784591966 0x20dc12582210e3a) (w 0x230436781d10006 0x11d457a84949183 0x1cfc29d86eb1526 0x10940ae886f05d6)))) (q (q (q (w 0x10a424d8531085e 0x88438e884d1182 0x1b3c0e8824b116e 0x1c74426834b08b2) (w 0x42438741d183a2 0x3e489800e8443 0x92125c8fd1b55 0x125600c8023003e)) (q (w 0x3b446281390495 0x4e43ea81b311ae 0x1eba125c1d1118a 0x1daa29dc7ed0282) (w 0x1b3e3c881170252 0x45c23646eb91fa 0x5043d981f111fa 0x22f418882110dd6))) (q (q (w 0x6cc27c82db001e 0x7c646281390faa 0x23140f888e30a75 0x7c60e8824b09da) (w 0x7c43cd8dd71189 0x375c3cd41f183a2 0x7440f888c50dfe 0x11e41a985e483e3)) (q (w 0x1f1a125c45902ba 0xb6c4ec8c15075e 0x47c0db898e8a77 0x14ec3ea87b914ea) (w 0xb6c66a453b8006 0xc485853a8bcb 0x125c27c84ed0272 0x14ee12588c508b2)))))))))) (q (q (q (q (q (w 0x24460a82e30ed9 0x21743ca817d10e2 0x6dc41084591216 0x13e429d87bb0dd7) (w 0x231409c84970496 0x1f72125c00308b2 0x1d1c001853b9216 0x1cfe4b887e28e3b)) (q (w 0x125a38ec71d03e1 0x17ec2cf857d10e2 0x11dc1c4897f03d2 0x212c001882108b2) (w 0xc41087f7001e 0xc48588c50272 0x7440f8824b0e3a 0x1d1e35c86868e3b))) (q (q (w 0x2a9a42ec2110ec5 0x92c38e84ed152e 0x2222460c1f103a2 0x44c09188e310ba) (w 0x2a9c46281391182 0x7c4125871d09da 0x2d94101424b83a2 0x80e27884590756)) (q (w 0x116424b86eb0f76 0x514001815d000a 0x231409c87d9028e 0x7440f8871d0496) (w 0xa143a88a1e83e3 0x146c35c88d504d2 0x1bae177858c8497 0x14fc60d85f911ca)))) (q (q (q (w 0x92c4898ab30a8a 0x23542f38a2508ea 0x1ebc363851b0d72 0x42445682210f2e) (w 0xb9c076810301a2 0x125c1a680590e6a 0x7c40e888c508b2 0x1c7627688e28497)) (q (w 0x92c1a687af08f2 0x228a42ec1f108b2 0x1f8a460ca8d1816 0xebc1c787e51816) (w 0x11ec24b83a90366 0x2174462814108b2 0x3052125c1d10496 0x6ec3b9485d85c6))) (q (q (w 0x280441648e5836e 0xaec38a83af065a 0x31dc302862b0566 0x6dc46a85e7050a) (w 0x20d43dc86b90a36 0x1d44582498f8fe6 0x24343db800f04d2 0xac4399490d836e)) (q (w 0x146c14288d48563 0xac43c649d18d72 0xb8c60a87c693b3 0x27644e88025075e) (w 0x3c0be80910126 0x243418e87950faa 0x4e4001870f131e 0x1b3408380ed069a))))) (q (q (w 0x3dc02c81090d8e 0x116424b815d000a 0x7c412581d1118a 0x1b9600f86e48e1f) (w 0x18a4317875f1c21 0xebc1c883c90d8a 0x1446a85e71c02 0x11e4276805902ba)) (q (w 0x20d435c870f08f6 0x116424b834d0006 0x7c412581d1118a 0x231400187d7028a) (w 0x24b83a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(2,548888),(3,1135026966690889852),(4,15089819494550180372486),(6,8744783632610385698964),(7,9408668234492650209430),(8,17614197995917986568899581444951810054),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(48,7969961814927749488775),(51,7969822193993922060423),(62,216195324518277137),(77,92369178460297),(78,11879645328),(80,9887945740058838016004),(85,8117490718327281188997),(94,1153058408100200601),(107,68726255288356),(108,1148557008704356527),(115,981902380739747991),(124,14942159953224739758086),(133,1035947774888738918),(197,1135006621832806424),(199,9224371956933029240979),(217,92369177993301),(222,2474716445765130410654687773966380),(223,218259904036963),(224,224307217989731),(225,213861857525859),(226,16913375373),(232,567511833541009493),(239,10773132750418941878276),(240,10773348923201055662084),(241,10773348927599370608644),(248,9408406989424875446324),(252,810742502202318980),(253,1026915284316102788),(254,1026919682362613892),(255,1026919682631049348),(257,2150165701131656988572114420383750),(258,684616968724733976),(260,1324083581899038726),(261,1324114368627269638),(263,1040433780048076967),(269,1035923583082487942),(271,4058747622506346389541),(272,25691629156803867679301638),(273,1324090728724619270),(291,76171071437359852419358856),(293,9408596151605616369749),(294,109407246106646),(296,16980582553),(298,1806001728584532012),(301,67627347927078),(304,828744803331924062),(306,55616823422432118175875205),(307,102266259734690),(322,8744747577974843482260),(326,220702222344994838),(327,99517749035029),(343,14610298719827592052777),(344,1819512527130976273),(347,1010191111985696372254583668802),(348,1783483730447704105),(358,105015240130704),(359,1026939476591943827),(360,140204713124045),(362,262474119626695511910847709250),(364,19949416080169151068422148),(366,628949711544901366863113920680),(373,1567320846287626268),(389,56631426015279),(408,855785095612801159),(409,423372453792964622),(412,124258908332187),(413,1153061707239088283),(418,2515281262251981745013338680082460),(428,414377900465627161),(435,69825297080351),(437,6375989316),(443,80273342496835),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(460,11953940565911115702276),(465,116561924366468),(466,125358017388676),(467,1787985130246430726),(476,12027736550504854511622),(481,117661570228358),(482,126457663250566),(483,126458200121478),(493,98967322140813),(495,8523669571),(496,981897982156111924),(497,1777731),(498,15053020595190753755202),(500,923326993851793540),(502,932334193106534532),(504,828761844017234005),(505,986377388634980484),(506,55531042136100),(507,119860593524899),(515,136901949825159),(534,38387453479846891496267846),(537,8523538511),(566,80273342496798),(567,981902380739747986),(586,981897982155915292),(598,14966907031),(617,119688268305299409180672066),(618,101167217795220),(619,52232909922324),(626,122608030015634),(629,1148538865957093530),(638,262471399174598936929398964252),(641,1010197459362776192571587182654),(669,815235655126122536),(680,119989023840511190087385094),(701,1121518367436087446),(703,15436906723),(722,3221610535),(746,391835709247488007),(751,10847144905045612494854),(752,6375989296),(753,39037293502484),(754,815244451555491975),(763,13429788191944442740780),(768,130307430383788),(769,138554371571884),(778,13503584176538181550126),(782,131407076245678),(783,139654017433774),(819,139104932921557),(825,124259512541371),(826,1144052860663316666),(829,1576329145188196382),(839,2662693),(840,125906229469332),(847,1157563659545428159),(864,1751936540138848260),(865,7859141737249454235781),(866,1769950938648330244),(867,1787965337157812228),(868,414377898519330836),(869,1751958533056086060),(870,1823994134176776196),(871,6678405983748827086872),(872,1842008532686258180),(873,7748447747163028619411),(875,11274838041),(877,3186959),(879,3318031),(881,3252501),(882,981897982156013608),(883,810731501514899477),(884,10847149439983603220503),(885,486444289657053205),(887,548905),(888,9371977422622113644646),(889,9371635122109512581172),(891,3219749),(892,3252517),(893,16911867934),(895,101716972986453),(896,981901280825409620),(898,3252519),(899,1134991228670017588),(901,1040457421158686884),(902,1769972931565568044),(903,9408406989424875446293),(904,1783483730447679532),(905,14352044320389790793794),(906,1819512527466643500),(907,1842030525603495980),(908,14499618272979467206722),(909,307041169708493860410606764060),(910,17114832989),(911,37480611379034499618013212),(912,810700165568127028),(913,139103052849180),(915,3252549),(916,3318085),(919,3318087),(921,222108462784558),(922,5704802357),(923,14610298737421724516418),(924,756674562225405977),(925,9445872495206566863053),(926,14757962780698666025018),(927,1026871298280275998),(930,3318109),(931,140204713132252),(933,105015844151461),(934,80273342496875),(936,1783483730783207455),(937,756685010740740136),(938,1026900988382969956),(939,954843394345042004),(940,69823657410009289765077124),(941,307042076661112988414421516332),(945,1134987379439861884),(946,1143994578694602878),(947,963850593599782998),(948,1035908187637710950),(949,684627416702812184),(950,810728206269186100),(951,657604719426961424),(955,15053034108739421585474),(956,1040435979876663446),(959,1139529467276443844),(960,54429382639636),(970,761196308224704647),(974,92369446740008),(975,486444288650321940),(981,68727664918605),(986,99515735138389),(991,1031448572636463213),(996,1040457421158785193),(997,37480611545690227161301020),(1001,9372067511108141121686),(1006,12349513876),(1012,1819524075560099884),(1016,68726255394893),(1018,68725181653069),(1020,1130524467044843668),(1021,16912711733),(1023,1117012568181407864),(1024,76775977051016584639086727),(1026,923346236244992154),(1028,1153060607123202196),(1029,887298197302730884),(1030,1153042465383112864),(1031,1044962122311188649),(1032,140754200363177),(1034,139648446742581),(1036,463926291520200745),(1038,1153060607324954784),(1042,9445872497405791477908),(1048,1144002826306830389),(1053,1153060607325020308),(1059,140204712902846),(1064,828761848245551251),(1066,7969952807730374058131),(1067,139654017433777),(1068,9408668237791386419350),(1070,1040432680334966931),(1072,572017632728367166),(1073,7859069664260307075112),(1074,68726255124497),(1076,1116972980930379896),(1078,8389435409),(1080,1035926876180766772),(1085,1144006670167638041),(1092,99516943638678),(1098,52232909922372),(1103,1153060609606852781),(1108,14647138180723541983236),(1110,810733705034899477),(1112,454917444139106381),(1116,56631157776466),(1117,9335169515514951041052),(1118,104465954152598),(1119,99517144965253),(1120,76169632307551340581265477),(1121,69827377741886),(1122,51682885672982),(1123,563009333223923780),(1124,68726255427620),(1125,69825297276990),(1126,9408812373322977894598),(1127,1071984270166614182),(1128,69827176489022),(1129,1153061708313116883),(1131,50583374045204),(1132,60480052568134),(1133,8117540287063797440665),(1134,12950091770787864870978),(1135,140754603188444),(1136,833250051756556328),(1137,17114833116),(1138,88520953921552),(1139,572017632124526614),(1140,572017632124526662),(1141,140754603188460),(1142,1010197460063806521014512951362),(1143,1139515171880190106),(1144,19948382936384840604368900),(1145,689132662241525788),(1146,262470492037476332793191841836),(1147,968375086901174407),(1148,101167217746067),(1149,117110337872019),(1150,77076068485430615517446292),(1151,120960709206164),(1152,684593876161511445),(1153,55529901023268),(1154,1564720),(1155,3252503),(1156,9335025395928627650708),(1157,101715093651496),(1159,101715094102056),(1160,1071984270166769833),(1161,140200551743650),(1162,1026904286313685016),(1163,1153058409375244457),(1164,139104999956641),(1165,140754468700269),(1166,47834460618772),(1167,7969700589106730533000),(1168,69825297342526),(1169,116010826121366),(1170,139102919516314),(1171,46733808001044),(1172,17114833109),(1173,140754468946077),(1174,959367887847833757),(1175,1143998428126150782),(1176,8449581680390569099397),(1177,136901613223960),(1178,65288783381671362859958405),(1179,136904768684213),(1180,138548666081304),(1181,90712930852902),(1182,972894631594852445),(1183,8523218975),(1184,9408961004756541432034),(1185,1153061709319880926),(1186,83572547723273),(1187,262468981064678267941168398340),(1188,20771337597363957518927002729615343622),(1189,9298203974172413624516),(1190,76170886956420413016080517),(1191,626473226154834510923420565649),(1192,9335097462319832735908),(1193,9445872502353392214173),(1194,59380406575172),(1195,486444291267928132),(1196,137454121795771),(1197,55528894308390),(1198,418877101106700293),(1199,101167217746053),(1200,69827377856604),(1201,1139534965237235890),(1202,1153058409375523029),(1203,507945),(1204,1148555905367113890),(1205,2751774728),(1206,43985163067417),(1207,10133643272),(1208,55531511914578),(1209,810733700538114069),(1210,68727664844892),(1211,2751668244),(1212,68726255534148),(1213,1144051206965936180),(1214,38487470710809),(1215,1026919676791791668),(1216,10133643284),(1217,391858250309730311),(1218,1450046),(1219,122407650373614628820762655),(1220,77380587534779239829512340),(1221,81919790981188),(1222,12349513892),(1224,136901345706132),(1225,98967321813032),(1226,67627213692996),(1227,55531042111558),(1228,138000857333908),(1229,9445872501803636400285),(1230,8560320698774472466596),(1231,16711590021),(1232,756695457309204614),(1233,382835108740366361),(1234,8117288054694178070661),(1235,16711590052),(1236,92368640614409),(1237,136901949825174),(1238,9335097462319832473764),(1239,108307600261140),(1240,69825297104947),(1241,139648446742653),(1242,77380587534779236272545940),(1243,98964569751600),(1244,8523161631),(1245,1153061709319880894),(1246,1677885445),(1247,999917878962200729),(1248,8560320698775009263749),(1249,16711590036),(1250,8449599696438547423365),(1251,138548935098421),(1252,137454121820307),(1253,62870046267194771252543621),(1254,136904768659609),(1255,69827176357919),(1257,140203706269883),(1258,136904768684185),(1259,1121523865061073049),(1261,139654889193525),(1262,140754200363189),(1263,2751774745),(1264,972895731307806868),(1265,1157564758922084405),(1266,1035926878865449012),(1267,1044961022799618212),(1268,495452589698629654),(1269,26391030841369),(1270,15905701936),(1271,88520953937948),(1272,140754200223928),(1273,4697759752),(1274,69827176489054),(1275,140754200207544),(1276,17047216301),(1277,1044962122512515238),(1278,1121523316177813670),(1279,8117346603139205333137),(1281,972895731106570438),(1282,120411020517574),(1283,118761685827731),(1284,1117010915222388856),(1285,954810955395702807),(1286,810727102327717896),(1287,454892702778163205),(1288,109413756452999),(1289,9150413822407310622840),(1290,139654017376430),(1291,8117346605888185802900),(1292,17114833053),(1293,1071984270167023791),(1294,69521167678161807784345734),(1296,67627347927110),(1297,414377900465856583),(1299,118209849352345),(1300,9445719372819370082461),(1301,1071983720075149383),(1302,1040455769877504071),(1303,486444290529329161),(1304,1144052858179518559),(1305,576949881743031782161312530582),(1306,7969822190145161576581),(1307,1121523316177961144),(1308,828761848245624985),(1309,4563542024),(1310,4563738641),(1311,138001058799764),(1312,56631157776406),(1313,122060220833942),(1314,1044962122310475847),(1315,1035944471051493460),(1316,1044962122310688903),(1317,7969952822025031950489),(1318,8560320698771720708229),(1319,139102651064468),(1320,1148536666665304214),(1321,8449626707038779580580),(1322,43985028849681),(1323,1040432680938946695),(1324,1143993478645424169),(1325,60480052453414),(1326,8449437547608159715461),(1327,131403989008559),(1328,99517547618454),(1329,76473819184912146277613718),(1330,69825900970001),(1331,60480052568102),(1332,1148536666665402518),(1333,6789077428896397058087),(1334,1044962122311188615),(1335,69826236964912),(1336,77681638343999188947337352),(1337,7248150545),(1338,9408668239440653861014),(1339,8117310574342186369157),(1340,56631627399206),(1341,56631627538470),(1342,69827377684511),(1343,55531511930965),(1344,1139529467276443796),(1345,1153042465382727775),(1346,77380587633865579531305157),(1347,69827377872958),(1348,138553901416550),(1349,1130533264211607716),(1350,1135032458745126981),(1351,572025877991768095),(1352,125355601207437),(1353,1144039658134085701),(1354,507921),(1355,12148088980),(1356,98966516506676),(1357,12080873597),(1358,63777626147688221615734916),(1359,140754603188437),(1360,756688860172288040),(1361,810732055700734004),(1362,101167217918085),(1364,563009333827960868),(1365,454914145603788825),(1366,441403896880578610),(1367,130307430383781),(1368,2150190453584585897409895756611588),(1369,1153061709319749822),(1370,116556756058160),(1371,16039903280),(1372,77380587534779237883355304),(1373,7674638256168252833801),(1374,123314455468337336381194306),(1375,64079746868077093224218708),(1376,139104060407987),(1377,1130522268155822230),(1378,15944596389893),(1379,116556756058153),(1380,876592),(1381,572011034853392434),(1382,124804368728071),(1383,25994340227052891329839108),(1384,140204713017564),(1385,46731324760083),(1386,130307430523052),(1387,99517748903973),(1388,207993875794555023565875363844),(1389,85770430185500),(1390,91817744588901),(1391,125358017388709),(1392,122604070322238),(1393,117656267702320),(1394,8117540287063797440669),(1395,140204713033950),(1396,1126026365982359730),(1397,140754200363221),(1398,69825901404230),(1399,454910296977645593),(1400,1144034165945630846),(1401,65289263105105319632732293),(1402,15905701968),(1403,14647097636780345909273),(1404,2751668246),(1405,9371914346387263750270),(1406,16913301571),(1407,68916889244808476659810461),(1408,8389484636),(1409,69827176046639),(1410,88520954200092),(1411,69825296998447),(1412,12148048020),(1413,486444287844851717),(1414,7181475876),(1415,140754468577477),(1416,563005484933226573),(1417,563009333827960900),(1418,140754200232117),(1419,12147916837),(1420,56631425687559),(1421,56631627227183),(1422,46731995848709),(1423,56631426277455),(1424,59380540940356),(1425,55531578957860),(1426,8523702366),(1427,8523595835),(1428,47831507525657),(1429,56631627014151),(1430,990910129817288852),(1431,207993875794555024665588318212),(1432,108312969494662),(1433,22542538678277),(1434,454889953395154949),(1435,76170185763930494244798588),(1436,972895727079120967),(1437,47833453633555),(1438,3221610527),(1439,140204713017557),(1440,7181475908),(1441,69826370846779),(1442,56630687506451),(1443,631424986680919950936589779111),(1444,1819512527466668073),(1445,117110136406173),(1446,981902380337037398),(1447,14757962747159198941214),(1448,74961592143371466978656376),(1449,50583642480708),(1450,9335115471767049961634),(1451,8412688192243149996164),(1452,128106796458149),(1453,1121521663688933544),(1454,1026940575633998021),(1455,1121517267924459668),(1456,140204713124076),(1457,9408965499558397796542),(1458,262470492369558261266127536146),(1459,12349513891),(1460,999917328869679127),(1461,959366236432547868),(1462,7859209291242790887558),(1463,131407076245695),(1464,9445881522747927675086),(1465,1144052860663341242),(1466,999917878962077831),(1467,71335183677961894102401192),(1468,69827377872990),(1469,8117490718327281189009),(1470,9408979025202096021672),(1471,8412665656650008526989),(1472,139654017458350),(1473,56631627333679),(1474,68726255534157),(1475,14646949005897947717636),(1476,130307430326404),(1477,98531217821736868141105177),(1478,13355319364),(1479,7248584771),(1480,44534851641364),(1481,828761849185075237),(1482,10847149439983603220486),(1483,1148538315999994054),(1484,88255311515560969450618884),(1485,131407076188294),(1486,131407277514886),(1487,515044718053547161499015979150),(1488,104465952989207),(1489,828761849185149081),(1490,69827377815646),(1491,139104932790456),(1492,140204444418232),(1493,68726859538480),(1494,122601385640006),(1495,60480052543575),(1496,1139529467276329108),(1497,55531042029576),(1498,4665489063924366846413394807013524),(1499,8486475169637499846793),(1500,140204444156057),(1501,7969822200040766210183),(1502,999917878962176153),(1503,65288783476248604302254213),(1504,7969961822626411495577),(1505,6913015887),(1506,69825901346878),(1507,7969822190145161560199),(1508,6198813158030546354216),(1509,1121526065091354820),(1510,972895731307823254),(1511,6678478045741919027240),(1512,7859128219301800099880),(1513,1121523316177813639),(1514,140204713124060),(1515,8486358059002610696360),(1516,1153058409308528824),(1517,69825297277007),(1518,9335115471763895337054),(1519,68726389776452),(1520,990910679573217349),(1521,77380661294714143345311906),(1522,55531914567716),(1523,4563607569),(1524,140754468831445),(1525,4697825297),(1526,6789163018732612681790),(1527,972895731307823239),(1528,60480052568151),(1529,486444290798026772),(1530,59380540940324),(1531,1148557008368713906),(1532,131404458352765),(1533,1324083581899038729),(1534,1126026915805282482),(1535,990910679573217413),(1536,1031449123063652486),(1537,65288783422205409042309253),(1538,29139004497942),(1539,548872),(1540,990909030104211609),(1541,127008962560169),(1542,68727664648262),(1543,64381498707634834069553192),(1544,5839020054),(1545,97867676172336),(1546,1040432680939102358),(1547,1067452079008948356),(1548,9408879933364501004454),(1549,981897982155882520),(1550,71637304411861567680061588),(1551,1139548160517644445),(1552,66498889792906709446082693),(1553,572008835158884401),(1554,139105000169629),(1555,9445732883617715323025),(1556,972895731106570390),(1557,90716488089685),(1558,1121495824964198548),(1559,972894631594926228),(1560,4161085457),(1561,1153058409308528856),(1562,7859141737249454194841),(1563,14295670937),(1564,972894631259308180),(1565,140204444549336),(1566,999917878962176135),(1567,130307430326444),(1568,8191327264457945694343),(1569,1121518367436087431),(1570,563017580165218372),(1571,70126147164364328817426564),(1572,9445732885817342533785),(1573,959366236768223379),(1574,1153042465383120991),(1575,1677901841),(1576,572025879065714719),(1577,9445881521098660233422),(1578,116010826244244),(1579,65289853454972069885452436),(1580,1139528917520195737),(1581,1130525566757953671),(1582,968373436022988947),(1583,990910679572709523),(1584,8191327264457945718919),(1585,972895730904801415),(1586,423386199231766547),(1587,1134975281656963092),(1588,549710667370013849059780083844),(1589,77380587570808037050065092),(1590,8560118005452407775367),(1591,901137),(1592,999919528296767623),(1593,1121523315305283753),(1594,7382630441),(1595,9445881522748464136354),(1596,69521425955105635693084806),(1597,91812442480648),(1598,999919528296767638),(1599,972894631594926276),(1600,7969880750134456926341),(1601,6789194545579406041221),(1602,70126147096801536703266948),(1603,238717171281338376),(1604,8560329682881567031432),(1605,7969822188495894134932),(1606,1564713),(1607,98966852280445),(1608,990910679237263455),(1609,8560068465856640852101),(1610,122060220711065),(1611,8449626711987856973988),(1612,9371914347487110922366),(1613,116006664814642),(1614,69824827088918),(1615,12349513749),(1616,1040435979876712617),(1617,55531042127892),(1618,954862087519248519),(1619,311992929939422357805041467422),(1620,972895731106496665),(1621,828760199111319572),(1622,46731190542358),(1623,15369412777),(1624,140202162569369),(1626,56630687973398),(1627,12148088996),(1628,69824827088921),(1629,77078245444430635421286422),(1630,9999425558),(1631,950360688592978068),(1632,9335097462319832539309),(1633,59928753053766),(1634,130306356584580),(1635,140204444410040),(1636,140204444549304),(1637,68726255484964),(1638,70126220951341722831732870),(1639,6778675277),(1640,16039903312),(1641,70126220951341720818466950),(1643,136904768684201),(1644,999919528229519510),(1645,13503584176538181550119),(1646,163423802254450952530827460612),(1647,8449419526606472929332),(1648,65289927187903518518485139),(1649,9482775003198496850098),(1650,631419243840446821342454792354),(1651,309517956961022159849926066182),(1652,139105000063133),(1653,1148536116573946006),(1654,5369094183),(1655,139102651064516),(1656,67103352950413652806238343),(1657,2150185511497016057562679470309412),(1658,69826371084375),(1659,409875400349704217),(1660,2576128491667288936085707345477676),(1661,119860794368133),(1662,1022438075987951764),(1663,47830836387848),(1664,136904567357609),(1665,207993875794555023565875388422),(1666,17946728128607861300258957993254961196),(1667,9150292209824074612856),(1668,423372451913834515),(1669,136904701575337),(1670,8781695141205238923414),(1671,130857387729065),(1672,1319590975911280644),(1673,32038674249289998237229062),(1674,572017631654699070),(1675,139104932782264),(1676,262470492037476332790507159556),(1677,122060287959187),(1678,454892702778335252),(1679,114912656941200),(1680,8707908163811694452869),(1681,69827176529999),(1682,69824827506767),(1684,47830836387860),(1685,8560329705974398263431),(1686,163423802254450953630540414980),(1687,1031423832416788613),(1688,9408965508355497230498),(1689,2150158272886700103058918511525892),(1690,959366238378991749),(1691,1071983720075411625),(1692,8523079697),(1693,454892702644117512),(1694,1071984270166999175),(1695,9371783756843356307606),(1696,65287897906426778783719559),(1697,968375086901149849),(1698,7969822190145161552008),(1699,69827377815614),(1700,382835107062530056),(1701,9372085538152712339582),(1702,2535571103424878000936832075251758),(1703,65289853400915678338285701),(1704,116561924366485),(1705,68726389776469),(1706,876585),(1707,963883583310864535),(1708,7969961814928219381896),(1709,68726725271643),(1710,8117540287059636330629),(1711,1139529467410686085),(1712,8191327264456402321558),(1713,47831507476487),(1714,572017632728506430),(1715,15089828501747556081668),(1716,1783494179029368876),(1717,14610393324560650289196),(1718,855781796875542548),(1719,104465954152614),(1720,6778798125),(1721,990900230655549573),(1723,1324114368560160774),(1724,572013783833829438),(1725,2150190453584401461496005454520324),(1726,37782842978067640652152878),(1727,463926292661051433),(1728,97318457409577),(1729,1319612968828518444),(1730,262460819671553603842240454660),(1731,68726725238869),(1732,7010591492811820687430),(1734,60479381307469),(1735,1315106070263537668),(1736,8191322751510926114966),(1737,26391030824985),(1738,2751758344),(1739,14315123785353289572356),(1740,67076786634811),(1741,2251609940426824538008949281472556),(1743,90718098743397),(1744,262470492037476332793191866414),(1745,1328598175166021636),(1746,255045269358210324930184134660),(1747,69825901404247),(1748,423386199433142297),(1750,269902968825080357342314709038),(1751,37934829043717),(1752,126457663250575),(1753,1031448572636012581),(1754,810742502202318997),(1755,247613398103503846055725809668),(1756,68726255476821),(1757,69825901322327),(1758,55528357437448),(1761,8523726907),(1763,1819512527466668076),(1764,7248412713),(1765,104465954127911),(1766,43985028849689),(1770,810695765172363284),(1771,810695765172363287),(1772,810695765172363272),(1774,15089828501747556057092),(1777,12147957908),(1778,12147990681),(1780,12752191651),(1781,71335072983970160288530573),(1782,32040297616812779986280454),(1784,99516070215708),(1785,262471398990104467994314973190),(1786,26391030702085),(1788,1135008823070654488),(1789,7181320242),(1790,88520953937936),(1791,21104009714348093806178778924079104028),(1795,47833319546887),(1796,69825297104943),(1797,172881056431560996360063363657586268348422),(1799,810717758291107892),(1801,76473302878739515617616004),(1802,10773389486384832880644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753218,get4 s2753218 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753218 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23023afc31d0309 0x11e41d483af0e3a 0xd34125845908f6 0x116438781d1092e) (w 0x182c31641f183e2 0xebc3788a928497 0x5043f746f18752 0x7c40e887b1118a)) (q (w 0x1c7616d8c148e1f 0x22923eac1391189 0xc8c3ea871d1172 0x7c441b81d108b2) (w 0xdd23eac70f0006 0x21743b248c18566 0x5f41d78091114a 0x1f4418e81b70f2a))) (q (q (w 0xc41b80ed020e 0x125c46281390e1e 0x11640f887d5109a 0x1bc423d470f83a2) (w 0x7c441b84970e1e 0x746001845903a2 0x1db20f8c39107a5 0xcf413346f181b6)) (q (w 0x1f56037823c8e1f 0x3d46f986d1056d 0xe4469940f5820a 0x74429987d6856f) (w 0x29f43eb48d58006 0x1f5c0a28b64921b 0x235c23d87b909e2 0x125c29d80ed023e)))) (q (q (q (w 0x208c0d988d5118a 0x1b420d9c00308b2 0x3772278c0f30202 0x1a443f1453b9b5e) (w 0x14ec10281d091ab 0x14a446b840107ca 0x3b423d83790a5e 0x14ee3da81d108b2)) (q (w 0x23523dac60f0d2d 0x274623d898f871e 0xec424d805107a5 0x11d46f88df313b3) (w 0x744297853308b2 0x14ee29d815d000a 0x11dc0d98533131d 0x274422c81d10a76))) (q (q (w 0x6cc0e8853308b2 0x263e65787e28a77 0x85610a85c90485 0x3b423d838f131d) (w 0x14cc29d898f88b2 0x252229dc1b303a2 0x5241b1890709a6 0xdec5938a7d1186)) (q (w 0x231422c849700b2 0x4146f8414983a2 0x125c02c837b11e2 0x57422c88c501a2) (w 0xff41eb41058a76 0x34b44ae8dfe9293 0x198415b80f508ee 0xdec08289cf06ca))))) (q (q (q (q (w 0x3440a4849700b2 0x74422c8d25118a 0x37fa07ac53b02ba 0x29f41b281450406) (w 0x1641bd88d5020b 0x235c23d8401071e 0x231422c849701ea 0x3d60d981d10a76)) (q (w 0x1641bd8105131d 0x11ec20088c5092e 0x74407688d708b2 0x3d60d9853b01ea) (w 0x116437f8c9f08f5 0x1e9c37f871c820b 0xb640e08aca8293 0xe441c78b651ace))) (q (q (w 0xebc0a48105027a 0xdec09c8b270366 0x231422c849700b2 0x3d607a81d10a76) (w 0x41607a8e0f03a1 0x5266058a151a1d 0x6ce3028d0f13c9 0x162c1ad86310d31)) (q (w 0x84c42080330626 0x80c4388cdf1a5a 0x4e407a88211072 0x34423b849700b2) (w 0x414462845908f6 0xc485815d03a2 0x80e65c87d88383 0x74407a81c10f36)))) (q (q (q (w 0x125c66f897e8383 0x3d4001882108b2 0x1f2a07ac1050382 0x2c8c0e7823d0556) (w 0x1f941098c0b0fc6 0x32d41eb83a900de 0x88447683fd0936 0x11ec08380090022)) (q (w 0x14cc07a845913b2 0x1418e81d10a52 0x1b9c23d401182ba 0x14cc07a82e708b2) (w 0x116423b801103a2 0x41c4f7817c8023 0x443eb410581da 0x460e885330006))) (q (q (w 0x70638d834b01e9 0x32d41d48c0b0fc9 0xd6c6c4453b8936 0x23561a680f48dcf) (w 0x14a4200852f0381 0x440e888d506f2 0x14ee09c853a8383 0x24c1ea844f0ee9)) (q (w 0x3dc0828b6500de 0x14ec1bc80f511ae 0x14cc22c81c10e7e 0xc7400881d10a52) (w 0x416307862a8023 0x440e0890111ad 0x1f5c07a81d10a66 0x460e880030a66)))))) (q (q (q (q (q (w 0xac428180851291 0x1b3436886d506ca 0x42402c88f10d8a 0x11ec24b810301ee) (w 0xc22c8735118a 0x21600880f503a2 0x23c41a482d70379 0xd141b283630cc2)) (q (w 0x10041bc84591bfe 0xe3c1c88b2700b2 0x125c0ae834b075e 0x3d40e888c508b2) (w 0x6f604288d50022 0xd943c984750bc5 0xd2c20083791bfe 0x116424b80f503a2))) (q (q (w 0x6f404288d50022 0xb5c0f082f0810b 0x69c26d41bd8692 0x382c15b85030c6a) (w 0x3dc23b838b1a4a 0x11e424b80590012 0x125c02c822108b2 0x1400881d1118a)) (q (w 0x21422c847906b2 0x9cc0f0400981ea 0xff41e8401185e2 0x84c2d5889c810b) (w 0x3d62ed85d90402 0x302c449838f0b0d 0x17642eb8baf113a 0xc004882f0bb6)))) (q (q (q (w 0xc4409c849b0752 0x20bc22c80f5034f 0x211437f82db0006 0x2c3444941c18012) (w 0x1f9a0e8c1cf03da 0xb4c0d342219a52 0x11642ee863d01ea 0x24001882f0bb6)) (q (w 0x1ea4081822081eb 0xc00480f5121e 0x33342e040038382 0x28542df40098b96) (w 0x3f43d640f58b82 0x94442541a78f9a 0x6dc26481808383 0xac60a186cc8443))) (q (q (w 0x28521a2ca7d0fb1 0x368c5fd4359854a 0x11d61d4880e88b3 0x1c6a26dc5330fd5) (w 0x14cc6d445038802 0x178e1b88de88a77 0x36c00981510265 0x233c1ac880e8dab)) (q (w 0xc4432383130b96 0x1bfe2e5865286b3 0x1ffa39fc1e91359 0x99a462c45108a6) (w 0x181c51048d5831a 0x856524821491db 0x2406048808b0ec5 0x16742cd84150c05))))) (q (q (q (q (w 0x257658181049293 0x16742cd80491989 0x26b62f78d4c931f 0x274628585190045) (w 0x1df24ecc63119e5 0x109c3154a01858a 0xe8c4a54a1f8c5e 0x245e2e689169443)) (q (w 0x1df2512c61715cd 0x6e4553c16700fe 0x142428b83e09597 0x2fee159810496cb) (w 0x16fa64fca7d0f25 0x84c1ac4ab7956e 0x331630b83c29967 0x22666c34d1165))) (q (q (w 0x1a8c46740098426 0x33561098c150626 0x335266fca110705 0x17246444d258b96) (w 0x1124155862c9913 0x13d427788f49a4f 0x34ce2c1847a9a5b 0x20426a6c6c70ea1)) (q (w 0x5341884d758b9a 0x1bfe18f86fe9b13 0x23d26c5c4f90f21 0x17e43ff4d9d83b6) (w 0x11341f24da38d12 0xb2416382669b53 0x11ec28184789b57 0x36be69487ea8a07)))) (q (q (q (w 0x2f126dfc34b0f99 0xc7c6594dc186ca 0x3716226871a9967 0xdc26e7c31f0ca9) (w 0x14243434dd185c2 0x376e2218ab29ba7 0xae26eec6690d5e 0x377e2ef822b0e0a)) (q (w 0x1e7a15bc379056d 0x2a444cc43799236 0x183c30689d88f3f 0x26661b3869b0d32) (w 0x27662cc8e130b39 0x286a548c6190b7d 0x83c5484de1853a 0x9ec2cd4a9184ce))) (q (q (w 0xc8432a4de796ee 0x37a612887988cab 0x334062829b0595 0x17e429186829bdf) (w 0x1a0c31f8b769be3 0x37de1ff875a9be7 0x8a26ffc1b90195 0x1f1a700c075040e)) (q (w 0x37dc63a4e038696 0x99c2ff868a9c0b 0x38361d189d89c17 0x1e42708c34b0f65) (w 0x8044f54e138696 0x386614487329c2f 0x31d270dc6930c59 0xacc3994e1d879a))))))) (q (q (q (q (q (q (w 0x38866eb8cb49c3f 0x388e0ae89331771 0x1d42712c6191435 0x366a1d3c361074e) (w 0x4744d24d9b8c12 0x3a4273846e934b 0x389e32c89ce81d3 0xb844ac80e90679)) (q (w 0x33662a38cd89c53 0x26fa69ac2db1a69 0xb6c69749bf897a 0x357e25c8d5e9a5f) (w 0x1c72198c31d0661 0xc74636471d862e 0x251e1be894698db 0x337267bc45f19ed))) (q (q (w 0x144784cdd800a 0x349618f8d2491e3 0x26b247ec31711f9 0x175c6d649ad8bae) (w 0x366e2ec8d9a9b5b 0x33ca3e5cac90f95 0xa0c61f4cf3961a 0x1a24324848f0b2e)) (q (w 0xbf429082f70c86 0x1af44fb4597825a 0x254e4a9899a93ef 0x2ae24cdc5d719cd) (w 0x1ec68c4ab98a36 0x18b2673c44d187f 0x11443724d199bee 0x38b603f81689c57)))) (q (q (q (w 0x374a717c5331b81 0x30943dc4dd38cd6 0x190c18a4c258696 0x936126880e9c63) (w 0xf4a719c2790c55 0x2632673c3d119ce 0x291434d4e3583ca 0x38de046817e948b)) (q (w 0x38e63cc80fd0f71 0x340d2879f19d1 0x24fc3f5400d8a36 0x38ee12d88d08f3f) (w 0x38f63d380fd0f8d 0x1c72300c60116a9 0x32e43f14e3f8272 0x14cc52284969c83))) (q (q (w 0xc740074a4586ca 0x39161708a909c87 0x244c1868e478c8e 0x1fa41ba4e498426) (w 0xd943eb4e4b8692 0x392e70f8e4a9c9b 0x393e4198667104d 0x4ac244881d0749)) (q (w 0x30943dc86410372 0x144c35e84c30696 0xc413807f0ef6 0x24a441b4c2582d2) (w 0x1af4612883a9ca3 0x25dc41988270986 0x25dc4104c258006 0x14c1054c25984a))))) (q (q (q (q (w 0x1af428983789ca7 0x1e6c3cc87a50f42 0x30960018c250f5a 0x25dc41985c71c9d) (w 0x199a72acc250006 0x39543d687a10b8e 0x2422612c003184a 0x377a484c11908ce)) (q (w 0x11c24849839306 0x395e1d089c11cab 0x34a472cc0030fbd 0x190c4f686889cb7) (w 0xdd41ad8297061e 0x1ccc3d982ad0a42 0x1f643f386cd0696 0x4e409e8e5b0fb6))) (q (q (w 0x17540b4816300ee 0x3094326832b1a52 0x99a2eacd290fae 0x387c1ba49ed842e) (w 0x1ed270fc7e9184b 0x4ac0d24e5b86c6 0x145c3804e5d8146 0xe6c2cf4e5f8a12)) (q (w 0x26e43c94e618bf2 0x238c732c7b11cc7 0xc3d085130f32 0x32743c945d58baa) (w 0xc7c69283589ccf 0x1a440743598426 0x2d3a004c5cb0012 0x14743ff4b4f84aa)))) (q (q (q (w 0x215c1204e698a1a 0x39ae35e86fe90af 0x1f02669c21319a5 0x215a736c5130a36) (w 0xbc440781cf087e 0x84c1698647119e 0x188c27f840890af 0x14a401780290c4a)) (q (w 0x1d14366869719f2 0x387c15986351362 0x1f6c3f387ef05e2 0xdd41558241039e) (w 0xcfc42b831506b6 0x4f40a1806f0692 0x19dc0b181690272 0x84c1a58d290006))) (q (q (w 0x16242018cf88053 0xba44d887b50b16 0x2af2174c6350c72 0x183c5fd8d1519ea) (w 0x283c6b386c70e22 0x4f41a4833f05d2 0xe0c40742e98286 0x1a41e14403870e)) (q (w 0x39b447180288c6b 0x17546ea80030696 0xba617481628053 0x283c0b1813d0561) (w 0xac41698d6c8563 0x1fbc174835b0fd2 0x1f9c3f183491252 0x84c00187df0fb6)))))) (q (q (q (q (q (w 0xac62ea85c91a52 0xd041a78dc706e9 0x58c09c831506b6 0xd041a7871485d3) (w 0x34a415887d890af 0x113420440298052 0x240a158c5eb071a 0x7760ee8a0f0726)) (q (w 0x22a422f8ccf0e6d 0x1b34725438d8932 0x22a60148e668813 0x22a4481c8e30f61) (w 0xc01487a10a26 0x181468787a49153 0x14cc366869b03ba 0x1e4c0a3814506ca))) (q (q (w 0x17543d480051c96 0xc520eec0290f36 0x240a2eac91305c2 0x1e8428988a903ba) (w 0xc32014c0290006 0x18141ad85c50c8e 0x127447388cb0752 0x4643b641dd8932)) (q (w 0x239e28989b49153 0x16fc21f801f0785 0x123c107839b0b82 0x15f4320866d0cd6) (w 0x1814474420f8b92 0x23a66058d0f0752 0x3072107c513041d 0x292400f824108ca)))) (q (q (q (w 0x524669843f053a 0x17242be8c0b1a1e 0x7c0118380853b 0x2af61d0839b07ee) (w 0x2d740118385091d 0x2d761fb801f0032 0x3c407f80710811 0x345665c87de983b)) (q (w 0xe241d48cfd101d 0x33f26b6c3d707aa 0xec466983d30712 0x11341f286d1009e) (w 0x10221d8c4931ada 0x33f607880ff0286 0x1fe26b6c0730d99 0xf3c31447f9874a))) (q (q (w 0x175c2ec88931682 0x304403986cd1c96 0x301c67e4dc782ce 0x3c407f8dc702be) (w 0xdec1be8496980f 0x301e3f38c069b8f 0x17241d880730811 0x3c407f80ed180e)) (q (w 0x14cc29787db0fce 0xc07d8e6d0a52 0x23a41c687e28763 0x3fc65c8cfd0866) (w 0xa41d88dc7164a 0x14a603981668763 0x1f6c1608c1d190d 0x1f6e29987d70fce))))) (q (q (q (q (w 0x33f44f5820103b9 0x2c9465c87d70582 0xcac01487db1b8e 0x1e7e160879e8fb7) (w 0xec43ed48e99066 0xec40018d148763 0x1f6e29981dc8763 0x80a294c1430a51)) (q (w 0xd6440843b18762 0x39ac1d843598b96 0x1af4261883a980f 0xa467ec0ed183b) (w 0x32743ef43b18762 0x59c0018a0a9a2b 0xec400188270106 0x24a43e843b1980e))) (q (q (w 0x301e2e488e69417 0x37560dc8a190f1d 0x24a414e4c07980e 0x1cfc1078df10d06) (w 0x83e10985210afa 0x301c1078dd511cd 0x22d2107c49300fe 0x83c728429d9252)) (q (w 0x1fe2107c1670106 0x69472e894f0152 0x239e0dc87f98a42 0x1b344738e190291) (w 0x1fc03988370f1e 0x22bc43781670106 0x3b4505820f0d72 0x3c407f80fb0762)))) (q (q (q (w 0x24a43f741498052 0xec40a48141041f 0x239e50c87c08293 0xec400181491102) (w 0x20f20a4c02901f6 0xec442680031252 0x1b8408641498292 0x1e62086c0050d82)) (q (w 0x26646ef87a51816 0xea408680330056 0x19840688147092e 0xd2c1b28c9d0c66) (w 0x1ea400285a3139e 0x4363cd853306ce 0x18bc31685f31ad5 0xae639b82b9089a))) (q (q (w 0x524001810d0051 0xa60a487b10f26 0xc0a489290f41 0xd6c58240298052) (w 0xc740458331030a 0x11246e4410d82a2 0x52634185750bce 0x4343dc82c115b5)) (q (w 0x125a198c7d1004a 0xd2c19843b1945a 0x4840928115098a 0x32743d943318052) (w 0x84c18e83110272 0x272c222856c8d07 0x1141d08cfb16ba 0x122c2328491073a)))))))) (q (q (q (q (q (q (q (w 0x202c6a046e1898a 0x1dcc47286e1004a 0x1edc34187b9147a 0x122c23386490fa2) (w 0x1a0e26284910712 0x1d9409c87db08d9 0xc7460187950622 0x2ada370c1b70426)) (q (w 0x307c3fc85e70b22 0xb0451e81c90ede 0x19143208753070a 0x15b23b7c38908ce) (w 0x17142248abd0886 0x292403183d70ba6 0x54410c817f00de 0x1fe626284910712))) (q (q (w 0x1dba4a7c0450349 0x192437086450ff2 0x119434181b7129e 0x1314248848b08ce) (w 0xb143bd46838a26 0xd2c34146e18582 0xc740a6885c8d07 0xcc434180288edf)) (q (w 0x1714223806c8663 0xec434d4683877e 0xb044db43b19196 0x2176014890b0ff3) (w 0x273e03780871419 0x1f640dd8a01127d 0x1dfc1c489cf030a 0x864262885d1246)))) (q (q (q (w 0xa408a81250eda 0x29146fe485d909a 0xc742e9817f147a 0x32041d0803f1216) (w 0x119c32284570eda 0x13145d883891502 0x323448549cf8052 0x273c10c8bbb062a)) (q (w 0x213442e8a810c92 0x21761988029098a 0x1f6422b85330931 0x217409c8aa317fe) (w 0xcc44268513098a 0x27e416643318052 0x21761a589ee859b 0xd2c3438e2713dd))) (q (q (w 0x27be1d2877e939f 0x15d4343873b0c82 0x1af409281750b8e 0x30744fb86670a26) (w 0x253c4054a01898e 0x4844a7c4910302 0xa450083309417 0xbc40e78bec8663)) (q (w 0xd6c3ca808b01da 0x99418982d30eae 0xc1a587c1182a 0x9963b78213063a) (w 0x220413281391a29 0x2b1c41342658006 0x20f4001888104ca 0x99600180290662))))) (q (q (q (q (w 0x9940db834b0f81 0xc198883d0052 0xd2c45d868684cb 0x143423284888f2b) (w 0xcf60c9833c9177 0x123a506c4650c95 0x6400f83850262 0x17e455e83f70046)) (q (w 0xc341008a7a945b 0x2ade3208488948b 0x2b6e2cf8db5091d 0x2c160768d290fdd) (w 0x7660ec83930b15 0xe925aec0ed1a51 0xc8c5d886490d86 0x144c2628c09024e))) (q (q (w 0x144c5ff89ee874b 0x27be26386548d87 0x1b0a36ec6dd0161 0x19043bf4c078c82) (w 0x2fa43438b89182b 0x8aa640c12f183f 0x320268ac2c1128a 0x1cec6034c818a26)) (q (w 0x22ea6a0c5130d0e 0x305245dc66b150a 0x144c5f486870b22 0x2af45168c6a8b23) (w 0xfdc1c24a2d8a26 0x19046f8801f150b 0x28b43bf8909138a 0x199a516c513157a)))) (q (q (q (w 0x59260ac4c30b22 0x15145124c6b81da 0x39e073864a944b 0x2fd2156c2ad06e9) (w 0xd8c156421f843e 0x36d672982249ad7 0x37565378607043d 0x22e26efc2b310ad)) (q (w 0xc326f8c9f50c66 0x2adc3434dfd8432 0x179c2e88df2956f 0x37ce32685a314de) (w 0x2dfe57f8b7f0349 0x2362562c0771589 0x22ba70cc609076a 0x2d2c4264b25964a))) (q (q (w 0x17425a5c1cf03ae 0x73c2cf85a10afa 0x18bc11583890bce 0x2956161808114aa) (w 0xebc22b8be107a5 0xeac1c64be19172 0xf440178398871b 0x27c0d243ab87aa)) (q (w 0x3fc07886d09c3f 0x2bd657a85989c4f 0x2b62728c2b31a25 0xa43d34e5388c2) (w 0x103c20585989cbb 0x39ae1d7897c9ccf 0x39b641b8e2f0fad 0x366c22f852b1171)))))) (q (q (q (q (q (w 0x179c6e4862b089a 0xb0419f83490d12 0x369c46f88369cdf 0x2392738c5131056) (w 0x1ec18586cd10ae 0x18dc2308b190102 0x22e45208be106ea 0x15d42b585270582)) (q (w 0x355428984c51a82 0x369c46f87b09ce7 0x142898e730f4a 0xe640eb87d89ce7) (w 0x81c01b86d10e56 0xfec16082290456 0x2d14735896d19fe 0xc37783af0106))) (q (q (w 0x20da738ce711ce6 0x20ac6d38e7391c6 0x49c4044e758a26 0x1e946d389029013) (w 0xe4c1a08ab09cef 0x1ecc3f18a7b1b7a 0x20c5a28e6b19fe 0x39dc6aa8e798dde)) (q (w 0x39c44a98e751012 0x273c5414e718a26 0x131449488371be2 0x273e28988210f32) (w 0x15d40a4873b1a95 0x21344188513101a 0x9a46fb4149898a 0x37cc5378c7519ea)))) (q (q (q (w 0x524418c6070866 0x144c33b82c111c6 0x19a473741498b02 0x20c400287b10f26) (w 0x273c0a4879b0582 0x142c085130cee 0x18c409c8a6a8293 0x181c5d789e90b5e)) (q (w 0x20c61d78a9f106e 0x1f6410381d51b6d 0xfec16089eb0456 0x20c735896d19fe) (w 0xebc5a288310dde 0x57419585810006 0x52673881490c9a 0x240a0eac9291cd9))) (q (q (w 0x1d6a418c5131012 0x31d467a83ff04f2 0x273e303843314de 0x140ea82c11062) (w 0x39b20eac5810cee 0x359c3954a6b953e 0x2b140b383991507 0x25b467f83fb0f66)) (q (w 0x29ac37780831cd6 0x160400183af03aa 0x526738814912a6 0x7564158aed106d) (w 0x2ec46bd80ed1a39 0x7645fa83890bda 0x256c2bc81d71032 0x1ec444d884d098a))))) (q (q (q (q (w 0x369c3f141d9800a 0x7644adce2f1033 0x369c5a541d99aaa 0xdc368872b0732) (w 0xb044f5822b040e 0x20c735896d07f6 0x7643778e79168a 0xc1d781d51aaa)) (q (w 0x8aa0ecc1490d72 0x1ec40418e791696 0xb046aa889b186e 0x1ae41d781d503b2) (w 0x364c3d24a6b8292 0xffc3ad8c3704ea 0x10cc5378c7519ea 0xb0453586071b4e))) (q (q (w 0x19dc1d781d50dde 0x7560ec81490d72 0x11240dd8c911171 0x2ebc63a878f0c6e) (w 0x19143bf41d998de 0xf442f383890b32 0x2c6461f4a6b9b92 0x2f8431b845f08c2)) (q (w 0x15b429388b91482 0x1134227878f0376 0x7643048a6b0892 0x7661d78513098a) (w 0x113410380371b6d 0x39ac4b689eb0456 0x29ae1d78b450106 0x1ec254fc1bb0ad9)))) (q (q (q (w 0xc1608a6b03b2 0x7663778d550b02 0x1bbc0ec82c1139d 0x160435c86771cda) (w 0x19342e8814903aa 0x75665c87e48293 0x2294160893f0fc9 0x5260a4882d1252)) (q (w 0x1daa0ecc6f30f61 0x300c3b249cf825e 0x1f4408681b71212 0x29ae18e84c50696) (w 0xc7442681d90fb9 0xc4948a6b1697 0x29ae28989030292 0x2f866f885330fc5))) (q (q (w 0x29ba61fce2f0f25 0x256c5354c918576 0x29ae2308c6492b7 0x31961d78b451b49) (w 0xe2439e8c9b091d 0x76c1768b2104aa 0xd740768cf31b5a 0x1fbc2bc8d2919ee)) (q (w 0x19dc70c8929115e 0x256c2bc830b0a26 0x2e3c2f38b3e85db 0x2e4c679473d90de) (w 0x34a467b835d01da 0x386418b82db0fde 0xc2c1768929109a 0x256c0a4873d0af2))))))) (q (q (q (q (q (q (w 0xcfc1778cf285db 0x34a467b83751636 0x24a43f78e190af2 0xbb6176895b0e7a) (w 0x24a44268b05152d 0xbb64ad814905da 0xbb617689291135 0x50e0a183b713d1)) (q (w 0x256c1768cb91031 0x1f440db8a0a85db 0x207c262831d0696 0x144c0a489290f62) (w 0x27a45d085ae876f 0xd6c1d7831d0c0e 0x32d409c875e8e7b 0x1bc1c4877f08ae))) (q (q (w 0x15b422483d507a2 0x144c1d78d790a4e 0x38bc42e873d098a 0x29ba39ec149076e) (w 0x1c0c15d87190be6 0x16bc02b82091a26 0x33d41d7843313d2 0x17ce1b1835f0c0e)) (q (w 0xede1db873d187d 0x2a040f68323197d 0x1cf626281d9109a 0x181c5d785db0be5) (w 0x17cc3038d648be7 0xc494873d0be7 0xbb41db8005043a 0x32bc3cd473d8292)))) (q (q (q (w 0xbb40a483b70e7a 0x1cf631b8c64876f 0x33fc65a80ff00e6 0x50460881411a52) (w 0x5241db821d041e 0x17ce1ef85f2841f 0x9241598d1917f5 0x8742f9820e8ebf)) (q (w 0xdf439e420f8292 0x33fc65a807300f2 0x32bc3ec437d8282 0xbb4107821d06fa) (w 0x2292107c3b70292 0x1da2176c20f1252 0x4340db89091806 0xd2c18e84c50f8e))) (q (q (w 0x43610781490f4e 0x49c604832318a9 0x144c0a4810d1086 0xbb2086c20f0f4e) (w 0x436107810d03aa 0x127203ec2c300f9 0x24a41324149871a 0x83e61b81d5821a)) (q (w 0x20c2176c2c11b25 0x1e6473187b10d72 0x8aa107c20f03aa 0xe361608083162e) (w 0x83c0ea85131ce6 0x3e44de86cc876f 0xedc1c68738893b 0xba21c6c1d5041e))))) (q (q (q (q (w 0x4f424e82db0432 0x2f443dc804f02c6 0x25dc09680ed105e 0x434107838d01da) (w 0x1b5c002420f83aa 0x144c481420f841e 0xba44948b4a85d3 0x83c0ea82e70006)) (q (w 0xe745dd83e885d3 0xb3c5d884d50c92 0x13141918c09074a 0x4e43ed438d8a26) (w 0xc5c109871d0f26 0x754086838d074b 0xe921c6c2e9041e 0x434174838d024e))) (q (q (w 0x35ba174c20f03aa 0x2a5c0ea438d862e 0x38fc0b143a5841e 0xe36109838c876f) (w 0xba41d280ed076d 0x43610781d5021a 0xba60fb83a10b3d 0x4341078caf03a9)) (q (w 0x7566f88836821b 0x190436183e70a95 0x35046e986870ad6 0x22d2107c4c50a26) (w 0xede44b83a59b4e 0x124c494820f0d7a 0x199c3d6449d821a 0x127608685cf093a)))) (q (q (q (w 0x43444b81d71b29 0xc7278aeb0106 0x1ae41db44d5821a 0x12742e784d50d7a) (w 0x173c33343b7821a 0x4341db88a1093b 0xedc24e8848876f 0x131c4eb43b7821a)) (q (w 0x20c67f87ea893b 0x20cc40484d58f5a 0x20ea2a5c3b7021a 0xedc2a584c31902) (w 0x225c1d288a0876f 0x4341db86bd0d72 0xede4908998874b 0x292c2a5cc2f15bd))) (q (q (w 0x131c17e8c2d0c92 0xa22f9c327024e 0x130c60e8c811402 0x36ba333c3a50d7a) (w 0x1b0e08687ad01da 0xa436185131311 0x2122361c667074a 0x83c40486690f2a)) (q (w 0x43433384930d86 0x22f46fe8a12841f 0x1b0e16d837506b6 0x43426ac4d51065) (w 0x1ae41988c370cce 0x1872107c3a5041e 0x12dc15085bb087e 0x1ac435986411c62)))))) (q (q (q (q (q (w 0x74418b823e8663 0x1cfc4898ab283a3 0x21141a688ab0d72 0x204c2be85c903a2) (w 0x35b20e8c2130a86 0x8f21d2c16701e2 0xaac10981eb062e 0x1bc6aa8ac9105e)) (q (w 0x20ba333c89d02ce 0x1b5e44e871d1aaa 0x1ce62e58d251021 0x18aa39ec3070d61) (w 0x75c5f247958582 0x1f6e25f8c3a8f8f 0x20bc56482ab03a1 0x22bc44e88931aaa))) (q (q (w 0xe3c43c41d1910e 0xe241a688ab19de 0x7460e888871682 0x5643d486670e99) (w 0x1b5c09c815502ae 0x74644381d1108a 0x199e2ed85d90b51 0x150c25786d78752)) (q (w 0x358410085b09013 0x176c2ec83a90956 0x15416c45b18a86 0x2b4c0b181670206) (w 0x1d3401386670c7a 0x16c4528813902b2 0x115c23188790fce 0x94c2ee8d1b1012)))) (q (q (q (w 0x199e2a1885f0bb6 0x1162404c4a31245 0x58c0b381010106 0x2b4c40484b70272) (w 0xea41d982010fce 0x176412785a90b56 0x12e443c885f0bb6 0x22bc0e885430cce)) (q (w 0x4bc52e424f910e 0xb442c98aae88b3 0xb464ee89a716c2 0xb6418b8b1d105d) (w 0x94e42f8253108a 0xd2c45587230e8d 0x1f9c5698253069a 0x33ac32084570c7a))) (q (q (w 0x17742d483a90766 0x290c43c85db0bb2 0x12e425742538a86 0x20c41742d988c6) (w 0x40c4228167062e 0x1b5c16c887902c6 0x93c12981390a86 0x74445788870f52)) (q (w 0x94e6aa890e849f 0x130465885b114d1 0x744127825302aa 0x1f9a0e8c887115e) (w 0x17642ee869706ca 0x94e2358bb6849f 0x58a0e8c24f03a1 0x55418a424f8356))))) (q (q (q (q (w 0x176635c8b708b63 0xf522edc3090b7d 0x2102333c16716d2 0x20fa36bc97f17e6) (w 0x1d5a391c83d0006 0x31a23a3c10d0006 0x28b42a082d91a36 0x202623184b91abe)) (q (w 0x2dda40cc38f1641 0x2552418c59b0502 0x20ee345847b0bce 0x15f42e281c913d9) (w 0x224e4d4816890bf 0x200a3dac3690f69 0x1c02481c8070006 0x240a487cb4d0006))) (q (q (w 0x7c1e24903944e 0xe046774955886a 0x1c0400f802307ee 0x309a380c45319f6) (w 0x7a4722495b8a82 0x129c1e349898b36 0x185c1dd85bc878f 0x5640ab83809333)) (q (w 0x59c0158162937b 0xd441a18cf893af 0x28061a88d6893db 0xa646b0854306e1) (w 0xc7418882e10626 0x3742505c4a502aa 0x284e18983110532 0x31fa423c543108d)))) (q (q (q (w 0x2b842584a5d957a 0x30ba557c6410cb2 0xbc4a34adf8c92 0x5a423f847900a2) (w 0x1542d64ae182c6 0x2c16595816700a6 0x23fa58bc4b90915 0x55c07548ff825a)) (q (w 0x12ba58dc46b05c6 0x230a59fc383070a 0x2cbc0b44b418a4e 0x29562278a54965f) (w 0x17de38b875d0bed 0xb9c1a988f305ed 0xb6c128887f0ebb 0xd3443f4b4b8642))) (q (q (w 0x2dc62e3859c96d3 0x34325c9c34d1079 0x95c10b8779054a 0x2e861288b688ef3) (w 0x20f25d8c1e70479 0x239a5a5cb4b1742 0x239e1a6887f0696 0x2e8616d8e3517c5)) (q (w 0x80435480e70621 0x2e8429f8a7b148a 0xb6c18d89dd0b9e 0x21d440188e7107a) (w 0x168c2bf86bb0926 0x1aa60148b6881cf 0x56a522cb4b05ce 0x26ac20382f701b6))))))))) (q (q (q (q (q (q (q (q (w 0x20f4646831b05b6 0x209c5a58493148a 0x1aec07388770dfe 0x20c67f87de81cf) (w 0x29ee5c288f4948b 0x2e865a58a450f41 0x2d2c3ef8b5d0f41 0x2e8454b88269777)) (q (w 0x290443b4bbb9776 0x39c44087df0a66 0x20f45a586a90272 0x369c43b46a99776) (w 0x220443a86a91966 0x39e5d0882701ce 0x100a123c03f048d 0x84c1218c6d0122))) (q (q (w 0x328a201c76f063a 0x1702354c7c70c6e 0x1c8a3e3c1c9039a 0xfda5d0c83f021a) (w 0xc842f143f78a16 0x2d9a2f1c26304ba 0x1a342f14b67864e 0x2f448145e3902e)) (q (w 0x206a05ec3210d6e 0x178c3b280bd069a 0x7440b8b670eda 0x2f63cb8021002e) (w 0xfda2f1c31d144d 0x23cc17d43f78a32 0x72c1a683530fee 0x10040424903838e)))) (q (q (q (w 0x17a431383aa944f 0x240e481881a8757 0x2b9a29cc8dd0a71 0xd9423648dd8a86) (w 0x1d1c001890296cf 0x2eee18c8c349207 0x5c01089030179 0x167a05ec797003a)) (q (w 0x32343a949038bf2 0x72c0e485b10bc6 0x7401080170ece 0x154607b85508bc7) (w 0x2f63cb80bd0bc5 0x11e22f1c3b30d8d 0xd540124be388ba 0x302621a83c49807))) (q (q (w 0x7360e681c713cd 0x1aa24f3c34311e9 0x17bc4634c118206 0x1efc33f48c78716) (w 0x309e28a84908f7f 0x2852616c5431485 0x171c4fe85bf1876 0x30fe35d8b14986f)) (q (w 0x3052634c2c11755 0x144c60f4c158d7a 0x71c0e5828e983f 0x25dc65b87f2851f) (w 0xa3e05e828f038e 0x1eda47fc51511fd 0xd341a5881b1432 0x8400b828f0eda))))) (q (q (q (q (w 0x275c1d247b7803a 0x392c18a813902c6 0x9740e481cb06e2 0x207c40987fd04c6) (w 0x2f4147876d0f6e 0x7600e8021002e 0x1da205ec4bf095d 0x1a441c687551aa6)) (q (w 0x3b41ad88470ec6 0x20c3a981030eda 0x33ac09c816302ce 0x2cfc260876b070a) (w 0xe0c2a182d90eae 0xd0c3b1425d803a 0xaec15987111432 0x1cc363825d06ea))) (q (q (w 0x3cc080849502ce 0x13043b5816301fa 0xb6459f81390eae 0xddc3a6854319d6) (w 0xfa41f6838307e6 0x1d8a12ec01d070a 0x181469b4263869a 0xe1c5e2869b0ed2)) (q (w 0xb043a9801d0706 0x13d4463428f86ea 0x1db454b875286ef 0x24fc07681030582) (w 0x11b425c875702c6 0x149c25b8b3f0272 0x1d9400e83850706 0x2d9c14743a584ba)))) (q (q (q (w 0xa3e12e8765074a 0xfa414784c11835 0xe9600e83f307da 0x306c1c283831951) (w 0xfcc1f683e9051e 0x1b32147c3a5003a 0x187a1d2c0f30202 0xa862e085bd0542)) (q (w 0x122224ac5430179 0xb6c32546918a2a 0x1ede2618ba88e9b 0x12343fec35316d5) (w 0x1d5c4fb84c30ec6 0xe141c083250006 0xfa41f6828f169a 0x2f5a409c01d07e6))) (q (q (w 0x192c34f867504be 0xc6c16d8b151752 0x192a34fc3870b46 0xb6c51b8ba905ba) (w 0x1dfc34f87690636 0xe1440983870986 0x243c00e83f30702 0xfb41f483f3051e)) (q (w 0x285c2cf42dd803a 0x132432a4285850a 0xa3c0018b4c8cab 0x741f983e907da) (w 0xe3c3758ca28d3f 0x204e13d8a528dd7 0x1d8a50bc3211771 0x1a443bf802506aa)))))) (q (q (q (q (q (w 0x741c283810986 0x1a7c3ab82dd0eda 0x1a4628a8c0285bb 0x98a34fc607175d) (w 0xfb41478b4d0e8e 0x21a400e83f307d2 0x1ff4247426385ba 0x1d5c1c2897509da)) (q (w 0x2d343a387630006 0xfcc1f483ed051e 0x1f243aa82dd10d2 0x1d323aac01d0702) (w 0xe1c3b487550cb2 0xe1e3a9801d070a 0x1db41c3837d08d9 0xfb41478b4d04c6))) (q (q (w 0x1dac00e83f307d2 0x2d3467f846c84c7 0xfcc1f483ed051e 0x1dac1318083003a) (w 0x16f410985d284c7 0x356c24b43878b8a 0x1314244474d88be 0xc3ab8263070a)) (q (w 0xfa41f6828f169a 0x1a4400e838107e6 0xe042628a4b0eda 0x1d8c0018757070a) (w 0xfb41478b4d0e8e 0x21a400e83f307d2 0x309a131c26305ba 0x14f461e42dd898a)))) (q (q (q (w 0x192c274802287e7 0x2c22348c57d0776 0x11946d1474783ee 0xbcc734848f0c82) (w 0x1d56001802910fa 0x1da662584670671 0x217c30d8abd0ea9 0x205c336866b04ce)) (q (w 0x164c28986888eab 0x272443482190b82 0x7cc0fb857d0eaa 0x1dfe3378a0c8eab) (w 0x78a3e4c6b91ba5 0x1b3437a87091aee 0x15c019813d0d82 0x27ac115816902ce))) (q (q (w 0x2de23fec2c10106 0x1c5240bc5e10c1a 0x25c2434c7e91c12 0x1d9a506c67f0c66) (w 0x1792529c1130246 0x5443b345e582a2 0x21c3b34b67829a 0xc2c5c14bd7811a)) (q (w 0x2d642464b838af2 0x114c5784b59985e 0xfd423b4c0388a2 0x315c2ca85f287eb) (w 0x1bcc2638327093a 0x23d2193c84d1102 0x22da24ec4f309f6 0xd5c24e44f393ee))))) (q (q (q (q (w 0x17a42c44347868e 0x22942bc81cf09e6 0x7b444d832518e6 0x1e40398c6486af) (w 0x22042618356893b 0x20da1abc8b5109a 0xbdc07684f392ee 0xd5c4bd87b105b6)) (q (w 0xc9e45a884d064e 0xa0c4f18be913b5 0xd5e173804703f2 0x17ce025859503f9) (w 0x17cc24885151029 0xb9c1ab89e315d6 0x39521abc8b50986 0x10ec06145f38096))) (q (q (w 0x48440a443b819a 0xf453885f292f7 0x8d44fb49e3824a 0xd5c45a86bd1022) (w 0xc9e440832713b6 0x14f455e8c7f15e1 0x13ca1abc4630a82 0x346a279c0ed03da)) (q (w 0x2bc40988a07087a 0x121428e850d0a42 0x2bc41de8bee8a43 0x46428f850f0eca) (w 0x148445b83550fa2 0x2bc2242c84d090a 0xe6c1de864b09c6 0x122461e8bef0b1e)))) (q (q (q (w 0xd3442644e388c6 0x1d9425c84e28a43 0xbc41698047090a 0x12160e780ed109a) (w 0x213424281191029 0x121644087b109e6 0x2204242897b0de5 0x12c40f89bc890b)) (q (w 0x22042428463091a 0x10fc22184b4890b 0x12141ab8a4289c7 0xd5e44084b91102) (w 0x62242c15715f5 0x1232279c51f0a1e 0x1bce025858f808e 0x12124bdc3bb1405))) (q (q (w 0x1bce23184b90de6 0x162e45285790b15 0x163e25c84630b1d 0x2bc43b285411881) (w 0x123428885070236 0x118c2c781fd0912 0x25dc0ec458f8972 0x7f4173883701da)) (q (w 0xd5c379858f0096 0x163c0258b571102 0x220423186f30972 0x118c2a541d986ae) (w 0x84c69f41fd8972 0x37c0ff825704b2 0x12cc1e0876516da 0x121c0258463103e))))))) (q (q (q (q (q (q (w 0x226c0e7858b03fa 0x22041ab81d90712 0x1ec465e81fc83b3 0x12c0ec81391932) (w 0x22da0ecc3571102 0x12242768cef1996 0x22040ec8463039e 0x220425c83571136)) (q (w 0x2a5c6c9883683b3 0x21341a987d1025a 0x43445b81cf069a 0x220419381d9111e) (w 0x2a5c160883683fb 0x22dc1a6884d025a 0xc9c0ec888f021a 0x22da0fec1fd1102))) (q (q (w 0x7f43e8835786a6 0x22040ec888f021a 0x4341ab41fd864e 0xc9c44081d9111e) (w 0x24c6ca883686af 0x8aa243c06f039e 0x152e0378837057e 0x1d9426288550a41)) (q (w 0x1e3c2a582330116 0x22dc0e7803d090e 0x5fa01ec88f021a 0x8ce09084c5125e) (w 0x8cc26285150be5 0xd5c3e8803d036e 0x22040ec81fd0f62 0xfec1cc403d864e)))) (q (q (q (w 0x357c5c48be883b3 0x112c6e241fd99de 0xc9e29e8c7c8467 0x122a1abc57d16e1) (w 0x18c462243998a1e 0xb7609082dc890f 0x11e02380df0705 0x2ffc246856315e5)) (q (w 0x143e0db89c681bf 0x14860db8515129d 0xe040728b591869 0x292c2b18181178e) (w 0x37a072cc550916 0x37e07289e3197e 0x1ab418385b314a1 0x1aca072c5430d62))) (q (q (w 0x29a424a8b9d060e 0x3942a5c64118b6 0x331c2a184bf0d76 0x12fc35d854a81cb) (w 0x5a22a5ccc70a86 0x138c30e4563915a 0x1ac4356836f060e 0x1aec66380e50a96)) (q (w 0x152e3ed8543097e 0x2bdc38887510559 0xdd2156c34306a2 0x10341f0458b8ea2) (w 0x122a21bc4dd086e 0xd14426458f91e6 0x118c41f8e230be7 0x1bce1cd8c388c3b))))) (q (q (q (q (w 0xf823b2ca3d0ef9 0x12d240fc45308a2 0x20342b5816b086a 0x1fe441048558a82) (w 0x13244ea85cd0ff3 0x24be32a86bb109a 0x2ea055c5190155 0x2ee442642a7854e)) (q (w 0x21042f4832112c2 0x253e49781c109da 0xe608e80390349 0x57401c8933030d) (w 0x4740db894f0992 0x132430e8bfe8073 0x25d230ec94f0382 0x276e42089d58cb6))) (q (q (w 0x187441e84f9125e 0x278e01c87bb0382 0x15bc2a18a7f107d 0x13e44f1884d0d76) (w 0x1eec30e883d191e 0x21044a784c90072 0x212a01cc1c1125e 0x28f4410461d9536)) (q (w 0x21c045877d12fe 0x61408888f30eda 0x13240cc81b70442 0x2a8c0ae8933125e) (w 0x34b201cca9b0072 0xe40e042218c1a 0x54c0a7876c8073 0x24be66885c48383)))) (q (q (q (w 0x1adc46f85131095 0x152c391494f9096 0x2854686494f929e 0x4c24f1c4a70ef2) (w 0x146c2b14a038026 0x12fc2e786508ac7 0x212c35e84710e46 0x292e10e85810b46)) (q (w 0x29c60ac81570ed9 0x20f410781fd107d 0x212c35e821d1496 0x1af40fe4a4b8b02) (w 0x1af425f8dce83fb 0x292e52588211096 0x144c6a08c4d1be1 0x292c41f87230986))) (q (q (w 0x1af44a7884d0b02 0xb145324a4b9096 0x15ac40f877d14ff 0x144c6f885271ba6) (w 0x213441f87230986 0x253e42586bd129e 0x8aa404cdd31011 0x5a41d286fd1b1e)) (q (w 0x277c1038b1d0582 0x1e6c41080831072 0x19442e68809107a 0x292c420894f097e) (w 0x1fdc42580390d7a 0x26d40dc87649013 0x158c0b480ed115a 0x2084041883d12fe)))))) (q (q (q (q (q (w 0x19440fe85cb0f36 0xa441f84bf1866 0xe435e88091086 0x14f440f45639096) (w 0xf823b2c56f0aea 0x1d94285895b0a32 0x21b43be8a9b0372 0x21323b2c5631082)) (q (w 0x2084160854b136e 0x1d963b286510b9a 0x190462d8b9d0929 0x2fd2404c543097e) (w 0x9ae2f68a6f04d6 0x253e25f84c30e45 0x166c2ce8415048d 0x1e41eb424783de))) (q (q (w 0x292e1e08bee93bf 0xce432584e90ce9 0x2a1c0d58b7895e3 0x3ae17280ea8357) (w 0x1bc2172ca5d07c1 0xc9c1f9848b17fe 0x118c4bd82e50a0e 0xf040e084b28de3)) (q (w 0x1bc252ec76d0262 0xd4c47946f18972 0x2e5c63883c491e7 0x2bee1b288c295e7) (w 0x2f1e2938b718fb2 0x1b1a153c447054d 0x1c8a5f4c07900e6 0x1f62613c4c1098a)))) (q (q (q (w 0x1144426877d1a72 0x2d9421c843715ce 0x1e6c4b784b4985f 0x25bc67f883e92df) (w 0x10d4228877d00fe 0x156c3ec879b086e 0x20fc4c08c7c92df 0x142c41e88ad0006)) (q (w 0x156c4b783e10a0e 0x25be20684370f36 0x20f40018bbd107d 0x10dc1f0850709be) (w 0x137e2ad896f081a 0x18bc2c28a551081 0xb0c040822b1476 0x29ea2c2c64d1042))) (q (q (w 0x197432f82b5057a 0x17a44ba862f0c62 0xad46878840856b 0x108422488451072) (w 0x1614228877d0872 0x112426f84510efa 0xad6617884b09da 0x2a6a15ec38b08fd)) (q (w 0x30bc42584df8a16 0x197e46988cc8b0b 0x197c42689e518dd 0x207c4aa84390efa) (w 0x10dc2b0858507c2 0x12ba15ac2b5081a 0x156c15a458588c6 0x25be28a8a9a856b))))) (q (q (q (q (w 0xc41e8c2f1096 0xad615a883f14f7 0x210c61989751081 0x207c3be82c514ca) (w 0x196c2ad856109da 0x137c15a88490ac6 0x137e15a88490ac6 0x197e21c84350cbd)) (q (w 0x2e5c3568b9d1875 0x197c1f084e118e2 0x137c4268a7b107e 0x103421b85610ab6) (w 0x161215ac2b51092 0xd0c6cd44378976 0x1586303886089bf 0x163a2c2c1630f35))) (q (q (w 0xaac49f458f898a 0x1e6c4568ae090c3 0xd843ec4a65908a 0x17662a185d894f7) (w 0xee24cac9950d31 0x2e5e1e883d700aa 0x2e7613c82730b19 0x30be2be85c91a55)) (q (w 0xad62b982b50add 0x30d6080894708ed 0xc4261cc3c10965 0x3572620c2e302ae) (w 0x2bec4254c45824a 0x31143b681151502 0x14f41f087d90a22 0x118c4df85270a82)))) (q (q (q (w 0x18c5f74afb897a 0x29a257dc4bd15f6 0x118c57d884d02aa 0x12f45344afb897a) (w 0x247a622c15508c6 0x12f454d891f8242 0x370257dc15515f6 0x2ce61b285611672)) (q (w 0x45452e87d91086 0x212c62c8d5f1502 0x118c622884d15f6 0x22a225ec155097a) (w 0x36c1c148a98256 0x10de21b8c430af6 0x187252ec51107c1 0x122c28a84631502))) (q (q (w 0x377c49f4afb88c6 0x1cc03c86cd108a 0x4c406787d902d2 0x66407688390092) (w 0x2bec25e84890f36 0x33a2098c4630a22 0x10543ec8365155e 0x310e09887bb19de)) (q (w 0x207c0dc8bc70ad9 0x14440768e2d0efa 0x1eec1f58c431096 0x12f43cd8afb0262) (w 0x3b425e85848263 0x4c657d81310272 0xf822c2c01b1405 0x290a501c53d0a82)))))))) (q (q (q (q (q (q (q (w 0x1e6c621c1630272 0x280c57d84bd01da 0x2e3425a41318262 0x4c257dc1630272) (w 0x19bc62941318972 0x311666886b4971b 0x2132596c3a11659 0x972626c1310a86)) (q (w 0x30f45ff848b01b6 0x97623184b914d2 0x12ec5ff843716bd 0x9744264c5788c6) (w 0x9762768c4d0262 0x2ea626c1b90ad9 0x141c52e4c658546 0x129625286b494bb))) (q (q (w 0x15ac2b781b91a3d 0x187a638c6ab0d46 0x4740554c81854a 0x172439f40ab836e) (w 0x105c1d14c998afa 0x17a436b4c9b808a 0x17a45f94ca99082 0x112c47a4bf3871e)) (q (w 0x1ad4321830c9967 0x1c740a88756996f 0x5343ab4cbf8ede 0x22fc65f4ccb82a2) (w 0xaac0f287d4917f 0x33fc44083751226 0xc5c40187df1972 0x1e841c6835b0426)))) (q (q (q (w 0x7ac5f647d5917e 0x23dc0ab8757011e 0x2a543c187d510e6 0x1c74109831705b6) (w 0x22021c6c38d06b6 0x39c43947d5956a 0x117c2308ce681cf 0x17142be85d29007)) (q (w 0xea411482010b86 0x8746e683d30c4a 0x37ac20f48bf8106 0x1e9452a8798956b) (w 0x2fb626284c30ee2 0x1c1e09382e70e0d 0x2d8e1e1843d16c5 0x32fe09d813f1a99))) (q (q (w 0x334609d813f0d8d 0xd761b0835d0d95 0xf7628283dd09fd 0x13fe435810d109d) (w 0xc144898c810b7d 0x141616d8e2905ee 0xb6c17b83090da5 0x33d6152831499e7)) (q (w 0x141268cc2171436 0x842be85c1087e 0x11ac233864104b2 0xc1417b450581c2) (w 0x15f47144d1d85b6 0x347e23584670c82 0x347c68e85050b7d 0x3d2282c57d01c2))))) (q (q (q (q (w 0xb6c282864b12d2 0x96412f80210afa 0x22f417989489a3b 0xcdc68e8cf301b6) (w 0x141432583390cda 0x141616d857d04b2 0x263a4a4c3530f81 0x99c0f982fb0236)) (q (w 0x8416d857d042e 0x1a9c6404cf38a0a 0x36c07083150c96 0x16fc2e0843f05b6) (w 0xbea070c57d19e6 0x55c1e14d1d83e6 0x38468e82671a32 0x33cc2e085bf087e))) (q (q (w 0x15f400d80210a0a 0x346430f402185b6 0x17042df8069077e 0x3862be82db0432) (w 0x3843ab80030ecd 0x263c17d40e18042 0x15f4070850583ee 0xc44040e185b6)) (q (w 0x141628283828eaf 0x16fc2de81c90432 0x72601082db0afa 0x186448980e90e1d) (w 0x33040708bf70cd2 0x3860e482db0afa 0x252c2cd81f70745 0x192c23783eb0c06)))) (q (q (q (w 0x8416d857d12d2 0x263c68e40e981c2 0x1c3e16d857d03e6 0x15f410c8a150b81) (w 0xfb415047678392 0x842be87670706 0x180a074c70f01d2 0x7dc2ce859b073e)) (q (w 0x1c3c070857d01d2 0x346431a85c081c3 0x15f407082170c36 0x38600e81c905b6) (w 0x3a62ce89c10701 0x16f410c838303ee 0x74010857d0b7e 0x7dc13141c981c2))) (q (q (w 0x1672074c0e90c6b 0x192c0f98d1d0906 0xc5450a86a71226 0x8642e080691a32) (w 0x8416d857d01d2 0x3860e480e1003a 0x742be802101d1 0x7261e08a6c81d3)) (q (w 0xe040248b3105f5 0x16740fb828e8703 0x8416d87c70702 0xe062be80e10392) (w 0x3a401082db0a09 0x3841c0857d0392 0x71c0e68c468043 0x7240748021002e)))))) (q (q (q (q (q (w 0x19d200bc57d01c2 0xcdc2fe85f91226 0xbcc58d402187d6 0x3a6234896281c3) (w 0x7dc00c839f1205 0xe064be8e64839b 0x2fa434c88950e6d 0xe044118799106e)) (q (w 0xe061e983d10896 0x22d2241c0cf0712 0x114c6ff450591d2 0x1e6452a87708b3b) (w 0x113c176877a8e1f 0x167438789a907aa 0x99c36982a3032a 0x73c0f982f30e96))) (q (q (w 0x196419b84830b3e 0xfe42fc809906b6 0xc6418a864b17ee 0x31040ab846b0046) (w 0x15f407481cd051e 0x742e485c705b6 0xf0400b85b70752 0xa8e24981d10776)) (q (w 0x1ebc241c3530d9d 0x7dc17d80ed02c6 0xc5409c81570706 0x5c2db801d05b6) (w 0x15aa2cec2a30782 0x192c35f84a10952 0x106420780211226 0x171c16d857d0bfa)))) (q (q (q (w 0x16741518017003a 0x7dc1cf859e8043 0xd6c4c28286881f 0x167c64d801d1226) (w 0xcdc33a891303e6 0x103c147846b0c96 0x7416d857d0042 0x167415183eb0782)) (q (w 0x31045528cde8043 0x5c2db801d05b6 0x12a64d48166881f 0x12417d459d8e1e) (w 0xb6c2be81f70b3e 0x1a44070859e8e1f 0x1c3c14783a308d6 0x103c1e082db0afa))) (q (q (w 0x21423f40e18042 0x13e433f40858702 0x103e41a87b90703 0x2160428b9112d9) (w 0xe063d783810d9d 0x1964337840f010a 0x45c18a864b06b6 0x33c0ab846b0046)) (q (w 0x3b424981d105b6 0x103c4bb8380810b 0x4a4234864b0cb2 0x3b404283830032) (w 0x3842f3859305f6 0x172416d857d0042 0x5c2db83a9003a 0x8615183bb0782))))) (q (q (q (q (w 0xc64042cc41051d 0x1a3c0ec40e19a5e 0x25b401b827303c6 0xb044be82a39b26) (w 0x8441387a105ce 0x17242c083c101c2 0x8600b85b70752 0x1c4c6b3845f0935)) (q (w 0x113422587250e56 0x364c4b6803703b2 0xea43d082c112fa 0xde439884f10f2) (w 0x34bc18c8ccb0621 0xb6c2c08827006e 0x8400b85b70b92 0xc646c48cde806f))) (q (q (w 0x1e8a070c2db1a5e 0xe06001882912ee 0xc4148d930f45 0x171c26a888a881f) (w 0xb0420744d58b92 0x1a3e2e480031052 0x8401b80ed0701 0x742e485b701c2)) (q (w 0x25f43d14381802e 0xe0417d470f9052 0x73c347438185b6 0x16dc07080370702) (w 0x860108017003a 0x33fc24d846117d1 0xd0c38887d70282 0x1e6441788230752)))) (q (q (q (w 0x20cc086883501c2 0x171c16082bb0566 0x5c00e85b70b92 0x1cc72940378042) (w 0x59c0b1849b13ae 0xd4c1ad83150272 0x208c3cc883506ea 0x11c41d482db05ce)) (q (w 0x37ba1c0c0e1021a 0x123c28a855f015e 0x16540f989a11a2a 0xbec5ac8747039e) (w 0x2db422b83e7086a 0x4e4034849b0786 0x3841c083a905b6 0x742db8021006e))) (q (q (w 0xb6c60980170b92 0xde01b80170b6e 0x742db80e109a9 0xa8a01bc037002e) (w 0x20a43d1870f0582 0x17241738581006e 0x38401084710752 0xde00b801d0b6e)) (q (w 0xba427084190031 0x147c0ca40e1965a 0x1a44274839b091e 0xe0c0ab8c4b0ed2) (w 0x118c5b6864b01c2 0x8401b83c10776 0x8600e82db0afa 0xde01084b9140d))))))) (q (q (q (q (w 0x3202070c1f705f5 0x171418a84430d4a 0xa8e0ac8219096e 0xa3a070c12f01c1) (w 0x192c15180e1006e 0x8416d857d08c6 0x217c10b8cf4806f 0x8400e82db04ce)) (q (w 0xb6c3b48d1d01c3 0x20da151c57d0236 0x1672174c7d714fa 0x14542ad80af1bde) (w 0x2d64247855f0a22 0xb6c17d859503e6 0x26409c84670b8e 0x6c2e482a3029a))) (q (q (w 0xa8e08d8015002e 0x187a1c0c67119c9 0x3472270c67507de 0x165417d459d85b6) (w 0xb6c3258b73091e 0x2fb2348c0170afa 0x14545cf84a98952 0x2d6409c848f0abe)) (q (w 0xc541f384470b2a 0xb2c30f8b8105f6 0xe04348825f066e 0x742e485810b8a) (w 0xb6c3258021002e 0x18d417d43378afa 0x167419b8219088f 0x123a19bc2db0546)))) (q (w 0x186c55e8b4d0a3a 0x3474086885f04ce 0x7419b866b0cda 0xb6c32580370042) (w 0x5c18c84d50afa 0xcde16d82f7006e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,548888),(3,1135026966690889852),(4,9187519004480455909527),(6,76472970621166809125200020),(7,9408668234492650209430),(8,88255274419400942389723140),(11,127558852845749),(12,119860593524869),(14,163),(15,119860593524871),(16,127008962568373),(17,119860593524883),(18,702641815212294172),(20,1139537711398584407),(27,1040457422434115765),(28,136901278507060),(30,139649050722388),(35,7342610376390283010182),(48,7969961814927749488775),(51,7969822193993922060423),(62,22542404493329),(66,968375086095581316),(77,92369178460297),(78,11879645328),(80,9887945740058838016004),(85,112710479192197),(94,1121518367436062918),(107,68726255288356),(108,1148557008704356527),(111,5213156213486639687089770386890900),(112,8523427188635210186902),(114,1148554809815392471),(115,1121521665903853652),(116,1139534965237276850),(117,7748474768760792842387),(122,9371990951566763212966),(124,14942159953224739758086),(130,69826236514351),(133,1035947774888738918),(134,139102516093015),(152,968391029953650740),(161,495452589698260999),(164,32040260885476760617140228),(197,1135006621832806424),(199,9224371956933029240979),(211,9150287705672744869909),(213,572025879535018007),(217,8449419526609157611572),(222,88255274419395443489398788),(223,218259904036963),(224,7932910683750807928884),(225,213861857525859),(226,16913375373),(228,1044962122311327879),(230,76473007717344430653874309),(232,876630),(234,9371702650813008240680),(236,11953940565911451246596),(238,69822255232231323395088406),(239,10773132750418941878276),(240,10773348923201055662084),(241,10773348927599370608644),(248,46733941866501),(252,810742502202318980),(253,1026915284316102788),(254,1139547610224976085),(255,1026919682631049348),(257,810717757753950233),(258,684616968724733976),(260,1324083581899038726),(261,1324114368627269638),(263,1139536064345866327),(266,574474002144125892829205790855),(269,1035923583082487942),(271,4058770141607484596265),(272,21104030009140724628202379155176013868),(273,1324090728724619270),(281,37480611536681379645898780),(291,76170886956420411069636741),(293,56630217932847),(294,70126220951316976303226902),(295,427876601297051668),(296,16980582553),(297,8486475169633473290377),(298,1806001728584532012),(301,67627347927078),(302,968391029953372212),(304,828744803331924062),(305,9798992004),(306,1144053409076641879),(307,102266259734690),(309,69825901404205),(322,567044850418962585529831628948),(326,220702222344994838),(327,118207298977924),(334,1139547059461800056),(336,9371990951566763475142),(337,1040457422299635859),(339,16040190086),(342,37782842955543043096436761),(343,14610298719827592052777),(344,55531511848972),(346,9445732883615903383604),(347,32039855016569794759639046),(348,980486898419909052674674737193),(350,50583239761940),(358,139650795970704),(359,1026939476591943827),(360,1153061709319970997),(362,262474119626695511910847709250),(364,122060220833990),(366,117111142981785),(370,567042432419825985219523412020),(372,1144006672718159912),(373,1567320846287626268),(374,2751758361),(389,56631426015279),(403,120411020517526),(408,9445881505704490549398),(409,423372453792964622),(411,8523427203480563392660),(412,124258908332187),(413,1153061707239088283),(414,75565907362117206267887762),(418,810717760304373812),(419,37782842991578438863011869),(427,1121523316177797284),(428,136904701190294),(430,1751958533391613983),(435,69825297080351),(437,6375989316),(443,8389304397),(444,77380587498685011130130452),(446,463918593059577881),(448,631425288654138442612059979938),(449,896305396087570564),(450,950348591616016516),(451,9150657044280147460294),(454,1040448074303217748),(460,8080646798916378140820),(465,116561924366468),(466,14942245541958624911366),(467,32040297639329678275895302),(469,97927603565741934511702065),(472,69823804758733514997424190),(475,314468810239372055039854280735),(476,12027736550504854511622),(481,117661570228358),(482,126457663250566),(483,1035947224662728838),(493,98967322140813),(494,1567320846287667228),(495,8523669571),(496,981897982156111924),(497,1777731),(498,15053020595190753755202),(500,923326993851793540),(502,932334193106534532),(504,828761844017234005),(505,986407080080064647),(506,454914145604108324),(507,121509860630685),(513,8560329674634894262425),(515,136901949825159),(516,38387305779774816394461188),(519,7895963151853674692644),(534,38387453479846891496267846),(537,8523538511),(539,75263823593770421912248452),(541,7637744768020833730696),(547,8449424035157996880006),(556,8449568153646822473861),(566,80273342496798),(567,981902380739747986),(570,1044962122310950983),(577,6678405983748827881496),(578,1144032512986611838),(579,68727731953732),(586,1148554808607260870),(590,31133455808764602470309897),(594,77078245444445487419154622),(596,8006846287079216545814),(598,14966907031),(606,968391029953863732),(617,119688268305299409180672066),(618,8597223195771017560184),(619,52232909922324),(621,1116962534630088791),(623,37783027504061769973252140),(624,9372081034555299414190),(625,1076479072627450006),(626,122608030015634),(629,1148538865957093530),(632,15089819494548301324294),(633,995412629462950021),(638,262471399174598936929398964252),(639,558512880086581315),(641,2515281261345102890347479655743508),(642,139654621102200),(647,1134995627052073013),(656,65289853400916778118488212),(660,5838675975),(668,262472003637517751443241058334),(669,572004987136368665),(677,17114800343),(680,14647097636781151133702),(688,69825901150270),(689,136901278269492),(701,1121518367436087446),(703,15436906723),(706,810733705035423879),(709,1783483729776574495),(711,66498779337620044902727708),(712,9445872504553489498325),(715,1139527816062607517),(722,3221610535),(728,968378385436033177),(746,9408681745291330994326),(748,1148557008637190350),(749,8781695141208057651351),(751,10847144905045612494854),(752,6375989296),(753,14647178704324095262724),(754,99517144965255),(761,1144013269787926580),(763,307042076882518952194490089516),(768,76472970796826986741596322),(769,138554371571884),(778,13503584176538181550126),(782,138550545973300),(783,139654017433774),(810,17181909145),(815,77380661294731738014687439),(819,8191322758101015404552),(825,124259512541371),(826,1144052860663316666),(829,1576329145188196382),(833,69823804943402543954854023),(839,70428452419756175852740644),(847,69825901379671),(852,454910295165706260),(864,1751936540138848260),(865,9150625493241077628976),(866,1769950938648330244),(867,1787965337157812228),(868,414377898519330836),(869,1751958533056086060),(870,1823994134176776196),(871,6678405983748827086872),(872,1842008532686258180),(873,7748447747163028619411),(874,954848893044170887),(875,8412526004923814805524),(877,3186959),(878,14610172612438741082118),(879,3318031),(880,11275468849),(881,3252501),(882,981897982156013608),(883,6789077419549272883263),(884,10847149439983603220503),(885,486444290798141493),(887,548905),(888,8523427204580276338740),(889,1031443076219510932),(891,3219749),(892,3252517),(893,16911867934),(895,140754200354985),(896,76472601839430265340043348),(898,3252519),(899,1135024216233681020),(901,1040457421158686884),(902,1769972931565568044),(904,1783483730447679532),(905,14352044320389790793794),(906,1819512527466643500),(907,1842030525603495980),(908,14499618272979467206722),(909,307041169708493860410606764060),(910,127005741097110),(911,37480611379034499618013212),(912,810700165568127028),(913,117661972725812),(915,3252549),(916,3318085),(919,3318087),(921,222108462784558),(922,5704802357),(923,14610298737421724516418),(924,1148554809680666774),(925,9445872495206566863053),(926,9445881521098123059351),(927,9335097462319832473769),(930,3318109),(931,125906229297285),(933,105015844151461),(934,563009333156831302),(936,1783483730783207455),(937,756685010740740136),(938,2821381866108212975871011481478573606885589079),(939,139652204838999),(940,69823657410009289765077124),(941,307042076661112988414421516332),(942,6789217068524472606804),(943,314474250737628748990890131503),(945,1134987379439861884),(946,9445854480808191361076),(949,684627416702812184),(950,810728206269186100),(951,127004935659667),(955,15053034108739421585474),(956,1044962119492427926),(959,1148542164492001458),(960,54429382639636),(970,7382859817),(974,92369446740008),(975,136347965653033),(981,68727664918605),(986,69827176030239),(987,140204444393656),(991,69219341984054532276961372),(996,17114833115),(997,4575220423376289267740),(1001,9372067511108141121686),(1002,139652204494896),(1005,140204444549335),(1006,12349513876),(1012,1819524075560099884),(1016,68726255394893),(1018,68725181653069),(1020,98967321829428),(1021,16912711733),(1022,30831298140837240820277273),(1023,1117012568181407864),(1024,76775977051016584639086727),(1025,2150150844642001485474656889937926),(1026,923346236244992154),(1028,9408970018003579904215),(1029,887298197302730884),(1030,1153042465383112864),(1031,1044962122311188649),(1032,140754200363177),(1033,1031448572636569773),(1034,139648446742581),(1035,69827377618992),(1036,59380540940373),(1038,1153060607324954784),(1039,981899629812654132),(1042,9445872497405791477908),(1048,71335183677961894102368397),(1053,77380587498685013277835284),(1059,140204712845502),(1064,828761848245551251),(1066,77379369995624430288969881),(1067,222108462727197),(1068,9408668237791386419350),(1070,88520954126366),(1071,8781690636507039613100),(1072,11879309343),(1073,7859069664260307075112),(1074,68726255124497),(1076,14905541226990418739244),(1078,8389435409),(1080,1035926876180766772),(1085,1144006670167638041),(1092,99516943638678),(1097,92368640614420),(1103,1153060609606852781),(1108,7859123709654858776628),(1110,810733705034899477),(1112,454917444139106381),(1116,56631157776466),(1117,633901773269419509667948331221),(1118,104465954152598),(1119,74962182506678635960016921),(1120,507951),(1121,69827377741886),(1122,1117012568382251128),(1123,68725651447885),(1124,68726255427620),(1125,69825297276990),(1126,9408812373322977894598),(1127,1071984270166614182),(1128,69827176489022),(1129,1153061708313116883),(1130,6420241645857810899091),(1131,50583374045204),(1132,60480052568134),(1133,8117540287063797440665),(1134,140204713033943),(1135,140754603188444),(1136,833250051756556328),(1137,17114833116),(1138,88520953921552),(1139,140201960308789),(1141,140754603188460),(1142,69827243597894),(1143,1139515171880190106),(1144,1106912743459221716996),(1145,689132664993251380),(1146,262470492037476332793191841836),(1147,968375086901174407),(1148,101167217746067),(1149,117110337872019),(1150,9408699764637844127892),(1151,118211795656861),(1152,9297920205609078169724),(1154,1564720),(1155,3252503),(1156,1139529467276009619),(1157,101715093651496),(1158,756674564775927848),(1159,981902380739707084),(1160,1071984270166769833),(1161,140200551743650),(1162,1026904286313685016),(1163,1153058409173917865),(1164,139104999956641),(1165,140754468700269),(1166,47834460618772),(1167,7969952792885087879304),(1168,69825297342526),(1169,116010826121366),(1170,139102919516314),(1171,46733808001044),(1172,17114833109),(1173,140754468946077),(1174,959367887847833757),(1175,8523413684432390684752),(1176,8449581680390569099397),(1177,136901613223960),(1178,65288783381671362859958405),(1179,136904768684213),(1180,138548666081304),(1181,90712930852902),(1182,972894631594852445),(1183,8523218975),(1184,9408961004756541432034),(1185,1153061709319880926),(1186,83572547723273),(1187,32039670540121858879045636),(1188,116558702551124),(1189,9298203974172413624516),(1190,76170886956420413016080517),(1191,136903761756212),(1192,9335097462319832735908),(1193,1153060607123431581),(1194,1035947775090065607),(1195,486444291267928132),(1196,137454121795771),(1197,9445705861470195286161),(1198,69827176529967),(1199,101167217746053),(1200,69827377856604),(1202,1153058409375523029),(1203,507945),(1204,1148555905367113890),(1205,2751774728),(1207,121510330531965),(1208,55531511914578),(1209,810733700538114069),(1210,68727664844892),(1211,2751668244),(1212,68726255534148),(1213,1040450275608510671),(1214,38487470710809),(1215,1026919676791791668),(1216,10133643284),(1217,262474119147003587206064668680),(1219,122407650373614628820762655),(1220,5172598826755939622455418906026146),(1221,81919790981188),(1222,12349513892),(1224,136901345706132),(1225,98967321813032),(1226,4685959439013628117054),(1227,55531042111558),(1228,9408884439714182652111),(1229,37782953636014084101144582),(1230,8560320698774472466596),(1231,16711590021),(1232,756695457309204614),(1233,382835108740366361),(1234,8117288054694513614981),(1235,16711590052),(1236,92368640614409),(1237,136901949825174),(1238,37782953658532082238308398),(1239,108307600261140),(1240,69825297104947),(1241,139648446742653),(1242,77380587534779236272545940),(1243,98964569751600),(1244,8523161631),(1245,1153061709319880894),(1246,968382232652865668),(1247,122060220833945),(1248,8560320698775009263749),(1249,16711590036),(1250,8449599696438547423365),(1251,138548935098421),(1252,137454121820307),(1253,62870046267194771252543621),(1254,136904768659609),(1255,64381978300462753186365464),(1256,121509860581523),(1257,140203706269883),(1258,69827377799260),(1259,1677901829),(1260,626467786025566774630070681732),(1261,8412526015371859951668),(1262,140754200363189),(1263,43985028718597),(1264,972895731307806868),(1265,628943666177883989524696465574),(1266,1035926878865449012),(1267,309517049676330112222436376620),(1268,495452589698629654),(1269,26391030841369),(1270,314474552821487180410968883246),(1271,140754200207513),(1272,140754200223928),(1273,4697759752),(1274,69827176489054),(1275,139104932765880),(1276,17047216301),(1277,1044962122512515238),(1278,1121523316177813670),(1279,8117346603139205333137),(1280,217711691776046),(1281,1004420928095289396),(1282,120411020517574),(1283,118761685827731),(1284,1117010915222388856),(1285,67405547439780915565609113),(1286,563009333827960917),(1287,454892702778163205),(1288,109413756452999),(1289,1144015472301490326),(1290,139654017376430),(1291,17114800281),(1292,17114833053),(1293,1071984270167023791),(1294,69521167678161807784345734),(1295,7248404528),(1296,76170886956420412948971652),(1297,414377900465856583),(1298,140204712976591),(1299,6241755206),(1300,9445719372819370082461),(1301,1071983720075149383),(1302,5192923325413752957197884228796568),(1303,486444290529329161),(1304,1144052858179518559),(1305,576949881743031782161312530582),(1306,7969822190145161576581),(1307,1121523316177961144),(1308,828761848245624985),(1309,4563542024),(1310,4563738641),(1311,138001058799764),(1312,56631157776406),(1313,122060220833942),(1314,954810955395833881),(1315,1035944471051493460),(1316,1044962122310688903),(1317,1040450275608535175),(1318,8560320698771720708229),(1319,139102651064468),(1320,1148536666665304214),(1321,7896021699202881994838),(1322,1117018612943888401),(1323,1040432680938946695),(1324,1143993478645424169),(1325,60480052453414),(1326,995412629463138356),(1327,131403989008559),(1328,99517547618454),(1329,76473819184912146277613718),(1330,445705567857926445809399332916),(1331,60480052568102),(1332,1148536666665402518),(1333,51682885181459),(1335,69826236964912),(1336,968372886065676340),(1337,7248150545),(1338,9408668239440653861014),(1339,8117310574342186369157),(1340,56631627399206),(1341,98960274784303),(1342,69827377684511),(1343,8523669521),(1344,1139529467276443796),(1345,11990775497364351410180),(1346,65894242622850078675615876),(1347,69827377872958),(1348,138553901416550),(1349,1130533264211607716),(1350,1135032458745126981),(1351,572025877991768095),(1352,631419546256495266526410383522),(1353,1144039658134085701),(1354,507921),(1355,12148088980),(1356,98966516506676),(1357,12080873597),(1358,63777626147688221615734916),(1359,8191345279406278123665),(1360,756688860172288040),(1361,810732055700734004),(1362,101167217918085),(1363,810727101253754902),(1364,563009333827960868),(1365,454914145603788825),(1366,441403896880578610),(1367,9261238420729274294334),(1368,2150190453584585897409895756611588),(1369,1153061709319749822),(1370,4787215711312213236697871265726632),(1371,9445872497405791477956),(1372,77380587534759446472622237),(1373,7674638256168252833801),(1374,1031444175731146949),(1375,64079746868077093224218708),(1376,139104060407987),(1377,1130522268155822230),(1378,22541934731269),(1379,116556756058153),(1380,876592),(1381,6641553032390597877782),(1382,124804368728071),(1383,25994340227052891329839108),(1384,140204713017564),(1385,46731324760083),(1386,130307430523052),(1387,99517748903973),(1388,207993875794555023565875363844),(1389,39216871107069651019518920144064970920),(1390,91817744588901),(1391,972894631259168916),(1392,32039928803546090067664916),(1393,117656267702320),(1394,8117540287063797440669),(1395,140204713033950),(1396,1126026365982359730),(1397,140754200363221),(1398,69825901404230),(1399,454910296977645593),(1400,9372081020809457844379),(1401,77077507502626044578029774),(1402,8560320698773867970640),(1403,14647097636780345909273),(1404,2751668246),(1405,67103352950369666635866132),(1406,16913301571),(1407,68916889244808476659810461),(1408,8389484636),(1409,69827176046639),(1410,463926293533237255),(1411,69825296998447),(1412,12148048020),(1413,486444287844851717),(1414,7181475876),(1415,140754468577477),(1416,563005484933226573),(1417,563009333827960900),(1418,140754200232117),(1419,990910129817403540),(1420,56631425687559),(1421,118207835963539),(1422,46731995848709),(1423,56631426277455),(1424,59380540940356),(1425,55531578957860),(1426,17046528094),(1427,8523595835),(1428,47831507525657),(1429,56631627014151),(1430,8449599695888791535749),(1431,1703885830508994771068798403395588),(1432,108312969494662),(1433,22542538678277),(1434,454889953395154949),(1435,76170185763930494244798588),(1436,7969961796234306707487),(1437,47833453633555),(1438,3221610527),(1439,67103352950414751847989380),(1440,122604070346814),(1441,69826370846779),(1442,56630687506451),(1443,631424986680919950936589779111),(1444,1819512527466668073),(1445,136903425990740),(1446,981902380337037398),(1447,38085074311363110877102110),(1448,74961592143371466978656376),(1449,50583642480708),(1450,9335115471767049961634),(1451,8412688192243149996164),(1453,1121521663688933544),(1454,81919454994457),(1455,1121517267924459668),(1456,140204713124076),(1457,9408965495159814340742),(1458,1139532215585505332),(1459,963854443031330902),(1460,138552692867125),(1461,959366236432547868),(1462,7859209291242790887558),(1463,131407076245695),(1464,810717760304431156),(1466,999917878962077831),(1467,71335183677961894102401192),(1468,69827377872990),(1469,8117490718327281189009),(1470,9408979025202096021672),(1471,564567156693340429261147971732),(1473,6913040431),(1474,68726255534157),(1475,14646949005897947717636),(1476,130307430326404),(1477,98531217821736868141105177),(1478,9445881510103007060174),(1479,7248584771),(1480,44534851641364),(1481,116560313163860),(1482,10847149439983603220486),(1483,12027736550504988786756),(1484,88255311515560969450618884),(1485,131407076188294),(1486,6778552365),(1488,1139528365549494324),(1489,828761849185149081),(1490,69827377815646),(1491,139104932790456),(1492,140204444418232),(1493,68726859538480),(1494,122601385640006),(1495,60480052543575),(1496,55617081735402543207481477),(1497,55531042029576),(1498,4665489063924366846413394807013524),(1499,8486475169637499846793),(1500,140204444156057),(1501,959366238378950809),(1502,999917878962176153),(1503,65288783476248604302254213),(1504,7969961822626411495577),(1505,6913015887),(1506,69825901346878),(1507,1004401681473970228),(1508,6198813158030546354216),(1509,1121526065091354820),(1510,972895731307823254),(1511,6678478045741919027240),(1512,7859128219301800099880),(1513,1121523316177813639),(1514,140204713124060),(1515,7895895594564756512854),(1516,1153058409308528824),(1517,69825297277007),(1518,9335115471763895337054),(1519,68726389776452),(1520,1026890540941869143),(1521,50583239294995),(1522,55531914567716),(1523,4563607569),(1524,1787965337627672585),(1525,4697825297),(1527,972895731307823239),(1528,60480052568151),(1529,68726255427604),(1530,59380540940324),(1531,1148557008368713906),(1532,131404458352765),(1533,8523710511),(1534,1126026915805282482),(1535,990910679573217413),(1536,1031449123063652486),(1537,1144034166146474110),(1538,29139004497942),(1539,9335183030162325938380),(1540,126457864577158),(1541,127008962560169),(1542,68727664648262),(1543,64381498707634834069553192),(1544,454910295165706265),(1546,139104932896981),(1547,1067452079008948356),(1548,9408879933364501004454),(1549,981897982155882520),(1550,139104932765844),(1551,9445872501803837988996),(1552,66498889792906709446082693),(1553,572008835158884401),(1554,222108462858293),(1555,119309092462644),(1556,972895731106570390),(1557,90716488089685),(1558,140202162692246),(1559,1040457422433755271),(1560,4161085457),(1561,1153058409308528856),(1562,2150163224646857276106315481128966),(1563,75264155698221293917028518),(1564,8523368657784918950023),(1565,140204444549336),(1566,999917878962176135),(1567,140204444418229),(1568,118209849376915),(1569,999917329070628884),(1570,9408965499557256200272),(1572,9445732885817342533785),(1574,8191345279406278156433),(1575,1677901841),(1576,572025879065714719),(1577,9445881521098660233422),(1578,116010826244244),(1579,9187478468785342161058),(1580,1139528917520195737),(1581,1130525566757953671),(1582,968373436022988947),(1583,990910679572709523),(1584,8191327264457945718919),(1585,972895730904801415),(1586,113262516625542),(1587,1134975281656963092),(1588,68726859538473),(1589,81915294171144),(1590,1044928033289609351),(1591,901137),(1592,631421661470806196406999048349),(1593,1121523315305283753),(1594,7382630441),(1595,9445881522748464136354),(1596,69521425955105635693084806),(1597,91812442480648),(1598,999919528296767638),(1599,972894631594926276),(1600,139654017433791),(1601,6789194545579406041221),(1602,70126147096801536703266948),(1603,238717171281338376),(1604,8523427187534893187208),(1605,7969822188495894134932),(1606,1564713),(1607,98966852280445),(1608,69826236964909),(1609,8560068465856640852101),(1610,122060220711065),(1611,8449626711987856973988),(1612,1139537714687090857),(1613,14228693133),(1614,69824827088918),(1615,684616970737999896),(1616,1040435979876712617),(1617,55531042127892),(1618,954862087519248519),(1619,311992929939422357805041467422),(1620,8412526014269663641620),(1621,828760199111319572),(1622,46731190542358),(1623,15369412777),(1624,140202162569369),(1625,262470492148156797235449151532),(1626,56630687973398),(1627,9408911456361728376998),(1628,69824827088921),(1629,77078245444430635421286422),(1630,9999425558),(1631,262463237929012188375112933380),(1633,59928753053766),(1634,9408915964910768808070),(1635,140204444410040),(1636,140204444549304),(1637,954847243776589908),(1638,138555109081141),(1639,6778675277),(1640,14647012049144898576388),(1641,8560329705974331154566),(1642,77682892794679635838574742),(1643,136904768684201),(1644,1148538315932745878),(1645,13503584176538181550119),(1646,15717068780756244143063044),(1647,7342632901535245418628),(1648,65289927187903518518485139),(1649,9482775003198496850098),(1650,631419243840446821342454792354),(1651,2150158270770784766324540019195910),(1652,139105000063133),(1653,1148536116573946006),(1654,5369094183),(1655,139102651064516),(1656,67103352950413652806238343),(1659,50033617788953),(1660,2576128491667288936085707345477676),(1661,119860794368133),(1662,139104932765717),(1663,47830836387848),(1664,136904567357609),(1665,207993875794555023565875388422),(1666,17946728128607861300258957993254961196),(1667,9150292209824074612856),(1668,423372451913834515),(1669,136904701575337),(1670,8781695141205238923414),(1671,130857387729065),(1672,1319590975911280644),(1673,32038674249289998237229062),(1674,83572547723300),(1675,139104932782264),(1676,8560329707621182726294),(1677,122060287959187),(1678,1031423832416952468),(1680,8707908163811694452869),(1681,69827176529999),(1683,14027202670),(1684,47830836387860),(1686,2535563671855448907461402672087084),(1687,125906229338245),(1688,9408965508355497230498),(1689,3726688205987186515988),(1690,117110136447109),(1692,8523079697),(1693,454892702644117512),(1694,1071984270166999175),(1697,968375086901149849),(1698,7969822190145161552008),(1699,69827377815614),(1700,382835107062530056),(1703,65289853400915678338285701),(1704,116561924366485),(1705,68726389776469),(1706,876585),(1707,963883583310864535),(1708,7969961814928219381896),(1709,68726725271643),(1711,139102651064453),(1712,8191327264456402321558),(1713,47831507476487),(1717,8523210793),(1720,6778798125),(1721,990900230655549573),(1722,140754200338601),(1726,37782842978067640652152878),(1727,463926292661051433),(1728,97318457409577),(1729,1319612968828518444),(1730,262460819671553603842240454660),(1731,68726725238869),(1733,5756068766866458976280),(1734,60479381307469),(1736,8191322751510926114966),(1737,26391030824985),(1739,14315123785353289572356),(1740,67076786634811),(1741,33551491928950896100589612),(1742,17614319690372888063741565640496234533),(1743,90718098743397),(1744,262470492037476332793191866414),(1747,69825901404247),(1748,15053020595190955098178),(1749,837766848812695697),(1750,32946955232168386186657838),(1752,126457663250575),(1753,1031448572636012581),(1754,88859811093664354722414601),(1756,68726255476821),(1757,69825901322327),(1758,55528357437448),(1759,136349911810101),(1760,69825901346847),(1761,8523726907),(1763,6308945987),(1764,7248412713),(1765,104465954127911),(1767,140754200232105),(1769,17181941979),(1770,572016533216993321),(1771,810695765172363287),(1772,810695765172363272),(1773,9445881522748531531966),(1774,1153061709319626942),(1776,1044962122512343215),(1777,12147957908),(1778,12147990681),(1779,71335183677961894102442152),(1780,1139547606197010456),(1782,32040297616812779986280454),(1783,62870489056614781230874760),(1784,69825901346903),(1786,26391030702085),(1788,1135008823070654488),(1789,7181320242),(1792,56628070391815),(1793,126454307012661),(1794,2515291170608368254910175734235177),(1795,47833319546887),(1796,69825297104943),(1797,77380587498742194661343394),(1798,5132024103121443089840328007811204),(1799,810717758291107892),(1800,10469416990),(1801,85772107948056),(1802,10773389486384832880644),(1803,91812442480665),(1804,56631627538511),(1805,572009384847597616),(1806,60477904592905),(1807,990879889489035277),(1808,6641291785131316903961),(1810,1148545463832322223),(1811,15089733919008555704326),(1813,8043721780620946448424),(1814,1677885457),(1815,69825901289503),(1816,138001461330070),(1817,7382368301),(1819,65287897906426778783719557),(1820,6198808653876867432469),(1821,572017632728301606),(1822,8486204919017993052181),(1824,1026890540740435993),(1825,9408614189647384486038),(1827,77077581330112742876848290),(1828,77077581330115491655917730),(1829,222109872504885),(1830,92367500075048),(1832,32038674262800797119340550),(1835,70126147164368727669645445),(1836,14227791902),(1837,8523825199),(1838,9334863232799689334808),(1839,1139532215988371540),(1840,9335083949870810767524),(1841,83571406872600),(1843,1044961022799651021),(1845,463918594938707993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753218 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eba2cec51d0d11 0xd94543888d1972 0x1f5c17687928c6b 0xe1400f859d0c6a) (w 0x73c0fb8593007a 0x297c30d831905f6 0x217c13386050c32 0x5c00e85c905b6)) (q (w 0xa8c01b84710042 0x1a4619b84650c82 0x20c1608ad70455 0x1c3e3eb87930d4b) (w 0x31d409c83cd0935 0x17144898605062a 0x89453e82010f62 0x43416087af0456))) (q (q (w 0x1c9600e87a30f32 0x18a431682b31359 0x14c41e68cbb0c0a 0x20dc24c849b1226) (w 0x33fc67b8141106a 0x208c414810d1972 0x15f456b872505da 0x5c00e85c905b6)) (q (w 0x115c32080370042 0x1c3c348832d066e 0x135400b85c905b6 0x20d2176c037002e) (w 0x25ac41444d58ffa 0x1cae0f98c968e4b 0x244c18a815105d9 0xb6c10c85c50c3e)))) (q (q (q (w 0x97c1f38021003a 0x15f41cd872b0d22 0xe1469782ec8ecf 0xa8c00e83370ece) (w 0xbb62be839b0e56 0x187c33889130679 0xcde00e82db04be 0x58c3c986350f61)) (q (w 0x4e452f82f31cc2 0xcdc67280e104ce 0xfa410c85c50c0a 0x3b40978127025a) (w 0x8400e82db05da 0xfac1f382a3006e 0xbb62be839b0e56 0x3202179c9131901))) (q (q (w 0x1ff219bc01f0efe 0xfa6447883710de 0x2a1c43584d51119 0x82c39244d587d2) (w 0xae4041875f0e0a 0x1354086882910a6 0x370c34b85dd0cc2 0x5a215cc3e9150e)) (q (w 0x1b0c3aa82fb01da 0xdc445802105b6 0x172441982c10106 0x22ca26ac0170b8e) (w 0xae445a84d5150e 0xd6c19b84210c2e 0xb6c17385a30b02 0x181402782ed0b92))))) (q (q (q (q (w 0x842be82190b8a 0xcde00b85c7006e 0x1f5c387808318d5 0x10841f482b906ca) (w 0x181428282e70c3e 0x97c65e86908573 0x168c2c082b904ae 0x15f42e2804f0b92)) (q (w 0x5c2e380370042 0x86419b83150272 0x1dfc00f42b985b6 0x81434a43378c2e) (w 0x1ec408687af0cb6 0x171c15c87ad0f46 0xcdc3028037002e 0xbb401082190b8a))) (q (q (w 0x295a01bc57d05b6 0xdc18c820582a2 0x4bc3a3403785b6 0xde151803704c6) (w 0x19d2151c15914ad 0x192c19c84e919d6 0x103a15cc46b1636 0xb0416d82b915ae)) (q (w 0xce657c87a285db 0xc176813902ae 0x5c2e4857d1bc6 0x81413142ed8042) (w 0xfa616d8d2f0632 0x111c09c81590671 0xbb41f4800305b6 0x171417983148673)))) (q (q (q (w 0x98c03782010d06 0x7dc0f9822b044a 0x7416d857d039e 0xbb419c8b090042) (w 0x55c15c42ed8582 0xae601082db0afa 0xc542da854313a5 0x7416d80e11226)) (q (w 0x2fe418a42f3802e 0xbcc10c88370b8a 0xbec0fb81f304c6 0x20d401082db0afa) (w 0xc2e488290572 0x5642234339802e 0xbb441482b90672 0x5c2e482db0006))) (q (q (w 0x1e8456b8d928573 0x209c16087dd0632 0x172401b82db0572 0x25dc3d042b9802e) (w 0x18ac225899a85db 0x8642e2860518ea 0x1ebc1a986cf009e 0xb0407686ef12ee)) (q (w 0xfa2176c0ed05da 0x115c4d743398226 0x1a9c372864b0e56 0x20dc66c82f30c2e) (w 0xc54302835b150e 0x1ee45e782190b8a 0x20d4001882906a6 0xb6c2be82ed104e)))))) (q (q (q (q (q (w 0x5c2e480370042 0xbb615c833901da 0xbce09c81630f31 0x1e8c3d781590905) (w 0x103e07680031302 0x103c3d0808302c1 0xce4176813905e6 0x5c2e482b901da)) (q (w 0x4a41314161806e 0xce43ee42b9822e 0x73c11542ed8632 0xce6184898c85e7) (w 0x167c2fd88ef04cd 0xae402483070326 0x171430d82fb05ea 0x98c0fb81cd0672))) (q (q (w 0xb6c2be80e902b2 0x1260b08021003a 0x64e3d080030f45 0x260419cc0ed0d49) (w 0x20a2207c19305b6 0x120e41384478006 0xfa4024840f881e 0x12601b80170b92)) (q (w 0x1240ab814d081d 0x12601b80170b92 0xb6c0c9833912ed 0x2c3c39543398906) (w 0x154c2a080e10046 0x281c32584b70cda 0xbb419c80e908d6 0x172401080370092)))) (q (q (q (w 0x15f416d8161002e 0x1714640831487d3 0x3a40e682630432 0xdc02482ed0672) (w 0x58400b85c90042 0x103e1f4857d05b6 0x1356342855d0d11 0x1e6423d8b910c51)) (q (w 0xbec0768795104e 0x181426a85e70b26 0x12dc22b864105b6 0xce42078541096a) (w 0xdc0b0804905da 0x13a600b85c90042 0xcf2282c94512d5 0xbec18280e10572))) (q (q (w 0x13540fb8aa50bf6 0x13a42e2821904c6 0x150425b84b50c82 0x124176833901d2) (w 0x5c2e48021006e 0xfa42be82db02c2 0x4cc68e4021881e 0x1ae44958913039a)) (q (w 0x843348847144a 0xbb419c80e907d2 0x172400e803702c2 0x5e2be82db002e) (w 0x17e433486a30d09 0xf042ce846e8043 0x2fdc18a80210b8a 0x17e433482190afa))))) (q (q (q (q (w 0x17e433484d48043 0x114c2544037803e 0x14442cf83db083e 0x5440ac84cb157a) (w 0x7c00b85810272 0x8642be89fd1816 0x26c05c806c8093 0x1864288841f08a6)) (q (w 0x167c1ed82190b8a 0x1b660580170afa 0x26e32586a70629 0x7c55e84c500d9) (w 0x33aa036c2630092 0x2e6265832b1246 0x20fc070c34d1119 0xc4c49186ab096e))) (q (q (w 0x14645bd41618432 0xd5463787c30f0a 0xc6588c27111a 0xc0b0817b02f2) (w 0x15f405c85c50c0a 0x98c10c8c0b13fa 0x2e4c43f40b9802e 0x5c024806d0172)) (q (w 0x1261318037003e 0xc5418681510655 0x17f4133891305c2 0x27f42e286190092) (w 0x86400b857d1816 0x12600e8263003e 0x99a036cabd0b31 0x38940f480b98baa)))) (q (q (q (w 0x107a0b0c5c90e16 0x161405681a30ace 0x244c24781970bfa 0x2844189892305c2) (w 0x2af428881610656 0xf0403480170996 0x1f0a056c219003e 0x5e641f888d06aa)) (q (w 0x1e843ef894519fd 0x22b448e417b904e 0x6941c4817902f6 0x16644188de70186) (w 0x1ac42fe85550a9a 0x190c17082ff04ce 0x4d45ec8e250136 0x1bfc2e3894108de))) (q (q (w 0x15f405684c30d76 0xdc00f8219002e 0x1a403183c1003a 0x2b6131804900ca) (w 0x5e61ab8c171795 0x2da20bdc4c50159 0x309c0e6c0e10006 0xf0401b817b002e)) (q (w 0xde1318049015a 0x172472181e918d9 0x2b60e687228093 0x15f403680170782) (w 0x5ee131801f0bfa 0x19a44ec84130d11 0x12400b857d02f6 0x7c2fe8069003a))))))) (q (q (q (q (q (q (w 0x7471280b904c6 0x2e613180690432 0x107420b8adb026d 0x153c0bf80c50152) (w 0xaa404e85590aae 0x1abc32482e104ce 0x244c71883150d6a 0xdc00f80170afa)) (q (w 0x74024806500c6 0x16cc131821900d2 0xc445417b8172 0x201409b42ed90fa) (w 0x65c0bf8ab50736 0x1abc2ac85570a9e 0x5c2be8e310d6a 0x740248063006e))) (q (q (w 0x2e42d9821900d2 0x7c0bd85fd04b2 0x274143430584c6 0x6140c18137036a) (w 0x276131806900c6 0x27417f8bf70399 0xe6c20b846f0e46 0xf0400b857d0b2a)) (q (w 0x98c034801d0092 0x5d4248409d8bfa 0x31e06380c3081a 0x259c0bac34d1069) (w 0xafc040822a8673 0x31c19c877d1042 0x167c40981cf07b6 0x15f40108cdf015a)))) (q (q (q (w 0x19403183c1002e 0x98c034801d0092 0x6dc09b40218bfa 0xbfc0c2818318fe) (w 0xd6c04e80210c92 0x5c05c817b060a 0x1a40318037003e 0x1a3c439402184c6)) (q (w 0x16642cf8029039e 0xc4c48985fd015a 0x86400e80170afa 0xcaa024c0690782) (w 0x12600b804902f2 0x5c19585c71875 0x1c8c34481cc813b 0x104c04e8a110c86))) (q (q (w 0xdc00f8049082a 0x8400b82630782 0x105c2088ab48093 0x161204ec41b083a) (w 0x192456f84890a3e 0xcac2fe8bca815b 0x2b418a8cdf1226 0x7400b8049157a)) (q (w 0x1a401b801f0432 0x582010c02104c6 0x10544c44037957a 0x17242be81610136) (w 0x8401b846f1a1e 0x86400e83c100d2 0x3062010c263003e 0x255a01bc219077e))))) (q (q (q (q (w 0x4941f64049871e 0x1444372409b822a 0xb843a540ad8a0e 0x31e08d89ce8173) (w 0x58642089791095 0x5e65628d630d8d 0x5ee31f86711521 0x126c1d483c9125d)) (q (w 0x16342c486370aee 0xe9422e8ca285ff 0x1e437a86fd0d82 0x169c421430580e6) (w 0x162a19cc605117e 0x21143ec833d95ee 0x36cc420439b9072 0x116c3328d98877f))) (q (q (w 0x1bd40e187130d96 0x9cc41c884503c6 0x15f41df862b052a 0xb046c989eb1086) (w 0xe2c1c48bb31082 0xf5422583d30722 0x241465b43bf8106 0x18ac42686050a86)) (q (w 0x17442d085e714de 0x21041c483bf0b46 0x11c43918bb307a6 0x804041821d0c9a) (w 0xb046c981cf13d6 0x18bc1e48338877f 0x9d41cd43398c56 0x27ac6c983bf0672)))) (q (q (q (w 0x193410e82c10656 0x30d423f42758f36 0x88c2d287108673 0x189c3108d930b5e) (w 0x88e6c385f1108a 0x92e50082b30495 0x21146c38e150446 0x1c2437e86c71aa6)) (q (w 0x4040798839074a 0xf94225824a8447 0x13c446388450446 0x20e408080f30d8e) (w 0x2edc235876c8447 0x5540bf8087011a 0x32521cdc1bb0982 0xefe2b68b650776))) (q (q (w 0x26521edc5f90d11 0xf6c4bf88411b5a 0x183c30686590cc2 0x2d941b2869b0d32) (w 0x15045018b270fb2 0x4c441e88390a4e 0xb041598d8487b7 0x328c2f68033127e)) (q (w 0x18cc331858717ca 0x20f41c788450c62 0x15dc51543e98262 0x20842c389970426) (w 0xe3c16086230c4a 0x1a5c4f2893f0c0a 0x2e84098883d07d2 0x33ea1f4c3651096)))))) (q (q (q (q (q (w 0x1d641df840d864e 0xefe3fb83db184e 0xf6422585f70c51 0x11346c68476881f) (w 0x6cc20788f50716 0xb0415d82b31042 0x198c32d8661136e 0x20f441c88450c66)) (q (w 0x330a0d9c8410262 0x103e513896107fe 0xf1a208c5131cbd 0x5545b343c780d2) (w 0x11e0e380468827 0x31a20dc12d1151 0x6d44d240c7824e 0xfce23483f28953))) (q (q (w 0x247a274c5490cbd 0x148c7054507898a 0x153628688ba8a3f 0x1c02168c6b705a1) (w 0x175c2fb454f88a2 0x155e26088548aab 0x30da1c0c63f0701 0xe3c1fa45858afa)) (q (w 0x162e6148bb487eb 0x12722cac12d16fd 0x2c04500449d8106 0x5266e381488b4b) (w 0xeda2eac1031075 0x87452a43b7961a 0x31414d80ba8baf 0x40c42540bb819a)))) (q (q (q (w 0x7140d2429b8f5e 0x17de00e89128bbb 0x334c00d80130041 0xfac1f3857d1816) (w 0x197e00c82628c6b 0xb566fd82d50c79 0x1b72332c00310e9 0x6b40398be90a6a)) (q (w 0x59c569828d0362 0x6c649f8365152a 0x15ba146c51b0349 0x30f2336c5430d72) (w 0x46462f46838a86 0x1a46229810a8d1f 0x12fc514895b0aea 0x153451646a58372))) (q (q (w 0x4ac4068aeb183e 0xc43b84c30242 0x146c35e86a5110a 0x43443b46a58372) (w 0x28a42a746a78006 0x1abe0dc851b0aea 0x24fc1558abb02d1 0x42c2a780a90fca)) (q (w 0x3b40dc866d114a 0x1e9c28d84630916 0x1a9c442887718b2 0x15b42248afa8a9f) (w 0x3b43d3854f0a7a 0x33bc2458c590712 0x1a9c442887708c6 0xc9a2a7c51b0372))))) (q (q (q (q (w 0x6c642d81b10272 0x1f940d88bbd0f4d 0x14f449284e70312 0x221428d866d114a) (w 0x1a420c4c1b90006 0x17e420f41b188a2 0x25c423b88910712 0x232c330860d0e36)) (q (w 0x227442d86990d36 0x107e1b283f90cee 0x150408587e50152 0x6240d8856d0a4e) (w 0x146c0cc866d114a 0x62600188850372 0x2a40cc841f0fc9 0x370c2aa8628883f))) (q (q (w 0x18341c782b30576 0x139e1b5844b0bc2 0x2b82146c0ed0519 0x107c27384d70e36) (w 0x227442d85d9114a 0xf9c28d86770332 0x6e4054828d07f2 0x22140c484c10f4e)) (q (w 0x2fa4388428d8006 0x107e081833f02d2 0xb6c54b88f70571 0x20b420f8843062e) (w 0x2b4c16082b30576 0x221444e885b127e 0x22943f2841f8006 0x42c2a085710d72)))) (q (q (q (w 0x6e428d81b1051a 0x22140c484c10f4e 0x107c452410b8006 0x42c1f787e50bb2) (w 0x22140c484c10f4e 0x15042b6410b8006 0x22842a7818988a2 0x146c25c86af0d7a)) (q (w 0x6c608588770372 0x130c4a986a51049 0x221408688a10d7a 0x146c08588770362) (w 0x238c69c88a48217 0x42c3c4851b0fca 0xf9c62d8c788217 0x10945bc41b18c82))) (q (q (w 0x97c165428d884e 0x43441342cb84b2 0xa5c2d7441f906a 0x7641e944e78526) (w 0x13a42b941d987aa 0x38c63881908a9f 0x13ac35686b10676 0x31f450284690cde)) (q (w 0x150c2b584e9000e 0x1cf2071c6bb097e 0x12d424a8cc70c82 0xcee2a186bb097e) (w 0xf9c3ed85b318a5 0xcec35d85430d5a 0x1ebc1908cc6892b 0x1f6c07283c48bc3)))))))) (q (q (q (q (q (q (q (w 0xf9c19d849518b6 0x38b219dc543097e 0x2c542f0815d0536 0x6e43c686bb097e) (w 0x21fc00384e90ae6 0x1aec25f85150a16 0xc9c29240078a86 0x1aca24ac4bf0af6)) (q (w 0x331c18386b11012 0x12542a186bb0fb6 0xcec0718543000e 0x38e001887e800f) (w 0x223219dca311be1 0xcec44640e381c6 0x31cc4518ba9116e 0xcee41a80e30986))) (q (q (w 0x2ffc4258515138d 0x125623184bf1a6a 0x10dc292c5271b81 0x118c3f6849516ae) (w 0x228c00388b71036 0x12fc32b85cd18e6 0x1fb224ac8350676 0xea405e85271b82)) (q (w 0x26422b9c007116e 0x328c076829b03d6 0x192422b88f7051e 0xea40ae8573140e) (w 0x181c24a887f11b2 0x173444c8007116e 0x12fc63988a30cae 0x356224ac8350676)))) (q (q (q (w 0x29fc3c681bb0126 0x22dc45184950f5e 0xcec25f800718e6 0xcee41a831f106a) (w 0x1fb224ac1b70ff5 0x1aec2b9c8b7127e 0x15ee19d86550582 0x17860418cff0fd9)) (q (w 0x15ee19d857b0f5e 0x15ec44680070ae5 0x5a2003c33b0582 0xcee04187cf01fa) (w 0xdd22b9c3c30541 0x554446457b84da 0x2d8c67246558006 0x48c08987628d23))) (q (q (w 0x1d8a2f2c5e50d4b 0x1d8a356c08d010e 0x337a361c153029e 0x1b3e16d81230226) (w 0xc8c0c188511201 0x1304383887f0caa 0x1c1c43f8003111a 0x60c1168c408dbb)) (q (w 0x7ac36187630982 0xc8c001888d0dba 0x60a116c70710fe 0x8b40a9808b0982) (w 0x1c1c43f8003111a 0xada116c5e50646 0x11fc23c845b08ba 0x13040308184856f))))) (q (q (q (q (w 0x21fc001888d02a6 0xb6c18843238e0e 0x5746fc83228bcb 0xc8c352818a8647) (w 0x11ac534418b82ba 0x21fa191c4c1029e 0x22ca32ac7070caa 0x6ec3c646a5800e)) (q (w 0x1fb445b893f057e 0x37e436787dc8d87 0x1304361865514a2 0xc446815d1036) (w 0x62c41a870710fe 0x10144a3418b845a 0x8b61c7847f1946 0x1c444f582951755))) (q (q (w 0xe9436383431692 0x20c6de888710a6 0x1c92202c10101e6 0xe3c10e897d00b6) (w 0x20c0b484050106 0x1e1415f893e880b 0x3444781b90fc2 0x3b407e87c31432)) (q (w 0x874202888d12ee 0x362c08c11107e 0xfce1f98c6107c1 0x8b2202c345107d) (w 0x1ec03a817f01da 0xf6c426465580de 0x21245d08c951962 0x1b5a1edc84b0ac6)))) (q (q (q (w 0x1bc32a817f01da 0xea41e88bb30896 0x309c0aa81bb07b6 0x16044228275071e) (w 0x158c424884b1742 0x4c4494884c8cab 0x21245d08655107a 0x199a32ac84b0ac6)) (q (w 0x1df4040844f0a86 0x4c442684630caa 0x212c5d084bd0f36 0x28f2040c5631092) (w 0x1df4040883d071e 0xe244be40818caa 0xb6420d83a90922 0x12e42a185150d06))) (q (q (w 0x1eec25e879b08c6 0x31ec2e1441b86a6 0x8a21e6c3a9079a 0x25d414a8487079e) (w 0xf343a684fd11ea 0xd4c1a183510ba6 0x372430284270fe2 0x20f420d883f1756)) (q (w 0x8742c08839108a 0xb0404088430bd2 0x7043ac43cd8c9a 0x1df42548543184e) (w 0x12413a8a3d09da 0x1c8c2f487f7071e 0x2041a987bb08e2 0x2dc20e0c843079a)))))) (q (q (q (q (q (w 0x4143f888f51ab6 0xd441a18d231b92 0x21140e0884d0cb6 0xb0404085e91072) (w 0xe46ec879a820b 0xe43cd80830383 0x20c0e0883e879b 0x1e6c2618c3b01ca)) (q (w 0x1012072c8490072 0x204072884d0262 0x3964218105107a 0x70604085e90c5d) (w 0x29c14488d50ed9 0x69438b804f0146 0xd0c1a886c70342 0x3cc27684d307ca))) (q (q (w 0x255c6dc80ed1616 0x20e442287f717e6 0x25cc0dc80810bd2 0x1df401c879b17e6) (w 0x704226844b089e 0xb04040858112fe 0xe6082884901ca 0x125a072caf70ea1)) (q (w 0x87c5d541058792 0xb7441e41c18bd2 0x7043f88d9b1b0e 0x2a6c1a183511b92) (w 0x17a441c8b210712 0x29020e0c0810072 0x20f412e883f027a 0x2ac46c38d5b12ea)))) (q (q (q (w 0x366c32e884513d6 0x15e459a8b851072 0xe40e0879b0582 0xd0c5d580810bd2) (w 0x1e6c16080831b7a 0x210401cc0810382 0x7061ce84908103 0x373a10fc9671041)) (q (w 0x21c4576884d0d76 0x210c4a78d011082 0x18aa1cec94f1a16 0xf344104405935a) (w 0x1fe4426439d873a 0x20fc25f8764879b 0x1aec1e6441b873a 0x20fc25f8d010836))) (q (q (w 0xea44cb43cd873a 0x1df4224881f140a 0x20f41e6884110da 0xe7441f84bf0262) (w 0x106c35d884d0ac6 0x12a607681a4890f 0x15b450180a91952 0x13e43dd81b9090e)) (q (w 0x21b43be89db09da 0x158c25f83cd1082 0x1aec4268131107a 0xe761ce883f0836) (w 0xf3639c84a71815 0x23d220dc157051d 0x80c42644879b86 0x134c1398b868407))))) (q (q (q (q (w 0x275406b81011a46 0x211432d8bf30bd2 0x21241f4838f1072 0x6cc34b43e9873a) (w 0x2104687860506ca 0x4c441e821d07d2 0x1f644268203107e 0xfa413a882087d3)) (q (w 0x20fc098883d02ba 0xe74424884d0406 0xeec2a08c948407 0x1df40dd83be87d3) (w 0xe744248ba10bae 0x21245d081550102 0x80c3cd884d073a 0x1eec0db82b4877f))) (q (q (w 0x13041a98bc70d7e 0x80c3cd839d109a 0x212a15ac3bf1096 0x1db21dfc3bf0be6) (w 0xefc41f45638432 0xb7454c42b5856a 0xefe092817f007e 0x20fc5d083451095)) (q (w 0x2446418182868b 0x2f0450983c10eda 0x84c3b7890b02aa 0x1e6c61382b51042) (w 0x383c46145f38406 0x1e6c485831306b6 0xad441082130406 0x17cc5d0884b107e)))) (q (q (q (w 0x1956426839d1092 0x2440928c8f030d 0x1c8c42586551546 0x212461385f31742) (w 0xad44858821073a 0x100a101c2030f36 0x123a15ac5c903d2 0x13b406b838911e6)) (q (w 0xc42585e91552 0x212441f8ba10e46 0x1aac25b45f3873a 0x17cc1e08655870e) (w 0x80c0e781e70eda 0xe743fb82b51082 0x282c2608d608be7 0xf043b68091047a))) (q (q (w 0x17cc15a839d0caa 0x248c188864705c6 0x1fdc00782130626 0x36ac11e46ab8406) (w 0x212c436877d0126 0x21042f986ab1742 0x3c1ce8849056a 0x191c49183130fee)) (q (w 0x80c18882e105c6 0x14544ff45f38426 0x212c0768a9b0372 0x20fc5d087231a52) (w 0x2ec2355c39d1092 0x19541e0876d011e 0xaac162877d0d56 0x248c3fb800f06ea))))))) (q (q (q (q (q (q (w 0xc4c1ad82e30c8e 0xe743ec85f30f36 0x17ce10982030622 0x91c0f482150ed9) (w 0xb8c2f985c91932 0x1fdc188800f0c8e 0x3482007c2130406 0xb2413f8095007e)) (q (w 0x7a415a823f1912 0x302c2e480691c92 0x2a9c3cd40958426 0x3c09c8091011e) (w 0x2e84432884a842b 0x1df4627879b02aa 0x84c11e82ab0592 0x3c04a88410272))) (q (q (w 0xe7442487f70406 0x2a8c0b3879a847f 0x4e411f806f042a 0x17a44254215801e) (w 0x212441f8ba105fe 0x564147423f873a 0x79c09c823f1882 0x21041098215039e)) (q (w 0x1fdc101800f012a 0x186425686b4812b 0x191c170826719ca 0x2544898ca10c86) (w 0x3c10982030fee 0x30c56587ba801f 0x90438a804301f2 0x211415582bb0566)))) (q (q (q (w 0x211c42540959072 0x25431585e901f3 0x18641538267065a 0x58c00987f70c0a) (w 0x2560b3807300de 0x25469884ad1221 0xc5409c8c4f0efa 0x1fdc0bd89131c8e)) (q (w 0x242c3cd82130406 0x2d3a04ac00f043a 0xa5c19781a98352 0xb1463780bf06ea) (w 0x1df42278c4f00fe 0x211404a82691926 0x1e6c10982030d1a 0x256007821d1216))) (q (q (w 0xa5c19782770351 0x31bc06080bf06ea 0x113c627807f058a 0x6a671886b4817f) (w 0xd8430a85ed143d 0x33441ba87610ea2 0x168c41c88450fb2 0x242c3cd82030d1a)) (q (w 0x211a0f3c00f043a 0x17a44258215920a 0x79e10181e70c56 0x1fdc1438913108d) (w 0x80c00782350472 0x25fc1e78b2e848f 0x91c2f386290b1a 0x212c42b87bb0146))))) (q (q (q (q (w 0x1c4437a834303be 0x4ec66886c10d9a 0x2fc3be8839027e 0x1a3410e890b0f36) (w 0xaec04a88450406 0x210401381e70566 0x10c41994277801e 0x1c443a88615085e)) (q (w 0x1f6466882770ec2 0x21140f382bb0566 0x80c34685a31072 0x3c10e890b0f36) (w 0x212a0f3c841004e 0x163406b85e7048e 0xc144bf802703be 0x25cc051883902ce))) (q (q (w 0x2540b18c2d107a 0x210405f877d03ce 0x3c10e890b0f36 0x2e7442282030d1a) (w 0x80c616883d12fe 0x9cc51742779082 0xad615d85ed0c5e 0xacc0d6836b0161)) (q (w 0x1b041ba80d31a12 0x3e20d6c6db06ba 0x6b437a81df01ae 0x1cc0b18839108a) (w 0x3e64208167056a 0x20f40518cef0c39 0x3e41c4897f009a 0xc1c3ec816301da)))) (q (q (q (w 0x8d411d81e704ee 0x2fc3be8027012a 0x874485879b1082 0x2114101868d001e) (w 0x1cc421183b8812b 0x57c27883d307ae 0xc1431b8b98835b 0x79e0b48ca300f2)) (q (w 0x11d20d6c13f0359 0x189c42583d1048e 0xdd42c680d70bce 0x25cc3be85f7014e) (w 0x59c1828b990aee 0x124c0d680f906b6 0x25fc0f381010b46 0x29c4616883d1072))) (q (q (w 0x1a3442080bf012a 0x242c3cd8203108a 0x77a07cc21d001e 0x59c18280f9056a) (w 0x20e40f38101035a 0x25fc42084930b46 0x2545388c2d107a 0x874007890b0f36)) (q (w 0xc5204ac7d90406 0x3e6538876d05c6 0x2b4c1ba8be90ea1 0x4e42f887d902ce) (w 0x391c15583150c56 0x7bc649808f0482 0x20e442287f701f2 0x1bc441e8c2f0b92)))))) (q (q (q (q (q (w 0x242c3cd8c6f0efa 0x343c302800f043a 0x3e61098203012a 0x6e44e884a902d1) (w 0x29c3b6824100de 0x17dc0f48c930592 0x17241a987bb01f2 0x31bc3be8617185e)) (q (w 0x3c10e890b0f36 0x80c04a8d0f0c0a 0x12ac18a40f98426 0x391c5488959035b) (w 0x212c39f86691226 0x15f460585c901f2 0x84c10187f7012a 0x36ac0f48240812b))) (q (q (w 0x31bc1708e470efa 0x334c3028a49066e 0x15f468785c90c6a 0x84c04a87230fee) (w 0x73c11f40f98406 0x334c52482411bae 0x2fc3be82c9107e 0x3e442088450d1a)) (q (w 0x3c10e890b0f36 0x8d61018213012a 0x73c120806f1bb1 0xb2411a85770b12) (w 0x2e8442585e9107e 0x2fc3be8213012a 0x242c3cd80f91082 0x80c346800f043a)))) (q (q (q (w 0x8d6422839d1092 0x112c1e78cff194d 0x5242938d5b188a 0x21145c281610726) (w 0x17a43cd868d1072 0x9320b0c84b1082 0x4e40b086370aee 0x5ec4898e47062a)) (q (w 0x20fc5d087f7046a 0x242c1018213012a 0xe74424821d001e 0x1eac27e417b81f2) (w 0xdac1d483870c0a 0x126424d84cf06a6 0x18c431b858312ea 0xaa405b83c2846b))) (q (q (w 0xe044b485b300d2 0x5842bb8234816f 0xc5409c823f016e 0x212c41f80031072) (w 0x1df410980951742 0x1e6c07c8841017e 0x2124346821d1216 0x5ec11c8845073a)) (q (w 0x80c3fb8913001e 0x2cc30c82a8816f 0x191c170869104ce 0x1fdc48980b70c86) (w 0x2fc3be8213012a 0x1a3410e890b0f36 0x5ec11c88450406 0x1aac3ec40b7801e))))) (q (q (q (q (w 0x211405f877d016e 0x874485879b0d1a 0x3e0078203012a 0x190422b8bad0d69) (w 0x3c01c8820812b 0x2af464b83e0816f 0xcb422b8982817f 0x8041c08ce512b2)) (q (w 0x168c0e781f5044e 0x25a44ac40f98afa 0x20e43fe416184ce 0x20fc41080b70b46) (w 0x23c20bdc79b001e 0x126c24b807b0a56 0x381c40183d319ce 0x252c3b68389019e))) (q (q (w 0xf0c1f38421129a 0x16f42df83a90432 0x15f44108839108a 0x20fc5d0800f0e46) (w 0x2a8a113c39d1092 0x32dc71881731262 0xdc04d843d16c6 0x57411385b70afa)) (q (w 0x1c8c1d4809502f6 0x20fc3fb80b71082 0x14fc35a40378406 0x4c0a880211c62) (w 0x16dc01b83c30036 0x5ec0ae8203044e 0x24ea01bc0b71082 0x58433780bf0582)))) (q (q (q (w 0x20843b684671392 0x1fdc101800f0e46 0x171410c82170402 0x2dc420857d006e) (w 0x25a40fa80be812b 0x1bca05fc7f70cde 0x5ec09283e1184e 0x2dc4208723012a)) (q (w 0x119426e848e82e7 0xe8405f86b502e6 0x5ec1018095024a 0xdc2e282170e46) (w 0x25605b88410afa 0x123c0fa84ed0f7d 0x1ad4320865912d2 0x2fe3fb83a10a8a))) (q (q (w 0x1ec03a8d1103c5 0x9a416082250452 0x1db4067846702c2 0x86404a809b017e) (w 0xdc2e28201042e 0x208410188390fee 0x5ec2be8ba11096 0xe7400788490e46)) (q (w 0x1b201bc0b71082 0x272433783e10bfa 0x15f410c85b50eda 0x13aa036c2030c2e) (w 0x297428382e50322 0x1db43be8087184e 0x1b471889c918de 0x15f43fb816104b2))))))))) (q (q (q (q (q (q (q (q (w 0x181405b88410e46 0x80c01b86170c32 0xc52036c17b1546 0x1b432484670ac6) (w 0x1b6391817b1546 0x166420c8c271cad 0x387407c40758742 0x4e40b7849b009a)) (q (w 0x1d42da8315061a 0x115c23283e1013a 0x208442287f70c92 0x49441f86050afa) (w 0x210439183a102f6 0x4c1e1800f016e 0x80c01b861700da 0xdc613848c806f))) (q (q (w 0x1c8c03681250742 0xde05b884102f6 0x13641086f10101 0x20f41ce82751091) (w 0x3c4108037009a 0x1ad42dd85b0809b 0x32c453486410c92 0x1340aa8c270a86)) (q (w 0x87a01bc0370406 0x3e007803706b6 0x108445682bd14c9 0xde2768b650a36) (w 0xe6c48585d70ef9 0xe74007811d146a 0x1360db84c102aa 0x175c2b6881f0ef9)))) (q (q (q (w 0x337c1f9890b0a32 0xc9c324804d0eda 0xc8c65881b7177a 0xe743fb81550982) (w 0x1b62698338809b 0x1b411183c90495 0xddc41c884509a6 0x112c1d683d480db)) (q (w 0x40409f8cd100da 0x1d641c816902ce 0xeb42d78ced0411 0x11e2040c6090896) (w 0x2044a384d300da 0x1cc5f486cd0e12 0x9d4569807500f2 0x354c420804d0f36))) (q (q (w 0x20e4422854306ee 0x1eec23887231086 0xe74424800f06a6 0xf6c21f85d8809b) (w 0x1c8c425800f11ba 0x237a036c04d08e2 0x212c03686b9006e 0x13dc4b84037809a)) (q (w 0x18cc47a871f0366 0x23445a1852d0a6a 0x2a1c15d82b3178a 0x210c41c8845127e) (w 0x27941b284710e46 0xde0078037109a 0x1f62026c11d1c6d 0x4c41a24037806e))))) (q (q (q (q (w 0xdc1ce8849107a 0x1cdc0bc837c80db 0x2d142678ca709fa 0x1b441c88450e42) (w 0x97441f83af144e 0x3c4218037107a 0x206262893c80eb 0xe241b5835309f9)) (q (w 0x211403a879b0102 0x2e8442584cf1072 0x97441f83af144e 0xe744248037107a) (w 0x14da03ac00f1086 0x1c5c3a7867b06fa 0x20615982c111ea 0x18bc315844d1b35))) (q (q (w 0x197433c8bc30102 0x3b458b40818c62 0x2d3c4c3824f107e 0x29ec41c88450e2a) (w 0x24a442583510686 0xdc41e806d109a 0x21c416c883e812b 0x1c9c2d2409d8752)) (q (w 0x2541ba82b30756 0x1e6c040867f0bde 0x20e442283530b1e 0x24a442583510686) (w 0x149c04e80751086 0xdc41e806d109a 0xa442d74075801e 0x20627383750516)))) (q (q (q (w 0x24a4425896f00e9 0xdc41e806d109a 0x2c406981ae80eb 0x313c0398be90842) (w 0x169438a86df078a 0x59c1a1808106a2 0x24a41d4884b02c6 0x1a0c25781390fb2)) (q (w 0x97461684b90a86 0x3c4218839108a 0x1b44268037107a 0x290204ac79b00ea) (w 0x27600788431bae 0x16b430282010351 0x1d404e40b18b52 0x25604a883f0f36))) (q (q (w 0x12f441f800f10e1 0x27601b883d012a 0x236422f835109bd 0xfe4420809d092e) (w 0x14fc2a283e105ca 0x213400788431072 0x20fc262807500da 0x25425e8ba11096)) (q (w 0xe744248037107a 0x259c1a18d12813b 0x16b4058860b06b6 0x4e458c8351175e) (w 0xebc45c8a410c6e 0x1d4036884d108a 0x3c421809d107e 0x25425e8ba11096)))))) (q (q (q (q (q (w 0xe744248037107a 0x494048818280db 0x1fdc410890b153a 0xdc41e806d08ce) (w 0xefc2408c8480eb 0x1df40dd881f0ada 0x131423285d10bae 0x8742318ba11096)) (q (w 0xe4420839d1092 0x126c293813900ea 0x118c41f8457092e 0xdc41e84c500da) (w 0x20fc0078871001e 0xdc41e806d08c6 0x1e6c22b8e208073 0x118c0078843107e))) (q (q (w 0xe401b883d00da 0x167c0f785d0801f 0x20436540378b32 0x1b628a8c4c8073) (w 0x11ea03ac3ef1719 0x11046d84095928e 0x142428b8b4c813b 0x14fc2a28b4c8163)) (q (w 0x2fe0068872816f 0x2b62069c11b166d 0x19bc35840f99666 0x5be08686648263) (w 0x5a40768e1f0181 0x28203fc2c500fe 0xc613c819b0062 0x27d2050cc3904c5)))) (q (q (q (w 0x14440e0417391da 0x5ee51f800e82f3 0x1d20c8c2db1775 0x46413140758a8e) (w 0x151c63e41198256 0x6a60ac841a8337 0x223a0d7c1030d91 0xc3e041b38eae)) (q (w 0xc43b41c18f86 0x62c3d741f5910a 0x80e35388848317 0x3a0b7c16f1105) (w 0x2d2c3d04217869a 0xe8420c8bca843f 0x171c2be8e57129a 0x89e00b82168447))) (q (q (w 0x15f44e4822304c5 0x260048358846b 0x1ac211cc60316ed 0x128c24f830f0c9e) (w 0x5844b489130c92 0x8ee2e3857d1c4a 0x278a11fce2502c1 0x34046058009079a)) (q (w 0x171c2be831f0426 0x92e18484e2848f 0x2cc4171846b17f9 0x9362e3857d0392) (w 0x7e41f380130ae5 0x2f2c1ab894b0506 0x1a127c5c70afa 0xd34003425d842e))))) (q (q (q (q (w 0x9de00b825c84eb 0x64154c6bd1ba5 0x2f2c14181f90bf2 0xad61dd8357002e) (w 0x9da0d6c6490359 0xc2425a42b5856a 0x8ec6198a370d42 0x15f42e385bd0b82)) (q (w 0x12fc1258a368477 0x17042de823b0542 0x2f2c1ab8283056a 0x8ee2e3801d0afa) (w 0x3a450a82570471 0xeec255801919c6 0x28dc181830913fa 0x5c2e3857d1866))) (q (q (w 0x12fc51b85db0352 0x171c2be81a9073e 0xe7c00c40e98476 0x96435e86748497) (w 0x11ac20a864b16ee 0x2af412582630746 0x30cc51b8301064e 0x3a411d80170392)) (q (w 0x16f41dd89410b7e 0x92e25f857d0b8e 0x95c561869d1429 0x15f42cd8b77049a) (w 0x93661980170b8e 0x8e415082571429 0x93420a86bd1876 0x92c25f8c3309c6)))) (q (q (q (w 0x171c2be823b01d2 0x5451040e9802e 0x8ee11a864b08de 0x13845e9830107de) (w 0x96450a85850c3e 0x15f435e823904ae 0x30cc00b85c7146e 0x8d4510424b882a)) (q (w 0x187c2708bd307ce 0x12c12b8259142a 0x1af4125859b16ee 0x5c2e38c330afa) (w 0x93a025cc330d76 0x88c1f5846f047e 0x742e3857d1296 0x2f2c14181f9002a))) (q (q (w 0x8ea111c357002e 0xfbc11c82590cea 0x86418083c307ce 0x12c2df85bd1282) (w 0x30cc51b86bd0446 0x12e00b85c70afa 0x21cc10cc10312ed 0xa441487a30986)) (q (w 0x3a402582770992 0x12e1238017001e 0x191c40784a70011 0x3354351830d0013) (w 0x204466b8213063e 0x2418940e98b96 0x335c109831f061a 0x110c05e40098b96))))))) (q (q (q (q (q (q (w 0x285440786451902 0x172c0748009054a 0x226c53e87e2817b 0xbd40e788c91106) (w 0x1af400384c3071a 0x28544078647017a 0x335c00480e9054a 0x172c0258811063e)) (q (w 0x204435e825c817b 0x2f605e80e98b96 0x91402180c50599 0x1dbc0b6817119be) (w 0x5b6109801d0806 0x56c06d8a9701d1 0xf0c21a844102da 0x335c0048069094e))) (q (q (w 0x233c66485cb063e 0x84c05e89111a1a 0x15d2004c5cb063e 0x146c34540bd88a6) (w 0x56e1a5800e81d3 0x1e8a06fc12701bd 0x270c0638801193e 0x2c5432b80df0f62)) (q (w 0x12c61f801d0636 0x3a06fc2170012 0xd4438b416d8fba 0x5b40768bf28447) (w 0x87c1a68933046b 0xd4c3e240df81be 0x3c16d8ba30473 0x37c3d28321069a)))) (q (q (q (w 0x73c4c840df8096 0xe3c5f980d701da 0x87c3d282170477 0x12c06f84c30992) (w 0x8fe206856c81bf 0x91e16d831b1259 0x91c415823b104d 0xae464684068477)) (q (w 0xd34007823b1386 0x2aaa11dc0090096 0x27e45ad424789f2 0x4bc3ee424b880e) (w 0xb3c61f824b04c6 0x26aa126c31b0986 0x267c09980db120a 0x12c160824d1386))) (q (q (w 0x8ec06f815d0012 0x93e1238826849b 0x30fc1258bd10fb9 0x20ac3dc824f0986) (w 0x24025831b049a 0x37e10b823b01be 0x3c16080831a75 0x85c10c8874842f)) (q (w 0xe3c2ea4217801e 0x1ee4413851b0433 0x3c35e82171056 0x15d42298c1a842f) (w 0x146c68a81b912b6 0x1e4425f82a903ae 0x85c0c987990f4a 0x944004804b001e))))) (q (q (q (q (w 0x85e06f80070d7a 0xc6c68b8ab90381 0x1af4004804b042e 0x1f4a10bc0df000e) (w 0x267c17b813301b6 0x94418d82db0332 0x3044439423b96fa 0x92e24188830326)) (q (w 0x12c10b823b02b5 0x56e06f80070012 0x7f441483791105 0x83c58a80ed001e) (w 0x56c2618c1d0a26 0x12c06f80070d7a 0x6a405040098012 0x2861a587b88097))) (q (q (w 0x1e4206fc2e71325 0x142c00c415b86a6 0x13cc5ff41fd8a32 0x1f040948abe841f) (w 0x8ee3fa88f4842f 0x5fc02680870709 0x93e2f48b12849b 0x97623184bb0911)) (q (w 0x1baa13bc0030fc1 0x17a41278bf308e6 0xa960a98262849f 0x341215ac06f1bdd) (w 0xa3c48742bd9ae2 0x144c00c801f0046 0xa943ac428f8a2e 0xa940a78758854b)))) (q (q (q (w 0xa962328398829f 0x209a167c5230349 0x27441c142e5871e 0x6454241fd83fa) (w 0xbfe3ce88348033 0x32c062827d015d 0x9f600f865e815f 0x9f205fc0bf1105)) (q (w 0x6e405e40238046 0x28a44ad8022817b 0x313213ec1b9017a 0x198429c430188a6) (w 0x185c2a489428607 0xcb61a389d48613 0x8a00cc01f0031 0x8a199c50d0a3a))) (q (q (w 0x2f42b7880d0a7e 0xc96192800e817b 0x366a19bc05b1ca1 0xce6315862f07fa) (w 0x19421a2c5150d1d 0x2af424443478d7a 0xccc55e825c86af 0x233421f894284bb)) (q (w 0xa9c06143338a92 0xa9e552800e8187 0x18e431b8d331345 0x334460243598206) (w 0xe060958c0e86fb 0x38aa1c1c003083d 0x2a840bf42a5854a 0xe1e056848a870b)))))) (q (q (q (q (q (w 0x3a1c6c8ff001d 0xbfc1a6812d825a 0x1ac50e43938cee 0x5545de8d61096a) (w 0xbde17b800e80d7 0x2bca08fc11f001d 0x3a1ccc3ef0a8e 0xb7c00742db85b6)) (q (w 0x131c62a88da85bf 0xe6e007864d11c2 0x18b21cec99f001d 0xdd21cfc60f1606) (w 0x43443c43a39c36 0x79400743ab9156 0xbd617a800e83cb 0x3a17cc2f9001d))) (q (q (w 0xc6c00743ad917a 0x49e093800e8637 0x3a17dc2fb001d 0xb9c09a42fd85fa) (w 0x4a6094800e826b 0x3a09bc2e7026d 0x44c0074117822e 0x46e08d800e8227)) (q (w 0x3a091c123001d 0x7ac007412f825e 0xc5e18b800e83d7 0x3a18cc319001d) (w 0x7cc00741ed83da 0x7de0fb800e83e7 0x7e2195c2e70655 0xb9c0ff41f985ce)))) (q (q (q (w 0xee64c6800e83ff 0x3a1dfc9a7001d 0x277400743c392be 0xf3653a800e878b) (w 0x3a1e9cb09001d 0x2f4400743db95fe 0xfbe5b5800e87c3 0x3a1f9c407001d)) (q (w 0x317400743fd979e 0x101e369800e8807 0x3a206ca97001d 0x2efc007441599c2) (w 0x107e5b6800e8837 0x3a211c2e71949 0x34bc007443194c2 0x11be531800e8887))) (q (q (w 0x3a239cde5001d 0xb9c45644759112 0x122638e800e8903 0x3a246ccaf001d) (w 0x28e4007449791fa 0x126e47c800e8933 0x3a24fc917001d 0xb9c5bb44a38b2e)) (q (w 0x12ae6f1800e8953 0x3972132c2e704c9 0x165400744bd85ce 0x134e3ae800e898f) (w 0xa2168c2d1001d 0x23ec007402985ce 0xa6e173829a89bf 0x3a270cd1d001d))))) (q (q (q (q (w 0xae400740c7818e 0x116622c800e8573 0x3a00bc017001d 0x1b3c00744e78bca) (w 0x6460c8800e89d7 0x3a278c937001d 0x294c007418b8316 0x34e069800e89e7)) (q (w 0x383210bc217001d 0xfc400742e785ce 0x3e572800e87e3 0xe5e1cb8927141d) (w 0x13de23d863b1345 0x21da017c02f005a 0xe6227ec87d0012 0x22c46ce45078982))) (q (q (w 0x1a6431888cb076e 0x143634d860f0c1a 0x206228ec64d0bad 0x3682291c6850bce) (w 0x18ac6ad832f1606 0x1eac5bc8a871a46 0x8c410d452b8cb6 0x8c60c2831100ce)) (q (w 0x18fc3228b470b85 0xeec2a489990c2e 0x15260868e588a8f 0x221213bc2770fbd) (w 0xbf227ec4fd0006 0x1fc447a4563839e 0x31a46e48297084e 0x2c4447a44278bd2)))) (q (q (q (w 0x15ce2f48d871a5a 0xd5e25c846306ad 0x2cfa290c4c50a41 0x357c54080db187a) (w 0x12e4616854308c6 0x88e1a182228b07 0x2af22c2c3190759 0x12e46778c29064e)) (q (w 0x6ec20d458f88c6 0x153e2a1854e8837 0x14de38c87490a6d 0x12ce2598553096d) (w 0x223a2a9c0710455 0xc845dc87e1127e 0x2f5c3c28829057e 0x223200ac0150122))) (q (q (w 0x13cc3e1835504a2 0x223215fc013023a 0x6dc3e1825106a6 0x132419482bf030e) (w 0x1f0c074888c857f 0x223a074c34b069a 0x16563f083299372 0x165e41483211772)) (q (w 0x94407042bf857e 0x5600a82be81c3 0xc42070c0e11115 0x223c20982db15ba) (w 0x221407083211772 0x220c44580150012 0x34042cb888a802b 0x5644584c9002a)))))))) (q (q (q (q (q (w 0x1f0a070c5e91419 0xf3419442bf8696 0x20a420983b903e6 0x201c0b68123091a) (w 0x119400c43218fc2 0x218c1c3401988ce 0xea40b9882d1496 0x150c2a08bcd106e)) (q (w 0x118c4df81550a4e 0x30143dc43298972 0xf843a981390256 0xe1e5f78a07179a) (w 0xf0420f83810141 0xe1c1d48173105a 0xca43cc84b90fe6 0x5cc2938c4282e7))) (q (q (w 0x5ce07683290f32 0x5cc41b89811859 0x5ce194879901da 0x122c194c51505fd) (w 0x5cc23184b91502 0x20a45ae87d682e7 0x2d4057438182e6 0x6ec0908125010e)) (q (w 0x1fcc1c087990136 0xc6204dc45107ce 0x5cc4148383069a 0x2be0dd809b030e) (w 0x6043dc834b1215 0x26c057808d1542 0x1514174409b8376 0x20a41c1809b00da)))) (q (q (q (w 0x21ea04dc45102e6 0x20a4228806d0a8a 0x43417f40af82e6 0x26c3cc80af030f) (w 0xe0a04dc1731052 0x2be0b988290f3a 0xe4c248838917cd 0xe12174c3830f32)) (q (w 0x28ec415806f138a 0x15b4224862f0bd2 0x48416e81b70712 0x20dc2a286e105d2) (w 0x1dec0578515121a 0x5cc41483830136 0x102c00c848a8137 0x26c05683930922))) (q (q (w 0x660b988290706 0x33fc294834d1a05 0x149c53587d71a52 0xe245f3877b00da) (w 0x11c441183810922 0x20a41c1809b015a 0xba60cc801902e6 0x14fc01184170349)) (q (w 0x6dc2ba856d0d7e 0xba43cc812105ba 0x26c056810d0c9a 0x61c00c81731052) (w 0x33fa00cc1731052 0x26e0dc87d71352 0x2b6400b8b451059 0x33fc0a089d700e6))))) (q (q (q (q (w 0x131c41187d71a52 0x66428a809b069a 0x13143cc8471015e 0x5cc41483830032) (w 0x26e02a86d08033 0xf52057c1270735 0x1b9422883af1352 0xaa42b584490e76)) (q (w 0x130c004882d0d7a 0x5cc41480191066 0x1dec4d489f2830f 0xba40dc82fe85d3) (w 0x20cc004882d075e 0x61c0b988290032 0x2bc0db80a0830f 0x6441981870f32))) (q (q (w 0xbfc22982a48143 0x130c49f86e10726 0x20dc00c8833106a 0x15b42b786bd0d76) (w 0x6441984c30142 0x144c19440a18fae 0x33f40b140a18142 0x6441987d70282)) (q (w 0x20cc6f481731052 0x242e740af8032 0x61e00c883315d6 0x149c0048ba51059) (w 0x20cc05788350142 0x1e62057c8370032 0x124407689ef1a52 0x14fc3eb80ad157a)))) (q (q (q (w 0x20a40c380af0a8a 0x20cc26180a102e6 0x1aec0ea40ad8032 0x20a40508527015a) (w 0x20cc004882d02e6 0x37043eb40198032 0x2b602d8d128143 0x1b92057c2bb1c65)) (q (w 0x15ac2748c530362 0x5ce2a184bf00ea 0x1dec4d4844f0ccd 0x15c41a987b90372) (w 0x13043cc85d11cce 0x314c31f86410362 0x5cc2a188e3106a 0x1dea0c3c5a307ce))) (q (q (w 0x13a4228856700fe 0x32fc62741d58892 0x1dec0808a9506a2 0x15c40dc88930fae) (w 0x150c411882f03aa 0x31220eac019104e 0x150c0ea87990982 0x61c03a86e505fe)) (w 0x1d647188350b46 0x6ec1cc81890dc9 0x1878982 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,548888),(3,16913473660),(4,2040039),(6,7895661374394757095449),(7,8117540287063797243956),(8,88255274419400942389723140),(10,117658012811350),(11,15504023604),(12,14295564328),(14,163),(15,119860593524871),(16,631419243951217368774187565188),(17,14631420108),(18,702641815212294172),(20,1139537709519003701),(23,3136185197056112009221),(24,147341873160205),(27,74962108715263623284949125),(28,14352044327536079355948),(30,139649050722388),(35,896314743211597958),(36,59380406648917),(37,8523368657784918917252),(38,65287897924442826694860933),(48,7969961814927749488775),(51,7969822193993922060423),(53,69521425955105633947943065),(54,8191327263358501232785),(58,633902377584714829244010389544),(62,22542404493329),(63,8117288054689613684753),(64,6912786479),(66,968375086095581316),(74,262468980880201815603684622340),(77,15089756444153048276996),(78,15436669071),(80,756674563299590184),(85,112710479192197),(86,32039153918680209994088487),(87,901165),(88,1139532216122589270),(91,1148540514888941654),(92,105015374389413),(93,62871743399174749788635270),(94,77380661285724535068532881),(95,8412679184485817065497),(97,72239811696543703319511174),(99,959348643239198744),(105,9298118361792853803060),(107,68726255288356),(108,1148557008704356527),(111,92367365775400),(112,68726255485013),(113,138552828133500),(114,262468980437421397846769524761),(115,1121521665903853652),(116,1153051261340926005),(117,7748474768760792842387),(122,9371990951566763212966),(124,1703885830509474444964259659137030),(130,423386199232225349),(133,139103657238630),(134,139102516093015),(137,84122639949876),(139,86321663205428),(140,117108525670534),(141,117107988783156),(143,86321931657268),(145,84122639835188),(147,117108257234996),(148,86321663090740),(150,117108525670452),(151,117107988668468),(152,1153061707239350462),(154,7822104116319625445429),(155,7822122130718134927413),(161,495452589698260999),(164,3911164658871674519556),(167,69823657410009289765101700),(173,85772108537880),(176,9408857406568056324258),(182,12349243444),(183,1139536064412590180),(185,633902378322629630940599877672),(186,138549739823144),(188,972894631258914949),(189,138001058529332),(195,5172583967848100330615995620270120),(196,8117540288163107569809),(197,138546787024920),(199,9224371956933029240979),(200,117108995465268),(201,117661972496408),(205,1148538315999994006),(211,9150287705672744869909),(212,14429642884),(213,572025879535018007),(214,968389931717607590),(215,414377898519330841),(216,9261301474976778084557),(217,139652339761278),(222,88255274419395443489398788),(223,218259904036963),(224,117661972529180),(225,213861857525859),(226,16913375373),(228,1044962122311327879),(230,138552828133429),(232,876630),(236,11953940565910712549380),(238,69822255232231323395088406),(239,10773132750418941878276),(240,10773348923201055662084),(241,10773348927599370608644),(242,95119098552372),(243,250089580118368086589477953556),(245,92919806599220),(246,125905424130100),(248,46733941866501),(249,125905692565556),(250,126458200227942),(251,125905155432500),(252,774711505958502453),(253,1026915284316102788),(254,8154388731515140022406),(255,1026915284114505781),(257,1139537163924217958),(258,1040432680938971271),(260,1324083581899038726),(261,1324114368627269638),(263,7969952822025702842501),(266,140204712845360),(267,7822090597270244720668),(268,77380587498685013277712409),(269,1035923583082487942),(271,136903425425432),(272,21104030009140724628202379155176013868),(273,224858517356590),(275,15504023677),(278,269902968825057839341090422788),(280,4726370955357693946451665618149526),(281,37480611536681379645898780),(282,828731057691598900),(284,125354795573348),(285,20771337592412197324946041076980236332),(287,549711876332749448393228689541),(291,563005484463005721),(293,68916667879352900826873909),(294,35893435875760034625076810092987433105),(295,563005484463325237),(296,16980582553),(297,8486475169633473290377),(298,1806001728584532012),(301,67627347927078),(302,76473745600618178522292430),(304,828744803331924062),(305,9798992004),(306,1144053409075879989),(307,102266259734690),(309,69825901404205),(314,16913473589),(315,14363033630),(318,9445723876418997428369),(322,567044850418962585529831628948),(326,69827377635407),(327,139103053758670),(333,9297843628468399939605),(334,1139547059461800056),(336,9371990951566763475142),(337,1040449723772059783),(339,101167016222772),(340,16980582619),(342,37782842955543043096436761),(343,14610298719827592052777),(344,55531511848972),(346,62870489056614781230874633),(347,3911124121526621863942),(348,86321663098932),(350,2190762711011701818879267333161006),(351,117658213859381),(357,12550807720),(358,139650795970704),(359,9334975827192111595660),(360,140204713123892),(362,2474706541639984282934696663859250),(364,122060220833990),(365,1466420),(366,117111142981785),(367,12013690932),(370,954855486757838888),(371,5132024103121443089840327202209845),(373,1567320846287626268),(374,136353804877944),(377,90712930852872),(378,101167016476724),(379,101167016345652),(380,828760198978109492),(381,97867541938228),(382,101166076821556),(383,138549740666920),(384,8191345279406076829841),(385,2576170584953465835903058050564126),(386,10810246937489835237385),(388,9445881522747994726607),(389,56631426015279),(395,12416524340),(396,12416393268),(397,16711622708),(400,8449572657244570042420),(401,140202162200723),(402,136901614182452),(403,120411020517526),(405,1116994423688986677),(406,314474552821514197060259528733),(408,9445881505704490549398),(409,77380661434343326463181007),(411,32039153918681859261530151),(412,267426181756996974043675885612),(413,9297861642866909323289),(414,262468980437353843852358967321),(418,118761551274131),(419,139104932921560),(427,8449599697538193727694),(428,454917993894682649),(430,1751958533391613983),(435,69825297080351),(437,6375989316),(443,8389304397),(444,77380587498685011130130452),(446,119988322805677499877629956),(454,118211795460148),(459,454910295165534213),(460,1148544363515281623),(462,16711196724),(463,69827176300591),(465,69825364361264),(466,14942245541958624911366),(467,32040297639329678275895302),(469,558512881428783188),(470,104465953898548),(472,69823804758733514997424190),(475,38387121438442018643935263),(476,12349374516),(479,16711450676),(481,101165606936628),(482,140754200363060),(483,126458401448087),(489,11007066164),(493,68916889244808475250499636),(494,1567320846287667228),(495,8523669571),(497,1777731),(498,15053020595190753755202),(500,127008023109785),(502,932334193106534532),(503,959348643239198748),(504,828717862948085812),(505,136901949448244),(506,55531511914532),(507,121509860630685),(510,6198813155830515793960),(513,968358592548855860),(514,309518258602149721353516089390),(515,7748326147773932134452),(516,38387305779774816394461188),(518,11342610484),(519,69827377602630),(520,139103053660244),(521,84122774044758),(522,65289927187891973176582196),(525,7969822186296333869108),(527,7859209280796557885492),(529,954848892909838389),(531,2535563674273484960086553321111593),(534,38387453479846891496267846),(536,96217536315444),(537,8523538511),(539,75263823593770421912248452),(541,7637744768020833730696),(545,125904350126132),(547,117659019157544),(556,8449568153646620778548),(566,80273342496798),(567,76473819184907197804101684),(569,10537345076),(570,91269733990452),(576,702645110458195989),(577,117661972627496),(578,1144032512986611838),(579,2576138398512259912545276375973932),(580,127004935634996),(582,15369314356),(586,138549270880309),(587,9408699758040304484404),(588,828752501926993972),(589,101165607051316),(590,3800470679780835139593),(591,1153058409173819444),(593,1139527816062410804),(594,77078245444445487419154622),(596,71335183677961893565497397),(597,10268868660),(598,14966907031),(601,1157543315828686998),(606,9334737104521325355032),(617,6789203543979815764020),(618,139105000063193),(619,52232909922324),(621,1116962534630088791),(623,117110337593396),(624,1031422182813761588),(625,1076479072627450006),(626,122608030015634),(627,101166211055668),(629,7342632892738548441140),(632,136904768684084),(633,7895895596213285339188),(635,3136252766444759228436),(638,1035945576267448422),(639,558512880086581315),(641,2515281261345102890347479655743508),(642,83572547723302),(643,1148544363515273369),(646,172881056715537019474881825422591595552799),(647,1134995627052073013),(654,125902201888785),(655,77380587431177754084917405),(656,7859141726802684354708),(657,9445872513890881675349),(658,122604070166559),(661,4686036005156035575874),(667,311992929939422362203222278210),(668,262472003637517751443241058334),(669,572004987136368665),(675,1148545463832207567),(676,139096341798942),(677,17114800343),(678,77380587557302186171629781),(679,9445881502405955805344),(680,14647097636781151133702),(681,216195324518277127),(682,37480722248663321169739820),(683,9445723875868704972953),(688,69825901150270),(689,101165002293285),(697,2535563674273300546690661021499436),(701,507949),(703,15436906723),(705,1148557007630540962),(706,104463873523764),(709,569517707998579912017085382804),(711,1139536614236266646),(712,9445872504553489498325),(714,139652338729001),(718,1139548160517644493),(746,633901772789227628772026916889),(747,136354810109969),(748,1148557008637190350),(750,9298226487218318581908),(751,10847144905045612494854),(752,1134975281657094169),(753,14647178704324095262724),(763,17114325164),(768,76472970796826986741596322),(783,139654017433774),(822,9408979009258372391072),(825,124259512541371),(833,1148536666665402503),(847,69825901379671),(850,16912449656),(852,454910295165706260),(854,9297848144166682435708),(855,77380587480733291763605588),(866,1769950938648330244),(867,1787965337157812228),(869,1751958533056086060),(870,1823994134176776196),(872,1842008532686258180),(874,954848893044170887),(880,11275468849),(881,3252501),(882,981897982156013608),(883,6789077419549272883263),(884,10847149439983603220503),(887,548905),(891,3219749),(892,3252517),(893,16911867934),(898,3252519),(902,1769972931565568044),(904,1783483730447679532),(905,14352044320389790793794),(906,1819512527466643500),(907,1842030525603495980),(908,14499618272979467206722),(909,307041169708493860410606764060),(911,37480611379034499618013212),(916,3318085),(919,3318087),(921,222108462784558),(922,5704802357),(923,14610298737421724516418),(925,9445872495206566863053),(930,3318109),(933,105015844151461),(934,563009333156831302),(936,1783483730783207455),(937,756685010740740136),(939,139652204838999),(941,307042076661112988414421516332),(949,684627416702812184),(955,15053034108739421585474),(956,1044962119492427926),(960,54429382639636),(974,92369446740008),(975,136347965653033),(981,68727664918605),(986,69827176030239),(987,140204444393656),(996,17114833115),(997,4575220423376289267740),(1002,139652204494896),(1005,140204444549335),(1012,1819524075560099884),(1021,16912711733),(1023,1117012568181407864),(1029,887298197302730884),(1030,1153042465383112864),(1032,140754200363177),(1034,139648446742581),(1035,69827377618992),(1038,1153060607324954784),(1059,140204712845502),(1068,9408668237791386419350),(1070,88520954126366),(1072,11879309343),(1076,14905541226990418739244),(1097,92368640614420),(1103,1153060609606852781),(1116,56631157776466),(1120,507951),(1121,69827377741886),(1122,1117012568382251128),(1125,69825297276990),(1126,9408812373322977894598),(1128,69827176489022),(1129,1153061708313116883),(1131,50583374045204),(1132,60480052568134),(1134,140204713033943),(1135,140754603188444),(1137,17114833116),(1138,88520953921552),(1139,140201960308789),(1141,140754603188460),(1146,262470492037476332793191841836),(1154,1564720),(1155,3252503),(1156,1139529467276009619),(1157,101715093651496),(1161,140200551743650),(1162,1026904286313685016),(1164,139104999956641),(1165,140754468700269),(1168,69825297342526),(1172,17114833109),(1178,65288783381671362859958405),(1180,138548666081304),(1183,8523218975),(1186,83572547723273),(1188,116558702551124),(1189,9298203974172413624516),(1192,9335097462319832735908),(1194,1035947775090065607),(1198,69827176529967),(1200,69827377856604),(1202,1153058409375523029),(1203,507945),(1211,2751668244),(1213,1040450275608510671),(1214,38487470710809),(1216,10133643284),(1219,122407650373614628820762655),(1221,81919790981188),(1230,8560320698774472466596),(1232,756695457309204614),(1236,92368640614409),(1238,37782953658532082238308398),(1240,69825297104947),(1241,139648446742653),(1242,77380587534779236272545940),(1244,8523161631),(1245,1153061709319880894),(1246,968382232652865668),(1247,122060220833945),(1248,8560320698775009263749),(1251,138548935098421),(1252,137454121820307),(1253,62870046267194771252543621),(1254,136904768659609),(1256,121509860581523),(1258,69827377799260),(1259,1677901829),(1263,43985028718597),(1264,972895731307806868),(1267,309517049676330112222436376620),(1268,495452589698629654),(1269,26391030841369),(1270,314474552821487180410968883246),(1272,140754200223928),(1275,139104932765880),(1276,17047216301),(1277,1044962122512515238),(1282,120411020517574),(1283,118761685827731),(1284,1117010915222388856),(1291,17114800281),(1292,17114833053),(1293,1071984270167023791),(1295,7248404528),(1296,76170886956420412948971652),(1297,414377900465856583),(1298,140204712976591),(1305,576949881743031782161312530582),(1306,7969822190145161576581),(1310,4563738641),(1312,56631157776406),(1313,122060220833942),(1314,954810955395833881),(1315,1035944471051493460),(1317,1040450275608535175),(1318,8560320698771720708229),(1319,139102651064468),(1324,1143993478645424169),(1325,60480052453414),(1331,60480052568102),(1333,51682885181459),(1335,69826236964912),(1337,7248150545),(1339,8117310574342186369157),(1340,56631627399206),(1342,69827377684511),(1343,8523669521),(1344,1139529467276443796),(1345,11990775497364351410180),(1347,69827377872958),(1348,138553901416550),(1349,1130533264211607716),(1350,1135032458745126981),(1351,572025877991768095),(1353,1144039658134085701),(1354,507921),(1359,8191345279406278123665),(1366,441403896880578610),(1367,9261238420729274294334),(1368,2150190453584585897409895756611588),(1369,1153061709319749822),(1371,9445872497405791477956),(1376,139104060407987),(1377,1130522268155822230),(1378,22541934731269),(1379,116556756058153),(1380,876592),(1382,124804368728071),(1383,25994340227052891329839108),(1384,140204713017564),(1385,46731324760083),(1386,130307430523052),(1393,117656267702320),(1395,140204713033950),(1396,1126026365982359730),(1397,140754200363221),(1399,454910296977645593),(1400,9372081020809457844379),(1402,8560320698773867970640),(1403,14647097636780345909273),(1404,2751668246),(1406,16913301571),(1409,69827176046639),(1410,463926293533237255),(1411,69825296998447),(1414,7181475876),(1415,140754468577477),(1421,118207835963539),(1422,46731995848709),(1423,56631426277455),(1425,55531578957860),(1426,17046528094),(1427,8523595835),(1428,47831507525657),(1429,56631627014151),(1430,8449599695888791535749),(1432,108312969494662),(1433,22542538678277),(1434,454889953395154949),(1436,7969961796234306707487),(1437,47833453633555),(1438,3221610527),(1440,122604070346814),(1441,69826370846779),(1445,136903425990740),(1446,981902380337037398),(1447,38085074311363110877102110),(1448,74961592143371466978656376),(1449,50583642480708),(1450,9335115471767049961634),(1455,1121517267924459668),(1456,140204713124076),(1460,138552692867125),(1463,131407076245695),(1466,999917878962077831),(1469,8117490718327281189009),(1473,6913040431),(1476,130307430326404),(1477,98531217821736868141105177),(1479,7248584771),(1482,10847149439983603220486),(1483,12027736550504988786756),(1484,88255311515560969450618884),(1485,131407076188294),(1486,6778552365),(1490,69827377815646),(1491,139104932790456),(1497,55531042029576),(1499,8486475169637499846793),(1502,999917878962176153),(1504,7969961822626411495577),(1506,69825901346878),(1508,6198813158030546354216),(1510,972895731307823254),(1514,140204713124060),(1517,69825297277007),(1518,9335115471763895337054),(1519,68726389776452),(1520,1026890540941869143),(1521,50583239294995),(1522,55531914567716),(1524,1787965337627672585),(1525,4697825297),(1527,972895731307823239),(1528,60480052568151),(1530,59380540940324),(1533,8523710511),(1536,1031449123063652486),(1537,1144034166146474110),(1539,9335183030162325938380),(1540,126457864577158),(1542,68727664648262),(1546,139104932896981),(1550,139104932765844),(1552,66498889792906709446082693),(1553,572008835158884401),(1554,222108462858293),(1557,90716488089685),(1558,140202162692246),(1560,4161085457),(1568,118209849376915),(1575,1677901841),(1576,572025879065714719),(1579,9187478468785342161058),(1580,1139528917520195737),(1581,1130525566757953671),(1584,8191327264457945718919),(1585,972895730904801415),(1586,113262516625542),(1587,1134975281656963092),(1588,68726859538473),(1591,901137),(1594,7382630441),(1595,9445881522748464136354),(1596,69521425955105635693084806),(1603,238717171281338376),(1605,7969822188495894134932),(1608,69826236964909),(1610,122060220711065),(1613,14228693133),(1614,69824827088918),(1615,684616970737999896),(1617,55531042127892),(1621,828760199111319572),(1622,46731190542358),(1624,140202162569369),(1625,262470492148156797235449151532),(1626,56630687973398),(1628,69824827088921),(1630,9999425558),(1631,262463237929012188375112933380),(1634,9408915964910768808070),(1635,140204444410040),(1637,954847243776589908),(1638,138555109081141),(1639,6778675277),(1640,14647012049144898576388),(1645,13503584176538181550119),(1646,15717068780756244143063044),(1647,7342632901535245418628),(1651,2150158270770784766324540019195910),(1652,139105000063133),(1653,1148536116573946006),(1654,5369094183),(1655,139102651064516),(1656,67103352950413652806238343),(1659,50033617788953),(1660,2576128491667288936085707345477676),(1663,47830836387848),(1667,9150292209824074612856),(1673,32038674249289998237229062),(1675,139104932782264),(1676,8560329707621182726294),(1677,122060287959187),(1681,69827176529999),(1683,14027202670),(1686,2535563671855448907461402672087084),(1692,8523079697),(1694,1071984270166999175),(1697,968375086901149849),(1698,7969822190145161552008),(1699,69827377815614),(1700,382835107062530056),(1703,65289853400915678338285701),(1704,116561924366485),(1705,68726389776469),(1706,876585),(1707,963883583310864535),(1708,7969961814928219381896),(1711,139102651064453),(1712,8191327264456402321558),(1713,47831507476487),(1717,8523210793),(1721,990900230655549573),(1722,140754200338601),(1726,37782842978067640652152878),(1727,463926292661051433),(1728,97318457409577),(1729,1319612968828518444),(1731,68726725238869),(1733,5756068766866458976280),(1734,60479381307469),(1736,8191322751510926114966),(1737,26391030824985),(1739,14315123785353289572356),(1741,33551491928950896100589612),(1743,90718098743397),(1747,69825901404247),(1748,15053020595190955098178),(1750,32946955232168386186657838),(1754,88859811093664354722414601),(1756,68726255476821),(1757,69825901322327),(1758,55528357437448),(1759,136349911810101),(1760,69825901346847),(1761,8523726907),(1764,7248412713),(1765,104465954127911),(1767,140754200232105),(1770,572016533216993321),(1773,9445881522748531531966),(1774,1153061709319626942),(1776,1044962122512343215),(1782,32040297616812779986280454),(1783,62870489056614781230874760),(1784,69825901346903),(1786,26391030702085),(1792,56628070391815),(1793,126454307012661),(1794,2515291170608368254910175734235177),(1796,69825297104943),(1800,10469416990),(1801,85772107948056),(1803,91812442480665),(1804,56631627538511),(1810,1148545463832322223),(1811,15089733919008555704326),(1813,8043721780620946448424),(1814,1677885457),(1815,69825901289503),(1820,6198808653876867432469),(1821,572017632728301606),(1822,8486204919017993052181),(1824,1026890540740435993),(1829,222109872504885),(1830,92367500075048),(1837,8523825199),(1841,83571406872600),(1843,1044961022799651021),(1845,463918594938707993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753218 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19143418c09095d 0x6dc2b685d11cce 0x3020eac5430982 0x26a42278a730062) (w 0x1b64018c77b1126 0x2a541a887d706ba 0x20bc180877b0dc2 0x113c03f42a58f32)) (q (w 0x5a412c82b480ff 0x6940768117032e 0x1dec054834d0346 0xa942b4856500fe) (w 0x150c1f581d50f32 0x1d435d883505fe 0x168c050883711c6 0xec2ee85a080ff))) (q (q (w 0xfe04c89a1007e 0x18c51086450965 0xfe01f801300be 0x1814165874b0949) (w 0xea404e85a90196 0x6a4259405f8b46 0x18fc322857700be 0x28c0e2894b0b42)) (q (w 0xe64372405f9936 0x17a04cc56508a2 0x174404c81b90032 0x168202fc6bb0b46) (w 0x69413d827f1aa2 0xfc02f80cd1bde 0x6e404c856d0ba2 0x1aec00c82ff0a86)))) (q (q (q (w 0x238c0ae85a300ea 0x1b6430586ca807f 0x1b84417803118de 0xd0c01f80318ef6) (w 0xfe471883506a2 0x19140d28045006d 0x31844668bc90ea6 0x179c283845512aa)) (q (w 0x15b437084490c5e 0x130419181b7030e 0xbfc03f803f0f32 0x238c2d180750d76) (w 0xde05088370a86 0x209a022c1031c59 0x20a402fc0190006 0x20d201bc03700eb))) (q (q (w 0x266471807f844e 0xb5c04ecbe902d1 0x40c22d86610c7a 0x14045ed84788143) (w 0x1c440df80a111ea 0x21a43a2834b0206 0x3822050cb270692 0x11345c5411786c6)) (q (w 0x1cbc05083d90716 0x2c9c001834910d2 0x20bc00b834d022e 0x209c3cc85811046) (w 0x26441b882d0032 0x20b2050c037105a 0xb520c3c037044e 0x1a245ee86590c1a))))) (q (q (q (q (w 0x1a6433089b11196 0x1b941fc85f91c9a 0x13041f48837064e 0x20d42c0882311c6) (w 0x120c0508155030e 0xde00c8037105a 0x17e413386730dc9 0x2862be87f30bf6)) (q (w 0xeec00b8a1b02ea 0x13da0c3c57d0b7a 0x346c26087990206 0xe240e78b31002e) (w 0x149c0c385990b36 0x34f400c8827006e 0x13045de41878afa 0x1c4c6cb81ae837f))) (q (q (w 0x1134119826d004e 0x18a431582e7084a 0x208c41785e70bf2 0x40c26b88350b02) (w 0x13da0d7c019104e 0x16642cd8389039e 0xdf439b41c58206 0x109422680270a72)) (q (w 0x17e40d7862905ce 0x40c26b81c50bce 0x209c41a8823105e 0x179c25441af8032) (w 0x187c22482570c52 0x1dec0dd81890ada 0x6bc3cc84c118de 0x149c1a6883511c6)))) (q (q (q (w 0x18142be8493006e 0x20da0c3c017030e 0x113c1d140998132 0x53a0d7c77b0dc2) (w 0x55426081bb047e 0x12d42db8d60838b 0x1b2c14480a083ab 0xd2419f86f509aa)) (q (w 0x9c1a68011106a 0xc443a982d30c86 0xf041dd85b71882 0x9e00b8581105e) (w 0x1c6c050c5350fad 0x11e41c5834d0696 0x9c25b845708f6 0x135c411882f03aa))) (q (q (w 0x6bc0e287990206 0x5c3f985270132 0x644138187006e 0x1e6419581031302) (w 0x149c3f981af038a 0x26400c8827006e 0x2e5a013c0170012 0x130454f40998e5a)) (q (w 0xac22e85e2830f 0x11fc23b83d707a2 0x15543bb838b089a 0x26b413c87110e2e) (w 0x644138823105e 0x113464888f4835f 0x208c41781af0c52 0x14b43eb41af8c0e)))))) (q (q (q (q (q (w 0x160401b81af006e 0x2bd20d7c027105a 0x2c7c22583890aee 0xdc2e881af06d6) (w 0x6be013882d0c0e 0x1af41548e2b0ad5 0x26b447a883507f2 0x1dec13887d70a5a)) (q (w 0x20bc637862d0c52 0x71625f85271046 0x15ac0dc86bd05fd 0x7143bd84490ada) (w 0x6bc25f80a118de 0x20b430380370a4e 0x181c5a140a1804e 0x96a0d7c35f105a))) (q (q (w 0x716303839f19da 0x1134543875b17f5 0x92441686071046 0x1f5c1b485350a5a) (w 0xdc01381af0142 0x6bc05081c50b02 0x2552050c027105a 0x1904257856b0362)) (q (w 0x14b429a83e4835f 0x2c0c145825a8363 0x179c2e8859883ab 0x20dc47188350cfe) (w 0x89e013864d0142 0x193421285d115e9 0x10a421785a90aee 0x20b401b836b0712)))) (q (q (q (w 0x1aec0b9423f804e 0x5ce0508837004e 0xc401f81b916f5 0x3b41a8834305fe) (w 0x8fc1bb853709ae 0xdc411882f0926 0x28441b88e3106a 0x9c41681731066)) (q (w 0x2b32018c019104e 0xc43cc8cdd0646 0x15dc0fb863d01aa 0xe442f382270b42) (w 0x2d4c6c3834d0712 0x116c26784d909ae 0xbfc1bb81990a6e 0x5cc419823f0ba2))) (q (q (w 0x28441b88e3106a 0x208c4178493004e 0x111c01b8019104e 0xada013c019104e) (w 0x38e40b1816900a2 0x64413882f0f32 0x145c28486e50842 0x9c276879d106a)) (q (w 0x19240b582a68063 0xccc271854f0ea6 0x318446e86b90646 0x20a201bc5410982) (w 0x644138003192a 0xeec18c806a807f 0xd2c01884c1007e 0x145c28486e50a82))))) (q (q (q (q (w 0xc414879d106a 0x9c00c88270f72 0x2f241a684aa8063 0x20d42a084c118c2) (w 0x146428586e50a36 0xbea01fc031004e 0xfc414405183ee 0x146c03f403f80be)) (q (w 0x6a4198406b804e 0x1fe0fb81f30bee 0x3b41fe804f056d 0x28600c8827105e) (w 0x1fa438a8613150d 0x11ac0ab84b681ab 0x13c1d282b682d7 0xd4406a816b0ea6))) (q (q (w 0xf4c0fb807f106e 0x20a42a08823105e 0x20b405083430006 0x10843cc80df00d6) (w 0x20d428c850b0dca 0x13b400c88270a36 0x313a027c0270aba 0x1dec38185770dd2)) (q (w 0x1fc062870d15e2 0x101c0cf83510102 0x7dc4d0875305be 0x12841de844107a6) (w 0x156c02783a9078e 0x1504417855f0aba 0x2841a180031052 0x1e6406f806b105a)))) (q (q (q (w 0x142c3728421007e 0x209c28d88350a32 0x9c27680310032 0x1d4c0fb83d2807f) (w 0x2dd2027c0df1a36 0x28401f804f077a 0x108400188290a82 0x37c28c850b0dca)) (q (w 0x13b4018851b106a 0x9e00c8827004e 0xbea018c98b05f5 0x275441a403f81da) (w 0x9c41584ed0a36 0x1c7c1778ca2809f 0xd942bd83b71196 0x2c9c411882f0fae))) (q (q (w 0x20ac00c8827022e 0x1ae33b8199004e 0xd0c5fd8d230ae5 0x1fe2f4865b06a2) (w 0xd640ef80331945 0x2862c3858d0c6e 0xb945a984cf00d5 0x9c415807f106a)) (q (w 0x20bc4118019104e 0x36b41b188c081ab 0x2fec6c180a081bf 0xea45d940df81be) (w 0x2842bb83050b7a 0x1c6404c40a18b0e 0x20b405085eb0c42 0x370c1af88d10c0a))))))) (q (q (q (q (q (q (w 0x208c41780df0cc6 0x20ac00c88270926 0x8cc3174099804e 0x2862f682bb0092) (w 0x28404c836b00d5 0x174c172819901aa 0x20ac03f88350c9a 0x208c00c8827004e)) (q (w 0x1544239406b905e 0x2f6c02a87111946 0x370c1eb83d1022e 0xb94306844b06d6) (w 0x6441380271056 0x1a5204cc82f1046 0x36b43308b53099e 0x370c314862d0566))) (q (q (w 0x2e6407b86d08143 0x2f942c3802d045a 0x1cc42de86f70aee 0x181c4168b970e5a) (w 0x1541d480a10c0a 0x208c41783d707a2 0x20ac2498019104e 0xd94490402d804e)) (q (w 0x2c9c08b87d711ea 0x1dec02781870a4e 0xb4224844d089e 0xb94411882f0132) (w 0x20ac00c864d0ba6 0x13e0358799004e 0x73c0ed890b0931 0x1e6402785ed0b1a)))) (q (q (q (w 0x20ac00c82e500d6 0x146c568404f804e 0x266084839680d7 0x179c2f4806b1069) (w 0x13c41b80271056 0x93c50c88348143 0x209c172804f106e 0xf4c013882b0032)) (q (w 0x18dc0e78ca301da 0x209c05085870b1a 0x9c415801905ca 0x173c25f84f0809f) (w 0x13c41980270012 0x12fc1a381748143 0x20cc01380090b9e 0x13e03a80a1009e))) (q (q (w 0x173c25f834705fd 0x17c414804f004e 0x3f40f340758012 0x35602782fe8143) (w 0x1f2446f8037051d 0x2843cc80d50d72 0x13c3dc82e50696 0x6441380271056)) (q (w 0xde02f88291046 0x61c276890b07e1 0xb4224844f0ef6 0x1e642e984210a82) (w 0x1ee4172834b0142 0x209c013882b009e 0x17c41488230032 0x37e03a8037106e))))) (q (q (q (q (w 0xb20b9c509051d 0x20a42278c6f0c1a 0x174c41582e500be 0xdc41b8019004e) (w 0x393434d417580ea 0xf44016842b06d6 0xb942e9805f1052 0x20dc00c80271056)) (q (w 0x24fa016c075006e 0x149c3eb83651846 0x1dec0168449030e 0x20dc06f817302ea) (w 0x3540508799006e 0x20ac41182e50696 0x1ee400c8827004e 0x6602f8829009e))) (q (q (w 0x8a013c36b17b5 0x145c28482b70842 0x14f43ff402d89da 0x72c0e382fa806f) (w 0x13f2027c3ed0266 0x17e004864d0a46 0x1d6029805b1765 0x2adc3438b0f180d)) (q (w 0x104447140d58a26 0x49c25540df944a 0x31dc4898dda8267 0x1a1456a868682eb) (w 0x370c1b18cf8830f 0x181c6a38ba50f56 0x1eba0cfc65b06a2 0x14bc21641c7993e)))) (q (q (q (w 0x1ec20e5c28d0c22 0x4340c941c7838e 0x38ea0e3c493038e 0xe343d041db8c0e) (w 0x1e94196807f0f22 0x1e9c0e380170f46 0x10bc303860f069a 0x1434688c3150e)) (q (w 0x6203fc35b0f52 0x4b420681c792ce 0x1e443d081df869a 0xae20f3c35b06a6) (w 0x71c24b848902b2 0xd4c3c88797069a 0x1e8c1ad807f0f62 0x16a20e3c1e70006))) (q (q (w 0x31a431585ab066e 0x1e846c383951b36 0x17a45ef834303be 0x1ea400287a50af2) (w 0x18a41598cb283bf 0x1ea40028d9b0c56 0x7de246801883cf 0x79c1fd834d1b92)) (q (w 0xa1a113c3431b0e 0x643b881e9014e 0x241415582c1058a 0x1e9c0ef82270bce) (w 0x1e5c4898269038e 0x89e1ad807f0f62 0xb6c0f9867d0061 0x71c3d381df069a)))))) (q (q (q (q (q (w 0x1ec43cb891304d2 0x1e84113835b00fe 0x7cc01f847c845b 0x19fc1a6863305b6) (w 0xd0c6c381e709ea 0x77c3d08227045a 0x244c13481c70f4e 0xd6c03f87b10f2e)) (q (w 0x7cc09683d2807f 0xd6c0ef803f069a 0x1fc3d8891304d2 0x56c0e387a70f2e) (w 0xc1c46984b0807f 0x1aec25f8cc70a86 0xc1c2718b6e80ff 0x2425f8cc700fe))) (q (q (w 0xf44015809a80ff 0x33142e0402b87ae 0x1b54027409b8b7e 0x11bc28d80b101b6) (w 0xf142c986850d16 0xb6c17b839d100e 0x1af418d83b903e6 0x17ec0ba404f82ba)) (q (w 0x92c5ea8b610162 0x5423886bd100e 0x29bc44240b18c9a 0x223c07485e70012) (w 0x1af400c82c10162 0x2460a85ce8163 0x2c443986bd15d6 0x71e2f380e88163)))) (q (q (q (w 0xc6c4fb804f0b9d 0x543d18009078a 0x13e05886bd0c9a 0x1adc343851b057d) (w 0x27da058c2d10cd2 0x220a0efc04f064a 0x77c439849f0a46 0x77e0278009110a)) (q (w 0xd6c0ef865911a1 0x2c44478009110a 0xc3411783b88163 0x2c4192881105b6) (w 0x3a2058c6bd009e 0x130c439805f0d02 0x1af46ba88831b9e 0xe3c2ea804f0162))) (q (q (w 0x220c6e784c310e6 0x2c402786bd1aea 0x13e32680150f46 0x6202fc3190641) (w 0x55421840b183da 0x7b610f887c83bf 0x812045c08b0031 0x48429041f385b6)) (q (w 0x89e1218018840b 0x8aa116c3ff0aa9 0x10645a6422f9b6a 0x3774342868709ba) (w 0x1eda11fc6691566 0xb7466542438636 0x5340a880251016 0x1e140018782804b))))) (q (q (q (q (w 0x8041ad81da8497 0x5643f284e7075a 0x128c23682770546 0xb6c3f6849b0786) (w 0x1f0c08681c0849f 0x96e4fb81c084af 0x364c07681cf07a5 0x64160826992ee)) (q (w 0x28643f7824f062e 0x32b43ef424f8fda 0x9c609c81a91abe 0xd6c1388e170629) (w 0x1ecc3f682db06ea 0xc5c00c82c1049e 0x23ac14183b884f3 0x9ee35c88470bee))) (q (q (w 0x1f9416084890031 0x8041ad81db06ea 0x1fbc13884e7075a 0x93c3d9827904f6) (w 0xc6c4fb424f8fda 0x1f8413b85490fd6 0x1a22127c7ed049e 0xc27f42719516)) (q (w 0x9ee00183aa84f3 0x2da10bc3ef042d 0x80c27e40b78a86 0x7ce18c81f284ff) (w 0x7f2026c1b50099 0x146418041fd87ee 0x96e68b825a8507 0x53a143c31909d5)))) (q (q (q (w 0xd34269414f803a 0x2f60dc80bc8517 0x9320eac29103a9 0xed40e5424d836a) (w 0xbe080802e8397 0x62080c5791609 0x79400c428d8592 0xa3e2e6801883cb)) (q (w 0x62148c5c90031 0x8dc00c42a3863e 0xa961638018846f 0x62049c0930031) (w 0x23c00c40918122 0x2260448018811f 0x620f5c1eb0031 0xc5c00c42b5863a))) (q (q (w 0x8361068018856f 0x62109c2130031 0x7bc00c41e983d2 0x846108801883df) (w 0x6211ec23d0031 0x90400c4245848a 0x86e10e821a8033 0x7e20fdc21d03f5)) (q (w 0x8742e841f9843a 0xb1610e85ce8483 0x21204bc21d012d 0x3522042c2b50122) (w 0x350a029cb2b00a6 0xcfc689421d856a 0x29e446c829500a6 0xe437a40538692)))))))) (q (q (q (q (q (q (q (w 0x18e43c0801104e6 0x1bdc0de86c48073 0x1c0c01c8b94837b 0x1cc19f8053037a) (w 0x22ac435816900f2 0x7c201cc15d0536 0x14d4281402f805e 0x18cc330869b00a7)) (q (w 0x7c615c82fc837b 0x294146808f0199 0xa561088262814b 0xb1e1d28be30d99) (w 0xa6610682990625 0x1c5201bc541006d 0x136c6f842c9930e 0xb261648b4e8597))) (q (q (w 0x176066805d0191 0x98a021c04303f1 0xb4e6a2818502a2 0x29f416ac5490df5) (w 0x1ebc08687a085cb 0xa4086827e85cf 0x32e4173427f8926 0xb9600182d505ca)) (q (w 0xc441ad86470761 0x84c0ee81390626 0x77429982d483bb 0x1ec11441dd856a) (w 0x1ccc1a48ded0d9a 0x45c1608145028e 0xd9c5928533193a 0x77434682d50a66)))) (q (q (q (w 0x1ee172815d000a 0x80c3f28a7d1145 0x67a03dc49300f6 0x14cc2a487ed0fce) (w 0xb940ae80051be2 0x444131407b80f6 0x5160498184822f 0x6140c08061022d)) (q (w 0xb5c178406182aa 0x1640b2411781e2 0x534131405580aa 0x634075405982a2) (w 0x51e109821c81d7 0xa442be81ef1381 0x6361d089e082cb 0xbf20eecd4f05a5))) (q (q (w 0x98a10ec12303d6 0x212169ccdf17de 0xa7c10d40858426 0xb8c0ab8c41061e) (w 0xc4405c82448437 0x83413340b98626 0x216448982e10626 0x181c3738560848b)) (q (w 0xb5605882fc853f 0xb96109829113f5 0xa2e18c82db0515 0x794131891307e5) (w 0x2e411342e983d6 0x89e14384aa8173 0xc24178c17311bd 0x4c04780c285ff))))) (q (q (q (q (w 0x63c09a89b48187 0x150c3418c788603 0x99c0f4899c860b 0x1acc33880230c32) (w 0x15f400e86b10262 0x17ec0f4859a8263 0x22c0488262860f 0xc260f283b88117)) (q (w 0xa5218bc11302d9 0xc5c0b684750246 0x7ac17c42959216 0x32fc3668c24863b) (w 0x8440ac84e6863f 0xadc1844321856e 0xc240fb81868613 0x55414a41878cd2))) (q (q (w 0x316c5cd84ae852b 0xc9635886b30c82 0x138a194c4d11559 0x13042ec88dd02aa) (w 0x55424a81848657 0xc8c04584c1056a 0x702196c32b0647 0xcc6071834b1432)) (q (w 0xad46ac432d865a 0xcb61a6832c8667 0x4e423d845719d5 0xea40b481630796) (w 0x1ebc01c829b066f 0x10e42b840399432 0x1ae42ec88dd0a36 0xcb401c429b8a86)))) (q (q (q (w 0x176444f81748073 0x5d600e86b90cd2 0x1e443e2833711b1 0x23740ba86050696) (w 0xcb401c8481138e 0x228c0858e028073 0x2f201cc03902eb 0x95a05ec6b90a36)) (q (w 0x11412580bd0696 0xe426587a301c6 0xd3419680030c9a 0x2f635c81868073) (w 0x7c43e741878f5e 0x15e45f280a1039e 0xadc0fb8899151a 0x61c05e886b0642))) (q (q (w 0x1cc0164187852a 0x1ae471e88df02d2 0x228c44e810b0f4e 0x38a016c295030e) (w 0xb601c802d017a 0x8a0c3c0390529 0x17406580a9016a 0x114c2288022816b)) (q (w 0x79a05ac0b50197 0x7dc3d241e79b0e 0xe920f8c7a71aa6 0x2fa40b48167027e) (w 0xdfc5ca424b95a6 0x1c14125837b0016 0x7dc11a88908017 0x2c38a424b856e)))))) (q (q (q (q (q (w 0x1c4212bc3610ea2 0xdd415987150016 0x19f423b400b84ae 0x18b431586370792) (w 0x2d3c305830b0102 0x95e1a1835106e6 0x354c00581f70fc5 0x7441a183510496)) (q (w 0xe40c381f10006 0x7dc441400b805a 0xb400581f51aa6 0x1e0a005c0390006) (w 0xa6c1ad81b9152a 0xd2c43f87c1108e 0x2f443f402d869a 0x21d46cf82fc8073))) (q (q (w 0xc8415b81f7042e 0x21dc016803906a6 0x1d3415e402d8016 0x38642bc85e90c16) (w 0x21d201cc3af17e2 0x21fc1a1803903ee 0xb443988e7017a 0x2c43c884f10ee)) (q (w 0x741138cb08017 0x13bc33e8338805b 0x287c11d862e8073 0x191c01840bd9b0e) (w 0xc62d0859b0712 0x55415a80850171 0xa442be81c90426 0x17dc0d68160810b)))) (q (q (q (w 0x27ec712857d060e 0xbfa0c3c2130522 0x159405241ad8d72 0xb8c0b084b104c6) (w 0x150c10983150c92 0x15f414881c91c4a 0x15b46938018814b 0x6a425381ef011e)) (q (w 0x31bc3b881b9014a 0xfc3c8813103fa 0x2142a187af06aa 0x7242a389fb030e) (w 0x84c14885bf0c0a 0x1cc18f40858afa 0x2b4c0b481630692 0x21ac052c7ed0206))) (q (q (w 0x27ec1d4834d005e 0x61c04282130522 0xc0e8800b003a 0x2160d68322805f) (w 0x133402482330c51 0x147c03580230bce 0xd2c1b686050f22 0x211c46e8a2501b2)) (q (w 0x2143d287af0d72 0x1cd42a1800303a2 0xad46b04049869a 0xc02035c4c102aa) (w 0x29c14680230186 0x1f143c3851f0372 0x5cc1b689130432 0x211c46e8a2501b2))))) (q (q (q (q (w 0x1ac00e86b90cd2 0x292035c2130a86 0xd3439a88990132 0xd2c00181d100d6) (w 0x7402481031c5a 0xcc2017c00b005e 0x51a017c02f069a 0x17dc186404985b6)) (q (w 0xb6c15b82130612 0xbe017800b00d7 0x2a042c6b905e1 0x2e204cc02f01be) (w 0x27ec04d806300d2 0x18e109857d0522 0x1ac017809916d1 0x3dc5f1402f8016))) (q (q (w 0x1341418a2080d3 0x1f3c44c851d0f1a 0x1934120834b1afe 0x6fc0aa86450982) (w 0xd34017832b0a86 0x1ebc1a4833c809b 0xbc39a82c1042a 0x134035c00303a2)) (q (w 0xb0410a87ec809b 0x1361a6804d005e 0xbc04cc2c10429 0x2941a688a2814b) (w 0x71c315404d809a 0x1ae41608ae70c0a 0x18ac2f38ad0814b 0x1ae416089bb0c0a)))) (q (q (q (w 0xbc052854502e6 0x244c2ff80e8814f 0x1ae405280b7014e 0xc0e6802f003a) (w 0x18aa026c04d014b 0x6d45bd40a79236 0x8c05587fa816f 0x13041f481550336)) (q (w 0x1340d684c1029e 0xb0405340b98a86 0x289446e81730c0a 0x136017804d0d72) (w 0x1ae1a680b900d5 0xd34035804d0fd9 0x2414187404d814a 0xb0416d831902aa))) (q (q (w 0xbea035c04d005e 0x1f8a052c12914ee 0xd6c42340a78a3a 0xcbc1398ab08173) (w 0x364c58e8ad306ea 0xb040c588a313d6 0x8940e780308187 0xe40f382010bce)) (q (w 0x1e941a1831506a2 0x354c16d803f06ee 0x1d42018c2c10f4e 0x4a4028403986a2) (w 0x354c16d81a90f4a 0x30c15687a70062 0x1934120849303a2 0xbc02686ef0063))))))) (q (q (q (q (q (q (w 0xe9a028c29b00d6 0x27ac6de837500ea 0x5c04188990582 0x168c24981d10316) (w 0xd441b080bc80eb 0x1e941ba83430bd2 0x2f616082ad002e 0x1ac01786ef00ea)) (q (w 0x1440d6849303a2 0x8540614051809a 0x13401786ef0582 0x1d4156815a80eb) (w 0x1ac377849303a2 0x30e0288075805e 0x1e9206cc15b0f5d 0x1e4400b84f901c2))) (q (q (w 0x2f419d40df8f5e 0x1ac01786ef01be 0x6b4028849303a2 0xdd2028c04d0186) (w 0x1a3416087e504ae 0xa6c3f6849303a2 0x93a061c02f00a2 0x1343c987b306a6)) (q (w 0x30e02880c300d6 0x1f8c1a88db9084d 0xdd41978793049e 0x1bbc00b80df8582) (w 0x124c0e8806b005e 0x14602680c300a2 0xb0c539851d1229 0x1e4c05e80308187)))) (q (q (q (w 0x211c3d783530f22 0x1ea4160837506b6 0xc40a540bd8dde 0x1bb450c86ef0926) (w 0x5a406880570d8a 0x6e4282894502ce 0xc605e8b1d0dde 0x3cc56782c11c01)) (q (w 0x20c4bb81671c7a 0xc403a8b1d0dde 0x1ac02880bd0926 0xe9a018c02f009a) (w 0x82c0a583750492 0x1bb402b85a30926 0x15c1d286c50e12 0x2b240b3816901a2))) (q (q (w 0x6e428282c1128a 0xab406f4057963a 0x124c0e8833b002e 0xc40d680570dde) (w 0x1bbc028804d017a 0xdd2018c02f00d6 0x158c11240398072 0xc340a8820109e6)) (q (w 0x14616d8319075a 0x1c40f182c70df9 0x18ac11482250cfa 0x2d3c14b829318d2) (w 0xcbc16082ad06a2 0x38c35c823e80af 0x1443d18b1d00ae 0x214c346837506b6))))) (q (q (q (q (w 0xbc00182c1110e 0x212018c031009a 0x5545b488dd09c6 0x2da2026c4c1005a) (w 0x9a4018802f0132 0xbc02687a10582 0x37740b9404d8062 0x1ae41ba835b11c6)) (q (w 0xbc018887f0582 0x14202bc34d00a3 0x1e8401880570516 0x169c202406b8062) (w 0x2cec112822f0a62 0x1c1436381e314d6 0xd844eb84270df2 0x358c0a08cf70072))) (q (q (w 0xd0c1a882c106ea 0x14442788790fbe 0x1ac017804d10e6 0x1612017c0570062) (w 0x23c131403182aa 0x4ec18f40398112 0x13603c834902c6 0x1460b18169027e)) (q (w 0x2b9c02bc9bf1271 0xc1401782d9087e 0x1ae01784b908c6 0x6a416d82b70639) (w 0x1a0c03580c700e3 0xbc2318c2d0972 0x313c036878c80d7 0x4e425c834d138e)))) (q (q (q (w 0x2b9c21a8c2d00d6 0x118c18282d9087e 0x1c2035c02f0972 0x1a0c16c806b083e) (w 0xbc2318c2d0972 0x15c017406b803a 0x118c10787ce80af 0x21461681a90972)) (q (w 0x25ec1a5834d005e 0xbc231806b0972 0x98c097807080db 0xadc1908c4109ce) (w 0xbc035806d0426 0x1b60958b2c80d7 0xc8415b80d302d9 0x20c643897680e3))) (q (q (w 0x742c140758582 0x15e0178057010b 0x21402b838d01b1 0x1ac57c802f137e) (w 0x15e0178c2d0272 0x37b2035c12504c5 0xcbc13982931562 0x27ac6c983751bea)) (q (w 0x15a044c9770582 0xf3c04a40578a86 0x1b1c0688010811f 0xa1402182708023) (w 0x1a240d2863f1936 0x2560eb83f48087 0x26615182b50f59 0x166a05ec0cf04c5)))))) (q (q (q (q (q (w 0x34e2be81e90522 0x2fba06cc28f0ca5 0xb142a6825d087a 0x1af425d800912ca) (w 0x7462b8b5f0232 0x113c5238c7481bf 0x1abc50c87831102 0x2406f84bf0d7a)) (q (w 0x3a61518d1681bf 0x37e13a84ed01be 0x1dd2079c3290a01 0x4961ba8365008a) (w 0x4960928dc10f25 0xb12095c1af0d0d 0x149c09241318b02 0xb0415480090256))) (q (q (w 0x49635e84bf04fa 0x8c44d85f90d15 0x1af415485410a86 0x12fc15480090256) (w 0x494098812b8d7a 0x49625f83470012 0x6dc2ab881d0045 0x1af41548d17024a)) (q (w 0x42c68b82a3097e 0x37e06f800909da 0x42e004801b0435 0x384206fc0df04e9) (w 0x2054160837506ca 0xd34276800717aa 0x3a60748006824b 0x37e06f834d024a)))) (q (q (q (w 0x118c6af89090095 0x37c43e81258972 0x2d4429287ea8263 0x22d46af84b908c6) (w 0x4c4042c8a1010a 0x37c66680df10fa 0x4ee06f879e8263 0x3d415084ad1a31)) (q (w 0x17e4148857d1582 0x328c44b41478426 0x1d14280845b028e 0x150401b83f91c96) (w 0x1a3408188a709da 0x620a3c0df0cee 0x98c6f081ef149a 0xa442be81c901ea))) (q (q (w 0x28c13140198426 0xe40dc843b016a 0x276067809c8147 0x28c06680a90045) (w 0x2d601c81b9118a 0x13341198d8d0e35 0x1d0c175809d016a 0xaec15982550e22)) (q (w 0x1fac19f893f0556 0x228430380450f16 0x40c0cc8867114e 0x4ec09886770f5a) (w 0xa34300409d81be 0x5ac0518019054a 0x28e00e87ff0776 0xb3c05d80130269))))) (q (q (q (q (w 0xe605483e70072 0xc5411b8c650191 0x55c1718c410176 0xf9c05480390036) (w 0x6e410988c50146 0x1cb41758b968073 0xacc12a870d0e86 0xe3c49f82330576)) (q (w 0x19ac0c78019112e 0x219c4538493099a 0x51c2d186770d1a 0x2743f5833f0332) (w 0x4c427687ad0276 0x1143c5401981be 0x2740a380190072 0x11c40cc84ed0276))) (q (q (w 0x1a3406f87ad0262 0x22d200cc0df199a 0x37c276801911c6 0x17200cc0df199a) (w 0x341c12c825f1b02 0x68c0d280dd09ca 0x23142768019036e 0x37c01b80a90a7a)) (q (w 0xe404983328073 0xe600c81b70982 0x116025864119d1 0xe404ecc310f15) (w 0x150c45a87eb06ca 0x264030403981be 0x2ac01c80a382ba 0x640db84c1006e)))) (q (q (q (w 0x11a40df403781be 0x1fac1b2809d118a 0x13040db80370ada 0xde27680df0032) (w 0xdc45a866d1999 0x37c00c84c1036e 0x28d4051403789da 0xe60ae809902aa)) (q (w 0x6426081b7006e 0x51200cc0df1b7e 0x15041ab40378376 0xe444ef40998a7a) (w 0x12e40368b50813b 0x183c110406d88c6 0x2d66c587a08147 0x2d52064c01d04cd))) (q (q (w 0x7423740cd803a 0x37600e89bc819f 0x337a06fc01d086d 0x740b04131803a) (w 0x4ee00e8286826b 0x8120a2c01d0499 0x740124147803a 0x53e00e82d2804b)) (q (w 0x9120a8c01d05d1 0x264036401d803a 0x1022036c51b10fa 0x5a4569807300f2) (w 0x219c45387eb0206 0x22d46df806d0f5a 0x212036cdbf1432 0x12e46af89090096))))))))) (q (q (q (q (q (q (q (q (w 0xe3c23f404b88c6 0x12c43e8103010b 0x225c6df87ad0032 0x22a025cccd00da) (w 0x11c11e406d822a 0x22c16683c10306 0x11e18983111782 0x6140c081110115)) (q (w 0x21f462c8ccc82c3 0x5120b5cdbf0096 0xe20b9c58b08d6 0x36fc02581b70982) (w 0x60e2608c628073 0x22d40aa8b390fd5 0x61e450804b0982 0x6dc0c3829b1999))) (q (q (w 0xfd20c3c04b1b7e 0x444022418f85de 0x2ac2fc80430982 0x5541f483270ffe) (w 0x11c40db84c1112e 0x146c0c3803902d6 0x6404a8dbf0096 0x66666803902d6)) (q (w 0xa3c3284039897e 0xe41518ba68087 0x11600c82750032 0x150c35d807f0649) (w 0x144c04c80de8097 0x9d42318a811abe 0x264288802280ff 0xe403f40958a82)))) (q (q (q (w 0xd1c13a407f8032 0x11401c807f058a 0x2b1a03fc0190012 0x4aa04cc9770206) (w 0x2641a587d10a36 0xd1c16285810032 0xe4022807f0012 0x1fe00c82750032)) (q (w 0x1fc3d88e630089 0x114004804a808b 0x9d201cc0190072 0x2544df404584a2) (w 0x6402280388097 0xe616588a08033 0x222c45a88b30052 0xa6494834d0032))) (q (q (w 0x15f410982910b7d 0xa60148ccc808b 0x222c014800310f9 0x45403540298032) (w 0x1cec462845480d7 0x1fe2898575101a 0x77404cc14d0115 0x13146df81b702c2)) (q (w 0xc01482b510fa 0x272a055c0191116 0x2aa06fc0bb0882 0x2ae3f588b51372) (w 0x333435c87c900fd 0x13140558dbf036e 0x222c001802910fa 0x51424540298032))))) (q (q (q (q (w 0x6646b98025068a 0xb742628471036e 0x543d140258242 0x1fe4fb80e6802b) (w 0x2ae35e82a301b2 0x181c6dd8e0514dd 0x24c0ee40d98582 0xa8c12d40938376)) (q (w 0x16441624115800e 0x2426186bd068e 0x1c0e081150257 0xd341a580290032) (w 0x13e027888c822b 0x3520a2cb4b0325 0x10e26186bd0086 0x35601480070256))) (q (q (w 0x13c00180ab000d 0x2912055c0190052 0xa4027800301aa 0x1e92055c0ab0032) (w 0x3b40908c1506f2 0x1af428d8c1d0086 0xc0558145000e 0x4540148019009e)) (q (w 0x1541ea4019869a 0x10045cb402980e6 0x2fa466881668087 0xacc07f80f10e22) (w 0x24fc0288349067e 0x2e5c015873080ab 0x2ae10188a28057 0x3563e7810d0f85)))) (q (q (q (w 0x37208ac34d05cd 0x1444076849102f2 0x150409c802302c6 0x12e450282d9179a) (w 0x22dc02a87ec8257 0x2b3c1e080bc828b 0x14403980790fca 0x357c076816902c6)) (q (w 0x2f60958145149e 0x23e225844d011d 0x4ae44080550fbd 0x1bf40e1874501e5) (w 0x328c20081e10dea 0x45c22e806908f6 0x2740148acf05ae 0x1e404740298206))) (q (q (w 0x1441a4802900e6 0xd2c081816302d2 0x1ef2014c0bd0256 0x293c1a58a4b0232) (w 0xf8c39a886b109e 0x1f82014c02910b6 0x223c429805180aa 0xd340e880750052)) (q (w 0xb5c53380108053 0x1be43828be90412 0x1cc03c8dc30e22 0x46303816902c6) (w 0x440768a4f0fd9 0x2f12034c607015e 0x396c225844d0606 0x4203ac1c506c6)))))) (q (q (q (q (q (w 0x1a40958103015e 0x14402a860700ea 0x16aa008c02907be 0xc32028c5a9015a) (w 0x293c4404055841a 0x132034c0ed0206 0x21bc0b487ef00e6 0x4445b888f00d2)) (q (w 0x81c2d74011869a 0x3c4044404d8766 0x2ba03ac6ef12ee 0x13403a40798c0e) (w 0x1a44bb404d8c0e 0xa4026888f116e 0x460e8834d0022 0x15c014c9291119))) (q (q (w 0x44017834d0032 0x1ec45b40118032 0x13600c801104fe 0x124c0d9810d116d) (w 0x370c06c8d1280d3 0x296c0a186311cb6 0x369c219869f00f2 0x9e402680690c0e)) (q (w 0x13600c801104f6 0x132034c6370939 0x2a0c0ec404d869a 0xbc0868c6680eb) (w 0x1e600c8011009a 0x6e409a85dd01a5 0x2fac010878d08ca 0x26c1d486170036)))) (q (q (q (w 0xa441728e25008a 0xbc28a857d02ca 0x18ba010c2130032 0x17ac158875104de) (w 0xf9461283dd089a 0x14c471386cd0e82 0x33fc0a4807317d2 0x22643f68cf70282)) (q (w 0x9ec08680030042 0x3c407f80ed04f2 0x2ac01780fb01aa 0x4342f080190926) (w 0x134017801100f2 0x1a465a40218032 0x4343f6814119fe 0x8400c8279005e))) (q (q (w 0x461a68011009a 0x384a010c15f00e9 0x1984029404d824a 0x6f434b40538c66) (w 0x18141a5879306ca 0x1ec43d48005008a 0x1343d0801900ae 0x1a600887a70f5e)) (q (w 0xd2c23f80270e35 0x328c1c78ccf08b6 0x1ea400280690f4a 0x1e8400c80570f62) (w 0x443d387af009a 0x11341c583d0804f 0x1a6c330853511ea 0x1e4c1b283490d2e))))) (q (q (q (q (w 0x18141d482891b86 0xa4402282e501ea 0x1ec43d480050afa 0x1e84109801900ae) (w 0x1a600887a7009a 0xac2268625090d 0xae159852d0a6a 0xd9c34c86610a19)) (q (w 0x1f2c0c7407386ca 0x1e4c1a480730056 0x41c03487a5071e 0x1343d0802701ee) (w 0x1e9c3d480050f5e 0x443d180570f62 0x24e2013c34d0032 0x9e0088027097a))) (q (q (w 0x33bc6af80dd0b1d 0x370402988d0809b 0x141a5879306ca 0x6402b87b10f52) (w 0x1b446d481c480a7 0x14b429a805b015a 0x37041a481db0ac2 0x3dc084879306ca)) (q (w 0x1e9402687a100a6 0x370c3d787a9000a 0x1e8c02b87b10c0e 0x14e0088019004e) (w 0x9ac2bc8b8300a1 0x181c3d48dc300a6 0x643d180570f62 0x9e1a680270022)))) (q (q (q (w 0x9c00c80030229 0x443c940278022 0x1ec401382c1127e 0x1e8c008801900ae) (w 0xc17340278022 0x4400c802700a7 0x15c4464011869a 0x15c3f74027916e)) (q (w 0x4040ec405b8fc2 0x1ca43668be90766 0x21ba034c7150e22 0x220a03ac85300ae) (w 0x221a03cc89b00ae 0xbc0d9407b84f6 0x1f4402b87c2811f 0x27601788808137))) (q (q (w 0x24d205ec34d02e9 0xad40b084130122 0x4740ff40918022 0x22c14c817d047a) (w 0x27e417082e306e2 0x4415a83130622 0xfd4591871a81a7 0x366008815d000a)) (q (w 0x3640e788610479 0x14d429680d302e2 0x131443987e100e6 0xd2c3e181b70122) (w 0x57400282b50426 0x220c1a6868d110e 0xd3401440738022 0x1cc447802f0053))))))) (q (q (q (q (q (q (w 0x11a039c8850032 0x84c0aa8c41006e 0x130400c8057056a 0x1cc05e80378022) (w 0x186c6ab8778808f 0x84c02282e501ea 0x15f41488011056a 0x11602388850d1a)) (q (w 0x11444782b500c5 0xdc0238011110a 0x9940714037817a 0x1e3469c87ec808b) (w 0x4341a682b50126 0x640088037098a 0x124c1a68044808f 0x11602380370d1a))) (q (q (w 0xd341a5814701a9 0xc04e8493056a 0xdc02280190022 0x6040368184808b) (w 0xd3405540478022 0x6401b8493008a 0x26402340458b46 0x1314287801103ba)) (q (w 0x434008834d056a 0xa444740478032 0x29fc3c24029808e 0xad401484c50126) (w 0x11402388850022 0xa400587568053 0x9da023c019008a 0x11405580471c5e)))) (q (q (q (w 0x11e00c8029069a 0xacc0e287cb1445 0xd2446880ad0c66 0xd946e081db0ac2) (w 0x57400282770696 0x181c6e1888710e6 0x223c4428011069a 0x114014800b008e)) (q (w 0x8341b8400b8032 0x11ac62080eb061e 0x8046c8402985c6 0x9840ed83a90a4e) (w 0x55415a8365053e 0x2c24980370022 0x114129808a806f 0x116005801102aa))) (q (q (w 0x44022885d0665 0x4426080370016 0x6dc04840378016 0x2c24980110982) (w 0x11e1a5809a808b 0x642498037008a 0x2dc011400b8016 0x440db84c10312)) (q (w 0x97c20e80cc806f 0x33c4272801f04b2 0xdc04b801b0306 0x146c61081a50342) (w 0xdc1f489d08037 0x30c43c681730d5a 0xc9c00587ed06ca 0x6dc260815502fe))))) (q (q (q (q (w 0x2c00d834d0022 0x13040aa817f064e 0x30200dc011036e 0x296404f878f089e) (w 0x9c28d81a5006e 0xc9c02b800b069a 0x13040aa817f00de 0x642498011036e)) (q (w 0x26e4005401b8036 0x1dd435480a6806f 0x3b409080370fbe 0xde00c800b0022) (w 0x2cc0cb82591b01 0x2a4062805d0346 0x7c28c80370196 0x2c030832702ee))) (q (q (w 0x54c0c181b70982 0x6c088811d04c6 0xd3401340378022 0x11600c8493006e) (w 0x193435485d700f1 0x18e00c84930016 0x2b0c6c085ff19d1 0x31402e80650166)) (q (w 0x18c3c78c030152 0xc9c0bb801f008a 0x2c01b888100c2 0x6dc260801900ae) (w 0x54c0c1812101da 0x6c088811d04c6 0xde3fd801b8022 0x7e42dc85b712a1)))) (q (q (q (w 0x8c12c83150f8a 0x2edc0ca83351766 0x11ac58d83a90a82 0x98c5038d1b05c6) (w 0x1f04037808d010e 0xc9c0058a4f02fe 0x11600884c102aa 0x33bc0258b890b39)) (q (w 0x4c0c18423003e 0x442608155064e 0x1504600864a8027 0x281c68d82e308d6) (w 0x37c2228c94803f 0x4dc02089cb0176 0x1f0435487c5003e 0x32c557801300d6))) (q (q (w 0x3b42608155064e 0x30c44728773008a 0x2c1a5801106ca 0x1f140fc89508027) (w 0x16e4354802313f2 0x1f042a0830f1466 0x86c171846b1882 0x98c0358a071a36)) (q (w 0x2c0bb803b010e 0x554193801900ae 0x4c07680110982 0x30c44728773008a) (w 0xdc005834b06ca 0x6c70880110036 0x6c00c8493008e 0x1f8408687ec8027)))))) (q (q (q (q (q (w 0x6e49f80130032 0x223400d8a19111d 0x2c00982c110e6 0x23a00dc013057e) (w 0x2c00c82c1127e 0x9dc009801b08e2 0xd34009801b08e2 0xe2451e800a8037)) (q (w 0x4c06a801105ba 0x1454012401f8032 0x4406a801f0f1a 0x6400d810d0026) (w 0x1f52008c34b069a 0x6c0018011005e 0x2e00582c10032 0x3bc03440118266))) (q (q (w 0x7541a08ac512ee 0x24fc2bd88a300e2 0x1f3c3f6801706ca 0x11c44468027071a) (w 0x44455886b0f5e 0x2c0fb40138016 0x59c01a80208033 0x20c7358977075e)) (q (w 0x5c05580190037 0x11c42c080130926 0x2c43580110f5e 0x364a00fc04d0027) (w 0x2c09682fb039e 0x3bc70080888043 0x1f0c160885312ee 0x5c16d80ab0042)))) (q (q (q (w 0x7c3d1807b0582 0x4c08680110032 0x7e35280138016 0x632010c10b029d) (w 0x13400f4023825e 0x222c00b8038804b 0xa740058013004a 0x7a009c0131166)) (q (w 0xbe2009c013182a 0x8a00fc2df0236 0x2c00f40238016 0x290c1938094803f) (w 0x2c07c40258972 0x2c02f87a2806f 0x55c0ac876a8073 0x12e40118011004a))) (q (q (w 0x103c4f340238072 0xebc04081cb1b76 0xd0c1648374804b 0x18dc60688b90582) (w 0xc5410085ad0c62 0x141a88081004a 0xebc01f87a905b6 0x2c00b87a70016)) (q (w 0x123c1c48ce6804b 0x1ea4002812d0a2a 0x81c0ad800b075e 0x18dc22f84610b5a) (w 0x32d44f4842f08ae 0xebc01281391482 0x4c00b80110f4e 0x8e00580230032))))) (q (q (q (q (w 0x7c13182111955 0x3b416d84590162 0x7e00582b705aa 0x25f42ef85a70355) (w 0xd40198b330296 0x241c382810f0002 0x59c38880d10dc6 0x25dc1a88d6b0686)) (q (w 0x6005808303a2 0x7c0cc801308e2 0x4fc1008036804b 0x223c3f085f7062a) (w 0x59c09c80d1071a 0x664238802512ee 0x1bbc09682db09c2 0x2c011801f0106))) (q (q (w 0xd4c000809a804b 0x7c0098471004a 0x6c3f240258046 0x160401286ef1652) (w 0x8c00f801708e2 0x4cc3d6401b8016 0xbea00fc00b0036 0xd4c3e6812d05e6)) (q (w 0x20c16d80130582 0x2c00f801b0032 0x7e005838c8037 0x3e0058515001d) (w 0x2c18d812d02d9 0xb6c25d80208047 0x1652010c00b0636 0x116400c80210486)))) (q (q (q (w 0x2c00d831b05b6 0x9653e89b28043 0x8c01283530f65 0x90c009801b0042) (w 0x13a009c00b0036 0x2c17a401b8006 0x8e00582f88043 0xbea012c00b05ed)) (q (w 0x2c17e40338016 0xee005812c806b 0x46a020c00b0225 0x2c09140458016) (w 0x12e005812e808f 0x78a026c00b05b5 0x2c1dc405d8016 0x18600583be80bf))) (q (q (w 0xf6a031c00b02f5 0x2c38f40658016 0x1ae00583f280d3 0x100a036c00b054d) (w 0x2c20a406f8016 0x1ce005844280e3 0x11ca03cc00b019d 0x2c23a407b8016)) (q (w 0x21e005816c8103 0xb42045c00b0935 0x2c26f408d8016 0x24e00580c68123) (w 0x139a00bc00b002d 0x2c09d40958016 0x2660058190812f 0x62a04fc00b09e1)))))))) (q (q (q (q (q (q (w 0x2c18c40a78016 0x2b6005831a8153 0x49a058c00b023d 0x2c15c40b38016) (w 0x2ee0058234816f 0x106a05ec00b0251 0x2c12740c18016 0x31e00581f2818b)) (q (w 0xada065c00b03d5 0x2c0f240cd8016 0x28600580a0819f 0x872068c00b03bd) (w 0x2c14540d38016 0x366005831681ab 0x54206ec00b0611 0x2c19040df8016))) (q (q (w 0x29600580a481c7 0x122016c00b0059 0x2c01840498016 0xc600d82ec8017) (w 0x223a04ec09d10f9 0x1ec2075c88b005e 0x8b2077c7ad005e 0x370c3168a6f015e)) (q (w 0x6416085811ad6 0x2b1c04e40f18c0e 0x1f52079c0130032 0x3cc05682c1198e) (w 0x1f92079c0190026 0xb0400b893f01e2 0x2940d440f18032 0x8043c783150372)))) (q (q (q (w 0x26c112807d0a36 0x124c026834f04e6 0x4c017837506b6 0x1fba03ec0190582) (w 0x2c077807d01ca 0x9c03a837506b6 0x124c0e88013005e 0x3c400c82c101e6)) (q (w 0x211c44f85f6804f 0x22cc45a86690d72 0x25da013c0f1004e 0x4c464a407d874a) (w 0x3c602680730152 0x2c06c835b1682 0xb0449f87930152 0x1f400c40f58032))) (q (q (w 0xb042a9822f07be 0x1c5437c870500ba 0xd0c6b58b1d0e22 0x7442c080f506a2) (w 0x17600c80f30926 0x21c05883530135 0x1f6249805d0152 0x2bdc1a182af06e9)) (q (w 0x3bc1a887ef01ca 0x744079807500fa 0x4c01780190926 0x6202ec02700ba) (w 0xab203ac05d0f3e 0x219c079849303a2 0xb43d68019004e 0x1fac02e8075116a))))) (q (q (q (q (w 0x1564118402780ba 0x1cc02c80d101e2 0x1ec200bc017009a 0x73c030405d927e) (w 0xb044bb805c80e7 0x5c663808701da 0x42c25f89f1013e 0x17601380ad0032)) (q (w 0xdd41ad8dcb13d5 0x27c00b805d0f26 0x42c16084bf13e2 0x640268027015a) (w 0x9e4dc8018802f 0x4c02ec0030139 0x1d601380170072 0xe403a8003043d))) (q (q (w 0xc201cc0170026 0xc0754075811e 0x5c0098027013a 0x20c039822a804f) (w 0x9c00c82c10072 0x6400b87e08033 0x4c00c87de802f 0x98a009c0170006)) (q (w 0x8a00bc0450096 0x98a00cc04b0196 0x33407180190122 0xb040244023809a) (w 0xd6c0ed837510ee 0x55418882010016 0x1e8a013c04d0152 0x33c06440398022)))) (q (q (q (w 0x1040378035066a 0x344020c0d304c6 0x4c3f140458016 0x1be4fc81fa8093) (w 0x2c9c4618b0700d1 0x32c01a406984da 0x244131804b00e7 0x11607180448097)) (q (w 0x12a03eccb90189 0x21a025c0cd0422 0x14c3d64091815a 0x225c0b7889880a7) (w 0x3543d640c98026 0x1be037806081a3 0x8e206ac13d15f1 0x4c3d282b5028e))) (q (q (w 0x7c008815a81e3 0x3d6033826281e7 0x1e42058c0b11915 0x13d427d87a1003e) (w 0x2ba207bc5f512c2 0x55c62080790426 0x374036826308d6 0x4c02680cd01c6)) (q (w 0xa6014826280f3 0x1b1c01b807702d1 0x358c3888ded01aa 0xcc14081fa806f) (w 0x4c01d81a5014a 0x11ea032c0650c92 0x19a03bc477033a 0x98c64a8ac31232)))))) (q (q (q (q (w 0x36404a8047012e 0x2a42608155010e 0x17c31b8c2a808f 0xe4439838f00ee) (w 0x11c3e188830152 0x1e2023c01300f6 0x11e02387a31cc6 0x183c30685730f89)) (q (w 0x2a1c1a9834306a2 0x2c058835b004e 0x2a4260801102aa 0xd4405140278026) (w 0x21cc4b0852b0686 0x1444180390bd2 0x4c02380a703a2 0x183c3068d7c8073))) (q (q (w 0x258429587a109de 0x1e942f480f701e6 0x11c0538039004e 0x16009800503a2) (w 0x142013c38f0141 0x15e45c1826b1b86 0xac03440398c0e 0x2b4c0138b9d02c6)) (q (w 0x2a341ad8139127e 0x84c18683110fda 0x21ac43f80391146 0x33401180791132) (w 0x4c0e8804d000a 0x9c4dc80c4804f 0x10c4b04027800a 0x189431187310362)))) (w 0x230c54382230a6a 0xd9449f87b51a8e 0x4c32d867715fa 0x57)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,38388006846138653878747161),(1,712789),(2,8523530264),(3,16913473660),(4,2040039),(5,14429962393),(6,7895661374394757095449),(7,118761551708317),(8,1745049),(9,229),(10,117655797940248),(11,14295408774),(12,959367887646138408),(13,136903559970901),(14,1148519071593185320),(15,14430150813),(16,12349489316),(17,14430150696),(18,12349489300),(19,118206023827542),(20,5152264409160797656734212245454888),(21,572025879267033119),(22,17114521753),(23,17114497145),(24,963886876812312661),(25,11946721428),(26,12349374612),(27,144296672996201795579561681004388767989785),(28,572015433705365544),(29,14295474325),(30,139649050722388),(31,860271100101074968),(32,64986810289280474405716008),(34,118209849270312),(36,819230),(37,14295556136),(38,179),(39,136903559970902),(41,1116976278793805848),(42,855785096216961064),(43,17114521721),(44,10268893316),(45,69277353426974),(46,136353669955671),(47,1507492),(48,2039972),(49,16845832340),(50,8412706206638304108585),(53,16711663751),(54,12349489285),(55,9372067511108811915305),(56,7969961814928219381907),(57,101165002956840),(58,963886876946563157),(60,16980303912),(62,69827310575641),(63,9335174022962936741972),(64,11141324950),(66,55531511914516),(68,3911007003743497633798),(69,12349317267),(70,17114833145),(71,117661972283513),(72,2039956),(73,117107988676632),(74,12349390998),(76,14295531673),(77,702630819223224348),(78,136353669955668),(79,16712007896),(83,16912449560),(84,1515673),(85,1035945570361876582),(86,2039993),(87,901165),(89,14295441557),(90,7822122132365992763416),(91,10537312390),(92,140204712845375),(93,101163459190869),(94,10537312389),(95,8412679184485817065497),(96,972878684850626693),(97,5608373214884330143761),(99,15503401095),(100,136353804157028),(101,11074052136),(102,1515560),(103,11611185192),(104,1116961435118370840),(105,101165338501160),(107,68726255288356),(110,1417256),(111,1148554805251293224),(112,68726255485013),(113,14429511720),(114,262468980437421397846769524761),(115,1121521665903853652),(116,136903627079720),(117,1117010369560166486),(119,1117009266022006808),(120,959335446817865752),(122,65288783413198209519075460),(130,423386199232225349),(134,139102516093015),(207,4686036002956676620354),(211,9150287705672744869909),(232,876630),(246,116556286296088),(264,11208286248),(265,15503515688),(279,10847144908894574551076),(291,563005484463005721),(305,9798992004),(316,68177841807427),(317,68177841971287),(337,16711622696),(354,128108541542441),(419,139104932921560),(521,84122774044758),(578,1144032512986611838),(669,572004987136368665),(676,139096341798942),(677,17114800343),(697,2535563674273300546690661021499436),(703,15436906723),(763,17114325164),(850,16912449656),(870,1823994134176776196),(898,3252519),(904,1783483730447679532),(1005,140204444549335),(1012,1819524075560099884),(1035,69827377618992),(1121,69827377741886),(1131,50583374045204),(1172,17114833109),(1183,8523218975),(1188,116558702551124),(1198,69827176529967),(1200,69827377856604),(1211,2751668244),(1241,139648446742653),(1244,8523161631),(1252,137454121820307),(1254,136904768659609),(1258,69827377799260),(1270,314474552821487180410968883246),(1284,1117010915222388856),(1291,17114800281),(1292,17114833053),(1295,7248404528),(1333,51682885181459),(1342,69827377684511),(1348,138553901416550),(1351,572025877991768095),(1353,1144039658134085701),(1393,117656267702320),(1397,140754200363221),(1399,454910296977645593),(1403,14647097636780345909273),(1406,16913301571),(1414,7181475876),(1425,55531578957860),(1434,454889953395154949),(1438,3221610527),(1473,6913040431),(1479,7248584771),(1519,68726389776452),(1520,1026890540941869143),(1530,59380540940324),(1533,8523710511),(1560,4161085457),(1576,572025879065714719),(1628,69824827088921),(1630,9999425558),(1635,140204444410040),(1645,13503584176538181550119),(1660,2576128491667288936085707345477676),(1675,139104932782264),(1681,69827176529999),(1686,2535563671855448907461402672087084),(1706,876585),(1713,47831507476487),(1717,8523210793),(1747,69825901404247),(1750,32946955232168386186657838),(1757,69825901322327),(1761,8523726907),(1770,572016533216993321),(1804,56631627538511),(1824,1026890540740435993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753218 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x348c5fd8d2d0fbd 0xac02485e913aa 0x8c57e834306a2 0x9c32d867703a2) (w 0x15cc00040238026 0xd0c6b58afd0092 0x24fc40b835106a6 0x74400280230582)) (q (w 0x600980270cee 0xc4409c8cbd0049 0xe444282130047 0x44438883000a) (w 0x1600980cd009a 0x400282c115c5 0x370c6d68dd48003 0x2e0c01c8e191b76))) (q (q (w 0x1934064827b04f2 0x1600084930c0e 0x14a013c549014d 0x36c13180c700fa) (w 0x84c188802500da 0x2ac026864d019a 0x160008493000a 0x18ac3498a6b0111)) (q (w 0x9c6b1827b04f2 0x4160893f06ea 0x29ac366402b800a 0x17b42f587e919f2) (w 0x9c59a8d630056 0xb041ba893f065e 0x32413d82791ad6 0x1432680010926)))) (q (q (q (w 0xc0788874800b 0x390400980050002 0x18ba013c0130002 0x27b44618373020a) (w 0x2c342c48b230c6e 0x17a432d895d01ae 0x17a015c001000a 0x25845c7802b039e)) (q (w 0x1406680270bd2 0x1e4401d8032804f 0x73c02f80a90f42 0x1c4401b8705045e) (w 0x35ac57e8d55033e 0xb041a883530686 0x4001804d004e 0x1600980050cee))) (q (q (w 0xec00786490049 0x14ec3f1400f8986 0x14a013c00110ea 0x21f43f580111972) (w 0xae00080050006 0x1fac0158c510001 0x2a3c0004037800a 0x84c186835b0056)) (q (w 0xdc450804d019a 0x26e400287eb000a 0x1a92015c0050fd6 0x4249800300fe) (w 0x4c01580ad000a 0x45f08890806f 0xe6009802b0012 0x2a2401dcda70001))))) (q (q (q (q (w 0x2b40048039001e 0x3e01b86770056 0x140f680bb0071 0x3c01b802b015a) (w 0x9e0098026800b 0x9c01d8a7d0fc9 0x24000800f000a 0x1ec2000c0370056)) (q (w 0x1600087a300ae 0x12c00c84130101 0x1d2007c0cd009a 0x14007809d00f2) (w 0x23a007c001014e 0x29c0078493021a 0x2cc012400f8002 0x9e0668025809a))) (q (q (w 0x14013804501d5 0x2722002c001019a 0x24c013c26300c6 0x6401f830d0422) (w 0x334012804d019a 0x3c002805d004b 0x400985a30afe 0x1341b78054800b)) (q (w 0x5c013402b819a 0x5c1088022802f 0x1342d1857f0032 0x160098005019a) (w 0x2dc06684850051 0x2dc039800101c6 0x1e445b83530136 0xbc001888f01c6)))) (q (q (q (w 0x40668005013a 0x17dc067805e800b 0x6400b8211061a 0x2a00bc0cd009a) (w 0x33407187ad0082 0x400288b50056 0x32c504801c8033 0x445a80cd019e)) (q (w 0x8e05b8034803b 0x5740d38085112d 0x8c3e684f90032 0x22cc06680e3003a) (w 0x5c04e80eb00f2 0x168c2bf8005116a 0x17200cc0130002 0x22d42d1857f002e))) (q (q (w 0x1400c80130002 0x2294012802e800b 0x6600980010afe 0xc3401f80d300b1) (w 0x3c00c82130622 0xba007c0cd009a 0x42bf88a5002e 0x3b401a40198026)) (q (w 0x223c24281630196 0x760008139019a 0x58c01e80ed0065 0xc4409c801d0006) (w 0x64066804d0426 0x3e0008005001e 0x3c2fb80cf0041 0x1400c8213061a)))))) (q (q (q (q (q (w 0x17da007c0cd009a 0x84c18688b501ba 0x66066804d1142 0x6200ec0cd00bd) (w 0x160008005001e 0xa8c030808b01bd 0xf400e400f800a 0x252443f40198002)) (q (w 0x640468017001e 0x4c00280090afe 0x14074801a802f 0x226c5498bdf002e) (w 0x5c0028009114a 0x38200cc0130002 0x4c23887a5016a 0x13e407e88d68037))) (q (q (w 0x2ec00987c51106 0x1a9450b8cc70036 0x5c00c808d001e 0x16002864d0546) (w 0x3e002801300c9 0x404e8a170f41 0xf404c87b0802f 0x2baa00cc0011102)) (q (w 0x4c00486bb058a 0x5c440401b800a 0x8ac0e78032802f 0x1ec200ec0050582) (w 0x3a010c001139a 0x24a4053400f8a2a 0x1e440dc800e8047 0x4406183530ee2)))) (q (q (q (w 0x6401180d1000a 0x72007c001013a 0x20c026897701da 0x82007c005001e) (w 0x1400482c50036 0x400780170026 0x13c25f83468023 0x7c4d94017800e)) (q (w 0xb1400b801b111e 0x4c00280010012 0x22043ed80be802f 0x440078009058a) (w 0x5c0008013000a 0x130c04f4011801e 0x4c0028009058a 0x3c008849301ce))) (q (q (w 0x3e23880098026 0x6ec060807101e9 0x2541ad8c310f1e 0x130405481550016) (w 0x14000800301d6 0x336a005c009001e 0x2bc1128bf5143e 0x3943b081d30bda)) (q (w 0x1400082c115ee 0xb041ba805b0012 0x226c001886f115e 0x2400980050002) (w 0x3c45a800b01de 0xd442b9400b8002 0x141608b3d0686 0x2bbc22587eb0012))))) (q (q (q (w 0x1a9401680118f5a 0x225c43388a71432 0x24002800b005e 0x22ca00bc013001e) (w 0x1eb412383750172 0xb0400b87cd005a 0x14005802f112e 0x5e00780130012)) (q (w 0xbc44b80a90175 0x4400780130012 0xc444b8867114e 0x1400b800b005e) (w 0x2e009800f0012 0x2dc05e806f00d5 0x1c1a987d10122 0x1400580ad1a2e))) (q (w 0x2c2a580010026 0x5400688828003 0x1400580010c9a 0x22000c0130012) (w 0x10006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h112 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3995,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,(R u37 Z1910 37),(R Z2802 u120 120)⟩,⟨⟨(R u36 Z160 36),Z4123,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1108 85),Z2148,Z3192⟩,⟨Z474,(R u91 Z1369 91),(R Z2353 u48 48),Z3498⟩,⟨Z614,(R u101 (R u65 Z1692 65) 101),Z2541,Z3905⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,Z995,Z1958,(R u56 Z2862 56)⟩,⟨⟨(R Z272 u5 5),Z4151,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),Z2198,Z3245⟩,⟨Z498,(R u91 Z1430 91),Z2374,Z3610⟩,⟨(R Z720 u94 94),Z1758,(R Z2593 u122 122),Z3929⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1038,(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨(R (R Z379 u16 16) u136 136),(R u56 (R u32 Z1200 32) 56),(R u112 Z2256 112),Z3317⟩,⟨Z519,(R u32 (R u30 Z1503 30) 32),(R u112 Z2413 112),Z3745⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R Z2644 u123 123),Z3950⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨(R u65 Z441 65),(R u121 (R u91 Z1274 91) 121),(R u101 Z2310 101),Z3412⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R u32 Z1561 32),(R u112 Z2475 112),Z3821⟩,⟨Z906,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4001,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z957 u27 27),(R Z1931 u166 166),(R u56 Z2812 56)⟩,⟨⟨Z173,Z4128,Z173,Z173⟩,Z1129,(R Z2164 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨Z479,(R u91 Z1375 91),(R u112 Z2358 112),Z3505⟩,⟨Z618,Z1712,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4024,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z288,Z4157,Z288,Z288⟩,Z1180,Z2207,Z3253⟩,⟨Z502,Z1440,Z2394,Z3639⟩,⟨Z741,Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),Z2011,(R u121 Z2944 121)⟩,⟨Z403,Z1220,(R u112 Z2268 112),Z3322⟩,⟨(R Z533 u27 27),(R u32 (R u30 Z1511 30) 32),Z2425,Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1819 36),Z2677,Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨(R u65 Z450 65),(R u30 Z1293 30),(R u101 Z2322 101),Z3420⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1573,(R u112 Z2480 112),Z3866⟩,⟨Z922,(R u101 Z1890 101),(R u56 Z2764 56),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z970 91),(R u101 Z1935 101),Z2823⟩,⟨⟨Z181,Z4141,Z181,Z181⟩,(R u21 Z1133 21),(R Z2169 u122 122),Z3226⟩,⟨Z486,(R (R u91 Z1391 91) u123 123),(R u112 Z2366 112),Z3521⟩,⟨(R (R Z665 u69 69) u79 79),(R u36 Z1727 36),Z2579,Z3918⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4029,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1025,(R u37 Z1974 37),(R u57 Z2923 57)⟩,⟨⟨(R Z323 u5 5),Z4161,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1190 32),(R Z2219 u123 123),(R Z3260 u123 123)⟩,⟨Z506,(R u30 (R u21 Z1452 21) 30),Z2400,Z3651⟩,⟨(R (R Z747 u16 16) u143 143),(R u36 Z1774 36),(R (R Z2620 u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4082,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1053 21),(R u112 Z2046 112),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u1 Z408 1),(R (R Z1234 u96 96) u120 120),(R u37 Z2281 37),Z3327⟩,⟨(R u91 Z546 91),(R u32 (R u30 Z1515 30) 32),(R u112 Z2465 112),Z3765⟩,⟨Z894,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z2698 u100 100) u120 120),Z3960⟩⟩,⟨⟨⟨Z149,Z4102,Z149,Z149⟩,(R u21 Z1080 21),Z2117,(R u121 Z3144 121)⟩,⟨Z462,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2336,Z3427⟩,⟨Z600,(R (R Z1603 u79 79) u96 96),(R u112 Z2485 112),Z3895⟩,⟨Z926,(R u101 Z1896 101),(R u56 Z2768 56),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z982 91),(R u101 Z1939 101),Z2850⟩,⟨⟨(R Z191 u100 100),Z4146,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z492,(R u91 Z1423 91),(R u112 Z2370 112),Z3559⟩,⟨Z671,Z1737,(R Z2588 u122 122),Z3922⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1033,(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨(R (R Z350 u69 69) u79 79),(R u56 Z1195 56),(R u112 Z2250 112),(R u112 Z3293 112)⟩,⟨Z512,(R u85 Z1490 85),(R Z2404 u48 48),Z3666⟩,⟨(R u112 Z818 112),Z1791,Z2636,Z3943⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u57 Z2067 57),Z3105⟩,⟨(R Z429 u137 137),(R Z1256 u27 27),(R u37 Z2290 37),Z3372⟩,⟨(R u91 Z558 91),(R u30 Z1525 30),(R u112 Z2471 112),Z3814⟩,⟨Z899,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4118,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u30 (R u21 Z1085 21) 30),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u30 Z3167 30)⟩,⟨Z470,(R Z1338 u122 122),Z2348,Z3491⟩,⟨Z607,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3899⟩,⟨Z930,Z1905,Z2796,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3996,(R u1 Z5 1),(R u1 Z5 1)⟩,Z942,(R u37 Z1911 37),(R Z2803 u120 120)⟩,⟨⟨(R u36 Z161 36),Z4125,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1109 85),Z2152,(R Z3205 u122 122)⟩,⟨Z475,(R u91 Z1370 91),Z2354,Z3500⟩,⟨Z615,(R u101 (R u65 Z1698 65) 101),Z2551,Z3907⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u37 Z1959 37),(R u56 Z2863 56)⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,(R u85 Z1169 85),Z2200,Z3246⟩,⟨Z499,Z1434,Z2375,Z3613⟩,⟨(R Z721 u94 94),(R Z1760 u100 100),Z2594,Z3930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1039,(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨Z400,(R u56 Z1201 56),(R u112 Z2261 112),Z3318⟩,⟨Z521,(R u32 (R u30 Z1504 30) 32),(R u112 Z2414 112),Z3746⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),(R Z2645 u123 123),Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨(R u65 Z443 65),(R u121 (R u91 Z1277 91) 121),(R u101 Z2316 101),Z3415⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u32 Z1562 32),(R u112 Z2477 112),Z3823⟩,⟨Z908,(R u37 Z1882 37),(R u101 (R u85 Z2745 85) 101),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4002,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z962 u27 27),(R u101 Z1932 101),(R u56 Z2813 56)⟩,⟨⟨Z175,Z4130,Z175,Z175⟩,(R u21 Z1130 21),(R Z2166 u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨Z480,(R u91 Z1384 91),(R u112 Z2359 112),Z3506⟩,⟨Z619,(R u36 Z1723 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z291,Z4158,Z291,Z291⟩,Z1182,Z2211,Z3257⟩,⟨Z503,(R Z1446 u96 96),Z2395,Z3641⟩,⟨Z743,(R u36 Z1770 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u56 (R u36 Z2017 36) 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z404,(R (R Z1230 u96 96) u120 120),(R Z2273 u100 100),Z3323⟩,⟨(R Z538 u27 27),(R u32 (R u30 Z1512 30) 32),(R Z2434 u79 79),Z3753⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1822 36),Z2682,Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨Z455,(R u30 Z1294 30),Z2325,Z3422⟩,⟨Z597,(R Z1579 u27 27),(R u112 Z2482 112),Z3868⟩,⟨Z923,(R u101 Z1891 101),(R u56 Z2765 56),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z971 91),(R u101 Z1936 101),Z2824⟩,⟨⟨Z184,Z4142,Z184,Z184⟩,(R u21 Z1140 21),Z2170,Z3231⟩,⟨Z488,(R (R u91 Z1392 91) u123 123),(R u112 Z2367 112),Z3522⟩,⟨(R (R Z666 u69 69) u79 79),(R u36 Z1728 36),Z2580,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4031,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1029,(R Z1983 u167 167),(R u57 Z2924 57)⟩,⟨⟨Z332,Z4165,Z332,Z332⟩,(R u56 (R u32 Z1191 32) 56),(R Z2220 u123 123),(R Z3262 u123 123)⟩,⟨Z507,(R u30 (R u21 Z1455 21) 30),Z2401,Z3661⟩,⟨(R (R Z748 u16 16) u143 143),(R u36 Z1775 36),Z2626,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R u112 Z2052 112),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u1 Z411 1),Z1235,(R u37 Z2284 37),Z3328⟩,⟨Z547,(R u32 (R u30 Z1516 30) 32),(R u112 Z2467 112),Z3769⟩,⟨Z896,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z2699 u100 100) u120 120),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4114,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u30 (R u21 Z1081 21) 30),Z2124,(R u121 Z3150 121)⟩,⟨Z463,Z1328,Z2339,Z3428⟩,⟨Z601,(R u32 (R u30 Z1608 30) 32),(R u112 Z2486 112),Z3896⟩,⟨Z927,(R u101 Z1898 101),(R u56 Z2769 56),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,(R u101 Z1940 101),Z2851⟩,⟨⟨(R Z192 u100 100),Z4147,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1158 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z495,(R u91 Z1424 91),(R u112 Z2371 112),Z3560⟩,⟨(R u30 Z688 30),Z1755,(R Z2589 u122 122),Z3923⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1035,(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u56 (R u32 Z1197 32) 56),Z2252,(R u112 Z3296 112)⟩,⟨Z513,(R u85 Z1493 85),(R Z2406 u48 48),Z3668⟩,⟨(R u112 Z821 112),Z1808,Z2639,Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4089,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨(R u65 Z434 65),(R u121 (R u91 Z1265 91) 121),(R Z2299 u173 173),Z3382⟩,⟨(R Z560 u79 79),Z1553,(R u112 Z2472 112),Z3816⟩,⟨Z901,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4119,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1103 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u30 Z3168 30)⟩,⟨Z471,(R (R Z1339 u94 94) u122 122),Z2349,Z3493⟩,⟨Z610,(R u37 (R u1 Z1672 1) 37),Z2511,Z3900⟩,⟨Z932,(R u37 Z1906 37),Z2797,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3997,(R u1 Z7 1),(R u1 Z7 1)⟩,Z943,(R u37 Z1913 37),Z2806⟩,⟨⟨Z162,Z4126,Z162,Z162⟩,(R u85 Z1112 85),Z2156,(R (R Z3206 u94 94) u122 122)⟩,⟨Z477,(R u91 Z1372 91),(R Z2355 u48 48),Z3501⟩,⟨Z616,(R u101 (R u65 Z1703 65) 101),Z2560,Z3908⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u56 Z2869 56)⟩,⟨⟨Z285,Z4153,Z285,Z285⟩,(R u85 Z1170 85),Z2201,Z3251⟩,⟨Z500,Z1435,Z2380,Z3632⟩,⟨(R Z723 u94 94),(R Z1761 u100 100),Z2610,Z3932⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1040,(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨Z401,(R u56 (R u32 Z1202 32) 56),(R u112 Z2262 112),Z3319⟩,⟨Z525,(R u30 Z1507 30),(R u112 Z2416 112),Z3747⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),(R Z2646 u123 123),Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4094,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1073 85),(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨(R u65 Z446 65),(R u121 Z1280 121),(R u101 Z2317 101),Z3417⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1563 32),(R u112 Z2478 112),Z3854⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z967 91),(R u101 Z1933 101),(R u56 Z2814 56)⟩,⟨⟨Z178,Z4131,Z178,Z178⟩,(R u21 Z1131 21),(R Z2167 u122 122),Z3211⟩,⟨Z481,(R (R u91 Z1389 91) u123 123),Z2361,Z3517⟩,⟨Z650,(R u36 Z1724 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3916⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u37 Z1971 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z293,Z4159,Z293,Z293⟩,(R u32 Z1187 32),Z2214,(R Z3258 u123 123)⟩,⟨Z504,Z1447,Z2398,Z3644⟩,⟨(R (R Z745 u16 16) u143 143),(R u36 Z1771 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,(R u21 Z1050 21),(R u56 (R u36 Z2023 36) 56),Z3052⟩,⟨Z405,(R (R Z1232 u96 96) u120 120),Z2276,Z3325⟩,⟨(R u91 Z541 91),(R u32 (R u30 Z1513 30) 32),(R u112 Z2462 112),Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1825 36),Z2688,Z3958⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,(R u30 (R u21 Z1078 21) 30),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨Z459,Z1296,Z2329,Z3424⟩,⟨Z598,(R u91 Z1592 91),(R u112 Z2483 112),Z3870⟩,⟨Z924,(R u101 Z1894 101),(R u56 Z2766 56),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u101 Z1937 101),Z2832⟩,⟨⟨(R Z189 u100 100),Z4143,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1142 21),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z489,(R (R u91 Z1393 91) u123 123),(R u112 Z2368 112),Z3524⟩,⟨(R (R Z668 u69 69) u79 79),Z1729,Z2583,Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1030,(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z333,Z4166,Z333,Z333⟩,(R u56 Z1192 56),(R Z2221 u123 123),(R Z3263 u123 123)⟩,⟨Z509,(R u85 Z1487 85),Z2402,Z3663⟩,⟨Z814,Z1782,Z2627,Z3941⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2060 u100 100) u120 120),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u1 Z414 1),(R u57 Z1242 57),(R u37 Z2285 37),Z3352⟩,⟨(R u91 Z548 91),(R u30 Z1519 30),(R u112 Z2468 112),Z3773⟩,⟨Z897,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2700,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4116,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1083 21),Z2135,Z3155⟩,⟨Z466,(R (R Z1336 u94 94) u122 122),Z2346,Z3488⟩,⟨Z603,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u112 Z2487 112),(R Z3897 u79 79)⟩,⟨Z928,(R u101 Z1901 101),Z2770,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u101 Z1941 101),(R Z2855 u120 120)⟩,⟨⟨(R Z193 u100 100),Z4148,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1159 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3239⟩,⟨Z496,(R u91 Z1428 91),Z2372,Z3601⟩,⟨(R u30 Z690 30),Z1756,(R Z2591 u122 122),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z372,(R u56 Z1198 56),Z2253,(R u112 Z3302 112)⟩,⟨Z516,(R Z1496 u94 94),(R u112 Z2409 112),Z3670⟩,⟨Z830,Z1809,(R Z2641 u123 123),Z3947⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1065 85),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨(R u65 Z437 65),(R u121 Z1268 121),(R u101 Z2304 101),Z3385⟩,⟨Z565,(R u32 Z1556 32),(R u112 Z2473 112),Z3817⟩,⟨Z903,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z158,Z4121,Z158,Z158⟩,(R u85 Z1105 85),(R (R Z2142 u58 58) u170 170),(R u30 Z3178 30)⟩,⟨Z472,(R (R Z1340 u94 94) u122 122),(R Z2351 u48 48),Z3495⟩,⟨Z612,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3901⟩,⟨Z933,(R u37 Z1907 37),Z2798,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,(R u37 Z1915 37),(R u56 Z2811 56)⟩,⟨⟨Z172,Z4127,Z172,Z172⟩,(R Z1128 u94 94),Z2158,(R (R Z3207 u94 94) u122 122)⟩,⟨Z478,(R u91 Z1373 91),(R u112 Z2356 112),Z3503⟩,⟨Z617,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨Z35,Z4023,Z35,Z35⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u56 Z2875 56)⟩,⟨⟨Z287,Z4156,Z287,Z287⟩,(R u85 Z1171 85),Z2205,Z3252⟩,⟨Z501,Z1436,Z2382,Z3635⟩,⟨Z736,(R Z1762 u100 100),Z2613,Z3933⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1041,(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨Z402,Z1214,Z2265,Z3321⟩,⟨Z530,(R u30 Z1510 30),Z2420,Z3749⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1815 u100 100),Z2675,Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4097,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),Z3129⟩,⟨(R u65 Z447 65),Z1288,(R u101 Z2320 101),Z3418⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1569,(R u112 Z2479 112),Z3865⟩,⟨Z921,(R u101 Z1889 101),Z2753,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R u101 Z1934 101),(R u56 Z2815 56)⟩,⟨⟨Z179,Z4132,Z179,Z179⟩,(R u21 Z1132 21),(R Z2168 u122 122),Z3225⟩,⟨Z484,(R (R u91 Z1390 91) u123 123),Z2362,Z3519⟩,⟨Z651,(R u36 Z1726 36),Z2577,Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,(R u37 Z1972 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1189 56),(R Z2217 u123 123),(R Z3259 u123 123)⟩,⟨Z505,(R u30 (R u21 Z1449 21) 30),Z2399,Z3649⟩,⟨(R (R Z746 u16 16) u143 143),(R u36 Z1773 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R u21 Z1052 21),(R u56 (R u36 Z2030 36) 56),Z3097⟩,⟨Z406,(R (R Z1233 u96 96) u120 120),(R u37 Z2278 37),Z3326⟩,⟨Z542,(R u32 (R u30 Z1514 30) 32),(R u112 Z2464 112),Z3757⟩,⟨Z883,(R u36 Z1831 36),(R (R Z2696 u100 100) u120 120),Z3959⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,(R u21 Z1079 21),Z2112,(R u121 Z3143 121)⟩,⟨Z460,(R u30 Z1305 30),Z2335,Z3425⟩,⟨Z599,(R u91 Z1597 91),(R u112 Z2484 112),Z3872⟩,⟨Z925,(R u101 Z1895 101),(R u56 Z2767 56),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z980 91),(R u101 Z1938 101),Z2849⟩,⟨⟨(R Z190 u100 100),Z4145,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z491,(R u91 Z1422 91),(R u112 Z2369 112),Z3525⟩,⟨(R (R Z670 u69 69) u79 79),Z1732,Z2586,Z3921⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1032,(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z336,Z4167,Z336,Z336⟩,(R u32 Z1193 32),(R Z2222 u123 123),Z3291⟩,⟨Z510,(R u85 Z1488 85),(R Z2403 u48 48),Z3665⟩,⟨(R u112 Z816 112),Z1785,Z2630,Z3942⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),Z2064,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u1 Z420 1),(R u57 Z1245 57),(R u37 Z2287 37),Z3357⟩,⟨(R u91 Z554 91),(R u30 Z1520 30),(R u112 Z2469 112),Z3774⟩,⟨Z898,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z155,Z4117,Z155,Z155⟩,(R u30 (R u21 Z1084 21) 30),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨Z469,(R (R Z1337 u94 94) u122 122),Z2347,Z3489⟩,⟨Z605,Z1659,Z2488,Z3898⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2778,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1957,(R Z2856 u120 120)⟩,⟨⟨Z247,Z4149,Z247,Z247⟩,(R u85 Z1166 85),Z2197,Z3241⟩,⟨Z497,(R u91 Z1429 91),Z2373,Z3602⟩,⟨Z706,Z1757,(R Z2592 u122 122),Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1037,(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨(R (R Z378 u16 16) u136 136),(R u32 Z1199 32),(R u112 Z2255 112),(R (R Z3312 u96 96) u120 120)⟩,⟨Z517,(R u32 (R u30 Z1501 30) 32),(R u112 Z2411 112),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R Z2642 u123 123),Z3948⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨(R u65 Z440 65),(R u121 Z1271 121),(R u101 Z2307 101),Z3388⟩,⟨Z567,(R u32 Z1557 32),(R u112 Z2474 112),Z3820⟩,⟨Z904,(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4122,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1106 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z473,(R u91 Z1368 91),(R Z2352 u48 48),Z3496⟩,⟨Z613,(R u37 (R u1 Z1678 1) 37),Z2537,Z3904⟩,⟨Z934,(R u37 Z1908 37),Z2799,Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
