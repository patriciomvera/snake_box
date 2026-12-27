import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2510930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771762704) (lf 57349) (lf 57349)) (lf 3288719399) (lf 15906480325) (lf 1957999)) (node (node (lf 792713258540826760) (lf 117659019165736) (lf 792713258540826760) (lf 792713258540826760)) (lf 103916265447589) (lf 50583239802900) (lf 140754200363192)) (node (node (lf 119859250954395) (lf 126458199326806) (lf 119859250954395) (lf 119859250954395)) (lf 1135011022429913260) (lf 139103053652125) (lf 17249050865)) (node (lf 127005338427527) (lf 127007083520135) (lf 1071984270166999238) (lf 3227973))) (node (node (node (lf 2483200005) (lf 10469859356) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 14027448519) (lf 140203907735727)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 104465551376534) (lf 47834259308566) (lf 9372081034554964132026)) (node (node (lf 4228112407) (lf 131956831289446) (lf 4228112407) (lf 4228112407)) (lf 516145) (lf 17114587351) (lf 3293449)) (node (lf 128104984289447) (lf 40136872591368) (lf 132506789388489) (lf 3178833))) (node (node (node (lf 11208351879) (lf 876574) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 12396716465226540220432) (lf 62129655382064)) (node (node (lf 12147925139) (lf 876611) (lf 12147925139) (lf 12147925139)) (lf 4501284810151336230938) (lf 14967087323) (lf 1153060609606910140)) (node (node (lf 1368227) (lf 139654620758136) (lf 1368227) (lf 1368227)) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3326241)) (node (lf 876591) (lf 745549) (lf 893035) (lf 3228003))) (node (node (node (lf 11342585993) (lf 14362632278) (lf 11342585993) (lf 11342585993)) (lf 11289668610479358230546) (lf 5839167571) (lf 811091)) (node (node (lf 1237127) (lf 13422649416) (lf 1237127) (lf 1237127)) (lf 4094074909) (lf 12839492372788972978204) (lf 140204578824383)) (node (lf 125905692598437) (lf 47834058006599) (lf 1044961022799544484) (lf 3260715)) (node (lf 7315267629) (lf 1925339) (lf 110016382146554406048989228) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 139647641436176) (lf 548871) (lf 548871)) (lf 7449468967) (lf 15906480269) (lf 69826572574799)) (node (node (lf 936845489248239752) (lf 15771959336) (lf 936845489248239752) (lf 936845489248239752)) (lf 828761849185206420) (lf 121510330785941) (lf 8389615707)) (node (node (lf 6241361941) (lf 136353804124246) (lf 6241361941) (lf 6241361941)) (lf 8523341883) (lf 52232909938719) (lf 3187075)) (node (lf 26940786663461) (lf 127008023044231) (lf 1071983720075411622) (lf 3162439))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 14966972615) (lf 131407143362735)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 1515689) (lf 122060220809366) (lf 68727731888189)) (node (node (lf 34636696870935) (lf 16107044971) (lf 34636696870935) (lf 34636696870935)) (lf 565315) (lf 1144036915530088654) (lf 3277077)) (node (lf 128104984289445) (lf 128106595147973) (lf 128108474212521) (lf 3195229))) (node (node (node (lf 13356032135) (lf 16912449566) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 14027432137) (lf 141303419363537)) (node (node (lf 117110136283283) (lf 16107044931) (lf 117110136283283) (lf 117110136283283)) (lf 12819325083) (lf 14698569883) (lf 2089087)) (node (lf 29140078370853) (lf 97926090784102505085681668) (lf 59930162520133) (lf 3260709)) (node (lf 1417379) (lf 876623) (lf 1941739) (lf 3195245))) (node (node (node (lf 95118293082253) (lf 1335403) (lf 95118293082253) (lf 95118293082253)) (lf 1532083) (lf 5839151123) (lf 2056419)) (node (node (lf 14429642887) (lf 138551887888456) (lf 14429642887) (lf 14429642887)) (lf 33538661785629) (lf 139103053766869) (lf 1153061709118554302)) (node (lf 1026915284316102818) (lf 47833655336967) (lf 61029808365639) (lf 3227955)) (node (lf 7315234829) (lf 6241787981) (lf 132507057823949) (lf 9663922192)))) (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 6376005711) (lf 110621361578709332567834702)) (node (node (lf 3422724115) (lf 139649252048936) (lf 3422724115) (lf 3422724115)) (lf 12819308711) (lf 120960574963860) (lf 8255135803)) (node (node (lf 121508719730837) (lf 15301697636) (lf 121508719730837) (lf 121508719730837)) (lf 69823216705567) (lf 69825364418591) (lf 3260675)) (node (lf 26391030841380) (lf 8486466154191170060422) (lf 128108608659625) (lf 3293511))) (node (node (node (lf 2617434119) (lf 12080021534) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 16040714383) (lf 1974385)) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (lf 16711622837) (lf 1794139) (lf 68727664771132)) (node (node (lf 237585) (lf 16912449643) (lf 237585) (lf 237585)) (lf 1614019) (lf 140752388325584) (lf 3211543)) (node (lf 8560118009301034123428) (lf 128107132035209) (lf 136904835670185) (lf 3342685))) (node (node (node (lf 40134925950981) (lf 12080021539) (lf 40134925950981) (lf 40134925950981)) (lf 1080961229026328744) (lf 14027432081) (lf 9445818464107210014896)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 9224227824150620029082) (lf 51133398294557) (lf 69827176546398)) (node (lf 55528088969221) (lf 125907840344261) (lf 59380406698052) (lf 3211559)) (node (lf 1532079) (lf 1695949) (lf 1941613) (lf 3342701))) (node (node (node (lf 112161730035853) (lf 16644333688) (lf 112161730035853) (lf 112161730035853)) (lf 33538661834789) (lf 14698602707) (lf 1859763)) (node (node (lf 12349259924) (lf 126458065109076) (lf 12349259924) (lf 12349259924)) (lf 103916399665309) (lf 16980353237) (lf 141304359002361)) (node (lf 56627600613383) (lf 98530627489893313900199942) (lf 60480052543526) (lf 3162431)) (node (lf 11879686285) (lf 5167947789) (lf 132507057627309) (lf 98965710602256)))) (node (node (node (node (lf 106663500726406) (lf 116558702215196) (lf 106663500726406) (lf 106663500726406)) (lf 11745419407) (lf 5302181903) (lf 140203907735783)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 104465954128038) (lf 1761367) (lf 16980598971)) (node (node (lf 990895282651873420) (lf 138553766936676) (lf 990895282651873420) (lf 990895282651873420)) (lf 17114325167) (lf 12913288357382577569822) (lf 3350935)) (node (lf 97318121824421) (lf 40136939708425) (lf 136904835915977) (lf 3244363))) (node (node (node (lf 9597689991) (lf 14227767326) (lf 9597689991) (lf 9597689991)) (lf 7583703081) (lf 44535523123217) (lf 62129722499121)) (node (node (lf 10182836931262867980292) (lf 15301640259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094124083) (lf 6376087635) (lf 141304224653501)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 1613893) (lf 17181688016) (lf 3326231)) (node (lf 385069) (lf 1044949476249747592) (lf 9150634525732254580904) (lf 3293535))) (node (node (node (lf 9731907719) (lf 1335363) (lf 9731907719) (lf 9731907719)) (lf 1466419) (lf 132505178546321) (lf 9445818463007429755056)) (node (node (lf 47830836371463) (lf 116561655005256) (lf 47830836371463) (lf 47830836371463)) (lf 8389107771) (lf 68725718556701) (lf 141304358985919)) (node (lf 88253503491431971867082756) (lf 1026932878649893058) (lf 130307766132933) (lf 3326247)) (node (lf 1053944579064430754) (lf 1695939) (lf 68727060930637) (lf 3309935))) (node (node (node (lf 113261375774854) (lf 11274838056) (lf 113261375774854) (lf 113261375774854)) (lf 32988906012708) (lf 1744981) (lf 17181909224)) (node (node (lf 10404369013426501156891) (lf 136353669906516) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905971885) (lf 16980353181) (lf 17249067257)) (node (lf 11342766215) (lf 127007486189767) (lf 131407277777063) (lf 3326271)) (node (lf 15906218149) (lf 14027432133) (lf 139104127393965) (lf 116557896908816))))) (node (node (node (node (node (lf 155653) (lf 131951059927056) (lf 155653) (lf 155653)) (lf 4228259887) (lf 13758931085) (lf 69826572574823)) (node (node (lf 936828446616682632) (lf 125355600674856) (lf 936828446616682632) (lf 936828446616682632)) (lf 101716973625493) (lf 46734747664404) (lf 140754200363192)) (node (node (lf 119859250946194) (lf 14362173526) (lf 119859250946194) (lf 119859250946194)) (lf 1135011022429847708) (lf 9298154428528259072156) (lf 17249018097)) (node (lf 15503515783) (lf 127008023109831) (lf 1071984270166999206) (lf 3260741))) (node (node (node (lf 4630683653) (lf 15771861020) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 14966989007) (lf 132507191861423)) (node (node (lf 14161207443) (lf 15772057652) (lf 14161207443) (lf 14161207443)) (lf 12416622761) (lf 51682885550102) (lf 2072701)) (node (node (lf 6375596055) (lf 136354877866086) (lf 6375596055) (lf 6375596055)) (lf 499761) (lf 17114587343) (lf 3326217)) (node (lf 128104447402121) (lf 43985364631560) (lf 132506789388457) (lf 3211601))) (node (node (node (lf 13355835527) (lf 1925150) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 14027448521) (lf 141303419363565)) (node (node (lf 14295408787) (lf 1925187) (lf 14295408787) (lf 14295408787)) (lf 12819341499) (lf 16846135515) (lf 1153060609606779068)) (node (node (lf 1466531) (lf 139654889193596) (lf 1466531) (lf 1466531)) (lf 55530236715013) (lf 15504023779) (lf 3178789)) (node (lf 876603) (lf 876621) (lf 909419) (lf 3309923))) (node (node (node (lf 13490069641) (lf 15302156388) (lf 13490069641) (lf 13490069641)) (lf 1482931) (lf 6107603027) (lf 811059)) (node (node (lf 14429642887) (lf 15772221512) (lf 14429642887) (lf 14429642887)) (lf 8389107765) (lf 14832853205) (lf 140204578693311)) (node (lf 125906229469349) (lf 56630151028807) (lf 1062975421309026468) (lf 3309867)) (node (lf 4094009381) (lf 1053962173398220994) (lf 110016824881924623630434348) (lf 3309947)))) (node (node (node (node (lf 548883) (lf 10469228572) (lf 548883) (lf 548883)) (lf 7449600047) (lf 8707854109071898083468) (lf 69826572574767)) (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 846776247694688404) (lf 117112149942421) (lf 8389615675)) (node (node (lf 6241624093) (lf 138552827412566) (lf 6241624093) (lf 6241624093)) (lf 4228243487) (lf 69825364451359) (lf 3195139)) (node (lf 22542605918217) (lf 8486466157489772093634) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 1543577607) (lf 139648446742556) (lf 1543577607) (lf 1543577607)) (lf 7583703087) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 29139004465171) (lf 139650057355316) (lf 29139004465171) (lf 29139004465171)) (lf 16711622825) (lf 118211594469526) (lf 68726792364093)) (node (node (lf 2080612369) (lf 16108052592) (lf 2080612369) (lf 2080612369)) (lf 581699) (lf 17248805085) (lf 3293461)) (node (lf 128105521225897) (lf 128107132035271) (lf 136905372803273) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 17046683678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 132505178579145) (lf 141303419347177)) (node (node (lf 12147990677) (lf 16107724912) (lf 12147990677) (lf 12147990677)) (lf 16845889723) (lf 9224371956933029675162) (lf 69827243663455)) (node (lf 55528357437477) (lf 97926681079912863791333380) (lf 59930162520101) (lf 3309861)) (node (lf 1532077) (lf 745539) (lf 1958123) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 1925283) (lf 112710479126669) (lf 112710479126669)) (lf 1466515) (lf 14430150867) (lf 2056403)) (node (node (lf 12416360585) (lf 139651399532616) (lf 12416360585) (lf 12416360585)) (lf 68723570810925) (lf 121510733455517) (lf 1153061709118423230)) (node (lf 1368103) (lf 56629748359175) (lf 56631493189671) (lf 3277107)) (node (lf 3984766962290204639244) (lf 7315529805) (lf 132507057823917) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 11879702671) (lf 7449747535) (lf 110620845065368920025317422)) (node (node (lf 1812127763) (lf 12080144436) (lf 1812127763) (lf 1812127763)) (lf 12416508055) (lf 117112082825364) (lf 114248139091603012690067514)) (node (node (lf 846763051944411276) (lf 15772450916) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823216607263) (lf 69825364353055) (lf 3293443)) (node (lf 22542538801160) (lf 8486466157489704943750) (lf 136905372803303) (lf 3342663))) (node (node (node (lf 4764917767) (lf 548894) (lf 4764917767) (lf 4764917767)) (lf 7583703085) (lf 8781650092566125265038) (lf 62129856946257)) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (lf 16711622825) (lf 6376104027) (lf 563017030879117372)) (node (node (lf 158331687895056) (lf 16913358972) (lf 158331687895056) (lf 158331687895056)) (lf 1630403) (lf 14899970256) (lf 3227927)) (node (lf 8560081976655523119240) (lf 1044949476249747652) (lf 9150666052579048063176) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (lf 1080961229026328720) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 954862087519248530) (lf 16913031292) (lf 954862087519248530) (lf 954862087519248530)) (lf 1548349) (lf 68725718605853) (lf 69827176546366)) (node (lf 29140078338053) (lf 125908377215173) (lf 59380406698020) (lf 3227943)) (node (lf 1925295) (lf 1679555) (lf 68727060930661) (lf 3211631))) (node (node (node (lf 96216999387271) (lf 16912769148) (lf 96216999387271) (lf 96216999387271)) (lf 33538661834773) (lf 14430134419) (lf 1728691)) (node (node (lf 101165137297544) (lf 14227955796) (lf 101165137297544) (lf 101165137297544)) (lf 139100906021045) (lf 14832803997) (lf 141304359002353)) (node (lf 10846892702916925472774) (lf 98531217785703672605851654) (lf 56631426072614) (lf 3211583)) (node (lf 15906250925) (lf 7315628109) (lf 139104127590605) (lf 9664225296)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 7449862223) (lf 132507192058063)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 104465954128022) (lf 52232641372183) (lf 17114816731)) (node (node (lf 990895282651824268) (lf 139653278580836) (lf 990895282651824268) (lf 990895282651824268)) (lf 139650796044462) (lf 14967070935) (lf 3178761)) (node (lf 128104447402149) (lf 44535120453641) (lf 136904835915945) (lf 3260747))) (node (node (node (lf 10134560903) (lf 14362001438) (lf 10134560903) (lf 10134560903)) (lf 62125695639569) (lf 62127843418185) (lf 62129789829200)) (node (node (lf 10182981046450943836164) (lf 15302418532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8254890043) (lf 8255168603) (lf 141304224522429)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (lf 46734412161093) (lf 17181671632) (lf 3293467)) (node (lf 483373) (lf 1044949476249731208) (lf 9150666052579047833768) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 1597603) (lf 110510650499207) (lf 110510650499207)) (lf 3959857203) (lf 16174948497) (lf 1007715)) (node (node (lf 1252017190627065862) (lf 117661166649416) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 68723570860085) (lf 68725718491165) (lf 141304358887647)) (node (lf 88255274378863047984037892) (lf 1026937276696404162) (lf 130307497435301) (lf 3162411)) (node (lf 1417261) (lf 1794255) (lf 68727060930605) (lf 3342703))) (node (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 32988906012692) (lf 51132995624981) (lf 140754200363192)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971869) (lf 139103053717709) (lf 17249067249)) (node (lf 15503532199) (lf 113812943986823) (lf 128108608413863) (lf 3350935)) (node (lf 15906349229) (lf 14832771277) (lf 8855504637150434525356) (lf 117657408552976))))) (node (node (node (node (node (lf 548869) (lf 136349106503696) (lf 548869) (lf 548869)) (lf 7449485359) (lf 15906611405) (lf 62129856897103)) (node (node (lf 936845489248256140) (lf 126455112319016) (lf 936845489248256140) (lf 936845489248256140)) (lf 846777897163571364) (lf 50583239688212) (lf 2056315)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 1826911) (lf 1157564759124410608)) (node (lf 8486285992611741450374) (lf 118211393151111) (lf 1044962122311188646) (lf 3293509))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 16040730831) (lf 140203773452495)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 1515701) (lf 122609976533143) (lf 68727732019293)) (node (node (lf 6375596047) (lf 138553901154406) (lf 6375596047) (lf 6375596047)) (lf 4161241136) (lf 140202699612375) (lf 3178773)) (node (lf 101716705222821) (lf 43985364615176) (lf 136904835899593) (lf 3293521))) (node (node (node (lf 11208417415) (lf 16107044894) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 16174948559) (lf 132507192107217)) (node (node (lf 99516339626131) (lf 1597547) (lf 99516339626131) (lf 99516339626131)) (lf 12685107355) (lf 16846151899) (lf 1139548160517701820)) (node (lf 1859747) (lf 55531042086981) (lf 8634112179769926238370) (lf 3195173)) (node (lf 10994736881380318609442) (lf 647235) (lf 876643) (lf 3342691))) (node (node (node (lf 13490266249) (lf 15436374118) (lf 13490266249) (lf 13490266249)) (lf 12550840499) (lf 5704933395) (lf 679987)) (node (node (lf 1761431) (lf 131954818023496) (lf 1761431) (lf 1761431)) (lf 8389107757) (lf 16980353243) (lf 140203773386943)) (node (lf 125906229502117) (lf 43435608825863) (lf 1062977070777794724) (lf 3326251)) (node (lf 7315234853) (lf 1679437) (lf 110016824868412175078228012) (lf 3342715)))) (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4058562945784431820814) (lf 1695823) (lf 69826438291535)) (node (node (lf 1543675923) (lf 136350717116456) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 121510330671253) (lf 8523833435)) (node (node (lf 3394471141484863324172) (lf 139652339056726) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 8523341871) (lf 69825364418639) (lf 3227907)) (node (lf 26940786663433) (lf 7896134315035445444742) (lf 136904835916005) (lf 3227975))) (node (node (node (lf 2617319431) (lf 1335326) (lf 2617319431) (lf 2617319431)) (lf 62125695688721) (lf 13893165199) (lf 9372026984762365821102)) (node (node (lf 46731190509587) (lf 13422362691) (lf 46731190509587) (lf 46731190509587)) (lf 2039993) (lf 122060220711062) (lf 68727664902236)) (node (node (lf 253981) (lf 16643981419) (lf 253981) (lf 253981)) (lf 680003) (lf 17248805073) (lf 3326229)) (node (lf 128104984289417) (lf 114912455614601) (lf 136905372803241) (lf 3277149))) (node (node (node (lf 1122313) (lf 11274616867) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 114912724066449) (lf 141303419314353)) (node (node (lf 14295474325) (lf 16643981379) (lf 14295474325) (lf 14295474325)) (lf 12550824091) (lf 1810525) (lf 69827243532351)) (node (lf 29139809902597) (lf 97926681115943859833552900) (lf 55531981545509) (lf 3326245)) (node (lf 1925293) (lf 876635) (lf 1925347) (lf 3260781))) (node (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 12550824083) (lf 14698586323) (lf 2056371)) (node (node (lf 101165137297544) (lf 117661971955796) (lf 101165137297544) (lf 101165137297544)) (lf 68723570810909) (lf 139103053766813) (lf 1153061708313116862)) (node (lf 25841275035655) (lf 56630687948871) (lf 61029808136231) (lf 3309875)) (node (lf 11879686309) (lf 6241755205) (lf 139104396091597) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 6375989319) (lf 110621361578709332567638062)) (node (node (lf 3422740499) (lf 13087703092) (lf 3422740499) (lf 3422740499)) (lf 12013854871) (lf 990909030104334484) (lf 17114833147)) (node (node (lf 990878240020267148) (lf 131956697071716) (lf 990878240020267148) (lf 990878240020267148)) (lf 11732696719070832476190) (lf 12913288357382577635406) (lf 3318163)) (node (lf 26391030841352) (lf 1646665) (lf 132506789404873) (lf 3162443))) (node (node (node (lf 4765048839) (lf 1597470) (lf 4765048839) (lf 4765048839)) (lf 62125695672337) (lf 1712209) (lf 62129856946225)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 8255152219) (lf 68726725247036)) (node (node (lf 1335331) (lf 17046683755) (lf 1335331) (lf 1335331)) (lf 1728707) (lf 17181688028) (lf 3277079)) (node (lf 8560118005452542083208) (lf 936859236700815496) (lf 9150666052579048063144) (lf 3244383))) (node (node (node (lf 9740061023700435124228) (lf 548899) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1080961229026295952) (lf 16174948553) (lf 9445818464107209818288)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 68725718556749) (lf 69827176415294)) (node (lf 55528894341157) (lf 125908377247941) (lf 55531914428452) (lf 3260711)) (node (lf 1532067) (lf 1794253) (lf 62129722662989) (lf 3244399))) (node (node (node (lf 113809185431687) (lf 17046986878) (lf 113809185431687) (lf 113809185431687)) (lf 29140480991253) (lf 14698569875) (lf 137454121795762)) (node (node (lf 12349259912) (lf 15772319828) (lf 12349259912) (lf 12349259912)) (lf 139100906021021) (lf 16980353229) (lf 17249067261)) (node (lf 10847144907794593103878) (lf 98531217821735768159698950) (lf 60480052314150) (lf 3277119)) (node (lf 12684992677) (lf 6241755149) (lf 139104127590573) (lf 13087408144)))) (node (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (lf 12819226767) (lf 7449731087) (lf 132507192058031)) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (lf 101167016493206) (lf 51682885648454) (lf 17114816699)) (node (node (lf 2080595991) (lf 15435915366) (lf 2080595991) (lf 2080595991)) (lf 4228358193) (lf 17114587355) (lf 3211529)) (node (lf 101716705222823) (lf 44535120437257) (lf 128108608430249) (lf 3293515))) (node (node (node (lf 11208302727) (lf 15301640222) (lf 11208302727) (lf 11208302727)) (lf 7583703057) (lf 62127843385361) (lf 62129789829168)) (node (node (lf 10182981059645553156114) (lf 15435874371) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4228341811) (lf 6376087579) (lf 139104127525053)) (node (node (lf 811043) (lf 139654083887216) (lf 811043) (lf 811043)) (lf 55530505183301) (lf 1859683) (lf 3244321)) (node (lf 876589) (lf 647245) (lf 9150666052578913616040) (lf 3342687))) (node (node (node (lf 11342520455) (lf 13423108168) (lf 11342520455) (lf 11342520455)) (lf 3557187603) (lf 8855378520966094717072) (lf 1007699)) (node (node (lf 1237139) (lf 125357748158536) (lf 1237139) (lf 1237139)) (lf 68723570860061) (lf 12839492372788973043788) (lf 141304358887615)) (node (lf 88255274414894044026257412) (lf 1026937276964839618) (lf 1062977070778040516) (lf 3195179)) (node (lf 3288703013) (lf 1925327) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 5435957257) (lf 109962437656616) (lf 5435957257) (lf 5435957257)) (lf 29140413874196) (lf 51132995510293) (lf 17181909176)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (lf 139100905906333) (lf 121510330736797) (lf 141304224751857)) (node (lf 127004935774343) (lf 127008023060679) (lf 127008828350631) (lf 3178821)) (node (lf 15906218125) (lf 15906513101) (lf 9298240007368015970476) (lf 125353990062096))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 4228243495) (lf 14832738445) (lf 62129856897071)) (node (node (lf 936845489248256136) (lf 11275165736) (lf 936845489248256136) (lf 936845489248256136)) (lf 846777897163571348) (lf 121510330785989) (lf 8523849851)) (node (node (lf 4093878293) (lf 131955757547606) (lf 4093878293) (lf 4093878293)) (lf 4228341791) (lf 69825364451415) (lf 3162371)) (node (lf 1384489) (lf 127007486173319) (lf 1071984270166769830) (lf 3342661))) (node (node (node (lf 2508919334607006007301) (lf 136349911810076) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3288719401) (lf 14027448463) (lf 140203773452463)) (node (node (lf 7748434236364146507923) (lf 136351522422836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622837) (lf 122060220809414) (lf 68727732019261)) (node (node (lf 6375858207) (lf 139653412798566) (lf 6375858207) (lf 6375858207)) (lf 1597507) (lf 140202699579599) (lf 3227925)) (node (lf 97318121808009) (lf 114912455614661) (lf 136904835899561) (lf 3178845))) (node (node (node (lf 13355901063) (lf 16643981342) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 14027448465) (lf 132507192074449)) (node (node (lf 117108525670547) (lf 1925315) (lf 117108525670547) (lf 117108525670547)) (lf 16845873339) (lf 14967070875) (lf 1153060608667254972)) (node (lf 1351717) (lf 55531042021381) (lf 1876069) (lf 3227941)) (node (lf 1433773) (lf 745551) (lf 1007723) (lf 3178861))) (node (node (node (lf 900812294115631238) (lf 1925155) (lf 900812294115631238) (lf 900812294115631238)) (lf 12148170899) (lf 6107619411) (lf 67076786634802)) (node (node (lf 14429642899) (lf 136352864600136) (lf 14429642899) (lf 14429642899)) (lf 8389107741) (lf 14832853149) (lf 1153061709118554334)) (node (lf 810742502202319010) (lf 56630687899719) (lf 1892455) (lf 3309873)) (node (lf 7315365933) (lf 5436448837) (lf 139104396091621) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 5436465223) (lf 69826438291503)) (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 12819308723) (lf 120960574963908) (lf 8523833403)) (node (node (lf 121506572181645) (lf 126459138850916) (lf 121506572181645) (lf 121506572181645)) (lf 8523341855) (lf 52232641437727) (lf 3252619)) (node (lf 26940786647049) (lf 8486430125394151096454) (lf 128108608659657) (lf 3260743))) (node (node (node (lf 4764803079) (lf 11274616862) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 46732801122323) (lf 13423370312) (lf 46732801122323) (lf 46732801122323)) (lf 12416622761) (lf 999917328870719638) (lf 68727664902204)) (node (node (lf 253969) (lf 16644923512) (lf 253969) (lf 253969)) (lf 811075) (lf 17248788689) (lf 3162391)) (node (lf 6789194545579406164104) (lf 128106595147913) (lf 132506789159081) (lf 3293533))) (node (node (node (lf 40134925950983) (lf 11275624488) (lf 40134925950983) (lf 40134925950983)) (lf 797232803100295312) (lf 16174948557) (lf 9445818464107210014928)) (node (node (lf 14295670933) (lf 16644595832) (lf 14295670933) (lf 14295670933)) (lf 16845856923) (lf 68725718605909) (lf 69826438225983)) (node (lf 55528894308389) (lf 117111747322053) (lf 59930162274341) (lf 3162407)) (node (lf 1433763) (lf 12175328519692063703106) (lf 2056427) (lf 3309933))) (node (node (node (lf 112161729937549) (lf 16107462768) (lf 112161729937549) (lf 112161729937549)) (lf 1482805) (lf 14295916691) (lf 1859795)) (node (node (lf 10067542152) (lf 125358553464916) (lf 10067542152) (lf 10067542152)) (lf 95509714816837451367415836) (lf 14832804045) (lf 1148555359906676926)) (node (lf 56628003282983) (lf 56630687883271) (lf 60480052543558) (lf 3195197)) (node (lf 12685025453) (lf 7315497029) (lf 139104396091565) (lf 92368640737296)))) (node (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 7449731143) (lf 110621361574202983892762670)) (node (node (lf 3025491222364862709779) (lf 109963242962996) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819161239) (lf 120960574849172) (lf 16980599003)) (node (node (lf 990895282651873428) (lf 136354743648356) (lf 990895282651873428) (lf 990895282651873428)) (lf 17114325179) (lf 12913148743045081579550) (lf 3326211)) (node (lf 26391030824968) (lf 44535120453701) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 2582715319200744800263) (lf 13422362654) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 3288670225) (lf 62127843434569) (lf 62129856716849)) (node (node (lf 46732801122309) (lf 14362894422) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 6241869851) (lf 141304224768237)) (node (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 1859779) (lf 140752388325584) (lf 3293463)) (node (lf 8560118009301034123400) (lf 1044945627757707400) (lf 8855486620552901755048) (lf 3277151))) (node (node (node (lf 9740205138888510980100) (lf 1597475) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1080961228892078224) (lf 14027399313) (lf 9445818464106941382832)) (node (node (lf 47830836371475) (lf 17047249022) (lf 47830836371475) (lf 47830836371475)) (lf 4094124061) (lf 51132995575837) (lf 69826371108926)) (node (lf 55528894275589) (lf 954875284611965122) (lf 59380406452260) (lf 3309863)) (node (lf 1925307) (lf 1925325) (lf 62129722662957) (lf 3285391))) (node (node (node (lf 113261375783055) (lf 98967321215016) (lf 113261375783055) (lf 113261375783055)) (lf 33538661720085) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 12349243528) (lf 131955623329876) (lf 12349243528) (lf 12349243528)) (lf 103915996946589) (lf 14832738461) (lf 141304358969585)) (node (lf 11745435815) (lf 118211393167559) (lf 131407277777095) (lf 3309887)) (node (lf 11611185293) (lf 7315496973) (lf 130307497500845) (lf 109960827043856)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 4058707078566841466894) (lf 140203907735759)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 104465954029718) (lf 51682885648406) (lf 16846119099)) (node (node (lf 6375596059) (lf 15772467302) (lf 6375596059) (lf 6375596059)) (lf 516157) (lf 14967038159) (lf 3227913)) (node (lf 97318121824393) (lf 43985364631620) (lf 136905372803301) (lf 3342667))) (node (node (node (lf 13355786375) (lf 15435874334) (lf 13355786375) (lf 13355786375)) (lf 91882494582086001678942224) (lf 12396576851988690042896) (lf 62129789599792)) (node (node (lf 10537312403) (lf 15436636262) (lf 10537312403) (lf 10537312403)) (lf 8254906427) (lf 4501428942933745877018) (lf 1153060609606910172)) (node (node (lf 1351843) (lf 138555109113976) (lf 1351843) (lf 1351843)) (lf 55531042054213) (lf 6913040483) (lf 3293473)) (node (lf 483375) (lf 630851) (lf 1925227) (lf 3162467))) (node (node (node (lf 13490004103) (lf 14228414548) (lf 13490004103) (lf 13490004103)) (lf 3959840787) (lf 1728595) (lf 1007667)) (node (node (lf 14429642899) (lf 126457259802696) (lf 14429642899) (lf 14429642899)) (lf 4094074925) (lf 12839352759550854397980) (lf 141304358756543)) (node (lf 99517413531813) (lf 1630279) (lf 1062977070778040484) (lf 3244331)) (node (lf 4094042157) (lf 1794243) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 44533509398537) (lf 116559507521576) (lf 44533509398537) (lf 44533509398537)) (lf 32988905898004) (lf 50583239802948) (lf 16712007864)) (node (node (lf 102265051635858) (lf 125358687682646) (lf 102265051635858) (lf 102265051635858)) (lf 851282596235411612) (lf 139103053717661) (lf 17249050873)) (node (lf 15503581351) (lf 118210990497927) (lf 131407143297191) (lf 3195205)) (node (lf 1433647) (lf 14832738501) (lf 9298226494919463764140) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1272349c5c70d25 0x98c14d494586ce 0x252634386d4928f 0x44a4a5c461093d) (w 0x11fa4a6c1f503ee 0x155a4a7c6ad0cba 0x1b524a8c5d3067e 0x74408149538cba)) (q (w 0x255e201806e92ab 0x128a4acc527094d 0x19c42c1495b86ce 0x257e30186d292bb) (w 0xd624b0c66b0dcd 0x1a5c35f848f0bce 0xb14081496388da 0x127a4b2c1150236))) (q (q (w 0x19ac24849678cca 0x1a5435f49698d7e 0x25b6230848092d7 0x12b24b7c6870d61) (w 0x1d524b8c51f06ee 0x179c44e47558fae 0x23ba4b9c8a51152 0x25d647b88fb0bce)) (q (w 0x12424bbc53f0add 0x16c43414979819e 0x25f62f3896a92f7 0x1f324bfc7e10f2d) (w 0x115429847cd8fae 0x260e34a86c29303 0x261615782b11119 0x1bd434a82f90d85)))) (q (q (q (w 0x26263308554930f 0x1b424c5c37d0955 0x263e24e898d8cba 0x229a4c8c34f091d) (w 0x26164c288770566 0x7624c9c6950d81 0x4fc0af81631226 0x265e1bf84ac932b)) (q (w 0x1bd44c149998a42 0x267639880da9337 0x20624cfc5ab0d05 0x125a4d0c811019e) (w 0x115429d49a3869e 0x269e2f386c6934b 0x22a238ac7150e6d 0x23f239bc8fb019e))) (q (q (w 0x23da4d4c8ab019e 0x1e724d5c8a5019e 0x7141e787630f76 0x26be31081d8935b) (w 0xa1a4d8c1790539 0x10744c749b384ce 0x16c433f44198832 0x263e1bf8018883b)) (q (w 0x1d924dac15f0519 0x12423b2c1c50e32 0x5e414f49b788d6 0x26ee135829a9373) (w 0x1b0a4dec6630aa9 0x1f7439949bf85f6 0x32c06688989383 0x13fc24849a19342))))) (q (q (q (q (w 0x271613182869387 0x271e15282a910ed 0x27261db83f90771 0x1cce39987dd0f69) (w 0x76239cc7190e71 0x233c00c47b583da 0xaa444348cf90e2 0x27362f686c69397)) (q (w 0x9ac00c49cf8a02 0x274e17d828693a3 0x263a4eac31703b1 0x5040da498f8666) (w 0x174436349d7827e 0x265e28d899693b3 0x193a4edc68d0da9 0x19cc14e49dd8bce))) (q (q (w 0x278634b84ca93bf 0x7124f1c6650905 0x13e429d47638ec6 0x279e27c89be93cb) (w 0xa724f4c42b0c5d 0x27460bd838113a2 0x10a426083ff07c5 0x132a4f5c5390a76)) (q (w 0x127a07ec47501fa 0x20d400c49ed92a6 0x50c14e4835905a 0x98c4e949ef8282) (w 0x38406e801893a7 0x13f44d149f191ae 0x27d6096883a93e7 0x18c07749f79036)))) (q (q (q (w 0x27ee02680f693f3 0x9e24fec2e312dd 0x2a407949ff829e 0x280e1a985609403) (w 0x1f4a502c66504f5 0x184c503c3cf12fe 0x282e34a86e69413 0x1d7c506c7dd0e19)) (q (w 0x7e42fe4a0f801a 0x762508c55d0ac2 0x1e62509c2f305f2 0x28361e7800d141a) (w 0x154a50ac7dd0f31 0x98c1444a178cb6 0x286e2f9855c9433 0xa1a50ec5f30abd))) (q (q (w 0xbf40ec4a1f85a6 0x86403c4a2185ea 0x28960a785549447 0x29a38bc7190e2d) (w 0x19842a8471984ce 0x762514c47f144f 0x9a433a4a2b83ea 0x28be238869f145b)) (q (w 0x642062c0c51365 0x9a40ec49b3829e 0x28ce34386ac9463 0x120251ac6970ce9) (w 0x7cc3274a37816a 0x193c2ff8a398cae 0x28f634e81d89477 0x1aba51fc2390329)))))) (q (q (q (q (q (w 0x290e1718a418bb6 0x32522c33f08fd 0x2392386c70f0e1a 0x2272387c8dd0ba6) (w 0x1ab2523c897067e 0x28c414d4a4987de 0xa12525c14102fe 0xb2c33a4a4d84c6)) (q (w 0x5040ec8a4b04d2 0x283c0e24a4b82fe 0x293e0b28a4c941f 0x9ea528c2a71431) (w 0x1d7c0e24a538cbe 0x295632d85508ebf 0x7623ccc799079d 0x1ac2178c2f705e2))) (q (q (w 0x296623f8a578cba 0x26ca52dc33f073d 0x278c13e4a5d8472 0x29860fa828694bf) (w 0x251a531c2a71499 0x17d42af4a65854e 0x29a619c848294cf 0x32535c65f0da9)) (q (w 0x128a383c7090e0e 0x173c51e470981aa 0x29b619c847e947b 0x20c2537c30f1075) (w 0x1a543744a71861e 0x29d6187883694e7 0x1aba53bc30f1071 0x1a40424a7985c6)))) (q (q (q (w 0x29f632f86b094f7 0x9ac33a4a7f84f6 0x4b44184a8188de 0x2a16156867e9507) (w 0x9ea543c0a901e1 0xc3c36a4a89816a 0x2a362e986ac9517 0x12a2547c2b30cfd)) (q (w 0xb3433a4a9188d6 0xc3c4a442cd859e 0x2a4e02680ec859f 0x25fe1e7897f0f65) (w 0x3da54ac2c50601 0x3542504a9780ca 0x1bbc34286b09533 0x2a7611c882e9537))) (q (q (w 0xac433f4a9f908a 0x2a8e0fa83029543 0x1b42552c0a308ed 0xab43404aa78c16) (w 0x2aa619c84968d03 0x2a2a555c4210a65 0x198c2a94a8b8a22 0x13644b64aad84fa)) (q (w 0x19d2558c0b5155f 0xf842e688c7154a 0x19842b74aa58b9e 0x180c3684ab38942) (w 0x2ade26c8480956b 0x19ea55cc4550b69 0x2af62c98abb8e06 0x2afe0e381cb0635))))) (q (q (q (q (w 0x1634560c5430b09 0x2b1631381d89587 0x129a563c2c30605 0x146c2534ac98a3e) (w 0x11cc2554acb88e2 0x15e432c4acd81ce 0x18644524acf8caa 0x2b4e19c856295a3)) (q (w 0x15c256ac43d0fe1 0x1f843bf4ad78a7e 0x9940b482848eff 0x12414e42658396) (w 0x51c1464ad9808e 0x2b76215862c95b7 0x26b256fc1f70235 0x160a570c60d0c1e))) (q (q (w 0x166433f4ae38a86 0x2b9e10b818495cb 0x2ba633989df0536 0x2b9a575c03d01e9) (w 0x12ac14e829b15b2 0x196c2b74ae781ca 0x13d4224853a95db 0x2bc61cb847e95df)) (q (w 0x120a579c6870da1 0x2bd61ca8461148e 0x27ba57bc4450a71 0x2b9e5738af981ca) (w 0x2bee222851f0a71 0x14d257ec4f70a75 0x2c0628d8aff89ce 0x155a581c5d30d5d)))) (q (q (q (w 0x14444244b058ba6 0x2c264858b079286 0x2c2e255857b0539 0x133424b4b0d81ca) (w 0x2c462c6867e961f 0xa2414382c31545 0x2c4e065828c9547 0x14c58ac43d0749)) (q (w 0x2c6619c840a962f 0x23c258dc5e70d81 0x128258ec8f70c06 0x8443da4b1f86ce) (w 0x2c8601f85848f6b 0x11ac591c0cf0925 0x2c9e1fe853a964b 0x12b238bc7170019))) (q (q (w 0x14842564b298a36 0x2cb60f985629657 0xa72597c0530749 0x118458f4b318306) (w 0x2cd6161831a9667 0x14e24eac31913a9 0x86c14c4b37886a 0x1a5418c86e91673)) (q (w 0x251c10b829c9677 0x1a640ec8b3d84c6 0x10f4301863e967f 0x251c59e8b349683) (w 0x2d0e1c083b8966b 0x12a2530ca610511 0xc1414f4b458a42 0x18f25a3c6d702d6))))))) (q (q (q (q (q (q (w 0xb4c56d4b498c06 0x8e411b880295b7 0xb9c26c896e9697 0x2d3e21e8640969b) (w 0x2225a8c9d5128d 0x14fc2b94b5388b6 0x1b125abc36716ab 0x1a1c5454b598d0a)) (q (w 0x98c59a828696b7 0x98c59d8a12966b 0x11542ca83b896bb 0x2d8604f867496bf) (w 0x12425b1c0450531 0xd442ae4b6589e2 0x141429a4b678bd2 0x2ade05a8ab696d3))) (q (q (w 0x1b4a5b5c5430b01 0xe045af4b6d8d0e 0x1bac3108a3c96bf 0xb9c40b4b6f8dda) (w 0x28543c04b7191d2 0x158a50ac34b079e 0x2dd635f8b738cd2 0x2dde474833f1231)) (q (w 0x288a5bcc1f702d1 0x4fc5bc4a238082 0x1a862e786a096f3 0xe4a317c5cb0c5d) (w 0x172c31543938666 0xe2e199838a8c57 0x15121c7c333071d 0xccc1c64545866e)))) (q (q (q (w 0x11de19a8476871b 0xd5a1aec33106b9 0xcc41ac43578662 0xd6e198835a86b3) (w 0xe420c2c1410309 0x172c31643918666 0x17ee2e485fa8c5b 0x17fa2fec5c90bf9)) (q (w 0x4fc0b445ff8b92 0x59e09f816682d3 0x1ed24f4c5cb13d1 0x172c56e47b5827e) (w 0x267e381899e95bb 0x178a2f2c5c10bc9 0x17042f045e38b82 0x5ce09c81728bc3))) (q (q (w 0x9820bac13902e9 0xca41a642618276 0xd2e194834a869b 0xdd21b8c32b06e1) (w 0xcac1b943758656 0x56609b815886e7 0xd2230ac5c30c29 0x170c30b43498652)) (q (w 0x18462e186108c2f 0x1502309c5c30c25 0x4dc0ad45418b8a 0x57609b815c82b7) (w 0x27aa4f8c87513e1 0x75413249eb8662 0x258e1ef896284cb 0x10624e8c33313a1))))) (q (q (q (q (w 0x170c57044198a1a 0x1c4e389800c95c3 0x32385c70b0019 0x1d6c0e2400d8e22) (w 0x1d6e3ae81c48e23 0x9820e2c7610389 0x1dac130475d8ed2 0x9863b682608ec3)) (q (w 0xf3a3b4c795079d 0x1e6c1e7476b8f2e 0x1e563ce83ce8edb 0x15021e7c79f079d) (w 0x1f142a047978f82 0x1e763e185408f37 0x1a4a2a0c7bf0a81 0x1f8c349479f8fca))) (q (q (w 0x1dc63ef87708d27 0x1d3a397c7df0e5d 0x1f7c3c4474f8fbe 0x1c463ef87108f13) (w 0x15023b4c7df0ed1 0x1f843a245418fbe 0x1dbe3f0876e8e8b 0x1f223d4c7e10f51)) (q (w 0x1f8438547bf8fc2 0x1d6e3f0875a8e17 0x1c7a3b5c7e10ed5 0x1f74393471f8fba) (w 0x1d1e3ee87468e4f 0x1e023a9c7dd0ea5 0x1f743c647818fba 0x1d763ee875c8f1b)))) (q (q (q (w 0x1d223cbc7dd0f2d 0x1f5c3c147498fae 0x1e3e3eb878e8f07 0x712006c7d70019) (w 0x1f5c3b641c58fae 0x1c863dd87208edb 0x1cea395c7bb0e55 0x1eec39f473b8f76)) (q (w 0x1e163dd87848e7f 0x1e923c8c7bb0f21 0x1eec3d747a58f76 0x1ee63dd87b88f5f) (w 0x1e52389c7bb0e25 0x1dec3bc47958f76 0x1d363bd874c8ef3 0x1c8a3acc77b0eb1))) (q (q (w 0x1dec39647238ef6 0x1d063bd87408e5b 0x623bdc8c70031 0xcd400c43d987b2) (w 0xcc61988018866b 0x623ddc8570031 0xc9c00c47c1918a 0xcce1998018864f)) (q (w 0x6219bc3370031 0xf7c00c43d387a6 0x1f0e43d801887bf 0x623e2c8bb0031) (w 0x22cc00c47c9915e 0x1f7646980188faf 0x623efc8d70031 0x22dc00c47e19196)))))) (q (q (q (q (q (w 0x1f9645f80188fc7 0x6242bc8950031 0x205400c47f58fea 0x5e00b83e28033) (w 0xf8a40ac85b07c5 0x21ac40a40138026 0x1dee435877a87c7 0x1eea2a2c1450a89)) (q (w 0x21a43e047bb826a 0xc9e42c83268f83 0x1e6a19bc145066d 0x4f43ce479b827a) (w 0x150609e85408f3b 0x1f0a09ec13d0f2d 0x218c3e24797909e 0x1f1642e87c88f87))) (q (q (w 0x1f723e4c85f0fad 0x21d43ef47d790e6 0x1f7e43787e08fbb 0x1f923f0c8610fc5) (w 0x214c42b47e390ca 0x1fb63f687f48fcb 0x258a00cc80d0031 0x3c4aa47f587aa)) (q (w 0x215e331827c902b 0x158a42dc14f1559 0x133433786b50ba2 0x155a43dc4970926) (w 0x26f413c4895829e 0x2d7a459c14f115f 0x11bc19a48b780be 0x20a245dc4f10922)))) (q (q (q (w 0x283a45fc2e105c6 0x534462c25d04b6 0x5a2463c27f04f6 0x234e14488cb94c2) (w 0x24bc0098017119d 0x38406e833091af 0x38406e88ce92ab 0x2ab60bd858492c7)) (q (w 0x193a5afcaa30531 0x4a5bdc5e9089e 0x2b5a5bec51d0a46 0x1b0a5a3c603168e) (w 0x2e062fd8b7f83f6 0x124424b84010cd6 0x94a5c1c4f112d2 0xc0c1434b858422))) (q (q (w 0x1a76336869d14c2 0x120a5c3c9d50535 0x30c3cb4b89816a 0x8f42e98b4e9717) (w 0x11542d783b8969f 0x225c1b3889e971b 0x11a41b4870c971f 0x1e525c8c49f0946)) (q (w 0x227a5c9c50f0a12 0x23aa5cac8a50c06 0x20425cbc91b067e 0xcd25ccc2e305ce) (w 0x1afa5cdc9df02f2 0x11142984b819702 0xcc25cfc523173b 0x125c4bc8ba188de))))) (q (q (q (q (w 0xa6418b87b49747 0x165c4ae81b7036a 0x25725d2c17b0c32 0x1e5a5d3c6190b2e) (w 0x1f925d4c0e101ba 0x160a5d5c0e101ba 0x197c4ff4bad82f6 0x1df41a44baf9606)) (q (w 0xa345bc811a9763 0x154c32d86ac96f3 0x11942318a0c9767 0x2ed64f1827a941b) (w 0x2ede0b78171141d 0x18f25dcc6950dd5 0x7e40b44bbb8c02 0x1b1c361866d050a))) (q (q (w 0x2efe33584aa977b 0x2f0630085050dcd 0x2f0e2e085c30c79 0x2f1609c81370321) (w 0x17925e3c029066d 0x120a5e4c7950f9e 0x5d40c84bcb8152 0x13344ec4bcd8a9a)) (q (w 0x2f462a48666979f 0x1b525e9c6990d85 0xdec1da4bd58a0a 0x2f6627d899097af) (w 0x2f6e29f86030add 0x2f7649b80130fb9 0x18ea5efc4cd0901 0xc4436a4be18ba2)))) (q (q (q (w 0x2f96081811897c7 0x23445f3c5d30aa1 0x2fa6194832f1172 0x17042e386af1261) (w 0x2fb63438b0297d7 0x1ac25f7c5c70d59 0xb7616e8bf18d16 0x2fce10182050da5)) (q (w 0x2fd6196832908fd 0x80e10182050dad 0x17043b487c70bc5 0x1e825fcc1e117ef) (w 0x7842f147a18ed2 0xd2438b878697f7 0x282a5fec3290046 0x17142a94bff8de6))) (q (q (w 0x2fbe2e08bee9803 0x64a601c53f0ccd 0x28a2602c139026e 0x2fc2603c5dd068a) (w 0x29543564c0985b2 0x15ca605c5dd07ce 0x80456b4c0d8066 0x14fc2a94c0f840a)) (q (w 0x12141a28a0c9823 0x15ba609cbf50902 0xc46064c158836 0xd261f38348981b) (w 0x154260bc6190cad 0xfcc2ab4c198a7e 0x19b43614c1b87da 0x1d943e84c1d8516)))))))) (q (q (q (q (q (q (q (w 0x1b4260fc5c117f6 0x1b52610c5c70b86 0x1542611c3090d1e 0xdf42c04c2587e6) (w 0x30a630c8595184f 0x202a615c6f31089 0x174435f4c2d85f6 0x30062e08c00985f)) (q (w 0x30c62ef81df0d5d 0x30ce352854b0ccd 0x30c261aca550d5d 0x199a618c5df142e) (w 0x4c3e14c3788f6 0x34424a4c39802e 0xc1436a4c3b88d6 0x30fe09f8330987b))) (q (q (w 0x28a2620c5050959 0x3102514c3e707d6 0x1f543094c4186be 0x17042e285508fab) (w 0x311634786d29887 0x264a623c61f1415 0xa824c9c2f90bde 0x5c1994c4982d6)) (q (w 0x3136187883c9897 0x313e1f383eb129d 0x31463ca87cf0bc1 0x1d8a507c2e5141d) (w 0x160a629c227045e 0x1f8262ac61d02fe 0x315e48280170026 0x12aa3bac7750629)))) (q (q (q (w 0x1baa62cc37f01d2 0x1a54379899313aa 0x316e61189ac9327 0x1b1262ec46308fd) (w 0x18043684c5f8d32 0x996163826498c3 0x124424983ff06b1 0xa62632c0c918c7)) (q (w 0x5a45264c678636 0x5b40ca4c69854e 0x307617d8c1c98d7 0x2f7649b801717b9) (w 0x24da636c42b0ddd 0xa12637c5cf0dce 0x31ba142c143027e 0xdfc6254c6f8b96))) (q (q (w 0x4c3ef4c4b86ee 0xcca638c92b002e 0xd741db4c738192 0x28d41f149c99392) (w 0x28d619b83330286 0x31d602d84590771 0xeca2a2c5cd0a89 0x87c3154c7786ba)) (q (w 0x31ee5dc8a0b18f3 0x12b263ec4c30d41 0xcd263fc37f01d2 0xd741da4c8188e6) (w 0x320e30f8a3a86bb 0x3052642c06b0235 0x17742a84c1586c6 0x2fd44584c87867a))))) (q (q (q (q (w 0x322e20083589913 0x211a1b8c03506e1 0x103c2b74c8d825a 0x1f4c30a4c8f8826) (w 0x324e0a382889923 0xcac194839f1159 0x325e29284a6992b 0xe3a64cc1e502b1)) (q (w 0xcca64dc5770856 0x11c2498c9d8132 0x10a4252838c993f 0xb2c35044a5808e) (w 0x28c23b46d98db2 0x1c443e385e09943 0x5a61a981689947 0x3296006873501b5))) (q (q (w 0x5ac653c0d5053d 0x32ae06582869953 0x18ea656c4430a71 0x180c5794caf8c06) (w 0x32ce37f867c9963 0x1c265ac6f90cf9 0x21c0f88407021e 0x174c31e410f8106)) (q (w 0x32e6380864e996f 0x125a65dc7010d7d 0x179c35f4cbd89e2 0x33062ac8b80997f) (w 0xe82661c5d31869 0xfc1c74cc5867e 0x12a4255851f198f 0x2c8601e8b209993)))) (q (q (q (w 0x332e14e803d01e5 0x1ad2661c2e31985 0x12a2666c2e30ba6 0x277c2554ccf81ca) (w 0x17c19a4cd181ca 0x3356214838e99a7 0x335e23984ab0952 0x336630283630add)) (q (w 0x3da66dc6030dad 0xd2a66ec0f10076 0x26b266fc7070efa 0x1b5420b860b0d1e) (w 0x157a670c49d0dae 0x2a4a671c5eb02ca 0x2a4e24183a50152 0x157a672c0bf0f2d))) (q (q (w 0x87c59c4ce78a86 0x33a623584aa9673 0x2992561c1831585 0x6125b1c26316c6) (w 0x18243684ceb808a 0x106620c841e99db 0x123a20fc60906c2 0x11ac2474cef8672)) (q (w 0x1bac59c8a3c99e3 0x1552679c9d50dda 0x33de29f8cf5867e 0x196267cc353091d) (w 0x2a45304cfb88aa 0x293e17b8a4e99fb 0x120a674c0e919d1 0x115429c4cff944e)))))) (q (q (q (q (q (w 0x12cc25c84809a03 0x340e1718bae8973 0x22c2682c543071d 0x115c64a4d078906) (w 0x4bc4194d09886a 0x343622d85369a17 0xde42c04d0f8e02 0x1b9a688c62506f3)) (q (w 0x10d42994d138c32 0x2aae28f8aaa9a2b 0x14ca68bc04d0741 0x1fca68cc51f0886) (w 0x1282685c0631a16 0x345a68dc32d0656 0xc9a68bc3290656 0x347e2228d1d802e))) (q (q (w 0x3486194832b0741 0x348e19783291449 0x59a692c6870ccd 0xd4c43d4d2783f2) (w 0x34a603280f290f7 0x347a695c6250b11 0xd4c2494d1f889e 0x34be5aa88bc9a5b)) (q (w 0x1afa698c4ff0d89 0x111c29c4d338bda 0x12a421484aa9a6b 0x2f565ea84a89a6f) (w 0x2ee269cc06101d9 0x166433c4d3b8de2 0x347e4618d1e8b33 0x125a69ec5930cf1)))) (q (q (q (w 0x11c2544d3f89de 0x131c0814d41894e 0x350e02680ee898f 0x35026a2c3850959) (w 0x17407a4d4788d6 0x1a9e35385509a93 0x12aa6a5c7030cf1 0x348c43c4d4d808a)) (q (w 0x32f42ac86789a9f 0x31e43754d5192d2 0xd4c2ae4d538dce 0x19cc35d82869aab) (w 0x1aee0678b23092e 0x2f626abc2e104f5 0x3344e14d5988d6 0x3ba6aec46b1ab7))) (q (q (w 0x357e194832d1796 0x14d26b0c66b1a81 0x2c9c3634d6389f2 0x359e22485329acb) (w 0x35a622483510769 0x113c22280131a3d 0x179c35f853b0d2e 0x125a68fc8c30e02)) (q (w 0x35b60678d6b86a6 0x265e4b889970025 0x34726b7c46f0921 0x351268ec8c30026) (w 0x35c628f8d4581c6 0x38c1bf8d69132d 0x7f42fe499780be 0x35ce06a8d1a9ad3))))) (q (q (q (q (w 0x34b26bac0d501dd 0x150c2b04d7788de 0x278628d89e09af3 0x341a6bdc5231a39) (w 0x3472683c0a9019e 0x132a6bec51b0a3e 0x3492265c51d0d36 0x1afa6bfc32f065a)) (q (w 0xfe41fe848f0cd6 0x29061728a409b03 0x360e11e843d0c7d 0xc9a6c2c4711a81) (w 0x166c33f4d878186 0xcbc195856e9b13 0xacc33e4d8b8c06 0x363e11c863e9b1b))) (q (q (w 0x9e26c8c2e30d69 0x11cc4c54d9385c6 0x365e06580f09b2b 0x26da6ccc06511a5) (w 0x1ac0444d9b819a 0xbec4d34d9d88a6 0x36860a385649b3f 0x16e2311c6230ca1)) (q (w 0x17c1ec4da3830e 0x369e02f80ee9b4b 0x26da6d4c05d064d 0x36941db4dab819e) (w 0x21646258d1d159a 0x35f42544da59186 0x36960728da508e2 0xeea6d6c3050541)))) (q (q (q (w 0x6526d2cda50892 0x342c6d24daf82d6 0x369623884a89a17 0x12b42398385064d) (w 0xe166be80e50952 0x13046af848f1161 0xe1468e84710952 0x13bc247438581ca)) (q (w 0x22c26d8c46b1afb 0x3941c28db11abe 0xa740bd8cc8870b 0x3946d4826b08e6) (w 0x22b468b83849b53 0x349c2ae43859a16 0x20ca685c66f0ac2 0xcac250849d0246))) (q (q (w 0xe161c288b5065a 0x35d268bc4550775 0xcb46834d278152 0x30c6bb4d078652) (w 0x35de02f80f49aeb 0x3846654db381c2 0x36d601f80f49997 0x3ca6dbca870905)) (q (w 0xcb4690804d1796 0x10a468e4db98652 0x123c25584a90982 0x36c6072846b1b62) (w 0x3946d88db91161 0x3cc1d78cd09b73 0x120c2b980a902d6 0xcbc194832d0656))))))) (q (q (q (q (q (q (w 0x36ee2c788bd01ca 0x11ac6ba8c59064d 0x36e44568dbb1162 0xb841924c59870a) (w 0xc1406688130472 0x5ac4ef829f0926 0x36e6197832b0ae6 0x2c8c079805f15d1)) (q (w 0x21646dc8893019e 0xcac54c88bd10f2 0x16a462c88b5065a 0xe142d088c90b1e) (w 0x36e606a80f095d3 0x22c424184a10152 0xca4196832b15d2 0x3d2574cc59116a))) (q (q (w 0x36ee4568d21009a 0x316445a8a9915d2 0x22d2574c32d0656 0xcac06a80e50942) (w 0xc3c4194c59865a 0x36fe56683269b7b 0x22b4690804d1abd 0x1b142e886409b83)) (q (w 0xebc02f8dbe9b87 0x22c26afcdc11abe 0x357e1c28d5f1b62 0xb8c46884fb1335) (w 0x3474182832505a6 0x36c6339846d0542 0x43c40981310fe5 0x36c4249848f019a)))) (q (q (q (w 0xeac193804306f6 0x224c2b9816b075e 0xcbc45e832b054a 0xfec2718d1c8757) (w 0xed42138db1091e 0xeac193805f0096 0x15bc0b5860311aa 0x232445e82390ae6)) (q (w 0xcac2d0858f1aea 0xaa443c8385065e 0xeae57482a51126 0xa841d7c3050649) (w 0x63c2b988bd0306 0x9ec13f82590316 0xc9c40982e1084f 0x3bc05480c3019a))) (q (q (w 0xeac4568d21009a 0xaa443c832f0656 0xeae57482a51126 0x348445683b10a65) (w 0x2a428280ef009a 0x3224241849d099a 0x357c45a83ab1162 0xe14194832d0656)) (q (w 0x1ccc06d438598b2 0x2c00483c50a32 0x1c044d3400b8796 0x15439087568757) (w 0x140c6807f02e6 0x1bcc35f40058012 0x19f203fc6950bce 0x5ec69743b18de2))))) (q (q (q (q (w 0x9d433343c582d6 0xaa46a788928927 0x1946a746f1854a 0x2ba603283ba8e67) (w 0x22e2644c237032d 0xa6a399c3850e66 0xb8c4594d2f8ce6 0x36a26afc8791a9f)) (q (w 0x21e415480f50e66 0x3941c288b91a46 0x1ccc1d088ac9b53 0x1cce194832b009a) (w 0x25aa6d8c4f1091d 0x37062788dbf8dea 0x21e46e2c2a901e9 0xe1445c87331a46))) (q (q (w 0x1cce6d488b51ae6 0xa226b9c17b0539 0x324c2aa4da9819e 0x22e419783291a0e) (w 0x224c1528263070a 0x2d4459a43858e66 0x33c53089550e67 0x98c1c288c310b2)) (q (w 0x371e07280f09a0f 0x372601e803f19a1 0xd4c6dd4dcb81ea 0x342429d4dbb870a) (w 0x25bc02984cd0fe6 0x1c1443c82e31a42 0xa9415682a91126 0x1b2431886a31b76)))) (q (q (q (w 0x37361c28353115a 0x14ca6e7c3af053d 0x3bc6c3848d16fa 0x13402987f31a12) (w 0x36ec15488791a42 0xd544618dcd11aa 0x12361c28353115a 0x123624686a317d1)) (q (w 0xa941548d5f1125 0x146e74be98652 0x15cc64a816b0412 0x22b445e8d210ade) (w 0xcbc19585af0b2e 0xf1619583c4800b 0x325618282250649 0x51c1e2829f0362))) (q (q (w 0x1419783290aaa 0x12344648d2310f2 0x341c449400597d2 0x2712002cbe9000a) (w 0xb8c17388931342 0x2fa400282d308f2 0x146dd88b8800b 0x12362828532878b)) (q (w 0xcac05484271b0d 0xa9444982e3065e 0x22b415488791a42 0xe1400288b906a6) (w 0x348402680ef078a 0x1445c8353115a 0x14746bd4005870a 0xf164b586eb0802)))))) (q (q (q (q (q (w 0x109e27886950dea 0x357445a85110939 0xcb4195812d1026 0x20ce00288d11066) (w 0x25ac0fd89d5084d 0x20cc46a86f51336 0xe14461885909e2 0xe12002c00511a2)) (q (w 0x121e2c695078a 0x161c2885912aa 0x1b12213c5a51509 0x3041444833899a) (w 0x19407a49c582c6 0x341e6cc80f297d3 0xcb45e58c5901e1 0x2f2e00288b10652))) (q (q (w 0x2f2a684c5210dcd 0x148c62346f18de2 0x11fc2668d1e988f 0x14458832d0652) (w 0xc9245cc6f11172 0x9dc3888667057e 0x5d40c8814904ea 0xcbc00488c110aa)) (q (w 0xca424182a910f2 0x22c45e582a51126 0x347e3a7832d000a 0x6e430585e50c79) (w 0x1bc41df8d8b1a3e 0x2f2c15488790472 0xf1417e89d49a3f 0x347c46a86f51336)))) (q (q (q (w 0x1eb43e688b91192 0x216446884e10f4e 0x13341e583bf1186 0x120c05a881308fe) (w 0xa94449832d0652 0xf1600288b11796 0x14cc23883f91a39 0x2cac2908b451556)) (q (w 0x4840054385870a 0xe1445a8d1b093a 0x11fc266832b11aa 0x22c462c832d0652) (w 0xf141718325000a 0x2e5e582a51126 0x6441e5c75302e9 0x362c13a8a410ebe))) (q (q (w 0x35fc343830d0612 0x215411c83250016 0xaa443c80091182 0x1445883290906) (w 0x224c1e282e3065a 0x328a004cbcb054a 0x36f41928227045e 0x35fc343825b0d5e)) (q (w 0x21e41df88c110aa 0xf1417186f10552 0x245e582a51126 0x116c2828536877f) (w 0x8dc45a87f3093a 0x235400586fb070a 0x316400488c9077e 0xcb4195847f099a))))) (q (q (q (q (w 0x2f2c15488790652 0x59a002c0051162 0x1e943ab400983ee 0xa8c143400b8882) (w 0xa8c0b18a18870b 0xf442228c82877f 0x5c3e443c58df6 0x1f22378c8f50026)) (q (w 0xe2464047a58182 0x1f223e6c4ad0952 0x85431647f3817e 0x215623084a09027) (w 0x22e61f984b3079d 0x59a464c6190b0d 0x8240b94aab83ea 0x2ab25e5c56f0ae6))) (q (q (w 0x288462f4c598a86 0x2dc38b4c5f83b2 0x11c44f04c81815e 0x112400949e189ca) (w 0x27545394c838886 0x7ec16181d89a37 0x9ea68ec6c30d7e 0x11c464b48c5918a)) (q (w 0x347e17586b0992f 0x9fc12e80251949 0x12b2652c47d04f6 0x164462c4d2181ca) (w 0x2646277899098b3 0xfcc61981e51945 0x1ad2651c6b10d5e 0x10c43154d2383ca)))) (q (q (q (w 0x348c13c4d5f8442 0x7441804d2385d6 0x1e543494d7b838e 0x38406e87ba9aff) (w 0x2d861658b609b0f 0x32d267eccfd0901 0x3942554d8b854e 0x2c365868ae69b33)) (q (w 0x12546ddc4cd12dd 0x36f6067828705a6 0x34824d8c0e91361 0xa8c50c4dcd8a42) (w 0x373c0af87329b9f 0xa8c6c38867026a 0x1cce06087ba826b 0x361c14e8179026a))) (q (q (w 0x27b209ac2a304c6 0x127a3ddc511061e 0x2b8a433c6ef0a0a 0x116c04349ed82fe) (w 0x8dc43687eb15c7 0x89439980410472 0x4e40c9804d178a 0xa7409a884d026e)) (q (w 0x13407682a504c6 0x213409b81390326 0x4d66c382a5026a 0x299a09cc98d093d) (w 0x11ac696473382ca 0x21b630c8a728fd7 0x309a4c6c2d30d89 0xfbc1cf4bc58a86))))))))) (q (q (q (q (q (q (q (q (w 0x373e2008356984f 0x19ea6e8c5051569 0x17843574dd38df2 0x160c215838c9bab) (w 0x38402e80ec9baf 0x5f41c085849bb3 0x376e1af8a9882fb 0x29b26eec35f18b1)) (q (w 0xb4c4ec4a6d899a 0x10240fe85fa93b3 0x4dc09d827c9bbf 0x19f26f0c13510a2) (w 0xab46594de3855a 0x379e33584949bcb 0x3ba554c0a91551 0x108c29d4de980ca))) (q (q (w 0x2a46c380f09bd7 0x199a6f0c2a91bc2 0x148429a4ded8d1a 0x2f3e1698bce9bdf) (w 0x346a6cac0df1b29 0x1b1a6f8c5ef0c32 0x113c32c4df38bde 0x13d46b24df58bda)) (q (w 0x37de22d85389acb 0x14ea6fcc46b16c9 0x37f627a8dfb889e 0x37fe30085d10c9d) (w 0x9f40548d431809 0x214409d8de1109a 0x4d66c38137026a 0x4f209bc32f0f39)))) (q (q (q (w 0xcbc3cd413b865e 0xcbe1978540827b 0x2d8a2a0c4091ad1 0x1bcc436479b854e) (w 0x1e9606787a48f3b 0x3602426c6fb173d 0x170445c485187f6 0x22e615789c490db)) (q (w 0x1fd24e2c2a91bb1 0x1a5434e47f589d2 0x2d8e26a8c068d3b 0xf125cfc00f19ad) (w 0xf6c40a43c587ba 0x2e8e0678ba2902b 0x30c25e4c5c11791 0x143420f4c0583ba))) (q (q (w 0x9540e38256883f 0x95e13388b884ab 0x28a2133c46f18c9 0xfa460548b987d2) (w 0x301e26a8c4e9453 0x46220fc437083d 0x2892605c3ff0806 0x13e46cf4c318a7e)) (q (w 0x1a342498482989f 0x740168bf7141a 0xe7c1d083eb03ca 0x15442aa8bdb16aa) (w 0x2252249c1350a7e 0x31964598a45179e 0x335e3638ddf0235 0x9f26a1cc0f0321))))) (q (q (q (q (w 0x4d466f4d6982ae 0x360637a8a0a99bf 0x19ea686c6fb1a19 0x13b44df4d878556) (w 0x10d41d149bf8d2e 0x3766153867c9b3f 0x14fc6efc3670add 0x30e64898c389bc3)) (q (w 0x1b1a700c6950ce9 0x30e217cc5ef05f2 0x2dba701c4e509ea 0x282c31081fb1a3a) (w 0x1afc2f68c390a3a 0x244c6238e031336 0x37da2f6c69510c6 0x13e466b4e038a42))) (q (q (w 0x381e01681729c0b 0xaa40728af9170d 0x32ae1578caa9c13 0x382e02e81790369) (w 0x1462706c00f01a5 0x38463b58e0f8f66 0x1242709c8d5126a 0x11c42574c7398e6)) (q (w 0xf3c267847e9c2b 0x385e09a871719be 0x292626a8a4908fd 0x11fc3588023141d) (w 0x185a507c1350902 0x1c9405c4e198412 0x57270dc1350e0e 0x232c6d44e1d83ba)))) (q (q (q (w 0x189c2c348cb819e 0x285e50b8b029c3f 0x1624562c5cb1589 0x4c00b87ec9c43) (w 0x37ac29a4e239002 0x389627c86c49bd7 0x14da713c521095d 0x18fa714c44f09ee)) (q (w 0x33b2715c2010412 0x148c29b4ced8cba 0x7845e44e2d8886 0xe12717c63b0c7e) (w 0xb94358438584c6 0x11402484ac9c63 0xec01f84ac9c67 0xfbc2eb89ac9c6b))) (q (q (w 0x38de09a85550aa6 0xd7271cc37d1595 0x141c368405b80b6 0x1e4c1b9435d8d1a) (w 0x2f7e5ef85329c77 0x4d4283850d1359 0x2b8609a8ae09c7b 0x2eda463c135118d)) (q (w 0x4d43834bb7826a 0x3609a800c8e0f 0x2832385c1350e15 0x4d438b4a0d826a) (w 0x1c3609a870c8e2f 0x1d8a389c1350e25 0x4d43b24763826a 0x1d7e09a875e8ecb)))))) (q (q (q (q (q (w 0x1d6a388c1350e21 0x4d40e2475b826a 0x2e4609a8b90838b 0x316a609c1351825) (w 0x4d44d64c5b826a 0x314e09a8c52935b 0x307a5fec13517f9 0x4d46704c1f826a)) (q (w 0x329609a8ca499c3 0x328a462c1351189 0x4d46404ca3826a 0x1740bc81b6826b) (w 0x182430689209903 0x390605f88ce9c7f 0x2a3a5e2c58f1789 0x1c4c3b14e438b62))) (q (q (w 0x1c4c3ab81729c8b 0x15ca723c08d181a 0x166c5474e4986d6 0x39364ae829c9c97) (w 0x160a572c2ad15c9 0x393e2a1817b0b22 0x394647f814f1101 0x7e60fc81ed0ca5)) (q (w 0x1d2a729c7070e35 0x395e0ad8e558e26 0x5ca72cc06101e9 0x1b5a72dc75f0ea6) (w 0x169c5424e5d8a1a 0x304c25a8d7e9cbf 0x35244674c138cce 0x1c5c1e74d7f92c6)))) (q (q (q (w 0x11cc07384a89cc3 0x39960a7827c9cc7 0x160a733c66d0d7d 0x46a734c6710b3a) (w 0x2cf2735c1fd03f6 0x38d40774e6d854a 0x3945484e6f81c6 0x1da43d384de9ce3)) (q (w 0x9ec0108e5689bf 0x104431d4e5784f2 0x1272739c6090da2 0x4f273ac50d06c2) (w 0x39de1b38369026a 0xbfa4cec70b1339 0x293273cc1c703a2 0x23470d4e7b8546))) (q (q (w 0x39fe10286129cfb 0xa7c5c381771461 0x136405a8a7e9463 0x2a261708a889d03) (w 0x257a741c33b1cc1 0x5ec2c44e858d0e 0x28403781129d0f 0x3dc078877b00c6)) (q (w 0x2a405a882319ba 0x193a037c3d7039a 0x2862e485cb08aa 0x3a262e485cf0d81) (w 0xe326aac58f1aa9 0x15944894e8b807e 0x3a3e2c585829d1b 0x1602748c14f032d))))) (q (q (q (q (w 0x1622749c5830092 0x17342e5818315b2 0x3a5e04f877a9d2b 0x17342e782870cea) (w 0x1e643c683729d33 0x32c55788229d37 0x39414e4e9d8152 0x3a8674489329d3f)) (q (w 0x3a8e07a809901ed 0x3a9606e80e10ef5 0x2b82753c2630ce9 0x3aa636989490a16) (w 0x65c1d2814715a5 0x10fa569c5cd0b92 0xd7428683eb0f42 0x180c5a481390c7e))) (q (q (w 0x1ba2755c8c30b7e 0x26b2756c5cb0b9e 0x33ac14d4eaf8bb6 0x1c5c71d4ceb8532) (w 0xa841af87089c77 0x34c441147098b12 0x53c4514eb19266 0x17242e786be9d67)) (q (w 0x30e40298e909d6b 0xf5c2ca858b11c6 0x244a75bc3e107ba 0x59c2af4eb98abe) (w 0x17342e481cd1d77 0x1dec75289ba9d7b 0x2bae0228aea9377 0x7342ca859d04a1)))) (q (q (q (w 0x115c1294ebf83a6 0xc3c4214ec18772 0xb8c762c3251d87 0x19d2763c2251146) (w 0x3b262e685cf08be 0x1c0449982a51d8d 0x116c32786fb126e 0x73412782510b92)) (q (w 0x3d2763c5cb03a6 0x6540268ecb81ca 0x3b3e5ad88429d9b 0x5ac7638ecd120a) (w 0x222411285cd0b06 0x1bec49b87011266 0x172c2e4845b0c9e 0x74c0e6824f04a2))) (q (q (w 0xce419f8e8c9d8f 0xa941444e8d8b92 0x3bc05f83329d9b 0x3b4e09688429da3) (w 0x2c341528e911145 0x134199847304d6 0x39476988231da2 0x244c444822510d6)) (q (w 0x74c0e682510b16 0x1dea586c3891d8e 0x2c342c48183159a 0x232a586c5cd0b96) (w 0x23d4465c263054a 0xe840a7833f1146 0x3b464898889032e 0x3a8616982e31d41))))))) (q (q (q (q (q (q (w 0x14144ce851118dd 0x199412e849d0942 0x232c4518ea104f2 0x10447304c6f9186) (w 0xe7c04683e90966 0x120c23f849d0942 0x230c2df8461067e 0x232c7598c6e9dab)) (q (w 0x3b440288ed511ea 0xf741af838d0052 0x244c4718889044a 0x2446194c6f920a) (w 0x120c05482889da3 0xa946d488f5067e 0x53c45182631d92 0x16240b58191028e))) (q (q (w 0x17342e58b0d18de 0x238c3268889044a 0x3b1c2c589131d7e 0x2c360e981cd04a2) (w 0x157a637c0cb01dd 0x75c0e98913132a 0x2eb24cac5cd0b92 0x208a5d6c5cd0b96)) (q (w 0xb844998ec79c4a 0xc941698ed585c6 0x3b4e76988229daf 0x36c276aced51145) (w 0x277c2544ed988d6 0x6ac0bd80e51db7 0x228a76ecb0d175a 0xa7c13183051dae)))) (q (q (q (w 0x3b741c680471d2a 0x2eb42c48ebf0356 0xf742e585cf02f6 0x2c3411285cd0b92) (w 0x6b40d580f49d2b 0x3a5458684a5175a 0x17342e58e869d2b 0x2eb276bcb0d1d0f)) (q (w 0x2c3476b8e951d7e 0x1b1429586c0961b 0xc944a482d31266 0x141411285c90b9e) (w 0x3a565c68ec0975b 0x3afe49982e31145 0x377c2b7849b1d55 0x180c4af86d70cb6))) (q (q (w 0x894400824d1256 0x3aaa760cb0d123e 0x180c1128ab306ce 0x3ac2755cb0d123e) (w 0x173c16982e105c6 0x29b43624eb18b92 0x24cc47a84610aba 0x173c16982e31d62)) (q (w 0xa62536c5cd0b92 0x69413c8ed784b2 0xc94182855f028e 0x17342e48a6d1dbb) (w 0x14843824a6d844a 0x17342e48edc9dbf 0x37c3bd4edd844a 0x121405480f301c6))))) (q (q (q (q (w 0x6940d38339099a 0x23d42af855d0d8a 0xb4c1718eb11266 0x173c53689051dba) (w 0x24ca0d2c5cd0b92 0xb4c2e482e31c4a 0x29b617088230b9e 0x172c2e785210ddd)) (q (w 0x3ac476189369d63 0x8945368325060a 0x1974090849e94db 0x24cc42182e31606) (w 0x1bbc37a892b0a0a 0x3b0c49b86e90df6 0x3b762e585cf060a 0x24dc129807b1d81))) (q (q (w 0x13e436386f50e02 0xb8417188231266 0x73476e832505a6 0x241411285c903a6) (w 0x6960d2891314da 0x325415182630531 0x238a536c1a51146 0x2b6458f848b076e)) (q (w 0x19d40d380d5154a 0x293414e8e991d92 0x173c1518263070a 0x2414586891f0b9a) (w 0x6944518a6d05a6 0x78c0f38552834f 0x20040978842949b 0x26c43bd4a6d849a)))) (q (q (q (w 0xa7407382a304c6 0x69445182a304c6 0x173c68441a5834e 0x254c4a241a78b96) (w 0x1a0e37f86829363 0x2eda64ac0630771 0x3aca684c25b04ba 0x159447a8913164a)) (q (w 0xe840a383391d1a 0x9fa592c5c9032e 0x3a3615288a305c6 0x51c0c58b551d71) (w 0x3d407780a91d1a 0x17342e48b25009a 0x238c586891f044a 0x14147618948964b))) (q (q (w 0x2c941af84ad1d1b 0x2a2c4214b2581ca 0x2c94759c9051d33 0x193c38089330d0e) (w 0x9442e585c908b6 0x22240e981cd049e 0x31d41984eb9834a 0xa8263ac3b3159a)) (q (w 0x74c073826b0636 0x31d41bf877b03ae 0x116c75c86c910d6 0x74c0e68251049e) (w 0xb944d6486b834a 0x21ac7594c7585b2 0x193c38089330d0e 0x93c2e485cb08b6)))))) (q (q (q (q (q (w 0x6940e981cd04a2 0x3ace19f8c3090d7 0x172c22d86fb0c9d 0x94443589370b92) (w 0x74c0e681a5049e 0x21ae7298056834b 0x394e34484cf0d59 0x1e8c3bf876b0692)) (q (w 0x941f38c8f087e 0x16fc2a985510c82 0x247c29f82251186 0x16a448985d3161a) (w 0xd26499807b072a 0xd5c3bd80cf19b9 0x17242b1825707ae 0x3b5c13d42578b9a))) (q (q (w 0xc9418280f70152 0x16cc12b88a305c6 0x6b40d481ab0692 0x24ac12982511266) (w 0x73437c864d0dea 0x694586822503a6 0x3ae618286e88693 0x172c2e782e3064a)) (q (w 0x44435f4ec9844a 0x3b244998e8905fe 0x73407b82571146 0x16a42e481d70b9e) (w 0x6940d681a90356 0xa9414641118692 0xb9c45188230196 0xb4c744893305c6)))) (q (q (q (w 0x3ae20d6c225064a 0x1dea12bc5cb0b9e 0x19d414780f500b2 0x117c23088f51502) (w 0x173c251849d01aa 0x173c37385050b9a 0x241475683670b96 0x238c586891f034e)) (q (w 0x44412782510b42 0xd240d281d3039a 0x252c69384808223 0x4b44114d2788c2) (w 0x210c69388f509e6 0x26946fb84cd0a0a 0x16e40d3890500c6 0x74c0e6824f04a2))) (q (q (w 0x208a693c677161a 0xb8c17388a31626 0x95c112832505a6 0x69469381ab0352) (w 0x1b02088c1110692 0x17242e7832505a6 0x24cc1a48257044a 0x378c49741118222)) (q (w 0x210a088c3490222 0x1b0475f41a98a22 0x17242e78edb054a 0xc940728bad05a6) (w 0x19340888937044a 0x6940e981cd04a2 0x12ac66380ee8693 0x24dc7618348975b))))) (q (q (q (q (w 0x98c76a43498222 0x319c16985c90b9e 0xd240d58ec3064a 0x69411281d703a6) (w 0x25b21a4c111126e 0x33c41188f50216 0xb4c14380a90196 0xd244828225064a)) (q (w 0x319e08889371d86 0x319a663cbb70321 0x3a847624c67854a 0x319c45182250c9a) (w 0x319e0888937034a 0x329e7558305194d 0x94403d81ab1d82 0x734633892b04a6))) (q (q (w 0x44449b81a503a6 0x2412633c349120a 0x1ec12883491d82 0x24dc0e681d304a6) (w 0x2344ad4d278222 0x13c2ba870d0d9e 0xce41b383a10316 0x1d7c2d0856311c6)) (q (w 0x524184830d1226 0xc940a3814d029e 0x228c750827904f6 0x2224128864d04c6) (w 0x17242df81d3039a 0x69411288c30b9a 0x44449b8b0d123e 0x319c12c8349120a)))) (q (q (q (w 0x329a536ca6d18cf 0x24ac1298d2700f6 0x24dc0e981cd14da 0x6ac1a489050222) (w 0x39c2088c1a518ce 0x67c0c241a58a42 0x1246a6419f807a 0xd241c78d988693)) (q (w 0x11ac586811107ba 0x6840cc855e8693 0x29b608885cd0b92 0x29b412886fb0dcd) (w 0x244c330849d0a0a 0x173c0e68b570ae6 0x4440b581d30b96 0x2414586891f06ce))) (q (q (w 0x3a62633c8e30692 0x5ac1b385730cb6 0x238c63389370222 0x2412633cb0d123e) (w 0x228a1a4cc670692 0xd4c4898c311196 0x11640cf83b50672 0x1240e68251049e)) (q (w 0x4440e98349030a 0x319e586891f1112 0x7345aa835f1d29 0xd240e9819f02d6) (w 0x2c3448f81110342 0xd266338a6d1226 0x2e34127805b0309 0x7342a38b5506be)))))))) (q (q (q (q (q (q (q (w 0x67c0b5891f07ae 0xd240e98b0d0222 0xc040374c6788aa 0x6744ca84831146) (w 0x1242b981850cc2 0xee4380833906be 0x244c2d080a11a2e 0x75c0e6845518ce)) (q (w 0x74c088819f02d6 0xd2447a8b0d123e 0x286024838e80df 0x6660d081990ac9) (w 0x43c2b2864d0a75 0x64422d814701de 0xd5c0cc8889049e 0xf5c0e680450082))) (q (q (w 0x67c0b582250b92 0xd240e98b0d0222 0x10453681848083 0x2c3408881d31226) (w 0xc6c697404180de 0x75c0ce80e50956 0x24ca022c1d30222 0x16e4592845b1972)) (q (w 0x24140228889049e 0x284020854716ae 0x172c0e6806f11c6 0x247c2e483dd03a6) (w 0x19dc088816b161a 0x29b448940418d92 0x24ac128860315ae 0x5ac0e981cd0082)))) (q (q (q (w 0x106586891f0222 0x51c37d82570359 0x7340c3819104a2 0x4440b5822503a6) (w 0x2222022c041126e 0x116489804514da 0x94422b81a10771 0x67c0e68c6704a6)) (q (w 0x247c5aa835f03a6 0x1be088816b161a 0x238c1b38dcd1209 0x1145aa835f00de) (w 0x2c3448f811102d6 0x9e2020c041126e 0x181c4d64045828e 0x4440d08a8e80df))) (q (q (w 0x942088c041125e 0x74c08881cd0e06 0x24bc6f18041125e 0x13e441140418082) (w 0x66634386ae8223 0x24da0cfc2ad0d05 0x228c17186f917da 0x24cc381892b1542)) (q (w 0x3af20d0c681033e 0x2a840d08913151e 0x6b638987568343 0x3b6a127c14704fd) (w 0x180c6f042538142 0x24cc7618e848693 0x24ac65a89371966 0x22242cd85ad123e))))) (q (q (q (q (w 0x31a445143d78342 0x61c0e682d305c6 0x1c0c33e43d787ae 0x17544d6464d9256) (w 0xf5c58146818bae 0x24cc34389130c9a 0xf5e65a89371966 0x2ad2341c2d30649)) (q (w 0x6a6343891f0352 0x163448f8ab50c99 0x24cc34383d70342 0x24be65a89371966) (w 0x141407282531a41 0x16342d283dd125e 0x2412129c1a107ae 0x32cc49982530352))) (q (q (w 0x163465a89370c9a 0x68615681a107ae 0xe3a0d4c339161d 0x8e419242538086) (w 0x120a1eec92b07af 0x51c2b1464d867e 0x155464c8550925f 0x29b612d8278932b)) (q (w 0x1272547c4cf18b9 0x2c361b384670a0e 0x64a592c7110f8d 0x8bc0cb4c678ada) (w 0x1e842204c998296 0x5441a385548f43 0x5c41b78b54994f 0x349e1848c449973)))) (q (q (q (w 0x1272697c75d0ccd 0x38926a6c40f19da 0x3a262e485cf05f6 0x14ca74ac4b91359) (w 0x8e43204e9988ae 0x3aae18283d69d43 0x3ab634484b30d59 0x3ae634582db0d5d)) (q (w 0x3ad275ec6f504ad 0xa8c4a34eb589e2 0x69e37a81a69d7f 0x1c32760c1df1359) (w 0xcfc5f34ec58036 0x8cc1924ec98a7e 0x173c37a86e69dab 0xcf41cf4ed78b96))) (q (q (w 0x3b8611589ac9dbb 0x18ea771c3e90c81 0x3b962ec86ad07d2 0x3b9e18683090ec5) (w 0x3b4a774caed12bd 0xc6c4a34e899d12 0x24ca769c90501ca 0xa947698ecf1d12)) (q (w 0x3a2636481d703a6 0x23d2769c4611491 0x1dea74ec0cf1d3a 0x20ca71ac0f51c6a) (w 0x2a405f896d05fe 0x17240eb85cf039a 0xe8c1b3891e9067 0x200411b80531d6e)))))) (q (q (q (q (q (w 0x10d422a845b11c6 0x172c38086510caa 0x3b1a775c0410b92 0x3b0c19282d305c2) (w 0x3bac4958ec78472 0x17242e782a91112 0x3bb64998e891146 0x1dec061883311e9)) (q (w 0x124a3bdce8901e2 0xcfc6ef8b570ada 0x118448f853f1cea 0x23d42cb891311c6) (w 0x3ad444485a308aa 0x1c0477586510caa 0x230c2e485bf0b96 0x24cc74488a30082))) (q (q (w 0x2d042c4891e8927 0x1744008889046e 0x2bac471803f00b2 0x172c3bd8db301ea) (w 0x24cc7768ea50b9a 0x2222249c4931256 0x17242e782a91d8e 0x26ea2dfce891146)) (q (w 0x16fc07a8dc90636 0x39436481d703a6 0x14c56985b88b7f 0x68444482371d6e) (w 0x3a5c66445cd91c6 0x39407a80f11b92 0x20042e682a90b2e 0x195421a845508b6)))) (q (q (q (w 0x16fc49587010ca2 0x228c02085c90b96 0x24cc24989051d12 0x65c0a48ee68927) (w 0x16fe11b8053064a 0x124a2e6c05901dd 0x8dc19246519d9e 0xaa476188011112)) (q (w 0x14cc71a870508b6 0x3947468e630a6a 0x1a8c3648651120a 0x228c171896f099a) (w 0x68624981a11d12 0x2b3a249c417079d 0x24ac40086fb08b6 0x6540c28239046e))) (q (q (w 0x17240e9804d007a 0x74e444816b0082 0xa941318aa501e1 0x120405486f51d6a) (w 0x3ad426688f508c2 0x17242e786f50d7e 0x74c14e46518932 0x24cc74e8ea501e6)) (q (w 0x74e13182a50ca2 0x5ac48f8b5711c5 0x3cc14e8d7300ca 0x74c1df89131d4a) (w 0x24cc74e82a504c6 0x74e0d089370ca2 0xb4c17081110d8d 0x3bac1ee41118b92))))) (q (q (q (q (w 0xd9c5f488e287bb 0x22241548e87123e 0x12741af811107ba 0x23d44a5846101aa) (w 0x3af476b8eb50a0a 0x48443341118dea 0x172c2e78325060a 0x116c32a43dd88c2)) (q (w 0x8dc49588010df6 0x1042e485cb0472 0x40c05284908083 0x208c29580cd022e) (w 0x95c09688f50dde 0x10419283dd060a 0xf840eb85cb0b9e 0x200212bc2e31086))) (q (q (w 0xaa47528e59025e 0x24cc18082571112 0x75c0e688430222 0x74c0d089371146) (w 0x3947318e348223 0xc920e6c521054a 0x38d2020c2e30082 0x14840728e630552)) (q (w 0x73445180411112 0x69c4998eb1060a 0x68449b8111120a 0x44632d85708083) (w 0x15c20d0c0530745 0x39220d3c2070416 0xcfc4c441cd82e2 0x75e05b870c83a7)))) (q (q (q (w 0x1d8a12bc4170c7d 0x652180c7950296 0xf761b9802f006a 0xf8620d84110c7d) (w 0x12742e4c0331cf9 0x172e00284611296 0x18f445c85d71c79 0xc2418686cf0c7e)) (q (w 0x182c5e645cf9786 0x254346835d0cce 0x1e4c385876b0eb2 0xcc19483dd0f16) (w 0x19446a682568ca3 0x128212bc49d1786 0x940cb46519d36 0x200608383248ef7))) (q (q (w 0x2ee2411c4150941 0x12cc62e48338dea 0x210e3c383cf0696 0xdbc0ca802b10a9) (w 0xae4192485582e2 0x11fa433c261057a 0x199a444c345184a 0x228e2e381c30ec2)) (q (w 0x17b648c85ed1235 0x2b5c5aa84170c29 0x1f6c5fd8c110312 0x3072461cc0f0fa2) (w 0x2bca471c70109f2 0x1eb427048f5882e 0xf1c27049058eda 0x143473f8c449227))))))) (q (q (q (q (q (q (w 0x1714451491f9dce 0x133c34486b09257 0x24de2ef86ae9267 0x9824c4c34508fd) (w 0x8040ba42bd857a 0x64a4ddc193032e 0x1e9c2704aa5806a 0x5740dd8260959f)) (q (w 0x1b1434286d095a7 0x24f43808c4e979b 0x1a2c6ea4bfb9236 0x1da44d687c7181f) (w 0x1a2c3574c1d899e 0x6540dc8174984b 0x313e4dd8e1d02ba 0x2b3a6eac7591375))) (q (q (w 0x24a271ac769183a 0xb646074e498c76 0x1a3c2b686d2981f 0x314c19081931cb3) (w 0xc92743c74b1c3a 0x57433381e30d9a 0x6540cb88670ad6 0x1c4c71d874b1d0e)) (q (w 0x1a4c33341e3882a 0x1d443a58c4e8d27 0x20aa366c70b0e26 0x6525fdc94317f6) (w 0x337a743c1931c3a 0x1902744c01f0732 0x171c53c4e8d847a 0xb8413f4e978b82)))) (q (q (q (w 0x1b5a752c14f1d3b 0x5c3f24eb18ada 0xf361e684e09d6b 0x2bcc61084171359) (w 0xdb44d64eb78656 0x3b0e38982609d7b 0x14343438ed3079d 0x4c75a4ec78a0e)) (q (w 0xb7c0aa827e9d6b 0x1b5c25a84929d9f 0x124e3898ee70daa 0x2bcc4a4820b1d6d) (w 0x314c12b86129d6f 0x14fc1b987910fb2 0xc344ce80950cce 0x308c36a835d1516))) (q (q (w 0xf1c24e8033000a 0xfb44a58461096a 0x3b9a12bc33f068e 0x42c02b83251932) (w 0x1e543918c530262 0x184e6118005079e 0x2b3a49bc2e5126d 0x184e00287690c26)) (q (w 0x2692567c2a5128d 0xc145674ed78e02 0x35430984171cba 0x118424e803307da) (w 0x3bae19f83471296 0x254601cc0306e5 0xf3c3cc87170f1a 0xcc5798687082e))))) (q (q (q (q (w 0x105c5388e5c9ddb 0x95c7768eeb0c26 0xcc24083ed000a 0xcfc1a3894b093a) (w 0x230a12bc4610906 0x1c4c38b88670472 0x184e29f8667012a 0x6e410382ef0649)) (q (w 0x8dc0c88175037e 0x1c8c2a689bb00ae 0x1e4c333876f0eb2 0x38ec1b980950f16) (w 0x127401980050c26 0x12d426884cf07da 0xd1c4a58461078e 0x62456b42ef867e))) (q (q (w 0x2fe430a86139822 0xb5c15f83250472 0x14fc3338c13037e 0x1f4c04a837309c2) (w 0x1dac38b878d0f4e 0x141e787990ed2 0xd1c019848107da 0xafe2308483067e)) (q (w 0xa947368a131779 0x2d4216bc04110ea 0xa94131829d0282 0x11541d9476f8082) (w 0x261c3b748678b2a 0x261e1528d969187 0x1c1c06b88c31095 0x133406a84e10f4e)))) (q (q (q (w 0x304e380893c977b 0x363c16bc8c305ae 0x365e09684e09187 0x212406b87070f4e) (w 0x133406a80051186 0x118424e803307da 0xbbc1a385471296 0xbbc15f8417081e)) (q (w 0x252c12b84810906 0x229215fc461093a 0x227c43388c39b1e 0xd7c207841706da) (w 0x1c5c06b88309cbb 0x39765238e5d079e 0xfb419c8005057e 0x151c4a5849d0066))) (q (q (w 0x120c12b82ef068e 0x2b5a15fc4610902 0xc9418a816f0416 0x199c34586a918a6) (w 0x1de438b809501ae 0x14fc1b683cf0f2a 0x219c49e47798066 0x151c19c8b97124e)) (q (w 0xbde17b8b789dd7 0x205c152876f0196 0x3bb637d89a496f3 0x2de477689871049) (w 0x103c20b8d8f1dd6 0x1423087791d36 0xd7c1f684cd01aa 0xcfc1a385470066)))))) (q (q (q (q (q (w 0x39744a58461093a 0xcc1f68339000a 0x151c4a58461093a 0xafc55782ef068e) (w 0x1184241848104ae 0x25400688a284af 0x95c2e385c50cce 0xcc2418005068e)) (q (w 0x95e4a58461093a 0xd741b985690ccd 0x15a15fc3c7096a 0x13841b68c4f0262) (w 0x1c8c3d582bf142a 0x1e043a787890e9a 0xd2c04a877d0f0e 0xcc1f6800519be))) (q (q (w 0x1d4c62742ef893a 0x1de63b487990e86 0x1eae2f385a10cb1 0x313a451c239032d) (w 0xd9c3bc49878eb2 0x313a5bcc3610732 0x1d3450a839906ce 0x3a6a72ec3cf0eb2)) (q (w 0xd0400f802518ce 0x133c57984171cba 0x32c15289d298cf 0x4f43a189869cbb) (w 0xd9c3338987865e 0x267417780950732 0x127401980051516 0x12d45bc82ee9dd7)))) (q (q (q (w 0xcc1f680051dd6 0xbbe230894b093a 0x1d740ba82bf1d79 0x1e443ad87510ebe) (w 0x804611822f18a6 0x7c01281970326 0x1417780030682 0x118424e803307da)) (q (w 0xfb40028c671296 0x252c230849d0066 0x212c616899a85df 0x13341b68a1509a2) (w 0x4c45de4b7987da 0xdcc62783c700ae 0x35c424883116f2 0x1d3c002803319be))) (q (q (w 0x1c8c3a6877d0f12 0x1d3e1f6834b0f0e 0x261c33384b50ef1 0xe641b386cd012a) (w 0x11843a7877986c2 0x1d3e01983ed000a 0x22923c4c2a50539 0x22a4455889d00fe)) (q (w 0x199c12c878896f3 0x4b406d4bbd896a 0x1e9c4e08c2d89c2 0x270600287690f32) (w 0x64c2b58dd50279 0x1ea438a8c2c98cf 0xdb44dd87510eae 0x11846338bbd1382))))) (q (q (q (q (w 0x64c0b5803301aa 0x199c3c881368f53 0x27061e384b506e6 0x65c11c87a916f1) (w 0x1d3c001801f004a 0x12741f684cd1296 0x6423a7c2ef08c2 0xc540dc820702ba)) (q (w 0x1a2c3548c53064a 0x1dc4197874d0cce 0x35c3be87870f0a 0x337c1a5836d012a) (w 0x1dc601983ed142a 0x133c4d682d91c69 0x2ef616c8c248f53 0x1efe3df8c0f0eb5))) (q (q (w 0x1ea41b689bb0ea2 0x64c100822f0472 0xfb400f8025032e 0x303c3bc8770981f) (w 0x133c01983ed08c2 0xd041b08e608ee3 0x1d3c55787708ef3 0x1204241800505de)) (q (w 0x95c4a58461093a 0x1d3e11c8bc285df 0xb4c3b8c2a5050d 0x1abc633c0cb185b) (w 0x25f44988aaf1042 0x24d43a789290df6 0x170424084cd1842 0x11842e2866704b2)))) (q (q (q (w 0xbbc45089110b8e 0x1c5c249425784ae 0xdb40b789ac85df 0xf2e1e5875e8927) (w 0x199a6eace5d1055 0x7c3bd4e358576 0x3af672e880a8ef7 0x161259fc041167d)) (q (w 0x135c7304eeb8306 0x65a776c0b309a2 0x3ac2777c01b0042 0x1d4c06d89bb061e) (w 0x8bc629875f0e2a 0x847778193044e 0x3ac6019808d0036 0x5ac778c2630f11))) (q (q (w 0xd843d083a49de7 0x8477981929deb 0x252c06a85cb0036 0x17143334ef38212) (w 0x3bcc12b4ef78b8e 0x103c20b863a9df3 0x3be61378ef89df7 0xcc77ec12d1339)) (q (w 0x39f40468005093a 0x1477c847f0046 0x252c230849d0066 0x1d7a77cc26f04ae) (w 0xb7c13f42298452 0xc745354eff8292 0x9413e827f032e 0x8243af4f01803e)))))))))) (q (q (q (q (q (w 0x1b5c13b82df0322 0x2674629830f064a 0x2dc057870d0e26 0x3c041774f03800a) (w 0xbbe2418eff07da 0x147588efd1cf9 0x2284611808d0066 0x118424e8ef904ae)) (q (w 0x77c13f4eb19296 0x1a3c5f141df8292 0x77c101875e97c7 0x105c34683ce83bf) (w 0x3a22101c6d70daa 0x9fc0cb8663149a 0xc4c3af814904fa 0x77e5f181df0406))) (q (q (w 0x80a189c1e1032d 0x3a26113831d0eca 0x1b5c34684171209 0x5d40ca4ef98daa) (w 0x1d4c1a5839906ce 0xc34773875f0f0a 0x2a24744ce891df2 0x2a240a78e889e03)) (q (w 0xbbc12e827d04f6 0xcc0028c231dfe 0x3084351894b093a 0x1184240848307da) (w 0x3a2400182ee9d13 0x127401980050902 0x3a26610894b08c2 0x37b2782cc231e05)))) (q (q (q (w 0xcfc19d87791cee 0x3a226f6c0af08c2 0xcc7588c211e0a 0x3a264a58461093a) (w 0x1b36011833f0d99 0x3c1622a85a10765 0x120424183ed03bd 0x127401987170e1a)) (q (w 0x144ce894b08c2 0x252c230849d0066 0x22545e788b283bf 0x182c36b4bcf88fe) (w 0xe641b389ba9e0f 0xcc6118f009e13 0x120c1f6894b093a 0x9ec61084610902))) (q (q (w 0x133c16d8eb69e03 0x77c12e827b1e02 0x140a6814f0292 0x120424183ed093a) (w 0xbba0efcc2108c2 0x30840ef827d04ba 0x252c24e8033000a 0x24c20efc4610902)) (q (w 0x3c0a177c5c315e6 0x2bc4ce82ef17c6 0x77c0028033016e 0x3a244a58461093a) (w 0x105c3ca41df9d62 0x197c53586d1057a 0x1d4c4dd42ef9842 0x1a3c15b86d49843))))) (q (q (w 0x24546f8896a8d1f 0x10448d8863121e 0x2094510899a9be3 0x2dd42f3893d10de) (w 0x37c602083391be2 0x3a262c5861916d5 0x1d7c629830b0649 0x12d4333825b04e2)) (w 0x337c1b38779026e 0x53c4ce870d0e26 0xfb40028461029a 0xeb18066))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,98967322140813),(5,10884083451182356987920),(6,1805979735667294212),(9,1053962173398220935),(11,1053962173398220947),(12,85771705958428),(32,235),(34,90713736257586),(45,564564738657337360201624461447),(55,18777597050402363529304283675741339692),(63,1148557009375502556),(80,1035941177416278183),(98,846777897163399315),(126,9224371956933029240979),(135,8154397711225463095432),(136,67627347927078),(154,15089819494550180372486),(155,222108194734179),(156,572017632124526614),(157,218259904036963),(158,224307217989731),(172,10773132750418941878276),(173,10773348923201055662084),(174,10773348927599370608644),(179,98967590600869),(180,7859218307238809895077),(185,1324083581899038726),(186,1324114368627269638),(190,8560329705973458739335),(194,1035923583082487942),(204,69827377856572),(207,16980582632),(208,360328107062009873),(210,17114521813),(211,56631426015279),(212,117107921231941),(214,1328598175166021636),(226,1806001728584532012),(230,463924642588205063),(233,454910297179234340),(235,119989023840511190087385094),(239,6198678017601971068969),(241,95042366029318529437118081761747719156582859128487940),(252,8892402627796626940069),(257,1010197459362776192571587182654),(276,119687567112827634096349201),(295,90713736257556),(297,1035941177416278159),(298,131953274978448),(299,50778352803560183048773652),(304,1819486138784964626),(306,9261292448533922095272),(307,1026937826452086931),(322,103366442524835),(350,1819488887564034066),(351,54168616924539339162553746534389137414),(358,124258908332187),(359,69827377741855),(363,626466576767503089295715975280),(366,68725651234845),(375,2576098779594782961553203148513298),(376,8633927506343123763357),(379,564567155623429275735309918356),(380,9445872508950931742893),(384,17614319690372888063741565640026431525),(393,490917101146767368),(403,9798991939),(407,213861857525859),(408,108312768168070),(409,109412279795846),(410,116009349562502),(411,15234908294),(420,4685981958111746515017),(421,11953940561512800755716),(422,11953940565911115702276),(427,116561924391109),(428,125358017413317),(429,125358554284229),(430,69826371084375),(440,12027664488512367419431),(441,12027736546106405347334),(442,12027736550504854511622),(444,8781695141208057831625),(450,103366241099924),(453,1035945575865450695),(454,963883583378350214),(455,1035941177416278150),(456,1035945575462789254),(457,1035945575865442438),(469,1139543212245614780),(471,12818284592),(472,140204713124024),(479,125906229469332),(482,9408974517204690960591),(485,32040297616812779986280454),(486,12839492380485755699228),(487,15053020595190753755202),(489,112710814679174),(491,62126568210473),(492,113810326306950),(494,98531217785703672605704233),(495,120407396073606),(496,62128782958640),(497,119860593524899),(524,38387453479846891496267846),(526,136902688047273),(527,572019280922140745),(531,16711983305),(571,981902380739747986),(582,14765654111),(585,144296839210555928168030771995941166981159),(594,122608969900183),(604,52232909922324),(611,122608030015634),(613,1148538865957093530),(623,262471399174598936929398964252),(672,138554573168781),(674,15436906723),(716,140754200355017),(735,1000293939048398565982918221841),(740,21460868502579972841578500),(741,28412966877247168575610884),(742,82473305383047),(743,2576145824641522858286720846651440),(752,13429734148748914294828),(753,13429788193594314162220),(754,13429788191944442740780),(758,9445818458602269016164),(765,1080994217999302828),(766,1135039063399170220),(767,1135037413527748780),(776,13503584177088541540430),(777,4058770141607484596265),(778,13503584177088541343790),(779,13503584176538181550126),(785,77380144848956864486310063),(789,1080995317645164718),(790,1144046262788145326),(791,1144045712428351662),(806,454910297112125460),(808,144296673057056456867193687902728659058694),(832,2292182188181463838263381710028846),(833,12684083248),(839,69825297096763),(841,1000293637481139055464473378866),(846,9408969982265559056532),(848,1144052860663316666),(851,4612240016713468903485),(861,9482765981703577469109),(870,138849330231984864565394435892440310284294),(876,1157563659545428159),(888,981901280825409620),(899,1751936540138848260),(900,589329282504707858800415850583),(901,1769950938648330244),(902,1787965337157812228),(903,8855464086055177527368),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(908,7748447747163028619411),(911,3252489),(912,3318025),(913,3350793),(915,3252501),(917,3318037),(918,3350805),(919,3186967),(921,9335097462319832539309),(923,1134989028035821620),(924,3350807),(925,3318043),(927,3318049),(928,3350817),(930,3219749),(931,3252517),(932,3285285),(934,3350821),(935,7584178217),(937,3252519),(938,3285287),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,1801471740275482642),(945,1819512527466643500),(946,1842030525603495980),(948,14352044320389790793794),(949,14499618272979467206722),(950,14794766178158820032578),(951,140199880654998),(952,103366241173652),(954,14757962747159198941214),(956,144294679154210597108698960016868626284550),(957,37936372719621),(959,3219781),(960,3252549),(961,3285317),(962,3318085),(964,99517749051542),(966,3252551),(967,3285319),(968,3318087),(970,14942340130748496445506),(971,92368775725096),(972,14610298737421724516418),(973,136901949825159),(974,1148557009375518910),(975,15053110685878018850874),(976,277330608654923736974124138512),(978,99515802632276),(980,1393949039022843942170654325664417658666582044),(981,77380587593330982452273328),(983,3318109),(986,1053947328648847525),(988,3318111),(989,69824827088918),(991,973058653942719962284544081964),(992,9798991979),(993,125354124558436),(994,109960961769544),(996,116558031536212),(998,1040453574143000726),(1002,14610325770565971460142),(1003,138548264091772),(1006,139647775719550),(1007,131951194325104),(1008,117657543163990),(1009,126453636186214),(1010,98965845491764),(1013,1031442526463664276),(1014,80274013601808),(1017,954849442665644116),(1018,9445872508950864896200),(1024,34088081924117),(1033,1144046262788145329),(1034,113811198795911),(1041,427889798859579414),(1049,140204712902846),(1050,9798991902),(1057,67792777968065419576748815993490915332),(1062,140203907580111),(1064,1153060607123661005),(1066,3800421139084214607879),(1067,54429382639636),(1069,486444288650321940),(1075,1085494517279801540),(1077,21763099804354644795244548),(1078,15053034108739421585474),(1085,69218862391226615509000252),(1092,454917444139106381),(1098,486444289657053225),(1105,62125158727688),(1111,454900949786730532),(1113,454900949786730537),(1115,132506654941319),(1116,55531042119757),(1117,1139527814585942150),(1119,138548934582325),(1121,8855247863792020127785),(1122,2150098844208105591415719610859524),(1123,2150098844208105591415721020260358),(1124,9408924972660920205478),(1125,125358621237416),(1127,136349240836216),(1129,8412544059460740776084),(1131,1117012568181407864),(1137,9335137968324038860948),(1146,572025878461669447),(1154,307041169708493860410606764060),(1161,12839492372788234780700),(1167,549957119701187067130858567274130766700588),(1173,1801498680323637266),(1175,1062975421309026341),(1177,68725584339004),(1179,68727664844845),(1186,463922444504809545),(1187,104465954152598),(1188,69827377741886),(1189,51682885672982),(1190,779213455781740692),(1191,563009333223923780),(1192,4612194980716322824228),(1193,69825297276990),(1194,13221773463),(1195,108313439240333),(1196,1148536116574019782),(1197,463922444504735766),(1198,1071984270166614182),(1199,572024230469492798),(1200,1153061708313116883),(1201,16644235384),(1202,8117549263472565567628),(1203,51682885394454),(1204,9445872506202152935572),(1205,1153061709319864540),(1206,50583374045204),(1207,69827377725500),(1208,118211393167510),(1209,8744567407048492089396),(1210,8744711522236567945300),(1211,60480052568134),(1212,120960574963893),(1213,1153058407294894249),(1214,9445881522748665929948),(1215,12950091770787864870978),(1216,1153054010657964233),(1217,1153061709319733436),(1218,101712879058984),(1219,252569994812397478124428771332),(1220,454914145604223053),(1221,1040449725517078678),(1222,1139548160517701693),(1223,968384434159239314),(1224,117112082899145),(1225,77078356138430074877026466),(1226,88255311515560969450618884),(1227,1053968221316128903),(1228,1148536115969572999),(1229,140204712886460),(1230,2435105338364073656324),(1231,136905372541112),(1232,81919253839900),(1233,990909029768831124),(1234,140753663393993),(1235,9445872508951536042172),(1236,1143996227424780340),(1237,1080945831702069300),(1238,262470492037476332793191841836),(1239,77077913407565104177053858),(1240,4685936917166730846270),(1241,454892702644117542),(1242,6936804533563641110676),(1243,120960709206164),(1244,855785095612776583),(1245,10847144905045612494854),(1246,55529901023268),(1247,1153060607526084765),(1248,2069053395691210442093899534450694),(1249,1139527817807241364),(1250,11342610567),(1251,12415565864),(1252,8560316187477995470984),(1253,12416016424),(1254,9445872508950931939516),(1255,9445872508949925167261),(1256,69822882570179958338240662),(1257,1139511872942481556),(1258,1148546560659128482),(1259,1044936279962443912),(1260,1153060607592603709),(1261,69825297342526),(1262,77380587593335931865440464),(1263,116010826121366),(1264,139102919516314),(1265,46733808001044),(1266,140754468602013),(1267,1153060609606459549),(1268,1144045712428294318),(1269,1153050161427570885),(1270,1071984270167023791),(1271,12349366422),(1272,17046888574),(1273,959379434061930644),(1274,14362001437),(1275,14362574934),(1276,110510986133649),(1277,12349243401),(1278,69827377725493),(1279,454896551270432809),(1280,101165137199125),(1281,8560320698775009566884),(1282,45633759518740),(1283,13540387581146570522690),(1284,2271904730338006202848682145497134),(1285,1153061709319880926),(1286,262468981064678267941168398340),(1287,170161456337568176345753891790966115942406),(1288,623994323983129723818510745796),(1289,9335106447525834768546),(1290,2150183033198643116711202311913476),(1291,4612194984565687156772),(1292,101167217803412),(1293,9335097462319832735940),(1294,9335097462319832735908),(1295,828761849185075261),(1296,9335106447525364908189),(1297,13825794191),(1298,454917442998018089),(1299,59380406575172),(1300,68726255394893),(1301,8633927509091902857378),(1302,137454121795771),(1303,124259512541371),(1304,631420149206582900915682164886),(1305,69827377856604),(1306,76472306650989940092059782),(1307,414377900465627165),(1308,9445818464106941382829),(1309,5192920853161189796119410466488524),(1310,1148555905367113890),(1311,62125158744072),(1312,68727664943149),(1313,563017031214342189),(1314,454914145604223049),(1315,8412616116498780954676),(1316,563017029335531597),(1317,579425762190514891892708401302),(1318,55531914371117),(1319,1031425481885720733),(1320,136901345706132),(1321,67623992074260),(1322,67627213692996),(1323,68725651431484),(1324,563000536661000252),(1325,454910296977907782),(1326,508962286787174438),(1327,382843355278901268),(1328,828761849185280148),(1329,136901815607460),(1330,136901949825174),(1331,9335097462319832473764),(1332,108307600261140),(1333,69825297104947),(1334,32989308690468),(1335,117656267702335),(1336,98964569841716),(1337,1153061709319880894),(1338,109959686193215),(1339,116556756058175),(1340,68727664902197),(1341,7674638263315883761806),(1342,68725651243059),(1343,563000534983155732),(1344,137454121820307),(1345,12080021533),(1346,2040040),(1347,12349259797),(1348,46732801359901),(1349,69827176357919),(1350,563017031214735452),(1351,68725584339012),(1352,122060220833942),(1353,55616122108346108574507076),(1354,1135011022027194523),(1355,110513268007060),(1356,83018967040070),(1357,77077802650515274904338492),(1358,92366560436254),(1359,131952670023710),(1360,16712007861),(1361,76169374120719644240347284),(1362,319778115947659271),(1363,572024230469419055),(1364,120960573808661),(1365,103915929796773),(1366,1044962122311188649),(1367,562997787881611284),(1368,562997787881807901),(1369,495452589698629654),(1370,572024230469492830),(1371,562996688168853533),(1372,74961998034798630131015848),(1373,136905372795064),(1374,136905372786872),(1375,17047216301),(1376,1044962122512515238),(1377,1121523316177813639),(1378,9408915964908889538722),(1379,1135012122142802076),(1380,118211594543302),(1381,14698602694),(1382,14430027923),(1383,12752167062),(1384,9408915964908486393908),(1385,1000343807017002160010809196548),(1386,6641476447009623318580),(1387,60480052568102),(1388,109413756452999),(1389,828761847171096613),(1390,1144046262788087982),(1391,8117414164280978415764),(1392,314470321470415540720478142508),(1393,1085464276951482504),(1394,16711999689),(1395,8486470663287348805800),(1396,1044949476249731241),(1397,12349399175),(1398,67627347927110),(1399,140754468577481),(1400,3394583760616297144391),(1401,69827377872990),(1402,68915412937760300121620500),(1403,140753663410383),(1404,14429913251),(1405,140753663353039),(1406,140751448678557),(1407,140752388317341),(1408,140752186957981),(1409,563017031214735420),(1410,563012082606833700),(1411,1144052852139483223),(1412,1144052858179518559),(1413,70428452356703584194543766),(1414,572013783632502857),(1415,117111142907997),(1416,136904701681848),(1417,846777897163456669),(1418,508946894630821896),(1419,508946894631018513),(1420,8707854109071897624645),(1421,9445872513900143747260),(1422,8855473099851636269140),(1423,463918595878494230),(1424,1044962122310688903),(1425,117112082825397),(1426,1643872141999194156),(1427,140753394958541),(1428,120410953269398),(1429,140202162569366),(1430,8449626707038779580580),(1431,360328106927792145),(1432,1040432680938946695),(1433,463918596079820822),(1434,1144015472569794708),(1435,17181687889),(1436,131403989008559),(1437,9445881522744840306863),(1438,101167217893526),(1439,76473819184912146277613718),(1440,4685981958109867147281),(1441,8560329696077853819015),(1442,140202162667670),(1443,55616122297514336898031710),(1444,572019282331623472),(1445,131951059410985),(1446,69827377668125),(1447,563012082606874641),(1448,77077654905420954740211862),(1449,1085464276951466120),(1450,56631627399206),(1451,463926292795432998),(1452,1139540462862303355),(1453,69827377684511),(1454,633902378470221580884275273890),(1455,76169115852790163351765140),(1456,8338788611661828890771),(1457,68726255427661),(1458,139102516822164),(1459,8892375604550803497161),(1460,17181671519),(1461,1071984270167023814),(1462,69827377872958),(1463,77380661380303427791585442),(1464,1135017067729715261),(1465,1130533264211607716),(1466,77380587570812985120686244),(1467,9298185943824139460677),(1468,66497561474192870334038068),(1469,9445818464106941554893),(1470,1148546562806874247),(1471,9445872513899875238061),(1472,77380587633869427754893516),(1473,9445872508401713062036),(1474,1080968925809049744),(1475,77077654905419305472770198),(1476,382851052867067933),(1477,959359089606967336),(1478,1085478024403820680),(1479,8486403092793753395252),(1480,119989355976491107170304004),(1481,122407650373614628820762655),(1482,8855473082259450224692),(1483,9371972920119111884869),(1484,98966516506685),(1485,7785354754356472365202),(1486,1153054010657964239),(1487,1035946125218201747),(1488,959382732328419462),(1489,990909028157898886),(1490,77077913385045456638517384),(1491,9408924972107674493094),(1492,11275526184),(1493,12080832564),(1494,69521167673662057521266836),(1495,4612194980714644938793),(1496,14315051745353585434628),(1497,563009333827960868),(1498,382843355748802580),(1499,2150190453584585897409895756611588),(1500,1153061709319749822),(1501,131399223705648),(1502,8389492795),(1503,138003139313814),(1504,1153061709117513823),(1505,7584178224),(1506,1071983720276877513),(1507,15234908167),(1508,307042076661112988414421516332),(1509,10847149439983603220486),(1510,76473265944723366846775390),(1511,633901768398830479985848262697),(1512,4501496501875354673202),(1513,1153060607593251003),(1514,7933045790088750907454),(1515,7674777890300112208007),(1516,1139527817807634633),(1517,572019281996062790),(1518,1144034165945630846),(1519,999913472190464020),(1520,130299712094288),(1521,69825297080351),(1522,66498963705999737037668492),(1523,563012082607079492),(1524,110513268007062),(1525,16912310332),(1526,572025879736918076),(1527,8389484636),(1528,68725651243067),(1529,69827176046639),(1530,6174711875),(1531,307042983687519092713074475052),(1532,307042983687519092713074475057),(1533,76773467834405365738143772),(1534,25390246441303524251942918),(1535,1148557009375576286),(1536,7181475876),(1537,6612367618688432753611712451985414),(1538,68726255132717),(1539,68725181653069),(1540,8389361723),(1541,923346238124040346),(1542,56631425687559),(1543,11419163617271601980099280966389848816105589620741),(1544,59380540940324),(1545,1157564759190519920),(1546,463924644064911433),(1547,77380661380308928101482672),(1548,59380540940356),(1549,55531578957860),(1550,1393949039022843942170654325664417659606122540),(1551,307042983687456031321362907180),(1552,14647174184229780127750),(1553,8523595835),(1554,68726724984891),(1555,490936345016475718),(1556,9408924972110828986569),(1557,1157565308946219038),(1558,99517748903997),(1559,1153060609606778989),(1560,463926291520200745),(1561,37782953708079925550268453),(1562,563009333827764284),(1563,4501446957881608257557),(1564,1026940575633997924),(1565,8117535783463230546077),(1566,105011884277854),(1567,108312969494662),(1568,118207567093831),(1569,7181475908),(1570,69826370846779),(1571,1153061709319905487),(1572,104465551245351),(1573,70730204196258027646017698),(1574,125352849211455),(1575,5963751411287831749918539980521476),(1576,2271899778577775274351287710793772),(1577,1819512527466668073),(1578,1085495069049110703),(1579,981902380337037398),(1580,127008962560169),(1581,2576128491365168170659189658861612),(1582,50583642480708),(1583,626468995135826796303411855517),(1584,131400163344478),(1585,1026937827123331220),(1586,5192923286723219292046818753814569),(1587,99517748977725),(1588,9187505472788638302376),(1589,216198623388565511),(1590,9408965499558397796542),(1591,99516339634312),(1592,1080983771162443888),(1593,66498779337645340180627590),(1594,309517049676330112222436499502),(1595,70126110207823587592184006),(1596,1080995317645164735),(1597,77380661434356521609445582),(1598,1144052860663341242),(1599,122060220735623),(1600,1044936280432255111),(1601,1053962173599522951),(1602,8117490733720443977873),(1603,563005485335814217),(1604,22542404427784),(1605,130307430351045),(1606,16643981341),(1607,56631426162767),(1608,14462814868921438027822),(1609,828761849185075237),(1610,1044949476249747601),(1611,140202431144134),(1612,55528357437448),(1613,1076488417469587590),(1614,896305396423237766),(1615,7859258840736578420887),(1616,981902380739747991),(1617,20771662165441564377594952087272538149),(1618,1886474563802689492889026859032582),(1619,454917444138770437),(1620,104465952989207),(1621,846776247694729373),(1622,140752388219081),(1623,572019282331623504),(1624,572025879736934494),(1625,16980582584),(1626,17114800312),(1627,563012083211083824),(1628,463926292795170823),(1629,1139548160853377244),(1630,139102516707476),(1631,9445872513900143747292),(1632,5192923331761425261500518847054021),(1633,563012082606833717),(1634,454910296508121096),(1635,17614360195764927819169330527440355332),(1636,8486470663288422318217),(1637,101167016345735),(1638,563012082607030325),(1639,14899929298),(1640,118210789048486),(1641,950370033166598281),(1642,1035950523265114246),(1643,633901773527669423098173825172),(1644,508963389319012425),(1645,572019281996005438),(1646,12349243527),(1647,247610980104290664207699984388),(1648,172882219891445379294602827415091591757868),(1649,8892375604550803300525),(1650,756691059061342248),(1651,1062977070912282788),(1652,118211795796103),(1653,8486358059002610696360),(1654,572019281391935567),(1655,120960574963781),(1656,120960709206212),(1657,633902377769191260138602070178),(1658,454917444139032612),(1659,463926292661215268),(1660,1031445275242807497),(1661,9445818463007429697712),(1662,55617266225363472496631890),(1663,486444290798026772),(1664,140753663410377),(1665,563012082606710825),(1666,8449631216137508806790),(1667,68916188137913343383093396),(1668,2150190453584401461496005454520324),(1669,8560320690527531335848),(1670,1148550411030593681),(1671,1139543211775852689),(1672,9408884439714182586569),(1673,9445881521099398504670),(1674,14899970129),(1675,1085495067035598984),(1676,120960709157065),(1677,77380661434355422365843618),(1678,633901773896631326170330546338),(1679,563017029805056045),(1680,14899929286),(1681,563000534513369133),(1682,572025878730129458),(1683,8523726907),(1684,905324691513852052),(1685,9408879933364501004454),(1686,1031441426750709908),(1687,119990389043703778071969810),(1688,9335178530960543547549),(1689,9445872513900143673549),(1690,140752388219025),(1691,118211594543254),(1692,828755250236260497),(1693,1148557009912316094),(1694,140754200436967),(1695,117111747281044),(1696,122060220809351),(1697,3800484168587807080484),(1698,122060220784775),(1699,122060220833927),(1700,101166412382343),(1701,16712081640),(1702,4685981953163004616783),(1703,563005483322351657),(1704,77380587629359780276641940),(1705,77380661420845722727334094),(1706,8707903660214080676041),(1707,29140413816852),(1708,1139528917520589001),(1709,139102516822173),(1710,139102651064477),(1711,131957436235919),(1712,138003609215111),(1713,140754468716701),(1714,140754468577468),(1715,122060556312777),(1716,454892702778163205),(1717,1031445275242733716),(1718,1031445275242733749),(1719,120960574455955),(1720,14430101639),(1721,1040432680939102358),(1722,125908377215123),(1723,110513267851399),(1724,1044962122512498852),(1725,138551150149807),(1726,117112082899140),(1727,1116993874000232568),(1728,140204713033950),(1729,62129789542417),(1730,122060489285767),(1731,140754200363177),(1732,136904701313193),(1733,17114800309),(1734,17181909161),(1735,62129789599785),(1736,68726725247029),(1737,68723033915428),(1738,127008023060627),(1739,12839492372788972978207),(1740,14430126278),(1741,120960709206173),(1742,8892253978219175354504),(1743,114903864623112),(1744,1062977070777794597),(1745,9150634525732254580777),(1746,122060489285782),(1747,110510986133639),(1748,959367887847833764),(1749,120960709206197),(1750,97867676172351),(1751,91812442480648),(1752,139102516822212),(1753,13490389127),(1754,109413756223623),(1755,828744800513179716),(1756,12349243415),(1757,121504558719036),(1758,527425932573054203882028130429),(1759,140204713017564),(1760,140204713017557),(1761,76473782453557429774450736),(1762,11342626952),(1763,14429913236),(1764,118209849139335),(1765,118209849245831),(1766,17114521798),(1767,130306356609221),(1768,1004372544080191591),(1769,140204444549304),(1770,1144053405720756252),(1771,574474002033391393989526339718),(1772,17181909173),(1773,109411541114962),(1774,127008962322503),(1775,495452590436966473),(1776,495452590638293065),(1777,2097401),(1778,2072825),(1779,1130524467044843668),(1780,110512261218452),(1781,17181671631),(1782,1416241614287347687134003805873288013120970758),(1783,140754602918103),(1784,348491185024968650058622674678083232505884),(1785,9445872508950931800237),(1786,9445872508951737245872),(1787,140753663410321),(1788,139102651064468),(1789,140753663393997),(1790,140754468872397),(1791,9445818460806795092077),(1792,1148557008368713906),(1793,1153061708514386065),(1794,77380587588826831726551188),(1795,1324083581899038729),(1796,9408893438114122793129),(1797,1044936279962452103),(1798,954862087519248519),(1799,14462814859574179905566),(1800,311992929939422357805041467422),(1801,76771438552926975259410462),(1802,999919528229519510),(1803,1393940871248812579427992966671942448186441732),(1804,13503584176538181550119),(1805,19949194611137382822494212),(1806,10773348927599706152964),(1807,9408884439712303276198),(1808,631419243840446821342454792354),(1809,981897982155816976),(1810,1139548160517439645),(1811,1148536116573946006),(1812,1153054010657841309),(1813,62127776063527),(1814,1153061707105034441),(1815,2515298598550835422096582739853378),(1816,68727664771117),(1817,122060220457095),(1818,441397847553171506),(1819,18777495625973433720823837405930176548),(1820,127008291610825),(1821,252563344724350999821138575364),(1822,2576128491667288936085707345477676),(1823,1080990362929848399),(1824,1116979029250982008),(1825,16711753897),(1826,262463237744553761983627837444),(1827,2089330845372795292462036887445508),(1828,1080924390957080656),(1829,16711999657),(1830,8781695141205238923414),(1831,130857387729065),(1832,8412679160296561352741),(1833,68726725238869),(1834,1319590975911280644),(1835,2028404386586195586886435954900998),(1836,4685936904520669290535),(1837,32038674249289998237229062),(1838,16980025501),(1839,16711983273),(1840,262470492037476332790507159556),(1841,14899929235),(1842,454892702778335252),(1843,1153060608667254963),(1844,8781690621112601616550),(1845,1067474069576982676),(1846,12148138134),(1847,122060220301447),(1848,14899929301),(1849,572024230469533775),(1850,572004986935435337),(1851,2028486098790218399601680219283477),(1852,103915929854108),(1853,103366241099940),(1854,19949194611138482535448580),(1855,13503521126143398363185),(1856,562996686692458525),(1857,17614096571487847391846150224063021060),(1858,572025879736934462),(1859,88255274414892394825711620),(1860,1148550411634647238),(1861,963883583378350217),(1862,62129655382033),(1863,8892402627248280846502),(1864,454892702644117512),(1865,1071984270166999175),(1866,17614197983535865760865219207527497748),(1867,8389484597),(1868,122060556279953),(1869,2150187984958800258232302042628102),(1870,29139474292756),(1871,118209849475238),(1872,62129655382057),(1873,12349235336),(1874,454892702174257172),(1875,137454121795765),(1876,21104030036374498170841165133007650847),(1877,105010944245801),(1878,68726725271643),(1879,20771479616327491572077834781940203566),(1880,1182066095019696250395413458084669202727362578),(1881,3800484189480675614761),(1882,8634058124478226268212),(1884,68726724976693),(1885,71335183677961894102401192),(1886,139100367863836),(1887,104465752727702),(1888,2150158270771006118243477641109550),(1889,19949416080169151068422148),(1890,14647012043646870560774),(1891,1010197460063806521014512951362),(1892,4612194981816908292169),(1893,14429913224),(1894,99517749035156),(1895,55528894341140),(1896,309517956776590750106926620691),(1897,563017029469773901),(1898,62126568210477),(1899,139104395952329),(1900,139102651064516),(1901,999917327125627030),(1902,454907547997511750),(1903,9482761497348356694231),(1904,2292174755704676234238832587186220),(1905,508966137762521136),(1906,563017031214809165),(1907,1819524075560099884),(1908,4685981961960171290686),(1909,1044962122311188615),(1910,2150165700526935801809428260470790),(1911,26391030702085),(1912,12148064406),(1913,448162707409554860909380575253),(1914,152464114477156870634677911001743218573320),(1915,7181320242),(1916,21104009714348093806178778924079104028),(1917,62129655373895),(1918,2435100834764446285828),(1919,29140078370836),(1922,1085493417768173764),(1923,572019281391763503),(1924,727935039929924648096275660806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510930,get4 s2510930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc784886b032d 0x1c2c389875118a6 0x3ade0198005133a 0x3adc00f8323032d) (w 0x3ac413e827f04b6 0x127424084831dfe 0x24f2758c94b08c2 0xe5c3208df10dea)) (q (w 0x266c49e4df186ce 0x37c44e085690c7a 0x20f42b185d10bce 0x199c29e8339099a) (w 0x51c4248461096a 0x7fc17182d3029e 0xd841a549c1844e 0x1e9c3d687690f06))) (q (q (w 0xd2a6f8c3ed09c2 0x1d7c09d878106ce 0x37c425a89c10cce 0x118454482d505c6) (w 0x5240a783ed000a 0x3c063ca81369383 0xcba781c36106ce 0xd2c50a877d06da)) (q (w 0x37c435486671e06 0x1e543494f0b87da 0x199a349c3611e06 0x270413d4f0d826e) (w 0xc12e80d704fa 0xcc24084831d62 0x27064a58461093a 0x3ac65f582e31261)))) (q (q (q (w 0x1d3c49486fb12fa 0x170449a885b1222 0x95c24084cd1382 0x21aa12bc1df08c2) (w 0x314c0ca89c1825e 0xb02787c0050e26 0x4dc2b58f0f060e 0x12d425b86671cee)) (q (w 0x14057871308c2 0x9dc13a814f016e 0x145db8f0e9e23 0x237476b89149e1f) (w 0x239422b853a9e27 0x12d43cf4f159006 0x3c5e13c866705aa 0x17921e6c3c30799))) (q (q (w 0x133c3cc4f1987e6 0x8c41144f1b89aa 0x8c627c881c8453 0x5142a18a21103d) (w 0x1042f38b1b0ac6 0x3c7e27c88169e3b 0x3c862f385a10ac9 0x3c3a791c4f91049)) (q (w 0x96c1398c5303d6 0x331a0f5c0050e26 0x64a792c2df05aa 0x1d7c114820110d6) (w 0x29b2114c0050e1a 0xc2c3af4a6d85b6 0xe643664f27860e 0x2d7414346cd86ce))))) (q (q (q (q (w 0xfa40c783a49e53 0x3c4479384e1064a 0x1ec405a814904ee 0x3cae23e8005026a) (w 0x644192830b02e9 0x3cb612d827318a6 0x4d42308f2b1e2e 0xf3473b8367000a)) (q (w 0x2d400281350f62 0x185408882c09e2f 0x314c08e8e3b1e57 0xc941de8189044e) (w 0x9dc7888f2709c2 0x1c4c386814904ea 0xf343ed808d016e 0xcc00281350f62))) (q (q (w 0xef44894f11816a 0x144e081969227 0xb5412d82c09383 0x27041178c531e4e) (w 0x1c4c38684b5096e 0x314c66344b7800a 0x7ac13c82df05aa 0x12dc27083f507e6)) (q (w 0x244c71d83cd0e26 0x3c9c1eb43f5800a 0xfd40a482771e22 0x267405a83cd1e2e) (w 0x4d43d887130e1a 0xcc05b870b0ea2 0x314a1e6c005011a 0x3c9c2f08325184a)))) (q (q (q (w 0x9e225bc6a317d6 0x363c25b81491e5a 0xf3c207841706da 0xb8c49984d517d6) (w 0x1c344ce83cd0d46 0x1d4409a87d10e26 0x23401980b70e16 0x38ac52e43cd800a)) (q (w 0xfd42f1875f0736 0x26ec17182df05aa 0x225461888b31836 0x11f41e6814f1886) (w 0x1ec4386899d016a 0x1c2c3a881350fa2 0x140468033016e 0x1a446298324879b))) (q (q (w 0x3bdc33387791e4e 0x3c240a4827504ee 0x1c342308e770676 0x2dc38587510e26) (w 0x8e408e8f2a87eb 0x3c3c19281bf0312 0x52413a82771e4e 0x6fe002808d0e1a)) (q (w 0x9e425bc2d51d6d 0xfc471d81bf03d6 0x337c1de83c307de 0x23405b899d07ea) (w 0xcc00281350fb6 0x96c62989c0837f 0x291460084b704f2 0xf3423f81bf029e)))))) (q (q (q (q (q (w 0x2dc389899d08c2 0x6fe002808d0066 0x476090811d0581 0x145db82290321) (w 0x95c0ef81be83d7 0x6fe4a58461093a 0x8dc11c83e90015 0x8477783a51376)) (q (w 0x228477685cb0036 0xd9c366847f1de6 0x2e002846106c2 0x2340028efd0b95) (w 0x252c230849d0066 0x225c4fc87f083bf 0x3bbc23f82371de6 0x2a400581df0046))) (q (q (w 0xcc12b808d01aa 0x6fc4a58461093a 0xf3c3ac81748017 0x337a0dfc36106ce) (w 0x77e240848307da 0x95e25a82bb0f3d 0x202a15dc6bd0ac5 0x9ea1e1c84909f2)) (q (w 0x1de412e86931c6a 0x17221e6c4611e06 0x252c23f849d0046 0x13821f8c00508c2) (w 0x1c5c3d6814d1d3a 0x35c06c83cf0eda 0xfd6488883d0a1e 0x21bc2fa89d51771)))) (q (q (q (w 0x10434a8cbf0d7e 0xfd42e4c6f5096f 0x6821fac4cd0a0a 0x14dc40388e9086a) (w 0x24ec37d8d0d134a 0x1414002849b07ea 0x96c62941a1899a 0x1db43d68d9687eb)) (q (w 0x13342e48911107a 0x23a41b483cc8b97 0x24c448c893b1e0a 0x12841af84150b96) (w 0x12e428280050342 0x120c19c848107da 0x30ac25b41a188c2 0x93c5ba43cd907a))) (q (q (w 0x179c1d5870105a6 0x9f4334892e849f 0x36c169825d0d8a 0xce42668005194a) (w 0x1a4e1d1834a8d23 0x126c34880010056 0x93c49e469187da 0xce40d089431236)) (q (w 0x11842408483099a 0x14c68687fc8343 0x12dc48a8f13074a 0x143c2e583e90dea) (w 0x133423e84b3079a 0x1b1a2e5c505000a 0x14dc31086451442 0x245440e82311b02))))) (q (q (q (q (w 0x8c602086f510c6 0x1de235ec4f91041 0x26ba3bcc33b06d2 0x7d45b78a0b0586) (w 0x1a5458d8f21027e 0x1de4250479f8082 0x2bc23085090246 0x270605a86bd135f)) (q (w 0x1804310856f1e39 0x10d42b186550a7a 0x64c1d18225028e 0x2674018802b032a) (w 0x179c34a80050936 0x1d4413a8f089857 0xda425d870b0cce 0x30ac25087791cee))) (q (q (w 0x11843cf8f1f1382 0x2bc05b8505000a 0x3c8c05a86bd0672 0x141437a8231096e) (w 0x11842e5847f016a 0x201c21a8b2e8b97 0x11fc2668d0d0a6e 0x34044748849135e)) (q (w 0x24c428284610df6 0x142e589c19276 0x2f722e5c00b0342 0x32ec2228c2b8d2e) (w 0x13e43808e290a6e 0x246c49e882b0bce 0x68405a85cb1286 0x244a0d0c00b0a0a)))) (q (q (q (w 0x2fdc17087cf0f5e 0x3bfc13f8c1b0bc6 0x1184240885b0972 0x13e44d245cb829e) (w 0x32ee41b880b0bc7 0x1284552c02f1549 0x14241e7813501b2 0x32ec663c4610a1e)) (q (w 0x53c002833f068a 0x331c4224cbb816a 0x1bd45e783451976 0x53c600800508c2) (w 0x365e01581929977 0x2c2e58cbb1381 0x178c5cb49c1800a 0x2f3e2a38701179e))) (q (q (w 0x2a9425080311b2d 0x24f45e7882a954b 0x172c05a89c11286 0x2c00284610342) (w 0x2a241fa83248343 0x3b9c3d684e105c2 0x24c21fac7950eda 0xfd44888929049e)) (q (w 0x3bfc266833907da 0x11024e0c4810906 0x2a941d182770b7e 0x4d43d18779009e) (w 0xf3c3ca876b142a 0x16fe05780b708c2 0xc945e7c2370265 0x32ee0a482771dce))))))) (q (q (q (q (q (q (w 0xeac5ba82fd02cd 0x237478f88170bce 0xcec6cbc7011a02 0x9bc00285bf0672) (w 0x1a5c71145bf816a 0x14dc3fe8445197e 0xd5a711c7011a1e 0x388c5978d971a02)) (q (w 0x2c28284790e02 0x118423f84cd04de 0x11fc48283e507d2 0x144428288410b7e) (w 0x141c28689c1016a 0x118400281a10016 0x6840058511108a 0x2c36484991612))) (q (q (w 0x306c4c445bf8342 0x2dc0578717079e 0x53c2e58c01154a 0x684283850d0b7e) (w 0x686005800508c2 0x24ec48a84b71279 0x8c625b82308b7f 0x14642e5c1270649)) (q (w 0x1ecc48283f505c2 0x12e477f83ed0ed6 0xf843a784810906 0xfbc32043f58472) (w 0x270650a898987ce 0x142405b83e1135e 0x24141f98ee29b2f 0x14246cb847f1c6b)))) (q (q (q (w 0x365e05a83e108c2 0x266c37582d3075d 0xf0c11c884b0d2a 0x3ade00485629cef) (w 0x141473b86f51095 0x12cc71a4e77816a 0x39dc4244e3587c2 0x39de11c80051b2e)) (q (w 0x2f24771c2df0649 0x363c32086cf07de 0x2a92779c23907c2 0x1e543a081351976) (w 0x141c77983e7079e 0x365c71a8e7708fe 0x1d3c1f083f5016a 0x2c00284610472))) (q (q (w 0x36425043f58342 0x365e5db85709977 0x39de0a181410531 0x9fa779c04f0745) (w 0x1c5a174c14905d2 0xd1c4368efd84ba 0x1204241885b04fa 0x26742504f0f829e)) (q (w 0xd1c12e84150a1e 0x1184241827d1e1e 0x7aa787c14f000a 0x199c2eb81eb84b6) (w 0xf3c29f8c110976 0x267425084151c76 0x300419f8345198e 0x3c3c09a80af016e))))) (q (q (q (q (w 0x11840a78aa5000a 0x306c25984e09e23 0x4d43d88f1108fe 0x53c5528f0f016a) (w 0x1423081a107ea 0x186437441a18016 0xf3c1f085e087eb 0x1c5c11387c70f63)) (q (w 0x53477f88c70e0e 0x3c4613d825d04fe 0x26b40278c5318d5 0x1c42635ca150f2a) (w 0x17840ca87c7044e 0x12846c7802b0062 0x31ac20a84110836 0x96c3578f1118d7))) (q (q (w 0x9ec5f5814d0cbe 0x1a8c1718eff04fe 0x146457085749e23 0x4ec3d980d702de) (w 0x1e643b589ad0e2e 0x62c1064f13879e 0x1354788420d831e 0x1424084830972)) (q (w 0x3c242504f1188c2 0xfbc6638cdf133a 0x197c23e86b30b82 0x2a94385875104e6) (w 0x2bc05b846104ea 0x267441146b3800a 0x2a943868cc71e36 0x1405780b708c2)))) (q (q (q (w 0x11fc5f58f1789aa 0x1a8c13a82730d66 0x1ec2139cf1108c2 0x24cc69186b507de) (w 0x3bdc1718c0918a6 0x3a3a359c7d108c2 0x1aca3d8c5430c32 0x2dc00281350e26)) (q (w 0x3c4423e8273015e 0x1ad41f78c6a8d67 0x31ae2308c091266 0x28543b589af1c1d) (w 0x9dc6354e0f816e 0x11f43598aa50292 0x2dc23082731dee 0x1400581a11e22))) (q (q (w 0x31ae06d84a08d67 0xf3c39a84150a1e 0x142308135001a 0xe82006c0af016e) (w 0x3072747c369009e 0x307626a82270472 0xc9477381270a31 0x1e543b587b3183a)) (q (w 0x4ca60ec4d50966 0x1f2a78ec7630e7e 0x199c3e5c5e10276 0x89c78e868b184a) (w 0xc40ca8575046e 0x143c2508d8f0056 0x307420a84110836 0x13542308ef7000a)))))) (q (q (q (q (q (w 0x199c3e586ae9e43 0x9dc790800c8f97 0x12cc26a8f170292 0x9cc77b86b308fe) (w 0x68455b800b1e22 0x177c0f5427388c2 0x38ec29f8c110cce 0x29141e384bb0942)) (q (w 0x331c78b800d133a 0x2a9478780b7015e 0x9cc0a78b631802 0x684005800508c2) (w 0x2c7c1cc8c4e8343 0x1c5c04a81eb8942 0x396425042738696 0xf1e09680db0a32))) (q (q (w 0x1382359cf051149 0x1dac3d98731078e 0x1d5c4dd876d0f5a 0xaf40c980050f2a) (w 0xc012801f04c2 0x1d2c3ab877d04e6 0x143ca8769079e 0x120424183ed0972)) (q (w 0x1d544dd42bd88c2 0x1cd4012801f078f 0x15bc04a80db133a 0x105420d850f0942) (w 0x120c3318005057a 0x1d2c56942bd88c2 0x10542088ef2956f 0x2adc3c287950696)))) (q (q (q (w 0xaf40038001154a 0x120424184b907da 0x684005800508c2 0x2ade2888840857b) (w 0x21a42828993126a 0x1d3c4944ad38082 0x39664988ad3198f 0x3bce49489931269)) (q (w 0x6840058e591141 0x4b428c42bd857a 0xfb43b589050f66 0xf3411c8e349cb3) (w 0x133428280051baa 0x21d41528b3e879b 0x12dc2df82f9197e 0x12dc37a8c12896f))) (q (q (w 0x212406a883d1b1e 0x106c28784a11062 0x1472c84150822 0x28aa25bc4cd0a0a) (w 0x2dd473c8699027e 0x22744b986c70d7e 0x3c2454c45bf8082 0x2dd409f8147167e)) (q (w 0xce42f382f9197e 0x20f426682a5108a 0x41419c84cd0b7e 0x25ce38088a48b7f) (w 0x2852515c7011089 0x1e543ab89050b7e 0x31122dfc00507da 0x8bc629856d1dce))))) (q (q (q (q (w 0x26ec0cb81930942 0xc012801f01b6 0x28ac2df41938eae 0x1dac39881930342) (w 0x143423085110f2a 0x15b61f680050016 0x16fe36586031e19 0xe745e481e5032d)) (q (w 0x8e42df8d8f0c7a 0x21222dfcef70f2a 0x64c50a85bf0ada 0x14343ca876b0e62) (w 0x68400284b70a22 0x2c25c82bd1dee 0x1184240848307da 0xda465d85188327))) (q (q (w 0x43b58a150f66 0xd2c3c2874a896f 0xac01883a31d0e 0x420a84110942) (w 0x3a1c01884a08adb 0x28543a58369009e 0x16fe000856d0f2a 0x120c25c83ed0326)) (q (w 0x142308ef70902 0x64e15e81a10016 0x38d415ec3051001 0x2de437a82391772) (w 0x133428288ab1142 0x12841b783dc8d97 0x2a9474780d91c3a 0x1e2c05680b31dda)))) (q (q (q (w 0x1e543b589050e96 0x8c259fc47d08c2 0x24a2118cbfb0dea 0x135c59f8ad395a6) (w 0x133428280050462 0x38d25fdc50f0966 0x1d3c11c8b3f09ae 0x1b2c259850f17f6)) (q (w 0x17244254b3f800a 0x4241e64bfb907a 0x1b2c59f8bfb0e9e 0xf362668505000a) (w 0x374365c0e10fad 0x2864530813f16a2 0x22a44a182a504c6 0x311c75a4b3f8082))) (q (q (w 0x2de445284e509ea 0x2de602088ab0dea 0x18f41f381e71791 0x2de411c8d8f064a) (w 0x1bac37383050c02 0x2de645586950dea 0x142428785bf1cc1 0x1044348ef29827)) (q (w 0x1bd42f689149977 0x1c044c045c98b92 0xcec2e4893d11d6 0x118411880ad1826) (w 0x2cfc65d8023000a 0x7aa118c5050152 0x7ae046874b0eae 0x304c5c985bf142a)))))))) (q (q (q (q (q (q (q (w 0x1726284850f0046 0x17b44c9879f10b9 0xa9479445ed8082 0x1bd413185ed10de) (w 0x10ac32745ed8082 0x168422a8f0517ba 0x23ac27285e70e02 0xcec2f6891b127a)) (q (w 0x32ec11885c907ca 0x2cfc282800508c2 0x1722118c3390152 0x8c43a782391312) (w 0x14287850916f2 0x2cfc1e6847f0a0a 0x264a118c4610152 0x282c422861f07c6))) (q (q (w 0x1b3425043cd8082 0x8c0028461133a 0x1bd427a83cc8bdb 0x2a459f883117f6) (w 0x2cfc5fd884b09ca 0xaf440543cd8152 0xaf637a86950dd6 0xaf2327c5ed19bd)) (q (w 0x212c34a86f513ce 0x8c441883cd0472 0x8c60548b3f0a0a 0x16fc3ca81eb0bd9) (w 0x1423080230676 0x3bbc00289c103d7 0x11fc0848e34857b 0x20c215ec239057a)))) (q (q (q (w 0x1b3611883cd8a22 0x8c00281eb1429 0x26260a38aa48f3f 0xa940488ec31432) (w 0x2a400281c31dee 0x4c47118f149383 0x15724f3ce5d1016 0x15c0f14b798cd2)) (q (w 0x267438d81310942 0x2b40a38aa50e0e 0x14152880b0512 0x270413185110152) (w 0x14144f384f908c2 0x27043cf83e503d6 0x141c28684610046 0x78e2888a2b0a22))) (q (q (w 0x202c0f5c0ad1dd9 0x39741448147154a 0x98c0548461054a 0x2b4c230847f000a) (w 0x8c4286851103c6 0x1d3c15e41e38d9a 0x1444002846103c6 0x78e118850d0a0e)) (q (w 0x212215ecc931549 0x2c118851103c6 0x24a20c9c1930342 0x189c6c041e38f62) (w 0x1b362c5855c8463 0x244449a81e31239 0x1c6e2fa816683c7 0x1b324f3c0ad1015))))) (q (q (q (q (w 0x1040ec46cd8a86 0x27ae02089ea83b3 0x2882525c0411495 0x1041784a218082) (w 0x28460208a1085e3 0x1ed251dc0411475 0x1044ea47b58082 0x284e0208a1293ab)) (q (w 0x2d42569c04116b9 0x1045c34b518082 0x2e1e0208ba496bb 0x5a009c0410025) (w 0x1045be40178082 0x264e020899296fb 0x33ca5d2c0411895 0x1044cb4bfb8082))) (q (q (w 0x312e0208d1c932f 0x320a649c0411a35 0x10462f4c838082 0x337e0208e0898bf) (w 0x185a020c0411461 0x1a8c0c94617840a 0x1d240ae4a31830e 0x7940ae4cf38e52)) (q (w 0x199c15c87609a37 0x346c3a18749065e 0x1e7c25d8ead1266 0x8c23e819317de) (w 0x6842b68aa5000e 0xae623081870016 0x12843338399130d 0x11842f6808d0122)))) (q (q (q (w 0xe6601181870342 0x2443be832f0ccd 0x12ec1cc8e170696 0x68400584610f3e) (w 0x8c0c38193000a 0x2344ce432f8572 0x27044504399800a 0xcbc1cc88228bdb)) (q (w 0x8c2f6800b0572 0xae623081870342 0x1284018802b1d0d 0x2a9470e83dd065f) (w 0xe641b984a08ec3 0x1edc3a2878f0ec2 0xfbc51985190f66 0xae41de83c10676))) (q (q (w 0x64c0d0800b08c2 0xae6011847d030e 0x1da43a48415065d 0x2e42f687250e52) (w 0xcbe00280070002 0x3a6c7818d251c21 0x386c2508091082a 0x31aa3b0c0050732)) (q (w 0x1d5c3b58715082a 0x6c01089bb0ea2 0xcbc00287610006 0x2c7c04680b88ec3) (w 0x141e78a150e5a 0x1d2470e47b78046 0x386c3948aa510aa 0x140d084610172)))))) (q (q (q (q (q (w 0xe642504729830e 0x15b61de84150ada 0x26b2411c6fb1a01 0x21566048e311da6) (w 0xfbc2e485bf0c9d 0x17b423f89330d6a 0x2b405984d905ce 0x140d0800b08c2)) (q (w 0x5bc0c8464f830e 0x1ad4172875b02ba 0x1ee41f7874518a6 0xae428c8e110f66) (w 0x302400281a10016 0x11840c3847f0046 0x1406c8e7c8f73 0x1dc613187709383))) (q (q (w 0x1c8c627812f00ad 0x1e2c3c987450eb2 0x33cc05c4c4f86e6 0x1dc2635c007154a) (w 0x1acc44e47718152 0x159c7508771171e 0x12841af8c6b189e 0x1ad416982e51382)) (q (w 0x17241f3833b07de 0x193c00281a10016 0x61c23f80230672 0x89c0c845c988c2) (w 0x15ac3a687651a36 0x128458f86671086 0x3ab404680911c62 0x1ee439483c10976)))) (q (q (q (w 0x68400585c90572 0x8c604864f000a 0xae6230818708fe 0x8c15c850f0ad9) (w 0x684005846108fe 0x8bc2e542b9830e 0x15ac09b43c1983a 0x314c0ae86670322)) (q (w 0xf0416c82e50d52 0x3c6c70887950e8e 0x39f404884a1082a 0x140d084611c36) (w 0x13540c3800b0966 0x36c3df87308adb 0x105428784a10b93 0x89c11782390f52))) (q (q (w 0xcbc2b680031dde 0x118415c84b309aa 0x61c00281a10016 0x96461642b98c9e) (w 0xae44508ef717d6 0x61c51881a108c2 0x4ec33342b98152 0x328c0c8456d8ebe)) (q (w 0x3b9c11b82e51482 0x2db402b830d0612 0x199c2b585691d0e 0x39f404884a1163e) (w 0x14343ca832f0e52 0x1a1c76985110ec2 0x11840d085070c9e 0xae476387230e9a))))) (q (q (q (q (w 0xcbe0c3800b000a 0x89c11782390f51 0x1e7c23f832f1dde 0x144400281a108c2) (w 0x3b4c005850d0a0e 0x193c0c382b90d0e 0x2db418e8eee865f 0xcbc2e185ed17d6)) (q (w 0x61c51881a108c2 0x14c09942b98572 0xcbe3c2834b063b 0x261c09e81370e82) (w 0xe8a09ec6a90cce 0x1cfc1a5c34b063a 0x1d943b187870ad7 0x25409e857502de))) (q (q (w 0x104420d84a1133a 0x142df8e11082a 0x128209ec2e505b2 0x35c3c082731e16) (w 0x1e641e7874b0eae 0x4f42878b931826 0x3c7209ec0050b7e 0xcba2e5c227046e)) (q (w 0x6540ae874b0e7e 0x81c1e5432f8322 0x1a2c2e58325065e 0x1e141a5432f8f96) (w 0x17843e887cf0e82 0xcbc2b7865b0d5e 0x1ddc3bf856a865f 0x8bc19283150ee6)))) (q (q (q (w 0x25419781bb0372 0x106c2508d8f133a 0x16fc70884150822 0x143c1e041b9800a) (w 0x140d0813d0372 0x2abc00584b90906 0x118415c848109aa 0x143c2e4413d830e)) (q (w 0x89c11782390f52 0x7c60781970942 0x16fc5578003004a 0x12e424084d50906) (w 0x1400581a10572 0x3c4a001c461030e 0x65a0dcc2d905ca 0x1abc11781e5063a))) (q (q (w 0x3c0c25081b9183a 0x1d043c082730cce 0x1e6450a874d0eb2 0x144428686871d8e) (w 0x6842df8003027a 0x2c25c8483000a 0xae424084d5155e 0x319a001c18708c2)) (q (w 0x3bdc5f5882104b2 0x68423080031142 0x61c15c8aaf1462 0x1282001c1870326) (w 0x1ad209ec1950056 0x350a0c9cbb315b6 0x3a6c4d681b98926 0x2a9473e84a1082a))))))) (q (q (q (q (q (q (w 0x1ad4345854f0bbe 0x68400589330d62 0x29145b18187000a 0xc230847f068e) (w 0x199c0488e1a84e7 0x3ab42a78549154a 0x2db215cc0050976 0x2fcc0c88209040e)) (q (w 0xe6c32043158d0e 0x14fc4dd432f832a 0x400d8021194e 0x6e43b1434b8172) (w 0x1a942ef866704be 0x2f420dcc53f0aa6 0x15c0ca43c18d4a 0x1c7c629856b825e))) (q (q (w 0x124c3cc87951c22 0x23425084151d36 0x4f22dfc005000e 0x1c44629841502da) (w 0x386c392872b0ed2 0x28ca09ec0050172 0x2442df868717a2 0xd1c17282b9027a)) (q (w 0x291423f8c0904e6 0x684005846112da 0x4f60c3800316c6 0x1e5462984930ad5) (w 0x1474d87990e3e 0x6e40a5854f177a 0x384406b84a11d36 0x1c25980050f2a)))) (q (q (q (w 0x20c4637880a82db 0x1d5c4dd8273809a 0x9ce13981968573 0x8dc3af80571841) (w 0xae43908273044e 0x196c35782d905ca 0x15e19f83470aa6 0xc941828acf1061)) (q (w 0x199c34586a90b96 0x25dc02b814b0a9a 0x128406a80950782 0x5b420a841b0a1e) (w 0x2c0d08461000e 0xd1c09e818716c6 0x314a02bc003067e 0x12842a783dd177a))) (q (q (w 0x1c3406c8cb9154a 0x1e643ca8e110f1a 0x9ce61285ca82db 0xb643548d2f0ebd) (w 0x15342a7822704e6 0xac5528c99032a 0x143c250899d0062 0xcfc02b816d082a)) (q (w 0x140d08461068e 0x4f4259800316c6 0x154202bc1870016 0x5b629f81b91866) (w 0x6441928207037d 0x314c09382c0837f 0x155c35286ab037e 0x12cc20a8e9b0f2a))))) (q (q (q (q (w 0x834197861084e7 0x386431e418b8316 0x4940c581951dea 0x26b4629830b025e) (w 0x52c6198c3505b2 0x1f640b68e9b04e6 0x128420a87951c22 0x1c0468091011e)) (q (w 0x1d4c1a5408f8966 0xf1c39a418b8e4e 0x2a9470d80db0036 0x2f3c0ca420d800a) (w 0x8470d80310056 0x143c2508977041a 0x1cf478d84150836 0x15c241808f0316))) (q (q (w 0x2d8c00281a108c2 0x61c005813d0006 0x1e540dc8e9a80af 0x31d4357408f800e) (w 0x23c25080950782 0x1942047c687062a 0x1b4c12f809515c2 0x52c2a68ee70cce)) (q (w 0x1a1c230833f011e 0xc5b1850d0f2a 0x61c002800b0966 0x247c0df408f800e) (w 0x177c2e986ab1c7a 0x1e543ec8557062a 0x6e6259850d1d36 0x314c104831d0329)))) (q (q (q (w 0x30d436982d9135a 0x6e40a58c331dce 0x244250816d1d36 0x1c0478483011a) (w 0x1e54343851108c2 0x12cc0018b630a1a 0x15c7638741027a 0x23e0c3800b000a)) (q (w 0x199c35782d90eb9 0x1c34552854d0a9e 0x23c0c58483068e 0x15c28686870f32) (w 0x2c230813d0966 0xc5b180050342 0x81c3af4057830e 0x8a438688010322))) (q (q (w 0x2cc2a785df154a 0x291423f86b5015a 0x136417382dd155e 0xc002846100ae) (w 0xb4c589882080af 0x2fac152814709b2 0x15c4508c0117de 0x1a8c00181870342)) (q (w 0x23e1318ecc80af 0x1f5a09ec1eb0905 0x62e0c5816d8116 0xf7443382391275) (w 0x36449284a106be 0x2b438b81b99972 0xf3c665878d0316 0x143c28482630f32)))))) (q (q (q (q (q (w 0x22a442482a511d2 0x15c00281a10016 0xce424080a9148a 0x61c23f8345068e) (w 0x2b4a0c5c00308c2 0xa941438289027e 0x6fe42586f504c6 0x2984144813f17f5)) (q (w 0x141437a8263054a 0x118424080a90016 0x2624386420d830e 0x98c15280ad0512) (w 0x14243cc820d1baa 0x2c00281bf0a1e 0xd141a384810152 0xc230818708fe))) (q (q (w 0x115446141bf8316 0x180429c820d886a 0x22ac44b86f51b02 0x14140d0818b037e) (w 0x11840c38a450016 0x279c386418b8006 0xa941448147154a 0x14441a382631cba)) (q (w 0x11fc1a2850d0f32 0x1b2458480050a0e 0x118424080a90316 0x61c00580570006) (w 0x62c28888310932 0x62e0c381a10016 0x332c07880dd0fad 0x2ae20dfc0a900ae)))) (q (q (q (w 0x3a6c1da83b70ace 0x5b4386422986be 0x60c55c416d8f32 0x2b644e48ef1076a) (w 0x6e40b680e100be 0xd145bb87990f1a 0x120c19c8347067e 0xa942878263037e)) (q (w 0x19dc23084791092 0x12cc0018547000a 0x61c00580570316 0x363c06a82d682db) (w 0x1054208841b0942 0x38420dcc547030e 0x12cc0028ebd09ae 0x97e37a8534837f))) (q (q (w 0x118405482bd03d5 0x61c4694273800a 0x35c11484a08573 0x1f74014805f0e1a) (w 0x61c47582b90182 0xce41a3833f0f32 0x375426b82730906 0xa940dc81bf04be)) (q (w 0x19dc230816d04c6 0x12cc0018547000a 0x2c282818b099a 0x2b4444f416d830e) (w 0x222445c853f1b1e 0x83429841b98c02 0x3a3c0f58af4837f 0x24140df8897148e))))) (q (q (q (q (w 0x143c6c086010372 0x22a445588310dea 0x140d0846102da 0x15c00185470a0a) (w 0x2c0c584b3099a 0x15c583416d830e 0x5b40c3800b0d92 0x173c08583248373)) (q (w 0x2a404741bf8472 0x306c1a281470906 0x6fc005408f920a 0x6fe0c38003000a) (w 0x21146878ed70fed 0xa941398483067e 0x23c09881bf04c6 0xc282800508c2))) (q (q (w 0x62c25984cd00ae 0x61c005850d0a22 0x144441881b902da 0x61c00581a102da) (w 0x23e00b87d68007 0x5b600b80130fc5 0x2c282874f1975 0x24c40c381a11142)) (q (w 0xc55b80570006 0xeca001c1870016 0xdbc386400b8b3a 0x1e6425080b3015a) (w 0x15e2308b630902 0x62e0bd85971191 0xe7a0c9c5d30325 0x345a0d0c4150822)))) (q (q (q (w 0x3ca0dcc0650b5e 0x6fe0328b8d1bb6 0x5c106c0130fc9 0x50c09f82888453) (w 0x5842f5856484e7 0x5c3cb42898b46 0xaf656983848573 0x56a16bcc0d1795)) (q (w 0x197c13c42dd8a9e 0xc7603087f6862b 0x64c43e88231115 0x16446bc432f948a) (w 0x23e009808e8697 0x1d8a1e0c50f1061 0x203a1e3c2d505be 0x2ea45ae43dd85ce))) (q (q (w 0xcbc4418a1902ca 0xc230884f1122 0x98c4b680a90a0a 0x27143e2432f854a) (w 0x9bc05480b90116 0x1a7468988de8ad7 0x1bec2b5810500ae 0xf3c3968a9711ca)) (q (w 0x2fd428284150936 0x2914197847f0046 0x2a4152819308c2 0x6fc490405792da) (w 0x1e240b58b5511be 0x15c25080d51ae6 0x1184522832f04c6 0x25b405482a50326))))))))) (q (q (q (q (q (q (q (q (w 0x23ac0df893c80af 0x1184522819300ae 0xcbc152896d0152 0x22c4e287c280af) (w 0x143c3cc84b70e1a 0xcbc1df8057107a 0x11fc0118bf50152 0x237202bc96d08c2)) (q (w 0x287c35a4193952e 0x25b4054805707de 0xa94131846108fe 0x12ec50f86b080af) (w 0x2a413182a500ae 0xc54358405792da 0x3644171854f037f 0x291a197c877062b))) (q (q (w 0xaa418a8547152e 0xe8c43e4315865e 0x159401588850b1e 0x106c0a384a10ade) (w 0x383c13c84150822 0x24cc006865f0cb6 0xb8c2e883ef0d62 0x2fd443b88831b22)) (q (w 0x11fc02b83150672 0xc4b680a908c2 0x12846ee889e865f 0x1c34056808d0f6e) (w 0x8c2308799096e 0x2a5c44b456b913a 0x143c284856b0676 0x15c18a8bf51062)))) (q (q (q (w 0x25b4054846108fe 0xcbe19782a90006 0x1d2c01587850d25 0x1054208815b0942) (w 0x197c7078d2304f2 0xfbc3588933001a 0xc541978d9105c6 0x11fc5fa802300ae)) (q (w 0xc230896d0152 0xc56054896c80af 0xc4478b77152e 0x62c492432f854a) (w 0x2e320c5c35f06ce 0xcbc23f45bf80ca 0xcbe02b84610a8e 0xcbc48c8315077d))) (q (q (w 0xcbe0018057111e 0x2a5c42489af11d1 0x120423f80a90552 0x223c468832f1152) (w 0x15e001846100ae 0x20da197c3690941 0x14fc2aa45c9952e 0x173e096882e8b97)) (q (w 0x4b441e45ed901e 0x1bd467e8bfa8c23 0xc230884f1122 0xaf2327c2a504c6) (w 0xc5413986518dea 0x2e5a349c64f054a 0x11841df847f1a0e 0x27c418a8263054a))))) (q (q (q (q (w 0x15c282864f0d26 0x1a403585fa8c9f 0x20f22fdc11b0d8a 0x1bd46b14693868a) (w 0x1aae51089828d53 0x15aa359c5af19f5 0x291c44b85470676 0x271c2878509152e)) (q (w 0x1400188771062 0x11fc4b680a90c9e 0x5441a456b88c2 0xf0c4e289831442) (w 0xc64351882f1016 0x203a38fc6f51772 0x543e246a98d52 0x3c7c40b89831442))) (q (q (w 0x1aa415489c5152e 0x2ee418c871f135e 0x11fc2b580b50dea 0x1184002896d0152) (w 0x15e02b85050006 0x2a5c47589af1095 0xaa4240847f0152 0x15c44888d51156)) (q (w 0x15e00184610c9e 0x223c47482af152d 0x58c2d481b48ad7 0x1c7e0b1834a8c9f) (w 0xbda390c12d101d 0x2ea45a842f7949e 0x213c40780cb05ee 0x26d2391c2a50006)))) (q (q (q (w 0x1ca618c89d505e2 0x12843e283670fc5 0xa6406a80dd02f6 0x32c13187291d7e) (w 0x32c54b89c504e6 0x1e2239ac2a508c2 0x37400c473f82f2 0x207a3acc2630f12)) (q (w 0x1d640b5817b16ae 0x2a5c4e2881d102e 0x38439f4759877e 0x1d6406080190ebb) (w 0x133426c87230e6a 0x1c8e152826300ae 0x1d66001825f111d 0x2cfc060875d0fad))) (q (q (w 0x98c391875904be 0x1c8e02b84cd0a0a 0x1aaa3acc12f0fe1 0x2b541d246ab8dea) (w 0x2eac076804d00c2 0x1d7644b88770552 0xe945c7804d170d 0x1bec29b8435073e)) (q (w 0x2a5c44b875d114a 0x2e3a3aec8770552 0x12843b0c35f18b2 0xd0425b871701ae) (w 0x225c3ae833f148e 0x13342828461152e 0xf3c00188770552 0x15c26a84b31c22)))))) (q (q (q (q (q (w 0x1f9225bc7231126 0xaa405f8bab1a92 0x1d741e084b68ebb 0x21dc02b84d91022) (w 0x22a21e0c7230006 0x141439183c104be 0x26e21e0c057099a 0x9240ec44b781c2)) (q (w 0x8f471a47238486 0x1ef409a84828ee3 0x12cc708851907da 0x1d0e3a1815a8a33) (w 0xe941cf802f0a31 0x68441b45198342 0x1dce054847d1bd2 0x198c6b9856f107d))) (q (q (w 0xaa43b9827b04b2 0x106c25080d5105e 0xc2308e11082a 0x15c26a80050966) (w 0xcba3b9c3c105c6 0xd0477e432f81b2 0xcbc006848304f6 0x1428783cf08c2)) (q (w 0x1fbc74c887c8eef 0x330c62c88dc8eff 0xd7c1b788e511be 0x3643fb84a11a1a) (w 0x2a423e800d152e 0x1ddc3bf82a908c2 0x12cc09784d505c6 0x1dfe0018505099a)))) (q (q (q (w 0x94357854f1429 0x120c13d827f0cbe 0x1dcc28787770efe 0x12cc23084d505c6) (w 0x1dce02b83c1000a 0x1aaa3c4c25f1091 0x223c37a8bb90632 0x97c474479f909e)) (q (w 0x62c3b8893a8f53 0x1c2c38e805504be 0x1ea4197839f074a 0x2bc3cf82a9152e) (w 0xfb424180a9016e 0x1e24287890507d2 0x141400184610ee6 0xf0400284b3099a))) (q (q (w 0x115c5ef418b80ae 0x1ddc09788170fce 0x1354171880b0efe 0x1dc6259850508c2) (w 0x62c3b8825f1051 0xf0402b84cd0a0a 0x173e00185ce8317 0x15bc06a8d73107d)) (q (w 0x384420a841b0942 0x198c2e782a9025a 0x62c26b8a8904b2 0x15c2598461000a) (w 0x58c73d418b8782 0x173e287884a8783 0x1dc613189f11ae5 0x249c1b3853f1795))))) (q (q (q (q (w 0x23ac48d832f0ee2 0x1d4c0658a97077e 0xa942e78e131e36 0x224425984611156) (w 0x20ac26a88d50006 0x1dc60c5805709b2 0x1943b9c9f101e9 0x3164493477f91d6)) (q (w 0x128458f835f0f13 0xd045cb870d01ae 0x1184197839511aa 0xe8c0158ca48f3f) (w 0x105420881a10942 0xaa43bf87771c22 0x12cc230877105c6 0x135446a80031122))) (q (q (w 0x23aa3b8c18b00ae 0x2a40f58d29065e 0x1da3bbc8d508c2 0xed40258443043a) (w 0x14fc327891a80ef 0x12dc03b835f1796 0x3043ee802902f2 0x1e7c47580651a52)) (q (w 0x249c23084830672 0x98c15489f11ae6 0x1de42580031122 0x3a64241879f11d5) (w 0xc448846100ee 0x1e6470887770ea6 0x235425984cd0a0a 0x27c402b8dd509ae)))) (q (q (q (w 0x224415487711286 0x62c2e7818b0006 0x8760c589f080ef 0xfa41f685190efd) (w 0xaa446a84b31c26 0xfa41f68a9289af 0xaa446a89050efe 0x118410e84d7025a)) (q (w 0x1dc403b88ab0966 0x15c0c580031122 0x1a445f0893c843b 0xce423e833f049e) (w 0x14643978783172e 0x1dfc3d387ad072a 0xaa446a84cd1226 0x1284287841b0822))) (q (q (w 0x1dc455821d082a 0xc44887711286 0x93e23080570316 0x198c6068d73124d) (w 0x2e245448ca504b2 0x128406a824f05c2 0x22ac10e84150a1e 0x15c23082a900ee)) (q (w 0x62c46a80031122 0x1de05b839880af 0x1020c5ca8712d9 0x17bc4b5404193aa) (w 0x93e05f80f0843b 0x62e4a580d50315 0x1c5c2a682570ccd 0x120c13e827b1ad2))))))) (q (q (q (q (q (q (w 0x876379821c84af 0x135e00b80130031 0x76456b82691891 0x1e743008621110a) (w 0x87444189d51926 0x87642786f312fa 0x1204059812d0731 0xcc24083f108c2)) (q (w 0x2ce4a58461093a 0x35cc40b8367103d 0xfc669482630e6a 0x203c5a880cb05ed) (w 0xc1f882f793de 0x143e131873e87e3 0xfc406580c10032 0x35400189c705ee))) (q (q (w 0x118424e84d9099a 0x1f9217bc0b31296 0x34a45c78d7304d6 0x21dc4e3875d138a) (w 0x136417b881107e3 0x252c06a849d0166 0x2d42059c00308c2 0x3544f7826314c2)) (q (w 0x252c18a8003138e 0x20dc522883c85ef 0xbde02b82f68a33 0x150c2a6cb8f0939) (w 0x291c0b085f50ac6 0x21dc230847f0672 0x214c02088a90006 0x34a22e7c00310ee)))) (q (q (q (w 0x252c06a85cf062a 0xbdc0018877138e 0x251a17bc0570166 0x1bd406a8b3d1896) (w 0x213c447894b0d2a 0x5e43eb43158006 0xc543288b3e8b9f 0x252c06a89ef099a)) (q (w 0x271c02b80b305ee 0x173c778464f8006 0x1bd4569899a8b9f 0x27bc32780c10b9e) (w 0x271c18a894b01aa 0x2cc17b84cd0006 0x1de409e40b380ae 0x4f6268846106c2))) (q (q (w 0x204409e8be9112d 0x14230849d07e2 0x35c00189c710ee 0x252c06a883101b2) (w 0x2ce02b82f70166 0x77a17bc02503bd 0x943bc86af0a9e 0x9fc241865f04ba)) (q (w 0x77e499846104f6 0x120413e825705ed 0x18046c142578906 0x1bd4735896a85ef) (w 0x3164492431589f2 0x9ac6b943f196ee 0x8c611886aa8b9f 0xd843bc8f1b08fd))))) (q (q (q (q (w 0x27e43f7464f88c2 0xaa469c465190fa 0x4bc3288de90fee 0x193c05480d50732) (w 0x77c05780b70e1a 0x1400182e31266 0x2b1444241df8066 0x19443b18367056a)) (q (w 0x18f411e822b0466 0x39ac4458c930c02 0x13e44b5821d0ba2 0x213c447880f0dea) (w 0x193e0978806856b 0xd9c1358d73103d 0x193c18a88170032 0x27bc02080ed00c2))) (q (q (w 0xad46f482a9138a 0x77c06a80030732 0x2dc38980b50152 0xad600280af0066) (w 0x1272118c4f90461 0x15c4a58461056a 0x4c15c42b58166 0x21f42918aef0573)) (q (w 0x185a348c6f50d52 0x1c2c31d86410fa6 0x1a441b38341072e 0x174477d89050962) (w 0x1410e896b1116 0xfb4266803301aa 0x1bd415a84830902 0x12740ef8003111e)))) (q (q (q (w 0x2cc02b894b08c2 0xc41780d7025a 0x371210ec0571296 0x35441b839780ca) (w 0xaa45f488e88c2f 0x147405f8be48d23 0x97c18a82fd03fa 0x96414d831712d6)) (q (w 0x1430b80d704ae 0xaa44f780410dea 0x118424084cd0d22 0x3541cb881701aa) (w 0x3294169899a84af 0x312a18ac4cd000a 0xaa414d89ef1676 0x4dc33382590d2a))) (q (q (w 0x1bd418a80d70e26 0xd0448284b507e2 0xe541b38361067e 0xd7c06a800504ae) (w 0x12041f684cd0066 0x237a09bc4610906 0x1e641b682a91ae6 0x1de4012870d072e)) (q (w 0x134412c825d04fe 0x87409b8a8905c2 0x77c01980d5000a 0xfb402b894b093a) (w 0x118415a84830902 0x2fa447540b38166 0xd9c3c48b96826f 0x35ca10ec35f072a)))))) (q (q (q (q (q (w 0x3544a5425784c6 0x249c2e787dc856b 0x34a447589c506ce 0xc44880a90552) (w 0x2cc24e894b01aa 0x2ab218ac05708c2 0x16741cbcd730ce2 0x2244154813687e3)) (q (w 0x15c4a580d50006 0xc54241821d0166 0x15c0598891093a 0x2ab202bc00308c2) (w 0xa62059c7e30b3a 0xb440ec413782f6 0xc5606e8834843b 0x20ba30bc3411d05))) (q (q (w 0xc02b86918a22 0x1cbe5ad882e8d53 0x1cd636489c71669 0x35439a80cb0bd9) (w 0x15c00186a91296 0x199c04882608d53 0x28546048a330a92 0x1e54343802308fa)) (q (w 0xcdc05987c484c3 0x15261df883c8167 0x178439ac60b0da5 0x2154519833f1dce) (w 0x118423e82611c62 0x1a1c76987950f9e 0x1c0488c0284c3 0x842e583728e7f)))) (q (q (q (w 0x64c39f80b90002 0x95a0c9c2af077e 0x2c7c4e2883f062a 0x1a1c15784a10326) (w 0x14286876b0f16 0x2e20c9c5110a0e 0x64c04680db0002 0x1184130847f09b2)) (q (w 0x143428385110d52 0x1ce439686871da6 0x64e02b80051d8e 0x1724130c33f0a91) (w 0x64c2a4c483055e 0x1aa402b851108c2 0xabc4fd83a48327 0x1cb475e856a8e5b))) (q (q (w 0x14001890507d2 0x128401583a08ad7 0x95c41f472d86d2 0xd7c1b780b301ba) (w 0x20da059c029055e 0x2cc25080d51a52 0x7ac39680b3855e 0x1444230847d0ad6)) (q (w 0x1aa402b850d0a0e 0x2c220f5c193000a 0x144436484991d7a 0x9820c9c19300ae) (w 0x7ac23f86a90a22 0xf3a130c46100ae 0xefc05987170d26 0x2b4130800508c2))))) (q (q (q (q (w 0x7ac23f80230326 0x1434283851108c2 0x11842a486a900ae 0x2b635480570a22) (w 0x6ba059caaf1015 0x12dc0bc8a130422 0x20d40b183c100ba 0xabc424882d107a)) (q (w 0x120c19f81938182 0x20d20f5c4610152 0xabc41b82619b66 0x30405981eb096f) (w 0x144405680a90196 0xe92056c6a900ae 0x36e44a541eb87d2 0x152635482af015a))) (q (q (w 0xc3c06b813d1df1 0x2cc0c9456b96b6 0x2a4241833f0196 0xcc195856b08c2) (w 0x120c1f6894b093a 0x15c054896d08c2 0x2ce35480ad0a92 0x2d6c187812d1df1)) (q (w 0x118424e832b096e 0x25b424183ed00ae 0x2cc2a480a90182 0x2b623080ad0d52) (w 0x2ce046847d141d 0x15a4333809505dd 0x2cc4b684cf1d36 0x2bcc769830d082e)))) (q (q (q (w 0xcac61186871292 0x252c230849d0066 0x1a34482409580ae 0x15a059c36d156a) (w 0x393a0c9c0ad079a 0x1b52177cc5915ba 0xa7c2aa83050cb6 0x39f40bd889d0042)) (q (w 0xe5409e8b8f0ec2 0x35405688771126 0x23423f849d0066 0x64c4a584610906) (w 0x4f600189c700ae 0x271c09e8d29112d 0x2a406a800310ee 0x64c230894b0906))) (q (q (w 0x1d84523413d815a 0x62e23e818a896f 0x2d1c1ae84351c5d 0x16fc4528b95076a) (w 0xfc444f80651126 0xdb40c5896d07da 0x3544e383f1113e 0x25419c894b06be)) (q (w 0x118424e84b7072a 0x2b4001887700ae 0x211204ac193027a 0x6bc2cb82251c6a) (w 0x20f460d8147036a 0x13441f817b18b2 0x128458f83a506be 0x3403b8ec707d2)))))))) (q (q (q (q (w 0x1cb424180b5026a 0x141c288809508c2 0x11fc00282a900ae 0xaa42e4400d88c2) (w 0x118424180a9015b 0x3602b800d0a22 0x4f63698e7f0649 0x20ba0c5c7011739)) (q (w 0x15c2888003001a 0x1abc0f2815a801b 0x11020c9c2e304fe 0x4c436783a30c7a) (w 0x77425083250056 0x56c30b877903ca 0xb84544827f04ba 0x11f404a800308c2))) (q (q (w 0xf3c3a6876b0f46 0x15c286850707da 0x241419f83410652 0xd7c62c883e8057) (w 0x64a0adc4a1163e 0x2540018341067e 0x20d20c9c0570d0e 0x2b45f48db30132)) (q (w 0xaa42888193106e 0xfb41e7874d08fa 0xca402b850d0a0e 0xfb4286802a815b) (w 0x15c05683290a0e 0x64e5f983248057 0x28547678ee71c7a 0x9fc32f825b004a)))) (q (q (q (w 0x241401582e11512 0x11f41f68795015a 0x15c2868507012a 0x15a015c00d0652) (w 0x56a056c09513fa 0x28ac29b415b81aa 0xe8c3f48435087a 0x1de41e1804d00c2)) (q (w 0x25b405780b51402 0x56c4248329012a 0x2a454b8519106e 0x118401580ad12da) (w 0x15c28385110a0a 0xb72006c2a9001a 0x1abc13f81e5004a 0x182c31e402b85c6))) (q (q (w 0x1444006882e815b 0x3c6a006c0570006 0x11fc05780b70e1a 0x1d1c015415b8906) (w 0x56c343847d1e36 0x12740198af3082e 0x3912015c461000a 0x347c34780af016e)) (q (w 0x82c015896f0902 0x252c24e8af30066 0x11843438949000a 0x3404a80570006) (w 0x56e2cb83968057 0x11844a580d51b6d 0xeec2a9001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66526292647977),(2,67),(4,98967322140813),(5,8523332621290513662121),(6,544993835404157013),(9,119860593524871),(11,119860593524883),(12,85771705958428),(21,563016480989044821),(32,9408668234492650209430),(34,90713736257586),(43,567520080616415317),(45,564564738657337360201624461447),(55,18777597050402363529304283675741339692),(59,3136185199805092503558),(63,1148557009375502556),(71,1135026966690889852),(74,544993834867269684),(80,1035941177416278183),(86,572019282331172911),(89,1416266118938182985889381006985203326348967964),(98,846777897163399315),(126,9224371956933029240979),(135,8154397711225463095432),(136,67627347927078),(142,4501275802401721540631),(154,15089819494550180372486),(155,1040435979876712617),(156,572017632124526614),(157,218259904036963),(158,906210496653181138926179958844),(172,10773132750418941878276),(173,8892371083905927028886),(174,10773348927599370608644),(179,98967590600869),(180,7859218307238809895077),(182,1035947774888738918),(185,1324083581899038726),(186,1324114368627269638),(190,8560329705973458739335),(194,1035923583082487942),(197,1139543211775852751),(201,572024227046588463),(204,69827377856572),(207,16980582632),(208,52232104517700),(210,17114521813),(211,56631426015279),(212,117107921231941),(214,1328598175166021636),(220,132504641634473),(223,563000534983155748),(226,1806001728584532012),(230,463924642588205063),(233,454910297179234340),(235,119989023840511190087385094),(236,102266259734690),(238,6235544490748695715908),(239,309521583738490014785331437591),(241,6124886547604452458596),(245,418877101442629640),(252,8892402627796626940069),(257,1010197459362776192571587182654),(262,8043708269822869651508),(270,619027450555899340452879679642),(276,981897982156111924),(280,9408979015306088562845),(295,101165607075987),(297,1035941177416278159),(298,131953274978448),(299,1040432681140428950),(303,140204712902876),(304,110513267818526),(306,9261292448533922095272),(307,1026937826452086931),(313,101167217795220),(322,103366442524835),(324,1085493417432424617),(346,83019436843093),(348,981897982156013608),(349,76473007717346079250292900),(350,633902378469996396503853449364),(351,54168616924539339162553746534389137414),(358,124258908332187),(359,69827377741855),(363,10847149439983603220503),(372,238715522013962260),(375,9372026980363983503529),(376,851279847053607069),(379,131399223418897),(380,9445872508950931742893),(384,17614319690372888063741565640026431525),(393,490917101146767368),(394,10134536222),(398,900812843401150480),(403,9798991939),(407,391858252457172999),(408,108312768168070),(409,109412279795846),(410,116009349562502),(411,15234908294),(420,4685981958111746515017),(421,1040457421158686884),(422,11953940565911115702276),(427,116561924391109),(428,125358017413317),(429,125358554284229),(430,69826371084375),(440,12027664488512367419431),(441,12027736546106405347334),(442,12027736550504854511622),(444,8781695141208057831625),(450,103366241099924),(453,1035945575865450695),(454,963883583378350214),(455,1035941177416278150),(456,1035945575462789254),(457,1035945575865442438),(460,135120634614169604),(469,1139543212245614780),(471,12818284592),(472,140204713124024),(479,125906229469332),(480,125906699329705),(482,9408974517204690960591),(483,1819512527668027438),(485,32040297616812779986280454),(486,810717758291107892),(487,15053020595190753755202),(489,112710814679174),(491,62126568210473),(492,113810326306950),(494,756690507694317608),(495,120407396073606),(496,62128782958640),(497,119860593524899),(504,8523301094442914881686),(506,9445881521099398504638),(524,38387453479846891496267846),(526,136902688047273),(527,572019280922140745),(531,16711983305),(571,981902380739747986),(582,14765654111),(585,144296839210555928168030771995941166981159),(594,122608969900183),(604,52232909922324),(611,122608030015634),(613,1148538865957093530),(619,981897982155915292),(623,262471399174598936929398964252),(647,99517144940679),(672,138554573168781),(674,15436906723),(678,69520614136170277178589236),(694,2474716445765130410654687773966380),(716,140754200355017),(735,132504641650857),(741,56631627382820),(742,82473305383047),(743,1040432680334966931),(752,13429734148748914294828),(753,1153060609002643613),(754,13429788191944442740780),(758,11275567144),(765,5132068672287477190466748827205777),(766,1135039063399170220),(767,1135037413527748780),(776,15301640221),(777,4058770141607484596265),(778,13503584177088541343790),(779,2150158272886700121074969509773318),(785,77380144848956864486310063),(789,1080995317645164718),(790,1144046262788145326),(791,1144045712428351662),(806,454910297112125460),(807,138548129792031),(808,6198781630079207538704),(832,2292182188181463838263381710028846),(833,12684083248),(840,756674562762661928),(846,9408969982265559056532),(848,1144052860663316666),(851,4612240016713468903485),(853,9408979009255553384605),(857,9445818463005349118121),(861,9482765981703577469109),(862,139103052849180),(869,138548599734396),(870,1085497268072390852),(876,1157563659545428159),(888,981901280825409620),(899,1751936540138848260),(900,589329282504707858800415850583),(901,1769950938648330244),(902,1787965337157812228),(903,8855464086055177527368),(904,1751958533056086060),(905,1823994134176776196),(906,3318039),(907,1842008532686258180),(908,7748447747163028619411),(909,9335119980314882277541),(911,1040457421158785193),(912,92369446043679),(913,1085469776657326242),(915,3252501),(916,631407153032647602318920097940),(917,3318037),(918,391858252457476103),(919,756674564775927848),(921,9335097462319832539309),(922,572024230469156911),(923,1134989028035821620),(924,3350807),(925,3318043),(928,3350817),(929,14315123785353289572356),(930,3219749),(932,3285285),(934,3350821),(935,7584178217),(937,3252519),(938,3285287),(940,98965710602271),(941,1769972931565568044),(943,1783483730447679532),(945,1819512527466643500),(946,1842030525603495980),(948,14352044320389790793794),(949,14499618272979467206722),(950,14794766178158820032578),(951,140199880654998),(953,139650325872766),(954,14757962747159198941214),(957,37936372719621),(959,1144015471764291656),(960,3252549),(962,3318085),(966,3252551),(967,3285319),(968,3318087),(970,14942340130748496445506),(971,92368775725096),(972,14610298737421724516418),(973,136901949825159),(976,277330608654923736974124138512),(978,99515802632276),(981,77380587593330982452273328),(983,3318109),(984,1148550411634647206),(986,105015844151461),(989,69824827088918),(992,9798991979),(993,125354124558436),(994,109960961769544),(996,116558031536212),(998,1040453574143000726),(1002,14610325770565971460142),(1003,138548264091772),(1006,139647775719550),(1007,131951194325104),(1008,117657543163990),(1009,126453636186214),(1010,98965845491764),(1013,1031442526463664276),(1014,80274013601808),(1017,954849442665644116),(1018,9445872508950864896200),(1024,34088081924117),(1033,1144046262788145329),(1034,113811198795911),(1049,140204712902846),(1050,9798991902),(1062,140203907580111),(1064,1153060607123661005),(1067,54429382639636),(1069,486444288650321940),(1075,1085494517279801540),(1077,21763099804354644795244548),(1078,15053034108739421585474),(1085,69218862391226615509000252),(1092,454917444139106381),(1098,486444289657053225),(1105,62125158727688),(1111,454900949786730532),(1113,454900949786730537),(1115,132506654941319),(1116,55531042119757),(1117,1139527814585942150),(1119,138548934582325),(1122,2150098844208105591415719610859524),(1123,2150098844208105591415721020260358),(1125,125358621237416),(1127,136349240836216),(1129,8412544059460740776084),(1131,1117012568181407864),(1137,9335137968324038860948),(1146,572025878461669447),(1154,307041169708493860410606764060),(1161,1567320846287626268),(1173,1801498680323637266),(1175,1062975421309026341),(1177,68725584339004),(1179,68727664844845),(1186,463922444504809545),(1187,104465954152598),(1188,69827377741886),(1189,51682885672982),(1190,779213455781740692),(1191,563009333223923780),(1192,4612194980716322824228),(1193,69825297276990),(1194,13221773463),(1195,108313439240333),(1196,1148536116574019782),(1197,463922444504735766),(1198,1071984270166614182),(1199,572024230469492798),(1200,1153061708313116883),(1201,16644235384),(1202,8117549263472565567628),(1203,51682885394454),(1204,9445872506202152935572),(1205,1153061709319864540),(1206,50583374045204),(1207,69827377725500),(1208,118211393167510),(1209,1157564204535644212),(1210,8744711522236567945300),(1211,60480052568134),(1212,120960574963893),(1213,1153058407294894249),(1214,9445881522748665929948),(1215,12950091770787864870978),(1216,1153054010657964233),(1218,101712879058984),(1221,1040449725517078678),(1222,1139548160517701693),(1223,968384434159239314),(1224,117112082899145),(1225,9408979020803646857378),(1226,88255311515560969450618884),(1227,125908511432839),(1228,1148536115969572999),(1229,140204712886460),(1230,2435105338364073656324),(1231,136905372541112),(1232,81919253839900),(1233,990909029768831124),(1234,140753663393993),(1235,9445872508951536042172),(1236,1143996227424780340),(1237,1080945831702069300),(1238,262470492037476332793191841836),(1240,4685936917166730846270),(1241,454892702644117542),(1243,120960709206164),(1245,10847144905045612494854),(1246,55529901023268),(1247,1153060607526084765),(1249,1139527817807241364),(1250,11342610567),(1251,12415565864),(1253,12416016424),(1254,9445872508950931939516),(1255,9445872508949925167261),(1256,69822882570179958338240662),(1257,1139511872942481556),(1258,140200551743650),(1259,1044936279962443912),(1260,1153060607592603709),(1261,69825297342526),(1262,77380587593335931865440464),(1263,116010826121366),(1264,139102919516314),(1265,46733808001044),(1266,140754468602013),(1268,1144045712428294318),(1269,140751448629445),(1270,1071984270167023791),(1272,17046888574),(1273,959379434061930644),(1274,14362001437),(1275,14362574934),(1276,110510986133649),(1278,69827377725493),(1279,454896551270432809),(1281,8560320698775009566884),(1282,45633759518740),(1283,13540387581146570522690),(1284,2271904730338006202848682145497134),(1285,1153061709319880926),(1286,262468981064678267941168398340),(1288,76171182117838041390874820),(1289,1139514621721690274),(1290,2150183033198643116711202311913476),(1291,4612194984565687156772),(1292,101167217803412),(1293,9335097462319832735940),(1294,9335097462319832735908),(1296,1139514621251829917),(1297,13825794191),(1298,454917442998018089),(1299,59380406575172),(1300,68726255394893),(1302,137454121795771),(1303,124259512541371),(1305,69827377856604),(1306,76472306650989940092059782),(1307,414377900465627165),(1308,9445818464106941382829),(1309,633901471333153050184327495884),(1310,1148555905367113890),(1311,62125158744072),(1312,68727664943149),(1313,563017031214342189),(1314,454914145604223049),(1315,8412616116498780954676),(1316,563017029335531597),(1317,69823804956923239918264470),(1318,55531914371117),(1319,1031425481885720733),(1320,136901345706132),(1321,67623992074260),(1322,67627213692996),(1323,68725651431484),(1324,563000536661000252),(1325,454910296977907782),(1326,508962286787174438),(1327,382843355278901268),(1328,828761849185280148),(1329,136901815607460),(1330,136901949825174),(1331,9335097462319832473764),(1332,108307600261140),(1333,69825297104947),(1334,68723436593188),(1335,117656267702335),(1336,98964569841716),(1337,1153061709319880894),(1338,109959686193215),(1339,116556756058175),(1340,68727664902197),(1341,7674638263315883761806),(1342,68725651243059),(1343,563000534983155732),(1344,137454121820307),(1345,12080021533),(1346,2040040),(1348,46732801359901),(1349,69827176357919),(1350,563017031214735452),(1351,68725584339012),(1352,122060220833942),(1354,1135011022027194523),(1355,110513268007060),(1356,83018967040070),(1357,77077802650515274904338492),(1358,92366560436254),(1359,131952670023710),(1360,16712007861),(1361,76169374120719644240347284),(1362,391858250309730311),(1363,572024230469419055),(1364,120960573808661),(1365,103915929796773),(1366,1044962122311188649),(1367,562997787881611284),(1368,562997787881807901),(1369,495452589698629654),(1370,572024230469492830),(1371,69826169790551),(1373,136905372795064),(1374,136905372786872),(1375,17047216301),(1376,1044962122512515238),(1377,1121523316177813639),(1378,9408915964908889538722),(1379,1135012122142802076),(1380,118211594543302),(1381,14698602694),(1382,14430027923),(1387,60480052568102),(1388,109413756452999),(1390,1144046262788087982),(1391,8117414164280978415764),(1392,314470321470415540720478142508),(1393,1085464276951482504),(1394,16711999689),(1395,8486470663287348805800),(1396,1044949476249731241),(1397,12349399175),(1398,67627347927110),(1399,140754468577481),(1400,3394583760616297144391),(1401,69827377872990),(1403,140753663410383),(1404,14429913251),(1405,140753663353039),(1406,140751448678557),(1407,140752388317341),(1408,140752186957981),(1409,563017031214735420),(1410,563012082606833700),(1413,70428452356703584194543766),(1414,572013783632502857),(1415,117111142907997),(1416,136904701681848),(1417,846777897163456669),(1418,508946894630821896),(1419,508946894631018513),(1420,8707854109071897624645),(1421,9445872513900143747260),(1422,8855473099851636269140),(1423,463918595878494230),(1424,1044962122310688903),(1425,117112082825397),(1426,1643872141999194156),(1427,140753394958541),(1428,120410953269398),(1429,140202162569366),(1430,8449626707038779580580),(1431,360328106927792145),(1432,1040432680938946695),(1433,463918596079820822),(1434,1144015472569794708),(1435,17181687889),(1436,131403989008559),(1438,101167217893526),(1440,4685981958109867147281),(1441,8560329696077853819015),(1442,140202162667670),(1444,572019282331623472),(1445,131951059410985),(1446,69827377668125),(1447,563012082606874641),(1448,9408668239440653861014),(1449,1085464276951466120),(1450,56631627399206),(1451,463926292795432998),(1452,1139540462862303355),(1453,69827377684511),(1454,9408668237791386419350),(1455,76169115852790163351765140),(1456,8338788611661828890771),(1457,68726255427661),(1458,139102516822164),(1459,8892375604550803497161),(1460,17181671519),(1461,1071984270167023814),(1462,69827377872958),(1463,77380661380303427791585442),(1464,1135017067729715261),(1465,1130533264211607716),(1466,77380587570812985120686244),(1467,9298185943824139460677),(1468,1130533264413204676),(1469,9445818464106941554893),(1470,140202699489415),(1471,9445872513899875238061),(1472,77380587633869427754893516),(1473,9445872508401713062036),(1474,1080968925809049744),(1475,9408924972108010037384),(1477,959359089606967336),(1479,8486403092793753395252),(1480,119989355976491107170304004),(1481,122407650373614628820762655),(1482,8855473082259450224692),(1483,9371972920119111884869),(1484,98966516506685),(1485,7785354754356472365202),(1487,1035946125218201747),(1488,959382732328419462),(1489,990909028157898886),(1490,8043748802220925706402),(1491,9408924972107674493094),(1492,11275526184),(1493,12080832564),(1494,69521167673662057521266836),(1495,4612194980714644938793),(1496,14315051745353585434628),(1497,563009333827960868),(1498,382843355748802580),(1499,2150190453584585897409895756611588),(1500,1153061709319749822),(1501,131399223705648),(1502,8389492795),(1503,138003139313814),(1504,1153061709117513823),(1505,7584178224),(1506,1071983720276877513),(1507,15234908167),(1508,307042076661112988414421516332),(1510,76473265944723366846775390),(1513,1153060607593251003),(1514,7933045790088750907454),(1515,7674777890300112208007),(1516,1139527817807634633),(1517,572019281996062790),(1518,1144034165945630846),(1520,130299712094288),(1521,69825297080351),(1523,563012082607079492),(1524,110513268007062),(1525,16912310332),(1526,572025879736918076),(1527,8389484636),(1528,68725651243067),(1529,69827176046639),(1531,307042983687519092713074475052),(1532,307042983687519092713074475057),(1533,77380661294714143345311906),(1534,25390246441303524251942918),(1535,1148557009375576286),(1536,7181475876),(1538,68726255132717),(1539,68725181653069),(1540,8389361723),(1541,923346238124040346),(1542,56631425687559),(1544,59380540940324),(1546,463924644064911433),(1547,77380661380308928101482672),(1548,59380540940356),(1549,55531578957860),(1551,307042983687456031321362907180),(1553,8523595835),(1554,68726724984891),(1555,490936345016475718),(1556,9408924972110828986569),(1557,9372085538152712339582),(1559,1153060609606778989),(1560,463926291520200745),(1561,37782953708079925550268453),(1562,563009333827764284),(1563,4501446957881608257557),(1564,1026940575633997924),(1565,8117535783463230546077),(1566,105011884277854),(1567,108312969494662),(1568,118207567093831),(1569,7181475908),(1570,69826370846779),(1571,1153061709319905487),(1573,77380587633858430155210914),(1574,125352849211455),(1576,2271899778577775274351287710793772),(1577,1819512527466668073),(1578,1085495069049110703),(1579,981902380337037398),(1580,127008962560169),(1581,2576128491365168170659189658861612),(1582,50583642480708),(1583,76473265944715673285705885),(1584,131400163344478),(1585,1026937827123331220),(1586,5192923286723219292046818753814569),(1588,9187505472788638302376),(1590,9408965499558397796542),(1592,1080983771162443888),(1593,66498779337645340180627590),(1595,70126110207823587592184006),(1596,1080995317645164735),(1597,77380661434356521609445582),(1598,1144052860663341242),(1599,122060220735623),(1600,1044936280432255111),(1601,119860794826887),(1602,8117490733720443977873),(1603,563005485335814217),(1604,22542404427784),(1605,130307430351045),(1606,16643981341),(1607,56631426162767),(1608,14462814868921438027822),(1609,9445881522748464136354),(1610,1044949476249747601),(1611,140202431144134),(1613,1076488417469587590),(1614,896305396423237766),(1615,7859258840736578420887),(1616,981902380739747991),(1618,1886474563802689492889026859032582),(1620,104465952989207),(1621,846776247694729373),(1622,140752388219081),(1623,572019282331623504),(1624,572025879736934494),(1625,16980582584),(1626,17114800312),(1627,563012083211083824),(1628,463926292795170823),(1630,139102516707476),(1631,9445872513900143747292),(1632,5192923331761425261500518847054021),(1633,563012082606833717),(1634,454910296508121096),(1635,16107003945),(1636,8486470663288422318217),(1637,101167016345735),(1638,563012082607030325),(1639,14899929298),(1640,118210789048486),(1641,950370033166598281),(1642,1035950523265114246),(1643,633901773527669423098173825172),(1644,508963389319012425),(1645,572019281996005438),(1646,12349243527),(1647,1148536114426249385),(1648,172882219891445379294602827415091591757868),(1649,8892375604550803300525),(1650,756691059061342248),(1651,1062977070912282788),(1652,118211795796103),(1653,8486358059002610696360),(1654,572019281391935567),(1655,120960574963781),(1656,120960709206212),(1658,454917444139032612),(1659,463926292661215268),(1660,1031445275242807497),(1661,9445818463007429697712),(1663,486444290798026772),(1664,140753663410377),(1665,563012082606710825),(1666,8449631216137508806790),(1668,2150190453584401461496005454520324),(1669,8560320690527531335848),(1670,1148550411030593681),(1672,9408884439714182586569),(1673,9445881521099398504670),(1674,14899970129),(1675,1085495067035598984),(1676,120960709157065),(1680,14899929286),(1683,8523726907),(1684,905324691513852052),(1685,9408879933364501004454),(1686,1031441426750709908),(1688,9335178530960543547549),(1689,9445872513900143673549),(1690,140752388219025),(1691,118211594543254),(1693,1148557009912316094),(1694,140754200436967),(1695,117111747281044),(1696,122060220809351),(1698,122060220784775),(1699,122060220833927),(1700,101166412382343),(1701,16712081640),(1702,4685981953163004616783),(1703,563005483322351657),(1704,77380587629359780276641940),(1705,77380661420845722727334094),(1706,8707903660214080676041),(1707,29140413816852),(1708,1139528917520589001),(1709,139102516822173),(1710,139102651064477),(1711,131957436235919),(1712,138003609215111),(1714,140754468577468),(1715,122060556312777),(1716,454892702778163205),(1717,1031445275242733716),(1718,1031445275242733749),(1719,120960574455955),(1720,14430101639),(1721,1040432680939102358),(1722,125908377215123),(1723,110513267851399),(1725,138551150149807),(1726,117112082899140),(1727,1116993874000232568),(1728,140204713033950),(1729,62129789542417),(1730,122060489285767),(1731,140754200363177),(1732,136904701313193),(1733,17114800309),(1734,17181909161),(1735,62129789599785),(1736,68726725247029),(1737,68723033915428),(1738,127008023060627),(1739,18279035132505849540092631231546671108),(1740,14430126278),(1741,120960709206173),(1742,8892253978219175354504),(1743,114903864623112),(1744,1062977070777794597),(1745,9150634525732254580777),(1746,122060489285782),(1747,110510986133639),(1748,959367887847833764),(1749,120960709206197),(1750,97867676172351),(1751,91812442480648),(1752,139102516822212),(1753,13490389127),(1754,109413756223623),(1755,828744800513179716),(1757,121504558719036),(1758,527425932573054203882028130429),(1759,140204713017564),(1760,140204713017557),(1761,76473782453557429774450736),(1762,11342626952),(1763,14429913236),(1764,118209849139335),(1765,118209849245831),(1766,17114521798),(1767,130306356609221),(1768,1004372544080191591),(1769,140204444549304),(1771,574474002033391393989526339718),(1772,17181909173),(1773,109411541114962),(1775,495452590436966473),(1776,495452590638293065),(1777,2097401),(1778,2072825),(1779,1130524467044843668),(1781,17181671631),(1782,1416241614287347687134003805873288013120970758),(1783,140754602918103),(1784,168797668292200872429664898447055129903108),(1785,9445872508950931800237),(1786,9445872508951737245872),(1787,140753663410321),(1788,139102651064468),(1789,140753663393997),(1790,140754468872397),(1791,9445818460806795092077),(1792,1148557008368713906),(1793,1153061708514386065),(1794,77380587588826831726551188),(1795,1324083581899038729),(1797,1044936279962452103),(1798,954862087519248519),(1800,311992929939422357805041467422),(1802,999919528229519510),(1805,19949194611137382822494212),(1807,9408884439712303276198),(1808,631419243840446821342454792354),(1810,1139548160517439645),(1811,1148536116573946006),(1812,1153054010657841309),(1813,62127776063527),(1814,1153061707105034441),(1817,122060220457095),(1818,307043285808316058171913666588),(1819,18777495625973433720823837405930176548),(1820,127008291610825),(1821,252563344724350999821138575364),(1822,2576128491667288936085707345477676),(1823,1080990362929848399),(1824,1116979029250982008),(1825,16711753897),(1827,2089330845372795292462036887445508),(1828,1080924390957080656),(1829,16711999657),(1830,8781695141205238923414),(1831,130857387729065),(1832,8412679160296561352741),(1833,68726725238869),(1834,1319590975911280644),(1835,2028404386586195586886435954900998),(1837,32038674249289998237229062),(1838,16980025501),(1839,16711983273),(1840,262470492037476332790507159556),(1841,14899929235),(1842,454892702778335252),(1843,1153060608667254963),(1844,8781690621112601616550),(1845,1067474069576982676),(1846,12148138134),(1847,122060220301447),(1848,14899929301),(1849,572024230469533775),(1850,572004986935435337),(1851,12752191651),(1852,103915929854108),(1856,562996686692458525),(1858,572025879736934462),(1860,1148550411634647238),(1861,963883583378350217),(1862,62129655382033),(1863,391853304319385607),(1864,454892702644117512),(1865,1071984270166999175),(1866,17614197983535865760865219207527497748),(1867,8389484597),(1868,122060556279953),(1870,29139474292756),(1871,118209849475238),(1872,62129655382057),(1873,12349235336),(1874,454892702174257172),(1875,137454121795765),(1876,21104030036374498170841165133007650847),(1877,105010944245801),(1878,68726725271643),(1879,20771479616327491572077834781940203566),(1880,16912310325),(1881,3800484189480675614761),(1883,71335072983970160288530573),(1884,68726724976693),(1885,71335183677961894102401192),(1888,2150158270771006118243477641109550),(1889,19949416080169151068422148),(1890,14647012043646870560774),(1892,4612194981816908292169),(1893,14429913224),(1895,55528894341140),(1896,309517956776590750106926620691),(1897,563017029469773901),(1898,62126568210477),(1899,139104395952329),(1900,139102651064516),(1901,999917327125627030),(1902,454907547997511750),(1903,9482761497348356694231),(1904,2292174755704676234238832587186220),(1905,34088417624109),(1906,563017031214809165),(1907,1819524075560099884),(1908,4685981961960171290686),(1909,1044962122311188615),(1911,26391030702085),(1912,12148064406),(1915,7181320242),(1916,21104009714348093806178778924079104028),(1919,29140078370836),(1920,262474119626695511910847709250),(1923,572019281391763503),(1932,13429788191944442880044),(1933,119688268305299409180672066),(1938,17614360195765834698019496634926383108),(1939,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156101805503d5 0x267416f825d0ad9 0xc3c186868d194a 0xca42308ef91be2) (w 0xd04611803307da 0x32920f5c367067e 0xb76194812d05c2 0x1e5406d825d057d)) (q (w 0x3b9c1b687150f22 0x5ec5f482df11be 0xc14187829f194a 0xca416e8ef903d6) (w 0xcc06a82a907da 0x15c4a58461093a 0x774015800d012a 0x168c2f38b788057))) (q (q (w 0xcc16e41dd997e 0x118424e805703d6 0x7ae04a800d1296 0xfc215fc91306e5) (w 0x4a425f439793a2 0x37b430b82030cbe 0x2bc23f833b1cea 0x120424e8033026a)) (q (w 0x4bc18e412988c2 0xcc03b812901da 0x252c06a8d29093a 0xaa4002800d00ae) (w 0xac23084810152 0x1c7402a402b812a 0x1dc385830f025e 0x120c05780b7026a)))) (q (q (q (w 0x25402b81df03d6 0x118424e803310f2 0x34001802b1296 0x7ae097865080ab) (w 0x35424180a900ee 0x1e443d782be8407 0xb7c4458ee70166 0x3be41878ca51dae)) (q (w 0x223c10183ed05ba 0x21e404a805703be 0x252c230849d0066 0x15443e84cd001a) (w 0x7aa02ac02b0006 0x120405480770252 0x21e404a805700aa 0x118424e803301aa))) (q (q (w 0x34001802b1296 0xae1f4839e801b 0x1b4c48e8305026d 0x17142e185c71bbe) (w 0x15441a38ec280ab 0xf043e089110116 0x171c2e086af05a6 0x228446085c50386)) (q (w 0x244462c891c80af 0x1284600835f06de 0x171c55b86d080ef 0x247204ac00d0b86) (w 0x170c0b5817b0ae2 0xcfc2a841298b8a 0x377c48e8c591222 0x221c2e285c30b82))))) (q (q (q (q (w 0xdca09bc003001a 0x1d543c781730ae2 0x38402b89308387 0x2444b684cd04be) (w 0xd7c09b81c31256 0x4a414e80d50942 0xf242e384610cce 0x221c2e285c30382)) (q (w 0x98c04a89350006 0x141400688a1054a 0x56406a807680af 0x24ac0948749053a) (w 0x118402b80070002 0x98c0018887037a 0x15e00688a1054a 0x252c06a81290539))) (q (q (w 0x1de001800d110e 0x228413182a500ae 0x30044884057801a 0x238204ac14702c6) (w 0x97c54b893500aa 0x24c405480b50d7a 0x96400188871d2e 0x15c2e285c70cce)) (q (w 0x156282800d08c2 0x96409b8ddb0539 0x11842e386670252 0x3400188870b8a) (w 0x24d437a85308253 0x210431d8511086a 0x170c2e081b91252 0x133419c88870a0a)))) (q (q (q (w 0x24c402a896d0906 0x118402b80031d2e 0x1dc006812911c2 0x11842e3866704b2) (w 0x344e5800d0b8a 0x98c5af40038006 0x21c202ac19b001b 0x15e09f885314a2)) (q (w 0x160a03bcdd70b09 0x2af4422412995ba 0x20dc5998951107e 0x10740a3883d01aa) (w 0x20c452883bf166a 0x144409bc6c9108e 0x21220acc0030152 0x14440ac88471bca))) (q (q (w 0xbc41c241598006 0x2504394829902ee 0x14f45f3416384c6 0x166c55e8583127a) (w 0x246c4758b33124e 0xa6406a8319172e 0xbc40bb8b3d1672 0xefc0b18287083a)) (q (w 0x227a0dec00304c6 0x3546e9859b163e 0x1be44bd889708c2 0x22ac0788003114e) (w 0x6f60018057037a 0x29844a186f917f5 0x58e13189d302c6 0x1a5427c83191895)))))) (q (q (q (q (q (w 0x22ac4548d3b0dea 0x15c0de8163114e 0x2d5a0b1c5050006 0xa74473892302d6) (w 0x245c4b18d2904ae 0x6f61df82630006 0x28c3ee41c18152 0xb1c2a28dd30cea)) (q (w 0x29943cd817b0336 0xefc551800d0606 0x29441318a61050e 0x2a40e08de5001b) (w 0x2a44f88b348337 0xc65a88a68383 0x58c0cd81c39156 0x4da0acc0a902b2))) (q (q (w 0x37943eb413796b6 0x2cd20b1c0e101ba 0x1b240ac80a9056a 0x2a400181368337) (w 0x361c2cd854c826f 0x4dc454841d0dfe 0x66c453815908c2 0x87c56e41378006)) (q (w 0xfc46b98e69053e 0xc644f8415982f6 0xbc40bb8b3d0532 0x2d420cdc263050e) (w 0xaf20efc94112c6 0x77c00681c10dfe 0x98c054800314c2 0x3c2006c0a90336)))) (q (q (q (w 0x4dc00680a91756 0x3600180a900ae 0x29446f280551541 0x4de288884680ab) (w 0x6f20cdc3ed1209 0x2fa447341bd8196 0x209c0018c8c8383 0x1f720dec1bd0006)) (q (w 0xc64365883516b6 0x2cf414c80dd01c2 0x32ac02b82f102ee 0xc13180cb1cba) (w 0x1560de805503bf 0x19f45a686ff011d 0x641ef83d307b2 0x6f402a809901c2))) (q (q (w 0xc6c73b405583be 0x1540e781d503d7 0x379404740558d92 0xf7c1e983d9169a) (w 0x5e459a80c10032 0x1b2402a829d0282 0x1560ef81bd04c6 0x1a7419b83350ce9)) (q (w 0x98c4f880dd01c2 0x1f5a02bc00300ae 0x3804101c019155e 0x98c3ee8337066a) (w 0x77c02a80570132 0xec41814057801a 0x7240ea8875050a 0x77c0de80e100ae))))) (q (q (q (q (w 0x284c551405780aa 0x5e41014285850e 0xa1450980c1053a 0x299459e829d0282) (w 0x2d843ee420384c6 0x57c2a2804103b2 0xa141018a630782 0x2cf414e814102f2)) (q (w 0x15402b825714ca 0x98c00681bd03be 0x15674581b6801b 0x3402bcb5b1061) (w 0x344538de51152 0x3600681c30006 0x229a0dec16114cd 0xc00682ab0546))) (q (q (w 0x70e30e8582801b 0x235a0efc4e711ad 0x2952101c44708a2 0xa162e98b03067e) (w 0x148c28e84f711ad 0xaf66468826856b 0x1c0415fc45b0a75 0xc763428a8a85bb)) (q (w 0x2c4a1b7c12d104d 0x1c0465f437385f6 0xec63018aec870b 0xefe2f385a30abd) (w 0x14a21e0c3ff06ad 0x16b455d43c387aa 0x20a409688488793 0xfc652a8a8c87d3)))) (q (q (q (w 0xa3225bc05d0fad 0x14c2178c0cb05e2 0xf441ea83fd0a52 0x211225fcb810d7e) (w 0x146641b836717b6 0x2b22a4ca1d06ad 0x373c2af454d97e6 0x176475745698ac2)) (q (w 0x15b62ef8e3c8ad7 0x166e27384f7002d 0x18f22e4c65b1c6d 0x211a30ec6410826) (w 0xc423465196b6 0x1a4e37c86788d1f 0x288234ec3571421 0x143424e46a9843e))) (q (q (w 0x18946c046bd86da 0x77e27b81de8d97 0x1c562f483510ac9 0x1c7628e852311ad) (w 0x836273859b0419 0x1ca627284f50451 0x1bec39fc6511281 0x10ac39180548e8f)) (q (w 0x35cc0ad826912ba 0xc3a3405582f6 0x64e186819282b7 0x239c032896301e9) (w 0xc00682e3050a 0xaa43a3c0031272 0xc49f891702b6 0x1d265ad884482b7))))))) (q (q (q (q (q (q (w 0x1d5649e8a8b1089 0x1d523aec22b0159 0x1d5600682e31606 0x1dfc4f8833f1b6d) (w 0x1be423087550d0e 0x2eec2c147558e06 0x1d5615987548ec3 0x1dc6054816301e1)) (q (w 0x1dde4a18a8b1091 0x1ddc32f877104f5 0x2fc25b4771801a 0x22fc0b180f501e2) (w 0xe4a25bc00d0ee2 0x1dc61db83bb0842 0x56c37c8755096d 0x20f225bc15b0566))) (q (q (w 0x246c3aac6871516 0x12dc48c86f90eef 0x4bc402415b82b6 0x1de606a8b1e896f) (w 0x158c08183d506ad 0x7bc0f886710232 0x5e40d7829d03e6 0x5840e580bf119e)) (q (w 0x209c1278d7e83e3 0xc4b141f3825a 0x7c60f880ec8eff 0x211a3c1c061096d) (w 0x7ce3bf800303e6 0x235a3c4c6250719 0xaa40f9478f8892 0x960128bb483e7)))) (q (q (q (w 0x56e0f98e5f02b5 0x5ac0bd8b571245 0x1e7656c83328f23 0x1e7e26a84cf1359) (w 0x1a3a3d3cb250bc1 0x1a3e001893f16b6 0x168c0a38cf7122d 0x233c0bc8c81035e)) (q (w 0x4b441380ed017e 0x1041248b871246 0x1ea6154800310e2 0xd5a3c8c0030f21) (w 0x17ac1448659089e 0xa740d18791122e 0x1ea402e88cf04d6 0x21c402084790492))) (q (q (w 0xe5400182a9108e 0x6bc3388b2c8347 0x233c1ab8179053a 0x3b40f880bf09ee) (w 0xaa423c812d104e 0x1e0c0b08395108e 0x21c40208747122e 0x68c00188470552)) (q (w 0xc3478941127e 0xaa43bf81c102b6 0x27ac0dc41798006 0x235a0d1c4550b7e) (w 0xacc1e441b98a3a 0x7c61558cb48383 0x3d475180e10f85 0x5e40ad8d8c8513))))) (q (q (q (q (w 0x5e60aa89ac82b7 0xaae283868d1569 0xa641348ac512b9 0x1a3e015847e8b7f) (w 0x906123824103b1 0x66e241819b0901 0x91e27284f511ad 0x211a3a3c123108d)) (q (w 0x2bbc473477f825e 0x1aae27c86aa8f07 0x209a3c8c30f19b5 0x1ea626684f9146e) (w 0x1ede27c8a89104d 0x56e0f986ff02b5 0x7ca3dcc43b1209 0x21ba0f9c15b1b1a))) (q (q (w 0x22521dfc13f077e 0x2ee23dec6c70ba2 0x1efe34a86e9085e 0x231a30bc3290c2d) (w 0x276442d47cb85d2 0x169433c482384fe 0x182c30485c89087 0x17265f186d70daa)) (q (w 0x1c6e2ae871b0ac1 0x215642e806513ad 0x1612460c21513d9 0x11543d541298252) (w 0x5c00987c48f57 0x23261a88a1a9187 0xde2468c5e30579 0x188464943798c36)))) (q (q (q (w 0x378a489ca2105fa 0x2344473491f8dfa 0x157a468cde50e02 0x25b2495cebb03da) (w 0x3acc493494b899a 0xc2457049519236 0x22ca4b6c6d50da2 0x13e44cd497b867e)) (q (w 0x1a6462a81d89307 0xb4c4bd49878cd2 0x13e4380833f0f7a 0x118432680b5104e) (w 0x25ee004811a8f7b 0x245c23087a9134d 0x12723d4c7010f7a 0x162c4918367026e))) (q (q (w 0x32fc4a086691d76 0x118427c82fd12fa 0x1c043de89170bce 0x3794453888d0f52) (w 0x162c673413791a2 0x2dd419c8bb492fb 0x32fc34c82ff03ea 0x1ef448b85e71296)) (q (w 0x2d43d482d30e02 0x223409b88a7104e 0x44a09bc8d11bca 0x189c510411383fa) (w 0x189c64941fd9926 0x7f617e81fc8f53 0x1ef635f8b271701 0x9ea468c713078d)))))) (q (q (q (q (q (w 0x140435f494b85a6 0x19a475d49898be6 0xc3446349af8d7e 0x26e61f58bc8936b) (w 0x32d2019c0330731 0xff45c049c1855a 0x1aac0e387a89393 0x20ac096884a8d57)) (q (w 0x27264e486be8f53 0x363a4e5c5d11d41 0x152438d49d19372 0x141c0cd4549827e) (w 0x12f407c49d38a1a 0x12f631389ec81f3 0x102a037c60500dd 0xd44280844d00d6))) (q (q (w 0x38b40dc444d8be6 0x239c27c85350f06 0x211c1b789410dea 0x6e429a436f9bca) (w 0x27660a4827893af 0xf0a4f3c2771e49 0x60c025805b00ea 0x18c0778e410702)) (q (w 0x201422b8e9912c6 0x1b2424c8479025e 0x13e402dc8470a8e 0x53c13f82e1104e) (w 0x229c446836f11ce 0x29a438d43c39bca 0xf0c48b858f0a86 0xf0e6f288e708c2)))) (q (q (q (w 0x2f6c1ae8d270925 0x26cc60885d70baa 0x8e4466892d029e 0x248c301888d114e) (w 0x4dc6f289390786 0x11844e949ef86de 0xd7427049d38d46 0xfb466d8ee70f5e)) (q (w 0xb7c4e984830902 0x180c351846105c2 0xfb4059849c89c3 0x11844e984830902) (w 0x53450a40b38d46 0xfb426886bd04fe 0x24b423084830902 0x27bc27080b3119a))) (q (q (w 0x233449683c31246 0x24e41b788a7111a 0x209a059c1371bca 0x255a02dc0b500b6) (w 0x3bc4bd806314ce 0x163c38d89630236 0xb4c02d89170a86 0x13e4054836f11ce)) (q (w 0x229c05980b5104e 0xc3c192405b9bca 0x16c270c8470787 0x24e41b7888d0472) (w 0x279a02dcde5026e 0x16c49184e10472 0xdbc05980b7015e 0x8e445388cd125a))))) (q (q (q (q (w 0x379444681371272 0xb844c1882680b7 0x37944a088a705a6 0x1bd443886aa8167) (w 0x1bac3df81b886df 0x1afc73c85f31896 0x1bd434a88711336 0x148c31289608373)) (q (w 0x13d412c88d70cea 0xdbc0dc87b709ca 0x193448b85430dea 0x1a54230805b114e) (w 0x25120dccde51282 0x248c2308b1f0e8e 0x6e66f2805b0372 0x29605284c908ed))) (q (q (w 0x66c1b7c68d1515 0x233449686a308c2 0x6e41708847083e 0x229c09b893900b6) (w 0x8e4270419b9bca 0x66c355c93909c3 0x379409b888d0372 0x28b405282d08337)) (q (w 0x13c0ca41b984d2 0x151c37a8e0485a3 0x1af605a88270152 0x291460d836f1209) (w 0x1a8c2308917108e 0x107c13b88cd125a 0x233a1b7c0b51272 0xcbc389474780b2)))) (q (q (q (w 0x17d40ec81ff078e 0xb3416984610d8a 0xc7423c8499014a 0x24b41b78543108e) (w 0x2bc05b8871119a 0x2a427c82d3022e 0x248a0ffc0b5104e 0x24b405981ff13ce)) (q (w 0x223402d8239119a 0x2bc05b81371272 0x2ce6f288a70336 0x1bbc4ae84a50541) (w 0x2754313817f1c3e 0x245c35e82fd1442 0x2d441388710b7a 0x3a2c07741ff8d2a))) (q (q (w 0x1bbc7108429094a 0x28844ea862702fe 0x260c34a82fd05ea 0x21c424c81ff0a86) (w 0x2d441380a9072a 0x229c02d819b1282 0x25120ffcde5026e 0x27545dc82f58a0a)) (q (w 0x118437a898305fa 0x248c05a882710e2 0x66c02d894103fe 0x223202dcde5114e) (w 0x16c09b80b30d56 0x3343f9405b9bca 0x4de2928e148167 0x1c520cdc2a304ad)))))))) (q (q (q (q (q (q (q (w 0xaa470541ff8b42 0xc7637a8c4684af 0x37d2197c6fb1c05 0x1c042f1436f8e02) (w 0xefe0a283be894b 0xde22f1c7010f55 0xcb450643798b2a 0x1af60f08c1e8d57)) (q (w 0x21aa38ac0051c35 0x144ce47ab800a 0x1ede1958e3a8f5f 0x28523dfc6f31225) (w 0x17042b543298652 0x1a062e086808ad7 0x152037c5c300dd 0xcac24940558b2e))) (q (q (w 0x1fce2088d4c8927 0x38da435cbc31c69 0xbb474048cd9802 0x24b619f8c649227) (w 0x39822ccc6ff0b31 0x267621d897b80a2 0x1e424e9c4470571 0x139425f49e78a22)) (q (w 0x19b415049ef8d2e 0x280602f83b893f7 0xe82506ce5d0579 0x3c24cec39f133a) (w 0x37ac4eb4a0f9c82 0x28562918cac93af 0x239c3c189d7048e 0x379450647838dea)))) (q (q (q (w 0x4444af405b80b6 0x1bf637e8d3c93af 0x14745be80170fc9 0x7cc02d4a0d8a46) (w 0xe9c1fc835680b7 0x286e555897c874f 0x10202dc00300b5 0x29c436b4a1f8552)) (q (w 0x28c609788089457 0x28de5098bd303b1 0x51443a86190b05 0x87c1774a518282) (w 0x298e03288e485df 0x20ba411c14f1045 0x55c4624a65861e 0x5d2533cecf04fe))) (q (q (w 0x1a5c5c04175805a 0x163c1a9871a94d3 0x286c1d54a878a86 0x11bc4e14a938bce) (w 0x63c13f49c3818e 0x1a545bf896a952f 0x2a86186873492d7 0x1eda4ddc14d1375)) (q (w 0x9744b384a1082a 0x2a1c40e47b78cca 0x5343894aa3902e 0x13d43784aaf878e) (w 0x163c5014ab789ca 0xd542b14ab98a86 0x182c5574ac58be6 0xc9432f86d704fa))))) (q (q (q (q (w 0x35c0908a8b0a22 0x1dd2557c23901b2 0x8440ec41c5838a 0x1dd621d863a8423) (w 0x206235ec6bd0aa5 0x38f2567c4f109f2 0x1cd42aa855307de 0x197c331827114d6)) (q (w 0xcdc1998aac84e3 0xbbe1778e4e955b 0x9fc13e825b04e1 0xf1e1e38a6684e3) (w 0xd741e785d50ee9 0x35a41a189bc8eeb 0x182c3ba49bd82ae 0x9740aa8717118a))) (q (q (w 0x23423bac27b04fe 0xc7c32f825d0e6a 0x127a13ec27f04fa 0x11a412e809701f2) (w 0x1dd438982e105aa 0x26f439d87bb083e 0x1e5421d8edc812f 0xa8207cc49b0a0e)) (q (w 0x1cd64ea849b84d2 0x1cee16983231b85 0xa623bac25b04f5 0x180418285890ce2) (w 0x128c09c895306be 0x318438448d1893e 0x30f4334866d0d0a 0x5c19847098d0a)))) (q (q (q (w 0x26f61aa83e30026 0x1272568c3591bcd 0x1f52195c32b065a 0x128c09c8b91082e) (w 0x105e28888d0865b 0x4e424f820b12a5 0x1eec41c4139865a 0x17ec0358ad0865b)) (q (w 0x273a3eac4ff0236 0xb1417f48d18f7e 0x4e4019849c858b 0xce002850708ce) (w 0x1438387250175 0x1c3406c8b908273 0x3841548d4885ff 0x273e288880a8e0f))) (q (q (w 0x14ec2e884351d41 0x1a346704ad18d7e 0xc7c21d86d512a6 0x26d41924ad38e76) (w 0x2b4c56aceff136b 0x8e477f89cf0e12 0xa40c18707101e 0x20ac00c8821104a)) (q (w 0x1eec41a49cf800a 0x35407089f115b7 0x9ec12c8d7315db 0xa43ee4aef8552) (w 0xc9410586cf0f96 0x20bc3a782391b1e 0x142828533086a 0xb8427880c30152)))))) (q (q (q (q (q (w 0x2a9c3ad474f825a 0x54c39888871122 0xda43d780db029a 0x4b43a78967093a) (w 0x96c332865f04fe 0xb84054827b04ba 0x2a406182e115de 0x1f2c32f819282a7)) (q (w 0x222c3ef802904f6 0x2bbc0a98929127a 0x1427889cf05c2 0x54e06680c30152) (w 0x9c20acc2a902b1 0x39940a782591b5a 0x5644078aa31dfe 0x209440b80e10306))) (q (q (w 0x1441580191042 0x53c54387c286d3 0x2a7a398c7970f8a 0xa841828325025a) (w 0x96439880e10306 0x1d3e170827f04f6 0x54c1b482e115de 0x54e05480c3019a)) (q (w 0xa7406a87bb1015 0x17321b4c17b0552 0x2c5c3f3801912aa 0x20344128369101e) (w 0x124423786731056 0x20d21b4c4970672 0xa743ee80d5082e 0x105e0bd82a9138a)))) (q (q (q (w 0x1f542e885590ec1 0xb4c4da45cd9a62 0x3bfc0a087ed0b9a 0x1e5c19a8239162e) (w 0x19ac1ca87c10fba 0x173619c846f0cde 0x10d44de842f0a65 0xfc1d285bd0b12)) (q (w 0x60c077804d1642 0x125c19c839501c2 0x4e40468ada8ec3 0x1f743cb82391dde) (w 0x16c39687610b9a 0xce4337845f000a 0x11b41b48673082e 0x13c424b849108de))) (q (q (w 0x4e43b087de8273 0x11bc3378673082e 0x4e6278849108da 0x332c1b4c12d1069) (w 0x8f43f745cd8552 0x1d841b4423d8472 0x19bc23785cd08da 0x13c424881390ce6)) (q (w 0xaa406e85ce8273 0x1a1416f8ad28b9f 0x14441878a8b064a 0x4e60a981388e5b) (w 0x2d942378673082d 0x12c21884d6882f 0xe041a781830b12 0x10c640b801900be))))) (q (q (q (q (w 0x1cc639888a30f2d 0x60c2c486291441 0x16f42ac89bd1c4a 0x446d38b21007e) (w 0x10c4077804d0e62 0x11bc337866b197a 0x22ea218cb6508da 0x10c443788e51b4e)) (q (w 0x2d94237841715da 0x2a7220bc1530272 0xa841828801025a 0x19cc1b4874f0306) (w 0x4b4422443188de 0x2bb42e684310ab3 0x105c5b2846f0ce6 0xc9209cc13902a6))) (q (q (w 0x2a0c4d04153931a 0x11bc3f2441780b6 0x1d8444b443196ca 0x10c466582a91b4e) (w 0x2d94339866f08da 0x2eac09c84f1082e 0x2afc5c241398272 0xcd41988db0882f)) (q (w 0x113c009801707c6 0x269429d8deb0fea 0x4e4218c70109e2 0xaa41cb80548273) (w 0x39d45528e6080ab 0x974011833d0066 0x27fc459827f0cca 0x9fa019c005029e)))) (q (q (q (w 0xe5e0a788b31552 0x214433583591b61 0x163429d84bf06b3 0x67c27886ff0b32) (w 0x1340cb419f8dfa 0x67c09c44bf81ea 0x3e456941398932 0x2a43ae83c7012e)) (q (w 0x1b1401489c50ba2 0x146b9866d0f92 0x16c16f82d311e6 0x25e20f85cf0552) (w 0x23ba07cc0d50659 0xa7c46c82ef012e 0x3e4154817b02b2 0x25e02d88f711fa))) (q (q (w 0x3bc054831f04e1 0x140a78197009a 0x1eea0acc23905be 0x140548839155e) (w 0xb84567809710fe 0x16c47988fd11ee 0x1fe417b8588833f 0x369c02c803f11b2)) (q (w 0x20e4288870884e3 0x9c43e4826b0cea 0x134052819502d6 0x8e424c80ef022e) (w 0x23bc2a1819f01f2 0x23f407c88f302b2 0x25c43f881905a6 0x16c47b82e1159e))))))) (q (q (q (q (q (q (w 0x2a44e287c8812f 0x173c6b9825904f6 0x29dc19241598552 0x25c0ac887f0472) (w 0x23f444c80f911ee 0x20e204bc05b0272 0x53c2a9865b1516 0x269c36388ef0ba2)) (q (w 0x16c16982e1159e 0xe643db41598e02 0x8c5458aa50066 0x22cc32f866504fe) (w 0xd5a019c9ff029e 0x157449584f50bc6 0x23bc2a1858b1526 0x21fc0ac803312ea))) (q (q (w 0x3e404b863100aa 0x23cc2b386a30932 0x4e447e889910be 0xb4c4ff403380b6) (w 0x9fc12e8bfc80ab 0x13a4236848e812f 0x5662f38a1a81f3 0x19d20cfc6730531)) (q (w 0x50c0a283e308da 0x77434b89bc84e3 0x10bc32a41dd997e 0x158a0c5c4450316) (w 0x147468942ef82ce 0x5441a1855485ef 0x1c8c31181d8865b 0x179c3348699037a)))) (q (q (q (w 0x36c20eec1dd0b46 0x356c16243c7866a 0x266c23684cb12f2 0xe1c2c442c589e2) (w 0x31c20c0c6290302 0x25ac16285999bd6 0xd644e445cd89e2 0x13c46a8435989e2)) (q (w 0x18a61f183348c47 0x304419e8a4d17ed 0x14fc0a78c3113fe 0x1b2e29186ca8dfb) (w 0x1bf217cc2f9146d 0x378433284670c1a 0x14c64446fd928a 0x3bc2378cd28e13))) (q (q (w 0x9140ec47318922 0x1d3e03183b4848b 0x25123b0c685185d 0x1f0655a87b78cba) (w 0x2d223fac20b0389 0xbba3b0cab50ec2 0x26bc33485bb06a6 0x159c5a485d10d7e)) (q (w 0x5c438b48018cee 0xba40c880ab0162 0xfac1e78bc90292 0x180c5a4835d0c7e) (w 0x1a8c3b0850d0157 0x5bc1ae88cc8163 0xbfa174c6030a7e 0x9fa17fcb9101ae))))) (q (q (q (q (w 0x22ca085c10b0212 0x25e0a789ff012e 0x228e302836d12ed 0x16ea466c0cd092d) (w 0x51c2b185650a86 0x19040cb83390ba2 0xe5411d8053165e 0x117c67783a092eb)) (q (w 0x23324c6c94506ce 0x23ac415835309fe 0x125c4aa80f289ff 0x209415480cd135f) (w 0xeea4dac86f14c6 0x27161a980650b52 0x273e2e18de11239 0x286e2e085c31c91))) (q (q (w 0x28de3b582091921 0x273e4e78de116ae 0xe8c1cf801f0699 0x298e33788c8869b) (w 0x280a53bcbe10ab9 0xfe42ae4a878b52 0x298c5ec4a9d87fa 0xedc21083930026)) (q (w 0xd4c03289c501f2 0x2a2c28887b694c7 0x1aec53081688f6f 0x98c15280cf1b52) (w 0x484093895a82d3 0xd6429d46bb864a 0x2e0a1acc43109e2 0xb1415c4a8b819e)))) (q (q (q (w 0x37044b585f31bd6 0x2da43e0496b89e2 0x13c4445896b1122 0x37042f985cc92d7) (w 0x2a7e3db88448b9b 0x2b422e6c5cd127a 0x21446154aa38d2a 0x13c46f5853b15a2)) (q (w 0x26e60ed89b8954f 0x20045a48d8f06ba 0x2a8c5538603083e 0x13c435185cd0472) (w 0x1736002896b0a8e 0x363c1ae850d1371 0x180c3b088011692 0x239411c8aa311d6))) (q (q (w 0x1a8c00285cd10fa 0xd64218854709e2 0x13c45518aa68b9b 0x11b46f589bc8ec3) (w 0x13c40678979197a 0x22421acc3590b9a 0x1736445888317b6 0x1b3c5fc8ee317ed)) (q (w 0x304419e8e3f0a0e 0x53c6188de10dfa 0xcf64528915127a 0x32f468480a91cc9) (w 0xcb460883390bae 0x297429f814f1862 0xcb6002891b1156 0xcb43db83491079)))))) (q (q (q (q (q (w 0x331c3518005067a 0xd6437a83670b9a 0x180c693432d8862 0x26cc0a788a305d2) (w 0x225c46e88eb0472 0xcb443e88ad11ca 0x232c1ac86f50862 0xcb6693849285d3)) (q (w 0x2d2431f83eb0ed5 0x396c0b982330ea2 0xc44af8309061a 0x2acc2ba835d0cb6) (w 0x224420f86031bbe 0xd9c43c88871116 0x10d424689448063 0x5ce6ef8d8f0cc2))) (q (q (w 0xce42ae866f1b61 0xcf6750839f0ba2 0x119c2348c0d12f5 0x25144ad898d0cc2) (w 0x10d421d85330a0a 0x13c40b98605067a 0x14663893d06ce 0x1bd40188a9f02e7)) (q (w 0x24c0868132867b 0x7a406d84dd011a 0x1ce43a087ad03ce 0x5c41e7876d1792) (w 0x15d41ae8d8f07d6 0x180c5a48d831566 0x1edc19e8239083e 0xc4663800502e6)))) (q (q (q (w 0x1bd402d86a306ce 0x1f40cb408d8a8e 0x2f243d181e5087e 0x363c1f587f30ed6) (w 0x180c11c835d1692 0x22b447288e111d6 0xba42a3808d10fa 0x16ec35183590dea)) (q (w 0x1d82046c6770862 0x207a049c9270dea 0xb4c17080a90faa 0x53c51288b310ae) (w 0x2a413e40db921e 0x1ffc06d8339197a 0x65c0298051009e 0x8e448e88bd029e))) (q (q (w 0x248446f890f0126 0x24c465889e8127 0x24e218808d110a 0x36e27886f51545) (w 0x13c444f872d107d 0x249c11c891d117a 0x221449088df01b6 0x45a06dc08d0862)) (q (w 0x1c412882fb102a 0x1642238083010e 0x2c5c5d187ff00ea 0xce41aa8733137a) (w 0x25e465e866f08da 0x19dc2dd80db019e 0x2484432888509e2 0x24c218808d11be))))) (q (q (q (q (w 0x1a5437a87bc80e3 0x279c417408789e2 0x10c444580871122 0x22441828cda811b) (w 0x12428286f50542 0xed4299853b008e 0x19cc19a8c8300be 0xd4c67c8d7501f2)) (q (w 0x10c4445884f011a 0x25a046c07109e2 0x30c41708c1107de 0x196c55a4093829e) (w 0x2ac31f850d191e 0x198c0d340978c06 0x245441189aa8157 0x280206dc0a900b6))) (q (q (w 0x2f6c3f2835f1906 0x2a2c4d480c313de 0x2a8c5c1805b0932 0x2e0c06d80a91046) (w 0x2c440e410d89e2 0x21c066889d1236 0x8e408689111516 0x16d42788b8301b6)) (q (w 0x1c404680050cee 0x233441240b18862 0x229461880930672 0x16c48a8cb91196) (w 0xe4a049c4f1072a 0xeec1db84431906 0x65c19c804d01f2 0xcb206dc14f1862)))) (q (q (q (w 0x2b5c1ae85d70baa 0x22ac5ca8b4917b6 0x36c0b48cc70472 0x1bd421880710932) (w 0x1cc206dc08d0472 0x207406688cd12aa 0x24444318239012e 0x28041bd8c38812f)) (q (w 0x32f42368c83069e 0x227406789791746 0x36c431891b012e 0x1405886f50126) (w 0x1c4278808d0d46 0x24e33b84310b6a 0x33e433584f115a1 0xd4c07c859909e2))) (q (q (w 0x1afc2f98431011a 0x13c40388cf90cd6 0xc8453540978126 0x14cc282827b15aa) (w 0x20940148c8305c2 0x26ac49e88cd0fbe 0x33e423783531252 0x2c60028d6b0152)) (q (w 0xc9413d80ab118d 0x13fc3ee82e10052 0x2ae77f8005072a 0x158c06dcaab0d89) (w 0x331c0558b490ba2 0x8e4054835304de 0x17cc06d8ac48157 0x320c1da837b0026))))))))) (q (q (q (q (q (q (q (q (w 0x3e46b687e500be 0x11bc337866b06a6 0x2c405584f119f2 0xd4c07c8d6b00b6) (w 0x33e4237866f0cd6 0x24c04b86f509e2 0x2360388431011a 0x320c500837b02d9)) (q (w 0x32f445d846d069e 0x227a049c86516ca 0x33440f8ea5019e 0xa82049c0930152) (w 0x24c4874097807a 0x221403886770b6a 0x20fa049c08d0862 0x233440f80ab825a))) (q (q (w 0x23404984f106a6 0x14144ad407180e2 0x1c1c4e187dc811b 0x21c425812d1056) (w 0x26d2043c43100e2 0x24e4f387b7025a 0x20b44d780c304c1 0x24c154851900ca)) (q (w 0x19414440b189e2 0x20f206dc2a911ba 0x245406d87c10a22 0x8cc5a440b18162) (w 0x10c4058808681b7 0x6b416b408780e2 0x13c40ee83848163 0x298a07cc631077e)))) (q (q (q (w 0x26f465e410d8b52 0x13c437a8deb058a 0xf1a0b4cdc10bea 0x30c00989bd07c6) (w 0x1bd40b48deb058a 0x37042fa85f309e2 0xaa4030877282d3 0x21c0b4884b1462)) (q (w 0x196c6ef417380e2 0x3e638080f883bb 0x180c5598ca90ae9 0xc141b382a9108a) (w 0x3546e241e7906e 0xce46d8845f163e 0x10d41d1839f009a 0xd9c4d885050a66))) (q (q (w 0x24c0f3883709e2 0x5cc24c810d09e2 0x21e038808701f2 0x207c38389c30fc5) (w 0x1c604380710156 0x1a5437a84310f79 0x21e03884f10272 0x5f2049c30d0649)) (q (w 0x21a07cc66f0b3a 0x3374198410d9196 0xabc1338cbd04e6 0x21c067810d010e) (w 0x22ec157827282e7 0x5cc0678b6501f2 0x21e0388087021a 0x3e6362855b0515))))) (q (q (q (q (w 0x21c03881690271 0xcc40c08a12821b 0x4e415282728273 0x11bc23689bd01f2) (w 0x25e465e866b0ce6 0x4342788543019e 0x1722038c08700e2 0x3944c5408793b6)) (q (w 0x43629084a681f3 0xce419f8c3b11e5 0xa4452741399886 0x208409c891103c6) (w 0xb9c47088a1099a 0x27546148a7917de 0x1bb4334893117d6 0x186437d8d131b02))) (q (q (w 0x171c43485c10c62 0x4e649a8521123a 0x25604a82a30361 0x1bd40de89d51771) (w 0x2544508a791262 0x21a42e085430b22 0x2560bd85210b8e 0x221c0b4c139198d)) (q (w 0x5ce481891d0336 0x19ea0b4c1691205 0x5f64ae829f0dba 0x2520c0c14f19e9) (w 0x5ec0f18bc3044a 0x24744888169110e 0x2a04ac903126a 0x23cc19f88e106fa)))) (q (q (q (w 0x286c49884351db2 0x171c2e0813914f2 0x221c6218339123a 0x2e04a890302d2) (w 0x2c45080e502e5 0x11ac253400b9206 0x15bc1af8dcc812b 0x24d400585c50b86)) (q (w 0xc3c420400b9206 0x4e62e185c70da6 0x2daa0b4c4731991 0x4e400541738c36) (w 0x4e650284808017 0xf44225862f03f1 0x2afc150419b838e 0x78e54188108363))) (q (q (w 0x24ea0f3c12d1051 0x4244b741e98e06 0x99e685848e84c3 0x178213ec0e50541) (w 0x198424e428987de 0x29e2151cc8f0822 0x1bd463d42c58d0e 0xcb6272853485d3)) (q (w 0x227219ec12d1071 0x19d21acca4719fe 0xa821aec143028a 0x16c44d43bf8092) (w 0x16c3e443c79132 0xcfc60c444b80e2 0x137628f8cac8927 0x5b41988ba510cd)))))) (q (q (q (q (q (w 0x13fe009801718e2 0x146662b805b0de1 0x156e2108013071d 0x5c1f183311db1) (w 0x166622886f10026 0xcb22e1c51f1a69 0xe0c2c045c58a36 0x39c19845c78c4a)) (q (w 0x148441945c981d2 0x1fc403188968b9b 0x3a2402487b08c5f 0x1afe4de8d7c8cf7) (w 0x2f5237ec2eb13b1 0x29a383c66b0d0a 0x1cb6239826b01ce 0x13340c68d9f0a65))) (q (q (w 0x1f72398c6b1064a 0x1ce630086190da6 0x17923a0c43d12e9 0x37622f2c7650fa2) (w 0xc3c74247618e06 0x1dce5ad88388edb 0x379447d8cb511fa 0x2bac3d247ad855a)) (q (w 0x23b40728b35053a 0x98c1568cb50f5a 0x340c725887e8f5b 0x379447d8b1111de) (w 0x1eb63d68899055a 0xab43d68abd11ed 0x1ef657581848f5b 0xc923eac7031bc5)))) (q (q (q (w 0x1db447e47f385c6 0x1eb447882ad196a 0x23ec41c87d511ee 0x2f04251476d9bca) (w 0x321c4d647ad9566 0x173c12b8aac9003 0x19bc497827e902b 0x17446b58cf90152)) (q (w 0xd4c35886af099a 0x604330864c9067 0x5040a285848303 0xf1a420c86106fa) (w 0x204242bc89b00e2 0x39c43e448a3825a 0x1b5c32d850519ea 0x160c3008a510e72))) (q (q (w 0x50413e8305066e 0x139c1f147398286 0x5140a085889177 0x73c15681ea919b) (w 0x1bdc33e41eb83aa 0x1b240f546f7855a 0x27043ee41eb90e2 0x54008887103d6)) (q (w 0x21c62f3897c83d7 0x4400a814f0e71 0x214c1528af88e73 0x1f0c3cb87391223) (w 0x16140e78add10e2 0x51422587e10b06 0x4400a813f0282 0x21c61548af88e73))))) (q (q (q (q (w 0x1ce21aec46b06b9 0x112c3f087c510e2 0x1ce6008801510e6 0x1f840a181c919bd) (w 0x24a600880150896 0x10d429086f50a71 0x1f8449487971b1e 0x21bc00880150896)) (q (w 0x160c30087390c32 0x1ce60a2814110e6 0x50c494c30504f9 0x13dc45d492f8282) (w 0x213c38f88629177 0x214c11c8a450672 0x244c1928a5714b2 0x133445d801905ce))) (q (q (w 0x218a38fc011002a 0xe9c52d85fd0aca 0x1c7c299843508a2 0x1a8c09f81c90a42) (w 0x2b74497838306be 0x360c3f68585039e 0x160c300886f10be 0x4400a8141028a)) (q (w 0x18044978b6d14a2 0x15960a081450b06 0x2db40d2c1a50fb9 0x160c300892f0aca) (w 0x443e281450282 0x15964328739002a 0x5140a0801100ed 0x20b203bc8650aca)))) (q (q (q (w 0x112c439856596b6 0xa2a38fc011002a 0xb8c17388531342 0x1ce609f814305a6) (w 0x127425081231059 0xd7c225887314ae 0x219400880150b12 0x1272497c141028a)) (q (w 0xaa498c4670966 0x3014770402b87da 0x16442cb87c310de 0x4400a8c53109e) (w 0xfb643488590f2a 0x18e62e986390699 0x18e43ef86fb0ca9 0x8941f68c250ba2))) (q (q (w 0x1e040018739064a 0x24c442c802b0f32 0x21943ee858906be 0x112c4398141028a) (w 0x18e643480150022 0x128a4b5c3071059 0x18e441a81270242 0x16241af8421125e)) (q (w 0x1ce443281450282 0x54008844b10e6 0x1f1438f840d0006 0x18e6008801500ee) (w 0x218431c838d0b11 0x4443281450282 0x1c7e1f984de8c73 0x1f241ae80e50e0d))))))) (q (q (q (q (q (q (w 0x1f240d28011002a 0x50c4948011002a 0x272c3cb41a58282 0x24be43185910ac6) (w 0x24ba28bc97f0a2d 0x10d41d3886f14b6 0x25d60968018925f 0x50c364831b04f9)) (q (w 0x18e40ea81cf0282 0x25ee2908d8092f3 0x14d429986fb125d 0x4400a85211176) (w 0xe0c1af8145027e 0x544ba8479119a 0x20b44bc87dd0022 0x1f144328639034a))) (q (q (w 0x69603b80150022 0x2db231cc4510a65 0x22ee0a081431252 0x213c2e9859110c5) (w 0x1f72494cd8f0c76 0x4400a88bb1b9a 0xc3c41a48bb8c02 0x4400a85050dae)) (q (w 0x1dc64d88751a42 0x24be00881a50c02 0x14e429a83fb07c5 0x189429086f50b8a) (w 0x326c45d8873125e 0x219403b81a50022 0xd5434d82709177 0x18f42e88563137a)))) (q (q (q (w 0x542c887970472 0x9c60a2813f0022 0x18f4612868907d9 0x9c43e185d31606) (w 0x21bc494843b086e 0x4400a86190c4a 0x159443a42718c02 0x21cc3e4873904e2)) (q (w 0x22ec430844b0006 0x543e28077034a 0x32da03bc8650022 0x1f0c43787970472) (w 0x542c785950b3a 0x2ba442741a58022 0x18ec19c8239086a 0x9c62e98c350c7a))) (q (q (w 0xc3435783f30ad9 0x1a1c4b78af30612 0x9c43ef8a5116da 0x1f2439c8ab90f86) (w 0x540d288410006 0x21a442c813f0022 0x12b20d2c07710ca 0x50c13e80e50dca)) (q (w 0x5422587e10282 0x10bc69042718022 0xdf42ca82710c5a 0x21cc22587e11082) (w 0x540e78601034a 0x69603b88650022 0x1ad2138c37d1199 0x1e941f6c497099a))))) (q (q (q (q (w 0x1ce468185d310a6 0x1f0c43787970f92 0x16542ce83a90006 0x21cc2c185890b1e) (w 0x69413888610896 0x5140a0886500ee 0x1f7a03bc011002a 0x53c581884f0b5e)) (q (w 0x9fc32f88330f86 0x2a406787e504f6 0x214a0d2c011002a 0x16bc3cb814f1196) (w 0x14fc58185550fbe 0x35ac24b87c30672 0x4400a86b1099a 0xea61528da884e3))) (q (q (w 0x1ad22b2c13f0286 0x21bc2e98cc30352 0x1f0c4ff884f0b5e 0x197c2b287e510f6) (w 0x1f2439c81a504e2 0x21cc03b813f0006 0x69600880150896 0x197c2b289ff0fc9)) (q (w 0x19426687970d62 0x1ce424c8771092e 0x4fc50187c308f2 0x21cc03b8567028a) (w 0x6a600a80110896 0x53c42782a910a9 0x9c41d4885284e3 0x14fc0d483390aaa)))) (q (q (q (w 0x4fc0a18a030f86 0x4400a8077028a 0x217a0d4c1a5072a 0x9fa0d4c1a90006) (w 0x280c3f287c304e2 0xc3e487390f4a 0x4fc0d281a90152 0x542258873028a)) (q (w 0x157a0d2c3950022 0x8fa0d4c145027e 0x137c19281310e62 0x1e5428286cf0ece) (w 0x177c307860d18b6 0x1f0c6f0834916ae 0x24c41f985d10352 0x2164343896f0d5e))) (q (q (w 0xc39c836710d2 0x54008844b10e6 0x6340d9884e847f 0x194c21a83a3009a) (w 0x6ce0a0813f044a 0x1aec192896b0389 0x174c2ef87df0366 0x1ce41b388690ba2)) (q (w 0x824300823f0006 0x112c4398de116ae 0xb5a0d9c0150022 0x1e544d687570296) (w 0x1a2458f849d0836 0x1abc61285530cba 0x2d5c64382090366 0x21a442c853f1bc2)))))) (q (q (q (q (q (w 0x21cc001873906ce 0x52e00a80110896 0x18c46ef8a370ae5 0x196c344802b191e) (w 0x1abc35a839f0bfa 0x15842e8833906aa 0x8fc0a588630352 0x21640a2813f0392)) (q (w 0x1ce43e4836710d2 0x4422588730006 0x1aec708414b802a 0x1df430a834d0c6e) (w 0x106c3ca87690fb2 0x377c2b9849d0412 0x197434386890056 0x216435786b50cb6))) (q (q (w 0x21cc001836710d2 0x6a600a80110896 0x1e5c0c686bb1059 0x52c31987df0b46) (w 0x158c19c83a1073e 0x4fc39c81a90ba2 0xd9c0018863028a 0x1f14225887300ee)) (q (w 0x5400881eb034a 0x1274266848c831b 0x15bc32d86610d62 0x158c19c839f086a) (w 0x4fc39c81a90ba2 0x21cc0018863028a 0xd9c00a80110896 0x14c49887a08367)))) (q (q (q (w 0x168c32d87970d62 0x18cc0c687df0ae6 0xe841f582a30366 0x17442b18339073e) (w 0x51409f88630352 0x1ce41b3886910b2 0x52c22588730006 0x7ac03b81a50f8a)) (q (w 0x14ca0c6c011002a 0xc39c86b1099a 0x442258873086a 0x273a0d4c505002a) (w 0x6ce2b386870d12 0x24c42ef8c5b139d 0x6cc35886af0352 0x159c43488590546))) (q (q (w 0x321c001873906ce 0x37845ab82090a7e 0x54008844b10e6 0x50c1578da88353) (w 0x11a438541b3827e 0x381c72387510942 0xb40d987e514ce 0x6a41d1839f003e)) (q (w 0x16cc10481870c62 0x14fc6f08b570b72 0x1ce40a5818d0a8e 0x1f141b380030f92) (w 0x21642258873034a 0x19dc008801510d2 0x52e0f580770ace 0x3947388cd50955))))) (q (q (q (q (w 0x153c1f6418d88d6 0xd8c1cf41a58672 0xe540c641a9991e 0x159c00a87e10f92) (w 0x34220d9c0770022 0x27fc6028b550046 0x1e5c192835f1862 0x39443883050956)) (q (w 0x21640a0814304fa 0x1ce43e4846b10d2 0x8fe00880150fc2 0x9fc0a78871109d) (w 0x1f8439c823f04e3 0x28d211fc011002a 0xabe008801506ee 0xabc253851f07c5))) (q (q (w 0x21cc6ac835d0d2e 0x1dc0d9885d047e 0x543f087c908d6 0x6343e441b38022) (w 0xeba0c6c011002a 0x6411c827d05c2 0x16843cb80b310de 0x6345438a030fd6)) (q (w 0x4fc0a181b310c6 0x1dc2b381450282 0x4400a87e10f92 0x13c42798302831b) (w 0x214c3d28dab0516 0x50c0e487c9031a 0x543f081d5027e 0x4bc3f6418d8022)))) (q (q (q (w 0x24443f041b3906a 0x72600880150296 0x16842b9835f1929 0x9fc33188630312) (w 0x1164054827b04e2 0x8e43f687df13f2 0x3941718325046e 0x50c0a0827d060a)) (q (w 0x5400888710f2e 0x12b4293831a847f 0x9c60ea81cf06ee 0xba427a86f51a65) (w 0x21cc2b386950a42 0x8fc0ea81cf0636 0x9f4072827100ee 0x543f081430282))) (q (q (w 0x149418d423f8022 0x9c411f83e31b4a 0x50413e81d5039e 0x543f080e50286) (w 0x149c1f1423f8022 0x192c2dd42718a4a 0x342c21586e70ac6 0x12b4254838f0cd6)) (q (w 0x9c40a2813f0022 0x19dc0ea81cf0636 0x9c603b826f0ace 0x51409f85e70ac5) (w 0xabe0a285490b76 0x39423c835704e1 0x218c0a1814104fa 0x1dc11f87c51d66)))))))) (q (q (q (q (q (q (w 0x1f844388797031a 0x212138c0150022 0x1f7c035845300f2 0x89411b82390fda) (w 0xb8c4898325101a 0xc140088015039e 0x1fc18d430387a2 0x152415785bb07fe)) (q (w 0x218c138830310e6 0x1e5c11f87c51d66 0x5040a1827d10e2 0x19dc0ea81cf028a) (w 0x543f080770ace 0x9bc0c684790022 0x1de27b8d668023 0x75a0a1c4151359))) (q (q (w 0x440e44145815e 0x1c32008c1eb0296 0xbb400c414b86d6 0x726210838e831b) (w 0x73e19d85d9129d 0x7562b883710add 0x14ea0ebc4f3092d 0x138c29a41eb88a2)) (q (w 0x138c1f1423f8a36 0xccc6cc427189de 0x73a157c011066a 0x86c31641cf89aa) (w 0x20ca181c5850b02 0x2cc00c82ed14a6 0x2ce3e48d2d0152 0x216c5d980a9161d)))) (q (q (q (w 0x2cc3e185d3029e 0xcd419880030f92 0xf4c1ec82af18ae 0x2842059c01107be) (w 0x340c61c831b8b4a 0xcdc31880b311ae 0xf4c1ec833107be 0x123a059c6a30022)) (q (w 0x36c428c434989e6 0xcd419880b30fae 0xf7c1e983d9055e 0xf641ef88c30022) (w 0x1ba059c01107a6 0x18ec0aa868909b6 0x304475c8b030d6a 0x123a1aec2ed0ba6))) (q (q (w 0xdc600883350662 0x10d42d4835d0f85 0x6403283b5076e 0xc9c6d884f30fae) (w 0x230c19a83330662 0xf641b880b30f2e 0xc9e00883df07a6 0x16741aec065076d)) (q (w 0xccc19883270fc6 0xf4c1ec83df1186 0xc9e05987970022 0xf7c157800318ad) (w 0x1f2400883d307b2 0x16c41ae4327864e 0x2cc3cb832711ae 0xf7c46183330662))))) (q (q (q (q (w 0x2ce00883d307b2 0xc9e0068b230f91 0xabc62b83350662 0x441e983d907be) (w 0x2c8a1aec0b30fca 0x1f241b8c3350662 0x315c05987e50006 0xf7c1e983d9055e)) (q (w 0x1a1c54643778022 0x19d43428a8c8753 0x235c18d87c304c6 0xcc419b863106ee) (w 0xf641ef88c3066a 0x2cc3f2801107a6 0x32d435043778d46 0x1f941588265075f))) (q (q (w 0xcdc351831b0166 0x230c1ae83310c62 0x441e983d907be 0x4419a83371d4e) (w 0x1f2218dc0b30fca 0xc6c4678003091e 0xcd41988377099a 0xf641ef82af18ae)) (q (w 0x146218dc01107a6 0xcc418d87d71646 0xf641ef82af066a 0x2cc3f2801107a6) (w 0xcd413783268167 0xf641578c570662 0xc6e00883df07a6 0x33aa193c01106e1)))) (q (q (q (w 0xc6c1d781d10596 0xf7c15783270a32 0x19d415383d907a6 0xcdc008833504c6) (w 0x1a842c6826486bb 0x19d41ae8d8b0606 0xcdc31882a704c6 0x146418d83350666)) (q (w 0xf4c1ef82af064e 0x1e5a132c01107b2 0x7cc62b431b83e6 0xf7c1e983d9055e) (w 0x17f42b141f38022 0x7d456f432782ce 0x3a120face6b0ac6 0x32d414f87dd060a))) (q (q (w 0xc9c0e38185055a 0x7cc3cb8d031872 0x1f9419883370c62 0x315c02d87d704ca) (w 0xf7c1e983d9055e 0x7ce2b380d50022 0x19342ab82771869 0x340c18d4327867e)) (q (w 0xabc62b805b0fae 0x441ef83d307b2 0xd7613287e50637 0xd7461c858d1421) (w 0xcdc31881f30fc6 0xabc62b805b0662 0x441ef83d307b2 0xd760f68b2c83e7)))))) (q (q (q (q (w 0x28442c68b1f0fc5 0x118419883370c62 0xabc62b805b0166 0x441ef83d307b2) (w 0xc6c3e140b383e6 0x2ce13287e50166 0xd240f9c3690031 0xcc419a80b30f92)) (q (w 0x180c6ef40b38022 0x16040bd85bc8637 0x3ab424e43498b12 0xcd4247436988ce) (w 0x2cc46780030f92 0xf4c1ec82af18ae 0xdc6008833107be 0x1334279818d0d61))) (q (q (w 0xcc459187e506e2 0x1f5c00187c9066a 0xf641578c570896 0x233c00883df07a6) (w 0x1142b1418d8166 0x1ad42e885d31872 0x63432f8331066e 0x2cc467844b0fae)) (q (w 0xf4c1ec82af18ae 0x1f5c171801107be 0x315c05988cf0896 0xf7c1e983d9055e) (w 0x2c8c3f240458022 0x1f2419a8331008a 0x315c05988cf0006 0xf7c1e983d9055e)))) (q (w 0x133424740458022 0x233c00187c9008a 0xcd41578c570166 0xf7c19883d907a6) (w 0x146c6a040458022 0x31b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,67),(4,98967322140813),(5,876630),(6,92914571714612),(8,163),(9,119860593524871),(11,119860593524883),(12,85771705958428),(18,3136216737647807332357),(21,51132458672198),(24,76775644739345701264760872),(25,1144053409076641879),(32,9408668234492650209430),(34,9798991985),(42,851235858467405865),(43,810717760304373812),(45,16979255381),(55,279808000370424893023302664236),(56,139102516093015),(59,122059549647005),(63,1148557009375502556),(67,2576145826152901525248643592126495),(70,1004359347591520278),(71,1135026966690889852),(73,69823015288879),(74,122060220833990),(75,855781795802718343),(80,1035941177416278183),(82,117661972979867),(85,15435874333),(86,572019282331172911),(88,2089330846582458981830818015526916),(89,136898996650097),(98,846777897163399315),(109,572019282331623469),(124,127008023134409),(126,9224371956933029240979),(133,51130847756317),(134,140202162667718),(135,8154397711225463095432),(136,67627347927078),(137,8744603462786566275220),(142,4501275802401721540631),(148,76775645027646455489609894),(154,15089819494550180372486),(155,1148538315932745878),(156,414377898989232148),(157,218259904036963),(158,906210496653181138926179958844),(161,2150170653798176453410861072367660),(162,14647097636781151133702),(165,119989687954832939647385604),(169,9335178530961012277296),(172,76473450461726243993059496),(173,141298586280021),(174,10773348927599370608644),(177,16711344252),(179,98967590600869),(180,8486470657787508711561),(182,1035947774888738918),(185,8892375605650516467910),(186,1324114368627269641),(188,17614319690372888063741565640496234533),(190,631424684228144633746916950166),(192,3726625148993387438100),(194,1035923583082487942),(197,77380587593334831548326064),(198,120410953367687),(201,69827176136751),(204,69827377856572),(205,628946386297930151885490462885),(207,116011228922022),(208,52232104517700),(209,140753663238313),(210,64380760693730304969900069),(211,56631426015279),(212,463924642991120452),(214,1328598175166021636),(216,1144012173498171542),(217,9799073926),(220,75566202618122521378521275),(222,9335097462319832473769),(223,563000534983155748),(224,16712081577),(225,8892375605650314879142),(226,38085074311363110877102110),(228,1035942826683719814),(230,463924642588205063),(231,563012081533165641),(233,454910297179234340),(234,98531513046213137300832328),(235,117111142981780),(236,102266259734690),(238,554003234219024457),(239,1117014217448464504),(241,12080873524),(243,138548935098399),(244,1157563659410440304),(245,140752253984913),(248,17114800297),(249,10470178950),(250,69219342092158518741409940),(252,8892402627796626940069),(254,77380661434351571055165597),(255,1085493418036633764),(257,1117012568382251128),(262,8154388734265127051316),(264,860289795288826018),(270,619027450555899340452879679642),(276,981897982156111924),(280,9408979015306088562845),(286,92368641335345),(287,140752186958037),(288,837766848812695697),(290,8892168410377017901201),(291,1139547059999326328),(295,101165607075987),(297,1035941177416278159),(298,131953274978448),(299,127554691563655),(303,140204712902876),(304,572025876179558421),(306,1121495822816559217),(307,70126147137343280272277672),(312,121510330744995),(313,101167217795220),(318,118210252128422),(322,4612194980716322824252),(324,13429734148748914237484),(337,463918595811434566),(341,572019281995980887),(343,14429601926),(346,9408956492909838049400),(348,981897982156013608),(349,76473007717346079250292900),(350,16644276344),(351,140753663393937),(354,69827377856565),(358,124258908332187),(359,69827377741855),(360,328789163828887559),(363,10847149439983603220503),(366,139104395952273),(372,9408979020254428250318),(375,71335072983970160288563368),(376,6789217066326187851933),(378,1004359347591594057),(379,9445881521099398504667),(380,77380587593326032837787810),(383,119989355976491107170377732),(384,17614319690372888063741565640026431525),(385,76775645027646455489872070),(393,490917101146767368),(394,10134536222),(397,4685981958111545188425),(398,140204713058511),(403,37782916814587380084842549),(404,262473514794756239832910438404),(405,6308945987),(406,140754468716763),(407,140203907539089),(408,108312768168070),(409,109412279795846),(410,116009349562502),(414,14227767325),(420,614090803816416130059610947782),(421,1040457421158686884),(422,97926681115946059326627910),(427,116561924391109),(428,68916151226370659038167060),(429,125358554284229),(430,1031448572636569773),(436,563009333156831302),(439,1139543212446818480),(441,1139511872942538909),(442,12027736550504854511622),(444,1085494518957596873),(450,1139548160853319900),(453,1035945575865450695),(454,963883583378350214),(455,1035941177416278150),(456,1035945575462789254),(457,1035945575865442438),(459,8117526714682196795433),(460,135120634614169604),(467,116562259927237),(468,572025879736918108),(469,1139543212245614780),(472,572024780225306694),(479,896320791397974151),(480,121510263587013),(481,69823015288863),(482,9408974517204690960591),(483,1139528367697461300),(484,136905372401833),(485,32040297616812779986280454),(486,810717758291107892),(487,15053020595190753755202),(489,112710814679174),(491,62126568210473),(492,113810326306950),(494,756690507694317608),(495,120407396073606),(496,62128782958640),(497,119860593524899),(500,16912711804),(504,4612194984565687418948),(506,9445881521099398504638),(523,1144046259566682256),(524,38387453479846891496267846),(526,136902688047273),(527,572019280922140745),(531,16711983305),(536,16980517077),(550,9335083938325132976273),(571,981902380739747986),(585,486445391383535689),(589,104466155356310),(594,139104395796637),(603,136349106503711),(604,52232909922324),(606,1148545463832322223),(607,828744798029815844),(611,122608030015634),(613,1148538865957093530),(619,981897982155915292),(622,140751918457033),(623,262471399174598936929398964252),(624,9150157083690895114281),(639,539806844492207489378268610662),(647,99517144940679),(651,262472003637517751443241058334),(652,9335034403677772824780),(672,138554573168781),(674,15436906723),(678,572024230469533743),(684,16107044893),(685,8486484173537817460935),(692,8560320698774942449828),(693,309519165997544756919495245870),(716,76472601839430265340043348),(717,121509860581523),(735,631419546256333135840313393314),(737,140751918456977),(738,140754468692183),(739,9408884439714182652111),(740,118210721759383),(741,56631627382820),(742,140204712845502),(743,15503532179),(752,13429734148748914294828),(753,1139543212245459120),(754,307042076882518952194490089516),(758,11275567144),(765,5132068672287477190466748827205777),(766,1135039063399170220),(767,1135037413527748780),(776,15301640221),(777,4058770141607484596265),(778,13503584177088541343790),(779,262470492295739760873408970758),(782,62129655373872),(785,9445872513349582495892),(788,8043730788922128744582),(789,1080995317645164718),(790,1144046262788145326),(791,810723254305456144),(796,122060556312721),(806,454910297112125460),(807,138548129792031),(808,1116962534965837911),(829,1148550411634647175),(832,279807395833728110513388732462),(833,12684083248),(839,3136315830036165345348),(840,756674562762661928),(841,17114800360),(846,623994323909329235074583462088),(848,1144052860663316666),(851,4612240016713468903485),(852,9335128966624020021405),(853,32039670540121858879045636),(857,9445818463005349118121),(862,2515296119950599907164331102814244),(863,8449590687589824315597),(869,140204712976591),(870,1085497268072390852),(876,1157563659545428159),(888,981901280825409620),(891,17114800369),(894,562979093835259945),(899,1130521714037350462),(900,40134926172177),(902,1787965337157812228),(903,8855464086055177527368),(904,1751958533056086060),(905,1823994134176776196),(906,1918587496001439842308),(907,1842008532686258180),(908,7748447747163028619411),(909,76473118411324069168709800),(910,1148554259388268664),(911,269902968529932455462302138396),(912,92369446043679),(913,1085469776657326242),(915,3252501),(916,1139532215585505332),(917,3318037),(918,118207835963539),(919,756674564775927848),(921,9335097462319832539309),(922,9408681745291330994326),(923,1134989028035821620),(925,9335178522157738754109),(927,1144050653183541335),(928,614090803484090946724127121425),(929,14315123785353289572356),(930,3219749),(931,1116972981668618360),(932,1080933737946808407),(934,3350821),(935,936859236700815505),(937,3252519),(938,1026890542418264151),(940,98965710602271),(941,1769972931565568044),(942,69826572550191),(943,1783483730447679532),(944,16712081589),(945,1819512527466643500),(946,1842030525603495980),(948,14352044320389790793794),(949,14499618272979467206722),(950,16711843924),(951,140199880654998),(953,954832948380229716),(954,32989308690452),(955,1144039658067099735),(956,680100174420918345),(957,37936372719621),(959,16643981329),(960,3252549),(961,1148557009844371528),(962,3318085),(964,77077839584549018143350918),(966,3252551),(967,9150566960191495544952),(968,572019281996005407),(970,14942340130748496445506),(971,92368775725096),(972,14610298737421724516418),(973,136901949825159),(974,896317492863189138),(975,2535563671855448907461402672087084),(976,277330608654923736974124138512),(979,277331515939669825596911108140),(980,17046929534),(981,2656412220204165152772),(982,77380661420770396583018518),(983,135120634412843012),(984,1148550411634647206),(986,105015844151461),(987,572013783363952671),(988,20605326109422807843352341604056186908),(989,69824827088918),(990,1035929081043288231),(991,9408979020801432109213),(992,4685981958111276752969),(993,125354124558436),(996,116558031536212),(997,2150098844208105591414070947512326),(998,1040453574143000726),(1002,2040049),(1003,138548264091772),(1006,139647775719550),(1007,131951194325104),(1008,117657543163990),(1010,98965845491764),(1017,68723637919792),(1018,38085258972461381533925406),(1024,170158797780179415287230888715701123924012),(1033,1144046262788145329),(1034,1044962118485704866),(1041,77380587498685011130130452),(1050,9798991902),(1056,1044962120633180246),(1057,140754200338633),(1062,140203907580111),(1064,1153060607123661005),(1067,1139528365549494324),(1075,1085494517279801540),(1077,37480869800107259095023644),(1078,15053034108739421585474),(1092,454917444139106381),(1098,486444289657053225),(1105,98966515908639),(1111,454900949786730532),(1113,454900949786730537),(1115,132506654941319),(1116,55531042119757),(1119,138548934582325),(1120,1044962122512343215),(1122,2150098844208105591415719610859524),(1123,2150098844208105591415721020260358),(1124,9335097462319832735945),(1127,136349240836216),(1128,77380661434357069687046301),(1129,8412544059460740776084),(1131,1117012568181407864),(1137,9335137968324038860948),(1146,572025878461669447),(1154,307041169708493860410606764060),(1161,68725181423645),(1167,16980582641),(1173,71335183677961894102442152),(1174,633901768398830479986183807017),(1176,51133398310982),(1177,68725584339004),(1179,68727664844845),(1186,463922444504809545),(1187,104465954152598),(1188,69827377741886),(1189,103907406004244),(1190,779213455781740692),(1192,628943061603883818725048492073),(1193,69825297276990),(1194,13221773463),(1195,108313439240333),(1196,1148536116574019782),(1197,463922444504735766),(1198,1071984270166614182),(1199,572024230469492798),(1200,1153061708313116883),(1201,16644235384),(1202,8117549263472565567628),(1203,51682885394454),(1204,9445872506202152935572),(1206,314473646016437503046470615084),(1207,69827377725500),(1208,118211393167510),(1209,1157564204535644212),(1211,60480052568134),(1213,140204713033943),(1216,1153054010657964233),(1217,140204712624285),(1218,101712879058984),(1219,76473819441645366543745186),(1220,9445872513899338244253),(1223,968384434159239314),(1224,117112082899145),(1225,9408979020803646857378),(1226,88255311515560969450618884),(1227,125908511432839),(1228,1148536115969572999),(1229,140204712886460),(1230,153825243944818340661019213899207897399302),(1231,136905372541112),(1232,81919253839900),(1233,990909029768831124),(1234,140753663393993),(1235,9445872508951536042172),(1236,1143996227424780340),(1238,262470492037476332793191841836),(1241,454892702644117542),(1243,120960709206164),(1245,88859811116179601865359365),(1246,1031444175731146949),(1247,1153060607526084765),(1248,2089209),(1249,139102516387987),(1250,1031441426616492201),(1251,12415565864),(1252,77380587633869427754893521),(1254,9445872508950931939516),(1256,20605326119331164229889256190315429929),(1257,8043721780620946448424),(1258,140200551743650),(1259,4685981961960171225126),(1261,69825297342526),(1262,77380587593335931865440464),(1263,116010826121366),(1264,139102919516314),(1265,46733808001044),(1266,140754468602013),(1267,572019281995948063),(1268,1144045712428294318),(1269,140751448629445),(1270,1071984270167023791),(1272,17046888574),(1273,959379434061930644),(1274,14362001437),(1275,14362574934),(1276,110510986133649),(1277,138001461330070),(1278,69827377725493),(1279,454896551270432809),(1280,1044949476249747591),(1283,13540387581146570522690),(1284,2271904730338006202848682145497134),(1285,1153061709319880926),(1286,1148540514217656372),(1287,9150413809213103980664),(1288,76171182117838041390874820),(1289,1139514621721690274),(1290,140754602811593),(1291,4612194984565687156772),(1292,101167217803412),(1294,9335097462319832735908),(1295,1148512474322190486),(1296,1139514621251829917),(1297,13825794191),(1299,59380406575172),(1300,68726255394893),(1301,810717759297798196),(1302,137454121795771),(1303,124259512541371),(1304,139647641436191),(1305,69827377856604),(1308,9445818464106941382829),(1309,633901471333153050184327495884),(1310,1148555905367113890),(1311,62125158744072),(1312,68727664943149),(1313,563017031214342189),(1314,454914145604223049),(1315,8412616116498780954676),(1316,563017029335531597),(1317,69823804956923239918264470),(1318,55531914371117),(1321,67623992074260),(1322,67627213692996),(1323,68725651431484),(1324,563000536661000252),(1326,508962286787174438),(1327,382843355278901268),(1328,828761849185280148),(1330,92367500075048),(1331,262473816140686350512724017158),(1332,77380587588826833874542796),(1333,69825297104947),(1334,68723436593188),(1335,117656267702335),(1336,98964569841716),(1337,1153061709319880894),(1338,109959686193215),(1339,70126147164355526617055312),(1340,68727664902197),(1341,7674638263315883761806),(1342,68725651243059),(1343,563000534983155732),(1344,137454121820307),(1345,12080021533),(1346,2040040),(1348,46732801359901),(1350,563017031214735452),(1351,68725584339012),(1352,122060220833942),(1353,76473450461726246073434280),(1354,1135011022027194523),(1355,2213848006566183337993),(1356,83018967040070),(1357,77077802650515274904338492),(1358,1044961022799651021),(1360,69827176570927),(1362,391858250309730311),(1365,103915929796773),(1368,562997787881807901),(1369,495452589698629654),(1370,572024230469492830),(1371,1139532215988371540),(1373,136905372795064),(1375,17047216301),(1376,1044962122512515238),(1377,1121523316177813639),(1378,9335083949870810767524),(1379,1135012122142802076),(1380,118211594543302),(1381,14698602694),(1382,14430027923),(1383,139103052660764),(1388,109413756452999),(1390,1144046262788087982),(1392,314470321470415540720478142508),(1393,1085464276951482504),(1394,16711999689),(1395,8486470663287348805800),(1397,12349399175),(1400,3394583760616297144391),(1401,69827377872990),(1403,140753663410383),(1405,140753663353039),(1406,140751448678557),(1407,140752388317341),(1408,140752186957981),(1409,563017031214735420),(1410,563012082606833700),(1413,70428452356703584194543766),(1414,572013783632502857),(1416,136904701681848),(1418,508946894630821896),(1419,508946894631018513),(1420,8707854109071897624645),(1421,9445872513900143747260),(1422,8855473099851636269140),(1423,463918595878494230),(1424,1044962122310688903),(1428,120410953269398),(1429,140202162569366),(1432,1040432680938946695),(1434,1144015472569794708),(1435,17181687889),(1436,131403989008559),(1440,4685981958109867147281),(1441,8560329696077853819015),(1442,140202162667670),(1444,572019282331623472),(1445,131951059410985),(1447,563012082606874641),(1448,9408668239440653861014),(1449,1085464276951466120),(1451,463926292795432998),(1452,1139540462862303355),(1453,69827377684511),(1454,9408668237791386419350),(1457,68726255427661),(1459,8892375604550803497161),(1462,69827377872958),(1463,77380661380303427791585442),(1464,1135017067729715261),(1465,1130533264211607716),(1467,9298185943824139460677),(1469,9445818464106941554893),(1470,140202699489415),(1473,9445872508401713062036),(1477,959359089606967336),(1479,8486403092793753395252),(1481,122407650373614628820762655),(1482,8855473082259450224692),(1484,98966516506685),(1485,7785354754356472365202),(1487,1035946125218201747),(1488,959382732328419462),(1490,8043748802220925706402),(1491,9408924972107674493094),(1492,11275526184),(1493,12080832564),(1494,69521167673662057521266836),(1495,4612194980714644938793),(1496,14315051745353585434628),(1497,563009333827960868),(1498,382843355748802580),(1499,2150190453584585897409895756611588),(1500,1153061709319749822),(1502,8389492795),(1503,138003139313814),(1505,7584178224),(1506,1071983720276877513),(1507,15234908167),(1510,76473265944723366846775390),(1515,7674777890300112208007),(1517,572019281996062790),(1518,1144034165945630846),(1521,69825297080351),(1524,110513268007062),(1525,16912310332),(1526,572025879736918076),(1527,8389484636),(1528,68725651243067),(1529,69827176046639),(1531,307042983687519092713074475052),(1535,1148557009375576286),(1536,7181475876),(1539,68725181653069),(1540,8389361723),(1541,923346238124040346),(1542,56631425687559),(1544,59380540940324),(1546,463924644064911433),(1547,77380661380308928101482672),(1548,59380540940356),(1553,8523595835),(1554,68726724984891),(1555,490936345016475718),(1560,463926291520200745),(1561,37782953708079925550268453),(1562,563009333827764284),(1563,4501446957881608257557),(1567,108312969494662),(1568,118207567093831),(1570,69826370846779),(1573,77380587633858430155210914),(1574,125352849211455),(1576,2271899778577775274351287710793772),(1577,1819512527466668073),(1578,1085495069049110703),(1579,981902380337037398),(1582,50583642480708),(1583,76473265944715673285705885),(1585,1026937827123331220),(1588,9187505472788638302376),(1590,9408965499558397796542),(1592,1080983771162443888),(1593,66498779337645340180627590),(1595,70126110207823587592184006),(1596,1080995317645164735),(1598,1144052860663341242),(1599,122060220735623),(1601,119860794826887),(1602,8117490733720443977873),(1604,22542404427784),(1605,130307430351045),(1611,140202431144134),(1614,896305396423237766),(1615,7859258840736578420887),(1616,981902380739747991),(1623,572019282331623504),(1624,572025879736934494),(1625,16980582584),(1626,17114800312),(1627,563012083211083824),(1631,9445872513900143747292),(1632,5192923331761425261500518847054021),(1634,454910296508121096),(1636,8486470663288422318217),(1637,101167016345735),(1638,563012082607030325),(1639,14899929298),(1640,118210789048486),(1641,950370033166598281),(1643,633901773527669423098173825172),(1644,508963389319012425),(1645,572019281996005438),(1646,12349243527),(1649,8892375604550803300525),(1650,756691059061342248),(1652,118211795796103),(1654,572019281391935567),(1655,120960574963781),(1656,120960709206212),(1658,454917444139032612),(1660,1031445275242807497),(1661,9445818463007429697712),(1664,140753663410377),(1665,563012082606710825),(1666,8449631216137508806790),(1668,2150190453584401461496005454520324),(1669,8560320690527531335848),(1670,1148550411030593681),(1672,9408884439714182586569),(1673,9445881521099398504670),(1674,14899970129),(1675,1085495067035598984),(1676,120960709157065),(1680,14899929286),(1683,8523726907),(1684,905324691513852052),(1685,9408879933364501004454),(1691,118211594543254),(1695,117111747281044),(1698,122060220784775),(1699,122060220833927),(1701,16712081640),(1703,563005483322351657),(1705,77380661420845722727334094),(1706,8707903660214080676041),(1707,29140413816852),(1709,139102516822173),(1710,139102651064477),(1711,131957436235919),(1712,138003609215111),(1714,140754468577468),(1716,454892702778163205),(1719,120960574455955),(1720,14430101639),(1721,1040432680939102358),(1722,125908377215123),(1723,110513267851399),(1725,138551150149807),(1728,140204713033950),(1729,62129789542417),(1730,122060489285767),(1732,136904701313193),(1733,17114800309),(1734,17181909161),(1735,62129789599785),(1736,68726725247029),(1737,68723033915428),(1738,127008023060627),(1739,18279035132505849540092631231546671108),(1741,120960709206173),(1742,8892253978219175354504),(1744,1062977070777794597),(1745,9150634525732254580777),(1746,122060489285782),(1747,110510986133639),(1748,959367887847833764),(1750,97867676172351),(1751,91812442480648),(1753,13490389127),(1754,109413756223623),(1757,121504558719036),(1758,527425932573054203882028130429),(1759,140204713017564),(1763,14429913236),(1764,118209849139335),(1765,118209849245831),(1766,17114521798),(1768,1004372544080191591),(1772,17181909173),(1775,495452590436966473),(1776,495452590638293065),(1777,2097401),(1778,2072825),(1781,17181671631),(1783,140754602918103),(1785,9445872508950931800237),(1787,140753663410321),(1788,139102651064468),(1789,140753663393997),(1790,140754468872397),(1791,9445818460806795092077),(1792,1148557008368713906),(1795,1324083581899038729),(1798,954862087519248519),(1800,311992929939422357805041467422),(1810,1139548160517439645),(1811,1148536116573946006),(1812,1153054010657841309),(1813,62127776063527),(1817,122060220457095),(1820,127008291610825),(1822,2576128491667288936085707345477676),(1823,1080990362929848399),(1824,1116979029250982008),(1825,16711753897),(1829,16711999657),(1830,8781695141205238923414),(1831,130857387729065),(1832,8412679160296561352741),(1833,68726725238869),(1834,1319590975911280644),(1835,2028404386586195586886435954900998),(1837,32038674249289998237229062),(1838,16980025501),(1839,16711983273),(1840,262470492037476332790507159556),(1841,14899929235),(1842,454892702778335252),(1843,1153060608667254963),(1845,1067474069576982676),(1846,12148138134),(1847,122060220301447),(1848,14899929301),(1849,572024230469533775),(1858,572025879736934462),(1860,1148550411634647238),(1861,963883583378350217),(1862,62129655382033),(1863,391853304319385607),(1864,454892702644117512),(1865,1071984270166999175),(1866,17614197983535865760865219207527497748),(1867,8389484597),(1868,122060556279953),(1870,29139474292756),(1871,118209849475238),(1872,62129655382057),(1873,12349235336),(1874,454892702174257172),(1876,21104030036374498170841165133007650847),(1877,105010944245801),(1878,68726725271643),(1880,16912310325),(1881,3800484189480675614761),(1883,71335072983970160288530573),(1884,68726724976693),(1885,71335183677961894102401192),(1888,2150158270771006118243477641109550),(1890,14647012043646870560774),(1892,4612194981816908292169),(1893,14429913224),(1896,309517956776590750106926620691),(1897,563017029469773901),(1898,62126568210477),(1900,139102651064516),(1901,999917327125627030),(1903,9482761497348356694231),(1906,563017031214809165),(1908,4685981961960171290686),(1909,1044962122311188615),(1911,26391030702085),(1912,12148064406),(1915,7181320242),(1919,29140078370836),(1920,262474119626695511910847709250),(1923,572019281391763503),(1932,13429788191944442880044),(1933,119688268305299409180672066),(1939,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bca196c6f50659 0x143a19bc3e10c12 0x3843f0437181c2 0x2d44f1437781ba) (w 0x2cc63843af9512 0x14742248c83002e 0x1be429a8deb0a76 0xf8653e89fe8167)) (q (w 0xfb6223845117b9 0x19e2225c6231705 0x25a433584011982 0x11fa229c491092e) (w 0xe0c0b9448d83a6 0x15262f4855c8a1f 0x24f411c89f1097d 0x51c6f182ad0e06))) (q (q (w 0x8e43f944bf9122 0x12fe25f89408acb 0x169c48d85d31821 0x32cc49e8943150a) (w 0x362449381470792 0x12fe25f89410566 0x26a40668e9d1055 0x15b60a388fd0152)) (q (w 0x15b424884f30f51 0x12b22b6c8fd08d6 0x2b22217c42b085e 0x13bc6fd45718706) (w 0x13464488908b53 0x27c415480ec8b5f 0x3344f880ee8b67 0xfbc1fb80268c47)))) (q (q (q (w 0x1cac3ca8713017a 0x314c3448aa5081a 0x1ad43588a5717ba 0x13f42758c09037e) (w 0x41446a8935099a 0x1c44a181970646 0x12fc47e856d121a 0x22c2378491028e)) (q (w 0x16bc40480590fba 0x51c0668623009a 0x9e3d4889111fa 0x2f63d480cd0b65) (w 0x45608a8a950235 0x184404812f1095 0x9e47e8027017a 0x369205ec4370f71))) (q (q (w 0x1c0c29843ef8a36 0xdf443343f7888a 0x13ae2758490897f 0x75a27ec65b0d4d) (w 0x13cc29941d7819a 0x27604e83328adb 0x16be65a8cb31285 0x19cc2378ccb0669)) (q (w 0xc922d9c01118c6 0x1cdc0668623917e 0x2c4444782390b66 0x16ce659830f1c96) (w 0x7a42d98cdb1249 0x16bc288830f1bc6 0x11e46d988491966 0x1f5c0b18dcb1216))))) (q (q (q (q (w 0x12422d7ccb30186 0x13cc0eb8cdd1742 0x21cc2d785b387d2 0x1bec60b45af9966) (w 0x24277840a8c67 0x158c2ae85a30c8e 0x377c44e853d0bd2 0x196231bc6011bc2)) (q (w 0x2272323c5e90b46 0x191c325cb8f12ee 0x113c32a86010d66 0x26f431b4647913e) (w 0xf541e888970b72 0x226433b8619113e 0x167c32545b98006 0x227c32c86010b56))) (q (q (w 0x18de22786550c32 0x22642dc84ef1349 0x18dc45380030c8e 0x113c32a86190cb2) (w 0x108c1fd82288b73 0x15c45544238982 0x18de1aa8d3e8983 0x191e22884470451)) (q (w 0x226a325c12f1061 0x29c4742465396b6 0x1be44558703114a 0x1a9e6f186ff1152) (w 0x227c359c2ad1621 0x37dc3ac46a78d4e 0x1b3e09887f08d77 0x1fc2385c4f31145)))) (q (q (q (w 0x1aec41847138c96 0x1cde6fd82288e63 0x1d6439cc6470a75 0x228a3abc8ab0df2) (w 0x20c4114875709ee 0x1d5e455851d0a46 0x378a3b3c4f303c5 0x2c5c43b47718a56)) (q (w 0x1743f88897148e 0x26843f280591b66 0x41407880f5017e 0x1df65d582ad0d4e) (w 0x1a1c3be8b991605 0x1d5e3ab86a7113a 0x229438182bf0e25 0x1cda3abc7710eae))) (q (q (w 0x1bfc1e385c50a3e 0x10c43b887571152 0x8a23bec7571152 0x37ac4e488510d2e) (w 0x1bfc3b886a70a76 0x1df63be87571152 0xf1c2e287390e25 0x1d5c45486ff0efa)) (q (w 0x1ce629a87138ee2 0x1a1445584250dcd 0x139c3568a330452 0x20c429c88a307f6) (w 0x229438988a90ba6 0x1ce426686a7113a 0x1f9423985708eaf 0x36346a286790b6e)))))) (q (q (q (q (q (w 0x1d5c39483c709ba 0xf1e38986a70e72 0xf1c38987670a69 0x19e606f87e4878f) (w 0xf1e3898731078d 0x227a33cc0e30cf1 0x1f341af873197b6 0x194c4298679095a)) (q (w 0x1be445586ff1152 0x1c4c1e38703114a 0xf1e41886a7113a 0x1cda317c64b0c5d) (w 0x192e2e28afb0e52 0x194e222844f0451 0x14d429d851b0c8d 0x170c27b82288d4f))) (q (q (w 0x14d2353c6a709ce 0x83657d8e29041a 0x1c4e1af837d0e61 0x8a2053c26d014d) (w 0x17a4366426d8d7e 0x1b3617389a08d7f 0x1cc664b8d85071d 0x229a39bc2cf1061)) (q (w 0x1b3c4084739878e 0x1ca427c84470d9f 0x3a2433d838c8eaf 0x110c71c82288ee3) (w 0xfec22182288efb 0x1df444d479589c6 0xfec3ca88990006 0x1e5627381e28efb)))) (q (q (q (w 0x22723d2c3fb0452 0x2c54320854f0e82 0x21dc11d8053032e 0x200211dc8a50cee) (w 0x1a24345822d046a 0x174c54686410cb6 0x8b4727889c845b 0x103421a88a11126)) (q (w 0x8ec22387f1084a 0x10d43d284470fe2 0x1d5c45488a5099a 0x25ba116c77d112e) (w 0x344c11ac8ab1732 0x14bc32984c309ce 0x1d5c4548423099a 0x1e545d2422d845a))) (q (q (w 0x108c69083fb10a6 0x130e19d84848477 0x78a2a7ce0d1cdd 0x78e2978423041a) (w 0x8d2106c54f0391 0x138c273820d192e 0x8b411d8423099a 0x2562106c7571152)) (q (w 0x2e546c1423592c2 0x10943f882351156 0x83411486470ab6 0x22941fd84230a5e) (w 0x8b411d889703c6 0x138c32386ce83c7 0x226c001889909e6 0x8d20f1c73903c6))))) (q (q (q (q (w 0xd32106c4250842 0x2ef4037422d8f02 0x1fc42e98e8c8477 0x10d467c8457113a) (w 0x180c774442383c6 0x1b1432186c28a5f 0x190e4b9864a8a9f 0x215c1c289710e51)) (q (w 0x1a64325c3c7114e 0x215c42987230cf2 0x192a345c3c7114e 0xf1c45388570cf2) (w 0x179c345892b0cd2 0xca22f1c5e30b42 0x2f145ca40238046 0xa5433a43298c02))) (q (q (w 0x23241148471026e 0x150c2c785850c4a 0x229c42b837d178a 0x22aa09bc695078e) (w 0x215c300832912f6 0xa561e388a70bc6 0x173437a84dd18f1 0x4dc2f1885712f6)) (q (w 0xed209bc3c7114e 0x29c4297432980be 0x34841af837d113e 0x4dc4558a2b0a0a) (w 0x215c2f188a5052a 0x215a09bc3c7114e 0x14141e388a71a42 0x4dc44e88570e26)))) (q (q (q (w 0x4de51583c7114e 0x19bc2c481830089 0xdf43008d9501f2 0x18c442b8137172a) (w 0x1a9a07cc3c7114e 0x4bc40887f10dea 0xf1c4538857025a 0xa5629082e8826f)) (q (w 0x3e445581371061 0x3e432188a481f3 0x3e61e388a710ae 0x2ffa09bca550da9) (w 0x143a174c61f0a4e 0x190c42b450f8b16 0x178e31883c7114e 0xe7c1d2802f06e9))) (q (q (w 0x14e40f185348c87 0x192e1c484aa83c7 0x1a2e13580e70539 0x1f94061870b0921) (w 0x33a2353c46b1062 0x3ba353c6a7007e 0x20c445186c3819a 0x2a42353c0e50d4e)) (q (w 0x25604a8d47193a 0x8a2367c4ef0451 0x354a385c51b0a3e 0x87c50547138d36) (w 0x1c8e34a86eb1896 0x1b3a04ac095136d 0xb2410846cf89c6 0x1df610f862c8eaf))))))) (q (q (q (q (q (q (w 0x1dbc06081651431 0x16440de476f854a 0x100c1ab41bd8a86 0x225c06588168f03) (w 0x174c513864c8f2b 0xacc44747a5867e 0x1bbc33682988f53 0xa8e20782a28cdb)) (q (w 0x1f1607080dd0f91 0x84616181ef0421 0x1f2623384691339 0x1bf6520865f0df9) (w 0x31b23ecceb70815 0x1c42214c38d0852 0x3baa3f1c30b060e 0x1df42c147eb8702))) (q (q (w 0x6e4143829113aa 0xa4c38c47ed84c6 0xa8238cc263050e 0x87e0bf89ed043e) (w 0x5c1c68b670fd9 0x1614150842b0586 0x5400782630a86 0x11cc237866b0396)) (q (w 0x1fb623a80a3013e 0x98c1618291050d 0x17f41bc8016850f 0x15842af840106ae) (w 0x251c17982810523 0x19ac0e585430372 0x11d4051847308de 0xa1c3f685828373)))) (q (q (q (w 0x6e62a1809f0372 0x39c00b8b670719 0x160c150842b15ba 0xb2c34f800f0b0a) (w 0x98c0dc8675147a 0x72c0e880150a86 0x251c14182908503 0xa0438c80c90132)) (q (w 0x1a64163869f0596 0x72c0dc8675059a 0xa2a064c2630a86 0x5942af81fb0182) (w 0x98c2a1817f03b2 0x1df20dcc0c9002a 0xa0c370855f0bd6 0xa8414e867503b2))) (q (q (w 0x98c04c809f043e 0x161421580c9002a 0x2662a181b90b06 0x5942af81fb0515) (w 0x232434b8016813f 0x28441d385308503 0x31f41ea84c518e6 0x19d414087050d42)) (q (w 0xa9c07380a3071a 0x12f40e18b39043e 0x10ac04c809f03b2 0x3240dc85850b06) (w 0x98c2a1800f002a 0xc0c0c183d8802b 0x98c2a1879d0b0a 0xf042ae4099802a))))) (q (q (q (q (w 0x284c2f389870a9e 0x11c1c3821f0c5a 0x1fac0c185850b06 0x28e2a1873304c6) (w 0x28c2f383310ab9 0x150c00882a50132 0x60c1994099802a 0x150c2c185810282)) (q (w 0x284c10e40a3802a 0x1a5431389d5014a 0x150c39980991c02 0xd5a04cc0a304c6) (w 0x28442af8c3f0fd6 0x19d423b83d50bfa 0x541318543147a 0x32605186190132))) (q (q (w 0x15842b487eb0661 0x50600a854302ca 0x60c2c282a515b1 0x20d20dcc2630a86) (w 0x1f5c34386d10a22 0x540dc87e10fba 0x32404c80a30c02 0x11c19940998282)) (q (w 0x2640bf821f0b0a 0x4400a82630a86 0x26f42a480128133 0xa84165867508da) (w 0x98c2bf838d008e 0x150c62a8ce303b2 0x32630d80990022 0x150c19a82a51495)))) (q (q (q (w 0xcc42b041418306 0x1f5c1498dbc8373 0x9c61f85e70282 0x6e419a861908f2) (w 0x5406485850306 0x442a18ce304c6 0x6e461f855d0132 0x150c06485850306)) (q (w 0x1f7a064c011002a 0x122c2b04141808a 0x275433a8165013e 0x87c1508add0dc2) (w 0x5040c18585008e 0x4400a82630a86 0xeca04fc0a30132 0xd4c199855d0c8a))) (q (q (w 0x28c04f80c90fd6 0x542a180990022 0x27e1c48eea8133 0x26404f8015055d) (w 0x2d6c44840158a86 0x1b1204fc82f0133 0x28fc48340a389f6 0x38459840c99102)) (q (w 0x50413182a502cb 0x2cd200ac0150b16 0x5415280dd0ede 0x29845ae8b348373) (w 0x30400a41c384c6 0x16c44040158372 0x2aac15d41b990fe 0x1b7439186c107fe)))))) (q (q (q (q (q (w 0x8762f986950dca 0x11dc5628aab0145 0x6f410e85890712 0x150c70082a113aa) (w 0x17cc34a8183002a 0x8764de855c837b 0x2b6210fc73503b1 0x60c156858d02fa)) (q (w 0x1594485417d808e 0x23ea140c9071102 0xa0e43f88f70aca 0xa02143c4b7108d) (w 0x95a140c2830006 0x95e2c88a1f02c2 0x229c141c0031135 0x464069428b9132))) (q (q (w 0x150c2ae83ff01de 0x2aac0a08047007e 0x95c08180150012 0xa460088141008e) (w 0xa42149c28f01e9 0x72c2fb8543043a 0x17dc2af81410026 0x87c2a181410026)) (q (w 0x11c0c18011097a 0x100c177421f8282 0x95429680830812 0x1ba413481d90446) (w 0x27544fd82a10dde 0xfc00980150a86 0x11c00882570086 0x87c2bb81410306)))) (q (q (q (w 0x23e402d89088447 0x34c4a58c0a84ab 0x2a43ec83550516 0x14b4295810301de) (w 0xa8437786e904b2 0xe2400a854313f6 0x5f40088257007e 0x87c2bb8183008e)) (q (w 0x4c11185f70396 0x11c6da421f8282 0x1b8c29842918282 0xa3c70086750db2) (w 0xfe41ff84770522 0x5041c4854306aa 0x24e42b2893e851f 0xa061458281111a))) (q (q (w 0x65c0298081100d 0xa4611c87f311d2 0x211409686c31049 0x8f43f942918522) (w 0x8f6148888b111e 0x1fc444b870910ed 0x51c0048081047a 0x6f4140856306ba)) (q (w 0xfc1c480150a86 0x5f400882570086 0x17dc0a080470702 0x87c182828f0526) (w 0x11c01f80130446 0xe1c69540098282 0x12cc504417d8306 0x1b4c10286350836))))) (q (q (q (q (w 0x1a8c5f583250daa 0x25bc3438a7907e6 0x13bc15c41bd85c6 0x9a43da421f89c6) (w 0x35cc14f81b70447 0x167440a82a900ca 0x5042ca83b6847b 0x8f212bc3330662)) (q (w 0xfcc503423d82f6 0x1a1c4b786af027a 0x106c34386b10966 0x343209ecb6d1292) (w 0x1bd439142818a42 0x54a148c4f9051f 0x1a0409b41538be6 0x8cc0a98a47113a))) (q (q (w 0x1824342868d135a 0xc3c36b86d50c16 0x308c418872907ca 0x2284282851f0e16) (w 0x4de35388991126 0x54e07c88530f9a 0xb9419281e10d5d 0x28cc1f58c268527)) (q (w 0x13c455b42bb8056 0xb1e07283768587 0x272165c51d0659 0x162c0b9409d827e) (w 0x5ce238818c827f 0x8320c6c6ff0895 0x111c2cc420d8a4e 0xbbe2e085e4859b)))) (q (q (q (w 0x62a11ac5270469 0xf8c27f418b8e02 0xc0e19f848c85e7 0xbfa0e1c2730385) (w 0x34dc5d642738656 0x21e600808685ff 0x1e2195c1870e81 0xcb604480830426)) (q (w 0x36821aac4550c65 0x11f46c881bf0ba2 0x4520dfc2e30672 0x4521abc5411cd6) (w 0x2fbc011435d92ae 0xbda011c47f0902 0x2dba17bc6fb0d36 0xde6008837793aa))) (q (q (w 0x8a1c0c01113a9 0x83c2c140239da6 0x199a107c669147a 0xbca1c3cef71e02) (w 0x12fc2878e3906a2 0x1ac2179c6310ace 0x23ba1d3c6890966 0x17c420543b780b6)) (q (w 0x337413243c180da 0xb9c5b880c50f2a 0x23a444b82b105a6 0x31638188e50dfe) (w 0xac4588870f0d5d 0x29d474242658d0e 0x2394062826511be 0x23ac37f870311d2)))))))) (q (q (q (q (q (q (q (w 0x376444b82b1196a 0x148412f40c5912e 0x31e0638d6e84bf 0x5b2132c59f1a95) (w 0x170c29d83e388a2 0x33447843eb9602 0x1bfc1f5890100b6 0x1c447843eb89f2)) (q (w 0x2c04166444b80b6 0x23c2166c4f90a76 0x11d622589011aba 0x146c4f084c9199d) (w 0xf8a23bc05b1202 0x17cc20543e3888e 0x291423f890f0672 0x254c3468e3f120a))) (q (q (w 0x247445e86d50dae 0x237c18783e50d46 0x8cc21f86408917 0x1dac4d686810f46) (w 0x1b5c346860b1c7e 0x247445e8c230daa 0x20fc187892100f6 0x11344878395124e)) (q (w 0x20fc1f2806b0916 0x14cc282851f02da 0x97c493847707c6 0x240427c810505ba) (w 0x147c299407b80b6 0x11d4491416d888e 0x97e03d82cd0dfe 0x1bfc16e83eb08a5)))) (q (q (q (w 0x97c48080711246 0x1ee27c807b11e2 0x97e3ff812f107d 0x11241c7407b80f6) (w 0xf442988d61094e 0x105447a42cd8cd6 0x41e083826087c7 0xfae209841115e5)) (q (w 0x10fe447807110fd 0x1136103820b0ae9 0x8340478aff07d1 0x1be429a853907f6) (w 0x83429c43e98a42 0x14d41fd853888a7 0x24944f3884887f7 0x7c4725893b1286))) (q (q (w 0x11d6485888f0382 0x3b2a23bc6031b05 0x249423b880700c2 0x36244a1893b11d2) (w 0x11d41f483c9083a 0x21221e4c7a9111e 0x107640383e9825e 0x11d61568db30fad)) (q (w 0x193a23bc30f1091 0x9ac23a448b80b2 0x297223ac2ad053a 0x24641e4847502d6) (w 0x11d66f181e9084e 0x24945618b770905 0x201c48584611682 0x23a402c803f1b92))))) (q (q (q (q (w 0xab407880a901ea 0x1f5c05f8622891b 0xab411c80f1091a 0x1be44a1847508ee) (w 0x58c1e48de303d2 0x1f5c245884883d3 0xac407a80f10182 0x58e0b181e9078e)) (q (w 0x58c47d82ad0b5d 0x7a64f58d1682c7 0x33e2158c0771749 0x24fa1e4c46d09c6) (w 0x1f5a23ac1630006 0x1643eb44778182 0x33c43985b28917 0x3043ce448d854a))) (q (q (w 0x32c0f344bd84c6 0x119430b41e79092 0x1206242848108c6 0x3ba25fc0e31aed) (w 0xfa4403848b03ce 0x11d448580e3001e 0x371a0f3c48d11f6 0x242c0f38477054a)) (q (w 0x79e24688fb08ea 0xfa606f84731689 0x121432683f30d55 0x13543d04477867e) (w 0x29340cc448d899e 0x28340f144c58bbe 0x8a2264c6fb0b52 0x260227dc1731a8a)))) (q (q (q (w 0x3a643f844ff8df6 0x150644b852b8262 0x11da2a4c6871481 0x14402780ef0152) (w 0x4dc455454f809a 0x215c07c8d211b9a 0x4de45483c7114e 0x153c07780a906b1)) (q (w 0xe7c6628437009a 0xcfc072813706be 0x3e444b85471142 0xf1c45388a910ae) (w 0x3e4353889881f3 0x22a41e388a710ae 0x13f43b48bb081f3 0x2a3435a81510d12))) (q (q (w 0x3e20a8c5d31766 0xc042a943598d9a 0xc9432d86890416 0x32dc2098c251606) (w 0x174c7508a290472 0x8a4291856c8417 0x2e6421a835913e6 0xb9c26f84b1112e)) (q (w 0x32dc20981510416 0x22647508a290472 0x224c45080f90ba6 0xe6c6d7858682a3) (w 0xe740ca430186be 0x26b4546820909fa 0x16f4180836909be 0xb641728151072a)))))) (q (q (q (q (q (w 0x104c514820b05ce 0x226c65b8ea10c02 0x224c45088990d4e 0x174c31881870a8e) (w 0x19dc11c80f9113e 0x148433c87cc82a3 0x19dc23c828b10a6 0x54644f81510603)) (q (w 0x28a44d68ead0e6d 0x2ef47398ea1015a 0x54445586870a92 0x3e42e988931142) (w 0x32da056c7390472 0x22620a8c5d30c26 0x28a40378e5303ae 0xb641728ea102a2))) (q (q (w 0x306410583391732 0x2b42e988931142 0x92c12240ad81f2 0x54605688a481f3) (w 0x82e1c1851f1a41 0x54644e85e302a1 0x229c42b81531149 0x1ca40a88a93078e)) (q (w 0x229c42b80e50416 0x5460c388ab078e 0x1f320a9c5050e6d 0x22ac429815301ca) (w 0x22a2122c1511152 0x1f920a8c1510982 0x54444d43598306 0x15c4544151848a)))) (q (q (q (w 0x91644d805790ae 0x3344209c3890fc9 0x21dc0bd85cf138e 0xf344a444c182a2) (w 0x5ec4e3829f060a 0x22a444d815110ee 0xf1c45384c110ae 0x20520a8cbab1156)) (q (w 0x12520b0c59102c2 0x196c19c8b030d9a 0x2ecc2668553160a 0xa2c00188a90ba6) (w 0xf1c453889b10ae 0xd2437284ae879b 0x1f941e683890693 0x8f44528151028e))) (q (q (w 0xf1c4298161113a 0xf1c2098348879b 0x9ac5d38161047a 0xa7c4ef829d0ce2) (w 0x544429804102f6 0x18412081ae8693 0x215c4548b4f0fe2 0x58444e83cd0692)) (q (w 0xf1c453823d112e 0x277c14f88530082 0x2294134826b0ce2 0x5ec0a8829d174e) (w 0x61c4e340419756 0x27ec37740418082 0x2b426488a482c3 0xf1c02088770516))))) (q (q (q (q (w 0x2dec114423d82a2 0x90630c82f70df6 0xd260ec8a3d1459 0x99c2ae84051421) (w 0x229c42b828b06a6 0x163c6888241078e 0x22742a1804102a2 0x7e42af4241847a)) (q (w 0x10a42108a3d0bd6 0x162c744877102fe 0x7e62a187b10cf6 0x127402885090f5d) (w 0x1f241d0899d0942 0x1f9419c808b1d1e 0xe341e8840d1422 0x16042c1835f0306))) (q (q (w 0x150c43b88931142 0x225c42b88a50082 0x99e1e388a71136 0x5f42148bab13f5) (w 0x7e4133857b0a86 0x904429823d113a 0x147437743cd82a2 0x3c070800913f6)) (q (w 0x99c2bd83cd071a 0x904429815103f2 0x572133c23d113a 0x654028804f1caa) (w 0xd240ed82390322 0x60c3f2808b08de 0x99c2c4816b02fe 0x224c42981f9114a)))) (q (q (q (w 0x225c2a1887702a2 0xf1c02082410516 0x872045c23d113a 0x2a0434d82290bee) (w 0x150c0c185790fca 0x132a0aec1510c4a 0x1b3c361826d01fe 0x360c3f287f100b2)) (q (w 0x72c0ae89fb1502 0xa2c2a188530692 0x189c300823d113a 0x22c30c88a50c4a) (w 0xf1c120889702a2 0xd64150408b9756 0x2eac045867308de 0x9f2045c3c70516))) (q (q (w 0x19ac33986ef0afe 0x3942908dcd168a 0x1aea045c08b02a2 0x268408d40ff8df6) (w 0xb9c5cc84f300d2 0x4bc19287f105a6 0x1d620aec8990472 0x8a42f885b90496)) (q (w 0xbdc37d80ff0a46 0x22a444d815d114a 0x1a9c1e388a710ae 0x20c418088771132) (w 0xc141e388a70702 0x1060a880410116 0x2b82045c6fb03c5 0x14cc2668c091492))))))) (q (q (q (q (q (q (w 0x2db44a4850b0526 0x227c343830f1126 0x194c04588ab0082 0x394254845f07de) (w 0x22a44b981e28117 0x22a2045c6310116 0x148445581530bc6 0xf1c45382830116)) (q (w 0x398c63f87e48117 0xf1c23c828b0a42 0x14cc32387f081ff 0x13ec4e384f70656) (w 0xfbc33987e50f3a 0x3941f48dcd199e 0x225c1e388a510a6 0x3fc44b8ec9113a))) (q (q (w 0x11e4145889f0a42 0x22c4528a831022 0xa5207fc3c70082 0x22944bd81370856) (w 0x22c14588a90082 0x3fe1e380ff08f2 0x336c1af85051a41 0xc3c020889f0a5e)) (q (w 0x229414580ff1156 0x20c41e384790116 0xf1c02b88a68117 0x91202bc6a71136) (w 0xf1c45388990d4e 0xa8c1e740ff8116 0x10d4677839e826f 0x1a9c44d83670a66)))) (q (q (q (w 0x227c282808b1132 0x22c44c87670082 0x54e278828e82a3 0x78e04587671131) (w 0x13fc45284230a65 0x22a40a8889703c6 0x3fc455850502a6 0x546429808b1132)) (q (w 0x1f942a0899116f9 0x271c69489a10186 0x2eac44e80ad10ee 0x226407f88ab19f2) (w 0x1d9c45288970116 0x5820a9c08b1132 0x15bc2b9860102d6 0x112431783b482c3))) (q (q (w 0xd7c5c78367069e 0x1a9c44d8041113e 0x8ea0f1c08b1132 0x24dc26488a50ba6) (w 0x12744bb865d08ce 0x9b41f2889d03c6 0x224c28e85230452 0x3fc4558041113e)) (q (w 0x215c454889b02a2 0x229c04588990d4e 0xb6408e41e3878e 0xe04418815d1cb6) (w 0x15cc0b08607060a 0x3546068a411bbe 0x256c332865d0cc2 0x22940a98367128a))))) (q (q (q (q (w 0x54407f88ab1142 0x10444f81e31136 0x226435388571152 0x13241e388a70116) (w 0x22c44c80ff1156 0x21dc4e38b9a81ff 0x226407f846f10a6 0x121c685411d8116)) (q (w 0xcac3f886470a66 0x61c23683950b76 0x2294056889d078e 0x20443b3852a815b) (w 0x2b444b8cd30d86 0x128428280d5023a 0x11bc22f8853093a 0x226407f846b1136))) (q (q (w 0x16d2056c0410116 0x28040c383b506a6 0x2eac3f2811d1906 0x2b41af8b8f19a6) (w 0x11bc02083c710a6 0x3fc235889b08da 0x22aa020c08b1132 0x226402084c900ae)) (q (w 0x5644d340418116 0x22e1ed871280af 0x2772056c42d04a5 0x148c57b40ff8e02) (w 0x1bb41088654823b 0x315c291861f088a 0x179c58d84e509ea 0x54634a8861070a)))) (q (q (q (w 0x54e28e852318ad 0xeda0aec2a50385 0x192c0a0416180e2 0x78e1d88ab48387) (w 0x7e646980c10281 0x846485847511f5 0x502045c5250115 0x8766ca837d0652)) (q (w 0x8a6077805f0281 0x2b9a11dc4ef1345 0x5041358d9508e6 0x8f607284bf17d2) (w 0x126024803d0769 0x3a607480e70281 0x662120c52106ed 0xc47e424585da))) (q (q (w 0x2062133c90d04a7 0x33ea136c81b0006 0xc37842838b42 0xec14f428b98ae) (w 0xfbc5d2403b807a 0x2602147c0e7159a 0x165442043018a36 0x240400188f08653)) (q (w 0xd662cb88148693 0x9fa1c6ceb91359 0xbac0cc83b183ca 0xf1e2258900876f) (w 0x44a1e6c16111fd 0x44e4a6855f03f6 0x17120fdc5fd1d75 0x197c53c44058dfe)))))) (q (q (q (q (q (w 0x108627c86c68827 0x2242211c45115f9 0x10a61568cb517da 0x10a2216c12f105d) (w 0x10a61718d031c96 0x112e020826311a5 0x11222fc2e50ec9 0x98c22580c102ca)) (q (w 0x1acc2148041055a 0x32d448d44299c96 0x1f0a225c2ad0eaa 0x207412780f51b92) (w 0xab4072883d025a 0x93c22588fe849f 0x112e06588d2849f 0x93e3598429049d))) (q (q (w 0x31a2214c41304f5 0x121e3cd8abf158e 0x206a24acd031039 0x58a24ec81900b6) (w 0x93e12784a99bca 0x239419f8d4f1115 0x37940b189150082 0xf82257c8f715ca)) (q (w 0x222c25fc397099a 0x37940b184af05c6 0x7e2257c9150082 0x379465a844b090e) (w 0x93c25782a704c6 0x70a0fcce4b0d66 0x340c48540e981d2 0x337406e80448387)))) (q (q (q (w 0x174c50b404581e2 0xa9e2c98a84849f 0x7e20f4c45503d1 0x301c4d641f9854e) (w 0x3bc02c8334854f 0xfc62e983f08897 0x20ea1c6ca430719 0x11ec193448780b6)) (q (w 0xc9e2e983f10f4a 0x1462257c0e30281 0x13c40098017055e 0x12bc3e644c189ea) (w 0x132609787fc895f 0xb8c5f644cb907a 0x12bc06f87cc89bf 0x13ae23684ea895f))) (q (q (w 0x174c61a81a5049d 0x93e5908b42834b 0x259227dc0cd101d 0xcfc43f44fd8a02) (w 0x88404244ff90fa 0xcd2110c8130c5a 0xf7444745019906 0x1426009814087bb)) (q (w 0x146627b859b09ce 0x282a284c0170a11 0x18a2293c6250a4e 0x1124284452b8026) (w 0x22541f386408a83 0x37ac28e850887cf 0x14622a4c1eb0a6a 0x2ce37c80b3142a))))) (q (q (q (q (w 0x237c4728cb111d5 0x390c28281f103f2 0xacc659454f82c6 0x17fc67d454f8a9e) (w 0x28ec4f48215038e 0x153a2b0c45518ee 0x1e3478d454f8382 0xea4658841503aa)) (q (w 0x23940b18bdb0c06 0x238445687030dfe 0x19f40fc88df0a7e 0x56c59b8cae83ab) (w 0x23940b1870f03aa 0x151c15981c11966 0x23ac0fc88df0a9e 0x23720adc8d903e2))) (q (q (w 0xb120adc15b1cbe 0x70472f85af0e1e 0x23ac0ad82b3018a 0x31a062ce4303e2) (w 0x1a4c44840c789e6 0x115c09887ee82b7 0x1be438180308383 0xc60fc88851bc6)) (q (w 0x14d4224851b0571 0x29a20eac4dd0a76 0x33c20f8c4e907aa 0x148c10f42c5937a) (w 0x14d2224c5390a76 0x111410f82b90a3a 0xae2224c5a90892 0xfc0e444e98b8a)))) (q (q (q (w 0x2b40348a7b0102 0x2b600188808103 0xc21f41c990fe 0x2061128080887f) (w 0xd522a7cba901dd 0x150c6aa43558b2a 0x158e2e885d31106 0x15a64db84f30bd9)) (q (w 0x1c822bbc4f30e41 0x15a64178569019a 0xf7417180d10081 0x7e444240d18d46) (w 0x224444587050c06 0x2bec6fe82b887bb 0xfde28f83f68af3 0x29fa065c0cb0081))) (q (q (w 0x1494398458d85c6 0xab4665459387b6 0x224437d84488b2b 0x182c5f9863e8893) (w 0x135c173808e8b33 0x57e0af804085cf 0x102067c0cf0081 0x9bc069428d851a)) (q (w 0x306060804081a7 0x102152c2a50081 0x9bc0b3426384c6 0xbee17d804082cf) (w 0x10226bcb510081 0x36a4020459f9326 0x16ce1378d7a8b5f 0x38322dac9bf0081))))))))) (q (q (q (q (q (q (q (q (w 0x39b402045b984de 0x173e72e80408b87 0x1022f1c8e30081 0xbc402045e59de2) (w 0xdce1b9804085e3 0x1c6a2fec26f1d75 0x9bc0ac45ff84de 0xce137803282b3)) (q (w 0x10217cc2f90081 0x9bc08a46078ec2 0xdc61b88040822b 0xd72309cd8b0081) (w 0x9bc3ec435d84de 0x5600a80408c47 0x15a1abc26f06ad 0x79c020405784de))) (q (q (w 0x12f625e804083cf 0x7ea020c15d0081 0x278c6b4415d84de 0xb1c07641fb868e) (w 0x7e4478426f8552 0x16e466e434791f2 0x150c2c785fe8c4f 0x22240bc434b8696)) (q (w 0x1b5432d8953010e 0x5e636b860b0c12 0x39cc729854d0719 0x145a2a6c6870ba6) (w 0x1a1c36989490836 0x2dc012827e8bff 0x18c433b832a804b 0x394c739838c8657)))) (q (q (q (w 0x52413f438d8d0e 0xadc5f98ec08c53 0x664739863d1d5a 0x1a1c7728af316da) (w 0x121e2438838856f 0xd1e1a3805b1201 0xfc2221c4430a81 0x394c3cf89ad068a)) (q (w 0x1e3c29d43f18ba6 0x137626e81df1602 0x264222fc2d908bd 0x2ca4009454188d6) (w 0x38c317c37f12e2 0x30c008848f0662 0xcc22a0c54108d6 0x150424843318022))) (q (q (w 0x1a1c754454188d6 0x5c06f89708c8b 0x191e2a084ef09c6 0x147c6a2801107b1) (w 0xb9c358464b8c8e 0xccc0868bdd0d0e 0x192c0098271011e 0x138c27784f30c8e)) (q (w 0x11ac2a084cd09e2 0x9c602d8474821b 0x3b6469b83ef1379 0x1df42c442e788d6) (w 0x106072804088eb 0x1452229c52108a5 0x209a28ac76b0f66 0x524189454184da))))) (q (q (q (q (w 0xf6c2818dea8293 0x91c29d431387a2 0x38c077424795f6 0xfcc2f043d180be) (w 0x1fec097883a8a07 0x206c210890a8c8f 0x108616982e105c6 0x24344838a6f1d09)) (q (w 0x1bfc37c87031216 0x192e0fc89011bc6 0xb1c07846539212 0x19c406589f68ce3) (w 0x19e606580f08ce3 0x29b475c814f0a05 0xdec19945038376 0x35d40088cd3076a))) (q (q (w 0x33c077437b86a6 0x11ac1bd8393008e 0xd4c1da83bb0b1e 0x19ee6ba801119a6) (w 0xe4c023848901dd 0xed41dd858f08d6 0xdec0088cd306a6 0x1c141fd44899aea)) (q (w 0x11c15089d50a52 0x188c2fb85f30726 0xe4c024867b0912 0x16842c7837b0a56) (w 0x27141dd83b50b4a 0x11b4337867306a6 0x35d40088cd308d6 0x35d4008846d0a02)))) (q (q (q (w 0x320c5eb85088093 0x33e41a983c909de 0x1246ba814100be 0xecc02f83328093) (w 0x446ba84550776 0x1261a980490b42 0xcce237846d0a55 0x1ba21a9c047077d)) (q (w 0x1cbc21f437b93aa 0x15b4291809e8727 0x15a4440843f0bda 0x4c4407409f888e) (w 0x153a1ddc09f0fde 0x110c43e8b15009a 0x3340eb83390a66 0x2244291884d1116))) (q (q (w 0x1fbc1dd84f30e5e 0x15a4440843f013e 0xe4c440409f87b6 0x12421c9c4490ad2) (w 0x87c11d83bb8666 0xd3c0eb85ec8477 0x87c299851d0a12 0x22121a7c09f0726)) (q (w 0x14c42b185051962 0xd3c44887050332 0x34410f80710cee 0x27c1c9888b0476) (w 0xd3e2b48881087e 0x8ec1a781c109f5 0x7473041c1813e 0xce41cf83a506c2)))))) (q (q (q (q (q (w 0x1fbc2288333091e 0x4c426d84d304ba 0xa453f827f04f6 0x3345c580cf101e) (w 0x21e444380a901a2 0xeea068c435043e 0x87c068849707f2 0x70443e843f013e)) (q (w 0x692068c5691102 0x100c441811b05a6 0x1c1428e8509137a 0x3340eb853b0a66) (w 0x27c10f80710cee 0x220421f83931116 0x27e2f680d10ad2 0x223a068c02f0e2d))) (q (q (w 0x14d437f86f90132 0x27c44685691102 0x2664178577105e 0x13c40f884430a75) (w 0x27c6f2888c8383 0x27c6f1888c83e3 0x1c0c1ee8af2843f 0x141410f86f91122)) (q (w 0x22340f8888f0132 0x37246724099813e 0x394156804501ea 0x7c63c8882e813f) (w 0x8cc13c81e50c79 0xd472d421f85be 0xd3e16a87748477 0x15e21b0ca651291)))) (q (q (q (w 0x22041c9c7010b8a 0x21fc1b08271111e 0x7c60f8888b0132 0x6e437a85210e45) (w 0xae21ddc099109e 0x14c41068d53059a 0x22e29082650116 0x3a642c9816d0571)) (q (w 0x8363f786390a42 0xefe290880f0262 0x8321e4c42d0fdd 0x22442b38521085a) (w 0xc4446420d83e2 0xc604c887f0006 0x1be442183dd90fa 0x2204001888d07f3))) (q (q (w 0x21fc0f88891041a 0xc3478341f18132 0x10fe3808536841b 0x3fc02b821505f1) (w 0x162c54e870106de 0x2dec15c40578a86 0x162c30c82f70df6 0x21fc00188810a1e)) (q (w 0x3fe0fc888d0132 0x223c380805709d1 0xc440850f06c2 0x223404c887f109e) (w 0x15e0f8888503f2 0x221402b80ff1121 0x3b7c31c405783e2 0x3941f782b903d6))))) (q (q (q (q (w 0x7240b686a303f2 0x22140fc888d00ae 0x3fe1e4809903e2 0x2f343428609070d) (w 0xb4c76a42158d8a 0x254c3048215135a 0x1a3410686d714d6 0xf942f98a650daa)) (q (w 0x22441f782b91846 0x21e444383bb0416 0x3fc447888b0a8e 0x223402b81c901ca) (w 0x2640f8888503f2 0x1e5c1a8828e80af 0xbcc221824f0766 0x163c2a1884f1c72))) (q (q (w 0x182c1c640ff86fa 0xae20e4c2bb056e 0x17d42f981d9145e 0x18ea0f8c543109e) (w 0x72428a841b086e 0x7c44478e53039e 0x221c445801513da 0x21f424c805710f2)) (q (w 0xd7c04c887f01fe 0x17442a185810706 0x27b451781d88393 0x17ac2f482b90a86) (w 0x16041c1884f0392 0x398c61f41c98a86 0x14140e4855d0abe 0x7262a18e9300ae)))) (q (q (q (w 0x213c4488619095d 0x7c60e480570a0a 0x192431681c702b9 0x14cc29a8425153a) (w 0x141435181f10d92 0x5760e4854300ae 0x17f20acc1590755 0x10d40e3863b0ba2)) (q (w 0x1fbc0b685330c5a 0xeec0ac888b1b06 0x15c282815d111e 0x180407f887d0a86) (w 0x12ba00ac0150392 0x162c02b8505109e 0x144c4174015802a 0x78468a863e81ff))) (q (q (w 0x11940a541598c06 0x11fc1d2839f0036 0x21b419d843b090a 0x5643af876505de) (w 0x141443c88870ad6 0x26b20a5c09910fe 0x52c31d843b01b6 0x36e3018879110e)) (q (w 0x36c02b850b105d 0x54442854700ae 0xce429e8a7681b7 0x36c0d08c15086e) (w 0x18c41ca80570b76 0x36e00a88850c06 0x52e5658173071d 0x1bfc20289d30a61))))))) (q (q (q (q (q (q (w 0x15ac4d6888f07ca 0x1fbc0f0882f0a16 0x221c6c1863f0c76 0x3fc68a850510f2) (w 0x180c02b850501b6 0x311206dc015110a 0x3fe18488850c06 0x180c2cc8e2b0221)) (q (w 0x15c2828d1482b3 0x221407f80db02b2 0x1a141c240db802a 0xc345b686d3111e) (w 0x221430780db1116 0x2d409c40ff802a 0x14c4166855a82bb 0xe1434b866b094e))) (q (q (w 0xe5402b85050e02 0x5ce00a80db1116 0x11941d2836b1d89 0x121423f8c070576) (w 0x72651982890bc2 0x10442ba8e070745 0x12cc3cf8ae1082a 0x1f443a881c909aa)) (q (w 0xb9422f875b0ebe 0x299414941c985b2 0x106c69341e18d0e 0x13540f08c510f4e) (w 0x7240cc83a712de 0x36c07f8173111e 0x26443f8879110e 0x5444280570a8e)))) (q (q (q (w 0x142c28983ce81b7 0x3a6409787ee81ff 0x21f402b882f0a0a 0x80408840db81b6) (w 0x31fc19a411197e6 0x15c282884f08e6 0x15c2828cce82e7 0x1bec2dd417382e6)) (q (w 0x1ab42e8855d1bde 0x36c44883bb111e 0x7260b980150cee 0x1bec44585bb14ed) (w 0x104406d88911bde 0x106c2b7853d0cee 0x15c0d08339082a 0x5cc43e8015110a))) (q (q (w 0x5437c808a83c3 0x2242045c0db1122 0x2f1a0f8c0db1bde 0x199c048871507d2) (w 0xce41a081c90a7a 0x12ec25c8c5d037e 0x41428a84630966 0x222c2dd83bf039e)) (q (w 0x22340f081f10df6 0x21f41dd888f0116 0x5406d889102e6 0x21fc43c88870932) (w 0x2b400ac0570132 0x2202045c09910fe 0x54045888d07f2 0x22c34888908117))))) (q (q (q (q (w 0x5602b80151102 0x52a02bcab104e1 0x102045c1f907b6 0x54266896f05c6) (w 0x223c28f8d4519ca 0x13dc27382b909f2 0x1e5a048c5ed002a 0xae428f8d4507d2)) (q (w 0x224400a84f709ce 0x17b401888810122 0x864219403190fa 0x2b60a284808123) (w 0x1a1c0fc8ab51109 0x223401885a502b6 0x26443f82710006 0x9c4230802281b7))) (q (q (w 0xe5400a84cd0a8e 0x143428382710d0e 0xc42d2815b01b6 0x26443f8003111a) (w 0x267c4fe89848047 0x16940ad80231116 0x21fc1388003111a 0xc400a84cd0132)) (q (w 0x13dc27382b88047 0x37c3cb4015802a 0x17b400a897101b7 0xc40118881132e) (w 0x8e0728970802b 0xc627b84e70572 0x223c18784c50c89 0x2f6c5f1888b0e02)))) (q (q (q (w 0x146c41782b907ca 0xd7c1d685330a0a 0x14fc0ea8d1910f2 0x2b3444280151106) (w 0x1e5c6ca83e91122 0xc467280db01de 0x1c04167888e81b7 0xb4c1068a668297)) (q (w 0x222c2a6888f0d8a 0xf941da84010296 0x32c4488c830a0a 0x2efc317882f0152) (w 0xf444cc8b29095a 0xa41bf80e300be 0x221c01881d501b6 0x220c04c887f10f2))) (q (q (w 0x187c11a4031802a 0xea444740db974a 0x5444184cd09f2 0x1d7473983f08297) (w 0x174c3438a41177a 0x19340a285ce82b7 0x834676802f0ebe 0x68469383a5073e)) (q (w 0x223c27f8609086e 0x54441887d02b6 0x221c43c809910fe 0x317425986d082e7) (w 0x18fc11586810d1a 0x1c5a0d0cd270c76 0x7423b8995015e 0x1d1429e8cf50aa2)))))) (q (q (q (q (q (w 0x190c3c587930b02 0x6843008603110a 0xe941cf802f06be 0x26443f8879110e) (w 0x68600a88830932 0x20bc4d6830f13b5 0x14cc2828c23041a 0x68421a843b0296)) (q (w 0x13fc43c888702e6 0x26431886770b7a 0x54441803110fa 0x5544e383728297) (w 0x52c2eb8557028e 0x21e4443815b111e 0xc404c887f09fe 0x1b1a0a5c0151106))) (q (q (w 0x1bd44bd85cd0d52 0x2dc0fd415b89f2 0x174c0ad888e82e7 0x54441884f0ba2) (w 0x8c20adc14b1122 0x213c193888f0a42 0x124c442814b1122 0x26443f84ff02b6)) (q (w 0x54441803110fa 0x193405480408297 0x13fc0ad85510cc2 0xc443e809910fe) (w 0x52e0a580151106 0x27e0a5809f1119 0x17740a5c393111d 0x27c44580151106)))) (q (q (q (w 0x1e4c09a864c82b7 0x154401786430cc2 0x22e41cf83a50926 0x126443f887902b6) (w 0x26401884ff10fa 0xbe1de80151106 0x13e42da8deb0571 0x21fc5b1888f0e02)) (q (w 0x222c00a88830132 0xbe01783e5013e 0x120c171846317ed 0x295c5fb415b976a) (w 0x2fda0d0c46308f6 0x11fc6198667096a 0x56c13b82750342 0x10b4220415b83ca))) (q (q (w 0x1e8c4ca801d074a 0x2a3c1e7876b0e9a 0x56c06585e3111e 0x30642e581a9028e) (w 0x21fc43c88870a7e 0x220c04c84ff10fa 0xc404f888b002a 0xdd4662415b805e)) (q (w 0x1e2c4ca8001003a 0x118c1e7876b0e9a 0x331200ec66119ea 0x3da0d0c3a5081e) (w 0x68402680cb138e 0x21fc43c8887003a 0x26427f887d0932 0x56c01780151106))))) (q (q (q (q (w 0x3b4405c401d8062 0x15444ca874b0e56 0x8427f847f020a 0x2a40a385e3111e) (w 0x21fc00a88830c9a 0x222c018887d0132 0x271c14640cb813e 0x32c2a58c3505a6)) (q (w 0x51c2f1888f09fe 0x220c00e864d0152 0x21f404c887f002a 0x32e04f888b0062) (w 0x1e341ba80070171 0x1b1a05ccf1b0e4e 0xdd207bc70105f6 0x1f466280b90002))) (q (q (w 0x1e343d186430882 0x2e65478f1b0ed6 0x1bb42c482971c4d 0x148437d861912c2) (w 0x6861af83e31122 0xfac3f782811121 0x2e40d0839f0872 0x14f42e880f7111e)) (q (w 0x133406585550aae 0x221c00e864d08fe 0x1264082887f10f2 0x220c04c84ff10fa) (w 0xbc04f888b002a 0x76018815b110a 0x152c3528275186d 0x30d44578bb514b2)))) (q (q (q (w 0x26427f887f05c6 0x7401880151106 0x7604f888b0296 0x1c0c2d583c50ac1) (w 0x1474298402f83f2 0xf5427385610063 0xbc15c409f88aa 0x2692017c0150132)) (q (w 0x16ac04f802f09ee 0x1c0c0fc81b9002a 0x26443f8003111a 0x220200ac01d1102) (w 0x9c2017c01d07ba 0x2cc44886911962 0x221401780151116 0x2204001888d03f2))) (q (q (w 0x17b404c887f003a 0x7627284c0802b 0x952017c4f51399 0x146c46b40998862) (w 0x2e6054864c813f 0x266a065c12d090d 0x8b207bc6cb0586 0x10620a5c7990f42)) (q (w 0x56e1f5860d0a1a 0x1dd20d0c60313ad 0x6a616c8c0908fa 0xe941cf801b01a1) (w 0x23f402d890c8037 0x160c3c4858481a3 0x25043e089228373 0x16c3fd41bf9212)))))))) (q (q (q (q (q (q (w 0x5e43a141c98ff2 0x29ac388802504f2 0xc8411983231076 0x83475086410962) (w 0x10d4284890d1846 0x37ac0f585490a0a 0x22d4481853513ca 0x3a320bcc5d10c62)) (q (w 0x5e43fd41cf887a 0x5e64fb85d1039e 0xf1c00a814706b1 0x75624988950aae) (w 0x241c2f388ff067e 0x192c484886102f2 0x1c0448341798ba2 0x198405c85fa83c3))) (q (q (w 0xcfc1d785511036 0x18413740b991fe 0x1cf4187813283cb 0x2d24435813b0daa) (w 0x24340f280150472 0x196c05487fb116a 0x1a8c330847f0dea 0x19d2099c3af039e)) (q (w 0x2f4346866704b2 0x2f645a890308fe 0xb4402780350741 0xf1c2a180bd0d56) (w 0x10ec37a890d1692 0x1a8c11c8ea10c3a 0x192c48483af1206 0x2f60f28014806b)))) (q (q (q (w 0x45c0528133006a 0x151c23c80a9016e 0x18c40e787fb0172 0x206c2e886b90d6e) (w 0xd60bc81e1075e 0x1cec231861d0f71 0x2ed424284830646 0x240c35183af006a)) (q (w 0x78435b85d1116a 0x12e436a403582f2 0xb7c30e89ad0d1a 0x1d74191831f05aa) (w 0xa842588ca0814b 0x32477f816b135a 0x150c7278675002a 0x18041ce8305078e))) (q (q (w 0x18f432083251692 0x1d7431888b51206 0x242413d825b04b2 0x3a5453540c98c96) (w 0x39cc06483210466 0x29413d865f04b6 0x22d4481890d0eba 0x2e437a833b08f2)) (q (w 0x78431881cf0ff6 0x17440bc86b90d6e 0x2a405e40a5806a 0x243453783d68173) (w 0x3a841ce819704ee 0x29437a80b90472 0x7840e787fb006a 0x1b5201ac5d102f2))))) (q (q (q (q (w 0x243465f868514de 0x27da052c70102a2 0x141405280b989f2 0x191a052c44f087e) (w 0x29462b818b01f2 0x218465f86970d32 0x29605c85e70e02 0x39440d1864d11b5)) (q (w 0xb84544827f0cca 0x10c447680b511fe 0x27da05cc0a50e02 0xb1c14e40bd8b9e) (w 0x288472882a902ee 0x10843638e67115e 0x32627c88ff10c2 0x206c06485d103a9))) (q (q (w 0x1c0443080bd0172 0x236c21888ed067e 0x2e632980a511fe 0x2e605c84a513ed) (w 0x2f620083fd0769 0x32612b83290281 0x4ce06f80e3119d 0x2e7a02ec05d0029)) (q (w 0x5206fc1f901be 0x1952062c0c5175e 0x6d400a413b8bd6 0x12646ca80c882a3) (w 0x236c00188e68193 0x34765881a82f3 0x20ea0c5c2a51032 0x4b441c800d1d96)))) (q (q (q (w 0x57c2d782f10316 0x1841528263038e 0x9345118ae2801b 0x374030814107b2) (w 0x344ea84d70532 0xdc4152801104c6 0x37406080f0801b 0xdc415281b302bf)) (q (w 0x4c409687e88317 0x36006818a8347 0x62e2e187bd0bc9 0x38418a41b3854a) (w 0x6ce006812d0366 0x644aa81d70f89 0x1f8200cc0dd01c2 0x184c46780190006))) (q (q (w 0x6d606e80e101ca 0x340c581b30022 0x4b40da400d854a 0x59406e88350022) (w 0x5960068263054a 0x7ca0c5c2a50cf1 0x3740f940c18182 0xa720d9c0f119ba)) (q (w 0x6cc06080e115d6 0x1fe2060c2a504c6 0x6ce3fd88050006 0x5020c5c18b0181) (w 0xc00c41b58c0e 0x6d446781d5858e 0x440c580e101ba 0x9b2060c0c1020a)))))) (q (q (q (q (q (w 0xba0c5c81b00e2 0x2dcc362402f8e02 0x7861ea84fc836b 0x110a0f2c4590e9d) (w 0x14840a941eb88aa 0x7c61e3834682a7 0x18e20fdc1f9173d 0xa9425e420189ee)) (q (w 0x85637d8240841b 0x1e9a10cc011095d 0x1704628422d8b82 0x44610281108463) (w 0x64a102c2e30851 0xdb40ad41938d0e 0x8ce2ea83e682b7 0x5211ac2b30029))) (q (q (w 0x92400a42418b5a 0x93e2d380148493 0x5212bc5b10029 0x164400a426f8b46) (w 0xa062cb801484eb 0x52144c59d0029 0x90c00a424d849a 0x6ae0d580148487)) (q (w 0x520cec19d0029 0x19400a406180c2 0xa36154801480cb 0x520bbc1770029) (w 0x6bc00a417b82f6 0x560db8014835f 0x59a0c2c1870309 0x61c1284167830e)))) (q (q (q (w 0x9460c385ba836f 0x19a147c1870b6d 0x5240cc4067830e 0x8d433f414985d6) (w 0xa5e2098d92830f 0x7ca152c2e3097d 0xa2a0f9c33103ae 0xf7c1e981f3055e)) (q (w 0x2aea0f9c01107b2 0x502120c2350482 0x7ce0f988cf0faa 0x52126c24d16a5) (w 0x1940a842a980ca 0xa3474f42b3851a 0x1bbc2bf8d20856f 0x92412181d88573))) (q (q (w 0x27e28f809e8487 0x7ca166c6f311a1 0x1d8a00bc0170026 0x212167c1c51726) (w 0x15aa01cc0890072 0x3840f942d989a6 0x7ca172cea301ea 0x7ca01dc2e50076)) (q (w 0x5fc0c181d901f6 0xbbe02e81f282ff 0x1444dd42f185ca 0x63a982730002) (w 0x7ca028c07111b1 0xb7c76a4273817e 0xbe603080f485e7 0x3d40788dc904e5))))) (q (q (q (q (w 0x30c0f9427381ca 0x29a18ac49105f7 0x1b7c33e40a781f6 0xab425580a1053e) (w 0x34dc0fc80e5199e 0x1b7c71981848143 0xa7414d824f0632 0x3941568de3150a)) (q (w 0x93c0c340fb83f2 0xd5c337855e830f 0x16540f9424f8922 0x33a18cc67308de) (w 0x69458180a914a6 0x66e0cd8166819f 0xadc00a82690485 0x310429741a5851a))) (q (q (w 0x85c0c2432799b6 0x9ac073868b0536 0xa74111801481cf 0x5dc0ec4217853e) (w 0x2d744ea8269053e 0x88e12b8a8482ef 0x95e0bd82810029 0x19b2194c2db0ee9)) (q (w 0xac604408d811a 0x1f4c0ed876b0eb6 0x106c04686150702 0x2c7c4ad860108ce) (w 0x2512046c3671566 0x259a198cb1f0246 0x1fcc16781c50242 0x176c2ec8a6d1b26)))) (q (q (w 0x9d45604297852e 0x85c0a842cf82f6 0x2bcc0d38142842f 0x14fc57086d312ee) (w 0x5542a941438d0e 0x74c49641558bbe 0x83402041a7829e 0x74e00e87228083)) (w 0x83629080110a4e 0x196219acdf306ed 0x9be13785eb0492 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,982955222269371850474568097823),(1,8120885333),(2,67),(4,631421964108148024178109898898),(5,876630),(6,17114644532),(8,163),(9,119860593524871),(10,8560118009300832550952),(11,14631420108),(12,89070575976476),(13,123615616863447787264712722),(14,16980353230),(17,14430101705),(18,46733271146501),(19,139649050722388),(21,51132458672198),(23,139104395829436),(24,1153061707105132752),(25,1144053409075879989),(26,626469296850745795914723041333),(28,936845489248239751),(29,12752191634),(32,118210855977012),(34,12349243505),(36,15369674953),(40,9334953287748799856712),(42,851235858467405865),(43,47834460495901),(45,16979255381),(46,9195020328),(48,9731907624),(50,13490004008),(51,900799099506311209),(55,279808000370424893023302664236),(56,139102516093015),(59,122059549647005),(61,139103657238630),(63,1148557009375502556),(64,69520614221782105506062385),(67,314470925859556380640910016543),(69,136903896260808),(70,23294734239487959588215531537769187666063780069398),(71,1135026966690889852),(72,71939277558301698171461799),(73,69823015288879),(74,999920077985456290),(75,855781795802718343),(76,1139547061341569144),(78,896314743211597958),(79,1117015317564457080),(80,9408960992110681063574),(81,9335178530960543686844),(82,1139543212245565526),(83,7748474770410060284051),(85,15435874333),(86,8052379083746471807875246555832326),(88,2089330846582458981830818015526916),(89,1148554810284908701),(92,139104395903062),(94,1067465825119158408),(96,52),(98,75260244465991381575761973),(99,14295474323),(100,1040449724912566406),(101,139102583947293),(103,959335447690780732),(104,1144053407936053374),(105,954848892909928501),(109,5192928280800687553055973053112482),(111,136903627702419),(115,8486470648991214256169),(116,1080990918592053394),(123,1148557008704077908),(124,1085469776657268881),(125,1148554809546825906),(126,9224371956933029240979),(127,123315119551120690450546719),(131,69827377209365),(133,51130847756317),(134,14430150857),(135,8154397711225463095432),(136,69825900978223),(137,70126147164342885186486420),(138,76170443977819527712964661),(142,140754603090127),(148,76775645027646455489609894),(153,136353871487096),(154,15089819494550180372486),(155,1010191112391524742975638306882),(156,414377898989232148),(157,77380144857962414540718253),(158,314474553042897657137050665020),(159,1085494519158923462),(160,16107323526),(161,21104029996760417836154294109888528428),(162,14647097636781151133702),(164,4686035973815725793288),(165,152464114679988396729466456713607755874320),(168,8560118003803140194344),(169,140202699489366),(170,563005485335617581),(172,572019281995890735),(173,572025879065714767),(174,414377898989232157),(175,12349235252),(176,1139536058171293783),(177,16913473660),(178,17113997364),(179,94569073385513),(180,8486470657787508711561),(182,120960709157009),(185,55531041890309),(186,1324114368627269641),(187,9408668234492180348968),(188,1117010368754524232),(189,15503515688),(190,1148544913740783751),(191,8523170473009814413467),(192,3726625148993387438100),(194,1035923583015108649),(195,16711983144),(197,1139528363938881564),(198,1139547611030266004),(201,69827377463343),(204,69827377856572),(205,5152328796552643804245937334165545),(206,101716705206312),(207,116011228922022),(208,572019281995743270),(209,1179677),(210,72846340889396799230509096),(211,77380586962747860722294825),(212,562996687296487477),(213,128105521225768),(214,1328598175166021636),(215,6789194543930004275240),(216,1144012173498171542),(217,1117010369560313872),(218,76473265985273360310304932),(219,1080961229026328617),(220,631419546256495281921452195974),(222,4686036000755170132021),(223,628948501844255396862519656521),(224,9445872508401713062089),(225,76170222351147474696445993),(226,38085074311363110877102110),(228,1139528367697166352),(230,463924642588205063),(231,62129655324689),(233,9445881522747390673058),(234,89070576279580),(235,14295793821),(236,102266259734690),(238,554003234219024457),(239,1117014217448464504),(240,9334975825542240157836),(241,572019281996005446),(242,1085478024404041873),(243,16912449588),(244,9445818460806326050952),(245,14631444681),(248,1139537163924963430),(249,1196166),(250,69219342092158518741409940),(252,2040039),(253,1121514518138241171),(254,77380661434351571055165597),(255,1085493418036633764),(256,122059549286545),(257,1117012568382251128),(258,68726724927508),(261,15503909071),(262,1153061709319823575),(263,631425288912419899384035377314),(264,138552828133500),(266,1148550410560438434),(267,8560118003802200670248),(268,131956899299543),(270,8855477605105967636676),(271,508967234589573165),(272,76775645059159007155069068),(273,16711753768),(276,1080974421555052690),(278,33853944789819433645621292),(280,277331515718263861816842534956),(281,4169419066555477917737),(282,16711622696),(285,32039153918680209994088487),(286,131955825385656),(287,140752186958037),(288,16712081448),(289,1085469776657268776),(290,572025879400980509),(291,77380587624862777383452792),(292,132503030833192),(294,1085447234185658408),(295,41875550220003123746487804135908474933),(296,9150666052579047833641),(297,1144030862041358423),(298,1139547059529613432),(299,8892371076208808493096),(303,15436218470),(304,572025876179558421),(305,1466420),(306,16712081637),(307,1144031967324389497),(310,963886878959804444),(311,9445818459157528158248),(312,8322211925),(313,14429913245),(314,128108608659496),(318,118210252128422),(320,132506789404712),(321,9445818463007228371120),(322,4612194980716322824252),(323,16644178040),(324,128108608430120),(325,8043744303019680432249),(326,1515560),(327,8855486620552901754921),(328,1148557008099885213),(329,68727664525357),(330,9408979020254428192974),(331,20937876514619370079784419947306139684),(337,56630687965263),(338,959335446885081129),(339,20771337592412197324946041076980236332),(340,8560194574893215694888),(341,572019281995980887),(343,14429601926),(344,67103426737412490719936669),(345,1044945625609961512),(346,9408956492909838049400),(347,118209446723624),(348,77078245412923038806556839),(349,572025877320769606),(350,16644276344),(351,140753663393937),(353,139103053660244),(354,8449599697538193727694),(355,1237078),(357,17114833115),(358,9408979020802505851037),(359,127008962560040),(360,328789163828887559),(363,10847149439983603220503),(364,2535581007851997329148947311476765),(366,139104395952273),(370,1507464),(371,1139536614236266646),(372,1148557009375387855),(375,9799016488),(376,12349227048),(377,62126568153133),(378,1004359347591594057),(379,140203907670235),(380,101165137272872),(381,14295408774),(383,8486470663288422318228),(384,9445818454210464374985),(385,454914145604149284),(393,1153060057300721820),(394,120960574963846),(396,136903493574804),(397,4685981958111545188425),(398,140204713058511),(403,7932775561465785278526),(404,68723436593172),(405,8449153783441192722449),(406,7674773355910401163398),(407,140203907539089),(408,463918595878494239),(409,117112150016204),(410,633902378470253124226024702114),(411,572025879736737840),(414,14227767325),(420,1035945576267456614),(421,76473081517822177854128181),(422,97926681115946059326627910),(423,3959857172),(425,109414159106183),(426,1148550411634417840),(429,125358554284229),(430,623988277988702333652834582581),(436,563009333156831302),(442,12027736550504854511622),(443,9445881516150320627874),(444,1153061708514443436),(445,9445881521099196694690),(448,17114325164),(450,1139548160853319900),(453,1035945575865450695),(456,1035945575462789254),(459,8117526714682196795433),(460,135120634614169604),(472,490925348289355796),(475,572025875709927444),(480,72845898136035275568423069),(481,69823015288863),(483,1139537163924217958),(485,32040297616812779986280454),(486,1139536064412590180),(487,15053020595190753755202),(491,62126568210473),(496,4612140932571314167849),(500,17114521747),(502,1144034166146474110),(503,14698602646),(506,9445881521099398504638),(507,1121528813132112079),(509,17181688013),(523,1144046259566682256),(526,16912613500),(527,572019280922140745),(528,9445795932904865898549),(529,140751246958737),(531,16711983305),(532,563009331076177940),(535,131406069620886),(549,7785255664718370193553),(550,56629546967087),(553,140754602877135),(570,628946084029563746231822835878),(579,139102583947294),(581,1134987380178100348),(582,2535578531065224425210870703341584),(586,68914527665196939723743260),(589,104466155356310),(590,1139528367697264668),(594,139104395796637),(596,2039932),(603,136349106503711),(607,7858875980883054469161),(609,414377900130246676),(611,122608030015634),(612,125353990062111),(613,15302000740),(622,9445849976657868464248),(623,572025879736918069),(624,9150157083690895114281),(629,120410818715796),(641,110016861775403971802210345),(651,262472003637517751443241058334),(652,131956228079773),(663,572019281995808830),(672,1117010369560412188),(674,15436906723),(676,1153061708447318161),(684,16107044893),(690,563012079989465129),(693,309519165997544756919495245870),(696,127008023134415),(710,68725651185684),(713,1148544363515273416),(717,121509860581523),(719,9408979020803646701620),(724,140753663336653),(729,138551150108725),(732,954848892909838389),(735,631419546256333135840313393314),(738,140754468692183),(739,9408884439714182652111),(740,118210721759383),(742,140204712845502),(767,2576175536713438509982320368795678),(776,15301640221),(778,13503584177088541343790),(779,262470492295739760873408970758),(782,62129655373872),(787,954864286542389301),(788,270245117720600596),(789,1080995317645164718),(791,968386083560800391),(793,9408924972660920287408),(795,125908377247892),(796,122060556312721),(805,16711860310),(807,138548129792031),(808,1116962534965837911),(809,14362280022),(824,117660092907572),(833,12684083248),(837,118209849376915),(839,3136315830036165345348),(846,623994323909329235074583462088),(848,1144052860663316666),(862,2515296119950599907164331102814244),(863,1085494519158907076),(865,117108525678728),(869,140204712976591),(891,17114800369),(894,563012079385419817),(899,1130521714037350462),(900,40134926172177),(902,1787965337157812228),(904,1751958533056086060),(907,1842008532686258180),(910,1148554259388268664),(911,269902968529932455462302138396),(918,118207835963539),(927,1144050653183541335),(931,1116972981668618360),(932,1080933737946808407),(937,3252519),(939,860284847150874779),(943,1783483730447679532),(946,1842030525603495980),(950,16711843924),(953,954832948380229716),(955,1144039658067099735),(956,680100174420918345),(957,37936372719621),(959,16643981329),(960,116561655931021),(961,1148557009844371528),(962,3318085),(968,572019281996005407),(972,14610298737421724516418),(975,2535563671855448907461402672087084),(981,2656412220204165152772),(982,77380661420770396583018518),(987,572013783363952671),(989,69824827088918),(991,9408979020801432109213),(992,4685981958111276752969),(994,14228316244),(997,2150098844208105591414070947512326),(1002,2040049),(1006,139647775719550),(1008,117657543163990),(1009,1751958533391613983),(1013,1044962122311213191),(1017,68723637919792),(1018,38085258972461381533925406),(1033,1144046262788145329),(1041,77380587498685011130130452),(1057,140754200338633),(1062,140203907580111),(1064,1153060607123661005),(1077,37480869800107259095023644),(1113,454900949786730537),(1115,132506654941319),(1119,138548934582325),(1120,1044962122512343215),(1122,2150098844208105591415719610859524),(1123,2150098844208105591415721020260358),(1127,136349240836216),(1131,1117012568181407864),(1161,68725181423645),(1167,16980582641),(1176,51133398310982),(1177,68725584339004),(1188,69827377741886),(1192,628943061603883818725048492073),(1194,13221773463),(1198,1071984270166614182),(1199,572024230469492798),(1201,16644235384),(1202,8117549263472565567628),(1203,51682885394454),(1206,314473646016437503046470615084),(1207,69827377725500),(1208,118211393167510),(1213,140204713033943),(1216,1153054010657964233),(1217,140204712624285),(1220,9445872513899338244253),(1223,968384434159239314),(1227,125908511432839),(1234,140753663393993),(1238,262470492037476332793191841836),(1241,454892702644117542),(1243,120960709206164),(1246,1031444175731146949),(1248,2089209),(1249,139102516387987),(1251,12415565864),(1256,20605326119331164229889256190315429929),(1258,140200551743650),(1263,116010826121366),(1264,139102919516314),(1274,14362001437),(1275,14362574934),(1276,110510986133649),(1277,138001461330070),(1278,69827377725493),(1279,454896551270432809),(1287,9150413809213103980664),(1294,9335097462319832735908),(1296,1139514621251829917),(1297,13825794191),(1304,139647641436191),(1308,9445818464106941382829),(1312,68727664943149),(1314,454914145604223049),(1326,508962286787174438),(1327,382843355278901268),(1333,69825297104947),(1334,68723436593188),(1335,117656267702335),(1337,1153061709319880894),(1340,68727664902197),(1341,7674638263315883761806),(1343,563000534983155732),(1346,2040040),(1355,2213848006566183337993),(1356,83018967040070),(1357,77077802650515274904338492),(1360,69827176570927),(1370,572024230469492830),(1375,17047216301),(1376,1044962122512515238),(1382,14430027923),(1383,139103052660764),(1392,314470321470415540720478142508),(1400,3394583760616297144391),(1401,69827377872990),(1403,140753663410383),(1405,140753663353039),(1413,70428452356703584194543766),(1414,572013783632502857),(1420,8707854109071897624645),(1422,8855473099851636269140),(1424,1044962122310688903),(1429,140202162569366),(1442,140202162667670),(1444,572019282331623472),(1445,131951059410985),(1447,563012082606874641),(1451,463926292795432998),(1452,1139540462862303355),(1453,69827377684511),(1462,69827377872958),(1463,77380661380303427791585442),(1498,382843355748802580),(1499,2150190453584585897409895756611588),(1500,1153061709319749822),(1502,8389492795),(1503,138003139313814),(1505,7584178224),(1517,572019281996062790),(1521,69825297080351),(1525,16912310332),(1526,572025879736918076),(1528,68725651243067),(1540,8389361723),(1544,59380540940324),(1560,463926291520200745),(1574,125352849211455),(1583,76473265944715673285705885),(1602,8117490733720443977873),(1605,130307430351045),(1615,7859258840736578420887),(1624,572025879736934494),(1625,16980582584),(1626,17114800312),(1634,454910296508121096),(1636,8486470663288422318217),(1638,563012082607030325),(1639,14899929298),(1640,118210789048486),(1643,633901773527669423098173825172),(1644,508963389319012425),(1656,120960709206212),(1664,140753663410377),(1665,563012082606710825),(1666,8449631216137508806790),(1668,2150190453584401461496005454520324),(1670,1148550411030593681),(1673,9445881521099398504670),(1676,120960709157065),(1680,14899929286),(1683,8523726907),(1707,29140413816852),(1709,139102516822173),(1711,131957436235919),(1714,140754468577468),(1720,14430101639),(1728,140204713033950),(1735,62129789599785),(1736,68726725247029),(1737,68723033915428),(1738,127008023060627),(1739,18279035132505849540092631231546671108),(1741,120960709206173),(1742,8892253978219175354504),(1745,9150634525732254580777),(1747,110510986133639),(1750,97867676172351),(1757,121504558719036),(1759,140204713017564),(1766,17114521798),(1768,1004372544080191591),(1775,495452590436966473),(1776,495452590638293065),(1778,2072825),(1781,17181671631),(1783,140754602918103),(1787,140753663410321),(1788,139102651064468),(1789,140753663393997),(1791,9445818460806795092077),(1800,311992929939422357805041467422),(1810,1139548160517439645),(1812,1153054010657841309),(1820,127008291610825),(1822,2576128491667288936085707345477676),(1824,1116979029250982008),(1830,8781695141205238923414),(1833,68726725238869),(1835,2028404386586195586886435954900998),(1837,32038674249289998237229062),(1841,14899929235),(1842,454892702778335252),(1847,122060220301447),(1848,14899929301),(1849,572024230469533775),(1858,572025879736934462),(1861,963883583378350217),(1864,454892702644117512),(1867,8389484597),(1868,122060556279953),(1874,454892702174257172),(1877,105010944245801),(1880,16912310325),(1881,3800484189480675614761),(1884,68726724976693),(1893,14429913224),(1900,139102651064516),(1901,999917327125627030),(1911,26391030702085),(1919,29140078370836),(1932,13429788191944442880044),(1939,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510930 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57641488bf02b9 0x23a19fc99703e5 0x2d457b88291c52 0x23e47d818111f6) (w 0x18643198a39041d 0x195c09d8da2841f 0xc209dc4450c3e 0x17c432a403189c6)) (q (w 0x16a400b4341889e 0xbba11fcafb047e 0x271c178434784d6 0x2bc23e801a85e3) (w 0xa340af82f08037 0x1bd4229829482bf 0xd5e1468eca85e3 0xb921acc3e905de))) (q (q (w 0x4bc0d9836180c2 0xc33b828d1076 0x109429b436d86b2 0x1bd414a897b09f2) (w 0x1ec40f42958a42 0xdbe4e3867080f7 0x7cc071805d01e9 0xdbe001836e80bb)) (q (w 0x395c16b81570359 0x199433081db04f2 0x35c06c833102ee 0xa343d6883901aa) (w 0xd9c45886f50d2a 0x33642b540d791da 0x1974330846714f2 0xd9c2268331060e)))) (q (q (q (w 0x29e431a8dde82af 0x55c32e86610fe6 0x23ec41c81578662 0x23b4458801101ae) (w 0x6b646c88f711e2 0xb8447d89831031 0x3040d682d305c6 0x8420d6c36d06b2)) (q (w 0x6b41ac82798172 0x7436342d78006 0xdc637d82e90bde 0x5c0ec82c913c1) (w 0xba401783710c42 0x5a0ecc5cd12f6 0xfec00b437189ee 0x148437d859315ee))) (q (q (w 0x184034824c86e7 0x19dc1bb812f0366 0xf02126c0110df6 0x7540bb826f06b6) (w 0x9340a9844f09ee 0x4437d828d1076 0xb5c1ac891304da 0xdba0bbc003035a)) (q (w 0x396a0bbc17706b2 0x2d5c16f82d50412 0x58406b80d91bc2 0xc74161807f0f5a) (w 0x23cc42f869502be 0x1bec41c88ed06ce 0x23406c80b081af 0x15cc010816b0412))))) (q (q (q (q (w 0x11a46c9827b1bbe 0xb8c19886650cc2 0x20e406b88fb02be 0x23cc31886c9051a) (w 0xd6447683671162 0x6b40bb88d911e2 0x23603283568043 0x5c29284ed0669)) (q (w 0x1bcc17482cd0f7e 0x35e174801c8163 0x81206cc12f1071 0xb920afc329045a) (w 0x5de0328161851a 0x820d6c12d0a81 0x1046e6402182ee 0xa9c32040418022))) (q (q (w 0x5a126ce530c3a 0x4427b84e701b6 0x36e29086fb1302 0x2c84023828d042d) (w 0x150c13a8ac10372 0x1bd4106426f82f6 0x3941468eda841b 0xe042df42a78a42)) (q (w 0xa34159801503da 0x1960bd828900ca 0xc5c177824304ad 0xa34726829901ba) (w 0x1864140817b12ba 0x5a121c01103db 0x83c2e38257889e 0x1bec2908d130cd2)))) (q (q (q (w 0x9241a0420f85ee 0x19a4373837b02a6 0xa0430c817b0b06 0xc48342498df6) (w 0x148437a81d28513 0xa66290821883a7 0x6b437a81fd01ed 0xa9c00886771072)) (q (w 0x3de1b6802102f6 0x2a403081d501d9 0x174c5a782050ff2 0x3b6082828d0022) (w 0x6e401f8047042d 0x5ec2a182751582 0x36440848540835b 0x23bc2e980ed040a))) (q (q (w 0xa9c07b88fb035a 0x19dc146806511b2 0x5ec1b688f70022 0x147414540658042) (w 0x840f6806481db 0x59414e40658022 0x8413189c702f6 0x80434e406580ca)) (q (w 0x20a448c832b100e 0x944474812d1d66 0x2124008898f0cee 0x14846e68ccf0cde) (w 0x3de03282f107d2 0x1bbc150821b0309 0xc142b2416586a6 0x19ac3398165035b)))))) (q (q (q (q (q (w 0x14846e68ccf01ca 0x3de03280f70373 0xac419280811005 0xc144ea82e3025e) (w 0x244c4228165104a 0x24ec335867308e2 0xbc46e68ccf01ca 0x19400880f70a42)) (q (w 0x2494170807a8103 0x594182856507ae 0x333c072866b0ce6 0x19449085211b9a) (w 0x174421040818102 0x1804182863d07ae 0x1bd411c8d811772 0x18f42e88dbe81ef))) (q (q (w 0x1bd411c8a730c02 0x19407b8523003a 0x17e421041ed920e 0x7b418289d507ae) (w 0x4437a80f702a6 0x236a0f6c065120e 0x14646c78e99086e 0x9342b5840d0c0a)) (q (w 0x4bc18583070366 0x8e448188b50cee 0x20ec4998003120e 0x80600180650692) (w 0x10dc205835102f1 0x363c228806b0ba2 0x1bc0d9824d0ad6 0xf94097830b060e)))) (q (q (q (w 0x148c0a985191076 0x23fc13689330402 0x244c17186fd0aca 0x19dc0f682110386) (w 0x8e41a48903116a 0x1940408003120e 0x3644206856a80df 0x6cc74c84cd0a32)) (q (w 0x19dc1858307025e 0x51446240818aca 0x13c1b283a2828b 0xae413e4179886e) (w 0x148410c806e8387 0x8062f98dbe83db 0xb4057812f0f55 0x29740d38823032e))) (q (q (w 0x80447f814f02e6 0x8e400180f702a6 0xc00e883b0dea 0xcb207bc6cb00ca) (w 0x204031815300d6 0xa40bc88db08ae 0x9342b58145081a 0xc2c1838f270366)) (q (w 0x9b43f9812f1266 0x19dc48980250dfa 0xb8c11c8903116a 0xc03780f70422) (w 0xc41d81ed00ca 0x3040f6828903da 0x1a6c2b8801680df 0x84c0db40818cd6))))) (q (q (q (q (w 0x5e6195883c81ef 0x59207bc0f70105 0x14845a28b2b0cd6 0x25ec21781d282cb) (w 0xc140e18164834f 0x19cc0d388fb0aca 0x1040728ccf0cd6 0x19429088f70022)) (q (w 0x148c076404180de 0x10400882911312 0x1b1a076c6950dea 0x17442eb8d0900aa) (w 0x30c429f8553003e 0x7f4478401f829e 0x65c054801f19ae 0x23bc0a78a5d1046))) (q (q (w 0x4b440c8acf01da 0x1bd445888f30022 0x20e403288f70472 0x1bc47d80c100de) (w 0x11a40a680ba803f 0x127c14b872504f6 0x49c18587e312ce 0x159437e82e30242)) (q (w 0x163c3f581f280ab 0x15441c40bb8a86 0x23b445888f30d92 0x7c03788f70082) (w 0x8e4037833d00ca 0x304032806f11ee 0x1062b280c0803f 0x53405b877b14bd)))) (q (q (q (w 0xc2c0a28f2680ab 0x65c103817480df 0x8b2076c14f1366 0x48635886af09aa) (w 0x1484375866b199d 0x596182801f0df6 0x5d6001801f04f2 0x1c1a486011b2d)) (q (w 0x1540a283f50dd2 0x48406086850cb6 0x7c37d83050c62 0xc1c0328003116a) (w 0x20ec18f8f270616 0x5c403740078006 0x3040b989b301da 0x2c7938753063e))) (q (q (w 0x1c032883b116a 0xc005817502ca 0x1bec2908b6e800f 0x1ac054811480ab) (w 0x6cc1368eff09ee 0x2e4097812d0182 0x20ec0a980650cee 0x76c02a86fb06ee)) (q (w 0x7c1828003000e 0xb8c06040078022 0xcbc4034055864a 0xb4c0ec8849025e) (w 0x1c00f8011064a 0x15400f800304f2 0xfec0404007800e 0x148437d8d130a42))))))) (q (q (q (q (q (q (w 0x1be1f4833e80ab 0x8c40c783630741 0x30240d48a6d07e6 0x24cc002822f177a) (w 0x196c0e6408185c6 0x2043af8121028a 0x94002822f044e 0xb6c5f8402585c6)) (q (w 0x2464058881c8103 0x96c1a286bc8163 0x53c4ff88b30cc6 0x22cc23e827e81db) (w 0x516171814f07c2 0x148403f8d0d100d 0x574273837080ff 0x4ec03f84cd01ae))) (q (q (w 0x8dc37d82250cee 0x7c10a800700ca 0x2c2037c06f0022 0x7c008806f0c22) (w 0x162c48c406f801a 0x1bc30c820f12f6 0x842037c01f0022 0x7c03788ff014a)) (q (w 0x3acc474406f8006 0x764414892501b6 0x18c407682d305c2 0x167c0f3407f844e) (w 0x19400f801100fe 0x1fe290806f000e 0x25ec474808f0181 0x1fc30c82f706aa)))) (q (q (q (w 0x7c37d82250a42 0x9e4037800700ca 0x1fda037c003003e 0x1ffa03fc01f065e) (w 0x18c403f8025065e 0x1940038237003e 0x17ac141402580de 0x85401280db103a)) (q (w 0x1c11280111226 0x2c037801f0df6 0x32012c00d0006 0x94032806f028a) (w 0x3402a801e801b 0x14e42118152801b 0x116c37d800313ee 0x19411b86770366))) (q (q (w 0x1e006801f000e 0x7c097832f0ff1 0x360038839000e 0x1fe400f86fb1bed) (w 0x2062012c007025e 0x1474145812d0846 0x4bc3fc80250a46 0x20e4003801f0df6)) (q (w 0x33a003c007001a 0x1e141a6400d85c6 0x6ec1188eb8803f 0x14847388006804b) (w 0x19605f87dc80ab 0x5ec0d2868b05dd 0x2544475406f8502 0x363c3fa856480ff))))) (q (q (q (q (w 0x7d40b381b4811f 0x1b1408d86690f02 0x2c60a78302814b 0x20fa037c01100dd) (w 0xab413940cf861e 0x36e1478a8481af 0x39407d86730141 0x1c0c11f40a1884e)) (q (w 0x1c0c180808a81f7 0xfdc381853b04ae 0x57617183c282a7 0x37ba0b2cc311235) (w 0x37ec00b41718df2 0x7e400780e682e7 0x63e266815282eb 0x6962238451002d))) (q (q (w 0xce44de8c311229 0x254678851f0a36 0xea0d3c01111ee 0x394156810d03f6) (w 0x69c74283050eda 0x26f448741a782a6 0x33c4681851f0a36 0x69c4788921012a)) (q (w 0x7e46f2816302a6 0x26f40b241538022 0x33c428f851b0672 0x54c47e8927012a) (w 0x256008817103f2 0x8d44db80c300b9 0xea02ec0950eda 0x3a14156830502ea)))) (q (q (q (w 0x37940b184d9104a 0x1364254403b831e 0x7e401d881f012b 0xec04a882a8077) (w 0x145a01dc4cd02e2 0x3a146588cd9061e 0x209440e80c50a7e 0x135440f88211056)) (q (w 0x58c45f84d9099e 0x90411a81871966 0x1402e81710076 0x133424c81f901ae) (w 0x14cc22d84b68077 0x14d4227809e80bb 0x45204ac701048e 0x2140758079038e))) (q (q (w 0x2160358d9d0072 0x283a0a9c22502b9 0x1ac0a98039010a 0x4cc25b893f108e) (w 0x148404f8941089e 0x17404a88470a3e 0xec266805d908e 0x14842708940810b)) (q (w 0x54e01d80851272 0x72c0e881b70071 0x46c04d84c71c82 0x13340a982d30232) (w 0x1ac28d8203010a 0x248a04dc03b013e 0x67402185870f22 0x224041832d0356)))))) (q (q (q (q (q (w 0x88404d806101ea 0x147c282820300d6 0x14844a088470a36 0x27c09980851272) (w 0x19ac71240858076 0x211c04284b68137 0x11c466740858076 0x14cc42384b70406)) (q (w 0x216266803b010a 0x211c25b806106ad 0xec04282bc80c3 0x21617586288077) (w 0x27e28d851f0589 0x4ce4b883ef002d 0x25520a9c0111441 0x4464f415d8022))) (q (q (w 0x5c60088c5e82cb 0x1d5a0bac0110b91 0x4407c418f8022 0x676008844a81f3) (w 0x7520d3c011131d 0x4400c41a98022 0x5fe008817e8033 0x6ba008c0110491)) (q (w 0x105c1c480f3013a 0x4ac423409d85de 0x1be146806e81e7 0x4ae2d0819b03fd) (w 0x3d407880bf05dd 0xbfc239819c81eb 0x25627c80948337 0x394423830f064d)))) (q (q (q (w 0x6ae49c89231282 0x6ac14a81b9127d 0x6ae03082bd1272 0xdcc171896f1281) (w 0xec0d58095127e 0x8c0ef4095857a 0xaf404a81ab00ba 0x23e42798d9a8047)) (q (w 0xb4c04d4095857a 0x26e05f832501d2 0x17cc04d86830149 0x39410583ef11ae) (w 0x8e404a8479122e 0x2504187893900c2 0x13e44238023041a 0x25401d80b1057a))) (q (q (w 0x2502030c06111ce 0x18449f89fd0532 0x9f2030c0230076 0x60c339866f08ea) (w 0x2fc72080e90712 0x17410581de812b 0x17601182bd00c2 0x235c201809503c1)) (q (w 0x365438284f91a32 0x7ac10e82bd09ba 0xa6402e80231c72 0x22dc46740618046) (w 0x8c02e8d9500c2 0x5bc08881948047 0x27c277801680bb 0x333448d40618a3e))))) (q (q (q (q (w 0x24f204ac2e312de 0x58c0c3809513fa 0xec65a82351966 0x58a04ac023046a) (w 0x2966f2809f93fa 0x502030c0611ce1 0x246c03080d70c4e 0xab46f281631a06)) (q (w 0x25404580df014a 0x2092045c03b0046 0x22c422812d01ae 0x28406d408b8046) (w 0x254011808b03f2 0x22c156823c8117 0x247c04f408b8046 0x23f4132807e812b))) (q (q (w 0x7e412080fb012a 0x16ac542407f8dee 0xec011808b00fe 0x1b42fb840a8047) (w 0x5040be88d68077 0x160a036c5430c6e 0x1fe2a1817b04ea 0x1a1c4b7871f0d5d)) (q (w 0xa741a382168117 0x256146828102f6 0x37ac428820308b9 0xbba04fc4f10a76) (w 0xaf407a82e501ba 0x1cfc13840a1851a 0x3c2052c0231212 0x58417780c301ba)))) (q (q (q (w 0x291448b40b1851a 0x118430d86570b16 0x30e09d80231212 0x6fc0208033127d) (w 0x239c050830f0a22 0x211c01189091282 0xb2c04f40d79272 0x7dc127409f8dea)) (q (w 0x674128835d12ca 0x1244275801900da 0x24fc6818917018e 0x13cc0eb80cd013e) (w 0x23e406b82bd020a 0x9ea036c9390142 0x6b4138409f84b2 0x29ec01c807881b7))) (q (q (w 0x4542d981ef00d2 0x86c02540698236 0x1d1c467862b1abe 0xe2c34d80fd0dde) (w 0x12e2998447034a 0x1e601182f51211 0x118403c89630095 0x248c097880501b6)) (q (w 0x35c02b8827108e 0x24e4011890900da 0x242025c0a111ce 0xe4415081850436) (w 0x3bc3a3805904d6 0x148c22380a90ef2 0x12c26685190b1a 0x248c06d812f100a)))))))) (q (q (q (q (q (q (q (w 0x239c02b882708c2 0x1b4138893901ae 0x211c05080231212 0x3aac04f82a08097) (w 0x233c07781830152 0x69434d80fd0e8e 0x12c09788050a66 0x209c13882e3108e)) (q (w 0x242403680d700ae 0x1e605089390046 0x2fc0c180090b11 0x1b6c03580691c82) (w 0x1c74291851d0a5a 0x20142a4805b00f2 0x340c48b8543025e 0x24e413888470096))) (q (q (w 0x1b40508057104e 0x258c06b80231212 0x18947558a9a8013 0x2426685190a46) (w 0x15c41382e30096 0x24e4036827101ae 0x2605080231212 0x1bec2d4871d1bed)) (q (w 0x1b605288f88097 0x64063819d0921 0x660668479020a 0x1dfc402806d057a) (w 0x26449f82e31b76 0x1b64a080090046 0x1bec3bf82bf1009 0x30a03cc00900da)))) (q (q (q (w 0xde43bf88050496 0x77c47c871d088a 0x1e426684f309ee 0x2415e806d0df6) (w 0x8a2004c0a111ce 0x9544e180cd12c6 0x1e6079882680db 0x24011806d127d)) (q (w 0x211c187804080db 0x28449c82bd00da 0x194449f40419282 0x24244a080410132) (w 0x1d408740418046 0x258c07740759c82 0x18c22b851900ea 0xec07b808880eb))) (q (q (w 0x3a6438e806b06a2 0xa1c22b806300ea 0xaf40368d03122e 0x10400480a11272) (w 0x16e40238da68077 0x101c1ff832d03ca 0x37dc3c183130e3a 0x2014031804b134a)) (q (w 0x2422a839500f2 0x11e020803b0df6 0x11c4d282b51a01 0x24020803b0df6) (w 0xee213891a8013 0x2d22020c1f90155 0x8e430182ab13a2 0x12e2548008808f))))) (q (q (q (q (w 0xab465a8bed124d 0x240fc8187121e 0xd843fe406d85c2 0x1d65ed883d025e) (w 0x174c1b081cf1011 0x61c65a80751236 0x240368367055a 0x2372036c0230ca6)) (q (w 0x1b403ac0c5030e 0x32c2036c2e10012 0x29fc04284db1c7a 0x3a14184830d04c2) (w 0x16417d407985c2 0x4c440482e5008a 0x2f0c03c82ad196a 0x1402b876d0082))) (q (q (w 0x8e400480230ca6 0x1062ac804b00da 0x2437f88430381 0x8c325805b0eda) (w 0x15e020800902c6 0x2202dc0230ca5 0x20f2036c0410446 0x104681812d084e)) (q (w 0x156403680570012 0x3a14187880a8083 0x20941568cb51056 0x10402581f9103e) (w 0x15ac5a440418012 0xc34184841f0a0e 0x12e11c87c11d0a 0x15e06683190921)))) (q (q (q (w 0x1db40b180cd0319 0x24011864b04e2 0x12441e406d8082 0x13cc02b800880f3) (w 0x38f455a40578082 0x22042c68709aa 0x20fa044c0570eda 0xa14487409196b6)) (q (w 0xb8c0fc88df030e 0x8d454c80f48133 0x22404c836708c2 0x24020806d00b6) (w 0x1b4171800900ea 0x7e4048405b82ee 0x8c329806d0012 0xc3c025883680eb))) (q (q (w 0x16c03680751d0a 0x12e0118653000a 0xb9203ac9c11095 0xab4022806500b2) (w 0x1d409789c11012 0x11602080090096 0x340c0fc8427121d 0x1452080848097)) (q (w 0x3a14184830d0d0e 0x1db4025896f1d2e 0x2cc01d404b85c6 0x340c02286530096) (w 0x104004802300b6 0x241a01dc05700da 0x1b401d80230e92 0x8c4e0893c8047)))))) (q (q (q (q (q (w 0xee2011c0090076 0x64c463403b83d2 0x243ea80228083 0x8e1e389248013) (w 0x11641480711035 0x2f8c188811f0581 0x12e34382db04b6 0x2b844d6844d16d9)) (q (w 0x56c58682bb076e 0xb9a02bc32906ce 0x26b202dced902ea 0x142c289886b0986) (w 0x3842032caa10daa 0xe6425084a308ce 0x81c0ca82d10736 0x23c0e284370876))) (q (q (w 0x3bbc2b286fd000a 0x4793406d8472 0x1544804001824e 0x1544854075924e) (w 0x15442540859286 0x1ac03440899076 0x1c441c4091802e 0xbac1d884288133)) (q (w 0x28629f8154813f 0x2c3402b81070115 0xb8c004800302b6 0x14c02e89ac80af) (w 0x9615d814b004a 0x940a78a6d0285 0xc586815b0576 0x4da012c3670012)))) (q (q (q (w 0xc116834d06d2 0x1d943c383670012 0x1f3c151801e80bb 0xac49885030462) (w 0x2400180811d72 0x14c0a5401f86ce 0xaec01280a10292 0x240018b0d02b6)) (q (w 0x18540ee402586ce 0xef401587db0d62 0xd9c00f805d0eca 0xd0c684401f804a) (w 0x7c6188b5713fe 0x9603d8924803f 0x2362015c2cf11dd 0x342029c8db04e2))) (q (q (w 0x14446d405d800e 0x236c02a88ea80a3 0x20ac02a881a8117 0x29600388fc8143) (w 0x57a020c2e30081 0x2e4485409f813e 0x2434537813c8157 0x240448180050022)) (q (w 0x241c05582e3120e 0x277c34580e88023 0x1bc146817b01ca 0x4c4012406f8022) (w 0xbe43ff80cf037a 0x1d4002828d01ca 0x4403780758012 0xa3416380f48023))))) (q (q (q (q (w 0x3132037c9f51036 0x1417181bd17da 0x334404e829e8167 0x39434582f9056e) (w 0x2402a828d02f6 0x1bc008863100ea 0x1be0ae80948023 0x2540cf80e10629)) (q (w 0xc14266828d02f6 0x1417181bd12de 0x3543dd884880eb 0x440388075012a) (w 0x4bc42240758012 0xa341b0809d9006 0x25203ac0750173 0x1d447b80c38f8a))) (q (q (w 0x1d600480110006 0x1072062c0330421 0x1c4059828d06c2 0x2ce03a80090022) (w 0x1b2424c84df0189 0x1d405988ef0022 0x1d600480110006 0x9c06e82ef02a1)) (q (w 0xa340bd8243012a 0x1d405c80278502 0x2ce00480110006 0x212441e8b4f106d) (w 0x3426440b98fd2 0xd840bb80b90c9e 0xc0528071051a 0x4403a80b30012)))) (q (q (q (w 0x1afc1998164801b 0xb3c04a806f0c36 0x52037c00d00fe 0x4a42158e8b1182) (w 0xa340bd807f059e 0x1bc00ac54304ea 0x4400680490932 0xc013406f8d92)) (q (w 0x9bc00a40278012 0x1240378027002b 0x9e0088499001a 0x30c00a88130551) (w 0xa340bd807f0856 0x1c13a85470056 0xc00680270012 0x3600884990012))) (q (q (w 0x34146836104bd 0x94a008c567001b 0x2400880b10042 0x1402b88d8802b) (w 0x34001817711e6 0x3600a80b10012 0x2364013c7b7090d 0x9c40088023002a)) (q (w 0x24058800d0422 0xa4c3b2400d82ee 0x1418780ff0096 0x240c41d80158d0e) (w 0xb8c0c986b109aa 0x84486868711da 0x24008800d0162 0x123403e83a08047))))))) (q (q (q (q (q (q (w 0x4d423e801b06d6 0x25b430683b7079e 0x236c0118af31962 0x1ac426a84cf02ee) (w 0xb8c4808903000a 0x84486868711da 0x3400480110162 0x8e24382108037)) (q (w 0x8ac0ac886b15e1 0xbcc4af823b0cba 0xc3c3c881a10a5e 0x23b40028023025a) (w 0x241c3018d271206 0x2434480801b0156 0x440588021001a 0x5dc029400d8012))) (q (q (w 0x3600d80b1001a 0xfcc18780151291 0x1a1c53c82e30d62 0x206425288f6802b) (w 0x171457d81728037 0x23400640218e02 0x440b482ee8047 0x341ab800d01ca)) (q (w 0x151433a400d8046 0x3411380928023 0xdd430b868e8047 0x144c28580ff0cba) (w 0x8243c986d70da6 0x2edc02783cb0e2e 0xc8c13b8191032e 0x2c00282df05aa)))) (q (q (q (w 0x2dc057830f001a 0x1e7c19b81208057 0xfcc2ff83090642 0x514499819912de) (w 0x8c00680050d0e 0x1401188c68097 0x26da027c00d1dfe 0x321400b405789e6)) (q (w 0x10240b8406f82da 0x131c00981cb03a2 0x19c0078d711cde 0x13e408d811700de) (w 0x34841af8036801f 0x62428281250246 0xde18783250daa 0x1c14350812b0021))) (q (q (w 0x4600680090cee 0x129403d81e30139 0x11cc053835f0022 0x14145668d9504d6) (w 0x1dc27b82af0a76 0x4cc4fc805f03d6 0x3bc1f7810500aa 0x166a008c0e50012)) (q (w 0x66c245806f0416 0xfbc424812f100e 0xb8c16980e501de 0xfbc00682d3001e) (w 0x9fa007c0e501de 0x1264005804f006e 0xde006827b0cbe 0x122c105859b0121))))) (q (q (q (q (w 0x5440381a50336 0xfbc24c800b025e 0x3c01180e501de 0x52402540678022) (w 0x2c03388391092 0x34007804d0932 0x39407780570022 0x3b41c287fc8097)) (q (w 0x1a8c00687f91696 0x3b42a1891480cf 0x23dc13584730cea 0x66c02c82dd055e) (w 0x1c1c19283d700ce 0x15c077830f025e 0x44007802301ca 0x12c27c86a3001a))) (q (q (w 0x27ec1c2884480af 0xc1441e816b0656 0x8dc1928e91032a 0xf5a033c009001a) (w 0x9ac396817f1b5a 0xb7415782fd108a 0x1fa40cd805900de 0x13e402b883700ce)) (q (w 0xfbc008800f0096 0x3407280ef009a 0x1544fc8a30801f 0x39400484990112) (w 0x1ae458c4011801e 0xd7c03780690742 0x2b342cd806b0846 0x16410582af002e)))) (q (q (q (w 0x4bc40483ed0336 0x126404480110116 0x1341f7800900aa 0x3e00780e501de) (w 0x24641878a6b1cc9 0x2f42828e251092 0x265c3178d21177e 0x38c006805f034e)) (q (w 0x126c081401183e6 0x1c14511824b031e 0x108c04180390232 0x4bc40381a500d6) (w 0x2402a86771092 0x38c1f7801309ee 0x17cc04d404b9ae2 0x60419387fd004a))) (q (q (w 0x4bc3fb87f91006 0x1040668105061e 0x1c045a58eff000a 0x38c1f780131aca) (w 0x2c02782d31ae2 0x7cc01480a90932 0x5e2012c00d017e 0x20e43f488450302)) (q (w 0x1c040668025106e 0x38c1f780131aca 0x2c02782d31ae2 0x7cc01480a90932) (w 0x96004800d017e 0x1cc08181cb036d 0x1ac04180390232 0x35943808025034a)))))) (q (q (q (q (q (w 0x3ac00984f70096 0xb4c008827307de 0x3bfc0058041009e 0x2a424c800d000a) (w 0x7cc0718d710052 0x36b2008c00f017e 0x89407c87f304d2 0x20c01c87051446)) (q (w 0x20241f6806b0846 0x15433b8085025e 0x2424c80110112 0xfbc009827301d6) (w 0x2fc0f98d7101c6 0x17e47124025801e 0x1cc5df8153036e 0x1ac04180390086))) (q (q (w 0x84097880907da 0x3ac00984f7004a 0x44044827307de 0x2402a8499001a) (w 0x2fc0f980e31ae2 0x54414400f801e 0x4645f8023025a 0x20f407283ef00c1)) (q (w 0x25bc41c84cd072e 0x4440588491226 0x34005800f117e 0x15ec50e40218932) (w 0xa8440e81670afa 0xb2466280170396 0xd7c28f8cc90202 0x398c13584730e5a)))) (q (q (q (w 0x16440b81f3159a 0x3bc4fc8819009a 0x3941f7800d1bf2 0x324193881e804b) (w 0x4cc2dc802f104a 0x322c051402f821a 0x16e40098ed900c2 0x4e07283ef1ae2)) (q (w 0x11cc28f8d050ce9 0xe65668e6304d6 0x20640c0881d01a6 0xbc40b801305f6) (w 0x9405480e50e0e 0x4b4187812f0fce 0x59c50e4013801a 0x60400b8abf103a))) (q (q (w 0x147c14d8b0b0afa 0x9ac239868b1032 0xbec5668e6301ce 0x18c02c81f3102e) (w 0x2402a800d01d6 0xbe05480e507de 0xb4c1928a97006d 0x94054802f0026)) (q (w 0x4b4187812f0fce 0x4e0078021001a 0x1cb401c86990201 0x20f401489f903e6) (w 0x20e405a8ea50f96 0xfbc00680051bf2 0x9640582e101ca 0x18e441f8dd11089))))) (q (q (q (q (w 0xd441a581ff003a 0x211200ec9710266 0x3c6416e89ad1ce6 0x4e419d84cd09a2) (w 0x20e400e8837176a 0x197c0a3805b0f8e 0x355c13f883d0e22 0x2a4752834f1dfe)) (q (w 0x8c09887e9004a 0x394009880b05c2 0x1400580210d46 0x2e0078499001a) (w 0x2c044812d0141 0x2e00780090932 0x2441d80711091 0x1e441b400f8016))) (q (q (w 0x2c05589068027 0x86097800e803b 0x356c163819d0ff6 0x23b448580cd018e) (w 0x4b400740238016 0x23b4011881b001f 0x2ec0f840238016 0x3bc28280bf0f22)) (q (w 0x2c02e8e9900c6 0x192012c4f90012 0x14c015803516b2 0xb4c16a82c7004a) (w 0x4bc1eb82f30392 0x1744818005061e 0x7400680090472 0x8c23c849d09f2)))) (q (q (q (w 0x11e4243800b1216 0xa6005890b0046 0x3a643cc80ad00a5 0x1414289850b10d6) (w 0xc3c09780870392 0x127427c805d000a 0x53c0cb802d0466 0x2c23c8a5d0472)) (q (w 0xf34243800d0012 0x2c48589030052 0x74004802308f2 0x242c01184790196) (w 0xf40d8401d8016 0x674361884d06ba 0xb1c33983330fc2 0x2c31b8491018e))) (q (q (w 0x8e27981d7019a 0x44a014c2a50019 0x72c0be810304a2 0x6746f5835d0e0a) (w 0xb1c33783330fc2 0x8c24880c709d6 0xa447f80490c6e 0x19dc06681d709e6)) (q (w 0x74351800d0012 0x20ea011c00b1036 0x741718193002a 0x8c00382671206) (w 0x2c4fa800b0012 0x1c40108806802b 0x13cc00c8009002a 0x76004800b008a))))))))) (q (q (q (q (q (w 0x1ffa00cc4f30031 0x2d2c3fb801f027e 0xc141928237044e 0xfc01e81db0542) (w 0x6433986c306ba 0x26f424881a903e6 0x75c27980c709d6 0x347588005019a)) (q (w 0xb8c004801500e2 0x202a00cc049003a 0x5a00fc019025e 0x1bec08e85a90062) (w 0x20ac008880a802f 0x7c3f3845b002e 0x1c47588019104a 0x132c008c009002a))) (q (q (w 0x6600e800d054a 0x6422d80170eed 0x541528011122a 0x1b0a008c01d001a) (w 0x6a40f98673012e 0x33400480c70922 0x442b2830509e6 0x200cc00d003a)) (q (w 0x159437e800502ae 0x202c000c015001a 0x6424a8049102e 0x34758801d0022) (w 0x46004801500e2 0x42404f400f801e 0xbb44b7819309b6 0x12fc09680128033)))) (q (q (q (w 0x34008800f05da 0xcdc18482d88027 0x14122896f0326 0x3411c856505da) (w 0x7e0968010803b 0xbb425f80191096 0x66008800f001a 0x5a010c1a30021)) (q (w 0x5e00c802108b6 0x5e00b801f1089 0x453f808100d9 0x1c400682ed17d6) (w 0x740098009002a 0x660088017001e 0x81c3cc82d10e19 0x23c0e2825d086e))) (q (q (w 0x4240a6834f1aae 0x6426984db0216 0x42b28239003a 0x5c37e8013000a) (w 0x4400782ed17d6 0x2400a8071001a 0x724031803a8003 0x6c2d084550262)) (q (w 0x23dc380800b00a2 0x2400a80030002 0xcc0138348801f 0x1c47e800b001e) (w 0x54001800111f6 0x32c00d400f8012 0xc000800b00a2 0x37fa008c009002a))))) (q (q (q (w 0x7246f08c1108b6 0xcc38483491b46 0x23bc0a78011072a 0x19dc47b8701001e) (w 0x23ec003800d0016 0x2400a80030002 0xc00080d8801f 0x92008c009002a)) (q (w 0x440e480990f8a 0x2c028800f0316 0x54001800111f6 0x23ec00580cb0012) (w 0x2400a80030002 0x11c331821e8023 0x107c1a48b1d0636 0x142a380110066))) (q (q (w 0x1c47e800d0016 0x54001800111f6 0x4600786310012 0x14288830f010d) (w 0x53c007800711fa 0x54001801111de 0x121c00680010012 0xc00088fb0016)) (q (w 0x23f43b98009002a 0x540018001000e 0xc10012 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h66 h76 h79 h91 h108 h112 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3913,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1130 21),(R u101 Z1937 101),Z2806⟩,⟨⟨(R Z400 u80 80),Z4024,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1325,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4126,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R Z1548 u96 96),Z2375,(R u112 Z3304 112)⟩,⟨Z981,Z1801,(R Z2641 u123 123),Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),(R u101 Z1985 101),Z2841⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u91 Z1393 91) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3155⟩,⟨⟨(R u16 Z730 16),Z4150,(R u16 Z730 16),(R u16 Z730 16)⟩,(R u32 (R u16 Z1614 16) 32),(R u112 Z2414 112),Z3357⟩,⟨Z1022,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2685,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3975 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R Z2035 u48 48),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z488 76),Z4091,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1470 u157 157),(R u101 Z2304 101),(R Z3206 u122 122)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4166,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1727,Z2511,Z3475⟩,⟨(R u21 Z1052 21),(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),Z3769⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3998,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1256 u27 27),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z4108,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,(R u32 Z1512 32),(R Z2353 u48 48),Z3252⟩,⟨Z922,Z1770,(R Z2591 u122 122),Z3522⟩,⟨(R u21 Z1080 21),(R u101 Z1901 101),Z2776,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3917,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1142 21),(R u101 Z1941 101),Z2814⟩,⟨⟨(R Z405 u80 80),Z4029,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1338 u122 122),Z2150,(R u57 Z3111 57)⟩,⟨⟨(R u16 Z684 16),Z4130,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u32 Z1557 32),Z2395,Z3318⟩,⟨Z990,Z1811,(R Z2646 u123 123),Z3642⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z1188,(R u101 Z1995 101),Z2851⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,(R u91 (R u76 Z1428 76) 91),(R (R Z2219 u108 108) u123 123),Z3168⟩,⟨⟨Z736,Z4154,Z736,Z736⟩,(R u37 (R u1 Z1666 1) 37),(R Z2434 u79 79),Z3417⟩,⟨Z1028,Z1847,Z2689,Z3743⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3979 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R u112 Z2048 112),Z2893⟩,⟨⟨Z495,Z4095,Z495,Z495⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3211⟩,⟨Z894,Z1734,Z2547,Z3493⟩,⟨(R u85 Z1061 85),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),Z3811⟩⟩,⟨⟨⟨Z287,Z4007,Z287,Z287⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨(R u91 Z558 91),Z4112,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1517,Z2361,(R Z3259 u123 123)⟩,⟨(R Z932 u66 66),Z1774,Z2606,Z3557⟩,⟨(R u21 Z1086 21),(R u37 Z1907 37),Z2791,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),(R u37 Z1960 37),Z2827⟩,⟨⟨(R u1 Z414 1),Z4033,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1372 91),(R (R Z2166 u108 108) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z716,Z4142,Z716,Z716⟩,Z1569,Z2401,Z3323⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1815,Z2677,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3964 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R u101 Z2000 101),Z2859⟩,⟨⟨Z476,Z4081,Z476,Z476⟩,(R u76 Z1436 76),Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4158,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,(R u101 (R u65 Z1692 65) 101),(R u112 (R Z2482 u108 108) 112),Z3424⟩,⟨Z1037,Z1863,Z2693,Z3749⟩⟩,⟨⟨⟨Z157,Z3983,Z157,Z157⟩,(R Z1230 u96 96),(R u112 Z2052 112),Z2907⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,Z1496,Z2336,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z899,Z1750,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3500⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),Z2753,Z3817⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4012,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1293,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4117,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,Z1532,(R u112 Z2367 112),Z3291⟩,⟨Z946,Z1787,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3606⟩,⟨(R u85 Z1105 85),(R u37 Z1912 37),Z2795,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3950,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u85 Z1167 85),(R u37 Z1971 37),Z2837⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u91 Z1389 91) u123 123),Z2170,(R u121 Z3138 121)⟩,⟨⟨(R Z721 u80 80),Z4146,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u91 Z1597 91),(R Z2406 u48 48),Z3328⟩,⟨Z1016,Z1822,Z2681,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3970 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1200 32),Z2018,Z2875⟩,⟨⟨(R Z480 u12 12),Z4087,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1452 21),(R u37 Z2287 37),Z3199⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4162,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1712,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3430⟩,⟨(R u21 Z1044 21),(R Z1869 u108 108),Z2697,Z3755⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3991,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1235,Z2056,Z2911⟩,⟨⟨Z530,Z4103,Z530,Z530⟩,(R u32 Z1504 32),Z2348,Z3241⟩,⟨Z904,(R Z1761 u66 66),Z2579,Z3506⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2767,Z3824⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4020,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2117,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z642 u5 5),Z4121,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1544,(R u112 Z2371 112),(R u112 Z3296 112)⟩,⟨(R u91 Z970 91),Z1797,Z2627,Z3612⟩,⟨(R u85 Z1109 85),(R u101 Z1932 101),Z2799,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3914,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1131 21),(R u101 Z1938 101),Z2811⟩,⟨⟨(R Z401 u80 80),Z4026,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1328,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4127,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1550 u96 96),Z2380,(R u112 Z3307 112)⟩,⟨(R u91 Z982 91),Z1808,(R Z2642 u123 123),Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,(R u101 Z1986 101),Z2842⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1422 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158⟩,⟨⟨(R u16 Z731 16),Z4151,(R u16 Z731 16),(R u16 Z731 16)⟩,(R u32 (R u16 Z1620 16) 32),(R u112 Z2416 112),Z3359⟩,⟨Z1025,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2686,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R u112 Z2042 112),Z2887⟩,⟨⟨(R u76 Z489 76),Z4092,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1475 85),(R u101 Z2310 101),(R Z3207 u122 122)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4167,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1728,(R u121 Z2516 121),Z3488⟩,⟨(R u21 Z1057 21),(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37),Z3773⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4002,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 (R u91 Z1265 91) 121),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z547 76),Z4109,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u32 Z1513 32),(R u112 Z2356 112),Z3253⟩,⟨Z924,Z1771,(R Z2592 u122 122),Z3524⟩,⟨(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z2777,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3940 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1144 21),Z1957,Z2815⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,(R Z1339 u122 122),Z2152,(R u57 Z3112 57)⟩,⟨⟨(R u16 Z687 16),Z4131,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u32 Z1561 32),Z2398,Z3319⟩,⟨Z992,Z1812,Z2674,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3960,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1191 32),(R u101 Z1996 101),Z2855⟩,⟨⟨Z465,Z4049,Z465,Z465⟩,(R u91 Z1429 91),(R (R Z2220 u108 108) u123 123),Z3178⟩,⟨⟨(R u16 Z779 16),Z4155,(R u16 Z779 16),(R u16 Z779 16)⟩,(R u37 (R u1 Z1672 1) 37),(R u112 Z2464 112),Z3418⟩,⟨Z1033,Z1850,Z2690,Z3745⟩⟩,⟨⟨⟨Z139,(R Z3980 u79 79),Z139,Z139⟩,Z1224,Z2049,Z2896⟩,⟨⟨(R u76 Z497 76),Z4096,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1488 85),Z2325,Z3225⟩,⟨Z896,Z1735,Z2548,Z3495⟩,⟨(R u85 Z1062 85),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101),Z3813⟩⟩,⟨⟨⟨Z288,Z4008,Z288,Z288⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z605 76),Z4113,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1518,Z2362,(R Z3260 u123 123)⟩,⟨Z936,Z1775,Z2610,Z3559⟩,⟨(R Z1102 u150 150),(R u37 Z1908 37),Z2792,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1158 85),(R u37 Z1961 37),Z2829⟩,⟨⟨(R u1 Z417 1),Z4036,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1375 91),(R (R Z2167 u108 108) u122 122),Z3129⟩,⟨⟨(R Z718 u80 80),Z4143,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1573,Z2402,Z3325⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1817,Z2678,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3967 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1197 32),Z2009,Z2862⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,(R u76 Z1440 76),(R u37 Z2278 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R (R u16 (R Z799 u12 12) 16) u48 48),Z4159,(R (R u16 (R Z799 u12 12) 16) u48 48),(R (R u16 (R Z799 u12 12) 16) u48 48)⟩,(R u101 (R u65 Z1698 65) 101),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3425⟩,⟨Z1038,(R Z1865 u108 108),Z2694,Z3752⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R Z1232 u96 96),Z2053,Z2908⟩,⟨⟨(R Z510 u66 66),Z4100,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1500,Z2339,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z900,Z1752,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3501⟩,⟨(R u85 Z1068 85),(R u101 Z1890 101),Z2764,Z3820⟩⟩,⟨⟨⟨Z332,Z4014,Z332,Z332⟩,Z1294,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4118,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1533,(R u112 Z2368 112),Z3292⟩,⟨(R Z957 u27 27),Z1788,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3608⟩,⟨(R u85 Z1106 85),(R u37 Z1913 37),Z2796,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),(R u37 Z1972 37),Z2838⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u91 Z1390 91) u123 123),Z2188,(R u121 Z3143 121)⟩,⟨⟨(R Z723 u80 80),Z4147,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R Z1603 u79 79) u96 96),(R u112 Z2409 112),Z3351⟩,⟨Z1019,Z1825,Z2682,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3971 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,Z2023,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z481 u12 12),Z4088,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u21 Z1456 21),(R u37 Z2290 37),Z3200⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4163,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1723,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3447⟩,⟨(R u21 Z1046 21),(R Z1870 u108 108),Z2698,Z3756⟩⟩,⟨⟨⟨Z174,Z3992,Z174,Z174⟩,(R u57 Z1242 57),(R u112 Z2057 112),(R u57 Z2923 57)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4104,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,Z1507,Z2349,Z3245⟩,⟨Z906,(R Z1762 u66 66),Z2586,Z3517⟩,⟨Z1076,(R u101 Z1895 101),Z2768,Z3825⟩⟩,⟨⟨⟨Z353,Z4021,Z353,Z353⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2124,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z650,Z4122,Z650,Z650⟩,Z1545,Z2372,(R u112 Z3298 112)⟩,⟨(R u91 Z971 91),Z1798,Z2630,Z3613⟩,⟨(R u85 Z1111 85),(R u101 Z1933 101),Z2802,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1133 21),(R u101 Z1939 101),Z2812⟩,⟨⟨(R Z403 u80 80),Z4027,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1336 u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1553,Z2382,(R Z3312 u96 96)⟩,⟨Z985,Z1809,(R Z2644 u123 123),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3957,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R u101 Z1987 101),Z2849⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 (R u76 Z1423 76) 91),Z2214,Z3166⟩,⟨⟨(R u16 Z733 16),Z4152,(R u16 Z733 16),(R u16 Z733 16)⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2420,Z3412⟩,⟨Z1026,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2687,Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3977 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u112 Z2045 112),Z2888⟩,⟨⟨Z491,Z4093,Z491,Z491⟩,(R u85 Z1481 85),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,Z2537,Z3489⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37),Z3774⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4004,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z4110,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,(R u32 Z1515 32),(R u112 Z2358 112),Z3257⟩,⟨Z927,Z1772,(R Z2593 u122 122),Z3525⟩,⟨(R u21 Z1083 21),Z1905,Z2778,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1154 u151 151),Z1958,Z2823⟩,⟨⟨(R u1 Z408 1),Z4031,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1340 u122 122),Z2161,(R u57 Z3117 57)⟩,⟨⟨(R Z696 u142 142),Z4132,(R Z696 u142 142),(R Z696 u142 142)⟩,(R u32 Z1562 32),Z2399,Z3321⟩,⟨Z995,Z1813,Z2675,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3962 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1192,(R u101 Z1997 101),Z2856⟩,⟨⟨Z466,Z4079,Z466,Z466⟩,(R u91 (R u76 Z1430 76) 91),(R (R Z2221 u108 108) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4156,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,(R u37 (R u1 Z1677 1) 37),(R u112 Z2469 112),Z3420⟩,⟨Z1034,Z1851,Z2691,Z3746⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z1227,Z2050,Z2903⟩,⟨⟨(R u76 Z498 76),Z4097,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1490 85),Z2329,Z3227⟩,⟨Z897,Z1737,Z2551,Z3496⟩,⟨(R u85 Z1064 85),(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101),Z3814⟩⟩,⟨⟨⟨Z293,Z4009,Z293,Z293⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4114,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1519,Z2365,(R Z3262 u123 123)⟩,⟨Z942,Z1782,Z2613,Z3560⟩,⟨(R u85 Z1103 85),(R u37 Z1910 37),Z2793,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z2830⟩,⟨⟨(R u1 Z420 1),Z4037,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1381 91),(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨⟨(R Z719 u80 80),Z4144,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1579 u27 27),(R Z2403 u48 48),Z3326⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1818,Z2679,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3968 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1198,Z2011,Z2863⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,Z1447,(R u37 Z2284 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z830,Z4160,Z830,Z830⟩,(R u101 (R u65 Z1703 65) 101),(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3427⟩,⟨Z1039,(R Z1866 u108 108),Z2695,Z3753⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3989,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1233 u96 96),(R u112 Z2054 112),Z2909⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R u32 Z1501 32),Z2346,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z901,Z1755,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3503⟩,⟨(R u85 Z1069 85),(R u101 Z1891 101),Z2765,Z3821⟩⟩,⟨⟨⟨Z333,Z4016,Z333,Z333⟩,Z1296,(R u121 Z2109 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4119,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,Z1536,(R u112 Z2369 112),(R u112 Z3293 112)⟩,⟨(R Z962 u27 27),Z1791,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3610⟩,⟨(R u85 Z1107 85),(R u37 Z1914 37),Z2797,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1169 85),(R u37 Z1974 37),Z2839⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u91 Z1391 91) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨⟨(R u16 Z725 16),Z4148,(R u16 Z725 16),(R u16 Z725 16)⟩,(R u32 Z1608 32),(R u112 Z2411 112),Z3352⟩,⟨Z1020,Z1831,Z2683,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3973 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1202 32),Z2030,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z482 u12 12),Z4089,(R Z482 u12 12),(R Z482 u12 12)⟩,(R u21 Z1458 21),(R u37 Z2291 37),Z3204⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4164,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1724,Z2488,Z3471⟩,⟨(R u21 Z1048 21),(R u37 Z1873 37),Z2699,Z3757⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3994,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1245 57),Z2060,(R u57 Z2924 57)⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4106,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,Z1510,(R Z2350 u48 48),Z3246⟩,⟨Z908,(R Z1763 u66 66),(R Z2588 u122 122),Z3519⟩,⟨(R u21 Z1077 21),(R u101 Z1896 101),Z2770,Z3854⟩⟩,⟨⟨⟨(R u16 Z371 16),Z4022,(R u16 Z371 16),(R u16 Z371 16)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2135,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z651,Z4123,Z651,Z651⟩,Z1546,Z2373,Z3301⟩,⟨Z972,Z1799,Z2636,Z3632⟩,⟨(R u85 Z1112 85),(R u101 Z1934 101),Z2803,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1140 21),(R u101 Z1940 101),Z2813⟩,⟨⟨(R Z404 u80 80),Z4028,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1337 u122 122),Z2148,(R u57 Z3106 57)⟩,⟨⟨(R u16 Z683 16),Z4129,(R u16 Z683 16),(R u16 Z683 16)⟩,(R u32 Z1556 32),Z2394,Z3317⟩,⟨Z989,Z1810,(R Z2645 u123 123),Z3641⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3958,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u32 Z1187 32),(R u101 Z1988 101),Z2850⟩,⟨⟨Z455,Z4047,Z455,Z455⟩,(R u91 Z1424 91),(R (R Z2217 u108 108) u123 123),Z3167⟩,⟨⟨(R u16 Z734 16),Z4153,(R u16 Z734 16),(R u16 Z734 16)⟩,Z1659,Z2425,Z3415⟩,⟨Z1027,Z1845,Z2688,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R u112 Z2046 112),Z2891⟩,⟨⟨Z492,Z4094,Z492,Z492⟩,(R u85 Z1482 85),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨Z883,Z1732,Z2541,Z3491⟩,⟨(R u85 Z1060 85),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u91 Z554 91),Z4111,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u32 Z1516 32),(R u112 Z2359 112),(R Z3258 u123 123)⟩,⟨(R Z930 u66 66),Z1773,Z2594,Z3550⟩,⟨(R u21 Z1085 21),(R u37 Z1906 37),Z2790,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),(R u37 Z1959 37),Z2824⟩,⟨⟨(R u1 Z411 1),Z4032,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1368 91),(R (R Z2164 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z715,Z4141,Z715,Z715⟩,(R u32 Z1563 32),Z2400,Z3322⟩,⟨Z1001,Z1814,Z2676,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3963 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1193 32),(R u101 Z1998 101),Z2858⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,(R u76 Z1434 76),(R Z2222 u123 123),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4157,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,(R u37 (R u1 Z1678 1) 37),(R u112 Z2475 112),Z3422⟩,⟨Z1036,Z1854,Z2692,Z3747⟩⟩,⟨⟨⟨Z151,Z3982,Z151,Z151⟩,(R Z1229 u96 96),(R u112 Z2051 112),Z2906⟩,⟨⟨(R u76 Z501 76),Z4098,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1493 85),Z2335,Z3231⟩,⟨Z898,Z1749,Z2560,Z3498⟩,⟨(R u85 Z1065 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4010,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1288,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4116,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1525,(R u112 Z2366 112),(R Z3263 u123 123)⟩,⟨Z943,Z1785,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3599⟩,⟨(R u85 Z1104 85),(R u37 Z1911 37),Z2794,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z2832⟩,⟨⟨(R Z429 u137 137),Z4038,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u91 Z1384 91),(R (R Z2169 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z720 u80 80),Z4145,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u91 Z1592 91),(R Z2404 u48 48),Z3327⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1819,Z2680,Z3663⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z3969 u79 79),(R Z113 u131 131),(R Z113 u131 131)⟩,(R u32 Z1199 32),Z2017,Z2869⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,(R u21 Z1449 21),(R u37 Z2285 37),Z3186⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1704 65) 101),(R u112 (R Z2485 u80 80) 112),Z3428⟩,⟨Z1040,(R Z1868 u108 108),Z2696,Z3754⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3990,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1234 u96 96),(R u112 Z2055 112),Z2910⟩,⟨⟨Z525,Z4102,Z525,Z525⟩,(R u32 Z1503 32),Z2347,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z903,(R Z1760 u66 66),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3505⟩,⟨(R u85 Z1073 85),(R u101 Z1892 101),Z2766,Z3823⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4017,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1305,Z2112,Z3052⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4120,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1543,(R u112 Z2370 112),Z3295⟩,⟨(R u91 Z967 91),Z1796,Z2626,Z3611⟩,⟨(R u85 Z1108 85),(R u37 Z1915 37),Z2798,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),(R Z1983 u167 167),Z2840⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u91 Z1392 91) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨⟨(R u16 Z728 16),Z4149,(R u16 Z728 16),(R u16 Z728 16)⟩,(R u32 (R u16 Z1609 16) 32),(R u112 Z2413 112),Z3353⟩,⟨Z1021,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2684,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1205,(R Z2033 u48 48),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z486 76),Z4090,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1462 21),(R Z2299 u173 173),(R Z3205 u122 122)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4165,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1726,(R u57 Z2490 57),Z3473⟩,⟨(R u21 Z1050 21),(R u37 Z1874 37),Z2700,Z3765⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3996,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1254 57),Z2064,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z542 76),Z4107,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u32 Z1511 32),(R Z2351 u48 48),Z3247⟩,⟨Z920,Z1765,(R Z2589 u122 122),Z3521⟩,⟨(R u21 Z1078 21),(R u101 Z1898 101),Z2771,Z3866⟩⟩,⟨⟨⟨Z372,Z4023,Z372,Z372⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4125,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R Z1547 u96 96),Z2374,(R u112 Z3302 112)⟩,⟨(R u91 Z980 91),Z1800,Z2639,Z3633⟩,⟨Z1129,(R u101 Z1936 101),Z2804,Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
