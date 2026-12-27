import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288702993) (lf 17114603743) (lf 3424613)) (node (lf 7674638256168252850312) (lf 4094009373) (lf 1941739) (lf 136349643374616)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 17114833147) (lf 138550545711156)) (node (lf 100617059377319) (lf 679955) (lf 3309861) (lf 139654889193596))) (node (node (lf 4630814725) (lf 92484965266054652776169490) (lf 123709890961617) (lf 3408249)) (node (lf 3557007381) (lf 1135011022429847708) (lf 9298226494919463764140) (lf 11274616867)) (node (lf 6509830173) (lf 1679555) (lf 1153060609606910172) (lf 15033983072)) (node (lf 792726454291169416) (lf 14967038151) (lf 3391797) (lf 792726454291169416))) (node (node (lf 13355786375) (lf 103366241058964) (lf 59930162274341) (lf 3441023)) (node (lf 14429659271) (lf 17114325167) (lf 17248936113) (lf 15436374118)) (node (lf 319523) (lf 14832738501) (lf 17249067261) (lf 126458199326806)) (node (lf 4094042157) (lf 16846119067) (lf 3547567) (lf 4094042157))) (node (node (lf 84122371432581) (lf 12685107355) (lf 130857387475110) (lf 138548129792016)) (node (lf 14563877013) (lf 1613893) (lf 1859763) (lf 126455112319016)) (node (lf 125905692598437) (lf 8781650092566125265038) (lf 3416479) (lf 136354743648356)) (node (lf 3288719399) (lf 69825498701915) (lf 3408215) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 11879702697) (lf 140202699579599) (lf 3342701)) (node (lf 14161191059) (lf 68723570810909) (lf 1941613) (lf 92369446043676)) (node (lf 1564833) (lf 581701) (lf 17114816699) (lf 117659958689846)) (node (lf 127005875314855) (lf 981902380672499858) (lf 3457321) (lf 127005875314855))) (node (node (lf 13221568645) (lf 12550856883) (lf 8302034753247350751392) (lf 3539321)) (node (lf 99516339626131) (lf 8523341883) (lf 13503516619794991923246) (lf 12214255651)) (node (lf 6509830161) (lf 1794255) (lf 1153060608667254972) (lf 15436636262)) (node (lf 96768365985928) (lf 136903762043033) (lf 3359031) (lf 96768365985928))) (node (node (lf 1122313) (lf 170428463505458) (lf 125909249589412) (lf 85771570872336)) (node (lf 14429905043) (lf 175926021685296) (lf 130857723101360) (lf 16644333688)) (node (lf 1368227) (lf 15906480269) (lf 17249067233) (lf 138552827412566)) (node (lf 7315234853) (lf 139103053766813) (lf 3195211) (lf 7315234853))) (node (node (lf 756688309476966532) (lf 16845889723) (lf 6913040425) (lf 10939990040)) (node (lf 1270046982634954770) (lf 565253) (lf 3080313) (lf 138549740404776)) (node (lf 99517413499013) (lf 53331750395921) (lf 3383707) (lf 15772467302)) (node (lf 7449468967) (lf 69825364451415) (lf 3391835) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 11879686289) (lf 1843297) (lf 3342703)) (node (lf 15944596496403) (lf 139100906021021) (lf 16980484325) (lf 123155772080156)) (node (lf 1826971) (lf 663621) (lf 208915598884972) (lf 12214689846)) (node (lf 6715398561535624495238) (lf 22817570836) (lf 3260715) (lf 6715398561535624495238))) (node (node (lf 13221666949) (lf 1387141674136125460) (lf 9445746396616225063072) (lf 3391869)) (node (lf 99516339626117) (lf 69823216705591) (lf 17114718415) (lf 1597603)) (node (lf 10805780625) (lf 1679437) (lf 1720444884831944766) (lf 16643981379)) (node (lf 1417379) (lf 136354006220952) (lf 3506487) (lf 1417379))) (node (node (lf 1677795333) (lf 104465887019174) (lf 7449927719) (lf 100065222246416)) (node (lf 14429905031) (lf 565315) (lf 1007699) (lf 17046986878)) (node (lf 29140078370853) (lf 7449862223) (lf 17249018081) (lf 15033262176)) (node (lf 15906250925) (lf 139103053652125) (lf 3342667) (lf 15906250925))) (node (node (lf 95118293049477) (lf 1548349) (lf 991333) (lf 10201096216)) (node (lf 14698127515) (lf 112163408068740) (lf 2040024) (lf 13087703092)) (node (lf 8412490009117514285188) (lf 123709085573265) (lf 3424537) (lf 16643981419)) (node (lf 16040468655) (lf 12913288357382577635406) (lf 3375457) (lf 16040468655)))) (node (node (node (lf 2483101701) (lf 3691421747) (lf 193520556818464) (lf 3506547)) (node (lf 1946361877) (lf 139100905906333) (lf 16980484269) (lf 15771861020)) (node (lf 18143888220177) (lf 1477224662940811272) (lf 208915598770236) (lf 139650191573046)) (node (lf 3288670247) (lf 188022327492678) (lf 3244337) (lf 3288670247))) (node (node (lf 2617319431) (lf 103366241173668) (lf 8634112179769926238370) (lf 3539325)) (node (lf 1253511) (lf 17114325179) (lf 140203773452463) (lf 15033720928)) (node (lf 123705863938201) (lf 7315496973) (lf 1153061709118423230) (lf 17046683715)) (node (lf 1925295) (lf 14967087323) (lf 3408193) (lf 1925295))) (node (node (lf 79790579942186610048679940) (lf 8254890043) (lf 131407143297191) (lf 125353990062096)) (node (lf 153933305774088) (lf 1614019) (lf 1666398938913718322) (lf 13087604776)) (node (lf 55528894341157) (lf 14966972615) (lf 3252619) (lf 139653010145376)) (node (lf 15906349229) (lf 1135028616763637916) (lf 3424597) (lf 15906349229))) (node (node (lf 13892722831) (lf 68723570860085) (lf 893035) (lf 125354526933016)) (node (lf 121508719763613) (lf 6912925767) (lf 8389615707) (lf 126455917625396)) (node (lf 56628540153895) (lf 14027432081) (lf 3293467) (lf 17046683755)) (node (lf 1450033) (lf 140202833862871) (lf 3514795) (lf 1450033))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288670225) (lf 140202699612375) (lf 3178861)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 1958123) (lf 138548666662936)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 16980599003) (lf 139650057355316)) (node (lf 96218610196615) (lf 6107619411) (lf 3162407) (lf 96218610196615))) (node (node (lf 9463472261) (lf 12282405043) (lf 123709890961569) (lf 3424633)) (node (lf 3556941829) (lf 1135011022027194524) (lf 1957999) (lf 11275624488)) (node (lf 2214797329) (lf 1794253) (lf 1153060609606910140) (lf 15301640259)) (node (lf 96768366002340) (lf 999917878962176198) (lf 3424565) (lf 96768366002340))) (node (node (lf 1368199) (lf 1499191) (lf 13134568224772871192612) (lf 3506559)) (node (lf 14429905049) (lf 1144019321196298414) (lf 17248919729) (lf 1925155)) (node (lf 417827) (lf 15906480325) (lf 141304359002337) (lf 14362173526)) (node (lf 3288702989) (lf 9224371956933029675162) (lf 3375433) (lf 3288702989))) (node (node (lf 92918464454789) (lf 16845873339) (lf 1071983720075411622) (lf 139647641436176)) (node (lf 14563942553) (lf 630853) (lf 1728691) (lf 11275165736)) (node (lf 99517145063557) (lf 1712209) (lf 3449251) (lf 138553766936676)) (node (lf 4228259887) (lf 53332690001999) (lf 3424599) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 11879702673) (lf 14967038159) (lf 3211631)) (node (lf 1728659) (lf 95509714816837451367415836) (lf 68726792429645) (lf 98966515908636)) (node (lf 1826977) (lf 4765294601) (lf 16846119099) (lf 123157516910646)) (node (lf 127004935774343) (lf 22817685572) (lf 3162411) (lf 127004935774343))) (node (node (lf 11074117765) (lf 6863008549520194945170) (lf 9445746397716005191840) (lf 3187075)) (node (lf 86321931657349) (lf 4228309039) (lf 17114718439) (lf 12215148598)) (node (lf 10805813401) (lf 1925327) (lf 2089087) (lf 876611)) (node (lf 483373) (lf 136904298930329) (lf 3408183) (lf 483373))) (node (node (lf 22541666164743) (lf 170427993702438) (lf 1062975421309026468) (lf 10939924496)) (node (lf 1499271) (lf 175926021685280) (lf 1153052362329948336) (lf 16912449571)) (node (lf 1466531) (lf 1695823) (lf 17249050873) (lf 139652339056726)) (node (lf 7315365933) (lf 139103322218701) (lf 3244363) (lf 7315365933))) (node (node (lf 86321394720901) (lf 12550824091) (lf 991335) (lf 92369177608216)) (node (lf 1270064576834265106) (lf 6778626117) (lf 17181909208) (lf 139649252048936)) (node (lf 125906229502117) (lf 6510223377) (lf 3211529) (lf 136354877866086)) (node (lf 7449600047) (lf 69825364418639) (lf 3211615) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 11879653521) (lf 53332689952801) (lf 3482023)) (node (lf 1677893651) (lf 103915996946589) (lf 15906676941) (lf 125354795368476)) (node (lf 12819062927) (lf 5436383241) (lf 1711436586065690684) (lf 15772074038)) (node (lf 8486322024707295297670) (lf 1761367) (lf 3309867) (lf 8486322024707295297670))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 6913040483) (lf 3416479)) (node (lf 1253523) (lf 69823216672815) (lf 17114718383) (lf 14362001443)) (node (lf 15100813465) (lf 5436448837) (lf 1720444884026638398) (lf 16644595832)) (node (lf 1532077) (lf 136354476007576) (lf 3522871) (lf 1532077))) (node (node (lf 22541666230281) (lf 1531963) (lf 61029808365639) (lf 13087408144)) (node (lf 1253401) (lf 581699) (lf 1007667) (lf 98967321215016)) (node (lf 29139809902597) (lf 14027448519) (lf 1157564759124410592) (lf 15772418144)) (node (lf 12684992677) (lf 1135030266232520908) (lf 3178833) (lf 12684992677))) (node (node (lf 918828892453707908) (lf 4094124085) (lf 8120999977) (lf 13087473688)) (node (lf 1286173) (lf 125357547602052) (lf 17181909208) (lf 117659824472116)) (node (lf 1368103) (lf 14027448465) (lf 3490073) (lf 16644923512)) (node (lf 12819226791) (lf 123710025195735) (lf 3408225) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 3959857203) (lf 1585320401457250336) (lf 3539315)) (node (lf 29138736029701) (lf 851282596235411612) (lf 15906480301) (lf 136349911810076)) (node (lf 2214830105) (lf 647245) (lf 139105067049149) (lf 14362001475)) (node (lf 2751766537) (lf 188022797295686) (lf 3309873) (lf 2751766537))) (node (node (lf 4765048839) (lf 103366241173652) (lf 1876069) (lf 3359103)) (node (lf 1499289) (lf 12819292335) (lf 17248936173) (lf 15301640227)) (node (lf 123705863938193) (lf 14027432133) (lf 1153061708313116862) (lf 17047249022)) (node (lf 1053944579064430754) (lf 16846135515) (lf 3440961) (lf 1053944579064430754))) (node (node (lf 84122371432583) (lf 4228341811) (lf 130857387704518) (lf 126453501706256)) (node (lf 153933775577096) (lf 1630403) (lf 2056419) (lf 117659019165736)) (node (lf 88255274378863047984037892) (lf 16040714439) (lf 3293443) (lf 126459138850916)) (node (lf 15906218125) (lf 1135030266232406172) (lf 3490133) (lf 15906218125))) (node (node (lf 6493974569610265067656) (lf 4094074925) (lf 909419) (lf 126454038577176)) (node (lf 6936696433977169445004) (lf 5839052807) (lf 8389615675) (lf 12080472116)) (node (lf 56628540203047) (lf 15101206673) (lf 3522845) (lf 17047576702)) (node (lf 3288719401) (lf 15101321431) (lf 3539297) (lf 3288719401))))) (node (node (node (node (lf 1106053) (lf 11215841098488869093392) (lf 14967070935) (lf 3244397)) (node (lf 1812111379) (lf 8389107741) (lf 1925347) (lf 139648178307096)) (node (lf 8117414157133615890572) (lf 963883583311200390) (lf 16980598971) (lf 12214362166)) (node (lf 127005338443943) (lf 14698602707) (lf 3211559) (lf 127005338443943))) (node (node (lf 10000343173) (lf 12550840499) (lf 141302345474257) (lf 3449251)) (node (lf 86321931657363) (lf 1564735) (lf 69826438291535) (lf 12080021539)) (node (lf 53328528744465) (lf 1925325) (lf 1153060609606779068) (lf 15302418532)) (node (lf 92919873962120) (lf 136904298930391) (lf 3506485) (lf 92919873962120))) (node (node (lf 1630343) (lf 34638307680295) (lf 129757741859012) (lf 3539327)) (node (lf 1499283) (lf 4228358177) (lf 140753462198480) (lf 1925283)) (node (lf 811043) (lf 13758931085) (lf 17249067257) (lf 15772336214)) (node (lf 7315267629) (lf 139103322218715) (lf 3408201) (lf 7315267629))) (node (node (lf 92919001325701) (lf 12819325107) (lf 8121016421) (lf 85772107743256)) (node (lf 14563877001) (lf 6778626117) (lf 137454121795762) (lf 15771959336)) (node (lf 125906229469349) (lf 6510223439) (lf 3514795) (lf 139653278580836)) (node (lf 7449485359) (lf 69825498701911) (lf 3490135) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 17114587351) (lf 3285391)) (node (lf 14161240211) (lf 103916399665309) (lf 68726792429613) (lf 100066027552796)) (node (lf 1269903) (lf 663623) (lf 9372081034554964132026) (lf 125356540198966)) (node (lf 127005875364007) (lf 22817685524) (lf 3195179) (lf 127005875364007))) (node (node (lf 13221601413) (lf 1482805) (lf 9445746397716005126304) (lf 3219847)) (node (lf 99516339658901) (lf 8523341879) (lf 16040911055) (lf 548899)) (node (lf 10805813393) (lf 1794243) (lf 1720444884832075870) (lf 1925187)) (node (lf 10994736881380318609442) (lf 136354476007638) (lf 3424567) (lf 10994736881380318609442))) (node (node (lf 1677795335) (lf 170428463505446) (lf 129757741613220) (lf 92368640737296)) (node (lf 1761415) (lf 175926021586976) (lf 140753461969072) (lf 16912769148)) (node (lf 1859747) (lf 6376005711) (lf 141304224751841) (lf 125359358771296)) (node (lf 11879686309) (lf 123709890863261) (lf 3260747) (lf 11879686309))) (node (node (lf 95118293082253) (lf 16845856923) (lf 8121016361) (lf 98966247473176)) (node (lf 10537361555) (lf 6778560517) (lf 2097401) (lf 100067638165556)) (node (lf 125906229436549) (lf 12396644407632502292496) (lf 3375385) (lf 138553901154406)) (node (lf 11879702695) (lf 12913153249393756520526) (lf 3318163) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 797232803100295312) (lf 193520556818512) (lf 3359091)) (node (lf 3556941843) (lf 139100905971885) (lf 15906676909) (lf 126454307012636)) (node (lf 999903581619568782) (lf 565257) (lf 208915598884924) (lf 136351656640566)) (node (lf 1384489) (lf 1540282755446358086) (lf 3326251) (lf 1384489))) (node (node (lf 7231862348606289805445) (lf 1387141674136010772) (lf 106993846205060452603936802) (lf 3441021)) (node (lf 12282175635) (lf 12819325111) (lf 16040714415) (lf 14362632278)) (node (lf 15100813457) (lf 7315529805) (lf 1153061709118554334) (lf 16912449603)) (node (lf 1925293) (lf 1794139) (lf 3277117) (lf 1925293))) (node (node (lf 1677860873) (lf 4228358203) (lf 61029808136231) (lf 117657408552976)) (node (lf 18143619751945) (lf 680003) (lf 811091) (lf 100066832859176)) (node (lf 55528894308389) (lf 14966989007) (lf 3195139) (lf 136354475212896)) (node (lf 11611185293) (lf 1008927827197264028) (lf 3375445) (lf 11611185293))) (node (node (lf 9731956871) (lf 4094124061) (lf 827433) (lf 117657945423896)) (node (lf 10478020867438799962132) (lf 1630279) (lf 2056315) (lf 123157382692916)) (node (lf 30239724216359) (lf 15101206733) (lf 3522841) (lf 16912449643)) (node (lf 16040452263) (lf 140202833862875) (lf 3440993) (lf 16040452263)))) (node (node (node (lf 2483200005) (lf 3959873587) (lf 193520556703776) (lf 3252619)) (node (lf 1677893637) (lf 1135011022429913260) (lf 139104127590605) (lf 138548935098396)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 141304224522429) (lf 14362894422)) (node (lf 10920688686960707141640) (lf 122610110881991) (lf 3227955) (lf 10920688686960707141640))) (node (node (lf 1122439) (lf 99517749035156) (lf 7315693667) (lf 3383707)) (node (lf 1761433) (lf 140200551833775) (lf 16040960177) (lf 15302156388)) (node (lf 1335331) (lf 14832771277) (lf 1148555359906676926) (lf 123159664394326)) (node (lf 1417261) (lf 14832853147) (lf 3506497) (lf 1417261))) (node (node (lf 92918464454791) (lf 4228341787) (lf 130857387704486) (lf 15771762704)) (node (lf 1261025489527668744) (lf 1728707) (lf 2056371) (lf 123156577386536)) (node (lf 99517413531813) (lf 13893165199) (lf 3326211) (lf 15301697636)) (node (lf 8707709976289488437388) (lf 1826911) (lf 3539285) (lf 8707709976289488437388))) (node (node (lf 7674566190327676371080) (lf 4094074909) (lf 876643) (lf 10201423896)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 8523833435) (lf 15772057652)) (node (lf 56628540137479) (lf 712787) (lf 3178789) (lf 138555109113976)) (node (lf 3288719377) (lf 140202833862863) (lf 3195235) (lf 3288719377))))) (node (node (node (node (lf 1335429) (lf 97318524493969) (lf 17114587355) (lf 3309933)) (node (lf 1220755) (lf 68723570810925) (lf 2056427) (lf 10469269532)) (node (lf 1319067) (lf 1035941177349128326) (lf 17114816731) (lf 13087719478)) (node (lf 100616656707719) (lf 14698569875) (lf 3227943) (lf 100616656707719))) (node (node (lf 11074084997) (lf 12148170899) (lf 9445746397716005191888) (lf 3506553)) (node (lf 99516071190675) (lf 4228341815) (lf 69826438291503) (lf 12080930868)) (node (lf 6509830169) (lf 1695939) (lf 1139548160517701820) (lf 15435874371)) (node (lf 96768366002312) (lf 123709622509721) (lf 3522869) (lf 96768366002312))) (node (node (lf 13356032135) (lf 1396149973036711974) (lf 129757741858980) (lf 83572547584016)) (node (lf 1761427) (lf 4094042145) (lf 140753462198448) (lf 16643981347)) (node (lf 1351843) (lf 15906611405) (lf 141304358969569) (lf 136353804124246)) (node (lf 4094009381) (lf 123709890977949) (lf 3162443) (lf 4094009381))) (node (node (lf 92919001391241) (lf 12819325083) (lf 843877) (lf 10200834072)) (node (lf 972865490711117960) (lf 827461) (lf 2039929) (lf 136350717116456)) (node (lf 125905424130181) (lf 6510223437) (lf 3547567) (lf 15435915366)) (node (lf 4228243495) (lf 69825498701903) (lf 3539287) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 11879686313) (lf 17114587343) (lf 3309935)) (node (lf 1220629) (lf 139100906021045) (lf 13429720636300764741676) (lf 117658213859356)) (node (lf 1564827) (lf 5436399625) (lf 2072701) (lf 126456051843126)) (node (lf 127005875298439) (lf 186922480205844) (lf 3244331) (lf 127005875298439))) (node (node (lf 11074183301) (lf 1387141674136125476) (lf 9445746397715736690848) (lf 3375485)) (node (lf 99516071190661) (lf 8523341871) (lf 16040911023) (lf 1597475)) (node (lf 15100813469) (lf 1053962173398220994) (lf 1720444884832075838) (lf 1925315)) (node (lf 1433773) (lf 123159866687640) (lf 3473719) (lf 1433773))) (node (node (lf 22541666164741) (lf 12819292327) (lf 1892455) (lf 98965710602256)) (node (lf 1761463) (lf 175925887369248) (lf 140753327751344) (lf 17046683683)) (node (lf 1351717) (lf 7449747535) (lf 17249050849) (lf 126458870415456)) (node (lf 12685025453) (lf 139103322218653) (lf 3293515) (lf 12685025453))) (node (node (lf 112710479126669) (lf 9224227824150620029082) (lf 843817) (lf 100065759117336)) (node (lf 12550643867) (lf 125907840311429) (lf 17181909208) (lf 12080144436)) (node (lf 6641602578041397330052) (lf 15101206735) (lf 3408153) (lf 139653412798566)) (node (lf 12819243183) (lf 12913288357932669026382) (lf 3342687) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 1466419) (lf 1585320401457250336) (lf 3391859)) (node (lf 29139004497941) (lf 139100905971869) (lf 16980484301) (lf 10469859356)) (node (lf 1318945) (lf 663561) (lf 1711436586065690684) (lf 138550679928886)) (node (lf 26940786663461) (lf 188022797295698) (lf 3178801) (lf 26940786663461))) (node (node (lf 1105927) (lf 103915996995749) (lf 15504023779) (lf 3506557)) (node (lf 14429659283) (lf 140200551866551) (lf 140203773452495) (lf 15033172003)) (node (lf 88521223381137) (lf 7315497029) (lf 1153061709118554302) (lf 16913031292)) (node (lf 1532079) (lf 12765696389844703002650) (lf 3375425) (lf 1532079))) (node (node (lf 2751668233) (lf 4094124083) (lf 127008828350631) (lf 123154966773776)) (node (lf 153933775577108) (lf 811075) (lf 679987) (lf 11274838056)) (node (lf 29140078338053) (lf 16040730831) (lf 3227907) (lf 138553498501216)) (node (lf 15906218149) (lf 1135030266232520860) (lf 3391829) (lf 15906218149))) (node (node (lf 11745239183) (lf 8389107771) (lf 991273) (lf 123155503644696)) (node (lf 10478020867438799912972) (lf 5839118407) (lf 8523849851) (lf 125356405981236)) (node (lf 30239321546759) (lf 123709085556881) (lf 3277083) (lf 16913358972)) (node (lf 16040583343) (lf 15101321435) (lf 3490145) (lf 16040583343)))) (node (node (node (lf 4630683653) (lf 3691405331) (lf 123710025212121) (lf 3375481)) (node (lf 3556974613) (lf 1135011022429913244) (lf 139104127590573) (lf 139648446742556)) (node (lf 2214830097) (lf 1695949) (lf 139104127525053) (lf 15033172035)) (node (lf 97318121824421) (lf 14564384967) (lf 3375413) (lf 97318121824421))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 6778806309) (lf 3408255)) (node (lf 12282175623) (lf 17114325175) (lf 17248936145) (lf 15435874339)) (node (lf 303139) (lf 15906513101) (lf 141304359002361) (lf 125358687682646)) (node (lf 3288703013) (lf 14698569883) (lf 3522881) (lf 3288703013))) (node (node (lf 92919001325703) (lf 12819341499) (lf 127008761233574) (lf 136349106503696)) (node (lf 10805780629) (lf 1859779) (lf 1859795) (lf 125355600674856)) (node (lf 95119098552453) (lf 16040845519) (lf 3350935) (lf 15772450916)) (node (lf 1433647) (lf 53332690034775) (lf 3359063) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 8389107765) (lf 1007723) (lf 15771828248)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 8523833403) (lf 136351522422836)) (node (lf 88859811084653856798556166) (lf 745555) (lf 3227941) (lf 139654620758136)) (node (lf 3288703017) (lf 15101321423) (lf 3342691) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe523c1c2f90729 0x17d217ec2fd07c6 0x10643c2c5710c4a 0x5a414982408f0f) (w 0x58c12047898162 0x13dc298478b8162 0x1e3e1be83968f1b 0x1e460e981d501f5)) (q (w 0x14443c9c4d10715 0x1e5e26885308f2b 0x8643ccc09f0461 0x1e7631e85de8f37) (w 0x15b43cfc63d0b51 0x86406b82490f43 0x18cc31847a3813e 0x40a3d3c5f30f4b))) (q (q (w 0x1172081c3450682 0x1e742b647a989c2 0x1eb626982488f57 0x159432085b10a62) (w 0x1ebe2f185e50ac6 0x14823d8c4d7072d 0xdf41c647b38a02 0x29c05780128f6b)) (q (w 0x1ee631e863a8f6f 0x2e400947bb8c5e 0x25c11847bd8166 0x1ece29f87b28f7f) (w 0x1f0638084910ded 0x13a431d863d0c3d 0x177c31e85d48f87 0x1f1e31985b88f8b)))) (q (q (q (w 0x17c22e4c62d0b91 0x1f2631d863d8c7a 0x1f141c747cb8836 0x15a430a84d88f9b) (w 0x1f3e16081ba8c2b 0x175a3e8c6250b45 0x1f562f987d38c66 0x177a3ebc4910889)) (q (w 0x1f6620b863d8c7a 0x17da3edc63d0729 0x1f1c2d047dd8bf2 0x1f8631285d88fbf) (w 0x148a3f1c4d10a59 0xab429847e58a02 0x1196232874c8fcf 0x6ea3f4c79f0b6d))) (q (q (w 0x86411947eb82ba 0x1fbe24885288fdb 0x17dc27485650c4d 0x164c2f685ce8fe3) (w 0x6ea3f9c1ad063a 0x8ea3fac4830966 0x157c2ca47f7844e 0x18cc3104595835a)) (q (w 0x1fb43fcc4e90b42 0x1ff63cb83948ff7 0xb323ffc2970a49 0x7340dd4801854a) (w 0x201631985a09007 0x1cce36487330025 0x201e1e884970a51 0x20262ed85f90b49))))) (q (q (q (q (w 0x1072405c38f0466 0xa5c11d480d8faa 0x204615b81ba901f 0x176a406c80d0721) (w 0x20241c748138bf2 0x51c0a481a4902b 0x20663128622902f 0x1f4c310481b8b76)) (q (w 0x207e274838f103b 0x13f4298482186fa 0x208e24884c489fb 0xe3a412c5030785) (w 0x164c0d6482789ae 0x20a60c581a68b27 0x133a3ffc3cf0ffd 0xe5a415c499041e))) (q (q (w 0x1c743de482d8f2e 0x203a3dec0bd0d6a 0x1f4431a480f8446 0x20be31286348fa3) (w 0x1d2a418c4a10991 0x20ce28a84f70a8a 0x1454123879f0c5d 0x91a41ac4f7055a)) (q (w 0x1f1c3184837855a 0x39a41cc2cb0f8f 0x142c272483b8156 0x20fe26b8230907b) (w 0x13aa420c54b0d05 0x172430548438a96 0x1ff2422c4a9063a 0x158c2b286410bca)))) (q (q (q (w 0xf9412385ad0b62 0x151427547fd855a 0x212631285e2908f 0x1f9c1ca884b8c82) (w 0xf943fe84d309ae 0x213628085348ffb 0x19042d6c6250b59 0x214630e8556909f)) (q (w 0x6ea429c50d09c9 0x172a42ac28f052a 0x214618e800310a2 0x215e2b086310a29) (w 0x10743d3c7a70a29 0x1fae3f5823c90b3 0x8f242dc219045d 0xf941ca485d8446))) (q (q (w 0x218603181a890bf 0x218e07883c90785 0x8ea432c2ad0599 0x864123486784e2) (w 0xa4414c81ba90d3 0x21b63e4853090d7 0x6a22aec55f0ab9 0x130e0b284470986)) (q (w 0x13922afc39f09e1 0xb84222486f8452 0x17e42f248718716 0x1fda439c5b10bcb) (w 0xb143c647f78152 0x18bc32084190a2a 0x178c2b485630be2 0x13dc1be83950bbe)))))) (q (q (q (q (q (w 0x21604280e88bbf 0x21a2074c4f70a21 0x2841c645e3855a 0x1f6e3ed841890eb) (w 0xe5243bc27f0461 0x20e428a487986fa 0x1f7e3ef82ca90f7 0x126c197487d8462)) (q (w 0xb6c26684c706a6 0x22061c983ae90ff 0x13123d3c7a70831 0x12840e8c4cd03a2) (w 0xd641824883898a 0x221e28481ba910b 0x92a444c7c70a25 0xd4c266488b90e6))) (q (q (w 0x15d2446c2db060a 0xb9c1c845758ace 0x2246173838a911f 0x1072449c0990d15) (w 0x1f8431a489586c6 0xb842888391112f 0x226622384490912 0x226e28a84d10719)) (q (w 0x158c2b286350bb6 0x223a2b2c5a30b4a 0x155c00145a39026 0x17641c645578ab2) (w 0x8c431a84d70ac6 0x3722acc5650a2a 0x1f1442f45638ade 0x3722edc37d071a)))) (q (q (q (w 0x9fc2ac47878f0e 0x9fc28a489d813e 0x1b4c23a86f6913f 0x228e09380dc9143) (w 0x13922efc3e50bbd 0x229e28688a58116 0x1bda454c3851079 0x122426448ab85ce)) (q (w 0xcdc28848ad86c6 0x219e0478866915f 0x1072458c1730499 0x23c1c848b38622) (w 0x22de1118238916b 0x16ca45cc26909c9 0x89c00945b38ace 0x22f60c281ba9177))) (q (q (w 0x169a45fc09f0fd9 0x122428845678ace 0xa41a182f08b4f 0x59426184470892) (w 0x15962b282309183 0x9fc04f88c389a6 0x2316369889d913a 0x6b2463c5450e05)) (q (w 0xc5c06e458f8b1e 0x20342eb85610ade 0xe32464c2e70722 0x134428848cb912e) (w 0x45c06e48cd871a 0x172e2e5831c919f 0x2346149828d0375 0x90411d81631175))))) (q (q (q (q (w 0x137413187ea9177 0x134428a47eb890e 0x175c31888d38716 0x152c3c048d58ac2) (w 0x3c41e148d78a8a 0x111a1e1c507080e 0x18cc2b748d98922 0x74c11d45a18b42)) (q (w 0x23762a584ec91b7 0x6a246fc09f0465 0x9c411c48e183f2 0x27c44948e3842e) (w 0x20dc26987e69127 0x4122d4c5a90c76 0x16ec166463b80d6 0x239e077826e91cb))) (q (q (w 0x23a602b80550c99 0x374475c7850839 0x23be24f844691db 0x14c2478c2e1071d) (w 0x23d641b88f389a6 0x15a447bc5f10831 0x1e8406d45698b52 0x1f4c2b745a9849a)) (q (w 0x15842eb838a91f3 0x219e10b886691f7 0x133247ec05701b5 0x11d43b148ff912a) (w 0x15842eb838c9203 0x24161d784f09207 0x16222cfc79d0b3d 0x15c06e45898c26)))) (q (q (q (w 0x241e20889048c27 0x222c1cc455f8abe 0x221e24388869117 0xe34484c8f901ad) (w 0x4fc0a188de9217 0x20ce3188832921b 0x16ec2b8c6250ae1 0x24461be890a921f)) (q (w 0x3741c883130839 0x244e28085368627 0xc1248ac37d10bd 0x864125491785b6) (w 0x4c0b688309233 0x246e26b83989063 0x8ec12082271061 0x13dc156887a9063))) (q (q (w 0x15843188510923b 0x18c613f85128ac3 0x22b248fc09b01b9 0x11c48b48ad83f2) (w 0x248e036807e9243 0x1282492c7d90735 0x1514264850d0366 0x11d439f4927890e)) (q (w 0x1b6c1f286ea9253 0x24b615c853c9257 0x157c497c3a909e1 0x24ce05d855e9263) (w 0x20249ac06100f9 0x24bc3a4493780ce 0x1c5c17a81730ffa 0x24cc46e855f11ae))))))) (q (q (q (q (q (q (w 0x2842b247fd89da 0x1f7c11745658512 0x8ae11588528fbf 0x9ae136826b09c9) (w 0x9ac08a82651171 0x2ec05983890456 0x38c182832906ba 0xb6c0a484f10752)) (q (w 0x143c2af8457008e 0x2212071c22d0ffa 0x8ae02382db0742 0x38c19580bd0609) (w 0x157c02382db0456 0xdac2fb841c81c7 0x80c16785bd0bf2 0xc742e485ea8457))) (q (q (w 0x24d2136c3f104cb 0x98414e43f180d6 0xa76284892c84c3 0x17dc2fc85bd059d) (w 0x151407145c9883a 0x17ae439839881c7 0x1ff417a85df118d 0x38e07189310de6)) (q (w 0x6440b481ed1061 0x8ec11382230026 0x17de0a488bb0482 0xdf43a588350e11) (w 0xb8431285d90716 0x128428c84490c6a 0x8dc29e84c90912 0x9c4287821709ba)))) (q (q (q (w 0x13940b68926846f 0x8f428780130712 0x151445345d98f6e 0x7cc0c682370bb2) (w 0x5cc0d781b703da 0xd4c2fb832908ae 0xc14195831f06b2 0x157c0a487b71262)) (q (w 0x11c22c850f01c6 0x24da11bc7fd05b6 0x2ec0c845d98426 0xdac32a81310bb2) (w 0x18cc09085f3083a 0x17660a488330d1e 0x98c272808b0711 0x88c42e81d30376))) (q (q (w 0x20c622b82db0292 0x175c31985e10731 0x1d94173838b0baf 0x15142ec837d0bbe) (w 0x234441881911182 0xd742fb8271046e 0xcac18f832906a6 0x24c407187b7060a)) (q (w 0x11c16d82f50292 0x143c2af845908ae 0x6cc15140e38ffa 0x38c27641b3853e) (w 0x8de27b87e681c7 0xd0c223429f87ca 0xeac27842a38892 0x115e2a88758860b))))) (q (q (q (q (w 0xe2a22cc4ed01c6 0x151422c455f912e 0xcfc263445989da 0x26434645d9899a) (w 0x1ede03b80808bef 0x117a3fec55109d9 0x1f141c64831886e 0x214e20085389067)) (q (w 0x1fca439c8cb0a29 0x1172442c4a5094e 0x175c3da48a7886e 0x8f22ebc37d05f2) (w 0x22e605780e7004e 0x180245dc8970a2d 0x154427946018c4a 0x1896056824089e7))) (q (q (w 0x1454311c82f0c45 0x23063ce861e905f 0x231e01280270481 0x148a465c0ef01fd) (w 0x7bc40149278922 0x24b626d85369007 0x8f2498c4e10471 0x1574001493389c2)) (q (w 0xaf615e88108abb 0x8f2408c1b70541 0x7d4128493582da 0x236e46d823c926f) (w 0x16fa49cc26309c9 0xdec04145bf8b82 0x24f601581049277 0x145249fc4f50a4d)))) (q (q (q (w 0x1e41b0494189ee 0x251602182509287 0x14ba4a3c43708b5 0x206c166494989ee) (w 0xa14346494b89d2 0x12cc443494d8e2e 0x14e24a7c53b0a72 0x134c27a8249054a)) (q (w 0xa743e7894e92a3 0xae429c47cf8956 0x14324a9c8870376 0xb6c183450d890e) (w 0x10e616f8438860f 0xbc21c4c2dd0711 0xb6417942f185b2 0x6460a4819085e7))) (q (q (w 0x12820c9c1490325 0x51c0b844a18902 0x5be0a3816e82e3 0x123a401c1471005) (w 0x5040bf448f88f2 0x8860a1822082ff 0x10d2254c47b0951 0x4fc0ad443588fa)) (q (w 0xfc609b83f082b7 0x221223ec1b510fd 0x156c001487f88f6 0xe2aa80028ab7) (w 0x6b22aac58b0359 0x16440d6458b8b1a 0x8862ce8220835b 0xc722c6c5c70639)))))) (q (q (q (q (q (w 0x173c18e45918b9a 0xc762e8831c8b3b 0x10d21dbc5e9076d 0x17f421a45c78bfe) (w 0x173630b84d8886b 0x13622e7c61b09b1 0x18cc1db44d98c32 0x173631985cc876f)) (q (w 0x15ea2b9c5f90ae5 0x18ac2c1457b8b82 0x155631585548b07 0xa2c6c62b0b19) (w 0x18b42c540038c5a 0x10d631684348b17 0x161a2bfc61d0afd 0x187411045878c3a))) (q (q (w 0x6b630681ac8443 0x15e22c8c60d0b21 0x17b42ad45798bda 0x16762f6859c8ab7) (w 0x4a2e0c72f0025 0xb740094327864e 0xb6616c801285bb 0x4a2e8c6af0025)) (q (w 0xb7c00942db85b6 0xc86190801285bf 0x4a196c32d0025 0x1c9400945e98db2) (w 0x17e639b80128bdb 0x4a2fec73b0025 0x1c1c00945ff8e3a 0x185e39480128c1b)))) (q (q (q (w 0x4a30cc6730025 0x1bc4009461b8e42 0x4e32980128c3b 0xcba008c011065d) (w 0x24197462b8d62 0x36006832e8013 0x1702197c6c50c55 0x53421c45c18d8a)) (q (w 0x174609e85d08873 0x171a16fc14d05bd 0x51421a45c7828a 0x17a635185e8886b) (w 0x17e22f6c6bd0bd9 0x1b442fe45f98d9a 0x17fe35a85fe8bfb 0x185a306c6ab0c19))) (q (q (w 0x19a430c46178d82 0x186e35c861a8c33 0x4a30ec6a70c39 0x4439940138c96) (w 0x18ae3b98009001a 0x18b605f80b50e65 0x922319c18908bd 0x194e322864b8b66)) (q (w 0x111c11284950541 0x5944998241047a 0x124c1ba84c48543 0x1abe25584c68ce7) (w 0x8f2358c2e70ec9 0x1d92362c22302c6 0x11c438646d988e2 0x9fc142868a8de3))))) (q (q (q (q (w 0x1c7623886f68e0f 0x1e3a390c4710ec5 0x206c27447258f5e 0x1cbe0c4845c8e53) (w 0x213239bc4370956 0xbc11c473b881a 0xe041bf88509037 0x221604c839090a3)) (q (w 0x3744aac8f90721 0x8c24acc09912af 0x209e40287d3104e 0x14e22acc8c30ab1) (w 0xf8427e48c38a02 0x256e11288e689fb 0x140c202838510c5 0x218e04980d6880b))) (q (q (w 0x36c027804b0ab9 0x1f2420c486390c6 0x257e1f084fd12bb 0x10624b0c21f0491) (w 0x1e5c1c6496387c2 0x17cc2f887d30f72 0x135c12449658832 0x25a6282852492cf)) (q (w 0x6b614581ad0b69 0x20a145c3470a49 0x134c12345b580d6 0x2400685fc92d7) (w 0x1ee42b6496d8ef6 0x25c623f851092df 0x14ba4b9c4fb0a29 0xe2a4bac1e303ca)))) (q (q (q (w 0x22424bbc2d505a2 0x25ac4ba497986fe 0x165a4b5c1e303c2 0x16342e9497b8aaa) (w 0x174e2a0884c8b1b 0x230a4bec2bf1185 0x8842c7497f8a82 0x7d442a422184b6)) (q (w 0x93212dc1490906 0x25c24c0c1e303c2 0x70428c497188f2 0x25ce13b89729307) (w 0x2616027809d01b9 0x14e24c3c5750c51 0x262628082bf081a 0x13322ccc5570b31))) (q (q (w 0x11ec296498b8956 0x13fc298498d88fe 0x9c4165498f8552 0x106c1a7852c9323) (w 0xaa4165434f87ce 0x265601982d89327 0x17b2025c04b01b5 0x265e0048011001a)) (q (w 0x260a4ccc48f0a21 0x12ac29e4983838a 0x267625584609337 0x14f24cac1471329) (w 0xf9c298499f89ea 0x13fe27f852e9343 0x1f924d1c4b11099 0x1fa4d2c2950932)))))))) (q (q (q (q (q (q (q (w 0xd824d3c07906e6 0x1e41b984ad0602 0xcd43ca49a98816 0x181c24749ab8666) (w 0x184425449ad8b3a 0x26be00485ec8c23 0x144420e83350fe5 0x258c27b8283069e)) (q (w 0x264e13b89929363 0x26ce0fd81ff0b25 0x11724dac2af0599 0x17fa4dbc4af031a) (w 0x1d140088009001a 0x25cc3e389929373 0x16ec2b880da8f8f 0x26ee13b82a70596))) (q (q (w 0x1d824dec4db0a79 0x270623b89bf88ea 0x1fca4e1c5bf0595 0xdfc1c549c5931e) (w 0x15c42dd82ca938f 0x243e48780dc9393 0x272e1e883c90c55 0x18aa4e6c5050a4d)) (q (w 0x201c31549cf8a06 0x20e641c894093a3 0x1e324e9c5050a45 0x7dc4a9495d92ba) (w 0x26964d288c3109a 0x155c43187a112c1 0x11823d0c5cb063a 0x13c41cf8863895e)))) (q (q (q (w 0x215424c852293ab 0x11d438649d78376 0x1e9a4edc0cf13b3 0x151427649dd89ee) (w 0x14d426d845c93bf 0x116a4f0c5450956 0x38c4f1c53509b6 0x27862a289e10956)) (q (w 0x21ea4f2c2c1129d 0x2224165487b850a 0xf9c1f0859c9113 0xf9c1f085ca93cf) (w 0x259604c896493d3 0x25b63bd801112d9 0x27ae256830108c1 0x26be3af800d135d))) (q (q (w 0x27843b282ad0b51 0x23522d4c46f0eb6 0x26c63d289bb1362 0x101440389eb135d) (w 0x26c43b1854b052e 0x26434980c71166 0x1ee42b887dd01ba 0x16dc2dc85bb0b7a)) (q (w 0x1d941568199059a 0x5e40ba875b13c2 0x1aec39185a902e6 0x15c4e084750eba) (w 0x1ee447a45a993b6 0x11d420687649167 0x26be1b3841691eb 0x1e822b4c3dd0ad1))))) (q (q (q (q (w 0x261420d89af06ca 0x16ec2de85710fba 0x1d743918199059a 0x15a40a0817708ea) (w 0xf7447a82ad12be 0x14f22b4c9db0b52 0xda420e45a986b6 0x52c0a382388f43)) (q (w 0x26c626e823c91eb 0x26ee06e87850835 0x9222b4c1270ad1 0x6424e0c5b70f3e) (w 0x7d622f845b03ea 0x10e2472c57111c9 0x1f541c64439890a 0x8ea4f6c41913b7))) (q (q (w 0x1f24296481b9036 0x13dc29647c98832 0x6ec15c853693df 0x27c6108820b110e) (w 0x1fa441c4b11105 0x14da4f9c20b00ee 0x24a24fac4b30582 0x27c426645698ad2)) (q (w 0x27de04c838c93e3 0x10724fcc7f10831 0x27ee1b187f18fe2 0x6ea4fec30f01b5) (w 0x132414e820f0412 0xb94245879493ff 0x1e5625589fe85cb 0xb963d287d305c9)))) (q (q (q (w 0x91a4bdc97b0409 0x92a4ffc2ab02f6 0x28062c9855b02fa 0x1fa501c4710dbd) (w 0xb3a502c0810046 0xc5406e42018402 0x281e2388692862b 0x226a504c4030745)) (q (w 0x13a2505c7d30f4a 0x25dc506c7d30c42 0xbb404e8390941f 0x116622c845c85db) (w 0xf5a508c52b08b6 0x123a1ebc3db0646 0xdac20d43db8c06 0x20401180729427))) (q (q (w 0x48420c407380fe 0x13be2a684ee942b 0x2cc50bc0b90bd1 0x286e2a785209433) (w 0xe5a50ec4910a41 0x18fa31ec4190c7a 0x39a42bc4f710ae 0xbdc2e54a1f80c2)) (q (w 0x288e23586e09443 0x28963d384d10c79 0x21d2513c06d0105 0x5ac2234a298fa6) (w 0x1e743c74a2b892a 0x29405585e8945b 0x116c071845c814b 0x1e0c3e2889081c7)))))) (q (q (q (q (q (w 0x28c621b8446945f 0x1bac519c2f90bbd 0x28de21b8444946b 0x7b403d4a398912) (w 0x7dc49b4a3b80ee 0x31406585e8926f 0x28fe05485e8947b 0x22124a2c2231289)) (q (w 0x21b420c488585ce 0x290621b80e290db 0x14ec29c8937110d 0x2c449a4a43857a) (w 0x28fe0588a3e948b 0x42e085811101f9 0x4461ef83830c79 0xa0c1c1c983059d))) (q (q (w 0x13dc3e1852e9307 0x5040a18246948f 0x230646084e89493 0xb4416a809f103d) (w 0x292e3cf861e903f 0x293e1248a4d89d2 0x8c2528c43709c9 0x4744ac4a538432)) (q (w 0x29564aa80d692b3 0x20ea52bc099023a 0x1f4c4bb483b80ca 0x49c06b4a598bc2) (w 0xf9415687ae94b7 0x297e2a2873894bb 0x2502530c54b0e69 0x28522afc2850abe)))) (q (q (q (w 0x12cc29d4a6387ca 0x299e1cc871a94cb 0x10b2534c1350851 0x29b62a78a6b86f6) (w 0xe62537ca0f0e61 0x59412048c19182 0x29ce255853494e3 0x14ea53ac62909d1)) (q (w 0x29e62588a7787fa 0x188240ac8150461 0x8c253dc4e911f6 0x75c0b74a7d8142) (w 0x12c4207853a94ff 0x1464244844c9503 0x2a1632585e69507 0x27d2543c05712b1))) (q (q (w 0x27041654a898a02 0x2a2e10182cc9383 0x14ba546c2851239 0xe945334a8f855a) (w 0x296652c82d505a6 0xbc2533c0450745 0xe942794a91900e 0x190c11b8a6089e7)) (q (w 0xb4c42f83e50bca 0x4bc2154a6185aa 0x2a5615682489527 0x12ac5204a978432) (w 0x14dc26d8a109533 0x297a54dc2a50956 0x1c6e276871b14c2 0x293a52fc05501b5))))) (q (q (q (q (w 0x46c1654a4f89a6 0x13dc3e187e694c3 0x2a7e31384e8953b 0x274a394c729059d) (w 0x7bc26549d38922 0x2a8e21b84489543 0x2092552c11b01ad 0xab4164482587e6)) (q (w 0x2aa62e685aa954f 0x2aae1e6812f0851 0x13ac50785510e61 0x299a556ca0f0e62) (w 0x29645564a67870a 0x146252cca0f0e62 0x9fc1174aad84fe 0x2ac63e58532955f))) (q (q (w 0x296438f83a90e35 0x20a38dc70509e2 0x249a037c37900de 0x228a559c501052e) (w 0x25dc2ee8575013e 0x296438f871b0ce2 0x37443386149147 0xab409384f70596)) (q (w 0x152c2a287350e72 0xb5445186ef09da 0x16fc2ea870505ae 0x19c44bb85dd0aea) (w 0x1c1652c871f0e36 0x17cc09383170839 0x19c438289770fa6 0xc5e52c871f0e36)))) (q (q (q (w 0xd5e2678357098d 0x25ea382c5411511 0x2692356c72b0d5a 0x53c226471b8a82) (w 0x1ce625a84c68e57 0x1332433c1210595 0xc5c53748a38962 0x112453f8444862f)) (q (w 0x25ee0c481a492ef 0x1fba4d2c0bb062d 0x15042904a598a9e 0x111a537c5010922) (w 0x29c11e4a7f8976 0xff44d14a8982ca 0x2ad60ea816e9347 0x217255bc495088d))) (q (q (w 0x27c06b4ab982ca 0xc7c1b788829577 0xae44ad48838a92 0x6ec44388d112b7) (w 0x8e255ec2110416 0x131a55fc165044a 0x14a443584af0412 0x61410481a69583)) (q (w 0x23061be88c09587 0x2b1615882b30fe5 0x74c563c03302dd 0x10dc3194ac9888a) (w 0x2b3627b87c89597 0x27360dd886b1399 0x2b3e04a80a30ab9 0x2400680110c31))))))) (q (q (q (q (q (q (w 0xe144124ad18cfe 0xaf44894825878a 0x1e7c3d8824895a7 0x97c0dd4ad58f3a) (w 0x2b5e292852103b2 0x1462504c3851411 0x2014143822f0392 0xec1cc4ad98f4a)) (q (w 0x187c2d9879d0496 0x50c557403b8c52 0x17943c7413f827e 0x2b6e184838a955f) (w 0x106256ec2850f4d 0x2bc49a4adf8fba 0x2b8e06585d095c3 0x2b9606580b10ba1))) (q (q (w 0x2b9e043811b0d0e 0x35a572c08715c9 0x282c2b749c99392 0x1a1c574c28501ae) (w 0x1b2c0478ae715ca 0x98c4374ae591ba 0x6342e881bb0116 0x2514128816d086e)) (q (w 0x11bc15286bb0d7e 0x15cc2de82cb08ea 0x1b0c09e805701b6 0x1ff435b812711b6) (w 0x2174111823b04e2 0x12406d408b95ca 0x200c2dd81a70ae2 0x944152825f0596)))) (q (q (q (w 0x1b0e13882230d86 0x17443f584391149 0x1b0c02181810312 0x22c3508ab902c6) (w 0x1ff435b8127027a 0x88c572885d0476 0x22c05d86668117 0x4f6152894a8117)) (q (w 0x69221cc98701b9 0x93c5718163004a 0x15cc54f46c3810e 0x46c401c0d70fd7) (w 0x10c2e880b10d0e 0x88c04386c304a2 0x2ec333808b0d8e 0x11c435d45d1811e))) (q (q (w 0x22c36385d11572 0x1a1e0c688a68ba3 0x1744350c4770d41 0xe5a045c08b0d8e) (w 0x124451845d18fc6 0x1aec35f81650d87 0x1b1c350847108d6 0x1aee526824a8d43)) (q (w 0x1b1a35fc4ab1225 0x13b435047e389d2 0xb343f48a488d43 0x187c2a587e28fd3) (w 0x50c0a088370f3e 0x1b3c04586a90d42 0x14ba350c6a10a82 0x13dc41b82ad109e))))) (q (q (q (q (w 0x22c35481430282 0xbc23f1c6a10d96 0x22b428848a58686 0x199c09387e9083a) (w 0xab427b84f10752 0x1a8436587e30946 0x16c43ee85ab0f4a 0x1aa44ef86cf106e)) (q (w 0x1f8e0a081430116 0x1f8e3f184f30d6d 0x13b23f4c08f1131 0xdf42e648998a8e) (w 0x14b20a2c1450286 0x1f9a2e6c4f707ca 0x13dc1f281450c7e 0x1aa427685450d9e))) (q (q (w 0x1adc3f186b30116 0x51635086cb0ffa 0x1a86094836b0839 0x1aa40a286bb0d8d) (w 0x22e0a181410116 0x245a0a2c18510c5 0x1ade22e86b386b6 0x4fe045813f0d49)) (q (w 0x4fa3f1c4ab1421 0x8a4128413f8ace 0x229e21b87e290c7 0xdf42d288130719) (w 0x1b1c3fc890c915b 0x2ec12586a8921b 0x8ba0a0c1430282 0xd8c20d41438ff2)))) (q (q (q (w 0x145409f86388d53 0x1b2c367827f09ee 0x22c352854b0a8a 0x18e428a413f89da) (w 0x29340a046cb89ee 0x1b3e01982f08283 0x22c352813f1219 0x125c1ba84ce8117)) (q (w 0x4fc0a086c68d4b 0x19c2045c08b0cce 0xb5c2e3413f934a 0xb5e16b84348283) (w 0x4fa21ac5410d7d 0x150455945c7903e 0x19c619588828ccf 0x259235fc12110f5))) (q (q (w 0x89c54446c7823a 0xd041a281008ff3 0x21ee23b8a22903f 0x954159855507b5) (w 0x25c4288878d0396 0x17842f287a50c86 0x22c17182e70f1e 0x220e3ce839687b7)) (q (w 0x220c31783db0a29 0x165430843db86fa 0xbe412a82b30396 0x2634288851505ee) (w 0x18dc1ca878d0a5a 0x1754409879d0f72 0x22c1be83db0716 0xf6e2a1884c872b)))))) (q (q (q (q (q (w 0x8d2486c54914d5 0x148c138838d1012 0x261e1a1852892cb 0x10aa4c6c3410d9d) (w 0x1eac3c749a58762 0x135c43947ab81ae 0x1ab42cc4a1189a6 0x265a2ccc08b040a)) (q (w 0xa5429446ad8ebe 0xbe41cc42958932 0x1f4c457838a932f 0x2bc50f48af8f4a) (w 0x292625c853c943f 0x293605c80b30c35 0x29ae10c827f1069 0x10b2544c3cf0a4d))) (q (q (w 0x13a254fc375079a 0xa0c28a482f905e 0x80609182009567 0x1fca527ca4f0a5d) (w 0x2ae604583e907d6 0x2210dc21b0f31 0x21fa1b8c37706e2 0x22c001487f8116)) (q (w 0x214604588508007 0x155a2aec08b0ab9 0x22c2ad45578116 0x164e04585928ab7) (w 0x163a2cac08b0b29 0x22c2aa458f8116 0x162e045858a8aab 0x1fca4e2c08b1389)))) (q (q (q (w 0x22c11047f38116 0x26ce04589b28443 0x28020d6c08b0359 0x22c5624a018116) (w 0x22e0458ace958b 0x2b3e0fc8363099d 0x164a571c27f1281 0x270c3224ae58ab6)) (q (w 0x75c0e684c89387 0x56c2ad858083af 0x13be1d284ee8b03 0x44004800d0c35) (w 0x157418e4ae78ea6 0xf441e48ad095d7 0xb3c15389b295db 0xd044c34aef8596))) (q (q (w 0x14a428183d4930f 0x9c0d143d58a46 0x7640824af1834e 0x52445e4af383b6) (w 0x160257ac461117b 0x761178231003a 0x16060c5830308bd 0x172e1f183df0b95)) (q (w 0x29f257bc1e50951 0xb8c5754a7d84fa 0x1114367844695f3 0xc962428481064a) (w 0x116a57dc041122d 0x120c57ec45d008e 0x2242e04aff890a 0x121c40d823b09ca))))) (q (q (q (q (w 0xf941ca4089890a 0x21c073439589ee 0x2c0643f852e810f 0x1182581c09f01b1) (w 0xc41784b0585ea 0x2c260a78446960f 0x111248dc91b0495 0x1312563c447158e)) (q (w 0x38c3a9855106f6 0x2c2e24284810906 0x2c2c3b984770dc9 0x6d60dc81b5042a) (w 0x62438982ad1295 0x1dcc0da81f908ba 0x6e6242848301c6 0x6e43bd813d0a79))) (q (q (w 0x38c3b981f9090e 0x197209ec4850906 0x6d409e81290426 0x120c397413d8ea6) (w 0x16cc45941b9890a 0x85627486290c3e 0x1a6405880a90b81 0xb2413882850482)) (q (w 0xf6c29e8777054a 0x4f40fc8483090e 0xf6e0da819f0316 0x1dec55388e3106d) (w 0x7e40b9819f07b6 0x18a42d985bf036a 0x17064b3839887b7 0x187c3ce86290b66)))) (q (q (q (w 0x120c1ed845c8cbb 0x2a2434c43db890a 0x9c413f827d0eee 0x7e424084870592) (w 0x14f43bd46998b7e 0x120c24382a5055a 0x18a434c86fc890f 0x121c09e84e907b6)) (q (w 0x13c41d2891687b7 0xf6c3b98aff08b6 0x4f4242832b0906 0x6e60dc8712827b) (w 0x117209ec1b5027a 0xf6e2428483008e 0x852243c40d0279 0xf74243877b055a))) (q (q (w 0x121422e8173027a 0x13c43b942158906 0x6e409e839d042a 0x6d419583db122e) (w 0x1214241845a827b 0x88c128413d827a 0x4f42338768836b 0x6e6192875e827b)) (q (w 0x9ec2ca413d827a 0x15443a9421584e6 0x16e43d28940864b 0xa0c3f9432b8592) (w 0xb321edc277073b 0x13e42884487824e 0x1b9615f88528d33 0x1204241813d098d))))))))) (q (q (q (q (q (q (q (q (w 0x1d4e27b85128e5f 0x1cba3afc54b0e5d 0x28cc3bb48538a8a 0x1d7c24280e30ed2) (w 0x1dec49787450906 0x1d16397832510a6 0x222459c95f1601 0xab43898223128a)) (q (w 0x260c13888b3054a 0x1e9417287b91282 0x17ec2f985f10b7e 0x1f1c2648363083a) (w 0x120c07181270ed2 0x4f439684850902 0x1dec27b87450cfe 0xc94429875f0eee))) (q (q (w 0x19fa044c1b90e5e 0x1d7c3bb8745113a 0xe2a044c0890dfa 0x27c413413d86fa) (w 0x1ebc3d88652864b 0x2242240c2ad046e 0x12162888483912e 0x91a329c2e7071d)) (q (w 0x1294296467f843a 0xb9c41346fd87ce 0x15543014713813e 0xdb62c6836c8e5b) (w 0x2243b984710371 0x163c0bb85568113 0x163602289168373 0x162e0bf858b0b09)))) (q (q (q (w 0x1cbe15782a90b25 0xdf4457474593ce 0x1da61b3841c8ebf 0x65e164819710d1) (w 0x21d23b9c1291515 0x1f4c3bbca7d09ae 0x28c2ab477b8ace 0x1ec62a787fe8f5f)) (q (w 0x10d23e3c37d0ca5 0x123428947ff857e 0x225e175838a90a7 0x22ce29384f50a59) (w 0x362471c4fb0a25 0xdf41c783990616 0x259e22a824c8617 0x28ce23c847f0c61))) (q (q (w 0x56613d81590469 0x244a429c28310a5 0x203a544c4b90582 0x9dc4714a8b815a) (w 0xba417b8aea91c7 0x2bfe0c7845e95d7 0x2c060a8827b0469 0x251a585c49f0895)) (q (w 0xf3c3494b0d8956 0x26cc1644b0f8e9a 0x2c4e26985109623 0x2bae17182fb15d5) (w 0x14da015c02b1569 0x12ac22e4ab58956 0x111258bc437162b 0x1f0451b4b1989b6))))) (q (q (q (q (w 0x6ea58dc6f70df2 0x22443541bb8112 0x234604488d090d7 0xaf23e7c0890f9d) (w 0x22442a42bd8112 0x254e044895290ab 0x32004c0890011 0x224008400d8112)) (q (w 0x1c6e044871a8023 0x1e524ebc08913ad 0x2244f847958112 0x290e0448a4293e3) (w 0x2b4a56bc08915ad 0x2245604ad38112 0x2af60448abc9583 0xdc24e6c0891399))) (q (q (w 0x22457a43718112 0x22604488bc95eb 0x1dd245ec21d0c29 0x2c5c3604b1d92e2) (w 0x2c7e0a486bd0da2 0x22f2590c0b30bf1 0x2430e44fb89f6 0x22f615585928c3b)) (q (w 0x1832591c7d31121 0x17e2592c0090022 0x3430b4b278022 0xea594c0090022) (w 0x1f144cb403b8432 0x44006861c8f8b 0x2ade0b08ab68c3b 0x2cae0a581470479)))) (q (q (q (w 0x2cb60b084950899 0x2cbe00480110bd1 0x2992598c9f512a5 0x2cce42a8a658582) (w 0x14f259ac2c10375 0x1fd626e82250fea 0x8ba59bc8910cf1 0x345934b3989a6)) (q (w 0x6fc1644b278012 0x164a00ec22f003a 0x1a2259dc27304f6 0x27c37a4b3d850a) (w 0x2ce428a4b3f8cee 0x2d06248844c9673 0x249a5a1c2fb0731 0x2843364b339666))) (q (q (w 0x10b25a2c8930cca 0x27c33c4b47825e 0x29261608a489693 0x192609581310c91) (w 0x2a8a5a5c12b0d11 0x83c0dd4b4d82ca 0x3bc0dd4b4f8412 0x21ac08280ff00da)) (q (w 0x2d4e2be815a96a3 0x6ea5aac165116d 0x21d215ac2bb056a 0x74c294481d903a) (w 0x17de2fb866e96af 0x199405480b10c31 0xede27c83b696b3 0x2cba400c1f91001)))))) (q (q (q (q (q (w 0x345924b2f801a 0x21ac46581ba964b 0x5fe0f3817e9197 0x131a0f3c18904a1) (w 0xba457c47c18f82 0x314065861a95f3 0x24c04e855c96b7 0xb461688af88abb)) (q (w 0x153c57cc36f0859 0x28742488b1896bb 0x71e0e3815a9633 0x22ea5afc7b9151d) (w 0x1cca45dc8750512 0x117a5b0c0cb018a 0x26434046b78d6e 0x2643424b638d36))) (q (q (w 0x276c5314b658d3e 0xa1443949db86fa 0xb74272487389ee 0x1c407d4b6785be) (w 0x2da61048af080e3 0x23ba5b5c1270cd9 0x15432f4b6d82c2 0x2cc05c873296df)) (q (w 0x2dce257845c96e3 0xdbc5bac3c70c55 0x2dde217842b153e 0x256e0dd888712b5) (w 0x24261be8909071d 0x49c1cc89fd0839 0x8240c181a693fb 0x140c1ff89d096f3)))) (q (q (q (w 0x2dee1ff862a93a3 0x1ec42a789d11349 0x2696097877d052e 0x2b0c4e8c4670ed5) (w 0x12bc4468af496fb 0x2df402f84670ed6 0xe4c42a828f0412 0xffc5ae488d8d92)) (q (w 0x140c24b862b16fb 0xa5444685250a52 0x8e25bfc1330a9e 0x11844468225033e) (w 0x12b44158af5099a 0xe644cb82f50ed6 0xdbc44885d50f3a 0x2dfc1e283cb0c56))) (q (q (w 0x132a415c37d0a9e 0x215428f8209096a 0x2d8c08d890a911b 0x1cca5bfc6810d36) (w 0x101c3154b8180be 0xf9452e878e9707 0xdf43e28890970b 0xc2e2f2830a8f8b)) (q (w 0x6ea2f2c54f1439 0x215455f893111de 0x2afe0d281a903da 0x256a241c4830a29) (w 0x2294223495b91a2 0x2b44688240970f 0x1f563ea88909713 0x205c55f4a6394c6))))) (q (q (q (q (w 0xc4452481782ca 0x1e32452c449088e 0x5740dd4abf855e 0x2e2e11d8241044a) (w 0x7a42974b8d91a2 0x26961e789a4971f 0xbc2472c8e501b5 0xf3c5494b9182ce)) (q (w 0x27964f289529727 0xb7a446c36f1119 0x205c46c806500be 0x1daa40bc1650ff2) (w 0x2e5e1ee8b9594e6 0x29ca5bac3cd16e9 0x2e5c3c74b9987ba 0x22442ea879d0f8a))) (q (q (w 0x103c5c147c586fa 0x6ec0448b729707 0x2e6e26d8505172f 0x21ac5a784b30f81) (w 0x1f0628786a70522 0xbdc11b884b10f1 0x13406c484b87d6 0x2c8605c8b20973b)) (q (w 0x17f25cfc4a308c1 0x276a5d0c0b90166 0xdf45174ba38142 0x21d44048a7c945f) (w 0x1e0a5d2c2191013 0x2e9e1be82e70f9a 0x92a5d4c1ed0325 0x23ec31f4bab82e6)))) (q (q (q (w 0x123a5d6c2e111f7 0xb8451c472d8e5a 0x2bee1b78afa975f 0x18ac5ba83750861) (w 0xffe5bb83f707fe 0x16aa487c90f0595 0x100454949039206 0x2dde4ef87189527)) (q (w 0x2ec60a381490345 0x1a6a5cfc2f5173d 0x1e3c41d85e11452 0x92241dc37d16e2) (w 0x240e10c837d1206 0x81e10682070375 0x106a106ca850f1d 0x17cc06e8915061e))) (q (q (w 0x17543e985750f3a 0x15043bf838d0bba 0xc3e04f812706fa 0x28a61e283cb0c55) (w 0xbfe0be82ff1115 0x1dfc5d1812b0d35 0x22f615388bc950b 0x29cc5d9c8071705)) (q (w 0x2e9c40a876b04e2 0x2056280837d05ce 0x273a481c2ad1205 0x273e5be85e506ea) (w 0x2e9e2f284db11b1 0x17942678505169d 0x273e3648491139e 0x2ed61e788090d35))))))) (q (q (q (q (q (q (w 0xa444358b4f0e71 0x274c5a783568523 0x2e4a148c4910522 0xd5e1c983dd0762) (w 0xffe09783b107fd 0xf741f2897d0efd 0x49c04f837d13da 0x1d5406983569727)) (q (w 0x179c2b3879a86af 0x1eac3c7820d058a 0x2aea106c219013e 0x86408d8a7d0b42) (w 0x1a6c1ab820c8b43 0x49c485420d8b42 0x1264207895286af 0x21ac292852315da))) (q (q (w 0x148e334850113ea 0x27c1abc37d06ad 0x2aee0a388d88b43 0x222a5dbc00505e1) (w 0x10520bbc17705f6 0xd7c46147d58faa 0x7d21afc5010a6e 0x128c07146b38d66)) (q (w 0x2ee61dc862a9187 0x1d32021c04308bd 0x11725ddc6dd08e6 0x11cc33c44b98972) (w 0xf5419e84ce977b 0x21c21eac4910fde 0x2efe248892709b6 0x71e45f81c70f35)))) (q (q (q (w 0x22425c4bc18afa 0x125c26744b98376 0x12ac256896c9787 0x2f1e24c81ba978b) (w 0x1eda5e4c2b90375 0x148c34247b78416 0x147c4b2809f168a 0x1312291c52106fa)) (q (w 0x2ee429c4bcb896a 0x125c56982bd0962 0x1b243f285250932 0x25f2569c5410a02) (w 0x74c223497d9706 0x2f3608d86909773 0x14043f289f510d5 0x73422349f58922))) (q (q (w 0x5cc5cf41cd958e 0x2cd615c8b34979f 0x2f4623a846f0eb5 0x20dc251817308c1) (w 0x217c479853305ea 0x17542d9879d0f72 0x2f4e15683e50bba 0xe625eac9b70375)) (q (w 0x1b3a5ebcaeb06fa 0x136c2228447130e 0x2f66248854b124e 0x1aac38c89f50d19) (w 0x2f763fe86dc97b7 0x74c0198a9107a9 0x2b1c2228447039a 0x1daa1eac491086e))))) (q (q (q (q (w 0x1d841ea8a9188de 0xf5646e86e708ea 0x132425188fb1165 0xcc178833b07a2) (w 0x111c0e6829905c2 0xdf421b8ac7088a 0x1a6c54883e50922 0xf542a0877f1746)) (q (w 0x1b9c23a87610eaa 0x8d21eac8dd0dfe 0xe342ee85671612 0xf3c34d80a104fa) (w 0xdf449387ef09b6 0x153c23a87610922 0x287426d8ac691f7 0x1d8424883cf0532))) (q (q (w 0xf5447d854f08ea 0xa6646e86ff0dce 0x25940a78a311521 0x1d84248837d0a36) (w 0x146e47d854f08ea 0x136c2828bb90535 0x1d84248851b143a 0x28447d854f08ea)) (q (w 0xf5414c86ff0d36 0x2cea14cc8dd0dce 0x77c3f9429b8ab6 0x12741e8852087ab) (w 0x23ee2038b2e8a37 0x259609380571375 0x23ba4ddc4750e99 0x29f2477c49f16ae)))) (q (q (q (w 0x2ac31d4a7d8432 0x2341df83888c77 0x8a4437826f077f 0x2dc4011810a84df) (w 0x2a2452480e70a3a 0x14041c983ad0256 0x2b82011c6c910d6 0x150c4d1410b8446)) (q (w 0x1a962a786a490df 0x21424d1c14d1575 0x103438d485185aa 0x2aee2878b1a8e37) (w 0x2e2a570cb2b1719 0xb4c57548f591ea 0x27d62a089f495d7 0x22323e0c5410f81))) (q (q (w 0xa5c3fb488d8a9e 0x52e0a587f49637 0x3623e0c2970f81 0xdf44f647f580ae) (w 0x275e15c89d69657 0x241259dc46f0cf5 0x14145e34b578726 0x14a643585250a52)) (q (w 0x3725c5c2f10899 0x2a8a5c6c12300aa 0x23c61be8bd311e2 0x2d025bdc3f716f5) (w 0x148c4be814f0682 0x1244537854115a6 0x1ffc3b584670ec2 0x148e37f877f0a02)))))) (q (q (q (q (q (w 0x148c1f2830f1725 0x237434086ff0eaa 0x153c1ff8b7e861f 0x23741be8393061e) (w 0x1dfc2a18754861f 0x237448185a1041a 0x8341878714841b 0x83646e86ff0d02)) (q (w 0x2e6440a430f8176 0x2e143bf85010a82 0x1d545d2869b0432 0xdf437f830f0e2a) (w 0xffe46e89d111ba 0x23c43b582f90bb5 0x8644568233029e 0x272a119c8dd0ec2))) (q (q (w 0x1b2453785410522 0x1d84119877f0523 0x1d545d2869b07fe 0x1c5414c86ff06fa) (w 0x2a5a119c8dd061e 0x194c2ee83ff8b66 0x237437f830f0e2a 0x119c5ca452386fa)) (q (w 0x1dfc28085430802 0x148e11988dd0a46 0x148c3b0854f139d 0x8641198133176a) (w 0x1bfc1be830f0e2a 0x83646e8299041a 0x1eaa119ca2d0ba9 0x1d541f28681024e)))) (q (q (q (w 0x1a6a187c8dd0efe 0x1dfc1068a8b13b6 0x1c543aa830f11ba 0x143c4d2430f91ba) (w 0x148e340811b0d36 0x6041048af116c1 0x2d8440d86c910aa 0x1686106822311ba)) (q (w 0x16842edc4750dcd 0x2d822d0c8dd0e2a 0x11bc3b58a3102da 0x124438a820d0dce) (w 0x194e46e85a10ec2 0x2d545d3888d1451 0x1d8432986c902ca 0x237438a820d0b42))) (q (q (w 0xab4392430f861e 0x2374187877f0b43 0x23d45bc87328ca7 0x1c9614b878b0fee) (w 0x1d543bf83e50ca5 0x2f5c48447ab91ba 0x15b43cf879d12c2 0x194c29183e901ae)) (q (w 0x1cc43b883930d02 0x1dfc18782ad041a 0x2152187c7ab11ba 0xdd44c384c5095e) (w 0x28c4222816d05e2 0x148e248854f086e 0x83423a882b0dcd 0x194e46e830f0f56))))) (q (q (q (q (w 0x205c2918a910dcd 0x83436486530ec2 0xc3e46e830f0f56 0x194e40b882b0ec1) (w 0x140454489d70869 0x20cc3c147ab8a82 0x1b241be87ab0ed6 0x1ffe46e820d061e)) (q (w 0x1dac2338b330ec1 0x1b243ff83dd14e6 0x83418785410a02 0x119c3b0420d91ba) (w 0xa2e14587e4861f 0x1ffe09081270cc9 0x2056029812311c9 0x1dba40dc4670e9d))) (q (q (w 0x49c31e482b88de 0xf941be86811067 0x1a6c090863c915b 0x23961f2837d1516) (w 0x176e46e85db0ec1 0x23941f285a10e29 0x1d543bf88ad0532 0xebc42345a191ba)) (q (w 0x23962338694915b 0xa6436487ab1521 0x168646e86e70b42 0x23c633580990d11) (w 0x1a52481c84f0499 0x2dea484c6f90142 0x10c6218842b06ea 0x1b2414c85231521)))) (q (q (q (w 0x23742d085db0dce 0x121c56a85b68533 0x168623386f68a47 0x2d8c5c2880f0e29) (w 0x176e46e820d011e 0x20ea407c85511e9 0x1d543bf83e5150a 0x27c3408393075a)) (q (w 0x29cc0118bb29077 0xa443b084670ed6 0x1a0441d85010a82 0x23c050809f0d36) (w 0x8e46e8299041a 0x1c9458d878b1701 0x298c34d4725852e 0x176c40b87610e4a))) (q (q (w 0xa64106808f06fa 0x237401186ff0eaa 0x205c1488b628bb7 0x14042a087c50ec2) (w 0x8c37f85db0efe 0x8e46e8299041a 0x232c0db84af15e9 0x119c3b58ac10932)) (q (w 0x2df405c8761122e 0x4e41e786c9139e 0x28434d83930a9e 0x1a0404782990046) (w 0x1bfc46e820d013e 0x13743d8429191ba 0x83404782970476 0x8a2edc2910046)))))))) (q (q (q (q (q (q (q (w 0x176c5b182990ca6 0x8e46e8291041a 0x13a431087d30f69 0x10dc438420d8046) (w 0x2ef433542918922 0x1b7c50682908533 0xdf4238847710f6 0x11dc50142918046)) (q (w 0x194e1be8a7a8bb7 0x29ea392c33b05e1 0x10dc22287b185c2 0x1f16248802306fa) (w 0x205e1be881d09d1 0x207621b8ac91461 0x12e65a7847d0971 0x29cc15c845b080e))) (q (q (w 0x14042a084350956 0x20ec0a4845c9077 0xa4401186d90956 0x6ec24c86ae9077) (w 0x10d438282b9169e 0xa4401186d90a82 0x8a15cc83b029a 0x11ac3ad443588e2)) (q (w 0x8c15c84350d5f 0x1196232874e8573 0x187c3a683e51105 0xae41be84e908e2) (w 0x27c1c647058046 0x20ec05d86789077 0x13a431087d306fa 0x20ee01184350dee)))) (q (q (q (w 0x16cc41d8a970e19 0x10d437b84e90c52 0x1f1415cc0230572 0x49c18a8820886b) (w 0x13a43148575013e 0x27d433243158046 0x205c18a80bb0d0a 0x1d3a18ac0231346)) (q (w 0xae418a87c588d6 0x8a18ac023086a 0x28c14d46538ca6 0xec4ff822f012a) (w 0x1dbc38c82190ff6 0x16cc18b837d0ef2 0x2f6a14dc6290ace 0x15043f2827110b6))) (q (q (w 0xb845a0814f0536 0x13a431485670ca6 0x10d415c8491102e 0x133a14dc3150046) (w 0x189c0fc87dd112a 0x1a2c09084e90e52 0x15043f287c104e2 0x8c14d87030dea)) (q (w 0xa4415c84910876 0xdf41f283968537 0x13a430f879d062b 0x53c5a046538046) (w 0x8c32987c48d17 0x1be214dc29b086a 0x21bc594465388d6 0x1dbc53783c50796))))) (q (q (q (q (w 0x1f9606585fc8f83 0x10d414d846b0f81 0x26523e0c0230572 0x2e9c58c80bf016a) (w 0x153c484867b079e 0xec00e481788d6 0x159c2df82ad0432 0x1c3a00ec4e90c52)) (q (w 0x205c00e803b88d6 0x27c3e98bbf04e2 0x171c1068621012a 0x8c1be87c109d2) (w 0xae421d8291032a 0x194c14d854f086a 0x2b8200ec023086a 0x15d44fe429b815a))) (q (q (w 0x1f7430f879d0c52 0xae61be84e90c4e 0x2d0221ac4710e99 0xdf401181650f62) (w 0x171e1488705003a 0x1c1642a89690375 0x1b42357c4710d5d 0x1ec60a4814d162a)) (q (w 0x1af23e0c4710cf1 0x2bec266481788e2 0x8242578ac315ea 0x23c40781af036e) (w 0xe4c40b86af041a 0x153c00e82910046 0x2416f40238b8e 0x249c446800d0022)))) (q (q (q (w 0x23641e283cb09b6 0x8c0b289a3174e 0xa4400e85c70a9e 0x8e26d8524803b) (w 0xb2a0dbc9bb0db9 0x1e1406b420d8e5e 0x149603585fc8523 0x1f22e3c4770da5)) (q (w 0xdc6078810d06e2 0x17420f7c1ef0375 0x11843ce87b90946 0x249420d82f50be2) (w 0xb6c319441b87ca 0x57c4bd463385be 0x32c0628633056a 0x1ac097837082bf))) (q (q (w 0x9d4140859286e3 0x118c27082508f0b 0x1e5c17a84a3054a 0x1ee41cb839b0ba2) (w 0x2c1432e43978f3a 0x1ee452784e90946 0xb3a231c79f1162 0x6fe13d8235037e)) (q (w 0x29b22e8c13514d9 0xb5442f47978276 0x213c41642d385a6 0xf941568a9714ba) (w 0x203e0918a5e85ab 0x1f2410c12d16a1 0x1654308407580ea 0x1846248881c80fb)))))) (q (q (q (q (q (w 0x1942416c4db124d 0x2eac22f483b86d6 0x21c61fa8a7290bf 0x195a44ac40f14c9) (w 0x1ce40dd48b186e6 0x136c2828b6d169e 0x87457247398922 0xcbe19782dc9197)) (q (w 0x69a14ac2950e09 0x22545e447058426 0x113c43d48959502 0x6bc10580729213) (w 0x25a63c28aee924b 0xaac4bdc1fb0599 0x1e4039496992d2 0x25ee157897a80e7))) (q (q (w 0x25f61678acf0839 0x2492105c20b0375 0x7fc167492580ee 0xd9c18e49878502) (w 0x217e17a885e934b 0x1aba3f2c0c50fc9 0x9c44be49cb889e 0x15042808491124e)) (q (w 0x189c3ee86290b7e 0x1aa635484cc92fb 0xcfe19f833b0889 0x1dba4e7c0971549) (w 0x11ac33d49d788d6 0x14ba4fac12713b7 0x13840fa49fd894e 0x116c490845c9407)))) (q (q (q (w 0x118e15684629243 0x6d2506c3430a4d 0x11bc36941b58312 0x8142aa859694bb) (w 0x1bac15686d48b2f 0x192e10c864a94bf 0x1c421dec3bd07a5 0x18c2531c743019e)) (q (w 0x251a542c6210f4a 0xb9c52b4a89895a 0x2b0641f838c9517 0x18c20dcc1750371) (w 0xcdc2474ac98912 0x12b41cf858c866f 0x642567c45d08be 0x2b4e22e845b008e))) (q (q (w 0x28411887d10a2d 0x204c18545178512 0xba4405430b8ae6 0x41c412415382a6) (w 0xf14215801d0e8e 0x1d04233873e9017 0x202e421880a95eb 0x10aa57dc4710e7d)) (q (w 0x2bea083c3c5020e 0x140c08388250bca 0x41e1e2880b003a 0x2b1a161c1f70585) (w 0x41a0eac44703aa 0x12fc29c410787e6 0x6c1c8480b8a7a 0x17ec2ba809d01ba))))) (q (q (q (q (w 0x116a00dc5f30fa6 0x35a412c4b70602 0x2ae200bc0db002e 0x163a582c28304ee) (w 0x2c5a58ac98312e6 0xe72023cb0d008e 0xe763d288d512e6 0x252c2748a4b1301)) (q (w 0x87401c8ae49497 0x924126801701b6 0x16cc4b085751496 0x252a58cc4e90c52) (w 0x1f0c4b54b1b824e 0x138e27183a28f87 0xb7616d82dd0745 0x27ba1d1c01d0e11))) (q (q (w 0x83c15a48c39186 0x2b242264af195e2 0x8d4118814f09a6 0x9fc0a1423184fe) (w 0x2b262b486da8287 0x2cce0a4814d08bd 0x52423386b70d81 0x2c364892f029a)) (q (w 0xd0c00382f09683 0x2d460a38449088e 0x1af65a086bd029a 0x1b0c40b4b418cd2) (w 0x2aaa5bcc6cd028e 0xab43d8437786ee 0x1c00780c30c1a 0x291c3d84aab8016)))) (q (q (q (w 0x5240a6845d0946 0x2aae3608b791556 0x5340a4800b0d6d 0xfb235bc6c11556) (w 0xab4527426584ca 0x1ade23586b687db 0x249a360cb410cd2 0x112a555c5010a82)) (q (w 0x112e0a681470922 0xa8a3d7c0950f5d 0x13fa0a6c14d028e 0x1e9446642a38562) (w 0xac627486210fa6 0x232a27fc59f0731 0x5c4b08249009a 0x5e2b885ad01b6))) (q (q (w 0x167e049809d0ab5 0x290a2d6c06d01f5 0x119c30b48cb8802 0x142425c845a919b) (w 0x29cc25584db0a0e 0x22f416644b98a92 0xd0450645099366 0x1942ff4a0d89b6)) (q (w 0x2d945524a4380be 0x1e6a5a0c6850d3e 0x2ce227fc37d09fe 0x20225bcc8050f4a) (w 0x119c3b2480986fa 0x20a602e882896ff 0x2a225c0c4f50d7d 0x124c2224b938602))))))) (q (q (q (q (q (q (w 0x2e660958104972b 0x7d23efc27f0fbd 0x71439440438086 0x8640a14ba38396) (w 0x3f41308104974b 0xa1408f82ce84c3 0x1b0c5c88a36974f 0x134c26b88ba9723)) (q (w 0x17ec3bd85f29177 0x10dc22c89468ef7 0x1e463c8816e88b3 0x2eae3b184670ed9) (w 0x121a4c5c5491315 0x2acc2474bb383f6 0x1fc25dcc511176b 0x279c2c947f19356))) (q (q (w 0xf944ee49ab92f6 0xd5419e861c93bb 0x7dc0dd43558772 0x2efe1bc8bc2977b) (w 0x23ae1b588eb1719 0xb7606680c705b9 0x1bb25e1c8dd0e01 0xdd430e4bc7819e)) (q (w 0x7041654bc986de 0x2f5e1fd842a97a7 0x133c26681d91779 0x24b407144cd84be) (w 0xefe1df826a925b 0x9ac27283c10a19 0x1fd447c87b48783 0x14362498a3689cb)))) (q (q (q (w 0x36a148c2910839 0x299c18347eb8fd6 0x1342ab43079412 0x2e44369405180a2) (w 0x194c38e84770922 0x1bd2504c33d11f3 0x27ee37a8b6b13f6 0x1c7423b87370da5)) (q (w 0x28b42f847378ca6 0x1bca516c3e5082a 0x1cdc3818a2d0186 0x1bca39bc6f506c6) (w 0xd8c5168a67817a 0x9325b5c9fb0dea 0x5cc27486290b66 0x1c744058b17054a))) (q (q (w 0x1cdc37683550ca6 0xcf41e983bb13f6 0x1cde5b587031412 0x202e5868047122d) (w 0x1c0c38384f7105d 0x1b4c5e484b9078e 0x1c041aa86a708ee 0xd5639b86531412)) (q (w 0x1bd4210842509d5 0x1bfa212c3550dfe 0x1be2369c35509da 0x28b438145a18b42) (w 0x1bfc21283630a8a 0xf4a39bc6d306aa 0x79416649fb8652 0x1bb41568a8f002e))))) (q (q (q (q (w 0x1bbc05e80cf0cda 0x16fc2fa84f70df6 0x10742f887b90bf6 0x17cc3d28ab31786) (w 0x151438184f7083a 0x2f0c21283630da6 0x1cdc37983550dfe 0x49c05e866c86ab)) (q (w 0x21fc26b88ae8da7 0x13dc1568a8f0492 0x1bcc36983549413 0x174a1aac4250e6e) (w 0xe2a212c4b10812 0x1c7437f45d385c6 0x1d2369c50f1786 0xd9420a405b80b6))) (q (q (w 0x18c2da407587ce 0x1cde09687068b6b 0x2132516c1c11631 0x140429c8ad703ee) (w 0x1dce156877283ef 0x159c050883f10e9 0x20fe2f987d30bf6 0xbc2426c43716d9)) (q (w 0x7ba016c02d068a 0x1fea0f7c25f039e 0x6648f809b0032 0x1c1204dc12115b9) (w 0xd642d4470580ce 0xe1c41e4359922e 0x764452823e870f 0x24d20ecc16b088e)))) (q (q (q (w 0x24e22d4c16d114a 0xca411f81bb0712 0x111c48b88a5092a 0x63c16d800502da) (w 0x117422d86870292 0x5260628223086e 0x766111843703b1 0x10dc0c7804508bd)) (q (w 0x1a1e23b87328713 0xb6422284bb09da 0x10dc1c486330bd2 0x10dc2d48149018a) (w 0x230436443898446 0x111c25d82f509da 0xe240a386b51666 0x17a20a4c4370292))) (q (q (w 0xc0c57f43898d0e 0xbbc25680088b53 0x188c074468785b2 0x13b41c4462389d2) (w 0x1124222816d0976 0x7640dd88a90d0e 0x2b2c22d8b33031a 0x16a4062822308be)) (q (w 0x2f520c6c4370292 0x112417780091152 0x88c0ec82db02da 0xc0421b85a9018a) (w 0x10dc5a88149031a 0x63600e86748293 0x2c2a0ecc01d0db5 0x28450842ef82d6)))))) (q (q (q (q (q (w 0x743a343898aca 0xd241a28a3688bf 0xede1bf83b6868b 0x159631087a515c5) (w 0x14640f183350fe5 0x260c4b982cf0596 0x28dc4c686c28b53 0x61446846878922)) (q (w 0x229453882a108ba 0x2c7a150c43702ca 0x243241ec47108d6 0x5fc12548758276) (w 0x714289417f8492 0x27ba0e2c2830592 0xa1419541eb83d6 0x17ac126432b855a))) (q (q (w 0x4522f5c37d0a27 0x1adc35e490d81de 0x18ee09b863a8d6f 0x1ce235ec3cf0f2d) (w 0x7bc26647399346 0xe261448388899b 0x205203ec47b00f9 0xaac52547978406)) (q (w 0x49609288ea902b 0x24420a9c0a302a5 0x4a411548eb8132 0x24464b88b148457) (w 0x1c222d4c9710b51 0x1db248fc74b154e 0x1224395493988d6 0x1e941708aad16f2)))) (q (q (q (w 0xb6c586472b84fe 0x25b4008800d0012 0x11740f68ad2931b 0x141c43849a38992) (w 0xfdc5a348718a92 0x11b43b643f7878e 0x284646a862093df 0x218a525c2bd129d)) (q (w 0xa0c1004863857a 0x12e620084b88403 0x1172553c14515c1 0x2b2e26d888703da) (w 0xdd44c684710d59 0x12ac43881d106de 0x6c60d885490a56 0xdd417880290351))) (q (q (w 0x12545968161099e 0x6c443d86af041e 0xdbc1b041b18a92 0x2b5e235869486c3) (w 0x10dc5a68165170d 0x9fc39588d495bb 0x2bfe274862115c7 0x2302585c4770dd1)) (q (w 0x13a431087d315b6 0x12f40d44b1586fa 0x2b7415084470052 0xa8621b8b4d02ca) (w 0x14520d7c1af1021 0x7439f481189f2 0x13dc0e289989633 0x18fc3d286450b7e))))) (q (q (q (q (w 0x14602880da9333 0x157406b49e993d2 0x18f258fc0db009a 0xa243df4b3386fa) (w 0x95c12a82488513 0xab44e18a8e84af 0x1c944d147bf8236 0x28c421b816d02ca)) (q (w 0x27406c49c3946e 0x7140dc404f809e 0x87c10e84d3048a 0x3661fd86bc813b) (w 0x2f5a10fc01d0e81 0xe942a683cf025e 0x2d745944245843e 0x1aba2a6c3cf06ea))) (q (q (w 0x10b42a685030bca 0xf3c122876b0a9e 0x91610f812f07f6 0xab4124809d0499) (w 0x1c8204ec243062e 0x265a2a6c9391062 0x1d8a3e6c37d0f9a 0x11bc3b64b4788ce)) (q (w 0x11742518a8e96a3 0x16cc2df819696d7 0x2b3e0c48ace832f 0x1ff45b6cb150ef9) (w 0x2e1c54c8756970f 0x2d44374890116da 0x2ec1d749018dd2 0x2e1c5b6839309e2)))) (q (q (q (w 0x1d5a5c8c7171533 0x24043c08b87170a 0x12ac4f849019722 0x1514255892c9723) (w 0x141c2038538925b 0x24541868416977b 0x17543e9879d0be6 0x1f6448a441787ca)) (q (w 0x105c1c583090622 0x1e0220bc3e506fa 0x277c5b647d993be 0x2e1c20b8756922b) (w 0x1c5a48ac9150f02 0x1d5c480818905aa 0x59c59042d5970e 0xb543b684670ec6))) (q (q (w 0x6a43ec89010d06 0x198403387050426 0x2db448086830252 0xb5648a8b870eae) (w 0x34c5b68b8716ad 0x2e1438b42d585aa 0x2db44ef87811532 0x24e2330cb870eae)) (q (w 0x1b3636687210542 0x1b343ecc92f0ef9 0xb42366c6610e92 0xe441c6837f0702) (w 0x1f643668b0a9203 0x255a366c6610e92 0x2b1412447d98236 0x1e1a48ac4d706fe)))))))))) (q (q (q (q (q (q (w 0xd24250478780ae 0xf9455f41db83b6 0x2a66093841c8693 0x2702242c48b0909) (w 0x170255fc277043a 0x1c0a2e0c79f0f3a 0x8441054ac593be 0x16cc3dc8a088417)) (q (w 0x8462fd85f30be2 0x28262ee8575163d 0xdfc1db808513d9 0xa0c397887f0af2) (w 0x21b456685f304ee 0x13dc20c87a70136 0x19142df8772810b 0x15e618f89fa876f))) (q (q (w 0x172609082850b91 0x219a14fc3b7053d 0x2ec37643b7855a 0x1ff437a8bc3072a) (w 0x2b1427883a90de6 0x38c25187c893db 0x1f8c38184f707ca 0x19b40938bc30de6)) (q (w 0x230a3e4c7fd0dea 0x49c20c85f10f72 0x230e5e187fd0dea 0x22bc4fdc5f30ed1) (w 0x2c2e58f831c958b 0x191431f857505ca 0x1bbc37d86ed151e 0x13dc3fe86f5024e)))) (q (q (q (w 0x128c0678b219786 0x230c1f083e701c6 0x2db63fe86f50cda 0x26643d28ab30e5d) (w 0x266630384f70c7e 0x1f744b0876913d1 0x191432185b30aea 0x1bec37682ad151e)) (q (w 0x2f0c27b81270dde 0x33c5c3c7fd0dea 0x1ff437a8a410946 0x2db437b866d1186) (w 0x1f263f187c90e06 0x1904424830d0735 0xa941f2841b0f1a 0x6242a281e70e06))) (q (q (w 0x2f0c3fe86f509da 0x19b409388a10de6 0x1aa20f3c7fd0dea 0x148c56a81f90be2) (w 0x12ac49683dd054a 0xe54381854513c2 0x2f0c37981e70dda 0x1ff437a866d024e)) (q (w 0x1bd420689e083cf 0x49c436439b8ffa 0x2f0c27b87fd0dea 0x1ee44ba82cc8837) (w 0x17c42df82e5073a 0x1bbc37d85fb0be6 0x2f1a1cecbc309ee 0x43407d4523855a))))) (q (q (q (q (w 0x1fc0248957011e 0x82c0dd806d0106 0x1fcc32781df0e6e 0x2a643b4836306d6) (w 0xf9c1f0839d11ce 0x9c438382770506 0x1a9c29188390836 0x1bd409386ef0df6)) (q (w 0xe6c38184e10ffa 0x136c5e184370dee 0x15cc2de88648a47 0x1bb45908b1f03ca) (w 0x1ff437a81270dde 0x1da418e87f3019e 0xa0c1f383e1073a 0xa9441c841b04ee))) (q (q (w 0x49c37786fb0a46 0xe6c38187fd0dea 0x22ac5e184370dee 0x1f24270843703ce) (w 0x27ea0f3c9ed0cda 0x79c2d0439b85ca 0x1ff44f68b56873b 0x8443b4887e8837)) (q (w 0x2e1c156895f157e 0xab448e886d0506 0x1c0c27b80cf0dda 0x27b433681270dde) (w 0x79c37c87fd0dea 0x8465e1841b0de6 0xcec44983c30c39 0x133c52a84b106aa)))) (q (q (q (w 0x83c26f82e1098e 0x254c24a8ab7165a 0xd56353840d14ca 0x26044a88ab3002d) (w 0x16fc2d987a5090e 0x49c2fd85f30bea 0x49c2a28354802f 0x1ff437a89ed0cda)) (q (w 0x8441ce841b0de6 0x79e0f386f914ba 0x167c39789fd0b25 0xa0c3e987b91202) (w 0x21642f985f104ee 0x84627b81271532 0x182418e848f0d31 0xe765d1875286ab))) (q (q (w 0x13a40938adf0c4d 0x1bfa20dc3e50787 0x1bfa26fc1e70b8e 0x1bca291c1e7162a) (w 0x772291c523019e 0x4a450941dd805a 0x79c32986fe8b43 0xa142d4841c8b8f)) (q (w 0x105419a85108b53 0x1aa615585548c3b 0x131a37bc3e51539 0x1a842a9864f0426) (w 0x1f7437a852b09be 0x3a4244850f0c4e 0x128c31087a503ce 0x291c0f386ff09d2)))))) (q (q (q (q (w 0x2aea37cc1e70dfe 0x22441c582e108d6 0x1c1e38081e70dfe 0x23e423583311089) (w 0x79c37f86ef0df6 0x1344123852f03d2 0x18a42d9870709ae 0x1f7403a86210fa6)) (q (w 0x187c3dc84fd0c4e 0x148c37686f509d2 0x1be438081e70dfe 0x1be629186ed055a) (w 0x2cb4207829d172d 0xb8440584370956 0xdf41c5871d0ca6 0x1a9c27486210fa6))) (q (q (w 0xe4c37c870309be 0x16a2383c1e70dfe 0x1c1c533471d8242 0x79c4fc86fe8e6f) (w 0x1bd439b866d024e 0x12243ca86528e6f 0xd8c1a6826d0d32 0x1bec35387f11532)) (q (w 0x1be438184df0dde 0x49c39b83dd0e0e 0x18843d287d30cda 0x1bd427486270fba) (w 0x1b4a329c1e70dfe 0x13a437c870312fa 0x1c040f386ff0dea 0x19b437a81270ca6)))) (w 0x194e38386f3017a 0x1bfc05e8b150de5 0x77c56946d383ce 0x6ef80fa))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(11,480521242560794359809679544054430009057305),(12,84629271732816998652125189),(13,194065949990917),(14,2072663),(17,1153060608063275196),(21,98967322140813),(22,1613965),(29,126456051998774),(33,1040455772025569448),(35,140203236565127),(37,1261030437799796743),(39,153934379556869),(40,14647975838707079127058),(45,7674566194725924208775),(55,7563957791726800871560),(56,56825896815999337094086789),(57,515045625780947561594479673489),(58,193522570109007),(62,4095636594410358423596),(66,2576175536713918174877728993984544),(67,972865490711109768),(68,1040433780048076967),(69,1842008535035191302),(77,563017030140936221),(78,7708108024709214460612605422936068),(82,6198813158030546354216),(108,1139534415212552337),(113,1121527164602957921),(116,208915733127276),(129,7564052382712138514580),(131,9445872500154771898583),(133,1031424932129742981),(136,53332421566496),(146,53327991832593),(158,22817726532),(159,548888),(160,224307217989731),(161,563016477431971876),(162,127006881996969),(164,127008962437301),(165,9408839381174900383916),(166,15369609379),(169,369324309858295813),(172,1387164214124453908),(173,10773348923201055662084),(175,8523256050199297278088),(183,810742502202318980),(184,1026915284316102788),(187,3210102794234831904775),(191,93702598165046504173404166),(198,139102583455768),(200,819750800968704134),(201,1035927981531652230),(203,130868507639794965915443237),(214,307041168527758110209454997532),(215,138551150108828),(216,140202833453177),(217,138551150149788),(218,1040435979809628329),(219,125359359328352),(220,2150098843603716459575852614696964),(221,102266259734690),(223,11807303344999421444116),(226,14020966716627682312237),(227,762659319474222659128772468740),(230,8707894651362471190696),(232,140753461969069),(234,8707894651362471116941),(235,130855843766437),(236,139102583586856),(237,138554371768461),(238,8707750515283405938852),(243,16711581748),(245,14093884498192558972975),(247,105016045478050),(250,8523413684433464918150),(251,9445881522747390787746),(256,1441220603255398417),(259,837766848812695697),(261,102266460979345),(262,122113314269300151577575456),(264,21104029996760417688535306623449767942),(266,1842030525804879918),(269,1387141674538803225),(271,139103657705574),(272,262462330902642123870004674578),(277,53330340814865),(280,114859317089171251877290004),(281,22884892759),(283,1720444885033271351),(290,1139537164662710374),(299,170428396429367),(301,1139542110049312935),(304,623988277361513036796581281932),(306,262472306053458114634320543810),(309,124258908332187),(310,311992929939422362203222278210),(311,75566202618110426616389815),(324,11363757328498918924313),(325,9445881522749269713084),(328,436893146467737620),(330,9445872497403442348194),(332,1026913084218744856),(333,815247201408360601),(334,140203706269883),(335,38388006895679899986894865),(336,9298199470569766068386),(337,1720444884026351671),(344,68727597793300),(346,105015642783906),(348,66526963752985),(350,1148522920622260386),(353,1144045709810942134),(360,3911115110478472429574),(361,1540300898059345987),(362,138546787311669),(363,216060880781411),(364,887298196832829572),(365,896305396087570564),(366,999917878961782916),(367,124804368744580),(370,229256563826765),(374,186923754921989),(375,9335083949869669720237),(376,13691822212),(377,15302434948),(382,12618036870511105556559),(383,3800421137435417001991),(386,16711950489),(387,77077507502626044578029774),(389,235851082833940),(391,136354743648359),(393,106398017173118713994616852),(394,188025011970135),(395,1491011),(398,15053020595190753755202),(400,923326993851793540),(402,1878038432035807257),(403,932334193106534532),(405,572025875844169757),(406,986377388634980484),(407,65894242622850078675615876),(411,1639370194458026028),(415,125909249695949),(418,127008962617485),(420,14093884498192760496175),(423,115465402853049207104331808),(426,8276163990502581445083038784962604),(427,53332152623124),(428,9408965495159814340742),(431,1153061709319626942),(432,8781663611061588770958),(438,262472305868950137102397882384),(440,8301741983532678447237),(443,8302034751047588880529),(449,14020966716623521423392),(451,1017933924859789459),(452,8389042205),(458,572025878663061559),(459,124830114095222515898761303),(461,563005485268705312),(462,114852638899400971724890144),(465,139102583701558),(475,11806488217657130016797),(478,1135030266232406171),(479,124259176767643),(480,9372081020809457844379),(481,66526963810329),(490,433311053604868139712348897324),(491,138553499295900),(493,309517049676330112222436499502),(502,1720444884764966967),(504,7674552683927042113669),(507,1153045214363517085),(511,238052790689845),(514,139102919516317),(523,69825498636320),(525,572023679639805977),(530,140204712845519),(536,77380403053827704053039224),(538,125359358943328),(540,1697874653382606856),(549,139103590449315),(555,1157564758922084448),(556,1121527164602982526),(559,139104865665144),(561,15238051006225121468471),(562,1035953273654157408),(574,9445804942310728138925),(576,572025878461734967),(577,563017030409273404),(578,563017030409273421),(579,1441205211233648665),(583,1639370194458083372),(592,1135037413527748780),(596,1648378493358686254),(604,1148544913673363618),(609,9482657902458339401864),(614,1153035866635477154),(620,1927607717301207090),(623,12080971828),(625,999917878962077875),(626,47831507476500),(631,139104932864215),(633,16711950551),(637,15237573608719084118071),(638,1720444883154198590),(639,3210048753788418170905),(644,1000352269719127415096804188192),(646,127008962617540),(649,3210102802481974534182),(651,4612235516959112183837),(653,9445872513899338244253),(657,12282396724),(658,76772582480773367045603454),(660,9445872497402972487837),(678,1135015968889602169),(682,1751958533056086060),(683,1787965337157812228),(684,68723503702036),(685,1823994134176776196),(686,1842008533156143110),(687,572025877656272925),(688,229256563998828),(689,1873515038850056200),(690,207266465685557),(691,3547445),(692,8412530502476195242009),(696,3449113),(697,3514649),(698,3547417),(700,138553499295951),(701,3547421),(703,3252517),(704,1040455773166313607),(705,3186983),(707,3252519),(708,3481897),(709,262474118076930293647676858374),(710,14362984647),(711,1783483730447679532),(712,14794766178158820032578),(713,1819512527466643500),(714,1842030525603495980),(715,32038674262801896899411984),(716,1176501089039917271056484411686916),(718,14942340130748496445506),(719,1823994134646661126),(720,193520556818449),(721,28790530068),(723,208923115102330),(724,63145470000283397004500115044417404957),(726,56825896815999337094086801),(729,3547447),(730,62870636635070971340005509),(735,3547457),(736,1860034479557951543),(739,15436513332),(740,563003285104361501),(741,119687567288493311217205314),(742,14093884498193632993367),(743,1945622115810689074),(744,1139534415682830481),(745,22817685581),(747,6912925716),(748,140753461944496),(749,15302197369),(751,572025878663061574),(753,1396185707164639270),(754,1139548160047980764),(756,756685010740740136),(757,391851654649405478),(758,1026900988382969956),(763,819740904289386517),(764,1134987379439861884),(766,1143994578694602878),(767,963850593599782998),(768,3449189),(774,819735405523927094),(776,9335092958717722132648),(777,1261030437799796756),(778,1860053722890649650),(779,1035908187637710950),(780,684627416702812184),(781,1008886589873487968),(782,114860939934234693262360653),(785,69827377963116),(786,846776246755106969),(789,1117012568181407864),(790,1116993323170562168),(792,1711436586065690677),(793,69822218352273219801628804),(797,8117414155484079988869),(798,436900846740586528),(804,88520953921552),(805,238048428613685),(809,15033860148),(814,1697904892972613687),(816,16912449623),(819,1148557008569802909),(824,1148556458747240655),(825,1153052361860325581),(831,1396149973305188390),(835,139103724937437),(837,139103590449189),(844,208915598770267),(848,23623114769),(850,139103322087600),(852,14352044305545041469484),(854,1026940575633997924),(855,15436906617),(856,139653278580805),(857,72241841135667322746634374),(859,1335449),(861,66524144877606),(862,1139534415682314385),(863,563017030140674077),(864,1335320),(865,139103724937380),(866,824258248953725061),(867,4685909895567288541209),(869,237503035449404),(870,138550613057660),(871,13691822245),(873,12080848948),(876,139653278580857),(882,1153061709118447799),(887,39549218670823600835146506145616052268),(888,125356540370998),(891,4686036011202611175479),(894,14093884496543895789647),(898,92919873872017),(905,1878056573977665561),(909,1148557007630278818),(910,7708187255893969360900892949757981),(912,138553766936697),(914,14027366532),(916,66524480405536),(917,1878126947084050485),(918,32947139744644019507281964),(919,1819524075560099884),(921,1116972980930379896),(924,9445872514449094074537),(925,1153061709319880919),(930,314468810091802611547632033836),(937,1711437685778645052),(943,1878069772278227021),(948,193520556679200),(953,11806488217656794357777),(955,186937646686237),(957,23689863197),(961,1540287703718486098),(962,1819512527667970077),(963,3579091711206761898004),(964,99517413433477),(965,846776247090651269),(966,1720444885033271358),(967,22952001623),(968,445709195115306919975552450692),(969,22818021444),(971,34087612129297),(972,1387141674136125465),(973,1387141674270367769),(974,3383639),(975,3383607),(976,1585320400316006417),(977,279253417023766553),(978,3416445),(979,4612235510914549776416),(980,130857387319462),(981,1148557008704020642),(982,170432557203511),(983,1787965339506745350),(984,15503483006),(985,1148557009912430812),(986,22817726484),(987,936844940499099784),(988,3383679),(989,3137917),(990,10268737622),(991,38387896273747409478328345),(992,125354527105048),(993,11437553349376742924335),(994,126458870571104),(995,186923755429908),(997,1724931989905735712),(998,56630687858708),(999,9445881510652762488994),(1000,3121461),(1001,3416405),(1002,454916894987272272),(1003,139103590695108),(1004,306260719257681928),(1005,3579091736498885148704),(1006,3514721),(1007,4611965270744698748960),(1008,3449173),(1009,140204444541154),(1010,139650258731134),(1011,1720444884831944759),(1012,8449626689444714094714),(1013,66522601168904),(1014,1387138925356941332),(1015,1153060608197492924),(1016,114860497212376374477168672),(1017,262470492037476332793191841836),(1018,153934379556884),(1019,103366241001619),(1020,1031423831812808851),(1021,544965795038658580),(1022,2040033),(1023,85772108308513),(1024,175934679687200),(1025,66522601168916),(1026,3416373),(1027,1153060606586618013),(1028,47832312987677),(1029,1148544913942167758),(1030,436893148883714068),(1031,18790686737),(1032,208915598630972),(1033,3514709),(1034,66524144853024),(1035,15302156409),(1036,3449209),(1037,126458870407264),(1038,8707903660211597377704),(1039,7564052382712339865754),(1040,76472675441733133644497041),(1041,1153060608801546448),(1042,1148544913740849359),(1043,1878038432035807252),(1044,1040428282288414855),(1045,139653412798505),(1046,1153060608197550268),(1047,68727665008700),(1048,127008962560166),(1049,436900846740586521),(1050,4686035977664687652902),(1051,1396185707164614694),(1052,572025876314030112),(1053,819734303528853558),(1054,10939777145),(1055,194067829268509),(1056,1157562003633438744),(1057,16980582616),(1059,17114800344),(1060,3449175),(1061,572025877991907383),(1062,1139537714687090857),(1063,3137847),(1064,3911083585281550499844),(1065,1711436586065633325),(1066,1139514621721690274),(1067,210565000568892),(1068,4612235510913610252320),(1069,1387141674270367780),(1070,100617461989524),(1071,11438021781463423705138),(1072,792726454156796037),(1073,9408681751339047633058),(1074,1441221703438303264),(1075,1441205211233746973),(1076,1396149973036736550),(1077,1139514621251829917),(1078,4686022487209387999264),(1079,140204712927439),(1080,140203236532443),(1081,572025877655953428),(1082,9408852909568585605265),(1083,1387177408264028180),(1084,188022797295686),(1085,15436415097),(1086,2287666510258040471572),(1087,314470321470415540720478142508),(1088,123159866179671),(1089,227055460081746),(1090,186923754954777),(1091,1148555905367113890),(1092,4612235516959716245536),(1093,3210102802481504731174),(1094,626465670110148971608518500514),(1095,22817841172),(1096,22817841234),(1098,1153061706232332450),(1099,186923755389005),(1100,17114800353),(1101,1711554783766609940),(1102,8389042201),(1103,208915598884917),(1105,1153061706299728048),(1106,125909249327253),(1107,140204444541157),(1108,1017933926738911410),(1110,1148554809211273368),(1111,1878069772278186061),(1112,1008921229388414992),(1113,945862663279975253389777682526),(1114,22818234436),(1115,103366375415972),(1116,7969808689242353901701),(1117,563009330606399517),(1118,1819512527802261548),(1119,1387138925356941337),(1120,8120885318),(1122,810740300292358169),(1123,103366240837765),(1124,454916890826055700),(1125,77380661308224392471609506),(1126,1035908187637710949),(1127,1261096408027660296),(1128,851279847053607069),(1129,1711554783766675516),(1130,229256563556412),(1131,141303955308668),(1132,139103590695076),(1133,99517749108884),(1134,2072825),(1135,1387137825643986969),(1136,92919739514929),(1137,208915598770235),(1138,126454307004444),(1140,92368640614409),(1141,47830903529497),(1142,3579028655863706583048),(1143,9445872502354264948909),(1144,756690509506084885),(1145,1720444882952634419),(1146,846776247426293908),(1147,226505905651744),(1148,1139522867991355444),(1149,9408843893572164190248),(1150,153934379614233),(1151,12987660880249826844704),(1152,1531282152656896006),(1153,210560637919270),(1154,136904231796888),(1155,136903560200289),(1156,11275280487),(1157,45082124427284),(1158,8191210155471317213326),(1159,2287666498711490560008),(1160,14611532850166615097376),(1161,1153061709319880894),(1162,6287861445941593048639937997889580),(1163,117661570228358),(1164,170427993727014),(1165,12618969110135272038438),(1166,572025876179771424),(1167,96723437479030160015982640),(1168,1071983720075542734),(1169,62870636653085369849487502),(1170,7674764365205163180177),(1171,1153060609606852796),(1172,125358687567913),(1173,9371909852130196578344),(1174,1148554809680838753),(1175,16711868569),(1176,124807187701924),(1177,124806717800596),(1178,1031423832416747653),(1179,131403921899695),(1180,138553901154425),(1181,8301827554674377588872),(1182,66497856797758229383905413),(1183,1139540462862303355),(1184,208915733127228),(1185,8781650092566125265041),(1186,104465887043719),(1187,130857387729094),(1188,1720444885033402430),(1189,66524614623264),(1190,1135007172124975158),(1191,9445881505702812680354),(1192,11438134387407160565815),(1193,9445881505701738938530),(1194,18858147860),(1195,306262368525123592),(1196,436886549196644360),(1197,9408654724793481052317),(1198,4686035998008270110752),(1199,572010485097414688),(1200,170428463505427),(1201,1585336894333083680),(1202,3579091732647842619412),(1203,11437481281888174194743),(1204,122113314174696520581120029),(1205,14094708658021262041135),(1206,1144034165945630846),(1207,3137817),(1208,25502392427),(1209,25502392379),(1210,1720444884831576111),(1211,8449626707038980866180),(1212,22817841243),(1213,1441221702901375008),(1215,140204712902846),(1216,170427993694255),(1217,1711543788650209312),(1218,1261030437799796741),(1219,1441176622521909277),(1220,1153061709319692471),(1221,1148544913673683120),(1222,69823915673428575969886334),(1223,210015244501051),(1224,175934544527392),(1225,1441221708136013856),(1226,108312969494662),(1227,188023401275474),(1228,122115638559063887429009484),(1229,1148555359436914878),(1230,140203236311206),(1231,1148548761762906235),(1232,14093884496543492988990),(1233,71939794170728999500038312),(1234,123314344747334449559617602),(1235,932341890627543180),(1236,127008023109777),(1237,435582533303409925842092692377595275452448),(1238,269902968788186869195566759980),(1239,1585320401457225760),(1240,138000857333908),(1241,1819512527466668073),(1242,1441221702968533024),(1243,127008761110703),(1244,981902380337037398),(1245,125359358738473),(1246,1148548762098712766),(1247,136354743648297),(1248,279256165937201184),(1249,8781713155606768435381),(1250,63473212927221098099327446318045315116),(1251,22817759300),(1252,279256164393492500),(1253,15301812327),(1254,76473265944715673285705885),(1255,153935184896025),(1256,136354877866085),(1257,1153060608197230779),(1258,1121523315238101158),(1259,139653412798585),(1260,125356539822121),(1261,126454038732824),(1262,4686035998007800332320),(1263,2089209),(1264,1148554809681100897),(1265,9445881514501657575622),(1266,1153061707238965410),(1267,122408425186410819356295234),(1268,46525555980964327598627045309352714258),(1269,127008023109798),(1271,1135033558257049641),(1272,9445881514500113580177),(1273,936844940499099788),(1274,1035911485299892257),(1275,186922479886361),(1276,66526963810336),(1279,1396172513025081391),(1280,421967749342159459622661963987299036446724),(1281,8523287574847604195462),(1282,7674638256168252850309),(1283,125354795540508),(1284,1842159718756515865),(1285,229256563490836),(1286,1139535514053419196),(1287,991299),(1288,207266331000892),(1290,193520556818461),(1291,756688859836743720),(1292,92369245470760),(1293,1139548160517742812),(1294,1153060609606852828),(1295,7969808679346279424133),(1296,119687567256963715040862274),(1297,126455112474664),(1298,4612122919274128310304),(1299,62870636653085369849487496),(1300,9335169517714511872120),(1301,125909249466541),(1302,2454434025279744316572234514956313),(1303,56631627595863),(1304,129757876101284),(1305,208915598762037),(1306,76772988214544303783600168),(1307,129757876101316),(1308,127008962543725),(1309,6457112614906776092808),(1310,100616589312040),(1311,6678478045741919027240),(1312,1121527164602982497),(1313,7895967656007152246870),(1314,1031423832416821381),(1315,572025880273862718),(1316,1148555359436914863),(1317,9445881505702342918306),(1318,123155571048544),(1319,14093884495994609451063),(1320,1126026915805282482),(1321,1387141674270367764),(1322,37385543032852),(1323,53330877587481),(1324,1139536614907412668),(1325,153938137653268),(1327,1144014372185038888),(1328,1441185969645789209),(1329,7181353014),(1330,140754602934447),(1332,8302034753247350751377),(1333,572025875844210726),(1334,9335065933273747423377),(1335,140204712960220),(1336,1031427680908943508),(1337,1153061709118496990),(1338,3539065),(1339,9445881514501254799550),(1340,1153061707440578750),(1341,8120844356),(1342,169328482099229),(1343,1157556511243518116),(1344,140754602811582),(1345,14020556928097073471548),(1346,1697925787183579189),(1347,436886550001983513),(1348,127008962633926),(1349,55531847000089),(1350,572025875844038685),(1351,1720444884832075831),(1352,136354877866025),(1353,9445881507354093748381),(1354,170432825581618),(1355,170432825581621),(1356,193520556703769),(1357,1153061709051387967),(1359,9445746397714998100125),(1360,9445804952206936891567),(1361,127008962543780),(1362,153933574250516),(1363,8523287574297177202836),(1364,1400686560898859058),(1365,140204712960188),(1366,208915598770229),(1367,28790472791),(1368,38387453493361538668937248),(1369,208915598884909),(1370,1153061709118496958),(1372,2576128491667288936085707345477676),(1374,9408654726442077364369),(1376,1531393202123612180),(1377,127005338443912),(1378,4612235510913744609312),(1379,8707894651362471149736),(1380,68916667739741308687400985),(1381,77078282337941328869294242),(1382,4686036005155297280032),(1383,1040455773300646057),(1384,981897982155882520),(1385,8781690634856698331304),(1387,126454307168284),(1388,1878069767647412269),(1389,22817685575),(1390,1040457420152053892),(1392,815247201408360596),(1393,229263543345205),(1394,262463237744553761983627837444),(1395,1008926177124515936),(1396,562967547553718292),(1397,3911115115426409390098),(1398,9335047910074916995096),(1399,122113314174699270299787296),(1400,7047480487808731463813),(1401,8744747577974843482260),(1402,126459139768406),(1403,1648378493358686257),(1404,9445746397716005118112),(1405,125358687854678),(1406,130857387704455),(1407,125902470979637),(1408,1387137825308483604),(1409,153935184863240),(1410,2576175536713622981926657091674158),(1411,13691822229),(1412,129757741858853),(1413,693278461854797997441164771353),(1414,140203236565190),(1415,9335079443514820132892),(1416,122113314174700370147098665),(1417,208915598770227),(1418,991319),(1419,140203236565158),(1420,139103523487844),(1421,544988885386919961),(1422,25503432811),(1423,1842126183651868697),(1425,27985223762),(1426,981897982156128310),(1427,1135026966690889852),(1428,1035947774888738918),(1429,436900846740176916),(1431,981897982156013608),(1432,9445881521098122952866),(1433,53332622893088),(1434,140200551743650),(1435,1531349227832754200),(1436,14020912673427993042980),(1437,126454038077464),(1438,756690507694317608),(1439,1008905282778824725),(1440,1261147544110694526),(1441,188022327492615),(1442,98966516727829),(1443,138553766936679),(1444,1026904284635504661),(1445,756693258352263196),(1446,1040457421158785193),(1447,102266461036706),(1448,138553901154345),(1449,14315123785353289572356),(1450,1031427681043259561),(1452,6678405983748827086872),(1453,123157584314464),(1454,9335065933273747808416),(1455,1860056473280561207),(1456,136351723847800),(1457,1116978479696379925),(1458,1144000077460652053),(1459,9224173766658688598148),(1460,96218610188421),(1461,115460939186863923771949111),(1463,1116971880478351369),(1464,136349710581880),(1465,127008761045158),(1466,9150598491985956544632),(1467,136901412503606),(1468,1878069768117198884),(1469,1117016417612955768),(1470,1139534415548506272),(1471,139653278580839),(1472,1130472232456798237),(1473,1148554259388268664),(1474,69825498636343),(1476,6678505071188846551193),(1477,1062975419832369284),(1478,153933305774097),(1479,14093884496541143916583),(1480,9445881510651822882961),(1481,127008962699471),(1482,125909249663172),(1484,8117414155484080013452),(1485,9335183031808640229538),(1486,153933305774087),(1487,127004733988935),(1488,139648245465214),(1490,563016477566214180),(1491,1441220603456757777),(1492,1035927981732978822),(1493,138553902006396),(1494,25704308818),(1495,127008961830981),(1496,11812544675),(1497,11806353090425982885913),(1498,114861382656092463096954956),(1499,13691822215),(1500,14021164875011286925388),(1501,1026943871618064480),(1502,140754602909886),(1503,1153060606586519697),(1504,960734561463161961629331169284),(1506,1076487319165960318),(1509,1153051260939264175),(1510,1008892084880678937),(1511,127001042673703),(1512,15436906537),(1513,1441185968907722784),(1516,139104932896956),(1518,136900472733736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba379c6110fdd 0xfc0c946f58f26 0x2194091864e8df3 0x148c37681f90426) (w 0x193e26f86d30cda 0x16fc32786a511f1 0x1bfc32984e90c52 0x7a4126464f83ce)) (q (w 0xd44156807d0cdb 0x1ee40e2878d12e6 0x187c2df85b30f4a 0x13a452386290c42) (w 0xab4327870109ee 0x79c37f85230dda 0x1c0a0f3c5c7089e 0x137c2e381e70972))) (q (q (w 0x208a0f3c6530d4e 0x7bc26544b98a9e 0xff4258836f0a76 0x249c1e283cb1372) (w 0x140435a85e50922 0x148e1fe8af889bf 0x14ee1e283cb1371 0x171e1fa83fd1371)) (q (w 0x26b2327c4371455 0x194e3c6852f06a2 0x216a353c89d03cd 0x1d220cbc567032e) (w 0x12f40e646d38cc2 0x12f62558458839b 0x2caa376c87f00f9 0x26406b46fb87ca)))) (q (q (q (w 0x18a42ba86ff823a 0xd1c250470189d2 0x2640298438868f 0x1b6c347865509d2) (w 0x10e658a874a80a7 0x1d02250cb150d1d 0x72411a4703962a 0x1a0a0e4c2870ea6)) (q (w 0x7439e46cd8d9a 0x18c43e882348e0f 0x1e4e2e687088e6f 0x154425d80e30e15) (w 0x1a1c50e4795886e 0x1c2a3e4c84d1736 0x18fc3c948238ffa 0x9fc33788d5125e))) (q (q (w 0xb840b281e7113a 0x1c6425d8445088e 0x128c46e87170fc6 0x13b421b882301c6) (w 0x211644e866e8f27 0x173431f87a5113d 0x79c21b80e30946 0x229c38c84f71046)) (q (w 0x2112426c8dd0e2e 0x79c42687090752 0x211646e871709e2 0xa34426c0ef0205) (w 0x2a1c4ab868d011e 0x22a4592850d05c2 0x12bc51581bb044a 0x19bc02b8127095a))))) (q (q (q (q (w 0x38c27886ab0752 0x1e4c36a84371046 0x2eb422246ab908a 0x128c5bb87950b9a) (w 0x1c5c21b882301c6 0x1c24276837d11ba 0xd944b246ab8d56 0x49c4bd89ab0fe6)) (q (w 0x1e4c139821a8f27 0x17ec580876912c6 0x15cc2ba88050b7a 0x86e04f80dd0ade) (w 0x1dd439a8057024e 0x79c21b87e30f02 0x1b4a139c6e90292 0x13c239ac4f10752))) (q (q (w 0x1cd43418273159e 0x10dc5674273886e 0xe1e1c380108e6b 0x1a7a353c1490d4d) (w 0x18fc1a085cd1732 0xb8401988d505e2 0x1114223881d03aa 0x38c25184ed0976)) (q (w 0x23c1c484370fc6 0x5240f3827f0ab2 0x1a1442b85cc83ab 0x1f8c07184a303aa) (w 0x5240f3827f086e 0x754067867483ab 0x1e4e13987350d4e 0x248c019810d0f21)))) (q (q (q (w 0x19242228447158e 0x8ac25d84bf0caa 0xea4276868f0db6 0x156404781d50f26) (w 0x1cd40e686a70712 0x9cc13f843701c6 0x2374278814903ce 0x22a4004410d8d56)) (q (w 0x6ec0b784930452 0x1cd427841cd958e 0x8a627b873683ab 0x2cfa139c7fd0ead) (w 0x18e42b382350176 0x1d6413f84f70c62 0x1f4431846a783ce 0x241ae8a888c63))) (q (q (w 0x9ba1aec3c7121a 0xd740d983d90a16 0x52421b8423083e 0x1a7c5a2822886bb) (w 0x982114c1e704fe 0x22ec28b4261825e 0x9bc27a81e70452 0xad41ae82610366)) (q (w 0x6ec35383ab074a 0x51c0a7802b005e 0x25dc5ca8489092a 0x1f8c0a48a371546) (w 0x23741398437136e 0xe2c1be873c8057 0x18d433b87e10752 0x1d6413f8941113a)))))) (q (q (q (q (q (w 0x79c01582e10ffa 0x9cc21b87e30292 0x43435584f111ba 0x2b3a015c6ab03aa) (w 0x13c40c4825109c2 0x73c0e981a2805f 0x51e01589d8821b 0x1f620d9c2830b29)) (q (w 0x234411d41d58132 0x9862b481e68453 0x23c2137c22d1189 0x26ea114c08f0452) (w 0x2bc45ad435d8056 0x1b740c486b9005e 0x1562017c70b06ba 0x1ff4017435d84fe))) (q (q (w 0xdf41f287d4805f 0x107c18685de883f 0x19bc5bb892f0e12 0x107e015870d005e) (w 0x18dc3ee83e50831 0x4b42da860c8847 0x194406380370426 0x1d42fb836310a2)) (q (w 0x2a6444882ed0d42 0x1c24173839b0722 0x18dc3f087dd0846 0x49c06987110c6a) (w 0x20ec40642ed96ee 0x8ec260808f1052 0x160418184e108c2 0x1e2c3fb860d0316)))) (q (q (q (w 0xb9c28a8271129a 0x13b427b81270a1e 0xbb45bb889d03ce 0x1c340a386d5083e) (w 0x13c41d7802f0056 0xbc20f80d30822 0x51e04d868c8057 0xac176c8dd0e2d)) (q (w 0x107e23a866a8057 0xaa017c907005d 0x33c01544238176 0x1982015c423005e) (w 0x2e82017c01d113a 0x84c03381a902c6 0x1f4c2f986a10cc6 0xebc15087651122))) (q (q (w 0xdf400e86d10822 0x108e27684570e96 0x9fc46a872b0d61 0xc2c2817e88af) (w 0x115c2d585e11686 0x9fc2ac80950146 0x743308243062e 0x79c10c819506fa)) (q (w 0x1d2c015844f0846 0x2f1422c442389e2 0x115e17086b10a1a 0xdec1fb850b8716) (w 0xebc40785510cc6 0x15d45a085e10fa6 0x1d2c1be83990bce 0x2b6a28bc4f101a6))))) (q (q (q (q (w 0x16161be856f0fa6 0x1d2c2dac37d0a15 0xb140dc824c8c1b 0x18dc4b988111566) (w 0x18342ee88130b66 0x17bc1f783b509f2 0x36c3fa80930aba 0x90c18b8585009e)) (q (w 0xac00e86610ef2 0xbdc21186eb00ae 0xebc208874b05f6 0x6e627880d30a2e) (w 0xe2c30683b515d5 0x15d43e987f50126 0x6e43c785e70bc2 0x1d2c1be87790a2e))) (q (q (w 0x17520dcc4230dd6 0xed41ef85b51106 0x1d2a17bc75906fa 0x167428442338466) (w 0x90c18b87691306 0x9c43fb43ef92e6 0x26cc00a82c90bfa 0x1de42e5859d0aae)) (q (w 0x9c4588450987c6 0x17f400a863b0ab6 0x142419883d30166 0x1de4121831712c2) (w 0x23421e9c0b90eb2 0x280c230823b095e 0xe6412582f502e6 0x90c162851509a6)))) (q (q (q (w 0x2e4015874b0da2 0x1eb428a4509815a 0x149407d45178056 0x3c428b82710fee) (w 0x2e41f7850907a6 0xf8c38e869f015a 0x25cc33181310466 0x17cc31b8b430d42)) (q (w 0x204c2df85b30f3a 0xc5c2ee85d50fa6 0x108c37587790486 0x19843ac837d0056) (w 0x1a141d582f7003a 0x6e63a584f10372 0x116427684bb0889 0xe2c3b282e1086e))) (q (q (w 0x1d2c1be81b91122 0x1a1404f84e48373 0x1bac0dc81e70e96 0xef407d42338846) (w 0x17742b3887685ef 0x74330837d071a 0x6e40f382190e96 0xbc44bb43ab8056)) (q (w 0x21e427c8a20877b 0x90c18b879d0c2a 0xf4e00e866106fa 0x172c1e985d50a15) (w 0x113c0a083310646 0x5dc3d784750116 0x90c18b83ab0432 0x108c37581b903ce))))))) (q (q (q (q (q (q (w 0xac3bc874b06fa 0x1acc00283bc8647 0x1d9421b84590646 0x90c21186eb08ea) (w 0x1d620dcc02b0372 0x6e611981b9060a 0x9fc117814f14fd 0x6e434283a909d6)) (q (w 0x116421b802b0432 0x3ea117c4750eca 0x6ec1358957022e 0x12bc5e28495070a) (w 0x2294170802d0686 0x53c34f8aa3088e 0x1e6c45f828904e2 0x1b44117809f00ae))) (q (q (w 0x10dc01582190372 0x8be23a876508b2 0x28dc13f82e111a5 0x1a141d484eb0976) (w 0x1d9444e81b908b2 0x18e42d2881308ea 0x1e02117c22f0ace 0x8be117823391ba)) (q (w 0x9ae1708a370d61 0x25b2144c92f0d09 0x15433184051352 0x6145b9405592ae) (w 0x1a7c40380548647 0x15604f827104fa 0x1543cd85a30b49 0x235c3e487650d62)))) (q (q (q (w 0x27c44e81270f02 0x8bc37581b90da2 0x1560dc82890056 0x6e402a84f30eb1) (w 0x8be27981b880ab 0x2132144c92f0371 0x115c2868957011e 0x6ec11288a9131a)) (q (w 0x28ac5c984af11a2 0x10dc02b86d1024e 0xa24342856908b2 0x1540f381b90726) (w 0x255a1a1c22f0eb2 0x130404781a70092 0xc0c27084610476 0x1fdc2fe818b0b02))) (q (q (w 0x2244ea43ab8f16 0xeac14988d1051a 0x1a1409381b90da2 0x1540f384ed0512) (w 0x8bc3ac83430dd6 0xb845a686b08113 0x79c1a186eb0112 0xa4261408980aa)) (q (w 0x10dc2768add169a 0x13b425d84588373 0x1bac02b895904d6 0x1a7c02a81e70372) (w 0x1a1411787590112 0x20442d440558512 0x235c1b2828504d7 0x17cc31b84ed083a))))) (q (q (q (q (w 0x17743e988130b7e 0x47402a8765110a 0xa2434280890d3e 0x90c18b822f0eb2) (w 0xa9449640558056 0x8be00e86608113 0x15cc3d285bd0705 0x2702144c2830ade)) (q (w 0xe0e13f83438432 0x10dc520816514fd 0xef620682dc8757 0x18bc0b987b916d5) (w 0xf4e27b8941106a 0x1521f7c17314d5 0x2104276442393be 0x86432585ce88af))) (q (q (w 0x116615684f706fa 0x10fc21e863110b5 0x10f613f84f708b2 0x10f43a6843707a5) (w 0x154015821904fe 0x77c14d443d93be 0x120c1428b050d22 0xa843a684850902)) (q (w 0x15427b843d03ce 0x19dc39e837d13be 0x90c18b87fd0ea2 0x10f628786c10056) (w 0x1cf221fc3d300a9 0x9cc00e818d060a 0xe54211418d887a 0x108a21ec18d0056)))) (q (q (q (w 0x9fc0158129123a 0x1c141f7805488b3 0x116432a802b13be 0x58c3de43ef83ce) (w 0x116603382130352 0x23c1f383d511e9 0x21b4138828304ee 0x21641cd880d12be)) (q (w 0x116432a812906d6 0x1cfc27b82ad05ce 0xfbc4ef82a100aa 0xc5c287843d0e86) (w 0x634360802b0486 0xf5646e86d28543 0x241c0c642a18542 0x9c421f418d8542))) (q (q (w 0x53c120893313be 0x2452150c02b0886 0x12344ef805500ea 0x135404782a10916) (w 0x1f741c5888f09ae 0x18dc2d987e10c02 0x90c18b86390c6a 0x19e4173867d0056)) (q (w 0x13c41d286770372 0x1862150c18d125e 0x1994063878b019a 0xab44a086bf04e2) (w 0xac150842309ee 0x24bc27883a50cee 0x6344978457031a 0xfbe279818c8543)))))) (q (q (q (q (q (w 0x9fc4a083ff0c71 0x79c32586388847 0x2cda21ec02b0542 0x17741c582e1146e) (w 0x145424484d10c96 0x79c13f843d155a 0x154044802b0542 0x79c1f786770846)) (q (w 0x24bc22b802b0542 0x2ebc28c4089831a 0x16e40c6c7a511aa 0xfbe3fe86768543) (w 0x15220fc089083d 0x29da21ec02b055a 0x2a6c21e443f896e 0x26ea21ec43d0a8a))) (q (q (w 0x22429586dd097a 0xfac03e852e8887 0x634240821d0c7e 0xb240ff81fb07a6) (w 0x113c3a684370542 0x13dc04486dd087a 0x1cf4015844300aa 0x1b7423a83ef0752)) (q (w 0x65c365418d8112 0x6360c684f0832f 0xa8622784a30ddd 0xd5441b81750b29) (w 0x11d42d987a50ebe 0xa8454786450c7e 0x8ec425821709c2 0x1a4449780ad0e7a)))) (q (q (q (w 0xa14141827703ce 0x13dc0c6827104fe 0x1d441f78243062e 0x15401580890dba) (w 0xea438341758886 0xfbc0ba82731086 0x63613f819682eb 0x5d61f7830502e9)) (q (w 0x65e02a85451721 0x1540158b8502e9 0x107c33c84370fc6 0x4c402d42a18cea) (w 0xac1ca819680b7 0x1a4a0cbc6c102ea 0x9fc14281e70c4a 0x2e435943d384e2))) (q (q (w 0xa84044802b0486 0xfbe0ba8a41086e 0x196414f87e300a9 0x2240cb83ef0dbe) (w 0x79a21ec1750056 0x9c413f84438476 0x172434980ab0456 0x10f4270820306d6)) (q (w 0xfbc36f86590542 0x2ae0ba8089032e 0x5c4255854503a1 0x154055822b07a6) (w 0xfbc36f8659053e 0x5d4044802b032e 0xf7459940ab8542 0xa7c02a812913c2))))) (q (q (q (q (w 0x5d401580890dbe 0x65e20389e082e3 0x1ab40cb839500a9 0x5c432c837306f2) (w 0xfbc05581750056 0x1acc00287bc8157 0xac04482a10486 0x2ac39f8a41086e)) (q (w 0x24b402a400582ea 0xac15282ad0157 0x10ec494417182ea 0x1604486db000a) (w 0xac4ef8b8500a9 0x160ba8005032f 0x107a101c27111a9 0x12115c005125e))) (q (q (w 0x271c2ce429f925e 0x1434170899900ea 0x2b443e987dd0662 0x894454863f0c86) (w 0x128c25781bb0a5e 0x29045c981e71456 0x19ac33c818d086e 0xc5c27b829f0cfa)) (q (w 0xac04486c10486 0x8ac0b8800502ea 0x211c1d486788113 0x8ac0448055097a) (w 0x2c643b14005800a 0x5c600284568113 0x5c2002c00507a9 0x7da002c005125e)))) (q (q (q (w 0x48440641718a7e 0x1dc160811482eb 0x256c46885ac831b 0x3b605480ed031a) (w 0x63407d806d12b5 0xa7e2e085b68457 0x15b42d9804f0139 0x17042f385b70c5e)) (q (w 0x13e1be82ad0732 0xcba04ec11b11d5 0x2cf437442a18012 0xcbe18184608583) (w 0x1cf21cac2850d1d 0x15a436f43d39592 0xd9455843ef8e9a 0xc5c58f89e9063a))) (q (q (w 0x26aa20fc95f0486 0xa8c299848703fe 0x15b42b987b90b7a 0x49c1568243062e) (w 0x99221ec12711fa 0x264272445786a2 0x34c3fe83ae88b3 0x251a230c4f1000a)) (q (w 0x233a242c4f1073e 0x3bc0818101011e 0xb840ea869111a2 0xd1428683410aea) (w 0x22a45478ae70c8a 0x1540dd84f7044a 0x1f8c3278b93095e 0xac13984850946)))))))) (q (q (q (q (q (q (q (w 0x1b7402b86b9086e 0x13c41d281e70372 0x3be23088dd000a 0x6de27883a5036d) (w 0x2584025898515c9 0x16cc2ba899312f6 0xab412183170b7e 0x16e417282648373)) (q (w 0x25cc03e81e510ca 0x214c11b8a8f06a2 0x177431c864512f2 0x99627b8243062e) (w 0x195c11d808f1719 0x186c2c0882909c2 0xa1434887f70f16 0xb3416581f904e2))) (q (q (w 0x113c13285bf0aea 0x8ee15687510726 0x20a430d816310c1 0x48c32b80c70426) (w 0x6dc4ef80550476 0x1d340f380050056 0x237413984f1074a 0x34c1d740ef81de)) (q (w 0x3bc0dbc4f1000a 0x34c44040ef8ffa 0x65e0cb80ee8477 0x34c1d783030085) (w 0x3bc20884f1000a 0x10e21b802b0486 0x90c021839f03e9 0x34c1d784370056)))) (q (q (q (w 0x3bc20884f1000a 0x16f44ba88648087 0x2c7c2b685730f72 0x9dc1f387f3063a) (w 0x257c41c886d0506 0xab427b81f58736 0x1b7c37186e9024e 0x79c18b80430ad2)) (q (w 0xac121800501de 0x3bc05588dd032e 0xebc06382de8087 0xc8c5618b690082) (w 0x13c40698185028a 0x3bc02180050822 0xb7c0c5832e8083 0xf40d340ab81c6))) (q (q (w 0xb9c52a41458316 0x2ac26081450bda 0x23c05880a9075e 0x13c4069804115c2) (w 0x49c0f384ed0822 0x1060778043000a 0x79c27683ab01dd 0x1060218041032f)) (q (w 0x2c405480ab075d 0x13c40f3800501a6 0x2aa021c0ef0822 0x24cc0b183af018e) (w 0x1406980e30086 0x79c077841109e2 0x2a40a28b668087 0x2ec411282690162))))) (q (q (q (q (w 0x12bc26082c315c2 0x10412185450086 0x10e01581e709da 0x79c11d840d07a5) (w 0x14021841109e2 0x3bc4f0852b097a 0x1409380ee8157 0x40e0818b9481c7)) (q (w 0xa820a2c385075d 0x37211dc387001a 0x207c047812d11d2 0x51411d8b950206) (w 0x13c4069843714a2 0x38c00280ef0822 0x97c0f382250086 0x40e020826704d2))) (q (q (w 0xfbc371839b083d 0x15d44b081030ad2 0xb0c54786450b66 0x10440f384a3095a) (w 0xac1218005054a 0x3bc020804301c6 0x40e055805509ee 0x15a41f786e303e9)) (q (w 0xc5c27b81031482 0x14152841103ce 0x10c071802b0486 0x3bc05580550082) (w 0xcc411d8a5081c7 0x10f411282691152 0x10dc52084a30586 0x1dd43a485691726)))) (q (q (q (w 0x10c02081e70dd2 0x1540158243000a 0x237407180ef0156 0x13c400280d31102) (w 0x6da020c0ef0822 0x10f2021c0ef0822 0x107414283670d2e 0x190c2df87dd0596)) (q (w 0x49c27b8a8f0c8a 0xb8c21e40ab855a 0x2ac34e877512b2 0x12f402a40ab80ae) (w 0x14020802b0156 0x23740778a410946 0x1402183930ad2 0x1efa055c0ef03ce))) (q (q (w 0x1ba4160805509ee 0x290446e87e30946 0x1a24002802b086e 0x38c54583ee81c7) (w 0xe4c002841103ce 0x2ac07780410d12 0x77c2c940438086 0xa0c43689e711ea)) (q (w 0x13dc1cd827104ee 0x1a7434b82ad123a 0xc5c464808f0132 0x1afa055c1270486) (w 0x1a4c3b182ad09ee 0x277c46e80550156 0x14020802b032e 0x10602181e701de)))))) (q (q (q (q (q (w 0x10e2c982ab1765 0x2322055c1fd0b1d 0x178a071c09f024e 0x13fc36d40ef8b16) (w 0x1407180408207 0x1e8a071c8dd0ec6 0xac3f18055055a 0x1409384370082)) (q (w 0x2274002402b81c6 0xae01580058082 0xac46e800504e5 0x1f7c2448b08800b) (w 0x1cfa015c27f1112 0xb84118404187f6 0x10bc09c83d880ab 0x38e194831f084e))) (q (q (w 0x51610c82ad10f9 0x1b820cbc2a70d51 0x232a0dbc0050bae 0x27c0f3822311b6) (w 0x1a8c2a381b7011e 0x1c6c0f341b78cd6 0x16942aa8bc083eb 0xc2c0bd82e705d2)) (q (w 0x9e4143888b0f9a 0x40c1be82d5013e 0xbe410c86e303b2 0x103c47d41038db6) (w 0x19ac47880d68463 0x41e0838b2e8477 0x99643d8b930bb5 0x9a60408a0500d1)))) (q (q (q (w 0x1b9a150c39d0e5d 0x1b9a161c6e1000a 0x269c59742d589d2 0x2af41fb8a9f00da) (w 0x4ec2008a6512b6 0x27dc326868906f6 0x17842ba87d3101e 0x40c1cc81e70bce)) (q (w 0x1437082f90d46 0x14da036c6db06fa 0x2792081c4b31542 0x2f433542e9881a) (w 0x14bc23389988617 0x20e4141827710fe 0x297a191c12709ee 0x279c191832f819e))) (q (q (w 0x19ac093808507c2 0x1b5c4ef86eb125e 0x1437086e90dc6 0x277c37543458662) (w 0x1b8417c85df070b 0x1ba41a286db000a 0x86417f87ae868b 0x2ec31e86d50b96)) (q (w 0x15641be86e30dae 0xe1e00286e104fe 0x79a1abc3570db5 0x484135439d815a) (w 0x79c05686890582 0x17cc31b82fd06ba 0x1f4c40985bf0f3a 0xdf43da85dd0baa))))) (q (q (q (q (w 0x1437086e90dae 0x3042f440ad811e 0xd740f380af014e 0x23c37480ad0db6) (w 0x9ae2a28bbc815b 0x15bc14489ad0ac1 0x13441bf82e706ca 0x242c52a829101ae)) (q (w 0x49c04786e30dae 0xa2637480ad0cd6 0xa2417183671019 0x23c056866b024e) (w 0x1341088384815b 0x1437086e30dae 0xd9c2fd857501b6 0xc6c1d4866b0ed2))) (q (q (w 0xc2a026c6e909e2 0x236c52540db824e 0x2cba108c5450446 0x2cba144ca81177a) (w 0x19344f883b50962 0x1a841b1836504da 0xa9400b8a990832 0x14ac20685450512)) (q (w 0x1b8c1c986a30dae 0x2144f38322802f 0x1b5c3758a5f12be 0x5c37180050dc2) (w 0x2f433580cf0daa 0xd1406d804d0dd2 0xca42018306802f 0xee42058b2e809b)))) (q (q (q (w 0xc1e4ee86ea81b7 0x28d2113c22703cd 0x1ba400286e10462 0x8c600b86db068a) (w 0xc2e0938a170cd5 0x2cc185837307e1 0x1934090868900f2 0xc2e093866b0252)) (q (w 0x1ee08a81ef00f5 0x97c5c2826b0dd5 0x1a8c05d81bb0daa 0x14f425f8bbc822b) (w 0xbfc4ff859884d7 0xa9415f82c90daa 0x145449584d304d6 0x17cc31b841512e6))) (q (q (w 0x235440985b90b56 0x20c1708363027a 0x6f40e981cf006a 0x79c1ae8095022a) (w 0x9c403d807711a2 0x1ac07e80fb0776 0x1b84351801500c2 0x1a24078864d000a)) (q (w 0x45c50c86db06fa 0x2cbc093866b0252 0xd14374830b0242 0x561188017015a) (w 0xd65c288470dd5 0xdf42f8879d132d 0x2cc4149822a80f7 0x19341c3854503ce))))))) (q (q (q (q (q (q (w 0x2d2c35186a10ed2 0xbe42ef86eb01e6 0x141c03d80050dc2 0x1b8417c85df0dd6) (w 0x20e36d80f1000a 0x14f201ac0350db5 0xaec49b892b0a0e 0x231411182290c7a)) (q (w 0x19ac351837d06ae 0x20c01a86d50db6 0x10445978083075e 0x18f4456892a806b) (w 0x20e36d837d0822 0x19340f38abd0995 0x1074350838706c6 0x13d45798ac500f6))) (q (q (w 0x15145408535166a 0x1437086a30962 0x1ee0798b4b06fa 0x21420c875f0be5) (w 0x1ec375892b09ee 0x1b8c36b85790106 0x1b6c20880050dc2 0x5c1188015006a)) (q (w 0xd63748345015a 0x2e0203dc5451501 0x151403d8535054a 0x1b6c512892b0962) (w 0xbe414f886680f7 0x84429c86d5054a 0x1b8435185070a8a 0x1ec5978307000a)))) (q (q (q (w 0x1b5203dc1e70db6 0xa2415282bf0706 0x1b6c03d83070a8a 0x5401a82c10d12) (w 0xd1405680170462 0x25c0df40158dd2 0x18e444d40358236 0x15ec07b407b8bba)) (q (w 0xa4c0f3408380f6 0x2b60b481e6810b 0x79a07ec15d03cd 0x8f40f341158472) (w 0x5a63c481e682bb 0x79a0dfc23f03cd 0x2c40f341cf8482 0x2a605481e68163))) (q (q (w 0x79a053c0a703cd 0x58c0f340af815e 0x74e11181e682c7 0x79a108c22503cd) (w 0xa3c0f34223851a 0x5960b281e6844b 0x79a0b5c16b03cd 0x8b40b7416d82da)) (q (w 0x8a614b81e682df 0x79a118c8b703cd 0x23440f342398986 0x8fe42e81e6847b) (w 0x79a120c8c703cd 0x21540f3426b91b6 0xa3645c81e68513 0x79a147c93503cd))))) (q (q (q (q (w 0x24cc0f342939262 0x96e12d81e6852f 0x79a14fc94503cd 0x29c40f342c1947e) (w 0xc2e52281e6860f 0x79a18dc66703cd 0x2af40f343238ff2 0xd1650f81e68653)) (q (w 0x2cfa085c10b03cd 0x52c0f34357845a 0xe0e1168b448297 0x79a1c2cb5903cd) (w 0x1fdc0f3438792b6 0xe965aa81e6873f 0x79a1d5cb8903cd 0x8b456343b5911a))) (q (q (w 0xeee3d581e68773 0x79a1e9c22d0c21 0xa540f341b5836a 0xf6655381e6852b) (w 0x79a1f7ca2b03cd 0x5240f342ef85de 0xfc611686f28293 0x79a205c9c303cd)) (q (w 0x1b140f3440f9362 0x109e36681e6883f 0x79a0e6c22d0399 0x193c0f3422d8536) (w 0x3b607681e68537 0x237a0f3c22b03cd 0x14a115c38f09ae 0x1e3208cc6550232)))) (q (q (q (w 0x10be27b852f08ae 0x17fa21ec1190ce9 0x113222bc0cb018a 0xcee24984cf0676) (w 0x11861088223037d 0x6ca242c2970891 0x63411e41b384ee 0xf1c43a418d83ce)) (q (w 0x134404d41e787ea 0x12360978a9e87eb 0x57c319810d0481 0x6d406280cb056a) (w 0x100c29a410d8312 0x1594274415f8a0e 0x12de250869a836b 0x2b02134c37b04d1))) (q (q (w 0x6b225ec8050fa6 0x16cc1658a9704ae 0x2bd212bc2ad0b7e 0x130e3a384c1800a) (w 0x135600284670e81 0x8e2275c3050e8d 0x195211cc3231486 0xac0b981290e0a)) (q (w 0x13ac39e821914d6 0xae11c84f7055a 0x108c0b280e102b9 0x1d1c01584e109e2) (w 0x8e626a87468057 0x1d1c276802b0985 0x216c0cb8b528057 0x65e05185670c96)))))) (q (q (q (q (q (w 0xac261c9df0e95 0x23743a3402b8e8e 0xae015874909ab 0xae01580bb0e11) (w 0x1d1c002846f0e81 0x131a015c02b0db6 0xaa275c91303de 0x11ac3a044ff88ee)) (q (w 0x142614988a48a0f 0x13fc36d8165060e 0x2bc3de430784e2 0xc8c52188e08a17) (w 0x5cc35d450d82ca 0x14f2103c2070342 0x684116840103e2 0xa940b9868f0e7a))) (q (q (w 0x247c125811f0252 0x16fc2d982cf0592 0x81c32a8a750e12 0x290c183802b0d6a) (w 0x8fc384840f0646 0x142c0ae8211042e 0x1b6a103c50d02ca 0x1f2103c20709fe)) (q (w 0x5ac226422d88da 0x1e94541424b892a 0xc8e15e8536860f 0x103e28e8bcb0511) (w 0xa8227fc87b0dcd 0x16fc16586210f4a 0x29e2150c4e90c52 0x2b40df450b8a92)))) (q (q (q (w 0x5ac0df40ad810a 0xca403589a68a1b 0x279c0f584fc8a2f 0x180c30389ad0aaa) (w 0x1b720f5c48f00ea 0x123e46e8015060a 0x1e34320881905a9 0xb540618a5e85ab)) (q (w 0x1b9c2958b150db6 0x147605e86da85ab 0x123c16a8525845e 0x5c36e448f8cd6) (w 0xdf43c1401789e6 0x1b9c46e80170db6 0x14ce40c884909d2 0x1556373801517b9))) (q (q (w 0x15660ec85579212 0x15a62ac852b065d 0x134c13887990451 0x2c6a2c0c52d1166) (w 0x160443f856917a6 0x28544b189af0d12 0x17d42dd86d7024e 0x14cc320898f0922)) (q (w 0x1b9c27486290ace 0x123e247855711ba 0x286c27a832f0a61 0x155c248848f0dba) (w 0x14ac29986410ab2 0x9540e581ea865f 0x1e3441786230c3a 0x127459741cb89ee))))) (q (q (q (q (w 0x7643d984090806 0x2424373801502e2 0x5c619786eb0d46 0x7642a183f903ed) (w 0x13cc27f41eb8d46 0x242437341f7889e 0x5c40fb86dc84ab 0x100e04f8b8c83ef)) (q (w 0x9fc04f80550649 0xc1437340558f4a 0x1b436a4325962a 0x151c192866b036e) (w 0x7dc36d8b150dce 0xcbc37581710dba 0x5c62a7842c80db 0x1f7436e81270831))) (q (q (w 0x1437384e90c4e 0x7c414a41b78dc2 0x153c35284b907e2 0x6dc0f8c437067e) (w 0x1b0c51b803305e2 0x1b8433586a30922 0xf0c37341b780da 0x52452f41f7800a)) (q (w 0x159c3dc80550f1a 0x13a431486210c3e 0xa5600286e70a56 0x21c42a48673165d) (w 0x2c5436d8b930956 0x1baa192c0050dce 0x7dc36e8325052a 0x1b8433581b70dd2)))) (q (q (q (w 0x1416a41b780da 0x7de0db806d0dc2 0x1ba42a781f1020d 0x1b6c5c983a703ee) (w 0x1437386a3162a 0x41e0db806d0dc2 0x16c4f980a51041 0xb401982f1067e)) (q (w 0x28dc32686490d12 0x124436185a1142a 0x41c36e81cb0dd2 0x189c3d287b90fba) (w 0x1b8c27486210c3e 0x10dc21d86d70d46 0x1b840db80050dce 0x21e428e405b80da))) (q (q (w 0xbd4274861f0f3a 0x1b9c02d86eb161a 0x6dc03686e1000a 0x2c7c1a6835480b7) (w 0x2a643b4806d9306 0x297c52340a5824e 0x1b9c25581078dd6 0x6de25186e9000a)) (q (w 0x6dc0e5caff0291 0x6de37480050dce 0x1ba400281cb0dcd 0x14444cf86ea8397) (w 0x122420541f18c46 0x18843d28ae303e2 0x72c56984e903e6 0x16c1ee81b708ba))))))))) (q (q (q (q (q (q (q (q (w 0x1ba400286e7086e 0x5240de81cc8397 0x13442978a5f0e5e 0xbc419889e70716) (w 0x1b0c222803305c2 0x1ee45c984af0922 0x13a4310861f0fa6 0x1b5c35186e30a56)) (q (w 0x72c25186e700b6 0x1baa0dec005086e 0x6f60de81cd8956 0xeca0f8c1490815) (w 0xcc4ca82dd0166 0xf743518445088e 0x6f402d843715fa 0x72c24880050822))) (q (q (w 0x1ba431186ea8167 0x1b9c2448491064a 0x6f605986dd000a 0x268c0a481d70771) (w 0x111422380330e4a 0x41a0dec437037a 0x12fc21541078a56 0x72e1d381390852)) (q (w 0x159c0e580550cd5 0x1a2427486290c42 0x1b9c02d83dd0712 0x6f405986dd000a) (w 0x16e1e98a5880ab 0x111c170814f0455 0x1ba20e5c09f088a 0x2cc36e805500b6)))) (q (q (q (w 0x2a3c27a85e480ab 0x187c3dc81eb0dd6 0x1437386d509d2 0x6f425180b30dba) (w 0x1b9a02dc0550292 0x6f42518005020e 0x16c37480550292 0x5a02ac1bd039a)) (q (w 0x154370825511ba 0x2c4c42f88c0802f 0x52422286d50912 0xb8448486e1086e) (w 0x1f4c3d2813d15c6 0x13a431486210b66 0x15600b86db045e 0x76400a88990db9))) (q (q (w 0x76402a855480b7 0x9f40a24017802e 0x2ce05e88f080ab 0x1ff43738b150a39) (w 0x19ac4788aa4820f 0x13a43148575020e 0x6f63fe86e70d12 0x1b9c58a8b930db5)) (q (w 0x5c1e683c7165e 0x24020e6c6e71446 0x1b8c04782c1006e 0x7360e681bc806f) (w 0xb4427c8bb50d31 0x1f4c3d2838b05c6 0x24c2cf85e10c0e 0xbe41be85d70732))))) (q (q (q (q (w 0x74c1858a3c83af 0x5c1e786e904de 0x297c12641d98cd6 0x1b540eb817d00b6) (w 0x265c2f385b303b2 0x1b5c37186db06fa 0xf1c597834b0876 0x73400286e1079a)) (q (w 0x5c0de83cf0dd2 0x73427981070cd6 0x188456c819680b7 0xd7427482190c52) (w 0x2bfc373410784fe 0x16c36e850f002a 0xb84244844482fb 0x18843d288d50a32))) (q (q (w 0x1b7400a86e709d2 0x65e21b805b0a1e 0x248457e80b70bd1 0x15e422481b702da) (w 0x19ac02d80170a1e 0xbda0dbc43702fa 0x6f61eb802d0682 0xe740cb8271036e)) (q (w 0x1f74350864d026e 0x1b9c0be84e90c4e 0x143c1eb86dd002a 0x21ec335805b002e) (w 0x1b7428780150dce 0x29420c413780b6 0x16fc2ba87a50fba 0x13a431486210c4e)))) (q (q (q (w 0x543738137024e 0x10ec36b86e30a1e 0x1ba200ac05b0dba 0x13aa052c0150636) (w 0x249c24882890966 0x1ba428086a30a7e 0x40c1444137802a 0xd8c2a089270922)) (q (w 0x13a431387dd083a 0x1a2409081370dce 0x16c36e86a3014a 0x29600a86e90a02) (w 0x219c09bc2a512fd 0x12f420c85b907ba 0x484050827d0ef6 0xf442128b2e82fb))) (q (q (w 0x2940be86890792 0x1ba402d86dd002e 0x29600a822f0db6 0xf4459782650dcd) (w 0x1b6c37480170792 0x1ba446e8015045e 0x30c11d417d802a 0x51425e86d50ade)) (q (w 0x1a24050812104fa 0x1b6c02d86dd02fa 0x2943758015045e 0x1e144ba894a828b) (w 0x1ee437181210e5e 0x134414084e90c3e 0xdfc1c882e30b3a 0x1b8c31087d3071a)))))) (q (q (q (q (q (w 0x13a431387dd00ea 0x1bac02d86dd0dce 0x3d20bec6d7014a 0x3ae0d580eb0242) (w 0x5f4075872f10cd 0xb8c2c8859d0aee 0xe341c8838106fe 0x15ec2df86d70dc6)) (q (w 0x1d431087d30c52 0x1b7427486270fba 0x1b9c05286eb00b6 0x8bc36d86890166) (w 0x5429240b3802a 0x138c180887a81d7 0x3342f4816d037e 0x1b6c1d980c701b6))) (q (q (w 0x51401b8229045e 0x1f7403a86210fa6 0x1b7437384e90c4e 0x2cbc05286eb00b6) (w 0x5c05983c907a2 0x5e07580150dd2 0x5c00a88dd0dd1 0x5e45a81be802b)) (q (w 0x2ab446a844116f1 0x21aa01bc7a504fe 0x23c0df405b8206 0x176c23382c2814b) (w 0x2ca200ac0150dbe 0x87a059c62b000a 0x11c458c40db88ce 0x117c00280da81d7)))) (q (q (q (w 0x21a206dc0eb1632 0xacc3cf87b9171e 0x18c02e873281d7 0x43414c4145802a) (w 0x4364ed86690292 0x19e44ed81b50291 0xe9400a417d88e2 0x5f415f8684832f)) (q (w 0x2c0c01c817e82fb 0x71c2be85831232 0x6ae00e874a8073 0x4120dbc89d0f01) (w 0x159c01c4105837a 0x13a431485b30aea 0x13442b086208073 0x1c220deca7b09d2))) (q (q (w 0x86401c41c7962a 0x73626b890a8073 0x13a20ebc57301ad 0x19cc4dc41d99422) (w 0x140c29684a316fa 0x1ee43a58a1d09ea 0x153c26f84e90c3e 0xa220f5c8dd0e8e)) (q (w 0x1f4c2658777096a 0x18a431081f90ace 0x1a3c1b784e90e52 0x124435a83cf0a76) (w 0x23743a382710a9e 0x5c41ee81ea83ef 0x140c5be89b906ea 0x153c0fb8171943a))))) (q (q (q (q (w 0x5c62a7817083d7 0x13a405084bd0c41 0x47c32a89250512 0xf2c29d868f06de) (w 0x1ad40f58171079e 0x28613888dd0e8e 0x14c31084bd0769 0x4d433a809909d2)) (q (w 0x45c13886b50266 0x1d1c07c868f0a76 0x26e207cc0a111ba 0x14c39c8b4f0d4a) (w 0x4cc09a812f0cea 0x3e450e85030a0a 0x153c35a80a1022e 0x10f2029c8dd0e8e))) (q (q (w 0x23743a38133026a 0x81c33a40a18d1e 0x466347811901f3 0x6ec03f802d05dd) (w 0x46449280790416 0x18842b387d30eee 0x1ad405084e90c52 0x1a3c26d83cb13a6)) (q (w 0x14ec39c836f079e 0x14c2a7892714b2 0x2bec029c8dd0e8e 0x26d2050c02b00ff) (w 0xc7415081b312ea 0x4a43d089630b3a 0x1ee431485bf09ee 0x13a431387dd0c3e)))) (q (q (q (w 0x47e0d480148233 0x572099c1650029 0x1cca0b2c0a7044e 0xe1a0b8c0b70182) (w 0x6a63db8329144e 0x1d343b28b850e19 0x17e02f80148367 0x246a0d2c1a50029)) (q (w 0x116c22e82f502e6 0x14dc40085d883d7 0xaa40ff859483ef 0x25ec10a82cb059e) (w 0x2a3c1a8807c8417 0x200a113c4d311e6 0x11ac340422b812e 0x1ffc5e686768477))) (q (q (w 0x195458a865e84ab 0x9041b880fa84cb 0x27cc11e40fb80d6 0x1ad4058806b01f6) (w 0x9941bd8b1508ae 0x43409184e7022e 0x195a120c0cf0176 0x19da132c647024e)) (q (w 0xf62137c1230252 0x23042328bbb05ea 0x74c5ad80b1051e 0x33c08681270e7a) (w 0x942120c0bb0482 0xad411e80271476 0x9ac221815d00d6 0x1b041c28619004f))))))) (q (q (q (q (q (q (w 0x9a135c0f303a6 0x49c35c8b5b0162 0x99406580c504d6 0x2ec08b81d304de) (w 0x6040f68268804f 0xaec12880770196 0x2c407d407783a6 0x3ec3fe8b6081f7)) (q (w 0x1ff436440fb847a 0x2ec08b807701f6 0x52013c0270482 0xa3c20f867908d2) (w 0x32c06283850c32 0x74c34080050cf6 0x1de12080f30176 0x2c414784670cb1))) (q (q (w 0x31400280130cb6 0x1dc091865f0196 0x4e12081d3004e 0x9e34d811b0d01) (w 0x4c08d80cf0941 0x95203bc0bb021a 0x4c03b80270ffa 0x140414540138176)) (q (w 0x3ee05e83a280ef 0x43636480051199 0xbcc16c814d05e1 0xd3c4b189c4829b) (w 0x1423786168483 0xe4413880a484d3 0x205a052c7d311aa 0x4342fc814d0896)))) (q (q (q (w 0x17e40a6844b0bda 0x9ae23885ec821b 0x9ac0a682df0fad 0x119c059428b8bf2) (w 0xc9c190832d0516 0xb7c3eb85ed021a 0x432145c5f9029a 0xfe42e3410d801e)) (q (w 0xa660678456852b 0x8ba132c26f04c9 0x1524291426f8bbe 0xaa63af822e8543) (w 0x26b2159c4790e59 0x212c11742b588f2 0x3b600780ec8577 0x632160c3e5155d))) (q (q (w 0x1c28b418d825a 0xb5628f840e8587 0x52107c20f0029 0x84c00a40fd81fa) (w 0x67e0cf80148427 0x52104c2090029 0x19400a406780ce 0x18e031801480cb)) (q (w 0x5202ec05d0029 0x60400a416382c6 0x60e0c180148303 0x520c2c1850029) (w 0x62400a418b8316 0x5860b080148313 0x520b3c1670029 0x68c00a4187830e))))) (q (q (q (q (w 0x6860d080148347 0x64200ac1a70029 0x6540b74191832a 0x1a60ca806882df) (w 0xb2a0cac4790ca5 0x11220d3c94b145a 0x119c2f642d98266 0x13a42698a8485bb)) (q (w 0x17b20a1c4890286 0x53c0a142e385b2 0xb7c0a68449088a 0x6420a1c26b0516) (w 0x11c417141f383e6 0x50c23b82df029a 0x50c27887328287 0x9bc4ef85fc84d7))) (q (q (w 0x9ac1d485ff05f2 0x1430b83050c36 0x116a135c1430e66 0xb7c25587b105b6) (w 0x227414542db8bfa 0x2472135c26b0c32 0x804106428b84fe 0xb6416e420d8246)) (q (w 0x9ac16f814d04d2 0x53639980050c2e 0x25d42cb41438286 0x8740f4822684d3) (w 0x2a3c4298249049a 0x24ea0f4c4f7055a 0x1ae03582130276 0x27ba09dc1890341)))) (q (q (q (w 0x6820c7c187031e 0x1532113c20f02c2 0x245a022c18f008a 0x10dc22e835b019e) (w 0x11439089390a9a 0x46c11540458312 0x137405880ac831f 0x43c0428070815b)) (q (w 0x1c60588109166a 0x4263b880050ecd 0x43e10782090375 0x204c2b386371671) (w 0x94034422b8bba 0x21c05f8142804b 0x21e0c4839680d3 0x1a6034805f0285))) (q (q (w 0x2fc16ec0b50285 0xb8e002881a85bf 0x47a177c2a51335 0xffc09942f38426) (w 0x1e943dc81e885ef 0x18a4310861f0b66 0x2bc0b181ce83d3 0xb8e171874c815f)) (q (w 0xc0608f8ba90349 0x2ec05c8a4d02ce 0x1d3c07284670e9a 0x47a18dc4f1000a) (w 0x108c1174321841e 0x1d3c237831a864b 0x2d40a6431b800a 0x11ac3aa40bf817e)))))) (q (q (q (q (q (w 0x4cc11f414d8636 0xcb60b381a4864f 0xb7602f806505b9 0x7141f481950a21) (w 0x16fc38f82ad0fce 0xaa421d87a50c52 0x187c3dc84f70c42 0x1d5c05d870b09d2)) (q (w 0xe4c18d87550e0e 0x6540f4874c832b 0x53405d870b09d2 0x1d541c987070eae) (w 0x62400a414d8636 0x8400f87ec832b 0x860c4845c803f 0x52197c1890f89))) (q (q (w 0xc6c3aa832f05ba 0x2e940b18a4c85bb 0x1c1c3ab811f029e 0xcbe18d87550726) (w 0xcbc198c0651499 0xeaa16ec2dd0e16 0x16cc5d386911232 0x1ae427486290b7e)) (q (w 0xc6c3aa87070eae 0xcbe0b986570726 0x67c19780bb0e15 0xcc40d2419f83f2) (w 0x1a441c38ba5029e 0x13a431485bf174e 0x5343ac88630e16 0xc6c3aa87070eae)))) (q (q (q (w 0x67c32b81f90726 0x1ae408782130412 0x1d5423b82dd041e 0x22f433f414d8636) (w 0x20c20cfc1ff1366 0x58c5ad42dd8312 0x9440f781a28637 0xbce03182f2865f)) (q (w 0xcc615784a71291 0x1484144833d0205 0x1de280849700ee 0x40e003800b0219) (w 0xfc0dd80fd023d 0x6145b9403f8306 0x340088142821b 0xf2c1e280098012))) (q (q (w 0x236435286ce801b 0x98c26d810f088a 0x143c08187ef143a 0x20b446c40118922) (w 0xce019816e84c7 0x133a0b7c49103e1 0x38a0f8c495041e 0x4cc22640e386de)) (q (w 0x262c0e88aca8697 0xfc0d1435b8956 0xdd424d84ca807f 0x127c0b0844686e3) (w 0x17c032826a86ff 0x74c146806884d7 0x5360a6873c80d3 0x41a10ac2150639))))) (q (q (q (q (w 0x1adc0fa4107806e 0x15044c480fa83eb 0x3ec05d83a281f7 0x38406f806881f7) (w 0x24e2034c327016a 0xec03480fb15fe 0x1bc00440698d5e 0x73c170820281bf)) (q (w 0xd2a070c133090a 0x2207dc48905c2 0x146c1e482a506be 0x159c53e8ad70c96) (w 0x1abc53785410a02 0x80c0fa82068407 0xe420fac6af003a 0x38404782b101f6))) (q (q (w 0x1abc0fa893915fe 0x13a431486210fa6 0x1dc004406980d2 0x1504212804d01c3) (w 0x14f207dc50f0206 0x136c1748b350976 0x103416c834b0496 0x9c404781048207)) (q (w 0xb8401688d50722 0xf744a7402d8fa6 0x7c4266877b142a 0x2428d833d15ae) (w 0x15045378aab084a 0x14ac41e86af0a02 0x24e41178507009a 0xaca026c6af15fe)))) (q (q (q (w 0x70c19c81e304ba 0x3dc16582cf01ea 0xac456b85bf0af6 0x604047823d00f6) (w 0x65c197832704e2 0x4cc238801303a6 0x20542ca40f58d5e 0x260c20e834d06aa)) (q (w 0x18a42df89f90fe2 0x25cc31387dd0fa6 0x13a431087a512e2 0x954016810281ef) (w 0x13a431080f7022e 0x24e407a83170076 0x14ac41e847101f6 0x1abc27383b3009a))) (q (q (w 0x3ee235821e81ef 0x3d6295883d01e9 0x91c10b83110149 0x165415582cd03c2) (w 0x260c20e834d06aa 0x16cc2df89f90fe2 0x189c3ee87d30c52 0x1e944b88973141e)) (q (w 0xec4fa84e90c42 0x3dc07d893901ea 0x1abc238804d0266 0xee27380690766) (w 0xfc08f80650285 0xe741d584610412 0x1f12026c13302ca 0x91434a403b8076)))))))) (q (q (q (q (q (q (w 0x3d6235870280d3 0x228a07bc0790011 0x4cc19d800906de 0x2c0a140fb8a92) (w 0xba2003c00f000e 0xec2a480070362 0x3e02980da8017 0x2e2a005c00b01e9)) (q (w 0x3f4190403b892a 0xb84270801681b7 0x122400bc44d088e 0x3f61ca851881eb) (w 0x4163ab87010d39 0xc1a0d8c049023d 0x13a40ec862105c2 0x47a0f1c28503b3))) (q (q (w 0x7bc0d041f18412 0x9c407a41ef849e 0x7d604f8a5a81eb 0x29ba101c14d0ced) (w 0x16cc48c42178d0e 0x2bfc38b84e90c52 0x85c58b818902e6 0x150439d42458016)) (q (w 0x2c2558721048f 0x1e945198106849f 0x26f212ec4e90c42 0x5f44ce845d0742) (w 0x97437881890186 0x2c2558245049e 0x91c0fa8756848b 0x12ac27486290aea)))) (q (q (q (w 0x7d60058245113a 0x8bc369821715f5 0x43c0ca42178016 0x94405a82b704d6) (w 0x2d625581890f52 0x1bc405a84711691 0x2c003835d15fe 0x7d410b825d042e)) (q (w 0x20941ba8008816b 0xfe453984db06b6 0xdc20fac8710a92 0x14d41918295041e) (w 0x12ac0c4845d09b6 0x76457d42178a92 0x1b4c13f8ba5029e 0x1c0fa8b15001e))) (q (q (w 0x7d458a82170e12 0x3e003800b016a 0x112424482e10379 0x2d621b8133088e) (w 0x150403b815f0011 0x11438b4077884a 0x6ec108815c808b 0xa6c099810d114a)) (q (w 0x1bc20afc007086e 0xcbc11841bd816a 0x32406882db02c6 0x1140de81d30312) (w 0x1c29584ab00ee 0x452064c00f0016 0x4341c340d18422 0x41439084370536))))) (q (q (q (q (w 0x4162558077084e 0x45608684db1491 0x824243888705dd 0x122426481f9041e) (w 0xf741a6826d0d32 0x2a644fc87f106c6 0x90c18b852b024e 0x1f4c31485bf0956)) (q (w 0x1e9458e86270fba 0x1f020dec4e90c42 0x6f405a8217817a 0x41425580770726) (w 0x2c064800f000e 0x1dc05a87568193 0x1c005800f0956 0x8240c28014820b))) (q (q (w 0x3240828434837b 0x62415f82508193 0x1c1dd86d2820b 0x8c600580c9001e) (w 0x3c05a8b1515f5 0x326118800b0192 0x3862a4886f01c1 0x7dc08b810101f9)) (q (w 0x18a431085bf0f4a 0xdd42628489162a 0x99c12f84e90a92 0x43c1a38ab503b6) (w 0x17640e8835b098a 0x57c338800906ea 0x15240fa80e10da6 0x2c00384ab10e2)))) (q (q (q (w 0x11f2005c0c9001e 0xa743e789e3021e 0x152443884ab0802 0x2e23b800a801f) (w 0x326058893d037d 0x22a2042c0850a19 0x3c40c640e18422 0x5243a640f1880e)) (q (w 0x3f623684730e9e 0x1e9446a83370a31 0x2c5c02381f28203 0x1dc259828883b7) (w 0x167c52d40779556 0x1ca20f9c243062e 0x37a0fbc1ff0506 0x2206fc2c300c2))) (q (q (w 0x12ac2a488710ce6 0x91609981a08463 0x266c4de810d110d 0x7d2127c0070956) (w 0x1ddc34f41f5800e 0x18843e986290ace 0x264c08c826884bb 0x1bc07b80808233)) (q (w 0x2a3c53140f7825a 0x22133c47f08f6 0x84c03780f706e6 0x3de067866e80df) (w 0x4344e6426b817a 0x9b6343849106fe 0x9ac04f81271005 0x124421b81ca84d7)))))) (q (q (q (q (q (w 0x10dc13687808397 0x1de44eb86d9020e 0x9ac27486210016 0x18a42d98a97000e) (w 0x972083c26b09d2 0x97608384e90016 0x2b5c34e82f70d85 0x159c53e8423140e)) (q (w 0x41c12e84e90c52 0x82c18e410784d6 0x82e1f083670826 0x124037c12d00dd) (w 0x9ae156834284bb 0x2e3406e825d0cbd 0x1d84170868a84bb 0x27c3898827046a))) (q (q (w 0xb2c2dc826d900a 0xd942528ab0851b 0xcfc004429587ce 0x133c26384db096a) (w 0x7960f2807c853b 0x4841db81d70b79 0xade24884c88563 0x113215fc575139d)) (q (w 0x83c24a816103ba 0x2364019844483bb 0x152c2488a1d09b6 0x59c0d040339376) (w 0x148426d88ee8343 0xcc23a84990e9a 0x2d7400440338a96 0x153c1fd812f091a)))) (q (q (q (w 0x1d8450e85030587 0x197a16dc54f08ea 0x366340840301b2 0x8c3b5810d0a51) (w 0x15bc136827108ce 0xb6c008876101b2 0x8e00386810a9e 0xa842a4848d0011)) (q (w 0x124414e412f825e 0x1f2c37e429d943a 0xdac47642a186ca 0x163a16dc65f16de) (w 0x1d1213cc279050e 0xd443384190ed2 0x15d440285bd0bf6 0x9f4093856f0ae6))) (q (q (w 0x4da01ac097154a 0x1064146877f07ba 0x49c3988771006a 0x22743be827d107e) (w 0xd63aa86810d36 0x1d40f083670429 0x13f41658865083a 0x1ee42de85fb0bc6)) (q (w 0x15b42b985750f3e 0x97209bc2ad024e 0x1cc43b88137080a 0x22743be809f024e) (w 0x201c1bc805a83c3 0x1404202862b092e 0x7843bf8541084a 0x27c44e82db0efa))))) (q (q (w 0x16e0038755024e 0xd402d80cf0e29 0x82c3bf40358d02 0x9c420e8aab06ca) (w 0x1d8425e85bd0bf6 0x1e1c2b785730aea 0x1cc43b8861308ea 0x22743be8127013e)) (w 0xd601a87550d02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(2,2040039),(3,163),(4,14631420108),(5,2089081),(6,139103322218702),(7,1148544913673306152),(8,9445872502354197839912),(9,12281348129),(10,96768164429864),(11,12544848945541253726260),(12,84629271732816998652125189),(13,194065949990917),(14,2072663),(15,1387146622072692741),(16,1071983720075288616),(17,5132063715993553054950569569878069),(18,684629066171596841),(19,1116978479696379937),(21,117658012811350),(22,126039814862752870242164861),(23,5838905369),(25,76473745578101271909802025),(26,9150593985084170108981),(27,229256563826741),(28,299612320805058741430701465604),(29,1031436476465053828),(31,56221544604673610776739880),(32,1026944425064693846),(33,8194885793540530644027615652159513),(34,9298199412841378136104),(35,140203236565127),(37,1261030437799796743),(38,8449338455220539523112),(39,314474552821451142266691592217),(40,14647975838707079127058),(41,1139536614907363414),(42,4685720721840937345044),(46,79723788034088),(47,84121834545192),(49,79723788017704),(50,84121834528808),(51,84122371432488),(52,1139537164662259740),(53,8301741978034516303912),(54,4237577195675992614271046580974133234154864665),(55,981871040161447976),(56,9408699754191678119988),(57,515045625780947561594479673489),(58,193522570109007),(59,9408979014206107172916),(61,237502900699156),(62,4095636594410358423596),(63,1139534415145148502),(65,4611956251999162499084),(66,8449410521610939695156),(67,124830114095201073207369768),(68,125358687879268),(69,1842008535035191302),(77,563017030140936221),(78,5838708761),(80,1139534415145410646),(82,15385386288375780638772),(83,84122639949876),(84,86321663205428),(85,14610298719827592052753),(86,1130498624762978356),(87,846760851511083048),(88,86321663090740),(89,981897982155620454),(90,8523427155096078024744),(95,100615582679160),(100,66497856856305024539598900),(104,103366643712052),(108,5679701161644048940424749195919413),(109,95116883034152),(111,5172554243986944112202939708252212),(112,1017933926738911284),(113,77380550627781393241464985),(116,208915733127276),(117,15237582629110666403887),(118,77077212075463598836686900),(119,421971238626584755520611908643265645445126),(120,77077101404006355901227060),(122,12544817384604431786036),(123,118207700975640),(124,1031441968183803928),(125,77077470622648143599534120),(126,8264965570280584282153),(128,15386223936464317022252),(129,77077470577600051758399528),(130,1148544910854864936),(131,968340446848131112),(132,8053940326),(133,1031424930250530868),(134,127008761045032),(135,102266460979240),(136,53332421566496),(138,1148544913472086056),(140,285875567684741415975649976492502192913634206738087968),(143,96768030212136),(146,53327991832593),(151,9408852909568586104989),(153,125905154768936),(155,695760689384303108047459754009),(157,8523220017553651859496),(158,22817726532),(159,548888),(160,224307217989731),(161,9798992004),(162,9150242665829321605160),(163,55011880739633654970171446),(164,127008962437172),(165,9408839381174766108724),(166,123159664861280),(169,369324309858295813),(172,1387164214124453908),(173,10773348923201055662084),(174,97867541938228),(175,127008961364008),(176,125905692565544),(177,90718635196456),(178,90170222338100),(179,125905155432488),(180,95118292983860),(181,125905692565556),(182,125905155432500),(183,1139541563112464436),(184,1117010915356606584),(186,436893148883689492),(187,3210102794234831904775),(190,7047480478460130828312),(191,93702598165046504173404166),(192,100617059360808),(193,96218475716648),(194,127005338427432),(195,100616522227752),(196,127005875298344),(197,127004801294376),(198,631416521395984781813470076980),(199,66524010487833),(200,819750800901324841),(201,1035927981531652230),(202,1040432131048800296),(203,1031427681042202664),(207,122112945239815046927032358),(208,8449401510561984847912),(209,96768164659240),(210,91270472073256),(211,792318199059693733758357471257),(212,631412290155629643059306758196),(213,139654957023358),(214,307041168527758110209454997532),(215,138551150108828),(216,96768029425673),(217,9371972933317009637463),(218,69827377963061),(219,1144052852273356825),(220,8782597832933994600581943831822361),(221,102266259734690),(222,127005338173480),(223,846774597487591476),(226,14020966716627682312237),(227,117659958976566),(228,114859316629765052390809620),(229,102770059001130599619928089),(230,28039694196756),(231,103365100077108),(232,140753461969069),(233,12282388532),(234,37385341706248),(235,235847391846420),(236,1031414483010920508),(237,9408879935012694573097),(238,125906699264040),(241,1031414483010920477),(242,4095636594410358448172),(243,1148541614735728785),(244,13909417057456000639031),(245,103374595630360214433882167),(247,57733181580107307937759272),(248,96218274398248),(249,14943123760930405687302),(250,140203236532439),(251,563016476895027232),(256,1441220603255398417),(257,123159664394264),(259,1031441972680376372),(260,11879702568),(262,1000352270494192435406259298321),(263,11879686184),(264,12550823988),(265,11879456808),(267,125358754963480),(269,2576128492270976979045389061791752),(271,139103657705574),(272,262462330902642123870004674578),(273,103916399468596),(274,139100906020916),(275,1031419433564831784),(276,139100905775156),(277,1535796196437041188),(278,36574101571839555914793001),(279,1015895),(280,1148544913942257870),(281,139654687867004),(283,1720444885033271351),(284,117655798063190),(285,136349643235352),(286,851275997957562420),(287,100616321007668),(288,4259921471595942850919671855619228376039260192),(290,8449401510561984184360),(291,140204713033943),(293,125907236134964),(295,9408879931164336685096),(298,123155772538913),(299,8782597832631763145679386251100188),(301,1139542110049198132),(304,8412152194057900466201),(305,1153060608197230756),(306,123155504037921),(307,210015244607574),(308,7748194942241065057763209997778960),(309,571990141716308000),(310,126039851864285070808752153),(311,69825498636358),(313,138555176222816),(316,14610384314609596538926),(324,1139514621251829812),(325,572025875844210720),(327,1031422181135917108),(328,436893146467737620),(329,124807187562548),(330,4685936918815461326880),(331,124805576818740),(332,12282003542),(333,127008962355252),(334,77380587539282839792386223),(335,104465886666804),(336,38387896242242555669504032),(337,1720444884026351671),(340,229256362385485),(344,38386973711360992108290068),(345,4021840609816753848364),(346,32946918338680239438708780),(347,1139541562978074800),(348,66526963752985),(349,69824827482167),(350,1148522920622260386),(351,238047824420889),(352,235853767778391),(353,9335065932174102028445),(360,3911115110478472429574),(361,1540300898059345987),(362,76472712488368409553420340),(363,216060880781411),(364,1031448572635545640),(366,1040457421293019176),(367,12282175620),(369,136904500314208),(370,229256563826765),(372,1153061706769203362),(374,136901412487222),(376,13691822212),(377,90169685352488),(382,12618036870511105556559),(383,3800421137435417001991),(384,8486322019207656554536),(386,16711950489),(389,1031422181739896884),(391,136354743648359),(393,106398017173118713994616852),(394,188025011970135),(395,1491011),(397,8264965594469840093224),(398,15053020595190753755202),(402,69824827285557),(403,1031424929914322984),(404,9408636703796895031348),(405,572025875844169757),(406,1031415583260844072),(407,57128497286854210344992808),(408,1720444885033345071),(413,1153047412446986404),(418,7969714099905276977204),(420,14093884498192760496175),(421,1062975419294580776),(423,115465402853049207104331808),(427,1008889885857587221),(428,9408965495159814340742),(429,77380661425344374216720546),(430,8389042196),(432,8781663611061588770958),(438,262472305868950137102397882384),(443,8302034751047588880529),(449,85772107948053),(450,5608481308422950846488),(451,9408623198495906701364),(461,563005485268705312),(462,86321931657268),(463,103364630306868),(465,139102583701558),(478,1148536666665009284),(479,124259176767643),(480,9372081020809457844379),(490,16711860348),(493,309517049676330112222436499502),(502,1720444884764966967),(503,125909249400884),(506,563003286044172317),(507,1153045214363517085),(511,238052790689845),(513,153935184863249),(514,139102919516317),(517,8781713155606768435252),(523,69825498636320),(525,572023679639805977),(529,69827377422389),(531,138546787024920),(535,63473212974266446591045718230008610878),(536,77380403053827704053039224),(538,125359358943328),(540,139652339056761),(543,9445881510652964102334),(545,103366039601204),(556,47831507509273),(559,139104865665144),(560,842263300809064500),(561,15238051006225121468471),(562,1035953273654157408),(576,572025878461734967),(577,563017030409273404),(578,1031432077814431796),(579,1441205211233648665),(582,1153045214564819101),(596,1648378493358686254),(603,136353804419100),(606,229252201357332),(608,136904500232278),(609,136903559987286),(618,139102583193686),(620,1927607717301207090),(626,47831507476500),(631,139104932864215),(633,16711950551),(637,15237573608719084118071),(638,1720444883154198590),(644,1031427679767928884),(645,140202833731774),(649,3210102802481974534182),(685,1823994134176776196),(686,1842008533156143110),(687,572025877656272925),(689,1873515038850056200),(690,207266465685557),(691,3547445),(696,3449113),(697,3514649),(698,3547417),(703,3252517),(707,3252519),(708,3481897),(710,14362984647),(715,32038674262801896899411984),(718,14942340130748496445506),(723,208923115102330),(729,3547447),(735,3547457),(736,1860034479557951543),(740,563003285104361501),(741,119687567288493311217205314),(742,14093884498193632993367),(744,1139534415682830481),(745,22817685581),(757,391851654649405478),(763,819740904289386517),(777,1261030437799796756),(778,1860053722890649650),(782,114860939934234693262360653),(785,69827377963116),(790,1116993323170562168),(814,1697904892972613687),(822,1396176911541395503),(835,139103724937437),(848,23623114769),(855,15436906617),(862,1139534415682314385),(865,139103724937380),(867,4685909895567288541209),(873,16913186940),(876,139653278580857),(882,1153061709118447799),(886,2576140869556192473976843096408108),(888,125356540370998),(890,14094843766013774299198),(891,4686036011202611175479),(892,1035927981531652233),(893,572010484828733460),(895,153938137686041),(896,66526963277849),(912,138553766936697),(937,1711437685778645052),(948,193520556679200),(953,11806488217656794357777),(961,1540287703718486098),(966,1720444885033271358),(971,34087612129297),(973,1387141674270367769),(974,3383639),(975,3383607),(978,3416445),(979,4612235510914549776416),(983,1787965339506745350),(986,22817726484),(988,3383679),(989,3137917),(992,125354527105048),(993,11437553349376742924335),(995,186923755429908),(1001,3416405),(1005,3579091736498885148704),(1006,3514721),(1010,139650258731134),(1012,8449626689444714094714),(1013,66522601168904),(1016,114860497212376374477168672),(1017,262470492037476332793191841836),(1021,544965795038658580),(1022,2040033),(1023,85772108308513),(1025,66522601168916),(1028,47832312987677),(1029,1148544913942167758),(1031,18790686737),(1033,3514709),(1045,139653412798505),(1048,127008962560166),(1049,436900846740586521),(1059,17114800344),(1063,3137847),(1065,1711436586065633325),(1068,4612235510913610252320),(1074,1441221703438303264),(1075,1441205211233746973),(1077,1139514621251829917),(1078,4686022487209387999264),(1080,140203236532443),(1081,572025877655953428),(1084,188022797295686),(1090,186923754954777),(1096,22817841234),(1098,1153061706232332450),(1099,186923755389005),(1102,8389042201),(1106,125909249327253),(1111,1878069772278186061),(1112,1008921229388414992),(1119,1387138925356941337),(1120,8120885318),(1130,229256563556412),(1131,141303955308668),(1132,139103590695076),(1134,2072825),(1137,208915598770235),(1138,126454307004444),(1147,226505905651744),(1151,12987660880249826844704),(1153,210560637919270),(1154,136904231796888),(1159,2287666498711490560008),(1160,14611532850166615097376),(1166,572025876179771424),(1168,1071983720075542734),(1175,16711868569),(1180,138553901154425),(1183,1139540462862303355),(1184,208915733127228),(1185,8781650092566125265041),(1188,1720444885033402430),(1189,66524614623264),(1192,11438134387407160565815),(1193,9445881505701738938530),(1194,18858147860),(1195,306262368525123592),(1198,4686035998008270110752),(1199,572010485097414688),(1200,170428463505427),(1201,1585336894333083680),(1203,11437481281888174194743),(1204,122113314174696520581120029),(1205,14094708658021262041135),(1207,3137817),(1208,25502392427),(1209,25502392379),(1210,1720444884831576111),(1212,22817841243),(1213,1441221702901375008),(1216,170427993694255),(1217,1711543788650209312),(1219,1441176622521909277),(1223,210015244501051),(1224,175934544527392),(1225,1441221708136013856),(1227,188023401275474),(1229,1148555359436914878),(1232,14093884496543492988990),(1234,123314344747334449559617602),(1241,1819512527466668073),(1247,136354743648297),(1251,22817759300),(1252,279256164393492500),(1253,15301812327),(1254,76473265944715673285705885),(1256,136354877866085),(1257,1153060608197230779),(1259,139653412798585),(1262,4686035998007800332320),(1263,2089209),(1267,122408425186410819356295234),(1269,127008023109798),(1280,421967749342159459622661963987299036446724),(1282,7674638256168252850309),(1284,1842159718756515865),(1285,229256563490836),(1286,1139535514053419196),(1300,9335169517714511872120),(1303,56631627595863),(1304,129757876101284),(1307,129757876101316),(1308,127008962543725),(1315,572025880273862718),(1319,14093884495994609451063),(1321,1387141674270367764),(1323,53330877587481),(1328,1441185969645789209),(1329,7181353014),(1330,140754602934447),(1332,8302034753247350751377),(1334,9335065933273747423377),(1337,1153061709118496990),(1342,169328482099229),(1348,127008962633926),(1350,572025875844038685),(1351,1720444884832075831),(1352,136354877866025),(1353,9445881507354093748381),(1354,170432825581618),(1355,170432825581621),(1356,193520556703769),(1364,1400686560898859058),(1366,208915598770229),(1372,2576128491667288936085707345477676),(1381,77078282337941328869294242),(1382,4686036005155297280032),(1388,1878069767647412269),(1393,229263543345205),(1396,562967547553718292),(1398,9335047910074916995096),(1399,122113314174699270299787296),(1403,1648378493358686257),(1405,125358687854678),(1406,130857387704455),(1407,125902470979637),(1410,2576175536713622981926657091674158),(1411,13691822229),(1413,693278461854797997441164771353),(1414,140203236565190),(1415,9335079443514820132892),(1418,991319),(1419,140203236565158),(1423,1842126183651868697),(1425,27985223762),(1427,1135026966690889852),(1434,140200551743650),(1437,126454038077464),(1441,188022327492615),(1443,138553766936679),(1448,138553901154345),(1453,123157584314464),(1455,1860056473280561207),(1456,136351723847800),(1457,1116978479696379925),(1458,1144000077460652053),(1463,1116971880478351369),(1464,136349710581880),(1465,127008761045158),(1466,9150598491985956544632),(1468,1878069768117198884),(1469,1117016417612955768),(1471,139653278580839),(1473,1148554259388268664),(1474,69825498636343),(1481,127008962699471),(1486,153933305774087),(1487,127004733988935),(1493,138553902006396),(1499,13691822215),(1500,14021164875011286925388),(1503,1153060606586519697),(1511,127001042673703),(1512,15436906537),(1516,139104932896956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21aa02dc0070375 0x1c11e41bb800e 0x82e00382bc83c3 0x254a10ac0070511) (w 0x1c194423d800e 0xa1e00389cc84bb 0x2cd2144c007070d 0x1c565428d800e)) (q (w 0xb6e00383bc857b 0x632174c00705d1 0x1c16a418d800e 0x6a600381a885ab) (w 0x132177c0071129 0x1c0f7404d800e 0x43e003810e83df 0x40a01fc007007d))) (q (q (w 0x1c1ad4103800e 0xc1e003832e85ef 0x3a038c00700e1 0x1c078400f800e) (w 0x1e003807681e3 0x100c26782130cbd 0x9b4514856f06de 0xd42a784910022)) (q (w 0x22743be40778d02 0x9f4340807704db 0x4ec4e840778d36 0x8d41098715029e) (w 0x159c0248b6f14fa 0x221417385dd12ae 0x1d8413e8681012e 0x1de34d802700ee)))) (q (q (q (w 0xf3c09dc54f0021 0x1dc340803504da 0xb9c4aa80d88623 0x9b401a8681013e) (w 0x1a0403b83110ec2 0x184c25e856e80ef 0x1a6c013809704fa 0x8a03bc68100ee)) (q (w 0x9b403b8035079e 0x402011c0bd0d02 0x1d8201acb7902a2 0xa4203bc03715c6) (w 0x12f42b14097824e 0x27c13e811b01b3 0x19943ff805482a3 0x1be408f40558706))) (q (q (w 0x9c45ec426d8346 0x1dbc145826b0eda 0x204c189428b800a 0x12f42d2856f0be6) (w 0xa4604f81270f36 0x257c14a8b1f1349 0x27c1568137012e 0xc5c09387810eea)) (q (w 0x9c45ec827f0486 0x25e093828b0522 0x1444e88dd0ed9 0x22740678716826f) (w 0x9ca145c09711ba 0xa2c46e8291913a 0x133c1b98aec8517 0x9ac104829d04ca))))) (q (q (q (q (w 0x2f6424882710376 0x15434184050a96 0x3dc27986770846 0x86a02ac28b0d0a) (w 0x3de02b81270e4e 0x2f64138809f01b1 0x36602a8057024e 0x3640db846f01ed)) (q (w 0x141c9809714c6 0x22c4262409780aa 0x242b784b50806 0x6ec1e883c9097a) (w 0x2f64248803304e2 0x15c0a886910a96 0x25c1ab829109e6 0x15459d805509e6))) (q (q (w 0x22745a34033800a 0x15601988dd026e 0x19e400284670cf5 0x8c0198055012f) (w 0x8c497802313be 0xce5bd8a688047 0x1df2010c4370041 0x514037405588be)) (q (w 0x1a0444e805480df 0xbe413740558046 0x1ce1b9807281b3 0x3de09083f50fb5) (w 0x23c073806116e1 0x172c20c406186ba 0x17cc5a187690f5e 0xdf41ae80770bc2)))) (q (q (q (w 0x8c3a387710e62 0x1de011845f0efa 0x197c1d68061045d 0x15403b81170252) (w 0x18620880230e8e 0x1de44881550455 0x12540c98bb70899 0x1d82073c22702c2)) (q (w 0x2e42338193065a 0x2994007876b16e2 0xc943bf85490802 0x1d1c030875500aa) (w 0x15407287150046 0x2a4c0718b7481cb 0x1a6c2a4840101ca 0x117c19288090efe))) (q (q (w 0x1843aa80550e8e 0x2ec38a82190046 0xcec01d40e580aa 0x2dd45bd80e28077) (w 0x38e09c8431079a 0x1d1c38a83250efd 0x21c454841298046 0xbba097c401025e)) (q (w 0x2dd421084b103a2 0x4a42a480e3025e 0x86422f88090d36 0x15401187470e2a) (w 0x186030875501ca 0x182071c4a31291 0x19d202ac0550176 0x23743a4402b8056)))))) (q (q (q (q (q (w 0x32c062814280c3 0x1641b38318818b 0x1a841ef85cb05a2 0x17842f9878305fa) (w 0xc2b5837d0b8a 0xdc56c81008007 0x22c3d786090006 0x9fc1be821905fe)) (q (w 0xe0518095113a 0x19ec19280bb0e1d 0x1661f382a0806f 0x154011889d00c1) (w 0x15bc06b402f805e 0x1d345878a6c8147 0x74410540e58cb2 0xd72094c50b0962))) (q (q (w 0x1dbc3bc82f90006 0x8bc09f8055000a 0x8c017802b170a 0x20aa001c05513be) (w 0xac5c28055000a 0x1852097c023005e 0x4f41ee85d512a2 0xdf41868309082a)) (q (w 0xc640cd822a826f 0x172c20982d10ba6 0x4dc43c83df07c6 0x17142f085f315de) (w 0xd40a085b90b56 0x22c13f812f0a8a 0x18140a980950ab6 0x4fc117835d0f5e)))) (q (q (q (w 0xdf410c800302ee 0x1d9c011802f0056 0x1dc2378055000a 0x8bc1be800304fe) (w 0xe011802f0056 0xac4ef80370edd 0x15401780050046 0x11340b380be806b)) (q (w 0x235455682e10912 0x1c64117827f0f4a 0xac01a82f904de 0xe0018023005e) (w 0x1d9400185e1132d 0xd417c826f06fa 0x104401789050056 0x1544ef80550046))) (q (q (w 0xc52001c03508ce 0x277c571876f0bc2 0x1dc02a80050eb6 0xac117837d04fe) (w 0xd60018023005e 0xe01a846f0005 0xbc00187fd0405 0x11dc001c0550046)) (q (w 0xbe10f876c8047 0x1d0201ac18f0005 0xde001874f020e 0x1dba02ac4050585) (w 0x2c38c40778016 0xdc01a80688117 0x1d3201ac0031272 0x1cfa01bc7570396))))) (q (q (q (q (w 0xdc08387490396 0x1f4c314856708e2 0xd400184e90c42 0x153c3438010806f) (w 0x45c09180e48023 0x1e6c00c804104fa 0x18a42b385750072 0x66208800309d2)) (q (w 0x1af45df83f30011 0x100c34986590426 0x1bc40c489eb057e 0x1fc2a780110032) (w 0x13a4314857508e2 0x94c07740198006 0x774268805b01d6 0x7c0ab8271071e))) (q (q (w 0xe43cd88bf173a 0x15d42d9861f08e2 0x18843e986290ace 0x11404f800309d2) (w 0x643908437021a 0x660018035006e 0x1d6200fc00b0f01 0x7c00581ab020e)) (q (w 0x4436c40358006 0x1dc01a801f0016 0x2d7c531401f8006 0x6430f847f08f6) (w 0x66001801f09d2 0x8416e84ad0b19 0x18a42d98a970e2e 0xc1c9802f09d2)))) (q (q (q (w 0xc00c801d0e42 0x840f58716803f 0x1e042558721086e 0x18a42d9861f0f3a) (w 0xc1c9802f09d2 0x11dc00c801d003e 0x11c415940198006 0x11ec2e68750803f)) (q (w 0xd6169871e8043 0x6201bc00b0eb1 0xe8c38b4019913a 0xc23580188073) (w 0x56c000817e8033 0x3ac13c857f0b0e 0x1b0c529868309ee 0x187c0a785b30ace))) (q (q (w 0x19f427487fb0c52 0xc00586850cf6 0x600c866f0432 0x1060a786c30d05) (w 0x1f0423880cf0001 0x600c86750006 0x8d40e480410cf1 0x18842b387a502b2)) (q (w 0x13a413d80190c52 0x2c342867b0002 0xd5a000c0030032 0x19d433d81070022) (w 0xc00c87c10002 0x40da86828003 0x64001800b0d0a 0x742b286828003))))))) (q (q (q (q (q (q (w 0xc00084e90032 0x400586848003 0xc23580030032 0x10fc09481da8003) (w 0x462a4880b06de 0x600184770001 0x6aa00cc00b0ec9 0x2c34f40418016)) (q (w 0x1a60da874a808b 0x1fe0a680a10e91 0xa04ac0bd0001 0xbdc539409f836a) (w 0x1fc00580688143 0x1a604a80010006 0x8c41b783fd0141 0x2c54001407f8a92))) (q (q (w 0x22440d9406980d2 0x2c208837d15c6 0x13a431087d30486 0x15943a540958006) (w 0x1a4274800b012a 0xffc0d540958006 0x18a400580950da6 0x1a4083800309d2)) (q (w 0x2bfc36c40958006 0xc00581ab0da6 0x2ec01c409f813e 0x41c04a8001013e) (w 0x2a3a000c00300d2 0x1e4006400388aa 0x6011800080d3 0x2a42011c63f1291)))) (q (q (q (w 0x38204ac0010292 0x174122409f8002 0x17600082090306 0x286000822513a5) (w 0x111a05fc00101f1 0x38613884890526 0x13d415e85a70991 0x76c255835306b2)) (q (w 0xa6c4058b0d008e 0x46424340e58002 0xab409381c51342 0x18a42df8243062e) (w 0x187c3dc86210f4a 0xf6a075c4f709d2 0xcc427e82cb0ed2 0x15d43dc85bd0bf6))) (q (q (w 0x13dc02c856d0ae6 0x3be19a82b480b3 0x3e60c3803d0349 0x5a083c0c70285) (w 0x1ffc16541198002 0x124408c82710452 0x3d407441298002 0xe141b1817481eb)) (q (w 0x50c12d80a7056e 0xc4104803f0346 0xb8410a8225011e 0x23641a58293052e) (w 0x29e00081330922 0x4be0a180650601 0x4ba09bc1e30d3d 0x4cc0b2815f0182))))) (q (q (q (q (w 0x3840ec40c18002 0x30434086850c46 0x2fc05384270266 0x23c50540c18002) (w 0x844350815d0be6 0x47c109810f0cbe 0xa140af812f00be 0x1a0402681650d36)) (q (w 0x29c21380c10016 0x2502053c0010266 0x3a2060c00101ea 0x1044213802d1472) (w 0x1d1a016c0010f4a 0x38605380bd08ee 0x279c11683330de9 0x261c13a841d07ce))) (q (q (w 0xb2c4bd841912d2 0x19f415687ff0cca 0x18843e986290b7e 0x189c3ee861f0f72) (w 0x5bc257828681eb 0xa6c0168aed0922 0x4b4236867b1726 0x16fc3b9864701ea)) (q (w 0x1a1427486290c42 0x1a0433786750016 0x4053831701c2 0x17c0f88214805b) (w 0x1b0c46c812f0526 0x17e000813302ca 0xf9437b84f7028d 0x13402f8427026e)))) (q (q (q (w 0x4016800b0266 0x1bdc117405f88ee 0x2c02f866f0d0a 0x2e4097405f805a) (w 0x4cc0b2815f014f 0x2e6000805f0d02 0x41f784e10109 0x3c406f8b70810b)) (q (w 0x4095839d04ba 0x17cc3d280e481bf 0x8bc23786a10ed6 0xe4c38a8b850efe) (w 0x7b418f807281c3 0x2c5c40580470322 0x37c54880010536 0x2e4070865f0262))) (q (q (w 0x1c545c2877f0d02 0xb602f802d0726 0x11e0df8a0d160d 0x6b415184a311fd) (w 0x70438080eb0aa6 0xb2c09481f90f86 0x1044156886504ce 0x4cc093800b01a6)) (q (w 0x1f4c31485b30b7e 0x1f7430f87b90c42 0x17e00084e90c4e 0x4cc24882290231) (w 0x1fc403640738002 0x1cc3c08a990832 0x17c3bc8701008a 0x15d43e987a50fba)))))) (q (q (q (q (q (w 0x18a431086270b7e 0x49c005843b09d2 0x1cc2fb80d6808b 0x1f4c3d280c10e2e) (w 0x13a431486210aea 0x49c18b80450116 0x4099802d01a6 0x11601682b908ee)) (q (w 0xa8c0bc834f15ed 0xb2c4d9819f04b2 0x49c156826710ca 0x99c0d3405f8c1e) (w 0x16fc09382ad00db 0x13a430f87b90c52 0x10741f080ee8117 0x2c2a05cc34f0832))) (q (q (w 0x169c00b40df92c6 0x38600087d30f4a 0x25ac13483690dd9 0x18fc4328a99151e) (w 0x3842dc85ab0be6 0xa0c4ae895f07ce 0x2474156827104ee 0x427b8133024e)) (q (w 0x73c14987e881cb 0x3963b880e481d7 0x3be000812d0351 0x3bc09680ed0289) (w 0xd8c1ee86a10cbe 0x3943bf8a990832 0x14f2078c001024e 0x2e0c144828d0966)))) (q (q (q (w 0x77400b84f50926 0x1824080827101c2 0x1f4c3d28983163e 0x17ec2f985bf0aea) (w 0x4cc21d812701e2 0x5e00080e50efe 0x23641a584e1008d 0x5c3be84910452)) (q (w 0x144200bc0010266 0x17ec31c86450172 0x13dc48e82830372 0x40754047824e) (w 0x25cc4c180428173 0x15d43d2804b03e6 0x49c2fd85f30b7e 0x5a4089814a8087))) (q (q (w 0x50c0c68a050616 0x4b4076803d004a 0x1a8432f825d01de 0x2a6420c836307ba) (w 0x10ec023877f0086 0x5c06981270ee2 0xb40228715062e 0x16f402f40258002)) (q (w 0x15b42b9879f0f72 0x1d43b480df13ce 0x67a01ec1270832 0x219402581f30332) (w 0x17ec2df85b30aea 0x1d1c003877f007a 0x49c012822f0efa 0xc5c38a80170ee2))))) (q (q (q (q (w 0x5e0008045005a 0x181c2b787a51771 0x10643b489e701be 0x2a52012c07509ee) (w 0x4740eb85b1039a 0x1df400387468087 0x1dfc5748001045e 0x1a6c5b1811d0086)) (q (w 0x1c5401680d3002e 0x23742134017808a 0x29a016c0170002 0x5c002813302ca) (w 0x2e143b7846f0002 0x24bc103800513be 0x1c62021c001002e 0x277c021870f01b2))) (q (q (w 0x5c002892f040e 0x17408340438002 0x191c10982f304da 0x250431b87dd0d42) (w 0x13dc09980b904e2 0x139c3378b850056 0x11bc0008017000a 0x10c00b80050cf6)) (q (w 0x277c342402d805a 0xb600b8043005a 0x10e000822301a1 0x50c05880290909) (w 0x10c087803f023e 0xfe0008133018e 0x9c4022c509039d 0xfc34e80990562)))) (q (q (q (w 0x4cc27688dd11ae 0x12e000822f00c2 0x16f434b87dd0079 0x9c448782cb0132) (w 0xab45a88bd90452 0x15c093822f000a 0x1c5a8403d8002 0x184002803d0466)) (q (w 0xbb4000804b045e 0x1e00b802d062e 0x11c4b887bb04cd 0x9c405c403d970a) (w 0xabc11084d8808f 0x24c160828308a6 0x2774137895d159a 0x49c27b83e50df6))) (q (q (w 0x2472025c00106fa 0x372023c4f7008e 0x198c2ba82130362 0x2d94142812500f6) (w 0xebc023803f0d3e 0x104409989df09e2 0x176000812701a6 0xf621d803d1055)) (q (w 0xa942dc8991037d 0x255c29c80a5011e 0xfbc17084db09c2 0xba4206816b0496) (w 0xf44238545075e 0x1044093805d00ae 0xc5c00080d3000a 0xf600b802d000e)))))))) (q (q (q (q (q (q (q (w 0xdac13682130ca1 0x9c401f8859035e 0x1c641d784f70172 0x1409989df09e2) (w 0x420880170a1e 0xf4387812708de 0x34c00b8005000e 0x1da406f4007805a)) (q (w 0x16ec2de85710fba 0x40224017824e 0xf60008133005b 0x110a022c00102b9) (w 0x40e9405d8002 0x1d6000821080bf 0x5b203dc0010449 0x40f040938002))) (q (q (w 0x296000823e8133 0xa3a05cc0010429 0x413040d18002 0x376000829e81b3) (w 0xd1206fc0010615 0x408540e18002 0x3ae000828881cb 0x522076c001073d)) (q (w 0x420540ef8002 0x3d6000842681e3 0x2a2080c0010535 0x41ce40a98002) (w 0x2c600080b0820f 0xb52085c00108c1 0x412541138002 0x47e00082d8823b)))) (q (q (q (w 0x58a094c0010265 0x4009412b8002 0x4b600081648027 0x3ea026c0010099) (w 0x40b740fb8002 0x4ce0008196825f 0x2ba09bc001064d 0x406d40af8002)) (q (w 0x4f6000831a81b7 0xd2a081c0010205 0x403841418002 0x2b600080ac80e3) (w 0x3f205ac0010169 0x40af40fd8002 0x600080c8828b 0x113c094812d014d))) (q (q (w 0x19dc279823a814f 0x1a02064c0a7000e 0x32433a8b150ffa 0x11bc00380a70cee) (w 0x14bc05c893e814f 0x4bc34384a3095e 0x77c02d40c98922 0x238c004807d013e)) (q (w 0xd4407884890926 0x291c11b81c50946 0x1ee406480f509ee 0x188430f85bf0f4a) (w 0xdc27482ad0c52 0x10dc0808b930eaa 0x1c3a78203000a 0x12bc02d40c9814e))))) (q (q (q (q (w 0x19ea097c10101e2 0x14c050812f017a 0x3d411784910a9e 0x9b40fc832a828f) (w 0x5140d786950ede 0x143c094804d005a 0x3240a3800b08ee 0x2341e0402d814e)) (q (w 0x1d400080ff0286 0x2dcc181805b0132 0x608084371062 0x47c25b82e10abd) (w 0x1dfc21b837d009a 0x3fa026c30500fe 0x12bc02d8099077e 0x40421b8b751242))) (q (q (w 0xbd40b9851280eb 0x1d42568a8908ba 0x10dc1be8139020e 0x1dac03f877f055a) (w 0x13ea03ac0bd060a 0x12a40f2860b05ae 0x1ee43c6894907d6 0x25040fd81ff0c5e)) (q (w 0x1d425b82850656 0xdf421d82ad009a 0x1dfc0a380bd0056 0xc14053876b00fe) (w 0x3a2016c02d0192 0x128c3d280f10912 0xab42748a470c42 0x1a0403f8685009b)))) (q (q (q (w 0x51c016867b000a 0x462016c0c9014e 0x1cc3488a6104e2 0x1f4c31485bf0252) (w 0xab424884e90c42 0x1c236800b0eb2 0x11b409480c080e7 0x13a431087a50fa6)) (q (w 0x1d6401680730eae 0x22039c0070016 0x141404f85270682 0x2e4c51b812f00f6) (w 0x8bc3ab873d0922 0x1d3c0268437000e 0x1c005875900e6 0xfc12a891c8013))) (q (q (w 0x277c3ac803d04e2 0x1c46e875701a6 0x1d54002874f08de 0xf6003802d0012) (w 0x68c0b982f90bd5 0x10c3ac810f055a 0x143a7812913be 0x1d3c04e869108de)) (q (w 0xf439e8007000a 0xb400380090eaa 0x341b781128013 0x4a42a7813b04c6) (w 0x1df42278938801b 0xf600484f3001a 0x16c249809f164d 0x4045c9810d1462)))))) (q (q (q (q (q (w 0x4a401e876d086e 0x30201ec009001a 0x188401fc7d30f4a 0x1144126404389d2) (w 0xf401f85ab1292 0xfc31f82ad0252 0x2a32026c129007a 0x1d634d8073804e)) (q (w 0x275a03dc21d0491 0x39a03fc00b089e 0x83c01d833b0052 0x4a4174810314ca) (w 0x1fc3bf854907f2 0x24279844f009a 0x124c04f80b28077 0x2e4c0868a3100b6))) (q (q (w 0x4a43b584370202 0x10c05a8076809b 0x4a401e803b009a 0x50a01dc00909e6) (w 0x4181803d8162 0x28409740019062 0x1dac3be84910a9e 0x136279846f08ee)) (q (w 0xea03fc4770075 0x38c57e408d88de 0x3b40dc81430c8a 0x11c13882830126) (w 0x11e21b82ad123a 0x67204fc2ad0499 0x162428a814f058e 0x16ac2d787a5007e)))) (q (q (q (w 0x31c0008173013e 0x2dd402b8047022e 0x1d4046876b1726 0x14ac27b807f0ee2) (w 0x13428780d309e6 0x601680090076 0xba423781010ed5 0x403f877f0a92)) (q (w 0x600484f30076 0x10a00ec01d00a5 0x7436984770252 0x4004800b0872) (w 0x7600e86d28077 0xaa40e2807b1571 0x5ec2db862f0b66 0x17ac2e085e70bc2))) (q (q (w 0x13dc15682f9132e 0x682021c48106fa 0x43c02d8029030a 0x2294249810b05e2) (w 0x10dc0808a31023e 0x1d1c03a80430ed6 0xc5c09487fd0ee2 0x401d801d01a6)) (q (w 0x250a014c02d0012 0xddc0198b75095a 0x1dac32f83dd06f6 0x11bc3cb848105ea) (w 0x1d1c1d88075009e 0xce15680d30ee2 0xc7425182a90045 0x139403c855d06c2))))) (q (q (q (q (w 0xdec24683f70166 0x1a5432d83dd07d2 0xbd417d87970902 0x1d0402782bb08b2) (w 0x142a8846f0212 0xab427b80290066 0x401d801d062e 0x3aa00ec02d0012)) (q (w 0x79c07d402394ca 0x15d4407865f0426 0x1dac25b89970bce 0x1dfc1be8145013a) (w 0x1daa014c7fd0e8e 0x463bf846f0022 0x8c08e8b070109 0x752011c401091a))) (q (q (w 0x8f4347811d05c2 0x15c2008a650046 0x1a52019c5510e96 0x20ac23784590046) (w 0x4400285510066 0x401d801d0052 0x1aa000c009005a 0xfc38b400980c6)) (q (w 0x13a43108129001a 0x1c38584f30e2a 0x13cc38a84770002 0x3600080070e16) (w 0x71c008c7fd0e29 0x1c000870b001a 0x1c640058010801b 0x1c000870b001a)))) (q (q (q (w 0x1e139877c8003 0x2e36983d508bd 0xc1a006c0370ea9 0x17c07a80b90302) (w 0x4600081330252 0x4c09b808f1005 0x33c000401d8002 0x8c00e800a8047)) (q (w 0x4b40a140118022 0xa6000812901ca 0xa2016cb15017d 0x4094868101f2) (w 0xa43fe89048067 0x8c016803301f2 0x74014c0010252 0xc42448140803b))) (q (q (w 0x204c31b80c50a32 0x4cc13887470f6a 0xb60008137011e 0x8c01680d31209) (w 0xa60088029003a 0x17c06f80a90285 0x1b92016c001026e 0x1dfc2a488a509b6)) (q (w 0x3e401684b710e6 0x23c094874706fa 0xa40088001026e 0xa43fe801d0046) (w 0x35a00ec4770023 0x25400040298ada 0x2a00ec01d0022 0x172005c6d30082))))))) (q (q (q (q (q (q (w 0x1d1a016c08f04e2 0x8c077874108da 0x28a008c0110002 0x24c068803f011e) (w 0x4403084c30532 0x4009805f017e 0xb43d340118046 0x402f83e50df6)) (q (w 0x1a6a016c22f09ee 0x1a42018cb6310e6 0x80c5ad809d01be 0x17c2768551005a) (w 0x400e80230026 0x2ec34240238022 0x1a7a016c00113be 0xb43f2809d01be))) (q (q (w 0x74008805f13be 0x2bec000c0230002 0x16fc3dc806c8023 0x7615686290c3e) (w 0x85a011c12b0089 0xb94217402d8002 0x1bc2019c7d312f2 0x10d400083170116)) (q (w 0x2c8a016c001005a 0x21b420c85f309a2 0xb405e8680806f 0xfe037865e8077) (w 0x1fcc58f896f12e9 0x13dc1cd8993063a 0x5c16582cd0382 0x17ea020c127055a)))) (q (q (q (w 0x49c35081fd04ae 0x1df4202803f0382 0x5c16682cb0082 0xc5c01b83e7018e) (w 0xab4093895f0ee2 0x43b080f30e2a 0x49c4e4403f8eaa 0xbac52b4045855a)) (q (w 0x11e14082750fe6 0x1362dd85710dfd 0x134166896b008d 0xa43cf87b9008a) (w 0x1a6c5b186c707ce 0x364093895f007e 0x1d54156803b01a6 0xb438a87710ec2))) (q (q (w 0x50a014c001062e 0xa2016c0af016e 0x443a34029819e 0x2a401e40118052) (w 0x449780968053 0x49c156895c8077 0xab401b80010ec6 0xde008803b024e)) (q (w 0xf600080cf0e19 0xfe01e84670e1d 0x440678005006e 0xcc426b8a00806f) (w 0x16cc3dc88af12c2 0x17c400d831d0382 0x264c16585fb0be6 0x1640128b1f10ca))))) (q (q (q (q (w 0x49c156801709ee 0x43ae87630eb6 0x1d9c020876c802f 0xf841f3801708ce) (w 0xec0678317006e 0x33c01f8011000a 0x130200bc011000a 0x17200dc0110002)) (q (w 0xa9413880dd0052 0x17c27b886d0f4e 0x5e00b801a804b 0x6e00080051755) (w 0x4201bc09b11c9 0x237400b800105c6 0x5e11780118022 0x23da01dcb850021))) (q (q (w 0x1d6c38680870026 0x11ac238800107ca 0x106000830e807f 0x18b409580650349) (w 0x1c54020876b0312 0xec008803f0d02 0xfc20d8010807f 0x17c4043876a8083)) (q (w 0x1c5409384190096 0xfc00b80410ee2 0xfe00883e50076 0x6e01f88dd0035) (w 0x1d6c34982f901ed 0x1c3a01bc0370002 0x106000870d145e 0x1040098025006d)))) (q (q (q (w 0x4427b800507ca 0x6e01f801b0076 0x1ee41a481f70481 0x189c3ee861d0c3e) (w 0x13a431087a509ee 0x214c00f402587ca 0x4c162870d0ea6 0x1e344c7861d004a)) (q (w 0x1ee43ee80210692 0x188430f86270f4a 0x441f286f709d2 0x7e000813f09ee) (w 0x6c00f8001137d 0x84012401f802e 0x187c3ce87b9006a 0x49c4df801109d2))) (q (q (w 0x5c00d801f0002 0x1040098416802f 0x1400883e5170a 0x40444017802e) (w 0x17044b381e88037 0x16cc3a682ad07da 0x13a430f87b90c52 0x7e0008011002e)) (q (w 0x1ee42e080030499 0xe15680110f3e 0x7e008801f045d 0x1d4438f88971571) (w 0x5c3a6801106fa 0x2aa454a40218002 0x4411784f706fa 0xcc40bd8902804b)))))) (q (q (q (q (q (w 0x714012821d0042 0xab42db862f0baa 0x1d3c21980030902 0x1d3400f8755000a) (w 0x4400b822f09ee 0x2e7c52340038002 0x62412882a51182 0x4411780fd08ca)) (q (w 0x5c001870b00be 0xa4348401f8002 0x29404780f910e6 0xdf4001870b027a) (w 0x11a400b8011045e 0x7c3aa80050e9e 0xe00080170e9a 0x104458780550d25))) (q (q (w 0x44e540118002 0x7e2798760802f 0x4001873f002e 0x4408d801c8043) (w 0x1d8405e867909d2 0xc010875b000a 0xf4000873f0e46 0x4600087630e7e)) (q (w 0x4600883930035 0x19e200dc9cb0ec1 0x76000873f017a 0xab431485b30cd9) (w 0x13a430f87b9151e 0x25cc03e402189ee 0x1e940e280170042 0xab431485bf0c42)))) (q (q (q (w 0x1ee4547823706a2 0x8627b84e90c3e 0x1cfc001801f0022 0x71413440258002) (w 0x944152880f1296 0x17c27b875d0312 0x1e942ba80170eb6 0x264c30f87b90c42)) (q (w 0x7427486290b7e 0x9438680130022 0x1cfc00f84770002 0x4658a80010006) (w 0x443b087fd0005 0x43e040118002 0x761e78054802f 0x1f0400080bd15f5))) (q (q (w 0x11d4008401f8002 0x2f42798680804b 0x7e001801f0056 0x2600480cd0285) (w 0x652015c4710021 0x1fac4a5804903f2 0x62412882a50026 0x1a4040401380be)) (q (w 0xdec10981350ba2 0xfec277804916de 0x2d8c1738956806b 0x11d400e8035004e) (w 0x13cc208800701a6 0x104400384d50006 0xac00f80110006 0x260638008803b))))) (q (q (q (q (w 0x16ac2d986450065 0x90c18b80030822 0x80402880aa804f 0x16fc2ba899310ca) (w 0x122c28840338246 0x19144e3842f006b 0x258401985dd0c72 0x1c5432f82ad004e)) (q (w 0x11d417380cf0012 0x13dc00f80030822 0x1cc43b88011003a 0x34c03940098056) (w 0x2406787150d36 0x13cc00e802b003e 0xac00882390006 0x760578b708013))) (q (q (w 0x13dc00e82710905 0xac340822f06fa 0xba00ec0090022 0x93432e845508c6) (w 0xe4c01c82ad149e 0x187c3dc86290b66 0x7c01086f0803f 0x7e000800909d2)) (q (w 0x400f80130d5d 0x2f3c4a4401f803a 0x1e7c3dc85c1049a 0x9e02180088043) (w 0x15741b682fb0631 0xae3e3880f01aa 0xc208845f000d 0x213c4c040078726)))) (q (q (q (w 0x834102802f92ea 0x166c15684f70592 0x2194173802a8067 0xc740198b05005e) (w 0x175401a88530b3a 0x16dc317856d0b86 0xfa4013876b0042 0x1044156848107d6)) (q (w 0x1cc43b880110006 0x2400f800709ee 0x8c5b04011803a 0x1c5402f80cb0052) (w 0x34c1be80310022 0x2400e801f000e 0xe00187fd004a 0x6a003c12b03dd))) (q (q (w 0xb2a004c4670002 0x2a008c277054e 0x5e00180170186 0x400184710031) (w 0x1d1c05781708033 0x1a8432f401b8d02 0x23540de85f300ce 0xb9c00d82710132)) (q (w 0x91c3be86810ec2 0x1d1c0fa800d0956 0xc004876b0efe 0x97c016401b8002) (w 0x5402d824f0316 0x19c10981bd01b6 0x1a8420c865f07ba 0x48417388d50be6))))))))) (q (q (q (q (w 0x1df400d869b050a 0x7d4255800d048e 0x1dfc004876b0ec2 0x400186810e8e) (w 0x14448840158032 0x7f42df85750f4a 0x172404885fb0be6 0x49c1b581250d42)) (q (w 0xb3c15585968037 0x4614288670022 0x3ac05680711335 0xecc20682db022a) (w 0x1dac0fa801501a6 0x643bf87470012 0x70c008401d8006 0x13400d8083059e))) (q (q (w 0x7434d8b63050a 0x3412381270efa 0x1dc418b81f50956 0x1dfc004876b0e2a) (w 0x5406980190e8e 0x3845b8400d8006 0x17cc350865f0262 0x1d841d688910fa6)) (q (w 0xdf420883930d02 0x460008019001a 0xe6c4488a090639 0x44441983e3024e) (w 0xe4c005837d024e 0x1dc43b0800d0022 0xc0008019062e 0x24007876a8017)))) (q (q (w 0x6400587550efe 0xc03b400b8006 0x19400380ae801b 0x624128817d05be) (w 0x1e02f8017001a 0x2400380130019 0x4143b540078016 0x2c02f80070efe)) (q (w 0x2dfa003c0030012 0x143b780010006 0x1c4ef8003000e 0x140008bd10007) (w 0x44df8002800b 0x19000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h32 h36 h42 h44 h46 h52 h58 h59 h64 h75 h79 h92 h100 h106 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1196 32),(R u79 Z2418 79),Z3778⟩,⟨Z404,(R u32 Z1514 32),(R u101 (R u85 Z2736 85) 101),Z3937⟩,⟨Z721,Z1808,(R u121 Z3132 121),Z4048⟩,⟨Z967,(R u57 (R u42 Z2074 42) 57),Z3495,Z4167⟩⟩,⟨⟨(R u1 Z45 1),Z1256,Z2472,Z3859⟩,⟨(R u42 Z478 42),(R Z1550 u96 96),Z2804,Z3981⟩,⟨(R u32 Z793 32),(R u101 Z1890 101),(R Z3205 u122 122),Z4086⟩,⟨(R Z1036 u92 92),(R u75 Z2214 75),Z3564,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1340 u92 92) u122 122),Z2560,Z3883⟩,⟨(R u75 Z547 75),(R u79 Z1599 79),(R u120 Z2894 120),Z4004⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R u120 Z3292 120),Z4126⟩,⟨(R u21 Z1078 21),(R u101 Z2322 101),Z3620,(R u21 Z1078 21)⟩⟩,⟨⟨Z178,(R u85 Z1481 85),(R (R Z2645 u116 116) u123 123),Z3916⟩,⟨(R u75 Z595 75),Z1712,(R u121 Z2943 121),Z4027⟩,⟨Z922,Z2009,Z3331,Z4145⟩,⟨(R u21 Z1130 21),Z2385,Z3718,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1215 120),Z2425,Z3817⟩,⟨(R u65 Z441 65),Z1519,Z2753,Z3943⟩,⟨(R u79 (R u75 Z756 75) 79),(R u52 (R u36 Z1821 36) 52),(R u121 Z3144 121),Z4055⟩,⟨Z971,(R Z2112 u106 106),Z3512,Z971⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1274 121),Z2483,Z3864⟩,⟨Z491,(R u32 Z1557 32),(R Z2829 u56 56),Z3985⟩,⟨(R u32 Z797 32),(R u101 Z1895 101),(R Z3210 u122 122),Z4090⟩,⟨(R (R Z1041 u92 92) u116 116),Z2259,Z3572,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z141,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R Z2591 u116 116) u122 122),Z3896⟩,⟨(R u75 Z554 75),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 (R Z2908 u116 116) 120),Z4012⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),(R u120 Z3298 120),Z4131⟩,⟨(R u21 Z1083 21),Z2365,Z3663,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1488 85),(R u52 Z2651 52),Z3921⟩,⟨(R (R Z639 u5 5) u15 15),(R u42 (R u36 Z1727 36) 42),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4032⟩,⟨Z926,Z2026,Z3341,Z4149⟩,⟨(R u21 Z1142 21),Z2394,Z3735,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1224 120),Z2435,Z3825⟩,⟨Z460,Z1536,(R u120 Z2790 120),Z3952⟩,⟨(R u79 (R u75 Z763 75) 79),(R u52 (R u36 Z1830 36) 52),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4059⟩,⟨Z983,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3522,Z983⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1311 u28 28) u58 58),Z2487,Z3874⟩,⟨Z502,Z1566,(R u120 Z2840 120),Z3992⟩,⟨(R u79 Z808 79),Z1905,(R (R Z3234 u59 59) u64 64),Z4097⟩,⟨(R u85 Z1061 85),(R (R Z2273 u100 100) u106 106),Z3578,(R u85 Z1061 85)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1389 u92 92) u123 123),(R u52 Z2601 52),Z3902⟩,⟨(R u75 Z558 75),(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),Z4016⟩,⟨Z894,(R u37 Z1972 37),(R u120 Z3307 120),Z4135⟩,⟨(R u85 Z1106 85),Z2375,Z3670,(R u85 Z1106 85)⟩⟩,⟨⟨Z290,Z1500,(R u52 (R u36 Z2661 36) 52),Z3926⟩,⟨(R u79 Z648 79),(R (R Z1760 u100 100) u106 106),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4037⟩,⟨Z932,Z2046,Z3434,Z4156⟩,⟨(R u85 Z1159 85),(R Z2408 u15 15),Z3758,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1239 57),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3840⟩,⟨(R u42 Z472 42),Z1546,(R u120 Z2794 120),Z3956⟩,⟨Z788,(R (R u36 Z1840 36) u44 44),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4064⟩,⟨(R u52 Z996 52),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3547,(R u52 Z996 52)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1336 u92 92) u122 122),Z2537,Z3879⟩,⟨(R u79 (R u75 Z543 75) 79),(R u79 Z1595 79),Z2850,Z4000⟩,⟨Z816,(R u37 Z1915 37),(R Z3260 u123 123),Z4101⟩,⟨(R u85 Z1068 85),(R u101 Z2304 101),Z3615,(R u85 Z1068 85)⟩⟩,⟨⟨Z162,(R u21 Z1456 21),Z2639,Z3910⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4021⟩,⟨Z901,(R u101 Z1995 101),Z3322,Z4140⟩,⟨(R u85 Z1111 85),(R Z2380 u106 106),Z3710,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1507,(R u37 (R u21 Z2710 21) 37),Z3932⟩,⟨Z713,(R u36 Z1773 36),(R u57 Z3111 57),Z4043⟩,⟨Z945,(R u120 Z2053 120),Z3447,Z4160⟩,⟨Z1182,Z2414,Z3763,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1199 32),Z2420,Z3810⟩,⟨Z405,(R u32 Z1515 32),(R u101 (R u85 Z2742 85) 101),Z3938⟩,⟨Z722,Z1811,(R u121 Z3137 121),Z4049⟩,⟨Z968,(R u57 Z2076 57),Z3498,Z968⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1265 121),Z2474,Z3860⟩,⟨(R u42 Z479 42),(R Z1552 u96 96),Z2806,Z3982⟩,⟨(R u32 Z794 32),(R u101 Z1891 101),(R Z3206 u122 122),Z4087⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z2217 u123 123),Z3566,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1341,(R Z2566 u58 58),Z3885⟩,⟨(R u75 Z548 75),(R Z1601 u96 96),(R u120 Z2900 120),Z4006⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),Z3293,Z4127⟩,⟨(R u21 Z1079 21),Z2325,Z3652,(R u21 Z1079 21)⟩⟩,⟨⟨Z179,(R u85 Z1482 85),(R Z2646 u123 123),Z3917⟩,⟨(R u75 Z598 75),(R u42 (R u36 Z1723 36) 42),(R u121 Z2944 121),Z4028⟩,⟨Z923,Z2011,Z3333,Z4146⟩,⟨(R u21 Z1131 21),Z2387,Z3719,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1218 120),(R u79 Z2426 79),Z3820⟩,⟨(R u75 (R u65 Z447 65) 75),Z1525,Z2770,Z3944⟩,⟨(R u79 (R u75 Z757 75) 79),(R u36 Z1822 36),(R u121 Z3150 121),Z4056⟩,⟨Z972,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3517,Z972⟩⟩,⟨⟨(R u65 Z67 65),Z1282,Z2484,Z3866⟩,⟨Z496,(R u32 Z1558 32),(R u120 Z2837 120),Z3986⟩,⟨(R u79 Z804 79),(R u101 Z1896 101),Z3211,Z4091⟩,⟨(R u21 Z1046 21),Z2268,Z3574,(R u21 Z1046 21)⟩⟩,⟨⟨Z149,(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2592 u122 122),Z3899⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u120 Z2909 120),Z4013⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,(R u120 Z3301 120),Z4132⟩,⟨(R u21 Z1085 21),Z2369,Z3665,(R u21 Z1085 21)⟩⟩,⟨⟨Z284,(R u85 Z1490 85),(R u52 (R u36 Z2655 36) 52),Z3922⟩,⟨(R (R Z644 u5 5) u15 15),(R u42 Z1729 42),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4033⟩,⟨Z927,(R u36 Z2029 36),Z3352,Z4151⟩,⟨(R u21 Z1144 21),Z2399,Z3752,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1227 120),Z2444,Z3830⟩,⟨(R u42 Z463 42),Z1543,(R u120 Z2791 120),Z3953⟩,⟨(R u79 Z764 79),(R u36 Z1831 36),(R (R Z3180 u58 58) u64 64),Z4060⟩,⟨Z988,Z2170,Z3524,Z988⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3875⟩,⟨(R u79 (R u75 Z539 75) 79),Z1571,(R u120 Z2841 120),Z3997⟩,⟨(R u79 Z810 79),(R u37 Z1906 37),(R (R Z3236 u59 59) u64 64),Z4098⟩,⟨(R u85 Z1062 85),(R (R Z2275 u100 100) u106 106),Z3579,(R u85 Z1062 85)⟩⟩,⟨⟨Z158,Z1447,Z2606,Z3905⟩,⟨Z565,(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),Z4017⟩,⟨Z897,(R u101 Z1985 101),(R Z3313 u96 96),Z4136⟩,⟨(R u85 Z1107 85),(R Z2376 u106 106),Z3689,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1501 32),(R u52 Z2662 52),Z3927⟩,⟨Z671,(R (R Z1762 u100 100) u106 106),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4040⟩,⟨Z936,(R u120 Z2047 120),Z3437,Z4157⟩,⟨(R u85 Z1166 85),Z2409,Z3759,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1242 57),(R (R Z2460 u44 44) u64 64),Z3841⟩,⟨Z473,(R Z1547 u96 96),(R u120 Z2795 120),Z3958⟩,⟨(R u32 Z789 32),(R u37 Z1873 37),Z3194,Z4083⟩,⟨(R u52 Z1005 52),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3550,(R u52 Z1005 52)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1337 u92 92) u122 122),Z2541,Z3880⟩,⟨(R u79 (R u75 Z544 75) 79),(R u79 Z1596 79),(R u120 Z2887 120),Z4001⟩,⟨Z818,(R u101 Z1932 101),(R Z3262 u123 123),Z4102⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2310 101),Z3616,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z172,(R u21 Z1458 21),(R (R Z2641 u116 116) u123 123),Z3911⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z4024⟩,⟨Z906,(R u101 Z1996 101),Z3325,Z4141⟩,⟨(R u85 Z1112 85),(R Z2381 u106 106),Z3713,(R u85 Z1112 85)⟩⟩,⟨⟨Z400,(R u32 Z1511 32),(R u37 (R u21 Z2716 21) 37),Z3933⟩,⟨Z718,(R u36 Z1774 36),(R u57 Z3112 57),Z4044⟩,⟨Z954,(R u120 Z2057 120),Z3458,Z4161⟩,⟨(R u32 Z1187 32),(R u79 Z2415 79),Z3764,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1205 u56 56),(R u79 Z2421 79),Z3813⟩,⟨(R u1 Z411 1),(R u32 Z1516 32),(R u101 (R u85 Z2745 85) 101),Z3939⟩,⟨Z723,(R Z1813 u100 100),(R u121 Z3138 121),Z4051⟩,⟨Z969,(R u121 Z2102 121),Z3500,Z969⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1268 121),Z2475,Z3861⟩,⟨Z486,Z1553,Z2823,Z3983⟩,⟨Z795,(R u101 Z1892 101),(R Z3207 u122 122),Z4088⟩,⟨(R (R Z1039 u92 92) u116 116),Z2255,Z3569,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1352,(R (R Z2588 u116 116) u122 122),Z3886⟩,⟨(R u79 (R u75 Z550 75) 79),(R u32 Z1609 32),(R u120 (R Z2906 u116 116) 120),Z4008⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),(R u120 Z3295 120),Z4128⟩,⟨(R u21 Z1080 21),Z2358,Z3653,(R u21 Z1080 21)⟩⟩,⟨⟨Z181,(R u85 Z1484 85),(R u52 Z2649 52),Z3918⟩,⟨(R u75 Z600 75),(R u36 Z1724 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4029⟩,⟨Z924,(R u36 Z2016 36),Z3337,Z4147⟩,⟨(R u21 Z1133 21),Z2388,Z3722,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,(R u79 Z2427 79),Z3823⟩,⟨(R u65 Z450 65),Z1532,Z2771,Z3945⟩,⟨(R u79 (R u75 Z761 75) 79),(R u52 (R u36 Z1824 36) 52),Z3155,Z4057⟩,⟨Z980,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3519,Z980⟩⟩,⟨⟨(R u65 Z68 65),Z1288,Z2485,Z3868⟩,⟨Z497,(R u32 Z1560 32),(R u120 Z2838 120),Z3989⟩,⟨(R u79 Z805 79),(R u101 Z1898 101),(R (R Z3232 u59 59) u64 64),Z4092⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2270 u100 100) u106 106),Z3575,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1366 u11 11) u28 28) u59 59),(R (R Z2593 u116 116) u122 122),Z3900⟩,⟨(R u79 (R u75 Z556 75) 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u120 (R Z2910 u116 116) 120),Z4014⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),Z3302,Z4133⟩,⟨(R u85 Z1103 85),Z2370,Z3666,(R u85 Z1103 85)⟩⟩,⟨⟨Z287,(R u85 Z1493 85),(R u52 Z2656 52),Z3923⟩,⟨(R u79 Z645 79),(R u42 Z1732 42),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4034⟩,⟨Z929,(R Z2035 u56 56),Z3432,Z4152⟩,⟨(R u85 Z1156 85),(R Z2404 u15 15),Z3756,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z1229 u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3833⟩,⟨(R u42 Z469 42),Z1544,(R u120 Z2792 120),Z3954⟩,⟨(R u79 Z774 79),(R u52 (R u36 Z1834 36) 52),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4062⟩,⟨Z989,(R (R Z2191 u44 44) u59 59),Z3525,Z989⟩⟩,⟨⟨Z87,(R (R Z1314 u28 28) u58 58),Z2511,Z3876⟩,⟨(R u75 Z541 75),(R u79 Z1591 79),(R u120 Z2842 120),Z3998⟩,⟨(R u79 Z812 79),(R u37 Z1908 37),(R Z3258 u123 123),Z4099⟩,⟨(R u85 Z1064 85),Z2276,Z3602,(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1449 21),Z2613,Z3908⟩,⟨Z576,(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z4018⟩,⟨Z898,(R u101 Z1986 101),Z3319,Z4138⟩,⟨(R u85 Z1108 85),(R Z2377 u106 106),Z3707,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1503 32),(R u52 (R u36 Z2663 36) 52),Z3930⟩,⟨(R Z694 u46 46),Z1765,Z3105,Z4041⟩,⟨Z941,(R u120 Z2051 120),Z3439,Z4158⟩,⟨(R u85 Z1168 85),Z2411,Z3760,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1248 57),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3854⟩,⟨(R u42 Z474 42),(R Z1548 u96 96),Z2796,Z3959⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z3200,Z4084⟩,⟨(R Z1010 u28 28),Z2201,Z3557,(R Z1010 u28 28)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z1338 u92 92) u122 122),(R u52 Z2542 52),Z3881⟩,⟨(R u79 (R u75 Z545 75) 79),Z1597,(R u120 Z2889 120),Z4002⟩,⟨Z830,(R u101 Z1933 101),(R Z3263 u123 123),Z4124⟩,⟨Z1076,(R u101 Z2311 101),Z3618,Z1076⟩⟩,⟨⟨Z173,(R u21 Z1461 21),(R (R Z2642 u116 116) u123 123),Z3913⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),Z4025⟩,⟨Z920,(R u101 Z1997 101),Z3327,Z4142⟩,⟨Z1128,Z2382,Z3715,Z1128⟩⟩,⟨⟨Z401,(R u32 Z1512 32),(R u37 (R u21 Z2719 21) 37),Z3934⟩,⟨Z719,Z1782,(R u57 Z3117 57),Z4045⟩,⟨Z956,(R u57 (R u42 Z2067 42) 57),Z3488,Z4165⟩,⟨(R u32 Z1190 32),Z2416,Z3767,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1214,(R u79 Z2424 79),Z3816⟩,⟨(R u75 (R u65 Z434 65) 75),Z1518,(R u101 (R u85 Z2746 85) 101),Z3941⟩,⟨(R u79 (R u75 Z751 75) 79),(R Z1814 u100 100),(R u121 Z3143 121),Z4052⟩,⟨Z970,(R u121 Z2109 121),Z3501,Z970⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),Z2482,Z3863⟩,⟨Z488,(R u32 Z1554 32),Z2824,Z3984⟩,⟨(R u32 Z796 32),(R u101 Z1894 101),(R Z3209 u122 122),Z4089⟩,⟨(R (R Z1040 u92 92) u116 116),Z2256,Z3570,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u28 28) u59 59),(R (R Z2589 u116 116) u122 122),Z3895⟩,⟨(R u79 (R u75 Z551 75) 79),(R u32 Z1620 32),(R u120 (R Z2907 u116 116) 120),Z4011⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),Z3296,Z4130⟩,⟨(R u21 Z1081 21),Z2359,Z3661,(R u21 Z1081 21)⟩⟩,⟨⟨Z184,(R u85 Z1487 85),(R u52 (R u36 Z2650 36) 52),Z3920⟩,⟨(R Z617 u92 92),(R u42 (R u36 Z1726 36) 42),Z3052,Z4031⟩,⟨Z925,(R u36 Z2022 36),Z3339,Z4148⟩,⟨(R u21 Z1140 21),Z2390,Z3724,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1221 120),(R u79 Z2428 79),Z3824⟩,⟨Z459,Z1533,(R Z2776 u56 56),Z3951⟩,⟨(R u79 (R u75 Z762 75) 79),(R u36 Z1825 36),Z3158,Z4058⟩,⟨Z982,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3521,Z982⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),Z2486,Z3873⟩,⟨Z499,(R u32 Z1562 32),(R u120 Z2839 120),Z3990⟩,⟨(R u79 Z807 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3233 u59 59) u64 64),Z4094⟩,⟨(R u85 Z1060 85),(R (R Z2271 u100 100) u106 106),Z3577,(R u85 Z1060 85)⟩⟩,⟨⟨Z155,(R u75 Z1384 75),Z2594,Z3901⟩,⟨(R u79 (R u75 Z557 75) 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u120 (R Z2911 u116 116) 120),Z4015⟩,⟨Z883,(R u37 Z1961 37),(R u120 Z3304 120),Z4134⟩,⟨(R u85 Z1104 85),Z2371,Z3668,(R u85 Z1104 85)⟩⟩,⟨⟨Z288,Z1496,(R u52 (R u36 Z2657 36) 52),Z3924⟩,⟨(R u79 Z647 79),Z1757,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4036⟩,⟨Z930,(R u120 Z2045 120),Z3433,Z4153⟩,⟨(R u85 Z1157 85),(R Z2406 u15 15),Z3757,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1235,(R (R Z2457 u44 44) u46 46),Z3835⟩,⟨Z471,Z1545,(R u120 Z2793 120),Z3955⟩,⟨Z777,(R u52 (R u36 Z1837 36) 52),(R (R Z3183 u46 46) u58 58),Z4063⟩,⟨Z990,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3545,Z990⟩⟩,⟨⟨Z88,Z1319,(R u121 Z2516 121),Z3878⟩,⟨(R u75 Z542 75),Z1592,Z2849,Z3999⟩,⟨Z814,(R u37 Z1911 37),(R Z3259 u123 123),Z4100⟩,⟨(R u85 Z1066 85),(R Z2299 u46 46),Z3614,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1452 21),Z2636,Z3909⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),Z4020⟩,⟨Z900,(R u101 Z1987 101),Z3321,Z4139⟩,⟨(R u85 Z1109 85),(R Z2378 u106 106),Z3708,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1504 32),(R u52 (R u36 Z2667 36) 52),Z3931⟩,⟨(R Z697 u46 46),(R u36 Z1770 36),(R u57 Z3106 57),Z4042⟩,⟨Z944,Z2052,Z3446,Z4159⟩,⟨(R u85 Z1170 85),(R u79 Z2412 79),Z3762,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1251 57),Z2462,Z3858⟩,⟨(R u42 Z475 42),(R Z1549 u96 96),Z2797,Z3960⟩,⟨(R u32 Z791 32),(R u101 Z1889 101),Z3204,Z4085⟩,⟨Z1016,(R u75 Z2205 75),Z3563,Z1016⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),(R u52 Z2545 52),Z3882⟩,⟨(R u75 Z546 75),(R u79 Z1598 79),(R u120 Z2893 120),Z4003⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z3291,Z4125⟩,⟨(R u21 Z1077 21),(R u101 Z2320 101),Z3619,(R u21 Z1077 21)⟩⟩,⟨⟨Z175,(R u85 Z1475 85),(R (R Z2644 u116 116) u123 123),Z3915⟩,⟨(R u75 Z592 75),(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),Z4026⟩,⟨Z921,(R u101 Z1998 101),Z3328,Z4143⟩,⟨Z1129,Z2383,Z3716,Z1129⟩⟩,⟨⟨Z403,(R u32 Z1513 32),(R u37 (R u21 Z2720 21) 37),Z3935⟩,⟨Z720,Z1785,(R u57 Z3118 57),Z4047⟩,⟨Z959,(R u57 (R u42 Z2070 42) 57),Z3491,Z4166⟩,⟨(R u32 Z1193 32),(R u79 Z2417 79),Z3774,(R u32 Z1193 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
