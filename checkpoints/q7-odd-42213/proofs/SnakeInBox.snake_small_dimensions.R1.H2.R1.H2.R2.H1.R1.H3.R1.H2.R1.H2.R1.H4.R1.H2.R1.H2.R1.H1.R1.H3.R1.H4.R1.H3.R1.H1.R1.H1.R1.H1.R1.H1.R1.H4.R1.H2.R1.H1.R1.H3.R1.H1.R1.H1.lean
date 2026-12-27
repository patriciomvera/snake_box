import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (lf 57349) (lf 103366241173668) (lf 69825364418639) (lf 3195211)) (node (lf 14161240211) (lf 175926021685280) (lf 1071984270166999206) (lf 3539325)) (node (lf 999903581619536014) (lf 1695939) (lf 1666398938913718322) (lf 123156577386536)) (node (lf 1433773) (lf 121510330785989) (lf 141304291885280) (lf 16644751446))) (node (node (lf 4630814725) (lf 12416622761) (lf 17114587351) (lf 3539287)) (node (lf 1499287) (lf 11953868503918561476612) (lf 1117020816129425576) (lf 123154966773776)) (node (lf 303139) (lf 15906513101) (lf 8389615707) (lf 12080472116)) (node (lf 15906218149) (lf 104576584825608357357961242) (lf 3178761) (lf 15435915366))) (node (node (lf 13355901063) (lf 68723570860061) (lf 1013431976714698912) (lf 3457381)) (node (lf 12349341846) (lf 56630687883271) (lf 110016824868412175078228012) (lf 15771861020)) (node (lf 99517145063557) (lf 16040714439) (lf 1711436585126035516) (lf 17047142526)) (node (lf 3288719401) (lf 68725987057741) (lf 3457321) (lf 3288719401))) (node (node (lf 9887797121270329483268) (lf 1135011022429913260) (lf 1062977070778040516) (lf 3482023)) (node (lf 121508719730829) (lf 15637995657) (lf 140203773452463) (lf 15301640227)) (node (lf 6715398561535624495238) (lf 1728595) (lf 1720444884026638398) (lf 17046683715)) (node (lf 12148170899) (lf 139103322218701) (lf 3375425) (lf 12148170899)))) (node (node (node (lf 1597573) (lf 100617327796375) (lf 15101321435) (lf 3342667)) (node (lf 46732801122323) (lf 1597507) (lf 57731273498665) (lf 3441023)) (node (lf 53328528777233) (lf 1925339) (lf 1859795) (lf 15771959336)) (node (lf 1925307) (lf 14765695172) (lf 3187075) (lf 126458870415456))) (node (node (lf 13221798021) (lf 4228341787) (lf 53332690051153) (lf 3293533)) (node (lf 12282159251) (lf 13758931077) (lf 876643) (lf 16644177936)) (node (lf 1368227) (lf 15906480269) (lf 114248139091603012690067514) (lf 139650057355316)) (node (lf 1433647) (lf 14967070875) (lf 3293453) (lf 139653412798566))) (node (node (lf 1188959098322862084) (lf 8389107757) (lf 1859683) (lf 3424615)) (node (lf 1270046982634954770) (lf 15503843527) (lf 139104127393965) (lf 11274616867)) (node (lf 6641602578041397330052) (lf 8781650092566125265038) (lf 141304224522429) (lf 14362894422)) (node (lf 26941055115281) (lf 51132995575837) (lf 3244331) (lf 26941055115281))) (node (node (lf 9731956871) (lf 1432213954964701230) (lf 1062977070777794724) (lf 3391859)) (node (lf 8117414157133615939724) (lf 114362498449544) (lf 7315529777) (lf 2031651)) (node (lf 26940786663461) (lf 14430150867) (lf 141304358756543) (lf 125358553464916)) (node (lf 1482805) (lf 121510330736797) (lf 3506497) (lf 1482805)))) (node (node (node (lf 1335443) (lf 855785096552431766) (lf 140202833862863) (lf 3473749)) (node (lf 46732801122309) (lf 811075) (lf 15638257893) (lf 85771570872336)) (node (lf 10805813393) (lf 6241787981) (lf 141303956185273) (lf 12215287860)) (node (lf 3020201997) (lf 1540278906820018198) (lf 3293443) (lf 138553498501216))) (node (node (lf 4764803079) (lf 16845873339) (lf 1585320401457348640) (lf 3408225)) (node (lf 14429905047) (lf 125908377247941) (lf 1925347) (lf 12215091228)) (node (lf 29140078370853) (lf 7449747535) (lf 17114816731) (lf 14362787926)) (node (lf 12819243183) (lf 53332555817045) (lf 3293467) (lf 16913358972))) (node (node (lf 1122439) (lf 103916399665309) (lf 1876069) (lf 3178861)) (node (lf 14698111123) (lf 15503777927) (lf 8523735143) (lf 1490979)) (node (lf 1368103) (lf 6510223377) (lf 1153060609606779068) (lf 15302418532)) (node (lf 3288670225) (lf 139103322218715) (lf 3391797) (lf 3288670225))) (node (node (lf 927837190414786694) (lf 12819292335) (lf 13208364209916567371814) (lf 3219847)) (node (lf 14966595735) (lf 127557309071496) (lf 1657385142991847472) (lf 17046683683)) (node (lf 10920940892388331929608) (lf 14430134419) (lf 1153061709118423230) (lf 16644735060)) (node (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3227973) (lf 1387137825643986964)))) (node (node (node (lf 2483134469) (lf 136901614297269) (lf 14967070935) (lf 3408215)) (node (lf 1237139) (lf 1859779) (lf 16712016101) (lf 12214992912)) (node (lf 15100813457) (lf 5167947789) (lf 16712007864) (lf 117659824472116)) (node (lf 12685025453) (lf 118211594469526) (lf 3449251) (lf 15772450916))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 141302345490593) (lf 3539297)) (node (lf 12416376969) (lf 8412670172895966150788) (lf 7315693645) (lf 123155772080156)) (node (lf 55528894341157) (lf 14966989007) (lf 68727732019261) (lf 1491051)) (node (lf 16040452263) (lf 68725718605853) (lf 3309863) (lf 17047683198))) (node (node (lf 1122437) (lf 139100905971885) (lf 13134550210374361710628) (lf 3375473)) (node (lf 85837127663781805736230924) (lf 14027382981) (lf 8523735087) (lf 14228414548)) (node (lf 100617059377319) (lf 14027432081) (lf 69826438225983) (lf 2031683)) (node (lf 3959857203) (lf 139103053766813) (lf 3522869) (lf 3959857203))) (node (node (lf 7674638256168252833928) (lf 1144019321196298414) (lf 128108608413863) (lf 3416479)) (node (lf 14966841499) (lf 1695949) (lf 1007667) (lf 11274838056)) (node (lf 8560118009301034123400) (lf 1531274456545771588) (lf 141304359002337) (lf 125358687682646)) (node (lf 103916265447589) (lf 53332690001999) (lf 3227975) (lf 103916265447589))))) (node (node (node (node (lf 9518817198302440767492) (lf 103366442524836) (lf 12913288357382577635406) (lf 3244363)) (node (lf 945853788618670227) (lf 1441185969645944864) (lf 1044962122311188646) (lf 3359103)) (node (lf 999903581216882830) (lf 1794255) (lf 2056419) (lf 125355600674856)) (node (lf 1532077) (lf 120960574963908) (lf 141304291852512) (lf 138552827412566))) (node (node (lf 11074084997) (lf 16711622837) (lf 17114587343) (lf 3391835)) (node (lf 1761431) (lf 11953940561512599404548) (lf 1925227) (lf 125353990062096)) (node (lf 319523) (lf 14832738501) (lf 8389615675) (lf 15772057652)) (node (lf 12684992653) (lf 14967087323) (lf 3211529) (lf 15772467302))) (node (node (lf 13356032135) (lf 4094074925) (lf 1153045214564941984) (lf 3539301)) (node (lf 12349259912) (lf 12027664488512300269574) (lf 139104127590605) (lf 16644276252)) (node (lf 125906229502117) (lf 13893165199) (lf 141304224768221) (lf 14227767363)) (node (lf 26941189333009) (lf 53332555702301) (lf 3522857) (lf 26941189333009))) (node (node (lf 86321394720901) (lf 1564735) (lf 1062977070778040484) (lf 3506545)) (node (lf 846764701413228684) (lf 15637979273) (lf 131407143362735) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 5839167571) (lf 14093884496544365527102) (lf 17047249022)) (node (lf 12550856883) (lf 123709890863261) (lf 3408193) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 855785096552530086) (lf 123710025162959) (lf 3375445)) (node (lf 29139004465157) (lf 565315) (lf 7047274537) (lf 3473791)) (node (lf 6509830173) (lf 1053962173398220994) (lf 1859763) (lf 16644374568)) (node (lf 1053944579064430754) (lf 1761367) (lf 3195139) (lf 15033262176))) (node (node (lf 882795696314450053) (lf 8254873627) (lf 53332689952801) (lf 3211615)) (node (lf 14429642899) (lf 15369674949) (lf 1007723) (lf 10469269532)) (node (lf 1466531) (lf 8707854109071898083468) (lf 17114833147) (lf 1491011)) (node (lf 3288719399) (lf 14698569883) (lf 3326221) (lf 2031723))) (node (node (lf 9731907719) (lf 8389107741) (lf 6913040483) (lf 3457383)) (node (lf 10537361555) (lf 13893165191) (lf 1067481769849749676) (lf 11275624488)) (node (lf 8412526040113757855906) (lf 1712209) (lf 139104127525053) (lf 15033172035)) (node (lf 401453) (lf 68725718556701) (lf 3309867) (lf 401453))) (node (node (lf 11745239183) (lf 12819325111) (lf 1892455) (lf 3252619)) (node (lf 990895282853224588) (lf 1044949476048404616) (lf 1657385143260479568) (lf 2031779)) (node (lf 10920688686960707141640) (lf 14698586323) (lf 140203773386943) (lf 126458065109076)) (node (lf 33538661720085) (lf 139103053717661) (lf 3522881) (lf 33538661720085)))) (node (node (node (lf 1597587) (lf 855784546461073558) (lf 15101321423) (lf 3490133)) (node (lf 10182981046450943836164) (lf 1614019) (lf 16712016103) (lf 9663963152)) (node (lf 15100813469) (lf 7315529805) (lf 17181909224) (lf 12080144436)) (node (lf 7315234853) (lf 1540282755446259734) (lf 3326211) (lf 139653010145376))) (node (node (lf 2617434119) (lf 12819325083) (lf 12986944728738600452128) (lf 3473761)) (node (lf 118209782145159) (lf 117111747289221) (lf 2056427) (lf 10469531676)) (node (lf 55528357437477) (lf 7449731143) (lf 17114816699) (lf 15033876576)) (node (lf 11879702671) (lf 53332555816989) (lf 3490077) (lf 17046683755))) (node (node (lf 9731907717) (lf 139100906021045) (lf 59930162274341) (lf 3309933)) (node (lf 981886983818403986) (lf 127008023109831) (lf 7449927759) (lf 1491107)) (node (lf 56628003282983) (lf 15101206735) (lf 1139548160517701820) (lf 15435874371)) (node (lf 401425) (lf 123709890977949) (lf 3424565) (lf 401425))) (node (node (lf 6493974569610265067656) (lf 140200551833775) (lf 13208337187768711561254) (lf 3309947)) (node (lf 14966841505) (lf 647245) (lf 1657384043480219696) (lf 17046986878)) (node (lf 10920940892388331913224) (lf 8043744303020015894674) (lf 1153061708313116862) (lf 138552693194836)) (node (lf 11363464594523139899412) (lf 1826911) (lf 3293509) (lf 11363464594523139899412)))) (node (node (node (lf 4630618117) (lf 12416639145) (lf 17114587355) (lf 3424599)) (node (lf 12282159251) (lf 1613893) (lf 136904835899561) (lf 9664225296)) (node (lf 10805813393) (lf 7315628109) (lf 140754200363192) (lf 123157382692916)) (node (lf 15906250925) (lf 122060220711062) (lf 3514795) (lf 16644866148))) (node (node (lf 11208302727) (lf 1548349) (lf 141302345474257) (lf 3375461)) (node (lf 12416458889) (lf 1630279) (lf 7315693613) (lf 125354795368476)) (node (lf 55528894275589) (lf 16040730831) (lf 1711436586065690716) (lf 1925302)) (node (lf 12819226767) (lf 53332555767885) (lf 3375401) (lf 139654889193596))) (node (node (lf 11342585993) (lf 139100905971869) (lf 13134568226422339960868) (lf 3408241)) (node (lf 103914386186381) (lf 15637995717) (lf 69826438291535) (lf 14362632278)) (node (lf 100616656707719) (lf 123709085556881) (lf 1720444884832075870) (lf 2031811)) (node (lf 3557187603) (lf 123709890928845) (lf 3211583) (lf 3557187603))) (node (node (lf 1543675923) (lf 4228358193) (lf 127008828350631) (lf 3441021)) (node (lf 855771900466610318) (lf 1679555) (lf 811091) (lf 13087604776)) (node (lf 8560118009301034107016) (lf 1531274456545771540) (lf 141304358969569) (lf 126458199326806)) (node (lf 846777897163571364) (lf 69825498701911) (lf 3293511) (lf 846777897163571364))))) (node (node (node (node (lf 1106053) (lf 101717107957927) (lf 123710025195735) (lf 3260747)) (node (lf 29139004465171) (lf 175926021586976) (lf 1908841) (lf 3383707)) (node (lf 1318945) (lf 1925327) (lf 2056403) (lf 126455112319016)) (node (lf 1532079) (lf 14765695186) (lf 141304157634784) (lf 139652339056726))) (node (node (lf 13221568645) (lf 16711622825) (lf 9371954918371161194702) (lf 3195229)) (node (lf 12282159239) (lf 14295867589) (lf 893035) (lf 126453501706256)) (node (lf 417827) (lf 15906480325) (lf 8523833435) (lf 16644472884)) (node (lf 15906349229) (lf 14832853203) (lf 3293449) (lf 16644882534))) (node (node (lf 7305658333200028598407) (lf 4094074909) (lf 1153045214564843680) (lf 3359079)) (node (lf 101165808402568) (lf 12027736546106338197510) (lf 139104127590573) (lf 138548935098396)) (node (lf 125905692565637) (lf 16040845519) (lf 141304224653533) (lf 14228676692)) (node (lf 3288719401) (lf 68725987057693) (lf 3162411) (lf 3288719401))) (node (node (lf 112710479126669) (lf 8523341883) (lf 1044961022799544484) (lf 3539313)) (node (lf 990879889489084556) (lf 15638077577) (lf 1076488969238724782) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 6107603027) (lf 141304358985967) (lf 117661971955796)) (node (lf 12282388627) (lf 139103322218653) (lf 3440961) (lf 12282388627)))) (node (node (node (lf 1335431) (lf 855785096552530070) (lf 140202833862871) (lf 3391829)) (node (lf 46731190509573) (lf 581699) (lf 7047258153) (lf 3506559)) (node (lf 6509830161) (lf 1679437) (lf 1728691) (lf 138549740404776)) (node (lf 1417261) (lf 1540282755446358086) (lf 3227907) (lf 15772418144))) (node (node (lf 1543577607) (lf 12819341499) (lf 53332555735073) (lf 3318163)) (node (lf 118209782145171) (lf 14295801989) (lf 1941739) (lf 92369446043676)) (node (lf 1859747) (lf 5436465223) (lf 16980599003) (lf 1597622)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 3178773) (lf 2031851))) (node (node (lf 9731907719) (lf 33538661785629) (lf 15504023779) (lf 3506535)) (node (lf 12550643867) (lf 15503909063) (lf 1135037413930401964) (lf 12080021539)) (node (lf 8412490009117514285188) (lf 6510223439) (lf 1153060609606910172) (lf 15033983072)) (node (lf 3288670225) (lf 105181121531399715726917660) (lf 3326251) (lf 3288670225))) (node (node (lf 13892722831) (lf 140200551866551) (lf 61029808136231) (lf 3449251)) (node (lf 10805797015) (lf 127556637982856) (lf 1657385143260479536) (lf 16912449571)) (node (lf 10920940892388331929636) (lf 14295916691) (lf 1153061709118554334) (lf 14227955796)) (node (lf 1387141674136125476) (lf 139103053652125) (lf 3547567) (lf 1387141674136125476)))) (node (node (node (lf 873787397950718084) (lf 101717107974313) (lf 17114603743) (lf 3539285)) (node (lf 1237015) (lf 1630403) (lf 136904835915945) (lf 92368640737296)) (node (lf 1319057) (lf 6241755205) (lf 140754200363192) (lf 13087703092)) (node (lf 7315365933) (lf 122060220809414) (lf 3350935) (lf 126459138850916))) (node (node (lf 4764917767) (lf 12550824091) (lf 1585320401457250336) (lf 3490145)) (node (lf 10805764233) (lf 125907840311429) (lf 1941613) (lf 116558702215196)) (node (lf 29139809902597) (lf 7449862223) (lf 9372081034554964132026) (lf 15302312036)) (node (lf 12819226791) (lf 68725718605909) (lf 3522845) (lf 17047576702))) (node (node (lf 9731907717) (lf 139100906021021) (lf 13134568226422340206660) (lf 3342701)) (node (lf 1286173) (lf 127008023044231) (lf 7449927727) (lf 1335363)) (node (lf 56627600613383) (lf 14027448465) (lf 1153060608667254972) (lf 15436636262)) (node (lf 97318457409704) (lf 139103053766869) (lf 3473717) (lf 97318457409704))) (node (node (lf 7674566190327676371080) (lf 17114325175) (lf 13208364209916567142438) (lf 3375485)) (node (lf 10403111055) (lf 745551) (lf 1007715) (lf 98967321215016)) (node (lf 101716705222823) (lf 1744981) (lf 1148555359906676926) (lf 139652204838996)) (node (lf 1387141674136010772) (lf 53332690034775) (lf 3342661) (lf 1387141674136010772)))) (node (node (node (lf 2483200005) (lf 136901614297257) (lf 140202699579599) (lf 3473751)) (node (lf 14429642899) (lf 55531042086981) (lf 15638241449) (lf 116557896908816)) (node (lf 15100813469) (lf 14027432133) (lf 2056315) (lf 125356405981236)) (node (lf 12684992677) (lf 999917328870719638) (lf 3547567) (lf 138553766936676))) (node (node (lf 11208351879) (lf 4094124085) (lf 141302345474209) (lf 3391845)) (node (lf 101165808402568) (lf 56630687948871) (lf 8389501005) (lf 126454307012636)) (node (lf 99517413531813) (lf 14027448463) (lf 1711436586065690684) (lf 2031798)) (node (lf 16040583343) (lf 68725987057749) (lf 3408169) (lf 16040583343))) (node (node (lf 1187977) (lf 139100905906333) (lf 130307766132933) (lf 3441009)) (node (lf 121506840682637) (lf 13356277897) (lf 69826438291503) (lf 15033172003)) (node (lf 127005875314855) (lf 15101206673) (lf 1720444884832075838) (lf 16912449603)) (node (lf 12282405043) (lf 139103322218709) (lf 3309887) (lf 12282405043))) (node (node (lf 14161207443) (lf 4228358177) (lf 131407143297191) (lf 3473789)) (node (lf 999887088542466190) (lf 1794253) (lf 811059) (lf 116559507521576)) (node (lf 385069) (lf 1531270608053633044) (lf 141304224751841) (lf 14362173526)) (node (lf 103366442524850) (lf 69825498701903) (lf 3342663) (lf 103366442524850))))) (node (node (node (node (lf 1335429) (lf 105015777091751) (lf 140202833862875) (lf 3293515)) (node (lf 46731190509587) (lf 175925887369248) (lf 7047274597) (lf 3408255)) (node (lf 2214830097) (lf 1794243) (lf 2056371) (lf 11275165736)) (node (lf 1925295) (lf 14295908548) (lf 3162371) (lf 125359358771296))) (node (node (lf 11074117765) (lf 1116994424628740264) (lf 1843297) (lf 3277149)) (node (lf 14429905047) (lf 15369609413) (lf 909419) (lf 15771762704)) (node (lf 1351843) (lf 15906611405) (lf 8523833403) (lf 138550545711156)) (node (lf 15906218125) (lf 16846135515) (lf 3326217) (lf 138553901154406))) (node (node (lf 1122313) (lf 8389107765) (lf 1153045214430625952) (lf 3408231)) (node (lf 12349341832) (lf 14430101703) (lf 130307497500845) (lf 139648446742556)) (node (lf 125906229436549) (lf 16040714383) (lf 141304224653501) (lf 14362001475)) (node (lf 401455) (lf 68725718556749) (lf 3195179) (lf 401455))) (node (node (lf 112711552966797) (lf 8523341871) (lf 1062975421309026468) (lf 3359091)) (node (lf 990895282853224602) (lf 127557309087940) (lf 1144045712696787118) (lf 1925283)) (node (lf 1384489) (lf 6107619411) (lf 141304358887615) (lf 123159530176596)) (node (lf 6863008549520194945170) (lf 139103053717709) (lf 3473729) (lf 6863008549520194945170)))) (node (node (node (lf 1597575) (lf 828762948696850582) (lf 15101321431) (lf 3424597)) (node (lf 46732801187861) (lf 680003) (lf 136904835916005) (lf 3539327)) (node (lf 1319069) (lf 5436448837) (lf 137454121795762) (lf 139649252048936)) (node (lf 7315267629) (lf 1540282755446358038) (lf 3252619) (lf 16644833376))) (node (node (lf 2617319431) (lf 12685107355) (lf 1585320401457348688) (lf 3375457)) (node (lf 14429642887) (lf 15369543813) (lf 1958123) (lf 98966515908636)) (node (lf 1351717) (lf 6376005711) (lf 16980598971) (lf 14228570196)) (node (lf 11879702695) (lf 1810525) (lf 3211543) (lf 16912449643))) (node (node (lf 11342520455) (lf 68723570810909) (lf 8634112179769926238370) (lf 3539303)) (node (lf 14698127515) (lf 14430036103) (lf 1957999) (lf 12080930868)) (node (lf 8412526037914533249156) (lf 6510223437) (lf 1153060609606910140) (lf 15301640259)) (node (lf 401449) (lf 123709890978005) (lf 3375413) (lf 401449))) (node (node (lf 13892968591) (lf 17114325179) (lf 13208364209916567371846) (lf 3187075)) (node (lf 12819112087) (lf 127557309087880) (lf 1657385143260282928) (lf 16912769148)) (node (lf 10920940888539839889416) (lf 14698602707) (lf 1153061709118554302) (lf 15772319828)) (node (lf 1387141674136125460) (lf 9298167940976811344076) (lf 3178821) (lf 1387141674136125460)))) (node (node (node (lf 1409359877) (lf 12416639157) (lf 140202699612375) (lf 3359063)) (node (lf 152833659912198) (lf 1728707) (lf 15638257833) (lf 98965710602256)) (node (lf 1843361) (lf 7315497029) (lf 17181909176) (lf 116560312827956)) (node (lf 11879686309) (lf 122060220809366) (lf 3416479) (lf 15301697636))) (node (node (lf 4765048839) (lf 16845856923) (lf 1585320401323032608) (lf 3514795)) (node (lf 12416458903) (lf 125908377182341) (lf 8389501029) (lf 117658213859356)) (node (lf 55528894308389) (lf 14027448519) (lf 2072701) (lf 15436529766)) (node (lf 11745419407) (lf 51133398294557) (lf 3211559) (lf 16913465468))) (node (node (lf 11342520453) (lf 103915996946589) (lf 13134568226422340206628) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 8486466157489704943750) (lf 8523735119) (lf 1597603)) (node (lf 10847144907794593103878) (lf 15101206733) (lf 2089087) (lf 1925187)) (node (lf 1466419) (lf 121510733455517) (lf 3506485) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 17114325167) (lf 13208364209366475784230) (lf 3391869)) (node (lf 14966546583) (lf 12175328519692063703106) (lf 1007699) (lf 12215189544)) (node (lf 8560118005452542083208) (lf 51132995510293) (lf 141304359002361) (lf 123159664394326)) (node (lf 103915996995749) (lf 69825498701915) (lf 3211591) (lf 103915996995749)))) (node (node (node (lf 4630683653) (lf 16711622839) (lf 14967038159) (lf 3490135)) (node (lf 1237127) (lf 55531042021381) (lf 16712016041) (lf 117657408552976)) (node (lf 15100813457) (lf 14832771277) (lf 8523849851) (lf 126455917625396)) (node (lf 11611185293) (lf 6376104027) (lf 3383707) (lf 139653278580836))) (node (node (lf 11208417415) (lf 68723570860085) (lf 1153045214564942032) (lf 3424613)) (node (lf 10738647176) (lf 56630151012359) (lf 8389500973) (lf 10469859356)) (node (lf 125905692598437) (lf 14966972615) (lf 1711436586065559612) (lf 16912924796)) (node (lf 16040452239) (lf 53332555767837) (lf 3424553) (lf 16040452239))) (node (node (lf 1384585) (lf 851282596235411612) (lf 128108474179749) (lf 3457393)) (node (lf 121508719763613) (lf 15638077639) (lf 140203773452495) (lf 15033720928)) (node (lf 127005875364007) (lf 1008921229322190992) (lf 1720444884831944766) (lf 16913031292)) (node (lf 12550840499) (lf 123709890928797) (lf 3350935) (lf 12550840499))) (node (node (lf 12013756563) (lf 175926021685296) (lf 1071984270166999238) (lf 3506557)) (node (lf 999903581619568790) (lf 1925325) (lf 679987) (lf 117659019165736)) (node (lf 10994736881380318609442) (lf 12544200348022960848916) (lf 141304291885304) (lf 15772336214)) (node (lf 101167217918116) (lf 69825364451415) (lf 3162443) (lf 101167217918116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe32294c4ab0a51 0x1b0a3dec2bd07f2 0x8ec122855307d6 0x1f060ee820c8f7f) (w 0xe3a3e1c51f0abd 0x67c07147c586c6 0x16400a47c7833a 0x19e431e47c980a2)) (q (w 0x185a3e6c65b0f97 0x19e433b47cf8d0a 0x14ec3e9c6310fa3 0x6fc03847d58862) (w 0x1f6628584808faf 0xe123edc4d10ab9 0x15323eec54d0a0a 0xd8c1bd47df8a56))) (q (q (w 0x1f8e05183968fc3 0x19d43f2c6850d05 0x26404f80148fcf 0xe6a3f5c0630fd3) (w 0xe1a3f6c40b058e 0x1f4432d47ef855a 0x1fce275853b0fe3 0x3123fac5770fbd)) (q (w 0x127c28d47f7822e 0x1a14305451b844a 0x19e42f147f98c2e 0x1ff633886008ff7) (w 0x18ba3ffc52b0aa1 0x200e34188018d0a 0x199e2cf86670a01 0x201611082230e15)))) (q (q (q (w 0x1872403c66d0ba5 0x842404c64b0cc2 0x9d4106480b84ea 0x203e33c860c901b) (w 0x127423048118c62 0x200640086169027 0x18dc31a4815871a 0x10d440cc5e9102f)) (q (w 0x174240ec2831037 0xb341cc481f8ff6 0x208e336860e9043 0xe0a412c40f072d) (w 0x8943924827854a 0x153a402c8050dea 0xb3c1cd48298a56 0x1782416c40d1057))) (q (q (w 0x1a1433a482f8d0a 0x25e2d780969063 0xe222d7c10f01f5 0x43c07e4833854a) (w 0x7642ad8268906b 0x1a1432c426989f2 0x146241cc645106f 0x166c2d9483b893e)) (q (w 0x172c31686068b67 0x7f241ec17f05ee 0x16542e6483f83c2 0xda41c245cd82fe) (w 0x210e0ad82109083 0x1f8a422c4fd08b1 0xfac1c247e38842 0xbb418e82ee908f))))) (q (q (q (q (w 0x212e0cb818a9093 0x52426c6790ba1 0x1cf23adc6eb0eb6 0x175a427c21b044a) (w 0x7c4428c6130c6e 0x184242ac37d10a7 0xdf442bc6410cc2 0x204421b485988b2)) (q (w 0x217612d81fc90b7 0x1a0a136c26d0315 0x207c143482f905e 0x218631b861290bf) (w 0x1552431c50d0731 0x103c1cd4865896a 0x21a6342864490cf 0x1434107486b8c76))) (q (q (w 0x21be29683ac90db 0xc2a438c1d7041d 0x13fc1be487387b2 0x172e2e5817e90eb) (w 0x21de38082250f1d 0x157441bc8370d05 0x167c322846e90f3 0x1b6c3a487e890f7)) (q (w 0x83c36947e98146 0x217243ec1290256 0x26c00a485d83ba 0x21fe3b18741014a) (w 0x19ea403c8070cf5 0x201c29f48818cda 0x73c42f81f4900f 0x12dc2a04883826e)))) (q (q (q (w 0x221e1e2853e910b 0xe22444c3e91065 0x1f2415282f1063e 0x1f261b5836d0616) (w 0xf541d385750b01 0xe14152830b0746 0xa9614a87c9070e 0x1fa41d3c05d017d)) (q (w 0x1f26082810d0d3e 0x10ca3f4c1cf050d 0x174062488b8212 0x223e3f3853c911b) (w 0x10843f185050ae9 0x87c11187109123 0x225610f872e9127 0x16f23fdc7fb0ced))) (q (q (w 0x5b444bc5d10cf2 0x4dc0e7848d03da 0x16fc33685e49133 0xcfc1d484249137) (w 0xe1207dc10101f6 0xa921d4c50f0a86 0x11f423c81290592 0x150e1558464854b)) (q (w 0x1a2444ec66d0c35 0x14ac2b6489f871a 0x1724335858c9143 0x68426648a38006) (w 0x62a452c46108ca 0x19b42df48a784b2 0x94e12988a68b7f 0x180a3e9c7d30a7d)))))) (q (q (q (q (q (w 0x13d422b48a78cd6 0x22ae0ee81fe9153 0xeb2456c3fb0719 0x1182457c0cf07b2) (w 0x130c23148b18986 0x95412e818a9167 0x21ce1f6887284ab 0x9e245ac13708b1)) (q (w 0x8ce08080fd0466 0x11522c9c5950b25 0x183431e837909f6 0x6740c544fb8b2e) (w 0x1f040ff81fd04d6 0x205c217459583ba 0xde414d84608c7b 0x22e63e78674916f))) (q (q (w 0x5b230fc6370c3d 0x22f624688bb826e 0x1f0a45fc1e30315 0x1a24218853f04fa) (w 0x167c2cc862f0cea 0xd8c1c686170c36 0xdea2cfc3bd0a3e 0x10c230dc3bf011e)) (q (w 0x12dc39a4815902a 0x1f4e3e984309183 0x582461c8010861 0x14f20bac1af02ea) (w 0x231612382870ff6 0x91c463c4bf0a79 0x232e20c83969193 0x23160e784b71189)))) (q (q (q (w 0x14ea466c3510869 0x208c33d48cf896e 0x14fc27b837a9047 0x166c33d861311a3) (w 0x166e2e985d70b32 0x16362c7858d0005 0x163e2cc860f06f5 0x14fc0f7867b09fe)) (q (w 0x1fe445645998b36 0x3fa2e9c36306f6 0xfec2cf4613819a 0x234e01481488b3f) (w 0x83246ac3170a75 0x235e094815f117e 0x170a0fdc1dd03f5 0x16742ec45c38b3a))) (q (q (w 0x228e451817e8bb3 0x7ba455c2191155 0x236e27c88d98b36 0xdea2e4c5c902fd) (w 0x13d422a48dd9046 0x180e30182f691bf 0x94612b82510315 0x14fa12bc7fb0a81)) (q (w 0x183433b837909ee 0x198432f48e18b2e 0x13cc471c6330cbf 0x33c1d648e5886e) (w 0x52a1d6c5310836 0x22f20a5c1f9033a 0x167433241f9839e 0x7f22cec5eb09e6))))) (q (q (q (q (w 0x1fc0f348e7833a 0x79e03180ea80ff 0x1f0211cc0cd0471 0x131423148e98432) (w 0x23b627c855e91d7 0x161e2c485870005 0x16262cb860d06f5 0x165c477c5e3050d)) (q (w 0x12343ce48f18c1a 0x23d633085c091e7 0x15d247bc3bf0861 0x23ee1f988f984ea) (w 0x23f6298841b0ae9 0x22da47fc4270b01 0x14fc3bc84b509ee 0x19dc30688850a82))) (q (q (w 0xfec46188ac8c1b 0x22de295856e910b 0x22b20bac12902e9 0x23c430d48c386c6) (w 0x186c3634901848a 0x24161df86b09207 0x14f2483c3af0709 0x13e429f4909848e)) (q (w 0x174433b890b83de 0xadc1c445978b2e 0x1bfc1fd870e8ba3 0x243606580828cef) (w 0x242a487c26f0ae9 0x1462488c67f0bae 0x245623c89139126 0x1d248bc0a10179)))) (q (q (q (w 0x87c28c491980a6 0x118248ec4791237 0x22ce26188b311a6 0x1a6248fc6850b75) (w 0x1a1408d862f119a 0x230c48086170d62 0x4141fd872f06c6 0x1cc2480c1cf0e62)) (q (w 0x1ca490c91d059a 0x1a6407d805d0fd6 0x1fae2138295021a 0xa1c11d80cf01cd) (w 0x22cc439830b0fd6 0x7e430d87350d62 0x1a142f085bb0c16 0x1cbc1b188c30c2e))) (q (q (w 0x1bdc0e789011242 0x7a423d82950576 0x60415287410592 0x6d4213818702ea) (w 0x10c0948161036e 0x144c28c82250aee 0x245448e82cd08f2 0x247439f47eb82a2)) (q (w 0x216c30d47eb8fd6 0x31242dc363077e 0x23c46c4873822a 0x14dc47f48b3849e) (w 0xda41cb48d98fd6 0x5840da82a491ff 0x8dc11a850e854b 0x15042748286846f))))))) (q (q (q (q (q (q (w 0xbdc3fe862a89d3 0x183c1bc83650806 0x19ec178866d0536 0xd4434f84e900ba) (w 0x10dc1a5832f069e 0x1df43a383bd0862 0x5840db80728807 0x31c10f822502ea)) (q (w 0x4a43e4805d00c6 0x1a7c08586b7020a 0x18c48c4175821a 0x18c40ba840289d3) (w 0x91c30686790bc6 0x9820bac3bd0086 0x14cc487422f845e 0x146410f86988807))) (q (q (w 0x183e0db80708c1b 0x894315c05f018d 0x43423c860c8f93 0xd6447e830a8ffb) (w 0x6bc0db81b500ee 0x58203bc05d030e 0x4a43e480c7043e 0xa54164805d00ee)) (q (w 0x1ff403bc47d0086 0xe423fec10511b2 0x45403b48fd812a 0x734143407791b2) (w 0x10dc1a8860c9203 0x1a62306c3bd0c6a 0x98c13a828303a6 0x147440a83f30aea)))) (q (q (q (w 0x18dc2f4867f0a7e 0x91c3fe80770c1a 0xd8c1de847d0576 0x1fac46c855702ea) (w 0x146203bc47908f6 0x1cec152417588f2 0x5d410f8225112a 0x1dc21380430252)) (q (w 0x14f4330867c80ef 0x22640fc84f90b82 0x22420bac4b7048e 0x87c1128161036a) (w 0x1dc02181290a32 0x1de23e847911b2 0x224a152c2230a31 0x1de23c851900ee))) (q (q (w 0x13b22e0c67f119d 0x18d62ad860d906e 0x144a31bc0a10419 0x144a03bc47900ee) (w 0x103c22047eb88f2 0x8c26381488ffb 0xa9c178846108ca 0x146411281e906ae)) (q (w 0x22944698462902b 0x1e7c40a8891899a 0x584387818102ea 0x54428c821f044a) (w 0x1eec3da80430252 0x11ec23c81e90afa 0x20563f580770f26 0x1ca2469c29b0711))))) (q (q (q (q (w 0x205623c8815054a 0x524190805905e1 0x2244153846508c2 0x54438d81750f0e) (w 0x59c3c8878d0252 0x22462e1816c82eb 0x5840c082a502e9 0x11e40218129123a)) (q (w 0x1dc0b3857708f6 0x5d63f588150af6 0x1dc23c88770a31 0x5d43f588150af6) (w 0x11ee1e588b282eb 0x18da342c6850c75 0x13f422b4637843e 0x13b240ac1f10fd7))) (q (q (w 0x13d42b1487790f2 0x13442ad456388de 0x22ce1e5837a90f3 0x13c2341c6850d05) (w 0x19b43444685906e 0x123c2268482906f 0x2206440863e91b3 0xe52487c1dd03f9)) (q (w 0xe6248ac36f080a 0x185a48cc0ad06e2 0x1fe41bd4617923e 0x10542b847f98f8a) (w 0x20c64188644923b 0x14fa490c4990a31 0x10c10748dd91ba 0xd0427349238082)))) (q (q (q (w 0x136c26e883c924b 0x249e41c846e89bb 0x1134240492989da 0x24b624985189257) (w 0x1924276866d0cb9 0x24be0da81628cbb 0x24c6286886d041a 0x31232ec65d08e1)) (q (w 0x248c49749338076 0x29c1cc820f041a 0x31c01181fe925f 0x1f363e684ec926b) (w 0x111a49bc4f508dd 0x24ee1f0893986ae 0x192231fc66d0c7d 0x19843254837906e))) (q (q (w 0x24f620784448c97 0x21f649780a710f9 0x31a322c91f0c89 0x12dc29e491f80b2) (w 0xe6423c820e925f 0x1984320493f814e 0x198624785188c83 0x1daa4a0c15f0415)) (q (w 0x6c4425494389a2 0x14ec3f884f28363 0x251619084469097 0xe6a2c9c5930005) (w 0x9cc1364947881a 0x25261e5853e84db 0x82a4a5c14703fd 0x14ac139856f0372)))))) (q (q (q (q (q (w 0x1f040da820e929b 0x20bc2b0494f83ba 0x254e268828312a3 0x7fa4aac44b08e1) (w 0x10341cb48e791ce 0x25660e7895292af 0x5444adc2630421 0x13b24afc56112bb)) (q (w 0x17b42f5496189a2 0x16564a785948bd7 0xd224b1c51f0a7d 0xaac0a6434980da) (w 0x82a4b2c1ff070e 0x20dc2b04967807e 0x1926336864892d3 0x1fe2336c08f1165))) (q (q (w 0x941c347f986c6 0x12dc12b828292d7 0x1f0e44787c28507 0xba2447c0a10181) (w 0x92c358496d8576 0x229c2f8496f8e7e 0x12f42f8c2a305ee 0x28440648a7896e)) (q (w 0x67c0a6497183ba 0xd1c3eb4973804e 0x183e01e860e8faf 0x14d24b9c12712e5) (w 0xa5416b45358966 0x139625784e485af 0xdca227c299089d 0xa4c15c4373852e)))) (q (q (q (w 0x58609481608573 0x58a0b2c12902c9 0x12bc27341638252 0x132e25684ca89cf) (w 0x532266c4ad0999 0x49c0a4414d824e 0x53e093814e8293 0x1fa0a5c1270295)) (q (w 0x85c4b8407f846a 0x6c609381b0846b 0x1302492c4af1249 0x48c0ab44c1894a) (w 0xa8e14582a282af 0xb12161c28d0585 0xa2c15042c5851a 0x21fe379887e8543))) (q (q (w 0x13a2487c219121d 0x87441d44e98236 0x229e25288a692e3 0xa26ec4a709b9) (w 0x162c00145918b22 0x162e2e2817e8007 0xbda0bfc5c702fd 0x180417b45c58bfe)) (q (w 0x17fe30282f68b8f 0xbda300c60705ed 0x188c1d042f78c12 0x140633485008743) (w 0xe82294c6730a51 0x19e428043a18cf2 0x16d62f685b48a03 0x17122c5c66f0b15))))) (q (q (q (q (w 0x19c431245c58cde 0xe33880028bdb 0x171a0bfc67102fd 0x19ac2fc45c78ce2) (w 0x17fe32b85fe8bf3 0x16a22d2c62d0b49 0x18b42d845a98c5a 0x17ce31685f28b63)) (q (w 0x18a22fdc62d0bf5 0x18b42c846058c5a 0x180631686008b23 0x16aa2d3c5df0b4d) (w 0xc0400a45ab8bbe 0xa5e14b80148603 0x52149c2930029 0xa5400a42898512))) (q (q (w 0xa6614c8014852b 0x5217dc2fb0029 0x1bec00a4307860e 0x181e3a880148bbf) (w 0x52304c7450029 0x1d8c00a46238ebe 0x18a63a480148c4b 0x52316c72d0029)) (q (w 0x1d3400a46578eaa 0x5638a80148cd3 0xc2a009c0130615 0x24185466b8dae) (w 0x3e007830a8013 0x113a185c6e70cd5 0x4ac03f444f825a 0xa2636a828880ff)))) (q (q (q (w 0x177a096c12d0531 0x1b8c30342998d96 0x181e36c86088bbf 0x1892304c6ef0c45) (w 0x1b6c31446238de6 0x18a6369862c8c4b 0x19a2316c6e50cad 0x1b3c00a46578dbe)) (q (w 0x19a646b8210802b 0x2052335c28b114d 0x4dc22d466f826e 0x4dc42281ec88b7) (w 0xdb415682968ce3 0x19ce1ee83850712 0x19e612282470d89 0x4d40ed81d91145))) (q (q (w 0x532365c1f503de 0x1b5e0ff88e70046 0x19c642687cb0ce1 0x2400780130eb5) (w 0x1f2c22b46db8f5a 0x231414384f50bc6 0x1bce2468137096e 0x1bee052809b0525)) (q (w 0xa1c38ac5970bc5 0x1cb604782450796 0x1d16052809b0eb5 0x176431f87eb03d9) (w 0x12dc29e86810cf6 0x25523a4c137091a 0x15423a6c4d112be 0x14143a8c4cb034a)))))))) (q (q (q (q (q (q (q (w 0x1f741c28389064a 0x9b4106475587ba 0x1d8e268871e8ebf 0x1fae123824b0d5d) (w 0xa4a3a8c7510a99 0x26c14c481586da 0x26c00a4845814a 0x190422b48a7814a)) (q (w 0x1d240f684f50baa 0x231625b8137091a 0x1bce0e782470de5 0x1d263a484f91189) (w 0xa82462c23b050d 0x25cc07548d78bde 0x13d429d495f8406 0x25ce3e587d108ae))) (q (q (w 0x132a4bac5c302e5 0x21d40f749778342 0x166243ac84d101e 0x554451459991b6) (w 0x14ac2b848a382a6 0x25e626784ec91b7 0xbda0efc1df03f9 0x10d24bdc34d069e)) (q (w 0x13b22acc4f10ab2 0x22ba4bec4a5094e 0x22be296841906de 0x20e1b880ab0105) (w 0x156631c86650ab1 0x18e630086530981 0x236a329c48d0f35 0xebc432497f8842)))) (q (q (q (w 0x2606268895490cb 0x15424c1c2cb05d1 0xf9c4134985864e 0x107c20c86da904f) (w 0x112c268846e930f 0x2400786229313 0x2bc415498b8f6a 0x1d7425b84549057)) (q (w 0x263614582910e9e 0x14ea07ac0f501c5 0x107c1cd453b8956 0x2646291853e931f) (w 0x54c32e42418482 0xde24c9c4f509aa 0x17d24cac28f0516 0xa2c00f82a10b26))) (q (q (w 0x17d613a88da8543 0x14ea4cbc4a908ad 0xd4239453b894a 0x10843dd49998066) (w 0x267622584549337 0x267e25584a70ab5 0x156a4d0c31b08a9 0xcc61fe84350662)) (q (w 0x14f24cbc4a5132d 0x10843a048df91be 0x269601482929347 0x177a4d3c15f0425) (w 0x26a60048013001e 0x26924d5c3691041 0xfcc1cd49a5824e 0x149c2ae49ad8576))))) (q (q (q (q (w 0x26c60098294935f 0x4c004800f0c49 0x226c0b849b38efe 0x239c4b2489b850a) (w 0xa124b2c7ef03c2 0xf6436d495192a2 0x14bc2a949b587da 0x26e64408454936f)) (q (w 0x77a4ddc2bb0735 0x3c4d241df8462 0xff41fb86008463 0xff41fb8602937b) (w 0x1ed4009898a87ef 0x206640c84309317 0x1cfa414c5771051 0x12dc27d49bf877a))) (q (q (w 0xb3c4d844fb877a 0x238c21949b1858e 0xa1a4e1c4f31383 0x92425f825784ae) (w 0xf141258256938b 0xb341cd4257896e 0xb1c20f8394938f 0x11fc0dc8160883f)) (q (w 0x21241af49c98906 0xce417749cb85de 0x12c422749cb9396 0xbbc01282e6889f) (w 0x273615c82e68963 0x10c4408c81106f5 0xda416d8386939f 0x27460de84e485b7)))) (q (q (q (w 0x13b24c2c9851051 0x197c22b895502d2 0xb3c059839a93a7 0xb3e1b882968167) (w 0x200e21888030ab5 0x25024eac51f0ab5 0x9440fe494184e2 0x275e19d84e684a3)) (q (w 0xb6e1b482db0729 0x12024ecc0370585 0x5d62ab847f02ea 0x111247bc10b11ed) (w 0x277620989db86a6 0x277e268851f0fe5 0x3fc07e81bb00e1 0x1a1a07ec3030812))) (q (q (w 0x147c31a49e18a02 0x13942b749e389a2 0x279e2be851693cb 0x145a4f4c05d018d) (w 0x147c43b49eb8af6 0x21140604877896e 0xdcc28749ed923e 0x27c61ee838893df)) (q (w 0x13c24f9c68d0ac1 0x28c41249f58cbe 0x12dc4dc8540904b 0x20041c749b9848e) (w 0x29c1cb49f78862 0x93c27b87d293f3 0x10c4318880f0cda 0x14c063466d877a)))))) (q (q (q (q (q (w 0x27b408d869480a7 0x27ee1a884f293db 0xa5a2d5c5ab00c1 0xd4447249fd80a2) (w 0x27c06249ff83a6 0x1582025c04b022a 0x117c0a64a0189a2 0x22042a0445f8052)) (q (w 0x30401c80c69103 0x280e05180c08073 0x17be2c385ef0545 0x28160ff88e70299) (w 0xccc26c85271079 0x1f941c685610abe 0x42c42d4a078f9e 0x11fc03b84809413))) (q (q (w 0x27ce30f89f280ef 0xe3a505c2710c6d 0x259c4744a0d8f9e 0xfc0b1496783ba) (w 0x123c2268076941f 0x284e404846e9423 0xaac1c143938726 0x112c2438456942b)) (q (w 0x3c407b80e4942f 0x3de123874881e3 0x26924cac3bd1329 0x269610181fd03c2) (w 0x23da50cc1170885 0xab41c448f787f6 0x2876155874e9437 0x11fa08cc1190881)))) (q (q (q (w 0x1f8a50fc4df0592 0xd2c2204a2186d2 0x289602c80be9447 0x2fc060805f044d) (w 0x4c0048288944f 0x28ae15583869453 0x522516c08f03dd 0x17c0614a2f8342)) (q (w 0x28ce1f585529463 0x286a4e6c4b11399 0x89441d4a3587d6 0x28e62498752946f) (w 0x28ee148828b1169 0x2772448c8910c85 0x4541d34a3d822e 0x199c2e781ee947f))) (q (q (w 0x290e1f388409483 0xe1a522c4930a25 0xa12523c3850646 0x15ec2894a49839a) (w 0x293624c85129497 0x21e4527c83708dd 0x147c148828d09a2 0x294e247851294a3)) (q (w 0x3a29cc53908a9 0xe641cd833906de 0xec01f82ef1092 0x4742214a558906) (w 0x1be407b871294af 0x296e24982a494b3 0x1f744f8845d0a25 0x15b44e8857088bb))))) (q (q (q (q (w 0x14342a481fc8fbb 0x2fa4e8c3870712 0xd5c2204a5d80a2 0x2986155838894bf) (w 0xe12531c117088d 0x3c5144a6586da 0x69c2664a298eae 0x29a61b68a2a94cf)) (q (w 0x21ba535c4130881 0x164174486f880a 0x29be08b844094db 0x2622538c2230a2d) (w 0x9244634a738c96 0xf8c08984408493 0x29d624a8518918f 0x150253bc1cf09e1))) (q (q (w 0x197c2774a79848e 0x29ee12381ec89df 0x29f6166805d05dd 0x272253fc3711041) (w 0x295624982cd14aa 0x17c36b4a81889a 0x2a0e09784688daf 0x312465c36f1195)) (q (w 0xdbc1cb4a8581e6 0x11945178460950f 0x87c3ac4a2f8a12 0x302545c72b1513) (w 0x1440624a8d822e 0x14643ac4a8f814a 0x4740604a919516 0x1d6424c8a909527)))) (q (q (q (w 0x2a560e7827e9523 0x16e254bc2750425 0x15dc28b45a58b4a 0x263442b89949533) (w 0x29cc30e48578eba 0x1d8424988ad0ea6 0xa3442b8a990a32 0x146242bc74f051e)) (q (w 0x29ce42b8995890a 0x2a6e39582750415 0xe0c38983af1371 0x54454d850d03ba) (w 0x18ec3a9886908e6 0x2a643ae898d0926 0x1d3c148828b051a 0x1c4a4dcc72b090a))) (q (q (w 0x1f2c37c89d11476 0x29443238a370eba 0x145c3a7828d1312 0x26e43b083fb090a) (w 0x2a4453987430a32 0x2a243ac85191472 0xb8406149b98e56 0x143428c839905c3)) (q (w 0x294639580a7041a 0x29ce54780f30165 0x6d42498a3702c6 0x1d64528872b0a32) (w 0x2a3e4dc87471516 0x1be451d886b1311 0x1d842498a370ea6 0x14643898569090a))))))) (q (q (q (q (q (q (w 0x21b40ee83970a2e 0xa345288a8f041e 0x1d3c545872b014e 0x26e43a387591522) (w 0x26e60508a8c90d7 0x1cac10f886b0e96 0x10e4060486b8eb2 0x2a2e0ae820e8873)) (q (w 0x2a12547c0250185 0x2464106839705ba 0x87c05381e506e2 0x2a16155886a9233) (w 0xa340a884731471 0x1d1a51cc4850522 0x9d43b04a91872e 0x83c0eb86670a3e))) (q (q (w 0x18ec4348a390422 0x1d6428c8485131a 0x14dc3958291051e 0x86c52c4291950a) (w 0x2a143a78291042e 0xf5451442918e56 0xe641c28a47067e 0xa443ae8369072e)) (q (w 0x1be444c8a1c9453 0xa240eb815102b6 0x9144358a8f03ca 0x1c4c28688470d66) (w 0x1d74395821f03ba 0xfec54846f98522 0x74c1a8881d07e6 0x844131804b0d36)))) (q (q (q (w 0x1acc122810b0df2 0x79442387130512 0x21ac547850d03ba 0x2a643b089e70e96) (w 0xa443ae872b043e 0x18743258a388097 0x1464147828d115a 0x1d1a34dc72b043e)) (q (w 0x279c3a5869b1452 0xa443ae8a990ec2 0xa463958759043e 0x87c148804b041d) (w 0x1bea025c72b0eb2 0x1cac36a804b055a 0x29cc144404b90d6 0x29c547891914a2))) (q (q (w 0x10fa144c86b0e56 0x26241f987610af6 0x18ec3e78869071a 0xae44c68323063a) (w 0x21ac147828d0e9e 0x1f3c47e42918096 0x2634148863b151e 0xa3c14689e71242)) (q (w 0xa46144874710d6 0x1d1c02588570e85 0x12e148874b0512 0x1d4a144c4991235) (w 0x1cac144804b125a 0x312025c759132a 0x1b5c061429180be 0x67e0cf81488573))))) (q (q (q (q (w 0x12a18ec11b074d 0xba2025c72b1512 0x4c303405580aa 0x1a6e3b7800f0012) (w 0xe6c1cb82d5059d 0xb5615e88c2859f 0xd2236ac0290291 0x9544db434986aa)) (q (w 0x2442c946d78316 0xef447046f98112 0xf441b7886e8df7 0xd4c1ab800e86df) (w 0x1d1e116818a8e87 0x1d4e2a8854d034a 0x207628f824f110d 0x139242bc0a70735))) (q (q (w 0x982435c1bf068e 0x115a130c181030a 0x49453d486f891a 0x5ac36441258242) (w 0x230e10f86d0910f 0x73c349805b0d91 0x170c2ac405b83a6 0x484091816b1136)) (q (w 0x1a4c1a8805f0d92 0x41428c8485022a 0x30c02d80470182 0x16fc44345599186) (w 0xa1c37085e50936 0x484091824b04ae 0x95c08786aa84af 0x41402d80470dda)))) (q (q (q (w 0x91c42f812484af 0x95c15286938d9a 0x16c37680c1020a 0x5ac44b812484af) (w 0x88c11286cd0d92 0x16c12b81210246 0x1bc42bb86ed008e 0x88c349405b8ab2)) (q (w 0x48605f80c3020a 0x73c36482250185 0x15dc376805b0242 0x2a3202dc5590de2) (w 0x16e02d86dd1186 0x16e02d80a10da1 0x4861e2824b0fa5 0x21f2091c4b708ad))) (q (q (w 0x103442b4125927e 0x15660af892a84af 0x11c2349c50d03fd 0xef43f046ab92d2) (w 0x1b361b689648d93 0x1b76230832105e1 0x132a370c21f0a2d 0x1b42376c329034e)) (q (w 0x1ba402d86e90dc2 0x1b4610f89e680b7 0x111a374c4150885 0x13dc45646f18672) (w 0x8e2198c331065a 0x21441bd423983c6 0x1f8604e8a7e8fa7 0x1fc06785350a1d)))))) (q (q (q (q (q (w 0x20dc43c4237846e 0x217e1948a66906f 0x262243ec21912cd 0x443664887890e) (w 0x225e29589848d9b 0x264a31cc4a50c71 0x72c4e2489b838a 0x225e2bb88969187)) (q (w 0xbda44dc48b1135 0x22d2470c3b10776 0x4c11848b58896 0x1bb637680ea8463) (w 0x4ec0f848fd8aaa 0x17be02d85ee8277 0x8ec1bd885103e9 0x153e2a6854f075e))) (q (q (w 0x22ca428c2190a2d 0x13e427f853f1046 0x24663cc89a89167 0x1c9c39f82350f75) (w 0x40c08780d29257 0x23541bc40d38202 0x23563e8880f078e 0x15d249fc5650a1d)) (q (w 0x22a4497496589c2 0x27c04c86569153 0x22064408a1692cf 0x2282378c6f10885) (w 0xf942a949698aee 0x13c40c78638930b 0x68c3a3418f89d6 0x20d407280e70376)))) (q (q (q (w 0x1a142b041a381fe 0xc5c25d883c8377 0x1a1602d845908ae 0x1523a3c2cd1229) (w 0xffc2ad4055855a 0x17f416248358a4a 0xffc200883c922b 0x15e42fa498980b6)) (q (w 0x137602d84dc931b 0x228a365c05b0d95 0x16c2c348a380b6 0xe02d80028b0f) (w 0x16322c9c05b0b25 0x16c2c8458d80b6 0x172e02d85ca8b23 0x17222e6c05b0b99))) (q (q (w 0x16c2c545c980b6 0x5fe02d817e8b17 0xa8241ec05b1079 0x16c50342a180b6) (w 0x16e02d86f89327 0x260237cc21f1259 0x121c355498182a2 0x1682355c44b09a2)) (q (w 0xec44e745a18b0e 0xfec2b0499587ea 0x2400786569353 0xbda4dbc78d0026) (w 0x4dc0f849c58b26 0x287618f82e8940f 0x28a60d381a501d5 0x23fa4a7c217129d))))) (q (q (q (q (w 0xc04b4a39814e 0x6040c2825e812f 0xfe41fa8602830b 0x1d7c0ac88be948f) (w 0x23c485475f8422 0x22fe3e8884d0796 0x15d2485c2171295 0x914516426d84da)) (q (w 0x269428683869297 0xb124d2c03903fa 0x1f6a516c6030bf2 0x7742874a518a3e) (w 0x21de268887694b3 0x20f24ddc9bb08e9 0x18f433144bf897e 0x299e0b1820a8c7b))) (q (q (w 0x283e1058a0f0419 0x299a448c89108ad 0x1dba43ec87d03ba 0x840fa4a67877a) (w 0x164c48a4a738be2 0x118c36a8460922b 0xfc01e80d28dab 0xda44124a7b8016)) (q (w 0x24ce01f893294ff 0x23ea542c0a70189 0x2fa47dc4af0966 0x21b41cb4a898236) (w 0x17c05087f6951b 0x2a6e05082109523 0x9fa54ec0b10421 0x121c43b4a9f903e)))) (q (q (q (w 0x2a8608a80c690ef 0x2a8e0ec81db1145 0x7522d0c5a10091 0x75c0f641d582ce) (w 0x98c54e873a954b 0x2a9e051839a953b 0x25a554c8a302d9 0x135441e4aab8112)) (q (w 0x22ec3228954955b 0x2abe10f873a9177 0x4bc0fa4ab18a32 0x1dbe420876e9567) (w 0x19f4434863f13a5 0x274e22586750cf6 0x1dbe1d783bd0edd 0xe5c1cd80431261))) (q (q (w 0xd8c1bc4ab5951a 0x13b413d87da956f 0x1f4432c868b125e 0x12dc32388690c96) (w 0x2a7213dc51f09a2 0x1f944aa856102a2 0x127c3844a9d90d2 0x206414347099562)) (q (w 0x20f409989729033 0x148c290889b0c62 0x1f54218834f069a 0x12dc3ab84a31386) (w 0x18ec04a8a0c8267 0xb8c1b084550186 0x12141c483850536 0x1a9a22ac3af14ce))))))))) (q (q (q (q (q (q (q (q (w 0x128e082810d13d2 0x112c24284550265 0x23ec39d4455896e 0x15dc3d884a308aa) (w 0x12643cc8709039e 0x145c24987a30efe 0x1d3439d44559562 0x21a43f289f7012a)) (q (w 0x10c4401862f09ee 0x58a291c3fb09a2 0x1cec050821114f6 0x154c11d895904c6) (w 0xfec2518523075e 0x11543da8581084a 0x61c259877f0a2e 0x12b418483050312))) (q (q (w 0x109c3848167090a 0x12643cc84930f46 0xfbc4af44259562 0x1c8c36082db0236) (w 0xa0c11d82470496 0xd442ba86a704c6 0x1dbc09988e507e6 0x15dc3d884b70946)) (q (w 0xc2417f84af0966 0x1c240e78167090a 0x1e6424987a3084e 0x109428b8ab10932) (w 0x1cec43e87228267 0xebc462855285b7 0x2a742f0862f0862 0x16043cc84ad0966)))) (q (q (q (w 0x134425184270a2e 0x124c3d181330f6a 0x121438481cf0932 0x34a17fc4251562) (w 0x30413c811500e2 0x20ac1cb83711262 0x4cc17f83f30146 0x6240c386e7084a)) (q (w 0x1c240b38309060a 0x2a6a038cab10926 0x12e441e413384c6 0x27ac3c641898976) (w 0x279c3c642ff80e2 0x98c16d430580e2 0xc143d888770de6 0x73c0b381870f46))) (q (q (w 0x61e17f87b50e12 0x2ac216dc89f10f1 0x9f449743058926 0x61c268887713a6) (w 0x2ac424283050f46 0x1e6425b8709039e 0x1e344f387b10a3e 0x126417f87b500e2)) (q (w 0x4dc0f640719562 0x1c65578070830f 0x294417fc82f04fd 0x112c09b8122860b) (w 0xc2609784668247 0xff61fe84db0ab5 0x2a60f280a91219 0x9944d7442586da))))) (q (q (q (q (w 0x128e0e784f288ab 0x10d2256c51f10f1 0xc4427944af92f6 0x12ce2c2856c8623) (w 0x148e13382650b95 0x28408b82170181 0x1b0649b87da8d4f 0x1b2a373c36311a9)) (q (w 0x11c2379c1f50262 0x134443c870989ea 0x2f602b80bc8e47 0x29221d3c0a3074d) (w 0x884518473b821a 0x1d36048858c8443 0x5c2038c0710f59 0xb161628031006e))) (q (q (w 0xcbe19a832f09e1 0x236a19ac4151319 0x26841bc47578af2 0x189c1e6476f853a) (w 0xbd41e645ff8bfe 0x1dfe01b816e8c4f 0x7e22f7c28b0bdd 0x12ac484478d9146)) (q (w 0x9140fa4799894a 0x23b23d6c1370f47 0x9dc45b47b184fa 0x5a44aa47b589c2) (w 0x1f56028860882d3 0x20f2401c21710b9 0x2802415c2bd02a6 0x5ca417c72312ba)))) (q (q (q (w 0x13aa00bc017003a 0x172200ec32d0666 0x90c0fa41c38386 0x244555432d8262) (w 0x25a42ec04b0667 0x21f601a88778096 0x119a44dc4d90ac1 0xd4199489f898a)) (q (w 0xcd43cf43338096 0x130219ac7350f0e 0xed430148c58636 0x7240e148d5878e) (w 0x90c11e8aa88387 0x6ac2d0816e8393 0x12c2c685c90386 0x70e17986268357))) (q (q (w 0x12c45181ab02d9 0x1ee03d88768357 0x1dfa179c52d1315 0xb40b740318062) (w 0xc601883910066 0xc420b7c31709e5 0x67a188c5ff0636 0xe7c188419f804e)) (q (w 0x288c53b4311865e 0x25ec0b782f6862f 0xbde1f2844282df 0x936098824d03e9) (w 0x17c20d5c1d90355 0x1182197c01f0096 0x13140a4439f8a06 0x62e038818a8c4f)))))) (q (q (q (q (q (w 0x1652334c0710cd1 0x1c412a459580e2 0x1dfe03888a484ab 0x94a0d8c0710361) (w 0x1c4004425380e2 0x3e038800e8013 0x942009c0710025 0x1c44d8425180e2)) (q (w 0x1d4e0388752914b 0x2a02476c07114a9 0x1c43a148fb80e2 0x1b5e03886d68e87) (w 0x8c20d1c0710345 0x1c4136423180e2 0x1c6038875e84db 0x18223afc53b0f5d))) (q (q (w 0x2400a490d8132 0xca451484ca92b3 0xae24aec0eb0aa6 0x1d040ee82170142) (w 0x2400986288573 0x26362688a7692bf 0x2572093c12703fd 0xd4c4c5495d8a56)) (q (w 0x45c17b498b86ae 0x4c007862c85ef 0xc843a849a18012 0x4c00789589363) (w 0x49e095812692b3 0x15c2038c27500e1 0x28413a880d0a0e 0x274e22584569387)))) (q (q (q (w 0xaa506c2770315 0x13e40f64a4980c6 0x18ae08b862a94a3 0x295611e82430b95) (w 0x1162528ca510a7d 0x21ac0804a678896 0x259613b89649503 0x283254dc27704a9)) (q (w 0x1ae2201c5750806 0x1a42506c10f022e 0xa4254ec10f022a 0x2862148c0a1021e) (w 0x2944214a198af2 0x9c4135818a9087 0x2aa63e787bc84d7 0x1bd2555c0cf0345))) (q (q (w 0x2abe37b86ad1006 0x9542b4806b0b5d 0x2ac608780e70346 0x141c0ae842313c9) (w 0x9d4406880b1386 0x233608688cc93cb 0x155255cc3330719 0x32c0d14abb833a)) (q (w 0xe8629083a08347 0x1d24afc00f12bd 0x13542784abd80d6 0x4404c81a289ab) (w 0x203c225876e8347 0x149443c476f8f96 0x2b0615e85ff157f 0x62a561c0a11461))))) (q (q (q (q (w 0x1e82562c26b0c26 0x129c0a8815d08e2 0x2842ca4ac78952 0x238e47184f09593) (w 0x20422ffc3150bfd 0x20461b188f7077e 0x1c8a3ffc5770ffd 0x187430f864b0d1a)) (q (w 0x87410a87249597 0x24ba561cac3042b 0x27c3ad47f18fe2 0x2b0c39e492f8132) (w 0x2b3620986da9587 0x1b6a068c0d101f9 0x134449b40fd8836 0x2b46262818a959f))) (q (q (w 0x18a2141c1d30505 0x28dc5614ad38132 0x15341908a629587 0x132c4144a638ea2) (w 0x45c06344cb912e 0x192c44386bc912f 0x22b4442861d077e 0x27844d74ad586c6)) (q (w 0x12fe25e84be935f 0x4a4f0c0990029 0x1f2256bc3d307c6 0x47406347c9822e) (w 0x192c346856295b3 0x136c1c6861d0c3e 0x3f226dc2bd0802 0xf844ac40fd8846)))) (q (q (q (w 0x27c486456387a2 0xbc419b82d6921b 0xd5c36d4adb85da 0x213c3154add86a6) (w 0x2b4e04f8ad295bf 0x1f1256fcadf0b09 0x22e61fd89631172 0x21742c74ae1877a)) (q (w 0x167c4b180350cf6 0x2b841de824706c6 0x8442b387d88b1f 0x27fa2b3c15d1516) (w 0x28dc56f49ff821a 0x248e49182949517 0x159a56fc08f1021 0x43c05e4567892a))) (q (q (w 0x5960d78164817b 0xba20d7c4d71079 0xed441e4ae18686 0xd4421b4ae3878e) (w 0x86c548878e886f 0x9bc3094a918e7a 0x1c40c089e484df 0x28439e46138436)) (q (w 0x91c2c787b893cb 0x163c309873c8b1f 0x1bac5458a9113ca 0x1b6a2c7cac30f6e) (w 0x26c1074407880e 0x295e20a8a569523 0x146a31bc2750c6d 0x271228dc58f1516))))))) (q (q (q (q (q (q (w 0x160a2c7c2c1057a 0x13c2315c62b0aae 0x8ac29449c586a2 0x16d4333860101ae) (w 0x1854305834f069a 0x28241df810b132a 0x1b0c04782450c36 0x1e943ad844b017a)) (q (w 0x210c0ae81d703ca 0xd8c13a880b101a 0x279456187b90eb2 0x14dc3dc85790f1e) (w 0xa1205ec62b0a36 0x1cf2115c10d03a6 0x142c40640bd817a 0x1c4262813f08c6))) (q (q (w 0x279424e873d0dd6 0x1ee405e879b0a36 0x167413f40718c56 0x14a655586da817b) (w 0xd44086881b0455 0x17344ca84ae8457 0x12be1b1824304fa 0xdea038c84f00e1)) (q (w 0x1b6a2cec37d0bfe 0x1b6a2ffc3d107c2 0x24ec22189dd07a2 0x24ec3c7462b822e) (w 0x277420486da9087 0x27ee0e989fa93cb 0x163c2698a130f79 0xd8c1dd83b111c2)))) (q (q (q (w 0x18ae315878e9413 0x45c315884313c9 0x146c038862b8f1e 0x95413b85708a37) (w 0x279629586eb0aa2 0x1b0c42782910e79 0xa4628d8ac315be 0xa443dc80a10c25)) (q (w 0x1c603886eb0e7a 0x27942a684c301f9 0xe7c2a642918a56 0x23321cfc4c3054e) (w 0x146e1a881d311c6 0x1b1a309c7531239 0x32c4f7484f811e 0x214c1bd491d80fe))) (q (q (w 0x279649686bc90a7 0xddc2aa84b508b5 0xd1c11949ef875e 0x2362119c4e3068a) (w 0x6e40de81bf01f6 0x14942c74a1389ce 0xe4c30c876f0a02 0xe4e22583630f8a)) (q (w 0x1f941c78095105d 0xb6a280c7cf10d2 0x1dbe27c81db0b1e 0x1cd2293c5271055) (w 0xd1446d4a8b8932 0x284a2b7c52b0ade 0x13f442c42338466 0x1764320866e91b7))))) (q (q (q (q (w 0x842509c6150c22 0x9343654aab8372 0x2b962ec81f49587 0x12ec4aa81d91145) (w 0x182c50988690cce 0xd145624ae78896 0x1f4c09d4ac589ce 0x1514075413b8122)) (q (w 0x1f4e2328461004e 0x28b207dc1bf01f5 0x236c09d401d803a 0x1f4a09dc091053e) (w 0x189c23241bf855e 0x1443ad462788c2 0x2ba601f84828fa7 0x1c8e43487e50e45))) (q (q (w 0x1f2c1bd88650cdd 0x120a337c84d101e 0x8143ec818b01f6 0x164c50440fb83c6) (w 0x112c09b8859053e 0x2aca102c48b06c6 0xa9c45847d98bb2 0x33c03386da90cb)) (q (w 0x19e4da80e701d6 0x62a073c0590fa5 0x12244e942398472 0x175425a86410fa7) (w 0x22c609b81f50a9e 0xb0423949d38a56 0x17d607e85f49413 0xd44cc88091159)))) (q (q (q (w 0x434024407b80f6 0x266605082129013 0x157c2ad826509b9 0xbce37882f289bb) (w 0x284a2afc5d90de5 0x2ace1b1837b091a 0x1f941fd87b1139d 0x1ec61b1837b0c16)) (q (w 0x7e40b9802f0b41 0x2214310810d0b86 0xfec09b804b071a 0xe3a575c48d039e) (w 0xdc01a88bd0c2e 0x12c0e78aeb122a 0x1ecc3c6403787f6 0x21ba48ac7a90ec2))) (q (q (w 0x13f448a8829096a 0x4dc0fa8853047a 0xcb430886410b86 0x21be1bd86150bb2) (w 0x76c437848d0275 0x1cd2437c13710a6 0xd8c43789158dc2 0x7d43d8885295db)) (q (w 0xd8c1bd86150bb2 0x1c8c41a85268f63 0x122c268834f10f2 0x10bc3d881370f2a) (w 0x174c1fd828d133e 0x18c430587e515da 0x18542ec832d101e 0x2b9a217c36306f6)))))) (q (q (q (q (q (w 0x214c26884f903b6 0x122c09b886f0276 0x1e1c3a5878b0f12 0x10be1b1837b085e) (w 0x11cc0d482c10d95 0x1e5445182550916 0x7643cb86e30e9e 0x4d409b84fd03b6)) (q (w 0x10bc11d81f503de 0x182c2ec8869065a 0x10be1b1837b0c2a 0x46c03980f5017d) (w 0x12d44ff86a500ba 0x132c414819b034e 0x28fa039c7a9091a 0x191423940f58142))) (q (q (w 0x1b843a04473917a 0x5542d089748997 0x1f4c44889ff0c86 0x73c2658829096a) (w 0x24403984890896 0x1ce09b804b0112 0x1cc293c6e10e65 0x1916370873680e7)) (q (w 0x16843e2861702e5 0x2bac28d82c100f6 0x122422581cf09a2 0x2441b183fb0c8a) (w 0x149c09b804b0112 0x38a039c07300f7 0x1cc48a4975834e 0x1b4c54d856e80e7)))) (q (q (q (w 0x1cc26586e112be 0xf641f68a45085e 0xd5403a4a9b875e 0x146c351806f00ba) (w 0x95424584d107f6 0x1b8c3c389190f2a 0x37c0708a9b00f6 0xfb4522842f00e6)) (q (w 0x25e2037c3af07b2 0x1ed412a40738cb6 0x220c21684a281bf 0x14ac2a684b5091a) (w 0x10be13589a681c3 0x21bc30a823b15c9 0x8123dac13706f6 0x18ec0aa866703b6))) (q (q (w 0x122c22587d31122 0x1ea43b087b3039e 0x12d428e852b0f26 0x4dc1b185550aa2) (w 0x1ed407084ca840b 0x4dc0fa85d50cbe 0x1e244e9879281c3 0x1ed4102823b01c2)) (q (w 0xd43e240e186c6 0x1f3c19686cb071a 0x13b433286590bb2 0xfcc13b88b7099e) (w 0x12d417c81a90fba 0x15343a8823b04aa 0x73c245852b0aa2 0x1b8c3a787950f3e))))) (q (q (q (q (w 0x8161b180e10f2e 0x22b44be88790039 0x196c343804b0062 0x123433785bd0c32) (w 0xfec1dd83b1039e 0x13b200ec13706c6 0x134433782778cb6 0x743c481cf091a)) (q (w 0x154425a851d1566 0x62200ec3630aaa 0x99c25184f109ae 0x220c13f842d04ca) (w 0xec44cf81cf091a 0x197c2e787e507f6 0x12c42685e30baa 0x7d42eb886106f6))) (q (q (w 0x2b020c4c363026e 0x73c24688870622 0xa740c4878b0f12 0x2184025837b06fa) (w 0x175c43487e50cbe 0x8ec0fa85cf0baa 0x14dc1b18137003a 0x12d428e8634803b)) (q (w 0x1b2a0c4c5550aa2 0x185409880350bb2 0xdec3d885d30ff2 0x17c22e9c3fb06c6) (w 0x1f3c0b9802105aa 0x196402385c310ea 0x13b403a86650cb6 0x1d4425a83290642)))) (q (q (q (w 0x73c3a787970a9a 0x122c268851b0d46 0xb042af402187f6 0x14742ad82db0d1e) (w 0x174c1dd83b10042 0x8ec12a81a900d6 0x146c35181110312 0x73c1fd848b09a2)) (q (w 0x1b8c3a787870f2a 0x2914102801d0f2e 0x8603780d506c6 0x25a407c80f301c9) (w 0x1f3c01840f9916e 0x190c31d805b0b86 0x135c01b89ef11c2 0xd8c1fd8189094e))) (q (q (w 0x4dc02580890122 0x13c2102c48d039e 0xdc1a684d70c7a 0xde1fd848d039e) (w 0x157e2a8852b0995 0x1f4c07c87cb00e5 0x15343a884b50652 0x4dc32284cb0a56)) (q (w 0x1bc522848d039e 0x3c448e85ae80e7 0x1f7407c856b10d6 0x1d4417c82fd0652) (w 0x1e7c29586e10a9a 0x113c1c5837500e6 0x622039c06f148a 0x12340e7820509a2)))))))) (q (q (q (q (q (q (q (w 0x23342d040f187f6 0x1864318803102e6 0x3c411d86710b7a 0x224048836307f6) (w 0x12340e781370096 0x245403d83770a4e 0x1bc0108a4500e6 0x20a425a8a128043)) (q (w 0x8ec12286c7091a 0x18542ec813703ea 0x914085828680df 0x1bc3c386bb039e) (w 0x1aea037c6150bd6 0x1e8a039c7870c36 0x1ec430a86b90bb2 0x38203dc36306f6))) (q (q (w 0x1bc1bd8073075e 0xefc293407386c6 0x4dc03d83af003a 0x2b7c35d401d80e6) (w 0x2914039801d0f0e 0x1b84358401d8042 0x76010801d011e 0x14b44c58113088d)) (q (w 0x228a010c3e50aa2 0x7640fc87d30976 0x199c47a864103b6 0x22c42e785d50a3a) (w 0xa7c010823b03ea 0x1d843d9844b10b2 0x291424681370f52 0x10543ee402186c6)))) (q (q (q (w 0x84295875105f2 0x1e7a010ca4507ca 0x861f2802114ae 0x155433784b504ed) (w 0x265c2c74073891a 0x19040ed8887106a 0x175452088690fca 0x22c40fa851d0b9e)) (q (w 0xa7c14e80730476 0x112c26888590516 0x12340e7813706c6 0x1bc429689a080f7) (w 0x38608e8a631276 0x8601083e500f6 0x277449d84091231 0x84078c11305ee))) (q (q (w 0x22da010c01d148a 0x14ac30940f989ca 0x1d020c4c6e50f52 0x624458852b0da2) (w 0xebc2af823b030a 0x62652283630f6a 0x6260c484270669 0x28ec12288a30d79)) (q (w 0x129425d81f903ea 0x7642e185d90c82 0x18543088a1303b6 0x4dc1bd88530276) (w 0xd743524205891a 0x220c0828107088e 0xebc03d86bd048a 0x1cd203dc363040a))))) (q (q (q (q (w 0x624522807b0da2 0x1d42010c01d0042 0x14ac08e854d128a 0x298c49d82f280f7) (w 0xf9403d83e5023a 0xf94070407b803a 0x6263e68a1681c3 0x148c28e81d9135d)) (q (w 0x12d425d854d1146 0x5542c88189094a 0x123422584d11176 0x3c40258137039e) (w 0xf9403d8a4501c2 0x84044809106c6 0x1b44358407b803a 0x74010808f00f6))) (q (q (w 0x7437086f6803b 0x8610f8740803b 0x43c03dc21f111d 0x15dc078c74101c3) (w 0x9de1358668840b 0x9dc135850b01f5 0x267c341899681f7 0x146c13381ae84ef)) (q (w 0x135c51642f38456 0x197c456803109e2 0x173c2ea87cf11ea 0x3ac0318ad285ef) (w 0xbcc34c805d017e 0x43c11d8243047a 0x7d421682f680c7 0x123409b81cf1106)))) (q (q (q (w 0xebc37c806285e7 0xeec1d8846b05e6 0x1ec41fd848d04ee 0x18e1b1804b026e) (w 0x190416a82650d09 0x173c2ea87cf1326 0x54c25d876f03e2 0x216445d8189053e)) (q (w 0x73c1b1844b09a2 0xeec1fd848d04ee 0xbde09b87b10762 0x1cda19ac21f0181) (w 0x18c17b84cb81c2 0x1be439a40638096 0x157e10f89168a4f 0x1a8c54e805d0e6a))) (q (q (w 0x1e5424584d10a36 0x3541fd80630a4e 0x7c40ed81aa80c7 0x26220d5c5bb0b9e) (w 0x6ac3f2850108aa 0xa740aa81530976 0x216445d8189053e 0x87c3c4844b09a2)) (q (w 0x4dc24687330df2 0x1e1c3a5878b039e 0x15f41b1820500c6 0x1bc481879280c7) (w 0x1af437c86b080df 0x2b7c35986bb05ee 0x1a8402e855e840b 0x220c3998105020e)))))) (q (q (q (q (q (w 0x8143c386b9048a 0x15f41b1806300de 0x1b1a031c01d0aee 0x1be047857701e2) (w 0xe3c26b89f50c39 0x16c42e88e112f6 0xec41fd804b06c6 0x16f430c803080b7)) (q (w 0x170c44e803081e3 0x6ba018c68f0d12 0xc42ad81af89b2 0x1164121823d09ea) (w 0x16c07887cb0ce2 0xd8c1bb83bb0762 0x123409b8277039e 0x172a018c04b07f6))) (q (q (w 0x54c25d839303b2 0x22ec0c4859110ba 0xdc57584d10582 0xd8c1fd82770062) (w 0x4dc02580890122 0x1cca018c48d039e 0xc435c810f00f6 0x1a8a01bc08f0afa)) (q (w 0x122c268851b01ea 0xfec39a86f90f2a 0x18c03780370f0e 0x27b201bc01d0afa) (w 0x1c1424384d10a36 0x27a202dc6f9043e 0x16c37b40638236 0x1c3c33b8adf0d5a)))) (q (q (q (w 0x15dc01b87030e02 0x761c5801d0afa 0x130c1918a830a9d 0x14bc5684037873e) (w 0x1be526801c80b7 0x154c262826b0471 0x15dc144874080f7 0x9e2102c01d00de)) (q (w 0x15dc28941838306 0xcb413386ca8473 0x2b2c1c6427784fe 0x9e624581550582) (w 0x16441c7852313e5 0x224048836310ba 0x5aa191c3fb0096 0xcc01688ad0c2e))) (q (q (w 0x9a40f6402d806a 0x17ac2ec868d04fe 0x5f409886210c3e 0x1644191838f0bba) (w 0x224048836310ba 0x1bda019c3fb0096 0x2314277416b8512 0x273c328897b0c66)) (q (w 0x162c2e684af132a 0x14dc1b1826704fa 0x8f4121804b07f6 0x8ce1198a108727) (w 0x2544343842d0b11 0x122c2688a010376 0x2b4c119439f839e 0x113422cc1bf0467))))) (q (q (q (q (w 0x1a6408d839f0e6e 0x155c1b1838b0456 0x8ae24c83fb0afa 0x173426b88e1139d) (w 0x99c13ec39304fa 0x8ec121823d0456 0x12c1fd845106c6 0x2b7c3588739039e)) (q (w 0x97422686d48727 0xe7c11587370a8e 0x8ae24c83fb06c6 0xa6c34c805d05d9) (w 0x22b41be88cd0576 0x175c3e78861102e 0x12be1fd83630b9e 0xa8c13488750d0d))) (q (q (w 0x42f985db09ae 0x1b2c291817f107a 0xec4257832d03de 0x99413385d30776) (w 0x1ce435883930456 0x12c56f83fb0512 0x60b584510932 0xfec1b1824304f9)) (q (w 0x8ae13382650096 0x18e213ec2890e65 0xa8e53b84ed0626 0x62be800104f9) (w 0x164452a84d90645 0x90c02580890122 0x15f454e84588627 0x1cdc22686b10932)))) (q (q (q (w 0xfec2ab838b04f2 0xe3c40088cc8647 0x7ac189802d0646 0xfec04783630476) (w 0x1cda016c739039e 0xc8e26784d11422 0x6fc157854708c1 0x9e439b844d0466)) (q (w 0x43c01683230066 0xe2c24c87390d62 0x23c2be855706c6 0x5ac14481cf07f6) (w 0x1bc2be827d0002 0x1c42000c01d040a 0xb6000801d8dc2 0x1a5a037ca4d0e39))) (q (q (w 0x1d8c242851b01ea 0x1c4444986f90a32 0x1ca42be871b07f6 0x229c06240f58aee) (w 0xb2062c11b123e 0xcb2000c00101ea 0x37c47e402d8bb2 0x154402d855481bf)) (q (w 0x15bc07c405b84aa 0x3e6116825e81eb 0xa8a0b5c9b10a99 0x18442ec865f065a) (w 0x23aa102c1cf0c2a 0x1672116c4c51576 0x8ce20083ff040a 0x180431c85230179))))))) (q (q (q (q (q (q (w 0x2f40168664817b 0x1b52016c1cf09e2 0x71c52a40bd831a 0x97e2708558831b) (w 0x14ac01b85f50e79 0xfb41188462806f 0x1ec313854507b2 0x14ac12f8255037e)) (q (w 0x97e087844d143e 0xfb4231823108c1 0x1cf2118c54507b2 0x1e941b1803704be) (w 0x121438586530916 0x97e00087250dd6 0x23c2137c26f0315 0x9f630d82450216))) (q (q (w 0x73c13e825f0d85 0x41b187250e16 0x3f426f88f884bf 0x14ac1ec83ed0db6) (w 0x3c404b87f88547 0x4ec429880f03b6 0x25e09b836306f6 0x4ee2a9810f0dd9)) (q (w 0x1741ac80651579 0x43407e82af8d52 0x8ec12a888312ca 0xe4e087852b0dd6) (w 0x1cf429582a30275 0x9f4361879b0726 0xd8c392870b039e 0x2594137413b8002)))) (q (q (q (w 0x1314261892f01fa 0x14ac3758553037e 0x12442268a1f0462 0x97436a4231821e) (w 0xdc118c2310a8e 0x1b0c09d844d0922 0x1c9438581cf04fa 0x2ab201bc00106c6)) (q (w 0x21ec0d5413b89a6 0x4ec45d81551056 0x26544418243047a 0x216414e829f039e) (w 0x9be09b83630896 0x22ec53b882b124d 0x73c121823d0276 0x11b453b43938896))) (q (q (w 0x23d432f838d03f2 0x7d42e785d50f9e 0x25c1d8842d0726 0xd8c2258859053a) (w 0x2a0447c4097826e 0x9bc04b83f30727 0x1b0c13a810f0142 0x1cf41b181cf04fa)) (q (w 0x1c2c3d287590f56 0x2aa432c40978e4a 0x12d40d484ed107a 0x8f42a9807b0276) (w 0x29ca03dc23b0486 0x1f3c42688750f7a 0x265414385e10bc6 0x1ec39e426f86c6))))) (q (q (q (q (w 0x273c1d783bb04de 0x1b0c37587590f56 0xd8c4ca879b04fa 0x9d4050839280f7) (w 0xfcc22cc73d0727 0x9f4361810f00f6 0xd8c392870b039e 0x97c01b80970f4a)) (q (w 0xcaa03dc0010a56 0xa9c1f6835900ca 0x3f422c432b8986 0x41408686a90656) (w 0x73c13e86c300f6 0x1e6c1b187250e16 0x14ac12f8037012e 0x15e431540378002))) (q (q (w 0x101c221407b8f1e 0x1ee401b807a812f 0xa8c4ae40378002 0x2a5c4268aa480f7) (w 0x954143815f0bc6 0x43c050807b0476 0x23c36181cf0dd6 0x97e39e813708a2)) (q (w 0x36c07e835900e9 0x954558896500d6 0x284151807b01be 0x41408686a900ba) (w 0x1bac228873d04be 0x23c36187b90a56 0x26d4118829080d7 0x1e6c2268491143e)))) (q (q (q (w 0x1b0c3dc870b00d6 0x1ae0008725011e 0x10c203dc9b512b9 0x17a4338881706ee) (w 0xaba06dc2870bc6 0x8ec12a80db021a 0xfcc21180fd00f6 0x73c375810f0726)) (q (w 0x122c04786c30a56 0x1ee439e84510f4a 0x43440d828680f7 0x1aa411d835101b7) (w 0x26d4261832b0aa6 0x14ac1f9842301fa 0x37e295810f0726 0x1cf207ec1eb0391))) (q (q (w 0x1ac03d879b01be 0x1b0c3dc870b039e 0x43928037011e 0x1bc4421840680d7) (w 0x15e408e83e50886 0x23c361806b0f1e 0x439287b9006e 0x8f40d78072806f)) (q (w 0xec4179823b0486 0x4dc3d883af0776 0x10ba035c1cf06c6 0x1134116805b01f6) (w 0x23ac2718ac480b7 0x1ec4164812f08fe 0x28402d83af136a 0x160c375838b021e)))))) (q (q (q (q (q (w 0x2b7c3618557084e 0x1e6c39e8491089a 0x1d643d5846b00d6 0x1ae2ab84270b06) (w 0x197c21682d5031d 0x173c2ea826f0f9e 0x174c37983bb0762 0x9e41cf82670456)) (q (w 0x1e9424584d105ee 0x14dc1b183fb00d6 0x1ae0e787590f56 0x1ce08b84510dd9) (w 0x19e08b841300cd 0x1ee13589a70dad 0x1ec0338add0881 0x1cc4c285070a5a))) (q (q (w 0xf9405081170dd6 0x17ec0e182c480cf 0xe342db85b90bda 0x214c44c831102ae) (w 0x1f3c47a865f01e2 0x173c2ea884d03ae 0x9540fa807b0352 0x19c11d854704ba)) (q (w 0x14dc1b180d507ca 0x4dc235878f0dd6 0x73c246873d0142 0x1ac31587ab0eb2) (w 0x4392870b006e 0x1242d2815680cf 0xdf413f829f04ce 0x178c07881f902e6)))) (q (q (q (w 0x175c42688f510c2 0x220c0fa81070baa 0xd8c03386c3048a 0x73c246813708d6) (w 0x439280370e16 0x19e54f81f48093 0x57c4eb8a6b09cd 0x2fa039c47f0906)) (q (w 0x1cc39e407b85ba 0x6fc497862700f6 0x1b0c1f281130c56 0x1e3c2ab823b048a) (w 0x1c94385803700d6 0x1243cd8491089a 0x1f6430a407b8002 0xebc2a2837b08c6))) (q (q (w 0x4c204844081bf 0x189c3ad82a705b2 0x1cc16882c9144a 0x45c248844d0142) (w 0x18ac06f873d00e7 0x1e3c2ab836300f6 0x1c94385803700d6 0x1243cd8491089a)) (q (w 0x115441540498002 0x21a43f28887106a 0x12ec25c829f0356 0x22ec0c4885902aa) (w 0x1eac1b181370896 0x122c39281cf0eb2 0x1243d284d10e16 0x8ca03dc0370002))))) (q (q (q (q (w 0x81206fc53706c6 0x1f941c68835057a 0x1344245860b0f9e 0x1304306883481f7) (w 0x162c3028651079a 0x5c20afc2670a46 0x1944023858b02a6 0x13b415d84c105d2)) (q (w 0x170c44e865f071a 0x1a3c344868b0696 0xc540af8a010376 0x3ec1be837b0536) (w 0x914121823d01be 0x122c0e7853706c6 0x2b041c6415f89a2 0x9da0b8c7cf0fca))) (q (q (w 0xc540b885e10b9e 0x9e407d837d06f6 0x73c29b836301be 0x17c206fc4d10916) (w 0x19e26d8067026a 0x41c174805d0d51 0x29dc14382bb0696 0x1f3c32f85e3071a)) (q (w 0x1bcc2e785d5109a 0xc541db806704ce 0x3ec1be837b0536 0x1eac29b836304f2) (w 0x134424581cf0eb2 0xebc511802c80cf 0x45c1be837b062a 0xfcc20083ff040a)))) (q (q (q (w 0x1ec0af80df00ce 0x1243d2848b09a2 0x14dc1b1806b0f1e 0x1c9438587590f56) (w 0x302016c001006e 0xd141a38101040e 0x26d4164848308fe 0x113437580a100b6)) (q (w 0xe2c39e810f0922 0x109c2c1808f0d86 0xb4018879b0aae 0x439280370e16) (w 0x9e418980328063 0xfec01887a509a2 0x1c2c0e787ab06c6 0x4392802d006e))) (q (q (w 0x1f3c55c87c48063 0x2fc02381730b76 0x14a2019c3630142 0x11041ab83530142) (w 0x1bac019804787e6 0xce04786c3023a 0x1260e78137091a 0x1cf402480730f35)) (q (w 0xf9401b85570e16 0x23c36180310f1e 0x1260008725005a 0x1c8c33283f3062d) (w 0x3f445185bb0b86 0x122c0e78243047a 0x5b89a2 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9335173996571569872981),(1,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(11,10920940892388331790341),(14,140754199937076),(16,139654688350334),(22,9334863241594775707668),(24,9334863241595446812757),(25,2765598695305507936728026307618286988299632661),(27,9334863241597392969813),(28,12349341831),(35,614086269680293579476234903647),(36,9335092931778277204053),(37,67),(41,101165808361605),(42,959381083127947397),(45,20554820074739479129809042629821436383824267329540),(49,12349317265),(55,1153058405884919860),(56,1116985623434682453),(59,9187550532977523703905),(63,100067639189659),(65,118209446625427),(75,633902378285713624794440237216),(84,115461003124883),(89,122060220588167),(94,71335183677961894102368301),(98,55617340021338174053744692),(104,68010157747885589478375558),(105,67103426624814250410000526),(109,3579091732649117876241),(112,16711606429),(115,16644194441),(120,125732122554547016065908743),(122,9445881522747927412910),(123,68726255165481),(124,860291444757594268),(126,3300654586388159899675400504979053441456422916),(140,1013431976714698897),(144,4612235510914549547037),(145,107599010100151416810545193),(146,70427862038360933633769640),(147,12349513891),(150,124804368744580),(153,101167352037439),(157,274854729056008853637237784620),(164,810742502202318980),(165,1026924631305814181),(166,1026915284316102788),(167,1026919682362613892),(171,1324114368627269638),(176,819750800968704134),(177,1035923583082487942),(178,1035927981732978822),(180,886398317425758372751909134373),(181,9445872513899271258321),(183,67798091974239577311694488451628417072),(186,9408961004756541432034),(191,1769972931565568044),(193,1144019320927797421),(194,103915929854108),(195,11363649245956354228265),(196,33249445004553216441319460),(197,102266259734690),(198,1819512527668027441),(207,98967322140813),(209,999920074294010003),(216,105015844151461),(221,38387453524886736060530736),(234,97318457409577),(239,138001260150965),(243,8117414157133615865989),(252,1333121018595975206),(253,846777897297813668),(266,101717107875892),(272,12148088982),(279,1135011022027194523),(282,17114259637),(283,628949710622483078592865738907),(284,140204713124072),(288,1711436584052023325),(292,208915598884909),(294,11363433064927097757716),(296,6789217068525882196125),(297,1139514621721690274),(299,1148541614467629239),(304,138551150149807),(308,945882303675396962261567692846),(309,105015642783906),(310,77078245444448234050519202),(316,38387195225429859696451591),(317,13245334270802591015013),(321,37782658519625305644335121),(324,16711983287),(329,887298196832829572),(330,896305396087570564),(331,950348591616016516),(332,756685010740740136),(336,3099395315889445421062),(338,16712007861),(348,139653279031422),(353,1468220762757849094),(359,8523395679379461947524),(363,1035945575865442438),(365,38387896242240905932324934),(368,128106460807318),(381,923326993851793540),(383,210560637960240),(384,932334193106534532),(386,4686036001304657494064),(387,986377388634980484),(388,1062975421309026341),(389,119860593524899),(398,10537320593),(401,9187509973086106411105),(406,1387137825308483604),(407,32040223973969267557703701),(408,7748752081750438496603893685411872),(409,382845004546236437),(410,136901479891094),(420,1071978770998018193),(439,1139534415481462938),(441,981902380739747986),(457,9408965503957450809504),(464,126035128804232467466305562),(467,14429716625),(468,9482765988851544113330),(470,1148538865957093533),(507,119688342092277903713206338),(510,14093884496543895789647),(513,9408965508355497230498),(527,14430126287),(530,117110270566547),(539,1585320401322639377),(540,1157548814259126422),(551,15436906723),(557,107598382910851808959569961),(558,77380587629359780612243669),(559,1049447026616762533),(569,2109625644956859334816091282415654),(573,562996686222671901),(593,1657384043480219689),(598,1720444885033345118),(600,127557309087877),(601,77078319285482021759746270),(607,309517956961044677848063229998),(608,13429788191944442740780),(613,136904633983078),(614,138554371571884),(618,13577272069241694453807),(622,7748194942240954539450896461873196),(626,131407076245678),(627,139654017433774),(628,936835043887792261),(637,126035128849273411945013316),(640,8377090783555639093826377032065106),(653,495453140125728785),(657,1819524075560099884),(666,1144052860663316666),(668,881451091441421184915596673085),(669,208915598762076),(673,1044961022799683748),(687,136901479891080),(689,9335065932723052249140),(691,636378258401204875296668721302),(707,1751936540138848260),(710,1787965337157812228),(711,2150190460839210870385628521054212),(712,1823994134176776196),(713,1842008532686258180),(714,828762948898144406),(715,15385147558008749203476),(716,4612100396326377136148),(717,11400650838089163833364),(719,4686035998007800537158),(720,2435051291319650533380),(723,3350793),(724,3318029),(725,15089778950056423038980),(728,3318043),(729,3514653),(730,3547421),(735,3449129),(736,1927609368179417180),(737,3547433),(738,14352044320389790793794),(739,14499618272979467206722),(740,1783483730447679532),(741,1819512527466643500),(742,1842030525603495980),(744,125908847075461),(748,3547445),(751,1026900988382969956),(757,3547457),(759,3689691126247949647876),(764,3252551),(767,1139547060267884750),(768,14942340130748496445506),(769,14610298737421724516418),(771,954843394345042004),(772,1134987379439861884),(775,113260906021007),(783,3514711),(785,1143994578694602878),(786,963850593599782998),(788,100065357119620),(790,1035908187637710950),(795,140204444147890),(799,3449189),(804,3449191),(805,3481959),(809,136354743525417),(811,1008886589873487968),(814,33249445004553216239992870),(815,3481969),(816,136904701681848),(821,4612176960270029594628),(822,37782510954692559136620573),(824,126034354072493372836585513),(825,1139534415078375558),(828,138548934582325),(841,116010826244260),(845,981901280825409620),(851,15100993717),(853,4685936921015491215398),(864,945894393560854487196821405758),(868,12544348973408069525524),(869,51177427936563469212387987541813526534),(870,959367887847751827),(872,139104932864183),(874,71335183677961894102401192),(877,136354073264332),(878,8560320698774472654984),(880,17181909175),(883,15385147574503235821645),(884,1153061707440685216),(888,1153045214430617760),(892,16711999671),(893,15385147560759206117436),(900,13208422760010325221414),(906,11843372695856515293204),(913,15237582619218283315238),(918,4612068853535994019869),(925,1441205211233591313),(929,123709689569415),(930,136351724003460),(931,127008694296791),(932,563005482785480745),(934,119989023840511190087385094),(936,9445872513899271258316),(937,77380587633858430155210914),(938,1153060608130425045),(939,1148557008301703358),(941,136349240836228),(943,208924121587804),(945,1035926878865449012),(959,9298203974172413624516),(966,402911936794673563889425295793762731180036),(972,208915598762037),(982,11363649242107258052628),(990,12618036870511105556559),(991,76473782579684614330622005),(992,855785096552554646),(993,38388007008281438160666684),(994,1540282755446382614),(995,779213455983091866),(996,16711950505),(997,3416421),(999,3383639),(1000,3416445),(1001,13134568225872583925796),(1002,1134987379641188476),(1003,131401304367238),(1005,1720444884832018494),(1006,9445881521098660233422),(1007,1153061709319864540),(1008,15503909011),(1009,17114521810),(1010,3383679),(1011,3137917),(1012,175925887311904),(1013,98966516506685),(1014,123709488226454),(1015,14295908485),(1016,1661896990164557884),(1017,37783433363966486458892368),(1018,1148557009912430812),(1019,123707407384712),(1021,3121473),(1022,1013430876867526816),(1023,1148557009912299708),(1025,139100503318685),(1026,12415565864),(1027,1391681012522254396),(1028,9740317738225044078596),(1029,1148519072331514006),(1030,1148519072331612310),(1031,3416405),(1032,4685909891720541347860),(1033,1062975421309026473),(1034,7859263343234412232836),(1035,3514721),(1036,3579091739246187642912),(1038,14020097521897922011165),(1039,2629941),(1040,127008023134358),(1041,3121493),(1042,15101255890),(1043,139102516822221),(1046,1148541614467235975),(1047,7748766889280406320438367570681950),(1048,3121511),(1049,14765695181),(1050,1720444884026613847),(1051,1616862093402497118),(1052,3023207),(1053,16711614633),(1054,262470492037476332793191841836),(1055,103366442524819),(1056,14765711573),(1057,9445872512798215635040),(1058,824251100920053800),(1059,139102516822173),(1060,127557107761288),(1061,37783433354957087375491120),(1062,3416373),(1063,9371648620261259255829),(1064,140754199961781),(1066,25692699239112873404039188),(1067,122060220711095),(1068,257522057164249056065618214932),(1069,29319661241973535297241117),(1070,382835106928304134),(1071,16913375373),(1072,3514709),(1073,118210789007510),(1074,1139538264443338957),(1075,123709488152726),(1076,3383655),(1078,950360688727212182),(1080,828762947891413043),(1081,101165137272968),(1083,12645591728132),(1084,1720444884832018526),(1086,39034206437380),(1087,139648111247486),(1088,37782916823603376103587876),(1089,3726512548006781517844),(1090,38386973855493775927328800),(1091,1612358492500041798),(1092,14295867549),(1093,106389051217826614903808017),(1094,101165808402577),(1095,12349530272),(1097,16711622708),(1098,136903426252884),(1099,15101001864),(1101,1720444882952634415),(1103,9335083949869669654692),(1104,1153061709319880926),(1105,2150190453584585897409895756611588),(1106,8043748802220791185540),(1107,824257697989820468),(1108,940942028867007175288410308644),(1109,136901480063140),(1110,12618144956902162448454),(1111,139102919516317),(1113,37782326446705681365180436),(1114,107598235332395619655786537),(1116,314474552489432276285918773270),(1117,272378244514577812723161440294),(1118,10920927384338698674214),(1119,15385147554160458506269),(1120,125356540403821),(1121,68725651120160),(1123,1013431975909367965),(1124,1711436586065240109),(1125,14698602646),(1127,1711436586065633372),(1128,114860497212360430753120276),(1129,14765695045),(1130,119688268305299409180672066),(1131,1747442840008957956),(1132,1121523316177813670),(1133,257522056684620191652565516308),(1134,37783433282889047305846804),(1135,940942028867007175288410374204),(1136,123314344747336099095494722),(1137,1589831148581290032),(1138,32644834489262066062721056),(1139,101167217918125),(1140,1121500773102297238),(1142,9187519004480523124904),(1143,228702445502496),(1145,1135032458745290793),(1147,12987079838376353505309),(1149,9187519006129790566568),(1151,122060220833942),(1152,1441184868859117585),(1154,819740900598718549),(1155,14295908445),(1156,1711436586065690677),(1157,1031424932129947781),(1158,138548599619708),(1159,136901815623861),(1160,15790975927630359339028),(1161,16712007732),(1163,101167351988360),(1165,16712007863),(1167,12349341829),(1168,16711983288),(1169,60150848751903525773131908),(1170,139654017376430),(1172,33249445004553216240173104),(1173,138546921832500),(1174,16711999672),(1175,16644235396),(1176,569516195697485668369336287366),(1177,101166278246535),(1178,828761849185173637),(1179,13208422760010325221446),(1180,1153045214430601376),(1182,1153045214095081632),(1183,9482775003198496850098),(1184,1040432681274720431),(1185,1035944471051493460),(1187,1148541614467629206),(1188,14020088513048594579485),(1189,1387155418031472669),(1190,77380661434325732129390767),(1191,100617462079638),(1192,4685968442362444513312),(1193,38387195225416114324766752),(1194,13208364209916567396390),(1195,1148541614467727510),(1196,981897982156111924),(1197,828762947891413055),(1199,119860593524918),(1200,13577375654783514107952),(1201,1711437685778513980),(1203,123155436830816),(1205,117112082342021),(1206,114362363740231),(1207,138550680191037),(1208,16711606441),(1209,126035128867289459990429732),(1210,8744603462786767626394),(1211,130307430383781),(1213,15053020599039849799746),(1214,202317321011248),(1215,1153061709319692478),(1216,13208620927739778359397),(1217,936862535100989575),(1219,136354408882380),(1220,2576128491667288936085707345477676),(1222,13577375652584423555113),(1223,118211393142934),(1224,1711436584052031547),(1226,29319808824936074953621524),(1228,104465887019174),(1229,1135029716073300092),(1230,13134568226422474448964),(1231,210015244607582),(1233,122609976393854),(1234,959370087072440480),(1236,14093884489946423287870),(1237,127008023158934),(1238,118207567093831),(1241,981902380337037398),(1243,1008926177124515936),(1244,15101001911),(1245,886432171444096440866301599782),(1246,122408425186410819356295234),(1247,1135007168165814357),(1248,13614134027244725207072),(1249,1153061707239063735),(1250,13577299091390355341329),(1251,127008492937366),(1252,70126220951332925597876358),(1253,8560298179126598172808),(1254,8560316187478465282246),(1256,9482765981703577469109),(1258,1720444885033402462),(1259,139654017458350),(1260,1468220762757849127),(1261,1153045214564835488),(1263,38388006945228844958449744),(1264,810730955048255540),(1265,38388006945228844958466096),(1266,1121497472754827292),(1267,139104932864184),(1269,140204444491960),(1272,139103322153156),(1275,29319919527919614859411478),(1276,122060220809399),(1277,1657384043480358929),(1278,950348591616041092),(1279,486445940870971409),(1280,1720444883556876350),(1281,14429913248),(1282,8412544059460740776068),(1283,11363649242107862130708),(1284,108202698242201286250643463),(1285,136901480038575),(1286,10805313564),(1287,69520245219352135872135336),(1288,1121527164602982497),(1290,125908847075538),(1291,1603340847884836900),(1292,1148557008301703388),(1293,14765695109),(1294,995408230879887496),(1295,1148545463832297679),(1296,17114521813),(1298,10738647173),(1299,1116992775226917014),(1300,1067474069577007261),(1301,15369674962),(1302,262474119257666047147430658054),(1303,70126147096801536703266948),(1304,12349415574),(1305,9335178530960543547549),(1306,139102516387973),(1307,2039977),(1308,122060220833975),(1310,17181712591),(1311,1228945),(1313,139102651064525),(1314,17181909223),(1315,119687567288493311217205314),(1316,7231862353554427674757),(1317,140204444549345),(1318,17181909221),(1319,14130701413602044952646),(1320,114859316620739711664037924),(1321,140754200355045),(1322,1819512527668027438),(1324,1126024165750923445),(1325,16711999669),(1326,10738647175),(1327,1013431976714674336),(1328,15369732309),(1330,14765695123),(1331,13134550211474074664996),(1332,15369674899),(1334,114362498449541),(1335,123709958095056),(1336,17181909173),(1338,136904701313193),(1339,1657385142991847465),(1340,1711436585126035509),(1341,8191336257911895941255),(1342,1044962121573073041),(1343,15101255893),(1346,968375087236645000),(1347,122060489285782),(1348,86321730297992),(1349,136904835514468),(1350,8191322743814277611670),(1351,108314244595845),(1352,828762948696850579),(1353,123707407442070),(1354,175926021685289),(1356,140204713124024),(1358,10804756496),(1359,169878707732528),(1360,12349218952),(1361,2150190453584401461496005454520324),(1363,14899929286),(1365,8818399452329718177942),(1367,1139503068191457308),(1370,569519521387192253015926259862),(1371,1531274456680013892),(1375,1720444883556876379),(1377,51177427936563469212387985891740778502),(1379,13208693008427788361832),(1380,101167352160418),(1382,1117016417613070540),(1383,13208440781555660283974),(1385,12215050372),(1386,4665340484519262688118000264462368),(1387,1013431426018943123),(1388,123707407442056),(1389,8560325195776425787526),(1391,4685909891720541544477),(1392,936862535101046920),(1393,2535563671855448907461402672087084),(1396,8560329705973257265287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164429182ff1401 0x4c402381cf04f2 0x122c02d873d0066 0xf9408e80490f4a) (w 0x22436180310f1e 0xdc016808f0122 0x1bac3ac87ab06c6 0x438581cf0e4a)) (q (w 0x2041d58372805b 0xce0ee890a8063 0x22d201bc0a115a5 0x121c13d40478912) (w 0x16e02585a08093 0x342033c4870245 0x8742b3400b8016 0x1ce093859480d7))) (q (q (w 0x28b203dc3cb1165 0x129425f4081851a 0x37e146858e81a3 0x265207dc4a70275) (w 0x122445d412386ce 0x4ee2438188824f 0x3f20afc28b02dd 0x93c45f4017802e)) (q (w 0x57e4be815e81fb 0x20b7c57d1489 0xa2415c417194b6 0x253413a8a0e8313) (w 0x6240ee82190aee 0x224a0b8c1710002 0x88c54c418983d2 0x40b88741031f)))) (q (q (q (w 0x200c40889e482e3 0x86449641a98432 0x2b520d7c0010357 0x10b414d834b12da) (w 0xdec1be8a7700ba 0x146c30586590d22 0xd8c40884d10a02 0x18bc47b41bf87f6)) (q (w 0x12140df86bb0a02 0xd8c0d488030a32 0x6a614483fb0432 0x54453b883912a9) (w 0x243c5058252837f 0x6bc0d489e70dbe 0x5c4000821903ba 0x146c03186988353))) (q (q (w 0x122440886b109a2 0x2a2c152406387f6 0x1cdc0f4889300c6 0x224c4f3406394b6) (w 0x6a40f480630e66 0x1c02031c00102e2 0x1bdc55786d11022 0x5c400081e900c6)) (q (w 0x5c61128a7480c7 0x1e7a031ca3700c5 0x141c10941a98932 0x70e2048acc835f) (w 0xb403187ab00e1 0x75e28185528393 0x72440188110d85 0x1cf43c780630f72))))) (q (q (q (q (w 0x14417741eb80c6 0x81e4a087a4840b 0x18c39e86a70391 0x8d40e441eb83d6) (w 0x18e0f580630e7a 0x72621184df0691 0x7ae2ba82630e75 0x25a067c0cf01fd)) (q (w 0x10444ed40978de2 0x210c04b85ff01ff 0x1ca04bc78f0af2 0x8ae10f80010142) (w 0x41408d890513ed 0x17406180c7012a 0x122c268851b0d32 0xfec1b186f70e6e))) (q (q (w 0x1ccc52d82230e82 0x27da115c22b0002 0x42c1df888510fa 0x200c361808d010e) (w 0x1cf41fd806306c6 0x8ac3c787b9005a 0x18c0c7802c80c7 0x1cf411a802c810f)) (q (w 0x5d2031c08700c6 0x21e226848f09be 0x4031822313cd 0x23604786b08003) (w 0x23c35e41758e22 0x8ae04786ba831f 0x18c01686a70e79 0xb240e440018002)))) (q (q (q (w 0x18e1608876805b 0x20e4ca370001 0x60e487ab00e2 0x55a038c09f13c1) (w 0x6b40bf85b7005e 0x10d20abc23d0486 0xdb442341ad91c6 0x8b62d485ca8393)) (q (w 0x4a60958129041d 0x148c140818d0509 0x6360a888708257 0x104c118c06d0201) (w 0x113424885428467 0xa1c0e5852284ab 0x5f452a425d8502 0xa4a095c12b04ba))) (q (q (w 0xac4185800f0026 0x16b4049417d856e 0x1a52049c04b0b0e 0x1d212ec1cf03a6) (w 0x286c00a406980d2 0x19c212fc099013e 0x2a7c0c3426f91a6 0x7d40ed82a084ef)) (q (w 0xf541b5838284f3 0x9f61b5850e84f7 0xe22146c2450d61 0x14ac3ef8751064a) (w 0xa861ee845c8523 0xa12151c30b052d 0xdb44fe41c18382 0xabe50d8385017e)))))) (q (q (q (q (q (w 0xe2404f80990525 0x43c157ca1b055e 0x70613381c08573 0xae2162c8350c01) (w 0x85c56442b987d6 0x61c13c867085ab 0xcc421a4279826e 0x20216cc7e50f9e)) (q (w 0xd61c6838f006a 0x20d2040c21700e5 0x127417842dd89a2 0x2192179c2ab00be) (w 0x12742a142f78a12 0xc2e15c86b085ff 0xb5c00782f7104d 0xbcc13d82ed066e))) (q (q (w 0xa5a17bc2ab00be 0x15e414843118012 0xdac1d6429187ba 0x154c4bb82008627) (w 0x51c15b8466862b 0x1bac16a873c862f 0x42c086869085ab 0xa1c40f81868657)) (q (w 0x82a198c10b048a 0xc9418a434784c6 0xe24282850d1466 0x96e1f5825b108e) (w 0x139218ac67111dd 0x29c41043498682 0x874035851486cf 0x3dc3cb406b892a)))) (q (q (q (w 0x87c54c86610f5e 0x1ecc39c806b0e0e 0x1c82035c7390162 0x1df439c806b0356) (w 0x30a035c7a10f56 0x87c3d541ab80b2 0x2a643d543738e72 0x1eaa1bec7b306e6)) (q (w 0x20c43af439f93d6 0xaec0a883bd08ee 0x28e41cd8a8d0eda 0x1ebc05384a9094e) (w 0xdf41cf878b0842 0x1ce43d9806b06e6 0x127c383406b8efa 0xdce242897d039e))) (q (q (w 0x1e843ed8ac712b5 0xdf624284ab092a 0x2a3413183f30ac1 0x11e41cd439f8422) (w 0x15843ed83f30f42 0x1e5a1d5c4a70956 0x23a439088bd0512 0xe7c0a883ab04c6)) (q (w 0x1f941be8707039e 0x199432c85c310d2 0x29c253891b06e6 0xdce39c87ab043e) (w 0xdf60e7848b1251 0x1ae3be837300d5 0x24a1b9c49308fd 0x163430188d50772))))) (q (q (q (q (w 0xf3c1c240938096 0x6040c143ab86d6 0x113448484b50daa 0xc142f187370fa2) (w 0x1d0428f826304fe 0x1bdc07b8735039e 0x2a8c2458a088307 0x113441287370e62)) (q (w 0xdfc14d84650a12 0x13f427f812f026a 0x252c0fa8ac3065a 0x9fc43085d904ce) (w 0x178c32389110d02 0xf2c07e817512c6 0x73c35887390096 0x11a20bac0f70e6a))) (q (q (w 0x1d415b802710be 0x8cc03680b9006e 0x17ac14381070d32 0x10ec4b1895f0d02) (w 0x29841d783cf07b6 0x19e408b81750e5e 0x3dc39a81cf0d62 0x1d040c186f70e7e)) (q (w 0x89439f87330af6 0x19e4111821f0a22 0x2a8c0f640279126 0x10c0b0406d82da) (w 0x5aa0bac48108fe 0x60e1e8852d142a 0x110c1b780ed150d 0xdac0c140ed87a2)))) (q (q (q (w 0x3b43c041838ee2 0xf4421f81830002 0xf44526816a81db 0xf4421f80ed0a5a) (w 0x186116806081db 0x1c620b5c0430425 0xa5a0c1c7170002 0x102c4ed422d8962)) (q (w 0x26cc000869a8467 0x3b620280ec856f 0x1d5a189c3d70625 0x5a422b436f881a) (w 0x1a1c34487cb0c92 0x112c25684d113c6 0xe941f84169896e 0x1a5a1d2c389070e))) (q (q (w 0xa5c1ca43ad80ba 0x439743b7852a 0x195426043b98e62 0x1b6456443cd8b9a) (w 0x123c23243d7843e 0xffe144876887cb 0x9fa203cab50ec9 0x223434e427f848e)) (q (w 0x6ec4a88351020a 0x4c41a783cc8823 0x19640b68a7709da 0x54439181270b76) (w 0x98c13282670422 0x73c245876d0822 0xfcc1fd84068823 0x1d9c3ba89430822))))))) (q (q (q (q (q (q (w 0x1b643b986d11532 0x1dac1eb8717043e 0x101e4b886fd0df2 0x1bf420380f707fd) (w 0x2841eb871712e2 0xc2618481f487af 0x18a410f80370251 0x1bac00680070022)) (q (w 0x361ad88c6800f 0x114c1c483af0a81 0xf8c52f40118536 0xffe044874c8253) (w 0x5a2203c3db1271 0x276423741698912 0xf7c1c4441188e2 0x120452589248827))) (q (q (w 0x110a217c48f11b2 0x1fc42764431863e 0x12dc24384d10a3e 0x114e1e78442886b) (w 0x14fa22ac0a310cd 0x28c1cc4459876a 0x11760038297052a 0x120c23f81b909cd)) (q (w 0x11de24c877e88db 0x13ca23cc0f70bbd 0x11e224ac35103a2 0x4b415b860908ee) (w 0xbec180845d0526 0xe1a23cc007060e 0x11e40038293052e 0x17c17644798eb6)))) (q (q (q (w 0x11e414c86db093e 0xc0418382950526 0x145223cc00705f6 0x129e1b98493127e) (w 0x18b450b812f1155 0x18fc0ef8535094e 0x143c28e88cf0cf6 0x12dc314821903ba)) (q (w 0x4b436d84770bbe 0xc1c14b82950526 0x5400382fb0602 0x14d223bc53708f2) (w 0x18a20efc1df13d6 0x11e400a81df0432 0x77e00383070a6e 0x26dc0ef8a590c51))) (q (q (w 0x4b41c18607077a 0xc0418382970526 0x11e400a800705f6 0x4b63ad8477075e) (w 0x4b43048387056d 0xc1c22e82970526 0x4b600382fb0602 0x9f20efc4f70721)) (q (w 0xd64175427d8a62 0x52401182ea8527 0x1dfc23081a10642 0x26c052862485d7) (w 0xc06004812c85f7 0xc1e1ab87430026 0x1a21c1c57b0dd1 0x1fec3f4404d809a))))) (q (q (q (q (w 0xb244e640698a82 0x1f4452843918926 0x13e427f88dc88ef 0x24020f9c59b03e6) (w 0x213423b4479821a 0xa86150875488ef 0xa4171887f0185 0x88c53882a513a2)) (q (w 0x10f621e858085c7 0x26940fe850d070a 0x129e53882e30446 0x88c502843d1269) (w 0x129c0fb8a7105c6 0x188c21e803883ef 0x7dc0a38a2b06da 0x7de53882e30446))) (q (q (w 0x7dc1c4845f0a31 0x7de11184a7033a 0x504111887f1461 0x1ee4394877503ee) (w 0xb8e014838883ef 0x1d0221ec2ab145d 0x117e01180c30142 0x6a421ec43d1455)) (q (w 0x7a422f814f08a2 0x73c13f40218042 0x8601087b8829f 0x860108a370f71) (w 0x7da0d4c31f05e1 0xe52010c7750042 0xe6a0fbc47f068a 0x272213fc341068a)))) (q (q (q (w 0x43c0d1434595d2 0x39411780ea8347 0x92c083828681cb 0x10162028a86845f) (w 0x14e21f2c44d07c9 0x1424232445f89ea 0x119615584991456 0x205223fc3df0881)) (q (w 0xe40638385004a 0x9608e83df0826 0x172a209c7eb00d1 0xfc20e0c1c1137a) (w 0xeb2253c2f90606 0xb1c00444a9821a 0x1f411644ab914a 0x9fc0fb833b007e))) (q (q (w 0x284422688d908da 0xcec1c8403f859a 0x1f61b9846d05f2 0xfc38e848d1009) (w 0x7de39284850d9e 0x7dc38f848b1009 0x144c11c857d0e36 0x12140c187250a32)) (q (w 0xce418f895883ef 0x224c28b422d8746 0x2dc19b839a86e7 0xe8e20586f1087e) (w 0x1c42236c2890e21 0x28438844af9236 0x12fe50d81828963 0xc8422380bb0055)))))) (q (q (q (q (q (w 0x15340a583250652 0x141441240bb8aa2 0xe8c07689590176 0x15f428b8225097e) (w 0x1fb205dc72708da 0x60c0a5c233016e 0x145c05d83dd0ac6 0xdca05dc7270afa)) (q (w 0x15ec1b942338a22 0x1fac21a8729064b 0x2b64236871d039e 0x1c7c24f86f500b2) (w 0x8cc05d84af0926 0x10e428b40bb895e 0x224c05d8711114e 0x224c4538a928467))) (q (q (w 0xa82194c0bb0e22 0xca43f542a18afa 0x17402f825d086a 0x1ca42be87270e3e) (w 0x11b438e83730af6 0x97403887f684bb 0x24b412ec0bb1126 0xf7c1c88ad68653)) (q (w 0x8cc09481a30876 0x9c08e825d08da 0xdcc2be84270652 0x47452e80bb002a) (w 0x15f42138329004e 0x2ee05d807106e6 0x286a0d1c7ef00e1 0xd044ac82b30352)))) (q (q (q (w 0x14241b5834500ee 0x146448d80b90346 0x1c40b880bb0e36 0x8ce4ff86968353) (w 0x9761a184e9094d 0xb5a0d4c4930351 0xd44174869704ba 0x164002871b0696)) (q (w 0xd5457084e884bb 0x224c06342b380b2 0x25cc097802b01ba 0x1a5c0e884f30cb6) (w 0x14dc24384a70566 0x1641d784b70176 0xace16b8a1c81bb 0x16412e80dd12b2))) (q (q (w 0x14dc38f80bb000a 0xdac0d4838100e2 0x68c51b86f504be 0x68e02e8aa081bb) (w 0x1c441b681e50751 0x30c02c8051002a 0x1144235844f0962 0x20ec37a401d803a)) (q (w 0x224c00e872684bb 0x1c7c37c8710803b 0x1c9c0c1801d803a 0x1c9c2bb806f0716) (w 0x1c42037ca210e32 0x1bc0c1897f04ea 0x24da037c7270aee 0x1f941cd87db0576))))) (q (q (q (q (w 0x25442f083f310d2 0xfdc55f425f850a 0xca62fb85f90b8e 0x1c741e684990179) (w 0xca420884490896 0x13b41a7834d096a 0x21a43f2865f14ee 0x1c8438985e10bce)) (q (w 0x73c0b381f70002 0x1bc394872706ea 0x2a1c43284aa817b 0x1c741f984990736) (w 0x13d4224844b10f2 0x1c9c03787290d9e 0xaec4318212868b 0xdb6238846f02a2))) (q (q (w 0x65441e81c1157d 0x29dc276834f069a 0xd141b688690cb2 0x99413187210e26) (w 0x1ca40fb825f04ce 0x60c0e7806f050e 0x6541e641c18e4e 0x29dc276844b069e)) (q (w 0x1a2c324865f06da 0x2f414381c10d12 0x97c131826504ce 0x1ca4390871f0ec6) (w 0x1c4405881cf03ee 0x1c9c1ba818300de 0xfc284807c817b 0x2f424982cd1042)))) (q (q (q (w 0x1bc36787110162 0xfe39383750306 0xfe01f8a370de9 0x41408683a70d2d) (w 0x1c9c1ba8183007e 0x1f605d871a807f 0x12ac1cc403f807e 0xda452188ff0832)) (q (w 0x7438e40bd8162 0x148c1a682c4803b 0x12e425d84f10d16 0x255432e86590c96) (w 0x13441fd87230d56 0x229c43941838896 0x221c15d8055075a 0x1a5c50086890c92))) (q (q (w 0x4cc0dd834b06a2 0x1c4c390818302a2 0x1c4428c84990e3a 0x1c7c268848b07f6) (w 0x224c4f3871b125a 0x73c01f87170e4e 0x15603787290dea 0x1be38886cf0179)) (q (w 0x1c5c39380550e32 0x1bc3934055807e 0x72037c03f0e2e 0x127c037817105ee) (w 0x1c9c01f871700aa 0x2bc05583b6803b 0xca4208403f859e 0x1be43487e500ab)))))))) (q (q (q (q (q (q (q (w 0x2a1a057c031046d 0x2ec39241838146 0xe520e0c71b032b 0x12dc25141f786d2) (w 0xd2c24284990e3a 0x30a11bc725003a 0xa24172871d01ba 0xc7c18183ef1236)) (q (w 0x704213801d0a6e 0x1c9444987110716 0x31602e80c481bb 0x1bd433e865f046d) (w 0x1fac48d883b0a82 0xa2438e84b7018a 0x109c18f83af06be 0x374392801d0382))) (q (q (w 0x37639287111126 0xc0c19b81f707dd 0x60c4ac41f7863e 0x109c06e871903ee) (w 0x1c9400e85370382 0x1b0206ec31f045a 0x70626888690fca 0x222a0fbc3f3154d)) (q (w 0x28c51f422d86a2 0x1434104839c846f 0x97e02882e88413 0x1c92162c05913f9) (w 0x2b410742cf803a 0x20e427540ad83ca 0xbde29887dc85cb 0x15c43a981bd1141)))) (q (q (q (w 0x1f4446f41bd8a56 0xc6c30043298f96 0x14f429f84010a46 0x1a0441a89d50aba) (w 0x147c2e785d90fca 0xb661fd82d88637 0x482026c3590099 0x2a4449141218216)) (q (w 0xd160ee8033042e 0x9f626f827d001d 0x1ea0a1c143113d 0x118203dc47b011e) (w 0x43c0417d82fa 0xed41d0434d8ee2 0x78c0d8435f86ca 0xd960e6822e8363))) (q (q (w 0x60a17dc0a705f5 0x46c0f341838832 0xe0625283cc83cf 0x10ba03dc24f00f5) (w 0x213413c4391889a 0x3940ce80ea84f3 0x28a407240eb833e 0x3ae075846310be)) (q (w 0xde41bd853b065d 0x275c173419d8dce 0x124c03b82c909c6 0xb2628f88ce833f) (w 0x24f2026c0650099 0x33a173c40f0862 0x114a067c41b021e 0xc7c222432f8812))))) (q (q (q (q (w 0x87c4dc439d8886 0xe8e370873e8743 0xcd21d3c0a10e7d 0xcd61d3873f022e) (w 0x25821d3c8db10a9 0x4a425543a98916 0xdac1e78a148253 0x2cc2b4820c876b)) (q (w 0x124c28685111262 0xf3619a87b6876f 0x23cc3db82890e7d 0x160452243cf8e1a) (w 0xa4e153829287df 0x15c21fbc0590fa9 0x16a204c5310836 0x5cc02dc01708f2))) (q (q (w 0x1f2c2f585c301e2 0x299c04880890c86 0xe9e09b8363074e 0x48a02dc08900b5) (w 0xc0af85a31012 0x202444140038b26 0x238430085a714aa 0x175c430837b0762)) (q (w 0x16c00181db03e2 0x22f40b987bd02a6 0x178c2de86190cb6 0xa7c14e813706c6) (w 0x49a001c1cf074e 0x76455183b101f6 0x203c4268a0706f6 0x4dc3e587d30976)))) (q (q (q (w 0x5e00b806c80b7 0x16ec3e7885d0f89 0x2242c68a47002e 0x1f2c3e984bb00b6) (w 0x4dc1b18003109a 0x73c1d3829f053a 0x55416084728007 0x124c3d3844b0006)) (q (w 0x1edc3ae87af0f3a 0x73c1e68791079e 0x1edc001c4990e1a 0x214400e40179256) (w 0x155c2c0873f0f6e 0x1edc00183cd002e 0x5e10c85188007 0xc39f891b0f6d))) (q (q (w 0x24d2001c7b7146e 0x76486896b0a1a 0xbaa02dc0c1018e 0x1b622682550556) (w 0x3020afc2230f6d 0x1e4408b8897003a 0x57c02d401d82be 0x28c436683f680b7)) (q (w 0xacc1d241f18186 0x286c156892d094e 0x2dc04f801d084e 0x43c051890d016a) (w 0x57c0f887b700b6 0x1e0c0518220803b 0x16e00e87730006 0x30204fc1dd041d)))))) (q (q (q (q (q (w 0xdc44ab40b5814e 0xedc092409d813a 0x160439f80a703ba 0x88c19a805b0dde) (w 0xc3c182a514e2 0x763db801d0ee6 0x7fc11d812f1101 0x31a02dc4b703fa)) (q (w 0x74c11740b7875a 0x57e2e288d6824b 0x1c7c0ca853707dd 0x1f20f8c2cf0e4a) (w 0x1da03ec6af078a 0x2224286850904fa 0x299400a8493120e 0x1abc1d787171436))) (q (q (w 0x291200ac2cf078a 0x7c400a871b0af6 0x28fa00ac7250e3e 0x104a0d4c7170352) (w 0x8ca0f8c6af0216 0x540ca871b0352 0x1c9416784b7091a 0x77c2e040158e3e)) (q (w 0x13ec1bc861910c2 0xaec14d809506c6 0xbbc1788a890e32 0x7c434b83ad14fa) (w 0x2ec38d83bd06a2 0xb3c25b848d0696 0x1c7c39280150926 0x3740f38070812b)))) (q (q (q (w 0x12a434b82f1017e 0xa6c47289ff020a 0x7c42a0823b08be 0x2ec38d83bd1096) (w 0x196c3e887cb0926 0x12dc24681cf09e6 0x1c9400a8095059e 0x1f40f840158e3e)) (q (w 0xef41c4871680e3 0x224c062407d875e 0x27ec34b80710e22 0x1c6c24682cf096e) (w 0x7c2038c7250176 0x2da04ac6af078a 0x12dc04a86970236 0xb3c39280bb0e36))) (q (q (w 0x2ec38d807d13fe 0x1f2c4ce829b0e4a 0x12dc00a80710cb6 0x1c94449848d059e) (w 0x143a00ac4990e3a 0x205c16c407180fe 0x2ada03ec5e10bd2 0x5428c407f877a)) (q (w 0x56449825d1126 0x215a018c03100e1 0x5f2038c2d30816 0x12440364095898e) (w 0x1054089847e80db 0x2ee18182f6816f 0x57a00ac0150e49 0xefc3b9401f803e))))) (q (q (q (q (w 0x136088804c818b 0x7fa06ecacf10f1 0x4b2088c1dd042e 0x1f0a089c0390132) (w 0x97c096415f8a3e 0x4b20bec7e1059a 0x65651280bf00a2 0x201a0d4c417150d)) (q (w 0x20ca0efc24f0796 0xec17441e787b6 0xf1435a403b8086 0x8943304043877a) (w 0x118c15884cc83e3 0x524247844d07ca 0xc9c08280e48293 0x12d442f84cd00d2))) (q (q (w 0x39600a82470daa 0x1f1c23181a512e9 0x1ec35880e5021e 0x543978031077a) (w 0x257a018c6f70e7e 0xaac3bf4095812a 0x256226809505fa 0x52426683270ba1)) (q (w 0x159401880950daa 0x7c45298581010e 0x1ccc247844d00ee 0x4741ef80ea8063) (w 0x275c102816080ef 0x11340ba8391124a 0x21e529857b091e 0x133419380af01d1)))) (q (q (q (w 0x60413086d510be 0x9c08e8077010e 0x113401884270af6 0x7c43308a53091e) (w 0x7c447d86610312 0xdd447d83b88063 0x257a03bc03103e2 0xaac432819f04f6)) (q (w 0x1ccc2478239089a 0x1cbc52980310afa 0x3b2018c28900ee 0xad400440778afa) (w 0x25619a8790810f 0xa32057c9bd0255 0x115a072c2870572 0xcc413c84fd0972))) (q (q (w 0xbc15c86b1051a 0x1f2c2df81f902e6 0xdd424685e30bca 0x3dc39f81cf026e) (w 0x394085830a81d3 0x1c0b7873301d2 0x1bdc07b873f039e 0x224c018873502e2)) (q (w 0xe6405c89ca81cb 0x23b41668509072a 0x124c289857d046e 0x1bdc44980f70e7e) (w 0x1cc4018873502e2 0xc07b88928173 0x39439780b90002 0x5c437b80310e6a))))))) (q (q (q (q (q (q (w 0x1aea018c6f9125a 0x55c0b940b981ee 0x16f43f4828503f2 0x73c24681370bc6) (w 0x8f4132827681cb 0x3dc3c140e983b2 0x1f2c3e888a881d7 0x4542af40ed896e)) (q (w 0x1b24001412b80ba 0xf541c241498002 0x36e0e980da82af 0x3c009845d056d) (w 0x5861f083dd0012 0x3b20b7c0a3131d 0x1f4425b83290022 0x3b62bb81bc8023))) (q (q (w 0xc420b8c00f0601 0x5d61ab83530e86 0x1a4a0c4c0090545 0x5c20cfc38505c6) (w 0x6961f18ad707a6 0x622009c01302e1 0xfb4009400f801e 0xf9c009417187b2)) (q (w 0xc3c279418987aa 0x3fc0d241bd88b6 0xe5a07fc57b0706 0x1ba055c3710156) (w 0x233c3f98675069e 0x112c26884b7090e 0xb9402a406f8a3e 0xff403783c10852)))) (q (q (q (w 0x147c243844b095a 0x4ea02ac4d1096e 0x1be0e584bb0272 0xa9456d80050879) (w 0x12640188387058a 0x58a09cca690556 0x794106820f04e2 0x2b6a09dc8450532)) (q (w 0x1f9c16441d9855a 0x7f400a405580aa 0x7f6211823083e3 0x520b7c2c702dd) (w 0x91c2cc405b80b6 0x7860f0801483ff 0x2342102c2750811 0x362110c6150d02))) (q (q (w 0x8861e582210b6a 0x5209ec13d0029 0x86400a42238f82 0x80610080148433) (w 0x52101c2030029 0x85c00a41418282 0x7760ee8014842f 0x89a0a3c1470029)) (q (w 0x96400a422783d2 0x7ee0fd80148463 0x52039c0730029 0x8d400a42339156) (w 0x8de4738014846b 0x5211cc2530029 0x7a4517425184a2 0x9564a7801484a7))))) (q (q (q (q (w 0x612019c0330029 0x7a407c418583d2 0x96618b801481f3 0x5212ec2d50029) (w 0x7a4513425b84b6 0x98641f801484bf 0x52138c1e90825 0x50c00a4277868a)) (q (w 0x27e04f80148287 0x1b200ec01d0029 0x1a4c00a406d83d2 0x446088801483d3) (w 0x5200bc0170029 0x67c00a40818102 0x1dc4018876a802b 0x2be2f580ae833f))) (q (q (w 0x1a213dc9330c49 0x494354427d8496 0xa6638a87e8850b 0x2ea14ec353060d) (w 0x1034222829d0e8e 0xa7e1fd87228177 0x5f61668a6d02f9 0x12aa111c2170445)) (q (w 0x4b2151c3d107c2 0x44c06042a58196 0x40014113923e 0xab612789488007) (w 0x225c158c21f0e61 0x1cc436880ea8567 0xace02c82b281d7 0x1f243bc80eb0dfd)))) (q (q (q (w 0x1244c040eb8f02 0x5c3c1820f090a 0x1cc436882fb03ba 0x3ac44989eb0f0a) (w 0x1e0415980310ef6 0x91c03940178ef2 0x79408b827a8093 0xc14131820d0422)) (q (w 0x1cc417d821f0092 0x15ec3c18785039e 0x1dec37f8a4d0afa 0x1e0400b82b30062) (w 0x89424d85188093 0x5e3c080170092 0x1c22024ca370f01 0x3ae451852101f6))) (q (q (w 0x17a440b83c5086d 0x1adc08281cd045e 0x1bfc08a869f021e 0x3ee00b87770092) (w 0x6fa117c2b10f01 0x12143bc835109a2 0x77448d8289041e 0x1bfc00b87770142)) (q (w 0x1e1408a869f0092 0x3ec3c1822f1532 0x1cc43c080310ef6 0x12141a8898c837f) (w 0x1cc42f3891b0cbe 0x1e140df8245050e 0x3ec3c1822f1532 0x45435b869f039a)))))) (q (q (q (q (q (w 0xc43bd8105021e 0x1bfc00b87770f02 0x1e0410f888f0092 0x152c26640178e62) (w 0x3ee11380c28093 0x3ec0778227018d 0x119c0d3802a81f7 0x9b407d402b828a)) (q (w 0x27c42bf40fb8aea 0x126439e41458b06 0x29a416282ab05e2 0x3341f841a7800e) (w 0x28451e80d30206 0x1edc123830504c6 0x54414f40cd85f2 0x98c05085e10426))) (q (q (w 0x42c12289510fd2 0xfac3c786c307f6 0x13440e780cd0ce6 0x1e043d2870b0f72) (w 0x12141b5850d028a 0xac07d8a610686 0xb2c19f82950a12 0xbc424c84910682)) (q (w 0xb1417982ab05d2 0x1c282836914d2 0x12410040cd834e 0xac066814704b2) (w 0xbe4165829514c2 0xb1417485090a1a 0x1261558a69000e 0xec24c82770e79)))) (q (q (q (w 0x12441b4804905ae 0xb1415582e905e2 0x1e42066ca69000e 0x1f3c23b8783115a) (w 0x8414085e10bc6 0x89c109827504c6 0x119c082812f0cf2 0xf6c19380bf0186)) (q (w 0xdd41d783e907ce 0xaec24c83610a1a 0xda416b80410076 0xaac17482f10922) (w 0x3c0668007058a 0x1424534836b0092 0xfc201dca6105e6 0xec0ba8a61063e))) (q (q (w 0x1260038a6906d6 0x204c09f83210999 0xec28482ab05fe 0x11e423b85e2819b) (w 0x1ee2069c2470e16 0x119c25a89df0966 0x1b43d280d3025e 0xd5419b83390d52)) (q (w 0x3c3db878f0676 0xe244448139075e 0x142428282ab0092 0x1c01d81750696) (w 0x3341b48a6906d6 0x2619b80088093 0x29841768253063e 0xaac0668049090a))))) (q (q (q (q (w 0x29a400382c506d6 0x71426a40498076 0xc8419b800e80db 0xaac24e881305da) (w 0x1c162836b0a12 0x22066c03b14d2 0x1424176825310ca 0x34e0c483888013)) (q (w 0x1cf40a880a50089 0x11e42f285bf02da 0x141414b81d10f7e 0xfec4e084f0808b) (w 0x3ec3dc40a589a2 0x744022802b014a 0x1e9435486c30212 0xda400b870b0f1e))) (q (q (w 0xebc2848467025e 0xae282838907d6 0x1b0c08481d10149 0x1c2c3c787a50d52) (w 0x266439e4045802e 0xa7c4d4815104c6 0x3ee3f2850d09a2 0x17ac07d81eb0f71)) (q (w 0x74427986650cb2 0x1c2c3c787a50d52 0xce401584b5002e 0x34c19d833d06aa) (w 0x121424c849105be 0x141415580490012 0x5d41a582c506d2 0x29a41b580070076)))) (q (q (q (w 0x100c3dc4009819a 0xebc0a183eb008a 0x15b405287b88057 0xd2c0158585021a) (w 0x1e943c78017075e 0x124438586a903a2 0xcdc19c82ed090a 0x4e4007833b06aa)) (q (w 0x3340048a61063e 0xda4162803b02ea 0x1c282850906d6 0x4a004ca690556) (w 0xed41ed87431306 0x4b40288a150556 0x3e00487ef14d2 0xd92004c0091455))) (q (q (w 0x1040b5402b8bd6 0x5540a98ac28077 0x191c34084750bb2 0x134428f85970a7e) (w 0x29c0394041849e 0x55c0094045842e 0x1261b48827083e 0x176418d86811191)) (q (w 0xa7421f40cd8a3e 0x6ac028813a81a7 0xc410f80a10186 0x7b40c984ec81f7) (w 0x2932081c2430396 0x28c18e41098afa 0x4ee133889a8273 0x6720a1c4991225))))))))) (q (q (q (q (q (q (q (q (w 0xc1b1880f0fa2 0x51e21080ec828b 0x1bda0abc29d0ff9 0x77c4a540fb81f6) (w 0x21841bf84ff09ee 0x3ec385416b9222 0x5b62068a1881f7 0x4620b0c3d102c1)) (q (w 0x6142a8411986b6 0x221a07ac52b01ea 0x5443554175906e 0x6262908458830b) (w 0x1b120c9c9bf0e5d 0x1cba021c043018a 0x2bc33240c5920a 0x2be0e78a77035a))) (q (q (w 0x5aa0bac2c302e9 0x5ec07d416b811e 0x676053825482f7 0x1dc203fc07f0005) (w 0x13c07d41a787ae 0x6b628f82ac809f 0x3ea0dfc0090e69 0x3ea0e2c7c90e92)) (q (w 0x284040417782ee 0x105c20e80128103 0x1b4c15c83b88397 0x167c00141398272) (w 0x7ae01887dc83bf 0x1b201fc007007d 0xc412e406d8916 0x7e145801e83db)))) (q (q (q (w 0x6f206dc35101b5 0x93c0b541bd8972 0x80611280fa82d7 0x3ea09ec13d01f5) (w 0x127407d4225893e 0x94e24b80fa845f 0x3ea10ec21d01f5 0x15c07d405f80be)) (q (w 0x5060a080fa80af 0x3ea10dc21b01f5 0x56407d4215842a 0x5760ae80fa82b3) (w 0x3ea09fc13f01f5 0x5e407d415b82b6 0x58e0b3816281f7 0x12820a6c1670299))) (q (q (w 0x59c113417982ce 0x106245804082cf 0x7c2113c2010a31 0x4b212ac1dd042e) (w 0xef453c425982b6 0x17c05380c284bb 0x140ec42778436 0x834139816283b3)) (q (w 0x4b43f081e5015a 0x30c02c805f00a2 0xdc405440ad814e 0x7ac13f856c84f7) (w 0x58a0f5c4210146 0x5444dd40b38166 0x1f94417839f07e6 0x21b213fc4d110d2))))) (q (q (q (q (w 0x86c053836702ba 0x28044d681c0852b 0x50410141c18fca 0x87411285188283) (w 0x8340da8162852f 0x195c04d81e5041e 0x87c018805100b2 0x5ec0b2817680b3)) (q (w 0x83c0d880fa8137 0x79412c40fb8422 0x26a0b2c80d1016 0x2b6c54780290142) (w 0x804018838b000a 0x30a002c22500be 0x1402f820112ce 0x30c0508732800b))) (q (q (w 0xa402c87328053 0x87c3994005800a 0x13440664005800a 0x16002878e8053) (w 0x251a02cc0fb02ed 0x1c0b682a301de 0x4b204dc0bb06de 0x5ea027c04f00ae)) (q (w 0x7ea02bc19b0342 0x2ee10a8231027a 0x1a62066c0050eed 0x3ee35880ef8272) (w 0x11ba09cc21b1509 0x6a4009413d857e 0x27120b6c16f0146 0x15e404d417783a6)))) (q (q (q (w 0x17c10d89168137 0x7f4009417b821e 0x280a067c115019e 0x134c09e419b821e) (w 0x12f433584f50bde 0x1bec0c485410a7e 0x13a09ec7d1077a 0x9b2027c0c70132)) (q (w 0x2660c082731556 0x8342ba83490411 0x26628380990422 0x15d410981b902c5) (w 0x6dc0b1403b8076 0xe6c286803a818f 0x5f201dc0a713f2 0x2924152417d8536))) (q (q (w 0x7540cc819701c6 0x1d603c80750366 0xe4c0d7803d018d 0x88a01ec0a10202) (w 0x9d439f4079814e 0x38e11f8990818f 0x832067c0a1019d 0x2c404cc0070132)) (q (w 0x5760ae82108163 0x3b2077c0ef0e7d 0x2c20c0c7411346 0x1cfc3dd80c71336) (w 0x31e00381468163 0x1cf40a3c225044d 0x75c432419784ee 0x21043b841998986)))))) (q (q (q (q (q (w 0x3d426480f88343 0x3b43ff85770396 0x3b600380310fea 0x9ac0c581e30419) (w 0x69c0c940f5800e 0xebc29b83bd1082 0x62e1d781a081f3 0x90c11e85c30f19)) (q (w 0x73c02383150c86 0x9ec12f41938916 0x1b0c08780a3032a 0x2d20c5c18b077e) (w 0x132c35e41a1843e 0x21040cf8031077e 0x1cba0cfc18b075e 0x6a642081a787ae))) (q (q (w 0x6520d8c18b075e 0x266c08780a30156 0x155c2c083a28157 0x13c2055c4270156) (w 0xffc216860309a6 0x7e44be81550326 0x190c3e585c30cb6 0x2241dd83b1008e)) (q (w 0x73c02583770122 0x31c3cf40478916 0x21942858082818f 0x5bc0ca80130196) (w 0x1264457810f0146 0x2ac1d78047018e 0x2ae08781a08107 0x3bc0868351015d)))) (q (q (q (w 0x122c268806b0156 0x2be02583bb0716 0xa2404640838106 0x11e04180470456) (w 0xc439f821f0161 0x20c05581808107 0x281a041c007075e 0x19642ec87e504d2)) (q (w 0x25ec0dd8a770cca 0x2162046c1cf137a 0x176c046828f0516 0x54c2e585cd02fe) (w 0x112c074806f024e 0x73c268848b026e 0x20e0578082811b 0x23435d82890189))) (q (q (w 0x10c35f80ed0d8e 0xefc1dd80470106 0xebc0d883750762 0x67c0c580f9032e) (w 0x20e50681a0808f 0x11c06a80ab8e66 0x11540c18128815f 0x2c6003811d081e)) (q (w 0x103c06940af815e 0x9941338380818f 0x2a5412687ad0752 0x9fc2f085cf0cb2) (w 0x122c39980a7043e 0x1e4c122808f039e 0x3b40a380310f12 0x1ae41e483cb012a))))) (q (q (q (q (w 0x1dc06340cb875e 0x20c35840778afa 0xebc03b80950796 0x71435d40838196) (w 0x2bc04181a8818f 0x1cf2041c047075e 0x45c0ab40af814e 0x1e3c1d780af080a)) (q (w 0x262023c0470106 0x1014009408382ba 0x1c11c40af8fda 0x34e00382508197) (w 0xae2076c00704d5 0x1c15740ef800e 0x43600382c481f3 0x9205ec0070179))) (q (q (w 0xc640304007800e 0x35c06c82290036 0x71c2f185b30502 0x5ac07e891103a6) (w 0x9143d588c30e5a 0x19640bb401b8f6e 0x11a2012c4d104fe 0xa9c07a8057027e)) (q (w 0x121c02c879b02b2 0x1b6c3548025090a 0x29c0b788cb022a 0x26202bc21b00be) (w 0x15c3dc842104ea 0x29c3d2821b016a 0x252a02bc78f0e7a 0x2f41b6877109fa)))) (q (q (q (w 0x70440e82630f6e 0x16643480a709a2 0x9d43f185050075 0x1643dc803b8842) (w 0x17842f1884d0fa2 0x15c0e7848b050e 0x91408587a50e7a 0x2a9a02bc78f0d86)) (q (w 0x17c1298849130e 0xd2c0be4059859a 0xfcc047843306fe 0x26ac4e383610ee2) (w 0x29c1b3880f102e 0x1fa439e85e30bd2 0x42c122805700b2 0x15e36180470f1e))) (q (q (w 0x213426180870611 0xa1c44185e30f36 0x46428486a9020e 0x103c2ff89f9007e) (w 0x1c400981cf048a 0x1dc404780a7080a 0x414173403f94fe 0x23c01f857f0036)) (q (w 0x11c2ab8a7f0ee2 0x29c20280710026 0x103c2ff8a6e8037 0xfcc08b839c807f) (w 0x147c33a87e510f2 0xfc3db857f035a 0x98c141403f8aae 0x47c041879b0d52))))))) (q (q (q (q (q (q (w 0x4e410d822f020a 0xbc404d87b7081a 0xaa41ab8957021a 0x2bc416809d025a) (w 0xfc3dc803b014e 0x29fc3b880470f4a 0x2bc1ab87ed048a 0x95c3dc403b814e)) (q (w 0xec16682950036 0x6e36180570e7a 0x2fc028827b0eb5 0x28c39e810f144a) (w 0x9d4067401b8036 0x14ac2bb81ea8077 0x1cac02a8734807f 0x14940ba405180d6))) (q (q (w 0xffc4de808d05ea 0x43415386dc80ab 0x1f8c0b6850906e2 0xa24018873680af) (w 0x11e408580fa80b3 0x11bc32785eb0fd2 0x142422483990576 0x5bc0c1801310ca)) (q (w 0xa243a083230146 0x662030c48b0932 0x5bc0c1801302e2 0x1604030823b051a) (w 0x12645268289084e 0x254084873280c3 0x9a030c28900c2 0x14dc2c084270162)))) (q (q (q (w 0x1644908a4d00c2 0x6c24c8057028e 0x27940c787ac804f 0xc405e810f07ae) (w 0x414072884d043e 0x1e9c39b821f016a 0xc43d0879501ee 0x17f402a4057828e)) (q (w 0x17342e585c9034e 0x1cfc0a981551486 0x14403780e9024e 0x12c3a0873509a2) (w 0xc341c5806b039e 0x1e7c427888280a3 0x73c14385e104fe 0x9454e40558916))) (q (q (w 0x9608780a30d8e 0x2f43cf80671335 0xf5c13f87cb1472 0xa1c02a85e10bc6) (w 0x4140878025048a 0x4c028821f016a 0x73c051816f0306 0x960a380570916)) (q (w 0x1e7c0c3818d03f1 0x179413f884d0b7e 0x73c14385e10bc6 0x58403b40518916) (w 0xcd44f3857d0296 0x51c39a873301ee 0x11c00d8027004a 0x2544f380aa80ab))))) (q (q (q (q (w 0x4140288247048a 0x154053821f016a 0x9c02b8147004a 0x1cfa012c0470036) (w 0xfe39a80f7007e 0x51c01f821f0159 0x6e00d8027004a 0xb6a012c61f0f79)) (q (w 0x2da013c2bd0802 0x1ee201fc313053a 0x1f5a023c3bd1172 0x183c240848305a2) (w 0x146248844d143e 0x30a02ac0ef0d85 0x1cf4050805f0436 0x9bc244803480af))) (q (q (w 0xebc1e183b30f9e 0x17842f1807d09fe 0x73423c83311032 0xd6122810b07f6) (w 0x1e6c01a8a3f0d51 0x1eac56f87710012 0x15c00d87810f72 0x2fa01ac73d0142)) (q (w 0x1dc4212805781ce 0x7fa02cc10f0142 0x91c1de80470666 0x1b0c02c800303be) (w 0x1ee400d8781006a 0x6ac0b240358e7a 0x7a023c0a10436 0xc543e5865f037a)))) (q (q (q (w 0x220c32985e30bce 0x91402381cf0fd2 0x1643cd86c30216 0xd43d583750012) (w 0x1e041fc83f50e7a 0xa4c36d401f8036 0x124423e80e70d52 0x58c054847909be)) (q (w 0x6e4361879b0bc6 0x1ec07b814514f6 0x141428e8533035e 0x270c2b985710436) (w 0xef42c28247040a 0x7c3b8834d0006 0xfd41fc82750142 0x6c3c0842707e6))) (q (q (w 0x1cf200fc0350e7a 0x9e2023c035008e 0x6f40fc8173005e 0x179c3e585bf0cbe) (w 0x9143f485e30bca 0x4dc24681cf0216 0x3dc3db8055005f 0xdd4004879b008e)) (q (w 0x156085866c808f 0xd6402682a700e9 0x1aa402e80cf00ca 0x43c07b80db0f36) (w 0x154361827502f6 0x11c3b88003048e 0x6c3c08035003e 0x101c36d401f8e7a)))))) (q (q (q (q (q (w 0xd608b832f147a 0xd42bf83dd01f1 0xd600f878f022e 0x5aa023c92f04bd) (w 0x86c4dc404d8796 0x15600f878f0e7a 0x1dc2030c3dd0699 0xd32032c79b001e)) (q (w 0x2c02b4035806a 0x45c0508441053a 0x2e39e801f0f1e 0x111c2bf81e70699) (w 0x6c08b81c306ae 0x2e005801f0f1e 0x147c29f802b0d01 0xebc03087b7049e))) (q (q (w 0x15400d86c30016 0x1aa43dc801f0f1e 0x59c48f80468017 0x7c3c7811d00aa) (w 0xd340b380068057 0x7c3c7801b0f6e 0xd5c0e1400780aa 0x28f40d28443088e)) (q (w 0x47402c80010afe 0x7243a281948003 0xaa023c34d146a 0x1e0400580018002) (w 0x2e00f878f0036 0x1e9201ac01b0069 0xbc415d84910082 0x21841bf829b05d2)))) (q (q (q (w 0xd8c04783cb1222 0x1d243cd800f0ee2 0x1b0c01a87b7049e 0x1ee402a87ab0eb2) (w 0x1e3c1ae801b0f02 0x2e005805d003e 0x6c3db8047000d 0x6c0008780800f)) (q (w 0x6005801f0f1e 0x41c07b872d00c9 0x1e3c08b80970f6e 0x1540e88001003e) (w 0x1cf2005c6c30d52 0xbc41318491007a 0x1342f1829b029e 0x1e6c007877101fa))) (q (q (w 0x1b0c02a841501ee 0x25c3db805d06ba 0x43c7800b023e 0x14401e400b803e) (w 0xac05082750202 0x15420a80f70f36 0x2c08e80070002 0xea003c01f0f1e)) (q (w 0x2c20a802b001a 0x1c00f878f0002 0x1e00d80168003 0x17c0ec80370185) (w 0x6fc01782250402 0xc018801b0e5e 0x1e72005c001000e 0xa243cf400d8012))))) (q (q (q (q (w 0x260048794803f 0xaf41a781031079 0x374278826509f2 0x254c26882dd10f2) (w 0x267c09d80090916 0x213432f801f07f6 0x178c2f388690fca 0xbc0e787e90bc2)) (q (w 0xa5c122804b0062 0xae000800307ae 0xf5c00685770dc1 0x40158297005e) (w 0x1c005810b0006 0x640c885aa8017 0x7cc1a8834f12f6 0x23c42d81230442))) (q (q (w 0x2006c3c5049e 0x11944604019828e 0x178c23b812f0e5e 0x73c13887e90e5a) (w 0x2c1e28019049e 0x1e62015c10b0002 0x52400688610cfe 0x904075400d811e)) (q (w 0x122c43487d10a7e 0x12f400485e10bc6 0x230c042808b094a 0xa6413880f70fd2) (w 0xc400683d7052e 0x402583c5049e 0x42c015800b000e 0x25440a88132800f)))) (q (q (q (w 0x73c1fd84d1024e 0x1b1454c82970d8e 0x1aec10f80310d7a 0x2e414b40098512) (w 0x435882890012 0x26003801b0d6e 0x24195812b0d61 0x6c0668001000e)) (q (w 0x2620080d0800f 0x25400d82a10771 0x2e0008007084e 0x2c00386d10001) (w 0x1c0008427012a 0x71400787348017 0x2c000824f000e 0x3403d872e801b))) (q (q (w 0xe84000400d8016 0x31a006c00d000e 0x4358821d1242 0x34003800b048e) (w 0x2e414486b0800f 0x4006800b000e 0x43c02780c0800f 0x3607780068017)) (q (w 0x3439f80e10001 0x5c00181a7000e 0x2a006c01b0002 0x3840df400b8402) (w 0x1c000801901ee 0xaf416d400f801a 0xd8c1e38ae31312 0x69c000402b8a3e)))))))) (q (q (q (q (q (q (w 0xa2439b402f801e 0x2c07b80358f2a 0x18c1c6400b8062 0x208c071403b871e) (w 0x1b433580d100fe 0xec1fa842b0946 0x186432d87e90f7a 0x12c1b182470bc6)) (q (w 0x7fc04880890916 0x94335403b877a 0x1bec12e81890c9a 0xd8c12387d1027a) (w 0x7fc04480910076 0x2c00c80f70916 0x33400b802f077a 0x3400380010036))) (q (q (w 0x3dc01880348017 0x4d406f8a4e804b 0x13f40ed898909ba 0xa40f7832d03ea) (w 0x99c268848b0a3e 0x91c0e7830504ca 0xbc4c4835e805f 0x11bc06484bd0c8e)) (q (w 0x148c16085b106fa 0xcb427e81db0d96 0x99c268848b03de 0xa40e7830504ca) (w 0x1f440784029848e 0xac04981310492 0x147c02583c7004e 0x994133848b06c6)))) (q (q (q (w 0x22412381cf060a 0x241d440278122 0x1f9432f84ad05ba 0xa2004c6750cfa) (w 0x244b18799004e 0x94182826704ca 0x12c0e78247034e 0x3fc00f87408013)) (q (w 0x3dc00b8009023a 0x354000801b0032 0x2c007800d000e 0xdca003c0450003) (w 0x4b2004c0010b02 0x2e08d803900a6 0x3639e80010285 0x5a007c0011125))) (q (q (w 0x40f840198006 0x7e00082028037 0x772012c00103c1 0x403940278002) (w 0xae00082328053 0x8d2017c0011225 0x411b40358002 0xf600080ca8077)) (q (w 0xdca020c00101a5 0x401940458002 0x11e00081ec8067 0x982025c00104b5) (w 0x404f404d8002 0x146000805a809f 0x442029c00103d1 0x400e40558002))))) (q (q (q (q (w 0x15e0008216803b 0xc9202cc0010431 0x400a405b8002 0x17e0008080802b) (w 0x952030c0010339 0x40a040638002 0x19e00080ba80cb 0x44a000c00100f1)) (q (w 0x1b6007806b822e 0x1d14014406f8e7a 0xa24006803300ae 0xd43dc400d801a) (w 0x271c059804e8053 0x1cf2019c05700c2 0x4b2030c781000e 0x182026c04d00ca))) (q (q (w 0x3cc0194065828e 0x66a038c0a70002 0x2a9a039c061001e 0x1cd203ac0a305c2) (w 0x1940078a0300e2 0x61203bc00d00c2 0xcc027826307e6 0x7da000c0a70002)) (q (w 0x205c443822d0576 0x5dc32c866310d2 0x134424581150d32 0x1dc00080c50d62) (w 0x1142c08a030092 0x19400780730aae 0x1c39b400180c2 0x603080310002)))) (q (q (q (w 0x5c000805f0e65 0x1e006879a8003 0x5640ad803d0099 0x3b410540338436) (w 0x13608781128093 0x1434029803b0299 0x13e0068a1b070a 0x152400a40538a92)) (q (w 0xac01d801b029a 0x343708059004e 0xcc0338048802b 0x1cf4013821b0f6e) (w 0x11ac0bc81d88057 0x8c103800d0716 0x15c01d803d029a 0x9c00e806300aa))) (q (q (w 0x439e802b001a 0xe00080030ee2 0x6c11d834702bd 0x86c361804102b2) (w 0x12dc39e8121004e 0x147c00083fb000e 0x11c3d2401b8006 0x6c1fd800702d2)) (q (w 0x1b82001c0030002 0x3c39a806300a6 0x68c34c4007801a 0x13c1d780a506a2) (w 0x1cdc35881cf0216 0x12340258031002a 0x51c003800f001a 0x1e0008003003a)))))) (q (q (q (q (q (w 0x14dc2c080450005 0x1cba003c557000e 0x41c5801900be 0x14dc0044007800e) (w 0xe2ab8003000e 0x600180050001 0xe000805700d5 0x6001806f0001)) (q (w 0x51c001c73d0052 0x8ec097801e800f 0x12dc3e58011142e 0x6e02d8770802b) (w 0x8e000802100a9 0x7c02285490011 0x4010800f009e 0x7e00087b9000e))) (q (q (w 0x17451f81d9006d 0x4144b780688043 0x4b434c80390016 0x9432d87ef092a) (w 0x12dc02880150a1a 0x13c39b801d075e 0x3c24680311532 0x288406687350e7a)) (q (w 0x2e00f800d000e 0x123424580310f29 0x5600680070ca6 0x2e00580350045) (w 0x1ad4021810504f9 0x1dcc25b804d0226 0x1da43b388951532 0x1c00587710eea)))) (q (q (q (w 0x1ee2005c001001a 0x7200fc00100da 0xa1200ec00d0522 0x92c00885e30042) (w 0xfc3cd86c302f2 0x11ac53f801500b6 0x7c00e800d000e 0xb435440218016)) (q (w 0x92c00885e3024a 0x1e6c36187a50026 0xeac02d81e7007e 0x74010800d002a) (w 0x1dd2008c00b003e 0x400580110036 0x280c03887408017 0x40038003001e))) (q (q (w 0x3c03a802e8023 0x4600884210006 0x44a009c0270c6d 0x4c3cf400f801e) (w 0x400680030e6a 0x23044ff86988027 0x36005800d077a 0x45400680350011)) (q (w 0x140098489001e 0x4400c8537002e 0x1600580070006 0xc439b80350f51) (w 0x600280010006 0x806d0005 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h27 h28 h32 h44 h56 h58 h59 h64 h74 h76 h79 h100 h108 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1339 u74 74) u122 122),Z2399,Z3663⟩,⟨(R u65 Z450 65),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2642 u123 123),Z3879⟩,⟨(R u79 Z775 79),(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4025⟩,⟨(R u85 Z1060 85),Z2148,(R (R Z3314 u96 96) u120 120),(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R u76 Z1434 76),(R u79 Z2427 79),Z3724⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1734 u36 36),(R Z2695 u120 120),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),(R u57 Z3111 57),Z4044⟩,⟨(R u85 Z1109 85),Z2299,Z3351,Z4148⟩⟩,⟨⟨(R u65 Z129 65),Z1510,(R Z2483 u108 108),Z3780⟩,⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z1785,Z2778,Z3956⟩,⟨Z923,(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64),(R Z4064 u27 27)⟩,⟨(R u32 Z1187 32),Z2343,Z3512,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1548 u96 96),(R Z2588 u122 122),Z3830⟩,⟨Z717,(R u100 Z1854 100),Z2850,Z4001⟩,⟨Z983,Z2064,(R (R Z3236 u59 59) u64 64),Z4101⟩,⟨(R u121 Z1271 121),Z2369,Z3614,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1381,(R u79 Z2412 79),Z3670⟩,⟨Z469,Z1659,Z2651,Z3883⟩,⟨Z792,(R u101 Z1901 101),(R u121 Z2942 121),Z4029⟩,⟨(R u85 Z1073 85),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3318,Z4134⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1461 21),Z2437,Z3747⟩,⟨(R u79 Z550 79),(R u100 Z1751 100),(R u37 (R u21 Z2719 21) 37),(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),Z3129,Z4049⟩,⟨Z1129,(R u101 Z2317 101),Z3378,Z4153⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u32 Z1515 32),Z2488,Z3787⟩,⟨(R (R Z639 u5 5) u15 15),(R u100 Z1797 100),Z2799,Z3981⟩,⟨Z930,Z2009,Z3200,Z4084⟩,⟨Z1194,Z2347,Z3521,Z1194⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1579 u15 15) u27 27),(R Z2593 u122 122),Z3835⟩,⟨Z721,(R (R u100 Z1866 100) u108 108),(R u56 Z2875 56),(R Z4011 u60 60)⟩,⟨Z990,(R u121 Z2093 121),Z3247,Z4116⟩,⟨Z1288,Z2373,Z3618,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1392 u123 123),Z2416,Z3712⟩,⟨Z479,(R u37 (R u1 Z1678 1) 37),(R u100 Z2676 100),Z3896⟩,⟨(R u79 Z805 79),(R u37 Z1907 37),Z3096,(R Z4034 u27 27)⟩,⟨(R u21 Z1082 21),(R (R Z2194 u44 44) u59 59),Z3325,Z4139⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1482 85),(R (R Z2458 u44 44) u64 64),Z3759⟩,⟨(R u79 Z557 79),Z1755,(R u101 (R u85 Z2745 85) 101),(R Z3945 u27 27)⟩,⟨Z894,(R u37 Z1961 37),(R u121 Z3143 121),(R Z4055 u27 27)⟩,⟨(R u85 Z1157 85),Z2330,Z3447,Z4159⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1532,Z2541,Z3810⟩,⟨(R u79 Z657 79),(R u100 Z1801 100),(R u56 Z2811 56),(R Z3985 u27 27)⟩,⟨Z936,(R u56 Z2031 56),(R Z3207 u122 122),Z4088⟩,⟨(R u56 Z1201 56),Z2358,Z3564,(R u56 Z1201 56)⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1596 79),(R Z2616 u59 59),Z3868⟩,⟨(R u79 Z757 79),(R (R u100 Z1870 100) u108 108),(R (R u56 Z2884 56) u64 64),Z4015⟩,⟨(R Z1014 u28 28),(R u121 Z2106 121),(R Z3260 u123 123),(R Z4121 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2379,Z3635,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1424,(R u79 Z2421 79),Z3718⟩,⟨(R u79 (R u76 Z539 76) 79),(R u101 (R u65 Z1704 65) 101),(R u100 Z2687 100),(R Z3902 u27 27)⟩,⟨(R u79 Z812 79),(R u37 Z1912 37),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4040⟩,⟨(R u85 Z1104 85),(R (R Z2220 u108 108) u123 123),Z3333,Z4143⟩⟩,⟨⟨(R u65 Z116 65),Z1496,Z2471,Z3764⟩,⟨(R u76 Z599 76),Z1763,(R u56 Z2765 56),Z3952⟩,⟨Z901,(R u101 Z1986 101),Z3167,(R Z4059 u27 27)⟩,⟨(R u85 Z1168 85),Z2339,Z3505,(R Z4166 u60 60)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1544,(R Z2565 u58 58),Z3826⟩,⟨Z697,(R u100 Z1845 100),(R u56 Z2815 56),Z3996⟩,⟨Z967,(R u100 Z2050 100),Z3231,(R Z4097 u60 60)⟩,⟨(R u57 Z1242 57),Z2365,Z3570,(R u57 Z1242 57)⟩⟩,⟨⟨Z405,(R Z1601 u96 96),Z2630,Z3875⟩,⟨(R u79 Z766 79),(R u101 Z1889 101),(R u57 Z2925 57),Z4020⟩,⟨Z1040,(R (R Z2138 u44 44) u58 58),Z3293,Z4125⟩,⟨Z1325,Z2387,Z3645,Z1325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1340 u74 74) u122 122),(R Z2408 u15 15),Z3665⟩,⟨(R Z455 u74 74),(R (R u32 Z1630 32) u64 64),(R Z2644 u123 123),Z3880⟩,⟨(R u79 Z776 79),(R u101 Z1895 101),(R u121 Z2939 121),Z4026⟩,⟨(R u85 Z1062 85),(R (R Z2164 u108 108) u122 122),(R (R Z3315 u96 96) u120 120),Z4131⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1436 76),(R u79 Z2428 79),Z3735⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1735 u36 36),Z2700,Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R u57 Z3112 57),Z4045⟩,⟨(R u85 Z1110 85),(R u101 Z2304 101),Z3352,Z4149⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1511 32),(R Z2484 u108 108),Z3783⟩,⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z1787 u36 36),Z2796,(R Z3958 u60 60)⟩,⟨Z927,(R u101 Z1997 101),Z3187,Z4081⟩,⟨Z1188,Z2344,Z3515,Z1188⟩⟩,⟨⟨Z284,Z1553,(R Z2589 u122 122),Z3831⟩,⟨(R Z718 u74 74),(R u100 Z1860 100),Z2851,Z4002⟩,⟨Z985,(R u57 Z2067 57),(R Z3237 u59 59),Z4102⟩,⟨(R u121 Z1274 121),Z2370,Z3615,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1389 u123 123),Z2413,Z3707⟩,⟨Z476,(R u37 (R u1 Z1666 1) 37),(R u56 Z2654 56),Z3884⟩,⟨(R u32 Z793 32),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),(R Z4031 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,Z3319,Z4135⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1467 21),Z2444,Z3752⟩,⟨(R u79 Z551 79),(R u100 Z1752 100),(R u37 (R u21 Z2720 21) 37),Z3941⟩,⟨(R u85 (R u65 Z873 65) 85),Z1957,(R u121 Z3132 121),(R Z4051 u27 27)⟩,⟨(R u21 Z1130 21),(R u101 Z2320 101),Z3380,(R Z4156 u60 60)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1516 32),(R u57 Z2490 57),Z3789⟩,⟨(R u79 Z645 79),(R u100 Z1798 100),(R Z2802 u120 120),Z3982⟩,⟨Z931,Z2011,Z3204,Z4085⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2348,Z3524,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1591 79),Z2594,Z3854⟩,⟨(R Z723 u74 74),(R u100 Z1867 100),(R (R u56 Z2880 56) u64 64),(R Z4012 u60 60)⟩,⟨(R Z1010 u28 28),(R u121 Z2096 121),Z3257,Z4117⟩,⟨Z1305,Z2374,Z3619,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1393 u123 123),(R u79 Z2417 79),Z3713⟩,⟨(R Z481 u12 12),(R u101 (R u65 Z1692 65) 101),(R u100 Z2681 100),Z3898⟩,⟨(R u79 Z807 79),(R u37 Z1908 37),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4036⟩,⟨(R u21 Z1083 21),(R (R Z2195 u44 44) u59 59),Z3327,Z4140⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1487 85),(R Z2459 u64 64),Z3761⟩,⟨Z558,Z1756,(R u101 (R u85 Z2746 85) 101),Z3947⟩,⟨Z896,(R u37 Z1970 37),(R u121 Z3144 121),(R Z4056 u27 27)⟩,⟨(R u85 Z1158 85),Z2333,Z3456,Z4160⟩⟩,⟨⟨(R u76 Z178 76),Z1533,Z2560,Z3816⟩,⟨(R Z669 u69 69),Z1808,(R u56 Z2812 56),(R Z3986 u27 27)⟩,⟨Z943,(R u100 Z2042 100),(R Z3209 u122 122),Z4089⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2359,Z3566,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z400,Z1597,(R Z2618 u59 59),Z3871⟩,⟨(R u79 Z760 79),(R u37 Z1873 37),(R (R u56 Z2885 56) u64 64),Z4016⟩,⟨(R Z1015 u28 28),Z2112,(R Z3262 u123 123),Z4122⟩,⟨(R Z1313 u58 58),Z2382,Z3639,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u76 Z1428 76),(R u79 Z2424 79),Z3719⟩,⟨(R u76 Z541 76),Z1712,Z2688,Z3904⟩,⟨(R u76 Z814 76),(R u37 Z1913 37),(R (R Z3104 u108 108) u122 122),Z4041⟩,⟨(R u85 Z1106 85),(R (R Z2221 u108 108) u123 123),Z3337,(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2475,Z3775⟩,⟨(R u76 Z608 76),Z1765,(R u56 Z2766 56),Z3953⟩,⟨Z903,(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64),(R Z4060 u27 27)⟩,⟨(R u85 Z1169 85),Z2340,Z3508,Z4167⟩⟩,⟨⟨(R u76 Z184 76),Z1545,(R Z2567 u58 58),Z3827⟩,⟨Z705,(R u100 Z1847 100),Z2823,Z3998⟩,⟨Z970,Z2052,(R (R Z3232 u59 59) u64 64),(R Z4098 u60 60)⟩,⟨(R u57 Z1245 57),Z2366,Z3608,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1608 32),Z2636,Z3876⟩,⟨(R u79 Z771 79),(R u101 Z1890 101),(R u57 Z2926 57),Z4021⟩,⟨Z1041,(R (R Z2140 u44 44) u58 58),Z3296,Z4126⟩,⟨(R Z1336 u122 122),Z2388,Z3649,(R Z1336 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1369,Z2409,Z3666⟩,⟨Z465,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2647,Z3881⟩,⟨Z777,(R u101 Z1896 101),(R u121 Z2940 121),Z4027⟩,⟨(R u85 Z1066 85),(R (R (R Z2166 u74 74) u108 108) u122 122),(R (R Z3316 u96 96) u120 120),Z4132⟩⟩,⟨⟨(R u65 Z65 65),(R u76 Z1440 76),Z2429,Z3743⟩,⟨(R u76 Z546 76),(R u100 Z1749 100),(R u37 (R u21 Z2710 21) 37),Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),(R u57 Z3117 57),(R Z4047 u60 60)⟩,⟨(R u85 Z1111 85),(R u101 Z2307 101),Z3357,(R Z4151 u60 60)⟩⟩,⟨⟨Z139,(R u32 Z1512 32),(R Z2486 u108 108),Z3784⟩,⟨(R (R u76 Z616 76) u108 108),(R Z1788 u36 36),Z2797,Z3959⟩,⟨Z928,(R u101 Z1998 101),Z3198,Z4082⟩,⟨(R u56 Z1189 56),Z2345,Z3517,(R u56 Z1189 56)⟩⟩,⟨⟨Z288,(R u32 Z1557 32),(R Z2591 u122 122),Z3832⟩,⟨(R Z719 u74 74),(R u100 Z1863 100),(R Z2855 u120 120),Z4004⟩,⟨Z988,(R u57 Z2070 57),Z3239,Z4114⟩,⟨(R u121 Z1277 121),Z2371,Z3616,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1390 u123 123),Z2414,Z3708⟩,⟨Z477,(R u37 (R u1 Z1672 1) 37),(R u56 Z2660 56),Z3885⟩,⟨(R u32 Z797 32),Z1905,(R u121 Z2944 121),Z4032⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),Z3321,Z4136⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1475 85),Z2450,Z3756⟩,⟨Z554,(R u100 Z1753 100),(R u101 (R u85 Z2736 85) 101),Z3943⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u121 Z3137 121),(R Z4052 u27 27)⟩,⟨(R u21 Z1140 21),Z2325,Z3412,(R Z4157 u60 60)⟩⟩,⟨⟨(R u100 Z174 100),Z1517,(R u121 Z2516 121),Z3791⟩,⟨(R u79 Z647 79),(R u100 Z1799 100),(R Z2803 u120 120),Z3983⟩,⟨Z932,(R u56 Z2019 56),(R Z3205 u122 122),Z4086⟩,⟨(R u32 Z1199 32),Z2353,Z3525,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z335 79),Z1592,Z2613,Z3861⟩,⟨(R u79 Z751 79),(R (R u100 Z1868 100) u108 108),(R (R u56 Z2881 56) u64 64),Z4013⟩,⟨(R Z1011 u28 28),(R u121 Z2100 121),(R Z3258 u123 123),Z4118⟩,⟨(R (R Z1310 u28 28) u58 58),Z2375,Z3620,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1422,(R u79 Z2418 79),Z3715⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),Z2682,Z3900⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1910 37),(R (R Z3100 u122 122) u123 123),Z4037⟩,⟨(R u21 Z1085 21),(R (R Z2217 u108 108) u123 123),Z3328,Z4141⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R u76 Z596 76),Z1757,Z2753,Z3950⟩,⟨Z897,(R u37 Z1972 37),Z3155,(R Z4057 u27 27)⟩,⟨(R u85 Z1166 85),Z2335,Z3458,Z4161⟩⟩,⟨⟨(R u100 Z180 100),Z1536,(R Z2562 u58 58),Z3817⟩,⟨Z671,Z1811,(R u56 Z2813 56),Z3991⟩,⟨Z946,(R u100 Z2044 100),(R Z3210 u122 122),Z4090⟩,⟨(R (R Z1230 u96 96) u120 120),Z2361,Z3568,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z401,(R u79 Z1598 79),(R Z2619 u59 59),Z3873⟩,⟨(R u79 Z761 79),(R u37 Z1879 37),(R u57 Z2923 57),Z4017⟩,⟨Z1020,Z2117,(R Z3263 u123 123),Z4123⟩,⟨(R (R Z1314 u28 28) u58 58),Z2383,Z3641,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1429,Z2425,Z3721⟩,⟨(R u76 Z542 76),Z1729,(R u100 Z2689 100),Z3907⟩,⟨(R u76 Z816 76),(R u101 Z1932 101),Z3105,Z4042⟩,⟨(R u85 Z1107 85),(R Z2222 u123 123),Z3339,Z4146⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1501 32),Z2477,Z3776⟩,⟨(R u76 (R Z612 u74 74) 76),Z1782,(R u56 Z2767 56),Z3954⟩,⟨Z920,(R u101 Z1988 101),(R (R Z3180 u58 58) u64 64),(R (R Z4062 u27 27) u60 60)⟩,⟨(R u85 Z1170 85),Z2341,Z3509,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1546,Z2579,Z3828⟩,⟨Z712,(R u100 Z1848 100),Z2824,Z3999⟩,⟨Z971,(R u100 Z2055 100),(R (R Z3233 u59 59) u64 64),Z4099⟩,⟨(R u121 Z1265 121),Z2367,Z3611,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z447 65),(R u32 Z1609 32),Z2639,Z3877⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),(R u57 Z2927 57),Z4023⟩,⟨(R u21 Z1044 21),(R (R Z2141 u44 44) u58 58),Z3302,Z4127⟩,⟨(R (R Z1337 u74 74) u122 122),Z2390,Z3651,(R (R Z1337 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1372,Z2411,Z3668⟩,⟨Z466,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u56 Z2648 56),Z3882⟩,⟨(R u32 Z791 32),(R u101 Z1898 101),(R u121 Z2941 121),Z4028⟩,⟨(R u85 Z1068 85),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3317,Z4133⟩⟩,⟨⟨(R u65 Z67 65),(R Z1442 u96 96),Z2435,Z3746⟩,⟨(R u76 Z548 76),(R u100 Z1750 100),(R u37 (R u21 Z2716 21) 37),Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),(R u57 Z3118 57),Z4048⟩,⟨(R u85 Z1112 85),(R u101 Z2310 101),Z3359,Z4152⟩⟩,⟨⟨Z141,(R u32 Z1513 32),(R Z2487 u108 108),Z3786⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u100 Z1796 100),Z2798,Z3960⟩,⟨Z929,(R u101 Z2000 101),Z3199,Z4083⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2346,Z3519,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z293,(R u32 Z1562 32),(R Z2592 u122 122),Z3833⟩,⟨(R Z720 u74 74),(R (R u100 Z1865 100) u108 108),(R Z2856 u120 120),Z4008⟩,⟨Z989,(R u57 Z2076 57),Z3246,Z4115⟩,⟨Z1282,Z2372,Z3617,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1391 u123 123),(R u79 Z2415 79),Z3710⟩,⟨Z478,(R u37 (R u1 Z1677 1) 37),Z2675,Z3886⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4033⟩,⟨(R u21 Z1080 21),(R (R Z2193 u44 44) u59 59),Z3322,(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R u79 Z556 79),(R u100 Z1754 100),(R u101 (R u85 Z2742 85) 101),Z3944⟩,⟨Z883,(R u37 Z1960 37),(R u121 Z3138 121),(R Z4054 u27 27)⟩,⟨(R u85 Z1156 85),Z2329,Z3424,Z4158⟩⟩,⟨⟨(R u76 Z175 76),Z1519,Z2537,Z3792⟩,⟨(R u79 Z648 79),(R u100 Z1800 100),Z2806,Z3984⟩,⟨Z933,(R u56 Z2025 56),(R Z3206 u122 122),Z4087⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2356,Z3563,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u79 Z346 79),(R u79 Z1595 79),(R Z2615 u59 59),Z3866⟩,⟨(R u79 Z756 79),(R (R u100 Z1869 100) u108 108),(R (R u56 Z2883 56) u64 64),Z4014⟩,⟨(R Z1013 u28 28),(R u121 Z2102 121),(R Z3259 u123 123),Z4119⟩,⟨(R (R Z1311 u28 28) u58 58),Z2376,Z3632,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u76 Z1423 76),Z2420,Z3716⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u101 (R u65 Z1703 65) 101),(R u100 Z2683 100),Z3901⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1911 37),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4039⟩,⟨(R u85 Z1103 85),(R (R Z2219 u108 108) u123 123),Z3331,Z4142⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1493 85),(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨(R u76 Z597 76),Z1758,(R u56 Z2764 56),Z3951⟩,⟨Z898,(R u101 Z1985 101),Z3158,(R Z4058 u27 27)⟩,⟨(R u85 Z1167 85),Z2336,Z3500,(R Z4165 u60 60)⟩⟩,⟨⟨(R u76 Z181 76),Z1543,(R Z2563 u58 58),Z3823⟩,⟨Z694,Z1817,(R u56 Z2814 56),Z3992⟩,⟨(R Z962 u27 27),(R u100 Z2048 100),Z3211,Z4092⟩,⟨Z1235,Z2362,Z3569,Z1235⟩⟩,⟨⟨Z404,(R u79 Z1599 79),(R Z2620 u59 59),Z3874⟩,⟨(R u79 Z763 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),(R Z4018 u27 27)⟩,⟨Z1039,Z2135,Z3291,Z4124⟩,⟨Z1319,Z2385,Z3644,Z1319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u76 Z1430 76),(R u79 Z2426 79),Z3722⟩,⟨(R u79 (R u76 Z543 76) 79),Z1732,(R u100 Z2693 100),Z3908⟩,⟨(R u76 Z821 76),(R u101 Z1933 101),(R u57 Z3106 57),Z4043⟩,⟨(R u85 Z1108 85),(R u37 Z2278 37),Z3341,Z4147⟩⟩,⟨⟨(R u65 Z128 65),Z1507,(R Z2482 u108 108),Z3778⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1784,(R u56 Z2768 56),Z3955⟩,⟨Z922,(R u101 Z1995 101),(R (R Z3181 u58 58) u64 64),(R Z4063 u27 27)⟩,⟨(R u85 Z1171 85),Z2342,Z3510,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z1547 u96 96),Z2583,Z3829⟩,⟨Z713,(R u100 Z1850 100),Z2849,Z4000⟩,⟨Z980,(R Z2061 u120 120),(R (R Z3234 u59 59) u64 64),Z4100⟩,⟨(R u121 Z1268 121),Z2368,Z3613,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z449 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2641 u123 123),Z3878⟩,⟨(R u79 Z773 79),(R u101 Z1892 101),(R u57 Z2928 57),Z4024⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2142 u58 58),(R (R Z3312 u96 96) u120 120),Z4128⟩,⟨(R (R Z1338 u74 74) u122 122),Z2394,Z3661,(R (R Z1338 u74 74) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
