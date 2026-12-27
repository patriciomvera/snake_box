import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2752573 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 516155) (lf 7449976913) (lf 138549740404776)) (node (lf 5704491029) (lf 7315529805) (lf 3293443) (lf 16913358972)) (node (lf 8412490009117514285188) (lf 53332555816989) (lf 3293511) (lf 8412490009117514285188)) (node (lf 401455) (lf 59930162274341) (lf 3473789) (lf 401455))) (node (node (lf 4630683653) (lf 1597507) (lf 2089209) (lf 15302418532)) (node (lf 18790645768) (lf 5436465223) (lf 3490073) (lf 18790645768)) (node (lf 10920940892388331913224) (lf 139103053766869) (lf 3318163) (lf 10920940892388331913224)) (node (lf 33538661720085) (lf 13208364209916567142438) (lf 123154966773776) (lf 33538661720085))) (node (node (lf 2751602697) (lf 14295801989) (lf 8389615675) (lf 15772319828)) (node (lf 8117414157133615939732) (lf 5436448785) (lf 3195179) (lf 8117414157133615939732)) (node (lf 1053944579064430754) (lf 1576312652513886286) (lf 3424615) (lf 1053944579064430754)) (node (lf 136901614280873) (lf 136904835899561) (lf 15771861020) (lf 136901614280873))) (node (node (lf 9731956871) (lf 127557309087940) (lf 1720444884832075870) (lf 136354475212896)) (node (lf 29140078370853) (lf 121510330671253) (lf 3522875) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 193520556818524) (lf 3391859) (lf 8707709976289488437388)) (node (lf 8389107765) (lf 110016824868412175078228012) (lf 1925283) (lf 8389107765)))) (node (node (node (lf 1335431) (lf 8523341871) (lf 1657385143260479568) (lf 14362771508)) (node (lf 46732801187861) (lf 7315628109) (lf 3449251) (lf 139654620758136)) (node (lf 6912598055) (lf 68725987057749) (lf 3244363) (lf 6912598055)) (node (lf 3288670225) (lf 13134568226422339960868) (lf 3383707) (lf 3288670225))) (node (node (lf 10000375941) (lf 811075) (lf 2089175) (lf 1925187)) (node (lf 12550643867) (lf 7449731143) (lf 3522845) (lf 12550643867)) (node (lf 8560081976655523119240) (lf 139103322218709) (lf 3440993) (lf 8560081976655523119240)) (node (lf 1387141674136010772) (lf 66527500755045) (lf 136349106503696) (lf 1387141674136010772))) (node (node (lf 11342520455) (lf 179225630400578) (lf 2072701) (lf 15034138720)) (node (lf 999903581619568782) (lf 15101206733) (lf 3326251) (lf 999903581619568782)) (node (lf 7315267629) (lf 15101321435) (lf 3342701) (lf 7315267629)) (node (lf 8254890043) (lf 893035) (lf 11275624488) (lf 8254890043))) (node (node (lf 11745222791) (lf 127557309071496) (lf 1153061708313116862) (lf 15772450916)) (node (lf 55528088969221) (lf 120960574849172) (lf 3408193) (lf 55528088969221)) (node (lf 7449485359) (lf 141302345474257) (lf 3424633) (lf 7449485359)) (node (lf 68723570810909) (lf 1135037413930401964) (lf 17046683683) (lf 68723570810909)))) (node (node (node (lf 873787397950718084) (lf 17114325167) (lf 1657384043480219696) (lf 139650057355316)) (node (lf 117110136283283) (lf 14832738501) (lf 3178761) (lf 117110136283283)) (node (lf 127005338427527) (lf 68725987057693) (lf 3375445) (lf 127005338427527)) (node (lf 97318524493969) (lf 129757943210148) (lf 3506559) (lf 97318524493969))) (node (node (lf 13221666949) (lf 55531042086981) (lf 25233924200) (lf 16912449603)) (node (lf 981886983818403986) (lf 14966989007) (lf 3211559) (lf 981886983818403986)) (node (lf 10994736881380318609442) (lf 139103322218653) (lf 3539297) (lf 10994736881380318609442)) (node (lf 101167217803412) (lf 66527500754985) (lf 98966515908636) (lf 101167217803412))) (node (node (lf 1155085) (lf 14430036103) (lf 1711436585126035516) (lf 1925334)) (node (lf 15100813457) (lf 1744981) (lf 3424565) (lf 15100813457)) (node (lf 11879686309) (lf 15101321423) (lf 3342703) (lf 11879686309)) (node (lf 104466222637210) (lf 1941739) (lf 1597603) (lf 104466222637210))) (node (node (lf 7674638256168252850316) (lf 1679555) (lf 141304291852512) (lf 15435915366)) (node (lf 88255274378863047984037892) (lf 6376087635) (lf 3522881) (lf 88255274378863047984037892)) (node (lf 4228243471) (lf 1153045214564941984) (lf 3539321) (lf 4228243471)) (node (lf 139100906021021) (lf 7449927727) (lf 116559507521576) (lf 139100906021021)))) (node (node (node (lf 2483101701) (lf 21475344444) (lf 811091) (lf 1753283)) (node (lf 117110136283269) (lf 14832738445) (lf 3277077) (lf 117110136283269)) (node (lf 26940786647049) (lf 105181121531399715726917660) (lf 3490133) (lf 26940786647049)) (node (lf 434227) (lf 1892455) (lf 9664225296) (lf 434227))) (node (node (lf 891803995215036551) (lf 11953940561512599404548) (lf 17249018041) (lf 123159530176596)) (node (lf 10478164998020038557708) (lf 6510223439) (lf 3424553) (lf 10478164998020038557708)) (node (lf 1532079) (lf 139103053652125) (lf 3457381) (lf 1532079)) (node (lf 516147) (lf 8121032745) (lf 14362574876) (lf 516147))) (node (node (lf 95118293082253) (lf 13356277897) (lf 140754468700348) (lf 125359358771296)) (node (lf 417827) (lf 1531274456545771540) (lf 3359031) (lf 417827)) (node (lf 15906218149) (lf 14967038159) (lf 3457393) (lf 15906218149)) (node (lf 8389107771) (lf 7315693645) (lf 15033720928) (lf 8389107771))) (node (node (lf 10335977619) (lf 1053962173398220994) (lf 3195139) (lf 139653412798566)) (node (lf 99517145063557) (lf 122060556427418) (lf 3293509) (lf 99517145063557)) (node (lf 16040468655) (lf 6913040483) (lf 3375485) (lf 16040468655)) (node (lf 139100905906333) (lf 69826438291503) (lf 126455112319016) (lf 139100905906333))))) (node (node (node (node (lf 1335429) (lf 8523341883) (lf 7449976881) (lf 139649252048936)) (node (lf 3556941829) (lf 6241755205) (lf 3326211) (lf 17046683755)) (node (lf 1368103) (lf 68725718605909) (lf 3342663) (lf 1368103)) (node (lf 3288703017) (lf 13134568226422340206660) (lf 3506557) (lf 3288703017))) (node (node (lf 4630814725) (lf 565315) (lf 2040039) (lf 15435874371)) (node (lf 1269787) (lf 6376005711) (lf 3522841) (lf 1269787)) (node (lf 101716168319113) (lf 121510733455517) (lf 3342687) (lf 101716168319113)) (node (lf 1387141674136125476) (lf 1071984270166769830) (lf 125353990062096) (lf 1387141674136125476))) (node (node (lf 1188972292932182020) (lf 15369543813) (lf 8523833435) (lf 136353669906516)) (node (lf 8117414155484147122316) (lf 6510223377) (lf 3244331) (lf 8117414155484147122316)) (node (lf 1417261) (lf 1576329145188302926) (lf 3457383) (lf 1417261)) (node (lf 16644513960) (lf 15638241449) (lf 136349911810076) (lf 16644513960))) (node (node (lf 113809185431687) (lf 114362498449544) (lf 1720444884832075838) (lf 138553498501216)) (node (lf 55528357437477) (lf 14765695172) (lf 3277117) (lf 55528357437477)) (node (lf 1433647) (lf 1585320401457348688) (lf 3252619) (lf 1433647)) (node (lf 4094009373) (lf 139104127590605) (lf 16643981347) (lf 4094009373)))) (node (node (node (lf 1597575) (lf 8523341883) (lf 1657385143260479536) (lf 126455917625396)) (node (lf 10182981059645553156100) (lf 14832771277) (lf 3514795) (lf 139654889193596)) (node (lf 10847144907794660253730) (lf 53332555767837) (lf 3260747) (lf 10847144907794660253730)) (node (lf 401449) (lf 130307766132933) (lf 3408255) (lf 401449))) (node (node (lf 11074117765) (lf 1614019) (lf 1892567) (lf 1597547)) (node (lf 14698127515) (lf 7449862223) (lf 3178789) (lf 14698127515)) (node (lf 8560118009301034123400) (lf 123709890928797) (lf 3473761) (lf 8560118009301034123400)) (node (lf 103916265447573) (lf 57731273498665) (lf 139647641436176) (lf 103916265447573))) (node (node (lf 9731907717) (lf 14430101703) (lf 1711436586065690716) (lf 15302574180)) (node (lf 122058542678158) (lf 14027432081) (lf 3457327) (lf 122058542678158)) (node (lf 4094009381) (lf 123710025162959) (lf 3211631) (lf 4094009381)) (node (lf 4228341787) (lf 909419) (lf 12080930868) (lf 4228341787))) (node (node (lf 10035389090457605750792) (lf 745549) (lf 141304359002337) (lf 136354743648356)) (node (lf 55528894341157) (lf 14899929286) (lf 3440961) (lf 55528894341157)) (node (lf 4228243495) (lf 141302345474209) (lf 3449251) (lf 4228243495)) (node (lf 95509714816837451367415836) (lf 1957999) (lf 17046986878) (lf 95509714816837451367415836)))) (node (node (node (lf 1089541) (lf 139650796044462) (lf 1007715) (lf 14227767363)) (node (lf 99516339626117) (lf 15906480325) (lf 3293449) (lf 99516339626117)) (node (lf 1035923583015338118) (lf 68725718556749) (lf 3391829) (lf 1035923583015338118)) (node (lf 97318390276241) (lf 127558718357668) (lf 3539327) (lf 97318390276241))) (node (node (lf 7231862348606289805445) (lf 46734412128261) (lf 3080313) (lf 17046683715)) (node (lf 1286173) (lf 13893165199) (lf 3227943) (lf 1286173)) (node (lf 1433773) (lf 139103053717709) (lf 3375461) (lf 1433773)) (node (lf 103366241058964) (lf 8121032805) (lf 10469531676) (lf 103366241058964))) (node (node (lf 42333143965709) (lf 15503777927) (lf 141304224653501) (lf 16644751480)) (node (lf 123705863938193) (lf 46734814781461) (lf 3473717) (lf 123705863938193)) (node (lf 11879686285) (lf 17114603743) (lf 3375473) (lf 11879686285)) (node (lf 1548349) (lf 1958123) (lf 14228414548) (lf 1548349))) (node (node (lf 7674638256168252850312) (lf 1794253) (lf 141304157634784) (lf 15772467302)) (node (lf 88255274414894044026257412) (lf 8255168603) (lf 3547567) (lf 88255274414894044026257412)) (node (lf 7449600047) (lf 9445746397716005126304) (lf 3187075) (lf 7449600047)) (node (lf 103915996946589) (lf 8523735119) (lf 14362673192) (lf 103915996946589)))) (node (node (node (lf 4630585349) (lf 175926021685296) (lf 811059) (lf 15033172035)) (node (lf 810733704834072708) (lf 15906480269) (lf 3375385) (lf 810733704834072708)) (node (lf 10920940892388331929636) (lf 123709890978005) (lf 3539285) (lf 10920940892388331929636)) (node (lf 3959857203) (lf 13208364209916567371846) (lf 13087408144) (lf 3959857203))) (node (node (lf 1122313) (lf 14295867589) (lf 140754200363192) (lf 125358553464916)) (node (lf 121506572181645) (lf 5436465169) (lf 3457321) (lf 121506572181645)) (node (lf 1925295) (lf 1826911) (lf 3539301) (lf 1925295)) (node (lf 417831) (lf 15638257893) (lf 123155772080156) (lf 417831))) (node (node (lf 112710479126669) (lf 15638077639) (lf 139104060407996) (lf 126458870415456)) (node (lf 1351843) (lf 1531270608053633044) (lf 3408183) (lf 1351843)) (node (lf 12684992653) (lf 17114587351) (lf 3482023) (lf 12684992653)) (node (lf 68723570860061) (lf 7315693613) (lf 15302156388) (lf 68723570860061))) (node (node (lf 1220629) (lf 1679437) (lf 3227907) (lf 16643981419)) (node (lf 125906229469349) (lf 1810525) (lf 3342661) (lf 125906229469349)) (node (lf 16040583343) (lf 1876069) (lf 3391869) (lf 16040583343)) (node (lf 851282596235411612) (lf 110621361574202983892762670) (lf 11275165736) (lf 851282596235411612))))) (node (node (node (node (lf 1597573) (lf 516143) (lf 7449747505) (lf 12080144436)) (node (lf 5704425477) (lf 7315497029) (lf 3350935) (lf 17047576702)) (node (lf 3154452519) (lf 68725718605853) (lf 3162443) (lf 3154452519)) (node (lf 3288702993) (lf 13134568226422340206628) (lf 3539325) (lf 3288702993))) (node (node (lf 10000343173) (lf 581699) (lf 2040023) (lf 15436636262)) (node (lf 155037179543579) (lf 7449747535) (lf 3244315) (lf 155037179543579)) (node (lf 6789194545579406164104) (lf 139103053766813) (lf 3375457) (lf 6789194545579406164104)) (node (lf 1387141674136125460) (lf 1908841) (lf 126453501706256) (lf 1387141674136125460))) (node (node (lf 92918464454791) (lf 125908377182341) (lf 8523833403) (lf 138552693194836)) (node (lf 8117414157133615890572) (lf 15101206735) (lf 3260715) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 123710025195735) (lf 3539303) (lf 3288703013)) (node (lf 4228358203) (lf 16712016041) (lf 138548935098396) (lf 4228358203))) (node (node (lf 11745239183) (lf 127556637982856) (lf 1720444884831944766) (lf 139653010145376)) (node (lf 29139809902597) (lf 14765695124) (lf 3350935) (lf 29139809902597)) (node (lf 3288719399) (lf 193520556818512) (lf 3375481) (lf 3288719399)) (node (lf 8389107757) (lf 139104127590573) (lf 16644333688) (lf 8389107757)))) (node (node (node (lf 1335443) (lf 8523341871) (lf 1657385143260282928) (lf 15772057652)) (node (lf 99516339626131) (lf 15906513101) (lf 3547567) (lf 99516339626131)) (node (lf 96218610196615) (lf 68725987057741) (lf 3293515) (lf 96218610196615)) (node (lf 3288670225) (lf 130307497435301) (lf 3441023) (lf 3288670225))) (node (node (lf 13221601413) (lf 1630403) (lf 2039929) (lf 16643981379)) (node (lf 14698111123) (lf 6375989263) (lf 3227941) (lf 14698111123)) (node (lf 8560118009301034107016) (lf 139103322218701) (lf 3490145) (lf 8560118009301034107016)) (node (lf 103366442524836) (lf 8121032807) (lf 10940022812) (lf 103366442524836))) (node (node (lf 11342520453) (lf 13893165191) (lf 1711436586065690684) (lf 15436791910)) (node (lf 10805813393) (lf 15101206673) (lf 3375413) (lf 10805813393)) (node (lf 7315234853) (lf 140202833862871) (lf 3285391) (lf 7315234853)) (node (lf 94905178124558541550665754) (lf 876643) (lf 548899) (lf 94905178124558541550665754))) (node (node (lf 10035389090457605734408) (lf 745539) (lf 141304224751841) (lf 138553766936676)) (node (lf 55528894275589) (lf 1794139) (lf 3473729) (lf 55528894275589)) (node (lf 3154436111) (lf 1153045214564942032) (lf 3473785) (lf 3154436111)) (node (lf 103916399665309) (lf 8523735143) (lf 11274838056) (lf 103916399665309)))) (node (node (node (lf 872488965) (lf 4228358193) (lf 1007699) (lf 14228676692)) (node (lf 117108525670533) (lf 13758931085) (lf 3293453) (lf 117108525670533)) (node (lf 1384489) (lf 68725718556701) (lf 3424597) (lf 1384489)) (node (lf 97318457409704) (lf 129757741613220) (lf 10939924496) (lf 97318457409704))) (node (node (lf 13355786375) (lf 55531042021381) (lf 25233924200) (lf 17047249022)) (node (lf 10478164980977407000588) (lf 8781650092566125265038) (lf 3309863) (lf 10478164980977407000588)) (node (lf 1417379) (lf 121510330736797) (lf 3391845) (lf 1417379)) (node (lf 846777897163456660) (lf 7047258153) (lf 13087506460) (lf 846777897163456660))) (node (node (lf 9887797121270329483268) (lf 118211393151111) (lf 140754468831452) (lf 16913186940)) (node (lf 303139) (lf 51132995510293) (lf 3506485) (lf 303139)) (node (lf 12684992677) (lf 14967070935) (lf 3408241) (lf 12684992677)) (node (lf 4094124085) (lf 1941613) (lf 1753123) (lf 4094124085))) (node (node (lf 7674638256168252833928) (lf 1695939) (lf 3162371) (lf 136354877866086)) (node (lf 99517413531813) (lf 14832853147) (lf 3178821) (lf 99517413531813)) (node (lf 91277957943850287122137102) (lf 1153045214564843680) (lf 3219847) (lf 91277957943850287122137102)) (node (lf 139100905971885) (lf 8523735087) (lf 123156577386536) (lf 139100905971885)))) (node (node (node (lf 4630618117) (lf 21475344432) (lf 679987) (lf 15033983072)) (node (lf 954848892909928580) (lf 8707854109071898083468) (lf 3408153) (lf 954848892909928580)) (node (lf 10920940888539839889416) (lf 139103322218715) (lf 3277149) (lf 10920940888539839889416)) (node (lf 483379) (lf 13208364209916567371814) (lf 116557896908816) (lf 483379))) (node (node (lf 1140924421) (lf 15369609413) (lf 8523849851) (lf 126458065109076)) (node (lf 6936696433977169445004) (lf 6510223437) (lf 3522857) (lf 6936696433977169445004)) (node (lf 1532067) (lf 69825498701915) (lf 3359079) (lf 1532067)) (node (lf 516135) (lf 15638257833) (lf 125354795368476) (lf 516135))) (node (node (lf 918828891648401540) (lf 15637995657) (lf 1153060608667254972) (lf 15033262176)) (node (lf 1368227) (lf 12544200348022960848916) (lf 3473719) (lf 1368227)) (node (lf 15906349229) (lf 1843297) (lf 3539313) (lf 15906349229)) (node (lf 4094074925) (lf 8389501005) (lf 15436374118) (lf 4094074925))) (node (node (lf 1946329093) (lf 5436448837) (lf 3252619) (lf 16644923512)) (node (lf 125905424130181) (lf 53332555817045) (lf 3211591) (lf 125905424130181)) (node (lf 1450033) (lf 59930162520133) (lf 3416479) (lf 1450033)) (node (lf 1135011022429847708) (lf 140203773452463) (lf 15771959336) (lf 1135011022429847708))))) (node (node (node (node (lf 1204359) (lf 1040447) (lf 7047094321) (lf 13087703092)) (node (lf 5704687637) (lf 5167947789) (lf 3416479) (lf 138555109113976)) (node (lf 6912548903) (lf 53332555767885) (lf 3195211) (lf 6912548903)) (node (lf 401453) (lf 13134550210374361710628) (lf 3359103) (lf 401453))) (node (node (lf 13221568645) (lf 680003) (lf 2089191) (lf 876611)) (node (lf 10537361555) (lf 6375989319) (lf 3490077) (lf 10537361555)) (node (lf 8560118009301034123428) (lf 123709890928845) (lf 3408225) (lf 8560118009301034123428)) (node (lf 1387137825643986964) (lf 7047274597) (lf 15771762704) (lf 1387137825643986964))) (node (node (lf 9731907719) (lf 1630279) (lf 114248139091603012690067514) (lf 139652204838996)) (node (lf 122058542678170) (lf 14027448465) (lf 3309867) (lf 122058542678170)) (node (lf 4094042157) (lf 140202833862875) (lf 3309933) (lf 4094042157)) (node (lf 4094124083) (lf 1925227) (lf 139648446742556) (lf 4094124083))) (node (node (lf 13892722831) (lf 127557309087880) (lf 1720444884026638398) (lf 126459138850916)) (node (lf 55528894308389) (lf 14295793812) (lf 3375425) (lf 55528894308389)) (node (lf 4228259887) (lf 193520556802128) (lf 3408249) (lf 4228259887)) (node (lf 8389107741) (lf 1067481769849749676) (lf 16912769148) (lf 8389107741)))) (node (node (node (lf 1597587) (lf 17114325179) (lf 1657385142991847472) (lf 136351522422836)) (node (lf 117108525670547) (lf 14027432077) (lf 3383707) (lf 117108525670547)) (node (lf 127005338443943) (lf 53332555702301) (lf 3342667) (lf 127005338443943)) (node (lf 401425) (lf 129757943210180) (lf 3473791) (lf 401425))) (node (node (lf 11074183301) (lf 1613893) (lf 25233924200) (lf 16644595832)) (node (lf 14698373275) (lf 14027448519) (lf 3309861) (lf 14698373275)) (node (lf 385069) (lf 123709890863261) (lf 3514795) (lf 385069)) (node (lf 103366442524820) (lf 7047274537) (lf 92369446043676) (lf 103366442524820))) (node (node (lf 11342585993) (lf 15503909063) (lf 1711436586065559612) (lf 1753195)) (node (lf 15100813469) (lf 6107603027) (lf 3391797) (lf 15100813469)) (node (lf 7315365933) (lf 15101321431) (lf 3309935) (lf 7315365933)) (node (lf 12685107355) (lf 1007723) (lf 1335363) (lf 12685107355))) (node (node (lf 7674566190327676371080) (lf 12175328519692063703106) (lf 141304291885304) (lf 139653278580836)) (node (lf 88253503491431971867082756) (lf 6376104027) (lf 3506497) (lf 88253503491431971867082756)) (node (lf 7449468967) (lf 1013431976714698912) (lf 3506553) (lf 7449468967)) (node (lf 139100906021045) (lf 7449927759) (lf 13087604776) (lf 139100906021045)))) (node (node (node (lf 1409359877) (lf 175926021685296) (lf 1007667) (lf 1753155)) (node (lf 117110136348821) (lf 15906611405) (lf 3457297) (lf 117110136348821)) (node (lf 26940786663461) (lf 68725718491165) (lf 3473749) (lf 26940786663461)) (node (lf 97318457409680) (lf 1062977070777794724) (lf 92368640737296) (lf 97318457409680))) (node (node (lf 11208351879) (lf 11953868503918561476612) (lf 25233924200) (lf 14363033684)) (node (lf 10478164998020038606868) (lf 1712209) (lf 3326247) (lf 10478164998020038606868)) (node (lf 1433763) (lf 139103053717661) (lf 3424613) (lf 1433763)) (node (lf 4228276263) (lf 66527500738601) (lf 116558702215196) (lf 4228276263))) (node (node (lf 86321394720901) (lf 14027382981) (lf 140754468831420) (lf 17047404670)) (node (lf 319523) (lf 1531274456545771588) (lf 3522869) (lf 319523)) (node (lf 11611185293) (lf 17114587355) (lf 3441009) (lf 11611185293)) (node (lf 4094124061) (lf 8389501029) (lf 1753251) (lf 4094124061))) (node (node (lf 10403094675) (lf 1794243) (lf 3187075) (lf 138553901154406)) (node (lf 125905692598437) (lf 14967070875) (lf 3227973) (lf 125905692598437)) (node (lf 11879702671) (lf 1153045214430625952) (lf 3277179) (lf 11879702671)) (node (lf 139100905971869) (lf 69826438291535) (lf 125355600674856) (lf 139100905971869)))) (node (node (node (lf 2483200005) (lf 21475328048) (lf 1666398938913718322) (lf 15301640259)) (node (lf 172041) (lf 1695823) (lf 3424537) (lf 172041)) (node (lf 10920940892388331929608) (lf 123709890977949) (lf 3211615) (lf 10920940892388331929608)) (node (lf 1482805) (lf 13208337187768711561254) (lf 14362476560) (lf 1482805))) (node (node (lf 2751537157) (lf 15369674949) (lf 8389615707) (lf 14227955796)) (node (lf 8117288054694580748428) (lf 53331750395921) (lf 3162411) (lf 8117288054694580748428)) (node (lf 1925307) (lf 69825498701903) (lf 3408231) (lf 1925307)) (node (lf 170428463464486) (lf 16712016101) (lf 126454307012636) (lf 170428463464486))) (node (node (lf 918828892453707908) (lf 15638077577) (lf 2089087) (lf 15772418144)) (node (lf 1351717) (lf 1531274456545656852) (lf 3522871) (lf 1351717)) (node (lf 15906218125) (lf 53332690051153) (lf 3359091) (lf 15906218125)) (node (lf 4094074909) (lf 8389500973) (lf 1335403) (lf 4094074909))) (node (node (lf 3557007381) (lf 6241787981) (lf 3260675) (lf 16912449643)) (node (lf 125906229436549) (lf 68725987057755) (lf 3227975) (lf 125906229436549)) (node (lf 3288719401) (lf 55531981545509) (lf 3441021) (lf 3288719401)) (node (lf 1564735) (lf 1144045712696983726) (lf 136350717116456) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14a2223c3cf088d 0x1a3624f85298ad6 0xb5a347c43d08c9 0x1192348c44b082a) (w 0x15f429a4693882a 0x17234bc5550d2b 0x21c0d24295852a 0x136234dc1990d33)) (q (w 0x15f42bd44d98b12 0x1a7e1f684628d3b 0x15e4350c5890b0d 0xd2c12582ea8d47) (w 0x1a9e12082e68d4b 0x1a742aa46a98132 0x692355c4090896 0x1abe0ef86ad80fe))) (q (q (w 0x1592358c3790735 0x10cc359c5870b12 0x1ade1e2843a8d6b 0x141a35cc57d09d1) (w 0x162429246bb8aea 0x1afe1b286bd8b0e 0x123e247855f083d 0x157e23581f508b1)) (q (w 0x1842360c56b09a1 0x15f428946c38852 0x10ca363c5270d8b 0x14b2364c4890ad2) (w 0x1b3627786cb8a5e 0x1452367c6b9099d 0x8ec17145158ad6 0x3ec33481408477)))) (q (q (q (w 0xbaa07ac0db01ea 0x81c23246d184a2 0x1b560e086b68da7 0x116236bc58909cd) (w 0x136427346d988d6 0x1b7610e81bf0db7 0x5b60b8816d037d 0x116a0b8c199034d)) (q (w 0x1b8617d86df87aa 0x1084371c4250cad 0x1b9e2c485528dcb 0x122c25346e98a7a) (w 0x10cc245856e894f 0x1484286452d8a5a 0x1bae098826f098e 0x1322376c091035d))) (q (q (w 0x159a264c131090a 0x10cc377c4cf0afa 0x1162379c1710de3 0xcdc17246f583ee) (w 0x1be62be84ce8def 0x17962f2862f0021 0x87a317c6d70b0d 0x14bc28c46d78d9e)) (q (w 0x1bf61ea845c8df7 0x13ac37fc56b0ad1 0x874381c4310e03 0x1c1e36285668e0b) (w 0x14f2384c43305b6 0x110c232453d8b12 0x1c2e20e82da8b13 0x1b62263c4c70261))))) (q (q (q (q (w 0x1b9c2c3470d8652 0x1bd2373c4630b0f 0x1c1c217470f8662 0x1c46317869e8e0f) (w 0x15fa36dc6db0431 0x113c0d286c18d82 0x1c4e03f831103d2 0x113a38ac56b0afd)) (q (w 0x1b5c0d447178d82 0x113a36bc0e70316 0x1b3c0d247198622 0x1c760c5821e8e37) (w 0x1c7e15b803b04d1 0x6fa390c207037d 0x15ea36dc2070db6 0x1c9610c87238d72))) (q (q (w 0x692393c23f0725 0x158c23d4729883a 0x1cb600084c30e57 0xe3c1c9815907d1) (w 0x7d60fa81408e5f 0x7d2398c56b0971 0x1cac28441ef83de 0x68a0fac26f0002)) (q (w 0x158c284472b8332 0x1cd620983848e67 0xbe236ec2070db9 0x87239bc0ab064a) (w 0x106c0df4739840e 0x1cf60cc81be8e77 0x7c60f881f90281 0xe0a241c4850905)))) (q (q (q (w 0x144c29a82d70832 0x10f42254485890e 0x1cfe103873c8a6b 0x69a3a0c41905b5) (w 0x1b3410c474381be 0x7840d2474586c2 0x1c96392844e8e8f 0x1d260d286cf0431)) (q (w 0x78410f87230899 0x1d361ef844c8e97 0x128a3a7c4030899 0xf5c3a544a3891a) (w 0xb0c1b2474b8316 0x1d4e1eb844a8ea3 0x15fa3aac2b706cd 0x8bc22582df0a2a))) (q (q (w 0x14561c8839307aa 0x1d5e227841505b1 0x1224245857f0a32 0x78434d84d109aa) (w 0x2244c0870612 0x31a23dc47d08f6 0x14a425c447d8152 0x12e624684bc8917)) (q (w 0x5c225ec48d09bd 0x123426b4171810e 0x135e3968130891b 0x4c226fc3d50895) (w 0x104c1c144c38986 0x1426284826e8a33 0x7ce0f981ed0281 0x113a294c72308a1)))))) (q (q (q (q (q (w 0x15ec16b872d882a 0x15623acc4870a26 0x104429585598ab6 0x2ac17c475b86ce) (w 0x1c2c0d3435786ae 0x1d7604381a68e17 0x11920e8c0a903a1 0x23afc721082e)) (q (w 0xb6223ac47708ea 0x156c25d44778616 0x1d8618583608977 0x127a3b1c1e7089d) (w 0x1074390449f8ad6 0x144e35c85128ecb 0x1c9235cc2450725 0x11323b3c43d040e))) (q (q (w 0x20c050476983c2 0x69420b844e8ed7 0x121c267857b0edb 0x160c26a876c890f) (w 0x13563668366899f 0x15ee13786bb0a3d 0x62410f46bb8686 0x1b3621e86d28313)) (q (w 0xe423b7c34f06dd 0xba23b8c3930526 0xf541c84773845e 0x1dde0f3821e8eeb) (w 0x1346268871508a1 0x69c20dc41b0709 0x1b9e373840a8ef3 0x11823bdc06500e5)))) (q (q (q (w 0xc5416c477d87da 0x1e062b5858c8eff 0x6d23c1c7150a6d 0x15ac2ab478581be) (w 0xe742a0840b0aaf 0x1a5e34b840a8f0f 0xdda3c4c4130735 0x14da3c5c32d0592)) (q (w 0x1e042a045378ad6 0x150e2ad85428f03 0xdc23c6c34f06e9 0x11323c7c345063e) (w 0x156c29c479187ae 0x1c5638a85688a73 0x10ba3c9c42f089e 0x1e5634786b38d66))) (q (q (w 0x18f23c2c07b0f09 0x120c000479787da 0x1e661a682ea8907 0x7f23cdc06100e5) (w 0x18bc23341398272 0x1e7e1bc839c8f3b 0x15a2383c7070efd 0xfb420545578aae)) (q (w 0x13c627984f08ad3 0x113a3d0c379073d 0x19c15a47a3887a 0x1e9e3c084668f4b) (w 0xb922a0c56b0a81 0xabc134456b8652 0x1ea621e8462855f 0x1eae21987010439))))) (q (q (q (q (w 0x1eb633b81e70b7d 0x8e4137873309ed 0xac0ab81008e67 0xb601682948057) (w 0xffa015c0db0055 0x374089415787a6 0x44e1e883e681bb 0x40214ac3d107d1)) (q (w 0xf241f0410181b6 0x42e06b810a87a7 0x92211cc2230471 0x3540774249844a) (w 0x8de111823681df 0x3c21f0c3cb07f5 0x35407940f181aa 0xf9e240800081e7))) (q (q (w 0x21f4c4790001 0x12fc098400188fe 0xffe260813087f7 0x5d2098c4c50261) (w 0x13840e641758996 0x11e6282826e839b 0x9ba23fc50704dd 0x143413744818a16)) (q (w 0x9be287826e897f 0x111a20fc561083d 0x15f420f44478aee 0x125e2ad8496883f) (w 0x12820bac55b02e9 0x13cc25444a18a5e 0x73627981cc8953 0x11e21fdc57307f5)))) (q (q (q (w 0x15d41f444798ae6 0xffe2ba83fe87d3 0x12b223fc57508fd 0x158c25944ad8ac6) (w 0x13062b184f68967 0x2262c56309fd 0x153409840018a9a 0x12062a684808263)) (q (w 0x1252249c5210925 0x148427c44958a42 0x138629085008997 0x12fa1f3c52107cd) (w 0x139425b44bf8a42 0x9d613a8010896f 0x42115c22b0021 0x88400844e58c56))) (q (q (w 0x8b611680108443 0x42138c2710021 0x17bc008427784ee 0x13de310801089e7) (w 0x4227cc6150021 0x186400844ff8c6a 0x141631280108a03 0x42283c61d0021)) (q (w 0x166c008450b8c0e 0x462da80108a1b 0x9e2007c00f04f1 0x1413c450f8ba2) (w 0x2e0058278800b 0x139213cc5e10a1d 0x173c11044e58bbe 0x13ce2e484f28443))))))) (q (q (q (q (q (q (w 0x13e227bc5db09ed 0x17ac27f44f98ba6 0x14062eb850089ff 0x141a282c5dd0a09) (w 0x172c28545078bb2 0x14362ca850c8a17 0x1de2008c5ad0021 0xf541ca450f81ce)) (q (w 0x87a297c4510a43 0x66c26b454d8e06 0x2c00785e48ab7 0xe122b0c67d000a) (w 0x87c20984e90d2a 0xed407383d70e96 0x15ce24384e88ac7 0x2240ef8315043e))) (q (q (w 0x44c0ae84588aeb 0x15f637781a48aef 0x165621887010431 0x1c122cdc3ed0c15) (w 0x3e40d845b5831e 0x17861d9863a8ba3 0x16c60f081e70b61 0x10ca2bbc57708a9)) (q (w 0x14e41c245ef8e02 0x7842b144d389a6 0x111436945638316 0x185627a82368c0f) (w 0xe141c1847901d2 0x187627887388c33 0x1a741c284130895 0x10a434446218d2a)))) (q (q (q (w 0x7d616781f48c4b 0x18ae1ec82bd0eb5 0x6b414b81590225 0x102a0acc45708b2) (w 0x74c0ac463587d6 0x15c4278818b043e 0x11c20acc5e1086e 0x1c0e1ae87018852)) (q (w 0xac090803b00e9 0xe723a5c11501be 0x1d6e1bc83ed020e 0x566321870302b1) (w 0x9ba2c4c33d0b11 0x120c381c2b9057a 0xac0d947798b12 0xf64204402b818a))) (q (q (w 0x1ec603e80a08f5f 0x10423d9c1070f3d 0x70a370c3670dc2 0x18dc0ac87b5822a) (w 0x6f60de811e82b3 0x1ede1e483cb0815 0x35606b80d50235 0x1e239bc3550e6d)) (q (w 0x1eee04687b9814e 0xf4a0dec4b90379 0xb5a2a3c4bf0a8e 0x484074838103ea) (w 0x28404284828f7b 0x1f0601f84828f7f 0xcfc13747bf8f7e 0x1c0c1b38365060e))))) (q (q (q (q (w 0x1af41b047c38f7e 0xbf419e85890f8b 0xf641f9826e8f8f 0x15643e4c411081e) (w 0x1efc3e187030a56 0x48407484828a57 0x12ec2b647c18f82 0x178c06a87c3886e)) (q (w 0x1edc2ab84368f97 0x1ec16d45578cf6 0xee41da866a8f9b 0x1f4617e82d68f9f) (w 0xbf43e9c33d06c1 0x104417d86fc8fab 0xdfc20f46fd86ce 0x6ee090811f0376))) (q (q (w 0xb621bfc2970225 0x149436286a10d26 0xe1a349c3610a4e 0x8a430f82db0f0a) (w 0x6ea3c2c2270446 0xbcc0428239013e 0xb3c1b082d905ae 0x1efc27d870305fa)) (q (w 0x128c08a81c30f0a 0x1a5436285710972 0x10dc2b786cb0ace 0x1f2c37082bd0f9e) (w 0x15642b786cb0aae 0x1f3c0ac84370ada 0x13ac24f852a8377 0x1a24103821d0f8e)))) (q (q (q (w 0x19ec2f187cf0852 0x138a295c66b0c5a 0x18aa0f5c1eb0262 0x14ac32944e3860e) (w 0xaa0acc1590376 0x171c015c337012e 0x162438187c88377 0xac2dc452b8f82)) (q (w 0x22c00084988057 0x128c0508121003e 0xc043e940018972 0x1d2c0a881008117) (w 0x45417382410366 0x8da080c5710972 0x5461c1838501d2 0xf9a0ddc7390375))) (q (q (w 0x78c24cc4c7007e 0x87c1008205037a 0x12e406a84f1043a 0x1de2315c7b70aaf) (w 0x3342e346e1840e 0xfc0dd86e10b56 0x4540cf862b0002 0x159435084f105a2)) (q (w 0x1edc2b884b901aa 0xb0c21b856d0ab2 0x6ee04b82e48003 0x437e462b866e) (w 0x15bc365835d08e2 0x1f3c21b856d0ab2 0x12640de400182b2 0x41c1cf4499840a)))))) (q (q (q (q (q (w 0x62148000873f 0x1b8604880990441 0x81c37ec4290c65 0x13c4000821d0e97) (w 0x63e784370ae2 0xaac17787c104dd 0xd94208840f0512 0x1de63db80d506ce)) (q (w 0x10401580cd0b3d 0x8742ab81bd0b72 0x1edc2b884f1022a 0x185c21b856d0ab2) (w 0x60ac87cf0002 0x1f02015c42b0ce9 0x1d6c01541bd8972 0x178c0de85450aaf))) (q (q (w 0x18b433d808b0e06 0x6f629e85568117 0xaa045c08b0a4a 0x1f3c207855787da) (w 0x1e140de85528f0b 0x6f633587cf0116 0x1a240de862b0b85 0x18ae199823a837b)) (q (w 0xb920dec4290379 0xd542b047858132 0x6f432947c186b2 0xe6a000c00102b2) (w 0xd9a0acc37907da 0x1f3c2a641bd8572 0x1de23e4c00103a6 0x10a4344862d0116)))) (q (q (q (w 0x1564365866b0f9e 0x13ac27684ef0e62 0x1f2432985c3043e 0x600081d303ee) (w 0x1d2045c417037d 0x1e6a3bcc0570096 0xaf41b3479b808e 0x60c580008f93)) (q (w 0x187c31883d70705 0xd9a3e5c2230452 0x10f43c847d38612 0x72426487028faf) (w 0x11442258367087e 0xf5c18486208fb3 0x4140ce84c68fb7 0xe041be811b083e))) (q (q (w 0xbcc01f82d707ce 0xae438187bd059e 0x354362836106ce 0xd921bec3db09c6) (w 0x1c0c137840f0556 0x10fc30c47bd8f6e 0xdf431a46198826 0x1ef41ad82fd08d2)) (q (w 0x7fc10387bf0d16 0x13c4336821d09c6 0x1f2c2b786cb0946 0x12e406a85670d2a) (w 0x15b42ac87b70ae2 0x5cc3ec437d886e 0xf5c071840b043a 0xc243db869d0fb6))))) (q (q (q (q (w 0x7640f2849889c7 0x13c41be821f043a 0x3542b386950f96 0x15643db85710972) (w 0x1ef21bec4370ada 0x5cc26487d905fe 0x102c0ec81e5057a 0xf5c10f821d0822)) (q (w 0x11cc1be86450c76 0xd740c580d50f6e 0x1a742b884b909e2 0x15b42ac856f0d96) (w 0x10dc2b386950f96 0x19da1bec7cf0002 0x10a4215868b0eb6 0x12661e7844a88e7))) (q (q (w 0x25c2de46358fb2 0x18ee17d831105ca 0x159429e84730cd9 0xfc11b4473886e) (w 0x1e52336c1210712 0x1efe1f084c9038a 0x38c3df81730439 0x152c0a883790cda)) (q (w 0x1ef423c847f09ea 0x1e4422582ff06be 0x102c15c82bd0c32 0x1a5427883d70822) (w 0x15bc36585670d3a 0x1edc2b884b901aa 0x38e21b856d0ab2 0xbaa0a8c19d083d)))) (q (q (q (w 0x334080454b86b2 0x15c4278821f03a6 0xd9c16185a3056e 0x25c21b856f0d96) (w 0x110422741018b7a 0x1d8a0edc1db0b47 0x35426487bd087e 0x15643db85710972)) (q (w 0xd9c1ef82bd0ada 0x1a740ed856f0d96 0x12ba2dec4370ace 0x47c01f80f307ce) (w 0x186606a81050236 0x1a7431a85bd0201 0x15c425c80d50ace 0x38c21b856f0d96))) (q (q (w 0x79422840d585a2 0x186406a410187be 0x15c425c869d0202 0xb440c5847301c6) (w 0x159c34a87cb06fa 0x67c3e78001086e 0x62c23980e30c76 0x1a543e5837d05a2)) (q (w 0x1f3c00084370ace 0x62c27180e281ab 0x3542ea864b0caa 0x1a5436585590f96) (w 0x159c2b7856d09e2 0x43e784370ae2 0x112c21e862481ab 0x1892071c3d70ca6)))))))) (q (q (q (q (q (q (q (w 0x16042ac840b0aae 0xf5c32987cf01c6 0x406a86870cd6 0x6ec2e140e38316) (w 0xbec18483110c86 0x406a868701c6 0x59c0b484628003 0x89c11182d681ab)) (q (w 0x59404580d481c7 0x120c27d410182ce 0xdf61118021046e 0x12621e6c3cd0709) (w 0x51c22844738792 0x138e0ec85a28933 0x1e7a2abc5190895 0x2822d1c16902ca))) (q (q (w 0x15b22dec03f010a 0x10d41c286198a72 0x8c40fa463586f2 0x18ee07182d905be) (w 0x19b615382ab0735 0x15c227dc4fb046d 0xde41c147638946 0xa0c14483888f7b)) (q (w 0x1efe16a837c8513 0x11823ecc763086d 0x1f6e19f8365054a 0x8621e6c3c90799) (w 0x146422647dd8406 0x1f7e03d81b28a33 0x12623f0c01f0239 0x1f0c09044998292)))) (q (q (q (w 0x1f0e19d82ea8243 0x121613e82810909 0x11923e1c2470f85 0x111423147e3867e) (w 0x10d42a1856c8fcb 0x1fa6007822c8fcf 0x1a4613e82810d21 0x131a3eec1d90fb9)) (q (w 0x14023f5c17f0306 0x194400780050016 0x139c35084648fdb 0x1fbe291834288cb) (w 0x8623f8c4f10431 0xb3c16b446588ca 0x1e763ce821c8fe7 0x1a3a3c1c7830705))) (q (q (w 0x12f42a247c58f8a 0xc440f387248feb 0xcfc19e84be8e4b 0xcfc19e85088fef) (w 0xc2c04086928ff3 0x1fee17783428d27 0x1d7a3e8c2cf0fa1 0x164c233475f8d42)) (q (w 0x1ffe18483608ffb 0x200618382bf06cd 0x6b2401c31106c1 0x9443f4480581b6) (w 0x24411647e98496 0x202621f844a900f 0x7941ef8529043d 0x99c01382608a53))))) (q (q (q (q (w 0x202e04882e6804f 0x1b1e1b086c705b1 0x203618586cb06c1 0xcfc3fc84c50491) (w 0x20462128000901f 0x1af61b086bd08c1 0x2409c06500e1 0x156429540018842)) (q (w 0x13ac27686a10e62 0x195c103821d09ce 0x17541da818b0002 0x2044325864f0c2e) (w 0x14ae040877e8003 0xd9a398c52d06c1 0x168c10e452d8a5a 0x204607186128eff))) (q (q (w 0x6fa336c66d06c9 0xe6a40ac2050212 0x19b440bc2a50542 0x40c0be812a8cdb) (w 0x6160c2821e9033 0x206e36285670865 0x207611a808505bd 0x10ba3c9c4150f25)) (q (w 0x1b2c2b7481f8dfe 0xdd616283749043 0x17a411c41f0b15 0x54c01482990176) (w 0x1b9a014c06f00e6 0x15da05dc3d7087a 0x1e0c22842998716 0x17da1c5c1e107ae)))) (q (q (q (w 0xb0c20846e78766 0x20961f684668f07 0x8e2413c33b0da1 0x13ca27ac47509ea) (w 0x1022414c0990122 0x8fc17145878b0e 0x1e063c084629057 0x20b61bc83a70709)) (q (w 0x12660f28499043d 0x20be21e86b508c5 0xc6c19386a50015 0xbbc17882d89063) (w 0x20d630c842e9067 0x1f2e30f83b30f96 0x88c11380870e11 0x20e626c8564906f))) (q (q (w 0x6640d2483b8866 0xb8c01882e4907b 0x210605585b2907f 0x210e0f383150ecd) (w 0xb7a422c30901c5 0x118a423c0810616 0x15e43a7c2170e9e 0x107c24784e90b16)) (q (w 0x8a4113819903c2 0x2102424c207087a 0xc5407148418616 0x212e212861681c7) (w 0x1f2a40dc81b1089 0xc404d47cb8892 0xbd417282e300ee 0x25412082e8908b)))))) (q (q (q (q (q (w 0x213e0558844909b 0x159c36288411021 0x2112420c6130866 0x1dc3708221012a) (w 0x210617a884105ca 0x6640d281df0b65 0x1b841108605012a 0x111a422c07b00ee)) (q (w 0x81c10081450262 0x8640d1821f040a 0x9b431385cd03be 0x4c60cc848d09e2) (w 0x15c4246884505c9 0x18641c1426d8866 0x88c1d983838862 0x10a430b44478452))) (q (q (w 0x86410386330c33 0x3441b7484583a6 0x1eac0c78599059a 0x211436c8633040e) (w 0xbdc219857109e2 0x18c4420861b05ea 0x2106166836e8b33 0x166642585990c59)) (q (w 0x38c3098785109d 0xbd421985670d8a 0x16cc425862d0b32 0x38e05682210156) (w 0x54217ac0ff0365 0x54611482270392 0x122ccc07b0e11 0xdba384c36f0592)))) (q (q (q (w 0x187a3c2c34b058a 0x8fc1734845888e 0x214604481a4909f 0xe7a429c0a70b65) (w 0x11a21cfc229044a 0x254110446986a6 0x1d2c10c485580ee 0x79c219857109e2)) (q (w 0xb9a42bc6170b66 0x1e143844245848a 0xbec30d834f019e 0x91430988111036) (w 0x159c05386c50442 0x215c30b86290866 0x1dc04982208e13 0x882384c8570e12))) (q (q (w 0x184c42a80a7048a 0x215c3848605106e 0x91631880e30f96 0x159c34a83b3070d) (w 0x187c11482230866 0x1f9c1cd470981f6 0x10ac31183ad07da 0x70c06f87088f0b)) (q (w 0x8640e981af0366 0x15c4278874b085a 0x1c2603b84330c2e 0x159c20f813110a5) (w 0x8a411384330ae2 0x112438486050332 0xca441f4131848a 0x3e40e147098442))))) (q (q (q (q (w 0x7dc07cc1af0366 0xb6c03d80810b66 0x10cc30285670d8a 0x10b41118227106e) (w 0x88412287090c26 0xbd430f47098262 0x1ec22d83d5088e 0x204417d822705b6)) (q (w 0x211c2d981f705a2 0x88c21985670d8a 0x7aa17ac8370c0a 0x8640808151028e) (w 0x54631982070f56 0x15f207cc6e101f1 0x66421981df00fe 0x2c40e780f90c0a))) (q (q (w 0x184c21680e30166 0x884384861b05ea 0x9b2058c2450262 0x184c05885b3066e) (w 0x884384861b05ea 0x18b2058c2450262 0x2c605880e39096 0x86427486c5108d)) (q (w 0xa4417340f9840e 0x208c366413185ca 0xcec1a98633087a 0x73e0cc8229044e) (w 0x1872122c20708c5 0xcac172426d8316 0x111e14981128523 0xb6a2bec0cf06e1)))) (q (q (q (w 0x18761118227010e 0x1c262a284bd0e41 0x119a3a5c23f071d 0x1ec0d247cb840e) (w 0x209e413868e9047 0x10f441381b9083d 0xd64005862b0c62 0x89c31486d105ee)) (q (w 0x18640a841b98452 0x12f436286a1108e 0x15c42b3856509e2 0x173440d88370866) (w 0x212c31682230c4e 0x159435081b882a3 0x54430984330ace 0x2c4425862d0c2e))) (q (q (w 0x1b420a8c6170dfa 0xf8c42241b986b2 0x11ac3c2863285ef 0x185c30d8229044a) (w 0xbde1ea82f68453 0x185c20fc34f0da1 0x2c605881510c36 0xba20a8c2c906dd)) (q (w 0x33c2d945cd847e 0x159c36282db0102 0xe7a30cc223044e 0xe7e31185ed0fce) (w 0xe7a2f7c5ef043d 0xe7e1d283bb0786 0xe5a313c15f0529 0x1e237ec627073e))))))) (q (q (q (q (q (q (w 0x90c37e40798162 0xdbc110828f01fe 0x7dc05f834f083e 0xbec04085b30182) (w 0x1864362881105b6 0x185c03c84330ace 0xb440588223044e 0x1e611182270b32)) (q (w 0x1b8430b883105c5 0x184c11f884f0c52 0xd1417c407980f2 0x18cc0ac86228443) (w 0x159429e84290856 0x894147c4310c2e 0x1e603c861f0766 0x18122ccc207042d))) (q (q (w 0x186603c8613106e 0x185c1a7822906e1 0x8a630c832b06ba 0x30405f815b0059) (w 0xdbc03d82cd05d2 0x18c40f081cf034a 0x10cc2b8848d0452 0x1e430281990162)) (q (w 0xb606786190656 0x16cc05fc1990d5d 0x10cc2b8848d005a 0x116a016c0790c0a) (w 0x7943a6407983a6 0xb601680e282b7 0xa52071c1e70e39 0x78422841cf82ba)))) (q (q (q (w 0x18662ac840c8453 0x119a311c4bd0ff9 0x48c13246af8d7e 0x49e081812684cb) (w 0xbec050871f06cd 0x213c35fc2e300f6 0x15bc11f84a30d96 0x10cc1cf86130ae2)) (q (w 0x18b4016861b1036 0x33402e46e19096 0xbd422d82f707ca 0x16cc0fb80c30182) (w 0x211c17d860500f6 0x184c408883705b6 0x18c40588223044e 0x10cc2b386c50dc2))) (q (q (w 0x212c316802d0c36 0x8fc35f82e680bb 0x15bc25186cb00ba 0x186c219839f0ae2) (w 0xb6425862d005a 0xb430f83b3051d 0xb6425862d044a 0x1d0a02ec23f04c1)) (q (w 0xca417140b180f6 0x8960fb81b28187 0x98a147c1e10431 0x83c0e842f58096) (w 0xbde1eb838283a3 0x8821c1c2c70f49 0xb240054221863a 0x94092439f858a))))) (q (q (q (q (w 0x156c0d2402f805e 0x10f40f48718824b 0x16ce193823a8ab7 0x2822e8c0990ba1) (w 0x282302c4330ec6 0x10a42f446138082 0x175406c80d70e42 0x10942ea40d79076)) (q (w 0x1e206bc0d70bc6 0x10442a682fb07aa 0x1e60c782c306ce 0x145206cc7a70739) (w 0x93c175451580f6 0xee421845d586b6 0xe3e146838e8bc7 0x57e14d815f0225))) (q (q (w 0x1dca2f4c3070f91 0x1bc40d1461f80f6 0x1afe1d684308c63 0x1e8214dc29b0c4d) (w 0xebc3ad46278752 0x5661d381588dc3 0x151a31ac3a90c69 0xecc17b45478792)) (q (w 0x14a60c3852885ef 0x121237ec3ab0f65 0xc4c348448584fe 0x17fc02785a88d23) (w 0x17fc02485e48e33 0x1d0e07386f28e3f 0x1d3617e830704dd 0x1f606b807d07cd)))) (q (q (q (w 0x68c0b381c509ad 0x12e4246873d0236 0x35c0838199097a 0x46c0a381a28eb7) (w 0x66425c848d0eb6 0x5c0d3475b820e 0xb40cc848d0eb6 0x14ec20183848eb7)) (q (w 0x46c37e83cb0eb6 0xde408383ab023a 0x1d8e07681a68eb7 0x6fa27ac0d709e9) (w 0xe720dfc1c5038e 0x5a40b381c78e76 0x35c1be80a082d3 0x10bc410836686fb))) (q (q (w 0x26604c88068e77 0xe8a3c2c14501e5 0x1cd43c843a387fa 0x1cd6198845a87fb) (w 0x5be0b2816f081d 0x159c24686950a1d 0x151a21ac4350ae2 0x1e86204840f0292)) (q (w 0x1baa3d2c03505d5 0xe1c1c2828507b6 0x90417a428581ae 0x8ce11982da8483) (w 0x115217ac19b0d31 0x11d234cc57707ca 0x35c1f4447581ae 0x7d606b81f487d3)))))) (q (q (q (q (q (w 0x11ea241c0d70905 0x35c1f3447b81ae 0x131e06b84c687cf 0x130a264c0d70991) (w 0x35c1fd44c381ae 0xffe06b83fe87f7 0x1baa31dc0d70c75 0x35c3f546eb81ae)) (q (w 0x7ae06b81ea8f4f 0x135a3d9c0d70f7d 0x35c09244d781ae 0xf9c25a810a81af) (w 0x12d6393864a824b 0x164a3dfc0870e91 0xe9c06c47eb8fe2 0x124206cc37907da))) (q (q (w 0x39c248c04308ea 0x12ba3f8c1a70ec6 0x643fec0f107ce 0x21c3ae87f10232) (w 0x1400585068233 0x9ba283c65f001e 0x8043d347f18906 0x69a3d3c219043e)) (q (w 0x7c3fe480781ce 0x1db2408c1a3034a 0x1a7437c83150112 0x206e0ef88508edb) (w 0x1cf2410c3d108ad 0x10f434f4827820e 0x1d2e1e8874a9063 0x1baa05dc3ed0175)))) (q (q (q (w 0x41c08f483787be 0x106020811e9077 0x6ca422c42b0ca1 0x1dc116484b83a6) (w 0xa8c3f840318062 0x19a407a839080ef 0x3d61e8813f0276 0x19f434282070f55)) (q (w 0x1d7a116c17d0846 0x1d7e2b88565097a 0x1baa116c4270459 0xa040a78817102a) (w 0x1f9420b84130886 0xfb434f8569081e 0x5f431483c7075a 0x14f426c822d0ce6))) (q (q (w 0x5f42cc82070d42 0x15b42ac857109e2 0x1a142148650845b 0x10cc2b2822d10a3) (w 0x214e00f80ee845b 0x21560a5814f0709 0x81c42bc4290d09 0x7540ee84c890b3)) (q (w 0x1b3e367821690b7 0x2ea42ec4250ca1 0x217433e40bb874e 0x4540ca422d845a) (w 0x217e3d5867c832b 0x3bc256c4ad0985 0x10fc181844a90c3 0x21960be87aa90c7))))) (q (q (q (q (w 0x1baa2a8c4c90aa1 0x10f4226486787e2 0x664413881090d3 0x10f40f0815b0f22) (w 0x1a742c9848d097a 0x204610388310b16 0x1a7a435c81509ad 0x163c3c8840b042a)) (q (w 0x14f42a1869d0aa6 0x10f41f683d70a7e 0xf6c1ec86ea8aa7 0x163e04184d687b3) (w 0x1182436c0df0729 0x1fca1fbc33f07ee 0x8d41c3486f8606 0x80c3f240e981d2))) (q (q (w 0x21ce1c0811a90e3 0x1cd61e881f70e69 0x15c243ac18b0e71 0x9b61dc843704da) (w 0x17f642e867d0bfa 0x21de2e087350c19 0x214243cc4c90e05 0x78c43b45fd8bfa)) (q (w 0x217442f485183ba 0x1d7a42fc65110b2 0xfb41ff84b10216 0x159435084670c0e) (w 0x17f408a83c70866 0x6040c3885d0cfa 0x1944214868510b2 0x10f43be43c790be)))) (q (q (q (w 0x37c04386f28ebf 0x1d2c1c8860d0c82 0xe941d9866901ea 0x21c040887681eb) (w 0x2d402880748cd3 0x116c2e082fb06d2 0x8b41e887351042 0x18340cc811880a3)) (q (w 0x34406380a300a2 0x16d40e988510b4e 0x81c1098219043a 0xcec314813f0276) (w 0x12a424684f1078e 0x128c33480a10076 0x19f4342842f0ae2 0x1a04328842910ba))) (q (q (w 0x1afc33940518cbe 0x86427586ff0856 0xca422d81d3040e 0x10a434280510c82) (w 0x217433e83d10ca2 0x2082028c65f0d02 0x216410c81d30e02 0x13c4328885d06ba)) (q (w 0x217433e84370ae2 0xf4407a80510d02 0x1462fe885d0cfa 0x12c2051c2cd06e5) (w 0xfb441740b587fe 0x19cc41888568233 0x10c42b286a1108a 0x217433e805110b2))))))))) (q (q (q (q (q (q (q (q (w 0x2d408540518ca2 0x82410184c6816b 0xf4407a80508277 0x14642e867d0bfa) (w 0x1a7a07ac7890d3d 0x104c1ce413f888a 0x84e1f6877d0407 0x45e10b81170e79)) (q (w 0x5ae0b581730739 0x103a0b9c14f0821 0xc62116c2ab0546 0x1cea18cc4810a3a) (w 0x11042264369890a 0xf1e11184f486e7 0x47608e8785023d 0x1da208fc28309e9))) (q (q (w 0xdca1e8c3c9079e 0x62c3db444183b2 0x12160e4848e8903 0x102200bc0170fc1) (w 0x6a2154c2a10552 0xe2070c0e103ba 0xc0c284403980c2 0x47c16d44f58626)) (q (w 0x41c1d0411f85b2 0x50602881408743 0x7ca0f8c05103e1 0x14439741f380a2) (w 0x7be02881ee8a3b 0x2a002c0510009 0x144007400b80a2 0x169e02887e8801f)))) (q (q (q (w 0x1212028c051073d 0x11cc33f419d833a 0x3ce0a680f2873f 0x44a242c205098d) (w 0x157c1b684550592 0x2c282411388d6 0x15da2afc005001e 0x8bc297428d851a)) (q (w 0x1400784f28a5f 0x17f610881408b83 0x68a306c0570065 0x7742634629882e) (w 0x79c2d7464183aa 0x18a6314844e8ca3 0x16521c3c379070d 0x2a40a0465f83b2))) (q (q (w 0x7c406280c100b2 0x31614182da8183 0x68a10dc5a30435 0x17022d1c1dd01d6) (w 0x7743fe45c18016 0x6043d546698046 0x2142414673840a 0x1a06221877c8cfb)) (q (w 0x102a342c0d5042d 0x52c07846ff87ea 0x912380c1a7034a 0x1cbe21785650d42) (w 0x16ea39ac0810b85 0xa6c019474b8102 0x2042e34033872e 0xc6614183188537))))) (q (q (q (q (w 0x5021cbc31f0ac1 0x8bc3ac41d183a2 0x7460f981d08efb 0x49a3c2c4f10ab9) (w 0x1e7a093c17d01be 0x8f40e747898fea 0x6b40e7c3930722 0xe723dbc0fb078a)) (q (w 0x20da1f8c3f10212 0x11b435b43dd87ba 0x1fa633e87028fc3 0x1fd620882a50815) (w 0x15f23fec1810439 0xcbc1cb48218662 0x1a161048684872f 0x1da237fc1810dfd))) (q (q (w 0x161423182170806 0x1be424686a109d2 0x20de0d28403899a 0x1baa422c2c90ac1) (w 0xd9a428c3130606 0x83c23e48578586 0x21660c7821c88fb 0xb6242ec06700e5)) (q (w 0x1d7218cc2db0632 0x19a604381a50cd2 0x12123aec18f0f05 0x123434d44858402) (w 0x99613283928f07 0xb6242fc53d0eb5 0x12e442f4877860e 0x39c1c2853b0a66)))) (q (q (q (w 0x14e4287453386f2 0x143e28d8517091a 0x50228bc48d0351 0x3fc1c9406980d2) (w 0xee4373485f8486 0x21ee1d986588dcf 0x1d6a43ec3b90bf1 0x39c26e84bb0a86)) (q (w 0x14f435082128eb7 0x47e30e811e8427 0x209a30ec3ad0ccd 0x83c2fe475b8eb6) (w 0x17f619886d8841f 0x20b236cc2c700dd 0xae41b246978d2e 0x21fe1f3864086cb))) (q (q (w 0x1152440c0d300e5 0x604320428d851a 0xfbe1f788669107 0xce4165805b0539) (w 0x69214ec3e3047a 0x1b3e0cc82070d9e 0x12023d9c2830f65 0x89c0fa44818772)) (q (w 0x89e1d6856883eb 0x154a2b4c3b11075 0x1f843db4553874e 0x1cce11187328f6f) (w 0xf72132c3c304c9 0xf241ec43dd8792 0xfbe1e583ee87b3 0x14ca0b4c10902d1)))))) (q (q (q (q (q (w 0xe9c34b43ab8756 0xa161e682848a67 0xf360fb8097035d 0xb8c14982990875) (w 0xa4e236832908aa 0x1db214cc1c10f6d 0x53c205469783d2 0x1db60a581ea829f)) (q (w 0xf823dbc3af0235 0x3940d345518aa2 0x20ee04085ac834f 0x135616184d510b1) (w 0x1a7a36cc0670db1 0x188c40a48678406 0x1322311c20707f2 0xdc2442c1870302))) (q (q (w 0x1872443c31d0692 0xecc2ed461d8766 0x222e1d6860a9113 0x223619083330b81) (w 0x28224ac495098d 0x220c10e47d98fb2 0x223e09d88838432 0x1582448c3bb0e4d)) (q (w 0x4ea449c3210666 0x78c2634895830e 0x225410f489783ae 0x4bc32048958432) (w 0xe2097c88f112a 0x66c0d24039808a 0x6a40a2821e808b 0x61c367419b83ba)))) (q (q (q (w 0x63c2f741a983ba 0x30606680c08d9f 0x223e10681050e79 0x22560c5818f0b2d) (w 0x224244cc06100dd 0x13c095489181be 0x2276162836c9137 0x15da44fc2c906d9)) (q (w 0x225c3d348a18c56 0xc3e18783669147 0x5fe102817f0439 0x41c10948a39146) (w 0x201640285ca8427 0x22960c583b90a99 0x1212382c2070e09 0x229e10f8219030e))) (q (q (w 0x13ca187c2bd061d 0x1e6e06687790f36 0x87a01fc03f0f61 0x229a0c1c1e30306) (w 0x8143fe47b1912e 0x12fc3fec8a7112e 0x2172455c30f1153 0xf0c393485d858e)) (q (w 0x6400d8388915b 0xe863f383a0915f 0x21023f3c187044d 0x81c301484181a6) (w 0x22ce38a84309163 0xb62364c6c90afd 0x41426b47298e52 0x10f40cc8836820b))))) (q (q (q (q (w 0x46c06f8390906f 0x217c2f2411b8976 0x7ec20f825b051a 0x2bc17584590d32) (w 0x33c1398221015a 0x194c18e836d06e2 0x8743c2840c84e7 0x19341f6818f040e)) (q (w 0x108c21286e50b3e 0xc7422a83d5056e 0xdc4068836d04e6 0x3fc13b4273863a) (w 0x95c12d839301b6 0x167a12bc41f05d6 0xa3412b825b8d9e 0x74c1b680d104e6))) (q (q (w 0x33c05781fb015a 0x116422a815d06e2 0x88412d40ad863a 0x9cc22c81d3015a) (w 0x2b618e837101a2 0x28a02ac49500a9 0x134c40340a381a2 0x5761a58374815f)) (q (w 0x119a0fdc8390e79 0xb7a110c33f07e6 0x128c04280a10036 0x95e29386c50a62) (w 0x130a12dc32306ad 0x18ea139c49909c6 0x6c0fa428d903a 0xd5e05082df05b2)))) (q (q (q (w 0x13fa1bac6b50201 0x1462206c2070852 0x125640f857f106a 0xf4e264854907a5) (w 0x18c225dc2bd0f5d 0x10ac2eb44d383c2 0x18c621285d68a93 0x51412484c50985)) (q (w 0x1a6641682270552 0x1ad621e86b308c5 0x16522bdc57b0681 0xbec22846cf83ce) (w 0xe06117838105d2 0xe5239ec35904f1 0x8f606d823d07c6 0x1cf20a8c32f02a1))) (q (q (w 0x36c3b843e386aa 0x36c09a8391052a 0x92c1f182ea8e7b 0x3400185010c56) (w 0x11c42bb43e38012 0xf8c13c83211056 0x14041ae862b0852 0xf8e004800d0006)) (q (w 0x1d841b382a306ad 0x4441d830b061e 0xc28085df0e6e 0x15c42518009001a) (w 0x15bc36585670d8a 0x203a3b8c3ad085e 0xf623c2c5df0b9e 0x177c2e786990cda))))))) (q (q (q (q (q (q (w 0x15bc36585670d2a 0x1114221856d0ab2 0x104c1cd882502d6 0xfb429e86a108c2) (w 0x1a661d6842f0aca 0x140c284867d10ed 0x9e414f8249098a 0xe6c34c85db047a)) (q (w 0x118420984150886 0x159c36285df0b9e 0x10bc2b286a10a7a 0x11863b883ed075a) (w 0x143416185e90f41 0x8f413c824b0706 0x24001800d0bb6 0x1e1211ec4490b9e))) (q (q (w 0xcfc11e81590976 0x1dc4230833b067a 0x4dc2f5815707da 0x2400680030a02) (w 0x1b2c2b2853d0732 0x10bc2b685590ade 0x8942e54137875a 0x36c03d80871076)) (q (w 0x896124839a82af 0xc2808429026d 0x177209bc009001a 0xf8c2e981370a92) (w 0x2400680030bca 0xc3426484fa826f 0x1a7422883730612 0x59c0c385670042)))) (q (q (q (w 0x16542a68437092a 0xc2f283b30bbe 0x179c1eb8009001a 0x36c2e5884b026e) (w 0xbec3b9423d80f6 0xc27c86210712 0x9e634a8009001a 0x68424a87b308a1)) (q (w 0x10dc2b3869d04f2 0xecc1eb823d010e 0xc2f281370bce 0x68603d8009001a) (w 0x13e211ec2ff1011 0xc0068087109e 0x1d6213cc07b0012 0x213c2e983090a5e))) (q (q (w 0x74c21b85670d3a 0x172c39e81b3074a 0x1ec0d085db04f2 0x179409b85e701b6) (w 0x686004800d0006 0x105411785210895 0x36c18482d905be 0xa5414b882a84f3)) (q (w 0x9e427c823f072a 0x10bc2b386c50d3a 0x36c09a873d074a 0xc2f281370bce) (w 0x176c0d08009001a 0x10d400085ca84f3 0xecc1eb837b09e6 0x4dc2f381a104f2))))) (q (q (q (q (w 0x2400680030bca 0x22bc3ae8490852f 0x128c34a85590142 0x10dc2b885670ada) (w 0x9e41d983d70b9e 0x179409b85e70342 0x454004800d0006 0x1d8a09bc631052e)) (q (w 0x3b437c86950836 0x81410084d681db 0x9e620685948343 0x20aa14bc42b0bb9) (w 0xdce09b85d90652 0x30c1b9844708b5 0x4d40d9809d0652 0x3409b85d901b6))) (q (q (w 0xeb413c409d8006 0x2740e985490a0a 0x2431885e50a02 0x222204ec003001a) (w 0x7f2061c3a50e7a 0x4f609a813d013a 0x12520fec0db0fbd 0x13dc117827987ae)) (q (w 0x18c42f2882b05c6 0xdce004800d0006 0xbec21487670bd5 0x179c0f380c306e6) (w 0x140431885e5013a 0xc00680090022 0xc543c9870686e7 0x7f41b985d30713)))) (q (q (q (w 0x179c061813d03ce 0x18c42f28011013a 0x46004800d0006 0x17aa04ec2d508a1) (w 0x1a743c8843d0852 0x18c42f284370ace 0x30e004800d0006 0x1e8c17d834f0af9)) (q (w 0x4f622485eb08de 0xe520fec18f043d 0xdbc14a82fb0efa 0x143406982cd02a2) (w 0x176c09e834d03fa 0x159c278869d0186 0x36c09a84370ae2 0x174c00881370bb2))) (q (q (w 0xc31885e50892 0x70a061c009001a 0x67c39e88050786 0x30c0e986310892) (w 0x19cc45784d6826b 0x128c2ef85cf0142 0x10dc2b386950ae2 0x3400186310bca)) (q (w 0xf5c0f281d90012 0x13dc0e980db0fbe 0x4d40048003001a 0xa8c18c40c38186) (w 0x2094204841505e6 0x14141ea83ed0d3e 0x173c206842b08b6 0x55c19880b30bbe)))))) (q (q (q (q (q (w 0x159435085670d8a 0x17ac219856d0ab2 0x4dc2ec85e70bfa 0x3431885e50ba6) (w 0x179c0fb80090006 0xa5a061c0110186 0xc31885e5075a 0x6ea06dc009001a)) (q (w 0x176406d80c30656 0x1d3a008c011026e 0x175a061c43d040e 0x10a428040118022) (w 0x4d600680030012 0x15c427881e10185 0x159435085670d3a 0x17ac28080db0862))) (q (q (w 0x1794008850b026a 0x2400680030c62 0x16b4198876e827b 0x14340ef82cd01a2) (w 0x4dc2ec85b50432 0x36c218857109e2 0x1794008850b0a02 0x2400680030c62)) (q (w 0x17ac103813d0bce 0xb343b74003826a 0x109421985e48013 0x138415382488023) (w 0x1f9420984c70736 0xeb41f688250d3e 0x61c0c0842b0a0a 0x13c429e86a1043a)))) (q (q (q (w 0x81c00885710aca 0x179421484ff09ca 0x1acc4124011884a 0x4d604283e681b7) (w 0x142409bc4c50449 0x55e1d78212827b 0x1fb205ec0590179 0x9d413b80118022)) (q (w 0xfea0e1c00304e2 0x215407784ab07e2 0x11ac05642138046 0x9de1c7851c84e3) (w 0x13c41bc816b0435 0x86e2b2853d0ae2 0x5ae1bc816b0efd 0x14400780050385))) (q (q (w 0x11c44c40518592 0x1144391871c852b 0x1be434e8628852f 0xb56184868a8593) (w 0x1eda18cc3e71145 0x105c3c843738316 0x14e424685810346 0xe3e1eb882d0a76)) (q (w 0x17321cac19909a5 0x24417243e38656 0xb7c14383c6881b 0x129c37d803f0172) (w 0x1d2220dc0810942 0x17221ac19900fe 0x92c002405d877e 0x10ac44544478b4e))))) (q (q (q (q (w 0x1abc203879c88c3 0x13263c086fc892b 0x562269c3f310a1 0x81c06c44e58aa6) (w 0x11fc3fc868081b3 0x4f227bc4fd098a 0x130a09ec5e90cda 0x22c2644137826e)) (q (w 0x1bf42a284bd020e 0x132621286088117 0x71e25e8541038d 0xf6c11381451059) (w 0x13ee1d387bc89f3 0xae435d44ff87ae 0x1060c680408a03 0x118c2c981c70b19))) (q (q (w 0x71e27b8224831b 0x14d227bc53d0d42 0x118430445039166 0x14f435080f488c3) (w 0xb0c1b140f587da 0x1324230860e8587 0x1186215859a86c7 0x18ac11f844704c1)) (q (w 0x182423086c28a13 0x142e214860888c3 0x93c305820701e9 0x1f2c19d82eb048e) (w 0x184421785650d42 0x183c30484610a16 0x4f21b1c3630992 0x7d416b413d8faa)))) (q (q (q (w 0x21c43754461810a 0x142e37484088993 0xc6171803105f1 0x872286c2070b29) (w 0x1840384521828e 0x634209878680e3 0x1462297c20707da 0x1bca28cc6950d3a)) (q (w 0x14e63b580830032 0x16e229dc2cb0529 0xa0c1e3454980fe 0x8aa2bec2db05b2) (w 0x70a115c3930d72 0x70a115c22b01fe 0x1baa2cdc08d0126 0x86422881670502))) (q (q (w 0x169e24c84e3043e 0x1132230c46105bd 0x11360f282170292 0x79c10b87230f45) (w 0xeb443e4217840e 0x9c61a382708b5b 0x221a3c327113d 0x2124408400981a2)) (q (w 0xf4e1e483d28b97 0x19a21d0c3b10741 0x11cc13943b18446 0x11ce23985a684e7) (w 0x6122d3c3ad0ced 0x4cc09c418583ca 0x4e60a283848267 0x1ab21c2c43d0ea5)))))))) (q (q (q (q (q (q (q (w 0x16c29d45cf83d2 0x174e103818c8a77 0x176610387eb0489 0x157a2edc08f05c9) (w 0xd3c32645dd858a 0x1cdc2ee836e8bbf 0x17763268331019e 0x17741a583450abd)) (q (w 0x33c0a8434b8c9a 0x19521a5c34b0bbe 0x63c39c45dd884a 0x14bc1ea811a8bbf) (w 0x46e1d781070316 0x111a045c3ed0115 0xc7c17c415182a2 0xc6c41540ab8156))) (q (q (w 0x12f4278811685f3 0x162411088aa822f 0x15bc27886a10d96 0x81c21b85710aca) (w 0xb429c887e8a5f 0x17ae21586768bcf 0xb429746098caa 0x1cec17d84588a5f)) (q (w 0x42c25b870308e2 0xd7430481eb037e 0x16240e9845f085a 0x179c0a385650d42) (w 0x13c439c8375005a 0x15c42518207097a 0xe64297850d086e 0xf74186844a896f)))) (q (q (q (w 0x10f40ec87e30dd6 0x1a7401684b707bb 0x162425e83750ace 0x51c10385650d42) (w 0x10dc2b884f10e72 0xb41ee444b8a1a 0x12f41ba85670d3a 0x159435085890ae2)) (q (w 0xf760a38207086e 0x63c12a80390b49 0x141423f827b0abe 0x49408580130962) (w 0x7240df87e30206 0xf7430481eb0e6e 0x182c2df85f90f76 0x159435085890c9a))) (q (q (w 0xdd401685e7028e 0x81c25e84f10e72 0x143421b85710946 0x4da009c44b0a5e) (w 0x11e430a41c990e2 0x85e18a821684ab 0xd9a13dc20907f5 0xf7618881e708e6)) (q (w 0x8641980210471 0x48600d80230241 0x112e324880d0b71 0x11ce3c588870fd9) (w 0x192a0fdc1fb0861 0xcb43f644798766 0x1bc434d44b1863a 0x123408b872a896f))))) (q (q (q (q (w 0x1416066853a822f 0x1fe204ac0950d4d 0x107c0e1453b88f6 0x2ae1a480aa8abf) (w 0x70a1a4c08f0f71 0x2563688349012a 0xfe4084816902e9 0x11ea0b4c20d02da)) (q (w 0xc5438b416d8a72 0x9f403b417583d2 0xd9c05082cf0036 0x20423b88470ec2) (w 0x1b142b884a30616 0x10cc2b786cb0ace 0x836151836680ef 0x21a20dec1bd0519))) (q (q (w 0x106c277428d9166 0x75417a43498e3a 0xfe63fb812e85eb 0x106e42685db0385) (w 0xff2000c00106c5 0xff61eb86950d3a 0x11de0ef807f0dad 0x176e197831f0009)) (q (w 0x1d1a2f3c6910dd5 0x10ac32b46098332 0x1a5434e85568c17 0x206439f455787ae) (w 0x14c427884bd043a 0x1542307c20706ce 0x422a8c207040a 0x16002800b001e)))) (q (q (q (w 0xe041fe400b865a 0x4634e83d70a32 0x3221c0c4e70e71 0x2f2032c0650422) (w 0x29c03281d103e6 0x79c2ec4065811a 0x2f63288600811b 0x23621e808d0b71)) (q (w 0x17a064c1e70b71 0x17e039806f02a6 0x1fc20a9c3f30d5d 0x15ea0f9c5bd0bd2) (w 0x10f439242118556 0x5fe0bf84c687fb 0x13221e3c085078d 0x8840c38181080a))) (q (q (w 0x1f542f483670e72 0x149c274802d040e 0xc2c0de44c98b16 0x18460ef8434837b) (w 0xc9619283390009 0xcce19083330009 0x16e430ac2070c21 0xf5c26885ce8c53)) (q (w 0x195432585b90b62 0xd5428344d1833e 0x13460cc84d08a0f 0x184e309868d10ad) (w 0x10f40f084030d35 0x1b0441e4403840e 0x19460e083628c63 0x1d7c334c6a30fad)))))) (q (q (q (q (q (w 0x16c421a85be8d03 0xd8c21185cb040e 0xfb404644358bba 0x1eb43eb8666811b) (w 0x1b4c2c5869d011a 0x10f421a8299084a 0x1b8c2ee833b0846 0x49c05d408d8842)) (q (w 0x81c1eb80d9105a 0x3663af858b0d2a 0x7041e2833b0dc6 0xa64212864b0c9a) (w 0x49e210842306c6 0x69221ac6690d99 0x1be434e8519013a 0xfbc15486b0813b))) (q (q (w 0x1104431831310a2 0xaa61d383d708a2 0x205415487830b09 0x27426d853f0aaa) (w 0x1a0c1eb8199005a 0x19e41c780eb074e 0x13ea04ec1e10846 0x123429b81a50c3e)) (q (w 0x2202154c5850afe 0x4a42d58037059a 0xde024817d031e 0x102c208827f07dd) (w 0x1234411801084ff 0xdc13f855d0aaa 0x1da42288441087e 0x191c195841b0552)))) (q (q (q (w 0xe3c06f80eb013a 0xf5c21a8679074e 0x6641e2802d0846 0xd3c32b401183c2) (w 0xf8c31e40378842 0x20dc333807b010e 0x4401b85cb040e 0x1084211812703c2)) (q (w 0x4604685dd0676 0x167c068835108e5 0x119c2c984f10bbe 0x195c326820707da) (w 0x4423684250676 0x4ea008c4210846 0x20b420584e1028a 0x14dc2ac82251062))) (q (q (w 0x15fc2c088170d42 0xde41c286ab0af2 0xe9c1eb83ed0aa6 0x131427a4037887a) (w 0xe2a046c2a7044a 0x2b204ec379074e 0x2440d840ad88da 0x100c37240eb8382)) (q (w 0x20842dc41278bba 0x11b421282070c22 0x49e3728011024e 0x13941d385530119) (w 0x3641bc803707da 0x1774325864f0c9a 0xa6421287e1005a 0x108c09383630382))))) (q (q (q (q (w 0x18da01bc6e5078a 0x18a201bc037084a 0x1b941b1832b084a 0x65c095408d806e) (w 0x4cc0aa805f01ba 0xb9c0d780eb04b2 0x7042e8809904ea 0x11241e28423011a)) (q (w 0x934162832b0006 0xc9c18d80050566 0x7843b3405f806e 0x17c1b586d506c6) (w 0x134202fc2fb0dca 0x74c3b3408d8892 0x2341b181c10dda 0x174013804904ea))) (q (q (w 0xbec00183c504ce 0xc6c00282c500be 0x1094372832b064e 0x81c3a44027806e) (w 0x1c4410c405d8332 0x199a02fc43d040e 0x13a434e805f0f22 0x324103843d0432)) (q (w 0x17e212882b0846 0x6ec1b185cb0c99 0x1b94211802700be 0x12013c037084a) (w 0xca40568347113a 0xdc01385dd08da 0xaf427b40118022 0xe9c3a986ab0af2)))) (q (q (q (w 0x10f41bc83ed07ae 0xd7c28581c6804f 0x1d7c1fb8027061a 0xf5c21e83a706f2) (w 0x3b431d402787da 0xc94264829f0d8a 0x115c22c83d505f6 0x193c3df808703a6)) (q (w 0x81c0cc86370c52 0x21e43574037884a 0x17e10383ed0c46 0x156411084bb038d) (w 0x1cfa046c53d0d42 0x88411240998f12 0x2b61f685450b26 0xe1206cc10706e5))) (q (q (w 0x4f2013c0270d46 0x126c251853d0a62 0x105435e40dd87da 0x17e421185fe81d7) (w 0x16bc458861081db 0x20a404783630852 0xbac19d80da824f 0x10ac45885f90b5a)) (q (w 0xd8a06dc4290c06 0x1cb42954097812e 0x4ce21486028257 0x152a09dc4250be5) (w 0x17020aac5c1088e 0x354207419786b2 0x1fc0cd41b187ea 0x2e400a83e68383))))))) (q (q (q (q (q (q (w 0x128c25488a70142 0x16143ab401589e2 0x79c00a41c78a36 0x6be0d78362802b) (w 0xd8a0d9c1b306c5 0x67c04d41b5836a 0x24e04983628137 0xd8a048c09106c5)) (q (w 0x7b41b1419f8356 0x3ee07d83628357 0xd8a07fc0ff06c5 0x1bd41b141ed83ee) (w 0x7be0f7836283ef 0xd8a12cc7bb06c5 0x1c3c1b142758d52 0x6ee0dd836284ff))) (q (q (w 0xd8a0d6c1ad06c5 0x7441b141138226 0xa661e6836283a3 0xd8a14fc85f06c5) (w 0x202c1b142a9881a 0xaf637683628567 0xd8a115c22b06c5 0x1941b142e78b36)) (q (w 0x6c00c870a80cb 0x190c211863c868f 0x118c108868e86a3 0xcd40024363887a) (w 0x2c4427436b8646 0x20c0d340b18e4e 0xdce21e8712834f 0xdc31583370aed)))) (q (q (q (w 0x17cc2dc80110c92 0xdec1d383ab0c22 0x641f34037840e 0x3740b886410142) (w 0x81c0cc80870f7e 0x48c157833281bb 0x8fc45682e304ca 0x12340564123877e)) (q (w 0x1efc32084e101ba 0x1b72056c2070332 0xb7a06ec1090302 0x132437c86c50762) (w 0x1efc0e9845905f6 0x10ec0918637010e 0xefc10381990c9e 0x17a208ac1150c96))) (q (q (w 0xcfc3fb874d04ae 0x75442d83e700be 0x21c3df81a90c82 0x454324405f8f8e) (w 0x4562e586550022 0x17cc08d84dd104d 0x81c32583bf022a 0x18dc19b8454822b)) (q (w 0x4240088649015a 0x2642f983d50b72 0xe9c3ad80370c22 0x185c327811506f2) (w 0x172c32a820707da 0x2662148652806f 0x2b602382410bc9 0x1fc08ac5730e39))))) (q (q (q (q (w 0xb14028411b83d2 0x48e0d581b280a3 0xdda0d4c2590abd 0x5741cb878f108a) (w 0x9a401a822a8357 0x3ca01ac2b304c2 0x3ce1eb83df095a 0x4c632981310f81)) (q (w 0x16142ad835b0d11 0x194c0cc85cf091a 0xb0c0ab85248457 0x10ac33a84290d12) (w 0x98c38f80ad0b52 0x24413a85e504a2 0x18ac14586870456 0xb8417d833b0ca6))) (q (q (w 0x4c4115c6530f82 0xc400741318b86 0x26c35282eb001a 0x3c1a285b3107e) (w 0x16cc00382a90d4a 0x107c41f81c2800f 0x21342af4007800e 0x1e1728007011e)) (q (w 0x199c1eb861d0a05 0x3e33b86750cf2 0xc9c18d86a50009 0xcb42234007800e) (w 0x52409c4031863a 0x76c01188608137 0xf5c34e86210aae 0x74c17d87668273)))) (q (q (q (w 0x18f4215863683b7 0x1e5c1d686b48483 0x90610382410732 0x94637c86c50e51) (w 0x135c42785a30c95 0x21c402e807b0106 0x42430b864f07da 0x108c32681990db6)) (q (w 0x13a437c84e70d42 0x108432b82070432 0x81c04541098c6e 0x9863ed86ea8117) (w 0x80a132c6691061 0x634145c4170e12 0x150c10142a9840e 0x1cfc1f684dd031a))) (q (q (w 0x41c2e9418d840e 0x276117809c855f 0x13a2161c309004d 0x213a0c4c1890592) (w 0x78408a408f811e 0x21b40c441158d0e 0x2b414b85a907aa 0x97c1e1825d0bfe)) (q (w 0xcdc343851d03c2 0x23c11f82fb066a 0x25c427408f9056 0xdcc343408f811e) (w 0x10a412586891126 0x194c0cc822b05d6 0x23c2e1823f0566 0x1e92056c84f1056)))))) (q (q (q (q (q (w 0x9405681c30262 0x23c329884f1056 0x23e0038652804b 0x70a012c0250cc2) (w 0x2b642782750122 0x25c2e1822b0da1 0x1984329884f015a 0x1a1a047c82b011e)) (q (w 0xcac19485c30236 0xf0c2ff882b05f6 0x198417c805104d2 0x46e0478025047e) (w 0xcd432987c10129 0x7a4318855a8263 0x1a2409885c300fe 0x1a1c08d808f0132))) (q (q (w 0xac4175411b9056 0x20ac449824b04c6 0x9608d8025047e 0x194a098c2c70009) (w 0x12c0e14025804a 0x8ae028836e8313 0x17ca12ec0070be5 0x1f74130425f8266)) (q (w 0x17bc18682ff0292 0x7843d187690d0a 0x1a842b884f1087a 0x10cc2b786cb0aca) (w 0x65e1aa819684c3 0x17d42f685fb04c1 0x6ea134c25f04ba 0x17cc2e48155066a)))) (q (q (q (w 0xc8c0dd415584d2 0x200a0aac26902aa 0x13c436583dd0546 0x10cc29685710ade) (w 0x2f4188844f087e 0x17d42f681550b5e 0x556364844904ba 0x1804446824b01b5)) (q (w 0x13ca06dc5f302aa 0x20fc0cb86d1024e 0x180431580db05ca 0x17fa06dc5f302aa) (w 0x36e06d8127884a 0x17ca0aac05106d9 0x4ec2ff40db81b6 0x1a844588466832f))) (q (q (w 0xfb422f86bf0aca 0x68c0a6840a84bb 0x1120d1c1dd030e 0x974093404583aa) (w 0x1caa12fc25f0be6 0x10ac2f94269828a 0x80a12fc25f0bf2 0x14f41f681b102de)) (q (w 0x15b42ac85650d42 0x6c6290859482df 0x1a8422f88b11061 0x10ac2fc84310aca) (w 0x3d427e8248852f 0x1f9c10a82a307fe 0xf5411384090dfe 0x1a842fd887108b6))))) (q (q (q (q (w 0x10c42b685590aca 0x89210ac3ed03a6 0x118c1ff841309fa 0x59410142b18fca) (w 0x85412f40d581aa 0xa5c300842b0bf2 0x17ec45882b082cb 0x1594350853d08be)) (q (w 0x2252101c3ed0862 0xcfc11685f50012 0x10c42b685590406 0x1f9c0a4854c8407) (w 0x526218856d0ab2 0x151c179820908c5 0x35415182270502 0xfb40a4820302de))) (q (q (w 0x1594350853d0bda 0x594218856d0ab2 0x10ac2fc825f06f6 0x49c21585ad052e) (w 0xf1c3f940d58266 0x17b42fd86bb06ae 0x17ca0a4c0db0be2 0x540e340d581aa)) (q (w 0x5960ef805c802b 0x17b42fd8077024d 0x36c2f985f10b5e 0x9f40428732824f) (w 0xd5a0b7c2d705b2 0x165a0e3c2df04fa 0x5f43cd8461057e 0x21c16982590e72)))) (q (q (q (w 0xadc19f816f038e 0x1b2c1b387d506c2 0x15bc27884a30d8a 0x17ec21985710ace) (w 0x17c406a82fb06f6 0x49e0cb812701b6 0x524135867d0fdd 0x15c4251837b0bda)) (q (w 0xbec1b085670d8a 0x17c42b786cb01aa 0xd8415181c701b6 0x49c06a82fb0bf6) (w 0x159c36285710946 0x17c4219856f0d96 0x35417d836701b6 0x65c219856f0d96))) (q (q (w 0xc7435285c0824f 0x4aa0a4c601065a 0x36c2f885af017a 0xc7c2e040bd8892) (w 0x49c2fa80d5065e 0xbec05e814881b7 0x159c34e86c501aa 0x49c2fa85f30866)) (q (w 0x2f435280da817b 0x17d42f984250bfe 0xe9c07640bd824e 0x35605e85f70dce) (w 0x17e206dc0510edd 0x5d440d40ed8856 0x1bec16e841d082a 0xa9c0e44127899e)))))))))) (q (q (q (w 0x13e40b5815907da 0x17dc2fd837904ba 0x15c427880d5017a 0x1a8429e85670d2a) (w 0x17fc2b685590aca 0x10dc2f980ed0276 0x4cc06a813b0bfe 0x9c40aa40bd8be6)) (q (w 0x2a06ac34d08d6 0xdfc22c400b863a 0x1a8443340ed88ae 0x62c1c083ed0a7a) (w 0x81c211864d075e 0x8c411a853a8257 0x3ae07586c68267 0x13ac362849f06ad))) (q (q (w 0x21c07583f909d2 0x41c09586e481d7 0x4ae211864d017a 0x4ee09586510d6d) (w 0x1baa0a4c58708c5 0x1a540c385550976 0x8841ec82850a66 0xde41f685890fca)) (w 0x155874e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125350835552297),(1,163),(2,14631420108),(3,15101255893),(4,123709823836305),(5,139103322218702),(7,76776087821561268934590556),(8,16711950505),(9,38387859362269055960227880),(10,309517049750148608216705245204),(11,10920940888539839766533),(16,841897153395224078634550132805),(18,136354811519096),(19,314474552821523216905978740802),(20,66800826099900788803485832),(21,136353871233126),(22,67),(23,6789194545579406041221),(24,9335065932723656384674),(25,623991905946860888497117528197),(26,70126147105815334101467188),(27,9445854479702773522485),(28,891805646093164679),(31,153934379589637),(32,1333122667058085905),(34,169328750534676),(40,15101280465),(42,262466260059102798556430442500),(46,69823015329812),(47,21103644623548494239570631071740870702),(50,631416521395998294261552521268),(52,837764099563708551),(56,7674638256168252833927),(59,4464589500730231504925),(60,111234163051851008755638289),(62,222655534047253),(69,69825901404201),(70,4739470522261636568534646994178620646966706238),(71,1117018615964434484),(72,117107988783156),(73,86321663090740),(74,122060220833949),(75,117108525670452),(76,17114792056),(77,13134550210374361554989),(78,7268580171626612228149),(81,1153045214564941969),(85,15101288605),(86,125908376666164),(87,2190757759251544510709586683265044),(88,11364239310427009753138),(90,32040297616812779986288679),(93,4686036001307274756144),(94,1376296),(95,20669964317),(96,76472675441733133644497041),(97,14095024016102882517052),(98,12544204851622588293140),(100,117658214178877),(106,1148557008301686999),(107,6247244621162532862840330510303236),(108,162734633459748),(109,1013430877068910752),(110,69825900986415),(112,1387137825308483604),(113,175930249388061),(116,107598235323386772274356229),(117,21103725760614549340304602732631179317),(118,1153060608130121900),(119,10773132750418941878276),(120,10773348923201055662084),(121,309517956960900548364993863684),(122,15237582619218283118654),(124,4685909890619889123357),(125,125905424130100),(127,125905155432500),(128,1720545490481061935),(130,32038969451238373185609732),(132,1121513960597061685),(133,1324114368627277863),(137,77078356079878331919204404),(138,76171476761264734320533524),(139,1950092727538851881),(140,572025880273805374),(141,1135043460908884088),(142,6004316231099598000573751083728900),(143,102762384398909273620512772),(144,4464580478135330742277),(145,842263300809064500),(146,3763433053903607095300),(147,309512818251448975489990107156),(149,16711860392),(151,1819630179841818677),(152,119860794851473),(153,314468810239385581783198769218),(154,222656809418773),(155,59485184138906111196473273614839693356),(156,567611759361752436411442771608515473899549),(157,140754200215604),(158,487342838038736814490736739334372050247746),(159,1720444883556614203),(160,102266259734690),(164,38387896273773801046147134),(167,13577299091387939422253),(168,557140121105158535093331165341),(169,4685909895568496910398),(170,63473212927223818588335511750392004644),(171,1860056472005361705),(172,1612358492500041798),(173,208915598884909),(174,1153045214095073440),(175,15906668685),(178,69822545371156),(180,1052357243690982083009507115055),(181,13209309965838315200559),(182,1788082991814688821),(184,169330495365156),(185,13577272056596035665965),(191,14906410421716085211177),(193,175924880678941),(194,175930249420817),(196,80274080735366),(198,572014334193344550),(202,97318457409577),(205,1441321209106374676),(206,1860040527677202491),(207,103916265185332),(208,477417848613208068),(209,111232539094348426329341997),(211,1387137825644027909),(212,1013428124195520564),(213,77380403053824951515848824),(214,103366442385460),(215,103366442254388),(216,1441218408191868973),(217,103365100077108),(218,846777896022474804),(220,14430101639),(221,120960574529588),(222,871612550262739617529641279508),(223,170428396429350),(224,1441321209106374685),(225,9798992004),(227,841883855432555732500457570324),(230,130870721258093759498174490),(231,1135034664815665316),(232,9408623198495906701364),(237,121508719485053),(245,307041168527758110209454997532),(246,139100905775156),(247,1139514621251829812),(248,1139514621251829917),(249,7140101458947501095692049687527465),(250,3911092595229719101444),(251,1153060607592996916),(253,544992733677658150),(254,21475328017),(262,1585320401524457551),(263,140200551743650),(264,33551602636447383093346370),(265,32705068812221296873488036589984153490152722071589),(267,572025877857435677),(269,13909313462569875767343),(272,1720444883154100286),(274,108210888628098510292271182),(276,1711436585126035509),(277,1013431976714780832),(278,1657381843852976176),(281,12544168821175965876229),(283,1459212463857246212),(284,1459221259950268420),(285,14765695181),(286,1711436585126076507),(288,954832948380508244),(290,210015244730478),(292,21878128711),(296,15384998935372755279892),(298,262470492258846274375257702404),(299,194069977014277),(300,10537295924),(301,140202431127709),(304,940872817863892785662557438005),(306,4686036001307274756156),(308,1387141674136117293),(310,8523817001),(311,15053020595190753755202),(313,14611532850166615474222),(314,14295277620),(315,1135034664815829188),(316,4612231011163682930748),(317,14352138904777051815980),(319,1153060607928541236),(324,13134550210374026240036),(325,4686026997956512374822),(326,4686036011203349512252),(327,175930249560117),(328,123709353599124),(329,1139547610023633080),(330,936836693155217543),(332,1139527816062410804),(333,1144000075715485717),(334,1139536613564719249),(335,127558717841460),(340,572017632795746342),(343,4686022494356885004329),(344,520010942184143745670125379492119543398444),(350,959370087072161844),(353,314474552821523216905978683458),(362,9372080965826292457557),(371,86321663098932),(378,169330495414325),(379,563016480653590596),(391,193520556679197),(396,11806393625021249724420),(402,139103053660317),(409,139103053717710),(419,102770058244427991660699653),(420,3689763192640899457053),(421,1139537164662710374),(424,116556286443604),(433,7748194943147759593633509854953534),(434,193520556818511),(436,1032478566607428176024844279885),(437,121510330744989),(442,1396185711593791535),(446,1261054080252944392),(449,1071978770998018193),(450,1711437685778587740),(451,13134550211474074664996),(452,37783396443444093938540564),(458,68727597342756),(459,9150598491985956544632),(463,208924121587804),(464,544996034964144169),(465,9408884439712303276198),(488,208915598762037),(489,37480722248663321169739820),(496,13503584176538181550126),(499,27179630596),(500,26374324228),(504,1612345848116297775),(508,792320012448562785433919438901),(509,1751958533056086060),(510,572025878662856733),(527,15101255815),(544,208915598770235),(547,981902929958592674),(549,15828315339217540202581),(550,14020966716627682312237),(562,572024229194088508),(564,1153061708313141438),(570,26105888772),(571,55528894308381),(572,125358687854697),(573,26642759684),(574,1148539963320828061),(575,14499618272979467206722),(576,202318260559913),(577,27448066052),(578,222108462866476),(579,15385147558008749203476),(580,68725986992181),(581,2892073),(582,3547445),(583,1860053722890649650),(584,297259566712823812),(585,3318025),(586,4685968448412107653182),(587,3481873),(588,1711543788650594349),(591,3449113),(592,3514649),(593,3547417),(595,3514653),(600,1139534415615672526),(601,3252519),(602,1044952775589658724),(603,66526158225461),(604,3547433),(606,3547447),(607,14942340130748496445506),(608,3252549),(609,1783483730447679532),(611,1819512527466643500),(613,3318085),(615,15790975927630359339028),(617,21104030009140724628202379155176013868),(618,53332488470545),(619,3911007013090755969028),(620,3383607),(623,1711498158918287452),(624,3318087),(625,208915598639163),(626,572025879065829446),(632,3547457),(639,1603350193733673028),(640,311992930013231858695421919298),(641,4686036011203349512284),(642,112710479126663),(643,8265145765950108827744),(644,626467786025530756280627101858),(646,69827109388348),(647,103064911087296948547690516),(649,2793793),(650,574473395282792546322321473621),(651,1950091627557322772),(660,8389361709),(663,4686017988558234329117),(666,1711437685778645084),(668,153939748495365),(669,38387305919409498479935492),(670,3383655),(672,3449191),(676,117658213589013),(677,14430101702),(678,66527433293872),(680,33551602663459633196646444),(681,1616862093603823717),(684,3481969),(688,1117012568181407864),(689,68726255165481),(692,10921017483819036778504),(693,139103322153108),(698,562996686222655517),(701,32040076422541273222185026),(702,12544236376819979419652),(711,32038969451243321323520021),(714,66527433310268),(716,175930383761456),(721,1387164214124494893),(723,1135033558257049705),(730,66527433310225),(734,153937332477957),(741,69827377815605),(742,125908847075476),(746,17114652887),(748,69827176546364),(749,1013431426018943109),(750,16913473660),(751,21475876881),(752,1026937271394050132),(753,25233924137),(755,4237604392511168465614293986215336967884095532),(756,193520556744781),(757,138552894521446),(759,8120664112),(766,1148557008301424797),(770,8120336392),(771,210015244501051),(772,169333179719700),(773,17047543934),(774,59243416400319521383055493),(775,4705974641063778523413541970116661),(777,436899744141443089),(778,8523259933),(780,1914090322020401200),(782,126459139006569),(786,136353871282296),(787,13208413748962578186278),(789,16980287693),(791,3137857),(794,544994935452770340),(808,136901614182452),(815,563016480854622267),(822,108211847831768195333365839),(825,991279),(830,224855832674325),(832,4686036001307275018300),(841,4685909895568832315421),(842,3416421),(843,1878069769794920477),(846,3416445),(847,1720444884832018494),(848,3383679),(850,15101255887),(856,13208364209916567396422),(858,4686036011203483729982),(861,38085074455495893286748226),(866,3416405),(869,3514721),(871,563016480854622237),(872,14899929223),(876,932333093527847048),(879,139102986403949),(880,1612358492500041769),(881,17047691390),(882,2039934),(885,262470492037476332793191841836),(887,3088693),(889,66524010545172),(891,139102516387988),(892,3416373),(894,1612349146651205673),(896,762659319474213650280250245124),(897,15053020599039849799746),(898,69827109388336),(902,1148557008301629628),(906,3121529),(908,1116968032187777040),(909,1445688469291941908),(910,21475328041),(912,170432825540646),(917,169328817643556),(919,572024231006421096),(920,66526963810396),(922,1116978477548609557),(923,139102919516317),(924,21475876912),(925,544992736026787920),(927,170432825565222),(928,1531278304836354068),(929,544991083806138388),(930,436900847075967036),(933,1008892084881104917),(934,123314344747336099095494722),(936,193520556818449),(938,193528073035868),(944,1585320401457291293),(946,170432825810982),(947,69827377725500),(950,307041168527758110209454940188),(954,127558718095469),(955,175930249445405),(956,7674638256169058181253),(957,7674638264415596716168),(966,1153045214095081632),(967,9445746396066401747101),(970,4686036011203080994878),(972,140202833797318),(974,572017632124321840),(975,13208364209916567396390),(979,1819630178432155689),(980,1720444885033402430),(981,8120680496),(982,1135033560404377661),(984,1819630178432040989),(986,16644513833),(991,382840057213919282),(992,1117015317564457080),(993,14429184071),(994,4686035998008270356542),(995,572010485097603134),(996,193520556802125),(998,1531305792627163204),(999,136354743525417),(1000,1531277205727518788),(1001,1585335794821406800),(1002,1585336894333083733),(1004,66527432966152),(1012,32040113293508673926610965),(1018,1657384043480211504),(1019,122408425186410819356295234),(1020,119688342092277903713206338),(1021,1576329145188327502),(1022,222122824515613),(1023,1585335794821480533),(1024,1585320400853245969),(1027,11363649242107862130708),(1033,7674638264415596716172),(1034,170431214927919),(1038,1531279404817883141),(1042,1720444883556876350),(1045,15369732309),(1046,1603340847884836900),(1047,572025880273862718),(1049,1531276106215890964),(1054,169328817643540),(1056,1013431976714281105),(1057,69827377668125),(1059,1531277205324726301),(1063,15369674900),(1064,2535563671855448907461402672087084),(1065,10773132750418941878293),(1066,13134550210374361653293),(1067,193520556802065),(1068,21475344401),(1069,1842030525804879918),(1070,932341890627543176),(1073,1711436585126027349),(1074,11879260222),(1077,767554864691482106759353827332),(1079,1531292598890307652),(1080,210015244632123),(1081,732893450322907290215616159782),(1082,21475876905),(1085,1026943868463816800),(1087,3911007014740493189124),(1089,1819630178432172085),(1090,224857241894961),(1095,1396185707030372393),(1096,127008962682917),(1099,1819512527667970077),(1100,7674566190327542120583),(1101,8560118009301034123409),(1104,1153060608130384085),(1105,1819630178432000029),(1106,8120664105),(1107,222122824515644),(1108,96717976684280812919078941),(1111,13134568226422339477509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752573,get4 s2752573 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752573 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x70c15e813d0c6d 0x40c123802f0072 0x1e7c0ac817d0b3e 0x150436587390bbe) (w 0x164c2c6859109e2 0xde41f686170c9e 0x3ec0d6402f874e 0x37c0d640398ca2)) (q (w 0x118c20b80dd02aa 0xfb430b864f005e 0x108c32682070ca2 0x195c01c864b035e) (w 0x192409586510842 0x552017c13b08da 0x192c10382190c5e 0x185c32780df01f6))) (q (q (w 0x192432b84230c9a 0xe4201cc16303a6 0x234276413d8782 0xfb4103821909ce) (w 0x192a046c3a706f2 0x185c327808d027a 0x7bc01c84230c9a 0xbc0e984530bae)) (q (w 0x195c09d846d0c92 0x422017c12b0842 0x195c0cc82070f7e 0x74c01cc02f0842) (w 0x108c01b864c811b 0x5f444d859e806f 0x426103873910b2 0x14f42ae81a30561)))) (q (q (q (w 0x13c435086f90442 0x40c08484e709d2 0x81c1f6864f031a 0x3aa084c19901ba) (w 0x18dc42d85e90e9a 0x1be436580b10072 0x185c32784e909de 0x66406e83c507da)) (q (w 0x108c32680110c92 0x4ac2108657005e 0x18dc1c682e28073 0x183c17d830708b6) (w 0x101c2cf804f025a 0x1ce442c83f902fa 0x193c24a833f0072 0x81c04683ed0c2e))) (q (q (w 0x192408483a70c96 0x195c01783c50022 0x108c326812b0842 0x374103805e8023) (w 0x10e400840398332 0x108432b802f006e 0xbe04481268023 0x141a01bc0fb0179)) (q (w 0x12443ec405f86b2 0x7040b380d68113 0x15c4278848d0432 0x1fc0ef84330bde) (w 0x2c60408388811b 0x17a06bc4230c99 0xc284405f869e 0x3ae111825481bb))))) (q (q (q (q (w 0x19207dc3cb0aa1 0xf24079400d801a 0x216042834680cb 0x2f2017c1e9005d) (w 0xf0c05e40f38326 0x49e1de80bc8213 0x2f2095c1910179 0x12405e404f809e)) (q (w 0x43608680bc8093 0x2f2087c10f0179 0x3f405e40f781ee 0x13602680bc81fb) (w 0x2f2096c6510179 0x2040de40bd8252 0x4ee01b83928253 0x4f6219871504c1))) (q (q (w 0x55611e85350d75 0x47a0acc47b04e5 0x6428b411f883a 0x10cc04686050ae2) (w 0x52046c07f03be 0x1064057401583ce 0x39c28782d9083a 0x39e38d88a6815f)) (q (w 0xce07e82430065 0x18e207ec12b1025 0x58e03d8087109e 0x8fc1df82770069) (w 0x20943e180f4806b 0x1a40e140f58d42 0x31c06580a70152 0x354018879880d3)))) (q (q (q (w 0x3cc0b040318006 0x9ba053c0f700b2 0x51c0b940a9910a 0x3de15386b0818f) (w 0x120b0c19b09ad 0x1c4039805b00c6 0x18e33984c280b7 0x1d3415580f701e1)) (q (w 0x120c42b87510956 0xb429c808908ea 0x1b2c2b2853d0946 0x5c40a580870ade) (w 0x12dc2198571091a 0x128c016816c80e3 0x3c626184330ae2 0x1c207bc0330385))) (q (q (w 0x1c6324864d0c9e 0x1c40b3c3ad0c99 0x17f42dc40718852 0x74c0f081df0caa) (w 0x1c62148071096e 0x1832053c3e5014d 0x1c431b416d8486 0x42401940718852)) (q (w 0x2c60f380b08067 0x5660b5881d02b1 0x4d4453819d098d 0x8d41ed808903ea) (w 0x13c401683870c6a 0x19cc1bc85670d2a 0x5ae21785650ae2 0xb43ec80190111)))))) (q (q (q (q (q (w 0x229c42a88528113 0x5ac0448135095e 0x8443740898cda 0x9cc15184c10dd6) (w 0x17a439885290e76 0x15c4278802d0ce6 0xe7c2b786cb0d8a 0x1a7418484e30892)) (q (w 0xbda010c42f0ace 0x159c34a83790426 0x4d621785650a7a 0x2f408682e70365) (w 0xdc05381d10256 0x13c0f685d70212 0x192c1bc8088821b 0x1a5403c859f021a))) (q (q (w 0x15642b2853d0ace 0x15bc36585e90ada 0x16e4217857109e2 0x22630b864f00ee) (w 0x8415c83d702a9 0x195418487d30ffe 0x193403885e90112 0x1a7432486170c9e)) (q (w 0x10bc2b786cb0ace 0xc7c0a840218852 0x13c42080d304ce 0x1042044c003059a) (w 0x43643187f50bce 0x63c0c281d90eea 0x28a0a8c67303fa 0x6c2cf82df05f6)))) (q (q (q (w 0xd4c3d883e7007a 0x16e404086730fb2 0x185c327846b04fe 0x159c362857109e2) (w 0x4ac0e840a38862 0xa54030805900e6 0xb9c07b4061809e 0x424027800d00c2)) (q (w 0xdc0a8859f059a 0xd4c30b85d70212 0x2c42dc864f019e 0x18340e140f78caa) (w 0x13c006806105ce 0x4d40fe859f059a 0x20b4220822f01be 0x3dc32583d709fe))) (q (q (w 0x2c42dc8353019e 0x193c2eb80a30caa 0x1a54362857109e2 0x15b42ac85670d3a) (w 0x84214864d0862 0x86214816700e2 0x84030c4290c6d 0x12402681c28043)) (q (w 0x1d8410688a88093 0x1c62f4802d0616 0x33402c80f300e9 0x8621380208147) (w 0x16f423d80e100c5 0x128c016808705ea 0x12042198571091a 0x84219856d0ab2))))) (q (q (q (q (w 0x414439840a80c7 0x764032810c81c3 0xee438e867303ca 0x1a74362857109e2) (w 0x62c2b685590ace 0x8740f281a080cb 0x16f4278818b0e3a 0xee421785710946)) (q (w 0x41617381ae81ef 0x12e07f804b02d9 0x62c2b4801900c9 0x10bc2b884b901b2) (w 0x6fc3b640658772 0x19403b854d0ce6 0x185c031818b01b2 0x12f421486490c9e))) (q (q (w 0xee421785710972 0x10a43268021020e 0x484070823880cb 0x1f4426581d701f6) (w 0x60c45188a50f56 0x16e4116830f00e2 0x192432786170896 0x1b142b884b909e2)) (q (w 0x15642b786cb0ace 0x62c1dc842f0ada 0x94c08883a280e3 0x7ac0a181d10776) (w 0x3dc0e981c5020a 0x153410e87b50ce6 0x62c03880b30002 0x185c0318003085a)))) (q (q (q (w 0x13c421486490c9e 0x841dc842f0ae2 0xf4a031c0650732 0x1bf406c8281029a) (w 0xfac326840f0816 0x8041028469084e 0x840c583b903fe 0x62c10e865508d6)) (q (w 0x14f42ac80f70042 0x15942b684f10972 0x193c03184310ae2 0x10a401083b90c2e) (w 0x18e18687c88043 0x11d404f84ab0239 0x840304017802e 0x18601683e68043))) (q (q (w 0x7540cc881502c1 0x912032c539107a 0x45a038c3cf0796 0x12f4447820710fe) (w 0x2ce19f8152813f 0x1234030819b0909 0x18444140e189e2 0x83c03440f789e2)) (q (w 0x15e001805700b2 0x2ca02ec08700b9 0xbf442d86eb0e06 0x7540ee8207060e) (w 0x13b41af861880d3 0x6041fa821d0f3a 0x74c22e83d500d2 0x19ec17d820700ba))))))) (q (q (q (q (q (q (w 0x10a434484710c5a 0x228202ec42506ba 0x189422f8471004a 0xd7417d864300d3) (w 0x1084323405d80ba 0x176212805c81f7 0x10ac34486810ce9 0x19ac04a833b06b6)) (q (w 0x78432185c30236 0x17434383090622 0x61c00f84d680bb 0x205439586090402) (w 0x12f4246828f043e 0x3fe0cc81e109e2 0x39a02ec42500b9 0x39e043819907ce))) (q (q (w 0x196a082c3550009 0x81c07a410d8696 0x29e0fc80a68223 0x8aa08bc0070c85) (w 0x46e1a780cf0e6e 0xbec05580cf01b5 0x2ae02e84250cc2 0x36e3438315022d)) (q (w 0x2ac08bc6150b85 0x35406d411d884a 0x198417d811d0d12 0x109405585c300ba) (w 0x2ae1f6814880bb 0x134a06ac2d50c8d 0xfc409b40db87ea 0x10a40b28688823b)))) (q (q (q (w 0xcdc034412180fe 0x161407f802a80d3 0x1a434383d70452 0x19ec02e80250cd6) (w 0xe401540698c5a 0x38201cc62d0cf6 0x135442b853104ae 0x3f40a040e1810e)) (q (w 0x15c23e82b70146 0x3341ad825706ce 0x3dc28d40fd8006 0xd9c15c86bb1066) (w 0x3fe04385e906c2 0x3de07f80f70a61 0x80410281dd09ad 0x18b407e80f701ce))) (q (q (w 0x19ec07085a90d12 0xe4070871900ba 0x4842e180690c86 0xe6330867b00ba) (w 0x4bc2f487f706c1 0x128425184ef0a62 0xd9c167850080d3 0x14c416c85e906c2)) (q (w 0x38624e84a30d8a 0x133429e86e10055 0x943358199100e 0x1fc214868901cf) (w 0x39a07bc0390b86 0x10a437b868900f6 0x17a429d836081cf 0x94424e85270b7a))))) (q (q (q (q (w 0x158c34340fd810e 0x3dc01280e70cd6 0x11dc1a440258072 0x5ec0ca40e783be) (w 0x1b64065807300b2 0x111c03382c7056a 0xc06685610f82 0x1f3c1ea80ae80e7)) (q (w 0xce414e845d0cd6 0x1ce39b80728197 0x2840e9803b0196 0x1a24238806901fa) (w 0x1224343862d0cf6 0x170c04386130b52 0x1a602e866101ce 0x5dc05781f10dbd))) (q (q (w 0x1d4037866b0f9e 0x1cc19c82cb053a 0x384050803b00ae 0x18b433d835b019a) (w 0x170c04386130b52 0x1a422f805d01ce 0x190c24486870072 0x960018661004a)) (q (w 0x502019c04d0065 0xc0f840398006 0x13600181ee8077 0x74202bc003088d) (w 0xc06040698006 0xe001803480df 0x9408b80310d11 0x7414380548063)))) (q (q (q (w 0x86405b80b90396 0x63c0c084e9094e 0x15d40178697099e 0x1a1c0ef867b0a52) (w 0x21c02e85c30062 0x7601280070c86 0x94017c3310235 0x2741314031803a)) (q (w 0xe5c084824b0cd6 0x175442080890cea 0xb340d5846f069a 0x7f42d4871901a6) (w 0x1a1c0f0848709d2 0x190c043805d0062 0xc600e8025000e 0x190c043805d0229))) (q (q (w 0xbc0188025000e 0x1e3200ec01d004a 0x109400e402588de 0xc63c78050803b) (w 0x1ba01ac01d0ca5 0x740084051866e 0x15601a85dd006a 0x1162008c0110ca9)) (q (w 0xd201dc12b0076 0x7432685cb0dca 0x7602a80350846 0x1c439c81010169) (w 0x15c425e84f10e7e 0x7421985650d42 0x29423d84a4806b 0x181c10581cd067a)))))) (q (q (q (q (q (w 0x1cac00f802d088a 0x66424681a500fe 0x1560a3814e803f 0xf3c1e582450d05) (w 0x1be046801c80bb 0x1ce33c84290c99 0x22634584290ca9 0x1992046c1a7013d)) (q (w 0x86204ec6490852 0x6640b4820710fe 0x66443540a58106 0x193c2148682815f) (w 0x7741348598816f 0x19dc08685be8173 0x7409281fa8183 0x171c37b86468197))) (q (q (w 0x11405a873e81c3 0x10dc2b8848d097a 0x81c06540e7803a 0x3c2065c0e70106) (w 0x10dc2b8848d008a 0x109c0704045803a 0x2fc022807b010e 0x1cc21b8571091a)) (q (w 0x10a43254045803a 0x11404440e78cde 0x19cc00e40458196 0x1cbc05b4045808a) (w 0x7402283cf0796 0xc843aa80dc808b 0xd92065c82b05f6 0x1f542f484bf07f2)))) (q (q (q (w 0x4bc30e80cb0c7a 0x1b2c2b884f1074a 0x30400e84330ade 0xb4022867700de) (w 0xd40ea801e8183 0x10cc2b286a10ae2 0x9ec10e401f803a 0x47c380818f0956)) (q (w 0x28424980850086 0x1b1425184f1025e 0x123417a80870ace 0xd600e84330ae2) (w 0x1a8402e842b0181 0x7421484330aca 0x10c21580728087 0xcc441584788087))) (q (q (w 0x193c1bd803480bb 0x16e402e863708f2 0x74327802d00de 0xb4022801f0c92) (w 0x195a00fc0430caa 0x10c326801f084e 0x1bcc0a5883c803f 0x1bdc2df4035803a)) (q (w 0x1ec043807f0c7a 0x10cc37780348087 0x10ac00e86770086 0x37c25a4045803e) (w 0x18dc0ee85a30e56 0x15c42468035010e 0x1934093801f0866 0x7e00e8199008a))))) (q (q (q (q (w 0x1bcc2b880e5013d 0x19c403980430866 0x23201ac02d003a 0x10e0168199091a) (w 0xd600f842b0069 0x17aa022c2cb0261 0x22443254035806a 0x17600e87430de6)) (q (w 0xd43278043003d 0x10e00e84330ae2 0x20c339887f1149 0x84327861700ba) (w 0x7c021801d0cae 0x2ba00fc0350c9a 0x81c05c821903aa 0x38201ac02d00e2))) (q (q (w 0x2dc032807b010e 0x2fc29c802d006a 0x123425184bd09e2 0x10cc2b286a10ae2) (w 0xd600f801d0852 0xb40ee81d50b1d 0x163a021c199102a 0x86439581450402)) (q (w 0x13c403280430bde 0x2054016848d0946 0x10cc2b884bd0332 0x4ac3bd4043803a) (w 0x96c0668051008a 0x193c0214051809e 0x196010865680bb 0xd600f803500b9)))) (q (q (q (w 0x16aa02ec1630cb1 0x19fc021406f8012 0x16a00fc035003e 0xd63bc81c3008e) (w 0x4f2021c3590209 0x159c34e83d1005a 0x16e00e801f0866 0x20e2e384290b71)) (q (w 0x128c14785390341 0x17bc2b8814509e2 0x78400e83950866 0x16c01680b7003e) (w 0x216010864680b7 0x1922046c34f0129 0x18da04fc65b0856 0x1ec21585490522))) (q (q (w 0x16fc148863c815f 0x1fc043807b015e 0x1c1488548815f 0x21c00e824100f6) (w 0xea413c40b9803e 0x173417480e7045e 0x2e404180850656 0x7c0f0801d015e)) (q (w 0x1fe03f808700f6 0x12f429e83a90149 0x15942b6809f09e2 0x27402e84330ae2) (w 0x7403f865d0c36 0x1234304405b80b6 0x7c00e84330ae2 0x11401a401d80b6)))))))) (q (q (q (q (q (q (q (w 0xccc02b854a803f 0x1201ac2e50642 0xd641aa836b0476 0x18ac01a405b812a) (w 0x1760058008806b 0x1fe189830306c5 0x171421585a70a5d 0x22433f884f012e)) (q (w 0x7aa043c01d0caa 0x14bc2868013027e 0x195204ac01d040e 0x21e0438663000e) (w 0x27e10380f50ac9 0x4241c940a5886e 0x2be00e8037047e 0x20ac05681b90665))) (q (q (w 0x135a056c01d010e 0x7140f18205007e 0xa64452821d0b72 0x185c21687b50316) (w 0x10dc2b884a309e2 0x2bc327801d0772 0x7404780ad010e 0xfa043c425007f)) (q (w 0xe201fc0870022 0xfb415740878246 0x2e61038118815b 0x25c0d740138026) (w 0x1ce42a6808303a6 0x15c427887770772 0x7401f818b0bc6 0x27404b8290817f)))) (q (q (q (w 0x2fa060c01d0106 0x7404780af0f6a 0xfc2248002811f 0x14d2001c01d011e) (w 0xebc056403f8eea 0x41c1d7828a811f 0x7da056c3ed011e 0x10ac31e40af803a)) (q (w 0x2fe2db852f075a 0x18fc1ae8471015e 0x8432382410c8a 0x5e404340cb8006) (w 0xe0c033885d0052 0x29c0668057008a 0xdc39b83250672 0x2fc014c01d009e))) (q (q (w 0x1354398859d0676 0x81c31f80cb05f6 0x8432382410c8a 0x18dc323826d0006) (w 0x42a022c0030042 0x6fc3fc84b307da 0xc1c0f5860710e2 0x15e00e81470612)) (q (w 0xd9c19f87e9038d 0x1dc1ba80570e62 0x1c439c87d50432 0x128c25e84f1040e) (w 0x1a842b386c50ae2 0x10cc2b786cb0aca 0xbec05780d480af 0x19e1ae84710006))))) (q (q (q (q (w 0x48c01c812b003d 0x12405180cd05da 0x71c2d586bb00f6 0xd9c42b82b70572) (w 0x20c12c806706c2 0x15c34180770bd2 0x15c42518021006e 0x15bc36585670d8a)) (q (w 0x7400180450866 0xa9406c83e08073 0x121402a80c70296 0x19cc1dc818b0f56) (w 0x1842a787a710ea 0x156401c85bd0902 0x15b427884a30972 0xb402284330ae2))) (q (q (w 0x1a7426f83908073 0x7428a81b4808b 0x138c24c817e8093 0x95c278869d00c2) (w 0x1a1a02ac5310a4e 0x18617d8309015e 0x190c1ae845f08e2 0x1f0401440678006)) (q (w 0x2a203dc0af053a 0x149c39c80878bd2 0x76419f804509d2 0x1a1c21e87670f8a) (w 0x19c26a85a900f6 0x11c408480370cf6 0x1f1c329835d08be 0x740018643040e)))) (q (q (q (w 0x211c28988a8808b 0x124412b801b0bd2 0x22a2033c30b0142 0x128c27785310bd2) (w 0x2ca033c0670942 0xc2c26a80670572 0x1f1c02285c30e6a 0x19ec0018643040e)) (q (w 0x1ee04c8688808b 0x11601c802d008a 0x127c365822103e5 0x139c27584ef0d42) (w 0x62c10387390f8e 0x19ec0018643005a 0xe403d80450072 0x5618580148073))) (q (q (w 0x10f43b381d30091 0x215c2458040808b 0x12e00e804a8093 0x109404cc0030c6d) (w 0x112053c0390147 0x195a022c0110612 0x29c02280a98842 0x10941df8037025a)) (q (w 0x622022c01d0072 0x5e40344047808e 0x1402c824d0706 0x3402385051132) (w 0x70a002c01d019a 0x7c00282e70096 0x1600e80cd001a 0x142dc80810029)))))) (q (q (q (q (q (w 0xae419d86bb05da 0x1f4c3ff85e9056e 0x124327859f00aa 0x28c32b80110612) (w 0x11408383af015a 0x19340168039084a 0x1601c8423084a 0x25a006c01d0365)) (q (w 0x740484015803a 0x11600e819e8073 0x7b2023c01d01dd 0x740264049803a) (w 0x13600e82588097 0x6ea000c01d0001 0x7413a4055803a 0x1a600e81ac80b3))) (q (q (w 0xa7a040c01d035d 0x740894091803a 0x24e00e8092812f 0x6a2051c01d0271) (w 0x7409d40a7803a 0x2fe00e812c8167 0x214a01bc01d006d 0x7400b40c7803a)) (q (w 0x760e78068802f 0xfa034c0c505b1 0x1a7435083cb00fe 0x10cc2b38565105e) (w 0x1401680030482 0x210c2e1403f840e 0x24604880a680ff 0x2bc14e805f0051)))) (q (q (q (w 0x1d9416d4029800a 0x2f400d810300bf 0x1ce4050817d0922 0x168402780290e96) (w 0x12f425186c50bbe 0x11c42b8856709e2 0x117c016842d0866 0x42401b80030c72)) (q (w 0x10943304029800a 0xa600280290143 0x2b432d40af84da 0x1405786610846) (w 0xa600286630052 0xa9c20c80690af5 0x55c1d0839d1066 0x5c29e83b907da))) (q (q (w 0xfc0144017820e 0x140508109006e 0x5c215865a80d3 0x15c425c85670d8a) (w 0x1a41dc84330aca 0xb400186390cba 0x196a00bc00506f6 0x5c3308423011e)) (q (w 0x14014843d00d2 0x29200bc0050c92 0x1742d24029875a 0x19dc3d5818f0d4a) (w 0x5c014c2070052 0x42401b803f00bb 0x34442e800a80d3 0x1c642d4817d0012))))) (q (q (q (q (w 0x1aa050c5df0e72 0x1b2035c2bb055a 0x1ac2bd80530582 0x14c01e857c80a7) (w 0x2c00485a9031e 0x209420a84430d4a 0x1a8436284970d3e 0x1cd427384e909da)) (q (w 0x81c01780a10b86 0x16a2004c67b0d0e 0x6ac27880d30bbe 0x1a7c237807f0b26) (w 0x10f4224845f040e 0x1a432186750012 0x14016800306f6 0x8ca004c017084a))) (q (q (w 0x147c29183e90cfa 0xe6c153857b0682 0x209420984150886 0x14f42b386c508c6) (w 0xfb421b85650d42 0x26215800880a7 0x2405684250ce9 0x1774343405d80ba)) (q (w 0x176215805c80d3 0x242035c26d0011 0x85c33a85bf077e 0x23c001806b06a2) (w 0x240c5805d087a 0x2f2004c42b002e 0x424103803710ca 0x13c42ef859f009e)))) (q (q (q (w 0x3200bc4330ae2 0x2cc025822f0f9a 0x107434f864d021e 0x5c0818721082e) (w 0x195425e86c50d42 0xfc2b885670aca 0x26410381090866 0x72006c0370012)) (q (w 0x5e0848037017e 0x194a00ec0110ca5 0x112400b800d0012 0x36004800d003a) (w 0x35c329401784da 0x7421e808f006f 0x260048017001a 0x1ba006c0850c85))) (q (q (w 0x1a941f3800b007a 0xa6c04187fd0fb2 0x13c405b8089005e 0xca005c4330ae2) (w 0x2c404180a70126 0x19e41d6800b0892 0xb400180210856 0x2431240178012)) (q (w 0x274001800d002e 0x194a00bc009000a 0xc00b803380ca 0x5e00486e50012) (w 0xf633280210cc1 0x16ac16680d10049 0x1cc25c81070082 0x2c21585710892))))))) (q (q (q (q (q (q (w 0xb401083b90862 0x2401e8017001a 0x243128003000a 0x240018032800b) (w 0x162128003800a 0x108400280090cad 0x71c1b340038006 0x1624d85110a4a)) (q (w 0x70a004c0650039 0xe402180590da2 0x1a1a00bc0350c56 0x16c00b85c307fa) (w 0x27c3d6401d840e 0x10ac30e842f0b2a 0xc103805b002e 0x4e0098094804b))) (q (q (w 0x4a00ec0250039 0x1a8400081b10ce6 0x4e2b8856509e2 0x190c2f08431040e) (w 0x76001801d0c7e 0x81c1d980130861 0x74329864b0c9e 0x1b3c33140138006)) (q (w 0x81c02d80170b76 0x18e4330864910f6 0x3b2009c0030026 0x7c00ec00301e6) (w 0x1cdc02480cd009a 0xd61838368804b 0xb401cc00100ad 0x1cdc00f403d8006)))) (q (q (q (w 0x17a00fc04d019a 0x75c1f380b5046a 0x19642dd874b0ffa 0xfe00182070432) (w 0xe14417865f01b5 0x5f401f801f0cc6 0x12f433987390362 0x19642b3869d0d8a)) (q (w 0x177c2d0820710f6 0xc219857109e2 0x15c4278802d10ea 0x21ec10380530866) (w 0x15943508071007a 0xc01680130866 0x1a1c00e801e807b 0x763a287c503a6))) (q (q (w 0x13c436580870439 0x1d9c2c2858303b2 0x1a1a01fc207070a 0x7419f803f004a) (w 0x11c403084d50b52 0x1f1c335867b005a 0xc103845f0cc2 0xf9c12b8800803b)) (q (w 0xc2c0eb88970dd6 0x1a4c09980f8804b 0x78c012403f840e 0x1b143658128804b) (w 0x19a020c4e909de 0x10410e8101004a 0x1426c86a1007e 0x1cd41858693067e))))) (q (q (q (q (w 0x43e3801d0b86 0x19ec3358661040e 0xc0168013007a 0x192430b8038800b) (w 0xc00286530026 0x8d43a080e8800b 0x2040ed80548027 0x18dc00880bf002a)) (q (w 0x185c21680370586 0xc325864f0022 0xc44013401d884a 0xdc325864f0b72) (w 0x7421286170022 0x760018005085a 0x1400e84250c91 0xfb408382a8803b))) (q (q (w 0xc000801c804b 0x1964045801c804f 0x1421180270cb6 0xc1410840058006) (w 0x1d9c2ec8465062e 0x141ae81e7040e 0x170c316867b087a 0x142158028803b)) (q (w 0x140508068804f 0xa408884e68053 0xaa014c0270056 0x9c3358029074e) (w 0xd3c17540298006 0x9433a8005049e 0x9c01480030f9e 0x2144215800e804b)))) (q (q (q (w 0x1a8422680c303b2 0xfd41f984f10d3a 0x15c42b385650796 0x1c1208433105e) (w 0x1124016800508be 0xc05c8207087a 0x34c0d5400f804a 0x14003864300fe)) (q (w 0x16a422f844908de 0x110406d40278bbe 0x1a743d4815b070a 0x10f427384e90d42) (w 0x234321802707ae 0x19ac33d8207003a 0x140168025001e 0x116a007c4250006))) (q (q (w 0x217403a84b102be 0x165410e81d302fa 0x10c42b884f1059a 0x81c2da859f01a2) (w 0x14007864b0766 0x16d42cf804f0006 0x4432a86530766 0xc103800f0c96)) (q (w 0x6406387d8800b 0xfec14484ab008e 0x7640f286eb0d2a 0xbbc1fa83f30ace) (w 0x1ad42818431051a 0x185c32983b30f2a 0x141eb82070c9e 0x46001800f0c96)))))) (q (q (q (q (q (w 0x61c0ec82a10239 0x154c05d82650156 0xfb41d3837909ca 0xf5c00884230c9a) (w 0x193c3258005087a 0x160018207001e 0xed40458705006d 0x3c32580050316)) (q (w 0x11422c40058006 0x39a007c56b08da 0x142008c0050006 0x10044574019802a) (w 0xf9c39d82250fb2 0x1ff418084e100fa 0x642dc830f1152 0x13c405b85670d2a))) (q (q (w 0x159429e866d0ae2 0x1b2c03c859f06f2 0x10c42b685590ade 0x5c32486570752) (w 0x25a00cc02d000a 0x6400ec3530652 0xc04480170cae 0xfa200bc011000a)) (q (w 0x6623f82fd103a 0x16ac17d803b003d 0x7e002875106c2 0x1cec0db84050f55) (w 0xbcc17887fb091e 0x189c238801f0686 0x13f428f82250492 0xd433680830032)))) (q (q (q (w 0xde4016809d00ee 0x159429e85670d8a 0xea4218856f0d96 0x2c00286830022) (w 0x2400883a9005a 0x5c010868b001a 0x26002807b000a 0x8f41be801b01d5)) (q (w 0xb441eb82f700c6 0x128c2b3869d016e 0x159429e866d0ae2 0x10c42b786cb06f2) (w 0x562005c0050752 0x1b142b884f10612 0x159429e85670d3a 0x3200bc3a90862))) (q (q (w 0x2401680170016 0x13fa005c0050022 0xcac00a82e9045e 0xa0c0118236802b) (w 0xf5c27f882d0146 0x86c04d84850996 0x20c06487770432 0xde41688007002a)) (q (w 0x1a542b884f1016e 0x141d484310ace 0x11bc018878c802b 0xcc0588083019e) (w 0x112400a800d0042 0x27400883a90012 0x1403d80050016 0x19e4002860a8013))))) (q (q (q (w 0x1cc21380050012 0x1b8c004c0050012 0x260048421000a 0x1404e80030002) (w 0xebc21186668003 0xc00487cf076a 0x195c38680888017 0x1c2a681d3000a)) (q (w 0x1a2400e80688023 0x2c00880050006 0xa4a005c0090316 0x2c2ee8329001e) (w 0xd74060400b8002 0x15c427880e3000a 0x2c03d80090bc6 0x2a2005c0050002))) (q (q (w 0x40058005000e 0x1c07d800c800f 0x4c18c400b800a 0x18cc341829b0106) (w 0x1a54362857109e2 0x19bc1db84370ace 0xc002800b0012 0x5742ed83708007)) (q (w 0x107c017846f0386 0x13400080cf069e 0x1434480330006 0xca000c429000e) (w 0x1b940008005000e 0xa 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h44 h56 h58 h59 h64 h79 h91 h100 h108 h120 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752573 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u32 (R u27 Z1554 27) 32),(R u56 Z2862 56),Z4032⟩,⟨(R u12 Z472 12),(R u37 Z1908 37),Z3325,Z4159⟩,⟨Z932,Z2333,Z3649,Z932⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2560,Z3877,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u1 Z44 1),Z1659,(R u123 (R u121 Z3026 121) 123),Z4088⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 Z1959 37),Z3437,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1015 u28 28),Z2361,Z3756,(R Z1015 u28 28)⟩,⟨Z1305,(R Z2619 u59 59),Z3909,Z1305⟩⟩,⟨⟨(R u12 Z158 12),(R u100 Z1753 100),(R u57 Z3112 57),Z4119⟩,⟨Z720,(R u56 Z2027 56),Z3519,Z720⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2404 u15 15) u43 43),Z3787,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1435,Z2688,Z3956,Z1435⟩⟩,⟨⟨(R u79 Z331 79),(R (R u100 Z1865 100) u108 108),(R (R Z3232 u59 59) u64 64),Z4138⟩,⟨Z894,Z2161,Z3596,Z894⟩,⟨Z1128,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3835,Z1128⟩,⟨(R u32 Z1513 32),Z2778,Z4008,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1562 32),(R (R u56 Z2880 56) u64 64),(R Z4040 u43 43)⟩,⟨Z478,(R u37 Z1913 37),Z3333,Z4166⟩,⟨(R u27 Z954 27),Z2341,Z3665,(R u27 Z954 27)⟩,⟨(R u32 Z1199 32),(R Z2567 u58 58),Z3881,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z66 65),(R u37 (R u1 Z1678 1) 37),(R u123 (R u121 Z3037 121) 123),Z4092⟩,⟨(R u79 Z647 79),(R u37 Z1970 37),Z3458,(R u79 Z647 79)⟩,⟨Z1038,Z2367,Z3760,Z1038⟩,⟨(R (R Z1314 u28 28) u58 58),Z2649,Z3915,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1787 u3 3) u36 36) u43 43),Z3158,(R Z4124 u43 43)⟩,⟨(R u79 Z774 79),(R u100 Z2048 100),Z3525,(R u79 Z774 79)⟩,⟨(R u21 Z1080 21),(R u79 Z2412 79),Z3817,(R u21 Z1080 21)⟩,⟨(R u21 Z1456 21),(R u37 (R u21 Z2710 21) 37),Z3982,(R u21 Z1456 21)⟩⟩,⟨⟨(R u79 Z343 79),(R (R u100 Z1870 100) u108 108),(R Z3261 u125 125),Z4143⟩,⟨Z899,(R (R Z2169 u108 108) u122 122),Z3615,Z899⟩,⟨(R u21 Z1133 21),Z2475,Z3860,(R u21 Z1133 21)⟩,⟨Z1519,(R Z2803 u120 120),Z4015,Z1519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u79 Z1599 79),(R (R u56 Z2885 56) u64 64),Z4049⟩,⟨Z495,(R u101 Z1936 101),Z3351,Z495⟩,⟨Z981,Z2345,Z3707,Z981⟩,⟨Z1214,(R (R Z2589 u113 113) u122 122),Z3885,Z1214⟩⟩,⟨⟨(R u65 Z70 65),Z1729,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4099⟩,⟨(R Z669 u69 69),(R u101 Z1986 101),Z3500,(R Z669 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2371,Z3764,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2656,Z3944,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z247,(R u100 Z1800 100),(R (R Z3184 u58 58) u64 64),(R Z4128 u43 43)⟩,⟨(R u79 Z812 79),Z2117,Z3566,(R u79 Z812 79)⟩,⟨(R u85 Z1103 85),(R u79 Z2417 79),Z3825,(R u85 Z1103 85)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u101 (R u85 Z2736 85) 101),Z3992,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z403,(R u101 Z1890 101),(R (R Z3315 u96 96) u120 120),Z4148⟩,⟨Z906,(R u37 Z2287 37),Z3619,Z906⟩,⟨(R u21 Z1143 21),(R Z2484 u108 108),Z3864,(R u21 Z1143 21)⟩,⟨Z1536,(R u56 Z2813 56),Z4023,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u57 Z2926 57),(R Z4084 u43 43)⟩,⟨Z505,(R u101 Z1940 101),Z3417,Z505⟩,⟨Z1001,Z2353,Z3713,Z1001⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2594,Z3904,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1735 u36 36),(R u123 Z3085 123),Z4115⟩,⟨(R Z697 u16 16),(R u56 Z2019 56),Z3510,(R Z697 u16 16)⟩,⟨(R u85 Z1066 85),Z2375,Z3780,(R u85 Z1066 85)⟩,⟨(R u27 (R u11 Z1353 11) 27),(R u56 Z2665 56),(R Z3951 u43 43),(R u27 (R u11 Z1353 11) 27)⟩⟩,⟨⟨Z287,(R u100 Z1848 100),(R (R Z3207 u122 122) u125 125),Z4133⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2140 u44 44) u58 58),Z3572,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1109 85),(R u79 Z2426 79),Z3829,(R u85 Z1109 85)⟩,⟨(R u32 Z1504 32),(R u56 Z2765 56),Z4000,(R u32 Z1504 32)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u101 (R Z1904 u69 69) 101),Z3319,Z4153⟩,⟨Z923,(R (R Z2325 u105 105) u125 125),Z3639,Z923⟩,⟨(R u85 Z1159 85),(R u57 Z2490 57),Z3873,(R u85 Z1159 85)⟩,⟨Z1546,Z2824,Z4027,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1557 32),(R u56 Z2863 56),Z4033⟩,⟨(R u12 Z473 12),(R u37 Z1910 37),Z3327,Z4160⟩,⟨Z936,Z2335,Z3651,Z936⟩,⟨(R u32 Z1193 32),(R Z2562 u58 58),Z3878,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1666 1) 37),(R u123 (R u121 Z3027 121) 123),Z4089⟩,⟨Z618,(R u37 Z1960 37),Z3439,Z618⟩,⟨Z1029,Z2362,Z3757,Z1029⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2643 u113 113),Z3910,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u100 Z1754 100),(R u57 Z3117 57),Z4121⟩,⟨Z722,(R u56 Z2031 56),Z3521,Z722⟩,⟨Z1076,(R (R Z2408 u15 15) u43 43),Z3789,Z1076⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R u100 Z2689 100),Z3958,(R (R (R Z1445 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z333,(R (R u100 Z1866 100) u108 108),(R (R Z3233 u59 59) u64 64),Z4139⟩,⟨Z896,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3602,Z896⟩,⟨Z1129,(R (R Z2459 u16 16) u64 64),Z3854,Z1129⟩,⟨(R u32 Z1514 32),Z2796,Z4011,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u27 Z1566 27),(R (R u56 Z2881 56) u64 64),Z4043⟩,⟨(R Z484 u9 9),(R u101 Z1933 101),Z3337,Z4167⟩,⟨(R Z959 u3 3),Z2342,Z3666,(R Z959 u3 3)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2579,Z3882,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1692 65) 101),(R u123 (R u121 Z3039 121) 123),Z4093⟩,⟨(R u79 Z648 79),(R u37 Z1972 37),Z3488,(R u79 Z648 79)⟩,⟨Z1040,Z2368,Z3761,Z1040⟩,⟨Z1326,Z2651,Z3917,Z1326⟩⟩,⟨⟨(R u100 Z180 100),(R u100 Z1796 100),(R (R Z3179 u58 58) u64 64),(R Z4125 u43 43)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u100 Z2050 100),Z3540,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 Z1081 21),Z2413,Z3820,(R u21 Z1081 21)⟩,⟨(R u21 Z1461 21),(R u37 (R u21 Z2716 21) 37),Z3984,(R u21 Z1461 21)⟩⟩,⟨⟨(R Z378 u16 16),(R u37 Z1875 37),Z3293,Z4145⟩,⟨Z901,(R (R (R Z2218 u75 75) u105 105) u108 108),Z3616,Z901⟩,⟨(R u21 Z1140 21),Z2477,Z3861,(R u21 Z1140 21)⟩,⟨Z1525,Z2806,Z4016,Z1525⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1601 u91 91) u96 96),(R u57 Z2923 57),Z4081⟩,⟨Z502,(R u101 Z1937 101),Z3357,Z502⟩,⟨(R Z988 u91 91),Z2346,Z3708,(R Z988 u91 91)⟩,⟨Z1220,(R (R Z2591 u113 113) u122 122),Z3886,Z1220⟩⟩,⟨⟨Z87,Z1730,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4101⟩,⟨Z671,(R u101 Z1997 101),Z3501,Z671⟩,⟨(R u85 Z1060 85),Z2372,Z3775,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u56 Z2658 56),Z3947,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z262,(R u100 Z1801 100),Z3199,(R Z4130 u43 43)⟩,⟨Z818,Z2126,Z3568,Z818⟩,⟨(R u85 Z1105 85),(R u79 Z2418 79),Z3826,(R u85 Z1105 85)⟩,⟨Z1500,(R u101 (R u85 Z2742 85) 101),Z3996,Z1500⟩⟩,⟨⟨Z404,(R u101 Z1891 101),(R (R Z3316 u96 96) u120 120),Z4149⟩,⟨Z908,(R u37 Z2290 37),Z3620,Z908⟩,⟨(R u21 Z1144 21),Z2485,Z3866,(R u21 Z1144 21)⟩,⟨Z1543,(R u56 Z2814 56),(R Z4024 u43 43),Z1543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u57 Z2927 57),Z4085⟩,⟨(R Z506 u76 76),(R u101 Z1941 101),Z3432,(R Z506 u76 76)⟩,⟨(R Z1011 u28 28),Z2356,Z3715,(R Z1011 u28 28)⟩,⟨(R u57 Z1242 57),(R Z2615 u59 59),Z3905,(R u57 Z1242 57)⟩⟩,⟨⟨Z141,(R u100 Z1749 100),(R (R Z3104 u108 108) u122 122),Z4116⟩,⟨Z715,(R u56 Z2021 56),Z3512,Z715⟩,⟨(R u85 Z1068 85),Z2382,Z3783,(R u85 Z1068 85)⟩,⟨(R u27 (R u11 Z1355 11) 27),(R u100 Z2676 100),Z3952,(R u27 (R u11 Z1355 11) 27)⟩⟩,⟨⟨Z288,(R u100 Z1850 100),(R (R Z3209 u122 122) u125 125),Z4134⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2141 u44 44) u58 58),Z3574,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1110 85),(R u79 Z2427 79),Z3830,(R u85 Z1110 85)⟩,⟨Z1510,(R u56 Z2766 56),Z4002,Z1510⟩⟩,⟨⟨Z459,Z1905,Z3321,Z4156⟩,⟨Z924,Z2329,Z3641,Z924⟩,⟨(R u85 Z1170 85),Z2541,Z3874,(R u85 Z1170 85)⟩,⟨(R Z1547 u96 96),Z2832,Z4028,(R Z1547 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 (R u27 Z1558 27) 32),(R u56 Z2869 56),Z4036⟩,⟨(R u12 Z474 12),(R u37 Z1911 37),Z3328,Z4161⟩,⟨(R u27 Z941 27),Z2339,Z3661,(R u27 Z941 27)⟩,⟨(R u32 Z1196 32),(R Z2563 u58 58),Z3879,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1672 1) 37),(R u123 (R u121 Z3028 121) 123),Z4090⟩,⟨(R (R (R Z640 u5 5) u9 9) u15 15),(R u37 Z1961 37),Z3445,(R (R (R Z640 u5 5) u9 9) u15 15)⟩,⟨Z1036,Z2365,Z3758,Z1036⟩,⟨(R (R Z1311 u28 28) u58 58),Z2647,Z3911,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z173,Z1758,(R u57 Z3118 57),Z4122⟩,⟨Z723,(R u100 Z2042 100),Z3522,Z723⟩,⟨(R u21 Z1077 21),Z2409,Z3792,(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),(R u100 Z2693 100),Z3959,(R u21 Z1449 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R u100 Z1868 100) u108 108),(R (R Z3234 u59 59) u64 64),Z4140⟩,⟨Z897,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3613,Z897⟩,⟨(R u21 Z1130 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3858,(R u21 Z1130 21)⟩,⟨(R u32 Z1515 32),Z2797,Z4012,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1571 27),(R (R u56 Z2883 56) u64 64),Z4045⟩,⟨Z491,(R u101 Z1934 101),Z3339,Z491⟩,⟨Z968,Z2343,Z3668,Z968⟩,⟨(R u56 Z1201 56),Z2586,Z3883,(R u56 Z1201 56)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1698 65) 101),Z3052,Z4097⟩,⟨(R u79 Z657 79),(R u37 Z1973 37),Z3491,(R u79 Z657 79)⟩,⟨Z1041,Z2369,Z3762,Z1041⟩,⟨(R (R Z1336 u89 89) u122 122),(R u56 Z2652 56),Z3942,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u100 Z183 100),(R u100 Z1798 100),(R (R Z3180 u58 58) u64 64),(R Z4126 u43 43)⟩,⟨(R u79 Z805 79),(R u100 Z2055 100),Z3563,(R u79 Z805 79)⟩,⟨(R u21 Z1083 21),Z2414,Z3823,(R u21 Z1083 21)⟩,⟨Z1470,(R u37 (R u21 Z2719 21) 37),Z3989,Z1470⟩⟩,⟨⟨(R Z379 u16 16),(R u37 Z1882 37),Z3302,Z4146⟩,⟨Z903,Z2276,Z3617,Z903⟩,⟨(R u21 Z1141 21),(R Z2482 u108 108),Z3862,(R u21 Z1141 21)⟩,⟨Z1532,(R u56 Z2811 56),Z4020,Z1532⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1608 32),(R u57 Z2924 57),Z4082⟩,⟨Z503,(R u101 Z1938 101),Z3378,Z503⟩,⟨Z989,Z2348,Z3710,Z989⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2592 u113 113) u122 122),Z3899,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),Z1732,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4102⟩,⟨(R Z693 u16 16),Z2009,Z3505,(R Z693 u16 16)⟩,⟨(R u85 Z1061 85),Z2373,Z3776,(R u85 Z1061 85)⟩,⟨(R Z1340 u122 122),(R u56 Z2660 56),Z3948,(R Z1340 u122 122)⟩⟩,⟨⟨(R Z270 u5 5),Z1809,(R (R Z3205 u122 122) u125 125),(R Z4131 u43 43)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2135,Z3569,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1107 85),(R u79 Z2421 79),Z3827,(R u85 Z1107 85)⟩,⟨(R u32 Z1501 32),Z2753,(R Z3997 u43 43),(R u32 Z1501 32)⟩⟩,⟨⟨Z405,(R u101 Z1894 101),Z3317,Z4151⟩,⟨Z920,(R u101 Z2311 101),Z3632,Z920⟩,⟨Z1154,(R Z2486 u108 108),Z3868,Z1154⟩,⟨Z1544,(R u56 Z2815 56),Z4025,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z2928 57),Z4086⟩,⟨(R Z507 u76 76),Z1957,Z3433,(R Z507 u76 76)⟩,⟨(R Z1013 u28 28),Z2358,Z3746,(R Z1013 u28 28)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2616 u59 59),Z3907,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u12 Z152 12),(R u100 Z1750 100),(R u57 Z3106 57),Z4117⟩,⟨Z718,(R u56 Z2025 56),Z3515,Z718⟩,⟨(R u85 Z1069 85),Z2385,Z3784,(R u85 Z1069 85)⟩,⟨(R u27 (R u11 Z1358 11) 27),(R u100 Z2683 100),Z3953,(R u27 (R u11 Z1358 11) 27)⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1854 100),(R Z3210 u122 122),Z4135⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2142 u58 58),Z3577,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1111 85),Z2435,Z3832,(R u85 Z1111 85)⟩,⟨(R u32 Z1511 32),(R u56 Z2767 56),Z4004,(R u32 Z1511 32)⟩⟩,⟨⟨(R u12 Z470 12),(R u37 Z1906 37),Z3322,Z4157⟩,⟨Z925,Z2330,Z3644,Z925⟩,⟨Z1182,Z2547,Z3875,Z1182⟩,⟨(R Z1550 u96 96),Z2850,Z4029,(R Z1550 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 (R u27 Z1560 27) 32),(R u56 Z2878 56),Z4037⟩,⟨(R u12 Z475 12),(R u37 Z1912 37),Z3331,Z4165⟩,⟨(R u27 Z945 27),Z2340,Z3663,(R u27 Z945 27)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2565 u58 58),Z3880,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1677 1) 37),(R u123 (R u121 Z3036 121) 123),Z4091⟩,⟨(R u79 Z645 79),(R u37 Z1969 37),Z3456,(R u79 Z645 79)⟩,⟨Z1037,Z2366,Z3759,Z1037⟩,⟨(R (R Z1312 u28 28) u58 58),(R u56 Z2648 56),Z3913,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z174 100),Z1765,Z3129,Z4123⟩,⟨(R u79 (R Z773 u75 75) 79),(R u100 Z2044 100),Z3524,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1078 21),Z2411,Z3816,(R u21 Z1078 21)⟩,⟨(R u21 Z1452 21),Z2700,Z3960,(R u21 Z1452 21)⟩⟩,⟨⟨(R u79 Z335 79),(R (R u100 Z1869 100) u108 108),(R (R Z3236 u59 59) u64 64),Z4141⟩,⟨Z898,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3614,Z898⟩,⟨(R u21 Z1131 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3859,(R u21 Z1131 21)⟩,⟨(R u32 Z1516 32),(R Z2802 u120 120),Z4014,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u79 Z1595 79),(R (R u56 Z2884 56) u64 64),Z4047⟩,⟨Z492,(R u101 Z1935 101),Z3341,Z492⟩,⟨Z969,Z2344,Z3670,Z969⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2588 u113 113) u122 122),Z3884,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z69 65),Z1712,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4098⟩,⟨(R u79 Z660 79),(R u101 Z1985 101),Z3495,(R u79 Z660 79)⟩,⟨(R u21 Z1044 21),Z2370,Z3763,(R u21 Z1044 21)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u56 Z2654 56),Z3943,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z1799 100),(R (R Z3181 u58 58) u64 64),(R Z4127 u43 43)⟩,⟨(R u79 Z807 79),(R u57 Z2070 57),Z3564,(R u79 Z807 79)⟩,⟨(R u21 Z1085 21),(R u79 Z2415 79),Z3824,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),(R u37 (R u21 Z2720 21) 37),Z3991,(R u85 Z1481 85)⟩⟩,⟨⟨Z401,(R u37 (R Z1888 u5 5) 37),(R (R Z3312 u96 96) u120 120),Z4147⟩,⟨Z904,(R u37 Z2278 37),Z3618,Z904⟩,⟨(R u21 Z1142 21),(R Z2483 u108 108),Z3863,(R u21 Z1142 21)⟩,⟨Z1533,(R u56 Z2812 56),Z4021,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2925 57),(R Z4083 u43 43)⟩,⟨Z504,(R u101 Z1939 101),Z3395,Z504⟩,⟨Z990,Z2349,Z3712,Z990⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z2593 u122 122),Z3900,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1734 u36 36),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z4114 u43 43)⟩,⟨(R Z694 u16 16),Z2011,Z3506,(R Z694 u16 16)⟩,⟨(R u85 Z1065 85),Z2374,Z3778,(R u85 Z1065 85)⟩,⟨(R u27 Z1352 27),Z2662,Z3950,(R u27 Z1352 27)⟩⟩,⟨⟨Z284,(R u100 Z1845 100),(R (R Z3206 u122 122) u125 125),(R Z4132 u43 43)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2138 u44 44) u58 58),Z3570,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1108 85),(R u79 Z2424 79),Z3828,(R u85 Z1108 85)⟩,⟨(R u32 Z1503 32),(R u56 Z2764 56),(R Z3998 u43 43),(R u32 Z1503 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1898 101),Z3318,Z4152⟩,⟨Z922,(R u101 Z2317 101),Z3635,Z922⟩,⟨(R u85 Z1158 85),(R Z2487 u108 108),Z3870,(R u85 Z1158 85)⟩,⟨Z1545,Z2823,Z4026,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4087⟩,⟨(R u12 (R u11 Z567 11) 12),Z1958,Z3434,(R u12 (R u11 Z567 11) 12)⟩,⟨(R Z1014 u28 28),Z2359,Z3752,(R Z1014 u28 28)⟩,⟨Z1288,(R Z2618 u59 59),(R Z3908 u43 43),Z1288⟩⟩,⟨⟨(R u12 Z155 12),(R u100 Z1752 100),(R u57 Z3111 57),Z4118⟩,⟨Z719,Z2026,Z3517,Z719⟩,⟨(R u85 Z1073 85),Z2390,Z3786,(R u85 Z1073 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u100 Z2687 100),Z3954,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R Z298 u69 69),(R u100 Z1863 100),Z3211,Z4136⟩,⟨Z883,(R (R Z2143 u44 44) u58 58),Z3579,Z883⟩,⟨(R u85 Z1112 85),Z2437,Z3833,(R u85 Z1112 85)⟩,⟨(R u32 Z1512 32),(R u56 Z2768 56),Z4007,(R u32 Z1512 32)⟩⟩,⟨⟨(R u12 Z471 12),(R u37 Z1907 37),Z3323,Z4158⟩,⟨Z929,Z2332,Z3645,Z929⟩,⟨(R u32 Z1187 32),Z2551,Z3876,(R u32 Z1187 32)⟩,⟨Z1553,(R Z2854 u120 120),Z4031,Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
