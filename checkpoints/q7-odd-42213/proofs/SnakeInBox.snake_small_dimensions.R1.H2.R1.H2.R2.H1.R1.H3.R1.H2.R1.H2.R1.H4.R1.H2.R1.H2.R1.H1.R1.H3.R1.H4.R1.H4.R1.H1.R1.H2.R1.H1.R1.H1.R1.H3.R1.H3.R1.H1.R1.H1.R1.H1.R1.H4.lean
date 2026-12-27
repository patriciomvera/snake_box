import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 128105521160329) (lf 1098999269854716100) (lf 1153060609606975708)) (node (lf 9731940485) (lf 132503030833297) (lf 53332690001999) (lf 3260711)) (node (lf 30238247673863) (lf 11658900736126696767532) (lf 131407277777095) (lf 3342703)) (node (lf 53328528744465) (lf 7315497029) (lf 140203907735727) (lf 123158187999296))) (node (node (lf 9463472261) (lf 4094042157) (lf 123159866687700) (lf 141304358904001)) (node (lf 1187857) (lf 4026966036) (lf 140202699612375) (lf 3277117)) (node (lf 12282159251) (lf 2089143) (lf 7047258153) (lf 138548129792016)) (node (lf 125905692598437) (lf 7449747535) (lf 508966138500743216) (lf 125358553464916))) (node (node (lf 2617434119) (lf 7449468967) (lf 53332555817045) (lf 3260675)) (node (lf 12013756563) (lf 12416639143) (lf 141302345490649) (lf 3293515)) (node (lf 119309428007063) (lf 125908377247941) (lf 68726792429613) (lf 105564391079976)) (node (lf 30239724199943) (lf 62128917192783) (lf 2056371) (lf 126459138850916))) (node (node (lf 22541666164741) (lf 62126769446953) (lf 14832853205) (lf 3162391)) (node (lf 12147925139) (lf 833265998702641304) (lf 486445941139210276) (lf 3211615)) (node (lf 14698373275) (lf 127007486173319) (lf 1135039063399170220) (lf 131953475846196)) (node (lf 1384489) (lf 1080978823360118928) (lf 16980599003) (lf 1384489)))) (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 1098999269653250196) (lf 2089087)) (node (lf 11610988677) (lf 132504104607889) (lf 69825364418639) (lf 3195179)) (node (lf 47832446984199) (lf 17114341563) (lf 8781695141208057757862) (lf 83572547584016)) (node (lf 1297089473536073744) (lf 14027432133) (lf 131407143362735) (lf 138551351017536))) (node (node (lf 10000375941) (lf 7315365933) (lf 6376104027) (lf 141304224555201)) (node (lf 936828446616682632) (lf 828761849185206420) (lf 14967038159) (lf 3195205)) (node (lf 14429642887) (lf 35738221944865) (lf 128108608659625) (lf 100065759117336)) (node (lf 99517413499013) (lf 4058707078566841466894) (lf 8892402629997261095088) (lf 139652204838996))) (node (node (lf 11208302727) (lf 16040468655) (lf 68725987057749) (lf 3350935)) (node (lf 46730922074131) (lf 106115288719541) (lf 1153045214564942040) (lf 3244369)) (node (lf 828746454143238280) (lf 125358554316997) (lf 13429788191944442740780) (lf 123156577386536)) (node (lf 10847144907794660253702) (lf 62128917192721) (lf 16980549845) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 91882494649641645491191824) (lf 15101305045) (lf 3326231)) (node (lf 12147957909) (lf 1532059) (lf 9003074085041039229124) (lf 3228009)) (node (lf 14832328845) (lf 745549) (lf 62129856897071) (lf 1490998)) (node (lf 26940786663433) (lf 745557) (lf 16846119099) (lf 26940786663433)))) (node (node (node (lf 1409359877) (lf 483375) (lf 999917878962077846) (lf 8523726942)) (node (lf 9731956871) (lf 12148170899) (lf 140202833862875) (lf 3326251)) (node (lf 100615582834835) (lf 1581231) (lf 1908841) (lf 105562780467216)) (node (lf 55528894308389) (lf 15906480325) (lf 62129856946281) (lf 1835104))) (node (node (lf 13221666949) (lf 15906218149) (lf 14967087323) (lf 1157564759124213952)) (node (lf 1204243) (lf 1098977826827436180) (lf 53332690051153) (lf 3342661)) (node (lf 18143619768341) (lf 35738154827808) (lf 131957033566376) (lf 117657945423896)) (node (lf 1026915284316102788) (lf 14027448463) (lf 2023669) (lf 131955757547606))) (node (node (lf 11208417415) (lf 1450033) (lf 12839492374438441861204) (lf 3326217)) (node (lf 46732801155093) (lf 106115288719513) (lf 15504023779) (lf 3162451)) (node (lf 972878684850667656) (lf 1630279) (lf 139104396091597) (lf 139649252048936)) (node (lf 100616656707719) (lf 132506252353743) (lf 16443416757) (lf 139654083887216))) (node (node (lf 92918464454789) (lf 106114751783057) (lf 139103053717709) (lf 3178785)) (node (lf 117110136316053) (lf 35738222026805) (lf 9003074083391570215076) (lf 3260781)) (node (lf 14765211788) (lf 1794253) (lf 69826438291503) (lf 125356540198966)) (node (lf 468396903785332744) (lf 1522266157846528018) (lf 8389492828) (lf 468396903785332744)))) (node (node (node (lf 2483134469) (lf 1532079) (lf 123709622509781) (lf 141304359002353)) (node (lf 13892722831) (lf 837769598330101906) (lf 15101321431) (lf 3260721)) (node (lf 14429659287) (lf 17114292407) (lf 62129454243881) (lf 123154966773776)) (node (lf 10773348923201055662084) (lf 8707854109071898083468) (lf 62129722499121) (lf 2064508))) (node (node (lf 1543577607) (lf 3288719399) (lf 14967070875) (lf 3187075)) (node (lf 10134659219) (lf 450582) (lf 53332622934096) (lf 3162443)) (node (lf 13745371906056) (lf 55531042086981) (lf 62129722662957) (lf 131951596797976)) (node (lf 56628003282983) (lf 16040845519) (lf 2056439) (lf 126458870415456))) (node (node (lf 1122313) (lf 26941055115281) (lf 123709890978005) (lf 3326223)) (node (lf 10182981059645083369476) (lf 101716973658265) (lf 59930162274341) (lf 3178845)) (node (lf 1532059) (lf 1468229558850871302) (lf 139104127590573) (lf 116560312827956)) (node (lf 127005338427527) (lf 123709085556881) (lf 16577781975) (lf 127005338427527))) (node (node (lf 756688309476966532) (lf 97318390276241) (lf 9298167940976811344076) (lf 3227941)) (node (lf 117110136283269) (lf 68723839311925) (lf 60480119693382) (lf 3211631)) (node (lf 1269903) (lf 5436448837) (lf 140203907735783) (lf 139650191573046)) (node (lf 101716705222823) (lf 5704818709) (lf 141304224768237) (lf 101716705222823))))) (node (node (node (node (lf 155653) (lf 6789194545579406164104) (lf 990910679573102740) (lf 1153060609606910172)) (node (lf 95117487743109) (lf 106114751733905) (lf 69825498701911) (lf 3309863)) (node (lf 47830433718279) (lf 11658900736126696718380) (lf 128108608413863) (lf 3252619)) (node (lf 53330676293657) (lf 7315628109) (lf 132507191861423) (lf 125357211287616))) (node (node (lf 10000343173) (lf 7315267629) (lf 119311374647448) (lf 141304358772929)) (node (lf 44533509398537) (lf 3557064724) (lf 14967070935) (lf 3309885)) (node (lf 14429642899) (lf 2089135) (lf 7584161833) (lf 139647641436176)) (node (lf 99517145063557) (lf 6375989319) (lf 141303419314385) (lf 126458065109076))) (node (node (lf 4764917767) (lf 495422350444249102) (lf 68725987057755) (lf 3293443)) (node (lf 801725406134829203) (lf 12416639127) (lf 141302345441489) (lf 3342667)) (node (lf 119307280490633) (lf 117111747289221) (lf 13429788193594314358828) (lf 1376296)) (node (lf 56628540203047) (lf 53331750412305) (lf 1859763) (lf 131956697071716))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 16980353243) (lf 3211543)) (node (lf 14295408787) (lf 864792845495894168) (lf 130307766132901) (lf 3293535)) (node (lf 14698111123) (lf 127008023044231) (lf 1135037413527748780) (lf 138550545711156)) (node (lf 26940786663461) (lf 1080987069898670224) (lf 16980598971) (lf 26940786663461)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 1761367) (lf 8523726942)) (node (lf 13758734477) (lf 8855234388183685070992) (lf 12913153249393756520526) (lf 3244331)) (node (lf 10256777027746147745798) (lf 12953510063) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 1351717) (lf 14832771277) (lf 1080995317645164718) (lf 139650862661696))) (node (node (lf 11074117765) (lf 11879686309) (lf 761947) (lf 141303419248833)) (node (lf 936845489248256140) (lf 1098979476296319140) (lf 17114587351) (lf 3227973)) (node (lf 14429905047) (lf 4362567728) (lf 132506789404841) (lf 105563317338136)) (node (lf 125906229502117) (lf 14027448519) (lf 9445818464107209818288) (lf 123159664394326))) (node (node (lf 13355786375) (lf 1433767) (lf 68725987057741) (lf 3178761)) (node (lf 46732801122323) (lf 101717107974313) (lf 1153045214564942032) (lf 3260753)) (node (lf 972861642219094152) (lf 116561924366468) (lf 139104396091621) (lf 125355600674856)) (node (lf 10847144912193109417990) (lf 12396644407632502292496) (lf 16980549813) (lf 138553901154406))) (node (node (lf 92918464454791) (lf 106114751783081) (lf 139103322218701) (lf 3244315)) (node (lf 14295441557) (lf 2056379) (lf 9003074085041039229092) (lf 3178861)) (node (lf 10335977612) (lf 745551) (lf 69826572574799) (lf 116560447045686)) (node (lf 26940786647049) (lf 696339) (lf 1144052860663316666) (lf 26940786647049)))) (node (node (node (lf 2483101701) (lf 163831125229612) (lf 1108007568621101206) (lf 17114816751)) (node (lf 96216999387271) (lf 12550856883) (lf 15101321435) (lf 3178801)) (node (lf 118207768879251) (lf 17114341551) (lf 7047274597) (lf 1179664)) (node (lf 55528088969221) (lf 13758931085) (lf 62129856946257) (lf 1867876))) (node (node (lf 13221798021) (lf 15906218125) (lf 16846135515) (lf 1157564758318907584)) (node (lf 1543675923) (lf 1098979476296204436) (lf 53332690051105) (lf 3227975)) (node (lf 18143619768329) (lf 12953526449) (lf 1941613) (lf 123155503644696)) (node (lf 1026919682631049348) (lf 14966972615) (lf 2056437) (lf 138552827412566))) (node (node (lf 13355901063) (lf 35737416622121) (lf 12839492374438441861196) (lf 3178765)) (node (lf 46732801122309) (lf 101717107875993) (lf 15436906723) (lf 3277139)) (node (lf 972878684850651272) (lf 56630687948871) (lf 139104396091565) (lf 100067638165556)) (node (lf 127005875314855) (lf 123709085573265) (lf 17114783975) (lf 139654889193596))) (node (node (lf 92919001325701) (lf 132504104607919) (lf 14832804045) (lf 3211553)) (node (lf 12147925125) (lf 68723839311931) (lf 9003074085041038983332) (lf 3309933)) (node (lf 14765162636) (lf 1794255) (lf 13503521126143398363182) (lf 126456051843126)) (node (lf 468400752277372936) (lf 1744981) (lf 8389492796) (lf 468400752277372936)))) (node (node (node (lf 2483200005) (lf 12483674284) (lf 119311441764505) (lf 141304359002337)) (node (lf 113811198713999) (lf 1482805) (lf 140202833862863) (lf 3309873)) (node (lf 100615582834823) (lf 2089147) (lf 7047274537) (lf 125353990062096)) (node (lf 10773348927599370608644) (lf 1695823) (lf 508967238281003088) (lf 2080894))) (node (node (lf 2617319431) (lf 3288719375) (lf 16846119067) (lf 3195139)) (node (lf 10403094675) (lf 3691298838) (lf 53332622934048) (lf 3195211)) (node (lf 17593863946248) (lf 55531042021381) (lf 68727060930637) (lf 138548666662936)) (node (lf 30239321546759) (lf 16040714383) (lf 2023651) (lf 131956428636256))) (node (node (lf 13745036271623) (lf 35737416605713) (lf 139103322218715) (lf 3178773)) (node (lf 10268876947) (lf 106115288604825) (lf 59380608049220) (lf 3244381)) (node (lf 1794203) (lf 1468229559387742214) (lf 130307497500845) (lf 117659824472116)) (node (lf 127005875298439) (lf 132505178579089) (lf 16577781943) (lf 127005875298439))) (node (node (lf 756688309946753158) (lf 132503030833321) (lf 1826911) (lf 3309861)) (node (lf 1237015) (lf 68723839311917) (lf 60480119693350) (lf 3244399)) (node (lf 1237135) (lf 6241787981) (lf 132507192058063) (lf 1572928)) (node (lf 101716168319113) (lf 51132995510293) (lf 141304224719069) (lf 101716168319113))))) (node (node (node (node (lf 155655) (lf 8560118009301034123428) (lf 1098999269854716052) (lf 1139548161054703836)) (node (lf 11611021453) (lf 132504104607913) (lf 69825498701903) (lf 3326247)) (node (lf 47832447000599) (lf 12953542839) (lf 9076870068535266394310) (lf 3187075)) (node (lf 53330676293649) (lf 6241755149) (lf 140203773452495) (lf 126456722931776))) (node (node (lf 11074084997) (lf 4094009381) (lf 123159866687640) (lf 141304224686305)) (node (lf 2951623176328392572936) (lf 32988905898004) (lf 17114587355) (lf 3326269)) (node (lf 118209782145171) (lf 1144019870952112302) (lf 13282160193960349040680) (lf 92369177608216)) (node (lf 125906229469349) (lf 7449862223) (lf 9445818464107210014928) (lf 131955623329876))) (node (node (lf 4765048839) (lf 11879702695) (lf 68725718605909) (lf 3318163)) (node (lf 1220629) (lf 16577405111) (lf 9445746397716005191888) (lf 3178833)) (node (lf 119309428007061) (lf 125907840311429) (lf 13429734148748914294828) (lf 116559507521576)) (node (lf 56628540137479) (lf 62128917192781) (lf 1126035163149254834) (lf 138553766936676))) (node (node (lf 9739988966106397196292) (lf 62126769446929) (lf 123709890928845) (lf 3277079)) (node (lf 117110136283283) (lf 864792845361676440) (lf 128108474179749) (lf 3318163)) (node (lf 14698373275) (lf 126457663250566) (lf 1957999) (lf 139650057355316)) (node (lf 22542605918217) (lf 1080987069898653840) (lf 17114816731) (lf 22542605918217)))) (node (node (node (lf 9798992004) (lf 8560118009301034107016) (lf 51682885550102) (lf 1040494)) (node (lf 918828891648401540) (lf 12282405043) (lf 12913288357382577635406) (lf 3260715)) (node (lf 10256777044238822162438) (lf 1581239) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 29140078370853) (lf 15906513101) (lf 1144046262788145326) (lf 1736788))) (node (node (lf 13221601413) (lf 15906250925) (lf 6241869851) (lf 1157564759124345056)) (node (lf 936845489248256136) (lf 1098979476296319124) (lf 17114587343) (lf 3260741)) (node (lf 118209782145159) (lf 4362567712) (lf 132506789388457) (lf 1245208)) (node (lf 125906229436549) (lf 14966989007) (lf 9445818464106941382832) (lf 125358687682646))) (node (node (lf 11208351879) (lf 1433743) (lf 68725718556749) (lf 3227913)) (node (lf 29138736029701) (lf 101717107974297) (lf 1153045214564909264) (lf 3293521)) (node (lf 972878684850667668) (lf 125358017388676) (lf 132507057823949) (lf 126455112319016)) (node (lf 96218610196615) (lf 12396716465226540220432) (lf 16443547861) (lf 139653412798566))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 15101305037) (lf 3277083)) (node (lf 99516071190661) (lf 12550824091) (lf 8707908163813707907236) (lf 3195245)) (node (lf 120956615032972) (lf 181425459019852) (lf 69826572574767) (lf 117659958689846)) (node (lf 216195324652584968) (lf 745559) (lf 2072701) (lf 216195324652584968)))) (node (node (node (lf 4630585349) (lf 1433773) (lf 1108004270018969750) (lf 17114718431)) (node (lf 113809185431687) (lf 12282388627) (lf 123710025162959) (lf 3211569)) (node (lf 10268893319) (lf 2089153) (lf 57731273498665) (lf 116557896908816)) (node (lf 55528894341157) (lf 15906611405) (lf 62129856946225) (lf 1884262))) (node (node (lf 7231862348606289805445) (lf 1062946280693858444) (lf 14832853147) (lf 1157563658807279808)) (node (lf 172051) (lf 1499191) (lf 53332689952801) (lf 3293511)) (node (lf 18143619751945) (lf 140750441873584) (lf 68727060930661) (lf 125354526933016)) (node (lf 1368103) (lf 16040714439) (lf 2007267) (lf 139652339056726))) (node (node (lf 13356032135) (lf 62126769446959) (lf 12839492372788973043788) (lf 3260685)) (node (lf 10182836929063844724740) (lf 106115288703145) (lf 1876069) (lf 3293523)) (node (lf 155037179535378) (lf 56630687883271) (lf 132507057627309) (lf 105565196386356)) (node (lf 127004935774343) (lf 132505178595473) (lf 17114783959) (lf 127004935774343))) (node (node (lf 92919001391241) (lf 132503030849681) (lf 16980353237) (lf 3326241)) (node (lf 14295408773) (lf 68723570860085) (lf 1892455) (lf 3342701)) (node (lf 10403111055) (lf 14631420108) (lf 13503584177088541343790) (lf 131953610063926)) (node (lf 468400752277356552) (lf 6241820741) (lf 8389361724) (lf 468400752277356552)))) (node (node (node (lf 4630683653) (lf 1417261) (lf 123709622509721) (lf 141304359002305)) (node (lf 13892706439) (lf 33538661720085) (lf 15101321423) (lf 3326257)) (node (lf 118207768879239) (lf 1499311) (lf 7584161893) (lf 126453501706256)) (node (lf 99517413531813) (lf 5436465223) (lf 508967238281003056) (lf 117661971955796))) (node (node (lf 4764803079) (lf 7449485359) (lf 1126021967399051418) (lf 3227907)) (node (lf 12013707411) (lf 3691298838) (lf 53332622835744) (lf 3244363)) (node (lf 17593863929864) (lf 1459212463857246212) (lf 68727060930605) (lf 98967321215016)) (node (lf 56628540153895) (lf 8781650092566125265038) (lf 2023603) (lf 138553498501216))) (node (node (lf 22541666164743) (lf 62126769446957) (lf 15101305051) (lf 3195157)) (node (lf 99516071190675) (lf 864792845495992488) (lf 59380608049188) (lf 3277149)) (node (lf 12550627475) (lf 127008023109831) (lf 139104127393965) (lf 123157382692916)) (node (lf 819750800968704134) (lf 132506252353681) (lf 16577650871) (lf 819750800968704134))) (node (node (lf 756688309946753156) (lf 106114751766673) (lf 53332690034775) (lf 3211559)) (node (lf 30238247673875) (lf 68723570810925) (lf 57181517430822) (lf 3285391)) (node (lf 122056126677134) (lf 7315529805) (lf 132507192058031) (lf 116561118134336)) (node (lf 128105521160357) (lf 50583239688212) (lf 9445872513900345131228) (lf 128105521160357))))) (node (node (node (node (lf 141838207991812) (lf 8560081976655523119240) (lf 1098997070629994644) (lf 1153060609204256988)) (node (lf 13758505101) (lf 132503030800529) (lf 69825364451415) (lf 3162411)) (node (lf 47832446984211) (lf 1581243) (lf 9076870068535266394278) (lf 3219847)) (node (lf 1297089471455625232) (lf 3984911095072614285324) (lf 140203773452463) (lf 131954281152576))) (node (node (lf 13221568645) (lf 7315234853) (lf 123159866671256) (lf 141304224686273)) (node (lf 792713258540826760) (lf 101716973625493) (lf 140202699579599) (lf 3350935)) (node (lf 12282159239) (lf 1581121) (lf 132506789404901) (lf 98966247473176)) (node (lf 125905424130181) (lf 7449731087) (lf 9445818464107210014896) (lf 138552693194836))) (node (node (lf 10134560903) (lf 1450159) (lf 53332555767885) (lf 3326211)) (node (lf 29138736029715) (lf 9076626847213796245654) (lf 1013431976714764496) (lf 3211601)) (node (lf 119309428007049) (lf 125908377182341) (lf 13429788193594314162220) (lf 117659019165736)) (node (lf 10846928735012546469894) (lf 53331750395921) (lf 16980549861) (lf 139653278580836))) (node (node (lf 9740061023700435124228) (lf 91882494582086001678942224) (lf 139103322218709) (lf 3293463)) (node (lf 10268876933) (lf 4027015194) (lf 130307497435301) (lf 3342687)) (node (lf 14832328853) (lf 647245) (lf 69826572574823) (lf 105565330604086)) (node (lf 57727112241189) (lf 712789) (lf 17114816699) (lf 57727112241189)))) (node (node (node (lf 1089541) (lf 483373) (lf 1108007568621101254) (lf 1040478)) (node (lf 1216014783430647814) (lf 12550840499) (lf 123710025195735) (lf 3309867)) (node (lf 10268893331) (lf 17114341559) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 29139809902597) (lf 14832738501) (lf 1974385) (lf 1753174))) (node (node (lf 11074183301) (lf 11611185293) (lf 778331) (lf 1157564759124345024)) (node (lf 936845489248239752) (lf 9002839869819446395028) (lf 1843297) (lf 3293509)) (node (lf 1253401) (lf 4362469408) (lf 131957033582820) (lf 116558433779736)) (node (lf 810742502202318980) (lf 16040730831) (lf 9445818463007429755056) (lf 126458199326806))) (node (node (lf 13355835527) (lf 1958063) (lf 12839366271999406669900) (lf 3293449)) (node (lf 46730922074117) (lf 106115288719529) (lf 1153045214430691536) (lf 3342673)) (node (lf 7969822186296669536392) (lf 125358554259588) (lf 132507057823917) (lf 131952670539816)) (node (lf 127005338443943) (lf 12396716473473078771728) (lf 16443547829) (lf 138554572243056))) (node (node (lf 84122371432581) (lf 132503030849705) (lf 16980386013) (lf 3326235)) (node (lf 117108257235077) (lf 16845856923) (lf 9003056068993060733092) (lf 3244397)) (node (lf 14765211796) (lf 1695949) (lf 69826438291535) (lf 123157516910646)) (node (lf 468400752277372964) (lf 712723) (lf 68726792364093) (lf 468400752277372964)))) (node (node (node (lf 1409392645) (lf 1532077) (lf 1108007568553853078) (lf 9445881521099734106334)) (node (lf 11745239183) (lf 12550824083) (lf 140202833862871) (lf 3244337)) (node (lf 12282175639) (lf 1532087) (lf 7584161895) (lf 117657408552976)) (node (lf 55528894275589) (lf 15906480269) (lf 62129856716849) (lf 1966192))) (node (node (lf 1105927) (lf 1433647) (lf 16846151899) (lf 3162371)) (node (lf 188435) (lf 450598) (lf 53332555735073) (lf 3342663)) (node (lf 17593863946260) (lf 1613893) (lf 62129722662989) (lf 126454038577176)) (node (lf 30239724216359) (lf 13893165199) (lf 2007219) (lf 125359358771296))) (node (node (lf 7305658333200028598407) (lf 35737416605737) (lf 12839492374438441812044) (lf 3211535)) (node (lf 10182981044251920580612) (lf 106115288703129) (lf 59930430971941) (lf 3342675)) (node (lf 1269907) (lf 1468220762757849094) (lf 139104127590605) (lf 1474612)) (node (lf 127005875364007) (lf 132506252353741) (lf 17114783927) (lf 127005875364007))) (node (node (lf 756683911430455428) (lf 106114751766697) (lf 16980353229) (lf 3178789)) (node (lf 14295670933) (lf 35738221977645) (lf 61029942616103) (lf 3162479)) (node (lf 1269911) (lf 1679437) (lf 13503584176538181550126) (lf 138550679928886)) (node (lf 128104447402149) (lf 6241820693) (lf 68726725247036) (lf 128104447402149)))) (node (node (node (lf 4630814725) (lf 3288703013) (lf 123709622493337) (lf 141304358904033)) (node (lf 927837190414786694) (lf 4026966052) (lf 17114603743) (lf 3178813)) (node (lf 118209782161559) (lf 17114259631) (lf 62129454227497) (lf 131951059927056)) (node (lf 95119098552453) (lf 6376005711) (lf 508967238012370992) (lf 123159530176596))) (node (node (lf 1543626759) (lf 3154436111) (lf 1810525) (lf 3252619)) (node (lf 12013723795) (lf 12416639155) (lf 53332488618016) (lf 3260747)) (node (lf 119307280507017) (lf 1459221259950268420) (lf 68726792429645) (lf 100066832859176)) (node (lf 56627600613383) (lf 1712209) (lf 2056419) (lf 139653010145376))) (node (node (lf 13745036271621) (lf 35737416572945) (lf 139103053766869) (lf 3277077)) (node (lf 117108257235091) (lf 864792845495992472) (lf 57181383196708) (lf 3293533)) (node (lf 14698111123) (lf 118211393151111) (lf 1080994217999302828) (lf 126455917625396)) (node (lf 1035923583082487942) (lf 1080987069898670284) (lf 17114833147) (lf 1035923583082487942))) (node (node (lf 1207006484530044932) (lf 132504104607917) (lf 69825498701915) (lf 3227943)) (node (lf 47830433718291) (lf 11658630518499585720364) (lf 128108608643271) (lf 3309935)) (node (lf 35736342700049) (lf 6241755205) (lf 140203907735759) (lf 117660629778496)) (node (lf 128105521225897) (lf 119311307415701) (lf 1153060609606975724) (lf 128105521225897))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f563b985170ee9 0xaca3ebc0d1026d 0x6a4154c2a90b6e 0x8bc0b547d981e6) (w 0xc24189821a8fb7 0xc4e1c9808c8613 0x180e30385b30c05 0x103a303c0d10541)) (q (w 0x13ca3eec5d5094e 0xada276c4ed0b6a 0x170c28344f3836e 0x159c30647df8b7a) (w 0x152c018834c8fc3 0x17842fe8401080a 0x124c1ba47e38b92 0x177c2fe47e5893a))) (q (q (w 0xa5419247e78b92 0x175420947e9852e 0x323f6c1190fd7 0x1a023f7c10f022a) (w 0xc4410d46818dfa 0x18023f9c3070fe3 0x10123fac5df0c3a 0x1c1c35d47f781e2)) (q (w 0x1b7437e86f08ff3 0x1fee2ef86008de3 0x1fea3fec5cb0fe9 0xc8c10d47ff8c36) (w 0x1e4420f878c9003 0x1e4420e878e9007 0x1d041698766900b 0xb4416d873e900f)))) (q (q (q (w 0xb3c3954807900e 0x1c9640387290e4a 0x1e2c403c3210ecd 0x202e24c84129013) (w 0x1fda406c5df0bfd 0x16f415647f78ba2 0x204613b821a901f 0xcd211fc23f056d)) (q (w 0x14cc3024813850a 0x3c43ab4815887e 0x180a40cc78d102f 0x1914333481b8a96) (w 0x16dc2e085fe8c8b 0x20760da82b68ccf 0x207e2e585c90eb1 0xdb434786e50d81))) (q (q (w 0xa4415648218426 0x182a412c0e51047 0x172c30043a7874e 0x84c3248690904f) (w 0x20a62f1821a8d23 0x10123f6c4ab0fd9 0x19a2415c4750b92 0x8ac10d46698c92)) (q (w 0x20be2a88602905b 0x147439a483188ee 0x177c41348338e72 0x20de0ab80c2906b) (w 0x20ee0718839852a 0x3dc41ec28d0559 0x86a420c5c9107f 0x14cc30143198632))))) (q (q (q (q (w 0x211624c84109087 0x1312423c5e10879 0x1a3c109484988d6 0x212e23788268d1f) (w 0xb1a0afc15f0879 0x172c156484d8bba 0x444006484f851a 0xd743c741118236)) (q (w 0x214e06d800c90a3 0x39c0a9485581ce 0x21662f485c490af 0x1be61b687f90df1) (w 0x177c30b485b8ae6 0x217e381863c90bb 0x1af2430c0070d16 0x217e1b6800710be))) (q (q (w 0x10f2431c7030d79 0x13aa432c15b08c6 0xba419248678aae 0x1924323432582fa) (w 0x192614880c28c8f 0x7ba411c0e11045 0x21ae28f88698322 0x1712436c0f3109d)) (q (w 0x14d43ba486f8bc2 0x15541ba48718ee2 0x21ce2d685a70756 0x21d62d6822d0b49) (w 0x86a43bc5a50ac6 0x41420648798bce 0x21ee29e85f2881b 0x17c243ec3c90979)))) (q (q (q (w 0x18f4003487f8a66 0x14d43cb463d8c7e 0x18c09d463f8f26 0x220e17c85f49103) (w 0x16a2442c6910e01 0x3ec09b48878a66 0x222e1c085f09113 0xaaa446c0c507f9)) (q (w 0xbac2e2488f851a 0x75c10d829305d7 0x224e0e7821a9123 0x84a44ac0d10545) (w 0x1a2c109486190c2 0x1d0c0e987688d17 0x1af635e836c912f 0x10f244cc5c10561))) (q (q (w 0x1794252889b82b6 0x21ae130886a894b 0x8d2060c0c10531 0xf243894299810a) (w 0x227e0408172913b 0x1a450c55909d5 0x4ea31bc6390c6e 0x56c1ba46398202)) (q (w 0x22961a384ee9147 0x4f2453c5350be1 0x11ec20948a9819a 0x22b60ab816e9157) (w 0x2aa457c0850155 0xd1c20148b18502 0x22d607188369167 0x29c056808707bd)))))) (q (q (q (q (q (w 0x22e603780a8916f 0x101245dc0fb0291 0x56c0b748bd88ea 0xbbc17685c4917f) (w 0x14f417e85f285df 0xdb43fc86e09183 0xcc23fcc48d0dc3 0xeac26348c384be)) (q (w 0x16b41c685a6918b 0x170411582aa918f 0x2b2464c22d0bfe 0xc2c10d48cb812e) (w 0x2140b948cd860a 0x23462c3821a919f 0x103a469c495081d 0x49420a48d5891e))) (q (q (w 0x18c38948d78bba 0x1aa638386a891b3 0x6c415548db8d8e 0xb1a10bc217051e) (w 0x163246ec05300aa 0x15c441048df876a 0x134428348e18ade 0x2396182821a91c7)) (q (w 0x9ce19a827f04e6 0x9fe19a827f0fe5 0x1332473c3d10999 0x125426648e98932) (w 0x117426448eb87a2 0x14d42f948ed891e 0x6d407d82c691df 0x544011814c91e3)))) (q (q (q (w 0x23d607482a891e7 0xcd447bc27d0fe5 0x23ee237860091f3 0xaa247ec4190825) (w 0x5ba47fc023004a 0x146c3ca490182b2 0x24162a585fe9207 0x241e3d285670f45)) (q (w 0x142a416c2471059 0xa3c41649098096 0xace19a82ad0566 0x183a485c0f1080d) (w 0x170c155490d88f6 0x1744485490f8b6a 0x24461c684ce9217 0x1f0a323c647000d))) (q (q (w 0xb1a489c5230a42 0xc7c18c491583b6 0x173c0d682ae8633 0xa3412582c6863f) (w 0x24661e885ac922f 0x16e42f189170435 0x247624b87ea9237 0x29a48fc02b02e5)) (q (w 0x1c4a026c049009a 0x1012490c79704c6 0x11ec264492388ce 0x249e2688504924b) (w 0xcfc1b688630d55 0x1e5a355c5350a76 0xc6c40048638a46 0x24ae2df84f09253))))) (q (q (q (q (w 0x6c2496c31b0435 0xc4a015c02b045e 0xbb40604313805a 0xbb620d890a8183) (w 0x2282433c5c710cd 0x173445248a18b8e 0xe9e24483a6914b 0x1a448c5db1121)) (q (w 0x18ec00346438c86 0x1e32080068c77 0x84a320c6870425 0x1a3410946878d12) (w 0x1a2635c836c8427 0xdb2346c6bb06d9 0x1b041b646b98d7e 0xdb6361836c8d77))) (q (q (w 0xfc235fc6d507e1 0x1b5c1f846c18da6 0xfc636883f08d87 0x1bda330c7050cc1) (w 0x1c1432046d18e0a 0x1a2638286888c83 0x19721f8c70507e1 0x1c1c376465d8e0e)) (q (w 0x18ee383863a8da7 0x1a32343c7070d0d 0x1c0c326468d8e0e 0x19e638186788c9b) (w 0x1aca33fc7030cfd 0x1c0c37446b38e06 0x1ab637e86ac8dab 0x1a6232ac6fd0ca9)))) (q (q (q (w 0x1bf436546998dfa 0x1e37e80068d97 0x1ae2109c6fd0425 0x1b9432746b98dfa) (w 0x1abe37286ae8c9f 0x1b3235ac6e50d69 0x1b9436f46cd8dca 0x1b7e37286e28daf)) (q (w 0x1aea321c6e50c85 0x1b9435f46bb8dca 0x196635386588d7f 0x1a12337c6a70cdd) (w 0x1a9c32846858d4e 0x1a9635386a48ca3 0x1a7233ac6a70ce9 0x172c464469d8d4e))) (q (q (w 0x1b8e1b887e28d4f 0x1382372c1910545 0x64414f46e98322 0x1bde29087928ddb) (w 0x74c37ec5db0a15 0x1c16132832e8e07 0x1c1e3e3851d0fa1 0x1f8e3b8851d0ee9)) (q (w 0x1e92464c51d0f25 0x1312497c7a10a3a 0x18c0fa44c587a2 0x9f4472493184c6) (w 0xb1a472c33504e2 0x1362ee812d009a 0x143c499c5650c19 0x29a49bc5bf126b))))))) (q (q (q (q (q (q (w 0x24ee1238939849a 0xa3c49ec02f0555 0x1a9c123821b042e 0x5ca10bc2b3066a) (w 0xfa442f493f8056 0xf1425f494187d6 0x180411688289287 0x6fc43048298c06)) (q (w 0x172c10b41b98372 0xbc11881b0842f 0x18042e082ab055a 0x9c410d48618c06) (w 0x3f431e427184fa 0x25160de84fa84fb 0x11fc30749478ace 0xf041e2836c9293))) (q (q (w 0x253629b836c9297 0x18124a7c0e10019 0x21c158855f0b82 0x172c0b9802b010a) (w 0x254e09882b892a3 0x4e44aac1e90579 0x256604c837492af 0x4322cbc5970c19)) (q (w 0x16824adc0070cca 0x137240ac4bf102a 0x163c497859503c6 0xcc24aec2b70f42) (w 0xf144a0495f84c2 0xfa44a549618782 0x18402e896092c7 0x259e0dd894092cb)))) (q (q (q (w 0x21962f084a310c9 0xa444b4c1230185 0x25024b5c0e102ae 0x25ac006496d80ba) (w 0x2bc05680910102 0x324020895a92df 0x4f409d81f3019e 0x25ce30e879a92e3)) (q (w 0x183a04ac09506e9 0x14dc42f44b5896a 0x1bcc2a449758326 0xe041fe49778d76) (w 0x3f44ba8977088e 0x89c0dd89530272 0x25d62f681f503e6 0x25d44bbc1330571))) (q (q (w 0x12d42d0859f0ad6 0x64c4b349759292 0x25b24b3c1f503e6 0x404323496d80c2) (w 0x4f409d80cf0192 0x3f4064813692f3 0x18402e864692f7 0x25fe4bd897912fb)) (q (w 0x12f4223848506d9 0x25fc4c0c94b097e 0x3f415c49839292 0x64c0dd8647130b) (w 0x26144be81f503e6 0x25d64ba898292fb 0x144c3c15505cd 0x1a9434881cb0606))))) (q (q (q (q (w 0x14dc1b6866f0d0a 0x1dc2337c2271292 0x19bc0f94989861a 0x14dc4b6866f83ea) (w 0x159c2b5856d1312 0xa6c25a85a10b3e 0x4da4c5c3270bda 0x17432380c9016e)) (q (w 0x25244c0897100c2 0x26063c689751316 0x19b41b58303130d 0x1c2bb86a30d1e) (w 0x6f40dd81b70c86 0xa6c0fa81f30326 0x25f438089850bda 0x25ce4c089728cdb))) (q (q (w 0x12ea4c3c30d0ed9 0x25c24c5c44108fe 0x148c4c0496d92da 0x7bc478813692e3) (w 0x85e164821691e3 0x12fc2d0843f1085 0x258400f83fc9303 0x7d40f981bb12a6)) (q (w 0x12324b0c4b712ca 0x12e437383a507d2 0x180c3e3843f12fa 0x16842cf8533101a) (w 0x258a246c5cb12c2 0x12344c0896392fe 0xc3418a8778891b 0x223a246c48d12fb)))) (q (q (q (w 0x25c4246498d8592 0x123629189730f1a 0x167c29c89770cd9 0x60c30489610b42) (w 0x14e60c18783100e 0xf041e2896312d9 0x177c29c88150cdb 0x148c3c6848d0b96)) (q (w 0x14dc2b589408a73 0x1744b285a10b3e 0x25860f781f30026 0x19bc342805d0395) (w 0x159c2b6853706da 0x183c30685a1090a 0x25d44b08949096a 0xa6c0c187830f16))) (q (q (w 0x19b44c0466f8bda 0x12bc29c86330cde 0x12343c685230b1e 0x14e62f18600891b) (w 0xc4a336c4471285 0x5cc20489510466 0x172c23a80f70c0a 0x163c0f085c10627)) (q (w 0x5cc01582b08cdf 0x250e2e5847501ee 0x250a337c1e10cde 0xcf2189c3130b82) (w 0x250e26d84dd0326 0x23c2246c66f0919 0x223c156818b018a 0x1b6422a48f18592)))))) (q (q (q (q (q (w 0xa3447849518d12 0xcc1a648f18bba 0x10242e083910562 0x11d407b86010c06) (w 0x11d430249618b96 0x25960de84fc92c7 0x18024b6c90d081d 0x15ac3054971872a)) (q (w 0x25d607d841292e7 0x255a4bbc13303e1 0x11ec20980fb12a6 0x183c21387950bb2) (w 0x148c257812f128e 0x26060dd82ba92af 0x166a4c7c4270825 0xc543bd49918a66))) (q (q (w 0x9844cac79b1327 0x214053495792ae 0x1da24ccc091132f 0x26763bd899b861a) (w 0x26724c4c9890f05 0x255e4ab899f84c2 0xff419c833b1281 0xae425984850202)) (q (w 0x1ed24d0c9530c1e 0xc343b689a1062a 0x9844ab87ad0efe 0x1e6a4abc78d091a) (w 0x1dec4c189a3862a 0x1e34246899f04c2 0x40413e448d92ae 0x64c4abc2bb04fb)))) (q (q (q (w 0x159c2cd499f83e2 0x1236337848c934b 0x21c4337c4490be1 0x1832438c76b0eee) (w 0x1f1422485f10b2a 0x257430649a19342 0xcd416488711342 0x163c304862d04a2)) (q (w 0xb2419a49a1895e 0x21c6128858f10e2 0x165c4aec95d0b35 0x260c3d387a10a6a) (w 0x18b429189a110e2 0x165e257858f0c12 0x19ba438c449097d 0x1e0c3be89838a6a))) (q (q (w 0x9842cb89a18f12 0x269e246897d0b2f 0x260c4d4c3150f8d 0x12dc4ae49ab8f32) (w 0x1e8429a85230be2 0x2576291895c935b 0x138409e801d0c79 0xadc0f181e90376)) (q (w 0x25741e086bd130a 0x26b42f8844b0886 0x26ac3d387a10a6a 0x12342cb8523134e) (w 0x165e24682611342 0x176415c80fb131d 0x12e42b3847b0f82 0xc9c4c484af0b3e))))) (q (q (q (q (w 0x260c224812f096a 0x1e644c189a90a46 0x2686186877692bb 0xdb42cf83a50979) (w 0x269e4bf83e91296 0x26224d0c66d1342 0x12fc1e28983134e 0x12344ae89a10892)) (q (w 0x1e3419385230b2e 0x26260c1832e92bb 0x260c3c149a18f12 0xcbc3c149a78306) (w 0x260e4d089a71306 0x25744c189890ef9 0xd322cbc48d0b2e 0x10244aec393005a))) (q (q (w 0x174407b898382e6 0x14d42f8843f1343 0x18343fc49a78f32 0x12344d387929353) (w 0x12a420845978b2e 0x11244d0879c934f 0x1eb429a85f1087e 0x123624685970f66)) (q (w 0x18422cbc23d0c19 0x187440649ab847a 0x1bac1f48688935b 0x12ec1be839f0a8e) (w 0x262c4be49af897e 0x1b14367897f0d12 0x154c18446c5879a 0xfe409e49b1935a)))) (q (q (q (w 0xe7c19c86c500c6 0x1b1634686c687f3 0xaa4158828d05c5 0x4ec02081f09367) (w 0x16e44ba49b580ba 0x1fcc2a985ff0572 0x11ec313830d0ed2 0x25d62e584b90f2e)) (q (w 0x9a42a386d30d29 0x26e6111837d136f 0x1dec4ba84b51345 0xfcc257812f084e) (w 0x151a25ac7990306 0xdf44bac6890dd6 0xfe426d49bb8446 0x1e6a1fcc4bb097e))) (q (q (w 0x14cc4dd89ad1316 0xfe425f84bb073e 0x88c4d743f98b96 0x26be190879a935b) (w 0x25fc4c589bd8ed2 0x97c1e686cf0d8a 0xe7c19c83f90ef6 0x26b426d84bf0976)) (q (w 0xfe624684b50f32 0x1fca25ac06103e1 0xc4c3d246cf8aa6 0x341af83748627) (w 0x16e423b81a912da 0x2142ff8603046a 0xc543f987a90aa6 0x189c4b08715084e)))))))) (q (q (q (q (q (q (q (w 0x172c189896b10ca 0x9440f084af025e 0x11d44d043138302 0xc4e0c183130efa) (w 0x182a4b6c22312e9 0x190434949ad8ae6 0x270600e84e0937f 0xfe424683130f31)) (q (w 0x1b1636283cc8627 0x26e4362837909b5 0x151a4e1c3270b2e 0x191c35845478446) (w 0x271e00e89c5867a 0x271c270819310bd 0x217e059810112ea 0x25d614682c90559))) (q (q (w 0x36242fc47f10bd 0x21724e3c6370cb6 0x17642bc89c98c32 0x272e3ba87730ef2) (w 0x4f24aac9550275 0x151c4a149cd803a 0xf3436386a90da6 0x1b161cf86c4939f)) (q (w 0x270e23f839f1385 0x4f409d885f0ed1 0x270c0318259078e 0x1dd212cc39f061a) (w 0x273a42fc7791362 0xdf426d49c3873e 0x270c4e9c37913a3 0x24844d8879a9387)))) (q (q (q (w 0x12fc12c89c30142 0x1dea12cc5cb0976 0x274c4e749b184be 0x15e44a287849387) (w 0x18642ea885d0aca 0x270a4eac7870f16 0xfe424682591362 0xc4c25f84bb073e)) (q (w 0x4b4092800c84b3 0x96612c87988627 0x14fc134869d06d9 0x12142f885970442) (w 0x1dea1fcc5f508fe 0x25f60c1869d92fa 0x9a24e1c2390579 0x18ec0f886950472))) (q (q (w 0x4041fe833b09b2 0xae4099813101fa 0x275e4be85f10446 0x27660c0818307f2) (w 0x14fc4edc42f0ff1 0x1a4c4c283f093bb 0xada4efc22304d2 0xdac4ef89e18472)) (q (w 0xfe44be85f113ba 0x27660c1818113b2 0x14fc23f86c5097d 0x13f42b946c58be2) (w 0x43402080431352 0x18c09e813b0192 0x1ae433285970d8a 0x14fc23f86bb0dfe))))) (q (q (q (q (w 0x25fc25f839f0be2 0x11fc25f839f06da 0x2082362c5f10a7e 0x25fe110859705e6) (w 0x4ec05986b90d81 0x25fc1fc8063027a 0x11fc2f8853f0d8a 0x12fc1cf848d0bea)) (q (w 0x17c429f83cc87f3 0x1b16134869b0d9a 0x15042fbc2210bed 0x1a8436583cc92ff) (w 0x136a17fc5f505fe 0xf32365c53f0672 0x17d24d4c68f0d9a 0x25fc36249dd85e6))) (q (q (w 0xbfa362c4bf073e 0xbfe25f839f0536 0xbfa4f1c53f0be1 0x278c4bf86c50422) (w 0xe7c4d442ff93b2 0x1b164ee84bf13c6 0x1b1246dc8db0799 0x27644bf82ff04a6)) (q (w 0xbfc4d189b085ff 0x96424689d907f2 0xfe6255878a85ff 0x1b160c0818313ad) (w 0x1b341e6836b13bd 0x25fc13485f10d36 0x278c0c0818313c2 0x12e430786c512fa)))) (q (q (q (w 0x123412c82ff0976 0xbfe4e5877684b3 0x13ea362c04309f9 0x1e224bfc23d0472) (w 0x33c09e49a993aa 0xce44a049b180c2 0xb2415449cb87fa 0xe8c1d284f893ab)) (q (w 0x273603089cc93af 0x4f409d80b30c8d 0x1b124ecc1eb0326 0xde419e46c58082) (w 0x27961be854693bf 0x1bbc35889df09c2 0x1f4a4f3c63d0c8e 0x15e42d649e98956))) (q (q (w 0x27060c989c093d7 0x1bd431b89d90969 0x172c15844b58dd6 0xa344ea878913db) (w 0xb242e5888e93ab 0x4f406289d493df 0x27bc18787d293ab 0x1d9c2e5885e93e3)) (q (w 0x189c3ba485f8eee 0x27524f9c7770ece 0x13824fac18b03d6 0x11524fbc37f0706) (w 0x18f436e89f98192 0x13724fdc6bd0d72 0x27d44fec9f712da 0x27d624284290966)))))) (q (q (q (q (q (w 0xfdc21580b507e1 0x137411189b687ef 0xfdc34949b793ee 0x87c0f58269027a) (w 0x26ac4dc84dd1356 0x172c4d949ab897a 0x275603189d493ff 0x9644f989f50c1d)) (q (w 0x3f431d49f3891a 0x4ec34a8a018202 0x87c0f5819304d2 0x2941c2807e9407) (w 0x18dc32b8653011e 0x4ec08080fd0c76 0x87c0f581931406 0x12c4214848513fa))) (q (q (w 0x78c15d43858966 0x64c13486951402 0x1ab419e4653843e 0x26da32bc4550dba) (w 0x194e2cb81810ca6 0x165c4dc8a0309b9 0x250c1fd84da8d5b 0x276425a86b113ca)) (q (w 0x27f2358c37b03c6 0x1ac635889439292 0x4ec09e810101fa 0x12f435680630786) (w 0x27cc2cb83850ca6 0x183a329c259091a 0x26e612c86ad8966 0x1dd4367c6cf0c05)))) (q (q (q (w 0x10fc4fa87770ece 0x27642cb838493b3 0xac42e08600870b 0x27543bb89d98b96) (w 0x2756031813d018a 0x270427083fb13cd 0x1bac330810c93cf 0x62c4da89e713ca)) (q (w 0x4f4059843f13aa 0x1ac2330c0630276 0x4f405986610202 0x26ac03183c30276) (w 0x9642468385097a 0x25b21c2c9b90ca6 0x3144d946538706 0x4bc0c581eb027a))) (q (q (w 0x19860c1832703c2 0x121432984dd0b96 0xe1412c848d0852 0x151c34886f48d63) (w 0x26ae22080d892db 0x250c4dcc3a10c15 0x172c35884bd0cc2 0xe140c18259091a)) (q (w 0x18743c343858f32 0x189c3e846618c32 0x1fe2330c6610f16 0x267c4be46b18852) (w 0x87c0c082690d2e 0x25f44f081e303d6 0x1a5450082ba8d2f 0xd6c1d4469584d2))))) (q (q (q (q (w 0xdfc1c184da86b7 0x1e2431087d29287 0x270a330c6610f9e 0x1a5c4db823912ee) (w 0xe1412c818112fa 0xc344044697891a 0x20d43c5497790be 0x217c4f88789106b)) (q (w 0x111c4e3485f8cc2 0x1c32f89ab06da 0x4f407e81010c8e 0x10fc42f499f8276) (w 0x26a61fc89a890bf 0x26a44ec83150fa5 0x7ac42f813d018a 0x217e330843f0316))) (q (q (w 0xc0a32bc3fb0cad 0x25b437a82e70d4a 0x270421682230a8e 0x4f44fb899f13fa) (w 0x2712181c1f10472 0x1bbc2a384e107f6 0x3f44fb89b50c7a 0x11521fdc13d12aa)) (q (w 0x26c44e085470de2 0x4f4181836b07f6 0x1372181c9f70536 0x7a425a83fb8a8e) (w 0x27dc4aa80fd0606 0x1a5c42f8977136a 0xc0e2468259070a 0xa3406289ed0f31)))) (q (q (q (w 0xc843e9442d85fe 0x19744d5868c8d2f 0x27fa32ec3cd0d8e 0x12ac17f46a5864e) (w 0x27a421646ef8ef2 0x3144ad86c50d4a 0x12340f0812f0166 0x4f40c9818b070a)) (q (w 0xc0c0c181eb0276 0x1a964fb86b0885b 0x1b4c19e854709c1 0xf3406486c70d52) (w 0x27dc35284bd0cba 0xcf609d8061026e 0x1bcc25a86d713f1 0xdac32b84e10a8e))) (q (q (w 0x4dc03081e9067a 0xcf64fb89b50276 0x13844ef84410d19 0x1b1c35486d30a8e) (w 0xfea25ac9f7079a 0x2cc1fdc6470dea 0x12d425e4657827a 0x18643cb44b58d4a)) (q (w 0x1a963cc879b0cbb 0x172c354c7fb0f35 0xbfc34bc6a50d2e 0x10fc23d83a309fa) (w 0xe8e255879a85ff 0xe7427e86970ddd 0x7a425a82ff097a 0x27dc4da843f0cae))))))) (q (q (q (q (q (q (w 0xa6c0c1825f067a 0xbfe4e684de83d3 0x964246842d03d2 0x7a61818183070a) (w 0x7ac09e80c50551 0x27dc1fd442d8316 0x10a44e784bc87f7 0x1bcc36b845506d6)) (q (w 0x26c44e684e10a8e 0x27dc19e80fd07f6 0xad4171842d136a 0x78414d812f03d2) (w 0xc9c1c28259091a 0x7a6181825f0306 0xfc41fb80b70271 0x11240c082690d26))) (q (q (w 0xc0e10f85970886 0x29425883c31359 0x195434c807f04d2 0x1b1432d865f0da2) (w 0x2cc4e380d9007e 0x64c181813b027a 0x112c224821f03d6 0xbfc4e3403f8b2e)) (q (w 0x26d409d813d0166 0x12144dc84bc80ff 0x150411085f28607 0x9a4031807e867b) (w 0x1ab418186890d26 0x112c224829b007e 0xfe19e85970886 0x2cc06c86890cb5)))) (q (q (q (w 0x7ac0c9813b027a 0x9a62f7832c80ff 0x60c181807f09ba 0x112c224829b007e) (w 0xd6c1b6403f8886 0x261408086470d6e 0x8f411d89c312fe 0x12dc259897d0d2a)) (q (w 0xfc221844b0302 0x1fe0c981e3043e 0x2cc4e381010d39 0xa6c03f813b027a) (w 0x64c0f58449007e 0x3641f8865a80ff 0x60c09d813d0166 0xa6c0f5819300fe))) (q (q (w 0x271a03fc4490886 0xcc00640d98166 0x26d405b895a8477 0xbfe0c182ff0306) (w 0x4dc03080b5138d 0x112414d82ff0276 0x137a17fc183136a 0x138219ec0fd138a)) (q (w 0x255419e89cd04d2 0x112c0c189b505fe 0x9640f4807f0892 0x7a401f8995091a) (w 0xfe3c9848d04b2 0x18e203fc0e50019 0x88c2fb41e980ba 0x9a607b89b284b3))))) (q (q (q (q (w 0xbfe0c9806103e9 0x36219ec03f065d 0x7cc09d813d0082 0x26843c6435b85fe) (w 0xfde18186bc870b 0xfee3cc87f50f36 0x20d2216c43f0709 0x23c225ac7890cc2)) (q (w 0x1dec3b487990b96 0x10b4224833d007e 0x18f41fb84b4896f 0xfea1fbc1e9087e) (w 0x26c44bd81e90c7a 0xfec2e5879887f7 0x12dc4d8897b07ee 0x10b422484470882))) (q (q (w 0xcf621f848d067a 0x10221fbc1830ef5 0x189c36743fb81ee 0x12de3cc8797096b) (w 0xcf4216844907ee 0xd6a19ec48d087e 0x18f4364435b8536 0x18c4e583cd0192)) (q (w 0x1044a0442d80ba 0x26c4216813b03e6 0x12fc25d89d3073e 0x10b619e803f091a) (w 0x12143074541870a 0x272c15c897d0a8f 0xbfc02e81350266 0x1e6c2a38966826b)))) (q (q (q (w 0x4d4365899b062a 0xe141fb84b7026b 0xcf401f848d0a82 0x277c1bc88da870b) (w 0x1b1c217868c896f 0x12dc4e8839f079a 0xd6c17f839f00c6 0xfc24684bf0976)) (q (w 0x15fc42e42ff867a 0x172c2a9880c86b7 0xbfe21682fe896f 0xbfa216c2750435) (w 0x5a4055454187ee 0xdd425483d502fa 0x2aa2f7c1290122 0xdd42fbc09907aa))) (q (q (w 0x18e62f7800d0102 0x25ac23984610512 0x19560c087130f2e 0x18e209ac1350f19) (w 0xa2423b846312d6 0x4d43cb87130f32 0xef209ac1810caa 0x2641ea857b06ba)) (q (w 0x4d42a042898952 0x123419e838505fe 0x4a4006403f807e 0xbfe30c87fa826b) (w 0xfc3c9433d8b96 0xe161be85f0807f 0x123635d86f30a89 0x8d22a0c7010ae5)))))) (q (q (q (q (q (w 0x12ea31cc0850aa6 0x1bdc01f46558892 0xbcc196403f8f1e 0x94c12b868e8caf) (w 0x15f40eb85068cbf 0x1a5e30c84b68d2b 0x86a34cc0f712e9 0x178c302469d862e)) (q (w 0x1a662e886988d4b 0xd32358c6b706ad 0x1ade2028407071e 0x17fa005c00b01ca) (w 0x93c49646c78bc6 0x17fa25bc4b710ba 0x1412365c21b0aa6 0x1aea368c6170b7e))) (q (q (w 0x1af2369c48508fe 0x1842377c48508fe 0x12a41ba46f18aca 0x14544b248358946) (w 0x217e29a85a08a2b 0x111c46dc3c7097d 0x3ec1a8841691e3 0x259e224877692ab)) (q (w 0xab24b6c2fb0661 0x93c2c5493d927a 0x21da4bac85d0b17 0x21c0b948778afe) (w 0x154423887e692ef 0x25ee07b82ac8fcf 0x16324bec091014d 0x270c197499f875e)))) (q (q (q (w 0x26ae07b82b09353 0x86a4bfc97f065d 0xd324d6c27b04de 0x275c25e49b58722) (w 0xcfc35786f2936f 0x70c15b433f8a8a 0x9f40e282ba8d5f 0x26e6347868b0c86)) (q (w 0x26dc1d0839d09f1 0x26de038800c873b 0x103a12dc25b0661 0x33c1fe49c18942) (w 0xbe42f949c38676 0x273622c8374938b 0x1bac2a249cf88ca 0x93404f49d18c82))) (q (q (w 0x27e1b9849302fa 0x93631485cb0565 0xcd4301822d0515 0xace2ed89148517) (w 0x202a48ac04b06c9 0x2422405c41d0232 0x14743a749098092 0x189c139474b8e96)) (q (w 0x274e034800c84e7 0xd924eac3c9097d 0x54a4ebc4130766 0x2ba4efc14d008e) (w 0x156430249e1810a 0x153c0d584ea93cb 0x27a622485f493cf 0x5224f6c4d109d5))))) (q (q (q (q (w 0x324f8c0e700de 0x1fd24f9c121024e 0xe9c1d449f588ea 0xea60c584dc874f) (w 0x180a4fbc4190809 0x4b420a49f988ce 0x27fe079894e93fb 0x280617d82590661)) (q (w 0x20b2409c2d51025 0x13442e24a0385d2 0x23be17c88ee940b 0x281e20080310809) (w 0xaa415682910475 0x282e0c181369413 0x1fda506ca090811 0x6b415847f7883e))) (q (q (w 0x174c2bc8616941f 0x284e20d87ec9423 0xdd2462c4951189 0x176420a4a1587a2) (w 0x28662738408942f 0x20324b1c5c912c5 0x248a50dc5590b8e 0xecc20a4a1d8b92)) (q (w 0x60c25d4a1f8826 0x10141c784069443 0x1f761ae87dc9447 0x100a512c25f065d) (w 0x14c2094a2788ca 0xd7c2084053881e 0x181a515c1291453 0xee42c64a2d85f2)))) (q (q (q (w 0x28be285850503b2 0x13aa518c129082d 0x15441a64a338a96 0x162c30b4a358a96) (w 0x28de241860e8b17 0x21f251cc0eb0295 0xd7c20b4a3b8302 0x172407588bc947b)) (q (w 0x45451c48bd8836 0x29062dc8052947f 0x4f2488c9110c05 0x152c3634a4380c6) (w 0x125408e8a288d8f 0x291611985609453 0x211a523c4d109dd 0x11a42024847891e))) (q (q (w 0x292e31486009493 0x27d2482c5c71209 0x14c00649f58b92 0x17241c48400949b) (w 0x21ee17d887a949f 0xa7a528c2610b3d 0x21c0574a5385f2 0x177c4824a5587b6)) (q (w 0x12de30c84b694af 0x16b22c1c5830b4d 0x4640a545a78afe 0x296e1b2840e94b3) (w 0x2976078841b0809 0x104a52fc1850e09 0xb441394a618946 0x152c30c85fc84e7))))))))) (q (q (q (q (q (q (q (q (w 0x10022fec5c70bbe 0x53a531c4670b92 0x104a532c0270062 0x10fc3024a678bba) (w 0xa342e782ae94d3 0x69406e82ae94d7 0x126c1ad4a6d8b9e 0x29be33f81ca86b7)) (q (w 0x29c616581a514d5 0x21da539c2f90659 0x21de30f836f07a2 0x29d614082751259) (w 0xaaa53bc5d90825 0x204253cc1a5051e 0x174c282481184d6 0x13f412081c694f7))) (q (q (w 0x13443814a7d89f2 0x1a96352821a94ff 0x211a540c0e50c91 0x41415c484788b6) (w 0x27062ea89c09507 0x532542c2fd0be9 0x9e41034a878842 0x1042544c071033e)) (q (w 0x13c2545c11f083a 0x14a453f455b8ab6 0x2106165884094ff 0x17fa471c1d711c5) (w 0x2282546c46b0abe 0x61440a4a8f8356 0xd2a40ac2650792 0x120c3054a918722)))) (q (q (q (w 0x29e62e78a789527 0x8cc2af4a9585aa 0x19444a54a97872e 0x11d43004a9980ce) (w 0x2a6a54ec5df1537 0x9b44654a9b8b92 0xeb42674a9f80ea 0x11561bd8454875b)) (q (w 0x238a510c4831441 0xefc25e48e38bb6 0x2a8e0c183309543 0x13f2552c1190299) (w 0xcc1a54aa78a26 0x244623589109553 0x248e2e484191245 0x2572555c3930699))) (q (q (w 0x10140b984030b9a 0x56c2f585c492bb 0x29161cb8a44955b 0x297250dc61d1435) (w 0x189c4184a5d8ba2 0xfee2e883fa955f 0x293a558c5130d89 0x171c3634a4f8716)) (q (w 0x27f62ee89fc8d8f 0x295a525c5cb1495 0xb645364a578c32 0x1b8e22f86e294db) (w 0x2a559c51309b9 0x16644dd400b8ba2 0x278e22689e29377 0x25d24bdc5d112f5))))) (q (q (q (q (w 0x172c43049758baa 0x28362e88a0c90c3 0x24da472c62911c9 0x172c36549378b72) (w 0x1ec004807c8d97 0xf941b783e280f7 0x14242dd850c80fb 0xf961488a6c87c7)) (q (w 0x12da284c44d0709 0x14843e044b78baa 0x111c1b6450d8a36 0x64426f45bb8882) (w 0x2ad6237881a94db 0x28663018a1913b1 0x1cb255bc0f708ea 0x144c5364ab991b2))) (q (q (w 0x2aee54b817294db 0x6f415b4abd8c06 0x2b060cb82a2957f 0x6fe0df805d03e1) (w 0xaea561c61b10b9 0x118c4134ac5837a 0x134c2e24ac78bc2 0x2b261c8860289a7)) (q (w 0x1322554c38f1551 0x8f427d4acb8846 0xcc272834c959b 0x41409c44e59446) (w 0x177c2eb85c4959f 0x116c235837495a3 0x2b56290875095a7 0x1fa29bc53709b5)))) (q (q (q (w 0x41c15d407f81f2 0x2b66120857695af 0x35631b865b01a9 0x2b6e08980dd0299) (w 0x54a56ec1050575 0x23243cb4adf883e 0x2b8e08a814895c3 0x23462e988d10a1d)) (q (w 0x1322572c3c90f2d 0x11bc30243ad875a 0x175424b841695cf 0xf5c23684ca95d3) (w 0x2bb620c8a6295d7 0x17d2577c42f0d81 0x5fc12d4af185f6 0xadc020810a95e7))) (q (q (w 0x12c2084af58572 0x121c3054af7808e 0x121c244882095f3 0xf641e9837495f7) (w 0x12f41bd84ba95fb 0x190c34181c886f7 0x115435c86dc95ff 0x74c294850688ab)) (q (w 0x18dc32546dd89a2 0x19ea580c0670c97 0x71a33dc1990c86 0x18420e3c68b0cfe) (w 0x118c1ba4b038912 0xa440064b0588ee 0x17740928412960f 0x2b261c78ac89613)))))) (q (q (q (q (q (w 0x5ca585c41d099d 0xb3448b4b0d8466 0x47457b814a922f 0x2c3e08f8a6695ef) (w 0x1a2634486d9089d 0x1b6653b83650821 0xa7c150801b0cf5 0x2c4612082b68cf7)) (q (w 0x2c564108b138c1a 0x15ac305839f0b35 0x2c66165888e962f 0x1af206ac0b301a9) (w 0x15ca58dc48108fa 0xb3418f4573847a 0xe342634b1d81da 0x149c2834b1f872a))) (q (q (w 0x277c504890a9643 0x1412078c5d101e2 0xd62485c50700aa 0x28c21acc6bd0d66) (w 0x47c16346b386c6 0x28c60de81f29413 0x4e24eac18113a9 0x14f44104b2381a2)) (q (w 0x2c9e03181f2964b 0xa8256fc0ef15bd 0x10a44104b2985ea 0x2cb6018834a9657) (w 0x132a05dc0bb0019 0x17245034b2f88d2 0x4640a44b3188ce 0xbc417b86909667)))) (q (q (q (w 0x5c4014816e966b 0x2cde17d88208053 0x192c0324b3985e6 0xd561aa84fc8c97) (w 0x17c259dc6790d15 0x16f41554b3d888a 0x24540a54b3f8b62 0x22142ba4b41882a)) (q (w 0x220e22488828aeb 0x29da470c44311c1 0x13c1b24b438232 0x2d1606389b8809f) (w 0x182a206c4830819 0x131a5a3c4850ade 0x2d2623484990832 0x22d614a81211169))) (q (q (w 0x137a5a5c0c90271 0x4da0c9c1930676 0x164c306433b84fa 0x1a2c0dd863c8b27) (w 0x2d3e21485f0969b 0x2d4607f81030c8d 0x29a5a9c2f50be5 0x9741954b5582f2)) (q (w 0x2d5e0c18a7284bb 0x4145acc03b0575 0x20ae212882a96b7 0x23f25aec6870cf9) (w 0x2d740e44b5f8256 0x2d7e2ee8b5e96bb 0x2d86314846f0c05 0x100a459c0f51165))))) (q (q (q (q (w 0xb40b94b6388d2 0x2d9e23e882096cb 0xd5246dc44b11b5 0x78c14f4355838a) (w 0x19925b4c32b056e 0x1682332caf5000e 0x6145124b6b8452 0x2db62e384ea944b)) (q (w 0x2dbe02e81030271 0x2dc61d2839f0b3d 0x7d25b9c17f0e09 0x12741ba4b75803e) (w 0x2de622285f496ef 0x7c40fa82390395 0x117423683748397 0x2df602e813896f7))) (q (q (w 0x2b2a5bfc62910c1 0x189455a4b8188de 0x2e0e0d6800c956b 0x1d92507ca0f0019) (w 0x2e163a987658642 0x65617b81950549 0x174c2bc849f10b9 0x3a4166884e970f)) (q (w 0x1bc637883e2909f 0x17ca5c4c2cd1079 0x18a419a4b8b85e6 0x29be537868a971b) (w 0x142a5bac01516e9 0x6c0fa4b8f83b6 0x1a402b4b918022 0x186c4254b938122)))) (q (q (q (w 0x63417b82a49097 0x2e5e044800c972b 0x13c234ec31d0d39 0x24402b4b998ab2) (w 0x15e42688a7a9737 0xc843e34b9d8a4e 0xf5c1ba4b9f8ee2 0x1e425d1c3d11743)) (q (w 0xbd414f4ba588de 0x2ea60c782a2974f 0x11dc1ba4bab81a6 0x2ebe16b82a8975b) (w 0x5ca5d8c5e106e9 0x189c3c04bb38116 0xe042d04bb58c4a 0x2c825dbc94b06da))) (q (q (w 0x2c862e984d10af2 0x2ee63b786250ee9 0x2eee2e985871585 0xae25dec52709d1) (w 0x9842d04107820e 0x2f060dd8646977f 0x66a5dec4d11779 0x18ac13f4bc3844e)) (q (w 0x10401c81f2978b 0xe5c586855e978f 0x172c0b9833d0c0a 0xb6c3a1433d8bbe) (w 0xcd413b83089793 0x8325e5c2db0c3a 0x2f3616d87f30342 0x20a454a85e31519))))))) (q (q (q (q (q (q (w 0x204c13586a71022 0x2042409c5cb171a 0x203a182c335060a 0x20401a480f8b62) (w 0x291e2948a46951b 0xa7c33d821f0655 0xbc417b868e979f 0x2f4e1c684ca97a3)) (q (w 0x291a5eac08b06e9 0x86a523c5cf034a 0x5cc0b7808502b2 0x173c0d28b1897af) (w 0xc1616783049633 0x1ffa5ecc4490f31 0x9541974bdb8b8e 0x2406480821a97bb))) (q (q (w 0xc12409c6291025 0x1b45714bdf8c52 0xcd413b87f295c7 0x324067864697c3) (w 0x2f9610f833097c7 0x1b725f3c56d0c19 0x1b762ed8a7f11be 0x17cc30685950655)) (q (w 0xcaa5f4c2f914ff 0x132a5f5c60d0ae6 0x2fbe3128bed87a2 0x16725f8c5970655) (w 0xc7446f4bf38ada 0x2fde381850717eb 0x323f2c8310fc9 0x8940cc4bf980da)))) (q (q (q (w 0x2ff646f850697f7 0x141a5ffc1a11141 0x38441b4c018afa 0x12745f74c038522) (w 0x26660358998980b 0x86a603c5590435 0x91453c890f1142 0x22860d28209041a)) (q (w 0x13bc27580311521 0x2a4611b821a94f3 0x2c924ccc2791331 0xe842ce4b258a76) (w 0x174c5614c098b42 0x9545f94c0b8b0a 0x30362b283e297e7 0x208246ec8dd0019))) (q (q (w 0x1b72607c44d088a 0xf5c26746dd863a 0x304e0ad816c9823 0x662606c3511819) (w 0x305615082a305ee 0x1ffa60bc26d0435 0x39c44f4c1988de 0x20a612388289837)) (q (w 0x16241dc83bb0649 0x286e50d8308983b 0x1a9e5c686a70fe5 0x290a440c1811101) (w 0xac44c4a438302 0xcc564834a8057 0x152c29384e909d6 0x1eda019c4d10b8e))))) (q (q (q (q (w 0x28ca44cc7490a42 0x244c3a54a338b8e 0x244e43187428e97 0x1f1a5c6c2db17c1) (w 0x148c3e84ad595aa 0x161c2834be18ea2 0x20444498204983f 0x134454a81a517fe)) (q (w 0x2a565c687429023 0x181a5fecbfd0a15 0xdd25fdc89517f6 0x224c60f4c218af6) (w 0x141a60fc5d30436 0xdd410d88930b12 0x308e2dc85e10bc6 0x180c612c5530435))) (q (q (w 0x18042df85e30d2a 0x9d613a88ca984f 0x16cc0b0c1610879 0x1960c280649853) (w 0x30ae2f084630c09 0x52a606c1b51819 0x149c4f64c2d822e 0x30be119816a93db)) (q (w 0x4f2618c3c30979 0x2f42619c06302fe 0x178c6034c358c86 0x30de2ac869c980f) (w 0x17409d4c398c0a 0x30f607f86429877 0x301e3008c070c05 0x86c61fc55d0c05)))) (q (q (q (w 0x310e12a8bd09883 0xa7a622c46f180d 0x106c5874c47831a 0x2c761468b1c961f) (w 0xd6a598c4191661 0x173c55b435b8c36 0x1a562ed8694956f 0x28c225bc4ab096d)) (q (w 0x176420b4a318a36 0x204e16a88129893 0x3112603c5c7180d 0x12645a14c458b8e) (w 0x30762c28c1c9687 0x2b32408c5291021 0x16fc6114acd8386 0x30e62e38c389847))) (q (q (w 0x26d2411c5cb1045 0x10242738a0d0012 0x11d415685c10c0a 0x2607b82a90b96) (w 0x2d0a4b0cab712c1 0x36c4564a0d883a 0x204616a8810956f 0x2182365c31b0d95)) (q (w 0x1bc4e9486188de 0x312e1d585049687 0x180430185e31849 0x74c2ed8bf6989b) (w 0x31462df8604989f 0x1b2a1acc1bb06b1 0x1b2e30c85df0646 0x7ba406c9711019)))))) (q (q (q (q (q (w 0x1bc0a545198a32 0x24fe49f89d892e3 0x24fa629c3d30995 0xac573493f88de) (w 0x11bc2e58abb02e6 0xc92015c93f0c4a 0x1bdc3a14247848e 0x31561c4834a927f)) (q (w 0x1f3262bc6190f35 0x1e5262cc7c70a26 0x14e410d4c5b8a26 0x316c3c945398b96) (w 0x16fc2da860098bb 0x318628b879498bf 0x19ea631c18b0545 0x1e5a33dc20f05e2))) (q (q (w 0x145c3cb4c6198c2 0x319e07f813698cb 0x131a634c5e10c01 0x11c41ba4c6b87a6) (w 0x11d43014c6d88be 0x31c619087a898df 0x1e6a639c3210fa1 0x11c46398c2110ba)) (q (w 0x12ec23d8c7108be 0x176c1f3843f1442 0x308632f832e88e3 0xf9c638ca3718e1) (w 0xcc40f582a498e7 0x31d651b879a83d7 0x31cc2e486010bbe 0x9844c4447188e2)))) (q (q (q (w 0x3082238c47118ef 0x3fc3218c2185e2 0x4f409b806103d6 0x11c6238875316de) (w 0x1d4e51083210ea1 0x1d4263cc5c90ff5 0x10fc63c8c7b946e 0x11c43a2873f0ea6)) (q (w 0x191c4a5447187ce 0x1d4e24184bd07da 0x11c463ec30d0ef5 0x320647c870e98ff) (w 0x1d9c39f82e11486 0x301a238c47118fe 0x11d43728783063a 0x60c1f3877d0eaa))) (q (q (w 0xc343a0473f861a 0x320239fc1830e7e 0x60439f876705c2 0x197a238c4710306) (w 0xcb44c4864305e2 0x1cfe51b88090eca 0x1d9634e85530c09 0x4f40308b6f0e7d)) (q (w 0x1f0a39fc13701fe 0x31ea404c7610dca 0x1e6a39fc73f0642 0x18407f87970ea6) (w 0x189c5b7813d026e 0x4c1514c7b8c3a 0x4dc01c875318ff 0x1d3c3a88c67027a))))) (q (q (q (q (w 0x189c30e8c7b0e7a 0x1cf63b484710e7e 0x31d239fc3e70f19 0x11c439e83f70c3a) (w 0x11c60eb821a87ef 0xcba1fbc3f70e59 0x30840f5473d84a6 0x1d4e3be81eb8c86)) (q (w 0x154c2ac82611011 0x17041638891065e 0x176c62f86010c06 0x1d4c2e484750ef6) (w 0x3ec17283e700c2 0x1d4e09e810301fe 0x2dcc38583d3165d 0x183c3a7837508f6))) (q (q (w 0x18042a9855d0bc2 0x1d4423385c913f2 0x1d2434e874f8642 0xf9c3a987450e82) (w 0x189430c87be8ea7 0x7ae0f58bb4965f 0x1e5c5dac261065d 0x1840f5877b1843)) (q (w 0x1d4c09e810301fe 0xcb4621832e83d7 0xfdc0f587428ea7 0x7ae09b87690eae) (w 0x11bc60386e50f41 0x310e3cf869d042a 0x1efc633c47518f1 0x17243ff879a98f7)))) (q (q (q (w 0x320e63d8c8188ce 0x8543728c070f6d 0x2022603c69d08ea 0x15641df874b177e) (w 0x11ec44884cb0aa6 0x14cc2e0860f058e 0x176c4fc8c5f0c02 0x301c3a5c4670b92)) (q (w 0x15644fc48099906 0x1e0434e86e50f06 0x20261728c431012 0x224616385c11871) (w 0x7cc0c881b50f42 0x148c130846f03ea 0x1e7c3be86250f4a 0x168c4844c078bb6))) (q (q (w 0x3405380ab0b7e 0x3d40bc87650502 0xc840b981710c66 0x1a7423a883b010a) (w 0x1d962e485db0e32 0x6440da8891173d 0x2f8413081f503e6 0x1f0a5cfc5db0fa2)) (q (w 0x17041518c390322 0x3d400681db058e 0x1a7438f808502e6 0x30d23e1c83b0bb6) (w 0xcac302853317e6 0x63c0da82c70b82 0x148c13081f503e6 0x2e7c2ed85c90f86)))))))) (q (q (q (q (q (q (q (w 0x1d94233861b0c4a 0x72a3e1c2e502fe 0x1f0c3bd41cb831e 0x2dbc1fb8809180e) (w 0x7ac09980ff07ce 0x29a099c2e501f6 0x30e411685311212 0x1f0e2e085c30c0a)) (q (w 0x340ed8091058e 0x1d2c0b9862501ea 0x1a74386883b010a 0x1d745c2817f08ce) (w 0x4cc3ac881f0eaa 0xb941f383f701f6 0x2c32099c5db03d6 0xc7410d800d01ea))) (q (q (w 0x17244fc86010bc6 0x1e44093812108ce 0xf9c1fb873f1012 0xb1c0ed800c8e97) (w 0x30e40b985c101ea 0x1b9446c8793010a 0x1a7423385db1076 0x1d5603182e50eca)) (q (w 0x1d9604080f502e5 0x48423388d9001a 0x1cfc3aa8791024e 0x4cc09c83f70e96) (w 0x18943e141338eae 0x76c048874f058e 0x2140b980f5001a 0x17242ed869d1076)))) (q (q (q (w 0x2bf4054474b88ce 0x1640b6815b02ea 0x27cc09c808101ea 0x119c385874b01f6) (w 0x1d143a0874902fe 0xb941f383f70266 0x13c2099c76903d6 0x5d62e485570682)) (q (w 0x23320f5c3f70f21 0x27e43c9870b8ab2 0x1d5c31482a30322 0x4cc39f81eb0e86) (w 0x18a4414833483d7 0xb843b785c908ce 0xf9c09981eb0ed6 0x2fda099c72d07ee))) (q (q (w 0x267c28341eb98be 0x5cc044869c87ef 0xb4204474181ea 0x119c07a874b82e6) (w 0x1d56638879e8e9f 0x11d461347c387ce 0x7aa404c7c30bb6 0x2a740e985db08ea)) (q (w 0x141a0f5c8090f86 0x154c30285bf1266 0x1f0c23a85db0d3a 0x186463a8b2f03a6) (w 0x13440d388a48f87 0x20a64cc800c9013 0x7ac3e183210c65 0x17243aa41eb8266))))) (q (q (q (q (w 0x2ec20f5c3e703d6 0x20c43aac601180a 0x1c0c12788df08de 0x74c2ed8c5f0a0e) (w 0x16fc62747c388de 0x6cc118899f8c0a 0x1d3c1978251040e 0x11bc3c681d30dba)) (q (w 0x4f43e1862500b2 0x124c56541b387ce 0x2be44a64a9d86ea 0x1a2c2b68bf31606) (w 0xbc45608b510c7a 0xa8408180ff032a 0x5cc05d817081ff 0x1a740428a891332))) (q (q (w 0x20a205dc71503a6 0x1c8c3a0869d1076 0x1c7c28e80fe8e83 0x16fc1fb40ff8e36) (w 0x8c41178605015e 0x9e40e985db040e 0x1ac41d800c87ef 0x1a740e98a8907ee)) (q (w 0x1b743a0831d01fe 0x267a05dc3e70176 0x318c10343f7845a 0x16434e81d307ee) (w 0x2ee23780bb0272 0x5c41038159182d 0x2a2444f8081005e 0x321fbc715001a)))) (q (q (q (w 0xfdc09081270e9e 0x484093846f03a6 0x2ec07d813900b2 0x5fc3e1862507ce) (w 0x309a05dc3210366 0x6ce23385db0c4a 0x5fc00687650e19 0xfde44481270242)) (q (w 0x2dcc00689990e19 0x20ec3b0869d0e9e 0x1d6423381b307ee 0x4cc3bd83e70176) (w 0x154454e40bb83d6 0x2fd456986250c06 0x141c38183b50642 0x7ac05d85b50b92))) (q (q (w 0x4cc0e985db0816 0x281c620834c8177 0x18cc18e83170802 0x26d430241b388ea) (w 0x177c23a8401140e 0x10943c685c90366 0x5c20d9c3e70816 0x7fc100808516aa)) (q (w 0x74c2ed82c70d3a 0x3fe07f872283d7 0xdd21fbcb730f2d 0x31042f0893706c2) (w 0x13fc02b47038c02 0x8cc0b885c502f2 0xd845ea44ff95ce 0x17842fc8937046a)))))) (q (q (q (q (q (w 0x1c361a68a628bf3 0x1c8c38185f909fd 0x20ec0f5874f001a 0xc5c18e832108de) (w 0xb1c10081ff03fa 0x176c0e983f70d3a 0x2f4415041eb8a56 0x130c05580fe87ef)) (q (w 0x16453181790272 0x8cc101834d02e2 0xafc34e822d0aba 0x14a429581d30642) (w 0xdc5608c3c81ff 0x1e5c3c981370ea6 0x1d3c07f817f001a 0xa8c0c586050c02))) (q (q (w 0x14ac0f585c1052a 0x1c4a07fc46f0a52 0x49c00680f5113e 0x3ec09b817f0242) (w 0x4cc237878d01fe 0x1e3207fc75707ce 0xf9c0d980ff0b92 0x2ec09985290a56)) (q (w 0x1d4a05dc30d0ef6 0x2ec3b440ff8c86 0x1ac5cd40bb8e5a 0xaec606860a8267) (w 0x38c00641b3881a 0x2ee54180ba83d7 0xa9215fc0e31159 0x6ca27fc2f717ca)))) (q (q (q (w 0x1cb20d9c483020a 0x119c55e40bb8176 0xed41ba45f9818a 0x224c1a0850b0a0e) (w 0x16e42f185e10812 0x142e29484d10b92 0x3112381c40b1055 0x1d523a0c769063a)) (q (w 0x119c3aac5c915d6 0x1f0e1a083748ec3 0x1d822fcc7410bf1 0x1e4405d85f90fca) (w 0x102c4868b808bf3 0x17e61f385f90f3e 0x1d0606284af0e05 0x17e23b0c1830659))) (q (q (w 0xd3420445f9946e 0x24043a781730116 0x85434e474f8b92 0x11bc062874f8e9e) (w 0x18cc3b486090dba 0x1f9605d85f90c12 0x2740ed812700ad 0x1f0c006807b06c2)) (q (w 0xafc2048089010a 0x30e448085e102e6 0x3143a7831d0b92 0x2ec304863308de) (w 0x1cfc3f285f90ed2 0x1ec312879080f7 0x314381407b8bf2 0x1d04639876a8113))))) (q (q (q (q (w 0x1ee05d83e700f6 0x2332093c30d0ed5 0x18a40444703961a 0x17e405d83e7024e) (w 0x40c61d407b80f6 0x11d43818b608113 0x178444d4103818a 0x1ea2fcc475024f)) (q (w 0x11d43ff407b9506 0x306403d879a8e07 0x2af23a7c7910b92 0x186c23787ff0b8e) (w 0xf9c3a787a90f3e 0x1f9605d807b018a 0x1d3c3d48b870f3d 0x1ec1f387e5165e))) (q (q (w 0x1d3e1918bd680f7 0x1cfc05d874100f5 0x2ee30c8c6680f7 0x35a3a0c07b0e59) (w 0x1c0a06bc6370cb6 0x11d43a7465b8b92 0x1f9607587408e07 0x28723ffc0271859)) (q (w 0x1f943a083e71006 0xeee1dd80568fcb 0x143a3f2c7e50f21 0x321ddc3610776) (w 0x2a2414c0df01de 0x4244c040a98122 0xeb43718ba09057 0x189420f8467099e)))) (q (q (q (w 0x150634885409077 0x27b2367c4750d9d 0xeb41ba48898b8e 0x227e0828ac49137) (w 0x1ba222fc45f06e9 0x180c2998409066e 0x172437280c50dd3 0x25362488a10915b)) (q (w 0x86a4c0c5fd0f35 0x178c5ff89ad0b06 0x160e296854b0b7e 0x119c2e48a070e19) (w 0x7641b0850e8e1b 0xb245bf41d98b12 0x1c3452784ce9333 0x1f0c531470d88ce))) (q (q (w 0x26b624d8c0a933f 0x1d72527c0c51579 0x11d4374475d92c2 0x1d4456a86e5018a) (w 0x1ba66338a370b92 0x1d2444c84751159 0x1d5a374c7930dd2 0x1ba6374874992c2)) (q (w 0x2602393c9610e4d 0x152c637489988ea 0xfb422a46e98dd2 0x1c7a4c0c303115b) (w 0x172450c4a6395ca 0x11d42e486a89433 0x2a2663d86a9946e 0x1eec3f287e10f71))))))) (q (q (q (q (q (q (w 0x258454486e90d52 0x172407589828d53 0x3dc19e46e988ea 0xb5c078433d88ea) (w 0x2586034814881e3 0x260e23a8abb12c5 0x22a2544c06116a1 0xf541ba4a9d80c2)) (q (w 0x2b964d0875695ab 0x1b92581c60f0f35 0x120c62b4b2f818a 0x2c0a5a8c7431842) (w 0x120c25786a90c3a 0x12bc354861d0f36 0x19743544b558ef6 0x26043cd465d895e))) (q (q (w 0x17b425d84bd06f6 0x1e6a4c0c65d07ce 0x19744c08b7f8906 0xdec1e088ac8cbb) (w 0xf9c2f684bb097a 0x12bc3548b510cba 0x186463a465d96aa 0x22b63cb84af0d52)) (q (w 0x6144c0c74f0e25 0x12bc193858f0c66 0x22b425786a901d6 0x1aa623a8b550cba) (w 0x1cb2456c1830e59 0x2d5432e81830d52 0x1aa63138b8c8cbb 0x2a7c5eb4b518cba)))) (q (q (q (w 0x186463c4a9f81d6 0x2e0605d879a96ab 0x1c4a5c2c0090ead 0x1e5c1e48a9f953e) (w 0x2e362fe8c74970f 0x12ec1df843f170e 0x22625c3c65d097a 0x1fca44cc6e9146e)) (q (w 0x2b8c0b982bf172e 0x4ca16dc2db01d6 0x2adc0068115039a 0x22dc05383ab0102) (w 0x1d45eb809704da 0x6140758a9f0e26 0x226423a82db0ef6 0x1ba432e84af170e))) (q (q (w 0x1d41418bcc812f 0x2244cc52905b7 0x2f2c3bd48b785b2 0x250c4a84a9f8cba) (w 0x12041f385ed0f26 0x250e25f809708fa 0x20544c0c0eb1301 0x10fc4a18a570f2e)) (q (w 0x2a7c2ef85c9097e 0x2b8e5e8832c9287 0x1e5c1e28bdd0d76 0x11f424089430176) (w 0x260205dca9f012e 0x2a7c05d818508ea 0x197445b87568177 0x25c241879b0176))))) (q (q (q (q (w 0x2ee1908768812f 0x11f606680c70c8d 0x2a0c240c0970e59 0x250e31386ce916f) (w 0x17b43c586610d9d 0x260645b87688d9f 0x17b41f6839d08a9 0x12ec25e837b07ce)) (q (w 0x25e04b87410f2a 0x2ea22ac6cf0fa1 0x25e04b8b7f116e 0x1386009801509c1) (w 0x197404b88411301 0x25c0c18c7c812f 0x1cb204bc9810902 0x25c632877b16a2))) (q (q (w 0x1b3e3a087368903 0x1e5c354c65d0d52 0x21f438948418902 0x25c32e8ae11132) (w 0x1b3c04b884118c2 0x27d45bf84810d52 0x145c22a44818ef6 0x159457c4455812e)) (q (w 0xdec1df89510b5a 0x120c18184bd0976 0x17b4142862708aa 0x25c288865d07ce) (w 0xdec54187d486f7 0x1204097807b012e 0x2a0c3b9437b93ea 0x4bc03d837b08ab)))) (q (q (q (w 0x2a0c3b3437b8902 0x31721bdc48106f6 0x120604b8a5709ea 0x1aa604b84f518c2) (w 0x1f5604b8a5718b9 0xcbc1288aa10b59 0x1f542bc8a1108f6 0xdec04b85110c32)) (q (w 0x318404b437b8bbe 0x210657080968fab 0xc8c07584751201 0x197442084d117fe) (w 0xdec3ea80970a22 0x31621bdc6a90d9e 0x2e32354c4f5146e 0x1aa45bf84bb087e))) (q (q (w 0x1aa604b8c65012e 0x1aa21bdc37b18e9 0x115428b87970902 0x25c1bd812f00f6) (w 0x1ec3658c7480f7 0x11560d9870686f7 0x120663088110ef5 0xb641f28bf91141)) (q (w 0x17121f2c5110e5a 0x177c2e98c1f051e 0x2a3c1f281b30f36 0x21043ea84d11012) (w 0x25c288865d0b92 0x1ee03d837b0ed2 0x1f540d9ca371701 0x20cc19e845486f7)))))) (q (q (q (q (q (w 0x14443f186e90e82 0xcf61bd81b3012e 0x258c2ab82db0119 0x11d4075850b02e6) (w 0x20243a08bff0ef6 0xdec19e848109a2 0x6cc04b85110cba 0xb6e3818712811b)) (q (w 0x142c16d86330c01 0x13445ff847501d6 0x144425785c915c2 0x2346308185064e) (w 0x197404b81b300f6 0x20cc40483e485b7 0x60c63082db0e82 0x197403d81b3011a))) (q (q (w 0x210203dc0970a22 0xc6436e408d8366 0xdec04684d117fe 0x25c288807b0366) (w 0x2363c8807b8cba 0x25e3cb87e10f35 0x1d5a0d9c5c904d1 0x1f843cb42699026)) (q (w 0x20ec32d809685b7 0x3204bc72d011a 0x37e479814d01be 0x1d5219ecc810119) (w 0x1894233860f08f6 0x1efa19ec08d067a 0x1ec541876f0642 0xcf416d80971902)))) (q (q (q (w 0xcf607b8756812f 0x2204bc0970f29 0x2619382b505c6 0x1ee04b807b0fc9) (w 0x1ec04684671341 0x2ce05980d686f7 0xf9630284e70561 0x341ba81d90a71)) (q (w 0x39407c85570ab2 0x286430185b90bc2 0x1ec3bd86291496 0x119c04b837b09a2) (w 0x119c3fb4455811a 0x1a72004c0090903 0x1da40d984e78356 0xc9c03d84810012))) (q (q (w 0x26046837b08aa 0x24243ef8249040d 0xa3c00688930436 0x291a0d9c5bd0522) (w 0x308c0d980f707ca 0x5d42338bff1012 0x14a42e484d1034a 0xdec046800900f6)) (q (w 0x26fc1334009812e 0x23621a847880f7 0x230a04bc419081d 0x15ec4934175830a) (w 0x9260db8b4c8367 0x16721bdc49d18d5 0x255a1f2c5350a3e 0x10d606380cd0492))))) (q (q (q (q (w 0x141c282805503b9 0x120630d897488ab 0xd92285c45b0991 0x171c2af451f80a6) (w 0x116c4328aca8a73 0x12bc401855f8bf2 0x116c09345f98a16 0x197601c813c824f)) (q (w 0x1d6a093c48f024d 0x17e2354c75907ce 0x8b446645f98926 0x1d1a365c2d1066a) (w 0x1cc418280d10dca 0x209c35483e70f5a 0x116c30085c70d96 0x49c5b085e11536))) (q (q (w 0x2cbc3a246cf8c52 0x1e8421c830502de 0x171c36586cf0abe 0x2d8454d86010d52) (w 0x178422d8827024e 0x14cc5b041278c52 0x10e63d181911566 0x18a441387410d52)) (q (w 0x85a2afc0090816 0x243ac4217860a 0x1e84237855e8d53 0x18a418280090e8a) (w 0x157c2e388fa8abf 0x6ac466455f8c52 0x241c30646cb93de 0x1b3c2a58b608d9f)))) (q (q (q (w 0x1b2c3a080090f52 0x1e822afc55f0bbe 0x1d0418287450872 0x18a42af82170d52) (w 0x1b2c43042178012 0x1c3221cc6290592 0x1b922afc6290832 0x1d6c3a387ad0206)) (q (w 0x12545f741038abe 0x2aec2afc39706ea 0x1b940628b6102e6 0x1d143ac846f0f42) (w 0x85c21c81030f3a 0x2c245264103824e 0x1064598899f092a 0x1e34093878f0bba))) (q (q (w 0x40e5ef82170206 0x1e3a10bc3b50b55 0x40e081843987ce 0x1d5a354c4990995) (w 0x26643a187930dca 0x2af2365cbdf08de 0x1b2c06281730abe 0x49c314846f16c2)) (q (w 0x1c2c5b041038206 0x1344238850e824f 0x157e55c874288e3 0xa2a081c1270205) (w 0x9cc18288e50616 0x11bc08182d10c52 0x49e2ea8ac28207 0x1322139c3ab06e9)))))))))) (q (q (q (q (q (q (w 0x1074145c46f0932 0x123c28542d18c52 0xc2e2d8840e860b 0x25ca285c11902a1) (w 0x118425246cb890a 0x16141ae8a7a894b 0x4ec00881368d9f 0x1b760e28adc8023)) (q (w 0x1ba650089dd0d15 0x180c30285df0c65 0x2e7402a8b208e07 0x1c2e17e8c468e0f) (w 0x2502386c44306d9 0x4f41fe8039002a 0xf427e4015826e 0x1d16558813b0076))) (q (q (w 0x1d562fa89dd166d 0x3de2e880f713ed 0x1d6614a81250185 0x1d6e24384890d11) (w 0x1db43eac3e70ed5 0x1f961f3877e8fc7 0x152634886f50a91 0xcaa404c2f90541)) (q (w 0x152c444481185f2 0x1a261c186889027 0x49a370c6e10915 0x9841f24127892e) (w 0x20ee2ab84f087cb 0xbfc30285571575 0x34c332484188ee 0x3ec15c46658196)))) (q (q (q (w 0x22261d5836490c3 0x23f2449c4430be1 0xe2c2644899892e 0x22de22c84c89143) (w 0x113a07bc46901ed 0x113e36b80d107da 0x2112461ca4502e5 0x105a422c41d0232)) (q (w 0x33c32148e58956 0x2140b540c98192 0x23ee20f8b6291e7 0xdd247ec48f00a5) (w 0x13441ae85c50876 0x6b416489b2920f 0xc7e538828d063e 0x1712493c2ef1501))) (q (q (w 0x2dc44b949518bca 0x260622487d292eb 0x101a0d9c35d0365 0xec405344e589ca) (w 0x98428c43b1815e 0x266613088108a33 0x1f0a09ac1230269 0x29dc20a84310766)) (q (w 0xee420843b38bb2 0x11841ba499f876a 0xd7446949a188e6 0x9042ba48d38bb2) (w 0x304227ec4fd09f2 0x134437e457588ca 0x27be17a8248937f 0x12fc25d839f0799))))) (q (q (q (q (w 0x27de2478412879b 0x101250cc4a30f85 0xcdc5364a4588c2 0x23ee07588fa948f) (w 0x27aa36cc4990db1 0x142425f49eb8c3e 0x44c20a4a4b8892 0x10fc40c840494db)) (q (w 0xd045134a7187e6 0x29ee4448410944f 0x29da540c56b181d 0xedc0274135826a) (w 0xede1b189fc809f 0x27f623683890995 0x2ab2131c263164d 0x5640b54a8f85de))) (q (q (w 0x2a7e14b80c29537 0x2f420984370b89 0x2fc2e240bd8172 0x101420384330766) (w 0x13442ec85cd017a 0x2fe2ec81b2817b 0x1f0c0d9c54d1779 0x10ce28f89c08767)) (q (w 0x10de09585dd082d 0x4f24e0c6211421 0x5e02f80a5002e 0x2722052c4970901) (w 0x30a461244818baa 0xdd42318c4d0c06 0x129c24044639062 0x280c0be49c98afe)))) (q (q (q (w 0x2fe29380be9407 0x2502550c0690151 0xd8c50b40cf819e 0xa5409282c6942f) (w 0x3d40f542958bba 0x2ab602580a883d7 0x304a559c27d0d79 0x2440554ab988c2)) (q (w 0x162e2f2858a9577 0x2b0e2e683470811 0x28f23f3c6190fcd 0x93c2c64af98252) (w 0x13442948bfe9613 0xb41c9834a964f 0x1d5c074872c965f 0x287c48a8414966f))) (q (q (w 0x22a40668c7e922b 0x157e2af81389153 0x150e32086eb0a85 0xda622b836908a1) (w 0xbaa228c24f11c5 0x173c14684d10bb6 0x6ac07082b088af 0x173c14681d70436)) (q (w 0x153c58441d788ae 0x86c153861309d6 0x2e422882c70b8a 0xed422b85cf051a) (w 0x13440eb85070dfa 0x6ac15841d78bb6 0x86a375c5cf076b 0x115c0eb86eb08a2)))))) (q (q (q (w 0x292c41041d7851a 0x6ac53c86ea91c7 0x2d362e7828d09a2 0x11445a684570435) (w 0x279e2e789e688af 0x86c2e7828d05d5 0x176c268869513ce 0x1a560ed8b8285d7)) (q (w 0x1a545a6c8a50019 0x6b45a6469583b6 0x1a542834b4d801a 0x176c22b81d709a2) (w 0x237c30985c48d2b 0x2d340ed86fd08a2 0x75c2e7828d09a2 0xbac34a85db08ae))) (w 0x3af 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,16980287575),(5,1026939476591943827),(8,17593863946245),(10,27808430148951556166459412),(11,2951623180726640427013),(20,14765211781),(21,9335079445719279796372),(25,9445872508951670333652),(31,8412530502476195242009),(38,532369834232725859626782916743),(39,15436669071),(41,1108007568621101191),(50,653661659592031801468912713732),(61,33852062992223840661471248),(62,131956429430928),(63,117110136283270),(68,391835709717291015),(70,9298167940976408625307),(74,981896878684758151),(75,9076811516241478590662),(79,8302021206160155213958),(82,77078356133924276428005582),(84,936828446482432135),(89,3099161103420054618116),(93,2089014),(94,69823915677937673894011027),(95,1085494519158989007),(96,100067639189659),(100,1824004580007124998),(103,3136297815084678422534),(106,1918569482702643314692),(107,3099161102320341663748),(108,3099287204209620992004),(111,7969952807728494854278),(120,972894630453878937),(123,123709488275637),(127,34154552719551230071848964),(129,139103321989303),(131,5838921747),(136,100615582834820),(147,1148557009174143191),(153,7305671852795540676743),(154,1040453574210543748),(175,1126021967399051411),(176,1126021967399051451),(186,436884902009708561),(201,468429892288323589),(202,454899300049461268),(217,9003096602489420095684),(220,31131979875570177766735876),(223,3837386660635610390535),(227,17531416839961858464342022),(229,5963285945831363350983996258435077),(235,1044962122512392373),(236,9076838540037728886919),(244,247720521641435143),(245,14295408774),(265,220455974060076),(267,77380144848943670346965168),(285,108312969494662),(287,3691372559),(291,76774980764688875527520398),(292,17531453724441157293981700),(294,9335065917328413073556),(300,68725651152941),(301,292766964148076561),(302,62126769537069),(305,4169432557562143907857),(308,1139534413736255540),(312,106115355779217),(313,119860794851527),(314,1085481871150817416),(318,1787959290313760772),(319,140753663172792),(324,1085494518219399313),(325,1153060607929024727),(330,968375087236694163),(332,1062946280693858449),(340,101167217803412),(345,8523224525002509566087),(351,14765695123),(360,1139534415212847257),(365,16107167847),(374,968391031027835033),(375,1108019663919866011),(383,1148557009576927452),(385,69825498570784),(386,9445872500154771898583),(388,17114341548),(389,1103503968993730758),(393,118209782145156),(396,17114259628),(399,73752924429536386444591237),(402,76774980764688875326193806),(413,14646962510098753290244),(414,14295408692),(415,33853944789819434383802372),(426,468430991934283783),(428,252566971723193293342576549927),(429,9408979023553701355727),(436,1567320846489067604),(438,224306412503116),(445,1013430876934627473),(450,68725651415117),(462,468430992605569056),(465,14967038078),(467,38387453479846891496267846),(468,90716957900901),(470,1153045214430691535),(472,932341889620869256),(473,604187585475324561788092661965),(474,9003042531802678141076),(475,1040450275608289415),(477,609136323133350497794323972231),(486,101553901355201108105232400),(497,1071984270166769830),(498,4612194985665198825513),(504,1751949738842423314),(507,1819489987142729748),(508,1004420927289540672),(509,120960574849205),(518,4685909891719534927897),(534,1085469776657350801),(537,631423777459952433327488295118),(538,982941922646356913473246666773),(539,122060220711095),(540,1753173),(551,1002760449472315026431040233493),(554,609138438975003871658447847592),(559,1139532216055480524),(561,9445872508951066165422),(568,609138438938101360918879723692),(574,1842001386330562566),(576,9408979020804720935127),(582,33853944789827131569438764),(594,17114554581),(602,139104395952321),(603,1148557009375387829),(610,77380144799411771899838671),(617,9224480056518964445362),(624,486445941138726917),(626,9003060565444989853844),(627,125906363785381),(630,1062977070777794724),(633,3691372585),(638,311994743660251719870328553516),(639,292763115857379348),(644,68725181653069),(645,972895729361297544),(646,126459138875433),(650,463926291654434857),(652,4169428067156857503780),(655,74357424408491479600316615),(667,508963939276136516),(668,9335156015163040694444),(672,33854018585804027250196524),(673,37480832969673354212917292),(675,8523620431),(676,37480722248663321169739820),(685,73752924623204367514050724),(687,6198790635076284760084),(697,13503521126143398363185),(698,9445818456959042101453),(705,77380587638373577205080233),(709,633902378211994207992644591822),(713,69826572558417),(715,8523227183),(723,77380661380308926557970608),(733,1837521980522930254),(759,596753900130835802982527934599),(763,1085481321462112396),(764,1153060607929049172),(766,1148557009375502556),(769,140754468831452),(771,46733271146521),(795,213856219611140),(796,9335137965575863828625),(797,216055242866692),(798,218254266122244),(799,131956697178221),(800,213858904293420),(801,222652312633348),(802,3318039),(803,224851335888900),(804,815236205016940691),(805,885524789128048197636),(806,3252489),(807,3318025),(808,3350793),(809,37480832969669508069965873),(810,563003286044188704),(811,68723839295520),(812,3350799),(813,140204712927445),(814,144128933514870791),(815,1819489987478298665),(816,1157494381789184064),(818,25995041315934176054255622),(819,140754468831411),(820,3350807),(822,508960089911697440),(823,68726725288021),(826,3350817),(828,3252517),(829,30225543832836829366861830),(831,3252519),(832,3285287),(834,3350823),(835,216057927548972),(836,4021822604766240997454),(837,217707194990636),(838,216060075294796),(839,222105241501740),(840,224854020571180),(843,1148557009375109293),(844,117110941868213),(846,1499308),(850,9335151509363248971948),(851,9445872500153026805941),(852,1153045214430683344),(853,37783101318059662709923844),(854,69825498685473),(855,6912663599),(856,1837515932202229766),(857,1108012516826079367),(858,3318087),(859,9003038047446852862084),(860,220458121805900),(861,222657145061452),(862,217709342736460),(863,1824007332880351250),(864,1801489334743498770),(865,1837518131762462738),(866,57181517045767),(867,1153060609002873019),(869,69826572460111),(870,3318097),(871,9408884439714182652111),(872,633902378211985201893505482950),(873,1824027674583752780),(874,3252585),(875,3318109),(876,8302007728900135895174),(878,463918594066161671),(879,3318111),(880,3542202753600629358668),(881,9445872508950864920789),(882,55528894308372),(884,14610384306913283522592),(885,1031423832416952468),(886,55529364168745),(887,1783495277937418316),(888,8560329690577946796126),(891,15301681193),(892,201766424133708),(897,76473561182726933536538816),(898,62126769307665),(899,1148550411634647175),(901,68723033874473),(902,15053106167432971141196),(914,833201119059836952),(915,9445872493553204494360),(926,35737282355232),(927,1736791),(928,1139537711398584407),(930,3837386693620690788359),(932,140754468642868),(933,1098999269652856965),(935,140202497704081),(937,1819516376227160096),(938,37782326469233576784699438),(940,968374535534575763),(941,38386936975519726260879436),(942,9445872499604612448308),(944,53330676514841),(946,120960574431365),(993,1031444175731146949),(1002,116560447070262),(1003,382835107532316694),(1004,101167217877125),(1005,95118830026900),(1006,1148544913069760719),(1007,1071984270166614182),(1008,8523751527),(1009,117661972742198),(1010,117660629770304),(1011,1148557009375371469),(1012,1144019870482284691),(1013,1148539965267435670),(1014,140202229817497),(1015,10268893316),(1016,12953534636),(1017,1581228),(1018,1148557009576755393),(1019,1013430876733087897),(1020,4649007398023202455628),(1021,1153061709319930076),(1022,1148557007965921461),(1023,7969880749584701096069),(1024,17114284204),(1025,119307280056404),(1026,119307280056406),(1027,140200617967670),(1028,68723839246356),(1029,135255031472281),(1030,9445881522749270032589),(1031,135802035544212),(1032,68723839246384),(1033,1139543212379906212),(1034,626473226744648405331644784657),(1035,117108257234996),(1036,84122639433780),(1037,1153060609002873052),(1038,1368119),(1039,139104663273524),(1040,3320765255823988736044),(1041,139100570427539),(1042,1098995419416273043),(1043,1153060609606779061),(1044,117108257235078),(1045,47832447131655),(1046,12483698853),(1047,1153060609002799309),(1048,140754468872397),(1049,1080989265095893016),(1050,14967038156),(1051,97866602414227),(1052,100615381483667),(1053,76473561133181838802059428),(1054,1098979476430561428),(1055,1098995419416289461),(1056,9408979025752925773972),(1057,140754468700269),(1058,123709488152729),(1059,1139534415481462938),(1060,77380587521269540660576461),(1061,1148557009979449525),(1062,7932928714643804045462),(1063,139100503318681),(1064,127007486173270),(1065,84122639843460),(1066,10268876934),(1067,972878684850552965),(1068,9076897086833690108082),(1069,33854018585810625662386222),(1070,9445881522749001547998),(1071,4612194982366664065072),(1072,1237047),(1073,16106987561),(1074,16980336855),(1075,9335097462319832735908),(1076,3837377660034230853670),(1077,4169419059958408093734),(1078,1139511873076895877),(1079,9335160520960953245874),(1080,563003285440167968),(1081,633898146676441616215547707565),(1082,9445818464106941382829),(1083,77078319244940828349309135),(1084,140204578291884),(1085,68727060570157),(1086,508960090515308561),(1087,15905824860),(1088,436871705521209361),(1089,563003285440045109),(1090,201764276387884),(1091,8892402627796626964589),(1092,126457864577158),(1093,68725651382341),(1094,81919790981188),(1095,1098979476430561444),(1096,626472017265908397637549473942),(1097,68726725288027),(1098,46732801245209),(1099,127004800630824),(1100,9408947486809692741782),(1101,9445746396616359346380),(1102,79172421296209),(1103,463918594066292761),(1104,9445746397715736699085),(1105,13826097307),(1106,8560320698775009263749),(1107,68727060865116),(1108,29139205824517),(1109,1108004270018576479),(1110,83569393803297),(1111,936845491127328910),(1112,8892267487367984693388),(1113,1031445275444158597),(1114,14295687315),(1115,9445746397715938083029),(1116,7674534665130284777605),(1117,828746454008922135),(1118,139102651064473),(1119,14765744276),(1120,68727060471853),(1121,1135039063399301268),(1122,8302025743849005637831),(1123,9445818464106941358256),(1124,15301746793),(1125,936845491261546632),(1126,12953510060),(1127,120957890101393),(1128,77077544414117043620905126),(1129,1040455223477985487),(1130,9076811514592278274246),(1131,972895730301067411),(1132,79167588868105),(1133,563003284902903825),(1134,74356280539203979342659716),(1135,1144046262788087982),(1136,2576175538225075449395465706487852),(1137,2535541388028047405901083754987552),(1138,1148553159339720854),(1139,9445818456959444779215),(1140,1153045214162247888),(1141,9445818456959042117839),(1142,1153045214363582679),(1143,563012082606809141),(1144,436895898266763281),(1145,95118091780241),(1146,101167217803417),(1147,12953460881),(1148,140750441873553),(1149,123709353918617),(1150,9076811514592278274183),(1151,101167217582213),(1152,120957957406868),(1153,15435898921),(1154,1153060609606951141),(1155,4990076947061397849781851829715099),(1156,9076843046387410083975),(1157,9076870068535266394247),(1158,1826943),(1159,124806919266468),(1160,1153060607929024717),(1161,16107503721),(1162,9076834030941080043657),(1163,9076622342514455814294),(1164,77380144857964064949264560),(1165,76473819184913246393303190),(1166,1148541614534877334),(1167,120957353230469),(1168,131951059410985),(1169,1139534415213011092),(1170,1153045214430691423),(1171,609140252142291278483858571411),(1172,2089132),(1173,9261364533069014925476),(1174,17114185900),(1175,1080989269122424916),(1176,4169432557562009690129),(1177,1958015),(1178,9076838540037124833407),(1179,1130530513351917695),(1180,792729751416569992),(1181,96216999362696),(1182,1098979476296319109),(1183,15302197353),(1184,382848854380298244),(1185,139104395894977),(1186,495453140528062505),(1187,4685981958661636284457),(1188,8523620443),(1189,1837530776884428881),(1190,77380661420846272550281435),(1191,99515802632324),(1192,9408947497255791452338),(1193,30238784561173),(1194,1108007568552812567),(1195,1787959291186192388),(1196,119860458823823),(1197,3173083187703512612868),(1198,120960776315028),(1199,508942496047636512),(1200,6789090952341408063623),(1201,139105000063189),(1202,468430990793433129),(1203,9297978721614351212598),(1204,968371786755506323),(1205,14429888659),(1206,562985690770808864),(1207,7933036799935214919816),(1208,7969682573058819367045),(1209,69826572435535),(1210,572019282062991408),(1211,120960037585041),(1212,15089819488501457166344),(1213,117110337872050),(1214,792713258406576263),(1215,468430990457823264),(1216,9372080965826292457557),(1217,9335178533160573640852),(1218,3691192339),(1219,117660696887350),(1220,53330676416537),(1221,572010485097603104),(1222,1098984424232886436),(1223,74357203047562045128114326),(1224,1067415241476603984),(1225,2089024),(1226,1032256),(1227,792728651904958600),(1228,563012080190791721),(1229,1581110),(1230,524342),(1231,1076479072627450006),(1232,14832804046),(1233,1581182),(1234,4685981960860727042128),(1235,972895730905170070),(1236,292764215503224854),(1237,1098995419214921892),(1238,1148557008704381135),(1239,1499262),(1240,382828510462550021),(1241,73751559361460586662789268),(1242,130307430326404),(1243,761188611106349190),(1244,255033179546521786634096230404),(1245,4575283472122811891761),(1246,1032246),(1247,8560329707622524969126),(1248,9408965510005369061569),(1249,454914145603756037),(1250,68726725025845),(1251,3099287203109908037636),(1252,1148557009375387855),(1253,30528771529027799841030148),(1254,1013431426489106636),(1255,123709890928846),(1256,33853944789819433645621292),(1257,689131017068421252),(1258,508960090381033489),(1259,74357424381469331006079110),(1260,9445872497403442266260),(1261,567505785623003212),(1262,68725651284027),(1263,972878684850651271),(1264,936845491127328904),(1265,68726255427661),(1266,9335178535359664062637),(1267,8892375604550803300525),(1268,68725986992188),(1269,77077913376038260135559344),(1270,9003096605238333579428),(1271,2535452245765937192140834678652932),(1272,828746454143213701),(1273,12282159236),(1274,140204712829121),(1275,9076811514592278274198),(1276,1153060608667295957),(1277,2515249074903823188992562502352900),(1278,1153045214564819141),(1279,12147925126),(1280,563000535318634528),(1281,999896435129499790),(1282,9224480056519031562418),(1283,1098999269854716037),(1284,74356870835014338048475289),(1285,436884899660742676),(1286,127008694263961),(1287,73752924420527537653956742),(1288,9445881521099398504670),(1289,140202162692249),(1290,1085491219885859020),(1291,1040450275608019079),(1292,8449613206687674122437),(1293,140204712960193),(1294,1139534415280119956),(1295,1108004270019043478),(1296,4685909894469454929945),(1297,1098997070630068372),(1298,53330676359185),(1299,8449622214436684669076),(1300,8302007728900203028615),(1301,999917878962151559),(1302,562996687028002841),(1303,5152341178370962201361577613508743),(1304,463901001410486280),(1305,9335137996365948010660),(1306,1139543212782297220),(1307,8523620439),(1308,972894627769270408),(1309,508960090515251217),(1310,9076798001593768394887),(1311,972894627769155719),(1312,1130525566757953671),(1313,436871705521192977),(1314,1098998720098902164),(1315,887265758219247657),(1316,1099002018633785492),(1317,563003285440143392),(1318,9076798002144061046916),(1319,9445872508401713119253),(1320,4169459613797343305769),(1321,68723839246372),(1322,1085480221950484616),(1323,140204713058533),(1324,972895727280881800),(1325,74357424408491479600316550),(1326,990910129817165977),(1327,62128917061649),(1328,1108005919353659542),(1329,1080943082923106385),(1330,7969880750134456926341),(1331,999917878961954966),(1332,1139548161054703709),(1333,8449437548707872800916),(1334,9076770979995400216723),(1335,30829748465705265861550086),(1336,9002984002598029991988),(1337,68723839246368),(1338,140203907227793),(1339,1040453574210543766),(1340,73753035317191154599231637),(1341,69521425955105635625517190),(1342,88859885128351824077979654),(1343,572025879736623164),(1344,2576175538829833489089161882615852),(1345,5838921753),(1346,68725651185709),(1347,67707742059747067812823188),(1348,15089828488003660734473),(1349,8302034750497363517593),(1350,7231862348606625349765),(1351,76776087812561766127648923),(1352,12483657775),(1353,69826371133527),(1354,140750441619496),(1355,131957302001805),(1356,2292152472784079615701248995540996),(1357,12550570124),(1358,238713322386694149),(1359,842257802781163667),(1360,936832844864520327),(1361,436884902009765913),(1362,972895729361297556),(1363,56631627399206),(1364,121510263562405),(1365,125357547167876),(1366,936858133631959175),(1367,139104395829441),(1368,56631627014151),(1369,27203708975708465048772612),(1370,139104396026081),(1371,14765203603),(1372,120410818642060),(1373,936845489248239751),(1374,9445872508401713119380),(1375,6912663593),(1376,55528894136325),(1377,1031445275242299525),(1378,56628540153878),(1379,140754468692149),(1380,140754468577477),(1381,77379554490089514397761688),(1382,468430989786751023),(1383,391843405828882440),(1384,9408979022453182750898),(1385,139103322218702),(1386,1085487370991141009),(1387,47832447107091),(1388,13503584176538181550119),(1389,7969961814929628668051),(1390,47832447107097),(1391,8301994201055266668677),(1392,16107995241),(1393,1819489987142729760),(1394,125359091261492),(1395,1139548161054703841),(1396,1148541614467629206),(1397,1153054010859307213),(1398,1139534415213011140),(1399,1801492083522568210),(1400,68725651284013),(1401,292766964148019217),(1402,1252047979100176402),(1403,8191327264454321799303),(1404,1108007568553926791),(1405,38386900045993434027507756),(1406,123709689569425),(1407,30829305680793252013326340),(1408,1475820599486753849348),(1409,2080862),(1410,16980353230),(1411,99517815898244),(1412,139654084813006),(1413,9445746396616157954201),(1414,130306893258900),(1415,999917329071923353),(1416,7449534511),(1417,8523276335),(1418,38386715538020300285730860),(1419,572019282331631695),(1420,125906363785385),(1421,1783478785128718412),(1422,1031424932129742981),(1423,1067476821644869837),(1424,1148550411634647206),(1425,382835107062530056),(1426,37783101318059662709833774),(1427,1139537714687090857),(1428,68723436593172),(1429,28715419661567709145317420),(1430,116561924366485),(1431,14228693133),(1432,1139534415213011077),(1433,968375085223280776),(1434,1842007985816510510),(1435,9999646744),(1436,37782252628212986168188974),(1437,161082346160172),(1438,68726725238869),(1439,135802035544228),(1440,609136020532996763450292224148),(1441,84122438606985),(1442,2089231806845364739541193338298372),(1443,69825901371471),(1444,123709488275664),(1445,382819713698390024),(1447,68726725271643),(1449,68726724976693),(1450,1148557009375428821),(1451,563003284097769497),(1452,30238046232583),(1453,391843405828792327),(1454,30829748429675369062522886),(1455,1013431976379195575),(1456,139104060448961),(1458,120959500714117),(1459,240189082819664412155060797484),(1460,292766964819337257),(1461,4169432579004164341805),(1462,9335115478367811158180),(1463,391835709247488007),(1464,508963938873499696),(1465,62126769250321),(1466,468412297619251205),(1467,123710025187532),(1468,68725584339004),(1469,15101305038),(1470,184661330094096391),(1474,139102516609076),(1476,1098978926540300436),(1477,68726725025851),(1479,74357498236005667501957255),(1480,468400752277233669),(1481,7305658334849832984711),(1482,292763115857453076),(1484,76473561133181838197891236),(1485,7305658333200229924999),(1488,1085491219885859022),(1489,132506252427473),(1490,16980353120),(1491,68723436593188),(1492,29139809763333),(1493,46732801286149),(1494,139103053758670),(1495,869294244891926676),(1497,120960037789844),(1498,62126769381408),(1499,1010193228048634083570570797104),(1500,9482765964655509372982),(1501,9408979015306290380975),(1502,9003096605238333579460),(1503,4169450606598088564777),(1504,15089684372816524361732),(1505,10773389486384832880644),(1506,132506252222648),(1507,468400752277250055),(1508,106115288473640),(1511,30225543837340428994232326),(1512,1819489987679658030),(1513,9445800442560935329997),(1515,120957957210257),(1516,138544975421525),(1517,1148557008570163420),(1518,62126769430560),(1521,1842018978516606982),(1523,8523751471),(1524,572025879736623157),(1525,110621398472192530305261628),(1526,9445818456959444811983),(1527,9335137992517187502287),(1528,69823350931503),(1533,88255274563517779733061636),(1534,628947897750361596845895303334),(1536,74357830281905344559308966),(1537,12147933331),(1540,508966138500735024),(1543,37782363340203724858834988),(1546,88255274473445787185610756),(1549,120956547899525),(1550,8818584112559428124822),(1557,139104597410011),(1559,130303738986644),(1560,436900846203306001),(1561,292756517445337105),(1562,19647295310230786880356356),(1563,139104127590583),(1564,1139548160047939767),(1567,1153060607593390253),(1568,9445872497405053059246),(1570,1153060608197533870),(1572,1040453574143295638),(1573,74357719601440902302277839),(1576,1139544861982875868),(1577,9445746397716005118097),(1578,116562259910788),(1581,15435898981),(1582,15436906601),(1583,140754468757724),(1584,16108011625),(1588,1153060609204125915),(1590,139103053717710),(1591,140754468831445),(1595,508960088569225241),(1598,1499200),(1599,29138400387077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbae2ed8363171d 0x1e5a228c2a70eb1 0x20ea22bc1d70a4e 0x173c0d68375068a) (w 0x2dc41f486e08d2b 0x1e6c130860f1312 0xddc39687430ef6 0xdd416482cd15a2)) (q (w 0x21bc34a800d052a 0x173c14684d10bb6 0x75c28185290a22 0x115c205835d06c6) (w 0x17ac1da83188593 0x38432485c502ba 0xa3426885db024a 0x3cc15846498b9e))) (q (q (w 0x192437ec00d035a 0xdc41b185cf051a 0xd1427842c98592 0x23721a2c5cf035a) (w 0xa342ed8295127a 0xdc60eb85030b9e 0x6b427880310561 0x19262e7828d09a2)) (q (w 0xd2c483845109e1 0x13442ed8649001a 0xdc41b185cf051a 0x27fc15842c98592) (w 0x173c14682c909c6 0x32164c36303ae 0xb243c64371852a 0x5f2164c78d0872)))) (q (q (q (w 0x1e32228c15b0926 0x139c4d546498872 0xb2616485cf051a 0x176c10d824f08e1) (w 0x249c1da824f8592 0x176c2e780e5051a 0x156a1dac12109a2 0x1632238c5cf0356)) (q (w 0x76c28784e78632 0xb240eb85270bb6 0x11c4127821906de 0xa3450784d10682) (w 0x139a2adc3b50b9e 0x76c287824f0432 0x176c2ad80f9001a 0xed416481d70a4e))) (q (q (w 0x13441a0847106de 0x139e18c8b088433 0x173c46681ab1319 0xdd44a88b088ab7) (w 0x20ee306879a8b1b 0x20ea466c0090f1d 0x173c146858d0b0a 0x143c2b282190a4e)) (q (w 0xb2426885db03b6 0x46c159421983ae 0x3e458e831e8237 0xed42e78219001a) (w 0xace09682b28433 0xbbc21d8ae90bd5 0x235c3ac85c5084e 0xb3408d800c85df))))) (q (q (q (q (w 0x143a08dc28d163a 0x1640da83bb09ce 0x6ac0fa81ef001a 0x13442ed818b035a) (w 0xb240eb85270a22 0x4ac2e7828d0562 0x7be1f3878f04c2 0xbbe0928b8905dd)) (q (w 0x13442ed878f03de 0x86416485cf051a 0xbba0f7c3e708ae 0x173c14684d10bb6) (w 0x1d42177c2190592 0x3418c81db126a 0x176c15881ad0356 0xb242e7828d09a2))) (q (q (w 0xf9c294874705de 0x8643c681ef03ae 0x159430689ae83df 0x3cc00681db0a1e) (w 0x46a177c5db01c2 0x1344177411b81ba 0x1e3a0f7c1ef0592 0xbbe3c683e70256)) (q (w 0x7be0f7855b0ef5 0x46e166811b1079 0x46a177c21905dd 0x2b24238411b8b9e) (w 0x130424a824f06ea 0x171420b84270bc6 0x46c324886f11ae 0x7bc164821905de)))) (q (q (q (w 0x176c268828d0b9e 0x76c584850e849f 0xb244378695001a 0x173c0f781d70a4e) (w 0x93c2ed84d1051a 0x173c0d58b9883af 0x192424a8416863f 0x176c164821905de)) (q (w 0x76c37e43b583ae 0xed4213899f0a1e 0xbbc08d864903ae 0xa342e782c90432) (w 0x75e12785db09a2 0x340ed86150a1d 0x192443784a70d2a 0x173c0f782c90432))) (q (q (w 0x93c2ed84d1051a 0x212c213424f83ae 0x75c2ef824f0822 0x7bc177811b0c92) (w 0x13a208dc2c90432 0x1e320ebc5cd0f86 0x10a442d41ef81a2 0x183411e8595074a)) (q (w 0x27141c1832b0c1e 0x20b210cc2f90bea 0x18a4353423d8526 0x2ef45548812849f) (w 0xe0c37c42938a96 0x10a42fa85f317d6 0x183430783a50bea 0x45608a89608593)))))) (q (q (q (q (q (w 0x173c0d68b070559 0x173450242ef8552 0xeee098832c876b 0x2f6a214c5d51131) (w 0x33c1fe443b88de 0x15cc2cb8884819f 0xcac11185f288af 0x1744412447185f6)) (q (w 0x139e24c8b5e8983 0x31022adc41f1471 0x177c420458d88ee 0x17ae06382a28bc7) (w 0x2d022afc12f0abd 0xc43ff4615943e 0x1a9e28987448063 0x1be622e84930995))) (q (q (w 0x16a4283824508a9 0x187c2f2894c88ab 0x1d1617d8af28dfb 0x16fc43c82450a0d) (w 0x46c3ab42458ba6 0x1d5a3a3c7690237 0x89c14f42d985b2 0x24fa3a8c2fd0be6)) (q (w 0x5ca3accae1050a 0x1f943be47ff88de 0x209608e800c8fcb 0x241241dc0ed175d) (w 0x171c313854b1256 0x175424b80529083 0x216e31289f89097 0xeb426383d10c5d)))) (q (q (q (w 0x38e071840490df 0x6b40d28c5508a9 0x2ef44f684d10bb2 0x23a222ac5cf0a4e) (w 0x1b6243cc4991142 0x211420e81510096 0x243d146d98232 0x15242cd488587ce)) (q (w 0x166e21786e08a93 0x344ff80810ffd 0x22143d7489992d6 0xe841cf860a910b) (w 0x1960c180648743 0x1332450c493116d 0xc2a45bc4c90716 0x117421e430b8a3e))) (q (q (w 0xe45ac443d82b6 0x1fde22c87f68a3f 0x2472426c28d1099 0x30d246bc41d0226) (w 0x9842b949079152 0x40413e8aff0df6 0x341b184168df7 0x151c23d86fb001e)) (q (w 0x25ac15b860f0c1a 0x3ec3e585d9130a 0xae408089070ec6 0x165c4c287610f66) (w 0x1bee5418183065e 0x24dc3b1c85106e9 0x12fc21f86010bc2 0x19b44a58633103e))))) (q (q (q (q (w 0x1c041bb85730b1e 0x72433e86850d1a 0xadc3068547036a 0x182419384af0df6) (w 0x40448389491506 0x261419785970572 0x207e27a81830ec2 0x2084592844b0be1)) (q (w 0x1834179854708ae 0x165c27a881f08af 0x60c19782211292 0x165c22b481f8ec2) (w 0x1c7222bc2211292 0xdd4132835f0266 0x1a3438083770ae6 0x3c33e8685001a))) (q (q (w 0x151c0da8aff0392 0x1bec43282b70c1a 0x1d7c3a6896b08ae 0x3ec4a48a830f5e) (w 0x165c15c8101120e 0x60c3b08985065e 0x11d41fd4133903e 0xdb43348af488af)) (q (w 0x4f2342c3e907d6 0x25b2346c1371512 0xe5c2b146fb84ae 0xd9446a42338466) (w 0x1c062558616872f 0x252a3a6c18310e1 0x100a3afc5351126 0xa0421644038686)))) (q (q (q (w 0x207e2d98616885b 0x21c61b7837308f1 0x22c246ac5cd13d9 0x3145eb48b1810a) (w 0x2476484800c920f 0x25c2493c5c713c9 0x16dc302493581ce 0x112c1c284b88b6f)) (q (w 0xc8c2558462870b 0x162a231c6191392 0x126c473458b86e6 0x126e24d8bec926f) (w 0x222a49fc5c90811 0x116450a437f86fe 0x19627080649117 0x13863f981ab0551))) (q (q (w 0x23424a6c0fd1371 0x149c4f348d186c6 0x1894424495189a2 0x53403a82dc9093) (w 0x118445f49618296 0xf6c2a8839888c3 0x119623284028733 0x162a2a8c11d142d)) (q (w 0xa740f6458b8942 0x10f6249843c83db 0x15c40e18acd0485 0x22a413e41c3847e) (w 0x90e17a85f4847f 0xcfa45fc4690991 0x136419f496d8702 0xa8c2f883fd003e))))))) (q (q (q (q (q (q (w 0x158e1ca8562867f 0x25c63da83e70f51 0x1e4a34cc6990ead 0x1734204498d8dca) (w 0x17cc11382a4933f 0x6a441d422785fa 0x20ee22588e0854b 0x1f6e3ed8c2f09d5)) (q (w 0x2b8a470c2f10c0d 0xafc00649ab8e7a 0x1d4a4f2c7651373 0x64426e49ed8da6) (w 0x133e1ec84ce89bb 0x1a424fcc129142d 0x12a420b4a0585f6 0xfc3ab4a0f86ba))) (q (q (w 0x1e643a0878e807f 0x28564d08a068e83 0xf8e2bd835d07c5 0x5aa51cc5091041) (w 0x394158408d811a 0x24d44e9416b8522 0x285435b49358296 0xdd44d0840293a7)) (q (w 0x28562398bb28807 0x1992544c4ab0269 0xadc15186658082 0x199415b4aa98572) (w 0x3ec62446658572 0xbe45b44ac98572 0x20964128a76959b 0x29da4f7c2fd13dd)))) (q (q (q (w 0x269a412c8250226 0x34c4f749a78232 0x23cc49640cb8196 0x3840ab88f38646) (w 0x5b404083e093df 0x129c42e4ad19146 0x15ac592485d8b0a 0xcee5f1833a95c7)) (q (w 0x2d72579c1e91362 0x31b43fa4b0785e2 0x2d7411b8bfc9613 0x1a2a5a0c4f5036a) (w 0x2d3638582a1086a 0x38a5a8c4990f59 0x6f428c40e388d2 0x58625181608a33))) (q (q (w 0x14e630185390c01 0x16aa200c7c30801 0x106c0a64b5f90fe 0x24f43ab4b6381d6) (w 0x2dfe2d98408927b 0x22225c0c4d907f9 0x21445780a70096 0x2ae41ba404f809e)) (q (w 0x268404084090686 0x3de07b87569113 0x1d5a424c3d71091 0x128421940e981d2) (w 0xa443ab443386e6 0x2ae622184ba8523 0xeca2d9c5b31255 0x165c2cf43b38b9a))))) (q (q (q (q (w 0xb5c3ab492b8ada 0x2e0e575837485af 0x2e1e4ff8091115d 0x1d5a437c46910dd) (w 0x6a43ab40f181e2 0x6760ce87568353 0x1d5a155c2ab0ead 0x1f643ab42af855e)) (q (w 0xab615687568fb3 0x1d5a158c2b10ead 0x3cc3ab42a98552 0x386070875681e7) (w 0x1d5a06ec0dd0ead 0x3b43ab40e581ca 0x3e607c875681db 0x1d5a153c2a70ead))) (q (q (w 0x17443ab45cb8b96 0x173e2e787568ba3 0x1d5a16ac2d50ead 0xb2c3ab41a38346) (w 0xb3616687568597 0x1d5a146c28d0ead 0x6943ab428f851e 0x6ae0d58756834b)) (q (w 0xb920d6c1ad0ead 0xa6c17042e58536 0xb7e14d82de85c3 0x6ba16ec29b05b9) (w 0x209c3ab41af8536 0x223e4478756904f 0x1d5a41ec83d0ead 0xa6c060486d90da)))) (q (q (q (w 0x23fe47f87568183 0x1d5a176c2ed0ead 0x25ac3ab490f921e 0x1a5e34b875692d7) (w 0x1d5a25bc4b70ead 0x26cc3ab43fb87f6 0x2e00587569367 0x1d5a3fec7fd0ead)) (q (w 0x25ec3ab49d993b2 0x25be4b7875692f7 0x1d5a535ca6b0ead 0x2b1c3ab4a5d94ba) (w 0x2b6e56d8756958f 0x1d5a03fc07f0ead 0x245c3ab4b3f967e 0x2c7658e8756922f))) (q (q (w 0x1d5a48dc91b0ead 0x27fc3ab484f909e 0x2e26601875693ff 0x1d5a58ccb190ead) (w 0x203c3ab424d849a 0x23d647a8756901f 0x1d5a4a7c94f0ead 0x208c3ab402b8056)) (q (w 0x2e365d787569047 0x1d5a260c4c10ead 0xd143ab424f849e 0x1a5634a8756868b) (w 0x1d5a4f3c9e70ead 0xbbc3ab46eb8dd6 0xc7e18f875685df 0x1d5a3fbc7f70ead)))))) (q (q (q (q (q (w 0x21343ab445588aa 0x115e22b8756909b 0x1d5a44cc8990ead 0x13843ab483f907e) (w 0x258614d896089c3 0x1d5a0b5c16b0ead 0xa6c3a042a5854a 0x1d064a887568537)) (q (w 0x1d5a4a8c9ef0ead 0x4c44a4757970e 0x2e1e20e843293df 0x1b825bec10116f9) (w 0x1b86306860f074a 0x4e2498c9310311 0x2dd43554b8f84fa 0x16bc1c484ec8d57))) (q (q (w 0x3345d445af8a9a 0x18a4488889a972f 0x179c14785c49137 0x14d41d482a88b8b) (w 0x244660788a68753 0xac2467c8cf1259 0x17342004b99851e 0x107c52444018832)) (q (w 0x287405c8a4c973b 0x10a424b85d51662 0xbcc50240b98832 0x14f459d8bc28853) (w 0x128430b453d8a6a 0xac2250c5d50bca 0x21041c785c1165a 0x173c313881b120a)))) (q (q (q (w 0x2cc451a8aec9083 0x139c3bb485b90b6 0x24163d387bd0f66 0x1f0a502c1030ed1) (w 0x10645768a1f13ee 0x16c42de82ae943b 0xff41bf833e946b 0x2d0a526c449067f)) (q (w 0x2cb60a6815101b6 0x1a161fe83810d09 0x99c04783c7002d 0x23e23a8ae4802f) (w 0x19ec5e782f716b9 0x15161c185448cf7 0x7d259dc3031041 0x189c13f405d80ba))) (q (q (w 0x249621f892484ff 0x20da5a1c0e90559 0x3a40a94b9f8522 0x3421089de9753) (w 0x277e55f85408843 0x2e9c5a981910a89 0x11a43de420f841e 0x60438b454585f2)) (q (w 0x153c0d584ec974f 0x12f446d8b1a975f 0x22423e4b1b8c7a 0x20ec510447d8d1a) (w 0x20ee1d983748d1b 0x32185c5b10615 0x2042fb4a219542 0x10a412d4bb194ea))))) (q (q (q (q (w 0x88c32b8b3a84b7 0x2fc4198844b0886 0xbe42fa89c50306 0x2ae623f8ab88447) (w 0x174441fc2cd107d 0x2ece23989769677 0x71a4d2c5331349 0x179421e4045808a)) (q (w 0x2040798172838f 0x87e10f829e9787 0x2f2e275818b1129 0x19925e6c11d0291) (w 0x15c4306466581a2 0x2f3e08082b88ae3 0xae20e0c1c1056d 0x2325eac2b70082))) (q (q (w 0x52046cb2f071e 0xac200ac3fd06f2 0x34c5604379911a 0xe3e312860281a7) (w 0xeb2417c46b105d 0x314a1d6c62908ce 0x1064466488d893a 0x19221d6c3ad17b7)) (q (w 0x2f7e39683ad05a2 0x31122c1c5830bfd 0xb82188c6290622 0x18a413f854b0b06) (w 0x15ec48c45838b8e 0x144462e8ae10eb2 0x272c1fa84da8bff 0x4042998793032e)))) (q (q (q (w 0xe6c15c8b610622 0xeb43c680d10546 0x2c9c3f9431197be 0x17fc2c18c611226) (w 0x2f7c09783110c52 0x17e41ba4311856a 0x12d422d8374875b 0x1fca1facaaf0622)) (q (w 0x18a42fc8375187e 0x160e23383f30622 0x105c053804b136d 0x9c454b817702f2) (w 0xb840b1c16302ca 0x16c4265833507c2 0x14e43008559045a 0x123c42385e10c06))) (q (q (w 0x18a415a837508b6 0x132a0b2c3f50622 0x180c2ab838d16a2 0x102c314816508d6) (w 0x11ac5e9860282cb 0x16c40b183e082ef 0x211c63486030996 0x12640bb837508b6)) (q (w 0x135437287430c52 0xfd418880d102ca 0x12640bb41638e5a 0xc443148163075a) (w 0x58e2c1878d0872 0x107c30085e11135 0x2b4c3c686290b92 0xc440b182d10872)))))))) (q (q (q (q (q (q (q (w 0x58c16b824e82c7 0x93e1d78c4a82cb 0x209c2f08bdb1135 0x1e340b1862908ce) (w 0x9a60b1826884e3 0x105a168c55706e9 0x12640bb84cb04e6 0xac062855f01f6)) (q (w 0x2434265402b8e5a 0x17842dc802b15fa 0x1ff43cd8629104e 0xf4c49085a08057) (w 0x1e5c24a84cb077e 0x152c2ab83751226 0x180c2f085330056 0x9a43a1846f104e))) (q (q (w 0x10e40b281630c52 0x2f545ae402b84e2 0x5965ea8afe82c7 0x5062078141082d) (w 0x5de54e86431355 0xe9a134c0f51111 0x9c61d0856f0912 0x101a188c6330e4d)) (q (w 0x3dc39943a18046 0xeb658c8742874f 0x25a2207c43f16bd 0x40431b445b82ae) (w 0x19dc15c846b81fa 0x259c3b5453997f6 0x23604681728abf 0x1db22c1c1bf02ed)))) (q (q (q (w 0x19a2fcc02b0206 0xcba2ffc10d0006 0xdb419684290b2e 0x18a60c288db1572) (w 0x32106c20d0e85 0x170c156463792d6 0x6943a145b58b6a 0xb5c0748aa4834b)) (q (w 0x18dc16b88fe8e4f 0x11ec40784168c6f 0x12c3cd82d70c1e 0x1c9c0a1813f0c6e) (w 0xaba09fc78f062a 0x298a0a1c0dd0522 0x3a45994637913a 0x1e3c16b813f0e4f))) (q (q (w 0x1d6608f8916827f 0x9d453a89e11259 0x108620584208ffb 0x3c43cd8a371005) (w 0xb5c09f842107e6 0x13040878a868843 0xb5c09f840b0842 0x43c15287f2821f)) (q (w 0x2e340ce87f2821f 0x1e941d487a0854b 0x4fc126879907ce 0x4fe16b82a51226) (w 0x1382078c41f01e1 0x43c078813f05ae 0xc5408740f1862a 0x3a416b80f1178a))))) (q (q (q (q (w 0x1b6036874281e3 0x43e23683d71615 0x1d0a09fc0eb1739 0x16fc4e042098412) (w 0xdd2126c4a70d9e 0x1fc15842a594aa 0x177c2ea870085af 0x3f40808b008753)) (q (w 0xcb2210c137027a 0x1502253c73d166a 0x1c0630684e1874a 0x2f54059c01b0165) (w 0x113437048898572 0x27fc0b9489b888a 0xdd41c48034913b 0xd60d488b900de))) (q (q (w 0x6a638b83e70e29 0x12416385b10559 0x9447a4389851a 0x45c16680ed0292) (w 0xe2441c800c9173 0x45c16680e90292 0xa344bd43899172 0x20b457e87569173)) (q (w 0x6a434e8317167e 0x22e4407872d02fe 0xe242dc85dd087a 0x1d5e3ec869c862f) (w 0x2e2400680490151 0x27cc163869d010a 0x1142054c28d0eae 0x21b400689f30122)))) (q (q (q (w 0x124c264862f1046 0xf741ba8b7b0846 0x6a405483d307b2 0xe24396817f062e) (w 0xa344bd83270642 0x1f6446e84368153 0x2a424c896b0d3a 0x1c62054c28d062e)) (q (w 0x1cca0d4c7090306 0x1eea18bc17f030a 0x1343dc82810fc2 0x60c3df800d0566) (w 0x1a743ec80850e5a 0x6a4190828d12d6 0x1361c480a9062e 0xa344bd83e70f3d))) (q (q (w 0x13439681830f56 0x1cb2026c0a90712 0x154c1c740a98712 0xd7c1de41a988de) (w 0x27fc1df8565013a 0x2c345df859d06ea 0x219413085330aba 0x141c08d8530862f)) (q (w 0xb1416587e10f2a 0x2ab2160c5bf0582 0x1c8c57e8899010a 0x10dc46f82c110ca) (w 0x126410a80a902fe 0xb0602683210352 0x148c160831715cd 0x11bc2e582cb0e86)))))) (q (q (q (q (q (w 0x23a160c499009a 0x1922047c33d0dd6 0x1e5c146808f0582 0x5b2047c69d0352) (w 0x27c079869d010a 0x4ac22e815b001a 0x2dec5e1409f92d6 0x2bc2fb809100f2)) (q (w 0x2141ee82811162 0x5fc1c487130d3a 0x1e6054804d0596 0x3860ab80e102dd) (w 0x1a720b6c2c302f9 0xdd20d4c0991162 0xcf437c82c19766 0x23c3178469111a))) (q (q (w 0xb0e03c83270642 0x56c249809102d9 0xf645688375001a 0xcf445a888d0586) (w 0x13403c862f08d2 0xb0e1938321011e 0x2b2c0b68091013d 0x108a04fc15b0926)) (q (w 0xdd426783d90d52 0x1e5a04fcb7b013e 0x10fc3c98799114e 0x1a7411589b30b9e) (w 0x5b40b481670156 0x127404c888d07a6 0x18bc1658389013e 0xc9c04780790642)))) (q (q (q (w 0x5fc38982c3009a 0x164c2f8404d8152 0x1e61df84cb087e 0x1e42047c34f0731) (w 0x1360548183009a 0x14c0068b310f21 0x2a6312882e813f 0x1f8a055c5df1019)) (q (w 0x18120b3c76d0012 0x11d449f416d8b66 0x175408c88e48587 0xc5e078872c858b) (w 0x5820b5c5d102d5 0x12a451541618bd2 0xe262ea858a869f 0x20e21c7c61f0935))) (q (q (w 0x3d420141218242 0xdbe1b783b287b3 0x10ca1d9c5d310b9 0x172c5a144038baa) (w 0xa4e2e382928847 0x29c2219c5d5170d 0x15b457144518ba2 0xb5e2e882d688bb)) (q (w 0x9c2249c7e9106d 0x17b4461427186a6 0x9de13b874286a7 0x1d0a13cc2790e85) (w 0x67c3a1427b84f6 0x6760ce8742833f 0x1d0a135c26b0e85 0xa143a142838506))))) (q (q (q (q (w 0x126e2968742850b 0x1d0a267c5290e85 0xb3c3a145298a56 0xb5616a8742859f) (w 0x1d0a143c2870e85 0x9b43a1426f84de 0x7fe0ff874284db 0x1d0a0fcc1f90e85)) (q (w 0x1cc3a1407580ea 0x1c6038874280e7 0x1d0a035c06b0e85 0xb4c3a141a38346) (w 0xb2e165874285a7 0x1d0a100c2010e85 0x7343a141fd83fa 0x73e0e78742839b))) (q (q (w 0x1d0a0eac1d50e85 0x6843a141d383a6 0x69e0d387428343 0x1d0a0fdc1fb0e85) (w 0x7443a141f783ee 0xb6616c874283a3 0x1d0a102c2050e85 0x82c3a142038406)) (q (w 0x81e10387428417 0x77a0eec1e103b9 0x7840d841df83c2 0x6be0f081ae8363) (w 0x1da171c1e105c5 0x784172407783c2 0xb860f082e085cb 0x13ba0f0c1e105b9)))) (q (q (q (w 0x6ba16ec5cf034a 0x6be27784e90462 0x35a274c2850415 0x92c0ee40b5816a) (w 0x14ae044817681af 0x18f432f820f0dd1 0x1bd415080c70c86 0xbe423e8089153a)) (q (w 0x1ee2cb807a88fb 0x4e2296c5330cdd 0x81a298c0cd18fe 0xdc22c5c27b0342) (w 0xdc2012c02503f6 0x13a21b8c2d300e6 0xec59144e9859e 0xb4c50445939562))) (q (q (w 0x1c405745b38bba 0xac22f4c08304f2 0x77429445f78ba2 0x15e42df85050a1e) (w 0xfac32141dd9422 0x12c449588208cbf 0x86a354c44b090a 0x662137c27b04de)) (q (w 0x190408586770006 0x2f4417882f70c8a 0xae40e282a10546 0x20c2085c2b70cca) (w 0xd0427641998c32 0xa0c05741c58a9a 0x1bd62f987b28683 0x2b7a37cc33d0551))))))) (q (q (q (q (q (q (w 0x1b4006471980e6 0x1d5e004878c8e87 0x97226ec53509b9 0x684352425d85ee) (w 0x1fa62e3855710ce 0xf601e80430271 0x1372021c2f90dd9 0x57454f480d8a42)) (q (w 0x16ce0e985b282bb 0x2292417c9d70829 0x69e26784d1034e 0xbb2203c347080d) (w 0x7840764831868e 0xaa241bc14b02a2 0x105241cc0ed0346 0x9c1d0404b8096))) (q (q (w 0x12e023804a8743 0xaba1b8c1d306e1 0xb640058291034a 0x1b4414400b8ba2) (w 0x21760a68151082b 0x8f6163823d0415 0xb22433c1a514d5 0x9ac10d486d94fe)) (q (w 0x340398148911b 0x74151489990aa 0x19cc0c3401d803e 0x133c4df401f8d0e) (w 0xbcc00f418783a6 0x19ce035897c803f 0x8f410448a5810a 0x8f618a87808413)))) (q (q (q (w 0xeac10b48b98f7e 0xa145e48334842f 0x2ae2e580aa91bf 0x832472c5790751) (w 0x734024821b033a 0x1f0c239899e91ff 0x245e5b289b49227 0x73e29481cf1801)) (q (w 0x24662e483b31611 0x2ba407d82b91379 0x15943ca84f906a2 0x1312495cc5d024e) (w 0xac50244c5892a 0xac081876a927f 0x175440549678efa 0x152c08d845492d3))) (q (q (w 0x126c0d284ec92fb 0x125c4258a5a9357 0x16c440f49b38baa 0x1f0c2a689aa903f) (w 0x27ac43a82449357 0x288c4e642458af2 0x2ba24dac07f080a 0x259415e835101f6)) (q (w 0x23fc10249b7837a 0x116424884ca91ff 0x143c0288ae888b3 0x16fc2bc85d303ba) (w 0x16aa028c4971422 0x13320eec3d70aaa 0x23f41cb4491883e 0x15d444584c8872f))))) (q (q (q (q (w 0xdd2248c41f0922 0x106443c88a111d6 0x16ae4508b768aab 0x23ac476810f06e9) (w 0x12442ba85aa821f 0x23522d5c41f0923 0x13aa2a7c1a10a9e 0x222e2e385590342)) (q (w 0x1b4450c0730019 0x59e190816691ab 0x20f2476c19d111d 0x12ac20940dd81ba) (w 0x1da409584270bae 0x744096884c8827 0xb2c476412d8596 0x2c1c19645d78b96))) (q (q (w 0x2f7412e82b717aa 0x14bc103425d8f92 0x13540c580750a5f 0x6d415182510e26) (w 0x19941978a5f0216 0x9743578797056e 0x14ba12ec40b025e 0x42c03a827909aa)) (q (w 0x62c3ca87130d5e 0xadc33281b50546 0x4bc12e81851252 0x2daa12ec78d0816) (w 0x9743bd452f8442 0x220c3cc425d8176 0x294c4448808909b 0x192412e87909113)))) (q (q (q (w 0x23b60ce88f484bb 0x1d439348fd9252 0xb6447e47278e26 0x253212ec25d11fb) (w 0x238445487d705ee 0x1cb435786070306 0x261407f49bf8f2a 0x1dec4df878c81ff)) (q (w 0x27063c880bb04ba 0x10444e5c04f1251 0x24a443082790956 0x177c2e588150e26) (w 0x1fe24e6cc610f2e 0x1d344ebc39f07d2 0x19b44e687990caa 0x1e5c396878f0306))) (q (q (w 0x2704213860907ce 0x1dec3c680bb04ba 0x29cc3cc425d8f22 0xf9c231878e9383) (w 0xa1c03a82a4939b 0x1d0e3a1814893c3 0x1e3c59b87ef12d6 0x27344e082d91072)) (q (w 0x27361f3812f04ba 0x1c4c4e4886513c1 0x6141f3825d0f1e 0x1c9a4f0c84d139a) (w 0x6144f0878f05b2 0xdd2393c3e7139a 0x59c4e484030332 0x1c9c213825d137e)))))) (q (q (q (q (q (w 0x666055837482cf 0x1e3c30c89c90806 0xf9c213825d02ce 0x13fc4a641678e4e) (w 0x60c026872884bb 0x12fc4eb84ba8807 0x11241f3894d9496 0x126c5d78928937f)) (q (w 0xff4062808c939b 0x2362248337165e 0x18243cc88ad137d 0x1dec3c6872702ce) (w 0x31452c41678f22 0x1c9e46a841d0542 0x49c23783af0995 0x1e6424b861b014a))) (q (q (w 0x1c9a052c3e70f1e 0xbe41f3878f11ae 0xebc303872c875f 0x59c3bd80a505f2) (w 0x2bdc4508152814b 0x235c16c841d01d2 0x2b4043809482a7 0xebe57e80959576)) (q (w 0x2b404280930435 0xe241cb84c31576 0x175403583af06e6 0x2dec1e985e88127) (w 0xe5e042889d001a 0xc6c1cb82790125 0x24e389896b1252 0x24a0a9c49702a5)))) (q (q (q (w 0x1e3c0a9872d16e6 0xf9c052877b0f2e 0x24aa049c78d02ce 0x1e641ad8ad30bfa) (w 0x59c04986090baa 0x180a052c3e70f1e 0x187c4e4855315a6 0x86c174884682a7)) (q (w 0x2a40a9858106ea 0x1e64054c1271392 0x239c45b837482a7 0x125c30f841d0866) (w 0x59c04986070e5a 0xf9c3c780a505f2 0xe5e25b8798814b 0x169a052c0a50126))) (q (q (w 0x6942d7837507a2 0xe3a1d7c61f0936 0xdd41e8857f081e 0x125c30f8aeb038e) (w 0x24c494827b081f 0xf9c3c780a502ce 0x2964ff82a88127 0x24b20b3cad30ff5)) (q (w 0x1e3213dc2d911da 0x24e18a877b0126 0xcfa219c2771119 0x8fc09b433f950a) (w 0x1a9c1ab8a7c847f 0xe944c88702896f 0x130e21f84410ff2 0x168219cc3390a6d))))) (q (q (q (q (w 0x132e59e8c091472 0x13ac19b85c306f1 0x14cc1bcc5cf09da 0x10a435884fc8a6f) (w 0x13f63b082fb05e6 0xb1455b83631131 0x214a2c0c1190bf6 0x27c404281490ce6)) (q (w 0x130c25f45a780ea 0x1dea261c66d097a 0x102c2618713030a 0x169c3cb84c38c6e) (w 0xc8c18d821b0b02 0x1e4431a86090232 0x8d41c683de8b4f 0xe3604280af0762))) (q (q (w 0x1dec1efca5f0e25 0xc6c10d838d0f2e 0x7f410087910646 0xb120fec5110b4e) (w 0x1dea100c3a90a02 0x1ef2280c201109a 0x1edc3dd88ef0402 0x133c0fe85010f02)) (q (w 0x130c13c821a83fb 0x18d430485810636 0x14043cb872d0646 0x144439681fd03fe) (w 0x1fa41ba41fd8f22 0x220c3cc8b0510ca 0x134436783230ef6 0x1fb20fec09303fa)))) (q (q (q (w 0x22c2d38173028a 0x219458283750b1a 0x2b84396831b0436 0x214416241458646) (w 0x9e41ef41ff8816 0xc6c10d81ff028a 0xc8c39688830f32 0x7f43cb877b0126)) (q (w 0x3ec3f541458f22 0x109c25580d11416 0x5143bd8791025e 0x9e41c641458872) (w 0x13b4597817283fb 0x294c062818b1186 0x10ec5bd873b1012 0x25a404984cf028a))) (q (q (w 0x134426786cf028a 0x16341ba42018126 0x26b45dd81c70636 0x23bc39d82c58c36) (w 0x1e5c24b8a0d0e6a 0x8060a280930402 0x125c51682c50f31 0x1dec0a280930402)) (q (w 0x1a2a0a2c3e70f1e 0x18641d44201847e 0x24c2bc8799058b 0xea444187908753) (w 0x198447243a9828a 0xf7e2c786090f12 0xea621c83a90ef5 0x16fc12286cf1741))))))))) (q (q (q (q (q (q (q (q (w 0x1bf430f84971422 0x14a41d48439048b 0x1fd20a2c093028a 0x18741d985c7160a) (w 0x10ee18a81448753 0xdd2261c63f0cdd 0x15e431084a1049a 0x7dc468800c849b)) (q (w 0x20e42da828f033a 0x3a4211882311ea 0x7de21d809305b2 0x3410d85871215) (w 0x20e42da828f033a 0x3a4211882311ea 0x1e640fb82d90ba6 0xc620fbc43b0126))) (q (q (w 0xa342d944238fb2 0x4b4211800c89db 0x1da416581d3052a 0x13aa211c43b0126) (w 0x13440d285cf10fe 0x2ac25083748a03 0xaba055c9c90c32 0x73c53c821b051e)) (q (w 0x13443a081a50b9e 0x24f44a742af8a52 0x7f449644a1855a 0x2a2419181a300e2) (w 0x172c2ef88150e26 0x1dec3cb851103fb 0x20022c0c7990f22 0x174c268888b0b8a)))) (q (q (q (w 0x7f43cb458d8b96 0x16343c8877b15c2 0x10ec0fb84270b02 0xcba0fbc7990126) (w 0xf0c1b689790146 0x9e405740a38306 0xf1c05141fd810a 0xf0e26785008147)) (q (w 0x112421d80930986 0x1b420fbc79103ee 0x2ac3cc44c38ba6 0x9444c440ab8af2) (w 0x1fe459e85330b52 0x12ec52583bf073e 0x15e430481830e9a 0x1cb2280c4490a52))) (q (q (w 0x2ac205850111fa 0x24c0fb843b0ef6 0x2ae18a84390f22 0x15e429488c70499) (w 0x59a0fbc2850c42 0x59e30d85cb135a 0x75403581291735 0x1f64494424d86c6)) (q (w 0x2ac0b387988a03 0x81a2c0c0930876 0x8b41a58027103a 0x13ac27783910ac2) (w 0x134426781a50b9e 0x2f7426540278126 0x2e2c132874502fe 0x342f4892884cb))))) (q (q (q (q (w 0x9943898afd049a 0x1cb431f81c712d6 0x2b84506877b0f2e 0x59c2c08423004e) (w 0x1e3c055843b0126 0xd6c0cc402787ce 0x7e415741678c3e 0x1bf42e98b21075e)) (q (w 0x8cc17481708333 0x21d42d2826f0ac6 0x21dc1ba83d7118e 0x1bf430f81670332) (w 0x174c01385790a52 0xc54055843b0126 0x41c31e40278f1a 0xaec42a88ba8127))) (q (q (w 0x21ca055c1b503aa 0xc6c49484c304de 0x1bf42948579093e 0x147c04941078c3e) (w 0x195c09d80110d16 0x4140bf874517ba 0x59e190876e8127 0x1a2a0cccabf0f29)) (q (w 0x26c413e8b9517ba 0x34447081830fae 0x9c0cc80ba83ab 0x8ce55f87b883f3) (w 0x996562895512c9 0xc543c242af8baa 0xd2e55f87ae85d3 0x5cc2e380c51319)))) (q (q (q (w 0xdd42ae808b0c0a 0xc6c10d81ff160a 0x9c0fc832310ca 0x794151408b8bbe) (w 0x2664045879886b7 0x2c14527408b804e 0x18743c983b30dca 0x7e4013877b0752)) (q (w 0x27a2045c7990116 0x92415b43a985ea 0x1c2c124c3eb0752 0x9c05d8bab0116) (w 0xea6209808b8f22 0x22c01381d50e59 0x1e5c3c889930752 0x984421859c8117))) (q (q (w 0xc3c015876883ab 0x2b4c2b281d50ef6 0x7e430d89ad024e 0x1e6401385230116) (w 0xc8418a87668117 0x9c4cc808a824f 0x22e21c87971326 0x1da20eac04d065d)) (q (w 0x9c13081d50332 0x7fc1ba41f98116 0x172c07488650bc6 0x1dec045879903f2) (w 0x1cb20fcc08b01e2 0x9c0fc82611312 0x286c3bd41ff8f22 0x7e4396840b007e)))))) (q (q (q (q (q (w 0x8f40ff808b004e 0x25320fcc79903fe 0x7fe224840b0c12 0x11e401a838b1441) (w 0x23cc467817910e2 0x1c3c074896b010a 0x4c29e84ca806b 0x251428c8a310ad2)) (q (w 0x8f6291887b04c2 0xc8c49480350f2a 0x11244ee8389030a 0xc9c31a81ff009a) (w 0x9c04581f90bda 0x1ca411e8736806b 0x60c22489dd006a 0x9c0fc81ff009a))) (q (q (w 0x148c13240358116 0x1e141328806847b 0xd44cd85230baa 0x8f43ca4035804e) (w 0x12ac01380350baa 0x8f6078877a806b 0x1aaa0ffc1ff03f1 0x112433783fd0b32)) (q (w 0x1343b443898a46 0x14ec4ed43a9847a 0x29445df84b9074a 0xfa41c443af8892) (w 0x2f1c06a43898782 0xebc1c48b910572 0x148c205860904c2 0x22c1d4812f047a)))) (q (q (q (w 0xe260ff81f9004e 0xe5445143a98e5a 0x3cc278887111e6 0x23454481ad1786) (w 0x13442f684270e26 0xe240fc808b0b9e 0xfc0ff8181006a 0x22c013840b0752)) (q (w 0x3cc48f82b0806b 0x34213805283f3 0xd601a879083ff 0xe262f288d306e9) (w 0x1e521cac9690069 0x125c2ea826584ca 0xd401385230176 0xbbe4ff82ee8753))) (q (q (w 0x2ba2115c22b115d 0x140400643af86c6 0xecc09483ae8767 0xea401a808b12d6) (w 0x2ec15a839505c6 0xa3c42c4035804e 0xd618a80348117 0xa660d585590531)) (q (w 0xd621c80350f2d 0x1e321cac5c10dd5 0x4c3254035806a 0xd5428c8a3115ae) (w 0xea62918261037a 0x4c0c283c91635 0x146451883a915ae 0x148c13081bd06aa))))) (q (q (q (q (w 0xd560ad88f28027 0xea60308b91159d 0x1e621d7c99903a9 0x46c3db43b394ae) (w 0xf2628d85210f72 0x104e3b380f10e51 0x108e2248b810cdd 0xff2114c2290be1)) (q (w 0x10ee224866f12da 0x22e2122c2451205 0x1dc225ccbab0492 0x34c0dc44c38642) (w 0xfac26188690f2a 0x177c30c8a571422 0x9c19582f1006a 0x130e19087768373))) (q (q (w 0x24a426181b90d2d 0x6e609384ab006a 0x11e40bc838b1161 0x23cc10a88cf02f3) (w 0x1c3c49480e906aa 0x1343b78a250806 0x9c197832b05f2 0x6e409385ed006a)) (q (w 0x15944a287948373 0x177c01384811422 0xe2e25580350c32 0x35a0bcc35502f1) (w 0x233a06bcb210e0e 0x2cdc38988f302f2 0x289401a89290646 0x26241c5879905f2)))) (q (q (q (w 0x1e440dc80270656 0xd5655f82e882f3 0xc541ef438b804e 0x263a1c5c0350716) (w 0x3ec3bd85d501e2 0xf7c18a83f887bf 0x18241c584b90572 0x1e3c0bc81b9004e)) (q (w 0x874494417987ce 0x8a42fa417982f2 0xd405484c28373 0x2a61f3878f02f2) (w 0x2d7c171882d0555 0x10fc20e85c10bce 0xe3c4758617103e 0x71c1ba83d10afe))) (q (q (w 0x187c197804d15d6 0x17541938027006a 0x5e40548811092e 0x71c0ea87e2838f) (w 0xd2054c0a91022 0x71e0bc815382a6 0x75624b88b70711 0x8c4028821706e9)) (q (w 0x20b40d8821503ba 0x1074171893d0556 0x207c2e085e703aa 0x15e437e80d71422) (w 0x20443ca84970c3e 0xc9c01a89b7038e 0x9c0bc80a9056a 0x14618a877b0872))))))) (q (q (q (q (q (q (w 0x2c82054c903004d 0x1bdc01340d7903a 0x14401a80a901ae 0x292c1e640518176) (w 0x1a3c36689e90652 0x94c12f844913ba 0x3f450540a984ae 0xd206bc6430192)) (q (w 0x12ac15741798766 0x1f0433286e4838f 0xe5c01383e7038e 0x2ec1a5803502f2) (w 0x9220bcc3e7004e 0x71e22482591756 0xd42c780a900a1 0x8cc0138355004e))) (q (q (w 0x2ee01380bb02f2 0xba20bcca570f95 0x163c28681790152 0x9c01a80510a36) (w 0xb1205dc0bb0f22 0x2ec3cc80350af2 0x49a0bcc3e70f1e 0x9c02881790152)) (q (w 0x1152093c0350b1e 0x112405d857910fe 0x49c0e3878f056a 0xd4013805102f2) (w 0xc5c3bd40bb87ce 0x2a405d803f03ab 0x163c0138127038e 0x5e41f38051006a)))) (q (q (q (w 0x2e3c34540278f22 0x1e3c0a980268177 0x944207412787ce 0x9c093803500a2) (w 0x11f2013c78d0872 0x1460c18aa304a6 0x1be5d8806f0549 0x282a093ca13004d)) (q (w 0x2d140c186af04ba 0x60c17b82f11152 0x320a9c7610d5e 0x265a0bcc06b00e2) (w 0x272c20b41c784f2 0x94438980fb03bb 0xe8c4c48a5f0572 0x18243cb87690e5a))) (q (q (w 0x1dec3c881270baa 0x117c5aa42178642 0x1cb210ec7e71392 0x60c4e04229824e) (w 0x20244a98a728463 0x9263b787bd0467 0x85c013821d0462 0xd1c4e642318452)) (q (w 0x95e231879884a7 0x126c1034259842e 0x11cc5724207834a 0x9c25283751356) (w 0x25fc35384fc84bb 0x341298c5d0f26 0x25ac12e839b15f2 0x9c2ea840b0c12))))) (q (q (q (q (w 0x9643ca81830b1e 0x1e441188229042e 0x94e587872c8463 0x3212cc07310ad) (w 0xec212ec8d510ae 0x2d22152c0710102 0x26cc2ea80970756 0xc5401382170832)) (q (w 0x1f746368a06842f 0xabe2e4841b104a 0x1c24126847513c9 0x1ccc39c872b102a) (w 0xb1601385c90bbe 0x1c3a174c5d50d65 0x177c3b3881513ca 0x241a1a5c0270b92))) (q (q (w 0x22a421087130646 0x1da43bd8183102a 0x1e5c01385c90bbe 0xd2a1aac02718da) (w 0x3ec15c877505d2 0x11d41aa835d082e 0x9c15782c50baa 0x1caa157c791042e)) (q (w 0x1cec39482c59112 0x1dea174c02707e6 0xba43cc834b96ae 0x1e021aac2af024e) (w 0x49c17483550492 0x8b41024249855e 0xa5c10d81a109d6 0x184c16f800d076a)))) (q (q (q (w 0x141c20d83630b0e 0x3ec0da87eb082e 0x69c2ea82b9056e 0x2b8426880270b9a) (w 0x85c12485110ed2 0x8b630e89188343 0x17541ae8861082d 0x68618a81a08493)) (q (w 0x22fa14bc41b1049 0x12941ec42af8c46 0x106446980271512 0xc8401381a1042e) (w 0x341a183748343 0x25ac25289a107f6 0x68410b85d50d66 0x9e405342e9804e))) (q (q (w 0x3403e80710106 0x5ec4948123077a 0xd7420b858515f2 0x1c610b82e90baa) (w 0x106442588d31369 0x85c0d080710ba2 0x8c43bd4071804e 0x8743cc407d862a)) (q (w 0x1da41a582c48107 0x284c0fb83f304ae 0x29e03e8071004e 0x1ef445c82330e65) (w 0x182450980a70ede 0x29e0138071043a 0x1b3c091ca1506e9 0xcf425285f70b86)))))) (q (q (q (q (q (w 0xc8c18d821b033a 0x1c4053807d0a52 0x3d4561407d804e 0x1f6190807c814f) (w 0x1c403e861f0aa9 0x26643954071804e 0x60c4af407d8e72 0x2afc038417b85f2)) (q (w 0x101a0d0c7690f2a 0x1acc4f241f78b9a 0x31b43bd88150e26 0x17543cc85df0b92) (w 0x9c43187690492 0x1e6210bc1a100e2 0x6840138217045a 0x1dea0d0c7910f2e))) (q (q (w 0x49c0d0807d02f6 0x1e1a03ec31500e2 0x1da403e8acd062a 0x1f63c881a100e2) (w 0x1dea0d0c253004d 0x1f40d0821798ee 0x1e5c03e830f00e2 0x9c041807d8f22)) (q (w 0x1da4566877a8107 0x686041831500e2 0x13e34e804f086d 0x684587834b0e59) (w 0x20e18a8083004e 0xc543c08acd02cd 0x87404187bd00e2 0x2e1203ec02700fa)))) (q (q (q (w 0x85c3cb408385c6 0x59e18a80710452 0x6862e88bb104d1 0x34359812903b9) (w 0x25ac2ea8a750342 0x77651287128343 0x59c013877b0342 0x9920d0c07100fa)) (q (w 0x68418487411206 0x1da4093872d007e 0x1c42ea840b02ce 0x1f63c8832100fa) (w 0x49e56682af0ef5 0x1c4288824510c5 0x25943ca416780fa 0x1fc20289cf11a6))) (q (q (w 0x1da43cc81270ba2 0xd4420c884b00e2 0x1f405c85d5012e 0x9c2738167004e) (w 0x267a038c4ab00fa 0x205c511407d8f86 0x1ef203fc5d10836 0x1bda05cc2f9117a)) (q (w 0x28f2093c90306de 0x165c59a41678bba 0x5720d0c32d065e 0x3410d811301b6) (w 0x2bc60d809b010a 0x26e1418095015a 0x57622488650f31 0x18b447c4217897e))))) (q (q (q (q (w 0x27b43bd88651792 0x1e5c038879b095e 0x8740ae84ba843b 0x19b41ba82170c6e) (w 0x20743b4415d8f2e 0xd7c04e816700ae 0x235459980e7001a 0x1dec08c8ab71792)) (q (w 0x12f421f847b13da 0x1c43cd866d097e 0x1dec0fe87f280af 0x1d4038879b13da) (w 0x1d4c04d877a813b 0x1d404e84bb087e 0x1aec02b83bf0c6e 0x19b40ae83730736))) (q (q (w 0x1c43cd898b0f2e 0x1da202bc78d0e5a 0x11ec377827d14ce 0x1e6c257812f084e) (w 0x12f204dc0fb00e2 0xe404d887d1532 0x19b44c5813d13de 0x1e6c3cb80d10fae)) (q (w 0x15c04dc0710f1a 0x18342b381c880af 0x14bc1808211056e 0xdc18687690542) (w 0x235459980c510aa 0x12fc21f8449156e 0x1b4c35186ef0cfe 0xddc4f6877b1792)))) (q (q (q (w 0xd0204ec0710f36 0xefc31b8075010e 0xddc4f6877b013a 0x276038879b0f2e) (w 0x2bc14187530ef5 0xf0403a80870d76 0x27425e83bf0c6e 0x1e5c04d872d1316)) (q (w 0xddc038878d0f36 0x189c46f405780ae 0xb4c08f81488137 0x195c314807a813b) (w 0x29544ac80ac80f7 0x1c40d0879a815b 0xcb42cb8bd0815f 0x1b4c04d877b065e))) (q (q (w 0x12fc22484470f32 0x4820aec0710f36 0x2bc1b6416781b6 0x2be038879b090a) (w 0x1c4c03a82870159 0x1e6443280af078e 0x5741df898b14e6 0x2be038879b0e5a)) (q (w 0x1d4428482431629 0x26c18687990ed2 0x57425880af0ef6 0x1c43cd898b090a) (w 0x1c43cd860f0e5a 0x12fc2238940815f 0x520aec79b090a 0x1e6c242815d0962)))))))) (q (q (q (q (q (q (q (w 0x1c4581415d81a2 0x4f44f7803902ba 0x1e3405780d10fae 0x2b202bc05700e2) (w 0x2b61438a5515aa 0x1d44f888530139 0x1ab43cd40af85a6 0x2440e3415d80e2)) (q (w 0x1d408c80af0d3a 0x19a41948bb6815f 0x1b2c57a83fd0542 0x2bc3b489490cca) (w 0x2b43cb815d07d6 0x1c4c3cc807510ca 0x1cb420581851106 0x15c63e80710f36))) (q (q (w 0xff400e863a815f 0x2f5457a86650cc6 0x57420581a187d6 0x2be02b80af0ed2) (w 0xadc306856715fd 0x1fca0aec2b90202 0x29343cc81c78c72 0x74589815d0f2e)) (q (w 0x62c35683eb07fa 0x1da43038895044a 0x1dec3898283061a 0x60c0c080d10f36) (w 0x15e02b8071015e 0x9fc05681fb038d 0x1e32057c28310ca 0x1c43cd405780ae)))) (q (q (q (w 0x2740e8885482bb 0x27616985dd0412 0x1b446a88550925 0x4643b4809d063a) (w 0xc9c02b851100e2 0x256a036c99d0e5a 0x4f401c89ef07d6 0x3442058183026e)) (q (w 0x2d02036c99d00da 0x31843cc8c5f0bb2 0x27628880710c66 0x171c2a58c511465) (w 0x71e2888c5d0f32 0x90419784b30c15 0x71c27a8b5d0b2e 0x62c11282f1013a))) (q (q (w 0x1994554843f0542 0x220c15b8bd50342 0x15c257840b02ba 0xcba04ec32700da) (w 0x62c02c820d04a2 0x60c44a82df027a 0xc9c04e812f01a2 0x1b415a80570a22)) (q (w 0x1fca0e3c77b013b 0x6820fdc4d11116 0x7ec0fec7990892 0x14442058c6115c2) (w 0x1cb404d81fc83f7 0x15c20581c703f6 0x1ab41fe41c780da 0x7ee068801d1152))))) (q (q (q (q (w 0x7f657084d50a71 0x219407d8a1f06e9 0x1e642ec82b9155e 0x14e462d84230ef6) (w 0x109c3cd81fb03fa 0x71c09780d1112a 0x15c2578071013a 0x1e5202bc78d00da)) (q (w 0x1e6c3cb806d8fc2 0x92c192409d80e2 0x283c58241c78a1e 0x17642578c370e06) (w 0x7ee095830d0b8e 0x7ec3cc888318f9 0x192a04ec09d0ed2 0x60c0bb41fb87d6))) (q (q (w 0x7d401d81fb0bd6 0x644130886b144a 0x1e5c3c98c7d01a6 0x27602b809d0ed2) (w 0x10da0d4c3d50351 0x11ec18e81df00aa 0x17742e0860f058e 0x12cc25385ba80ab)) (q (w 0x2a8442a41df890a 0xdd404383db12ee 0x183a0fac8650352 0x1e6c186877b03be) (w 0xf1c1b641df80e2 0x12140c284a7097e 0x2eb40fa41fb88fe 0x12ea0fac8650352)))) (q (q (q (w 0x7d4389818503f6 0x1c43cd88830f32 0x2743b48c7d03be 0x21c1cc41f580ae) (w 0x6a43cc837508ee 0xcdc0958a610876 0x6340c8818f0e26 0x34444a8a4307fa)) (q (w 0x77c0fa872d084e 0x15c25787690bba 0x250204ec09d0b1e 0x2eac356830317aa) (w 0x636038879b088e 0x13cc5b48bd51869 0xff40f18bb683bf 0x252436586470546))) (q (q (w 0x1e5c5ea82b70cca 0x1e6c0c683eb0816 0x1e4a0f1cbab00e2 0x1b940c587991026) (w 0x19943ca82a3067e 0x6340f1858f157e 0x27602b809d0816 0x63638586ed13a1)) (q (w 0x16da0f1c09d0f19 0x133c27541f58b82 0x7f62548a1883f7 0x1344293854b1795) (w 0x4544f8800c8413 0x34017838c822b 0x5c4339815702f2 0x21413c821517ae)))))) (q (q (q (q (q (w 0x13e251804e805f 0x12645758bef06e9 0x187c5c141718c4a 0x16e421e4217871e) (w 0x242403b421d93ee 0xc14262837480ef 0x1e22114c6251092 0x24e2116c7810892)) (q (w 0x11243d2423184da 0x26043d442338f9e 0x7ac561800c848b 0x7ac3a5800c8493) (w 0x134417582488497 0x69c0064253899e 0x1aca12bc5d90d66 0x125420042658bb2))) (q (q (w 0x15b4540427f891e 0x14141dc81408507 0x43a0a0c5d906ba 0x1a2a087c41d0c56) (w 0x3fa157c2f505fa 0x1a7207fc2b90202 0xb42017c475005e 0x244c1ba42c586ba)) (q (w 0x54420a8aa485a3 0x3bc0fb42df8232 0x47c2ee8a1e81df 0x36c46a41f7883a) (w 0x28a20a6c151029a 0x2a6c10d4151883a 0x67c1c642e98462 0x67e04082e904f2)))) (q (q (q (w 0x9e619a82770fe5 0xba6006811d143d 0x2114474887904e5 0x13c140869c84e7) (w 0x3060608a8e809f 0x7ea140c4870c1d 0x141a0fdc4d10b9a 0xbf626881d3099e)) (q (w 0x85e23484a5042d 0xc262fa86890be5 0x260a187c8d50291 0x5cc0d3802d16fe) (w 0x45c45a830e8637 0x2e6a19ac0eb05a6 0x11d45eb41db83b6 0x13ac13b85608683))) (q (q (w 0x7641244277841a 0x11d448082bf00fa 0x118426884cf1116 0x1f6c3f9407d8bb2) (w 0x133c2ec807d0182 0xada060c5cd09a2 0x19f410881d98392 0x3f434f863b0602)) (q (w 0x92611282b908d6 0xd0e3458b5d12ad 0x1aea1a5c31b1555 0x1a3c2258443162e) (w 0xd5617a88a70a6a 0xadc197859702c5 0xeec150435f8306 0x55413e866a86df))))) (q (q (q (q (w 0x183c173847f0572 0xa84063829f0036 0x5562ed82fc8037 0x1f2a173c01b1699) (w 0x27d43bf42fd910a 0x2f2a1b9c0710f66 0x13442678187058a 0xedc0f541878b8e)) (q (w 0x22a407f42c59246 0xdde2fc877e81ff 0xe2615c80fd03bd 0x1dca1c5c5db1121) (w 0x2ca405d438d861a 0xe3e4b387a68177 0x11627c804509f5 0x18f21bbc3770f65))) (q (q (w 0xb120e5c67f0396 0x99400642c58832 0x2f2c2818416872f 0x11bc61b85c70716) (w 0xe2e26884990bb2 0x83c1c1844f0de5 0xc4c50e420f96a6 0xb0a189c5dd1662)) (q (w 0x189c23a8c6f122e 0x21940b842c39026 0x1eba1ccc46f02e3 0x1de21d1c7cd00e2) (w 0xaca1d5c76d00e2 0x81401282eb0b86 0x14a414282cf09d2 0x2194091402583a6)))) (q (q (q (w 0xace4a180568247 0x26145ea82390cf5 0xae409882b7065e 0x86c0b0883a8263) (w 0x13442a781cf1342 0x171c1044161817e 0x1f4c03887b2839f 0xb3e04e87a28413)) (q (w 0x1e120b0c5d902c1 0x18ac2aa438d871a 0x1a2412143b18ef6 0x1c43bf43b396a6) (w 0x1c43df43b58f16 0x127c10b43b98f56 0xbd617a801a842f 0xa821ddc5971311))) (q (q (w 0x30d41b743c185e2 0x3340e182b917aa 0x894151436f818e 0xbac00642258542) (w 0x48c4b180f50b7e 0x3d634e8553116a 0x48e17b821f0655 0xa7c5ea86650165)) (q (w 0x87e17c82b91012 0x1afa1e3c4751871 0x33434184b307fa 0x2bfc0e488a9003a) (w 0x11fc4c282b717aa 0xf6e4cd83cd8c1e 0xf7e3db81030f89 0x5543e581030f71))))))) (q (q (q (q (q (q (w 0x2bba081c76907be 0x1a0436f848b07d2 0xadc5ea81c90d06 0x183c30683a5130a) (w 0xf7c499810287bf 0x2c4c4cd410387b6 0x2f5412441038206 0xf6e15182a11582)) (q (w 0x31c0b2c165056d 0xf6e1ed83df819a 0x266a05bc0b70219 0x4da081c10307b6) (w 0xddc3d543db8cba 0xe3e1c7879e86ef 0xd2081cbe70205 0x40c2c7879b06e6))) (q (q (w 0xf6c2ff41038ef6 0x1e4a1b9c137027a 0xbc389415582aa 0xbe3cc878d0ed2) (w 0x1914382837301a2 0x60c09987530c9e 0xada1fcc58f095e 0x5543b4416382c6)) (q (w 0x4dc32280b682ab 0xb143c840b787b6 0xf6e3c682c58ed2 0x183a200c9050f1e) (w 0x55420083390b36 0x5563ca85650ad6 0x122c1b3839f0a91 0xca41504367885e)))) (q (q (q (w 0xce421786bb16e2 0x2dc30583670802 0x1a3c373816302aa 0xfe43ca83c10d22) (w 0xfe42008794816f 0x334063816501a2 0xf0410040b7816e 0x11d43a7871682ab)) (q (w 0x177c2e48165902a 0x3143cd803500e2 0x5562c7818302aa 0xd4038865b0f55) (w 0x5562c781550f36 0x19143278a5f06e5 0x1eb2100c1830d1e 0x802194c7c700e2))) (q (q (w 0x5143cd42018782 0x8040a2c40107e6 0x8240aa83a3064e 0x5943d54155816e) (w 0x1c42ef85c90cb6 0xd6062879b006a 0x163c05b820902aa 0x55612a8988816f)) (q (w 0x1b241e5836b0d81 0xdf4560827d000e 0x133c2688b6c82cb 0x1b6c1f484528403) (w 0x13640b2827d07fa 0xdf410083291582 0x16742cf818b0a66 0x2f544c282a316e6))))) (q (q (q (q (w 0x55412a8b110572 0xc9c0a241658412 0x82401a816502aa 0x40c05b8be70746) (w 0x2bc38d40358b1e 0x65c0c087830f5a 0xf340e082491152 0xa8c150818b1026)) (q (w 0x62c161877a815f 0xf7c05740b7853e 0x40e01a87970f2a 0x1c3508301016d) (w 0x31c08182110382 0x1e5c05780c5019a 0x1da2003c0350f2a 0x1dfa012c77b004a))) (q (q (w 0x1c01280b7930e 0x1e3401a87950f2e 0x2bc3cc40078f32 0x27405b40af81a2) (w 0x1c3cb80af07e6 0x1e42003c0350f2a 0xfd43db40af90b6 0x40412480d30f06)) (q (w 0x181c44a81cf0572 0x1e643ca80af071e 0x2bc012838c815f 0xd43cb800706ee) (w 0x960ae878e800f 0xf8c07a4007800e 0x1e6402b8769112e 0x1e543c780af8a52)))) (q (q (q (w 0x5c205bc1330f2e 0x1e5c3cc8791174a 0x1c01a80b70f1e 0xd8c5174007804a) (w 0x11d415f824b04ae 0x15c46485c909a2 0x163c2ec80710a22 0xacc3cc40358f32)) (q (w 0x1c01a87970ef6 0x22d412940358f2a 0x2de07f88c90ed2 0x6e1af82f10035) (w 0x2bc23a80b70f2d 0x6c0c1879900ae 0x6e3ca8007006a 0x4c45ea83c11681))) (q (q (w 0x3c60a4035856e 0x1a2c0af8679001a 0x61c11b848f0bc2 0xbac5fe80d111c2) (w 0xd43b4889707b6 0x163c28e88c909a2 0x2e942ec80710a22 0x3e3c8893f0ef6)) (q (w 0x2e9400781710f2d 0x1bc2007c7990f22 0xadc56481b508f6 0x1e5400d800e806b) (w 0x1e3c038879b000e 0x3e14d82fc800f 0xd2a003c0070816 0x102425a817300fa)))))) (q (q (w 0x48c2e484750ef6 0x89406280d10f1a 0x3c3cc80070f2a 0x191c4a486c2800f) (w 0xadc0f2813901fa 0xac3c882a316fa 0x99200dcb970ef6 0xe4c125834d03fa)) (q (w 0x5cc20482bf005a 0x172400d80c508ea 0x1c43cd840b07e6 0xb60f382b68037) (w 0x6c3c6809d112a 0x1e543bd802b0f22 0x1b800e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,5608368700840147746841),(4,16980287575),(5,65289853261297492416692264),(7,963853891463331893),(8,17593863946245),(9,2535581006038756214211439914983448),(10,27808430162463454560198676),(11,227504470936384110036926869848439179156593069816594437),(13,5131981989884521728065399861714969),(14,4630945797),(15,2535538904591296874710678026518544),(18,1032278),(19,2089172),(20,14765211781),(22,57728051781669),(23,72543813876715309268008976),(24,972885833689538693),(25,9445872508951670333652),(26,8560329699925943115831),(30,39034340671495),(31,8412152194057900466201),(33,563005483121025065),(34,272378244514384158488806129704),(37,1108004270018470023),(38,100609676443681),(39,8892366591853252239505),(40,2535578528344919880065531448205337),(41,1108007568621101191),(42,621515420888817453818830643241),(43,968390474627194920),(46,3837138962656105013255),(50,5354823561848324623229600619634694),(53,79723788034088),(54,15436079217),(55,77077913312957623950254213),(56,2089175),(57,84121834528808),(58,84122371432488),(59,609136625549358398486132850729),(60,77379554490038381133570129),(61,21104030011613884070186603238708805664),(63,968391031631585332),(65,76472417268391889783390249),(68,391835709717291015),(69,9076897086833690107956),(70,76170591731938091172896853),(71,5132046385739697410853281790525572),(73,37783101218966725468561425),(74,8043717261626612711559),(75,9076811516241478590662),(77,1139543209829146664),(78,7933054771997224640565),(79,626472017007635983251549601888),(81,240187571588616422325120868369),(82,101166076706868),(83,125908847075461),(84,37783064370525570110726185),(85,69822255236749219491930152),(86,1085487366695616552),(89,3099219650765100589062),(90,378315564247990276),(92,554662125221656728397125492789),(93,2535437389880744603344391999913988),(94,69823915677937673894011027),(95,1085494519158989007),(96,42207674669831048115254528394729529384),(100,1824004580007124998),(101,309510701745762383706624155669),(103,27808430148951558582378502),(105,55531041890309),(106,1918569482702643314692),(107,1002760751408522934170427637764),(108,3099287204209620992004),(110,9002839870917280161844),(111,7969952807728494854278),(112,14765154356),(113,1099002018633785491),(114,117107988783156),(116,10268876852),(118,84122639835188),(119,1031443076219084933),(120,12953264180),(121,10000310324),(123,123709488275508),(124,117107988668468),(131,1148550411634614312),(133,17115838899642535859755585480742469656),(135,1085491219684401305),(136,100615582834820),(138,6789090952341408071825),(141,127008962437172),(144,12282134675),(145,4362510381),(147,8892312545358517182505),(150,968374534258720808),(153,38387158345440414719606809),(154,1040453574210543748),(159,134155519828121),(160,70126220951342273124573337),(161,9002839860471919697972),(166,972878684850667560),(168,1013428127551135879),(169,3800466164085841895449),(174,1761406),(176,8892371100950437994536),(177,3763397030054793150504),(179,12282175635),(181,117108995416116),(182,76473561164708686467727524),(184,1139543211977179351),(186,436884902009708561),(187,19647000108274715887550470),(188,80274080735272),(189,37783101264002721608179737),(198,2535578531971291488020699713749033),(201,468429892288323589),(202,454899300049461268),(204,15435489321),(206,95118829191208),(207,72543813984835240933236776),(208,3394588265863446962200),(209,90718635196456),(210,125905154768936),(211,1040457422299242536),(212,132505044181137),(213,125905692565556),(214,125905155432500),(215,604184865318429929678664278057),(216,1026915284114505769),(217,9003096602489420095684),(220,8389361709),(223,3837386660635610390535),(225,572014334193360943),(226,8892375604549931081892),(227,345767763380329347321627854217796287381646),(229,8052374135007485404650563811999750),(230,96218475716648),(231,76473450461726237012697113),(232,100616522227752),(233,127005875298344),(234,4295393304),(235,71335183677961896652873934),(236,10847144912742865240070),(237,69822771817639228734505095),(238,79171347292201),(239,2398324456701556834308),(240,864792845494951977),(241,968390475097317429),(244,247720521641435143),(245,14295408774),(246,18438074320190232779202568),(247,116551789518869),(250,139104060407987),(251,1013428127551381657),(252,1098999267303923764),(253,8707903660213207859240),(254,1031446924644491461),(255,609134207365628273689512525956),(257,6789194543930004275240),(258,8560118009300832780328),(259,72846230033291969760231464),(261,8560118009300832550952),(262,8560118009300698333224),(263,20771459301727517779307730661254832149),(265,220455974060076),(267,140203907621077),(268,572025878998425653),(270,1013430327178879126),(271,4612073363733161091096),(273,4686035998006323879961),(275,68723033874452),(276,76473450434700800018809047),(277,936843841323016334),(278,9298167925025503092800),(280,788209658779205672),(281,9298239993615932465245),(285,108312969494662),(286,10268180532),(287,14646962521644095184916),(289,68725651234869),(290,9372081013107238641757),(291,76774980764688875527520398),(294,1040449721154461736),(295,9076843046387410673871),(299,69823915691447922885541928),(300,972878684850528296),(301,123617277034373528068292625),(302,7969822186296400986152),(305,4169432557562143907857),(306,127008492937351),(308,1098995420892373125),(309,106114751782952),(310,97318524297256),(311,132503634845736),(312,69825901289551),(313,9445746395516713492633),(314,1085481871150817416),(315,2810226050486519311394213959276384946062688296),(316,140750441873448),(317,1148513572759175208),(318,1787959290313760772),(319,8449622218285445210325),(320,8523571287),(321,314474553079813658336079331372),(322,132504104607784),(323,132503030603816),(324,1085494518219399313),(325,1153060607929024727),(326,12282388532),(327,12550823988),(328,12013690932),(329,9335137995816192155860),(330,968375087236694163),(331,8523395679382884524164),(332,9335083922380335226932),(338,932341889620811816),(339,101715899752500),(340,101166076821556),(341,1098979476094877748),(342,1098979476094746676),(343,1783494176009527342),(344,1098976176620339252),(351,14765695123),(352,981901830580764817),(354,9335092951022750662710),(356,4686036006255144214588),(357,101717106917416),(358,101717107744820),(359,69521167682613175105888309),(360,1031444175731146900),(361,101717107744808),(362,106115287646248),(363,959364588171739188),(364,101715093651496),(365,16107167847),(366,8560320698773867495464),(367,7969961830872748597288),(368,833265996822650921),(369,864792845495762985),(370,864792843481686057),(371,2576175533992248471580747978055705),(372,74356907868127266377711748),(373,8560329705974398378119),(374,968391031027605556),(375,125906430509108),(378,38388006895664506824204313),(383,1148557009576927452),(385,69825498570784),(386,9445872500154771898583),(388,4612118413475276505148),(389,9039940546092263465166),(391,6789090952341408071720),(392,5152358509531216967696757092155416),(393,9335083949321189236919),(395,12952436760),(396,17114259628),(397,626470203950965967929195143208),(399,9335083949869669654580),(402,76774980764688875326193806),(410,117110270533672),(413,1012754941159232024917066170372),(414,14295408692),(415,4612190472168892964884),(416,1139527815391248529),(417,2068949397241454805690815875170308),(418,8707894651364148551732),(423,118761685901447),(425,1080994217461973117),(426,21104030014091880617636038565951815724),(428,252566971723193293342576549927),(429,238713322856415241),(436,1567320846489067604),(438,224306412503116),(439,314468205850118613582993367061),(440,69823399006939383589814312),(441,5639163528149804608878549441609744),(444,71335183677927803335647284),(445,1013430876934627473),(447,8389238853),(450,68725987065933),(452,2398324456701556891652),(453,344404141427596951711228178704084316364825),(458,1130529412162420788),(459,1040453574142869636),(460,139104395993303),(462,468430992605569056),(464,1098997070629511301),(467,7933059301985063698456),(468,31435281291173554540453893),(469,100064014549046),(470,125906362728488),(471,6752071343057886642217),(472,1085491219684565056),(473,37782474043189465130164277),(474,105561572687936),(475,1040450275608289415),(476,123153758814294),(477,572010483352461337),(480,35738087759892),(481,8523427155094131867688),(483,1139548160047882423),(484,8264965561484491259945),(492,981903480318443653),(498,4612194985665198825513),(504,1751949738842423314),(507,1819489987142729748),(509,120960574849076),(518,4685909891719534927897),(521,819690320177823768),(532,1842040971433844782),(534,132503634845841),(537,106115355779112),(538,982941922646356913473246666773),(540,1753173),(552,972894627768803380),(554,4888650045273899197649841059971124),(555,139102516707380),(556,9445881507354026614992),(557,118209446576275),(558,38388006967750691788636218),(560,14698586260),(562,8302007727800557142149),(568,8389140525),(582,33853944789827131569438764),(584,9445818456959042101401),(585,9371810776240486514835),(589,132506789388328),(592,1098979476094631988),(594,17114554581),(603,443777057703374496970986351988159541411865),(608,117110337593396),(615,128108608659496),(617,9224480056518964445362),(622,4612194982366663843881),(624,33854018585813373099032620),(626,9003060565444989853844),(627,123709488275639),(630,8523364136589279526952),(633,3691372585),(639,292763115857379348),(645,972895729361297544),(650,463926291654434857),(655,3691061255),(660,132506789404712),(661,26296534892061089178263570),(662,130300517294165),(664,29138736037893),(667,70126146885084519554785332),(672,33854018585804027250196524),(673,37480832969673354212917292),(674,76170481055921719178928181),(675,8523620431),(680,1040450275608043655),(685,1013427024415604872),(687,9298113876332685008950),(696,8523669551),(697,13503521126143398363185),(698,9445818456959042101453),(705,2109625634074866620704058733961234),(709,72846340952451042572828712),(713,31133566480214698580189191),(715,8523227183),(717,432397796801888332),(725,1153054010859233433),(733,1837521980522930254),(741,16980549684),(743,16443547700),(744,16443416628),(747,1139511322648936488),(757,29139474259987),(759,596753900130835802982527934599),(763,959364588171853876),(778,74357424381469327919071380),(788,4686035998007196393489),(798,218254266122244),(799,131956697178221),(800,213858904293420),(801,222652312633348),(802,3318039),(803,224851335888900),(804,1753300),(806,3252489),(807,3318025),(808,3350793),(809,37480832969669508069965873),(810,563003286044188704),(811,68723839295520),(812,3350799),(815,222656808927236),(818,387356300889464853),(819,140754468831411),(826,3350817),(828,3252517),(831,3252519),(834,269898737031286865930041360404),(835,216057927548972),(837,217707194990636),(838,21104030009139818081420627422470307865),(839,222105241501740),(842,76473007717344430653481012),(844,117110941868084),(846,1499308),(850,9335151509363248971948),(852,21104030014091880470053096371689832492),(854,69825498685473),(855,6912663599),(858,3318087),(859,9003038047446852862084),(860,220458121805900),(861,222657145061452),(862,217709342736460),(864,1801489334743498770),(865,1837518131762462738),(866,57181517045767),(867,1153060609002873019),(869,69826572460111),(870,3318097),(873,1824027674583752780),(874,3252585),(875,3318109),(876,1013428127484280985),(878,463918594066161671),(879,3318111),(880,572009935274688588),(881,9445872508950864920789),(884,14610384306913283522592),(885,1031422182813761588),(887,1783495277937418316),(890,1135024761089998908),(891,15301681193),(892,117110337732660),(893,562985690569449504),(896,38387527302856379923284012),(897,76473561182726933536538816),(898,62126769307665),(902,15053106167432971141196),(908,8301994201055266644008),(914,833201119059836952),(926,35737282355232),(927,1736791),(928,1085494519158644788),(929,55616233081580814924283944),(931,127008961380404),(932,140754468642868),(934,4612122914325856264217),(936,8389042221),(938,37782326469233576784699438),(939,16979255380),(940,9076766458802043297844),(941,38386936975519726260879436),(942,9445872499604612448308),(943,15053106176229601189969),(945,1040451374381850710),(946,120960574431365),(993,1031444175731146949),(1002,116560447070262),(1004,101166680678452),(1007,1071984270166614182),(1008,8523751527),(1009,117661972742198),(1010,117661972824128),(1015,10268893316),(1016,12953534636),(1017,1581228),(1019,1013430326977044532),(1022,1148550410090455176),(1023,139103321620620),(1025,119307280056404),(1026,119307280056406),(1028,68723839246356),(1029,135255031472281),(1030,563012082606710825),(1031,135802035273780),(1033,1139543212379906212),(1035,117108257234996),(1036,84122639433780),(1037,1153060609002873052),(1038,1368119),(1040,3320765255823988736044),(1041,139100570148916),(1042,8523395679932774555780),(1043,1153060609606778932),(1044,117108257235078),(1045,47832447131655),(1047,9076834030941080043654),(1048,8449577176787116400692),(1049,1080989265095893016),(1050,14967038156),(1051,534848132125929757002572013609),(1052,828746453001601064),(1054,1098979476430290996),(1055,1098995419348934708),(1056,76473450452709699157786676),(1058,123709488152729),(1063,139100503089204),(1065,84122639843460),(1070,7969952807728494854184),(1071,4612194982366664065072),(1072,1237047),(1073,16106987561),(1074,16980336855),(1075,8449437548705657290792),(1077,4169419059958408093734),(1078,572025878998425660),(1079,628949710585643652334887755968),(1085,68727060570157),(1087,15905824860),(1088,436871705521209361),(1089,563003285440045109),(1091,8892402627796626964589),(1092,4612064356533906350104),(1095,1098979476430422068),(1097,68726725288027),(1098,46732801245209),(1101,4686035997458447384661),(1103,463918594066292761),(1104,689131016531525672),(1105,13826097307),(1106,792728651904901160),(1107,68727060865116),(1108,29139205824517),(1109,1108004270018576479),(1113,1031445275444158597),(1114,14295687315),(1115,1153045214564909261),(1118,139102651064473),(1120,68727060471853),(1122,8302025743849005637831),(1124,15301746793),(1125,936845491261546632),(1126,16980295893),(1127,1148538862936686737),(1130,84122438541352),(1132,79167588868105),(1133,563003284902903825),(1134,74356280539203979342659716),(1136,382841706414252057),(1137,2535541388028047405901083754987552),(1144,436895898266763281),(1146,101166076862516),(1147,12953460881),(1148,140750441873553),(1149,123709353918617),(1150,140198000623656),(1151,574460400068223070638363279400),(1153,15435898921),(1158,1826943),(1159,124806919127092),(1160,309519165702374333741468598316),(1162,9076834030941080043657),(1165,76473819184913245789143092),(1166,74357498236005664011919492),(1168,131951059410985),(1169,1139534415213011092),(1170,1153045214161264733),(1171,1139548160047939757),(1172,2089132),(1175,1080989269122424916),(1176,5841613771736172951134364904988697),(1177,1958015),(1178,7969682573058819375249),(1179,9445881516150522314959),(1181,96216999362696),(1182,1098979476094623796),(1183,16980385985),(1184,382848854380298244),(1185,139104395894977),(1187,4685981958661636284457),(1188,8523620443),(1189,1837530776884428881),(1192,140197598732340),(1193,30238784561173),(1198,120960776315028),(1200,534848132125929757003377418293),(1201,139105000063189),(1205,14429610036),(1207,7933036797184355401780),(1208,139652339761278),(1209,69826572435535),(1210,572019282062991408),(1211,120960037585041),(1212,15089819488501457166344),(1213,117110337847348),(1214,626470506440724837014913581108),(1215,468430990457823264),(1218,3691192339),(1219,117660696887350),(1220,53330676416537),(1221,572010485097603104),(1225,2089024),(1226,1032256),(1228,563012080190791721),(1229,1581110),(1230,524342),(1232,14832804046),(1233,1581182),(1234,8744328710220390654032),(1235,972895730905170073),(1236,292764215503224854),(1239,1499262),(1240,382828510462550021),(1244,120960574341252),(1245,4575283472122811891761),(1246,1032246),(1249,454914145603756037),(1250,68726725025845),(1251,3099287203109908037636),(1257,9003038047446853337236),(1258,508960090381033489),(1259,4649007395824112115788),(1260,9445872497402301284404),(1262,68725651284027),(1263,277332119369372802053736595497),(1265,68726255427661),(1266,120960574431366),(1267,8892375604550803234868),(1268,68725986992188),(1272,828746454143213701),(1275,9076811514592278274198),(1276,127008090284167),(1277,2515249074903823188992562502352900),(1278,1153045214564819141),(1279,10000318516),(1280,563000535318634528),(1281,999896435129499790),(1285,436884899660742676),(1286,127008694263961),(1287,1108012516356251798),(1291,1040450275608019079),(1295,1108004270019043478),(1298,53330676359185),(1299,8449622214436684669076),(1302,562996687028002841),(1305,9335137996365948010660),(1306,1112490274037334068),(1307,8523620439),(1309,508960090515251217),(1311,972894627769155719),(1312,1130525566757953671),(1313,436871705521192977),(1314,1098998720098902164),(1315,887265758219247657),(1316,1099002018633785492),(1317,563003285440143392),(1321,68723839246372),(1322,1085480221950484616),(1326,990910129816936500),(1327,62128917061649),(1328,1108005919353659542),(1330,7969880750134456926341),(1332,1139548161054703709),(1334,9076770979995400216723),(1335,30829748465705265861550086),(1338,140203907227793),(1339,1040453574210543766),(1341,69521425955105635625517190),(1342,88859885128351824077979654),(1343,572025879736623164),(1345,5838921753),(1349,8302034750497363517593),(1350,7231862348606625349765),(1352,12483657775),(1353,69826371133527),(1354,140750441619496),(1362,972895729361297556),(1363,56631627399206),(1364,3173222816886496198680),(1369,27203708975708465048772612),(1370,139104396026081),(1374,9445872508401713119380),(1375,6912663593),(1376,55528894136325),(1377,1031445275242299525),(1379,140754468692020),(1382,562985691240636457),(1383,391843405828882440),(1386,1085487370991141009),(1388,13503584176538181550119),(1389,7969961814927749570612),(1390,47832447107097),(1394,125359091261492),(1395,1139548161054703841),(1398,1139534415213011140),(1399,1801492083522568210),(1400,68725651284013),(1401,123627312153226566145671193),(1402,1252047979100176402),(1403,8191327264454321799303),(1404,1108007568553926791),(1405,38386900045993434027507756),(1406,123709689569425),(1410,16980353230),(1417,8523276335),(1419,572019282331631695),(1422,1031424930250530868),(1423,1067476821644869837),(1424,1148550411634647206),(1426,37783101318059662709833774),(1428,68723436593172),(1429,28715419661567709145317420),(1430,972878684850667665),(1434,1842007985816510510),(1435,9999646744),(1436,37782252628212986168188974),(1437,117110270533684),(1438,68726725238869),(1439,135802035404852),(1443,69825901371471),(1444,123709488275664),(1445,382819713698390024),(1447,68726725271643),(1451,563003284097769497),(1452,30238046232583),(1453,391843405828792327),(1457,968391030222299286),(1459,240189082819664412155060797484),(1460,292766964819337257),(1463,391835709247488007),(1465,62126769250321),(1466,468412297619251205),(1468,68725584339004),(1469,15101305038),(1474,139102516609076),(1477,68726725025851),(1480,468400752277233669),(1481,7305658334849832984711),(1482,292763115857453076),(1483,29139809804293),(1484,1098981124422664244),(1487,82473305399348),(1489,132506252427473),(1490,16980353120),(1491,7895855035226115022873),(1492,972878684850552884),(1493,46732801286149),(1496,1148550410023346309),(1498,62126769381408),(1500,9482765964655509372982),(1502,9003096605238333579460),(1503,4169450606598088564777),(1504,15089684372816524361732),(1505,120956010930228),(1506,132506252222648),(1508,106115288473640),(1510,7932928698149116117127),(1511,3691192327),(1512,1819489987679658030),(1514,450567),(1515,120957957210257),(1516,138544975421525),(1518,62126769430560),(1521,1842018978516606982),(1523,8523751471),(1524,572025879736623157),(1528,69823350931503),(1540,508966138500735024),(1543,37782363340203724858834988),(1546,88255274473445787185610756),(1550,8818584112559428124822),(1557,139104597410011),(1560,436900846203306001),(1561,292756517445337105),(1563,139104127590583),(1582,15436906601),(1584,16108011625),(1595,508960088569225241),(1598,1499200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c00d8b970711 0x76a015c99b0037 0x22d43b2800d06c6 0x4dc09e80fb00b2) (w 0x30cc38984750306 0x97c02081ec80fb 0x2364389813b02ea 0x314063834102ee)) (q (w 0x60c34e821500fa 0x218a020c769058a 0x29ba03ec6f7039e 0x2f9c0c8886b00ba) (w 0xe2c3cb879304c2 0x23843b4812b02e2 0x2743c88ba500fa 0x1dec020878d00fa))) (q (q (w 0x6c003802b05ca 0xae038879b0f2a 0x1dec5ca804103dd 0x1c3ca8769061a) (w 0x1e3cc802b0036 0x41415d835b159d 0x60c1f7852a8037 0x1e003800e8057)) (q (w 0x1dec3f089430f2d 0x1e3c02b80710f36 0xf9c3ab400f800e 0x2672007c00f0083) (w 0x3e003800f157e 0x12bc2c78705005d 0x1c00781530306 0xe7425b402f87e6)))) (q (q (q (w 0x19fc1b9805f182a 0x193c32286b50cf2 0x13fc09e868f0d16 0x3203ec1830782) (w 0x1f0c56181fd15f2 0x137c14e832c815f 0x102419b80af0f26 0x177423a812110ca)) (q (w 0x1f406285c90ed2 0x54c20581830776 0x7442c5869c80fb 0x11d445a80a7001a) (w 0x14443b4879718ba 0x1022053c13d00b2 0x22d405380c5015e 0x31742ee847510ca))) (q (q (w 0x60c27a807d0ed2 0x3c01785c902a6 0x1c43cd8057000e 0xbc4668648805f) (w 0x1f613688ca805f 0x160a053c02712e1 0xf1a05bc51b0bd6 0x1da43c9812b00aa)) (q (w 0x2dc0c881e309ea 0x60c19382e50a36 0xbc0078007157e 0x2dc015878e816f) (w 0x1ec2015c02f001e 0x11d43da82ff176a 0x57405380090b92 0x3c017802b0306))))) (q (q (q (q (w 0x1dec49f8790801f 0xf42c98aa68057 0x10bc307402f81a2 0x15bc1e7838706da) (w 0x29c0bf88a8814f 0xda430685670a86 0x1b5c00e8ac10032 0x2f4459a86430d9a)) (q (w 0x70c4c28bd50782 0x48c1b782a30542 0x15bc1ab40198056 0x14c200ec04514fa) (w 0x19140018001021a 0x19dc60a83c10d1e 0xa82001c3c10c82 0x72001c00305ee))) (q (q (w 0x1a1c33e868f0d6a 0x102c00c8002803b 0x248c3c640038056 0xc022c0c50f22) (w 0x4e401d8aa68007 0x65400e86c5007a 0x114015840b0782 0x1c00780190006)) (q (w 0xfa4245860e8007 0x1834347856f0dbe 0x6647085710246 0xac20585710006) (w 0x1e3a001c007001e 0xf9c00c401d8eae 0x3c0158003003a 0x2ad43cb4003800e)))) (q (q (q (w 0x144c00787910f26 0xe00380030a2e 0x1e343b483130f25 0x645238aec8033) (w 0x6655f87910f1a 0x171c61b80550c09 0x1da45d287930256 0x190a01dc4f5157e)) (q (w 0x6440c9802f0bd6 0x23845ca868f0076 0x146c2b8801901a2 0x10e400e80198056) (w 0xc9c00182e50032 0xe003800f0056 0x1e6a003c15d0039 0x1c1f9800f804e))) (q (q (w 0x1e4a001c7990006 0x18241aa81eb0182 0x2792003c30d00ae 0x1c3cb82891342) (w 0x8fc0c08713049a 0xa841578057044e 0x1dec18687691626 0x7ac1ff89f8800f)) (q (w 0x13442e680c109de 0x66288830d1192 0x224c1a180050d81 0x6429284d71582) (w 0xabc10986d5000e 0xa8c1508b130316 0x15c1f9830d0ed2 0x18243c787950ef6)))))) (q (q (q (q (q (w 0x2d62002c2271652 0x2ca41a180bb04fa 0x17c2003c2a1055e 0x183c4a4845d0d52) (w 0x1400140198c1a 0x1d445ea8342800b 0x3340018b1305ea 0x88c51b899d000a)) (q (w 0x2672002c0250006 0x16002802f9506 0x1201dc0270f51 0x2bba002c00316ae) (w 0x84c1f9860f130a 0x1d44357878f00ae 0x144ce802505ea 0x88c01240058006))) (q (q (w 0x160178003000a 0x1201ec44b0e19 0x1a002c00316ae 0x762003c2271626) (w 0x1c34580010cfe 0x9459482271626 0x1e32000c003133a 0x1163c780078762)) (q (w 0x1e4420c846912b9 0x1e4202ac78f0f1a 0x152053c797008a 0x406280d1000a) (w 0x1563f080248003 0xcfa003c0070f21 0x1e5c3c780071136 0x2003c02500aa)))) (q (q (q (w 0x34401280a70fc2 0x140018001000e 0x2fa44de4001805e 0x41c3cb40079506) (w 0x1e44017c7950f36 0x1400080070432 0xfb418440558006 0x29e1f382f904e2)) (q (w 0x1e6c05bc2170f2d 0x1e44060c3e70076 0x140038055014e 0x1d8a003c0030002) (w 0x176404b846108ca 0x1e3424c8419026a 0x1c062878f0f2a 0xf44185405581a2))) (q (q (w 0x11a426484050c5e 0x1e3424c84191692 0xc2f686090f1e 0x13d40628001064e) (w 0x9400380d100aa 0x20240028791000e 0x1da2000c0030002 0x163c78acd09ce)) (q (w 0x14c003c5d900d9 0x22cc13f80e3001a 0x1e5c40687930b9a 0x1064002804508d2) (w 0xc00083f30f1e 0x11621a82ae800b 0x15605d81e5056d 0x89c5d584f3112a))))) (q (q (q (q (w 0x1e34516899d01a2 0x160018001000a 0x11617382f50089 0x1d4427980550545) (w 0x88c4ce4055972e 0x11402a40978f22 0x1e4404b84f30ea2 0x160008003000a)) (q (w 0xfbc32180610395 0x148c347868b0fc2 0x2f9c4608b6f1652 0x1562448972808b) (w 0x12bc121842b0765 0x2672030c05507ce 0x63204bc01b1012 0x27145f8820f0706))) (q (q (w 0x2f12053c2f90bea 0x29c3bd830d05c2 0x142578797012e 0x11204bc0030002) (w 0xa74498401b8036 0x19c431e85f30112 0x148c320868b164a 0x31c06680551182)) (q (w 0x1841408be717d2 0x1404b801b095e 0x1e4200dc0030002 0x16002801b146e) (w 0x14060801b804a 0x264c00180011332 0x142022c0050f36 0x1e6c3c8899305f2)))) (q (q (q (w 0x6c02280010006 0x5ec4c9401b800a 0x11400d879b0f22 0x1cb40018001000a) (w 0xe0fb86d88003 0x9ca002ca0d0001 0x47412e401b860a 0x2f24022c14d0226)) (q (w 0x18631585aa80a3 0x1e3a04bc80b0001 0x163c88795000a 0xb4c0a682590221) (w 0x46400040a78002 0x14602880008177 0x107c3bd862b0921 0x11a4075895c8183))) (q (q (w 0x1e4400080c7883e 0x33600283e70f1a 0x2068c0eb0001 0x1c643f780e390ba) (w 0x47c1b8814e81eb 0x106c1db882905a6 0x1da419a800081ff 0x409788888207)) (q (w 0xfcc0048799020f 0xa82086c0250206 0x4097829f0166 0x1c5c07583408167) (w 0x106c53b41118002 0x44c08887b28227 0xcbc308818508f6 0x58c11b82390482))))))) (q (q (q (q (q (q (w 0xadc5ea80b305e2 0x415c80fb0246 0x40c1f984f5019a 0x43427a8219021a) (w 0x13d4066810d146e 0x44620d8050821b 0x2ca090c0090f31 0x4343bd41098212)) (q (w 0x332098c9a30247 0x4e627a8131146e 0x17c42bd824f110d 0x170c15f843f1342) (w 0x1fbc0ab80c30b7a 0xa14294807311aa 0x82a039c00101d6 0x45e480730156))) (q (q (w 0x1ce09182850a52 0x2055c41b05bd 0x12bc039862d152a 0x4c430484f5019a) (w 0x1eca039c1230bda 0x4e4000809b0222 0xc3a04dc12300e6 0x5bc00087ef02ae)) (q (w 0x4e43d984750636 0x40758bc900e6 0x48c00081110246 0x3fc3b340738136) (w 0x4e403989870efe 0x1c940558001021a 0x40868073025e 0x1cc02b864900e7)))) (q (q (q (w 0x1dea039c4f5019a 0x243cc83f3020e 0x107c07a409b9346 0x26c01240c38f22) (w 0x33651b809b8206 0x17d430783830eb5 0x1dec1f982f90be6 0x243cc809b019a)) (q (w 0x26c51b80c2819b 0x1e3c00080cd1792 0x8643c2409b8c92 0x3360ae809a8187) (w 0x46407589610e1d 0x87c0618b470c52 0x1dec000812f0836 0x26c20580cd00e6))) (q (q (w 0x23542de845a819b 0x106c068814b0c2a 0x26c15c80fb0002 0x22f43bb40f580e6) (w 0x26c00080cd01ea 0x3442d88a48819b 0x1e04000841b012e 0x3d645e8000812f)) (q (w 0x3d4068854512b9 0xfcc15c8bd50166 0x1da404d80010836 0x25e04d80cd012e) (w 0x2ce04b80570135 0x1f843d286250515 0x336000879f083a 0x42c069865f07ed))))) (q (q (q (q (w 0x2f543cc80cd0cca 0x25c000812f0386 0x26c20580b3000a 0x1f845dc801a819b) (w 0x3343bb876f083a 0x102c05980050002 0x2694302401b8136 0xc2c1df87871482)) (q (w 0x2314263822906ca 0x211424c81a1087e 0x1d9c3c08789083a 0x4097801b0efa) (w 0x2cc002809700e6 0x102c012809b0816 0xe0c37040058136 0x27143b585f516f2))) (q (q (w 0x4097821f05f2 0x25c3bd809b0816 0x202200dc0050166 0x1ea41d583b50cca) (w 0x102c04b80050036 0x1e62002c09b00e2 0x402b801b917a 0x2ad43c840978136)) (q (w 0x1cc62e879918c2 0x183204bc097000a 0x1cc15b80c309ee 0x1e6c3b48097000a) (w 0x15a002c09b00e2 0x145e4809b0156 0x14404d40738002 0x14420e879080a3)))) (q (q (q (w 0x14039809b0002 0x15c20d80e2800b 0x4002811f05a6 0x201405340518136) (w 0x102c0288001000a 0x289438a40058136 0x142c00040518efa 0x27455f876a80af)) (q (w 0x2039c005059e 0x1405d81e116c6 0x154406f409780e6 0x78400081190002) (w 0x2cb204bc097000a 0x25c04e80510232 0x25e00281e10002 0x1e7c5d583eb03bd))) (q (q (w 0x1dbc3c08b690172 0x2e4a04dc0050002 0x2bd4058800d06c6 0x6d45b48bd10c8a) (w 0xadc279811913e2 0x1cc3b5877d00a2 0x26c04b841b013a 0x14000812f03c2)) (q (w 0x12c51f40518816 0x42ee811f105e 0x22d41ec800c8097 0x287c02583b714c2) (w 0x1442ee8001023e 0x78a025c79103c6 0x201402580010836 0x12e20580010096)))))) (q (q (q (q (q (w 0x107400281e11549 0x18ba028c0010096 0x1324263837507ae 0x211420e8071118a) (w 0x202a039c4990002 0x402580510bba 0x2c7c573807280a3 0x2904185837508da)) (q (w 0x211424c821d06c6 0x39c0068151023a 0x12c20e805101b6 0xd8c01a404b8002) (w 0x102c48180250ed2 0x240a01ac0050a22 0x408e8005142e 0x784552800080a3))) (q (q (w 0x8c4294073800a 0x1cc01a800100ae 0x8e00281e10096 0x1da43c6802d1551) (w 0x409780230836 0x8e002804b0816 0x204c0d981670475 0x444187990b8e)) (q (w 0x1bdc26882eb10c6 0x143c689030a22 0xb44058790805b 0x2fc5308375024e) (w 0x12c43189030dee 0x8c08f85dd000a 0x21941ba40358002 0x2fc441802d0f32)))) (q (q (q (w 0x1e3443189030dee 0x8c01a841b100a 0x14025840b0002 0x2afc00240238ef6) (w 0x269a016c7690f2a 0x26844dc403586ba 0x4645308a1f07b2 0x106c01685510bb2)) (q (w 0x28343c881e30002 0x8a016c001005a 0x75a016c02d061a 0x152c019841b0dc6) (w 0xce05f84d10c4e 0x340d780bd0f85 0x106c02880ef0b9a 0x2fc26885110002))) (q (q (w 0xb448188630dee 0x32c15b404b800a 0x1e444f48449067e 0xcc3cc8523021e) (w 0x144443189030dee 0x12c3c680010046 0x8c4cd8005005a 0xfcc00e87988047)) (q (w 0x1dfa019c023005b 0x8c000812f1112 0x63c05a404b87e6 0x4097880914a6) (w 0x12c3bd80051056 0x12e3b483f30066 0x268a028c0230f1d 0x1e5a02bc051146e))))) (q (q (q (q (w 0x15c3c8800100c2 0x1ce2e6813e80c3 0x1e4400284dd0f26 0x12c02b80610002) (w 0x1cfc028404b8066 0xb02025c04b00af 0x29143e1406188c2 0x28dc4d740978b9a)) (q (w 0x4fc3c880510096 0xdd204dc5cd0002 0x187c49b857508b2 0x10c04d8792813b) (w 0x12a019c033000a 0x72019c03318fa 0xcc02b40438046 0x10e1f980428067))) (q (q (w 0xaea025ca3700a1 0xbe419087690212 0xc54590877b036a 0x218c481804b0f36) (w 0x10c3cc805107e6 0xcc37b80050066 0x2b34060404b800a 0xcc021879910c6)) (q (w 0x40258791000a 0xc41bd80768087 0x23ec234855b012e 0xfcc401851101d6) (w 0x45c48185db09a2 0x1401980430ed2 0x1bdc000804b0f22 0x8c32480050066)))) (q (q (q (w 0x2c51a82e88003 0x106c40b81a505b2 0x32002c0011062 0x17642a8835d14da) (w 0x6e00d802c8017 0x22a011c6330e91 0x13c16840318002 0xce000811b0352)) (q (w 0x1be2021c7e10265 0x13e0d2804b85aa 0xe4413b84c11239 0x133c0fd81a705ba) (w 0x6942e785d909a2 0x258a028c00105aa 0x152c24d8a330b7e 0x1c41884057834a))) (q (q (w 0x1de00080090e62 0x1e62045c2d51709 0x8a02bc00100ae 0x8e000832700e2) (w 0x39413f8007013d 0x12bc49184670832 0x1e5c00480250046 0x22c3bd40078002)) (q (w 0x43cc8057000e 0x4319875c800f 0x24003878e8047 0xc9c04140078f32) (w 0x2ba02bc001056a 0xcf422b85f70b7a 0x40b5886508ea 0xd1c0fe83968107)))))))) (q (q (q (q (q (q (q (w 0x20c0d587f28117 0x6c00080570ef6 0x1a72003c0070f32 0x6e000828d0dd6) (w 0x341ff81fd00a5 0x15e00080e501f2 0x18140d582a71235 0x6c02b847502da)) (q (w 0x17742e7854b0256 0x43cc80070ed2 0x943a3879505b6 0x43cc8009000e) (w 0x25ac0454007805a 0xb62ec8a0e8037 0x1c242d683d500c1 0xcf45cc862904de))) (q (q (w 0x1cdc30685650ade 0x10c402940578002 0x28d40a18375001a 0x106c52e80539062) (w 0x20e40b82d9000a 0x58424d81c500ae 0x40d280070b9e 0x11ec4b5825680af)) (q (w 0x1ce43f0860f0e6e 0x1fc029408b8002 0xb64002841b14ba 0x173c02b808b102e) (w 0x12bc3188001034a 0x1630480070bda 0x40d285cf0105 0xe9a029c00100fe)))) (q (q (q (w 0x1e3c029872b000a 0x40d2804b0002 0x1cc3964005946e 0x32002c0050f22) (w 0x183c23d8af702d6 0x14e000841b102e 0x4642d2811314f5 0x159429984e515ee)) (q (w 0x18342f8805308f6 0x20c440b85cf0c1e 0x4003841b08a2 0x2afc22e87c880a7) (w 0x11ec23f82f3052e 0x183c30685f10bea 0x1c20d84511062 0x143c780530002))) (q (q (w 0x17b430484af0c62 0x1ee2029c77b000e 0x15e0008abf01ee 0x3405e800b0f85) (w 0x20c4176841b0aa2 0x21ba005c0570002 0x289c1ba860f08f6 0x2c3d5841f0fee)) (q (w 0x1430480070bda 0x2e0008053102e 0x1502029c001173d 0xb2423882f309e6) (w 0x163c02bc60d157e 0x289c3fb83750736 0x4003841f102e 0xbcc59285a080e7))))) (q (q (q (q (w 0x15b4130832b00f2 0x183402b847b090e 0x1cc31788630c1e 0xdd41cd86090bda) (w 0x107c40b8a270fee 0x40038a370f22 0x1cb4002800b0ef6 0x2e0008316800b)) (q (w 0x23f43cd4005800a 0x2b5202bc0050002 0x3403487fd14aa 0x29d403787ef00a6) (w 0x14e00084a5102e 0x4078877b03ba 0x185c1ca892880df 0x174c03084ad0b0a))) (q (q (w 0x289400987130f2a 0x1dec03786350f2e 0x3c440b85ed0f36 0x1402b8025095e) (w 0x1e42002c001000e 0x163968005018e 0x2544467817900f9 0x15e000833d08d2)) (q (w 0x26240c1847100f5 0x13e000804e80df 0x2d1c027806f0ef5 0x943c881610f2a) (w 0x1be3cb80070f1e 0x1e5409980510ef5 0x1e3c00385ed0f22 0x94037858f0fc2)))) (q (q (q (w 0x151c03d898880a3 0x9e2037c18308e2 0x4025407385aa 0x14602880048097) (w 0x2d6c03dc3ef138d 0x60c505813b0022 0x1dec03ec001020a 0x14028804f07e6)) (q (w 0x3dc3c7404f8f22 0x2a0c000804f00a3 0x2bf402b404f800a 0x24c3894057894a) (w 0x20e3cd805780ae 0x1cf432b87010c1d 0x13d437d80250117 0x2d22049c0070332))) (q (q (w 0x1e3c389879107ba 0x1eea04bc18302fe 0x60c04b87b101ee 0x24e5da80010126) (w 0x1e4204bc06d0049 0x60c028c00100a2 0x24e002804f0126 0x1bec34583ef0c79)) (q (w 0x26a432b80110112 0x1454180928137 0x27e1be848c8127 0x1e3c4d0801b07f5) (w 0x2184016401b8002 0x13c3c781990036 0xef42c4821a8037 0x2640ac8361010a)))))) (q (q (q (q (q (w 0x27940b9849d07a6 0xcf4234806102de 0x1d043f940618002 0x227c3cb877b0f2a) (w 0xe141ac40a78002 0x2ae206848315ba 0x6ec1d4807b159d 0x18456e892111b2)) (q (w 0x163c1f987950f22 0x29c02a80ab0a46 0x4003889f07da 0x1400d8093009e) (w 0x1cb2002c093132a 0x42e78769107e 0x13e0008b3a8037 0x1400d40558e5a))) (q (q (w 0x1600287688037 0x4165833d10cd 0x2d1c314871280c3 0x94028877b0066) (w 0x46c003878f0f2a 0xce000833d0d32 0x94000811b00d9 0xce00280330f2e)) (q (w 0x1b654986570d19 0x1e5403689290f35 0xcf414686eb0236 0xcc003804d0df6) (w 0x400d800500c2 0x56418e821a800f 0x4234833d02de 0x419e828d0dd6)))) (q (q (q (w 0x1dec00280070f22 0x1600080050d32 0x42e78a6906f1 0x1e2a58a330b7e) (w 0x1cb200dc5370be1 0x23d2019c00105b2 0xce0008033034a 0x8ca00dc0010035)) (q (w 0x1862f685f514fe 0x1cb2036c00111e9 0x2d1c4ef40338066 0x2774306857115e2) (w 0x1e643c68449004a 0x1ee3ca80050b1e 0x22c22a84b310fd 0x183c30684710aca))) (q (q (w 0x427a858f000a 0x24e43f8bbc8117 0x22c3d48245011a 0x1e6425785cf00f6) (w 0xcc3b48001000a 0x2ae499897c814f 0xac2057c0050f19 0x421f80e903ea)) (q (w 0x168c0a3896e8163 0x10b42de86670c2a 0x3a45cc83790562 0x408c854b0b9e) (w 0x42a585cf0162 0x25dc56a82748163 0x2ce00080e917ae 0xdd42f784a91405))))) (q (q (q (q (w 0x24403480b308ee 0x25ac05881ad001a 0x2afc38e81191856 0x4512854b0b9e) (w 0x9400080050156 0xcc0538769015e 0x92034c005004e 0x1ee3cc807b0116)) (q (w 0x3a44118bcd0019 0x6f40f880590002 0x3a408a408b9206 0x28943f7871d12d6) (w 0x1a92045c0010116 0xa4c053c97d0afa 0x62c0d581ad0116 0x173c03d854b00da))) (q (q (w 0x45203dc001000a 0x22e00080e91046 0xcc034807b0ed1 0x234224809280d3) (w 0x12bc00285cf0f32 0x1a43c7407b8002 0x2c142a580a680d3 0x1cdc05f874100f6)) (q (w 0x1ca43978731157e 0xcc00285cf00d2 0x277422e40698002 0x1ee22485f10c1a) (w 0x11c417980190f2d 0x14431879900c2 0x5041ba4061804a 0x1c0c4ec897709c6)))) (q (q (q (w 0x134456380e90b9e 0x30740e3408d8002 0x2c1404c84a906ba 0x23626885d9011a) (w 0x2afc38f87c90116 0x18425780270c66 0x1a41938005144a 0x25a049c1190066)) (q (w 0x24c389808b011a 0x18cc0308a250232 0x1a40028027095e 0x19243968033064e) (w 0x752019c769000a 0x3c43bf40618002 0x8f2034c0010e62 0xce39680330002))) (q (q (w 0x1922046c523128d 0x25e2058093800a 0x25e42dd40338066 0x81c1df8059097e) (w 0xc0c2b281b50b5a 0x944318860d056e 0x9c257832f000e 0x126c0d28183064e)) (q (w 0x29e0008005015e 0x424d81a5000d 0x195452589d6800f 0x29c00387d30e9a) (w 0x60c0028027015e 0x1dac003855e814f 0x1c3bb40ab800a 0x29c3b580ab0036))))))) (q (q (q (q (q (q (w 0x126c0d28033000a 0x2a0c3ea40a78002 0x6f418185728157 0x60c19782b70c1a) (w 0x1400740b18dfe 0x26c406b80b1016b 0x163c0c180af03d2 0xcc00280ab014e)) (q (w 0xc0c01b89408173 0x111c2a581f50942 0x1dac2e7843f0abe 0x1d5201bc001000a) (w 0x262c39e87771496 0x2ee0c184bb090a 0x7d40068af91609 0xaa440782ad035a))) (q (q (w 0x3144b580bb0a96 0x12fc23d8485002a 0x1db44d880370976 0xb8c05c876b0756) (w 0x60c19385cf014e 0x1401980ab025e 0x12a40ff40378002 0x16e42ab80f306ea)) (q (w 0x2194413870313b2 0x400285cf12d6 0x17c2b38266814f 0x18f434d89790392) (w 0x1bbc36985bb0cfe 0x183c30682b70606 0x99a055c221088e 0x2f8c064894b0d36)))) (q (q (q (w 0x12fc24280150146 0x88408080ab0976 0xae419689850b2e 0x560c1832f1316) (w 0x1405780270f36 0xcbc13080b08147 0x31dc3e840ab8306 0x7a44d880d70156)) (q (w 0x1401380af0146 0xcc01b87690306 0x12400080a4806f 0xb541428205041a) (w 0x12600081a50936 0x12ec25f847f013d 0x279c3f9409f8606 0x6943c482d5121e))) (q (q (w 0x1e00380010936 0x28e01b80af0892 0x126c051801b000d 0x401b80af034a) (w 0x27ec3778c30800f 0x7a44408a4304fa 0xc0c55981368147 0xab406286ad1362)) (q (w 0x7d440d862705c6 0x11042238bd90a96 0x2bc09785cf087e 0x1e00080070066) (w 0x12341c0895307f9 0x17c404f89490a8e 0x163c26a87990372 0x1e0038033015e))))) (q (q (q (q (w 0x1fc2052c0370ef5 0x210431381ab0d8e 0x40028007014a 0x1fca003c769016a) (w 0x29600088f70532 0x33c31e8b750785 0x1af43c285910b2a 0x25243f0860d179e)) (q (w 0x17c429d86cb130a 0x1e2c11687890f0e 0x40028027095e 0x18b400080728157) (w 0x1c05780ab095e 0xcc0028027006e 0x28e4d880a280e7 0x1af40678b750c79))) (q (q (w 0x1e5c291853b0b2a 0x25243068547179e 0x2f643cc85f1130a 0x1cc0198007015e) (w 0x214296823480e7 0x9c39187f30356 0x23e41998001000a 0x1f4c12289d50e46)) (q (w 0x18b405580730fa2 0x2bc0038037095e 0x1ce0028033004e 0x143f28633014d) (w 0x24545d3813c810b 0x109c02c8179008e 0x23fc0e684cf0406 0x694002812f095e)))) (q (q (q (w 0x86c13589ff0002 0xa441478927008f 0xaac59f80c50b82 0x10fc04282d50552) (w 0x9c09784af0b9e 0x40d283e7000a 0x27fc0cf800c80b3 0x25ac0bc8427069e)) (q (w 0x27540428711160a 0x4bc25787e50f0e 0x40d28005004e 0xcdc18f8046814f) (w 0x314148828f07fa 0xaa41558b3f121e 0x173c02c80a705aa 0x11e00081a507ce))) (q (q (w 0x25ac2dc883503fd 0x2143008557035a 0x173c3f286330e06 0x28a02cc001000a) (w 0x21622384410302 0x214051c0a50e25 0x9c21f80590bda 0x166257812f000a)) (q (w 0x1e5c4ea80a30ef5 0xdc003804700b2 0x940398033015e 0x1e3b480af07ce) (w 0x1f62019c0010555 0x415440378002 0x166000833c808f 0x172a039c00101d9)))))) (q (q (q (q (q (w 0x42e840858002 0x29600085ce8147 0x66a053c0010519 0x40d540ab8002) (w 0x2d600088188163 0x20f205cc001111d 0x417640bb8002 0x306000896a817b)) (q (w 0x362061c00115c9 0x401f40c58002 0x326000897a807f 0x2b6a065c0011279) (w 0x43a440cd8002 0x3460008b3e819f 0x352069c0011639 0x448d40d58002))) (q (q (w 0x366000884e81af 0x208a06dc00113fd 0x407b40df8002 0x3960008b3681c7) (w 0x1a52073c0010689 0x408d40eb8002 0x3be000845481db 0x1d02079c00108ad)) (q (w 0x434c40f58002 0x3e600087f681ef 0x3a207dc0010599 0x440b40e98002) (w 0x40e0008bc281ff 0x3c2083c0010349 0x416c40f18002 0x42e00082d48213)))) (q (q (q (w 0x68a086c00105ad 0x4070410f8002 0x136000804c81c3 0x672088c0010595) (w 0x43ac41158002 0x46e00083ac822f 0x2ea208ec0011071 0x413d41238002)) (q (w 0x37600080dc824f 0x17da098c0010bad 0x409641338002 0x4de00082ee825b) (w 0xf2209cc0010825 0x40fc413d8002 0x1fe000807e827f 0x1e42000c00109d9))) (q (q (w 0x3a449a4141800e 0xc60188a908287 0x183417982fb09c1 0x20820a2c2c90c1e) (w 0x2e2c1ba844d0062 0x15341d285f1167a 0x3bc238860f0a66 0x14052860d0aca)) (q (w 0x176405f80f509a2 0x27dc07588248063 0x107426881190932 0x1e6205fc0350bb2) (w 0x3be0a080eb956a 0x143c6889b0035 0x126c083840b000e 0x66200dc15d01de))))) (q (q (q (q (w 0x3ac002878d0062 0x24c0ae81410036 0x6c024877a8037 0x3d43f94031957e) (w 0x6c018877b0f2a 0x99406d401b8f2e 0x6c3b44031808e 0x126455860e8037)) (q (w 0x3be3ca87e10035 0x18342b2881d0a0d 0x3bc26885d9099e 0xae015879881eb) (w 0x2fa083c091048d 0x102c003872d100a 0x99409b40bf8282 0x2fc07741378932))) (q (q (w 0x4dc0a040bf8f32 0x3bc05f812f05c6 0x2d2a05fc32701ea 0x2fc01540ef81fa) (w 0x2343ca4007800e 0x228a046c01b01ea 0x34014835301ce 0xd8c1ae8b7b01b6)) (q (w 0x6d428780c109a2 0x13443068565056e 0x50404680070bb2 0x1e049801b0b1e) (w 0x1c01d83e7004a 0x252003c769000a 0x40c0068129020e 0x5e4432846f15fa)))) (q (q (q (w 0x1a00dc4990182 0x2c434e40298236 0x27c2f8408d8172 0x29407d808c8127) (w 0x122046c72d000e 0x1421380070bba 0x1c046812b025e 0x1e5a002c40b004a)) (q (w 0xcba002c00501d6 0x984003808d809a 0x24a002c0050052 0x3a405d40938892) (w 0x1354049873301f6 0x13405786fb014a 0xeba049c029000e 0xa4003809304c2))) (q (q (w 0x4f40df865e8127 0xa400380ed0f72 0x292c3698654812b 0x24c4d880ab012a) (w 0x1cf4345868f0cf2 0x13426a86fb0cae 0x24e0148007015e 0x34c07d88dd1515)) (q (w 0x243400385dd014e 0x1c05280fb01ba 0x512049c0930e5a 0x2ac347865f037e) (w 0x13544d8868b0cf2 0x24c39e86570df6 0xa4003804d015e 0x1c01480ed1206))))))))) (q (q (q (q (q (q (q (w 0x148c02e865e812b 0x19e4055809504c2 0x1cf44d8868b0d1e 0x135404986fb0cae) (w 0xa400380af009a 0x25c3c7800502ba 0x1df4078872e800b 0xc34002877a8053)) (q (w 0x56c0564005800e 0x4a4048806b02fa 0x341528268800f 0x18a43848287000e) (w 0x304307854708f6 0x1e6405181090e72 0x1e5401a89d2800f 0x1420d80ff0146))) (q (q (w 0xd341d0883680bb 0x2f403f841b0232 0x14051800705c6 0x1c45e872c800f) (w 0x46453286b6800f 0x28c07f80bd0836 0x1c396806b800a 0x2c144bb8374800f)) (q (w 0x43c3a1409390ca 0x46403680c101d2 0x1c3c6406d8212 0x14543c240078f1e) (w 0x1044084811306a2 0x106c08c806b106a 0x1df43bf872b00fe 0x1400387830272)))) (q (q (q (w 0xfc0378798800f 0x143c9406b800a 0x194c4dd84be80df 0x1fe0c1806f09b6) (w 0x1f7c132823b0219 0x159403f851118ba 0x18342a381b508f6 0xcbc4a482b70c1e)) (q (w 0x3cc00283370306 0x1da403585ed0182 0x5c35c406b800e 0x2bbc34986590c8e) (w 0x60c01f83f10d86 0x8843078303000a 0x26142cb89490202 0x5e4c482b9065a))) (q (q (w 0x1db2035c06b0f19 0x1c0c1806b002e 0x32003c7910ef6 0x7ac05d4017823a) (w 0x15401f8111025a 0x1e3402ac0050146 0x4c434e4007800e 0x1e44003878e80d7)) (q (w 0x21ec5c58018800f 0x1dc3cc40198a6a 0x163c41987350032 0x1f8402e4077800a) (w 0x10a02ec00700ee 0x1da40028043807e 0x24ea02ec00700ba 0x51c192817d02d2))))) (q (q (q (q (w 0x22c0a184a90132 0x2d40498abd0182 0x182408c80190f4e 0x163c4978a5f0e2a) (w 0x1cba03bc0050f42 0x1743b580770086 0x1c304858f0c66 0x33c3cc4043800a)) (q (w 0x143d6851d0032 0x163c31980430f3a 0x30a021c0070c12 0x8c3de88a7087e) (w 0x182402187b70f3e 0x1dec00280070b1e 0x8c02a87908047 0x1e8c13080008087))) (q (q (w 0x602687e1065e 0xb1c0e987e10f45 0x1cbc01f81110256 0x10c3be879f0002) (w 0x8c05380070bba 0x13c3984001800a 0x1ac00c87b28087 0x1eac28e8043007e)) (q (w 0x43bf879d0f5a 0x600280070046 0x352003c06d0e59 0x2e4415e81f30072) (w 0x5142a38685036e 0x2afc22485f10152 0xdd423b80b28033 0x22c0a18289028e)))) (q (q (q (w 0x30408c87130f2a 0x1e5c512879910ca 0x21c081808e8047 0x21941448375160a) (w 0x8c39c87090e6e 0x289455f80190f32 0x14003800107e6 0x1bdc00340198ed2)) (q (w 0x1e3c880050032 0x39455e802d1609 0x1e6408c80050f2a 0x163c31987e100f6) (w 0x44a480070c12 0x30c2003c7910e5a 0x543b44019890a 0x1c3c88005007e))) (q (q (w 0x18f2003c77b0002 0x270c4f186ef179e 0x124c00b4015930a 0x1cb408f811701d2) (w 0x4b408885dd0c12 0x17d417988e2802f 0x1cb2011c4490df6 0x1214011879901b2)) (q (w 0x1344c5873d0c1e 0xdc34e4017802e 0x4b408880c1001a 0x400b803f0047) (w 0x1dec3c88005000e 0x43c02340018f1e 0x4543f94007801a 0xb600080178096)))))) (q (q (q (q (q (w 0x1e32003c0db000d 0xfc005402d805a 0xb400280010017 0x54307402d8f22) (w 0x17c19d40158892 0x16ec377897900b6 0x275451d88f10032 0x4a402440198302)) (q (w 0x45401b80d1001a 0x109c08580c10fe6 0x401683f301e2 0x1e44002800a805b) (w 0x98c0778bc08017 0x19d4579818900c6 0x201bc36d0d7a 0x5a005c02d0016))) (q (q (w 0x2c03487ab007e 0x5e0028001064e 0x1fcc00c88a50e2d 0xc1c3d880070866) (w 0x9e43cc862701be 0x1eb400b879d002a 0x1a43d5803f0216 0x1400083270016)) (q (w 0x28dc0058001130e 0x44405380c88003 0x600087908017 0x5620e81090089) (w 0x228200bc4e70001 0x3a40918af7019a 0x1cba00cc41d0212 0x14fc2f8844d01c6)))) (q (q (q (w 0xe643cc402d8002 0x278c2cd40398002 0x183c1d28001095e 0x1e32022c06f0c1a) (w 0x116000804501c6 0xe2023c0510f19 0x74c2694039808a 0x34092829501ae)) (q (w 0x44409681310196 0x1404280a70bba 0x1260118776808b 0x30a01cc0390f1d) (w 0x1e5a025c00508d2 0x1043cc40398072 0x4cc11781b08083 0x12c000404f827e))) (q (q (w 0x28c027817280a3 0x1e32027c00500b2 0xe601c83e700a2 0x843ff40518fc2) (w 0x1e5409a8073106e 0x107400a811900a2 0x1cb40008499064e 0x17d200ac7990f1e)) (q (w 0x86000860f124a 0xf8200cc0190001 0x14d405087c1006a 0x133445b8bbf003e) (w 0x64130832f00f2 0x183c2b682fb08f6 0x1f84464860d0042 0x107401c858f095e))))) (q (q (q (q (w 0x17b431780050002 0x182419380390b1e 0x1e7420f84c88033 0xbcc17d843f181e) (w 0x17c42b6856b08f6 0x14d4306860f0dea 0x18bc00080190f5a 0xe42c780150bda)) (q (w 0x660028609064e 0x15ac17982fb1655 0x17cc016860f0ada 0x1cd429a85f10c1a) (w 0xe400a80190e62 0x1cb406c8015800a 0x3ec00180008033 0xbcc17d82828007))) (q (q (w 0x1e7437a85f10c1a 0xe43d680430a6a 0x1400c8799002a 0x15b42b58b38803f) (w 0x18342f9872f088a 0x14d401680170be2 0x1e6400f80030e6a 0x1401c80150032)) (q (w 0x2a344fe83488007 0x93406d800d021e 0x126406087cb02f2 0x18bc39080e30fc2) (w 0xc9c2c780010c12 0x14001803916e6 0x182400d8712802b 0xe45b983270002)))) (q (q (q (w 0x8aa00ac003002a 0x3457e81b10122 0x38408188650062 0x12bc3898ba50932) (w 0x2dcc3ca80050002 0xb8c01c80510f32 0xc9c001812f002a 0x122c31f8b4e8007)) (q (w 0x15ac43684290dce 0x1f84307860d0ada 0xe42c78001095e 0x122001c0050006) (w 0xe45da82b5008a 0xa006c003009a 0x244402340158046 0x21ec179873d00de))) (q (q (w 0x148c13089750662 0xe400084af002a 0x1e3c0068003009a 0xaa006c77b0007) (w 0x5600084af0006 0x99408580c1000d 0x343ca80010932 0xc030400780a2)) (q (w 0x2cf40c98036801b 0xc00084af13c6 0x542918535162e 0x425780470072) (w 0x1da4003806f001a 0x1c0018c7c800f 0x1e02080038f1e 0x15b457d837f09b5))))))) (q (q (q (q (q (w 0x183430782f305f6 0xc29a851d0be6 0x143c980070072 0xf9c02587a0801b) (w 0x5600280030002 0x41f3804b0051 0x2a0c00140178006 0x6402587e28033)) (q (w 0xc2058001002e 0xc343f24001801a 0xc205800b002f 0x13a00cc001001a) (w 0x342058017014e 0x54453843f0002 0xe400380030032 0x484001c0250003))) (q (q (w 0x2082003c001001e 0x36221803d04b6 0x3425d8a0116cd 0x195c4bf839d11b6) (w 0x1fba006c1850a26 0x1d411881490102 0x1e44093800d0e26 0x1cb43cd8109018e)) (q (w 0xf9c01d8059000e 0x3e000800300de 0x1944326803d0dd1 0x4ec008800d00ce) (w 0x4140c1839d12fe 0x1e5a006c5130dba 0x1e6c3c882170106 0x3c3b48001001a)))) (q (q (q (w 0x1bc00383e70076 0x2c003c0010006 0xf9c01187b48017 0x1c005803b004e) (w 0x43cd40078002 0x2c19181268017 0x15c017400d8e5a 0x243cc8001004e)) (q (w 0x1c03e8791004e 0xc005802707e6 0xca003c769001a 0x9c18c80a3022a) (w 0x1c08880a70016 0xc5400540078ef6 0x401d4007800e 0x3e0298712801b))) (q (q (w 0x3c0038a250ef5 0x2c3cb872d001a 0x3e00583150f22 0x3e43cb8ba30139) (w 0x2c00784af1006 0x26a007c00d0e5a 0x1c01f81050306 0x2e440624011800a)) (q (w 0x1c521888104be 0x460088992802b 0x1402c80a313a5 0x5c5d886b6802f) (w 0x16404480150e26 0x1da4186877b009a 0x1bdc21287990022 0x4bc038801d004a))))) (q (q (q (w 0x1e5c00580a3001e 0x400380050f22 0x3c05b800a801f 0x192007c0010076) (w 0x2b645ee81f30a3e 0x1aec32886ff0aee 0x224c60483c50ebe 0x1e4c31f885f07ca)) (q (w 0x1e64130858f0026 0x148c3c880030012 0x1da40028001000e 0x2ed40074003801e) (w 0xec0038003009a 0xe006804b0002 0x1c002803f0771 0x2343b440058002))) (q (q (w 0x3c13080251506 0xe00380010006 0x3dc3bd400780c2 0x2a0c00240038006) (w 0xea002c769000e 0xe00280010006 0x4001804b0075 0x9c005400187e6)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h94 h95 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1035,(R Z2164 u105 105),(R Z3207 u94 94)⟩,⟨(R u78 Z284 78),Z1224,Z2387,Z3503⟩,⟨Z520,(R Z1524 u14 14),Z2626,Z3825⟩,⟨Z795,(R u37 Z1911 37),Z2841,Z4070⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1078 21),(R (R Z2270 u100 100) u124 124),Z3299⟩,⟨Z353,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2420,Z3602⟩,⟨(R u79 Z550 79),(R u95 (R u79 Z1598 79) 95),(R u60 Z2662 60),Z3916⟩,⟨Z922,(R u37 Z1961 37),(R (R Z2885 u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),Z2330,Z3323⟩,⟨(R u65 Z449 65),(R u95 Z1372 95),Z2467,Z3668⟩,⟨Z601,Z1755,Z2771,Z4019⟩,⟨Z953,Z2019,(R u121 Z2941 121),Z4141⟩⟩,⟨⟨Z155,Z1200,(R u78 Z2362 78),Z3422⟩,⟨(R u78 Z491 78),(R Z1444 u124 124),(R (R Z2567 u58 58) u178 178),Z3752⟩,⟨(R u78 Z654 78),Z1810,(R Z2803 u117 117),Z4046⟩,⟨Z989,(R Z2060 u100 100),(R u121 Z3137 121),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1039,(R Z2168 u105 105),Z3211⟩,⟨(R u78 Z290 78),Z1228,Z2399,Z3519⟩,⟨Z532,(R u95 Z1583 95),Z2643,Z3895⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1932 101),Z2851,Z4077⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1085 21),(R u37 Z2278 37),Z3306⟩,⟨(R Z401 u80 80),(R Z1335 u94 94),(R u79 Z2426 79),Z3633⟩,⟨(R u79 Z556 79),Z1620,Z2677,Z3924⟩,⟨Z926,(R Z1983 u167 167),Z2908,Z4123⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),Z2341,Z3328⟩,⟨Z463,Z1421,(R Z2484 u80 80),Z3691⟩,⟨(R Z612 u80 80),(R (R Z1759 u97 97) u100 100),(R Z2778 u53 53),Z4025⟩,⟨(R Z959 u17 17),Z2031,(R u121 Z2978 121),Z4150⟩⟩,⟨⟨Z172,Z1206,(R u78 Z2368 78),Z3430⟩,⟨(R u78 Z497 78),(R u95 (R u85 Z1487 85) 95),Z2588,Z3795⟩,⟨(R u78 Z706 78),(R u37 Z1875 37),Z2813,(R (R Z4053 u36 36) u100 100)⟩,⟨Z995,(R u57 (R u41 Z2070 41) 57),(R u121 Z3150 121),Z995⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1050 21),(R Z2218 u105 105),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u79 Z331 79),(R u121 Z1271 121),Z2411,Z3525⟩,⟨Z541,(R u95 (R u79 Z1587 79) 95),Z2647,Z3903⟩,⟨Z898,(R u101 Z1937 101),Z2860,(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1109 85),(R u101 Z2304 101),(R Z3313 u124 124)⟩,⟨Z406,(R Z1339 u94 94),Z2437,Z3641⟩,⟨Z566,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2699 u100 100) u124 124),Z3930⟩,⟨(R Z932 u81 81),(R u101 Z1988 101),(R u121 Z2930 121),Z4129⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R Z2352 u14 14),Z3359⟩,⟨Z475,Z1426,(R u121 Z2516 121),Z3697⟩,⟨(R Z616 u80 80),Z1765,Z2793,Z4033⟩,⟨Z970,Z2045,(R u121 Z2982 121),Z4164⟩⟩,⟨⟨Z179,Z1216,Z2372,Z3469⟩,⟨Z501,Z1501,Z2592,Z3814⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 Z1891 101),Z2824,Z4057⟩,⟨(R (R Z1013 u28 28) u148 148),(R u41 (R Z2086 u33 33) 41),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1066 85),Z2250,Z3292⟩,⟨(R u79 Z335 79),(R Z1282 u81 81),(R u79 Z2415 79),Z3548⟩,⟨(R u79 Z545 79),(R u95 Z1592 95),Z2654,Z3909⟩,⟨(R Z906 u17 17),Z1957,Z2875,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1130 21),(R u101 Z2317 101),Z3318⟩,⟨(R u65 Z434 65),(R (R (R (R (R Z1364 u25 25) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1729,Z2766,Z3936⟩,⟨Z943,(R u101 Z1998 101),(R u121 Z2935 121),Z4134⟩⟩,⟨⟨Z141,Z1194,Z2356,Z3390⟩,⟨(R Z484 u14 14),Z1434,Z2560,Z3742⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1788 u33 33) u36 36),Z2797,Z4039⟩,⟨Z981,Z2052,(R u121 Z3039 121),Z981⟩⟩,⟨⟨(R Z191 u100 100),Z1220,Z2376,Z3491⟩,⟨Z505,Z1513,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3820⟩,⟨(R u95 (R u79 Z764 79) 95),(R u37 Z1906 37),Z2837,Z4064⟩,⟨Z1020,(R u41 Z2126 41),Z3186,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1036,(R Z2165 u105 105),(R Z3208 u94 94)⟩,⟨Z285,Z1225,Z2388,Z3505⟩,⟨Z521,(R Z1526 u14 14),Z2630,Z3854⟩,⟨Z796,(R u37 Z1913 37),Z2842,Z4071⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1080 21),(R (R Z2273 u100 100) u124 124),Z3300⟩,⟨Z372,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3603⟩,⟨(R u79 Z551 79),(R u95 (R u79 Z1599 79) 95),(R u60 Z2665 60),Z3917⟩,⟨Z923,(R u37 Z1969 37),Z2902,Z4117⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1154 u31 31) u151 151),Z2332,Z3325⟩,⟨(R Z455 u105 105),(R u95 Z1373 95),Z2478,Z3670⟩,⟨Z606,Z1756,(R Z2775 u53 53),(R (R Z4022 u36 36) u100 100)⟩,⟨Z954,Z2020,(R u121 Z2943 121),Z4144⟩⟩,⟨⟨Z158,Z1201,(R u78 Z2365 78),Z3424⟩,⟨(R u78 Z492 78),(R Z1445 u124 124),Z2580,Z3755⟩,⟨(R u79 Z657 79),Z1811,(R Z2804 u117 117),Z4048⟩,⟨Z990,(R Z2062 u100 100),(R u121 Z3138 121),Z990⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1040,Z2170,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u78 Z293 78),Z1231,(R Z2404 u15 15),Z3521⟩,⟨(R Z534 u15 15),(R u95 Z1584 95),Z2644,Z3900⟩,⟨Z883,(R u101 Z1933 101),(R Z2855 u117 117),Z4078⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1103 85),(R u41 (R u37 Z2281 37) 41),Z3310⟩,⟨(R Z403 u80 80),(R Z1336 u94 94),(R u79 Z2427 79),Z3635⟩,⟨(R u79 Z557 79),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2680,Z3925⟩,⟨Z927,(R u101 Z1985 101),Z2909,Z4124⟩⟩,⟨⟨(R u65 Z118 65),(R u95 (R u85 Z1166 85) 95),Z2343,Z3351⟩,⟨Z469,Z1422,(R Z2485 u80 80),Z3692⟩,⟨(R Z613 u80 80),(R (R Z1760 u97 97) u100 100),Z2790,Z4026⟩,⟨(R Z962 u17 17),(R Z2033 u36 36),(R u121 Z2979 121),Z4152⟩⟩,⟨⟨Z173,Z1213,Z2369,Z3445⟩,⟨(R u78 Z498 78),(R u95 (R u85 Z1488 85) 95),Z2589,Z3810⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u37 Z1879 37),Z2814,Z4054⟩,⟨Z1001,(R u57 (R u41 Z2074 41) 57),(R Z3155 u117 117),Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2219 u105 105),(R u95 Z3252 95)⟩,⟨Z332,(R u121 Z1274 121),(R u79 Z2412 79),Z3545⟩,⟨Z542,(R u95 Z1588 95),(R u60 Z2649 60),(R (R Z3906 u36 36) u100 100)⟩,⟨Z899,(R u101 Z1938 101),Z2862,(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),(R u101 Z2310 101),(R Z3315 u124 124)⟩,⟨(R u1 Z408 1),(R Z1340 u94 94),Z2439,Z3645⟩,⟨Z570,(R u95 Z1637 95),Z2753,Z3931⟩,⟨(R Z934 u81 81),(R u101 Z1995 101),(R u121 Z2931 121),Z4131⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R Z2353 u14 14),Z3372⟩,⟨Z479,Z1428,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3703⟩,⟨(R Z617 u80 80),Z1782,Z2794,Z4034⟩,⟨Z971,Z2046,(R u121 Z3036 121),Z4167⟩⟩,⟨⟨Z181,Z1217,(R u78 Z2373 78),Z3470⟩,⟨(R u78 Z502 78),Z1504,Z2593,Z3816⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u101 Z1895 101),(R Z2829 u53 53),Z4058⟩,⟨(R (R Z1014 u28 28) u148 148),Z2117,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2253,Z3293⟩,⟨Z336,Z1288,Z2416,Z3550⟩,⟨Z546,(R u95 (R u79 Z1595 79) 95),(R u60 Z2656 60),Z3910⟩,⟨(R Z908 u17 17),Z1958,(R (R Z2880 u64 64) u184 184),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1132 21),(R u101 Z2322 101),Z3319⟩,⟨(R u65 Z437 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1732,Z2767,Z3938⟩,⟨Z944,(R u101 Z2000 101),(R u121 Z2936 121),Z4137⟩⟩,⟨⟨Z146,Z1196,Z2358,Z3412⟩,⟨(R u78 Z486 78),Z1437,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3745⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1789 u33 33) u36 36),Z2798,Z4040⟩,⟨Z982,Z2053,(R u121 Z3040 121),Z982⟩⟩,⟨⟨(R Z192 u100 100),Z1221,Z2382,Z3495⟩,⟨Z512,Z1515,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3821⟩,⟨(R u95 (R u79 Z767 79) 95),(R u37 Z1907 37),Z2838,(R (R Z4067 u36 36) u100 100)⟩,⟨Z1029,Z2135,Z3196,Z1029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1037,(R Z2166 u105 105),(R Z3209 u94 94)⟩,⟨(R u78 Z287 78),Z1226,Z2390,Z3506⟩,⟨Z522,(R u95 Z1580 95),Z2641,Z3866⟩,⟨Z797,(R u37 Z1914 37),Z2849,Z4072⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1081 21),(R (R Z2274 u100 100) u124 124),Z3304⟩,⟨(R Z375 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3604⟩,⟨Z554,(R u95 Z1601 95),(R Z2670 u36 36),Z3922⟩,⟨Z924,(R u37 Z1972 37),Z2906,Z4120⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),Z2335,Z3326⟩,⟨Z459,(R u95 Z1374 95),Z2482,Z3689⟩,⟨Z607,Z1757,(R Z2776 u53 53),Z4023⟩,⟨Z956,Z2025,(R u121 (R Z2945 u105 105) 121),Z4146⟩⟩,⟨⟨(R Z163 u36 36),Z1202,Z2366,Z3427⟩,⟨Z495,(R Z1446 u124 124),Z2583,Z3756⟩,⟨(R u79 Z660 79),(R (R Z1814 u97 97) u100 100),Z2806,Z4049⟩,⟨Z992,(R Z2063 u100 100),(R u121 Z3143 121),Z992⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1041,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R u121 Z1265 121),(R Z2408 u15 15),Z3522⟩,⟨(R Z538 u15 15),(R u95 (R u79 Z1585 79) 95),Z2645,Z3901⟩,⟨Z894,(R u101 Z1934 101),(R Z2856 u117 117),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1106 85),(R u37 Z2285 37),(R Z3311 u124 124)⟩,⟨(R Z404 u80 80),(R Z1337 u94 94),(R u79 Z2428 79),Z3637⟩,⟨Z558,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2686,(R (R Z3928 u36 36) u100 100)⟩,⟨Z929,(R u101 Z1986 101),Z2910,Z4125⟩⟩,⟨⟨(R u65 Z126 65),(R u95 (R u85 Z1169 85) 95),Z2346,Z3353⟩,⟨Z473,Z1423,(R Z2486 u80 80),Z3694⟩,⟨(R Z614 u80 80),(R (R Z1761 u97 97) u100 100),Z2791,Z4027⟩,⟨Z968,(R Z2034 u36 36),(R u121 Z2980 121),Z4153⟩⟩,⟨⟨Z175,Z1214,(R u78 Z2370 78),Z3446⟩,⟨Z499,(R u85 Z1490 85),Z2590,Z3811⟩,⟨(R (R u78 Z719 78) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2815,Z4055⟩,⟨(R (R Z1010 u28 28) u148 148),(R u57 (R u41 Z2076 41) 57),Z3158,(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1060 85),(R Z2220 u105 105),(R u95 Z3257 95)⟩,⟨Z333,(R u121 Z1277 121),Z2413,Z3546⟩,⟨(R u79 Z543 79),(R u95 (R u79 Z1589 79) 95),Z2651,Z3907⟩,⟨Z901,(R u101 Z1939 101),Z2863,(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨Z87,(R Z1128 u94 94),(R u101 Z2311 101),(R Z3316 u124 124)⟩,⟨(R u41 (R u1 Z415 1) 41),Z1341,Z2444,Z3649⟩,⟨Z576,(R (R Z1658 u80 80) u94 94),Z2764,Z3932⟩,⟨Z936,(R u101 Z1996 101),(R u121 Z2932 121),Z4132⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R Z2354 u14 14),Z3376⟩,⟨(R Z480 u14 14),Z1431,Z2541,Z3704⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1785,Z2795,Z4035⟩,⟨Z972,Z2047,(R u121 Z3037 121),Z972⟩⟩,⟨⟨Z184,Z1218,(R u78 Z2374 78),Z3475⟩,⟨(R u78 Z503 78),Z1507,Z2594,Z3817⟩,⟨(R u79 Z761 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2830 u53 53),Z4061⟩,⟨(R (R Z1015 u28 28) u148 148),(R u41 Z2122 41),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1076,Z2256,Z3294⟩,⟨(R u79 Z344 79),Z1305,(R u79 Z2417 79),Z3551⟩,⟨Z547,(R u95 (R u79 Z1596 79) 95),(R u60 Z2658 60),Z3911⟩,⟨Z920,(R u37 Z1959 37),(R (R Z2881 u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),(R Z2325 u105 105),Z3321⟩,⟨(R u65 Z440 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u36 36),Z2768,Z4017⟩,⟨Z945,Z2009,(R u121 Z2938 121),Z4139⟩⟩,⟨⟨Z149,Z1197,(R u78 Z2359 78),Z3413⟩,⟨Z488,(R Z1442 u124 124),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3746⟩,⟨(R u78 Z650 78),Z1808,Z2799,Z4041⟩,⟨(R Z983 u81 81),Z2057,(R u121 Z3041 121),(R Z983 u81 81)⟩⟩,⟨⟨(R Z193 u100 100),Z1222,Z2383,Z3500⟩,⟨Z515,Z1518,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3823⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1908 37),Z2839,Z4068⟩,⟨Z1030,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3205,Z1030⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1038,(R Z2167 u105 105),(R Z3210 u94 94)⟩,⟨(R u78 Z288 78),Z1227,Z2394,Z3517⟩,⟨Z528,(R u95 (R u79 Z1582 79) 95),Z2642,Z3868⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1931 u166 166),Z2850,Z4075⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1083 21),(R (R Z2275 u100 100) u124 124),Z3305⟩,⟨(R Z400 u80 80),Z1328,Z2425,Z3613⟩,⟨(R u79 Z555 79),Z1606,Z2674,Z3923⟩,⟨Z925,(R u37 Z1974 37),Z2907,Z4122⟩⟩,⟨⟨(R u65 Z116 65),(R u95 (R u85 Z1157 85) 95),Z2340,Z3327⟩,⟨Z462,Z1391,(R Z2483 u80 80),Z3690⟩,⟨Z611,Z1758,(R Z2777 u53 53),Z4024⟩,⟨(R Z957 u17 17),Z2026,(R u121 Z2977 121),Z4147⟩⟩,⟨⟨(R Z164 u36 36),Z1205,Z2367,Z3428⟩,⟨(R u78 Z496 78),(R (R (R (R Z1470 u25 25) u31 31) u61 61) u157 157),Z2586,Z3757⟩,⟨(R u78 Z704 78),(R u37 Z1873 37),Z2811,Z4050⟩,⟨Z993,(R u57 (R u41 Z2067 41) 57),(R u121 Z3144 121),Z993⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1046 21),(R Z2217 u105 105),(R (R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1268 121),Z2409,Z3524⟩,⟨(R u79 Z539 79),(R u95 Z1586 95),Z2646,Z3902⟩,⟨Z897,(R u101 Z1936 101),Z2859,(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1108 85),(R u41 (R u37 Z2287 37) 41),(R Z3312 u124 124)⟩,⟨(R Z405 u80 80),Z1338,Z2435,Z3639⟩,⟨Z565,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2694 u100 100) u124 124),Z3929⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),Z2911,Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R u95 (R u85 Z1170 85) 95),(R Z2351 u14 14),Z3357⟩,⟨Z474,Z1425,(R Z2487 u80 80),Z3696⟩,⟨Z615,(R (R Z1762 u97 97) u100 100),Z2792,Z4030⟩,⟨Z969,(R Z2036 u36 36),(R u121 Z2981 121),Z4163⟩⟩,⟨⟨Z178,Z1215,(R u78 Z2371 78),Z3449⟩,⟨Z500,(R u85 Z1493 85),Z2591,Z3813⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u101 Z1889 101),Z2823,Z4056⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 (R u41 Z2080 41) 57),Z3178,(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1062 85),(R Z2222 u105 105),Z3258⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),Z2414,Z3547⟩,⟨(R u79 Z544 79),(R u95 (R u79 Z1591 79) 95),(R u60 Z2652 60),Z3908⟩,⟨Z903,(R u101 Z1941 101),Z2869,(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨Z88,Z1129,(R u101 Z2316 101),Z3317⟩,⟨(R u41 (R u1 Z421 1) 41),(R (R (R (R (R Z1363 u25 25) u28 28) u31 31) u59 59) u155 155),Z2450,Z3651⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1712,Z2765,Z3933⟩,⟨Z941,(R u101 Z1997 101),(R u121 Z2934 121),Z4133⟩⟩,⟨⟨Z139,Z1193,(R Z2355 u14 14),Z3384⟩,⟨(R Z481 u14 14),Z1432,Z2554,Z3706⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1787 u33 33) u36 36),Z2796,(R (R Z4038 u36 36) u100 100)⟩,⟨Z980,Z2051,(R u121 Z3038 121),Z980⟩⟩,⟨⟨(R Z190 u100 100),Z1219,(R u78 Z2375 78),Z3488⟩,⟨(R u78 Z504 78),Z1511,Z2601,Z3818⟩,⟨(R u95 (R u79 Z762 79) 95),Z1905,(R Z2832 u53 53),Z4063⟩,⟨Z1019,(R u41 Z2124 41),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1077 21),Z2262,Z3298⟩,⟨(R Z349 u69 69),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3598⟩,⟨Z548,(R u95 Z1597 95),Z2660,Z3914⟩,⟨Z921,(R u37 Z1960 37),(R (R Z2884 u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1141 21),Z2329,Z3322⟩,⟨(R u65 Z446 65),(R u95 Z1368 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨Z600,(R (R Z1735 u33 33) u36 36),Z2770,Z4018⟩,⟨Z946,Z2011,(R u121 Z2939 121),Z4140⟩⟩,⟨⟨Z152,Z1199,Z2361,Z3417⟩,⟨Z489,(R Z1443 u124 124),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3747⟩,⟨(R u78 Z651 78),Z1809,(R Z2802 u117 117),Z4043⟩,⟨(R Z985 u81 81),(R Z2058 u100 100),(R u121 Z3132 121),(R Z985 u81 81)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1223,Z2385,Z3501⟩,⟨Z516,(R Z1521 u14 14),Z2623,Z3824⟩,⟨Z794,(R u37 Z1910 37),Z2840,Z4069⟩,⟨Z1033,Z2158,(R Z3206 u94 94),Z1033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
