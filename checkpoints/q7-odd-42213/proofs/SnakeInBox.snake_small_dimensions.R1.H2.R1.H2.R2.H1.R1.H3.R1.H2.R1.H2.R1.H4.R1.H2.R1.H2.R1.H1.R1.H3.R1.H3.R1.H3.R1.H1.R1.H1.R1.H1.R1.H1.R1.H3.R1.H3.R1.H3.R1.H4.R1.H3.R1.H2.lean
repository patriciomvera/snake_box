import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2722759 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433763) (lf 14698602707) (lf 17249067257)) (node (lf 684626317392527492) (lf 32988906012708) (lf 123160135155916) (lf 3342667)) (node (lf 12282175639) (lf 140200551866551) (lf 1892455) (lf 12214255644)) (node (lf 15100813457) (lf 1695949) (lf 17248886993) (lf 125356540198966))) (node (node (lf 1597587) (lf 15906218125) (lf 47834259308566) (lf 3326211)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 140202833862871) (lf 3178861)) (node (lf 18143619768329) (lf 1597507) (lf 66527500755045) (lf 12215148598)) (node (lf 55528894341157) (lf 7315496973) (lf 2007251) (lf 1925315))) (node (node (lf 11074183301) (lf 16040452239) (lf 15101272217) (lf 3178789)) (node (lf 15944596496403) (lf 12819341499) (lf 53332689952801) (lf 11275468816)) (node (lf 1270064574820999186) (lf 15369543813) (lf 876643) (lf 1925283)) (node (lf 10846928735012479320070) (lf 5302181903) (lf 1153058410180968664) (lf 136354475212896))) (node (node (lf 11208417415) (lf 11879653521) (lf 16846151899) (lf 3178813)) (node (lf 810731505810817156) (lf 103916332548268) (lf 15504023779) (lf 98966247473176)) (node (lf 999887088542466190) (lf 5436399685) (lf 69826438291503) (lf 17047027838)) (node (lf 128104447402121) (lf 12396644407632502292496) (lf 8188166204) (lf 128104447402121)))) (node (node (node (lf 548871) (lf 1417261) (lf 1098999269854691524) (lf 17249018081)) (node (lf 112161729912964) (lf 103915996995749) (lf 53332690001999) (lf 3227987)) (node (lf 118209782161559) (lf 17114325175) (lf 61029808136231) (lf 15033171996)) (node (lf 15100813457) (lf 1794255) (lf 1153052362329948336) (lf 136351656640566))) (node (node (lf 2483101701) (lf 4228243495) (lf 122609976533143) (lf 3244303)) (node (lf 5570207763) (lf 34088551759894) (lf 17114603743) (lf 3244399)) (node (lf 13745371906056) (lf 811075) (lf 15638257893) (lf 1597603)) (node (lf 99517413531813) (lf 14832738501) (lf 2056371) (lf 17047249022))) (node (node (lf 1543577607) (lf 11879702697) (lf 1794139) (lf 3211559)) (node (lf 29139004497941) (lf 16845889723) (lf 53332622934048) (lf 13087408144)) (node (lf 14698111123) (lf 6912860231) (lf 1925347) (lf 17046986878)) (node (lf 127005338443943) (lf 14027448519) (lf 140754200363224) (lf 139653278580836))) (node (node (lf 1122313) (lf 3959857203) (lf 9224371956933029675162) (lf 3309887)) (node (lf 30238247673863) (lf 1432179320012849198) (lf 59930162520101) (lf 117657945423896)) (node (lf 999903581216882830) (lf 57179973926980) (lf 17114718439) (lf 117659824472116)) (node (lf 792726454291169416) (lf 15101206733) (lf 69826438225983) (lf 792726454291169416)))) (node (node (node (lf 1106053) (lf 11879686309) (lf 1098999269451923604) (lf 3162371)) (node (lf 13892722831) (lf 1098981675319574692) (lf 69825364418639) (lf 3178845)) (node (lf 12282159239) (lf 17248526513) (lf 495453140528185382) (lf 1925148)) (node (lf 417827) (lf 1053962173398220994) (lf 1007699) (lf 15033172035))) (node (node (lf 4630814725) (lf 7449600047) (lf 999917878962077846) (lf 3211543)) (node (lf 12013707411) (lf 100617260679318) (lf 140202699579599) (lf 3342703)) (node (lf 119307817394313) (lf 1859779) (lf 136904835915945) (lf 15033720928)) (node (lf 125906229469349) (lf 14832738445) (lf 1126034062429536434) (lf 14362173526))) (node (node (lf 4764917767) (lf 11879686313) (lf 6241869851) (lf 3162411)) (node (lf 10182836931262867980292) (lf 4094124061) (lf 8302034753247350751392) (lf 126453501706256)) (node (lf 2213753419977885646860) (lf 56630687948871) (lf 7315693613) (lf 1597608)) (node (lf 127005875364007) (lf 16040714439) (lf 1007675) (lf 139653412798566))) (node (node (lf 1677860873) (lf 92484965266054652776169490) (lf 6241869853) (lf 3227973)) (node (lf 47832446984199) (lf 17114325179) (lf 486445941139456036) (lf 10201423896)) (node (lf 53328528777233) (lf 57179973910536) (lf 17114718383) (lf 12080472116)) (node (lf 1044931881915957384) (lf 1008921229322190992) (lf 69826371108926) (lf 1044931881915957384)))) (node (node (node (lf 1204359) (lf 12684992677) (lf 52232641470487) (lf 3252619)) (node (lf 6493974569610265067656) (lf 1098981675319459988) (lf 123710025195735) (lf 3293535)) (node (lf 7896026202252887867526) (lf 140750240579744) (lf 1044962122311188646) (lf 1376419)) (node (lf 1466531) (lf 7315529805) (lf 679987) (lf 15435874371))) (node (node (lf 13221568645) (lf 12819226791) (lf 14564384921) (lf 3195163)) (node (lf 12013756563) (lf 4228358203) (lf 9371954918371161194702) (lf 83572547584016)) (node (lf 972861642219094152) (lf 6778560517) (lf 16712016041) (lf 15436374118)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 2007269) (lf 125359358771296))) (node (node (lf 11208302727) (lf 1450157) (lf 4501428942933745877018) (lf 3309867)) (node (lf 99516071190661) (lf 4094009373) (lf 9445746396616225063072) (lf 10200776728)) (node (lf 14966595735) (lf 127008023044231) (lf 15906480301) (lf 15436415078)) (node (lf 8486322024707295297670) (lf 6510223439) (lf 17114816699) (lf 17047576702))) (node (node (lf 84122371432581) (lf 12550856883) (lf 6241755165) (lf 3195211)) (node (lf 10268893331) (lf 1564847) (lf 130307497435301) (lf 286748)) (node (lf 10805780625) (lf 647235) (lf 17248936173) (lf 12214362166)) (node (lf 10994736881380318609442) (lf 6107586579) (lf 1153061708313116862) (lf 10994736881380318609442))))) (node (node (node (node (lf 155653) (lf 1925295) (lf 14430134419) (lf 17249067233)) (node (lf 756688309476966532) (lf 32988906012692) (lf 1826911) (lf 3178833)) (node (lf 14429659287) (lf 17114325179) (lf 61029808365639) (lf 548892)) (node (lf 1843361) (lf 1679555) (lf 1153052362330144976) (lf 126456051843126))) (node (node (lf 873787397950718084) (lf 1433647) (lf 51682885550102) (lf 3350935)) (node (lf 7674638256168252833928) (lf 34088551858214) (lf 15101321431) (lf 3244397)) (node (lf 18143619751945) (lf 565315) (lf 7047274597) (lf 548899)) (node (lf 55528894275589) (lf 14027432133) (lf 2007219) (lf 16643981379))) (node (node (lf 13221666949) (lf 8781505959783715618958) (lf 16711884953) (lf 3195173)) (node (lf 29138736029715) (lf 12685107355) (lf 53332555735073) (lf 98965710602256)) (node (lf 1270064576834273307) (lf 1026932878448541828) (lf 1007723) (lf 16643981347)) (node (lf 10847144907794593103878) (lf 7449862223) (lf 140754200461544) (lf 139653010145376))) (node (node (lf 13355901063) (lf 1450129) (lf 14967070875) (lf 3211583)) (node (lf 1237015) (lf 1564735) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 999903581619568790) (lf 4765294601) (lf 13503584176538450182222) (lf 100067638165556)) (node (lf 97318121808009) (lf 15101206735) (lf 8188035132) (lf 97318121808009)))) (node (node (node (lf 286739) (lf 4094009381) (lf 990910679371776148) (lf 2105593)) (node (lf 1216014781417381894) (lf 99517816152213) (lf 69825498701911) (lf 3277139)) (node (lf 12282159251) (lf 17114325167) (lf 495453140528414790) (lf 15301640220)) (node (lf 1335331) (lf 1925327) (lf 1153052362061512880) (lf 139650191573046))) (node (node (lf 4630585349) (lf 3154436111) (lf 999917878962176198) (lf 3178773)) (node (lf 3025491222364862709779) (lf 105015642742935) (lf 140202699612375) (lf 3260783)) (node (lf 17593863946248) (lf 1614019) (lf 128108608659625) (lf 14362001443)) (node (lf 95119098552453) (lf 15906480325) (lf 1859795) (lf 123159664394326))) (node (node (lf 2617319431) (lf 11879702673) (lf 6376104027) (lf 3227943)) (node (lf 29138736029701) (lf 1548349) (lf 53332622835744) (lf 117657408552976)) (node (lf 119859250946194) (lf 6912925767) (lf 2056427) (lf 12080971828)) (node (lf 100616656707719) (lf 14966989007) (lf 2056315) (lf 15435915366))) (node (node (lf 1677795335) (lf 3557187603) (lf 1810525) (lf 3326271)) (node (lf 47830433718279) (lf 1432213954964701230) (lf 59930430971941) (lf 123155503644696)) (node (lf 1318945) (lf 43985163288584) (lf 16040911055) (lf 123157382692916)) (node (lf 1044931881915957412) (lf 123709085556881) (lf 69827176546398) (lf 1044931881915957412)))) (node (node (node (lf 1204357) (lf 12685025453) (lf 1098999269854576788) (lf 3187075)) (node (lf 11745222791) (lf 1098981675319574676) (lf 12913153249393756520526) (lf 3293533)) (node (lf 14429642887) (lf 17248526497) (lf 131407143297191) (lf 16643981340)) (node (lf 811043) (lf 1679437) (lf 1007667) (lf 15033983072))) (node (node (lf 9463472261) (lf 4058562945784431820814) (lf 999917328870719638) (lf 3277079)) (node (lf 14161191059) (lf 104465886920854) (lf 14967038159) (lf 3252619)) (node (lf 720660063086346376) (lf 1613893) (lf 16712016101) (lf 15301640227)) (node (lf 125905424130181) (lf 15906480269) (lf 16712114405) (lf 15772336214))) (node (node (lf 4765048839) (lf 97318390276241) (lf 6376087635) (lf 3195179)) (node (lf 99516071190675) (lf 33538661785629) (lf 9445746397716005191840) (lf 15771762704)) (node (lf 3394471143134332141580) (lf 56630687883271) (lf 13429720636300764741676) (lf 14362673238)) (node (lf 127005875298439) (lf 13893165199) (lf 8523833435) (lf 16643981419))) (node (node (lf 84122371432583) (lf 12282405043) (lf 6510321741) (lf 3293509)) (node (lf 10256632912558071889926) (lf 12819292335) (lf 468429893160960036) (lf 15771828248)) (node (lf 53328528744465) (lf 647245) (lf 140203773452495) (lf 15772057652)) (node (lf 1044931881915941000) (lf 1728595) (lf 1153061709118554334) (lf 1044931881915941000)))) (node (node (node (lf 1335431) (lf 15906218149) (lf 47834326425623) (lf 3260675)) (node (lf 7674566190327676371080) (lf 1499191) (lf 140202833862875) (lf 3318163)) (node (lf 1253401) (lf 1153025970829394080) (lf 1071984270166769830) (lf 12080021539)) (node (lf 1859747) (lf 6241755205) (lf 67076786634802) (lf 15436636262))) (node (node (lf 10000375941) (lf 11745419407) (lf 136904298930391) (lf 3244315)) (node (lf 14161240211) (lf 4228341811) (lf 1843297) (lf 9663905808)) (node (lf 972865490711134344) (lf 11953940561512599404548) (lf 1925227) (lf 876579)) (node (lf 1368103) (lf 7449747535) (lf 16443547829) (lf 126458870415456))) (node (node (lf 13355786375) (lf 11879686289) (lf 14967087323) (lf 3326251)) (node (lf 10268876933) (lf 11658617006051033448476) (lf 1859683) (lf 10200834072)) (node (lf 14966595727) (lf 963883583311200390) (lf 1067481769849749676) (lf 1376363)) (node (lf 97318121824421) (lf 6510223437) (lf 8255283293) (lf 139654620758136))) (node (node (lf 92918464454789) (lf 12282388627) (lf 12839366271999406604316) (lf 3244363)) (node (lf 100615582834835) (lf 17114325167) (lf 9003074085041039229124) (lf 1335324)) (node (lf 1319065) (lf 745551) (lf 16040960209) (lf 13087719478)) (node (lf 1433773) (lf 12470404365078690807826) (lf 1148555359906676926) (lf 1433773))))) (node (node (node (node (lf 548869) (lf 1925307) (lf 14832836805) (lf 2105599)) (node (lf 9887797121270329483268) (lf 29140413874196) (lf 53332690034775) (lf 3293521)) (node (lf 100615582834823) (lf 12819292335) (lf 61029808365607) (lf 1597468)) (node (lf 10805780625) (lf 1794253) (lf 1153052362330144944) (lf 12214689846))) (node (node (lf 1089541) (lf 4228259887) (lf 122610110881991) (lf 3244301)) (node (lf 1204243) (lf 34088551858198) (lf 140202833862863) (lf 3309933)) (node (lf 144128933447761928) (lf 581699) (lf 8121032807) (lf 1597475)) (node (lf 10773132750418740527108) (lf 14832771277) (lf 2056419) (lf 16644595832))) (node (node (lf 13221798021) (lf 167129056116752) (lf 136904298930329) (lf 3227941)) (node (lf 29139004465171) (lf 16845873339) (lf 53332622934096) (lf 100065222246416)) (node (lf 1270064576834265106) (lf 1630279) (lf 1941739) (lf 16644333688)) (node (lf 100617059377319) (lf 7449731087) (lf 140754200461528) (lf 126459138850916))) (node (node (lf 13356032135) (lf 1466419) (lf 14698569883) (lf 3244351)) (node (lf 30238247673875) (lf 69823216705591) (lf 1876069) (lf 10201096216)) (node (lf 999903581619568782) (lf 5436399625) (lf 13503516619794991923246) (lf 12080144436)) (node (lf 128104447385737) (lf 123709085573265) (lf 7248511036) (lf 128104447385737)))) (node (node (node (lf 548883) (lf 7315234853) (lf 1098999269854691476) (lf 17249018081)) (node (lf 9731956871) (lf 103915996881045) (lf 69825498701903) (lf 3293523)) (node (lf 14429642899) (lf 12819341473) (lf 495453140528414758) (lf 15435874332)) (node (lf 303139) (lf 1794243) (lf 1153051262549885104) (lf 14362001475))) (node (node (lf 2483200005) (lf 7449468967) (lf 999917878962176150) (lf 3227925)) (node (lf 10134659219) (lf 104465887019174) (lf 14967070935) (lf 3285391)) (node (lf 17593863929864) (lf 1630403) (lf 16712016103) (lf 14362632278)) (node (lf 125905692598437) (lf 13758931085) (lf 1859763) (lf 125358687682646))) (node (node (lf 4764803079) (lf 1450159) (lf 6241869907) (lf 3309863)) (node (lf 29139004465157) (lf 33539064504349) (lf 53332488618016) (lf 123154966773776)) (node (lf 33537319477275) (lf 5839052807) (lf 1941613) (lf 12215189558)) (node (lf 127005875314855) (lf 16040730831) (lf 1040507) (lf 15772467302))) (node (node (lf 1140924421) (lf 3959873587) (lf 6510321755) (lf 3350935)) (node (lf 47832447000599) (lf 12819325111) (lf 59930162274341) (lf 125354526933016)) (node (lf 18143888220177) (lf 57179302821896) (lf 16040911023) (lf 125356405981236)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 69827176546366) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 11879686285) (lf 1761367) (lf 3195139)) (node (lf 13892706439) (lf 1098977826827436180) (lf 12913288357932669026382) (lf 3211615)) (node (lf 14429905047) (lf 104466222547104) (lf 1071984270166999238) (lf 17046683676)) (node (lf 1351843) (lf 5436448837) (lf 811091) (lf 15301640259))) (node (node (lf 10000343173) (lf 11879702695) (lf 15101272279) (lf 3293463)) (node (lf 10403111059) (lf 855784546461073558) (lf 17114587351) (lf 3187075)) (node (lf 7969714099905612644488) (lf 6778626117) (lf 15638241449) (lf 15302156388)) (node (lf 125906229436549) (lf 1695823) (lf 2040053) (lf 136353804124246))) (node (node (lf 9597689991) (lf 11879686313) (lf 8255168603) (lf 3244331)) (node (lf 10268876947) (lf 4094074925) (lf 9445746397716005126304) (lf 136349106503696)) (node (lf 10805797015) (lf 127008023109831) (lf 15906676941) (lf 15033761888)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 8523833403) (lf 16644923512))) (node (node (lf 92918464454791) (lf 12550840499) (lf 53332555702301) (lf 3342661)) (node (lf 10256777027746147745798) (lf 1564855) (lf 125909316706469) (lf 136349643374616)) (node (lf 1297054836503805968) (lf 630851) (lf 140203773452463) (lf 136351522422836)) (node (lf 385069) (lf 6107619411) (lf 1153061709118554302) (lf 385069)))) (node (node (node (lf 1597575) (lf 12684992653) (lf 51682885648454) (lf 3293443)) (node (lf 7674638247921714299016) (lf 34638307680279) (lf 15101321435) (lf 3162467)) (node (lf 18143619768341) (lf 140750240481440) (lf 1071983720075411622) (lf 12080930868)) (node (lf 1351717) (lf 7315497029) (lf 2056437) (lf 1925187))) (node (node (lf 11074117765) (lf 16040452263) (lf 123709622509721) (lf 3326235)) (node (lf 7748434236364146507923) (lf 4228341787) (lf 53332690051153) (lf 9663963152)) (node (lf 972865490711117960) (lf 15369609413) (lf 893035) (lf 1925155)) (node (lf 56628540203047) (lf 6375989319) (lf 2007221) (lf 15033262176))) (node (node (lf 11208351879) (lf 11879653521) (lf 16846135515) (lf 3244337)) (node (lf 12147957909) (lf 12685107381) (lf 6913040483) (lf 10939990040)) (node (lf 14966546575) (lf 1035941177349128326) (lf 1957999) (lf 1925288)) (node (lf 92919941079177) (lf 5436448785) (lf 7315628093) (lf 92919941079177))) (node (node (lf 92919001325701) (lf 12550824083) (lf 15101305051) (lf 3260747)) (node (lf 118207768879251) (lf 2089151) (lf 9003074085041039229092) (lf 1376284)) (node (lf 15100813465) (lf 876635) (lf 16040927409) (lf 117659958689846)) (node (lf 1532077) (lf 1761491) (lf 17249067257) (lf 1532077))))) (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 14564237461) (lf 17249067233)) (node (lf 95117487743109) (lf 32988905898004) (lf 69825498701915) (lf 3162451)) (node (lf 118207768879239) (lf 140200551833775) (lf 56631493189671) (lf 14362001436)) (node (lf 15100813465) (lf 1925325) (lf 1071986469257216176) (lf 15772074038))) (node (node (lf 1409359877) (lf 7449485359) (lf 119311441649815) (lf 3326221)) (node (lf 1543675923) (lf 30239925518358) (lf 15101321423) (lf 3211631)) (node (lf 17593863946260) (lf 680003) (lf 8121032805) (lf 1335363)) (node (lf 10773348923200854310916) (lf 15906513101) (lf 2056403) (lf 17046683715))) (node (node (lf 1105927) (lf 11879702697) (lf 1117015867454570648) (lf 3309861)) (node (lf 15944596496389) (lf 12819325083) (lf 436900847076114464) (lf 9664225296)) (node (lf 12550627475) (lf 5839118407) (lf 1958123) (lf 17046683683)) (node (lf 96218610196615) (lf 4058707078566841466894) (lf 136905574121688) (lf 15772450916))) (node (node (lf 7305658333200028598407) (lf 3691421747) (lf 16846119067) (lf 3277119)) (node (lf 47830433718291) (lf 69823216672815) (lf 59930162520133) (lf 13087473688)) (node (lf 999903581619536014) (lf 5436383241) (lf 13503584176538449985582) (lf 13087703092)) (node (lf 128104984289417) (lf 14027448465) (lf 2089087) (lf 128104984289417)))) (node (node (node (lf 9518817198302440767492) (lf 7315365933) (lf 1098997070428668052) (lf 2105569)) (node (lf 11745239183) (lf 846776247694688404) (lf 69825364451415) (lf 3342675)) (node (lf 118209782145171) (lf 12685025441) (lf 468430992672604198) (lf 876572)) (node (lf 319523) (lf 1925339) (lf 1007715) (lf 14362894422))) (node (node (lf 4630683653) (lf 4228243471) (lf 972895731106496662) (lf 3277077)) (node (lf 10403094675) (lf 104465887019158) (lf 17114587355) (lf 3309935)) (node (lf 119307280507017) (lf 1728707) (lf 15638257833) (lf 15033172003)) (node (lf 99517145063557) (lf 15906611405) (lf 1728691) (lf 126458199326806))) (node (node (lf 2617434119) (lf 11879702673) (lf 8255152219) (lf 3326247)) (node (lf 10182728842672787832836) (lf 4094124085) (lf 9445746397716005191888) (lf 125353990062096)) (node (lf 51129237069845) (lf 6912794631) (lf 7315693645) (lf 1376323)) (node (lf 127004935774343) (lf 14966972615) (lf 1007707) (lf 136354877866086))) (node (node (lf 1677795333) (lf 3691405331) (lf 53332555816989) (lf 3178821)) (node (lf 47832446984211) (lf 1564859) (lf 486445941139456068) (lf 126454038577176)) (node (lf 53328528777241) (lf 57179973926920) (lf 17114718415) (lf 126455917625396)) (node (lf 1044928033423917192) (lf 15101206673) (lf 69827176415294) (lf 1044928033423917192)))) (node (node (node (lf 1597573) (lf 15906250925) (lf 52232641470535) (lf 3227907)) (node (lf 927837190414786694) (lf 9002857884217955877012) (lf 12913288357382577635406) (lf 3244383)) (node (lf 118209782145159) (lf 140750240579760) (lf 1071984270166999206) (lf 1376291)) (node (lf 1368227) (lf 6241787981) (lf 811059) (lf 15302418532))) (node (node (lf 11074084997) (lf 12819243183) (lf 16711885015) (lf 3326231)) (node (lf 12013723795) (lf 1531963) (lf 17114587343) (lf 3219847)) (node (lf 972865490711134356) (lf 5167947781) (lf 136904835899561) (lf 15435874339)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 16712114357) (lf 139652339056726))) (node (node (lf 10134560903) (lf 11879686289) (lf 6376087579) (lf 3260715)) (node (lf 12147925139) (lf 4094074909) (lf 9445746397715736690848) (lf 139647641436176)) (node (lf 12819112087) (lf 118211393151111) (lf 15906676909) (lf 15302197348)) (node (lf 8486285992611741450374) (lf 1712209) (lf 17114816731) (lf 17046683755))) (node (node (lf 92919001325703) (lf 12148170899) (lf 6510321693) (lf 3162443)) (node (lf 10256777044238822162438) (lf 17114325175) (lf 128108474179749) (lf 139648178307096)) (node (lf 1297089471455658000) (lf 745549) (lf 9372022478413690945710) (lf 139650057355316)) (node (lf 483373) (lf 5839151123) (lf 1153061709118423230) (lf 483373)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 51682885648406) (lf 3318163)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 123710025162959) (lf 3228003)) (node (lf 13745439023113) (lf 140750106263712) (lf 1908841) (lf 12214255651)) (node (lf 29140078338053) (lf 7315628109) (lf 2007267) (lf 1597547))) (node (node (lf 13221601413) (lf 16040583343) (lf 16711950553) (lf 3293473)) (node (lf 1220629) (lf 4501284810151336230938) (lf 53332690051105) (lf 10939924496)) (node (lf 1269787) (lf 13758931077) (lf 909419) (lf 1335403)) (node (lf 56628540137479) (lf 7449731143) (lf 2039929) (lf 15772418144))) (node (node (lf 13355835527) (lf 1450153) (lf 14832853147) (lf 3309875)) (node (lf 12147925125) (lf 12685058221) (lf 106993846205060452603936802) (lf 11275534360)) (node (lf 855771900466610318) (lf 1035945575395639430) (lf 69826438291535) (lf 16644374648)) (node (lf 128104447402149) (lf 6510223377) (lf 8188166236) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 1482805) (lf 15101305037) (lf 3293515)) (node (lf 10268893319) (lf 12819325111) (lf 9003056068993060733092) (lf 12080021532)) (node (lf 1319057) (lf 12175328519692063703106) (lf 16040730801) (lf 123157516910646)) (node (lf 1925293) (lf 1728659) (lf 141304358969569) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10723eec34b0839 0xa623efc3510912 0xaba147c28f0b46 0x17342f7429984e6) (w 0xbee17d82068fc3 0x16442f742f185e2 0x1f9623984c88fc7 0x18443098641034d)) (q (w 0x16b428b47e7801e 0x1fae07681268fd3 0xa923f6c0710255 0x12741c847ef8b26) (w 0x166420f47f1894e 0x104c2d0840a8fe7 0x104e13382a48817 0x8a3fac1030859))) (q (q (w 0xa0a3fbc0f901fe 0x5f409d47f98192 0xbbc17c82068ff7 0x1ff60bd813a85df) (w 0x10323ffc4dd0a15 0x60c3e0480181ba 0x201635b86789007 0x10b2403c4410ea9)) (q (w 0x1da43bb83fd096a 0x202e17e85f69013 0xaca406c5950839 0xc24157480f8612) (w 0x204e2e685ea9023 0x17aa40ac4a30859 0x206620e88178b22 0x200240dc5cd0bd9)))) (q (q (q (w 0x1f1c10348018b7a 0x20760ca81a90362 0x19a40fc1c7040d 0x1adc31c4821839e) (w 0x208e31880f28c73 0x1bfa412c1a9040d 0x944103482781ba 0x20ae13382849053)) (q (w 0x8ae117822b0545 0x18d2117c25f063d 0x3743bb461f8c3e 0x196434d867e8c6b) (w 0xac2416c1f906fe 0x9dc149482f8396 0xf1440c483181ae 0x97c18b43c18782))) (q (q (w 0x5ec17e831c878b 0x7e4311865a9033 0x20ce1fe840c8cb7 0x20d617a81cb0565) (w 0x18da3fac4b50fe9 0x84410346378c46 0x1d143d28022906f 0x20e60e282b28f4b)) (q (w 0xaba41dc301040d 0x61c3b5483d85ea 0x21060c387aa907f 0x210e0d8825f03e5) (w 0x17ba422c4a30861 0x2bc0af48478ba6 0x21260bd813282bf 0x15da32cc65903f1))))) (q (q (q (q (w 0xea41c8484b87a2 0x135c26c83cf08b6 0x213e12f831c909b 0x40c396878f0fed) (w 0x11dc16b85e28fef 0x214e1a0840e90a3 0xa0242ac5cd0bc5 0x2014353485785ae)) (q (w 0x17ea42cc56506fe 0x11dc266485b8b52 0x2096412829490bb 0x107242fc2670501) (w 0xb2c14948618916 0x21962cb82a290c7 0x1882433c2670545 0x9dc05e46218c46))) (q (q (w 0x21a62a685de8c47 0x177a435c279040d 0x16dc2e1486d8b9a 0x21c6196835a90df) (w 0xb2c18d4873879e 0xf242ac839090eb 0x21de196858b0b0a 0x170a1adc3cf06b5)) (q (w 0x176410348798b6a 0x21f6076842290f7 0x16cc2e1487f8916 0x186430b800e9103) (w 0x18660b984cc8c2f 0x16142c583a70ab5 0x221616585e29107 0xa42443c39d0bbd)))) (q (q (q (w 0x724103488984e6 0x22360b786fe9117 0x13fa447c3df0999 0x9f42d848918666) (w 0x19540fc427d8bb2 0x224e2c784ee8cab 0x81a33dc67b06fd 0xb14412489585ba)) (q (w 0x178a162c54b0b52 0x10414948258b22 0x226610c8292912f 0x17ba44dc0710d81) (w 0x1844007489d8b26 0xbd418a46118c26 0x227e07684208c27 0x1322450c2cb0629))) (q (q (w 0x38c21148a382de 0x21ee2a5887a914b 0x49a453c17f0629 0x99c15348a9817e) (w 0x22b62cc82a69157 0x1082457c34109fd 0xc242fd48b18b32 0x22d6065812c9167)) (q (w 0x178a45bc4370b8d 0x22ee14188b98b26 0x32445ec2d70505 0x1c54460c267117f) (w 0x231624584c49187 0x231e2e688510df9 0x1d82464c5b50b8d 0x16c2465c7530916)))))) (q (q (q (q (q (w 0x1322466c3ff04f6 0xc0c2fd48cf8916 0x232622188c891a3 0x10b2469c0af02c1) (w 0x10a41ad48d587fa 0x201434a435b865a 0x201624b842986fe 0x1082468c5d911a1)) (q (w 0x164420e48d781c6 0xc2442d881091b3 0x171a46dc10110b7 0x5e405048dd8b6e) (w 0x225616f889491bf 0x1322470c1790dad 0x13f2471c47702e2 0x1342472c4ff0756))) (q (q (w 0x32438448e78792 0x162c1d3858491d3 0x22de2da88b6874f 0x23ae21085950a15) (w 0xc7418c824b1129 0x23be04780a091db 0x23c62da843f0b89 0x15d410348f38c1a)) (q (w 0x23de24f842a91eb 0x225e13988971111 0x23e620084990855 0x20b247dc4dd0a19) (w 0x143a47ec55f0ac2 0x138428b48ff8b2a 0x240e0dd850c9203 0x1fc2482c24d0639)))) (q (q (q (w 0xbba3f8c7670ee6 0x241e18c831f04b2 0x135a484c4a309ad 0x1472485c3e3093e) (w 0x243e2ae890d868a 0x4da488c2e30fc1 0xc72489c13b006a 0xb7c44a82ef046a)) (q (w 0xc7c12b82ee846b 0x23c12149158632 0x225411a82ef0496 0x81a11ac91505be) (w 0xc7c17682f304b2 0x23fc21049178632 0x246e30785849233 0xab248ec34b0845))) (q (q (w 0x10d446a491f85ee 0xd401b828e9243 0x24961a584209247 0x103a11bc237106d) (w 0xe427f483781ba 0x23be18888ee924f 0x24a62cf85ad0529 0x20de2de83fd106d)) (q (w 0x1462310c621001d 0x2252495c4e10a52 0x74c158492d849a 0xc741798894925f) (w 0xd2c2884931863e 0x24d604781669267 0x20ea49bc08d0141 0x6d414a4307860e))))) (q (q (q (q (w 0x8e4158483b8b76 0xa5249cc2730532 0x137428748999132 0xa6249ec34b1277) (w 0x21ec2fa493f85ee 0x2ce05985b09283 0x250e0c182ef0639 0x103a4a2c4e10a29)) (q (w 0xbd415949478072 0x17dc2b8887a9293 0x404408494b8bf2 0xbec4a5494d84e6) (w 0x245a4a7c56911a2 0xc7a48bc931125a 0x17da496c2df04b2 0xc0e43d82070606))) (q (q (w 0xd722bbc5470aed 0xcc4271435d865a 0xd0e195834289c7 0x7620eac19703a9) (w 0x65c0eb41d9832e 0xd7e196835e83af 0x6da2adc5450ab5 0x6540dc41b7832a)) (q (w 0x212e2a3884a8373 0x8da41bc439106d 0x14f42a94237832a 0x7060c781c08aa7) (w 0x9c20e1c18f0385 0xc9c1fd42718322 0xcee191833a87f7 0x159a0d2c18d0349)))) (q (q (q (w 0x14fc2b145678a7e 0x159629f85648ac7 0x69a26fc54109bd 0x44441a41a7831a) (w 0x22be2dc88ae906b 0x2132498c5231279 0x7fc43b484d8656 0xb162ce82c490ef)) (q (w 0xf0248ac17f1229 0x14fc47e43c18922 0x8d60bf823491fb 0x3a3f3c18d0fcd) (w 0x1854007461d8c3a 0x3e30d800e8c2b 0x7e230dc65103f1 0x195c0fc46518ca6))) (q (q (w 0x9c632f827083f3 0xdfa329c67706fd 0x19f41bf46578cf2 0x19de33f837e8cbf) (w 0xfea1bfc68106fd 0x1a241fd46798d1a 0x19fe34583fa8cfb 0xfea340c68f07f5)) (q (w 0x1a7c26f43fb8d0e 0x137e34e84de8d0f 0x194a30dc6b50c35 0x1ad41fd46538d6a) (w 0x137e35a84de87f7 0x1852321c6b70c85 0x1adc32846158d6e 0x195e35b86568ca3))))))) (q (q (q (q (q (q (w 0x1912316c6b30c59 0x1acc32546458d66 0x19c635986708c97 0x1a1a33ec6b30cf9) (w 0x1ab435546878d66 0x3e356800e8d13 0x197a0fcc6ad03f1 0x1a6c31f465f8d5a)) (q (w 0x19ce34d86728c7f 0x1a4a342c69b0d09 0x1a6c34c468b8d36 0x187634d861c8d1b) (w 0x19e233bc69b0ced 0x19b433546798d36 0x18f6336863c8cd7 0x189a327c66d0c9d))) (q (q (w 0x1e8401146278cda 0xcbe19780228cdb 0x8a195c32b0045 0x1e7c011468f8e4a) (w 0xc8619080228d27 0x8a196c32d0045 0xe0c01143318662 0xe361c680228707)) (q (w 0x8a34cc7510045 0x1ea4011469b8f2e 0x1a7e3c780228d3b 0x8a355c77b0045) (w 0x1b9c01146ad8f36 0x1ad63c980228d67 0x8a35bc7670045 0x1c1401146c98d92)))) (q (q (q (w 0x8601083908047 0xe42373c7290721 0x741c84017802e 0xe463a086e6803b) (w 0x138a336c7410cd9 0x62c34744e38336 0x1a4e39f86928d1f 0xcc2190c7270641)) (q (w 0x16dc44b43318336 0x137e0c984de8dcf 0x1a62343c1930d0d 0x1cd434d46998e32) (w 0x1a763a4869c8d37 0x1aaa34fc72d0d3d 0x1ce435646ab8e42 0x1ace36e86b28d5b))) (q (q (w 0x1ada35ac7310d69 0x1afc36446b78e3a 0x8e37d80228d7f 0xa5444c8037036d) (w 0x7401087a4836f 0x1462364c7d5002e 0x99c1414705839a 0x6c413b82948e4b)) (q (w 0x1d0618382ae8e53 0x1d4606a80db0d31 0x185a3b3c34b0edd 0x107c21183f7069a) (w 0x1e3e0d782948ef7 0x1e023c9c5270f91 0x149c3b647978a4e 0xab418082368f37))))) (q (q (q (q (w 0x14bc3f481f103de 0x1a623cfc1cd0ad2 0x10423d0c10501f6 0x15742f647a98666) (w 0x24f60208290912f 0x2546278858f0bbd 0x17124a9c19d09e5 0x81a4aac5b5086e)) (q (w 0x185a125c2570496 0xb8c18a425781ca 0x211e243884692af 0x2f24acc0c70259) (w 0x2576201895b821a 0x3944afc26f0549 0x258e08a883c92c3 0x139c2cd496584e6))) (q (q (w 0x25a624384c892cf 0x18ba4b5c5990549 0x11bc4b4496d801e 0x35c06f832088df) (w 0x25be060861c92d3 0x1f6400b801d0d39 0x25ce17e831a92e3 0x16c212bc0e904ad)) (q (w 0x150c2f0497584ee 0x198416d49778a7a 0xbac0fc866685b7 0x150c2ef46618572) (w 0x178c2e788048ccf 0x9b42cd497990aa 0x25f62e885e292f7 0x44c3d2497f85a2)))) (q (q (q (w 0x2fc0964981821a 0x25ce30289729307 0x252a341c6530d05 0x181417b831705be) (w 0x199e29e8666930b 0x177a4b9c17f12e5 0x224e2a783951126 0x143a4b6c96d01a1)) (q (w 0x1374278498780a2 0xef41e1850a9313 0x261e02789869317 0x162a4c6c02f09e5) (w 0x1374277498f8ad2 0x264e1ec867a9323 0x17aa4cac2f7062d 0x13ba4cbc5430a7e))) (q (q (w 0x15a42fc4999873e 0x267626e89869337 0x17aa4cfc3fd0821 0x268624684cb0776) (w 0x176c274c4e90b35 0x26961ec836e9347 0xcaa4b6c0a712d9 0xf7c1b849a7808a)) (q (w 0x26ae24187e09353 0x269a49bc17f126d 0x120c21849a7832a 0x98c36249ad868a) (w 0x26c63548564935f 0x17b24d9c2630dad 0xea424049b58baa 0x1a942a949b7881e)))))) (q (q (q (q (q (w 0x1ac42b246a58cee 0x15b40e885169373 0x261412c894a83a3 0x1a7a4c2c60505ee) (w 0x1ecc0108017003a 0x26f62d285fa9377 0x26fe30282f11295 0x96412682f11281)) (q (w 0xce41b649418c0a 0x98c0bf831a9383 0x38c1a284309387 0x103c1d48342938b) (w 0x4c06b89c7881a 0x272600e89a68027 0xd0a4e5c4770991 0x103420783a9002e))) (q (q (w 0x17cc2d28514939b 0xc2e185894a939f 0x252e24684870ced 0x274624684870cf5) (w 0x25c63ec802112e1 0x274e1fe84370819 0x17ea4eac4b50f4d 0x8fc44a49d787a2)) (q (w 0x5fc48a823511da 0x9641268206846b 0x9361ef84ca847f 0x23b60cc81950521) (w 0x10ca48ac5a90529 0x8a4ecc0e3068a 0x12d44df49db81be 0x1f1c11a86ce93bb)))) (q (q (q (w 0x277e06b832c8d9f 0x132a4edc0d713b5 0x152427149e18906 0x24f649e829289c7) (w 0x27a201c403065d 0x2624f1c24f011e 0x1c44d449e5811a 0xda41de84ca93cf)) (q (w 0x52c0b449e987b2 0xcd42a784ee93d7 0x27be1d5834293db 0x27c6192832306d1) (w 0xda24f9c98b0995 0x6fc15349f58692 0x195430e825713ef 0xedc28549f98cb2))) (q (q (w 0x27ce4f989fb8776 0x27a4fec6a70acd 0xab2019c0a10066 0x173c2f149ff838a) (w 0x280e255842a9403 0xd72502c20d0349 0x18c1ad4a0787a2 0x186c350855286b7)) (q (w 0x282e0b789ca9413 0x1712506c1730499 0xec40444a0f8bfe 0x26c05082150076) (w 0x28462da840e8077 0x2502509c4830839 0xb0c0a54a158ad2 0x10f408188148587))))) (q (q (q (q (w 0x2866084842c942f 0x19411e851303ad 0x10b41e7835c9437 0x3fc09d4a1d885e) (w 0x142a50fc07302f2 0xbc418c4a218692 0x14943ac4a23925a 0x4dc02b813c944b)) (q (w 0x28a60818136944f 0x1f72515c6051031 0xacc0dd88ff91fe 0x1f8448e82e301c6) (w 0x28be1a58525145b 0x13f2296c52d0b85 0x14cc2e14a3189c2 0x6ec4984a338bfa))) (q (q (w 0x37c06b8698946b 0xf061e083c6946f 0x92e0bf824b0629 0x13221e3c9651195) (w 0xa8a51cc46d090a 0x227a51dc18f0322 0x8da51ec327064a 0x28fe18f8319058e)) (q (w 0x181c520c5cd0f4d 0x166a522c4d31487 0x10c2064a478b9a 0x29262da80438812) (w 0xc82525c16f024d 0x118c21680b51492 0x293621b846508be 0xc82527ca3d0f19)))) (q (q (q (w 0x14e43a74a51815e 0x10345248a5094a7 0x117c23284430b6a 0xc9c133859a9493) (w 0x295e2e68a558652 0x1b9252cc8610f4d 0x1de45268a4f1492 0x293644f86e49493)) (q (w 0x59a52dc5710bf1 0x36c5284a5d8482 0x297e06c832094a3 0xc9c2cd86051481) (w 0x298e1338a618652 0x298e53185bd0ec9 0x15a43cc85210a15 0x17343d385f30aba))) (q (q (w 0xca419383250b36 0x99c2dc8a658f2a 0x298e53185bd0eca 0x5ec19080390265) (w 0x1e3421080e30292 0x294420684110872 0x117c5318327064a 0x298e233846508c6)) (q (w 0xca41938a450b35 0x292453187a294cf 0x210c3ca4a498ef2 0x147c29380690e9e) (w 0xc8c192836906d6 0x298e21a8a4e9087 0x11944b485bd081a 0x60c5334a6988be)))))))) (q (q (q (q (q (q (q (w 0x29a43b28a6304ce 0x1b943bc845f08c6 0x18144054a499492 0x166c533c5cd0f4e) (w 0x119c194832704ce 0x1e9a534c77908c6 0xa5a535c5cd1016 0x1c0c4d38477110a)) (q (w 0xc9c2cd82650292 0x16f42088a670652 0x118c232846712d2 0x1e44534876508be) (w 0x60426842979492 0x119e1f784d488cb 0xa3a442c52513e1 0x15a42f94a498362))) (q (q (w 0xc9c192886094cf 0xff421c87f494d3 0x239e24f88e68feb 0x29b619383250841) (w 0x17e2537c07d0e9d 0xc82538c56f094a 0xf8c539c021002e 0x29de0d7874e94eb)) (q (w 0x1d3a53cc0370279 0x1b1c0c2813300fe 0x1d3a53dc84307be 0x1fc3634a7d84be) (w 0x1e441b583df0e9e 0x4cc09b80690882 0x2d4191832502f6 0x235c5378848816b)))) (q (q (q (w 0x2d41908327064a 0x29bc09e48d794a2 0x5ec46b878d0872 0x2d652880b50642) (w 0x206246bc60f09a9 0x29fe3028a6f84be 0x1e443c688610f4e 0xc943a784410872)) (q (w 0x5ec09b4a81864e 0x2a160bd813c9507 0x29d2522c4a11489 0x2bc52f4a7587d2) (w 0x28fe51f828e815f 0xb7c44a82471285 0x28fe3ce8727147e 0xc8252fca490e9d))) (q (q (w 0x60c51f4a7794ee 0x29845354a3f8c1e 0x120c2f185930b96 0x1e4423b816f0992) (w 0xa4c1658703147e 0x29dc05c874f0b7a 0x1e6251fc0b50dca 0x7a429781bb1276)) (q (w 0x1d3c034825f03e6 0xc8c192852706da 0xb0c52f4a618f2a 0xb0e14b8a3f14c2) (w 0x16ec16180b90529 0x17e205cca3f14c2 0x25a405c42c38952 0x15bc25b85f88173))))) (q (q (q (q (w 0x297e16b8724947f 0x2d437288c10e05 0x2d605c87650ef2 0x29aa05cc645034d) (w 0x99c3fc4a6193aa 0x2a1e21d8a4e8ff3 0x135a544c0710259 0xf3c2174a8b87ca)) (q (w 0x61c09b4a8d885a 0x2a4621b842c951f 0x2a4e0bc807f0265 0x103a54ac16f0fd5) (w 0x10dc4db4a978752 0x2a662da83fd13a6 0x103254bca970819 0x2a6452749b7936e))) (q (q (w 0x1c0c460876512d2 0x4e40aa813c949f 0x223c363415580fa 0xcbc0aa874e911f) (w 0x294422189b70176 0x16d43938a4f0dca 0x2d43d182970ef2 0x5562d98a328177)) (q (w 0x23c214bc79d14e9 0x29b43c645ff8bfe 0x4dc071810311e3 0x295c3b280af02fa) (w 0x2be2ff87a7088a 0x11142ffc60d0b91 0x293e298874e9467 0x1de2528ca530b91)))) (q (q (q (w 0x2ec05a87a3015e 0x18245438a50815f 0x1e8c05d80af0dca 0xa52057c779016a) (w 0x18c21640b594ee 0x294c45b40bb8856 0x29d6089843294a3 0x10ee21d86090b81)) (q (w 0x52a2e0c061085d 0x293c2e34a778032 0x28f437245c78b6a 0x2a663c88445149f) (w 0xc9c19284431499 0x1de452885c70f1a 0xf2c1f4801c8b8f 0x118e26984d908c6))) (q (q (w 0x293c0be80ff02cd 0x52c2538095058e 0x1e7422f847f003a 0x118a00cc7910032) (w 0x1e7451e86e502fa 0x2a643c8860d0032 0x1de452880af0f1a 0x98404688de8033)) (q (w 0x1dc1eb83df0d8e 0x170c2d98794812b 0x2541b4851f0a46 0xc8c1928a3d0dca) (w 0x29443c680af0e9e 0x642e387990ef2 0xc942fe8a58812b 0x1e3400c8095064e)))))) (q (q (q (q (q (w 0xb1c17d401994a2 0x26c0b380a1042a 0x1a43638179011a 0x27c41b683d707be) (w 0xc8c3ce8727064a 0x15a40e78900812b 0x149c3a787990f2a 0x120c04a851f0a4a)) (q (w 0x26e03b81f0812b 0xf7c3638075126d 0x99c3b2884307ae 0x18143d385cd0b36) (w 0xca4193874f04be 0x643d180af042b 0xf7c04242fb8ef2 0x10e406e8a8288c7))) (q (q (w 0x237e17783148b8f 0x173452a85c70ec9 0x2bc3fa87a7020e 0x1dc3a745c78ef2) (w 0x1e9c04a841c9203 0x3fc193832514d2 0x1e8c05785c70f1a 0xf7c42140958032)) (q (w 0x1e7439382350d8e 0x210e2e68a608b8f 0x1e32526c16f0e05 0x295451e85cb1086) (w 0x171e37285c70eca 0x1b1a421c9d50f19 0x2542e34a4f87be 0x1de400c87a305f6)))) (q (q (q (w 0x2a0450984d2812b 0x2ea17dc327064a 0x22143cc45c78b4e 0x10c4268835907ae) (w 0x38c08388f0910b 0x284e16b870291e3 0x240422088f10275 0x11fc00e48f1830e)) (q (w 0x10c4442835708be 0x28f43c681130946 0x23c437281830f3a 0x1e8c05780950f22) (w 0x1b9200cc7790032 0x1e44478801914c6 0x663bc80af012a 0x1de204ac4a909a9))) (q (q (w 0x110437240af94c6 0x260c20640af815e 0x1c451e878d07fa 0x1b940b581810d8e) (w 0x16ec3bc80af030e 0x221630784d886af 0x127414bc01d052d 0x136426983e907c6)) (q (w 0x2bc1ab860f0f3a 0x23c629a874e86af 0xf84038817d0dc9 0xdd41bc86470d0a) (w 0xf5c44281a50976 0x13bc4f8836d041a 0xd5c3ca852709e6 0xca41918005064a))))) (q (q (q (q (w 0x29ca002c27f015e 0x8e418e41a5803a 0x1e7414b435783d6 0x1e9a14bc3a507c6) (w 0xc7416582f110aa 0x1c9c12f822f125a 0x60c307874f0f3a 0x692002c00508d6)) (q (w 0xc941b641a58f3a 0xdd6034822f8646 0xf361e583cd0bf1 0x61c17d8a450f19) (w 0xb5c14180c90dca 0x290c52a8a4104ce 0x1d9452a8703015e 0x135a17dc779000a))) (q (q (w 0x1b940be82970c06 0xa0c3d380c9094a 0x11fc0d282d70b9a 0x1c0c52a82fb08fa) (w 0x1d943bc8267015e 0xc9c5234005800a 0x61c26b40af8652 0xa5e52b87a6834b)) (q (w 0x16d400285c50f45 0x1e8c30680050f46 0x35419042fb800a 0x1a1629c85c88c1b) (w 0x11143728a870ef1 0x1600287a305f6 0xa5a17dc0db0c19 0x1de446e87650bfa)))) (q (q (q (w 0x110c52985c914a6 0x1b9451e8778852f 0x22dc3c64297852e 0xa5e3a78539052e) (w 0x17263b287f90e05 0x1c9c0fd89d5137d 0x1722306c7a70f3a 0x1c9c165860d112a)) (q (w 0x1de451e878d0f3a 0x172c2418a6a8b93 0x11dc0b785e30992 0x223a306c0050f22) (w 0x26fc12c85c912e6 0x5bc23b84c90906 0x1e443d3879d0e06 0x1e4212cc727000a))) (q (q (w 0x18322e4c005149a 0x166c132870310c6 0x1d942de8329064e 0x1de412c85cd14aa) (w 0x153453e85888c1b 0x13342ef855d07ae 0x1c0c14e84771036 0x172430680bf024e)) (q (w 0xc9c12c85cd0b36 0x1de400287910652 0x1e4410a877884b3 0x85614b87a3000a) (w 0x8544b4895b0169 0x166c3b282650b7a 0x18143d385cd14aa 0x28f43c683fd04b2))))))) (q (q (q (q (q (q (w 0x1de400c8329064e 0x85629384f2816b 0x96608380fd0641 0x99c241860514c9) (w 0x17343d384e50b96 0x1de414b87a314aa 0x18363fa878c8b93 0xc942e487f9883a)) (q (w 0x1e9c05a86e5064e 0x17263bc8a550b9a 0x1b9419383250ff1 0x36c42947f9816a) (w 0x10e41fe842d04b2 0x18142fb48538b72 0x223a45bc48310c7 0xbf40b1816b02f2))) (q (q (w 0x214c3c68a6d01c6 0x1e4400c87f90906 0x11ac05a86e5000a 0x1de452a85cd0f4e) (w 0x29ea2e4c5c90f2a 0x143c8834104b2 0x20dc06e82970f46 0x4d212cc0b50dca)) (q (w 0x1fe605a86e50206 0x9643fc80390685 0x9661fe8837152e 0x13243c6816b0872) (w 0x1e441938325083a 0x2d437280dd000a 0x16f412c47f98b7a 0x96605a86e501ba)))) (q (q (q (w 0x214e05a81790dc9 0x9640b584cd149e 0x1b9212cc0050f22 0x58a447c0b502f6) (w 0x38c447816385fa 0x1e344308a6d0f4e 0x64193832504b2 0x1fe424180050f22)) (q (w 0x29b40718a7a84b3 0x37412c84390f1a 0x143c885c90eca 0x1e8c23580b50dca) (w 0x1f41904259852e 0xd7421545c980ee 0x12041c4845b0ff3 0x1ca42e4488f952e))) (q (q (w 0x23760d885bb03e6 0x240614b85270f45 0x9d40f7881f0641 0xa5410985c9115e) (w 0x292446e87291252 0x16f448087950362 0x1b943ce872701ba 0x84e3a7851f016a)) (q (w 0x237240fc1d50a2d 0xf7c363874f04c2 0xc9406e88f106d2 0x1e4405a86e50646) (w 0x2a0440048dd800a 0x37412c82950b5e 0x6742de80b50dca 0x1e54191832909e6))))) (q (q (q (q (w 0x1c92109c21311ba 0x84c3b280bf1426 0x29b430642598ef2 0x1b1c429813501c6) (w 0x8bc1b4806907be 0x2d43728323064a 0x1e4413380af0f4e 0x1de41098765000a)) (q (w 0x214c0b1425984b2 0x107436380e30906 0x27c43c683df14da 0x2bc3d382590872) (w 0x1b9400c8327064a 0x84c3b28267016a 0x1600287910ef2 0x22dc2fd841d1085))) (q (q (w 0x145c0dd886705c6 0x173427087a70ad2 0x29543cc87950b96 0xc9c19285250a4e) (w 0x1e8c3bc82130eca 0x16002851f052e 0x6606e84391065 0x8da057c4010859)) (q (w 0x7c415882b304f2 0x1e643a781cd03de 0x2d6002879d0a4a 0x7342e4827b0561) (w 0x1429287990e9e 0x424210878c82c7 0x84e193832501c6 0x159a05ac1630169)))) (q (q (q (w 0x143c2858163845a 0x108407986330d12 0x241938379064a 0x1414d8329001a) (w 0x1e3443085250236 0xc9422084390f22 0x15a446d400d864e 0x14241848b0f4e)) (q (w 0xc9412cc799083a 0x6ec4074297864e 0x24ec3d380e30647 0xc9c19288610842) (w 0xa5e14b8521000a 0x17262da84430b89 0xac2306c5bd0529 0x3743064689839a))) (q (q (w 0xdd61ba813a8c1b 0xbea3bcc5391191 0x61c09b813b00ee 0x20d417d47998882) (w 0x93436342fb800a 0x4e409b807f02d6 0xff4216848305f6 0x1e4414b878d0872)) (q (w 0x1d3c3bc87a30f32 0xbee29988c8852f 0x1e443c6800d04b1 0xc9c19284410872) (w 0xa5c3ca82fb0f46 0x1b1c1ef89f0801b 0xdd40c381850f22 0x2d628f80b484b3)))))) (q (q (q (q (q (w 0x1e8c05a800d04b1 0x84c14b879505f6 0x16ec14a400d800a 0x34c14a40b584e6) (w 0x142a109c5bb0362 0x6c405a42598a4a 0xa5e3f982a6816b 0x10c421683590805)) (q (w 0xd64046882085f7 0x6c413a8290864f 0x100e123882886eb 0x9260e4824903e1) (w 0x1b1e1cf844b06fd 0x20b23bcc5690a35 0x7023cac2e505ce 0x1e66285850f045a))) (q (q (w 0x1e8e1b781210995 0x188e1ff80d70c45 0x52a400c0ad11a5 0x1fcc152414b858e) (w 0x188436342c781da 0x178c14185e1005a 0x40415947f38502 0x20a62008a029043)) (q (w 0x21420a5c14b02c1 0xb542f141618b9a 0x6ac12981ec9067 0x834504484380f6) (w 0x178c2f0839f1346 0x2e605c865490a7 0xb54140820d0bc9 0xa9c0298420916f)))) (q (q (q (w 0x9dc34748d381e2 0x215e42b86f891b7 0x1dc03e87290d1d 0x6440c782a691bb) (w 0x2406088868e91e3 0x16dc1398293015a 0xb24059495b8dce 0x734103868f09c6)) (q (w 0x1cf40c581a90396 0x143a059c5b704e6 0xbcc4ff49698696 0x1c5c4ad889513ab) (w 0x256e139873d0316 0x256c49c818b1129 0x6c405949f18e7a 0x1b9c14982910e2e))) (q (q (w 0xa6449c82b113e2 0x2ce2db827312b6 0x1b9e0c9818f12d1 0x21524adc445141d) (w 0xb2c208896988d6 0x27c62de80dd0526 0x1e3a4ffc5350e2d 0xa4a3c7c5bd01be)) (q (w 0x43c06b8939058a 0x20ba162c5bd04e6 0xb14347882f822e 0x1b9c39585b10f1e) (w 0x1c5c297873709c6 0x16f44ff859b07e6 0x64c0c581910b9a 0xab2162c51f04e6))))) (q (q (q (q (w 0xa5444c81df060e 0x77e139873d0316 0x1a3c0e581110561 0x1d1c13981df01ae) (w 0x138e38b85bd058a 0x138c06f81df0e2d 0x77e16287470b7a 0x36606980d90d1d)) (q (w 0x7ba14cc2f50531 0xaac48081af006a 0x1a3a0efc0ad03be 0xab403082ab8f1e) (w 0x9cc14c80ad03be 0x1044199821483bf 0x21542cd846b07e6 0x64c0c681910b9a))) (q (q (w 0x9cc2de82930596 0x1d0c0ef80b50e66 0x44415540b38166 0x2cc3a388110216) (w 0x107a059c71704e6 0x1d419340b5902e 0x85607688f083bf 0x19fa14cc39d06d1)) (q (w 0x120c2fc42ab8cbe 0x17f42e142c58aba 0x2552271c539064f 0x182c2e248178c02) (w 0x1cda2e2c5b7086e 0x147c38b85310dce 0x17aa298c5c50e56 0x2322373c5cd0916)))) (q (q (q (w 0x85436d45318a62 0x1c7c2e2872b0a62 0xf7c42e45318166 0x1a3a2e2c6bd0df2) (w 0x1be6099807d00ee 0xbea44cc4b51241 0x23260be81031226 0x4f407e807d0d1d)) (q (w 0x240621e8187026e 0x225418781c903d1 0x1f40d7813d051e 0x62c07e84270d1e) (w 0x24e61ac80d90e7a 0x5ac0c2824d0d79 0x1cbc21681370906 0x24e421c80d91202))) (q (q (w 0x1202126c71706b2 0x10e400c8a9708b6 0x1af625d85bd01ba 0x1af4480c4390855) (w 0x93650b872f049a 0x93206cc0d911b9 0xdd4103424d87fa 0x7242ab86bd912a)) (q (w 0x13840d881eb09fa 0x1ccc38b825f0b76 0x1cf40c5851f0a4e 0x1af246ec5310e86) (w 0x97c2ab81eb0392 0x6c427e873d0316 0x1af629584e10b76 0x2254148892311b5))))))))) (q (q (q (q (q (q (q (q (w 0x7ac0f981cf0392 0x1cba46dc73d0316 0x5ac0c1817f0b8a 0x23c04045c5862a) (w 0x92428d824300b6 0x171444a81c90ada 0x97c29788db035e 0x28ec17187170b7a)) (q (w 0x1c7c126873d0316 0x85438f40818166 0xffc4f842158166 0x236c37c87470512) (w 0xc542de80dd0c0a 0x5ec1718333063a 0x1b6c0718a3b09e6 0x1ccc46e821511e2))) (q (q (w 0x63412f852f0d7a 0x1cac059871f0326 0x220a040c7170102 0x237a126c6050ad2) (w 0xb741ba428982f6 0x5b409643758b76 0x16ec03b80d88d7b 0x1a3c0b5815e81b3)) (q (w 0x1a405f8035025a 0x24a4493868e82bf 0x7cc02c85bb0e52 0xdd4201853503d6) (w 0x1be60d8873d0316 0xd434780ad02bd 0x1b6c11c823b0df2 0x7ac02c80d903b2)))) (q (q (q (w 0xdd4201853503e6 0x2cc39e818b0362 0x277206cc7170102 0xaaa0afc73d0316) (w 0x173442a859b089a 0xb2c16f815f0e8e 0x1c5c1df825f0b8a 0x28ec286850f05c6)) (q (w 0x6440c789890a9e 0x1c8c0c9818d0016 0x148410a872b0e76 0x1d0c04087370e66) (w 0x364059871f0a62 0x225417889048017 0x1b6a059ca23125a 0x13cc199800b106e))) (q (q (w 0x1ccc2908193031a 0x1d0c040873701b2 0xd2c395400b8a62 0x1ccc290850f0016) (w 0x1d0c040873701b2 0x2e0c9818f0a62 0x21c2040c2f7109d 0x215a06cc51707a2)) (q (w 0x644005871b031a 0x57e06c87048017 0x62e245834b10f9 0x2d20c6c5a70821) (w 0x38c2d68423121e 0x63e24582b3055a 0x1a1a006c00d0dc9 0xca426f41918652))))) (q (q (q (q (w 0x8562da89d28327 0x2a4226fca3d0019 0x16f400c453187fa 0x1716290893a8033) (w 0x2672343c52111f5 0x98c4b9468f8a42 0x77e08981de8db7 0x1b1a124c52f0491)) (q (w 0x14844c446c78a7a 0x4e2de80128dcb 0x2ca367c7350d9d 0x91c1ab40b38c0a) (w 0x84e13b821286af 0x224a009c3ff0025 0x31c4b746f9872e 0x844e447178016))) (q (q (w 0x1c7e0d182848e37 0xdba233c60308cd 0x39c210472387ae 0x1cae1a5872987ee) (w 0x27e22e1c5390b85 0xa9c15281bd0572 0x14dc0f5472f8016 0x894432850c8e67)) (q (w 0x13dc1a14225844e 0xcba113ca97008a 0x16bc01b81b700ee 0xd2c28541b7832a) (w 0x1ea239bc4dd09ef 0xfce20e836907e6 0x7ba39dc0ed0251 0x1a7239ec0770396)))) (q (q (q (w 0x1f0a3a1c10701fa 0x1a5424a47478c1e 0x37c4ef44958cae 0x3bc13782a68d2b) (w 0x3f406981368f53 0x215e49887aa81a7 0x16f400c8439111d 0x7243dd885701ba)) (q (w 0x225420181e90376 0x1f400a87bf0f72 0x3740d7828f04ea 0x4f200cc78f0b5e) (w 0x2a1242bc441030e 0x1c32432c0dd00fa 0x215243ec7071262 0x122c48e488f88ee))) (q (q (w 0x21f6447887c9127 0x21f43d688930f89 0xf7c0b884cc90fb 0x1c5436b889388ee) (w 0x7644f1887d11b7 0x18140dd852f0b02 0x213c18881e903e6 0x38c16581af0022)) (q (w 0x1c4444787d890fb 0x223e16582fd05de 0x2254201823d03d1 0x223c43e423d8a8e) (w 0xa3c16f878f04e6 0x59243ec015035e 0x116c22f88950476 0x10441d88481071e)))))) (q (q (q (q (q (w 0xc440f4887d007e 0x223c2d785bd109e 0x6bc14782df0f1e 0x14d44574165802a) (w 0x5ec0b281328477 0x219421c823b0032 0x4403e81af1252 0x1204208401981ba)) (q (w 0xe0c1c6832b02cb 0xc4612f81e88477 0x16bc13b823b00c2 0x117e2de82950332) (w 0x8ea3c7c4770bc9 0x6542de80ff01f2 0x37400c812f08be 0xffc07f832e90cb))) (q (q (w 0x37422f819510ca 0x212222fc12f0032 0x6642d7823b00ee 0x16f410981b1052a) (w 0x219622f801901ba 0xe2c2a283f10b11 0x7a40e38895070e 0x8f40c2830f0626)) (q (w 0x9dc11d80770266 0x16f414a81990b5e 0x61616e801901ba 0x4cc18683130be9) (w 0x21541ff87d9036e 0xd0c24084770822 0x151c1c3838f0e22 0xb2c06e85bd0a96)))) (q (q (q (w 0x117c06e8848847b 0x16f40db823a861b 0x5920dbc19501ba 0x12e452e41658686) (w 0xe941f8c6050b0e 0xebe1c0831d075e 0x10441d583a307e1 0xc740b28381075e)) (q (w 0xffc311814905de 0x4c40f28077036e 0x8f444a8403061a 0x117c4328185032a) (w 0x3742de82df05ba 0x592098c4390032 0x292400c8387071e 0x16f406e82930b5e))) (q (q (w 0x6a412f82890262 0x16f409888ed051e 0x100c144413181ba 0xa4c14782750352) (w 0x1cc43df80dd0b7a 0x71c0f441858262 0x18340ee8132847b 0x71c35a827701f2)) (q (w 0x15341f8428981ba 0x13741b784f107ae 0x146a186c7ab0696 0x21c418687bb0ada) (w 0x79429381650702 0x18343dc8149033a 0x9dc1ff82130c46 0x1a409780770d6a))))) (q (q (q (q (w 0x1f0421c80dd0b7a 0xb7c177831d0886 0x5ec14482dd0806 0x1efc3988185112a) (w 0x1ad2097c0190262 0x4bc09980ff01f2 0x6406e813102f6 0x4c60f28a84825f)) (q (w 0x640f8809b036d 0x78c09e409b8362 0x4c04d4165861e 0x37409781650362) (w 0x100c11e82068137 0x26dc11d838f00ee 0xb740cc85af04ee 0x16f4147829505be))) (q (q (w 0x596097801901ba 0x4bc06e81dd1509 0x5ec513418582ca 0x16bc13b840f0656) (w 0x6406e85bd0526 0x660b28195025e 0x61400c81310135 0x6606e812f02ca)) (q (w 0x26e28e854711e9 0x4be22684530989 0x3d2098c4530cfd 0x59615282a3009e) (w 0x61602b805b0861 0x6de2e9848f0bd5 0x20b2109c7ef0bd9 0x8ee005848f0922)))) (q (q (q (w 0x184211ec00b11f9 0x2c00742898016 0xc360058614801f 0x185a187c00b0c41) (w 0x2c30e438f8016 0xfc60058658875f 0x19521ffc00b0cb5 0x2c30d44538016)) (q (w 0x12e6005865088bf 0x1dea0fcc00b03f1 0x2c41646118016 0x185e005896c8c2b) (w 0x95a30dc00b0cc1 0x2c4fc42578016 0x188600587948c3b 0x214a328c00b0fe5))) (q (q (w 0x2c05c46558016 0x2e61ec86148017 0x196637a84390f69 0x196421b84430dd1) (w 0xebc32681c28cb3 0x19861d783f08cb7 0x7023bdc7e90561 0x1ad20e0c4530c96)) (q (w 0x1efc0108017003a 0x1fce187837e8f2b 0x20b61ec834706d1 0x21260de82e710cd) (w 0xaba429c1971115 0x2352432c5af0212 0x1a4423d487d8212 0x114622886918ca6))))))) (q (q (q (q (q (q (w 0x222e17d835d0861 0xa04141802d0fcd 0x87c10b831a8fcf 0x17341418776842f) (w 0x107210fc5e30b26 0x208a447c491068e 0x6841404823861a 0x73c1ac851891bb)) (q (w 0x1224242867a91bf 0xabc0e2886a91e3 0x3b4152486b8566 0x73428e48f584ce) (w 0x23f612f875c91f7 0x1c42482c48b0fc1 0x16c438490f85ae 0x249e29485169247))) (q (q (w 0x145249cc52b09f9 0x15242a3851700ca 0x25b60e6875c9277 0xac24b7c35914e9) (w 0x104c3c349738212 0x4ec056813c9313 0x180630085f4933b 0x1c9242bc0db10ad)) (q (w 0xff42d849c9859e 0x16f413985490a96 0x27760c484d893a7 0x151c2a4896d0a2d) (w 0x277e1a2851a92db 0x14524f1c0ed052d 0x1c424f8c5490a8e 0x22924fcc12b02da)))) (q (q (q (w 0x227a452c2b5068a 0x166a4ffc2a70b32 0x3bc20f4a038152 0x283e06a81369413) (w 0x284e07e80d50271 0x21c240fc359103d 0x207427e493b9276 0x151410282030f8e)) (q (w 0x2274151481d8a92 0x3b44b5889e913b 0x15242a388fa9447 0x28ee2dc84fc91f7) (w 0x20763e385bb1039 0x28f6105820f09e1 0xaca520c3091041 0x1f8c3ee4a43822a))) (q (q (w 0x23fe1a588fe948b 0x24661a980f11231 0x1702523c1030861 0xffc35845c180ca) (w 0x293e032835c949b 0x21e2528c5cd0bc1 0xebc3264a538c16 0x11b411e4a578f32)) (q (w 0x294c29c875c94b3 0x7fc170831694a7 0x1c420ffc8fd040a 0x165427b420582de) (w 0xbd45214a5d8fba 0x298623b87109487 0xd72531c4810811 0x29842664a6580be))))) (q (q (q (q (w 0x8161eb87bf040a 0x151c2a582fd0be9 0x10d42184a698c0a 0x38c07687b30946) (w 0x1614297875c94d7 0x29ce47e85450a8e 0x27441b7806f04ad 0x206c3f182a50a12)) (q (w 0x99c3ce853b10ce 0x32c061861c94eb 0x151c102858894f7 0xc72102c8fd0a8a) (w 0x5843884a7d85ea 0x27e2540c7730e23 0xf5c1b7834514d6 0x16241f786d300e2))) (q (q (w 0x151c47e85850a3e 0x95c22949f98a8a 0x2a164e987b294d7 0x161428f836f0696) (w 0xfbc369807107ae 0x23f42a285470b12 0x10ac17189aa950f 0x1ecc21a83fd03fe)) (q (w 0x2a1c1b783450696 0x1b4c03889f90f0e 0x29cc3e6820507de 0x16142c4851f07ae) (w 0x1f6447e85450a8e 0x25d2102c6f314d2 0x6bc438866d07fa 0x16f40f881f300ca)))) (q (q (q (w 0x2074293836f00d2 0x23f42a4838b0a96 0xd1452987d507ae 0x15142dc84fa8a97) (w 0x82c22949758a92 0x47c12b882b0506 0x99c3ce853b00de 0xccc4ba87c69357)) (q (w 0x26ac1b7836b0a4e 0x219c15382e705ca 0x1dcc13385170376 0xf5c2a485470a96) (w 0x207c1a28a530faa 0x27c41a2887f0f66 0x23f42c385490406 0x1f6414d85450a8e))) (q (q (w 0x11b4262420394d2 0x1e7429d89d10cf6 0x4a41378a028a97 0xdc419c8257071e) (w 0xd8c4a981f2903f 0xd242a5881f00d2 0x173447e879d069e 0x1f5426e852113da)) (q (w 0x1a40f8495394a6 0x17141b781bb13e3 0xf5c40e852112a6 0x15142a388fd0b0e) (w 0x80c3e68a690fb2 0x237240eca530faa 0x8f451048dd85aa 0x29d417288dd0c2a)))))) (q (q (q (q (q (w 0x13742cd89ed025e 0x2124133879d0a76 0x294c3ea85250b9a 0x47c4e489aa91bb) (w 0x30c16a872e92a7 0x7b40ce882b0502 0x1bc4a982a70376 0x25d4199837100d2)) (q (w 0x212429288dd0f8e 0x14ec40e877304ce 0x23f42c383d70f3a 0x29a43ec85450a8e) (w 0x294c3ea82030f9a 0x122c51742038eba 0x1ecc4e98a808e5f 0x1f544b687cd0e5e))) (q (q (w 0x1f64101878714a6 0x80e30787bf14d2 0x1f6240ec8a10505 0x1cbc54247118e22) (w 0x13ba450ca530faa 0x1bc1b184f3140a 0xd242a58645103e 0x27b42e6879d069e)) (q (w 0x23433644ef89ba 0x5fc1c780a1014a 0x7a4369854b035e 0x1a403780710abe) (w 0xdbc28581bb037e 0x23f43ce84ef0b8a 0x22843c384dd13da 0x13be52987d50ee6)))) (q (q (q (w 0x152e1658a6110a9 0x178c1368a3d0c29 0x19ec33e84bd0b36 0x206c42387e10ac2) (w 0x152c18a82e312c2 0xf641ef86d302fe 0x22843c3818b09de 0x13744f687110ee6)) (q (w 0x14bc29a87cd0f8e 0x173447e879d0a76 0x29a43ec851f0b02 0x1fca0c5c60f0f7e) (w 0x9a414044ef8186 0x80c0c5875c8a97 0x12342af85ea8317 0x1bcc0c582048407))) (q (q (w 0x81601786168317 0x185e251843509a1 0xd2c1fa848f0839 0x1a8622f86a08de7) (w 0x13321f0c68307c1 0x1a0e1ed83710736 0xf6c19a89990999 0x173c22585de8e23)) (q (w 0x39c075830e903f 0x174416785e081cf 0xacc0318870908f 0x22861c581cd11f6) (w 0x27fa46ec34d071d 0x23ee076804d0096 0x24824a9c4b90c91 0x254c0e1496d822a))))) (q (q (q (q (w 0x25d6307831c92a7 0x62c0c388fd05ea 0x23f417189749333 0x62a4bac18b030e) (w 0x110409b49ab81ba 0x26ac0c589c9830e 0x27b42a8861493a7 0x183c18f82cb0bc2)) (q (w 0x9b4116883b0f8e 0xaa433682650b2e 0x38c07c80ff054a 0xf0c24789ab13a6) (w 0x14ec4ba87e10bda 0x61c2e688fd0f3a 0x20ee4cc87870316 0x4ec48981850cd9))) (q (q (w 0x34c25181030316 0x61c41d87b3087a 0xe420540d38316 0x244e220818a9077) (w 0x34c17a860f03fd 0x3e403e866c83ff 0x1d745418a27027a 0x61c39280bf1226)) (q (w 0x1e1c06987730316 0x34c3b9890f03fe 0x6ec28840d38f7e 0x244e0dd82a883ff) (w 0x20623f7c7ef0bc5 0xfbc2c449758c0e 0x62c47e89749333 0x34e06987d90f7e)))) (q (q (q (w 0x23f42a285471235 0x34e069851f0f7e 0x12ec0c580190eb9 0x23fc3e647bf81a6) (w 0x105441088a10376 0x34c24582f50316 0x114c31680ce9043 0x178432a820d07ee)) (q (w 0xa0401685cd02c2 0xb9c18a82cb0e4a 0x23f429d82e305ca 0x99c069818b0236) (w 0x5ec41087870fc2 0x1dcc06987d90916 0x14ee0c5875d0f7e 0x290232ac93b0a29))) (q (q (w 0x160405047d98376 0x2286078838e9043 0x18ae144862b019d 0xe2c2a3852f0ca9) (w 0x29a429d46558a92 0x24660df89188a77 0x246e11482310a19 0x2fc03e84390271)) (q (w 0x9ec0e582830cda 0x4e615782b304ca 0xb40b2800f0c65 0x219c140804f014e) (w 0x59613387250826 0x1ecc17181090271 0x1dcc0c5875d0a76 0x10e409b41398f7e)))))))) (q (q (q (q (q (q (q (w 0x24ee05f818b02d6 0x132c1ef8a930da5 0x2fc0c580d31276 0x6ec03e81e881a7) (w 0x41c07e82a70cda 0x34c0c588fd01c6 0x99c3928281033a 0x14ec3d981390f0e)) (q (w 0x34e3df87730eba 0x7345278439085d 0x62c1c582b310ca 0x5943c3413985ea) (w 0x1ecc08d879d0272 0x1efc3b980d30a76 0x262209cc18b0eba 0x62c09c80e30212))) (q (q (w 0x1dcc069853b0f66 0xd0c41b40d38f7e 0x14ec3d9818b070e 0x26ac524828f035e) (w 0x4e63ae80d30596 0x4e43b9890f01a5 0x4e603b87fc81a7 0x62c1fe84390859)) (q (w 0x34c241853b0f66 0x62c29d87b30206 0x1f3432a875c81a7 0x34c52987d50a4a) (w 0x269c0ee8a1282cb 0x1f1c2dc84fb09fa 0x237c21c85170a4e 0x14943e6875d02ca)))) (q (q (q (w 0x1f540c580d30a3e 0x151c2a2854914a6 0xc3c1a9842081a7 0x113c2cd416581ce) (w 0xe1e1df88128317 0x17821c5c4a908cd 0x198c175444f8aa2 0x74e0e9851888cf)) (q (w 0xbb41798197040d 0xbb606982af0562 0xbce2a185410b35 0x19a29dc5d306fd) (w 0xae42f74067811a 0x15a44a245458baa 0x7404b45478a52 0x59c1f183ef07d2))) (q (q (w 0x152a04bc0d309aa 0xe742f24549859e 0xa7c11984528a97 0x75a32ac26d053a) (w 0x3bc055405d80ba 0x13842b489268157 0x19b617b85f683af 0x257a369c52909f5)) (q (w 0x1384369475d81de 0xbc606982f08da7 0x2132103c0d3040d 0x34c177477381a6) (w 0x1e1e069888285df 0x241a3cec0d31129 0x34c4a747b381a6 0x1f1e06989168f7f))))) (q (q (q (q (w 0xc1a11bc0d3046d 0x34c4a1430781a6 0xc0e06983028f9b 0x1e7a3a0c0d30e81) (w 0x34c00b479f81a6 0x76069801c802f 0x2502010c0d30041 0x34c4e647d581a6)) (q (w 0x213606989be906f 0x8fa11ac0d30469 0x34c059423f81a6 0x220e0698a148167) (w 0x100a125c0d30495 0x34c38d440381a6 0x936069824c8e37 0x214a435c0d310d5))) (q (q (w 0x29c41140d381a6 0x17444bd4853801a 0x5ec0c186ea8ba3 0x23f630787c6912b) (w 0xaca483c0170d6d 0x15a428a490f8222 0x249e48f86aa922f 0x125216dc45f05b5)) (q (w 0x5fc35d445f8c42 0x24ee2978778892b 0x1c224a0c26711a5 0x7448349438306) (w 0x155c27e49078042 0x253e29a8557835a 0x249a4afc8b70fcd 0x66400a801b032e)))) (q (q (q (w 0x16a42fb4927803e 0x25d608083091022 0x25ee00b80210d31 0x1e620a5c14b02cd) (w 0x164c1404989930e 0xd3421049ab8bc6 0x137427949bf81e2 0x274e2ae85f8939b)) (q (w 0x27e615685ad0a31 0xc72501c0e31021 0xbfc10342f185e2 0x13743cc42ff860a) (w 0x14442943058c92 0x173c2cd4a05883a 0x285613d86889427 0x1c124bdc01d12f5))) (q (q (w 0x70a510c6890b5a 0x1ea43ae8a278452 0x28f60e682ac945f 0xda2520c0ad0d6d) (w 0x8341404397872e 0xbd4307884e9493 0x28862978a20949f 0x294e25c866305d1)) (q (w 0x6ec0e6850d0f95 0xbca530c5410a7e 0x36428c42f384ce 0x2246448836c81b3) (w 0x8c416dc20f05b5 0x9cc4ea879c94d3 0x29ce49181f093ab 0x1e9253ac0710da9)))))) (q (q (q (q (q (w 0x145a540c0f901fe 0x11ac2f24a858ada 0x2a461cc8368950f 0x17fa54cc0f90d55) (w 0x1dc34e45ff8a72 0x9d40d482069537 0x143254ec293051e 0x86418f4a9f837a)) (q (w 0x8ea10cc1830f9a 0xc2c1814aa18aa2 0xc2e22285fe8607 0x29ca222c07106dd) (w 0x9e43f483d10806 0x17fe0e686891442 0x146a344c06b0251 0xbfc4354a218aba))) (q (q (w 0x29ce07f8a9890d7 0x2a6607f80f90d39 0x186a4abc2cb12ad 0x1a842a94aa38452) (w 0x24ce2ae89328d43 0x1362491c3d11245 0x5ac0934aa587d2 0x2a8e16a8aa2954f)) (q (w 0x2aa60ca819703d5 0x1fca555c2d50c35 0x19823f9c35306a2 0xd145104661837e) (w 0x9e454282069443 0x2ab617f82b50b5a 0x1f52557c3df06dd 0x15d428b457d8afa)))) (q (q (q (w 0x25c2069c20701a6 0x28823eac5690ad6 0x14a45184a218376 0x21f621c887c9463) (w 0xe2a539c10114e5 0x34411438b8302 0x2ae13780aa9047 0x862040c6050101)) (q (w 0x23b454e4219832a 0x232625188c891db 0x8923f9c3250fe5 0x1c5174225837a) (w 0x26d617289b4800f 0x1cda2ffc52f0bfd 0xfdc05547378a46 0x232621e88c88157))) (q (q (w 0x1d5a517c5a90569 0x28842f84a9d8a4e 0x22762458861113a 0x34a558c5ad055d) (w 0x1f42201c40310ee 0x1f12559c7c90a42 0xb8c2f847c58a4a 0x146c2d6855d056a)) (q (w 0x107c1a280e30a32 0x1dba430c48b10c2 0x44434e4ab58a4a 0x2ade29287828223) (w 0x2ae639a85210e71 0x145a3e2c5270f89 0x65c0cd87490ad2 0x2af629386ec9577))))) (q (q (q (q (w 0xa1255fc5270e69 0x3ac20f426b84d6 0x2b0e08586b69583 0x57a49cc4e11271) (w 0x6cc457415f839a 0x1fa44524ac589c2 0x17ac171855d0a36 0x122c43085910fc6)) (q (w 0xcc419687048a37 0xfd42e984588e0b 0xe8c1a14459891e 0x115c31c81428ba7) (w 0x18e613482828287 0xb8c28e85ad0559 0x2d43f183450aba 0x107228ec41f0846))) (q (q (w 0x17c43f1855d121a 0x15744ef8a228be3 0x3b448980ed0426 0x107c0a681428427) (w 0x70c1fb80ab0c92 0x1ac03782b90cb6 0x1cec09387250452 0x1413388f5054e)) (q (w 0x196a0a1c0ed0536 0x288405a41c387ee 0x218643f82970e77 0xa5c20f82e70385) (w 0x3b414d8005058e 0x122c07688608387 0x122c3f1889c90c3 0x22960298422913b)))) (q (q (q (w 0xdb2486c0f1054e 0x841954913868a 0xcf44efc391003a 0x73428d4a218682) (w 0x8bc08f8a6c8a37 0x18441df89b0845f 0xdc2308c423016a 0x19bc19d49b18246)) (q (w 0x2b261ca836c958f 0x2d420f82310fc5 0x22940e146118c22 0x1c520e1c0ed052e) (w 0xfd420f48a58192 0x343154acb891e 0x18ac01682808c57 0x28261fb8a08959b))) (q (q (w 0x1f94265846f1325 0x214c1fb841e9327 0x3ec50a48538c56 0x35406d86b4942b) (w 0x26e61ff89b8959f 0x1faa568c0cd0e3d 0x274c4754ad38192 0x3b40648a4a95ab)) (q (w 0xa460d482909497 0xab256bc0890139 0x1c45574a35946a 0x2b6e24d8a6695b3) (w 0x28fa454c16b1151 0x5b43f64a3f85fa 0xb1616288ea95bb 0x288c47582e313a5))))))) (q (q (q (q (q (q (w 0x129c26b49d381da 0x120c2114adf87c6 0xfc24e9c0ed13a6 0x8b430a4ae185ca) (w 0xf6c23a84cc95c7 0x2b96127820688eb 0x2522573ca090c55 0x3742084ae98202)) (q (w 0x17ac118856495d7 0x1f8e2c887e315db 0x7a2577c16b0639 0xf6c1bf41e984ba) (w 0x2b36566872495e3 0x1f2a450c0ef1141 0x27f2579c53f0e6e 0x1cdc4988657045a))) (q (q (w 0xac19d49fd95e6 0x22b2579c36f06d2 0x274a456c9bf0096 0x30c18749bf8696) (w 0x99c5664af58196 0x165420b850a959b 0x2be6046869c95ef 0x2bde57b81630a1d)) (q (w 0xc52085c10b0221 0x149c385411185de 0x2bf629287d095f7 0x19d257fc18109a9) (w 0x18d437b467581ce 0x1d9e3b389d28c6b 0x1aca4b5c96b1249 0x35454d4b0181be)))) (q (q (q (w 0x270603789c09537 0xd4e07583530845 0x295e1a5872b14ad 0x2c0e47582a10a21) (w 0x288c48e85e911d5 0x9744534b0581da 0x2c1e053862a914f 0x2c262ea82e50bdd)) (q (w 0x74428a8877040d 0x17d42d285d70bb2 0xbdc30285691106 0x1f5c39f852f1617) (w 0x2c363ad87cb0f0a 0x2c3e3d881150f09 0xbdc29289030565 0x2c3c3eb85410a7e))) (q (q (w 0x1f5a481cb0d0f0a 0x1ec448187d3102e 0xff421a842a9207 0x2c3e2d18810961b) (w 0x2c461c483d313d5 0x10aa2b5c56b1289 0x76c18b49458b42 0x298429287ca9627)) (q (w 0x14fc12c47cb839a 0x1f2c4a442598a82 0x1e143d8875b022a 0x120c08a85308f97) (w 0x240c3e587d3132e 0xe3a3e5c7850f62 0x11c431547d38196 0x240e006838f0cf6))))) (q (q (q (q (w 0x154a1d0c3a10109 0xee44064553873a 0x12cc1ae480d93f6 0x1940ea4a61885e) (w 0x8fa0eac5170a2a 0x24b43d987cd05ba 0x2c5605d835c925b 0x276609589d906dd)) (q (w 0x2c5e0cc819b0b61 0x19b258cc0650569 0x127c5454b1b8936 0x109e213835e9517) (w 0x15ce2b983550a29 0x2c760958027024d 0x1962a3806503ad 0x288458fc47f0811))) (q (q (w 0x168c2d78a969643 0x214e57388529647 0x6d60da8929115d 0x143a457c46d06fd) (w 0x1a3c095804b009a 0xcb4197842a8097 0x24a623b8022809b 0x293a56ac4a915a9)) (q (w 0x1f43824a4f8306 0x28540e681ef0e7a 0x1cf63ce88ec8e0b 0x2aa2440c5331101) (w 0x14dc39a4a1584be 0x2b9e2fe85c89553 0x66c0cb801b01b1 0xfd4225841c81b3)))) (q (q (q (w 0xe5e1cd8396964b 0xe42214c4290925 0x2c9e26b84d3074a 0x1832543ca870815) (w 0x28ea594c1950332 0x247251dc19b032a 0x298443e4b2b8542 0x21f621c83fd0212)) (q (w 0x298619984ed150d 0x1c724fac9fb13e9 0xef430a4a879652 0x6fc34782a69653) (w 0x114c322838f034e 0x1442347c73f0e4e 0xdba0dfc1bf069e 0xff450e4b2d8a4a))) (q (q (w 0x6c36e85010872 0x5400f869f0fee 0x8a50ec6dd0036 0x2a0c45ec0bf117a) (w 0x1b7400d8015003e 0x25fc062868e965f 0x11dc392885f116e 0x1bec1338ad105ae)) (q (w 0x11043988931037a 0x1a3e36e8267165e 0x22f237dc2d70045 0x22f600d8015003e) (w 0x314133847712bd 0x257e39382d70e4a 0x8c4af89c90e61 0x22f400d8015003e)))))) (q (q (q (q (q (w 0x246434786dd04ce 0x99c45e468f8a4a 0x1d1436e8443026e 0x1a3e36e817b0d1e) (w 0xfdc2f48aab0ca1 0x249447584230b22 0xa9c48c81bd0696 0x99c39f8727054a)) (q (w 0x147c50e868f01c6 0x1cfe50a87188e4f 0x7c3938a150d31 0xd72393c01b002a) (w 0x29cc15948bd8792 0x7c39386ab05ea 0x1b740cb801b002a 0x1c7430686dc8e4f))) (q (q (w 0x1c9e0cc81950e4e 0xc424afcae70db9 0xc72188c197032a 0xc4434c49c984c6) (w 0x257c3d28b2d00d2 0xf6400d8015003e 0x80a188c7270692 0xd24292850b0b1e)) (q (w 0x1c9c18887490abe 0x1cd429b8a148d33 0x1cca29bc7ff0e32 0x148c39a871904be) (w 0x1d1429b8197032a 0xc443a4855f0d32 0x1c62188c7270692 0x14de28f87ff1552)))) (q (q (q (w 0x124434f87f70861 0x6c00a801f0906 0xd2429b8a328d33 0x1c9c18887310abe) (w 0x16d44ad45378dba 0x5400f85370d3a 0xc4439886dd0036 0x12844148b268a6f)) (q (w 0xbf456a4733887a 0x183435b868f01c6 0x249c30387330e5a 0x1cc40c381950332) (w 0x14941a486dd0622 0x7c00a85370f4a 0x6c39383b506ba 0x124440945378a02))) (q (q (w 0x10f434c88128c1b 0x1d242af860d0d3e 0xc44398835d0a6e 0x1b7400d8015003e) (w 0xc4639383b50a02 0x66e0cd819511c9 0x6c0cc89db0529 0xd1c2114199832a)) (q (w 0x14de0c18908876b 0x134a306c42b117a 0x11f4269468f874a 0x181c250860c8d33) (w 0x65c0ca81e88c1b 0x6662de819883d3 0xebc1fa848f1581 0x32c06480c308f6))))) (q (q (q (q (w 0x60c04a447b8d16 0xff450b40958c0e 0x10f408188448d17 0x1cce21b8a108e4f) (w 0x27541568b131111 0x16f4204473584e6 0x11dc4ed84108813 0x298a414c5bd08d6)) (q (w 0x2baa422c5b50886 0x126405d48898b7a 0x17642018514917b 0x15a429785a50bae) (w 0x1082201c60314ce 0xfbc4ee44218b22 0x18448f45d98c1e 0xc32030c273127e))) (q (q (w 0x137402588e58186 0x54c1ef83a0923f 0xdfc31e8627028a 0x1e9c3eb84cd0732) (w 0x8342f185cf12fe 0x31406685e51356 0x11dc13f82d7043e 0x2a4c3b041458912)) (q (w 0xe3c4a0878b0202 0x1bdc3d387d711e2 0x1fc29a81f28743 0x153c3e489b30ec2) (w 0x6742f185910742 0x31406685e51356 0x11dc13f82d7043e 0x1bdc0a281710dae)))) (q (q (q (w 0x2bf44c38924828b 0x1f443d384e50fce 0x1fcc0a2841c8743 0x1f441d087c90a9e) (w 0x16442c785930fae 0x179410685e30b9e 0x2fc06680c50192 0xb5c4d5827f043e)) (q (w 0x20b433d414588ee 0x1c143c588d3071e 0x13ac276854f0a5e 0x6743d387d70e92) (w 0x1f242dc89388743 0x1bdc3b081450742 0x153406480cd018a 0x164c2c885cf033a))) (q (q (w 0x178c4d585e5043e 0x51613f847705ae 0x295a10fc60b0d09 0x1c521d0c06f00d6) (w 0x11cc26644eb82de 0xd542b5462787b6 0x89e113840e8ad7 0x2be2342c60b1101)) (q (w 0x5e409a809901aa 0x4ec54d81368133 0x36c53c41799532 0x170a0bcc17d02f2) (w 0x1d842e1c60b0b6a 0xff439947058fb6 0x434089869c8e67 0x249e0d987609103)))))))))) (q (q (q (q (w 0x2bf427088df0ec1 0x2c7c4b849398a3e 0xff424f84991442 0x6cc34e49418b72) (w 0xad249cc9390ec2 0x23340e682070592 0x74608781d104f6 0x1ddc164c1b10ec1)) (q (w 0x1e2c4178760919b 0x1ddc05f819d1056 0xa1413280410d3a 0x256e0ce80bf0eee) (w 0x2b43b081ad05d9 0x1e2c142826512b6 0x67416487771056 0x1d0c54742c9817e))) (q (q (w 0xff421c840f008a 0x2382176c5b90592 0x4d40b584cd07be 0x1143a1840d08d6) (w 0x16e41fe8439081e 0x4d617687c30592 0x1d8403f89a90dad 0xff421c840f0666)) (q (w 0xbb43e182c90b72 0x288209ac13500d2 0xbec217845b079e 0x1d0c09a8afd05db) (w 0x10e4207840d008a 0x16e41fe87050e92 0xff417641358592 0x11742b58a2085db)))) (q (q (q (w 0x24e417680b70b62 0x16e41fe874915fa 0x22023a1c4f5008a 0xb241fe840f008a) (w 0x9843b048e18b72 0x257e4d9858692b7 0x25c61e883d50861 0x26a636b83e712bd)) (q (w 0x26b61b489ad0989 0x222c04481850139 0x116c0fd824f0482 0x257c4b8871b0aee) (w 0x279c36b89ad07ae 0xccc54b81350dee 0x89c3a1846b09f2 0x11447082ed0e0a))) (q (q (w 0xb241fe840f081a 0x24823a1c7490b72 0x23843a187c31282 0x9040348ad68e87) (w 0x212c1b681fb049e 0xe3a0fdc433068a 0x1a74035806f014a 0xd141ac867b06da)) (q (w 0x7ec3ea84330892 0x27a423a83d712be 0x1c540b78477099a 0x279c36b87a70fae) (w 0x13e402283330f86 0x1bdc3a18435067a 0xfdc3fd026a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,1324114371378864147),(5,32040223829836485148057604),(6,548888),(7,1805979735667294212),(9,125358822563987),(11,119860593524869),(12,123157450399897),(14,119860593524871),(16,119860593524883),(17,80273342496796),(25,7674638256168252850309),(29,66800826099900788803485832),(33,1098999269854691461),(37,299612925378856203508879925255),(38,67103352950414751847989380),(46,1035923583082487951),(48,140200014946439),(50,140203236565127),(51,7305658333200229924999),(64,140200014848160),(74,140202833838288),(75,5192853998656006587547736383684758),(76,42207370302446608501237884134378995838),(77,631419243840446821342454792354),(85,391843405895991315),(87,999919528296767638),(89,140199880573088),(90,572017632124526614),(92,2150175605558518084890695901233196),(93,999917878962176135),(105,631419546256495266526410383522),(108,127558852722851),(115,15089828501747556081668),(133,1144014920800567422),(136,846773498512949408),(151,53332421533776),(152,1801492083522560018),(154,9371977431967694266494),(156,972870438513459335),(161,3763527634444456501268),(162,76771438670024414465531933),(165,8191336241416805433486),(170,17114800357),(175,70126220951341721758015622),(176,69825498357789),(177,1648386740299874343),(178,1012666085185398941849200246788),(188,76775091553232561210859646),(194,999917878961578119),(197,441403896880578610),(198,1130537661654139028),(199,69822476669742844266422359),(200,218259904036963),(201,213861857525859),(204,12148039708),(205,1099005867796832419),(210,9445746397715736690841),(211,1315106069726666756),(218,1044961019779252357),(219,69826371084375),(220,1026919682631049348),(223,495453140528062471),(224,32038674285319895036256262),(225,38387158331941710465277956),(232,40546159962464591702682589648873865363),(233,8560329705973257527431),(234,71939646596776408078729384),(235,140203236565158),(236,1035927981531652230),(239,1040449722765156487),(244,92919672479880),(252,1806001728584532012),(253,42207694952242767460914259290670219368),(255,752161617890566214),(257,572024229798355023),(258,20856405592772658254225414),(259,102266259734690),(265,70126220505415531538866201),(266,136903963369620),(267,1153051809486839968),(268,140752589291685),(271,16711876777),(274,468430989786751023),(275,9003060565444788527252),(277,30239925592079),(279,468422194498838549),(282,140749636386961),(283,105015844151461),(285,2576128491667288936085707345477676),(286,314470321470415540720478142508),(287,12483698850),(292,127005338443912),(293,855787295776981137),(294,9408884439714316550316),(299,14647012062339038109700),(300,66527634972742),(309,29139474219027),(312,14905230450026009223186),(318,9408938480159858057363),(324,1751936540138848260),(327,103366241058964),(328,9002857884217955950761),(331,423386197419933718),(332,490949539357368390),(341,262470492332655769768214151186),(353,1153061708313141438),(354,5192928265382676990855906528378902),(355,423386197889835033),(356,9371977431967694233726),(365,32947139568993738032529436),(374,4685803661782650067628055927636100),(375,12819202210),(376,9445881480412837200032),(377,58829375463477),(381,69823657410009289765077124),(383,105015642783906),(385,1153061707238965410),(386,118478567708927282362368006),(387,1148522920622260386),(389,136904298537113),(390,1769950938648330244),(391,1842008532686258180),(392,10939588632),(400,80273342496835),(401,140200014692391),(403,140204444647656),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(413,1459221259950268420),(417,125358017388676),(425,463922444504342535),(427,9445777897071450554528),(429,14966907031),(430,126457663250566),(431,126458200121478),(442,125906632220841),(447,15053020595190753755202),(449,923326993851793540),(451,69825297244231),(453,140202833838225),(454,986377388634980484),(455,1787965337157812228),(456,119860593524899),(459,57180846399558),(464,257522661627167861782427672585),(467,1153052362061488304),(471,1823994134176776196),(474,51682885623830),(480,38387453479846891496267846),(482,140750240579753),(483,9371770247693338419295),(486,1153061706366836926),(496,262472305868950137102397882384),(504,1819512527466643500),(505,604181235552049050617540902982),(509,1751949738842415122),(511,1842030525603495980),(513,9408879932815751585954),(516,990910679371776181),(517,120960776175764),(521,34088551882774),(528,67625804152854),(531,1035947224662728838),(532,262472306053458114634320543810),(541,1121530463204942039),(546,468418346409467921),(551,67076987781165),(552,262472305979617089645590052891),(553,1783483730447679532),(556,572007736318550042),(559,17614218290707897049534109230584750124),(561,81001608947363808570089476),(562,8302034753247350751377),(563,1765480327390117934),(567,572010485097168925),(570,53331481591837),(573,67294743390343628106073905321132367893),(586,10804756496),(604,1769972931565568044),(623,5839020087),(625,140204444647593),(628,4501496501875354517541),(629,1143983581094486041),(631,17614096554156082120614521895129235460),(635,495453140528414807),(653,70126220757662195010773079),(654,69822218338743175975985174),(662,140754200461543),(664,136904097587350),(667,1153045214162247888),(669,123315119627687931564097602),(674,69825297096763),(675,140203236565190),(676,3959857188),(677,50582702825532),(681,1639370194458026028),(683,9003056068993060544681),(685,130307430383788),(689,1648386740300070990),(690,1648378493358686254),(691,1648386740299874350),(693,1044962122512654543),(697,9408884439714182652111),(699,1144045712428351662),(702,140203370356898),(736,972895731106242695),(737,2039977),(738,544992186539229222),(739,1130525566757953671),(740,17181909145),(744,53881573171255),(745,125358352932996),(748,123709823844497),(760,69823804758733514997424190),(767,8523359632990726799510),(768,1148555360645005502),(774,77077507516135194125549702),(776,38387158331941711203450884),(777,103366375375008),(778,262470492037476332793191841836),(779,1013430876867526816),(780,436899746758729745),(781,4649056922774018572332),(782,144296838723706290810476723457673614475268),(783,3318039),(784,2576128490155799620174094440783916),(785,99516138307731),(787,6510190624),(789,1033125766064871882756),(790,3252501),(794,1143996227424518168),(795,3350807),(796,32989308690452),(798,3350811),(799,3318049),(801,3219749),(802,3252517),(805,3252519),(807,3350823),(808,20272877106370138091793196425368715270),(809,14352044320389790793794),(810,8032106581893267862889342724923406),(811,14499618272979467206722),(812,119305065381912),(813,30830043577577798159613956),(815,14794766178158820032578),(816,17614360195764928077432756408097587204),(819,876636),(821,3350847),(822,1153061709118423223),(824,3252549),(825,3318085),(826,11990775497364351410180),(827,14942340130748496445506),(828,1824007332880343058),(829,14610298737421724516418),(830,1787978535861379090),(831,1801489334743490578),(832,1837518131762454546),(833,468427692728123400),(834,2040037),(835,544996034964398118),(836,13745371906055),(837,15101255833),(838,3318111),(839,77379554490087315038904480),(840,262472305979671133941301526556),(841,80273342496875),(842,896315842521899142),(844,9445746397715938082976),(845,1026900988382969956),(846,1143994578694602878),(847,963850593599782998),(848,32947139744644019507281964),(850,269902968788186869195566759980),(853,819735405523927094),(854,1035908187637710950),(857,684627416702812184),(858,1008886589873487968),(859,810728206269186100),(862,130618134431408136),(863,657604719426961424),(867,15053034108739421585474),(868,1117012568181407864),(871,1153046861079937040),(873,1099008066954502340),(877,17114300561),(882,544994935452770340),(883,69826371133527),(889,69825901322327),(892,57181383303245),(893,657599221734023221),(898,17046683768),(904,3837377684776531107872),(907,14942159953224739758086),(909,981897982156251301),(911,454892702778163205),(913,114905944997896),(914,32989040254996),(915,123709488152729),(916,47833453633555),(917,56630687506451),(919,6752080354657738432599),(921,136903627669652),(922,77380255322228784104808610),(923,60480052568151),(925,574473998380395573308752715798),(926,9002826355171669590164),(927,1900707),(928,9408663734191759048854),(929,9371977432520805621886),(931,141304290852960),(936,92369245610118),(942,47832917008403),(947,42540468449073062679424203170161000473),(953,77379554463061318557016224),(956,1148545463832068262),(957,8781695141205171814550),(963,9445804950009255690412),(967,59380137951261),(969,1144039658134380649),(970,1008926177124515936),(971,1026920778719633462),(972,88859885128367218314625030),(973,1026919679208005684),(974,103915996954786),(975,1148544910854791304),(976,824251101054427268),(977,31435650401713008331137047),(978,1116972980930379896),(980,47832447107091),(985,140750106149024),(991,9445881510652762488994),(994,126459139006569),(995,1153022122068820128),(997,7181353014),(998,1153045211477541026),(1001,119988322805674200805818374),(1004,140200014716967),(1006,56631157776466),(1007,463924093772251215),(1008,8523595838),(1009,13503588675189469765710),(1010,53332622811168),(1011,247607957346947703477347958790),(1012,1071984270166614182),(1013,391843406298685460),(1014,17593863946257),(1015,414365254605529110),(1016,1013432525396541492),(1017,262474421489161483201370275844),(1018,17114521753),(1019,84122774044758),(1020,69521425955105635693084806),(1021,1013428673683046536),(1022,118757524684936),(1023,495453140528439366),(1024,999887088206897294),(1025,136350247354464),(1026,311992929939422362203222278210),(1027,119308287156320),(1028,7969804170247281492020),(1029,140754603163870),(1030,3837386685927398170694),(1031,140200014823574),(1032,140200014921878),(1033,8523726942),(1034,1013428677844287638),(1035,17114800343),(1036,140754602557593),(1037,8523726910),(1038,7010555469508534222868),(1039,7248535643),(1040,77682080885699778205302920),(1041,1992356458997280194564),(1042,6174695484),(1043,84122639171612),(1044,7748515315999771992157),(1045,30240126828564),(1046,468427693399597124),(1047,968374537145360519),(1048,134153036538003),(1049,67076383744045),(1050,12282306695),(1051,73752887693693471329730708),(1052,855784546259771542),(1053,990910675210543237),(1054,12282380438),(1055,810736453881167924),(1056,963858841211764822),(1057,8560068465856640852101),(1058,75263897394255869184082073),(1059,7248240693),(1060,572013781216305199),(1062,140202632118434),(1063,140750240424096),(1064,67076719288349),(1065,28412966620526596182818820),(1066,8523579452),(1067,123705326895237),(1068,274854729019115366590001463342),(1069,1148548761762848918),(1070,53331682918429),(1071,32989040255012),(1072,70126220505421030774726681),(1073,140204511576254),(1074,968389931113570457),(1075,34088551882790),(1076,15905800284),(1077,824253301151514774),(1078,8523710556),(1079,140754200363189),(1080,117661570228358),(1081,122609909424262),(1082,1153025970023956541),(1083,77380034150470326601253037),(1084,17181909224),(1085,1148555905367113890),(1086,1035946124077375622),(1087,4685909891719534927897),(1088,1144032512986611838),(1089,140203236139170),(1090,1013430876934635680),(1091,67076383940677),(1092,990907379897245849),(1093,549710667369995814319500083332),(1094,810701262730567705),(1095,69824827506767),(1096,604184865318429912084599324680),(1097,6509797393),(1098,10805313560),(1099,131400163344446),(1100,140202833797270),(1101,92368640614409),(1102,70126220505421030774784055),(1103,391858252256043033),(1104,14647106643980540108804),(1105,436900847075696665),(1106,1143983578141630485),(1107,104466222489745),(1108,88520685461526),(1109,30240126844950),(1110,391843405627465735),(1111,123314344747336098625716290),(1112,47833453846550),(1113,1148555359906676919),(1114,238708374114467845),(1115,50581092057133),(1116,6174507059),(1117,50581561843732),(1118,8302021240249378291847),(1119,29140413816857),(1120,30240126771225),(1121,1143983578276077593),(1122,572010485164728400),(1123,92367500353589),(1124,1040455223410442393),(1125,1144031964371361887),(1126,1144040210507481140),(1127,572010485164728352),(1128,140203706269883),(1129,391858251249369095),(1130,122060287959190),(1131,1013431976714698912),(1132,67626274054214),(1133,139647641436257),(1134,14647106646730057334788),(1135,8560329705974398263431),(1137,53332622417937),(1138,118779396986059571631013892),(1139,68010194893611054185111712),(1140,1008859096646098965),(1141,4058752127208035762198),(1142,9002857884217687482516),(1143,77681158607051135227404424),(1144,119687567288493311217205314),(1145,2040033),(1146,391847256133115929),(1147,8302007728900404797638),(1148,1013430327178879174),(1149,391843405828792327),(1150,1013410533620334752),(1151,468430992404308006),(1152,999917328870719641),(1153,2150165698411241641351949769031684),(1154,69825498636350),(1155,981897982156111924),(1156,9445746394417134698656),(1157,9445746394417134690464),(1158,423386197420032007),(1159,104465886920839),(1160,12818833502),(1161,109408386842632),(1162,1130537659036631188),(1163,1148545463832297670),(1164,468430991934283783),(1165,468430992672546863),(1166,56631157776406),(1167,534943987482777156372681219587160158674948),(1168,123709958054038),(1169,131406002446473),(1170,56630687973398),(1171,1144040210507538558),(1172,657599221734318173),(1173,127008962560166),(1174,1153045211813003424),(1175,1040432131183132807),(1176,56631627538470),(1177,1076417492459118630),(1178,8191210148874247389329),(1179,936845489248206983),(1180,628942758892989243075435896937),(1181,1148544911861424294),(1182,1098981675319574661),(1183,140200014946454),(1185,10805313564),(1186,1103503968993730758),(1187,9002984000948427366533),(1188,12282282134),(1189,122408425186410819356295234),(1190,140200014946457),(1191,1099004218327802025),(1192,486445941139406884),(1193,32040297616812779986280454),(1194,17181909207),(1195,96767761178685),(1196,144131132672245765),(1197,139649856184446),(1198,968371786755506323),(1200,34088551653395),(1201,14429905074),(1202,14429905077),(1203,4501496501875354673202),(1204,14832099388),(1205,463918594536169494),(1206,123709958054071),(1207,1040453574143393927),(1208,1076479072627450006),(1209,968374537145335961),(1210,1153061707239055513),(1211,876604),(1212,262472003711304727738079264828),(1213,119860593524904),(1214,6174507067),(1215,6174498845),(1216,1117010915222388856),(1217,81915763957768),(1218,1148539963052564642),(1219,468430992672219143),(1220,88859885128367218314625047),(1221,468430992672809039),(1222,3837377684772437008389),(1223,9445881511203122577584),(1224,486445941273698372),(1225,980486898419940586668159139869),(1226,1153061704957354160),(1227,8523702366),(1228,9445804952208077619345),(1229,1153061707843354814),(1230,972865490711109768),(1231,1098999269787467924),(1232,572024229395554336),(1233,4021845122763840700453),(1234,468427692862652424),(1235,108312969494662),(1236,76775571258685107641237520),(1237,50581561843748),(1239,100067436838928),(1240,3837283092687386517525),(1242,69826370822199),(1243,9003020034148056842388),(1244,33551602663459632861003820),(1245,981902380337037398),(1246,1148548762098712766),(1247,77380660763244850986803225),(1248,468429891281559557),(1249,140750240579729),(1250,999917878961037335),(1251,9003038047446651535492),(1252,140750240350353),(1253,53332622442525),(1254,468430992873914404),(1255,77380661366798129219485894),(1256,119688342092277903713206338),(1257,633902372972501819284898897945),(1258,851280947035054242),(1259,9408965499558397796542),(1260,549710364953614057675222622216),(1261,99515802632220),(1263,981897982156251268),(1264,122602056712224),(1265,423386197419933721),(1266,6493974569610130817159),(1267,468427692124086289),(1269,67103426624814250410000526),(1270,57181383442509),(1271,130307430326404),(1272,1044931881915957257),(1273,3837386691975785865248),(1274,468430992672677956),(1275,463901001544548359),(1276,8560329690579557867686),(1277,468430992672694351),(1278,4665266200863350616088533407465538),(1279,3210048751038498021398),(1280,6174761020),(1281,140200014921751),(1282,232759024547737345529512894468),(1283,131407076188294),(1284,51682885427219),(1285,53332622417945),(1286,53332622385169),(1287,972865490711134355),(1289,53882177339442),(1290,15570641059),(1292,8191327264458147291289),(1293,131404995559591),(1295,118757524643975),(1296,125908712800453),(1297,391851654649405465),(1298,126455112474729),(1299,1324114369768120326),(1300,972895727750684820),(1301,17114202265),(1302,55313042188794999373226054),(1303,1130507972356915350),(1304,1099008066954502308),(1306,7010587004604886327383),(1307,99517077823622),(1308,53332421566496),(1309,129757943210147),(1310,1040435979809603753),(1311,17181958351),(1312,6641507992001781465140),(1313,14429905062),(1314,572013783833829438),(1315,999917878962077849),(1316,490925348289396781),(1317,3579060193707361017881),(1318,1652879341253935148),(1319,15100993705),(1320,8523710524),(1321,3910993502292410744876),(1322,67074706038837),(1324,2576140873485902440565880637571116),(1325,1153061707239112879),(1326,495453140528382039),(1327,30240126771220),(1328,7969660028117345337381),(1330,126457663250575),(1331,1153061709118496990),(1332,274855635860932423614562992156),(1333,2150098843603716468584700197396484),(1334,5839020054),(1335,140754602500249),(1336,1153061707440578750),(1338,1116971880478351369),(1339,119859250946183),(1341,144296838723706290810587421937615168020501),(1342,140749770719392),(1343,17114144921),(1344,1116976830361927800),(1345,118757524684948),(1346,1044962122311000230),(1347,10939998260),(1348,17593863929873),(1349,77379554463065167384281233),(1350,972895731106570390),(1352,490949539155984452),(1354,3579060193705750372372),(1355,1098997070428741780),(1358,125355600846953),(1359,4058752127208773836847),(1360,21103705478206154725143263955883868206),(1361,4649056922774018629671),(1362,9445746396616225038496),(1363,88512363937812),(1366,70126220757663846895992982),(1367,468427692258238472),(1368,124807321936022),(1369,9371981942711529709673),(1370,1035926878462746676),(1371,1035927977974374454),(1372,1035953269560516713),(1373,127558852305022),(1374,1026904286045216792),(1375,125355265302633),(1377,6752319061932744146996),(1378,1044962122512277637),(1379,1747451636101980164),(1380,468418896635412488),(1381,69825095983126),(1382,18135916674773720695455750),(1383,1008890439170834528),(1384,454892702778236933),(1385,3209981195944173215769),(1388,468427692258304017),(1389,9445881521098727366875),(1390,15944596504593),(1391,1153045214162182304),(1392,122106193731488467680346156),(1393,2251609936497372893390938084573223),(1394,837766849014022289),(1395,17114800281),(1396,12282282137),(1398,110621398517228527652814911),(1399,140750240481313),(1400,123314344747334449559617602),(1401,11953958589105986699334),(1402,15089733919008555704326),(1403,60814736648292622923026492487753121862),(1405,125352446599196),(1406,1144040757646008425),(1407,9445746397716005126289),(1408,6678405983749633261592),(1409,33249297426088228964261943),(1410,38387232159450402956697625),(1411,1033125767164584837124),(1412,69825297080375),(1413,1148545463831945378),(1414,123709958054086),(1415,140204175712406),(1416,67103020836979226885406866),(1418,69521425955105635693084871),(1419,137455329755299),(1420,7342659925882862485639),(1421,9445881521098324664503),(1422,17593863946245),(1424,604183958476455248320439894221),(1425,118761014583444),(1426,51133398310982),(1428,2150170653798176453410861072367660),(1429,3800452665382124576807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722759,get4 s2722759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a2120c8a51055 0x12b438d424f87aa 0xccc4f384f9049e 0x4d437b81fb0f86) (w 0x7ee3a1833d086a 0x1e2a127c5a90179 0x7463bb81d10482 0x24e43b081b1035a)) (q (w 0x1d2427a81fb15fa 0x4d437b85b9033a 0x6c40e841fb8e0a 0x138436987610436) (w 0x6743a48afd1272 0xb5c46641d18b72 0x11ac2a685e50e2a 0x7ec16485b9133e))) (q (q (w 0x1ac027812a8483 0x20ac06187d287ab 0x1aa432783d50f32 0x142c11685670d62) (w 0x262c21983450a1e 0x1ddc27584c90906 0xff40ce87a70362 0x136c3e8876108d6)) (q (w 0x74412084fb0da6 0x7ec16485b9133e 0x1bdc3a184350f86 0x1d8209ac705026a) (w 0x220209ac1350a6a 0x23da09ac135124e 0x126421641d186aa 0xff440a41fb87fa)))) (q (q (q (w 0x1bdc03f80988483 0x272c471816f0dae 0x6e424182110e2a 0xd0c2de83ad085a) (w 0xff412087c3138e 0x2acc4e64099808a 0x220404c41b98fa2 0x144c0f84099808a)) (q (w 0x1a4297895b0b0e 0x279c36b834506da 0x56c05142118dee 0x77428c409d813a) (w 0x10cc130809d03ca 0x137436b87d10422 0x67427989e709b6 0x1f0c37b833307fa))) (q (q (w 0xeb41d1888102b7 0x10d43c9834313de 0x1143e480990872 0x35409c869c8133) (w 0x4d404c84070dee 0x4e63828761008a 0x56a0dcc1b90f91 0x27bc25183ad0746)) (q (w 0x6e417d87930686 0x6743a481390236 0x101c02283330f92 0x1c1409a87610132) (w 0x1c52022c0451102 0x2fc143809985ae 0x4b40b581108273 0x1d240de850f06c6))))) (q (q (q (q (w 0x10bc02b81f08223 0x56e2978359039e 0x97c1f881110fa2 0x9bc2798339075e) (w 0x11c3d387d70b2e 0x7964a8855112fe 0x187433182eb12c1 0x13cc19c81110972)) (q (w 0x1f4426e87a70fae 0x1e2c0f2825f02b6 0x2544417897f0aa2 0xa2c235869d0e2a) (w 0x6a420480d7051a 0x10409c87770c6a 0x1e4c1fe819d017e 0x4d43e48761008a))) (q (q (w 0x2644d540418e0a 0x103c23585bd0eee 0xff40ce80410816 0x11fc5524041808a) (w 0x4460e68a428133 0x11ac3cc83610999 0x2fc48f899f0c92 0x168c1398777050a)) (q (w 0xce414d87a704ca 0x131a09cc4dd0096 0x10cc33d848308da 0xd141b08349071e) (w 0x6ec34e850f014a 0x12c09c82b1105e 0x13741fe87a70fae 0x6742758339066a)))) (q (q (q (w 0x21aa09cc7930f92 0x4543a481390356 0x67408887d10372 0x10d43e184390dee) (w 0xd844f089d88223 0x444020413986c6 0x1c1409a8761008a 0x4c422684c88223)) (q (w 0x79623684c882b7 0xd84095829f0a1d 0x1154266859b06ce 0x19ec0ad81e50d8e) (w 0x27cc1c7800f061e 0x846060871483cb 0xce40f280e5024e 0x1b9402581b90e22))) (q (q (w 0x1e9c3eb850109ba 0x10e437b8415033a 0x1f2402084350f86 0x1e2c38281350f26) (w 0x88c39e404b8222 0x2fc3bb83f10b7a 0xa9c093826704da 0x284a0f2c7d70e92)) (q (w 0x176c266415b82b6 0x19ec33f83d90b36 0x95c14e800f02b6 0x1f5c51381e501ca) (w 0x4aa0f2c64d0f4e 0x217a120c06b01d2 0x267c2de87770bba 0x13cc1b384cd08d6)))))) (q (q (q (q (q (w 0x84432d428b89e2 0x137415382290423 0x4ac05f828b0b2e 0x9043d38b1d024e) (w 0xb2c09f8150853f 0x1a7445380850c46 0x1ddc38a81af08ea 0x95c14281df0c4a)) (q (w 0x1c4037811f0dae 0x216071819d0f4e 0x133415e846302a5 0x11ac31282eb0c36) (w 0x104433482570446 0x16f438b80c70e7a 0x1f5c3a487770e2a 0x1a0c45280bf0f4e))) (q (q (w 0x13743e88085025a 0xa74171824107fa 0x6743e48793053e 0xebc02581e4810b) (w 0x13c427987110672 0x1e9c14f80e5010a 0x10d43e18415033a 0x1bdc088878b0482)) (q (w 0x1143c980410872 0x1c1409a87c90ec2 0x158c32a815a810b 0xf7c33d808b048a) (w 0x1aa432e862907b2 0x77c34a87768117 0x120c36b882b0866 0x132c038811f0516)))) (q (q (q (w 0x13cc09c808b06de 0x10540ce87d70e92 0x38c21a87c307fa 0x12c3e8800f04ae) (w 0x1e2c120808512c2 0x10421c86f70222 0x1f243b080450f26 0x3e3d38705026a)) (q (w 0x97c27389f106d9 0x136c2978519068a 0x19ec23689508117 0x22c4f8836f07b2) (w 0x14bc12f8519068a 0x165c26d82a30376 0x1f0c0ce87d7001e 0x12c3e88257086a))) (q (q (w 0x1bdc088878b010a 0x1d843c980410872 0x1e9c38281350f92 0xddc24b87e4801f) (w 0x95c34b800f06e6 0x10d43e184150f4e 0x1e2c02084390dee 0x31c38a400f8222)) (q (w 0x1bdc007806f025a 0xa2a007c0410872 0x49c0958597017e 0x674042800f054a) (w 0x10d43e184390dee 0x1143c987c90082 0x4443c58705026a 0x137410882a6801f))))) (q (q (q (q (w 0x4ac05f828b0b2e 0x9043d38b1d024e 0xa2c2c7844e8097 0x1ddc45382cb051a) (w 0x1c408f86d71056 0x6740fa804b05de 0x24d2042c7490412 0xf7c24186d702fe)) (q (w 0x104423584cd0992 0x3243bb85bd0e7a 0x21409680bf0e2a 0x7d402580e305de) (w 0x6743a4800f0412 0x1f0c21c86f707fa 0x1e4c3e48041086a 0x1c1409a8761008a))) (q (q (w 0x1bdc27581110f16 0x10421a87c30872 0x1061718412801f 0x11641881cb0d39) (w 0x42a025c60f0789 0xa1a042c761035e 0x67438a80c905ae 0x216042808b8eee)) (q (w 0x20e4159879d0089 0x1d840d481af05fe 0x1d24042808b0b7a 0xc5445488ec808b) (w 0x1b5a042c1db038e 0x1c54093816d114e 0x12c22382268117 0x5ac095806903e2)))) (q (q (q (w 0x23b42d78247062a 0x21404580bf0526 0x1edc076811b0b7e 0x1c14022878b001e) (w 0x6bc2de88310d3a 0x12e0d4874905de 0x159a042c74905dd 0xd8c27b84230786)) (q (w 0x1a9c3e881b909ba 0x1a447d830d0492 0x49c0958b1d0182 0x1f24076819d0f4e) (w 0x1c1400787b70446 0x13ac3a3831c8117 0x1c54042808b02d6 0x12c3a4879d048e))) (q (q (w 0x1143c581b10352 0x12e38281b10f26 0x23d41538aa310bd 0x67413380ed0fae) (w 0x3c3db804b0eee 0x1163b080450f16 0x11437b844102f1 0x1ddc0a287148097)) (q (w 0x1edc02587c30032 0x11437b8705001e 0xe5419d400f8ec2 0x12e301898e808b) (w 0x241a042c2cb0db5 0x22e22d83cb074a 0x42e1f583e5120d 0x1ada088c55d0585))))))) (q (q (q (q (q (q (w 0xdc207ec10701fa 0xfa4483410780e2 0x38c404413587c6 0x4fe1f785368273) (w 0x1d8a0a2c96909a9 0x170c3ba4151822a 0x11dc37f41538e96 0x5e62ae881282b7)) (q (w 0x241a0dcc8270265 0x10320edc5b91642 0x76c23e81fb015a 0x1d2c46f8ac50d6e) (w 0x1e6c27081d10b72 0x147c1fe8435156a 0x10b423085b083bf 0x16c2058c0ad0162))) (q (q (w 0x103c22e82ed016e 0x16e41fe80b1081a 0x155436940b189c2 0x15ac48380b79442) (w 0x237c56286b70162 0x1c7455a84e10e96 0x7963cd85b90a3e 0x12b40a4824f08d1)) (q (w 0xff420384051442 0x17340ad85de8423 0x89e2dc84fb0a9a 0x1adc086856b0422) (w 0x1d2c28f88df158a 0x7943cd8ab509c2 0x34e13e80d283cb 0x155c06981e50eed)))) (q (q (q (w 0x1d2c46f8ac50d6e 0x2ad43cd84e10b72 0x79628f83fd0e3a 0x77e0f281df0ed5) (w 0x22f420680431481 0x7440ed847d03f6 0x8420edc5b907fa 0x10d43b58227021a)) (q (w 0xff406987770ad6 0x155c46f8ac50d6e 0x1c7427085b90a52 0x1dac510822683cb) (w 0x15ac0f281db0162 0x1adc1fe80d30eee 0x14a42ab88df158a 0x1d2c38e84e10b72))) (q (q (w 0x34e08a84328163 0x1bc0edc06b071d 0x1b82108c9d903cb 0xff44804227911a) (w 0x151c0328870848b 0x93e23e81348493 0x2ba13ec60514cd 0x5bc37084390206)) (q (w 0x186437040af8dfe 0xf241f382450d86 0x1dac045846b07ae 0x2bc2664245849e) (w 0x11ac1eb8245120e 0x93c3b583a50116 0x91644684cc815f 0x18142fc857f0639))))) (q (q (q (q (w 0x1dac266816b05fa 0x22c23583d7049e 0x2314127876a8117 0x2bc3b4808b0eee) (w 0x2322045c46b07ae 0x120c52340af8e3a 0xa2e4c389f6849f 0xa3625684b3120d)) (q (w 0x15aa14ec10d0d6d 0x2bb42f7429f8a52 0x17ac1df83688587 0x1312164c48d07b2) (w 0x204a176c48d07b2 0x215415c85df14d2 0x22217dc5cd0fc2 0x14ac46f421d843a))) (q (q (w 0x22c269433989c2 0xce43a5436389ae 0x132a19ccab50f36 0x5fc05083d7111a) (w 0x11d21b9ca0d0d86 0xc3c37f837f02de 0xb8c1b7896100de 0x5fc050816707ae)) (q (w 0x1b0a1bbc7710eca 0x20d43b1837715b2 0x11c2418487091a 0x18c02d805f068a) (w 0x17c19c825f06e6 0xac202fc74b00b6 0x2662087c27b021e 0x251a19cc2630c1e)))) (q (q (q (w 0x36c41d437381b6 0x3f403e874a86ef 0xff4146842c81fb 0x8fc04f43958872) (w 0x2c8c05e814702ba 0x1e444586b701aa 0x224c361817b00e6 0xe541c083b10dfe)) (q (w 0x3f404583fd0e3a 0x244c21740738872 0x1e61fe840b0666 0x16c361824f11c5) (w 0x209c06a86b7143e 0x1dac039837700f2 0x1a421c81df0d16 0x2a5c22d89de80e7))) (q (q (w 0x1adc06a82150e66 0xdcc2178a8d00b6 0x1cc3ba85b50a62 0x16e07e843907fa) (w 0x1ce250860706c5 0x40c21c805b0ff9 0x2f62df815280b7 0x11ac07ec8a30dfd)) (q (w 0x120c02d86e1028f 0x85623f890682bb 0x116c0ae876b093e 0x93e089829c82bb) (w 0x27414ec2610e95 0x1b0c127807900d2 0xe8c1d6833f13ce 0x1b843b5840b0666)))))) (q (q (q (q (q (w 0x128c14681df00b6 0x1e605e877502ba 0x25c4218805f06b9 0x98429a8587049e) (w 0x21b42a6876b0eea 0xd044f3874b0d86 0x16c37081df0162 0x11ac19980bd0eea)) (q (w 0x28a02fc76b0116 0xe401f817f053a 0xccc4f383430d86 0x77c045805f007f) (w 0x1e402d86e10ed6 0xfa02fc0bd0eea 0x25141a2836907ae 0xccc02f840d0b72))) (q (q (w 0x1b843b581df07fa 0x2f43ba807900b6 0x13240b782fa807f 0xaa41368ae280bf) (w 0x121c310881b054a 0x17c246809d80be 0x83c2a781150ec6 0x1db442a886d01c6)) (q (w 0x102c2dc846b085a 0x1d943b5803f081e 0x16c37083fd0ee2 0x183c484403f80f2) (w 0x246c2f640b18306 0xfc04580b082bb 0xf5c23286c28117 0xd141b6836900e2)))) (q (q (q (w 0x103420589450666 0x1b841fe803f0116 0x2f43ba81df00b6 0xcfc127403f80f2) (w 0xfc03c842d0816 0x2740a8408b87fa 0x215424682d9013b 0x11fc3b586ff028e)) (q (w 0x10b4071808b08d6 0x1d9403c803f0726 0x16c37083fd0ee2 0x1d94071809c807f) (w 0x2684241842d0ee2 0x5bc42a82d90992 0x11fc3b586ff0b9a 0x16c37083fd08d6))) (q (q (w 0x120c21640798726 0x1b841fe877100be 0x20543b5815b00b6 0x183c04c408b87fa) (w 0x1e41f48616813b 0x2fc02d86e1154e 0x1e601f808b01c6 0x17a058c05b044d)) (q (w 0x2c4093405f88ee 0x22c07180790ed6 0xfc05f805b0dc2 0x49c07188d480f3) (w 0x2fc37086ff02de 0x1e4146805b007e 0x126424f89068117 0x24401d8616828f))))) (q (q (q (q (w 0x5b403486c30216 0x1b84093812902d6 0x239a085c0bf00b6 0x1c436181810076) (w 0xee1e983c900d2 0x4b40b588010295 0x38c21883d30076 0x2fc02d86e10216)) (q (w 0x1dac0a3803f120e 0xdba01dc0790116 0x5b40388125138a 0x42e1eb83ef0d86) (w 0x42c0a5c60f099d 0x16c370803b08fa 0x2fc05e877503be 0x22c3b58147007e))) (q (q (w 0x7b201dc6ff00f2 0x217201fc52f039a 0x16c370807982de 0x1bfc01d84350ed6) (w 0xd7401e803e8117 0x28404680910d6e 0x2ab201ec2610146 0xfe0e6852f1086)) (q (w 0x1d8c069817f0079 0x1bc1c78257014a 0x19ec3a5804900d2 0x5bc2378127025a) (w 0xff43b887650dfe 0xf6c1eb805b0dc2 0x22c1ef86c307b2 0xf601d84350ed6)))) (q (q (q (w 0x9e413d8b1106b9 0xbd441a883d039a 0x76c33d408b9292 0x5bc060846f0256) (w 0x1d941ed83d90dfe 0x2742012c0250ee2 0x30423a84cb0422 0x1d9401286ff02de)) (q (w 0x93c07183fd0ee2 0x10d43b581df007a 0x1b8401d84370eea 0x5cc3f6402580b6) (w 0x42e4e889928123 0x1bfc0608475071e 0x223458e812b00d6 0x16c37087710eca))) (q (q (w 0xec21a876b007a 0x9ec0a4895c828f 0x1adc01f874a8293 0x1dbc1aa89070292) (w 0xdb406980450b8a 0xf54028876306de 0x19c41c78257008e 0x1c743b8876513a2)) (q (w 0x29c01280bf07fa 0x51c08e811f0d06 0x1dac01e805b0dc2 0x10dc3ba81df086a) (w 0x1dc402f40258076 0x10d43b5805b0dc2 0x144557403f8076 0x2744012838f0d86)))))))) (q (q (q (q (q (q (q (w 0x1dc43b280c7007e 0x47408f8683014e 0xf402d86e1028e 0x1dd40ef84350ed6) (w 0x9637f803b086e 0x25fc436827112cd 0xdb425e833b0b9a 0x95c028894b06de)) (q (w 0xe3c035812b007e 0x11bc08586710cfa 0x1bfc0b780c1018e 0x1b8420a87710eca) (w 0x10d43b581df00b6 0xe4c01d84370eea 0x4b4370403d804a 0x27440f2803f80b6))) (q (q (w 0x16c37087710eca 0xe4c01d84350ed6 0x7944c94025804a 0xfc3b88765004a) (w 0xec21a876b02de 0x9601e805b0dc2 0x3943b1808b01a5 0x1d2c012812701c6)) (q (w 0x16c37083fd02de 0xf401d84350ed6 0x56c3b540258dfe 0x3f401d8435007b) (w 0x10d43b5805b0dc2 0x9601284830076 0xf5c1a284450dc1 0xd8c26781890d86)))) (q (q (q (w 0x10d42508607161a 0x77c012877700b6 0x18144cd403b82a6 0x11ac01d803c807f) (w 0xf623e82148077 0x2392028c4250bf5 0xedc406408b8196 0x32c014882a81fb)) (q (w 0x226c0944147916a 0x1ba406487068293 0x1b0a0a9c76902a3 0x27f20c0c0c915ba) (w 0x8c452641db8a02 0x6dc3f082c30a8a 0x26220dbc5cd091e 0x77e211841d0b2a))) (q (q (w 0x7b643883cf13ad 0x8462bc857b099d 0x24ba0e9c35903a5 0x11fc4bd4117822e) (w 0x9e411b421588fa 0x8de06b8b00844f 0x177c2f182b905b5 0x278c20f82290b22)) (q (w 0x2aa127c0ed058e 0x48c33282eb057a 0xd9451384cd0c96 0x1ea43ae82290e56) (w 0x2a2a055ca090916 0x32435e42618312 0x17140b187fe84e3 0x132c23680b882c7))))) (q (q (q (q (w 0xa9a05cc7e50992 0x2a42146c2a5144e 0xe5c1d7886d066e 0xa762b0823d07e2) (w 0x9b42e885050545 0x25ac247829d0832 0x1429f87e10eba 0xae648c834b0536)) (q (w 0x28243ee83f50539 0x246415c82e50bd2 0xa6c002853f0696 0x21b41cc8298853b) (w 0x8c44094299872e 0x11fc36442b98fc2 0x181451f42bd88fa 0xcde031842685b7))) (q (q (w 0x25b219dc5bd1061 0x37411b433f8946 0xa4616f8290846f 0x2c6a0dac0df0369) (w 0x100445e43418bae 0xd9629f89b886ab 0x9aa1b9c60f1259 0x18341af426b8186)) (q (w 0x180c2eb8ada86bf 0x12e441804a86ef 0x1ac41bf848f0585 0x83442f43958a76) (w 0x178a1d2c2d514a2 0xd921e2c5cf0896 0x131411e82310776 0x2ea1e5c7e11026)))) (q (q (q (w 0x14cc21d43cf8942 0x128c347890887cb 0xe1e1de838687cf 0xeee1dd83b91025) (w 0x16b413c894f040d 0x8a41188510877b 0xdbc022836c87d7 0x100624e8698808b)) (q (w 0x2d2202cb151289 0x12bc2fb44078a12 0x12445644098bae 0x1046302898e881f) (w 0x10761a5848b1459 0x177a212c59d1229 0x14844c8442788e6 0x14650d8050885f))) (q (q (w 0x156a218c5c50ed9 0xbea110c2210766 0x11642648855029a 0xae20a6c48b08da) (w 0x21450042fb8916 0xf6c1ef86c3100a 0x1ddc20a87650ee2 0x133426483b9004a)) (q (w 0x1a9201dc03b0162 0x21633b86af02c6 0x13141f98477104d 0x291415080f28163) (w 0x19dc31986af0ace 0x2c407e83db0cbe 0xfdc4c384f7045a 0x108c47f859507ea)))))) (q (q (q (q (q (w 0x46c3b287710fba 0x165457b40b18696 0x1d8c2e588b28767 0xac1ce88a10bbe) (w 0x11cc1ed836f06d2 0x1dc435386a90cae 0x121424484830eca 0x1721cec48b0eee)) (q (w 0x28bc05289eb129e 0x208c46885d710f6 0x46c14d83091166 0x154c213405d81c6) (w 0x1d8c45086a311e2 0xda4024802b00ba 0x1d943b8871d06de 0x1ddc241876f0696))) (q (q (w 0x177a015c76d0916 0xac1ed84bd010a 0x143c2c784db0057 0x159c11181f5045a) (w 0x1dc42ae839d02c6 0x1224245834b0eca 0xaa024c76f090a 0x122424587650ee2)) (q (w 0x88c1a58501090a 0x137426d858f03ea 0x17657387748057 0xae24587770056) (w 0x2ad4042c1550ee9 0x1ddc26e876d0056 0x1db2015c5010916 0x14042918ab5010a)))) (q (q (q (w 0x122c02e8776810b 0x17402484f680bb 0x1ddc04285010056 0x16e4218402b8916) (w 0x1d8c2fe81bd0eea 0xac2ce88b30be6 0xd2c24587770906 0x227c42d87628057)) (q (w 0x1ddc241802b0dc2 0x2494071834b0916 0x1d2c2dc83bc8057 0x1cdc0dd876d056a) (w 0x88c015855d0a22 0xae292834b0e3a 0x14942ae83230a21 0x227c3b1892501c6))) (q (q (w 0x122c3bb86e10696 0x159c0ff8a2e8093 0xac024839d1166 0x24943b180e30612) (w 0x1b841a58525113e 0x122c3bb84890906 0x7941ed836e8057 0xecc35386a90cae)) (q (w 0x122c24484850056 0xd2c29287650ee2 0x77a015c6e10e56 0x3f41ed867b0c96) (w 0x108c1fa87a301da 0x1d943b8802b0fba 0xae1a586e10a4a 0x195c0f28ac906dd))))) (q (q (q (q (w 0x1262b386a70d52 0x17619a86f906e1 0xa92042c3471349 0x96c57240a59162) (w 0x7d62d983e482ab 0x4aa0ffc5a10809 0x1734161425b83ca 0x268433b86af0916)) (q (w 0x173428087650ee2 0x122c264847308da 0xc8e2dc8a30856b 0xad63bb888d0569) (w 0xcd63b58a4f0e95 0x943b442b5856a 0x134215ac777056a 0xeec1f0439d87de))) (q (q (w 0x122c488818e8767 0x63c02d8768831f 0x1d2c0e682b50dc2 0x2bc3b5405b8eee) (w 0x16e15a86e100b6 0x16c3a5871d0bfd 0x16e15a86e10202 0x7aa057c1cd101e)) (q (w 0x63e0e682510a5e 0x6ac3cf80571585 0x15e02d80af031e 0x26c2ba835b0bf5) (w 0x16a42d68279040e 0x1c7402b8307147a 0x1d2c05781cd00b6 0x13c1fb80f280af)))) (q (q (q (w 0xdfc47f87dd0c6e 0x177a02dc3db0982 0x26e23984c50732 0x2c40718b0f0eed) (w 0x11ac55a891d0e5e 0x2f43ba80570ede 0x28642d48050815f 0x2194408880f0866)) (q (w 0xaa028c2f70212 0x18144ba40af815e 0x1dd4245802b0eee 0x120c02b876f017a) (w 0x2c401d87688163 0xaa079c15b0992 0x3f41fa805b0236 0x1dc426287dd123a))) (q (q (w 0x1dbc292829b0eca 0xec3b480f300ae 0x1da405880bd0eea 0x2bc3b4402b8076) (w 0x3cc01584bf0076 0x15c3b780bd0eea 0x252c409402b866a 0x16e1c3885880af)) (q (w 0xac3b188610dc1 0x2c659588fe815f 0x23140b584770371 0x2bc04280690996) (w 0x38c3a5876f0a5e 0x2c442c83470846 0x1b9c2e6809b029a 0x1dc43b287e105ce))))))) (q (q (q (q (q (q (w 0x1da4245802b0ec6 0x21641ec876b004a 0xb9c04d86e70162 0x1d943b887e1029a) (w 0xac3b185cd0916 0x2163b580250ed2 0x21642c3846d10d1 0x173417386e70aba)) (q (w 0xf5c1ed83d9113a 0x147c12f87650ee2 0x1d8c01287690a4a 0x2ad43a5876b0056) (w 0x21605e8775010a 0x1da4042815b1189 0x213a042c76b004a 0x29fc3bb40af8c0a))) (q (q (w 0xed2042c74b010a 0x122404286e101da 0x2c63b5802b0ec6 0x2c7418780ab0e51) (w 0x2bc4076812b081e 0x28e405887650ee2 0xac3b1876b0dc2 0x13040b7824e8157)) (q (w 0x1dac37087710156 0x1b84122802b0ec6 0x2143b5815b0ed6 0x1da401d876a810b) (w 0x216220803b810a 0x120c25082c70ed1 0x2ae01d802b0ec6 0x7ac0f9805903b1)))) (q (q (q (w 0x2c612a8535035a 0x2f43ba8ab50ecd 0x2f63b7802b0ec6 0x62409381810dfd) (w 0x1cc09c80f382d6 0x1ddc01d8415086a 0xec16d803c80e7 0x129407984d4807b)) (q (w 0x3ce01d860f07c6 0x1c7405e84030e95 0x289a09cc03b0c1e 0xfd41c986490fe6) (w 0x108c20f8907061a 0x126c0558a09052e 0x2c7420781390906 0xec3b287710256))) (q (q (w 0x1da4076803d01e6 0xac3b1877700e6 0x16242ac82f08157 0xddc2b48135120e) (w 0x2ac0b580bd1106 0x3cc01d860f0e3a 0x1cc3b480ed007a 0xf63bb802b0ec6)) (q (w 0xec307818309a9 0x16a039c03b0946 0x247415c839307ea 0x1fc420f84231026) (w 0x3b40c184d50906 0x1d943b880730ed2 0xac3b1803b0c1e 0x2b7437f405b807a))))) (q (q (q (q (w 0x1b0c012876901da 0x1d8c01d805b07de 0x1a22012c03d0056 0xb2c3d9402b81d2) (w 0x1c740c185cd0bc6 0x11ac01e803b0c1e 0x2743f84025804a 0x20fc307808506c6)) (q (w 0x94370803b0976 0xee1e98a64804b 0x9201ec8ef0f39 0x21cc01f405b8166) (w 0x752032c54700ca 0x1ce2b484e10a52 0x92040c0810ea5 0xdd401240858f3a))) (q (q (w 0x2f61cd88868157 0x1e7401281530e49 0x3a6165811b0e5a 0x3ce24d84a51375) (w 0x135c23e83e31375 0xafa09ac09909a6 0x4e62ea826d05ca 0x21fa0a9c90d10a5)) (q (w 0xbf418b415b8a12 0x6f411282328303 0x63e173822b0ac2 0x25f20d5c14704ad) (w 0x8a433041b9859e 0x7561338413054e 0x22fc16b84771171 0x89616b8a5083b3)))) (q (q (q (w 0x92115c7c70049 0x834143423392ca 0x91616a8a51041b 0x2cc4c28159127d) (w 0x53404d83ca82b3 0x173442a82d905a2 0x255c42a414d88ee 0x11cc52c424f8fc2)) (q (w 0x9b606584ee84ab 0x1b6215ac2f5121d 0xb1e0b584cd08ee 0x14b2178c4770df9) (w 0x1e3a186c60b0b6a 0xd34211430f85ae 0x1c067431781e2 0xd360b08706866b))) (q (q (w 0xd9442c8457057d 0x60c1f3435b8786 0x4b4038849486c7 0x6ec3bc437582d6) (w 0xe663298ac68727 0x17821cdc2d70e11 0xca1dac2d51492 0x24743a9403382aa)) (q (w 0x120c1868759102e 0x18042d48a3482ab 0x157427b43bd85ee 0xc343ac84dd077a) (w 0xf2e3058954877b 0x55442682df0301 0x182c38c886f0afa 0x2b4c012415581da)))))) (q (q (q (q (q (w 0x1d5437e816f02aa 0xef20aac8f30ea6 0x1d3434287570a46 0x1d4c186875902aa) (w 0x5542e486de82ab 0x1b020aac3cb0c16 0x13240b581711392 0x182c46587e105c6)) (q (w 0x255423b81550ec2 0x55637e87550c16 0x100404e8adf12f5 0x182c21f81718306) (w 0x12d43b0415582aa 0x17dc0208024877b 0x1fba020c59d0b7a 0x103422e85f705c6))) (q (q (w 0xb5c36f8751136e 0x10405d84bb03b2 0x11dc1fe842d01c6 0x103422e880a87a7) (w 0xf4c0128a37136e 0x38c05d84bb0082 0xef430283fd085a 0x153c33d40418ec2)) (q (w 0x334469838f0fce 0x17942c885cf018a 0xb5c45b85e30e4a 0x16443ef40bb84ce) (w 0x11dc16b80bb0bc6 0x169c2eb89b6877b 0xbf425d80bf10c6 0x1b7c0bd80b287a7)))) (q (q (q (w 0xf4c52f8a95004a 0x167443143d38e32 0x23621e9c2fd07a6 0xb5c05d85e3076e) (w 0x13140b5805b076f 0x1d4c1e984830992 0x1d6c3a784770082 0x2a0a020c7610e32)) (q (w 0x224c36043d38206 0x120c52d879d1386 0x9430282fd0e32 0xf663a7875b077a) (w 0xf64264816b0165 0x1d6c3a783bd004a 0x111a059c4770e32 0x2cc3ac88831032))) (q (q (w 0x1d4c25d87190c0a 0xb7c36d40b382aa 0x120c1ef884d0d82 0x76450584cd004a) (w 0x1b7c0b7871908ee 0x1d8402080b30872 0x2ce41480248083 0x2892020c0410df9)) (q (w 0x2c8a1dec51f1616 0x203c40885c10ea2 0xf661fe81090872 0x1b7c0ec81590049) (w 0xf6637e871907b2 0x764012871902b1 0x12c44bd41598dfa 0x56436f80510956))))) (q (q (q (q (w 0x218a028c74d07b2 0x24f4012415985ee 0x178c3d082cb05ae 0x16742d485cb1022) (w 0x281420f415982b2 0x178c1418591019a 0x9440882d704ca 0x564241894d0202)) (q (w 0x1d4c178874d0dbe 0x2614012405180a2 0x5bc264848303b2 0xbc43a6871900a2) (w 0x1063b080410dfa 0x14603780cb0251 0x1d6426a834b0e45 0xbf416d803f042a))) (q (q (w 0x1d8430381830952 0x226c3aa84350ea6 0x56602088070dbe 0x75c039823900c9) (w 0x1965128a9d077a 0x17d410a859d0319 0xd401c82fd14e2 0x28c04f80550106)) (q (w 0x12c19c85290442 0xfbc40386070ad2 0x1940ac82630312 0x1d5421a87190ec2) (w 0xd60aa875f0082 0xbdc53882150715 0x1d641a589d30e9a 0x1b7c0328159006a)))) (q (q (q (w 0x1c6421a88070ea6 0x1d5430381550ebe 0x181c0b887610082 0xd63b080410eaa) (w 0xe6512829f1539 0x1d4421c817d1451 0x12e25a83028083 0x79202ac2770049)) (q (w 0x16e405b40658e56 0xd2c2928b0480e7 0x27e0d480248107 0x9205bc2950049) (w 0xb7401241598526 0x63616f802482fb 0x9206ec0dd0049 0x9fc07041a9851e))) (q (q (w 0x35e06b802481c3 0x9206fc0df0049 0x16f401242218b6e 0x9de2dd80248473) (w 0x920d7c1af0049 0x9fc170427384e6 0x9d613a802484ff 0x920d8c1b10049)) (q (w 0x276c01240138026 0x8d611a8024851f 0x92149c6cf0049 0x640124295878e) (w 0xa7e4ea80248033 0x9216ec8fd0049 0x6d401242918522 0xb7e1b98024836b))))))))) (q (q (q (q (q (q (q (q (w 0x920ccc1990049 0x1cd401242e19112 0xc0e19d802485e3 0x92030c0610049) (w 0x10940124237846e 0x9601e80248677 0x17b43f083c30851 0xe1c1b7403d8b9a)) (q (w 0x1c413843738776 0xb8c427875284e3 0x110409a84830fc2 0x1b2c13886e9030e) (w 0xf8c4dd83410f6e 0x1eda1a0c3ef0c1e 0x1364079846b10aa 0x183c0c38441026a))) (q (q (w 0xce40bc87b6877b 0x13542a6848301e6 0x1b2c23585e10312 0x22fc13888bb0b26) (w 0xd041de86e902a2 0x5e638382d70c1e 0x157440980810f6d 0x153426a83390906)) (q (w 0x164c36585e10312 0x183c37488bf04e2 0x272040c70705ae 0xfa404081870882) (w 0xbc2040c17908fe 0x9cc3a9829105fe 0x183c39680810472 0xc7c17c80e88103)))) (q (q (q (w 0x1df43078183063a 0x1eda0bcc25f0102 0xb8c24180f30fc2 0x1104427809d026a) (w 0x1ba204ec60f030e 0x2763a9809d02f2 0x2ea079c0810f55 0xedc26240bb88ee)) (q (w 0x178c2a180bb0912 0xb5c14d800508ee 0x4d630782608177 0x108a0bcc47910a9) (w 0x17a4130c2970e76 0x206a148c0ed0426 0x12ac2f942f18c42 0x1f9433d42ff8bae))) (q (q (w 0xce6065811d071e 0xd0612f86051329 0x8c6116823110cd 0x1d4c3db82fd015d) (w 0xbf40578752876f 0xb4c53540af82f6 0xa0c0938375059a 0x51c0a8816b04ce)) (q (w 0x1ba43c687b102d6 0x3a418d41478efa 0x1ba43be82fd028e 0x3a4042818081d3) (w 0x6f412f86050e5a 0x1574057877d0d0e 0x3a62b487af0ae2 0x99c37488bf0e0d))))) (q (q (q (q (w 0x2c410341478efa 0x3a43d681470156 0x2bc39685690ae2 0xf3425789ba8157) (w 0x17e42c583a70163 0x2c61f680b081d3 0x1aa20a3c25f15dd 0xd9c0b1812b04ae)) (q (w 0x1b9401889f306c2 0x1e3429384dd085e 0x16242a6877d0bce 0x132c50686cb0162) (w 0x1eb2058c5f90906 0x1ebc0a380b10a6a 0x1eac17e80e90a5e 0x181412f80ab013a))) (q (q (w 0x2ae3a980af0dd2 0xd0414f81d90e0d 0x2ac04087ab0ea6 0x20605786e90e5a) (w 0x1ed43a985b509c5 0x60c16f40818102 0xa0c2c985e08157 0x18e0318b18815f)) (q (w 0x278c43f84070385 0x2c6065848b01da 0xaba05ac48b0169 0x122c0a640e984ca) (w 0x60c115874c828f 0x1b041388add01da 0xc720a8c60f0e32 0xb8c0a882630312)))) (q (q (q (w 0x1d5401a860f0fc2 0x183c0b841bd9416 0x6f436f844102e3 0x5840a641bd8dfa) (w 0x1d6c01a81bd0eaa 0x25ea0a6c6fd0e9e 0x289454e803900e6 0x1040c287fa80e7)) (q (w 0x10621a84a30206 0x10c20680ad0099 0x8540fd83550932 0x2a7401c80730b72) (w 0xe621a83fd0e32 0x49c0a4816b0739 0xda403883b28087 0x2fc205833306da))) (q (q (w 0x1d841a282990086 0x11241bb849911f2 0xe425d874f0eb6 0x74410a80410dbe) (w 0x52a01cc3fd086a 0x128c026c3e9086a 0x74410a803912f6 0xe6071843507fa)) (q (w 0x1b7c56e81350d81 0x38c37e84350082 0x854026897a80e7 0x1032026c4a300e6) (w 0x126402180bf03fe 0xe4026838908fa 0x1b7c21a83fd01c6 0xe625189210082)))))) (q (q (q (q (q (w 0x1eca020c0e31241 0x60c16587190c1e 0x107c07682e88087 0x21641ca83f50cd6) (w 0x1d3c01a8813009b 0x1ce1a583470eb6 0x1a440a883ef11ad 0x11ac0398483078a)) (q (w 0x17342f1839f0306 0x1b7c01a804314a2 0x1d6c3a784bb0882 0xe43a98171068e) (w 0x1a4445f82dc80e7 0x1d3c38c875b078a 0x17342f1839f0976 0x11ec14140ad806a))) (q (q (w 0xb0c307822b0d5e 0xd425d874f0e32 0xb9415d874d015a 0x17342f1839f0306) (w 0x1b7c01a804314a2 0x1d4c1a583470882 0x512056c1710072 0x1a440a8860f07de)) (q (w 0x1cc15c8483078a 0xe7c0c18347015a 0x10c52885cd0bc6 0x5c422086df006a) (w 0x1d3c25d80390ea6 0xfbc0a840738eb6 0x120c24884d50d22 0xd425d874f0eb6)))) (q (q (q (w 0x534056c60f08d6 0xe7c0c18073164a 0x10c52885cd0bc6 0x5c422086df006a) (w 0x2b2039c0390ea6 0x60c03987e1078a 0x10c52885e3073e 0x110436f80350b9a)) (q (w 0xe601c875302e2 0x1d5401a848b0299 0x8c42f640438072 0x1d54463803480e7) (w 0x3741e940ad8072 0x2b402187530872 0x7944ac838e8087 0x1d3431089610482))) (q (q (w 0xbb414a89d1041e 0x11bc23a886d0bc6 0x1d6c23b816f1416 0xd42e685e70e9e) (w 0x2b401c87550dfa 0x1d7a01ac0430dbe 0x2bfa01ac03502aa 0x13c209403987de)) (q (w 0xb2433d404390ce 0x4d61238034815b 0x196a0a2c91d0f69 0xfdc49241498086) (w 0x1ce17380728297 0xd403d80750f49 0x157c24883c0829b 0x6b401a41518776))))) (q (q (q (q (w 0x16e44a7803482ab 0x14d401a417189c2 0x6b614c894a830b 0xd20dec1cd0069) (w 0x2a0e1c4a10806 0x217c066814f0272 0x21541d280730e4a 0x2b82066c2d70b9a)) (q (w 0xd20a7c2e7074a 0x95c085407f80fe 0x4b4093847500de 0x74644b8588839b) (w 0xd20fdc52f0069 0x6bc01a40198032 0x7ce0f98034835f 0xd204fc09f0069))) (q (q (w 0x73c01a407780ee 0x6c60d88034839f 0x7fe2cf85ad02b1 0x1afa107c3110e71) (w 0xd210ac0231126 0x2ac00c41c98392 0x1f32115c1a9032a 0x78e0c6819503c6)) (q (w 0x91e50a83570109 0x79c18e8a8705dd 0x63409e81e3048e 0x8ac01a860f030e) (w 0xd200cc0190882 0xc2c01a413d853e 0x79e10f803483c7 0xd200cc0dd0031)))) (q (q (q (w 0x110c0f340dd94de 0x7be0f7803483cf 0x92444183c90b15 0x14a430285470ad2) (w 0x15cc2d2827c843f 0xf343ca422b8962 0x1cc444183a70822 0x15a417e85f50bae)) (q (w 0x27fa123c1fb0c0a 0x145428b83450376 0xd141c9424981da 0xb8c51182a904fb) (w 0x15a40768249137a 0xa7e1e18364852b 0x10c154c02d160d 0xb3603f81328577))) (q (q (w 0xe420e5c1cb0069 0x41a169c499093e 0x176426786bf07ae 0x15342ef846b0c1e) (w 0xccc16984351476 0x1a7419e85cd0656 0x7d43d286ad0a4a 0x10d41af8b0c820f)) (q (w 0x8420fac4a107fa 0x41c436851708d6 0x13f42a681970d3a 0x10d416989a70662) (w 0x7d2083c32b0336 0x66e195819703ae 0x41e0cd85b9020d 0x145c3b9857b0645))))))) (q (q (q (q (q (q (w 0x10f430781871256 0xcc408386dd041e 0x6141958197134e 0x10d43078362820f) (w 0x160a083c1070686 0x18242bb80350a72 0x66e1958201061a 0x120c3078183012d)) (q (w 0x14bc109826105c6 0x3b404181190e72 0x1a7c35582010236 0x22542208884812f) (w 0xd208cc4bb0dba 0x66c3d28119012e 0xe8c1d483850702 0x179c19581070756))) (q (q (w 0x25c5278034812f 0x25c04a8748812f 0x25619583a90746 0x25e0c2873f0655) (w 0x260a04ac0950686 0x7a419d816f00d2 0x41e11c8b170332 0x41c08cc1d90045)) (q (w 0x1ad41fe832b134e 0xccc4f386bf012a 0x2afc01a80950d6a 0x1d12083c69f0656) (w 0xcac34f81070796 0x66629c8034820f 0xd4107852f1429 0x41e19581070337)))) (q (q (q (w 0x1aaa0ebc19b0655 0x14bc0af869d10c2 0xdb41a587391276 0xcc40bf80a300d2) (w 0xd412f832b032e 0x279c35f83ad0ba6 0x25435a81d70666 0x10541a1838110e2)) (q (w 0x148c356415f820e 0x147c34d8abb032f 0x1a6c186819683d3 0x146c390419782be) (w 0x1e9455c803510c2 0x57c28f81e9032e 0x1ad4195810703ae 0x3240114095812a))) (q (q (w 0x25604b8094820f 0xca04bc11b0335 0x14f43504033802a 0x65e29e86a482bf) (w 0x58a02fc1d900bd 0xc4c01241638a42 0x5461a88150804b 0x1720cdc5250539)) (q (w 0xdec0db405d8a4e 0x75e1288034836f 0xd20f4c2530069 0x97c01a41f584ba) (w 0x84629580348403 0xd203ec07d0069 0x1d401a407b80f6 0x7860f0803480eb))))) (q (q (q (q (w 0xd20e2c1c50069 0x6cc01a41c7838e 0x7760ee80348367 0xd20f5c1eb0069) (w 0x14fc1ad403583e2 0x12629f804883e3 0x94613b81b109fd 0xd2129c30f0045)) (q (w 0x6f428c425d8402 0x5762b0815c84bf 0xa760c285b909fd 0x852169c48105c1) (w 0xbbc18a821582fe 0x1a7442a82010596 0x2cc04f86050d6a 0x1ad40ca832f012a))) (q (q (w 0x1a7c3ec8930832b 0x114a16ec50110fa 0x29c23b838f12fe 0x1c940d181a10552) (w 0x29844fa42df90be 0x1a7c2e784390c2a 0xc84492859b0ba2 0x149426e89ed0d26)) (q (w 0x209423b862a85c3 0xb7c17042e98152 0x2fc0d086930642 0x1c9442f81a305d2) (w 0x149426e82670516 0x8c454f41a18236 0xb7435586fb0342 0xb4c26e86b50a4a)))) (q (q (q (w 0xe341c1832f012a 0xc74160827e8463 0x9fe0c3860f063e 0x80413f82530d69) (w 0xa7427d81550a9a 0xcc404a85b9030a 0x8c448b86ac82ab 0x1a7a129c32d0662)) (q (w 0x684355872f10fa 0x1a742e6815d0df6 0x12ec35684dd0462 0x6860aa869b0a4e) (w 0x94c34e81610045 0x55434d81a103f6 0x66c0f841558976 0x1f8440d807308f2))) (q (q (w 0x1a7413385cd10aa 0xc8417a82fd0d56 0x1a7a0d0c2e305ae 0xc7410481a10e4e) (w 0x8040c3860f04fe 0xcb40aa86b50046 0x94204bc019012e 0x78c4224155830a)) (q (w 0xe341c1832f012a 0x25c3d2830d041e 0x149c34d40978236 0x2aec19685148343) (w 0x78e34e83310ad2 0x46604b81190d65 0x22ea0f1c1fb03c5 0x102c06482d708d6)))))) (q (q (q (q (q (w 0x10d404a80e10046 0x25c08c86b50d66 0x7c6100831c81c3 0x1c94355820f85ea) (w 0xbd447a86aa8463 0x1a7c04b86b305c6 0x80418d40e181c2 0x38411882518596)) (q (w 0x1acc08381830c1e 0x46435a40e1812e 0x66443c40e181c2 0x86c0f541078c16) (w 0x15740dd85850f0e 0x80430586e71262 0x554193869b0d3a 0x88419880950332))) (q (q (w 0x46618686ad01c2 0x1e9408c88f30d69 0x4641e5869e8233 0x4ac35941198f4a) (w 0x128c0204199812e 0xec410e40418332 0x62426a831f0146 0x7d41f780690c1e)) (q (w 0x1acc02080710d7e 0xc7a020c4a3012e 0x183c09f41998402 0x10d4011816d0d7e) (w 0x10604b86b30082 0x10435a816f0045 0xa3a011c0970d66 0xb2c0d480bf039a)))) (q (q (q (w 0x654302869d10aa 0x38449486930642 0x25c35980410d6a 0x1ad410a831e827f) (w 0x25e20cac2010082 0x1a6c37c81950596 0x1a4c19081550342 0x24a420a8331012a)) (q (w 0x46407080410d6a 0x1324266813f0772 0x24a411986ab0046 0x8e07080410d6a) (w 0xcb2020c5270231 0x8c198825f01b2 0x60c0f840d983f6 0x218417186b50c1e))) (q (q (w 0x78c06c86ab0426 0x1acc011869f03f6 0x262c0ed40d9812e 0x227c21185e907ea) (w 0x13dc1a580ed014a 0x59435840a589ba 0xd2c0ed816307ea 0x2b74068413f8e56)) (q (w 0xdfc31780e70252 0x107437983e10cbe 0xe841b789fb027e 0x27b44e080a50d56) (w 0x1a4c190834b0e56 0x36435684dd01c2 0x1a7c04b86b30082 0x132020c1190046))))) (q (q (q (q (w 0x21fc04d8b09077e 0x122c48282fb0dce 0x10434d404d8b9a 0x25419880e102aa) (w 0xd2c028865a8083 0x43c011409580a6 0x8a01bc0370047 0x1ec051402380fa)) (q (w 0x1632043c08703d2 0x26e100860f030a 0x3b444f85071155 0x1f442b40a38b2a) (w 0x4ec0828040814b 0x3ec50740d1933a 0x34403b804081b3 0x16b42f840d1814a))) (q (q (w 0x38c15982b105c6 0x69a073c1bd0a3a 0x9a42a48283005a 0x46632184b9059e) (w 0x1020aac2f70639 0x203a07cc0ff01f2 0x37207fc1050396 0x1dc3fe40dd8c0a)) (q (w 0xd413c823e820b 0x6f4011416392e6 0xac411380348047 0x71410341958566) (w 0x1d0418382790566 0x7160eb81f28343 0xd2c0cd8b031035 0x79c3e0877f074a)))) (q (q (q (w 0x77444841d78032 0x4cc2dc806903c2 0x72c2e28acf0f72 0x40455882b30376) (w 0x1f041a5817b05ea 0x1f0429281d703ce 0x6f4574413383ce 0x1c220ebc1330f76)) (q (w 0x75c3bf87bd019a 0xb0a066c01909ca 0x1ac42e6854f0476 0xe6c52841dd87fe) (w 0x3343dc87bd03ba 0x1e442e68073074a 0x4ce0eb877f0266 0x149c38f81a31319))) (q (q (w 0xe1c2ca84231142 0x114c099888f0922 0xe9406687b90f7a 0x1e442e6807304ce) (w 0x79c3e081d70efe 0x1d740218650819b 0x2c2417282cf0922 0x1ef43c88267019a)) (q (w 0x640eb877f0b9a 0x6f40fd8034819b 0x75e13d88108267 0x20aa0eeca5f0e11) (w 0x119a017c031005e 0xb3c31c41e18972 0x75e07d81d683c7 0x3340f3c0dd0f85)))))))) (q (q (q (q (q (q (w 0x85603a89e483d3 0x2ca20cac19503dd 0x17b43ff88131236 0x86e2e684dd047a) (w 0xa0a10ec48b06a5 0xb2c47482f701d2 0x4f406e86eb022a 0x63402540e98e62)) (q (w 0x2304384404b8e62 0x1bac074877f0096 0x8040c0404b81ba 0x9c436b404b8096) (w 0x72454240e98e2a 0xf3c3fc411583f6 0x3f409f42218942 0xe844f689c106de))) (q (q (w 0x3f626e85250696 0x2c342fc83d10441 0x4fe25083fd086a 0x88637788c10e19) (w 0x8400e80170081 0xe9c00ec3e3002f 0xddc0fd82010822 0x11040d240218ad2)) (q (w 0xf8c23e8016834b 0x61c0d2809909a6 0x242c00b41a58882 0x60c113c3e70802) (w 0x3640684183886a 0x29f2068c441030e 0x10d411340d98312 0x100425380168313)))) (q (q (q (w 0x61c22081a50132 0x1dc03e80e08133 0x1eaa03ec27b00ef 0x281c21540e183d2) (w 0x17dc2fc85a70b8e 0x89e03f81f2834b 0x7020c5c44d0315 0x6ec0f54231845a)) (q (w 0xbf425a81a484a7 0x6060c6818084bf 0xa6c00281ab024d 0x6ae04f81c4831b) (w 0x20ac0f182d50015 0x38437541c58e4a 0x424011819484f3 0x84427081d3037a))) (q (q (w 0x1dc11f81328047 0x1dec15680fb0602 0x15a40fd81bd0fd2 0xbfc11580168213) (w 0xd2108c5690c0a 0xd60fd81350392 0x15a40fd83a70421 0x19a09ac2010c0a)) (q (w 0xd640e780750226 0x192c003838e80cf 0x273c11f8876800f 0x15a425488d10f7e) (w 0x726301837703f6 0x29e13780a7054d 0x1bb2025c6050095 0x6c02041cf8032))))) (q (q (q (q (w 0x1c0200ac01f002a 0x7ca00dc77f03b2 0x5cc544401f8366 0x6e00d86e282e7) (w 0x5a20d9c1e506d9 0xec19b835d14ee 0x12541f680868077 0x43404880410d76)) (q (w 0xec21980e30226 0x5c2e588510db2 0xb6c12f84090bee 0x18141fe87f505fa) (w 0x12c00a884d03fa 0x95c4554017826a 0x18140c0884c8097 0x5e00a80170402))) (q (q (w 0x4360fb8197108d 0x4fa089c60502a9 0x540e1413582ae 0x180c44c8189026a) (w 0xec0694017802e 0x19b42eb884d03fa 0x17e42b7803f034a 0xee00a860505ee)) (q (w 0x5a01fc0db012d 0x43c03b4017896a 0x25e0fd81bd02c6 0x25a069c98701ed) (w 0x95c12d4097802a 0x43e03a804081b7 0x9b209ac33f0f11 0x60a09fc349069e)))) (q (q (q (w 0x22fc38941558c1e 0x12d401d415784ce 0x258c2d781610fb6 0x1c4c3e081570f12) (w 0xb54229403b8dea 0x1c9409a4163859e 0xec16b86f50192 0x54103403b8e26)) (q (w 0x5a600a82ee826b 0x16a042c0150109 0x54125405b802a 0x60e00a8b0a8303) (w 0x8d2012c0150049 0x540554197802a 0x69600a821e8157 0x4f2084c0150211))) (q (q (w 0x540d0413d802a 0x5600a81c88343 0x1da06cc60f01b1 0x1ff41e981c381aa) (w 0x105432c81038206 0x1f6a01dc03b0236 0x6e40f041c982c2 0x7de0b086d883c3)) (q (w 0x1bd201dc3cb0075 0x5b4092415782ae 0x512092c6d514ea 0xec3da87cf0916) (w 0x7f60648124828b 0x1bd40fe826301b1 0x1f040ab87890e26 0xe2a0a2c7db028a)))))) (q (q (q (q (q (w 0x1fac0b787c1057a 0xec3da80c903fa 0x7f616d87130dea 0x494131817f0225) (w 0x1e2438986f50192 0x1c4a089c14503fa 0x1ed437a87891496 0x7ec4fc41258076)) (q (w 0x282c3894145837a 0x1ed437a87db0916 0x7ec0c141fd8076 0x44e089812503fa) (w 0x183c10781570f11 0x44e08987c11006 0x200c092c60f03e1 0x99445f41578f82))) (q (q (w 0x233c3ed8a0303e3 0x1e24389847702de 0x1ed437a811301da 0x1e2417a81570076) (w 0x1ed437a811301da 0x6f40f5403b8076 0x18c2d281ec8227 0xc243bc85170fd2)) (q (w 0x7243894063837a 0x55e100803b1456 0x6520e4c48b01cd 0x7ec0de82b100fa) (w 0xfe06a803e80fb 0x61c5408105026e 0xec3e080a50882 0x72c15a403b82ae)))) (q (q (q (w 0x56c14b40d58082 0xea05ac48b016a 0x1ec087403b820e 0x416064870080f7) (w 0x76a087c22d0a1d 0x2b20abc4850912 0x11b44d184ed0cfa 0x215452885cd08e6)) (q (w 0x217c14d800504ce 0x56e0b781cc815b 0x56a058c0b10285 0x12a0adc29b000a) (w 0x1cc0b1804b92a6 0x1c7c10585cd059e 0x14133802b050a 0x12c22941958536))) (q (q (w 0x18ea025c29b000a 0x121c209814104ae 0x175458482e5057e 0x217c016829b000a) (w 0x99c14180c30192 0x166c09783fa839b 0x4be0d386410326 0xdba0c9c1d90e29)) (q (w 0x7820edc34f00d6 0xf5421084bf076a 0x8a432d8095062e 0x23d415380cb0186) (w 0x786133814301da 0x3de00180f700a1 0x7b613288bf0e11 0x7f61a582c51239))))) (q (q (w 0x1c9401582d50095 0x3de07b81a68057 0xe6433d88dd06d9 0x83e33a8044840f) (w 0x84638082710d89 0x87e38682710da1 0x206a08fc11f041d 0x83e52987e1053e)) (q (w 0x2f40bb83dd06d5 0x206a11ac63f0457 0x91411e861507d6 0x14940a886f30532) (w 0x8f601d81e30696 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,119989651124392437494104068),(5,32040223829836485148057604),(6,548888),(7,17047003262),(9,125358822285364),(10,17114652897),(11,2089175),(12,1253428),(13,1008906382290108469),(14,123709689569484),(15,1044961019443609733),(16,140754603008225),(17,1040457422433869977),(18,9482563306522783318068),(21,2150187975286545047490789837537284),(23,37936842579973),(25,7674683292164526555269),(26,15503581320),(27,7932924201697455186054),(28,1153045214564941969),(29,983093),(30,314468810054886610900305330238),(31,10268876934),(32,9798992004),(33,34088551882759),(34,11953958589105315053572),(36,20937592538597162213959809439333818386),(37,17614339893547377029044560794801455108),(38,314468810276279065531296178201),(40,29138736037893),(42,12013690932),(43,122408425204430165802319938),(45,17114071092),(46,66527232106504),(47,4685950429615349800985),(48,140200014569524),(49,9408911461862038225079),(50,14647178713120188342281),(51,127008022601863),(57,572024226576769071),(58,9731907719),(59,84122438541365),(60,53331682893849),(61,9799082121),(62,1040432129505411125),(63,10268844169),(64,17114513494),(65,4686017986907825692697),(66,12685000756),(67,936843840987472005),(69,14499438108649850052614),(72,53327991848977),(74,1764745442952505436582666146332690),(75,1040449723704746037),(76,17181712537),(77,129757741850832),(78,15101247574),(79,11611185204),(81,3800475183379724541977),(82,15100747909),(83,30239120072723),(85,1843252),(86,21103644626025583686772934912913088530),(87,59377654865940),(88,38387158345452509347618841),(89,7748515290158765678644),(90,38387195238940656766492694),(91,1098976176620339252),(92,262472608247911428357827690528),(93,436896996302168093),(94,8187912261),(102,1008890437694128215),(104,15100993689),(105,688326097714452092432729432082),(106,12282118276),(107,10000425012),(108,123707340488849),(109,119988322814685248619692036),(110,2089113),(111,10000310324),(112,123159664861280),(115,1040432127760121943),(116,1143993478645456921),(121,117660025880662),(123,48522460603633246280051659475792371718),(124,10268893316),(126,311997463706443362386831654937),(127,140200014717063),(129,118761685458997),(130,819684822552354837),(131,249),(132,1148544910854660149),(133,980486898419940576772554489885),(134,30226466255621553893367861),(135,4095645615356193062959),(136,1153061707440439407),(137,1044962119425327268),(138,15503999151),(139,1040449723704950919),(140,14499618278475347378220),(143,2109618213084350218185318691151876),(146,15101051040),(151,166074744742845374575151564105270912237572),(152,1801492083522560018),(153,127005875372168),(154,12483674284),(156,571990141984759834),(158,12685074484),(159,2150190460838805019495259122638869),(161,3763527634444456501268),(162,127006882119863),(163,38387305919405099762221085),(164,2068969206398035638029838209662980),(165,56630687481875),(166,1116972981668618360),(167,14905541226988338339893),(168,69825901289551),(169,232759023551595153349777989636),(170,1843415),(171,311992023466450110261653766210),(172,1098981675118002228),(173,38387305919387505092927508),(174,4686022491058282971183),(175,4021840609816753848364),(176,69825498357789),(177,1783483730649063470),(178,1012666085185398941849200246788),(180,1564844),(184,15504023725),(185,53327991832593),(188,69824156237853),(190,12685107252),(192,104466222629009),(193,140203303690423),(194,1908965),(196,140752589611168),(197,53882311630898),(198,14646962521644095184916),(199,4685941425712012869679),(200,218259904036963),(201,1143983581094649881),(202,2576128493783425561685330208432148),(203,17181057076),(204,17181409440),(205,38387859384786503334289452),(208,140200014872726),(210,140203236565206),(211,1315106069726666756),(212,103365100077108),(213,127554959769652),(214,1002769819127108958464948879426),(215,11074052148),(216,15369281588),(217,119989724834808638916993042),(218,127558717841460),(219,38387305941925298331689004),(220,6174498869),(222,15503646887),(223,495453140528062471),(224,32038674285319895036256262),(225,84122639867957),(226,32040223816329534690721796),(227,11745419399),(228,1040432127760146519),(229,12282290311),(230,38386973711363192876605465),(231,125351036878872),(232,77379960255384546129690686),(233,8560329705974398378119),(234,17614360195764928077464281604348329988),(235,140200014717075),(236,53329870954521),(237,468430991464275975),(238,1008859096780546068),(239,88859885128365020432351286),(240,2555846084179626434408431040765977),(241,3959857172),(242,1787965337627672585),(243,123155570999392),(244,123155570753623),(245,127555161342116),(246,1008904729264562201),(247,127554490237064),(248,98409847693337),(249,127555161325704),(250,1450129),(251,684616968858673176),(252,1806001728584532012),(253,1908967),(254,77380661150554969770483734),(255,124807187431476),(256,177),(257,572024229798355023),(258,20856405592772658254225414),(259,144297005566886928284071604890600348909572),(262,490925348289355796),(263,38387305941907154175115308),(264,819734300642943001),(265,70126220505415531538866201),(266,792721505079361671),(267,1153051809486839968),(268,140752589291685),(269,21103644626026188297274718012517597228),(270,4685936918815997894663),(271,1035907085977952281),(272,1035911484024479797),(274,69826236555293),(275,1044931881580306577),(277,713090338407998962340387323912),(279,468422194498838549),(280,33551602465288054177587206),(281,14429904948),(282,1002768307600777946666782392328),(283,81922609283096),(284,2007092),(285,2576128491667288936085707345477676),(286,38387305946426697526452244),(288,30238717452295),(290,69822545502228),(291,140203236524128),(292,71939646596776401702412313),(294,9408884439714316550316),(295,792721503871025244),(296,140750240350269),(297,127555161325607),(298,314470321470447075263718572076),(299,14647012062339038109700),(300,66527634972742),(302,15570616456),(304,70126220505419381507285014),(309,29139474259987),(313,12282388532),(314,12550823988),(315,16443547700),(316,123159664394264),(318,1148545463831027751),(324,1751936540138848260),(325,3837386691972967055367),(326,10847144912743133528070),(327,81922609283100),(328,70126220505428727356121113),(329,1153046855643725840),(330,77077581330136376671658009),(332,69825968316486),(340,1365185175439756402694),(341,262470492332655769768214151186),(348,8523595823),(349,153521189556928375632842383381),(353,13503588686185123004494),(355,725163109400576024),(356,4686022491057880162372),(358,720660063086346385),(376,2576138398512259912545276376047660),(377,58829375463477),(381,69825498636335),(385,12617670708),(386,118478567708927282362368006),(395,51682885427207),(401,129757876101284),(410,5963711797206095015907479890599940),(412,1182071540700742911100902374766373612128714758),(422,963840145755914293),(434,4095636594410358423596),(441,69825968332808),(447,15053020595190753755202),(451,8523472967),(459,57180846399558),(460,262473514794756239832709087236),(466,69822679785517),(471,1823994134176776196),(474,67073766473773),(475,117658482622550),(477,8523489359),(490,21442624430087),(501,468430990793498671),(504,1819512527466643500),(511,1842030525603495980),(519,47832446869511),(520,1148545463832150192),(521,34088551882774),(526,6752080345311889596503),(552,262472305979617089645590052891),(553,1783483730447679532),(559,17614218290707897049534109230584750124),(570,53331481591837),(586,10804756496),(604,1769972931565568044),(623,5839020087),(628,4501496501875354517541),(635,495453140528414807),(676,3959857188),(677,50582702825532),(690,1648378493358686254),(691,1648386740299874350),(776,38387158331941711203450884),(777,103366375375008),(778,262470492037476332793191841836),(783,3318039),(784,2576128490155799620174094440783916),(787,6510190624),(789,1033125766064871882756),(790,3252501),(798,3350811),(799,3318049),(802,3252517),(805,3252519),(807,3350823),(809,14352044320389790793794),(811,14499618272979467206722),(813,30830043577577798159613956),(819,876636),(825,3318085),(827,14942340130748496445506),(828,1824007332880343058),(829,14610298737421724516418),(830,1787978535861379090),(832,1837518131762454546),(835,544996034964398118),(837,15101255833),(838,3318111),(840,262472305979671133941301526556),(883,69826371133527),(889,69825901322327),(911,454892702778163205),(914,32989040254996),(917,56630687506451),(919,6752080354657738432599),(923,60480052568151),(971,1026920778719633462),(994,126459139006569),(997,7181353014),(1006,56631157776466),(1008,8523595838),(1009,13503588675189469765710),(1011,247607957346947703477347958790),(1012,1071984270166614182),(1019,84122774044758),(1025,136350247354464),(1033,8523726942),(1037,8523726910),(1038,7010555469508534222868),(1039,7248535643),(1040,77682080885699778205302920),(1042,6174695484),(1045,30240126828564),(1046,468427693399597124),(1049,67076383744045),(1051,73752887693693471329730708),(1056,963858841211764822),(1059,7248240693),(1060,572013781216305199),(1064,67076719288349),(1066,8523579452),(1071,32989040255012),(1075,34088551882790),(1078,8523710556),(1082,1153025970023956541),(1097,6509797393),(1098,10805313560),(1103,391858252256043033),(1104,14647106643980540108804),(1109,30240126844950),(1111,123314344747336098625716290),(1115,50581092057133),(1119,29140413816857),(1120,30240126771225),(1121,1143983578276077593),(1122,572010485164728400),(1133,139647641436257),(1137,53332622417937),(1141,4058752127208035762198),(1144,119687567288493311217205314),(1146,391847256133115929),(1153,2150165698411241641351949769031684),(1158,423386197420032007),(1164,468430991934283783),(1165,468430992672546863),(1166,56631157776406),(1169,131406002446473),(1170,56630687973398),(1177,1076417492459118630),(1179,936845489248206983),(1185,10805313564),(1189,122408425186410819356295234),(1200,34088551653395),(1201,14429905074),(1207,1040453574143393927),(1211,876604),(1216,1117010915222388856),(1220,88859885128367218314625047),(1221,468430992672809039),(1227,8523702366),(1232,572024229395554336),(1233,4021845122763840700453),(1237,50581561843748),(1239,100067436838928),(1240,3837283092687386517525),(1242,69826370822199),(1247,77380660763244850986803225),(1265,423386197419933721),(1267,468427692124086289),(1270,57181383442509),(1284,51682885427219),(1301,17114202265),(1320,8523710524),(1321,3910993502292410744876),(1322,67074706038837),(1326,495453140528382039),(1327,30240126771220),(1334,5839020054),(1338,1116971880478351369),(1341,144296838723706290810587421937615168020501),(1360,21103705478206154725143263955883868206),(1371,1035927977974374454),(1374,1026904286045216792),(1381,69825095983126),(1382,18135916674773720695455750),(1384,454892702778236933),(1390,15944596504593),(1396,12282282137),(1401,11953958589105986699334),(1402,15089733919008555704326),(1405,125352446599196),(1406,1144040757646008425),(1412,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16640dc88b70435 0x1940b28691040e 0x19ec1bf80cb0192 0x5443798299047a) (w 0xec395834b0a4a 0xa3420d836c80cb 0x401780290b36 0x20ac13381c50322)) (q (w 0x59639281630c96 0x1eba103c2d70db1 0x1eda11fc7d1002e 0x5c3c540818102) (w 0x16b408b424b8efa 0x9740f5803703a6 0xde0de81fb0402 0xbc208bc0510c21))) (q (q (w 0x26841618565090e 0x4ba0e9c5cd0c4e 0x215406580c30986 0x99c2e6872510be) (w 0xdec3f1412f874a 0xaa098c67d0262 0x166c09880030186 0xb3c0b181f90322)) (q (w 0x46435381d3025e 0x173403983a504ce 0x1aa4045818c825f 0xe940e982410d4e) (w 0x2b20e9c5cd00e6 0x149c072811d032a 0xeec16140ad8076 0xa641b7894b01cb)))) (q (q (q (w 0x12c358812300a6 0xb940a783ff0056 0x2b402884131156 0x1c3c097402b83a6) (w 0x2304387404b9182 0xe9402585270056 0x142e6803b00e6 0x268a015c8c10e12)) (q (w 0x1544528404b8556 0xac00d405385aa 0x1c3401b87068057 0xdc3d540ad82c2) (w 0xae01580ad0f76 0x183c056c9430311 0xac08ec8c10976 0x1df2091c02b013a))) (q (q (w 0x48e015812302aa 0x80401b80d9043d 0xae091802b013a 0x117c31f806b0455) (w 0xebc1ea80950922 0x2b2c4558117029e 0x1cc3de80cb0186 0x50c1d280ed11ea)) (q (w 0x6c2e680b11182 0x117a058c0050056 0xe942e6814f046a 0x25dc30782508247) (w 0x1ac1ea816b0246 0xb8c32d80950922 0x30c56588ab022e 0x3b447a80730196))))) (q (q (q (q (w 0x12ec2e688c10286 0x9140f1820e812b 0x21542358038822f 0x120c38082d70422) (w 0x183c08281170572 0x1405880950f0a 0x72438640398056 0x7c415640958e12)) (q (w 0xbec3dd8709037a 0x1b9c3de40b185ea 0x32404a41058a7e 0x41414d80b1022e) (w 0x7aa015c0390056 0x87c0fd81bd0432 0x256307820101b2 0x1eda015c0390056))) (q (q (w 0xde0fd8183006e 0x5c01b88c30495 0xde015823f0102 0x1f0a01cc0170e29) (w 0x44a058c7ab002e 0x1f440f0878b001e 0x1e2a089c7d70f4e 0x44c3e180951186)) (q (w 0x44e3e881fb0402 0x45e3dd81d90e19 0x167c2d584e1106d 0x92405f84b7095e) (w 0x15a40fd8143052a 0x48c031801a8247 0x111c08b81fb0ad2 0xdc20a803b0b7e)))) (q (q (q (w 0x25411087828037 0xac089801b002a 0x94c1514015806e 0xae16781cc8037) (w 0x86a01bc26714f5 0x27b42cd806387f2 0x1440ea81c509ba 0xe942e68a55006e)) (q (w 0xec1338525031e 0x130c0af886c812b 0xbc38f837107b6 0x63404a82570242) (w 0x14940c78453006e 0x173452a83a504ce 0x1a02015c03b0056 0xa8409380c315ea))) (q (q (w 0x206c0df850d097e 0x1504333899705e6 0x1494015837d0a7e 0xae01d85cd14aa) (w 0x21b440985030315 0xf7433b815f103e 0x1c7c1b683710692 0x95c0908177005e)) (q (w 0x114c04a863f031a 0x14940c781e307e2 0x295446083a504ce 0x114204ac03b0b9a) (w 0x26d409c839f0abe 0xdc16788470372 0x295401587bd012a 0x99c0c783a51182)))))) (q (q (q (q (q (w 0xae2e6803b0a4a 0xf6c2a781db01ed 0x1f8412a894b10da 0x294c30f86451036) (w 0x1f2c29283f108a6 0xde01d824503c6 0x187c0f280d30251 0x165c0ae83f108a6)) (q (w 0xec292826b050a 0xb8c40e40958f96 0x15840ae881b0b2e 0x149424a8095006e) (w 0x76401582010b9a 0x5412281e302e6 0x5740e040378076 0xc9400483290a1e))) (q (q (w 0x14940f18245006e 0xac3e585cd0076 0xd3c0d64037802a 0xfc452983af0fc2) (w 0x2f44d840958a4a 0x4fa05ec3db0c4e 0x206c40983eb090e 0x14942e680bd0ac2)) (q (w 0x12c08640d38076 0x152442381b908da 0xe640d9404b84d2 0x20cc236813f0cf6) (w 0x30c065820300a6 0xec29285cd017a 0x1f2c069804b012a 0x2f406180cb0406)))) (q (q (q (w 0x1c0c01d85250b9a 0x5401581d9006e 0x1dfc0f68962806f 0x5401580370f56) (w 0x7441f4801c8057 0x124c224881f0a9a 0x206c3f0868d0abe 0x12ec2e68a5307e2)) (q (w 0x250c43a401d8f96 0x246c2cb88bf0506 0x742b0881b05c6 0x9140f1860f0976) (w 0x474100803b0a4a 0x7406480ac803b 0xac25d809d0c1e 0x5c461401d802a))) (q (q (w 0x5c0c9402b8102 0x1f0c06c80e8806f 0x804015824b006e 0x7600e8081002e) (w 0x8f2015c0390e0d 0xde01d834b04b2 0x297448e855f0671 0x1cac292848b043a)) (q (w 0xec379834b04b2 0xd2c12c803700ca 0x1ac02240378076 0x190432382890ce6) (w 0x249402782308073 0x165c2cc84f70a1e 0x96429281a7050a 0x752022c03b0696))))) (q (q (q (q (w 0x20ac39280510416 0xd2c12c872b01da 0x143a025c03b03c6 0xb542cb84f70462) (w 0xdb40188287050a 0x964292800100de 0xc601d81e30696 0x11416a820d015d)) (q (w 0x12c07e80310072 0x1cac292834b03c6 0x122018c0370076 0x23ac1f583f51316) (w 0x23d4051889f123a 0x1cac1a5852501da 0x43c02440398076 0x23ac2ca83f50786))) (q (q (w 0xd2c292891d124a 0xc12022c03b0e56 0x114075811f0116 0xdc01880cb0072) (w 0xc601d85250696 0x70435882450acd 0x26240f1822d0c9e 0x29b411784f70a1e)) (q (w 0xde4004832909be 0x741a582590062 0x2601d80150a4a 0x56392820b1055) (w 0x1ba400b81f70ded 0x22540c4401d8012 0x1ba400e86eb0c1e 0x2a4098401d8012)))) (q (q (q (w 0x114c0fc81910b36 0xc60b88135056e 0x174248848b08bd 0x1c20783170086) (w 0x5940d18453036e 0x1cc41581e30e4a 0x20b201bc03b0b9a 0x24341b2862b005e)) (q (w 0x2ec3738a091612 0x173403982670916 0x204c20b83688073 0x15741eb89a309da) (w 0xc8c2c2858d0dda 0x217c528819d0a9a 0x2437781fb10aa 0x183c1038267003a))) (q (q (w 0x3401b80390dd6 0x2400e82010de2 0x51449187e8806f 0x6f417a8133055a) (w 0xe610081fb0dc6 0x106c20c80e506d5 0xbc014859b051a 0x114c00581910002)) (q (w 0x1a9c133882b03c6 0x173403981190c92 0xbc013836a8017 0x114c45083870776) (w 0x1cc58482610586 0xb2c0bc40438b9a 0x183c100831b0db2 0x26d440d823b05c6))))))) (q (q (q (q (q (q (w 0x122c2b286eb112a 0x1a9c00580430922 0xdc29380730232 0x7ec378800d0b9a) (w 0x2437784150072 0x91a005c03b003a 0x841eb8217058e 0x104417e8585049a)) (q (w 0x7ec2b481a50c0a 0x2437784150402 0xe940054021803a 0x1bbc01c80210dee) (w 0x2e004801d082a 0x22ac28483db00ad 0x8607a836d06e2 0xc000802f0052))) (q (q (w 0xa601d8525001a 0x27b42cd8063075d 0xa40e284dd0516 0x78c25c83f10c62) (w 0x2124133800d1056 0xa601d85250b9a 0xc01780270041 0xe01d8525001a)) (q (w 0x141428381ad1025 0x173405380a90b36 0x8601d852504ce 0x8406780010005) (w 0x340fc83f10c5e 0xa92000c1611092 0x99c17285490576 0x12e431880008007)))) (q (q (q (w 0x60b080290006 0xa640a8819b05e1 0xec29286f30696 0x1bac44a81248007) (w 0xc37182f5083a 0x149400e86f1001a 0xe004803b0016 0x1f9c37581110e6d)) (q (w 0x3bc36c82d70176 0x99c48c82fd03fa 0x149400e8009001a 0x86302803b0016) (w 0x16a40dd89330be9 0x7f407182af0566 0x181401086e305ea 0x149400e80030dee))) (q (q (w 0xe004803b0016 0x2bcc37583d70135 0x1bb42a6866f083a 0x1bcc52886530dc6) (w 0x5441d280530532 0xb541a586f1001a 0x2400585250006 0x1f72010c01d0076)) (q (w 0x164448184f70786 0xed40cf83970b1e 0x5442f80ef116e 0x14941a582671232) (w 0x1b8a00ac2d50076 0x7f407180150342 0x8437b860505fa 0x149437880030412))))) (q (q (q (q (w 0x7401d80090016 0x11cc2a583688007 0x524433400987b6 0x5627482808017) (w 0xa00ec473115d 0xc40ee40218d16 0x1a9c13384e1022a 0x13942e680730232)) (q (w 0x1dfc3de80b1074a 0x3843078098804f 0x8601080298006 0x2c2388679029d) (w 0x8940628855002a 0x3452f82d715a2 0x99c3de80030236 0x1c2405885cd00e6))) (q (q (w 0xc3dd80970efe 0x2e01480210f72 0x3843dd8023004d 0x2e00180210016) (w 0x3c07d807703dd 0xc0de810900fa 0x70c09d401583f6 0x3e4010c003026e)) (q (w 0x8e2208187014a 0x2e001800b03d2 0x46c14082a90505 0x89c46d40278006) (w 0x20400b81fb0402 0x11dc16b89ab033a 0xac280800b0006 0x1fc0fa81f28053)))) (q (q (q (w 0x18b432583348057 0x99c07880268063 0xc08d8152804f 0x99c1418281005a) (w 0xbac23981b8806f 0x22ac114803711e2 0xc433280270826 0xa041418977005a)) (q (w 0x99c001811b001a 0x6a016c00b0176 0xc5430282e3001e 0xa00dc201063e) (w 0x7ec00d403182f6 0xb4165826702f6 0x6e00185010052 0x541008a2b0f15))) (q (q (w 0x7200ac01b0006 0x1b4462836b070e 0x3405c817507be 0x18fc1ff80030236) (w 0xe944cb82fb07e2 0x1c017848b1612 0x2ec17d803702c6 0x2434001811b001a)) (q (w 0x2c245899704ce 0xb2c1008314800f 0x1f8401b817b05c6 0x6e001848b0176) (w 0x1e28080070029 0x5424580e70e01 0x58400385010016 0x1e280800b002a)))))) (q (q (q (q (q (w 0x1c1c00ec4390205 0x2c4288003000e 0x1e00a85cd0a02 0x2e00380bb0e19) (w 0xc416586050631 0x9c0a58acc802b 0x149448c80030236 0xbf400a40278076)) (q (w 0x2ec00580270e2a 0x5601180e08017 0xeda005c0030016 0x2e001800b02f6) (w 0x1e2c011c0dd0005 0x55c3e4400b8016 0x2441281850fba 0x236c23b82d70056))) (q (q (w 0xc08d800d0e2a 0x3c00387d10696 0x2c06880e10046 0x7c02040098006) (w 0x80407f81d700ee 0x2428f87c515fa 0xc003803b0016 0x1bcc32b40098102)) (q (w 0x157c14c81df0c92 0x1e1455b88130696 0xec245801b0f06 0x1c001811b001a) (w 0x2e0018009002a 0x238c01f82cd0da1 0x2ba40bd870d0396 0x122c00180070202)))) (q (q (q (w 0x344070803b0e5e 0x2e001800b0012 0x1ec4001811b0001 0x1ebc00483a51092) (w 0x82000c0070016 0x210422080a50fee 0xc00580010f56 0x3cc1a680088003)) (q (w 0x7400580010efa 0xe05580018006 0x437881470db1 0x260008018800f) (w 0x2e02a80d7016d 0x279c048820502e5 0x2d402640158002 0x6e076829b000a))) (q (q (w 0x4aa005c0010015 0x41400d401d94ea 0x5fc02d401b8976 0x10200fc6c50f16) (w 0x7cc0f581b500b2 0x9dc0c282010016 0x7a010c0010362 0x1e1400281471126)) (q (w 0x64374401f8002 0x50409c40198002 0x9e00080b68047 0x5f2014c00102b1) (w 0x40d4402b8002 0xbe00080de805b 0x9ca018c0010471 0x413a40378002))))) (q (q (q (q (w 0xee00080848073 0xa4a009c0010025 0x402d403f8002 0x11600080b28087) (w 0x182024c0010605 0x411b404b8002 0x960008024809b 0x8ca027c001051d)) (q (w 0x40cb40518002 0x15600081fe80a7 0x27a02bc001035d 0x40d540598002) (w 0x176000813c80b7 0x1baa000c001039d 0x36c085406183ce 0x3040ad8475018e))) (q (q (w 0x15c013406382b6 0xb2013c031005e 0x196020805780ae 0x86a026c049009a) (w 0x93c377854f090e 0x5fc0fa80670bbe 0xb6416886b9009a 0x2af442a88930596)) (q (w 0x1bc436c85cd08ee 0x84004800d0002 0x1040178056801b 0x1360b78062805f) (w 0x16041f6805b0111 0x23403a82150142 0x125435d805303ea 0x460088047002a)))) (q (q (q (w 0x8a00ac04900c9 0x188430a863d12c2 0x154419982c906fe 0x88c2368473008a) (w 0xb2c01d85e314a2 0x2bec008804f002a 0x1734387870b0e02 0x84028800507fa)) (q (w 0x21b429e80628023 0x11dc0b78051000a 0x25bc0438040802b 0x86c18a878302d2) (w 0xf5c1ed817f0092 0x121c16582d905a2 0x13344d786c50906 0x1e5c449805f10aa))) (q (q (w 0x11dc00a87810f0a 0x144002801102de 0x36006802107fa 0x1a1c56e82a11035) (w 0x90c3dd86cd0aba 0x71c04981150302 0xe402c813502d2 0x804014802d00aa)) (q (w 0x843dc80090dd6 0x5a42c0805a8023 0x14c04683150142 0x1a403886cd02fe) (w 0x5610080090dd6 0x23403a882100b5 0x66418a86cd02d2 0x54096816b02da)))))))) (q (q (q (q (q (w 0x1bac1008011017e 0x86c3dd40118012 0x15442ae856d136a 0x24c121847108f2) (w 0x178c52882f9038e 0x173400882cb0076 0x149c3de87910402 0xba008c0210f72)) (q (w 0x1a401a40158092 0x188410d83730f76 0x11e42a8803d05ca 0xec2f18a5108e2) (w 0x149c00880150596 0x1443bf85cd0e12 0x1ee43c887bd0062 0x1c1a006c021001a))) (q (q (w 0x1eac3d8878d009a 0x184a00cc00d0032 0x215436582cb02fe 0x1c1c23b82011126) (w 0x343d580190efa 0x1b540a68936801b 0x5403c83d707be 0x6600486f50092)) (q (w 0x23c019898102cd 0xf7c24186d502fe 0x1e426482f907ae 0x80400c803b0056) (w 0x11dc00486f502de 0x343da87c10e26 0x24003400d820e 0x3400d829b000a)))) (q (q (q (w 0x1e00f8700800b 0x6601b802701a9 0x111c009800d000e 0x340048415000a) (w 0x9e2002c1070042 0x3420a80050106 0x294423c8aa08037 0x1ef43c887b910aa)) (q (w 0x7e010800d000a 0x7c16580110029 0x84c13089b505ce 0x6c3dd81fb0522) (w 0x9e407680310e12 0x143e0800d082a 0x111c00980188023 0x33420a80110efe))) (q (q (w 0x41c0108005001a 0x2436c40058006 0x4600486f4801b 0x108a009c05d0029) (w 0xa5424189e304fa 0x5200cc0ed03f6 0x1ec01280a1011a 0x236c1eb817f00a6)) (q (w 0x2437b820100f2 0xc400580050e2a 0x1f0a005c005001e 0x2e002800b0006) (w 0x18140958071007d 0x1e0438580ed02de 0x8400b80810002 0x5fc35c4001800a))))) (q (q (q (w 0x2400680431126 0x26fc02986d08013 0x3b404886050032 0x42938009000e) (w 0x1400580170102 0x1e00b800a8003 0x5ac0bf80ed0039 0x1e2402180070f6a)) (q (w 0x600580010022 0x91c29389bf0f75 0x84030877f0f72 0x5c0408003000a) (w 0x4002800b0c0a 0xc40180428007 0x4a000c0010016 0x41c00580010096))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h120 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722759 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1065 85),(R u121 Z2102 121),(R u96 Z3297 96)⟩,⟨(R Z189 u100 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2379 u78 78) u126 126),Z3670⟩,⟨(R u79 Z544 79),Z1592,Z2594,(R Z3945 u78 78)⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),(R u120 Z2902 120),Z4057⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1112 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨Z404,Z1358,Z2414,Z3810⟩,⟨Z570,Z1659,Z2649,Z3986⟩,⟨Z901,(R u37 Z1915 37),(R u121 Z2933 121),Z4094⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),(R u106 Z2262 106),Z3488⟩,⟨Z460,(R u85 Z1475 85),Z2444,(R Z3900 u20 20)⟩,⟨(R (R Z640 u5 5) u15 15),(R u106 Z1758 106),(R u37 (R u21 Z2719 21) 37),Z4008⟩,⟨(R Z957 u20 20),(R u37 Z1971 37),(R Z3099 u123 123),Z4138⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1227 120),(R u101 Z2316 101),Z3598⟩,⟨(R Z506 u78 78),(R (R Z1551 u78 78) u126 126),(R u121 Z2516 121),Z3923⟩,⟨(R u79 Z772 79),(R u36 Z1819 36),Z2824,(R Z4033 u20 20)⟩,⟨Z1025,(R Z2035 u56 56),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1076,(R u106 Z2164 106),(R u120 Z3307 120)⟩,⟨(R (R Z298 u69 69) u78 78),Z1319,Z2387,Z3701⟩,⟨Z548,(R u79 Z1598 79),Z2613,(R Z3952 u78 78)⟩,⟨(R u96 Z823 96),(R u101 Z1895 101),(R u120 Z2909 120),Z4062⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1140 21),Z2214,Z3385⟩,⟨(R u1 Z415 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3821⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R u120 Z2674 120),Z3992⟩,⟨Z920,(R u101 Z1936 101),(R u121 Z2941 121),Z4102⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1215 120),Z2276,Z3500⟩,⟨Z471,(R u85 Z1488 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u79 Z657 79),(R u36 Z1771 36),(R u101 (R u85 Z2745 85) 101),Z4016⟩,⟨Z969,(R u101 Z1985 101),(R (R Z3103 u92 92) u123 123),Z4147⟩⟩,⟨⟨Z141,(R u57 Z1242 57),Z2325,Z3611⟩,⟨Z520,(R (R Z1574 u15 15) u32 32),Z2548,Z3930⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2837 120),Z4040⟩,⟨(R Z1036 u92 92),(R u120 Z2051 120),Z3231,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),(R u106 Z2168 106),Z3317⟩,⟨(R u79 Z335 79),(R Z1336 u92 92),Z2399,Z3742⟩,⟨(R u79 Z555 79),(R u96 Z1647 96),(R (R Z2619 u59 59) u179 179),(R Z3956 u78 78)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4085⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1144 21),(R Z2221 u123 123),Z3424⟩,⟨(R u65 Z440 65),(R (R Z1391 u92 92) u123 123),Z2425,Z3825⟩,⟨Z609,(R u101 (R u65 Z1704 65) 101),Z2682,Z4000⟩,⟨Z924,(R u101 Z1940 101),(R (R u121 Z2945 121) u123 123),Z4127⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1219 96),(R u37 Z2285 37),Z3517⟩,⟨(R Z484 u42 42),(R u62 Z1510 62),Z2483,Z3911⟩,⟨(R Z692 u142 142),Z1782,(R u62 Z2771 62),(R Z4021 u20 20)⟩,⟨Z980,(R u101 Z1996 101),(R u62 (R u57 Z3112 57) 62),Z4153⟩⟩,⟨⟨(R u36 Z159 36),Z1256,(R u62 Z2339 62),Z3635⟩,⟨Z532,(R u96 Z1583 96),(R (R Z2563 u58 58) u178 178),Z3934⟩,⟨Z792,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2841 120),Z4044⟩,⟨(R Z1040 u92 92),(R Z2059 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1107 85),Z2183,Z3322⟩,⟨Z400,(R Z1340 u92 92),Z2409,Z3755⟩,⟨Z562,(R u96 (R Z1655 u92 92) 96),(R Z2644 u123 123),(R Z3982 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R u57 Z2928 57),Z4089⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),(R u106 Z2253 106),Z3443⟩,⟨(R u65 Z449 65),(R u21 Z1449 21),Z2429,Z3895⟩,⟨(R Z615 u92 92),(R u36 Z1728 36),(R u120 Z2691 120),Z4004⟩,⟨Z934,(R u37 Z1960 37),(R u121 (R u106 Z2980 106) 121),Z4133⟩⟩,⟨⟨(R u65 Z117 65),(R u120 (R u96 Z1223 96) 120),(R Z2299 u173 173),Z3524⟩,⟨Z499,(R u62 Z1520 62),Z2487,(R Z3918 u78 78)⟩,⟨(R u79 Z757 79),Z1811,(R u120 Z2795 120),(R Z4027 u20 20)⟩,⟨Z988,(R u36 Z2016 36),(R u121 Z3144 121),Z4161⟩⟩,⟨⟨Z178,(R u121 Z1274 121),(R u62 Z2349 62),Z3663⟩,⟨(R u79 Z539 79),(R u96 (R u79 Z1587 79) 96),Z2586,(R Z3941 u78 78)⟩,⟨(R u79 Z808 79),(R u37 Z1878 37),(R u120 Z2887 120),Z4051⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2083 57),(R Z3262 u123 123),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1068 85),(R u121 Z2106 121),(R u120 Z3298 120)⟩,⟨(R Z191 u100 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3689⟩,⟨(R u79 Z545 79),(R u79 Z1595 79),Z2606,(R Z3947 u78 78)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1890 101),(R u120 Z2906 120),Z4058⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨Z405,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3813⟩,⟨Z576,(R u37 (R u1 Z1666 1) 37),(R u36 Z2650 36),Z3989⟩,⟨Z903,(R u101 Z1932 101),(R u121 Z2934 121),Z4097⟩⟩,⟨⟨(R u65 Z70 65),Z1180,(R u106 Z2265 106),Z3489⟩,⟨Z462,(R u85 Z1481 85),Z2450,Z3901⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1761 u100 100),(R u37 (R u21 Z2720 21) 37),Z4011⟩,⟨(R Z959 u20 20),(R u37 Z1972 37),(R (R Z3100 u92 92) u123 123),Z4140⟩⟩,⟨⟨(R u65 Z129 65),(R u120 (R u96 Z1228 96) 120),(R u101 Z2317 101),Z3608⟩,⟨Z512,Z1553,Z2537,Z3924⟩,⟨(R u79 Z773 79),(R u36 Z1822 36),(R Z2827 u56 56),Z4034⟩,⟨Z1027,(R u120 Z2045 120),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1081 21),(R u106 Z2165 106),(R u120 (R u96 Z3308 96) 120)⟩,⟨(R (R Z322 u5 5) u15 15),Z1322,Z2388,Z3703⟩,⟨(R u79 Z550 79),(R u79 Z1599 79),(R (R Z2615 u59 59) u179 179),(R Z3953 u78 78)⟩,⟨Z830,(R u101 Z1896 101),(R u120 Z2910 120),Z4064⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1141 21),(R Z2217 u123 123),Z3412⟩,⟨(R Z429 u137 137),Z1384,Z2420,Z3822⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2677,Z3997⟩,⟨Z921,(R u101 Z1937 101),(R u121 Z2942 121),Z4124⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1216 96),(R u37 Z2278 37),Z3501⟩,⟨Z473,Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1773 36),(R u101 (R u85 Z2746 85) 101),(R Z4017 u20 20)⟩,⟨Z970,(R u101 Z1986 101),Z3105,Z4148⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1245 57),Z2329,Z3612⟩,⟨Z521,(R (R Z1577 u15 15) u32 32),Z2554,Z3931⟩,⟨Z777,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2838 120),Z4041⟩,⟨(R Z1037 u92 92),Z2052,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1104 85),(R u106 Z2169 106),Z3318⟩,⟨(R u79 Z343 79),(R Z1337 u92 92),(R Z2404 u15 15),Z3747⟩,⟨(R u79 Z556 79),(R u96 Z1648 96),Z2639,(R Z3958 u78 78)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u57 Z2925 57),Z4086⟩⟩,⟨⟨(R u65 Z62 65),(R Z1154 u151 151),(R Z2222 u123 123),Z3427⟩,⟨(R u65 Z441 65),(R (R Z1392 u92 92) u123 123),(R u79 Z2426 79),Z3854⟩,⟨(R Z612 u92 92),Z1712,(R u120 Z2684 120),Z4001⟩,⟨Z925,(R u101 Z1941 101),(R u121 Z2974 121),Z4128⟩⟩,⟨⟨(R u1 Z104 1),Z1220,(R u37 Z2287 37),Z3519⟩,⟨Z488,Z1517,Z2484,Z3913⟩,⟨(R Z695 u142 142),Z1785,(R Z2776 u56 56),(R Z4024 u20 20)⟩,⟨Z982,(R u101 Z1997 101),(R u57 Z3117 57),Z4156⟩⟩,⟨⟨Z172,(R u121 Z1265 121),(R u62 Z2343 62),Z3639⟩,⟨(R Z533 u15 15),(R u96 Z1584 96),(R (R Z2565 u58 58) u178 178),Z3935⟩,⟨Z795,(R u37 Z1873 37),Z2849,Z4045⟩,⟨(R Z1041 u92 92),Z2064,(R Z3258 u123 123),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1109 85),Z2185,Z3323⟩,⟨Z401,Z1341,Z2411,Z3756⟩,⟨Z565,(R u96 Z1656 96),(R Z2645 u123 123),Z3983⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4090⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1167 85),Z2255,Z3445⟩,⟨(R u65 Z450 65),(R u21 Z1458 21),Z2435,(R Z3896 u78 78)⟩,⟨(R Z616 u92 92),(R Z1737 u42 42),Z2700,Z4005⟩,⟨Z936,(R u37 Z1961 37),(R u121 Z2981 121),Z4134⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1224 120),(R u101 Z2304 101),Z3525⟩,⟨(R u106 Z500 106),(R Z1521 u32 32),Z2488,Z3920⟩,⟨(R u79 Z759 79),(R Z1813 u100 100),(R Z2804 u126 126),(R Z4028 u20 20)⟩,⟨Z1016,(R u36 Z2022 36),(R u62 Z3166 62),Z4166⟩⟩,⟨⟨Z179,(R u121 Z1277 121),(R Z2351 u42 42),Z3665⟩,⟨Z541,(R u96 Z1588 96),Z2588,(R Z3942 u78 78)⟩,⟨(R u96 (R u79 Z809 79) 96),(R u37 Z1879 37),(R u120 Z2888 120),Z4052⟩,⟨(R u85 Z1060 85),(R Z2086 u42 42),(R Z3263 u123 123),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1073 85),(R u106 Z2154 106),(R u120 (R u96 Z3299 96) 120)⟩,⟨(R Z270 u5 5),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3694⟩,⟨Z546,(R u79 Z1596 79),Z2607,(R Z3948 u78 78)⟩,⟨(R u96 Z820 96),(R u101 Z1891 101),(R u120 Z2907 120),Z4059⟩⟩,⟨⟨Z35,(R u21 Z1131 21),Z2201,Z3375⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2416,Z3816⟩,⟨(R (R Z587 u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R u36 Z2655 36),Z3990⟩,⟨(R Z904 u20 20),(R u101 Z1933 101),(R u121 Z2939 121),Z4098⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1208 u20 20) u32 32) u56 56),Z2268,Z3491⟩,⟨Z465,(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902⟩,⟨(R (R Z644 u5 5) u15 15),Z1765,(R u101 (R u85 Z2736 85) 101),Z4012⟩,⟨Z967,(R u37 Z1974 37),(R (R Z3101 u92 92) u123 123),Z4141⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R u101 Z2320 101),Z3609⟩,⟨Z515,Z1566,Z2541,Z3926⟩,⟨(R u79 Z774 79),(R u36 Z1825 36),(R Z2829 u56 56),Z4036⟩,⟨Z1031,Z2046,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1031⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1083 21),(R u106 Z2166 106),(R u96 Z3309 96)⟩,⟨(R u79 Z331 79),Z1331,Z2390,Z3704⟩,⟨(R u79 Z551 79),(R u96 Z1635 96),(R (R Z2616 u59 59) u179 179),(R Z3954 u78 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),(R u120 Z2911 120),Z4083⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1142 21),(R Z2219 u123 123),Z3415⟩,⟨(R u65 Z434 65),(R (R Z1389 u92 92) u123 123),(R u79 Z2421 79),Z3823⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u120 Z2678 120),Z3998⟩,⟨Z922,(R u101 Z1938 101),(R u121 Z2943 121),Z4125⟩⟩,⟨⟨(R u1 Z92 1),(R u120 (R u96 Z1217 96) 120),(R u37 Z2281 37),Z3505⟩,⟨Z476,Z1506,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩,⟨Z674,(R u36 Z1774 36),Z2753,(R Z4018 u20 20)⟩,⟨Z971,(R u101 Z1987 101),(R u62 (R u57 Z3106 57) 62),Z4149⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1248 57),(R u62 Z2332 62),Z3613⟩,⟨Z522,(R u96 Z1580 96),Z2560,Z3932⟩,⟨Z788,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2839 120),Z4042⟩,⟨Z1038,(R u120 Z2053 120),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1105 85),Z2170,Z3319⟩,⟨(R u79 Z344 79),(R Z1338 u92 92),(R Z2406 u15 15),Z3752⟩,⟨(R u79 Z557 79),(R u96 (R Z1653 u92 92) 96),(R Z2641 u123 123),(R Z3960 u78 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),(R u57 Z2926 57),Z4087⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1156 85),(R u106 Z2250 106),Z3428⟩,⟨(R u65 Z443 65),(R Z1393 u123 123),(R u79 Z2427 79),Z3866⟩,⟨Z613,(R u36 Z1724 36),(R u120 Z2686 120),Z4002⟩,⟨Z929,Z1958,(R u121 (R u106 Z2975 106) 121),Z4130⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1221 120),(R u37 Z2290 37),Z3521⟩,⟨(R u106 Z489 106),(R u62 Z1518 62),Z2485,Z3915⟩,⟨(R u79 Z751 79),Z1808,(R u120 Z2791 120),(R Z4025 u20 20)⟩,⟨Z983,(R u101 Z1998 101),(R u57 Z3118 57),Z4157⟩⟩,⟨⟨Z173,(R u121 Z1268 121),Z2344,Z3641⟩,⟨(R Z534 u15 15),(R u96 (R u79 Z1585 79) 96),Z2577,Z3937⟩,⟨(R (R Z798 u15 15) u32 32),(R u37 Z1874 37),Z2850,Z4047⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R Z3259 u123 123),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1110 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨Z402,Z1353,(R u79 Z2412 79),Z3765⟩,⟨Z566,(R u96 (R Z1657 u92 92) 96),(R Z2646 u123 123),Z3984⟩,⟨Z883,(R u37 Z1911 37),(R u121 Z2931 121),Z4092⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1168 85),Z2256,Z3449⟩,⟨Z455,(R u21 Z1461 21),Z2437,Z3898⟩,⟨(R Z617 u92 92),(R u106 Z1755 106),(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨Z954,(R u37 Z1969 37),(R u121 (R u106 Z2982 106) 121),Z4135⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1225 96),(R u101 Z2310 101),Z3547⟩,⟨(R u106 Z501 106),(R u96 Z1527 96),(R u57 Z2490 57),Z3921⟩,⟨(R u79 Z765 79),(R Z1814 u100 100),Z2806,(R Z4029 u20 20)⟩,⟨Z1018,(R u36 Z2024 36),(R u62 Z3178 62),Z1018⟩⟩,⟨⟨Z181,(R u121 Z1280 121),(R u106 Z2356 106),Z3666⟩,⟨Z542,(R u96 (R u79 Z1589 79) 96),Z2589,(R (R Z3943 u20 20) u78 78)⟩,⟨(R u79 Z810 79),(R u37 Z1885 37),(R u120 Z2892 120),Z4055⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2093 106) 121),(R u120 Z3295 120),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),(R u106 Z2158 106),(R u96 Z3300 96)⟩,⟨Z285,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3697⟩,⟨Z547,Z1597,Z2610,(R Z3951 u78 78)⟩,⟨(R u96 Z822 96),(R u101 Z1892 101),(R u120 Z2908 120),Z4060⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2205,Z3380⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3820⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u36 Z2661 36),Z3991⟩,⟨(R Z906 u20 20),(R u101 Z1934 101),(R u121 Z2940 121),Z4101⟩⟩,⟨⟨Z88,(R u96 Z1213 96),(R Z2274 u100 100),Z3495⟩,⟨Z470,(R u85 Z1487 85),(R (R Z2457 u44 44) u176 176),Z3904⟩,⟨(R u79 Z656 79),(R u36 Z1770 36),(R u101 (R u85 Z2742 85) 101),Z4015⟩,⟨Z968,(R Z1983 u167 167),(R (R Z3102 u92 92) u123 123),Z4143⟩⟩,⟨⟨Z139,(R u57 Z1239 57),(R u101 Z2322 101),Z3610⟩,⟨Z516,Z1571,Z2547,Z3927⟩,⟨(R u79 Z775 79),(R u36 Z1831 36),(R Z2830 u56 56),Z4037⟩,⟨Z1034,(R u120 Z2047 120),Z3211,Z1034⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1085 21),(R u106 Z2167 106),(R u120 (R u96 Z3310 96) 120)⟩,⟨(R u79 Z334 79),(R Z1335 u92 92),Z2394,Z3706⟩,⟨Z554,(R u96 Z1646 96),(R (R Z2618 u59 59) u179 179),(R Z3955 u78 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),(R u57 Z2923 57),Z4084⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1143 21),(R Z2220 u123 123),Z3417⟩,⟨(R u65 Z437 65),(R (R Z1390 u92 92) u123 123),(R u79 Z2424 79),Z3824⟩,⟨Z600,(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120),Z3999⟩,⟨Z923,(R u101 Z1939 101),(R u121 Z2944 121),Z4126⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1218 120),(R u37 Z2284 37),Z3506⟩,⟨(R Z481 u42 42),(R u62 Z1507 62),Z2482,Z3910⟩,⟨Z678,(R u36 Z1775 36),(R u62 Z2770 62),(R Z4020 u20 20)⟩,⟨Z972,(R u101 Z1995 101),(R u62 (R u57 Z3111 57) 62),Z4151⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1251 57),Z2333,Z3632⟩,⟨Z528,(R u96 (R u79 Z1582 79) 96),(R (R Z2562 u58 58) u178 178),Z3933⟩,⟨Z790,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2840 120),Z4043⟩,⟨(R Z1039 u92 92),(R u120 Z2057 120),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1106 85),Z2181,Z3321⟩,⟨(R Z349 u69 69),Z1339,(R Z2408 u15 15),Z3753⟩,⟨Z558,(R u96 (R Z1654 u92 92) 96),(R Z2642 u123 123),(R Z3981 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),(R u57 Z2927 57),Z4088⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1157 85),(R u106 Z2252 106),Z3430⟩,⟨(R u65 Z446 65),Z1447,(R u79 Z2428 79),Z3868⟩,⟨(R Z614 u92 92),(R u36 Z1725 36),Z2688,Z4003⟩,⟨Z932,(R u37 Z1959 37),(R u121 Z2976 121),Z4132⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1222 96),(R u37 Z2291 37),Z3522⟩,⟨(R u106 Z495 106),(R u62 Z1519 62),Z2486,Z3917⟩,⟨(R u79 Z756 79),Z1809,(R u120 Z2792 120),(R Z4026 u20 20)⟩,⟨Z985,Z2011,(R u121 Z3143 121),Z4160⟩⟩,⟨⟨Z175,(R u121 Z1271 121),(R u62 Z2345 62),Z3661⟩,⟨(R Z538 u15 15),(R u96 Z1586 96),Z2583,Z3939⟩,⟨(R (R Z801 u15 15) u32 32),(R u37 Z1875 37),Z2858,Z4049⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R Z3260 u123 123),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1111 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨Z403,Z1355,Z2413,Z3769⟩,⟨Z567,(R u96 (R Z1658 u92 92) 96),Z2647,Z3985⟩,⟨Z900,(R u37 Z1913 37),(R u121 Z2932 121),Z4093⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),(R u106 Z2261 106),Z3473⟩,⟨Z459,(R Z1470 u157 157),Z2439,Z3899⟩,⟨Z618,(R u106 Z1756 106),(R u37 (R u21 Z2716 21) 37),Z4007⟩,⟨Z956,(R u37 Z1970 37),Z3052,Z4136⟩⟩,⟨⟨(R u65 Z127 65),(R u120 (R u96 Z1226 96) 120),(R u101 Z2311 101),Z3560⟩,⟨(R u106 Z505 106),(R u96 Z1537 96),Z2511,(R Z3922 u20 20)⟩,⟨(R u79 Z771 79),(R Z1815 u100 100),Z2823,(R Z4031 u20 20)⟩,⟨Z1019,(R u36 Z2029 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1019⟩⟩,⟨⟨Z184,Z1288,(R u106 Z2366 106),Z3668⟩,⟨(R u79 Z543 79),(R u79 Z1591 79),Z2591,(R Z3944 u78 78)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 (R Z1888 u5 5) 37),(R u120 Z2895 120),Z4056⟩,⟨(R u85 Z1064 85),(R u121 (R u106 Z2100 106) 121),Z3296,(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
