import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2715289 : Store4 := (node (node (node (node (node (lf 57349) (lf 17114603743) (lf 57349) (lf 57349)) (node (lf 972861642219094152) (lf 69826438291535) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 30239925518358) (lf 3195139) (lf 30239925518358) (lf 30239925518358)) (node (lf 16040714439) (lf 139653412798566) (lf 16040714439) (lf 16040714439))) (node (node (lf 13355786375) (lf 486445941139456068) (lf 13355786375) (lf 13355786375)) (node (lf 15369347237) (lf 508967238281003056) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 3326251) (lf 17114325167) (lf 17114325167)) (lf 1761491)) (node (node (lf 9731956871) (lf 1044962122311188646) (lf 9731956871) (lf 9731956871)) (node (lf 15906218125) (lf 2056371) (lf 15906218125) (lf 15906218125)) (node (lf 5839052807) (lf 3260783) (lf 5839052807) (lf 5839052807)) (lf 999917328870719638)) (node (node (lf 47832446984211) (lf 16175145189) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 2089087) (lf 1466419) (lf 1466419)) (node (lf 14631420108) (lf 1884262) (lf 14631420108) (lf 14631420108)) (lf 1826911))) (node (node (node (lf 9798992004) (lf 17114587351) (lf 9798992004) (lf 9798992004)) (node (lf 6509830169) (lf 13503584176538181550126) (lf 6509830169) (lf 6509830169)) (node (lf 104465886920854) (lf 3293443) (lf 104465886920854) (lf 104465886920854)) (lf 62128917192783)) (node (node (lf 13356032135) (lf 1062977070778040484) (lf 13356032135) (lf 13356032135)) (node (lf 1324114368627269638) (lf 9445818464107210014896) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 4161142816) (lf 3195211) (lf 4161142816) (lf 4161142816)) (lf 120960776290452)) (node (node (lf 7674638256168252833928) (lf 66527500755045) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 2039929) (lf 4228243495) (lf 4228243495)) (node (lf 127008023044231) (lf 3187075) (lf 127008023044231) (lf 127008023044231)) (lf 136904298930391)) (node (node (lf 14429659287) (lf 7584194661) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 69827176415294) (lf 1466515) (lf 1466515)) (node (lf 6241755205) (lf 125356540198966) (lf 6241755205) (lf 6241755205)) (lf 69825498701911))) (node (node (node (lf 10000343173) (lf 53332622934048) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 140203907735759) (lf 15100813457) (lf 15100813457)) (node (lf 8523341879) (lf 3227941) (lf 8523341879) (lf 8523341879)) (lf 53331750395921)) (node (node (lf 1677795333) (lf 61029808136231) (lf 1677795333) (lf 1677795333)) (node (lf 15503515783) (lf 1007699) (lf 15503515783) (lf 15503515783)) (node (lf 6778560517) (lf 3211615) (lf 6778560517) (lf 6778560517)) (lf 51682885648454)) (node (node (lf 1220755) (lf 7584161893) (lf 1220755) (lf 1220755)) (node (lf 16040583343) (lf 140754200363224) (lf 16040583343) (lf 16040583343)) (node (lf 5436399625) (lf 1245208) (lf 5436399625) (lf 5436399625)) (lf 16711884953)) (node (node (lf 14429642887) (lf 1639371844329701452) (lf 14429642887) (lf 14429642887)) (node (lf 1458324) (lf 1153061708313116862) (lf 1458324) (lf 1458324)) (node (lf 14832738501) (lf 136353804124246) (lf 14832738501) (lf 14832738501)) (lf 12913153249393756520526))) (node (node (node (lf 13221666949) (lf 9445746397715736690848) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 1080995317645164718) (lf 11611185285) (lf 11611185285)) (node (lf 17114325179) (lf 3162411) (lf 17114325179) (lf 17114325179)) (lf 132506252353743)) (node (node (lf 10268778631) (lf 495453140528185382) (lf 10268778631) (lf 10268778631)) (node (lf 127555161342088) (lf 679987) (lf 127555161342088) (lf 127555161342088)) (node (lf 125358017388676) (lf 3342687) (lf 125358017388676) (lf 125358017388676)) (lf 119311441649815)) (node (node (lf 30238247673875) (lf 15638257893) (lf 30238247673875) (lf 30238247673875)) (node (lf 1369155862660497424) (lf 17114816731) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 57179973910536) (lf 1490998) (lf 57179973910536) (lf 57179973910536)) (lf 6510321755)) (node (node (lf 17593863946248) (lf 1957999) (lf 17593863946248) (lf 17593863946248)) (node (lf 30239992635415) (lf 141304358904033) (lf 30239992635415) (lf 30239992635415)) (node (lf 7449747535) (lf 126459138850916) (lf 7449747535) (lf 7449747535)) (lf 15101321435)))) (node (node (node (node (lf 155655) (lf 140202699612375) (lf 155655) (lf 155655)) (node (lf 972865490711117960) (lf 69826438291503) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34088551759894) (lf 3227907) (lf 34088551759894) (lf 34088551759894)) (lf 13893165199)) (node (node (lf 13355835527) (lf 486445941139456036) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 508967238012370992) (lf 1368103) (lf 1368103)) (node (lf 516145) (lf 3178801) (lf 516145) (lf 516145)) (lf 1728659)) (node (node (lf 13892722831) (lf 1071984270166769830) (lf 13892722831) (lf 13892722831)) (node (lf 3288719399) (lf 1859763) (lf 3288719399) (lf 3288719399)) (node (lf 56630687883271) (lf 3285391) (lf 56630687883271) (lf 56630687883271)) (lf 15101272279)) (node (node (lf 47832446984199) (lf 16712016101) (lf 47832446984199) (lf 47832446984199)) (node (lf 3691405331) (lf 69826438225983) (lf 3691405331) (lf 3691405331)) (node (lf 5436448837) (lf 1966192) (lf 5436448837) (lf 5436448837)) (lf 53332690034775))) (node (node (node (lf 1409359877) (lf 1843297) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 140203907735783) (lf 6509830161) (lf 6509830161)) (node (lf 855784546461073558) (lf 3350935) (lf 855784546461073558) (lf 855784546461073558)) (lf 6510223437)) (node (node (lf 7305658333200028598407) (lf 1044961022799544484) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 8892402629997261095088) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 3244363) (lf 1613893) (lf 1613893)) (lf 118761350267028)) (node (node (lf 1543675923) (lf 7047274597) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 17181909224) (lf 7449468967) (lf 7449468967)) (node (lf 117661570228358) (lf 3219847) (lf 117661570228358) (lf 117661570228358)) (lf 123709622509721)) (node (node (lf 12282159251) (lf 62129722662989) (lf 12282159251) (lf 12282159251)) (node (lf 12550856883) (lf 141304358887615) (lf 12550856883) (lf 12550856883)) (node (lf 7315497029) (lf 123159664394326) (lf 7315497029) (lf 7315497029)) (lf 69825498701903))) (node (node (node (lf 11074084997) (lf 53332622835744) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 140203907735727) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 3211559) (lf 8523341871) (lf 8523341871)) (lf 7584096337)) (node (node (lf 1677860873) (lf 495453140528414790) (lf 1677860873) (lf 1677860873)) (node (lf 127555161342116) (lf 1007667) (lf 127555161342116) (lf 127555161342116)) (node (lf 1459221259950268420) (lf 3244383) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 51682885648406)) (node (node (lf 1253525) (lf 8121032805) (lf 1253525) (lf 1253525)) (node (lf 1450033) (lf 1040507) (lf 1450033) (lf 1450033)) (node (lf 57179973926980) (lf 100065759117336) (lf 57179973926980) (lf 57179973926980)) (lf 6376104027)) (node (node (lf 14429905047) (lf 132507057823917) (lf 14429905047) (lf 14429905047)) (node (lf 11946721428) (lf 1148555359906676926) (lf 11946721428) (lf 11946721428)) (node (lf 15906480269) (lf 126458870415456) (lf 15906480269) (lf 15906480269)) (lf 12913288357932669026382))) (node (node (node (lf 13221798021) (lf 6913040483) (lf 13221798021) (lf 13221798021)) (node (lf 1351813) (lf 1144046262788145326) (lf 1351813) (lf 1351813)) (node (lf 12819292335) (lf 3195179) (lf 12819292335) (lf 12819292335)) (lf 132505178595473)) (node (node (lf 9731907717) (lf 131407143297191) (lf 9731907717) (lf 9731907717)) (node (lf 127555161325704) (lf 67076786634802) (lf 127555161325704) (lf 127555161325704)) (node (lf 1630279) (lf 3178861) (lf 1630279) (lf 1630279)) (lf 999917878962176198)) (node (node (lf 47830433718291) (lf 136905372803303) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174686383) (lf 17114816699) (lf 16174686383) (lf 16174686383)) (node (lf 181425459019852) (lf 1753174) (lf 181425459019852) (lf 181425459019852)) (lf 6510321741)) (node (node (lf 17593863929864) (lf 69826572574823) (lf 17593863929864) (lf 17593863929864)) (node (lf 34638307581975) (lf 141303956250849) (lf 34638307581975) (lf 34638307581975)) (node (lf 6375989319) (lf 131956697071716) (lf 6375989319) (lf 6375989319)) (lf 123710025162959)))) (node (node (node (node (lf 141838207991812) (lf 14967070935) (lf 141838207991812) (lf 141838207991812)) (node (lf 12819112087) (lf 13503521126143398363182) (lf 12819112087) (lf 12819112087)) (node (lf 104465887019174) (lf 3252619) (lf 104465887019174) (lf 104465887019174)) (lf 1712209)) (node (node (lf 11208417415) (lf 486445941139210276) (lf 11208417415) (lf 11208417415)) (node (lf 56628540137479) (lf 508966138500743216) (lf 56628540137479) (lf 56628540137479)) (node (lf 516129) (lf 3350935) (lf 516129) (lf 516129)) (lf 14698602707)) (node (node (lf 7674566190327676371080) (lf 1908841) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228259887) (lf 1728691) (lf 4228259887) (lf 4228259887)) (node (lf 127008023109831) (lf 3342703) (lf 127008023109831) (lf 127008023109831)) (lf 16711885015)) (node (node (lf 10268893331) (lf 16712081641) (lf 10268893331) (lf 10268893331)) (node (lf 1499315) (lf 69827176546398) (lf 1499315) (lf 1499315)) (node (lf 6241787981) (lf 2031736) (lf 6241787981) (lf 6241787981)) (lf 69825498701915))) (node (node (node (lf 4630585349) (lf 53332690051153) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 132507192058063) (lf 10805780625) (lf 10805780625)) (node (lf 1564735) (lf 3211529) (lf 1564735) (lf 1564735)) (lf 7583965261)) (node (node (lf 1122313) (lf 1062977070777794724) (lf 1122313) (lf 1122313)) (node (lf 12282290311) (lf 9445818464106941382832) (lf 12282290311) (lf 12282290311)) (node (lf 6778626117) (lf 3293515) (lf 6778626117) (lf 6778626117)) (lf 120960373522580)) (node (node (lf 10134659219) (lf 8121032807) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 17181909208) (lf 7449600047) (lf 7449600047)) (node (lf 126457663250566) (lf 1179664) (lf 126457663250566) (lf 126457663250566)) (lf 16711950553)) (node (node (lf 14429642899) (lf 7584194637) (lf 14429642899) (lf 14429642899)) (node (lf 12282388627) (lf 1153061709118554334) (lf 12282388627) (lf 12282388627)) (node (lf 7315628109) (lf 125358687682646) (lf 7315628109) (lf 7315628109)) (lf 69825364451415))) (node (node (node (lf 13221568645) (lf 53332488618016) (lf 13221568645) (lf 13221568645)) (node (lf 19596091396) (lf 140203773452495) (lf 19596091396) (lf 19596091396)) (node (lf 12819325111) (lf 3227943) (lf 12819325111) (lf 12819325111)) (lf 6510223377)) (node (node (lf 9739988966106397196292) (lf 495453140528414758) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881714614408) (lf 811091) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15369609413) (lf 3277151) (lf 15369609413) (lf 15369609413)) (lf 47834259308566)) (node (node (lf 1220741) (lf 8121098345) (lf 1220741) (lf 1220741)) (node (lf 7583703087) (lf 1007707) (lf 7583703087) (lf 7583703087)) (node (lf 57179302821896) (lf 125354526933016) (lf 57179302821896) (lf 57179302821896)) (lf 6376087635)) (node (node (lf 118209782145159) (lf 132507057627309) (lf 118209782145159) (lf 118209782145159)) (node (lf 11946721428) (lf 141304358969585) (lf 11946721428) (lf 11946721428)) (node (lf 5436465223) (lf 131956428636256) (lf 5436465223) (lf 5436465223)) (lf 12913288357382577635406))) (node (node (node (lf 2617434119) (lf 15504023779) (lf 2617434119) (lf 2617434119)) (node (lf 1876133) (lf 1974385) (lf 1876133) (lf 1876133)) (node (lf 140200551833775) (lf 3244331) (lf 140200551833775) (lf 140200551833775)) (lf 6107619411)) (node (node (lf 10268778629) (lf 1071984270166999238) (lf 10268778629) (lf 10268778629)) (node (lf 2441262) (lf 2056419) (lf 2441262) (lf 2441262)) (node (lf 5839118407) (lf 3211631) (lf 5839118407) (lf 5839118407)) (lf 999917878962176150)) (node (node (lf 30238247673863) (lf 16175145191) (lf 30238247673863) (lf 30238247673863)) (node (lf 16174686381) (lf 16846119099) (lf 16174686381) (lf 16174686381)) (node (lf 1695949) (lf 1835104) (lf 1695949) (lf 1695949)) (lf 15101305051)) (node (node (lf 720660063086346376) (lf 69826572574799) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34088551858214) (lf 141304291786976) (lf 34088551858214) (lf 34088551858214)) (node (lf 7449862223) (lf 136354743648356) (lf 7449862223) (lf 7449862223)) (lf 140202833862871)))) (node (node (node (node (lf 1204357) (lf 14967038159) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 13503584177088541343790) (lf 2214797329) (lf 2214797329)) (node (lf 100617260679318) (lf 3260675) (lf 100617260679318) (lf 100617260679318)) (lf 6510223439)) (node (node (lf 13355901063) (lf 128108474179749) (lf 13355901063) (lf 13355901063)) (node (lf 1324087980348203014) (lf 141303419363565) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 401441) (lf 3293509) (lf 401441) (lf 401441)) (lf 14564237461)) (node (node (lf 7674638247921714299016) (lf 62129454243941) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7449485359) (lf 137454121795762) (lf 7449485359) (lf 7449485359)) (node (lf 118211393151111) (lf 3252619) (lf 118211393151111) (lf 118211393151111)) (lf 14564384921)) (node (node (lf 10268893319) (lf 1941613) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 69827176546366) (lf 1532083) (lf 1532083)) (node (lf 7315529805) (lf 2080894) (lf 7315529805) (lf 7315529805)) (lf 53332690001999))) (node (node (node (lf 4630683653) (lf 53332622934096) (lf 4630683653) (lf 4630683653)) (node (lf 15100813465) (lf 132507192058031) (lf 15100813465) (lf 15100813465)) (node (lf 4228309039) (lf 3277077) (lf 4228309039) (lf 4228309039)) (lf 62128917192781)) (node (node (lf 1677795335) (lf 1892455) (lf 1677795335) (lf 1677795335)) (node (lf 15503646887) (lf 1007715) (lf 15503646887) (lf 15503646887)) (node (lf 5167947781) (lf 3342667) (lf 5167947781) (lf 5167947781)) (lf 1761367)) (node (node (lf 151734014066692) (lf 66528037642341) (lf 151734014066692) (lf 151734014066692)) (node (lf 16040452263) (lf 16712007896) (lf 16040452263) (lf 16040452263)) (node (lf 5436399685) (lf 125353990062096) (lf 5436399685) (lf 5436399685)) (lf 15101272217)) (node (node (lf 12282159239) (lf 7315693645) (lf 12282159239) (lf 12282159239)) (node (lf 1458340) (lf 1153061709118423230) (lf 1458340) (lf 1458340)) (node (lf 14832771277) (lf 131955757547606) (lf 14832771277) (lf 14832771277)) (lf 69825364418639))) (node (node (node (lf 13221601413) (lf 9445746397716005191840) (lf 13221601413) (lf 13221601413)) (node (lf 1417381) (lf 140203773452463) (lf 1417381) (lf 1417381)) (node (lf 140200551866551) (lf 3326247) (lf 140200551866551) (lf 140200551866551)) (lf 7583965201)) (node (node (lf 9731907719) (lf 468430992672604198) (lf 9731907719) (lf 9731907719)) (node (lf 127554490237064) (lf 811059) (lf 127554490237064) (lf 127554490237064)) (node (lf 15369543813) (lf 3318163) (lf 15369543813) (lf 15369543813)) (lf 51682885550102)) (node (node (lf 1237015) (lf 132506789404901) (lf 1237015) (lf 1237015)) (node (lf 7583703057) (lf 8523833435) (lf 7583703057) (lf 7583703057)) (node (lf 57179973926920) (lf 131951596797976) (lf 57179973926920) (lf 57179973926920)) (lf 1810525)) (node (node (lf 17593863946260) (lf 131957301805228) (lf 17593863946260) (lf 17593863946260)) (node (lf 1343636) (lf 141304358969569) (lf 1343636) (lf 1343636)) (node (lf 6376005711) (lf 139653010145376) (lf 6376005711) (lf 6376005711)) (lf 140202833862875))) (node (node (node (lf 4764917767) (lf 15436906723) (lf 4764917767) (lf 4764917767)) (node (lf 15369281669) (lf 508967238281003088) (lf 15369281669) (lf 15369281669)) (node (lf 17114325175) (lf 3309867) (lf 17114325175) (lf 17114325175)) (lf 5839151123)) (node (node (lf 112161729912964) (lf 1071984270166999206) (lf 112161729912964) (lf 112161729912964)) (node (lf 12483674284) (lf 2056403) (lf 12483674284) (lf 12483674284)) (node (lf 6912925767) (lf 3244399) (lf 6912925767) (lf 6912925767)) (lf 999917878962077846)) (node (node (lf 47832447000599) (lf 16712016103) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686353) (lf 8188166236) (lf 16174686353) (lf 16174686353)) (node (lf 1794255) (lf 1867876) (lf 1794255) (lf 1794255)) (lf 123160135155916)) (node (node (lf 972865490711134356) (lf 69826572574767) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34088551858198) (lf 141303889133792) (lf 34088551858198) (lf 34088551858198)) (node (lf 14027448519) (lf 131956831289446) (lf 14027448519) (lf 14027448519)) (lf 15101321431)))))
set_option maxRecDepth 65536 in
private def p2715289 : Prog := (q (q (q (q (q (q (q (q (w 0xba21c1c13f0361 0x76c108438585a6 0xe26161823e870f 0xb9a1c5c05f00ed) (w 0xcc03c438d84f6 0xe4615980fe871f 0x6f21c9c2b90365 0x19c004439580d2)) (q (w 0x86c119406580ca 0xe5e1a5832880cf 0xb921ccc121017d 0x7fc0de439b85a6) (w 0xac615882e4873b 0xba21cfc2d305cd 0xaa1d0c2d30222 0xcdc196402b8162))) (q (q (w 0xe8e05e815b063e 0x3c21d2c0ad020d 0x221d3c05101d2 0xc2c19043a980a2) (w 0x6840d4430b817a 0xe5610483948643 0xd521d5c0e501e1 0x90a1abc357049e)) (q (w 0x45c05f43ad815e 0xebe0888128822f 0x2f216bc2d705d1 0x1541d4431f863e) (w 0xec608880fc8753 0xcf216ec2dd058d 0xece142815b072e 0x84a1dac2d305bd)))) (q (q (q (w 0x64c10a43b78326 0x9d40b043b98112 0x9d615682a902fe 0x6da154c2db017d) (w 0x1e2156c1e900be 0xc0c00243bb80ae 0x69416e4303860a 0xc16185834485bb)) (q (w 0x3ba1dec16b05bd 0x2ac05f43bf81ca 0xf0e13482de8783 0x54a1e2c1eb05d1) (w 0xc7405e43c78326 0xf261578220863b 0xba2195c32b02b5 0x17c0da42e98566))) (q (q (w 0xf3616983c28797 0x8aa1e7c3050509 0xae40da43d1826e 0xf560e282ce87a7) (w 0x3b60d180ed058d 0xb3a1ebc11905e5 0x6840de43d983a2 0x56c1cb833087b7)) (q (w 0xb6c1eb439783ea 0xf760d081aa87af 0xf7e0da82b50465 0x6ea1f0c1cd0599) (w 0x86c11a43e383f6 0x9c014810687cb 0xfa604980f687cf 0xe8a14dc1810535))))) (q (q (q (q (w 0x8da1f5c2810506 0x7fc10c43ed856a 0x6640fd821887df 0x7ee13482248333) (w 0x6da10cc3ed0369 0x4ec11b43ed827e 0xf6e0e183da87e3 0x3ba1f9c0530355)) (q (w 0x65c0ac43f58586 0xfce0d083f282b3 0x45a01fc173007d 0x65c1524117823a) (w 0x65e10d8236823b 0x87411e43f7827e 0xbbc14982a887f3 0xf5c1cc829385e2))) (q (q (w 0x46417743fb8516 0xfca154c2a9017e 0x92c1fb43f3838e 0xc26184800487ef) (w 0x12180c3010009 0xc6405e4005860e 0x2f618d80bc860f 0x56a18cc32902b5)) (q (w 0xcbc0ad431b865a 0xc1e1a4830682b7 0x2f2180c34b0601 0xd2c18c40bd8696) (w 0xc461a383108633 0xd0218ac3470629 0xd0c00243298686 0xc9e19b8326800b)))) (q (q (q (w 0xc6a184c3370611 0xc9418b431b866e 0xc960578240862f 0x472196c2c101e1) (w 0xc0a06bc0d704d2 0x6cc0db819f0282 0x26e04d80f2823b 0xb7a024c1850091)) (q (w 0xb32079c223055e 0x79416b4185838a 0x6240c7815a855f 0x63e07180fe8313) (w 0xae407f405980b2 0x16002830e859b 0x8ca16bc0550351 0x3f213dc21b04f6))) (q (q (w 0x31c173430f8566 0x30c187832f818a 0x1402740c5818a 0x7e00f8236800b) (w 0x13e06380c307c9 0x30e0bd817d0465 0x88200ec01d003d 0x5b4112401f8436)) (q (w 0x6840d6422582d2 0x84c0bc82e4861f 0x12c002433783d6 0xbcc14582fe8097) (w 0x5c40ef434185de 0xd1e08981288687 0x7021a4c2bd05e5 0x4c40aa434b8342)))))) (q (q (q (q (q (w 0x6ac0b881388263 0x1c02883e58352 0x77e0af81de800f 0xff617682bd0479) (w 0xc6a149c1210525 0x7d218dc1eb03ca 0x7140d441f583a6 0x9a415243ff8342)) (q (w 0x6460c882148803 0x7020cac1950425 0xe32201c0570276 0x13c094440585a6) (w 0x4b41378220809f 0x30e0618212880f 0x30c0bc81750465 0x5d619e82868187))) (q (q (w 0xe72204c2030375 0x8a20e5c1cb00d2 0xb2a1cec2730142 0x28c1fb440b84b6) (w 0x5660198158881b 0x103e0ec81e30421 0x3da208c21d058d 0xa2c1764413813a)) (q (w 0x6840e3839485db 0x72e0d081ca872b 0x6aa20ac1c50379 0xf820b8c1a902e2) (w 0x4441c642f785ee 0x6ec01381bc871b 0x6f60d081c5004f 0xe321f0c0710381)))) (q (q (q (w 0x7a41d0438d85a6 0x51e0a381c0882f 0x9a13bc0c104ed 0x97c1674419834a) (w 0x10760a681ba8837 0xc8602981c70641 0xa1a05bc0af016d 0x2bc083441f8196)) (q (w 0x5400c80808843 0x2060d3822a8033 0xaa0d3c3930201 0x90a015c1490082) (w 0x32c05340418516 0xdfa053c233046e 0x3fa11bc24d04aa 0x10221c9c05f0726))) (q (q (w 0x15404d41a5834a 0x1d603a83a48137 0xaa158c2b10365 0x5ac0a9402b806e) (w 0x99417a82ca82d7 0xb4c0f482e48813 0x109610483da8847 0x109e11f81810295)) (q (w 0xf52214c2f50815 0x5cc13b442b84ca 0x9de0d0841482e7 0xaa0cbc249032d) (w 0x91c13d402b80e2 0x35e12880d6848f 0x1a0efc15d03bd 0x16c0da40078346))))) (q (q (q (q (w 0xb2a02dc13f033e 0x89c09c427b84ca 0x4fc119401b8036 0xcc40f942278436) (w 0x9ac11042338632 0x402096c2b5025a 0xdea071c06101c6 0xbca135c25504a6)) (q (w 0xe441734415852e 0x7b40f783a28723 0x7be0c383a283db 0xb3a216c389020d) (w 0x4c059442f84c6 0x52412040138172 0x31c14240b18162 0x15602a81ac8167))) (q (q (w 0x8fa010c0210295 0x5241f0414b84ae 0x6f40d0841c8293 0xa1609d8242835b) (w 0xf2a1f0c05f034d 0xf2a080c1010572 0x4fc15cc05f059a 0x10c60448128859b)) (q (w 0x18e0a180630431 0x25604a83110639 0x5320a1c05301e1 0x4fc12342198052) (w 0x8e011814c848f 0xa060f5828105c9 0xb7a188c0cb0615 0x62216ac2d503a6)))) (q (q (q (w 0x10ce108821303b2 0x54a05ec0bd0625 0xf6a0bbc17702f6 0x2f4054431380e6) (w 0x10d6089831e817b 0xe8a21bc0a30205 0x78c1d1443983b2 0x6460ed81908877)) (q (w 0x8d2031c0a500c5 0x8ca11ac0c9019a 0x444173443d85aa 0x11061188102887f) (w 0x110e12b828b07f1 0x52a222c0610369 0x63a0a5c21d0516 0x43c18f406180c2))) (q (q (w 0x3ce1f480f2831f 0x3ca1f4c11f0209 0x7405340f384d2 0x29e043834c803b) (w 0xd32090c1210829 0x37405f408d811a 0x2741df441581b6 0x46c08a80be888f)) (q (w 0x18406480a8822b 0x1bc004406181c6 0x54a064c06b0153 0x9fc17340e382ca) (w 0x59613f82a08237 0x90612f84270481 0x2e213dc2fb04f5 0x60405f80dd0042))))))) (q (q (q (q (q (q (w 0xe2419280d10536 0x3ac161810904be 0xa3c11f4021820e 0x99417d82d081a3) (w 0x9961e483c281d7 0xe8a0b2c32f02c9 0x5e4150426d84da 0x21c1c74179854a)) (q (w 0xa3e14982a8810f 0x82121c2790485 0x2bc1204293815e 0x42417583888483) (w 0x2214dc0af0842 0x97c14d42a987ce 0x906037824085a3 0x652121c13b0485))) (q (q (w 0xa5c11f41958116 0x90a14bc0bf0782 0x4641cc42438146 0x4b6128812c8233) (w 0x1820d6c1c50359 0x92c11340038006 0x3ce12780f280c3 0xc2a085c2c10215)) (q (w 0x9d414b422781aa 0x9341b94251882a 0x2bc1688020852f 0x45404c80b68043) (w 0x266037806b0012 0x4740ce812d0655 0xa1415c40b78366 0x10dc02f839104f2)))) (q (q (q (w 0x90c158411d80be 0x7a402f82ad034e 0x4d609a8160825b 0xb2a0b1c16302a9) (w 0x112010c25f0042 0x5609c8017002a 0x41200bc19d0365 0x7dc1764045881a)) (q (w 0x69e0ce83828273 0x4fc15a801d036d 0x4f405b401d8706 0xc640658174816f) (w 0x4ca030c06107ee 0x4ce0ab8153001a 0xc34180819f0889 0x54c0ab800d006a))) (q (q (w 0xd7a006c13f00c6 0xc4098403584a6 0x3e00781548263 0x3ee1ef80fb0471) (w 0xae41f682e307bd 0xc40aa415380be 0x8cc1988301025e 0x6dc0ce817d03e6)) (q (w 0x17c03183cb07be 0x6da031c05b027e 0x44408e40b7816e 0x3641838322823b) (w 0x8ec0c0829881b3 0xafc08581c1019e 0x6ea067c2ef05e2 0xfe2085c1a10386))))) (q (q (q (q (w 0x100c0ab412f851a 0x51411e415580f2 0x2c03b4175852a 0xa40a5400b80f2) (w 0x7640ad40298886 0x4c06e811480ef 0x38e0b480e28027 0x6da08ac1110721)) (q (w 0x5bc10b419d827a 0x6ee0ee821682df 0x83a0fbc3290669 0x8f210bc19303c6) (w 0xaf416c82db04a2 0xbe4176828b04ba 0x86c11a804e8467 0x5c400d81aa809f))) (q (q (w 0x76c10a401b81ee 0x4ba0c5c18b0357 0x79c0db412f828a 0x5160a283e2846b) (w 0x1e211cc1d90421 0x4d202ec02f00ba 0x1b40044205840a 0x69420c814c8477)) (q (w 0xc40178302829b 0x4be12b812e8063 0x6f413b804d0011 0x69609b830e809b) (w 0x71416b804d07fd 0x1c40a3404d8342 0x14602880f480e3 0x51e0cb841f00cd)))) (q (q (q (w 0x84410981d903dd 0x31418241bd870e 0x59c0b540b38166 0xe6a071c0e3076a) (w 0xc4a066c385019a 0x4f411a416b83fe 0xbe416c8138827b 0x9e0fe80268273)) (q (w 0x5be0ff816f07dd 0xb7a0ddc1f90375 0x2cc1d1826d03b6 0x8bc169839f078a) (w 0xebc08882af018a 0x7a059c3610112 0x6240d5401f8492 0x10cc0f381e302b6))) (q (q (w 0x3360f480cc818b 0x55a0c4c3110689 0xcfc18c803102c6 0x6c20abc287067a) (w 0x354218414f829e 0x6ae1e980fe82c7 0x1161c2810d0089 0xb7a0d8c1870425)) (q (w 0x59e0ed820f02ce 0x8a01fc0c1007d 0x5a41de40238306 0x87412b839c8183) (w 0xfd404080f682d3 0x6e412080208103 0x414010c2c3064a 0xb3c057829b05d6)))))) (q (q (q (q (q (w 0x42207bc25f0596 0xb3c05781050042 0x73417e402184be 0x97c07b82cf0596) (w 0xaa400880f081ef 0x97c010806b0132 0x3dc1d6842d0712 0x461ac825f015e)) (q (w 0x4e01080130191 0xa4a010c40b0021 0x8417a825b0026 0xf541ac80af0022) (w 0x142008c01104b6 0x78c00b401381d2 0x861348264802f 0x314185810f02c5))) (q (q (w 0xd8c00880518112 0xd42035c3670852 0xd7204cc25f07b2 0xd6a062c41b039a) (w 0x10a41b381c5025a 0x31404c841b0022 0x82c17e401184be 0x4412f82cb018a)) (q (w 0x1ac0e2835a8023 0x106c04c801105c2 0x9f41364011818a 0x26605e83b080d7) (w 0xa8a020c0a30081 0x82414740c5865e 0x3de0f381b08193 0x4260af82030299)))) (q (q (q (w 0x54a062c27f0189 0xb1a096c13f049a 0x9c20a6c2db01ce 0xb5419d83090262) (w 0x38c1f58307063e 0xa0c0818231014a 0x9341c28059073e 0x38e18d81bc814b)) (q (w 0x8b2098c0530825 0x11a050c2730142 0x79411c403f807e 0x54e141839e808f) (w 0xd1a0afc1fd0465 0x11c0ad830b065e 0x11e169808b0322 0x8fc09d80a30201))) (q (q (w 0x102080c05f047a 0xae408180418276 0x17c0808349021a 0x5f41e741638516) (w 0x60e15982e9087e 0xe9203ac0e500e9 0x3c2037c06f01ca 0x1bc078c0e50752)) (q (w 0x9bc060801e80df 0x6b600881ac803f 0x1aa0d8c0110681 0x9240a3406b84fe) (w 0x6e6104834a828f 0x9840dec09d0455 0x36619780d8838b 0x3fc08180cb0305))))) (q (q (q (q (w 0x3fe1698111087e 0xe8a0c1c2610555 0x76c0f5820d018a 0x96411440c585a6) (w 0x7740b041e5843a 0x50c162801a83bb 0x50e08681b08037 0x96410e809f07a1)) (q (w 0x2f606580bc813f 0x2200dc01b07b1 0x14c00d41a38346 0x2ee06e80ba8037) (w 0x6ca00dc1d10035 0x2206ec1b502f6 0xe601c803d074e 0x3420a9c11302a5))) (q (q (w 0x8b2068c25d0156 0x10720d8c261013a 0x51a0d9c1fd004e 0x19e0cb80670312) (w 0x42c17881810365 0x51e0fe81a10386 0xea40d4817103b9 0x6ec0cc816082e3)) (q (w 0xbfa0b0c1c302de 0x1cc067416f8592 0x1ce0b78209023e 0xbca067c22702b5) (w 0xaf40648119054e 0x8240de81b10142 0x3740f940a184c2 0x2ee04b80ba8193)))) (q (q (q (w 0x37606882bd0241 0x97406d80ab0171 0xc5400183028173 0xff420a82748007) (w 0xa2c10083d707f6 0x36e17c813904ba 0x5f414481f703e9 0xa7c06980488233)) (q (w 0x53405f40498542 0x47e07382dc81a7 0x4ec0a883bb0695 0xdc01d80088243) (w 0xee1ca8350806f 0x10c401880d50639 0xc9c099403180b2 0xe5c0c7826902f6))) (q (q (w 0xbc413c818b053e 0x5541ac8031021a 0x64c1db81d303c2 0x6840d782e10772) (w 0xec044823702de 0xc6039835d06c6 0x166187812b078d 0xfcc19081090685)) (q (w 0x282039c351038e 0x940e040a1826e 0x98405a40258432 0x4840334109813a) (w 0x30c1d181d9042a 0x62c170804f0436 0x3a033c24d0112 0x1ec0aa804b0242)))))))) (q (q (q (q (q (q (q (w 0x6e2007c1a100f2 0x42410c80250476 0xd341af80df0142 0xfc0c140258342) (w 0xd7c0d2819b0086 0xea420a81df069a 0x94148807107ae 0x3c016803300ce)) (q (w 0xa740d0824d00ba 0xc41b0808906b2 0x52012c35d00e6 0x2409b834f0122) (w 0x4ac0ac802100da 0x70c0d481d707ba 0xea41b182370342 0x42c0ae802302fe))) (q (q (w 0x10940e181b3004e 0x5601d81a10062 0x8609d83a900b1 0xa9414f80d50231) (w 0x2241dc83b70326 0x4ac02a80088047 0xe5c0e0817700da 0x75c0e9816d0042)) (q (w 0x6bc1dc83b70046 0x6840a4822f05c2 0xec1ae8089002a 0x5140b8402186c6) (w 0x8e0d081c3004e 0x104407480b10011 0x5d4115813505b2 0x9ac04f809d043a)))) (q (q (q (w 0x540118021048a 0x50c07e40158342 0x28c07a80e10582 0x174007802d016a) (w 0x6840a480890752 0x2fc04b803b082a 0x97406e828b07ae 0xd740128359002a)) (q (w 0x5a405580d2801f 0xd4010c14b043a 0x540d0800f004a 0x8e03a80f0801f) (w 0x2140a3400f801e 0x57c17c8161084a 0x3e1048015001e 0xf3a00ac04701b1))) (q (q (w 0x81c1024025818e 0xb60e480ea804f 0x82402681df0359 0xce0f383a28063) (w 0x18201dc1db0871 0xb9201fc1e303ce 0xd7a021c27d03d6 0x76410b404b84d2)) (q (w 0x1560b58358809b 0xd9a02cc1490011 0xed2007c35b001e 0xe14157806b018a) (w 0x76c03b4067873e 0xd8406d836280d7 0x47c05f406d86ce 0x4bc06881c5026a))))) (q (q (q (q (w 0x55a038c21d02d2 0x43c07d805b002e 0x4f4126813f0572 0x68c010405b80be) (w 0x162010c029013e 0x9e0d08137004e 0x10c2014c13106a1 0x561698111002a)) (q (w 0x9e0de8013004d 0xb4c14080150051 0x2cc014401586ba 0x1c41ba4059802a) (w 0xd6c00a805906e6 0x9640134015801e 0x2741c68361043a 0x56007801506b6))) (q (q (w 0x984096811d06e5 0xcaa013c41706ea 0x1e4005802f0006 0x16c044818b01ee) (w 0x9c00bc05f002e 0xdca017c029002a 0xdd4010829700c6 0xa4013802f06ee)) (q (w 0x14400a4021802a 0x561ae80210052 0x29402b83db06b5 0x8608883a103c2) (w 0xd6c1b0802b014d 0x3f407080f50752 0xf3c01280cb075e 0x5f4088809d0042)))) (q (q (q (w 0x3c1d082d3087e 0x2f2010c029002a 0x10fc0d581030282 0x17c169812d0222) (w 0x9e1268062804b 0x84012820b00da 0xd82010c0150052 0x7c416a826703ca)) (q (w 0x46c185827d0672 0x4441d0843f080a 0x82c007809d05a6 0x4c01b80488057) (w 0x404133817304f2 0x24410e825903ca 0x21c12a834d06c2 0x9404e802700be))) (q (q (w 0x84105802b053a 0x4e1b28029002a 0xc5c1d9824d0039 0x3dc066806b03b2) (w 0x7a421181670422 0x2b41d4401585a6 0x7a41db8014803b 0x111c0098358802b)) (q (w 0x202010c42f0027 0x4c010809d04c6 0x1a400c83e48027 0x68402983f3038e) (w 0xd6c1a880198026 0x44c07184348043 0xcdc02380d90252 0x8404482d30316)))))) (q (q (q (q (q (w 0x444033402186ba 0x4c14e835306ae 0x2ca00cc0210032 0x8400c8359071a) (w 0x8c1ae835b06ca 0x10c089803a8033 0x93c1698067079a 0x641b8836d06d6)) (q (w 0x10ac00cc0130042 0xeac00e81068043 0x86010835a803b 0x8417e818506b5) (w 0x105c00cc01905c2 0x14c1d583588043 0x52014c02106a2 0xa401080190112))) (q (q (w 0x4c1af401586ca 0xa402283608053 0x440f4835901ca 0x5601080150032) (w 0x4540d5844101fd 0xd7200cc05f0222 0x39400e4015802a 0x20c01e8064803b)) (q (w 0x73c047802180fe 0xd54015c053002a 0x9ec00a402f8026 0xd440e5835a806f) (w 0x3e41f8403d802a 0x75402b82bb037e 0x54c00f83a3014a 0xe140be81e10436)))) (q (q (q (w 0xa408882d3073e 0x7e00a803d0386 0x7c07f805707b5 0x44400a838503c2) (w 0x5200fc02904a6 0x7e1ad801f00aa 0xb600a802d06ca 0xb400f803706e1)) (q (w 0x14c010401f86c6 0xd42010c08f039e 0x6400f402b8056 0x66015806f06b2) (w 0x26c00e80070151 0x1e0728015039a 0xb5200ec38d06f1 0xc2c19c81f10096))) (q (q (w 0xe141cf827f04fa 0x6400a820b0222 0xd6c01183590026 0xadc0008098802b) (w 0x3041128221012a 0xe7c1c2827f03da 0x54134824f076a 0x44400c838d05a6)) (q (w 0x4012802e8003 0xa92000c359002a 0x7b41c28123029e 0x7ec1118225056a) (w 0x5413482d302ca 0xefa00fc019049e 0x9a41da801f0126 0x600080190052))))) (q (q (q (q (w 0xdf41b480110039 0x7600980010032 0x5600a82470031 0xd82000c00106c9) (w 0x740008011002a 0x540038000802b 0x1e00780018026 0x10ec108400f86ca)) (q (w 0x13c06181910872 0x5604582490436 0x64c030803f034d 0x101c00a800d030e) (w 0x3600082490436 0x341ae802106a1 0xd72006c029001e 0x341ac40158042))) (q (q (w 0x4028805a801b 0x341ac8001004e 0x3b2006c365001e 0x261d48009065a) (w 0x32007c00106cd 0x2b41f4400d80de 0x26072809b0012 0x5e0008051002d)) (q (w 0x1940ca808d00f9 0x39c1eb809b03c2 0x14c05c80bb017e 0x67200cc28b04ba) (w 0x35406780570066 0x23420081db00fa 0x35c0c9804d01e6 0xd7c01c801906c6)))) (q (q (q (w 0x1c0068361006a 0x54009800f00a6 0x1040db401586a2 0x9740b181e107c2) (w 0xb54064401980be 0xc05b819f0666 0x1741c5800b000a 0xe000826900be)) (q (w 0x5e41c9818d0879 0x40938125054a 0xd7c03682690006 0x64135801706ba) (w 0x1c007800d06c2 0xd640098001002a 0x241c0400386ca 0x160098001043e))) (q (q (w 0x3c08b809701dd 0x3400280af020a 0x6c001c00301ca 0x43c01d400586a2) (w 0xc2003c2cd0772 0x4f4030400b8416 0x2c1b7805f081e 0xdfc10d824b080e)) (q (w 0x4044801106f6 0x2c00740018026 0x1a005c35b0006 0xd84002805f027a) (w 0x400580030022 0xc0078409000a 0xbdc1ae400186b2 0x6001800f0002))))))) (w 0x4410f8009001d 0x980010006 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2715289 : (runProg 5 (evenMask 217) (s2715289,get4 s2715289 0) p2715289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h20 h28 h30 h32 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u90 := (R (R (R Z3944 u14 14) u26 26) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715289 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u79 Z2418 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z615 u92 92),Z2823,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3319,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1996 101),Z4153,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z2562 u58 58) u178 178),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z927 90),(R (R Z2881 u64 64) u184 184),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u79 Z1599 79),Z3525,(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u121 (R u106 Z2093 106) 121)⟩,⟨⟨(R u79 Z331 79),(R Z2644 u123 123),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u85 Z1112 85),(R u121 Z2941 121),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u36 Z1774 36),Z3822,(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R Z2222 u123 123)⟩,⟨⟨Z528,(R u84 Z2686 84),Z528,Z528⟩,⟨Z1235,Z3211,Z1235,Z1235⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3954 u14 14) u78 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,Z2382⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z2427 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z796 32),(R Z2832 u53 53),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R (R Z1392 u92 92) u123 123),Z3325,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2019⟩,⟨⟨(R u65 Z130 65),(R Z2589 u122 122),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z2907,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3663,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨Z405,Z2649,Z405,Z405⟩,⟨(R u21 Z1140 21),Z3052,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1811,Z3866,Z1811,Z1811⟩,Z2255⟩,⟨⟨(R u79 Z545 79),(R u62 Z2764 62),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u37 Z1910 37),Z4057,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2388⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z812 79),Z2840,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u32 Z1560 32),Z3491,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2026⟩,⟨⟨(R u36 Z156 36),Z2613,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z972 84),(R u57 Z2924 57),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u36 Z1728 36),Z3752,(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R u36 Z2659 36),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u85 Z1170 85),(R (R Z3103 u92 92) u123 123),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u36 Z1825 36),(R (R Z3918 u14 14) u78 78),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u106 Z2265 106)⟩,⟨⟨(R u79 Z556 79),(R (R Z2776 u22 22) u53 53),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R Z3262 u123 123),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1936 101),Z4130,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2404 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2486,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z921 84),(R Z2855 u117 117),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u79 Z1595 79),Z3517,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2045⟩,⟨⟨(R u84 Z175 84),(R (R Z2619 u59 59) u179 179),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u57 Z2928 57),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R Z1761 u97 97) u100 100),Z3757,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2205⟩,⟨⟨Z515,(R u84 Z2677 84),Z515,Z515⟩,⟨(R (R Z1205 u20 20) u22 22),(R u121 Z3143 121),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z3945 u14 14) u78 78),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩,(R u62 Z2332 62)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2806,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1355,Z3298,Z1355,Z1355⟩,⟨(R u37 Z1961 37),Z4141,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u79 Z2412 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z617 u92 92),Z2824,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3321,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,(R u101 Z1997 101)⟩,⟨⟨(R u65 Z127 65),(R (R Z2563 u58 58) u178 178),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z2884 u64 64) u184 184),Z936,Z936⟩,⟨(R u32 (R u30 Z1608 30) 32),Z3545,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u79 Z335 79),(R Z2645 u123 123),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u21 Z1130 21),(R u121 Z2943 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1785,Z3823,Z1785,Z1785⟩,(R u106 Z2250 106)⟩,⟨⟨Z532,(R u84 Z2688 84),Z532,Z532⟩,⟨(R u57 Z1251 57),Z3231,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u37 Z1906 37),(R (R Z3957 u14 14) u78 78),(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2383⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2435,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z797 32),Z2837,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R Z1393 u123 123),Z3328,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u36 Z2022 36)⟩,⟨⟨Z139,(R Z2591 u122 122),Z139,Z139⟩,⟨(R u84 Z969 84),Z2908,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,Z3665,Z1712,Z1712⟩,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨(R u1 Z408 1),(R u36 Z2650 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1142 21),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3868,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2256⟩,⟨⟨(R u79 Z550 79),Z2765,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u121 Z1274 121),Z3246,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u37 Z1911 37),Z4124,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2390⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z2841,Z883,Z883⟩,⟨(R u32 Z1562 32),Z3500,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u36 Z2028 36)⟩,⟨⟨(R u36 Z159 36),(R (R Z2615 u59 59) u179 179),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R u84 Z1037 84) u92 92),(R u57 Z2925 57),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1737 u33 33) u42 42),Z3753,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R u36 Z2661 36),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1182,(R u62 (R u57 Z3106 57) 62),Z1182,Z1182⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3924,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩,(R u37 Z2278 37)⟩,⟨⟨(R u79 Z557 79),Z2792,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z3263 u123 123),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u101 Z1941 101),Z4134,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2406 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z2490 57),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z2856 u117 117),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u79 Z1596 79),Z3519,(R u79 Z1596 79),(R u79 Z1596 79)⟩,Z2047⟩,⟨⟨(R u84 Z179 84),Z2639,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1765,Z3810,Z1765,Z1765⟩,(R Z2217 u123 123)⟩,⟨⟨Z516,Z2678,Z516,Z516⟩,⟨(R u84 Z1215 84),(R u121 Z3144 121),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3951 u14 14) u78 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,(R u62 Z2343 62)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2811,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1358,Z3307,Z1358,Z1358⟩,⟨(R u37 Z1969 37),Z4144,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2413⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u79 Z2421 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z756 79),(R Z2829 u53 53),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R Z1389 u92 92) u123 123),Z3322,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2011⟩,⟨⟨(R u65 Z128 65),(R (R Z2567 u58 58) u178 178),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z956,(R (R Z2885 u64 64) u184 184),Z956,Z956⟩,⟨(R u32 (R u30 Z1609 30) 32),Z3613,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R u121 Z2102 121)⟩,⟨⟨Z401,Z2647,Z401,Z401⟩,⟨(R u21 Z1131 21),(R u121 Z2944 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1808,Z3825,Z1808,Z1808⟩,(R u106 Z2252 106)⟩,⟨⟨(R u79 Z539 79),(R u84 Z2691 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u37 Z1907 37),(R (R Z3958 u14 14) u78 78),(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2437,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z808 79),Z2838,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1553,Z3352,Z1553,Z1553⟩,(R u36 Z2023 36)⟩,⟨⟨Z141,(R Z2593 u122 122),Z141,Z141⟩,⟨(R u84 Z970 84),Z2910,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u36 Z1724 36),Z3668,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u65 Z434 65),(R u36 Z2655 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1144 21),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z3896 u14 14) u78 78),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u106 Z2261 106)⟩,⟨⟨(R u79 Z551 79),(R u62 Z2767 62),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u121 Z1277 121),(R Z3258 u123 123),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u37 Z1913 37),Z4125,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2394⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),Z2849,(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u79 Z1591 79),Z3501,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u36 Z2029 36)⟩,⟨⟨(R Z162 u20 20),(R (R Z2616 u59 59) u179 179),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1038 84),(R u57 Z2926 57),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u106 Z1755 106),Z3754,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R u36 Z2664 36),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u32 Z1191 32),(R u62 (R u57 Z3111 57) 62),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),Z3932,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩,(R u37 Z2287 37)⟩,⟨⟨Z558,Z2795,Z558,Z558⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z3295,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u37 Z1959 37),Z4137,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2408 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u121 Z2516 121),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 (R u84 Z924 84) 90),Z2859,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1597,Z3521,Z1597,Z1597⟩,(R u57 Z2076 57)⟩,⟨⟨(R u84 Z181 84),(R Z2641 u123 123),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u29 29) u53 53),(R u121 Z2939 121),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u29 29) u53 53),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u29 29) u53 53)⟩,⟨(R u36 Z1770 36),Z3820,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2219 u123 123)⟩,⟨⟨Z520,(R u84 Z2680 84),Z520,Z520⟩,⟨(R u84 Z1221 84),(R u121 Z3150 121),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u101 Z1889 101),(R (R Z3952 u14 14) u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u106 Z2356 106)⟩,⟨⟨(R Z612 u92 92),Z2814,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z3314 u96 96) u126 126),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1972 37),Z4145,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u79 Z2426 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z794 32),(R Z2830 u53 53),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3323,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u36 Z2016 36)⟩,⟨⟨(R u65 Z129 65),Z2583,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z2887,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z3639,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u106 Z2158 106)⟩,⟨⟨Z402,Z2648,Z402,Z402⟩,⟨(R u21 Z1133 21),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1809,Z3854,Z1809,Z1809⟩,(R u106 Z2253 106)⟩,⟨⟨(R u79 Z543 79),Z2753,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u37 Z1908 37),(R (R Z3960 u14 14) u78 78),(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2387⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z810 79),Z2839,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u32 Z1558 32),Z3417,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2025⟩,⟨⟨(R u36 Z150 36),Z2594,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u84 Z971 84),(R u57 Z2923 57),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u36 Z1725 36),Z3670,(R u36 Z1725 36),(R u36 Z1725 36)⟩,Z2170⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z2658,(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨(R u85 Z1168 85),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u36 Z1819 36),Z3910,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u106 Z2262 106)⟩,⟨⟨(R u79 Z555 79),(R u62 Z2770 62),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z3260 u123 123),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1933 101),Z4129,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2484,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u84 Z920 84) 90),Z2850,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1592,Z3506,Z1592,Z1592⟩,(R u36 Z2030 36)⟩,⟨⟨(R u84 Z173 84),(R (R Z2618 u59 59) u179 179),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1039 84) u92 92),(R u57 Z2927 57),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u106 Z1758 106),Z3756,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z512,Z2674,Z512,Z512⟩,⟨(R u32 Z1202 32),(R u57 Z3117 57),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),Z3936,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩,Z2329⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z2803 u117 117) u126 126),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z3296,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨(R u37 Z1960 37),Z4140,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2411⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z925 84),(R (R Z2880 u64 64) u184 184),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u79 Z1598 79),Z3524,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u57 Z2080 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z2642 u123 123),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2940 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u36 Z1773 36),Z3821,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2221 u123 123)⟩,⟨⟨Z522,(R u84 Z2682 84),Z522,Z522⟩,⟨(R u84 Z1227 84),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u101 Z1895 101),(R (R Z3953 u14 14) u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2379 u78 78) u126 126)⟩,⟨⟨(R Z614 u92 92),Z2815,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z3316 u96 96) u126 126),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1985 101),Z4150,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u79 Z2415 79)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2715289 ok2715289)
