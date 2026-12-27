import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953575611) (lf 1925227) (lf 17046683683)) (node (lf 46732801155093) (lf 13826056386) (lf 1728691) (lf 876630)) (node (lf 15503581351) (lf 663569) (lf 141304224751809) (lf 15503581351)) (node (lf 106114751766673) (lf 1827035) (lf 3318163) (lf 106114751766673))) (node (node (lf 11074117765) (lf 35738356260913) (lf 68726792429613) (lf 12080144436)) (node (lf 1794203) (lf 1679555) (lf 8389615707) (lf 16643981419)) (node (lf 1433773) (lf 50583239802900) (lf 3326223) (lf 1433773)) (node (lf 32988906012692) (lf 1859683) (lf 9664380944) (lf 32988906012692))) (node (node (lf 92918464454789) (lf 1597507) (lf 110621361574202983892762670) (lf 126456722931776)) (node (lf 417827) (lf 14027432133) (lf 68727664771132) (lf 417827)) (node (lf 15906250925) (lf 6376104027) (lf 3260711) (lf 15906250925)) (node (lf 16845889723) (lf 1062977070778040484) (lf 704536) (lf 16845889723))) (node (node (lf 13892968591) (lf 55531042021381) (lf 1007715) (lf 16643981379)) (node (lf 125906229469349) (lf 7449731143) (lf 69826371108926) (lf 125906229469349)) (node (lf 16040468655) (lf 16980353243) (lf 3227973) (lf 16040468655)) (node (lf 106115557138605) (lf 7047274597) (lf 1597603) (lf 106115557138605)))) (node (node (node (lf 1089541) (lf 1581247) (lf 1007723) (lf 1376323)) (node (lf 14295408773) (lf 5436383241) (lf 2040055) (lf 17046683734)) (node (lf 1044931881915957412) (lf 1728595) (lf 3162371) (lf 1044931881915957412)) (node (lf 3557187603) (lf 17114587355) (lf 3285391) (lf 3557187603))) (node (node (lf 13221798021) (lf 35738289143856) (lf 1135037413930598572) (lf 125356405981236)) (node (lf 120958896783500) (lf 1925327) (lf 17114833147) (lf 17046683755)) (node (lf 1925295) (lf 990910679573217428) (lf 3195163) (lf 1925295)) (node (lf 103366241173652) (lf 8634112179769926238370) (lf 15771762704) (lf 103366241173652))) (node (node (lf 9731940485) (lf 811075) (lf 1144045712696983758) (lf 138551351017536)) (node (lf 1466531) (lf 14832738501) (lf 141304224653501) (lf 1466531)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 3195179) (lf 15906349229)) (node (lf 68723839311931) (lf 1892455) (lf 1925144) (lf 68723839311931))) (node (node (lf 936828446616682632) (lf 125908377182341) (lf 811059) (lf 17046683715)) (node (lf 125905692565637) (lf 4058707078566841466894) (lf 9445881521099734106302) (lf 125905692565637)) (node (lf 8781505959783715618958) (lf 16980353229) (lf 3195211) (lf 8781505959783715618958)) (node (lf 139101174472877) (lf 860263) (lf 1335382) (lf 139101174472877)))) (node (node (node (lf 2483200005) (lf 17114341567) (lf 2056427) (lf 15302197348)) (node (lf 18143619751945) (lf 57179973910536) (lf 2039929) (lf 136354743648356)) (node (lf 1044931881915941000) (lf 6107619411) (lf 3252619) (lf 1044931881915941000)) (node (lf 12550840499) (lf 17248805073) (lf 3219847) (lf 12550840499))) (node (node (lf 4765048839) (lf 106115691421873) (lf 8523735143) (lf 136351522422836)) (node (lf 1826971) (lf 1679437) (lf 17114816699) (lf 139654889193596)) (node (lf 3288703013) (lf 52232641470535) (lf 3211553) (lf 3288703013)) (node (lf 1564851) (lf 486445941139456068) (lf 286744) (lf 1564851))) (node (node (lf 13758505101) (lf 1859779) (lf 7449976881) (lf 704579)) (node (lf 55528894341157) (lf 14832738445) (lf 1139548160517701820) (lf 55528894341157)) (node (lf 4228259887) (lf 12839492372788973043788) (lf 3326251) (lf 4228259887)) (node (lf 68723839311917) (lf 495453140528185382) (lf 1376291) (lf 68723839311917))) (node (node (lf 1812111379) (lf 5839118407) (lf 2023651) (lf 126458065109076)) (node (lf 1368103) (lf 14027448463) (lf 9408965512754617893054) (lf 1368103)) (node (lf 4362477613) (lf 16980353237) (lf 3342667) (lf 4362477613)) (node (lf 16980091061) (lf 8121032805) (lf 15436374118) (lf 16980091061)))) (node (node (node (lf 10000343173) (lf 17114325167) (lf 7315693613) (lf 16644374648)) (node (lf 17593863929864) (lf 745539) (lf 136905708339416) (lf 15772467302)) (node (lf 483375) (lf 1744981) (lf 3350935) (lf 483375)) (node (lf 33538661834773) (lf 122060556402896) (lf 98965710602256) (lf 33538661834773))) (node (node (lf 1677795335) (lf 140750441922748) (lf 8523735087) (lf 13087801408)) (node (lf 158333969637392) (lf 6241755205) (lf 68727732019261) (lf 158333969637392)) (node (lf 7315234853) (lf 6308945990) (lf 3195173) (lf 7315234853)) (node (lf 4228358203) (lf 130307766132933) (lf 12885426200) (lf 4228358203))) (node (node (lf 1216014781417381894) (lf 6778691653) (lf 60480388137040) (lf 15435874371)) (node (lf 99517413531813) (lf 5436465223) (lf 69826438225983) (lf 99517413531813)) (node (lf 7449600047) (lf 14832853205) (lf 3277119) (lf 7449600047)) (node (lf 139101174472891) (lf 9076843046387410583718) (lf 12885426211) (lf 139101174472891))) (node (node (lf 46730922074131) (lf 6912794631) (lf 2056403) (lf 138552693194836)) (node (lf 1324114368157466630) (lf 16040714383) (lf 17249067257) (lf 1324114368157466630)) (node (lf 97318524493969) (lf 69825364418639) (lf 3293533) (lf 97318524493969)) (node (lf 69823350956091) (lf 136904835915945) (lf 16643981347) (lf 69823350956091))))) (node (node (node (node (lf 1335429) (lf 12953575611) (lf 893035) (lf 17046986878)) (node (lf 46732801122309) (lf 5436399685) (lf 1126035161941164210) (lf 1925206)) (node (lf 128104447402149) (lf 14027448465) (lf 17249050817) (lf 128104447402149)) (node (lf 106114751733905) (lf 17114587343) (lf 3342687) (lf 106114751733905))) (node (node (lf 13221601413) (lf 35738356260897) (lf 139104127590605) (lf 13087703092)) (node (lf 103364428988556) (lf 1925325) (lf 8389615675) (lf 16644923512)) (node (lf 1417379) (lf 46734747664404) (lf 3178773) (lf 1417379)) (node (lf 29140413874196) (lf 6913040483) (lf 125353990062096) (lf 29140413874196))) (node (node (lf 9664798852) (lf 565315) (lf 140203773452495) (lf 12885778496)) (node (lf 811043) (lf 14832771277) (lf 68726725247036) (lf 811043)) (node (lf 12684992677) (lf 6376087635) (lf 3309863) (lf 12684992677)) (node (lf 9224227824150620029082) (lf 1044961022799544484) (lf 15301640216) (lf 9224227824150620029082))) (node (node (lf 2951695242168969035784) (lf 97926681115943859833552900) (lf 1007699) (lf 16644595832)) (node (lf 125905424130181) (lf 5302181903) (lf 141304358985919) (lf 125905424130181)) (node (lf 16040452263) (lf 14832804045) (lf 3293509) (lf 16040452263)) (node (lf 12953559221) (lf 66527500755045) (lf 14227767331) (lf 12953559221)))) (node (node (node (lf 1409359877) (lf 17114341567) (lf 1941739) (lf 1597608)) (node (lf 14295670933) (lf 57179973926980) (lf 17114783975) (lf 126459138850916)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 3187075) (lf 8560081976655523119240)) (node (lf 3959840787) (lf 17114587343) (lf 3342703) (lf 3959840787))) (node (node (lf 7231862348606289805445) (lf 35738289143840) (lf 1067481769849749676) (lf 126455917625396)) (node (lf 120958896734348) (lf 1794243) (lf 16980599003) (lf 17047576702)) (node (lf 1532067) (lf 972894631594852500) (lf 3244315) (lf 1532067)) (node (lf 99517749035156) (lf 1876069) (lf 136349106503696) (lf 99517749035156))) (node (node (lf 95117487743109) (lf 1614019) (lf 1076488969238724782) (lf 139650862661696)) (node (lf 1859747) (lf 15906480325) (lf 1153060609606910172) (lf 1859747)) (node (lf 15906218125) (lf 1810525) (lf 3244331) (lf 15906218125)) (node (lf 68723570860085) (lf 495453140528414790) (lf 16643981336) (lf 68723570860085))) (node (node (lf 936845489248256140) (lf 954875284410613892) (lf 679987) (lf 17047249022)) (node (lf 125906229436549) (lf 14027448519) (lf 9445881521099733975230) (lf 125906229436549)) (node (lf 1450033) (lf 1810637) (lf 3244363) (lf 1450033)) (node (lf 16980123837) (lf 8121032807) (lf 15301640227) (lf 16980123837)))) (node (node (node (lf 4630683653) (lf 1564859) (lf 1941613) (lf 15436415078)) (node (lf 2147688468) (lf 647245) (lf 1153058410315186392) (lf 138553766936676)) (node (lf 385069) (lf 5839151123) (lf 3260675) (lf 385069)) (node (lf 1532083) (lf 14832836817) (lf 9663963152) (lf 1532083))) (node (node (lf 315272865576452103) (lf 141300197744817) (lf 7449927759) (lf 138550545711156)) (node (lf 122058542629006) (lf 5436448837) (lf 9372081034554964132026) (lf 122058542629006)) (node (lf 4094042157) (lf 51682885648454) (lf 3244321) (lf 4094042157)) (node (lf 1466535) (lf 486445941139456036) (lf 1335320) (lf 1466535))) (node (node (lf 11610988677) (lf 1613893) (lf 7449747505) (lf 1597526)) (node (lf 55528894275589) (lf 15906480269) (lf 1153060608667254972) (lf 55528894275589)) (node (lf 7449485359) (lf 1567303803656110156) (lf 3260721) (lf 7449485359)) (node (lf 68723570810925) (lf 9076870068535266394310) (lf 1376419) (lf 68723570810925))) (node (node (lf 369322658980069395) (lf 6912860231) (lf 2023635) (lf 14227955796)) (node (lf 56628003266567) (lf 14966972615) (lf 141304359002361) (lf 56628003266567)) (node (lf 4362477585) (lf 16980353229) (lf 3178845) (lf 4362477585)) (node (lf 16980091053) (lf 991337) (lf 1925155) (lf 16980091053)))) (node (node (node (lf 11074084997) (lf 2089151) (lf 8389501005) (lf 16912810108)) (node (lf 155037179535378) (lf 876635) (lf 140754200363224) (lf 136354877866086)) (node (lf 876591) (lf 51132995624981) (lf 3211529) (lf 876591)) (node (lf 29140480991253) (lf 140752388325592) (lf 105562780467216) (lf 29140480991253))) (node (node (lf 1677795333) (lf 1153027620231151792) (lf 7449731119) (lf 116561118134336)) (node (lf 1335331) (lf 7315497029) (lf 68727731888189) (lf 1335331)) (node (lf 7315365933) (lf 16711885013) (lf 3227941) (lf 7315365933)) (node (lf 4501284810151336230938) (lf 130307766132901) (lf 548888) (lf 4501284810151336230938))) (node (node (lf 1216014783430656015) (lf 5704818693) (lf 60480388137008) (lf 15436636262)) (node (lf 95119098552453) (lf 6376005711) (lf 69827176546398) (lf 95119098552453)) (node (lf 4058562945784431820814) (lf 16980353243) (lf 3350935) (lf 4058562945784431820814)) (node (lf 12685107381) (lf 9076870068535266164902) (lf 12886237248) (lf 12685107381))) (node (node (lf 46732801122323) (lf 56630687948871) (lf 2056371) (lf 139652204838996)) (node (lf 11745435815) (lf 1712209) (lf 141304358969537) (lf 11745435815)) (node (lf 106114751783057) (lf 1576312102422495310) (lf 3342685) (lf 106114751783057)) (node (lf 69823350956079) (lf 136904835899561) (lf 16644333688) (lf 69823350956079))))) (node (node (node (node (lf 1597573) (lf 140200686117051) (lf 909419) (lf 12080971828)) (node (lf 10182981044251920580612) (lf 4765294601) (lf 17114800375) (lf 16643981398)) (node (lf 128104984289447) (lf 14027432081) (lf 17249018049) (lf 128104984289447)) (node (lf 1466419) (lf 1827023) (lf 3228003) (lf 1466419))) (node (node (lf 11074183301) (lf 35738356162593) (lf 139104127590573) (lf 116560312827956)) (node (lf 120956615032972) (lf 1695939) (lf 8523833435) (lf 16912449643)) (node (lf 1532077) (lf 50583239688212) (lf 3227925) (lf 1532077)) (node (lf 32988905898004) (lf 106993846205060452603936802) (lf 126453501706256) (lf 32988905898004))) (node (node (lf 1155085) (lf 581699) (lf 140203773452463) (lf 15772155968)) (node (lf 1351843) (lf 15906513101) (lf 141304224768237) (lf 1351843)) (node (lf 11611185293) (lf 8255168603) (lf 3326247) (lf 11611185293)) (node (lf 1548349) (lf 1062975421309026468) (lf 15435874328) (lf 1548349))) (node (node (lf 97316511015053) (lf 125908377247941) (lf 1007667) (lf 16912449603)) (node (lf 99517413499013) (lf 7449862223) (lf 141304358887615) (lf 99517413499013)) (node (lf 16040583343) (lf 16980353237) (lf 3342661) (lf 16040583343)) (node (lf 139101174472885) (lf 7047274597) (lf 14228414548) (lf 139101174472885)))) (node (node (node (lf 2483101701) (lf 12953575599) (lf 1958123) (lf 14228455508)) (node (lf 117110136283269) (lf 57179302821896) (lf 2089207) (lf 15301697636)) (node (lf 1044928033423917192) (lf 6107603027) (lf 3195139) (lf 1044928033423917192)) (node (lf 11289668610479358230546) (lf 14967054545) (lf 3252619) (lf 11289668610479358230546))) (node (node (lf 2617319431) (lf 35738289045536) (lf 1135037413930401964) (lf 12080472116)) (node (lf 1269903) (lf 1925339) (lf 16980598971) (lf 138555109113976)) (node (lf 1925307) (lf 990909030104334484) (lf 3277083) (lf 1925307)) (node (lf 846776247694688404) (lf 59930162520133) (lf 138548129792016) (lf 846776247694688404))) (node (node (lf 112709673787525) (lf 1630403) (lf 1144045712696787118) (lf 14227767363)) (node (lf 1351717) (lf 13758931085) (lf 1153060609606910140) (lf 1351717)) (node (lf 1433647) (lf 68725718605909) (lf 3260715) (lf 1433647)) (node (lf 35738221977645) (lf 495453140528414758) (lf 16912449560) (lf 35738221977645))) (node (node (lf 936845489248256136) (lf 1026932878448541828) (lf 67076786634802) (lf 14227783764)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 9445881521099197104318) (lf 6641602578041397330052)) (node (lf 4362477615) (lf 2072797) (lf 3260747) (lf 4362477615)) (node (lf 12685058221) (lf 8121032805) (lf 15302156388) (lf 12685058221)))) (node (node (node (lf 4630814725) (lf 17114325179) (lf 8389501029) (lf 1376363)) (node (lf 1677885448) (lf 745549) (lf 140754200477928) (lf 139653278580836)) (node (lf 483373) (lf 14698586323) (lf 3293443) (lf 483373)) (node (lf 1482805) (lf 17248788689) (lf 10939924496) (lf 1482805))) (node (node (lf 1122313) (lf 141300197728433) (lf 7449927727) (lf 139650057355316)) (node (lf 35736342700049) (lf 6241787981) (lf 2072701) (lf 35736342700049)) (node (lf 7315267629) (lf 6308946002) (lf 3277089) (lf 7315267629)) (node (lf 1564839) (lf 468429893160960036) (lf 1376280) (lf 1564839))) (node (node (lf 13758734477) (lf 5704884293) (lf 7315726385) (lf 15301640259)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 2089087) (lf 10773132750418740527108)) (node (lf 4228243495) (lf 1567320846287716436) (lf 3309875) (lf 4228243495)) (node (lf 106115557187765) (lf 9076870068535266394278) (lf 12080021539) (lf 106115557187765))) (node (node (lf 1220629) (lf 6912925767) (lf 2023603) (lf 15772319828)) (node (lf 1324083581831888902) (lf 16040714439) (lf 17249067261) (lf 1324083581831888902)) (node (lf 11215908654132681342992) (lf 1826911) (lf 3244381) (lf 11215908654132681342992)) (node (lf 9298023808194401697964) (lf 136904835916005) (lf 1335403) (lf 9298023808194401697964)))) (node (node (node (lf 13221568645) (lf 17114325167) (lf 8389500973) (lf 17047027838)) (node (lf 155037179789339) (lf 12175328519692063703106) (lf 2056315) (lf 138553901154406)) (node (lf 876603) (lf 51132995510293) (lf 3293453) (lf 876603)) (node (lf 33538661720085) (lf 140752388325584) (lf 13087408144) (lf 33538661720085))) (node (node (lf 1677860873) (lf 140750441922736) (lf 69826438291535) (lf 12885606464)) (node (lf 303139) (lf 7315628109) (lf 68727664902236) (lf 303139)) (node (lf 11879686309) (lf 16644776148) (lf 3326245) (lf 11879686309)) (node (lf 12819341499) (lf 128108474179749) (lf 1597464) (lf 12819341499))) (node (node (lf 11745239183) (lf 6778560517) (lf 60480119504944) (lf 1925187)) (node (lf 125905692598437) (lf 7449747535) (lf 69827176546366) (lf 125905692598437)) (node (lf 11879702695) (lf 1810651) (lf 3178821) (lf 11879702695)) (node (lf 139100906021045) (lf 9076870067985174806694) (lf 1597475) (lf 139100906021045))) (node (node (lf 29138736029701) (lf 56630151012359) (lf 1859795) (lf 15301640278)) (node (lf 127005338443943) (lf 663631) (lf 17249067201) (lf 127005338443943)) (node (lf 106114751766697) (lf 1576329145188302926) (lf 3211615) (lf 106114751766697)) (node (lf 1432179870104240174) (lf 128108541542568) (lf 16912449571) (lf 1432179870104240174))))) (node (node (node (node (lf 13020446852) (lf 12953575599) (lf 876643) (lf 12886278208)) (node (lf 12147925125) (lf 5436399625) (lf 16712130791) (lf 16912449622)) (node (lf 792726454291169416) (lf 114912791199888) (lf 1157564759124410560) (lf 792726454291169416)) (node (lf 3959857203) (lf 2089183) (lf 3309923) (lf 3959857203))) (node (node (lf 13221666949) (lf 35738221944865) (lf 139104127393965) (lf 12080300084)) (node (lf 120958896783508) (lf 1794255) (lf 8523833403) (lf 16913358972)) (node (lf 1433763) (lf 990910679573217476) (lf 3293461) (lf 1433763)) (node (lf 103366241173668) (lf 15504023779) (lf 9664552976) (lf 103366241173668))) (node (node (lf 1206988890464952324) (lf 680003) (lf 131407143362735) (lf 136352327729216)) (node (lf 1368227) (lf 14027432077) (lf 141304224768189) (lf 1368227)) (node (lf 15906218149) (lf 6376087579) (lf 3162411) (lf 15906218149)) (node (lf 35738222026805) (lf 1062977070777794724) (lf 876568) (lf 35738222026805))) (node (node (lf 792713258540826760) (lf 117111747289221) (lf 811091) (lf 16913031292)) (node (lf 125906229502117) (lf 7449731087) (lf 9445881521099734106334) (lf 125906229502117)) (node (lf 16040452239) (lf 1810645) (lf 3162443) (lf 16040452239)) (node (lf 12953559213) (lf 8121032807) (lf 704547) (lf 12953559213)))) (node (node (node (lf 4630585349) (lf 140200686117039) (lf 1925347) (lf 1376342)) (node (lf 116560313360516) (lf 57179973926920) (lf 2023655) (lf 15772450916)) (node (lf 1044931881915957384) (lf 5704933395) (lf 3227907) (lf 1044931881915957384)) (node (lf 1482931) (lf 17248805081) (lf 3187075) (lf 1482931))) (node (node (lf 4764803079) (lf 35738154827808) (lf 1957999) (lf 15772057652)) (node (lf 1564827) (lf 1053962173398220994) (lf 17114816731) (lf 139654620758136)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 3293467) (lf 1053944579064430754)) (node (lf 103366241058964) (lf 59930162274341) (lf 139647641436176) (lf 103366241058964))) (node (node (lf 11611021453) (lf 1728707) (lf 7449976913) (lf 14228676692)) (node (lf 29140078338053) (lf 15906611405) (lf 1153060609606779068) (lf 29140078338053)) (node (lf 3288719399) (lf 68725718556749) (lf 3309867) (lf 3288719399)) (node (lf 68723839311925) (lf 468430992672604198) (lf 17046683672) (lf 68723839311925))) (node (node (lf 936845489248239752) (lf 1630279) (lf 2056439) (lf 125358553464916)) (node (lf 8412490009117514285188) (lf 16040730831) (lf 9445881518900173848766) (lf 8412490009117514285188)) (node (lf 3288719377) (lf 14832804045) (lf 3293515) (lf 3288719377)) (node (lf 139100905971885) (lf 860261) (lf 15435874339) (lf 139100905971885)))) (node (node (node (lf 9463472261) (lf 1564847) (lf 7315693645) (lf 1925288)) (node (lf 2147688456) (lf 876623) (lf 140754200477912) (lf 15435915366)) (node (lf 876589) (lf 119860996235458) (lf 3326211) (lf 876589)) (node (lf 33538661834789) (lf 17248755921) (lf 11275468816) (lf 33538661834789))) (node (node (lf 1140924423) (lf 106115624304816) (lf 8523735119) (lf 12885450816)) (node (lf 158331889188880) (lf 7315529805) (lf 68727732019293) (lf 158331889188880)) (node (lf 4094009381) (lf 5839142982) (lf 3178789) (lf 4094009381)) (node (lf 135252682358950) (lf 486445941139210276) (lf 12080021528) (lf 135252682358950))) (node (node (lf 918828891648401540) (lf 6778626117) (lf 7315529777) (lf 15302418532)) (node (lf 10773348923200854310916) (lf 1695823) (lf 69827243532351) (lf 10773348923200854310916)) (node (lf 7449468967) (lf 1567320846287716428) (lf 3211583) (lf 7449468967)) (node (lf 12953559227) (lf 8781695141208057757862) (lf 12080930868) (lf 12953559227))) (node (node (lf 29138736029715) (lf 5839052807) (lf 2056419) (lf 136353669906516)) (node (lf 1324114368627269666) (lf 16040845519) (lf 141304359002305) (lf 1324114368627269666)) (node (lf 106114751783081) (lf 69825364451415) (lf 3277149) (lf 106114751783081)) (node (lf 1564735) (lf 128108608659625) (lf 1925283) (lf 1564735)))) (node (node (node (lf 10000375941) (lf 1581121) (lf 68726792429645) (lf 105565196386356)) (node (lf 1532059) (lf 1695949) (lf 8523849851) (lf 139653412798566)) (node (lf 10994736881380318609442) (lf 50583239802948) (lf 3244303) (lf 10994736881380318609442)) (node (lf 32988906012708) (lf 140752254075088) (lf 116557896908816) (lf 32988906012708))) (node (node (lf 9739988966106397196292) (lf 140750441906352) (lf 69826438291503) (lf 125357211287616)) (node (lf 319523) (lf 3984911095072614285324) (lf 68727664902204) (lf 319523)) (node (lf 12685025453) (lf 1794139) (lf 3227943) (lf 12685025453)) (node (lf 12685107355) (lf 1062977070778040516) (lf 14227767320) (lf 12685107355))) (node (node (lf 13892722831) (lf 55531042086981) (lf 59380607877168) (lf 1597547)) (node (lf 99517145063557) (lf 6375989319) (lf 69827176415294) (lf 99517145063557)) (node (lf 12819243183) (lf 14832853205) (lf 3195205) (lf 12819243183)) (node (lf 16980091067) (lf 1908841) (lf 1335363) (lf 16980091067))) (node (node (lf 46730922074117) (lf 56630687883271) (lf 1859763) (lf 15435874390)) (node (lf 15503532199) (lf 663629) (lf 17249050873) (lf 15503532199)) (node (lf 97318390276241) (lf 17114587355) (lf 3277151) (lf 97318390276241)) (node (lf 1432213954964701230) (lf 136355080077480) (lf 16912769148) (lf 1432213954964701230))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1342359c2750665 0x1ade0e286b586e2 0x21c07281ed035d 0x21c06f81ae81cb) (w 0x1aee24f84de8d73 0xc7a35ec30b0669 0xeda35fc4bd08c6 0x1b0620a825907de)) (q (w 0x816102820f025d 0x15a107c46309bd 0x2040d046c3859a 0x1b1e0f181a88d8b) (w 0x1424285853701ad 0x11fc1ea46c98002 0x10c426e46cb88ea 0x1b3e01e80968d9b))) (q (q (w 0x1b461c28381055d 0xca2369c46b0669 0x132a36ac4cb08f2 0xc2c19046d78952) (w 0x15062c485408db3 0x1b6e27f85050c91 0x80e101820d025d 0x133a36ec3a30795)) (q (w 0x15a227bc4a909ee 0x12a426746df8b22 0x1b8e1f3845c8dc3 0x18fa372c4670665) (w 0x1b9e303864707f6 0x136a374c49f09b5 0x1bb619986eb88c6 0x1372377c30b0645)))) (q (q (q (w 0x12a426646f1893e 0x384347812e8de7 0x14a237ac0c501b2 0x11d40d445298b22) (w 0x1be60be812e8def 0x15ba37dc2d309a1 0x47c14e854f0b02 0x1bfe24484968dfb)) (q (w 0xb8e17182e70dd9 0x1542173c0d9035d 0xed22a8c11f0a32 0x7c4267470188d2) (w 0x1c16256812e8e07 0x6a2383c43109c1 0x4f40974709831e 0x17ec33180068e17))) (q (q (w 0x1c361f685c28cc7 0x3fc1edc48f07b5 0x1c460f881a88e1f 0x85409747138116) (w 0x314063810c842b 0x1c5e25583488e2b 0x47a38cc46b0645 0x121424b454f8a9e)) (q (w 0x1c0e1b687028e37 0x1302388c18f0e21 0x94c145471d893e 0x1c8625484e68e3f) (w 0x42a5858d0a1d 0xf0c0a3842c8e47 0x7bc0974147877e 0x73c25f41dd83ba))))) (q (q (q (q (w 0x1c9e23083b28e4b 0x6aa394c1c5097d 0x96418f472b831e 0x1cbe05083488e5b) (w 0x4ba398c4230781 0x145a399c1df03e6 0x119c1d845178a32 0x1c4239ac31f0a33)) (q (w 0x127c25e4737810e 0x1cee24384948e73 0x18fa39ec1cf0981 0x934140473f84b2) (w 0xa0617982808e83 0x8ba258c4b1025d 0x107425f4743839e 0x8f40f382028e8b))) (q (q (w 0x75c11c4747847e 0x1d2e20a84bc8e93 0x143c000474d893e 0x964314450f8a22) (w 0x1d3e15d84bc8a23 0x4ba3a8c18f034d 0x1054314475381fa 0x1d5e04f80a88eab)) (q (w 0x12f2391c723023d 0x11940d047558eaa 0x1cf40e780810eb3 0x152e2a5811e8eb7) (w 0xa723aec4610761 0x754097456b8ad6 0x7b40ed812e8ebf 0x13020f6c64503b7)))) (q (q (q (w 0xe24397476188c6 0x5cc1164763895e 0x1d9e0a181a88ecb 0x70a3b4c0810345) (w 0xf42cb41c3813e 0x1db621283c08ed7 0x23b7c46509bd 0x8da284c50b0a12)) (q (w 0x71411b450b8412 0x1dce10584e88ee3 0x12c23bac0810db1 0x3043b444b18822) (w 0xe242784777817a 0x1d40494779895e 0x1df625484e88ef7 0x8ba3bfc2690785))) (q (q (w 0x1194260478182e6 0x93414047838342 0x10740e984be8503 0xa7436f857c8f0b) (w 0x6fe0df81f48dbf 0x4ba3afc1e10ebd 0x139a3c3c1d703ce 0xb2c1e04789870e)) (q (w 0xc2c19b478b8786 0x1e3e129832e8f1b 0x1e4619b84670795 0x1e4e26683bb034d) (w 0x133423d813d034d 0xc0414747958282 0x1e6602e806c8f2f 0x125a3cdc43109b5)))))) (q (q (q (q (q (w 0x1e7e282879d8676 0x1d7a3d0c445025d 0x13aa3d1c1e50d4e 0x1cfc19147a5870e) (w 0x1e9e1d183cc8e7f 0x69a2afc5910abd 0x1ea6092819101de 0x11323d5c0cd035d)) (q (w 0x51405547ad85ea 0x1ec623383ce8f5f 0x1e9a3d9c3a707a9 0x10c41e647b58862) (w 0x188c31786d08f6f 0x1ee620a84be8da3 0x12623ddc415076d 0x8f23dec48707ea))) (q (q (w 0x60410147bf82ba 0x5a23e0c239047e 0x11ec0d447c380ba 0x1f1e08081b68f8b) (w 0xcda3e4c309066d 0x9d419c47b18f62 0x1f361b684ce8f97 0x1f3e246820b036d)) (q (w 0x1f4600c801b035d 0xcda3e9c09f014d 0x57c38547d584ea 0x8fc0d481af0322) (w 0x1eae3d583b68e17 0xa423ebc47f034d 0x58427447d98602 0x23edc205047a)))) (q (q (q (w 0x1efc0db45178a2e 0x9d41e847bf840e 0x85610c82148fbb 0x6da3efc0eb0355) (w 0x10c422e47e182c6 0x1d9c0d547e38602 0x1f96218845a8ecf 0x1e323f3c30108bd)) (q (w 0x76409747e984ea 0x102c26641e983d2 0x8e40d4870b08f6 0x11bc277470b83ca) (w 0x96434944ed89da 0x840a280ee89df 0x1b0e01186c2828b 0x12ca0a2c0c50289))) (q (q (w 0x103422444b38822 0x112e206844a8893 0xc5a1d4c2510751 0x92c1354317849e) (w 0x9b6125826c84d7 0x10aa226c40d0899 0x102c216442b8816 0x10a62058428885b)) (q (w 0x3b2077c0c501dd 0x122424a40ed818a 0x1eb620687ac8fd7 0x3d207cc0bf01f1) (w 0x2fc07b40f5817e 0x636060818c81ef 0x352131c24304c5 0x101422040d5817a))))) (q (q (q (q (w 0xe9620383a48883 0x7b206bc0bd01ad 0x7bc3ca41ed8bb6 0x4ae09587a883df) (w 0xb8a3cac3e10f69 0xfa43f142e386f2 0x1b2605e86c88f53 0x228ac5150001)) (q (w 0x144c000450d8a1a 0x144e2a3811e8003 0x47a2a3c549023d 0x15540c6411f8a9a) (w 0x15262b3829c831b 0xa722a6c5690539 0x15bc14e45558ada 0xa762b8829c8acf))) (q (q (w 0xe922b4c5850749 0x163c28943a58b0e 0x15262c785488a27 0x143229cc5910a71) (w 0x16442a3450d8b22 0x15362c8854c8a8f 0x14ea292c58d0a49 0x163429f453b8b1a)) (q (w 0x15862c685608a7f 0x154a2b4c58d0ad1 0x162400045538b12 0x47e2c4811e8003) (w 0x14722aac5890aa9 0x1604293451d8b02 0x14be2c0852e8a4f 0x15e22b1c5810ac5)))) (q (q (q (w 0x160428a456d8b02 0x159e2c085668a2b 0x14f2290c55b0a41 0x156c2a2453d8ab6) (w 0xa9615280068a8b 0x1a127c24f000d 0x1774003424b8496 0x15be32f80068ab7)) (q (w 0x1a120c241000d 0x944003424d849a 0xa86150800684a3 0x1a155c2ab000d) (w 0x195c00345718c16 0x160632780068af3 0x1a2c2c639000d 0x19ac00345878cce))) (q (q (w 0x163632980068b13 0x1a2c7c65b000d 0x188c00345918b7a 0x1e2ce80068b7b) (w 0xaba2cec5e1055d 0x17dc2ce4005800a 0xea606583a8855f 0x15ba2adc0bb0ab5)) (q (w 0x177c120456f8bea 0x94606582508483 0x15a21d2c0c30749 0x174c2b845698186) (w 0x15e62f685788ae3 0x16122c0c5e50b01 0x17fc2c345858bb6 0x162630185888b0f))))))) (q (q (q (q (q (q (w 0x163a2c6c5e90b19 0x16cc2c8458f8be2 0x16762eb85bc8b23 0xf12003c595000d) (w 0x61c39145958826 0x6c07745bd8312 0x198a2eec1ab0ece 0xf622f0c6a3000a)) (q (w 0x182e07f85f7891e 0x10ac311c149099d 0xcbc16584790c73 0x193e1b286d50652) (w 0x194e0b984150fcd 0x143a32bc2750c55 0xcd419c831304ee 0x197e218862a8cb7))) (q (q (w 0x6aa333c2590d29 0x1b560c7866b81be 0x1a52391c3ed0c51 0xfb434947b587da) (w 0x18e631c84ca8fc7 0xf523f3c3f30fcd 0x81c11e47ed81fe 0x1fc6129832c8fdf)) (q (w 0x12741ee842f09b9 0x940d347f388ee 0x4bc09581910feb 0x8fc11c81ef02be) (w 0x514055412b8e16 0x118425e47f7835e 0x1c640d047f98766 0x133c0a087048e33)))) (q (q (q (w 0x12a4275470589a6 0x4ae0f2812a8ff7 0x6060c0817b025d 0x1ff6201840508b5) (w 0x10aa3ffc3ad08d9 0x1172400c4cd059e 0xb3c2674803885e 0x20160468328859f)) (q (w 0xe8c403c4310795 0x202e00285849013 0x203635580050b11 0x1162407c41308b1) (w 0x17aa408c403080a 0x204e05e80c30766 0x199440ac4150761 0x195612182490caa))) (q (q (w 0x100c20484bf0d49 0x206624f87b8902f 0x9b240dc6790cde 0x2ac19682cd0046) (w 0x102425e481d8116 0x208625184c0903f 0x208e0a8815309b9 0x20961238243063d)) (q (w 0x1fea3e1c2170f85 0x101c1d947fb8436 0x207e201881e904f 0x1cd2414c1330985) (w 0x208239ac41f04be 0x1d7425e48218392 0x20b620f82b31057 0x54e0a9814f0f4d))))) (q (q (q (q (w 0x1d42417c3a30761 0xaf41db483183ca 0x101426d48338572 0x104c26548358812) (w 0x209e2018826906f 0x12fa41cc1f90455 0xa4125475d8eba 0x20f600285789077)) (q (w 0x1e8a414c1351051 0xcb23d1c1e50bfe 0x31441d483f8116 0x202e322880a9077) (w 0x210620184070761 0x20e2421c4a709b9 0x142c648398392 0x15640ff48458d06))) (q (q (w 0x21260e2871c908f 0x1c22425c30d063d 0x213e0f1884d8116 0x9b2428c42f09b5) (w 0xcae194832b0592 0x1bca429c00504d9 0x3140d346f389e6 0x78c0d748558192)) (q (w 0x21660f1885490af 0x6a21d4c40f0751 0xb3c37947f58fea 0x1bce24f86cc859f) (w 0x1f1a42dc05d00d5 0x76c0d447c7842e 0x12040d6485d8116 0x14f406a4145828a)))) (q (q (q (w 0x218601c809690bf 0xec20a9c1530459 0xf2a20fc257083e 0x1612431c2dd05b2) (w 0x1aa432c06f0092 0x6da00bc06d002e 0x1284260406d81f6 0x138c0e084b290cf)) (q (w 0x138e21886e88383 0x1c6a24bc4ff092d 0x105422d471b89f2 0x21ae281870a90d3) (w 0xcba436c48d0ef9 0x10543ae486f86ca 0x1842439c1cf10e3 0x1f6c3c3487587da))) (q (q (w 0x9cc1e547db83ce 0xfac30948778866 0x6ac3b380ee90f3 0xfd41d383be81df) (w 0x1f860b287e090f7 0x21f60eb81810e8d 0x13de0f5837109ed 0x21fe24383f50929)) (q (w 0x15aa440c43709b5 0xb8c17448838cb6 0x1f02171c43704e2 0x5843c342e990fa) (w 0x1d1c108823909da 0x21f612c83b48f83 0x1162442c181046d 0xf43ec4887882a)))))) (q (q (q (q (q (w 0x222e1b284d29113 0x1e5a446c2590645 0x21c3ef488f807a 0x224e28c83229123) (w 0x22561d183e10765 0x8ba058c0b10149 0xc82414c1d11052 0xc8a1a1c3410686)) (q (w 0x225e12182470102 0xca244cc3a70905 0xec244dc327004e 0x2276124824307da) (w 0xcda44fc0e1035d 0x228e12388a1848a 0x13b2452c1eb09a5 0x12a438148a7870e))) (q (q (w 0x22ae01e80989153 0x1f32381c4ff0e05 0x121c24947cd89fe 0x22be0c0823a915b) (w 0x22b2458c42f0795 0x121424a48ad87ea 0xfa41e548b389f2 0x22d612482450862)) (q (w 0x22de12382450665 0x10b244fc1e3113d 0xe9c1e148b98296 0x90c122828c9177) (w 0xdfc2578348917b 0xbb417784ec917f 0xc9c23c84ca9183 0xe62461c2c1058a)))) (q (q (q (w 0x7443a248c586d6 0x5cc180845c8e8b 0xd261ae8348918f 0x432464c1cf033d) (w 0x122424c48cb81fe 0x1344209845e919b 0xec41a58836919f 0x23460e78818906f)) (q (w 0x234e1b284f50dad 0x68246ac16b0451 0x91440348d7830a 0xfac1e548078492) (w 0xf543d683d891b3 0x2376451865091b7 0x1b1a46fc0e10e55 0x1602363c18f00ea))) (q (q (w 0x69a470c675000a 0x1be2471c0e10322 0x123c0db46f982ee 0x239e3a083d691cb) (w 0x23a615e83410539 0x3b2249c33b0925 0x55c07a40ed8052 0x182a475c3cb079e)) (q (w 0xae414548ed874e 0x23be20d82ff097a 0x63c478c08b0355 0x21de1f4887691e7) (w 0x23d603d80830a2d 0x23de2e480050b21 0x11e423984f50f49 0x21b610a886c91f3))))) (q (q (q (q (w 0x132c0a481bd025d 0x6408348fb899e 0x16f40d048fd804a 0x23fe0e984c08b7b) (w 0x10406d817f0215 0x23b61fb88ec9203 0x112a481c1390985 0x67a0b3c16705f2)) (q (w 0x1efa17cc1d31206 0x8e43c387db08f6 0x1efe246820b09fa 0x1f6e05e80c11191) (w 0x1752481c30b08d9 0x23b42e849058fb6 0x2426043855a920f 0xf3a485c13f11f9))) (q (q (w 0x243606180bf04ea 0x1ede06180bf0f6d 0x243e2f584151025 0x19aa488c34b0e39) (w 0x63c3894913811a 0x1f1e24787c68e27 0x63c0d580df0ab5 0xdd419a49099212)) (q (w 0x4043d9491589e2 0x242648485d08f67 0x6aa375c6eb0669 0xaec14549178902) (w 0x246e165826a9233 0x240a48ec3750f35 0x17ba481c0c30182 0x239a48fc3f9121a)))) (q (q (q (w 0x238a1ebc3d705d6 0xbd43a048e783aa 0xfac48642f587aa 0x248e1b383289243) (w 0x248a492c42f08b1 0x2f40d180750676 0x24242ea846d0612 0x2412491c0c10186)) (q (w 0xbd447649059212 0x182a493c0ff074e 0x249c487492985ea 0x243a493c5f907e6) (w 0x17442f7892707ee 0x248c2fc83f3121a 0x24842f7490d8bc6 0x17e4486848f121f))) (q (q (w 0x1252486c5e31246 0x248624283df09f6 0x17e449087db0bb1 0x180448485d507e6) (w 0x241c2f747db893e 0x2454137842f079a 0x123406180bf066e 0x67c25c88130416)) (q (w 0x24242ea80bd0182 0x127c3008463093a 0x243448285d90fb6 0x1f6e0c981b6817f) (w 0x240c24f87bf0c01 0x17cc05d89050bb2 0x1ddc2ea40bf817e 0x52c21547779212)))))))) (q (q (q (q (q (q (q (w 0xfdc17a490385a6 0x3fc24788ed074e 0x1dde3bb85b0920b 0x175405e80c10345) (w 0x20419049079212 0x24561ef891e921b 0xca40e280750349 0x124c2378473099e)) (q (w 0x2f427f833b06ca 0x1ddc2f189090baa 0xcb248fc0bf0bfa 0x245448f492188f2) (w 0xe1c1cd49158ba2 0x1e660bc8798923f 0x156a176c2ed073d 0x248e184832d0046))) (q (q (w 0x17f43bb85e306e2 0xf9c3db4927817e 0x10ac2e888ed0bde 0x9bc35a82d30296) (w 0x249c2368333093a 0x178c1b880ab0186 0x1d405f85fd0eee 0x30405e819f038a)) (q (w 0x17e448485d5120e 0x1242ad45ef922a 0x8b40b9855b8b26 0x1d41b880ab09ae) (w 0x17540cf81c5120e 0x135e06080bd1212 0x30c26b892308d9 0x1ddc2f183710156)))) (q (q (q (w 0x71403a80bf0bfa 0x241c06080bd033e 0x30e2f789090baa 0x2ac06180b50ab5) (w 0x1d41b8819f038a 0x17f405e80c1120e 0x17543bb85e3017e 0x1b0a061c5b11212)) (q (w 0x52c104832d115e 0x133c269809f08f2 0x1d40f580ab014e 0x140c2f980bb120e) (w 0x17f43bb85e306ca 0x30e06185d9017e 0x204a26bc48f0f65 0x70a2adc5eb07da))) (q (q (w 0x111409781c38326 0xe9c07f83f707aa 0x17cc05d8215091a 0x17442ad8425121e) (w 0x67c0e286b50826 0x30406186010952 0x17f43bb85e3017a 0x175448a85f9017e)) (q (w 0xa413540bb9212 0x2ee05d85e6817b 0x15a205fc2490749 0xb4c45c40c18492) (w 0x92644b85ba8187 0x22621d2c2c31185 0x100c474455b890e 0x164e1f088088ad3))))) (q (q (q (q (w 0xb3a2d8c3ef0ca5 0xfb440a42cf8952 0x175623787f28ba3 0xb3a171c37905c5) (w 0xd3c39a42cf89e6 0x178e15a882c8bb3 0x2aa171c2fd05c5 0x17ae26985e79206)) (q (w 0x1cb22f7c0d30345 0x13d439045f38616 0x17f616584d28bf3 0x9d4300c313066d) (w 0x1dde19e839a8ca7 0x4223d9c48d0ff5 0x9d41e547b787f6 0x1fc23fdc3a30fe7))) (q (q (w 0x1fc6199828b0612 0x120a404c68f1079 0xb407a4813891a 0x15342be837c805b) (w 0x20b633486a90afb 0x119c12b84170761 0xd3c3a7831e907b 0x225e20a88948e9f)) (q (w 0x1ee244cc4150fcd 0x1e82393c4150e4e 0x1e8624583dd081a 0x22be2d48005000d) (w 0x1c82176c2ed0735 0xdb426848b989e6 0x53c0ab845c9187 0x55e2318880829f)))) (q (q (q (w 0x1f3a440c2110f49 0xddc26d48e981fe 0xde437e4907894a 0xa2a484c0bb06ee) (w 0x61c362490f87e2 0xc1418180048d8b 0x1ece27a87b2922b 0x1422491c47d0659)) (q (w 0x2ec00045098176 0x143605d850c8003 0x143a28bc0bb0a2d 0x2ec28a450f8176) (w 0x153e05d854e8a2b 0x152a2a8c0bb0aa1 0x2ec289454b8176 0x151e05d85468a27))) (q (q (w 0x196a08fc0bb023d 0x2ec37e465b8176 0x220e05d88828dfb 0x23d22dec0bb0b79) (w 0xfec34540bb8176 0x95c1d848f587f2 0x15542bb49278dfa 0x24b61fc88cc9257)) (q (w 0xe9c07f83f707a9 0x152c29f80f4925f 0x14fe24288b881eb 0xa7243ec3a310f9) (w 0xb242fe48b98a2e 0x43c00d81088593 0x52c0a480aa821f 0x52e06387528293)))))) (q (q (q (q (q (w 0x17f62a4857306a5 0x67c0d080110d91 0x3a607483c68023 0x10dc26d82db08b1) (w 0x3cc21f83d089b7 0x15ac05d80c104ee 0x67a060c6fd053a 0x85427840f381a2)) (q (w 0x1d4e12a88b88d93 0x1254498c3f90c2d 0xf72499c4870466 0x60c30b493581fe) (w 0x102c20884cc926f 0xefc05e83c09273 0x2f6207840b0546 0x1fb249dc48f125d))) (q (q (w 0x1fb6207840d091e 0x1fb41fb88991011 0x22bc49986a302d6 0xa8c15682a90306) (w 0x1a9c1b684d29133 0x8cc118840b1132 0x41430b48998c2e 0x1a640fb86f2820b)) (q (w 0x226610886ab1132 0x8c611882331271 0x8c611888990d4d 0x16a2434c43110d1) (w 0x10344534899926e 0x24de20e86fc9267 0x24ca49ec4690fe5 0x1ea2118c23109fa)))) (q (q (q (w 0xaa40c188af02d6 0x8c435582a3055a 0x9d414542318c2e 0x8c449886989267) (w 0x24fe3a083d29263 0x103c154840d1262 0x24c61188699090e 0x185c01e81830b51)) (q (w 0x24c435183f3051e 0x103c24783d28b53 0x24c620682310d32 0x9bc2d483011131) (w 0xaa415688f71262 0x9bc19c48998546 0x16a2498c48f07ba 0x185c0c188af0602))) (q (q (w 0x226408283dd04de 0xa8c15482ad11ee 0x1a64247840f081a 0x1e8c49c41058462) (w 0xefa118c6a70252 0x120a076c3c101da 0xa8e20784110612 0x132a156c3670739)) (q (w 0xf022d4c40b0822 0x4b4094868f0dea 0xf72094c40f0816 0x103424780ff0e82) (w 0x185c096c40f0552 0x103424789348deb 0x11843f94899881e 0x1a641f384310d9a))))) (q (q (q (q (w 0x9d43c848af8dea 0x1a6421883e7126b 0x250634189398dea 0x25064a0848d0d55) (w 0x1aac4a1c38709e1 0x103420881f71272 0x13d445786aa928b 0x73c353836d09a6)) (q (w 0x102c4a28229038a 0x1a0c082864502d6 0x63c0db41059282 0x63c15187d4915f) (w 0x250434186f50d32 0xeca082c1050c5e 0x8a2151c1370276 0x25160fb8941839e))) (q (q (w 0x103420884f90f11 0x4143518789890a 0x2f42c9868e928f 0x251c35586f50d32) (w 0x1bd434c868304ea 0x252608286a30676 0x252e054801f014d 0x2332434c3e110d1)) (q (w 0x41608286a31292 0x2526250834d0979 0x10441c3848d09e1 0x1e924a6c1f7081a) (w 0x229a4a7c48d0436 0x1fca453c40d03ee 0xfec34783a307be 0x1aac08286170862)))) (q (q (q (w 0x1a0c37a8699128e 0x41449c86a2820b 0x41634189470d56 0x162a273c48d09cd) (w 0x4a430b458b8aa2 0x1bd621a86fc8253 0x1e4249cc49f097d 0x254613a89478862)) (q (w 0x964377495387d2 0x1faa4abc08112ab 0x13fc3f549598a0a 0x257640c86aa92b7) (w 0x23ae47585150a85 0x103c154840d127d 0x24fe21887fa8553 0x1a0c1f782a90d32))) (q (q (w 0x4a609488b30d56 0x256c35381cf12b9 0x1262154c9590c8a 0xaa434780bd0676) (w 0x122445981290c5e 0x4a613a8592817b 0xec2154c3a31029 0xe8c20a895b84b2)) (q (w 0x1acc23387f292bb 0x1aac49f868292bf 0x258e040871892c3 0x1a64347878912c1) (w 0xf7c30b83f907f6 0x105c37e40bd817a 0x12343b947898832 0x6823b9c40d0822))))))) (q (q (q (q (q (q (w 0x1dc45c4961838a 0x145c2b2826292cb 0x20412c871892cf 0x25ae1bb88b892d3) (w 0x212e12c834d1095 0x9d418883770665 0x25be03c809492db 0xcca4b8c1f91085)) (q (w 0x230a0abc2d902ae 0x25ce205841103e2 0x18ba4bac3430df9 0x86c4a1497792e6) (w 0x250e246840d0822 0x25e625083410979 0x25ee25181cb097d 0x10c434c80ff1261))) (q (q (w 0x185c207840d08ba 0x1a641378898881f 0xc443cd897d8666 0x6924bfc617094a) (w 0x1bf4441807d019e 0x55c17f865d0802 0x88c4b9862f081e 0x17244bf81f903f6)) (q (w 0x123c497868e819f 0x10dc37e8699082e 0x117c22e813b0862 0x185c32e8401081a) (w 0x26060e68976881f 0x55c4c082ff0df9 0x25fc067822f081e 0x7e40fd865d0802)))) (q (q (q (w 0xf9c3f68698819f 0x1a8c067815787be 0x229a067c617017a 0x33c355840f89ea) (w 0x83c218897c819f 0x1aaa3f6c61709c2 0x1fb63f688a79286 0xd942d440cf819e)) (q (w 0xc841a584ca8b53 0x16a433a830b0102 0x191428182310c5e 0x102c20880cf0463) (w 0x1a8a067c6a70b92 0x55e30b80bd02ae 0x1baa067c0cf0d05 0x20f437e497d8862))) (q (q (w 0x9bc347833305c6 0x1a642478899125e 0x10340fc897f12fa 0x55c30b865d0802) (w 0x1fb420786ab02af 0x1044118817102da 0x8c635385c90816 0x1a0a207c1330df9)) (q (w 0x55a067c0cf0462 0x55e24f81fb0e8a 0x33c0ab894d0d55 0x55c35d88a682af) (w 0x13f43b94157819e 0x1a6427186ab0463 0x19140678617025a 0x1742067c68302ae))))) (q (q (q (q (w 0x8a2096c3a304b2 0x2044bb415782e2 0x15542bb83568ba3 0x197420083790aef) (w 0x13d42734773819e 0x1dca273c40d0822 0x174437786d90572 0x139c35583770b92)) (q (w 0x174606783750d4e 0xcdc377c2770a1d 0x694235818900fa 0x15ac37e8139033e) (w 0x116c4b982b70c5e 0x1974200822508ba 0x102c26881c50b92 0x140c322841106ca))) (q (q (w 0x218428747738b52 0x24c3f6c07d00ee 0x5c42a589770cba 0x7ec0fc8773045e) (w 0xde42e4840109b2 0xdd427386ab06ee 0x102c26881c5019e 0x140c322841106ca)) (q (w 0x26c0dd47738b52 0x14b404dc4a7030e 0x197420085550dfa 0xbfc13b828e8a5b) (w 0x14ac04d854a90c3 0x1dc29688610a1e 0x1974200807d0122 0x714067837706f2)))) (q (q (q (w 0x10441b2840b09a2 0x26e2e489730c5e 0x9bc34782570515 0x114c2478899125e) (w 0x1b3426e852d0d32 0x26c0d084650312 0x5c40b689730c5e 0x19143b9822b0452)) (q (w 0x16a42688503038a 0xddc2e8867506ca 0x104427386ab06f2 0xdd430b840b081a) (w 0x26e34186a7019e 0x26a205c16d0df9 0x26e05e86a307e6 0x9bc13f88990d31))) (q (q (w 0x1e403f878d0a2e 0x103630b85c90cba 0x103436c834b0eed 0xde41bb874f053a) (w 0x250c3558507093e 0xdd432e8401043e 0x2f404d84b5019e 0x1036341830b0632)) (q (w 0x103432281e30a15 0x1c9a208c62f020a 0x6ac0e2868f019a 0x185c0c7870911be) (w 0xad422f44e78136 0x139e04584e68a57 0x1aac10884fd0479 0x14b6067810506ee)))))) (q (q (q (q (q (w 0x104431784e70ce9 0x12fc20d85fc8823 0xde41bb84e78e3a 0x250c35585a9893e) (w 0x33c32e8401081a 0x104404d81cf0d06 0x5420e80d6881b 0x7140d287b9097e)) (q (w 0xa7429e8209046e 0x1974200849f06f2 0x258c04d80cf020a 0x1c7420d85fd0102) (w 0x82411b81c5097e 0x8c4355849f06f2 0x41432e84010a5a 0x26c2e48683019e))) (q (q (w 0x26e20686450822 0x106c25e82b508b1 0x4160e288d6819f 0x153a118c0cd0d81) (w 0x26a200c1fb03f2 0x26e05e86a307e6 0x229205ec30b0e9d 0x247a206c50306da)) (q (w 0xf32208c4f506da 0x5641e6452d88c2 0x74135453d82aa 0x1726041850e84d7) (w 0x174617282db08b9 0xcda30bc3870f65 0x9fc19b462f85be 0xb8437446458a2e)))) (q (q (q (w 0x241c20a85768cbb 0x164c21887e504f6 0x152c1a688208ceb 0xd3443346838ad6) (w 0x464341861a8d1f 0xdb43fb4115822a 0x212c14e411983e2 0x186c2ec82770a2e)) (q (w 0x1af419b82df0232 0x1fc03a83ab0616 0x255430a860900f2 0x15cc16f85488233) (w 0xae41a183570f1a 0x15ce18583210646 0x140c2ecc36d0eed 0x1a6625184be8d07))) (q (q (w 0xc8c19b82850129 0x185c08a46a38616 0xddc236861d031a 0x143c05f829d068a) (w 0x9d413b85150a2e 0xb7c30a86090616 0x1af412a8607032a 0x117a08ac30b066e)) (q (w 0x46408a418d82e6 0x456351807900fe 0x1a9e14e82770a2d 0xcdc16f86150c12) (w 0x3ac2b846ab8682 0xd3c30d81f1035e 0x184408a831f0d56 0x1e403f80750232))))) (q (q (q (q (w 0x45618586bd0d46 0x45608a86c70d45 0x46631986170c69 0xde424f80bd0539) (w 0x3440d246ab86ee 0x20435146c1839a 0x45608a86050d8f 0x1a623a7c4f51151)) (q (w 0x9c445c46998392 0x140c11f477384b6 0x210434647b383ca 0xb6417084588fef) (w 0xb84252829c9097 0x1a52170c4e109be 0x159c05f44e18c2e 0x11b405fc27104ea))) (q (q (w 0x95413b877290c3 0x15dc15e852a8ee7 0x6da295c5d10682 0xd5a433c0c9018e) (w 0x13aa1abc8330682 0xa7244cc48d0416 0x16ec18580bb0c5e 0x122c22285f88177)) (q (w 0x81604d8204914f 0x80a097c09b025d 0x26c3a342038136 0x1cce04d87328e8f) (w 0x51a0edc09b03b5 0x26c3af41478136 0x1e1e04d87868ebf 0x7a210ac09b0429)))) (q (q (q (w 0x26c0ee41e98136 0x1604d800483bb 0x1c12095c09b0255 0x26c0c047058136) (w 0x214e04d88528303 0x221242ec09b10b9 0x26c17448858136 0x1f0604d87c085d3)) (q (w 0x23ea3dfc09b0f7d 0x26c43648a98136 0x1be604d86f890db 0x1b2245cc09b1229) (w 0x26c0a546c98136 0x52e0b582368137 0x1ffa46bc0050b39 0x185c2e744b7896e))) (q (q (w 0x23ee002858e8fff 0x239208ac1150b69 0x67426149158436 0x253606387ce9287) (w 0x25ce30f890d0b71 0x243631a890d0b9d 0x5dc23d894d0f0d 0x13f411e823909d6)) (q (w 0x1b624bbc48d0416 0x784102497f80ea 0x8e20f0c23d047e 0x5dc0be875f040a) (w 0x250c3fc41e183c2 0x1fe613783368ebf 0x45427e885903c1 0x1d444f869483c3))))))))) (q (q (q (q (q (q (q (q (w 0x1b6408a85f303c2 0x227e0b7854e83c3 0x8e411f817d0409 0x4541ba89769287) (w 0x78618581e1121a 0x18724bbc037051d 0x6aa4c0c5d30f7e 0x8e24c1c0c9018a)) (q (w 0x3244a649858422 0xbe617c86fc929b 0x25cc303807511bd 0x17cc0f0863f0616) (w 0xa541be41e18db2 0x216438542938526 0x17ce18c8682852b 0x80c341c6f9046d))) (q (q (w 0x216600285708e17 0x81610286f90479 0x1c1447384ad1001 0x1ecc0bb81ef0df2) (w 0x80437c480183ca 0x1fba100c23f0472 0x8040ec81e90df2 0x18ac03c864483b3)) (q (w 0xaa0f4c30b0b6e 0x73c261402b8092 0x239e232819e8fdf 0x1cf62e6873d0b6d) (w 0xc2c18f83ab09dd 0x22ee1fb88ba89df 0x25ce0e381cd0a9d 0xc2c412862f0af9)))) (q (q (q (w 0x36449286c8930f 0x127424681c5035e 0x2f44c186950986 0x261c12f82b30576) (w 0x1d41ba811511be 0x260e185831f0db2 0xd1426081c50351 0x1b6403a818f1306)) (q (w 0xb6c17288869307 0xc7c412825f0afa 0x160c149425f8616 0x9bc47681e90527) (w 0xaec3f78629066e 0x4c412825f130e 0x78436c830b063e 0x14420f4c1151306))) (q (q (w 0x204185831f0756 0x1b640f483450e7a 0x18aa12fc98303c2 0x9bc47682bb8faa) (w 0x97c19b86290616 0x7a41a2873d0102 0x78436c830b022a 0x239c26041e19306)) (q (w 0x161c0ed86b883d3 0x86c43381b701f6 0x13ba12fc18f091a 0x25fc46f42e583c2) (w 0x78430d82e50d26 0xc8404085cc85cb 0xc2c0f082e50c66 0xb963ea85c483c3))))) (q (q (q (q (w 0xc2c19080750e21 0x9dc19b434583c2 0x18e4162839c89df 0x2042e145838996) (w 0x13c028842a8e7b 0x13b2412c0ab09a2 0x1ccc3704887885e 0x243430b81e08dc3)) (q (w 0x10aa0f0c30b068a 0x215406c80e10542 0x7c439b875109a2 0x22ea12fc25f0952) (w 0xb7c3c6434581c2 0x1ae4120878d8afa 0x219c0db80fb03b6 0xd3c24683410436))) (q (q (w 0x22ee0c781e1022a 0x86410a81db05cd 0x22ec12f811485cf 0x14aa12fc1e10696) (w 0x79c10248bb82e6 0x75e27e894303ae 0x2b4399817900cd 0x79e02480a50156)) (q (w 0x1b82102c05d00cd 0xd042be46e189ea 0xc2c31781e1121b 0x97c0f0834f0c42) (w 0x9bc47686569287 0x97c4a1811892ff 0x13c04f812e8233 0x97e39980ab014e)))) (q (q (q (w 0x82c246886703ad 0xd041a7878c9287 0x1e3608c824903c2 0x260e08c80810ae5) (w 0x260a4c3c7ff0b99 0x4643c689870492 0x1e3630b861a8233 0x4ba4c1c0e10ea1)) (q (w 0x20b2109c2170426 0xd3c1a0830b0c5e 0xc8a4c4c11903c2 0x18bc03a85770572) (w 0x7841a0830b0e22 0x4644c486b10cd2 0x19a44c4857283c3 0x78431a80810232))) (q (q (w 0x1a0a08cc1190b9e 0x38441241e1813e 0x7c40d481af08f6 0x18be06c87508ae7) (w 0x1af2341c14309a5 0x21c2c841198232 0x3ce0e680f29313 0xe1c1b688a70dc1)) (q (w 0x262e02e8068914f 0x1f4e39987d3025d 0x36402b847b0df5 0x6bc05581a90ae6) (w 0xc743d545738d72 0x10543dc874b038a 0xc7603a88df0b86 0x1a9a37dc0ff11c9)))))) (q (q (q (q (q (w 0x2f41bc8377048a 0x127c18e807f00f2 0xc2c19b8119022a 0x7860f080a6863b) (w 0x78c04f86f90a15 0x78c0d780a7018a 0xc2c190834b022a 0x19d437d858e8f57)) (q (w 0x824285857902d6 0x78c0438983031e 0x127c05e8243022a 0xc8c19087ab0232) (w 0x1c2a33ac31d0616 0x1ae42c2470b813e 0x19040c586448f57 0x1f1c25b84211212))) (q (q (w 0x7140f684bf029a 0x237c31f82610f56 0x63c121849f0616 0x62c04385848317) (w 0xc8412186ab0cea 0x454185831d0646 0x62e08c849f017a 0x145a0f6c70b014d)) (q (w 0xc2c03c807f09de 0x4642db86210d56 0xfdc31542618316 0x1054087862904ea) (w 0x5dc07d83370b3a 0x127c0e28787097e 0x7c2ce431d8bae 0x7840be870b0152)))) (q (q (q (w 0xd2c104831d046e 0x175c30f82610642 0x46408a830b0316 0xb440c18056803f) (w 0x80c0f680a3046e 0x31406c80df0e16 0x62e03a81e3035e 0x7b60f8836d0ae5)) (q (w 0x62e03a818b0c92 0x161a130c5031001 0x6bc06280df10d6 0x63c335858685a3) (w 0x1a4a168c2d103ca 0xc2c130831d911a 0x20c42ff44219306 0x23f42c344b7818a))) (q (q (w 0x7543d186f901f6 0xb4425b82610842 0x62e08a801f0316 0x7c40c787f50b09) (w 0x62e00f818b0c92 0x62c30f85f30c65 0x1af400f83750922 0x62e28181d8803f)) (q (w 0x15da0eac25b0ea5 0x1fc28b4261856a 0x1b542c842d180f2 0x108225bc2d10843) (w 0xc8c3b9828512de 0xddc08a8277096e 0xc2c19b82450d56 0x1c4434942858232))))) (q (q (q (q (w 0x4dc098822e896f 0x20cc14880d50122 0xc7c14e8537056a 0x1dcc25b82d10a12) (w 0xc2c03c807f04ee 0x237c122837906ee 0x7c08a81190842 0xcdc14284210d46)) (q (w 0x75208ac1150616 0xad414541378486 0x1d4351898883ab 0x10e426e4115822a) (w 0x127c1a68860850b 0x1af2210c2450616 0x3541ab4115822a 0x14ac47681710c52))) (q (q (w 0x14dc145826f0cae 0x14242bd86ab05f6 0x1e403f82d10732 0xc6427785b7067a) (w 0xdd430286210922 0xc7c1a58323022a 0x7e1858119003e 0x123c47687ad125d)) (q (w 0x14444bf833680f3 0x454302801f0616 0x17c40c5401f8d7a 0x356320869d00ff) (w 0xfc28188bb0b71 0x146c1cd85cd0522 0x2ec286834f056a 0xc8c040807b0106)))) (q (q (q (w 0x7c185824909de 0xd2c08c837706ea 0xc7c18c8491067a 0x1144114403f8616) (w 0x1e1420080bb89ba 0x45624f81cf097e 0x30215ac8230451 0xae42bb40c1875a)) (q (w 0x464121837906ee 0x1dcc0c4842085a3 0x11b21abc2590486 0x23fc0cc81cb0182) (w 0x30638e86d90e72 0x2f41bb8357066d 0x116a0ccc30b093e 0x66401f43578872))) (q (q (w 0xddc0608119003e 0x2f401f824306f2 0xc2c00f8119093e 0x2f4168803e817b) (w 0xc2c3b98336817b 0x1ec01f83770486 0x7c08c80bd0db2 0xfe4118356803f)) (q (w 0x7f200fc01f0d79 0x52a05ec5470aae 0x256c34640c183ee 0x100c3f9869711da) (w 0x7c30a8407080a 0x1e1a00fc30b0ff2 0x466100874702ee 0x175a0ccc1db0e11))))))) (q (q (q (q (q (q (w 0x1b20fec0c50e56 0x6a43b381db0426 0x198c036c18f0912 0xd2c42442438daa) (w 0x2bc02980a50146 0x167424481b70426 0xeb607f82ba85a3 0x18c40fe830b05a2)) (q (w 0xc2c15d4421803e 0x7f41218420896f 0xf62277c01f00ea 0x146e1fc82f585ea) (w 0x7c318830b0576 0x151e00f86310912 0x12da2abc3f911b5 0x11fc2a384b781fe))) (q (q (w 0x1d40fe824309de 0x144414544ef803e 0xfe41fd82fb0cae 0x13fc1b687eb073a) (w 0x7f412186310c66 0xdd403a84ef003e 0x18ac32b83d089df 0x22cc0db83f901e2)) (q (w 0x13ac276847b085e 0x18d424484f90436 0x151e0fe82430c62 0xb9c0db80fb0331) (w 0x6660c786af091a 0xfe41ea83a11029 0x199c34a87e90d3e 0x3ec3f081b70432)))) (q (q (q (w 0x66424481a903b6 0xb9e00f818f11be 0x15ce31586570db9 0xc2c45983f90575) (w 0x22ca15dc01f0c62 0x7c2a3457b87f6 0x1d4277854786ea 0x90e0fe824289df)) (q (w 0x1af2036c1fd00d9 0xb9c35844ef89de 0x76c07d81b70432 0x1c440cc84890352) (w 0x4620ccc18f003e 0x7c12142e78a0a 0x84c0ed862e8487 0x21c33145f3842e))) (q (q (w 0x6da121c01f0486 0x63c0ed80fb0be6 0x1fa42f845f38912 0x32c06384d50aae) (w 0x155e24485f3024e 0x6dc07f887d0b1d 0x33424482130af2 0x260c42a80d9031e)) (q (w 0x1b404385570ea2 0x7f40cc406d8486 0x120c07d84b08333 0x1624128824f036e) (w 0x17cc3a880d90426 0x155e0438489031e 0x155c301821b10cd 0x90c03681990912))))) (q (q (q (q (w 0x6d4485821280db 0x18ac28882a88333 0xb44319424387f2 0x6c40da85d703e6) (w 0x18a20d8c5d70426 0x18cc3db81090486 0x90e0f98143027e 0x6d40d88635042a)) (q (w 0x1b42eb801f0c62 0x6d632b87908363 0x43a154c65f0c56 0xaa41fc86cb02c2) (w 0x18c42eb812f0b3a 0xb460c9801f00da 0xfe4314865f0ae5 0x50c09f81090f6e))) (q (q (w 0x18c424481b705a2 0x6c60d8806d003e 0x6cc39984210c65 0x1b42eb81b101f6) (w 0x10bc2b986288363 0x1fac43683f907f6 0x90c2eb81f509e6 0x18c424481b70326)) (q (w 0x151c35e41f5803e 0x23a0d8c1b10487 0x6662eb83190332 0x108609f88fd011d) (w 0xc640cc81b705a2 0x6c400f86310912 0x66603684b700da 0xc640fa84210429)))) (q (q (q (w 0x59c05941f58bae 0x18d41d681f482cf 0x1b418581b10332 0x14c0514199843e) (w 0x175c10980af0b3a 0xaa20d8c19900da 0x7c31884890a36 0x6c40db81f588fe)) (q (w 0x7c03686310912 0x6c603684b70486 0x14c054834b0db1 0x6dc10980af011e) (w 0x18c424485d703ea 0x6640d88319003e 0x18d2047c06d09de 0x12dc036808f0576))) (q (q (w 0x175c173408f80da 0x1b4318808f0c3e 0xfe439d406d803e 0x66601e85aa811f) (w 0x17820d8c34b0985 0x17820fac303060a 0x1fa434d4243870a 0x13d41c385828553)) (q (w 0x1d444642bb8952 0xeb6212812e85a3 0x238c3eb876d025d 0x434088815d03ba) (w 0x10860e287b88223 0x44607087150221 0x12de38181f10f89 0xf0c1e080271235)))))) (q (q (q (q (q (w 0x13be21887f2804f 0x11c423a80270355 0x151e20d893688e3 0x5f437c82030e91) (w 0x15ce217880e8aaf 0xc7a2f9c5930c51 0xb7422d431f906e 0x12a43d2462f88be)) (q (w 0x2d43674645890a 0x38423884948cd7 0x122c2fc447187f6 0x15ec34545f98886) (w 0x66c1da457b8d3e 0xad20cdc46d0646 0x9643ae42b583f6 0x19d60e783b5882a))) (q (q (w 0x1d6439246a380da 0x1b404086ab839e 0x1ab435186908d9f 0x5b41ab46d9803e) (w 0x1c0e01c809486af 0x1734040830b0639 0x2a238ac06d0d46 0x84c0578053027e)) (q (w 0x146c087847f036e 0x12242f680ff0af2 0x1cee3ea868b11ea 0x1b42e1875b0696) (w 0x1b6438a86930616 0x87c26a85068db3 0x1d2622187408e2b 0x1abc15488ed1276)))) (q (q (q (w 0xaa600f86d90e2a 0xe9c38ac0ff0a35 0xb9617287538912 0x2428b818908d9) (w 0x2fc476829d0b1e 0xcdc137827104ee 0xc2c24f83ab0faa 0x1b43ad834d069e)) (q (w 0x2fe18582e51142 0x1f541e083a70af5 0x1b3c20981a5019a 0x73c1fd83ab0616) (w 0x2fc2e7806d0102 0xb9600a8718817f 0xaa427c80bf0db1 0x1d4c4a8869c817f))) (q (q (w 0xaa427c80bf0d62 0x73c4b440bf8db2 0x78405780a68553 0xed41a581c503c3) (w 0x232a236c30b0e5a 0x64c37c457b87ee 0x123c07f81b711fa 0x7c2fd89510d36)) (q (w 0x2544482869a8d9f 0x198c367846d0d22 0x13f435785fb0412 0x2fc00f8647003e) (w 0x19043a9873e88db 0x16e4040830b0fd2 0x1b3e28280bf00da 0x1b661a7834d0df9))))) (q (q (q (q (w 0x1262236c6cf08d9 0x1b6c35646cf87f6 0x2fe05f801f08da 0x8ce37c82330fb5) (w 0x1e02236c01f0b95 0xc142d586db816a 0xe6c17683810bc2 0xd2c37cc33d073e)) (q (w 0x73c05f83190eb6 0x7c323846d0d5a 0x17ec3a3472d80da 0x2fc39685fb0aae) (w 0x122438a4557803e 0x1cb61fd87ea8e2b 0x1cb42dc86a30b85 0x1a8e2e680bf0aae))) (q (q (w 0x1d6c1a589550e75 0x1cb403680810616 0x1cfc35180bf0aae 0x155c05f830b0e5a) (w 0x1cee03686a30102 0xc7239fc95700d9 0x1cec18ec30b0e5a 0x2fc03686a30102)) (q (w 0xfec24a46a38aae 0x23c2f881188e77 0x155c35180bf12ba 0x146e243851a8eb3) (w 0x1d6439685ed05cd 0xb9e05f85570d46 0x1732351c3fb0935 0x2fc18e475985ce)))) (q (q (q (w 0x1d6404082e70aae 0x1eb430540bf80da 0xc8412a857685cf 0x73406b431d8646) (w 0x4ba2abc1a10346 0x1d660bf857782f2 0x1abc1bc83770639 0x198425a830b09ea)) (q (w 0x11b400f80bf0102 0x5c4117431d80da 0xc7618e86bc8ee7 0x122c222821d0ef9) (w 0x1b861b686e08d7b 0xe7a3bec73f08d9 0x71437c4781867a 0xe042f0842309a6))) (q (q (w 0xc7418c85d9070a 0xdb43be869108da 0x2fa18ec01f017e 0xc7432385fb0316) (w 0xc643bb446d803e 0x2fc27f846c8efb 0x1e960b987a88f47 0x23c2e1893f0b89)) (q (w 0x2043d1846d0e5a 0x23c2e247ab80da 0x1cb444685c28f6f 0x117a3ebc30b0f8b) (w 0x255c34547db844e 0x1e8c236872d011e 0x1e8c3d587d700da 0xc7a3d5c7e908da)))))))) (q (q (q (q (q (q (q (w 0x9641d1819b093a 0x1cb439e419b8616 0xc2c3e287b70336 0x223439684e0863f) (w 0x1eac18f80810616 0x1b405f846d0f46 0x66c39685ec817f 0xc7e3d1806d03b2)) (q (w 0xc7c3f5819b0dcd 0x66e3d1806d0922 0x66c04784b501a9 0x57c38240d58f46) (w 0xc7e06a85b48337 0x1e4a39ec4690795 0x7bc09784ad0322 0x2234308419190aa))) (q (q (w 0x1404185849507ea 0x1f5430941ef8102 0x6420f7c30b03de 0x7943d98239041a) (w 0x18142e984950256 0xc7c06a81ef0a02 0x35606a86070912 0x1852095c88d0d19)) (q (w 0xc2c446868d0e76 0x6462e380810a02 0x18520f2c0750529 0x794446868d08e2) (w 0x796280830b0632 0x190c0f281910c59 0x190206ac48901aa 0x13fc24a419187d2)))) (q (q (q (w 0x184a0f2c0d507be 0x140424385f103b2 0x6440f280d507d2 0x35606a81e5090e) (w 0x35400f846d0c31 0x17ec0ec86188323 0x7be28180d503cb 0x642106c44507a9)) (q (w 0x7a0c8c1ef07e6 0x64435081ef87e6 0xfac00f419181aa 0xc7e1048866852b) (w 0x1d02236c0790be1 0x182c03c893b088e 0x1e4e1f4869a8e77 0x122c097809b0419))) (q (q (w 0x6440f78646841b 0xd8426740d581aa 0x70e0e1812e8323 0x25ca1b0c44510d9) (w 0x12b41d647ab8a2a 0x109410981c2875b 0xb1431c41c389a2 0x133c1d684d28f67)) (q (w 0x1ecc26543ad8e66 0x4bc21384d28f67 0x1a0c3b644278e66 0x22e400b4683884a) (w 0x1ede1a3809c8edb 0x1f164aa887f0c21 0x184a3ebc9550c21 0x16d23e2c7c50fd2))))) (q (q (q (q (w 0x25ca3e2c7c50102 0x13fc3e247f382da 0xeb61b683ac8f8b 0x1bd23e2c7c50c09) (w 0x1f1430c46f58866 0x1fe60c789128feb 0x2202400c3ef1079 0xf9c3f2480f89fa)) (q (w 0x1b2624686c88fcb 0x1e222a3c4030a8d 0x101437a47898806 0x91612282e08deb) (w 0x79a170c7fd0a55 0x226c13641e78006 0xc9c165849b0772 0xd94265833b08e6))) (q (q (w 0x14ae27f879d08de 0x9123fdc3e50ff5 0x1ccc0e14245906a 0x1d441dd84d28387) (w 0x12543eb81f106da 0x21621ddc48909fe 0xeec3e247d78606 0xf7c09580be8777)) (q (w 0xc2c27f87eb0e5a 0x2d4455412b8776 0x90e1c082428777 0x1e4c09589050d21) (w 0x3543fa831d12aa 0x18623c9c12b0d42 0x1fd60ca83ef00da 0x9aa09dc13b08b5)))) (q (q (q (w 0xe9c1a281110e62 0x3841ef83e90d36 0x1fd43488619063a 0x3543c986a10632) (w 0x162c22040d58256 0x4ae03a84b68223 0x352135c3030739 0x4ae30c87c50256)) (q (w 0x1faa0ddc4a70375 0x204036831d87be 0x110606a84ff0256 0x11042e3831d017d) (w 0x154218ec12b09fe 0x172a220c17102da 0xc7431880d50102 0x35403a81ec863b))) (q (q (w 0xe6a06ac31d0256 0x352095c35b0702 0xf8c34f40d583de 0xfac31541ed8d2a) (w 0xf8e1f885ec863b 0x832253c477099d 0x854472847f0326 0x354306420d81fe)) (q (w 0x69406985bc896f 0x13fc249458b8d82 0x1cc601c858a8927 0xbb41d2812b10b1) (w 0xcec27f8365073e 0x111c3a083d8874b 0xeb408084d70f27 0x229226bc48f074e)))))) (q (q (q (q (q (w 0x9419747c586e2 0x8ec0bd87048feb 0x12a431186d68477 0x8ac3f9822c8c47) (w 0x1f1c39946d78802 0x12404480aa8e0b 0x2b445c80688fe7 0x205605280ad8142)) (q (w 0x2540248089006a 0x2d41b285970ae2 0x24c06a860d0c0e 0xd9411d876a9063) (w 0x8240f585d30a06 0x12de41884b7012a 0x66e11c819b047d 0x211a25bc4b70b69))) (q (q (w 0x57c097411f823e 0x1dae27f808e82bf 0x20c607f848f1251 0x18e413380890659) (w 0x20c423b847d074e 0x1dac33b83650cc6 0x2242f5483581aa 0x35433b866306ca)) (q (w 0x20f617f8458906f 0x198c024804100cd 0x16ac399817900ba 0xfdc41b81c50db6) (w 0x1dac32385fb106a 0xe9c2f386b6906b 0x198c418808908ee 0xf6a35bc3650ed6)))) (q (q (q (w 0xa7c3cc844d0e82 0x134444d842b072e 0x10423b847d074e 0x16ac33188311202) (w 0xd9407f86b70db6 0x3543b584f50cee 0xe5c3cc87328d6f 0x20c4020847d1136)) (q (w 0x71436d85ab0cc6 0x19dc1b285fb0d6e 0x11f606a876b0c8e 0x2ac26880231241) (w 0x13461b280890bce 0x1dac1fb86770cc6 0x2240f346b781aa 0x16ac3318041106f))) (q (q (w 0x11f435b81c50db6 0x1dac323867706ca 0x124a23ec83501aa 0x12da249c48707f2) (w 0x1404047447d88fa 0x1adc2fd818a8d6f 0x100223ec4b708fa 0x38c3bf440182e2)) (q (w 0xb9c1ea46b7874e 0x42c04f857685cf 0x79c02480250152 0x167c2f285811202) (w 0x16bc41b85888aef 0x944126860a906b 0x211c35b84d0908f 0x32c09382e69093))))) (q (q (q (q (w 0x232a173c0ff091e 0x2166423821301b6 0xdb407f88490aed 0xf6c0b087328aef) (w 0x33419b810b04de 0x7140d081a508d6 0x35404a80350aee 0x24c05a82e701fe)) (q (w 0x20dc2cc41618c2e 0x25405a859d006a 0xb9e31283650126 0xf6a0b0c0d502c2) (w 0x9bc143816b1006 0x11ac06683370216 0x13440e281a1034a 0xd435b863f07da))) (q (q (w 0x18ec07f80950b0a 0x188c1b0410b81aa 0xd941b0c4f50dc2 0x584085861e87b7) (w 0x2b2085c4b708fa 0x5342de40ad8092 0x2b405481c50e66 0xd401d80390092)) (q (w 0xeec2cf80950b02 0x19cc2f2866f0d82 0x2a61b683f70c9a 0x56a0b0c9730b15) (w 0x1640b0816d0872 0x143c2a1851f01f2 0x175446740598a2a 0x6841378287044e)))) (q (q (q (w 0x1641898189066e 0x162a07cc2e30792 0x25820adc1fb0446 0x56c02c80f90312) (w 0x586171803b0072 0x120c01c815b0ba9 0x93c2b78579049a 0x534398447d84a2)) (q (w 0x71439985a30b4e 0x11f404484d103ce 0xd405a80ff091e 0x17d40b085ec88fb) (w 0x24c05a80950792 0x15e401c80f882c3 0x88c00684d10ade 0x6140d081a3038a))) (q (q (w 0xd441a816108fa 0x24c04a88a3016a 0xfdc1b686170152 0x35425b80ff07be) (w 0x8ac200822e801b 0x35400682e68153 0x166a006c10b096e 0xd401e808903ce)) (q (w 0x18ec1b280950b0a 0xbfc15f410b81aa 0x20f20b0c41704ae 0x79e483829d082e) (w 0x34c2f7825d0e01 0x16f421c81e681a7 0x6940c480d10a2e 0x20042b5425d8342))))))) (q (q (q (q (q (q (w 0xafe19a865b0622 0x42a173c2c104d9 0x62a006c4b7001a 0x12dc247800d063e) (w 0x62414287aa801b 0x6940d1822308ca 0x2a408989728217 0x44e28a80a98dae)) (q (w 0x15444848245121d 0x1f9c21c8417075e 0x9161f988c70602 0x7140e3822701f2) (w 0x34c0ad810b04ba 0x3e617183f30d82 0x10062aa8535016d 0xce419b83771002))) (q (q (w 0x16ec07c8277006e 0x14a404e403785c6 0x1cc2988335068e 0x91402c80b70626) (w 0x9740cb81c7044e 0xb8c2dd815b0216 0x1661f980d30d82 0xddc40083010801)) (q (w 0x9dc19c8337051e 0x24142e1803700b2 0x171c2dd83c905c6 0x3542df836501fe) (w 0xcd201bc7ff07e6 0xc4c0c480730f6e 0xb8c12e8515038e 0x1661f980d30a5e)))) (q (q (q (w 0xcdc1bb88010acd 0x170c02c82770672 0x16ec17180a9120a 0x342db80370b8e) (w 0x16e425a8987096e 0x89c4674037801a 0x61c0d04059838a 0xf7423f88e481f3)) (q (w 0x83c137842f03ee 0x123c19a83390dd6 0xdc2d9818a8217 0x172a01bc4b7001a) (w 0x12dc00680370ed6 0x18d42eb88a6801b 0x56e18188e0806f 0x124c2fd83610d5d))) (q (q (w 0x22e4136419786ca 0x91616082eb060e 0x26c42982ef07b9 0xe740f982c1048a) (w 0x11e4255832d0bd6 0x17ac3d981df08ee 0x123c122c365073a 0xf6417587408583)) (q (w 0xe9c23784ad0136 0x1adc33142eb87ee 0xe9c418434787ee 0x11f61f984588803) (w 0xd1c23e842f07ad 0x132c20981df0136 0xe7417d82eb099e 0xfdc1b283a70d06))))) (q (q (q (q (w 0xdd400680750582 0x1274428893085d7 0xb4c058434788ee 0xd1c265863905a7) (w 0x17ac0f981df0136 0x26e03a83650582 0x24ec137842f0dd9 0x3404d81df91da)) (q (w 0xd942f5409b85d6 0x7cc2e9870483e7 0x7ce1b2858308f6 0xe7405587d700ad) (w 0x15e1b2888b084a 0xb062e987c70759 0x120416042eb88f6 0xb0406484d687af))) (q (q (w 0x132c1eb832d0772 0x7cc1b2807505d6 0x7ce006837500ea 0x174c39981010215) (w 0x1d41b285eb0583 0xbac16084ce87af 0xabc12542c186ca 0xf5a132c26904ca)) (q (w 0x26c00681f30582 0x1e0416380b08137 0x17641c2838111c2 0x1d404d836d01aa) (w 0x1e3c148409b801a 0x182a0f9c2fb072e 0xa3c129826f1246 0x94c49142af8522)))) (q (q (q (w 0x145c13b8831051a 0xb0615782ff053a 0xa4414782570d4d 0x25c01c8514858f) (w 0x9b449042eb8152 0x179c05580551186 0x15639987d309a2 0x16c07b82770065)) (q (w 0xa7429085450a2e 0x1e642d182c705fe 0x89426e4033829a 0x16e20484050ffa) (w 0x1a34420828908f9 0x14540548403080a 0x1dc03e80970072 0xa261f980f79146))) (q (q (w 0x5e43e1842f03cd 0xf401c859b0a2e 0x92a0f3c6430c6e 0xcc240832d003a) (w 0xce1e480550f8e 0x145c24182770f91 0xbfc053829d098e 0x17b443382c7015e)) (q (w 0x7cc01980c90196 0x24405a805b1146 0xdb403b807d0512 0xfcc1bc8377091e) (w 0xca02dc075120a 0x79c0f982c70602 0x176c321863f00aa 0x24141f9805b0c6e)))))) (q (q (q (q (q (w 0x1dc03e837706f2 0x42c03a80ff06da 0xe4089403381fe 0xcc04d405b8122) (w 0x2843b64033801a 0x1740bc80b30cc6 0xb3419740af842e 0xe441c7824300d6)) (q (w 0x2be02e8179015e 0x154057866b0b55 0x24142fd836d00ea 0x26c00680330c8e) (w 0x11fc3c986ca8067 0x26e24781010f8e 0x2ac19680530495 0x70c39987d308f2))) (q (q (w 0xcb4134824a80a7 0x14e02987c70902 0x14c1ff809b00a9 0xdb403a85d300a7) (w 0xb1a019c033001a 0xbec33780f70122 0xdd41bb8399120a 0x19cc326807700fa)) (q (w 0x19ba04dc2e307e6 0xb8c04d81df057e 0x193433b807d067a 0x3406a836d0ce6) (w 0x354019863b0c1a 0x123c18f81d88067 0xbcc17b83d28137 0x99413483b900ae)))) (q (q (q (w 0x12ac19682c90bd6 0x1f1426784a708f2 0x123c04d81eb06e2 0x15e019800d00ea) (w 0x7ac30685e50401 0x15e01980d500ae 0x52436182030475 0x15a04dc1eb0156)) (q (w 0x98a019c0330a06 0x1242c040578aba 0x241412240af8156 0xb4c2654113891e) (w 0x44c1ba86d1068e 0x354312836501fe 0xcc00680750c0a 0x17400b859c8227))) (q (q (w 0x2d40f9859902f2 0x21ba0e1c0750122 0xc0c18280a110a6 0x1743cc80b3072e) (w 0x25c01a803d0b32 0x241402a82170386 0x70e03a85d706ca 0x1b4443782cd0161)) (q (w 0x1d41f981c3071e 0x14c06a862506ca 0x1894006807506ca 0x18c430f85d701aa) (w 0x782058c1130066 0xdc40f585d700ea 0x2482089c0d50c4a 0x140c20684cf0136))))) (q (q (q (q (w 0x181204dc37103d6 0x2c4019800d0226 0x12ac18a872e8067 0x140c0cd40b186e2) (w 0x1dac019411383d6 0xcec456864e8337 0x3403a81c389fe 0x66c06a860d0066)) (q (w 0x6460c888e08067 0xcb42b582531081 0xc24188880104e2 0xdd419a83390cb6) (w 0xfdc2708245117a 0x1fda0cdc37107be 0x9bc14182c111da 0xdd419a83390622))) (q (q (w 0xabc17d82fd055a 0xdc40cb83f3117a 0x16220cdc48f0336 0x5e402e81f3002e) (w 0x13d430185af00aa 0x77e1fb83df06e2 0x144160833f1019 0x1f0c03582fd088e)) (q (w 0x5e402e82af03e6 0x180c35485af04be 0x65c27a83f3117a 0x66c0ef80ff06e2) (w 0x14e1b8805280d7 0x1d402986170c05 0x24405a806b001a 0x1dc03e803300ea)))) (q (q (q (w 0x4742b5406b801a 0x7fc188880104e2 0x5b42ac83350672 0x8bc11580010a1e) (w 0x7141ba84e11146 0xdc424785eb048a 0x208ec3f70003 0x601c811d0802)) (q (w 0x42e983db0c39 0x9b41974001812e 0x19c1cb83050092 0x1540bc805d0f32) (w 0x241427a860306e2 0xd401e861d0b5e 0x1ac00084f5012e 0x1dc03e803300ea))) (q (q (w 0xf6c3254001801a 0x601980010bb6 0x427b86030135 0x6006803300ea) (w 0x433d833d0821 0x70c000c03301aa 0x14fa035c00d00ea 0x174a04dc4430716)) (q (w 0xb3c0c8411d8a36 0x179435e809b0e66 0x1ac33d84f30952 0x6000803301aa) (w 0x60008033006d 0x89426c878908b5 0x19c1fb03f2 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398051865),(2,119860593524869),(3,9664757776),(6,1139537711398051860),(8,247607957346947703477347958790),(11,936845489248256133),(15,66527433515093),(19,8560320698774942154901),(21,7231862348606625349765),(22,161631296610313),(25,21103604053776922500699940895507079201),(31,572024230133956655),(41,76473708716134478424326292),(42,76472970796831934543839380),(43,14315123807345938309124),(44,626473225859164144200652922913),(45,21103644531931258745119282851337019396),(54,761165517469425716),(60,1144041314314469545),(63,1139537162515325030),(71,140754200354985),(84,14905541226988472541216),(86,85221883052165),(87,8117522258917231566932),(88,139103120875733),(93,4686022493804511608892),(94,3910998008641085620268),(95,761166618121920597),(96,106115489062961),(97,16913375373),(103,563017031013433421),(105,468429890140667909),(106,16979255381),(107,1315106069726666756),(114,12148121733),(116,8707908163811694452869),(118,71335183677961894102401192),(119,8412530547011919970436),(121,454899300049502253),(122,3910970977696532979718),(123,37885574045502690928300581343480455189),(124,32989308690452),(130,103915861745684),(133,1040422781911285847),(135,1044931881915957381),(136,311994441502579288907440308268),(137,139102986444962),(138,14905541237436584566837),(140,140750441750690),(142,1121523315976224931),(143,4649056922773817245740),(148,69825901404247),(149,140754468692184),(150,563016480787832917),(151,102266259734690),(155,32039855016569794759639046),(157,495453137709432877),(162,68916557090809215412502669),(163,9298203974172413624516),(164,130306893258900),(165,106115624304689),(167,57179973738535),(169,31435871794158843363450912),(171,35738289143853),(173,8043735294171023548500),(175,860289795288826018),(176,55531511848972),(179,1076486769678467226),(192,869296994543485073),(197,139101174309026),(198,486445939729899537),(204,1116971880478351369),(216,121504424362044),(218,69519875951160853512511540),(221,4685752250888431747098),(223,9298023808193998979227),(224,1157563659545428159),(225,1139547610426286228),(234,468425493705179204),(235,140200685936802),(236,1153060605781156002),(237,103915996954786),(238,1139514621721690274),(242,1153060609472340088),(244,563000534983155748),(246,9371981942711529709673),(247,8120885333),(249,77681601437013986205564936),(250,1117012568382251128),(254,10939957300),(257,106115691282594),(258,792729751416569992),(262,9408884439710558396578),(263,69825297276990),(265,12819202210),(266,140200551743650),(280,90718098726997),(281,77682560577616235778588834),(288,1081411),(292,5704802357),(293,13221773444),(294,13355991172),(295,14161297540),(296,1859716),(302,1416241617112281731395045071988148428433571844),(303,9335043388883439091857),(304,37480611536681379645997122),(305,11953940565911115702276),(306,1031444175731146949),(309,1153043565163176081),(320,1827015),(322,69827176153135),(329,224308828561485),(330,66527366406229),(334,15053020595190753755202),(336,13758644356),(337,468429893160902701),(338,13892862084),(340,4612140928723359014937),(341,14698168452),(342,140752388268240),(346,572024227247915055),(349,140204712952028),(351,32040260885476761422807044),(355,144297005587169337887797071298041693143044),(360,81920394960978),(368,4575260956874259316784),(369,8523538511),(370,3136216737647807332357),(371,125358352932996),(372,140750441693329),(373,2576128482901764983538917266571268),(374,140752254075087),(378,1108013067185963174),(380,170158797597617918186886011465999340421166),(395,14631469267),(398,1035926878462746676),(399,16510361763),(405,8412688192243149996164),(417,52232909922324),(418,1040457421158785193),(420,1126021967331868826),(427,572016533283807279),(432,1148557008704340130),(466,139104932765864),(468,15436906723),(470,1153060608197116066),(474,563007134804647996),(477,35735805788177),(493,1148557008704282786),(497,125355265302633),(517,2150158270771006118245676664365100),(519,2150158270771006118243477641109550),(527,563007134804754509),(528,103912238432357),(531,77380587498742194661343394),(532,138554371768492),(533,130307430383788),(534,138554371571884),(544,1842030526073356337),(548,139654017630414),(549,131407076245678),(550,139654017433774),(566,9371977409427974414438),(568,9445854487954815623337),(587,139104933036248),(600,1148555905367113890),(601,1144052860663316666),(616,1139536064346030213),(621,572024230133956687),(625,69827377815646),(627,2576175541549732102269993134604348),(630,1153061708313116862),(631,572014334193713239),(644,1751936540138848260),(645,12953551024),(646,1769950938648330244),(647,1787965337157812228),(648,1026919676791791668),(649,1751958533056086060),(650,1823994134176776196),(651,1842008532686258180),(652,486445941139333188),(654,3318029),(658,3252501),(659,3318037),(661,16980582613),(662,554003234286264358),(663,3318043),(668,3219749),(669,3252517),(670,468430992672546863),(672,3285287),(675,37782953658532082238308398),(676,14352044320389790793794),(677,1783483730447679532),(678,14499618272979467206722),(679,1819512527466643500),(680,1842030525603495980),(681,3285297),(683,88255274473445787856699396),(685,9224493560170953719986),(687,3219781),(688,3252549),(689,3318085),(691,14942340130748496445506),(692,15053034108739421585474),(693,14610298737421724516418),(694,3318109),(695,1081451),(696,1376388),(697,131407545172048),(700,15301902436),(701,1040457419346706568),(702,38085074455495893286748226),(704,14228160596),(706,12885983296),(707,16912515196),(708,17046732926),(709,2150185501824687082370019671310342),(710,1081430),(711,15436120166),(712,1081368),(713,69825901404230),(714,1031448572636463213),(718,12080676916),(724,314474552821487180411505754172),(728,68726255263761),(734,2150098844208105591415719610859524),(740,119989023840511190087385094),(744,57180980633648),(746,9261305965378909757502),(750,8412530547011919970441),(752,1117012568181407864),(753,563007134804615245),(755,1067478470777864340),(761,8412526015370383376436),(763,1044962122311188646),(764,1148557008704356559),(766,32039965719555534293139522),(768,5839044627),(773,1044962122311188649),(779,2089213),(791,59380607868976),(802,1153061709319971006),(809,6912925715),(810,138553766772803),(811,1035926876180766772),(813,1787980734951604228),(814,572025878461669447),(815,1035926878865449012),(817,16644079736),(819,1144039658134085701),(821,4362280977),(826,4612154448319676424245),(839,68725584339004),(844,68726725025851),(849,1153058409174204585),(853,563009331411722260),(857,56631157776466),(858,1139548160517644476),(860,103366241099909),(861,69827377741886),(863,563009333223923780),(866,382838957635182617),(867,47834460495897),(868,9408965508355497230498),(869,1071984270166614182),(870,69827176489022),(871,1121531562515169449),(873,6308945971),(874,99517144924293),(876,2535563671855448907461402672087084),(877,35738154639377),(878,495453140528439366),(879,12950091770787864870978),(881,544996034964226096),(882,54432134520902),(883,1049444274347475008),(884,69827377872990),(887,14647106646730057334788),(888,69827377872958),(889,69827377815614),(890,33551491928950896100589612),(891,135802303979668),(892,633900261632453029285448876057),(893,127006345150633),(894,262470492037476332793191841836),(895,17181909208),(897,1677885447),(899,69825901346878),(900,12617949332),(901,7121289983751175291035),(902,125352446599192),(903,1071984270166769833),(904,16980025492),(905,16980287669),(906,136904701657257),(907,9335052421375286984858),(908,382843355748802580),(909,17114800344),(910,69827377725500),(911,108308875313222),(912,9445881522749001547998),(913,1026919679208005684),(914,563017030878896181),(915,563007134804443172),(916,103912238432364),(917,12148048020),(918,140754200338601),(921,139100905914530),(922,4612154448320146350157),(923,16980025477),(924,69827377856604),(925,9371990951566964965545),(926,495453140528185395),(927,6235467926806251347993),(928,1687751),(929,562985691106377760),(930,68727664549933),(931,140750441808034),(932,140203773452487),(933,68727664844892),(934,69827377799260),(935,17114833077),(936,12617949348),(937,136904701681833),(938,8412526014272146997300),(939,120958897053836),(940,837766848812695697),(941,4612100396326712680473),(942,4612172464368527114300),(943,37782916828106975730901013),(944,68725651431484),(945,140202498285778),(946,35738288914449),(947,99517749108884),(948,382835108740366361),(951,69825297104947),(952,106115624206397),(953,35738154803232),(954,414379000178581529),(955,1153057858948661460),(956,1148553160883396798),(957,9999482905),(958,1153057858948661333),(959,8560320698775009263749),(961,563000534983155732),(962,68727664451629),(963,106115557081250),(965,1044961022799618212),(966,17114136700),(968,495453140528324678),(970,69825901404198),(971,57179302404104),(972,936844941103079560),(973,69827176489054),(974,140754200477909),(975,136905708183745),(976,631419243840446821342454792354),(977,9482387620504831451221),(978,69825901109265),(979,495453140528439334),(980,69825900970001),(982,139654017376430),(983,990895283725705364),(984,468430991934406694),(986,1144039658134380649),(988,68727664844860),(989,563007134804508708),(990,136904701681880),(991,17114341538),(992,1153061707239137442),(997,6912983127),(998,139105000169660),(999,140200686010534),(1000,103366240837765),(1002,6912925778),(1004,57179168186376),(1005,3984965138267337367585),(1006,495453140528324646),(1007,1031423832416747653),(1008,135255970693295),(1009,1135032458745421929),(1010,572023680378134576),(1011,66527701630993),(1012,6912925781),(1013,17181909224),(1014,14647012061239996260373),(1015,563009333223759925),(1016,544757998046166471821327204422),(1017,990909028627521669),(1018,8117540287062857785477),(1020,117110136447109),(1021,60480052568151),(1022,7181500464),(1026,8117540287063797440645),(1027,69825968529475),(1028,1026940575633997924),(1029,981897982156210240),(1030,1144034165945630846),(1031,140204511772865),(1032,7181500496),(1033,1148555359101272242),(1034,8117234004901042913413),(1035,16912310332),(1036,69827377799228),(1037,9298185950421410545724),(1038,8412706206641659805877),(1039,8389484636),(1040,68725651284027),(1041,69827176046639),(1042,76473782489603824013181073),(1043,58830852235300),(1044,563000535318634528),(1045,4612172464368527310916),(1046,9371513495230343659596),(1047,486445941273698372),(1049,468429892825489444),(1052,572025876515348512),(1053,1613989),(1055,990909030104334517),(1057,69826370846779),(1058,119860593524822),(1059,1044962118485688452),(1061,59380607868999),(1062,14295728309),(1063,14295769269),(1066,12617949347),(1067,106115020128404),(1068,8560329686729857712264),(1069,936845491261546636),(1070,959366238379032738),(1071,1842000837849948164),(1073,468430992672694351),(1074,7674710322558383751232),(1075,16510337187),(1076,572025879065829424),(1080,563007134804508732),(1081,4612154448318535573557),(1082,125355600846953),(1083,6913015887),(1084,126455112474729),(1085,1121526065091354820),(1087,140754200355045),(1089,262471701406067351385574752260),(1090,7121298999747663904913),(1091,1153061707239112815),(1092,57179168251921),(1094,55531042127892),(1095,57179302469649),(1096,125906229543045),(1097,3984965149813551693844),(1098,59380540940324),(1099,68726389776420),(1100,1153061709118423233),(1101,990910679573217413),(1102,66527702065219),(1103,14905446625006944878609),(1105,712771),(1107,140204712976546),(1108,77380587633858430155210914),(1110,1153058409308528856),(1111,135252682383526),(1112,1076417492459208774),(1113,17114800360),(1114,8523669571),(1115,6308945987),(1119,1148538865957093530),(1120,1153061706366836926),(1121,139105000063164),(1122,122060287901901),(1123,60480119382033),(1124,562985691106394148),(1126,16712007896),(1128,572025878931316789),(1129,140204713017557),(1130,97311141642300),(1131,981897982156111924),(1132,544996034964373574),(1133,76775866388575340004229286),(1134,67),(1135,125906229469332),(1136,981901280825409620),(1138,127006345150630),(1139,67623992074276),(1140,1148544911525953705),(1141,257522661627091300586346299396),(1143,563017030610559046),(1144,117110136520868),(1145,14295670948),(1147,119860593524760),(1148,140204712812734),(1149,1035947774888738918),(1153,15906668685),(1154,15504023721),(1155,69826371084375),(1156,2576128491667288936085707345477676),(1158,38085074455497542554189890),(1160,121504558719036),(1162,140203236147366),(1163,116010624778388),(1164,490949539357368390),(1166,122604070322279),(1167,140754602918104),(1169,1022438075987951764),(1170,131398888128592),(1171,147019596890410258641206522568857549652012),(1173,12876304794493026664514),(1174,136904701575337),(1177,468430991934488644),(1178,60480119693399),(1180,69827377856572),(1181,130857387729065),(1182,495453140528324659),(1184,562985691710398512),(1185,17114341545),(1186,860256252667011120),(1187,572014334193623110),(1188,68726725238869),(1189,120958896783493),(1190,17114341539),(1191,17181958394),(1192,69825968529495),(1193,8523669591),(1196,16712007873),(1198,563007134938996821),(1199,495453140528382039),(1201,382843355748802585),(1202,17614096554156082120614521895129235460),(1203,247613398103503846055725809668),(1204,454910295635566617),(1205,21103644603738431038246131261432184836),(1206,69825901322327),(1208,69826370871355),(1209,14905446628856040955950),(1210,17614197983535865760865219207527497748),(1211,468418346409402375),(1212,68726725271643),(1213,68726724976693),(1214,69825901346903),(1215,8449419526606472929332),(1216,12953387134),(1217,125906699329705),(1218,140754602696892),(1220,12147925016),(1221,936844939492425864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e42d9818b0b69 0x1ae1808976806f 0x14242998277016e 0x16ec04285230a4a) (w 0x5a40e288d48137 0x10ac03084471186 0x6ea030c12111ee 0xac42b3890912e6)) (q (w 0x53410b85d500c2 0x170c02a803301e6 0x2c402980ff120a 0xcdc1ba837704de) (w 0xc4c0c48071066a 0x16cc2dd800d00ea 0x3542df83650b8e 0x172c2e782e307e6))) (q (q (w 0xcd2030c0010b6e 0x1534038c3770622 0x1f6417f80b70a62 0x26c009800b0522) (w 0x16ec00680d500c2 0x173c17183f30b8e 0x16e2030c0010b96 0xd942d980610226)) (q (w 0x18600080d50b7e 0x3cc22f8173008d 0x170c17f8161082e 0x14c482856706aa) (w 0xc4c0c4833506ee 0x16cc2dd8075010a 0x149c28e82e307e6 0x173c2e380a90ada)))) (q (q (q (w 0x16fc2e584b500c2 0x400685b701aa 0xbfc0388566808f 0x11c009800b0522) (w 0xb8c1f985bb001a 0x173c03085c70152 0xdc00085b70b96 0x70c2df400b8002)) (q (w 0x34005807501aa 0x16cc1ed400b8002 0x2c06a80010b7e 0x2e18a83268003) (w 0x6da006c8870f21 0x22a2009c4730902 0xaea01bc4a9043a 0xe0c2fc404786ca))) (q (q (w 0x18618b848280a7 0x47a042c8550bad 0x514055409b82b2 0x179c35a40a9903a) (w 0x9ec36e40b786e2 0x143c29940f38866 0x586284855c828b 0x98a0c8c271057d)) (q (w 0x65e147828b001e 0xf2a022c0450155 0x17120cdc4670662 0xf9c2e241bb8002) (w 0x77e25a878c8387 0x9d40ef89470c39 0x23e20efc61307e6 0x14f20f0c4f5006e))))) (q (q (q (q (w 0xc543b141e788d2 0x7fe094864a83d7 0x23aa100c27f0671 0x1e4211dc2750ca6) (w 0x1504016424384fe 0xdf417f857f051e 0x119c18883cf0afa 0x10cc13a87cb0faa)) (q (w 0x1aa449a802d886a 0x9164a886170cd2 0x1e4412384050059 0x912016c2750faa) (w 0x91e2e2824587e6 0x1fe122807f03bd 0x11e12280470d3d 0xbfc0b888431211))) (q (q (w 0xcc163822908a6 0xafc048814d06ee 0x1dc03e80f700aa 0xb8c1b285f100ea) (w 0x1fc32086590d2e 0x91c122868b008e 0x25401c825c8067 0x1a5c171803301a6)) (q (w 0x91434580470cb2 0x13442c74033848e 0xce1228033038a 0x22c05b84791039) (w 0xcc315836503e2 0xbbc47d4033848a 0xdc3b184ed073a 0x13d42f881e1070e)))) (q (q (q (w 0xd9401988d30846 0xde122869f048a 0x11e03e807705d5 0x112417783850559) (w 0x85c02e817902d2 0x163a02ac3ad01f6 0x97c02e8179002e 0x2442d2805503e6)) (q (w 0x196403a8047016a 0x13541b285f10d2e 0x5a41818448808f 0x85c02e81790f32) (w 0x1fcc2c7405581f6 0x169401a80550e66 0x17c402383bb012a 0xcc0ef84d506ca))) (q (q (w 0x91c03f8641006e 0x1c4c3154033848a 0xce1f982450066 0xce201bc183046d) (w 0x401940478322 0x3fc24788ae8067 0xce389803280ab 0x190a03fc52b0c31)) (q (w 0x236205bc62d0e4a 0x12fa069c407080a 0x104c39240f78a8e 0xe041ac83988323) (w 0x218c16d86e483bf 0x7ce1c387c083c3 0x964114c3e5105d 0xcc31e42458cfa)))))) (q (q (q (q (q (w 0x12443bb42478c76 0x189a12ec0b106b6 0x1832136c62501aa 0x9fe06a827b8066) (w 0xa2601980d50b01 0x140c2f481d90c1d 0xac60ec860c855f 0x122424b833b063e)) (q (w 0x3540f2c50303ca 0x76413f42bb855e 0x35415d80330bca 0xac20ecc503055e) (w 0xcc0f2427f8a06 0x14ac2fd41e584fe 0x7960f285e50066 0x17a430683650225))) (q (q (w 0x17a40c5411383ca 0x44e08981e504ff 0x9fa0f2c259105d 0x183a089c11301aa) (w 0x44c30c427f81aa 0xc8c20985188227 0xac64b181c509a6 0x179213fc27f0c19)) (q (w 0x7aa15dc5e901aa 0xfa449941eb86be 0x7440e48908857f 0x20a4410854a8583) (w 0x9761c0825c8593 0xb3625184a10a8d 0x86c006c3870019 0x19bc13a83e509f2)))) (q (q (q (w 0x8e63c38238859f 0xb3c338808f0c19 0x4a433842cf89f2 0xb3e167867b0cde) (w 0x167c42c80410b01 0x11fc31d81b70cd6 0x3fc04787150a0a 0x12242f282cf07f2)) (q (w 0xf1a167c60d0b7e 0x68406684650322 0x9b20c8c1cf034a 0xaea169c6270066) (w 0xfec2b842bb8a56 0xbbe18288c485d7 0xbce06580c705e9 0xc9a17ac3670731))) (q (q (w 0xd0419942f786ce 0xae40ea43138622 0x105422b819683ab 0xc9e15e85fc862b) (w 0x2160e281cf0109 0xcba1a3c6df06f5 0x6c612983af0362 0x15e203dc07b0b91)) (q (w 0x3143c5435592ba 0xdf61e0842d0196 0x32606280c911e1 0xdf21c1c92507b9) (w 0x31606580c50246 0x106c35f412385d6 0x12ec0d0437d84aa 0x123c18f438b88ca))))) (q (q (q (q (w 0x180c094858e863f 0x1e7424284870bd2 0x1cfc2c643918006 0x14141c885e507de) (w 0x15e42e985b30006 0xaec09143918006 0x4721c8c0030722 0xff2063c0c70196)) (q (w 0x65445985e900da 0x32c40c86028197 0x161406485e5010a 0x163c1f083ab0722) (w 0x2162ff8003018e 0xc1c888d10b09 0x17a405f85e48197 0x13e424285f50f3a))) (q (q (w 0x174c063858f07c2 0x167406586030006 0x21600185ff010a 0xc04281230bd9) (w 0x3141f140858576 0x25442c740bf87be 0x7c0648580818b 0x198c2f48289017e)) (q (w 0x219a063c003010a 0x11b2065c21b091a 0x49c05f85d312a2 0x180c24f87b90bda) (w 0x17fc2c281cf0196 0x198c063859d0512 0x198a065c003010a 0x2fe0018085017e)))) (q (q (q (w 0xc09380790ae1 0x127c3dc85ed018a 0xa2405f85ff0c06 0x31600180850cc6) (w 0x4762f8831f0195 0x33c48481550fb9 0x48e21886f309c6 0x3140e981cb023a)) (q (w 0x177c301849f017e 0x17fc063859d0bea 0xc04286630512 0xc2c680cb129a) (w 0x2fe1758146810b 0x211a062c41b0979 0xd3c1be40c787f2 0xf4c0b1844c8197))) (q (q (w 0x1654404411d87b2 0x74c06888e6824f 0xd2c41f41638f0a 0xbae0c788128577) (w 0x163c40483450ae1 0x92c15583e907de 0xc7e04282a1054a 0x1e52063c085018d)) (q (w 0x6dc2bc837d81e2 0x23340e0858907f6 0x14ac19d879d0e36 0x163c244818f0906) (w 0x9440368581018e 0xa841528845049e 0xc7c0ca80850556 0x105443d8808818f))))))) (q (q (q (q (q (q (w 0x31c2b841c18826 0xf140a187ae818f 0x94405f41438292 0xa9442280d50496) (w 0xd5404282ab0542 0x211406a858707d2 0x21415582a1054a 0xedc0ce875c817f)) (q (w 0xfbc0cec259111a 0x70418580c70b3a 0x3542c380bf0b1e 0x92c15282a1108a) (w 0x51a063c0850556 0x163c063880907ea 0x3541258251017e 0xaac15082a5108a))) (q (q (w 0xcec17b40bf810a 0x93c05f8581018f 0x15c205fc0850496 0x49c39241c183ae) (w 0x69423280cd0f72 0x49a0ebc1cf0342 0x6943dc84bf019a 0x11341038236824f)) (q (w 0x3fc24783dd0466 0x934128858f0232 0x21415281c10ae2 0x49c0e281cb0246) (w 0x7042c4849f0f0a 0xcb403a81d71016 0x9042b7825106ce 0x7c2c0824f0496)))) (q (q (q (w 0x2114144858707e6 0x21415582a1054a 0x1f52091c0bf0cc6 0xfcc218879b0336) (w 0xa242c38127893e 0xa9442280bf0cc6 0x66e04282ab0542 0x15e40e0c2bb0e95)) (q (w 0x127c0cd858f068a 0x7c2c0824f0496 0x2114144858707e6 0x21415582a1054a) (w 0x7020cdc0bf0cc6 0xfcc00f8581049e 0xa9442282890b0e 0x2fc33182ab0542))) (q (q (w 0x21412583450af2 0x70424e82ea8383 0x21412782510b1e 0x7062b8819b0b12) (w 0xa9442283f30059 0x198c04282ab0542 0x16740cd81c1017e 0xffa016c5710246)) (q (w 0x2fe1ee83d301fe 0x48e18889790665 0x1f7a0cdc463066d 0x10dc37441c1831e) (w 0x1dc28641d78ba2 0xe8c29e8152840f 0x90627c891e82a7 0x93e18183051019))))) (q (q (q (q (w 0xecc20a852b0d61 0x1a7c34a83df0746 0x11cc1954251925a 0x33404582510932) (w 0x8ea128c0e101be 0x94211dc03b0072 0x1abc31a867b0676 0xa43fa42518c3a)) (q (w 0x1bc17880668513 0xa96244879c8543 0x192a01bc787006d 0xa9635782a50a0a) (w 0x73c35883710155 0x1f5434f42ab838a 0x61423581b701fe 0x122410982ab033e))) (q (q (w 0x162401080db004a 0xa9406686030d12 0x19ec35782510c3a 0xd7c150800484a3) (w 0xd7c00242a586de 0x37c2c442ab86de 0xe9c2fb42bb8c3a 0x36e06d861c85d7)) (q (w 0x153c04f814d025e 0x8401285150146 0x19a435486030012 0x6940e981870312) (w 0x68c2358337005e 0x25406680330d62 0x962c486890c6a 0x28c06d870b0c39)))) (q (q (q (w 0x9403a85890042 0x5342a340258c06 0x12fc19b82df0682 0x11ac0c386d30f0e) (w 0x180c0f4819f08ca 0xcc35880cd0cd2 0x940e286350d12 0x9633d82510576)) (q (w 0xcdc1a082711059 0x1054358402f8da6 0x944344867b0066 0xaf4235802e81b7) (w 0x38431a81cf03d2 0x33406d86950c3a 0x1a2433d80330d62 0xbe12880250c96))) (q (q (w 0x1c940e2884d0c69 0x1ac4232802f097e 0x192c344867b0066 0x18d2017c251004a) (w 0x33401788c90576 0x9432580330d62 0x9633d82510d12 0xbe05281bf0155)) (q (w 0x98a012c0250b9d 0x9a401540db8566 0x4cc09881a48057 0x5ac394823e837f) (w 0x7a624f841510d2 0x235a11fc06d0c09 0x9b2128c3050606 0x18a2136c6330a56)))))) (q (q (q (q (q (w 0x18ac30283fb03d2 0xace4ac850504da 0x10643f281311129 0x8a620a82288263) (w 0xaee31884fb1309 0x1e1c3a381770c09 0x18c427d85d70576 0xbc61f4862a8577)) (q (w 0x8fa17bc3ef0c51 0x21fc312862907de 0xacc24385050f3a 0x189c31882bb0c6a) (w 0xace04f80a2847f 0xaee01d80390a1d 0x189c00f83670c49 0x59e0b384f08617))) (q (q (w 0x1d52185c3f30615 0x5cc3d4862b115a 0xe541a582510b32 0x8fc30f849f0726) (w 0xd74185863104da 0x235c10d88c0847f 0x18d41ca82c306ba 0x15840cb423f847e)) (q (w 0x1bd4371816d0a96 0xbec31686211042 0xfa420d841d067e 0x1c7c00542c3882a) (w 0xfa411f82fb0676 0xc2c16186308617 0x195c31342c38c4a 0xb0e1e482c30617)))) (q (q (q (w 0xc2c313819b0979 0xa2a161c2c30792 0xf2417d86270cae 0x8fc19d800b04a6) (w 0x5c442f423f87d2 0x21dc22f8015053a 0x105444a882f083e 0x1884314831f8746)) (q (w 0xf9c19f82fb0c5a 0x3c01c81608657 0xafc0ea828f032e 0x16dc31386570ca6) (w 0xbec310832b0756 0x8fc31883e70792 0x18c2007c6250586 0x3c319826d05a6))) (q (q (w 0x8fe0e287f2801f 0x235a018c03101e9 0x1e1c3ab426d86c6 0x1c820bdc17b0302) (w 0x12a427588a902ca 0xd64136418189ea 0x96420a889284db 0x81e03e8206857f)) (q (w 0x57a0f0c2d903c1 0x17f209fc1bd027e 0x13416a415f8246 0xcc326404d84ce) (w 0x9c3ef41bd8cca 0x211c2b842c381d6 0x2140c783a70586 0xf0c3bf824a8587))))) (q (q (q (q (w 0x92c075802c8497 0x123c16182f3074e 0x92e00f860e81d7 0xb0e25982a70899) (w 0x706016808d0381 0xf7c125c24b0c19 0x7060e080eb07ee 0x186216ac0870059)) (q (w 0x3ac1fb83f50382 0x16fc06a85c081d7 0x99613283be8383 0x13a216cc3f30c31) (w 0x189a179c4f1071e 0xcae3128631003e 0xd1633b80d50d09 0x1c921aac0010c1d))) (q (q (w 0x2ee0e7849f0176 0xcdc13782830705 0xedc1d984670742 0x118445884f086bf) (w 0xb8c2b34363893a 0xadc48c436f880a 0xdba15bc1d50e72 0x242437483330622)) (q (w 0x564374436f8a9e 0x27c05943718d76 0xdce1b984268707 0x13ba015c0890055) (w 0x22dc32d438f87d2 0x2fe24780be8723 0xb22054c08b0151 0x115418a42c9903e)))) (q (q (q (w 0x11e45b8046862b 0x1a72158c0810561 0x524017439387d6 0x100c05b40c38186) (w 0xe560428214816f 0x2841d0c0050059 0x12841a084c08757 0x18ec0f7863c875b)) (q (w 0xcec12043af8c8e 0xcc338424186ce 0xd0c1a343b781aa 0xf1e16f865c8773) (w 0x1ba2062c2b90189 0x186a15cc2dd05b6 0x5641e8427b84f6 0x36c146415582aa))) (q (q (w 0xfbc3d140db851e 0x1a743f4867885b7 0xb76343861b011e 0x126c35883df128d) (w 0x9d416e833b0e36 0x1a1c30d808f0d3a 0x1240448814811f 0x24b44a9869c85bb)) (q (w 0x13e4358861b0676 0x1a4a1ebc687011e 0x1e8c34e83ef0ea6 0x1a941eb86790fd2) (w 0x23e343808f0c36 0xd221ebc7410239 0x7bc35643498142 0x2840b343dd811e)))))))) (q (q (q (q (q (q (q (w 0x23c3564167895e 0xc34187813687bf 0xcca09bc3250642 0x178c14842838506) (w 0x99c197430f84ae 0x18ac32b85f284cf 0x1814466892d07f6 0x1c6c31a43218676)) (q (w 0xbda190c33b0642 0x181403682f10ea6 0x1b631383210c4a 0x71408c82330a15) (w 0x175c48286290f72 0x3fc31a849f091e 0x16643f9859c85e3 0x1ee42d8834b038a))) (q (q (w 0x18c40f786250e9a 0x1bf217bc49f00da 0x53415b890712e2 0x24ec03c897f085e) (w 0x187c3a282f70c52 0x127c310862d05e2 0x431982e307e6 0x181403686310c6a)) (q (w 0x7407442f18c4e 0x15ec0bf81410086 0xfdc10680dd0212 0x19ac30f404381fe) (w 0x110c13640dd82fa 0x9bc31280bf065a 0xbc4148828f0a22 0xc0403686310e46)))) (q (q (q (w 0x120423f85d70086 0x19ac30f82f111d2 0x7400c85b70b32 0x16da05fc0350082) (w 0x41c0bf859901ba 0x2fc2ce40dd81fe 0x105431940bf81ba 0x18c431382d306be)) (q (w 0x2fc066848f00da 0x10c391862901fe 0x1b431885d705e2 0x111414084f08087) (w 0x11fc0c9812f0f42 0x10c10a86fb08f6 0x3fc178848f0bae 0xc7419540438c0a))) (q (q (w 0x1b431880430632 0x9443d28598817f 0x18941b3839d001e 0x18cc24f862b123a) (w 0x1b431882d30a0e 0x10c05f821f09aa 0xe40b08196801f 0x18b4147831f0076)) (q (w 0x1b431883eb0c42 0x18b4329890d03c2 0x18cc1a0800f0c42 0x189c13a81d505a6) (w 0x1b431883eb017e 0x3762db80430c56 0xd8c260823f0b39 0x166410d862704ea))))) (q (q (q (q (w 0x123405f8625016a 0x18ac1f5800f0c6a 0x16dc03686310086 0x18941b380dd06ea) (w 0xd940c040e9817e 0x118443b82cc8213 0x8bc26084c302da 0x1bf42a882928283)) (q (w 0xbfc37a416182da 0x21dc0b0845f08b6 0x58623084a10972 0x5520c0c62d023d) (w 0x20a441081810616 0xdd4084863301d2 0x18940078635091a 0x18ac1f585d7017e))) (q (q (w 0x37403686310086 0xc542b082c88303 0x106c0c0822d02da 0x18b40a08161097a) (w 0x3a441488210c42 0xfac2eb81090c66 0x37403686310c56 0x18d424683750616)) (q (w 0x10c05f8625001e 0x10c3e5862a801f 0x1f3a007c627001e 0x10bc23d83d101e2) (w 0x82c27688990616 0x187c021862b063a 0x2fe0368631001e 0xc7432f81b50c4d)))) (q (q (q (w 0x1b431880430c56 0xe1c27e80be8087 0x3c30f80430c6a 0x106c3ed84be801f) (w 0xda4422404385fe 0x1fe42c3406d86b6 0x7bc33740bf8066 0x71402240dd8066)) (q (w 0x26403a86db00c6 0x1160b980b5007a 0x18e3c3817b0409 0x19e2074c0490af1) (w 0xb2084c68707ba 0xe041a441418112 0x1a240f7867a82c3 0x21140f788e082f7))) (q (q (w 0x19fc0f786708303 0x786427800e836b 0x74c49c81390349 0x42405f861a8417) (w 0xedc33f40bf8d0e 0x37606e867c841b 0x1b1210ac07d12c9 0x1dc008422d838e)) (q (w 0x10b407640118342 0x51c14f83d6845f 0x51e1fa83a7090e 0xc5c25981b30905) (w 0xa7c153822f024a 0xf4c075833b0e82 0xe9c24383f507aa 0x6cc2ad423f8f7a)))))) (q (q (q (q (q (w 0x8bc09282c3062e 0x474080829f054e 0xfd41d3848707b2 0x8ba080c33b01d6) (w 0x1eb409080ed0596 0xfd41d381470202 0x22cc3de823f01d6 0x1d4c075835507ea)) (q (w 0x6dc23f871481db 0x3fc24384e50203 0x40208ec3f90fd6 0x18fa080c0ff090e) (w 0x486321863d05b6 0x4fc0d3813d0425 0x1eb4305847f010a 0xfe4080811d02ca))) (q (q (w 0x5ac4a28100823b 0xfe43f584ff011e 0x48431d4125801e 0x8cc19d811d024a) (w 0x1fac07f8085090e 0x4761fc80ed119a 0x21408e810f108d 0x1e5a08ec3f901fe)) (q (w 0x49431f859b07de 0xd400c80410ece 0x8cc42c8213049a 0x9bc3f580ff010a) (w 0x40624383f90202 0x214080810f0499 0x1c3c36583f901fe 0xfe407680ff023a)))) (q (q (q (w 0x43e3f9802c8203 0xe7a08ec7030b15 0x8c43954121860a 0x4f608085b4824b) (w 0x20640a3c2410c39 0x1844154860d039e 0x18441f782be82cb 0x4f404080ed0202)) (q (w 0x181c3cf860c8367 0x3b424381650366 0x3ba09ec13d0202 0x23cc1b3808b0512) (w 0x4920b2c18f0676 0x1834308812585aa 0x3b409e800f02ca 0x40413f40ed8202))) (q (q (w 0x23c1d280ed011e 0x19b2076c10101da 0x21c2c04101859e 0x59636d85ae827b) (w 0x215a0d9c4151055 0x99a117c00f0116 0x672002c0050556 0x10540d982bf0636)) (q (w 0xa8c493419d87de 0x8c60e288188367 0x10543ae81b10e4d 0x23414489168363) (w 0xd741d04233900a 0x124183423f86d6 0xd1a052c3ab014a 0x35431e424d894a))))) (q (q (q (q (w 0x49400742518c76 0x76e0ed800e824b 0xd82133c713001d 0x17f2029c05300da) (w 0x152402b406d84e2 0xbb41bf83a080af 0x642136c1210736 0x14140f4419184a6)) (q (w 0x2e1ac800a83d3 0x18720f1c1e3001d 0x7cc2cb816b0f52 0x184c2e982e90e8e) (w 0x11720f9c50501da 0x1f404a427f9046 0x17f43a642818076 0x22e045800e8513))) (q (q (w 0x1e0a149c607039e 0xef4077429f839e 0xcbc11989170932 0x3c194848108e6) (w 0x2cc09f806681df 0x11c1bb828880cf 0x31413b896705c6 0x127c1808889051e)) (q (w 0xa2406d413f87e6 0xe4413b8377056e 0x14c4299855f040e 0xb8c1f9813f0172) (w 0x182404a807d00ee 0x18640f789810c2a 0x25aa09fc60703e6 0x81e15b83390c02)))) (q (q (q (w 0x42119c43904fd 0x1e140e581871032 0x2740394011893e 0xddc198818900ee) (w 0x153c1c8850f0a5e 0xa1c11980110a96 0xe424f8785040e 0x1ce1f982e31146)) (q (w 0x27635280330ce5 0xcf2103c1390fc9 0xc140ad427f89fe 0x7c416a80ae82b7) (w 0x7c61b6800f015f 0x1ccc00c805d00cd 0xb43e68049014a 0xeac255825d0cee))) (q (q (w 0xe5c181838d02b6 0x661b685e5060a 0x641b6827f0739 0x44be86708033) (w 0xdd41c3867b0cda 0x660f881950032 0x25f433880af0001 0xdd41c3867b0cda)) (q (w 0x1f54338406786da 0xc240f881950002 0x56c05087170cda 0xdb400c80670732) (w 0x31417f82908033 0x28606c800e80cf 0x3a057c1a7001d 0x39400740c58356))))))) (q (q (q (q (q (q (w 0x3960d4800e81b3 0x3a0d3c1ad001d 0x1ae400741a9835e 0x21e043800e8357) (w 0x3a046c08d001d 0x63c00740df81be 0x386070800e831f 0x3a073c0e7001d)) (q (w 0x1d4400741ad8e22 0x7c639b800e835f 0x3a12ec72b001d 0x774007427f8fa2) (w 0xa8e3ef800e83bb 0x3a153c6d5001d 0x207400742ab8bba 0xb26384800e8587))) (q (q (w 0x3a166c85d001d 0x237c00742cf9122 0xb6e37b800e85a7 0x3a174c74f001d) (w 0x260c00742f19312 0xc1e238800e85ef 0x6ea02ac055001d 0x2a400741bb832a)) (q (w 0x326064800e8153 0xba000c1950001 0x65405b402f832a 0xb5616a800e816f) (w 0x30a075c0eb001d 0x2fc00740c3832a 0x3e09e800e817f 0x4f6191846b0ed1)))) (q (q (q (w 0x65633b80ed0ce1 0xb9604182e50349 0x1cea185c9430c1d 0x138a18bc3f7074e) (w 0x183c18b867f0772 0x19f406586510d02 0x4241f98081057e 0xafe26a866d055e)) (q (w 0xe40fb87710b79 0xa3c378816b04b6 0x10dc0eb828b0466 0x82c15f82b9078e) (w 0x4243288681093e 0x19b404083f3055e 0x75c185817a83af 0x19f40f182f683af))) (q (q (w 0xabc084866d024a 0x75c2e0425b8c1e 0xfdc30741d784b6 0x19f433f83a704ca) (w 0x24e440c84e30826 0x133420981e484b7 0x6e4411840e83cb 0x24e426d845b12f2)) (q (w 0x127c06786e90de2 0x170c386887084cb 0x65406a867e8517 0x1b6439a86fc832b) (w 0x112a15fc4151292 0x34444b430b8fc2 0x24e41d6832681a3 0x76412343178e3a))))) (q (q (q (q (w 0x16b218dc687048f 0x17fc22e8301006e 0xc6c123864904f6 0xe4c03c87e2806f) (w 0x135412380370c36 0x1e606a83dc806f 0x764123c3190211 0x944123431b806e)) (q (w 0x56401b831b0632 0x7dc0a681fb02a2 0x54623a80c4806f 0x6ba0acc3e912b9) (w 0x119425f41dd83ba 0x1f540758612848f 0x1240a18309005e 0x2242cb8923065a))) (q (q (w 0x181c2b8866b04d2 0x2604128c60f06ce 0x66a18dc61709aa 0x1ee4261825700da) (w 0x25e43f981c50eba 0x19ac2cb8415008e 0x181c304861510ea 0x186c18c84d51302)) (q (w 0x184430c860f0c2e 0xc6c1b385710012 0x7bc2fe40098b6a 0x24e415e86090c2a) (w 0x1ba421e849f0982 0x1b603c827a808f 0x4bc0a682c10671 0xadc1b380a7013e)))) (q (q (q (w 0x174c30a827507d6 0xa4c0d480e70c12 0x1b40e7821f038a 0x18543fd83170c22) (w 0x183437483790c12 0xf3a053c06d03de 0x11c0e880f510f2 0x80419984670622)) (q (w 0x7e405384d904ea 0x1b41e4861503f6 0xc5c15b82c0808f 0xde421f81ef10f2) (w 0x11c35d86f104ea 0x1b430486150792 0x73c07580a8808f 0x29e3098607038a))) (q (q (w 0x29c40c82510c21 0xd9c019861d008e 0x183c2da806d0c0e 0x11c2488008808f) (w 0x1cc09f80968013 0xa044c0821f0c2a 0x16d430781e100da 0xd9c07740098012)) (q (w 0xde40fd80f6808f 0x1e6c4b884dd12da 0x183c0f986070c12 0x3b43098431093e) (w 0x11a036c0090c32 0x181c0368293039e 0x2430c833b03e6 0x2403f4047828e)))))) (q (q (q (q (q (w 0x1b4023861a80db 0x116a004c0090c32 0x7340b8819f0272 0x1161808044808f) (w 0x258a036c0810775 0x1ce0e780810322 0x186400482d90495 0x94c066813c80ff)) (q (w 0x29e04083bf0782 0x10c4119814f0a59 0x39e21f86f08153 0x3b430987e90c1d) (w 0x26004860d00fe 0xd6c09b82d70741 0x2203fc34b06d2 0xe1413540ef82ee))) (q (q (w 0x4de351800881ef 0x4f62f2818b0011 0x12440ca83e503c9 0x21c153413f81da) (w 0x3ac38641478cc6 0x7ec484414f8386 0x1bcc27180cf12e2 0x5de24f87450862)) (q (w 0x20640e2808b0591 0x5dc2e280eb0b86 0x16ec0a7801f0b7e 0x3ae2dc85cf0b8e) (w 0x2202ac0550011 0x3ac2e6414f85a6 0x3ac01981c081d7 0x2ec0bbc5c101d7)))) (q (q (q (w 0x8242dc81f709aa 0xf2c0b680308317 0xbdc0044191879a 0x9f439e819e832b) (w 0x14ec041807b01ae 0x62c10d85ce80f7 0x3fe07f80088107 0x35633d80d50d11)) (q (w 0x62e1ea874907b1 0x67e10d84f30c89 0xea4244818f00c1 0x3b4133835b060e) (w 0xc1c12240618012 0x2433680ed0cfe 0x18426584130a56 0x67c366868880c3))) (q (q (w 0x12740fb80ed0cfe 0x40c0ee406180c2 0x12240c781b701f6 0x17a400480610fd6) (w 0x25a4336406189fe 0x13fc396852b0cfa 0x71403080090b82 0x242f481188207)) (q (w 0x1a0403f41198a02 0x19b404080990072 0x18427f86ff0676 0x9641f482b10b82) (w 0x19f437f833b0cda 0x18400484ff0e5a 0x186076867f0b82 0x240c1b982c510b5))))) (q (q (q (q (w 0xdb407b84d30742 0x18405a85a10eb2 0x19b409f84ab095a 0x1cb437f867d0676) (w 0x40c08c863d09fe 0x1862f485c10012 0xbb409581210741 0x18405a833d0b42)) (q (w 0x266180818c80ff 0x1fe18c807f0381 0xec423382d11049 0x702081c67d04b2) (w 0x48618c81198102 0x164186862f04c1 0x1c641928323044e 0x194434084b50242))) (q (q (w 0x1fc1f984c50826 0x137a02cc0610d0a 0x18bc37e84a50686 0x89c11181c7039a) (w 0x24ec004412186ae 0x116c3f2842f041a 0x4ae030868507e6 0x8940b889750edd)) (q (w 0x11940c384db0256 0x1a241ab81210342 0x1a141f986510d02 0x40c27a825500c2) (w 0x1a141f980990b42 0x1fc26484c500c2 0xc6408c80590826 0x1fe06f800880b3)))) (q (q (q (w 0x22050c0a10011 0x38400440df87f6 0x40e083800881c3 0x2207ec0fd0011) (w 0x43400441078d9e 0x4660dc8842821b 0x19fa090c0370509 0xfcc34d412b81da)) (q (w 0x3ec0ed413f87d2 0x5c60c78867036e 0x12340b881ab0059 0x1520c3c0090436) (w 0x7bc2cf40558436 0x5420c6c5a10b56 0xd9c045832d1076 0x6c4c5419f88e6))) (q (q (w 0x16042cf815b0092 0x87c07581ef016a 0x20540c640eb830e 0x163405a801b0042) (w 0x244424880eb0b82 0x7f408481c503b6 0x5840d682db02a2 0x67c0bd847308de)) (q (w 0x7bc007401b830e 0x6c04380eb8b1a 0x2b4051401b833e 0x1084051c04904fe) (w 0x1604151866f02a3 0x64084849f001e 0x127c0a8400f831e 0xa8c0f8867d0212))))))))) (q (q (q (q (q (q (q (q (w 0x7bc2c6818f010e 0x12440bd818d001e 0x87c0c38177016a 0x85c0b88008801f) (w 0x22c06482cd01ca 0x3e00d818f001e 0xc0c182823f0149 0xb402e8087002e)) (q (w 0xaac034401782ba 0x51c04382a30092 0x12240b0866303ea 0x5c0db801308de) (w 0x5e0c7821700ba 0x76c01680870145 0x5e0078017010a 0xbc42c882a70011))) (q (q (w 0x84c1be81b68033 0x21c15180d90b46 0x122400385a50006 0x2d42d585af01da) (w 0x61c0c780170032 0x1e40de4003801e 0x3e03c809c800f 0x3ca005c33b0015)) (q (w 0x102405b401787c2 0x1604480048033 0xa9200dc4050221 0xfbc1da40698092) (w 0x22e245818a810f 0xad204ec38902cd 0x106c18a40a3893e 0x3261f8830e816f)))) (q (q (q (w 0x2206cc1350815 0x5fc00440f382fa 0x4d60c180088223 0x220a3c3f70011) (w 0x104004415182f2 0x3ee07d80088083 0xf62004c0e30011 0x1ba071c48f01fe)) (q (w 0x12e02581110082 0x38a0aec0ff0f9d 0x6643cb40e38e82 0xbf40cb41618b56) (w 0xaec28b856b0aca 0xf0201dc03b0072 0x3340b3c3a7028e 0x173401985be82e3))) (q (q (w 0x5e600083b682ef 0x55a085c0ff0215 0x243bf4157839a 0x23320bec147074e) (w 0x72c07c417f81be 0xcdc16f833481f3 0x3fc0a382ea8307 0x39e0fd80e6830f)) (q (w 0x8f209ec13d0c75 0x11ec407418b826a 0x155a0aec48b02ba 0x21dc03d853b08d2) (w 0x1ee37a86fd0a96 0x1ec20cbc4410539 0xdb4136419981e2 0x424036818d09ea))))) (q (q (q (q (w 0x7bc248833d0b82 0x11a429e807a80db 0x3e435581a1083a 0x11720c6c1cf0d1e) (w 0x144c17e816d0876 0x4e406b85370a92 0x20411686ab034a 0x9242e280870196)) (q (w 0x1ea043c1cf0d1e 0x6344a0815702da 0x4b40658081045a 0xb9434780870b82) (w 0x7bc0368019039e 0x12441d783f30492 0x1b4174810880db 0xc1418183a080f7))) (q (q (w 0x53c16780ea810f 0x7bc096867d031e 0x1b6036807b036a 0xd2c1cc809d02b5) (w 0xe1c10d83630982 0x167c24686170cf2 0x12442df86db067a 0x19c4336827507e6)) (q (w 0x73c30b867880f7 0x6640db407b80f6 0xc0c7822b03ee 0x19c413a863b091a) (w 0x1b4336863b00f6 0x48c0d940cb87e6 0x5c1d18415086a 0x19ba075c2750ff6)))) (q (q (q (w 0x7240e280eb032a 0x1ec17486790196 0x19cc32686710cda 0x1b61f9806d0c76) (w 0x1efa03dc0410059 0x1b603680cb810a 0x3e40d081e7023d 0x47e0f781d681d7)) (q (w 0x48e11e80ef0471 0x3fc1d381470115 0x422096c06d0117 0x4b433e8675114e) (w 0x12440f783af07e6 0x672096c06d010a 0x47c096413984b2 0x104c12986be823f))) (q (q (w 0xe9c07083c10786 0x13c088806e825b 0x4b60a3812c809f 0x14a0a7c0ff1229) (w 0x14e0f7806d010a 0x52202ac05500d9 0x10b4096834b004e 0x3841e083c30596)) (q (w 0x47c03683a7028e 0x492013c0530212 0x424013867d023e 0x1aa013c1ef00a6) (w 0x33c06c405384ee 0xa7c07c838b0306 0xc24217845908ba 0x22fc3bc82fb00ea)))))) (q (q (q (q (q (w 0x6041cc80a5067e 0x2b4059805f047e 0xfcc177802d0082 0x19343398491067a) (w 0x122c0e786db0b3e 0x19e4336821b070e 0x9c03685bf0c2e 0x17c3df863a80bf)) (q (w 0x9e02a8027010a 0x87402e815102d1 0x220a02ac44501fa 0x17f425e405d86ea) (w 0x24015405f9096 0x1ae2fe82f88057 0xb2036c0df0929 0x29603d82a10092))) (q (q (w 0x29403780510741 0x812037c07b03ea 0x9e410a40a582a2 0x5413140ad84e6) (w 0x1240208062802b 0x19da020c0850fe6 0x3cc10140638272 0x4ba059c0850e8e)) (q (w 0x21425840d9810a 0x3f6042873281c3 0x1e1a08fc08503b5 0x214166412d810a) (w 0x5260428884825f 0x84a0a8c0850d91 0x2141ed4157810a 0x5a6042825e82b7)))) (q (q (q (w 0x362042c0850245 0x3f605280fd0566 0x48e1f483ef0d15 0x38a042c0b30109) (w 0x3fc46d83d5088e 0x2ce1d38147091e 0x2cc34d813f12a1 0x40a071c6af0d0a)) (q (w 0x8c00e80ab046a 0x2140a0832d0052 0x3fc10480130cc6 0x1a44094869b00c6) (w 0x1abc08986ad01c6 0x4e323834b0d0a 0x364331809f1295 0x824096823701e6))) (q (q (w 0xde44958350803b 0x9d44be81d50682 0x1a1403c86a10cc2 0x1ab4000869b027e) (w 0x17f2011c6af0d0a 0x7541ba83410efa 0x1a6c09f827512fa 0x1a141a586a10cc2)) (q (w 0x18e0be86628053 0x1abc03188190d21 0x50c010802e80c7 0xb40618269078a) (w 0x18c33b40218282 0x12d42838029039e 0x1abc0098023043e 0xa418c86f88053))))) (q (q (q (q (w 0x87c25a85070696 0x4c01185cb039e 0x10dc1bc86e88027 0x1a1435780230026) (w 0x1ab408986468027 0x1ec01586628047 0x1e942d583450d22 0x1ab4000869b0046)) (q (w 0x10c43fd86850d5e 0x1a1435680010d36 0x4c26040018d5e 0x2cc34d4023893e) (w 0x127c009874b0d22 0x19da014c0010d5e 0xdc405e40638eea 0x7204fc3770d76))) (q (q (w 0x1b3200ec367029a 0x18a055c49f017a 0x72c0e980ab003a 0x172c34286a10e3a) (w 0x400980290c8e 0x73c01140138d5e 0x600986af0002 0x2009c6470196)) (q (w 0x1bc2d5401d8c2e 0x7ac3a1816b02e6 0x87c1d380208047 0x860098367003a) (w 0x110c331804d0bc1 0x44421480e102a2 0x21c010805500de 0x2d41b381eb0b56)))) (q (q (q (w 0xe1c00e80130b96 0x1ab400080230002 0xf52010c013003a 0x8e1d380ff028e) (w 0x61a010c0210d35 0x12c01740298e82 0x198c04380890092 0x9d40b0836703d6)) (q (w 0x4c00e821f0b96 0x841e4813f0d0a 0xa4348401d8002 0x8634280790552) (w 0x11cc010821b0139 0x16ac0fa83030ec6 0x73c19e86db0732 0x1d6c00083870696))) (q (q (w 0x19dc03c80130b96 0x139a000c685003a 0x3cc06c4013893e 0x861378186803b) (w 0xa624481070d29 0x126438d81ff0dcd 0x3b432084890676 0x14ac080404b8002)) (q (w 0x13fc244806d009b 0x1a2c40c869e80c7 0x170a037c17f0e36 0x5fc38d85cf0b26) (w 0x1a1a044c2750676 0x1941c1406180c2 0x1e4031808e80cb 0x1a2031c00100c2))))))) (q (q (q (q (q (q (w 0xb409a804100f6 0x364032802e8083 0x1a6282808480cb 0xb9a042c0010c7a) (w 0x1e7423980c71136 0xd9c19d8505073e 0x23e19d8505026e 0x4047804b0c79)) (q (w 0x7ec0fc80308097 0x3442c986f30f2a 0x5fc38d867d0d12 0x407686810cfe) (w 0x276027802e811f 0x73c19d80ed00dd 0x2ae2d4897c80df 0x22d4055817f0d19))) (q (q (w 0xa2055c2750b26 0x93c0b240298e36 0x2e1d882530016 0x77c1c280050059) (w 0x2c17a80010676 0xa420a83a307d2 0x73c047806f0156 0x419d83190096)) (q (w 0x16000824100c6 0x142e080890b89 0x2002c00101da 0x2e002863b00d2) (w 0xa607680690c81 0x13b423d88c10615 0xe1c4a7821b073a 0x12e24480ed09f2)))) (q (q (q (w 0x1a402589530c95 0x21401487750696 0x16e2005c0010016 0x2e005800100d2) (w 0x3c421883e907a1 0xd42c68009021a 0xfa417e8273051e 0x241a384e28013)) (q (w 0x1a243ad834d069e 0xaa433e80df1166 0x19fc340865100c6 0x1704005800101da) (w 0x19ea004c0050cda 0x40406f88b312a6 0x1400080ed0ce2 0xbf414740058012))) (q (q (w 0x2436380048017 0x12e07685c48053 0x4004802912a6 0x1b40ac85c28013) (w 0x12c24485cf09f2 0x40318029000a 0x4cc09d40018012 0x19fc059867c800b)) (q (w 0x190402085a48013 0x12e106869c8053 0x32031c1450171 0x204049400d84ea) (w 0x89c170820e80db 0x258c19183250446 0x1242c6406f8102 0x1d40b480a5010b))))) (q (q (q (q (w 0x1142d0807b0126 0x2261b282af0c7a 0x51c0118573077d 0x3f2011c48f074e) (w 0x13c2c681410092 0x23e03d80b1010e 0x144027814101f9 0xe141c083a1010e)) (q (w 0x2d42d0807b011e 0x1a1c157863d0112 0xe9c0a380a680a3 0x1bc02c825901ba) (w 0x144336836d00da 0x19fc34382af0c7a 0x41f986890ca2 0x166157863c80a3))) (q (q (w 0x16840e2814b0fcd 0x1041048819082a 0x1a24000863d0012 0xf1c2b486e88013) (w 0x158c05b84510aa2 0x1d0c41c80a30e3a 0x1e140e781150e4a 0xc64004806d893e)) (q (w 0x96a037c6890ca2 0xd2c19f83ad01ee 0x1c742d0856d06a6 0x2d408a80430a0e) (w 0x1bc004821f039e 0x124418c8689093e 0x2625a800107e6 0x18f433e814700e5)))) (q (q (q (w 0x19fc33681d70272 0x2602880010012 0xdec2bf855302e9 0x1ff439286e90602) (w 0xa6c20286a91022 0x102414b81170236 0xfcc02880090806 0x93438340098002)) (q (w 0xdc09082fd05fe 0x69201bc3f30152 0x10e00081bf040e 0xdc04987ed0a95) (w 0x14600083f3100e 0x25c402880050ee5 0xfcc34382af0c7a 0x14600484310002))) (q (q (w 0xf32037c13d0cf1 0x1b32018c3cb0062 0x11a423081a10446 0x44b883f30062) (w 0x164c06d40738862 0x1dc048851504f2 0x158c039808100fa 0x44b883f30a9e)) (q (w 0xdd404740738862 0x1194040879b0cda 0x1cc00280470086 0xabc31e80b50b42) (w 0xfcc40380370d0e 0x14400484310002 0x11e07d81b6806f 0x10a028c0590d0d)))))) (q (q (q (q (q (w 0xdc3444005800a 0xae401d828e806f 0x33c2718347015a 0x10c41328415093e) (w 0x1dc040800107e6 0x55414380968087 0xeb40e580bd0152 0x24c040806d0086)) (q (w 0x1e1427186f307e6 0x35a02cc001093e 0x68c29885390502 0x14f418084690172) (w 0x1e1437980bd0152 0x10c41328415093e 0x407c83f300b2 0x1e14073807280db))) (q (q (w 0x18a039c059093e 0x2a40aa830104f2 0x10c1d681cb017a 0x1cc036807d00ee) (w 0x138c24f878500b2 0x41f988070de6 0x2600480370d12 0x22002c4310009)) (q (w 0x56c34340098d02 0x19f40be858c806f 0x57431e86ab082a 0x240008027006e) (w 0x13c042802e8087 0x1142d0808700f6 0x12d40ae80458c7a 0x9c0f5836700ea)))) (q (q (q (w 0x9c01b80430002 0xde33f80090002 0x1682021c6170d0d 0x84404a803d0316) (w 0x1144018405989fa 0x11a4075894102da 0x73c35581a1083a 0x13541f980590c7a)) (q (w 0x402180f90d02 0xab201bc0370012 0x13d41c380b1010e 0x234c20980990b42) (w 0x41f9868700a2 0x1d406580448087 0x7ac02184b506ce 0x2401b8001004e))) (q (q (w 0x7140a485ac8013 0x64c04a81a1007a 0x3fc10488e5030a 0x10e0be8586806f) (w 0x1194090811d0d26 0x424003800f0342 0x435880370c92 0x1140e2810e808b)) (q (w 0x19241dd85ad06ce 0x5e4084804b006e 0x1ac201bc0010012 0x3d2022c17b0066) (w 0x11840d081210232 0x143ee824308d2 0xdc0228431071e 0x400483f3001e))))) (q (q (q (q (w 0xfcc00f8012800b 0x252009c00105c6 0x17a014c029007a 0x223c11980670a8e) (w 0x41f98301007a 0x3bc00e4037893e 0x8240db82370326 0x1661b3810e803b)) (q (w 0x123c07f801d0b36 0x27c00981c5006e 0xfcc00f82e30416 0x6da009c00101f2) (w 0x3fc104801d020a 0x195201bc64b091e 0xa401b80130166 0x4e00084b507e6))) (q (q (w 0x2cc00e81c51035 0x5ec31d848f01fe 0xfcc00f8013036a 0x72009c001096a) (w 0x123c07f8029838a 0x4c34b8019102e 0x113c1484013896a 0xd4c14c89070576)) (q (w 0x158c2b6854b002a 0xfcc00f81150146 0x410f8019039e 0x5620d8415083a) (w 0x1a7c01bc1670d29 0x10540c480cd002a 0xa7c0d081a50826 0x3e400981cf0d56)))) (q (q (q (w 0x82c0aa80bc8027 0x16ba00ac0f90de6 0x540bd864b0082 0xfcc13a888f01a6) (w 0x1aca00ac0130002 0x11ac43b838f105a 0x68420d831308d2 0x9d40e786ab053e)) (q (w 0x240028013002a 0xf41bb82c6800b 0x1a4c2d6810b0602 0x1f41f980b30082) (w 0xb8c003800f00ee 0x192408480010096 0x5602181088027 0xbec17f805d0559))) (q (q (w 0x1dc03e805a8083 0x10602082c68087 0x1c402080150d25 0x4c10f85070086) (w 0x12440bc804b0212 0x1403b807d07e6 0x1141718007001e 0x1144a880010012)) (q (w 0x4e00083f30012 0x15c2b586ef0519 0x41f9801f00ce 0x152c20d803e802b) (w 0xe415d80110ad6 0x424f878507e6 0x19c14480148023 0xfcc00f80710022)))))))) (q (q (q (q (q (q (w 0x1f400082e3093e 0x169a008c8a300ee 0xc041a581c5021e 0x2044339881f102e) (w 0xfcc25a801f0022 0xa43dc40118002 0x9c400540298942 0xfcc00f80c90bfa)) (q (w 0x40c09a85ae8017 0xa40058035007a 0x2cc34a84150ebe 0x1aa4451848f01fe) (w 0x41f9801f004a 0x2400980110d3e 0xaec2ba4029800a 0x1fbc25083530016))) (q (q (w 0x21cc20a87b904ae 0x73c00083f3003e 0x192c06180370017 0x9434f83670052) (w 0x7c00886a902f6 0x4c25a807700ea 0xfcc00480051146 0xec00a40118002)) (q (w 0xb8c094896d056e 0x34c1f9801f093e 0x162200ac00104ea 0x5ec34a807b0056) (w 0x9d444780150b5e 0x1d7a00ac00107e6 0x105400b841f02be 0x34c1f9801f0746)))) (q (q (q (w 0x4400a800104ea 0x1f403b80131146 0x161a002c009000a 0x16b41b3807b05ba) (w 0xcc0ae86490776 0x240258005004e 0xac2c340118002 0x9c019869300f6)) (q (w 0x8ec04a40138002 0x16b400380130746 0xcc1f98275111e 0x140088001004e) (w 0x71c04d40078012 0x1b6c4638765039a 0x4600083f3016a 0x13c01780490b0d))) (q (q (w 0xd9c0f5808700f6 0x192400885ad0027 0x3c01984d502ba 0x4025802700ea) (w 0x560028009000e 0x9c01980cb0025 0x9d444785ad0002 0xfcc0038075002a)) (q (w 0x2400280270066 0x32c00240078002 0x16941dd86408027 0x22241298022802b) (w 0x5e2cd863f0602 0x69420981710b45 0x5c0e786ab0776 0x6a011c00107e6))))) (q (q (q (q (w 0x1f9c22c827102de 0x1aac2cd8301111e 0x54011841502c6 0x5600080f907e6) (w 0x1a2c03d802b0059 0x190435584150037 0xba011c001004e 0x1ec043804f0282)) (q (w 0xd9c01981eb01d2 0x682014c001004e 0x71402c402b848e 0x22c01484150056) (w 0x2400980150046 0x4002802709aa 0x443204013800e 0x227c3f340158b4a))) (q (q (w 0x10540b1851512f6 0xfcc2cd801700a6 0xb200bc0010032 0x4400585a302fa) (w 0x640138015002e 0x4626a80010196 0x9c320800b0035 0x5606580010032)) (q (w 0x1ec027806510c9 0x1540f5821b010e 0x1d40198367070e 0x27200bc001004e) (w 0x7ac074807b010e 0x5404580170016 0x32c00c801106ce 0x1d403e80771146)))) (q (q (q (w 0x1401380330026 0x1600380010012 0x1d8421988ef0bf9 0x1f543c8819b075a) (w 0x34c1f9801f0f96 0x1aa005c00104ea 0x10cc21a88ef0396 0x66c005846b0622)) (q (w 0xfcc00f87d50f22 0x2374000827501a6 0x1600280070012 0x170a003c1d90b99) (w 0x3fc059801d0462 0x5742e74009891e 0x171426a80088017 0x17140058005000e))) (q (q (w 0x142e04007800a 0x106c010836e8013 0x28c0fc87450b86 0x2ec24f88191272) (w 0x73c2e285c70b76 0x16e400481bb0b9a 0x170a005c005000e 0x104c20a80cd02ce)) (q (w 0x460e786ab034a 0x116422d82fd032d 0x4c21782f28027 0x95c34c849d0942) (w 0xa2c20a87b90362 0x4403a808b0b86 0x2c2e7848b0106 0x7bc2e685bf039e)))))) (q (q (q (q (q (w 0x1c2dc80090376 0x41f985bb0b8a 0x5da003c0050b8e 0x140038295024e) (w 0x32005c0090002 0x20c1f985b909fa 0x4003829502ee 0x1400585cf0012)) (q (w 0x68437a893c801b 0x10cc3c8401181f2 0x4e13a85bb0afa 0x4c4af844f0fe1) (w 0xd2c189801100ea 0x1e1439288ef0982 0x340e7838706c6 0x171c2dd8083091a))) (q (q (w 0x5dc2df827507e6 0x240008007052a 0x6002800b0b9e 0x1607f848f0039) (w 0x1ba003c02701a9 0x2602881ef0066 0x18f2005c0270cf5 0x4117400d83ae)) (q (w 0x4e03c80608023 0x31200ac001015d 0x407240178002 0x6e00081a68033) (w 0x23200ec0010351 0x40c740218002 0xa600081ae8047 0x972015c001023d)))) (q (q (q (w 0x4161402f8002 0xde00081e2806b 0xb3a01cc001025d 0x405f403b8002) (w 0x10600082d4807b 0x1fa021c0010249 0x400140458002 0x600080a08007)) (q (w 0x1a12024c0370031 0x2c33b404f8256 0x14e06586468017 0xee011803b0059) (w 0x860108045002d 0x1ab2024c1410091 0x374349403d807a 0xb202ac03b0d22))) (q (q (w 0x6202bc0230042 0x2401e40598282 0x8c01086628013 0xf61ef83450043) (w 0xd9c02484810069 0xc201ac03b006e 0xe8c0a9813112e2 0x1dec00c40318862)) (q (w 0x23940fb822b038a 0xfb4018867f01fe 0x19f42e080610d0a 0xec00180230d02) (w 0xafc02c866c8033 0x10e40e281c903a2 0xfb4132893909b6 0x127c01186810ca2))))) (q (q (q (q (w 0xec33e8019082a 0x7240e88190806f 0x6dc0fb822b10d2 0xf841d187a701e2) (w 0x1a1402784890862 0x1a0433e8019006e 0x6601d80030046 0xd4006403780a2)) (q (w 0xda006c0190c7a 0x1a14027867d03d2 0xec00c863d001a 0x3c0018030801b) (w 0x34248805507da 0x55a007c4910012 0x8ac0e280150002 0x24472800303ee))) (q (q (w 0x12c011849101fe 0x15c3374009801e 0x3e01d800d03de 0x1aec110828308bd) (w 0xecc41984670582 0x127c01f87bb104e 0xfb40068009082a 0x540668028802b)) (q (w 0x1ce444e8939038a 0x56004800f082a 0x190c3fe80c109b9 0x66004849f080a) (w 0x6d2014c02300b1 0x10c401483af000a 0x24e40e2801904ca 0x3c20a83ed113a)))) (q (q (w 0x1600a80090922 0xf2004c0430ced 0x14010400f800a 0x3c00286910012) (w 0x1341ef40098076 0x24002800d00f2 0x48c4a840058076 0xec006800901da)) (w 0x34021868a801b 0x15c080800501da 0x2c03b0012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1417381),(1,532513),(2,127),(3,139102449025145),(5,136353669955668),(8,14295769252),(9,16711123029),(11,11946721428),(13,103366039732372),(14,12617810068),(15,66527433515093),(17,179),(18,139649050722388),(19,17114497145),(21,1548462),(22,132),(23,1343636),(25,139102516093015),(28,14295646382),(29,229),(32,149),(33,8389435477),(34,1351813),(35,135252682358959),(41,140204376522816),(43,213),(52,2040001),(65,105011750051864),(118,2040039),(125,1433767),(127,1892519),(160,1745045),(167,17114652850),(236,2072769),(246,9371981942711529709673),(276,68726389776452),(288,17114800341),(458,17114325164),(819,1144039658134085701),(986,1144039658134380649),(1012,6912925781),(1138,127006345150630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x17342e08033000d 0x3ec01c4007800a 0x20c2e7848d036e 0x11a004c0050046) (w 0x3624680230432 0x9c0f6801f0d11 0x141e480570016 0x8c01c400f8076)) (q (w 0xac00e4015801a 0x3401680450082 0x1400786af001b 0x1a7c0048026801f) (w 0x20c4724009800a 0x8c003800901fe 0x1a7c00a8026800f 0x143444009800a))) (q (q (w 0x1d40e2801a8033 0x7c049822b004a 0x7dc00187b50032 0x2401180ff11ca) (w 0xec002800f000e 0x40a080168007 0x23940018027072a 0x8c007800901fe)) (q (w 0x1abc0a7869a8003 0x1400780230002 0xba001c0130003 0x1433d80250282) (w 0x8a40018007801a 0x3b434f86950cce 0xec00280070002 0x940084001801a)))) (q (q (w 0x14000864b0016 0x1a540ec86b10086 0xec00280010c96 0xc00a800a8007) (w 0x9c0294007800a 0x400180070632 0x18f43f4863a8007 0x432586410482)) (w 0x1a4002800301da 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h20 h28 h36 h44 h56 h58 h59 h64 h75 h78 h79 h91 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1580 91),Z2700,Z4015⟩,⟨Z475,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u121 Z2944 121),(R Z4127 u107 107)⟩,⟨(R u91 Z980 91),(R u56 (R u36 Z2030 36) 56),Z3303,(R u91 Z980 91)⟩,⟨Z1222,(R u112 (R u79 Z2412 79) 112),Z3756,Z1222⟩⟩,⟨⟨(R u65 Z67 65),Z1608,Z2771,Z4036⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1890 101),(R u57 Z3111 57),Z4156⟩,⟨(R u85 Z1060 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3390,(R u85 Z1060 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2488,(R Z3908 u107 107),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z179,Z1659,Z2832,Z4072⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3503,(R u85 Z1106 85)⟩,⟨(R u85 Z1488 85),(R Z2589 u122 122),(R (R Z3930 u76 76) u107 107),(R u85 Z1488 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1732,(R u57 Z2923 57),Z4097⟩,⟨Z924,(R u37 Z1970 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z924⟩,⟨(R u85 Z1159 85),(R u78 Z2365 78),Z3635,(R u85 Z1159 85)⟩,⟨Z1537,(R u56 Z2648 56),Z3992,Z1537⟩⟩⟩,⟨⟨⟨Z35,(R u91 (R u79 Z1585 79) 91),(R u37 (R u21 Z2720 21) 37),(R Z4020 u20 20)⟩,⟨(R u78 Z503 78),(R u36 Z1831 36),(R u121 (R u91 Z3029 91) 121),(R Z4132 u107 107)⟩,⟨(R Z1037 u92 92),Z2064,Z3317,(R Z1037 u92 92)⟩,⟨(R u57 Z1245 57),(R u79 Z2424 79),Z3823,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2801 u120 120),Z4042⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1896 101),(R u121 Z3132 121),Z4160⟩,⟨(R u85 Z1068 85),(R Z2166 u122 122),Z3443,(R u85 Z1068 85)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2537,Z3913,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z284 78),(R u37 (R u1 Z1678 1) 37),(R Z2853 u120 120),Z4077⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),Z3199,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1111 85),Z2325,Z3519,(R u85 Z1111 85)⟩,⟨Z1504,Z2594,(R Z3935 u76 76),Z1504⟩⟩,⟨⟨(R Z401 u80 80),Z1758,(R u57 Z2927 57),Z4101⟩,⟨Z928,(R Z1983 u167 167),Z3259,Z928⟩,⟨Z1180,(R u112 Z2369 112),Z3663,Z1180⟩,⟨Z1541,(R u56 (R u36 Z2653 36) 56),(R Z3998 u107 107),Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1589 79),(R u101 (R u85 Z2746 85) 101),(R Z4026 u20 20)⟩,⟨Z576,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3052,Z4145⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),Z3322,(R Z1041 u92 92)⟩,⟨(R u121 Z1268 121),(R u112 Z2469 112),Z3868,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1634,(R u56 Z2811 56),Z4047⟩,⟨(R u79 (R u75 Z763 75) 79),Z1905,(R u121 Z3144 121),Z4167⟩,⟨(R u21 Z1077 21),Z2181,Z3470,(R u21 Z1077 21)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z2562 u58 58) u178 178),(R Z3920 u76 76),(R u91 (R u75 Z1379 75) 91)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 (R u65 Z1704 65) 101),(R u56 Z2863 56),(R Z4083 u107 107)⟩,⟨Z901,(R u101 Z1940 101),(R Z3209 u122 122),Z901⟩,⟨(R u21 Z1131 21),(R Z2350 u48 48),Z3525,(R u21 Z1131 21)⟩,⟨Z1515,(R (R Z2619 u59 59) u179 179),(R Z3981 u20 20),Z1515⟩⟩,⟨⟨(R u1 Z411 1),(R u36 Z1770 36),(R u121 Z2936 121),Z4117⟩,⟨Z936,(R u101 Z1988 101),Z3263,Z936⟩,⟨(R u56 Z1197 56),(R u78 Z2374 78),Z3670,(R u56 Z1197 56)⟩,⟨(R u78 Z1545 78),(R u36 Z2661 36),Z4004,(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1597 91),(R u56 Z2766 56),(R Z4031 u20 20)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1882 37),(R (R Z3102 u92 92) u122 122),Z4149⟩,⟨(R u21 Z1050 21),Z2117,Z3328,(R u21 Z1050 21)⟩,⟨Z1294,(R u112 (R Z2483 u80 80) 112),Z3901,Z1294⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1655 u80 80) u92 92),(R u56 Z2815 56),Z4066⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R u37 Z1910 37),Z3167,(R (R (R Z801 u14 14) u15 15) u48 48)⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3489,(R u21 Z1083 21)⟩,⟨(R u21 Z1449 21),Z2579,(R Z3925 u76 76),(R u21 Z1449 21)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R u36 Z1726 36),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4089⟩,⟨Z920,(R u37 Z1959 37),Z3231,Z920⟩,⟨(R u21 Z1144 21),(R u112 Z2356 112),Z3610,(R u21 Z1144 21)⟩,⟨Z1530,Z2644,Z3987,Z1530⟩⟩,⟨⟨Z463,(R u36 Z1775 36),(R u121 Z2940 121),Z4122⟩,⟨(R (R Z960 u20 20) u27 27),(R u101 Z2000 101),(R u112 Z3296 112),(R (R Z960 u20 20) u27 27)⟩,⟨Z1214,Z2399,Z3747,Z1214⟩,⟨Z1557,Z2682,Z4011,Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u79 Z1582 79),(R u37 (R u21 Z2710 21) 37),Z4016⟩,⟨Z479,(R u36 Z1819 36),(R (R u121 Z2945 121) u122 122),(R Z4128 u107 107)⟩,⟨Z1019,(R u112 Z2046 112),(R u112 Z3306 112),Z1019⟩,⟨Z1225,(R u112 Z2416 112),Z3757,Z1225⟩⟩,⟨⟨(R u65 Z68 65),Z1609,Z2796,Z4037⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1892 101),(R u57 Z3112 57),Z4157⟩,⟨(R u85 Z1061 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3412,(R u85 Z1061 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3910,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R u37 (R u1 Z1666 1) 37),Z2849,Z4073⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3505,(R u85 Z1107 85)⟩,⟨Z1496,(R Z2591 u122 122),(R Z3932 u76 76),Z1496⟩⟩,⟨⟨(R Z379 u136 136),Z1737,(R u57 Z2924 57),Z4098⟩,⟨Z925,(R u37 Z1971 37),Z3241,Z925⟩,⟨(R u85 Z1168 85),(R u112 Z2366 112),Z3639,(R u85 Z1168 85)⟩,⟨(R u78 Z1538 78),Z2649,Z3995,(R u78 Z1538 78)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1586 91),(R u101 (R u85 Z2736 85) 101),(R Z4021 u20 20)⟩,⟨(R u78 Z504 78),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z3036 121),Z4141⟩,⟨Z1038,(R u57 Z2067 57),Z3318,Z1038⟩,⟨(R u57 Z1254 57),(R u79 Z2428 79),Z3825,(R u57 Z1254 57)⟩⟩,⟨⟨Z87,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2802 u120 120),Z4043⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1898 101),(R u121 Z3137 121),Z4161⟩,⟨(R u85 Z1069 85),(R Z2167 u122 122),Z3445,(R u85 Z1069 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2541,Z3915,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z285,(R u101 (R u65 Z1692 65) 101),(R Z2855 u120 120),Z4078⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R Z3205 u122 122),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1112 85),Z2329,Z3521,(R u85 Z1112 85)⟩,⟨Z1507,(R (R Z2615 u59 59) u179 179),(R Z3937 u76 76),Z1507⟩⟩,⟨⟨(R Z403 u80 80),(R Z1760 u100 100),(R u57 Z2928 57),Z4102⟩,⟨Z929,(R u101 Z1985 101),Z3260,Z929⟩,⟨Z1182,(R u112 (R u78 Z2370 78) 112),Z3665,Z1182⟩,⟨(R u78 Z1542 78),(R u36 Z2655 36),Z4001,(R u78 Z1542 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 (R u79 Z1591 79) 91),Z2753,(R Z4027 u20 20)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u37 Z1873 37),(R Z3099 u122 122),Z4146⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),Z3323,(R u21 Z1044 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u112 Z2472 112),Z3898,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R (R Z113 u11 11) u131 131),Z1641,(R u56 Z2812 56),Z4048⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1906 37),Z3155,(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1078 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3471,(R u21 Z1078 21)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R (R Z2563 u58 58) u178 178),(R Z3921 u76 76),(R u91 (R u75 Z1381 75) 91)⟩⟩,⟨⟨(R u78 Z290 78),Z1712,(R u56 Z2869 56),(R Z4084 u107 107)⟩,⟨Z903,(R u101 Z1941 101),(R Z3210 u122 122),Z903⟩,⟨(R u21 Z1133 21),(R (R Z2351 u14 14) u48 48),Z3548,(R u21 Z1133 21)⟩,⟨Z1518,Z2641,(R Z3982 u20 20),Z1518⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u36 Z1771 36),(R u121 Z2937 121),Z4118⟩,⟨Z955,(R u101 Z1995 101),Z3291,Z955⟩,⟨(R u56 Z1202 56),(R u78 Z2375 78),Z3742,(R u56 Z1202 56)⟩,⟨(R u78 Z1546 78),(R u56 (R u36 Z2664 36) 56),Z4006,(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 (R u79 Z1598 79) 91),(R u56 Z2767 56),(R Z4032 u20 20)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1885 37),(R (R Z3104 u92 92) u122 122),Z4151⟩,⟨(R u21 Z1052 21),Z2124,Z3352,(R u21 Z1052 21)⟩,⟨Z1296,(R u112 (R Z2484 u80 80) 112),Z3903,Z1296⟩⟩,⟨⟨(R u36 Z156 36),(R Z1656 u80 80),(R u56 Z2816 56),Z4068⟩,⟨Z830,(R u37 Z1911 37),Z3168,Z830⟩,⟨(R u21 Z1085 21),(R u112 Z2261 112),Z3491,(R u21 Z1085 21)⟩,⟨(R Z1470 u157 157),Z2580,(R Z3926 u76 76),(R Z1470 u157 157)⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R u36 Z1727 36),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4090⟩,⟨Z921,(R u37 Z1960 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z921⟩,⟨(R Z1154 u151 151),(R u112 Z2358 112),Z3613,(R Z1154 u151 151)⟩,⟨(R u78 Z1532 78),Z2645,Z3988,(R u78 Z1532 78)⟩⟩,⟨⟨Z469,Z1782,(R u121 Z2941 121),Z4123⟩,⟨(R u91 Z967 91),Z2011,Z3297,(R u91 Z967 91)⟩,⟨Z1216,(R (R Z2404 u15 15) u48 48),Z3749,Z1216⟩,⟨Z1562,Z2688,Z4012,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1583,(R u37 (R u21 Z2716 21) 37),(R Z4017 u20 20)⟩,⟨(R Z481 u14 14),(R u36 Z1822 36),(R u121 Z3026 121),(R Z4130 u107 107)⟩,⟨Z1022,(R u112 Z2052 112),(R u112 Z3309 112),Z1022⟩,⟨Z1235,(R u112 (R u79 Z2417 79) 112),Z3769,Z1235⟩⟩,⟨⟨(R u65 Z69 65),Z1614,Z2797,Z4039⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1894 101),(R u57 Z3117 57),Z4158⟩,⟨(R u85 Z1062 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3415,(R u85 Z1062 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2511,Z3911,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1672 1) 37),Z2850,Z4074⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z3186,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1108 85),(R u37 Z2290 37),Z3506,(R u85 Z1108 85)⟩,⟨Z1500,(R Z2592 u122 122),(R Z3933 u76 76),Z1500⟩⟩,⟨⟨Z382,Z1755,(R u57 Z2925 57),Z4099⟩,⟨Z926,(R u37 Z1972 37),Z3246,Z926⟩,⟨(R u85 Z1170 85),(R u112 Z2367 112),Z3641,(R u85 Z1170 85)⟩,⟨Z1539,(R u36 Z2650 36),Z3996,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u79 Z1587 79),(R u101 (R u85 Z2742 85) 101),(R Z4023 u20 20)⟩,⟨Z505,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 (R u91 Z3038 91) 121),Z4142⟩,⟨(R Z1039 u92 92),(R u57 Z2070 57),Z3319,(R Z1039 u92 92)⟩,⟨(R Z1256 u27 27),(R u112 Z2466 112),Z3854,(R Z1256 u27 27)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2803 u120 120),Z4044⟩,⟨(R u79 (R u75 Z761 75) 79),(R u101 Z1901 101),(R u121 Z3138 121),Z4165⟩,⟨(R u85 Z1073 85),(R Z2168 u122 122),Z3446,(R u85 Z1073 85)⟩,⟨(R Z1339 u122 122),Z2547,Z3916,(R Z1339 u122 122)⟩⟩,⟨⟨Z286,(R u101 (R u65 Z1698 65) 101),(R Z2856 u120 120),Z4081⟩,⟨Z883,(R u101 Z1938 101),(R Z3206 u122 122),Z883⟩,⟨Z1129,Z2335,Z3522,Z1129⟩,⟨Z1511,(R (R Z2616 u59 59) u179 179),(R Z3938 u76 76),Z1511⟩⟩,⟨⟨(R Z404 u80 80),(R Z1761 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4114 u107 107)⟩,⟨Z930,(R u101 Z1986 101),Z3261,Z930⟩,⟨(R u56 Z1191 56),(R u112 (R u78 Z2371 78) 112),Z3666,(R u56 Z1191 56)⟩,⟨(R u78 Z1543 78),(R u56 Z2658 56),Z4002,(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1592 91),(R u56 Z2764 56),(R Z4028 u20 20)⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u37 Z1875 37),(R (R Z3100 u92 92) u122 122),Z4147⟩,⟨(R u21 Z1046 21),(R u121 Z2096 121),Z3325,(R u21 Z1046 21)⟩,⟨Z1288,(R u112 Z2475 112),Z3899,Z1288⟩⟩,⟨⟨Z141,Z1647,(R u56 Z2813 56),Z4049⟩,⟨Z794,(R u37 Z1907 37),Z3158,Z794⟩,⟨(R u21 Z1080 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3472,(R u21 Z1080 21)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R (R Z2565 u58 58) u178 178),(R (R Z3922 u20 20) u76 76),(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨(R u78 Z293 78),(R u36 Z1723 36),(R u56 Z2872 56),Z4087⟩,⟨(R Z904 u20 20),Z1957,Z3211,(R Z904 u20 20)⟩,⟨(R u21 Z1140 21),(R (R Z2352 u14 14) u48 48),Z3560,(R u21 Z1140 21)⟩,⟨Z1527,Z2642,Z3983,Z1527⟩⟩,⟨⟨Z459,(R u36 Z1773 36),(R u121 Z2938 121),Z4119⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1996 101),(R u112 Z3293 112),(R (R Z957 u20 20) u27 27)⟩,⟨(R Z1203 u20 20),Z2382,Z3745,(R Z1203 u20 20)⟩,⟨Z1548,Z2675,Z4007,Z1548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1599 79),(R u56 Z2768 56),(R Z4033 u20 20)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 (R Z1888 u5 5) 37),Z3105,Z4152⟩,⟨(R u21 Z1057 21),Z2135,Z3378,(R u21 Z1057 21)⟩,⟨Z1305,(R u112 (R Z2485 u80 80) 112),Z3905,Z1305⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1657 u80 80) u92 92),Z2823,(R Z4069 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1103 85),(R (R (R Z2273 u76 76) u100 100) u107 107),Z3496,(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),Z2583,(R Z3927 u76 76),(R u85 Z1475 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1728 36),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4092⟩,⟨Z922,(R u37 Z1961 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z922⟩,⟨(R u85 Z1156 85),(R u112 (R u78 Z2359 78) 112),Z3632,(R u85 Z1156 85)⟩,⟨Z1533,Z2646,Z3990,Z1533⟩⟩,⟨⟨Z473,Z1784,(R u121 Z2942 121),(R Z4125 u107 107)⟩,⟨Z969,(R u56 (R u36 Z2017 36) 56),(R u112 Z3300 112),Z969⟩,⟨Z1219,(R (R Z2406 u15 15) u48 48),Z3752,Z1219⟩,⟨(R (R Z1574 u15 15) u27 27),(R (R Z2696 u100 100) u120 120),Z4013,(R (R Z1574 u15 15) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 Z1584 91),(R u37 (R u21 Z2719 21) 37),(R Z4019 u20 20)⟩,⟨(R u78 Z502 78),(R u36 Z1825 36),(R u121 Z3027 121),(R Z4131 u107 107)⟩,⟨(R Z1036 u92 92),(R (R Z2060 u100 100) u120 120),(R Z3312 u120 120),(R Z1036 u92 92)⟩,⟨(R u57 Z1242 57),(R u112 (R u79 Z2418 79) 112),Z3773,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z70 65),Z1620,Z2799,(R Z4040 u107 107)⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1895 101),(R u57 Z3118 57),Z4159⟩,⟨(R u85 Z1065 85),(R Z2164 u122 122),Z3418,(R u85 Z1065 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2516 121),Z3912,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u37 (R u1 Z1677 1) 37),Z2851,Z4076⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1935 101),Z3188,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1109 85),(R u37 Z2291 37),Z3517,(R u85 Z1109 85)⟩,⟨Z1501,(R Z2593 u122 122),(R Z3934 u76 76),Z1501⟩⟩,⟨⟨(R Z400 u80 80),Z1756,(R u57 Z2926 57),Z4100⟩,⟨Z927,(R u37 Z1974 37),Z3258,Z927⟩,⟨(R u85 Z1171 85),(R u112 (R u78 Z2368 78) 112),Z3661,(R u85 Z1171 85)⟩,⟨(R u78 Z1540 78),(R u56 Z2652 56),(R Z3997 u107 107),(R u78 Z1540 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1588,(R u101 (R u85 Z2745 85) 101),(R (R Z4024 u20 20) u107 107)⟩,⟨(R (R Z509 u73 73) u76 76),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 (R u91 Z3040 91) 121),Z4143⟩,⟨(R Z1040 u92 92),(R u57 Z2074 57),Z3321,(R Z1040 u92 92)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u112 Z2467 112),Z3866,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,Z4045⟩,⟨(R u79 (R u75 Z762 75) 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z4166⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2169 u122 122),Z3447,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2560,Z3917,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z287 78),(R u101 (R u65 Z1703 65) 101),(R u56 Z2862 56),Z4082⟩,⟨Z900,(R u101 Z1939 101),(R Z3207 u122 122),Z900⟩,⟨(R u21 Z1130 21),Z2346,Z3524,(R u21 Z1130 21)⟩,⟨Z1513,(R (R Z2618 u59 59) u179 179),(R Z3939 u76 76),Z1513⟩⟩,⟨⟨(R Z405 u80 80),Z1765,(R u121 Z2935 121),Z4116⟩,⟨Z932,(R u101 Z1987 101),Z3262,Z932⟩,⟨(R u56 Z1192 56),(R u78 Z2373 78),Z3668,(R u56 Z1192 56)⟩,⟨Z1544,(R u56 (R u36 Z2659 36) 56),Z4003,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u91 (R u79 Z1596 79) 91),(R u56 Z2765 56),(R Z4029 u20 20)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u37 Z1880 37),(R (R Z3101 u92 92) u122 122),Z4148⟩,⟨(R u21 Z1048 21),(R (R Z2112 u73 73) u107 107),Z3327,(R u21 Z1048 21)⟩,⟨Z1293,(R u112 Z2478 112),(R Z3900 u20 20),Z1293⟩⟩,⟨⟨(R u36 Z148 36),(R (R Z1653 u80 80) u92 92),(R u56 Z2814 56),Z4065⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u37 Z1908 37),Z3166,(R (R (R Z799 u14 14) u15 15) u48 48)⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3488,(R u21 Z1081 21)⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R Z2567 u58 58) u178 178),(R Z3923 u76 76),(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1724 36),(R u56 Z2875 56),Z4088⟩,⟨(R Z906 u20 20),Z1958,Z3227,(R Z906 u20 20)⟩,⟨(R u21 Z1142 21),(R (R Z2353 u14 14) u48 48),Z3608,(R u21 Z1142 21)⟩,⟨(R u78 Z1529 78),Z2643,Z3984,(R u78 Z1529 78)⟩⟩,⟨⟨Z462,(R u36 Z1774 36),(R u121 Z2939 121),Z4121⟩,⟨(R (R Z958 u20 20) u27 27),(R u101 Z1998 101),Z3294,(R (R Z958 u20 20) u27 27)⟩,⟨Z1213,Z2394,Z3746,Z1213⟩,⟨Z1553,Z2677,Z4008,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1606,Z2770,Z4035⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1889 101),(R u57 Z3106 57),Z4153⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3385,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 (R Z2487 u80 80) 112),Z3907,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1658 u80 80) u92 92),Z2824,Z4071⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1931 u166 166),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1104 85),Z2276,Z3501,(R u85 Z1104 85)⟩,⟨(R u85 Z1481 85),(R Z2588 u122 122),(R Z3929 u76 76),(R u85 Z1481 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1729,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4093⟩,⟨Z923,(R u37 Z1969 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z923⟩,⟨(R u85 Z1157 85),(R u78 Z2362 78),Z3633,(R u85 Z1157 85)⟩,⟨(R u78 Z1536 78),Z2647,Z3991,(R u78 Z1536 78)⟩⟩,⟨⟨Z474,Z1785,(R u121 Z2943 121),(R Z4126 u107 107)⟩,⟨(R u91 Z971 91),(R u56 (R u36 Z2023 36) 56),(R u112 Z3302 112),(R u91 Z971 91)⟩,⟨Z1220,(R u112 Z2411 112),Z3754,Z1220⟩,⟨(R (R Z1579 u15 15) u27 27),(R (R Z2699 u100 100) u120 120),Z4014,(R (R Z1579 u15 15) u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
