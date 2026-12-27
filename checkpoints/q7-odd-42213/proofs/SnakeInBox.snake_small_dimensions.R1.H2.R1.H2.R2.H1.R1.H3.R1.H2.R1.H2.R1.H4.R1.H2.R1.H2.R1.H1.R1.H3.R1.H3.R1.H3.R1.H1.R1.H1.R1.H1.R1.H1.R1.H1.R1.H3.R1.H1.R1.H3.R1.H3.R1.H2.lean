import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2720287 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738221977629) (lf 13503516619794991923246) (lf 983107)) (node (lf 99516339658901) (lf 1026932878448541828) (lf 3178789) (lf 99516339658901)) (node (lf 18143888220177) (lf 7584096337) (lf 3457383) (lf 18143888220177)) (node (lf 15906218125) (lf 123160269373646) (lf 10469965852) (lf 15906218125))) (node (node (lf 1105927) (lf 12685058221) (lf 1085498367650955440) (lf 983126)) (node (lf 3691175955) (lf 1477237857751449668) (lf 3506485) (lf 3691175955)) (node (lf 123708011454617) (lf 1531274456545771588) (lf 3424633) (lf 123708011454617)) (node (lf 62126769446959) (lf 13134568226422340206628) (lf 1925288) (lf 62126769446959))) (node (node (lf 92919001325701) (lf 35738356260913) (lf 1802428) (lf 16107044971)) (node (lf 119307817394325) (lf 1053962173398220994) (lf 3490121) (lf 119307817394325)) (node (lf 1368103) (lf 6376104027) (lf 9664512016) (lf 1368103)) (node (lf 3691421747) (lf 66527500755045) (lf 548918) (lf 3691421747))) (node (node (lf 46731190509587) (lf 581699) (lf 3383707) (lf 46731190509587)) (node (lf 2214780943) (lf 6376005711) (lf 3490135) (lf 2214780943)) (node (lf 1532077) (lf 15101305045) (lf 15771828248) (lf 1532077)) (node (lf 103366241058964) (lf 1941739) (lf 12885737536) (lf 103366241058964)))) (node (node (node (lf 1597575) (lf 11658617006051033448476) (lf 16040714415) (lf 125358553464916)) (node (lf 117110136348821) (lf 5839052807) (lf 3309863) (lf 117110136348821)) (node (lf 35736342700049) (lf 132506252353743) (lf 3309933) (lf 35736342700049)) (node (lf 7449485359) (lf 1585320401457348640) (lf 983075) (lf 7449485359))) (node (node (lf 2617434119) (lf 1564735) (lf 679987) (lf 15772418144)) (node (lf 5838921751) (lf 647245) (lf 3522871) (lf 5838921751)) (node (lf 319523) (lf 121510599237781) (lf 3539321) (lf 319523)) (node (lf 11216124826914795126800) (lf 129757943210180) (lf 105565196386356) (lf 11216124826914795126800))) (node (node (lf 113809185431687) (lf 1441187619047702560) (lf 3162371) (lf 16107110512)) (node (lf 119857237680274) (lf 7315529805) (lf 3260747) (lf 119857237680274)) (node (lf 10847144907794593103878) (lf 1810525) (lf 85772107743256) (lf 10847144907794593103878)) (node (lf 3691405331) (lf 8121032807) (lf 15033172022) (lf 3691405331))) (node (node (lf 46731190542357) (lf 1630403) (lf 3490067) (lf 46731190542357)) (node (lf 6375858199) (lf 100949364644900102929432590) (lf 3342685) (lf 6375858199)) (node (lf 128655344124076) (lf 14832804045) (lf 98966515908636) (lf 128655344124076)) (node (lf 1396149973036613654) (lf 13429720636300764741676) (lf 12885884992) (lf 1396149973036613654)))) (node (node (node (lf 2483101701) (lf 12685107381) (lf 13577312605488510992464) (lf 131955623329876)) (node (lf 30238247673875) (lf 98531217821735768159698950) (lf 3244331) (lf 30238247673875)) (node (lf 88521223381137) (lf 1008921229322190992) (lf 3285391) (lf 88521223381137)) (node (lf 7449600047) (lf 1013431976714764496) (lf 1376323) (lf 7449600047))) (node (node (lf 13355786375) (lf 4362592311) (lf 3080313) (lf 15301697636)) (node (lf 18143619768329) (lf 1679555) (lf 3350935) (lf 18143619768329)) (node (lf 55528894275589) (lf 990910679573102740) (lf 3416479) (lf 55528894275589)) (node (lf 132504104607919) (lf 56631493189671) (lf 123157382692916) (lf 132504104607919))) (node (node (lf 1812111379) (lf 106115691421857) (lf 3252619) (lf 1812111379)) (node (lf 51129505521685) (lf 14027432133) (lf 3375445) (lf 51129505521685)) (node (lf 1044931881915957412) (lf 53332555767885) (lf 105563317338136) (lf 1044931881915957412)) (node (lf 1387141674136125460) (lf 132506789388457) (lf 1925174) (lf 1387141674136125460))) (node (node (lf 29139004465157) (lf 6778691653) (lf 3408153) (lf 29139004465157)) (node (lf 2214830105) (lf 8781650092566125265038) (lf 3440993) (lf 2214830105)) (node (lf 4094009381) (lf 6510338139) (lf 116558702215196) (lf 4094009381)) (node (lf 12819341499) (lf 16175177901) (lf 1597526) (lf 12819341499)))) (node (node (node (lf 4630814725) (lf 12953559221) (lf 132507192107241) (lf 835670)) (node (lf 5838675991) (lf 5436399625) (lf 3211569) (lf 5838675991)) (node (lf 123705863938193) (lf 6107619411) (lf 3359091) (lf 123705863938193)) (node (lf 12819226767) (lf 6913040483) (lf 15033761888) (lf 12819226767))) (node (node (lf 1677795333) (lf 12953575611) (lf 1702428286225432634) (lf 876646)) (node (lf 1261021641035644936) (lf 1794255) (lf 3547567) (lf 1261021641035644936)) (node (lf 99517145063557) (lf 1540282755446259734) (lf 9664118800) (lf 99517145063557)) (node (lf 132504104607917) (lf 13208337187768711561254) (lf 15772057652) (lf 132504104607917))) (node (node (lf 15944596496403) (lf 869299194305052832) (lf 3350935) (lf 15944596496403)) (node (lf 103914654638235) (lf 15906611405) (lf 3539285) (lf 103914654638235)) (node (lf 1044931881915941000) (lf 12839366271999406604316) (lf 123155503644696) (lf 1044931881915941000)) (node (lf 12617949348) (lf 893035) (lf 116561118134336) (lf 12617949348))) (node (node (lf 83417800140907063963435012) (lf 55531042021381) (lf 3522841) (lf 83417800140907063963435012)) (node (lf 6509830169) (lf 62128917192783) (lf 3375461) (lf 6509830169)) (node (lf 12685025453) (lf 6376087639) (lf 10469818396) (lf 12685025453)) (node (lf 35738222026805) (lf 1957999) (lf 15302418532) (lf 35738222026805))))) (node (node (node (node (lf 1106053) (lf 35738221912093) (lf 16175194319) (lf 1597560)) (node (lf 117108525703317) (lf 5839118407) (lf 3309861) (lf 117108525703317)) (node (lf 35736342732825) (lf 6510223377) (lf 3539303) (lf 35736342732825)) (node (lf 1433647) (lf 1843297) (lf 442403) (lf 1433647))) (node (node (lf 1543577607) (lf 12685058205) (lf 1085497268139327664) (lf 125359358771296)) (node (lf 47832446984211) (lf 1477237857080344584) (lf 3522869) (lf 47832446984211)) (node (lf 123708011454609) (lf 1531274456545771540) (lf 3449251) (lf 123708011454609)) (node (lf 62126769446957) (lf 13134550210374361710628) (lf 16107503728) (lf 62126769446957))) (node (node (lf 92919001391241) (lf 35738356260897) (lf 15839494332) (lf 16108052592)) (node (lf 119307280490633) (lf 1679437) (lf 3162443) (lf 119307280490633)) (node (lf 56628540203047) (lf 6241869851) (lf 15771762704) (lf 56628540203047)) (node (lf 3959857203) (lf 7047274597) (lf 1597494) (lf 3959857203))) (node (node (lf 46732801122323) (lf 680003) (lf 3178761) (lf 46732801122323)) (node (lf 4228128791) (lf 7449747535) (lf 3539287) (lf 4228128791)) (node (lf 1532079) (lf 123709890928797) (lf 131951596797976) (lf 1532079)) (node (lf 1396149973036711974) (lf 1958123) (lf 12885778496) (lf 1396149973036711974)))) (node (node (node (lf 1597587) (lf 106115557187765) (lf 1080995317913600174) (lf 14227914836)) (node (lf 6641530511650192507012) (lf 6912794631) (lf 3326247) (lf 6641530511650192507012)) (node (lf 53328528744465) (lf 132506252353741) (lf 3342701) (lf 53328528744465)) (node (lf 4228243495) (lf 12986944728738600452128) (lf 12080971828) (lf 4228243495))) (node (node (lf 4764917767) (lf 35738356244535) (lf 1666398938913718322) (lf 131956428636256)) (node (lf 47832446984199) (lf 745551) (lf 3359035) (lf 47832446984199)) (node (lf 417827) (lf 120960776315076) (lf 3187075) (lf 417827)) (node (lf 106114751783081) (lf 129757943210148) (lf 13087703092) (lf 106114751783081))) (node (node (lf 113259362508934) (lf 1441187619047604256) (lf 3187075) (lf 113259362508934)) (node (lf 1286173) (lf 6241755205) (lf 3293515) (lf 1286173)) (node (lf 96218610196615) (lf 53332555817045) (lf 11275534360) (lf 96218610196615)) (node (lf 1482805) (lf 66528037642341) (lf 15301640246) (lf 1482805))) (node (node (lf 29138736029701) (lf 1613893) (lf 3178773) (lf 29138736029701)) (node (lf 10551960966120767406094) (lf 14966989007) (lf 3318163) (lf 10551960966120767406094)) (node (lf 3288703013) (lf 14832803997) (lf 10469425180) (lf 3288703013)) (node (lf 4228358203) (lf 16175177957) (lf 14227767363) (lf 4228358203)))) (node (node (node (lf 4630585349) (lf 12685107357) (lf 13577312605488510992432) (lf 14228062292)) (node (lf 47830433718291) (lf 13356253318) (lf 3260715) (lf 47830433718291)) (node (lf 106113677893785) (lf 5839167571) (lf 3342703) (lf 106113677893785)) (node (lf 11879702695) (lf 1013431976714764448) (lf 1597608) (lf 11879702695))) (node (node (lf 11208417415) (lf 4362592303) (lf 25233924200) (lf 15772450916)) (node (lf 18143619751945) (lf 1794253) (lf 3375425) (lf 18143619751945)) (node (lf 10773132750418740527108) (lf 1540282755446358086) (lf 3383707) (lf 10773132750418740527108)) (node (lf 106114751766697) (lf 61029808136231) (lf 125356405981236) (lf 106114751766697))) (node (node (lf 82814444134824463330082835) (lf 106115557105825) (lf 3260675) (lf 82814444134824463330082835)) (node (lf 51131384602653) (lf 14832771277) (lf 3391829) (lf 51131384602653)) (node (lf 8560081976655523119240) (lf 53332555767837) (lf 13087473688) (lf 8560081976655523119240)) (node (lf 1387137825643986964) (lf 16108036324) (lf 16107044918) (lf 1387137825643986964))) (node (node (lf 46731190509573) (lf 5704818693) (lf 3424537) (lf 46731190509573)) (node (lf 4362346525) (lf 1712209) (lf 3473761) (lf 4362346525)) (node (lf 7315234853) (lf 53332690001999) (lf 10469687324) (lf 7315234853)) (node (lf 12685107355) (lf 15906676941) (lf 15033172035) (lf 12685107355)))) (node (node (node (lf 11074084997) (lf 106115557073053) (lf 132507192107185) (lf 876630)) (node (lf 30238247673863) (lf 7047012361) (lf 3244337) (lf 30238247673863)) (node (lf 123708011454621) (lf 5839151123) (lf 3252619) (lf 123708011454621)) (node (lf 16040583343) (lf 1876069) (lf 15302197348) (lf 16040583343))) (node (node (lf 1677860873) (lf 12953575599) (lf 15906611389) (lf 1925222)) (node (lf 1261025489527685128) (lf 1925327) (lf 3342663) (lf 1261025489527685128)) (node (lf 125906229469349) (lf 123709622493337) (lf 13087408144) (lf 125906229469349)) (node (lf 106114751733905) (lf 13208364209916567142438) (lf 131953475846196) (lf 106114751733905))) (node (node (lf 29138736029715) (lf 106115624206496) (lf 3416479) (lf 29138736029715)) (node (lf 103914654638229) (lf 15906480269) (lf 3359063) (lf 103914654638229)) (node (lf 483373) (lf 12839352759550854397980) (lf 125354526933016) (lf 483373)) (node (lf 12617949332) (lf 909419) (lf 12885606464) (lf 12617949332))) (node (node (lf 83418980840616371454885892) (lf 125908377247941) (lf 3440927) (lf 83418980840616371454885892)) (node (lf 4362346513) (lf 6510223437) (lf 3391845) (lf 4362346513)) (node (lf 15906250925) (lf 6376054863) (lf 10469859356) (lf 15906250925)) (node (lf 35738222026781) (lf 62129856897103) (lf 835651) (lf 35738222026781))))) (node (node (node (node (lf 1204357) (lf 33538661785629) (lf 16175194287) (lf 14227783764)) (node (lf 99516071190661) (lf 6912860231) (lf 3211559) (lf 99516071190661)) (node (lf 53328528777241) (lf 7583965201) (lf 3178861) (lf 53328528777241)) (node (lf 3288719399) (lf 1585320401457348688) (lf 704547) (lf 3288719399))) (node (node (lf 2617319431) (lf 12684992669) (lf 811091) (lf 15033221216)) (node (lf 3691175943) (lf 1477237857751449608) (lf 3359031) (lf 3691175943)) (node (lf 864779649611399312) (lf 1531270608053633044) (lf 3473785) (lf 864779649611399312)) (node (lf 62126769446929) (lf 130307766132933) (lf 1376376) (lf 62126769446929))) (node (node (lf 918828892453707908) (lf 11806208975238779502624) (lf 15839494332) (lf 983147)) (node (lf 720660063086346376) (lf 5436448837) (lf 3195211) (lf 720660063086346376)) (node (lf 56628540137479) (lf 14967087323) (lf 131951059927056) (lf 56628540137479)) (node (lf 3557187603) (lf 66528037642343) (lf 14227767350) (lf 3557187603))) (node (node (lf 15944596496389) (lf 811075) (lf 3211529) (lf 15944596496389)) (node (lf 6375612439) (lf 6375989319) (lf 3195229) (lf 6375612439)) (node (lf 1925295) (lf 15101305037) (lf 10201530392) (lf 1925295)) (node (lf 1396149973036711958) (lf 1941613) (lf 15772155968) (lf 1396149973036711958)))) (node (node (node (lf 106662426886276) (lf 106115557187741) (lf 1974385) (lf 14227955796)) (node (lf 1237015) (lf 56630687948871) (lf 3162411) (lf 1237015)) (node (lf 53330676293657) (lf 123709085556881) (lf 3211631) (lf 53330676293657)) (node (lf 7449468967) (lf 1585320401457250336) (lf 1376310) (lf 7449468967))) (node (node (lf 4765048839) (lf 4362592315) (lf 25233924200) (lf 15033368672)) (node (lf 10134634630) (lf 12175328519692063703106) (lf 3277117) (lf 10134634630)) (node (lf 1351717) (lf 120960776315028) (lf 3219847) (lf 1351717)) (node (lf 132503030849705) (lf 127558718357668) (lf 116560312827956) (lf 132503030849705))) (node (node (lf 7674638247921714299016) (lf 1441187618913386528) (lf 3195139) (lf 7674638247921714299016)) (node (lf 51129237069845) (lf 7315497029) (lf 3342667) (lf 51129237069845)) (node (lf 11678310534) (lf 53332555816989) (lf 98966247473176) (lf 11678310534)) (node (lf 33538661720085) (lf 8121032805) (lf 835638) (lf 33538661720085))) (node (node (lf 46730922074117) (lf 5704884293) (lf 3277077) (lf 46730922074117)) (node (lf 10551960982613844508694) (lf 16040730831) (lf 3375457) (lf 10551960982613844508694)) (node (lf 4094042157) (lf 1826911) (lf 105563585773596) (lf 4094042157)) (node (lf 4094124083) (lf 132507057823949) (lf 14228676692) (lf 4094124083)))) (node (node (node (lf 2483200005) (lf 106115557138605) (lf 13577312605488242360368) (lf 15033172054)) (node (lf 1677910023) (lf 5436399685) (lf 3309867) (lf 1677910023)) (node (lf 123705863938201) (lf 6107603027) (lf 3457393) (lf 123705863938201)) (node (lf 12819243183) (lf 1013431976714698912) (lf 14228455508) (lf 12819243183))) (node (node (lf 1122313) (lf 4228341815) (lf 25233924200) (lf 131956697071716)) (node (lf 10330320810210796666888) (lf 1925325) (lf 3440961) (lf 10330320810210796666888)) (node (lf 10773348923200854310916) (lf 1540282755446358038) (lf 85771570872336) (lf 10773348923200854310916)) (node (lf 132503030833321) (lf 13208364209916567371846) (lf 12080431156) (lf 132503030833321))) (node (node (lf 10403094675) (lf 106115624304816) (lf 3293443) (lf 10403094675)) (node (lf 51131384569877) (lf 15906513101) (lf 3473749) (lf 51131384569877)) (node (lf 1044928033423917192) (lf 53332555702301) (lf 116558433779736) (lf 1044928033423917192)) (node (lf 1387141674136010772) (lf 15638233256) (lf 983094) (lf 1387141674136010772))) (node (node (lf 46732801187861) (lf 6778560517) (lf 3473689) (lf 46732801187861)) (node (lf 6509830173) (lf 6510223439) (lf 3490145) (lf 6509830173)) (node (lf 7315365933) (lf 6510338135) (lf 123155772080156) (lf 7315365933)) (node (lf 104466222637210) (lf 15906676909) (lf 15033983072) (lf 104466222637210)))) (node (node (node (lf 11074183301) (lf 12953559213) (lf 1085498367919587504) (lf 1925206)) (node (lf 47830433718279) (lf 5436383241) (lf 3375413) (lf 47830433718279)) (node (lf 106113677861009) (lf 1744981) (lf 3375481) (lf 106113677861009)) (node (lf 8781505959783715618958) (lf 55531981545509) (lf 1376358) (lf 8781505959783715618958))) (node (node (lf 9739988966106397196292) (lf 105565935583406) (lf 1933532) (lf 16107044966)) (node (lf 1261025489527668744) (lf 1794243) (lf 3408201) (lf 1261025489527668744)) (node (lf 1026915284316102788) (lf 14564360344) (lf 116557896908816) (lf 1026915284316102788)) (node (lf 132504104607913) (lf 1908841) (lf 12080578612) (lf 132504104607913))) (node (node (lf 46730922074131) (lf 106115489988768) (lf 3449251) (lf 46730922074131)) (node (lf 8117414157133615890572) (lf 1695823) (lf 3424599) (lf 8117414157133615890572)) (node (lf 10994736881380318609442) (lf 15101305051) (lf 10201382936) (lf 10994736881380318609442)) (node (lf 12148048020) (lf 876643) (lf 123158187999296) (lf 12148048020))) (node (node (lf 99516071190675) (lf 125908377182341) (lf 3490079) (lf 99516071190675)) (node (lf 6509830161) (lf 7583965261) (lf 3457381) (lf 6509830161)) (node (lf 15906218149) (lf 15101321435) (lf 15771861020) (lf 15906218149)) (node (lf 33539064504349) (lf 62129856897071) (lf 876611) (lf 33539064504349))))) (node (node (node (node (lf 1597573) (lf 11658630518499585654812) (lf 132507191861423) (lf 123159530176596)) (node (lf 117110136316053) (lf 6912925767) (lf 3227943) (lf 117110136316053)) (node (lf 53328528777233) (lf 62128917192721) (lf 3260781) (lf 53328528777233)) (node (lf 4228259887) (lf 12986944728738600452128) (lf 835619) (lf 4228259887))) (node (node (lf 4764803079) (lf 7084401006900703232156) (lf 811059) (lf 15033262176)) (node (lf 5838659591) (lf 1477237857751433224) (lf 3506487) (lf 5838659591)) (node (lf 303139) (lf 1531274456545656852) (lf 3506553) (lf 303139)) (node (lf 11215908654132681342992) (lf 130307497435301) (lf 12080037940) (lf 11215908654132681342992))) (node (node (lf 9961593105863934074886) (lf 1441187619047702576) (lf 15973728446) (lf 1925240)) (node (lf 102265051635858) (lf 6241787981) (lf 3244363) (lf 102265051635858)) (node (lf 10846928735012479320070) (lf 122060556427418) (lf 9664659472) (lf 10846928735012479320070)) (node (lf 3959873587) (lf 7584161895) (lf 704566) (lf 3959873587))) (node (node (lf 29139004497941) (lf 1614019) (lf 3211535) (lf 29139004497941)) (node (lf 6375858209) (lf 7449862223) (lf 3277149) (lf 6375858209)) (node (lf 1925307) (lf 15101304989) (lf 11275567132) (lf 1925307)) (node (lf 1396146124410372118) (lf 13429734148749316948012) (lf 131954281152576) (lf 1396146124410372118)))) (node (node (node (lf 1409359877) (lf 12953559227) (lf 62129722499121) (lf 15772319828)) (node (lf 1677910035) (lf 56630687883271) (lf 3195179) (lf 1677910035)) (node (lf 53330676293649) (lf 132506252353681) (lf 3244399) (lf 53330676293649)) (node (lf 4228243471) (lf 1585320401323032608) (lf 12886278208) (lf 4228243471))) (node (node (lf 11208302727) (lf 35738356211759) (lf 25233924200) (lf 15301656676)) (node (lf 1253401) (lf 1695949) (lf 3309885) (lf 1253401)) (node (lf 55528894341157) (lf 120960574849172) (lf 3342715) (lf 55528894341157)) (node (lf 106114751783057) (lf 57731273252903) (lf 12080300084) (lf 106114751783057))) (node (node (lf 1543675923) (lf 106115691421873) (lf 3227907) (lf 1543675923)) (node (lf 51131384569883) (lf 7315628109) (lf 3359055) (lf 51131384569883)) (node (lf 792726454291169416) (lf 51133398294557) (lf 10200989720) (lf 792726454291169416)) (node (lf 1387141674136125476) (lf 8121098345) (lf 876598) (lf 1387141674136125476))) (node (node (lf 46732801155093) (lf 6778626117) (lf 3375385) (lf 46732801155093)) (node (lf 1318945) (lf 14966972559) (lf 3408225) (lf 1318945)) (node (lf 7315267629) (lf 53332690034775) (lf 13087506460) (lf 7315267629)) (node (lf 94905178124558541550665754) (lf 16175177933) (lf 704579) (lf 94905178124558541550665754)))) (node (node (node (lf 4630683653) (lf 106115557138589) (lf 13577312604388730732592) (lf 15301640278)) (node (lf 3691192343) (lf 4765294601) (lf 3326251) (lf 3691192343)) (node (lf 106113677893777) (lf 5704933395) (lf 3482023) (lf 106113677893777)) (node (lf 16040468655) (lf 1013430876934635680) (lf 1376342) (lf 16040468655))) (node (node (lf 1677795335) (lf 4228309039) (lf 8255135803) (lf 15301804132)) (node (lf 1261025489527685140) (lf 1695939) (lf 3522881) (lf 1261025489527685140)) (node (lf 125905692598437) (lf 1540278906820018198) (lf 98965710602256) (lf 125905692598437)) (node (lf 106114751766673) (lf 13208364209916567371814) (lf 12080472116) (lf 106114751766673))) (node (node (lf 1220629) (lf 106115624304800) (lf 3326211) (lf 1220629)) (node (lf 88521223397525) (lf 15906480325) (lf 3490133) (lf 88521223397525)) (node (lf 1044931881915957384) (lf 51132995575837) (lf 10201251864) (lf 1044931881915957384)) (node (lf 103915996881045) (lf 1925227) (lf 13087801408) (lf 103915996881045))) (node (node (lf 46732801122309) (lf 55531042086981) (lf 3490073) (lf 46732801122309)) (node (lf 4362346521) (lf 7583965263) (lf 3514795) (lf 4362346521)) (node (lf 11879686309) (lf 6510338127) (lf 125354795368476) (lf 11879686309)) (node (lf 1548349) (lf 8855504637150434525356) (lf 15301640259) (lf 1548349)))) (node (node (node (lf 13221666949) (lf 12953559197) (lf 1085498367919390896) (lf 16107044950)) (node (lf 47832447000599) (lf 7047094281) (lf 3391797) (lf 47832447000599)) (node (lf 123705863905425) (lf 51132995510293) (lf 3408249) (lf 123705863905425)) (node (lf 1450033) (lf 13134568226422340206660) (lf 1376363) (lf 1450033))) (node (node (lf 92919001325703) (lf 1581121) (lf 1933500) (lf 983142)) (node (lf 88520954912905) (lf 1925339) (lf 3457353) (lf 88520954912905)) (node (lf 1026919682631049348) (lf 15034163352) (lf 9664380944) (lf 1026919682631049348)) (node (lf 132504104607889) (lf 62129454243941) (lf 12885426230) (lf 132504104607889))) (node (node (lf 29139004465171) (lf 565315) (lf 3547567) (lf 29139004465171)) (node (lf 2214813719) (lf 5436465223) (lf 3473751) (lf 2214813719)) (node (lf 1433773) (lf 14832853205) (lf 10201423896) (lf 1433773)) (node (lf 103366241058964) (lf 1007723) (lf 125357211287616) (lf 103366241058964))) (node (node (lf 117110136283283) (lf 954875284410613892) (lf 3522847) (lf 117110136283283)) (node (lf 6510092321) (lf 62128917192781) (lf 3359079) (lf 6510092321)) (node (lf 15906349229) (lf 15101321423) (lf 131951865233436) (lf 15906349229)) (node (lf 35738221977645) (lf 13503521126143666798638) (lf 1925187) (lf 35738221977645))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9221efc3df0871 0xcca21cc0f30462 0x148c278464b850e 0xc4c19a464d88e6) (w 0x8e411d81688c9f 0x13ee29884fa8473 0x11bc23084db0671 0xdd4329c0bb0ca3)) (q (w 0x195e1ba83388cab 0x19660e0806f03a1 0x79a32dc53309b5 0x129232ec3b9084e) (w 0x794237865f8a66 0x198603781c1016e 0x112422584810269 0x27c05b46638002))) (q (q (w 0x114024804c8ccb 0x7c14040458582 0x10f4195832d07d6 0x35c02a80c68093) (w 0xcd432d846e809b 0x35e214833480ab 0x2a4333c1c103c9 0x19ae05483368cd3)) (q (w 0x19c0e8466d8626 0x19c621482010cdf 0x182232bc0990cad 0xed2339c61107d6) (w 0x21c19646758732 0x136c29984d08cef 0x118428c842a8cf3 0x14661f5843c8857)))) (q (q (q (w 0x19f62f3867b8bbe 0x1102283c5110a0d 0x1a062a8867f8432 0xe2a341c53309d9) (w 0x137a277c45b09de 0x1272342c5010a2e 0x10941d146878cbe 0x1a2e29884d28d13)) (q (w 0x117622e85210861 0x13d2341c68309b5 0x13bc26944f589ee 0x116c28f843089df) (w 0xc4c19284d30d1b 0x117622e84b48d1f 0xf0431146918496 0x1a5632f84b28d27))) (q (q (w 0x8e234bc1b302d1 0x1a3424f46998c1e 0x1a6e0e081d30d1b 0x110a34ec1c103a5) (w 0x1a861a4869f87ca 0x1a8e2de80870c25 0x132a352c3eb0889 0x574156849509d6)) (q (w 0x1aa60de82548d4f 0x1aae1f584050839 0x125a356c1f70881 0x147a24bc15d08b2) (w 0xe8a357c49f0a62 0x88c22046b1884e 0x1ad61b5832c8d67 0x3235bc531093d))))) (q (q (q (q (w 0x13dc25046038c06 0x135235dc4d70d73 0xe8c19284fd0a2e 0x158c1e5855a89ab) (w 0x1afe1b586b28d7b 0x16a226bc4f709ad 0x176a360c5b10242 0x1772361c6150242)) (q (w 0x1482362c1150226 0x1b1e25a85218a46 0x1b2e12586c9885e 0x13fa366c68b0a3d) (w 0xfac20e44ff8a66 0x1b4621483248d9f 0x110224ac49502b9 0xd9c35946d386c2))) (q (q (w 0x1b5e366842c8dab 0x1b66089821f04b9 0x79a36dc6950491 0x113a252c461094a) (w 0x424886dd8a36 0x84411081688dbf 0x436e84c68dc3 0x7040e746dd855a)) (q (w 0x1b9621381e28dc7 0x5a2373c1c103c5 0x115a112c213044a 0x13dc270445788b2) (w 0xc8a270c4a708b3 0xe3a374c35300ea 0x13840f346eb8602 0x195604c86548ddb)))) (q (q (q (w 0x11e2260c4f70981 0x9c4190447988be 0x15a603485688ddf 0x113e228844f0001) (w 0x11460e984290645 0x12a2378c2710b95 0x1bc34e44a988be 0x117e22f84a28de7)) (q (w 0xa82251c6df02b9 0x12440ae46df8602 0x131e26382ac8923 0x145237ac20b02d1) (w 0x13ce27985158a2e 0x11c237bc097016d 0x12f2298c49f0a62 0x1b440e944bd89f6))) (q (q (w 0x116e22d849f09a6 0x12fa24fc06f03a5 0x15a223ac4750a2e 0x1a2c23844bf80de) (w 0x112c224800089a7 0x112e37683368893 0x134e19184d3016d 0x134423084db066d)) (q (w 0x3e432a45698646 0x11ce29184728cab 0x15ca376c23103d1 0xe405e46f986a6) (w 0x118426d86568df7 0x79a37ec4ed08c3 0xcda37fc3370852 0x1ac05e47018852)))))) (q (q (q (q (q (w 0x1c161ba838c8e07 0x2dc23b86b903a1 0xce4341838c8d73 0x23604680c48e0f) (w 0xe22384c2310dcd 0x85437a470b81fe 0x1a1e34381d08deb 0xed227cc53309f1)) (q (w 0x1c3e19b870d884a 0x96c12b81af0de9 0x95c1fa8238835f 0x8e2388c219087e) (w 0x6de12b825d036e 0x782389c17b087d 0xc8a0bbc25d02ee 0x5a238ac64f0cf2))) (q (q (w 0x76238bc20d0436 0x2d20b0c161027a 0xee223ac2a508ea 0xa1c2b44719884a) (w 0x6c412d45698626 0x1c761f2843e8e37 0x13f2280c5170a01 0x2040f044fd8a2e)) (q (w 0x1c7e1a484408a2f 0x1c6419b47218642 0x1c9632d851c8e47 0xa1c393c42d0672) (w 0x10b439283348e53 0x1b34191472b8626 0xfac21f46cd885a 0xe8c27c84da8e5b)))) (q (q (q (w 0xe641438271066e 0x1cbe392842c89f3 0x174a22bc4570001 0x33407647318152) (w 0x134423d83250642 0x136c26e85330a46 0x3361898271066a 0x10b223dc399076d)) (q (w 0x12e425b44d18a3e 0x136e1cc83b8896f 0xd8419644dd850e 0x87410781688a47) (w 0x1c5618987148e67 0x97223fc4b908fd 0x10fa25cc2150372 0x8640ed473587c2))) (q (q (w 0x1ce605485cc8e6f 0x9fa205c3e30815 0x99c140427f84ce 0x9a613482928503) (w 0xfa2149c3e107ed 0xf641f343e987b2 0x51e094814687cf 0xa420a4c1290291)) (q (w 0x49c099429184c2 0xfde1ed83fe8267 0x4d21ffc3db0801 0xf0c26e4135824e) (w 0x137605486ec8803 0x122376c2210e25 0x240224049857a 0x49e0938662808b))))) (q (q (q (q (w 0x222ac4550001 0x114c000444d889a 0x14e23480528003 0x572229c48d02b9) (w 0x124c0ae4469891e 0x7be25581ee82bb 0xab2246c4c30559 0x1324156448f898a)) (q (w 0x12ae26582ac8927 0xba2156c4cd0559 0x14bc1ef42e9899e 0x7be29981ee87bf) (w 0x11da174c53305d1 0x13dc23e447789ee 0x14e27b805288fb 0x1232229c52b08a5))) (q (q (w 0x14b4272448d8a56 0x1136296844c8987 0x123a234c52d08d1 0x146c243448f8a5a) (w 0x62888000890f 0x124a0aec51102b9 0x13ac22a44938a22 0x12ae27584aa88ab)) (q (w 0x32245c4b10915 0x99c00642b7856e 0xac6158800c84cf 0x3215ec2bd0019) (w 0x17e400644b18b26 0x13262f6800c898b 0x32265c5d70019 0x170c00644cd8be2)))) (q (q (q (w 0x13962a9800c899f 0x32275c5f50019 0x14ec00644f78b56 0x362b7800c8a23) (w 0xb02005c00b0581 0x241604007800e 0x12615980488013 0x13e2022c0030089)) (q (w 0x1b2412642b38786 0x19a434a82448583 0x70c25144f98462 0x2c30144a3838a) (w 0x146e32380070012 0x14ae11880a903c9 0x22296c4a903c9 0x1102297c37d06fe))) (q (q (w 0x14ee149853382fe 0x10f4198855385ae 0x7422c9c3610adf 0x7042d5c42f0d5e) (w 0x175e36382488b87 0x10ba2f6c2010581 0xb3435345d78bae 0xe841d183d902de)) (q (w 0x17d614385b48be3 0x17e61bd83790955 0x1b2a331c1c10a55 0x1b2421c4695834a) (w 0x1b1e1e686088873 0x1b2e1e083cb0c79 0xe4229dc53b0879 0xcaa389c37f0612))))))) (q (q (q (q (q (q (w 0x154e1b0843d0aa6 0x13e239dc3cd0b65 0x1a1c33444f98402 0x762343c2310382) (w 0x5860b0801d803a 0x1b7618b83150db9 0xe8a39ec301054d 0x15c21281e1025a)) (q (w 0xa4a39fc3270642 0x13ec39f474182fa 0xb643a0473f8d16 0x1d0621f844103b2) (w 0x1adc34586d103a1 0x5860b081da8e87 0xab23a2c091089d 0x105a3a3c2f905fe))) (q (q (w 0xe22350c38f0d42 0xf6c209474986e2 0x14241f4474b87b2 0x7240f245098956) (w 0xc823a7c0910e9b 0xd2c3a447518696 0x17404780b68e93 0x1d5621481e48ea7)) (q (w 0x1d5e104815d0959 0xcb2000c00108d9 0x1152236c36b0112 0x2c265475980b2) (w 0xc8a3adc0070012 0x1d123aec4430692 0x8a412c47458136 0x123428283e68ebf)))) (q (q (q (w 0xf640b782c9091b 0x12361ec848c8a0b 0x7a21f3c16f07cd 0x1ea3b0c187030a) (w 0xac1dc40018002 0x6240c2847a8057 0x13f627e852480f7 0x1d8e1cc84330742)) (q (w 0xb9617282e70769 0x14a2015c0290055 0x10cc05d876588f2 0xb2616483e68ecf) (w 0xd6a1f3c399073d 0x113c273805d00b2 0x178a3b4c4c70926 0xb3c1cf476b8cfe))) (q (q (w 0x1dbe3b284348edb 0x13123b8c3f10279 0x1316003800b0012 0xe7a3adc5e50eb5) (w 0x10fa3b9c3d907ba 0x13323bac22107e2 0x187400580070012 0x11cc25a82488eef)) (q (w 0x12d6003828088e7 0x1d42281c4a90a05 0x6c40b44751862a 0x1dd411c41b98372) (w 0x12cc32f81e48eeb 0x105c279838a8ef3 0x7600e81da8717 0x13ce1f783690879))))) (q (q (q (q (w 0x10fc00e877103b1 0x1ee03d824a803b 0x1dc604b823103c9 0xe323bdc2d70501) (w 0xd40a942e585ca 0x8bc0a181e282a7 0x1dfe0a281e68efb 0x125424884550e8a)) (q (w 0xb8c16f83b48f03 0xfda172c2e505c7 0x4b40ee47838a1a 0x1e1e1bb838c8f0b) (w 0x10b23c4c1730265 0xe24278c4f10a42 0x1e2e18986cc8a43 0x5de11c821502ed))) (q (q (w 0xcc23c6c3c90859 0x13ec268478f86c2 0x1e4613882a289a3 0xe24276865b0669) (w 0x1e56278838c8f27 0x1e5e2cd83cb0b45 0x1e523ccc3cf0859 0x193a3cdc3cf0602)) (q (w 0xa1c383479d8cb6 0xed23cfc30106ea 0x95a3d0c3fb050a 0x193a3d1c4b90472) (w 0xf242ce47a58152 0x7600e87408f4f 0x168a278c4f1071d 0x41c3cd47a9878a)))) (q (q (q (w 0x1c6638c864a8f57 0x1c523d6c3cf0b45 0x3fc38247af8152 0x1ec628e842c8e0b) (w 0x11023d9c2870671 0x12323dac21f06d6 0x1a141dc448d82e6 0x196c27f870e8f6f)) (q (w 0x1ee60cb84468e1f 0xe823cec79d08dd 0x1e4a3ddc399077e 0x27c19b47bd8632) (w 0x1c9639284308f7f 0x7423e0c65f0a39 0x7c19647c38382 0x11e405b47c58656))) (q (q (w 0x1f2603380b68f8f 0x147432d866b0bdd 0x19ae13182610862 0x1f2e1ba80f50f25) (w 0x17062e0866b0c01 0x1b7a335c33b0ced 0x130412f8261079e 0xe7a33bc4310a4e)) (q (w 0xe5227ec42f09fa 0x1c9419b46df861e 0x1f3e09d81e08f9b 0x111a3e8c5290861) (w 0xf3c21c47d386fe 0x1f5e03a81d08fab 0x11023ecc5270861 0x1cbc3df47db843e)))))) (q (q (q (q (q (w 0x1f7610c81e08e5f 0x10fa3efc36b0885 0x8a40f247e1843a 0xfd43f047e3812e) (w 0x14a425487708fc3 0x14b629684e28fcb 0x1f9e22f86ad0cb1 0x92a3bcc7790491)) (q (w 0x129a3f4c23101fe 0x1dc411880ed08fa 0xfac1d5447d812e 0x1fb601d80ba8fd7) (w 0x7423f7c03f02ad 0x20c35a47f18402 0x1fd61b387da8fe7 0x1f623fbc1210725))) (q (q (w 0x1fe605d87d988ee 0x1fee11880f70491 0x14aa3fec13b03b9 0x1f1a3ffc5290952) (w 0x1f1e2198529012e 0x97222ec45d0499 0xdf41a348018376 0xbac1768446868f)) (q (w 0x201616a843c9007 0x201e21182ed0839 0x1072337c1c10cdd 0xdd41c44809880e) (w 0x107a406c0f51017 0x1b5c190480f9006 0x97c1e0839e8daf 0xf34216426584ca)))) (q (q (q (w 0x204e0c683f69023 0x10f240ac3610655 0x1f40ee481786c2 0x35c0f348198276) (w 0x1c00584c89037 0x132240ec60f0012 0x76240fc07d010a 0x6ac34b48218276)) (q (w 0x1f3618987cc8d2f 0x208e16783410559 0x1bc2b686b30b51 0x6340a3482580d2) (w 0xe32413c3b50772 0x1e82058c2a50162 0x1dc22b47a1878e 0x2c272482980c6))) (q (q (w 0x20ae2b080070012 0xf24416c3cf0c79 0x27c06b81e4905f 0x5a2418c65b0cbe) (w 0x110421e817f03e2 0x20d607887c89067 0xcd2251c4a303a1 0x1c9618980990e4a)) (q (w 0x196c0f3802d066d 0x2ac294851d0952 0x129c22c864e906f 0x2da22cc6690152) (w 0xc4c15944a78ede 0x11ce23980b68567 0x2f241cc3750e55 0x2da3b2c4310eca))))) (q (q (q (q (w 0xf242c3483b8fb2 0x20f632f87b08b0f 0x2a421987c103cd 0x160c2c2812b0252) (w 0xa4c21f41298b12 0x4a42c385888257 0x160e10c88208253 0x111a001c0030501)) (q (w 0x9fa2c2c3f906da 0xc0c1c7427f85ae 0x82e10588208b0f 0x12e437a82390e35) (w 0x3e440544b98f46 0x1bd607c838c8b13 0x60616d81810525 0xe5a16dc11d04b5))) (q (q (w 0x4843fb82eb85d6 0x1e8e0fb86d28e37 0xb22405c2c706b5 0x21c40f42c9881e) (w 0x136e1e084da903f 0x201223dc3c108f5 0xf64411480585a6 0x1261af80489047)) (q (w 0x1d8a27cc0f309f1 0x103c28247638782 0x14161ec8508881f 0xab223ec0f708f9) (w 0x1d62284c34b06a2 0x372032c12900ca 0x4c40e940dd8302 0x197c32d881a8303)))) (q (q (q (w 0xc6c04983368eb3 0xe4a41fc2871037 0x1e7405b4841867a 0x7ac0f681e28f3b) (w 0x61c37283b69087 0xa1c1da46e58312 0x2e2422c399076b 0x18cc2624847813e)) (q (w 0xfc41108444898b 0x18ce14383368443 0x4a4224846b00f1 0xa06140832e80f3) (w 0x1cd2235c0870e6d 0x1a0c19c48498432 0x212e04381da8d07 0x14d2426c3750a41))) (q (q (w 0x1442427c0f501fa 0x150c00480070016 0xbae17583928a23 0x1412428c3670885) (w 0x1416208841502de 0x214e04c83790669 0x215604c80f70175 0x215e1c682c70711)) (q (w 0x11222f8c1290be1 0x4a422644498252 0x1b7609486dc889b 0x113a22bc12908ad) (w 0x4a422a444f8252 0x1256094849488ab 0x124224bc129092d 0x4a422944918252)))))))) (q (q (q (q (q (q (q (w 0x11a6094846888a7 0x1a9a0aec12902b9 0x4a43ab46a78252 0x1da609487688eaf) (w 0x1d12000c1290001 0x4a43c047458252 0x128e09484a28f03 0x108a094c1291051)) (q (w 0x522414c19f05e6 0x139a42cc4550912 0x115424a485b8926 0x1154244814690bb) (w 0x120a027c04f0056 0x121c0a3485f88aa 0xc0420a41478922 0x218e04f879c90c3))) (q (q (w 0x2c003800909d5 0x115c15644eb8c52 0x1dd4354854a90cb 0x13c2433c2190ac2) (w 0x65c12c80ef0602 0x15742b1840b078a 0x864415835d0ab2 0x152a0cbc2d90692)) (q (w 0x5ec14981690416 0x65c20482550ac2 0x19fc10c843f05b2 0x14820bdc56510ce) (w 0x15543da854901ea 0x156405481978e56 0xdb41a2882b06fe 0x155c1e2817b088e)))) (q (q (q (w 0xd242ae85650a9e 0x86421f867f05b2 0x15220bdc8670ac6 0xdd40cb42d98f6a) (w 0x219c2b183cb0692 0x158411c87e10ab6 0x5ec2a780a90cfe 0x77c02b86cc832f)) (q (w 0x15641b085550626 0x5f433f8349032e 0x158c1e58219087e 0x8e43f0855b10ce) (w 0x155c2b2856102f6 0x8a4334854e82f7 0x55c00d8150832f 0x1bc03385708037))) (q (q (w 0x74400a8126868b 0x2643ce4127839e 0xdcc1b784c68817 0x1e7610087d68a43) (w 0x792433c26d10c9 0x1142434c1c1013e 0x14a428f845f0d16 0x190c0de85a088a3)) (q (w 0x93e127873490d7 0x14a4436c4a90cd1 0xd242b4486f885e 0x21ae1e2886a90e3) (w 0x1742439c35309e1 0x111c1b6861d0f4a 0x109c1da47a587c6 0x16ac033857c90eb))))) (q (q (q (q (w 0xd843d584ea90ef 0xaec15a80750c1e 0x87c2be85c3057e 0xdb421f85d103ee) (w 0x14441f0843d088e 0xad415f82bb0376 0x21ac2d081bd0c86 0x93e1f1824f0c8e)) (q (w 0x93e12788490b71 0x10f215ac2870541 0x10a43df45118692 0xf8421e45a183ce) (w 0x21ae05183348f57 0x1efa127c24f0c75 0x14a4254809f0eaa 0x15f23aac51d0cb6))) (q (q (w 0xc4c3ae487990a2 0x76c02b80870c1e 0x17423aec1f707c2 0x21ee12785e50462) (w 0x43408188790c51 0x91c0fb875d0ac2 0x67c1f0887b0496 0x147c3458529096e)) (q (w 0x93c2f284310c3a 0x93c33185e48ebb 0x1d742dc85290952 0x93e218861d0ba2) (w 0x191a3aec1cd064d 0x7fc24b424f849e 0xa1c38c449783f2 0xa3c05587228e33)))) (q (q (q (w 0x21e61c084468e47 0x1c6632d84ff0e31 0x21a243dc2870c39 0x2c419c46db8db6) (w 0x2c61808287078e 0x18ca43ec1a30d4d 0x1154244487f8cb6 0x12f41504881904e)) (q (w 0x87c43b44bd873e 0x174243bc64703ee 0x16e439a88770382 0x9c419247359092) (w 0x1cd2441c06f10ef 0xf841f1841d077a 0x8a44344735849e 0x221e02d8780910b))) (q (q (w 0x158432187350bc9 0xe8c3c4839e8e6b 0x1bc13887428f13 0x18a418785429113) (w 0xe3a445c10d0212 0x9be17d826f0eda 0x150c01d887b0549 0xe3a187c2f3061e)) (q (w 0x13d418786290a22 0x18ec21985270982 0x107c1de82f31116 0xf8c3218735083a) (w 0x1584323824f07c2 0xf841118850861f 0x1f7a288c57d0b72 0x4142f2857d043e)))))) (q (q (q (q (q (w 0x115a2a1c3e1021a 0x183a2bec093013a 0x1c961f088170e4a 0x158239ac3610f55) (w 0x18a430e86470e4a 0x1eae0d182468e4b 0x5be20a816f0821 0xc6417c800f0ed1)) (q (w 0xe3442b80b70176 0xce419a802d0712 0x196c3ac84f50a86 0x1474293860f08f2) (w 0xf5c21a872b0a52 0x191c392830f0bfe 0xc3a17cc561013e 0x18721ebc647079e))) (q (q (w 0xbe62e883d705f2 0xf5e03780690a21 0x1a3a288c2cf0821 0xf5c3e68847052e) (w 0x10d429484790c52 0x15842e8809f0c8e 0xf5c39a860e87af 0xe3a1ebc61d0c52)) (q (w 0x942d0454386a2 0xbe22b0c09f004e 0xf3c30e83d706ea 0x115a17cc30f0c8e) (w 0x11a4242430f805a 0x1686163841687af 0x1e921ebc3d70291 0x10cc28e865b047a)))) (q (q (q (w 0x59c0b287350c1e 0x59642486290c8e 0x10ca0b3c2290cd1 0x17fe0e0823d8ffe) (w 0x5942dc85e50ba2 0x20f40b3468f8c8e 0x4842e8825b0e4b 0x93c0b285b90d1e)) (q (w 0x187431482f90c8e 0x5941e7864682cb 0x18a420e86428c53 0xef412783e107c6) (w 0x35c295416582ca 0x93e32d83750152 0xf86294851d0952 0x5942f28629886a))) (q (q (w 0x20e22f2c5d10c8e 0x1794235860f0152 0x191c0b282f90b72 0xf8c43c42f98ba2) (w 0x5941c182bf0576 0x10cc29484a902ce 0x59632382f90ba2 0xeda0b3c1450e45)) (q (w 0x53a15dc18b0322 0x105a15fc141025a 0x9c4344417582ea 0x5960b2861c85f3) (w 0x18ea1f1c077089d 0x59632381650792 0xb8617382e10829 0x105607b8099094d))))) (q (q (q (q (w 0x16e631286d50af1 0x174613b876d0641 0x124e24984e706b1 0x2102155c2ab06b1) (w 0x19022f2c11b06ce 0x1794311460f8822 0xa5c05c461d8aee 0x18ee1898325066e)) (q (w 0x190e29484790132 0x147432d851f0d16 0x69420b46478866 0x159c36a85988d13) (w 0x193c1ba864700d2 0x10cc28e865b0132 0x81c0ae84ac8d1f 0x147432d864282bb))) (q (q (w 0x147c345858b00de 0x1522103c68f0866 0x12b62a685590daa 0x16ea321c37d1055) (w 0x2192347c5b30a32 0x972391c2730506 0x1acc2bb47358432 0x5ec2a647698a32)) (q (w 0xd3c1ab886482f7 0x1b542b5434f80e6 0x48439a47a58b92 0x1bc428c85d28f9b) (w 0x15ac10f85be8fff 0xfa616783e89073 0x20f611682330921 0x7ba154c2a90555)))) (q (q (q (w 0x110206fc0e301be 0x16c20f7c1650e66 0x1dac2db42ab8cfe 0x9b414487228ed7) (w 0xcdc05381288e47 0xc4c1368723055a 0x21261bd837900c6 0x105a43cc5e50a91)) (q (w 0xb3c2d042cd859a 0xb8617083410926 0xb363a382cd0559 0x14a2d0c8790ab1) (w 0x28c19b40538146 0x186030834e90f3 0x1782051c0a30e99 0x3c153434f8cfe))) (q (q (w 0x4840bb82568e9b 0x344124417782ca 0x59411c40d181aa 0x5a60b2816881ab) (w 0x892022c1650089 0x59438b422582ca 0x1c460b287108473 0x1b8238bc1650e65)) (q (w 0x5940d746e182ca 0x1e0b28006835f 0x220dbc165036d 0x594005400982ca) (w 0x14be0b2852e8017 0x6e225ac1650969 0x59425c41b982ca 0x1cce0b287748973))))))) (q (q (q (q (q (q (w 0x1a5a3bac1651065 0x8640bb416582ca 0x44c090857482ef 0x13de00384f68d2f) (w 0x1772419c22f0929 0x2c26742ab8556 0x1b7c2e9487b800e 0x81c2a5488b8a72)) (q (w 0x147c34586ee840f 0x1e2a446c3130866 0x70441b478b80ae 0x352447c129106f) (w 0x35412b4215842a 0x1cd639a81b30432 0x13da33cc6790c65 0x35227bc00b0012))) (q (q (w 0x224612b825d0366 0x1a5e36080750d2d 0x12fa360c03f0299 0x12fe18e85b10bca) (w 0xc742d0807502f5 0x12fe03784be8b43 0x12fc10c87cf0c39 0xc7402b85a100d2)) (q (w 0xdb418983750d9a 0x1aa2103c88d040e 0x2c25844bf8e66 0x59412d44b1800e) (w 0x87410785a181aa 0x86425f45e59122 0x187610c8741097f 0x159a446c1210bc9)))) (q (q (q (w 0x5dc2c580750fea 0x147c345832300ae 0x5de18985990866 0x1f840b280d504a9) (w 0x187610c861d0416 0x187436686970bc9 0x81c189837502ee 0x147443f85e082ef)) (q (w 0xc4c2df84330152 0xc4c447417782ee 0x1a5e0158826840f 0x215422b8027066d) (w 0x1b36189805d0132 0x1374051830f066d 0xde415682310152 0xec40a4430f86f6))) (q (q (w 0x7e40ff849486f3 0x1b3636682ac8763 0x21fe2ac806f0b61 0x1474254865b061d) (w 0xc4c37884330a52 0x9dc13c85c102ee 0xe641d142778736 0xc4c13b86d68747)) (q (w 0x172c3c587fc84ef 0xa1c2ce46d78b1a 0x10cc28e865b0cda 0x223e0fb84388f17) (w 0x188c36a81db0aee 0xc8c02b878b0ffa 0x1b5c219851f0d16 0x5dc189837504ee))))) (q (q (q (q (w 0x1fec334854c84ef 0x21242d346d78462 0xc8428e865b0b82 0x10cc28f868b0646) (w 0xc3a13bc31304ee 0x14a425485c104da 0xc8400b851d0cb6 0x10cc28f868b0646)) (q (w 0x5de13b831302ee 0x110213bc3f9088d 0x1cba3c5c367044a 0x196c366472f8626) (w 0x14a428e806d08f2 0x5dc1a08433082a 0x115a366c37b0b82 0x2ec3a9806d0ac2))) (q (q (w 0x18ea424c0a90cca 0x7a4016844f00da 0x196c42480e70146 0x147425484790d16) (w 0x1cbc21985290a3e 0x3c4253472f8152 0x16fc1ab86cc9093 0xd2433f854f0f4a)) (q (w 0x7dc2eb46cd82ee 0x209422080f70462 0x10cc28f868b064a 0xc4c25684930596) (w 0xd2433f83750682 0x1102412c37b02ee 0xab43978551111e 0x1b344128357098e)))) (q (q (q (w 0xd041a4867f06f6 0x1b362e0837502ee 0x15d2397c67f0b1d 0xc92412c3490d66) (w 0x28c19b80730e46 0x12a4345865b061e 0x10cc294851f0a3a 0xd5c15580738462)) (q (w 0xc4c2e480a9104a 0xdd40bb83410692 0x4b4159430f8b82 0x1ff40ee85cb0e47) (w 0x224e0ca8802904b 0x52c16a814f0012 0x133c1c88895868e 0x2fc06081d7009a))) (q (q (w 0x135244bc07d010a 0x4b4053839900c2 0x77441285cb0de2 0xdec2e083130ffa) (w 0x5dc2e687a50b1a 0xe5401f889480c3 0x75c44b84cf018e 0x1b84030807d010a)) (q (w 0x1104065843d0422 0xd241b6858d0f4a 0xc3c366837502ee 0x7dc21c856680c3) (w 0xd2439784410d66 0x109c29540a782ee 0x12a434584fb0ba2 0x15fc294851f0ed2)))))) (q (q (q (q (q (w 0x14d411886950866 0xd2418984930ada 0x77439185de899f 0x53a1a7c34f0ffa) (w 0xb5426ac75b1126 0x132c1c883470296 0x75c05f80c1009a 0x1b841a7807d010a)) (q (w 0x484220843d0422 0x47c267835700e6 0xc4c0778121022a 0x5dc1a0834906da) (w 0x170405380a906f6 0x1acc33f856c809b 0xb43a68078817f 0x13740518325066e))) (q (q (w 0x12a4345865b0982 0x14a428f851d0a4e 0xb2c05f82310866 0xd241898493058e) (w 0x1e605480af0b82 0x132c1a3814b09a9 0x2140eb80c3018e 0x844370834f00fa)) (q (w 0x11041ca839305aa 0xd5c039867f087a 0x29c02680790196 0xdec18780610152) (w 0xdb418985c10d9a 0xdd40bb83410692 0x83410d85a0809b 0x17d433640619122)))) (q (q (q (w 0x134219851d0cb6 0x5a2026c04d0b4e 0x124a039c1ad036a 0xc94165834106f6) (w 0x10cc28f868b0626 0x26441a40798be6 0x14a423c8079014f 0xdd42ac887f0866)) (q (w 0x1e602681cb02ee 0x70c0b582330d4d 0x1e740ea82c10bae 0x1d4216852908be) (w 0x172205fc0f30402 0x1b142f240c386ea 0x7042ba852b0bba 0x131a106c5290952))) (q (q (w 0x33c029844f06f6 0x1a740e883250032 0x1a2c106807506ae 0x14a428f852708be) (w 0x30c21988370382 0x1e42e083750b32 0x1340bb83410626 0x134037864680f3)) (q (w 0x26442440c38a9e 0x15ac03085be841b 0xe0c2b586c50b1a 0x15aa030c0c300f2) (w 0xfa4208421b822a 0x139c17381a30a0e 0x9c41ac849305c2 0xd041a482cb0ffe))))) (q (q (q (q (w 0xb8614385cc8467 0xe5417982330542 0x17041c1834906da 0x149428a85270982) (w 0x30c030821b0866 0x16fa030c17700f2 0x30e06180790242 0x170405fc37b017d)) (q (w 0xd0405f80c28437 0x1841ab804d0b82 0x17942df40bf82ee 0xd5c10d80bf0b1a) (w 0x1340bb834100c2 0x12141bc842a80c3 0x18c103844d07be 0x8d4165832500ee))) (q (q (w 0x124c0f38337046e 0xd041bd80a90cd2 0x20dc03c838302ee 0x12a42e081c10626) (w 0x196c28f868b0a52 0x13403084330a3a 0x10ac1ce813480f3 0x115c22483df0902)) (q (w 0x7f4067820500a6 0x1a740e883250032 0x117c345807900ea 0x14a428f851d0a4e) (w 0x10cc41b81c10b82 0xd04189804d00c2 0xe64413404d82ee 0x1860bd855080a7)))) (q (q (q (w 0x1c00580090019 0x1e63708440801b 0x147432d82e10665 0x1cac0548313085a) (w 0x4bc0e7404d809a 0x2425840bf83fe 0x33e004887a8187 0x5de11781a10d21)) (q (w 0x53a103c035029d 0x219a10dc14b007e 0x1b422b423384e6 0x6540a7427380ba) (w 0xc241ca42e18dc2 0xc3e24384c685cf 0xa8219bc1710269 0xed431c42c7858e))) (q (q (w 0x13fc02683dd07b6 0x1002026c42d0a3a 0x15921a7c6330d0a 0xb821acc58100d2) (w 0x43c2c342e183ae 0x6ee0dd8546821f 0xd3a1bcc7b70f7d 0xc4c31f82b3057e)) (q (w 0xacc31f42bf835a 0x180c03e81dd025a 0x1b8415f8041007e 0x6b4203841e857f) (w 0x134a1a7c6e10876 0x15942c083590206 0xd4c359858087bb 0xafc22043df8692))))))))) (q (q (q (q (q (q (q (q (w 0x15c2b4863e87d3 0x146c184834f03b6 0xfa41a4835d06ca 0xd64239434f809a) (w 0xfa62b281f70446 0x110436a834907b9 0xd3c2b280f707d2 0x8c4054804d0626)) (q (w 0x3043c282b2869f 0x2a41c883950c7e 0x332159c62d0baa 0x14ec16a82b306da) (w 0x2a41cd8349087a 0x160407985d50462 0x19e437740cd8446 0x334159c63f0626))) (q (q (w 0x1754316834f0152 0xe6c3a040cd809a 0x159408184728857 0x88c066858106b2) (w 0x18b41a7842b03ee 0x1342ea82310152 0x3fc1ef8792819b 0xc4c05480cd06ea)) (q (w 0x17a2066c04d0baa 0x33602680cd0c3a 0xd3e1f583d10755 0x1ee2215c3f30879) (w 0x52c297814f05c2 0x110421e86e107e6 0xfc31f88710276 0x1ff402b80850c06)))) (q (q (q (w 0x52e02686371032 0x40c11883e903b1 0x762170c5650b02 0x52c17085e90432) (w 0x18dc09d85d50daa 0x88c28b414b809a 0x16041a987ca85c3 0xb8609d831305c2)) (q (w 0xf762c0835307b9 0xc4c1ee822303b1 0x160c2f443dd809a 0x52c31682e107ba) (w 0x2a402686370276 0x33602685d5019a 0x5640c986e11041 0x12f20a5c13b02aa))) (q (q (w 0x5ac2094193850e 0xeac00f827e85c3 0x158405d401f875a 0xff40a183b684ff) (w 0x33402685bc8757 0xeb60d0824a819b 0xd3a1eec1bd0c91 0xd2415943e98276)) (q (w 0xfa431b82bf0882 0xdf41bf851a857f 0x7e00f87ce87fb 0xbcc29b803b0549) (w 0x2da1cac3950dbe 0xdc05c441381ee 0x2172239c09d0173 0x120c09a44b18346))))) (q (q (q (q (w 0x132e02b8686897b 0x196c23b84d70c75 0x11de32c849d0942 0x11da250c0190e85) (w 0x1c2a23bc06f013e 0x135627a84cf86ea 0x11661ba823108b1 0x20f21cec39d0649)) (q (w 0xc0c27744d7889e 0x4742c085470dd2 0x21b2273c0ef0226 0x1c5426984d901ce) (w 0x26403783130646 0x19b4270852a89b3 0x44c11c889089c3 0x8ec0d5825a89df))) (q (q (w 0x21920d5c11309de 0x2172277c28f051a 0x11642ea4507828a 0x74c0ff813488b3) (w 0x14b432741d383a2 0xd741b2851a8a2f 0x14be176851a8a5b 0x14d62b2888d0bd1)) (q (w 0x116229bc0a90ba9 0x20ca2a3c0cd009a 0xa1c27045698456 0x13862ea81c10c7e) (w 0x14d42c1c04d019a 0x202229ac04d0c5a 0x1cb4109822500e6 0x14d2039c3d107d6)))) (q (q (q (w 0xdd43d742138a8e 0x6ac2c0807506a6 0x14d410985e90baa 0x6ae02680cd0aca) (w 0x1962109c01103a9 0x46c4204225840a 0xdb431680af063a 0x89424a45358692)) (q (w 0x17e411a82370d6e 0x20d41ab866108e2 0x136429a858101e2 0x572112c09f0c02) (w 0x34c0f5835782e2 0x79c32c86f30316 0x145c27184a908be 0x894431864f0e2a))) (q (q (w 0x1bc2ea81c1013e 0x160c2f480cd0356 0x4142694535809a 0x6ec12c44d386a6) (w 0x145c077810b0452 0x160410f837510c6 0x17540e0809f09a6 0x1bc2c185e90a6a)) (q (w 0x33402683130356 0x6ee01e82a68357 0x104a17ec2fd0925 0x1f9c27144138132) (w 0xc4c38a83350692 0x1c7c26c449380de 0x13663f080d489a7 0x752119c25f0465)))))) (q (q (q (q (q (w 0xfc406a451788be 0x151e10e813e8a6b 0x139c08983530b01 0x1340d585a489cf) (w 0x18ac1e586228b0f 0x1f603e81da8b43 0x47416982ed0621 0x974211841d0242)) (q (w 0x18bc0de83eb0d4a 0x1e9c1de882f0aba 0x1aac38b42d3879a 0xb4c417862f037a) (w 0x161c1de83cd0f4e 0x139a169c6390c7e 0xc4c090862d06ea 0x9741e383dc85db))) (q (q (w 0xb4c17685a50356 0x19221eec5650c8a 0xf0c1e3863707d2 0xf742de85a5019a) (w 0x66c36740cd85a6 0xf1c12d86370c92 0x6ac0b283bd0786 0x1c5c2de82ed0b4a)) (q (w 0xb4c066820f0432 0x132066c5650c8a 0x33616980cd0792 0x124a0cdc3750449) (w 0x66e322819b013e 0x1d7a112c3c10b39 0xcdc32c42d381de 0xf1431742ed8de6)))) (q (q (q (w 0xd2428c43378c6a 0x7e09d801e87bb 0x1752249c3c70c7d 0x19220cdc5bd0336) (w 0x16940d58493097e 0x66e06686450336 0x1341e484d30b69 0xf242e680cd0336)) (q (w 0x1732269c19b009a 0x16d426981f708ee 0x66c02683c9019a 0x7c25f8634819b) (w 0xef43d380cd0432 0x66c02683cf079a 0xf242f0401f863a 0x7e00f85e9009a))) (q (q (w 0x1072066c3cd0099 0x14ea0cdc3f102f2 0x7c411342d585aa 0xb5616a843c88ef) (w 0xec2269c1c10f39 0x20c423744e78342 0x174613186dc8b0f 0x13ba2fcc31910a5)) (q (w 0x50c37244ef84c2 0x18ee033820c8c3b 0x211212fc25f0599 0x1d2c12f42cd8786) (w 0x4ce42f813284bf 0x426084803b0179 0x14621dcc5030771 0x18fc1e1863710e2))))) (q (q (q (q (w 0x19242d285830a6e 0x40c05b4503803e 0x1296252846e8c8f 0x140c2d284930b05) (w 0x109c2254503803e 0x5821bcc09f06f2 0x65421045838422 0x1b840ed464f8eea)) (q (w 0x18b422c801e8cc3 0xacc1f4863688b3 0x11642de853707be 0x1922159c62d0b4a) (w 0x6ac15983df8926 0x7a159c6450b4a 0xaca00fc5bd09c2 0xafa159c01f0daa))) (q (q (w 0xd6400f85a50a6e 0x6ac1ef85030566 0x166a00fc6450b4a 0x1e9c02641ab844a) (w 0x1a4c3124225803e 0x336066801e8567 0x33415fc3c90c5d 0xc82066c01f009a)) (q (w 0x4b413581cf0d76 0xd3e1f5834f0752 0xd3a1acc349099d 0x10fc0e0834903ee) (w 0xf241f585cd0a32 0x89402683bd0626 0x1732189c01f019a 0xf242da434f8792)))) (q (q (q (w 0xc4e00f804d0626 0xea62ad83c10ab9 0xafa1f0c3e10861 0xfa406642bf879a) (w 0xcda066c2250626 0x20bc02642258d96 0x15200fc01f019a 0x2da02ac4130132)) (q (w 0xda406140cd8ca2 0x193405b431386be 0x11663b780bc866f 0x92a249c5330879) (w 0x2072270c24909ce 0x105a273c35d06ca 0x4fa0b9c17302d6 0x4fe0a8801b02fa))) (q (q (w 0x5f61af83690a35 0x320cac19502d1 0x15c2006c35f06d2 0x125220bc36106ce) (w 0x1252281c1fb0406 0x1ac2299c1fd040a 0x9d6098818104ea 0x9322cdc0ef0bc9)) (q (w 0x19360ff81d502d6 0x194611880f70db5 0x2ac0f3802d0671 0x141628885048157) (w 0x99a288c0670acd 0x9f413d80090016 0x9f625a832e84f7 0xcca25ac10d0bad))))))) (q (q (q (q (q (q (w 0x194a130c26104c6 0xa8a144c0370512 0x27414442c5858a 0x194e0e087708513) (w 0x21aa336c1f3044d 0xd5435346798636 0x2c13388148d0b 0x1241858009000e)) (q (w 0xcec1b0839705d6 0x17c038845484cf 0x1cc439345338a66 0x20bc31e828706ea) (w 0x158c1e4863a8d0f 0x179c3da857f0c7a 0x11c435b86708d27 0x15603380a700aa))) (q (q (w 0x196c0f383af0cad 0x2dc253846f0cbe 0x2640e08067020a 0x1d8c0e684a688e3) (w 0x10fc2bb83e50782 0x1f0a352c1f70e5a 0x32298c0b70a62 0x14641f583d1100e)) (q (w 0x8d40978780801b 0x13fc41881cf0576 0x14a428e84a908be 0x15dc1e083990866) (w 0x14c4035805b001a 0x15ec1ba80f90d4a 0x1ed42e081c108e2 0xf5a006c1bd0132)))) (q (q (q (w 0x8140fe80ab046e 0x197c32d88310eb2 0x29c033846f0a62 0x18e42bc837501ea) (w 0x159a055c0990382 0x1ed40558471001a 0xce414a8386801b 0x13ec32d84f5073e)) (q (w 0xe6428f851d0a4e 0xea42ad83e50866 0x1104396843f0692 0xebc21940ab8aba) (w 0x196c3ac851f0672 0x20aa1d7c49d0d6e 0xcb41af843b101e 0x35420287c300ae))) (q (q (w 0x2ac0fb821d0e2e 0x15741d784f3037a 0xdd407a80a90a96 0x363da800d0a92) (w 0x111c177821b0095 0x73c202819d025a 0x8a412a81f70e2e 0x12a43ac86690282)) (q (w 0x2a40e085290a3a 0x2ae2f2811d037a 0x86e21f853504a9 0x101421088030621) (w 0xef410d871704a2 0x179408e80ab0866 0x1ca2238c4f3037a 0x11c43d385358152))))) (q (q (q (q (w 0xe0c1ba80a9075e 0xbbc3f7804a875f 0x10cc223819d077a 0x1d6428f84050282) (w 0x1adc08e871704a2 0x11c42f2821b093a 0x1ce41ba859d037a 0x360068383075e)) (q (w 0xf2405483750e51 0x15aa006c00d0bc2 0x6f410d404b8c76 0x10ec4078380833b) (w 0x1dea177c44706be 0x10f419583818f8a 0x1c5c20282ef0a32 0x6f42f2821b04a2))) (q (q (w 0x16fc00683830b1a 0x15c35a400d801a 0x41403386b884a3 0xcfa1d7c1c1013e) (w 0x117c055443b8706 0x64a055c4330a52 0x172c29c83990606 0xafc13580ab0b9a)) (q (w 0xdb428c832f07ca 0x101422382ef087a 0x59406a87170706 0x1794060811d041e) (w 0x2ae21d8687043a 0x2ae055819d0d0d 0x108440182db0621 0x1014177851907aa)))) (q (q (q (w 0x83c38b80d50372 0x3062798383043a 0x64e32d80a90f65 0x14e216dc3030a81) (w 0xe1c16d81930606 0x106c427844706da 0xfc406a821b037e 0x304220843f0692)) (q (w 0x149c27a851d0f6a 0x10ec2d187a70866 0x2a439340ab8156 0x74400a804e8183) (w 0x10a421280a9039e 0x13fc38c864b0672 0x14a428e845f0cb6 0x3042df4015850e))) (q (q (w 0xdd42f082870792 0x30414385e0809f 0x1cec29a4193879a 0x101417785a70a32) (w 0x3540dc816906ea 0x86410e820f0b6a 0x1f742c541bf8706 0x7d40648005027a)) (q (w 0x86c06a81bd0372 0xca421f83f10e5a 0x1ed40df844106be 0xf9413584fc8193) (w 0x10f4195873b0732 0x101417785190d1e 0x16d40dc816901aa 0x4f610c821d041e)))))) (q (q (q (q (q (w 0xe0c09e819d0b15 0x6fc25f801c837f 0x3241c1813d0e5a 0x32632f824e803b) (w 0x11209ec33f0659 0x1dec19740318062 0x724028847c808b 0x1c045832e80a3)) (q (w 0x22e1f9827b0016 0x54400d8547087d 0x10941dc401b827e 0xde4214844b03ce) (w 0x6fe0908266827f 0x13e20e4c4730945 0x100c401841f033e 0x163c2ff858c83eb))) (q (q (w 0xf54327421b8356 0xd841bf8403088e 0xd8433f424f8612 0x1403f804485b7) (w 0x93c0618347018e 0xd8435f84f3102e 0xdb429a40458b06 0x189415985c9088e)) (q (w 0x93e0af840501aa 0x672177c62d03de 0x129a0cec24f0e2e 0x12a404f886905a6) (w 0x10ca127c4330a52 0x70431685590fca 0x18b42e482b30b62 0x15c09e42d38bba)))) (q (q (q (w 0x172404f83cd094e 0xb4c35f85750206 0x18b42ee85590c46 0x172404f8530827b) (w 0x40c2d8820100ce 0x5ac24a42d38bba 0x91421381c70be2 0x140c11887710bf2)) (q (w 0x40c31385f30306 0x1584032866105ba 0x11e427d865b0176 0x147402b84b70952) (w 0x10cc25385290a3e 0x172404f81030be6 0xd7c1b484ea848b 0x1c5a194c5190623))) (q (q (w 0x1f4a195c1bd1012 0x4043f6432d8476 0xde641c844086bf 0x75409782750391) (w 0x153c31d8378825f 0x7261b081bf047e 0x12421e83ef04f9 0x147c15f843284eb)) (q (w 0x9d402b87c30d6e 0xd8419d86d303ee 0x156c1e6823c84eb 0x8f60e082750aa2) (w 0x13dc11381f3068d 0x45427984410926 0x8f41b0854d04ce 0x12427980ce847b))))) (q (q (q (q (w 0x8f611e854f0676 0x14a422384a91109 0xafc0b48433080a 0x9d61be834703e6) (w 0x131402b83cd0b55 0x7dc0e0827504fa 0x89c06c839484eb 0x149c0f984c10bea)) (q (w 0x13dc219837d068e 0x110424982750e76 0x115213ac36109e6 0xde602d806b0ac2) (w 0x222c23c803b10a9 0x32c06c85291072 0x7cc15f82270866 0x1104206837d068e))) (q (q (w 0x13cc06783610926 0x1fc14040cf847a 0x161a380c7000a 0xf3402b841509c9) (w 0x9f4004800b010e 0x143ad84c5000e 0x1e40b186bf09e6 0x1c942a7400586c2)) (q (w 0x100c1bf83cd088e 0xcba03fc54d0ab6 0xbc406d82690006 0xb9c3ba819908ee) (w 0x100c249837f088e 0xc2415783610882 0x8ac1bc84948007 0x2fc25380bb045e)))) (q (q (q (w 0x12a40e0809f10d2 0x196c294845f08f2 0x19aa063c4330a3a 0xc413440d986c2) (w 0xb9c092819905e2 0xae4157837f088e 0x88403c84070612 0x1afc06c8079035a)) (q (w 0xcba001c3610006 0x117c0e8803180ae 0x36e0e084330a52 0x7dc31685a10b92) (w 0x19c2e141258882 0x10f416b812482c7 0x4fa092c53b0556 0x1614387413f813e))) (q (q (w 0x189405482870182 0x1724219851d09b2 0x4841cb41998bba 0x18ec2b341f38676) (w 0x1e5c110c7b50a96 0xb540f9867f0b16 0x21c2b7422786c2 0x2052134c3610676)) (q (w 0x1fdc1be827b84f6 0x162a13ec3610676 0x19fc13e87ad0442 0x1fcc336428186c2) (w 0xd8422083470cd6 0xcec38d42ab8676 0x1c5c204832c855f 0x11da15cc3610882)))))))) (q (q (q (q (q (q (q (w 0xe4408a88030cd6 0xb9e1bf833b05d6 0xd840f9827d05a9 0xc601887c283e7) (w 0x153a13ec52908be 0x7dc0bd86bd01b6 0xd8429d82d70882 0x19bc2dd417b902e)) (q (w 0xc6443242d58afe 0x64319883f0f42 0xe643b18167073e 0xc42d9876b0b6a) (w 0x13ec32d84ff05aa 0x14a428f851d08be 0x8fc04f85c10866 0x11040fb83e50f6a))) (q (q (w 0x14ec16b82c30cfe 0x12a018c81706c2 0x169c0bd80310f6a 0x5ec1b0867f0062) (w 0x2a43874031844a 0x111c21983f90a3a 0x8ec2ae83cf050e 0x12e0f785630a9e)) (q (w 0x5940a081530545 0x9ac1d283a7050e 0x1304197857903ce 0x149c02b80670952) (w 0x70421985ab0a52 0x1c3c3d84153813e 0x16d42fa844707f2 0x124c04f815301aa)))) (q (q (q (w 0x21d20a9c67f0f6a 0x14742d583f909fe 0x10cc03385cd088e 0x54c2d3856b01aa) (w 0x20bc33f87b50926 0xc4045837d0096 0x19fc0fb820f03e6 0xd8440b84410f6a)) (q (w 0x22e19d85528097 0xd8429d82d7065d 0x15c1064153902e 0x54e35f856d02a6) (w 0x5ee387822904ed 0x7ce04f851d0eaa 0x83603380f10179 0x104a039c0730651))) (q (q (w 0x18ca114c2310b0e 0x2a413bc52b0852 0x196c1b683388547 0x7ce04f851d03e6) (w 0x10342cc80ab0019 0x742cc42d5847e 0xb562c7840d05aa 0xb542cc83e10b19)) (q (w 0x162407a854885ab 0xd541c742f18712 0x72197c2fb065b 0x9ac13e401d881a) (w 0x2ae20680aa868f 0x16321bcc4d50a4d 0x1e5c0fb858b01b6 0x36e0bf829305ae))))) (q (q (q (q (w 0x163c10f80f50acd 0x36e06d843c870f 0xb5406d82190b1d 0xdb407a838881b7) (w 0x1c5c11d8409088e 0xd242c783130ace 0x13d406d823b86d6 0xb543cb84350a4e)) (q (w 0x159c1a4880c81b7 0x149c27a87b50882 0x36c2c78797086a 0x1e6c2d140db85aa) (w 0x12ac2b4858c8627 0xdcc1b7853b0586 0x167c2d183130346 0x12dc124824d0b22))) (q (q (w 0x7dc3cb84350a52 0x36c07f82d501b6 0x1e5c1bc84348627 0xb5406d83130692) (w 0x13d41ac84408627 0xc4c3cb84350a4e 0x49a06dc2d501b6 0xfe40e7805f05c2)) (q (w 0x111c0e085c302ce 0xf943cd836d0b1a 0x13d428a823b087a 0x149422f865b09fe) (w 0x1ea4294851d0a4e 0x159c2c5859d0862 0x163c10f821909b2 0x7dc1cd85910b46)))) (q (q (q (w 0x8ee10f8578824f 0xe1c06d82d5024d 0x1ea407a884c81b7 0x11042b383490b3a) (w 0xb5406d858f0f6a 0x49e07a883881b7 0x1e6a170c2d50b45 0x36c07f82e106ea)) (q (w 0x3743ef40db8b32 0xb861c180da81bb 0x93412481a30ad1 0xbfe17f832c849b) (w 0x372189c85b06b5 0xa3433a40dd86d6 0x23419a432d87f6 0x109434b8338811b))) (q (q (w 0x321acc64b050e 0x7600e823f0156 0x166c1adc79b0d0d 0x1d1a1bcc2e1003a) (w 0xe1e1c68389069a 0x213a093c23f024d 0x49e07781271002 0xde406481930bbd)) (q (w 0x16fa0c9c4350a3a 0x17321bcc19306f2 0x17b41248187002a 0x10d429484b70402) (w 0x1214261880a802b 0x196c32583590632 0x542e6839189fe 0x64c28e85c1003e)))))) (q (q (q (q (q (w 0x13d41c4838d06f2 0xde407f84350a4e 0x121c1ac85cc802b 0xd662e085cf098e) (w 0xd342d386bf0ad5 0x133c42b82f506b2 0xde400a80ff0e0a 0x13d428e84ff0cb6)) (q (w 0x560c984350a4e 0x934281822f0759 0xc6404641938956 0x15fc18980830222) (w 0x174a046c6410b82 0x741ad41118f36 0xd243cd80c90cfa 0x1c42e143598712))) (q (q (w 0x13d41ac851c80e3 0x541cd84350a4e 0x19f21adc0f506b3 0x3fc00e856d06d6) (w 0xd6c00a839b081a 0x1ed42f3437986b2 0x14141c243958afe 0x144c1ff83950602)) (q (w 0xa1c14181490916 0x794016818b0632 0x1d6419a80d70672 0x196c2e080ff0152) (w 0xd6c1ac83790736 0x13d429484a90a3a 0x10d429285150a4e 0xf741c440d7802a)))) (q (q (q (w 0x52621a852709ea 0x4421acc01501ea 0x44606b835901ea 0x49e0de86d9024d) (w 0x49c2b6836b0cf5 0x35c08881490736 0x52407f82e1002a 0x10c0464015802a)) (q (w 0x1e6c17a83030a8a 0x2361c6838910ae 0x4442b587b50b7d 0x5404680ff01ae) (w 0x196c170801f0222 0x10d429384f50a3a 0xf6c1668638802b 0xf641ed860e811b))) (q (q (w 0x123c0c6878281af 0x23604682cd0802 0xb02088c5030499 0xdd400a41279052) (w 0x113418d8878802b 0xa94009803d08ca 0x170414381670542 0x17e02f85c28293)) (q (w 0x13a006c00d0d25 0x3600686930156 0x1a9c277820500e1 0x157c2ae834d05be) (w 0x19e41c68237046a 0x21bc06080a705e2 0x14a423c85c106ea 0x149c27a851d0cb6))))) (q (q (q (q (w 0x1f22027c0cb0866 0xbfc0274071813e 0x10cc006852709ea 0x1ed42bd404f802a) (w 0xc6418940a78bc6 0xe2442b833505be 0xdd405480c1071a 0x13d428e865b0b82)) (q (w 0x1542055c4330a4e 0x29c05540cb85b2 0x32a027c01f009e 0x5402780f501f2) (w 0xe3414c8338809f 0x178c39b85b6814f 0xcbc29080a68157 0x29e0078059089e))) (q (q (w 0x29c00083750cf1 0x15c00785610156 0x170400f80b70176 0x196c27a80f9013e) (w 0x147429384a908f2 0x13c03084350a52 0x153a027c629002a 0x32030c04f002a)) (q (w 0x13c2d380150f36 0x192c3388390801b 0x117c027801f0cb6 0xe241c6851d0a52) (w 0x3421a852709ea 0xc6c000400d80c2 0xce40078027014e 0x98405d80b7066a)))) (q (q (q (w 0x13d42db80158132 0x11e428e865b0a4e 0x3400f84350a52 0x13c2e6400d80c2) (w 0x174a006c375001a 0x52053c5bf097e 0x77a00ac51d0cb6 0x110c1f28763025a)) (q (w 0x11e42e780148157 0x3400f81cb0a52 0x13c21a852709ea 0x18407c837500c2) (w 0x3200ac3c9001b 0x178400e8015105a 0xf842e6400d802a 0x177a006c015001a))) (q (q (w 0x157200ac5e10782 0x17f4229401d8792 0x27409a84810892 0x7540c381c3038a) (w 0x9240e880b70c9a 0x12dc100806708ba 0x10c4294845f08f2 0x13c10980bc809f)) (q (w 0x117c23c820100ce 0x163a027c4310a52 0x18616a854b037e 0x32e0778511094d) (w 0x26406580d504b5 0x6c43ed815f0b16 0x18416a836103de 0x163a030c58f0356))))))) (q (q (q (q (q (q (w 0x18616a806105b6 0x32e2c5823f0435 0x184065804501b5 0xfac40b80da808b) (w 0xabc1404045808a 0x162c110822706c2 0x36c02287ad0b1e 0xb9c155875a80c3)) (q (w 0x205c220849307e6 0xb6c03040cb86c2 0x1632030c58f01b6 0x12a4030858b0cc6) (w 0x1143d6842f0a52 0x6ae0f9858c82bf 0xa1c21882690a96 0x36c022815f0f5a))) (q (q (w 0xb9c15580c282bf 0x205c220849307e6 0x30e11f854b06c2 0x10d406182870355) (w 0x36c02287ad02be 0x194281404580c2 0x116022859c80c3 0x1772061c0cb0aa1)) (q (w 0x4aa065c00d033a 0xda400d81b304a6 0x10040a081250bca 0xf4c216851d09fe) (w 0x188c2ee82b3008a 0x156423580cb001a 0x6e022800d0bba 0x364065c0030479)))) (q (q (q (w 0x190c22340d9837e 0x153403f84f3032e 0x1a0421685290952 0x147427f82cd07f2) (w 0x3642ad8361085a 0x6c02280d90752 0x6c19d855300ff 0x364018855081b3)) (q (w 0x83200dc01b00fe 0x8141278147006e 0x19c09781f703fa 0x117c23c86270be6) (w 0x10b428f84fb0a52 0xe641da8401031a 0x16c4216851d09fe 0xbbc1b58575097e))) (q (q (w 0xacc31185dd037a 0x1fe006801b008a 0xf940fb834707cd 0x13ec1b088170882) (w 0x3660e484330a3e 0x36414381f30b95 0x17d40f940d98866 0x10b402280d9097e)) (q (w 0x29c2d340db857e 0xafc06c80db081a 0x36603f80450036 0x36e0018275019d) (w 0xa1c092c1f30859 0x11406d80a70257 0x6c00a807f081a 0x7cc2e4401581b2))))) (q (q (q (q (w 0xc40068287085a 0x18ec2ba407f815e 0x6a053c00d0f6a 0x1fe00a822500fe) (w 0x11040fb827d0b7d 0x36600685dd06c2 0xb5c06c81530b51 0x17741b088170a76)) (q (w 0x129a06cc42d001a 0x1fc06c40db80ce 0x5600d8015044a 0x196c29484a90545) (w 0x172400dc42d0a3a 0x1fe00a800d0566 0x3bc11887a30491 0x10d429484b704ce))) (q (q (w 0x1fc19d80150aa6 0x16001800481b3 0x4be11f86630a9a 0x91c0b580190265) (w 0xf940fb87bb07ce 0x28c1b088170882 0x4bc2b186630462 0x13fc0b380d90ab6)) (q (w 0x12dc25484fb0cb6 0x10d4294851f0a3a 0x5403f85c1008a 0x32e00280ca81b3) (w 0x1fc00a823f008a 0x4bc045807e825f 0x1fe15f80d90a9e 0xc442ba824505a5)))) (q (q (q (w 0x2bc11f813d06d6 0x1fa06cc00d0c46 0x14067412f8256 0x36411f8003025e) (w 0xafc022801500fe 0x16c03584548007 0x90c05f81d10ad2 0x17240b380c70382)) (q (w 0x17cc32d852908be 0x10d428e84ff0c4e 0x191c0328110800b 0x22405540c78206) (w 0x31a044c36b0446 0x1724055c09f02ce 0x142d880890aea 0x14a423c84b70576))) (q (q (w 0x10d428e84ff0cb6 0x3431385f30732 0x16c40448574800b 0x12dc1d588690156) (w 0x196c29484790952 0xe6421a851d09fe 0x22600686270be6 0x33e143883f1101)) (q (w 0x18ac00280890b91 0x8c400a4005801a 0x9941f288168113 0x8b443e82c081b3) (w 0x147432d80f70bf2 0x174c19685cf086a 0x110429d81f70586 0x147c27d80d906c2)))))) (q (q (q (q (q (w 0x147427f83990576 0x8940028089086a 0x22600a807f0006 0x11040fb80f70bad) (w 0x8940028361044a 0x22400a807f0006 0x10d413e85ca800b 0x188c1b0844103ee)) (q (w 0x2ac2e54089801a 0x1afc03c85770306 0xa4c16b80890b66 0xd8440b844102fe) (w 0x188c2fb86310c6a 0x11e425b800d000a 0x147427f865b0a52 0x1fc0018225086a))) (q (q (w 0x40c0274003802a 0x561b08518800b 0x1774194832b087d 0x13e1f583d1002a) (w 0xca42ba81f50b91 0x1e602783eb00e6 0x10fc201819b08ed 0x54039832900f2)) (q (w 0xf441f5804f047e 0x340cc404f8396 0x12e15c804a80e7 0x13c03980798186) (w 0x8c42e44073801a 0x21bc2e4407f801a 0xc039800d00fe 0x8c4039407f808a)))) (q (q (q (w 0xb9c155827a8113 0xfd41b084410676 0x30e2a780ab902e 0xc039823f0112) (w 0x30a044c07f008a 0x1fc044823f10de 0x20bc022800300e6 0xc022800d009e)) (q (w 0x7dc21c8574809f 0x7842ee85c90d7e 0x16c409d846b010e 0xc1e4804f0ab2) (w 0x1e2039c00d008a 0x1140018073002a 0x1e411f80aa80f3 0x158a03cc00300e6))) (q (q (w 0x12b422081f70faa 0x15442a78361001a 0x5403c854d0cfe 0xc027807306c2) (w 0x3405385dc809f 0x211c0a0820680e7 0x14a41438479027e 0x5943e78057086a)) (q (w 0x4ec10582190b92 0x342ee80730b62 0xcfc128841480e7 0xe6c0028575015e) (w 0x15d203cc00d00e6 0x4fc0a180c708da 0x189c2f9809f02ce 0x14a423c84b7001a))))) (w 0x10d428e84ff0cb6 0x1724057833f050e 0x16c403983e90c56 0x1ce1e4800d00f2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(1,1026937821149847639),(2,36573695784006179711328281),(3,119860593524869),(4,119860593524871),(5,119860593524883),(6,117106109325399),(10,132506520920277),(13,4464580496829645856823),(14,83571004743704),(15,712789),(21,13208337187768711176199),(24,594280135930694771817539641431),(34,117109263638615),(36,132505849757909),(37,72543851171083754624983127),(38,66527433515093),(39,959333247996321816),(40,3468280650071422443539),(41,886453928013460645695355011078),(42,3468379734762661847065),(47,36573843236356081890598931),(48,2150098845719558013830939430526982),(50,14942159953224739758086),(56,84628017354219986402648089),(57,567044245697676735402243448857),(61,7261894951168312449307894763348000),(62,103366240968851),(69,1080989269995724953),(70,7261379967809664439706084396597314),(81,1396163717401862163),(85,1031448024021729433),(88,7140255030608345825821808380272665),(92,1261021641035644935),(95,11363649248705133297709),(96,4464580491881843572791),(99,3568500366793346693032449944603238202729480198),(100,1860039978256965687),(101,4888625283147903236658978215354392),(102,28412966809682178847457300),(103,487341176037229328882878199315766557327364),(104,11806335077677747380245),(106,12953575596),(107,1657456611449176144),(109,36573843204818238504640534),(110,72543961851545447499538580),(111,124826092151012864009969687),(132,1261043631469527057),(135,1585320401322909713),(136,8194885795656482901271741005561885),(146,36573843430028459194638361),(147,4888645092300757389794265621037088),(148,15089819494550180372486),(149,4464580496829645774873),(154,1315106069726666756),(159,31435871731111196889497625),(164,59489890207579535826670932935758250000),(165,1044961019779424392),(174,32038895677780574146494492),(176,1026924081684324520),(177,36573843236356081890598937),(178,106115355779241),(180,12483674284),(183,13577312605488242360365),(185,13577312602188096577573),(186,111225344837124888237309997),(187,4464621008333423632416),(189,1022605571670099404912532643862),(190,121510330744952),(192,11363649242107861958661),(201,435580207154399965940830382033066233430045),(202,105015844151468),(215,869299193835159697),(219,106115489857681),(220,132504104681649),(221,6653284013773513675129967104540676),(223,1085491219550183577),(228,4888617851880151875979182961246261),(233,762659319474267695125717221380),(261,1031430430090764457),(266,106115691421877),(276,3468379734762796032020),(281,32039855016569794759639046),(284,106115557081245),(285,106115556491292),(303,8276134276314787336632057165553712),(307,1085491219549913241),(311,881519697280694527872081698848),(313,15089819494548301324294),(315,103374595022295089096876054),(319,6937351691901245574968838457573383),(324,423386195876323335),(328,12027736550504854511622),(337,12618969118932505993271),(340,1567305453124837404),(342,15053020595190753755202),(344,112709740839044),(346,12101532543345400348740),(347,113809252466820),(348,123709354008769),(349,13208337187768711503919),(350,120406322233476),(351,15301812329),(352,4464580475937112850464),(354,12101532531250101272584),(355,12101532537847171039300),(356,200118431785009),(369,13208337187768711651407),(370,886471457437845056170932953120),(372,124825649582289029129879566),(373,1013430876934627488),(374,762659319474357768217977626628),(380,13134550210373489418276),(382,2292174757518618429041630098505756),(383,12987016787980898795549),(391,10884056434532395089986),(393,262471399174598936929398964252),(405,72846488539933124641398953),(407,1585320400316006429),(411,1589788262325731348),(418,954848886466486293),(423,8121032758),(427,32038895677780574146437148),(431,1261023840260243473),(448,8744783632614144254149),(451,8276094662233603991441753449431069),(453,2292179711696774801765023678332960),(462,102762421355449467036540948),(465,13134550211474074664996),(471,29319661129369800717606937),(472,14905446628856040955950),(491,32040297616812779986280454),(495,16107110505),(497,119989023840511190087385094),(499,13134568226422474448964),(507,1648379043718479918),(510,123710025072760),(512,1612345298226176038),(517,3468379745756368805908),(519,4021795576570601553969),(521,1261055728781828116),(523,123709889871900),(533,15369732301),(540,4464580475937112907805),(548,1751936540138848260),(550,1769950938648330244),(551,1787965337157812228),(552,13909259409475521249300),(554,1823994134176776196),(555,1842008532686258180),(556,4464580457792821952520),(557,15384967400829044949012),(558,544971293066657824),(559,3547445),(560,1860039978257006617),(564,1769972931565568044),(565,117110941851801),(566,118761551470749),(570,257515709270439689015296950280),(572,3547417),(573,13208413752811003355174),(575,3547423),(582,33853944744784538091667493),(583,14499618272979467206722),(584,1783483730447679532),(587,15089914069593136472110),(591,11363577184513824161817),(592,126033652911562739270451205),(593,51177427936563469212387987540404125700),(594,1265541735216627734),(595,4464580457792821968916),(596,3547447),(597,14942340130748496445506),(600,18777495539307656152113161367894147076),(602,36573843402994766265679897),(603,3547457),(604,132504104640672),(606,1819509227992162308),(607,132504104640681),(608,3514697),(611,14610298737421724516418),(612,954843394345042004),(613,5497521582871182499893),(614,80273342496854),(615,1585320401323089985),(616,23958855784),(617,11363577191111229612061),(619,262463238002884740209226858500),(620,15369511103),(621,13208413748962578186278),(622,1396163717603188774),(624,1000352269977598010409617891360),(627,1013431426421997652),(632,4464580493531446640672),(633,16174981325),(634,3514721),(637,3416421),(639,3383655),(640,3481959),(643,17614360195764928077432756408097587204),(644,123314344747336099095494722),(650,3481969),(651,1950091627557322772),(652,16175112412),(653,119860593524856),(656,119687567288493311217205314),(657,123709555384468),(661,1396163717603188786),(662,123709890871416),(663,1076480171736399992),(665,262463237855265752723526688774),(667,8053776407),(673,12986944723789992796192),(692,14905446628856175190060),(702,15089828501747556081668),(708,1585320401323089945),(713,8855464099805180633236),(725,4464580473187864035348),(732,99512648204316),(736,67),(737,4464580473187998277652),(744,32039670540121858879045636),(747,4464580475937247166496),(754,12953395360),(764,188022595969049),(769,80273342496888),(782,108210298305266000844955695),(793,1540287703248683030),(803,10330469431197724491796),(805,1540287703718486098),(806,96725429056282854917668884),(808,3210026235790281318425),(809,1396151622304178201),(810,436896997308571656),(811,1540284404713701401),(812,11363577188362450542617),(813,3383639),(814,886458763716739087168616841238),(815,3383607),(818,10330568524683647590420),(819,1396149973036736534),(825,1067469667436363860),(826,13208364209916567396422),(827,66528037576771),(831,14765531317),(833,1589822351347335190),(834,17614238568165740544017971682778382365),(836,111225344855152482161532945),(837,3416405),(838,2531449),(840,544971293200875552),(842,36574175475913290428973073),(843,886453928013460644046087569431),(844,954869236693827668),(845,544965795038658580),(846,1387138925356941332),(847,14765490285),(848,7464798300755154578202039956144160),(849,689132664657707060),(851,262470492037476332793191841836),(852,1085473625820594345),(854,1802301),(855,3088693),(859,3416373),(860,18135842874288826065534996),(863,14295670941),(864,783719255103447177),(865,725163659089330240),(867,1026937271394050132),(868,21542936680),(871,1085498367651127472),(872,1531270607113969684),(873,15101239484),(874,15100977309),(875,792375323535175971208396505143),(876,106114684526745),(880,12685058222),(881,1387141674270367780),(883,1396149973036736550),(885,1585329197751697440),(886,12148154541),(889,11363577185613537116185),(890,1585320401457250329),(891,1261038134381191188),(892,702614874425573461),(893,1261025489527668741),(894,1589824000614776857),(895,103374594950228148538884118),(896,1540278906014556182),(897,10330415389651463372805),(899,29319919505397767626555414),(900,1396151622304178214),(902,13208364209916567248966),(903,124825649627337670324174870),(904,125907034874016),(905,1085491220020134095),(907,12953559214),(910,1540205),(912,1531327233103904836),(918,16175112380),(921,132504104722613),(922,106115020169376),(923,12953493652),(926,12101573076292473487368),(927,1032498818955718821412696924228),(928,131956697694389),(930,14647012062339038109700),(932,1585320401255964704),(935,1396149973036507155),(936,1531277205727518788),(937,1261054627055607827),(938,13909236883231651323929),(939,32038784983802034472189980),(942,102762089250996398223433765),(944,1396146124343336982),(945,544994935452770340),(946,544953148775759880),(947,4464580457792821968904),(950,107598235323386772811522116),(952,1396151622304153625),(953,1603340298196131908),(955,119860593524822),(956,19647332235249081641074710),(958,11437445232199360462895),(959,11437445226701466550279),(963,1585320400517718048),(964,881501563393400308432514744324),(965,15100919965),(966,25233924199),(967,1013428677709955220),(968,12101532542245754421256),(970,4464580493531580858400),(972,25233924209),(973,544997683829129248),(974,11363577191111095369757),(975,4169428084752130506774),(976,1612350795918622799),(981,11806425149670295044141),(985,1540287703718486038),(986,14295769245),(990,29319919527921814218211350),(991,12617964804669589348377),(992,3088695),(993,1387141674270367764),(995,4464580470437675474964),(998,1013416031178588313),(999,1031427680908943508),(1000,3539065),(1003,11363577188362316300317),(1004,2302073),(1007,129756667805853),(1009,1396220891536703513),(1012,1441205211435032624),(1013,132506722279588),(1014,1261025489527685137),(1016,11363487112521276694548),(1018,15101075613),(1020,544953148775776264),(1021,1441187618913443865),(1026,1712333),(1027,1085497268139319472),(1032,25233924197),(1033,1648379043718479911),(1035,15839535317),(1036,1031423831812808851),(1037,1540278906014343187),(1039,815235655193903188),(1041,15053034108739421585474),(1047,16107118697),(1048,15237433991081979469849),(1053,544953148775776276),(1055,1540287703248216083),(1057,1396149423549374502),(1061,117110606307481),(1064,129757473112221),(1066,1261055728781828104),(1067,1585320401457225760),(1068,30830043577577798159613956),(1070,262463237744553761983627837444),(1072,13577312605488242499632),(1076,11437373172956055117849),(1081,36573843403005762589687837),(1083,1531279404348096532),(1089,12544240880419607060505),(1091,28317776302989068642130713966038496449290116964356),(1092,15385039467769401614361),(1094,123708011520153),(1095,6973414252596089511965),(1096,106115489931424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720287,get4 s2720287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49400a804b0b7d 0x12a03cc28700e6 0x1e4027404b802a 0x5441780450006) (w 0x114001804f00e6 0x1fe21280ce80f3 0x22632d809f04ed 0xdc01c826300fd)) (q (w 0x22404c88550c66 0x196c29484790952 0x1e421a851d09fe 0x1cc00a882f009e) (w 0xe0228003009e 0x1894022888d0bc1 0x13e001855d001a 0x189402280cb0115))) (q (q (w 0x8fc001855d001a 0x2ac3124073809e 0x1cc027823f001a 0x722027c0030aba) (w 0x16d40fb823b02c6 0xd8433f80310882 0xc312804f015e 0x2bc36b4031801a)) (q (w 0xd8422081f70bc2 0x72c00680030c4a 0x14a425484b70b9a 0xc0278031085a) (w 0x16e421c85cc80e7 0x11040fb80730b6a 0x1784006862506c2 0x12c018c0030062)))) (q (q (q (w 0x11400680030c4a 0x16c11684b0808b 0x175c22e80370072 0x11e407b88550826) (w 0x1e2c0c184350a52 0x18e42fd80050af2 0x178400a863d0736 0x7dc018804f008a)) (q (w 0xc31283610882 0x9fc0634005801a 0x40c2e68183013e 0x142da85b90dc2) (w 0xd8431c85fb0882 0x189401880150c7a 0x11e425484b7001a 0x10d428e865b0a52))) (q (q (w 0x13c00180450bc2 0x20bc00a82be800b 0x14001800d0c4a 0x19437d84548007) (w 0x190418080d6800b 0xc626883e6801b 0x1882022c01f0aad 0xc2ed404b803e)) (q (w 0x8c42e3404f8bb2 0x87422240738bae 0x7c2d7407987e2 0xec29e407f8b5a) (w 0xc00f84c88113 0x29e13883e68117 0x2ae2ca801f0b2d 0xad2061c7c10dcd))))) (q (q (q (q (w 0x3c05b40cb878e 0xa3c09f40cf8176 0x1f043b040d7828a 0x217206cc6910862) (w 0x33c05d81c7004a 0x11e406c81e503d2 0x10c429484a90e9e 0x171c00f85c4824b)) (q (w 0x4ce02685da825f 0xc303413d809e 0x82c1e9413f803e 0x53c0aa81bd02ca) (w 0x16bc001807e828f 0x54e16582c680ff 0xa820afc0ff0bad 0xf8a0b1c2e3050a))) (q (q (w 0xc5c191416580c6 0xe1407384f082cf 0x22e045860281cf 0xcc20bfc0970249) (w 0x1a7c1cf419786c6 0x5fa0ccc4250692 0x1b422a417f8346 0xcec0cb405d80ba)) (q (w 0xac4045877680db 0x4d2045c2bd056e 0x70c0e781d100ee 0x9c4302413583f2) (w 0x10426641978676 0x16c2264041807e 0x28c43480008337 0xaec03d40a38b82)))) (q (q (q (w 0xbe4190407b8732 0x1c1a0cec68b09f6 0x2ea0d5c37305ea 0x6ce01b8145094a) (w 0x70e01b809b0ecd 0x1b8a0e2c4270ee1 0xbdc17e41c78d1a 0x1b6041806c8393)) (q (w 0x73e0b6816b03a9 0x77e1f683d10845 0x7be41884ed0b11 0x1cb203fc07f0b79) (w 0xe3a0d8c1b10e2e 0xdc22741f3866e 0xac3bf41f58072 0x57e118815e8057))) (q (q (w 0x92a0fcc10d0581 0x42c3f6420582da 0x4960b681248217 0x66a103c2f50f0d) (w 0x5e40ca419b80d6 0x4434d417983e2 0x15ca0cac70300d6 0x16bc0f8c55700ce)) (q (w 0xccc21286968417 0x83627f865b0672 0x84e047809509ad 0x155210dc0030b2d) (w 0x12c3094045808a 0x9c01286fe843b 0x147432d85290952 0x136c40986748443)))))) (q (q (q (q (q (w 0x33c01680a2844b 0x27c3aa866503d2 0x28e29484790952 0x112402e831710ed) (w 0xdc01c84810906 0x89e1b084e680bb 0x6aa116c3cd0f21 0x9c40ce41ab8506)) (q (w 0x36611780d8833b 0x6ca0f7c37503dd 0x1c04541b38136 0x8ee00f8608800f) (w 0xbec2a1423d8c2e 0x176400f85da8487 0x7b40f581e4848b 0x7c001860a83d7))) (q (q (w 0x3f41ba879483db 0x6441dd40fd860e 0x13fc32e424b8316 0x936294851d0952) (w 0x102a06dc10501b5 0x8c110424f80de 0x1b8c299869c8443 0x94e290838684a3)) (q (w 0x1742018c3c10061 0x9c41938877059e 0x1e34230851c84b7 0xb141524261850e) (w 0x1434287848f03ea 0x1c040f2426387ee 0x133a132c65f0cb6 0x1e7a134c3750d06)))) (q (q (q (w 0x10943c442758132 0x2f443b803900ba 0x2ec04a827280bb 0xab426381f5017a) (w 0x1d2412182070ea6 0x6140c483ba84e7 0x13fc125869104ef 0xce2125c4350a3a)) (q (w 0x3e4139427b8132 0x176081805c84e7 0x5440ac802f0299 0xbe0da83d1026e) (w 0x2e209bc30b03bd 0x3ec34a40b98136 0x5840dc414d8462 0x5860de82190362))) (q (q (w 0x8640b0873304a9 0x6c62f2859682c3 0xc242238179083d 0xd943bb837f0806) (w 0x14641f5872d06ba 0x77e25c807e82f3 0x10ca13ec21900fd 0xd7428c40c38186)) (q (w 0xf4409b832b0eee 0x4de10781b907d6 0x82c03a82670c09 0x185a0dcc5730396) (w 0x165c09b81cb879a 0x1f0c35b851f0866 0x171c0fb821f0372 0x1fc39a8596826f))))) (q (q (q (q (w 0xd741b287768373 0x4de09b827c841f 0x8e403f820b0f85 0x82e0fb80af0432) (w 0x8661be837f0eed 0x117211cc0030475 0x7c308423b821a 0x62c1ab427f8006)) (q (w 0x7960f381e503d6 0x199c0f3818b0a0d 0x9fc30f418b8382 0x15cc00f857083d7) (w 0x186400f860a8503 0x7b60f686188507 0x185a147c13f0c29 0xc341cb42398472))) (q (q (w 0xa6627a82728527 0x1de2155c09f0c8d 0x102157c0a90462 0x6ba0a5c14b1032) (w 0x1fa0d7c1b7042a 0x61412341b783b6 0xe341a0831283b7 0xac61b58572842b)) (q (w 0x1e0058009000d 0x1fa004c1190525 0xd343de400b8d7e 0x3bc37b429386de) (w 0xbac1be80068567 0x1fa003c0090726 0x6bc03f4009842e 0x2ac10d85a4835f)))) (q (q (q (w 0x85e14282e88157 0x109c212839d093d 0x147c345852908be 0x20403f421b80de) (w 0xa16001860c8103 0xad608180670c99 0x1fa0ecc1d900fd 0x21c03f41dd83ba)) (q (w 0x7860f0807e810f 0x1fa042c08500fd 0x84403f41398272 0x4ee09d807e8423) (w 0x1fa0ebc1d700fd 0x1c4403f42238446 0xaee376807e856f 0x1fa15ec6e100fd))) (q (q (w 0x1d0403f42c188da 0xb1639f807e8587 0x1fa163c67f00fd 0x1ccc03f42cd8daa) (w 0xb4e3e7807e859f 0x1fa16ac81f00fd 0x11ac03f42d79032 0xb6e3e6807e85b3)) (q (w 0x1fa170c73500fd 0x12fc03f42e38e6e 0xba6425807e85cf 0x1fa0a3c14700fd) (w 0x1f403f416182c2 0x1fe0a5807e80fb 0x52e13c86d10301 0x18842e380971075))))))) (q (q (q (q (q (q (w 0x45c3b885da8303 0x9e60e087d6822f 0x60607880690301 0x9c413684ab0979) (w 0xc9c00c85ef0c36 0x9e40b88323062a 0xb740dc807508a2 0xd241b3820f0502)) (q (w 0x147c345852908be 0x1d6302812f0862 0x9e414041718882 0xb1c0b881f7043e) (w 0x10c4294845f00ea 0xa0203ac12f0c0a 0x48408d80450302 0x75203ac60500ea))) (q (q (w 0x117c28f80770942 0x1f641af41718a52 0x46c29f8573012e 0x9720c0c5c70246) (w 0x187c0de8181026e 0x187c0df8074826f 0x60409b85568303 0x58430f41378b2e)) (q (w 0x56436081508303 0x704100877882a3 0x6fe10082b08373 0x4741c783030a7d) (w 0x21442b941d581de 0x30a107c1f70402 0x772061c18d0322 0x6362cb80870276)))) (q (q (q (w 0x7620c8c2d30b2d 0x7660fb85970276 0x3cc06280810ae5 0x117431040c581de) (w 0xb5c02080c503b2 0x5641de807284bb 0x1884062825d033e 0xb5c020813b03b2)) (q (w 0x8c4364824680e7 0x5542e3819f077a 0x1cc0568033029e 0x188409d82d70082) (w 0x165a019c59703b2 0x10621683bd00fe 0x1ce04080090321 0xcc2ed811d0361))) (q (q (w 0xe3c183818080ff 0x18542b98353020e 0x1814039852709ea 0x14fc310818d00ea) (w 0x10401985db00fe 0x35422340338c42 0xe341a4836d00f2 0x149c27a830303aa)) (q (w 0x14fc30b83c1085e 0x1b0c30c8621023a 0x1b3a020c5db01de 0x176c0de804107a2) (w 0x1aa40fb81c68083 0xbc0a880d5025a 0x18840b081bd07a2 0x106421e402f8b8e))))) (q (q (q (q (w 0x4b40ea81510692 0x11ec015814304a2 0x12a422f84ff09ea 0x10bc294851d0a4e) (w 0xbc30b83c10732 0x186402083f9080a 0x165c0b081bd0382 0x6c436181130ae6)) (q (w 0x17bc30d86210b8e 0x220a017c61f0bb6 0x25c08540418ba2 0xacc0f881170a7e) (w 0x1ce2e381c10aae 0x1f8c039820b04b1 0x117c23c84a90382 0x155c2e3842f0a52))) (q (q (w 0x6f409b861505ce 0x176c01783c10c3e 0x1ce30f8619080a 0x117c396820b0aad) (w 0x185c3e885c70c3e 0x176c017840500e6 0xb9c30f40738c3e 0x1fe17986f480f3)) (q (w 0x206223836d0842 0x155a03fc36d00fd 0x1d1428740ad81f2 0xa5414e82250ff2) (w 0xc43b1801905ca 0x171c2f783cd0732 0x187c03f841f07ca 0x1fe223836d071a)))) (q (q (q (w 0x2b403f83d10c2d 0x13d43f180810c32 0x147429384a909fe 0x1e40e084310a52) (w 0x6f403981370c2a 0x155c2e3861f0bb6 0xbe3108597005e 0xa3a039c34d0d09)) (q (w 0x1c34199407986c2 0xfec146865b09fe 0x9c22b407f86e6 0x8c405481b8804f) (w 0x2b603781088103 0x175a062c2310ccd 0xa433340d5840a 0x11e414c40298dce))) (q (q (w 0x4262948527020f 0x52a085c3010391 0x1d740ce411780ee 0xb7c11641378d16) (w 0x1a402e4143854e 0x10cc357869c80bb 0x3c425481e48297 0x52c3e385ab0a52)) (q (w 0x5460e080970866 0x55618e801f00e9 0x7c40f683c50b85 0x1b4c3da82c703ee) (w 0x8fc017807506c2 0x7c0aa862082c3 0x63600185808303 0x18820c8c06703e2)))))) (q (q (q (q (q (w 0x2234055419d8f66 0x71e15c80450373 0x182a0e4c2b90439 0x1fd41a281510792) (w 0x18340e481c7047e 0x1db402041518572 0x86c09881370ee6 0x147c27d868b04e2)) (q (w 0x7240aa81508083 0xf240aa860a82a3 0x8e400a861e82ab 0xf341e781550006) (w 0xfac296843c802b 0x71e00a83de82ab 0x55431b83c30c7d 0x560a88015038e))) (q (q (w 0x64407886ad0d71 0x3c610e87f50b02 0x5820aac1f70b85 0x27c07841618006) (w 0x58431081c10aca 0x170c10e40f186c2 0x540fb821f068a 0x89c22080f1008a)) (q (w 0x560dc81510302 0x95c15d80870d31 0x4840c082db05c6 0x48600a80f184fa) (w 0xc1423a805705c5 0x18420a8c287078e 0x14f4044815105ce 0x2ac17080ef0246)))) (q (q (q (w 0x54302860b013e 0xb1a090c1210aaa 0x5600a812106c2 0x52090c13903c1) (w 0xb540db40158302 0x7ec1eb4139803e 0xa8c26e80d90406 0x84054843901e6)) (q (w 0x66439041398272 0x13ec3458271058a 0x1814306813882a3 0x1474254865b02a2) (w 0x10cc14085290a3e 0x87402283cd059a 0x1b4c00a8245047a 0xf940e2839e8273))) (q (q (w 0x1741408367088a 0x12a42e0860504e2 0x13ec345852908f2 0x9141e684330a3e) (w 0x1843fd405d802a 0x40c15581c301b2 0xa1404f8441082e 0x12dc23c805d003e)) (q (w 0x8741e684330a52 0x4e43698245047a 0xa0202ec0150b82 0xc363804f0872) (w 0x7c11181f7002a 0x197c151863e80c3 0x7dc3fd84b30cb6 0x17a402e80610aca))))) (q (q (q (q (w 0x18602e801500c2 0x10e2002c0910009 0x185c2b98621079a 0x5403081398bb6) (w 0x18602e822303ee 0x5411181f70271 0x21c291413980ba 0x7c03086130676)) (q (w 0xf3444740618272 0x18602e80610472 0x17a20a8c18d0501 0x7c0a88061009e) (w 0x5402e82230272 0x164c0fb84ca80bb 0x1c4c28d40618da6 0x184024836109e6))) (q (q (w 0x1b4c0fb865080c3 0x18419d85650273 0x542f4805d0c42 0x58c0204061843a) (w 0x147c13888890de6 0xac29384c108be 0x7041cc85290952 0x4f2020c51d09fe)) (q (w 0x14a425480150ca6 0x15ca0a8c3cd0866 0x1e3c03680570fe2 0x9ac13881970c0a) (w 0x7dc3ef860482c3 0x1fc40e8825b0ae6 0x6ea0c0c3e50c36 0x175c12380fb0592)))) (q (q (q (w 0x1244226822b08ca 0x4a40b280630a16 0x6040e688170c0a 0xe8c0b183e50262) (w 0x5442ab81610062 0x17041cc877d0056 0x13ec34584a9096e 0x130428e84ff0a3e)) (q (w 0x14a422f80bf0a4e 0x4f402e81c10866 0x186c11c8015079a 0xb4116402b80c2) (w 0x8bc0ed4025804a 0xb62e0802510b2 0xa4407d803d0459 0x61423282a90d22))) (q (q (w 0x4dc25d84e9045e 0xb40948859089a 0x45c0318709004a 0x12dc1c185c109a6) (w 0x130428f868b0952 0x117c2ab81610a4e 0xf3409e84330a52 0x148a012c1c1002a)) (q (w 0x15c01286050676 0x99c06e40258aae 0x83a016c1150106 0x21dc212839f07ca) (w 0x15cc0fb802d0c0a 0x58401287f103a2 0x147c27d868b0aae 0x704219852908be)))))))) (q (q (q (q (q (q (q (w 0x541e6813d00ba 0x1dc401580610472 0x12a400a813d0382 0x8e41e684330a52) (w 0x12a4295805d00c2 0xf34219813d0a52 0x1740e080610472 0xa8c0f64025802a)) (q (w 0xb61e481ec8057 0x12a428e865b0055 0x13c01684350a52 0x202015c015003e) (w 0x1224029402d81e6 0x11600180448063 0x29a029c3d10155 0x3c013405d8786))) (q (q (w 0x1122013c2a70542 0x2aa030c0910136 0x7c29f40438086 0x542e340818a7a) (w 0x24618286888107 0x146404dc0250b8d 0x5e404d40a786c2 0xb6443986048137)) (q (w 0x4742b9853f060e 0xf2c07786c30226 0x176c0198617005e 0x6c42ed40bf8c42) (w 0x2aa05fc23f017e 0x48405540dd82b2 0x45e01f80aa81f7 0x2aa08ec13b0155)))) (q (q (q (w 0x53c05541219122 0x21604280fa8263 0x181a07dc01f017d 0xf14026413786ea) (w 0x75c38e83a08277 0x50401f8147025a 0x13ec27f84010156 0xe64408851f0a3a)) (q (w 0xb5435183c9017e 0x4dc1c5403f85c6 0x19cc077819f0602 0x136412a834907ca) (w 0x9f4163843f056e 0xf2405f80f10c0e 0xfc17180870c12 0x2fc00f82e30d46))) (q (q (w 0x3ec17180870c16 0x2fe147862c807f 0x92415a81870945 0x14a401184b708be) (w 0x10c43b2883b08ba 0x18fa011c0670402 0x1562078c3c7079e 0xa0207dc0ff01ee)) (q (w 0x4ba096c5730006 0x10b209ec5c70006 0x7c14241098212 0x1e08c8006828f) (w 0x50a08cc15b0269 0x6d40554135879a 0x53e0de80aa8287 0x2aa0a8c1ad0155))))) (q (q (q (q (w 0xf6c13140ab82ae 0x1a44092824882af 0x7940698166824b 0x2e40308449016e) (w 0x14a4008851680c3 0x80421880230eca 0x5a2011c10300ce 0x9ea05cc14302a2)) (q (w 0x1552069c621050e 0x7fc3d541438006 0x6400b869c82a3 0x6641f81f4802f) (w 0x9520acc14f0db1 0x58c246415b829e 0x5861cc805d0746 0x58e2ec80150b89))) (q (q (w 0x1382091c123035d 0x1d243cd84ab01d2 0x3a607f82070486 0x18120b2c45509c1) (w 0x9fa0b3c5ef04e6 0x186c0b3416984ea 0x109c0e9416782d2 0x4ce09985d882d3)) (q (w 0x6062e2804d0b8d 0x1d2410384970559 0x7042e0877d02be 0x13d412185290952) (w 0x3120c3c4330a4e 0x17040c3863d01d2 0x13d429484a9096e 0x145400684330a4e)))) (q (q (q (w 0x3fc41784330a4a 0xc4c1d98152818b 0x125c41183710822 0x81c3cd84f10402) (w 0x170438480ff02be 0x145429384f50982 0x12a40e0877d0a4a 0x184418084330a52)) (q (w 0x145400680c50c16 0x31641784330a4a 0x9e031831f004d 0x115c11980110e79) (w 0x79405280a101d3 0x142401385c30d36 0x13c43a4820706a6 0x14a425481c10b82))) (q (q (w 0x10cc29384f50982 0xfec15641878602 0xd2c1a8802702de 0x38c11a80e70316) (w 0x13d426084a90b82 0xc0429285150a4e 0x117c3e1806302e2 0x85a031c4330a52)) (q (w 0xe1428480e387f6 0xa407080e50252 0x17043e180630cce 0x14a422f84a90a3a) (w 0xc04219852709ea 0x39e0b6817480c7 0x4a611a823702b9 0x3a61a580e90a11)))))) (q (q (q (q (q (w 0x8cc074802708b5 0xe141a580e30a12 0xa407080e50142 0x18c07381290cce) (w 0x147c2e0818701ea 0x130429484a90a3a 0x149428a852709ea 0x17842f383010866)) (q (w 0x145400680c50bb2 0x20bc09e84330a4a 0xc5408582a6804f 0x1a6c19383250022) (w 0x117c2e08077002e 0x130428f868b0a52 0xa9a014c4330a4e 0x9c409a8437081e))) (q (q (w 0x46406f824700ba 0x124427083b1007a 0x113c22a84630902 0x199c0a880a10892) (w 0x1c24118814d028a 0x13ec25b851d0b82 0x1df429384c10a3e 0x117c3ce80290952)) (q (w 0xa60e084330a52 0x181c31285dd0c56 0x20bc05780270c4e 0x4741e94027827a) (w 0xc8201ec1310156 0x10a4104823306a6 0x7a40f188430142 0x8408b803d0282)))) (q (q (q (w 0x21403e84af0116 0x3540cf81f70956 0x8c41218749040e 0x170407f87e902be) (w 0x1a2c29484a9096e 0x3429384f50a3e 0x20bc21a85250a2a 0x1a9c1aa87568043)) (q (w 0x10c01e81411086 0x6840d283410a7a 0x1e6c1c7819f0346 0x3fc3f4815f040e) (w 0x14a425484b70b82 0x1454006852709ea 0xc0441784350a4a 0x4f401380210c22))) (q (q (w 0x8605f882f0266 0x9e2e0874f02c9 0xf617680610901 0x11e42ab81670c31) (w 0x10d429384f50a52 0x3ec417804d0042 0x25c09240438042 0x5fa02ec5c10462)) (q (w 0x4342e087e90462 0x3402185550c22 0x14a429284b70a2a 0x8409e882f086a) (w 0x176408485508087 0x170441780430bc6 0x189c02e40438042 0x14a425b85dd0ab2))))) (q (q (q (q (w 0x177407d882f085a 0x8609e80210086 0x13c2021c75102c1 0x1cb41a481f7024e) (w 0x186029851907d6 0x185c12182710085 0x170420680610c32 0x13fc28f84fb0d16)) (q (w 0x149c27a84c10a3a 0x3fc010804d0862 0x7c1e486188043 0x32409e40218042) (w 0x18141e484350a3a 0x4ca010c0210c16 0x8601085e10792 0x18941e4804d0c29))) (q (q (w 0xa2010c0210c0e 0x20bc097861f0c36 0xa0c12280af003e 0x1e1b380068053) (w 0x20400380230259 0xcf42ab861b015a 0x14a423c8021003e 0x20bc01484350b82)) (q (w 0x70c0024007848a 0x3dc02e40058222 0xa629484b70047 0x1a432381770009) (w 0x9401985570206 0x12dc23c8181025a 0x17bc2198529059a 0x7c417861f0c36)))) (q (q (q (w 0x1612280070042 0x14302802b0b89 0x8400f809b0042 0x1e0bc8024800b) (w 0x18141e4801b0b89 0x92c1bd81568037 0x3dc13d85f90e1e 0x130414383c90132)) (q (w 0x147432d883f0a4e 0x6c30540218f1a 0x932002c245000a 0x6e14580a5028a) (w 0x2608d80090241 0x19640e085c10079 0x3c0a5402b8de6 0x3e00b873d0022))) (q (q (w 0x6c40ea81130df1 0x1bc020802a8023 0x60400780110aae 0x117c34584c109ea) (w 0x186430d84a908f2 0x147c29386150c3e 0x20bc216804d0a52 0xba008c005047e)) (q (w 0x8fc008840d003e 0x3f40a44011800a 0x13fc32d80af0b8a 0x130430383010a3a) (w 0x5e1e4842d0a4e 0x1bac0d380b3039d 0x148412f82cb04ee 0xdc1b784570936))))))) (q (q (q (q (q (q (w 0x2c440d803b0032 0xa9400980170aaa 0x8fc180807f0196 0xa1c30385eb0c1a) (w 0x13fc32d852908be 0x149c27a84c10a3a 0xf2421685250a2a 0x215c18c830e8027)) (q (w 0x81c32580c1041a 0x1b642b8813701ea 0xa1c30385eb0c1a 0x155200bc65b0792) (w 0x18440a780170cae 0x149c32d84f50026 0xa1c1e4842d0a3a 0x4430586050c0e))) (q (q (w 0x7c0b14011800a 0x1411f801100ea 0x17bc08385568023 0x14a429386150c36) (w 0xfc417842d009a 0x1fe2009c0050022 0x3bc01a834f013e 0x7408e81df01ba)) (q (w 0xbc02683bd057e 0x8fc009840d029e 0x4e0028011007e 0x15541e4812b0b89) (w 0xfc009860b0c0a 0x1fe2009c0050022 0x204044809f0202 0xa042aa81230b8a)))) (q (q (q (w 0x4c03a8009003e 0x160028011007e 0x170c11581a3110d 0x70425484b503f2) (w 0x11e4086819502ee 0x261e2842f0a52 0x131c0fe805f089d 0xd2416340118d4e)) (q (w 0x11541d884a28027 0x1d9404a808f0072 0x117c25b864d094e 0x15a200bc4350a52) (w 0x854278401982d6 0x7621a852709ea 0x17a400ac0150ba9 0xfac403817c8057))) (q (q (w 0xce0a7851900a6 0x175201ac0150c59 0xd2422081f7075e 0x8743da85810c42) (w 0x1baa01ec0150c5a 0xa1c082803d0dfa 0x5431f85810c5a 0x1924310821d0f6a)) (q (w 0x184a01ec5650bd2 0x43413a4041803e 0x18fc32486210087 0x188202fc03d0aca) (w 0xf42ea85650272 0x1884020805f0c5a 0x12ac14f8030807b 0x6ac38382930c6e))))) (q (q (q (q (w 0x19143008033065e 0x1c405a8037050e 0x2642f4803d00ce 0x18841ba856501f2) (w 0x16043da85e88063 0x13b400f86130062 0x137c32d84790a02 0x159431f80d309c6)) (q (w 0x17a401a862106ea 0x108c402852e8063 0x11a01ac049083a 0xd0c07580ed031e) (w 0x6ac13488570626 0x119c1ba86450c02 0xec0cd847f09da 0x93c06684e30cb6))) (q (q (w 0x15432b86550512 0x18fc143809906ea 0x18b408686210c02 0x1752018c5650062) (w 0xd8401e8519004a 0x18fa018c031043a 0xee32486210f3e 0x8743da80f50b01)) (q (w 0x23201dc5e90076 0x137c383850105f6 0x6740d582870526 0x18fc01ec6210c02) (w 0xdd431b858101ea 0x17a4018803302b2 0xec206821d0c42 0x175201dc6210a6e)))) (q (q (q (w 0x11e310803b005a 0xdac22081f7055d 0x11c2c08621043a 0x3fc01d85d50382) (w 0xac316403b8076 0x1602023c03b0057 0x11c2ea8621005a 0xe5c16883fc805b)) (q (w 0xcec1b1806d0726 0xec316802d022a 0xb631080410062 0x94a018c3610439) (w 0x274049857d089e 0x3fc3cf403b85fe 0x11e0bd82648083 0x12a4061861d10c1))) (q (q (w 0x145428e84ff0a52 0xb41e484310a4a 0xa2c01b82a48093 0x17e0f6802c80ab) (w 0x36c05e80390075 0x11e433b83cf00ce 0x1e6429384f50a52 0x7c40aa403b805a)) (q (w 0x18601687b50882 0x9c0fb82410d41 0x3c03085db0012 0x117c25484b70b8e) (w 0x19dc29285150a52 0xf24260830100aa 0x149c27a86eb0692 0x72004c02d0f1a)))))) (q (q (q (q (q (w 0xa1c03f803b02a6 0x19dc260851d0792 0x149c27a86eb0602 0xc74004802d0f1a) (w 0x149428a800d000a 0xb402f83c90f1a 0xc30f400981f2 0x2601680050012)) (q (w 0x24006c28f0059 0x240a185568013 0x260168005063a 0x171a00ec0830bb5) (w 0x12dc00e80f700ba 0xb430d87990a52 0xc00240098012 0xb40f5802d0012))) (q (q (w 0x1572013c5570013 0x4ec0a1403b8012 0x9c016803b0ac6 0x103401740098012) (w 0x6fc22040278012 0x120c0b483b68077 0x1a4422a81850312 0x5c109808f00f6)) (q (w 0x2dc22c80370072 0x147427f845f096e 0xf243c6852908f2 0x193200bc0f7005a) (w 0x117c25b801701ee 0x9c02f878d0a52 0x12d200bc61b005a 0xec4371823b0032)))) (q (q (q (w 0x3408681b308aa 0xf240e080070efa 0x1e34294845f0952 0x171c01685ef0c36) (w 0x17bc00b805b00d6 0x1e02f8009004e 0x4fc006c00302c5 0x9840164017805a)) (q (w 0xf2402680168033 0x103400c8021005a 0x2400385c1005a 0x262ab800780be) (w 0x50a00bc0070ab9 0x5c1e48009009a 0x1852003c007005a 0x51c30d4009803a))) (q (q (w 0x3600f800c802f 0x2fa00cc28f0012 0xc016401d8136 0x1c08981b08043) (w 0x57c0fb803a804f 0x8401686190792 0xe4c08f853e806f 0x10ac1f282190122)) (q (w 0x187c03c8025102e 0x185419d802d003a 0x14542ed8037000e 0x18641e4842f0a4a) (w 0x94200ec02d0042 0xddc00d801102e6 0x3c1b8804905fe 0x3bc361879b0602))))) (q (q (q (q (w 0x9c01781b10ae6 0x13d428a801d047e 0x149c292845f0982 0x18641e4842f0a52) (w 0x1c2e080210c36 0x1401085c7005a 0x14c3f54007805a 0x772007c007023a)) (q (w 0x460038087023a 0x6e00880030aad 0xb0200ec61b0045 0xa43cc4021800e) (w 0x1baa011c0030c3e 0x2c2b981050026 0x13d4011804f0032 0x3c30f87990a4e))) (q (q (w 0x5c00d8003063a 0x2e2007c13d000e 0x14c39680350422 0x192200bc00707d6) (w 0xcfc31f80170086 0x188400885650706 0x31a00bc00f0bd2 0x35c02384b308de)) (q (w 0x27c31f80f1050e 0x19241fe81830baa 0x146421582bd0b02 0x18b41b086d3059a) (w 0x15943008645002e 0x3c2f486210022 0x4c0f94017800e 0x15c180809f020a)))) (q (q (q (w 0x78432485d50b02 0x9f408e80330042 0xcfc00380150c5a 0x15943108017002a) (w 0x102007c00f0022 0x12dc00e40118152 0x28a009c4310a52 0x10c418e80f70462)) (q (w 0x660078004802f 0x3e00c800f0439 0x1a8a00cc00704f9 0x1c161401b800e) (w 0x8e00382c68043 0xb3a000c0070001 0x1c0054027800e 0xa600382e88017))) (q (q (w 0x21a016c0070f11 0x1c01f4033800e 0xd60028612800f 0x56a01bc0050439) (w 0xc2f440398032 0xfe02285648077 0x18da020c13d0ba9 0x10f2021c00f0472)) (q (w 0xcec018878f0702 0xea018c00f0066 0x1ca006c00d002a 0x12640d4810f040e) (w 0x13d43f4807b08d2 0x7ec10184b709fe 0x10e4294851d0a4e 0x186c1e08573085e))))))))) (q (q (q (q (w 0x5607f85c10b8e 0x187c00a80a70c29 0x56021800b0c42 0x3fc2c083750079) (w 0xc4054800b017e 0x5401f80030082 0xd040c940158086 0x1e6c13787a109e2)) (q (w 0xe642e080bf0602 0x13ec29484b70c36 0x13d428e84ff0a3e 0x10c1df842f0a4e) (w 0x10e40fb86d30b8e 0xefc2e3857301e6 0xc6310800b0086 0x460188011017d))) (q (q (w 0x6c008833b0b25 0xc401f80030082 0x3c18e8015081a 0x742e34011806e) (w 0x14a425b80050006 0x4402183c1085e 0x34200dc621002b 0x7bc06482290966)) (q (w 0x200ec23106ea 0x8a42378051019e 0x27c1ba801d0192 0xf0c06b862d021a) (w 0x175400d801f004a 0x10c2e08011002a 0x7dc0144001801e 0x2c2b981cb0872)))) (q (q (q (w 0x3c00285570b8e 0x4c005c0050006 0x5c00240118b8e 0x18ba009c00b0022) (w 0x1efc14d8297005a 0x120c0f384270852 0x164110806510b2 0x191c05d80d9019e)) (q (w 0x404f80130206 0x14a423c84a90b82 0x147432d851f09f6 0x3c00580110862) (w 0x431f400b8082 0xec2ed40018016 0xba005c0350002 0xe2008c0010006))) (q (q (w 0x442f48649004e 0xd2401140118002 0x155c2b9810509e2 0x2c3da8003000e) (w 0xd40088301079e 0x17a400c80208007 0x1034001800f0002 0xa3c001c0350022)) (w 0x1c0068008800f 0xac00180350002 0x12a000c0010006 0x831d000a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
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
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h81 h92 h100 h122 h123 h126 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720287 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1512,(R Z2832 u63 63),(R Z4097 u124 124)⟩,⟨Z497,(R Z1761 u100 100),Z3488,Z497⟩,⟨Z788,(R u36 Z2028 36),Z3789,Z788⟩,⟨(R u85 Z1112 85),(R (R Z2430 u79 79) u107 107),(R Z3958 u124 124),(R u85 Z1112 85)⟩⟩,⟨⟨Z88,(R u126 Z1544 126),(R Z2910 u128 128),(R (R Z4130 u107 107) u124 124)⟩,⟨(R u15 Z524 15),(R (R u36 Z1839 36) u44 44),Z3569,(R u15 Z524 15)⟩,⟨Z822,(R (R Z2138 u44 44) u58 58),Z3860,Z822⟩,⟨Z1191,(R Z2563 u58 58),(R Z4029 u20 20),Z1191⟩⟩,⟨⟨Z181,Z1608,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z4154⟩,⟨Z604,(R u101 (R Z1904 u69 69) 101),Z3658,Z604⟩,⟨Z936,(R u37 Z2278 37),(R Z3911 u115 115),Z936⟩,⟨(R u57 Z1239 57),Z2649,(R Z4051 u91 91),(R u57 Z1239 57)⟩⟩,⟨⟨Z466,(R u37 (R u1 Z1672 1) 37),Z3341,Z466⟩,⟨(R u15 Z729 15),(R u37 Z1960 37),Z3722,(R u15 Z729 15)⟩,⟨(R u85 Z1062 85),(R u126 Z2367 126),Z3935,(R u85 Z1062 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u101 (R u85 Z2736 85) 101),(R Z4072 u115 115),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1525 u62 62),(R u127 Z2852 127),Z4116⟩,⟨Z504,(R u36 Z1774 36),Z3505,Z504⟩,⟨Z794,Z2045,Z3816,Z794⟩,⟨(R u21 Z1133 21),(R (R Z2458 u44 44) u64 64),(R Z4011 u124 124),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1553,(R u57 Z2928 57),Z4136⟩,⟨(R u15 Z531 15),(R u37 Z1873 37),Z3579,(R u15 Z531 15)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2156,Z3864,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1205 u20 20),(R (R Z2588 u113 113) u122 122),Z4035,(R Z1205 u20 20)⟩⟩,⟨⟨Z333,(R (R Z1629 u28 28) u64 64),Z3317,(R Z4162 u124 124)⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1908 37),Z3666,(R (R Z666 u69 69) u79 79)⟩,⟨(R Z959 u20 20),Z2329,Z3918,(R Z959 u20 20)⟩,⟨(R u57 Z1251 57),(R u36 Z2655 36),(R Z4056 u91 91),(R u57 Z1251 57)⟩⟩,⟨⟨Z472,(R u101 (R u65 Z1698 65) 101),Z3408,Z472⟩,⟨(R u15 Z743 15),Z1983,Z3749,(R u15 Z743 15)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u126 Z2372 126),Z3944,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2778 u62 62),(R Z4076 u124 124),(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z1533 126),(R Z2880 u64 64),Z4120⟩,⟨Z515,Z1791,Z3521,Z515⟩,⟨Z814,(R Z2059 u100 100),Z3823,Z814⟩,⟨(R u21 Z1144 21),(R Z2482 u128 128),(R Z4020 u20 20),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1559 15),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4142⟩,⟨Z570,(R u101 Z1890 101),Z3613,Z570⟩,⟨Z903,(R Z2169 u122 122),Z3875,Z903⟩,⟨Z1217,Z2610,Z4041,Z1217⟩⟩,⟨⟨(R u1 Z411 1),Z1635,Z3322,(R u1 Z411 1)⟩,⟨Z684,(R u101 Z1932 101),Z3707,Z684⟩,⟨(R Z1037 u92 92),Z2340,Z3925,(R Z1037 u92 92)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2686,(R Z4060 u91 91),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z476,(R u36 Z1726 36),Z3433,Z476⟩,⟨(R u15 Z778 15),Z2009,Z3760,(R u15 Z778 15)⟩,⟨(R u21 Z1081 21),(R u15 Z2386 15),Z3950,(R u21 Z1081 21)⟩,⟨(R u85 Z1475 85),(R u126 Z2794 126),(R Z4084 u107 107),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z1539 126),Z2886,(R (R Z4126 u107 107) u115 115)⟩,⟨(R u15 Z519 15),(R u36 Z1825 36),Z3546,(R u15 Z519 15)⟩,⟨Z818,(R u57 Z2076 57),Z3833,Z818⟩,⟨(R u85 Z1169 85),(R u57 Z2490 57),(R Z4025 u20 20),(R u85 Z1169 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u127 Z1583 127),(R (R Z3129 u62 62) u63 63),(R Z4148 u115 115)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1895 101),Z3620,(R (R Z589 u28 28) u44 44)⟩,⟨Z923,(R (R Z2195 u44 44) u59 59),(R Z3902 u91 91),Z923⟩,⟨Z1223,(R Z2618 u59 59),Z4045,Z1223⟩⟩,⟨⟨Z460,(R Z1656 u128 128),Z3328,Z460⟩,⟨Z700,(R u101 Z1939 101),Z3715,Z700⟩,⟨(R Z1041 u92 92),(R Z2353 u62 62),Z3931,(R Z1041 u92 92)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u37 (R u21 Z2710 21) 37),Z4068,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z480,Z1732,Z3439,Z480⟩,⟨(R u15 Z784 15),Z2019,Z3775,(R u15 Z784 15)⟩,⟨(R u85 Z1104 85),(R u15 Z2395 15),(R Z3954 u115 115),(R u85 Z1104 85)⟩,⟨Z1501,Z2806,Z4088,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1514,(R u127 Z2840 127),(R Z4098 u124 124)⟩,⟨Z498,(R u36 Z1770 36),Z3495,Z498⟩,⟨Z789,(R u36 Z2029 36),Z3792,Z789⟩,⟨Z1129,Z2435,(R Z3985 u91 91),Z1129⟩⟩,⟨⟨(R u1 Z90 1),(R u126 Z1545 126),(R Z2911 u128 128),Z4133⟩,⟨Z528,(R (R u36 Z1842 36) u44 44),Z3570,Z528⟩,⟨Z823,(R (R Z2140 u44 44) u58 58),Z3861,Z823⟩,⟨Z1197,(R Z2565 u58 58),(R Z4030 u20 20),Z1197⟩⟩,⟨⟨Z184,Z1609,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4155⟩,⟨Z606,Z1905,Z3661,Z606⟩,⟨Z954,(R u37 Z2285 37),Z3913,Z954⟩,⟨(R u57 Z1242 57),(R u36 Z2650 36),(R Z4052 u91 91),(R u57 Z1242 57)⟩⟩,⟨⟨Z469,(R u37 (R u1 Z1677 1) 37),Z3351,Z469⟩,⟨(R u15 Z730 15),(R u37 Z1961 37),Z3724,(R u15 Z730 15)⟩,⟨(R u85 Z1066 85),Z2368,Z3936,(R u85 Z1066 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),Z4073,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1527,(R Z2855 u115 115),(R Z4117 u115 115)⟩,⟨Z506,(R u36 Z1775 36),Z3506,Z506⟩,⟨Z795,Z2051,Z3817,Z795⟩,⟨(R u21 Z1140 21),(R Z2459 u64 64),(R Z4017 u20 20),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1554,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4137⟩,⟨Z532,(R u37 Z1879 37),Z3589,Z532⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2164 u105 105) u122 122),Z3866,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1213,(R (R Z2589 u113 113) u122 122),Z4037,Z1213⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z1631 u28 28) u64 64),Z3318,(R (R Z348 u69 69) u79 79)⟩,⟨Z671,(R u37 Z1910 37),Z3668,Z671⟩,⟨Z968,Z2330,(R Z3922 u20 20),Z968⟩,⟨Z1288,Z2658,(R Z4057 u91 91),Z1288⟩⟩,⟨⟨Z473,Z1712,Z3412,Z473⟩,⟨(R u15 Z746 15),(R u101 Z1986 101),Z3756,(R u15 Z746 15)⟩,⟨(R u21 Z1077 21),(R u126 Z2374 126),(R Z3945 u91 91),(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),(R u126 Z2790 126),Z4081,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z1536 126),(R Z2881 u64 64),(R Z4121 u124 124)⟩,⟨Z516,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3522,Z516⟩,⟨Z815,(R u57 Z2067 57),Z3825,Z815⟩,⟨(R u85 Z1156 85),(R Z2484 u128 128),(R Z4021 u20 20),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u15 Z1561 15),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4143⟩,⟨Z576,(R u101 Z1891 101),Z3614,Z576⟩,⟨(R Z904 u20 20),(R (R Z2191 u44 44) u59 59),Z3881,(R Z904 u20 20)⟩,⟨Z1219,Z2613,Z4042,Z1219⟩⟩,⟨⟨Z429,Z1646,Z3323,Z429⟩,⟨Z687,(R u101 Z1933 101),Z3708,Z687⟩,⟨Z1038,Z2342,Z3927,Z1038⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z2694 u100 100) u115 115) u124 124),(R Z4061 u91 91),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z477,(R u36 Z1727 36),Z3434,Z477⟩,⟨(R u15 Z780 15),Z2011,Z3761,(R u15 Z780 15)⟩,⟨(R u21 Z1083 21),Z2387,(R Z3951 u107 107),(R u21 Z1083 21)⟩,⟨(R u85 Z1481 85),(R u126 Z2796 126),Z4085,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1540,Z2889,(R Z4127 u107 107)⟩,⟨Z520,(R u36 Z1828 36),Z3547,Z520⟩,⟨Z819,(R u57 Z2080 57),Z3854,Z819⟩,⟨(R u85 Z1170 85),Z2541,(R Z4026 u20 20),(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u127 Z1588 127),(R u126 Z3204 126),(R Z4149 u115 115)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1896 101),Z3651,(R (R Z590 u28 28) u44 44)⟩,⟨Z924,Z2262,Z3905,Z924⟩,⟨Z1225,(R Z2619 u59 59),Z4046,Z1225⟩⟩,⟨⟨Z462,(R (R Z1657 u92 92) u128 128),Z3331,Z462⟩,⟨Z709,(R u101 Z1941 101),Z3716,Z709⟩,⟨(R u21 Z1046 21),(R Z2354 u62 62),Z3932,(R u21 Z1046 21)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u37 (R u21 Z2716 21) 37),(R Z4069 u107 107),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z484,Z1755,Z3463,Z484⟩,⟨(R u15 Z785 15),(R u36 Z2022 36),Z3776,(R u15 Z785 15)⟩,⟨(R u85 Z1106 85),(R u15 Z2400 15),Z3955,(R u85 Z1106 85)⟩,⟨Z1503,Z2812,(R Z4089 u115 115),Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1517,(R u127 Z2841 127),(R Z4114 u107 107)⟩,⟨Z499,(R u36 Z1771 36),Z3500,Z499⟩,⟨Z790,(R u36 Z2030 36),Z3810,Z790⟩,⟨(R u21 Z1130 21),(R (R Z2456 u44 44) u64 64),(R Z3997 u107 107),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u126 Z1546 126),(R u57 Z2926 57),(R Z4134 u115 115)⟩,⟨(R u15 Z529 15),(R (R u36 Z1843 36) u44 44),Z3572,(R u15 Z529 15)⟩,⟨(R Z824 u79 79),(R (R Z2141 u44 44) u58 58),Z3862,(R Z824 u79 79)⟩,⟨Z1202,Z2579,(R (R Z4031 u20 20) u124 124),Z1202⟩⟩,⟨⟨(R Z298 u69 69),(R Z1627 u28 28),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z4156 u124 124)⟩,⟨(R Z612 u92 92),(R u37 Z1906 37),Z3663,(R Z612 u92 92)⟩,⟨Z956,(R u101 Z2304 101),Z3914,Z956⟩,⟨(R u57 Z1245 57),Z2652,(R Z4054 u91 91),(R u57 Z1245 57)⟩⟩,⟨⟨Z470,(R u37 (R u1 Z1678 1) 37),Z3352,Z470⟩,⟨(R u15 Z731 15),(R u37 Z1969 37),Z3743,(R u15 Z731 15)⟩,⟨(R u85 Z1068 85),(R u126 Z2369 126),(R Z3937 u124 124),(R u85 Z1068 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2753,Z4074,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1529,Z2859,Z4118⟩,⟨Z512,Z1782,Z3517,Z512⟩,⟨Z796,Z2052,Z3820,Z796⟩,⟨(R u21 Z1142 21),(R (R Z2460 u44 44) u64 64),(R (R Z4018 u20 20) u91 91),(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z1556 15),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4138 u124 124)⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R u37 (R Z1888 u5 5) 37),Z3602,(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨Z883,(R (R Z2166 u105 105) u122 122),Z3868,Z883⟩,⟨Z1215,(R (R Z2591 u113 113) u122 122),Z4039,Z1215⟩⟩,⟨⟨Z402,(R (R Z1632 u28 28) u64 64),Z3319,Z402⟩,⟨Z678,(R u37 Z1911 37),Z3670,Z678⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2333,Z3923,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1305,(R u36 Z2661 36),(R (R Z4058 u91 91) u115 115),Z1305⟩⟩,⟨⟨Z474,(R u36 Z1723 36),Z3417,Z474⟩,⟨(R u15 Z747 15),(R u101 Z1987 101),Z3758,(R u15 Z747 15)⟩,⟨(R u21 Z1078 21),Z2382,Z3946,(R u21 Z1078 21)⟩,⟨(R u21 Z1452 21),Z2791,Z4082,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1537,(R Z2884 u64 64),(R Z4124 u107 107)⟩,⟨(R u15 Z517 15),(R u36 Z1819 36),Z3524,(R u15 Z517 15)⟩,⟨Z816,(R u57 Z2070 57),Z3829,Z816⟩,⟨(R u85 Z1157 85),(R Z2485 u128 128),(R Z4023 u20 20),(R u85 Z1157 85)⟩⟩,⟨⟨Z141,(R u15 Z1565 15),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4144⟩,⟨(R Z587 u44 44),(R u101 Z1892 101),Z3616,(R Z587 u44 44)⟩,⟨(R Z906 u20 20),(R (R Z2193 u44 44) u59 59),Z3896,(R Z906 u20 20)⟩,⟨Z1221,(R Z2615 u59 59),(R Z4043 u115 115),Z1221⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1654 u92 92) u128 128),Z3325,(R u65 Z437 65)⟩,⟨Z690,(R u101 Z1934 101),Z3712,Z690⟩,⟨(R Z1039 u92 92),Z2344,Z3929,(R Z1039 u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R Z2697 u100 100) u115 115) u124 124),(R (R Z4062 u91 91) u124 124),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z478,(R u36 Z1728 36),Z3436,Z478⟩,⟨(R u15 Z781 15),(R u36 Z2016 36),Z3762,(R u15 Z781 15)⟩,⟨(R u21 Z1085 21),(R u15 Z2389 15),Z3952,(R u21 Z1085 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u126 Z2797 126),Z4086,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z1541 126),(R Z2907 u128 128),(R Z4128 u107 107)⟩,⟨Z521,(R u36 Z1831 36),Z3563,Z521⟩,⟨Z820,Z2117,Z3858,Z820⟩,⟨Z1180,Z2551,(R (R Z4027 u20 20) u115 115),Z1180⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1600 u79 79) u91 91),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R Z4150 u115 115)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1898 101),Z3653,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z932 u81 81),(R (R (R Z2273 u100 100) u107 107) u124 124),Z3907,(R Z932 u81 81)⟩,⟨Z1226,Z2647,(R Z4047 u124 124),Z1226⟩⟩,⟨⟨Z463,(R (R Z1658 u92 92) u128 128),Z3333,Z463⟩,⟨Z723,Z1958,Z3719,Z723⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u126 Z2358 126),(R Z3933 u115 115),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u37 (R u21 Z2719 21) 37),Z4070,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z488,Z1758,Z3465,Z488⟩,⟨(R u15 Z786 15),(R u36 Z2023 36),Z3780,(R u15 Z786 15)⟩,⟨(R u85 Z1109 85),(R u127 Z2411 127),Z3956,(R u85 Z1109 85)⟩,⟨Z1506,Z2813,Z4091,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1524 u62 62),Z2842,Z4115⟩,⟨Z501,(R u36 Z1773 36),Z3501,Z501⟩,⟨Z792,Z2031,Z3814,Z792⟩,⟨(R u21 Z1131 21),(R Z2457 u44 44),(R Z4003 u115 115),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1547,(R u57 Z2927 57),Z4135⟩,⟨(R u15 Z530 15),(R (R u36 Z1844 36) u44 44),Z3578,(R u15 Z530 15)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2143 u44 44) u58 58),Z3863,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1203 u20 20),Z2586,(R Z4034 u91 91),(R Z1203 u20 20)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1628 u28 28) u64 64),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4157 u124 124)⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1907 37),Z3665,(R (R Z665 u69 69) u79 79)⟩,⟨(R Z957 u20 20),(R (R Z2325 u105 105) u125 125),(R Z3915 u124 124),(R Z957 u20 20)⟩,⟨(R u57 Z1248 57),(R u36 Z2653 36),(R (R Z4055 u91 91) u107 107),(R u57 Z1248 57)⟩⟩,⟨⟨Z471,(R u101 (R u65 Z1692 65) 101),Z3384,Z471⟩,⟨(R u15 Z734 15),(R u37 Z1972 37),Z3746,(R u15 Z734 15)⟩,⟨(R u85 Z1073 85),(R u126 Z2371 126),(R Z3943 u20 20),(R u85 Z1073 85)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2777 u62 62),Z4075,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z1530 126),Z2875,Z4119⟩,⟨(R u15 Z513 15),Z1785,Z3519,(R u15 Z513 15)⟩,⟨Z797,Z2057,Z3821,Z797⟩,⟨(R u21 Z1143 21),(R (R Z2461 u44 44) u64 64),(R Z4019 u20 20),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1558,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z4141 u115 115)⟩,⟨Z565,(R u101 Z1889 101),Z3603,Z565⟩,⟨Z901,(R (R Z2168 u105 105) u122 122),Z3872,Z901⟩,⟨Z1216,Z2604,(R Z4040 u107 107),Z1216⟩⟩,⟨⟨(R u1 Z408 1),Z1634,Z3321,(R u1 Z408 1)⟩,⟨Z681,(R u37 Z1913 37),Z3680,Z681⟩,⟨(R Z1036 u92 92),Z2336,(R Z3924 u91 91),(R Z1036 u92 92)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u36 Z2664 36),(R Z4059 u91 91),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z475,(R u36 Z1724 36),Z3432,Z475⟩,⟨Z777,(R u101 Z1999 101),Z3759,Z777⟩,⟨(R u21 Z1080 21),Z2383,Z3948,(R u21 Z1080 21)⟩,⟨Z1470,(R u126 Z2793 126),(R Z4083 u107 107),Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1538,(R Z2885 u64 64),(R Z4125 u107 107)⟩,⟨(R u15 Z518 15),(R u36 Z1822 36),Z3525,(R u15 Z518 15)⟩,⟨Z817,(R u57 Z2074 57),Z3830,Z817⟩,⟨(R u85 Z1159 85),(R Z2487 u128 128),(R (R Z4024 u20 20) u107 107),(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u15 Z1570 15),(R u57 Z3124 57),(R Z4145 u124 124)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1894 101),Z3619,(R (R Z588 u28 28) u44 44)⟩,⟨Z922,(R (R Z2194 u44 44) u59 59),Z3901,Z922⟩,⟨Z1222,(R Z2616 u59 59),Z4044,Z1222⟩⟩,⟨⟨Z459,(R (R Z1655 u92 92) u128 128),Z3327,Z459⟩,⟨Z698,(R u101 Z1937 101),Z3713,Z698⟩,⟨(R Z1040 u92 92),Z2347,(R Z3930 u107 107),(R Z1040 u92 92)⟩,⟨Z1331,Z2700,Z4066,Z1331⟩⟩,⟨⟨Z479,Z1729,Z3437,Z479⟩,⟨(R u15 Z783 15),(R u36 Z2017 36),Z3763,(R u15 Z783 15)⟩,⟨(R u85 Z1103 85),(R u15 Z2391 15),Z3953,(R u85 Z1103 85)⟩,⟨Z1500,Z2802,Z4087,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z1542 126),(R Z2909 u128 128),(R Z4129 u107 107)⟩,⟨Z522,(R u36 Z1837 36),Z3564,Z522⟩,⟨Z821,Z2135,Z3859,Z821⟩,⟨Z1182,(R Z2562 u58 58),(R Z4028 u20 20),Z1182⟩⟩,⟨⟨Z175,Z1606,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R (R Z4151 u115 115) u124 124)⟩,⟨Z602,(R u101 Z1901 101),Z3656,Z602⟩,⟨(R Z934 u81 81),(R (R (R Z2274 u100 100) u107 107) u124 124),(R Z3908 u107 107),(R Z934 u81 81)⟩,⟨Z1228,Z2648,(R Z4050 u91 91),Z1228⟩⟩,⟨⟨Z465,(R u37 (R u1 Z1666 1) 37),Z3339,Z465⟩,⟨(R u15 Z725 15),(R u37 Z1959 37),Z3721,(R u15 Z725 15)⟩,⟨(R u85 Z1060 85),(R u126 Z2361 126),Z3934,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u37 (R u21 Z2720 21) 37),Z4071,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z495,(R Z1760 u100 100),Z3467,Z495⟩,⟨(R u15 Z787 15),Z2025,Z3784,(R u15 Z787 15)⟩,⟨(R u85 Z1111 85),(R u127 Z2416 127),Z3957,(R u85 Z1111 85)⟩,⟨Z1511,(R Z2830 u63 63),Z4092,Z1511⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
