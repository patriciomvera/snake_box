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
private def s1865253 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1080978823360118928) (lf 3359063) (lf 141838207991812)) (node (lf 1261021641035644936) (lf 14832738461) (lf 116558702215196) (lf 1261021641035644936)) (node (lf 7449468967) (lf 16712016101) (lf 7449468967) (lf 7449468967)) (node (lf 6778691653) (lf 3195139) (lf 6778691653) (lf 6778691653))) (node (node (lf 10268844169) (lf 990910679573217428) (lf 3391845) (lf 10268844169)) (node (lf 8117288054694580748428) (lf 53332690051105) (lf 2031736) (lf 8117288054694580748428)) (node (lf 1387141674136010772) (lf 132507192058063) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 127008023109831) (lf 3375385) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 46730922074117) (lf 136903762043093) (lf 3408249) (lf 46730922074117)) (node (lf 53330676293661) (lf 13134550210374361710628) (lf 116561118134336) (lf 53330676293661)) (node (lf 35738222026805) (lf 16712130791) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315529805) (lf 3326251) (lf 7315529805) (lf 7315529805))) (node (node (lf 47830433718291) (lf 53332555816989) (lf 85772107743256) (lf 47830433718291)) (node (lf 56628540203047) (lf 1908841) (lf 131956428636256) (lf 56628540203047)) (node (lf 4362592303) (lf 16712122600) (lf 4362592303) (lf 4362592303)) (node (lf 16040730831) (lf 3522881) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 4630683653) (lf 5704933395) (lf 3539287) (lf 4630683653)) (node (lf 119307280507029) (lf 53332690001999) (lf 126454307012636) (lf 119307280507029)) (node (lf 62126769446929) (lf 62129722662957) (lf 62126769446929) (lf 62126769446929)) (node (lf 14228750533) (lf 3293443) (lf 14228750533) (lf 14228750533))) (node (node (lf 6493974569610265067656) (lf 1761367) (lf 3408231) (lf 6493974569610265067656)) (node (lf 6375858209) (lf 1585320401323032608) (lf 123157382692916) (lf 6375858209)) (node (lf 1499191) (lf 1974385) (lf 1499191) (lf 1499191)) (node (lf 5436399625) (lf 3490073) (lf 5436399625) (lf 5436399625))) (node (node (lf 46732801187861) (lf 136903762043033) (lf 3506553) (lf 46732801187861)) (node (lf 88521223381137) (lf 15571132612) (lf 126456722931776) (lf 88521223381137)) (node (lf 33538661785629) (lf 2023639) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906513101) (lf 3506485) (lf 15906513101) (lf 15906513101))) (node (node (lf 47830433718279) (lf 53332555702301) (lf 105563317338136) (lf 47830433718279)) (node (lf 1441928) (lf 7584161895) (lf 136354743648356) (lf 1441928)) (node (lf 12886466742) (lf 1933532) (lf 12886466742) (lf 12886466742)) (node (lf 1712209) (lf 3408201) (lf 1712209) (lf 1712209)))) (node (node (node (lf 2617434119) (lf 14698586323) (lf 3375457) (lf 2617434119)) (node (lf 1786011) (lf 123710025195735) (lf 1490998) (lf 1786011)) (node (lf 3691421747) (lf 16175177933) (lf 3691421747) (lf 3691421747)) (node (lf 5839118407) (lf 3449251) (lf 5839118407) (lf 5839118407))) (node (node (lf 15944596496403) (lf 1540282755446259734) (lf 3342703) (lf 15944596496403)) (node (lf 6509830173) (lf 1013431976714764448) (lf 136351522422836) (lf 6509830173)) (node (lf 1396149973036613654) (lf 132507057856721) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1477237857751433224) (lf 3211559) (lf 1477237857751433224) (lf 1477237857751433224))) (node (node (lf 99516339658901) (lf 136904298930329) (lf 3416479) (lf 99516339658901)) (node (lf 123708011454621) (lf 13208364209916567371846) (lf 126458065109076) (lf 123708011454621)) (node (lf 12953559197) (lf 16577650871) (lf 12953559197) (lf 12953559197)) (node (lf 15906480269) (lf 3506487) (lf 15906480269) (lf 15906480269))) (node (node (lf 3691175943) (lf 15101305051) (lf 125354526933016) (lf 3691175943)) (node (lf 163831125229612) (lf 8121032805) (lf 163831125229612) (lf 163831125229612)) (node (lf 1441187619047604256) (lf 15839494332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62128917192781) (lf 3260747) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 1677795335) (lf 1531274456545771540) (lf 3490145) (lf 1677795335)) (node (lf 51131384602653) (lf 15101321423) (lf 1835104) (lf 51131384602653)) (node (lf 1482805) (lf 62129856897103) (lf 1482805) (lf 1482805)) (node (lf 6912794631) (lf 3490067) (lf 6912794631) (lf 6912794631))) (node (node (lf 46732801122323) (lf 9076770979996205891734) (lf 3359091) (lf 46732801122323)) (node (lf 6509830161) (lf 6913040483) (lf 123157516910646) (lf 6509830161)) (node (lf 135252682399894) (lf 1666398938913718322) (lf 135252682399894) (lf 135252682399894)) (node (lf 1794255) (lf 3195179) (lf 1794255) (lf 1794255))) (node (node (lf 116558702772373) (lf 8255152219) (lf 117657408552976) (lf 116558702772373)) (node (lf 864779649611399312) (lf 1108016365787996358) (lf 126458199326806) (lf 864779649611399312)) (node (lf 35738356244535) (lf 3080313) (lf 35738356244535) (lf 35738356244535)) (node (lf 6375989319) (lf 3375425) (lf 6375989319) (lf 6375989319))) (node (node (lf 118209782161559) (lf 15101305037) (lf 1277980) (lf 118209782161559)) (node (lf 7315234853) (lf 15638257893) (lf 7315234853) (lf 7315234853)) (node (lf 106115489988768) (lf 15973728446) (lf 106115489988768) (lf 106115489988768)) (node (lf 62128917192721) (lf 3391829) (lf 62128917192721) (lf 62128917192721))))) (node (node (node (node (lf 1409359877) (lf 1728595) (lf 3408215) (lf 1409359877)) (node (lf 1261025489527685128) (lf 1826911) (lf 117658213859356) (lf 1261025489527685128)) (node (lf 1450033) (lf 16712081641) (lf 1450033) (lf 1450033)) (node (lf 5704818693) (lf 3227907) (lf 5704818693) (lf 5704818693))) (node (node (lf 112710479126669) (lf 972894631594852500) (lf 3457381) (lf 112710479126669)) (node (lf 8117414157133615939724) (lf 1585320401457348688) (lf 100067638165556) (lf 8117414157133615939724)) (node (lf 1540277) (lf 16175194319) (lf 1540277) (lf 1540277)) (node (lf 14362984647) (lf 3408153) (lf 14362984647) (lf 14362984647))) (node (node (lf 46732801155093) (lf 119311441764505) (lf 3424633) (lf 46732801155093)) (node (lf 53328528744465) (lf 130307766132933) (lf 117660629778496) (lf 53328528744465)) (node (lf 33539064504349) (lf 16712130775) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241755205) (lf 3244337) (lf 6241755205) (lf 6241755205))) (node (node (lf 3691192343) (lf 51133398294557) (lf 1245208) (lf 3691192343)) (node (lf 56628540137479) (lf 66527500755045) (lf 136354475212896) (lf 56628540137479)) (node (lf 4228341815) (lf 16712122584) (lf 4228341815) (lf 4228341815)) (node (lf 14966972615) (lf 3547567) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 4630814725) (lf 6107619411) (lf 3195229) (lf 4630814725)) (node (lf 720660063086346376) (lf 6510338135) (lf 131951865233436) (lf 720660063086346376)) (node (lf 11216124826914795126800) (lf 1639371844329504812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15302492357) (lf 3326211) (lf 15302492357) (lf 15302492357))) (node (node (lf 1543675923) (lf 1540282755446358086) (lf 3457383) (lf 1543675923)) (node (lf 1318945) (lf 123710025179297) (lf 125356405981236) (lf 1318945)) (node (lf 1396149973036711974) (lf 62129856946257) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1477237857751449668) (lf 3522841) (lf 1477237857751449668) (lf 1477237857751449668))) (node (node (lf 46732801122309) (lf 136904298930389) (lf 3539321) (lf 46732801122309)) (node (lf 106113677893785) (lf 15839568068) (lf 131954281152576) (lf 106113677893785)) (node (lf 11658630518499585654812) (lf 2023607) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14832738501) (lf 3522869) (lf 14832738501) (lf 14832738501))) (node (node (lf 47832447000599) (lf 51132995575837) (lf 116558433779736) (lf 47832447000599)) (node (lf 1900720) (lf 8121032807) (lf 131956831289446) (lf 1900720)) (node (lf 1581121) (lf 1933500) (lf 1581121) (lf 1581121)) (node (lf 6510223439) (lf 3457353) (lf 6510223439) (lf 6510223439)))) (node (node (node (lf 4764917767) (lf 14698602707) (lf 3408225) (lf 4764917767)) (node (lf 1286173) (lf 15101321435) (lf 1572928) (lf 1286173)) (node (lf 3959857203) (lf 15906676941) (lf 3959857203) (lf 3959857203)) (node (lf 6912860231) (lf 3547567) (lf 6912860231) (lf 6912860231))) (node (node (lf 29138736029715) (lf 119311441748167) (lf 3457393) (lf 29138736029715)) (node (lf 4362346521) (lf 1013431976714698912) (lf 105565330604086) (lf 4362346521)) (node (lf 16510337207) (lf 1085498367650955440) (lf 16510337207) (lf 16510337207)) (node (lf 181425459019852) (lf 3227943) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 117108525703317) (lf 1008925627905638552) (lf 3383707) (lf 117108525703317)) (node (lf 123705863905425) (lf 13208364209916567371814) (lf 131955623329876) (lf 123705863905425)) (node (lf 12685058205) (lf 2039929) (lf 12685058205) (lf 12685058205)) (node (lf 1695823) (lf 3522871) (lf 1695823) (lf 1695823))) (node (node (lf 5838659591) (lf 14832853205) (lf 126454038577176) (lf 5838659591)) (node (lf 3288703013) (lf 8121098345) (lf 3288703013) (lf 3288703013)) (node (lf 1441187618913386528) (lf 16510730462) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7584096337) (lf 3293515) (lf 7584096337) (lf 7584096337)))) (node (node (node (lf 1677795333) (lf 1531270608053633044) (lf 3514795) (lf 1677795333)) (node (lf 88521223397525) (lf 14967070935) (lf 1867876) (lf 88521223397525)) (node (lf 1387141674136125476) (lf 62129856897071) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 56630687948871) (lf 3178773) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 29139004497941) (lf 9076798002144061472918) (lf 3391859) (lf 29139004497941)) (node (lf 6510092321) (lf 1876069) (lf 125356540198966) (lf 6510092321)) (node (lf 4228358203) (lf 2023635) (lf 4228358203) (lf 4228358203)) (node (lf 14631420108) (lf 3244331) (lf 14631420108) (lf 14631420108))) (node (node (lf 1237015) (lf 999920078253867162) (lf 126453501706256) (lf 1237015)) (node (lf 55528894341157) (lf 135255904026855) (lf 136353804124246) (lf 55528894341157)) (node (lf 4362592315) (lf 25233924200) (lf 4362592315) (lf 4362592315)) (node (lf 7449862223) (lf 3440961) (lf 7449862223) (lf 7449862223))) (node (node (lf 14362542231) (lf 15101304989) (lf 98966515908636) (lf 14362542231)) (node (lf 3288719399) (lf 16175145191) (lf 3288719399) (lf 3288719399)) (node (lf 1613893) (lf 135255903944894) (lf 1613893) (lf 1613893)) (node (lf 132506252353743) (lf 3473749) (lf 132506252353743) (lf 132506252353743))))) (node (node (node (node (lf 2483101701) (lf 5839167571) (lf 3473751) (lf 2483101701)) (node (lf 1261025489527668744) (lf 53332690034775) (lf 123155772080156) (lf 1261025489527668744)) (node (lf 62126769446959) (lf 1941613) (lf 62126769446959) (lf 62126769446959)) (node (lf 55531042021381) (lf 3252619) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1687695) (lf 990909030104334484) (lf 3506533) (lf 1687695)) (node (lf 8117414157133615890572) (lf 1585320401457348640) (lf 105565196386356) (lf 8117414157133615890572)) (node (lf 12617949332) (lf 16040911055) (lf 12617949332) (lf 12617949332)) (node (lf 15436726471) (lf 3424537) (lf 15436726471) (lf 15436726471))) (node (node (lf 29139004465157) (lf 136904298930391) (lf 3449251) (lf 29139004465157)) (node (lf 53330676293657) (lf 129757943210180) (lf 123158187999296) (lf 53330676293657)) (node (lf 35738221977645) (lf 16712130743) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315628109) (lf 3375413) (lf 7315628109) (lf 7315628109))) (node (node (lf 5838675991) (lf 53332555767885) (lf 98966247473176) (lf 5838675991)) (node (lf 1324087980348203014) (lf 7047274597) (lf 126459138850916) (lf 1324087980348203014)) (node (lf 4228309039) (lf 16712007896) (lf 4228309039) (lf 4228309039)) (node (lf 16040714439) (lf 3227975) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 2617319431) (lf 5839151123) (lf 3277149) (lf 2617319431)) (node (lf 7969714099905612644488) (lf 6376087639) (lf 136349911810076) (lf 7969714099905612644488)) (node (lf 12953460881) (lf 1639370194458083372) (lf 12953460881) (lf 12953460881)) (node (lf 15302557893) (lf 3350935) (lf 15302557893) (lf 15302557893))) (node (node (lf 82814444134824463330082835) (lf 1540282755446358038) (lf 3309933) (lf 82814444134824463330082835)) (node (lf 2214830105) (lf 1013431976714764496) (lf 126455917625396) (lf 2214830105)) (node (lf 1396149973036711958) (lf 13577312605488510992464) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1477237857080344584) (lf 3178789) (lf 1477237857080344584) (lf 1477237857080344584))) (node (node (lf 83417800140907063963435012) (lf 123709622493337) (lf 3219847) (lf 83417800140907063963435012)) (node (lf 123705863938201) (lf 1892455) (lf 117661971955796) (lf 123705863938201)) (node (lf 106115557138589) (lf 16577781975) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906480325) (lf 3359031) (lf 15906480325) (lf 15906480325))) (node (node (lf 3691175955) (lf 12839366271999406604316) (lf 117657945423896) (lf 3691175955)) (node (lf 15570698376) (lf 66528037642341) (lf 136355548954736) (lf 15570698376)) (node (lf 1441187619047702576) (lf 1802428) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 62128917192783) (lf 3490121) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 4765048839) (lf 1744981) (lf 3440993) (lf 4765048839)) (node (lf 51131384569883) (lf 123710025162959) (lf 1736788) (lf 51131384569883)) (node (lf 3959873587) (lf 131957302001868) (lf 3959873587) (lf 3959873587)) (node (lf 6912925767) (lf 3383707) (lf 6912925767) (lf 6912925767))) (node (node (lf 46730922074131) (lf 8191327264458147414166) (lf 3482023) (lf 46730922074131)) (node (lf 6509830169) (lf 1013431976446263456) (lf 116560447045686) (lf 6509830169)) (node (lf 135252682399894) (lf 811091) (lf 135252682399894) (lf 135252682399894)) (node (lf 1695949) (lf 3309863) (lf 1695949) (lf 1695949))) (node (node (lf 117110136316053) (lf 1117015867454570648) (lf 1179664) (lf 117110136316053)) (node (lf 123708011454617) (lf 13208337187768711561254) (lf 136353669906516) (lf 123708011454617)) (node (lf 105565801316508) (lf 25233924200) (lf 105565801316508) (lf 105565801316508)) (node (lf 5436465223) (lf 3277117) (lf 5436465223) (lf 5436465223))) (node (node (lf 5838921751) (lf 15101305045) (lf 131951596797976) (lf 5838921751)) (node (lf 7315267629) (lf 132506789404901) (lf 7315267629) (lf 7315267629)) (node (lf 106115624304816) (lf 16510730430) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510223377) (lf 3342667) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 1677860873) (lf 1531274456545656852) (lf 3539297) (lf 1677860873)) (node (lf 103914654638235) (lf 14967038159) (lf 1884262) (lf 103914654638235)) (node (lf 1387141674136125460) (lf 1648378493358686254) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 56630687883271) (lf 3277077) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 46731190542357) (lf 9076798001593970114710) (lf 3252619) (lf 46731190542357)) (node (lf 35736342732825) (lf 55531981545509) (lf 126456051843126) (lf 35736342732825)) (node (lf 4094124083) (lf 2015442) (lf 4094124083) (lf 4094124083)) (node (lf 1679437) (lf 3260715) (lf 1679437) (lf 1679437))) (node (node (lf 1677910035) (lf 1810525) (lf 131951059927056) (lf 1677910035)) (node (lf 55528894275589) (lf 135255501365446) (lf 125359358771296) (lf 55528894275589)) (node (lf 35738356211759) (lf 25233924200) (lf 35738356211759) (lf 35738356211759)) (node (lf 14027448519) (lf 3473729) (lf 14027448519) (lf 14027448519))) (node (node (lf 1253401) (lf 14832804045) (lf 100066027552796) (lf 1253401)) (node (lf 4228259887) (lf 16712016103) (lf 4228259887) (lf 4228259887)) (node (lf 5704884293) (lf 3162371) (lf 5704884293) (lf 5704884293)) (node (lf 132506252353741) (lf 3490133) (lf 132506252353741) (lf 132506252353741))))) (node (node (node (node (lf 2483200005) (lf 6107603027) (lf 3490135) (lf 2483200005)) (node (lf 88520954929301) (lf 6510338139) (lf 125354795368476) (lf 88520954929301)) (node (lf 62126769446957) (lf 62129722662989) (lf 62126769446957) (lf 62126769446957)) (node (lf 125908377247941) (lf 3260675) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1187857) (lf 990910679573102740) (lf 3359079) (lf 1187857)) (node (lf 6375612439) (lf 1585320401457250336) (lf 117659824472116) (lf 6375612439)) (node (lf 1482900) (lf 131957436235982) (lf 1482900) (lf 1482900)) (node (lf 4765294601) (lf 3473689) (lf 4765294601) (lf 4765294601))) (node (node (lf 46731190509573) (lf 123709622509721) (lf 3473785) (lf 46731190509573)) (node (lf 53330676293649) (lf 15839592677) (lf 125357211287616) (lf 53330676293649)) (node (lf 35738221977629) (lf 2023655) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832771277) (lf 3391797) (lf 14832771277) (lf 14832771277))) (node (node (lf 30238247673863) (lf 53332555767837) (lf 100065759117336) (lf 30238247673863)) (node (lf 1324114368627269638) (lf 66528037642343) (lf 131956697071716) (lf 1324114368627269638)) (node (lf 12953575607) (lf 207815952777274) (lf 12953575607) (lf 12953575607)) (node (lf 16040845519) (lf 3375433) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 4764803079) (lf 14430150867) (lf 3318163) (lf 4764803079)) (node (lf 1278107) (lf 6376054863) (lf 1474612) (lf 1278107)) (node (lf 16174817457) (lf 16175177957) (lf 16174817457) (lf 16174817457)) (node (lf 1630279) (lf 3416479) (lf 1630279) (lf 1630279))) (node (node (lf 1220629) (lf 1540278906820018198) (lf 3285391) (lf 1220629)) (node (lf 4362346525) (lf 8302034753247350751392) (lf 131953475846196) (lf 4362346525)) (node (lf 1396146124410372118) (lf 13577312605488242360368) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1477237857751449608) (lf 3227941) (lf 1477237857751449608) (lf 1477237857751449608))) (node (node (lf 83418980840616371454885892) (lf 136903762026649) (lf 3342715) (lf 83418980840616371454885892)) (node (lf 123705863938193) (lf 56631493189671) (lf 125358553464916) (lf 123705863938193)) (node (lf 12953559221) (lf 16577781943) (lf 12953559221) (lf 12953559221)) (node (lf 15906611405) (lf 3408183) (lf 15906611405) (lf 15906611405))) (node (node (lf 47832446984211) (lf 12839352759550854397980) (lf 123155503644696) (lf 47832446984211)) (node (lf 1900680) (lf 7584161893) (lf 1900680) (lf 1900680)) (node (lf 1441187619047702560) (lf 15839494332) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510223437) (lf 3244363) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 1122313) (lf 1531274456545771588) (lf 3473761) (lf 1122313)) (node (lf 51129505521685) (lf 15101321431) (lf 1753174) (lf 51129505521685)) (node (lf 3691405331) (lf 1957999) (lf 3691405331) (lf 3691405331)) (node (lf 5839052807) (lf 3211529) (lf 5839052807) (lf 5839052807))) (node (node (lf 46731190509587) (lf 9076798002144061571222) (lf 3539313) (lf 46731190509587)) (node (lf 4362346513) (lf 1013430876934635680) (lf 117659958689846) (lf 4362346513)) (node (lf 16510279830) (lf 679987) (lf 16510279830) (lf 16510279830)) (node (lf 1794253) (lf 3326247) (lf 1794253) (lf 1794253))) (node (node (lf 98966516727957) (lf 6376104027) (lf 116557896908816) (lf 98966516727957)) (node (lf 123708011454609) (lf 13208364209916567142438) (lf 125358687682646) (lf 123708011454609)) (node (lf 1564735) (lf 25233924200) (lf 1564735) (lf 1564735)) (node (lf 6376005711) (lf 3350935) (lf 6376005711) (lf 6376005711))) (node (node (lf 47832446984199) (lf 123709890928797) (lf 136349643374616) (lf 47832446984199)) (node (lf 4094009381) (lf 136904835916005) (lf 4094009381) (lf 4094009381)) (node (lf 106115624206496) (lf 16510599358) (lf 106115624206496) (lf 106115624206496)) (node (lf 7583965201) (lf 3375445) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 9739988966106397196292) (lf 990910679573217476) (lf 3375461) (lf 9739988966106397196292)) (node (lf 103914654638229) (lf 1843297) (lf 1966192) (lf 103914654638229)) (node (lf 1387137825643986964) (lf 16175194343) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12027736550504854511622) (lf 3326229) (lf 12027736550504854511622) (lf 12027736550504854511622))) (node (node (lf 29138736029701) (lf 123709622509781) (lf 3375481) (lf 29138736029701)) (node (lf 53328528777241) (lf 13134568226422340206660) (lf 131953610063926) (lf 53328528777241)) (node (lf 1548349) (lf 2040055) (lf 1548349) (lf 1548349)) (node (lf 6241787981) (lf 3309867) (lf 6241787981) (lf 6241787981))) (node (node (lf 30238247673875) (lf 53332555817045) (lf 136349106503696) (lf 30238247673875)) (node (lf 1315106069726666756) (lf 135255904018630) (lf 126458870415456) (lf 1315106069726666756)) (node (lf 4362592311) (lf 136905708339416) (lf 4362592311) (lf 4362592311)) (node (lf 14966989007) (lf 3506497) (lf 14966989007) (lf 14966989007))) (node (node (lf 1261025489527685140) (lf 14832803997) (lf 105563585773596) (lf 1261025489527685140)) (node (lf 4228243495) (lf 16175145189) (lf 4228243495) (lf 4228243495)) (node (lf 6778626117) (lf 3187075) (lf 6778626117) (lf 6778626117)) (node (lf 132506252353681) (lf 3539285) (lf 132506252353681) (lf 132506252353681))))))
set_option maxRecDepth 65536 in
private def p1865253 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13be057815f02dd 0x8b2278c1950455 0x114421044f3840a 0x444021811c8843) (w 0x5360a6812489eb 0xf9c27bc4530801 0xf3622983cc89f3 0x44403f812d0742)) (q (w 0x1fa27ec04309f7 0xd2c0b444ff80d6 0xdca280c37306f2 0xc3c0c545038676) (w 0x14161088369043e 0x28204dc09b011d 0x13dc1d040a18122 0x142619b822c8a0f))) (q (q (w 0x1d4285c1110259 0x81403a822e8a1b 0x8d419d823a8a1f 0x51c01d811c846b) (w 0xae4168423b866e 0x144e02a82208a23 0x1456200845307ed 0x10e61ca84390671)) (q (w 0x131c28bc30f06d1 0x53c1b645198996 0x147622984108a37 0x101228fc2e7065d) (w 0xf12215c42b086a 0x11441fc4521879a 0xb1618782c48a47 0xe461c8844306b1)))) (q (q (q (w 0xaa228ec51d0801 0x14961fc838f0826 0xd6220cc41b0831 0xfe41c7c38f0882) (w 0xf6a1fcc2050436 0x149e0b883918722 0xf1a294c3cd07b1 0xe3e088811f071e)) (q (w 0xfca295c111023d 0x3c40d983bf081e 0x14be1a183628a5b 0x5d2298c34506c5) (w 0x4fc1b64175821e 0x3c41c683c08a67 0xf1c22884408783 0x14de10782208a6b))) (q (q (w 0xdb209ac34b0269 0x9fc110453982a6 0x14f622883c68a77 0x14fe140831106e1) (w 0x108e211843507f5 0x4922a0c2c10436 0x149410e412582a6 0xff620d83fc8a87)) (q (w 0x110a2a2c33f06c1 0x151e1ed8443888a 0x148c220454986ae 0x109e22984268a97) (w 0x86a2a6c34b026d 0xefc078454f866e 0x154619f8362877f 0x14e22a9c27506d9))))) (q (q (q (q (w 0xd4409b455584f6 0x5440bc45578922 0x14a40b741798196 0x5b60af816c8a53) (w 0xeec2acc43d0705 0x15641f7455b8002 0x46a2acc1b30002 0xd041b0455d8222)) (q (w 0x158618982c68abf 0xe2a2b1c1110255 0x106c203438b871a 0x862203c3d1071b) (w 0x8aa2b2c2670092 0x7cc1544567840a 0xfb620d83ec8ad3 0xa9a1d5c3930755))) (q (q (w 0x60410b41f983f2 0x11ee01e847a8ad7 0xe0e1c283830001 0x12aa1c2c2130679) (w 0xe4c1e9456d8302 0xe4e1c983ca87a7 0x3c21e5c55b01e1 0xfbc0d943bb8776)) (q (w 0x10ce21a843287df 0x156e0c082ef0355 0xf1e1e384510745 0xe9c1f5c43507d5) (w 0x10d6021847a874f 0xe8a1d3c3a70109 0xdf4000447b8a46 0x141c117437d86fe)))) (q (q (q (w 0xdfe102806b09fe 0x1fa283c2670549 0x8ba2b7c21908f6 0x8641fb83950802) (w 0xe9622283a4872b 0xa9a222c15f0261 0x147415345718516 0x22a28ec1f30462)) (q (w 0x57c2b1408b80b6 0x8de10782368ae7 0xaba290c5210239 0x114c20f41dd83ba) (w 0x8bc19a82d0855f 0x916122852e88a7 0xb72297c24b06c5 0xdda2bac34105ee))) (q (q (w 0xd440b38577852e 0x13cc28a82188af3 0x15f619a82d48af7 0xe5227cc4f90359) (w 0xafa1cac205032a 0x1e42ab44238846 0x15fe12e836c8aaf 0x8c42c0c4f7087d)) (q (w 0x16160ca858386aa 0x8141aa85810459 0xd2c0b381328b0f 0xd542a582188b13) (w 0xb0415784008a97 0xae40ca8181045e 0x10062c08354855f 0xb7a2c5c1f70361)))))) (q (q (q (q (q (w 0xe2c000458d869a 0x163e1a382da8717 0xd522c8c1fb0665 0xf8c1f045938882) (w 0x65415c82d487c3 0x155e094855687c7 0x15ea2cac2750441 0x1d425e457b840a)) (q (w 0x16661a283608b2f 0xf8a0a6c0510299 0x1d422243e385ca 0xe261c48000888b) (w 0x21c0c3810001 0xe640164001870e 0xe1e1dc80f0805b 0x6ca078c3bd01e1))) (q (q (w 0xfcc0d9439987e2 0x6ce1fa81b28773 0xd9a19cc43b0671 0x114419c4367889e) (w 0xea620d83a88673 0x102a016c41b0059 0x11341c043bd889a 0xe1e22683868703)) (q (w 0xeca1d7c43d075d 0x10f41f243b3887a 0x6217800087cb 0xe62078c42f01e1) (w 0x103c1c44399885e 0xee620783b88713 0xe7a1dbc3d7076d 0x6dc282439f87ae)))) (q (q (q (w 0xabe17282ae87af 0x4b20b9c54902e5 0xb721f8c15f00ea 0x73418a43f3869e) (w 0x472113c369044e 0x4441fac3570a6a 0x103e2a3816e8817 0xd5a20dc14702e5)) (q (w 0x654256440f881e 0x10ee0b48376885f 0x12bc25f811107e1 0x11362a484ee887b) (w 0x13aa227c2f1099d 0xda2176c2e305da 0x14842864451862a 0x13ba282c15f0222))) (q (q (w 0xc7c1ba44ef828e 0xc7c16d4521868e 0x15260bd82248a8f 0x15622cdc0c50ad1) (w 0x150a2cec209040e 0x6c22cfc267007a 0x11ec10e43a7874e 0x168602f838288f7)) (q (w 0xdca143c2870549 0xc322d1c3170506 0x4b2186c3b9085a 0x17e02f8117822e) (w 0xdda2d2c25f042d 0x97c14345a78692 0xd402e807e850f 0x16a619b812c80bb))))) (q (q (q (q (w 0xe72078c0f107a9 0x19c2d040018002 0xf56031812c873b 0x4c22d0c34906f5) (w 0x13a07dc0fd01f6 0x4c16a40018002 0xeac22540118022 0x13e1ad80830027)) (q (w 0x48a2d5c2b9057d 0xc4137414f829e 0xe641c1840d006a 0x71415f45ad87de) (w 0x4e009835c8b5f 0x5ba2d8c2b90021 0x16d60ab85b3827e 0x11222dbc30506d1))) (q (q (w 0xc8c1b945b987da 0x16f618f83728b77 0x16922dfc5230435 0x9041104207840e) (w 0xc9c1b945a5841e 0xc4413e83688b83 0x18c0af812c8b87 0x3b600b80ec8b8b)) (q (w 0x4ae0ae80e10255 0xd5217dc2fb0a8d 0xb6a20ac4150886 0x9241b14443867e) (w 0x11222a3c3430493 0x8142a545c78832 0x14c612885308b93 0x15422c9c4210b25)))) (q (q (q (w 0x105415345cb84a2 0x173e17983548b9b 0x173617981f30b99 0x6922e8c4f709e5) (w 0x64c16845d383c6 0x105428345d58632 0x105620a82a88a0f 0x15c22bec57d09e1)) (q (w 0x9fc1b645718176 0xcfc1bb45d782a2 0x15060c085408bb3 0x114e27b842708a5) (w 0x86a2e8c5d10741 0x60410e44238846 0x1776035822e8bb7 0x10fa2c0c58106b1))) (q (q (w 0x4b41ac85df879a 0x44408e45e18222 0x99c23d807e8bc7 0x1fa23dc03d017e) (w 0xec03f45e58756 0x7e605c81f88bcf 0x8ba289c24d0a25 0xd1c2de45818b02)) (q (w 0x77614a81dc8b7b 0xd622f4c0490239 0x5441b645eb8892 0x16e62dc835c8bdb) (w 0xdba200c4010bb9 0xc441b4436f84fe 0xdb22f8c25d0bdf 0x73c1b545f384f6))))))) (q (q (q (q (q (q (w 0xd041af41cf86da 0x62416445f585ee 0xcfc2e045618ac2 0x17e6029853a8bef) (w 0x17b22fdc20f0486 0x2741b645fd84f6 0x17fe06a82b0813b 0x17aa19cc1110671)) (q (w 0x2cc0b745eb8752 0x18c2f2460182be 0x96a2f2c35b0896 0x7841bc46038522) (w 0x7241b4460583be 0x4240fb832e8c0f 0x182e18183608c13 0xa0c153460d8686))) (q (q (w 0x184614582a48c1f 0x14de02a82430a6d 0x15ac15f825d0b6d 0xd8a309c5230842) (w 0x16dc15f424f849e 0x9d410f45b78842 0x185e13a83688c2b 0x8da30cc055024d)) (q (w 0xa5c1b9423786a2 0x16ee14c85ba8c37 0x160230ec509025d 0xd1c16c4581840a) (w 0x71412b81b285b3 0x11fc29c84a48c3f 0x392252c03d0086 0x40616882d50202)))) (q (q (q (w 0xe2a16ac2e90ba9 0x180a2eac0390096 0x13aa301c2710426 0x179a310c2eb05e6) (w 0x2e415345e7815a 0xbe41f940b983ea 0x4bc00a822e8c47 0x112c21f83d309ee)) (q (w 0xe34279462580ee 0x4c03f438d87a2 0xabe10282ae89e7 0x1fa313c1810581) (w 0xa0c11645eb8bd6 0x18ae18a836a8c53 0x68a316c2e10a89 0x18be16d81e583ca))) (q (q (w 0x2d430843f387e6 0x18c60c786228c23 0xada319c1d10629 0x3542ff81df83be) (w 0x154e09f85528c6b 0xa9a31bc1bf04dd 0xb8c2d8463983d2 0xbee1a382fa8b63)) (q (w 0x1702139c27307ad 0x2fc2cf43d78692 0x97c13281b2817f 0x29631980a484bf) (w 0xdc208fc0dd023d 0x13dc30e4371839a 0x184117459f879a 0x16622e0c195041a))))) (q (q (q (q (w 0x174403f461d8606 0x18ce18080ea8ba3 0xb4231dc06b0729 0x1522168c2b9032a) (w 0x13dc11581ab0406 0x152622483ed087e 0x4b231ec06b0101 0x18c31fc35b0bbe)) (q (w 0x190e0ca822e8c83 0xcd40bf8307057d 0xd24109823c8c8b 0xdf41cd804c8427) (w 0xbcc17884e6847b 0x77e0ef82b08737 0x1ac03780770479 0xcbc07a830c8c8f))) (q (q (w 0xa3411640f5865a 0x2cc041430d80ca 0x6fc152464980ca 0xed4073464b854e) (w 0xe64206464d8712 0x392328c6370c9f 0xac0088389076a 0x194e17c82da81cb)) (q (w 0xdca32ac02101d1 0x7cc1974657867e 0x150615c8540865f 0xdc232cc5d708c1) (w 0xec24041cb8396 0x91c15b43718086 0x1e411b465b81aa 0x2cc03285d0846f)))) (q (q (q (w 0xa2414283ee8ba3 0xa260a385e8850b 0x4da2f4c17d0ab1 0x1ac096465d869e) (w 0xd3c329465f8222 0x19861e9850c8ca7 0xb6a331c3570896 0x1d42c342f585ea)) (q (w 0x18fe088863e8ccb 0x1772333c3a90bcd 0x8b2334c12f066e 0x9ac1f7466b80de) (w 0x19b61c1823d04c6 0x1772337c34706e5 0x112c1e9806b0b52 0x17322d4c43f09ee))) (q (q (w 0xd2430d46718176 0x174602185d08c37 0x5c22bec1950af9 0x109c2be4673818a) (w 0x14a432f457d89ee 0x19d627b86428a53 0x19de08083890769 0xc1e18483070a59)) (q (w 0xaa2184c5b9035d 0x5fe0f7817f0b5e 0xfe21cec39d00fd 0x71419643f982f6) (w 0x3c00686688b5f 0x541c545b980d6 0xe1e1c383b08cd3 0x75e0eb81d90355)))))) (q (q (q (q (q (w 0xfc21c3c38701cd 0x13dc14580750a12 0x112c21f83d30cf3 0x8b233ec35d0cf7) (w 0x194279467f8516 0x103413646818166 0x69c040426d8732 0x69e102821b045e)) (q (w 0x148c22583ab00ca 0xd6c21f84f70882 0x3c6078814a8733 0x1194237855508c1) (w 0x49602881248297 0x10360c181910ab1 0x11be25c855508f9 0x1032341c1670925))) (q (q (w 0x1752206c17d032e 0x10340d9822f00e6 0xa3401c820502fa 0x1cc1174685851e) (w 0xb6037802c80e7 0xbd61a3831f05e9 0x45a039c19700e5 0xc0d8411780de)) (q (w 0x127c17a849c8d0f 0xac02646898936 0x240d9839f0c86 0xe7e0ae83be809b) (w 0xac2345c5890921 0x49c2a680870112 0x1a3e291856a8d1b 0x1754312c1110c49)))) (q (q (q (w 0x145628a86428bab 0x12424c85fd08f1 0xa2c0a7854b091e 0x19d4264454b840a) (w 0xd6c03a8347087e 0xdda21dc4b30876 0x10ec33ac34b0d06 0x10ee2a58283040a)) (q (w 0x152e251804308cd 0x4022eac2050ba9 0x3c11740118022 0xd403286490716) (w 0x19a41174035840a 0x57c03a8445022e 0xa3c14681018366 0x1a0e17c82c88cd3))) (q (q (w 0xefa348c2cf01cd 0x6ca1dfc141028a 0x18c42564035806a 0xdc015804d045e) (w 0x8141f780730706 0xb12015c4ab0012 0xbc093403785fe 0x11042918219009b)) (q (w 0x8ba162c20506b6 0x4fc2264197832e 0x118402484648c63 0x1a142514435886a) (w 0x86410b843f09ee 0xb141ad84410a46 0x5f43344693840a 0x10fc27b844b07a6))))) (q (q (q (q (w 0x148c10c82170012 0x81421d835b0882 0xc5c1bc40098d26 0x65e03b819686f3) (w 0x1724247804308c5 0xaec0be802a8877 0x1f4147828d0ada 0x172416280090876)) (q (w 0x148c10b843f09ee 0x2610283550882 0xd5421f84f70d09 0x110429182170012) (w 0x2610283550b92 0xd2015c2050801 0x10fc02083ab09ee 0x95c1ad86810896))) (q (q (w 0xe2a01ac28f0012 0x20c02e80410b72 0x69a02ec07509fe 0x4c400a83830082) (w 0x13dc02e80a9022e 0x10fc1e983ab0a46 0xac1ad844b0882 0x2b4279402b80ea)) (q (w 0x12cc13580348083 0x97428d846708de 0x4fc20740358012 0xdb4059815f00bb) (w 0x1104291821b094a 0x52c13681c306b6 0x146c1458257040a 0x52e147800904ba)))) (q (q (q (w 0xac234863106d9 0x52c13583ef0366 0x97428d828f006a 0xae145800904ae) (w 0x8bc023840d0435 0x148c27b8669022e 0x112c220843f07a6 0x11fa01ac15f06b6)) (q (w 0x8f2023c5390a36 0x86c11780150d0e 0x13dc1f68445022e 0x10fc22483d30a46) (w 0x57c1ad844b0882 0x9b40df81c3008e 0x1d403e825d040a 0xd428d8492808f))) (q (q (w 0x124403a804704d6 0x974102802b051e 0xae145800904ae 0x4da01ac28b0931) (w 0x8a41a5804780f6 0xa0c01580350d1a 0xae247800904ba 0x179a08bc15b0a59)) (q (w 0x584296414b80ca 0x5cc207811301e6 0x112c1c982890242 0x2bc0a3804906aa) (w 0xac02183988227 0x194020412188c6 0x56e31184c88083 0x58614186750921)))))))) (q (q (q (q (q (q (q (w 0x8020b9c0cd08f1 0xacc0f0849d05f6 0xe5c00f802706e6 0x6ac0d88381032a) (w 0x86c025803900e6 0x9b40de81bf0386 0x814248834b051e 0xa7c12b825d0506)) (q (w 0x13dc220852300fa 0xd6c22483ed087e 0xac01a812102e6 0xa3c089401f8012) (w 0x95c00f826b02c2 0x10e200fc02b0012 0xe041b383b10d22 0x86c02580390baa))) (q (q (w 0x8bc0b281630386 0x1d4286826d025e 0xa7c0048257051e 0x4441028625006a) (w 0x1104291844b07a6 0x7c1ad843f09ee 0xaf406f40278056 0xdf41b383ad0872)) (q (w 0x2540a4802d0716 0x47410d800b0286 0x148c01380490a56 0x110421f84490726) (w 0xd6c31281110896 0x95c102802b003e 0x8404640098012 0x7e2a684908017)))) (q (q (q (w 0x1994004858700b6 0x9742b540098012 0xae0c185e8804f 0x1272016c1fb0565) (w 0x49c24740358cba 0xbf431782dc80e7 0x14442158642811b 0x151204ac4ad085e)) (q (w 0x94c2a841138602 0x50e0e1826c8243 0x1ea0b0c0090941 0xd1409281370452) (w 0x2242a8417382c2 0x58410a807300b2 0x5841a2813702e6 0x4de18085988113))) (q (q (w 0x157a044c089091d 0x7cc292417385fa 0x14542b541b38ad6 0xbfc16341bd840a) (w 0x54c09141bf861e 0x85e181836482a7 0xb0432180070c8d 0x148c21084f70436)) (q (w 0x6540d583e907ce 0xd8a117c2050572 0x3040d9423d84a2 0x13ac24484c904ce) (w 0x168c2b340c189be 0x3040ca81b385a2 0x86c1fb84f7084e 0x30601782050302))))) (q (q (q (q (w 0x53c06082fd06c1 0x172c19f81250c16 0x19b2060c49b024e 0x6b42b581d70006) (w 0x13dc1f683fd0ace 0x1bc03b841f084a 0x6542a082af0582 0x1de0c082050572)) (q (w 0x582092c1cf0c55 0xc042b040c18182 0x58410a80c104a7 0x9ae0b9849c8183) (w 0x9b61c4842d0615 0x1bc00281c10656 0x190c16881ad0356 0x13dc21383eb032e))) (q (q (w 0x108c1fb83fb01f2 0x81403b804d0436 0x9ac0ca82b90302 0x9742db400582c2) (w 0x1ac2ee81bd0806 0x9ac15c8195000a 0x12440c08161040a 0x13dc08040058112)) (q (w 0xe840cd8263079a 0x2f427f837f0ade 0x121a037c06b040a 0x121a01ec03d0aaa) (w 0x146c2aa84c700de 0x86c12e81c30306 0x190c20185230c76 0x814035817309ca)))) (q (q (q (w 0x12ec2388121007a 0x2241148215000a 0x85412980c102c2 0x384169400582c2) (w 0x13e4321403d8636 0x12ba037c4ad085e 0x5c19580ef0606 0x25403781ab057e)) (q (w 0x814255856d0572 0x10bc25680090962 0x101421083eb0226 0x119403585dd0806) (w 0x8140b9842f0b96 0x1425880890946 0x99c347406f8012 0x7cc2ad822f07d2))) (q (q (w 0x5cc25784ad085e 0x8142b6833f0c16 0x2425880890946 0x14255806f0952) (w 0x1400484b10226 0xd1411e84e0800b 0x94410b406f8c3a 0x53c2494077897e)) (q (w 0x256192866e8113 0x202060c33f0c15 0x63c11540818032 0xea41fe81a681c3) (w 0x13d41e283c909ee 0x198207cc04300d6 0x15ec2b783ff0152 0x19402182050432)))))) (q (q (q (q (q (w 0x143c20383f08203 0x2cc0af84fc834f 0xc041b041ad80d6 0xc0c17e84ea837b) (w 0x85e1d982848387 0x1562046c3410119 0xfc20cdc19d0336 0x5c20cec28b071a)) (q (w 0x672063c0c70212 0x5641cf417180ea 0x69e0ca81a6833b 0x16fa078c0f701e1) (w 0x1fc2b783a30286 0x13dc20885708457 0x1dc233422f89e2 0x1bc23a40778972))) (q (q (w 0x14c426f406f8c3a 0x11ca11ec173097a 0x12f211ec23d02e6 0x50a128c1c30b32) (w 0x148c03f821b017a 0xe5420484030756 0x139a05ec2050c86 0x1da0a1c61d026e)) (q (w 0x184c201406f80de 0xae40c082050c86 0x144418d80e480ef 0x1dc309842907c6) (w 0x65410281810572 0x4dc24d42538096 0x152c2e584b884c7 0x46411e825304c6)))) (q (q (q (w 0xcac28842af80de 0x184c1f484290ab6 0xaf60c082b90846 0x4dc26e85cb08e1) (w 0x12e42e58466857f 0x1bc15782bd057e 0x1be102823d032a 0x9442cc85bd097d)) (q (w 0x179c11541c38386 0x81403280b3051a 0x74c1ff83ab0086 0x13940c085f70436) (w 0xca4248813702e6 0xa0c02182050386 0x10a41da8010826f 0x184c03080690712))) (q (q (w 0x60415c807701ba 0x65402182050a82 0xa3414780bc80c3 0x1bc09b804300ca) (w 0x1bc2e8800502c2 0x13c2034c161000a 0xae430984030516 0x8ba05ec2050302)) (q (w 0x2f40a181f30516 0xaf205ec26b040a 0x6f425f84bb04a6 0x81405e833f0c16) (w 0x14034826b032a 0x5cc26f406982c2 0x4de23180bd8b96 0x184c20184290365))))) (q (q (q (q (w 0xcfc10282b90302 0x6f426e4143832a 0x4da0d9c33f0b96 0x5840b88111034e) (w 0x6b400280690222 0x184a034c00500d2 0x85a09bc2b90302 0x6ac278801103de)) (q (w 0x4dc1f484030852 0x81415c80770302 0xc0424e849b032a 0x1403781730a8a) (w 0x4de0df849e80df 0x126c03bc07500ed 0x13aa0b8c06f0226 0x434087845b03f2))) (q (q (w 0x10442b2848902f2 0x8b420184f70a46 0x5c426485970516 0x4a40b98005040a) (w 0x8a410a812100de 0x50c2384121853e 0x50e0b984730226 0x50c05e80770365)) (q (w 0x402037c06f0242 0x1bc07c813f0afe 0x98c2484077800a 0x1bc03b826b00c2) (w 0x79c1bb4005800a 0xb841b0406186ea 0x584002c33f000a 0x1600284a080df)))) (q (q (q (w 0x1de17982f10d11 0x1ba05ec10f01d5 0x22037c00500ee 0x1bc002807785d6) (w 0x139c17384e4800b 0xbc4175868880df 0xc9c1ba40eb85e6 0x4060e4845081f3)) (q (w 0xda207cc06101f1 0x14c24a41018202 0x50e14d82128243 0x19120b0c243046d) (w 0x82c186417185de 0x10601d8040834f 0x7341b282c30315 0xda4125833b043e))) (q (q (w 0x1a20d6c52f04ea 0x1284002854505c2 0xbdc192844280d3 0xa0c07082d88367) (w 0xb84102831f0b7a 0xd6421f84f70012 0xbac24e40e180d2 0x38403480090387)) (q (w 0x72633d835881c3 0x73624d82e30939 0x126a0f3c31f0b1d 0xbb403741f985e2) (w 0x1a41cd800880df 0x16c01a420581c2 0x188c0c782cd0b02 0x24310820500d2))))))) (q (q (q (q (q (q (w 0x12fa01ac06901c2 0x38421e421385e6 0xd41ac844b07a6 0x241798069000a) (w 0xfe4341400580d2 0x24310820500d2 0x1402680e100d2 0x4e0098084800b)) (q (w 0xd618981870595 0x1732026c34f07e5 0xd3c0234069816a 0xe1a023c4910452) (w 0x4ec07f801901ee 0x4b4097863d0bc6 0x112c1e983ab0726 0x1ac088838f06b2))) (q (q (w 0x11e02382cd091e 0x11e02381730941 0x2160af80b30a51 0x3d2023c04708c5) (w 0x40415940e18b5e 0x9fc11340f784ea 0x816062840e830f 0x121413a815506d9)) (q (w 0x11440e880a0842b 0x9fc07b86170526 0x55c02e40a185f2 0xaac22f83770be6) (w 0xbe40c380a1019e 0x74026834f05c2 0x112c1d580830452 0x85424c84a10b9e)))) (q (q (q (w 0x11c01d802f0166 0x2cc0ab840e809b 0x124c026849080bb 0x2862eb8478809b) (w 0x28424f80650099 0x124a026c0470076 0x2162f9813f010a 0x197c097815d0c99)) (q (w 0x80c1e984f7032e 0x173c29d844b087e 0x2142718255098a 0xbc1668229042a) (w 0x11c019803f0076 0x10f2019c11100d6 0x132c1ac844b07a6 0x4a4050803309da))) (q (q (w 0x1254023803b009a 0xa4c0dd4033800a 0x16f42dd8311007f 0x126401983470c2e) (w 0x11e2019c005092a 0x19433f404d8076 0x80c1ac843f09ee 0xa7c11482550a76)) (q (w 0x11c019804d005e 0x5cc00284950942 0x11e00284948067 0x2162e785c70b35) (w 0x19aa019c033091d 0xcc23140a1841a 0x11e40a385e28067 0x12841ac85350922))))) (q (q (q (q (w 0x9cc0fe81ba81ef 0x93413a82b703be 0x61e0c5861482bb 0x13ac23a82eb0081) (w 0x65e26585d70916 0x74603f83c70bc5 0xca409b81cd0b09 0x1a2c1458075093a)) (q (w 0x68a10ac49303fb 0x131a0f1c2df03c6 0x78c2de421785e2 0x8a40f1c347063e) (w 0x199c1e84215842a 0x127a115c0750cbe 0x78c24f422f83fa 0x160a0f1c229045e))) (q (q (w 0x1c072422f80ea 0xcd403a811b023a 0x15f42788231066e 0x10fc1c984f7084e) (w 0x123a003c1950896 0xf3433c40e5829e 0x476108833c8237 0xc4c0dd414f8376)) (q (w 0x8f606a815c846f 0x1402128c2750a35 0x102a129c3230532 0x35415b42558076) (w 0x1541134263849a 0x17fa02ac275049a 0xc4c13a824d007e 0x17e40aa403f8c2e)))) (q (q (q (w 0x9d41b682110a26 0x93431a426b849a 0x140c2898154851b 0x77c15680cd03c2) (w 0x402147c299049a 0xfe13a8263007e 0xe4c247804d0bc5 0x1362eb835b0896)) (q (w 0x9d428d836d027e 0x98e1cd84630d16 0x136345851b0099 0x1343108347029d) (w 0xfc131831308c6 0x9d430b836d027e 0x11e41738254807f 0x127424f848f0d16))) (q (q (w 0x146c09f809508c6 0xa341b682990bae 0x1414247404d84ea 0x1541b6813f0926) (w 0x9d41268227005e 0x89c15b8087003e 0x7e13a8101049a 0xcec101862906ed)) (q (w 0x178c0ab802f044a 0xe4c1e9806b0cbe 0x21e21f84f70896 0x16a4229815706f1) (w 0x402112c06b087e 0x8dc1b4425584ea 0x27c0aa423784ea 0x12d204fc27506da)))))) (q (q (q (q (q (w 0xa6404a41558696 0xfc419b8642812b 0x13dc14182308527 0x896035843f044a) (w 0xa9430880b108c1 0x9a613482a8853f 0x39424942ab83de 0x21e0bd8086855f)) (q (w 0x123a0f1c32903c5 0x2941b741238246 0x54413f80530196 0x7c60f88268814b) (w 0x9ba0d3c1a70ca1 0x22c11642698c9e 0xcd400882308117 0x127a008c4f1032a))) (q (q (w 0x2c423c426f8b9a 0xafe08680e8857b 0x78c05282bd04dd 0x26404b840a814b) (w 0x10fc08d8492812f 0x124a04cc35d014a 0x148424e42bd814a 0x5bc07e8157000e)) (q (w 0x112c1f081470836 0xef431b400786ba 0x13c4008820b0762 0x1272008c42709ee) (w 0x1c00880fd85f6 0xaf404c843f000a 0x112420c82a5054e 0x1e15e80bb06ba)))) (q (q (q (w 0x1c04cc619091d 0x324105808a800f 0x22e245826900a6 0x124a003c00704dd) (w 0x1e00380a50176 0x46c28c81e304dd 0x296152825d0b9a 0x10fa022c0450815)) (q (w 0xd742248419014a 0x2c4052c0070576 0x11fc13f85188237 0xaec19480bb03c6) (w 0x9be052811b000e 0xaf624585d70995 0xaf40f980e10545 0x39c1db8431063a))) (q (q (w 0x3fc10581950322 0x1424118812d002a 0x2ec03a859f045a 0x29413782bb09ee) (w 0x112c1e9843f0236 0x111c21984490832 0x4da00ac00706ba 0x29600380b10b9a)) (q (w 0x22a070c1bf000d 0x7ac0fa845d0042 0xa9c152864b0b9a 0x38405282bc8117) (w 0x11f42c4847e81cf 0x175c0ad84b28237 0x14c2a4818f032a 0x7cc151825d0236))))) (q (q (q (q (w 0x54052800701ce 0x2ec1ae84490832 0x1405280e10116 0x112420c843f09ee) (w 0x195422a400786ba 0x1e1458006802b 0x14e0198215032d 0x524022408b8232)) (q (w 0x9840ea852d0336 0xa9c0b2816308e6 0x8bc0a5829f0142 0x112c1d5828b0cc6) (w 0x112420c843f09ee 0xcc0f8809306b6 0x22c22484190232 0x9a2022c00706b6))) (q (q (w 0x192c11681d50416 0x1d411782a7054a 0x106421f84f70516 0x11a203ac35b0892) (w 0x11403a408b8cb2 0x2d40454045800a 0x11600380450162 0xa1415381a90461)) (q (w 0xc01883830556 0x414580a08063 0x20c00185b90062 0x2d4035800500fe) (w 0xf4c1d584f70832 0xd74225843f0892 0x19f4003804508c6 0x1d60038462808b)))) (q (q (q (w 0x123c00385cd00a5 0x13dc02081a680a7 0x53a020c35b087e 0x4fc102815700c2) (w 0xd2c03a85c306da 0x13c411d80108117 0xe4c022800509ee 0xa94153843f0896)) (q (w 0x14c1ae84490832 0x834000401180ea 0x8c4001800f0062 0x194041807f045a) (w 0x13dc22484190003 0xd7422583ab087e 0x4603a8011000a 0x22c27581ed0081))) (q (q (w 0x974153864b000a 0xd742248419054a 0x11425e807500a6 0x1c0198011095a) (w 0x13dc00040078516 0x55c0994001887e 0x112c1d580008023 0x106400380050232)) (q (w 0xa2c03a835d0892 0xbac000c075016a 0x4179849e800f 0x85a020c1e30063) (w 0xbcc265800105ea 0x400380410992 0x1040e484bc8083 0x106431c8332808b))))))))) (q (q (q (q (q (q (q (q (w 0xd6429384490206 0x14842de81570506 0x41708045063e 0x188400040458082) (w 0x84c0e4804080a7 0x10600380450002 0x2022c1cd0001 0x7f426440758736)) (q (w 0x78c10b4007800e 0x2ec00382f50002 0x112000c0310082 0x1e17d8329026e) (w 0x1c03a403180a6 0x194c0f28622800f 0x8a40008031000e 0x40404f82b68003))) (q (q (w 0x1e13a822700aa 0x124a000c0010931 0x42318031847a 0x35412a82b68083) (w 0x1c022c24d04ea 0x14e000824d0082 0x104029826308d1 0x21c2d540418002)) (q (w 0x185c1b68305027e 0xd6c220842104ea 0x734072849b0d16 0xd52020c0010082) (w 0x124a029c195044a 0x154c0b740418082 0xf840ae80ab02be 0x5ac003835d0896)))) (q (q (q (w 0x118c000824d0082 0x170c1a5814e80ab 0x5ac12980758922 0x15602a80010082) (w 0x1040b5824d000d 0x73423180550002 0x4d2029c053000f 0x1d202ac49100f6)) (q (w 0x40b5825300a6 0x19da029c1cd0082 0x10203ac1950b82 0x55c02a407b82be) (w 0x1c03d822900fa 0x4fc059840e80f7 0x413a806f06da 0x1ec020800700a6))) (q (q (w 0x10613a8516800f 0x4249804d007d 0x9ac0dd403f837e 0xc4c13a836d051e) (w 0xfc0b584630c2e 0x1a026c001000e 0xcd403a403f807e 0x13dc035829280a7)) (q (w 0x6400d805280df 0x1bc03286490c86 0x13dc22583ab07a6 0xfc1ae843f084e) (w 0x40208621009a 0x7a003c49d000e 0x1c0198031008a 0x9cc0dd40198002))))) (q (q (q (q (w 0x1c00f80950b86 0xcc00fc001049a 0x6600c816b000e 0xf8413a85330c01) (w 0x124a018c35d0896 0x6600c800104a2 0x640b5801f08c5 0x640188000803f)) (q (w 0x17402a4031803e 0xdb403e8229027e 0x6400082750062 0x3ba00cc1f9003e) (w 0x2540a7401f8042 0x640008035068e 0x1e409c4001800e 0x6e41398200800f))) (q (q (w 0x23c3014019836e 0x9c415880cd0063 0x13642c985aa8067 0xc1428b84d70b7a) (w 0x135c178818106d2 0x34c10085170066 0xac415681b70372 0x4a019c00504e2)) (q (w 0x129c00e82f10086 0x4e22c846d09ae 0x9c4158809d0c05 0xd40028012806b) (w 0xac405580d90a72 0xab40ff85170066 0xcc231401384e2 0xac406880308083)))) (q (q (q (w 0x6041d3404584e2 0x116426b801d05e2 0x34421a8041008a 0x145c0ff80130a36) (w 0xab40f482b10156 0x4e019800504e2 0xc4019c005092d 0x6e40098201019e)) (q (w 0x9c415882ad036e 0xc601a80308027 0x9c41b4833106c9 0xc542fa85f6806b) (w 0xc426d8369006a 0x9c415681b70372 0x1252009c013000a 0xab415880d30032))) (q (q (w 0x13a01ac01304e2 0x145c032801d089e 0x8042358457099a 0x9c40db81b90032) (w 0x130400084c28033 0x165404d825a803b 0xdda020c2710422 0x103c0ab815f02aa)) (q (w 0x4fc02084d305e6 0x35c00e81ff06da 0xab405580350032 0x4c01882710562) (w 0xcc418081008033 0xcfc1b482ad06be 0xac400c804109aa 0xa2009c01304e2)))))) (q (q (q (q (q (w 0x40234019804a 0x16aa012c497003b 0x155c24b40298302 0xd602384968063) (w 0x196a020c34906e5 0x4a022c2790c0e 0x1140dd40138522 0x102022c2470026)) (q (w 0x11414a82b503c2 0x1fa022c24701aa 0xe2c023c0830006 0xf6c1e683a500be) (w 0xd242bb404d87b2 0xd642ef80fa809f 0x341e540538a4e 0x4c40238083022a))) (q (q (w 0x17c1d58053025a 0x361ac844b07a6 0x1472023c157009d 0x91401a4053832a) (w 0x10c0394055835a 0x42400a405d805e 0xb2424d405f8206 0x1d619f80f880df)) (q (w 0x125c002824f0929 0x118c03dc33f0a8e 0xcf2041c4a100ff 0x7c22a4087841e) (w 0xbcc22384330c12 0xc5c18f849f0b9e 0x7424b834d05b6 0x22e0af8490803f)))) (q (q (q (w 0x3b2003c157000e 0x7cc19781af0206 0x111c219844907da 0x124c00f849c811f) (w 0x24e05d840e803f 0x124a04ac0870929 0x9424e834d000e 0x14fc14d81ba800f)) (q (w 0x173409f849f0b7a 0x186c24c80bb0126 0x24e170858d0342 0x2bc30d85070931) (w 0x24e170809308f2 0xd341bd855702d1 0x25400380930506 0x12742498025069a))) (q (q (w 0xbe424d4007803e 0xa5c33884988127 0x71c0dd40958506 0x34c00982b50562) (w 0x17c197409b848e 0x115404a809b0932 0x173c22384330c12 0x124c18f8325093e)) (q (w 0x7c003831705c2 0x20a003c025093a 0x174c11c401f803a 0x83c1a8807902c2) (w 0xd24043405f8486 0x17ec277847880f3 0xf8424a805f0922 0xb3417583570896))))) (q (q (q (q (w 0x2642498497000e 0x1134248405f892a 0x11e4091813f0926 0x1c175848f00a2) (w 0x155c231808300e6 0x14600f849708c6 0x1ce14d829d0375 0x118c00f803102d1)) (q (w 0x31c29f849e810f 0x11542f1815f027e 0x112c06483e10726 0x12441a9835901ee) (w 0x2540278498812b 0x31c0118454812b 0x1264048815f0146 0x14fc24f8095009e))) (q (q (w 0x4fc0a384790502 0x112c1f081b70816 0x24624882eb06ae 0xefc1c480e30ae5) (w 0x38c2d8812e812b 0xeec1d7838301be 0x8401180188133 0x40c08484550192)) (q (w 0x4441448479036a 0xbac1ab844b0726 0x124402f8493000e 0x20c00f80510062) (w 0xf8424f816d08c6 0x24401c804b012a 0x112c1e981110256 0x21c175805f06ae)))) (q (q (q (w 0x125c02880310922 0x118c0418007003e 0xf0c08540198926 0x5bc0718383016e) (w 0x3cc04c81590ac6 0x12c04a855d07c2 0x44409580910072 0xe4c1e9843f084e)) (q (w 0x21c17583570896 0x17c2498497000e 0x7c02880310922 0x6419484630106) (w 0xe4025809502da 0xf841e9812b0122 0x21c17583570896 0x17c2498497000e))) (q (q (w 0x7c01884910222 0x6602884630106 0x8e0dd81a50285 0xf4c096805b0015) (w 0xd54205844b005e 0x126422a824705d6 0x5bc05580bb016e 0x124c24b800702be)) (q (w 0x7c01884910222 0xe4402884630106 0x4c0dd400b8106 0x16c31f4039848e) (w 0xb40ee8621046a 0x9ec0668039052a 0x1c1668247008e 0x16c01140398922))))))) (q (q (q (q (q (q (w 0x1244166815f0bc2 0x6400380510062 0x118c249801f092e 0x7bc29640238106) (w 0x97c05d82870552 0x4ac01181d30782 0x112c22483d30832 0x11e401c849906b2)) (q (w 0x2c0a38141028a 0xc424881110032 0x7c24b805f00a2 0x118c2498083000e) (w 0x38c0cc82d6800f 0x6617583088017 0x5c010858b08a9 0x8e01f84968043))) (q (q (w 0x8c018c0790929 0xb34003816b092a 0x1052011c07f0942 0x11e201cc2a30152) (w 0x32c2f1803f8092 0x43c0ba8177027e 0x8c003846302ae 0xbac1ad844b0726)) (q (w 0x9b2023c07f0942 0x6c40e080db01ba 0xae40c080290c4e 0xbfc074849b002e) (w 0x1b403880bd021e 0x1c1948047025a 0x112c1e980230222 0x11241f684410842)))) (q (q (q (w 0x1fc25082eb06b6 0x8640bc803e8053 0xb3c2ce833904b2 0x640c1817d0056) (w 0x3a40fb80170042 0x11042918023002a 0xa424f844907da 0x4b4038806d0ac6)) (q (w 0xd6c22583d30222 0x1c03f84a105d6 0xc5c020401588c6 0x126405c832f0506) (w 0x11540038463008a 0x1c00a8103021a 0x10640118077092e 0xd6c22384330892))) (q (q (w 0x127c03f84a105d6 0xd2407c40158052 0x125c014801502ae 0x1fc250802300ee) (w 0x1a2c0034015859a 0x8e00e84a08043 0x1a00ac0150041 0x2f200ac01501ca)) (q (w 0xb5424f80218606 0x6040d583e7084e 0x6f424d82b905ca 0x7ac19f824f092a) (w 0x1c23180150326 0x127c18c851e8053 0x10cc0748103021e 0xd6c00c8447002e))))) (q (q (q (q (w 0x7ac01484a105d6 0x5600380150326 0x5400cc0550931 0x7402284968053) (w 0x5424c80290942 0x3d200ac00708c6 0x71417c832703a6 0x95c2238433065a)) (q (w 0xc5c04285cd0b9e 0x1c06282bb05c2 0xa624f81f302d6 0xa601483010941) (w 0x57c0b7813f0249 0x5ac0038329018a 0x1d42da836a8057 0x5ac0038329018a))) (q (q (w 0xc1c08a85c4807f 0xcb42b482a704ae 0x109c2198419007a 0xf641ee83df079a) (w 0x6d40e98315007e 0x126c24e83270572 0x7cc194830105fa 0xb840b58007018a)) (q (w 0x18c006403d862e 0xcbc1dc8107033a 0x108420c843302fe 0x95c2208449088e) (w 0x31404285cd0b9e 0xae4177816b000e 0x57c031804c801b 0xcb42b482a70c3e)))) (q (q (q (w 0x109c21984190016 0xfc1ec83dd07be 0x74c18a800d0942 0x7cc19480c5036a) (w 0xbbc15d816b000e 0x1064307400b859a 0xc1401f83df0cae 0x7cc0b58007018a)) (q (w 0x10dc1f0802a801b 0xaec0f9800d065a 0xca4005832705de 0xc14165400b859a) (w 0x742d08496801b 0x55c14184a1062e 0x23c2ad80928057 0x45c0e981d9064e))) (q (q (w 0xd2403c837b092a 0x173412b82830652 0x55c22483ed018a 0x7141978105020e) (w 0xd742238433065a 0x1c04281f305e6 0xac00e849702d6 0x5ac00380c50b9a)) (q (w 0xefc091402b8942 0x125201fc13f0772 0x3403c849b0ab6 0x7640eb832d02f6) (w 0xc2006c1f303b6 0x125c006803f04ca 0x10cc3398105003a 0x111c12b83e107da)))))) (q (q (q (q (q (w 0x1734042844b0892 0x314179840f06ba 0x1ba006c16b000e 0x2e18b803d0016) (w 0x60412e805d0a85 0x1664014849b08a2 0x6d40c4800b0922 0x195c03c83d7092a)) (q (w 0x1c06281f30652 0xa2c24b828302d6 0x2e24e800d0942 0xb741b282330679) (w 0x125c1a1800b05fa 0x2e00684a10516 0xb2c1b480270935 0xcb40da83050312))) (q (q (w 0xba41948317064e 0x73a013c495093a 0x9c32b80730b66 0x80c278849700f2) (w 0x5cc24e833f067a 0xf8429184f70866 0x10742098411082e 0x3140f9800b054e)) (q (w 0x34250816b000e 0x12741a080108017 0x2c045800b0056 0x55c03a802a801b) (w 0x3416683290016 0x2c2c484928017 0x8a4046400d8922 0x13dc21f83550942)))) (q (q (q (w 0x5c15f401185de 0x65406181af08aa 0xa9c008849d002a 0xfac005849303e6) (w 0xbbc27b8411080a 0x7404684a08023 0x8c40ca849d0452 0x6cc0d140118022)) (q (w 0x43431940178aea 0x5402980c308aa 0x2c2498017093a 0x8c008849b0452) (w 0x44035801e8023 0x25c23c4011801a 0x14dc110848f0242 0x112420c82a304ba))) (q (q (w 0x7cc12183550b9a 0x1254107800d05e6 0x118a00bc011092e 0x11e200bc01700d2) (w 0x97400fc2670bda 0xd5422484190546 0x2c24981f3002e 0x7c249401785e6)) (q (w 0xaba00fc25d0016 0xd0c0de40278016 0x128400884970053 0x544092402b802e) (w 0x12540c080bf08f2 0x2c24981f30652 0x72a018c02b0936 0x16940c5805702a2))))) (q (q (q (q (w 0x90403e8119043e 0x15c111403d841e 0xf413e827f0316 0x1f40188241041e) (w 0x5c250800b0926 0x9c08c8011092e 0x92423140278056 0x5c2508343004e)) (q (w 0x125a008c011092e 0x5e00880790516 0x151c231806308f5 0x4940a884790066) (w 0x3400584930652 0x5c24a849b0302 0x5c40018558804f 0x10842b585db0412))) (q (q (w 0x75c2208523040e 0x6c42ad800f0022 0x12841aa844907da 0x126c0c082ef004e) (w 0xe0f98017092a 0x5400d85ad0739 0x9941f783e5033e 0x6c400780030542)) (q (w 0xfb4103855b03ae 0x110422483ab0a46 0x128400483550896 0x126c1778181004e) (w 0x1254008800d03e6 0x7c24a4003802e 0x142c2474009802e 0x29c2318479029a)))) (q (q (q (w 0x105405a80390162 0x112c22483d30832 0x7cc25082f306aa 0x44006800b0926) (w 0xa401940098012 0xc00b84950012 0x125a004c0190007 0x2e250801d00f2)) (q (w 0x1f40058059024d 0x2240b580070012 0x16c0ab81348017 0x1804279840f0922) (w 0xd7422583e10166 0x2e0a9800a801b 0x3e00482f30941 0x1902008c0090045))) (q (q (w 0x118c24881570222 0x3c0228579009e 0x2c2478011092e 0xc24c80090942) (w 0x51c2f98478802f 0x1c021800d027e 0x128424a80170926 0x3c005848f0012)) (q (w 0x125c03c80030932 0xa7402040038022 0xec24140098646 0xc24f400b88da) (w 0x135400284da801b 0x127c00a80fc801f 0xbec24f40118006 0x142c07240178006)))))))) (q (q (q (q (q (w 0xbac1ad844b07a6 0x440318017093a 0x460b3849102ae 0x80c0dd85f10431) (w 0xc24f833d070a 0x5e02e8005092e 0xd7417081e70385 0x125400b85230882)) (q (w 0x125c1a480790012 0x1c001849f003a 0x1e01b800c8007 0x133a004c10f0735) (w 0x4b200bc4d7000a 0x20200cc13d0276 0x9dc158401b80ce 0x3fc078401d81a2))) (q (q (w 0x66097812d0032 0x7e24180050901 0x47a011c11900ad 0x134a013c1850a9e) (w 0x18c25b402985ea 0x12c013402b80ca 0xd6c29a852a804f 0x2b41e980188063)) (q (w 0xc42f283f50896 0x66088806306b6 0xac055813f03a1 0x77c14a836d0252) (w 0x7ec006403184ea 0xbc13a8031055a 0xc605581d0805f 0xec00580010919)))) (q (q (q (w 0x4fc0d680310017 0x884107836d0056 0x4a40ef80d1005e 0x1282017c275051a) (w 0x344015800b0bd6 0x92c13a828d0156 0x2e017823f0252 0x55c14c86050565)) (q (w 0x9d426d848d0456 0x2c017824b047e 0x2c00084968017 0x2e2eb802f047e) (w 0x8fc00e80230441 0x42368295041e 0xa3400581ad08ee 0x11401a400b84ea))) (q (q (w 0x8e231800b003b 0xae0058113001d 0xae01582450941 0xac00b824509d1) (w 0x5c427640178016 0x6c12e859d005a 0xea4013821d0436 0xf4429e85230842)) (q (w 0x60402181d3079e 0x55c1ea84fb0156 0xa5402180630b4e 0x2c088800f09aa) (w 0x125a007c0170046 0x176200bc005048a 0x8c11581570532 0x9142fe84cd003e))))) (q (q (q (q (w 0x3e007800b002e 0xbc400c85fd06e1 0x2c007802302d6 0xbcc01484d0802f) (w 0x17f41b8801905d6 0x133c007802302d6 0x1a00bc00b002e 0xc842c8401b8312)) (q (w 0xb840e6839b0012 0x3c00581b50036 0x5ac00b80430032 0x1282004c00f0046) (w 0x1282005c0eb0c5a 0x9e42f7400f8182 0x10c0b58018802f 0x1254231800f0016))) (q (q (w 0x5c0c3400b803a 0x83c11f8013046e 0x3c0058001092e 0x26072800d0012) (w 0x1242005c0150939 0x32004c5890012 0x1e40c64013837e 0x40c64015892e)) (q (w 0x4c006800f002a 0xc30684a08003 0x5a40304003801a 0xcfc2e1811d0376) (w 0x1425084950c3a 0x340018497004a 0x7e42f2868a8007 0x2d402e8001000e)))) (q (w 0x1282000c0090932 0x3400080058042 0x148400884a08003 0x34231800b00f6) (w 0x12000c0030002 0x424a8079004a 0xd0006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1865253 : (runProg 5 (evenMask 217) (s1865253,get4 s1865253 0) p1865253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h81 h92 h100 h122 h126 h127 h128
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
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1865253 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2060 u100 100),Z3716,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z589 u28 28) u44 44),(R u126 Z2375 126),Z3950,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1142 21),(R u84 Z2688 84),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u36 Z1726 36),Z3319,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R u84 Z184 84),(R Z2166 u122 122),Z3776,(R u84 Z184 84)⟩,⟨Z719,Z2439,(R u81 Z4012 81),Z719⟩,⟨(R (R Z1314 u28 28) u58 58),Z2838,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1808,Z3432,Z1808,Z1808⟩⟩,⟨⟨Z474,Z2252,Z3859,Z474⟩,⟨Z793,(R Z2565 u58 58),Z4068,Z793⟩,⟨Z1501,(R u121 Z3027 121),Z1501,Z1501⟩,⟨(R u37 Z1908 37),Z3525,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z516,Z2333,Z3918,Z516⟩,⟨Z954,Z2647,Z4137,Z954⟩,⟨(R u15 Z1561 15),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R u101 Z1987 101),Z3619,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z2074 57),Z3724,(R u1 Z44 1)⟩,⟨Z595,Z2387,Z3954,Z595⟩,⟨Z1202,Z2766,Z1202,Z1202⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3325,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩⟩,⟨⟨Z400,Z2170,Z3786,Z400⟩,⟨(R u15 Z734 15),(R (R Z2461 u44 44) u64 64),Z4041,(R u15 Z734 15)⟩,⟨Z1341,Z2859,Z1341,Z1341⟩,⟨(R u36 Z1825 36),Z3437,(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨Z478,Z2259,Z3863,Z478⟩,⟨Z814,(R (R (R Z2591 u82 82) u113 113) u122 122),Z4072,Z814⟩,⟨Z1517,(R u127 (R u121 Z3037 121) 127),Z1517,Z1517⟩,⟨(R u101 Z1934 101),Z3569,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z521,Z2344,Z3925,Z521⟩,⟨(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),(R u36 Z2653 36),Z4145,(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2011,Z3653,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u121 Z2096 121),Z3758,(R u1 Z102 1)⟩,⟨(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93),Z2409,(R u81 Z3986 81),(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u57 Z1239 57),(R u126 Z2793 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z1770 36),Z3333,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨Z460,(R (R Z2195 u44 44) u59 59),Z3825,Z460⟩,⟨(R u15 Z781 15),(R Z2484 u128 128),Z4047,(R u15 Z781 15)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2897,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R u36 Z1844 36) u44 44),Z3500,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩⟩,⟨⟨Z497,Z2268,Z3875,Z497⟩,⟨Z819,(R Z2615 u59 59),Z4117,Z819⟩,⟨(R u126 Z1542 126),(R u121 Z3041 121),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u101 Z1941 101),Z3578,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u15 Z529 15),(R u126 Z2358 126),Z3932,(R u15 Z529 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2661 36),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2025,Z3666,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z2140 u44 44) u58 58),Z3762,(R u36 Z150 36)⟩,⟨Z687,(R u127 Z2416 127),(R u81 Z4000 81),Z687⟩,⟨Z1288,Z2812,Z1288,Z1288⟩,⟨(R u36 Z1775 36),Z3408,(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩,⟨⟨Z469,Z2220,Z3833,Z469⟩,⟨(R u15 Z786 15),(R u57 Z2490 57),Z4056,(R u15 Z786 15)⟩,⟨(R (R Z1393 u83 83) u89 89),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R u101 Z1895 101),Z3519,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u37 Z2284 37),Z3908,(R (R Z507 u66 66) u73 73)⟩,⟨(R Z824 u79 79),(R Z2641 u113 113),Z4126,(R Z824 u79 79)⟩,⟨Z1554,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z1554,Z1554⟩,⟨(R u37 Z1969 37),Z3614,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z548,(R u126 Z2369 126),(R u81 Z3942 81),Z548⟩,⟨(R u21 Z1083 21),(R u84 Z2677 84),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R Z1658 u92 92) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2031,Z3708,Z2031,Z2031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2064,Z3718,(R u1 Z37 1)⟩,⟨(R (R Z590 u28 28) u44 44),Z2382,Z3951,(R (R Z590 u28 28) u44 44)⟩,⟨Z1182,(R u84 Z2691 84),Z1182,Z1182⟩,⟨(R u36 Z1727 36),Z3321,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨Z288,(R Z2167 u122 122),Z3780,Z288⟩,⟨Z721,(R (R Z2456 u44 44) u64 64),Z4034,Z721⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R u127 Z2840 127),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3433,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨Z475,Z2253,Z3860,Z475⟩,⟨Z795,Z2579,Z4069,Z795⟩,⟨Z1506,(R u121 Z3028 121),Z1506,Z1506⟩,⟨(R u37 Z1910 37),Z3547,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u15 Z518 15),Z2336,(R u81 Z3921 81),(R u15 Z518 15)⟩,⟨Z956,Z2649,Z4138,Z956⟩,⟨(R u15 Z1565 15),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u101 Z1995 101),Z3620,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z2076 57),Z3743,(R u1 Z45 1)⟩,⟨(R Z612 u92 92),(R u15 Z2389 15),Z3957,(R Z612 u92 92)⟩,⟨(R Z1205 u20 20),(R (R Z2777 u53 53) u62 62),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3327,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2191 u44 44) u59 59),Z3789,(R u1 Z408 1)⟩,⟨Z777,Z2468,Z4042,Z777⟩,⟨(R (R Z1363 u28 28) u59 59),Z2862,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R u36 Z1839 36) u44 44),Z3439,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩⟩,⟨⟨Z479,Z2261,Z3864,Z479⟩,⟨Z815,(R (R (R Z2592 u82 82) u113 113) u122 122),Z4075,Z815⟩,⟨(R Z1524 u62 62),(R u127 (R u121 Z3038 121) 127),(R Z1524 u62 62),(R Z1524 u62 62)⟩,⟨(R u101 Z1936 101),Z3570,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z522,Z2347,Z3929,Z522⟩,⟨(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),(R u36 Z2655 36),Z4150,(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92)⟩,⟨Z1606,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),Z1606,Z1606⟩,⟨(R u36 Z2016 36),Z3656,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u121 Z2102 121),Z3759,(R u1 Z103 1)⟩,⟨Z671,(R u127 Z2411 127),(R u81 Z3988 81),Z671⟩,⟨(R u57 Z1242 57),(R u126 Z2796 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1771 36),Z3339,(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨Z462,Z2198,Z3829,Z462⟩,⟨(R u15 Z783 15),(R Z2485 u128 128),Z4050,(R u15 Z783 15)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R Z2910 u128 128),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3501,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z498,(R Z2271 u100 100),Z3881,Z498⟩,⟨Z821,(R Z2616 u59 59),Z4120,Z821⟩,⟨(R u126 Z1545 126),Z3052,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z1958,Z3579,Z1958,Z1958⟩⟩,⟨⟨(R u15 Z530 15),(R u126 Z2361 126),Z3933,(R u15 Z530 15)⟩,⟨(R u21 Z1077 21),(R u36 Z2664 36),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u36 Z2028 36),Z3668,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z2141 u44 44) u58 58),Z3763,(R u36 Z156 36)⟩,⟨Z698,(R u127 Z2420 127),(R u81 Z4002 81),Z698⟩,⟨(R (R Z1310 u28 28) u58 58),Z2813,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1782,Z3412,Z1782,Z1782⟩⟩,⟨⟨Z471,Z2221,Z3835,Z471⟩,⟨(R u15 Z787 15),Z2541,Z4057,(R u15 Z787 15)⟩,⟨(R u21 Z1449 21),(R u121 Z2937 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3521,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z512,(R Z2325 u125 125),Z3911,Z512⟩,⟨Z901,(R (R Z2642 u83 83) u113 113),Z4130,Z901⟩,⟨(R u15 Z1556 15),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u37 Z1972 37),Z3616,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u126 Z2371 126),Z3944,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u21 Z1130 21),(R u84 Z2680 84),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1712,(R u127 (R Z3263 u125 125) 127),Z1712,Z1712⟩,⟨Z2045,Z3712,Z2045,Z2045⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u57 Z2067 57),Z3721,(R u1 Z38 1)⟩,⟨(R (R Z591 u28 28) u44 44),Z2383,Z3952,(R (R Z591 u28 28) u44 44)⟩,⟨Z1191,Z2753,Z1191,Z1191⟩,⟨Z1732,Z3322,Z1732,Z1732⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87),(R Z2168 u122 122),Z3782,(R (R (R (R Z352 u67 67) u69 69) u79 79) u87 87)⟩,⟨Z723,(R (R Z2458 u44 44) u64 64),Z4035,Z723⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u127 Z2849 127),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3434,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨Z476,Z2255,Z3861,Z476⟩,⟨Z796,(R (R Z2588 u113 113) u122 122),Z4070,Z796⟩,⟨Z1511,(R u121 Z3029 121),Z1511,Z1511⟩,⟨(R u37 Z1913 37),Z3563,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u15 Z519 15),Z2340,Z3923,(R u15 Z519 15)⟩,⟨(R (R Z957 u17 17) u20 20),(R u36 Z2650 36),Z4141,(R (R Z957 u17 17) u20 20)⟩,⟨(R u15 Z1570 15),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u101 Z1996 101),Z3645,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u57 Z2080 57),Z3746,(R u1 Z91 1)⟩,⟨Z613,(R u15 Z2395 15),Z3958,Z613⟩,⟨(R u84 Z1225 84),(R (R Z2778 u53 53) u62 62),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z3328,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩⟩,⟨⟨Z429,(R (R Z2193 u44 44) u59 59),Z3816,Z429⟩,⟨(R u15 Z778 15),(R Z2482 u128 128),Z4043,(R u15 Z778 15)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2880 u64 64),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R u36 Z1842 36) u44 44),Z3488,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩⟩,⟨⟨Z480,Z2262,Z3868,Z480⟩,⟨Z816,Z2594,Z4114,Z816⟩,⟨Z1538,(R u121 Z3039 121),Z1538,Z1538⟩,⟨(R u101 Z1937 101),Z3572,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u15 Z524 15),(R Z2353 u62 62),Z3930,(R u15 Z524 15)⟩,⟨(R u84 (R (R Z1038 u82 82) u83 83) 84),Z2658,Z4162,(R u84 (R (R Z1038 u82 82) u83 83) 84)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2019,Z3658,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2117,Z3760,(R u1 Z104 1)⟩,⟨Z681,Z2413,(R u81 Z3996 81),Z681⟩,⟨(R u57 Z1248 57),(R (R Z2802 u86 86) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z1773 36),Z3341,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨Z463,Z2218,Z3830,Z463⟩,⟨(R u15 Z784 15),(R Z2486 u128 128),Z4054,(R u15 Z784 15)⟩,⟨(R (R Z1390 u89 89) u92 92),(R u57 Z2926 57),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u101 Z1889 101),Z3505,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z501,(R Z2274 u100 100),(R u81 Z3899 81),Z501⟩,⟨Z822,(R Z2618 u59 59),Z4121,Z822⟩,⟨(R (R Z1547 u86 86) u93 93),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨(R u37 Z1959 37),Z3602,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u15 Z531 15),(R u126 Z2367 126),Z3936,(R u15 Z531 15)⟩,⟨(R u21 Z1080 21),Z2674,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u36 Z2029 36),Z3670,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z2143 u44 44) u58 58),Z3764,(R u36 Z159 36)⟩,⟨Z700,(R u127 Z2425 127),(R u81 Z4004 81),Z700⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2832 u53 53) u63 63),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1785,Z3417,Z1785,Z1785⟩⟩,⟨⟨Z472,Z2222,Z3854,Z472⟩,⟨Z789,Z2551,Z4058,Z789⟩,⟨(R u21 Z1452 21),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u125 125),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z1905,Z3522,Z1905,Z1905⟩⟩,⟨⟨(R u15 Z513 15),Z2329,Z3914,(R u15 Z513 15)⟩,⟨Z903,(R (R Z2644 u83 83) u113 113),Z4133,Z903⟩,⟨Z1558,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z1558,Z1558⟩,⟨(R u101 Z1985 101),Z3617,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z565,(R u126 Z2372 126),Z3945,Z565⟩,⟨(R u21 Z1131 21),(R u84 Z2682 84),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u36 Z1723 36),Z3317,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2051,Z3713,Z2051,Z2051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u57 Z2070 57),Z3722,(R u1 Z43 1)⟩,⟨Z592,(R u15 Z2386 15),Z3953,Z592⟩,⟨Z1197,Z2765,Z1197,Z1197⟩,⟨Z1755,Z3323,Z1755,Z1755⟩⟩,⟨⟨Z353,(R Z2169 u122 122),Z3784,Z353⟩,⟨(R u15 Z731 15),(R (R Z2460 u44 44) u64 64),Z4040,(R u15 Z731 15)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R Z2855 u87 87) u117 117),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u36 Z1822 36),Z3436,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨Z477,Z2256,Z3862,Z477⟩,⟨Z797,(R (R (R Z2589 u82 82) u113 113) u122 122),Z4071,Z797⟩,⟨Z1512,(R u127 (R u121 Z3036 121) 127),Z1512,Z1512⟩,⟨(R u101 Z1933 101),Z3564,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z520,Z2342,Z3924,Z520⟩,⟨(R (R Z959 u17 17) u20 20),Z2652,Z4144,(R (R Z959 u17 17) u20 20)⟩,⟨(R u127 Z1586 127),(R (R (R Z3129 u53 53) u62 62) u63 63),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u101 Z1998 101),Z3652,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u121 Z2093 121),Z3756,(R u1 Z92 1)⟩,⟨(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),(R u15 Z2400 15),(R u81 Z3984 81),(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u84 Z1226 84),(R u126 Z2790 126),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1765,Z3331,Z1765,Z1765⟩⟩,⟨⟨Z459,(R (R Z2194 u44 44) u59 59),Z3823,Z459⟩,⟨(R u15 Z780 15),Z2483,Z4046,(R u15 Z780 15)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2884 u64 64),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R u36 Z1843 36) u44 44),Z3491,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩⟩,⟨⟨Z484,Z2265,Z3872,Z484⟩,⟨Z818,Z2610,Z4116,Z818⟩,⟨(R u126 Z1539 126),(R u121 Z3040 121),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u101 Z1939 101),Z3574,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z528,(R Z2354 u62 62),Z3931,Z528⟩,⟨(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),(R u36 Z2659 36),(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u36 Z2022 36),Z3665,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z2138 u44 44) u58 58),Z3761,Z141⟩,⟨Z684,(R u127 Z2414 127),(R u81 Z3998 81),Z684⟩,⟨(R u57 Z1251 57),Z2806,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z1774 36),Z3352,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨Z466,Z2219,Z3832,Z466⟩,⟨(R u15 Z785 15),(R Z2487 u128 128),Z4055,(R u15 Z785 15)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),(R u57 Z2928 57),(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u101 Z1891 101),Z3506,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u37 Z2278 37),Z3907,(R (R Z506 u66 66) u73 73)⟩,⟨Z823,(R Z2619 u59 59),Z4125,Z823⟩,⟨Z1553,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z1553,Z1553⟩,⟨(R u37 Z1960 37),Z3613,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z532,Z2368,Z3937,Z532⟩,⟨(R u21 Z1081 21),Z2675,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1657 u92 92) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R u36 Z2030 36),Z3707,(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z2164 u122 122),Z3775,(R Z162 u20 20)⟩,⟨Z709,Z2435,(R u81 Z4010 81),Z709⟩,⟨(R (R Z1312 u28 28) u58 58),(R u127 Z2837 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z1791 u33 33),Z3420,(R Z1791 u33 33),(R Z1791 u33 33)⟩⟩,⟨⟨Z473,Z2250,Z3858,Z473⟩,⟨Z790,(R Z2562 u58 58),Z4061,Z790⟩,⟨Z1500,(R u127 (R u121 Z3026 121) 127),Z1500,Z1500⟩,⟨(R u37 Z1907 37),Z3524,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z515,Z2330,Z3915,Z515⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2646 u83 83) u113 113),Z4134,(R (R Z906 u17 17) u20 20)⟩,⟨(R u15 Z1559 15),(R (R Z3099 u122 122) u128 128),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R u101 Z1986 101),Z3618,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R u126 Z2374 126),Z3946,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1140 21),(R u84 Z2686 84),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u36 Z1724 36),Z3318,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2057,Z3715,Z2057,Z2057⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1865253 ok1865253)
