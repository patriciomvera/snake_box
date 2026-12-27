import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2721090 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 483375) (lf 15101206735) (lf 17249067201)) (node (lf 6493974569610265067656) (lf 12550856883) (lf 12765696389844703002650) (lf 3506487)) (node (lf 100615582834823) (lf 103915996946589) (lf 13134568226422340206660) (lf 3391869)) (node (lf 53328528744465) (lf 6912794631) (lf 130857723101360) (lf 116560447045686))) (node (node (lf 13221568645) (lf 12684992677) (lf 14430134419) (lf 3260675)) (node (lf 29138736029715) (lf 846776247694688404) (lf 139103053717661) (lf 3391829)) (node (lf 1261025489527685128) (lf 140200686117047) (lf 127008828350631) (lf 126453501706256)) (node (lf 106113677861009) (lf 1477237857751433224) (lf 137454121795762) (lf 2031808))) (node (node (lf 13356032135) (lf 91277957943850287122137102) (lf 1540282755446358086) (lf 3375385)) (node (lf 99516071190675) (lf 4228341787) (lf 15101321431) (lf 3440993)) (node (lf 14698127515) (lf 869299194305052832) (lf 68726792429645) (lf 98966515908636)) (node (lf 99517413499013) (lf 5436448781) (lf 16846119099) (lf 123159530176596))) (node (node (lf 42333143965709) (lf 11879686313) (lf 136904298930391) (lf 3309863)) (node (lf 1237015) (lf 68723570810925) (lf 193520556818464) (lf 3178861)) (node (lf 8117414157133615939724) (lf 6778626117) (lf 13503516619794991923246) (lf 14228455508)) (node (lf 127005875364007) (lf 7449731143) (lf 1720444884832075838) (lf 139653010145376)))) (node (node (node (lf 1204359) (lf 1925293) (lf 14027432081) (lf 141304224751809)) (node (lf 1543675923) (lf 1482805) (lf 139103322218715) (lf 3277119)) (node (lf 14429642899) (lf 9298023808194401632412) (lf 129757741859012) (lf 3539325)) (node (lf 15100813469) (lf 127008023044231) (lf 1007715) (lf 16644489270))) (node (node (lf 13221798021) (lf 15906349229) (lf 186922681647124) (lf 3416479)) (node (lf 15944596496389) (lf 34638307680279) (lf 53332690034775) (lf 3539285)) (node (lf 119307817394325) (lf 12819325111) (lf 127008761233574) (lf 98966247473176)) (node (lf 319523) (lf 1695949) (lf 17181909208) (lf 14228676692))) (node (node (lf 1677795333) (lf 12819226791) (lf 119311441748167) (lf 3490073)) (node (lf 117110136283283) (lf 16845873339) (lf 140202699612375) (lf 3539297)) (node (lf 981886983818403986) (lf 1153027620231053472) (lf 15906676941) (lf 123155772080156)) (node (lf 1026919682631049348) (lf 14027432133) (lf 1711436586065690684) (lf 138552693194836))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 123709622493337) (lf 3260715)) (node (lf 47830433718279) (lf 106115557187765) (lf 8302034753247350751392) (lf 3244399)) (node (lf 12819030159) (lf 55531042086981) (lf 16040911023) (lf 16912810108)) (node (lf 1035927981531652230) (lf 14027448463) (lf 141304358985919) (lf 15435915366)))) (node (node (node (lf 1089541) (lf 1417261) (lf 6107603027) (lf 17249018049)) (node (lf 10134659219) (lf 1387141674136125476) (lf 139103053766813) (lf 3424585)) (node (lf 14429905047) (lf 69823216672815) (lf 129757741613220) (lf 3441023)) (node (lf 12953329809) (lf 4765294601) (lf 679987) (lf 1597632))) (node (node (lf 2617434119) (lf 3288719399) (lf 121510599237829) (lf 3383707)) (node (lf 46730922074117) (lf 105015642841255) (lf 69825498701903) (lf 3473751)) (node (lf 7969714099905612644488) (lf 140200551833775) (lf 909419) (lf 116558433779736)) (node (lf 55528894275589) (lf 1794255) (lf 8389615675) (lf 15302418532))) (node (node (lf 92919001325703) (lf 8781505959783715618958) (lf 999917878962176198) (lf 3375389)) (node (lf 99516071190661) (lf 12550824091) (lf 14967038159) (lf 3424613)) (node (lf 10477894764999764770828) (lf 680003) (lf 15906480301) (lf 16644276252)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 141304224768221) (lf 15772336214))) (node (node (lf 918828892453707908) (lf 1466419) (lf 1008925627905638552) (lf 3375413)) (node (lf 10256632912558071889926) (lf 139100906021045) (lf 9445746396616225063072) (lf 3359091)) (node (lf 999903581619568790) (lf 125907840311429) (lf 140203773452495) (lf 13087703092)) (node (lf 97318121808009) (lf 16040845519) (lf 1153061708313116862) (lf 2031723)))) (node (node (node (lf 4630814725) (lf 7315234829) (lf 14430150867) (lf 3187075)) (node (lf 14161240211) (lf 1387141674136010772) (lf 123709890863261) (lf 3244363)) (node (lf 18143619768329) (lf 12953575611) (lf 61029808136231) (lf 11275468816)) (node (lf 123705863938201) (lf 7047094281) (lf 2056371) (lf 15302393956))) (node (node (lf 13355786375) (lf 3154436111) (lf 972894631594852500) (lf 3178773)) (node (lf 46732801187861) (lf 100617260679318) (lf 140202833862875) (lf 3490139)) (node (lf 1269787) (lf 141300197744829) (lf 1958123) (lf 126454038577176)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 16980599003) (lf 16913031292))) (node (node (lf 92919001391241) (lf 12953460911) (lf 999917328870719638) (lf 3522845)) (node (lf 117108525670533) (lf 33539064504349) (lf 1843297) (lf 3359079)) (node (lf 103914386186381) (lf 1728707) (lf 1957999) (lf 2031651)) (node (lf 100616656707719) (lf 1695823) (lf 1139548160517701820) (lf 125359358771296))) (node (node (lf 13892722831) (lf 3691405331) (lf 1794139) (lf 3522869)) (node (lf 118207768879251) (lf 139101174472885) (lf 15504023779) (lf 3449251)) (node (lf 1318945) (lf 1630279) (lf 17248936113) (lf 138550545711156)) (node (lf 92919873962120) (lf 6510223439) (lf 141304359002305) (lf 16913465468))))) (node (node (node (node (lf 1106053) (lf 10994736881380318609442) (lf 123709085573265) (lf 141304358772929)) (node (lf 7674638256168252850316) (lf 12282388627) (lf 14967070875) (lf 3522871)) (node (lf 118207768879239) (lf 139100905971885) (lf 13134568226422340206628) (lf 3416479)) (node (lf 10805813401) (lf 56630687948871) (lf 1153052362329948336) (lf 123157516910646))) (node (node (lf 13221601413) (lf 11611185293) (lf 8043744303020015894674) (lf 3293443)) (node (lf 46730922074131) (lf 103366241058964) (lf 139103053652125) (lf 3424597)) (node (lf 1261025489527668744) (lf 12953575599) (lf 131407143297191) (lf 16644177936)) (node (lf 123708011454617) (lf 745549) (lf 2097401) (lf 16913006716))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 1540282755446358038) (lf 3408153)) (node (lf 117108257235091) (lf 8254873627) (lf 140202833862863) (lf 3473761)) (node (lf 102814874558611) (lf 1153027620231151792) (lf 68726792429613) (lf 12886179868)) (node (lf 125906229502117) (lf 7315497029) (lf 9372081034554964132026) (lf 126458065109076))) (node (node (lf 9887797121270329483268) (lf 106114751766673) (lf 123709622509721) (lf 3162411)) (node (lf 30238247673875) (lf 68723570810909) (lf 1585320401457250336) (lf 3309933)) (node (lf 8117414157133615890572) (lf 6778691653) (lf 13503584176538449985582) (lf 14362673238)) (node (lf 127005875298439) (lf 14027448519) (lf 1720444884831944766) (lf 16644866148)))) (node (node (node (lf 1597575) (lf 1532079) (lf 15101206673) (lf 17249050817)) (node (lf 1812111379) (lf 33538661834773) (lf 123709890977949) (lf 3547567)) (node (lf 118209782145171) (lf 9298010295745849426076) (lf 129757741858980) (lf 3359103)) (node (lf 10805780625) (lf 963883583311200390) (lf 1007699) (lf 138550679928886))) (node (node (lf 1105927) (lf 15906218125) (lf 1531270608053633044) (lf 3449251)) (node (lf 29139004497941) (lf 1396149973036711974) (lf 69825498701915) (lf 3359063)) (node (lf 119307280490633) (lf 140200551866551) (lf 130857387475110) (lf 100065759117336)) (node (lf 811043) (lf 1679555) (lf 2056315) (lf 14362001475))) (node (node (lf 1677860873) (lf 16040452263) (lf 122610110881991) (lf 3522841)) (node (lf 86321931657349) (lf 12819325107) (lf 14967070935) (lf 3228003)) (node (lf 1286173) (lf 1153027620096835744) (lf 15906676909) (lf 125354795368476)) (node (lf 1368103) (lf 14832771277) (lf 208915598884924) (lf 139652204838996))) (node (node (lf 112710479126669) (lf 12953460905) (lf 136903762026649) (lf 3309867)) (node (lf 47832447000599) (lf 106115557187741) (lf 9445746397716005191840) (lf 3285391)) (node (lf 14966841487) (lf 55531042021381) (lf 17114718415) (lf 17047027838)) (node (lf 97318121824421) (lf 14966972615) (lf 1153061709118554334) (lf 16644882534)))) (node (node (node (lf 872488965) (lf 4094009381) (lf 5704933395) (lf 141303956119745)) (node (lf 14161191059) (lf 1387141674136125460) (lf 123709890928845) (lf 3457353)) (node (lf 118209782145159) (lf 1432179320012849198) (lf 1892455) (lf 3506559)) (node (lf 15100813457) (lf 7047094343) (lf 1666398938913718322) (lf 14228652116))) (node (node (lf 4764917767) (lf 4228259887) (lf 119311307415701) (lf 3178765)) (node (lf 46732801155093) (lf 105015642742935) (lf 69825364451415) (lf 3490135)) (node (lf 972865490711134356) (lf 17114325175) (lf 876643) (lf 117657945423896)) (node (lf 10773348923200854310916) (lf 1925327) (lf 8523833435) (lf 15436636262))) (node (node (lf 84122371432581) (lf 106114751783081) (lf 999917878962176150) (lf 3391773)) (node (lf 117108257235077) (lf 16845856923) (lf 17114587351) (lf 3457381)) (node (lf 10478020867438799962132) (lf 811075) (lf 139104127590573) (lf 138548935098396)) (node (lf 100617059377319) (lf 13758931085) (lf 1153060609606910172) (lf 16644751446))) (node (node (lf 9731956871) (lf 3691421747) (lf 1117012018962530456) (lf 3391797)) (node (lf 10256777044238822162438) (lf 139100906021021) (lf 1859683) (lf 3391859)) (node (lf 999903581619568782) (lf 125908377182341) (lf 140203773452463) (lf 116560312827956)) (node (lf 792726454291169416) (lf 14966972559) (lf 1148555359906676926) (lf 2031851)))) (node (node (node (lf 9463472261) (lf 11879686309) (lf 14698586323) (lf 3195139)) (node (lf 7748434236364146507923) (lf 103366241173668) (lf 139103322218653) (lf 3293515)) (node (lf 10330320810210796666888) (lf 140200686117051) (lf 13208364209916567371846) (lf 98965710602256)) (node (lf 106113677893777) (lf 1477237857751449668) (lf 1859795) (lf 15436611686))) (node (node (lf 13355835527) (lf 7449468967) (lf 990909030104334484) (lf 3227925)) (node (lf 46732801122309) (lf 104465886920854) (lf 15101321435) (lf 3318163)) (node (lf 1270064576834265106) (lf 106115557105825) (lf 1925347) (lf 16644243480)) (node (lf 99517145063557) (lf 1679437) (lf 16980598971) (lf 17046683715))) (node (node (lf 684626317392527492) (lf 11879702673) (lf 123709622509781) (lf 3178789)) (node (lf 117110136348821) (lf 68723570860085) (lf 53332689952801) (lf 3408231)) (node (lf 6936696433977169445004) (lf 1859779) (lf 69826438291535) (lf 12080971828)) (node (lf 127005875314855) (lf 6376005711) (lf 1153060608667254972) (lf 126458870415456))) (node (node (lf 927837190414786694) (lf 12282405043) (lf 6376087635) (lf 3359031)) (node (lf 10268893319) (lf 106115557073053) (lf 1053968771944571074) (lf 3187075)) (node (lf 18143888220177) (lf 5839118407) (lf 17248919761) (lf 139650057355316)) (node (lf 96768366002312) (lf 53331750412305) (lf 17249067257) (lf 17047683198))))) (node (node (node (node (lf 1204357) (lf 1433773) (lf 14027448465) (lf 17249050873)) (node (lf 7674638256168252850312) (lf 12550824083) (lf 9224371956933029675162) (lf 3178813)) (node (lf 118209782161559) (lf 139100905971869) (lf 13134550210374361710628) (lf 3441021)) (node (lf 10805813393) (lf 127008023109831) (lf 140753461969072) (lf 125356540198966))) (node (node (lf 11074183301) (lf 15906218149) (lf 1744981) (lf 3326211)) (node (lf 46731190509587) (lf 1499191) (lf 9298167940976811278492) (lf 3473749)) (node (lf 119307280507029) (lf 140200686117039) (lf 130857387704518) (lf 138548129792016)) (node (lf 123708011454609) (lf 745551) (lf 17181909208) (lf 17047224446))) (node (node (lf 1122313) (lf 12819243183) (lf 1540278906820018198) (lf 3424537)) (node (lf 99516339626131) (lf 12819341499) (lf 15101321423) (lf 3490145)) (node (lf 12550627475) (lf 1153027620231151776) (lf 13429720636300764741676) (lf 116558702215196)) (node (lf 125906229436549) (lf 5167947789) (lf 2072701) (lf 15772319828))) (node (node (lf 86321394720901) (lf 12953460909) (lf 136903762043033) (lf 3195179)) (node (lf 47830433718291) (lf 68723570745373) (lf 1585320401457250336) (lf 3342701)) (node (lf 10805797015) (lf 5704818693) (lf 17114718439) (lf 15033761888)) (node (lf 819750800968704134) (lf 14966989007) (lf 1720444884026638398) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 1925295) (lf 1008921229322190992) (lf 141304224555201)) (node (lf 1812127763) (lf 33538661720085) (lf 139103053766869) (lf 3375433)) (node (lf 12282159239) (lf 1564735) (lf 125909249589412) (lf 3383707)) (node (lf 12953329817) (lf 1035941177349128326) (lf 1007667) (lf 139650191573046))) (node (node (lf 1543577607) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 3514795)) (node (lf 46731190542357) (lf 1396149973036711958) (lf 53332690001999) (lf 3408215)) (node (lf 119307817394313) (lf 17114325179) (lf 7047274597) (lf 12886147096)) (node (lf 1351717) (lf 1794253) (lf 8523849851) (lf 15033172035))) (node (node (lf 84122371432583) (lf 16040583343) (lf 119311441649815) (lf 3244315)) (node (lf 99516339658901) (lf 12819325083) (lf 17114587355) (lf 3342691)) (node (lf 33537051025429) (lf 565315) (lf 16980484301) (lf 126454307012636)) (node (lf 56628540203047) (lf 15906513101) (lf 1711436586065690684) (lf 123159664394326))) (node (node (lf 112711552966797) (lf 11879653521) (lf 136904298930329) (lf 3326251)) (node (lf 47832446984211) (lf 139101174472891) (lf 9445746397716005126304) (lf 3342703)) (node (lf 855771900466610318) (lf 125908377247941) (lf 17114718383) (lf 100067638165556)) (node (lf 92919941079177) (lf 16040714439) (lf 1153061709118554302) (lf 138553901154406)))) (node (node (node (lf 2483101701) (lf 7315234853) (lf 6107619411) (lf 17248821441)) (node (lf 14161207443) (lf 1387137825643986964) (lf 139103322218709) (lf 3162443)) (node (lf 1253401) (lf 1432213954964701230) (lf 61029808365639) (lf 3539327)) (node (lf 15101075617) (lf 7047094341) (lf 2056419) (lf 14362869846))) (node (node (lf 10134560903) (lf 7449485359) (lf 990910679573217476) (lf 3244301)) (node (lf 29139004465157) (lf 104465887019174) (lf 69825364418639) (lf 3539287)) (node (lf 972865490711134344) (lf 17114325167) (lf 1007723) (lf 123155503644696)) (node (lf 99517413531813) (lf 1794243) (lf 8523833403) (lf 2031683))) (node (node (lf 92918464454789) (lf 11879702697) (lf 972895731106496662) (lf 3440925)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 17114587343) (lf 3506533)) (node (lf 10478020865789331144716) (lf 1614019) (lf 139104127393965) (lf 139648446742556)) (node (lf 96218610196615) (lf 15906611405) (lf 1153060609606910140) (lf 138552827412566))) (node (node (lf 96216999387271) (lf 3959857203) (lf 1117015867454570648) (lf 3424565)) (node (lf 10268893331) (lf 106115557138605) (lf 6913040483) (lf 3506547)) (node (lf 999903581619536014) (lf 954875284410613892) (lf 9372022478413690945710) (lf 123157382692916)) (node (lf 96768366002340) (lf 8781650092566125265038) (lf 141304359002361) (lf 16912449643)))) (node (node (node (lf 10000343173) (lf 12685025453) (lf 14295916691) (lf 3227907)) (node (lf 1220629) (lf 103366241173652) (lf 139103053717709) (lf 3342667)) (node (lf 1261025489527685140) (lf 106115691372719) (lf 13208364209916567371814) (lf 12886081552)) (node (lf 123705863938193) (lf 1477237857080344584) (lf 1859763) (lf 1572971))) (node (node (lf 11208417415) (lf 4228243471) (lf 990910679573102740) (lf 3211543)) (node (lf 83417800140907063963435012) (lf 855784546461073558) (lf 123710025162959) (lf 3375457)) (node (lf 10537361555) (lf 141300197728433) (lf 2056427) (lf 138548666662936)) (node (lf 125906229469349) (lf 5436448837) (lf 17114816731) (lf 17047249022))) (node (node (lf 15944059559941) (lf 106114751766697) (lf 136903762043093) (lf 3227941)) (node (lf 117110136283269) (lf 68723570860061) (lf 193520556818512) (lf 3424615)) (node (lf 8117288054694580748428) (lf 1613893) (lf 69826438291503) (lf 1573032)) (node (lf 127004935774343) (lf 7449747535) (lf 2089087) (lf 16644833376))) (node (node (lf 44531361882121) (lf 12550840499) (lf 6376087579) (lf 3408183)) (node (lf 12282175639) (lf 139101174472877) (lf 1876069) (lf 3219847)) (node (lf 53328528777241) (lf 6912925767) (lf 17248919729) (lf 12886392886)) (node (lf 96768365985928) (lf 6510223437) (lf 141304358969537) (lf 139654889193596))))) (node (node (node (node (lf 1597573) (lf 1532077) (lf 15101206733) (lf 141304224751841)) (node (lf 7674638256168252833928) (lf 837769598330101906) (lf 123709890978005) (lf 3211583)) (node (lf 12282159251) (lf 139100905906333) (lf 130307497435301) (lf 3506557)) (node (lf 12953329821) (lf 118211393151111) (lf 140753327751344) (lf 126456051843126))) (node (node (lf 13221666949) (lf 12684992653) (lf 186922681647172) (lf 3350935)) (node (lf 46732801122323) (lf 34638307680295) (lf 1826911) (lf 3490133)) (node (lf 119307817394327) (lf 17114341567) (lf 130857387704486) (lf 85772107743256)) (node (lf 303139) (lf 12175328519692063703106) (lf 2040024) (lf 14227767363))) (node (node (lf 1677795335) (lf 16040468655) (lf 1540282755446259734) (lf 3473689)) (node (lf 117108525670547) (lf 12685107379) (lf 17114603743) (lf 3514795)) (node (lf 14698111123) (lf 9445602264933595480224) (lf 16980484325) (lf 117658213859356)) (node (lf 1026915284316102788) (lf 7315496973) (lf 208915598884972) (lf 16644735060))) (node (node (lf 95117487743109) (lf 11879686289) (lf 136904298930389) (lf 3244331)) (node (lf 30238247673863) (lf 11658617006051033448476) (lf 193520556703776) (lf 3211631)) (node (lf 12819112087) (lf 6778560517) (lf 16040911055) (lf 2031784)) (node (lf 1035923583082487942) (lf 16040730831) (lf 14093884496544365527102) (lf 139653278580836)))) (node (node (node (lf 106662426886276) (lf 128655344124076) (lf 5839167571) (lf 17249018081)) (node (lf 82814444134824463330082835) (lf 11363464594523139899412) (lf 121510733455517) (lf 3408201)) (node (lf 14429642887) (lf 69823216705591) (lf 1062975421309026468) (lf 3408255)) (node (lf 15100813465) (lf 1035945575395639430) (lf 811091) (lf 1572931))) (node (node (lf 2617319431) (lf 1433647) (lf 186922681532436) (lf 3547567)) (node (lf 29138736029701) (lf 1396146124410372118) (lf 69825498701911) (lf 3424599)) (node (lf 720660063086346376) (lf 12819292335) (lf 893035) (lf 10201096216)) (node (lf 55528894341157) (lf 1925325) (lf 8389615707) (lf 15033983072))) (node (node (lf 92918464454791) (lf 16040452239) (lf 122609976533143) (lf 3277083)) (node (lf 117108525703317) (lf 16845889723) (lf 140202699579599) (lf 3391845)) (node (lf 33537319477269) (lf 581699) (lf 16980484269) (lf 10469859356)) (node (lf 56628540137479) (lf 14832738501) (lf 208915598770236) (lf 126458199326806))) (node (node (lf 918828891648401540) (lf 12953460881) (lf 1117015867454570708) (lf 3457327)) (node (lf 47832446984199) (lf 103916399665309) (lf 9445746397715736690848) (lf 3482023)) (node (lf 999887088542466190) (lf 117111747289221) (lf 16040714415) (lf 12886376500)) (node (lf 97318121824393) (lf 13893165199) (lf 1153061709118423230) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 7315365933) (lf 5839151123) (lf 3162371)) (node (lf 12013756563) (lf 11363464594523139899412) (lf 123709890928797) (lf 3195211)) (node (lf 18143619768341) (lf 106115691405495) (lf 61029808365607) (lf 85771570872336)) (node (lf 106113677893785) (lf 5436383241) (lf 2056403) (lf 15033958496))) (node (node (lf 11208302727) (lf 4228243495) (lf 990910679573217428) (lf 3490067)) (node (lf 46731190509573) (lf 104465887019158) (lf 123710025195735) (lf 3391835)) (node (lf 972865490711117960) (lf 9371810785588751548590) (lf 1941739) (lf 125354526933016)) (node (lf 95119098552453) (lf 1925339) (lf 17114833147) (lf 2031811))) (node (node (lf 92919001325701) (lf 106114751783057) (lf 999917878962077846) (lf 3490077)) (node (lf 99516339626117) (lf 1548349) (lf 9371954918371161194702) (lf 3539301)) (node (lf 10478020867438799912972) (lf 1630403) (lf 9298226494919463764140) (lf 1572899)) (node (lf 127005338443943) (lf 14832738445) (lf 1153060609606779068) (lf 139652339056726))) (node (node (lf 11745239183) (lf 3557187603) (lf 1117015867454554264) (lf 3506485)) (node (lf 100615582834835) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 999903581216882830) (lf 1026932878448541828) (lf 17248936173) (lf 16644472884)) (node (lf 792726454291169416) (lf 1712209) (lf 17249067261) (lf 17047576702)))) (node (node (node (lf 11074084997) (lf 15906250925) (lf 14698602707) (lf 3252619)) (node (lf 15944596496403) (lf 99517749035156) (lf 121510330736797) (lf 3375445)) (node (lf 1261021641035644936) (lf 12953575607) (lf 13208337187768711561254) (lf 116557896908816)) (node (lf 123708011454621) (lf 1477237857751449608) (lf 1728691) (lf 1925312))) (node (node (lf 13355901063) (lf 7449600047) (lf 1761367) (lf 3277079)) (node (lf 86321931657363) (lf 4228358203) (lf 140202833862871) (lf 3408225)) (node (lf 12550643867) (lf 141300197728417) (lf 1941613) (lf 11275567132)) (node (lf 125905424130181) (lf 7315529805) (lf 17114816699) (lf 117661971955796))) (node (node (lf 24740957921293) (lf 97318390276241) (lf 119311441764505) (lf 3211559)) (node (lf 7822122132367603810436) (lf 33538661785629) (lf 1585320401457250336) (lf 3457383)) (node (lf 8117414157133615939732) (lf 5704884293) (lf 69826438094895) (lf 1597608)) (node (lf 100617059360903) (lf 6375989319) (lf 1720444884832075870) (lf 138553498501216))) (node (node (lf 114908697059469) (lf 12148170899) (lf 8255135771) (lf 3424567)) (node (lf 14429659287) (lf 139101174472861) (lf 59930162520101) (lf 3375485)) (node (lf 53328528777233) (lf 5839052807) (lf 140753462198448) (lf 13087719478)) (node (lf 483373) (lf 6510223377) (lf 17249067233) (lf 483373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b023ffc37d0881 0xa8a322c6450df2 0x70606b81c10602 0xa8a400c27b056d) (w 0x178a401c0d70376 0x103c22148058b5a 0x884111815a900f 0x171c2c584268447)) (q (w 0xc6c192820e9013 0x202e2c585e28637 0x111a367c7030d9d 0x203632086310d56) (w 0x2cc149480f8242 0x1c34355481184e6 0x2056386867a9027 0x47415688178c82))) (q (q (w 0x206e059881984e6 0x1afc40ec7030e01 0x1384410c5c7103f 0x6ca412c5411047) (w 0x430b86190cb6 0x20a62ce8526904f 0x10dc2a3802706ed 0x106c2dc85d3086a)) (q (w 0x178c2c682ac9057 0x18ac31687110d02 0x110a416c6af0d66 0x9cc156482f8b22) (w 0x20ce2db85d29063 0x3a41ac40f0851 0x1c2a41bc0c101a2 0x3140ad48398e1a)))) (q (q (q (w 0x2ac149483b827a 0xc64191820e907b 0x20fe0c681348633 0x194a420c4f50a35) (w 0x17e42eb46538e06 0x1c3434f48438b6e 0x1e82423c6ab108b 0x1952424c7dd032a)) (q (w 0x55c425c6750df2 0x1bc42c9428f851e 0x17d43d146f18c62 0x18243d245f58bfa) (w 0x1a5a2fac5f50ffa 0x1c3435e484d8dfa 0x1394428c70b109f 0x215637c867490a7))) (q (q (w 0x4d40c7883f0f2d 0x1fec2fc87a090af 0x1ac242cc5f50ff2 0x19c236fc6df0dde) (w 0xc7c3c6485b902a 0x163c282485d864e 0x218619982b690bf 0x1afc431c7030d41)) (q (w 0x18a4339829490cb 0x213e42786aa90cf 0x1afc273486989be 0x1b12435c6a10c52) (w 0xb0c09d46c58d8e 0x21843be42c388fe 0x16b42ef447f8f4a 0x21be37c86a290db))))) (q (q (q (q (w 0x10b60ab842d0caa 0x1782438c58b0bbd 0x16dc2ea48738b5a 0x3c631e80f090eb) (w 0x83a271c47d09c5 0x3543a2463d836a 0x97410748778e82 0x8f411c82aa90f3)) (q (w 0x8f6135834a8473 0xa5243dc18302dd 0x3543e3487d84e6 0x151c2ed487f8eee) (w 0x220e2cc85d49103 0x1a6a32bc62d0cad 0x80c1d3866b0d76 0x221e0ec82b8910b))) (q (q (w 0x2226064827f0539 0xd0a445c0c9001d 0x6d4151488d84d6 0x224618682b6911f) (w 0xd22449c2f90bad 0x19b244ac18d064e 0xaea336c2030c4e 0x226618f889783b2)) (q (w 0x1dca44dc5bb041d 0x1dce43b80cd019e 0x83a43bc27b0539 0x1c0c339489d8436) (w 0x1ede3db800e913f 0x1a9c450c6c70ced 0x1b4c37786a49147 0x26a452c5050856)))) (q (q (q (w 0x76c29548a7827a 0x22ae0e982ba9153 0x10ba195c32b041d 0x1b1c353486b90d6) (w 0x22be18f82b6915b 0x1b62458c4c108ad 0x16cc2f148b38e1a 0x22de2cf82b8916b)) (q (w 0x80a45cc18d025d 0x6d40fe466b8cd6 0xbfc1a548bb84ba 0x19ec15748bd832e) (w 0x215438248bf8c62 0xb8c2e582931183 0x1be438248c38156 0x231e46085ca918b))) (q (q (w 0x1e4a445c0dd1115 0x90c1a048c98c22 0x17f43e548cb8492 0x32c09b48cd8f26) (w 0x120e24184d6919f 0x23460ba816d07d6 0xa4a2e0c5c10b41 0x213437348d38b22)) (q (w 0x1aba426c561074e 0x1be434848d58df2 0x13941cf86c10d23 0x1c4437c867e8d83) (w 0x235e37b861c8cff 0x168246cc0010cce 0xc0c10748db8b86 0x235c34c42f185e2)))))) (q (q (q (q (q (w 0x1cb246bc3a70002 0x172a46ec5a30c22 0x237e273881f903e 0xa7a31ec63d053d) (w 0x12bc22048e184f6 0x1a84381868e91c7 0x239e23885a691cb 0x1212474c4d9087e)) (q (w 0x83a475c1410922 0x9cc15548ed84fa 0xbcc183820e91df 0xc1e42885e285e7) (w 0x5d40b782cd066d 0x18963138624866f 0x7f2313c27f0135 0x15f60de850b0afa))) (q (q (w 0x9f42d082c90535 0x23c60fe8261041e 0xa741948221041d 0x23ce13d8801053e) (w 0x23d638986c509b9 0x1aca47bc8130dfd 0x23ee34088f98d8e 0x10a247ec281041d)) (q (w 0x16b42e548ff8172 0x240e18b83449203 0x1382482c3630f31 0xd5c1c5490790ca) (w 0x242e16b83469213 0x15fc1f185510771 0x1382486c3570b0a 0x213c270490f903e)))) (q (q (q (w 0x24461f5838a909f 0xaba489c5bf041d 0x9cc223891591f6 0x2466257891781d6) (w 0xc62325c62f0c95 0x61c1a5834905f6 0x24761b1842e9237 0x1d0248fc363084d)) (q (w 0x21bc3824921815a 0xd742e3842f1247 0x2496285850d0a7e 0x249e2e5858b0851) (w 0x18ac31687050d4e 0x2494c6750cee 0x204230ec61f0c3a 0x1a8c214461f85ae))) (q (q (w 0xa4c38285910c56 0x238a495c9290b96 0x24b62078429108e 0x15fc2c283cd0aad) (w 0x24c616b85ca925f 0x1bb22e0c41f0b81 0x14fc2c049338cda 0x1c1427385c707ee)) (q (w 0x1a8c314862b0d7e 0xd8c3c249358d42 0x24e61e185c6926f 0x24ee0f088fd056d) (w 0x168249ec27b0535 0x24ec140893f859e 0x1a0a49dc1e1041e 0x7bc47846838c5e))))) (q (q (q (q (w 0x9fc00741eb83d6 0x250614e880311e3 0x1dba4a1c1d7041d 0x18443ae49458c22) (w 0x5824a4c1db128f 0x18443be4161827e 0x21f6059887c9297 0x18ac33a894b128a)) (q (w 0x14fc0d685c70e0a 0x19d62d685090a1a 0x21f4317c62f0cf1 0x249421781ad0d52) (w 0xd742d689450166 0x80a33ac94b0cea 0x39c07181b111b2 0xaac157887d0622))) (q (q (w 0x18c4316867b0cee 0x2414217869f0d4e 0x1e643ab878f0f3a 0x24ac17082db0c22) (w 0x72c059894b04e6 0x252433a89450b5a 0x18b62d188dd0a42 0x143401083d106e9)) (q (w 0x251c0de857d0a16 0x168c212852106ae 0x17ec3b546758c5a 0x19ee49482928cf3) (w 0x17ec3d246a78b1a 0x252e2fd877a91b3 0x23624a6c1790681 0x168c33a894f8c22)))) (q (q (q (w 0xa24316894e8ceb 0x199c10149518b46 0x254e49184288ccf 0x20ec00749558b8e) (w 0x1d0c38e807f1006 0x5e40be8181066e 0x11240f58581126a 0x75c2d3844b089a)) (q (w 0x148c020835703b6 0x14fc3cf85dd0a42 0x1a8c31587050b8e 0x172c16b875d0b5a) (w 0x10bc351862b0e0a 0x1fe2d68611120a 0x83a0f5c699074d 0x1fc316433785d2))) (q (q (w 0x19d42d188dd129e 0xc04177820e80ff 0x75c225c9410893 0x18443cf8743128e) (w 0x168c02083570c5a 0x237403f80ad013a 0xa740dd88f08c57 0x11243a1462d8546)) (q (w 0x17ec3fb46758f3e 0x11242fd87548d33 0xb2431e46998d32 0x18b231ec53d0b32) (w 0x1041ab81d70d32 0x109c2c585ca8d33 0x18a631486a10e02 0x2b404e86990cf1))))))) (q (q (q (q (q (q (w 0x254403f862b1296 0x121203fc8dd0b46 0x16f426684858282 0x19e62fd85a28c57) (w 0x19ce33987030c85 0xa7234cc6cf0d1d 0x88414e46a1804a 0x1c0630285a28d47)) (q (w 0x191c349c6ef0d25 0x20ee05989208c8f 0x8b204bc097050d 0x191427348f180d2) (w 0x5f43a149218246 0x25062c685e2926b 0x24a5c8630c85 0x168a30bc6190c2e))) (q (q (w 0x253e3d186198c22 0x253a4a8c31f0681 0x1fe03f89578e02 0x13824acc8cb03c9) (w 0x2454222495b82fa 0x257e070844692bb 0x472489c53d1225 0x10a24b0c4291296)) (q (w 0x136447349639296 0x1fe03f842512cb 0x1112225c44b03c9 0x10a434f86310d56) (w 0x259e0ed875c8c63 0x238a4b4c1db0ed5 0x139a4b5c4af109e 0x25b6091842f072e)))) (q (q (q (w 0x238a4b7c5b70bd9 0x1240914971881e 0x1dbc48c879492e7 0x8400749198efa) (w 0x7f42cf827f0876 0x18b40da821d053e 0x107400749759116 0x222c14f85a10376)) (q (w 0x112c252897511da 0xe2c1d483b10766 0x18b42d3863d08ba 0x222c29081db03ae) (w 0x138231ec3570082 0x251c2d1488b8d7a 0x1c0426c863d11db 0x251e1b9850c8c7b))) (q (q (w 0x222a4bac5910889 0x23242d1497782fa 0x18f603f863d1193 0x23224bcc0af0245) (w 0x11742d3407f80fe 0x57a03fc07f12f7 0x184448c497d827a 0x23740e5837900fe)) (q (w 0x1a4041407f8c7a 0x192445082928c7b 0x1fc46c48a1823a 0xc7c468407f8c22) (w 0x21a6434844691b3 0x20a48cc6470241 0x252403f497f84ce 0x81c2f485c280ff))))) (q (q (q (q (w 0x165c29e893b056e 0xa0c2d0453d8b32 0x31c45345e9883a 0x24ee4b3877c914f) (w 0x169a03fc07f0b45 0x259e03f894988d6 0x1a3204cc0990845 0x11942d349818e1a)) (q (w 0x16824c2c07f1307 0x260c1c549878846 0x262e0a0815e9313 0x263638086110f45) (w 0x19ea4c7c6110f49 0x261a33dc2e30172 0x21ec468813d0562 0x1d8a4c3c3570306))) (q (q (w 0x1fc0ed85a708ca 0x170c04c85a08ec7 0x23440b782cd012e 0x6343ca409786ae) (w 0xe2c1d883ef012e 0x1041ab84650fa2 0x109414485c509b2 0x12bc3b180998b4e)) (q (w 0x255c03f8521094e 0x260c4888098859b 0x24ca04cc04106ae 0x8fc2c985610356) (w 0x85c16d828b07ba 0x13742ef88050a5e 0x1c4437a85c70b96 0x1be436386ff0d7a)))) (q (q (q (w 0x1aac35786b30e1a 0x16b42078971125a 0x170c3b180988b87 0x14841bc8513059a) (w 0x1e4a04cc95700fe 0xb8c487817911b2 0xfbc29e89870e8a 0x11941c583b107d6)) (q (w 0x1041ab89490b4e 0x171403f84d90a42 0x6343c942cd92ae 0xe2c1d883ef012e) (w 0x25242d387c508ca 0xa2426c804106ae 0x1041ab89888a7b 0x1484166853d07d6))) (q (q (w 0x255c2d685c500fe 0x106422942cd8132 0x259c4c187be8a7b 0x1fc04c82cd095e) (w 0xa1e14388da8133 0xb3616982d10b41 0xb340b982cb127d 0x3f407a8423050e)) (q (w 0x49c1c583b107de 0xd5c4b385a708ca 0x171403f85210082 0x49e04c828912ae) (w 0x1041ab844f1221 0xecc07f838a850f 0xd5c04c8287024e 0x137204cc07f0082)))))) (q (q (q (q (q (w 0x60c04b412787fa 0x257433d80e10eaa 0xa242e283790396 0x1f2c3eb840f0fee) (w 0x25a426c878d04e6 0xe2c1d883eb07de 0x2644a485a708ca 0x1fc290804106ae)) (q (w 0x4f40b7409792ae 0x25e2fd80968133 0x5d40b980f50291 0x25e04b8944850f) (w 0xc7c19c862d03c9 0xb2e02083570492 0x52417b88cb0895 0x2412166c423059a))) (q (q (w 0xa74284827b12b2 0xb5c29f835d0c5a 0x1a7c2e585c7084e 0x1aac0bc870d0dfe) (w 0x263c2d688e312d6 0x10441b8379081e 0x3d416642d186ae 0x634165817302ea)) (q (w 0xb2e1ab8041106e 0xa74166c2f5066d 0x1e54165827b03c2 0x20dc4a4852105a2) (w 0xfbc1f583b10766 0xd5c03f80970716 0xb2e4ab8041130a 0xb2a168c2210611)))) (q (q (q (w 0x63446542cb8bf6 0x18b414e827b03ca 0x7961ab8041106e 0xba419f8339050d) (w 0xb2c3c981e505ee 0xfbc1f583b11292 0xd5c03f80970716 0x243a03fc041130a)) (q (w 0x1fc2d1409782fe 0x79642d829280ff 0x13a2143c46d0b4d 0x184c3d242cb87c6) (w 0xb4e2d1807f0fc2 0xcde2e78923084d 0xb4a19cc4190871 0xada169c5a30bf6))) (q (q (w 0x248c2e5438b81fa 0xec617180b9106a 0x108e2c283cd0afd 0xd241a282570599) (w 0x113e23385a48897 0xd141a582630635 0x148623085a489d3 0x17542cc821b0535)) (q (w 0x252c08d421b843e 0x173e37c87108b87 0x14a2316c60f0b45 0x23941d046ab89f2) (w 0x148630985208d5f 0x1ace2e488c50da1 0x1a8613d86a11279 0x1fea368c0e10235))))) (q (q (q (q (w 0x1c3630185cb0b5a 0x1d8e40388470851 0xbae17582fb041d 0x172a3e8c9630235) (w 0x1f862d687d792a6 0xd2a3fbc0e108fd 0x191c08d4837833e 0x10415c4647873e)) (q (w 0x943db485b807e 0x9ec14e893d0122 0x1a6634c839c918b 0x232e2ad855d1109) (w 0x18c2468c4f90a4d 0xd22318c40f06fa 0xc7417548d984b2 0x240a46dc3490696))) (q (q (w 0x99412c820f05d6 0x248c2e648e591b6 0x173e2e786dc9207 0xc62385c8450e15) (w 0x21161a2834b04ca 0x13ba488c4c109dd 0x109a499c401097a 0x1bbc3694945908e)) (q (w 0x4d400e81328da7 0x16a630785a892a7 0xa7c14e82c505a1 0xc64121834885a3) (w 0xc624acc2f5059a 0x25761a2834b04c6 0xc6412b807704a1 0x257417a82cd12b2)))) (q (q (q (w 0xc74132820e92b3 0x258e1a2834b062e 0x14f24b3c3210569 0x151c2ea496988b6) (w 0x2276122889c92d7 0x171a4c2c09d0851 0x16542f649879246 0x26462ce829a9313)) (q (w 0x24c9c59d053d 0xc341a246258c4a 0x78c15c499585ae 0x26660398084932f) (w 0xc22195c3310655 0x71414f499b8416 0x200412482b8933b 0x13d428e499f84f6))) (q (q (w 0x1a8e351829e9343 0x147a4d1c32b1001 0x23ca4d2c37d09ea 0xc8440048f3933e) (w 0x26a648985ec934f 0xd222e1c5c3085d 0xe724d5c1950632 0x1b7236cc6d91302)) (q (w 0xbb410746dd8df2 0x13e429246f985fa 0x1d8e20787629303 0x244a4d6c31f0575) (w 0x26be2f885ef0ada 0x26c617a82650695 0x17ba4d9c5950a1d 0xcb6489820f065a)))))))) (q (q (q (q (q (q (q (w 0x15d2489c3630fc9 0xd5c1c645758a72 0x13ee1ad84fa871b 0xdda1bac35506e9) (w 0xd5c1c7437786aa 0x155e29b8556871f 0x7422a2c52f0a89 0x14c42b141a98352)) (q (w 0x1586298856083a3 0x6ca27bc53309ed 0x43444c41b3834e 0x226629689a48ac7) (w 0x86a4d2c607089d 0x824486421b8606 0x1fde07587f68413 0x20aa486c19112b9))) (q (q (w 0x184c386482b876a 0x232e29888ca8e1b 0x209a4acc19112b1 0x188c00041a7834e) (w 0x186e30d80008c47 0x23a000c6210001 0x198c101408f8c6e 0x18de33282028c43)) (q (w 0x902101c6690405 0x1a541d342418cde 0x199634b83a68cc7 0xe9a334c69b074d) (w 0x1adc24043a78d3a 0x120635c84808cdf 0x13da34ac6cb09ed 0x1bcc2c944f78d9a)))) (q (q (q (w 0x164e37a85928d2f 0x1a5a337c7030cdd 0x1bbc12046978e06 0x192636386488483) (w 0x1202047c6c7011d 0x1a2c32c44818d8e 0x188637d86208cb3 0x186a331c6fb0cc5)) (q (w 0x1bf431b461b8dfa 0x199637e86648c6f 0x197231dc6f70c75 0x1bdc34a465d8dee) (w 0x637580008d17 0x188a101c6eb0405 0x1aec33446238d76 0xd661ac800e8cd3))) (q (q (w 0x3a1aac355001d 0xd6c007435786ae 0xeae1d5800e86b7 0x3a1dac3b5001d) (w 0x1ec400746958ebe 0x1a763d4800e8d37 0x3a35bc791001d 0x1ef400746b98f72)) (q (w 0x1b1e3bf800e8d77 0x3a365c7b3001d 0x1dc400746cd8f5e 0x3600683b8801f) (w 0xee2003c0070771 0x6ac27b400b8016 0x6ae0d5868a8773 0x1ada27bc3ad1055))))) (q (q (q (q (w 0x71a345c10101ee 0x71e14f86a3003e 0x1c005800d0f6d 0x76c29446eb8fe6) (w 0x1bce34182ac8ddf 0xc2414e46f58e2a 0x1bde2cc85bf0d46 0xada37dc27f053d)) (q (w 0xdfc30e46fd8656 0x1c0e2218447082e 0x3a3afc1bb053d 0xd223b8c10101ee) (w 0xc741a4477f864a 0x1ea6012829a8f23 0x1ebe209841111ad 0x21aa3d8c0ad085d))) (q (q (w 0x252c21747b3815a 0x2b43dec1230f73 0xa8c0d68504904f 0x10bc213809d0b1e) (w 0x226a415c8630d9e 0x226e2ed85d7043e 0x17ba353c6a71255 0x95c10748d78b6e)) (q (w 0x38c30e426384c6 0x257618683409257 0x37a45ac4ab1169 0x107c47549b5804e) (w 0x26a475c5b90996 0x9fc4dbc4210212 0x1c8a4dcc0c5027a 0x18fa4ddc7f304c6)))) (q (q (q (w 0x1382079c0f30002 0x9e4156463f90a2 0x44445749bd81c6 0x27063c4827b137f) (w 0x10a24e1c4ab09c1 0x1af443188391016 0x1baa4e2c4e10d7e 0xc9c46b49c78992)) (q (w 0x1d0a4e4c5f909a6 0x1baa4e5c71d030a 0x188a4e6c4d10996 0x3435b49cf813e) (w 0xaaa4e8c0070016 0xc9c1a342ab8b1a 0x2756034808093a7 0x39c49549d780e6))) (q (q (w 0xb9e34282e69257 0xafc18a82030d11 0xc5629a85c68407 0xb742d8c5b10b95) (w 0x42408787b68d0b 0x8cc11a85e08d13 0xd441a68426846b 0x276e0c389d293b3)) (q (w 0x8cc11882ab0469 0x8ce30089d28463 0x26ba11ac33311ad 0xc52155c34305ea) (w 0x61c11943158a5e 0x277626987a493a7 0x1eba4efc0330a3d 0x2764214842f06d2)))))) (q (q (q (q (q (w 0x278617c887693b3 0x16124efc03113bd 0x13d428049e38aca 0x279e17c893c93cb) (w 0x27a629a85310bbd 0x277a4f5c5650be1 0xf742ef49df89ea 0xd521eec4b109ca)) (q (w 0xffc1d049ed8052 0x26660c889988743 0x27424f7c30d0bc5 0x1ba42b049d18f3e) (w 0x14bc29985008dd3 0x10e41e784a493e3 0xc0c2a7887493e7 0x1e420280828607))) (q (q (w 0x159c1c283f493eb 0xfd62688079080a 0x1b8e33486e30a89 0x149a4fbc6ed0ac1) (w 0x115a4fcc56903c2 0x26ba4fdc689139a 0x26a24fec6010636 0x180413282590636)) (q (w 0x27fe1b3839c9353 0x28061378191068d 0xdda501c3110cd5 0x281621b8439079e) (w 0x2012002c0050192 0x15a4295463f8c7e 0x28262d6890e940f 0x15942f585950a4d)))) (q (q (q (w 0x16542924a0b8bf6 0x282c2b2807f0bd6 0xcd44d74a0b8bf6 0x12c42558668935f) (w 0x12c425581ea8cd3 0x132c26889d0941b 0x112c12682cc941f 0x25660c8890d12b2)) (q (w 0x28461328259041d 0x1392181c3030635 0x17b2509c1230c8a 0x18a250ac90f0b56) (w 0xa8a415c82b05ae 0x256438f4a1785ee 0x14ec27d49598f8a 0x14ee3d4829c89f7))) (q (q (w 0x177a3d4c42106b1 0x20ca50cc4e110a2 0xa72419c54d093a 0x20250dc0db0892) (w 0x129c50a4a1d80e6 0xbd416689fd0ada 0xe8250ac34305ae 0x150428043a18096)) (q (w 0xf441bb436186c2 0x15041b488088a03 0xaba404c81d10c6 0x199c311892b039e) (w 0x19435b4a1f8cd6 0x2886042808700e6 0x288e02780550d6d 0x20a0e8c6e703a1))))) (q (q (q (q (w 0xad2373c0850036 0x2c42174a2583a6 0x156428e4a2786d6 0x172c2d585890be6) (w 0x149416985269453 0xfb41c642d38bba 0x28b623285a49457 0x604272c3ff09c9)) (q (w 0x21400d8070945f 0x151c2e9401b8106 0x1be4508879080e3 0x26a24b1c96305da) (w 0x15242c349a98aca 0x28ce2fe85a49463 0x138435e88130885 0xb8c2c5890e946b))) (q (q (w 0x138435f886311fe 0x28e62fc896e946f 0x4da4b1c60b12c5 0x1dc0b6405380a6) (w 0x28f630485a49477 0x169251fc813100d 0x22dc22a4a418c0a 0xfac1c64a43820a)) (q (w 0x4d21f5c45508a6 0x136026818b01f6 0x29164d8831b0689 0x291e0998035026d) (w 0x2926487858b1469 0x1ffa525c6011129 0x142a4a2c363128a 0x1372526c54b0386)))) (q (q (q (w 0x1fc2934a4f8d7a 0x78c355407f8a4a 0x14fc1fb85828d57 0x294e1b187b094a3) (w 0x210a52ac37d088d 0x138252bc2ff0942 0xc1e2ea85ab060e 0x189252cc4f900fd)) (q (w 0xe9c38180e501d2 0x1b7c28d4a5b83d6 0x91c1754a5d888e 0x61c19383450be2) (w 0xd8c45242479236 0x297e27a852d114b 0x176a51fca3f0c81 0x173c2f04a61892a))) (q (q (w 0x298e06b899c8b9f 0x299625484151469 0x209a533c2730525 0x1ee408e482782fa) (w 0x29a6056817d0f73 0x27b2535c17d09cd 0x10ec151829d04fe 0x29be451829294db)) (q (w 0x5d2538c56d0be1 0x102c276424f849e 0x29d6319806294e7 0x17aa53bc1bd0545) (w 0x12f41654a798aca 0x15ac26185f08597 0x29ee17f85da8987 0x4ca53ec26b1129))))))) (q (q (q (q (q (q (w 0x63409b4a7f831a 0x2a0e26385f09503 0x13562b584d50be1 0x25c2379c6f30d69) (w 0x109c3d5869f1026 0xd341a8834f08ca 0x2a1620184ee8f57 0xd1236bc62f0dad)) (q (w 0x68c0994a87831a 0x11742294a8988da 0x62c02c812e9517 0x27ce4f984368317) (w 0x13b2546c5fd0b45 0xfc2294a8f833e 0xe1c22b4a9188a2 0x11745484387821e))) (q (q (w 0x43c22c4a938832 0x2a5e23085a8952b 0x1e3a54cc5470a15 0x12c0904a9b8c22) (w 0x2a7e02881fa953b 0xa4a550c3190681 0x165c5484aa385c6 0x2a9e07d812e954b)) (q (w 0x13b2551c2731545 0x9241a44aa9898e 0x13e42864aab83ea 0x224e3068892955b) (w 0xf3421a85970ba5 0x2a6c2d145d38792 0x2abe219829e9537 0x1024558c06b010d)))) (q (q (q (w 0x2ad61c684509567 0x114a54dca9b0f69 0x19e43dd441f883e 0x25243d385a70f56) (w 0xa1c3d647a78f6a 0xae23d3c7b50f4e 0x63c09947ab83b6 0xdc01c8a428f5b)) (q (w 0x6f4060829e8f77 0x2ade0de88e09487 0xaba219c4330a19 0x3434e4ab9905e) (w 0x1f163e2800b000e 0x115c22983890f51 0x6f413e829a88a7 0x21e612988788f53))) (q (q (w 0x2aee0eb825503f5 0x2af618783111109 0x189a55fc4f90ddd 0xab2313c41d0192) (w 0x204c40a80eb105e 0x2b0e07e82ba9583 0x76012801d03e5 0x2b162d682e30b95)) (q (w 0x1162563c2e10b95 0x2b2603d838507e6 0x111a565c46f0265 0x2b361be88990dbe) (w 0x2672567c30d0c7d 0x87400e4ad181a2 0x2b5618e8a2495a7 0x1d7a56bc37d0a3d))))) (q (q (q (q (w 0x44c443475f81ba 0x28563008a14910f 0x110a468c1e111a1 0x2454221487190e2) (w 0x2b662b2896e922b 0xdd233fc67f0bc1 0x2b760108adb87a2 0x1d5a56fc09d1249)) (q (w 0x68c1a447578c32 0x16b425785de95c3 0x16e03b805a95c7 0x24ba503c1d7140d) (w 0x2a82572c6010aca 0xba43d44aa1831a 0x2b9e0bd81228f53 0x26c4166831b11b1))) (q (q (w 0xfb448448d9948a 0x1440974a458a4e 0x18442d24ae98202 0x15c0db81fc95d7) (w 0xb4e2b282d295db 0x1be2577c5970875 0xf942784af18ada 0x2bd602b813695e7)) (q (w 0x15d23abc7570eb1 0xf9e2bf858707ce 0x1cba014c02906e9 0xd4c0d5472f8f4e) (w 0xd4e1a983b88357 0x2b621dcc4191515 0xf2c2e947598bee 0x13de24684f68ba7)))) (q (q (q (w 0x236237bc5b70ded 0x180418147a78c02 0x23661298aaa8607 0x28823d9c17d0f65) (w 0x9fc5214a21830a 0x1620e80049487 0x273a4f3c1b513cd 0x1df24e7c7570152)) (q (w 0x232c0d54a8b8222 0x85c11f82bf0cce 0xc542e388050bbe 0x207434b866f0e26) (w 0x22c40386ad11f2 0x103c54d827901da 0xafc333408b8eae 0x20142ef8217047e))) (q (q (w 0x207438983150b8e 0x3bc22286ad11f2 0x18e431d861706fe 0x280a0d5c7571536) (w 0x171c4028217057e 0x23e440e8713062a 0x199a31cc7570d5a 0x1bfc4f485c7042e)) (q (w 0xc4434b86f10e1e 0x18ee3ab82a9057e 0xe9c05e814d0901 0x207434b83150516) (w 0x18ec2f1870f0e26 0x11041bd837d06a6 0x187431186250c72 0x6ac54d80ef01d6)))))) (q (q (q (q (q (w 0x1b842a240bd8eae 0x85c15f83110c42 0x1c4c18a85c7100a 0x201c35688f9103a) (w 0xd8c207808b017a 0x22e3ab835f06ca 0xaa431283530de1 0x20141bf837d01da)) (q (w 0x204c41c84410886 0x10a205ec7571536 0x1bfc34f85cb0116 0x103c1b18365017a) (w 0x85c33689f68117 0xdec1be82bf0622 0x177c4f485c70b96 0x20e43838441100a))) (q (q (w 0x109c34f88ad1026 0x22e3ab840f0116 0x109a05ec1b10529 0x53620783630d5e) (w 0x176a0d5c5ff14e5 0x204c55c428b87a2 0x1b5c28242a9902a 0x11cc2754315852a)) (q (w 0x120651f811c86a7 0x18c231cc0d10d15 0x16443eb463b81d6 0x1441ac458d8b1a) (w 0x71e2cf801f038e 0x13d428dc37d0a35 0x1abe1be84448cdf 0x20744318939084d)))) (q (q (q (w 0x14e06880528daf 0x1f5e07c80c10265 0x4da49cc0e11599 0x2a024f4c4690346) (w 0x21e2501c0d500ae 0x7f251fc3490fe6 0x28fe0dd8a3f067a 0x7ca539c7f30631)) (q (w 0x14e416688790496 0x29cc13e8a3e8a73 0x6ec15182f50ebe 0x15c501846b031a) (w 0x129421d475f81aa 0xeac1da8355094b 0xbe407d80f50757 0xed606a875f05ee))) (q (q (w 0xed420e80fb06b1 0x14445c43b58ebe 0x6f414f859f0756 0xbe43af80d51486) (w 0x160a501c3b505ee 0xebc1d98537081a 0xcfc0f981d5059a 0x4bc29c81a10676)) (q (w 0x167c13f83ab00a2 0xbe43af80d5053e 0x1fca0d0c2f705d2 0x35445c43af88d6) (w 0x71c1d543b3876a 0xddc25241c781aa 0x160426b824e86ef 0xf541e5824f8c02))))) (q (q (q (q (w 0x93a1eac3a90692 0xf5421d83d10792 0xc641a483770752 0x71c20e8627028e) (w 0x21e41d9812d00a2 0x280c0d083af059a 0xbe417482f7076a 0x117c3af80d505ea)) (q (w 0x8341298aa0825b 0x35409682a3036a 0x51c3f9820e828f 0xa8c0da829d04fa) (w 0x4b623580d5025a 0x71a0a3c1d503e5 0xbe43af81fb153e 0x4da0d0c1bd05ee))) (q (q (w 0x6820e3c33b03e2 0x4b40e381bd000a 0x51c10741a181aa 0xeac1db805110f2) (w 0xbdc2cf827f13e6 0xa7c17a82f905d2 0x4b43af80d50546 0x3540f68a80828f)) (q (w 0x291a0e3c147025a 0x9fc21c8355031a 0x1d7c06a829d0b3e 0x51c0e381a1025a) (w 0x51e57984ea825b 0x686203849909d9 0x185a0e3c7571195 0x1d5c00041f18eae)))) (q (q (q (w 0x8363ab861a8003 0x1892127c7570f5d 0x1d5c30e433b8eae 0xeae3ab862286ef) (w 0x19b21d7c7570cd5 0x1d5c33343b38eae 0xede3ab8620876b 0x1c0a1eac7570c6d)) (q (w 0x1d5c4ec44a58eae 0x3ce3ab80f28a6f 0x80a29cc7571109 0x1d5c49542038eae) (w 0x186e3ab8a1e8c2f 0x2af230ec75714b5 0x117c3e946218eae 0x11ac39946238e76))) (q (q (w 0x7ea311c62308ba 0x1cc2312c05103b2 0x1eda313c7bf08ca 0x6a2065c0bf0196) (w 0x189a31bc3ab0cc2 0x15d42c046278c46 0x199e27a88a48cc3 0xe9a240c0eb0901)) (q (w 0xbac41b466b8676 0xc4433f88ee8cdb 0x161a33fc1cd0aba 0xf3c14547038a8e) (w 0x1cce5788a388517 0x7d23abc5410a71 0x1d123afc1fb003e 0x14aa3d7c0b30156))))))))) (q (q (q (q (q (q (q (q (w 0x41429e48379286 0x114c1c684568a7b 0x3c610680f0910b 0xadc452c1d311f9) (w 0x229437e48b98576 0xd7c33546fd8576 0x9cc07582ac914b 0x23f601c89089197)) (q (w 0xae2495c3891529 0x12bc04549d9820a 0x24409b49f38b5a 0x192c08f4a03826a) (w 0x27a606989e8943f 0x111a51fc0d3026d 0xde44af4a4781d6 0x9c1ba495f857a))) (q (q (w 0x1a5e20b869694b7 0x4ba539c13902e1 0x41415d4a8181fe 0x2a7e11f8538952b) (w 0x204c41c880b0ffd 0x16be2d785c69557 0x79a55cc8130d5d 0x1fca0f3c03703de)) (q (w 0x7be3cf86110b46 0x1b743ff858f0a35 0x12bc571871111aa 0x1e7e25784dc8a37) (w 0x1bd6416882f0de9 0x171c416c923123d 0xee01d838c905f 0xa4a491c31f0691)))) (q (q (q (w 0x12bc5234abd85ae 0x12c42ad85de948f 0x1054259844095b3 0xedc3704af186fa) (w 0xa0c08388a695e7 0x105c1bb441d883a 0x394074833a914f 0x6a41ea865e81cb)) (q (w 0x2bde20786d681d3 0x58a56bc1cb15ad 0x3345654af98046 0x8dc11f851c95f7) (w 0x2bf601083748a3b 0x6ca42fc36310bd 0x2ec1bb4aff86c6 0x7be0f787f29603))) (q (q (w 0x47a0d5c4c70355 0x103c21584450722 0x10ae0e286948723 0xd3c072837b074d) (w 0x2c0e0f185288fe7 0x27be2d589ef056d 0xadc18b831d041d 0x14cc3784b0583de)) (q (w 0xd7c1d345338a6a 0x16ce2d983a68a6b 0x2602021c0730085 0x7bc1954b078aca) (w 0x14d629a84268657 0x149a047c0ed011d 0x17ba076c4f90aca 0x7bc18d4b098642))))) (q (q (q (q (w 0x83e0f7820e8637 0x23ca18cc1ef0631 0x7bc48d48f383de 0x24be0f7892e9237) (w 0x1122179c1ef05e5 0x7bc166444983de 0xbae0f782ea859b 0x211246dc1ef11b5)) (q (w 0x7bc44e484583de 0x24360f7890c913b 0x1be24d5c1ef1355 0x7bc17846f983de) (w 0xcb60f7832c85e3 0x112a4d1c1ef1345 0x7bc003444b83de 0x13a60f784e8800f))) (q (q (w 0x98a44dc1ef1135 0x7bc005426383de 0x360f7800c8017 0x286a4fec1ef13f9) (w 0x7bc50a4a1b83de 0x28460f78a10942b 0xc0a3d3c1ef0f4d 0x7bc4d4430383de)) (q (w 0x258e0f789629353 0x91a472c1ef11c9 0x7bc43c424783de 0x2a860f78aa090f3) (w 0x22e2572c1ef15c9 0x7bc33648b983de 0x20de0f788368cdb 0x1cca4a1c1ef1285)))) (q (q (q (w 0x7bc37e473383de 0x1cbc04480f083df 0x3c608682ba8113 0x1c5a173c3b705cd) (w 0x1bf64e58191030e 0xd241a282e910f1 0x8f238bc3270c06 0x26aa4e5c2f7033e)) (q (w 0x2c2e30a826b1362 0xd2c586c2f50635 0xc6c1a24b0f8692 0x2c3c129825d059a) (w 0x211e42386ae961f 0x2c460c381950e91 0xbaa589c1d30599 0x9ac2f889d30ada))) (q (q (w 0x142a58ac3270c02 0xb3258bc1b90a96 0xd2246cc1bd11b2 0x29dc16688790646) (w 0x16642f74b198f52 0x218607e833310c2 0x2c6e18c88790681 0x1a5258ec3031119)) (q (w 0xd2258fc007001a 0x17e458e4b2190f2 0xbe411e4b1d85f2 0xd1418b88789647) (w 0x21e43c84b258696 0x1e4659282ed0df2 0xb52593c33514e1 0x7bc107828102ca)))))) (q (q (q (q (q (w 0x1cd4059877482cb 0x3bc1bf844483df 0xb5627a850481df 0x20ec39380b90e51) (w 0x60c0c787488e6b 0x20ee0de8aac8e93 0xc0433a832b1449 0x1dc040430184f6)) (q (w 0x225e08088968ceb 0x2ca612a8261041d 0x24f2595c13f041d 0x6d45824b2d837a) (w 0xcbc194820e965f 0x94c12e81648653 0x2220b2c3210686 0x12444e840898176))) (q (q (w 0x27460c18afa8923 0x23ba57dc1b51279 0x217415b4b318352 0x2c7a3fbc0e10fee) (w 0xc5c107485d8016 0x2c7e13d87aa862f 0x13820d4c2370351 0x2c6a08bc4af022e)) (q (w 0x57e0af813f827e 0xd041eb826900dd 0x4fc18c815f02b6 0x57e3068b22827f) (w 0x1e421ebc1d901e1 0x272a58dc60d032a 0xcec29a49cb8c2a 0x14d60288aa68677)))) (q (q (q (w 0x29605b80a50675 0x4bc0e981db03cd 0xc7c07e8ac30682 0xd2c12e8318816f) (w 0x21e44d541e7950e 0x2a1e17e82ed0677 0x229218bc31d062d 0x7e218ec34d06ca)) (q (w 0x1d24097434d83ba 0xa42452c09d0172 0x18544724215842a 0x6ce10981b28523) (w 0x2c9446d825305d5 0x23fc17189028427 0x1eb607e87ac91cb 0x1a8c22483291449))) (q (q (w 0x1eda481c27b053a 0x2262553c10d020e 0x1dda36fc6af0dbe 0x29142944ac38c5a) (w 0x1d44056873a948b 0x2c9638087789647 0x23e43628117100d 0xad458986b6822f)) (q (w 0x9ec0868329020e 0x1a8c0dd88f31627 0x9ec04e88e1053a 0x61c309821291e7) (w 0x2cce25787750427 0x2c1412e861111b5 0x4bc02b800f0506 0x3e0cb8ae901fa))))) (q (q (q (q (w 0x8fc10bc21705cd 0x21b42e585c7057e 0x28f246dc5ad100a 0x1c4c46d877908e2) (w 0x84c3ba81170e0e 0x52c599800f0e52 0x1dbc04e843f084a 0x1dd407e8a88801f)) (q (w 0x2bd43b84213895e 0x1dc6544846d0346 0x2dc38d82d7012d 0x2742d6818b031a) (w 0x1dc43ba8b2501fa 0x3c3a087350426 0x27447987770ede 0xbdc18087a4801f))) (q (q (w 0x1a2c39640978296 0x1e943a189a3015a 0x84e56a82cc816f 0x1a8c0dd8097016e) (w 0x27413d88e1053a 0x1dec546876e812f 0x3c04b8777016f 0xca42248afa801f)) (q (w 0x1c1c5144097865e 0x1a7c45684a71166 0xbc43fc84290ec6 0x1fac29d840f05ae) (w 0xad40e581d303b6 0x38404880df0666 0xad2180c27b084a 0x9ec22481d3012e)))) (q (q (q (w 0x76c33386ca8a77 0x434194869b056a 0x6d413d81ad081e 0x35c29d893d165a) (w 0x14ee0078903018a 0x25e29d80971001 0x14ee1598ad30651 0x37a333c62d0fbd)) (q (w 0x1a2e04880030202 0xb4614e82f105a1 0x74c2d689670ff5 0x9ec16b82cd0b96) (w 0x10a4456870710ee 0x2c2a365c9e10ff2 0x1d8c25787dd1092 0x1edc06883010ff6))) (q (q (w 0x109407080910d16 0xc0620787a10d96 0xbd416683171155 0x1a2c597893c8d17) (w 0x9ec3d083010d17 0x1a8c0dd8b128603 0x1b2e13d88e1053a 0xad40ed86310f35)) (q (w 0x24406f86a10a76 0x9ec21286cb0c72 0xc5c512453b81c2 0x9ec14e86a3059a) (w 0x84e13d82128c73 0x1a8406f81250b4d 0x14ec31c80910426 0x11fa092c301084a))))))) (q (q (q (q (q (q (w 0x22b438385cb0b5a 0xb5c17887a30852 0x24fc1074301881e 0x1adc0da84fb0126) (w 0xc04350893d165a 0x200458f82a505a2 0x9ec15c81d9133e 0x9ec04b81250d16)) (q (w 0x12bc3b1400f801e 0x49612a875e812f 0x83c13088fd03f5 0x20a4377824d07da) (w 0xae4140859d0576 0xc06380877685a3 0x11fe2c484f31249 0x18643bb453b8a3e))) (q (q (w 0x3e00785898ede 0x72c0eb86df0fd5 0x15c224825503e6 0x3ec3db81bb1006) (w 0x1c8a31cc0e101ea 0x3ec3db468b8096 0x53c46d46a181ea 0x23e440e87130b96)) (q (w 0x1d8c4038a350d5a 0x53e2d6840f095e 0xbdc401888f027d 0x1a8e2b48526827f) (w 0x13d41be86990a09 0x6b40f686a30fd6 0x166c14e829f0892 0x1edc13f813d0136)))) (q (q (q (w 0x14d4097804500ae 0x122c37541ed819a 0x13ac0d084010917 0x65458541a189de) (w 0x13bc4f987dc89df 0x13be00787890f42 0x11cc34cc5ff0341 0x10940c484c70c72)) (q (w 0x13bc3fd843f081e 0xd8c0cc81ec8c73 0x624263869883db 0x7b4212843f08e6) (w 0x7b627786390ff6 0x201c2538b150f41 0xd8c41586ad01c2 0x1a6613487228c73))) (q (q (w 0x61c39d83410742 0xbdc3ee89d1064e 0x20ac34786390f42 0x18e621f842506c6) (w 0x18e2365c25503f9 0x7b627787fb03da 0x13643d088490e2d 0x20fa31cc4ef0ff6)) (q (w 0x1cec02280530d42 0x5fc0be814d0e46 0x2852029c17909b6 0x1ab4403805304d6) (w 0x109423783631056 0x14e19387dd087e 0x536300826b0555 0x20fa029c0530ea1))))) (q (q (q (q (w 0x3443db805108de 0x1cec0c68acb0182 0x109402980e101d6 0x7b431c87a1087e) (w 0x3c3c484ef0ff6 0x7b626286ea80a7 0x247a155c0510f6d 0x57a26dc40f108e)) (q (w 0x57e3d087dd1092 0x8f425781791469 0x103c58e860b0ff6 0x60439144ef85f2) (w 0x2c8c0bc813e8c73 0x103c3b18a35013a 0x13be27787a08dbf 0x79a0afc7f902be))) (q (q (w 0x3ac39d818d0c16 0x1fe43d082f902be 0x14e007878900a6 0xe4238dc0370f6d) (w 0x218c324874191f2 0x1faa3b7c67d0d02 0x204c1a6844506fa 0x26143db869f00a2)) (q (w 0x15c3db477181a2 0x4fa3bdc535025e 0x3bc05247df819a 0x1bfc382881310de) (w 0x2c6416b870d0fc2 0x142a052c40f14ee 0x255416b853f1322 0x12cc052809d0fc2)))) (q (q (q (w 0x1f7c3a8808b096a 0x68c38b87fb0b5a 0x1e9a045c1bd081e 0x1f740a787fb031a) (w 0x13c4eb408b8116 0x143c13f89b4814b 0xb5c15189910536 0x10944aa85cb0a7e)) (q (w 0x69434587d081df 0x16b43fd871702f2 0x10a4456870701de 0x6f420789cb1646) (w 0x532077c73b0fc6 0x1b7c3fd84a7064e 0x22c07787dd029e 0x1f8c00787891536))) (q (q (w 0x7f2045c7a100a6 0x1dec06887b700a2 0x3ac39d818d1486 0x1ea443c808b01c2) (w 0x6f400787890f42 0x1e82045c0530fc6 0xc1414d85991126 0x264c54c40ef8936)) (q (w 0x103c3b887e3037a 0x1f8c52187f9037a 0x74124820e829b 0x9fc2ea80df0aa6) (w 0xa8c14d83430b32 0xbe43d4860d10f2 0x1094077814d0f42 0x37e3fc87e3037a)))))) (q (q (q (q (q (w 0x1fe406f84ef0fb9 0x143c1e7837481bf 0x3442cc85530bb2 0xa8c4c8829b1542) (w 0x1e8417c87a910f2 0x1fe406f80eb0e76 0x14c3f181bd0116 0x14e0078789084a)) (q (w 0x14a045c82d0b95 0x9ac1a040df850e 0x1df416b830d02f2 0x12bc045880509c2) (w 0x1e32077c40f0b5a 0x1afc38780ef0cf2 0x1e2c49b87831056 0x37c27e8053001e))) (q (q (w 0x53602b86ca81df 0xb5c0c6861103cd 0x103c4f9808b0f2e 0x1aea045c0530b5a) (w 0x19e459481fd00a2 0x13be4c785a2829f 0x22c029850f8cf2 0x1ae2045c0ef01be)) (q (w 0x253a06fc05700a2 0xcda045c0530116 0x1434285835d0a7e 0x6f453b899305ae) (w 0x3be066840f0f0a 0x168a19bc0f50d35 0x264c36680570afa 0x60c0de8a430a6a)))) (q (q (q (w 0x154e4f980cd0fb2 0xbbc13f814d029d 0x334151829f0892 0x53e33c87e6829b) (w 0xa1c2a9814d037a 0x22c029800f01de 0x168c308830881df 0xa7c285827d0452)) (q (w 0x5360de8a771326 0x1e1c0e5837d0a75 0x144459834d03f2 0x34421486c70d3e) (w 0x6f4521814d013a 0x53a184c40f0f0a 0xa1c0a7c7d913e6 0x3ec42b453b829a))) (q (q (w 0x23622a9c69b00a2 0x7f44c8818d067a 0x1b3402889250f2e 0x1fba34dc9f30b5a) (w 0x1441a681f915ae 0x22cc23f86790d76 0x53c34d84290d3e 0x27406080d1050e)) (q (w 0x3bc184840f0a76 0x11fe00780530116 0xcde29a83370265 0x63c19b80c10aa5) (w 0x6ec0a784d908da 0x3bc184847f037a 0x3be0458053001e 0x53e06684490545))))) (q (q (q (q (w 0x168c28f84f30af9 0xdf4214869f1166 0x34435c834d0fda 0x90c0a7814d013a) (w 0x37c0fe81f90396 0x3bc3f281bd1486 0x1c04029840f0116 0x219448f408b80a6)) (q (w 0x3be316805281bf 0x1c820a6c1cb03f1 0x3bc473414f8096 0x22c029843f084a) (w 0x22e50f86b480a7 0x168c2be8add0a15 0x3be0de84f91076 0x1434285802715b5))) (q (q (w 0x9f40da820e804f 0xc26224829d0546 0x1fba052c25f0149 0x1dd219bc79b0bfa) (w 0x2da1a6c777050e 0x2de394834d13e6 0x2b0a0a6c1ad0299 0x2dc3b6434d80a6)) (q (w 0x14c3bb8779001e 0x4541a688e6801f 0x1ddc21f8425001e 0x14c3bb870100a6) (w 0x14e11d85e0801f 0x18da05bc7070b8d 0x26bc196402f805e 0xd3624c848a865b)))) (q (q (q (w 0x11b653b8991004d 0x24ba23fc54f0631 0x122e17582fb0ada 0x126610789430d45) (w 0x47a168c1db05a1 0x15642954535808e 0x12d41c18a5c8a77 0x39607283a68707)) (q (w 0x204c32488ad0721 0x29121c8c6710cee 0xca445c44b583b6 0x3ec07a86ba8aa7) (w 0x240447b880681f7 0x173c4d0457d895e 0x17f620789448b9f 0x1e5a34dc6150f41))) (q (q (w 0x53443e46b98c22 0x2cc3b78391055e 0x183c34d414d84e6 0xe4435c87dc8723) (w 0x201416b895c8723 0x2074389869b8b96 0x9ac0bc86ad11f2 0x16b42578a35100e)) (q (w 0x1ae63fc87a1081e 0x1fea101c2370405 0xe4407086b90c02 0x1c1c34d46b98f42) (w 0x10a434f88ad1072 0x10fc2128acb013a 0x1d4234dc5ad081e 0x1a6c0bc8197146e)))))))) (q (q (q (q (q (q (q (w 0x13643fd84af04d6 0x1ae439d86010ff2 0x1a6e3d0800f0722 0x138418682d71299) (w 0x12bc402826b0b96 0x20e43d087fb0b5a 0x1c1c43186bf0d3e 0x1fe40598429115a)) (q (w 0xe4434d8601081e 0x151234dc7a1001e 0xb6c11f86b995e6 0x2b1c571880506c6) (w 0x1c4c21385cb0b8e 0x23e4431881d15ee 0x16b420788070d5a 0xffc52746bb895e))) (q (q (w 0xcc38e89711026 0x12bc04e80890316 0x24b2019c0e10e5a 0x1e6c019808986fa) (w 0x3c21f82a505a2 0x1df2019c0e10f4a 0x3c35d803313e6 0x9842c040338f4a)) (q (w 0x13742a9855907ee 0x20e435f877d15c6 0x218c29f80e101d6 0x10a44aa87630d3e) (w 0x16b425780330166 0x1e8c007840f0f4a 0x184434d85fb0722 0x131c43040338d36)))) (q (q (q (w 0x131e48d87508723 0x154e39d818d1245 0x1e24139867b098d 0x1fe43d0826b0aa6) (w 0x13c2263c00f0066 0x1314375834d080e 0x29ba0d0c1a10976 0x6843a888ff05c6)) (q (w 0x654491878904e6 0x11cc059840f04d6 0x6862128115087e 0x171c26e855914a1) (w 0x11ce2d684af15c6 0x248c119861f0f11 0x1fcc1cf423384d6 0x18402e84e30236))) (q (q (w 0x55c0a9804b07fe 0x6443a8872305c6 0x192c1198179030e 0x1a4c35486590c5e) (w 0x1c1c23987fb0d4a 0x20e443186bf115a 0x103c05984290d3e 0x3c13581a10fba)) (q (w 0x131c3d087f90066 0x18607e878880bb 0x1720d0c10d0969 0x572019c0330b46) (w 0xbac1a5405d8282 0xde429d4233832e 0x12d630587a088e7 0x201a1cec0150739))))) (q (q (q (q (w 0x241c41a44c58de6 0x14ee25a8032898f 0xcd62b9833512dd 0xbf417683191641) (w 0x1e840f3c18d03ce 0x154e129889a85db 0x14ec01982ed0e75 0x12bc11a87fa85db)) (q (w 0x2c6c0194235894e 0x10941a9461f8f42 0x6542538115087e 0xc3448543538fba) (w 0x232c40882690d37 0x5ec341862f0e46 0x258421487510d52 0x103c0ca83530936))) (q (q (w 0xd4e07587dd0166 0x187c3c480eb0ec6 0x2cc29d80330fba 0x126e3d0800f05da) (w 0x23fc43186bf09c9 0x6440c387230ea2 0x8d43c88179081e 0x1e442db816489cb)) (q (w 0x187e0be896082cb 0x129c2578b150ff5 0xc3434c83468d77 0x120426281790302) (w 0x187c3a882ff0d76 0x13943c4827301d6 0xbb405987a10936 0xcc007840f0a76)))) (q (q (q (w 0xbb62e285f48067 0x1d8a240c4a30921 0x2a1c11e44918166 0x91444d423d832a) (w 0x37e06f84dc8937 0x16dc2f683f111ad 0x86e10d831887e3 0x201a251c0910571)) (q (w 0x18242d1408b8116 0x14ee2a7831a898b 0xd0a2fac673023d 0x21d223fc5d508fe) (w 0xd2a29dc7590a76 0x1d9a10dc3450436 0x182c380873b03ce 0x175617e831883cf))) (q (q (w 0x149a34cc5731471 0x12bc1a945738ae6 0x22c022814c8d8f 0x22e05980eb0d8e) (w 0x1d420a6c8490f21 0xd4e1a986bb0c3e 0x57e2e280eb02bd 0x76c4f383170569)) (q (w 0xc6c34c461f84f6 0x53234cc6f905fa 0x12420a6c78909ca 0x103c059835301d6) (w 0x154c1a3435381d6 0x21f40d988108923 0x79c380808a8367 0x1c043bb8767029a)))))) (q (q (q (q (q (w 0x6f4236408b8c16 0x22c0af81e6829b 0x1e220afc7010ece 0x14b43f5815f0c3e) (w 0x1d9c019814d0fc6 0x1fc404582f9084a 0xd4c3c440338e02 0x59419087328117)) (q (w 0x22e3bb87670116 0x1fec0458b1d0ecd 0x79c38085c510b2 0x250c2b940338066) (w 0xcc3d0408b841e 0x156450c40338e02 0x57e2a7820e829b 0x59612582430afd))) (q (q (w 0xa20f3c1cb08e5 0x1654284850b0516 0xa62a3860512d6 0x56a121c7010ecd) (w 0xcd4179424b8456 0x117c29e428b8bae 0xd4e13d8ad0866b 0x93a0c9c1930355)) (q (w 0x9e404741ab86a2 0x93e0cf8290811f 0x1fda13cc59913dd 0x18042454291854a) (w 0x29b4001850088db 0x17642cf843b0a0e 0xa8c250829d0b32 0x19ba001c30501b6)))) (q (q (q (w 0x105c04743058a5a 0x2960c280a4811f 0x8f209fc187027d 0x1804123423d8c1a) (w 0xa462ee8290848f 0x1aaa236c2ff08d9 0x16ec0af448b90b6 0x14420afc5d70bb6)) (q (w 0x12ec0f644e586ea 0x141e45f864083db 0x6260c481ed09d9 0x13aa201c4030dd5) (w 0xada244c4890976 0x824045453d8b3a 0xc342f2408b9652 0x14ac2ce8559057a))) (q (q (w 0x110c1bc80e10a52 0x12bc409883911c6 0x2aec47e883686f3 0x472105c20b0ad2) (w 0x122442e4553901a 0x51e27881470ba6 0x29ea244c6450239 0x1a6442144f18942)) (q (w 0xd1c12b889a8ae7 0x5d403b86f88b77 0x17962b885f28ba7 0x2a7a2f9c3330f49) (w 0x3640b1461f87c2 0xf94042416380ca 0xd2a1f2c07902ea 0x1f1a24dc3450936))))) (q (q (q (q (w 0x19be019843f11ce 0x1aae21f80e105a1 0x179211ac5a30469 0xbb437587fb0be6) (w 0x129c25782350ba2 0x47432586c909c2 0x123424e89350d56 0x8940e442358942)) (q (w 0xca20e4c1f50ebe 0x176415a81c9043e 0x6842ca859d09f2 0x8d40ed843f05a2) (w 0x1baa0e4c2430cde 0x83a11ac48d093a 0xad41628245848a 0x7d40d0821d0b3a))) (q (q (w 0xa640d681db05a2 0x90c21f81c905ae 0xa662d187a08393 0xc34257880b06f1) (w 0x6842ce82b510b2 0x20e40ed843f05a2 0x17140e486710532 0x1c043ee41a18486)) (q (w 0x1e220d0c3010342 0x168a0d0c1a10e02 0x14aa0e4c7a10c0e 0x8c57742999212) (w 0x6860e481a085db 0x10e401089ed03e5 0xa0443c801d08ea 0xad40838aa70b3e)))) (q (q (q (w 0x76c2b1831f135a 0xcc26287c7087e 0x13143c4401d847a 0x7612181a1003a) (w 0x1564295882912bd 0x162c40585df061a 0x20e440984af06f2 0xd6c1ab86ee8343)) (q (w 0xb6416f83ae8393 0x9d613a82928487 0x7600e87010e75 0x21c21bcc4170c6d) (w 0x291c15481e783ce 0x158e063897c891b 0xcc3c989a50f41 0x77413681f68ba3))) (q (q (w 0x6b40b185630d6e 0x1284149829505ae 0x110c188837883ef 0x2a6c4098ac10552) (w 0x19c40fb437981d6 0x1c74257893506f2 0x11413985130f2e 0x3ac08e8179023e)) (q (w 0x11c024804b0f26 0x7de0758033023e 0x12bc523847310e1 0x20e415781cb0f2e) (w 0x7dc32088151026 0x7413980eb0ba2 0x11ce1fe84e683ef 0x16dc49a84a10515))))))) (q (q (q (q (q (q (w 0x232c18687588517 0xa2c08e8641102a 0x1e4c42c87970f4a 0x3ac2e281f70ba2) (w 0x12320fbc01d0066 0x12bc07588131072 0x155420180868517 0x175c18c85b90456)) (q (w 0x125430685bb14c2 0x1a0c38a85e28457 0xcc11587c68807 0x5cc09c808e8457) (w 0x129c18c80770c6e 0x19dc40a8379055e 0x1be455e822f0ce2 0x1c8c134822b05fa))) (q (q (w 0x1141398a9b0a26 0x3ac08e8179023e 0x47c02380490096 0x23e30685a301d6) (w 0xc344248abd0921 0x190444f88151196 0x1364139808f0c86 0x18342d187c7092a)) (q (w 0x182c248408f8066 0x158c3db80a50632 0x1c8c17f84a102c6 0x5e40be81810ea2) (w 0xcc3e380eb023a 0x1902052c08f0fba 0x1f74052822b8516 0x205c465408f811e)))) (q (q (q (w 0xfc40be830d023a 0x1d4424a82350fba 0x21643fd8a570ae6 0x7dc26287c7011e) (w 0x7401980eb0b8a 0x2963ae808f8602 0x51a0fbc08f0ecd 0x1d842338495032a)) (q (w 0x7dc05280330c12 0x100c4654147811e 0x175c2dd85ab061a 0x1c6439f82ff0942) (w 0x474025817902fa 0xcc3b080eb023e 0x8ae304822b095e 0x8ac3b586990a75))) (q (q (w 0x7404786090eca 0x1d6c0a381f7014a 0x23e39d801d811e 0x23c262801d0e59) (w 0x2c0068354803b 0x682047c37306da 0xd4422040a583b6 0xf843744147869e)) (q (w 0x6862238871094a 0x21c4221823f1015 0x67c57c41a18342 0x10ec21b84750a02) (w 0x13c444085d70b2e 0x1f1c3a882ff0942 0xcc21f80ab0c16 0x1ddc3d0801d013a))))) (q (q (q (q (w 0x7de257888a803b 0x68640988390341 0x7639d87010039 0x12cc115c4150885) (w 0x76380801c845f 0x27da155c0570555 0x2d405e42fd8766 0x4743398a66816b)) (q (w 0x5f405588a08603 0x126a1a7c27301d6 0x1c821a8c4a1030e 0x120c0ba436d87fe) (w 0xde603b83e502da 0xc642cc81b50535 0xbe4135888d08fe 0xadc0e5893887cb))) (q (q (w 0x24641cf43f1856a 0x10de25c8a78873f 0xd420afc6f902bd 0xc9c26a42ff85fe) (w 0xc06075830086a3 0x232a21dc4150cd5 0x9b40fd41e583ca 0x110e12c86f88883)) (q (w 0x6e04182270035 0x1582113c25b041d 0xde223fc5df047e 0x5e41a4425b84b6) (w 0x14c418287e886f3 0x199411d81d08907 0x74624183051132 0x14221f2c60b07c9)))) (q (q (q (w 0x18aa1e6c3cd0792 0x1244ff448d8836 0x273c4b983aa8923 0x126e30284b4892b) (w 0x12862da830f0bc5 0x27e42928209041d 0x17b42ca85bd0b7e 0xc8430085651352)) (q (w 0x6760ce84ec8413 0x114225ac0dd1339 0x27c225cc41908b6 0x159c4c044c586c6) (w 0x13b630a8a8e89ab 0x10a2278c38d08b1 0x2cc08e450191a6 0x1556171890e8a77))) (q (q (w 0xf1c031456182fa 0xf0e1e18544878f 0x115622a84d10719 0x159c226885b1211) (w 0x15ce29385290572 0x16ae18881cd0b9d 0x2e414988c10b99 0xba450845b585c6)) (q (w 0x26c442289ab0b6f 0x192445687408b73 0x2e453788fe8b77 0x17461b189e48b9f) (w 0x1f4a2c1c3ed0b05 0x12f454245d78066 0x48c00b842e897b 0x218c364864b0162)))))) (q (q (q (q (q (w 0x123c24645d98d7e 0xd3e171834e891b 0x14921c7c44d071d 0x14da2b8c571070a) (w 0x289c08e8123005a 0x2c1c02080ec8a6f 0x7144c989468083 0xb400b81aa81db)) (q (w 0x474091842f0852 0xd5c1ac84508bbf 0x984576869c86b3 0x225c15b88b90506) (w 0x1d7c34e45e581fa 0xa041588b290c4a 0x22bc3c942b18506 0x3f43b085e50562))) (q (q (w 0x1abc23d81d08563 0x1b3c40988b306c2 0xe7c321864107b6 0x13d4289880f0242) (w 0xd121cfc37d0a5a 0x23a21edc19f05d6 0x18b43e045e58562 0xf2433045e58bca)) (q (w 0x9cc0f245ed8752 0x155e2ab858083cb 0x106408284550669 0xf7c29c433588be) (w 0x29e0538b0087bf 0x13c222ac4130851 0x17bc2f885970ad6 0x17ce1f1838c89e3)))) (q (q (q (w 0x25a21bdc37b088d 0xf2c2754607897e 0x13ae24384ea8797 0x180e30181951551) (w 0x183623180ff1161 0x28e05180b10755 0x1eda058c45d0871 0x22c29244398a42)) (q (w 0x15942ca85bd0b7e 0x1112045c5ff14f2 0xf44b344458b16 0xa5a01ec27b134e) (w 0x173a2dfc9290b1a 0x217c21345cf85c6 0x1352213c8630d9e 0xfa404044d5870a))) (q (q (w 0x14221f4c19b010e 0x141c09045098a92 0x2c2283c047039e 0xa0410740b18832) (w 0x123c0034625960a 0x12dc20f462b893e 0x132e265808e896f 0x221220bc4170875)) (q (w 0x12bc504443b8982 0x19ae36286d48cc3 0x114c087810906b1 0x19be40f84dc86b3) (w 0x91a34cc98900fd 0x1dfc119469d89a6 0xc441734233832e 0x1bd440242e7861e))))) (q (q (q (q (w 0x5ce0a081728d57 0x1abe422825905d5 0x1aaa35dc91b030e 0x26a355c4af01d6) (w 0x12242734285850a 0x1b1e08884588913 0x1b2e024804706ed 0x10658380411211)) (q (w 0x114236ac60114f1 0x6a36fc45d0832 0x6e12b819100ee 0x178a0afc60b02bd) (w 0xfe426e447f88fe 0x18042ba45e38962 0xae22bac5810b0e 0x7aa085c2830216))) (q (q (w 0x12bc2ad87ff114e 0xee404883568b03 0x121236fc6df1526 0x123c02e4485891e) (w 0x1ba60c08a9c80bb 0x20a379ca0d09c1 0xbac0b046f580e6 0x27aa0b0c25704c6)) (q (w 0x17dc41942578c02 0x15562d6855484c7 0x2e42fbc8d311fd 0x1afc43186c90c5e) (w 0x1c5e0c68aca8e1b 0x8e01183d306e9 0x9121bac0ff107d 0x74210ec2c5043a)))) (q (q (q (w 0xf8c2ab41d18a26 0x954503820b0752 0x25ec03f859d1436 0x10544ef85808417) (w 0x14143ff844706ce 0x1b3c46a86dd06c2 0x13d4257870f0e22 0x916296851b06fa)) (q (w 0x10542c083670739 0xc1422383610062 0x91429688990ffe 0x1c3c36784af06fa) (w 0x1c4436e869111aa 0x1cbc289848309ea 0xaf2018c7110dba 0x9160f088d1049a))) (q (q (w 0xc1613d82c50539 0x24c18280951001 0x21dc04888008127 0x24c2d082c9059e) (w 0x9a048c27b09f2 0x142c11482a10192 0x13e40f0820f0386 0x128a049c09104f6)) (q (w 0xa82049c09304f6 0x2560e1850b0452 0x25410781070489 0x9ec27c80910126) (w 0x714013899c8123 0x70c01380948127 0x122a04ac27b09f2 0x72434a41c384f6)))))))))) (q (q (q (q (q (w 0x13e404980910386 0x1424005409384f6 0xb3c2d0841b011e 0x148c484803f057a) (w 0x27e4526820f04f6 0x23e2b3809309f2 0x70e286894706a9 0x70c0e28abf0d29)) (q (w 0x244047852903c6 0x70a047c09309f2 0x14940f18357038a 0x24c04884f90a4e) (w 0x6f4215408f811e 0x24e27c80910386 0x1a0e1c3891605 0x78e1aa83710ace))) (q (q (w 0x17040f1842b0a19 0x14940f08095041e 0x24413d8529157e 0x13e404781c30126) (w 0x17044fc820e83c3 0x7142868371000e 0x24413d809506ae 0xe1427c81c30126)) (q (w 0x265a047c08f03c2 0x2e42c640918226 0x19ec3a840938cf6 0x2563e387770ff2) (w 0x22720e2c5d70f8d 0x34c3db41e18502 0xafc10b41e38186 0x9160d284bc842f)))) (q (q (q (w 0x135a15ec0ab15cd 0x672164c3a9075a 0x6a4157419d8816 0x8fc43641a9855a) (w 0x124c375423f900a 0x18041a842cf890e 0x86610c83c6860b 0x3b21a8c03f071d)) (q (w 0x106c24240ed81ba 0xbfe30582fe86ab 0x85a049c2e30125 0x14c417e42178a5e) (w 0xd9e2ad838285fb 0x17b21b8c6150b71 0xd8c213438387a2 0x5860cd8160871f))) (q (q (w 0x141a0a3c1470949 0x16f421b439d81ce 0x12cc23f43c78bfe 0xf462d986ed074e) (w 0x20f21e9c2051335 0x26cc4b5441b85c6 0x2a42213c60b0a8e 0xf2c488442b897e)) (q (w 0xe421d43cb8982 0x118c0c78953026a 0x83a21bc0ff0c1a 0x10ee2ce8281162e) (w 0x13aa17ec2bf05f9 0x76c2b944838976 0xe4e1c9879e890b 0x1a621c5c31f0715))))) (q (q (q (q (w 0x17ba243c5fb0aca 0x11c2245c5bd099a 0x18643fc4493822a 0x18044f144a38f46) (w 0x1044209831c894b 0x8fa259c42f0852 0x25d415644bb895e 0x10f2156c8151026)) (q (w 0x99c113436f86de 0x202435f8472844f 0xe9c2a285ae84cf 0x1a44bf443d8dca) (w 0x13741df85c6897b 0x133601b81e8877f 0xea26bc0e70a69 0x30414e403b87de))) (q (q (w 0x16dc1a443ef84fe 0x1622275c611068a 0x2e455145058f4e 0xb3616685888a0f) (w 0x2932284c2f90b11 0x10cc151452389f2 0x58433a44339322 0x123c4c5452585d6)) (q (w 0x56451d82ea8a4f 0xc8c1754159830a 0x14d626789c68a53 0x237a2a2c6f70b11) (w 0x218c17188ff0b16 0x246a2abc4e70d7e 0xc440245738d5e 0x86e17c821a8063)))) (q (q (q (w 0x7f217cc519148d 0x2cc353451984d2 0xabc29982028b03 0x3ac46582e1012e) (w 0x1a0c207827314ce 0x20d434f86a90c5e 0x19cc15e42038166 0x9240f445338836)) (q (w 0x190c2c8886683d3 0x926059853b12c2 0x9022c6c4af098d 0x8e42ae81cd0462) (w 0xfcc0b642318622 0x9dc34b416d82e2 0xdc01a82ba8473 0x77c03a82508483))) (q (q (w 0x142c114824a80eb 0xfc0ba41df8446 0x88e30c877c807f 0x13e44fc843b0909) (w 0x88c30c875d0b4e 0x9de42784468497 0x1552078c31f01e1 0x18643cb43f382fe)) (w 0x12162f287be8877 0x37a2d0c62d0875 0x82a06fc40f095e 0x20b8ad2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(1,139102516584605),(2,1026939476591943827),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,6235476935654773530676),(13,62871669760841434258440337),(14,1139537711398584407),(17,14228693133),(19,1031448573710205077),(20,1139547610292060348),(23,30830043577577798159638532),(24,2576175535807150023190463012913176),(25,16979255381),(29,15436669071),(30,1148524020133961863),(31,8191250689517230866567),(32,1148544913942167758),(33,7305658333200229924999),(38,118757524643975),(41,14093884496541143916583),(45,6457045051565979779204),(46,8080633258976881049740),(48,136349710737462),(56,1153060609606852828),(58,71938096854073946101915783),(63,1121527164602957921),(68,4685936918815998386196),(69,1148544913673797801),(71,127008962437301),(72,1040449723704950919),(73,68725181423645),(74,9298276022417515315250),(75,4685909891720541290516),(76,8191075030989150511246),(81,14942245541958624911366),(82,124830114095224165166227543),(83,14647097636781151133702),(88,1121514519011033236),(90,11363649242107862032389),(91,235303877951596),(94,11363649242107861958661),(101,1116979029519540358),(111,4685927911616743645264),(114,2150158273491163044391430960373764),(116,32040297616812779986280454),(118,125908377051269),(119,9187519006129589231785),(120,106115154362503),(121,25994340335139282386731012),(125,1143998428126150782),(133,118209782268051),(139,1062190940680720776838831611925),(146,96218610188421),(147,193520556818509),(150,8265100717857529208985),(159,869294245227503764),(163,14648255077280829849604),(166,8818115691462561349664),(167,1035907085977722889),(172,58337681410420518612508813),(175,139102986444974),(176,8117436684477601554572),(177,66498779238544706290983045),(178,140753327480999),(182,932349587209011350),(185,8191340761509778399374),(196,77380403053827703516528797),(197,761192459732680849),(201,140202833838225),(206,9445746397716004708497),(208,1022576859608056048777880059908),(211,30225580658762184805892100),(212,93702598165046504173256710),(213,32039670540121858879045636),(217,762659319474357768217977626628),(224,99517413433477),(225,1040455773166428295),(226,139104865665236),(227,314470321470415540720478142508),(228,8523220013704153186436),(232,7261414630130764430353781572075586),(239,69219341880469543971930260),(240,860288146155643045),(241,1117009815845118086),(242,26296424243129542303227924),(243,7748727289401961281181636551303190),(244,1035932929870848134),(245,14610298737421724516418),(246,136354543165644),(247,8264952076524132671509),(248,1751936540138848260),(251,1855552871975280672),(257,37782510923167361879416857),(260,140203236270263),(261,343046002763475960161054140681333173887073),(262,1769950938648330244),(263,12483674284),(265,869298644213735593),(266,11363685274753373192237),(267,4021673968383801278492),(268,1207024624592855044),(269,1153060605781254304),(270,12819341489),(273,16711598134),(275,12483698833),(277,1540282755714834454),(279,1540300897656692758),(280,1052364497245899770231578312751),(281,9445881489758954430617),(282,1139547059999383758),(284,15385134050510213914643),(286,139103321989289),(287,1720444885033271343),(288,104465886683271),(289,14905446626656480772125),(290,77379554463065167384551569),(291,140202632290461),(292,3136185203104231399446),(293,136904701681718),(295,123708011634845),(299,1148544913472233662),(301,5152286701149666038394332898271368),(305,140204712829133),(307,4612140935321771155488),(314,1387141674538803220),(315,3579091736498079531030),(316,14094442976435948740702),(322,7748474768760792842387),(323,16711950489),(325,124830113842983000930181145),(327,148568824826192081376132628492),(328,9408663734186053672983),(332,8781690628261239111814),(340,15237433991081509568534),(341,1116985626589282441),(342,15237402456538739040278),(344,116560514719828),(350,10330415388002196004872),(353,155039394127890),(356,1144037465621446861),(357,68010194893611054185111712),(358,106115557081140),(359,1117016417478811854),(360,1040449173949063318),(361,140204444541154),(362,13134550211474074664996),(371,314468808837270880602240155676),(373,106115557081245),(374,9261256434028138045573),(376,139100905971886),(377,139100905914525),(380,6936898554770341732061924385153049),(382,33551454981412405991817260),(383,139102516682909),(384,26296350433634148407255060),(385,1148557006153965749),(386,17114456257),(387,5192923327528265935994916683890720),(388,815247201408360596),(394,257522057164172478927826354196),(395,106115691372716),(396,12953575596),(397,140200686117036),(398,32039855016569794759639046),(404,12819292332),(405,140200551833772),(406,140754602934444),(410,8486470664936548933766),(411,1157562008867946598),(412,972895731307806868),(413,9445746381770804527273),(422,1117016417478754461),(423,37782510923150869070585881),(424,126458401448087),(425,1031424932129742981),(426,1126021967331893405),(427,109411205955716),(428,1040453574210543748),(429,124804368744580),(432,13134644787616005505101),(435,38387232159456451411697686),(438,1035907085978312785),(439,8117540287063461625989),(440,123708011618464),(442,972895729965277320),(443,1787965337157812228),(444,1153027620231053345),(445,1540282755446333462),(449,9371981930071911170222),(451,999917878962151559),(453,106115154460825),(454,126457663250566),(455,1878058225996832804),(456,1153061707440382105),(457,12987079842775071121479),(462,3800277004653611393031),(463,20937876489859058136802284616439480328),(464,12101532540045589946385),(467,15053020595190753755202),(469,1823994134176776196),(471,1819512527466643500),(472,4612235505416387600413),(473,1842030525603495980),(474,1783483730447679532),(475,1751958533056086060),(476,1121518367436087446),(479,114860939934234693262360653),(481,1639370194458026028),(483,140203236532443),(485,9445746394417134674080),(486,125909249695949),(488,8276168942867201505423600160178242),(489,1135012671898640540),(490,1769972931565568044),(491,104465886945415),(493,9445746381771072979101),(494,115465402853049207104331808),(495,2150170653798176453410861072367660),(498,139101174407337),(499,9445877009802451091630),(500,62569032400989367489888392),(501,8486475169637499846790),(503,103366240968851),(504,57430728741723228793978967),(505,38388006895683748143276049),(506,127008023109777),(513,1400689311288639550),(523,262469585527588075255755751428),(525,11363757328498918924313),(526,117110270566547),(527,999919528296767638),(529,140753461944496),(531,9335083933376794034340),(533,9408852906269715611783),(534,210474592166844174227206209548),(537,8449586183988720345252),(539,123709488218265),(540,8302003213201853956228),(541,16711942240),(542,8276163990502581445083038784962604),(544,92919873806472),(545,139101174472881),(546,1540298698364862486),(548,103915996954781),(549,9445602264933125587089),(551,140754200305877),(553,8523395679932774531204),(554,186922681139219),(566,9408866404422468894877),(569,193520556679200),(575,115465919361883271307444302),(576,1139532215585603741),(577,9445746396066469290144),(578,1121513969188003924),(579,1148554809680838753),(580,3579028655863706599444),(581,140754602909886),(582,140202431127709),(584,12101532542244747419653),(585,1008925627905638425),(586,1002816059063645395572853194758),(588,1040455771220181161),(589,2105597),(592,1720444882952609847),(593,2064508),(594,1148544912532709552),(601,12544263398417475207174),(602,1031441424804364421),(603,1013430327178879126),(604,1013431976379195590),(605,14093884498192760496175),(606,7674624745370176069774),(609,1153061707440578750),(610,1603340298196131925),(611,3579091736499086163988),(613,8449613206687674122437),(614,1035927981531652233),(618,127008962699471),(619,1261038133911388167),(621,463926292795531286),(625,12986944727088527310875),(626,8707894643667500302468),(628,9445881489759759761553),(629,1121502422839500960),(630,8302034753246813757597),(631,17047691390),(632,633902377621617324592161013894),(635,1153060607526371541),(637,15436906723),(640,12545173125540996358164),(642,140200685862964),(643,11363757346091440709661),(644,139101174472756),(647,2039934),(652,869287647822094472),(653,38388006954236044213231703),(654,13208337187768711503919),(656,136904298913985),(657,127008962420909),(658,544751954929953648937278734472),(659,8080633274370245238932),(660,106115691421853),(665,37780887443024900887027720),(666,1148554259388358860),(667,6896712543703828602035422833614868),(668,262470492037476332793191841836),(669,10330559516384881221654),(670,124807321936022),(674,9408969986661927780404),(681,28412966809682178847457300),(682,38388006895683748143300637),(683,37782510914157413711216669),(688,37783433305411991298613273),(689,8117526762517664342163),(696,1148544913740849359),(697,140750441676957),(698,71335109796399012845584558),(702,38388006895679902000316438),(704,562996686692458521),(705,9445795929614452318384),(708,1474612),(710,4685909891720541372436),(713,1927607717301207090),(720,2039904),(724,16711950552),(725,314473646274736963223181254703),(728,208915598377019),(730,37783433354946639397535773),(733,15827698275141298602004),(735,4612068857384620294164),(737,25692182568133827909287944),(743,4612068869479248314397),(744,13134568226422474448981),(745,626464762382690031313827840145),(746,139101174489277),(748,1589817399853654021),(751,6896712543703238274698767224741908),(753,193522570109007),(756,1126024165952250003),(761,126457864577158),(762,1391626030229389320),(763,102770058244431842166153236),(766,463926293265309781),(769,1148541614803255489),(771,1148541614467752086),(774,123709488152729),(779,14647012062339038109700),(780,2040001),(781,3456759802610970293228846808983953707041439748),(782,56826646987983072070380302455355416580),(783,2251609936497299083896645445173292),(784,2576128490155799620174094440783916),(785,119311306506264),(786,869295345074798742),(787,1121515609998917656),(788,1878069769795043388),(789,995412629462950021),(790,2040033),(791,3547445),(792,463918596079403028),(795,30830043577577798159613956),(796,1116971878934913049),(797,3800421139084684238868),(798,62870636653085369849487502),(799,4686035998008270110752),(802,2892057),(803,257515709270439689015296950280),(804,3514649),(805,3547417),(809,3416349),(811,3514653),(812,3547421),(814,3252517),(816,4686035998007800332320),(817,14352044320389790793794),(818,14499618272979467206722),(819,138555176222816),(820,122408425186410819356295234),(821,2924897),(822,9445746381770133455005),(823,4612235510914549940284),(825,2531609),(828,2089209),(831,4686022490505305563183),(833,3547447),(834,208915598368797),(836,136353871487108),(837,136349105725449),(841,3481929),(845,9445602257235134111805),(846,140202162528413),(848,136349710737540),(849,127008761045158),(851,562996686692458516),(853,38388006895679900456771609),(857,1607853794636169276),(859,105562915258500),(860,32947139744644019507281964),(861,17181450397),(864,31435650401713008331194376),(866,3514721),(867,999917328870719671),(869,1787965337627672585),(870,1008886589873487968),(871,3416421),(872,10330856742414945779720),(873,3481957),(874,1148555359436914881),(875,15385147574503101579341),(876,1616849445528829960),(879,9187478466036428349572),(881,269902968788186869195566759980),(883,7674638256168252850309),(884,1261061223655587857),(885,136354073264332),(887,1040455772025577641),(888,1860053722890649650),(889,980554901272097694701622673440),(890,7674638256168252833927),(892,139101174472878),(893,99516809379987),(894,10804756496),(896,2072825),(897,1153060608197394608),(901,3137877),(902,1589817401732931613),(907,614085967227608368365580763284),(909,1116984526607818884),(919,548888),(922,810733705034899477),(932,88520954478620),(939,20771398479259925572409333558976823340),(943,96768366002309),(953,689132662241525788),(975,1585336894333050960),(981,1040432131183288470),(982,1013428675696337044),(983,954848886466486293),(984,1531270607113789465),(985,3579051200253008257049),(987,136349240836228),(988,3136252754899148914708),(989,7969961814377993674887),(990,3136252754899148898312),(994,981901280825409620),(1003,7969961813278951940243),(1024,104465887043734),(1026,1720444885033271358),(1027,1540282755446382614),(1031,28412966809682178847457288),(1032,11363577188362450542617),(1033,3383639),(1034,3383607),(1036,18740379584583234373206036),(1037,25691961310803128658108438),(1038,3416445),(1040,194072191909996),(1041,4612235516962065334304),(1042,37783433323428041827393568),(1043,3579051193653321211912),(1045,126037194979186909125451844),(1047,4612235516962333696082),(1048,1396149973036736534),(1050,186922815889428),(1052,3383679),(1053,1040457421158785193),(1055,972883632652992648),(1056,13208364209916567396422),(1058,140750441906336),(1060,16644317280),(1061,2531613),(1062,274854729019115366590001463342),(1064,3137889),(1065,1724931989905735712),(1066,3449141),(1067,972861642218995808),(1073,3416405),(1076,29319919505397767626555414),(1077,3579051200253008281620),(1078,1720444885033402462),(1079,3449173),(1080,115465033918161135642271766),(1081,1720444885033402430),(1085,8191061518541202309262),(1086,11363577185613537116185),(1087,1116976830227316788),(1088,1153060608197492924),(1089,1153060608666992819),(1091,968374537145360519),(1092,117110606307475),(1096,100617260548159),(1098,1153061705292841113),(1100,1612345298226176038),(1103,3416373),(1104,18135842874288826065534996),(1105,2793781),(1106,46246947236024010383204373),(1108,1071983718196240553),(1109,855784546259771542),(1110,3514709),(1113,3383655),(1114,1720444883154198590),(1115,116010759012502),(1117,869294245496037512),(1118,9445872482559699689625),(1120,3121461),(1121,4612235486722340921369),(1122,9150431837907345137798),(1123,169882936098876),(1124,16711843924),(1125,11437373172956055117849),(1126,1157562007659987028),(1127,7969714102104837128325),(1130,3449175),(1134,16711352344),(1135,4612235510913610252320),(1138,37783433354946641343717405),(1139,1121519466880598168),(1141,139102919516317),(1142,2039976),(1143,1396149973036736550),(1144,71333560125763489279221905),(1146,210562987049040),(1148,3514711),(1149,2810167),(1151,1531270608053510173),(1154,125357211164741),(1158,140750441906321),(1159,4612235510914549776416),(1161,1135032458745126981),(1162,28412966863738020437475350),(1163,28412966809694825110355993),(1165,140750441808029),(1166,186923755413524),(1167,186923755413586),(1168,3579028655863706583048),(1169,1153027619761291424),(1170,69219341839917903522734100),(1171,14021056788617746677780),(1173,1040453574143393927),(1174,4685909891720541683732),(1176,208919893876858),(1177,9445746394417134690464),(1178,864776896871931929),(1181,127006479278134),(1182,103366375415972),(1184,1720444882952634419),(1188,16711852185),(1189,2793753),(1192,869298094457880736),(1195,2039932),(1196,9445687834975312445456),(1197,1585320401456832537),(1200,3136315805293932101652),(1201,139101174423712),(1202,1121513969187749985),(1205,1153060609606852796),(1206,871612556682188534181429190676),(1208,12618144956902162473030),(1211,1855536379099062297),(1212,10330415389651463372805),(1213,16711868629),(1217,16711868569),(1219,187475122143340),(1222,17249017980),(1224,124807187701924),(1225,124806717800596),(1226,1153027618216861757),(1228,7674714826158011121799),(1235,1148524020133961878),(1236,140203236270257),(1240,1153027619627049120),(1243,968371786755506323),(1244,118209647976595),(1245,1116998822943662096),(1246,1396149973036507155),(1247,118210453495986),(1248,1117010918041362486),(1249,1585336894333083680),(1250,38386973864499874327953428),(1252,140204712845505),(1254,136354408882380),(1255,14942159953224739758086),(1257,1148524020469465245),(1258,53199119357155448965939336),(1260,968374537145335961),(1261,9445881489759759892637),(1262,122609976475774),(1268,8301994206003068993669),(1273,4686035998007800537143),(1274,932341890627543180),(1277,9150557956290641444996),(1278,140202632290476),(1280,1153027620231151761),(1281,972865490711109768),(1282,8412688192243149996164),(1283,127006881996969),(1285,1148554809681100897),(1286,119688342092277903713206338),(1287,122609976574144),(1289,29319919473846178935898120),(1291,869294244891959444),(1292,4686022494356415168544),(1293,959366238379032733),(1294,6493974569610130817159),(1296,62871226962404877431611528),(1297,864784046986764425),(1299,1531279404347629573),(1301,131407076188294),(1302,140754200223897),(1303,1585320401456799761),(1304,1153047412648550576),(1305,140204444418241),(1311,7969952794534355206277),(1312,16980582616),(1313,1031423831812808851),(1315,103367843486942513972305945),(1316,37782510954693659118010390),(1317,140200685994137),(1321,1531279404347662361),(1322,1540287703718486038),(1324,1121527164602982497),(1325,116561924366485),(1327,3800484189481279455252),(1329,1031423832416821381),(1330,436899197472735254),(1331,1387141674270367764),(1332,3579051193653321211926),(1333,1585320400517308441),(1336,1153061707239112879),(1337,999903581619535899),(1338,14315015698960621871108),(1342,1153061705292783769),(1343,972883632652992660),(1344,968361891083747464),(1345,1153061708313141438),(1349,118210386124854),(1354,968378385771577497),(1355,16711950551),(1357,67),(1360,869298093988085913),(1362,1130525566757953671),(1363,136351724003460),(1365,15237582618667923464254),(1366,127008962543780),(1367,8006846303024618815652),(1368,62871706577752443885592712),(1369,7563957791726800871560),(1370,69521425955105635693084806),(1371,1031424932129874068),(1372,1860043276791988246),(1373,127005338443912),(1374,1387212592636117012),(1378,1711437685778194461),(1379,1711436586065240109),(1380,571993285661066193087746924678),(1382,3800484194429417340950),(1383,7047228262035711836192),(1388,14093884496543895789647),(1391,69219341839931097863897173),(1392,9445746381771072995481),(1393,14093884498193632993367),(1394,77078319199902630703136940),(1397,16711876801),(1400,1540300898462031959),(1402,7969754636150751002757),(1406,116561924366473),(1407,10773281382950808887300),(1411,140203236565190),(1412,9445881521098123124919),(1414,1148524020670898357),(1415,9445881489759290073248),(1416,106113677393948),(1425,1116978479696093205),(1427,140754602934447),(1429,95669055627419),(1430,1031427681043259561),(1432,767611684168092490135570333702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721090,get4 s2721090 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721090 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5441a870b15c5 0x14aa2d7c0b30f4a 0x288a2b3c567070a 0x28bc38e8441020e) (w 0x1e5405284af0d7a 0x24ec2d0897b05a2 0x88c2d186110eba 0x41e4b285a0814b)) (q (w 0x70c2bc875f06ad 0x168c2d0807f0dde 0x1d7a0e1c2230216 0x11340e488a90af2) (w 0x16742d387ab110e 0x294083810b0386 0x1844111875d1276 0x172a052c1150b46))) (q (q (w 0x2014571823f05fa 0x1a7c45688390e0e 0xfe4417891f0a86 0x16b425780df081e) (w 0x37c4c1879481bf 0x29439689490562 0x92c28987990f46 0x184430282230b42)) (q (w 0x18442fd87a50b46 0x80c25140a58b46 0x12a411540df8066 0x70e2bb850a820f) (w 0x72620c845d0869 0x88e2c480db142d 0xdba115c37b0c39 0xba125c0070c56)))) (q (q (q (w 0x6f4219402f846e 0x29640de81c2846f 0x252446e41c389f2 0x27cc28742d19192) (w 0x1e542d082d1014a 0x2372168c9570c32 0x112a168c2d11306 0x162217ec4e9161a)) (q (w 0xa2c0fb429d853a 0xd5e1c4852a83ef 0xdbe2d384610f2d 0xdbc2d3849305a1) (w 0x11843ca437b8c5a 0xb1c55744358f2e 0x8dc41d81bd0932 0x1e5a11bc4f90a46))) (q (q (w 0x18642d3837b08ce 0x81411b820a858f 0x11c400180db0612 0x13641688115087e) (w 0xe2c485a7058e 0xb9c2f0420b91da 0x171c2e585590a86 0xe2441c87070a56)) (q (w 0x1adc34f88ad03ba 0x27406b80c5085e 0x16b43ce814b0b12 0xe2402d82508297) (w 0x9542b48abb024a 0x52c18481d7140e 0x3bc3c989050f32 0x2943ca87a308ba))))) (q (q (q (q (w 0x18642d382d1022a 0x13bc2c487010416 0x16e16388ed090e 0x1fc1ad81dd06ad) (w 0x168c0e182c68417 0x49410541c38b12 0x52c18481d7049a 0x1c0427787a31372)) (q (w 0x3bc48287990bf6 0x2943ca845d0f26 0x16c30c82c70b4e 0x1d742c485a30006) (w 0x131437940038c32 0xe6436986bf0d96 0x1a9443180e307fa 0x24743dc87bd10d6))) (q (q (w 0x1d0a02dc3631536 0x1e6449a805b015a 0x11740fb879480b7 0x19e4277805b0f26) (w 0x24d42d380a50386 0xb1c16886190006 0x19cc05e400391da 0x47a02dc04912f2)) (q (w 0x16a077c6810c92 0xb0c461405b815e 0x39c00980010c9e 0x4740ab815301c6) (w 0x19dc32486570246 0x9cc54d841b05c6 0x5f400180ab014a 0x1b144b6412585a2)))) (q (q (q (w 0x52e1688649115a 0x12c3b485190e49 0x70e38082d1008a 0x209c1ae8aad1225) (w 0x21f43d181ad0386 0x4943e4814b0cee 0x2ac38080a502fa 0x1f120a5c00305a2)) (q (w 0x12dc30983cb048a 0x1f043df871f08c2 0xb0459841c38f26 0x8640aa813b0402) (w 0x83431a864d0cbe 0x10442da83650c2e 0x70c2e7842f0b16 0x38407180e702f2))) (q (q (w 0x144c299811f0246 0x205417180ab1536 0x22b432b86490ce2 0x52c333841b0cee) (w 0x29400182730e02 0x18dc477415585a2 0x193409d82010582 0x39c08c861702a6)) (q (w 0x205417180ab1536 0x106c33b86570ce2 0xbc418411984e6 0x104c00b8119055e) (w 0x144c2e7842f0822 0x19c440a80ab1536 0x9cc20d8677115a 0xbe16880a50006)))))) (q (q (q (q (q (w 0x1f043df85210f25 0x52c3338155005e 0x2bac3cb402f8e02 0x11743e641198b52) (w 0x466017811908ce 0x46438081250fa9 0x1e8a017c02f12f6 0x18442b941198e02)) (q (w 0x1d4c08c8125830e 0xd7c31041198e02 0x10a421785e308f6 0x22b4362886d0bc2) (w 0xa5433886771072 0x13bc2d68925035a 0x15642c082e105a6 0x9cc54d84f914b2))) (q (q (w 0xb443ce80b3014a 0xc443ab414b8006 0x21b42f085c70956 0x156427785ad0bc6) (w 0x29454d807f05a6 0x188430b883080ff 0x164c2a0841103d6 0x2a6c2d685e30b8e)) (q (w 0x1c1c43186bf0d06 0x6bc13980bd115a 0x2474354862f10fa 0x277450541558166) (w 0x1fc279815509de 0x1afc34f88390f3a 0x6bc456870710c6 0x18bc40882db10fa)))) (q (q (q (w 0xb44059891d0d52 0x52c3cc8003014a 0x25ec3c9407f8232 0x1fe30c802f00fe) (w 0x1fe03f861906dd 0xbc3a381250f29 0x2304533402f80fe 0x17d420d407f8b92)) (q (w 0xb8c03f41198156 0x23ec0d4407f8156 0x3ac0248047028e 0x15641ec8298808f) (w 0x2b8c1e8814b8396 0xac1bf8713122e 0xed40a3837711f2 0x10fc54d85130766))) (q (q (w 0x1aac188830f01d6 0x12bc2d686ff077e 0x2bc050828b0d7a 0xb8410a85c88353) (w 0x6a4023811e8387 0x190425780eb0a26 0x70c1ea865f076a 0x16b414586ff0ce2)) (q (w 0x1aac187831104e6 0x29400186190f3a 0x16844ab802f05a2 0x1bea001c67909de) (w 0x43c35b402f8192 0x89c37340478212 0x42617b8588814b 0x7220d4c2fd0b11))))) (q (q (q (q (w 0x6c418a41c9893e 0x3fc53f41b186d6 0x66c1378ab083d7 0x7de22183448337) (w 0xbec03742018692 0xeb40c3852700ba 0x20401c85f280df 0xe601d80690c7a)) (q (w 0x1622105c0b30bbd 0x134c19640db81b6 0x3360668588841b 0x162210ac8010b11) (w 0xccc245421984fe 0x6d60da8588844f 0x162211bc29b0b11 0x7042c44245853e))) (q (q (w 0x93617485888383 0x162213fc2f50b11 0xa842c440d581aa 0xa6615185888517) (w 0x162206bc0d70b11 0x3042c440c5818a 0x32606485888183 0x1622068c0d10b11)) (q (w 0x6ec2c440dd81ba 0x9ee13d85888377 0x162214dc2890615 0xbbc2c4427d84fa) (w 0x6f60de8588853f 0x1622150c8bb0b11 0x11242c442a3927a 0xb1e4d885888583)))) (q (q (q (w 0x1622168c9a70b11 0x23142c442d385e2 0xba64c8858885cf 0x1622177c9930b11) (w 0x26e42c442f19382 0x16002858885eb 0x162217bca1b0b11 0xc0c2c442fb92b2)) (q (w 0xc0e531858885fb 0x1622184cab70b11 0x4b42c4430b9486 0xc563eb8588825b) (w 0x7ba196c3530b11 0x84c2c441ef8512 0xcce14487348427 0x16221a2cb2d0b11))) (q (q (w 0x4fc2c44353961e 0xd5e1f28588827f 0x1622076c0ed0b11 0xa2400e435b86e2) (w 0xdae4448588803b 0x25201ec03d0b11 0x12d42c440958512 0x23e04785888513)) (q (w 0x162210dc21b0b11 0x10cc2c4436f89d6 0xdee1f7858886e3 0x16221ccc5230b11) (w 0xbc2c443ad9056 0x1f1c00187c2805f 0xaf602582bc87a3 0x15242c383c90a21))))))) (q (q (q (q (q (q (w 0x3be07782ae8793 0x1f3a1eac5ad1185 0xb321e8c3d10066 0xbbc28643e58036) (w 0xaa40f3844685df 0x17aa0f3c8391026 0xa2a1f7c5bd0992 0x109c1e7859914b6)) (q (w 0x1424305888112d6 0xce01984a28517 0xf3e1078281056d 0x81c39189bb13a9) (w 0x218c48e87e2884f 0x227c43185008867 0x40c06887b68883 0xc541558135026e))) (q (q (w 0x8042ea88448887 0x1c043ea42018c16 0x112e30c87948893 0x1b4c16a444d8fa6) (w 0x121e0bf855688f7 0x12220cac19506b5 0x12bc438435b87ee 0x130a245c8391026)) (q (w 0x119c2d444938bfe 0x12d647687668933 0xd7e1af83fd0735 0x12ca1cdc02b0965) (w 0x94c25a40a7814e 0x12de52a87d284a7 0x1cc211ec23d0969 0x1a92199c7af0666)))) (q (q (q (w 0x24741b1852d08f6 0x20e402988ee88f7 0xca029c311102a 0x13c3db44c393e6) (w 0x12d2262c4b500aa 0x6e425a43098612 0xd161a284b48373 0x12d20edc1db0969)) (q (w 0x1742045c4bf0116 0x39c0f844c98a5a 0x5fc27344e981c6 0x118c0d18af489d7) (w 0x16602c84b489e7 0x11cc02486170de5 0x19243628123023a 0x140605988a08093))) (q (q (w 0x12d2285c0d103d5 0x7f425a450f8376 0x142c23287dc8a33 0x13cc25a450b889a) (w 0x34622680d10a16 0x118c0d183150871 0x13ce0da84b48873 0x28b41bd833f0629)) (q (w 0x10e436687dd08ca 0x12d2068c44d01a2 0xc5609a805180a2 0xcfe232818d0206) (w 0x12d20eec1dd0969 0xcfc3ee437b837a 0xc5219fc0d1089a 0x40c19f81a308c6))))) (q (q (q (q (w 0x912068c44d01a2 0x2a02060c0c10432 0x182c10d4219831a 0x4fe066813e8437) (w 0x6d414c812b0541 0xffc27542a19542 0x247404e818b0e46 0x172c35f870510de)) (q (w 0xd8c15082d70c52 0x136409687c70b5a 0x6f415581fc8317 0x62c22141bd8616) (w 0x128a0c5c0ff031a 0x6f43f1818b06ae 0x18643fd813f0ea2 0x346068844d04d6))) (q (q (w 0x4fe1b183ff10d5 0x40e07c81030f6d 0x12d2068c0d10969 0x75c25a418b83e6) (w 0x75e0c68504837b 0x1a840ba40d181a2 0x10fc1f280a50592 0x1dc126810901a2)) (q (w 0x19820f9c18d059a 0x1fec16b80d102fe 0x14243fc81090ea2 0x7cc1fb866e8543) (w 0xc642d682a10e46 0xb5c284827f0ff2 0x1fec06884af09b2 0x6d41358aa083e7)))) (q (q (q (w 0xcea0dac4b50532 0x12d430a824d04fe 0x96444a42a1836a 0x1f7212cc1b5059a) (w 0xc641b741f383e6 0xa840da827f03e6 0x7ca12cc18d04b2 0x96415085dd0c22)) (q (w 0x1fc400741f3836a 0x15c0dd81fc801f 0x184438b860101f6 0xa84068843f025a) (w 0x12d40da8259067a 0x84c25a40fb83e6 0x6d61a984b4825b 0x3ea0ddc18d0435))) (q (q (w 0x2b3c1b741f390fe 0x128c17d818d02fe 0x1dcc25786110376 0x7cc06881950f82) (w 0x6d20ddc0fb01aa 0x1f2c4668a330252 0x3ec06a81f30376 0xdbc1638318836b)) (q (w 0x1fea0ddc611031a 0x3ec04e808903ae 0x1f740dd80d1036a 0x24b2044c1950376) (w 0x26a452541bb8726 0x6543ee81bb0ff6 0x1fac41a88630d7e 0x34404480fb013a)))))) (q (q (q (q (q (w 0x6ec00784b48377 0xe2a007c1b501a2 0x1f0c4f9878704f6 0x10fc06a83d10946) (w 0x6543ed80d101f6 0x6d600780030112 0x6a41b684eb0e41 0xcdc3f785a50252)) (q (w 0x1afc0ca87db036a 0x1f0c3a6883510c6 0x354044800f0006 0x34407d809d019a) (w 0x22653e84b4801f 0x12d2066c49b09ed 0xf8c2c240d183f2 0x2c1c2b280411352))) (q (q (w 0x165436a40418c02 0x8b206ac4cf0ae2 0x5f446f40fb84ca 0x6a620188308253) (w 0x4ba0dac8870969 0x9ec0da41bb80b2 0x75e45584b4836b 0x12d20ecc1d90969)) (q (w 0x13441c341f387ae 0x7f606c824a83f3 0xca0cdc4090335 0x14bc35c42138762) (w 0x8b62ae85aa8437 0x1b8a125c5311099 0x14a40ac42598a5e 0x2ee05d81b082b3)))) (q (q (q (w 0x149208bc4af022d 0x16b41d841b18322 0x97425a42658066 0x97e12f84b484bb) (w 0x12d2130c2610969 0x9a425a41b7836e 0x9ae13584b484d3 0x12d2136c26d0969)) (q (w 0x15c25a425584aa 0x15602a84b480af 0x12d2027c04f0969 0x75425a41d383a6) (w 0x6fe0df84b483ab 0x12d20fac1f50969 0x184435b41fb83f6 0x2472150c7b70b46))) (q (q (w 0x218c1c78629051a 0xd7c0e8428d86c6 0x218c059891c83a3 0xb1e13889be8557) (w 0xaec1a081d305d5 0xd22164c111063e 0xc2e18f82fb84d6 0x2bc08f80150529)) (q (w 0x7c08582a0862b 0x97c02a8086803f 0x764150406780ce 0x14f415d85e904bf) (w 0x28c22a83aa866f 0x4ec1cb84e28147 0x23401680010c9e 0x137c1fd80628003))))) (q (q (q (q (w 0x6ac0008a0d03fe 0x22b43d888ff078a 0xddc40886330cee 0x48c01680f303e2) (w 0x2cc38684410c86 0x212c4084001811a 0xb400080f302ae 0x2cc22086430246)) (q (w 0x16442164001811a 0x5400b8013051e 0x21bc42a85f68027 0x4c00081530caa) (w 0x2cc22086430246 0x14dc25885e68003 0x215447781b30476 0x195440a883910de))) (q (q (w 0x4e18880b30ca2 0xb7c4378a53034d 0x28342af85e6802b 0x5e3d883c50416) (w 0x23bc13581cb0315 0x1c4400b86a90d06 0x48c02281ad002a 0x90c18883770166)) (q (w 0x5a00ac7a10756 0x19c433b8839115a 0xb400a8294805b 0xddc1d582430622) (w 0x1c5400b40158166 0x5e33e868310c6 0x1e6c304890d029d 0x73400a80030fda)))) (q (q (q (w 0xb8c16b801711de 0xb7c1da831104e6 0x56059812305b2 0x20e4477823b0bcd) (w 0x82c354869f0d06 0x4ec1d283a308fa 0x2cc009801502a2 0xb7c1da83110c9a)) (q (w 0x1f426f401385b2 0x5631a8a0d00c6 0x54400a83c109cd 0x1aa443186590d7e) (w 0x4c2c582c30852 0x193416f80b30246 0x8ec50685e68027 0x23bc0d383690b16))) (q (q (w 0x20e414a87b111fe 0x190444f8863102a 0x196c18880130c86 0x9cc30b84e9076a) (w 0xb6405980e301ce 0x228c513401385be 0x200ac273016a 0xf72009c17d0026)) (q (w 0x18842c588390d92 0xda4320864b05be 0x14ec280881b12c2 0x9cc00a80130f72) (w 0x1e6a00bc17d015a 0x83a016c0030c32 0x161a031c26104aa 0x101c2a4826b0c2a)))))))) (q (q (q (q (q (q (q (w 0x2360b086f480fb 0xa8205ac05713d1 0x39e50181350202 0x3ce0ec81130575) (w 0xa12080c3210691 0x36436f41138286 0x50e13685188277 0x215a0a7c3730671)) (q (w 0x1eec1ba415180a2 0x7ec140806282c3 0x28fc07341a793b2 0xae40f081fa81cf) (w 0x10ec3ee41ab8576 0x7860ed81fa839b 0x28720f8c2db04e9 0x6ac06841ff809e))) (q (q (w 0xad410e81f48417 0x50e02a81428477 0x2104436851d07bd 0x16b427a81c70bc2) (w 0x150c0d7850284eb 0xa1617085430d66 0x22f2147c3e30b05 0xc8407942c384d6)) (q (w 0x83c27985188673 0x1a8a0eac1d5006e 0x34150433b837a 0x2ad2003c0070016) (w 0x17c41f684bf0856 0x12fc20c845b0972 0x360d1834a8017 0x1a0eac1d503e9)))) (q (q (q (w 0x9ac25284230802 0x1a19ec565078e 0xcfe1e584831266 0xcfa0d2c1a51245) (w 0x15c150433f88b6 0x89428c405780a2 0x6dc12f421f843e 0xa0c02b41ab8356)) (q (w 0x6ee04e81ba844b 0x165c5528a2b08a1 0xe4212fc5ef0be2 0x1e400343538bfe) (w 0xd7e0cb88ce86af 0xdb6431881d124d 0xace159821d0315 0x67c1a4825307b5))) (q (q (w 0x1e6414687a28693 0xdbe0cb8340851b 0x3d609b80f500ad 0x18041f780d5000d) (w 0x9f412240d58aca 0xdec19d8027041e 0x8da1bac4f90732 0x108c06a427d84fa)) (q (w 0x35613586010aca 0x774027810f0085 0xba401340438712 0x1df4007872a804f) (w 0x17bc2de8006870f 0xe2e25f85ff0926 0x16c21c7c2d711e1 0x86c2e3439185b6))))) (q (q (q (q (w 0x57409e82a08727 0x127c035804f00aa 0xe321cbc26d1566 0x52201fc03b007e) (w 0xd441c681770012 0x180408040098076 0x181c0b3800a8203 0x2e04585ff067e)) (q (w 0x81c363869d0011 0x97c58485bd13fa 0xc842f8856b04ae 0x34c15040098c02) (w 0x3ce18f80f281a7 0x76c0d3810b00ad 0x52630582c28217 0x61455983570109))) (q (q (w 0x59e02c826d010b 0x1a0d3c18d0401 0x9b45598085080a 0x94c0888624810b) (w 0x11e4332425784ba 0xb0e0e986f884bf 0xd4618f8a950682 0x6e407d80230a21)) (q (w 0x9ac1a040238a96 0xd5e0c2808481f7 0xfdc1ff81670e45 0x15bc1e6800682cf) (w 0xe362c3857f0b2a 0xf3a02dc05b0c2d 0x134426543998652 0xe9602782a08747)))) (q (q (q (w 0x118c30682cb086d 0x151c1c642cb8332 0xaac321407180e2 0x75c1cc42ab8246) (w 0x75e1528a8b0652 0x19a434583f91425 0xb641218a010a72 0xa5414981af05ae)) (q (w 0x1ed43f880490cee 0x6be13980ab02fa 0x2b6214ac9c90ff5 0x48216cc3f910a6) (w 0x6c2090c6cb0c2e 0x61c0b1806500aa 0x158c0ac815c82c7 0x31e0c380c7027a))) (q (q (w 0x2320aec1870591 0x2360c3840900d6 0x6c6022819b0d15 0x472164c65d0365) (w 0x1b242ec864b0026 0x4c2088960871b 0x2ac0be8015002e 0x2ac0be838c802b)) (q (w 0x186c00c887c802f 0x104c16f889f102a 0x19402a83e88033 0x61c03c81750d12) (w 0x94c1cc426984d2 0x95c0ae42df84ba 0x31c150415d8f12 0x1f8a063c1630d12)))))) (q (q (q (q (q (w 0x6bc37c801b1462 0x1b2439189c31402 0xc441fb83fd07fe 0x47440c84890c96) (w 0x2ac24d817d04d6 0x29cc0a9401b8ea2 0x125439182430322 0x192c32c8231057a)) (q (w 0x1ed43f886c90d86 0x6be139839d0156 0x1c8c50081910ba5 0x126c0d784e707fe) (w 0x1fc402487130d02 0x6be05587b502fa 0x8d42a68abd0bb5 0x8c624d84d1139a))) (q (q (w 0x6c07080e3035d 0xa3c22c401b8ea2 0x153c0708235035f 0xc8c18c881902be) (w 0x19dc118801b061a 0x9ac3da87f10092 0x2ac24d827302fa 0x6ba00dc4190ea2)) (q (w 0x38424e8235139a 0xc6440c815f0a9e 0x106424d830d0646 0x1f8c1fb8702835f) (w 0x5c0be801509ce 0x5621f87f10f6a 0x190418783110031 0x206445089610c86)))) (q (q (q (w 0x2ac0be8a69023a 0x543e3401784e6 0x1d44135801b002b 0x1a2a00cc2950936) (w 0xc9c09c81710322 0x195c091815309a6 0x1fec33b80e10c92 0xb8c1ea841b1142)) (q (w 0x2ac0be80190ff2 0xd0a00cc2730ea2 0xc7c00dc2bb0586 0x9ac24d811d8222) (w 0x198c53a81568273 0x12c432c83fd07fe 0x155438488df0956 0x54e1718ac50b5a))) (q (q (w 0x54c3fd84d30011 0x4410887b50fe2 0xa040e982a1041e 0x26fc15d859f0506) (w 0x2608880f3063e 0x1e2409c87f902fa 0x2ac3ee87eb0032 0x103200cc73b0ea2)) (q (w 0x108c2c2825100ee 0x4e60de85690ace 0x11640e580e101dd 0x1a2c4e683850ace) (w 0x57c500849d046a 0x10640d781390df2 0x126c08e878904e6 0x1f740be801504d6))))) (q (q (q (q (w 0x126c08e87890156 0x1d4406a87fb04d6 0x24200ac0190e76 0x6b400f829704e2) (w 0x1e240ed81e103ea 0x2b14384862f14ce 0x1fec00a87f905c6 0x1d44055801901aa)) (q (w 0x80200ac26b0e76 0x299a00cc015030e 0x16c40c401f918e 0x123c003405b84e6) (w 0x17642394091893e 0x271440d86690c2e 0xb6c17083af076a 0x109a08ec5ad003e))) (q (q (w 0x27ec22b805502d2 0x1c8c18c8187139a 0x1a2c1ff89208273 0x1cc06341538e46) (w 0x9a40038173091e 0x31a0afc187139a 0x31a0b8c49f011a 0x152c0dc85110862)) (q (w 0x3843f181ff08ae 0x206402d803900d2 0x27340af830d0632 0x9ac3da815302e2) (w 0x123c063405b830e 0x27d40ff80c7800e 0x5c40af831900d2 0x9ac02d81810e46)))) (q (q (q (w 0x2bfc3dc405b830e 0x27ec07080110492 0x2734134803f08ae 0xf0c411403f830e) (w 0x6c433487bd0556 0x54c186803f0776 0x19741d787b5023a 0x16c3e383b70dc2)) (q (w 0x1fac33f82e1076a 0x1fc42d6801f05b6 0x3ea01fc69d0ff6 0x15442ba40fb830e) (w 0x1a44fa81390812 0x3ec19183190072 0x11dc01f81810e46 0xb5c0c3826b00b6))) (q (q (w 0x1fac33f82e1076a 0x1fec2d6801f05b6 0x1cec3ee80150d3a 0xe63f880190ff2) (w 0x21a01fc17102bd 0x19402a80e106b6 0x27340038359083e 0x2074029839280b7)) (q (w 0x1ef4321864106c6 0x16c1dd81b10246 0x61c13587c708ee 0x16b400f82e105b6) (w 0x1a743fd815307ea 0x1f7400c87f9002a 0x31a02dc0390e76 0x10c02d80c782e2))))))) (q (q (q (q (q (q (w 0x5439d815307ea 0x19f202dc0390fba 0x15ec15785110866 0x5a40c583470396) (w 0x2040438a5b004a 0x19402a815b01c2 0x1c1ac8141083e 0x1f1c0c3826b139a)) (q (w 0x1e1fa8043018e 0x1541ac816b0681 0x10240cd806b0106 0x10c0638477000e) (w 0x16c0c0872307ea 0xb5c0c3827304d6 0x1a743fd85ad003e 0x643fc87dd002a))) (q (q (w 0xed2003c0390e76 0x2832012c2db05c2 0x9448788df07fa 0x9cc33f839d06ee) (w 0x185c01240398b5a 0x1af432580530dd2 0xffc46f84e70d92 0x10c063405b8b5a)) (q (w 0x1fac02d872307ea 0x1fec3da87f10072 0x27d437540398d3a 0x14a418c852700d2) (w 0x6043918171007e 0x2bc05087c70072 0x1cec003809d0166 0x643fc826b0fba)))) (q (q (q (w 0x540ae8015030e 0x190c29d40078f42 0x5f405984410002 0xef425882588003) (w 0x171c27084e71386 0x218c40e86c9085e 0x562d686430c96 0x10bc01283650591)) (q (w 0x190444f886300a6 0x16b4059801f0c86 0x10bc1b280a28033 0x19dc02988ad075e) (w 0x25201cc0b30ce2 0x7c2d687fb0016 0x1fe43a880ab05c6 0x9cc00387a1047a))) (q (q (w 0xddc012403f8e76 0x14c4de84d7017a 0x1a7c341864b0c5e 0x9cc1b1842f0d52) (w 0x10e2d680b30d4e 0x10c3f180230631 0x1a9c16b87b50fe2 0x10e18687c70166)) (q (w 0xd1c021869d0ff5 0x1f1c05986a705ae 0x1fe401f819f067e 0x9ac0038615047a) (w 0xa4a01fc73b0f42 0x18bc39d80ab058e 0xb8c2d685cb0e12 0x1c3d0823d0ff2))))) (q (q (q (q (w 0xfc3c4824f0ea2 0x692021c0070f42 0x2bf428c405b8c2a 0x252c52940698a22) (w 0x1f407087e30236 0x2c1c584f10f8e 0x12fc04583390642 0x1a2c0bd80430ff6)) (q (w 0x1d44055805b0e46 0x1cec01f8789049e 0x1e8413580070c2a 0x63416f8350800f) (w 0x15a005c007020a 0x20fc0f5803f8186 0x45421f862301fe 0x1c0d387a08087))) (q (q (w 0x1c02187c680d7 0x121c39140818f42 0x147c28c839500b2 0x12cc2c781cf0702) (w 0x21bc2f1842f11fe 0x1c1435f86db035a 0xb8c562836d0b7e 0x1fc4135806b0ff2)) (q (w 0x1d4405c87a1000e 0x1fac3c480810fba 0x180404480068103 0x20604087fb0f42) (w 0x51418c89cd02ed 0x152c2a4807b041e 0xac0de805900ae 0x7d428c84d50a22)))) (q (q (q (w 0x10443f1835d063a 0x10bc2f181ad0826 0x2e42df8429123a 0x1b1407f80430f8e) (w 0x2b14382870710de 0x1fec03587f905c6 0x1c3f8826b01aa 0x2043ee87a10ea2)) (q (w 0x188c0b083348087 0x50a035c115087e 0xa8414d8723036e 0x3cc004834102fe) (w 0x2e4135800b0ff2 0xa0c18f818d0ea2 0x1f1c00389bf0502 0x2502004c00700d6))) (q (q (w 0x22005c2711122 0x1c3ee80430216 0x24cc21b40098f42 0x2430a84630346) (w 0x21ea004c7a1000e 0x108409e84590076 0xe6c065404381fe 0x15a035c7f1013a)) (q (w 0x1ee09a8133017e 0x3e4081805706bd 0x8c3f1408180f6 0x71c16b85411542) (w 0x172c1c885c7158e 0x20e43838873116a 0x9ac3da869f115a 0x21442f140238b5a)))))) (q (q (q (q (q (w 0x23d4402408395b2 0x10c39184a707fe 0x1ac10c805700b2 0x20c22f87c70046) (w 0x240a487f90b5a 0x19ba011c7eb000e 0x1c8c253808787fe 0x86402b80590086)) (q (w 0x172c382886f00d6 0x8c186834105ae 0x117c3e3826b032e 0x5243fc85ad0106) (w 0x8e3f580070012 0x1c00481970101 0x1ae30082328087 0x9ac02180230ff6))) (q (q (w 0x1f743d08009000e 0x10e02187a08047 0xd3409881f90195 0x66423182cb01fe) (w 0x15a040c0070012 0x1834040803b0132 0x240cc80ff0982 0x7ea011c0070046)) (q (w 0xee09580cb03ba 0x56c0b7806d1399 0xcec175820f1592 0x44c09e89b70b3a) (w 0x15c02880590842 0x9ac01d8197025e 0x2401180430f42 0x1e00380ff000e)))) (q (q (q (w 0xe2004c013002d 0x4e05981b309ae 0x4c33f865d0049 0x2472009c2db0b5a) (w 0x1e0200bc7c103de 0xf6424040238562 0x22b412a84b300e2 0x19dc17988eb09ae)) (q (w 0x110414987430c86 0xa405982d70002 0x2904302845d0f26 0x18643ce878f087e) (w 0x14fc272400184e6 0x1c1c21e85c70776 0x29c43e88ad035a 0x135c1d980110072))) (q (q (w 0xb6c17080250026 0x1e4c05985810032 0x19fc3ce878f09fa 0xee2009c5ad0106) (w 0x53c05880470746 0x724507401988ba 0x4c00c813b0746 0x43d183d50e86)) (q (w 0xc30c879b04e6 0x14441c18afc8003 0x9842a581b90a32 0x25ec0eb8013840a) (w 0x18643d280010efa 0x186439687970006 0x243a94001952e 0x25ec3e480bb024a))))) (q (q (q (q (w 0x1f943fa852d09ea 0x10fc3d1873d0ffa 0xb43808a9b04e6 0x4943a540098002) (w 0x1cdc3cc87e707aa 0x5543a2401984e6 0x9613983d50e9e 0x9431380930e4d)) (q (w 0x24744518506804b 0xccc01287cb0eaa 0x9ac57586111236 0x1e940aa8792804b) (w 0x25ec012872d0f3a 0x2400c84f5087e 0x26003802d0002 0x9b429f838f0e85))) (q (q (w 0x75c2648ac50b96 0xe8436987070e3a 0x1a3c35288ad035a 0x2414146891d08f6) (w 0x14b44bd87930166 0x1e943cc877d0b5a 0x171401686190e5a 0x1c000800912ae)) (q (w 0x7d40b283e68013 0xb5426481ad0a7e 0x14b41b186a50da6 0x1f643ed87c1002e) (w 0x2bac308897b08c2 0x1e5a00bc00304d6 0x2400b84350b52 0x6003843f0002)))) (q (q (q (w 0x260fa84cd0a31 0x260c00386790001 0x5ec08d4001800e 0x8aa003c7230d16) (w 0x227c32488f9062a 0x2ae200bc67d0d02 0x1f4a00cc6410b22 0x1baa012c0010aa6)) (q (w 0x12bc3fd830504c6 0x334055817d004a 0xbfc3ee84750ea2 0x1cec00087d3047a) (w 0x8e430d40258f42 0x12840e183150a2e 0x20742d68273055e 0x97c343402990da))) (q (q (w 0x7c40228313010a 0x1d45954039823e 0x1b9c55387b702da 0xee2028079097a) (w 0x1bac553815900b9 0x2441cb81630682 0x107401c809d0076 0xc3413780290f12)) (q (w 0x201456c87230ab2 0xefc51784bb10da 0x207435e8713030e 0x1d44341864b0c5e) (w 0x1ad4356881311f2 0x1ed425784b70ac2 0x16b439d87a10fe2 0x1fac1be80250ff2))))))))) (q (q (q (q (q (q (q (q (w 0x7a01cc0010fa6 0x16b43a880ab05c6 0x7e39d87f90ff6 0x227c156869b14cd) (w 0xee08f86430c82 0x10e1d484010311 0x14b434182850c35 0x1f8c35a830f09ea)) (q (w 0x129c03e84b70352 0x1fc43da84ed0312 0x16b433f82730c2a 0x1cec05080af0002) (w 0x1741768354808f 0x101c0f686eb00de 0x1a2c01d809d008e 0x1f4c39d826b06fa))) (q (q (w 0x185424b80430002 0x11c0d8803a8087 0x125c021840b0312 0xdf439d826b003e) (w 0x1fe400087d30fd6 0x46200fc6150ff6 0x1f4c34580070032 0x16a00cc0ab0002)) (q (w 0x10e39d801904de 0x1e24021824f0ea1 0xe43ee8849003e 0xdf401287f90f42) (w 0x1fec00087d30fd6 0x6c40f6819c803f 0xb3c0c940398d16 0x64180817d0fba)))) (q (q (q (w 0x43e980ab05c6 0xe5c31c40198e76 0x129c04e87dd101e 0x15b4593803b1506) (w 0x274c37582eb0362 0x643a88187091a 0x1f4c1be873b04d6 0xc9c18286010002)) (q (w 0x12b412c85cc8033 0x41c25b844500be 0x2074409852d02ae 0x190c32086470ca6) (w 0x1c8c345800707fe 0x5f43e9837d0f6a 0x9bc0c881008087 0x1bac1dd80010086))) (q (q (w 0x2ac1828601044e 0x180a021c2e30e76 0x11e18282cf080e 0x1edc407808d0c71) (w 0x91c0d881fd094e 0x10c3a8841d0122 0x1bac02387dd08ea 0xc1400c8789044e)) (q (w 0x943fc801f0c02 0x1e843e987eb06fa 0x28ba00cc73b0002 0x5a00fc6e90c8a) (w 0x3a41578915082a 0x1af41df84d70386 0x79c37f86410ce2 0x12bc2d682730a26))))) (q (q (q (q (w 0x5e355830f0622 0x245c23f814b10d9 0x23e4015837f0e26 0xecc0a383770dda) (w 0x1bfc33881c3076a 0x5c05780a10342 0x12bc3558311061e 0x5e13985130b5a)) (q (w 0x1044d4846d13b5 0x1d4400b87fb0c02 0x1fc43da8789069e 0x1f4c00e87f90e76) (w 0x15415040178002 0x76c0f080f1004b 0x107400f872304de 0x16b425785610ea2))) (q (q (w 0x743fc873b0ff6 0x6400b80010fa6 0x1e8400b82090f42 0x102c2c340178032) (w 0x46403f868b0a7e 0x3a200fc73b04e6 0x207402981f10386 0xdfc3218641113e)) (q (w 0xe401d80ef023e 0x1fc400f8751092e 0x9cc00086150fa6 0x9ac2d6873b0f12) (w 0x1f4c00e87f90a26 0x1aec3a8401d8002 0x7e30a873b0156 0x7c19e801d0ff5)))) (q (q (q (w 0x212430a830b0c2a 0x1e8400c80170fba 0x204430a8994802f 0x19dc3ee88491196) (w 0x1e242dd82030d02 0xcc39d80b30f42 0x1fea00cc0010fa6 0x18c404b87eb0412)) (q (w 0x43e9873b0166 0x212430a82fa803b 0xc7c00e801f8fba 0x1e8400b87c70032) (w 0x9ac24d801a802f 0x61c17583408033 0x1c8c34585328037 0x404148819104e2))) (q (q (w 0xb8c0be86610ff6 0x643fc801b0ea2 0x38413582bb03a6 0x5c0758789063e) (w 0x43e987a10e76 0x3ac3c4831f003e 0x43e9873b002e 0xc3435540178f42)) (q (w 0x63419381f68033 0x5a00ec5f9112a 0x1fe400fc7a1034e 0xf84093824a8073) (w 0x12dc223822f047e 0x204c41c848b0d8a 0x1ed456286ff0e0e 0x43e987fb095e)))))) (q (q (q (q (q (w 0x204c25b81a08077 0x1a8400885cb0dfe 0x12bc0c687b5025e 0x1fec2d680010fa6) (w 0x292c01d8751019e 0x1c8a008c01704d6 0x12bc0088059010e 0x1fec2d680010fa6)) (q (w 0x4600b826b1496 0x11bc261806100f5 0xec3a880110f8e 0x1f4c0c68a4b0ff6) (w 0x9ac26c80170002 0xee135806a8023 0x1594572821f0afd 0x1e82020c60104d6))) (q (q (w 0x1fea008c0390022 0x743fc40438afa 0x11e0f1812e803b 0xffc14981bb0e45) (w 0x1c1c31786c509ba 0x12bc2d685cb0e12 0x9cc1358a4b0ff6 0xe40c680010fa6)) (q (w 0x1e8400880e1002e 0x1c8c02c804680a7 0x12bc13283f30f8e 0x292c00d87fb0ea2) (w 0xaec0ec81d304d6 0x6340298789063e 0x5c00880e10f42 0x4601c80010fa6)))) (q (q (q (w 0x33c29381670f3d 0x1b143e382e30ea2 0xd0418688050e26 0x1e841358017031a) (w 0x1fe4257801105ae 0x1f4c3fd84c3003e 0x153c183401b8002 0xd0c0bc830d062e)) (q (w 0x12bc3fc849b12c6 0xdba00fc7a104d6 0x7c1718751063e 0x5c00d878904d6) (w 0x1fec00882d70f42 0x5a00dc0010fa6 0x7600d87a1003a 0x1d4200fc4a7048d))) (q (q (w 0x6c00e82e30076 0x4600887a1002e 0x76c15c82250415 0x7606180d28037) (w 0x4da01cc32f04b5 0x4ca01dc04d003a 0x68c3508151003a 0x1e843ee80b508d2)) (q (w 0x1f8c03e8068803b 0x18bc378829709fe 0x239447f86a90d3e 0x743e3840f0172) (w 0x43e987fb0b5a 0xb5c3fc878904e6 0xa6c11082290ea2 0x3411e8ae1058a))))) (q (q (q (q (w 0x1f7400b861504d6 0x9ac52587a10022 0x185435d87a1002e 0x3600887dd0f42) (w 0x63c3d6803f01cd 0x3400887dd08d2 0x297c3f1401d802e 0x9840c581ad0372)) (q (w 0x32c0ec82bb0652 0x1d244528751025e 0x103c00885ad0426 0x1fac00e87c70066) (w 0x1f4c00b800d0036 0xd4c3fd403f8002 0x443ee803f008f 0x3407e8017001a))) (q (q (w 0x1b6444c403f802e 0x77c3f183630a5a 0x22dc15b81cb0652 0x4f4065809b0b36) (w 0x16b410987490ea2 0x743e380330022 0xdf41418051008a 0x15c07b801b0fd6)) (q (w 0x1f4c00b800d007e 0x443ee80470002 0xea006c017001a 0x4638e805908d6) (w 0x1ea00bc6190f31 0x6e067818301ea 0x143200ec10d0541 0xee0df83730a7a)))) (q (q (q (w 0x19b201fc6130691 0x11e18d832504ba 0xfa011c0230e61 0x112a01fc613008e) (w 0xb62023c00d0002 0x1741ab404d8962 0x32028c05500ca 0x344c680538b46)) (q (w 0x122c17c82a880af 0xde202cc4af1026 0x16e0f28301061a 0xd2c1a180191621) (w 0xa200cc2d705c6 0x190433886830e26 0x16435a86ad11f2 0x12bc33f80eb148e))) (q (q (w 0x6ac1cc40298b5a 0xe613685190072 0xe402ac0550749 0x43402882a08073) (w 0x107438e86fd0072 0x7401c40518e86 0x1c7402886fd01b2 0xcda00ec743083a)) (q (w 0x9e43cc830d0076 0x38429688391556 0x28bc43486c10d7a 0x12bc025818107fe) (w 0x74001879b06fa 0x41be80290efa 0xc3cd879d0f1e 0x12bc2d68561001a))))))) (q (q (q (q (q (q (w 0x1e4c3cb80470f4a 0x3402985fb0c22 0x4943d7401d80ae 0x11c135801900b6) (w 0xb8c02d4019801a 0x1f2c01f87af0e8a 0x119c24287810032 0x11c0008aeb04d6)) (q (w 0x1e4a00cc00d0c1e 0x743078019089e 0x1bc200cc00d00ae 0x1df428a88390016) (w 0x12bc2d7869f01c2 0x10a404b892d01be 0x1e943cb879b0b5a 0x14c2fd860f0c22))) (q (q (w 0x64019840f0166 0x11c00680030002 0xfcc0bc80108017 0x11ac00d87430aaa) (w 0x34308898d0e5a 0x4005844d095e 0x3446484ef0b46 0x732008c00d0cf2)) (q (w 0x66008800d0932 0x73400c82870e61 0x46005800d0022 0x12b4459869303a1) (w 0x17f434f86a50952 0x5c1be852d123e 0x5e207872f005a 0x2b1c2e384bb0435)))) (q (q (q (w 0x207436b87130722 0x25c42d686ad11f2 0x103c006867909de 0x44000844d0066) (w 0x17f425780168033 0xb41be801909fa 0x4005844d001a 0x600685a10022)) (q (w 0x2e54d817d0091 0x1e4a006c1d30569 0x40ca40118986 0x660008222802f) (w 0x7d200dc001005d 0x9ac07685190e36 0x1e84000837b0036 0x3b401b82a0803b))) (q (q (w 0x902014c51903ea 0x7640fa80d1043a 0x6c1358028805f 0x72014c00106f6) (w 0x94c0ea40398b4e 0xdc401dc24d059a 0x1e5407682a10b4e 0x741bd897b0036)) (q (w 0x9540ea403f8002 0x11e00082c1053e 0x744a480290e59 0x1644bb87428093) (w 0xa841b884af008e 0x3b43cd80390f4a 0xdec01486790036 0xfc02480eb0006))))) (q (q (q (q (w 0x1e5a01fc001003a 0x3b423382a10076 0xdec01c801b06e2 0x7601f8001003a) (w 0x7600e80290ef9 0xd1400d802f0541 0x413d828906f6 0x3c3d0401d803a)) (q (w 0xa2a014c0010e76 0xba456f403986f6 0x9c14c403b8532 0x41bd801d0212) (w 0x401d40278f42 0x85c08b80b68077 0x1aac02180970622 0x42d685dd01d6))) (q (q (w 0x54172836c807f 0xe200ac17d0c86 0xfaa01cc001003a 0x13e402280370da2) (w 0x249428c81f50b36 0x54000837b04d6 0x11dc01c87f90b5a 0x136427e858d0fa6)) (q (w 0x1f1c59187a102fa 0x9c3a88115003a 0x1f4a00aca9b0052 0x7a431d8a710a6a) (w 0xdc1ba87eb0012 0x9ac1e4851903ea 0x1f1c300878906f6 0x543fd8001003a)))) (q (q (q (w 0x743e38b230f42 0x560148027022a 0x74464402792ae 0x19e426184ee806f) (w 0x544c1844d006e 0x5201bc001070e 0x9f201bc03711ba 0xbba01cc001053e)) (q (w 0x146415080d70042 0xbd401c806303aa 0x1c72010c00106f6 0x237c00483ff04da) (w 0xb5c010893507a6 0x1e9423885ad0076 0xc1bd86790b4e 0x45430c87930b8a))) (q (q (w 0x400e84d9002a 0x1122004c037004e 0x411b40158066 0x9e00082448043) (w 0x852019c0010381 0x414e40378002 0xee000824c8073 0xa62021c00104fd)) (q (w 0x406d40478002 0x12e00080c88093 0x9ea028c00101b9 0x428440538002) (w 0x16600082a280af 0xb4202dc0010599 0x4169405d8002 0x18600082e680bf)))))) (q (q (q (q (q (w 0xbd2031c00105e1 0x42a240658002 0x16000800480d3 0x1412035c00105ed) (w 0x417e406d8002 0x1c6000830280df 0xdaa03ac0010659 0x401e40798002)) (q (w 0x1ee000808e807b 0xeb203ec0010189 0x4084407f8002 0x20e000837a8103) (w 0x143a007c001001d 0x427940858002 0x22600080c0810f 0xc22045c0010689))) (q (q (w 0x40ea408d8002 0x24600081b4811f 0x10ea000c0010259 0x2600487dd0012) (w 0x24e00b862d0f41 0x20401c40098012 0x128c00a81c48073 0x17c0e9823a802b)) (q (w 0x14c00e87c900bf 0x256004808b0106 0x20c029805f0ff1 0xda02fc0090116) (w 0x4c10782c50222 0x168c11d85fb03a6 0x1ec029801d00be 0x54004808b0106)))) (q (q (q (w 0xa8200ac01d012a 0x2404180750112 0x1c403e82a080bf 0x1c6004808d00a6) (w 0x9ac02d81d303e9 0x20c00e879300eb 0x1e8203ec0090116 0x226004808b0002)) (q (w 0x83c1628a8b006d 0x7404486790026 0x17141e9807b054a 0x22c000809100e2) (w 0x1e92009c0150012 0x1cb449a86790b1a 0x1d43ca87970112 0x20c017805f00e2))) (q (q (w 0x24046809d0116 0x26049801300fa 0x13c0b7814106ad 0x4e0c2810f00e6) (w 0x11cc05481210de5 0x2c04f86c50016 0x12c02882a08017 0x1440428026802b)) (q (w 0x61c18c8340803b 0x182c1a140278102 0x11a017c05704d6 0x192c0054037810a) (w 0xa8402880368017 0xe60248038806f 0x8201bc079006d 0xc64043854f1106))))) (q (q (q (q (w 0x11e02b860b005e 0x21c019808f0541 0x9ac0138065040e 0x273c0718006804f) (w 0xd041d78191092a 0xc3418885430c96 0x201425088230d92 0x16b43f887b512b6)) (q (w 0x3c39d817d0fc6 0x19ac23940078012 0xb741d9403386c2 0x2c383404b85ca) (w 0xe9c02585cb0e12 0x1fac27a822d0066 0x129c25584b11256 0x16b43f887b5000e))) (q (q (w 0x3c39d817d0fc6 0x11ca003c0090056 0x1a005c5411042 0x1cec4ad86bd1072) (w 0x13144cc4007801e 0xae1fb83ff0e46 0x12ac49582750fd5 0x1fc43da8007094e)) (q (w 0x3c39d817d0016 0x1e00487e30b5a 0x774253814d0a55 0x14b43f583891256) (w 0xb744598839000e 0x29ac09486bd05ca 0x16b403c80370056 0x3c39d817d0fc6)))) (q (q (q (w 0x5d2003c0090832 0x64403b80a50d12 0xfdc1ff84a70e46 0xec094890f0646) (w 0x16b400382d700b6 0x3c39d817d04d6 0x1fe43ee80270ea2 0x15044c387b0800f)) (q (w 0x1a24229400b86d2 0xc640e380670fd6 0xb5c310834110e6 0x171c2e584a70a86) (w 0x1c1c4ad89c30d0a 0xfe40c888390d7e 0x1a7c43188ad07ee 0x4fc52987b30e46))) (q (q (w 0x2c8c005847706c6 0x1d440be80070f8e 0x1fc43da826b004e 0x1f8c2d6800f0e76) (w 0x18c00487dd0ff2 0x1e82003c7a10fa6 0x50a003c007008e 0x2e00982a1010a)) (q (w 0x1e62013c9830e59 0x1fc35f402b8012 0x1e6c3d1852d09c2 0x1c001879306c6) (w 0x15451040338056 0x1fc35f84dd07ee 0x241438e852d04da 0x6043cd87a30f26)))))))) (q (q (q (q (q (w 0xc032802b0066 0x24003802712f6 0x4c0128a208077 0xfdc38e806504da) (w 0x1a3c35f83a109ce 0xac1b1898d00fe 0x25ec2d180270f26 0x4c296879a8027)) (q (w 0xc01d802b094e 0x1940054013800e 0x129c00981810e3a 0x1e5400380270076) (w 0x1c1c02585ca8017 0x12ac456822d074e 0x294c2968267009a 0x1cb43a189350066))) (q (q (w 0x1e643ce879b0f26 0xc54d84a30b5a 0x1c005897b1306 0x24c402c40138012) (w 0x11ec45681ad0e0e 0x1df43a180ad14a6 0x1e643cd87930e5a 0x260c00984a30b5a)) (q (w 0x2c003800312f6 0x1c043cb87950012 0x1e0038619000e 0x1e82005c30d0061) (w 0x2524396401392ae 0x105c2c940258f42 0xd842488805054e 0x23e436786930e26)))) (q (q (q (w 0x291c0e786ad0d62 0x14b41be8acd06ce 0x1e643ce879b09ea 0x1c257802501d6) (w 0x4c2d687a10006 0x1a012c0091536 0xfc2008c0250022 0x1ce439580530016)) (q (w 0x2400184af0e6e 0x2bc4072400b9292 0x23541df8491088e 0x1c4437f868d0d7a) (w 0xc342ad88051556 0x14b41be83f10a36 0x1e743be879b00a6 0x12bc00587990f1e))) (q (q (w 0x242d68003000e 0xe00880130f42 0x8c3cc85fd0059 0x239a005c009095e) (w 0x1c21f800b022a 0xe3d080110006 0x2e00180470ff1 0x187a008c00f0e75)) (q (w 0x286413b82bf05ca 0x299452488250c7e 0x4e2d684af02fa 0x11d4011c59f1409) (w 0x640248039010a 0x1fc43f180130ea2 0x10fc54d801101d6 0xc0058007001e))))) (q (q (q (q (w 0x21401140258012 0x2400c80490072 0xa8418681f28033 0x14c0be801d0c7e) (w 0x1400c87890ea2 0x10fc012801108ea 0x1c001800f095e 0xfa002c0090016)) (q (w 0x1fc43f187c70026 0x4e00480eb1536 0x1d44591817d098d 0x61c13589508033) (w 0x1e243e380190102 0x1400580110026 0xc0078007095e 0x1e5c001c0030c32))) (q (q (w 0x186400187dc800b 0x163168003800a 0x1f1c59183630b85 0x5c3d04007822a) (w 0xda001c0050006 0x1a42f440058002 0xcc4006400b8542 0x54005400d80a6)) (q (w 0x21c15980588017 0xae415a80350656 0x74035800b03b2 0xaca005c00d00a6) (w 0x6c01082a1006a 0xc3fd400d80a6 0x8340218342801f 0x3c1358601064e)))) (q (q (q (w 0x1bc01740118f42 0x3ac345839e8027 0x64400480030fc6 0x23c01b401582f2) (w 0x2b941038043010e 0x4c3fc80150fd6 0x1b413580110fa6 0x3c01487a10f12)) (q (w 0x4e3e380091536 0xae419580870019 0x14c00e81db056a 0x2c01e8004801b) (w 0x1f1c009800d09f6 0x1a002c009001e 0x204c0228807003e 0x247c3f5869f0082))) (q (q (w 0x1f8c036817909b6 0x109420780290f42 0x3ac0048005001e 0xa400887d3038a) (w 0x1600284250f12 0x17401e800100c1 0x600787a1000a 0xc00086790f49)) (q (w 0xc30c80008007 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h32 h36 h44 h46 h58 h59 h64 h79 h81 h92 h100 h116 h120 h122 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721090 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1050 21),(R u120 Z2045 120),(R u120 Z3299 120)⟩,⟨Z400,(R u121 Z1274 121),(R Z2299 u46 46),Z3578⟩,⟨Z546,Z1543,(R Z2562 u58 58),Z3874⟩,⟨Z795,(R u36 Z1775 36),(R u120 (R Z2908 u116 116) 120),Z4054⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R u121 Z2106 121),Z3323⟩,⟨Z462,(R Z1339 u122 122),Z2374,Z3708⟩,⟨(R (R Z590 u28 28) u44 44),Z1586,Z2636,Z3911⟩,⟨Z820,(R (R u36 Z1844 36) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z1154,(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨Z488,(R u21 Z1461 21),(R u79 Z2415 79),Z3760⟩,⟨(R u79 Z648 79),(R Z1653 u92 92),Z2770,Z3944⟩,⟨Z926,(R u37 Z1909 37),(R u121 Z3150 121),Z4115⟩⟩,⟨⟨Z262,(R u120 Z1221 120),Z2255,Z3505⟩,⟨Z512,Z1518,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3810⟩,⟨Z721,(R u36 Z1724 36),(R Z2829 u56 56),(R Z4023 u20 20)⟩,⟨Z980,(R u37 Z1970 37),(R (R Z3233 u59 59) u64 64),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1064 85),(R u120 Z2053 120),Z3303⟩,⟨(R u1 Z408 1),Z1288,Z2358,Z3610⟩,⟨(R u79 Z551 79),Z1550,(R (R Z2588 u116 116) u122 122),Z3879⟩,⟨(R u79 Z807 79),Z1811,(R u57 Z2923 57),(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3331⟩,⟨Z470,Z1353,Z2383,Z3715⟩,⟨Z604,(R u79 Z1591 79),(R (R Z2644 u116 116) u123 123),Z3923⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4082⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1166 85),Z2198,Z3437⟩,⟨Z495,(R u85 Z1482 85),Z2420,Z3764⟩,⟨(R Z669 u69 69),(R Z1657 u92 92),(R u120 Z2791 120),Z3952⟩,⟨(R Z934 u81 81),(R u101 Z1932 101),(R (R Z3180 u58 58) u64 64),Z4122⟩⟩,⟨⟨Z287,Z1225,Z2262,Z3522⟩,⟨Z521,Z1527,Z2483,Z3821⟩,⟨(R u79 Z767 79),Z1729,(R u120 Z2839 120),(R Z4032 u20 20)⟩,⟨(R Z988 u81 81),(R u101 Z1988 101),Z3241,Z4148⟩⟩⟩,⟨⟨⟨Z35,Z1076,(R u57 Z2070 57),(R u120 Z3308 120)⟩,⟨(R u65 Z434 65),(R (R Z1310 u28 28) u58 58),Z2365,Z3654⟩,⟨(R u79 Z557 79),Z1571,(R (R Z2593 u116 116) u122 122),Z3883⟩,⟨(R u79 Z811 79),(R u36 Z1822 36),(R u57 Z2928 57),(R Z4066 u32 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1130 21),Z2154,Z3341⟩,⟨Z474,Z1378,Z2390,Z3721⟩,⟨Z613,Z1597,(R u37 (R u21 Z2716 21) 37),Z3929⟩,⟨Z903,(R u101 Z1895 101),(R u57 Z3112 57),Z4088⟩⟩,⟨⟨Z175,Z1180,(R Z2217 u123 123),Z3451⟩,⟨Z499,(R u85 Z1490 85),(R u79 Z2426 79),Z3778⟩,⟨(R Z693 u46 46),(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120),(R Z3958 u60 60)⟩,⟨(R Z959 u20 20),(R u101 Z1937 101),Z3187,Z4128⟩⟩,⟨⟨(R Z298 u69 69),Z1235,(R Z2271 u100 100),Z3563⟩,⟨(R Z533 u15 15),Z1533,Z2487,Z3833⟩,⟨(R u79 Z773 79),Z1757,Z2849,Z4037⟩,⟨Z1027,(R u101 Z1998 101),(R Z3262 u123 123),(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1086 21),(R u121 Z2093 121),Z3318⟩,⟨(R u65 Z450 65),(R (R Z1314 u28 28) u58 58),Z2370,Z3665⟩,⟨Z570,(R u79 Z1582 79),Z2613,(R Z3900 u20 20)⟩,⟨Z816,(R u36 Z1837 36),(R u121 Z2941 121),(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1141 21),(R Z2167 u122 122),Z3412⟩,⟨Z478,(R (R Z1391 u92 92) u123 123),Z2411,Z3739⟩,⟨Z618,Z1636,(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z4100⟩⟩,⟨⟨Z184,(R u120 Z1217 120),(R Z2222 u123 123),Z3458⟩,⟨Z503,Z1506,Z2435,Z3784⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),Z2806,(R Z4011 u60 60)⟩,⟨Z970,Z1958,(R Z3209 u122 122),Z4133⟩⟩,⟨⟨(R u79 Z335 79),(R u57 Z1251 57),Z2276,Z3570⟩,⟨Z542,Z1539,(R u121 Z2516 121),Z3861⟩,⟨Z777,Z1765,(R u120 Z2894 120),Z4048⟩,⟨(R (R Z1039 u92 92) u116 116),(R u36 Z2016 36),Z3294,(R Z4165 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 (R Z1059 u5 5) 21),Z2046,Z3300⟩,⟨Z403,(R u121 Z1277 121),(R u101 Z2317 101),Z3579⟩,⟨Z547,Z1544,(R Z2563 u58 58),Z3875⟩,⟨(R u79 Z804 79),Z1782,(R u120 Z2909 120),Z4056⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),Z2112,Z3325⟩,⟨Z463,(R (R Z1340 u92 92) u122 122),Z2375,Z3710⟩,⟨(R (R Z591 u28 28) u44 44),(R u79 Z1587 79),Z2639,(R Z3915 u60 60)⟩,⟨Z822,(R u37 Z1875 37),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),(R Z4077 u32 32)⟩⟩,⟨⟨Z139,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3433⟩,⟨Z489,(R u21 Z1467 21),Z2416,Z3761⟩,⟨Z650,(R Z1654 u92 92),Z2771,(R Z3946 u32 32)⟩,⟨Z927,(R u37 Z1911 37),Z3155,Z4117⟩⟩,⟨⟨(R Z270 u5 5),Z1222,Z2256,Z3517⟩,⟨Z515,Z1519,(R (R Z2459 u46 46) u64 64),Z3816⟩,⟨Z723,(R u36 Z1726 36),(R Z2830 u56 56),(R Z4024 u20 20)⟩,⟨Z982,(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64),(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1066 85),(R u120 Z2057 120),(R u120 Z3305 120)⟩,⟨(R u1 Z411 1),Z1294,Z2359,Z3620⟩,⟨Z554,Z1551,(R (R Z2589 u116 116) u122 122),Z3880⟩,⟨(R u79 Z808 79),(R Z1813 u100 100),(R u57 Z2924 57),Z4063⟩⟩,⟨⟨Z88,(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),Z3333⟩,⟨Z471,(R (R Z1363 u28 28) u59 59),Z2385,Z3716⟩,⟨Z606,Z1592,(R (R Z2645 u116 116) u123 123),Z3924⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),Z3105,Z4083⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1168 85),Z2201,Z3439⟩,⟨Z496,(R u85 Z1484 85),(R u79 Z2421 79),Z3769⟩,⟨Z671,(R Z1658 u92 92),(R u120 Z2792 120),Z3953⟩,⟨Z936,(R u101 Z1933 101),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4123⟩⟩,⟨⟨Z288,(R u120 Z1226 120),Z2265,Z3524⟩,⟨Z522,Z1529,Z2484,Z3823⟩,⟨(R u79 Z770 79),Z1732,(R u120 Z2840 120),(R Z4033 u20 20)⟩,⟨Z1016,(R u101 Z1995 101),(R Z3258 u123 123),(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1081 21),(R u57 Z2074 57),Z3309⟩,⟨(R u65 Z441 65),(R (R Z1311 u28 28) u58 58),Z2366,Z3656⟩,⟨Z558,(R (R Z1574 u15 15) u32 32),Z2594,Z3885⟩,⟨(R u79 Z812 79),(R u36 Z1824 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4068 u32 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1131 21),Z2158,Z3372⟩,⟨Z475,Z1384,Z2394,Z3722⟩,⟨(R Z614 u92 92),(R u79 Z1598 79),(R u37 (R u21 Z2719 21) 37),Z3930⟩,⟨(R Z906 u20 20),(R u101 Z1896 101),(R u57 Z3117 57),Z4090⟩⟩,⟨⟨Z178,Z1213,(R Z2219 u123 123),Z3452⟩,⟨Z500,(R u85 Z1493 85),(R u79 Z2427 79),Z3780⟩,⟨(R Z694 u46 46),(R u37 (R u1 Z1678 1) 37),Z2797,Z3959⟩,⟨Z967,(R u101 Z1938 101),(R Z3205 u122 122),(R Z4130 u60 60)⟩⟩,⟨⟨(R u79 Z331 79),(R u57 Z1239 57),(R Z2273 u100 100),Z3564⟩,⟨(R Z538 u15 15),Z1536,Z2488,Z3835⟩,⟨(R u79 Z774 79),Z1758,Z2850,Z4039⟩,⟨(R Z1036 u92 92),(R u101 Z1999 101),(R Z3263 u123 123),(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1103 85),(R u121 Z2096 121),Z3319⟩,⟨Z455,(R (R Z1336 u92 92) u122 122),Z2371,Z3668⟩,⟨(R Z587 u44 44),Z1583,(R Z2615 u59 59),Z3901⟩,⟨Z817,(R (R u36 Z1839 36) u44 44),(R u121 Z2942 121),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1142 21),(R Z2168 u122 122),Z3415⟩,⟨Z479,(R (R Z1392 u92 92) u123 123),(R u79 Z2412 79),Z3756⟩,⟨(R (R Z644 u5 5) u15 15),Z1646,(R u101 (R u85 Z2745 85) 101),(R Z3937 u60 60)⟩,⟨Z923,Z1905,(R u121 Z3138 121),Z4101⟩⟩,⟨⟨(R Z189 u100 100),(R u120 Z1218 120),Z2250,Z3488⟩,⟨Z504,Z1507,Z2444,Z3786⟩,⟨Z718,(R u101 (R u65 Z1704 65) 101),Z2823,(R Z4017 u20 20)⟩,⟨Z971,(R u37 Z1960 37),(R Z3210 u122 122),Z4134⟩⟩,⟨⟨(R Z349 u69 69),(R u121 Z1265 121),(R u37 Z2287 37),Z3572⟩,⟨(R u79 Z543 79),Z1540,(R Z2537 u81 81),Z3866⟩,⟨Z788,(R u36 Z1770 36),(R u120 Z2899 120),Z4049⟩,⟨(R (R Z1040 u92 92) u116 116),Z2020,(R u120 Z3295 120),(R Z4166 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1060 85),(R u120 Z2047 120),(R u120 Z3301 120)⟩,⟨Z404,(R u121 Z1280 121),Z2325,Z3598⟩,⟨Z548,Z1545,(R Z2565 u58 58),Z3876⟩,⟨(R u79 Z805 79),Z1808,(R u120 (R Z2910 u116 116) 120),Z4057⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),Z2117,Z3327⟩,⟨Z466,Z1341,Z2379,Z3712⟩,⟨Z595,Z1588,(R (R Z2641 u116 116) u123 123),Z3916⟩,⟨Z823,(R u37 Z1879 37),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4078 u32 32)⟩⟩,⟨⟨Z141,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3434⟩,⟨Z491,(R u85 Z1475 85),(R u79 Z2417 79),Z3762⟩,⟨(R u79 Z656 79),(R Z1655 u92 92),(R Z2776 u56 56),Z3950⟩,⟨Z929,(R u37 Z1912 37),Z3158,Z4119⟩⟩,⟨⟨Z284,(R u120 Z1223 120),Z2259,Z3519⟩,⟨Z516,Z1520,(R (R Z2460 u44 44) u64 64),Z3817⟩,⟨(R u79 Z751 79),(R u36 Z1727 36),(R u120 Z2837 120),(R Z4025 u20 20)⟩,⟨(R Z983 u81 81),(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1068 85),(R Z2059 u100 100),Z3306⟩,⟨(R u1 Z417 1),Z1305,Z2361,Z3652⟩,⟨(R u79 Z555 79),Z1553,(R (R Z2591 u116 116) u122 122),Z3881⟩,⟨(R u79 Z809 79),(R Z1814 u100 100),(R u57 Z2925 57),Z4064⟩⟩,⟨⟨(R u1 Z90 1),Z1128,(R (R Z2142 u46 46) u58 58),Z3337⟩,⟨Z472,(R (R Z1364 u28 28) u59 59),Z2387,Z3718⟩,⟨Z609,(R u79 Z1595 79),(R u36 Z2650 36),(R Z3925 u32 32)⟩,⟨Z883,(R u101 Z1891 101),(R u57 Z3106 57),Z4085⟩⟩,⟨⟨Z172,(R u85 Z1170 85),Z2205,Z3445⟩,⟨Z497,(R u85 Z1487 85),(R u79 Z2424 79),Z3774⟩,⟨Z677,(R u37 (R u1 Z1666 1) 37),(R u120 Z2793 120),Z3954⟩,⟨Z954,(R u101 Z1934 101),(R (R Z3183 u46 46) u58 58),Z4124⟩⟩,⟨⟨Z293,(R u120 Z1227 120),Z2268,Z3525⟩,⟨Z528,Z1530,Z2485,Z3825⟩,⟨(R u79 Z771 79),Z1755,(R u120 Z2841 120),Z4034⟩,⟨Z1018,(R u101 Z1996 101),(R Z3259 u123 123),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1083 21),(R u57 Z2076 57),(R u120 Z3310 120)⟩,⟨(R u65 Z447 65),(R (R Z1312 u28 28) u58 58),Z2367,Z3661⟩,⟨Z565,(R (R Z1577 u15 15) u32 32),Z2606,Z3886⟩,⟨(R u79 Z813 79),(R u36 Z1830 36),(R u121 Z2939 121),(R Z4069 u32 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),(R Z2164 u122 122),Z3375⟩,⟨Z476,(R (R Z1389 u92 92) u123 123),Z2399,Z3724⟩,⟨(R Z616 u92 92),(R u79 Z1599 79),(R u37 (R u21 Z2720 21) 37),Z3931⟩,⟨Z920,(R u101 Z1898 101),(R u57 Z3118 57),(R Z4097 u60 60)⟩⟩,⟨⟨Z179,(R u120 Z1215 120),(R Z2220 u123 123),Z3454⟩,⟨Z501,Z1496,(R u79 Z2428 79),Z3782⟩,⟨(R Z696 u46 46),(R u101 (R u65 Z1692 65) 101),Z2799,Z3960⟩,⟨Z968,(R u101 Z1939 101),(R Z3206 u122 122),Z4131⟩⟩,⟨⟨Z332,(R u57 Z1242 57),(R Z2274 u100 100),Z3566⟩,⟨(R u79 Z539 79),Z1537,(R u57 Z2490 57),Z3840⟩,⟨(R u79 Z775 79),(R Z1760 u100 100),Z2858,Z4041⟩,⟨(R (R Z1037 u92 92) u116 116),Z2009,Z3291,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1104 85),(R u121 Z2100 121),Z3321⟩,⟨Z459,(R (R Z1337 u92 92) u122 122),Z2372,Z3670⟩,⟨(R (R Z588 u28 28) u44 44),Z1584,(R Z2616 u59 59),(R Z3903 u32 32)⟩,⟨Z818,(R (R u36 Z1842 36) u44 44),(R u121 Z2943 121),(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1143 21),(R Z2169 u122 122),Z3424⟩,⟨Z480,(R Z1393 u123 123),Z2413,Z3758⟩,⟨(R u79 Z645 79),Z1647,(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨Z924,(R u37 Z1906 37),(R u121 Z3143 121),Z4102⟩⟩,⟨⟨Z258,Z1219,Z2252,Z3491⟩,⟨Z505,Z1510,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3787⟩,⟨Z719,Z1712,Z2824,(R (R Z4019 u20 20) u32 32)⟩,⟨Z972,(R u37 Z1961 37),Z3211,(R Z4138 u60 60)⟩⟩,⟨⟨Z366,(R u121 Z1268 121),(R u37 Z2291 37),Z3574⟩,⟨(R u79 Z544 79),Z1541,Z2541,Z3868⟩,⟨Z790,(R u36 Z1773 36),(R u120 Z2900 120),(R Z4050 u32 32)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u36 Z2022 36),Z3297,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1062 85),(R u120 Z2051 120),Z3302⟩,⟨Z405,(R Z1282 u81 81),Z2356,Z3608⟩,⟨(R u79 Z550 79),Z1546,Z2586,Z3878⟩,⟨(R u79 Z806 79),Z1809,(R u120 (R Z2911 u116 116) 120),Z4058⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1110 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3328⟩,⟨Z469,Z1352,Z2382,Z3713⟩,⟨Z598,(R u79 Z1589 79),(R (R Z2642 u116 116) u123 123),Z3918⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4081⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨Z492,(R u85 Z1478 85),(R u79 Z2418 79),Z3763⟩,⟨(R u79 Z657 79),Z1656,(R u120 Z2790 120),Z3951⟩,⟨(R Z932 u81 81),(R u37 Z1915 37),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4121 u60 60)⟩⟩,⟨⟨Z285,(R u120 Z1224 120),Z2261,Z3521⟩,⟨Z520,(R Z1521 u32 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3820⟩,⟨(R u79 Z756 79),(R u36 Z1728 36),(R u120 Z2838 120),(R (R Z4031 u20 20) u60 60)⟩,⟨(R Z985 u81 81),(R u101 Z1987 101),(R Z3237 u59 59),Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2067 57),(R u120 Z3307 120)⟩,⟨Z429,(R Z1309 u28 28),Z2362,Z3653⟩,⟨(R u79 Z556 79),Z1566,(R Z2592 u122 122),Z3882⟩,⟨(R u79 Z810 79),(R Z1815 u100 100),(R u57 Z2926 57),(R Z4065 u32 32)⟩⟩,⟨⟨(R u1 Z91 1),Z1129,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3339⟩,⟨Z473,(R (R Z1365 u28 28) u59 59),Z2388,Z3719⟩,⟨(R Z612 u92 92),(R u79 Z1596 79),(R u37 (R u21 Z2710 21) 37),Z3926⟩,⟨Z901,(R u101 Z1892 101),(R u57 Z3111 57),Z4086⟩⟩,⟨⟨Z173,(R u85 Z1171 85),Z2214,Z3446⟩,⟨Z498,(R u85 Z1488 85),Z2425,Z3776⟩,⟨Z683,(R u37 (R u1 Z1672 1) 37),(R u120 Z2794 120),Z3955⟩,⟨Z956,(R u101 Z1936 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4126⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1228 120),(R Z2270 u100 100),Z3540⟩,⟨Z532,Z1532,Z2486,Z3830⟩,⟨(R u79 Z772 79),Z1756,(R u120 Z2842 120),(R Z4035 u32 32)⟩,⟨Z1021,(R u101 Z1997 101),(R Z3260 u123 123),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1085 21),(R u57 Z2080 57),Z3317⟩,⟨(R u65 Z449 65),(R Z1313 u58 58),Z2368,Z3663⟩,⟨Z566,Z1580,Z2607,Z3896⟩,⟨Z815,(R u36 Z1831 36),(R u121 Z2940 121),(R Z4070 u32 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1140 21),(R Z2166 u122 122),Z3408⟩,⟨Z477,(R (R Z1390 u92 92) u123 123),Z2409,Z3735⟩,⟨(R Z617 u92 92),Z1601,(R u101 (R u85 Z2736 85) 101),Z3932⟩,⟨Z921,(R u101 Z1901 101),(R u121 Z3132 121),(R Z4098 u60 60)⟩⟩,⟨⟨Z181,Z1216,(R Z2221 u123 123),Z3456⟩,⟨Z502,Z1500,Z2429,Z3783⟩,⟨(R Z697 u46 46),(R u101 (R u65 Z1698 65) 101),Z2804,(R Z3987 u32 32)⟩,⟨Z969,(R u101 Z1940 101),(R Z3207 u122 122),Z4132⟩⟩,⟨⟨(R u79 Z334 79),(R u57 Z1245 57),(R Z2275 u100 100),Z3569⟩,⟨Z541,Z1538,Z2511,Z3854⟩,⟨(R u79 Z776 79),(R Z1761 u100 100),(R u120 Z2887 120),(R Z4047 u60 60)⟩,⟨(R Z1038 u116 116),Z2011,(R u120 Z3292 120),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1106 85),(R u121 Z2102 121),Z3322⟩,⟨Z460,(R (R Z1338 u92 92) u122 122),Z2373,Z3707⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1585 79),(R Z2618 u59 59),Z3907⟩,⟨Z819,(R (R u36 Z1843 36) u44 44),(R u121 Z2944 121),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),Z2170,Z3427⟩,⟨Z486,(R u21 Z1449 21),Z2414,Z3759⟩,⟨(R u79 Z647 79),Z1648,Z2753,(R Z3943 u20 20)⟩,⟨Z925,(R u37 Z1908 37),(R u121 Z3144 121),Z4114⟩⟩,⟨⟨Z261,Z1220,Z2253,Z3500⟩,⟨Z507,Z1517,(R (R Z2457 u44 44) u46 46),Z3789⟩,⟨Z720,(R u36 Z1723 36),Z2826,(R Z4021 u20 20)⟩,⟨Z979,(R u37 Z1969 37),(R (R Z3232 u59 59) u64 64),Z4139⟩⟩,⟨⟨Z383,(R u121 Z1271 121),(R u37 Z2296 37),Z3575⟩,⟨(R u79 Z545 79),Z1542,Z2548,Z3873⟩,⟨Z792,(R u36 Z1774 36),(R u120 (R Z2907 u116 116) 120),Z4052⟩,⟨(R u21 Z1046 21),(R u36 Z2029 36),(R u120 Z3298 120),(R u21 Z1046 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
