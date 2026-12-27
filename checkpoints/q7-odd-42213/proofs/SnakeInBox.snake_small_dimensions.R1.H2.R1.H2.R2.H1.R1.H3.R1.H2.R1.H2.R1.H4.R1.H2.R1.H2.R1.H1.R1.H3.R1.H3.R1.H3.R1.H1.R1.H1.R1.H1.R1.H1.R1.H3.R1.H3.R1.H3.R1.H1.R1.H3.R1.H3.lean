import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2704203 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187603) (lf 7584161895) (lf 123157382692916)) (node (lf 1204243) (lf 1153027620231151776) (lf 17181802684) (lf 15301804132)) (node (lf 1270064576834265106) (lf 1695823) (lf 3277119) (lf 1270064576834265106)) (node (lf 128104984289447) (lf 122060556427418) (lf 10201530392) (lf 128104984289447))) (node (node (lf 873787397950718084) (lf 4228358203) (lf 62129722662989) (lf 131954281152576)) (node (lf 46731190542357) (lf 6778560517) (lf 3162371) (lf 46731190542357)) (node (lf 1318945) (lf 5436465169) (lf 3211615) (lf 1318945)) (node (lf 1417261) (lf 14832804045) (lf 983068) (lf 1417261))) (node (node (lf 4764803079) (lf 33538661785629) (lf 69826572574767) (lf 983107)) (node (lf 117110136316053) (lf 5436399685) (lf 3227927) (lf 117110136316053)) (node (lf 15101075617) (lf 132506252353681) (lf 3219847) (lf 15101075617)) (node (lf 7449485359) (lf 53332689952801) (lf 15033172003) (lf 7449485359))) (node (node (lf 92919001325703) (lf 12953575611) (lf 9445818464107210014896) (lf 876630)) (node (lf 1237127) (lf 1695939) (lf 3162411) (lf 1237127)) (node (lf 10773132750418740527108) (lf 52232641470535) (lf 10200776728) (lf 10773132750418740527108)) (node (lf 97318524493969) (lf 486445941139210276) (lf 1597608) (lf 97318524493969)))) (node (node (node (lf 548871) (lf 32988906012708) (lf 8121032805) (lf 131953475846196)) (node (lf 3422740499) (lf 1597507) (lf 69827243663455) (lf 16107044966)) (node (lf 18143888236565) (lf 6375989319) (lf 3342661) (lf 18143888236565)) (node (lf 1044928033423917192) (lf 51133398294557) (lf 1376284) (lf 1044928033423917192))) (node (node (lf 2483200005) (lf 4501284810151336230938) (lf 13429720636300764741676) (lf 14228676692)) (node (lf 29139004465157) (lf 125908377247941) (lf 3252619) (lf 29139004465157)) (node (lf 35736342732817) (lf 5436448785) (lf 3309923) (lf 35736342732817)) (node (lf 4094009381) (lf 53332690001999) (lf 12080021539) (lf 4094009381))) (node (node (lf 10134560903) (lf 12685107381) (lf 110621361578709332567638062) (lf 14227783764)) (node (lf 954862087049461892) (lf 57179973926980) (lf 3277083) (lf 954862087049461892)) (node (lf 123708011454609) (lf 5704933395) (lf 98965710602256) (lf 123708011454609)) (node (lf 11879702695) (lf 53332488618016) (lf 835619) (lf 11879702695))) (node (node (lf 112161729912964) (lf 1564859) (lf 9445818463007429755056) (lf 1032278)) (node (lf 18143619768329) (lf 1925339) (lf 3309867) (lf 18143619768329)) (node (lf 99517145063557) (lf 51682885648406) (lf 98966247473176) (lf 99517145063557)) (node (lf 132503030849681) (lf 129757741613220) (lf 15302197348) (lf 132503030849681)))) (node (node (node (lf 1106053) (lf 103915996881045) (lf 1925227) (lf 13087801408)) (node (lf 1220629) (lf 811075) (lf 69827176546398) (lf 16108052592)) (node (lf 33537050976269) (lf 7449731087) (lf 3260747) (lf 33537050976269)) (node (lf 368675) (lf 51132995575837) (lf 1597468) (lf 368675))) (node (node (lf 10000343173) (lf 104466222637210) (lf 16175177901) (lf 15033983072)) (node (lf 83417800140907063963435012) (lf 1630279) (lf 3326211) (lf 83417800140907063963435012)) (node (lf 53328528744465) (lf 7583965201) (lf 3342701) (lf 53328528744465)) (node (lf 11879686309) (lf 69825364418639) (lf 548899) (lf 11879686309))) (node (node (lf 1122313) (lf 12685058221) (lf 62129856946257) (lf 14227955796)) (node (lf 1252013892092182534) (lf 647245) (lf 3227941) (lf 1252013892092182534)) (node (lf 417827) (lf 51132995510293) (lf 9664380944) (lf 417827)) (node (lf 1450033) (lf 9445746397716005126304) (lf 16107462768) (lf 1450033))) (node (node (lf 113811198713999) (lf 35738356162593) (lf 811091) (lf 15772418144)) (node (lf 17593863946248) (lf 7315529805) (lf 3326257) (lf 17593863946248)) (node (lf 1368103) (lf 15034163412) (lf 116558433779736) (lf 1368103)) (node (lf 106114751766673) (lf 495453140528414758) (lf 16107503728) (lf 106114751766673)))) (node (node (node (lf 1335431) (lf 103366241058964) (lf 1007723) (lf 125357211287616)) (node (lf 46731190509587) (lf 5704884293) (lf 17248952545) (lf 1925246)) (node (lf 855771900466610318) (lf 16040714383) (lf 3178845) (lf 855771900466610318)) (node (lf 1433773) (lf 15101305051) (lf 15301640220) (lf 1433773))) (node (node (lf 13221798021) (lf 33539064504349) (lf 69826572574823) (lf 876611)) (node (lf 117108257235091) (lf 6912794631) (lf 3227925) (lf 117108257235091)) (node (lf 12953329817) (lf 123709085573265) (lf 3285391) (lf 12953329817)) (node (lf 15906349229) (lf 15101321423) (lf 14227767331) (lf 15906349229))) (node (node (lf 1677860873) (lf 69823350956079) (lf 508966138500743216) (lf 14228111444)) (node (lf 10268893319) (lf 1695949) (lf 3227943) (lf 10268893319)) (node (lf 1351717) (lf 50583239688212) (lf 15771762704) (lf 1351717)) (node (lf 62126769446929) (lf 1876069) (lf 1335422) (lf 62126769446929))) (node (node (lf 44533509398537) (lf 35738289045536) (lf 8523833435) (lf 15301656676)) (node (lf 972861642219094152) (lf 3984911095072614285324) (lf 3309875) (lf 972861642219094152)) (node (lf 11342766215) (lf 6241869907) (lf 10201382936) (lf 11342766215)) (node (lf 132504104607913) (lf 62129454243941) (lf 12080144436) (lf 132504104607913))))) (node (node (node (node (lf 286725) (lf 11289668610479358230546) (lf 8121032807) (lf 125356405981236)) (node (lf 1543675923) (lf 9445602264933595480224) (lf 17181671612) (lf 15301853284)) (node (lf 12550627475) (lf 5436465223) (lf 3326271) (lf 12550627475)) (node (lf 97318121808009) (lf 1810525) (lf 10201579544) (lf 97318121808009))) (node (node (lf 1409359877) (lf 4094124083) (lf 62129722662957) (lf 12885884992)) (node (lf 29138736029701) (lf 55531042086981) (lf 3187075) (lf 29138736029701)) (node (lf 18143888220177) (lf 62128917192783) (lf 3277151) (lf 18143888220177)) (node (lf 3288703013) (lf 1826911) (lf 1032220) (lf 3288703013))) (node (node (lf 2617434119) (lf 11658630518499585654812) (lf 69826438291535) (lf 1597560)) (node (lf 117110136283269) (lf 4765294601) (lf 3277079) (lf 117110136283269)) (node (lf 106113677861009) (lf 1008921229322190992) (lf 9663905808) (lf 106113677861009)) (node (lf 4228243495) (lf 53332622934096) (lf 15033720928) (lf 4228243495))) (node (node (lf 84122371432581) (lf 12953575599) (lf 8892402629997261095088) (lf 1925206)) (node (lf 1253401) (lf 1794255) (lf 3195179) (lf 1253401)) (node (lf 10773348923200854310916) (lf 47834326425623) (lf 10200834072) (lf 10773348923200854310916)) (node (lf 132503030849705) (lf 129757943210180) (lf 14228455508) (lf 132503030849705)))) (node (node (node (lf 286739) (lf 32988906012692) (lf 8121098345) (lf 12080578612)) (node (lf 10134659219) (lf 565315) (lf 69827243663423) (lf 983142)) (node (lf 33537319477269) (lf 7449731143) (lf 3162443) (lf 33537319477269)) (node (lf 1044931881915957384) (lf 53332555767885) (lf 12080021532) (lf 1044931881915957384))) (node (node (lf 4630683653) (lf 12819341499) (lf 16175177957) (lf 704579)) (node (lf 46731190509573) (lf 125908377182341) (lf 3260675) (lf 46731190509573)) (node (lf 53328528777233) (lf 62128917192781) (lf 3342691) (lf 53328528777233)) (node (lf 3020201997) (lf 69825498701911) (lf 12080930868) (lf 3020201997))) (node (node (lf 11208302727) (lf 106115557138605) (lf 132507191861423) (lf 123159530176596)) (node (lf 1237015) (lf 57179302821896) (lf 3293467) (lf 1237015)) (node (lf 1335331) (lf 6107619411) (lf 105562780467216) (lf 1335331)) (node (lf 12819243183) (lf 123710025212113) (lf 1335398) (lf 12819243183))) (node (node (lf 9731956871) (lf 1564847) (lf 1007715) (lf 125359358771296)) (node (lf 18143619751945) (lf 1053962173398220994) (lf 3326251) (lf 18143619751945)) (node (lf 125906229469349) (lf 47834259308566) (lf 105563317338136) (lf 125906229469349)) (node (lf 106114751766697) (lf 1062977070777794724) (lf 1376358) (lf 106114751766697)))) (node (node (node (lf 1335429) (lf 12617949348) (lf 893035) (lf 116561118134336)) (node (lf 15944596496403) (lf 1614019) (lf 69827176546366) (lf 983147)) (node (lf 51131384569877) (lf 4058707078566841466894) (lf 3293515) (lf 51131384569877)) (node (lf 483373) (lf 105180088500219139439820828) (lf 14227767324) (lf 483373))) (node (node (lf 10000375941) (lf 1548349) (lf 15906676909) (lf 15302418532)) (node (lf 83418980732527781374738436) (lf 5839118407) (lf 3350935) (lf 83418980732527781374738436)) (node (lf 53330676293657) (lf 62128917192721) (lf 3211631) (lf 53330676293657)) (node (lf 12685025453) (lf 12913153249393756520526) (lf 1597475) (lf 12685025453))) (node (node (lf 1677795335) (lf 864795044787683500) (lf 508967238281003088) (lf 15772319828)) (node (lf 1252047976952643590) (lf 745549) (lf 3309861) (lf 1252047976952643590)) (node (lf 811043) (lf 50583239802948) (lf 123154966773776) (lf 811043)) (node (lf 62126769446959) (lf 9445746396616225063072) (lf 983075) (lf 62126769446959))) (node (node (lf 13892706439) (lf 35738221944865) (lf 811059) (lf 131956428636256)) (node (lf 17593863929864) (lf 6241755205) (lf 3195187) (lf 17593863929864)) (node (lf 1324083581831888902) (lf 14564360344) (lf 10201251864) (lf 1324083581831888902)) (node (lf 132504104607917) (lf 468430992672604198) (lf 1376376) (lf 132504104607917)))) (node (node (node (lf 1597575) (lf 103366241058964) (lf 1941739) (lf 12885737536)) (node (lf 46732801122323) (lf 6778626117) (lf 17248952513) (lf 16107110512)) (node (lf 999887088542466190) (lf 1712209) (lf 3195229) (lf 999887088542466190)) (node (lf 1532077) (lf 14832853205) (lf 835612) (lf 1532077))) (node (node (lf 1105927) (lf 35738221977645) (lf 62129856897103) (lf 1925187)) (node (lf 117110136283283) (lf 56630687948871) (lf 3277077) (lf 117110136283283)) (node (lf 15100813465) (lf 132505178595473) (lf 3342703) (lf 15100813465)) (node (lf 1433647) (lf 123160269373646) (lf 14228414548) (lf 1433647))) (node (node (lf 9739988966106397196292) (lf 1432179870104240174) (lf 141303419347177) (lf 15033172054)) (node (lf 1253527) (lf 1679555) (lf 3260711) (lf 1253527)) (node (lf 29140078338053) (lf 120960776315076) (lf 131951059927056) (lf 29140078338053)) (node (lf 11215908654132681342992) (lf 486445941139456068) (lf 12080971828) (lf 11215908654132681342992))) (node (node (lf 7674638256168252850316) (lf 35738154827808) (lf 8523833403) (lf 15301697636)) (node (lf 972865490711134344) (lf 15906513101) (lf 3244349) (lf 972865490711134344)) (node (lf 783718705347707014) (lf 8255152219) (lf 10201423896) (lf 783718705347707014)) (node (lf 132503030800529) (lf 66527500755045) (lf 13087703092) (lf 132503030800529))))) (node (node (node (node (lf 548869) (lf 1482805) (lf 66528037642341) (lf 12080431156)) (node (lf 3422724115) (lf 1153027620231053472) (lf 15839494332) (lf 876646)) (node (lf 14698111123) (lf 6376005711) (lf 3350935) (lf 14698111123)) (node (lf 792726454291169416) (lf 53332555817045) (lf 286748) (lf 792726454291169416))) (node (node (lf 2483101701) (lf 4228341811) (lf 62129722466349) (lf 12885934144)) (node (lf 46730922074117) (lf 55531042021381) (lf 3195139) (lf 46730922074117)) (node (lf 35736342732825) (lf 6510223437) (lf 3318163) (lf 35736342732825)) (node (lf 4094042157) (lf 53332690034775) (lf 1376291) (lf 4094042157))) (node (node (lf 4764917767) (lf 106115557187765) (lf 69826438291503) (lf 1032259)) (node (lf 810731505810817156) (lf 7047094343) (lf 3293463) (lf 810731505810817156)) (node (lf 123705863905425) (lf 5839167571) (lf 10939924496) (lf 123705863905425)) (node (lf 7449468967) (lf 53332622934048) (lf 15301640227) (lf 7449468967))) (node (node (lf 92919001325701) (lf 1581247) (lf 9445818464107209818288) (lf 16107044950)) (node (lf 18143619768341) (lf 1925327) (lf 3244331) (lf 18143619768341)) (node (lf 99517413531813) (lf 52232641372183) (lf 10939990040) (lf 99517413531813)) (node (lf 106114751783057) (lf 129757943210148) (lf 1376342) (lf 106114751783057)))) (node (node (node (lf 548883) (lf 29140413874196) (lf 132506789388457) (lf 12080627764)) (node (lf 10403094675) (lf 581699) (lf 69827243532351) (lf 1032294)) (node (lf 51129505521685) (lf 5302181903) (lf 3195211) (lf 51129505521685)) (node (lf 1044931881915941000) (lf 53332555767837) (lf 12885426204) (lf 1044931881915941000))) (node (node (lf 4630814725) (lf 12685107355) (lf 132507057823917) (lf 1597526)) (node (lf 46732801187861) (lf 954875284410613892) (lf 3293443) (lf 46732801187861)) (node (lf 53330676293661) (lf 7584096337) (lf 3178861) (lf 53330676293661)) (node (lf 7315234853) (lf 69825498701903) (lf 12885426211) (lf 7315234853))) (node (node (lf 11208351879) (lf 12953559221) (lf 131407344681134) (lf 125358553464916)) (node (lf 47830433718291) (lf 57179973926920) (lf 3326235) (lf 47830433718291)) (node (lf 303139) (lf 5839151123) (lf 13087408144) (lf 303139)) (node (lf 11745419407) (lf 8302034753247350751392) (lf 1925155) (lf 11745419407))) (node (node (lf 11745239183) (lf 1581121) (lf 1007699) (lf 15033221216)) (node (lf 17593863946260) (lf 5436448837) (lf 3178801) (lf 17593863946260)) (node (lf 125906229436549) (lf 51682885550102) (lf 10201096216) (lf 125906229436549)) (node (lf 97318390276241) (lf 61029808136231) (lf 1376363) (lf 97318390276241)))) (node (node (node (lf 1597573) (lf 12617949332) (lf 909419) (lf 12885606464)) (node (lf 29138736029715) (lf 1630403) (lf 69827176415294) (lf 1925240)) (node (lf 2213753419977885646860) (lf 14966989007) (lf 3342667) (lf 2213753419977885646860)) (node (lf 483363) (lf 12839366271999406604316) (lf 704540) (lf 483363))) (node (node (lf 11074183301) (lf 35738222026805) (lf 8855504637150434525356) (lf 835651)) (node (lf 83418980840616371454885892) (lf 6912925767) (lf 3293449) (lf 83418980840616371454885892)) (node (lf 53330676293649) (lf 101553901350691461298487312) (lf 3244399) (lf 53330676293649)) (node (lf 15906250925) (lf 12913288357932669026382) (lf 1335363) (lf 15906250925))) (node (node (lf 13745036271621) (lf 1564735) (lf 508967238281003056) (lf 131955623329876)) (node (lf 10268893331) (lf 647235) (lf 3326245) (lf 10268893331)) (node (lf 1351843) (lf 50583239802900) (lf 125353990062096) (lf 1351843)) (node (lf 35737416605713) (lf 6913040483) (lf 1335416) (lf 35737416605713))) (node (node (lf 13892968591) (lf 35738289143856) (lf 679987) (lf 15033368672)) (node (lf 720660063086346376) (lf 7315497029) (lf 3227955) (lf 720660063086346376)) (node (lf 11745435815) (lf 15034163352) (lf 123155503644696) (lf 11745435815)) (node (lf 132503030833297) (lf 495453140528185382) (lf 1376382) (lf 132503030833297)))) (node (node (node (lf 1335443) (lf 1368215) (lf 1958123) (lf 12885778496)) (node (lf 15944596496389) (lf 6778691653) (lf 17248821441) (lf 16107159664)) (node (lf 999903581619568790) (lf 6510223439) (lf 3277149) (lf 999903581619568790)) (node (lf 1532067) (lf 15101305045) (lf 1925148) (lf 1532067))) (node (node (lf 1543577607) (lf 35738221977629) (lf 62129856897071) (lf 16107044931)) (node (lf 99516071190661) (lf 56630687883271) (lf 3326229) (lf 99516071190661)) (node (lf 12953329809) (lf 132506252353741) (lf 3252619) (lf 12953329809)) (node (lf 3288719399) (lf 1843297) (lf 704547) (lf 3288719399))) (node (node (lf 84122371432583) (lf 1432213954964701230) (lf 141303419347121) (lf 15301640278)) (node (lf 10268893319) (lf 1794253) (lf 3309863) (lf 10268893319)) (node (lf 55528894341157) (lf 120960776315028) (lf 9664659472) (lf 55528894341157)) (node (lf 11216124826914795126800) (lf 486445941139456036) (lf 12886278208) (lf 11216124826914795126800))) (node (node (lf 7674638256168252850312) (lf 869299194305052832) (lf 15906611389) (lf 15772450916)) (node (lf 972865490711117960) (lf 15906480325) (lf 3277117) (lf 972865490711117960)) (node (lf 97318121824421) (lf 6376087635) (lf 15771828248) (lf 97318121824421)) (node (lf 8855234388183685070992) (lf 7047274597) (lf 116560312827956) (lf 8855234388183685070992))))) (node (node (node (node (lf 155655) (lf 29140480991253) (lf 7584161893) (lf 15772057652)) (node (lf 1812127763) (lf 1153027620096835744) (lf 140753327849660) (lf 1925222)) (node (lf 119859250946194) (lf 7449747535) (lf 3227973) (lf 119859250946194)) (node (lf 1044931881915957412) (lf 53332555816989) (lf 1335324) (lf 1044931881915957412))) (node (node (lf 4630585349) (lf 8254906427) (lf 13429734148749316948012) (lf 14227767363)) (node (lf 46732801155093) (lf 97926681115943859833552900) (lf 3227907) (lf 46732801155093)) (node (lf 53328528777241) (lf 7583965261) (lf 3342687) (lf 53328528777241)) (node (lf 7315267629) (lf 69825498701915) (lf 1376419) (lf 7315267629))) (node (node (lf 4765048839) (lf 12953559227) (lf 110620845065368920025317422) (lf 1597566)) (node (lf 954846693886673028) (lf 5436399625) (lf 3326231) (lf 954846693886673028)) (node (lf 123708011454617) (lf 6107603027) (lf 11275468816) (lf 123708011454617)) (node (lf 7449600047) (lf 53332622835744) (lf 15302156388) (lf 7449600047))) (node (node (lf 92919001391241) (lf 12953575599) (lf 9445818464106941382832) (lf 983126)) (node (lf 13745439023113) (lf 1794243) (lf 3260715) (lf 13745439023113)) (node (lf 125905692598437) (lf 51682885648454) (lf 11275534360) (lf 125905692598437)) (node (lf 132504104607919) (lf 127558718357668) (lf 15033761888) (lf 132504104607919)))) (node (node (node (lf 9518817198302440767492) (lf 32988905898004) (lf 15638233256) (lf 12885450816)) (node (lf 84672462880915) (lf 680003) (lf 69826438225983) (lf 16107044971)) (node (lf 51131384602653) (lf 7449862223) (lf 3244363) (lf 51131384602653)) (node (lf 385069) (lf 53332555702301) (lf 548892) (lf 385069))) (node (node (lf 9463472261) (lf 12819325083) (lf 16175177933) (lf 15033172035)) (node (lf 46732801122309) (lf 1026932878448541828) (lf 3318163) (lf 46732801122309)) (node (lf 35736342700049) (lf 6510223377) (lf 3309933) (lf 35736342700049)) (node (lf 7315365933) (lf 69825364451415) (lf 12886237248) (lf 7315365933))) (node (node (lf 7305658333200028598407) (lf 12953559213) (lf 1974385) (lf 14227914836)) (node (lf 47830433718279) (lf 57179973910536) (lf 3178789) (lf 47830433718279)) (node (lf 319523) (lf 1744981) (lf 116557896908816) (lf 319523)) (node (lf 8781505959783715618958) (lf 9445746397716005191840) (lf 1925283) (lf 8781505959783715618958))) (node (node (lf 13892722831) (lf 35738356260897) (lf 1007667) (lf 15033262176)) (node (lf 13745371906056) (lf 6241787981) (lf 3211569) (lf 13745371906056)) (node (lf 8412490009117514285188) (lf 123709622493337) (lf 13087473688) (lf 8412490009117514285188)) (node (lf 132503030833321) (lf 495453140528414790) (lf 1925288) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 12148048020) (lf 876643) (lf 123158187999296)) (node (lf 46730922074131) (lf 1613893) (lf 69826371108926) (lf 1032299)) (node (lf 3394471143134332141588) (lf 16040730831) (lf 3211601) (lf 3394471143134332141588)) (node (lf 10994736881380318609442) (lf 12839352759550854397980) (lf 15033171996) (lf 10994736881380318609442))) (node (node (lf 13221666949) (lf 35738222026781) (lf 1957999) (lf 1597542)) (node (lf 99516071190675) (lf 5839052807) (lf 3178773) (lf 99516071190675)) (node (lf 10805780625) (lf 132506252353743) (lf 3260783) (lf 10805780625)) (node (lf 12684992677) (lf 15101321435) (lf 1597603) (lf 12684992677))) (node (node (lf 1677795333) (lf 69823350956091) (lf 508967238012370992) (lf 14228062292)) (node (lf 10268893331) (lf 12175328519692063703106) (lf 3211559) (lf 10268893331)) (node (lf 1368227) (lf 46734747664404) (lf 9664512016) (lf 1368227)) (node (lf 62126769446957) (lf 106993846205060452603936802) (lf 1032227) (lf 62126769446957))) (node (node (lf 927837190414786694) (lf 35738289143840) (lf 67076786634802) (lf 15033417824)) (node (lf 972865490711134356) (lf 7315628109) (lf 3277107) (lf 972865490711134356)) (node (lf 96218610196615) (lf 6376104027) (lf 125354526933016) (lf 96218610196615)) (node (lf 106114751733905) (lf 1908841) (lf 105565196386356) (lf 106114751733905)))) (node (node (node (lf 1597587) (lf 12752044182) (lf 1941613) (lf 15772155968)) (node (lf 29139004497941) (lf 5704818693) (lf 141303352131776) (lf 1032312)) (node (lf 999903581619536014) (lf 7583965263) (lf 3342685) (lf 999903581619536014)) (node (lf 1053944579064430754) (lf 15101305037) (lf 16107044892) (lf 1053944579064430754))) (node (node (lf 2617319431) (lf 35738221912093) (lf 69826572574799) (lf 16107724912)) (node (lf 117108257235077) (lf 13826056386) (lf 3211543) (lf 117108257235077)) (node (lf 15100813457) (lf 123709085556881) (lf 3187075) (lf 15100813457)) (node (lf 4228259887) (lf 53332690051105) (lf 1335382) (lf 4228259887))) (node (node (lf 92918464454791) (lf 12953575611) (lf 9445818464107210014928) (lf 835670)) (node (lf 1237139) (lf 1925325) (lf 3326247) (lf 1237139)) (node (lf 55528894275589) (lf 120960574849172) (lf 9664708624) (lf 55528894275589)) (node (lf 106114751783081) (lf 468429893160960036) (lf 1376323) (lf 106114751783081))) (node (node (lf 7674638256168252833928) (lf 1153027620231151792) (lf 17181802716) (lf 131956697071716)) (node (lf 1270064574820999186) (lf 15906480269) (lf 3211583) (lf 1270064574820999186)) (node (lf 92919941079177) (lf 14967070875) (lf 131951596797976) (lf 92919941079177)) (node (lf 3959857203) (lf 66528037642343) (lf 12080300084) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1682350c2b506cd 0x29c07646a3847a 0x1a9e1a283688d4b 0x58a354c46d0929) (w 0x3c25084a3099e 0x1ab621c84928d57 0xd742158037055d 0x3c2357c47f06b6)) (q (w 0x11d41b446b180b2 0x1ad61a283548d67 0x1ade06a80d90041 0x8f435cc09f0415) (w 0x14e426d46bb88ea 0x1824215860289b7 0x1afe09d80fa8d7b 0x9861308267033d))) (q (q (w 0xfba133c13901f5 0x3041ae46c187aa 0x19d40a086228d87 0x1b1e2a0850c8d8b) (w 0x3ec09d82670c2d 0x1b2623883de84cf 0xd9c365c46d0921 0x1b3e1a283568d9b)) (q (w 0x342368c3fb0cd5 0x3042c946d3897e 0x7ac0cf46d58b16 0x1b5e0fc828683d7) (w 0x11bc0ff849104b9 0x1b66215848684bb 0x1962257c4af0989 0x144a262c60d0182)))) (q (q (q (w 0x65c16b84e90a4a 0x1b7605d82148db7 0xc3618683110d99 0x13aa188c24d0905) (w 0xd9a275c1970966 0x5e410f46cd8d52 0x13a370c2650dbf 0x11cc1ef46e382f2)) (q (w 0x130629e84c08dcb 0x131a373c439092d 0x1ba606884c78966 0x820d8c1b1033d) (w 0x87a321c5d50c86 0x51c2fb46eb82ea 0x55c0c446ed8c02 0x107c24346ef82aa))) (q (q (w 0x1bce23c84948de3 0x11a2274c4e9032d 0xda237ac43103de 0x18b435b46f78d52) (w 0x191c35b46f98b7e 0xdfe1bf83ba8d6f 0x129a1ddc4750415 0x3c27286fb8a7a)) (q (w 0x1bfe128819e8dfb 0x1bfa380c38306bd 0x1bec28746ff8492 0xd9a37dc2d7001e) (w 0x4b42b047038756 0x12c625984b08e0b 0x12ce1c680ad06a9 0x1582383c32d078d))))) (q (q (q (q (w 0x4cc1e24709815a 0x4cc19683c88e17 0x1c3e0e8827a8e1b 0xf1a388c0cb01e1) (w 0x2842c547138666 0x12a4253800e8e2b 0x12a614e8602894f 0x3b238bc4eb0a75)) (q (w 0x1bf40cb47198196 0x1c6e07482ca8dfb 0x65a38ec32d0591 0x11ac1ed44e589ca) (w 0x143e28782d68e3f 0x168a390c245033d 0xd410a4723871a 0x6de0db82148e4b))) (q (q (w 0x632393c0a70419 0x1632394c05103a2 0x1c52395c133024e 0x10cc1f24715814e) (w 0x1cbe23784948e5b 0x128625184a1001d 0x3b2251c38d06a9 0x1c5a398c0cb0122)) (q (w 0x12540e3844704ae 0x4cc38347178922 0x1cd605180f28e67 0xf0a39bc1d904f5) (w 0xeac2fa47398756 0xe3435a473b8bca 0x19c03e473d815a 0xb5c36385208e7f)))) (q (q (q (w 0x1d06065836a8d8f 0x1c823a1c1cd00ed 0x7ec39f424b8496 0x1cfe1a2836a8e43) (w 0xf723a2c0ad0b45 0x11c41f7474788e6 0x6d4240474986d6 0x1d36036807c8e97)) (q (w 0x84a3a7c4390921 0x1b241ab47258e4a 0xf541f846c9853a 0x66c0b782128ea3) (w 0x110c22286da8337 0x1d5623883f28ea7 0x9823abc46b07dd 0x1d66140828703e6))) (q (q (w 0x1d6e07d803101ed 0xa0414381f104c1 0x1d7e03681ce8ebb 0x1d861a983830905) (w 0x12023b1c2b506d9 0xad41b547658856 0x6c60e581b08ecf 0xfd2258c4b1001d)) (q (w 0x5b410b4769856a 0xcc421c84568ed7 0x6de0db82168edb 0x5c43b7c255043d) (w 0x1dce21c84548ee3 0x47a3bac2b50c35 0x1dde135821f039a 0xfca0e4c1c9043d)))))) (q (q (q (q (q (w 0x1dee15a877987aa 0xfd239fc2b50e7d 0xe741ae477d8872 0x93c123819e8eff) (w 0x98c0e482848f03 0x1e0e132821e8393 0x1d0a3c2c24d0429 0x10742264743809a)) (q (w 0xa5614a82be889b 0xaba156c2930559 0x55c0bd42af8526 0xafe20d843482f7) (w 0x6c20b7c15502dd 0x104c21441b182aa 0x109e20984268853 0x80a0b9c14f02e5))) (q (q (w 0xa2c153420382a2 0x5860a68160854f 0x111a21ac4150891 0x105c1eb4447882a) (w 0x58e0a6816287af 0x1ada224c0e10dc1 0xff43bd46b78bb2 0x1d2e128874a8dc3)) (q (w 0x1aba0cdc19d0335 0xec4186419d85ce 0x1abe20a8752861b 0x1aaa3a9c4010ed9) (w 0x12b400746ab829a 0x1296252800e895b 0x65a007c4ab001d 0x138c0cb44ab89c2)))) (q (q (q (w 0x65e273819689c3 0x80a271c4f50405 0x13cc10144e789ee 0x80e27c820289e7) (w 0xb5a27ac50b05ad 0x144416b44f78a1a 0x142e28982d689f3 0xf5a16bc51505ad)) (q (w 0x14a41eb450d8a56 0x12ae29f84aa87af 0x146a27ac53f09e9 0x150425245118a82) (w 0x13862a084e0894b 0x13da279c54109e5 0x14f425c44f78a82 0x134629e84d08973))) (q (q (w 0x141a26cc53d09b1 0x14f427145078a7a 0x144e29c853689c7 0x65a007c539001d) (w 0x14e427c41978a72 0x12d629284b489f3 0x12b2265c5250995 0x149428544ad8a4a)) (q (w 0x140e28285028a17 0x133226ac50509a9 0x141426f44cd8a0a 0x12f628284bc89bf) (w 0x82278c50509e1 0xa4c01042e185c2 0x14162d980208527 0x82144c2890041))))) (q (q (q (q (w 0xb9c01042db85b6 0x14562f0802085cf 0x8228dc6330041 0x184401045258c52) (w 0x14ae32380208a53 0x8229bc63f0041 0x18dc01045398c5a 0x14fe2b780208a7b)) (q (w 0x822a0c6310041 0x1534010456f8bf6 0x862c880208a9b 0xbaa00fc01f05d5) (w 0x5417545918b6e 0x6e00d82ea802b 0x1412175c5cf0b21 0x16d414445058296))) (q (q (w 0x14360a9850c8513 0x14521ebc15307ad 0x171c28d45158b4e 0x14962dd85248a37) (w 0x14aa294c5af0a51 0x174429b452b8bb2 0x14e62df85388a6f 0x14fa29ec5cb0a79)) (q (w 0x170c2a0453f8aca 0x15be2d5856e8a83 0x822a2c5450a99 0xb740ce40218b0e) (w 0x1536239820c833b 0x164610081ff0df9 0x5400d801f0c85 0x6e424145b38d2a)))) (q (q (q (w 0x8f413d45b5857e 0x69c17a86da8b6f 0x173e1ee83df0826 0x129a2f0c2b50c09) (w 0xda41b6834d056e 0x184614e86828bf7 0x11fa314c169042d 0x98c14245b58b6a)) (q (w 0x1e04318c1e50c5b 0xd410946338eba 0xd1c37d419b8336 0xcb416743478692) (w 0x86c0ac83de8693 0xd641a9809108e2 0x66e0cd82148c6f 0x7960f881e5033d))) (q (q (w 0xb5a0f8c3a70de5 0x114a31fc3230656 0x27407946478842 0x104c20a84548de7) (w 0x34c00784c28df7 0x142c29784288dfb 0x14be1d383c48853 0x3c25d476d870a)) (q (w 0x14be1c3852e8977 0xfba3bdc0930959 0x1e261ea87878872 0x5400d801f0a51) (w 0x5400d852a8f17 0xe0c1aa478d8d32 0x1e4620f84528f1f 0x1e4e0df81c10925))))))) (q (q (q (q (q (q (w 0x1e56147828b06a5 0x1e5e0df81c1092d 0x104c27a852d084d 0x1e6625584ec8a5b) (w 0x1d7a213c1a7084d 0x105c1ee475f84d6 0x138e27184e48f37 0x12ec05a4225844a)) (q (w 0x12ee02283f2816b 0x1e760e081bd0ea1 0xd1a3cfc3d507b9 0x1e541aa83590546) (w 0xc2418783ee8f43 0x12ee02184ba8f47 0xf6a3d2c02b07bd 0xc7428747a787aa))) (q (q (w 0x1eae12682128f53 0x1eb617982f707c1 0x104c21384eb0a61 0x106420a8490884f) (w 0x95c23d84948833 0x189424d869c8a63 0x1ec617b83da8f5f 0x12423d9c3d50975)) (q (w 0x1ed61d683c7060e 0xa4a3cdc4130f35 0x2ec28d40398072 0xe60aa80388f6f) (w 0x183a3c5c61f0f15 0x11ec24947b984f2 0x1ef629d84468f77 0x7c00a801b0a71)))) (q (q (q (w 0x99413f47bf8cc6 0x1f0e15082ca8f83 0xaba3e2c3050789 0xe9c28547c7802a) (w 0x7c3c647c9875a 0x79c0cf478d8d32 0x55410941f383e6 0x1f36036807a8f97)) (q (w 0x9e23e7c05301e1 0x1e54313479d8f3a 0x1f4e17e82ae8fa3 0x1f56146828b0591) (w 0xf223d1c7a3078d 0x1e640ee47c58f8a 0xc1c18183ee8f33 0x14cc21a43078f46))) (q (q (w 0x1f5e0ea827a8f47 0xd6615280a506b1 0x1f6600784c301a1 0x1ec03e802f00d1) (w 0x1a6065821e805f 0x126423f47db82e2 0x1f7e215847e8fbb 0xa1c24381b503f9)) (q (w 0x1e040f9862c836b 0x17aa0fec759048e 0xa741654759856a 0x1f8e05685888fc3) (w 0x3f20fec49b03f9 0x100c2f5406380c6 0x5ee0e6817a8fcb 0x47a0e6c4330909))))) (q (q (q (q (w 0x1d54350407780ee 0x32c10f81710eab 0x17c23f3c76304aa 0x10fc24847e98816) (w 0x1fb60d6852c8fd7 0x17ec06680cf0961 0xc4a3f7c50f05ae 0xc3621f82b3061a)) (q (w 0xf7a189c29706b5 0xa741ab47f1853a 0x5260a486328fe7 0x18ce1ea83f907b9) (w 0x1fd61bb837d06a9 0x3b23fbc12701d9 0xdbc36147f9813e 0xa34205871c8d87))) (q (q (w 0xd041e8471d8516 0xa343a047fb8932 0xe342c74741851e 0x5ac10d458f8fa2) (w 0xa3c14687028fa3 0xa3c146836a8ffb 0x200611e820a8fff 0x1441654803815a)) (q (w 0x201e09c80f6900b 0x189c0a3858f0c5d 0x202611e82768b1f 0xa02405c05901e5) (w 0x4e4140480d8282 0x4dc03380f4901f 0x204e1b3862a9023 0x1ffe06587ff0c55)))) (q (q (q (w 0xd9a40ac42b07c9 0x11a240bc28f051a 0x1274188446983f2 0xa2c14682ca8623) (w 0x206e09d83d29033 0x20760ec833108ad 0x13ea40fc31708c1 0x16c43cc44b98972)) (q (w 0x4b413b44fb8c72 0x18403282888f33 0x1c0c32242898bbe 0x18bc315828f051a) (w 0x208e05c82889043 0x208431587410d7d 0xd5c41186268d7f 0xa2c09d80f70122))) (q (q (w 0x1d0635f828f1042 0x1afc3a080d70511 0x1afe09a827a8513 0x4842c782550f71) (w 0x163e1a780f5043e 0x204a36cc4990db1 0x1d06147828d091e 0x5cc02d84b509b9)) (q (w 0x163c004800500f2 0x1f540488171038a 0x1441ab83f307de 0xa2c147828d1032) (w 0x1620180e30522 0xfbc02dc1c50869 0x130c38e851307e6 0xb54146836b01a2)))))) (q (q (q (q (q (w 0xa440068009051e 0x18ac381840301c6 0x14313836f0c5e 0x1ffc144828f051a) (w 0x11da002c6410c6a 0xe741ad4079840e 0xb5609d80f68513 0x12121adc0c10f09)) (q (w 0x2dc10b44b58706 0x36c07a458f82d6 0xa4414687868f73 0x18d420183f28f0f) (w 0x1f56148828d02e2 0xa343ffc40307dd 0x8ec27d48138522 0x11dc13c827703fe))) (q (q (w 0x11143a0805901d2 0x204c16587870912 0xa3432286350806 0x15b4148828b051e) (w 0xa3c1b58367000a 0x191227dc62b051a 0x88c27147418912 0x18e42d8822504ee)) (q (w 0x136c0b94225801a 0x24112819309ce 0x11dc38d81c5001a 0xa341f783f30e82) (w 0x15b4148828b051e 0xdac1b38403000a 0x13ec315828f051a 0x5ac10b40098c6a)))) (q (q (q (w 0x1f540658782801b 0x18ac147828d06d6 0x1492004c0090c1e 0x84a0c9c0b7017a) (w 0x77c0f5422582d6 0xfcc0e2817283bf 0x3a41e341eb87de 0x2bc25840e9859a)) (q (w 0x7c29f44e38136 0x139e2be80150036 0x9a437f81cd033d 0x8bc08341cd84d6) (w 0x100c2058688820f 0x6e4115819e845f 0x87a115c48308fe 0xc40c244fb81b6))) (q (q (w 0x164410545b1806a 0x41e083811a8b23 0x1f6207bc37101ed 0x82c1078201005a) (w 0x342e2411b86a2 0x1daa38dc3fb0b4a 0x3842824741817a 0x6ce0d981848fab)) (q (w 0x54c0a782b507e5 0x54e0618628829f 0x17243ecc14f0b79 0x2f4314481387ee) (w 0x37406b85049033 0x62413481b09043 0x5e4030821f0316 0x173405b80bd0a0a))))) (q (q (q (q (w 0x1c6c3ec41b19026 0x6c62e981b10b92 0x6c60d888191041 0x1f540b480310311) (w 0x62609280ec8063 0x204c045821d0061 0x17141fd814e8063 0x17242de85d302d6)) (q (w 0x92c13186ea829f 0x17340a5814f0426 0x1ca4079414f8062 0x204c2c2812504f6) (w 0x16b40d885630122 0x53e1098233029e 0x6c60ba826b043d 0x8c40bc808d0a09))) (q (q (w 0x6c40cf8269043e 0x53c01a821102ca 0xc62e6814b0062 0x52e2e6814b0dfd) (w 0x9ac10f80df0fa9 0x85c0b4814b02ea 0xc62d28031042a 0x12020a5c6cb06d1)) (q (w 0xab20a7c39f057e 0x914112421d85fa 0x92e09180f2848b 0xab606e806101e9) (w 0x534106809f0b09 0xbf60a880310b52 0x54410680ad0b09 0x141601885a9029a)))) (q (q (q (w 0x16b42c2823d0411 0x169605383548ac7 0xc42d4823d0b09 0x23e081808e8b0b) (w 0x1dfa081c1e10e99 0x12e405945ad86de 0x64400580030486 0xeac2eb4003832a)) (q (w 0xc089810b078a 0x82410685050b0a 0x16a40a681510007 0xc541e9400b8062) (w 0x42e11984828167 0x2c2e08209073a 0x14142dc814d02a2 0x158a005c0310b52))) (q (q (w 0x16a40a68151093a 0x11da005c00b0062 0xbbc1cb419188f2 0x2c00185c0832b) (w 0xc42d4814d02a2 0x2e1d5870a8007 0x1c0a001c2fd0005 0xc63da830308da)) (q (w 0x15b2001c0030b79 0xa441eb4005800a 0x546148850c829b 0x1de20c9c0c10325) (w 0xfec3a8429187f6 0xf5e1fd87b285fb 0x1e220cec39b0339 0xfec3cf43f987f2)))))))) (q (q (q (q (q (q (q (w 0x10a620984288973 0xc320a4c49d0291 0xeac350430d8762 0xc3618f830c8a0b) (w 0xb5a286c1650f55 0x1dea1c5c3850716 0xd5a04ec003013a 0x14b41a3847900f2)) (q (w 0xbc40d68025007e 0xfe414882c90596 0xfec1ea83db07be 0x54423b40798006) (w 0xd1e0af820c8523 0xad41a680cd06d5 0x15b615a83ee8ac7 0x944243458587aa))) (q (q (w 0x10c1fa45a98862 0x53415b843906d6 0xc3416b850b0962 0x5ca2dcc00308e2) (w 0x4406445bd807e 0x14841da4011802e 0x191434b852189ee 0xa6c21083da8b83)) (q (w 0x2f403145c588e2 0x172609583c880c7 0x19fa2e6c2af06bd 0x15022e9c40b0812) (w 0x151206ac0d901aa 0x156400d8015003e 0x2ce05983ce8a8b 0x6f60de81c508ad)))) (q (q (q (w 0x10a22ebc46d0fd5 0x10a62298457034e 0x1242365c12f0fad 0x1b6a385c479075e) (w 0x1c6e00183af0762 0x1ca61e382ef0789 0x1aba38bc0030e2d 0xc2e746af8006)) (q (w 0x128600184a08b9f 0x1292007c003001d 0xc25844a58006 0x129e00184a68963) (w 0x13a2256c0030959 0xc27544e98006 0x139600184e489d7 0x1382255c0030955))) (q (q (w 0xc0cb44e18006 0x17ee00185fa832f 0x1bf23bcc0030f41 0xc36d46fd8006) (w 0x2d600180b48db7 0x1fba213c003084d 0xc08d477b8006 0x164600185908237)) (q (w 0x155a001c00309c5 0x1472271c57900ce 0x1e260ca877f89f2 0x5ca3cfc4ad09d1) (w 0x20c25d84ad09ba 0x111c25385348f43 0x1a84381830b056e 0x139426c81728f6b))))) (q (q (q (q (w 0x5400d85408fab 0xb5a3ebc671003e 0xacc16447d98962 0x14641c947eb863a) (w 0xa4355439389ea 0xd9a3f7c2090416 0x1b4a409c3b10566 0x68c2c846d3894a)) (q (w 0x3cc10780cf004a 0x574104482181da 0xea41d2850e9047 0x7060e08446904b) (w 0xd7a413c2990fb1 0x106c24048298186 0x3ec04580fc9057 0x82c04f859c905b))) (q (q (w 0x3f605f80fc905f 0x7dc2a281d10ea5 0x1a6416f82e905ca 0x1a1c2f781f90d22) (w 0x20c620d847e85d3 0xf92419c24d1055 0x8f42ce483582fa 0x20e6094859c906f)) (q (w 0x20ee356846b0ad9 0x1a441ff883d8872 0x20fe343855903f6 0x187c0e8883904f1) (w 0x20e6331883f05d2 0x10e41ff82b50e91 0x7ec34880690d0e 0x13ec2be812f0ab2)))) (q (q (q (w 0x9ec12a82e90c3e 0x20fe174861f03a2 0x181c10a8731043d 0x20fc119826f106e) (w 0x20e412a84fb0afa 0xba6174861f0cc6 0x15f4398c1250b39 0xba61748698906f)) (q (w 0x13ea41cc34b06cd 0x1aa4350483f84aa 0xba617486949083 0x17ba3aac2b50ea9) (w 0x1dbc35442e985d2 0x95403448438196 0x106c0c0883480d3 0x5f41f5483585d2))) (q (q (w 0xad433148458302 0x20d4370867c908f 0x198c17481710d0e 0xa7436742e98bde) (w 0x1c1a424c0a7106b 0x12b426e484b8756 0xfe2427c1eb109b 0x49c2ce4851856a)) (q (w 0x1a84238856c90a7 0x1ce6196873890ab 0x215e21184210db5 0x20be4158233105d) (w 0xeac1eb815f0df9 0x27c1e380ed041e 0x8cc100859d024e 0x19c431d882b105e)))))) (q (q (q (q (q (w 0x20cc33e86070d2a 0x1a64230831b081a 0xba420d841d08ca 0x1a1c348861f0bde) (w 0x16442382cc905f 0x20bc42cc3410ab2 0x11941fb831b0d0e 0xba420d841d08c2)) (q (w 0x187a417c57d0d22 0xd1a42dc6910936 0x110c248485d8146 0x216c417485f875a) (w 0xd2c1d78366905f 0x80437e485b856a 0xf5c1b281ea90c3 0xec416b486387aa))) (q (q (w 0x19c41a0855890cb 0xf22433c133025e 0x21a619282cf05e6 0x129c150802907bd) (w 0x3c407983d70106 0x21ae1ea86950c76 0xf22436c3ab0cc5 0x21be192829b0f62)) (q (w 0xf141bc86a10cc5 0x14c16381ea86f3 0x142c28784dd10d6 0x21bc43683c706f2) (w 0x18ec20883d5060e 0x21b41e343798266 0x19f420684630636 0x21ae174841b083a)))) (q (q (q (w 0x15c02984a509dd 0xde4343486d83ba 0x19c4099869910d6 0x21aa1bcc6910932) (w 0x19c409983790812 0x1a5434884990d32 0x216618d885886f3 0xf24435c38308fd)) (q (w 0x219c34388590ce2 0x118423283f70636 0x1a4441785ef06f2 0x15f4174841b083a) (w 0x20be12b87ba86f3 0x175e18185d706cd 0x216635380e50d69 0x219e06680cf0961))) (q (q (w 0xde423c874f0d0d 0x21ce21c868690e3 0x167243ac37908ae 0xc9c36d4877847e) (w 0x9ec43a85d710ee 0x18ec2088871106e 0x175e12b825906f2 0x175c438c3ff0d0d)) (q (w 0x175e34c83790d2a 0x1a641bc8873092d 0xe7441845d78bae 0x29c43583549063) (w 0x181c4188653068a 0x21ae30f849d1066 0x19c42be841b0bae 0x21c643886948baf))))) (q (q (q (q (w 0x175c331487386f2 0x33c3ea83f08baf 0x10e43a7814b08d6 0xde420885310d0e) (w 0x74c34c857d10e6 0x106c435837903ae 0x19c42eb86630afa 0x1cc639882768baf)) (q (w 0x175c2be88530e0d 0x69c22945d786f2 0x2842ce485388ae 0x187c24e828490d7) (w 0x15f41748121024a 0x33c01384b090e7 0x21d607680f3019a 0xb5c28e839510e6))) (q (q (w 0x10441d883af09f2 0x15f433885d70c76 0x15f4435869905e6 0x8dc0e9871a90e7) (w 0x49413b827910ee 0x147413283950c3e 0x18ec20883b109f2 0x9542eb83790afa)) (q (w 0x1b3c35a82f310e6 0x1a641d7857d10d6 0xbbc22b46cf8bae 0x104409282710726) (w 0xe4e1bc857d0c76 0x1c6c17782f708a5 0x95c1c9827b03ae 0x18ec208848f04b2)))) (q (q (q (w 0x175c1d783b106f2 0x8cc34c857d0e62 0x187c1ce841b090a 0x1b3c3298831093a) (w 0x20dc30f43938ce2 0x1f3a38dc831093a 0x28c04a84a7019e 0x8cc31d84111042)) (q (w 0x1f3e1ce841b090a 0x54c1ce800d0b99 0x3b404381008b9b 0x16742e68091022e) (w 0x139426587cf0c0e 0x1c6c13d81d709d2 0x104416f825904ae 0xebc2be85ef06f2))) (q (q (w 0x121411985d70d32 0x127430f839d0836 0xa6c16440879062 0xe4c0438730822f) (w 0x121424e82330c3e 0x1b3c329839d1062 0x198c2be86710836 0x198c1d58698810f)) (q (w 0x1a5420580870bae 0xbbc22c408786f2 0xc1418482c885bf 0x96412b84e886f3) (w 0xf2c3a1811e8727 0x12643ee84650682 0x198c15a877d0d22 0x4ec10f81710d0e))))))) (q (q (q (q (q (q (w 0xb9420e825501b6 0xb9604382e90836 0x1a1a1e5c7570d59 0x9da265c2e5107a) (w 0xd0411985590252 0x1a4424c84651056 0xba420d841d0996 0x187c33182e50b3a)) (q (w 0xb9424e883285cb 0x5c43b786ac85cb 0x15b41fa846b0997 0x15663438439108e) (w 0x15b437083ed00f1 0x1a1c1ea8813053a 0x1034329867d068a 0x126423088310bde))) (q (q (w 0x18ec20d8411083a 0x1a54172860705d2 0x21c06d855880f3 0x198c33880790d22) (w 0xb9618582d680f3 0x104610f817107e9 0x82203cc0790d31 0x21c403c45598346)) (q (w 0x1a4424c84608afb 0xba420d841d0afa 0x1e603c83f70ce2 0xfc2174c3830e71) (w 0x10e43a7841b88d6 0x5c43aa8686883b 0x1a1a043c08709f6 0x21c12a86a90d42)))) (q (q (q (w 0x1e634c80790756 0xfc2043c37101f5 0x12ca2bec1c3038e 0x198a2cec80308ea) (w 0x100c343407980f2 0x115a03cc0790d2a 0xdaa2e6c30f060a 0x175e43384b1057a)) (q (w 0x17be15187b106a5 0x147627c851d0729 0x219c3fa851f0729 0xbcc145836b06ce) (w 0x147e1a2835506ae 0x31a303c0a10b11 0x187e3c287ab006a 0x147c28c830909e9))) (q (q (w 0xd5c17987f5072a 0xe2a28fc34506aa 0xefc1d480ed10ce 0x179a31dc34506aa) (w 0x114c34746538622 0xa0e0e882828cc7 0xb0c07981250b11 0x19c61a2835706ce)) (q (w 0x19f61b582c301dd 0x18ec1df802701e5 0xefe1a2835706aa 0x219c31dc8650be9) (w 0x162409280f3004e 0x177c33887f50cfa 0xd541ab82f30bda 0x19f41ab4671868a))))) (q (q (q (q (w 0xe34329467d868a 0xe0c33885dd0b12 0x181e303834506aa 0x13f2329c23d041d) (w 0x83a0cbc243032e 0xacc16b4243821e 0x80e256820289fb 0x13f6146886709f9)) (q (w 0x19c611d815d041d 0x125424b837b05c9 0x1622172c4ad0726 0xbcc2f684fd0712) (w 0xd5c3538367053e 0xd142ed80a706aa 0x43c2c446878c0e 0x9c0168735041e))) (q (q (w 0x18ec05385df10ce 0x177c34387f50cfa 0xd541ab82f30bda 0x181c1a285db014e) (w 0xa7c15987d88c0f 0x93424e82868c77 0xb9625882e48d0f 0x1a4620e87710dcd)) (q (w 0x2ac1c483910fb1 0x1a6614c82d68d2b 0x1254185847905ad 0xc2c28e46cf892e) (w 0xc2e24a849708f2 0x1e42e381fd0cfd 0x13e035804e8e37 0xe5428c82b309e9)))) (q (q (q (w 0x53423b439585e6 0x1a6634c83528a33 0x1f7238dc71b0c31 0x8cc24247318856) (w 0x1d0e1c180050236 0xd943a1803d0599 0xa6415b863a8e87 0x126424d86168c77)) (q (w 0x1dbe17a84588eaf 0xddc28e82f705bd 0x1dbc16b42df8b9a 0x127433b45cd8c7e) (w 0x3441b5463f8c4a 0x3c16b84c30612 0x2bc00283450006 0x1264304400f8136))) (q (q (w 0x73408f476f8c02 0x14620e6c07900d6 0x5ea28cc4890872 0x26434a404d809a) (w 0x67e03c819e82f7 0x1e02130c07904c1 0x1e437f477180f2 0x5603c80148dff)) (q (w 0x7923aec0790eb9 0x1e400d41e580f2 0x7e03c801e8037 0x7ca3bec0790f8d) (w 0x1e40fe41f380f2 0x52603c814883fb 0x77a115c0790455 0x20c369407980f2)))))) (q (q (q (q (q (w 0x20c05841df800a 0x1416b84bd0ece 0x5042ba44bd8056 0x13408f47818272) (w 0x13606d8265043e 0x159a3d8c0e1043d 0x175c16b47c78c0e 0x1f6620683e68f9f)) (q (w 0x2842d1482182d6 0x1c5438485689057 0x1c560aa82168e13 0x10340b3842d07d5) (w 0x10b63b3861a87d7 0x2032415c82b0d69 0x20ac2c1480d84ca 0x5400f85149057))) (q (q (w 0x120c122814e9063 0x1a1c36b874b00f2 0x97c03c414f849a 0x97e1438281048b) (w 0x91c3b880790c59 0x47a316c25f00f3 0x1ce06c8073020e 0xdaa083c4bb03d5)) (q (w 0x219c07884b10082 0x1a1e1a28133012e 0x1b5e11a823b09d1 0x1bfa419c0df0a35) (w 0x9ac27d48378376 0x1c5437f85f502ea 0x20ac35a8091042a 0x211e20683e29057)))) (q (q (q (w 0x1ad2432c13b0b2d 0x1d141aa486b8e12 0x1d161a2882b0c1a 0x1482343c0a50d0d) (w 0x1a1c1df482b86ee 0x21c641587448d0f 0x67a36fc0dd0dbd 0x58a439c1e303de)) (q (w 0xc1ab487783ae 0x14841da82f30a4e 0xb3c164804106ee 0x9a40cf437786f2) (w 0xf540f5437984d6 0x1c8c188867683d7 0xc4631283830c1a 0x203443cc14100f1))) (q (q (w 0xefc33b863f101b 0x1d143128311014e 0x160c2ec86450bea 0xea4343838a8623) (w 0x5cc41b8224877f 0x135c43183f50d06 0x33401384a50d1a 0x3cc184830f019e)) (q (w 0x494438835701da 0xd142d183910142 0xc441df85d90bea 0x18fe3a286450b06) (w 0x1cc413982df0d39 0xb434180f3041e 0xe0c28f82a5004e 0x1d1432283bf0cee))))) (q (q (q (q (w 0x9ce1a280a706ae 0x200c23983ef0d19 0x21c4184830f04e6 0x1834053835705e6) (w 0x160c18883bf0c7e 0x9ce3228745068a 0x1d1216fc061010d 0x191441543118e46)) (q (w 0x1d142d183910622 0x147e13586fe877f 0x1a0c0b8822509f6 0xc3c2ec86c107ea) (w 0xefc2fa868d0612 0x1e4434e463f84e6 0xddc30887310e86 0x19dc07186450706))) (q (q (w 0xdac18783050622 0x18fc30683bf0612 0x9ce1a2874504e6 0xac02288590da5) (w 0xd4c3ca8367078a 0xd1435386b50106 0x2be05781de860b 0x3da188c4d703d5)) (q (w 0x2441e283778242 0x32c1de834f0d6a 0x11405743bf8d4e 0x34335461186ce) (w 0x1dd41b3463f8c02 0x1c8e11d88228d0f 0x20c23a1c23d0235 0x8ec35547458036)))) (q (q (q (w 0xad434646ab805a 0x6040be83e68eeb 0x97c0e4877082fb 0xd143ba83668303) (w 0x4e4026425f84e6 0x1d641b3404d8746 0x1f1c2ee804d04e7 0xc0c16b404d868a)) (q (w 0xf1c3b6872910ce 0xa341d580e5014a 0x15a43c2856a8607 0xeac35380910606) (w 0xc0e1a2825f0e06 0x15823acc41f07b9 0xeac409829f0ef6 0xd5c1798703051a))) (q (q (w 0xc0c1aa838d070a 0x53a181c25f068a 0x5d40cf414f893a 0x23413087830462) (w 0xd3c286861f0116 0x1eaa286c24d0f96 0x14343c2461f82aa 0x37c294450d809a)) (q (w 0x5d4135821f01c2 0x16bc31482150dfe 0xa8c15287ce8edb 0x20430d83d507be) (w 0x1c9430c8159018e 0xd141a782250426 0x15ac12f83b1075e 0x32c21642a38c1e))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc0ba826b043e 0x1db42d783450546 0xa960bc87b08547 0x22c08ec08d0239) (w 0x5941bc82a50a52 0x22e2d782130e4a 0xa8e026850d0545 0x17dc216c49d1019)) (q (w 0xa8c3c8c5ab0c02 0x67a151c303009a 0x5d404682318462 0xde4152821f0a52) (w 0x16bc109872502ca 0xde437547958eda 0x1f3e12887b18dfe 0x1a9c3cac0cb0f2a))) (q (q (w 0x1440c2480d8b5e 0x134286880c9047 0x13418187910546 0x53c06a80f68547) (w 0xd3c10d815502d2 0x35612f83ab0272 0xc0e0bd84b10d31 0x99a06ac24d01a9)) (q (w 0x150403080d906e2 0x2dc12f83ab069e 0x53a06ac0d5017a 0x13430f80d50272) (w 0x26418140d58546 0x147c36f43038156 0x2f429485af0116 0x185c09d876d016e)))) (q (q (q (w 0xe8c151804d01aa 0xa1a045c25f0756 0x21e406ac80f048a 0x1bb42fb8245893a) (w 0xeac04585ab0c02 0x22e151804d04be 0x82286c1390545 0x3dc05b80bd05be)) (q (w 0xefc353838d0196 0x9f216fc34f077a 0x3d4130821b0306 0x86c0b281550196) (w 0x22c286824d0d4e 0x21a0c1c04d0546 0x1841a786a70196 0x53a10dc2df0a82))) (q (q (w 0x6120a7c21b0f96 0x53a10dc17700c2 0x60c05b80bd049a 0x22c151804d0a1a) (w 0x60e1c683be829f 0x22c0a783450d0d 0x60e0c1858a829f 0x60c30042df8dda)) (q (w 0x9140a7808b0546 0x53c2d585f705be 0x13602682a30116 0x22e1a287670bd5) (w 0x53e10a87770dfd 0xe8c2d3808b0196 0xeac2f387c70276 0x146440e418384be))))) (q (q (q (q (w 0x1b640e685f10a8e 0x22437f829d0bd2 0xe8c2d380d10eee 0x22c06c803b0276) (w 0xe4428584f7097e 0xd5c2c485150706 0x24405b80bd0d6a 0x177c30383450306)) (q (w 0x179c3e383b1075e 0x209a01dc25f0756 0xec026408b853e 0x150201dc34504e6) (w 0x12c206cc0df01c2 0x14fa0c1c097014a 0xa9437581cd81be 0x8540db86ff06f2))) (q (q (w 0x9ea122c5650c52 0x3ac0d482738346 0xbbc3d682cf02c2 0x12841a982d7099e) (w 0xadc31d85990306 0xd1404b80a50142 0x3414683b1075e 0x13401d825f048a)) (q (w 0xd141b582450cfa 0x22c1ab40978076 0x15e41eb81ea814b 0x88c27940eb8aee) (w 0x123c244847704ee 0x218c36083d509ae 0x39405085990b36 0x5860668365068a)))) (q (q (q (w 0x5841ab828b0115 0x3412280cd019e 0xec0268345012e 0x25e12f83b1075e) (w 0x15e20b0c7cf0449 0x3aa0c1c3450ece 0x60c065836502c2 0xebc28584dd0aca)) (q (w 0x3ae145825f0762 0x1474075812510e9 0x1ad417982d70756 0xd5c14583b1075e) (w 0x25c12f83450122 0x124a04bc03b009a 0x1443dc40eb8882 0x14740b0c2ef059e))) (q (q (w 0x60e071800510ca 0xadc1b5803d0595 0xd440c1817b03d7 0xec41d783ab068a) (w 0x25c071800504be 0x167c410859882f7 0x11dc16084890852 0x2c4041808506d6)) (q (w 0x13d425e814d096e 0xebc14c829d0a16 0x38c002803b0762 0xd4c0158297012e) (w 0x2161a2825f02f6 0x53a058c6ff0429 0x53e38a863f0276 0xa7431d836b0196)))))) (q (q (q (q (q (w 0xec1d783ab0746 0xd4c04b80e3000a 0x2641a2825f02f6 0x36c0a74085810a) (w 0xde427d4099853a 0x21404c8356829f 0x97c1d583a3068a 0x892042c03b012e)) (q (w 0x26633c85cb0dfe 0x5ee109816506f1 0x171c28d86ff0dbe 0x20ea111c0bd016e) (w 0x174427d843904aa 0x8943ec86ff02ae 0x6c404c822302d6 0xd5c14b829d01b6))) (q (q (w 0x5ea04cc3450122 0x264042417b8dfe 0x21604b803b04be 0x534223845107c1) (w 0x1c2c23b86cf038e 0x13cc28982d306f6 0x12bc1a98183059e 0xa425f84c3098e)) (q (w 0x34414f80ab0046 0x11414685310da6 0x1a9c0418367056a 0x38c12f83451026) (w 0xe2a04bc04d010a 0x20c04b83050dd2 0x1a9c1b38045051a 0xd1440980e3010a)))) (q (q (q (w 0x3428d409784be 0x4ec07a82ad00ca 0x38c06586d30102 0x2ae022828d0c7e) (w 0x2ac1de8377078d 0xd5c14f829d0582 0xd141b3834f012e 0xec04286a70196)) (q (w 0x25c04c825e812f 0x1a542cd403b8076 0x1141ab83530106 0xd9c14686a7056a) (w 0x25e12f83451026 0x219c10181510321 0x33414f829d0c76 0x14c415a8579012e))) (q (q (w 0xd141b38045051a 0x97c02680850d4e 0xf542f7403b8076 0x26637586fe810b) (w 0x17e40f583030b15 0xd5c01d83b1075e 0x211a055c34504be 0xb3419886090d7a)) (q (w 0x1942b780810c76 0x3d4156854900a2 0xebc2fc80911022 0x4ec14e84a9052e) (w 0x97c06d83ab0c02 0x536055803b0bb6 0xc6c198876f07a1 0x15bc040863b059a))))) (q (q (q (q (w 0xab42a4805100ca 0x4ec2fc881101ea 0x18120a8c0db0c02 0xf443b785b90976) (w 0x22c01e82cd0636 0xa7c01d86010bf2 0x97c1b5829d0532 0x107c4224183868a)) (q (w 0x7440f68455029e 0x207418d854900fe 0x1f6430485190852 0x15bc0328033006a) (w 0xdac0c180810112 0xe0c0a880110bc2 0xa74285814d0d6a 0xd3c09d84a90532))) (q (q (w 0x176c2fc804d068a 0xec41d783a30b56 0xec12f83ab0c02 0xdaa019c0ab052e) (w 0xa6416b85e110ce 0x15a42fc8345053e 0xebc1d880ab0066 0x1782019c03b04be)) (q (w 0xcc1a283670076 0x3c43281608067 0x7ac1ab8091015a 0xebc1d58033068a) (w 0x10b2007c0e304be 0xee30d80358b96 0x8141a2870906ad 0xea007c00f0066)))) (q (q (q (w 0x3c1a9404d856a 0x219407a400f868a 0x15aa03fc091015a 0xcdc1e84089885a) (w 0x115419a40ab8932 0xf4094848f059a 0x6ac1b5811504ea 0x18ec08081ad0346)) (q (w 0x8040ff81630116 0xd1411e8803041e 0x145c1a883ab0066 0x135427c84c909ee) (w 0xec41d782f305ae 0xa7414f828b04be 0x441bc80768117 0xb3402880f50dde))) (q (q (w 0xf4418d83370682 0x1ddc20683eb0932 0x1882008c13b01b6 0x4403bc5d1085a) (w 0x4609d804d0e36 0x10c0b981c30925 0x10e42b683f508d6 0xee026836b0076)) (q (w 0x22c01d83a30021 0xd141a7829d0a3a 0xa5c1d58033040a 0xbcc27b84d70706) (w 0xa2c12f83b1075e 0x9542084011801e 0x1f640bf814e8077 0x161c2cc859f07d6))))))) (q (q (q (q (q (q (w 0x12ec271404d852e 0xb3402685b90662 0xc31d805106d6 0x1ad404d80ad00fe) (w 0xa2c019825f068a 0xa6414f80db01c6 0xeac14c82d7053a 0xec400780110516)) (q (w 0x322001c25f075e 0x4e41328065023a 0xdc430b8267100e 0xcc102834f0116) (w 0x97c1d580db0746 0xec41d782f30a3a 0x4612f83ab0516 0x244056886501ed))) (q (q (w 0xc06d80110d6a 0x97c1d58033069e 0x22c28e4003801e 0x1362b280888023) (w 0x9c01682430e69 0xd44019867d10ce 0xec41d782f305ae 0x15d2016c28b04be)) (q (w 0x1474045802d009a 0xec41d783ab05e6 0xc007828b04be 0xb4102886a805b) (w 0xa02001c0030066 0x1ddc132849d0ee2 0x36c09d85a70bba 0xeac1798010805b)))) (q (q (q (w 0xa2c12f83b1075e 0x443f183548023 0xc3e385e7005a 0xd141d183ab001e) (w 0x25c001c03304be 0x8042758290801f 0x11e408d86d30476 0xd14185839504b2)) (q (w 0x14c402282f30516 0x4615a829d053e 0x1c2a016c28b0e85 0xe5412c88670f7a) (w 0xbcc145830b0022 0xb2044c2b5053e 0x114179838909fa 0x6b422c402d853e))) (q (q (w 0xb941378271041e 0x4404480cd01e6 0x204c161802d0616 0xa2c12f829f0582) (w 0xd9c02282f306a2 0xcc00186a7068a 0x1e02016c3bd0023 0x172c1c481810ef6)) (q (w 0xad430d849d0b36 0xbcc145829f1026 0xd141b380cb077a 0x138427f825a8113) (w 0x1a9c01680888117 0xb6007800304be 0x8ec10081630419 0xe2c08d86d309aa))))) (q (q (q (q (w 0xd4414580330022 0xa7414f86a7008a 0xd141b3825f1026 0x18429e40118006) (w 0x2043ad80fb0113 0x32c07186d30272 0xad41b880110c36 0x3c145834f053e)) (q (w 0xd9c02280e3005a 0x20600186a7068a 0x19b41c2877b0af1 0xd141b38813056a) (w 0x204179828b053e 0x97c001800f005a 0xc30886a6805b 0xb41a283550b4a))) (q (q (w 0x2bc1ab402d8066 0x11430380330022 0xb4353834506ce 0x1dc40da40118006) (w 0x52424e81fd0392 0x169c00885dd028e 0xb435380cb0f8e 0xd52008c3830006)) (q (w 0xcc0088081815e 0xd141b380450c0e 0x46001802d0d4e 0x83410581a902c5) (w 0xe2c10084d5012f 0x204c14f829d0c76 0x3c1a88385068a 0xc1b385df04be)))) (q (q (q (w 0xcc1a280110bce 0x181c0198081005a 0x1a9c1a28367008a 0x1a12001c003005a) (w 0xc20b84150ada 0x3e06d82d48007 0x4607080df0c85 0xb62d080a10b01)) (q (w 0x1ec2019c2f30a39 0x44040c215036e 0x26e00186290baa 0xde40b281b30425) (w 0x190c03086df02f2 0xc2ea80bd016e 0x1a6c3a9855c815f 0x1a2c0e8887303c2))) (q (q (w 0x1bfc12481750b62 0xc2ea80110e4a 0xde437582308193 0x84c0638165011a) (w 0xd3c06487cf0e4a 0x26c00180af0baa 0x1bfa046c0030d3e 0xc305409b82ae)) (q (w 0x59c396408d811a 0x31e1dc85b2815f 0x2aa064c73f0d15 0x112c23241018772) (w 0x45637f847d03c6 0xf92016c02d06a9 0x14aa08dc42b081a 0xbec40d411d80c2)))))) (q (q (q (q (q (w 0x8720a4c5b508fe 0xde1f383e5006e 0x4520a6c4390ad9 0x187c2d74115866e) (w 0x55e0b5811a82a3 0x1f420b0c2b50d15 0x1641664037806e 0x33c02980ee82ff)) (q (w 0x60e030851a8303 0x2340c8c73d0b41 0x4bc39b41ab8006 0xcfc34d855d0367) (w 0x2cc1db85b3067a 0x38c1b983d3079e 0x6de424808c836b 0x16820e4c4d91049))) (q (q (w 0xd141ab81e1815a 0x7ae0468003053a 0x1ab2101c4b30b41 0xfd42358171107e) (w 0x87621c82b50ada 0x53c0b381ed0309 0x87434541ed80ce 0x126434d869f043b)) (q (w 0x64433a42238006 0xc2c082230463 0xeac33a4223811a 0x90e311869f093a) (w 0x91604688490445 0xe4a064c0030191 0x1aac393425f895a 0x292133c0a70416)))) (q (q (q (w 0x324052c0cd068a 0x23411180a70c82 0xc34f83af0762 0x83c43b827a8193) (w 0xb5c11e812509aa 0xd5c1aa82f30066 0xebc12280c90002 0x126434f869b0762)) (q (w 0x29c32083450cea 0x23411180030486 0x4cc352808c8067 0xc01982430446) (w 0x32406780a48193 0x190401983a9074a 0x23411180a70006 0xd1413383568067))) (q (q (w 0x188c0db808d014e 0x3343208675093a 0x2960018223019e 0x294237874f0d15) (w 0x1a7c24c869b0d4e 0xce00180330cea 0xd1407982c306cd 0xd14053813306ae)) (q (w 0xd141018032814b 0x16ca019c003011a 0x352064c399073e 0x1a6a03cc13900f2) (w 0x1a7c3408731043a 0xc6408f40d58006 0xcdc37a845f06f2 0x3520dbc40d0856))))) (q (q (q (q (w 0xc0f083450f1e 0x19d40f58581011a 0xb206ac1ab0006 0x4fc2ae402d8706) (w 0x83a0d5c1b50366 0x6ac34d41b3804a 0x8f4340834f0e62 0xd143c785a10cea)) (q (w 0x2340f580a70066 0x1a7a019c0d50006 0xc01980a50756 0x10b2019c08d01aa) (w 0xc01986230baa 0x8840d48196814b 0xc05286748353 0x10c4130827e814b))) (q (q (w 0x29425185a08357 0xc1a280d5014e 0x7643a9408d811a 0x55408d85d0814b) (w 0x5562e5807881ab 0x1a420dac5c300f1 0xa1a0ecc3690196 0x91c0f241eb8272)) (q (w 0x99409e875d050a 0x6ae0d584808407 0x876001808d0be5 0x17542c080790be5) (w 0x90e2e880788447 0x8743f281550af1 0x126c11742458d16 0x1a1410e868b048a)))) (q (q (q (w 0x1a7c2828674843b 0x8741a28223093a 0x88c20180028447 0x1b14316421d843a) (w 0x10b433541918322 0x9163c787de8447 0x6442f94267868a 0x19e20c8c5d50c16)) (q (w 0x1024201822f04ce 0x100c30280a70006 0x29e10e81910006 0x12740c8c2310c15) (w 0x8bc001421d814e 0x29c24d821d0463 0xde0b58036814f 0x1a0410ec3fd0d15))) (q (q (w 0x2341fb803704cf 0x29c126834f0be6 0xdc33c42718d26 0x1024126834f0fca) (w 0x9c4001840307ee 0x100c3464037814e 0x9c6201861a814f 0xde01b86230006)) (q (w 0x1d32140c4090005 0x974104428d83d2 0xa661d587328523 0x17120e9c1d30dad) (w 0x69c213429f880e 0xab61ff87728547 0x1db215bc0050da5 0x5c03942cf8f0a)))))))) (q (q (q (q (q (q (q (w 0x1ce2098856802f 0x2c2111c5c70445 0x126408a42d38e2a 0xb5620c8716822b) (w 0x1612145c28b0b99 0xb8c00b42df87fa 0xa2e37d828a802f 0x202a171c1710ea9)) (q (w 0xedc06342e5825e 0x1a6c0168730818f 0x20d4340868b0802 0x17cc01983450322) (w 0x16ca016c693006e 0xe641cf80c7036e 0x100434d87310932 0x4ec10e86810d16))) (q (q (w 0xb42ea80db0322 0x1a4c01b85f30066 0xd140b08702805b 0x16820b0c6750d3e) (w 0xca0c8c581024a 0x17cc01b8693043a 0x1cc408a80c8836f 0x1a042f985d5044a)) (q (w 0xb60b0802d036e 0x1a2a064c1af08a9 0x17cc01981618802 0xb434d80370d26) (w 0xcc0ab8266805b 0xf42019c693006e 0x2b42cd40378672 0x78430541af8c0a)))) (q (q (q (w 0x58434d402d805a 0xb401985f282c3 0x1a4c2f9808d02c2 0xd1425a8354805b) (w 0xb43f280028067 0x1a0c1fd868c811b 0x6de140802c82c3 0x6dc0f0c4030cf1)) (q (w 0x19b20dbc02d0006 0x11415b421d8da2 0x83c0ac87d884cf 0xcc1ab8233052e) (w 0xce215808d068a 0x14aa140c4030c09 0x100c0d742ef81c2 0x6dc01680030066))) (q (q (w 0xce01680030502 0x6da0d7c8190d6d 0xce019808d02ae 0x782046c6ff0905) (w 0xcc11841b78812 0x804106402d805a 0x83c0af85908067 0xe843a241e18ce2)) (q (w 0x80c2a942318736 0x160a181c5c30246 0xd2c38143058756 0x15c18e82c70ef6) (w 0xc6601883c68617 0x19da198c7070be1 0x74c13c43358932 0x1f20e9c39304ee))))) (q (q (q (q (w 0x1f6037811f062a 0xe0c2cb800b0b45 0xc560eb83928017 0x78219cc39d0b25) (w 0x9bc0f0433f8dae 0x13a21a2c25904df 0x9ea11fc237047e 0xbe218ac277062a)) (q (w 0xbe6210829b064e 0x57c1a382a10dc9 0xd2c14f850e868f 0xf7a1a8c3690bf6) (w 0x63c36b4353804e 0x15820c7c1d3062a 0x17c02741d3847a 0x17e0ff820a809f))) (q (q (w 0x9ce11d8273041d 0x16221abc40b08a5 0x4fc3fd4373813e 0x6c00f829286ef) (w 0xaa615582a905d6 0x9da1c2c77d06bd 0x9643da43898266 0x1dec1a5870b03e2)) (q (w 0xb2a1c5c3ab063a 0xe2c1e3439185da 0xe2e1d5841910d2 0x1ea21cac22d04a5) (w 0xec639483c70a5e 0xefe05c80bf0a81 0x165a1e7c23d03c1 0xa4c14443e7847a)))) (q (q (q (w 0x6c00a801f05d6 0xf4c059819d067a 0x5624c836f073a 0x2e429b401b8276) (w 0x2ce04f87f6803f 0x1baa149c13903f9 0x98404f81270e32 0x176412787710b46)) (q (w 0x7e42c187c105d7 0x155a203c5d900f2 0xdfc08f4411865e 0x1f6036807d0232) (w 0x46612681f90355 0x1c943a5876502dd 0x93408c87ab0f82 0x6ae3e9835e823f))) (q (q (w 0x521bfc5a906f1 0x6042c84421828e 0x83c0dd815d0303 0xd1c24182330ee2) (w 0x17b42d385df013e 0x1c940b744278812 0x154a0b7c24d0f56 0x1dc4241433b8676)) (q (w 0xe6c1d087d688a3 0x15e222ac7df08a7 0x48c358445f85be 0x5741a381808247) (w 0x3140d54181841e 0x74210839d0fba 0x10bc1c240c58026 0x160a0d5c19d08fe)))))) (q (q (q (q (q (w 0xe541c043858036 0x1f742418431076e 0xb7c3464395873a 0x1f72240c465086e) (w 0xe543c684a3885e 0x3040d544a9873a 0x3ca0d5c39d06de 0xd7c04882111046)) (q (w 0x120c0a98175055e 0x8460f1839d05ba 0x1e34217833d0901 0x6ac2c181250422) (w 0x78c34186250b46 0x186a0d5c39d011a 0x846232843705be 0xe741ca84a30f15))) (q (q (w 0xde41528528855f 0xedc1c0810502a6 0x4161ce85a90b5e 0x1e2c217833d0421) (w 0x2340f18619020a 0x4161ce82af0b5e 0x168c2af809f05c9 0x18341dc80ab027e)) (q (w 0x6c2c1839d0c4a 0xb761ce86c28423 0x219c2eb837d0bf5 0x14cc29d853509ee) (w 0x1b04150829b086a 0xf5415a83db0ac6 0x1a5c32285830d1a 0x119c20f83f70d06)))) (q (q (q (w 0x6ec0f1844b08ca 0xcdc180844f011a 0xe7410882dd0bb2 0x27c405854a8423) (w 0x2ac090858d027e 0x17dc00d856b0772 0x10c4129435f873a 0xe043ee8483045a)) (q (w 0xdbc0a4422d873a 0xc0c0794149873a 0x50c0fe4253813e 0x3a419284f68607) (w 0xd2c221856709ae 0x1a8416f8293020e 0x177439d82b50ec6 0x177c2d385ed0bea))) (q (q (w 0x179c2f583d507f6 0x1c8c3ea40e98bd2 0x1ecc1c0c47506fb 0xb7c3b186a1088a) (w 0x14c420c83fb0dc2 0x9721cac5f50756 0x14042998723088e 0xc7427c84f70db6)) (q (w 0x1ca429782770f2e 0x4b411e85b7078e 0x113c2c485310832 0xe542fa87fd0756) (w 0x3a62f485e701d2 0xe560cc81e9005d 0xede2cd81270af1 0x169c2ed811f0bb9))))) (q (q (q (q (w 0xe3c1e4411f81d2 0x11c43814481864a 0x68c1f083dd0582 0x1b6c11f827b0546) (w 0xe0c285808d0376 0x12041e383c5063a 0x1624298812d0a5e 0x169c2f685f50e76)) (q (w 0x176c204844f0bbe 0x17a42f380e9023e 0x1594093858681d3 0xa8c10384b8823f) (w 0x1622103c27b03c2 0x128e1e283e1825a 0xe0c1e2812103f9 0x17742fa83ab0fbe))) (q (q (w 0x128a259c0e90b4e 0x1f7c1c185f50756 0x67a074c0e90966 0x3a42f344a383d2) (w 0x151c0f287cc81d3 0x91c3b885890256 0x12ce09085a70bba 0x794036813d00f5)) (q (w 0x1c4c12387710a8e 0xeac2d385f10bba 0x6e415f82ff05f6 0xbec17f84b30bea) (w 0x3a423f81b9057e 0x794038802e80f7 0x484095831b0a8e 0x1dc439d83c50786)))) (q (q (q (w 0x8c42c48247049e 0xe841c185a70bba 0xba4241407b80f6 0x3a403d85f10bea) (w 0x1cec1f0870680f7 0x1ee074807b0be2 0x48409586310a8d 0x17743b885891096)) (q (w 0x96a0dcc5a70be2 0x796373874f044e 0x762113c0db0f05 0x1a82118c74f08da) (w 0x6e2123c74f08da 0xcc20dcc5f501d2 0x93e2fa80e90756 0x96e304835b0afd))) (q (q (w 0x10cc22c82610505 0x1ce41c18487083e 0x4842d3840b065a 0x17d403d80e90be2) (w 0x1ee2ee824f0372 0x179c03d83e1049d 0x7641b1814a80f7 0x1c8a074c43907f2)) (q (w 0xa8c1c9815d0e8e 0x8f42db8277037e 0xc2c379877a8297 0x14bc39483c70062) (w 0x177c2fa873b0063 0x6e62b3812d0bda 0xb540ae86e50e45 0x1dfc1cb41d98582))))))) (q (q (q (q (q (q (w 0xcac1c783c2849f 0x10ec15d86c084c3 0xa8e20c86968507 0xc62036c06d0729) (w 0x70c0f242bb8756 0x111a0f2c41d0dce 0x11b43548491038e 0x17d412385ea838f)) (q (w 0x177439d849b0be2 0xb2a03dc3bd00f6 0xdb215fc2b50626 0x1a8415a8471020e) (w 0x142c26e85eb05d3 0xf1c1c3831d0546 0x12040718005078a 0xe1c1e242fb8e76))) (q (q (w 0xbec2c442ff874a 0xf842c4807b0372 0x20e203dc7e500f6 0xf1c3948789058a) (w 0x18120dcc2bb078a 0x101c03d42c586b6 0x126c03c42fb8936 0x1c1c121807a8627)) (q (w 0x1e62d580788487 0x552054c0a9068d 0x141d884d905d2 0x55620c849b01c6) (w 0x5542c383030a85 0x99a0aac3c7065e 0x8241b380830052 0x1cbc35486f70416)))) (q (q (q (w 0xa1c142823304aa 0x38c17d81550242 0x1e403d81f90936 0x1e603d835b0936) (w 0x9b412187070f5d 0x90e3b8827c82ab 0x157c27d81f702ea 0x168c2ec812b04ca)) (q (w 0x55603d81550242 0x3d422480bf003d 0x19c0a185fb0196 0x167c2ad80a90762) (w 0x14383832f0cfe 0x2a61e3841901c6 0x7dc033807d0485 0x4ac2ad80db04ca))) (q (q (w 0x4841de859f0ba2 0x90e23a836680fb 0x130c1b3804501a1 0x13e423a82010d66) (w 0x43c08683870416 0x166c133c00504c2 0x38c39c8247061a 0x1ec054807d0832)) (q (w 0xb12054c07902aa 0x2a412d860301d2 0x38c1ad807902aa 0x2a609685a280f3) (w 0x30440840e98c4a 0x137425780d082ab 0xba43b18043069a 0x65212dc7550d42))))) (q (q (q (q (w 0xba41a584d70a22 0xba434641958d42 0xbfc151850f09b2 0xc7439480e3000a) (w 0x1e407485a3078e 0x13140d7881081d3 0x210a0d7c55f0c1a 0x1d54350876302e2)) (q (w 0xba433c42878c36 0xec428584d90296 0x14c420c844f0a5e 0xd9a0a5c7290632) (w 0xd2c23c867903b2 0x1ca40a58789032a 0x113c18c83c7078a 0x217c287414b8832))) (q (q (w 0xba4236834b09b2 0x77a0ecc4190d42 0x19c40ae84730f4a 0xd9c16a80450e46) (w 0x77e1a5847906d2 0x19c424a852d0e3d 0xb040688083068a 0x71c1b48367008a)) (q (w 0x13dc26183c30a66 0x140ef84f9049e 0xada041c12d0832 0xb34150834d007a) (w 0xacc3f5881306da 0x76433c8083063a 0x20e002814b089e 0xf6c0ae846b05a9)))) (q (q (q (w 0xb2415a86790f5a 0xc941e182f705e6 0x38c143808305a2 0x5542ab4083889e) (w 0x71c1b480cb0c0a 0x1429784f70a66 0xc6420c844f01c6 0x204420840d18e52)) (q (w 0x1e241a583690196 0xcbc0ec80d10daa 0xc641e383c50e52 0x34620c80e3000a) (w 0x96c06d88110aad 0x34409681350daa 0xb40748083050e 0x20e03c80e300f6))) (q (q (w 0x143c26c82e90d11 0x1a3c2cf82ff01a3 0x38c0028707063a 0x3a61e387290106) (w 0x90a0a5c0db1021 0x17dc133820b0566 0x3d4086810f0182 0xcb406d80670786)) (q (w 0x4ac30e86210a96 0x55609080e3025a 0x4d40a5c14b0a85 0x1b342d141c780f6) (w 0x37402782550562 0x842a181790dbe 0x4d40e380bf0172 0x1e403d81550b1a)))))) (q (q (q (q (w 0x11a2010c0e90106 0x1bc226404f8936 0x4dc03387210206 0x9742ac406f88c6) (w 0x9dc0df81c103ba 0x186c302823d0b6e 0x137c278853305d2 0xa8c16b84f70a06)) (q (w 0xc741978387009e 0xf1c1e287290636 0x10ac20680e3000a 0x189203cc44f02ae) (w 0x4b41898083850e 0x1ec22780d500f2 0x1a3c06840798042 0x1ca4383831d070e))) (q (q (w 0x38c00283c7078a 0x1f603e862081a3 0xacc214841504cd 0x14105847506ce) (w 0xe1c087810d04c2 0x1812074c32d0786 0xb41ad81af048e 0x304006410d80f6)) (q (w 0x1f4074810d0bee 0x1e4068812d0256 0x841ec80e300f6 0x8ec387846280f3) (w 0x1a3438582d5086e 0xa8c127837b0106 0xc740ca804f0c0a 0xf1c1e287290636)))) (q (w 0x10340718005005a 0x1f622781570856 0x113c06a83130b19 0x20e03d802100f2) (w 0x150c0f682e30b35 0x20c09a844f01aa 0x1e4010807b00fa 0x43)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,548888),(4,991299),(5,8265136688372646117401),(6,125906229469332),(7,123709554892948),(8,10134519928),(10,1085491219549913241),(11,999912927468396679),(13,132506252386457),(15,72543408178985816348983408),(16,596751479880696450796080578647),(22,712789),(23,62871669684270893737582734),(24,2576128492272010149849648022659097),(25,29139474219027),(26,123708011520102),(27,77379554490089513927573649),(28,108312969494662),(29,5534518675253393670207),(38,1013402835091980312),(39,8892393620597372362921),(45,13503584177088541343783),(47,32989308690452),(49,7969808679346279424133),(52,11140587543),(54,8892267504412428337297),(55,596758434119136651314776449169),(57,279807395833728110513388732462),(59,1080987616969359424),(60,527408702612752750204540346397),(61,959359087727616087),(63,46246947236024010383204373),(64,815244452159471764),(66,3837386693624248025165),(67,8265096196114080776328),(68,6235688627930359955558),(69,3910998008641085620268),(70,1153042463034032290),(71,102814404739219),(75,10773348928149528936452),(76,7010614027856347676822),(77,103915996954791),(78,14942159953224739758086),(82,572019281995767825),(83,8456708201),(84,69275742642209),(85,8892344075504718569632),(87,127558718169257),(88,99517480583316),(89,436878302859436054),(90,207993875794555023565875363844),(98,72846193360506046431789219),(99,123710025072760),(100,4169459613796068098093),(106,125905424113776),(108,123155436830816),(117,572024230469156911),(123,8265096196114080776340),(126,7969952794534355206277),(128,1085491220020060320),(129,7674633757517434462344),(130,42540184490400455836221547949574512704),(131,10847153946333888954391),(133,17181671485),(138,596755109167299845010939519138),(139,468429891953074246),(140,9445818439364506886306),(141,132506520461476),(142,6235688627930359955582),(143,89620399005729),(145,15944596504593),(164,9445813955009286152345),(165,761192459597479952),(166,4685981958661636636759),(167,94569141387417),(168,12148039744),(169,117110136447109),(176,125352782274665),(177,1315106069726666756),(183,1026926830060667048),(185,161631296610310),(189,860287046308405410),(190,1031432078687019175),(191,468418346409467921),(192,17614380564839099597163430624469655572),(193,68915007406661793318207588),(196,292749920375586836),(199,122106193763037305243082784),(200,83570937307169),(201,815235655193903188),(202,257522661479620942337401298972),(203,32038895677780574146494492),(205,1026924081684324520),(206,1153054010456604885),(207,102266259734690),(212,32038895686789422668619804),(213,2854823455501193496250998135271563113001893975),(216,11745435798),(217,270245116042616837),(218,9445741878170036150368),(219,15301812329),(220,21103644628500254728848133185784250396),(222,508963937866604583),(228,89162190343223924555874370),(230,684630165481881624),(233,684582881582293016),(236,314468205850262750213828083778),(240,2150185501824687082370019671310342),(242,96114288641321681025744960),(245,1153027620096835737),(246,8449369985366338248849),(248,69825498669118),(249,1085473625552068770),(254,132504104485024),(257,140750441693329),(259,741811659812578283924042834254078155781995517342023680006),(264,42540184490400455836226051549202202711),(269,6494042136800291659911),(270,1026943868463816800),(273,1026926829254770784),(274,125906699329705),(275,12953370777),(277,1153042463705120930),(278,633898146196781234853521129652),(279,16107118697),(280,4685981958661636603991),(287,14905446628856040898589),(290,9445818459149273022484),(291,572019281996005463),(293,130618134431408136),(297,633893007080888707137254137864),(303,2576128482901765028581510140182532),(311,17614319630947836689455665590504161286),(312,105561237299264),(313,292763115857379348),(320,98964167532596),(321,4169432591651232735311),(324,123709555384516),(325,1010193228048634083570570797104),(326,8892267488468502978696),(328,787363113913812902760973451300),(329,132504104485017),(330,1687751),(332,4685981954812271927321),(335,62129185644621),(337,876638),(338,12752068743),(339,11953940565911115702276),(340,1031444175731146949),(342,4686017992406793510960),(343,633898146196740695308639830080),(347,108099036648620036),(349,572010484829118496),(351,66498890031568349282623496),(359,99517144924224),(361,12148129940),(363,15053020595190753755202),(365,923326993851793540),(366,123709353795737),(367,60480052568151),(368,932334193106534532),(370,35735805788177),(371,986377388634980484),(372,1324115471964553303),(373,58337644426843332658241561),(375,83022926872702),(380,508962289404715020),(382,544996034964398118),(383,436899197472735261),(385,1085473623941259409),(386,684600476050317336),(387,3837386691975785865248),(389,21103644608692307147635894787772719113),(390,69826572378191),(392,14462715784781162397702),(394,122106193763037305243140128),(410,141303418437728),(412,123709889871900),(413,8892339564757392293904),(415,8194355953691415560143200380420102),(418,21103644618587364169443817899631476742),(420,508963939007627272),(424,2292174759029812583535615030771716),(425,3837377684772436910085),(427,544997684701659216),(428,454914145603756037),(429,117110941851801),(431,72846082625995110044041280),(441,92362533707797),(443,1085491220154384529),(444,12819202210),(446,2150185501522197341522483785031686),(447,9445818454208585048226),(448,2150185506962621806724994409226246),(450,1085491219549634584),(452,436884902144081945),(453,1416249783889006704276126771818582784058916868),(456,468418896635412488),(457,14905541226988472623148),(472,980486898419940586668159139869),(475,83569729609761),(477,45633759518740),(479,8265100695865148883040),(485,38387564232378275183771710),(487,2150185501824687050840972848168966),(491,544992186538844167),(499,1008859097451700277),(501,1085493417432424617),(508,572019281996062790),(515,77380144655267440456638517),(520,79171683098705),(524,8523702366),(525,554003234286264358),(528,1085491219550183577),(531,42539758473125745813562672093042286617),(534,123708011520162),(538,13503584177088541343790),(548,12953395335),(550,16040706222),(552,1153042463839338658),(553,1008927826861736032),(554,77380144817427269451104352),(559,684607623278551064),(576,53331481591837),(592,1751936540138848260),(593,8892168410377017901201),(594,1769950938648330244),(595,1787965337157812228),(596,633898146196740695308639830142),(597,1751958533056086060),(598,1823994134176776196),(600,1842008532686258180),(604,544994935452770340),(608,3252503),(613,5534595246343334977575),(614,3350811),(616,3252517),(621,3285287),(623,3350823),(624,1769972931565568044),(626,1783483730447679532),(627,981897982155882520),(628,1819512527466643500),(629,1842030525603495980),(635,14499618272979467206722),(637,12752044185),(641,3350847),(643,3252549),(645,14942340130748496445506),(647,14610298737421724516418),(653,1026900988382969956),(656,311992929976338370547801489474),(658,954843394345042004),(661,80273342496894),(662,33853944744784538091667500),(663,572010485097168925),(664,69825297129531),(667,1080944183911415920),(668,80273342496854),(670,80273342496870),(671,684627416702812184),(672,1008886589873487968),(674,981897982155816976),(678,54429382639636),(689,56630687506451),(694,495453140528414807),(702,468430992672546863),(711,1031423831812808851),(712,2150098844208105591415719610859524),(718,436895897461628957),(724,1153054010523426989),(726,123709353566356),(731,292763116058705949),(734,161631296610313),(736,4649011904371877331020),(740,436899746758762513),(743,17282012711237326575327518455906025508),(745,131956697145449),(747,1012666085185398941849200246788),(752,98961885552692),(783,12953493667),(790,1153027618821652640),(793,508966138433806372),(795,56826191711672146827321412),(801,80273342496888),(803,4169459613798752714829),(809,292763115253374996),(817,8854932610720404930640),(824,454899300049461268),(840,5534595241394928672862),(848,56631157776466),(849,65975060242485),(854,572024230469492798),(855,314470321470415540720478142508),(857,51682885394454),(860,270245118056046617),(861,373834506756661273),(863,436884902009765905),(864,495453140528439366),(867,12950091770787864870978),(868,468429892288282644),(869,292766964148019217),(875,14905446628856040955950),(878,117110606307475),(879,104464947290247),(880,56631627538470),(881,7305671843998910709895),(883,572019281996005438),(885,104465350074518),(888,140752253845613),(891,572008835561537558),(892,84122774044758),(894,3173137230899041058820),(895,103915996954786),(896,117111142907997),(897,572010484829143110),(898,684600474036609048),(899,62128917299232),(901,69826371084375),(902,508960090381361177),(904,83015275585544),(910,66528037576771),(913,454899300049502253),(914,12617949317),(916,53332622811168),(917,105559626096665),(919,69825297104947),(920,132506520920284),(922,238708374114467845),(928,125906229338245),(932,4058752127208035762198),(935,572024230469492830),(936,495453140528439334),(938,468430992404308006),(939,141303418191936),(940,1067410293070250020),(941,972865490711134341),(943,1071953480082833553),(944,1153024864404783172),(945,56631157776406),(946,140753663467708),(947,56630687973398),(948,495453140528324646),(949,125906229297285),(952,106115557081250),(954,8456429639),(955,122057536045206),(956,262473817100029646078455365636),(961,12953370774),(963,572019282063188035),(966,119860593524862),(969,69827176046639),(970,7084364968756626587671),(971,69825296998447),(972,436884902144081949),(973,58830852235300),(974,31435871794158843363450912),(975,262463237744553761983627837444),(976,2109625644048984270390312673910788),(977,14462814868921438027822),(979,486445941273698372),(981,12953493668),(983,141295700803648),(987,68916630846242718391238756),(989,69826370846779),(991,119860593524822),(993,468429891281420293),(994,53332488609824),(996,122408425186410819356295234),(1000,1031427680908943508),(1002,3910970977696532979718),(1005,12751003671),(1007,140753663467740),(1008,468429892288561160),(1010,11275280489),(1011,3837386689776091447359),(1012,131952670613609),(1014,33853944744784538091667493),(1015,247607957346947703477347958790),(1016,468429893161099300),(1017,55531042127892),(1018,52232909922324),(1020,238708374383042582),(1021,8892344075504718184593),(1022,69825498636355),(1023,544996034964373574),(1024,292763116192899092),(1025,382841706011574301),(1026,75323526398020),(1028,292768064196575261),(1032,761192459732680849),(1034,132506722279588),(1035,6308945987),(1038,508967238012248081),(1039,77380144848956864620781744),(1042,119687567288493311217205314),(1044,990909029164687493),(1046,972865490711109768),(1047,69826370871355),(1049,1026903737162039396),(1054,4685981958661636546622),(1056,572013783833829438),(1062,1328598175166021636),(1063,257522661627091300586346299396),(1064,572019281996062807),(1065,508967238012370989),(1066,495453140528382039),(1069,69825901322327),(1070,454892702778204165),(1071,572024229798355023),(1072,25994340330651076257693700),(1075,15089828501747556081668),(1076,468427692728123400),(1078,2271793298505211346584496205070345),(1079,3837377684776531107872),(1081,1085469776657326242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2704203,get4 s2704203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2704203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8601080790b3d 0x842d182470b35 0x7ec037402180f2 0x105416f868480f3) (w 0x104c20a866280fb 0x13dc0e287a28107 0x1f603e82df0dc2 0xb341648027054d)) (q (w 0x5c4370868c804f 0x1894341826509f6 0x16f2068c0210756 0x10f4166886f0392) (w 0xad416f86e107aa 0xf5443740e9865a 0x14227868d00fa 0x3a4346410d81c6))) (q (q (w 0x1a5c341810d0d3a 0xea41d580e3000a 0x2092086c021074a 0xb2417980270a0e) (w 0x1e42af40278792 0xad4013831b065e 0xb4206842b0d1a 0x1a5c1ec80e3000a)) (q (w 0xcb434e40798756 0x140168079004e 0x1dd434b83d901c6 0x8403d810d0756) (w 0xad408b807c80f3 0x9f414b817c80fb 0x9943c187710592 0xf0406886250eea)))) (q (q (q (w 0xe8c06d87770bb2 0x48403d80210756 0x841d580a900f2 0x254258402180f2) (w 0xb1c1b640798146 0x129c2408825078e 0x462054c0230126 0x1ebc20340d18936)) (q (w 0x8c42bf410d8c4a 0x45e39481d8821f 0x160c18280050af2 0x7f408741198042) (w 0x160c08c81210af2 0x842b2856b060a 0x2c405d853e821f 0x159410f86eb02f2))) (q (q (w 0xa940e6413782a6 0x9a09bc153026e 0x3a619682b501d2 0x556238836107dd) (w 0x8408787050231 0x1ec0ec810c821f 0x1a72086c729102e 0x205c394810d03b2)) (q (w 0x13fc38584f6821b 0x9f208cc1e50872 0x157c0fb813d05d6 0xccc08c862504ca) (w 0xf1c394810d0646 0x43c03d88170546 0x18342fc8116821b 0x1c42086c10d022f))))) (q (q (q (q (w 0x114413186eb0616 0x172c31a86850936 0xf1c394807b0c36 0x1a3408783c50706) (w 0x1c1c3444119821a 0x652086c10d0232 0xf1c01686a10d76 0xd3405a4119878a)) (q (w 0xdb401180410152 0x205c07880ed06d2 0x1cd40af83528153 0x45c08c810e816b) (w 0x2541c54117821a 0x205c18580f30e6a 0x1a3414c8729078e 0x43408b86850c0a))) (q (q (w 0x1534083410d821e 0x3cc1b28867004a 0x175a012c4df01da 0x9601280a3012a) (w 0xd840aa805b07e5 0xb5c299802508e2 0x1f4013402589ee 0xe941d483ab056a)) (q (w 0xeac3228697005a 0x19140128325021a 0xe941d483ab0d2e 0x434074810f021a) (w 0x105c2b64025805a 0x19143068025082a 0xeac346810d0756 0x5443ca4025821a)))) (q (q (q (w 0x940a880d10ec6 0x1d64242402780f6 0x8940ac867f07aa 0x9c310824d0f56) (w 0x9403d83c50706 0x26c10f40278e0e 0x8cc1c482550dd6 0x5e4112851a80b7)) (q (w 0x116c22e84b90316 0x1214028849f083e 0x2ec0ac80f30906 0x16c10a82130122) (w 0x1f613683bd02a6 0xf1405483830196 0x1ec01680270546 0x9e0128205021e))) (q (q (w 0xb3c22480bb0a55 0x86204dc62502a6 0x121420f84b902b2 0x3a606f82ee8153) (w 0xb84086c3790549 0x84c3c680bb02ca 0x16c1cd83a1042a 0x17640a980e900fa)) (q (w 0x1ec01383ab0136 0x1a32012c025021e 0x43c151859b0062 0xeac3464027804a) (w 0x9431a8025004e 0x47c0fe859e804b 0x4cc010858d0242 0x9e0878025024e)))))) (q (q (q (q (q (w 0x49c01382310b45 0x168a013c10f004a 0x9c1db40318756 0x9409380210062) (w 0x961178021821e 0x166a013c1b70041 0xe841a140318806 0xc0c23083170fbe)) (q (w 0x10ac0fc849b009e 0x9c402dc44f01aa 0xfdc03d83bd004e 0xaa41f1407d8042) (w 0x13c230819d062e 0x9c421581f90936 0x1f401383f706ea 0x1f6010807b077a))) (q (q (w 0x1bac04dc2a51065 0x43e2d4808d06f2 0x5d40bc87b70161 0x1bc208411782a6) (w 0x9ec0e883c70636 0x4b41d58605047a 0x1be05383f70806 0x8208cc3ab0371)) (q (w 0x9c215806f0062 0xc6010807b00fa 0x118c0d184370521 0x7443cb83930a06) (w 0x9dc16b850b0636 0xaec1e3872904f6 0x1ff4096823d05fe 0x462037c3ab0832)))) (q (q (q (w 0x4661d584190ffa 0x46409984030af1 0xa0401880a700de 0x1f401083f7005a) (w 0x61a018c0270856 0x92437f887302ea 0x354018816b044a 0x841fb807b004e)) (q (w 0x18e42554021889e 0x33c0b184cf0942 0x83c0df81ff0402 0x9dc10580ed04e6) (w 0x9e11e809f04f6 0x9c018c1b301e5 0x92013c23d013e 0x10842ee40218042))) (q (q (w 0x842f340258ace 0x17a4213858880df 0xe742ee85db0fbe 0x9603780250932) (w 0x12642d4816f0bb9 0x1f7c0378025073a 0x960378499073a 0x177c11983730301)) (q (w 0x1b840e285db0bda 0x159c24185e905be 0x6c24c839d0bd6 0x1cc203dc7e500de) (w 0x1bc03d807d873a 0xc6c0bf854680f7 0x2a2053c4670ebe 0x151c11982e50122))))) (q (q (q (q (w 0x29c0e881e904f6 0x1b84092843702e2 0x162404682b505be 0x169c2f585670bd2) (w 0xb7424c8025073a 0x103c3f2806f00f6 0x96037839d0e62 0xc6c16482970511)) (q (w 0x51c1b783d300df 0x132a03dc2b5073a 0x1d241fa846b0196 0x17c42fa84390ada) (w 0x9601287e9056a 0x8fa053c8670a11 0x942f540a9813a 0x185c3ab81b4804b))) (q (q (w 0x214433b40d58042 0x84339866b0233 0x842ba80d5023f 0xd7c15740d5804a) (w 0x13209ec0210eae 0x51e06a80250036 0x18920a4c49d0291 0x546310861910a2)) (q (w 0x35606a81470292 0x160c0a4c43908bd 0x51c06a85770afe 0x1f54029825281ab) (w 0x27c0c082390482 0x3420a3c66f0c5e 0x7140a340d18b86 0x18041ea856d0dc2)))) (q (q (q (w 0x19ac30b859701a2 0x1d5c06a8025043a 0x176421640d18042 0x814062842c81ab) (w 0x10b430f85aa818b 0x3160688025018a 0x41403a826b039d 0x5c409e808d03c6)) (q (w 0x9416f86e1086e 0x3441ce80210eae 0x1d606286190b5e 0x1d8a062c1190ce5) (w 0x1762068c2df091e 0x47c21685d110a2 0x1292082c0210446 0x5cc23b84d70402))) (q (q (w 0x9208cc57d091a 0x1d40a88075020a 0x13ec135822a80eb 0x842e186e102e2) (w 0x1194094833a820b 0x95421881ef04ee 0x10dc0b8821f029e 0x8f42e182df0dc2)) (q (w 0x36c08284530b2e 0x5c40a741058042 0x30405881990dc2 0x842e181050c02) (w 0x14b2082c0210cd6 0x47e3d382c905e2 0x8a4003810901fd 0x7fc105817304ee))))))) (q (q (q (q (q (q (w 0x1abc26e86d7099a 0x47c14d850b05ae 0x68442083af0912 0x5c427d814f04aa) (w 0xb7c37081c50886 0x113c2e1866f056a 0x843358105066a 0x18040608080800f)) (q (w 0x842e180db000e 0x1d40028575018a 0x8410e866b004a 0x126410881aa800f) (w 0xad408380d08103 0xe042b440c587aa 0x123c09b83d70d42 0x15ec12a825701a2))) (q (q (w 0x8b207fc4450dc2 0xcf427341058932 0x40624c810107a2 0x40409081d304ed) (w 0xe741368205020a 0x15941bf81368203 0x3fe07f82de820f 0x3fc42083a30201)) (q (w 0x12641ce81070ad2 0x941c2801b0aee 0x47207fc00700ea 0x3c3ad80fb0172) (w 0x4061b7813b01b6 0x41e2c18007004a 0x2e403088510a6d 0x36c007875b01f6)))) (q (q (q (w 0x60a084c36f0276 0x3c3ad80fb0172 0xdbc084813b01b6 0x1cc0eb82ac8213) (w 0x1d4438582bd0faa 0x95c21c83f90506 0x5242bf407384b2 0x3fc08381090aee)) (q (w 0x19da003c007004a 0x15c25240ff8042 0x3141eb84d7057e 0x38c1ba856301a2) (w 0x11bc1be41078c5e 0x1d443608491057a 0xe02084c25904ae 0xfb41b6836707ae))) (q (q (w 0x1f540518670823b 0x1b040aa82bd0232 0x95c1ea848f0ea2 0x2ec058411f84b2) (w 0x3642a081378dd6 0x3662e18153054a 0x41c005809f079d 0x42408e83f3057a)) (q (w 0x96406c8601023e 0x19bc317825504ae 0x602083c02107aa 0x11141ae809107ce) (w 0x18bc071837505be 0x3343cf413d8cde 0x1bdc222872307ae 0x51e24b85310e5e))))) (q (q (q (q (w 0x51a0a4c1251011 0x4f20a3c72f10ba 0x9ac0bd413d8042 0x3662e180d9029f) (w 0x18040a4800b0279 0x19ac07f810701b2 0x814254400b8042 0x20430684990422)) (q (w 0x1c005826d0bb2 0x97a040c02500ea 0xda4359834d0e46 0x12e417a8206820f) (w 0xcfc0ae80e507be 0x12b423b83930dae 0xaf408380cd06c6 0x424245811d07e6))) (q (q (w 0x96412b83d50832 0x42624782de820f 0x405a80a30689 0x42420c8001820e) (w 0x41e227800907aa 0x3c2084c419028d 0x4bc02c82e50f42 0x42e0858276823b)) (q (w 0xf4419e81050a89 0x48409787fb0156 0x9b408483a30216 0x41c1028499073a) (w 0xf5c42640ab8012 0x3162b180d1018a 0xad406280570f85 0xb2a068c009018b)))) (q (q (q (w 0x164172811d0056 0xe8c1bb85490057 0xb7c42086e1088a 0x173a082c3d50bc2) (w 0x8cc11b821302b2 0x150c092827904ee 0xe8c1d783770056 0x210437084450886)) (q (w 0x2408282b505be 0x2ac06883d5073a 0x1c03a800b0102 0x28c105402b804a) (w 0x135c27084a50476 0x1a8417480cf08ea 0x1b2a055c5630ec6 0x155406787d50476))) (q (q (w 0x123c1bb874907ea 0x2415a80ab0746 0x2612c82570cf6 0x2ae2e38153021d) (w 0x180c00481490b31 0x1264040802b0156 0x1c012800b073a 0xdb2004c1b700ea)) (q (w 0x9ba005c0cf057a 0x213a015c0b50146 0x1802040c2b50ac6 0xf5404040ab81b2) (w 0xd2c14f85c0816b 0x33c15e800b06d6 0xac05a40d18042 0x15f4141869701a2)))))) (q (q (q (q (q (w 0x1d400485d307aa 0xae004869d000e 0xa9407481370a55 0x1764015860d02a6) (w 0xae012864504aa 0x1d400381490b45 0x43429540b58056 0x85410980bb02ca)) (q (w 0x168c09282770466 0x2d42ec860d02a6 0x1d400380250056 0x47c000402b8d06) (w 0x462000c3d50d1e 0x106415e815f06c2 0x1cc1fc87510f36 0x61ea80010872))) (q (q (w 0x167a039c7870c79 0x214403980010292 0x2d603980c48003 0x2ec0b2810d0a6d) (w 0x9dc11982150426 0x18240a9859f024a 0x2d442880c58ba2 0x49401340018002)) (q (w 0xac0008599004f 0x1d400380090ba6 0xaf43a440b5804a 0x26c10f40d1819e) (w 0x180c0a98117029e 0xac00085c7016a 0x1d400380090ba6 0x4042c14001804a)))) (q (q (q (w 0x16a003c02501fe 0x5c43c14009881a 0x1d24015c3f50196 0xad400486730872) (w 0x8430b85750042 0x260038001004a 0x13ea02dc49d00f5 0x188421c83f502e2)) (q (w 0x403e82b500b6 0x240038255009a 0x16c310404d804a 0x16e000807d107a) (w 0x13402d883d0afd 0x1c000800900fa 0x67c04780388013 0xefc08d80af07c6))) (q (q (w 0x10342e186df0dd6 0x20140c6404d8856 0x21cc1f58167052e 0x36c026826906f2) (w 0x8415a85c3081a 0x154c0b881ec809b 0x19cc21c881d07ea 0x170c2ba82b5009a)) (q (w 0x1c00080250042 0x1d6c00f404d8012 0x7e1b780db001e 0x10e43a487db07e9) (w 0x95415a86df003e 0xe8c03783cc803f 0xdbc1ce82b51082 0x1f4003813b003e))))) (q (q (q (q (w 0x7e0128001009a 0x75c27b84250559 0x10c0b987d509ae 0xad4186874907ea) (w 0x96412b84390e16 0x15b423586ad00b7 0x7c2bd857f0872 0x4004804d00fa)) (q (w 0x1e2018007000a 0x10e42b6841700b5 0x207c22a4009907a 0x10ac3ab81f9009e) (w 0x1d9a00fc617081a 0x8c40aa82b50056 0x19cc30b80ff0872 0x165a00fc021003e))) (q (q (w 0x7c01083d9004e 0x7e20180210156 0xae00f80d50c49 0x129419380570599) (w 0x70c0b984d709ee 0xfd423584170926 0xc34068870b0ada 0xac03980770872)) (q (w 0x7c03e82b50ac6 0x8bc0128001000e 0x4003801f00fa 0x136c2de402b804a) (w 0xed41938523059a 0x11c41a583f30a42 0x13615a87630ece 0xac1ec80270b45)))) (q (q (q (w 0x167a027c001000e 0x1cc1ec80270012 0x400f807d009e 0x13e003802b004a) (w 0x105421e843b0099 0xad43b38749051e 0x9542ec8098809b 0x494112823304ee)) (q (w 0x183402680cb0b46 0x7c03e80210d3a 0x2ec1528536809b 0x182412a8153001a) (w 0x1340398009018a 0x400f807d009e 0x8bc003802b004a 0x4003801f00fa))) (q (q (w 0x2e40444001804a 0x36c00780fb0eb6 0x15e41b780250276 0x1e00080210cda) (w 0x8433680350049 0x434640098002 0x96406781e0803f 0x52404f823d0ff2)) (q (w 0x18d4342859b024a 0x19e4004861b003e 0x40a015c001000e 0x155c0288341027e) (w 0x166c092812301e2 0xe742e58499011a 0x44c08882f8806b 0x129c1d783150a1e)))))))) (q (q (q (q (q (q (q (w 0x24c0298351095a 0x4940c480f10046 0xd4344830d0b36 0x8e33c86850c6a) (w 0x2ec0b2810d0a79 0x6c437f80b10426 0xd62e580cb02a6 0x7c01586050046)) (q (w 0x19b401280090c36 0x7e00380210002 0x186c1ec80270b35 0x400f80070012) (w 0x624048800c8043 0x8430280350b36 0x1c00f80090c36 0xfa2003c001004a))) (q (q (w 0x188a004c16d0556 0xcb4041401f8936 0x30c3b540218d1e 0x105c20a87fe8047) (w 0x9e1dd8354804b 0xae14e83fd0f4d 0xd630980070c29 0x82c01e805710c1)) (q (w 0x17fa026c0ed01e6 0x178a027c5fd005a 0x149202dc02d000e 0x1792037c007005a) (w 0x50424e85bf0c5a 0x175431685f280eb 0x16a03bc141093a 0x1dc00385bb0c5a)))) (q (q (q (w 0x12740a08075005a 0x20e14e87a680f7 0x125a044c41f08fd 0x1de2046c3ad087e) (w 0xd6407680f3007a 0xfc02083f28133 0x191a04dc3d701e2 0xeac12340ab8656)) (q (w 0x2c604f8188815f 0x2d601680070c95 0x13e2ff8007009d 0x1ba062c6c70765) (w 0x175400c8013003a 0x6400e80130a72 0x6603786428027 0x7627585270765))) (q (q (w 0x11c41c186f107b5 0xb6c00c87be80df 0x6600982e705c2 0x5e1dc813b002d) (w 0x14e206ac1790309 0x14e205ec0b7017a 0x129206cc06100ca 0x15f43ce40e9812a)) (q (w 0x14c04040ff87aa 0xbb4153408180ae 0x6940d1820e8203 0xab40d186328207) (w 0x1dc43b241058846 0x14c253410783ce 0x10e41e5410980ae 0x41e24d81068217))))) (q (q (q (q (w 0x1fb2086c0470fa9 0x20e3f88083010a 0xec2042c39d0905 0x28c074410f8212) (w 0x37406b852481d3 0x446003862681af 0x15ca089c1250b29 0x199a08bc571005a)) (q (w 0x92a08cc657005a 0x10243f0411b813e 0x47e200814c823b 0x26a019c0950065) (w 0xb4326409b87f6 0x4be0d183dc8247 0x184c09bc02d0c29 0xb4003864e827b))) (q (q (w 0x600085928283 0x40616681010595 0x21020a3c4391039 0x52615a83ab0fce) (w 0xb320a6c3fb0f4d 0x14d427b81090722 0x128a0a7c4350a66 0xc741e3415183ea)) (q (w 0x13e027860a82a7 0x934083819b03e5 0x93424d81eb03f2 0x93402741078b7e) (w 0x55e204865c82ab 0x5761cc839f0f7d 0x1952091c0070245 0x2620afc007005a)))) (q (q (q (w 0xb432c40998f8a 0x164a0b7c66902db 0x87a0b9c595005a 0x197a024c04b0092) (w 0x2d432d417b8282 0x48e091865c82fb 0x5fe10580950fdd 0x63a0c0c02d0cb5)) (q (w 0x60432541838f92 0x62e31b804e8303 0x3120c7c215009d 0xe3404c40c588f2) (w 0x1e4c22b4099824e 0x666392804e832b 0x19420cac4410329 0x6b4156419b800e))) (q (q (w 0x49404f8272833b 0x5960b2804e8343 0x13a0d1c217009d 0x2dc02740c18182) (w 0x2ee05d804e816f 0x13a061c0c3009d 0x924027416982d2 0x5ae0b5804e8357)) (q (w 0x13a0d7c251009d 0x1bfc02741b18426 0x6d63d5804e8367 0x13a0dbc7d1009d) (w 0x3402741938326 0x6e62c7804e801b 0x13a0e0c35b009d 0x20a4027406380c6)))))) (q (q (q (q (q (w 0x7263a0804e838f 0x13a0e6c2d3009d 0x45402741cf844a 0x26004804e822b) (w 0x13a0e9c6dd009d 0x2f402740238046 0x13e083804e817b 0x37e07080df0a71)) (q (w 0x196a070c0590235 0x69c097410780f6 0x129c394850e8237 0xd2072c0a301ca) (w 0x69e05a812f80f6 0x4be0d3812f0cb5 0x4dc097802d020d 0x1992097c259025e))) (q (q (w 0x70430a404f809e 0x70603a8614826f 0x75e1b786bf0cb5 0xaac004847d038d) (w 0x74410d81b28013 0x204407c855103ae 0x36400486f90a72 0x5ac0db81b90466)) (q (w 0x4dc06085bf0bca 0x8cc0e785e48013 0x9d412a86de81f3 0x4dc0e880d4826f) (w 0x3640b580f9017a 0x17940b581a30372 0x2f402e808681ab 0x50c004807b01ee)))) (q (q (q (w 0x18a043c0d50c2a 0x50c03d86f906e2 0x2406a8615010e 0xf24199804e80c7) (w 0x196c2ca838d0256 0x1544004807b0c92 0x2606a861500c6 0x13e2f9805b0bc9)) (q (w 0xf4202dc23500bd 0xcb41ab405f8932 0x6540de841a80c7 0x2b401340878872) (w 0x200c23a824481ab 0xe4c3cc40d9815a 0xde1dc803681ef 0x3e62dd842d009d))) (q (q (w 0xb640178071033d 0x62c0378760805f 0x11c08e406f853a 0x10bc232403f807e) (w 0x1c6408804e808f 0x45a006c00d009d 0x59c0274117800e 0x4ae206804e823b)) (q (w 0x172209bc1cf009d 0x19c02741438666 0x153c016855080cf 0x54089857282cf) (w 0x6ca0c5c0750c2a 0x74423280d90896 0x5742ca833704f6 0x10ac03a86150b7e))))) (q (q (q (q (w 0x19243ef82330932 0x6ca03ec07d0932 0x4a42a8806d01aa 0xe7c0ae8595066e) (w 0x62c32487310706 0x1d430a85bf00fa 0x9c08a407d8466 0x4ec2b980a10bca)) (q (w 0x5741c182330b7e 0x1f41ce86490b2a 0x12643b284990fbe 0xf543158082804f) (w 0x964249846d08f2 0x20bc17e803f0faa 0x107c0d68465086e 0x113c330802b0fe2))) (q (q (w 0xf5419b83010932 0x9c32e817b07f6 0xae33380750c2a 0x197440184750fe5) (w 0x9c00a8649015a 0x5340ae8088802b 0x9ec0e8817b0056 0x1bc1198669053a)) (q (w 0x6c32484990812 0xae33380270cba 0x1b40ae842f08fd 0x15441a08151005e) (w 0x6cc0d7802b0252 0x16fc2ca806f0356 0x1924333813b0812 0x1264013865d0036)))) (q (q (q (w 0x6c00a85948037 0x5a402740158276 0x9e0c6804e8037 0x13a015c165009d) (w 0x5ac027402f80c2 0x18605b81a2807f 0xa036c185009d 0x8843dd406f87fe)) (q (w 0x20e09780ea80fb 0x9dc0d081bf0b21 0x3cc076827b007a 0x1a2a044c09f047a) (w 0x59a056c4010816 0x73406081730252 0x12602e804904d6 0x59c03586e3009d))) (q (q (w 0x3d406081730252 0x48400b82950092 0xb405e401781b6 0x1c40b340498326) (w 0x3c1b781730252 0x5e06d80170092 0x165c09480710aa5 0x602024c01701b6)) (q (w 0x5e00b80490182 0x12609680c102e5 0x4d4096814b009d 0x13a00bc0170092) (w 0x45c2b940498dd6 0x1ae0bc804e80bb 0x5ca05bc2a5009d 0x3560928595000e))))))) (q (q (q (q (q (q (w 0x17206cc02b0361 0x5c0c8801701aa 0x176003816e802f 0x66a06ac02d0221) (w 0xb400040eb805a 0xde09f80368003 0x13a04dc3d50135 0x7e4027411183ee)) (q (w 0x4d60fd804e822b 0x13a0a5c1e3009d 0x5d4027406580ca 0x5760bb804e82a3) (w 0x262027c187009d 0x10540a740998142 0x53e08a82848143 0x27c11e80310111))) (q (q (w 0x87a044c1250063 0x402092c1510396 0x37400c41658a12 0x15c206ec82d01f6) (w 0x11407740fb800e 0x3f406e40418082 0x10e401d810a808b 0x2d605a86748077)) (q (w 0x9a005c3ab0015 0x574025819f0056 0xae07c8612804f 0xf92013c027009d) (w 0x62025c433023a 0x362027c02f00ca 0x2d432d4065835e 0x366201817a816b)))) (q (q (q (w 0x6202cc05910d9 0x1f2438340bf817e 0x3e6009829281bb 0x83207ec1510ee1) (w 0x9fa085c20b0352 0x3f6009821f01fa 0x1dc208ec013033d 0x4c0d9415d8026)) (q (w 0x5ae009837882d3 0x9a0b7c0130405 0x2e402740138026 0x1a2c0578674804f) (w 0x1a6c311866700ee 0x1ae42d0404f8d3e 0xfbc23986a30b02 0x13c05682b50872))) (q (q (w 0x199c34d869f0d16 0x2b60168656809f 0x1dc33a80b30b41 0x3f203bc6230b02) (w 0x32c0278115003e 0x7e311807704ca 0x4cc1d5810f01e5 0x1a7c05880cd013e)) (q (w 0x160400f86930c82 0x9ac02440778cce 0x19d403b85a08093 0x113402380c680ef) (w 0xdc09a8377051a 0x1574028813f0682 0x64404f80e101e6 0xe742c0801f0b42))))) (q (q (q (q (w 0x13c03b84990232 0xde02a84ac803f 0x1a7c34d80af0d15 0x2e405f40478cce) (w 0x1a7c1d58840809f 0xe405c808e80ab 0x12c40a83e3023a 0x1b841fb86810856)) (q (w 0x54403581710eaa 0x15412a80db043e 0xeac01686570d16 0x7c02386670d3e) (w 0x3c01380448073 0x19d432b836f0276 0x199c016801f0072 0x5140338044801f))) (q (q (w 0x9e0e283f2803f 0x32201cc48101b9 0x1040694045834a 0x4241d580ef059a) (w 0x1c7410582010e5e 0x106260800f065a 0xd2409881db0515 0x10404a810910d2)) (q (w 0x13b40f8808d0a16 0x13a427584ab0116 0x106007871d09ca 0xb5a023c141001d) (w 0xa4258817f0156 0xa610580950412 0x13a40cb81270071 0x11c32f40398e3a)))) (q (q (q (w 0xae402982cc808f 0x217c1d380288097 0x10423d81ff0e9e 0x12c21c8853010e) (w 0xa60078403065a 0x214c014807d0071 0x100c1968439010e 0x5243324029801e)) (q (w 0x100c03980210052 0xbdc0c14029801e 0x10e4386870700c6 0xc42cf8133001e) (w 0x8403980290266 0x19a2010c00f0806 0x11c010800f00ba 0x840be800e8043))) (q (q (w 0x15ca014c5790043 0x15d42c18029015e 0x1652010c0210afe 0x1d430a862b0062) (w 0x8403a86150226 0x31437340298cc2 0x4bc041831f064e 0x83a018c40b010e)) (q (w 0xe60078103033a 0x1061f7810d07e1 0xe621c80450071 0x11600781410051) (w 0x82c041807d0fa9 0x1da4068847308d6 0x17421c811f0072 0x841de80eb008a)))))) (q (q (q (q (q (w 0x12e00780290816 0x1d2403c80e702c9 0xad421c885101a2 0xc06a805d008a) (w 0x28c007840b0052 0x29c08040298096 0x2242cf404581ce 0x18f4010807b0c42)) (q (w 0x15cc010c0290d1e 0x12e01085788053 0x12c2bf806f01f5 0x86014800f0042) (w 0x126c070816f0aa1 0x532014c0210b2a 0x1b0418382c30a5a 0xec2025c40307aa))) (q (q (w 0x58c26984d10f92 0x1bf435780330096 0x14c02b82410472 0x120429780f3009a) (w 0x1634395809f0166 0x8422780290c1e 0x198432d800f008e 0x1652014c6690382)) (q (w 0x18ac01486610112 0x42c09380f28053 0x11d423881c30102 0xeac38187551082) (w 0x3c15a80250806 0x12e003802a8067 0x100c0018033034d 0x110c0724033801e)))) (q (q (q (w 0xeac00588550ec6 0xad401285630806 0x3a005c00f10b6 0xcc005804d834e) (w 0x2e00784030006 0x2c019c0890001 0x2e00782b5004a 0x11cc1ea84d3012d)) (q (w 0x33c02b8081095a 0x158c20180ed01e6 0x9940a74053801e 0x113c00787af006a) (w 0x2c00784030006 0x13202ac0530242 0x13600784030006 0x14e029813300a9))) (q (q (w 0x9402980330099 0x282012c00f056a 0x11c41a5830f004e 0x100c3b187670e92) (w 0x9e0078563056a 0x33c02280e90621 0x2c01280a3004e 0x100c00182b5089e)) (q (w 0x8401480d5001e 0x142a005c00f008e 0x120429787c902a6 0x8611e80f7025a) (w 0x15e2012c00b0ae5 0xc07d40278016 0x3c0138403004a 0xf4079400b8016))))) (q (q (q (q (w 0x70432d402581da 0xa6015864a804f 0x12a015c0eb0cc1 0x33401b4033805a) (w 0x9607680f3004a 0x5605a8015004d 0x50a01bc007001d 0xd242a882970e02)) (q (w 0x102c005805100ce 0xdc334403d801e 0x2440388550808b 0x842db827303aa) (w 0x1406d8595025a 0x2c330804501c6 0x51c2a84021806e 0x541b7801f0cca))) (q (q (w 0x2c02280210cb6 0x3c01b865f0806 0x13c01e80f4803f 0x4e42ca806b0cca) (w 0x2c06d822701f2 0xdc00f80270c2a 0x522010c16d003f 0x5ec01080378806)) (q (w 0x7541c9403d801e 0x8f4094827b04ee 0xba41d1805f0672 0xca4190850b09ba) (w 0x19c16681670636 0xac071800500a2 0xf40be813b10b6 0x100c06d803b02be)))) (q (q (q (w 0x2c0bd802d056a 0x7c007813d0042 0xadc0ad87d4808b 0xfcc3b384450086) (w 0x11cc23a82010ada 0x2c07186531002 0x3c02d82b50806 0x11407a809102e6)) (q (w 0x8400580db0276 0x5f409e802b02f6 0xae007801f007a 0x5ec01680370051) (w 0x7c010802b04da 0x16740b94021801e 0xa600f80210c92 0xc243fa80390039))) (q (q (w 0x36c01d869100fe 0x192407180050062 0x199421c882f0cc2 0x19c007800b002a) (w 0x199421c881d02ce 0x197c0058029002a 0x36400f80210cd2 0xccc0b34005801e)) (q (w 0x9f40e8811108ae 0x544332815d0872 0x89c07c82650272 0x4f4013865f0cd2) (w 0x7c01080050016 0x3c010865f0806 0x14060800c800b 0x3b2005c0070ae6))))))))) (q (q (q (q (q (w 0x544007c27700d2 0x5a40488017003b 0x4dc00680350466 0xd3c01f800b036a) (w 0x4c321400b800a 0x5a40d580bb0296 0x4dc006812b0046 0x1401f80af0d36)) (q (w 0x443bb40138d16 0x4dc09f802302d2 0x294123855d0746 0xe74398869b0d16) (w 0x199c0098675000a 0x2c311869f0016 0x140aa81368017 0x242b9400b8016))) (q (q (w 0x140d14009800a 0x7e002818e8027 0x6c2010c0050185 0x140b44023800a) (w 0xa600281b4804f 0x722015c0050331 0x140e94031800a 0xe600280bc806b)) (q (w 0x30201dc0050325 0x1401f403d800a 0x6e002801a807f 0x18200bc005002d) (w 0x1409b4043800a 0x36002800c808b 0x62002c00500c9 0x10e01f80310086)))) (q (q (q (w 0x35c017812500d9 0xfc00580310086 0x3c2b8402f82a2 0x8cc0138151005e) (w 0x5c0068091008a 0x74013400f8016 0x114119802d0012 0x3c00b800d0122)) (q (w 0x2c014813c8013 0x62004c009007e 0x4a005c0350056 0x2a006c0210036) (w 0x87c0a8806b004e 0x37c005c00502d6 0x7a007c649001a 0x54403580270072))) (q (q (w 0x36c002816b043e 0x2642ca40138ae6 0x1974330865b0026 0x5ea007c009001e) (w 0x2c08c4013806e 0x2e08c800d0022 0x1a02006c00f0026 0x2d2007c0090246)) (q (w 0xf42d6800d801a 0x199400a85728023 0x1922009c00d077a 0x56404886c9010a) (w 0x16200ac023003e 0x624078811b0126 0x12432f80cb07aa 0x9c13d81bb0b2a))))) (q (q (q (q (w 0x5c31580150466 0x4c0ab800d0932 0x41c30a8009001e 0x199c332800d077a) (w 0x7c05b803a8027 0x124002802702d6 0x45c009802d01b6 0x442c040058026)) (q (w 0x160028013015a 0x13bc04e802503b9 0x95c08d84e109d2 0x3c009827704f6) (w 0x2a404080f28023 0x3fc04d83d50022 0x3c00983fb002e 0x3ac06a817b0002))) (q (q (w 0x4c00680330026 0x102000c00b000a 0xf5407f8105105e 0x197c002c0010872) (w 0x19740008667080a 0x4600480170cc2 0x4600881c10019 0x101407580170009)) (q (w 0xcc0088001001e 0x2c0bd8011001a 0x1600386690003 0x19640b080030cd1) (w 0x1a7c0048001000a 0x2 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h91 h92 h100 h122 h123 h126 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2704203 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1245 57),(R u36 Z2653 36),Z4041⟩,⟨Z406,(R Z1655 u92 92),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z4145 u124 124)⟩,⟨(R (R Z644 u5 5) u15 15),Z1958,Z3610,(R (R Z644 u5 5) u15 15)⟩,⟨Z1022,(R (R Z2325 u105 105) u125 125),(R Z3937 u124 124),Z1022⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1449 21),Z2765,Z4075⟩,⟨Z472,(R u36 Z1728 36),Z3317,Z472⟩,⟨Z777,(R u36 Z2018 36),Z3752,Z777⟩,⟨Z1076,(R u126 Z2372 126),(R (R Z3958 u78 78) u124 124),Z1076⟩⟩,⟨⟨(R u1 Z92 1),Z1517,Z2815,(R Z4097 u124 124)⟩,⟨Z501,(R u36 Z1819 36),Z3425,Z501⟩,⟨(R u79 Z813 79),Z2057,Z3868,(R u79 Z813 79)⟩,⟨(R u21 Z1133 21),Z2444,Z3999,(R u21 Z1133 21)⟩⟩,⟨⟨Z175,(R u79 Z1582 79),Z2907,(R Z4127 u107 107)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1894 101),Z3517,(R u91 (R u79 Z555 79) 91)⟩,⟨(R Z904 u20 20),Z2181,(R Z3918 u78 78),(R Z904 u20 20)⟩,⟨Z1214,(R (R Z2567 u58 58) u178 178),(R Z4021 u20 20),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u36 Z2661 36),Z4046⟩,⟨(R u1 Z420 1),Z1659,Z3225,(R Z4150 u115 115)⟩,⟨Z672,(R u37 Z1969 37),Z3641,Z672⟩,⟨(R Z1039 u92 92),Z2336,(R (R Z3943 u20 20) u78 78),(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1470 u157 157),(R Z2778 u62 62),Z4082⟩,⟨Z476,Z1755,Z3322,Z476⟩,⟨Z791,(R u36 Z2024 36),Z3773,Z791⟩,⟨(R u21 Z1081 21),Z2387,Z3983,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u126 Z1533 126),Z2830,(R Z4114 u107 107)⟩,⟨(R Z510 u78 78),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3446,(R Z510 u78 78)⟩,⟨Z823,(R u57 Z2074 57),Z3901,Z823⟩,⟨(R u85 Z1156 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4003 u115 115),(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 (R u79 Z1591 79) 91),Z2911,(R (R Z4132 u107 107) u127 127)⟩,⟨Z570,(R u101 Z1901 101),Z3524,Z570⟩,⟨Z923,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3923,Z923⟩,⟨Z1218,(R (R Z2592 u113 113) u122 122),(R Z4026 u20 20),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1331,Z2700,Z4066⟩,⟨Z459,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4155⟩,⟨Z688,(R u37 Z1974 37),Z3666,Z688⟩,⟨(R u21 Z1045 21),Z2347,(R Z3948 u78 78),(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1496 u89 89) u125 125),(R u126 Z2794 126),Z4086⟩,⟨Z480,Z1765,Z3327,Z480⟩,⟨Z795,(R u36 Z2030 36),Z3817,Z795⟩,⟨(R u85 Z1103 85),Z2399,Z3989,(R u85 Z1103 85)⟩⟩,⟨⟨Z141,(R u126 Z1544 126),Z2862,Z4118⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1873 37),Z3491,(R (R Z533 u15 15) u27 27)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2135,(R Z3908 u107 107),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1182,Z2485,Z4010,Z1182⟩⟩,⟨⟨Z336,Z1614,(R u57 Z2926 57),Z4136⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1908 37),Z3551,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z936,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3929,Z936⟩,⟨Z1222,(R (R Z2616 u59 59) u179 179),(R Z4030 u20 20),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1339 u89 89) u122 122),(R u37 (R u21 Z2720 21) 37),Z4071⟩,⟨Z466,(R u36 Z1723 36),(R u126 Z3304 126),(R Z4161 u127 127)⟩,⟨(R u79 Z771 79),(R u101 Z2000 101),Z3742,(R u79 Z771 79)⟩,⟨(R u85 Z1060 85),(R u126 Z2358 126),(R Z3953 u78 78),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1506,Z2811,Z4091⟩,⟨Z489,(R u36 Z1775 36),Z3415,Z489⟩,⟨(R u79 Z809 79),Z2046,Z3823,(R u79 Z809 79)⟩,⟨(R u85 Z1111 85),(R u79 Z2417 79),Z3995,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1562,(R (R Z2885 u64 64) u184 184),(R Z4123 u127 127)⟩,⟨(R u79 Z543 79),(R u101 Z1889 101),Z3501,(R u79 Z543 79)⟩,⟨Z883,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3913,Z883⟩,⟨Z1202,Z2541,(R Z4016 u127 127),Z1202⟩⟩,⟨⟨Z372,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3117 57),(R Z4141 u115 115)⟩,⟨(R Z615 u92 92),(R Z1931 u166 166),Z3560,(R Z615 u92 92)⟩,⟨(R u91 Z970 91),(R u37 Z2281 37),(R Z3933 u115 115),(R u91 Z970 91)⟩,⟨Z1226,Z2648,Z4036,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1256 u27 27),(R u36 Z2655 36),Z4042⟩,⟨(R u1 Z408 1),Z1656,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z4147 u127 127)⟩,⟨(R u79 Z656 79),(R u37 Z1959 37),Z3612,(R u79 Z656 79)⟩,⟨Z1027,Z2329,(R Z3939 u127 127),Z1027⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1452 21),Z2766,(R Z4076 u124 124)⟩,⟨Z473,Z1729,Z3318,Z473⟩,⟨Z788,Z2019,Z3754,Z788⟩,⟨(R u21 Z1077 21),Z2382,(R (R Z3960 u78 78) u127 127),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1524 u62 62),Z2823,(R Z4098 u124 124)⟩,⟨Z505,(R u36 Z1822 36),Z3427,Z505⟩,⟨Z820,(R Z2059 u100 100),(R Z3896 u78 78),Z820⟩,⟨(R u21 Z1140 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4000,(R u21 Z1140 21)⟩⟩,⟨⟨Z178,(R u91 Z1584 91),Z2908,(R Z4128 u107 107)⟩,⟨Z565,(R u101 Z1895 101),Z3519,Z565⟩,⟨(R Z906 u20 20),Z2185,Z3920,(R Z906 u20 20)⟩,⟨Z1215,(R (R Z2588 u113 113) u122 122),(R Z4023 u20 20),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u36 Z2664 36),(R Z4047 u124 124)⟩,⟨(R u65 Z434 65),(R u37 (R u1 Z1666 1) 37),Z3226,(R (R Z4151 u115 115) u124 124)⟩,⟨Z683,(R u37 Z1970 37),Z3661,Z683⟩,⟨(R Z1040 u92 92),Z2340,(R Z3944 u78 78),(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1475 85),(R u126 Z2790 126),(R Z4083 u107 107)⟩,⟨Z477,Z1758,Z3323,Z477⟩,⟨Z792,Z2025,Z3774,Z792⟩,⟨(R u21 Z1082 21),Z2388,Z3984,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1537,Z2842,Z4115⟩,⟨Z512,(R (R (R u36 Z1842 36) u44 44) u164 164),Z3447,Z512⟩,⟨Z830,(R u57 Z2076 57),Z3903,Z830⟩,⟨(R u85 Z1157 85),Z2463,(R Z4004 u115 115),(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u91 (R u79 Z1596 79) 91),(R u57 Z2923 57),Z4133⟩,⟨Z576,(R u101 (R Z1904 u69 69) 101),Z3525,Z576⟩,⟨Z924,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3925,Z924⟩,⟨Z1219,(R Z2593 u122 122),(R (R Z4027 u20 20) u115 115),Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u37 (R u21 Z2710 21) 37),Z4068⟩,⟨Z460,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4156 u124 124)⟩,⟨Z690,(R Z1983 u167 167),Z3668,Z690⟩,⟨(R u21 Z1046 21),Z2351,(R Z3950 u78 78),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1500,(R u126 Z2797 126),Z4088⟩,⟨Z481,(R u36 Z1770 36),Z3328,Z481⟩,⟨Z796,Z2031,Z3820,Z796⟩,⟨(R u85 Z1104 85),(R Z2404 u15 15),Z3990,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1547 u78 78),(R (R Z2880 u64 64) u184 184),Z4119⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1875 37),Z3495,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3909,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1191,Z2487,(R Z4011 u124 124),Z1191⟩⟩,⟨⟨(R u79 Z344 79),Z1620,(R u57 Z2927 57),Z4137⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1910 37),Z3555,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z957 u20 20) u27 27),(R (R (R Z2273 u100 100) u107 107) u124 124),(R Z3930 u107 107),(R (R Z957 u20 20) u27 27)⟩,⟨Z1223,(R (R Z2618 u59 59) u179 179),(R (R Z4031 u20 20) u124 124),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1340 u92 92) u122 122),(R u101 (R u85 Z2736 85) 101),(R Z4072 u115 115)⟩,⟨Z469,(R u36 Z1724 36),(R u126 Z3305 126),(R Z4162 u124 124)⟩,⟨(R u79 Z772 79),Z2011,Z3743,(R u79 Z772 79)⟩,⟨(R u85 Z1062 85),(R u126 Z2361 126),(R (R Z3954 u78 78) u115 115),(R u85 Z1062 85)⟩⟩,⟨⟨Z88,Z1511,Z2812,Z4092⟩,⟨Z495,Z1782,Z3417,Z495⟩,⟨(R u79 Z810 79),Z2047,Z3825,(R u79 Z810 79)⟩,⟨Z1129,(R (R Z2429 u107 107) u127 127),Z3996,Z1129⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1574 u15 15) u27 27),Z2896,(R Z4124 u107 107)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u101 Z1890 101),Z3503,(R u91 (R u79 Z544 79) 91)⟩,⟨Z900,(R (R Z2164 u105 105) u122 122),Z3914,Z900⟩,⟨(R Z1203 u20 20),(R (R Z2562 u58 58) u178 178),(R Z4017 u20 20),(R Z1203 u20 20)⟩⟩,⟨⟨Z403,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3118 57),Z4142⟩,⟨(R Z616 u92 92),(R u101 Z1934 101),Z3601,(R Z616 u92 92)⟩,⟨(R Z985 u115 115),(R u37 Z2284 37),Z3934,(R Z985 u115 115)⟩,⟨Z1227,Z2649,Z4037,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1288,Z2658,(R Z4043 u115 115)⟩,⟨(R u1 Z414 1),(R Z1657 u92 92),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z4148 u115 115)⟩,⟨(R u79 Z657 79),(R u37 Z1960 37),Z3613,(R u79 Z657 79)⟩,⟨(R Z1036 u92 92),Z2330,(R Z3941 u78 78),(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1458 21),Z2769,(R Z4078 u127 127)⟩,⟨Z474,Z1732,Z3319,Z474⟩,⟨Z789,(R u36 Z2022 36),Z3756,Z789⟩,⟨(R u21 Z1078 21),Z2383,(R Z3981 u20 20),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1527,Z2824,(R Z4101 u127 127)⟩,⟨(R Z506 u78 78),(R u36 Z1824 36),Z3428,(R Z506 u78 78)⟩,⟨Z821,(R u57 Z2067 57),Z3899,Z821⟩,⟨(R u21 Z1142 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4001,(R u21 Z1142 21)⟩⟩,⟨⟨Z181,(R u91 (R u79 Z1585 79) 91),Z2909,(R Z4129 u107 107)⟩,⟨Z566,(R u101 Z1896 101),Z3521,Z566⟩,⟨Z920,Z2188,Z3921,Z920⟩,⟨Z1216,(R (R Z2589 u113 113) u122 122),(R (R Z4024 u20 20) u107 107),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2686,(R Z4049 u127 127)⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1672 1) 37),Z3227,(R (R Z4153 u115 115) u127 127)⟩,⟨Z684,(R u37 Z1971 37),Z3663,Z684⟩,⟨(R Z1041 u92 92),Z2342,(R Z3946 u78 78),(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1481 85),Z2792,(R Z4084 u107 107)⟩,⟨Z478,(R Z1760 u100 100),Z3325,Z478⟩,⟨Z793,(R u36 Z2028 36),Z3810,Z793⟩,⟨(R u21 Z1083 21),Z2390,Z3987,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u126 Z1539 126),(R (R Z2858 u115 115) u127 127),Z4116⟩,⟨Z516,(R (R (R u36 Z1843 36) u44 44) u164 164),Z3449,Z516⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2080 57),Z3905,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1167 85),Z2483,Z4006,(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1606,(R u57 Z2924 57),(R Z4134 u115 115)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3545,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z929,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3926,Z929⟩,⟨Z1220,Z2613,(R Z4028 u20 20),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u37 (R u21 Z2716 21) 37),(R Z4069 u107 107)⟩,⟨Z462,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4157 u124 124)⟩,⟨(R Z692 u142 142),(R u101 Z1986 101),Z3670,(R Z692 u142 142)⟩,⟨(R u21 Z1053 21),(R Z2353 u62 62),(R (R Z3951 u78 78) u107 107),(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1501,Z2802,(R Z4089 u115 115)⟩,⟨Z484,(R u36 Z1773 36),Z3357,Z484⟩,⟨Z797,Z2035,Z3821,Z797⟩,⟨(R u85 Z1106 85),(R Z2406 u15 15),Z3991,(R u85 Z1106 85)⟩⟩,⟨⟨Z152,Z1553,(R (R Z2881 u64 64) u184 184),Z4120⟩,⟨(R u79 Z539 79),(R u37 Z1878 37),Z3496,(R u79 Z539 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3910,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1196,(R u57 Z2490 57),(R Z4012 u124 124),Z1196⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2928 57),(R Z4138 u124 124)⟩,⟨(R Z612 u92 92),(R u37 Z1911 37),Z3557,(R Z612 u92 92)⟩,⟨(R u91 Z967 91),(R (R (R Z2274 u100 100) u107 107) u124 124),Z3931,(R u91 Z967 91)⟩,⟨Z1224,(R (R Z2619 u59 59) u179 179),(R (R Z4033 u20 20) u127 127),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u123 (R u91 Z1387 91) 123),(R u101 (R u85 Z2742 85) 101),Z4073⟩,⟨Z470,(R u36 Z1726 36),(R u126 Z3306 126),(R Z4164 u127 127)⟩,⟨(R u79 Z773 79),(R u36 Z2016 36),Z3746,(R u79 Z773 79)⟩,⟨(R u85 Z1069 85),(R u126 Z2367 126),(R Z3956 u78 78),(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1512,Z2813,Z4095⟩,⟨Z499,Z1785,Z3420,Z499⟩,⟨(R u79 Z811 79),Z2051,Z3854,(R u79 Z811 79)⟩,⟨(R u21 Z1130 21),Z2435,(R Z3997 u107 107),(R u21 Z1130 21)⟩⟩,⟨⟨Z172,(R (R Z1579 u15 15) u27 27),Z2900,(R Z4125 u107 107)⟩,⟨(R u91 Z546 91),(R u101 Z1891 101),Z3505,(R u91 Z546 91)⟩,⟨Z901,(R (R Z2166 u105 105) u122 122),(R Z3915 u124 124),Z901⟩,⟨(R Z1205 u20 20),(R (R Z2563 u58 58) u178 178),(R Z4019 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨Z404,(R Z1653 u92 92),(R u126 Z3204 126),Z4143⟩,⟨(R Z617 u92 92),(R u101 Z1937 101),Z3602,(R Z617 u92 92)⟩,⟨Z1016,(R u37 Z2287 37),Z3935,Z1016⟩,⟨Z1231,(R u36 Z2650 36),Z4039,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1296,(R u36 Z2659 36),Z4045⟩,⟨(R u1 Z417 1),(R Z1658 u92 92),(R u126 (R Z3210 u122 122) 126),(R Z4149 u115 115)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1961 37),Z3635,(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1037 u92 92),Z2333,(R Z3942 u78 78),(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1462 21),(R Z2777 u62 62),Z4081⟩,⟨Z475,Z1737,Z3321,Z475⟩,⟨Z790,(R u36 Z2023 36),Z3757,Z790⟩,⟨(R u21 Z1080 21),Z2385,(R Z3982 u20 20),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u126 Z1530 126),Z2829,(R Z4102 u127 127)⟩,⟨(R Z507 u78 78),(R u36 Z1825 36),Z3430,(R Z507 u78 78)⟩,⟨Z822,(R u57 Z2070 57),(R Z3900 u20 20),Z822⟩,⟨(R u21 Z1144 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4002,(R u21 Z1144 21)⟩⟩,⟨⟨Z184,(R u79 Z1587 79),Z2910,(R (R Z4130 u107 107) u124 124)⟩,⟨Z567,(R u101 Z1898 101),Z3522,Z567⟩,⟨Z922,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3922 u20 20),Z922⟩,⟨Z1217,(R (R Z2591 u113 113) u122 122),(R Z4025 u20 20),Z1217⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2697 u100 100) u115 115) u124 124),Z4065⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 (R u1 Z1677 1) 37),Z3231,Z4154⟩,⟨Z687,(R u37 Z1972 37),Z3665,Z687⟩,⟨(R u21 Z1044 21),Z2344,(R Z3947 u78 78),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1487 85),(R u126 Z2793 126),Z4085⟩,⟨Z479,(R Z1761 u100 100),Z3326,Z479⟩,⟨Z794,(R u36 Z2029 36),Z3816,Z794⟩,⟨(R u21 Z1085 21),Z2394,Z3988,(R u21 Z1085 21)⟩⟩,⟨⟨Z139,(R u126 Z1541 126),Z2859,(R Z4117 u115 115)⟩,⟨Z521,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3488,Z521⟩,⟨(R u21 (R u1 Z842 1) 21),Z2117,Z3907,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1180,Z2484,Z4008,Z1180⟩⟩,⟨⟨(R u79 Z335 79),Z1609,(R u57 Z2925 57),Z4135⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1907 37),Z3546,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z932,Z2262,Z3927,Z932⟩,⟨Z1221,(R (R Z2615 u59 59) u179 179),(R Z4029 u20 20),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u37 (R u21 Z2719 21) 37),Z4070⟩,⟨Z463,Z1712,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4160 u127 127)⟩,⟨(R Z694 u142 142),(R u101 Z1987 101),Z3690,(R Z694 u142 142)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2354 u62 62),(R Z3952 u78 78),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1503,Z2806,(R Z4090 u115 115)⟩,⟨Z488,(R u36 Z1774 36),Z3412,Z488⟩,⟨(R u79 Z808 79),Z2045,Z3822,(R u79 Z808 79)⟩,⟨(R u85 Z1107 85),(R u79 Z2412 79),Z3992,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1557,(R (R Z2884 u64 64) u184 184),(R Z4121 u124 124)⟩,⟨(R u91 Z541 91),(R u37 (R Z1888 u5 5) 37),Z3500,(R u91 Z541 91)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3911 u115 115),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1197,Z2511,(R Z4015 u127 127),Z1197⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4140 u127 127)⟩,⟨(R Z614 u92 92),(R u37 Z1913 37),Z3559,(R Z614 u92 92)⟩,⟨Z968,(R u37 Z2278 37),Z3932,Z968⟩,⟨Z1225,Z2647,Z4035,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2753,Z4074⟩,⟨Z471,(R u36 Z1727 36),(R (R Z3315 u124 124) u127 127),(R (R Z4166 u124 124) u127 127)⟩,⟨(R u79 Z775 79),(R u36 Z2017 36),Z3749,(R u79 Z775 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u126 Z2369 126),(R Z3957 u78 78),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1514,Z2814,Z4096⟩,⟨Z500,(R (R (R Z1812 u100 100) u107 107) u115 115),Z3424,Z500⟩,⟨(R u79 Z812 79),Z2052,Z3866,(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),Z2439,(R Z3998 u107 107),(R u21 Z1131 21)⟩⟩,⟨⟨Z173,(R u91 Z1580 91),Z2906,(R (R Z4126 u107 107) u115 115)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1892 101),Z3506,(R u91 (R u79 Z550 79) 91)⟩,⟨Z903,(R (R Z2168 u105 105) u122 122),(R Z3917 u127 127),Z903⟩,⟨Z1213,(R (R Z2565 u58 58) u178 178),(R Z4020 u20 20),Z1213⟩⟩,⟨⟨Z405,(R Z1654 u92 92),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4144⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1941 101),Z3608,(R (R Z640 u5 5) u15 15)⟩,⟨Z1018,(R u101 Z2317 101),Z3936,Z1018⟩,⟨(R u57 Z1242 57),Z2652,(R Z4040 u107 107),(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
