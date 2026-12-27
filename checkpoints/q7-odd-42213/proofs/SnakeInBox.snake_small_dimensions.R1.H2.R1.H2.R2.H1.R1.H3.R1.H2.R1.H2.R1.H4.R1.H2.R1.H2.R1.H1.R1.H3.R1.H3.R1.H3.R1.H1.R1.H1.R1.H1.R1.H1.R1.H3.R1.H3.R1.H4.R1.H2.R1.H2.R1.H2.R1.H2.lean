import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2722149 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532079) (lf 15906480269) (lf 1153060608667254972)) (node (lf 9731940485) (lf 3557187603) (lf 136903762043093) (lf 3178813)) (node (lf 1252047976952643590) (lf 139101174472891) (lf 1062977070778040484) (lf 1597475)) (node (lf 417827) (lf 1613893) (lf 1067481769849749676) (lf 14227767363))) (node (node (lf 873787397950718084) (lf 12684992677) (lf 14027440332) (lf 17249018049)) (node (lf 927837190414786694) (lf 270245118056103956) (lf 1810525) (lf 3244363)) (node (lf 118209782145159) (lf 35738356244535) (lf 127008828350631) (lf 16644333688)) (node (lf 125906229469349) (lf 5839118407) (lf 1007715) (lf 14227955796))) (node (node (lf 13221666949) (lf 4058562945784431820814) (lf 1744981) (lf 3293449)) (node (lf 10134659219) (lf 104465887019174) (lf 1135028616763703500) (lf 3285391)) (node (lf 12550627475) (lf 12819292335) (lf 8121032805) (lf 100067638165556)) (node (lf 127005338443943) (lf 1035945575395639430) (lf 140754200363224) (lf 15772467302))) (node (node (lf 11208417415) (lf 4362477613) (lf 52232641372183) (lf 3178789)) (node (lf 14295408787) (lf 12550824091) (lf 753696) (lf 116557896908816)) (node (lf 12819062927) (lf 141300197728433) (lf 1958123) (lf 125356540198966)) (node (lf 128104447385737) (lf 1925339) (lf 68727732019293) (lf 128104447385737)))) (node (node (node (lf 286727) (lf 1053944579064430754) (lf 7449731143) (lf 17248936159)) (node (lf 13758505101) (lf 12550840499) (lf 136354006221012) (lf 3244351)) (node (lf 1237127) (lf 106115557138605) (lf 1892455) (lf 14228414548)) (node (lf 1466531) (lf 5704818693) (lf 7449927727) (lf 15302418532))) (node (node (lf 4630585349) (lf 15906349229) (lf 5839167571) (lf 3187075)) (node (lf 114910844559501) (lf 103366241173652) (lf 6241820749) (lf 3277149)) (node (lf 10067542152) (lf 106115691405495) (lf 1044962122311188646) (lf 12215189558)) (node (lf 125905692565637) (lf 5839052807) (lf 811059) (lf 125358687682646))) (node (node (lf 1543577607) (lf 16040468655) (lf 46734747664404) (lf 3227925)) (node (lf 12013756563) (lf 855784546461073558) (lf 1576312102422495310) (lf 3187075)) (node (lf 12684845197) (lf 1581121) (lf 136904835915945) (lf 116560312827956)) (node (lf 127005875364007) (lf 6979895304) (lf 2056315) (lf 16644923512))) (node (node (lf 1122313) (lf 97318524493969) (lf 51682885550102) (lf 3309861)) (node (lf 1745045) (lf 35738222026805) (lf 15504023779) (lf 15771762704)) (node (lf 14966513807) (lf 1153027620231151792) (lf 8389501029) (lf 136351656640566)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 68727664902236) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 7315267629) (lf 16040730831) (lf 16846282943)) (node (lf 13758734477) (lf 12550824083) (lf 6376087635) (lf 3178821)) (node (lf 14429642887) (lf 139101174472877) (lf 495453140528414790) (lf 15302156388)) (node (lf 55528894341157) (lf 97926681115943859833552900) (lf 131407143362735) (lf 1925315))) (node (node (lf 9463472261) (lf 3288719399) (lf 5839151123) (lf 3260675)) (node (lf 936845489248256136) (lf 1499191) (lf 12839492372788973043788) (lf 3318163)) (node (lf 14496743560) (lf 12953575607) (lf 7047274597) (lf 14228455508)) (node (lf 8412526040113556504708) (lf 98531217821735768159698950) (lf 2056403) (lf 136353804124246))) (node (node (lf 4764917767) (lf 12819226767) (lf 990910679573217476) (lf 3211543)) (node (lf 46732801122323) (lf 8254890043) (lf 14967038159) (lf 3342715)) (node (lf 103364428988556) (lf 35738221944865) (lf 136355080093864) (lf 12080472116)) (node (lf 8486285992611741450374) (lf 1695949) (lf 13946297033705294348346) (lf 8486285992611741450374))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 119311441649815) (lf 3309863)) (node (lf 12147925125) (lf 68723839311925) (lf 486445941139456068) (lf 1376419)) (node (lf 122058542629006) (lf 565315) (lf 8389500973) (lf 116561118134336)) (node (lf 385059) (lf 14832771277) (lf 139105067180221) (lf 385059)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 13893165199) (lf 140753462083774)) (node (lf 13892722831) (lf 33538661720085) (lf 14832853147) (lf 3211591)) (node (lf 118209782145171) (lf 16980091061) (lf 495452590436827174) (lf 1925155)) (node (lf 99517413531813) (lf 125908377182341) (lf 7382859880) (lf 16913031292))) (node (node (lf 10000375941) (lf 3154436111) (lf 14698602707) (lf 3350935)) (node (lf 3422724115) (lf 30239925518358) (lf 139103053717709) (lf 3309933)) (node (lf 1532059) (lf 1581247) (lf 860263) (lf 1376363)) (node (lf 10846928735012479320070) (lf 127008023044231) (lf 1728691) (lf 15772450916))) (node (node (lf 13355786375) (lf 1450033) (lf 990910679573102740) (lf 3326235)) (node (lf 1220755) (lf 12685107355) (lf 6376103969) (lf 98965710602256)) (node (lf 120958896734348) (lf 35738154827808) (lf 909419) (lf 105565330604086)) (node (lf 97318121824393) (lf 1695939) (lf 2056411) (lf 97318121824393))) (node (node (lf 11342520453) (lf 864788446912544912) (lf 999917878962176150) (lf 3244331)) (node (lf 1237015) (lf 11658900736126696767532) (lf 130307766132963) (lf 12215148598)) (node (lf 158333969637392) (lf 1614019) (lf 139104127590605) (lf 12885778496)) (node (lf 1417379) (lf 15906480325) (lf 1153060609606910172) (lf 1417379))))) (node (node (node (node (lf 155653) (lf 1925295) (lf 8707854109071898083468) (lf 17249034479)) (node (lf 95117487743109) (lf 3959873587) (lf 14564384981) (lf 3326269)) (node (lf 1237139) (lf 12685107381) (lf 1044961022799544484) (lf 1335363)) (node (lf 811043) (lf 5704884293) (lf 1135037413930401964) (lf 14228676692))) (node (node (lf 1089541) (lf 11611185293) (lf 14027440272) (lf 141304224751809)) (node (lf 1187857) (lf 32988905898004) (lf 6241869909) (lf 3260747)) (node (lf 14563860629) (lf 35738356211759) (lf 131407143297191) (lf 16912449571)) (node (lf 125905424130181) (lf 6912860231) (lf 1007699) (lf 15772319828))) (node (node (lf 13221798021) (lf 11879702695) (lf 51132995510293) (lf 3326217)) (node (lf 10403094675) (lf 104465887019158) (lf 1826911) (lf 3309935)) (node (lf 10403094669) (lf 12819292335) (lf 991337) (lf 105565196386356)) (node (lf 100616656707719) (lf 6979895364) (lf 17181909224) (lf 136354877866086))) (node (node (lf 13355901063) (lf 3288702993) (lf 51682885648454) (lf 3195173)) (node (lf 117110136283283) (lf 16845856923) (lf 1859683) (lf 117657408552976)) (node (lf 14966546575) (lf 106115624304816) (lf 1925347) (lf 126456051843126)) (node (lf 128104984289417) (lf 1053962173398220994) (lf 68727732019261) (lf 128104984289417)))) (node (node (node (lf 286739) (lf 1417261) (lf 7449862223) (lf 17248936127)) (node (lf 11610988677) (lf 12148170899) (lf 6376104027) (lf 3277119)) (node (lf 1499287) (lf 12953559221) (lf 61029808365639) (lf 14362001443)) (node (lf 1859747) (lf 6778560517) (lf 13503516619794991923246) (lf 15436636262))) (node (node (lf 2483200005) (lf 15906218125) (lf 6107603027) (lf 3195139)) (node (lf 792713258540826760) (lf 99517749035156) (lf 8389369941) (lf 3342685)) (node (lf 118757323341960) (lf 12953575611) (lf 1071984270166769830) (lf 12886278208)) (node (lf 125906229436549) (lf 6912794631) (lf 679987) (lf 126458199326806))) (node (node (lf 2617319431) (lf 12819226791) (lf 50583239688212) (lf 3277077)) (node (lf 14161240211) (lf 1531963) (lf 14967070935) (lf 3219847)) (node (lf 14832328845) (lf 35738356260913) (lf 136904835899561) (lf 117659824472116)) (node (lf 127005338427527) (lf 6979878920) (lf 8389615707) (lf 16912449643))) (node (node (lf 1140924423) (lf 106114751783057) (lf 119311441748167) (lf 3326245)) (node (lf 12147925125) (lf 68723839311931) (lf 1876069) (lf 136349106503696)) (node (lf 104463940632718) (lf 140750441922736) (lf 7315693645) (lf 138550679928886)) (node (lf 1044928033423917192) (lf 7315628109) (lf 68727664902204) (lf 1044928033423917192)))) (node (node (node (lf 1335429) (lf 4094009381) (lf 14027448463) (lf 140754267521246)) (node (lf 918828891648401540) (lf 6863008549520194945170) (lf 8255168603) (lf 3227973)) (node (lf 14429905047) (lf 16980123837) (lf 495453140528414758) (lf 15435874339)) (node (lf 55528894275589) (lf 125908377247941) (lf 16040714415) (lf 16643981379))) (node (node (lf 10000343173) (lf 4228259887) (lf 14430150867) (lf 3293443)) (node (lf 936845489248239752) (lf 34638307581975) (lf 139103053766869) (lf 3342687)) (node (lf 14496727176) (lf 12953575607) (lf 66527500755045) (lf 14362673238)) (node (lf 1368103) (lf 127008023109831) (lf 2056371) (lf 138552827412566))) (node (node (lf 4765048839) (lf 16040583343) (lf 990910679573217428) (lf 3227927)) (node (lf 46732801122309) (lf 4228341787) (lf 14967038159) (lf 9663963152)) (node (lf 120956615032972) (lf 35738289143856) (lf 136355080077480) (lf 15772057652)) (node (lf 8486322024707295297670) (lf 1679555) (lf 2072827) (lf 8486322024707295297670))) (node (node (lf 11342520455) (lf 106114751733905) (lf 118211661586583) (lf 3326247)) (node (lf 14295408773) (lf 68723839311917) (lf 486445941139456036) (lf 12080021539)) (node (lf 122058542596238) (lf 581699) (lf 68726792429645) (lf 117660629778496)) (node (lf 483363) (lf 15906513101) (lf 141304224653533) (lf 483363)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 16040845519) (lf 137454927200446)) (node (lf 11745222791) (lf 32988906012708) (lf 14967070931) (lf 3342663)) (node (lf 12282159239) (lf 16980091053) (lf 131407277777095) (lf 1335403)) (node (lf 95119098552453) (lf 954875284410613892) (lf 60480388137008) (lf 117661971955796))) (node (node (lf 11074117765) (lf 7449468967) (lf 14430134419) (lf 3178761)) (node (lf 5570207763) (lf 34088551759894) (lf 14832804045) (lf 3342701)) (node (lf 1794203) (lf 12819325111) (lf 8121032807) (lf 1925288)) (node (lf 10847144907794593103878) (lf 1035945575865442498) (lf 137454121795762) (lf 136354743648356))) (node (node (lf 10134610055) (lf 4362477615) (lf 1761367) (lf 3211553)) (node (lf 12147925139) (lf 16845873339) (lf 770140) (lf 100065222246416)) (node (lf 10403111055) (lf 106115691421873) (lf 876643) (lf 13087719478)) (node (lf 128104984289447) (lf 1794255) (lf 2056379) (lf 128104984289447))) (node (node (lf 11342585993) (lf 1466419) (lf 972895731106496662) (lf 3260715)) (node (lf 47832446984211) (lf 11658900734477227950124) (lf 130307766132901) (lf 12885426211)) (node (lf 1335331) (lf 1630403) (lf 139104127590573) (lf 15772155968)) (node (lf 1532077) (lf 13758931085) (lf 1153060609606910140) (lf 1532077))))) (node (node (node (node (lf 286725) (lf 1532067) (lf 1695823) (lf 17249034463)) (node (lf 112709673787525) (lf 3691405331) (lf 16711885015) (lf 3162431)) (node (lf 12282159251) (lf 139100906021045) (lf 1062975421309026468) (lf 1597603)) (node (lf 1351843) (lf 6778626117) (lf 1957999) (lf 14362001475))) (node (node (lf 1409359877) (lf 15906218149) (lf 14027423888) (lf 141304157634752)) (node (lf 26940249612297) (lf 99517816152213) (lf 8389369947) (lf 3293515)) (node (lf 14563860617) (lf 1432179870104240174) (lf 1071984270166999238) (lf 16912769148)) (node (lf 99517413499013) (lf 5302181895) (lf 1007667) (lf 136353669906516))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 50583239802948) (lf 3178765)) (node (lf 14161191059) (lf 100617260679318) (lf 6376087639) (lf 3342703)) (node (lf 12684845205) (lf 1564855) (lf 136904835916005) (lf 12080144436)) (node (lf 127005875314855) (lf 4698177544) (lf 17181909208) (lf 138553901154406))) (node (node (lf 13356032135) (lf 4362477585) (lf 51682885648406) (lf 3227941)) (node (lf 1220741) (lf 9224227824150620029082) (lf 6913040483) (lf 125353990062096)) (node (lf 14966841499) (lf 1153027620231151792) (lf 2056427) (lf 12214689846)) (node (lf 792726454291169416) (lf 1679437) (lf 68727731888189) (lf 792726454291169416)))) (node (node (node (lf 9518817198302440767492) (lf 3288703013) (lf 14027448519) (lf 17248805055)) (node (lf 13758472325) (lf 12550856883) (lf 6241869907) (lf 3326271)) (node (lf 1761431) (lf 139101174472885) (lf 56631493189671) (lf 14362632278)) (node (lf 1351717) (lf 55531042086981) (lf 16040911055) (lf 1925187))) (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 5704933395) (lf 3227907)) (node (lf 936828446616682632) (lf 846776247694688404) (lf 8389369933) (lf 3211615)) (node (lf 14496743572) (lf 12953575611) (lf 1071983720075411622) (lf 1376323)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 67076786634802) (lf 14362173526))) (node (node (lf 4764803079) (lf 11745419407) (lf 117112149942421) (lf 3293461)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 14967070935) (lf 3277179)) (node (lf 14832607387) (lf 35738356260897) (lf 136355080093924) (lf 125356405981236)) (node (lf 127005875298439) (lf 647245) (lf 8389615675) (lf 16913358972))) (node (node (lf 1188959098322862084) (lf 106114751766697) (lf 119311441748119) (lf 3211559)) (node (lf 14295408773) (lf 68723570860085) (lf 59930162520101) (lf 138548129792016)) (node (lf 122056126677134) (lf 140750441906352) (lf 7315693613) (lf 12885450816)) (node (lf 1044931881915957384) (lf 486439342458830860) (lf 68727664771132) (lf 1044931881915957384)))) (node (node (node (lf 1597573) (lf 7315234853) (lf 14966972615) (lf 140754267521214)) (node (lf 9731956871) (lf 1482805) (lf 14967087323) (lf 3260741)) (node (lf 12282159251) (lf 12685058221) (lf 468430992672604198) (lf 15436374118)) (node (lf 10773132750418740527108) (lf 117111747289221) (lf 1076488969238724782) (lf 16644595832))) (node (node (lf 11074084997) (lf 7449485359) (lf 14698586323) (lf 3318163)) (node (lf 1204243) (lf 34088551858214) (lf 14832853205) (lf 3195235)) (node (lf 155037179789339) (lf 12953575599) (lf 7047274597) (lf 15302197348)) (node (lf 56628540203047) (lf 118211393151111) (lf 1859795) (lf 126459138850916))) (node (node (lf 10134560903) (lf 16040452239) (lf 972894631594852500) (lf 3277079)) (node (lf 1243022085866012676) (lf 8254906427) (lf 1827031) (lf 10939924496)) (node (lf 120958896783508) (lf 35738289143840) (lf 1925227) (lf 136351522422836)) (node (lf 97318121824421) (lf 1794253) (lf 16980599003) (lf 97318121824421))) (node (node (lf 9731907717) (lf 864788446912544936) (lf 122609976533143) (lf 3162411)) (node (lf 14295670933) (lf 68723570810925) (lf 468429893160960036) (lf 12080930868)) (node (lf 999903581216882830) (lf 680003) (lf 68726792429613) (lf 125357211287616)) (node (lf 10994736881380318609442) (lf 14027432077) (lf 141304224653501) (lf 10994736881380318609442)))) (node (node (node (lf 1335443) (lf 11879686285) (lf 16040714383) (lf 17249050873)) (node (lf 13892706439) (lf 32988906012692) (lf 14698569883) (lf 3162443)) (node (lf 14429642887) (lf 9298023808194401697964) (lf 131407277777063) (lf 1925283)) (node (lf 125905692598437) (lf 1026932878448541828) (lf 7382827056) (lf 125358553464916))) (node (node (lf 13221601413) (lf 4228243471) (lf 14698569875) (lf 3211529)) (node (lf 5570224147) (lf 279253416822489110) (lf 16980353237) (lf 3211631)) (node (lf 12550627475) (lf 12819325111) (lf 8121032805) (lf 16644374648)) (node (lf 100617059377319) (lf 963883583311200390) (lf 2039929) (lf 138553766936676))) (node (node (lf 11208351879) (lf 3288719377) (lf 52232641470535) (lf 3244321)) (node (lf 14295408787) (lf 12819325083) (lf 6308986912) (lf 105562780467216)) (node (lf 12819062935) (lf 141300197744829) (lf 1007723) (lf 116560447045686)) (node (lf 128104447402121) (lf 1925327) (lf 16846119099) (lf 128104447402121))) (node (node (lf 756683911430455428) (lf 3691421747) (lf 999917878962077846) (lf 3309867)) (node (lf 47832446984199) (lf 106115557187765) (lf 130307497435301) (lf 12886237248)) (node (lf 303139) (lf 1728707) (lf 130307497500845) (lf 136352327729216)) (node (lf 1925293) (lf 15906611405) (lf 1153060609606779068) (lf 1925293))))) (node (node (node (node (lf 155655) (lf 1925307) (lf 6375989319) (lf 17249034431)) (node (lf 11611021453) (lf 12282405043) (lf 16711885013) (lf 3211583)) (node (lf 14429642899) (lf 16980091067) (lf 1062977070777794724) (lf 14227767331)) (node (lf 1368227) (lf 6778691653) (lf 7449927759) (lf 14362894422))) (node (node (lf 2483101701) (lf 12684992653) (lf 1728595) (lf 3162371)) (node (lf 114908697059465) (lf 103366241173668) (lf 68725718605909) (lf 3342667)) (node (lf 14563844233) (lf 1432179320012849198) (lf 1071984270166999206) (lf 12080971828)) (node (lf 125906229502117) (lf 6912925767) (lf 811091) (lf 138552693194836))) (node (node (lf 1105927) (lf 11879702671) (lf 50583239802900) (lf 3178773)) (node (lf 14161207443) (lf 104465886920854) (lf 6376054863) (lf 3252619)) (node (lf 14832328853) (lf 1564847) (lf 128108608659625) (lf 13087703092)) (node (lf 127004935774343) (lf 57179302821896) (lf 16712007896) (lf 16643981419))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 47834259308566) (lf 3260709)) (node (lf 1482901) (lf 1548349) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 12819030159) (lf 140750441922748) (lf 1941613) (lf 15772074038)) (node (lf 1044931881915957412) (lf 6241755205) (lf 68726792364093) (lf 1044931881915957412)))) (node (node (node (lf 1106053) (lf 4094042157) (lf 14966989007) (lf 16846282975)) (node (lf 112711552835717) (lf 12282388627) (lf 8255152219) (lf 3350935)) (node (lf 12282159239) (lf 12953559213) (lf 61029808136231) (lf 15301640227)) (node (lf 29140078338053) (lf 55531042021381) (lf 16040911023) (lf 1597547))) (node (node (lf 4630814725) (lf 1433647) (lf 6107619411) (lf 3252619)) (node (lf 936845489248256140) (lf 103366241058964) (lf 68725718556749) (lf 3293535)) (node (lf 118757323341960) (lf 106115691372719) (lf 1908841) (lf 1597608)) (node (lf 8412490009117514285188) (lf 56630687883271) (lf 2056419) (lf 15772336214))) (node (node (lf 2617434119) (lf 16040452263) (lf 121510599237829) (lf 3326229)) (node (lf 1220629) (lf 4094124083) (lf 1827035) (lf 3309947)) (node (lf 14832607373) (lf 35738356162593) (lf 128108541542568) (lf 126455917625396)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 8255135803) (lf 138555109113976))) (node (node (lf 9731907719) (lf 97318390276241) (lf 122610110881991) (lf 3227943)) (node (lf 14295670933) (lf 35738221977645) (lf 59930162274341) (lf 1376291)) (node (lf 122058542629014) (lf 1597507) (lf 8389501005) (lf 13087801408)) (node (lf 1044931881915941000) (lf 14027432133) (lf 68726725247036) (lf 1044931881915941000)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 16040714439) (lf 140754267390142)) (node (lf 11745239183) (lf 29140480991253) (lf 14832853203) (lf 3293509)) (node (lf 14429642899) (lf 139100905971885) (lf 495453140528185382) (lf 876579)) (node (lf 10773348923200854310916) (lf 125907840311429) (lf 7315726385) (lf 16912449603))) (node (node (lf 13221568645) (lf 4228243495) (lf 14295916691) (lf 3326211)) (node (lf 1543675923) (lf 34088551858198) (lf 16980353243) (lf 3309923)) (node (lf 1269907) (lf 12953575599) (lf 8121032807) (lf 15436415078)) (node (lf 56628540137479) (lf 127007486173319) (lf 1859763) (lf 15301697636))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 990909030104334484) (lf 3293463)) (node (lf 1243039678052057092) (lf 12819341499) (lf 1827023) (lf 11275468816)) (node (lf 120958896783500) (lf 35738289045536) (lf 893035) (lf 138550545711156)) (node (lf 128104447402149) (lf 1925325) (lf 16980598971) (lf 128104447402149))) (node (node (lf 92918464454789) (lf 797232803100295312) (lf 999917878962176198) (lf 3195179)) (node (lf 117110136283269) (lf 11658630518499585720364) (lf 486445941139210276) (lf 12214255651)) (node (lf 4362346513) (lf 811075) (lf 110016824868412175078228012) (lf 126456722931776)) (node (lf 1433773) (lf 14832738501) (lf 141304224522429) (lf 1433773)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 8781650092566125265038) (lf 17249050817)) (node (lf 13892968591) (lf 29140413874196) (lf 9224371956933029675162) (lf 3195211)) (node (lf 14429905047) (lf 1564735) (lf 128108608413863) (lf 16643981347)) (node (lf 99517145063557) (lf 1630279) (lf 7248609328) (lf 126458065109076))) (node (node (lf 11074183301) (lf 7449600047) (lf 8043744303020015894674) (lf 3227913)) (node (lf 3025491222364862709779) (lf 105015642742935) (lf 16980353229) (lf 3244399)) (node (lf 14698111123) (lf 1564859) (lf 860261) (lf 16912810108)) (node (lf 96218610196615) (lf 1035941177349128326) (lf 141303956185305) (lf 15435915366))) (node (node (lf 13355835527) (lf 35737416605713) (lf 47834326425623) (lf 3326241)) (node (lf 12147925139) (lf 16845889723) (lf 770080) (lf 13087408144)) (node (lf 14966546583) (lf 141300197744817) (lf 1941739) (lf 117659958689846)) (node (lf 97318121808009) (lf 1794243) (lf 2072701) (lf 97318121808009))) (node (node (lf 1206988890464952324) (lf 3959857203) (lf 999917328870719638) (lf 3326251)) (node (lf 1252030384766599174) (lf 12953559227) (lf 1062977070778040516) (lf 548899)) (node (lf 319523) (lf 1859779) (lf 139104127393965) (lf 138551351017536)) (node (lf 1433763) (lf 14832738445) (lf 1139548160517701820) (lf 1433763))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a2e8c55d0ba1 0x131c23147d1874e 0x1d8a3eac3ad0fa7 0x12f42ff47d78a6e) (w 0xaba3edc2e70fb3 0x1f7607881a5062a 0xaba3efc2870585 0x11923f0c0f1033e)) (q (w 0x88c0a847e38852 0x168c22247e58442 0x14fc27b47e78bd2 0x8223f4c569070e) (w 0x24a196c32d066e 0xc2c15447eb87f6 0x1fbe26884768fdb 0x189c3148661032d))) (q (q (w 0x7641b147f1801a 0x1fd612a80a08fe7 0xada3fbc5b70a4d 0x16ac23247f98b4a) (w 0x1ff613e82b68ff7 0x111a3ffc5d30bf1 0x43423c48018852 0x36c07580209007)) (q (w 0x40c0848020900b 0x202630e87fe900f 0x17f2405c4e50a21 0x114a406c5d30c3e) (w 0x18743bf480f81de 0x1b2c34f48118c42 0x205619c816a9027 0x118a186c30d1019)))) (q (q (q (w 0x18742e048178852 0x206629b859c8b83 0x20443e7861f0ef9 0x20761a282c69037) (w 0x169c27a481f838a 0x208e1a282c29043 0x1cac3be854b0ee9 0x209e2148448904b)) (q (w 0x822414c5d30bf5 0x6140cc81a10f72 0x20b60e380669057 0x82207fc65101fd) (w 0x1944080482f8332 0x20ce13682089063 0xad241ac27d053d 0x17fa11cc23d0472))) (q (q (w 0x195a11ec4a10ace 0x6cc15a46358c6a 0x19f435886a48caf 0xb1241bc1f5079e) (w 0xa2c15448398386 0x20f60cc82ae9077 0x17f241fc33906d5 0x19fa420c4a105ce)) (q (w 0x114a33fc1f50c72 0x70c16348438866 0xb0a423c331108b 0x16a427a4849851e) (w 0x213618c85fc9097 0x200a427c5d70411 0x1b1c329480389aa 0x3a43a446538d12))))) (q (q (q (q (w 0x12f4229468981ce 0x214e14382a890a3 0x8242ac2190411 0x3323cac7210f2a) (w 0x21661478857826e 0xc64154485b81c2 0x217e19e820890bb 0x7aa430c3310585)) (q (w 0xb12431c185030e 0x16ac22448658b72 0x19f633e81f490cf 0x10f621e813f093d) (w 0x4343868787100d 0x1e0c384880690d3 0x62416286f890d7 0xa1c42e486d830e))) (q (q (w 0x21be189836c90bb 0x82438c5690bdd 0x4ca439c0e501b2 0x714398487581ca) (w 0x21e61fc858290ef 0x1af243dc31f0c35 0xf0a43ec3cf1026 0x147c2e3487f8702)) (q (w 0x220e2e986129103 0x19e4442c6c70c59 0x8942c14887801a 0x7ba444c4ff0a06) (w 0x222e2c1821f044a 0x115a446c3170411 0xaac15785b90bee 0x22462508456911f)))) (q (q (q (w 0x1a82446c3051119 0x22161e7800d110a 0x186a449c4ad09b5 0xc7c15a48958b66) (w 0x226617885ea912f 0xae2417c82f0555 0xe64444489b8366 0x227e13e829a913b)) (q (w 0x13ca450c6c70d41 0xa1c15548a38b42 0x229e1c38444914b 0x22a609d84b7093d) (w 0x140224fc13b093d 0x16a415a48ab8af2 0x22be13e82b4915b 0x22c6183831b0411))) (q (q (w 0x33231bc6390c6d 0x87c43c46398516 0x68428081ef0a06 0x11142d384f090f3) (w 0x22d61c383c29167 0xaa419d82210411 0xcee14387df0556 0x13fa45bc28d0b75)) (q (w 0x37c41d48b98702 0x22ee3f080211077 0x16ea45ec28d0411 0x147c2e148bf8baa) (w 0x230e0c6829e9183 0x184a462c32906cd 0xe1c3ba48c789aa 0x232e1bd83bc9193)))))) (q (q (q (q (q (w 0x1852466c5690ec1 0x21dc3ae48cf868a 0x234620a83bc90ef 0xcb2469c5db0411) (w 0x23561b6836b061e 0x17a246bc3870895 0x18b400648d98ad2 0x4e40b7462d8c5e)) (q (w 0x236e1c3874c8c5f 0x17a246ec3870ec1 0x9641ab48df87d2 0x72445e82c291c3) (w 0xa1c15348e3830e 0x1f84145802091cb 0x70410448e78552 0x17a42b4873491d3))) (q (q (w 0x221e44381f491d7 0x112a476c1a711c9 0x19e40fa48ef8702 0x23c625584e08cf3) (w 0xf3a479c5a109e1 0xbf410446a18d42 0x23de29f88b491eb 0x23e618a83030411)) (q (w 0xb6c41748fb8ef6 0x17b2417c5650b66 0x23fe22288fd8b46 0x186a480c5c90bd9) (w 0x92c30d49038986 0x127a482c1cf0b66 0x23da483c5d9099e 0x15f42804909873e)))) (q (q (q (w 0x243613d82b49217 0xaa2487c26506ad 0x32414949118442 0x244e0b180aa8193) (w 0xb9248ac08102b1 0x15ec28049178272 0x246e1c084489233 0x3248ec4a90889)) (q (w 0x5ba313c6290c4e 0xcc41b14629826e 0x24861738362923f 0x1594469492384b2) (w 0x249625584dc91a7 0x168c27f83810889 0x17bc2f687a90ace 0x714395492790e2))) (q (q (w 0x24ae2e986149253 0x2302496c27d0571 0x188c395492f8c3a 0x24ce2d582b89263) (w 0xe64281493588ce 0x24e62d58466926f 0x61c0e088f91175 0x24ee0e087309177)) (q (w 0x171a49ec3450c35 0x194465493f8902 0x250e09b81549283 0x2ba4a2c4190779) (w 0x16942f64947810e 0x24bc39f4949853a 0x38442b494b838a 0x216e21b885a929b))))) (q (q (q (q (w 0x1d624a7c33f0c35 0x121c2e349299252 0x2c4044842092a3 0x18743ab49538156) (w 0xdec45d873e92ab 0xf744aa861d00ca 0xdec2e38485077a 0x147c2e1851f00ca)) (q (w 0x255624285c69177 0x1d405649578a3e 0x256e21f85ba92b3 0x5aa4aec13b02a9) (w 0x181c4ad495f826e 0x5cc09c80c9026e 0x106423380f902da 0xef421483db082a))) (q (q (w 0x61c44084870f4e 0xa54032837b073e 0x1ecc45d894b0a42 0x147c2e1892f12ae) (w 0x2206067812c8c0f 0x111a45dc0690791 0x12ac2f6492f819e 0x256e46484449297)) (q (w 0x16ea4b0c43308f1 0x2342171c2e305c2 0x17aa4b1c37b08ea 0x4a24b2c57105ea) (w 0x204c356496780d2 0x2562356c4c9079e 0xbc449348138102 0xc72493c4ab0ee6)))) (q (q (q (w 0x54c10d896985b2 0x73c19e861a92d7 0xcf60c382010bb6 0x824a7c5db129d) (w 0x4a409b896d80f2 0x73c23380f902da 0x21cc1cf824b068a 0x21ce0c3837b00ca)) (q (w 0x5cc4b7c0f908cd 0xef420a841910e6 0x10a4032837b073e 0x282439c621124e) (w 0x4dc0b64927849a 0x204c010880712e3 0x201e20a840d0832 0x181c28f852110e5))) (q (q (w 0x201e1bd880690e7 0x2516032837b1289 0xc7c0b980f91269 0x25141cf81b3115e) (w 0x147c4a88876926b 0x1e6a43bc873126a 0x21cc28f887712a2 0x2554032837b11a2)) (q (w 0x5dc27048738a3e 0xef2468c4ab10ef 0x1941bd8187100e 0x201c46886d8900f) (w 0x147c30389510e92 0x1d0a403c87312ae 0x201e43988070c42 0x25b2439c30911e9))))))) (q (q (q (q (q (q (w 0x23d615581ef0516 0x23e2482c9050551 0xef41ee81871276 0x25444ab806506f6) (w 0x241249ac51f100e 0x61c47382a9050e 0x24162b385ee91cf 0x254421f89010b75)) (q (w 0x22240d7493b8956 0xaac49d80110736 0x7dc12581c1112a 0xb9c1ed89510a42) (w 0xf4420a88e7126a 0x20144ab83bd07ba 0x148c2ef8807030e 0x181c1bd80650a3e))) (q (q (w 0x2256063843e8c0f 0xb6c16b85bb11c6 0xa1c45282210412 0x1486290837b030e) (w 0x824110821b11e9 0x73c417861b05ae 0x105447386070a42 0x20141de83dd07b6)) (q (w 0x61c4ab8951100e 0x148c28f806506f6 0xbfc1878208877b 0xef61de88c08a43) (w 0x140c303c3f90a01 0x201e2148466900b 0x16ea417c43308a9 0xf842b18791112a)))) (q (q (q (w 0x169c28848958aca 0x5c2473c4671183 0x25c05848f5813e 0x24ee2748528926b) (w 0x21c0ac49458a8a 0x25b62c7820892af 0x144a4b9c3810a09 0x6bc153497589ca)) (q (w 0xb124bbc1fb0512 0xaba4bcc06300ca 0x169c28a497b831a 0x25fe274852692fb) (w 0x3ac09980350555 0xdb419785209303 0x161428b498386d6 0x10a446d8448930b))) (q (q (w 0x2626089886c930f 0xb124c5c5690bd5 0x4b24c6c47b0a3e 0x171a4c7c1310066) (w 0x39c15749918a8a 0x26564be84669327 0xb024cbc3a708d1 0xd415749998666)) (q (w 0x4e40aa499b8066 0x267e1d38466933b 0x115242ac24510a9 0x16bc30a49a181de) (w 0x16dc15349a38a5a 0x269e1c083ca934b 0x26824d4c5b70555 0x18dc00649ab8866))))) (q (q (q (q (w 0x26b610f85048c6f 0x26be173831f06cd 0x145a4d8c1cd0589 0x25c0b949b3874e) (w 0x217e1a1885e936b 0xb024dbc1ab0555 0x92c16249b9849e 0xaaa4ddc2870fbe)) (q (w 0xb9c4bd49119222 0x26f62c2861a92f7 0x9340b949bf863e 0xb1a4e0c341058e) (w 0x217c3ef49c38486 0x271e2728514938b 0x86413a49c9874e 0xcee4dd833a9397))) (q (q (w 0x273602b805d0155 0x2622403c3a7100d 0x92446949898562 0xc441808208939f) (w 0x2744124892a93a3 0xcbc4e1836a93a7 0x275601b84549387 0x14024ebc331058d)) (q (w 0xc7c30b49d9843e 0x276e2d285c9056e 0x22861e788a10d25 0xa1c4eec10b1045) (w 0x27862d7850493bf 0x234c104833f0c2d 0x27961c387bc93c7 0x6be01d8223035d)))) (q (q (q (w 0x1faa111c41d0fe9 0x17449347eb807a 0x6be0c281ae8feb 0x1652149c1890525) (w 0xdec1dd45958ac2 0xefe1bd83be8777 0xe6a21fc37d087d 0xde41ce439b86f2)) (q (w 0x73e0c381ce873b 0x7420e9c18703a5 0xdec1e041d1830e 0x16062af85808783) (w 0x6b22c1c55f0b05 0x6140d841ad830a 0x32617080c88363 0x2152170c4831355))) (q (q (w 0x39c3f64855830a 0x15de2ab85768fdb 0x6ea0dcc17f0371 0xdc41c841bb82fe) (w 0xec61b983b08723 0x162a0cac17d0329 0x156c273458b8ab2 0x65e0be819689cf)) (q (w 0x23ea423c11b108d 0x14d44e448fb8dfa 0x222e2af888a924f 0x274a4bbc20512ed) (w 0x5f43f849ab86c2 0x18ce319800c8fe3 0x32315c62b0019 0x19d40fa400d8c62)))))) (q (q (q (q (q (w 0x19d633b81f48c63 0xf3a0fac67b03e9 0x1a7c1e746778d3a 0x1a7635183ce8cf7) (w 0xf3a34fc6a5079d 0x1ad427343cf8d4e 0x139e35b84e68d47 0x1742352c6cd0ba1)) (q (w 0x1b3c2e846a78da2 0x1a1636486848ba3 0x19da318c6c90c61 0x1b2c33146778d92) (w 0x18ae365862a8cc7 0x19ea33ac6cb0ce9 0x1b2c351467b8d96 0x18fe363863e8d47))) (q (q (w 0x1992324c6c70c91 0x1b1c33746658d8e 0x1a4e36386928cdf 0x1a52333c6c10ccd) (w 0x1b0400646958d82 0x7d636081f4801b 0x190234ec6c10d39 0x1ac432646418d62)) (q (w 0x1a5e35886968c9b 0x18ca357c6b10d5d 0x1ac434f46338d62 0x1a36347868c8d3f) (w 0x1962335c68f0cd5 0x1a3c33946598d1e 0x190e34786428ce7 0x1a0a327c68f0c9d)))) (q (q (q (w 0x1a3c32f46838d1e 0x1a3e3c880208cbf 0x821ecc3d90041 0xde4010437d86fa) (w 0x1ac6380802086f3 0x8235ac78f0041 0xdec010436f86de 0xdfe1bf802086f7)) (q (w 0x821e9c3d30041 0x1cbc01043df87be 0x1b063c480208d6f 0x82363c7830041) (w 0x1e6401046c98ede 0x1b363c380208d97 0x82367c75b0041 0x1d1c01046d18f16))) (q (q (w 0x8636f80208e03 0xf8a00fc01f07c5 0x541f146df8e0a 0x6e00d83e2802b) (w 0x1a3a1f1c71d0dbd 0x624064468f8e3a 0x1ac60bd86b08193 0xdba35ac71b0d69)) (q (w 0x62c1bf436f8e06 0x139e0c184e686ff 0x1ada351c1830d45 0x1c4436046b78de2) (w 0x1b1e38486c68d83 0x1b2a364c6fd0d91 0x1c3436646cb8e4a 0x1b3e37c86ce8d9b))))) (q (q (q (q (w 0x1c02368c7150da1 0x1b5401046df8dea 0x1b5647182c68043 0x21e21adc35b1355) (w 0x159c28247018a96 0x9fc44347058bde 0x7c3ca472f8502 0x1d1e3e480150036)) (q (w 0x17f23adc1c50a51 0x9e23b7c5810452 0x8640d84783848a 0x1e2613e829c8f0f) (w 0x1e2e0d0828b0555 0x1ada3c7c85f0585 0x167a3c8c0dd01da 0x21e613287998ad2))) (q (q (w 0x18b2471c3a70e9d 0x119423484310752 0x27260cf82aa9357 0x14f43a649d3850e) (w 0x27a629e876093cf 0x1ef24f5c5410f39 0x1dbc2fc49ed8a7a 0x203c21b83788edf)) (q (w 0x41435b480f88b2 0x150c2cf49ef821e 0x186410d89ce93e3 0xce41b583670c2e) (w 0xdaa4f9c4d5139f 0xd6e4e8835b066e 0xd9a4fac38108ad 0x944055435b86b6)))) (q (q (q (w 0xfc15349f7848a 0x25de4bb828913f3 0x6be15781af02b1 0x27ee27985a10bd1) (w 0x2216216842b1109 0x169c157818d09e9 0x27f62258445019e 0x213a4ffc8670539)) (q (w 0x213e30085fd043e 0x185a500c4810b89 0x25dc1544a038ba6 0x9ac10449778512) (w 0x15ac2cc427184e2 0x138411e859e940b 0x281e1448916847b 0x166a504c4c30c25))) (q (q (w 0x22a2505c5570ab2 0x22a62ea84cd0872 0xa2c21d81170199 0x15da506c0df026e) (w 0xada35cc69f0d72 0x33c2244a0f850a 0x284e25184449423 0xada50ac4d51405)) (q (w 0x2540b94a178b56 0x286e19c8a029433 0x17f250ec61f09aa 0x7c3644a1f87fa) (w 0x280a510c0150036 0x159c2cc4a238c3e 0x289e04380aa944b 0x15642cc4a29812a)))))))) (q (q (q (q (q (q (q (w 0x13cc3874a2b8aae 0x286a516c17d0306 0x15a42784a1b8c3e 0xbde34082f6945f) (w 0x27ea340c2d10c62 0xbda518c5690956 0x7d43454a338cee 0x1a0251ac2cd064a)) (q (w 0x1a062f785e90aba 0x115c1fd803d0739 0x28e607a8159146f 0x16b251dc55d0bd1) (w 0x134c23e4a3d8506 0x29062e685ec947f 0x1112521c3390c35 0x280a522c37506e2))) (q (q (w 0x93c4464a47868a 0xaea524c1870ac2 0x28ea525c2330462 0x83c2f74a3b8aae) (w 0x293e1c688b2949b 0x17a2528c2eb1481 0x14428a4a5391e6 0x8d4118897494ab)) (q (w 0x112c1c6888494af 0x144252cca45088e 0x295252dc4070816 0x135430b4a55809e) (w 0x297e2e9834514bb 0x13da530c4e509e1 0x13c2531c3e707d6 0x139452a4a6587d6)))) (q (q (q (w 0x29a6219845694cf 0x17aa535c5670bf1 0x16b2536c575041e 0x17aa276c5e109da) (w 0x10c1bc45e191e6 0x15d44518a6c91e7 0x7c00d86c094db 0x8445264a6f802a)) (q (w 0x29c63128616949b 0x23ca539c0f508ad 0x1dec51048f3830a 0x29d62e4861a9443) (w 0x29de2ab855b09e1 0x29e630d82bf08fd 0x7c00a801b0d99 0x12dc3a34a7b8f5e))) (q (q (w 0x175c2ff4a7d897e 0x11541fb839c94ff 0x440718a8188a6 0x2a1621d847e9507) (w 0x1322543c0150739 0x10ac5094a898916 0x10cc24084529427 0x2a3608f88229517)) (q (w 0x22ca547c61d1051 0x2a3c2fe85670942 0x105c30d4a918ba6 0x2a5620684209527) (w 0xa9a54bc4a909c1 0xaaa54cc189030a 0x12ac3b54a9b8b66 0x27f417388fe953b))))) (q (q (q (q (w 0x12ac2b488b2953f 0x2a8e18582ae9543 0x14a4292824f039d 0x2a9e26184de954b) (w 0x16524fcc9f90551 0x287c5474aa984a6 0x2ab621d837c9557 0x1ab2557c08902b1)) (q (w 0x2540554ab1894a 0xf0c20384de9567 0x2ade07a82ac956b 0x13c255cca5706ad) (w 0x186a55dc3850ae6 0xfe41ce4abd89aa 0xdcc1b883c2957f 0x2b0e52d84de9583))) (q (q (w 0x7a2562c3a30785 0x6d415a4ac780d2 0xe7c1e14ac98646 0x2a7e1c38a9e9597) (w 0xb0212fc25f06b1 0x172c2f64acd837a 0x2b462658476959f 0x149a569c2150329)) (q (w 0x258a1dec525077a 0x12142e2496380c6 0x2b5e07382a895ab 0x1ada56cc5950c29) (w 0x16ea56dc1030212 0xccc1ad4add887e 0x2b7e02b81d086b7 0x1ada570c387078d)))) (q (q (q (w 0x18842e24ae3806e 0x2b9e089847895cb 0xd6a574c53d0e69 0x148c0e8435b8c3e) (w 0x24aa575c065049e 0x1d40994aed8c3e 0x2bc631185c495df 0xefa579c4c309b5)) (q (w 0x10ec23d8479082a 0x2bde03a86b695eb 0x4c257cc1030212 0x144257dc06f0212) (w 0x1cda57ec5870746 0x1540994aff8a76 0x258c4d14b01825a 0x2c16086812c9607))) (q (q (w 0x186a583c9a90a05 0x1f42584c5b30446 0x16144a7497d92fa 0x2c3606789669617) (w 0x2c3e06c80e50d6d 0x1f4254fc541153d 0x1d40944b118852 0x13a427f4b1381ca)) (q (w 0x90c0554b158a8a 0x26e258bc1cf012e 0x37c35b49b984a6 0x2c6e0e689449633) (w 0x2c7618984bd1019 0xef258fc2590b35 0x170a590c54509d2 0xe1c27a4b238a8a)))))) (q (q (q (q (q (w 0x2c9e1388362964b 0x1672594c3870891 0x14c42794b2b84ca 0x3c458c4b2d89ca) (w 0x57e0af81529633 0xd62597c4ad09c1 0x111a598c2f3149a 0xad2599c48b0922)) (q (w 0x16ea59ac17f0302 0x1042294b3789d2 0x1e443a4b3988a2 0x2cee2558a4490eb) (w 0xabc154828b11e5 0x18743cb4b3d88ae 0x9540b94b3b9676 0x150c1e14b3f8c32))) (q (q (w 0xaba5a0c37106e6 0xb4451e4b438342 0x10cc2418802947b 0x2d1e1cc8456968b) (w 0x15ec2e983110bf5 0x2d2e33281969693 0x2d3623c841508f5 0x2a2a5a7c48108f1)) (q (w 0x1ec09444b98972 0x2d4e30e8a0296a3 0x2d5622983f708a9 0xd525abc4d1169d) (w 0x16142884b5985e2 0x11dc031847896b7 0x2d7e1da847c96bb 0x2d86219848116b9)))) (q (q (q (w 0x22ac5b1c39b0a05 0x2d9e030847a96cb 0xdce1ba837308c5 0x185a5b4c10902e5) (w 0xa72554c6131552 0x2d043c94b6b819e 0x2db607488509683 0xd8a5b7c4330906)) (q (w 0x4240944b71865a 0x2dd60d082aa96e7 0x114a5bbc43706f9 0x4445af4b79886e) (w 0x2dee115858296bf 0x18625bec4e90a05 0x160a5bfc40f0822 0x10e45ae4b818452))) (q (q (w 0x2e162a485c69707 0x170c560c52f1581 0x2e26178829a970f 0x1e0259dcb3b170d) (w 0x2d045608b3b12a2 0x2cee0c685069583 0xae25a0c4ab0889 0x10e423c4b8781f2)) (q (w 0x17fc2b3859e9717 0x2e3e0bb8358971b 0x17125c8c1b30a29 0x121c2e24b938c3a) (w 0x13c42508a6a8b8b 0x2e560e282c494d7 0xd4a5cbc0ef0555 0x36c1554b9984b2))))) (q (q (q (q (w 0x4fc0664b9b8342 0x2e7629d8510827f 0x1b1a5cfc7fb0571 0x1e8c00d8015003e) (w 0x281e19f8a069743 0x11f423c83b91559 0xee404a882c9747 0x36407286c6905b)) (q (w 0xc8405b8886974b 0x221e15a8ac90572 0xa9e0d08289054d 0xf3a419c2671065) (w 0x6b25d3c3eb0916 0x8ec0dc4ba98086 0x1d6a5d5c5110a2a 0xf9c1e14bad89d2))) (q (q (w 0x2ec62b785e9175f 0x29fa57ec53915f9 0x18da53fc2091162 0x29725d9c0d101a6) (w 0x29762e983470c3a 0x18e247fc4ab11fd 0x24aa5dac43701c6 0xb5c1044bb790be)) (q (w 0x17f42fc82291773 0xac31b8ba69777 0xa6c2f6829d0bd6 0x2efe08582c6977b) (w 0xc601d803103c9 0xee01f803303c9 0x2b42397c72f0539 0x4240954ad18872)))) (q (q (q (w 0x2f0e06e84549783 0x14125e2c4890259 0x151c5d64bc78afa 0x2d2e5a58678975b) (w 0x17ba5e4c4930d4d 0x10742ca4bcb842a 0x2f2c14d4bcd84aa 0x80418e4bcb85ea)) (q (w 0x14c2334bcf83ee 0x2e225e8c0fd0572 0x2ab25e9c17d0302 0x4344018afb131e) (w 0x1a7c2e84aad890a 0x2f5e21485ac97ab 0x1bba5eccbd30de5 0x1e2c3584bdb8a96))) (q (q (w 0x1bbc5eec07300f2 0x1fa43878bd30de6 0x5f444084870e0e 0x1c8c06786210df6) (w 0x2f7e06781290c3a 0x2f860c0817f0571 0x2f8e07c810b0dee 0xe7c2344bdf97be)) (q (w 0x1524493871297cb 0x3ac4db4be782fe 0x2fae08d86b097d3 0x1c3a5f6c0f10d61) (w 0x5f45f7c54b0fd2 0x2fce1d3851497e3 0x2fca5fac17b11f1 0x26825f9c18302fe))))))) (q (q (q (q (q (q (w 0x15a451649a1890e 0x27225fbc70f145b 0x48441c49c981ee 0x75c42f82c097f3) (w 0x1c640bd82ab1222 0x46c1624bfb850e 0x2fec07186b10386 0x2ff638386ef050e)) (q (w 0x2ff407b8bfb0ddd 0x5f45924bfb8e0e 0x2a343854bfd8306 0x1c3c2a3871317e6) (w 0x2fec297828717fa 0x2ff43874a8d8dde 0x2ede2c28bb697f7 0xb140e180df17d9))) (q (q (w 0xcc0f54bff850e 0x2a3415f8beb033e 0x1845f640338182 0x2ffc06080330582) (w 0x1c645fa4033850e 0xb1c08a8bea857f 0x67c15f81bd0682 0xcc14382a90556)) (q (w 0x186c26184648067 0x25fe0e4897e857f 0xaaa019c0330ddd 0x7c3584a8d8b72) (w 0x170a5f5c0150036 0x152c2e14be797ce 0x2f9e5f3870f17db 0x170c383854b17f5)))) (q (q (q (w 0x28065f3870b1402 0x1bbc500852f0b85 0x2fd62a386ee9403 0x1c7a5fdc31f1669) (w 0x30065008bff8a86 0x13cc2b383191051 0x3006600818302fa 0x3bc25088010e0d)) (q (w 0xc645a185fd019e 0x1bbc18f8a150e16 0xcc37b8b350ba6 0x17fa600cc010e1e) (w 0xd64250856705ce 0x9940bb84e10b3e 0x3e40738b509807 0x1b4c3778be1180b))) (q (q (w 0x1bec01986f71806 0x301e60085d30c3e 0x136a416c0711059 0x18745ff4c098942) (w 0x1c1a5ffcc01180e 0x12145a285c717de 0x15a42794bef82fa 0x1c8c5f786ee9803)) (q (w 0xfe41cd4bef97fe 0x302e2d8847e980f 0x2f6c5fb4c0d8c36 0x2f6e2978bff0e46) (w 0x2f5e0c1818117ad 0x2fde2a48bf30e25 0x1c8c0be81831801 0xe045834c0197fe))))) (q (q (q (q (w 0x10a42238445019e 0x2f6c5f7870b0956 0x1c3c0d08bff0e46 0x25443834b079802) (w 0x2c1e3778bdb160e 0x171c380812717b9 0x1bbc389870f09d2 0x2ffc38c85390a7e)) (q (w 0x2002583cbdb160e 0x3bc3838bdb8956 0x2f765ff8723019e 0x1c1c21b81370c71) (w 0x1e403984ab0d62 0x1b4c0bb812909c2 0x1c8c15c80f916a2 0x5fc01986f717fe))) (q (q (w 0x2f765ee86ef0302 0x17242f6834d09c1 0x135438384ab14e2 0xd2459a831f168a) (w 0x1bdc5838bff0e46 0x2f765ee870b0066 0x1bea5f7c0790d61 0x28b2600cbdd06c6)) (q (w 0x2ffc391870f0a7a 0x222a516cb070e3e 0x2c1e280850307f2 0x30025ffc2fd054d) (w 0x2fec5ee86fb0616 0x2ffc41980330dee 0x1c640bd8bdd0df6 0x232a019ca2d0dde)))) (q (q (q (w 0x2f762938a2d882e 0x2fee08780730251 0xb1403c828f0d61 0x30060e28bfb0252) (w 0x116c1e08c0f8216 0x14ec5f94c1197f6 0x2fcc607871297e7 0x2cd2609c6ef181f)) (q (w 0x30560f981f1064a 0x2b92600cc010ddd 0x304c38f8c17890e 0x191c3428c150dee) (w 0x2f4c14f86fb01ae 0x5f4005800501d2 0x60401986f30e0e 0x1a162c28598800b))) (q (q (w 0x7ba5e9c03317b1 0x1ac410480790336 0xa340e181bd1066 0x5ec16182c7051e) (w 0x1f4a5ecc3330e32 0x1a2c1c1869d0742 0x172c2f28325088a 0x2cd45eb8bd30536)) (q (w 0x7cc0f8817d0302 0xcc37987170dfe 0xb02345c0050852 0x1c4c41981c5051a) (w 0x1c640bd85370dde 0xcc41b182590b3e 0x1bec1738bd70bc6 0x5f40c08bd30536)))))) (q (q (q (q (q (w 0x1a2c37b80330de6 0x60415046ff800a 0xa8601986f302fa 0x1c5e345810b0ded) (w 0x1c7c38b8bf117b1 0x1434586f70dfe 0x1c5e2f285ac8dff 0x1fa237fc6ff0ddd)) (q (w 0x2fba3e9c00502fa 0x42c0b78129026e 0x1c4c58884c3068a 0x1bbc6088bfb175a) (w 0x1bcc17882a1019e 0x1437f86fb0066 0x1a2c37b87d30e1e 0xa864628832800b))) (q (q (w 0x1602345c54117f9 0x1c3a37fc4010456 0x1a2c6088713175a 0x3e45e247d397e6) (w 0x5fc3e986f70572 0x1c7c220845b0302 0x60414f47d38dde 0x231601986f302fa)) (q (w 0xd9a3e9c7d3019e 0x14bc5fb4bd78672 0x1f4c5f386ee97b3 0x6045ef829e97cf) (w 0x2f7e01986f302fa 0x115a3e9c7d317ce 0x18742e14be78b62 0x2f64002872317df)))) (q (q (q (w 0x5040664bd98dde 0x20cc3588291086e 0x4a41b1807900e6 0xb9c377871902f6) (w 0x60446280cf0536 0x1bcc3e9870702fa 0x9a449a41418066 0xd342a1823c8d63)) (q (w 0x174c14d82e70696 0xc7c07c81410df6 0x6040bf8b350572 0x1c7c002872302fa) (w 0x1601986f317b2 0x1c7c46280cf181d 0x1bbc00286f717b2 0x5061468916800b))) (q (q (w 0x4ca3e9cbdf1401 0x1c645f5493580f2 0x2f661cf88ba9403 0x136c261847d0256) (w 0xb9c2e985fd0942 0x2f8c14f829b019e 0x14385817d0302 0x1c7c2a180330de6)) (q (w 0x22044624bdf8fa6 0x2edc2cc488197c6 0x5ec41485670af6 0x10c1cd48c58e32) (w 0x140427f84bf0087 0x231438746018c02 0x150c14d82e70d16 0x5f40c087d30e3e))))) (q (q (q (q (w 0x1c2c44084830e0e 0x231601986f3000a 0x9641a583690df5 0x18021a5c31f05ce) (w 0x167c2b385fb0b5e 0x231437b8b350696 0x5f40c0829b05ce 0x120c383868b0e1e)) (q (w 0x2204002870b0a86 0xcc37987d30e3e 0x1a2c5fa870e8697 0x1c2c5ef84830e0e) (w 0xd2c3e9871f000a 0x132c2688a008c03 0x17f4414861307fa 0xa6c28982e70b0a))) (q (q (w 0x60c0be818102fe 0xd2c29780330de6 0x1c4c2e980050e16 0x5fe5e987230c02) (w 0x270c4c185210541 0xa6a0bdc71902f6 0x5ec37b8b35135e 0xcc379817d0302)) (q (w 0x5fc37d8be30dde 0x5fe03483ca82f7 0x5ea0c1c33906c5 0x2d44369417b8c3e) (w 0x1bec2e986ef1806 0x150c14f80cf02f6 0x1f4c38f817d0302 0x5ee5f180330de6)))) (q (q (q (w 0xb1c12187f315bd 0xccc48f8c010252 0xa7c067829b05ce 0x5f401986f30302) (w 0xce3918bd30df6 0x2cd408086530649 0x2f4c01986f717c2 0x7cc0f8800b0012)) (q (w 0x5ec3918be3000a 0x261bb84e6800b 0x2dea005c3770d45 0x10cc5a740338802) (w 0x5f630f8b4882f7 0x299a0c0c533138d 0x10cc5ab41f18a66 0xa8608e882c83e7))) (q (q (w 0x21e21a5c557174d 0x5c57a44e78a7e 0x194e2e98aaa8c03 0x1ae2345c0ef101d) (w 0x83453646a38aae 0x1b4e30e8a908d73 0x108e21283d10845 0x2a0a212c28b1735)) (q (w 0x187432946ef886e 0xfdc1fd81568ca7 0x128c25483ce8de7 0x1bee37f81588def) (w 0x229a383c193053d 0x2ecc37b470b8852 0x1c3e00288a70892 0x1c4e16682cf0569))))))))) (q (q (q (q (q (q (q (q (w 0x8d411988ad0a25 0x1c7e1d385108e33 0x109c4fa472389ca 0x29ba3e9c4630786) (w 0x169c223480f8f72 0x21e602581b8905b 0x22063ab89df0ed5 0x22b603981c303d5)) (q (w 0x1382462c87f08b1 0x15ac27849af8942 0x11fa4e1c5a7070a 0xa1415c49c78872) (w 0x237c222428581f6 0x8ec2c548df895e 0x189c32380d493eb 0x3ac5774a01800a))) (q (q (w 0x3bc0cf8aa294cf 0x29be2c7852a94db 0x2cb2541c6030b75 0x163c30d4a918ad2) (w 0x80c1338b709547 0xc2c15781991532 0x1cc5b94aab81de 0x2aac104868f15bf)) (q (w 0xa241458a9914da 0xc2c15781990552 0x15a44f84a6d81de 0x15a4451898a9557) (w 0x14b42b0896c9147 0x2bbe01683ca92db 0x136a57ac61d1105 0x3f45004b358956)))) (q (q (q (w 0xe244424b4981f6 0x179c2b784470896 0x124426d4b4f800a 0x8ec2ce4491891a) (w 0x8443514b578462 0x23d25b9c5990b3a 0x89c5dc48f5868e 0x5b40a9815504a2)) (q (w 0x13c080422782de 0x1bba128c2b7056a 0x11f2377c0e30f16 0xf0a3c5c05500b2) (w 0x16d422b4b7b8a82 0x189e00286269737 0x18aa006c0050019 0x14442462b800a))) (q (q (w 0x18de0028636910b 0x18ca316c0050c59 0x1433e4633800a 0x19fe002867e8cfb) (w 0x18c233cc0050cf1 0x1433a4631800a 0x7d600281f48ceb 0x29624d5c0051355)) (q (w 0x143404a59800a 0x20de00288368d03 0x221a51ac0051469 0x143974887800a) (w 0x2e9e0028bbc8e5f 0x2d2a5d9c0051765 0x120c3d84005800a 0x3643ca4b4b890e))))) (q (q (q (q (w 0x1cc0e181ec976f 0x15242a587b49773 0x2f4e03d86e6977b 0x1e525efc4850f35) (w 0x6ea5f0c0d901ca 0x1aa25f1c6330ce2 0x18cc33e469d8d3a 0x2fae33081968d53)) (q (w 0x2f7e2de8b4b17bd 0x13a40e285470a4d 0x2fce03d81e497e3 0x18ea5fac1b303c9) (w 0x1ec098463b8c4e 0x19e433781b897ef 0x2ff62a585c68373 0x16b452c848f17a9))) (q (q (w 0x300631b83ce97ab 0x20da607c3a10785 0x17bc2e685cb0ae6 0x8a40ac4c118bda) (w 0x61c4744c138456 0x16e408982c291d3 0x25860898960982b 0x1fc260cc3bf08f9)) (q (w 0x1fc614d829d0056 0xa6a07fc62b01fd 0xee42944c1b8322 0x13143504c1d838e) (w 0x6f445e4c1f898e 0x186a45ec2c70586 0xe0c6004c2190be 0x157c2b285fa9847)))) (q (q (q (w 0x13fc0218500984b 0x158c2af83d70087 0x30a602c88ca984f 0x1a42615c5070f71) (w 0x1942924c2d8c62 0x158c2b08c2f8a4e 0x30ce0ed873a9863 0x2a7a61ac0e70251)) (q (w 0x232c2964a9f8956 0x30e63fe8766986f 0x30ee09880c10265 0x1a3a61ec1090d1d) (w 0x136a61fc105021e 0x28262b085651412 0x20da620c2c10ecd 0x188430a4c438ae2))) (q (q (w 0x187c18985fa988b 0x1f32623c5650abe 0x312612c8c470f32 0xce462287c90a6e) (w 0x1852625c5650ac2 0x1d4a626c5650ac2 0x20dc53682830fe2 0x12ac25285e70f46)) (q (w 0x265c26d80fb01fa 0x161c481878d0aaa 0x20642b785710b12 0x158462287c90b3e) (w 0x159455e4c4f8aca 0x3a40944abd8ac2 0x275c3d187f318a3 0x130c26d810b0956)))))) (q (q (q (q (q (w 0x1ebc62787670c36 0x1fce2b28561157a 0x1fca481c90309bd 0x1cec12c8c4d06c2) (w 0xce462287c90a6e 0x1fce62585650ac2 0x1fce3f98c470f99 0x1f32623c3a70785)) (q (w 0x157c27f4c4b8fb2 0x2ea427f4c4f8ac6 0x150c3e44ba98a02 0x1fcc3e083bd18a7) (w 0x140262ac5610ac6 0xe7c2958c5783aa 0x158462783810786 0x1fcc3e085630abe))) (q (q (w 0x14ac624880e8a57 0xf741eb83e118aa 0x10c42d6452b8e76 0x313e07281289893) (w 0x21263478c3f1091 0x1f3261fc0fb08c9 0x14bc2cf856915da 0x1cec2a3880f04b2)) (q (w 0xf741eb83e10a56 0x158419c87f30f82 0x18c02f81728a57 0x18402e81728fe7) (w 0x31661c387b898ab 0x158c2b284270b75 0xe041c38c2a98b7 0x130c49e4c2b8abe)))) (q (q (q (w 0x1f3262ec5610aca 0x232c4b64c5f8632 0x76c0948109021a 0xf74103871d03fa) (w 0x232a630c73b0ac6 0x31842928b451862 0x5dc374807b01d2 0x1dec2b183dd0ac2)) (q (w 0x1dea618c73b0a56 0x186c18f852b11c2 0x30c4630c5610aca 0xaec60287529863) (w 0xd140d98767115e 0x159430d8527063e 0x5dc37485630ac2 0x1cec295877b18c2))) (q (q (w 0xe1c565896c980b 0x14bc2a381db0f72 0x7f461887a3180a 0x1cec2b182070e3a) (w 0x1ee441585009597 0x158c2af82070406 0x15842b2887a9057 0x2196432847890f7)) (q (w 0x10a43d180e916a1 0x80c0fe827908c6 0xe7c261873b0a56 0xee43d78acb12c6) (w 0x232c26a8aca980b 0x25b2565c3dd180a 0x158c103871d03fa 0x30140ed8524980b))))) (q (q (q (q (w 0x2b2c39d85630ac2 0x30161738ad69597 0x159417382f11895 0x13646084c318abe) (w 0x16b41d684930d4a 0x18b4218846708ca 0x13943c682b9036e 0x7d62aa81f50cf2)) (q (w 0x7d407e82b3110d 0xa7419081910326 0x15541a983590536 0x9f456482590f1a) (w 0x14ac3bd8acb0f82 0x9ec13e8c4083eb 0xc7c280818d0536 0x9642b1855f06a6))) (q (q (w 0x309a249c52b0ef6 0x14ac3bd84931862 0x1a9661587a28927 0x155441b85890b39) (w 0x2b2c3e082590f1a 0x221c1d18b7a910f 0xfac56587c10a66 0xa64224844b0856)) (q (w 0x139429984f509e2 0xba41778acb0f82 0x14ac3bd8c310f46 0x30c43d18387110f) (w 0x124c3dc852b0ef6 0x2af618f8abc9823 0x1dec12c8c1106a6 0x34c3834c2b8a56)))) (q (q (q (w 0x2b2433c8c418c5a 0x1d9c0f880fb04fa 0x15842b28bbf057e 0x14ac3bd878d0aaa) (w 0x7c62148acb0f82 0x2f4433c80fb1881 0x1d9c13e8ac9056e 0x1e8c21481f1068a)) (q (w 0xd4c17782e91862 0x1f0412c878d0aaa 0x7c6295877b1596 0x30440fa8bbf0ecd) (w 0x30ac3d781f1063e 0x1a3a0f8c4930f72 0x7ac0848103033e 0x1ba4073807b16a2))) (q (q (w 0x1dec12c835902ee 0x7d60f887530a56 0x267a249c2870581 0xb1462d8c1181f2) (w 0x1ebc56587c1050e 0xc7c1a689029857 0x7aa481c5610aca 0xadc07c8129054a)) (q (w 0x30ac3b38c0504f6 0xa960f8875303ea 0x30ae4cd80730d1d 0xa2c61589030549) (w 0x1dec0fa82e7180a 0x7d60f887530a56 0x39c152c10d0251 0x7d40f887531207))))))) (q (q (q (q (q (q (w 0xd4c17389929857 0x7d461581df157a 0x1dec12c81f10ea6 0x44c16341df8a56) (w 0x7d6178835283e3 0x2252415c7e91055 0x4a40aa810b0192 0xc741788949019e)) (q (w 0x634556882b0ea6 0x1304255807b03d6 0x7f413c89510f46 0xf5c10382030e3a) (w 0x1f34295877b07c2 0x77e0ef87c917de 0x19fa1f0c345177d 0x552415c2e905de))) (q (q (w 0xaaa01cc1570072 0x18dc34d489581ce 0xbac17988368d37 0x20c63158830955b) (w 0x26524bec3a712f9 0x1cea4cac3af01fa 0x179c50441df83be 0xb9c612859f0f9a)) (q (w 0x964626831f06a6 0x77c297852b0ef6 0x309606c868e9413 0x18743dc85690f99) (w 0x21d43474c2b8a96 0x2d42620cc3b15f6 0x5b2625c0d90206 0x4a40a1816b0c1a)))) (q (q (q (w 0x183604a8109015a 0x54c0a885f70c49 0x3945a8815b0b7e 0x183434788130102) (w 0xf5c62084211896 0x9e413a81e307ba 0x77c50481fd0406 0x9642ce41df8a56)) (q (w 0x28260328b6683c7 0x74c1df84d514f1 0x80c2b085651412 0x10cc56581df07ba) (w 0x225c3b34a098906 0x15842b28c5d0c36 0x225e26181df0366 0x225a53cc1db18ad))) (q (q (w 0x6cc4be85150b52 0x1f041d3853b03be 0x157c53c48979596 0x1eba53cc1df0ac6) (w 0x1b1244bca09112e 0x30cc0ef46c58cfe 0x2d9e0c6829a9413 0x282644b8a09184d)) (q (w 0x221e50488870f71 0x1b2619c589106d 0xd641e5863d02ee 0x64c21688870c56) (w 0xe1c1d584f50e1e 0x1e8c12c878d0aaa 0x25d420484e5112e 0x14ac3bd85330302))))) (q (q (q (q (w 0x2b2c3e08a090f72 0x1a920c0c1df0366 0x77c0ed81d5112e 0x1a962ff87cc8a57) (w 0x33c46b84a10956 0x1e8c2af8565055e 0x1d4c50487b9112e 0x7560ef81d50302)) (q (w 0xb9c29588ff18bd 0x1d4c44b87a303aa 0x1ee20c0c73b0302 0x25520eaca79124e) (w 0x6043e481df03b6 0x6040ea87ae8303 0x77c0d98acb0f82 0xce462241818e76))) (q (q (w 0x209a0eac5610aca 0x23dc3dc41db870e 0x1ebc61383a703bf 0x15841de87c112aa) (w 0x14ae4a887a30ac6 0x13c2413c4ab10e1 0x13942b48887870e 0xf745798aa8912f)) (q (w 0x17e4250852b0a92 0x1e8a4bac5650abe 0x139429785c5110e 0x1f342b485490f82) (w 0x14ac2a587b912ea 0x4cc03d86e892eb 0x1d4c07784e102ee 0x1162504c5ef05e2)))) (q (q (q (w 0x1e8c50484a101d2 0x14bc2788381070e 0x1ee4272873b0ef6 0x29e61c38aa09413) (w 0x2e4c6158a090f99 0x152c2a487c103aa 0x14ac39d89750b7e 0x14ae074812c83ab)) (q (w 0xefa4bac50f0b39 0x129426d4a0980be 0x13d456984f09543 0x2b4e13f829a9597) (w 0x10dc14781151299 0xf2c1f384e0929b 0xe1453284e09857 0x31065ab82ba94cb))) (q (q (w 0x31162e5848b0bd1 0x31362e682ed0bd5 0xd4a62bc9970f81 0x31761798c5b84c2) (w 0x167462fc2110b31 0x314e0ea8c5298c3 0x233e2b08565119d 0x1412631c25b106d)) (q (w 0x4d2632c5630abe 0x634451413585a6 0x319e33a866c85a7 0x6ea203c4070785) (w 0x6343f44c6798ce 0x21ee261887a98d3 0xd8a46fc42911bd 0xe9c3e04c6b8616)))))) (q (q (q (q (q (w 0xdc22c4c6d8792 0x31c60398c2498df 0x2f12639c06f1781 0x3945a84c7581ce) (w 0x70c4248c030dd2 0x15941a2810b177e 0x754312877b0e76 0x1e462748cf919e)) (q (w 0x1cec4238849189f 0x233e46783330216 0x6cc1598be512d9 0x158c103871d03fa) (w 0x31de250815497cb 0xc6462587e11879 0x20da61ec0e716a2 0x30f43744c79898a))) (q (q (w 0x1d4c2b28c030e76 0x20421080b2987b 0x2d44084868f18f7 0x5dc3748c4b00f6) (w 0x31f60c083dd07ae 0x15941aa831f0c29 0x301263fc77b0ac2 0x1e8c2508a390b72)) (q (w 0x6342b48a3113f6 0xb9c5a182af0f72 0x39c39d8c7d18fe 0x1d4c61e87cd0c4a) (w 0x1672518c1d50ef6 0xce46354a39847e 0x28c63a98a310302 0x2e7c602c0fd0c59)))) (q (q (q (w 0x12ac06b4c3d850a 0x3f4313864709b6 0x2e7e3c68285173e 0x315a63ec3210cf1) (w 0x233c3b382b317ca 0x315e10a859e97cb 0x30f433c8c7f84c2 0x1554190832317ca)) (q (w 0xa7414d802b0f1a 0x28c4467876704fa 0x15ac1c683ec97cb 0x1f542e786a10dee) (w 0x35c27284290b5a 0x191c33e81bb00fe 0x18cc316866d0c8a 0x1fc431586270c6e))) (q (q (w 0x99412d80fd01f6 0xd4c45782b704c2 0xac3c6855517ca 0x1d9c13e829d0536) (w 0x111a03fca31119e 0x19f437b863301a6 0x155456487d50cfe 0xe36214827d0f1a)) (q (w 0x14940ee84890261 0x3ec1c687c112da 0x1f8c5e8839f01f2 0xba43d18429102e) (w 0x7f403f8c3105de 0x158c103871d0ac2 0x233c3b3827d08b6 0x1fe39d81d51462))))) (q (q (q (q (w 0x2e7c3e6861f107d 0x25b463643ed8302 0x6cc0f280691852 0x81c38e81fd07da) (w 0x116c0c0856307ba 0x63439d807f0ef6 0x9f414e829b0056 0x248451888cf0ece)) (q (w 0x60403f877b0672 0x81e0db899480ff 0x35a1f6c87b00fd 0x307c323856b149e) (w 0x3ec31686270fe2 0xd5415b84d901fa 0x1e342aa8c7f07da 0xa6c015877b00fe))) (q (q (w 0x233c3b3827d053a 0x2a5c41b43ed9462 0x1e342aa8323069a 0x149c2a381de8b9f) (w 0x3ec230838d0f82 0x173c45782b70366 0x131c13e85630ac2 0x1e8c17482ef098a)) (q (w 0x1e8c2148bd11862 0x9f43bd83ed1862 0x1cec51888cf0ece 0x8fc28941df80fe) (w 0x8342cf438d846e 0x290c0ef43ed842a 0x15842b2807f0986 0x1d4506868e80ff)))) (q (q (q (w 0x39c09486e900ae 0xb1418f835502ee 0x1ebc08982870fbe 0x1e409441df80fe) (w 0xa7434780cf0ac3 0xb1c13d828f0386 0x44c39d85cf8586 0x77c3a9807f0f5e)) (q (w 0x2fe2322c77b063e 0x39414e868f04f6 0x1ba45a88c4b019e 0x1ebc089835502ee) (w 0x191439d871d80fe 0x77e3bd81df0ea6 0x36128800d0ca9 0xa6c02780b70056))) (q (q (w 0x9f43c487fd115e 0x1ec48187530c8b 0x1e341aa81770dd2 0x195603f87af157a) (w 0x1dec0ef87670e76 0x1f0601b839a83bf 0xf5c09681290906 0xc7c0c08c6a8f9b)) (q (w 0x44c2e7481783be 0x1cec03f87af063e 0x1a3a2e7c8170ea6 0x1ec03980a112be) (w 0xf74101812900f2 0x1e40f24203819e 0x41c15c868f0366 0x80c0c080f90222)))))))) (q (q (q (q (q (q (q (w 0x9f43c4829b031a 0x1ebc18f85cf0ece 0x205c3a9873b00fe 0x109462c83ca8407) (w 0x1a403c80730d1e 0x29b43d185cf986a 0x1fc3d7873b021a 0x394424481783be)) (q (w 0x21ee19882c70386 0xb1c0e185611091 0x1d9a43dc87b0662 0x1fc3c6887b0c8a) (w 0x1cec40b87530406 0x44c61c41df83be 0x1fc3d781df01f2 0x77e40b87530406))) (q (q (w 0x1a3c0408c0902b1 0x2a7c25086a48407 0xb843d1838713fa 0x157c1eb8565073a) (w 0x1fc3d781d50f92 0x2d0c157819f0f72 0x1cec0ef82e701ce 0x79413d88c283ab)) (q (w 0x1cc0c081c317f2 0x18b45ab867885c3 0xe1c3838449085a 0x20d40c68c650f72) (w 0x1d9c55e827d115e 0x1a3c023839b05c2 0xf5c06780e501b2 0x1fc3d7878d0aaa)))) (q (q (q (w 0x30c43d182e905de 0x10ec42c45658ef6 0x15862b08bfb0d1e 0x128406983890895) (w 0x4dc32881550c56 0x191605a878d0202 0x5dc374809512a5 0x1a963bd818107ba)) (q (w 0x1914374807b0406 0x1ff402784df02ee 0x15843b38abd115e 0xb9c03f87af0aca) (w 0x28c40ef8c310f46 0x1ff2101c73b0ef6 0x3e40898767157a 0x1fc3d78a310406))) (q (q (w 0x158610b859e8407 0x77c1738181123d 0x31c40f2478d8406 0x33c01d8835031a) (w 0x1914347403b8302 0xec094807900e6 0x22bc15b81b3009e 0x9f40c08363063e)) (q (w 0xb9c03f878d0ece 0x1cec0ea875303be 0x120c295403b8406 0x1ebc01d87a30a57) (w 0xc7c1b1403b80fe 0x77c1738181056e 0x1d9c13e80f90406 0x1fc3d7803b0226))))) (q (q (q (q (w 0x27f201dc1d50ea6 0xe1c41041d5870e 0x80e0728c2483bf 0x80a2e7c5cf0e75) (w 0x26ba170c0cf05c2 0x1ba40ac878d82ee 0x4a403c807b0126 0x21220fec3d703fa)) (q (w 0xb9c38e831f17f6 0xb8409481fd00f2 0x7f639d807f0f5e 0x6041ee83d718f5) (w 0x5dc48742e180f2 0x1a3c17086e907af 0x22bc02782e70c8a 0x15943d78abd0ffa))) (q (q (w 0x1dec0fe87670caa 0x1fc2e787530e76 0x20d41c3819685c3 0xc05e80d10892) (w 0x18c4328866104a2 0x1a941ab82310cea 0x1ff445782e100e6 0x2af413e82ef05d2)) (q (w 0x1d4c0fe87670caa 0x1fc3d785550b9e 0x22ba05ec77b0e76 0xd8c0f2831f0366) (w 0xa7441a82e7031a 0x1cc423876704fa 0x6060c080cf0406 0x1ee461381e10a09)))) (q (q (q (w 0x4a403483cb070e 0x173c3a981810f9a 0x1fc3d785630abe 0x2f639d80bd0882) (w 0x1e8c219848308f1 0x130c03f87af017a 0x1fc3d7810d0076 0x1fe2448bc08077)) (q (w 0xea05ec0d30c59 0x102c2ce403b98a6 0x7f607e86368303 0x2b3a101c48f0b59) (w 0x1a1c19242e1894e 0xf762618a1a864b 0x16b223cc5cd0bd5 0x1a1430d448f8ba2))) (q (q (w 0x157e09c816a8aab 0x18da2b1c2650b3d 0x1ada2b2c3cf0752 0x64415145cf8356) (w 0xc2c0d745d185de 0x142c2d641af81ce 0x1916073885c8a17 0x3002328c2eb08f1)) (q (w 0x16b232ac3890742 0x73429442d185a2 0x1a3e1a389b48d0f 0xf3a352c4090b31) (w 0x15ec28246e98706 0x1cee04a80668e3b 0xe841d3869f0011 0x2434f848e8013)))))) (q (q (q (q (q (w 0x129c35047538742 0xbb456944a7895e 0x1d9e3748444895f 0xa723bdc3e90bdd) (w 0x1954140875305a2 0x2ecc22484290012 0x10a425184a90dee 0x1241e442d18742)) (q (w 0xe0c1d486548f47 0x1ebe04881588cab 0x1ee61e783e90b3d 0x1dd43e4c3331445) (w 0x61c16047cd8ec2 0x3ec05f48178312 0x208607d8466817f 0x1d0c2e983330c2d))) (q (q (w 0x21263a1861f0e82 0xf2a42cc0fb141d 0xec196485d804a 0x82601d8208865b) (w 0x1b5243dc03b1139 0xec19d46d58076 0x227601d88d48677 0x22c2380c03b0e01)) (q (w 0xec47c48b18076 0x222601d88889187 0x1482439c03b10e5 0xec4c145218076) (w 0x215601d8854919f 0x274242fc03b10bd 0xec44648d58076 0x23e601d89e2911b)))) (q (q (q (w 0x1e3a481c03b1389 0xec00a478f8076 0x213e01d884e802b 0x6a138c03b04e1) (w 0xec00f401b8076 0x257e01d8a86803f 0x2c9a1adc03b06b5 0xec5dd49838076)) (q (w 0x20ce01d8832932b 0x89a4e2c03b14fd 0xec5b842278076 0x22f601d88bc93a3) (w 0x23a24f1c03b1841 0x2b04500403b8076 0x1f2a4fec02d11d3 0x2dc07f4a0f9476))) (q (q (w 0x40c36540ff9582 0x267c05b80d49437 0xb456083cf0c9e 0x28c612c83629447) (w 0x19f2521c0150dbd 0x26643674a4f8646 0x27ec4bd85ee94ff 0xbde31882f692f7)) (q (w 0x1602424c8490ead 0x5642ff84011826 0xbee10b82fa93f7 0x2a1e00a801f0d9d) (w 0x27ea55ec01f0d95 0x2b3e18c89fb8ba6 0x5400f801b0da1 0x2c9e0738ace95a7))))) (q (q (q (q (w 0x25ea5b8c3450581 0x9f45e8497b8ad2 0xcb25ddcbb3173f 0xdae1b5836d0612) (w 0x21cc5e8c32d06cd 0xdae1b5826704da 0xbda4b7c39f12dd 0xfa462142f78b9a)) (q (w 0x17b42f7822f0b9a 0x290a5f2c2e70a42 0x2f92521c01f0036 0xcb2170c2e705c2) (w 0x2f961b3836d04da 0x40c35b830b1335 0x122409681331602 0x33c2de845b0882))) (q (q (w 0xf224cdc429088e 0x19540bc8bf980d6 0x2b043dc865f1766 0xce45188c0181a2) (w 0x13141708c2189c2 0x11143788ac1098e 0x266c3938429088e 0x61415542e18e7e)) (q (w 0x122443a499b8312 0x40c08486c1184b 0x309e2de845b0882 0xd742d985670aa9) (w 0x2d0c4d482ab0a0a 0x2f141b58c270342 0x116c22084450702 0x266c26185bd0852)))) (q (q (q (w 0x2f2c3f8435d819e 0x40c03c86de8aab 0x122409681331602 0x1112613c0cf0882) (w 0x5e2610c4291842 0x20dc32f8c2984ba 0x29342e683e9079e 0x2b0460085ed0bde)) (q (w 0x197e214844509c2 0x1ee2618c10b1179 0xa6c5d987f1041a 0x344214827d173e) (w 0xce4618876a986b 0xb9c32f830f186a 0x10a42228ac11842 0x197c19c89229843))) (q (q (w 0x4c00c86cb1802 0x13846138c21003a 0x116c26384c5088a 0xb841ae85bd0852) (w 0xb9c38242e18e16 0xd760d08b431352 0x4c00c818714fd 0x2002382c01d0312)) (q (w 0xd1445e42e185c2 0x1ba2491c10b117b 0x248c3ac8b9f1766 0x1d0c37e876d0852) (w 0x1dd4067838106ba 0x16cc30b46e98e56 0x248e08583451046 0x29fe32e8c290cf1))))))) (q (q (q (q (q (q (w 0x18b45cf89230eb1 0x300432f82ed14fe 0x1ba4105862509c2 0xb41ae874301a2) (w 0x131c2628b410702 0x1db426185bd0852 0x33c3ba877f0e56 0x2d44584817286bb)) (q (w 0x2fec08583451046 0x1c2c170835c8cbf 0x195423342e19002 0x1ba6419836286bb) (w 0x161458f4b09865a 0x17ec30c83690ace 0x174c26183130672 0x20ca1b4c2e10c3e))) (q (q (w 0xc0641f8be50602 0x1ada41fc61f0dea 0xc025a0c015003e 0xc4c5eb4c018c3e) (w 0xca44194c218c3e 0x7921b6c36d06ce 0xd1c15f82491492 0x1e40cf82af111a)) (q (w 0x3e408181090d92 0x1bf42de845b178a 0x2ecc3b342bf8ba6 0x1d0c32f8759173e) (w 0x10a422080cf057e 0xafe400872b0eda 0xafa3b3c3470411 0xb8426184c7098a)))) (q (q (q (w 0x10a45dd42bf86d2 0xda61a4862485c3 0x29545d54a498b7a 0xc8c51181ba9757) (w 0x3540038859050a 0x131c60f86490cde 0x112511c02d098a 0x309e0cf8bbb8102)) (q (w 0x65a524ca49057d 0xa6c5e5866509de 0x17b41f485a5183e 0x1cfc39382f10bde) (w 0x1ec24481329853 0x30c606784410db6 0xf3c61882e11445 0x131426385bd08b6))) (q (q (w 0x5dc2148445148a 0x30d617885ee9863 0x1fe261cc7410ed6 0x2d2446f85ef069a) (w 0xfa40168a450eae 0x1fe261ec429088a 0x13842f7834d1692 0x1ca451183e911be)) (q (w 0x2914261873f1246 0x20042148445005a 0x1b3a3fcca49057e 0x40c084807b184e) (w 0x13840bb8bc50db6 0x33c2de845b0882 0x10a422283811002 0x10a42228a451446))))) (q (q (q (q (w 0xa543fc82bf1002 0x277c21484450706 0x237e2d2829a8ff3 0x29140168c311851) (w 0xd72613c429088a 0x1bb45a8835d81f2 0x30e461e80d1186a 0x13840bb8c2707d2)) (q (w 0x1fe461480cf098a 0x11145228801005a 0x130c49182bf0852 0x42c5e247f99492) (w 0x29262a38b7c948b 0x2af600a801b1579 0xae4191850d0375 0x19f25bec461056e))) (q (q (w 0x17b2613c2e905de 0xc842474c2991be 0x2e442c846716fa 0x2b0406a8b49000e) (w 0xaec02989fc81ab 0xfa42cf834f10b2 0x2d2423384e11446 0x11140168ac1052a)) (q (w 0xaee15f88010852 0x123e07e83a908cd 0x2d0a15dc2bb0e51 0x1d4a4fec7610632) (w 0x2e442c83210706 0xa545a484670bbe 0x2004222802d1582 0x2d2423386550852)))) (q (q (q (w 0x11140168ac1052a 0xaec4fe88010852 0x131440080cf0e16 0x280a05cc7f9057e) (w 0x5ca15dc88d068e 0xd1c59f4753979a 0x288e4cf87b493fb 0x160205cc9df0171)) (q (w 0x5642ff80870112 0x2a8e1a38aa2967f 0x2d2600e80130d9d 0x4dc104808b0d9d) (w 0x2d240ac81550272 0x4dc03f86ce9693 0x1fe0ac81550102 0x1104244835d0255))) (q (q (w 0x2b042de842908b6 0x33c60186db00f6 0x174c2148447088a 0x1d040688729098a) (w 0x3521aec429088e 0xf3c324866f05c2 0x131c2148c1f0d3e 0x2b042ef8383098a)) (q (w 0x10a42238445005a 0xafc3fc80b906ba 0xafe07e899e8173 0x16641aec5850c31) (w 0x166412d858a8ff3 0x27f447c4b7d8b3e 0x116c2208bc49863 0x200461cc10b019e)))))) (q (q (q (q (q (w 0x1dfa05cc0b90b7a 0x8c3f0830b01aa 0x2f1408181090d96 0x16f422d873f0ed6) (w 0x2d0c5934c3d819e 0xc3418c872b164f 0x1adc1a38b68861b 0x1b5c0118209012e)) (q (w 0x300c06a8139026e 0x2d0c2bd86f10e52 0xc6456785ff02aa 0x130c067830d0ba6) (w 0x12842148441187a 0x12a4245869f0956 0x2b0437b864f0ce6 0xc206ac4c70172))) (q (q (w 0x23d40b882470fea 0x230c0a48081068e 0x1e40cf87e1008a 0x40c08486cb0026) (w 0xc639f80e7178a 0x95a186c0e70619 0x25c14183210cae 0x1b5c33f8585068e)) (q (w 0x1664104825904b6 0x4e411e8c0304c2 0x304c5a186f10e52 0x17fc0aa8acf0ace) (w 0xc342e9831901ce 0x35422483810062 0x116c2208ac10dee 0x128426185bd0852)))) (q (q (q (w 0x2e426c84ab098e 0xac432288808063 0xc605c84ab0062 0x292206ac2eb06a9) (w 0x217c566423d8342 0xa1c18a88fb0507 0x230c41e430d8dfa 0x2e232bc34310be)) (q (w 0xc8417d47f58956 0x99448783590b3e 0x220613480aa85f7 0x54c0ac815b1162) (w 0x309436f48fb8102 0x116c22081030212 0x2f1401887270b7a 0x2b362de845b0882))) (q (q (w 0x50c18f88e10155 0x1b6404a816d02e6 0x1b7c039810905f6 0x136426180d901ca) (w 0x1d1426386f70d06 0x1d5c393883f0e86 0x2b3405c80310fea 0x238604b80aa85f7)) (q (w 0x5cc566c1c51799 0x174c30d810b177e 0x12ac3ab8acf868a 0x1d0439380b90986) (w 0x2112018c03105f6 0x4d405f42fb821e 0x1124017862d10b2 0x2e7c13e82e1053e))))) (q (q (q (q (w 0x2d2205fc6590852 0x1b6a09ac6f91162 0x119c07c8c030d1e 0x4d45518763075e) (w 0x1dac2e98c210eb2 0x1cfa09ac0470852 0x1c141ad42e18cbe 0xd6c32f872a86b7)) (q (w 0x8fc19343af85c2 0x243c1ac859d059a 0x16f461c465984ca 0x2fc0678bb3026a) (w 0x131c37b84a90d42 0xc43fa848b1582 0x211626180b90942 0xa0414e82e917a9))) (q (q (w 0x11241c784e50c5a 0xa7413f83269693 0x162403f82e706aa 0x116c2208b4916e6) (w 0x1a8425085bd0852 0x1ec05c848b1582 0x4e4104407f8e52 0x5640aa8087064f)) (q (w 0x1d8c5518b499162 0x1b6c2e986f900fe 0x130c25088450cb2 0x1fd43b58c210eb2) (w 0x1a8405f84d90d1a 0x2b0426386f70952 0x1fe05c848b0062 0xd1c104826f0155)))) (q (q (q (w 0x5b40b981390286 0x3943678109012a 0x1b6c03d807f01b2 0x1a3426c84c30cb2) (w 0x1ca461087590df2 0x1a8405f87f50ed6 0x2b0426386f70952 0x1fe01880b90916)) (q (w 0x4d406c80e50d9d 0x1284261807f008e 0x12a435080bf0fea 0xc456084c70dee) (w 0x1b2a03fc0b90916 0x4d639f877f108e 0x1cac364834505f5 0x364072813506b6))) (q (q (w 0x3943654135875e 0x208c17082fb051e 0xb8639f810b068a 0x116c22085bd1489) (w 0x196436b435b80fe 0x27bc1a28173012a 0x2b3430d43af8d6e 0x42c1a2881d02e6)) (q (w 0x39456783ae8cb3 0x1364170835b01b2 0x2fc03f81350d1a 0x131c37b84a90d42) (w 0x1fd405c848b1582 0x1dda018c0310986 0x30043b5407f975a 0x1ba205cc6f90eb2)))))))))) (q (q (q (q (w 0xc4c40640bf8272 0x1c3c1c382d0826b 0x12ac21482d10742 0x39c32b87de85a3) (w 0x1cfc392876b0eae 0x1ca4322872685c3 0x16f422d8c7486b7 0x1b7c0e1881c875f)) (q (w 0x1d045e280e501b2 0x16f422d8441075e 0x3e4170835b01f2 0xd6e32a844885c3) (w 0xebe0df809b00cd 0x2b04221885d1401 0x3ec214846300a2 0x1f8c26d84ab05c2))) (q (q (w 0x10a42318ac106b6 0x12ac17080fb0946 0xb8601887e309b6 0x16cc0e284d715b1) (w 0xd14411881d1246 0x19160bb84de86b7 0x14426d82d105c1 0x10a456087e308c6)) (q (w 0x4dc11340318062 0x1b94212802080a3 0xb46039807b00f2 0x1cc170c1370dbd) (w 0x1bd4094822700f2 0x195e03983ae8cab 0x2e52346c2ef1835 0x16bc4b646e9851e)))) (q (w 0x1c3e104803b1546 0x2a1a3fac01b1681 0xca410448458036 0xc8c12d83568653) (w 0x6af 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(4,262473515126851682402793218114),(5,216060880781411),(6,212945636320753039272520499204),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,544993836008136789),(25,16913375373),(28,120958896783493),(29,1040433780048076967),(33,8707908163813708038348),(40,8191345249715571818643),(63,69218308948382454345678912),(92,819748049236000822),(94,119989023840511190087385094),(95,7121298999746523054235),(100,100067639189659),(106,562985691710447648),(127,243207025671061508),(154,16980345025),(159,8080619758073133826195),(160,1126004373065261239),(175,1004423673317326988),(189,1121518367436087446),(190,139103590424749),(191,9194766404),(192,57180980633648),(193,12953551024),(202,1315079681447600132),(203,1315106069726666756),(214,810742502202318980),(215,1026941674273022120),(216,1026919682631049348),(220,32038674285319895036256262),(221,1324114368627269638),(231,819750800968704134),(232,1035923583082487942),(233,1035927981531652230),(234,6936790980428728860757),(237,55531176370196),(239,468429892288667684),(241,11879170152),(248,118210252169382),(249,1121514519011123350),(250,562985691710398512),(254,123615875086332472095555588),(257,441403896880578610),(259,468430991934283783),(260,102266259734690),(273,131401304367238),(275,8191345249715840270484),(284,30239925592079),(286,1040457421158785193),(296,10256777048639016419346),(303,292766964148076561),(312,869296994543485073),(321,6752310067930179379362),(322,47832447107091),(329,837769598330101906),(336,1040449722765156487),(338,14429618312),(339,1031427681311695017),(349,9445872498503490904226),(351,463918595878346759),(360,815244450481340432),(361,743162664973017148),(368,810733154071511092),(369,124258908332187),(379,309522188201296226113074610220),(381,104465886945415),(384,1153060605781156002),(390,7084401005251502874688),(402,1765446242529656878),(403,95669055668379),(404,7121303500597706981538),(406,106115691282594),(413,824258248483979412),(414,8781650081018635673734),(421,15053034108739421585474),(427,35737819275296),(429,1153022121599115414),(430,140752388079727),(436,141304157634625),(437,1153027619627016354),(438,9445602263833748250786),(439,80273342496835),(441,6308945987),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(454,468430992672546863),(456,11953940565911115702276),(461,116561924366468),(462,125358017388676),(471,7305698876042572267655),(472,12027736550504854511622),(477,126458200178887),(478,1121527164670107874),(479,126457663250566),(480,126458200121478),(487,15053020595190753755202),(489,923326993851793540),(491,4362584081),(492,932334193106534532),(494,16980123743),(495,986377388634980484),(496,1499302),(497,119860593524899),(502,6979690533),(515,57180980633668),(529,1712272),(530,125906229469331),(542,1126021967399051411),(543,981902380739747986),(572,68726724984891),(583,47834259185671),(584,745555),(585,104465887043750),(591,1126021967399051474),(595,119688268305299409180672066),(599,68723436593188),(604,9335174015816044224660),(627,68726255263761),(630,37782953708079925550268453),(645,4501505510174121058354),(656,106115557081250),(661,14430150806),(682,2535548816272044970647704970608646),(687,104466155225230),(688,57178698678317),(689,59380607754257),(690,2150158273491163044394182490865668),(699,13429788191944442740780),(704,130307430383788),(705,138554371571884),(709,1648378493358686254),(714,131407076245678),(736,139104932921560),(738,17181909205),(743,8449424029661579591814),(744,454899300049461268),(752,4612172464368527114300),(768,1035946675980648595),(771,8560320698774472663204),(774,1157539463175405703),(787,1751936540138848260),(788,122058542596243),(789,1769950938648330244),(790,1787965337157812228),(791,122058542899350),(792,1751958533056086060),(793,1823994134176776196),(794,3318039),(795,1842008532686258180),(796,7748447747163028619411),(797,1193490186344906756),(799,3252489),(800,3318025),(801,3350793),(802,6308765713),(804,3252501),(806,3318037),(807,3350805),(808,68726725025851),(809,139104932700348),(810,67103500366745203125682228),(811,891808944829415559),(812,137453853139113),(815,122058072989844),(817,3219749),(818,3252517),(819,3285285),(821,3350821),(823,3252519),(825,3350823),(826,1769972931565568044),(827,14352044320389790793794),(828,1783483730447679532),(829,14499618272979467206722),(830,1819512527466643500),(831,1842030525603495980),(832,37782916774043436552929324),(833,3350845),(834,16039903336),(835,8560329705973257527431),(836,9999908916),(837,66498890031610684440100996),(838,454899300049502253),(839,122057535963281),(841,3252549),(842,3285317),(843,3318085),(845,1472713363241877508),(846,12876304794493026664514),(847,14942340130748496445506),(848,14610298737421724516418),(849,307042076661112988414421516332),(850,59380607868999),(851,1837536825943212090),(852,262463237744553761983627837444),(854,32040039506532928642973762),(855,3318111),(856,936844941103079560),(858,80273342496875),(859,92368775725188),(860,563007134804353069),(864,1026900988382969956),(866,1652879341253935148),(867,954843394345042004),(868,864771401797632064),(869,1134987379439861884),(870,963850593599782998),(871,819735405523927094),(872,1035908187637710950),(873,76473745415907913985859652),(874,1040435979809554582),(879,810728206269186100),(884,1040432130579153043),(887,972894629648474259),(889,112713163833498),(891,15053020596840490975298),(893,1067478470777864340),(895,15906668685),(896,76171514145718916993065096),(898,12953346102),(899,454892702778163205),(901,55531511930965),(903,69823657328928554225049762),(905,33539064520742),(907,4612127422323664330802),(908,3837386668333064380454),(910,9335083949869669654692),(911,495453140528414807),(913,495453140528439383),(919,2150098844208105591415719610859524),(925,7305658333200229924999),(931,1117012568181407864),(937,1076486769678467222),(941,8560329705973257527465),(947,105015844110498),(951,9445872513899271258316),(957,563000536124137532),(961,864796143695265936),(963,1026919682966593668),(964,32989040254996),(965,999917878961578119),(966,14831591441),(967,824256599887724694),(968,117109263868038),(970,1116972980930379896),(972,68726456885296),(977,57179302453255),(983,990904630581239956),(988,1010191112428418226174449696816),(992,116561924366473),(996,139103120662711),(998,9335079444064575684662),(1000,56631157776466),(1001,66498779058369930642251846),(1002,56630687973455),(1003,1035927977974374454),(1004,1139548160517644476),(1005,1139548160517644349),(1006,12148121733),(1007,104465887043734),(1008,103366241099909),(1009,51682885672982),(1010,95118830026900),(1011,563009333223923780),(1012,68726255427620),(1013,108313439240333),(1014,12953493682),(1015,972895731106570438),(1016,247607957346947703477347958790),(1017,122059146903687),(1018,119860593524904),(1019,1071984270166614182),(1020,1153043563149099112),(1021,51682885394454),(1022,34088551882774),(1023,140754468831452),(1024,50583374045204),(1025,14497276114),(1026,1044961022799618212),(1027,56630687997974),(1028,139104932954332),(1029,495453140528439366),(1030,139102986444988),(1031,1026940575633997924),(1032,141303955292224),(1033,114358941237381),(1034,106113208074382),(1035,12752183459),(1036,66527836299312),(1037,141295566651456),(1038,12282282134),(1039,127005875314838),(1040,391858252256043027),(1041,12282380438),(1042,1049444274347475008),(1043,68726255427644),(1044,140754468831420),(1045,15089914069593136472110),(1046,54432000286740),(1047,972895731307806868),(1048,3173137230899041058820),(1049,869296994543542434),(1050,30240126828564),(1051,262470492037476332793191841836),(1052,824256599686299783),(1053,12617949331),(1054,846776247359185044),(1055,1139516820677795892),(1056,1153060609605738557),(1057,990910679707459732),(1058,981897982156128310),(1059,106115154387079),(1060,8191165084833983938612),(1061,468429891147554852),(1062,1153060609606779061),(1063,77380587498732848208527522),(1064,1139529467276443796),(1065,103366375415956),(1066,105015844151461),(1067,945853788350218387),(1068,47832917008403),(1069,117110270509203),(1071,105015642783906),(1072,106115154460822),(1073,127554691555464),(1074,8191327264456335212694),(1075,46733808001044),(1076,10134519894),(1077,116558367064148),(1078,10939973686),(1079,140754468479152),(1080,68726255484988),(1081,869298644079460514),(1082,14496899205),(1083,6174547985),(1084,1324087980348203017),(1085,76170886956420413016080517),(1086,13540387581146570522690),(1087,13221298246),(1088,6457121613859492298888),(1089,140754468847838),(1090,262468981064678267941168398340),(1091,486445941139456085),(1092,9298203974172413624516),(1093,9298226493818341236872),(1094,1139514621721690274),(1095,77682818922115706425475220),(1096,959382182505381981),(1097,8389378125),(1098,12148162724),(1099,563007134938996821),(1100,563017030878896181),(1101,91812912316438),(1102,140750441808034),(1103,32989040255012),(1104,11990861078954968186946),(1105,563007134804443172),(1106,100617461989524),(1107,55531511914578),(1108,16980336855),(1109,9335097462319832735908),(1110,1044935730206638215),(1111,34088551882790),(1112,139100905914530),(1113,3984965149814021595204),(1114,57181383336006),(1115,1126024165750956215),(1116,1062977070778040389),(1117,9194766406),(1118,824253301151514774),(1119,1139534965237235890),(1120,495453140528291910),(1121,103915996954786),(1122,8117540287059636060230),(1123,140754267521239),(1124,1026926273861558336),(1125,117661570228358),(1126,1026920778988101686),(1127,1153027619761291426),(1128,68725181521937),(1129,138000387637410),(1130,1139516821281816738),(1131,55531511914516),(1132,68727664844892),(1133,1026919676791791668),(1134,1026920776303419446),(1135,67623992074276),(1136,792729751416569992),(1137,1035926876180766772),(1138,103366375415972),(1139,4058752127208035762198),(1140,234198726703366148),(1141,1026913082406813788),(1142,1031427681043259565),(1143,108308070047764),(1144,8389304352),(1145,108312969494662),(1146,122059683651738),(1147,6778691654),(1148,1153043562075881634),(1149,5131994374424251488502492041379973),(1150,68725651431484),(1151,68725181546556),(1152,137997098647612),(1153,824258249155166358),(1154,130300517253180),(1155,14765744338),(1156,13355491413),(1157,8560320698774472466596),(1158,98410451886118),(1159,35738288914449),(1160,99517749108884),(1161,8228040575630760312968),(1162,990895282047819909),(1163,1126004373065261234),(1164,9335097462319832473764),(1165,108307600261140),(1166,46734747738180),(1167,106115490046128),(1168,106115624206397),(1169,17181687991),(1170,68725785665568),(1171,56631627538470),(1172,1040437078246555702),(1173,140754468847806),(1174,30240126844950),(1175,81919790981202),(1176,1157564209166614592),(1177,45633423851542),(1178,118758598410373),(1179,8560320698775009263749),(1180,47833453846550),(1181,1044962122512515238),(1182,137454927200439),(1183,136904768676053),(1184,117661570228391),(1185,120958896734355),(1186,1121523316177813670),(1187,936845491127328910),(1188,563000534983155732),(1189,68727664713788),(1190,14295687315),(1191,15973728443),(1192,16712007893),(1193,927838289993515144),(1194,16712007895),(1195,990895283725566097),(1196,936828446616682629),(1197,8412580039323250475072),(1198,120960977436820),(1199,1026940575633998021),(1200,999917878962200759),(1201,14966907031),(1202,68727664451629),(1203,10067542025),(1204,9298023808193998979227),(1205,623988277804311466755734274188),(1206,69823804902881143901438114),(1207,109411541114962),(1208,122055858217102),(1209,1062975421308764229),(1210,468430990860484647),(1211,1026924081684324520),(1212,109413689344135),(1213,6678387956154165403740),(1214,468430992404308006),(1215,8781695141208258961583),(1216,118759403962501),(1217,7121298999747663904913),(1218,1076417492458979366),(1219,8412525993378942713876),(1220,14429905059),(1221,68727664844860),(1222,576949881743031782161245421718),(1223,14496743557),(1224,136904701681880),(1225,12617949348),(1226,77380587633858430155210914),(1227,56631157776406),(1228,106115154460838),(1229,12148039828),(1230,120958897053844),(1231,56630687973398),(1232,1121513419298078901),(1233,9445804949457486725286),(1234,124807187701924),(1235,13221298184),(1236,124806717800596),(1237,14647138180723541983236),(1238,8449626707038779580580),(1239,1810464),(1240,1040432131183132807),(1241,495453140528324646),(1242,999903582626168977),(1243,1031423832416747653),(1244,131403921899695),(1245,100617462079638),(1246,137453853196399),(1247,137453852549183),(1248,122058073038998),(1249,57181383319629),(1250,9335115471767049961634),(1251,999919528229519510),(1252,959366238378991749),(1253,864788446912512165),(1254,792725353370058887),(1255,140752388104354),(1256,869298093988085922),(1257,824258248953725061),(1258,7969952822021810364549),(1259,106115154362518),(1260,8560320698772593418404),(1261,1153043558652370966),(1262,1499314),(1263,1499317),(1264,1130533264211607716),(1265,9224444015624163000482),(1266,1135032458745126981),(1267,1026919679208005684),(1268,1026920778719633462),(1269,1026937271394050132),(1270,1135032458745421929),(1272,8121057328),(1273,140751918342306),(1274,1648378493358686247),(1275,860283745827127432),(1276,103366241173637),(1277,1139536064815792276),(1278,140752387956886),(1279,382843355748802580),(1281,140754468716734),(1282,60480119677005),(1283,137451571470517),(1284,126457663250575),(1285,7181500464),(1286,14429888659),(1287,16912310364),(1288,81919321194564),(1289,6107603012),(1290,140754468659390),(1291,45633893752854),(1292,999903580948406407),(1293,1134990128218931324),(1294,16980304065),(1295,9445872513899875115196),(1296,981897982156210240),(1297,8486529149602854748182),(1298,15905701992),(1299,792728651904958600),(1300,792728651904909447),(1301,876648),(1302,131406002446470),(1303,563007134804754500),(1304,106115624304689),(1305,17614096554156082120664081284723015724),(1306,3910998008641286946860),(1307,8412706206641659478157),(1308,57178832896047),(1309,8389484636),(1310,441397847553171511),(1311,972895730905170070),(1312,68725651243067),(1313,981897982156111924),(1315,140754468716727),(1316,1040457421158686884),(1317,30239858483222),(1318,68725651152941),(1319,122105418783589787358388268),(1320,68725651284027),(1321,4612172464368527310916),(1322,468430992672219143),(1323,468430992873758767),(1324,262473817100029646078455365636),(1325,468430992672809039),(1326,139104932782255),(1327,140754468659383),(1328,486445941273698372),(1329,468429892825489444),(1330,468429893161033760),(1331,118759403692165),(1332,990910129817288852),(1333,633901773896045792791588741188),(1334,117110941851817),(1335,1044962120431952038),(1336,9298285049410798223550),(1337,990909030104334517),(1338,130856783429755),(1339,58830852235332),(1340,68726456885333),(1341,981902380337037398),(1342,1139547059999326328),(1343,119687567139854179998466081),(1344,8412688192243149996164),(1345,1157556511042060466),(1346,999917328065020051),(1348,1576312102623821902),(1349,1121517267924459668),(1350,116010624778388),(1351,139104932954300),(1352,68726389776420),(1353,1126021966526472382),(1354,14027423943),(1355,5704884256),(1356,12617949347),(1357,138000857333908),(1358,1135007167897313334),(1359,815220260151795797),(1360,8389378139),(1361,137454457438383),(1362,70126220951332925597876358),(1363,1826848),(1364,1153058958997176526),(1365,68727597735984),(1366,2535563670948496279326200072478766),(1367,990904630581035153),(1368,309517049860865112452306141250),(1369,792713258406576263),(1370,57179906801696),(1371,959370086871089316),(1372,31435871794158843363450912),(1373,563007134804754509),(1374,1135026966690889852),(1375,130307430326404),(1376,67),(1377,468430992672677920),(1378,57181517504580),(1379,8560081976655523119113),(1380,463906499438460975),(1381,88255422209552704338296836),(1383,139103120580777),(1384,120411020517574),(1385,1035947774888738918),(1386,17181909207),(1387,12617949362),(1389,11275526276),(1390,75566202636138020875944082),(1391,11342610567),(1392,468429892288561160),(1393,887301495367737478),(1394,16711876801),(1395,999917878962176183),(1396,125355600846953),(1397,131404995559591),(1398,139104194404542),(1399,57176013996037),(1400,139104932790465),(1401,1826908),(1402,139104932970718),(1403,756685011478978694),(1404,92369111359625),(1405,14496702599),(1406,6913015887),(1407,126455112474729),(1408,14496727175),(1409,77380034145969475148890263),(1410,14497276052),(1411,76170886956420410062962824),(1412,7121289991447958069410),(1413,14899699823),(1414,10066501641),(1415,11275509894),(1416,56631157776469),(1417,10067517573),(1418,1121526065091354820),(1419,55012323650655255618715782),(1420,99517077823622),(1421,9187519006128649724039),(1422,16980287681),(1423,97314161918056),(1424,136905171460325),(1425,140754200355045),(1426,468429893161099300),(1427,9335043396581295726740),(1428,55531042127892),(1429,60480119382033),(1430,59380540940324),(1431,8389238816),(1432,563000535318634528),(1433,52232909922324),(1434,8389378133),(1435,1126026915805282482),(1436,990910679573217413),(1437,1062977070777794597),(1438,66498779337639292866560134),(1439,76473782489603824013181073),(1441,1031427680908943508),(1442,1761493),(1443,8449599694789078581381),(1444,9335043388883439091857),(1445,119311306784854),(1446,972895731106570390),(1447,2535571103424693533490597085741062),(1448,92918800089233),(1449,139104932839614),(1450,972894631594926228),(1451,6979706919),(1452,562985691710398496),(1453,1076417492459208774),(1454,999917878962176135),(1455,999917878962151559),(1456,1121518367436087431),(1457,70126147164364328817426564),(1458,76473118411324070242320516),(1459,90713736257586),(1461,81917643235378),(1462,139102718173394),(1463,16980304085),(1464,12282380454),(1465,307042379040186887254869377090),(1466,1031423832416919700),(1467,959382729979379844),(1468,990910679572709523),(1469,66527232049220),(1470,13503503107896598184001),(1471,140751515803838),(1472,138554371571901),(1473,999919528296767623),(1474,136904701575337),(1475,83016819294246),(1476,562985691106394148),(1477,999919528296767638),(1478,9335178522162772115504),(1479,35738154827793),(1480,752158319288533062),(1481,16980582616),(1482,1040432131183288470),(1483,117110136520868),(1484,97311141642300),(1485,1022438075987951764),(1486,544996034964373574),(1488,981901280825409620),(1489,69823657410009289765077124),(1490,116558232862804),(1491,170161456337575601869779096912309474443270),(1492,71335183677961894102401192),(1493,88859885128367218314625047),(1494,1040457421293019305),(1495,57180846399558),(1496,563017030610559046),(1497,15089819494550180372486),(1498,959366236768223379),(1499,1116974630197821560),(1500,1044935730676441223),(1501,7231862348606625349765),(1502,1121524411662123108),(1503,12752183462),(1504,118757189025927),(1505,972894631594852499),(1506,1117010369560363156),(1507,8449626711987856973988),(1508,1837536825943253050),(1509,563000534513369133),(1510,16040902799),(1511,1135012671898681519),(1512,1153027620096802978),(1513,1035920832222511120),(1515,17181450428),(1516,13355786344),(1517,68725315903508),(1518,70126220951341722831732870),(1519,136903760986196),(1520,136349442162808),(1521,30830043577577798159613956),(1522,1153027620096778402),(1523,1130524467044843668),(1524,125906229543045),(1525,1747451633954234372),(1526,140754200338601),(1527,16980582632),(1528,1071983720276615337),(1529,792726454291169425),(1530,792726454156722215),(1531,118758598426769),(1532,57179302404103),(1533,100616656552071),(1534,136904567357609),(1535,1031430430090764457),(1536,139101174309026),(1537,1139548151658061841),(1538,119989097627488584571437060),(1539,130306356584580),(1540,1810526),(1541,1130525566690705558),(1542,8781650096413811916950),(1543,57180443762756),(1544,83020040822866),(1545,130306893258900),(1546,118211661512887),(1547,16711852225),(1548,69521425955105635424190598),(1550,8560329705974398263431),(1551,14610298740171107565634),(1552,2072769),(1553,2150158272886700103058918511525892),(1554,1117010369560518789),(1555,14905446628856040955950),(1556,563000534983155748),(1557,57179772289032),(1558,1463728156904374316),(1559,1071984270166999175),(1560,1153043561941581974),(1561,2251609940426824538008949281472556),(1562,563009333223759925),(1563,71939609680763667063554182),(1565,14496718984),(1567,423386199232012307),(1568,468408449798365206),(1569,2535571103424878000936832075251758),(1570,68726725271643),(1571,57181517570116),(1572,549493036447842323),(1573,11342602385),(1574,68726724976693),(1575,11342626949),(1576,14295416968),(1578,122058542735495),(1579,57177826238501),(1581,35738289143853),(1582,68723839320109),(1583,60480119250989),(1584,7382827053),(1585,2150158270771006118245676664365100),(1587,32040297616812779986280454),(1588,90718098726997),(1591,8117540287059636330629),(1593,118757189099655),(1594,1117010369560617110),(1595,103364428988509),(1596,2150170652891555898194182166396972),(1598,119687567144360528807575596),(1599,57178967089189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722149,get4 s2722149 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722149 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2176458899d0411 0x21644cec2370375 0x71416049ef850a 0x291605f81549403) (w 0x16e0b8805b02dd 0x16a543c1391611 0x55202dca87065a 0x23400a4acd950e)) (q (w 0xffc139809295b3 0xcb4566815106c6 0x30c0b743ff950e 0x14608180508187) (w 0x792194c32f0651 0x308a197c1bf00e6 0x2b361b88a878712 0xf1a028c01d00a1))) (q (q (w 0x2c261d484670092 0xf2a5a0c2150535 0x18bc1044b6992ce 0x148405f4b9f90be) (w 0x34c31684a6817f 0x2f56224844501a2 0x6cc0e285130f7d 0x1eda289c55b0ab2)) (q (w 0x1efc5d68887910e 0x156c2ac85570e3e 0x1eda60dc0310e72 0x1c7c3df8387047a) (w 0xc439c855b0ab2 0x33c5ba4c238702 0x308c53b84490f6e 0x156c2ae85ad04f6)))) (q (q (q (w 0xc43a884290e72 0x306c4b782c494ef 0x9f43b2851304f6 0x156c214855d0b5a) (w 0xc6018873914ee 0x233c289c2670a41 0x229437a436d86da 0xa0c46148cf830a)) (q (w 0x14a2141c2a91222 0x29de2a4896f97ba 0x14a2141c2870505 0xcc0224b7592f2) (w 0x130c32f45078a0e 0x279427a465f819e 0xd041604bdd8f7a 0x2d4432286d88683))) (q (q (w 0x2bbe0128aee9837 0x308e46181bd0681 0x306a61cc0cf0505 0x1d5a60dc0cf0216) (w 0x30e460d48f191e2 0x197e06788cf0cbe 0xc3260dc8a70f75 0x33c14382a90616)) (q (w 0x1d0c310836c861b 0x30e6261892286db 0x197c186836d0ea9 0xc3601880cf119e) (w 0x308a1b6c4c31379 0x233c141465f850e 0x16ec0de88d28507 0x217c1bf837d0582))))) (q (q (q (q (w 0x197c47281990236 0x197e07880df050e 0x197c40bc345102d 0x23940cc89028cbf) (w 0x26ec16281871186 0xa0e14382830cbe 0x54232fcbcd02e1 0x12ac22348cf8116)) (q (w 0x170c30e87571207 0x1d5421489870a96 0xa0e141830d0062 0x2462186c5490b85) (w 0x4243ca4987833a 0x20f41ff4c238206 0x17ba1ffc30b0fc2 0x234c50347e18942))) (q (q (w 0x133c3a3483d8412 0x30966128c22940f 0xc422d844118ea 0x28a60388a28987b) (w 0x8224c9c3191325 0x223415389a51232 0xa9e0f581ef0486 0xaba629c0fb150d)) (q (w 0x40c36742bb8576 0x319626187d098b3 0x31ae2a4858f0779 0x39c15782e7104d) (w 0x20f6461883c98db 0x1b2a634cc6918d9 0x230a636c07900e6 0x31c615789a918d6)))) (q (q (q (w 0x20f463584e317b9 0x1f14638818d0332 0x279439280e7188e 0x2f7661e8c6909d6) (w 0x160a634c1030d81 0x152c281850107f2 0x130c0bb84dc98e3 0x914134861b0dca)) (q (w 0x16fc0f74c758492 0x93c12581330c2a 0xcbc360807903ca 0x16cc185877518ea) (w 0x230c155828b0956 0x31c4073899b055e 0x39c15789a9062a 0xb4643b82d0865f))) (q (q (w 0x4a2638cadf18d1 0xb460738c7105a2 0xb443ba862106d5 0xcbc0d0819f0956) (w 0x2f7461e80e71336 0xcbe603850085a3 0xdae07388c3055d 0x31b40f781eb0486)) (q (w 0x1ef42a581a1084a 0x30f45ee82d10e4a 0xaee4cd82ba85a3 0x267c1e184c518a5) (w 0x123c1d387d10faa 0x160454747d58852 0x66418c85818ca6 0x314e07c88e697bb)))))) (q (q (q (q (q (w 0xb4461e8bdd1325 0x68443182a697bb 0x1cc1bf8b64854f 0x68421282a700f2) (w 0x30f42208bdd0a96 0x9a40f342d185a2 0x12ac3854b658382 0x14040208c0697bb)) (q (w 0x6641044c078a06 0x30f615482af0512 0x9bc5144c719186 0x31d631087769453) (w 0x1b7a621c56f1885 0x2f743a64c7b8206 0x3206168875705a2 0x12ac641c4290889))) (q (q (w 0x321e60f84da990b 0x201c07d80fd0c5a 0x2892644c4ab0e9e 0x32245908b150b0a) (w 0x32141c083830712 0x1d5c14187411582 0xc416887551902 0xc3447188f68507)) (q (w 0xc43aa82830c3a 0x2fba640c2d10e9a 0xc43aa8c810a96 0x1112141c2d10506) (w 0xc4c3a142d194d6 0x32062c9861a94d7 0x822644c39b1111 0x135c5034c8b8512)))) (q (q (q (w 0x112414b84f4940f 0xe1c2f04c8d8b5a 0x323e14182f10ad2 0x186a50dc1091435) (w 0xb1a648c173179a 0x2fc60e28bf10c16 0x7a60ce89d903d1 0x29da4ecc1370f29)) (q (w 0xbc43c44c93838a 0x31660848c58992b 0x209a64bc38111fd 0xea42aa482785e2) (w 0x9f44a480d108ce 0x12ac5608c8f0ec2 0x10a414182f101f2 0x1fda64dc10b1933))) (q (q (w 0x7145ca82c70c16 0x327643b86e4972b 0x323c4a480cf16a2 0x326c255828305e2) (w 0x327e4bc837a9937 0x23da5cac5491729 0x2e54650c7c5074e 0xda464d87bd0216)) (q (w 0x2ecc60786f69947 0xe1c2478449181f 0xa0c3b587970852 0x1ef46518429114e) (w 0x1e44454c9b9936 0x14041bc888b87f2 0x22b42db828f0a06 0x22f40ce88231947))))) (q (q (q (q (w 0x326c085854b10da 0x74a652c2b106d2 0x7bc0f581d38486 0x68c40386d0994f) (w 0x3e40848103194e 0x23cc1e988889953 0x2c1c0d181090206 0x218c6548cab89d2)) (q (w 0x326c2a585c7024a 0x1b6a654cca506d2 0x20040678b5110ee 0x10fc59b4cad8956) (w 0x5bc064813b026e 0x2c8430486030c16 0x32c643b86e6995f 0x9f440380fd0aa9))) (q (q (w 0xa0c178894901a2 0x33c5a88cb10956 0x12ac14182f11292 0x11046568caf0aab) (w 0xa0c275829508b6 0xda46528ca91582 0x32ac3e24ca99936 0x10a42e381251822)) (q (w 0x1f52608c7250a96 0x110465747978f2e 0x326c608829508b6 0x32a41418ca506d2) (w 0xda43cb87c486d3 0xda66548ca50ed6 0x1e5e522815d02a9 0x2f523eac4e9160d)))) (q (q (q (w 0x11046124b07950e 0x28d25eac03108b6 0x24bc5e24c11846e 0x12ac214845b0882) (w 0x24be0188bd50f9e 0x256c0d187d5194d 0x1b2403c88750b7e 0x10a408581090206)) (q (w 0x26ca3eac77f0956 0x6cc2d9861b0b0a 0xd1440e882318ea 0x32bc464495b972a) (w 0x1a440383cb0eee 0x116c22080cf0252 0x256c5ed8283052a 0x1dd2403cb350986))) (q (q (w 0x66c45388251946 0x208c17d828f0d92 0x10a437e88bd068a 0x256e3bf84ab0062) (w 0x10a426384c5160d 0x3ec255876d09b6 0x201c4ad875901fa 0x24bc3bf82830faa)) (q (w 0xda6497862106d2 0x18ba3b6c0e51845 0x7dc1ad462f867e 0x46c649435b917a) (w 0x1ed461c87d08fab 0x2fb42148bdd061a 0x1d82403c369125e 0x2fb464c48bd97da))))))) (q (q (q (q (q (q (w 0x2b0449783690aaa 0xda44978c8f117a 0x201c1b4892f061a 0x2f7441285c28aab) (w 0x155449783690062 0xc3465087bc8aab 0x201e1b4892f17da 0x144c44e45558aaa)) (q (w 0x14845f2451397ca 0x22f63378c1e904b 0x273a4adc2f51469 0x10a43e889b38986) (w 0x2ef42e14b078e22 0x24bc5ee8555160e 0x24bc1b48bed06d2 0x155607c812886d3))) (q (q (w 0x1aa21b4c369100d 0x1cc5db492f836e 0x21d46118131178a 0xc422d84410912) (w 0x2a1c6078444960f 0x34426284c70852 0x2a1e1418429091e 0xa7414f82ef032d)) (q (w 0x9bc1348208976f 0x2f962ef881a97ab 0x1aa2331c6630c79 0x293a607c3210646) (w 0xd1c4954a4f8642 0xd1c30b4c258b1e 0x20a261cc5fd1162 0x42c1ad4c758af6)))) (q (q (q (w 0x2c1c30e836886b7 0x316407288fa991f 0x1b22649c07b0df2 0x292264cc1030212) (w 0x17241684c9b8702 0x10a41c384e5191a 0xc3438a835a85a3 0x32341868762991b)) (q (w 0x2fb4388835a991b 0x1d821adcc8d05a2 0x32341ad8bed05a2 0x323c1b48b070506) (w 0x133c26b884486b7 0x328645885fc991b 0xe1c369c8b10da5 0x4dc62786d09947))) (q (q (w 0x1dbc200815302be 0x2ba0afcadf0bf2 0x12fc0a78cb10842 0x954124815f0942) (w 0x16045a9892b09ae 0x1c5465181f7068e 0x2be27585d3061a 0x33c0578bbd17dd)) (q (w 0x2fbc0ed8bbc815f 0xda45838c8f015e 0x2b0454387d0815f 0x2be1ad80af0852) (w 0x2bc22388410539 0x323c1ad827d0852 0x2be1b485d30506 0x326064813715b9))))) (q (q (q (q (w 0xb4438883010ee9 0x57e1418c8f17da 0x57c3bb87150601 0x16020afcc8f061a) (w 0x926414886f043e 0x15ec2a2871517a1 0x170c18988290492 0x740c48adc8493)) (q (w 0x174c25b8367065a 0x153c0be84f9101a 0x142418985c31052 0x57c22d84410492) (w 0x185420d8a0282fb 0x5f439542498ba6 0x28b4552417d82be 0x57c498817c86b7))) (q (q (w 0x5f606082c482bf 0xd1c4468c7511f1 0x87c19643699406 0x87e437882906ce) (w 0x1de4311871b0626 0x20442e1415f82be 0x57e0af852f0bbe 0x1cf220dc09b0411)) (q (w 0x13e60af8031160e 0x57c39083010e79 0x20cc0f6484197ca 0x163c576486390c6) (w 0x24c62c7852690df 0x13e6420854309f1 0xc2420c5430061 0xcb44374a038a76)))) (q (q (q (w 0x1ed2188c8d50622 0x14e43e1486f8a6e 0x82401d893091ab 0x24c629d87768077) (w 0x57c27c88410ef9 0x4ec048874682bf 0x822048c15502b2 0x88428041418282)) (q (w 0xcfc3b344f99752 0xb4629a82d0867f 0x24aa115c22b02a1 0x42c09847678b2a) (w 0x15ec42f81409257 0x133c3fa41418bfe 0x2a1e007835a945b 0x12842fe8c251161))) (q (q (w 0x2a962e986f109b6 0x10a455287d10e6d 0x16341688736954b 0x12dc2bd87f50e6a) (w 0x22c44ca8653151e 0x2bd45a9825311f2 0x1bc42e98aa50986 0x194e1f9876e85a3)) (q (w 0x17e2124c2490ecd 0x187416846538ca6 0x163c4bf42d18e4e 0x281c2c6893c8ecf) (w 0x174c25b84bf0e8e 0x2b762c38c32954b 0xd1408587531279 0x245607289148ea7)))))) (q (q (q (q (q (w 0x5525a9c2d10e79 0x127421f4ba98eda 0xa3445b82e50196 0x26c12a8c368197) (w 0x3a45d2449d813e 0x271e26589c6974b 0x2fa24b0c48312c1 0x42c62c4bbd850e)) (q (w 0x23d626b88f497a3 0x22124e1c53f1385 0x266c638437586ea 0x2f9654c8c3c910b) (w 0x2219dc99b0675 0x155c621400986ee 0x2b762ac8adc86ef 0x1c62126c24d0939))) (q (q (w 0xc64593449d836a 0x27be00389ee8e33 0x1ee202dc01900b5 0x4c47d437186e2) (w 0x23ee18c883a8f73 0x13f459e800f157d 0x16cc2ff85b908ae 0x3d415784bd0552)) (q (w 0x14d439144fd8632 0x262ad80088e47 0x1832028c0d900a1 0x42c649460d80de) (w 0x5064588140957f 0x25ea1b8ca0b06e1 0x155c5a7453d8a7a 0x282e2a28bee92f7)))) (q (q (q (w 0xda2593c1db0e6a 0x76c39a87d10986 0x2c9c30e87370de2 0x822168c2d10852) (w 0x5042d785d7130e 0x14bc3db80ae8baf 0x76c30e8bef17da 0x326c2244b2782be)) (q (w 0xb4659382d0967b 0x322593c4291679 0x16cc16440c98276 0x1d9c55285d6967b) (w 0x14bc390853f0f76 0xb445a98b0711aa 0x63459388d48baf 0x1eec13e8b07053e))) (q (q (w 0x1bcc27f48d585a2 0x29f40aa46f38af2 0x253c611858d01ca 0xc1c3798a070c5e) (w 0x13a44c380c90076 0x2352379c5d30e42 0x1da45a9875503b6 0x1cf20edc2d10bae)) (q (w 0xa543e3853f0506 0x217c4da8b9e8baf 0xa9c45587c091ab 0x13a40d082a7847a) (w 0x1f0c27482a68f83 0x2c1c0d0852f0a72 0x11042eb87bb0e7a 0x20a20edc2d103b6))))) (q (q (q (q (w 0x1b142c542a7943e 0x1eec3e087c285a3 0x175e297853f0a72 0x5aa362c13b02dd) (w 0xc144bb47c1828a 0x20a411282ae92ef 0x8964cd888d0412 0x153a1b4c61d06d1)) (q (w 0x8964bb8225184a 0x1cdc1b484c31621 0x1bc42e182250a8a 0x2d4c0ed80cf0c3a) (w 0x14b44b189e283b7 0x8240e4858f0592 0x32e42f84e90196 0x89626b83471901))) (q (q (w 0x1cf21b4c0750255 0x16341de41db83b6 0x290a2a7c4e90a8a 0xa345ea482989ae) (w 0x155c2ad888692ef 0x14bc2a580af110f 0x57e0af81db17de 0x26d6130825b0cfd)) (q (w 0x32a4f1c88d17c9 0xec18386f3051a 0x1c84220845b0ba6 0x14e43e184e9130e) (w 0x2c1c297853f0f76 0x11042eb815f03b6 0x21040af81db160e 0x57e29d874e8197)))) (q (q (q (w 0x21ba0edc0e71109 0xa3401d43078a82 0x71442f82c10b6e 0x1bce0bb86e48baf) (w 0x293a437c10918f5 0x10dc42b4a1f8d2e 0xa8c0c9872e90af 0x45436f42a38ba2)) (q (w 0x38421b88508ba3 0x2036188880c8e5f 0x822428c61f0e55 0x3cc0ac4a7d8392) (w 0x2640b94aa58102 0x5cc20780b0960f 0x9141044b278132 0x2d3e2a48bee848b))) (q (q (w 0x1ee25a9c6230619 0x68c49b47b980ee 0xdec3ad4b9f89d2 0x309c1514be586fe) (w 0x5260a480aa8547 0x64c383838b1095 0x10bc4e186a09097 0x2e324d5c4651356)) (q (w 0xa725c6c2e706a2 0x3844a14be984fe 0xae402984689867 0x12f4650405381fa) (w 0x6c00f8378987b 0x310e1cc839307c6 0xf2c1e483850ac9 0x316634883908acb)))))))) (q (q (q (q (q (q (q (w 0x56404081370d8d 0x10d424f4c7182aa 0x170a24fc4bd0baa 0x30f22eac549172a) (w 0x95a5cac5d3184a 0x7041348097068e 0x226a612cb490b1e 0x15fc1044c3d84fa)) (q (w 0x62c53b86f098eb 0x24f263dc019030e 0x191c06b4c818b0a 0xa6a313cac10c4e) (w 0x30fa647c6270056 0x10c42324c3f8862 0x309207fc62701fe 0x4143744c93897a))) (q (q (w 0x14b420e80668dd3 0x2540564c9b876e 0x9f464787889943 0x25ce2b38972991f) (w 0x1f42651c4350b75 0x2fb439345ab8b56 0x174c1a38994994b 0x32a644d8528932b)) (q (w 0x107a655c7230eed 0xedc29643c18782 0x267a2c8c5910396 0xc7c1ae4cad884e) (w 0x14e439b435d91ce 0x28b626b8a2c995f 0x5aa658c06f0dbd 0x164c30c42d985b2)))) (q (q (q (w 0x1cdc1d387d29967 0x1bc40748b95196b 0x130c2b387f8972b 0x1bc45ca87ff132a) (w 0x1ffe16588368ff3 0x189a4cac31914d5 0x86c13a4a6b987e 0x2e5608589d684eb)) (q (w 0x1bd265bc1cd0581 0x12f43fc4a999532 0x16443fa47f98a86 0x1f642d88a368b23) (w 0x12f407486fb02b2 0x1fe265cc313146f 0x98452747f990a2 0x1cda428c35906aa))) (q (q (w 0x1a44d34cbb8b1a 0x149412189531736 0x1cdc2c78a6f044a 0x25c074839f074e) (w 0x1cdc07c8cac997b 0xe04551817308ae 0x32f43e983c30986 0x22c41a380970aa6)) (q (w 0x12f437880e9167e 0x16f42e98c030dae 0x12c22a9cae90ff2 0x298e531869d8d3a) (w 0x1f62574c06f0251 0x7f259fc4bd0df6 0x202a0fec373187e 0x119a1b9c587075a))))) (q (q (q (q (w 0x2c2c104480b8862 0x2a8c2b3857b0b32 0x2a8c39b4b0b8ba6 0x1b5c1d380e91692) (w 0x174c1f383c30de2 0x15645b94cad8942 0x177c2708cad0d3a 0x131c2628ac10196)) (q (w 0x174c60184df0986 0x32b63fc855309d6 0x254c22b807516ed 0x133c0e582431886) (w 0x13a4551896d044a 0x1f4c1cf83a70e6e 0x7dc10080970ba6 0x1b5c25e80e91692))) (q (q (w 0x32b40bb85530de2 0x109c5a341cb8ff2 0x3e4084899f0d6e 0xd1c55181730e6e) (w 0x1b5c0288b49012e 0x3a425e85d30de2 0x32b40bb81cb0986 0x72e2a187f90aa6)) (q (w 0x2d222a9c0ed0dbd 0xe844d547f981d2 0xa7417389fa9357 0x2bbc31349fb84fa) (w 0x27ec38c874295df 0x3a43e983a915de 0x136c2508c3f0196 0x2e324fdc1cb1972)))) (q (q (q (w 0x136c25087890ba6 0x1b6461288e2968f 0x2d1c5bbc7190dea 0x32c3e983a915de) (w 0x72c26d84a1187e 0x3a426f89fb02ee 0x313c42d86c893f7 0x1d640748bfb0216)) (q (w 0x2fee55f8b5090b7 0x42c3748c4f0041 0x2b7c5fd86db0dce 0xe9c0bb84db0942) (w 0x136c25081cb0fa6 0x72c4fd885b01d2 0xea42dc4df1972 0x4e42748547130e))) (q (q (w 0xb9c1d381550eee 0x12f407487890fa6 0x14c61086fd15de 0x216c61f80cb04fa) (w 0x313c36f403b8396 0x2b7c25e87971866 0x26545a18a990e86 0x216c065803b0d12)) (q (w 0x2bbc5a3403b8396 0x30fc065827d00a6 0x1f4a0aac4df0076 0x1a2426d84a116ee) (w 0x137c01d817702aa 0x1b9a01dc1cb0196 0x1fc3ac415597f6 0x1f4c1cf83a7163a)))))) (q (q (q (q (q (w 0x216c26d84a101d2 0x1b6a03fc1cb0076 0x3a437c87631926 0x1e5c5d681548f2f) (w 0x3a43e9839f074e 0x1fc0bb84db0942 0x216c0e5803b09be 0x61c5f980208077)) (q (w 0x740098019030a 0x1fe07d8c048043 0x1dda0aac04b0c59 0x299445884e51546) (w 0x32c2ef869d167e 0x174c3ba86fd0ef2 0x2b0465c80e909c2 0xec26284c70986))) (q (q (w 0x20fe536883e8f2f 0x216e2ac87230f7d 0xae4191832118cd 0x2c2423089878ffa) (w 0xe142d384e50786 0x131c346869d14ca 0x27ee270827d098a 0x324c1e183a70f69)) (q (w 0x1a7437280e907ce 0x177c4fd87111806 0x131c56081cb0196 0x13842e9803b098a) (w 0x293a4fdca2b0f2e 0x98403682b70c82 0xf0c2cf848f08c2 0xfac4e180270b52)))) (q (q (q (w 0x1a746158a65070a 0x2b0406585df14c6 0x28ac27084c5098e 0x174c01d87971806) (w 0x298e27e874c8f2f 0xe423cbc9fb0f2e 0x27ee1e483c30052 0x11841d389f50571)) (q (w 0x1a4c35e8b7313f6 0x13142638c1f0cf6 0x13a42a385289533 0xe9c15c87770366) (w 0x30841e1839f08c2 0x156454c4b0987ce 0x177c2708b0916e6 0x13142638ac10196))) (q (q (w 0xc8433a4b0989d6 0xe9c2c587fd0d7a 0xf0c12d826108c2 0xfac1f385990b3e) (w 0x28ac13e84c71532 0x32c2ef84eb09c2 0x1e5c13e8b091582 0x195a584c1cb0076)) (q (w 0xe641bc83bb1932 0x278c4478aa3044a 0x3bc21285d30576 0xeee3a186fd0342) (w 0x1a741f38b770785 0x2b0406585df0d12 0x300c51584e10942 0x1e5c584883f0776))))) (q (q (q (q (w 0x131c262845b0986 0x195e2e981cb0076 0x1c1630f87050601 0x2efc2c289291955) (w 0x1c143ac8345127a 0x130c0e585d30f9a 0x22f443c47978076 0x13942c483c914ca)) (q (w 0x1f361d38723124e 0x216c3e687530ec5 0x1b6a3e6c4c31582 0x32043fcc6f90ff2) (w 0x12842e9856b0b32 0x1f34551869d09c2 0x130c56080cb0bbe 0x195c01d84c5098e))) (q (q (w 0x28ac27085d31806 0x1f3432c87608f9b 0x1e5c01d84c30396 0x307a32cc5d30cae) (w 0xf9c3e6c9fb0d26 0x2b3c3ac485b8786 0x2a8c3fc47058e0a 0xe9c56785d30ec6)) (q (w 0x138451584a110b6 0x2b0406587051806 0xec26185d309d6 0x195e0e586570cb2) (w 0x307c316807f1015 0x81c1e1838b070a 0x1c546004659874e 0x281433d47058eee)))) (q (q (q (w 0x6ec30d866d0b0a 0xae415b8237063e 0x28ac26184610752 0x27bc0aa82b89017) (w 0xe1460f866f00fe 0x202c1e183c90716 0x131c5608a2b0cb2 0x9f401d85d3098a)) (q (w 0x9a40a488f482ab 0x1ec5a4880f012e 0x12f4074849f167e 0x1dd41f281770dca) (w 0x1edc3888c011532 0x32c2ef827d02aa 0xec2618ac10396 0x1c120a4c5d30cae))) (q (q (w 0x3bc32c89e31546 0x1dd43a186fd0ef2 0x20fc2e984c31582 0x5560e5803b0292) (w 0xe2c1e5802709e9 0xea4405862d0b52 0x24ca27ac66f13de 0x1fc025c48f0096)) (q (w 0xf0c1e4838b00da 0x123e560863f09ea 0x1afc60f856b16f9 0x2b045158659091e) (w 0xec2e984c5098e 0x298c0aa865702ee 0x10c441041498292 0xe9c103862702ab))))))) (q (q (q (q (q (q (w 0x18f40aa862a891f 0x167c052815580da 0xa45158a9907d2 0xe9c10383c30792) (w 0x195c56080cb0bbe 0x9f40a484eb0076 0xe7c2308ca889eb 0x13fc0c28b0a8b53)) (q (w 0x16a41e183811492 0x1c142d4c4e90a8e 0xec26181cb09ea 0x2eda27ac27d0292) (w 0xa4247806d0cc6 0xe9c10383c30792 0x3e444d448f84fa 0x9a42c98b2704ae))) (q (q (w 0x2d245698347012e 0x12f4074849f07ca 0x1b9c3df8bd31532 0x2b0406585df0e2a) (w 0x5dc24785a90986 0x72c065827d09ea 0x13ac01d86570986 0xa40aa448f8292)) (q (w 0xe9c10383c30792 0x30943a741559582 0x12f438c86f50db2 0xeec0bb868902aa) (w 0x116c0a4848f107e 0x195c26181cb0196 0x42c5f841498076 0x1e5c05c8753148e)))) (q (q (q (w 0xec26181cb0bbe 0x254a05cc5d30292 0x1a3a1ddc59304aa 0x2b3c36d87f9157e) (w 0x72c05c8177097a 0x52432b803b0986 0x1a7c61388508077 0x169c22e85108173)) (q (w 0xee2a1803a8293 0x10841f983ef09fd 0x117621a89068397 0x265a247ca17133d) (w 0xacc28b44f58986 0xd8a159c3a711ce 0x2504293451184e6 0x26ac23445a98a4a))) (q (q (w 0x13e62fa84f88c7f 0x189a2fac06f1565 0xec39e4657816e 0x267c2c281488d1f) (w 0x52623484c315ea 0x11640998b0115c5 0x121c25e80e90e5e 0xba414d468f8d1e)) (q (w 0x2f8c33681930cea 0xadc07e868d0376 0x64e13e88af10b2 0x93c29184170b29) (w 0x18642d88b3d08fe 0x14fc53c41bb8c2e 0x105e24c84c0849f 0x170a24cc5431455))))) (q (q (q (q (w 0x16563fb82c70c16 0x44c3b285d50e71 0x1f1a373c7ad0eca 0x1b9e3df86e70932) (w 0x28aa28cc1b30a31 0x12145c947058a6e 0x1cbc38287c68e5f 0x21941cf85188e0b)) (q (w 0x44c2ad855908fa 0x12ac507451989aa 0x1f2c28c84830f42 0x1eb43b286e70e0a) (w 0x1d4444c87788a33 0x1c16213847e8dcf 0x156e2ad85591739 0x2b0431684a70c4d))) (q (q (w 0x11ec26983be894f 0x149403281ce8e5f 0x14d453040658a4e 0x15923cbc387039f) (w 0x1dca2b2c3c90742 0x115a3fbc7710076 0x62c2dd47f9934e 0x32c3a5480b8312)) (q (w 0x13ec0d848218e92 0x1cc227dc1ed03ca 0x32c363483f8076 0x32c39948658076) (w 0x14b40c38a7c911f 0x2624386490789d2 0x223e44787309267 0xefa4a0c0cb0e11)))) (q (q (q (w 0x10824d3c40d0036 0x174c26049ab8822 0x12d422e49e38bb2 0x285e29c8c4688bb) (w 0x291e2c683b30a49 0x1d443a582830d11 0x298e2e985fe9493 0xf3a07fca6b01fd)) (q (w 0xdf423b4a65894a 0xbdc2f44a6b86f6 0x32c3ae42f78bde 0xc43b94a7d8ebe) (w 0x19fc35d85769533 0xb9c34482a88aef 0x151428146bb852a 0x17342e583769567))) (q (q (w 0x70c62786c6959f 0x20744ee828f0e62 0x2aec41b4ad38216 0x22b403c8be495c7) (w 0x1ba637481c503d6 0x2bd60c3818b0a51 0x2c2626884cb1485 0x2c2e3a5803b1041)) (q (w 0x14b2593c0cb0e19 0x225259ec18b030e 0x9e244ac1850312 0x7e40f38ca700f6) (w 0x7fc0c381850032 0x9e629f8b2a83cf 0x15a413c8b1f0041 0x2ff43884b1f8a7e)))))) (q (q (q (q (q (w 0x4c35b8485163e 0x2e4c392801d0032 0x14e42cf4b1f890a 0x9940104b478ad2) (w 0x152c3884b7384b2 0x2dcc2848b4703ce 0x2e4c4c487250de2 0x4c00e86c9090a)) (q (w 0x152429349898032 0x161437889890e2a 0x1b240c58187163e 0x262600e80190026) (w 0x92258fc54b0d6d 0x1e643924b478c3a 0x14240ff831f168e 0x18742e286c696ef))) (q (q (w 0x2ddc0fa87250196 0x79c297854b0d82 0x1b2415886f116e6 0x225436f89890e1a) (w 0x4c00c801d0a12 0x277436741e78e42 0x4c00c818903ce 0x6453b41e7803a)) (q (w 0x1c5435b818b030e 0x74390898903ce 0x1ada0f3c0190026 0x7d600c8013003a) (w 0xe7244ac4331015 0x2b1c378439d9886 0x6142ce83c904b2 0xe7c2c28543030e)))) (q (q (q (w 0x62c0c385290a4e 0x644b749898e2a 0x1ada563c18b030e 0x1a241564b778a8e) (w 0x62417382f10dea 0x8c41bb4b7d830a 0xd4c49e86cf056a 0x17242e5861b063e)) (q (w 0x29442f685ef0b4a 0x7443287250e06 0x118a118c0130032 0x318a5cec42f0916) (w 0x1bc42a386c10d72 0x14bc00c8013003a 0x27ea5dfc71b0e06 0x2efc23c8bd38ad2))) (q (q (w 0x1a4c0188b7d06a6 0x2e743818baf0d42 0x62c38a852d073e 0x2194392852f030e) (w 0x1c6c009801d0032 0xc845b886ce97e3 0x640098189003a 0x13642344bf3830e)) (q (w 0x2efc1ac817301f2 0x2ebc5f8831f17e6 0x105420c8231173a 0x62c0c3852d073e) (w 0x21943928b7d0e2a 0xc4009801d0032 0x1b244c484050a5e 0x30dc00c8013003a))))) (q (q (q (q (w 0x1c540c581870e1a 0x2dbc39242318032 0x22562e98894973b 0x740098b450d8d) (w 0x174c3124bbf8032 0x1c425f8c61b0c32 0x2efc1cf88f716ee 0x644c48715167a)) (q (w 0x8c61188013003a 0x1b242ce8b730de1 0x1614297801d0026 0x8c64c482310032) (w 0x2e5a3f0c7e108b1 0x14024c4c1850312 0x1c9259ec18b030a 0x7400c88650ad2))) (q (q (w 0x1fc5d54b738026 0x102c34f86a10ce2 0x168c2e5899f08c6 0x2dcc53085eb0716) (w 0x1c0c27287231576 0xc45be83a70e36 0x6443287250a76 0x160a5b9c013003a)) (q (w 0x1c4459e85030726 0x62c0c281f916e6 0x219429d80310d8e 0x2cf6009801d0032) (w 0x102c33b869113f5 0x172c5d7871f08c6 0x17ac2f785a10b46 0xc41d3871b0e06)))) (q (q (q (w 0x6443287250a76 0x14125b9c013003a 0x1c445b9856710fe 0x2df41d3818b030a) (w 0x2194392853b0062 0x7436481e70462 0x15325b9c0190026 0x1b2459e8b7309d6)) (q (w 0x16f400c8013003a 0x2cf60f382310a12 0x10cc089872f12c1 0x13bc3f0472f8906) (w 0x172440544ef8702 0x33c22984a10bda 0x120c2198b7d0f12 0x6400e80130d8e))) (q (q (w 0x1b1c39786cf173a 0x142400c801d0026 0x7436486cd0462 0x1bd2397c0190026) (w 0x74363872f1312 0x1bd2397c0190026 0x39c37a47e19336 0x15e428247e18fc2)) (q (w 0x132c26883e29017 0x142400c8c1892c3 0x2b742ce498987a2 0xba417784a304b2) (w 0x49c3c4844703ca 0x1c0c0c38185019e 0x15e437d499b8a76 0x3237dc4bf0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x3613e80d101a6 0xb9c17886fb0e49 0x6dc4cd800d0f12 0x11fc2d88427056a) (w 0x14243818989077e 0x1b3c13e872f0462 0xc7c0fa83e507a2 0x1f8449984d5021a)) (q (w 0x1b240f38b3d0d9a 0x262600c8013003a 0x135464883bf1815 0x7400986cd10d2) (w 0x6dc006499b8032 0x14244cd4b73915e 0x8c459e898907a2 0x1074606498983ce))) (q (q (w 0xefc4e3441d8832 0x5ca4cdc01907c6 0x25844cd841d883a 0x2dcc3c44961863e) (w 0x21a44b0872f0e06 0x1f8449986cf1312 0x8c42848b3d0d9a 0x64009801d03ce)) (q (w 0x2dce45483e29337 0x1c9205ec0d10179 0x1f844cd82f116e6 0x1b2459e86cd1312) (w 0x2dce00c8013003a 0x340018a59176d 0x18d445781b704a2 0x1bdc33c8665184e)))) (q (q (q (w 0x101438d867f0e06 0x1b3c13e8ac916e6 0xba417789330462 0x2cf439787e11336) (w 0x4c00e86c903ce 0x21a44b042518032 0x2cf4366898904a2 0x740f382310a12)) (q (w 0x111a0f3c0190026 0x134c20e4231885a 0x1b1220ec31f04a3 0xc7c20e83e3099a) (w 0x10ac1c6883687c7 0x107638d87030b4e 0x12ac37b868305f1 0xb34109841d088e))) (q (q (w 0x1c6c3818789053e 0x110c5b442f984fa 0x2bcc0b9441d819e 0x1a0e0ff80190142) (w 0x6dc1d587a30571 0x13840bc865b0c56 0x1c0c20e86830146 0x3441e8831f04fa)) (q (w 0xf9429d82f901a6 0x4c366886907c6 0x79c1a48019003a 0x645fb86b685f3) (w 0x2821d5c013003a 0x640b5816f09a6 0x18841b340a183fe 0x4b41d580a1028a))))) (q (q (q (q (w 0xc7c17c8721090a 0x6400e86cd03ce 0xf2217cc01310d2 0xd8c12c853912ea) (w 0xd9e0f3813100d2 0x1b021d5c53b0791 0x171c225854b070e 0x1c8457887250956)) (q (w 0x59423e839f0756 0x7400c814506ce 0x79c09880690026 0xd9c19c80a086cf) (w 0x6443481e70d9a 0x2bb2050c013003a 0x16144bd87250672 0x9642ce89f10f12))) (q (q (w 0x49c3ca81e50a76 0x61c0c280a1090a 0x79c36681b70e06 0x28600c8013003a) (w 0xdd43308a3d0c61 0xe241c18387032e 0x1e2414f8b690426 0x1e5429d83ab0a1a)) (q (w 0x4b4094848500d2 0x6dc13e871b0142 0x21a436686f1036a 0x28600e80190026) (w 0x28405182730041 0x22bc37881b7001a 0x2860f3870305f2 0x21a4050852b0d8d)))) (q (q (q (w 0x64009801d0d9a 0x4a403483aa8143 0x110400c83a7174a 0x110400c8ba48147) (w 0x28c3908487025a 0x121c57281e68147 0x10c44ad8ba685f3 0xe9c4cf84690b46)) (q (w 0xadc15c8207036a 0xbe43ca803b0e4a 0x1c0c00c8013003a 0x3e413e83490e36) (w 0x14bc0f380a10146 0xbe61d388ba8147 0x61c29d86f110c6 0x1c82102c1e7040a))) (q (q (w 0x79c0518205182e 0x2fb438840a38142 0x79c25586210e16 0x1b02102c0cb0e4a) (w 0x8140fa4367912e 0x1c8405187090142 0x28405187091406 0x28e20683be8143)) (q (w 0x1b3c1988bd1058d 0x64009801d0142 0x2863f081e7030e 0x2fb436085351169) (w 0x18842e287090de2 0xe8c00c8013003a 0x2062102c1e70142 0x6140f282590b0e)))))) (q (q (q (q (q (w 0xeac03486b7030e 0x4c00e82050f2a 0x28605083a30032 0x8160c581851009) (w 0x1ab21d5c5010b06 0x79a1f1c71b0e06 0x205c367441d8692 0x143600c8013003a)) (q (w 0x18fa295c6850a59 0x250231fc71b0e06 0x116c63d465b8d1e 0x1a3c53b87208d07) (w 0x64009801d10ca 0x1a1622d818b030e 0x1c543428a2f0e49 0x169c36383a70716))) (q (q (w 0x11943f184690c7e 0x64009801d0a7e 0x25142a788ca88cb 0x1b420c3c1870032) (w 0x4c00e8187132e 0x1194388845b0032 0x6140fc83aa830f 0x1c545bb81f98316)) (q (w 0x7400985df132e 0xeae23287110032 0x1e541d588650e49 0x64009801d030e) (w 0x1c845a9865a830f 0x64009801d10ca 0x28434187148757 0x294425856488cb)))) (q (q (q (w 0x7d453680210dbe 0x1b042b4859f04b2 0xc4363871b0e06 0x6400e80130a86) (w 0x1e2413e87168043 0x1f4c36f845f0012 0x2e9401084eb0fda 0x128425684a515de)) (q (w 0xc436384df09b6 0x1c9423287950a86 0x3ec05087150756 0x62400e818701fa) (w 0x107437e80190026 0x2e9422940098a1a 0x10cc24184db0942 0x4c00486cd0d8e))) (q (q (w 0xada004c019003a 0x1c92010c2b91822 0x4d625084ab026a 0x107437e800909b6) (w 0x7458f81f88013 0x1bc20c3c0190026 0x61e0c3862317da 0x23620c4c48115c9)) (q (w 0x186c33d85c9095a 0x19642c583390d7a 0x107437e871b0e06 0x161462284c30a1a) (w 0x166411a80090816 0x7d62b4853f0b3e 0x740fa84830d99 0x1ab222fc0190026))))) (q (q (q (q (w 0x11dc1cf83c3070a 0x117c0fa86cd0866 0x15a462285990816 0x4c00e86c10a7e) (w 0x130c38d87030032 0x1c520fac7250012 0x4c00e80a116ee 0x7d60fa81f90032)) (q (w 0xeac3908339168d 0x7fc44a870d0076 0x7d620e86fd03ea 0x7e60fa824f0e11) (w 0x7e43928a1d164d 0x74360841d0dfa 0x7d438480190026 0x107409a86fc83f3))) (q (q (w 0x1c9209ac1f50e12 0x107437e800907ba 0xe0c2b787e683ff 0xeac01883e28757) (w 0x25cc2cc43ab8a86 0x62c0c2840b080e 0x1e542a181f90012 0xf7600c801d0026)) (q (w 0xeac62289731425 0x743ca81ff07ba 0x62c0c280190026 0x7e40fa87090012) (w 0x107437e8187026a 0xfbc059400983f2 0x11fa00cc39b07f6 0x222209ac86909aa)))) (q (q (q (w 0x15bc2f44187963e 0xdf41bd81348317 0xf2a09ac00908b6 0x120422a41f5961a) (w 0x7fe043815083f3 0x259417a819111bd 0xf7619c85108757 0x1ada1f1c9c103a1)) (q (w 0x14fc368880f047a 0xf641bc83df0a72 0x222220ec00907a6 0x2684363445f8a96) (w 0x107414a86b50506 0x4d453d837906fa 0x241ef83d307b2 0x15a458a880e883b))) (q (q (w 0x107435b44658ace 0xde41bf8186883b 0xf6409a8a7b0196 0xd9c00483df07a6) (w 0x29ec06586cb0a72 0xf7c1e983d9026a 0xa642f041878012 0x14fc1c38b2909ee)) (q (w 0x1194214841d0dbe 0x32c36581870da2 0xf641e9813514f6 0xd9e00483df06f2) (w 0xd9c40785451111 0xde41bf81870da2 0xf6409a8a7b0196 0x61e00483df07a6))))))) (q (q (q (q (q (q (w 0x25421b3c2191359 0x2e9422a441d8a92 0x61c363837d090e 0x136a0c3c00906f2) (w 0x1b4222ac4a5098a 0x1a4c4fd83a716ee 0x203c2b78c1f1112 0xdfc46c85e909b6)) (q (w 0xc41bc836f0d6a 0x29ec43286cb0a86 0xf7c1e983d9026a 0x11960c387950012) (w 0x11942508ba508ad 0xc4363837d06f2 0xf6409a8a7b0a86 0x1e5400483df07a6))) (q (q (w 0x2d9c2824465830e 0x17bc2b38569101e 0x11942d2837906fe 0x61c3ca88650d96) (w 0xf4c1ec813514f6 0x60a286c00907be 0xbc42cf8a2104b2 0x150c28682e70bc6)) (q (w 0x1e5443286cb08ca 0xf6409a8a7b030e 0x60e00483df07a6 0x293411a835105ed) (w 0xbde2f185990b3e 0x8bc28281a71079 0x159c2b48acf101e 0x136c26382f70bde)))) (q (q (q (w 0xdfc0c186df09c2 0x150c1bc836f0d6a 0x1e5443286cb08ca 0xf6409a8a7b030e) (w 0x60e00483df07a6 0x150c01886c71122 0x4d453d81870f2a 0xdf41ef83d307b2)) (q (w 0x1b7c5b5800906f2 0x60c25085e514e6 0xc436384650b4a 0x1e5443285430d96) (w 0xdf409a8a7b030e 0xf7c1bc83d907a6 0x168c23341838012 0xbde14389b6830f))) (q (q (w 0xdbe5da843705c5 0x229a1bfc5d91945 0x65a1ecc5e90b46 0x9fc14d829d01a6) (w 0x3ac36643df85d2 0x43c36640eb81b6 0x3bc1544465820a 0x1cc03c86cc8a1b)) (q (w 0x13941c68ab88a23 0x27bc45e8c3e871b 0x77e0ef84448acb 0x12142e381e1025d) (w 0x2cc20980aa8bc7 0x7e621981f88bcb 0x18fe25d84b50029 0x84610b821106b1))))) (q (q (q (q (w 0x2e2232ccb5717c5 0x25a40ac465b84fa 0x13a4559468382a6 0x1ad625a84528d0b) (w 0x4b235ec3991775 0x1f940d646c7890e 0x103c1f88a428d93 0x41c36f440f892a)) (q (w 0x2e4c3ab46d18222 0x187465246fd890e 0x297441047038eae 0x1b4a384c7570dfa) (w 0x236c3a686f50a7e 0x1bf43ab87030e92 0x12dc52146d38e12 0x1c0e2428b848dfb))) (q (q (w 0x2e8c08e811714d5 0x1c5e13681b08e13 0x1c6e29c830d0e9d 0x140a390c10d08fd) (w 0x1cbe0d185011116 0x2f5a0e7c569039d 0x1c9a3f1c7550c42 0x1f8c290889d04ce)) (q (w 0x1f8e3aa86210dea 0x8bc2f78acf0bd9 0xa0a402c2e70a42 0x290a38dc7510e36) (w 0x10640b948178276 0x212e2d886169043 0x332431c13902a1 0x2e0c1df48658522)))) (q (q (q (w 0x47c23f488b95a2 0x1b7c43789709123 0x103c053807500de 0x225603d8726814f) (w 0x141405580351961 0x11141c088db06ce 0x4dc0a584270b6a 0x5b423f87490412)) (q (w 0x4345a2894f044a 0x1d0c18f83d70db2 0x174c2f9861f0c36 0x103c25086f51106) (w 0x2c2c209840d0822 0x108201ac3f10dfa 0x19b44ce436787e2 0x111631582b9056e))) (q (q (w 0x173412e826315c5 0x23642cf85a10b96 0x289c387425d8ad2 0x21bc0b6426397aa) (w 0x2c5a2dac0810296 0x1414296844f1602 0x1d342d7834510aa 0x159c2b4861316fe)) (q (w 0x964138859f0c4a 0x253c13185b50156 0x104c20885bd0dea 0x13040748423112a) (w 0xfc454a842107b6 0xd43ab8543081e 0x113e0868b8a84c7 0x2b322dac65f0c35)))))) (q (q (q (q (q (w 0x10cc3f7465f8746 0x108454a83db0982 0x130237ec03507e2 0x1bf421083db0906) (w 0x108a37ec03507e2 0x4e43a186f51306 0x104c402833902e2 0x1d1425a8a43080a)) (q (w 0xfc420784a10dea 0x1bf43a580310e92 0x1d0c01a87570a86 0x1fbe5bf8a42881f) (w 0x1bf43a5887702a9 0x1284131874f0a86 0x1fba131c40f0e82 0x98c31284b5068a))) (q (q (w 0x16f41f8840f0692 0x1d2c0188749006a 0xd9a01ac5430dfa 0x1214227426387b6) (w 0x121c053813286cf 0xfc413184c101d2 0xd43aa86d30bbe 0x1f8c3c68742814f)) (q (w 0x29c36c4035806a 0x10cc23b4035806a 0x18ec03640a78902 0x98e1e183c90052) (w 0x11f2207c5b70199 0x2472227c10d1612 0x1bc65044778706 0xf2c02683b08c77)))) (q (q (q (w 0x1bd441246fd8786 0x10b4215865e8fdf 0x20b4223844b0a2a 0x201660087568cbf) (w 0x1a240af865f0956 0x1bd43a88129019e 0x1840d98073008e 0x197e3f181c70e9e)) (q (w 0x1bd43f782671139 0x26c3e089d08fdf 0x99c4378adf066a 0xcd600786f503ee) (w 0x2b7c02d84d51491 0x1bd4290836304da 0x16e3f1815f066a 0xd7c0f2819d0659))) (q (q (w 0x1fbc32f807300b6 0x1c5c0f5405b8dea 0x1a2456f432d83da 0x16c2a6832c866b) (w 0x197c039800f0b7a 0x151c60e405b8fc6 0x93c402432d89d2 0x1d2c196874d0dea)) (q (w 0x1f8c3a885430506 0x11ea02dc33500b6 0x464162432d8772 0x3b44ea4335851e) (w 0x197e0768c6e86bf 0x1c5e36880790e4d 0xd7c1c08bc30dbd 0x113c3c5839f078e))))) (q (q (q (q (w 0x1a424184331612 0x210a227c5430976 0x120c220844f0d12 0x2d5424a839c889f) (w 0x1b7c06e8a8b03f2 0xd7c23d8b4d00b2 0x10cc227875502f6 0x4ba0fcc7170906)) (q (w 0x120c0fc84410d12 0x3041bd41f9821a 0x29e0538b6102f6 0x5b21cec11d0659) (w 0x25451483af064e 0x20841df411d823a 0x275c1988847038a 0x5bc04c8816864f))) (q (q (w 0xe5453443af82e6 0x12562e98c38889f 0x186a16ec2dd0489 0x2d2c229446f88de) (w 0x15a429f859888a7 0xf41fd839a8e2f 0x186c2d982c08f83 0xb5c10d82448fc7)) (q (w 0x9c4195855e848b 0x232c20a8a9284e3 0xe5404284028657 0x94e12982c8810b) (w 0xaa2201c1c912fe 0x1f7a20ac28705ae 0x3160628415018e 0xb7c42980c10fbd)))) (q (q (q (w 0x13a406285bb05b6 0x38c60340c5850e 0x69c2808229055a 0xa1c27481c90412) (w 0x5f2063c0c5003a 0xab2063c0c7050e 0x5f60d385010452 0x5f410481150805)) (q (w 0x13a400e80c5018e 0x301c4db401d850e 0x301c0be40c58356 0x31e14384e9034e) (w 0xa1c27481cd16e9 0xb7c5f286b685bf 0xa1c27480c5003a 0x24dc1bc40c58012))) (q (q (w 0xdec0d582df8a06 0x13a42938525039a 0x100e0628ac7003a 0xb7e16f81ab0305) (w 0x69c0be844d0a05 0xb24308885f0b76 0xb7c0e6852900c6 0x2b1c00e828709d2)) (q (w 0xb7a062c403018a 0x5f600484e9003a 0x160a16fc3b90d0d 0xe5c1568501060a) (w 0x13a41bc804111e6 0xc142e78502860b 0x2bd40e480c70412 0x741438529175a)))))))) (q (q (q (q (q (q (q (w 0x13a406282df02fa 0x16ec2f88582860b 0xe5c15680150872 0x6ac2818501180e) (w 0x7414380c706f6 0xecc27482df02fa 0x2d8a00ec0c5060a 0x740098185040a)) (q (w 0x13a406282df02fa 0x7621c88be8027 0x6ac00a83971015 0x31e19a8134818b) (w 0xa1c274801d018a 0xecc1dc80130a3e 0x3160788044803b 0x5f6009851f0925))) (q (q (w 0x5f4004857d10bd 0x6ac1cb850482fb 0x13a40be80c7030b 0x31e1dc80130a3e) (w 0x27e40208b810a09 0xcd464f81ab136e 0x147c004828709d2 0x7600e80c70026)) (q (w 0x10600985470e61 0x1cf2063c0310e65 0x14bc06385470a8a 0x10400e80130a8e) (w 0x18c08a837a803b 0x6ac0d3885f0592 0xa1c1a04041850e 0x2446180130a3e)))) (q (q (q (w 0xa1c0208ab6818f 0x7400980090a3e 0x724129401d818e 0x241438209120e) (w 0xdbc4888041803a 0x31e27480e3050e 0x21cc071c9b9120d 0xa1c429891105fa)) (q (w 0x8220bec01d0012 0x94e16d820581c6 0xaa2063c115018d 0x13a42dd891104a6) (w 0x94e00e8009050e 0x7400482870409 0xb6e0d38bc6840b 0x24143885f196d))) (q (q (w 0x13a41c982db05bf 0x6ac18182ac860b 0x94c102830506fa 0xb6c0638009050e) (w 0xf4a102c4e90726 0x2410280f705be 0x13a41c982db018e 0xca443988ec840b)) (q (w 0x16341bf801a84a7 0x7342968205050e 0x26c2102c01d09d2 0x3dc17b42df821e) (w 0x31e06382050306 0xa1c65b89b904a5 0x13a40e6852d0012 0x26ec12940f7803a))))) (q (q (q (q (w 0x38a102c0090fbe 0x27e417e88730612 0x3dc10280c10306 0x74004828702fa) (w 0x2ef416f81828183 0xc5402040e3850e 0x189430a40f78606 0x217c2ed82c90a3a)) (q (w 0x242a282870082 0x69c020c0c10026 0x47c14380f7055a 0x151c29780310e66) (w 0x151c06387310026 0x36c07140c18026 0xb6c213891a81b7 0x163430887f50b76))) (q (q (w 0x14b416489c70082 0xc43998b19039a 0x14bc14384e90e62 0x4c2a380c7003a) (w 0x1cca00ec0c1019e 0x743988031023e 0x31c00985470a5e 0x37c0788182803b)) (q (w 0x30606d833a8083 0x151c2a2801d0e79 0x47c447401d8026 0x7406380130a8e) (w 0x69c38e40138182 0x306037873a803b 0x25e2063cc4309fd 0x18c0e685450b2a)))) (q (q (q (w 0x38e2a1873c81b7 0x3de39980310e61 0x1d243aa80310e95 0x1e9406587b082fb) (w 0x10041fd8b14839b 0x94e1c388b2840b 0x2ba216fc2f10bc1 0xe7c29542f78212)) (q (w 0x13cc2d384e308ce 0xadc4ce82b885fb 0x16845ad861a8607 0x4e40b843058b92) (w 0xca62a38b9e8613 0x11921a0c62315a9 0x13341b3436f8226 0xdee2a08ae086cf))) (q (q (w 0x1af21bfc5570aed 0x2461843fb81e6 0x100e2e986fa8803 0x2f4a0efc38703bd) (w 0x2b0400644158b2e 0x10e629d87c4801b 0x30d461485671675 0x113617883810886)) (q (w 0x11960198c130d05 0x217a233c5570dcd 0x540c144938012 0x8f40d0832e89c7) (w 0x32c3ce423d89d2 0x884022432f8f52 0xfc41f7868302b2 0x1dc442087728a3f)))))) (q (q (q (q (q (w 0xb3c16682b68a57 0xb3e0708b78859b 0x14b6065803b0f3d 0x62a2abc37f0b31) (w 0x22c43ec418b87ce 0x1fac13583628abf 0x69c22b83390412 0xabc2dc828902b2)) (q (w 0xc2c3f68a6d035e 0x15bc51941af81ea 0x17b42f482cd042e 0xb3641f873e84d7) (w 0x145e11b823f0a2d 0x1ecc23f86251095 0x1b2c3d387f30062 0x15de2de80e501d2))) (q (q (w 0x5bc09b8c6d0251 0x150c05f85768b2b 0x1b2c39281730136 0x16540b7813701ca) (w 0x7ac10c81ec8aef 0x1dfc3d980af0a5e 0x1f3c09880bf090a 0x1e9c63687cb0aee)) (q (w 0x26c104805d01d2 0x4dc2ca80e50d96 0x5bc09c872502e6 0x7b60868130817f) (w 0x2f222bbc9e50795 0xcac4b6459585aa 0x165e42087ce8657 0x16d62ec813b0b69)))) (q (q (q (w 0x173e39f87cb100d 0x14fc3e28b230f79 0xd2440d45f18a72 0x1a0a30ac5970b7a) (w 0x2c5428087c1033a 0x26bc232c4e908ca 0x1a1e14a84411422 0xff43418123017d)) (q (w 0x117c58a82050afa 0x182c30486870702 0x1ef459084e91322 0x10a429c853f0f8a) (w 0x17c430a852f052a 0x2fe2e785970e7e 0x165c39288110a25 0x1832102c3490e7e))) (q (q (w 0x13a439786cb0396 0x1f143de8c4b0a9e 0x17c429c853f0dda 0x8143bf80af02ee) (w 0x2fc2cb873f0f96 0x2bc29785ce815f 0x13a4397823c815f 0x14e429f87c50f7a)) (q (w 0x1f2c14184410a5e 0x165c39f80af0da6 0xd7c2dc8980815f 0x27b40a687f8817f) (w 0x10dc212883b0c72 0x72e034873f18da 0x1b2a024c0490095 0x31b2025c111020e))))) (q (q (q (q (w 0x1cfc07781330dde 0x3bc0e58128840b 0x72e10284870f9e 0x27241ca85b914e5) (w 0x81450d81ca840b 0x2af2102c4bb0e7e 0x27242d9845d044a 0x221410281cb1436)) (q (w 0x12a077c0ef0e7e 0x10942bb404b833e 0x1e9c2a1806918da 0x2bc3d982a501de) (w 0x200a0e5c0ef0f4e 0x2bc3d98485151a 0x72c3e780ef0f4e 0x1ecc02585e2840b))) (q (q (w 0x1f3c07787a7015e 0x2b32025c2050396 0x12a077c42b085a 0x3bc223404b81ce) (w 0x12c39f40ef8896 0x72e2998a608097 0x112c59483eb06e9 0x2bac2374205870e)) (q (w 0x131459783ce86bf 0x16721bac4df098e 0x1f4a1b6c4db06da 0x7e43a443eb8d12) (w 0xe841e444478956 0xdd633f837488bf 0x11622a7c939056d 0x4346274577872a)))) (q (q (q (w 0x111e22386d28b2f 0x29e21980a71501 0x135405383d90e91 0x171c2a5874d0ad2) (w 0x165c22386d30dea 0xf441ed84c0814f 0x29e0538726888f 0x1c9c141852f0b8d)) (q (w 0x1306053874b0ea2 0x130403486890265 0x2e1447183c88983 0x1d244a8852f0e4e) (w 0x2f74053874b0982 0x1d34053874b0da6 0x130429c83c88b2f 0x165c4c888e30e9e))) (q (q (w 0x1752053c0a70e96 0x165e3a084c18faa 0x21bc2e7c0c902dd 0x182c30185970562) (w 0x13a4590872f0c12 0x14fc29c874d0e9e 0x1c9c38d82830b7e 0x1214243874b0e92)) (q (w 0x29c36985df0ea2 0x17542388bac814f 0x151c0ce86e88507 0x1d5a2cbc5470bae) (w 0x9640898b0b1556 0x165c3a681c503ca 0x29c3aa86f5103e 0x15403c85d08bab))))))) (q (q (q (w 0x1d5a02ac81f0baa 0x1d2c58582fd0ad2 0x4d217ec0a70eaa 0x3e417e83350242) (w 0x71402a818d0336 0x207c2cb89e70e9a 0x15605387550dea 0x25b42c789630c35)) (q (w 0x16cc2db828d0412 0x1bd402a885f1402 0x95a02ac81f038a 0x234c45b41358b1e) (w 0x148c30d42fd8412 0x154393433588fe 0xc6c2bd8a6280ab 0x18942e987528a47))) (w 0x5f41a284d50376 0x1d3c05387550a6e 0x42c220834900aa 0x377)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040223829836485148057604),(4,163),(5,216060880781411),(6,25995041347460474903633926),(9,127008962437301),(10,119860593524869),(12,7822306793146197016708),(13,119860593524871),(14,9335083949869669720237),(15,119860593524883),(16,32038895677778925147488278),(24,66527433515093),(25,16913375373),(26,121510062096436),(28,120958896783493),(29,139102516093015),(32,12147925126),(33,8707908163813708038348),(36,47832446869511),(37,16912916604),(40,14899970195),(41,423386197420032007),(42,127005875404852),(45,869293695471509556),(50,71939646596776408078729384),(63,14647106643980540108804),(66,71334740884036637108084869),(72,74961518311344329976873080),(80,1335399),(81,126457864577158),(83,16711581748),(87,138546787311701),(92,17614096554156082120668581585479909408),(94,14647097636781151133702),(95,972894629648212101),(96,891803995751981191),(97,999903580948439187),(98,7231938918596048126085),(99,71335183677961896652873934),(100,75566202618122520841584795),(101,16979255381),(106,562985691710447648),(109,9187519006128716832903),(113,16644374633),(117,963869836059918422),(119,3911124121526621863942),(123,963886879765110888),(127,3468379745205874638852),(142,549710364511184978969533415559),(154,8523251542751781896334),(159,8080619758073133826195),(160,76473782494107423305220258),(164,76473745037604994591277078),(170,468430991934283792),(175,1035926878462746676),(189,1121518367436087446),(190,9150548947440507879476),(191,9194766404),(192,57180980633648),(193,9798992004),(194,8707894651364148945029),(195,67625804152854),(196,136903627808961),(197,68727664648261),(201,17614340000019892293845105676510470190),(202,1315079681447600132),(203,1315106069726666756),(214,810742502202318980),(215,990909028963360930),(216,1026919682631049348),(220,32038674285319895036256262),(221,824257693560086580),(229,544994935452770372),(230,1139547059529613432),(231,68726389776452),(232,1035923583082487942),(233,1035927981732978822),(234,6936790980428728860757),(237,12148129961),(239,468429892758446116),(241,11879170152),(243,1573027),(244,70126147164342885991891080),(246,14497276040),(248,118210252169382),(249,1121514519011123350),(250,82470351962133),(252,118211795648564),(254,15089860038491833032708),(255,846771848037433489),(257,441403896880578610),(258,269902968825057839341090422788),(259,468430991934283783),(260,102266259734690),(264,59927746158624),(271,1153060605781311650),(273,131401304367238),(274,16778911919),(275,8191345249715840270484),(277,1067456477390913684),(280,50583239294995),(284,30239925592079),(286,70126220964851420994281604),(290,105016045478050),(292,1153060608264356014),(294,1040455773099253903),(295,8389435477),(296,118211393077398),(297,486445941139406933),(302,309517050192942537874631835665),(303,292766964148076561),(305,3837238055590594478086),(309,170161456337568177856763592359962047053846),(312,7121240438656440869006),(314,864795044183654568),(316,60479918055441),(321,75264155698216346047668393),(322,47832447107091),(329,837769598330101906),(336,1040449722765156487),(337,8194355953691415560143200380420102),(338,14429618312),(339,1153060609606656188),(345,4058752127208035704887),(349,9445872498502953894036),(351,463918595878346759),(358,756672915240050772),(359,120960776315027),(360,33551602663459632861003820),(361,743162664973017148),(364,855787845599805582),(365,8449626711987857039533),(366,860284847150874779),(367,37782916828106974120386613),(368,810733154071511092),(369,124258908332187),(379,9933299847),(380,75323526668375),(381,104465886945415),(382,8338874177855457427618),(384,1153060605781156002),(385,10847144912743133528070),(386,8191210120283186585670),(387,126459139006569),(388,122058542899342),(390,140754200354985),(392,1139537712271302818),(402,1765446242529656878),(403,8191250691168042033302),(404,1040457422299537541),(405,41543060664510646863053681473520681094),(406,8523368657784918950023),(407,1139536064413335652),(410,619039843300095640392799936662),(413,100617461874836),(414,8781650081018635673734),(415,12819202210),(416,139104932782273),(421,15053034108739421585474),(427,35737819275296),(429,591805464999363113123472277638),(430,633892399334489998594207637526),(431,75565870581225647408218279),(435,16711901399),(436,972859992817410181),(437,99517480599714),(438,1126004367427338288),(439,100615448461398),(440,15053011587991498956848),(441,468430992874070095),(442,309517049565595594687703777312),(443,37782953658532082238308398),(444,887298196832829572),(445,544991085953859592),(446,950348591616016516),(447,37480722248663321169739820),(454,3837386693622905561120),(456,11953940565911115702276),(461,116561924366468),(462,1040450275608510599),(469,68726255165485),(471,67102910115976888007663668),(472,12027736550504854511622),(477,1076457079710032008),(478,1121527164670107874),(479,126457663250566),(480,589328980125787105439928926342),(487,15053020595190753755202),(489,923326993851793540),(491,4362584081),(492,563009333827960917),(494,106115489931409),(495,88255274563524378078126124),(496,1499302),(497,69521425806461006580465798),(501,544757996422807953490120851508),(502,6979690533),(509,8449568142649289932933),(511,869294245227544724),(512,140752387932310),(513,139101979771028),(515,57180980633668),(519,8375767650058347118739),(522,97927603565741934511702065),(523,1135028616360984731),(525,837764099563708551),(526,136904701550761),(529,1712272),(530,125906229469331),(540,1135033558257049705),(542,1126021967399051411),(543,981902380739747986),(546,252559717319608257646059110404),(547,138553297895631),(550,574473393843658247406673633301),(551,8117535783463834255493),(553,8117526774611486638166),(554,8389353559),(558,1794261),(559,57180443762696),(562,343046002783765802242083814527377931051156),(563,864790092891242603),(567,9224444012877531635902),(571,5704925261),(572,68726724984891),(583,463918594536169494),(584,745555),(585,12819292332),(586,1153060607727730850),(588,991339),(590,468430989786751023),(591,139103120875733),(595,309517049787010546424902369284),(599,68723436593188),(604,9335174015816044224660),(608,9187519004480456024233),(625,981897982155833478),(627,68726255263761),(630,37782953708079925550268453),(631,534854477731978009061391564837),(634,122602459422742),(636,636377653311096785366848798888),(637,586837986777181534616590286980),(638,16980287669),(643,623991905946860888497117528197),(645,4501505510174121058354),(646,117110606307506),(648,963863238788849750),(649,140750441750690),(651,468430990793498671),(652,7181353014),(655,5111684741021174851492971013013637),(656,106115557081250),(657,139103590645933),(661,963886881375723584),(662,1139537157682937943),(670,6678387956155306254428),(679,391851654649405462),(681,7859123705256610938932),(682,9933226007),(683,307042379040186879556945559596),(685,66527634972742),(687,9335178530960543432866),(688,57178698678317),(689,59380607754257),(690,32040297747433663330967571),(699,8117540287063461625989),(704,1139547610224754860),(705,138554371571884),(709,1648378493358686254),(712,69823804992963032254840967),(714,1837536825943253055),(724,8781695141208057888974),(725,56631157776435),(730,126458737156286),(736,139104932921560),(738,17181909205),(743,5071162016913953747814120932409494),(752,4612172464368527114300),(754,932341889620869256),(762,96766755176583),(768,1035946675980648595),(771,8560320698774472663204),(787,378313914779222020),(788,122058542596243),(789,1769950938648330244),(790,1787965337157812228),(791,14899699862),(792,1751958533056086060),(793,1823994134176776196),(794,3318039),(795,1842008532686258180),(796,7748447747163028619411),(797,114358941220999),(799,121510330744965),(800,3318025),(801,3350793),(802,6308765713),(804,3252501),(806,3318037),(807,3350805),(808,68726725025851),(809,9445872513899271258321),(810,67103500366745203125682228),(811,378315014492176388),(812,31435834743030412382093316),(813,562985691240636452),(815,990910679572619397),(817,2400521),(818,3252517),(819,3285285),(821,3350821),(823,3252519),(825,3350823),(826,1769972931565568044),(827,14352044320389790793794),(828,1783483730447679532),(829,14499618272979467206722),(830,1819512527466643500),(831,1842030525603495980),(832,37782916774043436552929324),(833,76170444067904166254772364),(834,1121523316177797284),(836,9999908916),(837,66498890031610684440100996),(838,454899300049502253),(839,139102516478039),(841,3252549),(842,3285317),(843,3318085),(845,1472713363241877508),(846,307041169708493863709275947074),(847,14942340130748496445506),(848,14610298737421724516418),(849,307042076661112988414421516332),(850,59380607868999),(851,1837536825943212090),(852,262463237744553761983627837444),(854,32040039506532928642973762),(855,3318111),(856,936844941103079560),(858,986407079945846932),(859,92368775725188),(860,563007134804353069),(861,99517748379709),(864,1026900988382969956),(866,122060489080982),(867,136903493075092),(868,6641584561992882094212),(870,963850593599782998),(871,819735405523927094),(872,968372886065676340),(874,1040435979809554582),(879,810728206269186100),(889,1026899886589091873),(891,15053020596840490975298),(894,12027745566500739203140),(895,15906668685),(896,76171514145718916993065096),(897,136904701567145),(898,999917328065019987),(899,454892702778163205),(900,8523395679932774629508),(901,55531511930965),(903,69823657328928554225049762),(905,33539064520742),(907,8389509221),(908,1139531664151879828),(911,495453140528414807),(912,122060220809414),(913,60480052568151),(919,9298203974172413337733),(925,7305658333200229924999),(931,1117012568181407864),(937,137454390329527),(941,8560329705973257527465),(947,1044962122512392367),(950,136349576503416),(951,9445872513899271258316),(957,563000536124137532),(961,864796143695265936),(963,1026919682966593668),(964,32989040254996),(965,999917878961578119),(966,14831591441),(967,824256599887724694),(968,117109263868038),(970,1116972980930379896),(971,59380540940373),(972,68726456885296),(977,57179302453255),(983,990904630581239956),(988,76472675419209087589687429),(992,14228693133),(996,139103120662711),(998,2150192939741899187634674007064642),(1000,56631157776466),(1003,1035927977974374454),(1005,1139548160517644349),(1006,12148121733),(1008,1335348),(1009,1071978769857044646),(1010,95118830026900),(1011,563009333223923780),(1012,68726255427620),(1013,108313439240333),(1014,12953493682),(1016,247607957346947703477347958790),(1017,122059146903687),(1018,119860593524904),(1019,9335016377178527531072),(1021,51682885394454),(1022,34088551882774),(1023,463021614547717266309927780396),(1024,50583374045204),(1028,139104932954332),(1030,1139537714083274914),(1031,1026940575633997924),(1032,141303955292224),(1033,114358941237381),(1034,106113208074382),(1036,66527836299312),(1037,141295566651456),(1038,12282282134),(1041,12282380438),(1043,563005484463300661),(1044,1004422577362731060),(1045,15089914069593136472110),(1046,54432000286740),(1047,972895731307806868),(1048,3173137230899041058820),(1049,869296994543542434),(1050,30240126828564),(1051,262470492037476332793191841836),(1052,824256599686299783),(1054,99517480665250),(1056,8120885333),(1058,981897982156128310),(1060,8191165084833983938612),(1062,1153060609606779061),(1063,77380587498732848208527522),(1064,14905446628855973863456),(1067,959364587232329875),(1068,47832917008403),(1069,2150192939741899214657921575600194),(1070,9335043388884110295188),(1071,105015642783906),(1072,106115154460822),(1073,103366643581068),(1074,7748474768760792842387),(1075,46733808001044),(1076,10134519894),(1077,116558367064148),(1078,10939973686),(1079,98966181019700),(1080,68726255484988),(1082,14496899205),(1083,6174547985),(1084,1324087980348203017),(1085,76170886956420413016080517),(1086,13540387581146570522690),(1087,13221298246),(1088,6457121613859492298888),(1089,140754468847838),(1090,99517480640660),(1091,125351507066965),(1092,9298203974172413624516),(1093,8486502193434690511054),(1094,1139514621721690274),(1095,139102583947432),(1096,999917328870719671),(1097,8389378125),(1100,563017030878896181),(1101,91812912316438),(1103,32989040255012),(1104,11990861078954968186946),(1105,563007134804443172),(1106,100617461989524),(1107,55531511914578),(1108,16980336855),(1109,9335097462319832735908),(1110,1044935730206638215),(1111,34088551882790),(1112,139100905914530),(1116,1062977070778040389),(1120,495453140528291910),(1121,103915996954786),(1122,8117540287059636060230),(1123,140754267521239),(1124,1026926273861558336),(1125,117661570228358),(1126,1026920778988101686),(1127,846771848037433477),(1128,68725181521937),(1129,138000387637410),(1130,8191178622027722571921),(1131,55531511914516),(1132,68727664844892),(1134,1026920776303419446),(1135,67623992074276),(1136,792729751416569992),(1137,1035926876180766772),(1138,103366375415972),(1139,4058752127208035762198),(1140,234198726703366148),(1141,1026913082406813788),(1143,108308070047764),(1144,1135006067848544288),(1145,108312969494662),(1146,13892968602),(1147,6778691654),(1148,1153043562075881634),(1149,16980025491),(1150,68725651431484),(1151,68725181546556),(1152,137997098647612),(1153,68725181661204),(1154,130300517253180),(1156,13355491413),(1157,8560320698774472466596),(1158,98410451886118),(1159,35738288914449),(1160,99517749108884),(1161,8228040575630760312968),(1162,120958896709765),(1163,1126004373065261234),(1164,9335097462319832473764),(1167,106115490046128),(1168,106115624206397),(1169,17181687991),(1170,68725785665568),(1171,56631627538470),(1172,1040437078246555702),(1173,14497013896),(1174,30240126844950),(1175,17614360195764928077432756408097587204),(1176,1035933475532513344),(1178,118758598410373),(1179,8560320698775009263749),(1181,1044962122512515238),(1182,137454927200439),(1183,136904768676053),(1185,120958896734355),(1186,1121523316177813670),(1187,936845491127328910),(1188,563000534983155732),(1189,68727664713788),(1190,14295687315),(1191,15973728443),(1192,16712007893),(1193,927838289993515144),(1194,16712007895),(1195,990895283725566097),(1196,936828446616682629),(1198,120960977436820),(1199,1026940575633998021),(1203,10067542025),(1205,623988277804311466755734274188),(1206,69823804902881143901438114),(1207,8560329705974331129990),(1211,6752314572629116993681),(1214,468430992404308006),(1216,118759403962501),(1217,7121298999747663904913),(1218,1076417492458979366),(1219,2150187977402165231818591191613446),(1221,68727664844860),(1222,576949881743031782161245421718),(1223,14496743557),(1224,136904701681880),(1225,16980025508),(1226,139100905013300),(1227,56631157776406),(1228,106115154460838),(1231,56630687973398),(1233,9445804949457486725286),(1234,124807187701924),(1235,1035947775090065607),(1236,124806717800596),(1237,16040730828),(1241,140750441693279),(1242,1842030526073356337),(1245,100617462079638),(1246,137453853196399),(1247,137453852549183),(1248,122058073038998),(1249,6778675277),(1250,9335115471767049961634),(1251,120410953269398),(1253,864788446912512165),(1254,792725353370058887),(1255,140752388104354),(1257,824258248953725061),(1259,106115154362518),(1260,1116977928732704888),(1261,1153043558652370966),(1262,1499314),(1263,1499317),(1264,1130533264211607716),(1265,138003542081740),(1266,1135032458745126981),(1268,1026920778719633462),(1269,1026937271394050132),(1270,1135032458745421929),(1271,1324114371378864147),(1272,8121057328),(1273,140751918342306),(1274,1648378493358686247),(1275,860283745827127432),(1277,11953958589106255134790),(1278,140752387956886),(1279,382843355748802580),(1282,60480119677005),(1283,136354408792184),(1284,126457663250575),(1285,139104932913381),(1286,14429888659),(1287,16912310364),(1289,6107603012),(1290,140754468659390),(1291,6912925764),(1292,999903580948406407),(1294,16980304065),(1295,11990861065210066034732),(1297,8486529149602854748182),(1298,15905701992),(1299,792728651904958600),(1300,95119098388615),(1301,876648),(1302,14966948008),(1303,563007134804754500),(1304,106115624304689),(1306,3910998008641286946860),(1307,139103523479740),(1308,57178832896047),(1309,8389484636),(1311,972895730905170070),(1312,68725651243067),(1313,981897982156111924),(1314,66498041377804351131893908),(1315,1044962122311327951),(1317,30239858483222),(1318,68725651152941),(1319,14905446628856175190060),(1320,68725651284027),(1321,4612172464368527310916),(1322,468430992672219143),(1323,468430992873758767),(1325,468430992672809039),(1327,140754468659383),(1329,139104060407996),(1330,123315045764143296235012162),(1331,118759403692165),(1335,1044962120431952038),(1336,9298285049410798223550),(1337,990909030104334517),(1338,130856783429755),(1339,75264155684703894810968198),(1340,68726456885333),(1342,1139528367697477686),(1343,119687567139854179998466081),(1345,1157556511042060466),(1346,999917328065020051),(1347,591805464999363113123472277637),(1348,1576312102623821902),(1349,1121517267924459668),(1350,116010624778388),(1351,139104932954300),(1352,68726389776420),(1355,5704884256),(1356,7896071221203576725568),(1357,138000857333908),(1358,1135007167897313334),(1359,815220260151795797),(1360,8389378139),(1361,137454457438383),(1362,990909028627521669),(1363,1826848),(1364,1153058958997176526),(1366,2535563670948496279326200072478766),(1367,990904630581035153),(1368,309517049860865112452306141250),(1370,57179906801696),(1373,563007134804754509),(1375,9335043386133921800246),(1376,67),(1377,468430992672677920),(1378,57181517504580),(1380,463906499438460975),(1381,88255422209552704338296836),(1382,32039855016569794759639046),(1383,4612240021110173220910),(1385,14228578388),(1387,12617949362),(1388,119860593008773),(1389,11275526276),(1390,33551491928950896100589612),(1394,16711876801),(1395,999917878962176183),(1398,139104194404542),(1400,139104932790465),(1401,1826908),(1403,756685011478978694),(1404,92369111359625),(1405,14496702599),(1406,6913015887),(1407,126455112474729),(1408,14496727175),(1409,77380034145969475148890263),(1410,14497276052),(1411,999912929481638033),(1413,1139528365549494324),(1415,11275509894),(1416,56631157776469),(1417,10067517573),(1418,1121526065091354820),(1421,9187519006128649724039),(1422,16980287681),(1424,136905171460325),(1425,140754200355045),(1426,468429893161099300),(1428,55531042127892),(1429,60480119382033),(1430,59380540940324),(1431,8389238816),(1432,563000535318634528),(1433,52232909922324),(1434,8389378133),(1435,1126026915805282482),(1436,990910679573217413),(1439,9335178526562497036436),(1440,490925348289396781),(1441,1031427680908943508),(1442,1761493),(1444,9335043388883439091857),(1445,119311306784854),(1446,972895731106570390),(1447,139104932913321),(1448,92918800089233),(1451,6979706919),(1452,562985691710398496),(1454,999917878962176135),(1455,999917878962151559),(1458,8560329677933764706449),(1461,81917643235378),(1462,139102718173394),(1463,16980304085),(1464,12282380454),(1469,66527232049220),(1471,140751515803838),(1472,138554371571901),(1475,83016819294246),(1478,76473782453511247064703009),(1479,35738154827793),(1480,752158319288533062),(1481,16980582616),(1482,12953510054),(1484,97311141642300),(1485,1022438075987951764),(1488,981901280825409620),(1490,10000318548),(1492,9150575955842388123768),(1495,57180846399558),(1496,563017030610559046),(1497,15089819494550180372486),(1500,1044935730676441223),(1501,7231862348606625349765),(1504,118757189025927),(1506,1117010369560363156),(1509,563000534513369133),(1510,16040902799),(1511,1135012671898681519),(1512,10134519862),(1514,837766848812695697),(1515,17181450428),(1516,13355786344),(1517,68725315903508),(1519,136903760986196),(1520,136349442162808),(1523,1130524467044843668),(1524,32989308690452),(1525,1747451633954234372),(1526,140754200338601),(1527,16980582632),(1528,1117023564371329214),(1530,792726454156722215),(1531,118758598426769),(1532,57179302404103),(1534,136904567357609),(1535,1031430430090764457),(1536,139101174309026),(1537,1139548151658061841),(1539,8560320698774942154901),(1540,1810526),(1543,2150098845719631841347876782391300),(1545,130306893258900),(1546,118211661512887),(1547,16711852225),(1549,9150611947251850453074),(1551,14610298740171107565634),(1552,2072769),(1553,136349576364152),(1554,76473081477272186739916945),(1555,14905446628856040955950),(1556,563000534983155748),(1558,1463728156904374316),(1559,1071984270166999175),(1561,120960574783635),(1562,563009333223759925),(1565,14496718984),(1566,91812912341014),(1567,51682885427219),(1568,468408449798365206),(1569,1031444175731146949),(1572,549493036447842323),(1573,11342602385),(1574,68726724976693),(1575,11342626949),(1576,14295416968),(1577,5571412163400812912710),(1578,122058542735495),(1579,57177826238501),(1580,14315123807345938309124),(1581,35738289143853),(1582,68723839320109),(1583,60480119250989),(1584,7382827053),(1586,122602459422802),(1587,32040297616812779986280454),(1588,1026903737162039396),(1589,1121523315976298665),(1592,66498742345049960996716628),(1593,118757189099655),(1594,9335119967121145446562),(1595,103364428988509),(1596,2150170652891555898194182166396972),(1598,119687567144360528807575596),(1599,57178967089189),(1601,50583374045252),(1602,68725315903556),(1603,14610298738521840123970),(1604,76170886956420412948971652),(1605,815249950523097250),(1606,122609238196278),(1607,3099323250600973582342),(1608,1126026365579542678),(1610,562985691240636436),(1611,108310284640316),(1612,105563250786368),(1613,69823804943402543954854023),(1614,1026899886589313089),(1619,70126183859670450447646854),(1623,15436415081),(1625,1153043564290621615),(1626,569518916850423392566713761879),(1629,131405532430438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722149 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a29bc0e506d1 0x130c1c083af0976 0x21dc36c84db0786 0x29c3aa815f068a) (w 0x42c02a868911c6 0x6ec3a481f90e96 0x128443f8456875f 0x1a240af88e3075e)) (q (w 0x1d240fc874b00aa 0x57e05387550376 0xb1449e81b31309 0x267c07c87d10986) (w 0x1543a7853b074e 0x1d2c21385b90b62 0x6ec3a4815f0866 0x275a0afc0a70eaa))) (q (q (w 0xd7a0ddc0f90366 0x275c23f8ae70b66 0xccc0898c1510c2 0xebe518859c86bf) (w 0x7e43a484ab1091 0x21e22cbc15f0562 0x27ec39189270476 0x307c1e4866f0d26)) (q (w 0xc415887450ea2 0x1d3c29d88e3175e 0x137c053875500aa 0x2a9c2cb45d18e96) (w 0x7422cbc4e10ba2 0x270423f805d064e 0xcc40b98c15058e 0x57c3a18055023e)))) (q (q (q (w 0x1f322e8caf3064f 0xf0c18288d90316 0x238c3ab84db0986 0x17443a58b0b0062) (w 0x1d0c19887450ea2 0x29c3aa853b02be 0x11a2182c0550e9e 0x1d0c471897d0376)) (q (w 0x29c3aa853b02be 0xc1426c80550e9e 0x135419340558b2e 0x154202ac0550e96) (w 0x57e27f85050346 0x18c20ddc0510dbd 0xe9c2c543058646 0x1a7c34986c313f6))) (q (q (w 0xc9e26384c5183e 0x1d52198ca551599 0x136a2cbc0a70a86 0x1a422f45d1898e) (w 0xe8423480f90252 0x174425586890a86 0x1d5422d8b0b0eae 0x159222fc4c7014e)) (q (w 0x1fc31b8431133e 0xe462a083908acb 0x1a7c1ab8aad10a1 0xf222e8c4a5095a) (w 0x15942eac3a90092 0x61c4c589fa8baf 0xe7c38788e28bc7 0xc3c17f80f90bc6))))) (q (q (q (q (w 0xce4522865505ce 0x1d0c2a184df0986 0x1543a086f50ba2 0x12ac34484a10e4e) (w 0x1d1425686770d22 0x2c2c3ab84a50ea2 0x117c053875508b6 0x19c43fd83028ba3)) (q (w 0x136402a87410d3e 0x1d5c25284ad0ba2 0x29c3aa845b1616 0xc0e3a2845f0ea2) (w 0x4dc0e0840f0655 0x148417f8605086e 0x291432a86df061e 0x1d0c02d85130672))) (q (q (w 0x1d2425087270dea 0x2c2c3ab84ab0d12 0x3e4053875508b6 0x1004044882885ff) (w 0xb840a9440f8d06 0x1b6420780871452 0xbfc1a481770c4a 0x128439380f908ba)) (q (w 0x1d5c25586890e92 0x29c3aa845b1616 0x18dc01183030ba2 0xf3c47183a9074e) (w 0x117c3a284a5095a 0x2c2c3ab8c3f0ea2 0x1d04053875508b6 0xb862e884d900aa)))) (q (q (q (w 0xf0c1e4802903f9 0x1d042a182e108d2 0x129425683cf00aa 0x1d5422d8b0b0eae) (w 0x117c3a28751014e 0xdda0fec5d109b2 0x17b42f4834d1882 0x98a170ca5113b6)) (q (w 0xb8407e80fb08c2 0x136c27084c3098a 0xd24312854310ee 0x1d5c02a87410e8a) (w 0x29c3aa845b1616 0x154a131c1fd08be 0xf24034812901ba 0x150c0be84db08c2))) (q (q (w 0x3e4053875508b6 0x98c3a1805b03fa 0x18a436f42e18e4e 0x62c19342ff90de) (w 0x239c50b81870b12 0xbfc194874f11c6 0x1d143a8825d0e9a 0xb84393805b08be)) (q (w 0x130c2a1803102fa 0x2c2c3ab84db0672 0x29c3aa81fd08b6 0xaf20bec2630e86) (w 0x2b3c1b68b570466 0x17b42f785a50b92 0x5f436c83dd05ce 0x1d142a182e10672)))))) (q (q (q (q (q (w 0x2c2c3ab80550e82 0x117c053875508b6 0x1c9c131874303fa 0x1b7c061812880ab) (w 0x39436f40c390de 0x1b6461282a100a2 0x30043a1864509aa 0x136c25084ab0eae)) (q (w 0x7e43a487270dea 0x6ea0bec0550e96 0xc6c51484a1122a 0x174c648833f09b6) (w 0x1b640be87270dea 0x1d2c08684d50c8a 0x2cd43ab417d80aa 0x7e43a4817d0317))) (q (q (w 0x62a0bec0550e96 0x1d240be8743143a 0x5f602a874b03f2 0x23c402a8a1d0e95) (w 0x1543a581f90e92 0x243c4df8b2a8317 0x2ca41cf870483fb 0x6041b8425d91ee)) (q (w 0xe2403682590c86 0x17c1e183c912a6 0x98e023839f076a 0x1bd406c86df023a) (w 0x7e43a4817d0986 0x1ec05387550a86 0x1543a587270db2 0x11ac08e86de857b)))) (q (q (q (w 0x5f426186f50876 0x1c9c03d80550e96 0x11fc13181ba85c3 0x1b4415e812b05c2) (w 0x1d542a1817d0986 0x1d2425184a1014e 0x1ec02a874b03f2 0x186a0ddc7270db2)) (q (w 0x22c413489f70776 0x1ec0dd89150102 0x1d5c2e981fd0db2 0x150c27084a10956) (w 0x5f426187270dea 0x1543a581f90e92 0x29c3aa818b0e86 0x1b7c072851e8317))) (q (q (w 0xd420980510842 0x21c51480b30156 0x1ec05386250802 0x1d2c086862f17aa) (w 0x1b640be84c300aa 0x1bd40c5874302ee 0x15fc53140358e4e 0x12fc10488b1014f)) (q (w 0x1ec4a98a43012e 0x1b64261862f17aa 0x43439386f502ee 0x1d2c01a88a902fa) (w 0xd60c5874300aa 0x9440558087067d 0x18bc5ea80350132 0x5dc36c807b021a))))) (q (q (q (q (w 0x1d2c39386f50e86 0x62c0be84c300aa 0x43419c8250806b 0x4a407280c28317) (w 0x1d2c261810d0672 0xd402d817d00aa 0xe7c54240c38e4e 0x1e41e486d10dbe)) (q (w 0xd402d80c300d2 0x1d2c26187270b2e 0x282201ac17d00aa 0x2fc34540558832) (w 0x2fe5ff803480b7 0x25b2061c70d0a41 0x176430b417d8772 0xb5433f85948377))) (q (q (w 0xec420879c83f3 0x22b43c38bb883fb 0x21641918c7c84c7 0x19a4332864d01ae) (w 0x3fa15ec02b032e 0x424634405380a6 0x4ec26b880e85ab 0x22416a816b02e6)) (q (w 0xbfe388833e85c3 0x164c12b80a9083d 0x2572054c06300c2 0x2041704303896a) (w 0x126c06c886485c3 0x58c40782090d82 0x1c4404c8097012a 0x20416a8089010e)))) (q (q (q (w 0x58c17f82e082c7 0x53c48b4163810e 0x1b042ee843d0522 0x25c04a880f0412) (w 0x22404387110132 0x1b02148c1630102 0x4dc104880f0152 0x5c418481730276)) (q (w 0x22404387110522 0x21c19f81630102 0x312c39a40a98e22 0xa46196818282c7) (w 0x1e9a16ac1030305 0x60a170c7b3015e 0xb82070c0f301c2 0xbb452042ff911e))) (q (q (w 0xae411b892e864f 0xc2194c27d0ffa 0xa04624437195fe 0x48408c81828503) (w 0x4863348aca8233 0x4fa08ac1150305 0x14b43d5413f851e 0x7f60fe87a886ef)) (q (w 0x8aa1c4c6211645 0x8ae3f285010452 0xbc464b89051629 0x1dac255823d006a) (w 0x15142748a0b0e5e 0x8f21dac7590eba 0x18841da423d8a8a 0x18845f643b59646))))))) (q (q (q (q (q (q (w 0x264424383b48777 0x121417043b58e52 0x2c521eec5c712a2 0x36c58d440f87fa) (w 0x2c8c30582c281b7 0x151427483bd020a 0x36e06d8183051e 0x217c2dc846d0585)) (q (w 0x1514274876705fa 0x15f44c88009077b 0x106606d8397162a 0x10fa20fc2f1171d) (w 0x2c542be82fd090e 0x232c29481c9072e 0x13a42a2800f07a2 0x4420c83d50012))) (q (q (w 0x30d20e4c99101b6 0xf7456984198956 0x21ec47985010ace 0x4c01a81c91112) (w 0x3c008854509d2 0xa0c260401181b6 0x2a3a06dc4e917fa 0xef448c857b0442)) (q (w 0x13a406d888f0b82 0xed400880090a8a 0x1caa008c54512a2 0x133c36240db81b6) (w 0x4406d83b48393 0xe5c00a40118712 0x1d6c23884c081b7 0x71416082c70b6e)))) (q (q (q (w 0xa0e1a285490b8e 0x15244a8824f0eb9 0xa0c3b580110ec2 0x2a9461981828507) (w 0xed62b483d8872f 0xa0a1dec6210619 0xfd44d54283969e 0xf76141872887b3)) (q (w 0x19fa1fac4e70dad 0x46414842f385e6 0xa44147898c8523 0x93c39841198232) (w 0x10f612787348523 0x136c261811f02f5 0x24fc08c8b390942 0x10f439884810866))) (q (q (w 0x187452f41198e7e 0xf7414180110232 0x5ee03a81828233 0x1b1c0998b01020a) (w 0x9da22fc0e9090e 0xd8c5528159043a 0x87607980090a42 0x9de399868f111d)) (q (w 0x305c395845f07e9 0x46413b873f07ba 0xa4414180110e6a 0x4439a82770e7e) (w 0x2e82008c1190506 0x2ba08cc4b7097e 0x542141c0cb17b6 0x1bc1be4291882e))))) (q (q (q (q (w 0x294a1bec12b0a6e 0x120422843dd8ad2 0x18fc2bb43f58866 0x2645134015802a) (w 0x11462db8c6a882f 0x4b206ac32101a9 0x1cbc11e445f85aa 0xaf211ec54909d2)) (q (w 0xd3c12d81938326 0x11a2235cac104c2 0x35a234c0fd0752 0x126e339864f13de) (w 0xbc4256856f0bdd 0x130424d83ce8983 0xac56084c7098a 0xbc413e829d0536))) (q (q (w 0x130626a87088937 0x293c07e802b0c65 0xa1414d829d0d1a 0x9f456088af0572) (w 0x14b63d082f10f3a 0x182c301886b0b9d 0x13a4590872f0c12 0xa5415881b30a5a)) (q (w 0xc345ef85df090a 0x14b62a489510022 0x21ac02f80c902e9 0x29dc304860b0c06) (w 0x13a4590872f128a 0x254424280110562 0x11ac2cf41758a92 0x126c14d829d09be)))) (q (q (q (w 0x14fc2b482f104fa 0x2f7c29681750f3a 0x1e8400882950a12 0x15244a8830d0bbe) (w 0xb4a0bac5490b8e 0x31ac2db89a90d76 0xd429f8689110a 0x177c11e81750f3a)) (q (w 0x15244a88175006a 0x10745a787a682eb 0xef43b8417582ea 0x5d62a4895102ea) (w 0x321a16ac10905a9 0x2b0461481970cca 0x12ac178894901a6 0x17bc2b885690ade))) (q (q (w 0x5d417884ab1476 0x130c55181da861b 0x12ac2f685c909b6 0x1076186803502ea) (w 0xb9c0ed845115ad 0x76e1868035083a 0x8f40648c9902dd 0x1cbc30586090c06)) (q (w 0x1dd42748b211646 0x4415881db076a 0x177c1de84410a92 0x1cba0edc1750956) (w 0x177c1da87a909d2 0x119464b840e861b 0xc343d484e91912 0x177c2208549076a)))))) (q (q (q (q (q (w 0xd41788949019e 0xdaa186c4ab0ee6 0x21dc0c686e316ca 0x110411e87a90fd2) (w 0xc342a484ab0bbe 0x79c0ba81db0ee6 0x14fc0ea41db877a 0x8f6027800c83ab)) (q (w 0xb82186c08110d1 0x5d422081db169e 0xadc11e82b482eb 0x1c0c0ba41db84fa) (w 0x8f619182d082eb 0xef63f98c551289 0x2ce406e839d06f1 0xde62198a8b07ea))) (q (q (w 0x28fa1fac1750e55 0x10f21d9c3b3021a 0x1cc40ba84851322 0xd0439f81750312) (w 0x2bc439f418982ea 0x1cc21a0c3f502ea 0x5d41a0840f890e 0xd0422082fe8683)) (q (w 0x6261fa818902ea 0x93c1a0c1750e61 0x2cd220ec189090e 0x1e7431089cf0986) (w 0x6242438009083a 0xe261fa838907ea 0x10764c881750879 0x107431085c50681)))) (q (q (q (w 0x6261fa81890712 0x228a1a0c4350d69 0xe262b485e109de 0x32221fac1750e69) (w 0x151427485df12a2 0x163c6458a82883b 0x6b45918951087e 0x6241a481e702ea)) (q (w 0xf54590854509d2 0x184430783bc835b 0xa4c063843f166e 0x6b40fd857d034e) (w 0x151427480110562 0xf541e880171642 0x5c3038684802f 0x44158835b083a))) (q (q (w 0x2c842a284e902ea 0x13a42a28b21150e 0x1cd40ba80110562 0x299c22f401182ea) (w 0x1e3436b401795f6 0x40c35b80750cbe 0x121c099812d1602 0x6240ba824f0e62)) (q (w 0x3a439841ad8022 0x5d40d6824f03f7 0x293c15b40118022 0xd240f384c0835b) (w 0xa4e00884850312 0x440868485131d 0x15144aa40118526 0x4417f429387ea))))) (q (q (q (q (w 0x1514149895102ea 0x121c17f429387ea 0x440ba873e85ff 0xef61c3873086b7) (w 0xf2a1fac61d0929 0xa4c0ba853f077a 0x4ae086812b00d2 0x12e425983b312bd)) (q (w 0x79c095882f06f2 0xa4c27581890692 0x109c224412b86b6 0x39435b8111065a) (w 0x5d439883bd01b2 0x62609580cf0526 0x3b406e839d0305 0x37609581890866))) (q (q (w 0x9da095c68f0e65 0x3761ad817501ba 0x5d406e848505fd 0xd1c0b840118022) (w 0x230c0ff40dd812e 0x37c09b80dd107a 0x7c00d84e281bb 0x16342688882803f)) (q (w 0x626461803482eb 0x319a0f3c4fd0069 0x12fc00f41ff96ae 0xba46334277896e) (w 0xbfe33b8c588527 0x17aa196c53f145d 0xc121adc2f51682 0x42c58943058642)))) (q (q (q (w 0xece185803486f3 0x10762b4856f13f5 0x1f4437886211365 0x103c00887370852) (w 0x103c2428732881f 0x2874447440f95ca 0x45c3144435963a 0x113a08bc33909aa)) (q (w 0x1284255873101e6 0x14842a183ae81e7 0x1bc430d858504aa 0x135419c810d02e6) (w 0x28d212ac40f0e7a 0x20d410481db045e 0x36c282818d0352 0x85c39a85670d6e))) (q (q (w 0x23642f480350fe6 0x17243f6847f1296 0x9542d785b10b66 0x1cc4362862f0956) (w 0x13540c5810d022e 0x1bc439c8339168a 0x116c21a873f0692 0x9ec286873081b7)) (q (w 0x1ff401a830b056e 0xae413e826a8317 0x17a410b8a35046e 0xd2439c872d0bda) (w 0x8de5258a388353 0x11841e480e912cd 0x1cf4018873101f2 0x293451a4255881e)))))))) (q (q (q (q (q (q (q (w 0x6a456785ef0b3e 0xc412a818b046e 0xd2439c872d0a86 0x103c39e84350e7e) (w 0x36c39984c5098e 0x28d4457418b89b6 0x167c56e823518ce 0x179c17682f50b32)) (q (w 0xd240d78035191e 0x30fc23485430942 0x1cf437887390e5a 0x129406d8733081e) (w 0x62c2558731095a 0xf120d4c4350e7e 0x1241d485d70722 0x1fd2024c6930002))) (q (q (w 0x27429082090f5e 0x2b6c0b9862f0136 0x1242b280230d6e 0x307c1e780e900a2) (w 0x11740d484c3098e 0x129425584ad0e62 0x1ccc19c818b0942 0x1cb421a873f01b6)) (q (w 0x103c39e86f10e72 0x15c4c1807c8093 0x4a43178521043a 0x3a4085881d1382) (w 0x1cc425083330de2 0x130c3e4873f0956 0x3cc35b409b8e52 0x9440b987f500be)))) (q (q (q (w 0x47c08b845d1122 0x12ac39884330666 0x247a02fc7c90e7e 0xe5c08d809504e2) (w 0x51465a40db8de2 0x25c187816b0daa 0x1ca419986f10a42 0x12ac39884a101b6)) (q (w 0x38c21a873f0216 0x26e394840f0136 0x16e403e803708ad 0x275c430812900ae) (w 0x1284085809b01d2 0x1cfc25587310e52 0x135402f407d886a 0x17e394807d0e66))) (q (q (w 0x1f639484d506bd 0x1cf439980e30061 0x186a04dc07d081e 0xf2426183a71976) (w 0xdc22b863f09b6 0x1a402b80e30d6e 0x4a42d985b9051e 0x3a4085886113ae)) (q (w 0x1ccc02f87290666 0x26c398807d081e 0x15e26b8b06806f 0x1ada01bc049006d) (w 0x16405140498876 0x15404389470156 0x2a9461986b680bf 0x26e1ee873480fb))))) (q (q (q (q (w 0x2bda051c0f50069 0x4b40998b01020e 0xefc3c5813081b7 0x1354086847d0022) (w 0x137a079c48507a2 0x2f0435b40f5983e 0x3a425d8015059e 0x1a424383d507a2)) (q (w 0x1cd429a83c6802b 0x11641c08393074e 0x1cdc00a80e90976 0x3cc39984870022) (w 0xafc40e8728802b 0x17bc14b82150fe2 0x10a43968c29114e 0x12ac178894901a2))) (q (q (w 0x103c39580110e6e 0x4dc0a88bcf03a2 0x5dc36b80890d6e 0x543988011052a) (w 0x1cac07987330e7e 0x1b5c56d82f7081e 0x47e207872b02ee 0x1cac0bb8b130dad)) (q (w 0x9d40a8418b881e 0x2cc123818b02b6 0x47c03a851f12b2 0x5dc36b8089052a) (w 0x11208fc40f0e56 0x1cd41f7818b8356 0x20f404b870b015a 0x22437880750fba)))) (q (q (q (w 0x1adc63280dc815b 0x4439b86f1015a 0x2b617b84ab0852 0x5dc36b811f006a) (w 0x1ccc207872b0e7e 0x47e00a873101e6 0x307c0d4c2bf0179 0x42c26e8729035f)) (q (w 0x74621487390e5a 0x6be21481af1249 0x1ca402383e31039 0x25240d781d1017a) (w 0x1cdc39c872d05e2 0x12ac207872b0022 0x234405686d6835f 0x1cb460f81af006a))) (q (q (w 0x1cac1f284c30e72 0x1cfc25584dd081e 0x1ccc00a8731023e 0xa0c39940ad81e6) (w 0x39e0738034823f 0x252208fc0cf023d 0x47c05641af85e2 0x5607980150e62)) (q (w 0x2b60fd80cf0505 0x4445a684cd0fe9 0x1cc4219879116ba 0x12ac0d780e681e7) (w 0x2b4399848501e6 0x54207872b0e7e 0x21dc36b40ad819e 0x134c5af86b706d2)))))) (q (q (q (q (q (w 0xd9c08687f50c02 0x12ac207872b0022 0x121400a80ad0e7e 0x132c44540f38e62) (w 0x4340f9411f87b6 0x54008811f0fea 0x1fd2079c0f30902 0xa2c01a411f89a6)) (q (w 0x4dc56d863883a3 0x2c0402d813283e7 0x16e01a86f1090e 0x23120fdc0151459) (w 0xe9c25587310942 0x32bc24380110e6e 0x87625587310022 0x1cca123c31f16b1))) (q (q (w 0x1cfc05680f3043a 0xf44b580aa843b 0x1f414a86b70cbe 0x31cc02d805108b2) (w 0x5dc36b81fb090e 0xf6056840f0e56 0x86c0b68af90155 0x23aa02dc087029a)) (q (w 0x272c30d83fb0b92 0x204c0ae80ab0822 0x4dc35b836900ea 0x7dc043805b02a2) (w 0x7ec04c803d18e6 0x2b4243873f043a 0x103c39581770dae 0x8244808224807b)))) (q (q (q (w 0xbc401e833f0612 0x7ec04c821d0de2 0x1cac0bb86d70e7e 0x299c56d403d881e) (w 0x121c01e8035025a 0x1cac0bb86d7015a 0xbdc35b403d881e 0x1cac0bb86d700b7)) (q (w 0x62c39a407d881e 0x1a0c641824f0702 0x20448a80ab0436 0x111c028807d00ea) (w 0x7ec04c803d0e62 0x1cfc05680f30e66 0x1cac0bb86d7043a 0x914055403d881e))) (q (q (w 0xb5c2da407d82e2 0x53600886f10412 0x88402283811909 0x54403e8097029a) (w 0x1b5c37880750102 0x307a03ec7330276 0x1cd458885ef0ae6 0x544114839b0a0a)) (q (w 0x6bc19f80bd010e 0x1b242db82bf05e2 0x7cc0668729006a 0x25424b86b7027e) (w 0x2b6c362816d044e 0x1cb4398842900fa 0x4439b86f10e72 0x1fd409d81770dae))))) (q (q (q (q (w 0x1f6399840f0e56 0x1fd403e84870681 0x2b400a873f007a 0x138410e81fb01e6) (w 0x25435b4015843a 0x86c1148947010a 0x4dc09c8521063a 0x1bc40a981591692)) (q (w 0xec3d0403d8112 0x83446f407d8f96 0xbbc10883591132 0x2b618a8034810b) (w 0xd209dc1a50069 0xaac01a413f8332 0x5463ee8034829b 0xd20c5c2a90069))) (q (q (w 0xabc01a4199855a 0x3c60788034834b 0xd206fc0df0069 0xa1c01a419f833e) (w 0x7ee144803483e7 0xd20d0c1a10069 0x6ac01a41a7834e 0x6c614a81b08357)) (q (w 0xd210ec3190069 0x213401a4221862e 0x95647280348453 0xd2135c33b0069) (w 0x229401a42718e02 0xa1e4ef803484eb 0xd2144c9110069 0x26ec01a428b911a)))) (q (q (q (w 0xaa64c08034852f 0xd2155c9a50069 0x2d0c01a42ad941a 0xafe14a8bce855f) (w 0xd216bc4250069 0x2a7c01a42f795ae 0xc5629e80348617 0xd218bc83d0069)) (q (w 0xffc01a43198e32 0xcee1b58034863b 0xd215dc2bb0069 0x23ec01a43419326) (w 0xd9e14a84f886bf 0x1a0a1b4c29509f5 0x29cc01a436b852a 0xe5e14a84668723))) (q (q (w 0xd2062c0c50069 0xb6c01a4185830a 0xe6e14a851e85b7 0xd2020c0410069) (w 0x4c01a401d803a 0x12e02580348027 0xd21d7ca9b0069 0x274c01a43bf951a)) (q (w 0x32614a80c8878b 0x98a075c0eb0069 0x75401a4263852a 0x5e00b803483ab) (w 0xf201ac0dd0069 0x219c383403d852a 0xdbc09440dd871e 0x1e94008879e852b))))))) (q (q (q (q (q (q (w 0xf1e0728bba871f 0xf4625a84bb003d 0x1eaa1a5c82b0695 0x16ea1eac38f0196) (w 0xc5a1edc5db03f6 0xbca1eec18912ae 0x64454842f385d6 0xc06311830087c7)) (q (w 0xf4a057c0cb015d 0x1eca065c0e501b2 0x1b8a1e9c2f1097a 0xb6410443ff89ce) (w 0xaac0df821b048a 0x7bc0f5806100ba 0x6842888ca704e2 0xed43d4854b05ae))) (q (q (w 0xac4008870d0956 0xffa02ec7b10bbe 0x152c3d480a3002e 0x1743cd8bdf12a2) (w 0x2dac1c4405d8f62 0x2544297854b0f52 0x9f43d8879b17be 0x2faa030c05d05e2)) (q (w 0x76c44f8271860a 0x10642b882d981a6 0x1eb44138389835e 0x184255805d05e2) (w 0x894458405d8ee6 0x174c2fc85fb04ee 0x443cb87aa80c3 0x159c030440f8f62)))) (q (q (q (w 0x18742a587a9081e 0x1ecc3d8870d17de 0x2e4c3d9440f80ba 0x1742078bdf0f62) (w 0x21d41b7405d8f62 0x1444098440f97ee 0x191426180510216 0x1046250840f0dc6)) (q (w 0x104443b840f0dc5 0x103e02e875f0ee6 0x70c162897703c9 0xdbc14a80d90d9a) (w 0x10461bc807b0e1a 0x2ee42a58a290361 0x70c162828d17aa 0xdbc14a80d90d9a))) (q (q (w 0x1ec386841106f2 0x6c63d8805d0ebe 0x17f42bf824506d1 0x98c2df876f0bf2) (w 0x2ee2122c2fb0386 0x9142a581e90f06 0xbec16285b30b6e 0x49c06c86cd0386)) (q (w 0xa540f4c36f0e1a 0x12845ef84ab0f66 0x1743af840f0362 0x22c44a142458f62) (w 0x144414782c5037a 0x12ac3d981e9048a 0x103c5ef870d0942 0x1d7c1b781b10f62))))) (q (q (q (q (w 0x1dcc0bb84e100ba 0x313a0d8c1b10dc6 0x1743af81b10216 0x3ac1b788388363) (w 0x9aa075c1f301e2 0x6c407583c506de 0x1e6a02ec05d0ebe 0xeec02e40eb849e)) (q (w 0x171407541b18f62 0x18843d881b10f52 0x1eca075c05d0f62 0x1ec438680eb0602) (w 0x23fa02ec73300ba 0x12ac0d782f1089a 0x6c610e82f681d7 0x7a611d823f115d))) (q (q (w 0xb4456784910a15 0x19f42b784090d3e 0x12ac1b6423f8ae2 0x19f434b823f083a) (w 0x167405f827d03d2 0x27c42b485710f52 0x234c16587850f5a 0xd8c12c826d1066)) (q (w 0x30043d983390186 0x21a205fc05d0e1a 0x16f42448bc5126a 0x15a400240c380ba) (w 0x17b45e585ef0b9a 0x14445fa892c847f 0x65a122c0b5016e 0x98e31885cd1316)))) (q (q (q (w 0xe94131819113f5 0x192c33b86670d2a 0x91464780d70c8e 0x110411f84a5095a) (w 0x2dac0c6802b0186 0x1eb413e87890536 0xecc3d982e70f0a 0x2fc117826706c6)) (q (w 0x150c19c870d1802 0x215a05fc73300ba 0x7440c540c383a2 0x1ccc07382ae845f) (w 0x2e1c5a8424585ce 0x9940f286e30366 0x1d7c16b851104b2 0x39c0a6827b04ea))) (q (q (w 0x226c0f242638342 0x2e3c371429597aa 0x91438680f9052a 0x9d43af82d70a22) (w 0x39c0a681fb04f6 0x39c09482630342 0x91639982d70a22 0x39c1d982af0e65)) (q (w 0x692122c2450ee6 0x230423142639702 0x9d62638587075a 0xb3213dc9fd07b9) (w 0xa243c74295815e 0x1ca40f986f10146 0x1caa144c7290216 0xb3632282c5806e)))))) (q (q (q (q (q (w 0x268c35b82431399 0x1cdc316858f0046 0x5541cf83a10d42 0x4dc23483eb1542) (w 0x12ec04481530a86 0x1104396873907ca 0xb3436b8625187e 0xec2de83490146)) (q (w 0xa241628295068e 0x7c5168cb28047 0x189422e83470046 0xec2de82c50692) (w 0x8c60483dc8047 0x28c37882cd0dae 0x6640d9890c8047 0x103418f82190e76))) (q (q (w 0x1bc31d80570156 0x66604c86b715b6 0xfec1c085430135 0x66403a813b078e) (w 0xd41ee80870942 0xc5c01184c30146 0x1bc40c48289052a 0xc8c1908374806b)) (q (w 0xf4204dc3d702ee 0x26c36b83dd006a 0x1bc439c83170416 0xb1414a80a30e5a) (w 0xacc24740358512 0x16142c7873715fe 0xd1c4fe861901f2 0xd242de8625006a)))) (q (q (q (w 0x130c14482c50076 0xbcc12f40238046 0xc7c5cc8946806b 0x204c56d80570802) (w 0x26e04c80370e56 0x1e2412d81930cb5 0x31741a9872902aa 0x2dfc18f83450a86)) (q (w 0x1ce400f8a2d0136 0xdc39582f10e5a 0x16a04dc6d7052a 0x16e09b815d1626) (w 0x4ee04480750735 0xf409d85f50d6d 0xdac15f821b026e 0x12ec044815902a6))) (q (q (w 0x8c22086d70136 0xdc312845d01d2 0x107a01ec03b0b7a 0xdc395803d04ca) (w 0x1cca011c023052a 0x47a011c023168a 0x12ec557403d899a 0x177c5b7873e8137)) (q (w 0x4ac011873d01e6 0x47e00a873c81e7 0x166a011c0f30046 0xbbc130829b042a) (w 0x3244291833e81e7 0x12ac39f85d30257 0x1bc426a810d09b6 0x1cc428483710e66))))) (q (q (q (q (w 0x15e43fa41938046 0x223c40484d10996 0x64c39e801507ea 0x1cc20c9c0230de2) (w 0xb620ccc023166a 0x2e343c4889f18fe 0x13ac39c85d309be 0x8c39880e30062)) (q (w 0x4439e81990e7e 0x85616281930e6e 0x64c39b86f11019 0x1ada10cc1990e7e) (w 0x24545a485790b22 0x39c15688a914c6 0x1bc432286d7043a 0x8c07180f709d2))) (q (q (w 0x64c39b80110e7a 0x86439581990e7e 0x135446a4215842a 0x235210cca630636) (w 0x8642bd8579007a 0x1bc439586450dae 0x1ca408981990e7e 0x1cf407180f7042a)) (q (w 0x8c0c987370022 0x22e447f403d806e 0x13842cc83510ace 0x4427480e30b3a) (w 0x8c398873f0956 0x3ac00941938b0a 0x1cac01187310e7e 0x86653a85e8842b)))) (q (q (q (w 0x13fc1c080e30785 0x19412582190ace 0x1494293839f042a 0xf4261872b0326) (w 0x1cfc255801109d2 0x64e01b80230e62 0xa2a021c3e50085 0x16642b38a6306ce)) (q (w 0x16142c7849501c6 0x13a401e84c30de2 0x298a10ac1930022 0x824009857b06ce) (w 0xcf45f8824b00ca 0x130c3788037092a 0x149c6178011007a 0x4e0c9821509d2))) (q (q (w 0x19603781110e75 0x8241ed843b0d6e 0x10841f7818505b6 0x1ada0c2c5670de2) (w 0xf6c21d846d0182 0x159c28281a70412 0x161459586d70b32 0x14742c780370e56)) (q (w 0x1c24274852f0a36 0x4c01e84c30de2 0xe040bf80188183 0x1b5c2ce82590182) (w 0x14bc01b872b1656 0x662c280230026 0x1d428287c10165 0x159c12c80190356))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c2cc859d030a 0xdc39585851656 0x14742c7858d0046 0x13a4009852f0a36) (w 0xd1c07383dc8033 0xdc26186f117e2 0x2fc2060c03d0022 0x5fe00883d7063e)) (q (w 0x130c00c80c10dae 0x6601b872b007a 0x1cac595858502fd 0x39406d40c1806e) (w 0x2e206dc6f10e12 0x159c1ab85990816 0x109c2ff8b8d08ee 0xbc423f873f0b62))) (q (q (w 0x2ccc3c483b905ce 0x1ce40678123161e 0x8c39884c30e5a 0x1bc088812882ff) (w 0x2c4c024847e830b 0x614086812917b2 0x1b5c26180db02fe 0xf426180190182)) (q (w 0xdc39580130a5e 0x189449140138e52 0x2a8c0a040198bbe 0x1bc400c873f0ba6) (w 0xdc008803d0986 0xe0c1e140138026 0x12662f81808033 0x5439f855101d5)))) (q (q (q (w 0x9ea060c0230e62 0x304312810d01ce 0x5425588770dae 0xf426186f10e7e) (w 0x1cc401b872b0026 0x43409540c18046 0x130c00980c10ba6 0x1cca009c6f1007a)) (q (w 0x8c39880131082 0x4c011888f023e 0x22bc02787fc8027 0x3061788388807b) (w 0x19dc26d825b0301 0x14bc0cb86610c62 0x17340758c2908ee 0x13ac4a585a30b96))) (q (q (w 0x36e0d780d305e2 0x252c06d85a51795 0xdc39580db85e2 0x8c398872d0e72) (w 0x100208fc0130942 0xc459a88690986 0x14bc31281ab034e 0xe042b384ff0a0a)) (q (w 0x1cf41a488ff0bde 0x177c2508731002a 0x47c27480230026 0x14140d384008257) (w 0xd442cf810d0ace 0x2cd407b84e10986 0x1cf41a480e30c4a 0x177c2508731002a))))) (q (q (q (q (w 0x47c27480230026 0xfdc14840e38256 0xb9c07180f78f82 0x177c08f80e70256) (w 0x13fa071c0230026 0x16bc4f183fd07ee 0x130c31285511552 0x111c1a480e30332)) (q (w 0x177c00a80230026 0x51c02d4015858a 0x264086817302da 0x1cac25088770dae) (w 0x12fc3fa84d1006e 0x1ccc39f8013096e 0x8c3988015015e 0x134069869a8027))) (q (q (w 0x112c1e586fd085a 0x561c184770032 0x134015842d11d1 0x235c45381df0786) (w 0x8742ff84a10796 0x14fc01183bd0e62 0x1b200cc0130e6a 0x18f4203805b8c8a)) (q (w 0x34405e862b0d42 0x2ad41a8859c817b 0xf0c10289ff0812 0x14fc50980bd0a7e) (w 0x14fc1e1804d0ad6 0x37606980dc81c7 0x6408fc3cb01c6 0x159c2b4873f0ba6)))) (q (q (q (w 0x1cc41de872d0e72 0x4c39a853f0046 0x2f200cc0370e56 0xf2c25483c3009a) (w 0x1cac39687391426 0x2ca40158253006e 0x6427b84f10b4e 0x14fc0118731077a)) (q (w 0x69201bc0130e6a 0xdc127873f043a 0x169c0c68b29019e 0x1cc400c84f109ee) (w 0x1cd429f8023077a 0xec41bd40138026 0x1a645658001004e 0x10ac1e7867b0cd6))) (q (q (w 0x4a000c5a7164a 0x67c0d2401984ce 0x1c05b89868047 0x10c44cf403784fa) (w 0x116c07481cc816f 0x4ae0288794817b 0x73425e87b90025 0x2f661180bd08b6)) (q (w 0x4c03b80710f29 0x1ec20a0c2590156 0x4a05ec10d017a 0x7140094147833a) (w 0x616469836c82ff 0x1d720c9c4730591 0x12ac1c74199953a 0x67628480110f9e)))))) (q (q (q (q (q (w 0x5620d3cc4d0cf9 0x21043af40f781ee 0x1ec00941ab8eba 0x8562de805c838b) (w 0x4a10cc0971101 0x7bc009419f833e 0x8e011801283df 0x4a09fc13f0025)) (q (w 0x152c009407380e6 0x71e0e380128487 0x62a0d0c1a10025 0x39c094424b8b6e) (w 0x99e2dc818a84bf 0x532050c0a10e29 0x8220a6c0df03a2 0x39c18e41d193ee))) (q (q (w 0xc6213dc0130fc2 0x37c117428981ce 0x41c0888794845f 0x7960f280128523) (w 0x8a0e0c1c10025 0x99c23d402381e2 0x174088812f00b2 0x16e4484847e80b3)) (q (w 0x444157818b0f76 0x120c3d284d50026 0x286202cc05d00b2 0x4a088c7951846) (w 0x4431080a10a26 0x4408386008143 0x24d40094107890a 0x4be08181090306)))) (q (q (q (w 0x231a0c5c1eb0025 0x2544ec41eb8ba6 0xa56015865684cf 0x1f0a157c7fd007a) (w 0x4a159c5390a86 0xafe0c181c38386 0x956145813f04a9 0x29f2145c5d3054d)) (q (w 0x4a153c75f0076 0xa8c1ef42898512 0x1a7c41b866b1766 0xf0c02686a50dee) (w 0x8d425184a90796 0x9862cf82610b32 0x1bdc41b866b07bd 0x27da151c4a30952))) (q (q (w 0x54c45880cb00de 0x596044816502ae 0x5ac09c8bd50025 0x43403780950156) (w 0x134c42281650112 0x2c4a0b2c6f91152 0x4dc367416b821a 0x594065815302d6)) (q (w 0x134c42280890df2 0x50c0e840cb9152 0x5b40b98a290272 0x3a453e80cb0026) (w 0x25403781090df2 0x1ac404489a68287 0x4c150811d0432 0x2d2403788a90196))))) (q (q (q (q (w 0x1da208ec6f90286 0x47453e82a7090e 0x1be03781431782 0xb3c1be8abf0d1d) (w 0x3a43b4848716da 0x1be43af8a7d054e 0x20410c8b48823b 0x4c367807b01ca)) (q (w 0x1bc08e80cb00a2 0x12dc422406f8df2 0xf4077407b897e 0x12f408c40cb83b6) (w 0x47610287968233 0xf5203ec0af00f9 0x14c41b9414386ee 0x5ae2ae839682cb))) (q (q (w 0xf1a0e8c55d03f1 0x44538407580ea 0x8162a0825283f3 0x2fc210cc5590479) (w 0x133c2da423d8022 0x186004806084a7 0x1052150c5410795 0x2b0441842c58ade)) (q (w 0xac4436878e8593 0x9b400942b183e6 0x9be137801284db 0x4a0cdc19b0025) (w 0x151c009427384e6 0x9a61348012859b 0x4a0ecc1d90025 0x1dc009407980f2)))) (q (q (q (w 0x1c6038801280ef 0x4a0eec1dd0025 0x6fc00941bd837a 0x68e0d18012837f) (w 0x4a0f0c1e10025 0x5fc294401383ae 0xb3e05d862683af 0x77c47f829911ad)) (q (w 0x2ca14cc3870956 0x1de041826f00ee 0x275c43085b30669 0x163c11e42d1982a) (w 0x2b446742d7868e 0x2b6078833f02ba 0x5441d78225062d 0x2843bb415181e2))) (q (q (w 0xc0cb415d8022 0x18d431881010cc2 0xa7c61382e905de 0x76c15b81b7053a) (w 0x1c82001c27d056a 0x32440b985b100aa 0x2662080c10d09aa 0x161c2cc41b782fe)) (q (w 0x13a41668500853f 0x4c40878182856f 0x1cc0c142db9876 0x60a16dc2db05e7) (w 0x66c0f242f781b2 0xc061778c5a85f7 0x15e445581471389 0x4f609e88648633))))))) (q (q (q (q (q (q (w 0x43e08781c313ad 0xb3427481a3126d 0x7bc0e9818a8387 0xb1c0de820883a7) (w 0xa363c7885f051a 0x208c40e828f057d 0x4e420d8182857f 0xc760b78173026e)) (q (w 0x2182191c17f1729 0x1e417d4335851e 0xa3c17e818304da 0x43c0bf85b70b72) (w 0xb441a42fb836e 0x19d4192402d805e 0xbe2b483ab189a 0xcaa192c2ed17d1))) (q (q (w 0x7dc10085b30b6e 0xbec0db810f02fe 0x41419a42018666 0x7840a6818285f7) (w 0x24ea0f0c07300f2 0x644279432b859a 0x51c48543358aea 0x176c00f858f0412)) (q (w 0x2430b81bb0c32 0xf6405541bb89d2 0x2f3440c82590162 0x22c42ff40b18b0a) (w 0x296c198433d8942 0x20b422582311666 0x243b8833d09b6 0xd9e26a87528663)))) (q (q (q (w 0x51c043826f0459 0x1bc19f85f70be6 0x1d6460186db0202 0x18942e985430012) (w 0x47c0e543698b7a 0x1d741b488dd0ec2 0x116c28c85430eb2 0x15ec0a38500823f)) (q (w 0x1cc03c81828397 0x2b0408f876286d3 0x18942e98366823f 0xda208fc11f0b7a) (w 0x42c4118131051e 0x189408f8489054e 0x7543b0411f8b7a 0xd0414481a10942))) (q (q (w 0xac2144c75d043a 0x956089829704aa 0x37e08280df04d5 0x37c0f982a905b5) (w 0x47c14482550912 0x37e2de86250012 0xf5c36d81c50161 0x1d8c50a81eb063e)) (q (w 0x922058c0df0eb2 0x44c14681f7068a 0x2c606f80090162 0xd1440e81bd0491) (w 0x37c05882a70216 0x93c06d87608163 0x1d643ae876b0332 0x47e26a8922820b))))) (q (q (q (q (w 0x2c456080df020a 0x1ea20ccc45b0a32 0xc4255882701b6 0xf24034892a81b7) (w 0x36c3cf879b074e 0x1dc2124c5431582 0x92408242559532 0x954170816b1582)) (q (w 0x2c40cc84890a86 0x4344fe41058b7a 0x1d840d084d50676 0x37c004875d049e) (w 0xa1c08280b10096 0xc43af40b1820a 0x2c414380df8eba 0xf3a058c543020a))) (q (q (w 0xba43c44105936a 0x124272844306fe 0x2b0c55a8587053e 0x137c270848b0172) (w 0x9f45648a971582 0xc28788f68093 0xd441a6859d115e 0x12205cc27d1592)) (q (w 0xd520ccc5431456 0xc04457803d0526 0x6641ab8101063e 0x4720ccc5431456) (w 0xc1c380dd158a 0x7fc0ed827d1592 0x76c105878905d2 0xc7c19f88af007a)))) (q (q (q (w 0x2408684d51922 0x174c2a18a2b08b6 0xd5418f8c908007 0x12c41e684c8823b) (w 0x47441586ab0d66 0x116c26f84e10916 0x43426a85d30bbe 0x4645d28c70823b)) (q (w 0x17c0d985e50e76 0x9bc18d88af010e 0x1b8418f833f038a 0x43408e81771922) (w 0xc3cf8ac909aa 0x150c515827d0012 0x83c2b040038ba6 0x1dd42bd833080bf))) (q (q (w 0xd1c3fe81db04ba 0x434648831f067e 0xc3b8877709aa 0x28ac22d80090ba6) (w 0x9c2001c5430162 0x209c64a8b590056 0x28ac0cc865b010a 0xc7c0ed411d8a86)) (q (w 0x1f1405c81010f12 0x4742a18a2b08b6 0x209c25580c0823b 0x28ac22d811d0183) (w 0xc7c080411d8a86 0x1e9c32d8c95055e 0x20b457e411d823a 0x40418f81db0196)))))) (q (q (q (q (q (w 0x1dfc3b887770956 0x150c5158003023a 0xf2a001c45b0162 0x34c0168835004e) (w 0xd3c62b83288197 0x76c06880f90642 0x2dac44f8789025a 0x1eac02480cb0172)) (q (w 0x9f4560803101b6 0x1262a18a2b04aa 0x158c43b834b06b1 0x5540bb82650c8a) (w 0x1e7c3cd82751592 0x9f45608a2b0092 0xc244854304aa 0xd02001c0b10b7a))) (q (q (w 0x24080833f027e 0x4fc19d40498096 0x32e20089fd0173 0x2459a84c3021a) (w 0x4764fe833a81b7 0x1242ef862501b5 0x9c09040498b7a 0x2bf450983cb0d3e)) (q (w 0x1e5c1c38b250ad6 0x1eac12287a909ca 0xc45158ac10092 0x71412f40498a86) (w 0x1e9c2e98c030dc2 0x189406540db8a86 0x135408680db0bbe 0xc02480090b7a)))) (q (q (q (w 0x85c1908adc8197 0xf5c1f48359098a 0x99432285631656 0x1e6c0aa8a1702ee) (w 0x150c024879f0196 0x12600180b11582 0x159c0d087970ee9 0x12844ca85ff0682)) (q (w 0x33c477801c8163 0x7540d282ab0eea 0x324419f8221027e 0x1ddc00485d30162) (w 0x47200ec10d09aa 0x12c18587750342 0x1354086801d0c4a 0x16f4024877104aa))) (q (q (w 0xe00185430012 0x7636d807b00dd 0x1e241ac820d05b1 0x7a024c031113e) (w 0x1f2a037c2510392 0x33c07b407b82d6 0x1f0447f844b05ce 0x80a058c4ab0702)) (q (w 0x9f434e80cb891a 0x10742b88a1e81b7 0x424111411d8ac6 0x2e605c83168243) (w 0x96413680190309 0xce4080418586c6 0xc5a0e4c0030333 0xce41b1826d0032))))) (q (q (q (q (w 0x234c4de41d58766 0x96413680190b3a 0x9441a41ff86c6 0x9601683cb004e) (w 0x2d40d9836903c9 0x63414a8627125a 0xb9c1b0889f0f12 0xbec1b4892a816b)) (q (w 0x2fc06f42038006 0xc2a180310406 0xe0e485bd0912 0x4c409981091749) (w 0x14ec1d383c900d2 0x1224001879f0f36 0x1d82001c1c90b7a 0x2f2a06fc82701d6))) (q (q (w 0x30d2042c08509b2 0x21402941c98ae6 0x196c015827d057a 0x28945314085992a) (w 0x128425186ad0816 0x12ac47e89028407 0x227c19c8920841b 0xd8a0f7c1ef031a)) (q (w 0xbd4002420f84e6 0x163c48835064a 0xf2c07182610409 0x1d8446e80dd01c7) (w 0x37656087650eb2 0x21c09485f505ed 0x138210bc1c51626 0x80e54b84df0406)))) (q (q (q (w 0xe1c0fac1f504b9 0x7d43ba42218dca 0x80c11081771192 0x22c40fac88708b6) (w 0x2a8c3178209042e 0x18942e9810d09aa 0x102c2ab42038b7a 0xd5c02482a305d2)) (q (w 0x12654b84df09c2 0x179411683f30841 0x12210bc0870166 0x303c0ed40498de6) (w 0x9741e5804d01a2 0x116c012838711ee 0x6041908218809b 0x221c02680488443))) (q (q (w 0x34416484448093 0x941e5825d00d6 0x12436e88c90eea 0x85c024c27d08b6) (w 0x22c431782090416 0x1ae2ef84d5021a 0x1aa068c68d0099 0x174c28484d51546)) (q (w 0xb34297820280d7 0x7c173828a8407 0x146c0ed89c70f12 0x5d450a81eb063e) (w 0x1ef20bac10d08b6 0x221c22d80c1009a 0x1dd414c877e83d7 0x82c0ba81eb045b)))))))) (q (q (q (q (q (q (w 0x43426a82d711f2 0x80c0bac52f059a 0x941c380e283d7 0x7d4137820881c7) (w 0x189408688b10c5e 0x5d426a82d70b7a 0x37429782cd03d6 0x5d6560852f059a)) (q (w 0x1dac2e98c030039 0x3742748a4701be 0xdfa00ec7590a86 0x16742cc847704b6) (w 0xb8c2c2842701e6 0x8240b7823d0596 0x13ac13e81cb067e 0x37607582d709d2))) (q (q (w 0x1e240e282e7042d 0x51c1eb81db0dda 0x18940dd88f9063e 0x37407582d70b7a) (w 0x284c00a86a281bf 0x13fc26d8381080e 0x31842cc8567067a 0x72c19f823d0b0a)) (q (w 0x13ac28485df0ba6 0x1200ac2d709d2 0xc7c0ed88af16ae 0x54312877f0376) (w 0x28ac27585bd004a 0x7646038128802b 0x161447c8527028e 0x16f406e859d0c4a)))) (q (q (q (w 0xc16b84e90012 0x135400a80df04b2 0x7422d8ac1021a 0x240ba84e9148e) (w 0x60a00ac5430006 0x2a42fa806b0336 0x13402481c502c6 0x43431782090416)) (q (w 0x30428484d505ae 0x13622d8543110e 0x132035c27d01a1 0x82c02487bd04de) (w 0x24035862f0412 0x142426a82d7021a 0x150c44380c10006 0x100c037404988b6))) (q (q (w 0x97406781db063e 0x1243ba822d1162 0x135416b810d0012 0x54001845b0a86) (w 0x240ba801d1582 0x9dc48a40158006 0x8f445888690b1a 0xcfc2a182d701ba)) (q (w 0x7616684e90396 0x16a4024c58f0631 0x135c2678277003e 0x150c60186e3003a) (w 0x3ac05782e10ba6 0xb3427481ab0012 0x1ea200ec0150006 0x150c443803101c6))))) (q (q (q (q (w 0x540d58ac1003a 0x207200ac0150a56 0x76001817f0226 0x124c17e85b90325) (w 0x24ec3b384e90396 0xf82026c17f059a 0xc00a806b82fe 0x2a61b48130802b)) (q (w 0x30600a8a1d0ed5 0x346199817f03e1 0x30600a80030182 0x12ac46682050ec1) (w 0x182430581fe81bb 0x163c2908bd70012 0x4c206fc0030012 0x234c30d846f08ea))) (q (q (w 0x14841b1826d03b2 0x37c29385250382 0x37427482cd0672 0x5400180090a86) (w 0x5400180d10182 0xd942c281e28183 0x34630f831115da 0x7940c68921113d)) (q (w 0x15ac2b687fe81bb 0x167c10481e90812 0x96413680190b3a 0x284c1e5806901ba) (w 0x3443de89e516f6 0x5456080030012 0x2b04012865880d3 0xa94067825c81bb)))) (q (q (q (w 0x1ef415c80f909aa 0x1a406881b303ba 0xb34297827d0012 0x5419c80150006) (w 0x1a6060852f1456 0xd840f7811706d1 0x34419c81fe81a3 0x150c03484d513e6)) (q (w 0x1a600480150182 0x76c11f823306d9 0x252c106889f0b92 0x9f422d81ff05ce) (w 0x130c01285df141e 0x3462558543166a 0xf4006823101b9 0x342006c543115e))) (q (q (w 0x1424004800d063e 0x12ac22d80150006 0x75a006c0690182 0xb8201ec1b70b6e) (w 0x1a600680151842 0xc43d485690409 0x25ba060c52f059a 0xccc163803d00c6)) (q (w 0x3040db85b702fe 0x12ac00a80030356 0x4b201ec069001a 0xa0c0678063825e) (w 0xf42de8489017e 0x60a006c015001a 0x7ec09f801302fa 0xd7c1a080230496)))))) (q (q (q (w 0xc10e80e70362 0x30ba009c00d0012 0x4fc0c182090b1e 0xd04011824b03f6) (w 0x87407381b106be 0xc004804b0026 0xfe41314013801a 0x6842808503180e)) (q (w 0x1f9a00ac4e9059a 0x140428185670702 0x1b2011c4e90342 0x15b413c81950cc6) (w 0x23dc35283a50812 0x9e1c382a1004e 0x1a9412d887d0b15 0x298c2b3859f0b32))) (q (q (w 0x201ec4a10952 0x229c0ef89c3004e 0x87401e4001870e 0xe1c47b8a130002) (w 0x21c13780b2804f 0x8e1668022807b 0xc5437281c50549 0x8c255887701ce)) (w 0x1a6255800d0006 0x12ac12780230ee9 0x4c006800300d2 0x27))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,164714279970301535528148760642368930586676),(1,15436775545),(2,309517050045161398259471777796),(4,163),(5,216060880781411),(6,116556353413173),(8,2040039),(9,968390481003094101),(10,1135034115060039732),(11,118757189099572),(12,12953460911),(13,119860593524871),(14,118211728564345),(15,14631420108),(16,32038895677778925147488278),(17,8523427155094132138036),(18,57178296066053),(19,344385862047618912224096226670558736556084),(22,37936842579973),(23,37782843027599539099312174),(24,66527433515093),(25,16913375373),(26,1012672734978306524923184807953),(27,262474118335225248024327528467),(28,120958896783493),(29,139102516093015),(30,114360820310152),(32,10000318516),(33,8707908163813708038221),(36,5132041435188871993889176549957794),(37,16912449588),(38,9335092958719466987682),(40,14899970195),(41,28412966872745219692077060),(42,15436669071),(43,113812205387921),(44,74960337458485693562667060),(45,9740304245018348011524),(46,14362280022),(47,6979821613),(48,17181941996),(49,1769620),(50,968382782677065863),(53,1892535),(55,118211191750806),(56,9731907719),(57,1122439),(58,107763146563717),(59,114360820310149),(60,1122437),(61,138551350878261),(62,68177841971287),(63,14647106643980540108804),(66,309517050045305530491253219381),(72,74961518311344329976873080),(77,959379433189441681),(80,2040001),(81,14295408692),(83,1139531665762648237),(84,14496743570),(86,860276599404142644),(87,8322211925),(88,1135023667551379541),(90,636359517836729459626865639428),(91,56630687481875),(92,11678269492),(94,1139547055301206136),(95,117660696887351),(97,959349193935314996),(98,7231862344207974834228),(99,71335183677961896652873934),(100,75566202618122520841379893),(101,53882311630898),(106,562985691509088288),(109,20605184112748541431718848791532986421),(110,31435834693498514471796742),(112,14295408774),(115,1220660),(117,8560320643241081315381),(119,3911124121526621863942),(120,10000310324),(121,4058752106315032969261),(122,14610298735772322775072),(123,9298113884585129574540),(127,3468379745205874638852),(128,15436800190),(130,262470492037476332793661702193),(131,16711868563),(135,12953510023),(136,74961592026239939153789048),(138,100615448477828),(139,14429986963),(140,139103053660244),(142,2535563675179957981884139044266001),(143,17181630647),(144,131401774137487),(149,9150584980632486576248),(154,8523251542751781896334),(157,623984953737936365646500634677),(158,945858736152543379),(159,11611185204),(160,74958787918476552711372849),(161,1139537163924963430),(164,76473745037604994591277078),(166,11007057972),(168,932335293691895860),(170,468430991934283792),(174,16710942784),(175,74962108715263623284949125),(178,56631627538511),(181,105561505751093),(189,80274080735366),(191,15503646887),(192,57180980633648),(193,9798992004),(194,7121298999746052816988),(195,67625804152854),(196,103915527094324),(197,127554490237064),(202,1315079681447600132),(203,1315106069726666756),(204,15436800193),(205,11611185285),(206,1135034113918435421),(207,11074052148),(208,15369281588),(209,15369281669),(210,103365100077108),(211,122106119953543011462660140),(212,8052371654595078839085860173291541),(214,122105418783585388774916118),(215,563000535318700052),(220,32038674285319895036256262),(222,12282355879),(223,11745419399),(224,15503581351),(225,127008962683013),(226,1187977),(227,15503515783),(228,4612140932572455116853),(229,1139538264443338925),(230,1139547059529613432),(231,68726389776452),(232,4575346525265165926444),(233,8560325178182092259462),(234,12953337908),(240,15637487668),(241,11879170152),(242,96768164659336),(243,16980287540),(244,61026586763311),(246,14497276040),(248,118210252169382),(249,12282388532),(252,9298285040064949387454),(254,1139536064412590180),(255,8191223667921345855592),(256,1040449174620266658),(259,468430991934283783),(260,102266259734690),(263,106115624304785),(264,59927746158624),(266,16711860310),(267,6936768500367971459208),(268,274853519207739438184538759212),(270,16980090932),(271,1153060605781311650),(272,2251604988364620350470986767138860),(273,131401304367238),(274,16778911919),(275,8191345249715840270484),(276,1153060609606778932),(277,8560320698772324827284),(279,12617670708),(283,468408999554179094),(284,30239925592079),(286,1071983719806927038),(289,16712016101),(290,125908443381812),(291,860256252667011104),(294,1040455773099253903),(295,8389435477),(296,118211393077398),(297,15436832958),(307,9150283198226370691192),(308,11879702673),(310,12953460909),(311,11879686289),(312,262473513872351470606270898180),(313,12953460881),(314,57181517570127),(315,16980353230),(317,1581108),(320,549493036447866899),(321,5839167508),(322,47832447107091),(323,1499188),(326,100616857993366),(328,1117010915222388856),(330,378322711207911430),(335,59380608065615),(338,14429618312),(339,1139528365683712054),(342,14429610036),(343,3099332257800228478997),(345,16644882537),(347,129757876101284),(349,9445872498501812912180),(350,2150183032292170063380171517632533),(351,12282151044),(354,11954053169646232191025),(358,15638257893),(359,378347999841009668),(360,69823657405493597389119638),(361,743162664973017148),(362,1237124),(363,127008492748975),(366,860284847150874779),(367,37782916828106974120386613),(368,138552828133500),(377,9799016580),(380,75323526668375),(381,12953510035),(383,2150183033198864486649485104529412),(385,120410818969748),(386,14352044306644888641580),(387,126459139006569),(388,122058542899342),(389,563016480653484084),(390,83022859837526),(398,8191210147225114165380),(401,15503728823),(402,68723436593172),(403,68725651234869),(405,127008962560166),(406,68726255534148),(407,1139536064413335652),(410,4612154448320548741165),(413,95668518797364),(415,12819202210),(416,16979886132),(429,563017027187785773),(430,633892399334489998594207637526),(431,16979746868),(436,1196169),(437,76170444067899766597582901),(438,1126004367427338288),(443,1139537163924217958),(447,37480722248663321169739820),(454,3837386693622905561120),(455,116556286443604),(456,990909030104334388),(462,1040450275608510599),(471,137999716352052),(474,68726255485013),(479,116009483796532),(480,589328980125787105439928926342),(487,15053020595190753755202),(488,14832804046),(489,66801047699485813583093813),(491,4362584081),(496,1499302),(497,563006585048571949),(502,6979690533),(506,1139547609822363810),(511,7895855050620284878913),(513,139101979771028),(523,932341891499958408),(526,11954053169647574483014),(529,1712272),(540,1135033558257049705),(553,8117526774611486638166),(554,8389353559),(558,1794261),(572,68726724984891),(588,991339),(590,468430989786751023),(591,139103120875733),(595,309517049787010546424902369284),(599,68723436593188),(608,1040450275608117380),(627,68726255263761),(630,37782953708079925550268453),(634,122602459422742),(643,623991905946860888497117528197),(651,468430990793498671),(656,106115557081250),(661,963886881375723584),(667,118757323317381),(679,391851654649405462),(682,9933226007),(685,66527634972742),(687,9335178530960543432866),(689,59380607754257),(704,1139547610224754860),(705,138554371571884),(724,8781695141208057888974),(725,56631157776435),(738,17181909205),(746,57180443566087),(754,932341889620869256),(762,96766755176583),(787,378313914779222020),(788,122058542596243),(790,1787965337157812228),(791,14899699862),(793,1823994134176776196),(800,3318025),(802,6308765713),(804,3252501),(808,68726725025851),(809,9445872513899271258321),(813,562985691240636452),(821,3350821),(823,3252519),(827,14352044320389790793794),(828,1783483730447679532),(830,1819512527466643500),(831,1842030525603495980),(832,37782916774043436552929324),(836,9999908916),(838,454899300049502253),(841,3252549),(847,14942340130748496445506),(848,14610298737421724516418),(851,1837536825943212090),(852,262463237744553761983627837444),(855,3318111),(860,563007134804353069),(895,15906668685),(905,33539064520742),(907,8389509221),(911,495453140528414807),(913,60480052568151),(931,1117012568181407864),(937,137454390329527),(950,136349576503416),(957,563000536124137532),(964,32989040254996),(972,68726456885296),(977,57179302453255),(992,14228693133),(998,2150192939741899187634674007064642),(1000,56631157776466),(1003,1035927977974374454),(1005,1139548160517644349),(1009,1071978769857044646),(1013,108313439240333),(1019,9335016377178527531072),(1022,34088551882774),(1024,50583374045204),(1032,141303955292224),(1034,106113208074382),(1037,141295566651456),(1038,12282282134),(1050,30240126828564),(1051,262470492037476332793191841836),(1063,77380587498732848208527522),(1064,14905446628855973863456),(1068,47832917008403),(1069,2150192939741899214657921575600194),(1070,9335043388884110295188),(1073,103366643581068),(1077,116558367064148),(1080,68726255484988),(1083,6174547985),(1091,125351507066965),(1097,8389378125),(1103,32989040255012),(1104,11990861078954968186946),(1105,563007134804443172),(1112,139100905914530),(1125,117661570228358),(1126,1026920778988101686),(1129,138000387637410),(1136,792729751416569992),(1139,4058752127208035762198),(1146,13892968602),(1148,1153043562075881634),(1150,68725651431484),(1161,8228040575630760312968),(1162,120958896709765),(1171,56631627538470),(1172,1040437078246555702),(1176,1035933475532513344),(1190,14295687315),(1191,15973728443),(1192,16712007893),(1207,8560329705974331129990),(1214,468430992404308006),(1221,68727664844860),(1223,14496743557),(1227,56631157776406),(1231,56630687973398),(1233,9445804949457486725286),(1251,120410953269398),(1255,140752388104354),(1262,1499314),(1264,1130533264211607716),(1268,1026920778719633462),(1269,1026937271394050132),(1270,1135032458745421929),(1271,1324114371378864147),(1274,1648378493358686247),(1277,11953958589106255134790),(1282,60480119677005),(1283,136354408792184),(1291,6912925764),(1294,16980304065),(1297,8486529149602854748182),(1306,3910998008641286946860),(1307,139103523479740),(1318,68725651152941),(1319,14905446628856175190060),(1322,468430992672219143),(1323,468430992873758767),(1325,468430992672809039),(1330,123315045764143296235012162),(1335,1044962120431952038),(1340,68726456885333),(1343,119687567139854179998466081),(1348,1576312102623821902),(1360,8389378139),(1361,137454457438383),(1367,990904630581035153),(1368,309517049860865112452306141250),(1373,563007134804754509),(1376,67),(1377,468430992672677920),(1378,57181517504580),(1380,463906499438460975),(1385,14228578388),(1388,119860593008773),(1401,1826908),(1405,14496702599),(1409,77380034145969475148890263),(1410,14497276052),(1416,56631157776469),(1422,16980287681),(1429,60480119382033),(1430,59380540940324),(1431,8389238816),(1432,563000535318634528),(1434,8389378133),(1439,9335178526562497036436),(1442,1761493),(1444,9335043388883439091857),(1445,119311306784854),(1463,16980304085),(1464,12282380454),(1478,76473782453511247064703009),(1480,752158319288533062),(1485,1022438075987951764),(1490,10000318548),(1492,9150575955842388123768),(1496,563017030610559046),(1497,15089819494550180372486),(1509,563000534513369133),(1510,16040902799),(1512,10134519862),(1515,17181450428),(1520,136349442162808),(1523,1130524467044843668),(1527,16980582632),(1532,57179302404103),(1537,1139548151658061841),(1545,130306893258900),(1549,9150611947251850453074),(1551,14610298740171107565634),(1552,2072769),(1553,136349576364152),(1555,14905446628856040955950),(1558,1463728156904374316),(1559,1071984270166999175),(1561,120960574783635),(1562,563009333223759925),(1566,91812912341014),(1567,51682885427219),(1569,1031444175731146949),(1576,14295416968),(1577,5571412163400812912710),(1587,32040297616812779986280454),(1594,9335119967121145446562),(1595,103364428988509),(1596,2150170652891555898194182166396972),(1601,50583374045252),(1606,122609238196278),(1607,3099323250600973582342),(1610,562985691240636436),(1612,105563250786368),(1613,69823804943402543954854023),(1614,1026899886589313089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722149 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1dcc3d68785004d 0x9143d440278a86 0x142405782e1004e 0x9e009800d0006) (w 0xc444380010f51 0x14ac56080230a86 0x2dc2000c4ab0a12 0x4013402382fe)) (q (w 0x9ec009800d0006 0x71c0324001801a 0x10c1bf400d8772 0x16742cc825b0ace) (w 0x8f4165858501e6 0x135416b833f0412 0x72c3ae827d0a86 0x13ac27482cd009a))) (q (q (w 0x1e9c3b880030012 0x88459540138002 0x9e13283d70c8a 0x464021c26f082d) (w 0x7143178b490412 0x4004810d174a 0x9c3708003001a 0x9f434684d505ae)) (q (w 0xc284801d0eba 0x4c4f5879d0f4e 0x191a009c0010ee2 0xac06b82af060a) (w 0x82c01bc037003b 0x2426a82d711f2 0x32543d080030a12 0x189408f875d0cb6)))) (q (q (q (w 0x4c3b885bd0bbe 0x1ac00140138002 0x21ac08c8914809b 0x5c40b788b10132) (w 0x7a032c00905ae 0x133c2d481190092 0x72c19f806509ae 0x1b8400482cd09d2)) (q (w 0x174c27480c91806 0x4c001804d0a86 0x4ca024c0010ee2 0x1b840e28afb174a) (w 0x1243ce868d004e 0x9f42de84890a86 0xc284804d0eba 0x12600080130ee2))) (q (q (w 0x60419082110431 0xf5c2b18b2b09be 0xda032c17704ca 0x1e24034c0850322) (w 0xbc4026875d0cb6 0x4c3cd804905c2 0x1e8400185090ee2 0x12661080138002)) (q (w 0xccc0bf81f10401 0xda40a2812880d7 0x43408b81ff02de 0x150c00484d50672) (w 0xea45fc406d8026 0x19bc4f7862c8183 0x34659780f48193 0x84c0cb8a7f0f31))))) (q (q (q (q (w 0x20d43c483250cd2 0x37e61f80ff0c66 0x13644e780b50309 0x32406880df0986) (w 0xce42a180250692 0x1e8428485430baa 0xc035875d0f02 0x12035c0010012)) (q (w 0x1ff406b8237005e 0x1924337807f13de 0x1b4035879a800b 0x4c00080490f4e) (w 0x196c0348c948027 0x135416b80b8805f 0xd2400980030012 0x1240ea87708093))) (q (q (w 0x12600080130012 0x1943708689002d 0x5e2de84890a86 0xd1c04b826904ad) (w 0x5a034c58f0382 0x12400980030a12 0x5e000804d0eba 0x400b827b0ee1)) (q (w 0xccc16840018026 0x31d42ff40138226 0x47c0098624802f 0xccc3bf401389aa) (w 0xabc32d40498ed6 0x1ae5a28000809b 0x5ea026c04d1929 0xb7c3b0406d80e2)))) (q (q (q (w 0x1c63b58759119a 0x2d632d80371929 0x4a206bc0e9155d 0x22c400b40e386d2) (w 0x2426a83f4802f 0x121408380a881e7 0x128407940a9821a 0x25c5f08b4881e7)) (q (w 0x2412c81410bea 0x40413782dc812f 0x55c0c1800d0bea 0x135402882e7122a) (w 0xcfc18e400d8012 0x3d60048081010e 0x3d404b800d06a5 0x1bac26a810d00a2))) (q (q (w 0x3607984a107ae 0x2a8c317801700dd 0xc7c26a810d0202 0x2425085d3001a) (w 0x116c0748452801b 0x1c5c3dd40178866 0x12ac00b87a4812f 0x3600684a10f9e)) (q (w 0x3200bc2430b85 0x135416b400d8152 0x41e1a3810081e7 0x1b40c1803f042d) (w 0x2d240ab85f5026e 0x21c137831b03ee 0x9a4470403f8012 0x3450e877c80db)))))) (q (q (q (q (q (w 0x1cc5f0400d8f9e 0x87a089c1ed160a 0x1df43e783131036 0x3a458241198012) (w 0x3425587a51696 0x19e2006c0a908b6 0x82208fc2ed05ea 0x24469412f8012)) (q (w 0x51e00488b08283 0x14820abc0090311 0x2447c41638012 0x5ee004884e82eb) (w 0xcea0bec009044d 0x2442e41818012 0x6260048b48830b 0x157a0c8c009067d))) (q (q (w 0x2426041938012 0x6ae004831c832f 0x2e20d8c0090401 0x240a840b98012) (w 0x2b600480ac82a3 0x1d1a004c0090519 0x2cc02a83f1138e 0x1540b641b38156)) (q (w 0x43421d813708fe 0x4b406c836880ab 0x6643be40d98262 0x2f840b0817c82db) (w 0x17942fa81b30156 0xf5c37580f504de 0xc7c0c8805506d2 0x5b4080810d09aa)))) (q (q (q (w 0x4060e38c9a80ab 0x5140d5826d06c5 0x5bc1b482a501ca 0x39626a8339022e) (w 0x71c127832b0f75 0x3943be41178772 0x1f040b180f681cb 0x68c29285070b1e)) (q (w 0x1eea07bc4e9059a 0xa4423880f7076a 0x177c0728123024a 0x44c24187a50232) (w 0x39602a800d0efa 0x1b40a38863025d 0x9dc053801a81ef 0x18bc04e8147025e))) (q (q (w 0xee44e380f309aa 0x2f841dc81c700ce 0x9da033c349024e 0xf413780ab0826) (w 0x18bc09780f50312 0x94425f8090813b 0x71404e406f80de 0x1bc18f83d70dd6)) (q (w 0x13543178147025e 0x19c1a4805501e6 0x4aa033c0e500aa 0x1794210813b07e2) (w 0x2f8413780f5007a 0x21c4138829a807b 0x1be13e82f107ae 0x1bc37581c50079))))) (q (q (q (q (w 0x1da410581af01a6 0x3cc26a801302ea 0xd2431287c7001a 0x19c3e7811701ca) (w 0x3602a84830f4a 0x154006898f032d 0x188c5eb400d821a 0x188400b40138626)) (q (w 0x36054800c80ab 0x732033cad30eb9 0x343be87cf163a 0x24646589a280df) (w 0x93204ec16306c5 0xb9409740a78b6e 0x2e6c112814f0296 0x27840af87470b6e))) (q (q (w 0x114019808b011a 0xce22e81a30732 0x1eec2a682d303a5 0x4a461181090066) (w 0xce15985df01d2 0xcc00682f90f61 0x4d2019c7c30566 0x4ba045c0190382)) (q (w 0x4e4045809d04da 0x932045c33902b6 0x4ba054caa30b5e 0x83c1368223129e) (w 0x5c40548163013a 0x3a409481090116 0x1df400683390986 0xda40818628813b)))) (q (q (q (w 0x130c019809d01a7 0xce3be806f0672 0x34c098876d0265 0x3419c84c30912) (w 0x34e2d98752813b 0x6c408580e58586 0x130c19c809d0066 0x2282019c77d001a)) (q (w 0x167c2ce841d0b0e 0x1ec44cb87c2813b 0x23d43a340f3801a 0xe40a98163011a) (w 0x33201cc08b1846 0x4dc0b18815014e 0x4a41b484371866 0x3a4006845d0072))) (q (q (w 0xe607984db0942 0xe4045cb350f49 0xce037877d0066 0x115c0a9830f0fd5) (w 0xe609b84371866 0x12f40748c3301c5 0x1f3c0e680f90626 0x236019877d001a)) (q (w 0x4dc244836918a1 0xce4261816f01b2 0x71401c40a7801a 0x1e94074812906d2) (w 0x136a066c4a10956 0x3e404680cd014e 0x24a019c0330efa 0x332046c5790af6))))))) (q (q (q (q (q (q (w 0xcc17384a11752 0x48418440938efa 0x24c579862f0c36 0x9b40a0812f0272) (w 0xce41b1820f0032 0x1df4019806f05ce 0x14448a81108067 0x5bc29b826680df)) (q (w 0xf4406b409382e6 0x42c4a680e2814f 0xe5421040cd81d2 0x20c0cd85e5008a) (w 0x39203bc26f00ee 0x42c40e817f068a 0x3b41ca80448107 0x281c588808f0f4a))) (q (q (w 0x66c3e180830986 0xafc004817f00f2 0x15a004c10b103a 0xf943758747017a) (w 0x21441ac869f04ca 0xf02022c7c70f26 0x3c0e1809f0b26 0x2343a38423030a)) (q (w 0x2cfc201806f1826 0x11417387db02b2 0x127c25e84c7098a 0x174c3d880330986) (w 0x11600681cd01d2 0x6441a38c130325 0x12f42e980e9008a 0x5ca022c00d039a)))) (q (q (q (w 0xacc5e683a718a6 0x343d884c30f86 0xe4c04b40578b0a 0x3a41e8874708ae) (w 0x16c4270819d08ba 0x161402b81f90b1a 0xd2431284c30c32 0x1f3c12380330f9e)) (q (w 0x1160198769008a 0xfc07480f501ed 0x7140e684bd017a 0x204036812e80af) (w 0xc240b98c2300ee 0x60a037c0e9038a 0x7e40288be7072a 0x2645e683d10e8e))) (q (q (w 0x1174074806f012a 0x1d2028c6250c32 0x1eec61181a30162 0x1e94244824f0126) (w 0x15c3e7834900a2 0xf2028c033001a 0x9bc2fa80ab02ce 0x14401ec191010e)) (q (w 0x5dc37581c500ae 0xcc1a484c3008a 0x22407b4045801a 0x11426f406f940e) (w 0xfc074806e80eb 0x7140e684bd00ae 0x5dc02886ea807f 0xd2401e803300ea))))) (q (q (q (q (w 0x5dc375803f038a 0xf6006803300ea 0x54c1b5821b1225 0x22407484bb014e) (w 0x281c26b808b00a3 0x71401f87cf007a 0x11403a81770dd6 0x2400680330692)) (q (w 0x19e2004c00d0f62 0x1e4611403380fe 0xe9c0a4403d825a 0x2843bc403f8a72) (w 0x15e0508774808b 0x1712037c0a10ee1 0x1dc203ac0091022 0x2bc03a87a70026))) (q (q (w 0x4e0068009042a 0x1d6134814702f5 0x3a4031c48700c5 0xfc0a140778012) (w 0x85405787a70022 0x2ca01fc00d0012 0x1b8432981c500ea 0x307c26d86450942)) (q (w 0x13c41c2838b00fe 0xcbc2b386ff09ca 0x174c30e801700c2 0x440a1803f0a72) (w 0x1e9c03387810f42 0x240068215015e 0x1f32009c01300ee 0x15bc61a4017874e)))) (q (q (q (w 0x5e5978016807f 0x5c26c803f0f99 0x19da00bcac1074e 0xfe4fd869104ea) (w 0x2002030c24f0f3d 0x2772033c4290352 0x154033875901a6 0x15c1c184c3183e)) (q (w 0x10a41278c830fa2 0x1bc022815d0956 0x440068ac100ba 0x11603b80130012) (w 0x1843da824301d5 0x1dc00480110f3e 0x5a004c013008a 0x12b401f40178a72))) (q (q (w 0x2b0400b84db1542 0x267a00bc3a70a72 0xf3c1418bb30f46 0x1f441c184c5098e) (w 0x5c21484ab1906 0xd2429c83a702d6 0x17400980451582 0x6b200bc009001a)) (q (w 0x1a7c13e807f07c6 0xe2c1c2875d0d42 0x594278845515a6 0x13942b48077049e) (w 0x4c1a4853102d6 0x2b040228009002e 0x5d2004c00d00ba 0x45415f400d89ae)))))) (q (q (q (q (q (w 0x153a009c2bf0236 0x12742ce401786ba 0xfe004853b03d2 0x167a022c3770f89) (w 0xc9c5e5856f14fe 0x30406f84d9183e 0x94002865d02f2 0x69a02acac104fa)) (q (w 0x1a4c52b82c50d72 0x1a8434f809d05fe 0x6e2014c3c90052 0x29428a804f02aa) (w 0x16840c38589149a 0x2ec419385990b3e 0xa4256856f165e 0xb02014ca170792))) (q (q (w 0x1ac3d5404f837a 0x186035875e80af 0xad2033c06b0f65 0x1dca037ca3518ce) (w 0x1ac3d6407580d6 0x206153876a80ef 0x20e3c482131069 0x129c38f840b0fa1)) (q (w 0xd6c0c785a10b46 0x20c44f80fb1796 0x2429d827d040e 0x216c47e408385ea) (w 0xc41d38997133e 0x16aa018c0090a76 0x1dec1e140878f9a 0x61c1ad4089895a)))) (q (q (q (w 0x20e1d3827d0106 0x1eb2045c06b0f51 0x12b4532408d80fa 0x24e066875e811f) (w 0x10cc1ce80e11609 0x4ba04ac0930906 0x4dc0e0813d0456 0x70c0c1896f086e)) (q (w 0x31a04bc2cd09d2 0x16142c685990ace 0x2f4422e8097185e 0xb3427481c30a86) (w 0x25422d800901d2 0x10140288c8c8133 0x4142c281c50c26 0x16641f386db0b92))) (q (q (w 0x262c23c8c350b3e 0x189403884e708aa 0xec03d85bd119a 0x20417887610692) (w 0x27a40048ac108b6 0x33400480950132 0x150c1f682bc80a3 0xa7414d834900f6)) (q (w 0x7a038c00904fa 0x11740e280970202 0x3a417386ed0136 0xb542a1807100ca) (w 0x13ac0e184e9010a 0x1ec028845b0882 0x241a4803b0a12 0xa6c01b829c80cb))))) (q (q (q (q (w 0x32038c27d0d1a 0x1a404d801f0086 0x189401386ed038a 0x241a485090b7a) (w 0xb9c22e805101d2 0x27b43de868d00e2 0xec03d8065005e 0x241a484410a12)) (q (w 0x160a006c05104fa 0xadc13883930416 0x634015804d0a06 0x11042ef865b192a) (w 0x24028800d00ee 0x7e16684e909d6 0xa742a183ed006d 0x142403b827d0536))) (q (q (w 0xedc53740278012 0x100c18181c70036 0x3a425e8097030a 0xb5401382e716de) (w 0x72c0e180510882 0x24006801f00ce 0x1c200fc4e9059a 0x1424220805100ee)) (q (w 0xb9c51b40278012 0x1a3405a8067004e 0x3403b801f0116 0x14413e84410a12) (w 0xa5414e400d8012 0x2d1405f401f8536 0x9e004800d00ea 0x4a40f280f91879)))) (q (q (q (w 0x78a01bc1c504e6 0xce4037836303d2 0x9f42a1802101fa 0xb9c3bf800900fa) (w 0x281400582808087 0x8dc4fa866d03a2 0x1afc142885913de 0x189c00f84c7183e)) (q (w 0x1bb406080ff0192 0xa740c683ed006e 0x9403e827d0536 0x1c4a005c0091582) (w 0x10c07d80fd01ba 0x150c005805f0042 0x110403e877f01d2 0x9c01d827d001a))) (q (q (w 0x342005c0090a12 0x2b042a18055000a 0x3f400f40058012 0xac029403784fa) (w 0x10e13e829d0536 0x2400285430049 0x11040068027000b 0x2424c800b0a12)) (q (w 0x24a41f087588017 0xdb2013c00d0016 0x5042a1813918ee 0x96400c826d025e) (w 0x3a4004833906c6 0xe40714051804e 0x27c05483d102d2 0xcdc12b80e900d2)))))))) (q (q (q (q (q (q (q (w 0x116c2c780190382 0x9e013805102c6 0x9c030832300e9 0x400680090016) (w 0xbc3bb400b8012 0x23c0e4400d8016 0x131c262867f0d3e 0x1340218321149e)) (q (w 0x2b24042868d05e2 0x5a013c27d1582 0x1894012803f0066 0xe9c0418ac10b7a) (w 0x2401d807b001a 0x1f3200bc4c30882 0x22401582cf09da 0x11e42578325064e))) (q (q (w 0x9f4560801705da 0x1ec00683a7040e 0x5e22080090076 0x20dc319802d1589) (w 0x6d417688930cfa 0x25f461f8043085e 0x81c04180170fa2 0x2c56080271262)) (q (w 0x2401d807b001a 0x139406d400d8882 0xf0c43b83e70f9a 0xe9c56084c702aa) (w 0x5c3228154802f 0x3421c80450efe 0xec220800b00f6 0x145c120400d8012)))) (q (q (q (w 0x6d411c849d03d2 0x1efc002401784fa 0x161a4800b0f8a 0x8403f802d0785) (w 0xd2413e8ac1023e 0xdc05b8c8e804f 0xb6004853b040e 0x156c00b8083004e)) (q (w 0xec002853b074e 0x1aa2013c0090882 0x9b409780250596 0x841b180fb0032) (w 0xd2413e8ac105ce 0xce400b8207005a 0x17c0164017874e 0x9c21c808d002e))) (q (q (w 0xec220800b000a 0xf22002c00d0012 0x20dc1d18a5b00b6 0x139455d85ad0b96) (w 0x9c432080070176 0x9f4564867d003a 0xc8464a865b0056 0x2429d8ac1009a)) (q (w 0x1eb4220865b07da 0x2c00280570a76 0x2a2427040078012 0x159c14f8b8d09be) (w 0xf4c61385ff0d5e 0x9f456487ad05ce 0x362e980090a76 0x1a9c0e880cb09b5))))) (q (q (q (q (w 0x2ec33f84e50b5a 0xabc00e832104e2 0xac56487ad0882 0x3413e829d113e) (w 0x2c02b80070f66 0x227a003c0050012 0x14ec00382ef07da 0x24005800500ae)) (q (w 0x1405f80050ee6 0x140668758800b 0x2c0668762800f 0xe9c0c3898a801b) (w 0x7c13f81b8802f 0x249c11d801714aa 0x110427283350e46 0x21c00f401785e2))) (q (q (w 0xe9c01880890f46 0xbc422080171582 0x5c06687d6802f 0x2401d800b00f6) (w 0x1e0028007001a 0x1400380cd0101 0x9d401440078012 0xe9c3b28ac108aa)) (q (w 0x2c3eb800b0ec6 0x33400480050882 0x16145c887e2801b 0x267c47384c30b4e) (w 0x155200bc3a7132e 0xbec00b80e106d2 0x114040810f0092 0x14005800d0872)))) (q (q (q (w 0x1c1a480090076 0x1c0028092800f 0x1ac004800b0006 0x101400d40038012) (w 0x128425f84b701de 0xc0f34005808e 0x260018244800f 0xe42005c0030185)) (q (w 0x6041128c4307a2 0x28c1d783bf08ba 0x3600181a10006 0x15c420e82eb1859) (w 0x158c08e83530b12 0x74a00bc2651656 0x60200cc18300f2 0x64039818b037e))) (q (q (w 0x60200ec0030037 0x68400a8003020e 0xd0200fc003001a 0x2400f80030342) (w 0x7e00680008013 0x78440080cf0265 0x5342448015003a 0x1e9405784ab0342)) (q (w 0xc006845b039a 0x9ea004c009003e 0x563be800d8006 0x684121814d0035) (w 0x2600180090022 0x69200dc0af0429 0xc051401d8006 0x8600180f0803f)))))) (q (q (q (q (q (w 0x7ca012c0030329 0xc10e40278006 0xae00182288053 0xab2016c00302ad) (w 0xc185402f8006 0xce00182ba8063 0xd7a01bc0030681 0xc34040398006)) (q (w 0x10e00180c4807f 0x39a022c0030095 0xc02040478006 0x126001822e8083) (w 0x162025c003033d 0xc143404d8006 0x14e001813e80a3 0x78202ac0030299))) (q (q (w 0xc05c40598006 0x17e001815080b7 0x732001c0030159 0x1e92030c2e10036) (w 0x14400440658002 0x14600080608013 0x11c02582f30251 0x1140868037005e)) (q (w 0x60c025801c805f 0x1c02240378082 0x1df401d877e80cf 0x14e029801c80df) (w 0x243dd81fd0f79 0xf601e813280e3 0xc1c1d3801702a9 0x422087b70a12)))) (q (q (q (w 0x1eec045806b00e2 0x5e00487610012 0x142038cb4500b9 0xbe0338065005e) (w 0xa401c804d006d 0x2b0c558404d808e 0x19e0bb88770c8a 0x714094830d00d9)) (q (w 0x2d1402d80670dc6 0xc455d8065003e 0x1dc01784e51582 0x192018c0170a66) (w 0xbc29a8b4514f2 0xc601887b1002e 0x12940478035106d 0x13745988c78806b))) (q (q (w 0xe345618b2f006a 0x5dc29984e501aa 0x14cc1d3855b02aa 0x5c018802f1582) (w 0x1e643288104806b 0x2aec2b4816508aa 0xc401784e51582 0xd43b280170a66)) (q (w 0x308c02581d2802f 0x2c071402f8212 0x1534017400b808e 0x11c01e800b024a) (w 0x116c01e84890012 0x5c02380310a12 0x9c1a1804e802f 0x104016801c805f))))) (q (q (q (q (w 0x4e0098016803b 0x4c007804b0039 0x2007c017005e 0x1a41ff4013800e) (w 0x15c00987b300b6 0x24035800f0116 0x12c2a680188027 0x2c16a81090206)) (q (w 0x2c0c16b40178012 0x2c1a3858f0382 0x5c00cc62500b6 0x4009803b0692) (w 0x13412787ce8027 0x24007838f0f76 0x6200bc01300e2 0x3c3e18349000e))) (q (q (w 0x12ac60d40078026 0xe3c214845b00a2 0x4c00b800f000e 0x33400040078012) (w 0x8c3e14013800e 0x3c00380270026 0x3e0238128800f 0x1c00f84870265)) (q (w 0x16f4086805c8027 0xca00bc007001e 0x2b6200cc61d09ea 0x10c001825300be) (w 0x64022832d0702 0x139443580210096 0x4400b879f0f3a 0x3c07c8013000e)))) (q (q (q (w 0x43400740038012 0x10a41278a228027 0xc009805d0036 0x16f4008800f01f2) (w 0x228a001c009000e 0x243cf879d0a6a 0x12ac1278c9c801f 0x114173818d001e)) (q (w 0x25445f7804900aa 0x1cc0e280590306 0x1c008800300f2 0x14c2c040038012) (w 0xc00a40078012 0xe2c3358024801f 0x5940e78b2d011e 0x17c04840118ad2))) (q (q (w 0x4241a381c10096 0xc005805b1932 0x2b0401f80110eee 0x16143cc86b9046a) (w 0x1de42b485430b32 0xc03587730eea 0x1bc3fb86250012 0x1ac03280030ee6)) (q (w 0x1f3a005c00f001a 0x1df43dd824f143a 0x2c00184410002 0x10a460d400f8012) (w 0x2c22080010956 0x3c3d880610012 0x600584410002 0x12005c01f00c6))))))) (q (w 0xac0038037019e 0x43bc80290072 0x20443bf80030ba6 0x1dd40058771049e) (w 0x3400480030002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h44 h48 h56 h58 h59 h64 h76 h78 h79 h92 h100 h112 h120 h122 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722149 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1066 85),(R u101 Z1941 101),(R Z3210 u122 122)⟩,⟨(R u78 Z284 78),(R u57 Z1245 57),Z2252,Z3598⟩,⟨(R (R Z534 u12 12) u15 15),Z1530,(R Z2589 u122 122),Z3990⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R Z2802 u120 120),Z4081⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1107 85),(R (R (R Z2058 u100 100) u112 112) u120 120),(R u127 Z3297 127)⟩,⟨(R Z349 u69 69),(R (R Z1313 u58 58) u154 154),Z2329,Z3665⟩,⟨Z558,Z1554,Z2636,Z4012⟩,⟨Z924,(R u36 Z1770 36),(R u57 Z2923 57),Z4118⟩⟩,⟨⟨(R u65 Z70 65),(R Z1154 u151 151),Z2117,Z3357⟩,⟨(R u65 Z434 65),(R (R Z1389 u92 92) u123 123),(R Z2376 u112 112),Z3823⟩,⟨(R u79 Z656 79),(R u79 Z1596 79),(R u36 Z2661 36),Z4034⟩,⟨Z969,(R Z1815 u100 100),(R (R Z3099 u122 122) u123 123),Z4149⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1197 56),Z2188,Z3488⟩,⟨(R u78 Z492 78),(R u85 Z1490 85),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3907⟩,⟨(R u79 Z764 79),Z1647,(R u101 (R u85 Z2742 85) 101),Z4057⟩,⟨Z1031,(R u101 Z1901 101),Z3166,Z1031⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R u127 Z3245 127)⟩,⟨(R u78 Z288 78),(R u121 Z1268 121),(R (R Z2270 u100 100) u112 112),Z3609⟩,⟨(R u79 (R u76 Z543 76) 79),Z1537,Z2594,Z3996⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1727 36),(R u56 Z2813 56),Z4088⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1111 85),(R u57 Z2067 57),Z3318⟩,⟨Z395,(R (R Z1337 u92 92) u122 122),(R u48 Z2340 48),Z3746⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1580,(R Z2644 u123 123),(R Z4018 u20 20)⟩,⟨Z928,(R u36 Z1774 36),(R u57 Z2927 57),Z4125⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415⟩,⟨(R u65 Z449 65),(R Z1393 u123 123),(R (R Z2408 u15 15) u63 63),Z3866⟩,⟨(R u78 Z705 78),Z1606,Z2682,Z4039⟩,⟨Z980,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),Z3105,Z4157⟩⟩,⟨⟨Z141,Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u78 (R u76 Z498 76) 78),Z1501,(R u121 Z2516 121),Z3913⟩,⟨(R u79 Z768 79),(R Z1656 u80 80),(R u56 Z2764 56),Z4062⟩,⟨Z1038,(R u37 Z1911 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1080 21),(R u101 Z1987 101),(R u127 Z3252 127)⟩,⟨(R u78 Z293 78),(R u121 Z1280 121),(R u37 Z2287 37),Z3632⟩,⟨(R u76 Z547 76),Z1541,(R (R Z2615 u59 59) u179 179),Z4002⟩,⟨Z901,Z1737,Z2851,Z4094⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1130 21),(R u57 Z2080 57),Z3323⟩,⟨(R Z404 u80 80),Z1341,(R Z2354 u14 14),Z3756⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u79 Z1585 79),(R u56 Z2648 56),(R Z4023 u20 20)⟩,⟨Z934,Z1791,(R u121 Z2940 121),Z4130⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R Z2164 u122 122),Z3424⟩,⟨Z469,(R u21 Z1456 21),(R u127 Z2425 127),Z3872⟩,⟨(R (R u78 Z718 78) u80 80),Z1620,(R (R Z2698 u100 100) u120 120),Z4044⟩,⟨Z985,(R u101 Z1889 101),(R Z3129 u63 63),Z985⟩⟩,⟨⟨Z173,Z1222,Z2205,Z3505⟩,⟨(R u78 Z502 78),Z1513,(R (R Z2562 u58 58) u178 178),(R Z3982 u20 20)⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 (R u1 Z1666 1) 37),(R u56 Z2768 56),Z4068⟩,⟨(R u21 Z1049 21),(R u101 Z1933 101),Z3193,(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),(R u101 Z1997 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u79 Z335 79),Z1305,(R u101 Z2311 101),Z3644⟩,⟨Z554,(R u78 Z1545 78),(R (R Z2620 u59 59) u179 179),Z4006⟩,⟨Z920,Z1758,(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1141 21),(R u121 Z2102 121),Z3328⟩,⟨(R u1 Z414 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2372,Z3816⟩,⟨(R u79 (R u78 Z647 78) 79),(R u127 (R u79 Z1589 79) 127),(R u56 (R u36 Z2653 36) 56),(R Z4028 u20 20)⟩,⟨(R Z957 u20 20),Z1811,(R u121 Z2944 121),Z4143⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R Z2169 u122 122),Z3449⟩,⟨(R u78 (R u76 Z486 76) 78),(R u85 Z1481 85),(R u48 Z2439 48),Z3901⟩,⟨(R (R u78 Z723 78) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4050⟩,⟨Z1021,(R u101 Z1894 101),(R u127 (R u121 Z3143 121) 127),Z1021⟩⟩,⟨⟨(R u76 Z181 76),(R Z1232 u120 120),(R Z2219 u123 123),Z3521⟩,⟨Z512,(R Z1524 u14 14),Z2568,Z3986⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),Z2796,Z4073⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),(R Z3205 u122 122),(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1068 85),Z1957,(R u127 Z3239 127)⟩,⟨Z285,(R u57 Z1248 57),(R u76 Z2253 76),Z3604⟩,⟨(R u79 (R u76 Z539 76) 79),(R u78 Z1532 78),(R Z2591 u122 122),Z3991⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1723 36),(R Z2803 u120 120),Z4082⟩⟩,⟨⟨Z35,(R u85 Z1108 85),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3303⟩,⟨Z353,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u48 Z2330 48),Z3666⟩,⟨(R u76 Z595 76),Z1558,Z2639,Z4013⟩,⟨Z925,(R u36 Z1771 36),(R u57 Z2924 57),Z4119⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2135,Z3359⟩,⟨(R u65 Z437 65),(R (R Z1390 u92 92) u123 123),Z2382,Z3824⟩,⟨(R u78 Z702 78),(R u127 Z1597 127),(R u56 (R u36 Z2664 36) 56),Z4035⟩,⟨Z970,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4151⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1198 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3489⟩,⟨Z495,(R u85 Z1493 85),Z2488,Z3908⟩,⟨(R u79 Z765 79),(R (R Z1653 u80 80) u92 92),(R u101 (R u85 Z2745 85) 101),Z4058⟩,⟨Z1034,(R u101 (R Z1904 u69 69) 101),Z3167,Z1034⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1076,(R u37 Z1972 37),(R u127 Z3246 127)⟩,⟨(R u78 Z290 78),(R u121 Z1271 121),(R u37 Z2278 37),Z3610⟩,⟨(R u79 (R u76 Z544 76) 79),(R u78 Z1538 78),Z2606,Z3997⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1728 36),(R Z2832 u63 63),Z4090⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1112 85),(R u57 Z2070 57),Z3319⟩,⟨(R Z400 u80 80),(R (R Z1338 u92 92) u122 122),(R u48 Z2341 48),Z3749⟩,⟨(R (R u76 Z613 76) u80 80),(R u79 Z1582 79),(R Z2645 u123 123),(R Z4019 u20 20)⟩,⟨Z929,(R u36 Z1775 36),(R u57 Z2928 57),Z4126⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3417⟩,⟨(R u65 Z450 65),Z1447,(R u127 Z2420 127),Z3868⟩,⟨(R u78 Z706 78),Z1608,Z2688,Z4040⟩,⟨Z981,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),(R u57 Z3111 57),Z4158⟩⟩,⟨⟨(R u36 Z148 36),Z1216,Z2198,Z3496⟩,⟨(R u76 Z499 76),Z1504,Z2541,Z3915⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1657 u80 80) u92 92),(R u56 Z2765 56),Z4063⟩,⟨(R Z1039 u92 92),(R u37 Z1913 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1081 21),(R u101 Z1988 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R Z296 u69 69),Z1282,(R u37 Z2290 37),Z3635⟩,⟨(R u76 Z548 76),(R u78 Z1542 78),(R (R Z2616 u59 59) u179 179),Z4003⟩,⟨Z903,Z1755,(R u127 Z2852 127),Z4097⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1131 21),(R u121 Z2093 121),Z3325⟩,⟨(R Z405 u80 80),Z1358,Z2361,Z3757⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u127 Z1586 127),Z2649,(R Z4024 u20 20)⟩,⟨Z936,Z1808,(R u121 Z2941 121),Z4131⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R Z2166 u122 122),Z3425⟩,⟨Z479,(R u21 Z1461 21),(R u79 Z2426 79),Z3898⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2699 u100 100) u120 120),Z4045⟩,⟨Z988,(R u101 Z1890 101),(R u127 (R u121 Z3132 121) 127),Z988⟩⟩,⟨⟨(R u76 Z175 76),Z1225,Z2211,Z3506⟩,⟨(R u78 Z503 78),Z1515,(R (R Z2563 u58 58) u178 178),Z3983⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 (R u1 Z1672 1) 37),Z2770,Z4069⟩,⟨(R u21 Z1053 21),(R u101 Z1934 101),Z3198,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),(R u101 Z1998 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u79 Z343 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3651⟩,⟨(R u79 Z555 79),(R u78 Z1546 78),Z2626,Z4007⟩,⟨Z921,(R Z1760 u100 100),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),(R u121 Z2106 121),Z3351⟩,⟨(R u1 Z415 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3817⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1591 79),(R u36 Z2655 36),(R Z4029 u20 20)⟩,⟨(R Z959 u20 20),(R Z1812 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4145⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1191 56),Z2170,Z3470⟩,⟨(R u76 Z488 76),(R u85 Z1482 85),(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3902⟩,⟨(R u79 Z761 79),Z1634,(R u37 (R u21 Z2719 21) 37),Z4052⟩,⟨Z1022,(R u101 Z1895 101),(R u127 (R u121 Z3144 121) 127),Z1022⟩⟩,⟨⟨(R u76 Z184 76),Z1235,(R Z2220 u123 123),Z3522⟩,⟨Z528,(R Z1525 u14 14),Z2580,Z3987⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2797,Z4074⟩,⟨(R u85 Z1062 85),(R u101 Z1938 101),(R Z3206 u122 122),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1069 85),Z1958,(R u127 Z3240 127)⟩,⟨Z286,(R u57 Z1251 57),(R u76 Z2259 76),Z3606⟩,⟨(R u76 Z541 76),Z1533,(R Z2592 u122 122),Z3992⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1724 36),Z2806,Z4083⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1109 85),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩,⟨Z370,Z1322,(R u48 Z2332 48),Z3668⟩,⟨(R u76 Z600 76),(R (R Z1577 u15 15) u63 63),(R Z2641 u123 123),Z4014⟩,⟨Z926,(R u36 Z1772 36),(R u57 Z2925 57),Z4121⟩⟩,⟨⟨Z87,(R u85 Z1157 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3372⟩,⟨(R u65 Z441 65),(R (R Z1391 u92 92) u123 123),(R u48 Z2383 48),Z3825⟩,⟨(R u78 Z703 78),(R u127 (R u79 Z1598 79) 127),Z2675,Z4036⟩,⟨Z971,(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4152⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1202 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491⟩,⟨(R u78 (R u76 Z496 76) 78),Z1496,(R u57 Z2490 57),Z3910⟩,⟨(R u79 Z766 79),(R Z1654 u92 92),(R u101 (R u85 Z2746 85) 101),Z4059⟩,⟨(R Z1036 u92 92),Z1905,Z3168,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1077 21),(R u101 Z1985 101),(R u127 Z3247 127)⟩,⟨(R u78 Z291 78),(R u121 Z1274 121),(R u37 Z2281 37),Z3612⟩,⟨(R u79 (R u76 Z545 76) 79),Z1539,Z2610,Z3998⟩,⟨Z883,Z1729,(R u127 Z2849 127),Z4092⟩⟩,⟨⟨(R u1 Z44 1),Z1128,(R u57 Z2074 57),Z3321⟩,⟨(R Z401 u80 80),(R Z1339 u122 122),(R u48 Z2343 48),Z3752⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u127 Z1583 127),(R Z2646 u123 123),(R Z4020 u20 20)⟩,⟨Z930,Z1782,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4127⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2152,Z3418⟩,⟨Z455,(R u21 Z1449 21),(R u79 Z2421 79),Z3870⟩,⟨(R u78 Z707 78),Z1609,(R (R Z2694 u100 100) u120 120),Z4042⟩,⟨Z982,(R u37 Z1873 37),(R u57 Z3112 57),Z4159⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1219,Z2200,Z3500⟩,⟨(R u76 Z500 76),Z1507,Z2548,Z3916⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1658 u80 80) u92 92),(R u56 Z2766 56),Z4065⟩,⟨(R Z1040 u92 92),(R (R Z1931 u40 40) u166 166),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1083 21),(R u101 Z1995 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u79 Z331 79),Z1288,(R u101 Z2304 101),Z3637⟩,⟨(R u79 Z550 79),(R u78 Z1543 78),(R (R Z2618 u59 59) u179 179),Z4004⟩,⟨(R Z904 u20 20),Z1756,(R Z2855 u120 120),Z4098⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1133 21),(R u121 Z2096 121),Z3326⟩,⟨Z406,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2362 78),Z3767⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1587 79),(R u36 Z2650 36),(R Z4026 u20 20)⟩,⟨Z954,Z1809,(R u121 Z2942 121),Z4141⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R Z2167 u122 122),Z3427⟩,⟨(R (R Z480 u12 12) u14 14),(R u21 Z1462 21),(R u127 (R u79 Z2427 79) 127),Z3899⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2700,Z4047⟩,⟨Z1016,(R u101 Z1891 101),(R u121 Z3137 121),Z1016⟩⟩,⟨⟨(R u76 Z178 76),(R Z1230 u120 120),Z2214,Z3517⟩,⟨(R u78 Z504 78),Z1518,(R (R Z2565 u58 58) u178 178),Z3984⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1677 1) 37),Z2771,Z4071⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),Z3199,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1105 85),(R u101 Z2000 101),(R u127 Z3291 127)⟩,⟨(R u79 Z344 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3661⟩,⟨(R u79 Z556 79),Z1548,Z2627,Z4008⟩,⟨Z922,(R Z1761 u100 100),(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1143 21),(R u121 Z2109 121),Z3352⟩,⟨(R u1 Z421 1),(R (R Z1367 u59 59) u155 155),(R u78 Z2374 78),Z3820⟩,⟨(R u78 Z650 78),(R u127 Z1592 127),(R u56 Z2658 56),(R Z4031 u20 20)⟩,⟨Z967,(R Z1813 u100 100),Z3052,Z4146⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1192 56),Z2181,Z3471⟩,⟨(R u76 Z489 76),(R u85 Z1487 85),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3903⟩,⟨(R u79 Z762 79),Z1636,(R u37 (R u21 Z2720 21) 37),Z4054⟩,⟨Z1025,(R u101 Z1896 101),(R u121 Z3150 121),Z1025⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1239 57),(R Z2221 u123 123),Z3524⟩,⟨Z532,Z1527,Z2586,Z3988⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2798,Z4076⟩,⟨(R u85 Z1064 85),(R u101 Z1939 101),(R Z3207 u122 122),(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1073 85),(R u37 Z1969 37),(R u127 Z3241 127)⟩,⟨(R u78 Z287 78),(R u121 Z1265 121),(R u76 Z2265 76),Z3608⟩,⟨(R u76 Z542 76),(R u78 Z1536 78),(R Z2593 u122 122),Z3995⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1726 36),(R u56 Z2812 56),Z4084⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1110 85),Z2064,Z3317⟩,⟨Z386,(R (R Z1336 u92 92) u122 122),Z2335,Z3670⟩,⟨(R u76 Z606 76),(R (R Z1579 u15 15) u63 63),(R Z2642 u123 123),(R Z4017 u20 20)⟩,⟨Z927,(R u36 Z1773 36),(R u57 Z2926 57),Z4122⟩⟩,⟨⟨Z88,(R u85 Z1158 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3412⟩,⟨(R u65 Z447 65),(R (R Z1392 u92 92) u123 123),(R u48 Z2387 48),Z3854⟩,⟨(R u78 Z704 78),(R u127 (R u79 Z1599 79) 127),Z2677,Z4037⟩,⟨Z972,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4156⟩⟩,⟨⟨Z139,Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3493⟩,⟨(R u78 (R u76 Z497 76) 78),Z1500,Z2511,Z3911⟩,⟨(R u79 Z767 79),(R (R Z1655 u80 80) u92 92),Z2753,Z4060⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),Z3178,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1078 21),(R u101 Z1986 101),(R u127 Z3251 127)⟩,⟨Z292,(R u121 Z1277 121),(R u37 Z2284 37),Z3613⟩,⟨(R u76 Z546 76),(R u78 Z1540 78),Z2613,Z4001⟩,⟨Z900,Z1732,(R u127 Z2850 127),Z4093⟩⟩,⟨⟨(R u1 Z45 1),Z1129,(R u57 Z2076 57),Z3322⟩,⟨(R Z403 u80 80),(R (R Z1340 u92 92) u122 122),Z2346,Z3755⟩,⟨(R (R u76 Z615 76) u92 92),Z1584,Z2647,(R Z4021 u20 20)⟩,⟨Z932,Z1785,(R u121 Z2939 121),Z4128⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),Z2154,Z3420⟩,⟨Z459,(R u21 Z1452 21),(R u127 (R u79 Z2424 79) 127),Z3871⟩,⟨(R u78 Z717 78),Z1614,(R (R Z2696 u100 100) u120 120),Z4043⟩,⟨Z983,(R u37 (R Z1888 u5 5) 37),(R u57 Z3124 57),Z4165⟩⟩,⟨⟨(R u76 Z172 76),Z1220,Z2201,Z3501⟩,⟨(R u76 Z501 76),Z1511,Z2560,(R Z3981 u20 20)⟩,⟨(R (R u79 Z773 79) u80 80),Z1659,(R u56 Z2767 56),Z4066⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R u101 Z1996 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u79 Z334 79),Z1296,(R u101 Z2307 101),Z3639⟩,⟨(R u79 Z551 79),Z1544,(R (R Z2619 u59 59) u179 179),Z4005⟩,⟨(R Z906 u20 20),Z1757,(R u56 Z2872 56),Z4099⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),(R u121 Z2100 121),Z3327⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2365 78),Z3773⟩,⟨(R u79 (R u78 Z645 78) 79),(R u127 Z1588 127),(R u56 Z2652 56),(R Z4027 u20 20)⟩,⟨Z956,Z1810,(R u121 Z2943 121),Z4142⟩⟩,⟨⟨(R u65 Z117 65),Z1180,(R Z2168 u122 122),Z3428⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1475 85),(R u127 (R u79 Z2428 79) 127),(R Z3900 u20 20)⟩,⟨(R (R u78 Z721 78) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4048⟩,⟨Z1019,(R u101 Z1892 101),(R u121 Z3138 121),Z1019⟩⟩,⟨⟨Z179,(R Z1231 u120 120),(R Z2217 u123 123),Z3519⟩,⟨Z505,(R Z1521 u14 14),(R (R Z2567 u58 58) u178 178),Z3985⟩,⟨(R u48 Z797 48),(R u37 (R u1 Z1678 1) 37),Z2778,Z4072⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),Z3200,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),Z2009,(R u127 Z3294 127)⟩,⟨(R u79 Z346 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3663⟩,⟨(R u79 Z557 79),Z1553,Z2630,Z4011⟩,⟨Z923,Z1765,(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z4117⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),Z2112,Z3353⟩,⟨(R Z429 u137 137),Z1384,(R u78 Z2375 78),Z3821⟩,⟨(R u78 Z651 78),(R u127 (R u79 Z1595 79) 127),(R u56 (R u36 Z2659 36) 56),(R Z4032 u20 20)⟩,⟨Z968,(R Z1814 u100 100),Z3095,Z4148⟩⟩,⟨⟨(R u65 Z127 65),Z1196,Z2185,Z3475⟩,⟨(R u78 Z491 78),(R u85 Z1488 85),(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3905⟩,⟨(R u79 Z763 79),Z1641,(R u101 (R u85 Z2736 85) 101),Z4055⟩,⟨Z1027,(R u101 Z1898 101),Z3158,Z1027⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u57 Z1242 57),(R Z2222 u123 123),Z3525⟩,⟨(R (R Z533 u12 12) u15 15),(R u78 Z1529 78),(R Z2588 u122 122),Z3989⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2799,Z4077⟩,⟨(R u85 Z1065 85),(R u101 Z1940 101),(R Z3209 u122 122),(R u85 Z1065 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
