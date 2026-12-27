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
private def s2720287 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318524493969) (lf 909419) (lf 15301640278)) (node (lf 13892706439) (lf 9298023808194401697964) (lf 3318163) (lf 13892706439)) (node (lf 972865490711134356) (lf 1695949) (lf 3211631) (lf 972865490711134356)) (node (lf 95668720124038) (lf 1810525) (lf 12080971828) (lf 95668720124038))) (node (node (lf 2483101701) (lf 32988906012708) (lf 1135037413930401964) (lf 1925240)) (node (lf 29138736029715) (lf 35738289143856) (lf 3244321) (lf 29138736029715)) (node (lf 990895282853200020) (lf 14832738501) (lf 9664380944) (lf 990895282853200020)) (node (lf 1925293) (lf 1826911) (lf 13087703092) (lf 1925293))) (node (node (lf 4764803079) (lf 4094124083) (lf 811059) (lf 4764803079)) (node (lf 12147957909) (lf 1614019) (lf 3260715) (lf 12147957909)) (node (lf 1319065) (lf 14027423888) (lf 10201382936) (lf 1319065)) (node (lf 15906250925) (lf 59930162274341) (lf 1925174) (lf 15906250925))) (node (node (lf 92918464454789) (lf 11658900736126696767532) (lf 141304224522429) (lf 92918464454789)) (node (lf 10256632912558071889926) (lf 5839118407) (lf 3227973) (lf 10256632912558071889926)) (node (lf 55528894341157) (lf 990910679573102740) (lf 1597603) (lf 55528894341157)) (node (lf 11879702695) (lf 495453140528185382) (lf 1597526) (lf 11879702695)))) (node (node (node (lf 286739) (lf 106114751766673) (lf 1958123) (lf 983126)) (node (lf 6493974569610265067656) (lf 1432179870104240174) (lf 3293449) (lf 6493974569610265067656)) (node (lf 1269907) (lf 1925327) (lf 3252619) (lf 1269907)) (node (lf 792726454291169416) (lf 6241820749) (lf 1597608) (lf 792726454291169416))) (node (node (lf 4630814725) (lf 12617949348) (lf 13503516619794991923246) (lf 4630814725)) (node (lf 46730922074117) (lf 141300197728433) (lf 3227941) (lf 46730922074117)) (node (lf 14966546575) (lf 15906480269) (lf 9664659472) (lf 14966546575)) (node (lf 1532067) (lf 1827035) (lf 12080431156) (lf 1532067))) (node (node (lf 10134560903) (lf 12819341499) (lf 8389615675) (lf 10134560903)) (node (lf 12147925125) (lf 6778626117) (lf 3244337) (lf 12147925125)) (node (lf 12953329817) (lf 6107619411) (lf 138548666662936) (lf 12953329817)) (node (lf 15906218125) (lf 486445941139210276) (lf 13087801408) (lf 15906218125))) (node (node (lf 9731940485) (lf 139101174472891) (lf 139104060407996) (lf 9731940485)) (node (lf 83573018345606) (lf 5839052807) (lf 3195211) (lf 83573018345606)) (node (lf 99517413531813) (lf 47834259308566) (lf 1335382) (lf 99517413531813)) (node (lf 12819226767) (lf 7047274597) (lf 1597547) (lf 12819226767)))) (node (node (node (lf 1597573) (lf 864788446912544912) (lf 8389501005) (lf 15772450916)) (node (lf 7674638256168252833928) (lf 1581247) (lf 3277077) (lf 7674638256168252833928)) (node (lf 10403094669) (lf 1679437) (lf 3309947) (lf 10403094669)) (node (lf 385069) (lf 12839492372788973043788) (lf 1376358) (lf 385069))) (node (node (lf 11074117765) (lf 103366241058964) (lf 7382859880) (lf 11074117765)) (node (lf 10182981044251920580612) (lf 9445602264933595480224) (lf 3211559) (lf 10182981044251920580612)) (node (lf 999903581619568790) (lf 7449862223) (lf 11275534360) (lf 999903581619568790)) (node (lf 3288703013) (lf 6308986912) (lf 138550545711156) (lf 3288703013))) (node (node (lf 1677795335) (lf 35738222026805) (lf 68727732019293) (lf 1677795335)) (node (lf 1237015) (lf 55531042086981) (lf 3326269) (lf 1237015)) (node (lf 303139) (lf 50583239802948) (lf 12080930868) (lf 303139)) (node (lf 4228259887) (lf 129757741613220) (lf 12885737536) (lf 4228259887))) (node (node (lf 13758505101) (lf 12953559221) (lf 17249042624) (lf 13758505101)) (node (lf 18143619751945) (lf 13356253318) (lf 3342667) (lf 18143619751945)) (node (lf 125905424130181) (lf 6376104027) (lf 876579) (lf 125905424130181)) (node (lf 4362477615) (lf 8121032805) (lf 16913031292) (lf 4362477615)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 110016824868412175078228012) (lf 1925222)) (node (lf 5570207763) (lf 35738356260913) (lf 3277079) (lf 5570207763)) (node (lf 14832378005) (lf 486439342458830860) (lf 11275468816) (lf 14832378005)) (node (lf 876603) (lf 14832804045) (lf 16912810108) (lf 876603))) (node (node (lf 7231862348606289805445) (lf 30239925518358) (lf 1007715) (lf 7231862348606289805445)) (node (lf 117108257235091) (lf 565315) (lf 3326247) (lf 117108257235091)) (node (lf 2214797329) (lf 16040714383) (lf 13087473688) (lf 2214797329)) (node (lf 7315234853) (lf 106993846205060452603936802) (lf 704566) (lf 7315234853))) (node (node (lf 84122371432583) (lf 68723839311925) (lf 68727664902236) (lf 84122371432583)) (node (lf 47830433718279) (lf 117111747289221) (lf 3309887) (lf 47830433718279)) (node (lf 1351843) (lf 120960776315076) (lf 12886237248) (lf 1351843)) (node (lf 7449468967) (lf 61029808136231) (lf 138551351017536) (lf 7449468967))) (node (node (lf 9731956871) (lf 16980123837) (lf 3227907) (lf 9731956871)) (node (lf 17593863929864) (lf 57179302821896) (lf 3318163) (lf 17593863929864)) (node (lf 56628540203047) (lf 8255168603) (lf 983075) (lf 56628540203047)) (node (lf 3288702993) (lf 1908964) (lf 14227955796) (lf 3288702993))))) (node (node (node (node (lf 155653) (lf 106114751783057) (lf 876643) (lf 835670)) (node (lf 13892968591) (lf 1564735) (lf 3326211) (lf 13892968591)) (node (lf 972865490711134344) (lf 1679555) (lf 3244399) (lf 972865490711134344)) (node (lf 97318121808009) (lf 6241869909) (lf 1376310) (lf 97318121808009))) (node (node (lf 4630585349) (lf 32988906012692) (lf 1957999) (lf 16912449643)) (node (lf 46730922074131) (lf 35738289143840) (lf 3326241) (lf 46730922074131)) (node (lf 990895282853200012) (lf 15906480325) (lf 125353990062096) (lf 990895282853200012)) (node (lf 1433763) (lf 6376087639) (lf 116560312827956) (lf 1433763))) (node (node (lf 2617434119) (lf 8254890043) (lf 679987) (lf 2617434119)) (node (lf 14295441557) (lf 1630403) (lf 3309867) (lf 14295441557)) (node (lf 1319057) (lf 5839167571) (lf 10201423896) (lf 1319057)) (node (lf 12684992677) (lf 486445941139456068) (lf 983094) (lf 12684992677))) (node (node (lf 92919001325701) (lf 11658900734477227950124) (lf 140754468831452) (lf 92919001325701)) (node (lf 10256777027746147745798) (lf 6912860231) (lf 3260741) (lf 10256777027746147745798)) (node (lf 55528894275589) (lf 52232641372183) (lf 14227767331) (lf 55528894275589)) (node (lf 11879702671) (lf 1908841) (lf 15302418532) (lf 11879702671)))) (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 1941613) (lf 16912449622)) (node (lf 7674566190327676371080) (lf 1432179320012849198) (lf 3178765) (lf 7674566190327676371080)) (node (lf 1532059) (lf 1794243) (lf 3187075) (lf 1532059)) (node (lf 1044928033423917192) (lf 8389369941) (lf 14228455508) (lf 1044928033423917192))) (node (node (lf 9463472261) (lf 12617949332) (lf 16040714415) (lf 9463472261)) (node (lf 46732801155093) (lf 141300197630113) (lf 3260709) (lf 46732801155093)) (node (lf 12819030159) (lf 8707854109071898083468) (lf 138548129792016) (lf 12819030159)) (node (lf 1925307) (lf 1827023) (lf 12080472116) (lf 1925307))) (node (node (lf 11208351879) (lf 12685107355) (lf 8255135803) (lf 11208351879)) (node (lf 14295408773) (lf 6778691653) (lf 3178813) (lf 14295408773)) (node (lf 10805780625) (lf 5839151123) (lf 1376291) (lf 10805780625)) (node (lf 8707709976289488437388) (lf 129757943210180) (lf 116561118134336) (lf 8707709976289488437388))) (node (node (lf 95117487743109) (lf 12685107381) (lf 17248805055) (lf 95117487743109)) (node (lf 1253401) (lf 6912794631) (lf 3244363) (lf 1253401)) (node (lf 95119098552453) (lf 51682885550102) (lf 15301640227) (lf 95119098552453)) (node (lf 16040452239) (lf 8121032807) (lf 1925315) (lf 16040452239)))) (node (node (node (lf 1335431) (lf 3691421747) (lf 8389500973) (lf 15301804132)) (node (lf 1204243) (lf 1564859) (lf 3293461) (lf 1204243)) (node (lf 14832328853) (lf 6241755205) (lf 3342715) (lf 14832328853)) (node (lf 483373) (lf 139103053766869) (lf 1376363) (lf 483373))) (node (node (lf 13221601413) (lf 34638307581975) (lf 60480388137008) (lf 13221601413)) (node (lf 10182981059645083369476) (lf 1153027620231053472) (lf 3227943) (lf 10182981059645083369476)) (node (lf 999903581619568782) (lf 14966989007) (lf 98966247473176) (lf 999903581619568782)) (node (lf 4094042157) (lf 770080) (lf 12885426230) (lf 4094042157))) (node (node (lf 1677795333) (lf 68723839311931) (lf 68727732019261) (lf 1677795333)) (node (lf 30238247673875) (lf 55531042021381) (lf 3162431) (lf 30238247673875)) (node (lf 319523) (lf 50583239802900) (lf 442403) (lf 319523)) (node (lf 7449485359) (lf 1062977070777794724) (lf 12885778496) (lf 7449485359))) (node (node (lf 11610988677) (lf 139101174472885) (lf 3162371) (lf 11610988677)) (node (lf 17593863946260) (lf 4765294601) (lf 3277149) (lf 17593863946260)) (node (lf 99517413499013) (lf 6241869907) (lf 1925155) (lf 99517413499013)) (node (lf 3288719377) (lf 860261) (lf 14227783764) (lf 3288719377)))) (node (node (node (lf 873787397950718084) (lf 3691405331) (lf 139104127590605) (lf 983142)) (node (lf 3025491222364862709779) (lf 35738356260897) (lf 3293463) (lf 3025491222364862709779)) (node (lf 14832279693) (lf 14027432133) (lf 98965710602256) (lf 14832279693)) (node (lf 10994736881380318609442) (lf 16980353237) (lf 12080037940) (lf 10994736881380318609442))) (node (node (lf 1105927) (lf 34088551759894) (lf 1007699) (lf 1105927)) (node (lf 12147925139) (lf 581699) (lf 3162411) (lf 12147925139)) (node (lf 4362346521) (lf 8781650092566125265038) (lf 116558433779736) (lf 4362346521)) (node (lf 7315365933) (lf 1876069) (lf 15301640246) (lf 7315365933))) (node (node (lf 92918464454791) (lf 68723839311917) (lf 68727664902204) (lf 92918464454791)) (node (lf 47832447000599) (lf 125908377182341) (lf 3326271) (lf 47832447000599)) (node (lf 1368227) (lf 120960776315028) (lf 548899) (lf 1368227)) (node (lf 4228243471) (lf 495453140528414790) (lf 14227767363) (lf 4228243471))) (node (node (lf 11745239183) (lf 12685058221) (lf 3252619) (lf 11745239183)) (node (lf 119307280507017) (lf 6979895304) (lf 3309923) (lf 119307280507017)) (node (lf 56628540137479) (lf 6376087579) (lf 1335416) (lf 56628540137479)) (node (lf 4362477585) (lf 1908904) (lf 15772319828) (lf 4362477585))))) (node (node (node (node (lf 286725) (lf 106114751766697) (lf 1007723) (lf 876630)) (node (lf 927837190414786694) (lf 35738356244535) (lf 3350935) (lf 927837190414786694)) (node (lf 972865490711117960) (lf 1925325) (lf 3285391) (lf 972865490711117960)) (node (lf 128104984289445) (lf 8389369947) (lf 12886278208) (lf 128104984289445))) (node (node (lf 2483200005) (lf 29140413874196) (lf 7449927759) (lf 16913358972)) (node (lf 46732801122323) (lf 35738289045536) (lf 3178789) (lf 46732801122323)) (node (lf 990895282853150860) (lf 13758931085) (lf 9664512016) (lf 990895282853150860)) (node (lf 1532079) (lf 6376054863) (lf 12080300084) (lf 1532079))) (node (node (lf 4764917767) (lf 4228341787) (lf 67076786634802) (lf 4764917767)) (node (lf 117108257235077) (lf 1613893) (lf 3326251) (lf 117108257235077)) (node (lf 1581217) (lf 6107603027) (lf 15771828248) (lf 1581217)) (node (lf 12684992653) (lf 486445941139456036) (lf 16912449590) (lf 12684992653))) (node (node (lf 92919001391241) (lf 106115557187765) (lf 140754468831420) (lf 92919001391241)) (node (lf 10268893331) (lf 5302181895) (lf 3293509) (lf 10268893331)) (node (lf 10773132750418740527108) (lf 51682885648454) (lf 14228414548) (lf 10773132750418740527108)) (node (lf 16040468655) (lf 7047274597) (lf 1597542) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 864788446912544936) (lf 8389501029) (lf 15301656676)) (node (lf 7674638256168252850316) (lf 12953575611) (lf 3178773) (lf 7674638256168252850316)) (node (lf 1794203) (lf 1925339) (lf 3219847) (lf 1794203)) (node (lf 1044931881915957384) (lf 8389369933) (lf 1376342) (lf 1044931881915957384))) (node (node (lf 10000343173) (lf 12148048020) (lf 131407344681134) (lf 10000343173)) (node (lf 46732801122309) (lf 869299194305052832) (lf 3309861) (lf 46732801122309)) (node (lf 855771900466610318) (lf 1695823) (lf 10200834072) (lf 855771900466610318)) (node (lf 1053944579064430754) (lf 6376103969) (lf 15772057652) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 104466222637210) (lf 13946297033705294348346) (lf 1122313)) (node (lf 14295670933) (lf 5704818693) (lf 3277117) (lf 14295670933)) (node (lf 12953329817) (lf 1744981) (lf 1376419) (lf 12953329817)) (node (lf 1433647) (lf 129757943210148) (lf 12885606464) (lf 1433647))) (node (node (lf 112709673787525) (lf 16980091067) (lf 140753462083774) (lf 112709673787525)) (node (lf 18143619768341) (lf 56630687948871) (lf 3260747) (lf 18143619768341)) (node (lf 99517145063557) (lf 1777876) (lf 15302156388) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 860263) (lf 983107) (lf 8781505959783715618958)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 68726792429645) (lf 138553766936676)) (node (lf 1543675923) (lf 1564847) (lf 3326229) (lf 1543675923)) (node (lf 12684845197) (lf 7315497029) (lf 9663963152) (lf 12684845197)) (node (lf 385059) (lf 14832853205) (lf 1925288) (lf 385059))) (node (node (lf 11074183301) (lf 34088551858214) (lf 7382827056) (lf 11074183301)) (node (lf 10268876947) (lf 1153027620096835744) (lf 3260711) (lf 10268876947)) (node (lf 999903581619536014) (lf 16040730831) (lf 10200989720) (lf 999903581619536014)) (node (lf 7315267629) (lf 753696) (lf 1597494) (lf 7315267629))) (node (node (lf 1677860873) (lf 68723570860085) (lf 68727731888189) (lf 1677860873)) (node (lf 47830433718291) (lf 97926681115943859833552900) (lf 3211583) (lf 47830433718291)) (node (lf 417827) (lf 46734747664404) (lf 1335350) (lf 417827)) (node (lf 4228243495) (lf 61029808365607) (lf 15772155968) (lf 4228243495))) (node (node (lf 13758734477) (lf 12953559213) (lf 3187075) (lf 13758734477)) (node (lf 13745371906056) (lf 6979895364) (lf 3211615) (lf 13745371906056)) (node (lf 125906229502117) (lf 8255152219) (lf 1335403) (lf 125906229502117)) (node (lf 35737416605713) (lf 8121032805) (lf 125358553464916) (lf 35737416605713)))) (node (node (node (lf 1089541) (lf 1482805) (lf 139104127590573) (lf 16912449638)) (node (lf 84672462880915) (lf 35738356162593) (lf 3195163) (lf 84672462880915)) (node (lf 846764701211852940) (lf 14832771277) (lf 9664118800) (lf 846764701211852940)) (node (lf 1433773) (lf 16980353229) (lf 105565196386356) (lf 1433773))) (node (node (lf 1543577607) (lf 1531963) (lf 1007667) (lf 1543577607)) (node (lf 14295408787) (lf 680003) (lf 3195179) (lf 14295408787)) (node (lf 4362346513) (lf 14027440332) (lf 10201251864) (lf 4362346513)) (node (lf 11879686309) (lf 59930162520101) (lf 835638) (lf 11879686309))) (node (node (lf 92919001325703) (lf 68723570810925) (lf 68727664771132) (lf 92919001325703)) (node (lf 47832446984211) (lf 954875284410613892) (lf 3350935) (lf 47832446984211)) (node (lf 1351717) (lf 118761551593620) (lf 1597475) (lf 1351717)) (node (lf 7449600047) (lf 495453140528414758) (lf 14228676692) (lf 7449600047))) (node (node (lf 13892722831) (lf 16980091061) (lf 3260675) (lf 13892722831)) (node (lf 720660063086346376) (lf 6979878920) (lf 3309933) (lf 720660063086346376)) (node (lf 10846928735012479320070) (lf 14832853147) (lf 16912449571) (lf 10846928735012479320070)) (node (lf 11215908654132681342992) (lf 1925227) (lf 14228062292) (lf 11215908654132681342992))))) (node (node (node (node (lf 155655) (lf 97318390276241) (lf 1941739) (lf 1925206)) (node (lf 26940249612297) (lf 35738356211759) (lf 3211529) (lf 26940249612297)) (node (lf 155037179789339) (lf 1695939) (lf 3309935) (lf 155037179789339)) (node (lf 128104984289417) (lf 68725718605909) (lf 1376323) (lf 128104984289417))) (node (node (lf 4630683653) (lf 32988905898004) (lf 7449927727) (lf 16912449656)) (node (lf 29138736029701) (lf 35738154827808) (lf 3195173) (lf 29138736029701)) (node (lf 10403111055) (lf 15906611405) (lf 15771762704) (lf 10403111055)) (node (lf 1925295) (lf 1576312102422495310) (lf 125356405981236) (lf 1925295))) (node (node (lf 4765048839) (lf 8254906427) (lf 8389615707) (lf 4765048839)) (node (lf 117110136316053) (lf 5704884293) (lf 3178801) (lf 117110136316053)) (node (lf 10805780625) (lf 5704933395) (lf 10201530392) (lf 10805780625)) (node (lf 15906349229) (lf 468429893160960036) (lf 12885450816) (lf 15906349229))) (node (node (lf 1206988890464952324) (lf 12953559227) (lf 140754468700348) (lf 1206988890464952324)) (node (lf 10268893319) (lf 6912925767) (lf 3162443) (lf 10268893319)) (node (lf 10773348923200854310916) (lf 51682885648406) (lf 704547) (lf 10773348923200854310916)) (node (lf 11745419407) (lf 66527500755045) (lf 1925187) (lf 11745419407)))) (node (node (node (lf 1335429) (lf 797232803100295312) (lf 7315693645) (lf 15301697636)) (node (lf 7674638256168252850312) (lf 12953575599) (lf 3227925) (lf 7674638256168252850312)) (node (lf 12550627475) (lf 1053962173398220994) (lf 3277179) (lf 12550627475)) (node (lf 1044931881915941000) (lf 68725718556749) (lf 15302197348) (lf 1044931881915941000))) (node (node (lf 11074084997) (lf 103366241058964) (lf 7315726385) (lf 11074084997)) (node (lf 10182836929063844724740) (lf 1153027620231151776) (lf 3326245) (lf 10182836929063844724740)) (node (lf 999887088542466190) (lf 6375989319) (lf 10939990040) (lf 999887088542466190)) (node (lf 1417261) (lf 770140) (lf 12080578612) (lf 1417261))) (node (node (lf 1140924423) (lf 1548349) (lf 2072701) (lf 1140924423)) (node (lf 117110136283269) (lf 6778560517) (lf 3309885) (lf 117110136283269)) (node (lf 1335331) (lf 51132995510293) (lf 12080021539) (lf 1335331)) (node (lf 3288719399) (lf 127558718357668) (lf 125357211287616) (lf 3288719399))) (node (node (lf 11611021453) (lf 106115557138605) (lf 17249050817) (lf 11611021453)) (node (lf 18143619768329) (lf 56630687883271) (lf 3293515) (lf 18143619768329)) (node (lf 125906229469349) (lf 1777816) (lf 1335398) (lf 125906229469349)) (node (lf 1450033) (lf 8121032807) (lf 1597560) (lf 1450033)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 68726792429613) (lf 876646)) (node (lf 3422724115) (lf 1581121) (lf 3211543) (lf 3422724115)) (node (lf 14832607387) (lf 7315628109) (lf 10939924496) (lf 14832607387)) (node (lf 483363) (lf 139103053717709) (lf 1376376) (lf 483363))) (node (node (lf 13221666949) (lf 34088551858198) (lf 7248609328) (lf 13221666949)) (node (lf 99516071190675) (lf 1597507) (lf 3309863) (lf 99516071190675)) (node (lf 1318945) (lf 14027448463) (lf 105563317338136) (lf 1318945)) (node (lf 4094009381) (lf 6913040483) (lf 14227767350) (lf 4094009381))) (node (node (lf 9739988966106397196292) (lf 35738221977645) (lf 68726792364093) (lf 9739988966106397196292)) (node (lf 30238247673863) (lf 125908377247941) (lf 3277119) (lf 30238247673863)) (node (lf 811043) (lf 50583239688212) (lf 12885426211) (lf 811043)) (node (lf 3154436111) (lf 56631493189671) (lf 12885884992) (lf 3154436111))) (node (node (lf 918828891648401540) (lf 139101174472877) (lf 3195139) (lf 918828891648401540)) (node (lf 17593863946248) (lf 4698177544) (lf 3293535) (lf 17593863946248)) (node (lf 1368103) (lf 6376087635) (lf 1925283) (lf 1368103)) (node (lf 4362477613) (lf 991337) (lf 14227914836) (lf 4362477613)))) (node (node (node (lf 1409359877) (lf 33538661720085) (lf 1067481769849749676) (lf 983147)) (node (lf 1220629) (lf 35738221944865) (lf 3326235) (lf 1220629)) (node (lf 990879889287708812) (lf 15906513101) (lf 13087408144) (lf 990879889287708812)) (node (lf 1417379) (lf 1135028616763703500) (lf 12080144436) (lf 1417379))) (node (node (lf 2617319431) (lf 4228358203) (lf 811091) (lf 2617319431)) (node (lf 10268876933) (lf 811075) (lf 3244331) (lf 10268876933)) (node (lf 1297071879269580816) (lf 14027440272) (lf 125354526933016) (lf 1297071879269580816)) (node (lf 12685025453) (lf 55531981545509) (lf 876598) (lf 12685025453))) (node (node (lf 84122371432581) (lf 11658630518499585720364) (lf 68726725247036) (lf 84122371432581)) (node (lf 47832446984199) (lf 1026932878448541828) (lf 3178821) (lf 47832446984199)) (node (lf 29140078338053) (lf 120960574849172) (lf 1335363) (lf 29140078338053)) (node (lf 4058562945784431820814) (lf 468430992672604198) (lf 704579) (lf 4058562945784431820814))) (node (node (lf 11745222791) (lf 16980091053) (lf 3293443) (lf 11745222791)) (node (lf 7969714099905612644488) (lf 12175328519692063703106) (lf 3342701) (lf 7969714099905612644488)) (node (lf 10847144907794593103878) (lf 122060556427418) (lf 16912769148) (lf 10847144907794593103878)) (node (lf 106114751783081) (lf 893035) (lf 138552693194836) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd92226c4050899 0xe941b2462985ce 0x16f2316c2ed0c57 0xe6c234462f87d6) (w 0x8c2319c24f0c63 0xd9a064c0c902da 0xa3c0d646358686 0xc9403b428d851a)) (q (w 0x84c0558222851f 0x18e6138822a8c6f 0x11cc23a84a502cd 0x36c079463b8016) (w 0x18fe02a80f68c7b 0xd9a320c43d046d 0x84c11b46438886 0x191e1a183528c8b))) (q (q (w 0x192607280e70035 0x40a25ac5050969 0xedc1ed464b8292 0x193e23784668c9b) (w 0x193a328c50d09d1 0xd0c1b2465384e6 0x195e1f584348cab 0x6b232cc34306a9)) (q (w 0x5640b4816f0c22 0x1276286849c8cb7 0x3f2070c49701c1 0x8140d644978282) (w 0x197e10982248cbb 0x75e0ed81d70469 0x11a20edc141025d 0x126a330c3810816)))) (q (q (q (w 0x5dc11a44818902 0x130c27c84ee8937 0xaca331c19b05fe 0x1312332c1490522) (w 0x3fa262c19b090a 0x30c2d146678282 0xe6c1ad46698182 0x15ec2f7801a8cd7)) (q (w 0x19b6084809c8bdf 0x19be0ac815b0315 0x66a338c44306a9 0x178432444c38986) (w 0x103422f46498ad2 0x19d605f81048ce7 0x11e233bc2c505e9 0x2c25f86798a12))) (q (q (w 0x19f609b83b28cf7 0x13aa33fc38106bd 0x19e617f800b0cf2 0x116a340c38d075d) (w 0x5dc11c468384b2 0x1a1e10982208d0b 0xf12344c50909d5 0xb2c1a8468b8872)) (q (w 0x436086837e8d1b 0x8d21bfc4410469 0x9fc0d6468f8426 0x1214241426d84da) (w 0xd4421f83c28907 0x1a4616582f4890b 0x16ea349c0bb0455 0x4ec1da4695881a))))) (q (q (q (q (w 0x1a66209845a8d2f 0x116234dc2cb06ad 0x11e4005469d881a 0x4e41da447988f6) (w 0x1a7e085813088f7 0x1162350c24f08b9 0x7bc15246a3862a 0x1a9e055865e8d4b)) (q (w 0x66a33dc67b0335 0xe2c1da44bf897e 0x10e41e146a98276 0x13ae27582fe8d57) (w 0x1a42132c2650359 0x9ac0d6469187e6 0x10ec22e426b84f6 0xea4086427b86a2))) (q (q (w 0x1abe0fd82a48d5b 0x222358c0ab0449 0x4ec1d941298252 0x1ad603481248d67) (w 0xd42126c10b0499 0x11cc00546b78712 0x27c115447388ea 0x1ae6084813088eb)) (q (w 0x8e235dc0db06d1 0x36c11c46bd8426 0x1b0622182388d7f 0x110c1b446c386d2) (w 0x1b0e06d86c28d8b 0x482363c0a701f1 0x1bc04646c98212 0x88c21e845c811b)))) (q (q (q (w 0x1b3602f808a8d97 0x1172367c04d05f5 0x97422d46d18716 0x13407e46d38826) (w 0xbfc32884f48dab 0x1a43664651874e 0x92e12582808d9b 0xed20f3c1e70109)) (q (w 0x9bc13246d7827a 0x9be09b83b484cb 0x99e13382750359 0xf3236cc3430d75) (w 0xda2191c3cf0646 0x10fc1ed46db8686 0x4ca36fc3690dbb 0x1bc09246e18106))) (q (q (w 0x9cc31282648dc7 0x1b961db83dc84cb 0x116a373c43f07bd 0x1b9c1b446e9881a) (w 0x1bb6173836a8dd7 0xb6016802f0461 0xda2017c10b0241 0xb1417e46ef85ce)) (q (w 0x120e241800a8de3 0xf7a379c07b0269 0x1b6a37ac2e7076e 0x1a2427046f785ce) (w 0xcc147468985fe 0x12e02581e6851f 0xb720f3c4090859 0xb0416f42dd8582)))))) (q (q (q (q (q (w 0x6060ad818085bf 0x107a161c2c305e1 0x101c21042f1880e 0x10860608638883f) (w 0x5f220cc3ff0831 0x54c0bf417d82a6 0xb5615c82d482ff 0x10a20b2c15102c9)) (q (w 0x100c1dc44298802 0x59e0a881668773 0x1bd2216c14b0d99 0x54431d46cd87d2) (w 0x11fe23f800a8c77 0x2a23bc4770015 0x12ec0cd400b88fa 0x12ee25e819a88fb))) (q (q (w 0xbfa0cdc4c10335 0x13a417f44bd89ce 0x139e27682fe8983 0xbfa274c4ef05fd) (w 0x13ec1dc42ff89e2 0x13b6287844c8773 0x1132277c5130899 0x142c269444d8a22)) (q (w 0x11f6285847c89a7 0x129a25ec50b0979 0x143423b44a78a1a 0x12ee28684ba88ef) (w 0x123a260c50d0981 0x1424254448f8a12 0x12ce28484b28953 0x12aa270c50909c1)))) (q (q (q (w 0x141427144ab8a0a 0x2e282800a89c7 0x139a0cdc5050335 0x13e424444e78a0a) (w 0x124e27c84928913 0x13da272c4f909c9 0x13e423f44f189f2 0x13a627c84e888ff)) (q (w 0x12ba26dc4dd09b5 0x137424f44af89ba 0x12e626e84b8893f 0x134224ac4dd0929) (w 0x137425144d189ba 0x13762f5801a8947 0x6a183c3070035 0x157400d42c18582))) (q (q (w 0x13e62f4801a89ef 0x6a15bc2b70035 0xc2c00d43038606 0x13ee2c4801a8617) (w 0x6a282c5e30035 0x172400d45098bba 0x14362f8801a8a17 0x6a287c5e10035)) (q (w 0x179400d45118b6a 0x14e629c801a8a27 0x6a2aec5a10035 0x64187401b8a3e) (w 0x147e2b0830e8033 0xc3a008c011061d 0x15dc28f4015802a 0x13762bb84dc861f))))) (q (q (q (q (w 0x13e227bc14f09ed 0x157c15b44f98aea 0xee60ab83b8856f 0x141227dc54d09f5) (w 0x159428445058ada 0x142e2ac850a8a13 0x143a286c57f0a19 0x1554288450f8ad2)) (q (w 0x144e2b785128a23 0x157228fc52f0a71 0x145c00d45398aa2 0x117c20583d08037) (w 0x5400c85ee8a2f 0x119a2aec6210022 0x88a2b0c2f1038e 0x5bc11645778426))) (q (q (w 0x168620684368b13 0x8b22dac2e70b51 0xfc42dd45c982da 0x17861f886148bbb) (w 0xd7a2b0c56108c5 0xd411445e3858a 0xf1421c84588453 0xd1c1a286788bcb)) (q (w 0x8c40ae83c68bd3 0xd5c1a8809f087e 0x17c633882228bd7 0x80e10482030359) (w 0x10da104c0d308f1 0x80a330c3b50cc2 0x10ca101c2b1049a 0x1062338c3ff0802)))) (q (q (q (w 0x8da27ec4e909fa 0x1bd606986798436 0x8da37cc38306a1 0x1e409a46fb8886) (w 0x1bfe00584908dfb 0x1c061cd80cd06b5 0x4400a80190a15 0x1c1620584308e07)) (q (w 0x222383c2910561 0x10c2384c07900de 0x10c2385c3ff0802 0x35c104470d8662) (w 0x132e265825e8413 0x1792387c24308fa 0x132a388c40d0716 0x66c26b4713897a))) (q (q (w 0x1c3a38ac23f0512 0x1c3e22f8459080a 0xd7c192803305bd 0x111216fc0cd024a) (w 0x112422e47178432 0xaf415c83508e33 0x7440e7823a8e37 0x1c7e1db84448e3b)) (q (w 0x1212390c1b308bd 0x1aac22c472385a2 0x1bfe37f80b28d57 0x1b92392c04507bd) (w 0x17a2372c1d3039e 0x1c6c1a9835705a2 0xcbc19883da8e4f 0x1c9602187248e53))))))) (q (q (q (q (q (q (w 0xf22395c3b70785 0xe421e4c313062e 0x139c23c84f30146 0xc5c1e1472d89d6) (w 0x1cc61db87248e5f 0x116a399c24f0545 0x111239ac4170366 0x1cd21dec451077a)) (q (w 0x141220bc4170d16 0x11460088019002a 0x992390c1b50e41 0x1c0a132c2730afe) (w 0x100c1e142738baa 0x54287470387fe 0x1cd630380190022 0xe9a39bc2cf05f1))) (q (q (w 0xd1437c43a786e2 0x1ce61c483b48df3 0x17ae2f5824f04f5 0x12161c5840d0909) (w 0xa9a39dc2710461 0x8a4115473d84b6 0x1cfe03881248453 0x2223a0c3850ca1)) (q (w 0xcbc1d9474380f2 0x1b94152474585ea 0xb2420a83c28e8f 0x1d2e39483b28e93) (w 0x8d23a6c2e305e9 0x8e23a7c28702f2 0x11fc104875182f6 0x17aa3a9c4c3097e)))) (q (q (q (w 0x7d415345eb8596 0x1d56223845c83eb 0x8aa3abc1b902c9 0x39c27d47598182) (w 0xfc42c7475b81ca 0x109417183da87e3 0x7960f2820e8ebb 0x412107c3ef0b21)) (q (w 0x18a2024c1010092 0xfd42f546e78dce 0x9e41cd864e8bd7 0x1d860f784328ebf) (w 0xf1a3b1c2c506b1 0xb2c1aa47658596 0x1da60fd84348ecf 0x1dae1db83e50789))) (q (q (w 0x1db61c283a30761 0xa9a3b7c38d0769 0xd4a3b8c25b0e42 0x8d21bbc37106ee) (w 0x19d23b9c15302aa 0x4ec079467580c6 0x11b40f581348eeb 0xaec1fb82f48eef)) (q (w 0x5bc11847798572 0x1c5e12187168ef7 0x1df620e827708c9 0xaba3bfc4a902cd) (w 0x19407e47818292 0x9641514147828e 0xaf415d83648f07 0x1e1e07381348f0b))))) (q (q (q (q (w 0x17b23c4c09f0445 0x39c07e478b8ef2 0x1e3e138877a8f1b 0x11b23c8c1c9083d) (w 0x1a6219ac333066a 0x964110469984b6 0xf4e0ae83d28f27 0x10da3cac38b06a1)) (q (w 0xa9a3cbc4690816 0x31c1164799827a 0x1e760f782a08f37 0x8b23cfc38108d1) (w 0xf6a05bc16f016e 0x190c11c47a187de 0x1e96149824c8f47 0x1e9e05a80bf0a11))) (q (q (w 0x8e414280950cf5 0x197233dc2350e9e 0xdc417f465d83fe 0x36c31f47a9862e) (w 0xf7c0ec817c8c7f 0xc4c17a47ab87b6 0x1ebe20884590f5b 0x1ec617d80ef0765)) (q (w 0x120a3aec3ed0eb9 0x9ea3d9c0a5015a 0x6428f427b8716 0x1ed62a28011002a) (w 0x1ede06d8643046d 0x1ea2124c2490359 0x88c22d80250906 0x6223dcc22108ba)))) (q (q (q (w 0x199a015c0310056 0xdb4080403181ce 0x1dfe3bf84be8ccf 0x117a3ddc37909dd) (w 0xce40f347bd8372 0x1ef411041eb83d6 0x694140433984ba 0x11c1b441a5833a)) (q (w 0x1e4a3dec0df0472 0x11323dfc15102aa 0xd0c22247c189d2 0x1f163df854e8f87) (w 0x1f1e0aa81530471 0xd42067c0cf0b91 0x15e23cfc3430f3e 0x9f423247c987ee))) (q (q (w 0x55c0a883c50816 0x191c2b143c58f92 0x119c04f80c70702 0x152c2b3827d0ef6) (w 0x159a1e2c3c50ad6 0x54c11c856b81b6 0x154c1e2852d02aa 0x102c1278468878b)) (q (w 0xed421b82a70702 0x51a3e5c1fb027a 0x152c3e380d10182 0x155c2a987cb0a2a) (w 0x14b21e2c3c508de 0x154c3e383c50ad6 0x145606d87c6878b 0x1f0a1e2c7c90789)))))) (q (q (q (q (q (w 0x191a0abc15702aa 0x31c2b1856b8716 0xf161e2857d013e 0x18c02e866d09ed) (w 0x154c11c80d1092e 0xf142a5815502a6 0x159c2a985150a5a 0x6541448772878b)) (q (w 0x12342698553032e 0x3ac3df82250162 0x153c0a88009000a 0x1f12002c155078a) (w 0x1afc2a94009878a 0x5540a980050a5a 0x125e28a8552800b 0xb1c27382e10c55))) (q (q (w 0x1154144835109ae 0x55c0048221088e 0x6540a881550ee6 0x153c2b8855b032e) (w 0x154c0028343078a 0xca40e482f0800b 0x5440aa82248013 0xd4a0abc3c50a9e)) (q (w 0xe6c23341958156 0x13dc087809c832f 0xab4031805d0cba 0x5242b9814f01fa) (w 0x27c110824f0a96 0x153c0a8815502ae 0x1982087c52d078a 0x93c14c829b07ee)))) (q (q (q (w 0x34408785570442 0x54c3b982390506 0x142be815102aa 0x154c1e2854f0af2) (w 0x4ec1534005892e 0x53e0318104821f 0x159a0a8c2910559 0xafc1dc4005800a)) (q (w 0x556194879082a7 0x1cc20abc46f0ef9 0xffc3d442bf87ce 0xf161ff84fc8773) (w 0x1cf220bc1b1082d 0x514101446783ee 0xd04180833e8407 0x80e13c82028603))) (q (q (w 0xcfe1c1838905fd 0x1a32004c0090249 0x36c31a43418686 0xd543d9833e892f) (w 0xda2269c0050d1a 0xb9c27bc34b01aa 0x7441bf83dc89fb 0xb9c1ed41d183a6)) (q (w 0xbd21edc3b706ff 0x36c07a45158bc6 0x114630884508a5b 0x5f22a5c43f06a5) (w 0xe041da454f807e 0xb2420783c28aa7 0x86c11c4557887e 0x1a8c1a8455b81ba))))) (q (q (q (q (w 0x7642144563871e 0x11cc24680ae8acf 0x31c31c4571800a 0x103434586e88ae7) (w 0x15f601382fc8af3 0x5400880190035 0xe2c1d745e38a4e 0x37406f85708c57)) (q (w 0x76421a463981b6 0x6d41e2468b839e 0x1b821e2c431086a 0x71412446a3852a) (w 0x76c08f812103d2 0x10c07141c58262 0x11ca0f4c237046a 0x140054249800a))) (q (q (w 0x11ce00284768017 0x120a23bc0050bd1 0x1423c4483800a 0x11fe002847e88f3) (w 0x1312261c0050985 0x1425f44c5800a 0x11f6002847c897f 0x66a25dc0050975)) (q (w 0x14393419b800a 0x1afe002870e8bd3 0x1cb2331c0050cc5 0x1437f46e1800a) (w 0x1c3e00287148dff 0x1d4a104c0050411 0x1433d4715800a 0x1c9e00287b88cf7)))) (q (q (q (w 0x1dfa396c0050f65 0x1942924005800a 0x2fc2f747318a82 0x12dc0bf473d816a) (w 0x139c279475388fe 0x13ce23f84c289cf 0x6223b9c4a502cd 0x1cb417f477d82ee)) (q (w 0x12fc259817c8eff 0x17a41ba87c082fb 0x120c17f45e9888a 0x111c20a86628f23) (w 0x1ea622e845f0892 0x7260e481c70249 0x88411180250c75 0x38623980e08c77))) (q (q (w 0x15c23d9c1610441 0xe8c27547b9812a 0xb1c3c847bf874a 0x84c06d82368f83) (w 0x1f1620384648f87 0x17aa3e3c47d09bd 0x3042a245eb8716 0x1f3607384dc8f93)) (q (w 0x11923e7c4130cc5 0x1f46203846f04f2 0x7bc3e885a10c49 0x1f123e9c62107d6) (w 0x69c312826508de 0x31c06d87b484cb 0xf4401b82dd0dda 0xc24182816f045a)))))))) (q (q (q (q (q (q (q (w 0x10da01bc407061a 0x1e04127863b0826 0x36c06e80df0a8a 0xdc2d682130dda) (w 0x11b41d086070b82 0xde20486110bce 0x15cc10c863b0b59 0xe1422b85fb0cc6)) (q (w 0xebc06e80df0716 0x1f562f383fd0dda 0x27c2d682550aed 0x21402e80fd0eb2) (w 0x21618481a7026a 0x59c2d682550441 0x39c26e801d0452 0x12a410c808501ca))) (q (q (w 0xe841d187bf0cc6 0x104c21384250faa 0xff421b86570822 0x3f2042c6210bce) (w 0x2142e042298186 0x18fc2e040858c0e 0x2143da81390c0e 0x7bc01b82a90556)) (q (w 0xc34184820b0bc6 0x18841f58595060a 0x189201bc7d30522 0xbd201bc0370fa2) (w 0x18c4312408585ce 0x8e422186ba8553 0xc361fb86208557 0x1862221c0dd06cd)))) (q (q (q (w 0x196c1e64037806e 0x101c0d581a70c22 0x36c37d86ba8bc7 0x1ed609d85448c7f) (w 0x3ca3acc24f0eb1 0x1d642a280db08ea 0xdc2ea824f0536 0xdc09d85d488eb)) (q (w 0x39c07284dc8fa3 0x31c067818301fa 0x1bdc2fd41838f36 0x18643e885450306) (w 0x7bc23a82a7026e 0x181c01b85d50b82 0x60c11986cc8307 0x18642f185c10c0e))) (q (q (w 0xa843ac87b48307 0x17540f78183054a 0x9641544183806e 0x1ea2154c407049e) (w 0xbb41bc84ed075a 0xd2c1b48367088a 0x179c11c817b08f2 0xff40cd84bf076e)) (q (w 0x37c119867a86f3 0xa140b0816306f2 0xa8415382210446 0x1d3c0f785e707fa) (w 0xdc2ea86190426 0x9c052847886f3 0xe043de864706a2 0x18942fd84690686))))) (q (q (q (q (w 0x96412882a9097e 0xff41bc824f04ae 0x84c3a785e7080e 0xde601b85d50c32) (w 0xaa4312879f0bf5 0xb14110824f04b2 0x18441e683cb02ba 0x60c2d6821306f2)) (q (w 0x175420386070b82 0x5b426e4183806e 0x11d609d82a486f3 0x178e12882570989) (w 0x198a33dc0c10459 0x1b9a37bc25304b6 0x37c37546e785ce 0x60c2ca46eb85de))) (q (q (w 0xaa43cd85ac8307 0x8cc2fd85450542 0x1b9c1b5865501b6 0xe8430385c105ce) (w 0x18640f7840908da 0x181a32ac0370baa 0x94c33183af0746 0x18940dd841108ae)) (q (w 0x10943e28437084e 0xa0c150824f086a 0x7bc2f383fd0caa 0xf8c30c80370baa) (w 0x6160c18595030a 0x195605a80e5028d 0x444096846b03b5 0x1e4073808b01fa)))) (q (q (q (w 0x47423084708117 0x2fc0a38127023e 0x22c26e842d00d2 0x4ec2a2833d0caa) (w 0x17541848305026e 0x4740938146825b 0x93c2168069017e 0xcf404582a709ba)) (q (w 0x7bc18483050caa 0x8340c3812d0baa 0x60c0c282110296 0x22e0d081a7006e) (w 0x1b6c12786310bf5 0x36c1738471054e 0x22c2a285c10c0e 0x18642ea81ef080e))) (q (q (w 0x8441068187025a 0x60c0c281a1034e 0x5741104037806e 0x4b621386628117) (w 0x1d9a0c1c13b0f91 0xb2c32c41858156 0xfb43d8836a830f 0x154c23441a185ce)) (q (w 0x19ca106c40704fa 0xb2c24242118716 0x11ae050871488c3 0xf0e1e387570785) (w 0x17c2242c2150441 0xed22a9c0ab0596 0xed22f8c2fd0626 0x18c2339c2c90e5e)))))) (q (q (q (q (q (w 0x101c09d85d504f2 0x18d40768646880f 0x35406c84828db7 0x112412a845a8eaf) (w 0x1d9e37686188eb3 0x7dc150479f81b6 0x6d421847b184b6 0x15123e2c4350f6b)) (q (w 0x1e7e30385c10f3e 0xbea3e4c2e908f1 0x10423c47d185d2 0x1aec07b80a30152) (w 0xd0c3df80db0c7a 0x15143cf85e707fa 0x1ce42e087d38c0e 0x16b23eac5450276))) (q (q (w 0x151432380ab04ca 0x17543cf83ad0c0e 0x1ce43e942658faa 0xaaa132c5c104ca) (w 0xaae06d8041007e 0x3cc04f836f0cd5 0x101c30385c101b6 0x189413285fb0a8a)) (q (w 0x916122810684cb 0x12c2203c15d0af1 0x1ba432d45798976 0x1044218465b849e) (w 0xb1419782f48cd7 0x15e40bf47d38cc6 0x1f5633586628af3 0x4dc1d686a10559)))) (q (q (q (w 0x8ac32d822c8d43 0x69c35080f3013e 0x11c42a280370356 0x10243cf83a108da) (w 0x69e2ca8265089e 0xa2426a866b0981 0x8e435d81d507b2 0x69c21e843b0892)) (q (w 0x11b42388619052e 0x179c1fe84090506 0xe94132844f0742 0x1e7c2e080db0746) (w 0x1a643ea41ab8a8a 0x18642ea83d902f2 0x8ec0d382190522 0x6ac31f8641046e))) (q (q (w 0xe941d185c101b6 0x15143cf85e707fa 0x1c9a0d3c60704ca 0x1b4c38785770142) (w 0x11c414b85e707fa 0x7541d2844f08da 0x36c109823902f6 0xa0c30c85c10c0e)) (q (w 0x16b4204879f0742 0x6ae1328545034e 0x130425d838d0671 0x6ac224828909aa) (w 0xe941d1823903aa 0x181c14b821301b6 0xa0c23684710b82 0xe842f383fd0812))))) (q (q (q (q (w 0x9942a2844f0f3e 0x181a0d5c1a70b5a 0x16b40d585c10f86 0x18841fb8545034e) (w 0x6ae1a18562834f 0x69a132c2710559 0xb9c30c45458182 0x304333456385f6)) (q (w 0x195406487cc8c43 0x69c0c1814704fa 0x196e1d186628307 0x165429381830419) (w 0x2420c1c5ad0f96 0x39c26e8069067a 0x149c32a8065028e 0xc241828137027a))) (q (q (w 0x19ea106c1a7006e 0x51c07280e706f2 0x151415381fb0a4e 0xb7a182c1a70baa) (w 0x1c442f285fb0702 0x18440ae8141081a 0xc14127877b0462 0x18942a28595041a)) (q (w 0x17542d681a70306 0x8360ee84348307 0xdc148814904c9 0x60e2d68183034e) (w 0x1e8c132c0df08f1 0xe2c05842df8ab6 0x12341d781a701d6 0x156c3d180df0492)))) (q (q (q (w 0xa1425f43058bce 0x170411987668613 0x13760dc843686f3 0xb7c25f852783ee) (w 0xff4142828706f2 0x88c11080250bce 0xb7e0c185c10426 0xcfc20782d10631)) (q (w 0x1114316844b09d6 0x19c05883b70686 0x122c24684c302fe 0x120c23f84790962) (w 0x37431d84730492 0x7dc0fd81f101be 0xb7c150868f046e 0x69c07585e707fa))) (q (q (w 0x84c1118221004a 0xd4a033c1830b82 0x130c19f847f015a 0xff43a7862d098a) (w 0x18641a182130bce 0x18d43de82df81ba 0x95c12885fb0686 0x170410980670552)) (q (w 0x11bc33240678306 0x69c01b83050c4a 0x6240268562860b 0x175401b830502ee) (w 0x940ae859500ce 0x170410982230442 0x53415641778306 0x17541488177049e))))))) (q (q (q (q (q (q (w 0x19e0d3803700ce 0x13b41a5871f02cd 0x12fc0cd847f0952 0x5de2f383fd0986) (w 0x5dc182c17b0dd5 0x11b430c8471089e 0x10241418285050e 0x88c01283a30742)) (q (w 0x175410982210a4e 0x5de2e0818300ce 0x123420787230161 0x11e4124863b0f7e) (w 0x8dc1d680df01ba 0xff429381770546 0x19c0d380eb0bce 0x88c11080250baa))) (q (q (w 0x5de0c185c10426 0xe3425487a902cd 0x179c1fe8663097e 0xa6c39c86628633) (w 0xde62f383fd050e 0x84c1bc82df046d 0x94412b83a3074a 0xd0c3de82a90bf6)) (q (w 0x17540bb82a90bf6 0x19c0c185c10426 0x59c25783b882ef 0x179c374845b08ba) (w 0x7540ee83dc8553 0x10e4224831905bf 0x18941d183a50552 0xe8430c846d08de)))) (q (q (q (w 0x88c11080250812 0x19c0a482ad049e 0x69c0bb8291006e 0xde60c185c10426) (w 0xf760dc81b1086d 0x112411a81790631 0x941ee82a906f2 0x189430c82230442)) (q (w 0x11b4156846f049e 0xe8c0bb82910292 0x84c03383a1074a 0xdc20485c10306) (w 0x2c24c4037834e 0x6ec21b400b83d2 0x10fc10f83c680cf 0x1aba0bbc68d0d36))) (q (q (w 0xdc3034183827a 0xc61b68030806f 0x10d201bc30d006d 0x1143dc41a78662) (w 0xaa606f848283d3 0x1d5c24182ef06d1 0xb443978350861b 0xdd61ba84448633)) (q (w 0xed21bcc3870ea9 0xecc1d283c7867e 0x3cc3ab833e87fb 0xd0c1a983ad074a) (w 0x112e26a82888813 0xc3418c83a305fd 0xcbc2c98587076e 0x36c31a83430d76))))) (q (q (q (q (w 0x61c05480a30b22 0x112422d41878b06 0xc662268444861b 0x3d2226c13b01f1) (w 0x3e2245c36905e6 0xd4c20483ad0046 0x160a204c34306aa 0x122c1aa449981b6)) (q (w 0xff2245c4990686 0x164c2c380ed0eae 0x10da076c48b0152 0x120c1e343fd83f6) (w 0x161409d80f70082 0x28c05485930b0e 0xd0c1b4832f0916 0x1efa1e3c0ed0c6a))) (q (q (w 0x79415844ed8f92 0x11bc0ab820308da 0xdc0a2829104e2 0x97c0c8828883cb) (w 0x11cc23f84d5099e 0x10f422486410f7a 0x7942cc81ab08be 0x13b41c48351062a)) (q (w 0xe841e382970b06 0x28c076863506d2 0x15342c7848b0152 0x8740c385870b26) (w 0x66c26640ed8686 0xb8417f418784c2 0x193a0c8c2bb0eae 0x4ec1138585049e)))) (q (q (q (w 0xbcc0c880f90052 0xe2c31a83650b32 0xe0418984090706 0x164c055835306aa) (w 0xd0c07685810b0e 0x3e6129830c81db 0x64616682e10f21 0x11120cdc2430889)) (q (w 0x1bca0f2c4050806 0xb1c17f4203852a 0xb9c27481528487 0x13a418c415385c2) (w 0x16ca12fc2e102a6 0xe1c275426184f2 0x95424242bb871e 0xe1e121835085e7))) (q (q (w 0x88a1c7c31508bd 0x64410b825f0336 0x1cb41aa834302a6 0xd0c1c18389067e) (w 0x9c0f4415385c2 0xd0c31a835106ca 0xba40c8419b8f16 0x1d409241e9858e)) (q (w 0xbfc18a843680eb 0x26e06e809a878f 0x19e2242c0dd06d1 0x7c17e448b81ba) (w 0xa3601b828c899b 0x9b20d6c0370359 0xdc135426d806e 0x99e01b826684d7)))))) (q (q (q (q (q (w 0x52008c0370021 0xdc00c4015806e 0x133e01b865c8033 0x15c201bc0370389) (w 0x3820e2c0270f16 0x143226ac78b012a 0x25405744ed81ca 0x1e2c17f84950dde)) (q (w 0x7bc1564527804e 0x158e00885388a8b 0x132a2cac2870985 0x72417844cb88fa) (w 0xca609284690652 0xca2131c1bb04c5 0x54289432984fa 0xca22d6c0110032))) (q (q (w 0x14c22e0c0c10282 0x1ef43bf45d581da 0x1e542b5821305a2 0x1e2c1a185490a66) (w 0x16740ca85368ad7 0x179e10987bc8bcb 0x7a417d45fb8e5a 0x181e15c80a301e2)) (q (w 0x181c308c5890a7d 0x27c1d185d5076a 0x185230cc3430f2a 0x175404f86190f1e) (w 0x18661a0834306a6 0x1f3a265c4490995 0x117c0e68449062a 0x1896127826708ba)))) (q (q (q (w 0x7bc29a85fb078d 0xd0c3ca878b055a 0x18942a481450522 0x14bc2a485330f2a) (w 0xed2316c3430f16 0x2ac2d887950c0e 0xd0c1d283a30c5a 0x6400a85628c0f)) (q (w 0x93c1bc86248ac7 0xad4102828c86f3 0x186430342af855e 0x9c401642b58c8e) (w 0x41402480e509f6 0xd340a4836d0202 0xb61a18353013e 0x4fc027c04f05f5))) (q (q (w 0xf1c251872d03d2 0x1514303c0a50f16 0xde41da85458522 0x15343c583a50746) (w 0x5341a1835306a2 0x3ac2cc802d0b02 0x564116402d856a 0x18661b6867486f3)) (q (w 0xd3407280e70a0a 0x4dc3338589026e 0x162604f834d076a 0x14e2312c3390c75) (w 0x41402480e500c6 0x27c1a6836d0202 0x3ac2a24049826e 0xd0c1a883b5026e))))) (q (q (q (q (w 0x18b60f9813e8a8b 0xc5417f86630946 0x117422f87210892 0xd441da878b0c0e) (w 0x6c41e344a38686 0x179c110872d0c76 0x171405283430426 0x1e2c2a2824f0946)) (q (w 0x1241a1835101d6 0x16241d283a3076a 0xb61a082b5005a 0x5bc3bd824f0a2d) (w 0x3c00985108093 0xb432342b5802e 0x179c3968242805b 0x16742e383430b66))) (q (q (w 0x173c04f82c50092 0x18b425f40498b0a 0x1243ca44a38942 0x17641a183a50746) (w 0xb63238341005a 0xab2024c1e906d1 0x108c3b04517899e 0x119423682b10816)) (q (w 0xe8413c8291028a 0x133a158c02d08de 0x52433282af04d2 0x162623785510a8b) (w 0x181e008801909f5 0x9a414684cf0565 0x9a623782af04ee 0x11bc13c82910f01)))) (q (q (q (w 0xabe13e822a84ef 0x191c1a185e5013e 0x142a016c02d0562 0x199c07280e70b92) (w 0x1cb41c3426f84de 0x9bc2ce85b30bce 0x171c1a1834d013e 0x1c5a137c6470b0a)) (q (w 0xa540d642b387aa 0xe941d1826e870f 0x14d2016c02d0562 0x17ea137c59b0156) (w 0x84c31242b18686 0x14cc12c85e7014a 0x9bc34b85490ad6 0xd0c32383a3074a))) (q (q (w 0x1c943d543d58e36 0xa1c293817e8ad7 0x2bc003848b0ab6 0xe943df848f0966) (w 0xe2293c0270746 0x17260b685c780d2 0xce425483c102cd 0xc5421e87bf0442)) (q (w 0x160412c845f08ba 0xdb408243c18b32 0x27c1a6851d00ca 0x179415885268bcb) (w 0x1c6c1d183a505fe 0x4dc075834306a2 0x96422f45e5827a 0x18962cd85c50bf7))))))))) (q (q (q (q (q (q (q (q (w 0x6ac22f829b0c81 0x9c38d85b10c72 0x18b61a18351062a 0x117c14d86390c81) (w 0x149c18a81ab076a 0x1c6c07685990b06 0x191c1a18351004e 0x1041b440ed805a)) (q (w 0x28c3ab80f70906 0x14d2051c3430276 0xe9417f80a30a4e 0xd44013871b0746) (w 0x1a5c30841ab8686 0xd4404f81ab05a2 0x3b401686470686 0x172428841ab843a))) (q (q (w 0x147407280e700ca 0xed409b813d0cce 0xb14323809f069a 0x1c6c293834306a2) (w 0xb4323834306a2 0x6ac075821d01da 0x3b61a18351058e 0xf020d5c43d0441)) (q (w 0xd4438d80270bca 0x34402442d18686 0x17ec29581470093 0xc54312862d014a) (w 0xf541da813d05a2 0x3b41e0809f0746 0xd4438d8647004e 0x5fa076c02d0686)))) (q (q (q (w 0x8dc11c828707ae 0x95c261414786c6 0x6ac22e42d184a2 0x3b413e822e8783) (w 0x17541a0853f02de 0xf561a18353013e 0xf561ea86970059 0xda40a382850631)) (q (w 0x18e400380970916 0x712057c78b015e 0xa74245823b008e 0xed42938315086e) (w 0x1e2c10e863906d2 0xd4401383d501d6 0x51e01686470686 0x71606f82e906d1))) (q (q (w 0x1dea0a3c1470b05 0x97a18cc5bb04fa 0x25c2458285058e 0x87431c8369089e) (w 0x191c1a880270f16 0x18e41b481e90686 0xd44013878b043a 0x51c18c86470686)) (q (w 0xe8c323809f0682 0x4d204bc0ed005a 0x6b4149846d03d6 0x97e14a8776828f) (w 0x1a5c29982b10485 0xd443c583a50746 0x25c1a1835304de 0x3c2884243805a))))) (q (q (q (q (w 0x1cc2884319802e 0x4840858109035a 0x1442039c319024a 0x48403481090062) (w 0x3fa018c141024a 0xd0c1a6836d0092 0x1f2c28e80650f16 0xd0c1a98351013e)) (q (w 0x2940a085830746 0x1261a183530b36 0x123c25982b1015d 0xd0c3df84e905fe) (w 0xb1c18cc3a3074a 0xd44013878b089e 0x124075834306a6 0xb407680970486))) (q (q (w 0x126211846c805b 0x1b8204bc25f028d 0x3b605480f70556 0x17142a4814781b6) (w 0x51c29b42438f16 0x28a0a3c78b0b66 0x133418c40a38152 0x194c0a380a30a6a)) (q (w 0xe2c1b883810486 0x1e2c19f8389075a 0x28e016834f074a 0x32413880af0bb1) (w 0x394073850d003a 0x16642e281410cce 0x1702054c0eb013e 0x194c13e85850ef6)))) (q (q (q (w 0x13ec14a8786828f 0x146400e81ad00f6 0x1f2c057810b0212 0x1dec20e854d0b06) (w 0x9f419484690242 0x27c0a0814701d6 0xd3405180a90742 0x13a41c583810686)) (q (w 0x125425c838906e2 0xe94016878b067e 0x1e2c20485488147 0x1e2c20485368153) (w 0xa8c1598234815f 0x10c410c82850852 0x7c40fb840b098a 0x14d413e866108d2))) (q (q (w 0x2a432980af0812 0xeb41c583810686 0x1e2c2748507067e 0xb41c48371074a) (w 0x78c025802a8153 0x1a414a86a30266 0x32401c826b022a 0x1434007806302da)) (q (w 0x50433380e501ce 0x51a015c5990182 0x126c0f6404b8182 0xa5403d8219050a) (w 0x7c428c84c50846 0x7dc21881ad03de 0x160c08586610f96 0x102c0e4877b0a9a)))))) (q (q (q (q (q (w 0x50423481210652 0xac025827d0182 0x28c1aa82c50152 0xd0c1a6878b067e) (w 0xe2c1d283810742 0xa8a015c02d075a 0xe2c016404b84a6 0xe2407684088147)) (q (w 0xcbc06d8371075a 0xb429980a30db2 0x98a054c02b0b3e 0x1abc1538437050a) (w 0x80404440af83f6 0x47c092812704da 0x186429c40c980d2 0x5041a680e501ce))) (q (q (w 0x199c01580a90b02 0x3b60548141069a 0x44414186a50111 0x146c03c81db026a) (w 0x14e402e80e7015e 0xeb41d080b5017e 0x167c1d2833f09a2 0x16042c4859d0282)) (q (w 0xac05480a30b62 0x222054c0ed005a 0x2a42cd40af80f6 0x102429a402b8056) (w 0x26a054c21d04de 0xa423c848b048a 0x84c158822506aa 0x3b624f83430bce)))) (q (q (q (w 0x1e2c3df833f0152 0xb41b883a50712 0x9b403940a98056 0x80c28e40738aaa) (w 0xbbc1b480d10f96 0x9dc2d980730b7a 0xec1a185c50282 0x8fc0ee828a80e7)) (q (w 0x7ec35782a7086a 0x27c039872c824f 0xcfc1c484eb01da 0x2a41b8878b074a) (w 0xb41c0802b0146 0x9442f441478742 0xedc23c82170446 0xa2a0edc35505a6))) (q (q (w 0x93c1518223042a 0x76c1e284270062 0x13ac1c08343069a 0x19401683710f16) (w 0x42c0d640318b06 0x9b4092812100de 0x147401885bc83b7 0x9dc2d98147024e)) (q (w 0xeb426d80a30b8a 0xcfc1c484eb01da 0xac054878b074a 0x222018c02d06e2) (w 0x44414a81ad040e 0x1e409781350216 0x2d405f851101ce 0x49c28e80650062))))) (q (q (q (q (w 0x155426d83ad0742 0x160c13b85b30282 0x13ac07680a30b8a 0x1e2c1d2833f0712) (w 0xac01683710152 0x2d405f85108063 0xe84018803b00e6 0x13ac07680a30702)) (q (w 0x1e2c1d2833f0712 0xb41b8802b0152 0xb60a482688057 0x145a018c3b70f55) (w 0x1b6c070403b8216 0xd941d88027008a 0x191c04a83510e36 0x16ca039c3430c6a))) (q (q (w 0xe2c1c085c50ca6 0x16c413c864e8147 0xe2c1c080a30b3a 0x1acc29a407380e6) (w 0x14d2039c02b00e6 0x642051c343032a 0x3541a1836501b2 0x2ac31a878b06aa)) (q (w 0xe241c183430a6a 0x1ce01580730146 0x1964051c2cb02a5 0xd0c0cd83528153) (w 0xd3c26687b881c3 0x3b40f4865881db 0x3743c580e10706 0xd9424b863501be)))) (q (q (q (w 0x386015834300e6 0x1e2c15882e1067d 0x3841d7838b0152 0x1e2c31a80df06ca) (w 0x1ce015834300e6 0x54c17080a309a5 0x1882051c38b0686 0x3441a6859b0cfa)) (q (w 0x3860f483548153 0x1e2c1a784cd0ae1 0x3741a18365008a 0x18d407583af0152) (w 0xd0c1b2878b01c2 0xebc05480dd0706 0x1ce039802b0c6a 0x1ca054c13d0765))) (q (q (w 0xd9402283af0146 0xac1a1878b0c6a 0x11608480368057 0x18c02e81090a71) (w 0xde2a880fd006e 0x181a039c2570f65 0x7c415240a3802a 0xbc0d640e1850e)) (q (w 0x7540bf402f84da 0x4462ad848b01db 0x1e3201dc03b0241 0x394022412180ba) (w 0xae416687c0808b 0x11600b8044824f 0xba41b4803d05f1 0x51e0dc8220825f))))))) (q (q (q (q (q (q (w 0x59a0a9c4b309d5 0xdfc30b4191836e 0xae01584030802 0x17ba0cac01f0af9) (w 0x6b20cdc0e501ce 0x8140ff81b98f4a 0xea42ae41e3855a 0x90e02d870883d3)) (q (w 0x6e2122c0e50a21 0x17428641b984d6 0x9ac118426380c6 0x34436f42318182) (w 0x90e103824284df 0x1ec04481150265 0x10443e7428b8402 0x7a61d581e88563))) (q (q (w 0x13b2159c05505f5 0x4242f742cd81ce 0xbe612c857685a7 0x842122c0e70489) (w 0x7840c0421184b2 0x7861df83548303 0x8e418cc1d50e1d 0x2fc0cd433f8f86)) (q (w 0xd0e149869e8683 0x1c3a1a8c4b30f7d 0x5ec279435584ba 0x89412b81668713) (w 0x8040d643bf8446 0x129c24343d5840e 0x125614285948813 0x8fc0c3c1b7030d)))) (q (q (q (w 0x91405f80c8892f 0xa32122c0650aaa 0x1fc0d6415782ae 0x19bc267818c8937) (w 0x127e1fb802a831b 0x18da253c3ef0055 0x18320c8c6a70322 0xfbc2e844b987d6)) (q (w 0xa4e1498386899b 0xb421c3c3a90145 0x109409643a983e2 0x133e05f86b4825b) (w 0x1a8a268c0c30f4d 0xfcc2ab44d38756 0xaf615e847689b7 0xac204dc21b0135))) (q (q (w 0x100409642b187fe 0x7460bc81d0825b 0xea088c0070221 0x50c122403b828a) (w 0xae615c83c6848b 0x32201bc141006d 0x33411540c9801e 0xfa41ed427d84fa)) (q (w 0x26e1a5809a878f 0x112121c1430485 0x19c415c4045816a 0x3260a180c88573) (w 0x3fa1edc3ed0c35 0x7c426240ff80be 0xf6c015447783ee 0xfbc2d443db893e))))) (q (q (q (q (w 0x12e61fa84b889db 0x89228bc4e50929 0xe5c0514217842e 0x11bc2c243938726) (w 0xa8c1d482a4872f 0x1a406581248753 0x14ae03e81348a4f 0x1f409a8333011d)) (q (w 0x32603080c8811f 0x41a08ac1150111 0x41e1b3837b093a 0xcce127829f0f2d) (w 0x12c210ac2150445 0x5fc1a5809b020e 0x144029823f0ea6 0x8e4296857703aa))) (q (q (w 0x36c3c582130f86 0x2f605e86c88137 0x37c11c804706d5 0x5400c82c0820f) (w 0xc3e16d82d7061e 0xb521bdc13b0545 0xe6c086449d89be 0x14fe1a48366821b)) (q (w 0x1e2c124848d0161 0x155c01282208aaf 0x110e1a584428ae3 0xd9a2bec14303b5) (w 0x13562ab84d50696 0x15c610985710aed 0x28405382ab08fd 0x3dc14382850986)))) (q (q (q (w 0x36c3e1807301e6 0xb0c19d45958426 0x1b7c14180488587 0x170606d863f0677) (w 0x17042e4c3a106d5 0xeac1c345c181b6 0x175613c8584870f 0xed42f2c1370e0d)) (q (w 0xc9c1c082f10382 0x17542c284650c9e 0x13a424a85828383 0xe941d185610622) (w 0x161c2c983b303ee 0x70412782a3054e 0x1644173851485e3 0x158629883278186))) (q (q (w 0xfc40e082f10276 0x155a0e0c1970736 0xeac02442f18886 0xed42f281ef0866) (w 0xe041c9859107d6 0x55c232864f0816 0x7042ea854d0b0a 0xfac38284628093)) (q (w 0x108c1da85910702 0xa0c1d983a108da 0x55e12780490546 0xfdc0e0c39b0ac1) (w 0x65c02481570276 0x55e063835e8093 0x5340cbc0090c61 0xe4e13c839b0186)))))) (q (q (q (q (q (w 0x1252024c3970091 0xe5e15382a303ee 0xc9a231c2e70b21 0x160a193c3f10736) (w 0x4ec2c985870b2a 0x33419444658a62 0x11942c043298736 0x146419381430652)) (q (w 0x163c02483f10f96 0xe462738390864f 0xe6c0cb43c98792 0x1e1422182a8832f) (w 0x1094176864c8553 0x11961a5836887e3 0x118e189846305e9 0x118c1c884010789))) (q (q (w 0x1e2c1ed844f076a 0xeec1d983a50746 0x4ec0e04327864e 0x1261fb8049064e) (w 0x15f2062c0c50a71 0x6542ab41c18186 0xe041998576832b 0xabc2da4327875e)) (q (w 0x139e17385d088c7 0x9dc1cd80c30a2a 0x41c0ca83268ac3 0x110c07583db0426) (w 0x14520cac3b30ac2 0x19a41d7838108c6 0x16f20cac3db032a 0x30c28a832785ce)))) (q (q (q (w 0x6560ca83af0702 0x1742132c0dd04c9 0x113c1c88673076e 0xed42e785d307b6) (w 0xe8c1d2878b0726 0x15cc2c44393832a 0x10041e386168a2b 0xa1c14285788ac3)) (q (w 0xd8c2b9c6450472 0x10fc1db82f5025e 0x1cc1c886730592 0xed410983a3074a) (w 0xbd4173860c825f 0x113c09783910626 0xe8c1d2878b07b6 0x1c2c1c983b5032a))) (q (q (w 0x8dc2448494825f 0x7141b181f700ae 0x8422082f5086e 0x19cc164831709b6) (w 0x113c1e483910be2 0xe8c1d2878b07b6 0x3ac3e5870b076a 0x169a1c9c1950726)) (q (w 0x4bc1c983c984fa 0xbd401182d4825f 0x159c11c439385f6 0xf141c9836305ce) (w 0x1efc26084e10a02 0xbd226dc3a3074a 0x9de189827709ce 0x9dc1e2840109b5))))) (q (q (q (q (w 0x1e2c1ed844f076a 0x9de1dd83a3074a 0x191428082850975 0x7dc1b182e70852) (w 0x10c421b82f503e2 0xe9426d83170626 0xeec1da870b0426 0x9dc3c583db089e)) (q (w 0x4be0ca812f0426 0x9de2ce816f0f35 0xe44189846305e9 0x1e2c1ed844f0cd2) (w 0xe8c097870b076a 0x1512097c195074a 0x1242d9846f056a 0x19cc1a8854e88c7))) (q (q (w 0x1b341db842705f6 0x16f4237c2e7078e 0x1472273c78b0ac2 0x6520e0c5550382) (w 0x4bc2dd812f09ce 0xe4c27087be89cf 0x151617a83130a03 0xf6c1da870b064e)) (q (w 0x139c0ca83bb0f16 0x15141da412f825e 0x11e41328464864f 0xbd416782c90f7e) (w 0xb2164c2e7060a 0xb24232c5d10ade 0xa2a273c78b0e16 0x30c0cb857d052a)))) (q (q (q (w 0x15bc39885250736 0x4f438582c901d6 0xe843c5804909ce 0xa2e0ca812f026e) (w 0x1ec100811509a5 0x65c032857d08a2 0x148c1cd80c3021a 0x136c2e78311027a)) (q (w 0xa2c307856d005a 0x1241ed844f0426 0x4dc0ca83a10f16 0xfc360402d825e) (w 0xa2c1e44115838a 0xd2c242402d805a 0xb9c1828557038b 0x121c0e284728517))) (q (q (w 0x10dc04381c580ae 0x8c38584db062a 0xb9c18282f505f6 0x3ac3c583db089e) (w 0xb41dd8195025e 0xf2602484650426 0xa2c02b8409077d 0xc1417a82fb0046)) (q (w 0x1a12145c21305ce 0x10ac04781ed01a2 0x16b414a807b0402 0x30c086831103b6) (w 0x185c39884db0736 0xf6c227856f0a4a 0xa2c1d080eb0f16 0xf6c10983c9027a)))))))) (q (q (q (q (q (q (q (w 0x4bc09b80eb0092 0x23e01683bb032a 0xbd417d80230389 0x7163c582e7060a) (w 0x19a40e282af0b51 0x23c28a8277027a 0x3ac02483db005a 0x23e231802d825e)) (q (w 0x14740e082450405 0x124047813d0736 0x4bc09b81950742 0xb441cb402d805a) (w 0xb9c2e0408f89d2 0xe6c3b182f4825f 0xdbc3af85d105ce 0x2842414195805a))) (q (q (w 0xdbc38041c1814e 0x1e2c164832683b7 0x150c1ed81ed85ce 0x80e1d9802d0a82) (w 0xb9c36f840103d9 0xa1c15587530766 0x3dc11c80a70142 0x80c06d87750f86)) (q (w 0x654109878b07b6 0x150409e81c48407 0xb40ca82030276 0x9160ed85328407) (w 0xda213bc203005a 0x1bfc1a581db0b6a 0x1dd407b82ab003e 0x1e2c1ed827701b6)))) (q (q (q (w 0x76e101802d032a 0x80c0ed813b0489 0xc9a0cac02d032a 0x14d20edc2e708de) (w 0xeca016c195005a 0x80e1ed819503b6 0x80c200840306fd 0x80e0ca85bd0f16)) (q (w 0x1444121828d0559 0xe6c29380bd0416 0x15542d982610a3a 0x4ec09b81950092) (w 0xfdc01682030272 0x12637d86ee805b 0xf820cac0530e6d 0x80e17386df0466))) (q (q (w 0x155a119c0590e85 0x9441104243812a 0x1d4c25881630976 0x8dc06f807302fe) (w 0x5fe109868f0916 0xe7a122c3f308c1 0x1a0c2e9426186fa 0x10043d042778b56)) (q (w 0xaec2ab428b8806 0x1caa146c78b08f2 0xaee16582af87d2 0x1692193c6f106bd) (w 0x162a1bec5a307b6 0xf6c284439f805a 0xf6c2c643bf805a 0xe5435643c98b16))))) (q (q (q (q (w 0x2161f680848803 0x100e07b801f01e5 0xbbe0bd82ef0d85 0x10262d2802b0cd1) (w 0x1352230c3710ca1 0xe1417f42f185e2 0xfc02083de88c7 0xa92020c2bf01ee)) (q (w 0xfc27942a58e3a 0x8ec20180f70432 0xfe37a82a5046e 0x86622f84cb08b1) (w 0xafe2dc83db0b6d 0x1062232c02b0b99 0xac220cc4c509fe 0x10c2158c449088e))) (q (q (w 0x1d24331446f825a 0x1694016837c88e7 0x12161ed856886fb 0x9642a88669045d) (w 0xe4a243c159049e 0x5641e644cb881a 0xefc206857e89a7 0x135600780170026)) (q (w 0x13ac25b82650ad5 0x1bbc1b2833109d2 0x116c167843b088e 0xf1c3a484d50e56) (w 0xb9c2ba855f076e 0x15fc1f7802b090e 0x3c00b8013077e 0xf3c16b841e878f)))) (q (q (q (w 0x67c1e3856d09a6 0xfbc015850902b2 0x3c00b8013077e 0x12f426f839285af) (w 0x1eb41bf83650662 0x117c21c843b088e 0xb9c2ba855f08b6 0xefc2bf83ef0056)) (q (w 0xf1e00780170026 0xf1c205867707a1 0x121c17381590ada 0xefc2bf83ef0056) (w 0x5c285857b0ade 0xf1e2978013001e 0xb5c1e383bb07f1 0x4c00780170a16))) (q (q (w 0xb5e2bd852f0ade 0x15421bcc3790aa1 0xde629783790182 0xe74234841b0011) (w 0x294056800a8013 0xb5c287400b8426 0xb5e009800f002e 0x143a1cec3ef05f5)) (q (w 0xf1e009800f002e 0x134407e804d0739 0x14bc0a4801305ce 0xf3e2bd82d7069a) (w 0x10ec1a583550e4d 0x5e417386ef06d6 0x15fc11b8239060a 0x3c00b85ef005a)))))) (q (q (q (q (q (w 0xa5c2ba855f0026 0xf1c1e780d10426 0x1b3a1aac3e305ae 0x15340c683cf85ce) (w 0xb5c0d4815b07de 0x6361e383550af6 0x6342b284a70af5 0x3c00b8511078e)) (q (w 0x195a0c6c3790026 0x5640c481ef084a 0xe7402684fb02b6 0x4c00780170bde) (w 0xc8a0adc18d05c6 0x76c1d3418982b2 0x13041e284f50716 0xc5c28981e7065a))) (q (q (w 0x1a5c1d983710862 0x68c009800f002e 0xf8c21185750abe 0xa5c16b813b0776) (w 0xf340c4841e831b 0x68e1df850e8313 0x17bc211846d08e2 0xe840098017001e)) (q (w 0x3c0d141a98506 0x1f4a0edc013002e 0x134c0c683d1050a 0x11c4206846d0ada) (w 0x102c18b81db0afe 0x10d421881f703e2 0x157c0ac82830352 0xecc1b883a10aea)))) (q (q (q (w 0xa5c16b86970276 0x5c00785ef07ee 0x1c34331418d8026 0x157c025838d08ae) (w 0xdc409d82a30aea 0xb5c23a81f103ee 0x68c2bf41a9852e 0xfdc1d986970352)) (q (w 0x4ec009800f002e 0x6342bd829705ae 0x68e170836a831b 0x6a61b582e70add) (w 0x6260ac819f0311 0x6a406d815b0add 0xc6411b419f856a 0x67c28741a98472))) (q (q (w 0x67e009800f002e 0x15d42af82c90add 0x143c1f9819f056a 0x4c00780170a0a) (w 0x1f418783d083b7 0x4d422c801b0816 0x5c09b83ad0272 0xe840ac8013001e)) (q (w 0x1aec074843b0802 0x56c17381ed01d6 0x4c00780170a26 0xf8c2bf834d0aea) (w 0xa4415a81db0312 0x6342ac819f078e 0x15a4016857a801f 0x12142b2400f801e))))) (q (q (q (q (w 0x104422c400f801e 0x5e037811c8027 0x1b4c12e81610355 0x24410584fa81d3) (w 0x4c406880f5009a 0xe84139801b0522 0x27c1d7869708f6 0xe0408c81130236)) (q (w 0xcf41b7835906ba 0xfdc01585090582 0xc2c18183070e6a 0x6e28f85ef001e) (w 0x44e1c283a3075d 0x13841c982e70a25 0x11641d784110f7e 0xac15b84f90d3a))) (q (q (w 0x1cd41df850d07ee 0x3c1858303060e 0x13441af41198bde 0x142416081190702) (w 0xc1c39a83f70056 0x17bc007830b0606 0x22c1e841198036 0x117c205840d08a2)) (q (w 0x143408c843d0582 0xc1c39a85ef077e 0x22e007830b0606 0x10dc13981ef02a1) (w 0x22c127845304b2 0x4641fb83b5026e 0x1cd42f783bf0a1a 0x3c1858303060e)))) (q (q (q (w 0x74c14f82188117 0x114c21884370e42 0xf440ba81b88237 0x10341588451039a) (w 0xe9408d845f0816 0x22c29c83b5075e 0xfdc16082b709f2 0x17bc1df850d0232)) (q (w 0xc2c18183070e6a 0x142433f808b801e 0x1cd42f783f70056 0xb041858303060e) (w 0x55c29c8789001e 0x10f4045838108aa 0xac284801b0232 0x17bc1df83f70a1a))) (q (q (w 0xb0418383030e6a 0xda200dc00f0616 0x31c115408b8876 0x174031850e8233) (w 0x122c3e186fe82a3 0xb7c3a341578f16 0xd442214159876e 0xcdc044415b8222)) (q (w 0xe941b541758122 0x6ec0da82a68313 0x14406b80f6831b 0x6d63458752833f) (w 0x2ca0edc2130f25 0x4155852d0222 0x12ec24984b101da 0xa1c1428239092a))))))) (q (q (q (q (q (q (w 0x112059c0db046e 0x92c09240458282 0xe541ad41e7823e 0x7be16d85c683db) (w 0x82e0d981b1044d 0x47210cc40d055d 0x14423c42278216 0x7e4239424b80a6)) (q (w 0x10e4223844903e6 0x7ce206869d086e 0x19420fcc7250ea1 0x1ada139c3b30706) (w 0x102409042a3858e 0x4862d784ed029a 0x14e40d6816b0071 0x22418d807900f6))) (q (q (w 0x47c08583d50122 0xabe03885510286 0xb7215ac24b09d5 0x197a019c033064a) (w 0xade36380a70042 0x1b616c806d0655 0xb062d1802b0b49 0xb262fe83db0c11)) (q (w 0x8ec201804702ad 0x55e06d863f0c7a 0x8ee11b80ed0471 0x133a16bc10b0265) (w 0xffc20c42dd8296 0x32e06581ee85bf 0x62204bc00f012d 0x28410b418985c2)))) (q (q (q (w 0x85e14382a483df 0x2a152c42f0995 0xf9c020400b8f16 0x46e385811a8083) (w 0xf4a181c3ef0c39 0xd3c2fd83c10816 0x9da183c259058a 0x4400d427787fe)) (q (w 0x4940e180388023 0x70e18e831b03ce 0x8fe120823f046d 0x9061ed802d0bed) (w 0x18c2009c3130025 0x1044389430b84da 0x117422c823f0376 0xc661cf8598862f))) (q (q (w 0xc6e0ea81dd07c1 0xfa191c2470f75 0xfe0cc8193050a 0xc9a0ccc49f0c4d) (w 0x1a4c04e85e1022e 0x1342cc8263016e 0xf601e8114813b 0x189c063809d01f9)) (q (w 0x166406782cd0282 0x17fc0cc860a813b 0x49a04ec09d016f 0xd5c1a98345068e) (w 0xe8c3b782fe819f 0xbea08ac3b3074a 0x131408a411785c2 0x6663628236824f))))) (q (q (q (q (w 0xeca131c4670cc5 0x2fc07f42cd874a 0x73c0e983e081ff 0xf440b883fa839f) (w 0xa1c23e43258796 0xe4c1738428864f 0x1efc27484e10a0e 0xeba195c3a50746)) (q (w 0x13408b4337874a 0xb841b580d101fa 0xe2c334814d07ee 0x16bc1be85b1066e) (w 0x42408f4117874a 0x158c0328071055e 0x19a409e84010a36 0xe041c583b30b46))) (q (q (w 0x5041968581066e 0x16741d2837d0b62 0x68a08bc5af022e 0xe9408b853301b6) (w 0x7f421a41178b36 0x4ec09c82890326 0x3b420183eb07b2 0x131c25b84d90906)) (q (w 0x1a0425e84e905fe 0xd9c0ea80470692 0x1e8c3db844306d6 0x36c08b859f0b56) (w 0xdf42d8859b0a66 0xac422240ed8b5e 0xf641eb81d50862 0x156c10d84f707d6)))) (q (q (q (w 0xf437f834b0222 0x3dc0798403096e 0xe341d684e902ae 0x45c2cf85ab0716) (w 0x16c42cd853301b6 0x3b41d185af06fa 0x12d41f5823a8273 0xa2422f84d70236)) (q (w 0x1ef411c81d50562 0x10f421d84490c82 0x16ac1da813b062e 0x14cc06d81170b3e) (w 0x16bc1be85b10b36 0x3b609c80ed0746 0x120c1a586ef02b5 0xfd416a411b84ca))) (q (q (w 0x38437b83968273 0x56e1c2838d09d2 0x46c174803d05f5 0x22c37483928327) (w 0xdc12780d10b6a 0xecc1d082910076 0x15440ad859d07ee 0x19a41c085810b36)) (q (w 0x12f426f80ed0716 0xe142d5859f071a 0x45c2d7837d0b62 0xbec01182a8806f) (w 0xfdc2da836b05ea 0xe141c682ff0b36 0x16ac2d7837d0b62 0xdc1d681170b3e)))))) (q (q (w 0xee0e285a8806f 0x16bc2cd83f70dae 0x56e01b80ed01d6 0x13407e80b90189) (w 0xb041d7836305f6 0x52406885af07ee 0x56c2ce8121006e 0xcaa05cc58101da)) (q (w 0x21404584270026 0x7cc2d485b50dbe 0x2e408b859f0b56 0x16c41d783f70056) (w 0xec2d7803706fa 0x3ac2d7859b07ee 0x1bc5a501da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(4,1139523418284359828),(5,212951378718396210410770571270),(7,163),(8,981897982155833478),(9,68727664648261),(10,119860593524871),(11,6936754982421592703121),(12,119860593524883),(13,9798992004),(21,6980034645),(22,139102516093015),(23,76472675441738631538278548),(24,88859885128368867582066694),(25,14228693133),(27,1474612),(30,47832446869511),(31,19949674366113580356673558),(32,36573806527539157284364295),(34,122060555886739),(36,463918594536169494),(37,562985691710447648),(39,57179302404103),(51,57178698678317),(54,71334740884036637108084869),(57,454899300049502253),(58,8117490733721517818004),(66,6912925764),(69,67625804152854),(70,7674638263316085088398),(71,17614096554156082120668581585479909408),(75,1153043561941565590),(77,3763527634444456501268),(78,138550613057660),(81,119860593524904),(84,6308765713),(87,6494042131851214160008),(89,17614339965356664462551217365867397145),(91,16913170556),(94,990909028627644563),(100,76472675419209087589687429),(101,8449568142649289932933),(103,3911124121526621863942),(112,35737819275296),(116,68726255165485),(124,68726725025851),(127,7969714099905612619909),(131,423386197420032007),(134,139103120875733),(135,35738154827801),(136,1324114371378864147),(137,8389353559),(138,15053106172380370714656),(140,117110606307481),(141,8296488484324470090899053527220228),(147,309517049565595594687703777312),(148,67404108418090684514402440),(150,33551491928950896100589612),(151,9445201396731224711193),(156,97927455973774946325798916),(163,490925348289396781),(167,7969754636150751002757),(168,761192459464155222),(169,10884056434532395089986),(170,16913375373),(171,3210111805282712813593),(172,3837386693622905561120),(178,1315079681447600132),(179,1315106069726666756),(186,7637744768020833730696),(187,31435797966661147397955637),(190,32038674285319895036256262),(191,17614340000019892293845105676510470190),(192,11879637126),(193,4362584081),(194,454910297111961625),(195,37480611406061045989883941),(196,5839118358),(198,59927746158624),(200,88255274563518880117104644),(201,8296488484325097329742653849788420),(202,468429891281559557),(203,9335079439122679726228),(204,391851654649405462),(205,84122774044792),(207,30238717452295),(208,56631157776409),(210,1135012671898681519),(211,57180980633648),(212,32038895677778925147488278),(213,67623992074276),(214,102266259734690),(218,31435834743030412382093316),(220,99517480665250),(224,15089733919008555704326),(225,41874921398445464383484466132451131525),(226,3837386685925652889616),(228,1067474069577007252),(231,468430990793383983),(232,468430989786751023),(235,30239925592079),(237,562985691240636452),(240,3726688205987186515988),(241,7121298999746523054240),(242,7181320242),(243,623988277804270929959900577932),(244,14966947960),(245,1958031),(246,120411020501140),(247,29139474259987),(250,292766964148076561),(252,3837386691972967055367),(257,4058752127208035704887),(260,14647012062339038109700),(261,29140346839060),(262,57178832896047),(263,11275280489),(264,563005484463300661),(266,32989308690452),(267,292764215503224854),(268,68726389776452),(275,846779545021481100),(276,959354691829022856),(280,815247201072857241),(281,6493974574008512905351),(285,10847144912743133528070),(287,33539064520726),(288,139096341921879),(289,3099161103420054618116),(290,8389435477),(292,1751936540138848260),(293,1787965337627672585),(294,12752224443),(303,1153043562142892182),(304,1135028616360984731),(305,20771337592410081520240230993544724512),(306,14647106643980540108804),(307,106115557081250),(308,1139516819939541152),(309,103915996954786),(310,139100905914530),(311,5571412163400812912710),(313,262471399027029487939349921824),(315,864790092891242603),(317,68725181546556),(318,16980287669),(325,66527634972742),(326,2535563671855190409825249164050436),(327,108313439240333),(329,12819202210),(337,5704925261),(338,97927603565741934511702065),(341,391843405828792327),(344,4612240021110173220910),(345,57179302469649),(346,262470492037476332790977019913),(347,247727118711201797),(348,15053011587991498956848),(349,59380540940373),(350,32039670540121858879045636),(351,1736758),(353,8781650092566124806278),(356,1736824),(358,5839118368),(360,14905446628856040955950),(361,85221144821880),(363,999903583431557262),(366,990895282383364229),(367,37480722248663321169739820),(375,463918594066161671),(376,28412966872728175315566596),(377,68723436593188),(380,562985691240636436),(383,15053020595190753755202),(384,1712272),(385,138546787590249),(386,468430991934283783),(387,574473393843658247406673633301),(388,119687567144360528807575596),(389,1139540462392426658),(390,68726724984891),(391,1031444175731146949),(395,170161456337568177856763592359962047053846),(396,756672915240050772),(397,468430990793498671),(401,1837536825943253055),(402,129757741613189),(403,117571946960034927953240108),(404,1139536064345972896),(409,9335043350394021847073),(410,140751515803838),(412,563000534513369133),(413,633892399334489998594207637526),(415,17614035672260416187960691620623622166),(416,84122774184056),(417,122058341351574),(442,441403896880578610),(443,52232909922324),(445,35738289143833),(447,495453140528414807),(451,14966948008),(452,17614360195764928077432756408097587204),(455,563000536124137532),(456,307041169708493863709275947074),(457,11953958589106255134790),(459,14905446628855973863456),(467,1576312102623821902),(468,14905446628856108064800),(476,15053034108739421585474),(478,37782953708079925550268453),(480,563000534983155748),(481,88255422209552704338296836),(484,1736872),(487,75323526668375),(493,712789),(494,6979690533),(504,468430992874070095),(510,59380607754257),(512,1794261),(513,17593863946245),(515,743162664973017148),(523,563007134804353069),(528,12953493657),(532,1648378493358686254),(534,936832844864536709),(545,51682885427219),(549,1765446242529656878),(550,35735805788168),(560,32040039520043727525085250),(561,123315045764143296235012162),(562,105560096284736),(565,1182079702824601934320332160512943456423944196),(567,267426484357386764673255686188),(571,1842030526073356337),(572,1787965337157812228),(574,1751958533056086060),(575,1823994134176776196),(576,3318039),(577,1842008532686258180),(580,3318025),(581,47832917008403),(583,3252501),(585,3318037),(586,14905446628856175190060),(587,37480611406062145702838309),(588,92364815409175),(589,837764099563708551),(590,14315123807345938309124),(591,8120885333),(593,980480550009685442547434135576),(596,3252517),(597,3285285),(599,3350821),(601,3252519),(604,15301812329),(605,1769972931565568044),(606,14352044320389790793794),(607,1783483730447679532),(609,1819512527466643500),(610,1842030525603495980),(614,105561237299264),(616,84122639843412),(622,57177826238501),(624,3252549),(625,3285317),(626,3318085),(628,14942340130748496445506),(629,14610298737421724516418),(631,1837536825943212090),(632,3318111),(633,262463237744553761983627837444),(635,47833453633555),(637,92368775725188),(638,56630687506451),(640,2150192939741899187634674007064642),(651,11990861065210066034732),(661,8191286718314249896081),(671,51683154124822),(677,54432000286740),(681,454910295635566617),(683,3099161102320341663748),(686,119860593524856),(696,25389656068923175989297158),(697,2150187977402165231818591191613446),(699,32989040254996),(700,32040297616812779986280454),(702,9335043388883439091857),(720,68726456885296),(739,7231862348606625349765),(740,122601385541654),(750,125352446599222),(753,15089914069593136472110),(757,815220260151795797),(759,80273342496888),(765,563009333223759925),(788,56631157776466),(789,8389378133),(791,8121032758),(793,139104060350525),(795,382838957366747161),(797,247607957346947703477347958790),(798,391843406298685460),(799,391851654649405465),(800,67624126308374),(801,51682885394454),(802,34088551882774),(804,84122774044758),(805,972883632652992648),(806,495453140528439366),(808,32040039506532928642973762),(813,2150170652891555898194182166396972),(815,30240126828564),(816,1139514066797461536),(817,262470492037476332793191841836),(819,954851092201652372),(822,10067542163),(825,468429893161033760),(832,8389378125),(833,563017030878896181),(835,32989040255012),(836,11990861078954968186946),(839,34088551882790),(840,6778691654),(842,125352715067446),(843,6174547993),(851,382836208453320729),(852,68725181521945),(853,4612172464368527310916),(856,382835108740366361),(857,6308765721),(860,999903581619536019),(862,30240126844950),(863,37782916774043436552929324),(865,391851654179504153),(869,563000534983155732),(872,68727664713788),(874,720660063086346249),(875,6174547985),(878,495453140528291910),(881,8117414164280642797713),(882,468430992873758767),(883,468430992404308006),(884,68727664844860),(886,56631157776406),(887,56630687973398),(890,34088551653395),(892,6107603012),(894,8191210140627239051399),(895,25389877416323669033009156),(896,139102718173365),(897,58830852235332),(901,876648),(903,3910998008641286946860),(906,144296838723706290810476723457673614475268),(908,68725651243067),(910,30239858483222),(912,68725651152941),(914,468430992672219143),(916,468430992672809039),(919,3837377684776262672452),(921,103908211408928),(924,5704884256),(925,106115020128404),(926,84122639843448),(927,8117490733720645304465),(928,309517049860865112452306141250),(929,6493974569610130817159),(930,57179906801696),(932,563007134804754509),(933,468430992672677920),(934,57181517504580),(935,463906499438460975),(937,30830043577577798159613956),(940,68726724976693),(941,92369245626500),(942,6913015887),(943,16980287681),(946,468429893161099300),(948,60480119382033),(949,59380540940324),(950,68725584355360),(951,8389238816),(952,563000535318634528),(953,1747451633954234372),(954,35735805804564),(956,991299),(958,792726454156722215),(961,562985691710398496),(964,81917643235378),(965,67),(972,35738154827793),(974,97311141642300),(982,57180846399558),(983,563017030610559046),(984,68723839320109),(986,60480119250989),(991,14610298740171107565634),(994,7382827053),(995,1463728156904374316),(1000,57180443181063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2720287,get4 s2720287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2720287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc8a01dc56904cd 0x17d205cc247098a 0xc22062c02d093e 0x124c058848b050e) (w 0x940b384ad0952 0x41e08382f081db 0x1c6208bc0e50035 0x7540c3412184aa)) (q (w 0x56e11c8237047e 0x191411c81d50711 0x12b41e141878426 0x27604e85488347) (w 0x18020f9c2410c05 0x28431d40c5818a 0x9643cc423f8446 0x91e12d84c48483))) (q (q (w 0x14fa08ec2610239 0x1034355425b8746 0xdc066873a84c3 0x12e142804a8513) (w 0xdaa0bfc17f01d9 0x45a154c0df05d2 0x10c005411781ce 0xabe03486488017)) (q (w 0x84c11b800b0469 0xecc1b883908017 0x1ec14a81328583 0x6e4135801680f7) (w 0x5e05d810900f6 0x4600c80150021 0xda00ac26b006d 0x824322401984fa)))) (q (q (q (w 0x2ee25e849c80f7 0x4ce12e814708b5 0xda0a3c285064d 0x10441c9420984e2) (w 0x1d7c1e4426b881a 0x55c1d6831684fb 0x161c2c581190a62 0xe8c1d282970b26)) (q (w 0x191401b82710c82 0xc5a08cc27d0b32 0x1c3c0ea82390426 0x161c22e84590376) (w 0x8320eac2970b26 0x30c36a420d8e3a 0x36c1b1853105f6 0x9c6015858b01a2))) (q (q (w 0x117c21b87210e1d 0x46410681d50562 0x161c1fb802b04e2 0x9f42cc82970b26) (w 0xe8c1d281450b2e 0x1a3a08cc3af0b1a 0x4b40e985790e1e 0x95412e8431086e)) (q (w 0x108401b857108ae 0x54a0eac29701d6 0xdac321823b05c2 0x75429880db0342) (w 0x161c22182a907ee 0xe142c685970b26 0x166408c838b071a 0xf408d415384fa))))) (q (q (q (q (w 0x75606d840301ee 0xba40c9813905ed 0x62708001007a 0x99c0d680750145) (w 0x4d41a1807f0102 0x46c00e84fb0eb6 0x14c406180450002 0xeb43df82ff03aa)) (q (w 0x10040a983a1074a 0xe141c5838d0b16 0xa440a281190702 0x161c13e85990b1a) (w 0x62cb854d0b26 0x160a00ec3ab0a55 0x29c07a40018002 0x784358403d80a6))) (q (q (w 0x14e0558441087e 0xda03ac2610b1d 0x1acc2c2407f819a 0x28e27e82b48103) (w 0xda066c7bf0765 0x96436540c18182 0x46e14187828233 0x13ea09cc4fd0495)) (q (w 0x71c046806d00f2 0x42c1338281037e 0x47c092857d0212 0x17e2036c0710a9a) (w 0x6aa0a9c623005a 0x63415386830362 0x5cc01b418d84ae 0x5a60b4803682e7)))) (q (q (q (w 0xda0c9c22d006d 0x31c01b41ab8456 0x6c61178036818f 0xda0b6c16d006d) (w 0x1c0401b416f82de 0x69610e81a4838f 0xda0f0c5eb006d 0x8c401b41b98372)) (q (w 0x8b619480368457 0x9da0f3c21d03cd 0x8740e1422f843a 0x27604e80368387) (w 0x1b200bc017006d 0x2fc2e34037843a 0xe541cc801080db 0x8762f183b8817f))) (q (q (w 0x8c600a86e30371 0x182a11dc253048d 0x1dca123c2590736 0xc1c13d4261828e) (w 0x99e1c5811904b2 0x7660ec81dd0d1d 0x15a4148803b03c5 0x199c0a786488077)) (q (w 0x1034002414f86da 0x117419c845f0892 0x5443be86bc83bb 0x59a049c093012a) (w 0x54623e84490dd2 0xb940a881610725 0x124425e84ab09c6 0x24c2b880b1091a)))))) (q (q (q (q (q (w 0xd340ee8385071a 0x1e240ae8025029e 0x181410985770442 0x182c12780eb0bbe) (w 0x7340ff82ad0412 0xa442b482690076 0xee2c6860907ee 0x16340b780c10325)) (q (w 0x53e15e81848127 0x109417686dd06c9 0xf6c18c4151874a 0x161409d82cc82bb) (w 0x404041858002 0x28438a85788103 0xfc10986bd031a 0xb9c059403f842e))) (q (q (w 0x1efc0ea82fe8167 0x13dc0598771071a 0x160c01f86ff0436 0x3cc20180f700a2) (w 0x5741a685870b26 0x61400085850276 0xfe24c80810746 0x2a4040c0010b09)) (q (w 0xfdc0e285908167 0x2ce2c1803f0166 0x16404481bd0361 0x1d202cc07d09f6) (w 0x1b406582c507ee 0xe0402c805f02e6 0x31c00b823100de 0xe8401f85310282)))) (q (q (q (w 0x540ae81b90166 0xa1409340158a9a 0x5e0c1813d050e 0x14641188015017d) (w 0x164c0dc81af002e 0x57406385870a9a 0x20401f85310282 0x80c02440158b06)) (q (w 0x3442118591041e 0x5414a825f08da 0xb414b814108e2 0x160c040803f0a62) (w 0x7d200ac0b30742 0x1e7404640178476 0x1d6c00e80970506 0x42c28141085a))) (q (q (w 0x5fc0ed404980fa 0x160c0e2857703e2 0xa0c1fb87b10542 0x441c38049066a) (w 0x96429885870b26 0x14640ae80010b0a 0x1c402f81c28023 0x12411984fa8093)) (q (w 0x6940df8109006e 0x1c4092811f03ce 0xd3428c80110732 0x14c40a080c3002a) (w 0x42388401007e 0x7ec1204011805a 0x57400085850022 0x62cb858d002a))))) (q (q (q (q (w 0x69a005c0ab0015 0x127c2c640118f6a 0x62cb80010b16 0x5634780430c89) (w 0x12f41d781f1034d 0xf8c0b384a508fa 0x112413383c10546 0xeec368843b088e)) (q (w 0xde08c80ad04b2 0x1b4401b843d0671 0xc8408e403784b2 0x2a402b403f8066) (w 0x1660ff800080af 0x53a03ac6ed0c11 0x58c0bb87030e5e 0x1a9c3a682cb00a6))) (q (q (w 0xedc0fc82cb0aa6 0x2542b940538426 0x1bba03ec213000e 0x30c16440818696) (w 0x25602285ee811b 0xb241cd80c90001 0x922046c19b011a 0x130a04bc0d301ae)) (q (w 0xfc09240b38eb2 0x1960328000807f 0x2064c16d0001 0x5a400040cb831e) (w 0x17602e800081a7 0x1bf206bc16f0001 0x208cc5ef0336 0x1e4169411d8316)))) (q (q (q (w 0x49e012824280f3 0x186a0a7c645002a 0xafa0aec3ed07ee 0x3d20b1c5b9005a) (w 0x13ac067824b0e4a 0xddc3ae8347058e 0xfdc2a5835306ae 0x3d601585b8819f)) (q (w 0xfc20a9c3db02a5 0x1014117416987ca 0x3fe0a580fe82db 0x1b205cc4050171) (w 0x1044152405f80be 0x1061db804080db 0x20b7c2050001 0x5ac0004173840e))) (q (q (w 0x5de100800082d7 0x2031c0630001 0x16c000406180c2 0x60b8800080b7) (w 0x1d4a0b8c0990aad 0xf602382e7007a 0x242023c09702b5 0x25e035817300c2)) (q (w 0x38c252800302cd 0x94412b848108fa 0x5ec111822505a2 0x84c11a800b046e) (w 0x38e21284308007 0x56e2a4802d0a75 0x32e06581810239 0x424085849b0035))))))) (q (q (q (q (q (q (w 0x197a085c131026a 0x112a013c029004e 0x3a43ac80298976 0x95410a40e9881a) (w 0xda41978366823b 0x5fe02d874282f7 0x17602e80630035 0xe420c0c47f0751)) (q (w 0xdc30041858f5a 0xde015838b0422 0x16da0c5c4650b95 0x11dc17f40f581ea) (w 0xb7c1288576831f 0x38c00883b7069e 0x23c3a58745084a 0x1e2c1d983b506e2))) (q (q (w 0x23e109874f0e72 0x1a3c00183d90d21 0x1d3c14f829b086a 0x6cc03340038426) (w 0x197c01082fc80cf 0x61a056c0ad004e 0x344142829d09ba 0x15dc080800b014a)) (q (w 0x4dc00187890d0e 0xdc301808f015a 0x84c075878b0056 0xe1fb870b0316) (w 0xff436b821d054d 0x71409e81fb0152 0x17dc2f981510e9e 0x3ac3c5870b0006)))) (q (q (q (w 0xdb41fb818b0426 0xa143994003857e 0x10c420582df08d2 0x1d1419880110596) (w 0xed41b883810ca2 0x1e2c39c83b301c2 0x34c115400b8056 0x13a401081a28023)) (q (w 0x103c3ae86f905fa 0xedc15d82cb0eca 0x1e2c30180930c02 0xde1fb802b0e16) (w 0xe8c0dd82850259 0x1da40c18315054e 0x4f40fd80a907fa 0x17dc2f981c5010a))) (q (q (w 0xafc3c583f7006e 0xfdc0c5800301d6 0x1e2c37a81808007 0x64402384a4806f) (w 0x1c2c00580b6808f 0x14f2005c3f7057e 0xac001800b0276 0x1aa429e400b87ee)) (q (w 0xfdc01580030016 0xb9c0a881848017 0xecc1b8878b0be6 0x13941cb408f8276) (w 0xcbc071806d08ae 0x11c40978651034e 0xdc4047844f071a 0x17dc34b813b0766))))) (q (q (q (q (w 0xfdc385800b0a76 0x62c00182bf0f16 0x5b4311400387ee 0x93c04f803e8017) (w 0xb14019827b06ae 0xdcc1ba40338716 0x23e1098391007f 0xff413584130a2d)) (q (w 0x4600881b8813f 0xab40b780590371 0x2961048291028a 0x292056c0cf0c55) (w 0x1e2c02340a5801e 0x11e35386370426 0xbf4010801f0cbd 0x18400d401f804e))) (q (q (w 0xe3422b846e8043 0xe2c0564061870a 0x53401d40ad8c0a 0x14c05680468077) (w 0x7c01d853d0156 0xac301860501ea 0x1e2c001829707ee 0x41407384d0808f)) (q (w 0xbec02681490c96 0x82a026c3ef05ce 0x73c1da81fd01e2 0x13243df82b90626) (w 0x4e402883a30906 0x14ec0d084f700aa 0x21417d8023009a 0x176c2fc829702a2)))) (q (q (q (w 0x17dc2f983ef05ce 0x294001836d008e 0x4c05140038006 0xb9c0a8808505f6) (w 0xa140fb846a8027 0x84c1bd810f0aee 0x11e09d82b701c2 0x1360c683ad0671)) (q (w 0x41a029c4150bf5 0x9410980ed009a 0x10ca026c2f903b6 0x115c38a812d03a2) (w 0xbcc11080a704ba 0xfac109865f03de 0x47412e800480ab 0x1c52002c5770cbe))) (q (q (w 0x103407487590dea 0xc7c19e40a38426 0x1bc04881750396 0x1e2c00f81b4814f) (w 0x1bc0b980908157 0x51c24640918286 0x2b601280b1029e 0x1f6026816100fa)) (q (w 0x11e2027c2e9009d 0x33205bc4b30222 0x128c2d040cd8ede 0x47425681b702ce) (w 0xbc423f865f0aee 0x3a400240cf8886 0x44432280b1041a 0x1624784b304ca)))))) (q (q (q (q (q (w 0x1f60ed807d05f1 0x76a058c14b0e7d 0x82069c2f9029e 0x474030402180b6) (w 0x54055405b8aee 0xed200ac6f50d1e 0x83401440618582 0x2c606180b081d3)) (q (w 0x892076c05d01f9 0x42a07ac223092e 0x3c034806f0526 0x6c01a80a68217) (w 0x48c0bf81090042 0x9fc0ce81430afa 0x86007806f02e6 0x12fa01ac177015d))) (q (q (w 0x6b2053c25504ba 0x3c13640af801e 0xbe007802e821f 0xc2a088c00f0525) (w 0x3c0084123801e 0x40405a805c801f 0x89c05740118206 0x25205ac035021e)) (q (w 0x5d419e8049063a 0x1cf40b9810b0122 0x189c3af82c88093 0x92c3e840918bae) (w 0x18f417f80a10382 0x36c1d681890f7e 0x7040c482fe812b 0x43e06d85770552)))) (q (q (q (w 0x97406d8213067d 0xe8c1c68094825b 0x15dc07882fa826f 0xfb430482e7076a) (w 0x187c2f68137025a 0x186c2e183ed0c12 0x36c03a85470122 0x186c2a385c30c12)) (q (w 0x3ce0e080f280eb 0xecc1d183a50309 0xd3409d861f0bda 0x1a5c30482e702ba) (w 0xbfc02880f2826f 0x4ec3b6818905f6 0x70422640f385ce 0xe943df82ff0496))) (q (q (w 0x3541d9813b0eda 0x4dc3b780f301b2 0x4ec304861f0bda 0xf6c2fe40d582ba) (w 0x151c304861b01aa 0x554192407580ea 0x35600082db0072 0x184c1fc84070195)) (q (w 0x3f40cd80e701aa 0x57422780750186 0x3541e7860881ab 0x1ae206ac61b02ba) (w 0x36603a805d01ca 0x24403a814901a9 0xd0408240918bae 0xe841b680d90206))))) (q (q (q (q (w 0x24414880750292 0x109434440918bae 0x35621b843504d6 0x36630486ed0c35) (w 0x362079c62b0bf9 0x9d414740918122 0x42405e835f023e 0x30c05e80ec81b3)) (q (w 0x1d40a482790736 0x175c31382c901a2 0x17411440bd8122 0x4c4008810906da) (w 0xa4403a81490742 0x17403280d88023 0xe2c2fe80c301fa 0x17603a81490702))) (q (q (w 0x2f402e8011075d 0x4604885d701a2 0x17620d841d00ed 0x1640b7824d015d) (w 0x5341278291055a 0x4603a85d70022 0x11602282dd0231 0x4d409880ff00f1)) (q (w 0x1e605f80b080ef 0x5d401c82d90679 0x5cc04b806b02d6 0x1574046801c8073) (w 0x13a40fd83110a52 0x187c2f68397054e 0x10ac161401d8282 0xc04017800d0106)))) (q (q (q (w 0x1140e4805d0aba 0x18cc09281970012 0xe8c0a0801d049e 0xe84086839b074a) (w 0xb2406186090022 0x724091400980ea 0x30c0048111052a 0x1d40a082c90736)) (q (w 0xb9c13781348013 0x50430d815d03d6 0x108c30483a100ea 0xa5c23883a108da) (w 0x24313811b0022 0x2d2004c0110b86 0x23401080c30216 0x1940a082c90736))) (q (q (w 0x1a401a80ae801b 0xb5c09a819b0072 0x7ac06180650282 0x17a00ec47108da) (w 0x184c0cd80010066 0x17f41b6824500ee 0x189c0a08297003a 0x60088075001a)) (q (w 0x5fc044812b0091 0x4088806f02e6 0x14a4032800d0003 0xa5c1d08009027a) (w 0x2603a80110282 0x760f480710169 0x72017c0090765 0xe6c00680210186)))))))) (q (q (q (q (q (q (q (w 0x3603281410592 0x1940a082970001 0xbc09e8529001a 0x4a2000c0750022) (w 0x1e408f81e7037e 0x1c40a080c30732 0x40f483ab01e6 0x14a4032800d0c4e)) (q (w 0x1d4004802f027a 0x12fa000c011052e 0x18c0cd400984ca 0x1dbc280400d8202) (w 0x7619d81988023 0xfbc0ec81d10869 0x14417d40218002 0x2019c2eb005f))) (q (q (w 0xf4017403983e6 0x28411c820d0156 0x84c00a809b01b6 0xfdc01c85c50c16) (w 0x252017c0010ef2 0xecc3b7877907ee 0x16f400083b5070a 0xbc1fb870b0c06)) (q (w 0xce407440398002 0xfdc109801501b6 0x16f400081210276 0x41fb870b075a) (w 0x5601780390c06 0xe343bc812d021d 0x16f400083af070a 0xfdc3858603002a)))) (q (q (q (w 0xe409d8001005e 0xbe0f9861c802b 0xdc12782990cc1 0x7c3af85cd008e) (w 0xcc3bc85b90c16 0x18201bc00107de 0xfbc17381510f5a 0xdc00083b50ef2)) (q (w 0xfbc3858003069a 0x173201bc001002a 0x3d201cc60b0ebe 0xc6c17d821301e2) (w 0xb417385c50c7e 0x4ec00083ef0072 0xfbc3858003006e 0x8fa01bc001002a))) (q (q (w 0x1f14326844108ae 0xb8c212875d01c6 0xecc1da83850ca2 0xfbc019870b0ede) (w 0xa403d40398002 0x84c0908339097e 0x28c10f823e8053 0xe1402a83dd00b6)) (q (w 0x8400f8029071a 0xe409d85b90426 0xfbc38585df0066 0x3bc04540298002) (w 0xe8c09c8013019a 0xfbc3bc81a105f6 0xdc01482e70002 0x400a83ef0e16))))) (q (q (q (q (w 0x104425184368027 0xeb43df81210672 0x128409f804f019e 0x1e2c109801f000a) (w 0xa60098540802b 0x1b9403684170165 0x13a406a80bb09c2 0xce17d802309d6)) (q (w 0xf7c02181c502f9 0x22c2138721010e 0x48421884370872 0xe34208876f0f5e) (w 0xce04282fb0066 0x44c014815105ce 0xfdc2a1853d02b6 0xc1a680130f16))) (q (q (w 0x12cc01840138002 0xc60b185c48053 0xde2bb81b70cbd 0xa341bf83310c51) (w 0x4cc0af84390876 0xdc34380dd0672 0x41f78213060a 0xe3c17a403784ba)) (q (w 0x22c0994039871a 0xde1738213006e 0x118a01ec1530c09 0x3ac03e4043871a) (w 0x49c11140458026 0x11e00980eb0442 0xfdc00a80050199 0x400980eb0f16)))) (q (q (q (w 0x84c06f8046800b 0x4c0758106802b 0x84c1118221004a 0x141fb801e808f) (w 0x1142e840058002 0x13a40218052808b 0x12541d283a3098a 0x9640698047050a)) (q (w 0x1e2c3a7804d00e6 0x126109801301d6 0x7c01080090039 0x3ac01b878b08e2) (w 0x2c02282e70026 0xe841a68001005a 0x5c41de85008013 0x4740908039004a))) (q (q (w 0x2412a830d05e6 0x84c00980eb0f16 0x2c02282e7060a 0x261a68001005a) (w 0x198c23f80270e99 0x5e412a86810986 0x1b9c22180470692 0xc1401b80090c52)) (q (w 0x3ac3c58049099a 0xb400580450026 0x23a004c34d0002 0x1b5c1898501076e) (w 0x1e2c1d281c505ea 0x86173801301d6 0x176401080a90389 0x2c0048303005e)))))) (q (q (q (q (q (w 0xb41a6801301d6 0xc6c0ef40098002 0x5e40eb81d103b2 0x185c002400b8426) (w 0xbd2002c2970c3a 0x29c0d48265004e 0x8614b82130f16 0x3ac00a80810ae1)) (q (w 0x41f783050026 0x2c01b8021002b 0x3ac1f782e70516 0xd3401680050026) (w 0x8f427940218002 0x1640b780af003e 0x93c0d482ad01ba 0x5414b82130f16))) (q (q (w 0x4c0a4800b060a 0x52005c2e70522 0xc0c01e800b00ce 0xb41a680050042) (w 0xbea002c0090002 0x198c171872900ae 0xedc3a48445088e 0x98424480070132)) (q (w 0x84c3a784c3015a 0xa1417c81db004a 0x4c075878b01a6 0x76c1ee800107de) (w 0x180c1f78605069a 0xed2003c001000a 0x38c19983b3074e 0xb4423484f10816)))) (q (q (q (w 0x1d3c302824f048e 0x2600083ef0426 0x13bc05c803f075d 0x26426283b7088a) (w 0x53c056828504c2 0x18141a6801301d6 0x88c34380250e9e 0x1c30580090426)) (q (w 0x1a1a003c0050c06 0xfbc003825707ba 0x173400080050c06 0x4c002803b000a) (w 0x44c0a88032800b 0x16fc00980eb0f16 0xd3431785bd05ce 0x140188001000a))) (q (q (w 0x142dc40078002 0x60008003000e 0x64a002c1ed061d 0x1e00080c701ae) (w 0xa5c23883eb025d 0xbc00385490c16 0x35c14440098062 0x6400080090bb2)) (q (w 0x400c40098002 0xdbc00081c68017 0x260048627000e 0x4e00080930a79) (w 0x71409e80110151 0x15042a1878b05ce 0x241a683bb07ee 0x4600385470a7a))))) (q (q (q (q (w 0x1c00882890a6d 0x1f1a003c00101ae 0x109c209826b04a6 0x1da41fe809f0542) (w 0x172400e401183f6 0x4144401585ce 0x194419680048033 0xe041c2836f06c2)) (q (w 0x4ec34b83b30ede 0x181403f80190b9a 0x1c06b80eb0f16 0xe5a002c0010012) (w 0x5ec08a84e90476 0x1bfc10d834b03ca 0x1dbc07b84030556 0x1e2c09d877501c2))) (q (q (w 0x7600080db04b6 0x113c238812f0ba1 0xfdc00c80070012 0x2406b834d003a) (w 0x7e0008007000a 0x186a010c0190bad 0xa5c238815d002a 0x1406d8009089e)) (q (w 0x35c010801f000e 0x2ea002c001003e 0xbec04280390046 0x16f40a8811305ce) (w 0x6c412785bf07ee 0x241a683bb018e 0x1e2c29a800101ae 0xd6a003c0050026)))) (q (q (q (w 0x16cc03f86970702 0xdbc00080d70032 0x1e002800701d6 0x1600380050b85) (w 0x1e00d80630195 0xb22004c0050005 0x292002c009000a 0x6aa004c5d70002)) (q (w 0x403f40138002 0x660008164802b 0x1bfa00dc0010411 0x40f0401f8002) (w 0x8e000822c8043 0x272012c0010d7d 0x406040278002 0xce00080c6805f))) (q (q (w 0x3a01bc0010191 0x6c00940018002 0x4e00185fc801f 0x3a00dc0030591) (w 0x2c013400f802a 0x175c01685d8802b 0xb601885c2804f 0x1430980c50c29)) (q (w 0x3600681048063 0x712014c3e90051 0x183c25c82e70022 0x18040188003069a) (w 0xc400e80050c26 0x16ec3008003069a 0x6a008c0050c26 0x118434b4015802a))))))) (q (q (q (q (q (w 0x4ec3a586730766 0x1e2c30283e7076e 0x65400f87748063 0xbbc06d82e709fa) (w 0x1e2c1a68031005a 0xc00a801107ce 0x7c0058626803f 0x1a5c39c82728017)) (q (w 0x4c1db875d0276 0x54008878b0016 0x8a005c01f0c3e 0xacc29480050286) (w 0x2c16483e905ce 0x4400a801f0c4e 0x2a43a587408017 0xd200ac13d0dae))) (q (q (w 0x148403280fd055e 0xcc0a08001002a 0x1e2c01087490026 0x181429e800b076e) (w 0x6304801107ce 0x1d2434b87410765 0xedc3c5813b0e96 0xf9c00086050016)) (q (w 0x198a000c6090022 0x561c28043002e 0x541d887710cb5 0x12c0ac874b0ede) (w 0x71409e83e7076e 0x1e2c1f382e70516 0x5600880010016 0x44c2d080f9031d)))) (q (q (q (w 0x1e2c3a4840d02d2 0xf9c000800b076e 0x5600a85bf0022 0x5e1f3802b0039) (w 0x10417380290199 0x5c2df878b0276 0x4008800b002a 0x66c01b80ca802b)) (q (w 0x3b200bc54701ce 0x760a0802f0cda 0x7407d83f9002d 0x151c0178141001a) (w 0x98a006c015000a 0xedc3b687490312 0xfa417386c302f2 0x1e2c005861f0096))) (q (q (w 0x170c00680db0022 0x3409d8001002a 0x1a005c6030003 0x39c072803707f2) (w 0x1e002801d022e 0x1e00380010a81 0x140c25f84290f89 0x85c2018285016e)) (q (w 0x1c2c0cf82cd02ae 0x41fb80db0276 0x2c001834d0f16 0x63c2d04003800e) (w 0x4ec08982cd0ede 0x2c3c5869501f2 0xb42dd85bf000e 0xe00280030bba))))) (q (q (w 0x600180010c35 0x12bc00c40038012 0x8643b58043059e 0x942e8840d02d2) (w 0x168420b81d30f16 0x174c20683f70862 0x1400085cd0b9e 0x4c00085cd004e)) (q (w 0x60018013001e 0x834d0035 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  intro h20 h28 h36 h44 h48 h56 h58 h59 h64 h78 h79 h92 h100 h112 h120 h122 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2720287 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1214,(R u37 (R u21 Z2716 21) 37),(R Z4125 u107 107)⟩,⟨(R u79 Z344 79),Z1548,Z3326,(R u79 Z344 79)⟩,⟨(R Z614 u92 92),(R u101 Z1889 101),Z3820,(R Z614 u92 92)⟩,⟨(R (R Z988 u91 91) u115 115),Z2329,(R Z4017 u20 20),(R (R Z988 u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2803 u120 120),(R Z4157 u124 124)⟩,⟨Z462,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3471,Z462⟩,⟨(R u78 Z720 78),(R u101 Z1936 101),(R Z3908 u107 107),(R u78 Z720 78)⟩,⟨(R u85 Z1064 85),Z2382,Z4037,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1452 21),(R u57 Z2927 57),(R u1 Z92 1)⟩,⟨(R u78 Z497 78),(R u101 (R u65 Z1692 65) 101),Z3522,(R u78 Z497 78)⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R Z2063 u100 100) u112 112) u120 120),(R Z3933 u115 115),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1106 85),Z2560,(R Z4060 u91 91),(R u85 Z1106 85)⟩⟩,⟨⟨Z179,(R Z1524 u14 14),Z3200,Z179⟩,⟨(R Z533 u15 15),(R u36 Z1770 36),Z3635,(R Z533 u15 15)⟩,⟨Z901,(R Z2169 u122 122),Z3992,Z901⟩,⟨(R u85 Z1156 85),(R (R Z2619 u59 59) u179 179),(R Z4084 u107 107),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1222,(R u101 (R u85 Z2742 85) 101),(R (R Z4130 u107 107) u124 124)⟩,⟨Z400,(R (R Z1577 u15 15) u63 63),Z3357,Z400⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1896 101),Z3854,(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1036 u92 92),(R u48 Z2340 48),(R Z4021 u20 20),(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2832 u63 63),(R u1 Z45 1)⟩,⟨Z474,Z1647,Z3491,Z474⟩,⟨(R u79 Z765 79),(R u101 Z1941 101),(R Z3915 u124 124),(R u79 Z765 79)⟩,⟨(R u85 Z1069 85),(R u127 (R u79 Z2424 79) 127),(R Z4043 u115 115),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1475 85),(R u57 Z3112 57),(R u65 Z116 65)⟩,⟨(R u78 Z502 78),(R u36 Z1724 36),Z3547,(R u78 Z502 78)⟩,⟨(R u79 Z809 79),(R u57 Z2076 57),Z3938,(R u79 Z809 79)⟩,⟨(R u85 Z1112 85),(R (R Z2567 u58 58) u178 178),Z4066,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1530,(R (R Z3209 u122 122) u125 125),(R u78 Z284 78)⟩,⟨(R (R Z562 u91 91) u107 107),(R u36 Z1774 36),Z3663,(R (R Z562 u91 91) u107 107)⟩,⟨Z920,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3998 u107 107),Z920⟩,⟨(R u85 Z1169 85),(R u36 Z2650 36),Z4093,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1232 u120 120),(R u56 Z2767 56),Z4143⟩,⟨Z405,(R u127 (R u79 Z1589 79) 127),Z3417,Z405⟩,⟨(R u78 Z702 78),Z1905,Z3871,(R u78 Z702 78)⟩,⟨(R u21 Z1044 21),(R Z2354 u14 14),(R (R Z4027 u20 20) u115 115),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1340 u92 92) u122 122),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),(R u65 Z67 65)⟩,⟨(R Z481 u14 14),Z1656,Z3500,(R Z481 u14 14)⟩,⟨(R u79 Z773 79),(R u37 Z1972 37),(R Z3922 u20 20),(R u79 Z773 79)⟩,⟨(R u21 Z1077 21),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z4048,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1501,Z3166,(R u36 Z150 36)⟩,⟨Z512,Z1729,Z3604,Z512⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3984,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1131 21),(R (R Z2592 u113 113) u122 122),(R Z4072 u115 115),(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1538 78),(R (R (R Z3316 u112 112) u120 120) u124 124),(R u78 Z288 78)⟩,⟨Z576,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3670,Z576⟩,⟨Z925,(R u37 Z2278 37),Z4005,Z925⟩,⟨(R u56 Z1191 56),(R u56 Z2658 56),Z4100,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),Z2778,(R Z4149 u115 115)⟩,⟨(R u1 Z415 1),Z1608,Z3427,(R u1 Z415 1)⟩,⟨(R u78 Z710 78),(R (R Z1931 u40 40) u166 166),(R Z3900 u20 20),(R u78 Z710 78)⟩,⟨(R u21 Z1057 21),(R u78 Z2373 78),(R Z4032 u20 20),(R u21 Z1057 21)⟩⟩,⟨⟨Z87,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2923 57),Z87⟩,⟨Z489,(R u37 (R u1 Z1666 1) 37),Z3506,Z489⟩,⟨(R u48 Z795 48),(R u101 Z2000 101),Z3927,(R u48 Z795 48)⟩,⟨(R u21 Z1083 21),Z2511,(R (R Z4055 u91 91) u107 107),(R u21 Z1083 21)⟩⟩,⟨⟨Z172,Z1513,(R (R (R Z3179 u58 58) u64 64) u190 190),Z172⟩,⟨Z521,Z1756,Z3611,Z521⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2164 u105 105) u122 122),Z3988,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1142 21),Z2613,Z4077,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1542 78),Z3321,(R u79 Z331 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3756,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z954,(R u37 Z2290 37),(R Z4011 u124 124),Z954⟩,⟨(R u56 Z1198 56),(R (R (R (R Z2694 u100 100) u115 115) u120 120) u124 124),Z4118,(R u56 Z1198 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1216,(R u37 (R u21 Z2719 21) 37),(R (R Z4126 u107 107) u115 115)⟩,⟨(R u79 Z346 79),Z1553,Z3327,(R u79 Z346 79)⟩,⟨(R Z616 u92 92),(R u101 Z1890 101),Z3821,(R Z616 u92 92)⟩,⟨Z1027,(R u48 Z2330 48),(R (R Z4018 u20 20) u91 91),Z1027⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2806,Z4158⟩,⟨Z463,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3475,Z463⟩,⟨(R u78 Z721 78),(R u101 Z1937 101),Z3910,(R u78 Z721 78)⟩,⟨(R u85 Z1065 85),(R u48 Z2383 48),Z4039,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1456 21),(R u57 Z2928 57),(R u1 Z102 1)⟩,⟨(R u78 Z498 78),(R u101 (R u65 Z1698 65) 101),Z3524,(R u78 Z498 78)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u57 Z2067 57),Z3934,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1107 85),(R (R Z2562 u58 58) u178 178),(R (R Z4062 u91 91) u124 124),(R u85 Z1107 85)⟩⟩,⟨⟨Z181,(R Z1525 u14 14),(R (R Z3205 u122 122) u125 125),Z181⟩,⟨(R Z534 u15 15),(R u36 Z1771 36),Z3637,(R Z534 u15 15)⟩,⟨Z903,Z2188,Z3995,Z903⟩,⟨(R u85 Z1158 85),Z2647,Z4088,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,Z2753,(R Z4131 u107 107)⟩,⟨Z401,(R (R Z1579 u15 15) u63 63),Z3372,Z401⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1898 101),Z3866,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1039 u92 92),(R u48 Z2341 48),(R Z4023 u20 20),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u127 Z2852 127),(R u65 Z62 65)⟩,⟨Z475,Z1652,Z3493,Z475⟩,⟨(R u79 Z767 79),Z1957,Z3916,(R u79 Z767 79)⟩,⟨(R u85 Z1073 85),(R u127 (R u79 Z2428 79) 127),Z4044,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),(R u57 Z3124 57),(R u65 Z126 65)⟩,⟨(R u78 Z503 78),(R u36 Z1726 36),Z3598,(R u78 Z503 78)⟩,⟨(R u78 Z814 78),(R u57 Z2080 57),(R Z3981 u20 20),(R u78 Z814 78)⟩,⟨Z1128,(R (R Z2588 u113 113) u122 122),Z4068,Z1128⟩⟩,⟨⟨Z285,(R u78 Z1532 78),(R u127 Z3247 127),Z285⟩,⟨Z565,(R u36 Z1775 36),Z3665,Z565⟩,⟨Z921,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4001,Z921⟩,⟨(R u85 Z1171 85),(R u56 Z2652 56),Z4094,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1239 57),(R u56 Z2768 56),(R Z4145 u124 124)⟩,⟨Z406,(R u127 (R u79 Z1595 79) 127),Z3418,Z406⟩,⟨(R u78 Z704 78),(R u37 Z1910 37),Z3872,(R u78 Z704 78)⟩,⟨(R u21 Z1046 21),Z2361,(R Z4028 u20 20),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1358,(R (R (R u56 Z2881 56) u64 64) u184 184),(R u65 Z68 65)⟩,⟨(R Z484 u14 14),(R Z1657 u92 92),Z3501,(R Z484 u14 14)⟩,⟨(R u79 Z774 79),(R u101 Z1986 101),Z3923,(R u79 Z774 79)⟩,⟨(R u21 Z1078 21),(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),(R Z4050 u91 91),(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z156 36),Z1504,Z3167,(R u36 Z156 36)⟩,⟨Z515,Z1732,Z3606,Z515⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3985 u91 91),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1133 21),(R Z2593 u122 122),Z4073,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1539,Z3317,(R u78 Z290 78)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1822 36),Z3746,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z926,(R u37 Z2281 37),Z4006,Z926⟩,⟨(R u56 Z1192 56),(R u56 (R u36 Z2659 36) 56),(R Z4114 u107 107),(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1251 57),Z2796,(R (R Z4151 u115 115) u124 124)⟩,⟨(R Z429 u137 137),Z1609,Z3428,(R Z429 u137 137)⟩,⟨(R u78 Z715 78),(R u101 Z1932 101),Z3901,(R u78 Z715 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u78 Z2374 78),(R Z4034 u91 91),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z88,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2924 57),Z88⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),Z3517,(R u78 Z491 78)⟩,⟨(R u48 Z796 48),Z2009,Z3929,(R u48 Z796 48)⟩,⟨(R u21 Z1085 21),Z2541,(R Z4057 u91 91),(R u21 Z1085 21)⟩⟩,⟨⟨Z173,Z1515,(R (R (R Z3180 u58 58) u64 64) u190 190),Z173⟩,⟨Z522,Z1758,Z3612,Z522⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2166 u105 105) u122 122),Z3989,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1143 21),(R (R Z2615 u59 59) u179 179),Z4081,(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1543 78),Z3322,(R u79 Z334 79)⟩,⟨Z600,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),Z3773,Z600⟩,⟨Z956,(R u37 Z2291 37),(R Z4012 u124 124),Z956⟩,⟨(R u56 Z1202 56),(R (R (R (R Z2698 u100 100) u115 115) u120 120) u124 124),Z4119,(R u56 Z1202 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1219,(R u37 (R u21 Z2720 21) 37),(R Z4127 u107 107)⟩,⟨(R Z349 u69 69),Z1554,Z3328,(R Z349 u69 69)⟩,⟨(R Z617 u92 92),(R u101 Z1892 101),Z3823,(R Z617 u92 92)⟩,⟨Z1028,(R u48 Z2332 48),(R Z4019 u20 20),Z1028⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u56 Z2812 56),Z4159⟩,⟨Z469,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3488,Z469⟩,⟨(R u78 Z723 78),(R u101 Z1938 101),(R Z3911 u115 115),(R u78 Z723 78)⟩,⟨(R u85 Z1066 85),(R u48 Z2387 48),(R Z4040 u107 107),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1461 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z103 1)⟩,⟨Z500,Z1712,Z3525,Z500⟩,⟨(R u79 (R u78 Z806 78) 79),(R u57 Z2070 57),Z3935,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1110 85),(R (R Z2563 u58 58) u178 178),(R Z4063 u91 91),(R u85 Z1110 85)⟩⟩,⟨⟨Z184,Z1527,(R (R Z3206 u122 122) u125 125),Z184⟩,⟨(R u79 Z539 79),(R u36 Z1772 36),Z3639,(R u79 Z539 79)⟩,⟨(R Z904 u20 20),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3996,(R Z904 u20 20)⟩,⟨(R u85 Z1159 85),(R u56 Z2648 56),(R Z4090 u115 115),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1230 u120 120),(R u56 Z2764 56),(R Z4141 u115 115)⟩,⟨Z403,(R u127 Z1583 127),Z3412,Z403⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1901 101),Z3868,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1040 u92 92),(R u48 Z2343 48),(R (R Z4024 u20 20) u107 107),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2855 u115 115) u120 120),(R u65 Z63 65)⟩,⟨Z479,(R Z1653 u92 92),Z3495,Z479⟩,⟨(R u79 Z771 79),Z1958,Z3920,(R u79 Z771 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u48 Z2439 48),Z4045,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R (R Z1496 u89 89) u125 125),(R Z3129 u63 63),Z141⟩,⟨(R u78 Z504 78),(R u36 Z1727 36),Z3602,(R u78 Z504 78)⟩,⟨(R u78 Z815 78),Z2117,(R Z3982 u20 20),(R u78 Z815 78)⟩,⟨Z1129,(R (R Z2589 u113 113) u122 122),(R Z4069 u107 107),Z1129⟩⟩,⟨⟨Z286,(R u78 Z1536 78),(R u127 (R Z3261 u125 125) 127),Z286⟩,⟨Z566,Z1782,Z3666,Z566⟩,⟨Z923,(R (R (R (R Z2270 u100 100) u107 107) u112 112) u124 124),Z4002,Z923⟩,⟨Z1180,(R u56 (R u36 Z2653 36) 56),(R Z4097 u124 124),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),Z2770,Z4146⟩,⟨(R u1 Z408 1),(R u127 (R u79 Z1599 79) 127),Z3420,(R u1 Z408 1)⟩,⟨(R u78 Z705 78),(R u37 Z1911 37),Z3898,(R u78 Z705 78)⟩,⟨(R u21 Z1049 21),(R u78 Z2362 78),(R Z4029 u20 20),(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),(R u65 Z69 65)⟩,⟨(R u78 Z486 78),(R Z1658 u92 92),Z3503,(R u78 Z486 78)⟩,⟨(R u79 Z775 79),(R u101 Z1987 101),(R Z3924 u91 91),(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),(R Z4052 u91 91),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1507,Z3168,(R u36 Z159 36)⟩,⟨Z516,Z1737,Z3608,Z516⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3986 u91 91),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1140 21),Z2607,Z4074,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z293 78),(R u78 Z1540 78),Z3318,(R u78 Z293 78)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),Z3752,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z927,(R u37 Z2284 37),Z4007,Z927⟩,⟨Z1196,(R u36 Z2661 36),Z4116,Z1196⟩⟩⟩,⟨⟨⟨Z35,Z1288,Z2797,(R Z4152 u115 115)⟩,⟨(R (R Z455 u89 89) u105 105),Z1614,Z3443,(R (R Z455 u89 89) u105 105)⟩,⟨(R u78 Z718 78),(R u101 Z1933 101),(R Z3902 u91 91),(R u78 Z718 78)⟩,⟨(R u85 Z1060 85),(R u78 Z2375 78),Z4035,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1447,(R u57 Z2925 57),(R u1 Z90 1)⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1677 1) 37),Z3519,(R u78 Z492 78)⟩,⟨(R u48 Z797 48),(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3930 u107 107),(R u48 Z797 48)⟩,⟨(R u85 Z1103 85),Z2548,(R (R Z4058 u91 91) u115 115),(R u85 Z1103 85)⟩⟩,⟨⟨Z175,Z1518,(R (R (R Z3181 u58 58) u64 64) u190 190),Z175⟩,⟨Z528,(R Z1760 u100 100),Z3613,Z528⟩,⟨Z883,(R (R Z2167 u105 105) u122 122),Z3990,Z883⟩,⟨(R u21 Z1144 21),(R (R Z2616 u59 59) u179 179),Z4082,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1545 78),Z3323,(R u79 Z335 79)⟩,⟨(R Z612 u92 92),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),Z3816,(R Z612 u92 92)⟩,⟨(R Z957 u20 20),(R u101 Z2311 101),Z4013,(R Z957 u20 20)⟩,⟨(R Z1203 u20 20),Z2700,(R Z4121 u124 124),(R Z1203 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1220,(R u101 (R u85 Z2736 85) 101),(R Z4128 u107 107)⟩,⟨Z370,Z1558,Z3352,Z370⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1894 101),Z3824,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1034,Z2335,(R Z4020 u20 20),Z1034⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u56 Z2813 56),(R Z4165 u124 124)⟩,⟨Z473,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3489,Z473⟩,⟨(R u79 Z761 79),(R u101 Z1939 101),Z3913,(R u79 Z761 79)⟩,⟨(R u85 Z1068 85),(R (R Z2408 u15 15) u63 63),Z4042,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1462 21),(R u57 Z3111 57),(R u1 Z104 1)⟩,⟨Z501,(R u36 Z1723 36),Z3545,Z501⟩,⟨(R u79 Z808 79),(R u57 Z2074 57),(R Z3937 u124 124),(R u79 Z808 79)⟩,⟨(R u85 Z1111 85),(R (R Z2565 u58 58) u178 178),Z4065,(R u85 Z1111 85)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u78 Z1529 78),(R (R Z3207 u122 122) u125 125),(R (R Z268 u5 5) u14 14)⟩,⟨(R u79 Z543 79),(R u36 Z1773 36),Z3661,(R u79 Z543 79)⟩,⟨(R Z906 u20 20),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3997 u107 107),(R Z906 u20 20)⟩,⟨(R u85 Z1167 85),Z2649,Z4092,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1231 u120 120),(R u56 Z2765 56),Z4142⟩,⟨Z404,(R u127 Z1588 127),Z3415,Z404⟩,⟨(R u79 Z656 79),(R u101 (R Z1904 u69 69) 101),Z3870,(R u79 Z656 79)⟩,⟨(R Z1041 u92 92),Z2346,(R Z4026 u20 20),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1339 u89 89) u122 122),(R u56 Z2872 56),(R u65 Z64 65)⟩,⟨(R Z480 u14 14),(R Z1655 u92 92),Z3496,(R Z480 u14 14)⟩,⟨(R u79 Z772 79),(R u37 Z1969 37),Z3921,(R u79 Z772 79)⟩,⟨Z1076,(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),(R Z4047 u124 124),Z1076⟩⟩,⟨⟨(R u36 Z148 36),Z1500,Z3158,(R u36 Z148 36)⟩,⟨Z505,(R u36 Z1728 36),Z3603,Z505⟩,⟨Z830,Z2135,Z3983,Z830⟩,⟨(R u21 Z1130 21),(R (R Z2591 u113 113) u122 122),Z4071,(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1537,(R u127 Z3294 127),(R u78 Z287 78)⟩,⟨Z570,Z1785,Z3668,Z570⟩,⟨Z924,(R (R (R (R Z2274 u100 100) u107 107) u112 112) u124 124),(R Z4004 u115 115),Z924⟩,⟨Z1182,(R u36 Z2655 36),(R Z4098 u124 124),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),Z2771,(R Z4148 u115 115)⟩,⟨(R u1 Z414 1),Z1606,Z3424,(R u1 Z414 1)⟩,⟨(R u78 Z707 78),(R u37 Z1913 37),Z3899,(R u78 Z707 78)⟩,⟨(R u21 Z1053 21),Z2372,(R (R Z4031 u20 20) u124 124),(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),(R u65 Z70 65)⟩,⟨Z488,Z1659,Z3505,Z488⟩,⟨Z777,(R u101 Z1988 101),Z3925,Z777⟩,⟨(R u21 Z1081 21),(R u57 Z2490 57),(R Z4054 u91 91),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z162 u20 20),Z1511,Z3178,(R Z162 u20 20)⟩,⟨Z520,Z1755,Z3610,Z520⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3987,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1141 21),Z2610,(R Z4076 u124 124),(R u21 Z1141 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1541,Z3319,(R Z296 u69 69)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),Z3755,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z936,(R u37 Z2287 37),Z4008,Z936⟩,⟨(R u56 Z1197 56),(R u56 (R u36 Z2664 36) 56),(R Z4117 u115 115),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1305,(R Z2802 u120 120),(R Z4156 u124 124)⟩,⟨Z459,Z1620,Z3449,Z459⟩,⟨(R u78 Z719 78),(R u101 Z1934 101),Z3905,(R u78 Z719 78)⟩,⟨(R u85 Z1061 85),(R Z2376 u112 112),Z4036,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1449 21),(R u57 Z2926 57),(R u1 Z91 1)⟩,⟨(R u78 Z496 78),(R u37 (R u1 Z1678 1) 37),Z3521,(R u78 Z496 78)⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3932,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1104 85),Z2551,(R Z4059 u91 91),(R u85 Z1104 85)⟩⟩,⟨⟨Z178,(R Z1521 u14 14),(R (R (R Z3184 u58 58) u64 64) u190 190),Z178⟩,⟨Z532,(R Z1761 u100 100),Z3632,Z532⟩,⟨Z900,(R (R Z2168 u105 105) u122 122),Z3991,Z900⟩,⟨(R Z1154 u151 151),(R (R Z2618 u59 59) u179 179),(R Z4083 u107 107),(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1546 78),Z3325,(R u79 Z343 79)⟩,⟨Z613,(R u37 (R Z1888 u5 5) 37),Z3817,Z613⟩,⟨(R Z959 u20 20),(R (R Z2325 u105 105) u125 125),Z4014,(R Z959 u20 20)⟩,⟨Z1213,(R u37 (R u21 Z2710 21) 37),Z4122,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
