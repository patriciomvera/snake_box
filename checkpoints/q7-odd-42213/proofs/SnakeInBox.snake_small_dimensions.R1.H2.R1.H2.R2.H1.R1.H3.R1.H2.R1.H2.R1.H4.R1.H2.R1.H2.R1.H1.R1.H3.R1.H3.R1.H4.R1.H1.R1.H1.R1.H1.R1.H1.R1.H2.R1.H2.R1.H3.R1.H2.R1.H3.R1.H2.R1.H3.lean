import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2732746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597603) (lf 57349) (lf 57349)) (lf 8412526040113556504708) (lf 6912860231) (lf 876643)) (node (node (lf 92919001325703) (lf 123159664394326) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 7449862223) (lf 2039929)) (node (lf 47832446984199) (lf 12148170899) (lf 999917328870719638) (lf 3326211)) (node (lf 12819062935) (lf 16845873339) (lf 53332689952801) (lf 3277139))) (node (node (node (lf 873787397950718084) (lf 100066832859176) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 5436399625) (lf 16980484269)) (node (node (lf 13758505101) (lf 136354743648356) (lf 13758505101) (lf 13758505101)) (lf 11611185293) (lf 53331750412305) (lf 16980598971)) (node (lf 12282159239) (lf 103366442524850) (lf 8255168603) (lf 3293463)) (node (lf 53328528744465) (lf 12685107381) (lf 1876069) (lf 3260783))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 26391030841352) (lf 1679555) (lf 16040911023)) (node (lf 1187857) (lf 12819243183) (lf 12470404365078690807826) (lf 1153060609606910140)) (node (lf 119309428007063) (lf 101717107859607) (lf 16980386013) (lf 3244331)) (node (lf 319523) (lf 12819292335) (lf 1062977070777794724) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128105521225897) (lf 14027432133) (lf 1153052362061512880)) (node (lf 5570207763) (lf 11879702697) (lf 52232641470487) (lf 17249050849)) (node (lf 12684845197) (lf 136901614182553) (lf 123710025162959) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 811075) (lf 1071984270166769830) (lf 123155503644696)))) (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (lf 30239321546759) (lf 56630687948871) (lf 1925347)) (node (node (lf 92919001391241) (lf 15772336214) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 16040730831) (lf 136904835801273)) (node (lf 10268893331) (lf 6863008549520194945170) (lf 136904298930391) (lf 3293453)) (node (lf 14966841499) (lf 12550824091) (lf 53332622835744) (lf 3342685))) (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 4698177544) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 136354877866086) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 12396644407632502292496) (lf 2072701)) (node (lf 7896026202252887867526) (lf 1499191) (lf 9224371956933029675162) (lf 3195173)) (node (lf 1319065) (lf 139100905971885) (lf 59930162274341) (lf 3252619))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 92919941079177) (lf 1794255) (lf 17248936169)) (node (lf 97316510998665) (lf 12819226767) (lf 14698602707) (lf 17249034479)) (node (lf 828750302635278472) (lf 828762948696850582) (lf 16980353229) (lf 3178801)) (node (lf 1368227) (lf 4228358177) (lf 60480052543526) (lf 9664552976))) (node (node (node (lf 1677795335) (lf 15301640259) (lf 1677795335) (lf 1677795335)) (lf 8560081976655523119240) (lf 14832738501) (lf 1007667)) (node (lf 29138736029701) (lf 11879686289) (lf 51682885648406) (lf 17249050873)) (node (lf 14832607373) (lf 1116994424628641944) (lf 15101321423) (lf 3342661)) (node (lf 95119098552453) (lf 1859779) (lf 128108608659625) (lf 15771828248)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 118211393151111) (lf 68726792429613)) (node (node (lf 756688309946753156) (lf 126458870415456) (lf 756688309946753156) (lf 756688309946753156)) (lf 4094009381) (lf 13893165199) (lf 136904768684216)) (node (lf 12282175639) (lf 32988906012708) (lf 15101272217) (lf 3178773)) (node (lf 855771900466610318) (lf 4094124085) (lf 9445746397716005191840) (lf 3342687))) (node (node (node (lf 2508919334607006007301) (lf 15771959336) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8486322024707295297670) (lf 630851) (lf 1648378493627121710)) (node (node (lf 9731956871) (lf 16912449643) (lf 9731956871) (lf 9731956871)) (lf 4228259887) (lf 15101206733) (lf 68726792364093)) (node (lf 18143619768329) (lf 34638307581975) (lf 1567305453124927564) (lf 3162407)) (node (lf 15100813465) (lf 1564735) (lf 59380406452260) (lf 3342715))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 101716168335497) (lf 1679437) (lf 17248919729)) (node (lf 7674566190327676371080) (lf 1450033) (lf 14832836805) (lf 16846151871)) (node (lf 972878685320454280) (lf 101717107974297) (lf 1826911) (lf 3227955)) (node (lf 29140078370853) (lf 4161241136) (lf 128108608643271) (lf 10200834072))) (node (node (node (lf 2751537157) (lf 876611) (lf 2751537157) (lf 2751537157)) (lf 385069) (lf 8707854109071898083468) (lf 67076786634802)) (node (lf 1243022085866012676) (lf 3691421747) (lf 122610110881991) (lf 3162371)) (node (lf 120958896783500) (lf 4094124083) (lf 1827035) (lf 3293511)) (node (lf 125905424130181) (lf 6778560517) (lf 16712016101) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 963883583311200390) (lf 16980484325)) (node (node (lf 9731940485) (lf 138553498501216) (lf 9731940485) (lf 9731940485)) (lf 12685025453) (lf 8781650092566125265038) (lf 8389615675)) (node (lf 118209782161559) (lf 103916265447603) (lf 6376104027) (lf 3326229)) (node (lf 999903581619536014) (lf 8389107765) (lf 1859683) (lf 3342701))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 745539) (lf 1958095)) (node (lf 13892706439) (lf 4228243471) (lf 1008921229322190992) (lf 563017030879117372)) (node (lf 17593863946248) (lf 34088551759894) (lf 16980353243) (lf 3309863)) (node (lf 15100813457) (lf 12819325111) (lf 1062977070778040516) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 12214689846) (lf 13355835527) (lf 13355835527)) (lf 128104984289445) (lf 6241755205) (lf 1153052362330144976)) (node (lf 7674638256168252833928) (lf 3288702993) (lf 14765670596) (lf 140753462083774)) (node (lf 1794203) (lf 136901614297241) (lf 1576312102422495310) (lf 3211583)) (node (lf 55528088969221) (lf 1597507) (lf 131407143297191) (lf 100065759117336))) (node (node (node (lf 2751668233) (lf 16643981379) (lf 2751668233) (lf 2751668233)) (lf 876603) (lf 7449747535) (lf 1859795)) (node (lf 30238247673863) (lf 3691405331) (lf 999917878962176198) (lf 3252619)) (node (lf 12819112087) (lf 4501284810151336230938) (lf 1827023) (lf 3260747)) (node (lf 125906229436549) (lf 15369543813) (lf 1117020816129425576) (lf 12215148598))))) (node (node (node (node (node (lf 155653) (lf 14362001443) (lf 155653) (lf 155653)) (lf 1368103) (lf 6912925767) (lf 1007723)) (node (node (lf 84122371432581) (lf 125358687682646) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 4058707078566841466894) (lf 141303956185305)) (node (lf 10256632912558071889926) (lf 12550856883) (lf 15101272279) (lf 3350935)) (node (lf 14966546583) (lf 12819325107) (lf 53332555735073) (lf 3178845))) (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 5436383241) (lf 15906480301)) (node (node (lf 11610988677) (lf 138553766936676) (lf 11610988677) (lf 11610988677)) (lf 15906218149) (lf 6510223437) (lf 2056411)) (node (lf 14429642887) (lf 101167217918116) (lf 14967087323) (lf 3326231)) (node (lf 6509830169) (lf 139100906021045) (lf 59930162520133) (lf 3285391))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 26391030824968) (lf 1794253) (lf 131407143362735)) (node (lf 1771031555610981269512) (lf 12819226791) (lf 1761491) (lf 1153060609606779068)) (node (lf 119307817394313) (lf 105015642742935) (lf 1843421) (lf 3260715)) (node (lf 417827) (lf 1564855) (lf 1892455) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 128105521160329) (lf 14832771277) (lf 1153051262549885104)) (node (lf 12013723795) (lf 11879702673) (lf 47834326425623) (lf 2105593)) (node (lf 14832328845) (lf 833265998702641304) (lf 15101321431) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 1071983720075411622) (lf 125354526933016)))) (node (node (node (node (lf 548883) (lf 15301640227) (lf 548883) (lf 548883)) (lf 56628540153895) (lf 56630687883271) (lf 2056427)) (node (node (lf 756683911430455428) (lf 136353804124246) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703013) (lf 14027448463) (lf 140754200363224)) (node (lf 100615582834835) (lf 1482805) (lf 123709622509721) (lf 3326221)) (node (lf 14966513807) (lf 16845856923) (lf 53332488618016) (lf 3211615))) (node (node (node (lf 2483200005) (lf 125355600674856) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 5369282568) (lf 9298226494919463764140)) (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 8707709976289488437388) (lf 15101206735) (lf 68727732019293)) (node (lf 1253401) (lf 34638307680295) (lf 1810525) (lf 3227941)) (node (lf 1319057) (lf 16980091061) (lf 59380406698052) (lf 3187075))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 128104447402149) (lf 1925327) (lf 16040927409)) (node (lf 114908697043081) (lf 16040583343) (lf 14430134419) (lf 17248936127)) (node (lf 972865490711134344) (lf 855785096552431766) (lf 1810637) (lf 3211569)) (node (lf 1466531) (lf 4228259873) (lf 56631426072614) (lf 15771762704))) (node (node (node (lf 2751537159) (lf 15302418532) (lf 2751537159) (lf 2751537159)) (lf 8560118005452542083208) (lf 15906480325) (lf 811091)) (node (lf 1243006692703223812) (lf 11879653521) (lf 47834259308566) (lf 141304224751841)) (node (lf 103364831690892) (lf 1116994424494424216) (lf 1843423) (lf 3162439)) (node (lf 125905692598437) (lf 1613893) (lf 16712016103) (lf 136349643374616)))) (node (node (node (node (lf 1335429) (lf 876579) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 127007486173319) (lf 68726792233005)) (node (node (lf 1155085) (lf 15033262176) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 16040845519) (lf 1153058409375531192)) (node (lf 14429659287) (lf 32988906012692) (lf 16711884953) (lf 3227925)) (node (lf 999887088542466190) (lf 8389107771) (lf 9445746397716005126304) (lf 3178861))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 745549) (lf 1958119)) (node (node (lf 11745239183) (lf 16913358972) (lf 11745239183) (lf 11745239183)) (lf 7449485359) (lf 123709085556881) (lf 68727664902236)) (node (lf 18143619751945) (lf 34088551858214) (lf 1567320846287716428) (lf 3211559)) (node (lf 15100813457) (lf 4228341815) (lf 130307766132933) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 123157516910646) (lf 11208302727) (lf 11208302727)) (lf 128105521160359) (lf 5436448837) (lf 17248886993)) (node (lf 7674638247921714299016) (lf 3288719401) (lf 120960776290500) (lf 140754267521246)) (node (lf 1269787) (lf 136901614297269) (lf 53332690034775) (lf 3277107)) (node (lf 55528357437477) (lf 4161241120) (lf 131407277777095) (lf 10939990040))) (node (node (node (lf 22541666230281) (lf 1925187) (lf 22541666230281) (lf 22541666230281)) (lf 368675) (lf 1695823) (lf 2056419)) (node (lf 1237015) (lf 3959857203) (lf 119311441649815) (lf 3187075)) (node (lf 120958896832652) (lf 8254890043) (lf 14967038159) (lf 3162443)) (node (lf 99517413499013) (lf 11953940561512599404548) (lf 15638241449) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 1035941177349128326) (lf 15906676941)) (node (node (lf 95117487743109) (lf 126459138850916) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 1712209) (lf 13946297033705294348346)) (node (lf 12282159251) (lf 101716973740197) (lf 6241869907) (lf 3162391)) (node (lf 999903581216882830) (lf 8389107757) (lf 6913040483) (lf 3162479))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 876635) (lf 1958063)) (node (lf 113811198697607) (lf 7449600047) (lf 1728595) (lf 68726725247036)) (node (lf 17593863929864) (lf 105015777091763) (lf 1810651) (lf 3326247)) (node (lf 123705863905425) (lf 12819325111) (lf 1062977070778040484) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 15772074038) (lf 11208417415) (lf 11208417415)) (lf 128105521160357) (lf 7315497029) (lf 1153052362330144944)) (node (lf 1204243) (lf 3288670225) (lf 14765719748) (lf 137454927200446)) (node (lf 14698373275) (lf 101716973658265) (lf 123710025195735) (lf 3277119)) (node (lf 29140078338053) (lf 565315) (lf 1071984270166999238) (lf 10201096216))) (node (node (node (lf 79790579942186610048679940) (lf 16644595832) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994736881380318609442) (lf 5436465167) (lf 1859763)) (node (lf 47830433718279) (lf 92484965266054652776169490) (lf 999917878962176150) (lf 3260675)) (node (lf 14966595735) (lf 12819341499) (lf 1843297) (lf 3293515)) (node (lf 6641602578041397330052) (lf 1026932878448541828) (lf 1925227) (lf 548899))))) (node (node (node (node (node (lf 548869) (lf 14362632278) (lf 548869) (lf 548869)) (lf 30239724216359) (lf 5839052807) (lf 1941739)) (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 1925307) (lf 14027448519) (lf 141303956185273)) (node (lf 10256777027746147745798) (lf 12282388627) (lf 16711885015) (lf 3211529)) (node (lf 12819062927) (lf 12819325083) (lf 53332622934096) (lf 3195229))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 5369282628) (lf 139104127590605)) (node (node (lf 13758472325) (lf 15435915366) (lf 13758472325) (lf 13758472325)) (lf 12684992653) (lf 53331750395921) (lf 2056379)) (node (lf 14429905047) (lf 103366241173668) (lf 16846135515) (lf 3178785)) (node (lf 6509830161) (lf 16980091067) (lf 59930162520101) (lf 3309935))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 1925325) (lf 16040714415)) (node (lf 2951695242168969052172) (lf 11745419407) (lf 1794259) (lf 1139548160517701820)) (node (lf 119309428072601) (lf 855785096552530086) (lf 15101305037) (lf 3309867)) (node (lf 811043) (lf 1564847) (lf 56631493189671) (lf 125353990062096))) (node (node (node (lf 13745036271623) (lf 15033172035) (lf 13745036271623) (lf 13745036271623)) (lf 6789194545579406164104) (lf 15906513101) (lf 1007715)) (node (lf 945853788618670227) (lf 97318390276241) (lf 52232641372183) (lf 17249018081)) (node (lf 14832607387) (lf 1116994424628740264) (lf 15101321431) (lf 3227973)) (node (lf 88255274414894044026257412) (lf 1630403) (lf 15638257893) (lf 126454038577176)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 98531217821735768159698950) (lf 1941613)) (node (node (lf 756688309476966532) (lf 138552827412566) (lf 756688309476966532) (lf 756688309476966532)) (lf 4094042157) (lf 14966972615) (lf 140754200363192)) (node (lf 118207768879251) (lf 33538661834789) (lf 136903762043033) (lf 3211535)) (node (lf 14966841495) (lf 9224227824150620029082) (lf 9445746397716005191888) (lf 3293535))) (node (node (node (lf 4630683653) (lf 126455112319016) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 5369266184) (lf 1957999)) (node (node (lf 1215997189231337478) (lf 16643981419) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1433647) (lf 123709085573265) (lf 68727732019261)) (node (lf 18143619768341) (lf 34638307680279) (lf 68725987057755) (lf 3309861)) (node (lf 1843361) (lf 16980091053) (lf 59380406698020) (lf 3219847))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 101716705222823) (lf 1794243) (lf 17248936113)) (node (lf 114910844559501) (lf 16040452239) (lf 14698569875) (lf 17248805055)) (node (lf 972878685320454294) (lf 855784546461073558) (lf 2072797) (lf 3326257)) (node (lf 1859747) (lf 4094042145) (lf 60480052314150) (lf 136349106503696))) (node (node (node (lf 22541666164741) (lf 15435874371) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 13758931085) (lf 811059)) (node (lf 1243022086067363858) (lf 797232803100295312) (lf 51682885550102) (lf 17249050849)) (node (lf 120957017735308) (lf 1531963) (lf 14967070935) (lf 3211591)) (node (lf 99517145063557) (lf 6778626117) (lf 15638257833) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 127008023044231) (lf 13429720636300764741676)) (node (node (lf 1207006484530069517) (lf 15772418144) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 7315365933) (lf 14966972559) (lf 2056315)) (node (lf 100615582834823) (lf 29140413874196) (lf 1117015867454570648) (lf 3277077)) (node (lf 999903581619568790) (lf 68723570860085) (lf 9445746397715736690848) (lf 3244397))) (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 647235) (lf 16040911055)) (node (node (lf 13892722831) (lf 138555109113976) (lf 13892722831) (lf 13892722831)) (lf 4228243495) (lf 14027432081) (lf 68727664902204)) (node (lf 17593863946260) (lf 34088551858198) (lf 15101305051) (lf 3227943)) (node (lf 10805780625) (lf 4228309039) (lf 128108474179749) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 125356540198966) (lf 13355786375) (lf 13355786375)) (lf 101716705222821) (lf 6241787981) (lf 17248886961)) (node (lf 7674638256168252850316) (lf 3288719377) (lf 14765719762) (lf 140754267521214)) (node (lf 1269907) (lf 101717107875993) (lf 53332690001999) (lf 3309875)) (node (lf 29139809902597) (lf 4161142816) (lf 131407277777063) (lf 92369177608216))) (node (node (node (lf 1677860873) (lf 1597547) (lf 1677860873) (lf 1677860873)) (lf 483373) (lf 5436465223) (lf 2056403)) (node (lf 30238247673875) (lf 3557187603) (lf 118211661586583) (lf 3195139)) (node (lf 12819112091) (lf 4228341811) (lf 14967038159) (lf 3195211)) (node (lf 125906229502117) (lf 15369609413) (lf 136904835899561) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1035945575395639430) (lf 15906676909)) (node (node (lf 112709673787525) (lf 15301697636) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 6510223439) (lf 2072827)) (node (lf 14429642899) (lf 103916265447589) (lf 8255152219) (lf 3211543)) (node (lf 1318945) (lf 68723570810925) (lf 15504023779) (lf 3211631))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 26391030841380) (lf 12175328519692063703106) (lf 16040714415)) (node (lf 13892968591) (lf 4058562945784431820814) (lf 6107619411) (lf 139104127525053)) (node (lf 101715094462601) (lf 105015777091751) (lf 16980353243) (lf 3162411)) (node (lf 1335331) (lf 1564859) (lf 1044961022799544484) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 136351656640566) (lf 13355901063) (lf 13355901063)) (lf 128104447385737) (lf 7315628109) (lf 1071986469257216176)) (node (lf 1543675923) (lf 11215841098488869093392) (lf 1761367) (lf 17249050873)) (node (lf 12550627475) (lf 136901614280873) (lf 15101321435) (lf 3309887)) (node (lf 55528894341157) (lf 581699) (lf 1071984270166999206) (lf 13087473688))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 1433773) (lf 6375989319) (lf 1728691)) (node (lf 47832447000599) (lf 12282405043) (lf 972895731106496662) (lf 3293443)) (node (lf 14966841505) (lf 12685107379) (lf 53332690051153) (lf 3342667)) (node (lf 8412526040113757855906) (lf 1630279) (lf 893035) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 6912794631) (lf 1958123)) (node (node (lf 92919001325701) (lf 14362173526) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430754) (lf 14966989007) (lf 141303956054201)) (node (lf 10256777044238822162438) (lf 12550824083) (lf 14564384921) (lf 3293449)) (node (lf 14966546575) (lf 16845889723) (lf 53332622934048) (lf 3293533))) (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 43985163288584) (lf 139104127590573)) (node (node (lf 13758734477) (lf 15772467302) (lf 13758734477) (lf 13758734477)) (lf 15906349229) (lf 6510223377) (lf 16846119099)) (node (lf 118209782145159) (lf 103366442524836) (lf 14967070875) (lf 3178789)) (node (lf 1297089471455625232) (lf 12685058221) (lf 55531981545509) (lf 3342703))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 101716168335525) (lf 1695939) (lf 17248936173)) (node (lf 2951695242168969035784) (lf 16040452263) (lf 1728659) (lf 1153060608667254972)) (node (lf 119309428007049) (lf 855785096552530070) (lf 16980386013) (lf 3326251)) (node (lf 1351843) (lf 4228358193) (lf 60480052543558) (lf 126453501706256))) (node (node (node (lf 22541666164743) (lf 15033983072) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123428) (lf 14027432077) (lf 1007699)) (node (lf 29138736029715) (lf 11879686313) (lf 51682885648454) (lf 2105569)) (node (lf 14832607393) (lf 1116994424628740248) (lf 15101321423) (lf 3293509)) (node (lf 99517413531813) (lf 1728707) (lf 136904835916005) (lf 10201423896)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 756688309946753158) (lf 125359358771296) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315267629) (lf 16040714439) (lf 140754200232120)) (node (lf 10268893319) (lf 33538661720085) (lf 16711950553) (lf 3293455)) (node (lf 14966841487) (lf 1548349) (lf 8302034753247350751392) (lf 3318163))) (node (node (node (lf 4630814725) (lf 11275165736) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 647245) (lf 1648378493627318318)) (node (node (lf 1216014783430647814) (lf 16644923512) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719399) (lf 14027448465) (lf 68727731888189)) (node (lf 13745439023113) (lf 30239992635415) (lf 68725987057741) (lf 3326245)) (node (lf 10805780625) (lf 1135011022429913260) (lf 55531914428452) (lf 3277179))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 128104984289447) (lf 1053962173398220994) (lf 17248919785)) (node (lf 6493974569610265067656) (lf 8781505959783715618958) (lf 14832836819) (lf 16846282975)) (node (lf 972878684850667656) (lf 101717107974313) (lf 16980353229) (lf 3195187)) (node (lf 1351717) (lf 34088887386144) (lf 495452590436827174) (lf 138548129792016))) (node (node (node (lf 1677795333) (lf 15436636262) (lf 1677795333) (lf 1677795333)) (lf 8560118009301034107016) (lf 15906611405) (lf 679987)) (node (lf 10182836929063844724740) (lf 1466419) (lf 119311441748119) (lf 17249018081)) (node (lf 120958896832666) (lf 4228358203) (lf 14967070935) (lf 3227975)) (node (lf 125906229469349) (lf 5167947781) (lf 136904835915945) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 1035945575865442498) (lf 13429788191944845393964)) (node (node (lf 1207006484530044932) (lf 136354475212896) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879686309) (lf 16040714383) (lf 8389615707)) (node (lf 118207768879239) (lf 32988905898004) (lf 1794139) (lf 3293461)) (node (lf 999903581619568782) (lf 4094074925) (lf 9445746396616225063072) (lf 3309933))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 745551) (lf 16040911023)) (node (lf 11745222791) (lf 7449468967) (lf 15101206673) (lf 68727664771132)) (node (lf 13745371906056) (lf 30239925518358) (lf 15101305051) (lf 3260711)) (node (lf 15100813465) (lf 1432179320012849198) (lf 130307497435301) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 97318121808009) (lf 7315529805) (lf 15638077617)) (node (lf 7674638256168252850312) (lf 3288703017) (lf 14497235140) (lf 140754267390142)) (node (lf 1532059) (lf 136901614297257) (lf 1576312652513886286) (lf 3277117)) (node (lf 55528894308389) (lf 4026925088) (lf 128108608413863) (lf 98966247473176))) (node (node (node (lf 2751602697) (lf 1925315) (lf 2751602697) (lf 2751602697)) (lf 483375) (lf 6376005711) (lf 2056371)) (node (lf 47830433718291) (lf 3959873587) (lf 122609976533143) (lf 3227907)) (node (lf 14966595739) (lf 8254906427) (lf 1827031) (lf 3244363)) (node (lf 125905692565637) (lf 13758931077) (lf 16712016041) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 5436399685) (lf 16980484301)) (node (node (lf 11611021453) (lf 15772450916) (lf 11611021453) (lf 11611021453)) (lf 12684992677) (lf 5436465169) (lf 16980599003)) (node (lf 118209782145171) (lf 846777897163571364) (lf 6376087635) (lf 3277079)) (node (lf 2214797329) (lf 11658900734477227950124) (lf 8634112179769926238370) (lf 3244399))) (node (node (node (lf 882795696314450053) (lf 123157382692916) (lf 882795696314450053) (lf 882795696314450053)) (lf 22542538801160) (lf 1695949) (lf 16040911055)) (node (lf 927837190414786694) (lf 11879702695) (lf 5839151123) (lf 1153060609606910172)) (node (lf 119307280507017) (lf 105015777091735) (lf 15101305037) (lf 3195179)) (node (lf 303139) (lf 12819292335) (lf 1062975421309026468) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 101716705222793) (lf 7315496973) (lf 1153052362329948336)) (node (lf 3422724115) (lf 97318524493969) (lf 52232641470535) (lf 2105597)) (node (lf 14832378011) (lf 136901614280857) (lf 15101321435) (lf 3326271)) (node (lf 55528894275589) (lf 680003) (lf 1044962122311188646) (lf 117657945423896))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 7449731143) (lf 137454121795762)) (node (lf 47832446984211) (lf 12550840499) (lf 999917878962077846) (lf 3318163)) (node (lf 10403111055) (lf 12685107355) (lf 53332690051105) (lf 3178833)) (node (lf 8412490009117514285188) (lf 5839118407) (lf 909419) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a34dc6030d35 0x155427348b78806 0x153436248b98812 0x7cc1d383269177) (w 0x22fe17e8346917b 0x2a2460c1ed064d 0x15cc27c40a988da 0x231620184289187)) (q (w 0x231e2e5866d066d 0x2fa464c40309d9 0x19ec2ee48cb859a 0x233e33a86d2919b) (w 0x4e2468c4c509a9 0x19a419a48d380ea 0x15a42af844e91ab 0x236633784e891af))) (q (q (w 0xcd246dc67509a9 0x1a7435f48dd85e2 0x238608984fa91bf 0x82471c15502d5) (w 0x1cda472c109021e 0x166c2e347378f46 0x23a63d6877491cf 0x20ca475c69d0d85)) (q (w 0x52a476c35b06be 0xf1414348ef8362 0x23ce36e868a91e3 0xd2a47ac7ad0e7d) (w 0xf0c1a348f78786 0x23ee2b284fa91f3 0x23b440f83611091 0x23f634e86c091db)))) (q (q (q (w 0x79c0f7889f050d 0x1b8447548ff838e 0x240e38e81029203 0x412482c1a90321) (w 0x6a40a441058e3a 0x241e0d481928e3b 0xeda484c2f10629 0x1864363490b85e6)) (q (w 0x1bfe37f8720921b 0x1dea390c2030665 0x9ec21e87450f1e 0x181c31d8286921f) (w 0x244e18083209223 0x1d1e13d87030e8d 0x16ba48ac4c309a9 0xeac36149178cda))) (q (q (w 0x23862bb88e09233 0x135248dc1a90295 0xbf4190491d8a9a 0x207c1aa8836923f) (w 0xd6c1a888209243 0x1c0c39149219242 0x206443d80208e47 0x153434e891890f7)) (q (w 0x248e1dd82869233 0x1a32492c67d09b1 0xd7434649278dba 0x24ae2b284fe9253) (w 0x9ea496c67d0691 0x150448047458e8a 0x6c42b58594925f 0x24ce23586589263))))) (q (q (q (q (w 0x44c402886311c9 0x72c1a487f891cb 0xbc418949358392 0x24e60ce83d6926f) (w 0x13ea49dc3f909ad 0xd4c3ec493d8986 0xd7c41b493f8fae 0x1ada49fc93f06b2)) (q (w 0x75c18849418d2a 0x1c443d5873c9287 0xf5a4a2c0eb04f6 0x1a9c33f4947834a) (w 0x252e33486b69293 0x1e724a6c3b10665 0x8f24a7c43d11d2 0xfac2124951839e))) (q (q (w 0x255629584d292a7 0x175c4abc6e30d15 0xbb40d5819892b3 0x256e3308659053a) (w 0xcca4aec1a50b11 0xd743eb895f85e2 0xcf416187d9045a 0x80c0e486d90762)) (q (w 0x258e34e86d292c3 0x1eca4b0c68712c1 0x1ea437b496580ee 0xa1a4b3c00d0e82) (w 0x75c11e49698752 0x25b629584d892d7 0x8fa1d1c3a312d1 0x19dc36d4969805e)))) (q (q (q (w 0x25c61cc86b492df 0xc424b9c203066d 0x19942d6497585e2 0x25e617e832292ef) (w 0x25844bdc6e30d19 0x25642828419091a 0x17642eb805f07ca 0x56429e852892b3)) (q (w 0x25f61c7832092c3 0x25fe1d283ad050d 0x75c2d7498182e6 0x1c0638187009307) (w 0xa1a381c30101c9 0xc8c19083b9053e 0x19fa1dcc2fd117e 0xa1a4c2c6a70606))) (q (q (w 0x188c22749878606 0xf94330865b090a 0x262e07e83389313 0xa76330829d0cb1) (w 0x263636c84f10d15 0xf4a4c7c5050d15 0x68c41e89918732 0xb0c19e822d06ba)) (q (w 0x106424686d90762 0x7241f2898f0d1a 0x262c41b499380be 0x8b41ae81a31322) (w 0x1b641d882c3067a 0x7241f28419091a 0x264c26e805f0406 0x262e2eb85d90d1a)))))) (q (q (q (q (q (w 0x264e32c829d0c55 0x25624cac1a31321 0x1a94143498b9316 0x26661cc83d6932f) (w 0xcda4cdc0790855 0x6ac3de499d85e2 0x26860798138933f 0x1bde37c86f70019)) (q (w 0x196c33084650c55 0x268e0ab81948df3 0x10a24d2c38f0d6d 0x1d1c3d349a780f2) (w 0x26ae306865c9353 0xd1a4d6c2d107a9 0x26be0e48227130e 0x19fa4d8c2fd063d))) (q (q (w 0xa1c4d78303070e 0xa1a4d9c2270392 0x259c13d49b5843a 0x26de0fa89b092cf) (w 0x162a4dcc35312f1 0xfac2de49bb894e 0xc1c33f49bd839e 0x9ea4e0c6a5137f)) (q (w 0x19b419947418e82 0x271633285aa9387 0xa1a3bbc7770879 0x14a24e3c3a70742) (w 0x1a8c2b889c982b2 0x27360d580d89397 0xc824e7c0350119 0x27c15549d1853e)))) (q (q (q (w 0x27560d1858893a7 0xc924ebc09902e5 0x1d43db49d985de 0xd4c45f49db80f2) (w 0x277e31385ba93bb 0x1bc637986f10019 0x13aa379c9c70641 0x3cc27649e181fa)) (q (w 0x265e305899693c7 0x4e24f2c5710db5 0x1a7436a49e781f2 0x27ae1f2841893d3) (w 0x3a409d49ed931e 0x1064246896293df 0x176402f850507ca 0x13524f8c5d70d16))) (q (q (w 0x6ac0b949f38a56 0x27de07e833693eb 0xcda4f8c6dd13e1 0x3f427589f98cde) (w 0x27f61fc85bc93f7 0x19724ffc66f09d5 0x1e409c4a018b6e 0x28161e186da9407)) (q (w 0x1e2a503c1d7047d 0x27aa47ac27b11ea 0x5540b74a0980be 0x28361d883d29417) (w 0xc4a507c09f01a9 0x3cc19b4a119296 0x278e1fe89e29427 0xd1a50ac52b0b15))))) (q (q (q (q (w 0xba406a4a1785de 0x286e25385889433 0x4ea4aec4a712b9 0x3cc0cc4a1d80f2) (w 0x288603c8a06943f 0x288e26383050cfd 0x1b6a512c15501c9 0x265c1438a27877a)) (q (w 0x80c4fd885e9453 0xd044ad4a2b911a 0x28ac1ab8227067a 0x103c371898b0d1a) (w 0xff424684850922 0x27c44ac85d90bae 0x256437189ec92b3 0x3424acc05f0bae))) (q (q (w 0x144c348495b8106 0x1ba4330498b86c2 0x27c6289868a93db 0x5ba515c6dd12c5) (w 0x1b8c4f84a2d82b2 0x25664ac85d7145f 0xb0c518c1a90331 0xe2c1c4867e9467)) (q (w 0xe2e16d83d68713 0x1e2a51ac0f309d5 0x23a62ac843d11d2 0xeba4adc09912b5) (w 0x5b414c8a3786fe 0x8b41dd86da9473 0xeee0e482810d4a 0x2fa513c6a5144d)))) (q (q (q (w 0x25bc47c4a3b858a 0x106251ec1110786 0xd7c3484419891a 0x263420c86d8947f) (w 0x8b24c6c3e50833 0xb0c346835906c2 0x263602f81c9131a 0x1f8442989fb1101)) (q (w 0x80c34583fd0a1e 0x175c4c785d712b2 0x290419e84189483 0x17642eb805f07ca) (w 0x17644c685d70d1a 0xd4c34644198bae 0x2906287868a931b 0x136a521c0790481))) (q (q (w 0x144c51f4a4587d6 0x10663718418948f 0x196a524c4c309ad 0x1a42232c66108ca) (w 0x67406c4a4b8a0a 0x13ac33585c6949b 0x294605e8196949f 0x5ca529c0b301ad)) (q (w 0x19041434a55813e 0x29662818a4894af 0x175632f85d50cc5 0x16fa52dc56b0dad) (w 0x166c2e44a5d87d6 0x17402f834894bf 0x298e150817294c3 0x1772532c66b0b95))))))) (q (q (q (q (q (q (w 0xb0c1174a678b3a 0x29ae10585cc94d3 0xd241a38a6114d1 0xc8a534c11909fa) (w 0x1732536c151006a 0x18343604a6f8c5a 0x20ec42388d694e3 0x29ce2b2859491af)) (q (w 0x29a653481191269 0x29d625585610b29 0x178a53bc5370b21 0x175c1a44a7987fa) (w 0x135a53dc11909fa 0xdc26d4a7d806e 0x2a0605982ce94ff 0x13aa541c2270689))) (q (q (w 0xff42e54a8594ca 0xe360ab838c950f 0x24f2544c5410d8d 0xd41934a8b8a06) (w 0x2a3e30c86c0951b 0x662548c0550bbd 0x19cc36a4a93816e 0x2a5e33d8322952b)) (q (w 0x177a380c7010019 0x10b254cc59d0bca 0x100c2e64a9b80ee 0x2a7e0598198953b) (w 0x248a550c0b101ad 0x7e419149238782 0x1b5416383449547 0xd22552c69d0782)))) (q (q (q (w 0x2a9e17e88bf0586 0x1b6a4e8c9d10645 0x248c45f4aa98c5a 0x2ab601c81729557) (w 0x100c557c59b0b95 0xee655383b89563 0xe8a553c0b50931 0xd12559c2fd154a)) (q (w 0x72c1914ab580b6 0x150426a4ab7838e 0x2aee2ce85da9573 0x1b6436b863b132d) (w 0x2afe1d886d6957b 0x2b063348695066a 0x2b0e17e811111f1 0x18cc51388f11579))) (q (q (w 0xa1c1de86d6958b 0xa840ff4ac7932e 0x125c4654ac98072 0x2a601d80a89197) (w 0x2b2251dc0571475 0x72c1844ac9838e 0x105e1f284168613 0x167a20dc3e50835)) (q (w 0xf8c1fd459f87d2 0x8b60e4822c87f7 0x8ba118c1c90461 0xf9420e422f8392) (w 0x18ae302862a883b 0x7ea0ffc1c703fd 0x71c10041fb838e 0x7f60e381fc8403))))) (q (q (q (q (w 0x2922561c3511585 0x17f430b4acb8a0e 0x18562fe86148c2f 0x85a109c1c10425) (w 0x70410a42178382 0xbee0e182fa842b 0xfca260c3df0981 0xf7420643f387b6)) (q (w 0x7860df81e0881b 0x18ba318c5ff0c61 0x6fc0f1462f8bfe 0x7960df81e483c7) (w 0x256a566c353123d 0x9fc4c4495b836a 0x29a61948a689313 0x32485c2f11215))) (q (q (w 0x1bd400646fd8dfa 0x3637d800c8deb 0x9ea37dc73d04f5 0x1d0c13d473d8e7e) (w 0x1cfe3a882fa84f7 0xbea3a1c75305f5 0x1d5417d474f8e9e 0x1d463b9843c85f7)) (q (w 0x10f23a9c7750879 0x1dec21e47558ef2 0x10f63be843c8ee7 0x1a6a260c7810981) (w 0x1ec434d47758f5e 0x1c6e3d5871a8d37 0x1daa398c7ab0e61 0x1eac3cd476b8f56)))) (q (q (q (w 0x1bee3d586fa8ef3 0x1ca23a8c7ab0ea1 0x1eb43c247298f5a 0x1bd63d686f48ef7) (w 0x1d3a39ec7ad0e79 0x1eb43a9474f8f5a 0x1c4e3d487128ea7 0x1cd2395c7a90e55)) (q (w 0x1ea43b247358f52 0x1dbe3d4876e8ecb 0x1e8239fc7a90e7d 0x1e8c006477d8f46) (w 0x9ee3d1827a801b 0x1c1a3aac7a30ea9 0x1e3c38447078f1e 0x1c3e3c7870e8e13))) (q (q (w 0x1d9a38bc78f0e2d 0x1e3c3b847678f1e 0x1e063c787868ee3 0x1bf23c2c78f0f19) (w 0x1e3c3b946fd8f1e 0x1d7e3b0875e8ee7 0x1cea397c7610e5d 0x1d8438c473b8ec2)) (q (w 0x1c2e3b0870a8e33 0x823a6c7610e99 0x111c010476190ee 0xf9e1f38020888f) (w 0x821f1c3e30041 0x21d401047878ffa 0xf661ec80208f1b 0x821f2c3e50041)))))) (q (q (q (q (q (w 0x110401043e987d2 0x113622680208883 0x823c7c8250041 0x21fc010479b90d6) (w 0x1e8e43180208f43 0x823d4c84f0041 0x1f7401047ab90de 0x1ebe43380208f5b)) (q (w 0x823d8c83b0041 0x7c22740218f7e 0x1efe400844e803f 0x113a00ac015089d) (w 0x205c3df401b8036 0x1d8640b8760889f 0x1e1a2cfc1cd0b3d 0x20543c64787837a))) (q (q (w 0xf663ff83d88f1b 0x1e3a1f4c1cd07d1 0x20343cd478f8fe2 0x1e8640e87a08f37) (w 0x1ea23d1c8050f45 0x20443d547a98ff2 0x1eb63e987ac8f57 0x1ec23d7c8090f5d)) (q (w 0x1ed401047b18fea 0x1efe4d7834a8043 0xf9a3eec66d0629 0x233c31c801b002a) (w 0x18342df47fd898e 0x135c29586790d76 0x75c2d8480189b6 0x75c48b8310904b)))) (q (q (q (w 0xbd417989669077 0xc5c18981d5109f 0x274401a81fe90c7 0x7c43d48678646) (w 0x21ae45780150036 0x21be08a810b07c5 0x21d608a810b10f5 0x196243bc2210bbd)) (q (w 0x1b0a43fc61b0962 0xc0419148af854e 0x248c1a349af83de 0xa3c22d890e959f) (w 0x2b462d685af0bfa 0x1bda569c4031085 0x13a427684bf080a 0x2b5e0f6832295ab))) (q (q (w 0x12ac2c64ad985fa 0x131c1f14adb8ace 0x2b7e26d84d515bb 0x1772570c3eb0b55) (w 0x2b963198ae38442 0x1362573c54d0d85 0x3cc27e4ae987d6 0xb0416480ce95d7)) (q (w 0x2bbe564817295db 0x16b4578c6650d65 0x2bd6282868e95e7 0x2bde103820d12cd) (w 0x8f257cc69d0dad 0xbfc1904afb8406 0x2bfe07a86f695fb 0xe32580c20b14bd))))) (q (q (q (q (w 0x1544369438d85fe 0x76417b89669607 0x8f2582c23f0666 0x2582583c1c1037e) (w 0x258634f856f0992 0x132c584c11d01c9 0x2c360aa83011617 0x1c7a587c0990f36)) (q (w 0x2c4e0838b11801a 0x3d458ac2f90669 0x2c662bb8af8962f 0x21aa58dc5a70ce1) (w 0x19bc19a4b1d8ada 0x2c860e78324963f 0x1d5a591c6a10d85 0x14ca1cfc39f04f6))) (q (q (w 0x14643abc7510f06 0x2c9e01e83fa964b 0x166c594c20b0b95 0x2cb629c886a9657) (w 0x36258ec5751639 0x82419b4b2f8132 0x2cce04f80ce9663 0x6fc0e285ad1015)) (q (w 0x2bfe07c8afe966b 0x4e24d8c1cf1361 0x1ad44584aeb95d6 0xaaa59bc5fd0c06) (w 0x540b981f308de 0x55c3cd8b0f050e 0x2c405a80b302b2 0x227c4068199032a)))) (q (q (q (w 0xec1fd446f961a 0x2c3e0b984d908da 0x180c3594b398986 0x1adc34b88e89677) (w 0x2cfe17b8670967b 0x2c3a5a0c6990d6d 0x5cc56483250cfa 0x474091887a9687)) (q (w 0xc9417e8368968b 0x12411f4b47864e 0x2be25a4c0670272 0x2d3636f8b4b8786) (w 0x17f43a887930c2d 0x2d461fe842a969f 0x1d225a9c1cf047d 0x1d443bf4b558df6))) (q (q (w 0x2d5e14786168eff 0x2d66378871101e1 0x258a540c3bf1501 0xb409d4b5b8dbe) (w 0xf741ed89a696bb 0x2d860e789d896bf 0x16b25b1c3f116b1 0x16a44d34b658c02)) (q (w 0x1c6c0838b490096 0x37414786170f26 0x1c6e03c81390276 0x21625b3c6df15f1) (w 0x2d362a888e9169a 0x16c408383f11621 0x4ec06e8b5f1692 0x1d02588c0790272)))))))) (q (q (q (q (q (q (q (w 0x2da61ba873f8e7e 0x2c4c0258b1b134d 0x2d1c1c783d316d2 0x148458881cf03b2) (w 0xb5c5a6843b0a3e 0x37438d8b3505a6 0x128c5af813b0272 0x8cc185812b00f2)) (q (w 0x70c3384b1b88ee 0x269c1f885a30de2 0xb4c3188b01081a 0x147c290876b0ef2) (w 0xa3c30b8b4f0f26 0x4ec06e8b5f08ee 0x168e03c813901f2 0x1e2c2d583f10de9))) (q (q (w 0x2d3647485590c02 0x2d3e06e8b630b61 0x2c1437e83b30e89 0x10ec5a7823503b2) (w 0x2cd416982d7169a 0x4e406e80f90b46 0x1e42518b5f0276 0x161c23b830b1636)) (q (w 0x1e8221dc1a30b16 0x19c22d1c127023e 0x2d1c1c783d316d2 0x148458881cf0b4e) (w 0xff44d388e90a3e 0x1c6c06e80f30a02 0x1e4251813b0272 0x11dc119830b0256)))) (q (q (q (w 0x130c43e881b1162 0x169e2a882d705a6 0x14041fe8b63134d 0x4e406e80f301f2) (w 0x130c2d380790276 0x154421d881b10fa 0xc2c0d1858b0b0e 0x169e3a6843c8877)) (q (w 0x1c6e15882af0671 0x2cea582c1d9047d 0x6fc11f4b118bfa 0xa3435d4b1b8382) (w 0x2d025a6c6111677 0x2c042064b4f8726 0x41f88107134e 0x4ec09c80dd01e2))) (q (q (w 0x27143594b6380f2 0x2d8a5b5c60f08a6 0x1bfc3b887a70c62 0x2c443a287470e2e) (w 0x1dc65a7858b08ee 0x1dc45b1c0791635 0x68c5a6830b05a6 0x2dbe2d2867096db)) (q (w 0x10ea5b8c51f11d1 0x73c5a3443b96da 0x2dce0d1858696db 0x12c2e5443b8876) (w 0xacc1578a5e96eb 0x2de62cd85ac96ef 0x2dee23e84810b8d 0x2d725becb591439))))) (q (q (q (q (w 0x1245ba4b5d80da 0x2dfe319866096eb 0x8fa5c0c59b0b55 0x11742d84b8380f2) (w 0x11742d54b8588b2 0x2e2631986d8970f 0x1b6a5c5c59b16e9 0x130c26c4b8d8aee)) (q (w 0x269c5c8c3eb171f 0x14ac5898b938096 0x4e409d81d901ba 0x2e5621d81a30476) (w 0x1ccc5ab8b79042d 0x37438086f50f32 0x2d2403c823f0276 0x68c1698a03170a))) (q (q (w 0x1e4c3988216972f 0x16c42d78b570b36 0x2e5c0368b5d047e 0x10ec5ca8b49170a) (w 0x2c62398c2d30346 0xecc3a088b10dbe 0xc9c1c783d30762 0x4e407a80f90dee)) (q (w 0xb4c0e7823b03b2 0x10344d34b9585ae 0x1dac3c08533086e 0x82c5ab87930f2e) (w 0x1b45ae823f0b62 0x2e1450180f516fa 0xca41b48b951692 0x8cc185812b0e62)))) (q (q (q (w 0x1afa21bc1a30876 0x1cc636f869d0c1a 0x16aa3b5c81b166a 0xf6c1f0887d0e62) (w 0x10ec295876b086e 0x1ce437f8106886f 0x1cc62d7859b042e 0x1ad23b5c5fd16c9)) (q (w 0x16ba3c0c611051a 0x2cd60df81c51722 0x2dba5abc5a90859 0x271435a46ab8d56) (w 0x2d9624e842a938b 0x4ec06e8b9316b1 0x8ec0ec81a30272 0x14ac5af8b350616))) (q (q (w 0x2e1606e8b5896df 0x8fa5c9c03d07c5 0xc0368b5d0e62 0x1cc45c28a1c8e63) (w 0x14ac59a8b5f0616 0x68c50181a31692 0x2df607a8b7c8e63 0x16c419886b107a5)) (q (w 0x2df40368b5d047e 0xb4c5a487311406 0x2d7c59a830b0346 0x10ec21b8b6f0a56) (w 0x10ee253842c886f 0x1cc630889770f01 0x103411f820b020d 0x2e1438f876f0056)))))) (q (q (q (q (q (w 0x1d543bb804b01ba 0x160c24e81390276 0xfac03c842d0852 0xc2c297852d171e) (w 0x10dc434880b113a 0x6ac58741078a56 0x1f1426183ab0edf 0x279a3c0c52b05b6)) (q (w 0x1e044514b6f80ce 0xfca083c437020e 0x1e4251842916ba 0x1e06261850107fa) (w 0x1c025bec0f31405 0x2d7406e81e51692 0x10a439781390276 0x1e041fe876900f2))) (q (q (w 0x202c1858b7d0a02 0x8fa3c0c4c310d2 0x2d761058b498056 0x154416b81a30f01) (w 0x1e060d185870b16 0x5400f801b0f35 0x10dc083878096fb 0x10de30a86b2820f)) (q (w 0x1b6a3c0c28f1675 0x2db411e4b3b8c66 0x2db41214b95856a 0x2bbe5778b4696db) (w 0x2db25c9c1c71725 0x1b6a5b6c2330256 0x18042d54b978d2a 0x18e44b14b998bfa)))) (q (q (q (w 0x2e7631985e29737 0xea45cfc62111f9 0x2e8e234803e9743 0xba41718afd050d) (w 0x64c0b180d4974b 0x2c400d8575095e 0x12bc06a4ba78246 0x1b7c4754ba9816a)) (q (w 0xe3c03c8b6c9757 0x41e08381a307ae 0x2db63b987970c29 0x2eb636d83430a01) (w 0x1db41018b050de9 0x170c319840d0bc6 0x7645c2440d87fa 0x1034442859b0b5e))) (q (q (w 0x10a4216804b08ea 0x136c26a83eb0cf2 0x37443088030616 0x145403c81390276) (w 0x41c441857b0256 0x1db657084d8881b 0x1dc2570c6330bb9 0x2ebe2c382d305ae)) (q (w 0xe3c1cd8b950ee1 0x1dc65d783d707aa 0x2e5616982d70e89 0x2ebe31b82270bb9) (w 0x8cc185812b0ee1 0x22123b8c5871006 0x18b431988511602 0x222457c89631246))))) (q (q (q (q (w 0x1b7c5d086df100a 0x161c2a88771111a 0x41c441840d0a56 0x103636f8ba0820f) (w 0x1e8a3b8c54d1119 0x222400f80150036 0x41a5d9c5791763 0x37407841078346)) (q (w 0x1d6e3ad83b6976b 0x10b25dbc4a30b15 0x273c06c4bb980f2 0x2d1c2a58ba71592) (w 0xf52577c1ab15de 0x2e945774ba7876a 0xe4c1d983d2974b 0x2ef633986da9777))) (q (q (w 0x1b7c5d089230dad 0x130c2804bbf8d3a 0x2cb62a78b2c9783 0x16ba5e1c3f10851) (w 0x82c11f4bc58b36 0x2c0423f85ca978f 0xfea23fc20b0b36 0x2f2626a84d708d2)) (q (w 0x6ac0684bcb8022 0x1b025e6c0b5095e 0x11dc2c34bcf8d42 0x258c1658ac697a3) (w 0x1b025d0cba115f2 0x2f4e14383a30c42 0x2f5626b83eb0851 0x130c28289a109f5)))) (q (q (q (w 0x161a5ebc10700f2 0x2f6e2698bd98a56 0x2c9a5eec01507f5 0x2c9e26a832508d2) (w 0x135426b846917b9 0x1b4c33985dc97bf 0x2f862f586e30c66 0x2f8e36986730bb5)) (q (w 0x17ac5f0863312b2 0x18b452f4be18dc6 0xf1455e4be58da6 0x2fa61d389c717cf) (w 0x2e9a543ca870a01 0x12742c44beb85a6 0x130c2828bda97db 0x130c28284d497b7))) (q (q (w 0x263a5f8c52b17df 0xff45754bf38dc6 0x14145ed83eb134e 0x1e42a881070986) (w 0x49447c4aeb97ae 0x2f6e24786da97af 0x1b4a252c4a50b15 0xc8a5fac6070c16)) (q (w 0xff42804bf78cee 0x105427e4bf981e6 0x2bae0d18aea97f7 0x2b261928ac902d5) (w 0xf5a5fec6970d65 0x14ec2274bff8736 0xb1c1164c0187ca 0x167a601c5df0bb6))))))) (q (q (q (q (q (q (w 0xe3c538459f8c12 0x301626583e694e3 0x265c14383bd0da9 0x2752603c2e905c6) (w 0x301c3e08c09894e 0x15e42b88bb108ca 0x22245f086330aa2 0x264a603c6e3100a)) (q (w 0x2ec42578c0b8c72 0x3036444854b0a76 0x19fc36782e30df1 0xc645f489c7074e) (w 0x5ca18cc1ab161e 0x2fa43fe86cf8142 0x1b52607c4c50356 0x5b44e381890c76))) (q (q (w 0x15e45d880a102e6 0xc6433a84c5181e 0x201444481ab181a 0x303629688e88633) (w 0x27542c584010a5e 0xc643e084a71656 0x68c4438861111a 0x1b8c4c688510d1a)) (q (w 0xc665758883020e 0x237a595c69d17c9 0x2ec4607c61f0a92 0xc6459585790ae2) (w 0x301c442859f0416 0x220c371898d10a2 0x23e218ccaeb020e 0x68c17e83531342)))) (q (q (q (w 0x2f92595c10700f2 0x301e5f483210cee 0x304617180b301a9 0x304e3e089c70356) (w 0x16240e784a7064e 0xfac2368461178a 0x1b5260ac8051112 0x271c60bc63b078a)) (q (w 0x136433a867d0642 0x15c45d8854b182a 0x1a2460385510af2 0x221410588051112) (w 0x19dc5934c078bd6 0x2f12593cbe509ae 0x152c0e784db07d6 0x19f426287fd064a))) (q (q (w 0x1ff61058be9164e 0x73c2538c130649 0x11b42308bc50b12 0x152c33e84db07d6) (w 0x15e42b88bb117be 0x201444487fd0aa2 0x2cac4288c071106 0x17ac44286e30346)) (q (w 0x2bac4418319020e 0xc661df8a82820f 0x19723fec0b1019d 0xa5c230867f0d92) (w 0x7fc1fd85990c1a 0x73c01e85af0b62 0x169c16e4a8387d6 0x10942c4807508fa))))) (q (q (q (q (w 0x184432e849b085a 0xab431d82d10c1a 0xe3c4e383d7138a 0x2e3c1f58a83168e) (w 0x1fc441788311046 0x14bc29582fd069e 0x169e09584c30a5a 0x1dba21dc0750875)) (q (w 0x2bae295876f8986 0x2c9e212847d0b11 0x19743a5849b0ea6 0x18ec306861105ba) (w 0x271c1eb89c5055a 0x1eec1758aeb071e 0x21645c783eb0876 0x20843fc885b109a))) (q (q (w 0x14b4297852b0b4e 0x20ac1a788548b4f 0x2e5a2d3c5a715d7 0x271c35b89230c76) (w 0xa1a595c38f074e 0xb8c14b805f0776 0x2bbc280834d0c9a 0x2e3c29d81250786)) (q (w 0xbf45958b471506 0x130c2a888310fe2 0x161c24d84a70f6e 0x41c095834f0b16) (w 0xc6c4e982868777 0x271c2cf867f05fe 0x197431d86330d92 0xfc439781e08637)))) (q (q (q (w 0x1a5c14885ab087a 0x1acc57986bb0cca 0x16bc33e8b2093a7 0x171c4e3841f0636) (w 0x18ec31988570b36 0x274c306865d0c5a 0x127425187bb05d6 0x21642c5849b094e)) (q (w 0x20843fc885b109a 0x2bac18585a70776 0x127459343bb820e 0xf4c15882dc8b4f) (w 0x2a0e30886b107ae 0x27140e7838f168d 0x10f43a68a830b62 0x2e3c1f5843b0b4e))) (q (q (w 0x4ac295852f0a5a 0x4e2590c823105e 0xfc4211813b176a 0x1dbc29d8aee964f) (w 0x129c3db88310256 0x1a409c476f820e 0x1fc4595876e95df 0x161c2c585511062)) (q (w 0x1dbe1a781071642 0xf4c3568b710ce1 0xbbc33b86db0762 0x26925b8c5510b36) (w 0x2dc433f83250d2a 0x127425189d30986 0x2134185858b0b0e 0x1d3454149a590b2)))))) (q (q (q (q (q (w 0x10ec2d385ab087a 0x14bc2968b8f07d6 0x215c2cd89a50a56 0x21642f6825b0b3e) (w 0x19243b78821109a 0x2bac1dd86530caa 0x2d345ff43bb820e 0x2c404c87aa8edf)) (q (w 0x6ac58680d701b2 0x2762575c7c7134b 0x147c59e8671071e 0x162c23b88e90d2e) (w 0x18c24eccb110b0e 0x171c4d4c20f1352 0x27641ee87fb0b96 0x1dbc5a78aeb0b36))) (q (q (w 0x2dac588858708ee 0x27662c584a70b16 0xf525a6c4210271 0x2e5e1da8b7196ee) (w 0xfb45dac60f0b55 0xac39581e097cb 0x17b412d89d8980f 0xda4329865504c6)) (q (w 0x276609583bb0652 0xb843e587b51451 0x1ed632e82e705d6 0x21418d8b0d07cd) (w 0x2bac40887c700fe 0x1ed432686330c0e 0x162c24d85870aa2 0x171c1978b4c9453)))) (q (q (q (w 0x28a452f859b0ce2 0x1a5c28f87b50c5a 0xc2c4e988e90c1a 0x2dac24d8b11020e) (w 0x129c2c384770aa2 0x171c5754a298b16 0x18c32e862d0c66 0x16ac21482eb0c1a)) (q (w 0xf741ed83e10f7a 0x162c253849b1452 0xb9c17082869453 0x26aa5a6c65d144e) (w 0x28a41b449ab85d6 0x276409583bb0652 0xef447f832493b3 0x3cc199846f05de))) (q (q (w 0xed41ea871b055e 0x1e4c0d586fb055a 0x1adc14a838f0c2a 0x1f1434b82eb0d66) (w 0x129c24e855111d2 0x2d3c2c585870946 0x276444e880b10d2 0x4ac1dd832906d2)) (q (w 0x2a0c59385aa88df 0x1d4c3bb874b0e26 0x202e253852d0a5e 0x2baa4eccb911731) (w 0x98e32a82630bda 0x10a41cd806f03c1 0x2c9c1fe89c50b62 0x1c4c39585db1506))))) (q (q (q (q (w 0x1d4c3bb85990e96 0x129c296852f1016 0x1ef44d585aa8b63 0x18cc2d883db07c2) (w 0xfea2d8c4a70936 0xc6c01b89ab88d6 0x2e3c17584c315d6 0x16c43e388a71022)) (q (w 0x14ac4ec830b04c6 0x1e9a131c4a70936 0x16ac3188a830e9a 0x202c1ee83db0b8e) (w 0x129c131859b172e 0x98e29589d90616 0xc6e1ee83db0849 0x41c131858911d2))) (q (q (w 0x14ac4ec852d0a5e 0xecc1da873c84c7 0x1ac454183d30e96 0x73c1344a298c22) (w 0x2e662cd8b7a95d7 0x98c609cb910b4d 0x11f421242638a56 0x30662008424982b)) (q (w 0x98c1b44c1b893a 0x11bc09583bb0652 0x30765bd858884c7 0xf14167825101ad) (w 0x2c3c4e3863b0166 0x129c3e282eb0356 0x94644f880d0936 0x23a25a6c6331699)))) (q (q (q (w 0xfac12885890b4e 0x227443484c3171e 0x14ac297852d04c6 0xeec194836908de) (w 0x1d9c3cb42518256 0xeee5e8858a84c7 0xcca237cb5505b9 0xcda5aac3b5041e)) (q (w 0x1bf457f8bd18422 0x171a60fc7450e82 0x3074610c47908ea 0x2d362f68b4c983b) (w 0x2e92128c1a304a1 0x1edc28b8b3d071e 0x126c25184a711d2 0x2c841dd858b0b0e))) (q (q (w 0x20c441787f10256 0x41c128882b1046 0xf6c1f085aa9643 0x129c3da860d13a6) (w 0x18cc5b58b110936 0x297a3dac5510bda 0x2cac4d849d38c62 0xf6c1f0884d0b5e)) (q (w 0x19c24d8c7ff10e6 0x2cae2cd832105de 0x147c1c7891f10ae 0x26c44748b3d0d2e) (w 0x2dac2c385510f6a 0x11dc083830b1622 0x1eaa48fc5870b16 0xbac58689a500fe))))))))) (q (q (q (q (q (q (q (q (w 0x230459589b18f8e 0x2cf434b851f071e 0x2dac24d8b1111d2 0x15645cb88f49657) (w 0x10e63fd843910da 0x10e42c584a71655 0x2c445a785870ede 0x1dbe3ce86308ab3)) (q (w 0x162c18587b50ab1 0x41c48f83bb0b0e 0x1e6c03f8aa08ab3 0x6ac35b838f1182) (w 0x2c343e2869705d6 0x126c25184a711d2 0x21a41dd858b0b0e 0x16c22acc559113a))) (q (q (w 0x25f44e245b18bda 0x215c5938a8305fa 0x10f42cd87190e9a 0x14b4297830b1016) (w 0x73c19147b5894e 0xf8442685af05fa 0x16c43da48f587b6 0x1ed647a830b093a)) (q (w 0x304c47a89d911d1 0x41c4ec87b50b12 0x1ed6296852f0a56 0x1ad44d8838f1181) (w 0x16aa47ac6650b36 0x28a447a880b07b6 0x2cd418584a70b62 0x2764083849b0a56)))) (q (q (q (w 0x12742ac852b0f6a 0x1ed660988e88b63 0x27642d885890636 0x1564296852f0a56) (w 0x65c0b080d48b63 0x2c3c4e383c50166 0x16242bb81ab0936 0x169c3e282eb11d2)) (q (w 0x227444f880d0876 0x2e3c1f584c310d2 0x14ac297852d0b62 0xcc06a45598ab2) (w 0x18cc32e403381ae 0xb641eb45b18bda 0x23d62b684f89017 0x94612885591641))) (q (q (w 0x9422acc29303c1 0x17b457242518346 0x26c631685c8923f 0x1772514c6670d6d) (w 0x2a0e2ed84198832 0x174e2e9848f0835 0x17424684f713d5 0x2a86372868e89ef)) (q (w 0x2b96084810f0f1d 0x139a590c6ed0d7d 0x186435f4b278aa2 0xdc33e84d69657) (w 0x174c3694b3594da 0x1ae630786b8967b 0x23ea5cbc0550835 0x2a425d2c50b0226))))) (q (q (q (q (w 0x18342d54a9180a6 0xb1c2ec822e9827 0x20c0a84c2380be 0x309e49684fc984b) (w 0x13f427d848d0835 0x1e3a615c4cb1853 0x30b6084810f0106 0x30be01e85b503fd)) (q (w 0x30c60a6805102a1 0x7fa619ca970b79 0x36261ac32313a2 0x131426c4c37813e) (w 0x30ee53288b69873 0x30f630e81f50b75 0x177261fc5eb0d19 0x16ea4acc5db12b2))) (q (q (w 0x17c43464c418b3a 0x522622c6e31887 0x16742dc4c478106 0xafc0674c498bce) (w 0x31361168c4b8166 0x313e08d81210f1d 0x2ad617e8ab513b9 0x1c02621c6e91885)) (q (w 0x10f456a80f701f6 0x140c48a4c518eee 0x31562878aa098a7 0x26da62bc2bf045d) (w 0xa6406749b7874e 0x5ec0c1816c98b3 0x316e2a9858682f7 0x1e041eb4c5d8a5a)))) (q (q (q (w 0x70c1994c5f8736 0x1d43de4c618382 0xf7c1ee89e098c7 0x319e28284fa98cb) (w 0xc9c19083011725 0x31ae0d1813498d3 0x2182636cc6909b1 0x144c3474c6f98ca)) (q (w 0xf7c178867098e3 0x18ec36c4c7387c2 0x1b64166819898eb 0x18cc2e3886c98ef) (w 0xf841ee86d30c5a 0x31ee28884d498f3 0x1afa63ec50318dd 0x16ac4344c7f8dbe))) (q (q (w 0xf841ed860d0c32 0xc6a641cc7f1903 0x12dc2c94c858936 0x173c59d886c990f) (w 0xf8421a83dd0c62 0x317c2e7c7470f4e 0xed41d888710ff6 0x12d42384c898766)) (q (w 0x183400a854b07ee 0x1ef435d8099016a 0x21cc64481a50792 0x32261d881a90332) (w 0xb6414380b30f79 0x173c43987ff0512 0x32242bf86af07ae 0x6a40aa819907b2)))))) (q (q (q (q (q (w 0x1544338869502ae 0x139c079832d0662 0x1fec1ef83dd09d6 0xed41d883e110e2) (w 0x2cc4c04c898766 0x260643987ff0132 0x232a645c6df0db1 0x28d40cc48cb9302)) (q (w 0x15341ec8c8b1196 0xf7c1ee81a902aa 0xb642e748cb8762 0x21f22e7c8710ff6) (w 0xf745938c891196 0x2f40cc48cb87be 0x153434e8c829303 0x322631986d29907))) (q (q (w 0x15fc3c082af1289 0xf4c1e883130d32 0xbc41cc895f0ce2 0x1443887fb07be) (w 0xc6a3c0c3e10016 0x12d400a49458b02 0x26406780d9016a 0x21cc16d87bd0106)) (q (w 0x2302645c1a905a2 0xf64645882306b6 0xf541e9838f02aa 0x139c3c08839128a) (w 0xf744658c8310fa 0x2134095815907be 0x130c28388e09197 0x232c4a2c86111c3)))) (q (q (q (w 0x142c48a48cb90ca 0xf7c1ee84ea9917 0x323e0318428991b 0x52a648c3db07ba) (w 0x32340798511191e 0x322c43083db07ba 0x1772645c8cb0362 0x159c36c4c8f848a)) (q (w 0xf6264ac6391927 0x24c264bc01f002a 0x150c64549318dce 0xf7421448cb9196) (w 0xf6c4c14c8b87b6 0x1dc6454c9987c2 0x327631f85e29937 0x327e1f083dd1651))) (q (q (w 0x208a650c3f909b1 0xf6c2d74ca396be 0x15a44c04ca587c2 0x329665288689303) (w 0x1b62653caaf10d9 0x15e436c4ca98ad6 0x22ec43e4cab8c72 0x183434a838f0d5a)) (q (w 0x32be4f08860995b 0x27f2658c6950ce1 0xc945a3867b0be6 0x7e41fc8b8f02ca) (w 0x2184340815507b2 0x1702659c7db18ca 0x2d7c30688230be6 0x73c5c7852b0d76))))) (q (q (q (q (w 0x5541ec831107f2 0x32cc41c82f10732 0x32ce3ed8c6510c2 0x161c16885b10871) (w 0xc6c0d183d70936 0x21c421a850310ca 0x1924133443990c2 0x2b0436d82030c9a)) (q (w 0x13ec0798181066e 0x183435585770872 0x1a6441181cf03ba 0x20ec18885ab0d2a) (w 0xbc41cc84c30ce2 0xf6c1ef883906ce 0x3194430868107c2 0x232c3ed8cb310d2))) (q (q (w 0x2f346314439909a 0x2f7c0b180370852 0xf7426184d509ae 0x319443083db10e6) (w 0x232c3ed81591966 0x2cba326c84d10fa 0x1ef44cf806305d6 0xc6c24d84a70852)) (q (w 0x31f443281071046 0x31941ed83dd0c9a 0x232c3ed84391966 0xf6221cc84d10fa) (w 0x329221cc43902aa 0xda2326c1cf03de 0x2b06190832503da 0x52a21ccc830871)))) (q (q (q (w 0x28d61ef83dd146a 0x32ba631c69d182d 0x123427e4c838a0a 0x2240a44ca589f6) (w 0x1b7457c4cb3835e 0x135423484d6996b 0x20c4dd87bc996f 0x32e40d287bc9973)) (q (w 0x60436b4cb98106 0x6a40a586e30306 0x21e428983d91972 0x28d20c1c6750872) (w 0x60c29584db006e 0xf6426188610352 0x60e21c88790a26 0xd7c41189831071))) (q (q (w 0xdc434815106c2 0x135426b815f07f2 0xf841ed85130306 0x57e1ec843910f2) (w 0x2f320c1c3990621 0x32dc00a803702c6 0x14ac4dd87bd10e6 0x57c3ed81a309aa)) (q (w 0x21941ec815909ae 0x21b464f8822946b 0x28d42618cae9977 0x57c3ed83df07ba) (w 0x230a51ac865109a 0x320c51a4cbd881e 0xf7c1ee815f0fb6 0x213421c887910ca))))))) (q (q (q (q (q (q (w 0x28d62b98c6682bf 0x11920afc15502bd 0xb6c1ea4c8385ce 0x330631685c6997f) (w 0x130c5d24cc390da 0x331664f886c974b 0x1a2a663c53f09b5 0x17dc4114cc98dca)) (q (w 0x332e2f5886d193e 0x332c3458509195d 0x32be37283df07ba 0x1f6a666c6e51481) (w 0x21e40af88cb195e 0x16520afc84d0872 0x130c27c44398366 0x13e402e84fa9197))) (q (q (w 0x48c20884fe995f 0x130c2828cae999f 0x18c175826899a3 0x3356091850099a7) (w 0x13f266bc5091991 0x6b42c84cd980b6 0xf7c1ee84e699b7 0x337e18e85ba99bb)) (q (w 0x1982670c0fd0669 0x129c31687bd05d6 0xf7421285c70936 0x4e2671c3e107b6) (w 0x73c4004ce581fa 0xe144784ce78622 0x3440cc80d70536 0x18c3de81af0162)))) (q (q (q (w 0xc6c214849b094e 0xf6c43987ff07ba 0x323427380f30aa2 0xf7463287db070b) (w 0x3cc48d48f187be 0x2134478815e99d3 0x2c44cf819891e3 0x21841d885770246)) (q (w 0x1d2416e4ceb8f7a 0xa3417b846e99db 0xf541e983350e36 0x4e45af807519d6) (w 0x23c40af88710ff6 0x33ae3ed81a3109a 0x1402677c5cb10d9 0xe6c39e4cf18822))) (q (q (w 0x19c41e9879d0d32 0xcbc198820f0c62 0x1b7c43e85cb0b8e 0x130c280841510da) (w 0x1fec1ef843507ba 0x68c07983e110e2 0x57c478886119d6 0x21842bb87db109a)) (q (w 0x141c48e4ceb91e2 0x23846754cf38986 0x52a478c8f110c2 0xe12675c1a9021e) (w 0x238443083df07ba 0x2afc1e9438582be 0x15dc63983990d2a 0xc9255fcc6510c2))))) (q (q (q (q (w 0x2fa4671832104b6 0x10545af886d1046 0x15dc63c85010cee 0x48c2618abf1072) (w 0x1ffc43e8c6510c2 0x1f6c0af81a310e6 0x96e42688f1070a 0x1a742a68c810d7d)) (q (w 0x66212dc25b11e2 0x140c47d43858172 0x218409188f18986 0x32344304abf98ca) (w 0x338e079811718f3 0x338e6718c910295 0x144455f87db0362 0x21340af8abf0fb6))) (q (q (w 0x164a0afc25b10ca 0x15ac2c9425b8a86 0x31f663e884c957f 0x31f663e85110fb5) (w 0x32ee2f285f31975 0x43418084cb01c9 0x33de26384d499eb 0x2f3a64bc01b192d)) (q (w 0x21cc64b4bcf8c32 0x15ac642858e992f 0x31f60d6854318fa 0x14a2642c4e710c1) (w 0x331267cc55d0d46 0xf742e34cc58bd6 0x13246574cfb87c2 0x33fe2f7869099fb)))) (q (q (q (w 0x2182680cc651099 0xec40ca4d03931e 0x28bc665884c9a0b 0x341e05080d89997) (w 0x34043ed4d09896a 0x332e3718d031996 0x332a662c84d198a 0x331666288230bee)) (q (w 0x332e33184890cb5 0x21f435a828f08dd 0x4e42bb807516ce 0xf5c1d883b5065a) (w 0xbdc560838f07a6 0x21c43fd82ef0cd2 0x21945af81a30256 0x3406662884d18fa))) (q (q (w 0x191c32483f90b81 0xec436b86db04a2 0x15dc338869507a6 0x13740d183e107be) (w 0x21945af882303da 0x318a681ccc518fa 0xeac43e4c638dbe 0x4ac560838f1a06)) (q (w 0x11ba560ccc51a02 0x2e82237c8710ff6 0x14ac2c385510dbe 0x21cc3ff8c8118fe) (w 0x19dc63e88650346 0x267c04c816a9743 0xe3c35789bb0f7a 0x2e8443e8d030ce2)))))) (q (q (q (q (q (w 0xf841ef8d011582 0x31f443281a302be 0xf641808b088d5f 0x1abe261815f0d5e) (w 0x330a326c64d1945 0x944331865f0bda 0xbac39787990c2e 0x126c3de829303c2)) (q (w 0xc6c21d85af0c1a 0x141ee88690b56 0x219421883e107b6 0x13741858cc518fa) (w 0x88c67744318466 0x1ef417582690406 0x32ec645843b00c6 0xf841ed83dd0862))) (q (q (w 0x1abc63e8865109a 0x21346378ca30c9a 0x185e2a68c7e8863 0x173a326c6950c32) (w 0xa2c133846f0406 0xec41da82d1039e 0x15dc1e983d70622 0x193443e83990d32)) (q (w 0x4ac1b381a31976 0x31944308c730d2a 0x20e41788c7d10ca 0x8cc4268cc50862) (w 0x192410182668c9b 0x11bc36b86db0b9e 0xed416881cf03ba 0xf4c1eb83110762)))) (q (q (q (w 0xbc41cc86990aee 0x11be1198695109a 0x21f42a68c1318fd 0xf6c326886908de) (w 0x4ac1b381a307c2 0x31944308c730d2a 0x10c441c8c7d10ca 0x10c6651884d198a)) (q (w 0x17e2237c63d0cb5 0x4341ec45cf8466 0x7744d44649822e 0x16bc34c8aaf0b8e) (w 0xf7c21a83dd0ce2 0xf841ed88710ff6 0x1e02326c84d05e2 0x154436d86af8762))) (q (q (w 0x1a542188c7d10ca 0x31cc326886d0c66 0x139c4a2464d909a 0xf7c1ee864d0f03) (w 0x153443e84310fb6 0xf7c1ee87808c9b 0x19223c0c4310fb6 0x141c26184fb1276)) (q (w 0x31f435788648c93 0x652357c431109a 0x323407986af0352 0x1e042a8864910c2) (w 0x21f421887db02be 0x192632688690a9a 0x141c1fc8ce307b1 0x1f6c565815f19ea))))) (q (q (q (q (w 0x44c0a5464d8862 0xfea3c0c4310fb6 0x32dc3268781006e 0x141c3c0c4c31596) (w 0x139c2c38861033a 0x31f443283df07ba 0x1f6a49dc4310fb6 0x1f6a3c0c4310f02)) (q (w 0x1ef24cfc431035e 0x6742c5899f094e 0x1e0663e88650f02 0x26a621881a90fb5) (w 0xf64560c4c70e05 0x64c0a5804f1972 0x218464680f31352 0x31f4432815f0f02))) (q (q (w 0x24ec2a884310fb6 0xd6c64d88228f03 0x13c05881490f7a 0x1ef2584c4310fb6) (w 0xd6c04d88231936 0x32e40f98149007e 0xa1c3818b0907b2 0x6540c983c5077a)) (q (w 0x218464689a901e6 0x1e0428384cf09a2 0x192441c893b0aa2 0x21940af88730ffe) (w 0x14ac21887db18fa 0x20404383d88137 0x192620d84f8899f 0x7bc13789af099d)))) (q (q (q (w 0x8b42ee44cf86b6 0x64c31980b31612 0x323427380f30aa2 0x21b4326859d10c2) (w 0xf7c4118c9f133e 0x129c3de8cbb02be 0xf741ed884d084a 0x133a326cc7d10ca)) (q (w 0x129c3de864d05d6 0xf6c1ee8cbb084a 0x219421887db109a 0x16041e944cf98fa) (w 0x1a6437d831b076a 0xc9c393838f0d6e 0x1fec119835b03c2 0x1f6c185800510e2))) (q (q (w 0x18442d781cf0862 0x21a41ed83e10b56 0x2194426893b099e 0x34141ea400598fa) (w 0x26a4646823b01e6 0xc6c4308c8b0b02 0x1441187810a0e 0x1f6c0af893b0aa2)) (q (w 0x31f443285af0862 0x133c43483db07c2 0x160c11d83d6800b 0x31f4432831b1916) (w 0xbbc191835b1046 0x73c00286ab0d62 0xf6c1ef85af0b56 0x21a421887db07c2)))))))) (q (q (q (q (q (q (q (w 0x2512002c87d099e 0x267c0a580f3191a 0x109403184a70f7a 0x1f6c1ed83dd1916) (w 0x133e63e88650862 0x15444cf86af0329 0x323427387bd01e6 0x141c18d8861094e)) (q (w 0x57c1ef83dd099e 0x1441c84310fb6 0x1663e886510fa 0x6541e2897f02dd) (w 0x57c43987ff0352 0x1404d84310fb6 0x139c2a88c8d01e6 0x1f6a04dc3df07ba))) (q (q (w 0x2184002843119e6 0x141c48a40058136 0x57e1d8834c8137 0x24f2218c4c909f5) (w 0x33a427544cf8232 0x21841ef83dd1922 0x2b0c002464d9492 0x1ac61e1834c8d5f)) (q (w 0x52a3c0c3b107a1 0x1dc3de884d835e 0xd544118c8b00c6 0x3cc08c8c789277) (w 0x18741138286927b 0x18cc2dc85dd144e 0x167400288730ffe 0x19324a2c5510bca)))) (q (q (q (w 0x2514273499f8a0e 0xf7c1ee899f10c2 0x1a7430c8c7e928b 0x26a615b8630933f) (w 0x1c7c3be85cb0b8e 0x10d41ee84eb0206 0xf84005800907be 0x218409580050652)) (q (w 0x21b4326871f8a0e 0x1b74347464d928a 0x80c1108ca68efb 0x20e464c88f71046) (w 0xf7427586af01e6 0x1934434800507be 0x15443198a3c8d5f 0x251643684e7000a))) (q (q (w 0xd5441c8c991045 0x21a400286af06a2 0x2b2c430464d8c9a 0xe6441d464d8c9a) (w 0x28f62a084d28d5f 0x2c262a086e111bd 0x5325d0c2210691 0x18c0a74c138362)) (q (w 0x1c7c4a24c6f9916 0xf7c1ee850710c2 0x24ec002471f98de 0x2e541eb493b8e3e) (w 0x15f42c086ff169e 0x218464684e70206 0x24ec288850710ca 0x20e441183990636))))) (q (q (q (q (w 0xf7438f835106aa 0x2443887fb07be 0x4ac00283290016 0x325c2b68c848637) (w 0x1afc2a8849308d6 0xf7c1ee8af90daa 0x21f436f869d0c9a 0x153400283c30636)) (q (w 0x1449e831b10fa 0x11ae2f589268637 0x27a2326c1ef0645 0x158c36946ff8c5a) (w 0x249e2b38b9a8e3f 0x145249dc2a103f5 0x33ba49ec31b0af6 0xf841ee82030442))) (q (q (w 0x15445544945800a 0x1640d681989553 0x17742ef848f13d6 0x2aa467d886d0bd2) (w 0x141a686770cf6 0x208c1e189450aa2 0x1449e886516be 0x13ac07984e70d02)) (q (w 0xc6c3ed83dd07be 0x17b4134493d90c2 0x2516002822105a2 0xf5c1868cad0ce1) (w 0x18c09881cf128a 0xf7421485af0b56 0x1f6c1f083db07be 0x13ac64c88230636)))) (q (q (q (w 0xf4a186c3dd07be 0xc4c338812d06ee 0x1ccc39e839105e6 0x16bc15b81dd0426) (w 0xc344368aaf0b8e 0x13ac49e88691932 0x21c43fd83df07ba 0xca41f083db0012)) (q (w 0x218418d87db000a 0x24f634a8a04861b 0x25163168551000a 0x2da41e983710e7d) (w 0xca400588710ff6 0xedc1ea4371800a 0x1cdc3ac821305ae 0xdc413a87430e9e))) (q (q (w 0x14194800b0012 0x4c42144371856e 0x172c4a2867106e2 0xf6c1ef83dd0b8e) (w 0x139c18d87db07c2 0x21841ef83dd09d6 0xd3c6514371861a 0xbf418d87db0692)) (q (w 0x3cc002830d1072 0xc341108ca2861b 0x21b418d87db000a 0xf7c1ee84eb06e2) (w 0x1a9c511430d90c2 0xfd45c98287192e 0x1ffc2dd85b903d6 0x325a1b8c00510e6)))))) (q (q (q (q (q (w 0x187430d8287130a 0x103c20a863706e2 0x1ffc2ce8a990bba 0x8842f684c310e6) (w 0xbac5754371800a 0x18c03a87bd0b5e 0x8841b888691916 0x141f083db0bda)) (q (w 0xc6c3ed8b5f1046 0x1cec3d3863086e3 0x172c15b82130d4f 0x2d7c1b8886d0b8e) (w 0xf84004843507ba 0xc6c3ed80050652 0x7bc4bc4009861a 0x2d7c3ed430d869e))) (q (q (w 0x25bc35843718636 0x172c2e382030c5a 0x10fc2558c0a8e6f 0x236419b473f8dce) (w 0xe361de838c8e87 0xb8c1438997138e 0x1054602474f85d2 0x259a3dec4ff09f6)) (q (w 0x2d5419b83b301ba 0x146421e48698666 0x18cc2f0487188ba 0x25be01e81fa928b) (w 0x19cc2dd85b9053e 0x1ba430c890d0d7e 0x172c15b8212930b 0x167443b4aa98b8e)))) (q (q (q (w 0x10ac098858895d7 0x6c00f87ac8263 0x27a25afc7e9002a 0x236419a4b9b9246) (w 0xa1a605c0fd180b 0x1afc1538c6f86f6 0x1c044384c738d86 0x1adc18986b50056)) (q (w 0x4441a54c798622 0x213e427831298fb 0x1ada47ac4c911e9 0xb941344c7f873a) (w 0x13fa640c08503d2 0x16fa642c1190a16 0x17a457546298c52 0x40459881e295d7))) (q (q (w 0x1d143a086fd0e56 0x1a6e290869a9923 0xe7418882930d75 0xcdc02684ea992f) (w 0x100c2e54c9b8202 0x6fc0e18182993f 0xff42764ca38fe6 0x32b65b187ee994f)) (q (w 0x327e0e281c1193d 0x18c2534ca7b14d1 0x2d8c3e847798ef2 0x2d8e56b878694f7) (w 0x2d8a65cc3bf0695 0xbf447c811b0242 0xd3c56c4b63869e 0x299e1138a6695b3))))) (q (q (q (q (w 0xf4a65dc60d0b59 0xec40a4819d12fa 0x8fc03182fd117e 0x2d8c3f781bf0382) (w 0x327c4074cc386a2 0x29ec0888cc2998b 0xc8a53dcb630fde 0xec46304b638cfa)) (q (w 0x70c0e089f69987 0x27a2671c7d113ef 0x327c4014ce98c66 0x1fdc63083b11632) (w 0x330c6744b1994f6 0x29ec3fb8b19101e 0x1d542604b198dbe 0x14242f58cc88983))) (q (q (w 0x3cc1fe892a8eab 0x70c0e083370b96 0x14243aa880f038a 0x255a3aaca7b0fee) (w 0x1374083892b8be2 0xd7c3e88755100e 0x1b623aac35d0fde 0x1d52661c62d0aa2)) (q (w 0x23843e847558a0a 0x1d5426e8c45020e 0x33be2fb897a9993 0x33263aa8cc90fde) (w 0x33d636d86750a01 0x201a284c5091541 0x14263aa85091992 0x142440185eb1989)))) (q (q (q (w 0x14244018ce3148e 0x1c0a284ca7b0fee 0x1e1c3aac4c702aa 0xd6c38e80870102) (w 0x29ec3fb833701e6 0x1b6a3c3c1c30382 0x70c2a884e11962 0x185435a4a47838a)) (q (w 0x139c2d787970cce 0x1084211852d0ee6 0x16242c3849d0946 0xf2c1e38633148e) (w 0x327c58d8b07101e 0x7140df87870fde 0xcdc40987fb04e6 0xec44fb87d10386))) (q (q (w 0x70458c881b18c2 0x32ca139ca7b0fee 0x2e2440743c786b6 0xec464f856b0dce) (w 0x201c53d87f718c2 0x23c4401427384e6 0x18744cb478784e6 0x19cc0f7821d0b76)) (q (w 0x17942ee8cad0bca 0x1b6c36c867304a2 0x2c6440d81bd0c66 0x201c13988030aee) (w 0x3cc63083b10f0e 0x14240e181c1066e 0x6f63e88a7b0fee 0x14260e281c11361))))))) (q (q (q (q (q (q (w 0x142436d8675150d 0x9cc4018577038a 0xcdc0798c610762 0x29ec3fb81c30382) (w 0x7040de880e8383 0x6f6139880311c2 0x27aa0e0c94f0c61 0x328a0e2c5dd091e)) (q (w 0x3f43a14273837a 0x1e1e3198a828a13 0x1a423e8c3030689 0xe3c57347ef86ae) (w 0x1fee2688c488fef 0x2b9a401c67509b1 0xc44403c38f0d3a 0x1fcc139881b037e))) (q (q (w 0x206c36f81c3037a 0x121c2cb41bd84e6 0x70e22a8532837f 0x9ce2a8849b0b11) (w 0xf5a299c6e3187d 0x17ac3c347f38346 0x203e2fb898e8f0f 0x204e26185031571)) (q (w 0x1f6a40dc45b0859 0xd4c55a431b8636 0x253e632831a8fb7 0x33a24d8c4c318cd) (w 0x1b9c56d49f78dbe 0x28d62618a34948f 0x1932438c5fd10e1 0x14e4468464d86b6)))) (q (q (q (w 0x29ee00b8c2a91a3 0x1cc239fc44b0e7d 0x3c04847318516 0xc04326408f811e) (w 0x19362638bca8123 0x2daa4c2c5f11309 0x166c4c14a8388aa 0x259603c89649307)) (q (w 0xdbc06e8b7512cd 0x8f418a83110562 0x82c178895f066e 0xa341884967837a) (w 0x82c1788967047a 0x259c012831492cf 0x8fc194800505e2 0x259e0eb859b0416))) (q (q (w 0xc52543cb010bfe 0x19c11f4aa183be 0x1b844b14ab5841a 0x2b9e3738c8695b7) (w 0xcda583c3570d19 0x82c5584b198416 0x2dae1af868e9637 0x3dc2754b898a26)) (q (w 0x30ae2018bcb897e 0x99a624c5f7160d 0x270c2e44c618bea 0xfea4e1c2b30562) (w 0x171a632c03d0b6a 0x321e2cd8c678806 0x109464fc4bb15d1 0x3f409b4ca389ce))))) (q (q (q (q (w 0x2df644f8b7c995b 0x1b1a658c69d0cfd 0x84a662c6210752 0x2b0c42f4cc9808a) (w 0x33a607b84e899c7 0x33ee3a9878b0aad 0x136a680c40309d5 0xbe419b4d0392a6)) (q (w 0xa2c0f24d0581fe 0x343639381e49a17 0x1b6a364c6c90cfd 0x42c3d74d0f8c82) (w 0x43c08487ae9a23 0x178c3038a569a27 0x5400f802094af 0x164268ac7cb0036))) (q (q (w 0x151c36241bf837e 0x345e2b185008a8f 0x151625885450b25 0x202a68cc39b0d6d) (w 0xf145284d1b833e 0xb241528c6e94a3 0x654483816d02de 0x26be4d7864c8593)) (q (w 0x31be02d805f09fd 0x12b625984ad0029 0x136268ec6e11695 0x11542c34d1f8cf2) (w 0x6f44314d218b12 0x2bde0de8af690c7 0x1bc2568c1bd15a1 0x6f400646f1837a)))) (q (q (q (w 0x1bd60de86f4801b 0x1bda380c1bd0e01 0x6f437e46f7837a 0x1d160de87448dfb) (w 0x1d023a3c1bd0e8d 0x6f437d4741837a 0x1cf60de873c8df7 0x2b5213dc1bd04f5)) (q (w 0x6f45894ad5837a 0x243e0de890e9627 0x2e525b4c1bd16d1 0x6f41cf4b95837a) (w 0x2d660de8b58873f 0x2bfa5c2c1bd1709 0x6f460f4aff837a 0x31460de8c50983f))) (q (q (w 0x213a434c1bd10d1 0x6f463c484f837a 0x6f60de8c9098f3 0x3246168849b0cc5) (w 0x222a691c49d121d 0x1f7a692c7eb0a0e 0x3494693c5050a26 0x31263748c489a4b)) (q (w 0x34a637e87390429 0x34ae3f6835510bd 0x84a696c6fd0e89 0x3745ba86fd0e72) (w 0x34c637b879e9a5f 0x209a699c8cd0691 0x1f3a69ac88303ae 0xa5c32e4d37894e)))))) (q (q (q (q (q (w 0x1bf43964d398546 0x1cd41094d3b83c6 0x28ac42f4d3d8e82 0x5400d87ae9a7f) (w 0x10f26a0c895003e 0x14f45af4d438e02 0x2e526a2c54f0a7b 0x351e1e983d70766)) (q (w 0x352624e83ff0849 0x352e19b866d0b91 0x5de0b8817702e5 0x243a6a6c1d70629) (w 0x1aec34c86970c1e 0xd41334d4f8d6e 0xa9c0b94d5184da 0x7244da4d538552))) (q (q (w 0x1d443c18530936b 0xc4c0158d3a9aab 0x1bd44814d3b8622 0x1d6e13d875a9207) (w 0x177a6abc1dd0621 0x1dda111c223082a 0x261a6acc5550aa6 0x261e1a583470432)) (q (w 0xd445514d5b86ae 0x357e49186da9abb 0x33826b0c20314f1 0x75c1214ce185e2) (w 0x181430586c09ac7 0x359e10185e29acb 0x17726b4c05513d5 0x9646474d6b8bca)))) (q (q (q (w 0x176a12cc6090c0e 0x182430385dd00be 0x35b603c8cac991f 0xcca6b7c41519a9) (w 0x22ca6b8c2f10416 0x43c3b04d739aca 0x42c08a87609aeb 0x35e610582409aef)) (q (w 0x216a52ec1cf14b9 0x150446f4d7b868a 0x35fe105899c9afb 0x82c2844d8181fa) (w 0x361603c82429b07 0x182430584c30cfd 0x358c4234d8785fa 0x362e0ce81389b13))) (q (q (w 0x278e2f189e30699 0x211a6c6c8bb1165 0x19bc4f04d8f83ae 0x182c35f4d91866e) (w 0x25bc2dc4d938c0a 0x181413f896f8b76 0x12fc3384d958c12 0x2641fc803e9b2f)) (q (w 0x366e1fc85be9b33 0x9026cec0ff09d1 0x16c1164d9f80ee 0x182c25d867e9b43) (w 0x13744f54da38c12 0x1b9c32c4da58896 0x19663028607096e 0x1e46d3c5070fd1))))) (q (q (q (q (w 0x112c4f54da98482 0x80c41882d11b52 0x181c30485dd191e 0x182c2a88a049b53) (w 0x181c2ed4dab8c0e 0x365444f4dad8c12 0x36561a8884703ae 0x21326d2cc8f1b49)) (q (w 0x18c03c87e90232 0x8b46d288890482 0x36a42ee8c8f0406 0xb4430486071b5a) (w 0xa0c13f82ed1062 0x29a41a88d889b4b 0x20c1f284cb060a 0x205c08c884d00c6))) (q (q (w 0x227c176883105a2 0x3694141827f0bca 0x41c6c444cb882a 0x10e2426c89f05a2) (w 0x1e442688950aca 0xbb441884cb0fd2 0x36942f286570caa 0x10e626e828304fe)) (q (w 0x369c265c0791099 0x20c421c8503112a 0x10e626e8da50bca 0x195e17e83510645) (w 0x8f40e781d7108e 0xb4426587e9109b 0x3212265c4dd113e 0x80c26588950aca)))) (q (q (w 0x182430384390bc6 0x132e4188da50bca 0x80c2658a430fd1 0x182430384390bc6) (w 0x1ac221cc83105a2 0x211c4f582fd00ba 0x90c10181d70bc6 0x112c30380790482)) (w 0x10e441882d10c12 0x132e6d285e5113e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,14563614787),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(25,7674638256168252850309),(71,92369178460297),(72,1031423831812808851),(77,14765711513),(84,108313439240333),(130,14462634676551925514246),(131,8412530502476195242009),(152,3579091732649788776471),(175,824256599484973119),(187,122610311987340),(189,122610311684236),(193,68723033915428),(222,1182075622925584638699248678375628351238979588),(223,9445746396616225054880),(224,33551602609416438540681262),(225,1567320846287716433),(226,70126220951341722831732870),(240,10773132750418941878276),(241,10773348923201055662084),(242,10773348927599370608644),(253,810742502202318980),(254,1026919682631073957),(255,1026915284316102788),(256,1026919682631049348),(265,10846928735012546469894),(266,10847144907794660253702),(267,10847144912193109417990),(273,8560329705974398263431),(278,819750800968704134),(279,1035923583082487942),(280,1035927981531652230),(296,5213193355314669480776610152628249),(300,1058472917904728229),(301,1153045214564843680),(305,2990405),(313,122609573044256),(317,1806001728584532012),(334,1153052362061512877),(356,579423041885843644115089301654),(381,14905230450026009223186),(388,837769598330101906),(390,125906363785385),(396,1040432681274720431),(397,548888),(440,548905),(450,8191286718314249896071),(452,124258908332187),(453,32988100558865),(454,137451571470517),(463,37480611392548597437677612),(465,9335106447525834768546),(476,8633904989444968300694),(477,53332488609824),(483,815244451555491985),(492,80273342496835),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(505,1459221259950268420),(509,125358017388676),(518,16980025517),(523,126458200178887),(524,9187550532977523704007),(525,126457663250566),(526,126458200121478),(536,999919528296767638),(539,110016861820443818581393452),(540,8671010164367194202280),(541,53330877554705),(542,15053020595190753755202),(544,923326993851793540),(547,932334193106534532),(550,986377388634980484),(551,119860593524899),(562,1153052362061488304),(565,139104932913336),(567,9445795942808591663279),(575,463926292258414633),(594,436899746557460497),(598,8634089656273022886021),(608,262470492332655769768214151186),(613,8671010146774605430809),(615,999917878961954969),(635,14966907031),(644,423386197419933721),(665,16711999672),(670,9335047910078071111704),(674,1153045214564819104),(675,1139548160517742780),(684,10773389459995748507652),(719,15436906723),(721,9298127387684947132540),(723,53331616104480),(728,1062976519612530857),(743,1117020816129425449),(745,131407277514886),(746,9445795942258902958247),(778,1639370194458083372),(779,16980590828),(788,8449626711987856973988),(789,1135037413527748780),(791,201218077802542),(792,201218077605934),(804,69521425955105635693084806),(806,15302590611),(811,100617461989529),(812,129208187363473),(845,1837536825943253050),(851,162185414819886),(853,37782953708079925550268453),(855,563005483322351657),(856,100617260679318),(860,4612235513113438953532),(868,1157556511042060466),(871,990904630581133457),(888,1751936540138848260),(889,8633904988345255444642),(890,1769950938648330244),(891,1787965337157812228),(892,633901471222454571343560442028),(893,1751958533056086060),(894,1823994134176776196),(895,140754468454511),(896,1842008532686258180),(897,945855437886111891),(899,3318025),(900,3318029),(901,3350797),(903,3318031),(905,3252501),(907,3318037),(908,3350805),(909,30239858483222),(910,101165338640520),(911,1153058959534072023),(912,91813382119474),(913,3350807),(916,3219749),(917,3252517),(919,3350821),(920,68726255132717),(922,3252519),(923,67102393575601130919706694),(925,3350823),(926,1769972931565568044),(927,1135034664748851407),(928,1783483730447679532),(929,423386197419933718),(930,1819512527466643500),(931,1842030525603495980),(934,3350833),(935,1053941830486605969),(936,14352044320389790793794),(937,14499618272979467206722),(938,12147933331),(939,37480611536681379444654146),(941,3910993502292410744876),(943,3350847),(944,129202415255684),(946,3252549),(947,3318085),(949,7181475876),(950,990907373991010402),(951,215511728767022),(952,121510397182038),(953,14942340130748496445506),(954,1801508028924248122),(955,14610298737421724516418),(956,213862461325358),(957,3219805),(958,139104932790456),(959,12433582936723997425730),(960,12818284592),(962,3318111),(963,16711999714),(966,80273342496875),(967,756685010740740136),(973,1026900988382969956),(976,1134987379439861884),(977,963850593599782998),(980,819735405523927094),(981,1035908187637710950),(982,684627416702812184),(983,1008886589873487968),(984,810728206269186100),(986,36558130864622579898908861108215889952),(990,69823657410009289765077124),(991,70730683699002957085638806),(1000,855786745887121574),(1005,1121500773102297223),(1006,54429382639636),(1015,1121523865061089449),(1017,53330340872217),(1019,140754468945981),(1021,9187541525228378890457),(1022,6493974569610130817159),(1024,8449581671041633067068),(1025,16846127300),(1027,17181941821),(1029,32988368994321),(1031,140754200223913),(1033,16980386007),(1037,59928753053704),(1042,486444289657053225),(1053,454900949786730537),(1062,71031144099796713256329254),(1063,2150098844208105591415719610859524),(1073,2150098844208105591415721020260358),(1075,8412544059460740776073),(1076,17614360195764021198591594200123359236),(1077,1117012568181407864),(1079,7268841412844082880644),(1080,15053034108739421585474),(1082,9150409303414520447096),(1083,8560329705973257527465),(1085,1116972980930379896),(1087,9445804950009323200717),(1111,9445872513899875238061),(1115,56631157776466),(1116,463924093772251215),(1117,139105000063164),(1118,101167217877125),(1119,855785096552554646),(1120,846777897163497605),(1121,972895731106570438),(1122,56630687858696),(1123,463909248217432086),(1124,56631157776406),(1125,122060287959238),(1126,1071984270166614182),(1127,140753462083795),(1128,16980336856),(1129,17593863946257),(1130,67624126308374),(1131,1013432525396541492),(1132,51682885394454),(1133,16846127320),(1134,34088551882774),(1135,140754468831452),(1136,1761433),(1137,103364831633548),(1138,84122774044758),(1139,60480052568134),(1140,32040039506532928642973762),(1141,140754468700348),(1142,833250051756556328),(1143,1013428673683046536),(1144,15101255830),(1145,139104932921560),(1146,120411020517574),(1147,101167352037526),(1148,101167352135830),(1149,1013428677844287638),(1150,140754468831420),(1151,6863004042621361627236),(1152,139103322210492),(1153,19949268380100378662846468),(1154,855768601864618126),(1155,999883789940473998),(1156,30240126828564),(1157,1432179319677280302),(1158,1153060608197492924),(1159,262470492037476332793191841836),(1160,131404123177122),(1161,103366442524819),(1162,14765719767),(1163,55529901023268),(1164,17181941941),(1165,118757524684936),(1166,16980312274),(1167,127008761110697),(1168,833250047327371304),(1169,1053947328447479970),(1170,14765555891),(1171,140754468741327),(1172,1153058409375244457),(1173,16711983320),(1174,950360688727212182),(1175,16980385980),(1176,123709555343513),(1177,9445804950007913750725),(1178,101166009729078),(1179,32989040254996),(1180,10805018672),(1181,810740302977540228),(1182,130856783372411),(1183,1121498015665127448),(1184,137997098647612),(1185,454896551270432809),(1186,127558852591782),(1187,53330340872209),(1188,1017933926403367090),(1189,68725651243059),(1190,105007051849766),(1191,5839020087),(1192,90712930852902),(1193,13221101638),(1194,118761350266973),(1195,16712007896),(1196,9187550532977523703905),(1197,936832844864536709),(1198,6510329873),(1199,34088551882790),(1200,16980336855),(1201,140754468847838),(1202,83572547723273),(1203,3911173669917072728105),(1204,310770916827136005),(1205,454892702644117542),(1206,14094467165),(1207,71335183677961894102401192),(1208,68727664902197),(1209,91812912316438),(1210,32989040255012),(1211,67627213692964),(1212,101167352160420),(1213,16712007864),(1214,101167217918013),(1215,1139539361270186146),(1216,8301967182757513920662),(1217,463926291520200745),(1218,9335174023513095176360),(1219,579413369151215735964855189654),(1220,77380034150470326601253037),(1221,136904768299161),(1222,1153058409375260853),(1223,140754200363223),(1224,68723637919776),(1225,633901471222454571343560704204),(1226,563003283896442905),(1227,138000387637410),(1228,68723033899040),(1229,43985163067417),(1230,30240126844950),(1231,16980418780),(1232,83015275585544),(1233,999903583431557270),(1234,569517405508739995734220275814),(1235,38487470710809),(1236,201218077605927),(1237,130307430326404),(1238,11878776864),(1239,972878686729871507),(1240,136904097587350),(1241,4746655843864697994391114873102486),(1242,8634116660276118233255),(1243,1031425482020004013),(1244,136901480063140),(1245,53332488224785),(1246,1044961022798503973),(1247,1126024165750956179),(1248,124258908332179),(1249,463901001477644326),(1250,563009333827764284),(1251,1053946228801650850),(1252,1126021967399051474),(1253,14765744338),(1254,936845489248239752),(1255,756695457309204614),(1256,101167217918125),(1257,13503480588247583014950),(1258,53332622835737),(1259,990895282853126277),(1260,120960708337765),(1261,92368640614409),(1262,1121500773102297238),(1263,9335097462319832473764),(1264,391858252256043033),(1265,4827785482278566801817606686490711),(1266,137454927175870),(1267,247715573369208839),(1268,140754468847806),(1269,117661570228358),(1270,9335174028461703037104),(1271,238708374114467845),(1272,140754200363161),(1273,14497235037),(1274,120958896709772),(1275,16980435134),(1276,45633423851542),(1277,391851654179504153),(1278,1044961022799282309),(1279,47833453846550),(1280,71939646587759314225987749),(1281,22542136057878),(1282,137454927200439),(1283,454892702174330888),(1284,117661570228391),(1285,120958896832659),(1286,12818284576),(1287,7674638263316085088398),(1288,563000534983155732),(1289,83016819294246),(1290,121502545084448),(1291,855785096552300595),(1292,7674624745369370738828),(1293,53332622442513),(1294,22542136057876),(1295,999903581619470359),(1296,454892702174330905),(1297,137454121574547),(1298,115460667523219),(1299,15973728443),(1300,68725651431484),(1301,139104932970718),(1302,120960977436832),(1303,16712007833),(1304,999903581149773966),(1305,8191142590481320558734),(1306,136903627759766),(1307,1135011022027194523),(1308,76170444054393367708303500),(1309,113260906021007),(1310,1139534415280095428),(1311,1121523865061073049),(1312,140754200363233),(1313,26391030841369),(1314,14765719621),(1315,123709823844559),(1316,14497276100),(1317,136904768676024),(1318,7674638247921580048417),(1319,495452589698629654),(1320,999912928475087002),(1321,7674638264415596716168),(1322,990895283725664401),(1323,69823804902881143901438114),(1324,15101255876),(1325,140754267414718),(1326,1062975421307985957),(1327,60480052568102),(1328,896317493198864519),(1329,990895283725705376),(1330,56630419439654),(1331,8781695141208258961583),(1333,495452588557656105),(1334,65288783476258500376731781),(1335,131398552305702),(1336,1153060609605869629),(1337,9445746394417134698656),(1338,9445746394417134690464),(1339,9445746397715938082976),(1340,1071983720075149383),(1341,1035946675980648595),(1342,118761349783685),(1343,120960775692421),(1344,8781474434586324025489),(1345,68726255394893),(1346,463918595072901142),(1347,463926290647785513),(1348,1153060608667295932),(1349,123709958054038),(1350,846777897163235461),(1351,1153060609606852796),(1352,1044962122310688903),(1353,8191210148874247389319),(1354,140753462124734),(1355,124806919266468),(1356,127008962560166),(1357,43985028849681),(1358,60480052453414),(1359,8191210148874247389329),(1360,454892702778163205),(1361,1031425481885761669),(1362,9445872477612367298735),(1363,8781650092566125265041),(1364,88859848212345678522023942),(1365,70728949673533180990472342),(1366,990895283188793477),(1367,56631627399206),(1368,56631627538470),(1369,633901773306132834036647108770),(1370,463893304023654407),(1371,12349513891),(1372,139103322177746),(1373,1071984270167023814),(1374,1153043563149623458),(1375,1153045214430625952),(1376,99516138307731),(1377,12282405017),(1378,9445786935060587708578),(1379,9445786930109564158114),(1380,68915708509054978114191514),(1381,14430011545),(1382,136901815623861),(1383,70728949673531531723030678),(1384,2048766033420227578026672261546020),(1385,1035926876180766772),(1386,14647138180723541983236),(1387,828761849185247365),(1388,100617462030469),(1389,139104194666718),(1390,950367834143244420),(1391,990910676150042756),(1392,127558852821158),(1393,8781695141208057634985),(1394,756688860172288040),(1395,1013431976714305681),(1396,14765670469),(1397,1040457421293019305),(1398,7047444454062500708488),(1399,17593863946247),(1400,68726725304412),(1401,563009333827960868),(1402,140754200223928),(1403,2150190453584585897409895756611588),(1404,140754468716734),(1405,91812442480676),(1406,103366643876021),(1407,14647012062339038109700),(1408,495452590638030889),(1409,140754267521119),(1410,454886104902991877),(1411,1153058409375260841),(1412,16980476129),(1413,118209446625427),(1414,14429888659),(1415,1026941675413930144),(1416,8389484636),(1417,25994340335139282386731012),(1418,34088551628819),(1419,34088551653395),(1420,463901001544704022),(1421,463926292795285545),(1422,1117015317564457080),(1423,45633893752854),(1424,1139548160517742812),(1425,1153060607593251003),(1426,37480611545690227966836802),(1427,122601385640006),(1428,463924642386993193),(1429,1153060609606852828),(1430,1139547059999326328),(1431,7674638256168252801157),(1432,247725470047715335),(1433,6494033124651959435400),(1434,65288783476248604302188677),(1435,16912310332),(1436,1026941675749474464),(1437,137454457438398),(1438,9445858993754137485446),(1439,549493036112371767),(1440,68725651243067),(1441,8412706192895818137760),(1442,1117010915222388856),(1443,9150431836806961201304),(1444,184668476852469765),(1445,140754468716727),(1446,71335257473943191051116706),(1447,8389361723),(1448,13355319304),(1449,90712461066248),(1450,56628540227631),(1451,490947890089598984),(1452,2435204416456364179460),(1453,16980492510),(1454,3800276999705070731269),(1455,981897982155882520),(1456,103366240133157),(1457,116010826244260),(1458,53331616120840),(1459,16980361406),(1460,262462330902642123870004674578),(1461,1153058408301502617),(1462,269902968788186869195566759980),(1463,247720521641435143),(1464,463926291117498400),(1465,53332622934041),(1466,56631425687559),(1467,56631627227183),(1468,59380540940324),(1469,56631426277455),(1470,1026940575633997924),(1471,1153049063459520688),(1472,59380540940356),(1473,22542538801177),(1474,2435204417556077133828),(1475,454917444675936324),(1476,140754199945369),(1477,56631627014151),(1478,137454927143102),(1479,14765711556),(1480,14765711429),(1481,108312969494662),(1482,1819512527466668073),(1483,126457663250569),(1484,56631627604047),(1485,77380587579822930671272098),(1486,127008761233574),(1487,140754468438189),(1488,8523224525002509721750),(1489,8154384208672582598789),(1490,15101255833),(1491,30239791374368),(1492,932341890627543180),(1493,16980345020),(1494,619041958920279965994392674471),(1495,1044962122311065775),(1496,981902380337037398),(1497,1004422578034016342),(1498,563005485335814212),(1499,53332488593440),(1500,43985028849689),(1501,68723436609568),(1502,130857119236286),(1503,9335106465667910901922),(1504,122060220711062),(1505,55530034888709),(1506,56631627382820),(1507,463901000940683272),(1508,125358822801540),(1509,47833453633555),(1510,113809185407112),(1511,1153060608197230779),(1512,463901001544548359),(1513,633901773896631307477961785506),(1514,118761349234696),(1515,118209849516210),(1516,121502545199136),(1517,1126021966526472382),(1518,8634103167071704154309),(1519,8634103167072375292110),(1520,136904701624417),(1521,9445804950009457393862),(1522,68726255534157),(1523,1153043562142990498),(1524,9445786930110570864802),(1525,30239724216352),(1526,53332622827552),(1527,16711909591),(1528,16711868509),(1529,16712007895),(1530,17181794526),(1531,138001058799780),(1532,999917328869679127),(1533,8523368657784918950023),(1534,68726725247067),(1535,68722698330144),(1536,66800752511110365427318916),(1537,70126220951332925597876358),(1538,423386197889835030),(1539,14646949005897947717653),(1540,53332622385169),(1541,423386197889835033),(1542,2535563673064743729522496907083842),(1543,17181941965),(1544,936844940499099788),(1545,1013428675763445910),(1546,52232171675716),(1547,17181917359),(1548,56630218186820),(1549,56631359037508),(1550,463924644199129120),(1551,144296838723706290810476723457673614475268),(1552,56631426162767),(1553,131404995559591),(1554,7969822190145161535621),(1555,65289927250955564112724118),(1556,8486475169637499846790),(1557,56630687506451),(1558,6198795142532256833576),(1559,1049447026616762533),(1560,972878685320454279),(1561,8560320682280388829348),(1562,8412544059460740776068),(1563,7674638263316085088392),(1564,14765744324),(1565,463922444504711206),(1566,1044961022799421613),(1567,140754200355000),(1568,1062977070912282788),(1569,139104932896952),(1570,16711983288),(1571,6789122479188201316485),(1572,139104932520105),(1573,6457112614906776092808),(1574,450660955346235410771977764998),(1575,824251100920053800),(1576,2150168177918503742550628370685956),(1577,15101296855),(1578,16711950520),(1579,1035925232349929606),(1580,57128128270896396512624776),(1581,436899747497435168),(1582,563003285842878496),(1583,68725651120160),(1584,75264081708555524902273188),(1585,2072751),(1586,128106796458149),(1587,60480052543575),(1588,887312493034512518),(1589,53327991848980),(1590,8117513251720393040006),(1591,999917878961823879),(1592,140754199969945),(1593,633901773896631326170330546338),(1594,140752388079791),(1595,9445732869321916678294),(1596,170161456337575601869779096912309474443270),(1597,123709823795353),(1598,855785096552431769),(1599,563017029805056045),(1600,8560068465856640852101),(1601,9445804950007712161961),(1603,60480052568151),(1604,140754267463902),(1605,548872),(1606,5839020054),(1607,129208187412615),(1608,1153051262548844593),(1609,1153052361591742654),(1610,140752589545662),(1611,563000534513369133),(1612,55529833930793),(1613,391858251249369095),(1614,1040455772629680294),(1615,14764630085),(1616,125908847050885),(1617,990843600907141190),(1618,972895731106570390),(1619,109407715909654),(1620,140753462108350),(1621,17181565118),(1622,391843405828882440),(1623,999917878962176135),(1624,139103389237426),(1625,828755250437603473),(1626,139104932839614),(1627,14497235149),(1628,828762948495523990),(1629,130298906689572),(1630,1040450275608510671),(1631,34087612186641),(1632,131398552535110),(1633,140750239948895),(1634,1153060607593193645),(1635,123709555318980),(1636,10846928735012546469897),(1637,1153051262549876912),(1638,16712007905),(1639,999917878962151559),(1640,136904097587335),(1641,8560050449808729710601),(1642,999917328870719623),(1643,136904768757975),(1644,7969961829224420794503),(1645,1153045214564942040),(1646,6308945987),(1647,71335183677961894706487477),(1648,391847256133115929),(1649,1135006622168350774),(1650,391843406298685448),(1651,69218973049151613246545970),(1652,423386199231766547),(1653,118757524570247),(1654,14314894102872073764880),(1655,16711614633),(1656,8191322758109539254407),(1657,16980304025),(1658,8781650096413811916950),(1659,14765719699),(1660,1013430877135978650),(1661,32040076422541273222185026),(1662,999919528296767623),(1663,1121523315305283753),(1664,56630687973398),(1665,120960775225414),(1666,47832447107091),(1667,7674768869354546274440),(1668,923334691372802184),(1669,10773348927599706152964),(1670,14315123789751604518916),(1671,1126026915335356591),(1672,67706598095883976588689504),(1673,1008890439305035872),(1674,981897982155816976),(1675,1013428127752831126),(1676,68727664771117),(1677,32988368936977),(1678,139103322226871),(1679,15235514564),(1680,53332622811168),(1681,2150175605558518084890695901233196),(1682,119305065381912),(1683,136903760986136),(1684,252559716987521837668862312452),(1685,9297992271997732044824),(1686,262463237744553761983627837444),(1687,17115798285296357108853676720672382980),(1688,1652857348336697348),(1689,71939646596753318401589398),(1690,8412679160296561352741),(1691,1134986279256858705),(1692,1071984268623061157),(1693,2028404386586195586886435954900998),(1694,262460819745340580137078677510),(1695,9187550527476676395062),(1696,1008926177124515936),(1697,262470492037476332790507159556),(1698,1139532215585275928),(1699,14905446626106859135008),(1700,53332153065540),(1701,495452587550883862),(1702,454892702778335252),(1703,2535563674273558801107693089439788),(1704,8560118009301034123397),(1705,130306893258912),(1706,32040076413534073967444034),(1707,454896551270432813),(1708,119687567288493311217205314),(1709,616564868735153834017265303702),(1710,8449433044008532385925),(1711,75566645430057780043415714),(1712,1071983720074371111),(1713,454892702644117512),(1714,140754468823228),(1715,1071983720075411495),(1716,117661570228361),(1717,1071983720276967590),(1718,391843406902665236),(1719,1040453574143393927),(1720,463904850171043881),(1721,140753260478588),(1722,1058430035206226052),(1723,1058446528014901380),(1724,463901001410486280),(1725,8670825499739706146870),(1726,140754468831457),(1727,463901001746030614),(1728,3800421122591875735577),(1729,3800452665381587591193),(1730,26391030824985),(1731,129207046168757),(1733,88512363937800),(1734,1126029664986824828),(1735,1058444875256897573),(1736,3210048751038498021398),(1737,140754468823260),(1738,581901942987785936068308967461),(1739,549493036447842323),(1740,1031414484353220741),(1741,1062975421308764293),(1742,423386199232012307),(1743,26391030841361),(1744,819750800968704151),(1745,15772041299),(1746,1058473471284486312),(1749,15772082271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a617e83511869 0x20c412181d7108e 0xe646b94c85913e 0x240c2754d73871e) (w 0x35cc188866f05ea 0xca44398a69108e 0x1c45348d8f0fd2 0x27ac0078041190a)) (q (w 0x20c4168844b07fa 0x29a63f48889113e 0x29a42f182031099 0x181c21c84cb0fd2) (w 0x195441882d10c12 0x10e66d285e5113e 0xbc40eb8d730621 0xff458184e68997))) (q (q (w 0x213644486070c16 0x181c30587810da9 0x29a66d2865505a2 0x18448784bd1099) (w 0x2a0c24e8203040a 0x2642c283330ec2 0x2254177852b0192 0x2b040b7816b1112)) (q (w 0x63c2bb856b1592 0x6342a8817d0312 0x182c36a86d30762 0xbb443985fb0c0e) (w 0x359445983930736 0x132c4238a69071e 0x179444f843910b6 0xa0c13f8da50caa)))) (q (q (q (w 0x27ac52b40c99062 0x9840a4810f0226 0xa1440b827f049e 0x63e06486090896) (w 0x238421ccc8f13d5 0x1fa4044818f0bb6 0x6740d281a30f96 0x324304844b0c0e)) (q (w 0x1b6c1d889ac831f 0x22540c786070c16 0x227c47f85ba831f 0x182430282850506) (w 0x18243038ae28997 0xf441c78326909b 0x182c36d83b111ff 0x91412682d10c0e))) (q (q (w 0x2c7c4f049ad8192 0x26b42ee4a6981fa 0x22ca4d6c6090c0e 0xf441c783990a8e) (w 0xb4430285478c16 0x182c1d886da9583 0x2b044234ae38c0e 0x63e571818f135a)) (q (w 0x181430583991b19 0xc9c42349ad871e 0xe3c1308259135a 0xb44064818f07a2) (w 0x17b4064418f95c6 0x1824303805f0bba 0x27ac2bb818e84b3 0x295a0c7c44b04b2))))) (q (q (q (q (w 0x1824142881704fe 0x96412785da84b3 0x63c06486090c0e 0x63e1cb8d568193) (w 0xc92127c35518f9 0x9661c7832104aa 0x1dd42ab857f1a9d 0x13a433884090a42)) (q (w 0x84437b84bf09d6 0x1d042cd8873066e 0x17ec39e878b04f6 0x404198886884f7) (w 0xecc0ee81df04f6 0xf441eb83110626 0x2d5416888730bf6 0x9ee06488a705e2))) (q (q (w 0xc4417782f11af5 0xec42dd81cf04aa 0x182430289ad07a2 0xed4487477585a2) (w 0x181c3058b8c9583 0x158c36d4b038762 0xf425c6c6070c16 0x31f616889ad1606)) (q (w 0x32161d8856b0db5 0x18142a386070c16 0x26b41e8454785a2 0x93c3f44d5785a2) (w 0xf5c13d81a310b6 0x22546ab83b1135a 0x227c63e88890a8e 0x1d8213dc2d10eea)))) (q (q (q (w 0x9ac087810903da 0x6943e58089078e 0x151e168835b07ae 0x22542a387f30fd1) (w 0x182c36d82d10ad6 0x1e0413d88470c0e 0xbf41a2454785a2 0x1e060798d008eeb)) (q (w 0xd3c17e83491b46 0x31f644480c9114e 0x4d26abc40314d1 0xecc1e48741180e) (w 0xd6c3f480fd066a 0x17ec0e7829104d6 0x2252603c8470466 0x1b6c2a8856b0b12))) (q (q (w 0x181c30583b10792 0x1fa41ad81489acb 0xcd40ce80f301fa 0x96417782d107aa) (w 0x22242a38c7d10b6 0xc9a6b9c27b108e 0x1dba6bdc25f04ae 0x359414a873d1842)) (q (w 0x301c6b985ad0766 0xbbc5aa8c671af6 0xe3c63e885b04b2 0x166c2fd88890a8e) (w 0x229c13d88470996 0xa542d642598192 0x44c0a445478522 0x1b9c44a4c0786b6)))))) (q (q (q (q (q (w 0x301c3f481a318fb 0x674423857717ea 0x9ec1688b0307aa 0x2c0c47f4c0784b2) (w 0x964603825f04ae 0x95e168827b108e 0x966303860b0e3d 0x1d1a127c3c3049d)) (q (w 0x2bda12fc391072e 0xf5213dc2f305ea 0x754188471f8346 0xbf44d6884691ff) (w 0x35ce079834c980f 0xf5409c8c070762 0xb440d1807907ae 0xd2a6bdc2571062))) (q (q (w 0x211a6c4c8311b2a 0xd441778c070622 0x4446c4834b069a 0x95c6bd87e90786) (w 0x1bd42018104980f 0xccc33682f90b96 0x229c43983b10672 0x30ea082c85b0192)) (q (w 0x15dc4444c3b8806 0x41436d85511876 0x904035807100f2 0x182c603885b0416) (w 0x229c41882d10c0e 0xbb432c88950192 0x95e141827f04ae 0xbb620581011509)))) (q (q (q (w 0x41232cc3c30da9 0x82c6bc806b00e2 0x229c16883c310b6 0x82c61d41058192) (w 0x181c30586d4980f 0xec438f81049af7 0x1f2a082c2d11af6 0xec41ea81a505d6)) (q (w 0x41441882d11af6 0x32ce0848cb2820b 0x41612b86550209 0x35ee0f0872b0e81) (w 0x32a212bc65504ad 0x36363038d898762 0x1b4a6c7c66f09cd 0x225412b8d958ad6))) (q (q (w 0x416303860b020a 0x95e27e8b970295 0x8c25cbc05f19b1 0x140c47d8c6f0686) (w 0x3241418563171a 0x2eb21a1c4c3020a 0x2e5c118841b0aee 0x112c14186070c16)) (q (w 0x2e3626180c9020a 0x1fa40d18b0307a9 0xd0c44a8b8d0a0e 0x253442d434385a2) (w 0x181c3058dab0db6 0x19b42a881050406 0x4141018c3b0b96 0x222406488a70806))))) (q (q (q (q (w 0x1d1c3d340c98686 0x106a1a1c631020b 0xc3c1eb494d80be 0x2e5e1ac8c70971b) (w 0x181430380c90cb5 0x31be0eb8b78975b 0x3366303860b1b29 0x1b6a5d6c6e31759)) (q (w 0x1bf439c4d95941a 0x19ac6334da59552 0x17dc5d64da7916e 0x19bc45b4da99062) (w 0xf0c58d885a9b5b 0x36a4303860b0daa 0x229c44485f1113e 0x36a657a8bad0bd6))) (q (q (w 0x36be0ec83f10b5d 0x27526d4c6e31b51 0x1b9466c49d58aa2 0x211c6b8885a99b3) (w 0x126c4ea8bf49b63 0x1a1406486050cbe 0x27565d686071b52 0x27564ea8cd91129)) (q (w 0x1fa41ac835f1b61 0x17ac41888a713aa 0x1a1436a83b10bee 0x181c3058bad1b52) (w 0x2eb602c841a93ab 0x96421584031111 0x11143e584b900ea 0x338212cc49b0896)))) (q (q (q (w 0x39c60f4cd98762 0xe3c1894da981d2 0x36ce29685849b63 0x297a5a8c07916a1) (w 0x15642d54db58406 0x39c6a145598b5e 0x36e617983109b6f 0x36526ddc2f70665)) (q (w 0x3656303860b0732 0x9464ea82511111 0x137420185151a05 0x211c26585a104a2) (w 0x16242a8852b1b2a 0x27540d1858b0af6 0xb45c24d038fd2 0x36fe21684071b7b))) (q (q (w 0x1e44cd81390276 0x15446ca8d031062 0x181c32e849b0b12 0x68c06488730c0a) (w 0x302416e4d038fd2 0x36543a985510e96 0x2f9460e8d4f0a5a 0x17cc44f859b0e62)) (q (w 0xac443985fb0466 0x68c1cc83d707a6 0x15446ca4d4f8fd2 0x36563f481a30b12) (w 0x10a4380876907e5 0x2c0c444840301f6 0x4ec06e8d950946 0x1e42d089ef0272))))))) (q (q (q (q (q (q (w 0xf4c6a788310bf2 0x170c0d188730732 0x1d4a6a7c9d50fd2 0xadc318879d18ba) (w 0x30741288ab1190e 0x17cc44f859b17ca 0x211c0d188730bf6 0x21cc6df899a84a3)) (q (w 0x2d7442d4d9580f2 0x1ddc3898d8701e2 0x211c43985fb0a5a 0x1a5c3cc843696bb) (w 0xf54169890f0e8e 0x2d3c2a886db0762 0x182c5ae858718be 0x2d7643985fb0c0e))) (q (q (w 0xbf46d58da3116d 0x2d7444480fd10b6 0x3746ca84a3093a 0x1e42d081390276) (w 0x211c12888310bf2 0x68c2e18d031a9e 0x2ce2128c9d50fd2 0x14ac26581ab0b42)) (q (w 0x257c2c5838f108e 0x27ac1018b0307a6 0x177424d84b910b6 0x16c442685db191e) (w 0x112c22286070bda 0x15ec06486090c0a 0x126c5a844cb8346 0x1814303865d0bb6)))) (q (q (q (w 0x1d6a2d8c0c90c12 0xcc418882d705e6 0x75c1eb83d3055e 0x4e42fd8399140e) (w 0x2c145ac484d80f2 0xf0c6d589e30406 0x3f407d885b05fa 0x227c4268847020e)) (q (w 0x4ec06e85b10bca 0x132c41880790272 0x181c0d18251114e 0x9463f488730c12) (w 0x132e2b285030b1d 0x34b22d8cb8b0df9 0x150c26547318e62 0x1e4e37d87928997))) (q (q (w 0x2e52426c2f51625 0xb5c12149d58dfa 0x1dfc25449e383a6 0x9461288c7c8953) (w 0x9023bfc3b11321 0x2892581caf7172a 0x2c1626383050236 0x2ce6106840b155d)) (q (w 0x67c44a84b70f95 0x36341ea4b518346 0x2d4425b87cb05b6 0x32430286070cbe) (w 0x14bc23e877696bb 0x22542c585890a5a 0x37401686f716ba 0x10b409c813b0096))))) (q (q (q (q (w 0x21cc2fd899b00f2 0x181c32f8b510936 0x9625aec0c90c0a 0x20c42f688a7096e) (w 0x32432d865f16ba 0x2fd212cc6050c0e 0x96444a85890aa2 0x94432f849b16a2)) (q (w 0x1fa406486050c0e 0x10b422c858a84a3 0x1b7c45942598946 0x35f44594b5d84a2) (w 0x31f63028b5d04a2 0x22542c5852b1b25 0x197c24d8b5118fa 0x324302860716ba))) (q (q (w 0x94612888b30fd2 0x162a3f4c3ab1175 0x22ee25183ed170e 0x1bc03486f50e95) (w 0x150c26c4b5185ba 0x1d0410486f696bb 0x31f63028b08970f 0x1aca571c55115c5)) (q (w 0x1c02681c6970a32 0x13526a7c0f701f6 0xe5435a4d878a2a 0xd3c45f4d8d8d32) (w 0x364e09288f0917f 0x229a6cac05d13d5 0x182c32c4da39192 0x1146c846598c0e)))) (q (q (q (w 0x1cca6dfc0fd008e 0x11dc60a4dc18e7a 0x8526e1c3eb182b 0x28ec0cc4dc19b82) (w 0x40401386f69b8b 0x371e682823d0482 0x9426e4c51104a1 0x372444a4dcb8362)) (q (w 0x373e03e8cea9b9b 0x55401d80a90ec2 0x150c26d816f02e6 0x17326e8c25104fe) (w 0x12dc2ea4dd38406 0x8bc16d87cb0dce 0xa0c03180530482 0x20c410180c90c0a))) (q (q (w 0x9440a783490bab 0x35dc0db8a6c9bab 0xbf412883511baa 0x80c55888a69bab) (w 0x5426ebc3491742 0x375c6bb8087036e 0xbf46ea830d113e 0x227a6bbc25106a2)) (q (w 0x2ac411f842914ba 0x178c453820b0806 0x181422586071ad2 0x297603184dd0c12) (w 0x20c46bb885b0baa 0x17566e582510296 0x178a6b4c54309b5 0x182422586071b2a)))))) (q (q (q (q (q (w 0x82c64283389b2b 0x181c3058d95114e 0x17546d080f309ba 0x35dc42d82831062) (w 0x1d822eac8951b92 0x30c40a88087135e 0x37246e585d506b6 0x37422eac89504a2)) (q (w 0x9fc63e83af1b96 0x37342ea8895050a 0x222447082508bab 0xc422eac5d51113) (w 0x19942e448958516 0x321603b842a98fb 0x363c46c84051205 0x20ec18883f105ea))) (q (q (w 0x944095887303ae 0x240a46ccdab0652 0x83433784bf11fe 0x21cc45b88c91876) (w 0x36ac19482510256 0x179421c85da91ff 0x236444f88ff114e 0x20c436f88b30732)) (q (w 0x2b0c42386590c12 0x94426e844b0c0e 0x30ec101824e8873 0x182421c891f114e) (w 0x522127cdab04a2 0x182c3f44439810e 0x295a32cc8470c0a 0x9fc1018331194e)))) (q (q (q (w 0x1fa63048285102e 0x74c44f85e50b75 0x73c01386fd0e8a 0x1d0c11e82410202) (w 0x18142fd87e91a0a 0xed41d988730c12 0x229a44fc24f10b6 0xf2c44f88d9980e)) (q (w 0x1dca44fc24f10b6 0x1624690852d093a 0x17ec44f8d470b0e 0x1754127885b10e6) (w 0x194c06b489f95c6 0x29744f5805911ff 0x181c13f8a570bba 0x18242258285102e))) (q (q (w 0x93c42d84dd0192 0x323c02b88fe84ff 0xa0c13f822d00a6 0x9fe418824f0192) (w 0x1f2c1e9819d11b2 0x216c44f83d105b6 0x1bf2142c831049e 0x3b411a82390062)) (q (w 0x1c5c1998c9b01fe 0x19a446a845b08be 0x1adc35d8b95121e 0x154c2bf8b4f1452) (w 0x4ac43985fb0aaa 0xb5c32c88b304a2 0x216c1e983d105a6 0x1c8222fc5d5049e))))) (q (q (q (q (w 0x229c48785e305ee 0x328c1fe840307fe 0x1614295852f0a5a 0x117c142865f0936) (w 0x227c1e882d705a6 0x182430285fb0c0e 0x93c42d80c910e6 0x175441886591166)) (q (w 0x117e2968d22850b 0x1b6c2a885871a42 0xec41da83c91aca 0x21cc2fd86070c16) (w 0xe4c2ea824f10b6 0x14ac0b746098736 0x2fd424d81890b0a 0x182c13f865f0daa))) (q (q (w 0x175406486050c0e 0x1f2c46c82510352 0x1754127885b034a 0x3072390c831071e) (w 0x9fc27388a70cd6 0x243c3e5865f08ea 0xb6c169849b0a5a 0xf542c485871a42)) (q (w 0x18142fd86070e42 0xe4c2ea80c910e6 0x182412881a90736 0x2d8411e47219062) (w 0x9fc453820b0666 0x6941e687cb0da6 0x93c42d86070c16 0x9440d4838f0baa)))) (q (q (q (w 0x1c842a888310c12 0x14bc5db427f9166 0xf54169890f079b 0x1c842aa855304fe) (w 0xa141c9839b0c12 0x175442388730bf6 0x9fe41886591166 0xeac65988c11ae9)) (q (w 0xa16128835b078e 0x12e2304c553121d 0x181c36f865f050a 0x324302844b088a) (w 0x8c2142c5d50af6 0x7b413782650bda 0xf1c659810f0ec2 0x6943e583c78112))) (q (q (w 0xd6c2ea80c90506 0xa0c1e3444584a2 0x326128835b0192 0x1292141ca1b0ba9) (w 0xecc48743c78a5e 0xf5c1e982b105b2 0x93c42d88730bf6 0x129616a8ba68897)) (q (w 0x112c1c9839b0e8e 0x15542a983c7087a 0x111406487cb0506 0x17ec13f82851166) (w 0x93c42d85d510e6 0x40437b40c9908e 0xa0e1d9874084ff 0xa161e8823512bd)))))))) (q (q (q (q (q (q (q (w 0x216c19887e91b45 0x1c440754445849e 0x1d0c080844b8de2 0x4ac43984451a0a) (w 0xc4c188802b04a2 0x324127885b05e2 0x40407f844a888b 0x21cc22284b9866a)) (q (w 0xc4401582510256 0x93c42d82f10626 0x111606489ad0192 0x1112176c21105d9) (w 0x4ac43984b915c6 0xc4c188802b04a2 0x324127885b05e2 0x1722064c0c9135a))) (q (q (w 0x2222127c2b50576 0x8d418840c98192 0x8d617883d112be 0x94610181cf04c9) (w 0x1116035807113a9 0x140225cc1a5197d 0x3ec09b45d580aa 0x15ac68e45fb80ce)) (q (w 0x181e08087008c0b 0x353c380840b09d5 0x15c162822e8c17 0x1ac41e186598332) (w 0x14743384721835a 0x1c862b587208a3b 0x1b623b0c56b15cd 0x18cc2b583c30dce)))) (q (q (q (w 0x1fa61e189f68f97 0x85a40bc6110d69 0x20c611f8243055e 0x1ad2423c04d047d) (w 0x342c120485b8d32 0x181441f4873847e 0xbea444c8371096 0x77418b42fb8dfa)) (q (w 0xe6c40b489f872e 0x229e5618852902f 0x177a459c39310b5 0x945a448d98456) (w 0x94015824291ff 0x1fb41a8885e935b 0x180c300867094bb 0x2d26399883095c7))) (q (q (w 0x2d860e88397062d 0x2aea5d3c0b100c1 0x36e25dbc5e50c66 0x1cec10b4bf5872a) (w 0x85e1ff8403087a 0xcb419782bd0e81 0x267c42542bd85ee 0xcbe02b822e865b)) (q (w 0x1cee0cc84970db5 0x8fa423c047108d 0x211c27580490086 0x24ee01c893a908f) (w 0x323e0e581c90689 0x1b5264dc0ff09d5 0x18cc6b54ca78c66 0x4543d74cb38b3a))))) (q (q (q (q (w 0x229e45387e0997f 0x2b6a68ec6730b71 0x17942dc4d238c82 0x2c5607f8b149acb) (w 0x35ae4208cb31085 0x35d644e8cb31149 0x35926bbc2031965 0x3241434d658b3a)) (q (w 0x1efe06487be850f 0xee24d9c0c91365 0x32437c43b98192 0x25fe064897e8df3) (w 0x264a4e3c0c9138d 0x32456249938192 0x248e0648922958b 0x2b1a1d1c0c90745))) (q (q (w 0x3245594ac78192 0x2aae0648aaa9567 0x52567c0c9159d 0x32400d40158192) (w 0x7e064801e8037 0x2f4a5dfc0c9177d 0x3245ef4bd38192 0x2fa60648be897bf)) (q (w 0x1bca5eec0c917b9 0x3245a646f38192 0x31ce0648c72969b 0x1d3a5cdc0c91735) (w 0x324256474f8192 0xb2606482c8895b 0x357a6adc0c91ab5 0x3244da4d5f8192)))) (q (q (q (w 0x3260648986936b 0x32fa4c3cb111161 0x3744814cbf8216 0x32cc4084d8f8636) (w 0x1e826cac1c9101a 0x32cc3f24da18212 0x2cfe34c8b3e9b47 0x1ec2453c8a7107d)) (q (w 0x4841a54dab802a 0x37261da87449b73 0x1ea26e5c6330bb5 0x1e826e6c015003e) (w 0xeac5d54dd1803e 0x7c00d87aa9bab 0x17b44a24dd7802a 0x7bc2f98c329bb3))) (q (q (w 0x7c00d8daa9867 0x7ac30e85ba9b57 0x17026eec5f31bb7 0x377e2f981eb0c3a) (w 0x32608883c30191 0x10ce21784330aad 0x378600a801f0f1d 0xe8c6f1c3c518e9)) (q (w 0x379e1e282869bcb 0x19dc17f89110db5 0x37ae5ba8aa89bd3 0xc426f6c3990d75) (w 0x6c6e84def8cd2 0x16a469d4dd1802a 0x34ec14583d09be3 0xe5c3a24df38622)))))) (q (q (q (q (q (w 0x37bc35b4df58722 0x37e620284ea9bef 0x343a63bc3c518ed 0x18b436c4d0f878a) (w 0x37e60808df89bf7 0x379636f8de51755 0x5fc4bf82df019d 0x37f604c816d02e6)) (q (w 0x23aa6ffc0b3019d 0x19409c48eb92fe 0xb84173828680cb 0x380e0ab82869c03) (w 0x25fc0b9816f013e 0x381e39381e29c0b 0x2aa6399859b1551 0x3502704c1550591))) (q (q (w 0x3782705c5710af2 0x6c6e64de18036 0x383615a82149b9b 0x3822707cd05162a) (w 0x4843d74e098212 0x747044e118236 0x384e22a842c9c13 0x164a70ac2930621)) (q (w 0x385e37685938956 0x386649189a3050d 0x2cac2f986191a39 0x386e15182869a3b) (w 0xc54189829103c5 0x115622a84249c3b 0x80c11085c91149 0x304a70fc6010bfe)))) (q (q (q (w 0x7142ef4c138222 0x239a710c5ef038b 0x2aaa711c84315a6 0x28c0b5487590ea) (w 0x277e0f589de9c4b 0x389e084810f10f5 0x66231bc6370bb9 0x265c1c64e298586)) (q (w 0x6944dd438d850e 0x38b607e81349c57 0x385a717c56910d5 0x15c44354e318ad2) (w 0x38d63768b2a9c67 0x38de30c85f30b75 0x1e8271cc1090f51 0xc9a71dc0870102))) (q (q (w 0x1bdc6ac4e3d938e 0xbfc0f382869c7f 0x39064e38321064e 0xfa721c20f0b91) (w 0x191436d4e458146 0x39260cf88d29c8f 0x38ba5f3cbe7158d 0x15e47194e2f8aba)) (q (w 0x36860878da09c67 0x38e2710c2211c41 0x1b2c4664e39821e 0x1b2e1108ba10696) (w 0x1b2a530ca6107c9 0xecc56046cb8bde 0x10e60d484389743 0x1e82725c2bf0461))))) (q (q (q (q (w 0x1852726c11b0242 0xef44d147938f26 0x393e255886a9347 0x165a728c3bf0699) (w 0x17d45834e538962 0x336e2b58cda8beb 0x215a72ac15902d9 0x1cd46ac4e578a66)) (q (w 0x396e1088d2c9cb3 0xa1a72ec67b0bc5 0x178a72fc2e505be 0xecc6e44e6193d6) (w 0x19041e289e89b93 0x25fc700846e9cc7 0x380466543a5874a 0x17cc30c83a5179e))) (q (q (w 0xc0c31b8286874b 0x2f3e491834d0cf6 0x38e2665c4a70855 0x37f604487f91bfa) (w 0x293a732c3570d1d 0x3732733c0fb0816 0x1b0a734c5710af2 0x73c2de4e6b92fe)) (q (w 0x18842bc8ac69cdb 0x25fc36186c11a8a 0x35163e9869d182e 0x2a6a71bc1c71c6d) (w 0x17c444d4a9b894e 0x124c57c4e6f8bd6 0xd2a249c69d0daa 0x18844914e71858e)))) (q (q (q (w 0x2dc1434e7393ee 0x39de02d85de9ceb 0x26d614389b50c6d 0x294a73cc3bd050d) (w 0x56c2944a5385c6 0xeb431d8b9a82b7 0x38cc5a543ad92fe 0x25bc14b85ba8a53)) (q (w 0x379e1de8de692df 0x52a73dc9230331 0x17946204e7d8222 0x39fe3208b9a9883) (w 0x16223dfc9230f7d 0x153c35f4e818942 0x15c46f0454f8c4a 0x296e1d88a5a8c4b))) (q (q (w 0x2872033c0670271 0x398c4bf4e838346 0x3a1e2b88dd69d0b 0x243a742ce850d85) (w 0x89c7284e8985e6 0x3a2e3208a669ca3 0xc42746c0a108e1 0x1ac1204e8f83a2)) (q (w 0x3a4e03e887a9d23 0x2f405b82cd1cc1 0x133e28384ce859b 0x38e26aec2fd1ab9) (w 0x1b844934e398222 0x29462bc8a50924f 0x132a3b0c1b30ec1 0x73471b44cb835a))))))) (q (q (q (q (q (q (w 0x240e18d89029c6f 0xe32064c3550191 0xd5c365438d938e 0x390655b8e408d97) (w 0xee21d6c6df0759 0xb141664e95956e 0xb260d482c8859b 0x383a4e1c20f1385)) (q (w 0x1b7c6a24e0f800e 0x85e20282169a8b 0x26aa6fec1ab1bf9 0x13642db8c6d001e) (w 0xc8433b86c50cfa 0x16de1d583270a9a 0x85a636c1cb1bd1 0x4446fe421787ba))) (q (q (w 0x2be46918c7287bb 0x37a61de8bd29a47 0x37f634e880d078a 0x4ea74bc4850bb5) (w 0x3a6e0cf8e9980ea 0x2e7a74ec6770699 0x268c63b828712fe 0x378c4754b9f8dbe)) (q (w 0x248c54f8e1898ef 0x398c6f489f6953f 0x386a70cc6df0d3a 0x2acc18f88fd15fa) (w 0x65218fc351154a 0x75418a4aa582b2 0xc7e17e831e9567 0x1ce039819f0271)))) (q (q (q (w 0x18e431d844f158d 0x391a70dc6dd12c6 0x21d2723c579078a 0xd4417e8d5d13a2) (w 0x20c0a548759032 0x149e293816c9d3f 0x3a8670089891369 0x2c8e1d18b23050d)) (q (w 0x3a8e0e481cd15c1 0x6c00f801507d1 0x3a9e0d1813a9d4b 0x2892754c2f50629) (w 0x77c4274a25898e 0x3a1244fc89f062e 0x3aae2a6869d0dba 0x3ab629c85491bc1))) (q (q (w 0x22be34e88af11bd 0xd22757c3911729 0x20c2758c1cb0392 0x3ac43df4eb383aa) (w 0x5fc25680d08f7f 0x2d40cc44ad82b2 0x66424380d69d63 0x17bc5834eb5816a)) (q (w 0x388402e88769d6f 0xb041434e218bde 0x14e42a48dcc9d73 0x34fc57c863f18e6) (w 0x34fe34e87f90d52 0x39a42a4861f0d7d 0x1b7434e8e631a7e 0x3aee03789ee9a7f))))) (q (q (q (q (w 0x3af62ce81f113f9 0x12b604c81ad0959 0x245a75fcdf5113d 0x245e0ef8aa107e2) (w 0x16ba550c46107f5 0x15ac6914ec18052 0x348e2a0869d0dc2 0xc4a761c2d50e3d)) (q (w 0x2b8c39e4ec585e6 0x8546948733097e 0x9c6df829106de 0xcdc6568937056a) (w 0x14178890919c2 0xf5a763c0fd0652 0x3b261cb83170516 0x65a742c54d1d09))) (q (q (w 0x15345d54e039c06 0xe5c49b4ecb871e 0xcdc02684ec9d9b 0x15347354ecf8202) (w 0x3b4616d82429cd7 0x113c00d801f07c5 0x1362769c3f907ea 0x545ee801f07ce)) (q (w 0xf4a76ac44f0036 0xfac68f4ed78346 0x327e64f84289db3 0x322e645812f1919) (w 0x385a5a4c6f51691 0x114c2144e17835a 0x19e07d80669db7 0x2722577c0fb15dd)))) (q (q (q (w 0x3b762a6869f098a 0x6f60eb81d10379 0x1b2e2f786cb160d 0x6f2583cb8d0485) (w 0x6f6194800505e2 0x39aa5c6c69d1d09 0x1a742a688af1cfe 0xd9c49a8b8c9cff)) (q (w 0x32241d8818d19c2 0x1fa434e86df13ee 0x3a162bc8a2a831b 0x1b742f58ea31719) (w 0x15246d5418d831a 0x31cc2b885791dbf 0x1b7c4fb8c89182e 0x634770c69d0fea))) (q (q (w 0x3b7e29c8ede831b 0xfec01d803701a1 0x3b9625e84e89dc7 0xc42225c31b0895) (w 0x3672773c44b0056 0x6ac7024d9d897e 0x363c25f84e89c0b 0x3742254d8f8896)) (q (w 0x6360c68d449dd3 0x39f26a2c7d31d55 0x125c0304e7d806e 0x342755c4130bc6) (w 0x4045984eeb8162 0xf9c1f18a3c9663 0x6c00a801f089e 0x165c0df88d10962)))))) (q (q (q (q (q (w 0x6fe37685110a82 0x2ba441d45978362 0x2916522883a947b 0x112a776ce970cb9) (w 0x3b9c49b4eef8056 0x112a778c2f11dcf 0xbc44a14ef3935a 0x3bde08888f69deb)) (q (w 0x27aa77cccc31875 0x7240e685e3091a 0x19ac2734efb8032 0x32162538c849dfb) (w 0x1f3277fc3bd1955 0x131433f4f0180ea 0x3c0e0e581cd089e 0x197a782c37d0cfd))) (q (q (w 0x3c1e24386210532 0x6c14383e71e09 0x167c227801f002a 0x32d44fb8cab0ae2) (w 0x386a782cc630d3a 0x31cc78184490af2 0x267c45786c31e0a 0x386e6318c0f0d3a)) (q (w 0x386a742c6391d09 0xf146394e1b8a9a 0xd846384c738d3a 0x31bc53889429e0b) (w 0x1a7c7694a7185e2 0x177a637cb2b1a3a 0x1d46654d1d92e6 0x7343c388109e13)))) (q (q (q (w 0x13641f588249e17 0x2c82412c6750c1a 0x250c33a866d1976 0x28f60eb8541147a) (w 0xe3c54488250d85 0x258a412c541147a 0x258e31c8b9b1e0e 0x322251ec55d1db9)) (q (w 0x20946f04b218aba 0x187c51e892716fa 0x6ec0df4a3d9afa 0x35f62a0899e8377) (w 0x3c1e1d885511815 0x22da786c5791bc5 0x13143b64f0f897a 0x32ac4488d410b36))) (q (q (w 0x303c4048c7313ee 0x153444788df0c1a 0x202463188ea8edb 0x14e42a48d409e23) (w 0xa1a78acc6f1e27 0x1a844ef8e0108de 0x11be2f986190ce6 0xa1a350cc870fc9)) (q (w 0x157467c837f1bc6 0x336436c49df898a 0x33e41bf82870c76 0x240267cc4c50aba) (w 0x277e2a088af13be 0x24044ef83ad1b99 0x1b624efc541181e 0x15a470b4dcd98e6))))) (q (q (q (q (w 0x385e2378c6e8ad3 0x27ea78bccc3149d 0x178a78cc20b0806 0x190e32182290826) (w 0x3c6e52783b11bf5 0x337a78ec0fd14d2 0x310c48689850ce6 0x310e2f886191656)) (q (w 0xe9640483a51e29 0xf9a55cc6751571 0x3a448b4cdf889e 0x2c8e6628b229e2b) (w 0x3c74662c55109d9 0x31cc4f44f1d81fa 0x153446f46bd8d7a 0x39e235ec7f10d7a))) (q (q (w 0x3ab446fccab1e1a 0x1af447e86c30c42 0x29c43f88c870c5a 0xec466146218d3a) (w 0x35c45358c3b0d7b 0x188441584030416 0x81c5bd86308c43 0x2ac464388b70f3a)) (q (w 0x19bc06f802d0dea 0x23f41c78943062e 0x260c64c8b790c1a 0x27a62cd81d71672) (w 0x1bfe1e186ff190d 0x2df24f4c9e91042 0x2d2c64cc5790ae2 0x303c31089e910aa)))) (q (q (q (w 0x20b43fb89428c43 0x18cc77d8b8c8fef 0x27a634e87f71912 0x27a444d8c991911) (w 0x303c34e84dd05e2 0x375c4b188fc93d3 0x32c42d684c50c1a 0x215c0eb82ef0cda)) (q (w 0x167c41688110fee 0x1bf23fbcc0f0d3a 0xbd40168b95108e 0x20ec18b866f05e6) (w 0x1dae0eb876b1286 0xf443b587e91041 0x15441d88cdd100e 0x1a743fb8c8913ee))) (q (q (w 0x21523b5c62113d2 0x1dac406889b1cfe 0x207a310c62113d2 0x378c6f4476b9232) (w 0x2c6c3b547e98db2 0x1fde2bc8e868ed7 0x14e45e98eff1bad 0x210c3fb8de51bc6)) (q (w 0x201e607869d1022 0x18cc77d8e191dc1 0x1dac4b1c8071912 0x37923b5c69d09ba) (w 0x32ac5be85390ae2 0x1dac40688411bfa 0x1bfc41b476b981e 0x2e6c73487e88dff))))))))) (q (q (q (q (q (q (q (q (w 0x321a3f4c40d0d3a 0x1fa63f489e98c5a 0x1fe45a585791e05 0x303c34e86ff0fd2) (w 0x13744b186210ed6 0x2df237fc6210d3a 0x145449188d10926 0x2154420831f081a)) (q (w 0x18843b586ff101a 0xc7e34084dd181e 0x37a2206c0771da1 0x188634e8cab1e1a) (w 0x3a7237fc59b1839 0x15344cf476b8406 0xb8c143431f863e 0x258e6ce844a8fd3))) (q (q (w 0xee25e9c9190319 0xc7a1dcc3510222 0x32c62bd831f8dbe 0x522661c54d1ba9) (w 0x1b46a74dd580fa 0x33746ce86069baf 0x37a60ec823c8c0f 0x13aa036c06d13dd)) (q (w 0x37ac2764dfd897e 0x39e645b84030cd6 0x702743c01b07cd 0x19ac25e8c670bfe) (w 0x3ab661d88b7041e 0x3b46361838f1dcd 0x398c7708ea31645 0x3b42403c8070bda)))) (q (q (q (w 0x4ac2a6869d05e2 0x1b7c1788ecf1b3a 0x398e24e8eac9647 0x100c6518ead8946) (w 0xc6c658854d100e 0x201e36f8b230256 0x12f4399877b0385 0xeb23bdc8b71cf2)) (q (w 0xec44fb88571022 0x1a74361838f07a6 0x32c411986a90ef6 0x161c2958589100e) (w 0xf745cf4b238dbe 0x32606487bb1cd2 0x7243fc8e390d61 0x22bc06481cb0026))) (q (q (w 0x69436f8c0f0a9a 0x201c6588b23033a 0xf764fb88a48193 0x2252403c3ad1755) (w 0x9fa44ac2dd1216 0x3b7476a427f81fe 0xe3c1e983b11956 0x242e36f8c0f1756)) (q (w 0x2292591c0c90aa2 0x2c8a5cfc5ff190e 0xecc6e04b238a9a 0x39e646e8337076a) (w 0x3b463a982b70edd 0x3b765cf8c871562 0xe3c2c58c9107ad 0x267c36f8a8f0a56))))) (q (q (q (q (w 0x32462f986190d3a 0xfca591cb231962 0x3b8621584250052 0x2d2c6f187f91cd5) (w 0x15445a5c69d0dbe 0x1d946ac4ee78192 0x20447354eff9dc2 0x1bdc13f8dfc9e3f)) (q (w 0x10941f883ed1ab2 0x27e2790c40305da 0x326a4fccdf9008a 0xbb42258c9b897e) (w 0x326c37a4f238806 0x3472382c07b0e0a 0x3c7a64dc3fd09ca 0x1a7436f8c891bc6))) (q (q (w 0x10ac01487049a3b 0xc6c20182ed084a 0x8cc0d28d1d0e0b 0x16042a8812b1962) (w 0x178a064c0c91646 0x3247734b238ce6 0x34762018f1c8193 0x3b9e07480e70e01)) (q (w 0x162419480051cc5 0x6343f28e639a42 0x242a78fc0c90616 0x15442a68cb11922) (w 0x1b7c63b490b9e3e 0x13a425e81c29923 0x293a0e1c5890b0e 0x70c2aa84030c62)))) (q (q (q (w 0x1bd4378879d0f06 0x39c1da8dbf1a52 0x338409c833701d2 0x1aa448580fd18d6) (w 0xca40028cb10466 0x3ab438241c385e2 0x32c41198329000a 0x70c0d187e5034a)) (q (w 0x1e0e064830b031a 0x1f943c185810e09 0x6340e181a3034a 0x32465882330616) (w 0x398c70c87e48387 0x70c06487d70fa6 0x3794310853c8f07 0x15443e986df181e))) (q (q (w 0x70c06487d70f06 0x146ce8b588a7b 0x39aa310c0250652 0x1b7c6f189190fea) (w 0x36fc31085510d3a 0x14f407e8c6b0272 0x330c3eb453d8386 0x3240e1853d0346)) (q (w 0x1f643e988068387 0x137c2e3453d8386 0x153429e46218cd6 0x18b4633453d8192) (w 0x19fc00a8e868f07 0x3c0c143837d0ae2 0x2be436a84930c76 0x167c76b8a230762)))))) (q (q (q (q (q (w 0x2eac4cf88af071e 0x3240c686df181e 0x1dea403c69d0a7a 0x70c65882330d52) (w 0x3b023bdc5870b12 0x201a485c9ef03be 0x70c42b85870a56 0x326064818d0ef6)) (q (w 0x1dee2a985550ead 0x3242a881c31695 0x18844d485ca8193 0x188674483128387) (w 0x14f40d18cc30191 0x14f60c687e48193 0x214c4478967107d 0x201e44988911052))) (q (q (w 0x210c4b3cb1b1081 0x1f8a511c81f106e 0x2be637687d5104a 0x2d2e4168d1d1041) (w 0x209444d8d8110a9 0x288c2cb8af91696 0x201e06488070dda 0xc7c412c6ed1231)) (q (w 0x38c47694807900e 0xc7c6be88069447 0x2be620189a6900f 0x28f25a5c4bf1205) (w 0x32435488890dda 0x201e18f88070652 0x1a7c26c85691da5 0x15044038e350cea)))) (q (q (q (w 0xc7c3768919063e 0x15a61c78938863f 0x272a403c1a707ad 0x4841a64889898a) (w 0x272e5698f1c9273 0x1db251ecb1f1a01 0x23223b6c6df0192 0x9fc5e84b1f8aa2)) (q (w 0xecc6e487410dfa 0x330e2cb876c9963 0x15ac6e6862d0d41 0x1f4c3f185410dc2) (w 0x3c0a350c76d1986 0x3c423b6c69d181e 0x330e06486df0a9a 0x2e7c6158f15183d))) (q (q (w 0x1a844a782f1031e 0x272e41289ca973f 0x330c37683b3173e 0x2e7e350859b049e) (w 0x277a6bec6050ff1 0x35f44efc6ed124e 0x272a5cfccc3173e 0x1a8466186ed19c2)) (q (w 0x1db44ef49cb973e 0x330c37689271396 0x2df467c89de8edb 0x303c48088af1082) (w 0x249c3b6880d104a 0x1a8466186ed0a82 0x1db60378bc28d43 0x33a2480c02d0851))))) (q (q (q (q (w 0x30ac6d249cb897e 0x183458449df8806 0x150470b8e349613 0x1b7c1d28b9f9c6e) (w 0xc7e18f86a10192 0xe9652783310b99 0x2e7a350c66518cd 0x1bc2144b9f8dda)) (q (w 0x33ec3c586f507de 0x12f42ff84810aae 0x27840028a4f09da 0x100c19480fd05da) (w 0x15ac64843ef9856 0xc7c44885411022 0x28242ee40c98192 0x155e68f831f8bb6))) (q (q (w 0x330c06485970319 0xc2064ccc3104a 0x8ac49c403183b2 0x8841a787748f17) (w 0x209653c84288eeb 0x22a2504c1f91b35 0x330e45088331636 0x1b746614ce98192)) (q (w 0x14a660785289987 0x1ba470d4cf98192 0x330c70d8ce89afb 0x33e442e4cc38192) (w 0x330e6618e1b0192 0x330a674c4a30855 0x20645c64cc38dbe 0x2e3636f8cc30192)))) (q (q (q (w 0x1e467cc1a30271 0x1e40d18ce49b03 0x17ac4f88bd29b37 0x2e366618b8d0dd2) (w 0x33925e9c5a90485 0xe441884cc380f2 0x34a439981df0e7a 0xcd4080818f042a)) (q (w 0x3696178895f162a 0x1e40838d77047d 0x20bc5a387e7039e 0x14ac42287750136) (w 0x2cdc4c38971071e 0x180c2fe83dd1162 0xf7634088a5110e 0x22746ba833d136d))) (q (q (w 0x2c44422852b13b2 0x1b64458892312e2 0x17f431986e715b6 0x158c4528603102a) (w 0x224c1e183dc867b 0xcf642c8887067a 0x5400d801f1801 0x135465b856d09fa)) (q (w 0x26c451a84c30a0a 0x14ec65e8bdc87bb 0x135c26a8cb707f2 0x1e343bac4c30a0a) (w 0x221c1ee811f024e 0x17ac4ab4c0190b2 0x300419e88ac997b 0x49447d433d914a))))))) (q (q (q (q (q (q (w 0x18042ff85c69803 0x13be277892c9aeb 0x24b6443812510b1 0x26de40a89b71555) (w 0x180c2fe89711161 0x189c4bf86c09557 0x140449183c10d9a 0xff410184ef0696)) (q (w 0x2aac34e85c70b92 0x17fc40a89b7108a 0x387c47b44ef8c02 0x17f45bc81d7105e) (w 0x36d41a4462790b2 0x2274313884505fa 0x21642ff892d09de 0x309a277c887067a))) (q (q (w 0x171c2e483fd0406 0x13bc09286010bfe 0x13be19e888710b2 0x189e2fe860312e1) (w 0x68c4918d730271 0xc9441781f500f2 0x2aac42282fd069e 0x276444e85c90406)) (q (w 0x261c35a852b071e 0x180c40a85fd1162 0x221c27786010bfe 0x2eaa277c33d10b2) (w 0x2272360c38f0a56 0x107c36f8b81151e 0x1a742fe86c10b16 0xe3c30085ff0b8e)))) (q (q (q (w 0x1b0619e87e709de 0x107c5958b811139 0x15442c385890a56 0xf4c1d886df16ce) (w 0x17fc2fe85c70d82 0xcf4277869d0c02 0xcf63f381a30fce 0x224a20fc50309f1)) (q (w 0x13d460044ef91e2 0x130c20f44f589e6 0x21642b184f5083f 0x221c19e889309de) (w 0xcf42bb84ce867b 0x172219ec88710b2 0x2aea277c6010bfe 0x17fc47344f58c6a))) (q (q (w 0x1b061028b868c03 0x1852366c6ef1131 0x11dc77e492d88b6 0xba414349b79842) (w 0x13f42ba841a9577 0x1b0457f8336970f 0x300617880e701d2 0x241424a804f017d)) (q (w 0x8b2027c13f032a 0x309e2ee85db00be 0x35ce09c8bf90855 0x10c03782f11099) (w 0x213609a813b0626 0x36d60e581cd0cfd 0x20126e6c05f0699 0xabc1214de58192))))) (q (q (q (q (w 0x385e0eb8079140e 0x197a2e8c5d10b3d 0x19e42f14e19891e 0x222629d88889c3f) (w 0x38c631f840f0bb5 0x38d609c80250269 0x102e108840b13f5 0x68c5ffc2d717fd)) (q (w 0x15541e3843c9cc7 0xe4c16a87471816 0x31741e983d50736 0x317c5a787409d0f) (w 0x16742f385da9d13 0x2edc02f8cb29d5b 0x3a3e1ce8e8e9d83 0x363a77ec67d196d))) (q (q (w 0x14b421e496392c6 0x11402385ca9b1f 0xf52788cb8b0272 0x114696471b8e36) (w 0xce471a813905ee 0x3c5658b871b066a 0x3c761f283e709f1 0x1e8a78fc52b171d)) (q (w 0x17dc3f74f2591c2 0x3ca65f2890e9e4f 0x3a52795c19f0715 0x248a796c13901e6) (w 0x209a6a8cd5105ce 0x15b46d54f2f820e 0x32441e4f318ae6 0x3cd61cc89429e67)))) (q (q (q (w 0x130c6da4f3785e2 0x31c63718c709e73 0xd643c78b1b0f51 0x23844028c7106c2) (w 0x3cee00e80130032 0x3cec40885eb0389 0x206447081cd0392 0x17c45174f3b8032)) (q (w 0x206479d880d145f 0x100c77c85cc9e77 0x3cf629786b29df3 0x3ce279fcf3b0fa5) (w 0x640e24f398d3a 0x23840e2c1cd0392 0xc943fa4f419022 0x71c0e5838f0732))) (q (q (w 0x243c5f28d949e87 0x28143d48333055e 0x1b6c1d883d1051e 0x19a434a86650d2e) (w 0x1ffc5a786b70d76 0x74064881d102a 0x139a7a2c0130032 0x11527a3c4bd0a32)) (q (w 0x17b43f8445588b2 0x20543ff8773172a 0x15fc2c18ca29e93 0x183432f86e71012) (w 0xf4c1688f4910b6 0x11542958f4307a2 0x20442f183fd1e8e 0x32440e81c9039a)))))) (q (q (q (q (q (w 0x1ea408886b09e97 0x72c00e83b31e9b 0x3d3e0e480190026 0x3cc276857f19f5) (w 0x11cc40a87ff1462 0xec47a78f4907ae 0x3d147a384551e96 0xff424684850922)) (q (w 0x20440e681c90bc6 0x11cc064881d1e86 0x7244028e611e82 0x3d0600c8811039a) (w 0x3d0256dc56315b5 0x3d06408863311c2 0x1aea781c6a31e05 0x16ea7a2c4db0a56))) (q (q (w 0x1fc27a4c1cd038e 0x10ac031823904d2 0x71c168865d0936 0xcc446442398392) (w 0x1d6431883b716f6 0x3d3c3a3873d0f4e 0x1834308823907a2 0x166c7a18403102a)) (q (w 0x321c55882b70c5a 0x37aa11cc0c9103a 0x1ddc39c81d304fe 0x139c2408773121e) (w 0xfc433386971a02 0x2e0435a885b0b5a 0x2ac45f282b70472 0x20543ff859b190e)))) (q (q (q (w 0x32440e8f430806 0x319c76885ca8473 0x199434b84551842 0xfac35a86bb084a) (w 0x20347a485bd0c1a 0x1ffc0e681c70472 0x20747a18403102a 0x12040e042398192)) (q (w 0x319c2e584e7056e 0x1994333869708aa 0x20543ff86b50d76 0x1d66064881d0806) (w 0x17cc3c7820b1e99 0x203411c81c90396 0x4c3e98f3f1e82 0x12a2768c01d0032))) (q (q (w 0x139c03b8f470afa 0x1994335878f0d6e 0x26dc76885cb0be6 0xfac212842908ae) (w 0x20343ac860d0b7e 0x20543ff81cd038e 0x32440e8f430806 0x7479f8f410472)) (q (w 0x12a63e980190026 0x1d6635b8f471db9 0x1d642e186971db9 0x100c2e187ff136e) (w 0x20742cd8be51e86 0xd6c19147598192 0x3c8a768c1c70396 0x1ec444f84250052))))) (q (q (q (q (w 0x10ac02285f91da2 0x170c34085a10eb2 0x3d0c40a84030472 0x321c55882b70ffe) (w 0x20743e98f410952 0x64009801d0192 0x12fc37a4f239e7e 0x3324697873309d6)) (q (w 0x3b443d8889f1e46 0x10ac2128029008a 0x17e415b82330eb2 0x16842cd8c871562) (w 0x100c7a182390952 0x20543ff80c9103a 0x1a0400c8013003a 0x3cfc3e98f410b86))) (q (q (w 0x4645c384ce8473 0x3d12254c5070986 0x30623acc3eb0b52 0x1a546da4b879842) (w 0x747924c198d6e 0x243a664c0190026 0x1b7c5474d2f85ee 0x18642df4a8f8d3a)) (q (w 0x33d20e6c1cd038e 0x125e0cc8491092e 0x8e63e982391991 0x107a3e9c3eb1189) (w 0x106c28048c58836 0x1b5c36c86750c72 0x33d6242841a9993 0x3246dacf390f45)))) (q (q (q (w 0x6400e80131da3 0x3b46768881c9e47 0x3c0e22484431e05 0x26525fec52d17f9) (w 0x39c6964f258762 0x3a3c104839501d2 0x385c50389751a9a 0x1e40eb88150ffe)) (q (w 0x118c2c847ff85e2 0x2ade55b87f4902b 0x336a79cc56b0b19 0x1b942878cdb8a86) (w 0x11242ad88c49e7f 0x3d1609286b0918b 0x2a7a629c54318a5 0x141426b4f4b824a))) (q (q (w 0x3d3e04f816a9e9b 0x14bc2968555121d 0x3d4e17e867e9ea3 0x354c2df829f14c5) (w 0x6342f7898a94c7 0x3d5e27085889eab 0x139a7acc57b07dd 0x35a27adc4bd1a06)) (q (w 0x3a842ed4d698a22 0x17b433986a30d4a 0x3a863738c890c66 0x1e8a7aec66709d5) (w 0x1e8a7afc10b022a 0x1e8a7b0c08300fa 0x1bd27b1c081010e 0x2ddc1e74f6581ce)))))))) (q (q (q (q (q (q (q (w 0x336a1e7c59b049e 0x35ea5bbc6e70a22 0xddc568823b0516 0x2c1e783d707a6) (w 0x274a005c59b0006 0x1e9c39381e1046e 0xdcc00187470df6 0x166c1278b708007)) (q (w 0xc35685ac83c3 0xdcc2a381e1073e 0x19c457185210016 0x4e409a80e701be) (w 0x319426b40038b36 0x252c4a1400b996e 0xdce0d2838a81bf 0x162415883b31ea1))) (q (q (w 0xe2e1eb83d30b16 0xe7e7078e591b39 0xf3e037806913bd 0x34a27ac40f09e9) (w 0xf426d45218162 0x274e30d85b89297 0xe644ba49df8be2 0x2dc60e7897495a3)) (q (w 0x13b216cc2d91b91 0x130c7a64c658aaa 0x35ee2958df699b7 0x13f4291848d1da5) (w 0x2f1a72cc4c30f7a 0x12409c4bc780f2 0x1e46b94f4d80d2 0x300e73b8c029ea3)))) (q (q (q (w 0x39de2a5853b0029 0x172c47382b70685 0x14fc72943438b36 0x3d9e2a684d89ca7) (w 0xa5614a828f07ad 0x135a4f3c06913cd 0x34c43184f69898e 0x32b470780f09ed7)) (q (w 0x1ccc70680011b7e 0xcdc6e4873d0e2e 0x3f419a83b50766 0x3ec03282dc8e67) (w 0x1d1439e86fd0e96 0x1961eb83d30562 0x5b2656c2b50eb5 0x6a47044f6d82aa))) (q (q (w 0x5b451b81729c13 0x3dbe22983f2946f 0x13527b8c56f1da5 0xa2c18b4f738a76) (w 0x10647564f75851a 0xdc56e44198b3a 0x35a4618815109aa 0x2dfa56ec1b70a86)) (q (w 0xfd46634b7f8dce 0x3ab629f8daa998f 0x3dde08b810d0f61 0x212c36e85f1131d) (w 0x329408e83089ef3 0x14e433f8dab0706 0x17bc26a859f0a92 0x2bd44c7869d06c6))))) (q (q (q (q (w 0x130c282884b0dba 0x13f21c1c8e11ef2 0xcec19f867f0ba2 0x2bd44c7869d0706) (w 0x130c282884b0dba 0x152426a433b9ef2 0x32d4249856d1b56 0x1b7428284c30676)) (q (w 0x3f4680433b9096 0x399442187d7106e 0x12ec5c68f5506c2 0xcec41e877d09aa) (w 0x212c36e84931dbe 0x3f46ad88368707 0x63456984ed01e6 0xe0c2898b8d0fae))) (q (q (w 0x124c2a88edf115e 0x212c36e87f5196a 0x31ca1c1c33b107a 0x27a451544938fea) (w 0x210c2498edf0af2 0x20f436e8513031a 0xe0c420884b0676 0x124e1e188368707)) (q (w 0xe0c47985f71719 0xcb419d883d1096 0x3042196c84b0a9a 0x36aa19dc0a1096a) (w 0x141441e438388c2 0x48c08e8f1c89fb 0x12c46d545d18f7a 0xb6c12047bd8956)))) (q (q (q (w 0x31ce54a8958915f 0x36aa65acaaf1081 0x12d46d54d5b82b2 0x3964071867e9ccb) (w 0x130c26a84d70a4a 0x186c6b240e38b3a 0x27044da45259da6 0x88c75e87b10986)) (q (w 0x1fd42ce85e51bb6 0x38c76984d68447 0x10a2071c4c30a0e 0xff403c823f137a) (w 0x16846b58bb70406 0x207c2f2859d0b86 0x2fec22642238446 0xfe47698f7701c6))) (q (q (w 0x2b2c28384c30fea 0x179427a82230fae 0x23d467e841a81c7 0x23d609285008447) (w 0x26d603780690ded 0x27aa4b9c66f12e5 0x162a4decbb71d82 0x14d43de49c1834a)) (q (w 0x35960d1858a99fb 0x1ee2218c1130861 0x14ec6d584af034a 0x118c295849b0b16) (w 0x396605881929bb7 0x33f667e8ddb107d 0x3a1a249c0fd0925 0x14342184ddb8346)))))) (q (q (q (q (q (w 0x232e28288ca8863 0x2dd45e84e87890a 0x3af67988c8897a3 0x1b1636286470d85) (w 0x13fa1bcc2f706f1 0x36aa27fc1131e62 0x15cc5ad4f1d816a 0x179427a4f558c72)) (q (w 0x16363de858c89eb 0x3d2a607c6df181d 0x2145974f4b8356 0x165467e8590965f) (w 0x147c07084c08b23 0xc1408f83488b2b 0x13fc1fe8bd49eef 0x152c03185070986))) (q (q (w 0x44c48d8507122a 0x254c26944ff8a0e 0xaa6154862a922b 0x27220aec15d1615) (w 0x14ec72a49c98a76 0xcc6088aba9617 0x32045e74abb8132 0x1ec420d82210bda)) (q (w 0x106e3fa80b1016a 0x234a146c28d07a9 0x2d46ad48d38342 0x352640c199032a) (w 0xfe45c74d5b8162 0x3de6501881e9cab 0x212a7bdc295121d 0x1b9c2c64f7d981e)))) (q (q (q (w 0x16362bb852b0a06 0x269c06982eb103d 0x33541fe805500b2 0x1f5c21d87b90986) (w 0x10a202cc57709fe 0x2fe64da813917f2 0x1ddc02c87b101b6 0xfdc23684610b4e)) (q (w 0x68c2968b8f07d6 0x211441c858d107e 0x114427f87d70986 0x3df429585770886) (w 0x10444448daa80b3 0xbac0d58b2e99ab 0x269c212881f0936 0x2ea46d54b2f87fa))) (q (q (w 0x207c17588890356 0x2cbc28080f31406 0xfec01d843b0f72 0x1642618b8f07d6) (w 0x15dc27f87d70346 0x2cbe41f85a10a56 0x36c2d38bf90eed 0x39545c787b107d6)) (q (w 0x68c26188451072 0x14ac2bb84ff0fae 0x24464888d5e97f3 0x2fe40918cd50a01) (w 0x14bc2968b2f1082 0x212c02c84c3107e 0x1fd429585771922 0x1a8c75e88c4965f))))) (q (q (q (q (w 0x140c2c686e7195e 0x15dc02c84c3165e 0x16360918cf080b3 0xd8a462c5351d59) (w 0x1a1436c833f0bee 0x1b8c347433f8ba6 0x33444d88bf3067e 0x13fc42485051196)) (q (w 0x2abc12885ae867f 0x17b442088430b36 0x108c128c81f0be6 0x174e09c8a0300c6) (w 0x10a4031807904a1 0x78437b8e8884a3 0x17b442088431716 0x1a3e42288390be6))) (q (q (w 0x20e457f88f7106d 0xb4c5e94b2f81e6 0x2cbc3bb8e891a06 0x20e442085f90bae) (w 0x2c0a597c81f108a 0x38c7b788430ece 0x1a3c40f8b2f0b42 0x108c09d80dd005a)) (q (w 0x20e41fe85d304a2 0x12742518681108a 0x317c32a85870b16 0x1b7c4258b4f0346) (w 0x38e27f87d700b2 0x3cc09c84210ba5 0x130c32a80e30a02 0x1f5c02c81a30b16)))) (q (q (q (w 0x1b6a071c33f09fe 0x3a47b2425189e2 0x1b6c33b83448847 0x11d623a89b689e3) (w 0xdee1bd82991d71 0x27bc07480271211 0x178427b834c804f 0x13de2f68221119a)) (q (w 0x16a449682631edd 0x3b72131c02f0526 0x19ac6f545d38b86 0x2f6a2f0c4ed09ce) (w 0x1622347c9eb091a 0x257421087cf149a 0x73c01c8035047e 0xcc05989c6936f))) (q (q (w 0x11c2526c81d033a 0x374204ec3f7013a 0x161c295809d0af2 0xe3c1b987cf149a) (w 0x226427389b7064a 0x194c32a864f0aa2 0x1b5436d82030dce 0x20d42fc86330bc6)) (q (w 0x1a0433f84c50976 0x26de10588ae8bf3 0x3dc4e5857f0271 0x2c0e064887c949b) (w 0x1c0a4a4c4cd1291 0x2cbe17e83210682 0x89c53382cb0699 0x2f4e08f89ea94cf))))))) (q (q (q (q (q (q (w 0x177c2ee834d091e 0x131c33f8387002e 0xe04597859d05fa 0x1674263867f0712) (w 0xa9c192438985fa 0xa1c597c1f50b76 0x7417e859d044e 0x2f4c5334bdb8712)) (q (w 0x17742478b2f050e 0x741c48bdb0bbe 0x5e17e859d002e 0x131476989d30035) (w 0x1741a683870cfe 0xa1c17e85d913d6 0x7142ce8baf187a 0x2e0c3d643878c6a))) (q (q (w 0x1e3c1f389b306a2 0x80c2ce81cf03f2 0x27f41f143898456 0xd0437949b38b7a) (w 0x8ac4d98aeb0712 0xbf400b83870bbe 0x7142ce8baf187a 0xf940fc89b2870f)) (q (w 0x16742ee85db0456 0x7161c381c5002e 0x2a643d682031705 0x2e4c3c783e51596) (w 0x26cc0e781ef03f2 0x5e2ce81c5002e 0x5c1c3c1c91965 0x5c20a88d8802f)))) (q (q (q (w 0x5e2f2859d038a 0x7160fa83a90649 0x16e21c4c1f50c51 0x340c48743a99da6) (w 0xd2c17e836a8c53 0x14fc6f048d9869a 0x115c48749b38a6a 0xf5c1e986bb0562)) (q (w 0x35924e9cc5f169e 0x179c20c4a678842 0x179e0878dd48833 0x1ad254cc66f1bf1) (w 0x199c308866b0a8e 0x2bae7a18ed68a8f 0x26a655789a911cd 0x96a557c1b915cd))) (q (q (w 0x1b9c2b58021096e 0xf4c404819d033e 0x3c8c40e8f4315d6 0x7400980190472) (w 0xb044cb4ae78762 0xf4a597cb7f1912 0x117c2c44b83825a 0xcda22fcd210b0e)) (q (w 0x31da5e9c3351c1a 0x330436d4bdb8dc2 0x1ad25fcc6950cca 0x33461cd83d1051e) (w 0x65a66ac3f10849 0x3d0479d4cf182ae 0x38362a08f129bab 0x3d7a705c56b1c15))))) (q (q (q (q (w 0x15bc2184ead8232 0x576183815c8863 0x2722477c51111dd 0x38dc23749c9898a) (w 0x125e2bc849688df 0x2a7a71bc4871d0d 0xffc6324a9f8356 0x2b5666e8ad498cb)) (q (w 0x1c6a66ec0e71d51 0x329412b471b876a 0xf3e03c83ce84af 0x274a743cb111d11) (w 0xa7c0b949d39622 0x28da49dc93b146e 0xf2435b4b118152 0x3a261fe8bb68793))) (q (q (w 0x2c8637386a31641 0x1f42754c9231579 0xe6c68d47d19246 0x3ae657389229a37) (w 0x353c17d8ae30879 0x3af607d80f701fa 0x1772499c9331325 0x3b763398997057e)) (q (w 0x3c4e34b85190d6d 0x28dc0b9829f007d 0x16b214fc46308c2 0x158c6574f3b8516) (w 0x2a263768a889e83 0x1b0266bc5f119ad 0xbdc334832b19a2 0x20545394cd185f2)))) (q (q (q (w 0x377414348158aca 0x380a539c67b0606 0x35460882e91bce 0x3d7e06488349c07) (w 0x3d9615a82bb0b99 0x3df62158f6f0851 0x18b42e5876b1409 0x293c2a8866b0ed7)) (q (w 0x100c1e188c91a02 0x3e060d48aa49eff 0x1dec2c54f838ae2 0x226469b81a50b12) (w 0x1144470888d11de 0x2c405c801b0f9e 0x3e040cc887d1162 0x2d3479088aa9f0b))) (q (q (w 0x1f3c69b81a50b12 0x228c5ee80b50916 0x13441fc83f71aa6 0x21f405181e9007e) (w 0x7a644c88b1103a 0x3744052854b146d 0x23bc0f48287017a 0x55c0a58199103a)) (q (w 0x4ac695835b1f02 0x5540a48f850f42 0x14ac4e041e9832a 0x2cc51b87cf1a6e) (w 0x397c06c448b84fa 0x29414f848b017e 0x125c2858dd11132 0x3e143d081e9111a)))))) (q (q (q (w 0x52c0aa8199103a 0xd6c7c0819502ae 0x6540aa8e3b0292 0x7a62af8a76817f) (w 0x2fba14fcd9310bd 0x1d43e7448b8a86 0x270657d83448abf 0x231a53bc3531d29)) (q (w 0xddc34d48c78416 0x9d41d98f148d37 0x26bc71d427984f2 0x374450a8c38935f) (w 0x144424d84b51132 0x6bc0a880d91752 0x285616882db0f9e 0x19dc33d868f14ad))) (q (w 0xe3c1d8832115fa 0x82c1eb88ab07aa 0x20740d78c4d047a 0x7cc0e78329001e) (w 0x20d401e8039142a 0x28560d781490226 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2089338281779071533655992570134547),(2,1491011),(4,14563614787),(5,128107601871013),(6,1805979735667294212),(10,119860593524869),(11,127008962437301),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(19,247727118711201797),(24,30527885887121991804190725),(25,7674638256168252850309),(39,537323407446474332455985873033),(44,118209580343348),(50,144294180267719673645361034118545182703620),(51,391835709717291015),(54,238713322386694149),(57,22541666271249),(71,92369178460297),(72,1031423831812808851),(77,14765711513),(78,8707854109071897665669),(84,108313439240333),(95,623988882193344214786209136764),(100,16979533911),(111,4612140932571314167849),(113,636371608313000757261652205620),(130,1652879341253935148),(131,8412530502476195242009),(152,3579091732649788776471),(173,9224371956933029675195),(174,14429937811),(175,824256599484973119),(187,122610311987340),(189,122610311684236),(193,68723033915428),(198,1139537711398584407),(199,55528894382125),(221,139103321661585),(222,17614035657403322253988199937570127876),(223,139103321718937),(224,33551602609416438540681262),(225,906203242212743166173406412870),(226,1139536611954278573),(230,139103590449315),(240,56631627210784),(241,10773348923201055662084),(242,10773348927599370608644),(244,1153045214363582624),(253,810742502202318980),(254,1026919682631073957),(255,1026915284316102788),(256,1026919682631049348),(265,10846928735012546469894),(266,10847144907794660253702),(267,262470492369517728868474404903),(273,8486502193434690511054),(278,819750800968704134),(279,1035923583082487942),(280,1035927981531652230),(282,279256165937225769),(284,1335320),(295,56631426015279),(296,9224444012877531635902),(299,69521204589670399416148118),(300,53331481591816),(301,1153045214564843680),(303,1842030525804879918),(305,59928820097061),(313,122609573044256),(316,2435235960346393124886),(317,2150190453584401461496005454520324),(319,14647106643980540108804),(321,14610298722576773791788),(322,2287666511357753499685),(323,102266259734690),(326,34088954470432),(330,7315234848),(334,1153052362061512877),(335,1135030815584911414),(340,1135037413527748749),(350,8032106581893267862889342724923406),(356,8191345249715840295062),(358,1040455773099253903),(364,14905446627756126642193),(374,56630687752199),(381,163425616602537183589726994436),(388,837769598330101906),(390,125906363785385),(396,1040432681274720431),(397,548888),(399,8781695141208057888974),(406,136901278269492),(407,1035923583082487951),(413,112711687209105),(414,7181353014),(415,999917326856814644),(417,32040334703973305313345580),(440,548905),(441,53330340814865),(444,4501284810151336271898),(445,105016045478050),(449,8043721781722404519988),(450,8191286718314249896071),(451,15504023715),(452,8449626711987857039533),(453,20771337609743962300903637598471553056),(454,99517480665250),(463,2150187987074752483947930261454867),(465,1139514621721690274),(466,4058747614811174461495),(468,8707908163813708087502),(470,139100905988258),(476,100617461973145),(477,53332488609824),(483,563003284902903825),(484,563017029805137953),(486,68725986926624),(487,31133455808764603409833993),(492,80273342496835),(494,16711868566),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(503,463923544016216089),(505,1459221259950268420),(509,125358017388676),(517,463918594066161671),(518,2751758353),(523,126458200178887),(524,136905171460325),(525,4036652651588958421321560961966132),(526,126458200121478),(527,123709958054086),(529,14499438108649850052614),(536,136903896260761),(537,192420978090061),(539,110016861820443818581393452),(540,828755250437603461),(541,53330877554705),(542,15053020595190753755202),(544,923326993851793540),(546,32038969451241121964507145),(547,932334193106534532),(549,108097937136992260),(550,986377388634980484),(551,119860593524899),(554,6241755206),(559,2535563673064706714421764238442528),(562,1153052362061488304),(565,139104932913336),(567,9445872514449094074537),(570,56630687965263),(575,463926292258414633),(581,16711950551),(585,7047466931922221080599),(587,968387732090126486),(594,30239724142609),(596,1035946124077375622),(598,8301732974134400450693),(604,53330475032593),(608,262470492332655769768214151186),(613,15101255888),(615,122060220588185),(631,7181492262),(632,8781650082668976988326),(634,127008962699471),(635,8781690633207967834281),(638,1121515616307167284),(639,118209580834868),(644,423386197419933721),(654,441403896880578610),(656,7674638247921580048519),(658,1040457422635385037),(659,1004423677880828044),(660,1153060609472258168),(665,16711999672),(670,9334863232799689334808),(674,1153045214564819104),(675,68726255411245),(679,1153060609606852813),(683,71939646596773111691591876),(684,88255311515560969450618884),(687,1134986279256268809),(692,12684894256),(710,999917328870793351),(712,77379554490087313092378676),(713,9445746397716005118112),(714,262472003489930288054682533909),(715,16980385945),(719,15436906723),(721,9298127387684947132540),(723,53331616104480),(728,122407539720160235898421252),(731,16980050101),(743,1117020816129425449),(744,8523395679932774629508),(745,31133566502751391032377410),(746,8191322758105713942663),(752,88859848194340626935234600),(755,828750302635237511),(762,1153058409173934249),(764,188591625816412904178565924796808498511906596767866967),(765,391835709247488007),(768,58830785126470),(770,16980385975),(771,15089860038491833032708),(772,17614238573116594006839822205619388460),(773,1012666085185398941849200246788),(778,1639370194458083372),(779,16980590828),(784,17614096554156082120646062487361650708),(786,1004415980292866088),(787,8389484597),(788,20771378196848508089278622699679498284),(789,1135037413527748780),(791,201218077802542),(792,201218077605934),(795,1044962122311000230),(801,1040455772629491847),(804,69521425955105635693084806),(806,15302590611),(811,100617461989529),(812,69521425837986203972141206),(839,1126017567943016582),(845,1837536825943253055),(848,67627347927127),(851,162185414819886),(853,37782953708079925550268453),(855,563005483322351657),(856,100617260679318),(860,4612235513113438953532),(862,140744938217535),(864,2150098843603716459575852614696964),(866,1139548160719028412),(868,1157556511042060466),(869,1121523313090568342),(870,1157563659410440288),(871,990904630581133457),(888,1751936540138848260),(889,828761849185288354),(890,1769950938648330244),(891,1787965337157812228),(892,77380550686333686760472748),(893,1751958533056086060),(894,1823994134176776196),(895,463926293466570784),(896,1842008532686258180),(897,945855437886111891),(898,31133049948863736154619920),(899,3318025),(900,3318029),(901,3350797),(903,3318031),(905,3252501),(907,3318037),(908,3350805),(909,30239724142614),(910,101165338640520),(911,53330475089945),(912,8486515684439812800662),(913,3350807),(916,3219749),(917,3252517),(919,3350821),(920,20771337619641134942900394858547036164),(921,2150187984051257235195452025274393),(922,3252519),(923,67102393575601130919706694),(925,9224371949784257527958),(926,1769972931565568044),(927,1135034664748851407),(928,1783483730447679532),(929,423386197419933718),(930,1819512527466643500),(931,1842030525603495980),(934,3350833),(935,99517681909905),(936,14352044320389790793794),(937,14499618272979467206722),(938,12147933331),(939,37480611536681379444654146),(940,7969556445325915815973),(941,3910993502292410744876),(943,3350847),(944,15101296785),(946,3252549),(947,3318085),(949,549702808171324468892619522118),(950,55530035027973),(951,215511728767022),(952,121510397182038),(953,14942340130748496445506),(954,136904701567109),(955,14610298737421724516418),(956,213862461325358),(957,307041169856090339245495517250),(958,139104932790456),(959,105011749494816),(960,83020040822866),(961,131398552535127),(962,3318111),(963,16711999714),(965,1040435979809603719),(966,80273342496875),(967,756685010740740136),(969,32947139744644019507281964),(973,1026900988382969956),(976,1134987379439861884),(977,963850593599782998),(980,819735405523927094),(981,1035908187637710950),(982,684627416702812184),(983,1008886589873487968),(984,810728206269186100),(986,36558130864622579898908861108215889952),(990,1013429776953016372),(991,1040432681274671254),(997,15503990967),(1000,6899911046515666501794),(1001,108308808261640),(1005,1121500773102297223),(1006,54429382639636),(1012,837766849014022289),(1015,1121523865061089449),(1017,53330340872217),(1019,126458804142182),(1021,9187541525228378890457),(1022,6493974569610130817159),(1023,49268339290208368748470297),(1024,8449581671041633067068),(1025,16846127300),(1027,10625756965009499553808),(1029,32988368994321),(1031,140754200223913),(1033,16980386007),(1034,9445746394417134674080),(1035,68727664844845),(1037,59928753053704),(1042,8781690634855623720968),(1048,88859811120683203371794438),(1053,454900949786730537),(1059,391858250309730311),(1062,25994340362177373765050388),(1063,2150098844208105591415719610859524),(1069,68726724984891),(1073,2150098844208105591415721020260358),(1075,8412544059460740776073),(1076,17614360195764021198591594200123359236),(1077,1117012568181407864),(1079,7268841412844082880644),(1080,15053034108739421585474),(1081,88255274414892394825711620),(1082,9150616485492067344504),(1083,8560329705973257527465),(1085,1116972980930379896),(1087,9445804950009323200717),(1092,219),(1098,6450558940547912212959340597149712),(1103,262473816140686350512724017158),(1107,1008859096713429016),(1111,22542538645512),(1113,8389492795),(1115,56631157776466),(1116,463924093772251215),(1117,454917444944371744),(1118,101167217877125),(1119,855784546662424726),(1120,846777897163497605),(1121,972895731106570438),(1122,1013431426019131444),(1123,463909248217456662),(1124,56631157776406),(1125,136904097587398),(1126,1071984270166614182),(1127,140753462083795),(1128,16980336856),(1129,53327991848977),(1130,67624126308374),(1131,1013432525396541492),(1132,74960411403106120388247702),(1133,16846127320),(1134,34088551882774),(1135,140751381299362),(1136,1761433),(1137,103364831633548),(1138,84122774044758),(1139,60480052568134),(1140,32040039506532928642973762),(1141,1153060607593136290),(1142,833250051756556328),(1143,123705327009928),(1144,15101255830),(1145,139104932921560),(1146,999917328870719671),(1147,101167352037526),(1148,101167352135830),(1149,1013428677844287638),(1150,140754468831420),(1151,22542538678277),(1152,38484316323845),(1153,1992356458997280194564),(1154,855768601864618126),(1155,999883789940473998),(1156,30240126828564),(1157,3726683684792017559557),(1158,1153060608197492924),(1159,262470492037476332793191841836),(1160,9224371938238915772578),(1161,103366442524819),(1162,990910679370825798),(1163,55528894136325),(1164,17181941941),(1165,118757524684936),(1166,16980312274),(1167,127008761110697),(1168,833250047327371304),(1169,105015642783906),(1170,14765555891),(1171,16980385999),(1172,1153058409375244457),(1173,16711983320),(1174,1639370194458026028),(1175,16980385980),(1176,123709555343513),(1177,77380550686333686760734917),(1178,101166009729078),(1179,32989040254996),(1180,855784546461073543),(1181,9298149904034957664416),(1182,130856783372411),(1183,1121498015665127448),(1184,137997098647612),(1185,454896551270432809),(1186,127558852591782),(1187,53330340872209),(1188,1017933924859789459),(1189,120960775921797),(1190,126457663250599),(1191,5839020087),(1192,90712930852902),(1193,13221101638),(1194,118761350266973),(1195,16712007896),(1196,9187550532977523703905),(1197,936832844864536709),(1198,6510329873),(1199,34088551882790),(1200,16980336855),(1201,3468379712220525805572),(1202,83572547723273),(1203,68915413009818992463216681),(1204,310770916827136005),(1205,454892702644117542),(1206,14094467165),(1207,71335183677961894102442152),(1208,68727664902197),(1209,91814791405590),(1210,32989040255012),(1211,67627213692964),(1212,101167352160420),(1213,16712007864),(1214,101167217918013),(1215,139100905914530),(1216,8301967182757513920662),(1217,463926291520200745),(1218,9335174023513095176360),(1219,16912310364),(1220,77380034150470326601253037),(1221,136904768299161),(1222,1153058409375260853),(1223,140754200363223),(1224,68723637919776),(1225,77380550686333686760734924),(1226,563003283896442905),(1227,138000387637410),(1228,68723033899040),(1229,43985163067417),(1230,30240126844950),(1231,16980418780),(1232,83015275585544),(1233,122058341351574),(1234,569517405508739995734220275814),(1235,38487470710809),(1236,1648374095245066310),(1237,130307430326404),(1238,26391030702085),(1239,623987068583307912101263122556),(1240,136904097587350),(1241,1013431426019033128),(1242,1787965337627672585),(1243,463901000940527624),(1244,136901480063140),(1245,53332488224785),(1246,127008962691278),(1247,1126024165750956179),(1248,57430765657770602478772260),(1249,56628540219439),(1250,563009333827764284),(1251,103915996954786),(1252,16779034843),(1253,51682885181459),(1254,936845489248239752),(1255,756695457309204614),(1256,101167217918125),(1257,309512818435974972918718758944),(1258,262463237744567271133242507268),(1259,990895282853126277),(1260,120960708337765),(1261,92368640614409),(1262,1121500773102297238),(1263,1121522216464916676),(1264,391858252256043033),(1265,55528357437448),(1266,137454927175870),(1267,30238717452295),(1268,131398552559703),(1269,117661570228358),(1270,9335174028461703037104),(1271,238708374114467845),(1272,140754200363161),(1273,14497235037),(1274,120958896709772),(1275,16980435134),(1276,391843405627465735),(1277,391851654179504153),(1278,1044961022799282309),(1279,47833453846550),(1280,71939646587759314225987749),(1281,22542136057878),(1282,137454927200439),(1283,454892702174330888),(1284,1062975421308903557),(1285,120958896832659),(1286,12818284576),(1287,7674638263316085088398),(1288,563000534983155732),(1289,83016819294246),(1290,2810144372914103584556204378088715541797068832),(1291,855785096552300595),(1292,7674624745369370738828),(1293,53332622442513),(1294,22542136057876),(1295,999903581619470359),(1296,454892702174330905),(1297,76473007712841931343569056),(1298,11946606739),(1299,15973728443),(1300,68725651431484),(1301,139104932970718),(1302,120960977436832),(1303,16711983257),(1304,999903581149773966),(1305,8191142590481320558734),(1306,136903627759766),(1307,9298149904035226058892),(1308,76170444054393367708303500),(1309,113260906021007),(1310,463918594536169494),(1311,1121523865061073049),(1312,140754200363233),(1313,26391030841369),(1314,8117540225481078906921),(1315,123709823844559),(1316,14497276100),(1317,136904768676024),(1318,3579087232895432155144),(1319,495452589698629654),(1320,113811198836890),(1321,936844940499099784),(1322,990895283725664401),(1323,69823804902881143901438114),(1324,15101255876),(1325,140754267414591),(1326,9297992278594801811480),(1327,60480052568102),(1328,60150848751903525773131908),(1329,8449626720234194182304),(1330,56630419439654),(1331,436899746154749961),(1332,391851654649405465),(1333,495452588557656105),(1334,65288783476258500376731781),(1335,131398552305702),(1336,633901773896041289189075361833),(1337,8449433042908752453794),(1338,9445746394417134690464),(1339,136901480063126),(1340,1071983720075149383),(1341,1035946675980648595),(1342,118761349783685),(1343,120960775692421),(1344,8781474434586324025489),(1345,68726255394893),(1346,463918595072901142),(1347,463926290647785513),(1348,139104060448956),(1349,123709958054038),(1350,846777897163235461),(1351,16980418748),(1352,1044962122310688903),(1353,8191210148874247389319),(1354,140753462124734),(1355,124806919266468),(1356,47832447213575),(1357,53330877685777),(1358,60480052453414),(1359,8191178622027722571921),(1360,125358352932996),(1361,1031425481885761669),(1362,999919526551486614),(1363,8781650092566125265041),(1364,118478530806414892184436742),(1365,16912310325),(1366,990895283188793477),(1367,123709958094993),(1368,56631627538470),(1369,238718270792957957),(1370,463893304023654407),(1371,12349366324),(1372,139105067081944),(1373,62871005538427247334113413),(1374,1153043563149623458),(1375,1153045214430625952),(1376,2150158270771006118244577152786476),(1377,12282405017),(1378,1153048513099432098),(1379,1153043562075881634),(1380,68915708509054978114191514),(1381,14430011545),(1382,136901815623861),(1383,6789226075725002719382),(1384,68723168157732),(1385,1035926876180766772),(1386,1787980734951243780),(1387,828761849185247365),(1388,100617462030469),(1389,139104194666711),(1390,1013428675763519641),(1391,990910676150042756),(1392,127558852821158),(1393,7181320242),(1394,756688860172288040),(1395,12819128441),(1396,14765670469),(1397,734155465248194585),(1398,7047444454062500708488),(1399,47830903496711),(1400,68726725304412),(1401,563009333827960868),(1402,140754200223928),(1403,2150190453584585897409895756611588),(1404,463918594938707993),(1407,14647012062339038109700),(1408,495452590638030889),(1409,68177841807427),(1410,1499283),(1411,1955571067137462280200),(1412,16980385901),(1413,14698152076),(1414,14429888659),(1415,1026941675413930144),(1416,76170444090422164391723152),(1417,25994340335139282386731012),(1418,47832917008403),(1419,34088551653395),(1420,463901001544704022),(1421,463926292795285545),(1422,1117015317564457080),(1423,122602459422742),(1424,15503991003),(1425,1130534363857469606),(1426,37480611545690227966836802),(1427,122601385640006),(1428,463924642386993193),(1429,1153060609606852828),(1430,1139547059999326328),(1431,5192871332536824162469532965109922),(1432,391843407506776071),(1433,6494033124651959435400),(1434,65288783476248604302188677),(1435,16912310332),(1436,463926292795170823),(1437,137454457438398),(1438,9445858993754137485446),(1439,563003834994483255),(1440,68725651243067),(1441,8412706192895818137760),(1442,1117010915222388856),(1443,9150431836806961201304),(1444,2068969203979667413389927084244996),(1445,26297198979341995896520708),(1447,8389361723),(1448,1338760365869130634451910846971913),(1449,90712461066248),(1450,56628540227631),(1451,490947890089598984),(1452,2435204416456364179460),(1453,16980492510),(1454,15101214916),(1455,981897982155882520),(1456,29140078370836),(1457,116010826244260),(1458,53331616120840),(1459,16980361406),(1460,262462330902642123870004674578),(1461,1153058408301502617),(1462,269902968788186869195566759980),(1463,247720521641435143),(1464,90713736273973),(1465,53332622934041),(1466,56631425687559),(1467,1843353),(1468,59380540940324),(1469,56631426277455),(1470,1026940575633997924),(1471,1044962122244161712),(1472,59380540940356),(1473,279256163923714069),(1474,2435204417556077133828),(1475,56631426146372),(1476,140754199945369),(1477,56631627014151),(1478,139103523110999),(1479,14765711556),(1480,14765711429),(1481,108312969494662),(1482,1819512527466668073),(1483,140754199961753),(1484,56631627604047),(1485,9445872507299181199522),(1486,127008761233574),(1487,139103590686889),(1488,262470492037476332793527459884),(1489,8154384208672582598789),(1490,15101255833),(1491,7305658333200229924999),(1492,932341890627543180),(1493,16980345020),(1494,126457663250575),(1495,1044962122311065775),(1496,981902380337037398),(1497,1004422578034016342),(1498,563005485335814212),(1499,15504023750),(1500,43985028849689),(1501,68723436609568),(1502,130857119236286),(1503,1139532763797823650),(1504,122060220711062),(1505,55530034888709),(1506,56631627382820),(1507,463901000940683289),(1508,125358822801540),(1509,47833453633555),(1510,113809185407112),(1511,70126220757663846895992982),(1512,463924641380319239),(1513,88859811125191751070040070),(1514,118761349234696),(1515,118209849516210),(1516,121502545199136),(1517,1139534415682830498),(1519,1026940576305135822),(1520,136904701624417),(1521,9445804950009457393862),(1522,68726255534157),(1523,140752387932322),(1524,1153043563082588322),(1525,30239724216352),(1526,53332622827552),(1527,16711909591),(1528,16711868509),(1529,16712007895),(1530,68723436593188),(1531,138001058799780),(1532,999903579136122950),(1533,8523368657784918950023),(1534,68726725288027),(1535,68722496970784),(1536,65965089389670053909351535265074847765),(1537,70126220951332925597876375),(1538,423386197889835030),(1539,463922444504588329),(1540,53332622385169),(1541,423386197889835033),(1542,2535563673064743729522496907083842),(1543,2072781),(1544,936844940499099788),(1545,1013428675763691673),(1546,6375989316),(1547,17181917359),(1548,945845540334829628),(1549,56631359037508),(1550,463924644199129120),(1551,144296838723706290810476723457673614475268),(1552,56631426162767),(1553,131404995559591),(1554,7969822190145161535621),(1555,71939646596776408078729384),(1556,8486475169637499846790),(1557,56630687506451),(1558,6198795142532256833576),(1559,1049447026616762533),(1560,972878685320454279),(1561,1031432079156879529),(1562,8412544059460740776068),(1563,7674638263316085088392),(1564,14765744324),(1565,56631157776422),(1566,1044961022799421613),(1567,140754200355000),(1568,129757876101284),(1569,9445872513349582553256),(1570,16711983288),(1571,6789122479188201316485),(1572,139104932520105),(1573,6457112614906776092808),(1574,450660955346235410771977764998),(1575,824251100920053800),(1576,2150168177918503742550628370685956),(1577,1843415),(1578,16711950520),(1579,1035925232349929606),(1580,57128128270896396512624776),(1581,436899747497435168),(1582,563003285842878496),(1583,68725651120160),(1584,75264081708555524902273188),(1585,2072751),(1586,53332153065494),(1587,60480052543575),(1588,887312493034512518),(1589,53327991848980),(1590,999903583029059756),(1591,9445872502353862181033),(1592,16711614617),(1593,77380440005869244704604257),(1594,140752388079791),(1595,1153060607727730850),(1596,170161456337575601869779096912309474443270),(1597,123709823795353),(1598,67627347927078),(1599,563017029805056045),(1600,549707039670082672056675213364),(1601,9445804950007712161961),(1602,53331011903505),(1603,60480052568151),(1604,140754267463902),(1605,47833252306965),(1606,5839020054),(1607,104465954168995),(1608,139103120883874),(1609,1153052361591742654),(1610,140752589545662),(1611,563000534513369133),(1612,125359292514404),(1613,574474002032855403502871437362),(1614,1040455772629680294),(1615,120951849664520),(1616,125908847050885),(1617,990843600907141190),(1618,972895731106570390),(1619,140754267463870),(1620,140753462108350),(1621,17181565118),(1622,3910993502292410728487),(1623,999917878962176135),(1624,144296839149656701945826493130459018575876),(1625,15504023718),(1626,8412526002174029103142),(1627,14497235149),(1628,828762948495523990),(1629,130298906689572),(1630,16711999704),(1631,8264965587876461969504),(1632,131398552535110),(1633,391843406902722585),(1634,122601385541654),(1635,125909182644429),(1636,77379738957527501103087750),(1637,53331011706888),(1638,16712007905),(1639,999917878962151559),(1640,309517048790782800147375251460),(1641,8560050449808729710601),(1642,55530706485253),(1643,136904567431383),(1644,860235361274994713),(1645,16711868612),(1646,29139474259987),(1647,65894242622850078675615876),(1648,391847256133115929),(1649,1135006622168350774),(1650,391843406298685448),(1651,69218973049151613246545970),(1652,53331481903112),(1653,118757524570247),(1654,14314894102872073764880),(1655,16711614633),(1656,999903583431557262),(1657,16980304025),(1658,126457864577158),(1659,14765719699),(1660,53327991848968),(1661,32040076422541273222185026),(1662,121510062096436),(1663,1121523315305283753),(1664,56630687973398),(1665,68726725271643),(1666,47832447107091),(1667,7674768869354546274440),(1668,923334691372802184),(1669,10773348927599706152964),(1670,14315123789751604518916),(1671,137454457438383),(1672,67706598095883976588689504),(1673,1008890439305035872),(1674,981897982155816976),(1675,1013428127752831126),(1676,68727664771117),(1677,68722496839697),(1678,1152978135294599193),(1679,15235514564),(1680,53332622811168),(1681,139103724904610),(1682,119305065381912),(1683,136903760986136),(1684,252559716987521837668862312452),(1686,262463237744553761983627837444),(1687,2150158270771006118240178636439596),(1688,1652857348336697348),(1689,71939646596753318401589398),(1690,8412679160296561352741),(1691,1134986279256858705),(1692,1071984268623061157),(1693,2028404386586195586886435954900998),(1694,262460819745340580137078677510),(1695,1139547610426032182),(1696,1008926177124515936),(1697,262470492037476332790507159556),(1698,1139547610425786392),(1699,14905446626106859135008),(1700,53332153065540),(1701,495452587550883862),(1702,454892702778335252),(1703,15089828501747556081668),(1704,574461911225529116873083601029),(1705,130306893258912),(1706,32040076413534073967444034),(1707,463918594536169497),(1708,119687567288493311217205314),(1709,7674638256168252833927),(1710,1031424932129742981),(1711,9224444015624163000482),(1712,1071983720074371111),(1713,454892702644117512),(1714,53332488618009),(1715,1071983720075411495),(1716,15101100185),(1717,810739199237718068),(1718,391843406902665236),(1719,1040453574143393927),(1720,463904850171043881),(1721,67103316034363518663991304),(1722,7181492294),(1723,15504023591),(1724,463901001410486280),(1725,995364241152581668),(1726,2072825),(1727,463901001746030614),(1728,53329065615382),(1729,3800452665381587591193),(1730,26391030824985),(1731,9150593987837110665368),(1732,140753462108223),(1733,88512363937800),(1734,68726724976693),(1735,1010196854899879905402200621122),(1736,3210048751038498021398),(1737,15101255863),(1738,10939580516),(1739,549493036447842323),(1740,1031414484353220741),(1741,436896996302069785),(1742,51682885427219),(1743,26391030841361),(1744,1134991228871409788),(1745,1031415584334331928),(1746,17614340000019892293831591029203386408),(1747,60480052510807),(1748,144296838723706290810587421937615168020501),(1749,981897982156111924),(1750,56631157776435),(1751,55531914207237),(1752,103907406004244),(1753,563003286044237904),(1754,9334786668309637005398),(1755,17614096554156082120614521895129235460),(1756,855785096552431751),(1757,34088820334630),(1758,2545947948336170573830),(1759,391843405828792327),(1760,262474118076930293647676858374),(1761,13221224527),(1762,67102983902946036691419280),(1763,982950687764386498554651525143),(1764,1819512527802261548),(1765,127558852821190),(1766,7342659925882862485639),(1767,118757524643975),(1768,1135026966690889852),(1769,91816603738182),(1770,10939998310),(1771,123615875086324775648419849),(1772,127006881947814),(1773,2535563673064448460006931931799569),(1774,125909249401001),(1775,125907236135081),(1776,981897982156013608),(1777,17181687983),(1778,139102583545977),(1779,12819202210),(1780,454889953395261445),(1781,88859848212345678522023959),(1782,68726725247029),(1783,67623992074276),(1784,148374577907780417635271600271236178001926),(1785,2028404387190916764624879892971526),(1786,1819512527668027438),(1787,563000534983155748),(1788,47834259185671),(1789,140752388079727),(1790,47833453608979),(1791,6494042131851214160008),(1792,102266461036706),(1793,67103057563817692665856140),(1794,1139531663682060433),(1795,14315123785353289572356),(1796,122060555886739),(1797,14966947936),(1798,139103053660256),(1799,10847144930335655264275),(1800,1008906931979452512),(1801,51132458631176),(1802,490925348289396781),(1803,454892702577008665),(1804,9445795929614452318384),(1805,17181942009),(1806,88255274419400942389723140),(1807,1071983719068778662),(1808,75264155684703895750516887),(1809,8486312982319238668340),(1810,846771848440135813),(1811,1116976830361927800),(1812,8191142590481790320782),(1813,6510313489),(1814,391843406298685460),(1815,1117016417612955768),(1816,1044962122311327951),(1817,136354408792184),(1818,17593863946245),(1819,136903627776207),(1820,84122774044726),(1822,828761848916770978),(1823,2150175607069896720337864199553028),(1824,101167217885353),(1825,495452590436704303),(1826,882800645727387781),(1827,16778911919),(1828,1677901841),(1829,1035927981732978822),(1830,1135007721545826428),(1831,9150598490336890814584),(1832,1040432131183337622),(1833,1153045214162165920),(1834,125908847091845),(1835,1121497474499657782),(1836,8191075029339883053191),(1837,17614360195764928077432756408097587204),(1838,1071983718196207782),(1840,71939609680763667063554182),(1841,563003282755493913),(1842,8043721781721263382580),(1843,495452589698260999),(1844,122609238196278),(1845,1153060609606402210),(1846,1044961022799544357),(1847,136904834859108),(1848,8818399452329718177942),(1849,1139541013356273826),(1850,837764099563708551),(1851,14832746629),(1852,2150187974379776882291625731211270),(1853,67102135271651103980306574),(1854,7969880749585170899077),(1855,1153060608331407522),(1856,436900846203306001),(1857,53329065615380),(1858,16980582607),(1859,1783494178089844768),(1860,15504023623),(1861,1044962122512392367),(1862,8707854109071898083473),(1863,562979093835259945),(1864,26391030841351),(1865,74959046177398833338679416),(1866,101167352160406),(1867,8781695141208057848015),(1868,17593863929873),(1869,1677885457),(1870,1130507972356915350),(1871,7969714099905612619909),(1872,1040455223880261794),(1873,15571148963),(1874,124809201172684),(1875,53327991832584),(1876,1153043562679861410),(1877,69823804943402543954854023),(1878,824242854582845526),(1879,14905446626656480796713),(1880,8191286718314249896081),(1881,727939572700690847966047551493),(1882,62568921720526574835605640),(1883,1153058409308151977),(1884,105015642783865),(1885,29139205824517),(1886,122516109109342736924523985796827321655300),(1887,1000287592003346619396503273478),(1888,15504023687),(1889,436883251869720593),(1890,32989308690452),(1891,30830818381368988665061396),(1892,29140078297108),(1893,2072637),(1894,30240126902292),(1895,423386197420032007),(1896,6014296167251048366201),(1897,125908712800453),(1898,1026941675950948556),(1899,53330475188249),(1900,15235514437),(1901,44535388880904),(1902,75868876875959185482023074),(1903,1139532215585505332),(1904,1459221260218761286),(1905,68916446482411162749247630),(1906,51683154124822),(1907,15089733919008555704326),(1908,108099036849946628),(1909,7674566190327542120583),(1910,71939794175235349114642608),(1911,166646381761675270),(1912,2213857015963320467462),(1913,1771072091856388112390),(1914,454896551404675113),(1915,101167352037529),(1916,1153025965124411430),(1917,1071983719874216099),(1918,14497194163),(1919,2150183035314890539879303909785666),(1920,1116971880478351369),(1921,1794211),(1922,140754199847065),(1923,1004407726102994969),(1924,53331011772433),(1925,16711442534),(1926,17181565103),(1927,56631157809239),(1928,3800484196624749502471),(1929,68725852823612),(1931,77378262682007271071334422),(1932,463918594066292761),(1933,77379443273623589295218710),(1934,8043699249427126542388),(1935,14430011485),(1937,16979878009),(1938,860256254814494745),(1939,136903694672041),(1940,20771337619650807530179547996350693420),(1941,32988100501521),(1942,6789226077364873797640),(1943,68916667739741308687400985),(1944,1004420928095289396),(1945,1139528365549494324),(1946,563005482315694121),(1947,563005482449936425),(1948,1153045214430691536),(1949,486444291670286381),(1950,563017030879158349),(1951,2040033),(1952,1013428677844287623),(1953,10939768893),(1954,118209782366374),(1955,51133398310982),(1956,129757943210147),(1957,8191322743263783567505),(1958,21442624430087),(1959,846771848440135825),(1960,67103316034363519268028441),(1961,1126024165750923445),(1962,16980304079),(1963,3579060209102335770647),(1964,1013366546846113817),(1965,563009333156831302),(1966,67625804152854),(1967,756672915240050728),(1968,7895895594564756512854),(1969,7895967656007152246870),(1970,56629546967087),(1971,16980263108),(1972,14497120403),(1973,33550569483644323670048772),(1974,120957017677964),(1975,1459221260285812740),(1976,1031446924644434117),(1977,14698610898),(1978,29140346839060),(1979,968375087236694163),(1980,6641584499862286835734),(1981,2211045117290069552543043582017568),(1982,1459221259547115524),(1983,824241202093809686),(1985,120409275179158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d450a840d0f9d 0x33a50ac84b039e 0x1f3c1c680b305c6 0x5442888899034a) (w 0x7cc01c8a15033a 0x33a50ac84b103a 0x295c0c58299054a 0xec4455868f1676)) (q (w 0xcdc19a8b190406 0xc8c177867705fe 0x6bc0a480f30226 0xc9c1c783730f9e) (w 0x20d440e8a15152e 0xdca152c30b001e 0x2a343e78a15871e 0xa9641a82a50106))) (q (q (w 0x55c26681090e05 0x2c41438dd10f42 0x27c40e80b3016a 0xf1448244cd8142) (w 0x328a381c0b302c2 0x1e844468ba707fa 0x5540b285510aee 0xafc0c881990936)) (q (w 0x1c0c0678aed01a2 0x368440e89c70166 0xc7401f4703835e 0x118c23081730e06) (w 0x12bc6e84463835e 0x5ac1bd89048e07 0xd94231870302b2 0xca4340881d0292)))) (q (q (q (w 0x118e0d780d1019e 0xa1c6e881f31745 0x5cc3d0815702b2 0x20744e388e302d6) (w 0x6140c380be8e07 0x6162a5816c817f 0x2c2c6e848e3835e 0x1c0c1b280bf11c6)) (q (w 0x2d405981af0292 0x2fe19486810162 0x6540de85771119 0xa141d883b50766) (w 0x212c49b89750056 0x5540b5838f138e 0x2243d0883501b6 0x207445880bf0106))) (q (q (w 0x2fe05880b3035e 0x31ca142cb551961 0x1b5a381c6e30c66 0x3682471c6a30ae2) (w 0x2a360a68151166a 0x16242c582590ef5 0x1f3c69b81a50ef7 0x1e82576c87d1162)) (q (w 0x18c576807d0eaa 0x27e602189f895f7 0x2bf6041807d0f41 0x2d36262853518f5) (w 0x5425d1cb771131 0x2e724d7c35b135e 0x22ac19a83b10d1e 0xbbc33b867b189a))))) (q (q (q (q (w 0x228c19287cf1636 0xfe401e803b1536 0x4f4087835107d6 0x2974089888d1b42) (w 0x2e8c41a80f30256 0x379c2fc8c02973b 0x7cc0fc83fd1156 0x19e419284eb1a02)) (q (w 0x135c33a867d0976 0x36841a8881d173a 0x26bc0798113111a 0x17e6546835f116a) (w 0x2e7626d8169007d 0x13ac6e883fd1939 0x2e9e25d8679098a 0x2f7c4e3816514a1))) (q (q (w 0x22ac5d384d50a76 0xec4518c4d1636 0x1f3c5ce83f707f2 0x17e41c7831d06e6) (w 0x4f46d08113111a 0xd4440e80f3021e 0x26bc41a812b14ba 0x2c9209eca8d1746)) (q (w 0x10ac2c5825908fa 0x1f3c69b81a50b12 0x52c031875515fa 0x2e8c43e88b1027a) (w 0x29f401a8b62827b 0x4f60d4813c8bf3 0x66205fc0bf08c5 0x27c26684639bce)))) (q (q (q (w 0x12e43e780bf0132 0x1c416b8d78899b 0x18c43ce86f50e7a 0xe9461d8d050902) (w 0xed4201820b05da 0x2d43e747558766 0x11441f68dd11536 0x1bf41988de8935f)) (q (w 0x154c6fc84e91b3a 0xffc2414a8d897a 0x2a344878555093a 0x309c2f288a3135e) (w 0x20d443e862f0c66 0x1d1c3d388ab0156 0x19cc1d983b51162 0x265c1448dc90d46))) (q (q (w 0x20741d888ab1676 0x8b473044839162 0x1f3c05880b50c66 0x19cc166848305b6) (w 0x6643aa88ab1676 0x223443e88b10762 0xd4440e84cd106a 0x29740a281470282)) (q (w 0x20d45d185070256 0x4f428988b506b6 0x2fe05080be8907 0x2fc3e7807715d9) (w 0x120c2bc85711ba2 0xd6c0a08147106a 0x22d45d1812b14ba 0x4f4283888d0a26)))))) (q (q (q (q (q (w 0x120e57d8148817f 0x223415281a91b42 0x4f45d180bf0a0e 0x2e8c21c8482854b) (w 0x2fc09e8507111a 0xfdc492413d8352 0x368409e443995ae 0x2fc2a582a50872)) (q (w 0x22247238dd08873 0x4f46d08ad70cee 0x2fc1528e410872 0x6bc2f340bf99c6) (w 0xa9617e8348827b 0x80c1058cb31155 0x120e2a68b8e8873 0x290a018c0950061))) (q (q (w 0x94204acb950d82 0xe4c31444cd9846 0x2d6c131884b0d76 0x96411f82d705a6) (w 0x308c4d380791486 0x154423b850107fa 0x130c02c8d650b0e 0x8cc41c88450406)) (q (w 0x4ac1b588f70346 0x252314c0f30466 0x18a441b80f90dfa 0x269c50e802d01ba) (w 0x161c2a8850107fa 0x20e44228c5f169e 0x16426180f30346 0x141465b8f30812b)))) (q (q (q (w 0x3cc26180951362 0x4d46eb813a812b 0x1d5627f883c8c53 0x1dcc3d289a916d9) (w 0x26c607885fa935f 0x70623a84a30381 0x12f463382b71946 0x211445b8c3b0cd6)) (q (w 0x70a52ec4031072 0x24f441b41c38cd6 0xa422d827f0d66 0x14bc251842b084a) (w 0x21143ce879f0ea6 0x154c2aa85511072 0x28c46ee832e927b 0xf0c50289971d3a))) (q (q (w 0x24b479e432f81e6 0x20dc13f87951ab2 0x10ac2128029065e 0x100c41c88450fea) (w 0xcbe42085511086 0x128c2be89af0d65 0x19942cc832f865e 0xab413882b70b96)) (q (w 0x18b449e89a90c62 0x15542018839108a 0x212a4d7c8430aa6 0x20e44228f33065e) (w 0x170c2a9855509ba 0x199413882ad0806 0x196a138c59b0b32 0x3c14563861d12de))))) (q (q (q (q (w 0x9c442486e30be2 0x166415685510fea 0x172a138c59b1082 0x1b8c782881f040e) (w 0xcbe13884031092 0x3ccc42589af18cd 0x170c26e8271065e 0xdac6ee8cb484e3)) (q (w 0x3a7437188f90406 0x1b643398677132e 0x278441b83c3140a 0x15443fa82710fae) (w 0x340407982ad0806 0xd34539881e84e3 0x321c10182071082 0xab4138862d0b9a))) (q (q (w 0xdaa138c4030fea 0x21041a688f714e6 0x18ec2e68c870406 0x3cc34087f50c5a) (w 0x278441b83c31a02 0x3a72197c7d70806 0x24f450286311ba6 0x3cc1e18271065e)) (q (w 0x212c4f08d01106e 0x1f5c20184dd1e66 0x33a2197c5550aa2 0x1e743cf8753136a) (w 0x15542a9832f0386 0x30ac2018839108a 0x160c5b941c38fae 0x1cd401685e1143a)))) (q (q (q (w 0xf3c3bb8c510852 0x4c407e84750946 0x22dc276866b097a 0x1f5c41c88450386) (w 0x3b6c21541318806 0x1e743cf8753136a 0x235c2c841c38c62 0x2cba197c6e71ca6)) (q (w 0x2c8436c87bd053a 0x178637387f50c66 0x1a5c34c8ebd09d1 0x3cc6c5465b8cce) (w 0x130c28188fb065e 0x18b43198e228f3f 0x4e40ce825a91af 0x1ef42b586d90926))) (q (q (w 0x20f446b86e71642 0x34c247dc0790f3e 0x30ac59c89a90eda 0x20e447d884315a6) (w 0x24f603c879f107a 0x25be1f68a830859 0x127c539c7610f71 0x11cc1ff88c50856)) (q (w 0x1e43cf883d127a 0x2a361ff8b649507 0x19c45fe85a51061 0xbec628865b0e72) (w 0x4c441c88450dfa 0x20fc546896f0256 0x8fa17dc0791506 0x36bc0ec85991ace))))))) (q (q (q (q (q (q (w 0x139427182fa8cb7 0x196c6c080f701fa 0x18cc03c83fd080a 0x20fc09581311086) (w 0x23143b042fb9506 0x127424f883f0f72 0x139c25e877708e6 0x20fa24fc839108a)) (q (w 0x127c23b8d59127a 0x1e42158839108a 0x1bda24fc9a707da 0x1db424f87131362) (w 0x333224fc8391796 0x27fc19a48318bd6 0x24f61fb84da918b 0x1b942b581ad0b21))) (q (q (w 0xba43f445918a1e 0x1a163428b3c8dcb 0x255a3f4c4c31791 0x1a0419f49b18bee) (w 0x2e14501433f8aee 0x68c41c80670276 0xfc403c8591107e 0x20f44ab85f11082)) (q (w 0x26c440f49ff867e 0x2b4c4d349ff93fe 0x207c41e89ff197a 0x2ca24ffc33f1362) (w 0x17c44b34a838cda 0x20f465e884312ae 0x1a043eb88ed067e 0x1f5a49fc9ff127e)))) (q (q (q (w 0x24fe49f89ff18e2 0x388436549678a26 0x2b5e3718eb693ff 0x207c38184931405) (w 0x20fc3eb81a315ae 0x2b5e41e85eb0b22 0x20dc5f08f070e05 0x20fc3eb883d15ae)) (q (w 0x24fc28285eb0b22 0x1db42ac4ad792ce 0x10f4397859b15f2 0x20e442283bb176a) (w 0xcb40d18c5b0b36 0x161a1ddc591107e 0x26d409c4aed8aaa 0x1ddc6a78c2b15f7))) (q (q (w 0xfb41f88aed087a 0x20e44228c5b0776 0xeee2c8883f0346 0x1c021f6c57d0855) (w 0x68c6158aed95de 0x20e4422852f087a 0x164441f83bb0a5a 0x2fb2196c76d065a)) (q (w 0x2b4c19683bb8aaa 0x1f5c0d1833f107a 0x21042c8883f12ce 0x3de2196cad71086) (w 0x164441f81a30bea 0x331455e433f8dc6 0x32ac4718ed31bbe 0x23122c8c6e30fea))))) (q (q (q (q (w 0x20dc1b185910762 0xcfe3eb8c45067e 0x19cc2cc87830da9 0x3b4c6d589df0b23) (w 0xcfc2498cab11c6 0x259c56987d70dc6 0x13f41968ad71086 0x27c50c432d927e)) (q (w 0x13f633d86b0867f 0x19cc1e184f70db5 0x287227bc91f0c66 0x20fc0d18a4d16b2) (w 0x101432d8b4f11f6 0x1e424f83fd05f6 0x3ccc42586331072 0xbee41e832d1092))) (q (q (w 0x127e27b881f0fae 0x1b6a3c1c0711785 0x247e33a84bb164e 0x1e0c03883fd0cb5) (w 0x13f627e85e28cb7 0x3ad406c8383007d 0x22243d880830132 0xe0e0888b050352)) (q (w 0xe0c06c8cfd1275 0x26404181a909ee 0xfa1c1cb050f62 0xba40fe8a3709a2) (w 0x20c04c891b0706 0x1ec40d4811109ee 0xb6c6cf41fd960a 0x80c11581fd0f72)))) (q (q (q (w 0x139a0fec4f7103e 0x154402084ed1696 0x13f436d868f07fa 0x44432d81fd1d3a) (w 0x3ccc41e85a10652 0x207c319849f0256 0x7f6196884909ee 0x265c30e8d390b75)) (q (w 0x26f4113868f090a 0x32cc76085e5176e 0x7f442087f50b3a 0x25450141fd8c66) (w 0x1e43cf883f0346 0x212c04ac4ff0fae 0x1b6a1c1c81f13ee 0xe0a24fc5010bb2))) (q (q (w 0x7f61e181fd09ee 0x210a1c1c0b10f61 0x13fc41e81fd1efe 0x9c448744f78222) (w 0x161c62f84a309c2 0x20e4422858b18b6 0x9c65a781fd1086 0x1c8c02484bf0205)) (q (w 0x160421e8c3b116e 0x152c26c41038946 0x10942a883eb1902 0x3c3c08144e18b0a) (w 0x20e442282710b02 0x20f40fe88430652 0x212427f8f331096 0x12743eb8111065a)))))) (q (q (q (q (q (w 0x6a41e184e08207 0x38ac3dc883d15a6 0x40c0fe84ff0222 0x40e3eb83c309ee) (w 0xfac138c57d0849 0x40c29584d914ba 0x20f40fe884315a6 0x10f2081c7d709fe)) (q (w 0x274c2c544e188ea 0x164098883c89ef 0x13f619688490b0e 0x2c140d5841b0331) (w 0x2d9c4258095103e 0x15441e1812511ea 0x38ac3dc812b09fa 0x7f4421883d00b2))) (q (q (w 0x106e41f81030346 0x13f66488f551dbd 0x40c09581310835 0x210c1968849107e) (w 0x146467d410383fa 0x10ac03a8a728263 0x20e4422813108ea 0x115429581030af6)) (q (w 0x210c02c883d0806 0x14444aa413183fa 0xfac60a8d548837 0x211409887d70836) (w 0x1464081857b1072 0x16441e840308aa 0x2452098c1fd1086 0x29ca20dc58f0936)))) (q (q (q (w 0x106a2c2c103033e 0x13fc288883d0806 0x154408185850fae 0x150c0ce81fd1086) (w 0x15045ed441b8206 0x2b4c20f883c8b0b 0xacc2e6472387fa 0x2dec4d44783855e)) (q (w 0x11dc67d479f8b36 0x1e6430a8ee11a06 0x317c3a387a70f3e 0x10cc7438765169e) (w 0x20e442287470f22 0x1e4662f8b4f0af6 0x1e0e7b2878307a9 0x1614425841b0f22))) (q (q (w 0x1c8c09888430fea 0x4c60fe81030aa2 0x40a197c1b7065d 0x1dac633441b9b26) (w 0x232433580f30926 0x7f44218403116e 0x106c41e87d70262 0xcba098c1030ad6)) (q (w 0x4c4081832f8a22 0x4c61f58d688207 0x1ac4502820314dd 0x340407988b70aa2) (w 0x19d40fe88430806 0x130c41e84bb0cfa 0x19dc26641038206 0x106e1da86fa83fb))))) (q (q (q (q (w 0x90e014802f0485 0x124e1fe8bb715a5 0x301427485471b91 0x16162968b4e899b) (w 0x2a344b786c10eee 0x3cc0a4806313c6 0x367437b86fd099a 0x18c4b744cd8412)) (q (w 0x3cc13f81491ab2 0xff46fe86c08e47 0x19cc34a85e3102e 0xcd41d883b31676) (w 0x334426685510e46 0x3ca2266c65b0406 0xed4334866d102e 0x1c8c19c83370766))) (q (q (w 0x2e52391c5550aa6 0x25bc120843d0b0a 0x52437e8063151a 0x1d0c07981010c0e) (w 0x6a42668d050e46 0x210c17d865b0fae 0x20e44228b1b11ae 0x20fc04a883d06ca)) (q (w 0x40c41b832d103e 0x12447148c2685f7 0x17942ce8bb70af2 0x210c6b58633137a) (w 0x19ac3eb8b290352 0x13b427380f301fa 0x124c0818837103e 0x309a266c83d1082)))) (q (q (q (w 0x2edc65984911466 0x16164de85e50b3a 0x1f5c42189af14d5 0x181e081883701fa) (w 0x1f5c30386330b09 0x20dc40f80f301fa 0x154441e84930206 0x13ac4b98d6a8b0b)) (q (w 0x124c2668585118e 0x25441e82fb1082 0x40c40f8837107e 0x3ccc2bb84fc812b) (w 0xbee19688490fea 0x25617d80951095 0x341c17dc4af1cc9 0x6943dc82eb0112))) (q (q (w 0x222424e8dab0b12 0x6a42398095107e 0x13b2249c83f0aaa 0x124c3eb80fd07fe) (w 0x20fc08188370aaa 0x1c045338bca87ff 0x3f409c89f91c6a 0x124c251843c8927)) (q (w 0x31741ff8839108a 0x40c41b883f0fae 0x212426e8f331096 0x20fc3eb81a3065a) (w 0x124e41f87d71aca 0x13363eb81a3107d 0x27e45ac8c2b073d 0x133409c81351c6a)))))))) (q (q (q (q (q (q (q (w 0x1f5c07e84930a5e 0x40c41b8839108a 0x3ccc42580950466 0x20fc196884909ba) (w 0x12fc680839e8927 0x28f21cfc27f0e02 0x40c41b8403074a 0x210440b8dc8899b)) (q (w 0x2f4c76083390cd2 0x18c42668843042a 0x25411988450e36 0x212c3d2873907fe) (w 0xcb442484dd1e66 0x3b8210ac103106e 0x1ec410a84e519aa 0x10f43b9839f0046))) (q (q (w 0x14bc3a887630eee 0xffc29688451072 0x212c04a82330afa 0xcb442484dd1e66) (w 0x85641f8103106e 0x85420289f90855 0x20dc2a8857d1c12 0x20fc29584930206)) (q (w 0x35c0508f1c842b 0x6a4175808901b2 0x126c25387b907ff 0x8542c48095107e) (w 0x85641f84931112 0xbee44482fb07fd 0x20fc10a81a50f72 0x25210ac493012a)))) (q (q (q (w 0x20fc71587b905f6 0x1d5410ac2150926 0xffe61b828685f7 0x1f5c0d180590b0d) (w 0x85441e883f05f6 0x15443fa84fc85f7 0x101610a883d05f6 0x124e28b854b1b55)) (q (w 0x2747018a0b0705 0x1fd42498dab0142 0x340c30685170aa2 0xbec78981ab071e) (w 0x197c071865c8707 0x340c30683830c72 0x129c3dc82eb11d2 0x25441c88450946))) (q (q (w 0x11dc24d83670aa2 0x101442582fb1aca 0x85441e80590fae 0x13fc1968103107e) (w 0xcbc04ac215107a 0x158c605883c81c7 0x25408188370aa2 0x179447d8840842b)) (q (w 0x1f5c04a82150bc2 0x3cca10ac81f01c6 0x254196884915b6 0xcbe6c4809485f7) (w 0x2543738633042a 0x20f41fe8d16842b 0x19b407980fd1652 0xcbc46783330672))))) (q (q (q (q (w 0x40c41b820b0ad6 0x19d452d432f812a 0x19b441e83331a2e 0x172407980fd07fa) (w 0xcbc3168d4b0b9a 0x20dc10587d7012a 0x1b9c10a88430206 0x8560718095103e)) (q (w 0x158c37387f5158d 0x14c118432f812a 0x17cc0f5826704de 0xff420f423185ce) (w 0xcbc118884111ce 0x40c19680e306ce 0x158c31d862d042a 0x252118c843012a))) (q (q (w 0x20f441b88431eb2 0x1f5c11881038206 0x40c3eb423181c6 0x16435940e381c6) (w 0x38043de865f0c1a 0x1b4c34a86a50d46 0xbec42580e30ac6 0x2543fa86e70462)) (q (w 0x15ac7504059842a 0x2543fa821500b2 0x2562488bac80b3 0x164a071cb3515bd) (w 0x3d460f41038ace 0x8c647f8b58842b 0xbee2ce85e51879 0x1a6a196ca991661)))) (q (q (q (w 0xd92197c3770e8e 0xdde0a5814d0112 0x3ac58a83b50505 0x78c396872b0e2e) (w 0x3b3c4b142838056 0x13141be80e48707 0x2c45be82870f36 0x20340c880b50166)) (q (w 0x27241c0828686fb 0x2d40c580b316fa 0x62e050809f101a 0xdf40c58c99032d) (w 0x5840d5809f0132 0x27c4068de70142 0x32e065849882c3 0x14ec0b18a5116f9))) (q (q (w 0xb3c066849882c7 0x60402e805b0c8a 0x58c505879b0036 0x2640b081ab0166) (w 0x32a066c1590142 0x121406b40cb80aa 0xb2c16080cb00c2 0x6c06681990586)) (q (w 0x282c0b7879b02b2 0x26405081ab02c6 0x28b2065c0b302c2 0x326406540cd8a76) (w 0x15e40cb40cb8142 0xa1c0ab81639bce 0x2d404f880d0196 0x6ac0b080cd16fa)))))) (q (q (q (q (q (w 0x2443c40cb8142 0x58629f893c8013 0x10620c5c11717f5 0xe545a042c18c66) (w 0xdf601589628597 0x1b6a1c0c52b01bd 0xad472d44059646 0x106617888dd066e)) (q (w 0x162249cc691491 0x315c6ff44cd95b2 0x356474044fd845e 0x12540c844ff887a) (w 0xbd46cb4495832a 0xee61dc80588a2f 0x1fb22c2c293062d 0x3244424593817e))) (q (q (w 0x181e06488808bc3 0x36da32dc0c91105 0x252400f469b81d2 0xc4c0738d3a8e47) (w 0x1dae2b88aa48eab 0x22623c8c66912e1 0x13cc4ff479f9e7e 0xd141a5867b10ee)) (q (w 0x17bc3f7822106ae 0x3a40738aec8f63 0x319421e81350f73 0x1f5e4c587d88f7b) (w 0xc4a3f7c39b0e8d 0xe0452247918f22 0xc644e38acc8703 0x18a63dc86288feb)))) (q (q (q (w 0x3484296849d087a 0xe023dcc5870b12 0x2fd43ad480d8732 0x41e0838058903f) (w 0x23cc4c7880d0d99 0x17ac160888f0a0a 0x20de0eb840c8d9b 0x2d45074839911e)) (q (w 0x27451b8d4105d2 0x35a41ec1ab0132 0x2a447758bcf0536 0x1ebc708822b0162) (w 0x131430681ab107a 0x347c26c8971098e 0x250c29583eb0cd2 0xc2c4048df71076))) (q (q (w 0x17ac41c87c303ae 0x223c5c6879f0732 0xb04366888110a6 0x30e46a0429b8466) (w 0x12bc25a852b07d6 0xe6414d8df71076 0x20e43e18b8d0f3e 0x75c11986cd1102)) (q (w 0x384214dc2c1111e 0x17ac36587b11aa2 0x20a41ab82211012 0x1fd214dc8530536) (w 0x1641a982fd1012 0x2a5214dc8530536 0x5ca365c7870c66 0x333414d46cd938e))))) (q (q (q (q (w 0x144c1b1429b8bd6 0x8cc2e18e57197a 0x144c40647b18616 0x305c14e838c8feb) (w 0x68c3fc85890936 0x1c0c2a886d10c66 0x1645c487d917c2 0x1b8c14d85eb0f62)) (q (w 0x2fb40748d428da3 0x20842f587d68f63 0x170c72b47d78da2 0x17ac79287029073) (w 0xd7402c829b0fae 0x1b4636888211072 0x1b463688d3f10bd 0x1be613e82e30df1))) (q (q (w 0x2d223ebc3c30e05 0x17ac3eb48399e9a 0x1f0214dc6d10536 0xa9c31546d19e56) (w 0x20f618083248faf 0xf9a41fc399126d 0x21060a58e9f00fa 0x210e51b80b518b1)) (q (w 0x144c1af8b6309a9 0x21262a98ee4908b 0x212e00a8e771279 0x29c0b9817502e1) (w 0x2d459941718a96 0x184e30986ba82eb 0xef45af8e0108c9 0x1c0c1b085710af2)))) (q (q (q (w 0x1b8c319853317c2 0xef62f785c31e16 0x1f82232c2af1b49 0x21de67f850f077a) (w 0x174246bc54b16bd 0x33343f045d18aee 0xef62f78361077a 0x3724080802b0df9)) (q (w 0x34141888313031e 0xca4002895f066e 0x262c43b48e785e2 0x23921dec3bd0bde) (w 0x20c43f045ef8132 0x23ee31f8c9290ef 0x21dc48dc5131979 0x24f61cc823490ef))) (q (q (w 0x16249fc20312bd 0x14c70f44938926 0x25562628f729293 0x19e426b86870641) (w 0x25644c98ee30cf6 0x2d7c31a84af016a 0xef45a180cd0a96 0x21dc0d287b30bd6)) (q (w 0x18cc37c8363138e 0xa6c19486e30a66 0x1ecc2f58239077a 0x16843548877034a) (w 0x6260c48ac88d0f 0xec42d083d3071e 0x1c0c1b1867b077a 0x1a1c299878717c2))))))) (q (q (q (q (q (q (w 0xef414d832910ee 0x5f438143bd8bd6 0xef42f5887717c2 0x5f416087e282fb) (w 0xef62b88be082fb 0x5f2343c97712e1 0x2f220beccbd0a26 0x8a452b48778cf2)) (q (w 0x256659285888453 0x1fb24b1c6dd18ed 0x5f648d817d1a8a 0x65e05983c5032d) (w 0x65c1c689c71e9d 0x27c1c6491b82aa 0x337a4b3c19702d6 0x3a8c1f24973802a))) (q (q (w 0xe9c1d0822892ef 0x376a114c019138e 0x2eec6328c5d1582 0x1441788350f6e) (w 0x2d8a4c5c0fd0652 0x22024a5c4d51296 0x2c19249939e5e 0x233e36988cf0cee)) (q (w 0x32240ce89c70311 0x19cc33d8ce50df2 0xb043c386330d96 0x1e42f5880900b2) (w 0x3f441480730f86 0x5f414d85051102 0x1ce3548cbd0a1e 0x19bc17c8df916b1)))) (q (q (q (w 0x1ca0c4c329000a 0x271c02c40738dc6 0x1641ae85328df3 0x310a039c073135f) (w 0xd745c686190ff6 0x1cc3cf846b0dd2 0x143c282888100b2 0x1a243814073997a)) (q (w 0x11ae0398cbd187e 0x32f423586830e05 0x154c6d9446b80e6 0x302c2bb89928d07) (w 0x11ac1d8857b00b2 0xb0414d817d135e 0x1ce0398be10aa2 0x1c8a160c01b12e5))) (q (q (w 0x14bc35c4307860e 0x3c2c3ba85d088d7 0x25122e8c5050b86 0x320c75246898406) (w 0xef42bc8de706c6 0x18cc5f087030dc6 0xa6c19487870a66 0x1cc185817d0256)) (q (w 0x17444188881100a 0x39c09a43bd8bd6 0x1d046008d6c8a67 0xcdc1028329000a) (w 0x1ad22e8c2f101fa 0x17422f5c39d1c2a 0x1d022e8c2f11d1e 0x1474789371802))))) (q (q (q (q (w 0x1b2a35cc2f10652 0xa6c03986e319b2 0x162039c17d077a 0x150c67b417d86ba) (w 0xd761d9841a8537 0x273c04c84fd0689 0x27440908c4f1246 0x1cc3f889b91d2a)) (q (w 0x1f521dec1ab05fa 0x276c665441b8226 0x276c09c44fd8f6e 0x1c0e23086628d97) (w 0x134a391c56d1bc1 0x27e41cf47759da6 0x1e1e07e8e350272 0x1cea312c5790c49))) (q (q (w 0x15e4758473b8af2 0x20c633a84d68ff7 0x25ce03780e9026d 0x264e06b80330119) (w 0x283c067805519e9 0x1e3a4d7c095013e 0x22524e4c9d71416 0x14b421e875f0e9a)) (q (w 0x25fc4e3883500b2 0x126c24e89930166 0x1fc441788230b12 0xb441c781ab0182) (w 0x2ba4212474d8562 0xf5c76b874d0afa 0x4ac0d589c9071e 0x115429584fd0346)))) (q (q (q (w 0x1d36261841507fa 0x17406b82730331 0x264a139c0b100aa 0x9cc4f584850922) (w 0x26544cc83b105a2 0x139a139c1a30256 0x136c25d83eb04e2 0x1d34413851509aa)) (q (w 0x1cc095857b0a56 0xb4078427187fa 0x1c4c4da84290276 0x3b52273cbcb1ab2) (w 0x1d3672a83f71616 0x1e3c73b809909b2 0x103c20a8b0d0986 0x20bc41184e7104e))) (q (q (w 0x9c42c584a30b0e 0xff427e81ab0346 0x1d345c744e780b2 0x1d360d58e770132) (w 0x57452986e507fd 0x6ac3f8878f011a 0x126c20784150e9a 0x209c1398f5e82bb)) (q (w 0x4ac0d584e702ba 0x9c42c583fd09fa 0x57603988330346 0x3d546488c0f0e45) (w 0x9f423142718fe2 0x6ac48e8e0509e6 0x2543f884c30a9a 0x20d41fe84fd02ba)))))) (q (q (q (q (q (w 0x9ce2a88f5f104e 0x37841d8848d19e1 0xb4437280a10e3e 0x6ac4b080d701a2) (w 0x57404a87f100c6 0x209c41a83fd09fa 0x9cc2c4849b1ebe 0x2e4421440d18346)) (q (w 0x9cc2c3852b01a2 0x68c1fe8f5f104e 0x1d8c5c583f281a3 0x14b421e87510e02) (w 0x2e2c49642738b0e 0x1d1c37b8d030f32 0x2d3c62f8e87121e 0xb406e82730afa))) (q (q (w 0x4ec09c8259093a 0x68c3c184290856 0x1e64001861484e7 0x1d1c4da851f1a06) (w 0x3a1c24e84a3121e 0x68c2c58b4f18be 0x2e3c28a43ff825e 0x15f421283eb09b6)) (q (w 0x4ac2bd83ff0a56 0x9cc0d187830d02 0xff40ae882d01a2 0x26ba1ffc823105e) (w 0xec46f383d505a2 0x2543f881ab0332 0x15441fe84fd02ba 0x68c1ff813501e6)))) (q (q (q (w 0xe6c6e4875a87ff 0x1b941eb871f06da 0x1dcc0d580d705a2 0x3484296849b093a) (w 0x18c1ff85870b12 0x13f4068878304e6 0xff43f8882f1046 0x57404a882d0346)) (q (w 0x34c2f882a881a3 0x34e37286610cbe 0x5761cc8def12e1 0x2f9a139cba91bc1) (w 0x130c65b42a98aee 0x1d3c4e6436d8a0a 0x1fc407e813900c6 0xef21ffc1a300b2))) (q (q (w 0x2841ff882106a6 0x162424d8c090f6e 0x209c0d1812b00b2 0x3f453b8820877b) (w 0x6ac4ed43ff81e6 0x31145f48b430272 0xffc3f8854b0dc6 0x1641de85510346)) (q (w 0x262a20ac36d104e 0xe3414480a713ea 0x1fc43718de317d2 0x68c1b6882708a2) (w 0x20841de85510a96 0xdb402c841506a6 0x30bc2a584da877b 0x3bf419189d1147e))))) (q (q (q (q (w 0xef43ea851311da 0xfb21dec0590d02 0x3d743bb86b7136a 0x20bc4118c6509da) (w 0xfb6615840308a2 0x1ddc6a789b513dd 0x11444178823087a 0x22e424e8f56882b)) (q (w 0x68c1cc83ed082a 0x3174039882d1856 0x1b8c5cb43ed8346 0x33dc675878e882b) (w 0x110c21f854b1096 0x18c1f687d50a26 0x152c3e984da88c7 0x144c039882d08c6))) (q (q (w 0xef441383ed0faa 0x1621b6c36d106a 0x210412b43bd93ba 0x1f54089850d14f6) (w 0x6740d281a30f6e 0x3aa212bc0730fe2 0x1b8c1a982fd13a2 0x32ac4718de087db)) (q (w 0x11242b6822288c7 0x141449587e88447 0x34c35286d289cf 0x95c3f886cb0dc6) (w 0x124424780f31c6e 0x130c46184e7006e 0x88c6f08a350ae6 0x1cc1b6850519b6)))) (q (q (q (w 0x88c6f08a350836 0x34e282836d00e6 0x16212bc5751bc1 0x15e46f043018602) (w 0x139e1b685230837 0x144c61880e302a1 0x6740d187d511da 0x38e02c86810fe2)) (q (w 0x19f434885b51869 0x21144a584d509b6 0x16434088ed0a26 0x1f541ff88c889fb) (w 0x1cc416805909fa 0x1ec4753451f8aa2 0x14bc3de80f715de 0x148e0d18c5d0b0e))) (q (q (w 0x148c4da83bb0eed 0x161c29787bd01ee 0x144c3ea81a318ba 0x148e2a8882f1046) (w 0xf5c1588ec90c41 0x14b42c3456d87a6 0x1354262841a8ae7 0x20d4273851f0a46)) (q (w 0x106e069882706da 0x1b8c31c877f0db1 0x26d2273c8891bc2 0x1cc41688231856) (w 0x1cc41684030856 0x31943bb88c90afa 0x16427e87d507fe 0x20b4417882309ce))))))))) (q (q (q (q (q (q (q (q (w 0x209c20d836d00e6 0x14bc296852b01a6 0x28e406743ff906a 0x29fc01d884289cf) (w 0x25543c789c91bc2 0x144c7048dcf09b6 0x38c3db87d50616 0xffc0ce81a50346)) (q (w 0xffe20d836d0a56 0x1e3c53f803b09cd 0x382426d89c90616 0x144c6e7819d01c6) (w 0x1edc0d187d50836 0x30b406740e3834a 0x27c0b28299120e 0x1e3c0418bcc89cf))) (q (q (w 0x27c273816b02aa 0x106c05a80e31b9e 0x6740d187d50a26 0x391a071c1a50f6e) (w 0x379c67882871282 0xffc3f8839901c6 0x67441a841b016a 0x2b92071c1a50f6e)) (q (w 0x38c476814d184a 0x1edc0ce86810a26 0x38e0d187d5034a 0x38c6f0851312a9) (w 0x38e1b681a30faa 0x2b920b5c8891bc1 0x23b40a8814d0bf2 0x1b8c65543ff80b2)))) (q (q (q (w 0x264427ec3b109cf 0x1a040d4851307fe 0x1f5427e8ce087ff 0x209c1b6816b07fe) (w 0x13f6071883501a6 0x13f441083c309cd 0x2ea227ec36d02d6 0x1edc14b82a10356)) (q (w 0x208433b8ddb064a 0x1b4c5f483b11bce 0x18e437184e707da 0x1643f8882f1046) (w 0x5ac1ff87d509fa 0x34c413841b06da 0x1e3a071c0e3106a 0xa9c507809d0162))) (q (q (w 0x5540ab83af0532 0x1fc40b681731c0a 0x5ae0508c110142 0x58214bc61f1511) (w 0xf0c47141618a22 0xdb606488b08533 0xf5c4b8828b1bdd 0x16214ac397052a)) (q (w 0x7cc02c43a7874e 0x79e0f3805883e7 0x162184c30b0611 0xc8c02c435f86be) (w 0xebe45e80588647 0x162190c32100b1 0xc9402c435386a6 0xc9e1938058864b))))) (q (q (q (q (w 0x1621f6c8c100b1 0x7b402c435b86b6 0xd3e1a7805883db 0x1621a8c35100b1) (w 0xbfc02c42fd85fa 0xe861d0805885ff 0x1620f7c1ef00b1 0x7e402c41f583ea)) (q (w 0xdae185836a83f3 0xd9a1b1c30b06c5 0xc2c1b243678616 0x7ee18581fa86cb) (w 0x162100c30b0401 0xeac02c431d863a 0xffe49480588757 0x16220dce9500b1))) (q (q (w 0x263402c44fd9372 0x148e56180588a3f 0x1622dac9d100b1 0x29b402c43a38746) (w 0x188654b80588bf3 0x162348cb0d00b1 0x2efc02c46d390ce 0x1c8e5a380588e3f)) (q (w 0x162379c6f300b1 0x269402c475f8fb6 0x1ec663480588eff 0x26123decaa300b1) (w 0xc3402c47db8616 0x1fa64bc8058861b 0x162048c09100b1 0x246402c474f8e9e)))) (q (q (q (w 0x21166ae80589087 0x162433c8bf00b1 0x30cc02c489598da 0xe361c680589173) (w 0x16245ec91300b1 0x16dc02c48bf9c7a 0x21d643a80588b6f 0x16229ec30b0a79)) (q (w 0x282402c48c19686 0x241e796805891db 0x632489c97d00b1 0xc2c51b418d8616) (w 0x24a67a980589233 0x162496cc3500b1 0xc2c49d4017802e 0xe261c480589277))) (q (q (w 0x1624a0c30b1621 0x71402c4979987a 0xa961528058838b 0x16205fc0bf00b1) (w 0x2d8c02c497d97ee 0x195e32b8058930b 0xdda2c9c59300b1 0x20f402c43778616)) (q (w 0xbee17d8058907b 0x1624c5cb6b00b1 0x259c02c491b9236 0x8a6114805892cf) (w 0x1624a5c94b00b1 0x1b3402c48cf919e 0x5ae185816a80b3 0xc2e1208d610855)))))) (q (q (q (q (q (w 0x1a2a366c1d1062d 0x3a4559498d89a2 0x1a9417f867e9327 0x1be452a838c934b) (w 0xbfc1d083249373 0x140c26187748743 0x271e2888adc8eeb 0x1be23f7c3930fdd)) (q (w 0x1bf20cbc967032e 0x2aba4b3c6c11d22 0x151229bc55d0a6e 0x2a0c19949c9835a) (w 0x273e1478f3a939b 0xa7e44c829f1119 0x27324e8c017020d 0x37ec53549cd8416))) (q (q (w 0x1dc24e9c9cd0762 0x117430a47718732 0xe6435b897113af 0x17c41c0888293bb) (w 0x27d679f888a93df 0x27fe445836119dd 0x381a504c4c71791 0x349c3be4a0b86ba)) (q (w 0xd66445812b06b2 0x1df62f88d2711e5 0x1b743be8a711105 0x1cc442812b0d3a) (w 0x21444ff88271116 0x1054445435986b2 0x1df477a88508efb 0x22341cc88271106)))) (q (q (q (w 0x222c51789ff06b2 0x1df6371898a86b3 0x17e40a682ef1425 0x82c1ac835f0352) (w 0x222c0398885104e 0x23940a648f393fe 0xd641af81a911e6 0x4ac69388511116)) (q (w 0x349c2fc48f39116 0x222c1af81a90256 0x17e61ac88f305fa 0x23cc2fc8ead0835) (w 0xd66445835906be 0xd7e15b82bb12bd 0x23942fcc3011449 0x10343e048f38f46))) (q (q (w 0x73c0fc87a3027a 0x1f024c5c327117a 0x6c40d7888106e6 0x27fe4c5838f029a) (w 0x1f040d785e711e5 0x27fc288888106e6 0x262c1c781f911ca 0x14444a388808bcf)) (q (w 0x14ac4dd888091e7 0x53426a819d0362 0x4f43e082db11e6 0x39da479c8e50f46) (w 0xa1c0b281a914a2 0xfe447684d9054e 0xc8c17f830111e6 0xe3c2f38621130a))))) (q (q (q (q (w 0x22e22f3c8051316 0x239438e462187f2 0x209c0488f630c42 0x75c4eb40918bce) (w 0x179e13a8bf51b1a 0xb0626384c50581 0x1316471864713c9 0x126451380bd050d)) (q (w 0x3732310c6390af2 0x7d42e048b980ba 0xe643c848ed8c3a 0x251e1b987cc91e7) (w 0x15ac373854508c5 0x20b2231c3c3035a 0x151659d86db13d2 0x137c1ba86ab17e9))) (q (q (w 0x162421282d5076e 0x69425380c507a6 0x378404b87fb0f6e 0x10f41fb875d0e16) (w 0x20bc1f58d490ee6 0x14b444483991046 0x1e3c4b680231ebe 0x1adc35a846b00ae)) (q (w 0x19d434a8e9d102e 0xca40cc80ab0a8a 0x1fc41dc8f5f0732 0x4441e1882b160a) (w 0x118c41488270352 0xd1a02bc83311c2 0x212c01f8147124a 0x20b204bc3f7014a)))) (q (q (q (w 0xd343c582031562 0xdf418840ab8786 0x10405582ef0626 0x15e449d80970f1e) (w 0x15c1cc85510c4a 0xf0c3f8812b0772 0x22245828f5f1056 0x1c8a02bc8330192)) (q (w 0x23e41b586f903e6 0x2cec4cb878f0cee 0x2c143f882270456 0x1d4a04bc3c311b2) (w 0x1fbc5a7846b0a5a 0x18c43ce87a70e7a 0x18b436d8695102e 0x166c52f81e1183a))) (q (q (w 0x208c4178097105a 0x68c41988271ebe 0x80c23188290faa 0x20b204bc3c311b2) (w 0xf0c46c82031876 0x2ae2bb88270aa2 0x1be4153836b0f7d 0x2941fb817708e2)) (q (w 0x2ac113822b0f1e 0x2c142a585890936 0x23643f885510c4a 0x20a43ea81a30786) (w 0x285c3aa40ab88c6 0x208c1b58399052a 0xeec5b640c58faa 0x208c417875b10b6))))))) (q (q (q (q (q (q (w 0x2a7c3db41778562 0xa9e3f882891a36 0x2d3c297852d02ed 0x1fcc1e982b10eb6) (w 0xca47af882f0346 0xdd6231882082ef 0x291a1bec6e71929 0x100c48a43b78a86)) (q (w 0x37841608b21105a 0xedc4d9849b0962 0x26cc79c8c53104e 0x37821dbc6e7076e) (w 0x276c29b81b91a12 0x3f41ba41b980c6 0xf2c1be81b90272 0xedc28887d505a2))) (q (q (w 0x6e61d88c53104e 0xee60cf87610f6d 0x14443ea81b907ae 0xf4a0dcc543076e) (w 0x14443ea81b90772 0xdd20dcc543076e 0x40c4de882d07de 0x6b4460857b0dce)) (q (w 0xedc28885430faa 0x3d7c0dc8399071e 0xeea0dccc53104e 0xdd60dc88290346) (w 0xede19281f50719 0x20ac11282fd0df2 0x25c3c788d9018a 0x8c1e18b050156)))) (q (q (q (w 0x3ec07e8d4f1042 0x137441187f101e6 0x11c38040ab8256 0x13b471a8139008f) (w 0x3484296843d0156 0x208c41789cb0b0e 0x20a40d18f5f0d02 0x1882062c3750372)) (q (w 0x25b473b858b0936 0x2e4c488867509b2 0x3c58285510346 0x3143f8838d0502) (w 0x361a1dcc1b91052 0x19d434a86b70a56 0xee4192838f1222 0x1a043f8838d0502))) (q (q (w 0x154426e812b1ebe 0xee617e81b9018a 0xe9c1e5c1f30649 0xee617e83b908c7) (w 0xeda235c1f50649 0x20ac0bb8225071e 0x1e3c153809711b2 0x2f2c1fe83b9189e)) (q (w 0x208c3f882fd16b2 0x15440958f5f0d02 0x4e403481351c6a 0x31458283c30346) (w 0x25e0dc882909ba 0x1d6c743887110b5 0x39c15886f70e02 0x26541cc82951332))))) (q (q (q (q (w 0x208c4178821012e 0x4d406283751ebe 0x68c09c80691c6a 0x370204bc1b91052) (w 0x267414a80e7183e 0x5de38d827905e2 0x10f213cc4030e65 0x317c2978d590f0e)) (q (w 0x2d6417c8bcb04f2 0x4e4034809702ee 0x208c41781351c6a 0x154c1ba81a31ebe) (w 0x25e0dc8829018a 0x2ac0bbc3cd0879 0xdd40628553012e 0x1a04411882f0346))) (q (q (w 0x25e0dc88291ebe 0xbf43f885b5159d 0x208404b87d51242 0x25c3ea88210222) (w 0x27c2a582728157 0xe34444874f1372 0x257441440c58fe2 0xcec6f042738372)) (q (w 0x80c3a180f30ff6 0xf1431d80b3059e 0x22243f8874f018a 0x1f540d482730f6e) (w 0x37e2139c0ab012e 0xfdc1cf84d90976 0x2a4a13cc4510046 0x382413c878f15ca)))) (q (q (q (w 0x11442a58d59087a 0x15542a88823105e 0x2645d442798aa6 0x1fbc40542a78e9e) (w 0x2eec21e87470677 0xa9c3db81a5078e 0x378405e819915ca 0x20bc15683c504f2)) (q (w 0x154444488230fe2 0x1fba13cc5530aaa 0x37241e983d505aa 0x6941e38773087a) (w 0xe3406282890f6e 0x9cc2aa855304f2 0x1fc441780ab0352 0x6e44148f5f1046))) (q (q (w 0x2122055c0970faa 0x12843a0877304fe 0xe2c1d98dc90056 0xac41e38ad1126e) (w 0xe640d283d31332 0x15c2d08b6c818b 0x216c295852d0776 0x20843ad8111169e)) (q (w 0x26641e982b1018a 0x20bc0d283c7052a 0x6e441486811046 0xe6404b87d50352) (w 0x5aa02bcf5f0156 0x283a062c54b096a 0x1fec4d18de70dca 0x2d4257895b15ca)))))) (q (q (q (q (q (w 0x1edc0628de10c4a 0x6a405587f100ae 0x15e44480970faa 0x25e02b88e1104d) (w 0x9c16e8aff1c91 0x1d243a081a30eb6 0x208c41782b10df6 0xa544ca839907ae)) (q (w 0x2362055c8290346 0x2f5c47a84fb03fa 0xecc4108577024a 0xdac4ca80ab0762) (w 0x20a434080970faa 0x15c41384c30372 0x3162b782568157 0x1eda0b5c54b0d9d))) (q (q (w 0x126c2538499016a 0x68c31c80d10b16 0x209c06281b91052 0xe12068cde100ae) (w 0xa845c98de70246 0x3442958173171e 0x1f5434087f10e46 0x3140558691012e)) (q (w 0x7f66f08057104e 0x13cc31084af0d95 0x14ac0cc84d501e6 0x130c3f880d11bce) (w 0x3140dc88290346 0x378405e8057104e 0x1fc40fe83a70df2 0x31604b87d50156)))) (q (q (q (w 0x354068c43b0f6d 0xe3c1eb80b705a2 0x1184587878f00b2 0xfac1fa83f708da) (w 0x1fc4062854b171e 0x25c3ea81a30986 0x2ac34881b91052 0x10ea062c057104e)) (q (w 0x6e44148b8f07d6 0x26ea0fec057104e 0x6ac3db81fd0a56 0x25c3ea81a3018a) (w 0x20a2062c1b91052 0x3962068c1b901a2 0x6ac3a6878f0246 0x56461c83eb01a2))) (q (q (w 0x314224853b0ade 0x1f5402b88270d22 0x9c204bc0ab012e 0x25c41a80ab8a9a) (w 0x20a202bc057104e 0x15c41980d30916 0xfac21340978156 0x15c79f88328157)) (q (w 0x38c2a68962818b 0x20cc3f880c51052 0x1b7442140d180ae 0x1b742a7862481a7) (w 0x34402b88330d3a 0x25e04b8827171a 0x20cc07180c51051 0x3b1202bc09700ae))))) (q (q (q (q (w 0x1ba462140978722 0x34614683d2818b 0x38e4af804911b9 0x1ea0dcc669192d) (w 0x122474b407b92ba 0x144b3874483fb 0x1b8442142578652 0x143c2fb868a84e3)) (q (w 0x38bc6f142738dd6 0x1bb447586ed181e 0x9ce2a082731032 0x2e0a13ccb091701) (w 0x2c5c37e8ebf1bea 0x221c194800511ba 0x24bc0738db0851b 0xfc414683b3183e))) (q (q (w 0x63c194800504f2 0x166c5e88b55110e 0x4c413c428d85e2 0x196c138828d0fbe) (w 0x37473c413184e6 0x178213cc2f1000e 0x9cc40281311a46 0xcc425f8d008263)) (q (w 0xa361948005050a 0xbb41468b150895 0x9cc064813086eb 0x150455c86c28263) (w 0x4c45c689f484e7 0xed41d98256870b 0xb6c0dd87c084af 0x6fc2b482728377)))) (q (q (q (w 0x3240dd85110dda 0x6ee1c2813100ae 0x6fe03c8d630b6d 0x6fc16d87610f81) (w 0x15c32d87df0a82 0xe1434081bb06d2 0x4c45c683290262 0x21403f887a8263)) (q (w 0x9402341bb80ae 0x1bc2023c42d084a 0x241207cc0f501f2 0x6fe0d484951476) (w 0x21841948ab51625 0x39c0748073110a 0x34d403c81a30276 0x1f7c2f881070466))) (q (q (w 0x3cfc440868106b2 0x12e0258b1284e7 0x34d44ba827310a1 0x3cfc44081070466) (w 0x1a041ac87df0be2 0x3cfc44081a31406 0x9ce34083590fbe 0x9cc1c78cbb0d8d)) (q (w 0x41c2cd8d350a9a 0x1cc44285f11106 0x8cc79f88810dd2 0x9ce34083590fbe) (w 0x1ba41c5ccbb11f9 0x75c03988850b36 0xe3c5478883071e 0x34d42cd838a873f)))))))) (q (q (q (q (q (q (w 0x1cc4428a8f1106 0x21421c5c6e90466 0x1f6c69a8975075a 0xe7c11988050a9a) (w 0x26342e0438b8716 0x1f7c08380c50c32 0x3cfc440868106b2 0x9cc374838b0466)) (q (w 0x3140e78bc6818b 0x9cc1c5851f10a2 0x1f7c3748073110a 0x31ba062c68106b2) (w 0xffa139cb2b08de 0xb3a1c5c5f70dd2 0x86c05d863d141a 0x136426383e70582))) (q (q (w 0x1f7c0d1880505c2 0x3cfc440868106b2 0x31402b89ab0c3e 0x2ee2a686e90d7e) (w 0x1ba4361880512fd 0x121c4b1439f8a9a 0x19fc160863d13da 0xb8405d80110612)) (q (w 0x1afc30f839f0502 0x17dc039859f100a 0x15341c58c490dd2 0x4634e80c500ae) (w 0x1d0437e8aff0a65 0xe5c47582ad1bea 0x9cc0088ebb0722 0x221c2a6838b13ce)))) (q (q (q (w 0x68c374880510c2 0x31244288f3f1102 0xd643ef80c500ae 0x2ecc36d40118d02) (w 0x1b443ef40bb93ca 0x24341c785970366 0x200a062c6ed0a82 0x1504595869f1446)) (q (w 0x31402b42738dda 0x2142062c273173e 0x15a048c09106a2 0x7bc02b426f84de) (w 0x9ce180832283df 0x294c3a78c370719 0xe2e33b83208613 0x15a040c08100ad))) (q (q (w 0x2edc448426b84d6 0x223c1cfc3fd0806 0x95c4af43b783ae 0x1d8c7be82370476) (w 0x13ac07f86f10477 0x140ea81d7076e 0x3a3c59888930652 0xedc11d43b985e2)) (q (w 0x75c1dc84bf0de2 0x2cc47478ad103aa 0xbc44498329000a 0xff41018d908477) (w 0xede07e85db0bba 0xce41dcc3fd0d11 0xedc5de83b114d2 0x257a1ffc63301fa))))) (q (q (q (q (w 0x75c343442788ca 0x11962b78d408893 0xac774446f8aea 0x122646e80e3090f) (w 0x323c1a282190df1 0x312a245c34f05fa 0x1eb41c68099006a 0xd1408d84fd0b6a)) (q (w 0xbf41a9875f077a 0x1b4c06743bd8786 0xafc25a80d4892b 0x2842a580590166) (w 0x1dac3fd8b5f01ab 0xf0c11c82fd069a 0x128628a884a857f 0x13ce4448a810c8a))) (q (q (w 0x5ee2bc8e7702f5 0x128644482a70941 0x494090811b0f5a 0x148c3d983bd057e) (w 0x8e40ce857b034a 0x150c25d84d8857f 0x65c25680371a02 0x1f7c079856b0472)) (q (w 0x46c09087ad024a 0x34042018c9e877b 0x150c266805712ca 0x46c09087ad01e6) (w 0x1f941de81250fbe 0xef615f87e1033a 0xef443386590699 0x67417e856b0786)))) (q (q (q (w 0xafe29182bf0fc2 0x1c821dec86f1ad1 0xd3c47c44ad85fa 0x3502256c2fd095a) (w 0x1ac43b587fb01aa 0x12b440487c30786 0x68c0cf819d05fa 0x2cc24a40d5857e)) (q (w 0xd0462b822f0f7a 0x384404c812105fa 0xd4c3a784f28683 0xd161e182fd068a) (w 0xd141c686f90795 0x384440482fd0682 0x122c1f64341824a 0x38441e18341069e))) (q (q (w 0x150c3b043418f86 0x238c00a43458042 0x15ac373837d1392 0xd04090811b068a) (w 0x4ac0cf81a301aa 0x3561e1819d057e 0x12d46a042bf8f96 0x1a940bf82a71576)) (q (w 0x22240bd8b3b032e 0x1f0c4048e110132 0xf0c0ce819f0346 0x1eca0bfc0d5057e) (w 0x1eb445381a50942 0x1e2c08d817f0472 0x67417e83290786 0xafc09280d500e6)))))) (q (q (q (w 0x375418c86f28237 0x170c17e811b06a2 0x235c4dc411b81aa 0x1f840d287b30ff6) (w 0x35020bfc19d0ed6 0x68c3e187fb02d6 0x72437c817f033e 0xf0c72886b10ed6)) (q (w 0x46c0ce82fd057e 0x304a06ac52301aa 0x3baa08dc3510a22 0x68c3e1417f80a6) (w 0x6943f041978f66 0x32442842bf833e 0xd064c181068633 0x24b21a2c5a11b29))) (q (q (w 0xd143cd87ff06d2 0x15c78c881100e6 0x4ac19483e30396 0x2b9c1be43458f46) (w 0x21ec1f18f031da6 0x2a8426543cb99ae 0x31243fc43cb8796 0x3245c683851032)) (w 0x3c2c57c8056870b 0xfb611c850f1e4e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2089338281779071533655992570134547),(2,1491011),(4,16644776003),(5,128107601871013),(6,1805979735667294212),(8,139104932773974),(10,119860593524869),(11,127008962437172),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(19,247727118711201797),(24,44531186570352089894799742739761135621),(25,7674638256168252850309),(35,15089796977652427563026),(37,25994524856640257776566276),(39,537323407446474332455985873033),(43,1376296),(44,8117351107838545592372),(50,144294180267719673645361034118545182703620),(51,391835709717291015),(54,238713322386694149),(57,2040039),(61,653661660661974482941458300932),(64,84121834545192),(71,92369178460297),(72,8449572640197643255860),(74,15436669071),(75,3959857172),(77,14765711513),(78,8707854109071897665669),(84,108313439240333),(85,108307264618504),(93,9224444011227525922902),(95,138548733771828),(98,1139536614907363414),(100,16979533911),(101,125354057506916),(102,14698381472),(104,4161118240),(105,16980582452),(106,12281348129),(111,4612140932571314167849),(113,34088551882759),(124,14351864157159685283844),(129,1153045214430617760),(130,1652879341253935148),(131,8412152194057900466201),(141,123707340300340),(152,1139536065151549495),(158,101165338599559),(173,9224371956933029675195),(174,68726724927524),(175,824256599484973119),(176,123708816695429),(177,7637726754722842624142),(181,112712559624337),(184,112712761180333),(186,7637744775168665985160),(187,1010196854899879903752933097504),(189,122605681082501),(190,136901614182452),(191,7674597723771606499463),(193,68723033915428),(194,112710680526988),(196,3209981195395692404740),(197,8523368657784918974599),(198,1139537709519003701),(199,55528894382125),(203,1008889889078648848),(220,563017579560869933),(221,9150242665829321605160),(222,17614035657403322253988199937570127876),(223,7010514933820064710800),(224,2251609940427082846475225064292398),(225,2251609936497372866369339514888210),(226,1139536611752910900),(230,139103590449315),(240,56631627210784),(241,10773348923201055662084),(242,10773348927599370608644),(243,95119098552372),(244,1153045214363582624),(246,92919806599220),(247,125905154768936),(249,95118829854772),(250,125905692565556),(252,125905155432500),(253,774711505958502453),(254,1044962122311278799),(255,1026915284316102788),(256,1026915284114505781),(265,10846928735012546469894),(266,144296838723706290810476723457673614516228),(267,262470492369517728868474404903),(273,126458535805143),(276,8523413684433934409780),(278,819750800968704134),(279,1035923583082487942),(280,19949194669693524028571654),(282,279256165937225769),(284,1335320),(285,67704458016831057846247465),(289,37936372719621),(295,56631426015279),(296,9224444012877531635902),(299,262462330939517593770287841284),(300,53331481591816),(301,1153045214564843680),(303,1842030525804879918),(305,59928820097061),(309,8560118003803140194344),(311,8560118009300698333224),(312,16980385844),(313,101166076813364),(316,262474117966281354402810994707),(317,2150190453584401461496005454520324),(319,14647106643980540108804),(321,2150183032291100057640057381781525),(322,17614360247760827874246398087079804932),(323,102266259734690),(326,2150190459931630967371980058451972),(330,68723033874464),(331,139103322087612),(332,17181663415),(333,15101264019),(334,1153052362061512877),(335,1134975282261442614),(338,828762947891413044),(339,7637681717626050486324),(340,140751918170274),(350,8032106581893267862889342724923406),(351,123155503128593),(352,14161658060),(356,8191345249715840295062),(357,68725651234869),(358,1040455773099253903),(364,14905446627756126642193),(374,56630687752199),(381,127008962355252),(382,12282388532),(383,12550823988),(384,12013690932),(387,1017926779175133331),(388,7674575205773469614132),(389,71939609680689989180268552),(390,125906363686964),(396,1139528365683712054),(397,548888),(398,103916265316404),(399,8781695141208057888974),(400,103366442500148),(401,101167016476724),(402,103366039732276),(403,103366442385460),(406,47832447131655),(407,37481238784529428497416236),(413,123617277219021112790482961),(414,7181353014),(415,936843840987472014),(416,564531791480667681391997427737),(417,32040334703973305313345580),(418,4340923454337207387191896781021209),(423,101717107875892),(424,101717107744820),(425,136901614297140),(428,117658012811350),(429,101716168220724),(430,1751958533391704108),(431,61026586763311),(433,833265997897203765),(434,1116994424628641845),(435,1116994424628510773),(437,1116994423688986677),(438,68177841971287),(440,548905),(441,53330340814865),(442,17614360247757502848577566295843840004),(443,614083548195143309218762858549),(444,4501284810151336271898),(445,105016045478050),(446,15101190334),(448,7969556445325311778857),(449,28412966742138079974432772),(450,9335079445721494347863),(451,15504023715),(452,8449626711987856973876),(453,138001327259700),(454,95669055668276),(463,1031447466413318215),(464,12550701108),(465,1139514621251829812),(466,4058747614811174461495),(467,12684992564),(468,8707908163813708087502),(469,16980090932),(470,139100905988258),(471,101166680678452),(475,71939646596776401702412313),(476,127558851551271),(477,53332153065504),(478,8301859080971817771140),(483,563003284902903825),(484,563017029805137953),(485,8302003215400877211780),(486,68725986926624),(487,31133455808764603409833993),(492,80273342496835),(494,16711868566),(497,887298196832829572),(498,896305396087570564),(499,950348591616016516),(500,124804368744580),(502,9187491959239768465476),(503,463923544016216089),(505,1459221259950268420),(509,125358017388676),(511,8560329703766784139289),(514,8781690632658748948646),(517,463918594066161671),(518,2751758353),(522,16711606425),(523,126458200178887),(524,17614360195764928077464281604348329988),(525,101167351906356),(526,126458200121478),(527,123709958054086),(529,14499438108649850052614),(531,17614340000019892293831591029203410984),(536,136903896260761),(537,192420978090061),(539,110016861820443818581393452),(540,9298190405637694103591),(541,53330877554705),(542,15053020595190753755202),(544,923326993851793540),(546,32038969451241121964507145),(547,932334193106534532),(548,563009333827641385),(549,108097937136992260),(550,986377388634980484),(551,119860593524899),(554,6241755206),(559,2535563673064706714421764238442528),(561,97868145795124),(562,8265145765950108827744),(565,1031427680707649588),(567,1008928926507565152),(570,56630687965263),(575,463926292258414633),(577,16980304068),(579,166646381895917574),(580,2287643992259031138325),(585,7969961817128853094452),(587,968387732090126486),(591,619039843300095640392799936662),(594,30239724142609),(596,1035946124077375622),(604,53330475032593),(608,262470492332655769768214151186),(610,137454860067006),(615,122060220588185),(624,1010191112391524742975638306882),(627,16711803070),(631,7181492262),(632,8781650082668976988326),(634,127008962699471),(635,309514329667076999896671682592),(638,136901479923764),(639,67798659881706363680014104443079622673),(644,423386197419933721),(651,549493036447866899),(654,441403896880578610),(655,1153058409375260724),(656,7674638247921580048519),(657,12282175540),(658,1040457422635385037),(659,1004423677880828044),(660,1153060609472258168),(670,9334737104521325355032),(675,68726255411245),(683,71939646596773111691591876),(684,88255311515560969450618884),(687,1134986279256268809),(694,2150158270771006118242927549612052),(697,563003286044237856),(706,490925348289355796),(710,999917328870793351),(712,1153046311928127575),(713,138546787024920),(714,262472003489930288054682533909),(715,16980385945),(719,15436906723),(721,9298127387684947132540),(723,53331616104480),(728,122407539720160235898421252),(730,101167016550452),(731,16980049972),(743,1117020816129425449),(744,309517049565559564241887109145),(745,31133566502751391032377410),(746,8191322758105713942663),(752,1139537163924217958),(755,13429792686745225437225),(757,563017027187785773),(759,689133765847523414),(762,1153058409173934249),(764,10067533876),(765,391835709247488007),(768,58830785126470),(770,16980385975),(771,1139533865389334624),(772,17614238573116594006839822205619388460),(773,1012666085185398941849200246788),(777,563000536124063789),(778,1639370194458083372),(779,16980590828),(787,8389484597),(788,123615875086331373792002073),(789,1135037413527748780),(791,201218077802542),(792,201218077605934),(795,1044962122311000230),(801,1040455772629491847),(804,69521425955105635693084806),(806,15302590611),(811,100616321048628),(813,1139536064412590180),(833,563003285842878544),(834,75567051253923803100029062),(839,1126017567943016582),(840,14429610036),(845,2150158270771006118239077379776518),(848,67627347927127),(851,162185414819886),(853,37782953708079925550268453),(855,563005483322351657),(856,100617260679318),(860,2535563661880814667870792604524569),(862,140744938217535),(864,2150098843603716459575852614696964),(866,1139548160719028412),(868,1157556511042060466),(870,270245117720600596),(882,102266460979345),(888,1751936540138848260),(889,828760199649312820),(890,1769950938648330244),(891,1787965337157812228),(892,103915527094324),(894,1823994134176776196),(895,463926293466570784),(896,1842008532686258180),(897,9445795942808457617584),(898,31133049948863736154619920),(899,3318025),(900,3318029),(903,3318031),(905,3252501),(907,3318037),(908,3350805),(909,30239724142614),(910,101165338640520),(911,1139532763797667892),(916,3219749),(917,3252517),(919,3350821),(920,20771337619641134942900394858547036164),(922,3252519),(923,67102393575601130919706694),(925,1126013719048093846),(926,1769972931565568044),(927,1135034664748851407),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(934,118211325599877),(935,97317651882036),(936,14352044320389790793794),(937,14499618272979467206722),(939,37480611536681379444654146),(940,7969556445325915815973),(941,3910993502292410744876),(944,15101296785),(946,3252549),(947,3318085),(949,120409275236502),(950,55530035027973),(951,215511728767022),(952,995413171164913717),(953,14942340130748496445506),(954,8449622216636043550926),(955,14610298737421724516418),(956,213862461325358),(957,307041169856054303300241326088),(958,136903694426164),(959,569517405508717460693048934452),(960,83020040822866),(961,56629546836000),(962,3318111),(965,1040435979809603719),(966,80273342496875),(968,563009331076177940),(969,32947139744644019507281964),(973,1026900988382969956),(975,138555176222816),(976,1134987379439861884),(977,963850593599782998),(980,819735405523927094),(981,1035908187637710950),(982,684627416702812184),(983,1008886589873487968),(984,887312493034127412),(986,36558130864622579898908861108215889952),(988,20771337609746078179342376382230691865),(990,1031425481684066356),(997,15503990967),(1000,6899911046515666501794),(1001,108308808261640),(1003,1135037413527748797),(1006,54429382639636),(1012,101167352021044),(1015,1842040974185308206),(1017,53330340872217),(1018,9187167668176599556137),(1019,126458804142182),(1021,932349587208978577),(1022,6493974569610130817159),(1024,8449581671041633067068),(1025,16846127300),(1027,10625756965009499553808),(1030,972846245767192617),(1031,140754200223913),(1033,16980386007),(1034,9445746394417134674080),(1035,68727664844845),(1037,59928753053704),(1039,309517048680097833205337784356),(1042,8781690634855623720968),(1048,16846094532),(1051,55528894308369),(1052,138846172930059760117774951260976761077764),(1053,454900949786730537),(1054,103365100068916),(1055,68723168157716),(1056,534853873785734690390368469137),(1058,1031424930250530868),(1059,391858250309730311),(1060,53332421566486),(1061,119861264629893),(1062,25994340362177373765050388),(1063,2150098844208105591415719610859524),(1069,68726724984891),(1073,2150098844208105591415721020260358),(1076,17614360195764021198591594200123359236),(1077,1117012568181407864),(1081,88255274414892394825711620),(1082,9150616485490188025908),(1083,125359561048196),(1085,1116972980930379896),(1087,9445804950009323200717),(1092,219),(1098,999903582894784564),(1103,262473816140686350512724017158),(1107,1008859096713429016),(1111,22542538645512),(1113,8389492795),(1115,56631157776466),(1116,896320791733747847),(1117,454917444944371744),(1118,103366442246196),(1119,828757999954968628),(1121,972895731106570438),(1122,391851654649405462),(1123,463909248217456662),(1124,56631157776406),(1125,136904097587398),(1126,1071984270166614182),(1127,77380034154976126392827956),(1128,16980336856),(1129,53327991848977),(1130,67624126308374),(1133,16846127320),(1134,34088551882774),(1135,140751381299362),(1136,1761433),(1137,17181663422),(1138,84122774044758),(1139,32040260853936719080628262),(1140,32040039506532928642973762),(1142,1044961020786090036),(1143,123705327009928),(1144,15101255830),(1145,68726724927508),(1146,999917328870719671),(1147,101167352037526),(1148,101167352135830),(1149,1153048513301045438),(1151,22542538678277),(1152,38484316323845),(1153,1992356458997280194564),(1155,6789226006446373806088),(1156,30240126828564),(1157,3726683684792017559557),(1159,262470492037476332793191841836),(1160,9224371938238915772578),(1161,101167015632948),(1163,55528894136325),(1164,9298149899636374077493),(1165,8191084039837471350836),(1166,16980312274),(1167,1071972722542305350),(1169,105015642783906),(1171,16980385999),(1172,1126024165750923316),(1173,16711983320),(1176,123709555343513),(1177,77380550686333686760734917),(1178,101166009729078),(1179,32989040254996),(1180,855784546461073543),(1182,562984041973194793),(1183,91813382119477),(1184,76170444090417765539774517),(1185,454896551270432809),(1186,127558852591782),(1187,9150233644883486670889),(1188,8781690626611434561671),(1189,990910677626429492),(1190,126457663250599),(1191,5839020087),(1192,90712930852902),(1193,13221101638),(1194,1794264),(1195,16712007896),(1196,2515281263461018213571061480964128),(1198,6510329873),(1199,34088551882790),(1200,16980336855),(1202,83572547723273),(1204,310770916827136005),(1205,454892702644117542),(1206,14094467165),(1207,68726255362056),(1208,68727664902197),(1209,29138736037893),(1210,32989040255012),(1211,8560329691126360490116),(1212,1044961022799355956),(1213,16712007864),(1214,138001058660404),(1216,8301967182757513920662),(1217,463926291520200745),(1218,116010826104884),(1219,16912310364),(1220,77380034150470326601253037),(1223,140754200363223),(1224,68723637919776),(1225,238718270792998917),(1226,563003283896442905),(1227,138000387637410),(1228,68723033899040),(1229,43985163067417),(1230,30240126844950),(1231,16980418780),(1232,83015275585544),(1233,122058341351574),(1234,124258908332084),(1235,38487470710809),(1236,1648374095245066310),(1237,130307430326404),(1238,26391030702085),(1239,8486398587000874860689),(1240,16711876777),(1242,1787965337627672585),(1243,463901000940527624),(1244,8117351107838545633332),(1246,127008962691278),(1247,1126024165750956179),(1248,57430765657770602478772260),(1249,56628540219439),(1250,563009333827764284),(1251,123707407483033),(1252,140752589668557),(1254,463909248687333417),(1255,55531914272813),(1256,69822218027972258880102425),(1257,9445732821486113579049),(1258,262463237744567271133242507268),(1260,120960708337765),(1262,13429792702690895503404),(1263,1121522216464916676),(1264,391858252256043033),(1265,55528357437448),(1267,30238717452295),(1269,117661570228358),(1271,5050896936657462951421728132603945),(1272,140754200363161),(1273,14497235037),(1275,16980435134),(1276,47832446869511),(1277,391851654179504153),(1278,1044961022799282309),(1280,71939646587759314225987749),(1281,22542136057878),(1282,137454927200439),(1283,454892702174330888),(1284,125358822285444),(1285,262473513798528459466831339524),(1288,563000534983155732),(1290,103910358720529),(1293,53332622442513),(1294,22542136057876),(1295,999903581619470359),(1296,454892702174330905),(1299,15973728443),(1300,68725651431484),(1301,139104932970718),(1303,16711983257),(1304,999903581149773966),(1312,140754200363233),(1313,26391030841369),(1316,14497276100),(1317,136904768676024),(1319,495452589698629654),(1320,113811198836890),(1321,936844940499099784),(1323,69823804902881143901438114),(1324,15101255876),(1327,60480052568102),(1328,60150848751903525773131908),(1329,8449626720234194182304),(1330,56630419439654),(1332,391851654649405465),(1338,9445746394417134690464),(1340,1071983720075149383),(1342,118761349783685),(1346,463918595072901142),(1347,463926290647785513),(1349,123709958054038),(1350,53332153065480),(1351,16980418748),(1357,53330877685777),(1358,60480052453414),(1359,8191178622027722571921),(1360,125358352932996),(1363,8781650092566125265041),(1364,118478530806414892184436742),(1365,16912310325),(1366,990895283188793477),(1367,123709958094993),(1368,56631627538470),(1370,463893304023654407),(1371,12349366324),(1373,62871005538427247334113413),(1375,1153045214430625952),(1378,1153048513099432098),(1379,1153043562075881634),(1381,14430011545),(1383,6789226075725002719382),(1384,68723168157732),(1386,1787980734951243780),(1391,990910676150042756),(1392,127558852821158),(1393,7181320242),(1395,12819128441),(1397,734155465248194585),(1399,47830903496711),(1400,68726725304412),(1401,563009333827960868),(1402,140754200223928),(1403,2150190453584585897409895756611588),(1404,463918594938707993),(1405,14647012049694654382098),(1406,9297848144166682435708),(1407,14647012062339038109700),(1408,495452590638030889),(1409,68177841807427),(1410,1499283),(1411,1955571067137462280200),(1413,14698152076),(1415,1026941675413930144),(1417,25994340335139282386731012),(1418,47832917008403),(1419,34088551653395),(1420,463901001544704022),(1421,463926292795285545),(1422,1117015317564457080),(1423,122602459422742),(1424,15503991003),(1428,463924642386993193),(1430,1139547059999326328),(1432,391843407506776071),(1435,16912310332),(1436,463926292795170823),(1437,137454457438398),(1439,563003834994483255),(1442,1117010915222388856),(1444,2068969203979667413389927084244996),(1446,15101288601),(1447,8389361723),(1448,1338760365869130634451910846971913),(1449,90712461066248),(1450,56628540227631),(1451,490947890089598984),(1452,2435204416456364179460),(1454,15101214916),(1455,981897982155882520),(1456,29140078370836),(1459,16980361406),(1460,262462330902642123870004674578),(1462,269902968788186869195566759980),(1463,247720521641435143),(1464,90713736273973),(1466,56631425687559),(1467,1843353),(1468,59380540940324),(1469,56631426277455),(1471,1044962122244161712),(1472,59380540940356),(1474,2435204417556077133828),(1475,56631426146372),(1477,56631627014151),(1478,139103523110999),(1479,14765711556),(1481,108312969494662),(1482,1819512527466668073),(1483,140754199961753),(1484,56631627604047),(1485,9445872507299181199522),(1488,262470492037476332793527459884),(1490,15101255833),(1492,932341890627543180),(1493,16980345020),(1495,1044962122311065775),(1496,981902380337037398),(1499,15504023750),(1500,43985028849689),(1501,68723436609568),(1502,130857119236286),(1504,122060220711062),(1506,56631627382820),(1507,463901000940683289),(1508,125358822801540),(1510,113809185407112),(1512,463924641380319239),(1514,118761349234696),(1515,118209849516210),(1516,121502545199136),(1519,1026940576305135822),(1521,9445804950009457393862),(1522,68726255534157),(1525,30239724216352),(1527,16711909591),(1528,16711868509),(1529,16712007895),(1530,68723436593188),(1532,999903579136122950),(1535,68722496970784),(1539,463922444504588329),(1540,53332622385169),(1542,2535563673064743729522496907083842),(1543,2072781),(1544,936844940499099788),(1545,1013428675763691673),(1547,17181917359),(1548,945845540334829628),(1549,56631359037508),(1550,463924644199129120),(1551,144296838723706290810476723457673614475268),(1552,56631426162767),(1556,8486475169637499846790),(1557,56630687506451),(1568,129757876101284),(1570,16711983288),(1571,6789122479188201316485),(1576,2150168177918503742550628370685956),(1577,1843415),(1578,16711950520),(1582,563003285842878496),(1583,68725651120160),(1584,75264081708555524902273188),(1585,2072751),(1586,53332153065494),(1587,60480052543575),(1589,53327991848980),(1594,140752388079791),(1595,1153060607727730850),(1596,170161456337575601869779096912309474443270),(1597,123709823795353),(1598,67627347927078),(1599,563017029805056045),(1602,53331011903505),(1603,60480052568151),(1604,140754267463902),(1605,47833252306965),(1606,5839020054),(1608,139103120883874),(1611,563000534513369133),(1613,574474002032855403502871437362),(1616,125908847050885),(1618,972895731106570390),(1619,140754267463870),(1620,140753462108350),(1621,17181565118),(1622,3910993502292410728487),(1623,999917878962176135),(1625,15504023718),(1627,14497235149),(1628,828762948495523990),(1631,8264965587876461969504),(1632,131398552535110),(1633,391843406902722585),(1635,125909182644429),(1636,77379738957527501103087750),(1639,999917878962151559),(1641,8560050449808729710601),(1645,16711868612),(1646,29139474259987),(1648,391847256133115929),(1651,69218973049151613246545970),(1654,14314894102872073764880),(1657,16980304025),(1660,53327991848968),(1661,32040076422541273222185026),(1664,56630687973398),(1666,47832447107091),(1668,923334691372802184),(1669,10773348927599706152964),(1670,14315123789751604518916),(1671,137454457438383),(1672,67706598095883976588689504),(1673,1008890439305035872),(1674,981897982155816976),(1676,68727664771117),(1677,68722496839697),(1678,1152978135294599193),(1679,15235514564),(1682,119305065381912),(1683,136903760986136),(1684,252559716987521837668862312452),(1686,262463237744553761983627837444),(1687,2150158270771006118240178636439596),(1689,71939646596753318401589398),(1691,1134986279256858705),(1693,2028404386586195586886435954900998),(1694,262460819745340580137078677510),(1696,1008926177124515936),(1697,262470492037476332790507159556),(1699,14905446626106859135008),(1700,53332153065540),(1702,454892702778335252),(1703,15089828501747556081668),(1705,130306893258912),(1707,463918594536169497),(1708,119687567288493311217205314),(1709,7674638256168252833927),(1711,9224444015624163000482),(1712,1071983720074371111),(1713,454892702644117512),(1715,1071983720075411495),(1716,15101100185),(1718,391843406902665236),(1719,1040453574143393927),(1720,463904850171043881),(1721,67103316034363518663991304),(1722,7181492294),(1723,15504023591),(1725,995364241152581668),(1726,2072825),(1727,463901001746030614),(1728,53329065615382),(1729,3800452665381587591193),(1730,26391030824985),(1732,140753462108223),(1734,68726724976693),(1735,1010196854899879905402200621122),(1737,15101255863),(1740,1031414484353220741),(1741,436896996302069785),(1742,51682885427219),(1745,1031415584334331928),(1747,60480052510807),(1748,144296838723706290810587421937615168020501),(1750,56631157776435),(1751,55531914207237),(1754,9334786668309637005398),(1756,855785096552431751),(1757,34088820334630),(1758,2545947948336170573830),(1759,391843405828792327),(1760,262474118076930293647676858374),(1761,13221224527),(1762,67102983902946036691419280),(1763,982950687764386498554651525143),(1764,1819512527802261548),(1765,127558852821190),(1768,1135026966690889852),(1772,127006881947814),(1777,17181687983),(1778,139102583545977),(1779,12819202210),(1781,88859848212345678522023959),(1782,68726725247029),(1784,148374577907780417635271600271236178001926),(1785,2028404387190916764624879892971526),(1786,1819512527668027438),(1787,563000534983155748),(1791,6494042131851214160008),(1794,1139531663682060433),(1796,122060555886739),(1797,14966947936),(1798,139103053660256),(1799,10847144930335655264275),(1801,51132458631176),(1803,454892702577008665),(1804,9445795929614452318384),(1805,17181942009),(1806,88255274419400942389723140),(1810,846771848440135813),(1811,1116976830361927800),(1813,6510313489),(1814,391843406298685460),(1815,1117016417612955768),(1816,1044962122311327951),(1817,136354408792184),(1818,17593863946245),(1820,84122774044726),(1823,2150175607069896720337864199553028),(1825,495452590436704303),(1826,882800645727387781),(1827,16778911919),(1828,1677901841),(1829,1035927981732978822),(1830,1135007721545826428),(1831,9150598490336890814584),(1834,125908847091845),(1838,1071983718196207782),(1841,563003282755493913),(1843,495452589698260999),(1844,122609238196278),(1845,1153060609606402210),(1846,1044961022799544357),(1847,136904834859108),(1848,8818399452329718177942),(1849,1139541013356273826),(1850,837764099563708551),(1853,67102135271651103980306574),(1854,7969880749585170899077),(1855,1153060608331407522),(1856,436900846203306001),(1857,53329065615380),(1858,16980582607),(1859,1783494178089844768),(1860,15504023623),(1861,1044962122512392367),(1862,8707854109071898083473),(1863,562979093835259945),(1864,26391030841351),(1865,74959046177398833338679416),(1868,17593863929873),(1869,1677885457),(1870,1130507972356915350),(1873,15571148963),(1875,53327991832584),(1876,1153043562679861410),(1877,69823804943402543954854023),(1878,824242854582845526),(1879,14905446626656480796713),(1881,727939572700690847966047551493),(1884,105015642783865),(1885,29139205824517),(1888,15504023687),(1889,436883251869720593),(1890,32989308690452),(1891,30830818381368988665061396),(1892,29140078297108),(1893,2072637),(1894,30240126902292),(1896,6014296167251048366201),(1897,125908712800453),(1899,53330475188249),(1900,15235514437),(1902,75868876875959185482023074),(1904,1459221260218761286),(1907,15089733919008555704326),(1910,71939794175235349114642608),(1911,166646381761675270),(1912,2213857015963320467462),(1913,1771072091856388112390),(1914,454896551404675113),(1915,101167352037529),(1916,1153025965124411430),(1917,1071983719874216099),(1919,2150183035314890539879303909785666),(1920,1116971880478351369),(1921,1794211),(1924,53331011772433),(1926,17181565103),(1927,56631157809239),(1928,3800484196624749502471),(1929,68725852823612),(1931,77378262682007271071334422),(1932,463918594066292761),(1933,77379443273623589295218710),(1935,14430011485),(1937,16979878009),(1938,860256254814494745),(1941,32988100501521),(1946,563005482315694121),(1947,563005482449936425),(1951,2040033),(1952,1013428677844287623),(1953,10939768893),(1954,118209782366374),(1955,51133398310982),(1956,129757943210147),(1957,8191322743263783567505),(1958,21442624430087),(1960,67103316034363519268028441),(1962,16980304079),(1965,563009333156831302),(1966,67625804152854),(1968,7895895594564756512854),(1970,56629546967087),(1971,16980263108),(1972,14497120403),(1973,33550569483644323670048772),(1974,120957017677964),(1975,1459221260285812740),(1976,1031446924644434117),(1978,29140346839060),(1979,968375087236694163),(1981,2211045117290069552543043582017568),(1982,1459221259547115524),(1985,120409275179158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3924245c7610041 0x21ec573834d01e6 0x7240e583eb07da 0x1e8c1f1823908d2) (w 0x34743d543ed8796 0xfb43d483451bb2 0x10fc4f581c90472 0xf2c3d183850f42)) (q (w 0xd161f186e707ea 0xfea1c2caf90f55 0x17c452043cb868a 0x3c0c22743ed8dce) (w 0xfb443d8ae706fa 0xd161f183450796 0xf2e1f18db51039 0x269c02b8cd30851))) (q (q (w 0x177c21d83fd0042 0x7245c983eb07d2 0xfb61a287af07c6 0x17b402b86af020d) (w 0xf2c3cd83eb07da 0x15ca1f6c3450f5e 0x1d2c3a984699e26 0x7847a183d705ba)) (q (w 0xf8c1ec878d0346 0x2e043078bc50526 0xfac21d859b170e 0xd143d7879b0f56) (w 0xf2c1f687ab0682 0x1e6c1a287af07d6 0xd0628289b08527 0xa4e1f182930471)))) (q (q (q (w 0xe121e5c23907c5 0xf2c14983eb00e6 0x3cc1a68368870b 0x2bac5018ab70762) (w 0x7240e581a30d5e 0x1e841c282330256 0xf8c1f58233171a 0xa4c3cd83450f5e)) (q (w 0xd343fc43858796 0x7240e580f301fa 0x166c5c385d287db 0x18c13485ed0f56) (w 0x183c1f688490272 0x1fcc4e283b105a2 0x1e840d18f4315d6 0x2e4c1f583d90192))) (q (q (w 0xf2c3cd83e30392 0x15c14983450f5e 0x1d401043ed870a 0x2e4c031826905d6) (w 0x15c2fb83cb0392 0xf8c1f68819070a 0x1cc3e987aa870b 0xe141f183ed1032)) (q (w 0x194463042938526 0xe163fc85f506ae 0x1b8c47184e71da5 0xd043d18ce10762) (w 0xe1414983e30472 0x17c42dd83e30392 0xd065c983e90526 0x1b8c4c78af90f45))))) (q (q (q (q (w 0x1cc3d5823907d6 0x15c14983e30be2 0x82c02b43418682 0x147c0be87a913f6) (w 0x1e8c2018239156e 0x1cc3d585f117e6 0xd04371829307c6 0xa4c1c383e28683)) (q (w 0xe1e7a183e2870b 0x26d42c18b750271 0x10f43bb80470e02 0x1aec5c3852f0a5a) (w 0x3a41c386b50cca 0xe143d5860d01ce 0xfac1a287af0472 0x11e1f1878d07b2))) (q (q (w 0x1ea403183310271 0x15c2e4830d04d2 0x93c1688b950c62 0x1e940d18aeb0fe6) (w 0x14b43328b870ee6 0x1aec42d86b50a5e 0x16cc0238325071e 0x1eac0e481cb0c1a)) (q (w 0x1ebc1498239070a 0xfac5c983e3068a 0x2baa023c78d07b2 0x280c079836902be) (w 0x1ebc0e481cb0b06 0x15c09583e3068a 0xc941c78c190682 0xf8c0e58b930646)))) (q (q (q (w 0x31fc21b415f8986 0x1e6421e852d0d2e 0x57c07380e90e02 0x1e8c20084070946) (w 0x15c57c89a71772 0x1eac0238f490be6 0xf643c68239070a 0x16841a287af07d6)) (q (w 0x2842023c3e30526 0x160c50e41cb870e 0x160c216424f9772 0xbac13480630276) (w 0x93e12780570be6 0x840e48b930396 0xfac14983e30876 0x93a0e5c3450f5e))) (q (q (w 0x3d0c35d41c98392 0x93e2f985bb0c1a 0x2be45dc815f0f45 0x72c0e4824f00ae) (w 0x10ec1c280210f56 0xf8c5c983eb07d2 0x8e41a287af0526 0x2072023c3e3008e)) (q (w 0x21ec1f180471e46 0x57e24180478682 0x11c0e68b8d0f45 0x203a0afc7a102be) (w 0x1e8476888190dd2 0x3a14227415f82be 0x379440c8c0f1e06 0x3d9a0afc7a102be)))))) (q (q (q (q (q (w 0x1e840af83e7008e 0x7262ba8cce82bf 0x65a0e5c56508dd 0x6d46234197857e) (w 0x40e3738102839b 0x1492127c603065d 0x4c55d4293887e 0xcbe2fe8792861b)) (q (w 0x244a1a0c6a30989 0x11c78f43458732 0xe1e1ef8594870b 0x246a1e5c5fd16d9) (w 0x50c02743df803a 0x50e0da8840809f 0x26e2153c013054d 0x7540de43e38356))) (q (q (w 0x7561478b6c837b 0x2b3a147c59b1e21 0x15a1f6c329126a 0x15a1b0c69306c2) (w 0xb9402b442d8bee 0xb9e173805685cb 0x15a0f3c1e700ad 0x17a402b44378be6)) (q (w 0x11be2f68056889f 0x15a1abc35700ad 0x91402b42eb85d6 0xb861708056848b) (w 0x15a16fc2df00ad 0x93402b426184c2 0x2260448056849b 0x15a043c08700ad)))) (q (q (q (w 0x1fc02b4085810a 0x7b60f6805680ff 0x15a1aac35500ad 0x94c02b434f869e) (w 0x86610c805684a7 0x15a10dc21b00ad 0x88402b421d843a 0x7ae0f580568443)) (q (w 0x15a0f8c1f100ad 0x91c02b425584aa 0x97612e8056848f 0x15a124c24900ad) (w 0x87c02b424b8496 0xd6e1ad8056843f 0x15a0bec17d00ad 0x99402b426784ce))) (q (q (w 0x9b6136805684cb 0x8b202bc26900ad 0x8cc117422d8466 0x7fe11981fe845f) (w 0x23a0fdc23303f5 0x8cc1b4408f8466 0x22e119808a84d3 0xdaa046c2330119)) (q (w 0x8cc1b143698466 0x8ce119836486c7 0x2f620e1c5ff0385 0x14045c781cb0aa2) (w 0xf94023813901e6 0x72e03c844107ce 0x72c0d18d930f5d 0x179421b84a90f5a))))) (q (q (q (q (w 0x193c30e82a88397 0x1eb45e381cf0b7e 0x1eac0e587a91596 0x11c1f484370bca) (w 0xfa47368bc68397 0x15dc47a4365808e 0xf943d683650f52 0x11c56581cb07ce)) (q (w 0xdae1f28bb686cb 0xd961b583650f55 0x57224ac1ef0b79 0x16f4250c60d039e) (w 0x57c223844d0752 0xfa402381cb092a 0xa8c0fd41cb86ca 0x522151c5b90b7a))) (q (q (w 0x37da1b2c7ad1c72 0x10dc2de44ad92da 0x132e0958238898b 0x11c5658ab10f45) (w 0x1bca266c2030f36 0x73c0af8ad105fe 0x1ea2279c1c7050e 0x13343d5822115a2)) (q (w 0x73c0af81eb03ce 0x91c10e84f28a4b 0x2b440af42478a4a 0x13cc0f784cc89e7) (w 0x91e0e782470f56 0xea424a860d02b9 0x1ea411087ab099a 0x73c1f4815f048e)))) (q (q (q (w 0x71c1258447089a 0x145426b4247808e 0x137402383e70256 0x1c1424d83088497) (w 0xa12266c1a90112 0x3fc11f8d1900e2 0x231c105866d0cca 0x1ea42668b29139a)) (q (w 0x100c7158d150a46 0x11040e7878d07b2 0x57c0e38447089a 0x148c11642858f5a) (w 0x178c23781ff04fa 0x1eac5db86330bb6 0xfa412587ad050a 0x71c1f3896d07ca))) (q (q (w 0x294a279c7af008e 0x197468a825d0356 0xb8431d849b094e 0x26940d182870b16) (w 0x2d7c08381e70c56 0x13cc3d181cb1596 0x1aa41f4804712da 0x111c226844107ce)) (q (w 0x13ce0af87af038e 0x3b5c1eb82b1103d 0xe643c682010512 0x73c0af8ad10346) (w 0x14546bd84d28403 0x73c02382010396 0x57c1cc87af07ce 0x111c220844d16be))))))) (q (q (q (q (q (q (w 0x1ab428b4201838e 0x2ac413d8af70622 0x1ea430884a90f46 0x36bc5438b7917ea) (w 0x57c3c683d903ae 0x57a269c59b0b86 0x80c77b45178732 0x12a41aa87a31562)) (q (w 0x24da254c4d30b86 0x2e1a269c975090e 0x1a5c283890f0eb2 0x34043388b3f0f46) (w 0x166c5f2878d07b2 0x384225452582be 0x77426985248a67 0x24dc4ba81df0a66))) (q (q (w 0x4ac2cd82f117a2 0x77c1af8e4283bf 0x166c25487a90a2e 0x1ea458d84cc83bf) (w 0x38ac1428d150cae 0x77c4b68acb0f46 0x11041f3812b008e 0x77e3d78447089a)) (q (w 0x16fc594860d15e1 0x11c4b68285098a 0x57c1f3812b07d2 0x1e6c0e587a30806) (w 0x31e2142c7af03be 0x199468285550732 0x100c594820b180e 0x2dc2254c2f105da)))) (q (q (q (w 0xa1425484c50a2e 0xfa4023878d07b2 0x72c3d187af02be 0x16e2142c1df0f36) (w 0x11c21b84c50942 0x1eaa250c15f07d2 0xf941f481df1b96 0x15ec0ef87aa8953)) (q (w 0x12a20efc4a10f36 0x12843cd81df08de 0x35a43d741df8af6 0x77e02384cb03be) (w 0xe640e583810f35 0x4ac3d185070472 0x112a250c1df02be 0x19bc17a802d108e))) (q (q (w 0x75c4a1883b062e 0x25b46f644cb8256 0x12b40e785bf0c1a 0xf9c265879b095b) (w 0xfa402382390732 0x12840ef815f0256 0xb0e161822c83bf 0x8f2250c06b13a9)) (q (w 0x80c682823f088a 0x2c6c3d586330bc6 0x11161f4878d07b2 0x133617e83510641) (w 0x8b41848653182d 0xc942f181470cee 0x73c2548633064e 0xfa458d84450f56))))) (q (q (q (q (w 0x6a468a8b4f07ca 0x1ea426c852b1c56 0x11342238441099a 0x1ebc0af8acb0f46) (w 0x8e41f384d70a22 0x111602381df0256 0xa143cd89bd0f55 0x144426687a9088a)) (q (w 0xf9c26b8acb088e 0x77c023812b0472 0xf1409f8190888b 0x59417180b3019e) (w 0x6a422286f902d2 0x14ac2238e2b1a2a 0x113422084d90f5e 0x8e41f384d70a22))) (q (q (w 0x33e02381df0256 0xa143d5846f1b95 0x1adc34a89290f52 0x14ac28883e507d2) (w 0xf9c26b80cf09b2 0x11c0af812b0472 0x295c3d5416983be 0xbfc14281e7048e)) (q (w 0xd941c78345064e 0x34540d4808902d2 0x1ebc067835b1c56 0x135c26c85110a56) (w 0xf94220844d088e 0x11c0ef823907ce 0x33e095815f07d2 0xa8a0b4c4370929)))) (q (q (q (w 0x11bc57041918be2 0xf942ed41df8442 0x91e1f486331d46 0x1cc2142c04719b5) (w 0x385c6b18bf50092 0xb8e03c81d71442 0x179411f8af70f55 0xa8c1ce8395061e)) (q (w 0x39c171879b095a 0xf6403c8a1d1406 0x130c1f480470f1a 0x33c3d6815f00da) (w 0xc3e23782468547 0x13dc073852f1a85 0xa3c60e890b113e 0x11a418787ab0b36))) (q (q (w 0x1e6c1eb8ed70562 0xe641518201098a 0x1e341ec857b0346 0xa140af83e9008e) (w 0x2962151c0cf0f5a 0xa8c3d78345808e 0xd961cc8a108547 0x33c3d68e9b0915)) (q (w 0x36345ab8bf48883 0x346c795879b00ca 0x842568075033e 0x12ac25884b70582) (w 0x11c3c683d90936 0x110407380e907d2 0x33c3d6815f0732 0x2afa010c2a30f46)))))) (q (q (q (q (q (w 0x150c0d680210dce 0x19613d81828043 0x75c0368e631562 0x6460c8879b0346) (w 0xfa4023878d07b2 0x843d782a30f46 0x1eac0af80cf0f5a 0x10b44bd444180e6)) (q (w 0x184a220c441088b 0x1bf421e8dc90a5e 0x39c4f38c650e02 0x38b462e844d81d2) (w 0xd5c3d480fd07a6 0x1eb40d1878d07b2 0x843d78399019e 0x110415187a302be))) (q (q (w 0xf6403987ab0322 0x1e8c1f480470f1a 0x1ebc06787ad0546 0x3a1a0c8c15f0042) (w 0x1bf437b8b950bce 0x1b43cc886301ce 0x11061cc862900ce 0x3a1c16e852f09fd)) (q (w 0x108c37b87010e96 0x11a444f80e901ce 0x265415881a30732 0xa3c18787aa8917) (w 0x1104262879b0916 0x8044ca82950562 0xf640d181911332 0xfa4023815f0f1a)))) (q (q (q (w 0x33c3d680210f5e 0x25ea010c2a30f46 0x3c64010842d02fa 0x1cc3d580cf0f5a) (w 0x1ebc0d189068323 0x10b41a9807918aa 0x840c887a90a3e 0x21ec37180cf0f5a)) (q (w 0x64414287a28323 0x2adc0e5419190f6 0x33c3d6810704d2 0x13740c886810042) (w 0x3702100c3450f5e 0xcdc1c38b590006 0x3cc09a871b1c6a 0x154426e82ef0a02))) (q (q (w 0x11dc78984f68007 0xf947a182858b16 0xe141ec855111ea 0x1ebc0d184c302be) (w 0x161c06787ad068a 0xd143d781a3070a 0xa151c0cf0f5a 0xc943cd89e7079a)) (q (w 0x8041f281cb08ee 0xe4c1cd8f430b16 0x161c14284f3071e 0xf640d182a30f52) (w 0x57c1c286810f1a 0x1eb40c883450f5e 0xe2618021019e 0x13b425e8b7b0ba5))))) (q (q (q (q (w 0x166c20180fd13c2 0x12f430587a68397 0x30ac20185d31352 0x10ac142cc210403) (w 0x2f943b681cb079e 0x1eac2cd83d90806 0x57c06787ad061e 0x266a0e5c0030f46)) (q (w 0x100c5f28daf050a 0xf6412387ab0b36 0x1e8c0af80cf0f5a 0x57e3cd81cb0006) (w 0x20c41f38efb1409 0x18cc3e5851509ae 0x33c34080470b9e 0x1e6c0e581910006))) (q (q (w 0xce20afc7a902be 0x82c5808d830d7a 0x150c28a424781fa 0x11c64488311006) (w 0x33c00181910d02 0x14241f28d66850b 0x18cc14285511df6 0x72c1f482470f56)) (q (w 0x33c3d680030f46 0x9a455b824a848f 0x33c3d682470dce 0x1e8c0c886810042) (w 0x57c19481cb0006 0x36f409c415f8f36 0x1e406a8067143a 0x5c3d58af90397)))) (q (q (q (w 0x840af816907b2 0x33c3d6804707d2 0xdaa123c0030f46 0x1eac2f285bd038e) (w 0x5a412387a91e32 0x8400187a302be 0x11c1f480cf0f5a 0x33e2638b5c808f)) (q (w 0xa0afca5f1145 0xe1aa80871eee 0x37120b4c61d1881 0x49435883c3092e) (w 0x91e4238b48838f 0x92e1e18e9d1675 0xd1c1b489d1053d 0x1cc194849f0cee))) (q (q (w 0x92c11083c309ba 0x19d459d42858fda 0x1972142c3c3050a 0x71c1748623096a) (w 0x175c20781451ba2 0x13ec47a83470bb2 0x19d433b86a3132e 0x92c11382851676)) (q (w 0x118a0a2c81d0786 0xe9c71241c78cee 0x6060bc8de70302 0xebc4be8e470719) (w 0xb9c17082868497 0x281c250896a850b 0x186c1fa85c0853f 0xc3e3b48f7c8547)))))))) (q (q (q (q (q (q (q (w 0x14fc1a2c3f51d19 0x2ba1a3c61b0966 0x1c3c06781910082 0x22d468d8745014a) (w 0xe3c1b782b9052e 0x67c4568f2b07aa 0x30c063847b05b6 0x12c430d84710126)) (q (w 0xd1c3e6819f05b6 0xfd428887eb00f2 0xea2049c50f0a7e 0x10fc30d84371a3e) (w 0x24c29f83f50886 0xa8401c81fa8127 0x2672057c5bf08e2 0x19ac07e89e10b8a))) (q (q (w 0x31e17783248187 0x2a12067c115008d 0x3243f641158806 0x7ee0408046833f) (w 0xc4c14bc02b03c5 0x1cf41ca82f317ea 0x14fc5af42b98e52 0x1245a443478a6a)) (q (w 0x245c09b82f504f6 0x288403c81d71a9a 0x43c084804686d7 0x35fc2168956870b) (w 0x1cc448812510a6 0x139a1c3c3dd01e6 0x20242d08bc90302 0x13542a58d4107ba)))) (q (q (q (w 0x1cc11184c3070e 0xfe408e8190870f 0x29241ee8387111e 0x152c6a088c30822) (w 0x225c039822309aa 0xfd426d43878986 0x7dc40043a98a96 0x1b8c1b041f787f2)) (q (w 0xf760858a6087b3 0x16741f3c1f113f9 0xfe452443e9889e 0x110e04a81988883) (w 0x2922231c4c31851 0x8840014471806e 0xc040f783228007 0xf6223bc35b0c9a))) (q (q (w 0x21c0a8447b885a 0x9bc725826a8917 0xd2c10c82868943 0x12a656789230606) (w 0x642256c2e704dd 0x6640aa81571cea 0x144c23d4191832a 0x2c6c20a885288f7)) (q (w 0x1056039889108f6 0x105620a8a2f111d 0x1fa223dc071047d 0x31c19944b383de) (w 0x31e193835b040a 0x79c16982050479 0xed4063838d039e 0x133442982ad1012))))) (q (q (q (q (w 0x31e15688090df2 0x2c545aa84271be5 0xbc411a80e307a2 0x11bc13640e3876a) (w 0x344425442058442 0x9b40f581f1043e 0x297c447843704de 0x1f0c04482051122)) (q (w 0xb4415982af05aa 0x5220f8c3551012 0x87c1828047010e 0xec4088834b11f2) (w 0x7c44cc83d1033a 0x3b4a0f8c39906aa 0x8d62de85bb0682 0x16642ce85c91121))) (q (q (w 0x1dc3e187fb046a 0x26640ce888f12a2 0xe641e883b10482 0x225c26e86071132) (w 0x179444842b3882a 0x25ac44782b3153a 0xf4415a82bb0222 0x38c42981f105a6)) (q (w 0x224c43280c70732 0x225c26e86071132 0xe5476240c7882a 0x13ac23e84e883e3) (w 0xaee3b283f28567 0x1dba16acb1f09e1 0x2ac445b82b90902 0x22640638893153a)))) (q (q (q (w 0x105444b84dd0c0e 0xc140ef8890860b 0x223a0efc67b05fa 0x224455883050966) (w 0xa240ef83490442 0x77e40483550952 0x11bc31982211a65 0xc9e07988f6860b)) (q (w 0xc9c1018a6503bd 0x3cc18288910806 0x45444841df86aa 0x2d3a08ac2030442) (w 0xa243a9873d08aa 0xb543188eb90f3a 0x232431684bd0902 0xb562018a4f1a02))) (q (q (w 0x2514466808707b9 0x11bc3198205060a 0x77c08a82d51122 0x2264449880910ca) (w 0x137420a88970c0e 0x2f2208ac355018e 0x77e02384c71966 0x10a43b487591edd)) (q (w 0xbb420187010856 0x11c06d81df1122 0x18c0408087028e 0x73c1cc886500ae) (w 0xd6c568883f0056 0x181c44c811510a6 0x77e20a889709ba 0x2244473818f06e9)))))) (q (q (q (q (q (w 0x77c21b846f111e 0xbc4568883f0056 0x4ac449835b0732 0x181c44c811510a6) (w 0x77e20a889709ba 0x11d41318f5b0ba5 0x994031842b0852 0x11a102c403039e)) (q (w 0x21c12e82d584e6 0xcac146425d8102 0x7b4689871c851b 0x2b4412e8265060b) (w 0x22442cd8be5040a 0x219421b846f111e 0x181c44c811510a6 0x77c20a889709ba))) (q (q (w 0x2a8431d865c840b 0xdfc26c82871356 0x79c09f80e502ca 0x11dc18088bd03de) (w 0x73c0238ad1098e 0x9b41338081010e 0x226440481df040a 0x137420a88970c0e)) (q (w 0xb52072c11510a6 0x77e04080870492 0x11bc4478ab11121 0x2b441824205886e) (w 0x181c44c826f039e 0x92620a889709ba 0x257c1d88155037d 0x2240ef80471a26)))) (q (q (q (w 0x80c1248081010e 0x2674080848683bf 0x77c1ad8ad1107e 0x214c0728203040a) (w 0x181c44c812b022a 0x39626e8415112e 0x379c4ce80f3037d 0x80c40488bf02ae)) (q (w 0x214c08884a8822b 0x20241268245022a 0x192c32a86d4822b 0x13c689814c837f) (w 0xdd2027c1a9010e 0x814447889103ba 0x4ac449843708de 0x2b4441f802b05e2))) (q (q (w 0xb841738809071a 0x1374303889901ca 0x9aa0efc415112e 0x73c0ef8de7009e) (w 0x214c1c6815715a2 0x225c30388990fa2 0xb8408a84dd082a 0xb9c404828505d6)) (q (w 0xacc67d404f81ca 0x367425f8f130866 0x225c303889910ca 0x37243c284dd082a) (w 0xcc438b80eb1126 0x224c0ee88e71b92 0x2b4401583990256 0x225c26e86071132))))) (q (q (q (q (w 0x1e040ca41df882a 0xa8c2f58e0b0cce 0x223c65988910506 0xc4c1e8815703be) (w 0x6741788ad11bce 0x9841cc899910a6 0x13c1ad835504aa 0xa1417582e1022a)) (q (w 0x202407282d105ce 0x181c44c812b1126 0x13e26e8415112e 0x80c6a08e9d0e75) (w 0x6a412081111112 0x1ac2072c07705b6 0x2cc058867b045e 0x1fec0cc8235137a))) (q (q (w 0xa8c0888e0b035e 0x13c26e80e50f86 0x370c67d40e58546 0x1664306845d0b7e) (w 0x2fe439b89710d6e 0x22dc07985511e26 0x179444884031a02 0xe64449886501ca)) (q (w 0x225c26e86071132 0xb5c77940e5882a 0x2fd417a845d065e 0x211c0c1815d1bee) (w 0x16841e180e5039e 0x22641cc80c70256 0x8cc26e88970c0e 0x34b208ac415009e)))) (q (q (q (w 0x2fd417a83f10c22 0x250c41d8449108e 0x31c449886503ae 0x225c30388990732) (w 0x27020efc4dd082a 0xcbc14482d71246 0x37dc5fa82ef08ba 0x392102c3990306)) (q (w 0x814072c1cf0786 0x8ec42980c71012 0x181c44c804f111e 0x81626e8415112e) (w 0x214c10280e502b9 0x77c44781150476 0x225c3038899009e 0x3b82072c4dd082a))) (q (q (w 0x1d9c4488c210812 0x11743cb8c410ee6 0x27740e7888f0c1a 0x3a3c4a189710d6e) (w 0x199c33584bd0306 0x224c43280e50cde 0x181c44c8399009e 0x39626e8415112e)) (q (w 0x36077800d0e29 0x45668288ff065a 0x32cc00b820310a6 0x394027812b10ca) (w 0x456105811483bf 0xd444228cbf0835 0x77c448811510a6 0x394027812b10ca))))))) (q (q (q (q (q (q (w 0x77e09588a6822b 0x11fc68288ff1ed5 0x2ce40ef820b1602 0x39402780c710ca) (w 0x3722102c115111e 0x4044fc833913c6 0x3bc38887170de2 0x2ef453c40ef9a0a)) (q (w 0x2c542a884eb0762 0x346ce84bf01fe 0x3607782030412 0x16bc077c5991049) (w 0x23fc01680250406 0x34453402583b2 0x8144488633004a 0x21940728115111e))) (q (q (w 0x36027812b1126 0xecc012cdaf0d81 0x12fc19b8335102e 0x219433786670cd6) (w 0x137430388991126 0x1bf2072c415112e 0xce43368dc91b5e 0x80c1968d05066e)) (q (w 0x19cc34a85e3102e 0x2264027889310ca 0x105444b84dd0c0e 0x205c01241158c66) (w 0xce446a866d05ee 0x2cec1d88b15066a 0x13a41fe8551022a 0x224c43280e509d6)))) (q (q (q (w 0x13743038899009e 0x960ef8415112e 0x36bc1f8807101dd 0x80c23d40e58c66) (w 0xcca072c1d901ca 0x8f40e98257057a 0x2e546e48dba81df 0x1dc056411585ae)) (q (w 0x224c08a824101de 0x1bd438686f70dfa 0xe6c36040ad90ca 0xb6c0d340ef8726) (w 0xcc407783d307a2 0x1e9c392862f015a 0x40407287010de2 0x2194448802501fe))) (q (q (w 0x13c063812b1126 0x225c26e86071132 0x13c58d81df082a 0xe6c403402583be) (w 0x21cc11e807703ca 0x1bf43928727022a 0x4ac44988650de2 0x181c44c8d05065a)) (q (w 0x2b620a889709ba 0x17941018b530b79 0x2b2072ccb30b3a 0x394448820b12d2) (w 0x77c027842907d6 0x3be012888f073e 0x80c1058cb31121 0x223c0778071015a))))) (q (q (q (q (w 0x9602781df004a 0x7c40eb845d065d 0xc5c5b088f31422 0x13c00680250732) (w 0x225c3038899018e 0x1ff2006c4dd082a 0x39c427402580fe 0x7742d6404f800e)) (q (w 0x121470c40ad8c22 0x3be47087e0818f 0x303c706846518ed 0x22643038f551012) (w 0xa1c0f3826e822b 0x301a0d3c21b00a6 0x2e3a0e9c9d30aa2 0x74a0ecced30a96))) (q (q (w 0x87431b41d38806 0x1dc4db41df88de 0x31e06384f883cb 0x10dc30e82e70cc5) (w 0x10dc0f785c0840b 0x158c7a086488413 0x10ac23a82008437 0x100c1e78be50eda)) (q (w 0x186c10442358b36 0x179443f423b9da6 0x2dfc14e8edc847b 0x3c6442f42458c66) (w 0x123c10d42499156 0x130c281841f0db2 0x6c010424d8ac6 0x99a12ac015003e)))) (q (q (q (w 0x5402341a7834e 0x12ac00ac01f0036 0x12c4311865e803f 0x4c00c802084af) (w 0x29d400a425d803a 0x7a6281881503d2 0x19bc25e899318a1 0x7ac0b44261916e)) (q (w 0x9ae0f585ba82d3 0xaf604080870041 0xc8a085c10b0835 0x49c15242d583da) (w 0x220210fc34f043e 0x79c45f42a5801a 0xc064d78de685ef 0xc160f1872b0f29))) (q (q (w 0x52193cd090029 0x852195c4970ed6 0x3543ec43419d92 0x191c36d43498346) (w 0x23b433982a91bce 0x10dc2bb84950412 0x1d5c28d851c8413 0x2e64487434b85e2)) (q (w 0x11a41d98a0b08be 0xe644c88295079a 0x2b4401582f116aa 0x21c0234375907e) (w 0xe8417081a704de 0xd6c1398437117e 0x273c6e441a783de 0x1dcc3f783d707a6)))))) (q (q (q (q (q (w 0x1bfc15c426f887a 0xac416e874b0ea6 0x26544cc829508d2 0x4521bfc1a30732) (w 0x106208ac8990dbe 0xecc6e48a0b0b62 0x2b441cc829507a6 0xc1618289dc873f)) (q (w 0xdf41eec8e30029 0x2d400a44098dce 0x4c60628130882b 0xe32213c2b71a79) (w 0x1f1a17bc35b05ee 0x80c13244338356 0x7c419788f284cb 0x11961828bf48893))) (q (q (w 0x1124074875b0d32 0xae43a582dd078e 0xa543f983d30562 0x5215cc3990346) (w 0xb760d78f830ff6 0x112614a857f192d 0xe0a23dc60f1bd9 0xac17882830892)) (q (w 0x12b2141c83f15a2 0xa943f0444983ce 0x38c4258801488ff 0x158c6448673048a) (w 0x343a24acb210dce 0x9b2254c1df0ce6 0x9b623782e1043a 0x167400b83b710a5)))) (q (q (q (w 0x5d6172817485c3 0x3ac244835d0e21 0x12b613c82e58056 0x383c37b44b783ba) (w 0xa144c444c58e6a 0x15ac5138ac517c6 0x1b9c590846f0c66 0x2cc16f82ce899b)) (q (w 0x876320821d078a 0x9f41e08e711abd 0xf5475783d289a7 0x13a61068e9089af) (w 0x127a162c2c5045d 0x49433b88f70cfa 0x2694143449f97ae 0x13c6556832489d7))) (q (q (w 0x21ca1d3c3a708d5 0x23fc07c812f0e4e 0xcc61988dc681f3 0xcda1aec35d1a19) (w 0x217a17cc2f901ba 0x3b04161446b8786 0xbc474742c39966 0x13e6161885489e7)) (q (w 0xed41d983990d71 0x364041802089ff 0x12d437280b102aa 0x66454f8195014e) (w 0x6ac08882dd1346 0x36608882dc814f 0x6561538083064d 0x21243b985551d01))))) (q (q (q (q (w 0xed46e487410662 0xdcc25c83c70726 0xb760d28bff05b6 0x5412b837b0d8d) (w 0x27dc7398b9b0a82 0x2c8431986e7124e 0x2c8411e801484af 0x2b4211ec6330dce)) (q (w 0xd0463543278912 0xcc60d182f116aa 0xff421089a11781 0xdee03a8b508683) (w 0x3b82193c327107d 0x14643da44218ece 0x13742c585890a56 0x14e400a4517879a))) (q (q (w 0x303c7aa8c910a33 0x5b40aa80208a37 0x152c050807f010a 0x11a010c2eb1a12) (w 0x2d4091811d0066 0x8400a832b095e 0xc9c44482eb0762 0x1fb41ba819d032e)) (q (w 0x2aac47087d90fca 0x47611c851b000a 0x11c0b3847102a1 0xd6c65784770926) (w 0xcae26185070136 0x14045a783fd0685 0x184413781230a5a 0xfdc2d58c1d008e)))) (q (q (q (w 0x2e3c2cd81e107d6 0x5411d854b0fc6 0x1f9c26188890d22 0x1564394879c86eb) (w 0x1f8c1f5859b1352 0x11c60118e55171e 0x317c10483430fc5 0x11c429584d1169e)) (q (w 0x14041fe8411008e 0x146c2c984c309f6 0x11c623986910fce 0xe3c2348f7b0d69) (w 0x1b6c33b8695064a 0x2eec02381ed0302 0x11c407981230e36 0x1a441ba84730c72))) (q (q (w 0x146c2c987e7079a 0x11c050802486eb 0x11a012c74d002a 0x2d415384990822) (w 0xbac0128639095e 0x6740cb83df1112 0xcac3ec87e506ea 0x3bc11c8005023a)) (q (w 0xa4027837a823b 0xa624e85a71ae6 0x9c49b83910661 0xa2c6e4404f8346) (w 0x3b5c1eb89750473 0x13c07386fd1bea 0x279c178802716aa 0x68c00288ab10be))))))))) (q (q (q (q (q (q (q (q (w 0x16a421d837e809f 0xae41e68bf51b1a 0xa5400288570eb6 0x68c4cc89950562) (w 0x39c4f386fc8657 0xcac41f80271b92 0x68c0278995052a 0x265a027caab000a)) (q (w 0x2d416786db067e 0xec41018639095e 0x8446e899d002a 0x6740cb812d05d6) (w 0x39c0748889073e 0x22444298899107e 0x97428d8aab009e 0x13e08e812b000a))) (q (q (w 0xc2212ecf230a35 0x11c3e7807f0356 0xfac23083f70876 0xcae348854b171e) (w 0x166c31889cf0209 0x94c4fe88a302be 0x2f416787f30406 0x71c192838d071e)) (q (w 0xecc36d8bbd0cee 0x92c23983b1076a 0x4ea082c1ed1162 0xf545ac89c306f6) (w 0x8c0828b1701a2 0x289c142858d008e 0x1a4419580150c72 0x68c4f384c31112)))) (q (q (q (w 0x3461fc82088047 0x217c45580050045 0x8e08e804f04ba 0x4164a6805b0a01) (w 0x15e0f7843700ad 0x162c62f83410685 0x3074137852d169e 0x68c1e681e10b36)) (q (w 0x16c028805682bf 0x2402028c4110a02 0x4ec6b98b850682 0x1eea02dc4c30272) (w 0x10ec02380630a42 0x11b41fb828500b6 0x269414783eb08c2 0x152c2cf8855171e))) (q (q (w 0x1426180150476 0x826348888910ae 0x1eec129c1ab054d 0x2154147805b00ea) (w 0x8242c6804701a2 0x1426188570d22 0xbac0d580248413 0x5411d87c504df)) (q (w 0x2762195c8890d22 0x57e0af89870a56 0x11c06882530f89 0x57c195858d0d22) (w 0x130c4f3805b00ea 0x68c002820904ba 0x18c3bf87c682bf 0x1184142805b0876))))) (q (q (q (q (w 0x2e3c4d289e707d6 0x5411d854b0b3e 0x1dfa11dc8890986 0x18c03a87c7095e) (w 0x289c14289e700b6 0x8240af823b0c72 0x47400281a30046 0x9bc3e14023809e)) (q (w 0x2224348805b00ea 0x57e429800513ce 0xf7c44482eb0049 0x4ac0af819d032e) (w 0x1d412987c2804b 0x1634348805b008e 0x11a0afc9e70986 0x6740cb83df054e))) (q (q (w 0x214c012858d02be 0x4ac00284c30046 0x11a011c11d009e 0x4e00e80130032) (w 0x237200cc1a11d31 0x101200ec991025a 0x23744ce83b10406 0x18fc207850101e6)) (q (w 0x25642c540258986 0x8e0098022809f 0x126c25a855f1ae5 0x222400a86230cba) (w 0x217c3f680250346 0x2384319851b0986 0x2574676411d8026 0xac401488e90ea2)))) (q (q (q (w 0x26543f98469079a 0x13743ec83990346 0x146c55580050986 0x12b441f40298026) (w 0x200c59d415f95a2 0x26542a584610762 0x222400a86230cba 0x474014802502be)) (q (w 0x11bc2e1851b1556 0xa1c144828511c2 0x8c2548633144e 0x2bfc4ce40258026) (w 0xecc10187410053 0xac00e8267076a 0xe645688937039e 0x224c42988990fc2))) (q (q (w 0xa141438289004a 0x23842548a2706ce 0x1a04011863308de 0x9600980050a36) (w 0x2cec5de81df132d 0x5208ec0130c66 0x19ec59d8e3102e2 0x1be40238325038e)) (q (w 0x130c6b786911112 0x289c14381e70026 0x8c319846f0952 0x168a011c013004a) (w 0x24445de8e9d07ce 0x146c140863b0432 0x171a012c013086e 0xc0c31686c90b32)))))) (q (q (q (q (q (w 0x944cb82870db6 0x4c2618eb91d52 0x9d41e58d8c804b 0x9430e826a83cf) (w 0x16642cd88a3086e 0xf0c28d88ab0e6e 0x130c09288f507fa 0x10ec21940258026)) (q (w 0x16942d487370fca 0x1a646c6802b060a 0xa543ad8bf503e2 0xe641eb83d30562) (w 0x133c0ce83c30652 0xff426e8329067a 0x130c47a80950332 0x82601281250786))) (q (q (w 0x1cdc3ad859b08c9 0x2134074829517f2 0x1f841cc878307a6 0x67401282091122) (w 0xff404a80090332 0xf0c09288f509f6 0xcf426784c30d02 0x2626e80230652)) (q (w 0x9611088cd1e89 0x8c004863308de 0x47c16a80468013 0xbf41a7821f0836) (w 0x932004c0230012 0x11bc24a402382f2 0x23c40f480230026 0x24f2004c0090dce)))) (q (q (q (w 0x2c1c50e402389fe 0x372426b417980f2 0x2dbc16b80f50dfa 0x264c0d181791406) (w 0x23843f680f585e2 0x146c004885f1162 0x368a0bcc013000a 0x1f8c17c82030416)) (q (w 0x2b4441f8ef505ca 0x1f6427987e70732 0x7a60bc800911c2 0x269c3bb82e30575) (w 0xf3423480e7093a 0x28740368f510682 0x130c1cc81a31406 0x1431382098012))) (q (q (w 0xb120bcc17903d2 0x6ac0cc81450082 0x34dc2358b1311ee 0x1b47a880f301ce) (w 0xda40d18a03143a 0x137419484c30d02 0x133c00487ed06e2 0x51600981790a36)) (q (w 0x49447a81ab0885 0xf0c1cc83730f66 0xca419e84c30412 0x240a2837109ba) (w 0x127a0a2c179099e 0x133c1b481450786 0x516340800902f2 0x3ba0bcc9af11e9))))) (q (q (q (q (w 0x8ba077c8930046 0x19dc02f84d3093e 0x49447a8bd711ee 0x133c1b4805f8786) (w 0x130c34080ef10a6 0x146c0a288990012 0x9a42db40ef8026 0x68c5b7805a828b)) (q (w 0x217c0f4c00900f2 0x14077851b0b26 0x342c55a42098026 0x1da4378872f09d2) (w 0x269c01683f30ec6 0x128c09c834101ba 0x16844558a1d1ea2 0x41c03c89d101aa))) (q (q (w 0x137428d859310fa 0x82400980090986 0xe24275420981de 0x2cc76980150b3a) (w 0x14040cc8497012a 0x1d3210fc0130986 0x175211dc1ab054e 0xc2411d80470246)) (q (w 0x126c25387b30356 0x93600986910986 0x140400a80551a11 0x8ec02381230b1a) (w 0x94e0ce81970e9e 0x1a44444824d0a2e 0x3bc26188e10fce 0x97600980050412)))) (q (q (q (w 0x3c4135c7190ed1 0x3741a080011efa 0x28747a88a0300b6 0x14261834904df) (w 0x41c2d080790256 0x140f4800909ba 0x87a0f4c0ef04ba 0x35bc09185010602)) (q (w 0x1d3c0d5823b008e 0x4c44486910986 0x3541268516843f 0xc6c26e8329067a) (w 0x82407781e9099e 0x130c06a826e8413 0x137408385a100f2 0x82400483710012))) (q (q (w 0x16a0f4c0ef03d2 0x1e4429886513ce 0x3bc00488e10fc2 0x1a44444825303d2) (w 0x4c47080ef0986 0x8ee009871e8413 0x1c5c5ca82631165 0x3c44d38a43047e)) (q (w 0x3741a080010092 0x28747a8813900b6 0x219444984c301aa 0x1f8411d889900f2) (w 0x240778209099e 0x262bb8c5303d2 0x251202dc1b51a11 0x11421440ef8442))))))) (q (q (q (q (q (q (w 0x342420a80d6808b 0x22417580d78356 0x7a6257801481e3 0xbac104cd0901ae) (w 0xcfc2ba8e7a8477 0x6ac09284af016a 0x83411f424d8026 0x2bf406b406b80d6)) (q (w 0x642129c15902aa 0x4c04c809f1bce 0x8ee0d5823a813f 0x3a6c09d87bb00c6) (w 0x129c07887cc84bb 0x303c58e40f18936 0x1f32131c0131922 0x14ac131426f9436))) (q (q (w 0x1faa13ac52b17de 0xfac60d428191c2 0x3a437b8b8f0eee 0x21744f3883f01ce) (w 0x14b42978879115a 0x22d414088a90346 0x2e3a15dc52b04ea 0x1f3478084a70156)) (q (w 0xff404a81990356 0x15dc1e1812511ea 0x14ac14082bb0986 0x73c49f8266812b) (w 0x2bea055c2f10306 0xed41d9874115fe 0x20fc75d80e70156 0x21e4456885d06ce)))) (q (q (q (w 0x11bc0d1812b116a 0xa141438289004a 0x18cc2bb8a270952 0x9d4140809508de) (w 0x349426a40258026 0x9204ac4c309ba 0x15dc02f402597e2 0xa4c435405f8026)) (q (w 0x8c42e40ab89ea 0x4ac1b484c300be 0x3a7204ac095115a 0x1b5c6648675020a) (w 0x1cc1e1812509ce 0x2fbc04a41058dc6 0x3dc2012c52b004a 0x304470240958aea))) (q (q (w 0x9bc0d580a1096a 0x154458e80130346 0x99e2958025116a 0x9445a852b1921) (w 0x22d2133c2670026 0x99c3f5802519e6 0x15dc082402597e2 0x15bc0bc8f4a820b)) (q (w 0x5e600981ab0992 0x225c28184c313e5 0x11a012c02517e2 0x272400a426780fe) (w 0x40e0d681030dce 0x1b3213ac2df1bfd 0x101c34d4281873a 0x14141c342938802))))) (q (q (q (q (w 0x6860d0826e8577 0x3a32162c02f07e5 0x1f3216ac61b096a 0x3a418a41a18342) (w 0x1dd2162c3f3058a 0x5216fc55b0ac2 0x21aa171c54b0a76 0x2cb413142f99752)) (q (w 0x27c5d442639eaa 0x840428015168a 0xbac44481ab01ae 0x162c3e685510936) (w 0x68c0128e2b0b0e 0x52012c7eb112e 0x2ea445081d983b2 0x268c42e86e51e6e))) (q (q (w 0x22242bb805f013e 0xdcc07987cd0356 0x98c45a83991406 0xda400981a30986) (w 0x9601288970fd6 0x265a02fc013050d 0x4c37c42638026 0xc060098922850f)) (q (w 0x2b1a181c0130745 0x4c1f243058026 0xcc600984468657 0x1d3a19ec0130de5) (w 0x4c16443418026 0xd0e009838c8593 0x2a7a1b3c013117d 0x4c1d643758026)))) (q (q (q (w 0xe260098e7e870f 0x379a1c6c0131cd5 0x4c63b43a38026 0xf560098ea8875b) (w 0x1b921f2c0131db9 0x4c0a143e78026 0x58e00981628287 0xaa202cc01300b1)) (q (w 0x4c56f42a98026 0x101600989c687e7 0xef21f1c01307c5 0x4c64843bd8026) (w 0xc260098308881f 0x642208c01311bd 0x4c0d341918026 0xbde00982f6834f))) (q (q (w 0x912142c0130509 0x4c12542458026 0x60600981808497 0x29a20ac0130999) (w 0x4c12b40a78026 0x4e00980d084af 0x964708c530049 0x34609e81cd10f5)) (q (w 0xdd20e4c1c90661 0x5e62b7817905d2 0x7361b18c5510a5 0x2bd4216810506c5) (w 0x41601286e317e6 0x118c6528cb70035 0x44c28680730986 0x6e01281050862)))))) (q (q (q (q (q (w 0x3562012c4591c25 0x331a082c57f15f6 0x3b9c75340938126 0x15546ac843d136a) (w 0x14a2198c1a318ba 0x38cc20743758dbe 0x22d4207c54d181e 0x3f422689908863)) (q (w 0x68c62e8399107e 0x21e4456801b1116 0x8ec78044338fd6 0x222467c844380c6) (w 0xcc2223c7eb112e 0x222c4568879079a 0xcc63f581a30036 0xcc40d081bb0475))) (q (q (w 0x2c1422380fb01ee 0x10c4444843310ba 0x6c44587eb112e 0x22e4339868e8343) (w 0x25140ddc5dd119a 0x2eaa219c2210786 0x2174223c54d070e 0x22d40c688a91e32)) (q (w 0x6843f5801b1116 0x3ec07b8330831b 0x6c44588971b02 0xcc60d087eb031a) (w 0x1624251869b1d4d 0x31741dd833115de 0x6c44588ad10f2 0x1fac0d080790346)))) (q (q (q (w 0x20c20c6c897031a 0x222408141a187f2 0xcc60c681038a86 0x10221dfc3bf1301) (w 0x113637383c31392 0x6360c6856b0661 0x6a458282bd0291 0x3a4a198c3550222)) (q (w 0x2f3417144618106 0xba468482f888c7 0xba62318b0b1232 0xe644c882d907ad) (w 0x15542a9877305b3 0x118e044823a85f3 0x118c3e682f90b11 0x21e444480f1079a))) (q (q (w 0x6c445818d115a 0xbe61cc8d4681e3 0x1554232c3cd0ee5 0x3c417c88790aa6) (w 0x222c42e840f116a 0x342234c8ad0036 0xb8c07980a11eda 0x6a42398c6510d6)) (q (w 0x25742b987cd08ca 0x21e444482f908d2 0x3c4119818d115a 0x6c445840f116a) (w 0x222423140f190ba 0x6943e6818d05f3 0x2ea4171446581e2 0x3444d18e0907ce))))) (q (q (q (q (w 0x264174409f813e 0x1f340ce818d0106 0x612041c40f034a 0x27c0aa8e330142) (w 0x4f40418e2710f6 0x6943e6819d031a 0x20e232823301e2 0xba204fc18d0662)) (q (w 0x1f3406c84610142 0x6a41e18b0506e6 0x111c45a8399031a 0x163a041c09f0106) (w 0xec7178b0b1c9e 0x150c0db851102c2 0xa6c15e409f9ad2 0x27c71388ef01a3))) (q (q (w 0x63404188970a22 0x3c60ac82c8813f 0x55628883551825 0x20c44b84050319) (w 0x21aa0c2c09f0466 0x163a078ce2f01e2 0xfd471780f10956 0x35a46b188a10222)) (q (w 0x1dc0db85110a86 0x20c44b809f05b6 0x135204fc18d030a 0x39f41de829b0286) (w 0x3c66b48511036e 0x444582846111dd 0x20c44b818d030a 0xcfa041c09f0f9a)))) (q (q (q (w 0x15ac226409f830e 0x61e1ac87de830b 0x11a0c6c0111119 0x2c2c11d42bd8242) (w 0x63204cc0850132 0xb2600d8083107e 0x18e42578579154d 0x1fc010841d002a)) (q (w 0xb643e0823b0356 0x3a407388890dfa 0x21440d189e70592 0x111452083571102) (w 0x221c430842d0dc6 0x20c00d818d00e6 0xd8c62288828593 0x63409583291e6e))) (q (q (w 0xb6600d80830592 0x1e8c04e86231231 0xb8c02084b50142 0x139c0d58b13002a) (w 0x218414c83c3160a 0x214404186e30022 0xdcc50187c10036 0x1b416c8e8301ce)) (q (w 0x6341cc82c90346 0x2902008c01b0106 0x6341cc850f13de 0x4444086ef0592) (w 0x1a32008c01b0106 0x318c1c6404186ae 0x319462e8176813b 0x214133417781fa)))))))) (q (q (q (q (q (w 0x26604c8046810b 0x33841d887f716cd 0x20c03988ab181e 0x1a7404e42c98022) (w 0xec474283dc813b 0x303c041801119c2 0x1d411d87ce85b3 0x3f4444813900c6)) (q (w 0x20c16c879f0346 0x189c0bb42d98022 0x140d189e71dce 0x8ec3e141778022) (w 0x222409c806300ea 0x12bc330407581fa 0xbac01080150c72 0x1d40ce81971112))) (q (q (w 0x10b4095883f02ee 0x8616c80830022 0x28ac1d686390a31 0x303c7348075981e) (w 0x5de010808310be 0x5440186230e05 0xc1427386d705c6 0xb9c79288891bc6)) (q (w 0x10b42a88de3060a 0x68c12e42d98106 0x3b9c1dd843c84bb 0x2bbc297888904ba) (w 0x5dc62e82d90b0e 0x8442988590346 0x2902010c011000a 0x1040108083085a)))) (q (q (q (w 0x20c3718083085a 0x303c3fb80748043 0x5476989de80eb 0x311479b889a82ef) (w 0x20c03988570592 0x976095802106c6 0x386c1248e6300c9 0x75c50e8ab101d2)) (q (w 0x21643718c4510aa 0x140d1825d1e32 0xd8c008808300e6 0x224212ec12b0042) (w 0xb26041807318aa 0x9741648f190399 0x44095808306c6 0xf6c57c41cd8042))) (q (q (w 0xb26010801104bb 0x5dc76982e31a3d 0x7341e184e70532 0x20c039889b0dc6) (w 0x1b40338b4885b3 0x21b416c81d719ba 0xca4008808300e6 0x68c0108079039a)) (q (w 0xb9e6a7830e85b3 0x68c03c8d8100da 0x4401082d90806 0x278c13d894285d3) (w 0x83407486fd1bea 0x180450e8cdd040e 0x1e417481d71562 0xb6420180210346))))) (q (q (q (q (w 0x4416c825d0022 0x61444842078042 0x20c0e6807304bb 0x330436a42d9840e) (w 0x139c0bb86730b32 0xba637183c30532 0x100c1748185111d 0x81c00881cd05b2)) (q (w 0xadc2e542e98106 0xfc416b8064860b 0x303c3cf89831ac6 0xf0c14c84e7002a) (w 0x1b8c3008ab103ae 0xb6420182e9039a 0x440108079040e 0x4616c82c90106))) (q (q (w 0xdf431c829d0601 0x19628983608043 0x10603280410fb1 0x3bc20e6c57d1dfd) (w 0xf62103c0ff0202 0x10b403987e50a26 0xb266be8082853b 0x187424d89530b81)) (q (w 0x7ae201820503d6 0x100c0208f1b1189 0x1b8c216801b030e 0x81c0418011053a) (w 0x10416487ed0732 0x10b4032801b030e 0x154404180110dc6 0x444648186840b)))) (q (q (q (w 0xe6410382d98036 0x10416487ed040a 0x19400d8187053a 0x4404186e3085a) (w 0x1cc03a88aa8083 0x2e82032c0830dc6 0x11a03ac3351092 0x60c03242059412)) (q (w 0x215c73782f103ae 0x1cc3f28b9713e2 0x10404186e30022 0xd8c62287e280cb) (w 0x61c04183291636 0x5da103c01b0022 0xf0c14c84e70b22 0x1b8c00d8011030e))) (q (q (w 0x4410387d90106 0xb267428014853b 0xba660786e30532 0x4404182070fb2) (w 0x154c2aa85d2861f 0x440c3831b066b 0x5fc11743578036 0x3cc79a82ef0d62)) (q (w 0x6ac0508c1105b2 0xd5c4ae87b3096a 0xa64273801508a2 0x20c37180730786) (w 0xa743f182070fb2 0x286008830f0fda 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,69823399006939383589814312),(2,1491011),(4,1761401),(5,128107601871013),(6,123155570753623),(8,8053497881),(9,1031442521093734440),(10,14631420108),(11,127008962437172),(12,53327991832593),(13,14429388853),(14,4611965271844411613205),(15,123709689569484),(16,9445777924561858846903),(17,4612163430228016046105),(18,6241755144),(19,247727118711201797),(20,119988322814696794364256260),(24,44531186570352089894799742739761135621),(25,7674638256168252850309),(32,8053497896),(34,38487470694407),(35,9798992004),(37,25994524856640257776566276),(39,307041169856022777004009472032),(40,4645221509601186605065140856848424),(43,8449401510561984184360),(44,990887586271690804),(45,923334690903040136),(47,12483674284),(50,8053899317),(51,391835709717291015),(53,56627600588807),(54,238713322386694149),(57,2040039),(58,17614238553306833221347586552627560470),(61,653661660661974482941458300932),(63,79723788034088),(64,84121834545192),(65,16643981365),(66,80274080735272),(67,84121834528808),(68,84122371432488),(69,648593671881523241),(70,684622468900487209),(71,83572548509737),(72,8449572640197643255860),(73,125909182554232),(74,125909048418501),(75,3959857172),(76,720656214459990056),(77,14765711513),(78,2097405),(79,8228184700715447574673),(80,5608350686994346975273),(83,8191210153271824097333),(84,108313439240333),(85,9150625517982573060216),(86,563005485335617581),(87,4787215711312213236697871264686121),(93,9224444011227525922902),(95,138548733771828),(97,3800475183379724541977),(98,1139536614907363414),(99,633896634928799228327806754992),(100,16979533911),(101,125354057506916),(102,14698381472),(103,824242854582960260),(104,8302007694810644127784),(105,16980582452),(106,12281348129),(107,981899079788404872),(108,918838789870395537),(111,4612140932571314167849),(113,32039744250527063038402607),(114,1040457421157638152),(119,1044962120432017448),(120,1013430874719592593),(122,32040113185405788316049433),(124,2028404385075001378344305879605269),(129,1843422),(130,17614238573118407727610637473938587666),(131,8412152194057900466201),(133,828762947018973236),(138,123153624801376),(141,123707340300340),(142,1040453572465360936),(152,1139534415144861751),(158,101165338599559),(161,7969943783486608523409),(162,9335169494070380101673),(170,123707340300328),(173,9224371956933029675195),(174,68726724927524),(175,309517050118948374554175930392),(176,123708816695429),(177,932339691604361358),(180,127008962355240),(181,112712559624337),(184,112712761180333),(186,7637731257221951586344),(187,1121522216465023182),(188,8486488680434570018961),(189,122605681082501),(190,136901613223976),(192,105013494980660),(193,68723033915428),(194,1843383),(195,117655797940248),(196,3209981195395692404740),(197,8523368657784918974599),(198,136903559970902),(199,55528894382125),(200,67102393526067035731165304),(202,65892951143571298534334516),(203,123155504037921),(207,684615321202122776),(208,138004078985349),(211,125904349462568),(220,563017579560869933),(221,589329584920738301132345368742),(222,2150150837085366486082543937691666),(223,137454591393969),(224,2251609940427082846475225064292398),(225,274849892430303113943613382674),(226,1139536611752910900),(227,138000320208948),(228,972895730904744068),(229,55311566291622771867066393),(230,2150183035314890566904749964705858),(233,1152978135294599209),(234,269902968788186869195566759985),(236,125908712874190),(239,127008761045032),(240,56631627210784),(241,10773348923201055662084),(242,56628540153873),(243,309515236287600690278674423861),(244,119860794851473),(245,77379812776005897749717032),(246,90718635196456),(247,125905154768936),(248,68723436593172),(249,95118829854772),(250,125905692565556),(251,8449581658395168972860),(252,125905155432500),(253,689131016531509288),(254,1044962122311278799),(255,1026915284114505769),(256,255046176679818397398149046276),(258,125358822178948),(260,981881486528618632),(265,10846928735012546469894),(266,144296838723706290810476723457673614516228),(267,262470492369517728868474404903),(268,100617059360808),(269,8486515702584238031054),(270,127005338247208),(271,1031446374888120372),(272,127005875298344),(273,126458535805143),(276,8523413684433934409780),(278,819750800901324841),(279,1035923583015108649),(280,19949194669693524028571654),(281,1116994424627699753),(282,37782732347147741427056665),(284,14905446627756126642213),(285,119856499327016),(286,127008962781390),(289,37936372719621),(290,9445863496804613234896),(291,16949421718935310786109457232046391300),(292,76170812957718852141391897),(293,932346288942391348),(294,118211393020049),(295,4575346525265165926444),(296,9224444012877531635902),(297,76170001273975058017165436),(298,119860593524789),(299,139103724904631),(300,53331481591816),(301,1153045214564843680),(302,126456118952032),(303,1842030525804879918),(304,17614360265098335838291605338993270809),(305,16845750444),(306,6789194542828612812839),(307,657605269384101928),(308,1116994424628510761),(309,2662677),(310,1040432680737505320),(311,9150233644883486949408),(312,16980385844),(313,101166076813364),(314,6457081081462711713832),(316,262474117966281354402810994707),(317,2150190453584401461496005454520324),(319,14647106643980540108804),(320,562979093499682836),(321,2535563673971511854171121753849880),(322,12483698728),(323,12685000756),(326,262474421378372920821372215300),(327,463926289104052231),(329,2150190460838805019495259122638869),(330,68723033874464),(331,10773348923201055662101),(333,15101264019),(335,2150185501824428796421192739340292),(337,127558718431396),(338,123159664861280),(339,932333093527789620),(340,17181630636),(345,47834259382294),(348,309517050045350549994047078425),(349,1121519466946953312),(350,100615448576132),(351,123155503128593),(352,14161658060),(353,1040457420823248937),(354,97926681079911213450018841),(356,139104932806860),(357,68725651234869),(358,1040455773099253903),(362,1031445274705821841),(366,309517049934625056152720056337),(367,1031448024693047511),(368,4827787959671241677736691741655065),(369,1810638),(370,262459913014073369969159217170),(371,247614304576494094804557299716),(372,16980582583),(373,11879456808),(374,56630687752199),(379,95667779698728),(380,10268844072),(381,127008962355252),(382,12282388532),(383,12550823988),(384,12819292332),(385,139100905914420),(386,499956190064197679),(387,1017926779175133331),(388,936836693155184692),(389,71939609680689989180268552),(390,7674683292164526555269),(396,1139528365683712054),(397,548888),(398,103916265316404),(399,8781695141208057888974),(400,103366442500148),(401,101167016476724),(402,103366039732276),(403,562984041973194776),(405,109411205955716),(406,47832447131655),(407,4021840609816753848364),(408,100615582031912),(410,31133566534280987074461762),(413,123617277219021112790482961),(414,101167016558644),(415,936843840987472014),(416,11879456820),(417,11678351412),(418,8707894648065815584913),(419,1013431426018902040),(420,684600473298567201),(421,2515281263763249659466419337093173),(423,101717106917416),(424,101717107744820),(425,136901614297140),(426,101717107744808),(429,101715093651496),(430,262473513798528463865146286084),(431,61026586763311),(434,68725651185684),(435,101166748041268),(436,1116994422614433833),(437,2150185501824281222470252531752980),(438,68177841971287),(440,548905),(441,53330340814865),(442,139104865411192),(443,614083548195143309218762858549),(444,4501284810151336271898),(445,163422896224259110650868023305),(446,15101190334),(447,20771337624602264939303281031223910416),(448,7969556445325311778857),(449,28412966742138079974432772),(450,10268893316),(451,16980091063),(452,140754468790455),(453,138001327259700),(454,140754468946094),(463,20771337624592894989379462616800444420),(464,12550701108),(465,1564844),(466,4058747614811174461495),(467,125906028175412),(468,15369699533),(469,16980090932),(471,101166680678452),(475,71939646596776401702412313),(476,127558851551271),(477,53332153065504),(479,8301967178909223223446),(483,563003284902903825),(484,563017029805137953),(485,32946918338680239438708780),(486,68725986926624),(487,31133455808764603409833993),(490,140752388022444),(495,999887088072663092),(497,120957957185588),(498,9261337509272361509036),(499,12483698833),(500,127008962027560),(502,828762948696899734),(503,463923544016216089),(505,120960775667844),(509,125358017388676),(511,8560329703766784139289),(514,15101001881),(516,15101165758),(517,463918594066161671),(518,2751758353),(520,17181565100),(522,15503990824),(523,126458200178887),(524,17614360195764928077464281604348329988),(525,101167351906356),(527,123709958054086),(528,1824012830035771462),(529,14499438108649850052614),(531,274854727395639739822861770758),(536,16644014200),(537,8781695141207252328488),(539,15638241320),(540,9298190405637694103591),(541,53330877554705),(542,15053020595190753755202),(544,125908578656389),(545,9150566911252086595593),(546,16711614504),(547,2072759),(548,8560118007649551155240),(549,108097937136992260),(551,128108608659496),(554,6241755206),(559,2535563673064706714421764238442528),(561,119857036271656),(565,138551283908662),(567,15638257704),(570,56630687965263),(573,563005484933161013),(575,123159664394264),(577,16980304068),(579,166646381895917574),(580,2287643992259031138325),(581,7969822190145161437224),(592,574473698252265853157117050920),(594,30239724142609),(596,127008492609576),(598,2150187974379776855267828742422549),(601,1031425482018947112),(603,2150187988282497608344755736084501),(604,53330475032593),(608,262470492332655769768214151186),(610,982955222011022847953982242820),(613,5645158597950269988905),(624,1010191112391524742975638306882),(631,7181492262),(632,8117414167029421744180),(633,562980193548214313),(634,127008962699471),(635,309514329667076999896671682592),(636,8523256049644910067753),(638,136901479923764),(644,423386197419933721),(652,139103053660364),(657,12282175540),(659,1004423677880828044),(670,9334737104521325355032),(675,68726255411245),(683,71939646596773111691591876),(694,2150158270771006118242927549612052),(697,563003286044237856),(706,490925348289355796),(710,999917328870793351),(713,138546787024920),(715,16980385945),(719,15436906723),(730,101167016550452),(731,16980049972),(744,309517049565559564241887109145),(745,31133566502751391032377410),(752,1139537163924217958),(755,13429792686745225437225),(757,563017027187785773),(759,689133765847523414),(764,10067533876),(765,391835709247488007),(770,16980385975),(771,1139533865389334624),(772,17614238573116594006839822205619388460),(778,1639370194458083372),(779,16980590828),(787,8389484597),(792,201218077605934),(801,1040455772629491847),(806,15302590611),(811,100616321048628),(813,1139536064412590180),(833,563003285842878544),(834,75567051253923803100029062),(839,1126017567943016582),(840,14429610036),(848,67627347927127),(851,162185414819886),(853,37782953708079925550268453),(856,100617260679318),(866,1139548160719028412),(888,1751936540138848260),(891,1787965337157812228),(894,1823994134176776196),(898,31133049948863736154619920),(899,3318025),(900,3318029),(905,3252501),(909,30239724142614),(910,101165338640520),(917,3252517),(922,3252519),(925,1126013719048093846),(927,1135034664748851407),(928,1783483730447679532),(930,1819512527466643500),(931,1842030525603495980),(937,14499618272979467206722),(940,7969556445325915815973),(941,3910993502292410744876),(947,3318085),(950,55530035027973),(952,995413171164913717),(953,14942340130748496445506),(955,14610298737421724516418),(956,213862461325358),(957,307041169856054303300241326088),(958,136903694426164),(961,56629546836000),(965,1040435979809603719),(968,563009331076177940),(977,963850593599782998),(984,887312493034127412),(988,20771337609746078179342376382230691865),(990,1031425481684066356),(997,15503990967),(1003,1135037413527748797),(1006,54429382639636),(1015,1842040974185308206),(1017,53330340872217),(1018,9187167668176599556137),(1021,932349587208978577),(1025,16846127300),(1030,972846245767192617),(1033,16980386007),(1037,59928753053704),(1048,16846094532),(1051,55528894308369),(1052,138846172930059760117774951260976761077764),(1053,454900949786730537),(1054,103365100068916),(1055,68723168157716),(1058,1031424930250530868),(1059,391858250309730311),(1060,53332421566486),(1061,119861264629893),(1062,25994340362177373765050388),(1076,17614360195764021198591594200123359236),(1077,1117012568181407864),(1082,9150616485490188025908),(1083,125359561048196),(1085,1116972980930379896),(1087,9445804950009323200717),(1092,219),(1098,999903582894784564),(1111,22542538645512),(1113,8389492795),(1115,56631157776466),(1116,896320791733747847),(1117,454917444944371744),(1122,391851654649405462),(1124,56631157776406),(1125,136904097587398),(1126,1071984270166614182),(1127,77380034154976126392827956),(1128,16980336856),(1129,53327991848977),(1133,16846127320),(1138,84122774044758),(1139,32040260853936719080628262),(1143,123705327009928),(1145,68726724927508),(1146,999917328870719671),(1148,101167352135830),(1149,1153048513301045438),(1151,22542538678277),(1153,1992356458997280194564),(1156,30240126828564),(1159,262470492037476332793191841836),(1164,9298149899636374077493),(1166,16980312274),(1167,1071972722542305350),(1173,16711983320),(1176,123709555343513),(1177,77380550686333686760734917),(1179,32989040254996),(1180,855784546461073543),(1182,562984041973194793),(1184,76170444090417765539774517),(1185,454896551270432809),(1187,9150233644883486670889),(1188,8781690626611434561671),(1189,990910677626429492),(1191,5839020087),(1192,90712930852902),(1194,1794264),(1198,6510329873),(1200,16980336855),(1202,83572547723273),(1207,68726255362056),(1209,29138736037893),(1210,32989040255012),(1211,8560329691126360490116),(1212,1044961022799355956),(1214,138001058660404),(1216,8301967182757513920662),(1217,463926291520200745),(1218,116010826104884),(1225,238718270792998917),(1226,563003283896442905),(1228,68723033899040),(1229,43985163067417),(1230,30240126844950),(1231,16980418780),(1232,83015275585544),(1234,124258908332084),(1235,38487470710809),(1238,26391030702085),(1246,127008962691278),(1247,1126024165750956179),(1250,563009333827764284),(1254,463909248687333417),(1264,391858252256043033),(1265,55528357437448),(1267,30238717452295),(1277,391851654179504153),(1278,1044961022799282309),(1280,71939646587759314225987749),(1281,22542136057878),(1282,137454927200439),(1285,262473513798528459466831339524),(1288,563000534983155732),(1290,103910358720529),(1294,22542136057876),(1295,999903581619470359),(1296,454892702174330905),(1299,15973728443),(1300,68725651431484),(1304,999903581149773966),(1313,26391030841369),(1317,136904768676024),(1319,495452589698629654),(1320,113811198836890),(1327,60480052568102),(1329,8449626720234194182304),(1332,391851654649405465),(1342,118761349783685),(1347,463926290647785513),(1349,123709958054038),(1350,53332153065480),(1351,16980418748),(1357,53330877685777),(1358,60480052453414),(1360,125358352932996),(1364,118478530806414892184436742),(1365,16912310325),(1367,123709958094993),(1368,56631627538470),(1381,14430011545),(1384,68723168157732),(1386,1787980734951243780),(1393,7181320242),(1401,563009333827960868),(1403,2150190453584585897409895756611588),(1404,463918594938707993),(1407,14647012062339038109700),(1409,68177841807427),(1410,1499283),(1415,1026941675413930144),(1417,25994340335139282386731012),(1418,47832917008403),(1420,463901001544704022),(1421,463926292795285545),(1422,1117015317564457080),(1424,15503991003),(1428,463924642386993193),(1432,391843407506776071),(1435,16912310332),(1437,137454457438398),(1446,15101288601),(1447,8389361723),(1450,56628540227631),(1452,2435204416456364179460),(1455,981897982155882520),(1456,29140078370836),(1460,262462330902642123870004674578),(1466,56631425687559),(1467,1843353),(1469,56631426277455),(1477,56631627014151),(1483,140754199961753),(1490,15101255833),(1493,16980345020),(1495,1044962122311065775),(1496,981902380337037398),(1499,15504023750),(1501,68723436609568),(1502,130857119236286),(1508,125358822801540),(1512,463924641380319239),(1514,118761349234696),(1519,1026940576305135822),(1522,68726255534157),(1525,30239724216352),(1529,16712007895),(1530,68723436593188),(1535,68722496970784),(1539,463922444504588329),(1540,53332622385169),(1542,2535563673064743729522496907083842),(1543,2072781),(1547,17181917359),(1549,56631359037508),(1550,463924644199129120),(1551,144296838723706290810476723457673614475268),(1557,56630687506451),(1568,129757876101284),(1570,16711983288),(1576,2150168177918503742550628370685956),(1577,1843415),(1582,563003285842878496),(1583,68725651120160),(1586,53332153065494),(1587,60480052543575),(1589,53327991848980),(1594,140752388079791),(1597,123709823795353),(1598,67627347927078),(1599,563017029805056045),(1602,53331011903505),(1603,60480052568151),(1604,140754267463902),(1605,47833252306965),(1606,5839020054),(1611,563000534513369133),(1613,574474002032855403502871437362),(1616,125908847050885),(1618,972895731106570390),(1619,140754267463870),(1620,140753462108350),(1621,17181565118),(1622,3910993502292410728487),(1625,15504023718),(1628,828762948495523990),(1633,391843406902722585),(1635,125909182644429),(1646,29139474259987),(1648,391847256133115929),(1651,69218973049151613246545970),(1661,32040076422541273222185026),(1664,56630687973398),(1666,47832447107091),(1671,137454457438383),(1674,981897982155816976),(1677,68722496839697),(1678,1152978135294599193),(1679,15235514564),(1682,119305065381912),(1683,136903760986136),(1684,252559716987521837668862312452),(1687,2150158270771006118240178636439596),(1691,1134986279256858705),(1693,2028404386586195586886435954900998),(1694,262460819745340580137078677510),(1700,53332153065540),(1703,15089828501747556081668),(1705,130306893258912),(1707,463918594536169497),(1708,119687567288493311217205314),(1709,7674638256168252833927),(1712,1071983720074371111),(1716,15101100185),(1718,391843406902665236),(1719,1040453574143393927),(1720,463904850171043881),(1722,7181492294),(1723,15504023591),(1730,26391030824985),(1732,140753462108223),(1734,68726724976693),(1735,1010196854899879905402200621122),(1740,1031414484353220741),(1741,436896996302069785),(1747,60480052510807),(1748,144296838723706290810587421937615168020501),(1750,56631157776435),(1756,855785096552431751),(1758,2545947948336170573830),(1759,391843405828792327),(1760,262474118076930293647676858374),(1764,1819512527802261548),(1781,88859848212345678522023959),(1782,68726725247029),(1784,148374577907780417635271600271236178001926),(1786,1819512527668027438),(1787,563000534983155748),(1806,88255274419400942389723140),(1811,1116976830361927800),(1813,6510313489),(1814,391843406298685460),(1815,1117016417612955768),(1816,1044962122311327951),(1818,17593863946245),(1823,2150175607069896720337864199553028),(1826,882800645727387781),(1827,16778911919),(1828,1677901841),(1830,1135007721545826428),(1834,125908847091845),(1838,1071983718196207782),(1843,495452589698260999),(1860,15504023623),(1861,1044962122512392367),(1863,562979093835259945),(1869,1677885457),(1870,1130507972356915350),(1877,69823804943402543954854023),(1878,824242854582845526),(1881,727939572700690847966047551493),(1885,29139205824517),(1888,15504023687),(1889,436883251869720593),(1891,30830818381368988665061396),(1893,2072637),(1894,30240126902292),(1897,125908712800453),(1899,53330475188249),(1900,15235514437),(1904,1459221260218761286),(1907,15089733919008555704326),(1910,71939794175235349114642608),(1911,166646381761675270),(1912,2213857015963320467462),(1914,454896551404675113),(1916,1153025965124411430),(1920,1116971880478351369),(1924,53331011772433),(1926,17181565103),(1927,56631157809239),(1931,77378262682007271071334422),(1932,463918594066292761),(1941,32988100501521),(1951,2040033),(1955,51133398310982),(1958,21442624430087),(1965,563009333156831302),(1966,67625804152854),(1968,7895895594564756512854),(1970,56629546967087),(1972,14497120403),(1978,29140346839060),(1982,1459221259547115524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2732746 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fe60788d10591 0x5fc45183991de1 0xbc458c80ff0202 0x6c008818710aa) (w 0x144c49586e3172e 0x20c02080650142 0x81e3fa80828203 0x2c6c103817f10bd)) (q (w 0x2842898b970202 0x1b8c00d8011030e 0x10603280410106 0x6c0088f3f08fd) (w 0xa2008c0410106 0xca400287411b82 0x1a4215401b93ce 0x13947844029880e))) (q (q (w 0x68c7a6404191a6 0x3a407382b51a52 0x3b1c07e8ce1066e 0x1784455406585e2) (w 0x1ee40738e3e8107 0x1b450e83cd00ce 0x2322050c1a306e2 0x4e2080c4031e2e)) (q (w 0x8342e6417f9626 0x150c16f4207880e 0x3acc37b420d9516 0x4bc17342998e6a) (w 0xa760048010825f 0x3b9c16587990bcd 0xb266b6832d0ba2 0x185407b82990f29)))) (q (q (q (w 0x23cc09b836b08ba 0x1e42fd836516c2 0x8ac6dc42998592 0xb6600487de8457) (w 0x2212098c1311119 0x1b7c04e42df8012 0xb9e14e888d013b 0x4c2187c00910a1)) (q (w 0x10a2196c0110012 0x221a025c1390096 0x2444643578012 0x44581806486b3) (w 0x11ac45c868e80cb 0x3bc2ee88cd0ce6 0x18cc032885f0442 0x4426e808308de))) (q (q (w 0x19420a889880cb 0xb9c26e80c90106 0x1b441c40658022 0x3374510807906e2) (w 0x3d442f436183ae 0xe24428436386e2 0x181c44386df01ea 0xb7c0328371053a)) (q (w 0x214207ac01106b2 0x3d4409813104ae 0x3d600882df06b2 0xd8a098c66f048d) (w 0x228a123c01106da 0x280c1b0812f1d12 0xca40d18a1d00da 0x20c0328371048e))))) (q (q (q (q (w 0x4407a80c909ba 0x217c6c48ce080cb 0x22643e586e70c66 0x1374064808300ca) (w 0x6a032c01101ea 0x1304355401b804e 0xecc1da801a804f 0x1fcc14589950c4e)) (q (w 0x6e0d1839915a2 0x18cc07783c30375 0x6c18782210012 0x1b600882df08de) (w 0x1b4077c0091101 0x4416f84150022 0x6ac07987fa80db 0x68c4418a03137a))) (q (q (w 0xf0c28a88810702 0xb7c14e87c10f96 0xc3c1cc8f2b0d02 0x19403686270046) (w 0x16745ef406d8022 0xedc2bc85710cf2 0x3d6319846f07fe 0x39c6a7810515a9)) (q (w 0x10f427b877701d2 0x31741dd83cd0ada 0xe6443688910346 0x137c21441058c4e) (w 0x1d643558c5106f6 0xb2c75d80e71916 0xbcc0f88bf51b1a 0xf3415c82b10eb6)))) (q (q (q (w 0x1fcc62e83bb052a 0xe640d1801b132a 0x10cc429401b8c4e 0x11bc319801b01ea) (w 0x443408515020a 0x6e03684dd00ca 0x6c07ac56b0205 0x40e07a81048037)) (q (w 0x1a3a050c6270141 0x179474581f704c6 0x8ac4478047176e 0x214c1e18b05101a) (w 0x1a041b483990a2a 0x4c44a141058022 0x13e4654413183ae 0x4c437386330f96))) (q (q (w 0x39c08180a1020a 0x189c164829901d2 0x6c1b880790732 0x6e032806d09ba) (w 0x79a032c2f11b51 0x3634165852d004e 0x7a013c2f317ea 0x14b4359401f8962)) (q (w 0xf343ca82930c2a 0x2bfc63e85cd14be 0x1064107835f025a 0xbc407380e9183e) (w 0x306c0148df080db 0xb2c22e8027093a 0x1b41ca8bf51b1a 0x3b82013c2f101ce)))))) (q (q (q (q (q (w 0x171c3b4843d08f2 0x7745e882931dce 0x25d433286970a5e 0x9c1ce85eb192e) (w 0x101c7be402785e2 0x2eaa036c7670dfa 0xe3c00480a18ee2 0x40e0d18011109a)) (q (w 0x4161788b550429 0xc3a08ac1150021 0x40c08a832d0c0a 0x2202081c01106b2) (w 0x6ee0048131830a 0x2844187845d06fe 0x40c1cc883f11e6 0x4400d8e9b06ae))) (q (q (w 0x79e00488608207 0x25d43f982391dad 0x68c4f386fd1bea 0xbc41968b55022a) (w 0x7de00881e706ae 0xe1c2a686c50175 0x2434e8c0f0786 0x3a407381f7061e)) (q (w 0x5fa107c01106b2 0xa540f0828f06f6 0x68c01382b90fe6 0xd5c1cc80e701d2) (w 0x14c2013c01103ce 0x1a5c7738789004a 0x26742f58c970422 0xecc096813300ca)))) (q (q (q (w 0xbc45aa801d073e 0xc3a00ec0e701d2 0x9c00e80258376 0xd5c0f38103041e) (w 0x226200ec0110036 0xc6442f40278192 0x166c3968e1c80cb 0x1bc1e786fd0cda)) (q (w 0x38b409a813b01f6 0x1a47be41039856 0x1c9c39686f10ece 0x34040248426825b) (w 0x19b43378c670b96 0x100c6ba81e3062a 0x25cc14884188093 0x30ac07e8909126e))) (q (q (w 0x4ce0f884031aea 0x19b463384270b95 0xbc18b8315073a 0x35d4000806f0852) (w 0x1e42017c1f10806 0x4b4024839d0b0a 0x7c40998235005e 0x40a017cc2b0806)) (q (w 0x61403240498346 0xbc024802707de 0x70a013c01109ba 0x293c7b284bd16f6) (w 0x338406189e11192 0xbe615840301fa 0x12f424083050385 0x23246808a4f0cd6))))) (q (q (q (q (w 0x2aa2024cc2b0806 0x12407d812f0846 0x100c01380e9005e 0x37ac15b86a6804f) (w 0x253c6468c670b96 0x100c013843507c2 0x361200ec01b003a 0x412013c1d11eea)) (q (w 0x68c01282f11326 0x4dc0138357012e 0x441b8801b143a 0x1b2012c01d00f2) (w 0xdc457b87451442 0x9e07380e900f2 0xbe0e882d71b09 0x441ab802303ed))) (q (q (w 0x2bdc16982408047 0x3a403c8371004e 0x12743bc402781ce 0xb1401482070ec6) (w 0x280c12c804b1626 0x6ec03c83710346 0x9dc1c882f31286 0x3a4011830f004e)) (q (w 0xbc008835701ce 0x8e00e801b004a 0xd9408a86e704b5 0x6742c08cfb1e8e) (w 0x9842a8849b143a 0x266c23a8af908a6 0x961b884031aea 0x940748201025d)))) (q (q (q (w 0x266c23a84530092 0xdc4011840315f2 0xb6400dc01b003a 0x1f9c0af401d8022) (w 0x6c00e853d0fda 0x18cc23784328047 0x4742bc89bc804b 0x77414487e30746)) (q (w 0x943ec8ad10046 0x7426e853d0fda 0x31a011c01b0fca 0x9600a87d70ac2) (w 0x25d407f81db0895 0x9e1ce82ed1d9a 0x21a41468b151de1 0xbb441f8ad10056))) (q (q (w 0xa61cc831b05e2 0x340451484550399 0x36b2017c4031192 0x28441898049839a) (w 0x1246fb404b8806 0x37420184871a76 0x1b618d802f0096 0x1b448f804317a9)) (q (w 0xea44aa80150c72 0x1be18d802f0806 0x14bc212845b0d75 0x1bc3f140978946) (w 0x1f9c01487d90786 0x1374340857b0a2a 0x6c0cf8399012e 0x44011801d0806))))))) (q (q (q (q (q (q (w 0x60c777831280df 0x232433784bf1716 0x25c0378335116e 0x440cf83990806) (w 0x6c18d8023003a 0x54316887e80df 0xf542a8855d1b4e 0x30e373843703d6)) (q (w 0x18b41018e9d0da9 0x30c3f18c871562 0x1b9c1be810101e6 0x1f641e1806f0fc2) (w 0x6c0cf87e70052 0xa60088023003a 0x16042c18a29116d 0x222411d80630856))) (q (q (w 0xe64201857b032e 0x8c0cf8029052a 0x1be008801d0036 0xbc40138f5d0bd5) (w 0x151c3f140278806 0xdf42a880c3116e 0x9c3ec83c307aa 0xa2403787e10dce)) (q (w 0x8c00e819f0052 0x1462011c01b0022 0x23406b40278a92 0x2d4513830d07ce) (w 0x16742f2857903fa 0x6ac3f189bd1d82 0x145444487b3101a 0x1374340857b06e6)))) (q (q (q (w 0x44011819f0732 0x6c3f28633003a 0x23ec01082c28053 0x1b9c4de85e50956) (w 0xf0c4018ca68043 0x37c3ec83eb0a56 0x843f18ef51076 0x137401487e10dce)) (q (w 0x8c0cf83990fca 0xa600e80110036 0xcbc7708f5b09c1 0x1be3a387690806) (w 0xf2c3cb84750841 0x363422a8f470bce 0xf42061c4030596 0x1a82063c2d31eca))) (q (q (w 0x11543d386b70c62 0x30c0378747085e 0xfc413d406f8806 0x1bc4c18ab11286) (w 0x26b44818d0080df 0xb5c035866f05ea 0x74414084f31d1e 0x100c1cc80c700de)) (q (w 0x8c00e819f0052 0x4400d831b0fce 0x25d414b89368037 0x8e0048882803b) (w 0x395404a858d008d 0x221a014c4c31da6 0x14bc6c7406b86da 0x35e0dc8c7e8187))))) (q (q (q (q (w 0x37e15285971119 0xc1a073c2451911 0x17c0c58047198e 0x142c1f481690986) (w 0x6c2ce81df09ea 0xc7c0b0887681d3 0x18cc39f8511002a 0x2214237801b1642)) (q (w 0x6c15280df0d52 0x37c5d2801a81bf 0x3ee16f801081bf 0x37e06f80ef0021) (w 0x39e255856701cd 0x221422789bd0dce 0x3a407d410181be 0x4407780df0202))) (q (q (w 0x6c20a800c81bf 0x13402240e981be 0x9e401587591a52 0x38c473818f12ea) (w 0x3440a54045926e 0x1b9c073823c809b 0x37c0aa800c81a3 0x55442b40e38036)) (q (w 0x3a406f801b001a 0x39c178804481cf 0x2294095831b1136 0xe6400d800d0a22) (w 0x37c26e80e90106 0xe1402640458022 0xbc467383f90362 0xe6402280e310ae)))) (q (q (q (w 0x4407485110106 0x6c06f800d09ba 0x6c1988850808b 0x464001814e809b) (w 0x6bc1bb400386aa 0x13ec2a8895d0f76 0x130c0c580030226 0x6c340804d0a0e)) (q (w 0xe2e180450022 0x17c13184c7137d 0x3b040ef81690656 0x37e2ce83e9176e) (w 0x47418f8d531dd9 0x154416883b1177a 0x25744cc83d30a56 0x118c3dd81a51c56))) (q (q (w 0x6a4444863308de 0xc26e80650732 0x6c00885c3008a 0x38e198801a8007) (w 0x4ac14140038006 0xe8c08e40e78036 0x2edc4de8169091a 0x39a07dc4dd01d3)) (q (w 0x4ac568883f096e 0xc4a073c0450036 0x6c0958311095a 0x326a080c2f1031e) (w 0x13c45d84550b32 0x694715895d0776 0x11bc23187cf1a6e 0x3ec07388a31112)))))) (q (q (q (q (q (w 0x4ac18d80c91556 0x442e180450036 0x57a022c00305e2 0x402027c01b0256) (w 0x442e1800306ae 0x63c02783591d96 0x1141ab80df0046 0x4400182f10b86)) (q (w 0xc4424383128007 0xe0a022c01b0256 0xc44015801b0256 0x11ea027c2f10626) (w 0x154c3a387730186 0x13c1d98dc90aaa 0xa0c0c78399064e 0x6c095831b16aa))) (q (q (w 0x32455580e705e2 0xa2c00e40e78022 0x1cac12f897507ae 0x128c19a8d59087a) (w 0x6c095831b0b02 0x154c2aa82f116aa 0x7342cd834a803b 0x1c142128e2b08b2)) (q (w 0x4ac18d8555003a 0x1c1200ec4030036 0x369c4ae84bd0382 0x20c5aa801d116e) (w 0x4ac18d8aab01ce 0x32417880030036 0x2ddc00d401d8022 0x7407dc2a501cf)))) (q (q (q (w 0x1ec215401d8036 0x243c200849d16f6 0x166c5f286710d2e 0x282c383800701c2) (w 0xbc45aa874505ca 0xecc41f8ad10056 0x6c095831b064e 0x1ee17c87c0800f)) (q (w 0x1c14a8101834a 0x7416f88870036 0x282003c0110006 0x257403d40a1871e) (w 0x3842cd8671049e 0x4ac24482e51416 0xac5aa88870036 0x284178831312ea))) (q (q (w 0xc16f8007111a 0xf5a003c01d0022 0xe5c4ba828b0202 0x1e00e801b000e) (w 0x7400380e71101 0x6c1988856800f 0xcd446440038006 0x7600d812b0636)) (q (w 0x2dd402282f31a79 0x2ac45f282b7003a 0xe642cd80ad190e 0x3df413580ea803b) (w 0x606e80010086 0x1b4022804901ad 0xbc04b804b0002 0x6c095831b0806))))) (q (q (q (q (w 0x3245558399003a 0x3ec00380030022 0x38c03240018036 0x600880070002) (w 0x2400080070099 0x2a1c45140018022 0x112a001c0011156 0x2ca40de87dd11fe)) (q (w 0x2d542018d050766 0xc04184391ae2 0x2cc4035801b0256 0xbc4008829d111a) (w 0x287c4ce40038002 0x10e416185790922 0x19400089bd176e 0x58a003c011053a))) (q (q (w 0x289c19f83e704a6 0x9542bc84af016a 0x10341c787cf02d6 0x1c45181d71dea) (w 0x18cc00d81a91112 0x414e80650006 0x3c3412a40038022 0x303c34e8889071a)) (q (w 0xa92001c0030dbe 0x36643d14007880a 0x4f417280db1ec2 0x25d43e08883039e) (w 0xe6441f83731dea 0x189c14e801b0256 0x206a00ec00109e6 0x1d411b8ded08ae)))) (q (q (q (w 0x1d1c2aa899d0186 0xed41d9804f090e 0x24f41cc883f0306 0x13cc00d812b0636) (w 0x7400082f11662 0xc00086270466 0x1fea00ec0110d02 0xb0c4de89fd070a)) (q (w 0x400d85e50b3a 0x31c037402b853a 0x74401588570806 0x6c095831b039e) (w 0xe6414e88510002 0x35240ea402b8006 0x211c225802d135a 0x19bc17a852f0a5a))) (q (q (w 0x5741888df7062e 0x1eec0da88550056 0xc6c001839906e6 0xa74428801b0256) (w 0x132c00d402b8002 0xe64015802f8002 0xa74313801d10a2 0x6c11980070006)) (q (w 0x44000829d0d02 0xe641b980008007 0x3b4c16a400785ce 0x1fec44480d905c6) (w 0x7608881b50786 0xc14e80070f82 0x80c35840078036 0xfc417782f5053e)))))))) (q (q (q (q (q (q (q (w 0x75c41d894317ea 0xc6c08880071106 0xc000801b0256 0xb9c1cc829d110e) (w 0x1e00d829d054a 0x1ac2015c80d0001 0x19f43d188ef00a6 0xfe426a829b1d5a)) (q (w 0x150c288802b1106 0xc00382e71ad2 0x52003c29d0036 0x1dea015c0cd02d6) (w 0x1f3c69b81a500ee 0x2aac00d812b0636 0xd12021c0070002 0x3642a584b50c36))) (q (q (w 0xc194804308d6 0xa9400880070192 0x2021c01b053a 0x11ac06c4045906e) (w 0x6d4017838f02d6 0x10c45180450f9e 0x1c06480030652 0x20a021c01b0022)) (q (w 0x10a445184031882 0x103403b81cf03ae 0xa743e789411aa6 0x4400380c90002) (w 0x35a41f58543036e 0x10c2a180f10036 0x2462021c01b0006 0x298c30d80af08ce)))) (q (q (q (w 0xb8c7698d151a3e 0x2edc11740458002 0x3a7405c80bd0922 0x1142bc873b0332) (w 0x222400d81110002 0xbc3e281a90786 0xa94021839906e6 0x324001801b053a)) (q (w 0x60088001000e 0x4001801d0035 0x246404f816c803b 0x364053854b096a) (w 0x7401783c30196 0x6c0218399036a 0x4400380c90006 0x9a000c0e70002))) (q (q (w 0x2a3c4cf83031e1a 0xe00080bf0dbe 0x5c126817903b1 0x70a003c001024a) (w 0xed41d28c2b1092 0x3f4632840314d2 0x12342f283fe8023 0x4404189bd176e)) (q (w 0x137400187ed10fa 0x1ef4726401b86b2 0x7600082fd11f2 0x741a781cb134d) (w 0x19400b80830806 0xc3f6887d0036 0x6e000835909ba 0x6c44c8c531119))))) (q (q (q (q (w 0x34468e8082804f 0x6c44c84370dce 0xc3f6802709ba 0x22640108248805f) (w 0x1fb401384dd0036 0x6e01783290006 0x194017c34f0965 0x401384dd0036)) (q (w 0x4e4016812e8087 0x1e457c8a1d0806 0x3540418043005b 0x137400d8065002e) (w 0xc3f685a1004e 0xba00dc00110fa 0xa424140278002 0x441e89610a9a))) (q (q (w 0x22e434880468053 0x130c1fc809511ea 0x120c00082fd0602 0x236c30b4043838a) (w 0x6c022c6190a9a 0xc34080090a2a 0xca40a240498af6 0x12406288808097)) (q (w 0x6e00d80c90012 0x6c45a85051255 0x40f780288093 0x402483ab0092) (w 0x124001804a8053 0x122014c0010052 0xa442e82fd0086 0x2472014c0010036)))) (q (q (q (w 0x12426180290a0a 0x15ec28a80448053 0x6c45a80290006 0x10c13888968087) (w 0x6e000801b116a 0x6c000817d1889 0x9241a9801c8087 0xc3f68029031a)) (q (w 0x4021801b00e6 0xc069801a8007 0x40d340038002 0x7600085f88037) (w 0xa6184805b03d1 0x654472801d1ec2 0x243e088890682 0xd72021c0010352))) (q (q (w 0xb6c206839b0486 0x10c25c83731536 0x400183570b42 0x12ac28889308087) (w 0x14446638b4d002a 0xa2021c04301de 0xe1400e804700fa 0x22240d48341032a)) (q (w 0x1fbc04b40298002 0x18c43ce87a70ea6 0x15542a989cd076a 0x301c20184ef153a) (w 0x11619480050416 0x229416e80290f8d 0x392024c329000a 0x12e03b8a9b07d6)))))) (q (q (q (q (q (w 0x1ad435987ef0185 0xf94156865d0c1a 0x1214347822d0d2a 0x3b04161863308e6) (w 0x144de8bb71966 0x13600085e505f6 0x12c02680290f91 0x137419480450092)) (q (w 0x12e00d80030086 0x10c0258b770019 0x358419c40438036 0xa43e6404b918a) (w 0x7e44fe404f83ca 0x7443d40538002 0x3b042f280531c4e 0x10c02788a90b3a))) (q (q (w 0xf340e640438036 0xafc027ce2b12ba 0x12bc019826680b7 0x8ec0d580b507be) (w 0x1f94201805b0f66 0xc2d080e9050a 0x243ef87e10fce 0x15e40f783a11112)) (q (w 0x22241d48b5f0002 0x2428a8329000a 0x17a019c0430fd6 0x2d7c160826302b6) (w 0x10442b58c75068e 0x3443f281eb0746 0x7bc21b86e70546 0xcc00080090fbe)))) (q (q (q (w 0x1f92019c0430fd6 0x1f9c1948045009a 0xcc3f080090fbe 0x16e02180030fd6) (w 0x8437381d30fc9 0x174114406b8fbe 0x343c0cc838b0252 0xf7c1f183c50166)) (q (w 0x40d9856b0a86 0xcc035805a80bb 0xce02187eb0012 0x10ec4698dbd0031) (w 0xf7c13340198002 0x1f040d5823b054e 0x22245d885790032 0x1400481a313ce))) (q (q (w 0xa8c07780330652 0x10e00081ef086e 0x131425f8ae30eed 0x38d4034818916b2) (w 0x31ac1e683bb0272 0xca400280110346 0x16e00080fd1092 0x1a601980430006)) (q (w 0x1a406f83ef1121 0x25e2021c0430066 0x3d402140698cf6 0x21ec028886a8087) (w 0xa1434880131112 0xa8c58e84c30742 0x402181ef086e 0x3c0417580568027))))) (q (q (q (q (w 0x222a028c00100c6 0x4e2009c0430026 0x137428a89550886 0x225c07e81a30256) (w 0x80c028813880af 0x100c07e81a313f6 0xcc00980df1152 0x9ca028c043112e)) (q (w 0xec4204406b8002 0xcc6ab801280db 0x10dc0f782a300da 0x22a2009c00100a2) (w 0x10c21b801301a2 0x82c16f401380a2 0x1e450e813901f2 0x10e0008329000a))) (q (q (w 0x287409c8d7701f1 0x142d0804300f2 0x3ba021c0010652 0x10c0d1805181ea) (w 0x2242021c0330026 0x1be78c806d81ea 0x42f2863305c1 0x68c26e806f0042)) (q (w 0x4c01980431986 0x10e00082308043 0x15dc10f88af0f99 0xcc00980790416) (w 0x2552037c0010042 0x18cc16186a304a2 0x1bc45480ab176e 0x222c01080130652)))) (q (q (q (w 0xf94500406f8042 0x25dc347806b1ed2 0x2edc161826903fa 0x179431a80531d82) (w 0x22a42ce832905f6 0x255400a80131e32 0x13742bd85150752 0x84019812b00de)) (q (w 0x39243e640538002 0x4ac194826900ba 0x3c6445480fd09ba 0x22a42ce8053112e) (w 0x4c019806f1e32 0xbc3ec40138042 0x1f7a00dc01b0002 0x4c00480010122))) (q (q (w 0x1eec2018c848043 0x2164026802910ae 0x8400d84dd08fe 0xbe00987d90006) (w 0x164201864310ad 0x50c03180a90852 0x433c83eb0296 0xfcc33e83a7021e)) (q (w 0x150c14d83f918f6 0x331c00a81b71ad2 0xbc0008b4d0a22 0xbe01080130fb2) (w 0x7d41f6810b019d 0xbf432b884506a2 0x185445940338002 0x31743b9890f0f2e))))))) (q (q (q (q (q (q (w 0x11cc1e68bff0f06 0xea44aa8b5f0692 0x100c3f380030b42 0xc6c00d80330fca) (w 0xcc28a8001002e 0x4c01784dd08fe 0x408d40338042 0x80c3738ef880a7)) (q (w 0x41e182fd069a 0x17600080170fca 0xfac2148aaf12c9 0x12ec201854309b2) (w 0x3cc4648d010aa2 0xcc02987e500ba 0x4c00d802f002e 0xc3a00dc0010042))) (q (q (w 0x399c10940218026 0x1dcc0e187390b9a 0x100c615878318ba 0x137442c80e910ae) (w 0x214c0958349079a 0x11cc0008003000a 0x14541d48955002a 0x6c095802109ba)) (q (w 0xb442b402f8026 0x4ac2d08349009a 0xc26e8859000a 0x214c010802f0002) (w 0x8607a80130036 0xb1c02381a10175 0xd0c35883a9044a 0x2c1418080090a2a)))) (q (q (q (w 0x3cc17e83a70256 0x9c03c80d50272 0xbe000801b0042 0xbc2bd8c530261) (w 0x49c023402f8042 0x140c1068441023e 0xbf411289388067 0x23c030404d8002)) (q (w 0x89405b84170056 0x5bc0ab805f077e 0xae09081ad0a86 0xabc2728573042d) (w 0x2d6402189a7135a 0x19c50e83cd0396 0x35409c80f706e2 0x229412e800100f2))) (q (q (w 0x41b880d5005a 0x5c00185a1005e 0x4c00d8021004e 0x21d442e40038002) (w 0x1fac00080030026 0x9c42e401b8006 0x251a010c0030026 0x84192838f000e)) (q (w 0x217417e8033112e 0x9e00080130006 0x73c003840d0f99 0x4c42e8021004e) (w 0x1e001888b0006 0x13472381a110f5 0x2554582834310d6 0xf0c17e83a70752))))) (q (q (q (q (w 0x4009800310ba 0x4ac26e857b0a2a 0x21ea013c0070036 0x150c17e802b09e2) (w 0xae00081ad160a 0x26040c882c11941 0x268404981ad0a86 0xc04717802b050e)) (q (w 0x5c17e83a70126 0x137401080790256 0x217406a801b000e 0xc01388970026) (w 0x41d340038002 0x1a440e482e2800f 0x4e00084c309aa 0xc2f88069000d))) (q (q (w 0x19cc0bb40078002 0x1c1a18411182e 0x400186e31112 0x1e68d890e8007) (w 0x5e02380870941 0xc8a00dc00103e5 0x41d740218002 0xae0008320804f)) (q (w 0x3b2016c0010649 0x417e402f8002 0x14e00082fe8067 0x106a02ec0010639) (w 0x414340698002 0x1be000852280d7 0x1a4203dc0010b69 0x45b4407d8002)))) (q (q (q (w 0x2460008b58811f 0xcf2049c001020d 0x43d840958002 0x27e00084fc812f) (w 0x2252050c0010681 0x41a140a78002 0x2ae00083668153 0x2612056c00112f9)) (q (w 0x42c940af8002 0x2d600085b68167 0x8a202cc00100b1 0x446740b78002) (w 0x2fe00083528177 0xa9a062c0011295 0x41f140c78002 0x33600089a48197))) (q (q (w 0xd6a067c00102f9 0x41c540d18002 0x35e00081ec81a7 0xd3a06ac00101a9) (w 0x43be40d98002 0x37e00082f681b7 0x92a070c0010891 0x40c040e38002)) (q (w 0x39e00081c681cb 0x17a000c00109e1 0x3bc44b405380a6 0x363f0800d00bf) (w 0x1fc0c981590475 0x2640d581230162 0x35c010407f80fa 0x11c0b3848a8133)))))) (q (q (q (q (q (w 0x329408b810d012e 0x2b2c04d84c305c6 0x1fac04bc0d10a0e 0x2c6042823a8137) (w 0x3a60a4808703f5 0xfec550846d1ab5 0x252075c003001e 0x11bc13680e100a6)) (q (w 0x11c09f801c80a7 0x14c0438081040a 0x36410c8cb88103 0x1c41f8803081c3) (w 0x1c4c13f8709005e 0x3fc18d87410e8a 0xc603d81fe805f 0x1faa03dc95d0f75))) (q (q (w 0x19442e40ed833e 0x3c633e8bc880cb 0xc450865b1145 0x544043838481ef) (w 0xaf407040f9829a 0xcc04c8095160a 0x144407c40d981b2 0xa840ff40e18362)) (q (w 0xc0b98001005a 0x1c6038827e8003 0x6587867d0001 0xc600180310041) (w 0x1faa07cc0350059 0x13a07dc0cf01a2 0x100c17c87c5034a 0x3dc44e8b77111e)))) (q (q (q (w 0xc45080230012 0x1a027c0030fc6 0x12fc3e282b3078e 0x36fc04888890476) (w 0x4e45dd8e3500c6 0x68c62e8c6b0e36 0xc011889d01fa 0x13c001802307de)) (q (w 0x228442a800901ee 0x3ea003c003000a 0x2d4011c0d105b2 0x3b406880b4809f) (w 0xd62027c0b3009e 0x24463540b5813a 0x100c1f78c2b0eda 0x1374032840b01fa))) (q (q (w 0x13c0038005016a 0x3074606404f8862 0x1960d28e2b12ba 0x2240a485ef04e9) (w 0x6a406f80650f82 0x166c0028be5012e 0xd5c16c8023009e 0x3840774065800e)) (q (w 0x19601182d900ca 0x196032809b1115 0x1f04444864d0161 0xa3c00c80090a2a) (w 0x4ac002857b0346 0x144001800700ca 0xfe052803e80a3 0x9ba044c3b51d85))))) (q (q (q (q (w 0x38ac45680c316f6 0x30468d80890e8e 0x2260d18bbb115a 0x2243e681ab00fd) (w 0x13c2cd80050aee 0x194003888b10ba 0x9405d406580a2 0x10fc37382850e7e)) (q (w 0x130c2b1841f091e 0x86c11180030a06 0x167c2618503019a 0x17c02786a90b86) (w 0xc028888b00ca 0x30c19d890e804b 0x317c30440518a5a 0x30741e380510b0e))) (q (q (w 0x6942cd8bbb03c2 0x174c19a8f0e80bf 0x2f9402f8705093a 0x17e2018d750b36) (w 0x1402f80f50019 0x17e0038025009e 0x1419a82f900f5 0x166c202800d17ca)) (q (w 0x3440038025009e 0xfba02fc05f0fb2 0x8d2008c0050022 0x13c02f8011000a) (w 0x3a2003c025000e 0x174a008c1a9003a 0x1b6a012cc5d17ca 0x364003404f91b6)))) (q (q (q (w 0x23940438052800f 0xb7c3ef80230022 0xcda011c009000e 0x2b417781bf04ca) (w 0x21c06b8099002e 0x43c08483c501e6 0x34406f8011070a 0xc06880808023)) (q (w 0x142008c011002f 0xeec028cbbb094a 0x1ecc0cb8e2b078e 0xb8a029c57b0fce) (w 0x6ac06580a902ea 0x1934029821d010a 0x2cc004857b0a2a 0xc00387e50192))) (q (q (w 0x17c20a800c80bf 0x1400380110fca 0x5c3ec40118046 0x46003801110ae) (w 0x279c00c80b10f81 0x220428a81a30c9a 0x2409580f51112 0x2400288510006)) (q (w 0x16c03640178022 0x13b200cc0090106 0xffc2a885090772 0x1c00c80fd08de) (w 0x302200cc011002e 0x255405887bb0082 0x4ac2bd85150c9a 0x24cc2ab40238006))))))))) (q (q (q (q (q (q (w 0x2c8400f873f0a86 0x18cc01188530dce 0xc064800908de 0x1c42b8011002e) (w 0x38c400a40118032 0xb4155867b0c46 0x1ac14280d70146 0x12a451380470152)) (q (w 0x15dc444807d1ade 0x1c454863308de 0x5e008888b0986 0x22a43f580fb0101) (w 0x660018011000e 0x5c008805710b9 0x22a200bc0190af6 0x5c44b8007082a))) (q (q (w 0x2f7a003c0d90022 0x88c0058bc901c6 0x61c69384c31496 0x2e001868100e6) (w 0x20c426d8e4705c5 0x1c06784448023 0x136c0758046800f 0x5e001864d018a)) (q (w 0x1d6c01682b512a1 0x12e41b9836f071e 0x81200cc00705b6 0xb8c42580cb009a) (w 0x7e00189550786 0x22240d580a10411 0x31d401c817a8047 0x25401880690782)))) (q (q (q (w 0x2fc01986e3013e 0x2fac0034041800e 0x134304845e809b 0xeec5dd8bff079a) (w 0x366c049404d800e 0xf1c23e805080af 0x3214715895d034a 0x27405980290f82)) (q (w 0xc6c18787df110e 0x2cea028c0070012 0x1a8c1fd803b0a4e 0xb8c00a82c109b2) (w 0x3b64185403b8006 0x129c16d8a9b0a56 0x16e00380771c56 0x1a54025852b0791))) (q (q (w 0x15e459d8bbd009e 0x3cc1c280e51096 0x1544a4404b9112 0x13e00182051792) (w 0x19f4008806b01f1 0x52c0278a7d006e 0xde2008c1a90096 0x54c01786990766)) (q (w 0x27140b682ad0c22 0xfac236838f00d6 0x32405984d9161e 0xbe001800708a2) (w 0x247c01683fd016d 0x5201bc67d0cf2 0x28c2017c2e3005e 0x1d2025c5790172))))) (q (q (q (q (w 0x352415686111a5e 0xfac1c7806b138a 0x136458784511092 0x12c1718015005e) (w 0xc6c06480b3006e 0x11c02d81a91112 0xde0018385003a 0x5419982031d55)) (q (w 0xb40b882ef0cf6 0xec41e283a300d6 0xe1400e8047006e 0xfdc01f40159112) (w 0x28c416680a8806f 0x2cec5de814101ce 0x6a401d857901c6 0x391426880588077))) (q (q (w 0xec1e283a30146 0x6a40048015006e 0x1a04006804d0022 0x5606480b30636) (w 0x8fc19c80710eed 0xec424d82030d06 0x12c307849900c2 0x11cc2bc84130172)) (q (w 0x16429582e315e6 0x7413e82a1008e 0x73c0d4838503fe 0x1c7200ec003000e) (w 0x5cc36d805d02f6 0xe401e81a91006 0x34a01bc01b0746 0x29440cc81650282)))) (q (q (q (w 0xb8c2bc80bd1c8e 0x6c05483a3006e 0x440d48015003a 0xc6c340800d009a) (w 0x1d200ac0c90166 0x2ac1778e47005e 0xc6c01080ad015e 0x397200dc1a91112)) (q (w 0x22c018820300aa 0x6c0e78035047e 0x51c546896f13c6 0x134008801500c6) (w 0x18cc02d87c50f92 0x3405980530092 0x1c18d80c90d02 0x31c02740118006))) (q (q (w 0x1f9400b863305c6 0x28401182690a2a 0x1a0400880290356 0x2cc02280070012) (w 0x1a0400680510192 0xe4c6564011800e 0xdcc25c89e30482 0xa43dd807705b6)) (q (w 0x4442c88550fb2 0x3402880c90166 0x4600180070d02 0x200ac51301b5) (w 0x14ac50a80070006 0x543e6800d1c56 0x600380290352 0x39c00786851195)))))) (q (q (q (q (w 0xaa40098bf30aee 0x1b8c0c38d250016 0x1cc3f28b1b0fd6 0x43f187d90fd6) (w 0x60088003000e 0x31c3fd81210119 0x1ecc0d58023003e 0x14541e18bff0032)) (q (w 0x111c059806f0fce 0x2406a80330652 0x2e0038681001a 0x2c03780410fd5) (w 0x3c401840018002 0x66a005c0070006 0x2a401580bd02ca 0x4a42bc83a3014e))) (q (q (w 0x3c062884b004e 0xc32689550016 0x24005c51504d2 0x36003812b0d02) (w 0x1a005c00b000d 0x92007c00300ae 0x215442b859b0776 0x2c0398249001e)) (q (w 0x4ac04981a309ba 0xc003809d000a 0x3c6415d8880800b 0x214c44b80731122) (w 0x1c000800d000a 0x24c0338042800b 0x1e409c80dd06e2 0x2e0018007143a)))) (q (q (q (w 0x2d3c4d384e30d55 0x3bc44c87591166 0x1d6c047800b111e 0xb41c783d3166e) (w 0x8fc16b82d3039e 0x27435882031486 0x287409c80f301ba 0x4ac34080090a2a)) (q (w 0xcc194800100f2 0xc003800501aa 0x2e17483748013 0x21e4454859b0049) (w 0x3600188a10776 0x2f41138655059d 0x2ef40738263175e 0x212c2bc8cab140a))) (q (w 0x1e2c3198889040a 0x3400183c30066 0x3540958515116a 0x1c04984dd0016) (w 0x225a001c0410006 0x1400480030082 0xf50002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h58 h59 h64 h74 h78 h79 h96 h100 h106 h120 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,Z934,(R u36 Z1771 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z175,Z4124,Z175,Z175⟩,(R u85 Z1066 85),(R u37 Z1972 37),Z3052⟩,⟨Z532,(R u121 Z1271 121),(R Z2222 u123 123),Z3327⟩,⟨(R u79 Z762 79),(R u85 Z1482 85),Z2444,Z3703⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,(R u36 Z1825 36),(R u120 Z2794 120)⟩,⟨⟨(R u78 Z288 78),Z4145,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1108 85),Z2020,(R u121 Z3138 121)⟩,⟨(R u79 Z555 79),(R (R Z1337 u74 74) u122 122),(R u37 Z2290 37),Z3428⟩,⟨Z795,(R u78 Z1532 78),Z2541,Z3822⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1890 101),(R u127 Z2850 127)⟩,⟨Z353,(R u85 Z1157 85),(R Z2086 u42 42),(R Z3206 u122 122)⟩,⟨Z601,Z1375,(R u106 Z2367 106),Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z1597 127),(R Z2593 u122 122),Z3908⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,Z1033,(R u101 Z1932 101),(R u120 Z2910 120)⟩,⟨(R u1 Z415 1),(R u120 Z1215 120),Z2183,(R u127 Z3293 127)⟩,⟨(R u78 Z705 78),Z1440,Z2413,Z3613⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4000,(R u1 Z11 1),(R u1 Z11 1)⟩,Z944,Z1782,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z184,Z4128,Z184,Z184⟩,Z1076,(R u101 Z1987 101),Z3098⟩,⟨(R u79 Z539 79),Z1282,Z2255,Z3378⟩,⟨(R u79 Z766 79),(R u85 Z1490 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2798⟩,⟨⟨(R Z296 u69 69),Z4151,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),(R Z2035 u56 56),Z3158⟩,⟨Z562,Z1341,Z2325,Z3489⟩,⟨(R u79 (R u78 Z804 78) 79),Z1544,Z2560,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1018,(R u101 Z1895 101),(R u120 Z2890 120)⟩,⟨Z391,(R u85 Z1169 85),(R u121 Z2102 121),(R u127 Z3239 127)⟩,⟨(R Z612 u74 74),(R Z1391 u123 123),(R u106 Z2372 106),Z3545⟩,⟨(R u85 (R u65 Z868 65) 85),(R u32 Z1609 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3912⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4087,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1038,(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨Z473,(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3301 120)⟩,⟨(R u78 Z717 78),(R Z1445 u96 96),(R u79 Z2417 79),Z3641⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),Z2677,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,Z1809,Z2771⟩,⟨⟨(R Z193 u100 100),Z4134,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u79 Z544 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2262 106),Z3412⟩,⟨(R u79 Z771 79),(R u32 Z1501 32),Z2484,Z3757⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4029,(R Z61 u130 130),(R Z61 u130 130)⟩,Z988,(R u37 Z1874 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u79 Z331 79),Z4158,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1131 21),(R u120 Z2051 120),Z3178⟩,⟨Z570,Z1358,(R (R Z2351 u14 14) u42 42),Z3498⟩,⟨(R u79 Z810 79),Z1553,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3872⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,Z1905,(R u120 Z2900 120)⟩,⟨Z401,Z1182,(R u106 Z2154 106),(R u127 Z3253 127)⟩,⟨(R Z617 u74 74),Z1423,Z2382,Z3557⟩,⟨Z894,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2623,Z3920⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4091,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1044 21),Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z484 u14 14) u42 42),(R u57 Z1239 57),Z2201,Z3317⟩,⟨(R u78 (R Z722 u74 74) 78),(R u21 Z1452 21),(R u127 (R u79 Z2424 79) 127),Z3649⟩,⟨Z925,(R u36 Z1728 36),(R u120 Z2684 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R Z1813 u100 100),(R u120 Z2790 120)⟩,⟨⟨(R u78 Z284 78),Z4139,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1104 85),Z2009,(R u57 Z3112 57)⟩,⟨Z548,Z1315,(R u37 Z2278 37),Z3420⟩,⟨(R u79 Z775 79),(R u32 Z1513 32),Z2488,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R u37 Z1882 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨(R u79 Z344 79),(R u21 Z1143 21),(R Z2059 u100 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3505⟩,⟨(R u78 Z818 78),(R u79 Z1591 79),(R Z2588 u122 122),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1028,(R u37 Z1910 37),(R u120 Z2906 120)⟩,⟨Z405,(R u32 Z1196 32),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1430,(R (R Z2408 u15 15) u63 63),Z3608⟩,⟨Z899,Z1659,Z2639,Z3924⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4097,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1057 21),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨Z520,(R u57 Z1251 57),(R Z2217 u123 123),Z3322⟩,⟨(R u79 Z756 79),(R Z1470 u157 157),(R u127 (R u79 Z2428 79) 127),Z3666⟩,⟨Z929,(R u106 Z1758 106),(R Z2697 u100 100),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3997,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u36 Z1773 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z178,Z4125,Z178,Z178⟩,(R u85 Z1068 85),(R Z1983 u167 167),Z3095⟩,⟨(R Z533 u15 15),(R u121 Z1274 121),(R u106 Z2250 106),Z3328⟩,⟨(R u79 Z763 79),(R u85 Z1484 85),Z2450,Z3742⟩⟩,⟨⟨⟨Z35,Z4020,Z35,Z35⟩,Z972,(R u36 Z1831 36),(R u120 Z2795 120)⟩,⟨⟨(R u78 Z290 78),Z4146,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1109 85),(R u36 Z2022 36),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u79 Z556 79),(R (R Z1338 u74 74) u122 122),(R u101 Z2304 101),Z3430⟩,⟨(R u32 Z796 32),Z1533,Z2547,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2851⟩,⟨(R Z374 u136 136),(R u85 Z1166 85),(R u121 (R u106 Z2093 106) 121),(R Z3207 u122 122)⟩,⟨Z609,Z1384,(R u106 (R u78 Z2368 78) 106),Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 (R u79 Z1598 79) 127),Z2594,Z3909⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1035,(R u101 Z1933 101),(R u120 Z2911 120)⟩,⟨(R u65 Z446 65),(R u120 Z1218 120),Z2185,(R u127 (R u120 Z3295 120) 127)⟩,⟨(R u78 Z706 78),(R Z1441 u96 96),(R u127 Z2414 127),Z3632⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4001,(R u1 Z16 1),(R u1 Z16 1)⟩,Z945,Z1785,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z190 u100 100),Z4130,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R (R Z3099 u122 122) u123 123)⟩,⟨Z541,Z1288,Z2256,Z3380⟩,⟨(R u79 Z768 79),(R u85 Z1493 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2804⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,Z1128,(R u120 Z2045 120),Z3166⟩,⟨Z565,Z1352,Z2329,Z3491⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1545 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1019,(R u101 Z1896 101),(R u120 Z2892 120)⟩,⟨Z392,(R u85 Z1170 85),(R u121 Z2106 121),(R u127 Z3246 127)⟩,⟨(R Z613 u74 74),(R Z1392 u123 123),(R u106 (R u78 Z2373 78) 106),Z3546⟩,⟨(R u85 (R u65 Z873 65) 85),(R u32 Z1614 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4088,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1039,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨(R (R Z481 u14 14) u42 42),(R u120 Z1227 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3302⟩,⟨(R u78 (R Z718 u74 74) 78),(R Z1446 u96 96),(R u127 (R u79 Z2418 79) 127),Z3642⟩,⟨Z922,Z1712,(R u120 Z2678 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,Z1810,Z2773⟩,⟨⟨Z247,Z4135,Z247,Z247⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R Z3104 u122 122)⟩,⟨(R u79 Z545 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2265 106),Z3415⟩,⟨(R u79 Z772 79),(R u32 Z1504 32),Z2485,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u37 Z1875 37),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u79 Z334 79),Z4159,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1133 21),Z2052,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z576,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2354 u14 14) u42 42),Z3500⟩,⟨(R u79 Z812 79),(R u32 Z1554 32),Z2579,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1024,(R u37 Z1906 37),(R u120 Z2902 120)⟩,⟨Z402,(R u32 Z1187 32),(R (R u106 Z2164 106) u122 122),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z618,Z1424,Z2383,Z3559⟩,⟨Z896,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2626,Z3921⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,(R u21 Z1045 21),Z1958,(R u121 Z2939 121)⟩,⟨Z512,(R u57 Z1242 57),Z2205,Z3318⟩,⟨(R u78 (R Z723 u74 74) 78),(R u21 Z1456 21),(R u127 Z2425 127),Z3661⟩,⟨Z926,(R Z1737 u42 42),(R u120 Z2686 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R Z1814 u100 100),(R u120 Z2791 120)⟩,⟨⟨Z285,Z4141,Z285,Z285⟩,(R u85 Z1105 85),Z2011,(R Z3129 u63 63)⟩,⟨(R u79 Z550 79),Z1316,(R u37 Z2281 37),Z3422⟩,⟨(R u79 Z776 79),(R u32 Z1515 32),(R u57 Z2490 57),Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u37 Z1885 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z345,(R u21 Z1144 21),Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1368,(R u106 (R u78 Z2362 78) 106),Z3506⟩,⟨Z821,(R u127 Z1592 127),(R Z2589 u122 122),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1030,(R u37 Z1911 37),(R u120 Z2907 120)⟩,⟨Z406,(R u32 Z1199 32),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u78 Z654 78),Z1434,Z2409,Z3610⟩,⟨Z900,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123),Z3926⟩⟩,⟨⟨⟨Z162,Z4098,Z162,Z162⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),(R u121 Z2943 121)⟩,⟨Z521,Z1256,(R Z2219 u123 123),Z3323⟩,⟨(R u79 Z757 79),(R u85 Z1475 85),Z2435,Z3668⟩,⟨Z930,(R Z1761 u100 100),Z2700,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R u1 Z7 1),(R u1 Z7 1)⟩,Z941,(R u36 Z1774 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z179,Z4126,Z179,Z179⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z3096⟩,⟨(R Z534 u15 15),(R u121 Z1277 121),(R u106 Z2252 106),Z3352⟩,⟨(R u79 Z764 79),(R u85 Z1487 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3743⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2796⟩,⟨⟨(R u78 Z291 78),Z4148,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1110 85),Z2026,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u79 Z557 79),(R (R Z1339 u74 74) u122 122),(R u101 Z2310 101),Z3469⟩,⟨(R u32 Z797 32),(R u78 Z1536 78),Z2548,Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R u101 Z1892 101),(R u127 Z2852 127)⟩,⟨(R Z377 u136 136),(R u85 Z1167 85),(R u121 (R u106 Z2096 106) 121),(R Z3209 u122 122)⟩,⟨Z610,(R Z1389 u123 123),(R u78 Z2370 78),Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 (R u79 Z1599 79) 127),Z2610,Z3910⟩⟩,⟨⟨⟨Z146,Z4085,Z146,Z146⟩,Z1036,(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨(R Z455 u74 74),Z1220,Z2188,(R u127 Z3296 127)⟩,⟨(R u78 Z707 78),(R Z1442 u96 96),(R u79 Z2415 79),Z3635⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),(R u120 Z2674 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,Z1791,Z2753⟩,⟨⟨(R Z191 u100 100),Z4131,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R (R Z3100 u122 122) u123 123)⟩,⟨Z542,Z1293,Z2259,Z3384⟩,⟨(R u79 Z769 79),Z1496,Z2482,Z3755⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,Z983,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2806⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4156,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1129,Z2046,Z3167⟩,⟨Z566,Z1353,Z2332,Z3495⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z1546 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1020,(R u101 Z1898 101),(R u120 Z2894 120)⟩,⟨Z395,(R u85 Z1171 85),(R u121 Z2109 121),(R u127 Z3247 127)⟩,⟨(R Z614 u74 74),(R Z1393 u123 123),(R u106 (R u78 Z2374 78) 106),Z3551⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 Z1620 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨Z155,Z4089,Z155,Z155⟩,Z1040,(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨(R (R Z482 u14 14) u42 42),(R Z1229 u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨(R u78 (R Z719 u74 74) 78),Z1447,(R u127 Z2420 127),Z3644⟩,⟨Z923,(R u36 Z1724 36),(R u120 Z2680 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,Z1811,(R Z2776 u56 56)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4136,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z3105⟩,⟨Z546,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2274 u100 100),Z3417⟩,⟨(R u79 Z773 79),Z1507,Z2486,Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,(R u37 Z1878 37),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z335 79),Z4165,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1140 21),(R u120 Z2053 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2356 106),Z3501⟩,⟨(R u78 Z814 78),(R u32 Z1558 32),Z2583,Z3899⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1026,(R u37 Z1907 37),(R u120 Z2903 120)⟩,⟨Z403,(R u32 Z1190 32),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1428,Z2387,Z3560⟩,⟨Z897,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2627,Z3922⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4093,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨Z515,(R u57 Z1245 57),Z2211,Z3319⟩,⟨(R u79 Z753 79),(R u21 Z1458 21),(R u79 Z2426 79),Z3663⟩,⟨Z927,(R u106 Z1755 106),Z2688,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R Z1815 u100 100),(R u120 Z2792 120)⟩,⟨⟨Z286,Z4142,Z286,Z286⟩,(R u85 Z1106 85),(R u36 Z2016 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u79 Z551 79),Z1325,(R u37 Z2284 37),Z3424⟩,⟨Z777,Z1518,(R u121 Z2516 121),Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),(R u120 Z2842 120)⟩,⟨(R u79 Z346 79),(R Z1154 u151 151),(R u57 Z2076 57),Z3204⟩,⟨Z599,Z1372,(R u78 Z2365 78),Z3517⟩,⟨Z830,(R u127 (R u79 Z1595 79) 127),(R Z2591 u122 122),Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1031,(R u37 Z1913 37),(R u120 Z2908 120)⟩,⟨(R u1 Z408 1),(R Z1205 u56 56),Z2170,(R u127 Z3291 127)⟩,⟨(R u79 Z656 79),Z1435,(R u127 Z2411 127),Z3611⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123),Z3927⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨Z522,(R u121 Z1265 121),(R Z2220 u123 123),Z3325⟩,⟨(R u79 Z760 79),(R u85 Z1478 85),Z2437,Z3670⟩,⟨Z931,Z1765,(R u37 (R u21 Z2710 21) 37),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u36 Z1775 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z181,Z4127,Z181,Z181⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z3097⟩,⟨(R Z538 u15 15),(R u121 Z1280 121),(R u106 Z2253 106),Z3357⟩,⟨(R u79 Z765 79),(R u85 Z1488 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3747⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2797⟩,⟨⟨(R u78 Z293 78),Z4149,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1111 85),(R u36 Z2029 36),(R u121 Z3150 121)⟩,⟨Z558,(R (R Z1340 u74 74) u122 122),(R u101 Z2317 101),Z3488⟩,⟨(R (R Z799 u14 14) u15 15),(R u78 Z1543 78),Z2551,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1017,(R u101 Z1894 101),(R u120 Z2887 120)⟩,⟨(R Z379 u136 136),(R u85 Z1168 85),(R u121 (R u106 Z2100 106) 121),(R Z3210 u122 122)⟩,⟨Z611,(R Z1390 u123 123),(R u78 Z2371 78),Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),(R u32 Z1608 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨Z149,Z4086,Z149,Z149⟩,Z1037,(R u101 Z1935 101),(R u57 Z2924 57)⟩,⟨Z462,(R u120 Z1221 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 (R u120 Z3298 120) 127)⟩,⟨(R u78 Z713 78),(R Z1443 u96 96),(R u127 Z2416 127),Z3639⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),Z2675,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,Z1808,Z2770⟩,⟨⟨(R Z192 u100 100),Z4133,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u79 Z543 79),Z1305,(R u106 Z2261 106),Z3388⟩,⟨(R u79 Z770 79),Z1500,Z2483,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,(R u37 Z1873 37),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4157,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1130 21),(R u120 Z2047 120),Z3168⟩,⟨Z567,Z1355,Z2343,Z3496⟩,⟨(R u79 Z808 79),(R Z1548 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3870⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1022,(R u101 (R Z1904 u69 69) 101),(R u120 Z2896 120)⟩,⟨Z400,Z1180,(R u106 Z2144 106),(R u127 Z3251 127)⟩,⟨(R Z615 u74 74),Z1422,(R u78 Z2375 78),Z3555⟩,⟨Z883,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2620 u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4090,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1041,(R u101 Z1939 101),(R u57 Z2928 57)⟩,⟨(R Z483 u42 42),Z1235,Z2200,(R u120 Z3307 120)⟩,⟨(R u78 (R Z720 u74 74) 78),(R u21 Z1449 21),(R u79 Z2421 79),Z3645⟩,⟨Z924,(R u36 Z1725 36),Z2682,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R Z1812 u100 100),(R Z2777 u56 56)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4138,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u57 Z3111 57)⟩,⟨Z547,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3418⟩,⟨(R u79 Z774 79),(R u32 Z1511 32),Z2487,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨(R u79 Z343 79),(R u21 Z1142 21),(R u120 Z2057 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3503⟩,⟨(R u78 Z816 78),(R (R Z1579 u15 15) u63 63),Z2586,Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,(R u37 Z1908 37),(R u120 Z2904 120)⟩,⟨Z404,(R u32 Z1193 32),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1429,(R (R Z2406 u15 15) u63 63),Z3602⟩,⟨Z898,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2630,Z3923⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4094,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1050 21),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨Z516,(R u57 Z1248 57),Z2214,Z3321⟩,⟨(R u79 Z754 79),(R u21 Z1462 21),(R u127 (R u79 Z2427 79) 127),Z3665⟩,⟨Z928,(R u106 Z1756 106),(R u120 Z2691 120),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u36 Z1819 36),(R u120 Z2793 120)⟩,⟨⟨(R u78 Z287 78),Z4143,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1107 85),(R u36 Z2018 36),(R u121 Z3137 121)⟩,⟨Z554,(R Z1336 u122 122),(R u37 Z2287 37),Z3427⟩,⟨(R u32 Z794 32),(R Z1525 u14 14),Z2537,Z3821⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4041,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R u127 Z2849 127)⟩,⟨(R Z349 u69 69),(R u85 Z1156 85),(R u57 Z2080 57),(R Z3205 u122 122)⟩,⟨Z600,Z1373,(R u106 Z2366 106),Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1596 79),(R Z2592 u122 122),Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1032,(R u37 Z1915 37),(R u120 Z2909 120)⟩,⟨(R u1 Z414 1),Z1214,Z2181,(R u127 (R u120 Z3292 120) 127)⟩,⟨(R u78 Z701 78),Z1436,(R u79 Z2412 79),Z3612⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),(R Z2644 u123 123),Z3930⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z528,(R u121 Z1268 121),(R Z2221 u123 123),Z3326⟩,⟨(R u79 Z761 79),(R u85 Z1481 85),Z2439,Z3689⟩,⟨Z932,(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
