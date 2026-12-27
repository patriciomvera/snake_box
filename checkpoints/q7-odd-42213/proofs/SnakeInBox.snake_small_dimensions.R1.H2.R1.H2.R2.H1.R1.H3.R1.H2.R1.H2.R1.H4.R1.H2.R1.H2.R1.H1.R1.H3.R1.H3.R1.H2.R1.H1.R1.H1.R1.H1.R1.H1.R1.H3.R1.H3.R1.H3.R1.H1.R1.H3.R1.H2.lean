import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 1384489) (lf 647245) (lf 7449927727)) (node (node (lf 110510650499207) (lf 138553901154406) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 6510223377) (lf 1121531563521933496)) (node (lf 83418980840616371454885892) (lf 4228341787) (lf 68725987057741) (lf 3227907)) (node (lf 8117414157133615890572) (lf 17248493745) (lf 1013431976714698912) (lf 3285391))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 6241787981) (lf 7382859856)) (node (lf 15944059559941) (lf 797232803100295312) (lf 679955) (lf 2072701)) (node (lf 117110136283269) (lf 68723570745373) (lf 123709890928845) (lf 3309861)) (node (lf 53328528777233) (lf 1728707) (lf 1099008066618687652) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 1597547) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 8707854109071898083468) (lf 2007219)) (node (lf 6493974569610265067656) (lf 270245118056103956) (lf 1098995421161226388) (lf 9335178535360133824700)) (node (lf 101715631349909) (lf 103915996946589) (lf 6510338139) (lf 3277117)) (node (lf 1368227) (lf 7822338331541218279556) (lf 15638257865) (lf 126454038577176))) (node (node (node (lf 22541666164743) (lf 123159530176596) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 16040714439) (lf 2072821)) (node (lf 46730922074131) (lf 507942) (lf 4501428942933745877018) (lf 9445881518900173848766)) (node (lf 18143888236565) (lf 12819341497) (lf 123160269373646) (lf 3342667)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 1958123) (lf 136349911810076)))) (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 26391030841380) (lf 1695949) (lf 69826438291503)) (node (node (lf 84122371432581) (lf 16912449643) (lf 84122371432581) (lf 84122371432581)) (lf 26941189333009) (lf 123709085573265) (lf 8523849851)) (node (lf 99516339626131) (lf 12685107355) (lf 51132995575837) (lf 3326211)) (node (lf 6375858203) (lf 1153025970829459632) (lf 1153045214430625952) (lf 3187075))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 5167947789) (lf 7248412720)) (node (lf 112710479126669) (lf 3557187603) (lf 1744981) (lf 68726792364093)) (node (lf 1253401) (lf 12685107381) (lf 123709890863261) (lf 3309863)) (node (lf 123705863938201) (lf 46734143692805) (lf 61029808136231) (lf 15771762704))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 3984766962290204639244) (lf 7449747535) (lf 2023603)) (node (lf 7674638256168252833928) (lf 101716973625493) (lf 6308905030) (lf 69826438225983)) (node (lf 828750302635278484) (lf 9298010295745849426076) (lf 69825498701903) (lf 3227973)) (node (lf 29140078370853) (lf 6912811079) (lf 128108608430249) (lf 138548666662936))) (node (node (node (lf 22541666164741) (lf 136353669906516) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 1712209) (lf 2007221)) (node (lf 15944596496389) (lf 101716973658265) (lf 14967070875) (lf 17249067261)) (node (lf 51129505521685) (lf 12819308721) (lf 53332690051105) (lf 3342673)) (node (lf 2751782919) (lf 44535120453641) (lf 8389501005) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 101716705222821) (lf 1695939) (lf 131407143362735)) (node (node (lf 110511187370117) (lf 138555109113976) (lf 110511187370117) (lf 110511187370117)) (lf 3288703017) (lf 1008921229322191048) (lf 8523833403)) (node (lf 99516339658901) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 3326217)) (node (lf 2214830105) (lf 1153024871049330848) (lf 15906709701) (lf 3342715))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 15906513101) (lf 811091)) (node (lf 96216999387271) (lf 12148170899) (lf 50583239802900) (lf 563017030879117372)) (node (lf 2147688468) (lf 139100906021045) (lf 139103053717661) (lf 3244331)) (node (lf 10805780625) (lf 117111747322053) (lf 60480052314150) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 116561655005256) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 7449862223) (lf 1859795)) (node (lf 10134659219) (lf 9002857885867424759972) (lf 6308905030) (lf 69826371108926)) (node (lf 1269787) (lf 8523341883) (lf 778331) (lf 3227975)) (node (lf 99517413531813) (lf 6912794631) (lf 136904835670185) (lf 98966515908636))) (node (node (node (lf 40133852274697) (lf 15033262176) (lf 40133852274697) (lf 40133852274697)) (lf 4058562945784431820814) (lf 5436465169) (lf 17114783975)) (node (lf 46730922074117) (lf 16711622825) (lf 68725987057755) (lf 141304224751841)) (node (lf 3394471143134332141588) (lf 17248542881) (lf 53332622934048) (lf 3318163)) (node (lf 6912532487) (lf 43985364615176) (lf 16980484301) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 1925339) (lf 7449976913)) (node (lf 110512261177481) (lf 11879702673) (lf 696403) (lf 16980599003)) (node (lf 117110136316053) (lf 68723570860061) (lf 123709890977949) (lf 3178789)) (node (lf 6509830169) (lf 680003) (lf 1099008067021586628) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 13758931085) (lf 2023669)) (node (lf 1187857) (lf 33538661720085) (lf 117112149942421) (lf 9445872513900345131228)) (node (lf 84122774184073) (lf 16980091061) (lf 9298154428528259072156) (lf 3178801)) (node (lf 319523) (lf 13490495621) (lf 9076843046387410583718) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 15772221512) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 14966989007) (lf 16980582645)) (node (lf 12013756563) (lf 9002857885867424645268) (lf 8255152219) (lf 9445881521099734106334)) (node (lf 102265051635858) (lf 8523341871) (lf 1040479) (lf 3195211)) (node (lf 11342749829) (lf 127007083520135) (lf 909419) (lf 123155772080156))) (node (node (node (lf 79791760533807327459983364) (lf 139653010145376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 53331750395921) (lf 141303956185273)) (node (lf 46732801187861) (lf 1531963) (lf 68725718605853) (lf 1157564759124410592)) (node (lf 6936696433977169445004) (lf 12685025441) (lf 123710025212065) (lf 3342691)) (node (lf 127004935774343) (lf 8560226109437932765320) (lf 1135037413930401964) (lf 1925283))))) (node (node (node (node (node (lf 155653) (lf 11274838056) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 745551) (lf 8523735119)) (node (node (lf 92919001325703) (lf 139653412798566) (lf 92919001325703) (lf 92919001325703)) (lf 16040452239) (lf 101553310987325458780586000) (lf 1153058410315186360)) (node (lf 86321931657363) (lf 8254906427) (lf 53332555702301) (lf 3252619)) (node (lf 4228128795) (lf 17248493729) (lf 1153045214564941984) (lf 3309935))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 7315529805) (lf 7382859824)) (node (lf 42333143965709) (lf 1466419) (lf 14698586323) (lf 68727732019293)) (node (lf 6641530511650192507012) (lf 11658617006051033448476) (lf 139103322218709) (lf 3326245)) (node (lf 53328528744465) (lf 1859779) (lf 1099008067021340836) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 1925315) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 1695823) (lf 2056439)) (node (lf 7674566190327676371080) (lf 32988905898004) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (lf 101715094446217) (lf 139100905971885) (lf 6510338127) (lf 3309885)) (node (lf 1466531) (lf 1630279) (lf 15638257833) (lf 10201423896))) (node (node (node (lf 40133852209159) (lf 126458065109076) (lf 40133852209159) (lf 40133852209159)) (lf 4228259887) (lf 16040845519) (lf 16980549845)) (node (lf 29139004465171) (lf 12416622761) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 33537319477275) (lf 12819341489) (lf 139652943790286) (lf 3178833)) (node (lf 1368103) (lf 1646665) (lf 1925347) (lf 138548935098396)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 22542538801160) (lf 1679555) (lf 110621361574202983892762670)) (node (node (lf 92918464454789) (lf 16913358972) (lf 92918464454789) (lf 92918464454789)) (lf 3288719401) (lf 123709085556937) (lf 8389615707)) (node (lf 117108525670547) (lf 12819325083) (lf 68725718556701) (lf 3350935)) (node (lf 6375858191) (lf 1153025970829459616) (lf 1859683) (lf 3219847))) (node (node (node (lf 9463472261) (lf 138550545711156) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 7315628109) (lf 1007715)) (node (lf 918828891648401540) (lf 483379) (lf 51132995624981) (lf 68727664902236)) (node (lf 18143619751945) (lf 12685107357) (lf 139103322218653) (lf 3326247)) (node (lf 10805813393) (lf 46734412128261) (lf 60480052543558) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 6375989319) (lf 2056419)) (node (lf 1204243) (lf 103915996881045) (lf 770130) (lf 69827176546398)) (node (lf 828746454143238280) (lf 1564735) (lf 6510338127) (lf 3260741)) (node (lf 29139809902597) (lf 4899528711) (lf 16712016073) (lf 139648178307096))) (node (node (node (lf 40133852209157) (lf 138552693194836) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 53331750412361) (lf 16443416757)) (node (lf 29139004497941) (lf 136901614280873) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 51131384602653) (lf 12819308705) (lf 53332689952801) (lf 3178845)) (node (lf 6912548903) (lf 43985364631620) (lf 8389500973) (lf 1335363)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 1794255) (lf 140203773255855)) (node (node (lf 110512261111941) (lf 139654620758136) (lf 110512261111941) (lf 110512261111941)) (lf 3288670225) (lf 941365585509941392) (lf 8255135803)) (node (lf 117108525703317) (lf 1548349) (lf 105181121517887267174711324) (lf 3178773)) (node (lf 2214830097) (lf 1597507) (lf 15906709669) (lf 83572547584016))) (node (node (node (lf 10000375941) (lf 14227767363) (lf 10000375941) (lf 10000375941)) (lf 1433763) (lf 14027432077) (lf 811059)) (node (lf 113809185431687) (lf 837768498751226002) (lf 46734747664404) (lf 68726725247036)) (node (lf 1677885448) (lf 139100906021021) (lf 139103053652125) (lf 3260715)) (node (lf 15100813465) (lf 13758963909) (lf 9076870068535266394310) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 123158724870216) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 7449731087) (lf 1859763)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 1794139) (lf 141304358887647)) (node (lf 1946378259) (lf 516143) (lf 8523604059) (lf 3293511)) (node (lf 11611218085) (lf 98531217785703672605851654) (lf 1117020816129196200) (lf 13087506460))) (node (node (node (lf 40134926016521) (lf 15772418144) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 53331750395977) (lf 2039929)) (node (lf 46732801155093) (lf 16711622809) (lf 53332555816989) (lf 17249050873)) (node (lf 3394471143134332141580) (lf 12685090993) (lf 53332622835744) (lf 3162467)) (node (lf 88859811084653856798556166) (lf 128106595147913) (lf 16980484269) (lf 15033720928)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 7449976881)) (node (lf 110512261243017) (lf 11879686313) (lf 6107603027) (lf 16980598971)) (node (lf 99516339626117) (lf 33538661785629) (lf 139103053766869) (lf 3195173)) (node (lf 6509830161) (lf 811075) (lf 1099008067021586596) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 15435874371) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 15906611405) (lf 2056437)) (node (lf 26940249612297) (lf 32988906012708) (lf 1098999269653364932) (lf 9445872513900345131196)) (node (lf 101715094462613) (lf 12684992669) (lf 1826911) (lf 3326257)) (node (lf 417827) (lf 14295867589) (lf 9076870068535266164902) (lf 109961363914776))) (node (node (node (lf 13356032135) (lf 136352864600136) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 16040730831) (lf 2040053)) (node (lf 1220629) (lf 4161159206) (lf 6376087635) (lf 9445881521099734106302)) (node (lf 119857237680274) (lf 17114325179) (lf 8523604047) (lf 3244363)) (node (lf 12148121765) (lf 127007486173319) (lf 876643) (lf 126454307012636))) (node (node (node (lf 79791760605864921497911300) (lf 15435915366) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745419407) (lf 6510223433) (lf 1153058410315284712)) (node (lf 46732801122309) (lf 4228358203) (lf 53332555767885) (lf 3162371)) (node (lf 8117288054694580748428) (lf 17248526513) (lf 141302345474257) (lf 3309933)) (node (lf 127005338427527) (lf 1044945627757707400) (lf 1957999) (lf 16644333688))))) (node (node (node (node (node (lf 155655) (lf 13087604776) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 876635) (lf 8523735087)) (node (node (lf 110511187370119) (lf 16643981419) (lf 110511187370119) (lf 110511187370119)) (lf 8781505959783715618958) (lf 123709085573321) (lf 1153058410180968632)) (node (lf 99516071190675) (lf 12819341499) (lf 68725987057693) (lf 3260675)) (node (lf 6375612443) (lf 17248428193) (lf 9445746397716005126304) (lf 3342703))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 876589) (lf 6241755205) (lf 60480387940400)) (node (lf 86321394720901) (lf 434227) (lf 14295916691) (lf 68727732019261)) (node (lf 7822230220957683957892) (lf 11658900734477227950108) (lf 123709890928797) (lf 3211559)) (node (lf 88521223381137) (lf 1613893) (lf 1892455) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 5436465223) (lf 2023651)) (node (lf 7674638256168252850316) (lf 103915996995733) (lf 1098999269653250196) (lf 2089087)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 8523620447) (lf 3350935)) (node (lf 1859747) (lf 5302198343) (lf 136904835915977) (lf 15771828248))) (node (node (node (lf 40134925950983) (lf 14227955796) (lf 40134925950983) (lf 40134925950983)) (lf 7449485359) (lf 14966972559) (lf 16980549813)) (node (lf 46731190509587) (lf 12416622745) (lf 14832853147) (lf 141304359002361)) (node (lf 51131384569883) (lf 12819341473) (lf 1843297) (lf 3211601)) (node (lf 3154452519) (lf 44535120453701) (lf 2056427) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 26391030841352) (lf 1794253) (lf 140203773452495)) (node (node (lf 110510650499205) (lf 17046683755) (lf 110510650499205) (lf 110510650499205)) (lf 3288719377) (lf 123709085556881) (lf 8389615675)) (node (lf 117110136283283) (lf 12550824091) (lf 68725718491165) (lf 3178761)) (node (lf 51681207517210) (lf 1153025970829394080) (lf 13060772241828601151522) (lf 3277179))) (node (node (node (lf 10000343173) (lf 139650057355316) (lf 10000343173) (lf 10000343173)) (lf 1417379) (lf 14027432133) (lf 1007699)) (node (lf 918828892453707908) (lf 417811) (lf 51132995510293) (lf 68727664902204)) (node (lf 17593863929864) (lf 16980091067) (lf 139103053717709) (lf 3162411)) (node (lf 123705863938193) (lf 11953832472922519257092) (lf 60480052543526) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 7449731143) (lf 2056403)) (node (lf 3422724115) (lf 134702859460757) (lf 671814) (lf 69827176546366)) (node (lf 828750302635278472) (lf 516155) (lf 8523620447) (lf 3342661)) (node (lf 10773096719422698307588) (lf 56629748359175) (lf 16712016041) (lf 10940022812))) (node (node (node (lf 40134925950981) (lf 139652204838996) (lf 40134925950981) (lf 40134925950981)) (lf 4228243471) (lf 5436465225) (lf 17114800375)) (node (lf 46731190542357) (lf 136901614280857) (lf 1810525) (lf 17249067257)) (node (lf 51129237020685) (lf 12819243169) (lf 53332622934096) (lf 3277149)) (node (lf 56627600613383) (lf 40136872591368) (lf 7315497005) (lf 1597603)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 1925327) (lf 1076488969238724782)) (node (node (lf 92919001391241) (lf 139654889193596) (lf 92919001391241) (lf 92919001391241)) (lf 11215841098488869093392) (lf 1008921229322190992) (lf 114248139091603012690067514)) (node (lf 99516071190661) (lf 33539064504349) (lf 123709890978005) (lf 3227925)) (node (lf 6509830173) (lf 565315) (lf 15637979301) (lf 85771570872336))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 14832738501) (lf 679987)) (node (lf 113811198713999) (lf 1482805) (lf 50583239688212) (lf 141304224653533)) (node (lf 2147688456) (lf 12685058221) (lf 8265136760400524181660) (lf 3309867)) (node (lf 15100813457) (lf 14295834821) (lf 9076870068535266394278) (lf 92369177608216))) (node (node (node (lf 13355835527) (lf 126457259802696) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 4058707078566841466894) (lf 1728691)) (node (lf 10403111059) (lf 9002839869819446395028) (lf 6376104027) (lf 141304358756543)) (node (lf 6107144219) (lf 8523341871) (lf 8523604047) (lf 3342663)) (node (lf 99517145063557) (lf 127007486189767) (lf 1925227) (lf 109961632350236))) (node (node (node (lf 40134926082057) (lf 136354475212896) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 5436448841) (lf 141303956300009)) (node (lf 29139004465157) (lf 136901614182553) (lf 68725718605909) (lf 17249050849)) (node (lf 3394471143134332092428) (lf 12685090977) (lf 53332488618016) (lf 3228003)) (node (lf 96218610196615) (lf 1044949476249747652) (lf 15906480301) (lf 15436374118)))) (node (node (node (node (lf 1089541) (lf 109963242962996) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 1679437) (lf 7449747505)) (node (lf 7379454313395251101828) (lf 11879686289) (lf 5704933395) (lf 17114816731)) (node (lf 117108525670533) (lf 68723570810925) (lf 121510733455517) (lf 3227941)) (node (lf 18143888220177) (lf 1614019) (lf 1062977070576468132) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 14832738445) (lf 2007267)) (node (lf 2951695233922430500872) (lf 32988906012692) (lf 990909030104334484) (lf 9445872513900345000124)) (node (lf 88520954929289) (lf 16980091053) (lf 6510338139) (lf 3178813)) (node (lf 811043) (lf 117111747289221) (lf 9076870067985174806694) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 14027448463) (lf 16712114389)) (node (lf 15944596496403) (lf 507954) (lf 8255168603) (lf 9445881521099733975230)) (node (lf 119859250946194) (lf 17114325167) (lf 140202833862875) (lf 3260747)) (node (lf 11611185285) (lf 927851487757353094) (lf 1007723) (lf 10469859356))) (node (node (node (lf 84122371432583) (lf 15772467302) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 53331750363153) (lf 9445854497302812360888)) (node (lf 83417800140907063963435012) (lf 4094124083) (lf 68725987057749) (lf 3187075)) (node (lf 8117414157133615939732) (lf 17248526497) (lf 123709890896033) (lf 3211631)) (node (lf 783718705347707014) (lf 1044949476249747592) (lf 8523735143) (lf 16912769148))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 110512261111943) (lf 16644923512) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 114912858284177) (lf 2056315)) (node (lf 117108257235091) (lf 12685107379) (lf 68725718556749) (lf 3293443)) (node (lf 6375858209) (lf 855787295642878112) (lf 1153045214564843680) (lf 3252619))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 876603) (lf 7315497029) (lf 7382630448)) (node (lf 95118293082253) (lf 3959857203) (lf 981901281160872082) (lf 68727731888189)) (node (lf 10134634630) (lf 11658900734477227884572) (lf 139103322218701) (lf 3227943)) (node (lf 10805813401) (lf 46734412161093) (lf 56631493189671) (lf 9664552976))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 6376005711) (lf 2023635)) (node (lf 7674638256168252850312) (lf 103916265447589) (lf 6376022087) (lf 69827243532351)) (node (lf 720660063086346376) (lf 139100905906333) (lf 794719) (lf 3178821)) (node (lf 1351717) (lf 56630151028807) (lf 136904835915945) (lf 136349643374616))) (node (node (node (lf 22541129293829) (lf 15772319828) (lf 22541129293829) (lf 22541129293829)) (lf 4228243495) (lf 16040714383) (lf 2007253)) (node (lf 46732801122323) (lf 16711622837) (lf 14967070931) (lf 141304359002337)) (node (lf 33537319477269) (lf 17248542909) (lf 53332690051153) (lf 3244369)) (node (lf 56628003282983) (lf 40136939708425) (lf 1941613) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 26391030824968) (lf 1925325) (lf 140203773452463)) (node (node (lf 92919001325701) (lf 17047576702) (lf 92919001325701) (lf 92919001325701)) (lf 26941055115281) (lf 123709085524113) (lf 8523833435)) (node (lf 86321931657349) (lf 16845856923) (lf 105180088500219139439820828) (lf 3211529)) (node (lf 1318945) (lf 1153025970560958624) (lf 1892579) (lf 3309947))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14832771277) (lf 1007667)) (node (lf 1140973575) (lf 12550840499) (lf 50583239802948) (lf 68727664771132)) (node (lf 17593863929864) (lf 103916399665309) (lf 121510330736797) (lf 3195179)) (node (lf 15100813469) (lf 11953868503918561476612) (lf 56631426072614) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 5302181903) (lf 2056371)) (node (lf 369322658980069395) (lf 6936804533563976614036) (lf 770118) (lf 69827176415294)) (node (lf 828750302635262088) (lf 8523341883) (lf 8523604059) (lf 3211591)) (node (lf 10773132750418740527108) (lf 6912860231) (lf 15638012073) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 126458870415456) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 6510223439) (lf 16712130791)) (node (lf 29138736029701) (lf 12416524441) (lf 53332555817045) (lf 17249067233)) (node (lf 51131384569877) (lf 17248542897) (lf 436900847076114464) (lf 3342685)) (node (lf 6912598055) (lf 43985364631560) (lf 13429788191944845393964) (lf 13423108168)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 1794243) (lf 1144045712696787118)) (node (lf 110511187435657) (lf 11879702697) (lf 1728595) (lf 17114833147)) (node (lf 117108257235077) (lf 68723570860085) (lf 139103322218715) (lf 3277077)) (node (lf 2214797329) (lf 581699) (lf 15906414757) (lf 10939924496))) (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 15906480325) (lf 67076786634802)) (node (lf 113261375774854) (lf 33538661834789) (lf 121510330785941) (lf 139104127525053)) (node (lf 17593863929864) (lf 12685058205) (lf 9298167940976811278492) (lf 3326251)) (node (lf 303139) (lf 117111478853765) (lf 8781695141208057757862) (lf 98966247473176))) (node (node (node (lf 11208417415) (lf 13422649416) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 14027448519) (lf 9224480056518695862450)) (node (lf 12013723795) (lf 9002857884217955877012) (lf 6241869907) (lf 140204310257855)) (node (lf 102814874558611) (lf 1040447) (lf 778319) (lf 3162443)) (node (lf 12148088997) (lf 113812943986823) (lf 893035) (lf 116558702215196))) (node (node (node (lf 79790579942186610048679940) (lf 138553498501216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 6510223437) (lf 136905775456441)) (node (lf 46731190509573) (lf 1116994424494424216) (lf 51133398294557) (lf 17249018081)) (node (lf 121506572181645) (lf 17248526521) (lf 123710025212113) (lf 3309923)) (node (lf 127005338443943) (lf 936859236700815496) (lf 139104127393965) (lf 1335403)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123400) (lf 5436448837) (lf 7315529777)) (node (lf 7379454317793297612932) (lf 11879653521) (lf 745555) (lf 17114816699)) (node (lf 117110136348821) (lf 68723570810909) (lf 139103053766813) (lf 3260709)) (node (lf 53328528777241) (lf 1630403) (lf 1099005867595432100) (lf 109960827043856))) (node (node (node (lf 7231862348606289805445) (lf 1925187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 15906480269) (lf 2007251)) (node (lf 2951695242168969052172) (lf 29140413874196) (lf 1098999269653364884) (lf 9445872513899808129212)) (node (lf 101715631349911) (lf 16980091037) (lf 69825498701915) (lf 3244349)) (node (lf 1351843) (lf 14295801989) (lf 16712016103) (lf 123155503644696))) (node (node (node (lf 40133315338247) (lf 139651399532616) (lf 40133315338247) (lf 40133315338247)) (lf 1433647) (lf 14966972615) (lf 16712114357)) (node (lf 29138736029715) (lf 409638) (lf 6376087579) (lf 9445881521099197104318)) (node (lf 1286173) (lf 139650796044462) (lf 140202833862863) (lf 3293515)) (node (lf 12148056197) (lf 1035937878814244998) (lf 1941739) (lf 15771861020))) (node (node (node (lf 92918464454791) (lf 136354877866086) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 5436416017) (lf 1153058410315284664)) (node (lf 83418980732527781374738436) (lf 8254890043) (lf 53332555767837) (lf 3195139)) (node (lf 8117414157133615939724) (lf 12416589985) (lf 1153045214564942032) (lf 3244399)) (node (lf 1035923583015338118) (lf 1044949476249731208) (lf 7449927759) (lf 17046986878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132234ac5dd0d29 0x150c26448978792 0x3cc0984899879e 0xb3c32082d89137) (w 0x227634486ce859f 0x1264265489f86ae 0x94c12a81789143 0x1aac31684ae9147)) (q (w 0xd6c1ae8238914b 0x22a631686ce914f 0x1afa455c6ef0b11 0x133a35fc6c30c76) (w 0x3cc15e46c38a8e 0xb4a457c2a5115b 0x22ce19b88b185ca 0x22d62d7863305bd))) (q (q (w 0x227a45bc3c9099d 0x18f42d148b98a9a 0x79416d459d8b3a 0x1cc40e6822906aa) (w 0x1c0437e87030e32 0x1b622d1c0070df6 0x57245dc6470c9a 0xc260bd81810612)) (q (w 0xb7245ec0710269 0x230636788bf8c5e 0x12f2461c6350995 0x12fa25ec4c50c7e) (w 0x131633186b90c9a 0x1ae2462c2a505b9 0x232633188c78d2e 0x1aba465c4990961)))) (q (q (q (w 0x126426648cd8d12 0x12642ac84ca919f 0x234e07582bc91a3 0x20b432c86e5118d) (w 0x21da463c8291056 0x87246ac6f30dee 0x1ba435e48d783ae 0x46425f48d98d2e)) (q (w 0x1bb4379889491b7 0x1a1431c868291bb 0xbcc17788128d07 0x237e34b86bc8d0b) (w 0x1f2c335833911b1 0x2362470c7bd0f92 0x19ea471c3390cca 0x1bbc2c148e58cba))) (q (q (w 0x2244374889291cf 0x174434148e991ba 0x23b62e7859891d7 0x1a143da82f10f8d) (w 0x23c631686ca91df 0xb8c3da48f38992 0xec425d48f585ca 0x23e634b86ba91ef)) (q (w 0x237a46dc66b11b5 0x4643eb48df8dce 0x192416948fb8fa2 0x23fe14d823891fb) (w 0x1fc443388a710d9 0x9b413482da9203 0x9b61d884bc84d3 0x1b021d8c2a5057d))))) (q (q (q (q (w 0x2002481c4ed0bce 0x2072482c8090232 0x20aa483c8510232 0x21a2484c65f0cb2) (w 0x2002485c6590cc6 0x207a486c2e505de 0x464436490f8cc6 0x19944874911905a)) (q (w 0x1cd43b8875e921f 0xb4a489c229080e 0x23ca48ac10d0562 0x1af2227c44f08a6) (w 0x23ce33284538672 0x1cde114870b0e6d 0xce40e888a70711 0xd1433286bc922f))) (q (q (w 0x246e34d82389233 0x23ec0888113103d 0x14c433184be91f7 0xfec21683fc923b) (w 0x24861258238923f 0x211e3fd88470035 0x248e33686e50cf9 0x2182492c1b31041)) (q (w 0x70410e49278366 0x12642594929837e 0x1cd639a82289257 0x1622496c66d0cfd) (w 0x148c46f492f89da 0x14ac48c49318cc6 0xa6c0e882209267 0x69c088814e926b)))) (q (q (q (w 0x69c19f8390926f 0x24ee1da84c09273 0x166249ec0970299 0x196c340493f8862) (w 0x250e376886c9283 0x167a4a2c10f029d 0x1a5c36c4947876a 0x252e3c387009293)) (q (w 0xeba4a6c0070e62 0x101c3ab86fd0e8e 0x167c12b85f8929f 0xd0c11c49518b32) (w 0x255627684c292a7 0x1d6a198c33112a5 0x252e20380071296 0xaea4a9c0290415))) (q (q (w 0x15142644957854a 0x256e2a6857292b3 0xb4a4aec5f10b31 0xa9416d495f8626) (w 0x258e0ed82d092c3 0xcce19983470471 0x1c2213dc27b016d 0x7040fe43478e16)) (q (w 0x1bf43a383ac83fb 0x1c2e20387570e13 0x25961a586870d9d 0x167a4b3c6890d55) (w 0x12c24b4c2bb038e 0xb6a4b5c4ff01f2 0x19ea4b6c2a506ae 0x196c33d496f8cde)))))) (q (q (q (q (q (w 0x25ce23d857492e3 0x8e24bac65b0cf9 0x151426749778d3e 0x25ee2f586ac92f3) (w 0x15ca4bec1990269 0x3b43e8497f8902 0x1c0c38080069303 0xafc31a84b08e03)) (q (w 0x260e2a685708e07 0x8e24c2c4270d55 0x11ec1f7498783ee 0x8a24c5c0751313) (w 0x11ec1f5494d929a 0x1cc63988228931b 0x1aaa4c7c63305b5 0xfb24c8c4b10c5a))) (q (q (w 0x1d6c203499380ea 0x265619482388eb7 0x12bc4cbc62d0d5d 0x17d62fa859a9333) (w 0x26024cdc25305a5 0x364159498181e6 0x267615182d681b3 0x1e624adc19912b5)) (q (w 0x166a4cfc07500e2 0x1bec00349a18be6 0xd5c17046fd8dfa 0x269619b87e29347) (w 0x1bee00387090df5 0x15c2384c313070d 0x17944bb49a789fe 0x26a61e186c292ef)))) (q (q (q (w 0x1b6a4d5c0db0261 0xd2c17049ad8d2e 0x26c631786ca935f 0xb7a4d9c2a505bd) (w 0x167a4dac4cd0c6a 0x18bc35749b7877e 0x11ec42f49b9857a 0x26f618f82bc9377)) (q (w 0x270615289bf81d6 0x270e0f183c31369 0x12ea4e2c3bf0979 0x36c26149c7876a) (w 0x205a4e5c2bd1393 0xe7c1ee49cd8a8a 0x273e32e868087bb 0x31c06084330921))) (q (q (w 0x25ae24c896a8923 0x205a4e8c2f50d05 0x274e0a787af012a 0x15c24eac0db0961) (w 0xbd44e749d7832a 0x17ac18e86ac93b3 0x277604d814e93b7 0x277e176865f0d01)) (q (w 0xb524cac3351329 0x181436549e183be 0x167c21b859a93c7 0x279e1d284bc93cb) (w 0x232a4f4c02f07fd 0x27b607c89eb8a16 0x8324f7c2f3139d 0x172c34149f180ea))))) (q (q (q (q (w 0xf242ac84ce93e7 0x133431885aa93eb 0xe2c14c899493ef 0x164c16849f9871e) (w 0x19fc32186490d76 0x229a4fdc65f0d06 0xce435d838b0be6 0xa7445349fd8d2e)) (q (w 0xb424ffc38b0722 0x94435d864f0496 0x280e28584b09403 0x19fa502c5fd0d95) (w 0x163c2dc4a078cba 0x602504c66f0b7e 0x183c11c4a0b814e 0x9dc12682a0941b))) (q (q (w 0xb3a507c38f0716 0x1e7a508c3910496 0x2652509c07500de 0x8e250ac3391116) (w 0x168250bc32b0676 0x6bc1c84a19874a 0x287623086169437 0x20a250fc65b0cfd)) (q (w 0x7ac2d84a218cb6 0x532512c5fd1447 0xbc16a4a27809a 0x227a514c115029e) (w 0x122c2c44a2b8ab2 0x27ea517c527145b 0x172c42f4a318672 0x28d634486ca9467)))) (q (q (q (w 0x2512497c469125d 0x165426049458122 0x28e61e185bc946f 0x225251dc4690b11) (w 0x16fc4a04a3d8ab2 0x11fc1f84a3f8cde 0x78c1e185b89483 0xb401782ce9487)) (q (w 0x291e2f385a0948b 0x24ca524c5fd10c5 0x9d449049338dea 0x292e02785b89243) (w 0xb4c16c82af1241 0x46426042d98722 0x293e2fe8a34949b 0x1b6a528c5bd0ba5))) (q (q (w 0x294e33885bd0c96 0x295631e865305a1 0x183c5294a578b36 0x18f432982d494b3) (w 0x297613b86da94b7 0x1a52fc4310b11 0x1cc1f84347868e 0xc4c1a5838a94c3)) (q (w 0x299614987ae94c7 0x13324f0c66913c1 0x77c1674a678792 0x266e4cd82d494d3) (w 0x29ae0058009024d 0x602536c5fd0c45 0xa4c3c94a6f806a 0x29ce14987ac94e3))))))) (q (q (q (q (q (q (w 0x1e7a53ac2930f41 0x148c25f4a778526 0x29ee29d858294f3 0x29f619e832d0471) (w 0x280a53fc6610d75 0xc42604a0381f2 0x18e408b814f1503 0x164435c4a838c8e)) (q (w 0x2a1e34486cc950b 0x1a1c16e834b0db9 0x17a43854a898c5e 0x193c2ef86ba9517) (w 0xce41c582d305b2 0x1b7c32186e085b3 0x1b8615881268dbf 0xaca029c05304f5))) (q (q (w 0xe7c1f0427b8386 0xf862f086148567 0xf02253c3a1094d 0x7040ff43c1873a) (w 0xf7e1cf83de83ff 0x17e230ac5e10c2d 0x6fc0f045f98bbe 0x36618680d883c3)) (q (w 0x2872186c1bf1241 0x44445946178bc2 0x17be2eb85ee9167 0xeba0f9c1b903e5) (w 0xe541d643af872a 0xf4e1cb83d2875b 0x1632305c5d90c15 0x6dc0e6458d8bb6)))) (q (q (q (w 0x73e0db81ce839b 0x24d2490c2e5126d 0x199c4a3493585c6 0x251e33089a0926f) (w 0x29324d0c667136d 0xd0c50049b78cd6 0x113e2aa844e8687 0x2a2a500c50513ad)) (q (w 0x6fc48b4a1d8bae 0x27f633089fc922f 0x1a0dbc1b70b45 0x1bfc00345a38e0e) (w 0x1e38280068dff 0x8a2382c72d0451 0x1ccc11447078e5e 0x1cb63ab84068453))) (q (q (w 0x101a397c759080d 0x1d7c20347338eba 0x101e3b084068eaf 0x16323acc7750b19) (w 0x1ddc2c6475d8ef2 0x16363b9858c8ebf 0x1a523b0c78d0d29 0x1e3c34a47738f22)) (q (w 0x1c163c487048d2b 0x1632396c7890e59 0x1e2c38d458d8f12 0x1bfe3c586fe8e37) (w 0x1cba383c78b0e0d 0x1e1c38a472f8f16 0x1c763c3871c8e2b 0x1d22393c7870e4d))))) (q (q (q (q (w 0x1e1c3a847498f0e 0x1d663c387588ea3 0x1d2a38fc7810e3d 0x1e04003474b8f02) (w 0x8a63c08228800f 0x1d4a399c7810e65 0x1dc42d147538ee2 0x1d5e3b887568b47)) (q (w 0x1caa391c7450e45 0x1d14388472b8e8a 0x1cee3a2873a8e23 0x6a3a2c8430035) (w 0xe8400d44118822 0xe761ce801a8743 0x6a3b8c8410035 0xe7c00d43938726))) (q (q (w 0xe8e1d1801a873f 0x6a205c40b0035 0x201400d4417882e 0x1dde418801a8eeb) (w 0x6a3bcc8350035 0x213c00d47819096 0x1e2641e801a8f0f 0x6a3c5c7b90035)) (q (w 0x206c00d478d9072 0x1e463ce801a8f1f 0x106a00dc7d30035 0x1fb420d40198032) (w 0x3e007841a8f3b 0x1e7200ac0150835 0x1fe43a2441b8ff2 0x3660e180d88e8b)))) (q (q (q (w 0xe4a3b8c7f70ee1 0x7141d143938fd6 0x1d760de875c8747 0x16323afc1bd0ebd) (w 0x6f43ac458d837a 0x1d663f38774837b 0x1de23bac7ef0eed 0x1ff43c047778fe2)) (q (w 0x1e063ff87868ef3 0x1e2a3c3c7f50f11 0x1fcc3c647898f66 0x1e363f4878e8f17) (w 0x6a3c7c7970f21 0x19941a1401b8f9a 0x1e461ca8a1c8687 0x27f23cbc2e3122d))) (q (q (w 0x291c359479d8dd2 0x130427686510f73 0xe823e9c667097a 0x12fc25e84a5076e) (w 0x25323f6c6630a46 0x72c402c2a9054e 0x211a40dc2c3057a 0x221c00780150032)) (q (w 0x15742af80149063 0x20e612d86bc906b 0xaf241ec3571189 0xac416a4841854a) (w 0xf24411484383ae 0xf2c380484b903a 0x213e26584cf0942 0x245e2ab85510ead)))))) (q (q (q (q (q (w 0xb524fec5fd1045 0x12941ce4a1d83aa 0x2a2e25e88db149b 0x83a546c47f0c51) (w 0xe3a547c29300de 0xe942614a9186ba 0x2a5615182dc9527 0x2a5e13a827f0181)) (q (w 0x252a54cc03905a1 0xfc224ec49d0936 0x94448d494b88f6 0x253248dc6bf0d7a) (w 0x1b724a6c1e703da 0xa6411c4a9b8d2e 0x7ac2d64a9d853a 0x11bc23b8406953f))) (q (q (w 0x2a8e07481369543 0x240e2ba89030c51 0x1b622a0c5410ae1 0x2302552c5fb0a76) (w 0x176431148c186ae 0x1dec2f74aa78bae 0xab416e45ef8eae 0x2aa629f85708ef7)) (q (w 0x13bc2a04aab89de 0x2ab6070813089df 0x1af2557c63505b9 0x1c38b4ab18d36) (w 0x2aa62798aa88e2f 0x16ba559c4390159 0x15343684ab583d6 0xf5c1fb46d186ae)))) (q (q (q (w 0x14c408f84be956f 0x14b447b4ab98cca 0x2af609084be9577 0xb6a55fc0dd0b45) (w 0x7a416f4ac18c5e 0x3c00a87809587 0x1ba454d4ac5911e 0x2b262f38620958f)) (q (w 0x1b3a565c4770ae9 0x18409a4acd86a2 0x175c2ec8620959f 0x2b4e03a813495a3) (w 0x18824aac0db12a9 0x5740bf4ad58bfa 0x1774356888895af 0x1cf41914ad98bae))) (q (q (w 0x2b7617f870515b7 0x2b7256fc0db097d 0x2b7635986ab0bba 0x1aba570c5dd0d55) (w 0x2b9618c8ae38d1a 0x2b9e13182650d99 0x2ba61cc8395095d 0x2b9a575c6e911f1)) (q (w 0x2b0613182611582 0x26723b1c72d0ec5 0x18cc2d7499d838e 0x98c13082e095db) (w 0x2bc613182da95df 0x1aca570c5d715c1 0x1c5c0804af3847e 0x1a407881368203))))) (q (q (q (q (w 0x269619c89a48e2f 0x1db407080dd0a25 0x2bd63ad87330e02 0x2bde16b864f0d79) (w 0x1b2a57cc6650672 0x1b3a57dc5dd0bb2 0x238c4464afd8d22 0x199457b4aff9112)) (q (w 0x2c06335886a95ef 0x1b2a581c07507dd 0x2c162a485730892 0xe72583c46b07dd) (w 0x1d409b4b09807a 0x2c36012820a9617 0xb7a579c24115e5 0x19945804b0f840a))) (q (q (w 0x2c4609087789603 0x285619c87fd1429 0x1b32584c1bf1611 0x10d429b4b138d22) (w 0x14c43d644358982 0x108c4524b158f2a 0x43449d48a5883e 0x126c2574b178cd6)) (q (w 0x2c6e0f5820a9633 0x1c0258ec2ab05b9 0x2c7e5678aad0e2e 0x2c862a4853f0ead) (w 0x2b1644780191589 0x15c2591c60b0c45 0x1b644474b2589fa 0x6fc1684b278bca)))) (q (q (q (w 0x17845934b298386 0x2cae32782d4964f 0x2cb608f81210035 0x2ca2597c337059d) (w 0xe7a598c7cd066e 0x1a2c3554b33821a 0x2cb60868b2c966b 0x16e42d9827d03f9)) (q (w 0xff448f849483fb 0x2cde08684c0923f 0x82254cca9905a5 0xa041f04b3983d6) (w 0x2cee05481808503 0x86a59ec1eb0c15 0x7c416f421b80ba 0x2d0639a85a3167f))) (q (q (w 0x2d0e22484450b55 0x16d25a2c54b0ae5 0x19b44e1c5b31386 0x2d2623d856c968f) (w 0x314063802b0159 0x2d2e24285868057 0x2da5a6c6eb1259 0x2b2028c46500a2)) (q (w 0x93c019843d02ee 0x1302019c0c3018e 0x4540a740c38cba 0xcd450841778122) (w 0xb62127c6ef114e 0x10f637a82d98cca 0x1672508c5230979 0x1345254b4f8bce)))))))) (q (q (q (q (q (q (q (w 0x2d4632d8b4c9497 0x15c2496c6ed1259 0x1ba44d64b538a0a 0x2d5e23d857296ab) (w 0x2d6632c86f30cfd 0x18a25adc65b1259 0x2141d04b5d8902 0x2d862e5894096bf)) (q (w 0x15c25b1c6691165 0xe945234b658a8e 0x17fc1e385aa96cf 0x524025814e96d3) (w 0x167a1bec37d0097 0x130a5b5c6390c8a 0x151c2b64b6d8946 0x2dc633582d296df))) (q (q (w 0x130a5b9c66f0cf9 0x19543608b758b2e 0x2de61698b778c9e 0x12f24f0c12113c1) (w 0x4343ac4b7b876a 0x14c446c4b7d8242 0xa1c3114b7f867e 0x16fc2c789c29703)) (q (w 0x213c3ad4b838cde 0xf142278454970b 0x19b454d444f8c06 0x258e19a896288ab) (w 0x1b7a5c3c8e31029 0x148c35f4b8984ee 0x150627885409717 0x136e26a84db0961)))) (q (q (q (w 0xe441c5830b0619 0x2e3e33482d6971b 0x15d25c8c58f0cad 0x13f45744b93833e) (w 0xb4c1588b0895d3 0x3ac0984b09859e 0x19ea5cbc19f172b 0xe5c4c64b998b96)) (q (w 0xe5c2664b9b872a 0x2b7c15e4b9d8732 0x66c4bf4adf854a 0x2e862a389d6973f) (w 0x1af25d1c667097d 0xedc25e4ba58cc2 0xf542d94ba7823a 0x1b7a1eac6710c1a))) (q (q (w 0x19a44214ba98abe 0x2eae12b81e09087 0x1afa5d6c3b50fa5 0x26c0a54baf867e) (w 0x2ece19f86bc9763 0xb3a5c6cb8d059d 0x7f25dac1d705c6 0x14c43604bb78b82)) (q (w 0xcf435d4bb98cc6 0x2eee2f986610d2e 0x16725dec71d0399 0x198c53c4bbf876a) (w 0x2f0e2e686829783 0x6440984bc585e2 0x2f260d98148978f 0x226a5e5c19f0261))))) (q (q (q (q (w 0x63c0c04bcd8332 0x2f4617682d2979f 0x149c5e9c5f10d7d 0x2f5e17382d297ab) (w 0x25ba22ac6e508a9 0x196453c45c58b8a 0x10d621a84be94f3 0x1b725e8c65f17a1)) (q (w 0x1a0a187c30f0616 0x2f6e1798bd98dee 0x18da5eec2f316a1 0x16fc4b74bdf854a) (w 0x2f862df867a92df 0x12f25f1c1af0b09 0x19b433d4be58a42 0xbcc5ac4be78dd6))) (q (q (w 0x2fae0d7858297d3 0x2f86337865b17c1 0x2fb61cc839712b1 0x2fbe32481d705a9) (w 0x284432385910cf5 0x1b72262ca79098a 0x19b4140c6d90502 0x2f5e32f8bd694f3)) (q (w 0x28c2268c53b09a1 0xed42cc4a3185ce 0x71c06d87d297e3 0xaf23e9c2bb057a) (w 0x199c49d4bf381b6 0x2aee3318aba9277 0xe0e0a383830295 0x15c216cc2e505b1)))) (q (q (q (w 0xce45da4bf5831e 0x2fe61ec83fa97ef 0x160a52fca5f0d7d 0x6cc2c14bfb8dea) (w 0x2dea5ffc6f517fb 0xa944de4c018a4a 0x51c17281249807 0x17f45434125829a)) (q (w 0x301e19b8bb4980b 0x30260d7833702f9 0x12fa605c11916f5 0x9e41c74c0d894a) (w 0x15c10e42798432 0x9742fc4c0f829a 0x304e252893a9823 0x114a60ac58f0b3d))) (q (q (w 0x198c5bf44538dea 0x116422d86de96ff 0x306632686b8982f 0x198c21684310976) (w 0x30760d985869837 0x25b260fc1cf041d 0x96c2fc496d83d6 0x308e2e386809843)) (q (w 0x1a0a4b8c5cd12e1 0xe5c2644c2585e6 0x7ac4d143998732 0x197c173867c9347) (w 0x234e15288d2984f 0x15ca614c0db1081 0x4445da4c2b8a76 0x4440be4c2d866e)))))) (q (q (q (q (q (w 0x199c25d4c2f834e 0x167c5d585989863 0x304a5d5c63f0ca2 0x11a42c24c33820e) (w 0x198c25d4c358a76 0x1b9c4644c378a46 0x19ac16a4c398a46 0x19a416a4c3b8232)) (q (w 0x30fe12a81e0987b 0xb7a046c08d07ed 0x643bb4c419186 0x310e4338015001e) (w 0x311608281150eed 0x311e081810f0eed 0x31260eb82af05a1 0x16ca47fc29711fd))) (q (q (w 0x13542034c4b8ce2 0xd544894c4d8856 0xf40f04c4f869e 0x1aac21283ea98a3) (w 0xd1a629c5e908ea 0x1e2262ac0e701f6 0x1f1400780150032 0x1214245801498af)) (q (w 0x316e46182dc98b3 0x1ae412d83050471 0x6445ca4c5d8d7a 0x941a38c4c98bf) (w 0xaec35782bd0d5a 0x201640282bc98c3 0x15ca631c31d0d5d 0x23da632c47d0336)))) (q (q (q (w 0x2b0c0e648f78a42 0x1cd439885a30e3a 0x31a612286b298cf 0x31ae141846707c1) (w 0x31a618e8c690575 0x31b616f80470999 0x25f2637c44507a5 0x16544db497d80ea)) (q (w 0x48450e4c719876 0x151c4504a1d8cd6 0x31d629d84ca98e7 0x6640984c778dc6) (w 0x23c647884ca98f3 0x24da63dc65505a9 0x4645da4c7d8ca2 0x75c2e78a5698ff))) (q (q (w 0x17ec29d86de94af 0x320e21b83c09903 0x19f2642c1b3071d 0xb7a643c66d0dd6) (w 0x28120dcc1bb0372 0x30ea0ddc6890a8a 0x1b2a644c9cf0c92 0x309a645c6890a8a)) (q (w 0x13f44654c8d8dda 0x324627e8b48991f 0x312258bc4a5162d 0x312617186690652) (w 0x130a649c5fb0c41 0x325e1da8c958cce 0x19ea64cc19916c9 0x326e32e866d0dda))))) (q (q (q (q (w 0x25d264ec65d138d 0xbcc5ad49758dda 0x25d62e68974993f 0xf4a650c5cd17b5) (w 0x13ec5654ca38e9e 0x329e29586bc994b 0x144a654c4590b11 0x18b44ac4cab8842)) (q (w 0x2502582cb05088a 0x149c52f4cad8b9a 0x1d7e1cd875e94bf 0x1d720dec39b0379) (w 0xe6c2c6475d8736 0x304621f8c108b1b 0x31125ddc6e91775 0x19b46464c458232))) (q (q (w 0x32be33789c2991b 0x306a658c667138d 0x19942294c1b885e 0x2af63358abc88a7) (w 0x3132617c337185d 0xbb46444c4d8bae 0x295e3348a569913 0x2a2a3cbc6e90f2d)) (q (w 0x175c2f74a8b8232 0x9e614b82788bdf 0x16ea227c555089d 0x22922dbc5b70c8a) (w 0x11b422745bb8a0e 0x6e40748abe889f 0x2bdc3268b74914b 0x14c455fc6bd0d7e)))) (q (q (q (w 0x18da57bc11f068a 0x1841054b758eba 0x6e437d41ed83da 0x32ce37389488df7) (w 0x246265ac1eb05bd 0x31c248cc6990a3e 0xbb433f86470c92 0x210e086884298e3)) (q (w 0x162265bc0750265 0x12842664cb9891e 0xb6a65ec3c91977 0x16b265fc2fb05fa) (w 0x263e1328263131e 0x13241f584971525 0x2cce0908b329983 0x13d42574cc3897e))) (q (q (w 0x6e41a386fb080e 0x331e15682de998b 0x26162838985095d 0x3f2664c26b0c15) (w 0x332e0dc86fd0e26 0x53a666c23d039d 0x11f42ba4ccf8366 0x1684608803e99a3)) (q (w 0xb3c52d8339077e 0x464335808f03aa 0x14dc26141d585ca 0x334e2058417073a) (w 0x2d5a66ac19516ad 0x14143d64cd78a8e 0x15644604cd98f2a 0x8e40fa821699b7))))))) (q (q (q (q (q (q (w 0x334c20c808311fe 0x70c32a82b1086a 0xca419b81d705aa 0x19ac63f83350672) (w 0x7560ea82e50232 0x10d60ca819b0f29 0x19c42de85e11419 0x3c00c878e941b)) (q (w 0x160a63fc7a9002a 0x9ac3134ca99952 0x9042f7426184c2 0x232669c6210c4e) (w 0x153c365408d876e 0x15644784cdd8d1e 0x33862a884ca99bf 0xd1c671c75507a5))) (q (q (w 0x4d4098804501e2 0x12ca672c1b9155a 0x1cbc37f80f10756 0x1dec02383d30e9e) (w 0x1334672818705c2 0x6e424c88a10aa2 0x153c2aa89128757 0xa9c4564ce58372)) (q (w 0x339e2f986b8915b 0x33a631e86510985 0x33ae2b984210ae1 0x253240dc1b91035) (w 0x6e437e494d8372 0x1e0dc80068dfb 0x127237fc1b90dfd 0x6e41a3449d8372)))) (q (q (q (w 0x1c060dc8700868f 0x1cd22d1c1b90b45 0x6e439b47358372 0x1cc60dc87308e6f) (w 0x1c1a382c1b90e09 0x6e411447078372 0x213e0dc884e8453 0x244a56ec1b915b9)) (q (w 0x6e458f49138372 0x2bd60dc8af4963f 0x2d02080c1b90201 0x6e45c24b418372) (w 0x313e0dc8c4e970b 0x3182402c1b91009 0x6e462a4c618372 0x6e60dc8c6698ab))) (q (q (w 0x7ca633c4e30ac1 0x1db2676c5a30e52 0x32ae6558cef8e66 0x882678c5a30e69) (w 0x271a679c5d10136 0x11f43d64cf58c8e 0x1bf4386447d90ba 0x1c8267bc07b0e1b)) (q (w 0x189a67cc1cd0b46 0x19bc4414cfb88f6 0x543c54cfd8cda 0x33fe4398019001e) (w 0xfaa680c347080d 0x1e22681c46b078a 0x34161688a450562 0x265a50dca171435))))) (q (q (q (q (w 0x341e27e84b50572 0x2a6c30684e318ad 0x10ec374867116aa 0xce43328aeb11c6) (w 0x342e23d870a9a13 0x343616f86330b59 0xe2447a8d0f83d6 0x34442f38b809a23)) (q (w 0x199457586e90bf6 0x2e0668487c10672 0x1ef45bf89d70f61 0x315c2af87bf1142) (w 0x2e0436f853b09c6 0x238c21d84ed0dd2 0x2e0619c866515d6 0x229a684cb7f0f61))) (q (q (w 0x1ecc3e28b811776 0x34461a588c49703 0x344e0f7835512c1 0x34563298641148d) (w 0x345e07980eb0fad 0x346612e825b0301 0x143a4c3c1c1130d 0x33e268dc72d0ed6)) (q (w 0x347615d82bd004a 0x20b268fc2e502ed 0x1abc3178689057a 0x2a1c13589609a43) (w 0x141c27a8c4f1226 0x1882691c31d062e 0x349630186cb088e 0xf241e58c550eb9)))) (q (q (q (w 0x150c29e875a9a4f 0x10ec21885809a53 0x3941d38d009a57 0x12644f584af01ee) (w 0x53a696c3cb078a 0xf061e080310076 0x34be1db81170979 0xedc25e802d07ed)) (q (w 0x28e60f18a389a63 0x25c06a80ab02f1 0x12c0a781490e8a 0x3e43e287df128a) (w 0x103c11880db01e6 0x177c2f28a7e9a67 0x199c2e08bf094ff 0xf725f8c5e30bbe))) (q (q (w 0x2a541684d35809e 0x1d410988109a6f 0x36c1e181330b6e 0x18d40f182d3099a) (w 0x178416e82e10546 0x170c2cd4d379a6e 0x34ee32a89b69a73 0x46402582d31612)) (q (w 0x2fc442c4b098cd6 0x19ac1a58d371a7b 0x10641b68b0918ae 0xda41b1840f082a) (w 0x195a69bcd11104e 0x179400884a70cd2 0x34fe41385e30832 0xb4c32b80d30e89)))))) (q (q (q (q (q (w 0x19a42f185e51532 0x209c1b183691a7e 0xf4a069cd371a22 0xd7a54cc75b0ea2) (w 0x8dc11a80d30ce2 0x4444f587de81a7 0x6f43ad4d3f81b6 0x8d4362835e9a83)) (q (w 0x14ec4504d43846e 0x219c6a18b271a8b 0x34c324836f1a6e 0x29a608a8a6881a7) (w 0x177c2f286650d75 0x46469f88669a6f 0x350e0f582da9a7f 0x52416980d70e89))) (q (q (w 0x29a43348d3f0096 0xd8c1b78d371116 0x83206bc36906da 0xa946a1436d83d6) (w 0x209a69fc34b14d3 0x53a06bc0d71a22 0x15d2068c14d01a2 0x12042ba4d438336)) (q (w 0xb826a4c1a31a8f 0x65c4d54d4b83d6 0xa7c1098c7f059e 0x23146a588271022) (w 0x21f41b183690696 0x106406b8c5701a6 0x235a1b1c40f082a 0x31fc0cb813500ba)))) (q (q (q (w 0x209c40881e3053e 0xd2c4628d4b05c2 0x106406b8c5706d2 0x34c43e840f082a) (w 0x199c2cc40d386c6 0x35e2f185df076a 0x71c42c85cb0b35 0x178c2ef820913e2)) (q (w 0x71c50c43638cb6 0x177c10783f111af 0x65c09a4a198bc6 0x13f468384ae9a9b) (w 0x12c415c86ae9a0f 0x341c385849b0d16 0x15b423d847708de 0x1be427e86e30a76))) (q (q (w 0x136c3974d0799fe 0x331424180e70eca 0x111c02283e90c62 0x16c42d686cb0bd2) (w 0x17f453686890c4e 0x341c2b286ef111e 0x105420785e10bca 0x222c41f85d50832)) (q (w 0x219c104820d0396 0x196c33081eb104e 0xa1c31c86690cce 0xa8405c881101a6) (w 0x209a662c2350462 0x24ac06d8d33059e 0x19cc2e983b510ce 0x195a683c3a50b4a))))) (q (q (q (q (w 0xf0408c84b904f6 0x19d43e2814f01a2 0x341c44383630b96 0x71c02e859b0b42) (w 0x8dc2f28209041a 0x20442f185df081e 0xd8e3b1848284f7 0xa1c66281eb04f5)) (q (w 0xe141c0837b1022 0xf062b086de84f7 0x10542f081bb111e 0x1ae225cc5650832) (w 0x29fc330833f0a6a 0x17942b284b91116 0x12e62ef8419081e 0x209c33ac0f91081))) (q (q (w 0xc4c19f83390fbe 0x221e6a286de8ec7 0x1abc3448cc5911e 0xc4c43385e109da) (w 0x221a683c88b0716 0x30d436548878bc2 0x223c2fe86890c4e 0x1d8c4458d07110e)) (q (w 0x12e443981b50716 0x14ec2c344b990ce 0x1a2431386cb08d2 0x219c443888f0bfa) (w 0x11bc29f8c4e8ec7 0x189c36585e90bd6 0x17f43448c0514da 0x33fc662883f0baa)))) (q (q (q (w 0xdcc53f888b0ec6 0xa1c43384b906fe 0x106420a840f0bc2 0x8d411882a101a6) (w 0xed42e9437f84f6 0x178c2ef859b0b42 0x71c59c44b98cce 0x1694143837f0972)) (q (w 0x17ac489437f9022 0x221e0f589b28ec7 0x289259cc2e7104e 0x27cc61ac8590792) (w 0xdfc13d88111672 0x223c33686da9673 0x179413d837f1672 0x12d213dc0d30bc2))) (q (q (w 0x222c45780f31a46 0x24dc53f83a510ce 0x11c423f88590b3a 0x177c2ea85fd0c4e) (w 0x166a1bfc83f0bc6 0xdfc44786db0c72 0xb8c1b98c57104e 0xbbc1c082150422)) (q (w 0x177c2f085e5050e 0xa7c63f80d30bc6 0x9ec2078419082a 0xaf407587de86ff) (w 0x28543748d369673 0x35a662c2351116 0x22dc43388590b9e 0x1b7c29d8d079142))))))))) (q (q (q (q (q (q (q (q (w 0x151c6834d238bc2 0x105469186ef19fe 0x34c13d840f0832 0x3ac4d882bc9a47) (w 0x285419f88270fbe 0x179435d89b18626 0x34ce44585df046a 0x1b0467f84ed1a91)) (q (w 0x1984699837b0dea 0xa7c63f85df0bca 0x17f42078419082a 0x348c447827b1116) (w 0x33fc24086269a67 0x31fc1438d4f8dea 0x103c20c8415053e 0x348c447827b0bfa))) (q (q (w 0x1d6c02387009aa3 0x137c23885ad0b56 0x18cc15480a30142 0xaf40ba81710c4e) (w 0x209c3ef80eb033a 0xc4c50a833f09da 0x8d42f286bb0d72 0x222c41f85df0baa)) (q (w 0xa1c6998d510cc2 0x106420a829f18fe 0x9ec44585fd081e 0x2772050cd23111e) (w 0x189c23f88591852 0xc4c1bc8a15104e 0x179414386610d76 0xa7c63f85df046a)))) (q (q (q (w 0xdfc2078419082a 0x223c13d888b0bfa 0x353c05087c51a46 0x105414f8c7f050e) (w 0x223c2fe840f0832 0x286445827b1a46 0x189a051c3c907d5 0x6bc29c417188fe)) (q (w 0x173c06b857f0b0e 0x14ec234848110e6 0x10642078a050c4e 0x223c34486a10bfa) (w 0x105414f8c7f1a46 0xa1c13d840f0832 0x5c442c40a18142 0xa7c63f82870142))) (q (q (w 0x17f42078419082a 0x286691888f04f6 0xffc02c803b0e89 0x27741fe80d1029a) (w 0x11fc42c85cf0136 0x105463f862708d2 0x223c2fe840f0832 0xdfc13d829f050e)) (q (w 0x5c605083851a46 0x209c07981970261 0x173c06b8a5710ce 0x177c313847f10b2) (w 0x5c462b888f0bfa 0xdfc69180a106f6 0xa1c13d829f18fe 0x28620c8415081e))))) (q (q (q (q (w 0xa8206bc6710db5 0xd1c67141718b92 0x148c4b3888a82eb 0x1d450c427b89da) (w 0x83c46b83ec8543 0x178c2ef885900ea 0x13f41b1437f9022 0xd8e41f85d509ea)) (q (w 0x34da238ccdb111d 0x137e4458235142a 0x8c42cd8c510b31 0x18da3a2c5e30bbe) (w 0x19c45aa48d78d8e 0x1b8c37785609433 0x336c44786710db6 0x106420a85e10bca))) (q (q (w 0x286050887d01a6 0x219a069c057144d 0x12742574a278962 0x20fc2ea85490ace) (w 0x30a6292858494af 0x177c2f286630d71 0x338e55784cc98ff 0x348e15382a91299)) (q (w 0x22d203cc70d00f1 0x1c74398470d87a2 0x7ac57682da9a67 0x18e432482d095db) (w 0x353e03a820e9a6f 0x1e126a8c3b507ed 0x71c15d4d538e6e 0x355e30089129aab)))) (q (q (q (w 0xb9c178865b0e89 0x356634486ac8e8b 0x222a3a2c7450d05 0x21f42fe86f31916) (w 0x178437b8873195e 0x1d14376888f0bc6 0x2042657c5bf0e8b 0x1d142e685cb186a)) (q (w 0x21f45ac866d111e 0x69c3ef4b59995e 0x19b4515888e986b 0x287e5ac888b143e) (w 0x21cc37688b9111d 0x2d644458a1f0dee 0x2d6617d8912943f 0x11ec657c5450ad9))) (q (q (w 0x35762a6888e9ab7 0x21626afc4750c51 0x16fc2e5887d116e 0x19e433b8b270a76) (w 0x26e233bc745143e 0x25b443e467981e6 0xbc441388110b7e 0x19dc3a28a1f05ce)) (q (w 0xc4c19f8b388cef 0x287e06f8b408e8b 0x78259cc1c70b41 0xc4c15e4d618072) (w 0x359606f8d009ac7 0xaea24ec49d0961 0x148c5134d67854e 0x3ac33086b909da)))))) (q (q (q (q (q (w 0xcfc3a287df0c6a 0x1bd426f882714fe 0x289e2ef85e50d42 0x13d46b4c3511225) (w 0x21626b5c83f0baa 0x2fc433382a18542 0x1a246b586ae9adb 0x35be30186051ad7)) (q (w 0x83c03a806f06c5 0x175427a89130486 0x222a1b1c421107e 0x1f144398a27113e) (w 0x24ac095820e913f 0x16642cd83a5038e 0x35c62f185df0b82 0xa866b688670542))) (q (q (w 0x136c48983171159 0xa84334882701e6 0x17a4302860310ce 0x18a43138d6d0bd6) (w 0x22b63e2883f0baa 0x1ab430c8187150d 0x21cc513888b0d12 0x3cc60f4d738f8a)) (q (w 0x136c38c80270256 0x175448987051632 0x4ac24e4719907e 0x99c106806900c2) (w 0x188c2f586a90e32 0x20fc2ea86c905f6 0x32dc42c449d8f8a 0x209c25586691ae2)))) (q (q (q (w 0xbf418b875f0c6e 0x1aac26a83630eae 0x127454386050c32 0x20fc2ea85bb1ae6) (w 0x21f445684470d12 0x1f144398a271116 0x1d7c1568636893b 0x943ab8407068e)) (q (w 0x11c099854f098e 0x1d423a820f06fe 0x2fc4333885913e2 0x22b4223849d10ce) (w 0x20fc2ea887d113e 0x21cc513888b0d12 0x30121bfc7c51022 0xdfc24eca05030e))) (q (q (w 0x21cc513888b0d12 0x141c5ac437f8f8a 0x186c35586ad09ea 0x175444e86cb0c06) (w 0x2a1a255c689107e 0x135430d891306a2 0x20fc2ea88cd0d5a 0xb721a8c4ab0d12)) (q (w 0x1aac26a891305fa 0xd440c38a870c36 0x12ac344883f0baa 0x289c445828b0522) (w 0x1aaa1a8c7c510e6 0xd4438cc5e90a0e 0x222c34484ab0aaa 0xa2c3e28873144e))))) (q (q (q (q (w 0x59c3ef43518522 0x130c2768525119a 0x16f4323813301b6 0x16840e3820b03c6) (w 0x2c0c1f883c3074a 0x2fc4333885900ea 0x178443e835110ce 0x289c44585e30bbe)) (q (w 0x1a2424e87c510e6 0x1f144398a271116 0x1b2a1a8c81106fe 0xd4430e8a87030e) (w 0x289c445868906fe 0x22721a8c7c510e6 0x222c34486cb1ade 0x1cc21bfc7c5144e))) (q (q (w 0x17ac1bf82fb163e 0x181444e883f0baa 0x289c44586890d96 0xbec1b1437f8f8a) (w 0x1f1435586ad0c52 0xd8c2f4837e86c7 0x227436586050c06 0x1f14513888b0d12)) (q (w 0xdfe58f875a86c7 0x136c39e80f30645 0x20fc2ea89130e0a 0x17542a9837e893b) (w 0xd8c3e2889f907e 0x1bc24148ad90e6 0x127407684da96b3 0x127641f85d51226)))) (q (q (q (w 0x307e22386030c4d 0xd8c60f87191159 0x21cc513888b0d12 0x18646b643638f8a) (w 0x2b4c69e48ad8f8a 0x222c3448a0510fa 0x219c3e28811144e 0x17f4456887c9a7b)) (q (w 0x9407581ce9adb 0x2d626b7c137041e 0x1c8c3b28d6f00ea 0x1354626872f1a36) (w 0x244a3b2c83f0baa 0x20fc2ea85538aa6 0x21645f884b896b3 0x99c10489f1038e))) (q (q (w 0x1d9446682fb16b2 0x17a46b68a870c4e 0x219c513888b0bd6 0xd441b18d3d183e) (w 0x19dc40887c510e6 0xc6419089128973 0x135430284211a36 0x1aac35686230c52)) (q (w 0xd8c69e8c1f0972 0x222c344883f0baa 0x1f144088873144e 0xbec24e436386a2) (w 0x17a4543855b1ad6 0xa4414584ab0c36 0x12763e28a271116 0x34943558507113d))))))) (q (q (q (q (q (q (w 0x222c34484ab093a 0xa4414587c5144e 0x13546b4449d90e6 0xa2c41f85d5119a) (w 0x1b2c54385e90522 0x222c34483630c36 0x20443e28873144e 0x12ac17d85528957)) (q (w 0xa44145883f0baa 0x2a1c34486cb0bd2 0x289c44583630c36 0x15543e2881110e6) (w 0x222c344861b0d96 0xd8c3e28873144e 0x12e615a82f68957 0x1cf435584f90646))) (q (q (w 0x1a2435682fb0e0a 0x1f1433b8a271116 0x1d41f845538baa 0x10945f888590ab7) (w 0xe1c39a85530eae 0xd2c17d887d0c3a 0x175444e8a050d96 0xa4414580a1107e)) (q (w 0x349414987a9036a 0x1a2435683130d56 0x1f144088a271116 0x244c18c8d1a8aa7) (w 0x160218cc83f0baa 0x10842ad8859091e 0x14ec26a8319084a 0x1aac356827b0aa6)))) (q (q (q (w 0x127443384ab1a4a 0xa2c14887a9036a 0x1a241a883630526 0x1f144088a271116) (w 0x3c4385427b90e6 0x18b434784af0962 0x11dc23786190d96 0x20fc2ea856d08f6)) (q (w 0x17f443e43198f8a 0xc642b586270542 0xcfc33086c109da 0x177c2f2819f0fbe) (w 0xcfc36042a18f8a 0x15c44d384ed0fbe 0x1f7a1a8c5df0bca 0x240c2ba833f09fe))) (q (q (w 0x10c10443638bca 0x1c2c1228a57041e 0xd8c23d84770bde 0x1c5c33083510a92) (w 0x20fc2ea82a11556 0x9ea150c88b0f8a 0x9ec2b987c50332 0x1cc40f4870086a3)) (q (w 0x1b341a782df06c7 0x38407886350c5a 0x17542b484b5095e 0x10ac2ba449d907e) (w 0x15246698427093a 0x186c30f83510a7e 0x20fc150828b0522 0xa8640887c504f6))))) (q (q (q (q (w 0x67c3ef833f1771 0x1b021a8c5df0bca 0x15cc27686191362 0x177c11a85e50ae2) (w 0x1f1444583510cc6 0x9ec15088670a8a 0x222c3308d708543 0x1274555837e893b)) (q (w 0x29b443e883f0baa 0x216423b86230c06 0x12763e2862908f6 0x1b2c34786911225) (w 0x175423b846f0c3a 0x198436044ab907e 0x67c27687df067e 0x179425585730ada))) (q (q (w 0xa2c44587c50bbe 0x12762a6849d0522 0xb0c4f181c90e6d 0x3ac31782a71542) (w 0x209c3ef87451552 0x1b041898a15067e 0x17942b8857309da 0x20fc2ef85d5046a)) (q (w 0x127443383510cc6 0xa842a687c51116 0xc62150c81104f6 0x22b218cc4fd0a9a) (w 0x2814365887d0c36 0xc64433854d0d12 0xe340d587a88633 0xbec4898243151e)))) (q (q (q (w 0x175444e89e30696 0x1a8437c80a1107e 0x13c469285650d8a 0x1f7c35683130a02) (w 0x1f1418c86ab0a0a 0xa842a286770d12 0x21f213dc81104f6 0x31041a581eb01ae)) (q (w 0xa862f085e518b6 0xc6617081eb10f9 0x223c40886ef0541 0x1b7a150c87304f6) (w 0x12ae1a5849d8dde 0x14ec13d888f0bc2 0x1aaa2a9c8730542 0xc6230cc68b09aa))) (q (q (w 0x154c37786d90ce2 0x9ec44785e10bca 0x21cc40882a10a76 0x15cc2788aa08543) (w 0x283443e43198ae2 0x31041e181e303d6 0x8dc3fc8231099e 0x9ec44785538bc6)) (q (w 0x9ee15085471022 0xa8634683170d59 0x1cc230dc52318fd 0x8fc48946778c0a) (w 0x21f42e185b68e2f 0x78c13d85e1140a 0x341c43e47658c5a 0xf0c3b2888f141a)))))) (q (q (q (q (q (w 0x310426784cb03c6 0x178c11b87f90462 0x19a42d0476584f6 0x17f466f489f83ae) (w 0x189c1208620915b 0x240e189897a8483 0x18824bdc5590ec9 0x26c621089a78856)) (q (w 0x1f7a4f1c3cb0e01 0x1d1453f4a278322 0x1bd426f8827054a 0x295e3e288731116) (w 0x20fc2ea8c4f05b9 0x1f122a4c7650a92 0x357253fca570332 0x209a554c765198a))) (q (q (w 0x1f1453f8aa91136 0x10c4da4a7f94ae 0x151c3b24aab808a 0x2aa65548a5696b3) (w 0x210423b831b0a91 0x13b4075853f0aea 0x2bac36087df111e 0x209c15287451772)) (q (w 0x219c33183511552 0x177c2f28a5714fe 0xd4644587650f8a 0x135458c83a5113d) (w 0x1d9413d85e30bbe 0x3b460387de8a93 0x1d163e2827b01b6 0x101c388819700f5)))) (q (q (q (w 0x141c555802307ce 0x1d1449588cb0266 0x20fc2ea84cd0896 0x12643b2827b0402) (w 0x1c463e283510a92 0x22fc1378af30e69 0x141c31086290d1a 0x1d6c2dd85e9130a)) (q (w 0x112c55585a30e02 0x38407884cd026a 0x12643b2883f0baa 0x1f141a888270a92) (w 0x209c3e287110262 0x1c4638387248a93 0xd2c6278903070d 0x1a24050883f0baa))) (q (q (w 0x11c0f9474586a2 0x301454382e10c0a 0x101c395874519c6 0x9ec100883f0baa) (w 0x1d942a7855506a2 0x227e1a58a948e8b 0x1f7a481c38705a6 0xc4c0b58903023e)) (q (w 0x1d142f486ad0d56 0x19ac1a880a10d12 0x1d1613d82e3031e 0x1bbc1c88337144d) (w 0x63c1718745111e 0x1f14439827b0142 0x1bbc5f78b268e8b 0x4c406d897b111e))))) (q (q (q (q (w 0x219c335874505c6 0x14ec13d88270a92 0x9ee3e288730eca 0x17a435584210c41) (w 0x15244ed8c4e8a93 0x1a242aa854f0d92 0xd443b2883f0baa 0x12744474351918a)) (q (w 0x1784462834b06a2 0x9ec43987650a76 0xd4638881f284f7 0x9ea24ec5491225) (w 0x1bd426f427b96b2 0x21f226fca2b1116 0x12f22eac3ef0792 0x14ac5d747118062))) (q (q (w 0x210441347458dea 0xd7c1c6476589be 0x1f7c07c87650626 0x1bd430d88670e8a) (w 0x2842ef8237046a 0x6cc26f88270d8a 0x4744e2423584f6 0x8d4515888a86bf)) (q (w 0x1b5c2c1423590e6 0xb1425385390cae 0x17940828119059a 0x9ec2f18419081e) (w 0x228429c8a7a858b 0xb3620c840f0952 0x2a2c27688bf0d5d 0x1a843fc82cd10ce)))) (q (q (q (w 0xcdc189838f0696 0x6cc05082e50722 0x12c0a48a6b04f6 0xe3c1c88337058a) (w 0x6cc17286ef0d42 0x21cc13d80a1198a 0x21f2162c235111e 0x179468880d7196a)) (q (w 0x35e15286ef0bc2 0x20441778d11071d 0x209c0d986ef01ae 0x21cc13d80a1058a) (w 0x16b206bc235111e 0x8d62fe8a050c56 0x189a162c6390b79 0x151c2a942cd84de))) (q (q (w 0x129e238840f81ae 0x20440ea8c7310cd 0x159413d8827094e 0x103c40844a781ae) (w 0x12042ea440f88e2 0x34d43d48859141a 0x85c02e80950136 0x1fe41188c4103c6)) (q (w 0x2842f18415046e 0x103c13d82ef08e2 0xa9406b82bb038e 0x17841e04231894e) (w 0x35c2b28419082a 0xc7c61a8386846f 0x1ba444582310626 0x28468882ef046e)))))))) (q (q (q (q (q (q (q (w 0x103c253847104f6 0x8c65de87308143 0x16b211bc1f10e19 0x28213dc26704de) (w 0x52a050c0d70a8e 0x91c31440d7822e 0x103e03081328783 0x11420ac0470419)) (q (w 0x111c313441987a6 0xf44266447188a2 0x17a431444a7868e 0x136431b44df8b76) (w 0x1ccc3b685108a73 0x100e20185108aa7 0x10522eacc6f0991 0x10561a384cd00c2))) (q (q (w 0x177e27a868b0d5d 0x4c22f0c6971265 0x178e24c84b10ad2 0x13342f2c0470415) (w 0x1a34356461b80c2 0x1d9c24186208daf 0xeb42eb85d90e92 0x1a403785690e16)) (q (w 0x4cc098844b00ea 0x136c1ca8425099a 0x228424c84b10966 0x1d96143838c8e67) (w 0x10541a38ccd0c35 0x1a5431b44158e46 0x1c8e64986e28d2b 0xf4430d8ccd0831)))) (q (q (q (w 0x1cf43a086fd0e3e 0x82a38fc4150eaa 0x1c840f5836d199a 0x18a23aac5a302ea) (w 0x1acc3468323047e 0x31b44ce861a8f53 0x186c54f81748c37 0x176c3ee8669066e)) (q (w 0xa4410447c58bb2 0xa8c39a82d7038e 0x352c16f8353069a 0x186c1d585a303d6) (w 0x101c28389a50cd2 0x2e7420a84cd0f8a 0x186e24c8ce1056a 0x63c3ad858110e1))) (q (q (w 0x4d438084690842 0x186c03a83cb0ab6 0x3b406d84ed095a 0x13345ce80e101e2) (w 0x83230dc49919c2 0x2b723efc20b199a 0x1fe6314828b15e6 0xc9412481c7171d)) (q (w 0x1cd43fc8291134a 0xb7c1a9834d0546 0xf440f58d4b0b46 0x107c21384290756) (w 0x13341d6871f0f8a 0xad45ce84150e9a 0x2222192c499095e 0x1bbc35885830a56))))) (q (q (q (q (w 0x1f7444687430646 0x1774113822510e2 0x101c2d1818f0bae 0x1d41d383cb026a) (w 0x338430d84af064a 0x3b406d853b0ab2 0x2e7420a84cd0896 0x126415a80f101c2)) (q (w 0x89645087330a8e 0x89e01183e70df5 0x112c01183e70e15 0x136c191c4cd0266) (w 0x12c425984251142 0x203c40183258932 0x2eda38fc2250c37 0x203440b858f0ce2))) (q (q (w 0x1c2c02083d10a9e 0x203c40188070df6 0x101a399c44b0786 0x1ccc1e5834719c2) (w 0x384078880f1006 0x228424c84cd0896 0xeaa399c2250e3e 0x101c1a384a70796)) (q (w 0x200c39984af09aa 0x112c07080f1101e 0x1c7c4508499099a 0x259c40a43ab844a) (w 0x190c3388933102e 0x20342c785c103fa 0x1cce1e1804107a2 0x178440a87a90e31)))) (q (q (q (w 0x168c3a18559102e 0x107c21388070e66 0x200c15a84ad074e 0x126426680e101e2) (w 0x3b43e7880b1142 0x17861d582250e3e 0x13b42838bfb1029 0x6bc1d585e1095e)) (q (w 0x228429d84991016 0x89438f80ed0f9e 0x1d02112c8a10a8e 0x8fc114c3270452) (w 0x178600c878c8757 0xc8e1ca88250645 0x17742ed82a90c6d 0x13340998325044e))) (q (q (w 0xe5426d840f0646 0x126425884b3084a 0x160a191c8a1044a 0x1c7e0d786f50a56) (w 0x12bc20f84270ff1 0x112c67084070a0e 0x105438f882b099a 0x38440c88251042)) (q (w 0xc8c079898101da 0x228429d82250932 0x3c403481328647 0x186a191cc730646) (w 0x894191880101e6 0x316400785e0844b 0x17861558734882b 0xf240f589530df5)))))) (q (q (q (q (q (w 0xf146804227844e 0x1bd41c8461b8752 0xbfc31b47338672 0x1f245c087ca8e83) (w 0x25941c547438f6e 0x142468047a98d7a 0x2c3227bc0f709ee 0x9410747c5803e)) (q (w 0x176c31b4811803e 0x163c50648278bba 0x11142268620907f 0x1d3430d83ac889b) (w 0xe9c2034859868e 0xa26144873090cf 0x21ce17281b30e65 0x21f62eb89671111))) (q (q (w 0xec2445c6911599 0x2fc03c488f8396 0xa940e481b6817f 0x1a4417d86ce836f) (w 0x83413586248d23 0xf141d646258516 0x1dac3b6872d0e96 0x3502367c4250a22)) (q (w 0x16323a5c3c50792 0xeb43858747079e 0x1b3c35386370e96 0x1d5c34a458d884a) (w 0x1cc234ac3c50e96 0x1d6a3b6c2910516 0xa22481c50709ea 0xc5c6b34289851e)))) (q (q (q (w 0x100e2008402851f 0x2fe5ce80bf0419 0x109430d875f0a71 0xa9441384b10966) (w 0xfc2495c3c90932 0x1bea499c961040a 0x254e25884b3084a 0x259626c82ff0ee5)) (q (w 0x1f2453e866111b1 0x223a4bdc0a10f66 0xc0c499488f81f6 0x136428887730842) (w 0xc0e07c876f095a 0x7944b082630419 0xe9c20386930372 0x72418184af07ce))) (q (q (w 0x98e1e282a50932 0x12bc11f83e7041d 0xaec17f8965064e 0x3e4152849904c6) (w 0x1a2c43384ae84c7 0x349c31b82631206 0x1cfc24c82a5104e 0x238c43b4263878a)) (q (w 0x209217fc8791042 0xc040b9430395fe 0xa241558cbf05b6 0x1d540f580790176) (w 0x1bec200842902ea 0x1e65ce8701095a 0xaf20b9c62f0d55 0x186c15486950e82))))) (q (q (q (q (w 0xb3a144c4990e96 0xf2c144430185ca 0xe9c1e5861a8513 0x39c24c84cd07cf) (w 0x179226cc5510803 0x1ec2288c4cd008a 0x109c31445e58e3e 0x11c426c870b083e)) (q (w 0x30fa30dc55101f6 0x1d062d0873f806a 0x219e37486f510f1 0x24ce0e4831b0585) (w 0x13322f2c5e50f7d 0x16c43af46cf8d9e 0x101c0f2863708a2 0x6dc0dc87611256))) (q (q (w 0x1c2d18953068e 0x223c18a8165019e 0xaf426d8c6d104e 0x12c42598425054a) (w 0x1e1d881c90932 0x151438582890999 0x109400386cf0a86 0x223c25884b309b6)) (q (w 0x1e24c82a5104e 0xb7c144c1eb02e9 0x12642ab84d9099a 0x209c367c0e7054a) (w 0x1d865ce8499054a 0x133416f82630511 0x1c0462a82a50932 0x1b1c5ba426381ce)))) (q (q (q (w 0xa2616f82dd03d6 0x12bc201855904c5 0x31543b780f90ec2 0x31b444788a1000e) (w 0x151c5ce8499054a 0x1941f640079142 0x163426642638796 0x12cc26d82bd09fa)) (q (w 0x209c4478a030962 0x240a201c499054a 0x39c38088270aae 0x12641528c6d0806) (w 0x12ba2c6c88f173a 0x2e74201858d0d9e 0x209c44780071142 0x1e24c82a518da))) (q (q (w 0x13320a9c153019d 0x112c26644038796 0x1634201870a8b1b 0xf4420c40018002) (w 0x14441318ccd099a 0x1d3c07280f709ee 0x1d5c39785530e42 0x340207bc4ad0932)) (q (w 0x98e2a885570002 0x54e13182ad02a5 0xc1d4822707a5 0x154c39781530e9e) (w 0x155c26683030002 0x109427684db0ab2 0xe24c84b10966 0x54e338860f1965))))))) (q (q (q (q (q (q (w 0x5d2001cb9d0005 0x10521d4c02707ce 0xf9c40e8587090a 0x14ac28b87d101ca) (w 0x2844128bff0a4e 0x13de19f87d0882b 0x13b407b86bd0a12 0x198434b8415095e)) (q (w 0x1edc412882d124a 0x219c5ce84991042 0x21e40d982d8882b 0xb6643387cb0ffe) (w 0x3343bd834d0d29 0x155c2ac82630e16 0x144601384cd0aa2 0xb940d9824f0715))) (q (q (w 0xb94594858d8142 0x199443387430672 0x1924563469585b2 0xce417288a705a6) (w 0x19943df87f31776 0x105416c86950142 0x155c2a88499099a 0x14ec00180db0ab2)) (q (w 0x1d5405780bc882b 0x1743d68a730196 0x12c0a7848f0ef2 0x10a442e8d1f0b0e) (w 0x9c288841f074e 0x13342ab80db0a76 0x1bbc0d988890932 0x2be41582e5147a)))) (q (q (q (w 0x14244d28b310b19 0xb9405784af01ee 0x21dc51e86690dde 0x1054444882b0f92) (w 0x2e7424c85570aa2 0x1f7a057c00301b6 0x3de0f480bd808a 0x1bfc0f480bd0999)) (q (w 0x17cc0f040bd8e36 0x10560f583d2874f 0x2ba288c5e71671 0x1a5611288a1000e) (w 0x229a16cc2d91059 0x28411c46c78142 0x1b3e05087968473 0x2542199c0a10665))) (q (q (w 0x2844ca47558142 0x1e5e0508a168ec3 0xc323cec0a10f39 0x28453e430d8142) (w 0xcc60508330911f 0x3a453c0a113f1 0x2844ff400f8142 0x246e050891a9257)) (q (w 0x524a8c0a11539 0x28400c40158142 0x20d605088348033 0x2e32127c0a1049d) (w 0x28462e49538142 0x23fe05088fe92cb 0x286a4c2c0a118b1 0x2844c349958142))))) (q (q (q (q (w 0xaac38e876c8143 0x1d3c63680f70832 0x126405e83a907ce 0xaac31b40bd804e) (w 0x804350869481ef 0x18a4132860a8753 0x1f1407e46958c42 0x151c1d44987998e)) (q (w 0x2b8444443a99142 0x73e12281ce933b 0x1884305828b0c51 0x27fe148862693f3) (w 0x16341c782770ec1 0x280e37782e50366 0x7941a689ff0e69 0x331c3bd83e51992))) (q (q (w 0x245c131870b0f06 0x155c2ac8027173a 0x126426688a10aa2 0xa8c334895e93ff) (w 0x209441386b105ca 0x1ac62eb85dd0f86 0x2e743fc80e50179 0x107c26685510aae)) (q (w 0x2bc35889ff084e 0x36c25688a118e6 0x12641008323000e 0x1cd41488622817b) (w 0x1dec31b834d0d46 0x1a3407b40cd819a 0x3de148881081cb 0x1cd407b80cd01f9)))) (q (q (q (w 0x261c66481e501ca 0x245c38a81bd0f06 0x2bc28585071206 0x2e7400385590aae) (w 0x2f42578c730646 0x33610088a10932 0x19a428588b30fb9 0x209c44480f78546)) (q (w 0x12bc06687c3104a 0x1c1918499017a 0x1aca05ec3a90402 0x6cc3ec40cd82ce) (w 0x280c36f40fd834e 0x3f4256c24f0753 0x1e405f46a38dde 0x107c21481870316))) (q (q (w 0x98c1708a67099a 0x1f1466588a10932 0x8040038323173a 0x12bc0f58cc70e1a) (w 0x1c343e28ccb0a16 0x1c24c81eb198e 0x2f41008323173a 0x209c07b86b080f3)) (q (w 0x126403c87c3104a 0x36c10080070646 0x1c4508c73015e 0x1dea03cc2010646) (w 0x2be15680cf0312 0x41f382271531 0x65ce88a10932 0x22343ee81110d45)))))) (q (q (q (q (q (w 0x1334057800110e2 0xb943348b310aae 0x136c2598c8f0a76 0x12c428389eb1142) (w 0x2faa000c0790932 0x1efc3e587b10dde 0x228429d83230002 0x13b44f58c8f0402)) (q (w 0x603c84990962 0x20b2057c00f0f19 0x20843db892511ce 0x323c25884ed0002) (w 0x14ec19180070932 0x603c82011142 0x228400085470005 0x22842ac8079000e))) (q (q (w 0xe3828ada8003 0x1de2003c34d1225 0x261400780798032 0x1e1a05ec48b090a) (w 0x2fe0078019002a 0x3de00082250f69 0x20b43e580f30961 0x93c37783a88313)) (q (w 0x31b20c5c7e71016 0x89e62a8225854a 0x202c0d989d50315 0x1b1a127c0010932) (w 0xe3c1c88263866a 0x1d84363838a8647 0xc8e19182970536 0xe542ba8ca51a15)))) (q (q (q (w 0xb5468a86b28753 0x2ed40eb86690626 0x2692214c2e307cf 0x136e3e48bb501da) (w 0xa351cc070fb1 0xe9421446b18d1a 0x36c07b8499095e 0x232c07b80db09b6)) (q (w 0x1a3421387628853 0x1e5c35786b304be 0x34441c644db8626 0x154430d84db050e) (w 0x1ec40d784af0aae 0x1efc3db86ef01f2 0x151c5ce87b30f92 0x1c3621484990312))) (q (q (w 0x1fe600c8015015d 0x8541088b4f0c45 0x177c26d4211850e 0xa6c36342158626) (w 0x8422efc38b0722 0x84636f838d0bf6 0x11c38c855110b1 0x8441a582e1117e)) (q (w 0xe9422582150bbe 0x1bbc0d784af099a 0x206441588210fd2 0x260407880e101e6) (w 0x3dc29d85470e1a 0x232c24c84290312 0xb942a3824e81c3 0x17c1f741898a76))))) (q (q (q (q (w 0x1d7c0f785b080bf 0x1bec35283e50c6e 0xa1c26f86270c46 0x168c36f838d0bf6) (w 0xc5c39a8d110626 0x89463485a31a3a 0x151c40586ef054a 0x3e407387cf034e)) (q (w 0x12bc01381891002 0x126440b88150962 0x3845ce853b0002 0x70c0df8c3c8313) (w 0x193c2f387228423 0xb542d083670c92 0x75c3348bb514b6 0xea40c7856b0646))) (q (q (w 0x14f425783a5004e 0x84429d84990a86 0x12b210ac2ef01b6 0x1ee2127c6ef0366) (w 0xc4c25783a9874a 0x75c3348bb514b6 0x93c24c821510ee 0x14ec17780db0422)) (q (w 0x249407c80fc8423 0x136c69687d081fb 0x1abc26e8557119e 0x177c40e83131332) (w 0x1fa441086ef13ba 0x8561778b9d1056 0x1acc1898d11070d 0x100430d8791050e)))) (q (q (w 0x155c07d8499095e 0x1004257424f8aa2 0x154412789dd10ba 0x8541778b9d0932) (w 0x36c108854701fa 0x20b2108c0e10312 0x277442f83e709b2 0xe942a388790366)) (q (w 0x36c1088895095e 0x6241778b9d0932 0x1d0a070c8cb01c2 0x62635085e501f2) (w 0x3cc410871f1301 0x12c406d818917ee 0x38429d84990a8e 0x18981ee)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,696361),(1,32038784983802034472189980),(3,262470492037476332793527386156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,515044718053547161499015979150),(25,66800826099900788803485832),(37,828750302635262087),(40,122607224676495),(41,13825794191),(47,360328107061813255),(60,76170370343991457789018236),(70,7859249834636969386117),(80,1040433780048076967),(81,56630218137668),(87,65894058146388948185825332),(94,9298172442926567202940),(95,1035947774888738918),(97,1121513419298078868),(102,4612172457766893625365),(104,828750302635253896),(105,828754151395762311),(107,7859141721854412128389),(108,12081062043),(112,9297726524983155064917),(114,68726054076475),(123,11275534421),(126,6641553030194527903765),(128,207993875794555023565875363844),(146,524934939445859105937755799684),(169,9408979015306290380975),(184,70428452293635046798360720),(185,68726725247027),(186,252563344724350999821138575364),(187,7416419879479216906373),(196,5608377710241244741717),(197,42373645516192848668827138298615693352),(219,21103644531929143125007023640412209156),(220,2150098843603532001143963907145732),(221,69827377815649),(222,26643054691),(230,1315075283132653572),(231,1315111018065862660),(234,1008923426667438233),(240,810742502202318980),(246,463893304023654407),(249,10847144907794660253702),(254,74357498236005667501834374),(255,126455515504774),(269,8560081976655523119113),(274,5503361031),(275,15089819503347146072085),(276,37480611392548597035008028),(280,32038674249289998237212676),(282,69825901346854),(283,843783),(284,102266259734690),(288,7382630445),(304,5369094183),(305,1148522921024987298),(308,3355828239),(310,990909029768831124),(316,77379812573345018459488416),(317,56631426015279),(320,77380661420849021262217422),(324,15053115173531975827497),(327,68723436593188),(336,68726724976693),(345,126457663250566),(354,9039976579837755703462),(358,43984693362735),(359,846777897163456660),(364,76776124264632270153220120),(383,8265132206217455468596),(384,846776246755074196),(385,990861195576434740),(388,66498963579883003948712076),(390,105015844151461),(391,9445881518899099820187),(396,123315045764145496331927584),(401,77380661123575707633729696),(402,477428294174842900),(408,1139514621721690274),(409,1139514621251829917),(417,9445872477612233072813),(419,1842008532686258180),(424,262474118076930293647676858374),(431,120960574529669),(433,2150098843603384418182525842767876),(438,56628070391816),(446,9482477735381621178503),(447,2150158272886700134584117446836249),(449,1157509226941284488),(457,80273342496835),(460,770115),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(467,9335119953376042066052),(468,73752813663472760914485308),(469,37480611392548597236351004),(470,1459208065542299652),(471,1459212463857246212),(472,3557064724),(480,43984559145005),(489,12027736546106405347334),(490,9408884439714182586569),(494,113263121064070),(495,126457260597382),(496,131407076245678),(513,5503524871),(515,15053020595190753755202),(517,923326993851793540),(519,22541666254855),(520,932334193106534532),(522,98530332314965985013850118),(523,986377388634980484),(524,98531217785703672605704233),(525,119860593524899),(538,85771571437601),(542,76472859954220312709824660),(550,7248404551),(551,8523472969),(553,1139548159779504309),(554,1148557009912316094),(568,6375989296),(574,9298059812248247607377),(584,554659404659050867546205044872),(590,20771662160489804515682405358904918060),(595,15089900568140438454276),(597,1148548761964494911),(604,1116994423688986677),(606,120960574849172),(610,633901773859782876769910694036),(616,14965948486),(631,53332421550112),(635,1139514621653581852),(648,1099002567046570021),(668,441403896880578610),(672,68725987041312),(676,68727664918605),(681,2515281263158786803703400460992540),(685,360328106927792153),(710,633902377436996742774158205076),(718,129757942939812),(721,1823994134176776196),(731,1071984270166769830),(733,68725181653069),(738,1153058410180960457),(746,98531217857766764873056262),(751,77380661141591755410653344),(752,1819512526996881452),(753,436901396361715732),(759,37480722203628425615786028),(762,9003056067342383816868),(764,138554371571884),(773,13503584176538181550126),(778,139654017433774),(779,139654017376430),(780,68726725271643),(786,486432743375577096),(826,46733271146525),(827,14610393324560650289196),(828,4612100396326377136153),(833,140754200363192),(834,101715094208552),(840,69825297096763),(842,13503584174888914124878),(849,8264956589473098629148),(856,309522188201282710365987504156),(863,1153060608667254972),(865,794694),(867,140200551743650),(871,9408978987815210918053),(872,8523726945),(875,68726724984891),(879,1153061708313116862),(880,99517816037510),(894,1751936540138848260),(895,1769950938648330244),(896,1787965337157812228),(897,414377898519330836),(898,1751958533056086060),(899,1769972931565568044),(900,855785096082620477),(901,262470492037476336092465086468),(904,990909025943101573),(906,3252501),(907,2150158270771006118243477641109550),(909,3219749),(910,3252517),(911,139103322226845),(915,3252519),(917,3350823),(918,14352044320389790793794),(919,14499618272979467206722),(920,1783483730447679532),(921,9335065912380409381024),(922,1819512527466643500),(923,1842030525603495980),(925,3350833),(927,98967322140813),(928,73753182877616450571665549),(929,684616420914790424),(930,139104060448925),(932,3252549),(933,32040187080480020425662530),(936,3252551),(937,3318087),(938,9298258019017209512132),(939,14942340130748496445506),(940,756685010740740136),(941,14610298737421724516418),(942,27381252195),(944,103915996954786),(945,2535571103424878000936832075251758),(946,1153025970829262897),(950,1783483730447704105),(952,80273342496875),(953,15053110685878018850874),(954,900800198816596040),(955,954843394345042004),(956,1134987379439861884),(957,507923),(960,1143994578694602878),(963,1035908187637710950),(964,684627416702812184),(965,1008886589873487968),(966,810728206269186100),(967,657604719426961424),(971,103915527094429),(974,9408978989464813846688),(980,5192923329947298441612302899732574),(994,22542538678277),(1001,7859195749650737307698),(1007,10773132748769539981316),(1014,76472860084835697019748486),(1020,981897982156111924),(1026,2150098844208105591415719610859524),(1032,26391030702085),(1037,2150098844208105591415721020260358),(1043,7181320242),(1048,1117012568181407864),(1050,1148541615004549255),(1052,77380587633871627382128813),(1054,1040437),(1055,77077544288009656045191330),(1056,4026966036),(1057,959367887847760019),(1059,1116972980930379896),(1061,1035937877538168884),(1063,1787980734012080132),(1075,141304223744096),(1081,1139534412931006617),(1086,138546988802140),(1091,6912647209),(1093,8523595835),(1095,139100905914530),(1099,56631157735497),(1100,56631359062095),(1101,46732801212441),(1102,69827377741886),(1103,1564851),(1104,770133),(1105,6383316631413488566420),(1106,14942159953224739758086),(1107,77378263046846124922241169),(1108,69825297276990),(1109,1148541614803255456),(1110,1040487),(1111,46733271146521),(1112,9002857884217955786900),(1113,1098977826827378841),(1114,6912786470),(1115,6912983113),(1116,8523849825),(1117,1153061708313116883),(1118,40134322102289),(1119,1007678),(1120,1040478),(1121,770099),(1122,507957),(1123,71334740735372763992096820),(1124,9445881522748330311893),(1125,6174711828),(1126,69827377725500),(1127,696390),(1128,1040469),(1129,32988905840665),(1130,141303955292256),(1131,4685914399718014181426),(1132,1148557009576755388),(1133,990909030104211609),(1134,141303955308668),(1135,9408979022453115945148),(1136,66497598484775708381577240),(1137,140204712886453),(1138,1153058410315186389),(1139,1148541614937571488),(1140,141295700902008),(1141,1153058407294894249),(1142,9003074081740625051817),(1143,101712878960664),(1144,8523726942),(1145,1153060609606779061),(1146,101716972601368),(1147,9003024534998502449353),(1148,9445881522748867313852),(1149,689132662241525788),(1150,9113790554088039424148),(1151,102266461036706),(1152,954868135906754644),(1153,119688268305299409180672066),(1154,6198795141428650868776),(1155,7379386762146062336052),(1156,136905640345652),(1157,139104663568468),(1158,101715093651496),(1159,139104663273524),(1160,9371635122109512581172),(1161,262470492037476332793191841836),(1162,9002970478057333629075),(1163,1824016129577287746),(1164,1153060607526084765),(1165,633901773675207329297907171490),(1166,1139527817807241364),(1167,70125962606845551457730696),(1168,99516339658888),(1169,9408979025203170181304),(1170,810736453881167924),(1171,954851641957023828),(1172,1044936279962443912),(1173,77380661141591754940874897),(1174,140204444647608),(1175,1153045210403151953),(1176,1148557008301629628),(1177,238715522013962260),(1178,1044934630963486856),(1179,1044959372659728548),(1180,9445872477611897364633),(1181,117112082866324),(1182,7416419867933875028113),(1183,9003056067342652514500),(1184,136905708339384),(1185,1157562007659987028),(1186,7416419867934143488133),(1187,1139538264241578148),(1188,9445881522749001547998),(1189,53331213451272),(1190,2150190453584585897409895756611588),(1191,262470492258846274375257702404),(1192,102266460979345),(1193,77378189259869829949776020),(1194,9002970490152766119957),(1195,4026966052),(1196,69825498595398),(1197,69825498578969),(1198,9335151507164628623556),(1200,4161183782),(1201,1098979476296319149),(1202,633901773896676362166604251298),(1203,69827377856604),(1204,73753035303663852841246770),(1205,53332018634781),(1206,69825901010985),(1207,140754200461543),(1208,140754200477865),(1209,53332488560672),(1210,1148554810687422633),(1211,1148555905367113890),(1212,8523620422),(1213,9408830365177606012952),(1214,53331213230105),(1215,53332622442513),(1216,810733700538114069),(1217,69825498677280),(1218,1013429776953188487),(1220,53331213467656),(1221,436889300727308313),(1222,53331213467716),(1223,56628137549862),(1224,563009333223923732),(1225,328801260268757017),(1226,77379554318928536617107613),(1227,68725651431484),(1228,563000536661000252),(1229,9002839869819446468756),(1230,16912310364),(1231,756683907134595081),(1232,1044959372659425413),(1233,8523669545),(1234,103915996545052),(1235,60479381307469),(1236,1630305),(1237,9999482905),(1238,9445881522749001547966),(1239,1564710),(1240,7382736973),(1241,434214),(1242,573478),(1243,959382182505652377),(1244,563000534983155732),(1245,1144024264971395153),(1246,562979093835128852),(1247,562979093835128857),(1248,68723033743385),(1249,1108016365787996386),(1250,120960574455941),(1251,1098999269653364937),(1252,9003002017000365522965),(1253,604181237950603217833564741682),(1254,1144006670839177256),(1255,1121531562716471480),(1256,1153058409375146137),(1257,628929156448322688293152292880),(1258,81919790981202),(1259,53332622934045),(1260,9187586561773334241433),(1261,68727664451629),(1262,7416419872882147139732),(1263,1121531562716209305),(1264,959367887847833733),(1265,14647043596335274147844),(1266,1099005867595505828),(1267,120960574455877),(1268,8560226109437798293637),(1270,68725181423645),(1271,1121531562716471449),(1272,328789163828887577),(1273,140754200109240),(1274,8523669577),(1275,7382818886),(1276,110621361560689984511000617),(1277,9445872513346830794933),(1278,1035926878865449012),(1280,68725987065885),(1281,631421661655156530906915872916),(1282,69827176489054),(1283,1153058410315030712),(1284,136904701427878),(1285,66497856833787026402869393),(1286,631419243840446821342454792354),(1287,77380070854788595892617360),(1288,1139534415078654100),(1289,900799093062967305),(1290,103915996954748),(1292,1148557009174192318),(1294,7859141737249454235781),(1295,144296838723706290206013813650359027146756),(1296,134702254981172),(1297,60480052314153),(1298,69825901150249),(1300,73751264213560904599675013),(1301,1040509),(1302,9445746396615486808224),(1303,9445872500153832251552),(1304,140754468937909),(1305,1144051210187161672),(1306,69827377872990),(1307,9003060563795521085588),(1308,9076870067985173766183),(1309,1153045214430232657),(1311,16711999672),(1312,40136737955848),(1313,9076843046387409543207),(1314,846777897163235461),(1315,1099002567047020653),(1316,1035944471051493460),(1317,9076843046387410083975),(1318,7859263343234412232836),(1319,69827377815646),(1320,5030646720144626139966433471561894),(1321,77380661366797577248817318),(1322,1022420481855627428),(1324,77380661335254237378371750),(1325,1022418282630906004),(1326,77380661420849018577494191),(1327,9445872500153832145056),(1328,360328106927792145),(1329,1153022670414536765),(1330,1143993478645424169),(1331,6912884809),(1332,56629010014249),(1333,1237125),(1334,69826236964912),(1335,66497856797758229383905413),(1336,684626311486185496),(1338,954842291477291049),(1339,900799095143538729),(1340,77380661420850670529659086),(1344,9002970490149545255045),(1345,9113650940298956841093),(1346,77380587633871627113693381),(1347,69827377872958),(1348,1153061708849987707),(1349,66498779207020608142491780),(1350,59378527240209),(1351,22542404493329),(1352,9445881484811152253088),(1353,9003002017000365129797),(1355,7047444454062500708488),(1356,2150187984958800258232302042628102),(1357,9445881522749001416894),(1360,15053020599039849799746),(1361,144131132672245765),(1362,9445881521099733065823),(1363,876592),(1365,73735),(1366,46731391868947),(1367,679998),(1368,9445872510600199241915),(1369,887303695062114436),(1370,56631426072617),(1371,7674777890300112208007),(1372,1139527817807437981),(1373,1139527817807634633),(1374,990909030104211589),(1375,633901773675207343042540773524),(1376,8523227183),(1377,3355779079),(1378,1144034165945630846),(1379,1148557009710989502),(1380,15905701968),(1381,53332488593440),(1383,22542136057863),(1384,876624),(1385,40134926139417),(1386,69826236964944),(1387,544759510679549847462585974924),(1388,16912310332),(1390,37782916774036839080493084),(1391,9003002017000364408885),(1392,8389484636),(1393,68725651243067),(1394,68725651234845),(1395,69827176046639),(1396,68725986992195),(1397,1148557009576886460),(1398,56629546958889),(1399,401455),(1400,27491079413798),(1402,168797668150216573936684183442075429158916),(1403,9445872510599729422493),(1404,9445872497403442266260),(1405,8523702366),(1406,69825297104955),(1408,134702322122836),(1409,360328107062009881),(1410,572010484426465312),(1411,436892599463755784),(1412,7859159753297432412313),(1413,328785314934104084),(1415,27490542460937),(1416,76170185763930494244798588),(1417,69826370846779),(1418,8154420226473410658320),(1419,117111478722707),(1421,56627600588808),(1422,507963),(1423,14647097636780345917465),(1424,122408425186410819356295234),(1425,110621361560689984376537134),(1426,563003286044188704),(1428,1098981675520925859),(1429,9261364504478491115668),(1430,959366236432547868),(1431,828761848245624980),(1433,7859209291242790887558),(1434,68726725247067),(1435,9002970490152766840979),(1436,1099008066618687525),(1437,66498484090639526938181777),(1438,110621361574187586971574311),(1439,6912622599),(1440,2150190453584585924434242635448324),(1441,56631426162767),(1442,53331683303456),(1443,9408961004756541432034),(1444,53332622934089),(1445,9445746397715132653728),(1446,1148554810553540792),(1448,140204444491960),(1449,563003286043754525),(1450,1148557009711120574),(1451,53332622778400),(1453,17114800312),(1454,59380137852945),(1455,63778253305456582278062212),(1456,136905708085432),(1457,99517748977817),(1458,6510313504),(1459,1099002564899086405),(1460,56631426146377),(1461,135805256892580),(1462,9003002020299101733012),(1463,6510313552),(1464,7859159753297432559764),(1465,9445854496202495418552),(1466,1837535725022232626),(1467,626471412470925673997553410196),(1468,5132053810961823121390707389276308),(1469,120960574890132),(1470,7859128219301800099880),(1471,140204712829085),(1472,1148557005348339736),(1473,16712057063),(1474,262471701406026817889215463428),(1475,9408830369026970452008),(1476,9445881505702812721327),(1477,9445872506202488479932),(1480,9224480056519031406770),(1481,436899746758762521),(1482,29139205857305),(1483,53329870954521),(1484,1153058410315284681),(1485,6510157891),(1486,67),(1487,6510329873),(1488,6510313501),(1489,120960574963860),(1490,1153060609606779068),(1491,990909029500035205),(1492,9445881514501254799550),(1493,8560239617486827618436),(1494,7859218289095257071676),(1496,7416419872881677353108),(1497,9445872513900345000093),(1498,103366241099924),(1501,17114833069),(1503,1062977069704093860),(1504,1139534415078768788),(1505,140754199969961),(1506,17181909161),(1507,1946361876),(1508,1013411081497002132),(1509,53328260309012),(1510,53332018634777),(1511,8117414155483744403489),(1512,9187325324955051303060),(1513,1153060607593390268),(1514,1153060607928934588),(1515,1121499673456427156),(1516,136904768757944),(1517,136904768757913),(1518,140204444491929),(1519,67076786634805),(1520,17181909223),(1521,9445746397716005126301),(1522,1013427027905642644),(1523,1148554810553598177),(1524,139104933036185),(1526,8523620419),(1529,81917643235378),(1530,88517196365916),(1532,8560329692229227577479),(1534,1153045214564941977),(1535,1139534415682830489),(1536,1013427027636887700),(1537,68723033743380),(1538,69827377815614),(1540,8302025724603659403412),(1541,990909029500231833),(1542,1098999269652856979),(1543,574459795051856895719146324103),(1544,16913375373),(1545,117111478452371),(1546,1099005867930976420),(1547,1153061706366836926),(1548,9445872510601273245907),(1549,1153060607123661005),(1550,1153045214564843673),(1552,138554371571901),(1553,9187586568371612090537),(1554,140754200363161),(1555,1153058410315186357),(1556,77379554490085665703985309),(1557,122602056712224),(1558,99517144998041),(1559,990891434361176217),(1560,120960574963908),(1561,117111478493331),(1563,1139534415078768836),(1564,1148557009039925461),(1565,7859141737249454194841),(1568,770086),(1569,981901280825409620),(1570,815235655193903188),(1571,7822126636516986896468),(1572,12550840489),(1573,9408911461862038323398),(1574,15053034108739421585474),(1575,314468809833471633322033012780),(1576,887308094182588581),(1577,563017028798586950),(1579,981897982155882520),(1581,770110),(1583,3557007385),(1584,170161456337575601869779096912309474443270),(1585,563017029805056045),(1586,53332622778385),(1587,123160269398222),(1588,563000534513369133),(1589,16040902799),(1590,5503336455),(1592,77380440032891391016607897),(1593,794709),(1594,1826898),(1595,9408965512754617630802),(1596,6509764628),(1597,9002961468658854166676),(1598,1044952225699930276),(1600,1153061705090981983),(1601,1067469673342738564),(1602,9445746380121402900633),(1603,9408961008055076266168),(1604,9187523500931043066009),(1605,69827377872993),(1606,140204444549301),(1607,68725986992148),(1608,563003286044188745),(1609,16039903312),(1610,990909030104334484),(1611,990909030104375444),(1612,6510313497),(1613,140204444549333),(1614,1121517267790217417),(1615,17114800281),(1616,136904298537113),(1617,14462706763836066160646),(1618,53332018831392),(1619,77380587633871626576560285),(1620,1153045214430617760),(1621,20605184100368234344513846969725632540),(1622,136905707946153),(1623,69825498677328),(1624,120960574963913),(1625,9408979023553500029150),(1626,6912622633),(1627,40134926082068),(1628,9445746396615218036881),(1629,573459),(1630,6912811027),(1631,4094124070),(1632,604181237950323938582917095494),(1633,604181237950603219490953248902),(1635,311315),(1639,1013411081496985736),(1640,436899746289025041),(1641,37480759097117672680816706),(1642,53332622778397),(1643,6510157856),(1644,9297861653862831333392),(1645,127),(1646,8523726939),(1648,745554),(1649,573502),(1650,314468810017930061361778638892),(1651,9445872513900345000109),(1652,1022438075987951764),(1653,53332622811168),(1654,252559716987521837668862312452),(1655,12876304794493026664514),(1656,262463237744553761983627837444),(1657,75263048690887397167366297),(1658,1112523263144796361),(1659,178283314408939000453610389508),(1660,19948899517284195091136516),(1661,60479649685552),(1662,136905774579814),(1663,1008926177124515936),(1664,262470492037476332790507159556),(1665,53331616145476),(1666,4949373464363045048728027246149656),(1668,9408979005405785194520),(1670,7382818854),(1671,7382818857),(1672,1564725),(1673,69825901010991),(1675,954848886466486293),(1676,8744747577974843482260),(1677,2150173130585465956269840052797468),(1678,163426221028544491710826299398),(1679,905323041642455173),(1680,9371756706103030153236),(1681,2150190453584401461496005454520324),(1682,69827176529999),(1684,14610298741271156064322),(1685,1067476821644779680),(1687,990909029500002437),(1688,8117526773515532419205),(1689,1319612968828518444),(1691,1112492474403037348),(1692,9003074084491081621668),(1693,959374484917608601),(1695,105010273099817),(1696,32040297801484556246286402),(1697,53332488618001),(1698,1826901),(1699,53332488224785),(1700,53332488167441),(1702,1677860872),(1703,328789163828871193),(1704,959381083329708168),(1705,1652879341253935148),(1706,90713736257586),(1707,2251609940426824538008949281472556),(1708,69827377856572),(1709,69825498677321),(1711,59378795880496),(1712,810742502202318997),(1713,103907406004244),(1714,17614096554156082120614521895129235460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c36782af11fd 0x199419c8b29059e 0x85619688fe8423 0x93e00780190eb1) (w 0xf9636388ff071d 0x1ba42ef833d065a 0xbbc3f4892507cf 0x10a60d983e68803)) (q (w 0xcfc256c52b11b1 0x200407c87cf095f 0x1b7c25880db1406 0x202c3308bbb0d8e) (w 0x1ba400084990fce 0x23fc363838889b3 0xce46248b291776 0x136e17786e90cca))) (q (q (w 0x1fcc00d8661095d 0xf9c00b800d0026 0x100417780fd01f2 0x151c26c84db0962) (w 0x624070853b0932 0x5f418588fe81fb 0xcfc29589390716 0x36c16c80f90fca)) (q (w 0x219c17787ff0252 0x23fa185c8790366 0x12c2200c7331892 0x3f440b85470616) (w 0x38400084990312 0x3f631c88fc81c3 0xaea0c4c499044d 0x170c60a42278c5e)))) (q (q (q (w 0x3c00a8078895f 0x13662d381f280f3 0x136e3df80f31041 0x315a113c2270d5d) (w 0x183c30689650a4e 0x1ecc3388cb31536 0x1eda26ec6e70d2e 0x137e4c087b101f2)) (q (w 0x1e4a2f2c5fb0dbd 0x2bd230dc5750902 0x1b3e07881351556 0x1bee37781af0645) (w 0x2ab40788aab068d 0xc92386c131026a 0xb84023870101e2 0x233c38681870ef6))) (q (q (w 0xcdc37785de81e3 0x1efc0d787b311ea 0x1d6c07b800101e2 0x141c5ce8557080e) (w 0x1ec2386c0e109aa 0x1d6c203870d01e2 0x38426a85070aae 0x254c604470d973a)) (q (w 0x6bc17189a50dde 0x154c21284b301b6 0x21dc3f188cf0896 0x135427684990e1a) (w 0x3de07b8b9d01c2 0x142c3e480ed178d 0x13b447180e101ee 0x254a07bc54701c2))))) (q (q (q (q (w 0x44461783370dde 0x1f6408886a28e1b 0xbfa351c0011016 0x38427686a30a16) (w 0x62a351c0f70a8e 0x1f3c08881a9121a 0x62e285853b0002 0x12be33481d7095d)) (q (w 0x62c27682e90e19 0x3dc35181b30a8e 0x1bbc191470d81c2 0x6cc38687cd0e33) (w 0x384285818b05d2 0x62e35180f70a8e 0x3842768001170d 0x238c3fe87188e1b))) (q (q (w 0x62c38681b305d2 0x38427680f70d46 0x240c078840681ef 0x112c07084d50a0e) (w 0x1b3c2f140f1919e 0x112c26a856909f6 0x6bc26f418b919e 0x62c410818f0262)) (q (w 0x38440c87b701e2 0x62c41086e70b06 0x14ec3db80f11056 0x3dc40c80e109da) (w 0xcac19d83e489bf 0x440086ef0bbe 0x142c3e881a90fd2 0x38427e882109be)))) (q (q (q (w 0x137c000890d01ee 0x3dc2a3882087cb 0x178e33088de89f7 0x20ac27d86e717f9) (w 0x13b429d84df07ca 0x1a07bc0f701c2 0x23144208353063a 0x20dc1f2c4070312)) (q (w 0x13f426a80f70a0e 0x154a26fc55701c2 0x12cc21284d50aae 0x136c62f88370932) (w 0xad407085470f7e 0xf9a27dc4df01ee 0x1fcc3ec81a705de 0x155c3ad46a390ee))) (q (q (w 0xa40b280cf0e02 0x14241d882bd0966 0x89415286a301f2 0x13ec5ce85471016) (w 0x1354000849909be 0xf9226fc0f701c2 0x141c5ce84d50aae 0x13ee07b80e107cb)) (q (w 0x1dcc39284d90c6d 0x3ec07381890dfe 0xd4c1a684250966 0x23142a982df099a) (w 0x135400084fb0aae 0x89426f856501c2 0x3dc5ce82a50932 0xc6c0678cf881cf)))))) (q (q (q (q (q (w 0xaf4259802902ca 0x2e7407380f90762 0x126407b8225054a 0x20b2073c0e10002) (w 0x440b8c2d07ca 0x1f2c070850b0fca 0x3c6073884d01e2 0x1f2c076871f0fc9)) (q (w 0x1f2c0c58879064a 0x225442680e10a76 0x6cc070c0e701e2 0x3de073854710f2) (w 0xba443c87ff0801 0x22542a380f701c2 0x39c000881701e2 0xc2c6b1838a81f3))) (q (q (w 0x23141a5886705de 0x3dc07c882d054a 0x3c444a80e10a8e 0x38600080e7102e) (w 0x2282073c5cf07f5 0x118436c40e181c2 0x1582078c2b308be 0x3de54d89ad08c6)) (q (w 0x3c00c80150035 0x3ee21883f881f3 0x39a0b2c68b09c1 0x5412740e78136) (w 0x62e30086268313 0x1dec112c26703e5 0x17410b424f998e 0x173c47f82208617)))) (q (q (q (w 0x1002192c1d71892 0x85a1f2c6651652 0x1c2a200c1f50106 0x18143664395872a) (w 0x136621083f08967 0xaea070ccdb01c1 0x73415f44df848a 0x1426393875a89f7)) (q (w 0x13f43ee86fb10e1 0x1fdc2eb86ab0a16 0x275410845538bba 0x154c181888909da) (w 0x2094000880f0932 0xb8c07088d1111a 0x384000880f104a 0x177424c8bde8003))) (q (q (w 0x600080e10bb6 0x1f1a070c2a5104d 0x1efa181c7e101da 0xa2a9c7d901da) (w 0x329a2eec26f048e 0x171c5b946a38de2 0x1bee0e989468d9f 0x1c2e244848d1061)) (q (w 0x1c3662488ff10e5 0x53a391c5f30471 0x6ac1c3472797ea 0x23c04187788e67) (w 0x96c21b85f88ebf 0x1dce3808d2884b7 0x188a3c8c66f1845 0xec64147b9847a))))) (q (q (q (q (w 0x133a01dc59f0b36 0x22862a18859879e 0x16b247ec6ed1105 0x251e300893983de) (w 0xe423b1c5e90ec5 0x14a400c495384a6 0x1964491495f8a32 0x260637986829247)) (q (w 0x33b24c3c26b0d99 0x10c67649d584c2 0x18343388cb293d7 0x15742af883093ff) (w 0x138e27185349407 0x132250bc3d70029 0x115c1594a1b8786 0x16da513c3fb07fe))) (q (q (w 0x9cc0ff45b78bf6 0x28f6110821d03ff 0x323a52bc1e305bd 0x17542b64a7381e6) (w 0x29ee0cb87aa8bab 0x20c2465c0f31195 0x1e5c1c84a7d8aba 0x63c1c54a7f834e)) (q (w 0xf3c6804a958696 0x7c46784a9d87a2 0x16de1e185b6953f 0x2aa628b85271061) (w 0x2ab643a8a2f10b5 0x8a2566c2971235 0x185c5c14adb8486 0x54c28b89648c2f)))) (q (q (q (w 0x1ecc34b8a9b09ba 0x13762fe86d082a7 0x27da0dbc1cb036d 0x9d448d46d18bfa) (w 0x1a8e19f86a292cb 0x16124b7c65912dd 0xf72579c45f08ae 0x2eec3634aff80aa)) (q (w 0x2c6619f88d8961b 0x1b6a593c5cb17cd 0x1f3444786c70c1e 0x1a5c19e833f0fb6) (w 0x1b6c2318a9a9663 0x1c043b644638d2e 0x2d66499881a969f 0xce437982e713f5))) (q (q (w 0x1a8e32c86a293f7 0x7825b9c46f15e9 0xe944a54b8384a6 0x16641d3859e970f) (w 0x77c2cf43a78cc2 0x15c2dc43b98772 0x24a447f821e971b 0x223c3078a189253)) (q (w 0x28410c4a19961a 0x31240eb86fb11fe 0x80425c46fb8b1e 0x2e3e02e83f68973) (w 0x1b7a5d7c54710e9 0x1dd24d7c5fb135e 0x2ede00c800f002a 0x2572566cacd0719))))))) (q (q (q (q (q (q (w 0x147c35e495d8766 0x16de0f185b69773 0x1ae2391c69b0e45 0xaea5dec5f10a66) (w 0x1c8c35f4bdf836e 0x1afa391c3330d7a 0xcce19982390bee 0x355a2fbc6f112dd)) (q (w 0x29f42c1496f8bfe 0x2fae0e482ba94fb 0x211a5f7c4e902b9 0xdc5594bf180fa) (w 0x2ace0898c46806f 0x33ca57bc66915ed 0xb8c1084bf785ea 0x2e6632d8b988423))) (q (q (w 0x2ef21dcc6690771 0x127c6704bbd8cc2 0x2ff632e8c7097f7 0xc920bac39702e9) (w 0xb8c38c432585c6 0xc8e17183228e33 0x2cc21f2c2e307c9 0x19843914b318dd2)) (q (w 0x301e3358cc28e47 0x163254cc3971531 0xe6c3a5458d8dde 0x175e2eb87628737) (w 0x1bea1cbc3971539 0x17644b746fb8b86 0x1d8e0f7898e8e97 0x54a002c005049d)))) (q (q (q (w 0x14c45bc41538ce2 0xd1408f82cf0cca 0x12ec2c88682849f 0x190c29186b90c8e) (w 0x25be3788659140e 0xe6a1f2c33907c9 0xb8c37d439b8bb6 0x54e37381528df7)) (q (w 0x16ca4c7cb99100d 0x1b46804a9d88ae 0xb9c4f94b7988ea 0xfac5bc83ec982b) (w 0x307e3838ca296f3 0xafa611cd530c15 0x32a453e4c2d8396 0x2d2e2af8b4a94fb))) (q (q (w 0x216c5568a7d1552 0x1f2a53ec8750dce 0x18345a34aa991a2 0x1f3a556c58f0b7e) (w 0x2ba5a3c7b501da 0x2be2ae88350032 0xf641cf4c2f8abe 0xcc45588238986b)) (q (w 0x18f435e43318cca 0xaa415f464b8c96 0x2ac637888e48553 0x2dea61ec6990d71) (w 0xe45084c3f8072 0x17041da8937074e 0x14b40c44c478b1e 0x129448e4c558a36))))) (q (q (q (q (w 0x151c2b94c598216 0x11ec637c19918bb 0x31fe50c88d898e3 0x24dc1d3803914dd) (w 0x163c29885c1076a 0x320e01c84bc94df 0x246e1c682991235 0x16240cb848f0f55)) (q (w 0x63c43a86f50a46 0x1a5c41c88c8991f 0x14c43bb48398cc6 0x5c00680130f9a) (w 0x2c1658285729947 0x15b42ea849f1541 0x329e0ca87b08bab 0x32ce28d852d18ad))) (q (q (w 0x330e052811d0301 0x149e28b85271885 0x33162c785c1126d 0x3312664c459018d) (w 0x1fbc48d4ccb838e 0x1bd429186631972 0x91411e86289973 0xe2c4b28390999b)) (q (w 0x146c296883092cb 0x338613a823899bf 0x1b3a678c58f1a71 0x3e2679c2f10de6) (w 0x326267cc51b0a5a 0x7644d04d0789da 0x14ac3eb4d0b8b1e 0x1a3c2704d158a46)))) (q (q (q (w 0x1cd22a7c54f093e 0x33b2347c3150636 0x209c3834d278942 0x7cc67687250942) (w 0x84555824305f6 0xb7c099884104ce 0x2e7415283b1118a 0x31042db88f09a5b)) (q (w 0x2ecc09145b792f2 0x32c425e864d094a 0x34d61da86f50a46 0x1f442918bcb1041) (w 0x336c4168b7f18fe 0x34b440f87e9121e 0x34e62d280010402 0xa941d88b0f1a59))) (q (q (w 0x1ba450c892a961f 0x1bc3cd8cdb105a 0x63c58788010fd2 0x34e417b81330262) (w 0x349a587c5a50ce6 0x316c62084cb06aa 0x15142db4d27973a 0x34e6688891a8b6f)) (q (w 0x148c3fd86f51216 0x1f8269ec00110d2 0x1eac69e833f18be 0x1b3a69ec131031e) (w 0x1c469e46cf85e2 0x242c37a86cf0266 0x323c0984d3d8002 0x1b3c4348d3d10b6)))))) (q (q (q (q (q (w 0x448585650dea 0x1b3c63c88748d9f 0x4587890b19e6 0x1b3c67988288d9f) (w 0x1b3e0008b0f1216 0x31fc69ec83d1125 0x448588690a46 0xcfc5374d4b8ff6)) (q (w 0x63c0cf885b0fc2 0x352c43a8131196e 0x2c3c00088691026 0x1bcc5f046cf8d9e) (w 0x352e2918c7e94df 0x20a2367ca6f0d9d 0x1b3e58786cf14de 0x1eda537ccc50f75))) (q (q (w 0x354e3e58b0f907a 0x198c3d9852318fe 0x355e36780010f7a 0x32ca587c6cf161d) (w 0x32ce6888c7f08c6 0x1ecc58787cb0ce2 0x1edc00087bd0cc6 0x9841384b0f8d9e)) (q (w 0xd541348ac10c0a 0x5ac193873d0e0a 0x1a4423d8d5b16ae 0x11c26743278a8a) (w 0x29ba39ec2df0c0b 0x2c3c37487cb064e 0xec40e388410486 0x1f0c3508d570f7e)))) (q (q (q (w 0x1edc15280010f7a 0x269c66943278d9e 0x269e22d85bc8d9f 0x16d4230801507b9) (w 0x130c05083bb0b72 0x190c326869b0d32 0x32c42e1858f0cc6 0xe72537c5230c9a)) (q (w 0xeec20d80150032 0x18c09a4ac1877e 0x1af42f98a6e961f 0x6bc4b24a6f8e8a) (w 0x356e24b8c969aaf 0x13a421f8ca91885 0x1d1438f817d0302 0x1f5c19f8d15035e))) (q (q (w 0x1c7e0cc8b56887f 0x1d1603a89e71295 0x6e24f3c52316f5 0x1bd45374d5d8392) (w 0x355a537c531067e 0x20726abc33f0dea 0x18146934d6396f6 0x183c63b46059882)) (q (w 0x1f346a587d898ef 0x3572693c6630fca 0x355a6aecb9d054a 0x21e43ff8a6f05ee) (w 0x198c6938b7f0a62 0xc9c0758cdb01b6 0x2184373843e94df 0x36c0008a6f10da))))) (q (q (q (q (w 0x10fe19380eb19b6 0x29be3ec89e70fa9 0x25cc3be8c4d0d29 0x4ac37f83470996) (w 0xe944a58d030806 0x11ec48e84bd092e 0x14c406f80ef01b6 0x1142378a988257)) (q (w 0x1b0c2b98ceb026a 0x16940cc854717f6 0x21343f2812b111a 0xc9c0758cdb0b4a) (w 0x198c63f412b887e 0x1a5668380eb0f9a 0x1a5248ec0db192d 0x10fc193812b16fe))) (q (q (w 0x33ac0228b728257 0x2fec64c81350ae6 0x1a560cc85470d86 0x1a84095883310ca) (w 0x10fc19380ef0002 0x10fe2228af48257 0x21e4446884d0d29 0x17dc0778cdb0d42)) (q (w 0x1f524b9c3270256 0x196467987cf12fa 0x10342b04b738fb2 0x2dfc5b94c4d8812) (w 0x17dc4b986e50b8a 0x4ac32c832701d6 0x17de34b86a28b8b 0xd2c07b851f18fd)))) (q (q (q (w 0x17dc00087f1118a 0x171443687d70dca 0xc9c0758cdb0002 0x3de095866f0cb2) (w 0x2572095c52d0ff1 0x352c40f43278ca2 0x20b43f48001121e 0x31fa2e2c0f719b6)) (q (w 0x20b4000890f0fd2 0x208468380f719b6 0x4aa2e2c0f70b8a 0x11fc02f412b8a36) (w 0x17de24f84ca80bf 0x2e7437e871301fd 0x189c2f686768d47 0x1d6c3b684750c52))) (q (q (w 0x1a8c01282ba8bdb 0x1c4e25084ca8cef 0x2582487c5c51aa5 0x244a4b9c35503ca) (w 0x1ba46594b738a06 0x43de86630f66 0x17143db8cb38ce2 0x14ec5ff45c5921e)) (q (w 0x41c08b878a921f 0x17b642785ec99e7 0x1e02681c4cb093e 0xbbc2e24d4b907a) (w 0x2c605880c09aa7 0x223c1b980370926 0x1af46738c37188e 0x306c00a86990946)))))))) (q (q (q (q (q (q (q (w 0x354c37a85891952 0x50c0a08d4b0026 0x45c08385230cc6 0x1ea20a0c5c50226) (w 0x1bd45ff83130a76 0x50e3c088410366 0xc4c3d4c6f512c9 0x50c0d980131082)) (q (w 0x36c29186630282 0x5062e28117020e 0x148c37a8ca91581 0x6cc5e084a31422) (w 0x20b20a0c5c50282 0x5060a0814399b6 0x1cda673c299071d 0x1dec389828904ce))) (q (q (w 0xa940db84a1198e 0x2b0c1d888410486 0xd3c16e4289854a 0x21e2144c2a50512) (w 0x5044108d4b907a 0xe841ce8c368283 0x354e00780190836 0x168a6b3c0db0979)) (q (w 0x1a3e34780e301ea 0x2ff61768bfd0d05 0x198c28d84a30975 0x35ae58684629ad3) (w 0xd426b6c1eb1881 0x18c42644d6f86a6 0x35b41e488069ae3 0x1c442d4d73899e)))) (q (q (q (w 0x128c32b4d758f56 0x70c0e2841b0caf 0x35e62e58c9a9aef 0x541d081230985) (w 0x2b0420d8019001e 0x2eca6bdc6630be2 0x2d625d9c6630a62 0x1a3a5acc0eb081e)) (q (w 0xa944b983b11586 0x35fe32684ba9afb 0x22c26c0cc5f0f7d 0x14b467f48b18232) (w 0xd745d44d838a36 0x22f60ce88bc9b0b 0x36c2ff8a9316f1 0x2b0c4208a23198e))) (q (q (w 0x2a4e1e482a503d6 0x31fc4378871106e 0x198c46c83130fe6 0x214c1da8d6896f3) (w 0x33fc25184d316f2 0x360c17f88c90be2 0x2de640588790d42 0x17ec36f853b1ad9)) (q (w 0x19c443781eb1a1a 0x2c345bc880b08c6 0x12fa5bcc8790fe6 0x35a42cb840119e6) (w 0x128c62f87bf05de 0x17c44478cff052e 0x360c17f88c911b2 0x1f643f986630d42))))) (q (q (q (q (w 0xbfe5bc887916fe 0x184c36f84650509 0x27da142c88f06f2 0xde61e484cf1902) (w 0xc440ad8c3310a6 0x78c142838911fe 0x1a5c17783e705be 0x21bc324841316fe)) (q (w 0x1fcc58684630ce2 0x2dfc3ec8d81054a 0x6cc455428590f2 0x221c07587ce8803) (w 0x317c3e74c819082 0x32ce65987c099e7 0x354a6c0cd270fb5 0x148c5ff855d106a))) (q (q (w 0x32ca6a9cc390be2 0x1ed43e187bb1526 0x3602549cb9d0cc6 0x2a4c4208c8101d6) (w 0x148c46f83130d8a 0x26d2549cb7f0cc6 0x208c4258c8183d6 0x2a4c3f4880118fe)) (q (w 0x128c65884d30cc6 0x2dfc61c8d531af6 0x26d2269c52311c6 0x32ce0f58a938792) (w 0x2c620b807d0161 0x1f94416825f16b1 0x2ecc2298313111e 0x223429186630d7a)))) (q (q (q (w 0x32a25acc7ff109a 0x184c6c24d818366 0x1fa444387f49b07 0x238c6c1888f0fce) (w 0x27fc331852311be 0xf6c2de4d858abe 0x4ca0fdc61103f6 0xce43f2882d01d6)) (q (w 0x2a5409a43db867e 0xf6c41688c505ee 0x1934658885f00ea 0x205c3e5852316b2) (w 0x1b7c2fd89f685ef 0xd743e083c907b7 0x1a844bd81530f76 0x78c10d83ec82a7))) (q (q (w 0x16442cb83c911fe 0x349c3ed82df074a 0x3ac2618a6f0f9a 0x198c15282bd01b6) (w 0x208c42583da8437 0x86c3f48c7f0d8e 0x2dfc41c86c50cc6 0x1574658815311c6)) (q (w 0xcb46a98d7b0946 0x237c5bf88e30626 0x54e29186631872 0xcfc15e80eb0fc9) (w 0x193c168421b8626 0xce417188f303ae 0x1fa446987cc8c23 0x360c189888f12f6)))))) (q (q (q (q (q (w 0x1a8446f8b7f11c6 0x20e62918d810cc6 0x338c4fb834b0bc9 0x25ee245857e91a7) (w 0x2ac2537c64d186d 0x198c2624a958c86 0x2a146b444c58a46 0x29ba542c6630d32)) (q (w 0x198c5c586bd0b22 0x306461b45918a46 0x148c3318ac11af6 0x2ac620d83a094df) (w 0xd7c3268bbd002a 0x2b045378c3718b2 0x164454a435f8a46 0x164629186630d7a))) (q (q (w 0x27fa537c0db0265 0xbbc21449ff8abe 0x2a5629d84ce8853 0x157c2c348d391a6) (w 0x1a8c1d58810977b 0x35f434887130757 0x2b0c5ce854512e6 0x67c3e04691854a)) (q (w 0x326465349738fb6 0x140c2ba4c198ae2 0x1f92239c4731873 0xd3c5ef4c59832a) (w 0x2f7e1528ac30e26 0xaec5618afd036d 0x2bec152871317be 0x2bf60ca87cc836f)))) (q (q (q (w 0x2f7e06282590055 0x184c36f853b13ad 0x2d401549d786ba 0x11a43cc8951194f) (w 0x15c42b6818f0342 0xcf444789d7139a 0x1f9c62a87cf065a 0xcf6296853109da)) (q (w 0x1e4a4ebc5451181 0xfda62ac7b10342 0x2aec04b84971436 0x191c4e488409437) (w 0xb0a4e4c663135a 0x128c11e84c301b6 0x184c3118189052a 0xed439d89c90bf6))) (q (q (w 0x13cc24088071542 0x198c2b8857316ae 0x1f9c586880f1006 0x23242f885e704be) (w 0x38c3dc8d1c8e77 0x210411b85fb0576 0x1cec29d86df054a 0x203419e88c90bce)) (q (w 0x2c3450c87cf1002 0x205c447833f0672 0xcf618988030fce 0x210456180f5068d) (w 0x215a39dc713054a 0x36c55080e11ab6 0x3865ce88410e76 0x13cc2b98b570626))))) (q (q (q (q (w 0x191c25d473b8ae2 0x1d0a3dcc663135a 0x128c0d88c971356 0x184c63587f917be) (w 0x286444789510f72 0x1e6c19683b5161a 0x57c39d881d0fd2 0x12042348b570d42)) (q (w 0x1cee46485f10ae6 0x2a9c3dcc5f71955 0x27261cc80010d42 0xa9415d82031881) (w 0x1cec27b83131392 0x15cc2378ceb0ae2 0x13cc070473b8672 0xcfc19c87e5105a))) (q (q (w 0x15c42b98b570e76 0x19c43ed473b8626 0x13da4e4c33f1662 0x151c39d44f78672) (w 0x13b45b2433d867a 0x1f3a19ec33d0e77 0xcf419f8aa7832a 0x29a413d87349663)) (q (w 0x13842ea862b0d26 0x11ec0708405093e 0x21040b081690ada 0x1d3c1a385a30392) (w 0x72c5ce87130dfe 0x3861528ac30576 0x1b7a0b0c8871391 0x17ec132860b1a7e)))) (q (q (q (w 0x15ac3c186210c52 0x3842d1853b0a86 0x2b0c4208b9d01c6 0x38615282bb0396) (w 0x664202c7130d45 0x2b0c0e580e10a8e 0x415288410576 0x38646485e70626)) (q (w 0x384270c19509ed 0x38419f8c5881c3 0x13840ca816081c3 0xcf4070853118b2) (w 0x13b45d040e19662 0x205c5bf88d90f9e 0x15ac6b641618cc6 0xa1c33886290fb6))) (q (q (w 0x328c586838d08c6 0x179c000819519f2 0x1a5c35e853111f2 0x5845b2818f0cc6) (w 0x198c34b86bd09da 0x35fc35e433d81c2 0x15c442f84ed076a 0x1386331854716ae)) (q (w 0x34e45328b5d0f5d 0x13de3ff86bf0bce 0x198c27b853118b1 0x2bdc62c44f7831e) (w 0xcf427084f7105a 0x3864eb80e102c2 0x58609880e90d29 0x225a19ec4970995))))))) (q (q (q (q (q (q (w 0x22c2270ca050c5a 0xae434844f79a76 0x2bec5f681b70512 0x7ac11a41b78a8a) (w 0xa2659487e8846b 0x1d641fb83d70311 0x34bc04b8a1b1ad2 0x13b423483b51866)) (q (w 0x2d5c2b88573100e 0x17563318abe8ad7 0x1a645be81fb0311 0x1af42ea83310c86) (w 0x1a462c787e70cc6 0x2de2349c1190985 0x36c65b40e181c2 0x38666d80e08d2b))) (q (q (w 0x144a464c4771871 0xcf425f451399de 0x27261728b0891f3 0x140e23b85030ad9) (w 0xd1a532c0691545 0x4c409a80dd00c2 0x67c464840714ca 0x1ba442687cb111a)) (q (w 0x2afe57d888c9547 0x1ed257bccbb068d 0x25fc3cc856b02c2 0x273440788030d42) (w 0x5862b280e10dd2 0xed46058d2f074d 0x15c43dc85728ad7 0x200c00086a1160a)))) (q (q (q (w 0x1ba44e68817101e 0x33ac0b0856501c2 0x159407086e9139a 0x25fe50b83f682c3) (w 0x25c50d8d690f02 0x1ebc1da8d2f1866 0x17f44784a1790be 0x187420c84ce9437)) (q (w 0x286c265862d0d96 0x285c30ec72f0e9e 0x120423786e9157e 0x13b4279846916ae) (w 0x1b2e5ce85710ae6 0x26241f5806d075d 0x88c2f7474f88f6 0x1d3c1e489f90c16))) (q (q (w 0x1cb439787470efa 0x17be23d8cd30bb2 0xffa365c5470d95 0x1ba4446474f8b82) (w 0x15c42798aa29313 0x286c57d861c9437 0x15cc279847b08de 0x187636583990ae2)) (q (w 0x5d22f7cb9d0bdd 0x4d406e8061094e 0x286e53284cd0262 0x15142a1853d1545) (w 0x285a30ec6cb0c3a 0x11bc3dc46cb8dd2 0x435089890f73 0x15cc2b88cdb0732))))) (q (q (q (q (w 0x159407081610c3a 0x93e172824e82c3 0x1f5412781b71039 0x93e09480010d42) (w 0x18762e081130fb5 0x12f20b0c54702c1 0x151c67549898226 0x285e0ca816182c2)) (q (w 0x1ba440b89cd1181 0x2442551c56501c2 0x13246608635057a 0x5ac0b485ef078a) (w 0x15b4276850309e6 0x213c3bf416b88f6 0x10ac4a589f900da 0x127c26185ef074a))) (q (q (w 0x33041e483c5092e 0x132c23d856d09da 0x1a840b587e50226 0x5ae5ce86630002) (w 0xa41078291189d 0x22a41a3806d1296 0x340a264c4070942 0x10944a5806d1116)) (q (w 0x140e5ce849f0a26 0x16842ce858f0ba5 0x83c1d285e7038e 0xa4c0398a610c52) (w 0x222c2f645ef87c6 0x140e28184ca8bdb 0x15b40b5844f032a 0x43508abf08f6)))) (q (q (q (w 0x3843748aa302c2 0x1d1a0b5c5470aca 0xcf455c477f8dfa 0x22dc3e7880d0b8a) (w 0x22a63da89cd033e 0x1d14441811f0b89 0x13b43e587e5116e 0x140a551c47b0ada)) (q (w 0x2afc2b68aa3089e 0x22a423d80010d42 0x140e2b280e10dd2 0x1d42988a6f0e89) (w 0x140c2a287cb0fca 0x38437488a9032a 0x5ae2b2816b02c2 0x1f3c298811311f1))) (q (q (w 0x198c37489cd032a 0x2622281c56501c2 0x217c3f283b50a62 0x12f40db88fa8e8b) (w 0x28120dbc3b50252 0xf0c3ed89590c5a 0x121c1ff83f70b82 0x14c458a8cf9012e)) (q (w 0xed400086a1036e 0x12f430e8baa836f 0x17f469789c71816 0xa4c2b6862709da) (w 0x93c1da81b70902 0x1d140b085030cc6 0x159407086e9142e 0x285c3a2854502d6)))))) (q (q (q (q (q (w 0x5ac2b280e10dd2 0x6de32885a082d7 0x38437481990f95 0x5840b588c10aca) (w 0xf9c62c41618a8e 0x5ae57e818f05de 0x26c3c7829f042d 0x6fc0e087ef0902)) (q (w 0xbbc00b800d0026 0x15c42798aa0849f 0x17f466e43e78ae6 0xe3c13f888e8a07) (w 0x2540d880c70722 0x210230ec2ef053e 0x3d442046778cee 0x11ec367856c8f1f))) (q (q (w 0x7cc39587850c16 0x99c24f83c9078a 0x230c26782dd008e 0x1a844608c410996) (w 0x1b3e0b08b9d0402 0x1204365861d0f3d 0x132c24b89c70fde 0x187623486631182)) (q (w 0x1872365c5cf07fd 0x1b3c2b9857109da 0x26c365461d82c2 0x65430e46cb876a) (w 0x1b2c42b87b88c3b 0x15cc2b88ceb08d2 0x2e740b080010d42 0x1d145bf816a8e57)))) (q (q (q (w 0x58430e872b1182 0x8c1d7416b8d9e 0x1bfa30ec3ef07d6 0x8c03b870f1976) (w 0xf2411b83eb07de 0x151c0b54077973a 0x1b3e01281cc82d7 0x1e3a395c3c911a5)) (q (w 0x111448983970636 0xd343e187c109e6 0x3064389857306a6 0x151c46284cf18be) (w 0x1714464815f173a 0x1f7218dc16b056a 0x127c289474596fe 0x15c467584cb088a))) (q (q (w 0x2e742a384cf0ae6 0x4350831b0e8a 0x3bc06f83468637 0x6540cc8d088a27) (w 0x133a18dc16b0636 0x20923a2c57307d2 0x34a43a242118422 0x13cc57a447388e6)) (q (w 0x15c467584cf088a 0x11e461c47458ae6 0x11cc03d87451a52 0x37438086ff0e1e) (w 0x151c389407b803e 0x84403d810108e7 0x4d406d801f1556 0x80400086a10262))))) (q (q (q (q (w 0xc6c3a18199173a 0x1b140b581610d42 0x586152867680f7 0x1ec108c9d70f95) (w 0x127c21f416b82d6 0x132c2b9857119d6 0x7c2a38abf099e 0x5ac09881351556)) (q (w 0x1ee03d8b9d0d42 0x1ee03d819902d5 0x5ae31884c70b55 0x1f0218dc5cf126d) (w 0x2304441443f8b8a 0xed461a83fa88f3 0x6fc685809b1866 0xc9c55d4677998a))) (q (q (w 0xfec22b82b3002a 0x198c04d86cb1ad2 0x3c1d04327876a 0x19dc0eb85c48e1f) (w 0xf244c94743998a 0x3844fa88668e8b 0x1ec437807b10a6 0x205c29d84e08f1f)) (q (w 0x6cc6c084d30b06 0x1ee637a852300f6 0x205a454cb7f19e5 0x1ed445488c193ea) (w 0x203440388010f72 0x125c61b47b98f1e 0x14ec1f58897074a 0x6cc2c4858308d2)))) (q (q (q (w 0x134a454c3c90a46 0xbda269c07b1b0a 0x134c33988a913ea 0x2edc2f38c3c9153) (w 0x16242348c1b0c42 0x1eec2fe81b31b02 0x148c33188a910be 0x22b417b48a989a6)) (q (w 0x19cc26988a90252 0x22a648784e085ef 0x6cc2c1853b08f1 0x3bc2f644798a46) (w 0x156403a8bfb0266 0x220c2278479087e 0x21ec42a882309a6 0x1ee43c782f71076))) (q (q (w 0x201a17bc78f0dea 0x6d41c644799182 0x1b341438a710696 0x17b647085fd14da) (w 0x167c0df82c912c9 0x1d1458583a5031e 0x192e06d83390c96 0x29dc1a581b51971)) (q (w 0x217c2fe8a6d0d9a 0x175423c85ed0c96 0x174c33180010d42 0x179c34388e30ce6) (w 0x193446d83391716 0x1e3c17b852308a6 0x1f0434a85d488f3 0x236c23c880d10aa))))))))) (q (q (q (q (q (q (q (q (w 0x148c19c84530c9a 0x1e3c37a82f70f1e 0x11e608b8baa85ef 0x1bd426988ad102d) (w 0x219a2f6c07b1016 0x38403d864b915a 0xffc02783f48d9b 0x1f2c6c08ac48e8b)) (q (w 0x11a463a857e8f1f 0x1e3c3dcc5fd0c42 0x1ae42f385f109a6 0x19341da8d690cc6) (w 0x1bd42918cb1092e 0x134c3dc8b588f1f 0x193433186b90bce 0x1e3c2918cb1092e))) (q (q (w 0x1f2a325c07b0c96 0x192c366478f9222 0x1f022f6c2f70bda 0x17c405f8d8118be) (w 0x2ecc35c88230fb6 0x35a433186f508a6 0x148c658864d076a 0xbdc03d85ed10de)) (q (w 0x17b662f87d885ef 0x299a325c07b16fe 0x4843c446cd955e 0x20ee06f81308f73) (w 0xbfa1e8c3d1099d 0xa1603d8867050a 0x17ec2d48a950dbd 0x54e41c815285ff)))) (q (q (q (w 0x8541c7483980f6 0x6cc3ff82ef0f52 0xa1429188390f96 0x85603d88670cc6) (w 0xa163f98b0d10f1 0x35a413c85970d71 0x158c4478699150a 0x6cc6c08bff0f52)) (q (w 0x20e43e587ff05de 0x219c10a82850a46 0xc9a10ac07b0cc6 0x85417b42798b9e) (w 0x754410428599b6 0x1ec17b82850f7e 0x20e43c782d890f7 0xb6603d800110ce))) (q (q (w 0x22a440e87ef0e19 0x21ec291828505b2 0x184213cc2f704f2 0x194418d42d98dea) (w 0xb643db46119962 0xa1443d852304f2 0x235a13cc2f70cc6 0x27dc47885a7098e)) (q (w 0xb7c32588790bfa 0xa1603d88c5054a 0x26d409981e30615 0x36c18d88530792) (w 0xb8c47f8bb514aa 0x20840eb8c490672 0xa1603d87f3050a 0x63c0d78b950fc9))))) (q (q (q (q (w 0xd2c3ff821b159a 0x219c15288c511a6 0xa14291807b0cc6 0x184210dc3c913ea) (w 0x217c185cd3503b2 0x1ec33188671072 0x336c15a85230252 0x20b210dc2850436)) (q (w 0x1ec331815305b2 0xa1403d88670a46 0x184617b82790436 0x27d416c830b1039) (w 0x4a4331821b0c22 0xbdc13c82850a46 0x208c41e88828437 0x198c37a82d902a6))) (q (q (w 0x1ec10d886f0a46 0x64409a427985ee 0xbde0fd8c56850b 0xb944588b77059d) (w 0x219a185c3390cc6 0x184603d80e119b6 0x50409486c50429 0x9e437d85c51042)) (q (w 0x856308807b0fe6 0x1ec0a086e909a5 0x46418544d384f2 0x1d4142430b8a46) (w 0x148c19c85d48c23 0x85437a821509a6 0x32dc17b87888c97 0x17c42f982390d22)))) (q (q (q (w 0x1afc321869b0d32 0x48437a833908a6 0x163c32580db021a 0x854269830b0a46) (w 0x1a5457c42f784f2 0x6fc3f387b30dea 0x134c185852305ee 0xefc2d042f7842a)) (q (w 0x2edc0fd83308617 0x4842f885f30eea 0x1afc3218699021a 0x1bd419c84530baa) (w 0x163c26982f70fde 0xbde10a852304f2 0x54a185c1df0615 0x9e403d81410dd2))) (q (q (w 0xb6203dc21505ee 0xbdc03d86630a46 0x1ad4070407b842a 0x16642e28c470ad6) (w 0x1d0c2c78663076a 0x38603d82790b82 0xe844c283d907e9 0x2dec6588d69021a)) (q (w 0x3840ef82150a46 0x33141da85c1037e 0x2b4203dc27900f6 0x24406b40e188f6) (w 0x176c2ec85ac81af 0x54e0c381308283 0x8562ed85d90b55 0xd8a13cc5d70d59)))))) (q (q (q (q (q (w 0x13e435142d983ca 0x2e74380875b1206 0xa946ae82ba85ef 0x12f423c84ba86c7) (w 0x2d0c2238d7088a7 0x3bc16c82de88f3 0x1d52269c2a501be 0x124a2b5c6390c8a)) (q (w 0x32c42d5c40d0826 0x2e922eac4a30a2e 0x6d424945db8d32 0x15fc2c1840d0826) (w 0x317c40f45f38a2e 0x6bc3de87d711e6 0x160c2b28699124e 0x15fc2f9848f0baa))) (q (q (w 0x207a2eac0010a2e 0x448545f38002 0x1e8403888508c97 0x1a5600087768d23) (w 0x17ec52846b580f6 0x6443ea46fb8786 0x1be0378d4c8e1b 0x310a3a1c0010fe1)) (q (w 0x173c2ce48398002 0x17ac68e4867876a 0x4d400f813090f7 0x22b600088fa9153) (w 0x12ea458c1b5018d 0x2faa460cac10a42 0x135c26548d7863a 0x180c13785d711c3)))) (q (q (q (w 0x23e651a889d1116 0x1d5c2598b1d0e69 0x23e42aa84d5189e 0x10ae2f5842b0d12) (w 0x12ce35986b10d55 0x1382358c47f0bdd 0x1a2c2eb44e18a8a 0x141457286af11f3)) (q (w 0x23e634688f89207 0x133a485c74b0c41 0xe2a487c9f7154a 0x21824b2c1af0f2e) (w 0xb0a4c9c00100f6 0x271c06d86511672 0x1ab427685e716f6 0x26d61da86670d5e))) (q (q (w 0x1c9a4e6c07b0be5 0x2822393c4ed096e 0x8ce11981c10c2e 0x1dda30bc69d1aed) (w 0x3400b8001198a 0x285e3fa81bf0026 0x26d615e862f1369 0x6a528c5250301)) (q (w 0xc7c00d49bd937a 0x36c55989bc950b 0x26f6009800d002e 0x1d62551c5cd0fcd) (w 0x3400b82ef196a 0x25d2552c7b30026 0x22e43ff49758cda 0x29a43ac4aaf8dda))))) (q (q (q (q (w 0xd5c009800d002e 0xbcc32e892d0ffe 0x2abc3fe43578f66 0x2f1437b86f30fe6) (w 0x5c000877706ae 0x1fba1abc013001a 0x1f9c4fb83c91762 0x1ff40f582ff137a)) (q (w 0x1e0455282df0696 0x49c66d88c50436 0x1ddc15285a50f66 0xbfe0098017001a) (w 0x127c12785d70c41 0x133c26588b70b52 0x7ac3f987e70a8e 0xd341a987fd0dde))) (q (q (w 0x231410d878105be 0x1fac3bb82ff19b6 0x211c15285a50f66 0x4c00b800d06ae) (w 0x15b40c38574849f 0x93e000824e86af 0x145429084850835 0x28b24dec5830b0e)) (q (w 0x157420d8a2d8a42 0x26f637789bd0abe 0x1d0a552c313132d 0x1fa43d982e51876) (w 0x93e0e181bf049e 0x1fa419c86650511 0x2abe51a87fc8513 0x93c2a58859049d)))) (q (q (q (w 0x2f6c5118aa290b3 0x21643f98607078e 0x1e02551c7b3049e 0x3400b8aa316a2) (w 0x2a8e42c87f30026 0x1bdc55189f30fdd 0x1e32551c8590fe6 0x43bb8c3b05fe)) (q (w 0x1fcc0df81c30dde 0x2a8c42387b310b2 0xbfe0098017001a 0x5c35a8555155d) (w 0x1ffc3038013001a 0x5c551884705fe 0xbfe1278013001a 0x16c2303c3cf049d))) (q (q (w 0x7ac12786070bfe 0x1ecc17f82ef0eb2 0x93e0068013002e 0x17e40e281bf13c9) (w 0x32cc3ac42ff8b36 0x282455683dc8c0f 0x8ce0e080130466 0x5c11988b70f0d)) (q (w 0x8ce1f18013001a 0x7140df822d05fd 0xfc45b389f885ff 0x170c3ac806d0992) (w 0x1d5c427878305fe 0xf141e585010eb6 0x1fd424f84cf0ada 0x6fc35088b70996))))))) (q (q (q (q (q (q (w 0x11ec3fb87eb038a 0x3400087770cce 0x1ff2264c013002e 0x8cc42384c90d6a) (w 0x8ce009800d002e 0xa843f48b2d05ad 0xc4c28285011226 0x4c0e186ad0d56)) (q (w 0x13263fb87eb037e 0x18342f38ac10b41 0x103430b47b38c42 0x17ec3d946178826) (w 0x1ece33381c5037e 0x2c4a119c5470465 0x1ad44234859869e 0x4c00b800d13cb))) (q (q (w 0x1fa417282889413 0x285e1278a168513 0x2cd2551c2330fde 0x2264253840709e2) (w 0x107421d8c97092e 0x1e1c2d085e70bf2 0x1ddc6628667076a 0x8b407980ef01be)) (q (w 0x6fc009800d002e 0x1ff43fb87eb038a 0xcdc3e644a781b6 0x16842f386b30a0a) (w 0xc4c3fe81c5076a 0x6fc0e1866905ae 0x13f41d489988f9b 0xb5c18987cd0fe2)))) (q (q (q (w 0x2a8c25387e90cd2 0x7140df81c301b6 0x28243fe82330fde 0xe9452386aa8753) (w 0x13f425884b50c5a 0x26660e281bf094f 0x1a2c2378a1b1541 0x67c35585750c5a)) (q (w 0x168459685e70a0a 0x26643bb83b50f9a 0x19a417f85cf0eb2 0x1fdc3f581c5037e) (w 0x28243fe82330fde 0xea40098017001a 0x18bc35382bc85ff 0x11bc14584c88f9b))) (q (q (w 0x276c3a586210c46 0xa8464c84f10f9a 0x16842f385f9083a 0xc6c1da87870eb2) (w 0x6fc1168cc50cce 0x8cc3f787eb038a 0x1e341d48a090ffa 0x4c00b800d05fe)) (q (w 0x15b43b68470845b 0x173c23787490eb2 0xa42ce8395075a 0x12c425a849b074a) (w 0x1fbc3fb81bf0e06 0x179c4dc83170466 0x1fc427e89910bd2 0xea417f878d045a))))) (q (q (q (q (w 0x1ff40098017001a 0x8cc3f78a171412 0x6fc49b8742845b 0x1fbc17fc5cb038a) (w 0x12f2116c22d0466 0x2f1430342338a4a 0x1fcc37b8be10f0e 0x3417f8775045a)) (q (w 0x279417fc0170026 0xc6e0098017001a 0x6fc0e182e51875 0x112c0f288f8872b) (w 0x18bc26584cd05be 0x1fac35786b3132e 0x1fd43388a888753 0x132c3ff81eb0a76))) (q (q (w 0x18bc316868905be 0x32dc0b48134875b 0x16841da877500ea 0xea41d686ad0bce) (w 0x6fc17183770eb2 0x1e24189801b038a 0xc6c33587fd072a 0xc6e0098017001a)) (q (w 0xb5406d8bc70035 0x1e240df81c30636 0x4c006866b072a 0x2f1c3c4431b802e) (w 0xc6c16b80db188a 0x70c00087770cd6 0x5c006801b037e 0xcdc16b431b8026)))) (q (q (q (w 0x43bb866b023e 0x3400b81bf0386 0x1ff20e1c31b0026 0x5c00986b51456) (w 0xbfc42387ff001a 0xbfe00680170026 0xbfc18dc6ef0e55 0xf721bbc22d0fe6)) (q (w 0x185c3d943a995e6 0xea41d6c5bd0cce 0x1fd433886ef0a4a 0x6bc4de877506ee) (w 0x4c006822d0fe6 0x7040e282ff002e 0x1bbc0d785251476 0x12d611687f305fe))) (q (q (w 0x13260d98c5f0f11 0x106e29085150835 0x185e37784c90b11 0x1bbc30b8bbd0835) (w 0x5c009800d0992 0x70422b89a68837 0xf741d64617838a 0x19c420d84690c2e)) (q (w 0x26f43ba83770fea 0x70425a801b0992 0x1e3411687f3038a 0x4c00b800d0386) (w 0x1aaa006c74305fe 0x9f430a40138bd2 0x16fc0e0c5b90b66 0xe2c18683908387)))))) (q (q (q (q (q (w 0xe741d18754838b 0xbfe2a6871e845b 0xc3625e8ab301f1 0x15aa1bbc5bf03f9) (w 0xc7c4da43ad8b96 0x24ec06d8ab30036 0x341d080010eee 0x172c32d875487bb)) (q (w 0x1494091893a8837 0xe8400087771962 0x149425d44b5801a 0xf7425a44c98cba) (w 0x30dc41c44b5856a 0xe841ce84b50ef2 0x3420b840b0822 0x15ae1498628896b))) (q (q (w 0x1a8420d45b38902 0x341ce840b0746 0x1de42e583a68c2b 0xad41ce83a30c2a) (w 0x1de230ac00d0402 0x185442386b507ba 0xe841ce8c3087bb 0x3400087770c2b)) (q (w 0xf743c48d070c2f 0x102c20884b519fe 0x105c5db800d082e 0xf76006840b0822) (w 0x125225ac00d0c29 0x173c1fa83fb0132 0x105c5db839f073a 0x1d64006840b0822)))) (q (q (q (w 0x39c091461587ba 0xe7426086150a4a 0xad45db83a1073e 0x199c25a83dd0eb2) (w 0x3420b840b0822 0x2f1c59640e78d2a 0x26dc260878901b6 0x43bb83a1073a)) (q (w 0xf7600680e70f1a 0x1e341ee866b0d29 0x171c4e740e781ce 0x43bb82eb0cde) (w 0x102c32f822c87bb 0x1d52116c5cd001a 0x29e225ac3a30b9a 0x22dc34b86e50a76))) (q (q (w 0x33fc30ac4e10f02 0x1e1c175822d12de 0x39c000877707ba 0x3420b840b0822) (w 0x1e1c3378376845b 0x8b41cf83a30c0e 0x2762116c00d01ce 0xdde33785c50b8e)) (q (w 0x12d21eecc3719fd 0x1974006840b073a 0x1e1a25ac0010eee 0x1ddc25a83770c2a) (w 0x34208822d0002 0x105c25a83dd01ce 0xe842058411073a 0xdde0008777001a))))) (q (q (q (q (w 0x8b40618bdd0245 0xe8400087770992 0x1e021eec00d073a 0x1de418f83dd119a) (w 0x12ec61b801b09da 0x341d0839d0992 0x1ddc32e822d0f1a 0x19bc0e143dd8002)) (q (w 0xe8c3c084e10f0e 0x10441ee8cff073e 0x39c00684170816 0x16fc65987868387) (w 0xe741d186a10eaa 0xddc3ac80e70cba 0x3420580010eee 0x16fc2b08a78896b))) (q (q (w 0x1de434b86e5074e 0xddc1ee81c3096a 0x10441ce83a3045a 0x12ea0e1c00d082e) (w 0xe841ce8cff1a0e 0x102c20880010eee 0x8b63c4800d082e 0xdde18f80eb1371)) (q (w 0xe9e27685250036 0xf76377872b1a59 0x12d616185110d59 0x30142a4826719c9) (w 0xf242fe8a050b62 0x276c25a83171a5a 0x36c1ee87810d12 0x1dc41d183a70986)))) (q (q (q (w 0x1ddc1d0839d0726 0x3435a87790002 0x1e2407381c3108e 0x27d407343a7845a) (w 0x12be257878687bb 0xf76006839d07ba 0x7ce1e2850903e5 0x1d64006839d095d)) (q (w 0x1e341ee87810636 0x8b40738759074e 0x149453784c2874f 0x43bb83a1073a) (w 0xf760738075001a 0x8b41ee82850035 0x39c3c483a700ea 0x8b600087770cce))) (q (q (w 0xc3627684f90619 0x26dc2928a850f19 0x14f42b643a78976 0x33fc257c47b07bb) (w 0xc343578667074e 0x1ddc1d0839d0d16 0x104435a87790002 0x211c00684170816)) (q (w 0xc3611680e70386 0x175c14582610411 0x18dc2e182fd0eb2 0xf24263839b0f0e) (w 0x16843a481c70c3a 0x150c69486670eaa 0x1aac2b685e70bd2 0xe4c3b883a30d5e)))))))) (q (q (q (q (q (q (w 0x1de40008777073a 0x211c006840b0d6a 0x39c23d830d0386 0x3e45598c94861b) (w 0xe7418684ed0a0a 0x1de400087770742 0x105c20584110d6a 0x8b40e18847001a)) (q (w 0x149454286ae81f3 0x26dc3c6861709da 0xe841ce80f919fe 0x1ad43bc80010eee) (w 0x3420b840b0822 0x3e611681c3108e 0x179c3338d550b41 0xe8c00d831f0d66))) (q (q (w 0x1de40008777073a 0x70c423800d0d6a 0x2dba00dc0f90c5e 0x39e073830d88f6) (w 0x2acc073823319fd 0x43bb839d0036 0x3420b840b0822 0x26dc3c6401b845a)) (q (w 0x1ddc1d0839d0036 0x6e006822d0002 0x3252073c66b0d25 0x43bb801b09da) (w 0x2fcc006839d0742 0x13b435380e70f1a 0x8b407c862f0036 0x1ad43bc80010eee)))) (q (q (q (w 0xe741d081c3108e 0x6cc473401b801a 0x8b631684cc81f3 0x224a1c9c69d0cad) (w 0x19ac5b643a399b6 0x102e37385d4874f 0xfd420bc93f0ea9 0x78401783f8896b)) (q (w 0x1d542cc82570862 0x142619086ac8993 0x1302288c7370bae 0x4645b845c7822e) (w 0x185606f86fe8c0f 0x2e743bd88c50201 0x6400781c28c2f 0x16242ae848b130a))) (q (q (w 0x70e37585831952 0x33f232bc3e31465 0x1654061466f9966 0x12345624693859e) (w 0x299c42f46958912 0x1dca353c88310ce 0x11ec2f4856d0806 0x21344468cc510be)) (q (w 0xf245d6885e8d6b 0x1ad4441894d0b5e 0x18ac426888d102e 0x9140e386af0c5a) (w 0x18b435346b58d66 0x1acc2f381c70d5e 0x36c07a80e30d6a 0x21b411382b51a42))))) (q (q (q (q (w 0x141418f8ae513da 0x1a9c3338cf08d4f 0x36c07a80e30d6a 0x1acc69081c70bce) (w 0xc7c572886d044e 0x1a9e15a850513da 0x1a4e32a86930d01 0xbb432e860701fa)) (q (w 0x12941be87808d6b 0xf244c6887886fb 0xe942ca885f17b6 0x220c1be89b71276) (w 0x2ff41768a3f03be 0x20b443689110d6a 0x1ad60eb882c86fb 0x19fc3418647146d))) (q (q (w 0x12f2373c6f70cba 0x1c0e43c87cb1a0e 0xed4340866f10bd 0x205c32e87030b2a) (w 0x224c16382cb0dce 0xb2e1e28756858f 0x20b2373c5010ae9 0x32cc42f470385ce)) (q (w 0x3f434982d28e3f 0x3f451986808d27 0x20b432e8cb31356 0x220a3a1c86d1126) (w 0x205c4498743147e 0x1ad416387030f96 0x21b4449882d06fa 0xb9c08f86928e07)))) (q (q (q (w 0x1974381819f0fca 0xdf435a82c70f96 0xb1e4368893105a 0x281c67e8cb31465) (w 0xdf640b82e70dee 0x21e41be82e717b1 0x224c41686b5058e 0x2c6c44142c790da)) (q (w 0x19bc37b88e50b7e 0xdf640b8075038e 0x172c1da8bab1961 0xb0a01ccb7b0072) (w 0x2254337c0eb063e 0xe429285230fca 0xad40e3837d10be 0x36c15f437d8f96))) (q (q (w 0x1d54328893b0d27 0x19740e382a5076a 0x1f9429786570d42 0x195e3e581c70cde) (w 0x22542988b970fc9 0xdf443c87cb0cae 0x3bc16c820a8caf 0x31a415f831701be)) (q (w 0x19be1528075044e 0x1f94075819f026d 0x223433788950a62 0x217c03a84ed109a) (w 0x1f2c40b81c70cae 0xdf6449837d10f2 0x4d41298255179d 0x3ac25e87e518a2)))))) (q (q (q (q (q (w 0xdf415a8cb701b6 0x195e3e5881700ea 0x2eaa01ec03d1905 0x195c42f466f876a) (w 0x224c15a837d0072 0x32422e80c086fb 0x1aea22ec1ab0183 0x45c0f0859304a6)) (q (w 0x191c61285950982 0x19745f486f30c86 0x1ad618f82268caf 0x71c08987e50a0a) (w 0xe941e4898c8d77 0x197449d84c110be 0x1cea381ca3f1106 0x165402584bd031e))) (q (q (w 0x191c25289cf0f02 0x28ca2cac2f30e06 0x191c4e78547116e 0x1aec2ca83bf0982) (w 0xbcc32e8a3f1106 0xefe15a8657112a 0x2a0c0f0824b12a5 0xbcc37b81b3140e)) (q (w 0x92c1df88788497 0x19bc49d424b856a 0x224c125837c877f 0xdf62a388b68497) (w 0x44c160831f0fc9 0x104c48f42c181b6 0xdf40ad805910be 0x53c06881130f02)))) (q (q (q (w 0xdec1b783850622 0x21e410f8929053e 0xdf4619885e82b7 0x29ac0ad80570f02) (w 0x27444f786430c92 0xbd43c888830b9a 0x23a202bc8790cba 0x173444989d10582)) (q (w 0x71c15280570296 0x224c1258ca105ea 0x56e1be885e80af 0x1e4444180570136) (w 0x328443c865d05ea 0x133a02bc8930496 0xc7c4ab42c18a86 0xdbe06f8cec8623))) (q (q (w 0x15c42768693097d 0x19743238547054a 0x273a2cac7cb0332 0x31bc3e546438ba2) (w 0x1654321885f08f6 0xbc45e286f710f2 0x15c1258893038e 0xbc437b8bc280af)) (q (w 0x21b402b82c68497 0xf4276822680af 0xec43c742c7838e 0x7f65c681fc8b2b) (w 0xf42908515001d 0x195e3358b368c87 0x19be0c084e502b9 0x133a32bc4a50cad))))) (q (q (q (q (w 0x11c09a8693830e 0x1c0e67686bb9556 0x3bc18e83171682 0xec44ab826701be) (w 0x20b415288c505be 0x2134446820103ae 0x21b403d8895038e 0xc5c16c473b80ae)) (q (w 0x235c06f80ef0e87 0xa9416f83b112ae 0x71c426888d105a 0x1dc640b807b112a) (w 0xfe21d3c515074d 0x21e23b9c3d90102 0x22fc2a447758332 0xbe439a8187122e))) (q (q (w 0x7ec2de82390bf6 0x132c26687810786 0x130c3238497094a 0x2254426888d0ffe) (w 0xe9c562866b00f6 0x1dde14287e483f7 0x7ee09a81fb0a4a 0x164c22080a90eed)) (q (w 0x125c26683c30382 0x102429084c30c8e 0x19ac1d3869503f6 0x7062c781df03b6) (w 0x132a066c0cd0965 0x5a468d849f0c32 0x111430f8475019a 0x7041d2855b07da)))) (q (w 0x213444687750aca 0x220c54787af056a 0x1ec44a81351966 0x36c6a7829115de) (w 0x1d410581e3196e 0x1cec0e388170ee2 0x33642f886d00ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,85),(1,32038784983802034472189980),(2,161635054714899),(3,262470492037476332793527386156),(6,163),(7,119860593524869),(9,68727664771149),(10,119860593524871),(12,119860593524883),(13,9798992004),(21,515044718053547161499015979150),(25,66800826099900788803485832),(27,108313439338637),(28,75263749797780331957649573),(29,73753035303672658330419349),(30,120960574595205),(37,828750302635262087),(40,122607224676495),(41,13825794191),(43,1144005023518097492),(47,40136872173575),(55,2751668241),(59,3800389607289216237584),(60,1135026966690889852),(61,16980287609),(70,7859249834636969386117),(80,1040433780048076967),(81,56630218137668),(87,77077323039681759478710324),(88,36391186522030295863961056291794813060),(94,9298172442926567202940),(95,1035947774888738918),(96,7637744768020833730696),(97,1121513419298078868),(102,9371846800088092016665),(104,828750302635253896),(105,828754151395762311),(107,7859218300090709098629),(108,12081062043),(112,7181443145),(114,68726054076475),(115,8117526774614708363417),(120,77380661420849021262028934),(123,9335092931777203183641),(124,1148541614937571481),(125,71637415024765417651994760),(126,1112492474403037332),(128,207993875794555023565875363844),(146,524934939445859105937755799684),(149,9335047913926496256052),(160,7181492262),(161,17047126068),(169,52231030382612),(173,1144024264971444321),(176,25389656059902232839208966),(178,4612109407376003186714),(181,60480052518995),(184,70428452293635046798360720),(185,68726725247027),(186,30830486416546749686530052),(187,7416419879479216906373),(196,981897982156013608),(197,56630217932847),(219,1099008065612054692),(220,2150098843603532001143963907145732),(221,69827377815649),(222,26643054691),(225,9408960997608910299296),(226,9445579744736166846624),(230,1315075283132653572),(231,1315111018065862660),(234,1008923426667438233),(240,810742502202318980),(246,463893304023654407),(249,144296673057029219465988015936441631956998),(254,74357498236005667501834391),(255,126455716831366),(264,139648178069528),(266,7181492294),(269,1139537163857109095),(274,10847144917140509089798),(275,563000534983155748),(276,37480611392548597035008028),(278,1007686),(280,32038674249289998237212676),(281,1013427027301343380),(282,69825901346857),(283,843783),(284,102266259734690),(288,7382630445),(293,16711950505),(295,10939588632),(301,138554371514557),(304,5369094183),(305,1148522921024987298),(308,3355828239),(310,990909029768831124),(316,309521885379608565241174507566),(317,56631426015279),(320,77380661420849021262217422),(322,1946361864),(324,139099160911924),(327,68723436593188),(336,68726724976693),(340,29139474219027),(345,126457663250566),(352,6510207046),(354,9039976579837755703462),(355,7859056142464697466933),(357,122407650351090583168671810),(358,43984693362735),(359,846777897163456660),(364,262463237744544753136515039236),(379,20771337599837721755763337266649415684),(383,69825498521625),(384,846776246755074196),(385,9150287705672744869909),(388,66498963579883003948712076),(389,9003074081741430235269),(390,6510313545),(391,9445881518899099820187),(392,68723033800733),(396,123315045764145496331927584),(397,140202832879689),(401,9445881483161414942880),(402,905323042246508680),(403,76473118415820522305953945),(408,77380587498728999716487330),(409,633901772789696058665725083805),(414,1728606),(417,9445872477612233072813),(419,1842008532686258180),(424,262474118076930293647676858374),(427,53332488618047),(431,633901772974222061043531022488),(433,262461424355855866338312601604),(438,56628070391816),(439,16948995716527066676862577939511820292),(443,563000534513197081),(444,1153061705090916425),(446,6913007689),(447,2150158272886700134584117446836249),(449,1157509226941284488),(457,77078097897519443577839794),(458,117110136397977),(459,32040334654432609967423492),(460,770115),(461,445905846233800775),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,17047683192),(467,8302021238598835544212),(468,77379554481071319019683974),(469,1382790495990604439026111137912392551470612486),(470,9298280545260207153348),(471,1459212463857246212),(472,3557064724),(476,1044959371854258309),(479,70125556755946384825417860),(480,43984559145005),(488,6912983047),(489,12027736546106405347334),(490,9408884439714182586569),(493,9445881505702812115014),(494,53332488708176),(495,126457260597382),(496,131407076245678),(498,1139534412930949280),(499,123314344747336647575863325),(512,1148541614803255449),(513,5503524871),(514,28412855940062153925509124),(515,15053020595190753755202),(517,1148557008301703387),(519,22541666254855),(520,932334193106534532),(522,98530332314965985013850118),(523,9298258019017209553092),(524,98531217785703672605704233),(525,9298280533715335061700),(532,9408979012003996909721),(533,4686036004606145437762),(538,85771571437601),(542,76472859954220312709824660),(543,1139509671972618264),(550,7248404551),(551,8523472969),(553,604184864986329989559958700185),(554,1148557009912316094),(558,7637744766371566289032),(561,9445881522749001294014),(568,6375989296),(569,794643),(572,56630285295686),(574,9298059812248247607377),(584,554659404659050867546205044872),(590,20771662160489804515682405358904918060),(595,73752813663472761250160660),(597,1148548761964494911),(598,9408979022453115682973),(599,53332488708169),(602,76171329691788980122075332),(604,1116994422614433833),(606,120960574849172),(610,9445872513349314060436),(612,41875631349640630957760977751388782757),(616,14965948486),(617,262463237744585287182563090453),(620,418877101442629640),(621,8264952076524132671509),(622,8523669601),(623,490925348289396781),(624,69825901371465),(625,8265145769249046364316),(631,53332421550112),(635,9002970482455648575641),(637,88253540411943916274876420),(641,8523669595),(644,563017030878732317),(648,67959316887793689901627954438189989917),(649,15089733919008555704326),(659,9335065932723455115348),(668,441403896880578610),(672,68725987041312),(676,68727664918605),(679,69825163124762),(681,8264843990133075779605),(685,360328106927792153),(693,59378996944913),(710,77077322882042025806602388),(712,9445872513349314060476),(714,76772287242762652993388564),(718,129757942939812),(721,1823994134176776196),(725,120410550632592),(729,59380137795601),(731,127558852010081),(733,68725181653069),(738,139103724535960),(739,9002970490152766611589),(746,1153060607929073883),(747,37782953658532082238308398),(749,1153060607593504956),(750,274855635860932423614562992156),(751,77380661141591755410653344),(752,1819512526996881452),(753,1148557008301686972),(754,1153061707239112815),(758,1008892084880842777),(759,74962403583863701855608849),(761,14228553780),(762,9003056067342383816868),(763,770139),(764,138554371571884),(770,572013234077630468),(771,7859159753297432559769),(773,13503584176538181550126),(776,40134926114841),(778,118779396986059571631013892),(779,3099332242954673766404),(780,68726725271643),(781,5608458770086533267480),(782,11953868506118054551622),(786,486432743375577096),(801,1013427027972497541),(805,16980549752),(811,117111143178387),(823,465521675725580317569332691084),(826,46733271146525),(827,8560329698826633158809),(828,4612100396326377136153),(833,140754200363192),(834,101715094208552),(839,262463237855265752723526688774),(840,7822320286348798533641),(841,4698136609),(842,9371959419221404950654),(849,25388475337673277540712452),(851,9371513511723487633437),(856,9150684031232892018705),(858,563000534513254429),(861,34637233725447),(863,1153060608667254972),(865,794694),(867,140200551743650),(869,959381083329470617),(870,6912811070),(871,1315075283132653589),(872,8523669574),(875,68726724984891),(879,1153061708313116862),(880,99517816037510),(883,563003285104599072),(893,5030646718633210493919930423828551),(894,1751936540138848260),(895,1769950938648330244),(896,1787965337157812228),(897,2068969206699934992989524345372676),(898,1751958533056086060),(899,1769972931565568044),(900,855785096082620477),(901,9150598490336890331256),(902,900805692213174297),(903,65894242622850079749456006),(904,990909025943101573),(905,770067),(906,3252501),(907,2150158270771006118243477641109550),(908,9408852887025174724768),(909,3219749),(910,3252517),(911,1144024264971444265),(913,9445872497402972487837),(915,547233880449387306067600089182),(917,140754601959497),(918,14352044320389790793794),(919,14499618272979467206722),(920,1783483730447679532),(921,7010609525906457469073),(922,1819512527466643500),(923,1842030525603495980),(925,9371707188499643531289),(926,6308642823),(927,98967322140813),(928,73753182877616450571665549),(929,20771337532983820851159295846537904132),(930,1044949476249731207),(932,3252549),(933,33551491928950896100589612),(935,1040445876622360712),(936,3252551),(937,3318087),(938,9298258019017209512132),(939,14942340130748496445506),(940,756685010740740136),(941,14610298737421724516418),(942,27381252195),(943,9297920205609078169724),(944,103915996954786),(945,6912614447),(946,1153025970829262897),(950,1783483730447704105),(952,628937921898452220643311034393),(953,70126220870269782511984775),(954,1144037459110404121),(956,1134987379439861884),(957,507923),(959,1463706163987136516),(960,1143994578694602878),(964,684627416702812184),(965,1008886589873487968),(966,810728206269186100),(967,9371617095063800545304),(971,103915527094429),(974,9408978989464813846688),(980,626471412655424639932376039584),(988,64381978300462753186365464),(994,22542538678277),(1001,7859195749650737307698),(1007,10773132748769539981316),(1014,76472860084835697019748486),(1020,981897982156111924),(1026,2150098844208105591415719610859524),(1032,26391030702085),(1037,2150098844208105591415721020260358),(1043,7181320242),(1048,1117012568181407864),(1050,1148541615004549255),(1052,119860996194508),(1053,29139205824531),(1054,1040437),(1055,77077544288009656045191330),(1056,4026966036),(1057,959367887847760019),(1059,1116972980930379896),(1061,1035937877538168884),(1063,1787980734012080132),(1068,8523726907),(1081,1139534412931006617),(1085,2535571091334512887541831674511366),(1086,138546988802140),(1091,6912647209),(1093,8523595835),(1095,139100905914530),(1099,56631157735497),(1100,56631359062095),(1101,46732801212441),(1102,69827377741886),(1103,1564851),(1104,6913007695),(1105,6383316631413488566420),(1106,14942159953224739758086),(1107,77378263046846124922241169),(1108,2147688453),(1109,1148541614803255456),(1110,84122639171612),(1111,46733271146521),(1112,8301971678658546483336),(1113,1098977826827378841),(1114,6912786470),(1115,6912983113),(1116,8523849825),(1117,1153061708313116883),(1118,40134120775697),(1119,1007678),(1120,73752777013227379804979405),(1121,770099),(1122,507957),(1123,71334740735372763992096820),(1124,53331481591837),(1125,50583239565337),(1126,69827377725500),(1127,696390),(1128,1040469),(1129,140754601959494),(1130,141303955292256),(1131,562979093835259945),(1132,1148557009576755388),(1133,990909030104211609),(1134,141303955308668),(1135,9408979022453115945148),(1136,6308995163),(1137,140204712886453),(1138,1153058410315186389),(1140,141295700902008),(1141,1153058407294894249),(1142,9003074081740625051817),(1143,101712878960664),(1144,8523726942),(1145,1153060609606779061),(1146,101716972601368),(1147,9003024534998502449353),(1148,4612240021110173220910),(1149,689132662241525788),(1150,1157562008867946598),(1151,102266461036706),(1152,954868135906754644),(1153,309517956628949234728290336797),(1154,6198795141428650868776),(1155,7379386762146062336052),(1156,136905640345652),(1157,267426181646271479103239962668),(1158,101715093651496),(1159,9445881521099733000262),(1161,262470492037476332793191841836),(1162,9002970478057333629075),(1163,1824016129577287746),(1164,1153060607526084765),(1165,5192923329947298450621701312217233),(1166,990909030104375317),(1167,70125962606845551457730696),(1168,99516339658888),(1169,1148557009912398008),(1170,810736453881167924),(1171,954851641957023828),(1173,77380661141591754940874897),(1174,140204444647608),(1175,1153045210403151953),(1176,1148557008301629628),(1177,238715522013962260),(1178,1044934630963486856),(1179,1044959372659728548),(1180,60480052543535),(1181,117112082866324),(1182,7416419867933875028113),(1184,136905708339384),(1185,1157562007659987028),(1186,7416419867934143488133),(1187,6913015855),(1188,9445881522749001547998),(1189,53331213451272),(1191,262470492258846274375257702404),(1192,102266460979345),(1194,9002970490152766119957),(1195,4026966052),(1196,69825498595398),(1197,69825498578969),(1198,9335151507164628623561),(1199,1013431426018943123),(1200,4161183782),(1201,1098979476296319149),(1202,77379554345954532427841693),(1203,69827377856604),(1204,73753035303663852841246770),(1205,53332018634781),(1206,69825901010985),(1207,1139547610023633080),(1208,140754200477865),(1209,8486204919017993150497),(1210,140204444156073),(1211,1148555905367113890),(1212,8523620422),(1213,9445746397716005101769),(1214,53331213230105),(1215,65894131933376791251583111),(1216,139104932921528),(1217,69825498677280),(1218,1013429776953188487),(1219,572024227046481959),(1220,990909029164490905),(1221,436889300727308313),(1223,9445854497297710776360),(1225,139103254290528),(1226,77379554318928536617107613),(1227,68725651431484),(1229,9002839869819446468756),(1230,16912310364),(1231,756683907134595081),(1232,1044959372659425413),(1233,8523669545),(1234,103915996545052),(1236,1630305),(1238,9445881522749001547966),(1239,1153061707238465574),(1240,7382736973),(1241,434214),(1243,959382182505652377),(1244,563000534983155732),(1245,1144024264971395153),(1247,562979093835128857),(1248,68723033743385),(1249,1108016365787996386),(1250,120960574455941),(1251,1098999269653364937),(1252,959370086870941849),(1253,604181237950603217833564741682),(1254,139100301500468),(1255,1121531562716471480),(1257,628929156448322688293152292880),(1258,252563948965760251819355848708),(1259,1040481),(1261,68727664451629),(1262,7416419872882147139732),(1263,1121531562716209305),(1264,959367887847833733),(1265,14647043596335274147844),(1267,1139534415078695060),(1268,8560226109437798293637),(1269,252559716987521837668862337028),(1270,68725181423645),(1272,328789163828887577),(1273,140754200109240),(1274,8523669577),(1275,7382818886),(1276,110621361560689984511000617),(1277,16980582581),(1278,1035926878865449012),(1279,1148557008704381135),(1280,68725987065885),(1281,9408956494009484279928),(1282,69827176489054),(1285,66497856833787026402869393),(1286,631419243840446821342454792354),(1287,77380070854788595892617360),(1288,1139534415078654100),(1289,900799093062967305),(1290,103915996954748),(1292,1148557008704086178),(1294,7859141737249454235781),(1295,144296838723706290206013813650359027146756),(1296,134702254981172),(1297,60480052314153),(1298,69825901150249),(1299,8560325188629600206982),(1300,73751264213560904599675013),(1301,1040509),(1302,9445746392767196111008),(1303,9445872500153832251552),(1304,140754468937909),(1305,1144051210187161672),(1306,69827377872990),(1308,9076870067985173766183),(1310,70126183868677649702387846),(1312,40136737955848),(1313,9076843046387409543207),(1314,846777897163235461),(1316,1035944471051493460),(1317,9076843046387410083975),(1318,7859263343234412232836),(1319,69827377815646),(1320,68009936513062992759390348),(1321,77380661366797577248817318),(1322,1022420481855627428),(1323,1368114),(1324,77380661335254237378371750),(1325,1022418282630906004),(1326,77380661420849018577494191),(1327,9445872500153832145056),(1328,360328106927792145),(1329,1153022670414536765),(1330,184665178854596613),(1331,6912884809),(1332,56629010014249),(1333,1237125),(1334,69826236964912),(1336,684626311486185496),(1337,563003285439946777),(1338,954842291477291049),(1339,900799095143538729),(1341,1116971880478416921),(1342,77078356169914583492591688),(1343,77378041649884595097936025),(1344,9002970490149545255045),(1347,69827377872958),(1349,66498779207020608142491780),(1350,59378527240209),(1351,22542404493329),(1352,9445881484811152253088),(1353,6912811046),(1354,1826886),(1355,7047444454062500708488),(1356,262474119257666047147497807878),(1357,9445881522749001416894),(1358,74357719601440902302277839),(1359,2150190453584585906418744278794244),(1360,15053020599039849799746),(1362,103912238186579),(1363,756690505815097377),(1364,139648177971224),(1365,73735),(1368,65894242622850078675615876),(1370,56631426072617),(1371,7674777890300112208007),(1372,1139527817807437981),(1374,990909030104211589),(1376,119861063303365),(1377,3355779079),(1378,1144034165945630846),(1379,1148557009710989502),(1380,15905701968),(1381,53332488593440),(1383,22542136057863),(1384,876624),(1385,40134926139417),(1386,69826236964944),(1387,544759510679549847462585974924),(1388,16912310332),(1389,37480611392548597034950684),(1390,37782916774036839080493084),(1391,9003002017000364408885),(1392,8389484636),(1393,68725651243067),(1394,68725651234845),(1395,69827176046639),(1396,68725986992195),(1397,1148557009576886460),(1398,56629546958889),(1399,401455),(1400,27491079413798),(1403,1842010734930739204),(1407,113263121064079),(1408,134702322122836),(1409,360328107062009881),(1411,436892599463755784),(1414,140204712648866),(1415,40134322102279),(1416,76170185763930494244798588),(1419,117111478722707),(1420,1148557009576755357),(1422,507963),(1423,14647097636780345917465),(1424,122408425186410819356295234),(1425,110621361560689984376537134),(1426,563003286044188704),(1427,1148554810553540809),(1429,9261364504478491115668),(1431,828761848245624980),(1433,7859209291242790887558),(1437,66498484090639526938181777),(1438,110621361574187586971574311),(1439,6912622599),(1440,2150190453584585924434242635448324),(1442,53331683303456),(1443,6198808653876867432469),(1444,53332622934089),(1445,9445881507353221210272),(1446,1148554810553540792),(1447,262463237744567271133242507268),(1449,563003286043754525),(1450,1148557009711120574),(1451,53332622778400),(1453,17114800312),(1455,63778253305456582278062212),(1456,136905708085432),(1457,99517748977817),(1458,6510313504),(1460,56631426146377),(1461,135805256892580),(1463,6510313552),(1465,17614238568165740544017971682778382365),(1466,1837535725022232626),(1469,120960574890132),(1471,140204712829085),(1472,1148557005348339736),(1473,851279296895164548),(1474,262471701406026817889215463428),(1475,108308405493768),(1476,9445881505702812721327),(1479,936859236700815369),(1480,9224480056519031406770),(1481,436899746758762521),(1482,29139205857305),(1483,53329870954521),(1484,140754200477897),(1485,6510157891),(1486,67),(1487,6510329873),(1488,6510313501),(1489,120960574963860),(1491,990909029500035205),(1492,9445881514501254799550),(1493,8560239617486827618436),(1495,136354475212895),(1496,7416419872881677353108),(1497,1153060609606721693),(1498,103366241099924),(1500,77380587633871626173907101),(1501,17114833069),(1503,1062977069704093860),(1504,1139534415078768788),(1505,140754199969961),(1506,17181909161),(1507,1946361876),(1508,1013411081497002132),(1509,53328260309012),(1510,53332018634777),(1512,9187325324955051303060),(1513,1153060607593390268),(1514,1153060607928934588),(1515,1121499673456427156),(1517,136904768757913),(1520,17181909223),(1521,9445746397716005126301),(1522,1013427027905642644),(1523,1148554810553598177),(1524,139104933036185),(1527,122608030015634),(1528,74959046177398833338679416),(1530,88517196365916),(1531,9187383869000824160409),(1532,8560329692229227577479),(1533,91),(1534,1153058408100176025),(1536,1013427027636887700),(1537,68723033743380),(1538,69827377815614),(1539,66498779337645340180627590),(1540,8302025724603659403412),(1541,990909029500231833),(1542,1098999269652856979),(1543,574459795051856895719146324103),(1544,16913375373),(1545,117111478452371),(1546,140754200109237),(1547,1153061706366836926),(1548,702645111263838300),(1549,1153060607123661005),(1550,1153045214564843673),(1551,2150187981331801415933833607741446),(1552,138554371571901),(1553,311994441502579288907440308268),(1555,1153058410315186357),(1556,77379554490085665703985309),(1557,122602056712224),(1558,238718270792957957),(1559,9408852910117267865652),(1561,117111478493331),(1565,7859141737249454194841),(1567,990909029500100741),(1568,770086),(1569,981901280825409620),(1570,815235655193903188),(1572,12550840489),(1573,9408911461862038323398),(1574,15034212557),(1575,314468809833471633322033012780),(1577,563017028798586950),(1578,5756068777312087449624),(1581,770110),(1582,6510215200),(1583,3557007385),(1584,170161456337575601869779096912309474443270),(1585,563017029805056045),(1586,53332622778385),(1587,123160269398222),(1588,563000534513369133),(1590,5503336455),(1591,6510215193),(1592,6510157849),(1593,794709),(1594,1826898),(1595,77078245480481979341594706),(1596,6509764628),(1597,9002961468658854166676),(1598,1044952225699930276),(1599,9408979022453518598306),(1600,6912786473),(1602,9445746380121402900633),(1603,9408961008055076266168),(1604,9187523500931043066009),(1605,69827377872993),(1606,140204444549301),(1607,626472621138436791010299486233),(1608,563003286044188745),(1609,16039903312),(1611,990909030104375444),(1612,6510313497),(1613,140204444549333),(1614,1121517267790217417),(1615,17114800281),(1618,53332018831392),(1619,4219253766397522438099373705625745),(1620,1153045214430617760),(1622,136905707946153),(1623,69825498677328),(1624,120960574963913),(1625,6912811049),(1626,6912622633),(1627,40134926082068),(1629,573459),(1630,6912811027),(1631,4094124070),(1632,604181237950323938582917095494),(1633,66498779238544706290983045),(1634,127007888842916),(1635,311315),(1636,67405252188283597323616392),(1637,127007888842789),(1638,5369077797),(1639,1013411081496985736),(1640,436899746289025041),(1642,53332622778397),(1643,6510157856),(1644,9297861653862831333392),(1645,127),(1647,9335169515514951745656),(1648,860289795288826018),(1649,573502),(1650,314468810017930061361778638892),(1651,9445588750835305939089),(1652,1022438075987951764),(1653,53332622811168),(1654,252559716987521837668862312452),(1658,1112523263144796361),(1659,178283314408939000453610389508),(1661,60479649685552),(1662,136905774579814),(1664,262470492037476332790507159556),(1666,4949373464363045048728027246149656),(1667,14831853593),(1670,7382818854),(1671,7382818857),(1672,1564725),(1673,69825901010991),(1674,1139534415614607388),(1675,954848886466486293),(1676,8744747577974843482260),(1677,2150173130585465956269840052797468),(1678,163426221028544491710826299398),(1679,905323041642455173),(1681,2150190453584401461496005454520324),(1682,69827176529999),(1684,14610298741271156064322),(1685,1067476821644779680),(1686,459396301734486036),(1687,990909029500002437),(1688,8117526773515532419205),(1689,1319612968828518444),(1691,1112492474403037348),(1694,139654620708917),(1696,32040297801484556246286402),(1697,53332488618001),(1698,1826901),(1699,53332488224785),(1700,53332488167441),(1701,139653009899573),(1702,1677860872),(1703,328789163828871193),(1704,959381083329708168),(1707,76473561115164140348129437),(1708,69827377856572),(1710,262460819708447090340190633988),(1711,59378795880496),(1712,810742502202318997),(1713,8117526758118811828276),(1714,17614096554156082120614521895129235460),(1715,120960574849045),(1717,9445881522749001293986),(1718,6912983081),(1719,262474118261451777580300820486),(1721,109962437910622),(1722,9150485859658302169097),(1724,140204444393673),(1728,1153045214430617753),(1729,1153061707440578735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dec0e0c5250ee9 0x2b9439a41fb8fca 0x7a40fd88a502d2 0x82c06d8aef0522) (w 0x223409a8133041e 0x205c03d8895109a 0x17ac35941fb838e 0x47c5bd420b8642)) (q (w 0x1dc40c887e50382 0x17a469484828383 0x1d9c30586230c4e 0x10643a987510f06) (w 0x13340f582070896 0x1c4c2508cc704ce 0x1a403081010c2e 0x106624b893a80c3))) (q (q (w 0x106426683c31aa1 0x141464c4419891e 0x36c030841910f2 0x7ec02e81c10262) (w 0x2a3c3d780cd07c6 0x1cec40b8771056a 0x22540e3884d111a 0x18602b886d00f6)) (q (w 0x1e3a066c50519a1 0x1840e380db0586 0x7ee12a80368383 0x12fc29283110fc9) (w 0x1294421882d0cce 0x22540e3804b024e 0x5240d982ef00f6 0x1652188c1b305de)))) (q (q (q (w 0x21b40e3831101b6 0xc4603087cb00ae 0x1cf418e83171add 0x255c46288b71882) (w 0x8044468547054a 0x44c4ee885f038e 0x1a9c3f281a705de 0x1ec44a81d5105a)) (q (w 0x15c436831110f2 0x26ea188c0610f96 0x13b40ae856d1866 0x94c451818109ca) (w 0x1cfc0f087e5045e 0x1ec44a82b50d4e 0x123e50087e48833 0x106441682e50291))) (q (q (w 0xc4403087cb0a8e 0x332259c05710da 0x12cc43c40cd8342 0x2b0c23986a28967) (w 0x20b435383b1054a 0x74017814505ca 0x1843e581c70966 0x1ec44a8311102e)) (q (w 0x51602b887910da 0x1e3c08986a70fc9 0x15c436807b112a 0x1062239c0610f96) (w 0xc4403087cb0a8e 0x29ac02b886d08e6 0xcdc37c838a8833 0xb741a5848f05ca))))) (q (q (q (q (w 0x106441685471186 0x225403087cb0ce6 0x51402b886d00f6 0x2d4a0a2c87908e6) (w 0x69c3f284198a8e 0x225443c8145031e 0x1f2c02b886d00f6 0xa64653414580c2)) (q (w 0x145404e8ac50d2a 0x1e045458c330a42 0x94c3b08337005e 0xb944e48ccf0096) (w 0xc443ff882d0f1e 0x1f2c0a281b310da 0x29443f2447380c2 0x7841298957063e))) (q (q (w 0x6cc03d8895038e 0xb1a259c2b50e7e 0xf429287e5063e 0xb1e03d88950966) (w 0x44c3f2831f0381 0xc440a28473058e 0x1ec44a80610f96 0xeba02bc86d00ae)) (q (w 0xedc2e34061883e 0x70628e84be828b 0x1602119c1130465 0xce461042c78a4a) (w 0x163c67e89c28623 0x2443a782b2875f 0xc452643b78012 0x8cc025814f097e)))) (q (q (q (w 0x15d2018c1a90a4a 0x14da0d4c4fd0b76 0x133a20fc4090826 0x2f92239cc411486) (w 0x12243fc44b38776 0xed420d44e5891a 0x191c322865b11ee 0x43e08781468b2b)) (q (w 0x1b6a05bc283016d 0x271c40e4283941e 0x20043fc8cb309ce 0x2c344b8845508c6) (w 0x1fa433988c70be2 0x208c33686c51212 0x115641586e517c2 0x1fa422a8d6b0255))) (q (q (w 0x17cc41586e50cda 0x24091412b8286 0x50e5f088228247 0x1e6a22aca2b0255) (w 0x6cc0da87b700de 0x16ee0ca88fa89cf 0x171e510892d1051 0x2e6440e8cb30285)) (q (w 0xbc440086ed0cda 0xb620a1c8290b8e 0x2a4453f45c78556 0xa443144617834e) (w 0x1a562a2889c8c3f 0x20a2353c6f717c1 0x50e0a1882d08aa 0x115633388c10ff1)))))) (q (q (q (q (q (w 0x1c0205bc467016d 0x15d2233c06b00c6 0x2dbc41046f9832a 0x11a43fc84850e77) (w 0x1cea3a7c42f09da 0x13b4234874f0a2a 0x1c94112474f8be6 0x17ca3a9c2df05ba)) (q (w 0x1d9e21787f90a2a 0x78c2c782c50d61 0x20041498073041a 0x28ac41642c58ce6) (w 0x116c2c785c31896 0x12243cd82c508ae 0x20ac3b3845b08ae 0xb163a7881d139a))) (q (q (w 0x13b43a7c46916dd 0x177a162c2c51042 0x20044868a67154a 0xfbc03880730f6e) (w 0x12143cd881d1096 0x15f428a87f909ca 0x13b423487e90af6 0x20ac000881f085e)) (q (w 0x1cec1628823139a 0x33922efc4ed08d2 0x28142f48627051a 0x13944fe8ae50f36) (w 0x208429285150fa2 0x23344b38247195e 0x207c2ef882d0d12 0x20ac16288230002)))) (q (q (q (w 0x11a44128819139a 0x19b45cc428d89da 0xed4328841a858b 0xa340a1441b9276) (w 0x4ac4e68828851b 0x2445af45df8d42 0x1d9e083878c8e77 0xbec35585dd1469)) (q (w 0x1776344889d119a 0x1dc6177892501a5 0x34a12cc2590159 0x69c069477585de) (w 0x20aa3bbc2ef0fa2 0x1dd40c785df0832 0x20aa20cc7770ee2 0x1dd60668771939a))) (q (q (w 0x53a3bbc8fb13b9 0xbbc3e881a7115a 0x19dc40e47818106 0x441580cd103e) (w 0x87c14f879b139a 0x106404182ef0286 0x1da20cc5c30f02 0x4a4100877508f6)) (q (w 0x50c20c88230f02 0x27742dd8b648833 0x20ac2828419103a 0x1e0417789cd0002) (w 0xa342c144198286 0x125c22a45bb8b0e 0x14ec2ae855f0996 0x28ac41686ef0b76))))) (q (q (q (q (w 0x44158821103e 0x10660a189cd0832 0x273441585051a8d 0x24940c787810286) (w 0x106620c81b10f36 0x1156252810b192d 0x1c423bac1171501 0x1bbc2dd4711822e)) (q (w 0x50e33981428f03 0x1fe23c3c19f0ae1 0x44091478f8a42 0xfbc03083ec8247) (w 0x1e4634e828080c3 0x2d123d9c65d0975 0x14543c7446b88d6 0x1f3606a817a8f1f))) (q (q (w 0x21ea30ac0ef0c29 0x210407186b3167e 0x11e23f4c31f054a 0x9346704479888a) (w 0x1d042204305860a 0x212403d88328883 0x167c4d0839c8e83 0xe740ef801a873b)) (q (w 0x14b4360439d8cd2 0x18341c980148d83 0x42408d801a8727 0x46e00087bc8213) (w 0x16623f5c0011011 0x21a23f7c6671582 0x13d40b247f58002 0x45c208449b8936)))) (q (q (q (w 0x14840c44411820e 0x4343dc44f58a2a 0x299456787008f73 0xebe2df83ae8fef) (w 0x77c16982b10035 0x100a3fcc2cf0cd2 0x3436344038c6a 0x1ffe3338b908c6b)) (q (w 0x213616e822505bd 0x219e28a85211061 0x360a293c5230a4d 0x169410d48ad8dde) (w 0xebe2d283ae8437 0x102a463c66b1229 0x4643dc440b8aba 0x239e330895c8f73))) (q (q (w 0x1312484c52112f5 0x1bc42c844c58de2 0x19de2e786768b23 0x1b02185c6690615) (w 0x14cc19946c18cc6 0x24462958d568667 0xc9a27bc66b09ed 0xf1416043278cee)) (q (w 0xe661cc884e8583 0x3062154c0df0551 0x199c22946778a8e 0x213e0388d4c88a7) (w 0xc92358c2010d61 0x1bbc5f149158136 0x24fe007801a9253 0x25364138d410c6d))))))) (q (q (q (q (q (q (w 0xc746ac824512ad 0x14442878966848b 0x1dac20386890bae 0x135435745118e5a) (w 0x4404f472d8d16 0x2bc4104409f8016 0xbf417d82dc92a7 0x21bc659885285fb)) (q (w 0x5fe053817e92bb 0x20745fe800110a1 0x42c606497b8dee 0x403d8862931b) (w 0x4e21280129323 0x111e22484471469 0x1126240819b18b9 0x1f8a4ccc7130201))) (q (q (w 0x202210dc7d70436 0x16c24d3c81500f6 0xaf22d8c26704de 0x26ae15282dd14c6) (w 0x161a176c2ed0cfd 0x299a33fc583085e 0x23545e149b58932 0x205417888150aca)) (q (w 0x26f630789769377 0x2e62048c091021d 0x26ea087c66d0dd6 0x305409549c39966) (w 0x159446a82df054a 0x270c42e89bb03d6 0x26ee49d886a8257 0x22042b288d517c1)))) (q (q (q (w 0x14945d3412b8256 0x4460983de9387 0xc2c18882d687bf 0x3ac3bc882b03be) (w 0x194403c87e307ae 0x24ec28a85250caa 0x36c5bd84b307be 0x1e6000886b0cce)) (q (w 0xf7e25185151961 0xffc2e78c811029 0x21ac1ef80bd076a 0x17409949c78002) (w 0xf0c2d28079138e 0xb8429d84aa80f3 0x7ac68685fb1882 0x173c40a89a3112a))) (q (q (w 0xed41ef80bd07ea 0x1e6000886b00f2 0x75c62488ff0431 0x16a447840bd85c6) (w 0x23c62a384ca8957 0x21724e3c5451ad9 0x276644089d189c2 0x333a4bac2f112e9)) (q (w 0x443588430ebe 0x443581d505d2 0x2145ab885c85d3 0x30cc04e475f8a8e) (w 0x21ac4f0875f0ef2 0x52c5e488770002 0x1d7e0a481b1031e 0x13b4042847d0add))))) (q (q (q (q (w 0xac43ba88db0ef2 0x6c42a3875f0caa 0x21ac0a4814b031e 0x2f2443b80011602) (w 0x44dd475f85d2 0xed439384bc9377 0x1d7c2a3813d1376 0x6cc43b800110d6)) (q (w 0x236c276856e8e4f 0x1c9c23e84cb092e 0x6cc0d888770a8e 0x11f6000886b031e) (w 0x2b0424480b50189 0x151c66a456f8a2a 0xa6401b856f10ee 0x1de404e8a8b0cae))) (q (q (w 0x2c043fe86e11452 0x2174174875f0fc6 0x272419a8a150096 0x11f40a7800110d6) (w 0x5dc0258778806f 0x21ac23e8037162e 0x1a3c1d840378002 0x301c6b0417792ae)) (q (w 0x30fc3bc42e9992e 0x95c21d82e9094a 0x33141da85990eaa 0xf64000886b0cce) (w 0x1322174c58f0ffa 0x11f62c78cc5076a 0x11f2264c00110d5 0xba4264847d8cce)))) (q (q (q (w 0xecc07d85988adf 0x21ac1da84b481f7 0xba42b786690002 0x34a41f342e98b1e) (w 0xece0808701068e 0xf9e251851511b5 0x12c37088b3006d 0xb9433581190292)) (q (w 0xb9408c875e896b 0x46449080368adf 0x12d42b7813d027e 0x1dd40178c7a806f) (w 0x2caa017c66b0232 0xdc264413d8c76 0x4fe2a5875a806f 0x1b9a1fec3d707f9))) (q (q (w 0x150c29e84071542 0x58c2ee43198632 0x13c42a78571119a 0x12046a141638a8a) (w 0x330428288fa896b 0x24943c0454b8ada 0x6c449e454f9042 0x34402c801a8adf)) (q (w 0x16b22eec14d128a 0x2c1a0f3c60103ce 0xef425e45ad878a 0x1ecc01c8c7c877b) (w 0x1b9e3198ab48073 0x102447b86431755 0x33141da85c10eaa 0x2082321c6670b1e)))))) (q (q (q (q (q (w 0x11f432183c30d86 0x50c41485f3139a 0x1c9e2828b928c87 0x1d7e3db88fb0301) (w 0xe5a3c0c9fd1915 0x108c35548b39152 0x1d9a211c5010ada 0x22ca06bcbb101ae)) (q (w 0x151c0cc86c30e26 0x22ce2528c968ecf 0x1f7a46dc2871a9d 0x1c7438081e900ca) (w 0xa410740659032 0x17ac30f49258046 0x18741e4860a8c3f 0x34a43ab87490f06))) (q (q (w 0x32fa305c5430a7a 0x1d5c36b8783167a 0x152c3db46d79226 0x13c436b83c51316) (w 0x994305856d09da 0x206441286290c42 0x11ec30f86670952 0x1b4389877e84cb)) (q (w 0x16b42a1861d1556 0x2e0c3af454b878a 0x9c2d081330e7e 0x212c4a5858f074a) (w 0x19430e801d00da 0x14143ad87d10e92 0x15b40c784ed09e2 0xf8c412871316ae)))) (q (q (q (w 0x2064400847b0a96 0x33ec13782e0803b 0x3942eb828b03ca 0x1d2430e84c70736) (w 0x152c00e853d1a52 0x206441282650bce 0x11ec33388010952 0x742808b6e803b)) (q (w 0x151c620401d88f6 0x170423e406583d6 0xf0c032882301cb 0x200400e881d0d42) (w 0xe6e2e0864284cb 0x20741328c811046 0x20842f98801003a 0x9961cd8780803b))) (q (q (w 0x11ec301861f189d 0x22742118265103a 0x1a242a28c8b02c6 0x208440c8825003a) (w 0x762ef882b1002 0x20842ef88b91055 0x11bc2a1856c82c7 0xe6e1e284ce84cb)) (q (w 0x1724338858f08e5 0xf141e7881d1046 0x20b400e8543099e 0x8920b1c82102c6) (w 0x108c3ab87290ece 0x132c023862d093e 0x20946208c5b099e 0x58c00e82011032))))) (q (q (q (q (w 0x273441588210f6e 0x20842a381431052 0x1ddc66b881c844b 0x74100890d034e) (w 0x89427e85050fa2 0x20a44e6882b1042 0x230c42644738286 0x1d5c394801d0402)) (q (w 0x13c428084730ad2 0x20a44e6882b1042 0x20640b188250286 0x15a426783cb0792) (w 0x27720b1c82108e6 0x74100881d121a 0x208427e850511f6 0x50c41489cd1056))) (q (q (w 0x58c239818f044a 0x58c186882082c7 0x151c5fa80d0861b 0x26c2f980d7024e) (w 0x243420c830d103a 0x804410822502c6 0x14ec62d401d803a 0x3e46c080ae81a3)) (q (w 0x72057c01d0dde 0x10b405740d7985e 0xa34000881f097a 0x2be14680ae82c7) (w 0x316c492834d05b1 0x2984149820d0c3e 0x14ec400871300e6 0x20743cd854f0832)))) (q (q (q (w 0x1e34057848b091a 0x20940b18107022e 0x440f85651032 0x20a44e6882b003a) (w 0x16ea057c4690286 0x1bbc0da84e50aba 0x36c6b14163803a 0x65c09a813100e2)) (q (w 0x440f81630f36 0x1c605787b7051a 0xd4c555839719d9 0x31042678bfb0e26) (w 0x107406881351152 0x139c29d80d70f6e 0x22ac2bf818f0366 0x1bbc0388819104a))) (q (q (w 0x22fc35540af803a 0x1cd420383530bd2 0x37455585a3068e 0x4c409a88a917f6) (w 0x2b9410587b7031e 0x157c3e8854f0b0e 0x13b43c785250886 0x209403886ef015e)) (q (w 0x440f85651032 0x20a44e6882b003a 0x1e4200ec82d0286 0x1dc441440718826) (w 0x28ac00e40af8286 0x4145eb401d815e 0x10cc05640af8562 0xc1413f8a97018e)))))))) (q (q (q (q (q (q (q (w 0x254a056c761066a 0x2d2c41c40d183ca 0x50e51780d78816 0x3e20b1c34d143d) (w 0x1d8400e42258aba 0xc36624801c851b 0x1b8a19cc3390039 0x4f42fd88950c92)) (q (w 0x14ec0b586d105aa 0x22dc1e480db0696 0x220409986cd14ce 0x173c2e1805d10ba) (w 0x75c17180bd042e 0x1f243fe8c4911fe 0x7d43bc416b806e 0xb5450e8a15021a))) (q (q (w 0x78c16f82a305a2 0xb8c03d866b02d6 0x434588416b83ae 0xdc5e387c88833) (w 0x11ce06d811f0fc6 0x17454b80350159 0x1ff403781350f5a 0x6441b28a15066e)) (q (w 0xb5401b87c9134a 0x11cc40a866b05a6 0x170417440ad913e 0xd96032887685d3) (w 0xd94174c2e91101 0x21dc0cf8ad310ba 0xd9601b87c9102a 0xdc3e4807905d1)))) (q (q (q (w 0x18443e4407986ca 0x205403c885d006e 0xba654787ac80f3 0x1f243fe838712a2) (w 0x6ac1744365806e 0xb3c15781c706ca 0x26943f1811f05a6 0x205433580ad00f2)) (q (w 0x40203cc0370f92 0xa741c640ad8f8a 0x1a7436e42e9866a 0x100c56143658ce2) (w 0x11ce4e388948807 0x27aa23ec4ff10d5 0x14841de44c786a6 0xab615685c6877b))) (q (q (w 0x13964058a731011 0x9c2273ccdb10d9 0x9a430481ef0ec6 0xc5c420454386aa) (w 0x153e18b8ae28a97 0x15fe0d785250b05 0xb7417e826715b5 0x99c54f45bb85be)) (q (w 0x171e15288c505be 0x2440a380850035 0x9b6290826c8123 0x3b60cf80ed0261) (w 0x1114022876702e9 0x1504361857319d6 0x66445481350a8e 0x5d6000886c808b))))) (q (q (q (q (w 0x218a222c0010fad 0x19bc0bc45738002 0x5ac03c45df8676 0x14143eb40798992) (w 0x158c695416b89fa 0x17ce3798c268ac7 0x3472304c0ef1ac9 0x21da305c2bd01be)) (q (w 0x15741b246118256 0x19be4c6801a8c87 0xc62368c48d0b11 0x14cc62146d7868e) (w 0x171442e47298a3e 0xac408682d68e93 0x21b402b8cc48ebf 0x14f42fb47618002))) (q (q (w 0x166c2fd8ac88bef 0x15c2c785bf075e 0x11ec000886d0cba 0x1a9c43c876110be) (w 0x47c1738b2e875f 0xf2c26745bf803a 0x1d86278856c8d4f 0x2e7416e82ad05c1)) (q (w 0x1dde3068ba88ee3 0x1d0a176c65f05d9 0x229a32fcb9d063a 0x2f82131c92b04c6) (w 0x7021d7c3af0dda 0x2f4400e41c18946 0x12144c2870e8e87 0x3c558470f8916)))) (q (q (q (w 0x10bc04084948ef3 0x31ea3bfc3f507f6 0xf655e8121007a 0x14643c0c015127d) (w 0x1e0228cc52912be 0x6b436847818032 0x1e0e1e18a528da3 0x1de229ec53d0ec1)) (q (w 0x180c2eb4779802a 0x147c29987808c07 0x146c29687808a3f 0x14ce34881348a37) (w 0x4c2348c48b0f01 0x129400d478d831e 0x2e742698cb68f1f 0xebe66d83ae89a7))) (q (q (w 0x32a43c8c55d0f01 0x1e423cdc6d10b06 0x6d42c48583091a 0xc7426f86ac8f6f) (w 0xa9446b84d289bf 0x70c5a5851889a7 0xbac00e41c38dd6 0x175637885d485d7)) (q (w 0x1c3a378c5251319 0xf7c65883ff094a 0x26141fe47d1876a 0x28ac26443fd8f02) (w 0x205a3fecbc50de6 0xefa400c80b17ce 0x1cec4ef8a270012 0x172c1d780c30c8e)))))) (q (q (q (q (q (w 0x1b42004cc33076a 0x14c45d340c38a52 0xb9c41e801c877f 0x1b4619b801c8a53) (w 0x27ca40cc2e70039 0x3c4698481d91de 0x1bdc29489f2903f 0x14a42e588008a53)) (q (w 0x1c2294c65d0aca 0x1c61d7866d0aba 0xd7a400ccdb102d 0x213c3cc48219ad6) (w 0x1f3c0d785250f36 0x7441088151382 0x1c417988ef05ce 0x201c400866d169a))) (q (q (w 0x19cc3f3865d0a52 0x202a038c7eb0dee 0x1d62294c0710332 0x24840888a450096) (w 0x1c440580af154e 0xcdc55340af831e 0x2be038880b015e 0x1e6437682990c2d)) (q (w 0x1e5c515819b102e 0x744f687cf0fce 0x1ed4038880b015e 0x2be339852911de) (w 0x205a3acc6ed1255 0x66c3cc87590376 0x63c29488ef015e 0xebc40686730fce)))) (q (q (q (w 0x205a057c0711016 0x202c27e8b5b1306 0x2e62057c0af00e2 0x139400e419b8dda) (w 0x12a405788ef05ce 0x263a057c0710ce6 0x1c4405857508f6 0x3402272c66d0dda)) (q (w 0x9406f88a1046e 0x203c40182bb057a 0x14a615283af101a 0x1aa418e83171215) (w 0x13c41d7880d1006 0x201c294847b0a02 0x139428084f10b96 0x19cc47780711016))) (q (q (w 0x7433686ed0cf6 0x202432e892d05ce 0x24b44778199015e 0x1974038880b0ce6) (w 0x2032057c0af1012 0x1c440583af0376 0x1f3a057c0af102e 0x24b45bf88ef172e)) (q (w 0x2034270898e85cf 0x205432c8cf5075e 0xebc40684e1100e 0x14a62a2878689cb) (w 0x13b429887cf103a 0x19cc270880709ca 0x203437980711016 0x2bc40a87eb075e))))) (q (q (q (q (w 0x1394173881689cb 0x1bcc518801d0fd6 0x202c05788150cb2 0x204a038c67300e2) (w 0x3472057c07100f6 0x210431680e318da 0xa9418f8c690d5e 0x14145d042e78a0a)) (q (w 0x1fac057881509cb 0x1e1e5bf87ea8cf7 0xc4c19b88af0039 0xd5e1ab88c4866f) (w 0x200c4038d7303e5 0x44c49d41f3901e 0xf8c02287b51003 0x125c1a9842303e6))) (q (q (w 0x133c62082dd0c5a 0x230c39e84cb0bee 0x31cc2a388090e26 0x7ce3c38815101e) (w 0x1f3a166caef0599 0x7ce40b867b03e6 0x4ca022c7130089 0x161a33dc06b01de)) (q (w 0x6bc40b87878dde 0x22aa406c1f31016 0x205c406855f0a32 0x20360f9880b035e) (w 0x2024119884f0f69 0x10b40008799100e 0x15dc0c4879b0916 0x205c377855d0abe)))) (q (q (q (w 0x15de0f9880b035e 0x20761e5826106a1 0x202c40b86ef0afd 0x1fac406857703e6) (w 0x157c27a88aa8aef 0x202c0008809102e 0x205c377858703e6 0x1f3a3f5c1f31016)) (q (w 0x1cd2406c577178e 0xaac1308043114a 0xb74098813505c2 0xd2c363823b0322) (w 0x10e3f3880f1006 0x624245884f100d 0x160c3db855d0f32 0x1bbc0218c1709ea))) (q (q (w 0x15dc3e781f31016 0x440487eb08d2 0xf7c0c44261902e 0x62427a82248f33) (w 0x202c40b848b090a 0x300c48247e783e6 0x124c21684bd01b6 0x15dc3e784f50f6e)) (q (w 0x205c05788150dde 0x1ed43f381f31016 0x1fac000880904c2 0x1b3440e82e089eb) (w 0xd2c572820b19c6 0x13d46c08c1709da 0x9843da87e7100e 0x440480af102a))))))) (q (q (q (q (q (q (w 0x1bbc40787eb08d2 0x1f3c40b81f31016 0x10c60b40af8aee 0x1ed42bb87cf0dde) (w 0x202c05784690366 0x4da021c81703e6 0x124c4cf842d1ace 0x122c3cc4261900e)) (q (w 0x6d40c7804304c2 0x2bc2be81b30f6a 0x2032021c1f31016 0x10c4048261968e) (w 0x2bc0d987b50aee 0x982021c1f31016 0x2bc0d987b50aee 0x22ea130c1f31016))) (q (q (w 0x6241fb857908c2 0xf7c1da8b7b1276 0xa1406d805d04da 0x1bbc404818f0262) (w 0x6cc3da85770f9e 0x10c0f9880b015e 0xa12021c81704c2 0x1f3c0218807133e)) (q (w 0x6d40d987b50aee 0x10e0f9880b015e 0x60c223849b1225 0x15b4211824706b2) (w 0x259c44e86af0ae2 0x153444584fd0d12 0x60e47a801c815f 0x10a0c4c0db1805)))) (q (q (q (w 0x269c40940439456 0x7ce02184a900e2 0x269a130c52f1985 0x151c02243598002) (w 0x108e1da8452808b 0x72038c0711025 0x1bac176411f823e 0x14bc1dd84bc888f)) (q (w 0x72245c11308a7 0xac400e41118222 0xef608b83bc8563 0x126e444807b10c9) (w 0x2d5c67d818f0ec9 0x26b454d85fb0a76 0x19c43f88a190dd2 0x15363f88b0c89eb))) (q (q (w 0x190c2938bd30f01 0x153423184f51326 0x1fc43748a190ce2 0x1ec273800100f6) (w 0xb9400e44f58002 0x4c23a83f085cb 0x9a613482708a9b 0x72138c3410039)) (q (w 0xb4400e41d183a2 0xb5616a801c85a3 0x72169c2d30039 0xcd400e43298652) (w 0x46608c801c866b 0x7216bc2d70039 0x19a400e42cf859e 0x416082801c8683))))) (q (q (q (q (w 0x72086c10d0039 0x48400e4115822a 0xb26164801c8243 0x722bbc6650039) (w 0xb8c00e45798cd6 0xd2615a834885c7 0x72157c2af0039 0x75c00e432f865e)) (q (w 0x76e0ed801c83af 0x7820efc1df0039 0xd1400e41e1856a 0x15f649a801c868b) (w 0x7206cc2b501b1 0x26dc00e46658f3a 0xd0e1a1801c8cd3 0x72335c99b0039))) (q (q (w 0x295400e4765914e 0x1e7652d801c8f33 0x723dacab90039 0x1b8400e47b79516) (w 0x1f9e580801c8dc3 0x723f5cb170039 0x269400e480391c6 0x2026605801c900f)) (q (w 0x72406cbb50039 0x302400e480f97ae 0x2076479801c902f 0x72410cc450039) (w 0xad45d548239876 0x20a648c801c904b 0x72415cc890039 0x210c00e41d583aa)))) (q (q (q (w 0x20e6599801c905b 0x72421cc8d0039 0x341400e484b9a3e 0x222e5c0801c909b) (w 0x7244fcd370039 0x163400e487390e6 0x136e15a84da8b1b 0x72453cb630039)) (q (w 0x1c6400e4325864a 0xc8e191801c8e33 0x721f2c3e50039 0x3f400e443d887a) (w 0x230e4fd801c81fb 0x721dcc3b90039 0xad407b48e39462 0xcc6198801c81ef))) (q (q (w 0xd7a21fc2b5087d 0x13dc00e435f856a 0xc2e185801c89ef 0x17121cac3950039) (w 0xc0400e45c5856a 0x181e303801c8603 0x72073c0e70039 0xc4400e43a7874e)) (q (w 0x23ce15a8b828623 0x7232bc6570039 0xad439f48c7918e 0xe761ce801c8e7f) (w 0x72220c2b50881 0x42400e47b98f72 0x48e15a81228213 0x723fcc7f90039)))))) (q (q (q (q (q (w 0x2f400e43e787ce 0xde01b801c817b 0x39209ec13d0039 0xad401c40e5856a) (w 0xbe017801c8073 0x7203cc0790039 0x1d7c00e42e985d2 0x106620c801c8ebf)) (q (w 0x1d2247ac9150039 0xbb400e4749856a 0x98e131801c85db 0x7201ec03d0039) (w 0x258c00e45f38be6 0xad615a8422920b 0x218a00ec4470039 0x2402211c869075e))) (q (q (w 0xa4c107444799b6 0x78c37d859c9217 0x179c31383ef0c7a 0x1ac410683a5038e) (w 0x29044858a8d08fe 0xf8c339829300e6 0x28e41f7459d8402 0x14bc3c046fb841a)) (q (w 0x3bc616451d8a3a 0x14bc1da83ac921b 0xeb63238c9d0d42 0x186417d8ae70e2d) (w 0x2a1c6ac8d250c46 0xbee3448549146a 0xf9a30cc64b1221 0x1e0238bc4a315be)))) (q (q (q (w 0x245637a8a5f1952 0x1f1a173cb9d05cd 0x42114919821e 0x22444f387f49243) (w 0x234423410f821e 0x231433540818102 0x1b741a5836b0d8e 0x195432686470b0e)) (q (w 0xf7c0068c130e1e 0x106c333893b1406 0x1bbc136810f0d42 0x43e2428690811b) (w 0xcbe157832f05ad 0x17041fa83d90739 0x24ea20dc6570b1e 0x13c41c839d0ca2))) (q (q (w 0x13e32b83f507fe 0xfc2608c11036d 0x195c42381df0242 0x6de3ce859e8243) (w 0x73e2f58d33039d 0x7f2242c1b31095 0x16820fec58f0ce2 0x12f4328811711e6)) (q (w 0x45c4e2466b8976 0x48c016839e8d23 0x2dec252870f07ea 0xf7c65883b50fa2) (w 0xf2437382da805b 0x237a16dc1eb10a2 0x21b44ff85270aee 0x218c2e28cdb0672))))) (q (q (q (q (w 0x161c028803287eb 0x21409283fd02e2 0x41428b8275130a 0x1ea41c583431042) (w 0x21cc425843d1222 0x1fc42bb82e50672 0x1bd42b28927145e 0x28bc06b886d107a)) (q (w 0x13d442883f5124e 0x1bd421188630aca 0x2404374838880a3 0x336c4368bbb10da) (w 0xc3447f833905c6 0xdc437140d78fe2 0x192416a41258db2 0x179451141718c72))) (q (q (w 0x98a13acaed0696 0x8bc2ef43fd85ca 0xd601a80aa8bbf 0x2ae14c81b1070d) (w 0x9ae135826f12c1 0x1abc634868d0461 0xa2c135862684df 0x4f40b882828bcb)) (q (w 0x18e635b85f88507 0xe0a324c1a11a8d 0x97401f46b794d6 0x3c201fc1dd0b42) (w 0x289443f40f18d6e 0x7ac0bb87da83bb 0xa944d980d103d2 0x30a44ac886e83d3)))) (q (q (q (w 0x26cc0f481eb034e 0x15c24b8b9d10fa 0x12a42fc85a1038e 0x199c328803f09da) (w 0x224c4e3887483d3 0x7a43f6807b10fe 0x3c435b83c303e6 0xe7c5bd86470c9a)) (q (w 0xfdc22f83d70822 0xffc2e585c10812 0xed4619873b0d96 0x18e416b40f1801a) (w 0xfc07881df0616 0xf5c208839f16f6 0x194432a86670812 0x30cc006873b07ee))) (q (q (w 0xb940a5403f876a 0xfc15980590232 0xed41fb83ff0b82 0x3c6619800d0e76) (w 0x319c36f8a2500ad 0x12a41c181f306d6 0x52e25b814b028e 0x52c3ed86b51101)) (q (w 0x8ac1f081c709da 0x148421d85a103c2 0xedc1e1852f0a5a 0xffc2e082b300b2) (w 0x3439d83b507ee 0xfc3bc866701e2 0x1b2c3288c330946 0x7a631786ac8297))))))))) (q (q (q (q (q (q (q (q (w 0xc7c3ed88870f9d 0x205444388808457 0x8ae06d88410456 0x1aca0eec1dd1125) (w 0x17c4115425d8a0a 0x52c5bd84411312 0x170401f877901e2 0xed433386cb07fe)) (q (w 0x3439d84a30ca2 0x10bc29b403f9866 0x52e21885f881e3 0x1b6437183710bbd) (w 0x3e22b800e8457 0x12dc0d38a6b0121 0x128c006870f01e2 0x782048c03f1866))) (q (q (w 0x168402b873f0456 0x18a431385e70bfa 0x202c43787a30526 0x1164072809116de) (w 0x1de422d848708ae 0x13b425b842f01e2 0x191c1da86670952 0x1c3c23486510c9a)) (q (w 0x30cc251800d007e 0x206c31981e68123 0x21c418f8933057a 0x396405886f0fb2) (w 0x72c31981e71009 0x72616182bd0392 0x175a0c5c28b0315 0x1de2115c6a907ba)))) (q (q (q (w 0x244c3ca841d090e 0x8ac314853d0526 0xc5c18e88990316 0x11a424b81c9063e) (w 0xc7c28289b88617 0x1f6c18587ce86d7 0x11a40728ad106d6 0x1be42798b728617)) (q (w 0x22640e4818b062a 0x22043f188771266 0x1041858889102a 0x26241d080db0b82) (w 0x2446978b7b056a 0x11a424b8b9d076a 0x128c006803f0e1e 0x115c3bc40919866))) (q (q (w 0x173c47683fb0862 0x128c32883b50cce 0xfc619800d0e76 0x2094473800e8393) (w 0x1b02007c65107f6 0x1de428d84310cd6 0xad6251864d0cce 0xc2e350896d11d1)) (q (w 0x21fa18ac5fd0c4d 0xc2e03d88130616 0x21fc3d582930629 0x15c03d83159026) (w 0x12a42d0830b1292 0xc2e32886470cce 0xdc644988e91291 0x1ec409856b0f55))))) (q (q (q (q (w 0x121c22c830b0bce 0x172c2e082b508b6 0x1cec1da8091001e 0x128c006803f08d2) (w 0xdc2007c1c91866 0x3c2048c6a1062a 0x11a404880f1914e 0x24403d80f08123)) (q (w 0x115c22c83fb0b82 0x243bc845b090e 0x3c4048119085e 0x1cec01f870f0392) (w 0x3432386550946 0x107a004cc33076a 0x3e217849500f6 0xa4c0c5822b0c51))) (q (q (w 0x1f3c3ca82650902 0x26e41b583170fb6 0x1eb432487e2807f 0x39443b403f807e) (w 0xf5c28d803f0123 0x104276800f07ee 0x14844c2897e801f 0x21465883b507be)) (q (w 0x240a28c330036 0x121c55b403f8cce 0x3c60c78b6481cb 0xce1fb80550065) (w 0x146c04880f10e9e 0x36c5ce800f01ca 0x3e042804109da 0x15ba02ac5c117f1)))) (q (q (q (w 0x10bc02c849505de 0xc9c36583fb083e 0x24ec334800f0b9e 0x6c01f808500aa) (w 0x32c433381451866 0x3e1da80091002 0x15643a86f90fc1 0x16424a856f05e6)) (q (w 0x6c01f84ed08ae 0x200433381451866 0x32c42178469001e 0x13b402a40918012) (w 0x2441fd85cb08d2 0x6c01f800f010a 0x32c433381451866 0x2461da80091002))) (q (q (w 0x12043d581b10065 0xffc2e5887500aa 0x21401f800f0122 0x20041da8c330036) (w 0x13b449d8667028a 0x1de2004c0091962 0x21ba007c4a50946 0xf641fc4033910e)) (q (w 0x25e4255860480ab 0x24607785451882 0xc92072c4ed19d1 0x281443f40f1810e) (w 0x1d1444985c10d12 0x1bc429d88471156 0x199c16389c30a4a 0xf7c087818f076a)))))) (q (q (q (q (q (w 0x1f1c647889110ea 0x6443f041458012 0x51600487c7028a 0x5120e4c10b1825) (w 0x51600487c70332 0x13b40048c990f8d 0xad6292822b90ea 0x1740a280db0259)) (q (w 0x12f4096c0090f8e 0x4da15ac3b5056a 0x1f84075805d028a 0xc2e00487c7056a) (w 0x12a44648acf0765 0xc2c0a28885108a 0xad43f080e901ba 0x17409b80090f8e))) (q (q (w 0x4de0a280090f8e 0xb8c423810d036d 0x173c078809303ae 0x34185813703e6) (w 0x29b2078c3b50cce 0x2a3a09bc5a10bce 0x1eac1498137038e 0xfcc43f88130102)) (q (w 0x19443aa85c10b9e 0x2844046893b1126 0xed4333812d0966 0xf7c08780090f8e) (w 0x1e1a040c0f110ea 0xc2c32b408d9406 0x7f2040c3b50102 0x10ec18840f18b82)))) (q (q (q (w 0x1294463810d192e 0x200c1ea8cde825b 0x4dc2db8892826f 0x211c1ec80fb0eaa) (w 0x17041dc8599025a 0x2041da86670b1e 0x4b4032887e825b 0x20400683251026)) (q (w 0x219c1eb8120825b 0x43c1fb86670a46 0x48604083b507be 0x134448486ef03b9) (w 0xe841eb8015026f 0x484658803d092e 0x195c1fb841b0786 0x4b443a83df021e))) (q (q (w 0x199c00683251026 0x15c200ac081076a 0x194409403d89da 0x486090822a825b) (w 0x331443f82e30259 0x23c200ac0150592 0x48400a8c97092e 0x204c09b800e802b)) (q (w 0x173c1e1883907ae 0x1f441fb841b092e 0xf7c0878cb116f6 0x34090801510ea) (w 0x158a00ac081076a 0xacc09181af1156 0x34f2090c4090882 0x16043268647024a))))) (q (q (q (q (w 0x484007845f08c2 0x199c6588b7b0ca2 0x17041fb80150012 0xf7c08783ff0b9e) (w 0x4861da808110ea 0x148c3f083771121 0x21d409084ed0a4a 0x48600a80090f8e)) (q (w 0x4960988acf0a25 0xc62096cbfb0ecd 0x26a407d4137824a 0x199c2c785c10eaa) (w 0x2060908081076a 0x21141e888a90dad 0x22440a28547110a 0x21fc00487c70242))) (q (q (w 0x540a2883b0102 0x4c2040c0090f8e 0x1f1c00a814501de 0x11dc63740fb8012) (w 0x1b0c3898397028b 0x3ec44285f70a8e 0x20407b887f0242 0x20600487c7002a)) (q (w 0x3de1028d23057d 0xd6207dc5d705f5 0x76c16b40438086 0x7762978b3a8243) (w 0x31a2021c04300e1 0x122445840718c5e 0x17c41b4827f0f02 0x1afc48d83310d32)))) (q (q (q (w 0x3437a87a9103a 0x7ce19c81b50cc2 0x4c415e81910b75 0xe20fec2a50762) (w 0x92c4718a33076a 0x21b4291807b1126 0xe61f186f50002 0x191c252881f0741)) (q (w 0x306c13688f70246 0x223c20588ad1062 0x24c45bf880318fe 0x1bd43fa87fb0a46) (w 0x192c593864b0d2e 0x345c42041238252 0x237c4018b190626 0x92e68b8bc68457))) (q (q (w 0x10c0f589af1a19 0x34542af824b01ae 0xfd437a852b0a4e 0xe4091800100f6) (w 0x198411540d78252 0xe4091807b01ae 0x1ef40d981428073 0x35e000807b0dea)) (q (w 0xbcc5a641239232 0x192c09181b314fa 0x35e1f1856501ae 0x1f2c000800910d9) (w 0xe666d803901ae 0x1bd4291878d1951 0x1ec3f040d781b6 0x25bc3c6812381d6))))))) (q (q (q (q (q (q (w 0x12fc32686bd06ea 0x198c65481af01ae 0x216a06bc6f50a46 0xdd42c84143916e) (w 0x148c37a896f1952 0x8ac03d87c68457 0x1bd42918d8101ae 0x8ae177804281af)) (q (w 0x10a4125ccdb02e9 0x225a136c0010fe2 0x9d431881750d92 0x10c16d8a23156a) (w 0x1441e48a9504da 0xe437a800110a2 0x9fe06b811b01ae 0x21b2159ca770419))) (q (q (w 0xcfc25682b5907a 0x7f216dc0d70cc2 0x9fc35082db1a2e 0x35e00080d710ca) (w 0x2fe41883af017d 0x18643f08123178d 0xd7a091c7fb0fea 0x7f606b840d0dea)) (q (w 0x161436f84691925 0xdd41b08d3d1406 0x179c03d87c70246 0x1e0434c86bd0d72) (w 0x148c33180d703fa 0x32dc38641238dea 0x22dc21f427f8262 0x14ec021827f0f76)))) (q (q (q (w 0x25bc2ea80db05e2 0x1a645d98123098a 0xe437a81fd0f02 0x19d43d8412381ae) (w 0x2f520fec313067e 0x48c3de81fd0dea 0x1e0428b85da84ff 0x1ef40fe827f05b7)) (q (w 0x7f609180d70dea 0xc4c06b86f505b5 0x1bd45ea81fd115e 0x7f60fe88af0626) (w 0x1441e488d309cd 0x1bd409181fd10a2 0x1a6448a41fd8072 0x1bd4325827f8d7a))) (q (q (w 0x198c13f42db8366 0x21b213fc1b30dea 0x10c5118a490bc6 0x14427a83c904da) (w 0xe416d827f10a2 0x35c0fe80010a4e 0xb6e65a804284ff 0x402882a504da)) (q (w 0x41c058426d83fa 0x1e0400789511782 0x1a4460d849304b2 0xcfc447826d0b12) (w 0x4293827f065a 0x35c00681fd0366 0x111a058c0390dea 0x10f41c583430232))))) (q (q (q (q (w 0x414482e510e6 0x2c419c86f50366 0x57404f81f281af 0x205c4148d190d36) (w 0x1f5c3d0881d0d7e 0x1bd40c8806f1a2a 0x36c09a818f0672 0x214402180750266)) (q (w 0x6d4299409f8f7a 0x1ef404f83e5031e 0xe601c80b101ae 0xe8a04fc45b1539) (w 0xce4498807b0b22 0x8e201cc0390162 0xae204802b016a 0x288a01cc0010071))) (q (q (w 0xd3446240b18792 0xd544c38960816b 0xc3405080bc83e7 0x336c3e540a18b86) (w 0x170c2be80a0817b 0x224427e84228143 0x1f8a0fec5a5075e 0x10a12cc16b08fa)) (q (w 0x104c29a41d783ae 0x884021426d8812 0x9fe36882ce8443 0x2baa144c34105a5) (w 0x15dc19c88030876 0x18f432982d285df 0xc2e0ed863485f7 0xb940d381110095)))) (q (q (q (w 0x2ac32487aa861b 0x14143fd83a30d8e 0x18ec32782d2862b 0xa26172828885a7) (w 0x1b1c11c8a5d0711 0x1bb4192c1db0633 0xc9e15781bf05ca 0x3f416982af0649)) (q (w 0xc9618081bf05ca 0x8e418683150fc1 0xc9447481db0ff2 0x3f4157832710ea) (w 0x163436282e505a6 0x21a2186c301037e 0x418687430c0e 0xed427b430d85ca))) (q (q (w 0x242c430807310a6 0x15c218ac1c70002 0x1a844308259086a 0x245cf879e864b) (w 0x4192843516ae 0xc9418a87a2864b 0x76c31a82390156 0x6fc14482af0b1a)) (q (w 0x203402182e50602 0x18d4371853b062b 0xb9416980fd03b6 0x254401a43258602) (w 0x2fbc1c381791146 0x7140df86d5189a 0x18d412a85de806b 0x3f40d380350dc6)))))) (q (q (q (q (q (w 0x6fc2c682e505a6 0xa2415882af0602 0x5e65868b54806b 0x5e401b80350649) (w 0xb9407e8301037e 0x1d5421d80e6806b 0x12d43d240e78b32 0x13b416f81eb10de)) (q (w 0x174c0738ac109d6 0x39e02186730012 0x39c0bcc54710c1 0x5644068001062a) (w 0x1b4c1c38037034e 0x183c13b86130dd2 0x3f411c83190156 0x163417282d305f6))) (q (q (w 0x19041518301037e 0xa2415882af0caa 0xc040ed8035061a 0x10a01ac3010616) (w 0x336c02b40ab995a 0xd601a83010002 0xa0a073ccdb10f1 0x28ac0ba89010dde)) (q (w 0x453a820f038e 0xdc19a80fd8086 0x53c04b805d0672 0x121401a801b0fd6) (w 0xb940d989dd0096 0x15c4118900812f 0x419a8cdb05ca 0x1b8400b83fd0eca)))) (q (q (q (w 0x5240258035024e 0x3f200bc1b305ca 0xb943d0885100e6 0xd419c8037066a) (w 0x3f602180970366 0x333c017804b0139 0x3f2017c1b305ca 0x5c017c02f0002)) (q (w 0x10ac4664017812e 0x25c01740fd9ab2 0x15ec0158780805f 0x22403e87b70966) (w 0x42738ccf07ce 0x1bbc1bd800d005e 0xcd436882e5002e 0x5e0d980350652))) (q (q (w 0xae0008a2b10d9 0xdc1728127105a 0xb9402581490672 0xbe01a80170366) (w 0x5c017800d0e31 0xe543f840178366 0x5e40b58570805f 0xce401b86d110c2)) (q (w 0x15c42248cd88097 0x78c1e18a58812f 0x35b462084cf10de 0x343c4374097812e) (w 0x1b7c2fd860f0a8e 0xce436880970a76 0x12c0ea8043051a 0x1b1c1c7818f0362))))) (q (q (q (q (w 0x41728335005e 0x1e8a025c017006a 0x25c21a87d90326 0x10c00b83390da2) (w 0x14ec19488ff12a2 0xa3402582770dbe 0xcd4000802f0d8e 0x994481404b806a)) (q (w 0x192204bc5050d66 0x49e19c80370a0a 0x141409388cd0f5d 0x49e19c80370626) (w 0xd3c3b086031ab1 0x151434a8481146a 0x2e7409387e50f2a 0xce401b86d10626))) (q (q (w 0x49e006828d04be 0x49c43c887101f9 0xce401b8313173a 0x3f601a80170096) (w 0xdc368889d091d 0x6c43b2834b0672 0x39c00682e50a8e 0x12c00b803501fa)) (q (w 0x5c36280e68097 0x3f62ab84ca81cf 0x1abc359899711f2 0x1c58e85d6824f) (w 0x5662f588710aae 0x21bc1e181e3107d 0x56445b84cf1882 0x19c463b41598fe6)))) (q (q (q (w 0x1a1c3168cb510de 0x14340ac86ad0c5e 0x24429812709f2 0xc4c5ce81d50086) (w 0x1f641b38329066a 0x1fcc146825f0da2 0x5c02580e710f2 0x12e01a8339006e)) (q (w 0x5c025800110c1 0xd343168278802f 0x316c1cd84cb0bee 0x1f5c00485470faa) (w 0xc4c5ce8001012e 0x5c19c80370da2 0xd4006828d04be 0x15541aa80fa802f))) (q (q (w 0x28142818c0510b2 0x4640008865173a 0x35c01b85fd0d12 0x14243984035802e) (w 0xd341a9862f039e 0x19c38082e105be 0x7ac663836d0412 0xff402187a114ea)) (q (w 0xd40ba86ef0646 0x219402080d7006e 0x2e7400084451042 0x93c00b81190222) (w 0x218201ac1b30252 0x46400088fb09ca 0x12e00b80350083 0x165c2c983c30efd)))))))) (q (q (q (q (q (q (q (w 0x138c140889f04ea 0x1a5c57582ef04da 0x1f9c19c86e91006 0xb9402580370002) (w 0xd42d281190222 0x5c08a81050036 0x5c08c824b0086 0x12e094824f11ea)) (q (w 0xd4033c37d10c1 0x5c02589070232 0x12e270886c806b 0x10a01ac0010069) (w 0xbc47a40978106 0x28ac078886c81af 0x14401b814d01ae 0x20841ec808505ca))) (q (q (w 0xd400b811910c6 0x106020801680a3 0xdc66d866510d9 0xb9401780510082) (w 0x10600b81190002 0x170443683d5123d 0x6cc0d88cdb0b1e 0x218c04283d90082)) (q (w 0x4640008821006a 0x5e42b64041802e 0x146430847b04b2 0xbc01586ef07f9) (w 0x13d401b80510366 0x108c020890710c6 0x44408c8001006a 0x17bc021402b802e)))) (q (q (q (w 0x20c050403788fe 0xac3d08341006e 0x218c0178041120e 0x4640008821006a) (w 0x33f41764017802e 0x5c1d78cdb11fa 0xa9416d4017806a 0xbe4ba80428057)) (q (w 0xebc01ac9f510dd 0x1bdc5e2802a806f 0xebc00b88791106 0x1064688c73193e) (w 0x14637b86ed10f1 0x2204270800910b9 0x19744968895075e 0x20e30882f30992))) (q (q (w 0x220a015c02b002d 0xebc015808599b6 0x20c5f4866d0143 0x20c3798bc481af) (w 0x19b4025408381ae 0x108c4f9897110a2 0x2f6c430867305e6 0x250a025c0410b9a)) (q (w 0xac020804b0ffa 0xae33980410846 0x2fa025c555000d 0x28ac04140bf9182) (w 0xc608980308107 0x97206bc5cd0085 0x303c51e40e7863e 0x1744475809b070a))))) (q (q (q (q (w 0x282078c85f17ee 0xbcc015865d125a 0x14207dcbc50143 0xebc44180fb06fa) (w 0xbcc015865d125a 0x15c1d780f10106 0xac32e892d0106 0xae050804105e6)) (q (w 0x26ca020c21d0085 0x20e25081cb0cbe 0x9c2a682cb07d9 0x344351873500da) (w 0x58418b80830762 0x2e7431684a1093e 0x20e15288d71586 0x11d431b868b0ead))) (q (q (w 0xfb41f8875d078a 0x1b43e2802703d6 0x1d5c23a89f880db 0x2dd4344868b0d4a) (w 0x1c4c2668a670896 0x1cdc3c2806d0e02 0x255c14787310e6a 0x235c56183b101a2)) (q (w 0x23e4591406d854a 0x1e1410186370d12 0x1cc439b8cc7037a 0x2860e582a51aba) (w 0x79414583e90419 0xf2405a80a10bca 0x20c15288d7173a 0x3c62f48ad481a3)))) (q (q (q (w 0x2e1207dc5310e51 0x6642a38bfb1152 0x4460008740820b 0x1de208ac0010935) (w 0x5c44540198032 0x5661d788fc8233 0x24820b0c5790ebd 0x410d416b9322)) (q (w 0x6fe1a089048327 0x6da0e2c5d91845 0x341ce41b78682 0x7560d6879a839f) (w 0x2fa10dc6710725 0x72c6ae40bf8cce 0x93e17a8042843b 0x10a12ac29b0085))) (q (q (w 0xa5c02141d183a2 0x99614f804284bb 0x10a136c5d10085 0x173c02142758b86) (w 0xa062e4804284f3 0x10a141c2f10085 0x84c021428985c6 0x25604a80428427)) (q (w 0x10a04cc0990085 0x23c021409b8136 0x22e0458042811f 0x10a03fc07f0085) (w 0x7d40214087810e 0x7de0fb804283eb 0x10a0fcc1f90085 0x76402141d383a6)))))) (q (q (q (q (q (w 0x24e049804283b3 0x10a14bc2eb0085 0x85c02142198432 0x10e10f8042842f) (w 0x2720f0c20103c1 0x75c2cf409d8402 0x95c0f042018682 0x255a0f0c59f0b32)) (q (w 0x8ac30b421f8626 0x89c4aa82c28537 0x13b431789ca844f 0x16842f386b30d5a) (w 0x89e3338227038e 0x179c14fc6670b41 0x66423542cb838e 0x1e2082c045020a))) (q (q (w 0x78c62042db8512 0xf2433d8cec85c7 0x8415f42e5808e 0xb5a175c0ef0266) (w 0xcfc5dc42ed8af2 0xac3e042ef8d32 0x11b430e42f1875e 0x119c1a3875b0e9a)) (q (w 0x312035c06b00c6 0x1b72024c0c90092 0x134a062c6df137a 0x47c13f42f3816a) (w 0x13342d389b284ff 0x1bbc12542f58c62 0x97c14682ce85f7 0x82c57287350512)))) (q (q (q (w 0x2c3c06d88a500ea 0x317c0c88bc7026a 0x217c44687e50603 0x149466d8057112a) (w 0x3437786f509da 0xbb2185c4a9173a 0x231416e811f0546 0xa8e12f83530f2e)) (q (w 0xa2411f82431a9d 0x357a001c27f0006 0x155c00382950bae 0x1cc438283990e72) (w 0x231433d84d3063a 0xa8c09382fd0006 0x12a402b83010fca 0xe5fd884f111a))) (q (q (w 0x143c14a85e91abd 0x1cdc382876f0e72 0x8b406f82e4824f 0x49c18e89db057a) (w 0xa9405a89b309a6 0x346a093cbfb109e 0xe942ad847508da 0xcbc144815d074e)) (q (w 0x1b4413f8161102e 0xa8c093811f0af2 0x12a4006856502be 0x155c267412797f6) (w 0x3741a38407078a 0x2f1c2868b0f1152 0xc09387e50322 0x225442f888d17f6))))) (q (q (q (q (w 0x3437786f500ae 0x336c18584a9173a 0x2a344e9400385f6 0x22340dc823d0bd6) (w 0xd4c4ab83630456 0x36c07a80e3069a 0x223418f8841118a 0x2e7466d889510be)) (q (w 0x2f400b82a50366 0x49e37780030dea 0x110c0f588d70141 0x12fc00c822b092e) (w 0x199c25980310e2e 0x2254152800d12ae 0x1494377888d0dea 0x1b20aec0170226))) (q (q (w 0x1334221822b01a2 0x125c25180190062 0x6045d184390c7e 0xd4c4d9815d0626) (w 0x149408988c5069a 0x22343f280010466 0x340ba889510be 0x2f400b81b3173a)) (q (w 0x49c37780030dea 0x1ec3de400399b6 0x17144c840198f92 0xa3c36782bc817b) (w 0x1c6c3838317054e 0x57628a8ba2824f 0xe3428f82770e45 0x57e19f89ad08c6)))) (q (q (q (w 0x6a0cdc66d0335 0x214a049c093010e 0x93c4a041b98012 0x268211ec0d70cda) (w 0x76613a858f03b2 0x2d840278645082d 0x90e2bc83b50b96 0x93e13682830d01)) (q (w 0xb5213bc1d71055 0x19440f0429583ae 0xa5615882948547 0x10213bc0d704ed) (w 0x19f20ffc22103fe 0x1e5c0fd42a781ae 0x3242cd8599070e 0x199c0d88265012a))) (q (q (w 0x11a423f87a30b1e 0x214c31186270bce 0x7ee3f9822b0012 0xb5600b83531189) (w 0xa601480270761 0xf2c0148ced1365 0x11fc52080cb07de 0x254429878b0f46)) (q (w 0x17404b809b011e 0x5c2d282d5106e 0x7ec467886085f7 0xa1c12e85fb0786) (w 0x163c02185b50b72 0x336c43c867104ea 0xa9416e834b0456 0x26ca0fdc2fb002e))))))) (q (q (w 0x5c0fd82fb83c6 0xc06041806c83f7 0xec442083170439 0x2418088528617) (w 0x4a4438883702ee 0x2b0c16a899310ee 0x21d40008861054a 0xf14030430d8056)) (q (w 0x1d1c2f482f710a6 0x1a8c1508ae50012 0x72c10e82050dfa 0x4a44388837061a) (w 0x2b0c16a899310ee 0x26cc0008861054a 0x30c02b10ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,85),(1,17248821448),(2,161635054714899),(3,262470492037476332793527386156),(4,14295834777),(6,163),(7,117112150016204),(9,68727664648261),(10,1117009819066105908),(11,1253428),(12,684615321202098200),(13,9798992004),(14,9408961009154117541940),(20,4630945797),(21,2039961),(22,4706076167563645256572067795632181),(23,17114800168),(24,73752776990693435527897241),(25,1035951066040410153),(26,1035951068121137225),(27,1121519461041176649),(28,2072801),(29,73753035303672658330419349),(30,121502545199136),(31,123709353959577),(32,8560118003803140194344),(33,8560118009300832550952),(34,563008234047733785),(36,7674638256168252833927),(37,2576128491667399616550149938331692),(39,70125556787483128968265780),(40,141303955308640),(41,13825794191),(42,70126220870269782511911047),(43,139649050722388),(47,40136872173575),(48,67705491034480492943679506),(50,6913007657),(51,1008922871676436553),(53,17614096569011362850370085959774650377),(54,309517049381159683546516103204),(55,2751668241),(56,563017579560869933),(59,3800389607289216237584),(60,1135008269489610804),(61,16980287609),(63,79723788034088),(64,136353737678968),(65,2535563669135292003827046087360536),(66,17047535718),(67,110510113611816),(69,79723788017704),(70,77078171598917448884289656),(71,84121834528808),(72,4685909873025823744021),(73,110510717607976),(74,84122371432488),(75,84121834545192),(76,110510650499112),(77,110511187370024),(78,7379346223155702169641),(79,9076843046387410673871),(80,1393940871581058721238263223976370244950499365),(81,56630218137668),(85,136905707946024),(86,1703885830509474444964259659137030),(87,4686036002956273950786),(88,60480052338729),(90,483381),(91,16040190086),(94,1139494276729454645),(95,68010121093121211617968230),(96,7637744768020833730696),(97,1153045213423575185),(98,633902378211953671195803877538),(102,563003284634443793),(104,170158797435328929285387998432658108678168),(105,828754151395762311),(107,16712015912),(108,12013756469),(112,7181443145),(114,1022434226556010589),(115,563009333559205917),(118,53332018438169),(120,572025879065657421),(123,17614360195763416514307347751828004868),(124,1148541614937571481),(125,1139532215585316948),(126,671823),(128,207993875794555023565875363844),(130,4612163453319303938073),(132,86321663098932),(134,117107988783156),(135,123709689569481),(136,8322490435),(138,8322490475),(140,140204711510040),(141,14228324376),(143,117108525670452),(144,9002857882568352759860),(145,1139534415078293557),(146,15089733919009629536281),(147,118781573940566444449562664),(149,138555177050236),(150,477438191860285465),(155,309517049934530473412780097561),(158,1130504672546816052),(159,119687567288493311418531906),(160,7181492262),(161,1117002666804568158),(162,6510190617),(165,138554371612844),(169,52231030382612),(172,141303955308646),(173,1144024264971444321),(174,1013430326977511572),(175,633902378470275624628082966685),(176,959370085729984564),(177,144296838723718669606406667453108018388996),(178,4612109407376003186714),(181,139103657689190),(184,1112490274037334068),(185,68726725247027),(186,17047388286),(187,32038969428721474224758790),(188,123159530168404),(191,66497856833787026402918545),(193,101708315557912),(196,81922005311517),(197,56630217924649),(201,702629719711735836),(205,17114800329),(212,563003285440143392),(219,8560172056894273388596),(220,1008923424787791944),(221,69827377815649),(222,26643054691),(223,101167016550452),(224,1098998719897116820),(225,9408960997607634895005),(226,38085258954455229361668140),(228,117111478526099),(230,1315075283132653572),(231,8560307180824805031988),(232,95118829191208),(233,11611185192),(234,9445881507354093265041),(235,11073388584),(236,127007888285736),(237,11611185204),(238,64382863906313925882445969),(239,11074052148),(240,73753035303663857673084969),(243,56631425884201),(244,68726724984883),(246,463893304023654407),(249,69827176079407),(250,96218475716648),(251,127005338427432),(252,127004801294376),(253,1040454669493338152),(254,9298199461219823001693),(255,70126183868674899044253736),(256,1044959371517657128),(261,68725651120157),(264,139648178069528),(265,128104984256552),(266,7181492294),(267,6789194543930004275240),(268,8560118009300832780328),(269,5172618635912188359347474317852807),(270,32038674280816295207542802),(271,12684009508),(272,8560118009300698333224),(274,1148541614803345561),(275,68312168067065630916313141),(276,37480611392548597035008028),(277,12416393256),(278,1007686),(280,32038674249289998237212676),(281,1013427027301343385),(282,69825901346857),(283,843783),(284,102266259734690),(286,140204443901992),(288,7382630445),(289,76171514073647579261059124),(290,69827377405997),(293,2080980),(295,1121531563521679400),(298,11879686184),(300,1135023664799686749),(301,138554371514557),(302,11879702568),(304,64382863906313925882421381),(305,77380661123565261669146676),(306,11879456808),(308,4058562946884010631206),(309,7449518127),(310,136904835670056),(311,20771337597356400662571190830609244164),(312,103915459944500),(314,15638257704),(315,1121513415471693864),(316,15638011944),(317,56631426015279),(319,959367886706810932),(320,128108608430120),(321,16711622696),(322,1946361864),(324,12415565864),(326,103915527094324),(327,68723436593188),(330,9002839851675423244328),(331,136901613223976),(333,77380661087536464448921640),(335,1062973771169169572),(336,68726724976693),(337,73753035236109863262527529),(339,9445854497302811967528),(340,29139474259987),(342,32038969419713175794016260),(343,12550823988),(344,12013690932),(345,7379346187415332372488),(346,139652204494901),(352,6510207049),(354,140754603155657),(355,8302034749398522790045),(356,101715899752500),(357,1017930626928320549),(358,5369225263),(359,846777896022474804),(360,9002857885867223318580),(361,1130506872912248884),(362,1253423),(363,9002857882567748780084),(364,262463237744544753136515039236),(365,1134975283938885672),(369,1368158),(370,1480791708501382050647955323691026),(371,563003283292356637),(372,9445588744786985230388),(373,29140413784069),(374,7859159749997756579892),(375,1153060609204117661),(376,16710942744),(377,4612163440123620696089),(378,6913024053),(381,1368117),(382,499771),(383,69825498521625),(384,20771337577553289522547707943323926552),(385,9150287705672744869909),(386,105016045478050),(388,66498963579883003948712076),(389,37782842811416859904213010),(391,9445881518899099820187),(392,130305819648052),(396,5192928283521803543248280277581986),(397,140202832879689),(409,77380587431177754084917405),(411,103914385612825),(412,16980090932),(414,1728606),(416,2007092),(418,139100905775156),(419,1842008532686258180),(420,9298010295745312423989),(424,262474118076930293647676858374),(427,53332488618037),(434,9445881510652762874046),(438,56628070391816),(439,16948995716527066676862577939511820292),(444,1153061705090916425),(446,6913007689),(447,2150158272886700134584117446836249),(459,32040334654432609967423492),(460,218259366944772),(461,6308880457),(464,950348591616016516),(465,17047683192),(468,77379554481071319019683974),(469,1382790495990604439026111137912392551470612486),(470,9187591054926795743357),(471,2040039),(472,3557064724),(473,144295842167837394155336114776810727718916),(478,1013427027905290373),(479,1139527817203261573),(480,43984559145005),(489,12027736546106405347334),(493,9445881505702812115014),(495,123709756711113),(512,1148541614803255449),(513,4899282951),(514,28412855940062153925509124),(515,15053020595190753755202),(519,22541666254855),(522,98530332314965985013850118),(523,9298258019017209553092),(524,9298118361792853803060),(527,1135030266232430748),(529,116556286443604),(543,1139494275453984792),(546,14228357148),(548,794641),(550,7248404551),(551,8523472969),(553,117111746961556),(554,990909029500035219),(558,7637744766371566289032),(561,9445881522749001294014),(563,14647043593583743614985),(568,6375989296),(569,9372080964727183515689),(572,6912876623),(581,117111746961561),(584,554659404659050867546205044872),(590,20771662160489804515682405358904918060),(595,73752813663472761250160660),(599,53332488708169),(601,123709353992340),(604,1116994422614433833),(606,120960574849172),(611,252559717614711136174987091972),(612,16913170556),(620,418877101442629640),(621,8264825944947502260245),(622,8523669601),(623,563017027187785773),(624,69825901371465),(626,8389402653),(631,53332421550112),(634,139103724052553),(637,88253540411943916274876420),(641,8523669595),(648,172884213733444008428458626167940841947182),(649,15089733919008555704326),(652,123709890871453),(654,121510330744989),(660,572010485164253209),(665,7822320286348798591001),(668,441403896880578610),(672,68725987041312),(673,69825900986415),(676,68727664918605),(677,68723436593172),(678,563017028798586888),(679,68725651234869),(681,8264843990133075779605),(685,360328106927792153),(697,15436775526),(700,16443416628),(703,1153045214564884637),(714,9298280545261616537801),(718,1107952033685905425),(721,1823994134176776196),(725,120410550632592),(726,53331616145416),(728,56629546967087),(729,59380137795601),(735,1121513416210751540),(738,139103724306485),(739,262474420603587150627922395140),(747,37782953658532082238308398),(750,60755865068526755334267016),(752,1819512526996881452),(758,1008892084880842777),(761,1139547611433074740),(762,9003056067342383816868),(763,794715),(764,138554371571884),(772,2150158270771006118239077379776518),(773,163426221028544491710826356742),(776,138555176222816),(778,14499438108649850052614),(779,77380661123572958384857241),(781,5608458770086533267480),(783,68724845813801),(786,486432743375577096),(794,17114325164),(801,9445881510652964200638),(823,9003002016996808245380),(827,85772108308572),(828,4612100396326377136153),(831,1153045214564819104),(833,140754200363192),(834,101715094208552),(839,262463237855265752723526688774),(841,4698136609),(842,69827377766462),(851,6308831239),(856,1117026852905754641),(861,34637233725447),(865,794694),(870,6912811070),(872,12684861492),(879,1153061708313116862),(893,4990062091780815136696132941717512),(895,1769950938648330244),(896,1787965337157812228),(897,2068969206699934992989524345372676),(898,1751958533056086060),(900,855785096082620477),(901,9150598490336890331256),(904,990909026278645893),(905,770067),(906,3252501),(910,3252517),(911,1144024264971444265),(915,563003285104205849),(917,140754601959497),(918,68725852823612),(919,14499618272979467206722),(920,1783483730447679532),(921,7010609525906457469073),(922,1819512527466643500),(923,1842030525603495980),(926,6308642823),(930,1044949476249731207),(932,8523296565550492745781),(933,33551491928950896100589612),(936,3252551),(937,1765467132378021894),(938,9298258019017209512132),(939,14942340130748496445506),(940,77078208325759213132578961),(941,14610298737421724516418),(944,563003286044237904),(945,6912614447),(950,1783483730447704105),(952,477415648314859524),(953,70126220870269782511984775),(954,9002970490149880799365),(955,9445881510652964102334),(957,507923),(959,574471886228703599404045074567),(960,14631420108),(961,77380661366797576711749703),(964,684627416702812184),(966,10804731924),(967,117112149426308),(968,1148541615004565708),(971,103915527094429),(972,1022420481855488052),(985,1121517267790217412),(986,1139527817807241268),(988,959348643239198744),(998,66496823744056356223737996),(1001,7859195749650737307698),(1007,10773132748769539981316),(1012,37782732306603799036100637),(1015,8707908162163903733966),(1018,16644735096),(1019,119988322751634854104997906),(1020,846777894948618292),(1023,9224480049370997866674),(1025,140204712886324),(1027,103912170749980),(1031,1121499673254854708),(1032,26391030702085),(1036,16711622708),(1043,7181320242),(1050,1148541615004549255),(1054,1040437),(1056,4026966036),(1057,140204444549172),(1059,1116972980930379896),(1062,4949373464362417805378079053742104),(1063,4899151889),(1068,8523726907),(1075,9150598491986426708088),(1085,2535571091334512887541831674511366),(1091,6912647209),(1095,139100905914530),(1099,56631157735497),(1101,46732801212441),(1102,69827377741886),(1103,1112492474402897972),(1104,6913007695),(1106,14942159953224739758086),(1108,2147688453),(1109,1148541614803255456),(1111,46733271146521),(1113,990909029499961491),(1114,6912786470),(1115,6912983113),(1116,8523849825),(1117,1153061708313116883),(1118,40134120775697),(1119,1007678),(1121,16980582452),(1122,507957),(1124,53331481591837),(1125,50583239565337),(1129,140754601959494),(1130,141303955292256),(1131,562979093835259945),(1132,1148557009576755388),(1133,797177268970749977),(1134,141303955308668),(1136,6308995163),(1138,1153058410315186389),(1143,101712878960664),(1148,4612240021110173220910),(1158,238718270792998917),(1159,9445881521099733000262),(1161,262470492037476332793191841836),(1163,1824016129577287746),(1166,990909030104375317),(1169,1148557009912398008),(1171,954851641957023828),(1172,9408852909568586023069),(1173,77380661141591754940874897),(1175,1153045210403151953),(1179,1044959372659728548),(1180,60480052543535),(1187,6913015855),(1189,53331213451272),(1190,302088200514816231442559287346),(1191,262470492258846274375257702404),(1192,102266460979345),(1195,4026966052),(1197,69825498578969),(1198,1035951073020084265),(1202,77379554345954532427841693),(1204,73753035303663852841246770),(1205,53332018634781),(1209,8486204919017993150497),(1211,1148555905367113890),(1213,9187491968584946090036),(1214,53331213230105),(1216,139104932921528),(1224,139103656943718),(1225,139103254290528),(1226,77379554318928536617107613),(1228,232758117263067819198560387076),(1230,16912310364),(1232,1044959372659425413),(1233,8523669545),(1237,1153022670414454804),(1240,7382736973),(1241,434214),(1242,6912909385),(1244,563000534983155732),(1247,562979093835128857),(1248,68723033743385),(1251,69825901371433),(1255,1121531562716471480),(1256,9298059802902398820449),(1258,252563948965760251819355848708),(1259,1040481),(1260,9298194951023595847777),(1261,68727664451629),(1265,14647043596335274147844),(1268,8560226109437798293637),(1270,68725181423645),(1272,328789163828887577),(1274,8523669577),(1275,7382818886),(1281,9408956494009484279928),(1282,69827176489054),(1285,66497856833787026402869393),(1286,631419243840446821342454792354),(1289,900799093062967305),(1299,8560325188629600206982),(1301,1040509),(1302,9445746392767196111008),(1308,9076870067985173766183),(1312,40136737955848),(1317,9076843046387410083975),(1319,69827377815646),(1323,1368114),(1330,184665178854596613),(1331,6912884809),(1332,56629010014249),(1336,684626311486185496),(1337,563003285439946777),(1338,954842291477291049),(1341,1116971880478416921),(1351,22542404493329),(1353,6912811046),(1356,262474119257666047147497807878),(1360,15053020599039849799746),(1364,139648177971224),(1365,73735),(1370,56631426072617),(1376,119861063303365),(1377,3355779079),(1379,1148557009710989502),(1381,53332488593440),(1383,22542136057863),(1384,876624),(1387,544759510679549847462585974924),(1388,16912310332),(1390,37782916774036839080493084),(1392,8389484636),(1394,68725651234845),(1396,68725986992195),(1403,1842010734930739204),(1407,113263121064079),(1409,360328107062009881),(1414,140204712648866),(1415,40134322102279),(1420,1148557009576755357),(1423,14647097636780345917465),(1424,122408425186410819356295234),(1425,110621361560689984376537134),(1426,563003286044188704),(1437,66498484090639526938181777),(1439,6912622599),(1440,2150190453584585924434242635448324),(1442,53331683303456),(1444,53332622934089),(1446,1148554810553540792),(1447,262463237744567271133242507268),(1449,563003286043754525),(1458,6510313504),(1460,56631426146377),(1461,135805256892580),(1469,120960574890132),(1471,140204712829085),(1475,108308405493768),(1476,9445881505702812721327),(1479,936859236700815369),(1482,29139205857305),(1483,53329870954521),(1484,140754200477897),(1485,6510157891),(1486,67),(1487,6510329873),(1489,120960574963860),(1491,990909029500035205),(1495,136354475212895),(1503,1062977069704093860),(1507,1946361876),(1509,53328260309012),(1510,53332018634777),(1527,122608030015634),(1528,74959046177398833338679416),(1533,91),(1536,1013427027636887700),(1537,68723033743380),(1538,69827377815614),(1544,16913375373),(1547,1153061706366836926),(1550,1153045214564843673),(1551,2150187981331801415933833607741446),(1552,138554371571901),(1557,122602056712224),(1568,770086),(1574,15034212557),(1575,314468809833471633322033012780),(1577,563017028798586950),(1578,5756068777312087449624),(1581,770110),(1583,3557007385),(1584,170161456337575601869779096912309474443270),(1585,563017029805056045),(1586,53332622778385),(1588,563000534513369133),(1592,6510157849),(1593,794709),(1594,1826898),(1596,6509764628),(1600,6912786473),(1602,9445746380121402900633),(1603,9408961008055076266168),(1605,69827377872993),(1608,563003286044188745),(1611,990909030104375444),(1612,6510313497),(1613,140204444549333),(1618,53332018831392),(1620,1153045214430617760),(1624,120960574963913),(1625,6912811049),(1626,6912622633),(1627,40134926082068),(1629,573459),(1630,6912811027),(1633,66498779238544706290983045),(1634,127007888842916),(1635,311315),(1636,67405252188283597323616392),(1637,127007888842789),(1638,5369077797),(1639,1013411081496985736),(1643,6510157856),(1645,127),(1649,573502),(1650,314468810017930061361778638892),(1651,9445588750835305939089),(1653,53332622811168),(1654,252559716987521837668862312452),(1658,1112523263144796361),(1659,178283314408939000453610389508),(1661,60479649685552),(1662,136905774579814),(1667,14831853593),(1671,7382818857),(1672,1564725),(1673,69825901010991),(1677,2150173130585465956269840052797468),(1684,14610298741271156064322),(1686,459396301734486036),(1698,1826901),(1700,53332488167441),(1701,139653009899573),(1708,69827377856572),(1718,6912983081),(1719,262474118261451777580300820486),(1722,9150485859658302169097),(1724,140204444393673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596745 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a443880d10371 0x4430899310ee 0x307a068c02b10ea 0x112c068828f00da) (w 0x38c38984a1099a 0xb54438883700c2 0x264c43b88d71586 0x186152802b10ea)) (q (w 0x1c4c25084710141 0x21041858203062e 0x235c4d980610762 0x21c441b82a503f6) (w 0x21dc2d2801705aa 0x18601588751326 0x1b630f81c50c41 0x137c050cc53000d))) (q (q (w 0x133c116849f08a2 0x20dc16e8a6713ee 0xb544c9887710e2 0x5c0158875054a) (w 0x186030886f0792 0x214c000800910c1 0x9b44e7406180c2 0xed415187b281a3)) (q (w 0x8820dcc65d0b96 0x7d4026823903a2 0x6fe14481be809b 0x1a7c30782550471) (w 0x72e36e86df071a 0x17d20e8c1b504c5 0x1e04307823903a6 0xd9436f863b0d3e)))) (q (q (q (w 0x7ee2c7800d0dba 0x2202102c1b505d1 0x9941c7428f9966 0x8ac0d983908547) (w 0x1ddc321878085ab 0xbde1158c8485d3 0x1f04186c84f0f49 0x13410c431590aa)) (q (w 0x1f0405887ba809b 0x160c28a810e8163 0x157c3c842198b0e 0x6a10cca2d0432) (w 0x882047c097011e 0x215a04bc25104ae 0x8fc1e0425781c2 0xc8e26b8538847f))) (q (q (w 0x31c05480b30f01 0x12243c040498092 0x31e02480b3891a 0xc9612a86350715) (w 0x8ac14d833f034e 0x7c445a429b8dd2 0xc9e0d587a283e3 0x6bc36883250721)) (q (w 0xec2194c2890dde 0xa44a58021003e 0x1f5c12c87e88043 0x2142014c86b1066) (w 0x19e000886300ce 0x95412e863512c9 0xcb611586ef0c2e 0x15cc000831b10a1))))) (q (q (q (q (w 0x11bc5a2406780ce 0x10402d81fe865f 0xcc60cc87c880b7 0x74c4ab86350e11) (w 0x3020e9c221038e 0x29c19987810132 0xe3431a835b06ba 0x1ba400682650356)) (q (w 0x9943994333867e 0x99404c8220866b 0xd3e62a861a8687 0x99404c81ab03a5) (w 0x2cfc30541d384f2 0x1e821aac2a518d2 0x13b43de83331a92 0x198458c829b05de))) (q (q (w 0x4033800d0dd2 0xcce22487a085df 0x4033822b03a6 0x74c02287bc83a7) (w 0x443282ef10d6 0x8820e9c06707c6 0x223c4ab825d038e 0x5e42b842ef8626)) (q (w 0xe2c46c818f09da 0x218404d822b05de 0x2e5c3de42ef8dd2 0xa43308b0d05de) (w 0x218c00681d30fae 0x4430806704f2 0x53c0c487d68053 0x26c11581b3065a)))) (q (q (q (w 0x401c886b001a 0x9744b241d380ce 0x8c2177c1af071e 0x21041d8854b063a) (w 0xc8c4d88d1a8463 0x31a418b8b408647 0x8c406f832306aa 0xbac13383cf0b52)) (q (w 0x231446982f505be 0xa940e987bd137e 0x1594431883310ca 0xa401c886b0dde) (w 0x58c63c40298002 0x31e20b1c2a505ba 0x1b440e9c2cf01b6 0x33ac09642318512))) (q (q (w 0x21940bc8199025b 0x5c3de886310c2 0xa321aac0010052 0x7fc167804103ea) (w 0x174144827903ae 0x674098813501b6 0xca40e887d70f42 0x19c00683550dde)) (q (w 0xa400b87bd0512 0x67c46440298002 0x10c0bc82e280cf 0x1efa0bcc09b0456) (w 0x11ec4ea41f580c2 0xb3a0ffcb9d0042 0x167c01d84370622 0x9d40eb83410b36)))))) (q (q (q (q (q (w 0x24a171c2890b1e 0x17e40df80970562 0xd042cd859f086e 0xa04144858f03ae) (w 0x2b1a171c2e30563 0x18d424081a11856 0x5e413282550f42 0x1f5c27a88510502)) (q (w 0xa4338800d0536 0x33b20bcc00110c2 0x31041a986a70e26 0x68601088c50a8e) (w 0x401488330b4a 0xbec2ee85b88537 0x2144140809b0b1e 0xb9c3eb81a70536))) (q (q (w 0x19c4115817910d6 0x5e600088610052 0x22a409a80df098d 0x66463c88c505be) (w 0xa42d2829b854a 0x21840bc87bd1066 0xbee01c81798002 0x11c02f82650f41)) (q (w 0xd2c1a98ced05ee 0x17e41988c51366 0x17c428809b029d 0x300c07180db01ea) (w 0x1bbc115832d088a 0xa42d2800d124e 0xbec43581790aca 0x9d40fd405f8002)))) (q (q (q (w 0x14ec37787770137 0x99c6768047099e 0xd2c07780df1366 0x17c3de88c51a5a) (w 0x20cc01486710b4a 0x200a02fc00102f2 0x17c08c80e39a0e 0xa4171800110c2)) (q (w 0xac429940f580be 0x7443eb87a1033a 0xa2437783290f7a 0x3407a8039002e) (w 0x17e02f80010052 0x9a207ac1a51675 0x794135828b06a6 0x13bc1bf4119854a))) (q (q (w 0x5e60cc8ca5065e 0x1dc41a683530e61 0xd041388120834b 0x71c46d838c8243) (w 0x1b4409082d70c6a 0x18d406241218682 0xee3cc803a818b 0x42636881090ff1)) (q (w 0x4da0fdc5011595 0x189403642698332 0x9a6134886a84e3 0xac6000833310c1) (w 0x19c40bb815f0fad 0xd2c3898863043a 0x151c08c80b5110e 0x20cc432800d118a))))) (q (q (q (q (w 0x17c1528ac310c2 0xac40d886e90002 0x11320afc00110d6 0x255c1e983570d52) (w 0x87404187511542 0x1c4c26587310e6e 0x13942fb8887099e 0x2b0c2a38119016a)) (q (w 0x57c041c2a511ae 0x219441988610252 0x9a20afc00100be 0x57c3de8887017a) (w 0x218402f883310ca 0x57e00b80bd8002 0x2f443080e310d5 0x2f6000815f0f7a))) (q (q (w 0x2532071c1450209 0xab421388f90942 0x204408085ad03ca 0x27c42ad861f0c52) (w 0x11ec65b80750806 0x2a6457b41018bee 0x41623784771542 0x57c3de80e30179)) (q (w 0x4419886510c2 0x44358039017b 0x57e408830a81c7 0x107448b87130b46) (w 0x1cd4443886305d2 0x231408c80b50696 0xa9446b86ef1586 0x17c432883301c6)))) (q (q (q (w 0x87a0bbc0bd0002 0xd2c4d9838d0406 0x6d40d8c287118a 0x17c0bb86ef14ea) (w 0x188a0bbc0bd0002 0x80e2a881c50bae 0x5dc00080170f79 0x1a44088132843f)) (q (w 0x83455585a284d3 0x14ec06242ad998e 0xb6443187130ce2 0x20cc377800d03d6) (w 0x2f4000805f10ca 0x1cd43d08205055a 0x5dc1a9806f069a 0x9a443288330dde))) (q (q (w 0x17c00080bd043e 0x78c3c140c58696 0x35b462084cf10c6 0x188c2fd86df0a76) (w 0x1bbc1a580c50bd6 0x2f4000805f01c6 0x7ac3be8b22818b 0x11c37f82230bd6)) (q (w 0x1dec3b882e10896 0x9a40628ce318b6 0x38c41988650d8a 0x11e10f800100be) (w 0x2f1c3b680dd0fed 0x1b443eb834d0322 0x1bbc0bb834b071a 0x11c53a81b5050e))))))) (q (q (q (q (q (q (w 0x17c4328833043e 0x245a05ec0bd0002 0x7ac0e287350a92 0x22fc170844b0556) (w 0x2f46718c5b05ba 0x1b14023828b0522 0x4071883310ca 0x150409f404780be)) (q (w 0x66458f8b250352 0xa9446b405f95d2 0x1abc12386aa817b 0x38e51c84ce818b) (w 0x1fe03f808b0035 0xa52045c5a90645 0x1ffa086c579021a 0x45c00d413f81b2))) (q (q (w 0x5de13a859a822f 0x6a0d4c65b054d 0x6b406080c7014a 0x2a43c040c180fe) (w 0x6b438580c10192 0xa0c05540a980fe 0xf1c1e686088157 0x31e13686828183)) (q (w 0x5fa064c6ed0351 0x5ea0bfc33b0356 0x330c052832b17de 0x2e08e800b0356) (w 0x1cc2052c4651991 0x8e208ec317063a 0x344bb417b801a 0x716006828c8353)))) (q (q (q (w 0x24aa102c00d0f2d 0x344a8421f801a 0x91e00683a08473 0x2652134c00d1419) (w 0x34586428d801a 0xa9e0068616852b 0x1d62156c00d0609 0x3413142b1801a)) (q (w 0xb6006802c84c7 0xc2027c00d009d 0x3418c4031801a 0xb8e00682ee85af) (w 0x72a177c00d12c9 0x3412141cb801a 0x136006804c8487 0x23a006c00d03a1))) (q (q (w 0x9f410b41d1820e 0xbee149820c84fb 0x31a064c2830191 0x31a182c2830dee) (w 0x2a8407840c78506 0x156a078c53f1642 0x1fd218cc4250842 0x2e5c3f043298102)) (q (w 0xe443a87f516fe 0xcb63e383a31122 0x144c23383cb07dd 0x34a4098840701be) (w 0xcbe23d85690582 0xcce36f860f0409 0x19c437781af0396 0x2214422832e8397))))) (q (q (q (q (w 0x193405f432f90b6 0x1bbc3bb86430dba 0x23141a5832f10ea 0x2fe29d887f0ce2) (w 0x21d43f08d110395 0x2fc280850d0632 0x2fe43f885b0a76 0x1a9c28982c1080d)) (q (w 0x216c44288451082 0xe6c68d42c18f8e 0xb04442884518be 0xb063e384a910b6) (w 0x1bbc174834b18b5 0xb0420e850110ea 0x21fc19683a3017e 0x25f41a840bf8f8e))) (q (q (w 0x23141a98199161e 0xc7418b82a505be 0x23141a987048583 0x15fa18cc50f0ed6) (w 0x1bbc18c841d1406 0xc743f082c110ea 0x221405f831f062e 0xcb43e3885b0746)) (q (w 0x135447040bf8952 0x65c09740bf817e 0x1bbc0ea87ab1aea 0x3cc28588750fc2) (w 0x1f1c05f886903fa 0xe8c43f832d0d42 0x15fc3f040bf89da 0x36c25940f39382)))) (q (q (q (w 0x2fc64c8874825f 0x4bc4dc42c18f8e 0xb0437780f31406 0x1f1c05f832d0746) (w 0x3cc33c886881e7 0x3ce3e380bf065a 0x5fc34e84a3027d 0x4c40cb87ab0166)) (q (w 0x24a433881cb0c6a 0xba2097ccb70a4a 0x36c0c084331a22 0x14940d78929025e) (w 0xe8c29d8baf0dde 0x1f8418987c710b6 0x1eaa09fc32d063e 0x2a2160c85b109e))) (q (q (w 0x77408584b904ca 0x157450182c1043e 0x6bc1d186ef0f8e 0x29c53d818c8153) (w 0x10cc174834b0c6a 0x36c0be818102a2 0x6bc054812f1252 0x2d2443a86ef0a4a)) (q (w 0x21fc42d83a3027e 0x1f8418987c7017e 0x2a619680f3063e 0x1f1c05488cb10d1) (w 0x34441ed40a9817e 0x1bbc29d885b0792 0xe8c054854710ea 0x2a619480a90286)))))) (q (q (q (q (q (w 0x2fe2c7866702ed 0x335c42d40f38bce 0x4be14a84628217 0x6543f08b7f0745) (w 0x20444887f50216 0x1164024410b8fea 0x128c2528247001e 0x216c45b887e801f)) (q (w 0x7dc13a80428093 0x4fe1328335040a 0x4fc0a1cc650f55 0x4fe5a485050fc2) (w 0x8140c080a70285 0x13b409f835d0c6a 0x14143f081a70226 0x50a09fc0a91692))) (q (q (w 0x2a4024813f012a 0x12645c889310b6 0x151c0248c9110d1 0x2a4342810b10b6) (w 0x20463988688093 0x313a024c0490103 0x1d8428089db089e 0x1514344889d1692)) (q (w 0x2d4489413f88f6 0x1a1c0d489db04be 0x183422e86e3014e 0x86a053c6710886) (w 0x81407a817d01b2 0x2bfc2de860f016e 0x19c4053849100a6 0x5f2053c113034e)))) (q (q (q (w 0x8e41b98381061e 0x44c0d38671014e 0x5f41838268814f 0x14c57f87ff02fe) (w 0x1584248869d09d2 0x19c42c7800f014a 0x211a007c00b189a 0x1b6c06c81570436)) (q (w 0xdcc1c081a902fa 0x3c14c829d0472 0x21140538c4d0016 0x199c338858f110a) (w 0x2e0548113034e 0x3e31a83611415 0x2c388807d0cdd 0x44c5cf87ab001e))) (q (q (w 0x141433387e1034e 0x1d84276850103fa 0x4fc44985471692 0x21141528cb510fe) (w 0x159435080a9110a 0x44c0a7885b08f6 0x1f840d384fd10d2 0x216c2a38b490a0a)) (q (w 0x2e1c261400b8152 0x1f4044801b094a 0x2a43338b9f0f56 0x44c005805d0a8e) (w 0x13f428288690fc2 0x216c2a38b4909da 0x204024810b0152 0x12611f82288017))))) (q (q (q (q (w 0x83c10681e50439 0x14e38980730526 0x2fc203ec107022d 0x34c10b40818112) (w 0x226083807d011e 0x19c443f874b1271 0x18ac2f485d70db2 0x2b9435786b30d0e)) (q (w 0x84c3f740a5908a 0x199c25d8651053e 0x2241298634814f 0x29c0d982f705aa) (w 0x280c2168431097a 0x16242c182251952 0x2c43a81b30d0a 0x1a2c05240898152))) (q (q (w 0x305c31a823b0d5e 0x110c2af808d08b6 0x22427688670a42 0xc7c0d980030746) (w 0x2c43a80391122 0x1bbc10c40898152 0x2a401f8088814b 0x1f843fa800b10ea)) (q (w 0xc431f8ba2807f 0x21d434285250226 0x2a4005803f0fea 0x15440aa81648063) (w 0x52c56080a6807f 0x6cc20082251952 0x10b4501408984aa 0x1002053c5830b12)))) (q (q (q (w 0x300c44840b7891a 0x34e00588750072 0x199c22d88bb0ee9 0x1c440468a0310ce) (w 0xc405c809d077a 0x21d437780a90366 0x116c433409d8016 0x6cc07c85870dbe)) (q (w 0x148405b40d98dde 0x2340ae80b2816f 0x6cc04084a5016e 0x2ce68880d88103) (w 0x1eac04e84b3106a 0x34c06d81470102 0x2c43a83a30366 0x29c11940818152))) (q (q (w 0x20404ec7e10a4a 0x21d41d181b30dde 0x232040c0a90016 0x75406185190912) (w 0x19c430686fa811b 0x6041b08332814f 0x1bbc49484930866 0x2043fa40c38a32)) (q (w 0x1bbc5c482ee8103 0xd6c1568ad681b3 0x16ac249843301b2 0x29c6a285191252) (w 0xa1c05c807308fe 0x12cc50180b28173 0x21d405480d301b6 0x2a40d9809d0016)))))))) (q (q (q (q (q (q (q (w 0x27600588750dde 0x40c09d80b9054d 0x1f8437780a90366 0x32d443f858f13da) (w 0x224c04e8869054a 0x224442d808119b6 0xc400588750072 0x10cc3e683088167)) (q (w 0x30c11288ab1406 0x9a2061c5190366 0xcac102833b04e6 0x4406a83a902fa) (w 0x146406182a70172 0xa4c23f80b3014e 0x1bbc0d987ab00e6 0x1f8465a887f0b1e))) (q (q (w 0x21a4152803113da 0x224c01c8891013a 0x21d4040885b19b6 0x1f8404680a90016) (w 0x1bbc04e886913da 0xe44488cdb1126 0x2c43a80a90366 0x9542fc400b8652)) (q (w 0xafa008c2210b36 0xbc2018c2bb0d1e 0x13843ea4073972a 0x21e2040c7db0fca) (w 0x20201ac853006a 0x276400583af16a6 0x23600583af0a8a 0x2040468b970f95)))) (q (q (q (w 0x10fa046c00b075e 0x215204ec4e118e2 0x2c04e83af09ba 0x2740ad8882813b) (w 0xebc01a800b075e 0x1f2a01ac08d0016 0x67c4b987bb09c2 0x2c1d78081006a)) (q (w 0x214c01b8878806b 0x2a01ac00b006a 0xd601a80378056 0x654005837d00e5) (w 0x1b94336890e80e7 0x1f6c040c3c90d2e 0xd4039800b075e 0x1eec5cb87d480e7))) (q (q (w 0x1ce005802b00e6 0x214c1d7808110dd 0x1ce01a800b00e6 0x322040cb970f81) (w 0x204152866d196a 0xd4005802b075e 0x1f6c659802e8103 0x1ec2046c00b075e)) (q (w 0x204046409d8056 0x67c5b24081806a 0x1f5401b85050f76 0xde039808110ba) (w 0x1e8c37682830545 0x23140c7819d0696 0xebc4378cb30262 0x7d442987d901d6))))) (q (q (q (q (w 0xd601b800b006a 0x21b45ca80090f95 0x239201bc0010a8a 0x10fa039c65919ea) (w 0x2c1d7816b0012 0x9b447789808103 0x1f2a053c00b011b 0x29c11a80a98056)) (q (w 0x1f22040c00b0102 0xdc04080a78056 0xde01a8b970016 0x151405382350119) (w 0xdc0cf82f10152 0x2c0cd800b006a 0x6ec0544037806a 0x1ef2040cb9705e2))) (q (q (w 0x25ac6bc808d8056 0xd40058081172e 0x35e43f24037806e 0x1f5c1d787db138e) (w 0x2440984081979a 0x2041368c9b0fca 0x2a059cbcd0fae 0xd400580b3013a)) (q (w 0x295c021409d806e 0x9b4141809904ca 0xac3d882a50102 0xac3d881a30f2a) (w 0xd40058037013a 0xd42f681f4806b 0xde06b8682806b 0x10e2b280390c21)))) (q (q (q (w 0xda040c00b006a 0x20204cc6f70506 0x23bc01b40819382 0xbc437b88870016) (w 0xde01a80810016 0x2e62040c23d0151 0x13b4016409d8b2a 0x2e609184448167)) (q (w 0x264659809d0fa9 0x27637b83af0fb6 0x1f6c18289b50fa9 0x2743eb8887075e) (w 0xebc3ed802b0172 0xd601b80350016 0x11ec5bf895b1105 0x21bc42a888105e2))) (q (q (w 0x1a1c5024037875e 0xcfc29886f30d7a 0x27d4429885d0a8a 0x56c43c409d8cba) (w 0xd40178037013a 0x1bcc03940378016 0x1ce1d788810a62 0x31c46a84dd11b9)) (q (w 0xd401b826d00e6 0x248c12540378016 0xa0c1be885104da 0xdc435816b10c2) (w 0xde0058001075e 0x21bc42a897d05e1 0x2760058037075e 0x32cc42989c710bd)))))) (q (q (q (q (q (w 0x25f442e40b996fe 0xd405c86110187 0x2e604e800b006e 0x29c2708b7f0151) (w 0x27405c81f50f76 0x27600580350056 0x2c01a85cb00e5 0x14c41df81b880e7)) (q (w 0x1842053c00b006a 0x1cc053819b08e6 0x1ce0058037013a 0x2761d789c702d5) (w 0x19b458c812f01f5 0x1964379809d02ea 0xdc039886b10c2 0xde0058001006a))) (q (q (w 0xffc3d98651082d 0x6e2039c65d076a 0x10c01b409d974e 0xbfc42a40378016) (w 0x10e00583af10de 0x10c0dd89f510a5 0xeb41274043806e 0xdc01a80430cba)) (q (w 0x32444140438016 0x812053c3af19fa 0xdf405340b986ba 0x217a053c00b0086) (w 0x2c02180a7005e 0x2e605c838e814f 0xfec51383d70a39 0xed40e4809300e6)))) (q (q (q (w 0x29c039c26d075e 0x2c01a80370d42 0x31e0178878814f 0x10e0058043014e) (w 0xebc053c97d10a9 0x49420340c98016 0x13c464c40d3879e 0x20bc42b814501a6)) (q (w 0x324640897d0332 0x2e62064c043006e 0x34e2a28cfd02b2 0x664069803d0139) (w 0x6645ce8136807b 0x2232069c0370086 0xf40698d79138e 0x2c01a80430192))) (q (q (w 0x3261d7895c807b 0x34e43c80510589 0x21ba06ac0c90ab2 0x34c06a83af149e) (w 0x2c01b803d0192 0xbc3e5403d8086 0x10e1d787c109c2 0x10a064c1cd12ad)) (q (w 0xbc4021c4e10102 0x34e01587ba8103 0xf40fa800b0102 0x1a8401a800b00e6) (w 0x221c3e04073806e 0x1cc01e83af0103 0xae005802b0016 0xf637b828305c5))))) (q (q (q (q (w 0x1ce00580990055 0xc3204cca2b006d 0x1bdc04c888303aa 0xd429283af10aa) (w 0x1cc443800b0056 0x35638f88828133 0x1cc04c888705e1 0x27403940998016)) (q (w 0xac292800b0132 0x2f3443c402b806a 0x266017807390da 0xd2c0d183350f41) (w 0x210434a81310626 0x26204ec2830132 0x2c000809d0122 0x26601b802b006a))) (q (q (w 0x29cc1d7888710c5 0xac01b800b0132 0x141c6728a048133 0xc5c18e84b10d12) (w 0x27624c88411a26 0x1e8c13280b90561 0x14443c818f032e 0x20dc04e889b0506)) (q (w 0x21bc09484db10e2 0x21bc4308887075e 0xd400583af0132 0x23201bc02b006e) (w 0x2c01b81f518e6 0x95414640378056 0xf415a863506ba 0x1bdc01580350506)))) (q (q (q (w 0x218a01ec0370016 0xad2028c3af1966 0xf402888510386 0xac01a800b035e) (w 0x25a2005c001006e 0x3562015c6330b16 0xd63e087cb01e6 0x34b201bcb9d0535)) (q (w 0xdc6a5403d8122 0x5bc0b38574806f 0x22e4254801880a3 0xdc00587bf0f96) (w 0xdc01e8072806f 0xde01b811b1a96 0x2c457807b10d9 0x13c406081f0807b))) (q (q (w 0xa842a785e910f6 0x2e745a0803d112a 0xa9415e80df0042 0x9ac3b18cfa807b) (w 0x255c666803c80e7 0x58a01ec07308f6 0x84039803d047e 0x95c5ce89d708f6)) (q (w 0xf601b8d4b07c6 0x1c7401082a509f5 0x3c452740918e62 0x24402882288133) (w 0x1cc438e80210192 0x1f0c42c847b0482 0x216439a87370132 0x11ec2fe80730482))))))) (q (q (q (q (q (q (w 0xf43e187bf0f96 0xfba010cb9d006e 0x25f4010403780c6 0x8443df40219a96) (w 0xb9401b40218042 0x37c16f82cd03fe 0x2e6c15288c51a5a 0x2644440403788f6)) (q (w 0x14603d87e2807b 0xde1be897d006d 0x34b458786150ea5 0x1ce41b8063854a) (w 0x26cc13382e50d25 0x24669688c501be 0x1ce01b883700e6 0x2661e2846d1605))) (q (q (w 0x264c43b887105e5 0x1ce005803700e6 0x2da424f89db0141 0xbd4266822d04f6) (w 0x21dc04ec3c9118a 0x2c43888371326 0x68201bc03700e6 0xdc3df8073973a)) (q (w 0x2e65ce80828143 0x62060c4f1095d 0x2c25487c30172 0x8402387bf0142) (w 0x253a050c00b006e 0x1da011c3ef0046 0x18ac05d85af040e 0x17a40fd8c530c52)))) (q (q (q (w 0xf2405183ef0046 0x6406080a11142 0x2e743e187bf08f6 0x8402384a9006e) (w 0xe443540218016 0x20f401c88948047 0x1ec44a40378042 0x32dc69640a182ea)) (q (w 0x8545ce809c8147 0xdc051809d8792 0x1d6c4f183ec8177 0x42a680c9929e) (w 0x18e048806281b3 0x17a41384091973a 0x364064868d08ea 0x32604c80750002))) (q (q (w 0x37c07780d997f6 0x336c048888d173a 0xdc04e80bb006e 0x8418d80a2806f) (w 0x44403140a3806e 0x339c17740638016 0x19cc46284b90696 0x2ee37781ad0016)) (q (w 0x16743d680eb00a2 0x19c401080a300c6 0xdc023807b007a 0xdc010831b0016) (w 0x28e0f482bc80c7 0x3ae568847f0f4d 0x3bc5ce86c501b2 0x18c0488cb701be))))) (q (q (q (q (w 0x1cb426540d9806e 0xc4c56c80c9093e 0x1b1433984b9043e 0x37c077800b173a) (w 0x3640da86ef196e 0x11c03d80630122 0xde010800b006e 0xde01b809d00c5)) (q (w 0x35ba031c0390f91 0x14ec46289b30d4e 0xc743d88d110396 0x1f2c420831f062e) (w 0x18c3e087c3107a 0xd2048c0370042 0x144201ac957038e 0x18dc00f849f0a9a))) (q (q (w 0x47438a81bd01fe 0x1401a831f062e 0x2e742b281270e4a 0x43de80910f86) (w 0xa944ed844f0d8a 0x84031868903e6 0x14ec19e4005806e 0x199c1dd809b0986)) (q (w 0xba429087770ce2 0x18b463a86dc803f 0x7a01ac6ef0d0e 0x143e586ef1a22) (w 0x24406d80010f7a 0x1601b87c10042 0x7e01b80630041 0xde2031c9f50009)))) (q (q (q (w 0x8437780919a22 0xdc03187cb000a 0xc7c15c8300800b 0x245c1cc4063973a) (w 0x26ac0d8841d1022 0xd2c00181b505d2 0x46446287310e6a 0x19cc25c80bd016a)) (q (w 0x1e4c3e18b9d0042 0x336c3e586710b3a 0x1f2400287c107c6 0x8601b800b087e) (w 0x318204dc0010031 0x18c4185889700c6 0x16c466385ff0c56 0x100c0f580b1156a))) (q (q (w 0xf8c5ce82a514d2 0x7c2d280050f86 0x841e480370002 0x17646458870800b) (w 0x864c98876803f 0xf24152822d09bd 0x18e0118860806f 0x6e0ec84550035)) (q (w 0x37c4d982670e05 0x44469688c501de 0x171401e409d8016 0x332c4ab40b18016) (w 0xbf408280488193 0x17dc5cb81e50192 0xa94561890d1366 0x1401e8749013a)))))) (q (q (q (q (q (w 0x2c26488891092 0x317c3f140498162 0x843778219035e 0x1401e87490092) (w 0x20f444a800b0992 0x11c12540498162 0x8a04ec00b00f6 0x8e4c9800100f6)) (q (w 0x151c44483310259 0x326024809d0163 0x8640d78c5f0325 0x21dc00580470dde) (w 0x217441e88950192 0x1260028049013a 0x21b200fc01f0089 0x9e45df409d808e))) (q (q (w 0x7e2b2801e8193 0x4c427684971239 0x66464c8857104e 0x7c04e82a5008a) (w 0x318a00fc00b0002 0x7c024407180e2 0x6bc05240d9800a 0x36c60087e481e3)) (q (w 0x2e741b78d2c81e7 0xc8c03885c681eb 0x6bc2d483cf0fba 0x2e7437780a511a6) (w 0x417a82a505d6 0x404e80df01e6 0x1c4c67b40718016 0x4c40998153032e)))) (q (q (q (w 0x16a41e7832281e7 0xc2e388d318d2 0x2e74038885710be 0x417a82a505d6) (w 0x1134045407181be 0x276c2f58c69045a 0x37c03888710b8e 0x3d417a800101e6)) (q (w 0xb7c17583530d76 0xa945ce88c5016a 0x1240028cdb18be 0x27a40f0407181b2) (w 0x22e662858f0b82 0x28e16182cb0145 0x1e5406cc1b50149 0x63c16340f38fca))) (q (q (w 0x36c26581310a76 0x14946588b7b092e 0x1bc1ef810f01e6 0x2c000809d18be) (w 0x1e7a079c83d00e2 0x317c03787d50176 0x1c400280f310be 0x11c0ba40bb907a)) (q (w 0x11442940f38016 0x36c18440f590ae 0x304421d840d094a 0x16643aa82270146) (w 0xed435085c10b1e 0x152424140a38cce 0x62c300862b08f2 0x28c01940f983ce))))) (q (q (q (q (w 0x1f6403787a30356 0x782019c04518be 0x17042c7875504c2 0x822051c667076a) (w 0x47207dc2a9169e 0xd1c380876901f2 0x1c4c0c280ce81f3 0x3ec15b80f90942)) (q (w 0x4c4099806901ee 0x1bc02280bd081e 0x3e2034c317173a 0x3bc06f82b903da) (w 0xc4c051886f00d2 0x1f643d181ab0066 0x317c022806f173a 0x3cc02486a1000a))) (q (q (w 0xce038883d0176 0x14019801f10e1 0x2ec07a80bb0092 0xb200fc0050092) (w 0x43c29087450036 0xed41ef86670eaa 0x2c08d807b0b1e 0x1400f87bb0502)) (q (w 0x150c2a4804a805b 0x17f45278503048a 0x1f0c5ce8c050d12 0xa9400f80010032) (w 0x2cc3f440338016 0x2e7405281af0f62 0x6400287bb0236 0x2c01987cb0002)))) (q (q (q (w 0x7c3df802d0f82 0x7c00287bb04f2 0x6c04380548033 0x179c21d80e70f62) (w 0x199c2cc8755082e 0x1a8400c858f076a 0x1400f87bb0502 0x1ef405787ca8037)) (q (w 0x1f0c5ce801b008e 0x6e0058019003e 0x251c49b80e504dd 0xac06d81c7004a) (w 0xa943e1884112ae 0x143dd83b504f2 0x1f0400087bd0cce 0x1272015c01f0036))) (q (q (w 0x7bc016c5a90c5a 0x310426785f70996 0xac18e83170a8e 0x2e7400d87c11142) (w 0x26c00c801f0f86 0x22a00cc00b003e 0xf7c0878667076a 0x143dd811b0032)) (q (w 0x7c040801f0f7e 0x404140058032 0x1f0c00c80050136 0x16005801f173a) (w 0x8ac0d9832505a9 0x7440a640198dde 0x16e200dc0050292 0x1200fc1f900b2))))))))) (q (q (q (q (q (q (q (w 0x19c402b402b8366 0x4e40fc801f0082 0x27c60e401f80fa 0x1eba019c6710abe) (w 0x1e04019885f1482 0xe9425284bf0a2a 0x1d5402e808f012a 0xc00f84b3199e)) (q (w 0x336c015822b0036 0x403d80090cce 0x9d4005800500c2 0x28ac031401b8b1e) (w 0x400d804710da 0x29043d2401b8016 0x1f4c02e8095074a 0x215442080db199e))) (q (q (w 0x220c00c80a50626 0x6cc11582a51456 0x18400d8573007a 0x1cc00cc0050016) (w 0x1ec42e85a50037 0x1cf4202401f8016 0xaec01280050252 0x151c015c2a5057a)) (q (w 0x26ca019c01905ce 0x151c39e88c51ade 0xc5c18e8019054a 0x7c2d284a90066) (w 0x242d2801904ae 0x31cc436401f800a 0x169400c800b008e 0x215200fccdb003e)))) (q (q (q (w 0xdf400dc01f0036 0x17dc1a9802c8067 0x231436184cb1882 0x215c5ce80b50a8e) (w 0xb600d80331142 0xac4ab85671999 0xb9c0168c69063a 0x2172015c2a50952)) (q (w 0x1ec00d802b06fa 0x22442f401b8016 0x171c634803709da 0x255c17c80cb004a) (w 0xc4c1a4808f15b2 0xbdc1c58ccf04aa 0x26ac1a580db05c6 0x1ec1528b9d118a))) (q (q (w 0x1411581b30016 0x2254048885c804b 0x640308003004a 0x2c002807b0036) (w 0x6666d80050012 0x7c00c802902e9 0x2442f401999b6 0xec401883aa8037)) (q (w 0xd4c389821d12ae 0x2e7446280b50a8e 0x45400c80050252 0x6456182a50016) (w 0x14a00fc2a50952 0x2dc33f87ad0a76 0x221c1a5803d05d2 0x45400c88c5016a))))) (q (q (q (q (w 0x6cc052885d0dde 0x20f4050800b000a 0x1400f80610046 0x4a405c401f8016) (w 0x8e2548019000a 0x14011800904ad 0x1c4c0af83988013 0x23141a980b50e62)) (q (w 0x1f52011c019017a 0xba424584b30312 0x6c37780a510aa 0x80a00dc0050366) (w 0xc0d880230aae 0xd4c443801b07c6 0x2e7446280b50696 0x6441e81b3017a))) (q (q (w 0x7c002800900c2 0x2b44377892e8007 0x20f4001888d15c2 0x1400480610366) (w 0x20f40ba4003803e 0xe001800b008e 0xc00b400584ee 0x170420b804e8013)) (q (w 0xc2c78341076a 0xb6c4d1803d0017 0x2c401040198006 0x14ec1a586df0dde) (w 0x343c62082e10bf6 0x22543e482db03d6 0x1dcc3c7401b8006 0x2a3c21d87ad192e)))) (q (q (q (w 0x77c2cc84170eaa 0x33142e081c70592 0x6400d803d0b1e 0xb6c03c8341076a) (w 0x6600180090f92 0x243e482db0186 0x3c174401b8006 0x201c00fc52503ba)) (q (w 0xa1400186ef00a2 0x336c44a801b10ee 0x4d406d87ad031e 0xa3c03a8cb70d62) (w 0xb6c03c801910ba 0x243e486730682 0x9740bd40198006 0x1ed432a82ec8037))) (q (q (w 0x86001811f068a 0x2f2a00cc07b0031 0x8416787e101b6 0x21d419c81d70512) (w 0x21d44be80030072 0x224400a885b0072 0xc00c80090f8e 0x90c4e88894802b)) (q (w 0x22043088297005e 0x660018015075e 0x47c20c841f0efd 0x320426087b30786) (w 0x172c02784170ca2 0x4ac1a0885d076a 0x6400a83af1102 0x243e4897d0006)))))) (q (q (q (q (q (w 0x6600c80150c22 0xc00c88c30029 0xed45b580d0802b 0xc06b829703ae) (w 0xce444f85f28033 0x1e642cd40218006 0xf7c087804e8047 0x9600183b504f2)) (q (w 0x4444f8a4b1099 0x2fc10084370622 0x167a008c58f04ea 0xd0413a80bf04b6) (w 0xc0eb80150d42 0x1a841a080108053 0x4600181d7002a 0x79428083c5000d))) (q (q (w 0x31045a484cf18b6 0x187c0608b9d0a8e 0xa2c036402b88f6 0x28e4170402d8c52) (w 0x77c4d0403199c6 0x14141a740338006 0x60c13f83430f62 0x75c00a87bb04f2)) (q (w 0x33403b40378006 0x9fc3e087b108f6 0x1efc01b81830022 0xc0eb8009002a) (w 0xe601287ba806f 0x44377872b0f81 0x1f2c01b80390306 0x46001800919b6)))) (q (q (q (w 0x1dcc3dc88b30f11 0x179c21d85b30f26 0xcc20b85990eaa 0x1943e0858f0b82) (w 0x1a841a087bb076a 0x5400487bf0022 0x1f0c3df802b0006 0xae0088009002a)) (q (w 0x29c41e18b8f06d9 0x7ac05281b5116a 0x2c1ef87c1021e 0x5435087bb076a) (w 0x1b4400f40338f96 0x1bbc00681b5023e 0x1544003401f8006 0x133c1a980130aae))) (q (q (w 0x2e7467183eb045a 0x1434572802c806f 0x7942f0402d8bd2 0x1cda01cc2e105ba) (w 0x1d5c01c834d06a6 0xfa01ccb9d080e 0xe201ec49f09f2 0x187c01b83c5005a)) (q (w 0xa442f58b22805b 0x1cbc01c877d0446 0xf4016847508da 0x1f0400f87b1173a) (w 0xcc35887931966 0x1f0c3e580110056 0x336c00a83410012 0xa2413f40118006))))) (q (q (q (q (w 0xb600187db0057 0x4c2015c0030055 0x6dc3ca80db0346 0x1f541da82790686) (w 0xc0eb802b0512 0x37455583b28067 0x2f2c0748135133a 0x1a840cf850500ce)) (q (w 0xcc01bc003173a 0x4463884a9002a 0x10c402d83f88067 0x6fc08685f90126) (w 0x331449b86530512 0x1a841da82790192 0xf600181d7002a 0x9d40f18a9310dd))) (q (q (w 0x99403f8221042e 0x4343ec88bd0f46 0xf442982890056 0xc0eb80110066) (w 0x1b6c12e827c8067 0x4f40b881c506ba 0x4d406d805d059e 0x1f543cf819d0262)) (q (w 0x1bbc144802b001a 0x312015c00310be 0x127c2ff80071a36 0x27dc1168c530b62) (w 0xf243668a67042a 0xa240264007973a 0x17e40e7822f04a2 0xa4100843702c2)))) (q (q (q (w 0x1a842c78275017e 0xa600181d7002a 0x1e25480070059 0x314c24f806b0509) (w 0x32f45338215045a 0x32016cb9d0792 0x220c3d286ef0512 0xa400388bd005a)) (q (w 0x15940128cdb0056 0x4400a84a90066 0x922003c00303ae 0x3f420a402582da) (w 0x1c042508cc71976 0xe32014cb9d0ea2 0x47c3688525001e 0xc377800d036a))) (q (q (w 0x346c00984d8801f 0x2b3c45489988027 0x2e740cc854718f2 0x10ec0c0402b8006) (w 0x17042cc87551822 0x543508341076a 0xb6001811f0b1e 0x4401b802b000d)) (q (w 0x2b2015c4a9002a 0x331c17081530006 0x2e740f582371882 0x1f6c078886e8067) (w 0xc9a01ec8551106 0x1b440e3802d151e 0xc42987d9198a 0x7c037879e805b))))))) (q (q (q (q (q (q (w 0xb4005885f0faa 0x1a842548033007a 0x14340b9402d802a 0x2fec53285d7072e) (w 0x180415583cf0322 0x343c0a08cc705be 0xce5ce81eb1902 0x220c43780d90f49)) (q (w 0xc84012403d90aa 0x71c10582910bd6 0x214c4388cc5034a 0xd43564025802a) (w 0x8ec2f583210c6a 0x215c42f81a50ce2 0xa401e80250016 0x1bc0988acf14ca))) (q (q (w 0xb401986a10322 0x336c008802b002a 0x17a456e400b800e 0x12f4145894f09da) (w 0x187c08083a5004e 0xdc23d80e11296 0x1d45ce84a90bee 0x32dc06d80991966)) (q (w 0x38c62040258006 0x1e043068031030e 0x19c42c784530382 0xd0443c886f0fb2) (w 0x1d409a8cb319b6 0x2c0128cb701b6 0xc00a8011000e 0x4841578238804f)))) (q (q (q (w 0x220c18a86ef001e 0xc1f181290fb6 0x4c0628038801f 0x132a009cb9d0a9a) (w 0xa631688bf030e 0x3ac3ee801f1119 0x2fec00780290026 0x36c04c8cb30952)) (q (w 0x1d409a818f196e 0x9466d8027002a 0x5400880070016 0x1c8416c87de801f) (w 0x2294570820b15ca 0x3c06e80e902d2 0x1d42018cb7026a 0x445ce80150016))) (q (q (w 0x32003c003000e 0x3082005c0030dde 0x19145b5859b0776 0xa5c06b80ab113e) (w 0x54350834103ae 0xb5a006c003000e 0x76c40782d3055e 0x206408f85bf0da2)) (q (w 0x3e00180070dda 0x1400c80430f75 0x90a002c00705e2 0x1a8406980119032) (w 0x32cc0018007002a 0x1600382f1000a 0x1c00a86a10021 0x141433b40118006))))) (q (q (q (q (w 0x354336800f0faa 0x5465989c70022 0x140948007075e 0x1a84121400f801a) (w 0x460018007002a 0x340078819014e 0xc00383af000a 0x2d34515885e800b)) (q (w 0x32cc40c801110a6 0x3400380150682 0x212006c003000a 0x344378819169a) (w 0x1c1d78341000a 0x5c3e340058006 0x93404b8022800f 0xc0eb82210682))) (q (q (w 0x1ef40238aa8801b 0xc0038009000a 0x11c4eb886c800f 0x36c253400f800a) (w 0x75c14482cf0f32 0x1f92008c0030682 0x22540768011066e 0x14023800f13ae)) (q (w 0x17c44a4011800e 0x3c00889d7111a 0x460028007008e 0x75c19c828903a5) (w 0x22340bc40138006 0x3c008801313ae 0x140238007173a 0x884006801a801f)))) (q (q (q (w 0x4241688087055e 0x9e40eb83410da2 0x1eaa006c0030512 0x1f841a184ff1a92) (w 0x14434800d0512 0x1c001827903ae 0x2e740bc4011801e 0x21a40038011110a)) (q (w 0x31e2008c005001e 0xc11840138606 0x21a409481d70026 0x216c4be8003000a) (w 0x1e003800f0022 0x232007c03b059d 0x3a008c007000a 0x35c00180050682))) (q (q (w 0x3e00181d7052e 0x4e00181ab04c5 0x14a2008c0010021 0x8400687d704b2) (w 0x21b406b881903ae 0x360018005005e 0x11ec36887270fad 0x21ac0068851001e)) (q (w 0x140eb80d70042 0x21b2006c0031032 0x108c2e58843138e 0xc0068673000a) (w 0x3c4be8850801f 0x440008005001a 0xc40c4007800e 0x3e0018340801b)))))) (q (q (q (w 0x72008c00312f5 0xc13140158006 0x1eec008885a8007 0x1bdc00686828023) (w 0x27443440178b96 0x60028cdb0002 0x336c0008007018d 0x6464381748033)) (q (w 0x3c00080d70506 0x1e32007ccdb000a 0x1e8c00980030aa6 0x34429807505f6) (w 0x243df819b0dda 0x336c43c800510c2 0xebc003886f03d6 0x2a2001c00f0002))) (q (q (w 0x42002c00119b6 0x545cc87c11966 0x7d400286eb0cda 0x19cc1d7800f000e) (w 0x5c06a40058002 0x3c00083af19b6 0x284c15940078006 0x7ac659800d0016)) (q (w 0x34005830c8013 0x19b45cc800910aa 0xc00383af0dd6 0x78001000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h27 h28 h32 h43 h44 h52 h56 h58 h59 h64 h91 h96 h107 h108 h114 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u37 Z1873 37),(R u56 Z2813 56)⟩,⟨⟨Z174,Z4152,Z174,Z174⟩,(R u85 Z1170 85),(R u56 Z2031 56),(R Z3102 u108 108)⟩,⟨Z484,(R u21 Z1461 21),Z2343,Z3321⟩,⟨Z723,(R u96 Z1650 96),(R Z2483 u108 108),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,(R u37 Z1907 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z258,(R Z1231 u120 120),(R u57 (R u43 Z2080 43) 57),Z3158⟩,⟨Z505,Z1520,Z2366,Z3495⟩,⟨Z792,(R u101 (R u65 Z1703 65) 101),(R u114 Z2592 114),Z3907⟩⟩,⟨⟨⟨Z88,Z4093,Z88,Z88⟩,(R u21 Z1080 21),Z1957,(R u121 Z2934 121)⟩,⟨Z400,(R (R Z1313 u58 58) u154 154),(R Z2167 u108 108),Z3209⟩,⟨Z603,Z1543,(R u15 Z2386 15),Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),Z1760,(R u114 Z2676 114),Z3933⟩⟩,⟨⟨⟨Z149,Z4115,Z149,Z149⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z463,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3262⟩,⟨Z672,(R u96 Z1633 96),(R (R Z2430 u79 79) u107 107),Z3670⟩,⟨Z930,(R Z1817 u107 107),(R u101 (R u85 Z2742 85) 101),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2824⟩,⟨⟨Z178,Z4158,Z178,Z178⟩,Z1188,Z2046,(R u57 Z3106 57)⟩,⟨Z491,(R u85 Z1481 85),Z2347,Z3327⟩,⟨(R u15 Z740 15),(R u96 Z1654 96),(R Z2487 u108 108),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z288,(R u57 Z1245 57),Z2117,Z3178⟩,⟨Z565,(R u96 Z1527 96),Z2370,Z3505⟩,⟨Z816,Z1727,Z2613,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1102 u150 150),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨Z405,Z1328,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3231⟩,⟨(R Z614 u108 108),Z1551,Z2390,Z3635⟩,⟨Z894,(R u43 Z1773 43),Z2683,Z3938⟩⟩,⟨⟨⟨Z155,Z4121,Z155,Z155⟩,(R u21 Z1141 21),Z2011,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z470,Z1434,(R u101 Z2317 101),(R u96 Z3294 96)⟩,⟨Z684,(R u96 Z1637 96),Z2439,Z3696⟩,⟨(R u27 Z944 27),Z1825,(R u56 Z2767 56),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1026,(R u101 Z1894 101),Z2851⟩,⟨⟨Z182,Z4165,Z182,Z182⟩,(R u56 Z1195 56),(R Z2058 u120 120),(R u57 Z3118 57)⟩,⟨Z497,Z1496,Z2353,Z3359⟩,⟨(R u15 Z778 15),(R u96 Z1658 96),(R u114 Z2579 114),Z3872⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨Z332,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1533,Z2374,Z3521⟩,⟨(R u96 Z820 96),Z1749,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),Z1336,(R (R (R u43 (R Z2196 u11 11) 43) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z618,(R u15 Z1569 15),(R u43 (R u15 Z2395 15) 43),Z3645⟩,⟨Z920,(R u43 Z1785 43),Z2693,Z3944⟩⟩,⟨⟨⟨Z159,Z4135,Z159,Z159⟩,(R Z1154 u151 151),(R u56 Z2021 56),(R u121 Z3036 121)⟩,⟨Z474,(R u96 Z1438 96),Z2332,Z3302⟩,⟨(R Z694 u142 142),(R u96 Z1642 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u27 Z956 27),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u114 Z2796 114),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u101 Z1901 101),(R u56 Z2862 56)⟩,⟨Z186,(R u96 Z1216 96),(R u57 (R u43 Z2067 43) 57),(R u121 Z3137 121)⟩,⟨Z501,Z1510,Z2359,Z3488⟩,⟨(R u15 Z784 15),(R u37 (R u1 Z1677 1) 37),(R u114 Z2588 114),Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u121 Z2930 121)⟩,⟨Z353,Z1305,Z2152,Z3205⟩,⟨Z593,(R u96 Z1539 96),Z2380,Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 Z1754 114),Z2644,Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4109,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u121 Z2973 121)⟩,⟨(R u65 Z449 65),Z1340,(R u37 Z2284 37),Z3258⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1573 15),(R u43 (R u15 Z2401 15) 43),Z3663⟩,⟨(R u114 Z925 114),Z1801,(R u37 (R u21 Z2716 21) 37),Z3952⟩⟩,⟨⟨⟨Z163,Z4140,Z163,Z163⟩,(R u85 Z1166 85),Z2026,Z3096⟩,⟨Z478,Z1447,Z2339,(R Z3311 u120 120)⟩,⟨Z718,(R u96 Z1646 96),Z2465,Z3774⟩,⟨Z972,Z1867,(R Z2803 u120 120),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4020,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,(R u37 Z1879 37),(R u56 Z2814 56)⟩,⟨⟨Z175,Z4153,Z175,Z175⟩,(R u85 Z1171 85),Z2033,(R Z3103 u108 108)⟩,⟨Z486,(R u21 Z1462 21),Z2344,Z3322⟩,⟨(R u15 Z727 15),(R u96 Z1651 96),(R Z2484 u108 108),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u37 Z1908 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z262,Z1235,(R u121 Z2096 121),Z3166⟩,⟨Z506,(R Z1521 u32 32),Z2367,Z3496⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R u114 Z2593 114),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),Z1958,(R u121 Z2935 121)⟩,⟨Z401,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2168,Z3210⟩,⟨Z605,Z1544,(R u43 Z2387 43),Z3603⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u114 Z2677 114),Z3934⟩⟩,⟨⟨⟨Z150,Z4117,Z150,Z150⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u121 Z2978 121)⟩,⟨Z465,(R u96 Z1431 96),(R u101 Z2304 101),Z3263⟩,⟨Z674,(R u96 Z1634 96),(R (R Z2434 u79 79) u107 107),Z3689⟩,⟨Z936,Z1818,(R u101 (R u85 Z2745 85) 101),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2832⟩,⟨⟨Z179,Z4159,Z179,Z179⟩,(R u56 Z1189 56),Z2048,(R u57 Z3111 57)⟩,⟨Z492,(R u85 Z1487 85),Z2348,Z3328⟩,⟨(R u15 Z744 15),(R u96 Z1655 96),Z2488,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨(R Z296 u69 69),(R u57 (R u27 Z1248 27) 57),Z2124,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z576,(R u96 Z1529 96),Z2371,Z3506⟩,⟨(R u96 Z817 96),Z1730,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨Z406,Z1331,(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z615 u108 108),Z1553,(R u15 Z2391 15),Z3637⟩,⟨Z897,(R u43 Z1774 43),(R u114 Z2687 114),Z3939⟩⟩,⟨⟨⟨Z156,Z4122,Z156,Z156⟩,(R u21 Z1142 21),Z2016,(R u121 Z2982 121)⟩,⟨Z471,Z1435,Z2325,Z3296⟩,⟨Z687,(R u96 Z1638 96),Z2444,Z3742⟩,⟨(R u27 Z945 27),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2768 56),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u101 Z1895 101),Z2852⟩,⟨⟨Z183,Z4166,Z183,Z183⟩,(R u56 Z1201 56),(R Z2060 u120 120),(R u57 Z3124 57)⟩,⟨Z498,Z1500,Z2354,Z3412⟩,⟨(R u15 Z779 15),Z1659,(R u114 Z2580 114),Z3895⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4081,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1065 85),(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨Z333,(R Z1282 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1536,Z2375,Z3522⟩,⟨(R u96 Z822 96),(R u114 Z1750 114),Z2641,Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4105,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨(R u65 Z441 65),Z1337,Z2276,Z3245⟩,⟨(R u15 Z619 15),(R u27 (R u15 Z1570 15) 27),(R u15 Z2398 15),Z3649⟩,⟨(R u114 Z922 114),Z1788,(R Z2698 u120 120),Z3948⟩⟩,⟨⟨⟨Z160,Z4136,Z160,Z160⟩,(R u85 Z1156 85),Z2022,Z3052⟩,⟨Z475,(R u96 Z1439 96),Z2333,(R u96 Z3303 96)⟩,⟨(R Z695 u142 142),(R u96 Z1643 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3765⟩,⟨Z959,Z1854,(R u114 Z2797 114),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,(R u101 (R Z1904 u69 69) 101),(R u56 Z2863 56)⟩,⟨Z187,(R u96 Z1219 96),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨Z502,Z1517,Z2361,Z3489⟩,⟨(R u15 Z786 15),(R u37 (R u1 Z1678 1) 37),(R u114 Z2589 114),Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4089,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u101 Z1939 101),(R u121 Z2931 121)⟩,⟨Z370,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u108 108),Z3206⟩,⟨Z594,(R u96 Z1540 96),Z2382,Z3551⟩,⟨(R u21 (R u1 Z847 1) 21),(R u114 Z1755 114),Z2645,Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨Z459,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3259⟩,⟨(R (R Z666 u69 69) u79 79),(R u96 Z1583 96),(R u15 Z2402 15),Z3665⟩,⟨(R u114 Z927 114),Z1810,(R u37 (R u21 Z2719 21) 37),Z3954⟩⟩,⟨⟨⟨Z164,Z4148,Z164,Z164⟩,(R u85 Z1167 85),(R u56 Z2028 56),(R Z3099 u108 108)⟩,⟨Z479,(R u21 Z1449 21),Z2340,Z3317⟩,⟨Z719,(R u96 Z1647 96),Z2475,Z3816⟩,⟨Z981,(R Z1868 u108 108),Z2806,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R u37 Z1885 37),(R u56 Z2815 56)⟩,⟨⟨Z176,Z4156,Z176,Z176⟩,Z1180,Z2042,(R Z3104 u108 108)⟩,⟨Z488,(R u85 Z1475 85),Z2345,Z3323⟩,⟨(R u15 Z728 15),(R u96 Z1652 96),Z2485,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1048 21),(R u37 Z1910 37),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨Z284,(R u57 (R u27 Z1239 27) 57),(R u121 Z2100 121),Z3167⟩,⟨Z510,(R Z1523 u32 32),Z2368,Z3500⟩,⟨Z814,Z1712,Z2594,Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4097,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨Z403,Z1320,(R Z2169 u108 108),Z3211⟩,⟨Z612,Z1545,(R u43 Z2388 43),Z3613⟩,⟨(R u85 (R u65 Z875 65) 85),(R u43 Z1770 43),Z2681,Z3935⟩⟩,⟨⟨⟨Z151,Z4118,Z151,Z151⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u121 Z2979 121)⟩,⟨Z466,(R u96 Z1432 96),(R u101 Z2311 101),Z3291⟩,⟨Z681,(R u96 Z1635 96),Z2435,Z3690⟩,⟨(R u27 Z941 27),Z1819,(R u101 (R u85 Z2746 85) 101),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2849⟩,⟨⟨Z180,Z4160,Z180,Z180⟩,(R u56 Z1192 56),Z2052,(R u57 Z3112 57)⟩,⟨Z495,(R u85 Z1490 85),Z2349,Z3351⟩,⟨(R (R u15 (R Z747 u11 11) 15) u143 143),(R u96 Z1656 96),(R Z2511 u50 50),Z3870⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4049,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1061 85),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨(R Z298 u69 69),(R u57 (R u27 Z1251 27) 57),Z2135,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z586 u11 11) u28 28) u140 140),(R u96 Z1530 96),Z2372,Z3517⟩,⟨Z818,(R Z1735 u50 50),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨(R u1 Z414 1),Z1333,(R (R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z616 u108 108),(R u27 (R u15 Z1565 15) 27),(R u15 Z2392 15),Z3641⟩,⟨(R Z906 u50 50),Z1775,(R u114 Z2688 114),Z3942⟩⟩,⟨⟨⟨Z157,Z4123,Z157,Z157⟩,(R u21 Z1143 21),(R u56 Z2017 56),(R u121 Z3026 121)⟩,⟨Z472,Z1436,Z2329,(R u96 Z3297 96)⟩,⟨Z689,(R u96 Z1640 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z946,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2769 56),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1033,(R u101 Z1896 101),(R Z2855 u120 120)⟩,⟨⟨Z184,Z4167,Z184,Z184⟩,(R Z1203 u32 32),(R Z2061 u120 120),Z3129⟩,⟨Z499,Z1506,Z2356,Z3415⟩,⟨(R u15 Z781 15),(R u37 (R u1 Z1666 1) 37),(R u114 Z2583 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨Z336,Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3198⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u96 Z1537 96),Z2377,Z3524⟩,⟨(R u96 Z823 96),(R u114 Z1752 114),Z2642,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4107,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R Z1983 u167 167),(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),Z1338,(R u37 Z2278 37),Z3247⟩,⟨(R u15 Z622 15),(R u27 Z1571 27),(R u43 Z2399 43),Z3651⟩,⟨Z923,Z1797,Z2700,Z3949⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,(R u85 Z1157 85),(R u56 Z2023 56),Z3083⟩,⟨Z476,Z1440,Z2335,(R u96 Z3306 96)⟩,⟨(R Z697 u142 142),(R u96 Z1644 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨Z968,(R Z1865 u108 108),(R u114 Z2798 114),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,Z1039,Z1905,(R u56 Z2869 56)⟩,⟨Z190,(R u96 Z1222 96),(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨Z503,Z1518,Z2362,Z3491⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u114 Z2590 114),Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R u121 Z2932 121)⟩,⟨(R Z376 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2165 u108 108),Z3207⟩,⟨Z596,(R u96 Z1541 96),(R u43 Z2383 43),Z3598⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,Z2646,Z3929⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2975 121)⟩,⟨Z460,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3260⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1588 96),Z2411,Z3666⟩,⟨(R u114 Z928 114),(R Z1813 u107 107),(R u37 (R u21 Z2720 21) 37),Z3955⟩⟩,⟨⟨⟨Z172,Z4149,Z172,Z172⟩,(R u85 Z1168 85),Z2029,Z3100⟩,⟨Z480,(R u21 Z1452 21),Z2341,Z3318⟩,⟨Z720,(R u96 Z1648 96),Z2476,Z3820⟩,⟨(R Z983 u91 91),(R Z1869 u108 108),(R u56 Z2811 56),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4022,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨Z177,Z4157,Z177,Z177⟩,Z1182,Z2044,Z3105⟩,⟨Z489,(R u85 Z1478 85),Z2346,Z3325⟩,⟨(R u15 Z734 15),(R u96 Z1653 96),(R Z2486 u108 108),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1057 21),(R u37 Z1911 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z287,(R u57 Z1242 57),(R Z2112 u107 107),Z3168⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R Z1524 u32 32),Z2369,Z3501⟩,⟨(R u96 Z815 96),Z1723,Z2610,Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4098,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨Z404,Z1325,(R u43 Z2181 43),Z3227⟩,⟨(R Z613 u108 108),Z1546,(R u43 (R u15 Z2389 15) 43),Z3632⟩,⟨Z883,Z1771,Z2682,Z3937⟩⟩,⟨⟨⟨Z153,Z4119,Z153,Z153⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z469,(R u96 Z1433 96),(R u101 Z2313 101),Z3293⟩,⟨Z683,(R u96 Z1636 96),Z2437,Z3691⟩,⟨Z943,Z1822,Z2753,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1892 101),Z2850⟩,⟨⟨Z181,Z4161,Z181,Z181⟩,Z1194,Z2055,(R u57 Z3117 57)⟩,⟨Z496,(R u85 Z1493 85),Z2351,Z3352⟩,⟨Z777,(R u96 Z1657 96),(R u121 (R u114 Z2516 114) 121),Z3871⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨(R u15 Z305 15),(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z1532,Z2373,Z3519⟩,⟨(R u96 Z819 96),(R Z1737 u50 50),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨(R (R Z429 u11 11) u137 137),Z1335,(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z617 u108 108),(R u27 Z1566 27),(R u43 Z2394 43),Z3644⟩,⟨(R Z908 u50 50),(R u43 Z1782 43),(R u114 Z2689 114),Z3943⟩⟩,⟨⟨⟨Z158,Z4134,Z158,Z158⟩,(R u21 Z1144 21),(R u56 Z2019 56),(R u121 Z3027 121)⟩,⟨Z473,(R u96 Z1437 96),Z2330,(R u96 Z3300 96)⟩,⟨Z690,(R u96 Z1641 96),(R (R Z2457 u44 44) u176 176),Z3749⟩,⟨(R u27 Z954 27),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2778 u50 50),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,(R u101 Z1898 101),(R Z2856 u120 120)⟩,⟨Z185,(R u96 Z1213 96),Z2064,(R u121 Z3132 121)⟩,⟨Z500,Z1507,Z2358,Z3417⟩,⟨(R u15 Z782 15),(R u37 (R u1 Z1672 1) 37),(R u114 Z2586 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4085,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z352 u69 69) u79 79),Z1293,Z2150,Z3204⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1538 96),Z2379,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),Z1753,Z2643,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z2945 121)⟩,⟨(R u65 Z446 65),Z1339,(R u37 Z2281 37),Z3256⟩,⟨Z650,(R u27 (R u15 Z1572 15) 27),(R u43 (R u15 Z2400 15) 43),Z3661⟩,⟨(R u114 Z924 114),Z1798,(R u37 (R u21 Z2710 21) 37),Z3950⟩⟩,⟨⟨⟨Z162,Z4139,Z162,Z162⟩,(R u85 Z1159 85),(R u56 Z2025 56),Z3087⟩,⟨Z477,(R Z1444 u91 91),Z2336,(R u96 Z3309 96)⟩,⟨Z715,(R u96 Z1645 96),Z2463,Z3773⟩,⟨Z969,(R Z1866 u108 108),Z2799,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1040,(R u37 Z1906 37),(R u56 Z2875 56)⟩,⟨Z191,(R u96 Z1225 96),(R u57 (R u43 Z2076 43) 57),(R u121 Z3144 121)⟩,⟨Z504,Z1519,Z2365,Z3493⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u114 Z2591 114),Z3906⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u121 Z2933 121)⟩,⟨(R Z377 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2166 u108 108),Z3208⟩,⟨Z597,(R u96 Z1542 96),Z2385,Z3601⟩,⟨(R u85 (R u65 Z862 65) 85),(R u114 Z1758 114),(R u114 Z2675 114),Z3931⟩⟩,⟨⟨⟨Z148,Z4113,Z148,Z148⟩,Z1129,(R u101 Z1995 101),(R u121 Z2976 121)⟩,⟨Z462,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3261⟩,⟨Z671,(R (R Z1605 u79 79) u91 91),Z2416,Z3668⟩,⟨(R u114 Z929 114),(R Z1815 u107 107),(R u101 (R u85 Z2736 85) 101),Z3956⟩⟩,⟨⟨⟨Z173,Z4151,Z173,Z173⟩,(R u85 Z1169 85),(R u56 Z2030 56),(R Z3101 u108 108)⟩,⟨Z481,(R u21 Z1456 21),Z2342,Z3319⟩,⟨Z721,(R u96 Z1649 96),(R Z2482 u108 108),Z3821⟩,⟨(R Z988 u91 91),(R Z1870 u108 108),(R u56 Z2812 56),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
