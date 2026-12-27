import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2720462 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 14362894422) (lf 548869) (lf 548869)) (lf 4228259887) (lf 16040714439) (lf 9372026984762365821102)) (node (lf 9961593105863934074886) (lf 103366241173652) (lf 1108007568553951382) (lf 1153060608667254972)) (node (lf 87970997764232) (lf 69823216672815) (lf 123710025162959) (lf 3260747)) (node (lf 99517413531813) (lf 15503909063) (lf 7047274597) (lf 15033172003))) (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 12819226767) (lf 132506252353743) (lf 132507057660081)) (node (lf 1543675923) (lf 12819325083) (lf 53332555817045) (lf 141304359002305)) (node (lf 1286173) (lf 106115691421873) (lf 123710025212065) (lf 3342703)) (node (lf 127005338443943) (lf 127557309087880) (lf 893035) (lf 15436415078))) (node (node (node (lf 13355786375) (lf 139652339056726) (lf 13355786375) (lf 13355786375)) (lf 132504104607919) (lf 6107619411) (lf 2023651)) (node (lf 10182836931262867980292) (lf 106115557187741) (lf 139103322218709) (lf 3326211)) (node (lf 1318945) (lf 565315) (lf 57731139018789) (lf 123154966773776)) (node (lf 8560081976655523119240) (lf 1925339) (lf 139104396091597) (lf 15772057652))) (node (node (node (lf 11342520453) (lf 131956831289446) (lf 11342520453) (lf 11342520453)) (lf 3959857203) (lf 117112082825364) (lf 13946306040904549089338)) (node (lf 117110136283269) (lf 9298023808194401632412) (lf 6510338139) (lf 3178801)) (node (lf 123708011454621) (lf 15369674949) (lf 61029942616135) (lf 117658213859356)) (node (lf 7315267629) (lf 15906611405) (lf 69826438291503) (lf 17046683702)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 3154436111) (lf 16040714383) (lf 62129856946225)) (node (lf 113261375783055) (lf 30239992635415) (lf 1794139) (lf 69827176546366)) (node (lf 10738630792) (lf 140200686117039) (lf 140202699579599) (lf 3211601)) (node (lf 125905424130181) (lf 118211393151111) (lf 132506789404901) (lf 16107044899))) (node (node (node (lf 11074117765) (lf 14227955796) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 14027432081) (lf 8892402629997261095088)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 53332555767837) (lf 141304224686305)) (node (lf 103914654638235) (lf 141300197744801) (lf 1153045214564942032) (lf 3277179)) (node (lf 126455515512999) (lf 745551) (lf 1941739) (lf 2064552))) (node (node (node (lf 11208417415) (lf 15772418144) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 14295916691) (lf 2056403)) (node (lf 14295408787) (lf 139100906021021) (lf 139103322218653) (lf 3277083)) (node (lf 4362346513) (lf 1614019) (lf 468429893160960036) (lf 15771762704)) (node (lf 483373) (lf 6241787981) (lf 139104127590573) (lf 12885426230))) (node (node (node (lf 1187977) (lf 16108052592) (lf 1187977) (lf 1187977)) (lf 12550840499) (lf 52232641372183) (lf 17114816731)) (node (lf 5838659603) (lf 4362592315) (lf 69825498701903) (lf 3350935)) (node (lf 1008911880453062800) (lf 117111747289221) (lf 495453140528414790) (lf 10469859356)) (node (lf 11879686309) (lf 1695823) (lf 140203907735783) (lf 117660629778496)))) (node (node (node (node (lf 1597575) (lf 1925187) (lf 1597575) (lf 1597575)) (lf 4058562945784431820814) (lf 62128917192781) (lf 508967238281003056)) (node (lf 114909770817679) (lf 34088551759894) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 120407060603027) (lf 35738356260913) (lf 1843297) (lf 3318163)) (node (lf 1026915284316102788) (lf 14027382981) (lf 132506789404841) (lf 1376310))) (node (node (node (lf 7231862348606289805445) (lf 139652204838996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446957) (lf 15101206673) (lf 1007715)) (node (lf 1220629) (lf 33539064504349) (lf 12839352759550854397980) (lf 1157564758318907584)) (node (lf 121508719763613) (lf 141300197630113) (lf 1153045214564843680) (lf 11275468816)) (node (lf 128104447402149) (lf 1695949) (lf 1941613) (lf 12080144436))) (node (node (node (lf 9731907719) (lf 126459138850916) (lf 9731907719) (lf 9731907719)) (lf 106114751733905) (lf 1744981) (lf 1728691)) (node (lf 12147990677) (lf 106115557073053) (lf 139103053652125) (lf 3309863)) (node (lf 53328528777233) (lf 1613893) (lf 130307766132933) (lf 10469269532)) (node (lf 1532077) (lf 7315628109) (lf 9298226494919463764140) (lf 14362001462))) (node (node (node (lf 95118293082253) (lf 17047576702) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 51682885550102) (lf 141304224653533)) (node (lf 5838921751) (lf 69823350956087) (lf 6376087639) (lf 3342661)) (node (lf 811043) (lf 1630279) (lf 9076870068535266394310) (lf 139648446742556)) (node (lf 12684992677) (lf 6375989319) (lf 140203907735727) (lf 12885778496)))) (node (node (node (node (lf 2483200005) (lf 2064451) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 12396716465226540220432) (lf 141303419363565)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 119857237680274) (lf 35738289143840) (lf 53332622934048) (lf 3342701)) (node (lf 56628540137479) (lf 127557309087940) (lf 15638241449) (lf 14228455508))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 1728595) (lf 811059)) (node (lf 29139004465157) (lf 33538661785629) (lf 139103053766869) (lf 3195139)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 15504023779) (lf 9664225296)) (node (lf 128104984289445) (lf 1695939) (lf 13429720636300764741676) (lf 123157382692916))) (node (node (node (lf 11342520455) (lf 16913301604) (lf 11342520455) (lf 11342520455)) (lf 8855234388183685070992) (lf 50583239688212) (lf 16577781975)) (node (lf 14295670933) (lf 139100905971885) (lf 9298167940976408625308) (lf 3244331)) (node (lf 12953329821) (lf 11953940561512599404548) (lf 1044961022799544484) (lf 105563585773596)) (node (lf 1925307) (lf 14027432077) (lf 62129856897071) (lf 876598))) (node (node (lf 918828891648401540) (lf 29140413874196) (lf 118211661586583) (lf 1153060609606910172)) (node (lf 117657878806662) (lf 4228341815) (lf 8523604055) (lf 3342663)) (node (lf 55528357404677) (lf 12027736546106338197510) (lf 9076870068535266164902) (lf 12885426211)) (node (lf 15906349229) (lf 14966989007) (lf 131407143362735) (lf 139650862661696))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 3288719375) (lf 13893165199) (lf 9372022478413690945710)) (node (lf 113809185431687) (lf 99517749035156) (lf 1108003719927611542) (lf 2089087)) (node (lf 10738647188) (lf 8523341879) (lf 140202833862871) (lf 3293515)) (node (lf 125905692598437) (lf 14430036103) (lf 7584161895) (lf 15301640227))) (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 123709085573265) (lf 141303419117745)) (node (lf 3025491222364862709779) (lf 16845889723) (lf 53332555816989) (lf 141304358904033)) (node (lf 51131384569883) (lf 106115691421857) (lf 141302345490593) (lf 3252619)) (node (lf 127004935774343) (lf 127557309071496) (lf 909419) (lf 1376363))) (node (node (node (lf 10134610055) (lf 125359358771296) (lf 10134610055) (lf 10134610055)) (lf 132503030849681) (lf 5839151123) (lf 2023635)) (node (lf 10182981046450943836164) (lf 139101174472891) (lf 123709890928797) (lf 3350935)) (node (lf 2214830097) (lf 581699) (lf 59930162274341) (lf 125353990062096)) (node (lf 1044928033423917192) (lf 1053962173398220994) (lf 139104396091565) (lf 131953475846196))) (node (node (node (lf 1122437) (lf 16913317990) (lf 1122437) (lf 1122437)) (lf 3557187603) (lf 990909030104334484) (lf 17114833147)) (node (lf 7822230220957683957892) (lf 9298010295745849426076) (lf 53332690001999) (lf 3211569)) (node (lf 12953329809) (lf 14295801989) (lf 61029942616103) (lf 123155772080156)) (node (lf 4094009381) (lf 14832738445) (lf 69826438094895) (lf 12885450816)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 1712209) (lf 62129856716849)) (node (lf 113261375774854) (lf 34088551858214) (lf 6376104027) (lf 69827176415294)) (node (lf 1269787) (lf 105565935583406) (lf 1008928926708973774) (lf 3178845)) (node (lf 125906229502117) (lf 127007486173319) (lf 15638257893) (lf 2064419))) (node (node (node (lf 11074183301) (lf 15772319828) (lf 11074183301) (lf 11074183301)) (lf 35737416622097) (lf 132506252353741) (lf 9445818464107209818288)) (node (lf 12013723795) (lf 1548349) (lf 53332555702301) (lf 141304224686273)) (node (lf 103914386186381) (lf 106115557105825) (lf 1013431976714698912) (lf 3309947)) (node (lf 126455515504774) (lf 876623) (lf 1958123) (lf 17047027838))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 14698602707) (lf 2056371)) (node (lf 99516339626131) (lf 106115557138605) (lf 139103053717709) (lf 3178789)) (node (lf 6509830161) (lf 1630403) (lf 486444291670442020) (lf 131951059927056)) (node (lf 876591) (lf 7315529805) (lf 139104127393965) (lf 548918))) (node (node (node (lf 11342585993) (lf 2064491) (lf 11342585993) (lf 11342585993)) (lf 12148170899) (lf 51682885648454) (lf 17114816699)) (node (lf 47832446984211) (lf 69823350956091) (lf 6510338127) (lf 3178821)) (node (lf 303139) (lf 125907840311429) (lf 495453140528414758) (lf 15771861020)) (node (lf 12685025453) (lf 5436465223) (lf 132507192058063) (lf 123158187999296)))) (node (node (node (node (lf 1597587) (lf 1925315) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 53331750395921) (lf 508967238012370992)) (node (lf 114910844690577) (lf 1531963) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 120409073885339) (lf 35738356162593) (lf 53332690051153) (lf 3342697)) (node (lf 1026919682631049348) (lf 14027382921) (lf 15638257833) (lf 12886278208))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 16174948497) (lf 1007699)) (node (lf 29139004465171) (lf 35738221977645) (lf 123709890978005) (lf 1157563658807279808)) (node (lf 121506572181645) (lf 869299194305052832) (lf 1153045214430625952) (lf 98965710602256)) (node (lf 97318121824393) (lf 1679555) (lf 62129722662989) (lf 13087703092))) (node (node (node (lf 9731907719) (lf 15301697636) (lf 9731907719) (lf 9731907719)) (lf 132504104607913) (lf 50583239802948) (lf 1126035161941164210)) (node (lf 14295474325) (lf 139101174472877) (lf 8265136760400524181660) (lf 3326247)) (node (lf 53330676293661) (lf 55531042086981) (lf 130307497435301) (lf 11275567132)) (node (lf 1925293) (lf 14027432133) (lf 1957999) (lf 15033172022))) (node (node (node (lf 112710479126669) (lf 16913399920) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 423386199232135190) (lf 141304224653501)) (node (lf 47832446984199) (lf 4362592303) (lf 8523604059) (lf 3211591)) (node (lf 1351717) (lf 56630687948871) (lf 9076870068535266394278) (lf 1376291)) (node (lf 11611185293) (lf 7449731143) (lf 132507191861423) (lf 15772155968)))) (node (node (node (node (lf 4630683653) (lf 2064579) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 15101206735) (lf 132507192107217)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 16846119067) (lf 9408965512754617893054)) (node (lf 119859250954395) (lf 292768064666468384) (lf 436900847076114464) (lf 3211631)) (node (lf 10846928735012479320070) (lf 114362498449544) (lf 16175145129) (lf 14362673238))) (node (node (node (lf 9597689991) (lf 15772336214) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 5839167571) (lf 679987)) (node (lf 46731190509573) (lf 11658630518499585654812) (lf 121510733455517) (lf 3227907)) (node (lf 6375612439) (lf 1153027620231053472) (lf 1053968771944571074) (lf 13087408144)) (node (lf 128104447385737) (lf 1794255) (lf 139104396091621) (lf 125356405981236))) (node (node (node (lf 9731907717) (lf 139653278580836) (lf 9731907717) (lf 9731907717)) (lf 8855301943827497320592) (lf 121510330671253) (lf 2056315)) (node (lf 99516339626117) (lf 139100905971869) (lf 1826911) (lf 3260715)) (node (lf 15100813469) (lf 14295867589) (lf 1062975421309026468) (lf 10469531676)) (node (lf 128655344124076) (lf 14832738501) (lf 69826572574799) (lf 1925174))) (node (node (lf 918828892453707908) (lf 32988905898004) (lf 122609976533143) (lf 1153060609606910140)) (node (lf 10805764245) (lf 69823216705591) (lf 8523604047) (lf 3162443)) (node (lf 55528894275589) (lf 14430101703) (lf 9076870067985174806694) (lf 548899)) (node (lf 15906218125) (lf 16040730831) (lf 140203773255855) (lf 14227767363))))) (node (node (node (node (node (lf 548871) (lf 15033983072) (lf 548871) (lf 548871)) (lf 7449485359) (lf 16040845519) (lf 1974385)) (node (lf 113811198713999) (lf 846776247694688404) (lf 1108007568553853078) (lf 69827243663423)) (node (lf 10067542152) (lf 8523341871) (lf 140202833862863) (lf 3342667)) (node (lf 99517145063557) (lf 15503777927) (lf 7584161893) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (lf 16040452239) (lf 15101206733) (lf 9445818464107210014928)) (node (lf 10134659219) (lf 12550824091) (lf 51133398294557) (lf 141304358904001)) (node (lf 88521223397525) (lf 106115691323553) (lf 123709890896033) (lf 3187075)) (node (lf 127005338427527) (lf 876621) (lf 876643) (lf 1925288))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 106114751766697) (lf 14430150867) (lf 2023603)) (node (lf 10537312403) (lf 103916399665309) (lf 139103322218701) (lf 3211535)) (node (lf 4362346525) (lf 680003) (lf 486445941139456068) (lf 126453501706256)) (node (lf 1044931881915957384) (lf 1679437) (lf 132507057627309) (lf 16912908340))) (node (node (node (lf 11342520453) (lf 139653412798566) (lf 11342520453) (lf 11342520453)) (lf 3959873587) (lf 120960574849172) (lf 16980599003)) (node (lf 1237015) (lf 1564735) (lf 69825498701911) (lf 3326257)) (node (lf 15100813457) (lf 15369543813) (lf 56631493189671) (lf 125354795368476)) (node (lf 7315234853) (lf 15906480269) (lf 110620845065368920025317422) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 4228243471) (lf 62128917192783) (lf 62129722499121)) (node (lf 1187857) (lf 34088551858198) (lf 8255152219) (lf 69826371108926)) (node (lf 6107144219) (lf 139650796044462) (lf 1144037465621479630) (lf 3277149)) (node (lf 125906229436549) (lf 127008023044231) (lf 128108608659625) (lf 17046683683))) (node (node (node (lf 13221666949) (lf 131955623329876) (lf 13221666949) (lf 13221666949)) (lf 62126769446959) (lf 123709085556881) (lf 9445818464106941382832)) (node (lf 12013756563) (lf 35738222026805) (lf 51132995575837) (lf 141304224555201)) (node (lf 103914654638229) (lf 141300197728433) (lf 1153045214564941984) (lf 3342715)) (node (lf 97318121824421) (lf 745539) (lf 1925347) (lf 12080037940))) (node (node (node (lf 13356032135) (lf 16913268832) (lf 13356032135) (lf 13356032135)) (lf 132504104607917) (lf 14430134419) (lf 1859795)) (node (lf 117110136283283) (lf 106115557138589) (lf 121510330736797) (lf 3211559)) (node (lf 6510092321) (lf 1728707) (lf 486445941139210276) (lf 16912613392)) (node (lf 10994736881380318609442) (lf 6241755205) (lf 8855504637150434525356) (lf 1597494))) (node (node (node (lf 1384585) (lf 2064619) (lf 1384585) (lf 1384585)) (lf 12550824083) (lf 51682885648406) (lf 16846119099)) (node (lf 3691175943) (lf 35738356211759) (lf 8523620447) (lf 3227973)) (node (lf 319523) (lf 125908377182341) (lf 468430992672604198) (lf 131951865233436)) (node (lf 11879686285) (lf 6376005711) (lf 132507192058031) (lf 125357211287616)))) (node (node (node (node (lf 106662426886276) (lf 16107044931) (lf 106662426886276) (lf 106662426886276)) (lf 12819243183) (lf 62128917192721) (lf 508966138500743216)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 14967070931) (lf 9445881521099733975230)) (node (lf 120409073868947) (lf 292768064666468384) (lf 53332622934096) (lf 3178861)) (node (lf 1368103) (lf 15638077637) (lf 16175145189) (lf 1376323))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 132506252353681) (lf 1007667)) (node (lf 46731190509587) (lf 35738221977629) (lf 139103322218715) (lf 3162371)) (node (lf 8117288054694580748428) (lf 1153027620231151792) (lf 1859683) (lf 9664118800)) (node (lf 128104984289447) (lf 1794253) (lf 62129722662957) (lf 116560312827956))) (node (node (node (lf 11342520455) (lf 15772450916) (lf 11342520455) (lf 11342520455)) (lf 132503030800529) (lf 50583239802900) (lf 17114783975)) (node (lf 12147925125) (lf 139101174472861) (lf 9298167940976811344028) (lf 3162411)) (node (lf 53330676293649) (lf 55531042021381) (lf 1062977070778040516) (lf 98966515908636)) (node (lf 1532079) (lf 14832771277) (lf 69826572574823) (lf 15301640246))) (node (node (node (lf 112710479093893) (lf 139654083887216) (lf 112710479093893) (lf 112710479093893)) (lf 32988906012708) (lf 122609976631495) (lf 141304224522429)) (node (lf 14429642899) (lf 69823350956079) (lf 69825364418639) (lf 3227975)) (node (lf 29140078338053) (lf 56630687883271) (lf 8781695141208057757862) (lf 12080021539)) (node (lf 15906218149) (lf 7449862223) (lf 140203773452495) (lf 131954281152576)))) (node (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 16174948559) (lf 141303419363505)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 9224371956933029675162) (lf 141304359002353)) (node (lf 981886983818403986) (lf 35738289045536) (lf 53332622835744) (lf 3244399)) (node (lf 10847144907794593103878) (lf 1044949476048404616) (lf 1080992019110461608) (lf 15033761888))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 132503030849705) (lf 6107603027) (lf 67076786634802)) (node (lf 46732801187861) (lf 11658617006051033448476) (lf 139103053766813) (lf 3252619)) (node (lf 423355958903881742) (lf 1153027620096835744) (lf 1876069) (lf 116557896908816)) (node (lf 792726454291169416) (lf 1925327) (lf 132507057823949) (lf 126455917625396))) (node (node (node (lf 92918464454789) (lf 15435915366) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 120960574963908) (lf 8523833435)) (node (lf 117108525670533) (lf 139100905906333) (lf 53332690034775) (lf 3309867)) (node (lf 106113677893777) (lf 15369609413) (lf 1062977070777794724) (lf 13087506460)) (node (lf 3288703013) (lf 15906480325) (lf 69826572574767) (lf 16107044918))) (node (node (lf 1171471) (lf 103915996881045) (lf 1108007568553951430) (lf 1153060609606779068)) (node (lf 10805747849) (lf 8523341883) (lf 123710025195735) (lf 3195211)) (node (lf 10773132750418740527108) (lf 15503843527) (lf 1908841) (lf 1597475)) (node (lf 1433647) (lf 14027448463) (lf 9372026984762366017742) (lf 14228676692))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 14966972559) (lf 62129856946257)) (node (lf 113259362508934) (lf 103366241058964) (lf 9076798001593970114710) (lf 69827176546398)) (node (lf 10738647176) (lf 140200686117051) (lf 140202699612375) (lf 3178833)) (node (lf 125906229469349) (lf 127008023109831) (lf 1621357445551800420) (lf 1925155))) (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (lf 8781505959783715618958) (lf 16174948557) (lf 9445818464107210014896)) (node (lf 10403094675) (lf 16845856923) (lf 53332555767885) (lf 141304358772929)) (node (lf 88521223397517) (lf 141300197744817) (lf 141302345474209) (lf 3219847)) (node (lf 95668787273862) (lf 647235) (lf 1007723) (lf 16107503728))) (node (node (node (lf 13355835527) (lf 15033262176) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 14698586323) (lf 2056419)) (node (lf 12147925139) (lf 139100906021045) (lf 123709890863261) (lf 3178773)) (node (lf 6509830173) (lf 811075) (lf 486445941139456036) (lf 9664552976)) (node (lf 1044931881915941000) (lf 5436448837) (lf 139104127590605) (lf 139650057355316))) (node (node (node (lf 11342585993) (lf 16107044971) (lf 11342585993) (lf 11342585993)) (lf 3691405331) (lf 1761367) (lf 16980598971)) (node (lf 3691175955) (lf 35738356244535) (lf 6510338135) (lf 3277117)) (node (lf 15101075617) (lf 125908377247941) (lf 61029808136231) (lf 126454307012636)) (node (lf 7315365933) (lf 8707854109071898083468) (lf 110621361578709332567638062) (lf 116561118134336)))) (node (node (node (node (lf 1204359) (lf 876611) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 53331750412305) (lf 508967238281003088)) (node (lf 44533509398543) (lf 30239925518358) (lf 4501428942933745877018) (lf 141304358887647)) (node (lf 10404369013426366930962) (lf 1581121) (lf 1144036915530088654) (lf 3293533)) (node (lf 810742502202318980) (lf 8486466157489704943750) (lf 16175145191) (lf 12080971828))) (node (node (node (lf 13221798021) (lf 16913170516) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 16175079633) (lf 9445818463007429755056)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 12839366271999406604316) (lf 141303419248833)) (node (lf 121506840682645) (lf 141300197728417) (lf 9445746397716005126304) (lf 85771570872336)) (node (lf 92919941079177) (lf 12175328519692063703106) (lf 2056427) (lf 105565196386356))) (node (node (node (lf 7305658333200028598407) (lf 139653010145376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 14698569875) (lf 1859763)) (node (lf 10537312389) (lf 139101174472885) (lf 139103053717661) (lf 3227943)) (node (lf 35736342732817) (lf 1859779) (lf 130307497681093) (lf 139647641436176)) (node (lf 1433773) (lf 7315497029) (lf 9298240007368015970476) (lf 14227767350))) (node (node (node (lf 86321394720901) (lf 17046683755) (lf 86321394720901) (lf 86321394720901)) (lf 102266662445202) (lf 47834259308566) (lf 139105067180221)) (node (lf 5838659591) (lf 4362592311) (lf 69825364451415) (lf 3260741)) (node (lf 417827) (lf 8412670172895966150788) (lf 131407277777063) (lf 16912711708)) (node (lf 15906250925) (lf 7449747535) (lf 140203907735759) (lf 126456722931776)))) (node (node (node (node (lf 1089541) (lf 16107724912) (lf 1089541) (lf 1089541)) (lf 11879702671) (lf 12396644407632502292496) (lf 132507192107241)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 102265051635858) (lf 35738289143856) (lf 436900847076114464) (lf 3309933)) (node (lf 56628540203047) (lf 14027366537) (lf 132506789388457) (lf 1597608))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 8855446076609906966672) (lf 811091)) (node (lf 46732801122323) (lf 35738221912093) (lf 123709890977949) (lf 3187075)) (node (lf 8117414157133615939732) (lf 1153027620231151776) (lf 6913040483) (lf 105562780467216)) (node (lf 97318121808009) (lf 1925325) (lf 13429734148749316948012) (lf 117659824472116))) (node (node (node (lf 1122439) (lf 131956697071716) (lf 1122439) (lf 1122439)) (lf 8855301943827497320616) (lf 46734747664404) (lf 17114783959)) (node (lf 14295408773) (lf 103915996946589) (lf 9298167940976811278492) (lf 3195179)) (node (lf 10805813393) (lf 11953868503918561476612) (lf 1062977070778040484) (lf 10469425180)) (node (lf 1925295) (lf 15906513101) (lf 62129856897103) (lf 15435874358))) (node (node (node (lf 774704907479523460) (lf 17047715966) (lf 774704907479523460) (lf 774704907479523460)) (lf 32988906012692) (lf 122609976631447) (lf 139104127525053)) (node (lf 14429642887) (lf 8523358271) (lf 6376054863) (lf 3293511)) (node (lf 55528894341157) (lf 12027664488512300269574) (lf 9076843046387410583718) (lf 442403)) (node (lf 12684992653) (lf 14027448519) (lf 140203773452463) (lf 16913006656)))) (node (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 14027448465) (lf 132507191877809)) (node (lf 7674638256168252833928) (lf 16845873339) (lf 1810525) (lf 141304359002337)) (node (lf 119859250946194) (lf 35738154827808) (lf 53332488618016) (lf 3285391)) (node (lf 96218610196615) (lf 127556637982856) (lf 1925227) (lf 15302197348))) (node (node (node (lf 11208302727) (lf 16913186902) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 5704933395) (lf 2056439)) (node (lf 46732801122309) (lf 106115557187765) (lf 123709890928845) (lf 3293443)) (node (lf 423372451980984334) (lf 1597507) (lf 55531981545509) (lf 117657408552976)) (node (lf 1044931881915957412) (lf 1794243) (lf 132507057823917) (lf 12080472116))) (node (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 3691421747) (lf 120960574963860) (lf 8523833403)) (node (lf 117110136348821) (lf 7084401006900703232156) (lf 69825498701915) (lf 3326251)) (node (lf 123705863938193) (lf 13758931077) (lf 1892455) (lf 116558702215196)) (node (lf 4094042157) (lf 13758931085) (lf 69826438291535) (lf 2064438))) (node (node (lf 1140973575) (lf 103366241173668) (lf 999917328870719638) (lf 1139548160517701820)) (node (lf 87970997764232) (lf 4228309039) (lf 140202833862875) (lf 3244363)) (node (lf 10773348923200854310916) (lf 13893165191) (lf 62129454243941) (lf 14362001443)) (node (lf 3288719399) (lf 14966972615) (lf 8855513644349823500462) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc62330c5a70cc1 0x21ee0a2887985de 0x21f61b984e308d5 0x21fe3eb85830fb9) (w 0x220606d8185050d 0x76a441c43b08d9 0x1a2a183c3070612 0x164c1ce48858c66)) (q (w 0x22263538532910f 0x11f2445c2cd0501 0x5fa446c6570a12 0x1c35a86b70d96) (w 0x22462ea8688911f 0x224e32186490d21 0x49609280a7022d 0x4d409c829d023d))) (q (q (w 0x225e31a828c912b 0x18ec23648998d16 0x19e4324845e9137 0x227e12f828c913b) (w 0x198c33c48a181e2 0x229632b84809147 0x10ec453c0f108dd 0x22ae27c846c9153)) (q (w 0x1212456c43b01e2 0xdec23fc47f0c86 0xd8c23044858a02 0x1eea458c0e1115f) (w 0x22ce3e187c50b76 0x15a245ac63f0cf1 0x1a8433e48b78a6e 0x36422f48b98cc6)))) (q (q (q (w 0x22f62dd88a29177 0x19f245fc7f50fda 0xb3c45c48c18cc6 0x231621d846a9187) (w 0x19f2463c6a70a59 0x232634f866305b2 0x13a465c5830c25 0x16642aa48cd8706)) (q (w 0x23461c08576919f 0x1172469c3810905 0x10ec22b48d586b6 0x2366331867a91af) (w 0x1a2a46dc38308fd 0x140c46d48dd85e2 0x238634f88c091bf 0x76a471c5811085))) (q (q (w 0x3643af48e58302 0x191414048e78eaa 0x23ae12281da91d3 0xa2a476c25f04f1) (w 0x1192104c20d0412 0x94c19e420d86b6 0x23c6217853291df 0x19fa479c2e50639)) (q (w 0x1e3a47ac49f0b62 0x1f3a47bc79901b2 0x1a0247cc7ad01b2 0x36441848fb8b76) (w 0x36441648fd8f8e 0x1c4438148ff8f86 0x24060e683af0dba 0xa02481c5f103b5))))) (q (q (q (q (w 0x241e066890584d6 0x52484c2530669 0x17c4313490b8706 0xb3c33e490d8b76) (w 0x2446155867c921f 0x1b7e0e686c30dbd 0x117a489c159020d 0x1340e14915888a)) (q (w 0x2466442846a922f 0xb3c0c083070669 0x247616d867c9237 0x1ed248fc66703b5) (w 0x239e47380d101a6 0x117a490c5d50d19 0xf4c1d04923899e 0x7a40ed4925873e))) (q (q (w 0x24a62e08680924f 0x139428e492b89a2 0x1ee40b387ae925b 0x242e1a5890a925f) (w 0x24c641181670fcd 0x24ce41981670fd1 0x1faa49ac253038d 0x19f249bc15b02b2)) (q (w 0x13f446d45238a46 0x24ee32e868a9273 0x9fa49ec6650939 0x131433e493f8ca2) (w 0x250e26285289283 0x115a4a2c5bb0c4d 0x1b740e649478c76 0x252626088e08dbb)))) (q (q (q (w 0x252e2c981a30389 0x18924a6c4c91239 0xf6c1e1494f87ba 0x14c429983ff0922) (w 0x113c088849c92a3 0x25562e9868c92a7 0x255e1228181038d 0x25662e182490c5d)) (q (w 0x7124adc88508d9 0x3e40ed80490472 0x25764ab80ab04d2 0x257e0ac80d10211) (w 0x25862cd82530389 0x258e0ac82d50679 0x4024b2c4cd0419 0x1a4083496780d2))) (q (q (w 0x25ae177831692d3 0x4124b6c2f10515 0x4224b7c0e50162 0xd842ac4971819e) (w 0x19b6336865292e7 0xc724bac63b04ed 0x25e60a6897785ee 0x1aea4bdc6630d21)) (q (w 0x1c36c897d8e46 0x7bc0fa81c692ff 0xb640ed49818b9e 0x25f437f4983858e) (w 0xa0a4bec3af000e 0x97c13a48e591ca 0x261e39186fe930b 0x14724c4c4e508d5)))))) (q (q (q (q (q (w 0x9a40ed498b89da 0x263e2e38554931b 0x155a4c8c2ab0635 0x199c32949938b8e) (w 0xaac140499584da 0x266631c828a932f 0x76a4cdc25f0515 0x22a16ec2c905ba)) (q (w 0x1b0c360421d843a 0x114c31b85448d83 0x114c1a885548d87 0x32e0658904933b) (w 0x2416172865b0d15 0x194a4cfc2f11335 0x2f422a49a18cca 0xa2a4d2c4a91347))) (q (q (w 0x18924d3c25f0606 0x17444d4c62d03de 0x19ac0ed49ab8c4a 0x26b620a851c8cd7) (w 0x1a4d7c40b0a3d 0x115235dc6bd0d76 0x84c19a46bd8876 0x18ec22a49b18436)) (q (w 0xf5c2e849b384f2 0x76a2e8c6270c5a 0x25fc0e649b58342 0x26de136865292ff) (w 0x151236cc6d90399 0x1bfc1d749b98c62 0x26ee15f81da8dff 0xb1616b82c503b5)))) (q (q (q (w 0x16bc325829f11c9 0xb5e0e8830a853f 0x2652123c24703b5 0x251c13c48e5889a) (w 0x26f60f88280932b 0x2372137c0ad04dd 0x27064b689bf8c6a 0x155a4e1c06f0271)) (q (w 0x18d434549c58b92 0x1adc35a8006938f 0x1ade25484548d6b 0x19aa4e4c4a90a31) (w 0x113c329466b8b5e 0x273626d85189397 0xa424e7c35108a5 0x182c28f49d185de))) (q (q (w 0x198c34949d3863a 0x275e254875693ab 0x21024ecc25f051d 0xdb42ac49db89ce) (w 0x277e038809a93bb 0x11924f0c4e70a39 0x2c423149e386da 0x1e6c27287aa93cb)) (q (w 0x2f425486bc93cf 0x27ae02d809693d3 0x11524f6c2ef1335 0x111424049ef8162) (w 0x27ce034810893e3 0x4224f5c06f13d5 0x53428c49f580da 0x26ee16589ba93ef))))) (q (q (q (q (w 0x1a2a4fcc1410631 0x27f627c89fb85ee 0x27fe31683d70c4d 0x15a2500c47d0f6d) (w 0x17241834a038c6e 0x198c167867b066e 0x192c0f4827e940b 0x1a1a503c1ef0cf6)) (q (w 0x17dc0ed4a098baa 0x2836280847c9417 0x283e22584fd08f9 0xa1a508c44d0905) (w 0x26ea0f4c33d03d2 0x76a4ddc2cf10da 0x9fa509c2c105a2 0x28560e882690322))) (q (q (w 0x240250bc4010c01 0x15b250cc5df0bc2 0x127c2944a1b8c6e 0x287e01f8106943b) (w 0x14ca510c6310ad1 0x28962628a23884a 0x289e21085010a61 0xa1a514c06312e1)) (q (w 0x84c19d4a2b81a2 0x28be3258280945b 0xe6a50dca1b08dd 0x1240d34a3186a2) (w 0x16ec33d4a338436 0x249e10a8926946b 0x249a51bc0410aed 0xcf4140828704d2)))) (q (q (q (w 0x28ee06c84609473 0x9fa51ec4f91105 0x19542bb4a3f8c9e 0x290e32782829483) (w 0x1a4a522c4451475 0xf5c2994a478432 0x1b0636080069493 0x11fa525c4fd08fd)) (q (w 0xb9419b4a4d8a06 0x3c43ee4a4f8556 0x294e0ea82e094a3 0xe8252ac5370ad5) (w 0x26f41414a57870a 0x296628188a4937b 0x2e005800901f1 0x1a6a52dc5d50c21))) (q (q (w 0x19fa52ec2e50ba6 0x1a4a52fc5b10cb6 0xd840c84a618cd6 0x2996141846114c7) (w 0x76a533c4c108bd 0xb8a534c2d30586 0x15c2171c1cf03aa 0x942304a6b8a72)) (q (w 0x11bc1b8839a94db 0x1a542f8866a94df 0x261c3764a718d32 0x1f7a4c3c359075e) (w 0x191c2ad4a7381e2 0x16a433d4a758cf2 0xcdc1408a390c96 0x18fc34c4a39859e))))))) (q (q (q (q (q (q (w 0x3c43eb46978d2e 0x29de13580f88d33 0x180a022c0450439 0x16ac2fe421d8b56) (w 0xe3e1a5838e8bfb 0x14ea2ffc5ab0bfd 0xd241b7453b869e 0x18062d5860086df)) (q (w 0x173a2e6c5a90b99 0xa9413745cf8b52 0x180e2d58a1684df 0x16e2445c0d11115) (w 0x16842db45b98b42 0x66e0b6819a8b6f 0xd620cec16d0339 0xd0c1bb43598682))) (q (q (w 0xde61a1837886ef 0x179a0bec16b02f9 0xd041ab45e78b46 0x17962d185e486af) (w 0x252a0bfc16b02fd 0x55c4f5494b80b2 0x274607889d093d7 0x2542503c2d9140d)) (q (w 0x16a44c049518692 0x285e2d18a189303 0x1a447c16b111d 0x1ae400346bf8d7e) (w 0x1ae636a81cc800f 0x73236ac6d70399 0x1bec1d741cd8db6 0x1b6e37e83ae8daf)))) (q (q (q (w 0xeba37dc701075d 0x1c141d746fd8e06 0x1c063948660875f 0x1982381c72d0cc1) (w 0x1c9435c46618e56 0x1b5e39286d68d73 0x1b52003c727000d 0x1c9c36d46d58e4e)) (q (w 0x1b3e39186ce8db7 0x1bd2376c7230dd9 0x1c7c37746f58e46 0x73638f81cc8ddf) (w 0x1bda37dc71f0df5 0x1c4438746f78e22 0x1afe38886be8e0b 0x1b4a37ec7110df9))) (q (q (w 0x1ba437246d38dd2 0x1ba640980148dcb 0x521dcc3b90029 0xd2400a434d869a) (w 0x1c3e3be80148693 0x5219fc33f0029 0xd3c00a434b8696 0xece1d98014869f)) (q (w 0x521dfc3bf0029 0x202400a47118f2e 0x1c8e3fe80148e3f 0x52392c7e50029) (w 0x207c00a47279036 0x1cae40b80148e53 0x52396c8010029 0x203400a477d8f9a))))) (q (q (q (q (w 0x1f3640280148f2f 0x523d9c7b30029 0x1d7400a473b8e76 0x4e00983c2802b) (w 0xf0a006c00d0785 0x1a8450240118022 0x44006834c8787 0x112444985ef0ebb)) (q (w 0x1ff617788a08fcb 0x17043f285050eb9 0x227422484470b52 0xd323aec4c108be) (w 0x117c232844906c6 0xad43b747e58982 0x98c130897e9003 0x16541b083a2900b))) (q (q (w 0xd941d14809885e 0xa32406c595085e 0xb7a409c2ef01e2 0x19e431786670492) (w 0x205e2cb85bb0d02 0x206e27f85050021 0x173440fc1f90cf9 0x28161ee864912ff)) (q (w 0x130444e845f08ca 0x29e618188a09433 0xc6253dc25f04ed 0xad418f4a7d85ee) (w 0x2a0605e845694ff 0x2a0e06480d70e21 0x10bc542c59b0741 0x2a2615a8a7c950f)))) (q (q (q (w 0x16840f083cf1201 0x189a545c5470a92 0xc2a546c5910bd2 0x198c4bd86950446) (w 0x1f0c2ea87bc951f 0xbdc17787e09523 0x2a56119831c9527 0x1eea54bc1850505)) (q (w 0x21d254cc7c30b0a 0x1f7254dc85b0b0a 0x21ca54ec7d50b0a 0x218254fc8590b0a) (w 0x19e2550c5810b0a 0x1084294497f92fe 0x2a9622483489547 0x25fa553c4651176))) (q (q (w 0x228c331845d07ba 0xad443d4aa98982 0x2ab6184833a9557 0x9fa557c25d0519) (w 0x28541348ab18056 0x10fc21e897c942b 0x2ace0b9854892fb 0xf8455ac1f50b99)) (q (w 0x19ec33e827f156f 0x9da55cc63f0c8a 0x7bc48f4abb928e 0x1a5248fc6810cfa) (w 0x28541404abd8cc6 0x8fc0ed4a1584d2 0x137c49d4abf8496 0x103420883ae9583)))))) (q (q (q (q (q (w 0x2b162d9860e9587 0x1852563c6490905 0x146247ac51f11ea 0x2b2e2518ac989c2) (w 0x2b362d085a30c21 0x16e637e87170b71 0x115a38bc2670519 0x12842294acf8162)) (q (w 0x2b4e26f851895a3 0x195c55e4ad58942 0x2b262508ac895af 0x19f256cc3e10b99) (w 0x7343734adb8cce 0x128c56942bd857a 0x15361a8854c95a7 0x1a3256ec4db0d15))) (q (q (w 0xcfa56fc30309da 0xe6a570c0cd01c2 0x39444c4ae386fe 0x2b9623e848309b6) (w 0x2232573c3e10cf9 0x132c46a4ae986f6 0x14dc2ea856895d7 0x44009872495db)) (q (w 0x297c3434aef801a 0xa2a578c60f14bf 0x3942404af38c6a 0x34008872895eb) (w 0x17c04f4af790e2 0x1a8455e4af980de 0x19fc24f845495f7 0x2bfe2d8860e95fb)))) (q (q (q (w 0x1a2a580c4110a3d 0x2c422f4b0385fa 0x1836306851e960b 0x1a6a583c2650c79) (w 0x8143444b098cae 0xd042294b0b8402 0x8143464b0d868a 0x1a8446c4b0f8402)) (q (w 0x1b5c38a85b69623 0x2bcc5854b138b42 0x1b82579c20103fe 0x1b5c38346e18d72) (w 0x219c40a84198832 0x19641c0847c8e0f 0x2c5e0f085b6962b 0x6c1ab86c10de1))) (q (q (w 0x1a744bd46f18682 0x2c6e2d285469633 0x260a58ec69d15ad 0x15b258fc5ab043e) (w 0x7fc52a4b21806e 0x14dc2a34b23840a 0x11641a9897c964b 0x15a2593cb0d08aa)) (q (w 0x1dba1fac3f107ea 0x2c82594c2cf059a 0xf1c1ab4b21806a 0x2cb62f4862c9657) (w 0x2362597c5370a89 0x1aac3ee4b31859e 0x1f8a599c7df0f92 0x2cd640c88150d56))))) (q (q (q (q (w 0x168458b86df0e31 0x169c2d186868e33 0xbac32f868a962f 0x1fc4461886e966f) (w 0x1a843fa4b3990d6 0x1aac43a4b3b8d3a 0x21da59ecb3b0ff2 0x2cf443987f70d4a)) (q (w 0x2cfe1e88544967b 0x163c5a0c3810ae1 0x14dc5904b438bd2 0x2d1e219839c968b) (w 0xb945a4c2ab0631 0x1a1a5a6c67d1697 0x2d3e274851d07de 0xd2258dc5a11635))) (q (q (w 0x170c0c84b51805e 0x2d5622288d296a7 0x2d5e32b85e90af1 0x2bba5acc4db08fd) (w 0xf2c3614aef8fe6 0xdc45ac4b5b878e 0x2d76179831c96b3 0x2d7e2d085a50a89)) (q (w 0x135a5b0c65f0d11 0x25ea5b1c46107b6 0x170c46c4b658bde 0x23025b4c2d916cf) (w 0x4c1a54b6b8d3a 0x2dbe37a86fe96db 0x1cb25b8c5b10c5d 0x20ec009800d0022)))) (q (q (q (w 0x121c326857096e7 0x2dd62c783810bd2 0x15c451986470d35 0x19642f48b5716ea) (w 0x26f45324b578702 0x2996458826b019a 0xa325bac43d08a5 0xc1c53849bf937e)) (q (w 0xc1c5304b778d4a 0x2986352824d0482 0x2c525abc58f16ad 0xe041d04b79888a) (w 0x19ea5bec58f16f7 0x17b42bc4b7f8cce 0x2e0e0088b509703 0x137e27484df0dfd))) (q (q (w 0x2e162f5837d0af1 0x2bda568c43d15a1 0x146257bc8710026 0x9040ed4b87893e) (w 0x1a444384b89849a 0xc1a5c5c5ab0b5e 0x2e2419a4b6996d2 0x121c3268576971b)) (q (w 0xdec1c18b6c971f 0x4c008872a96db 0xf1c2a24b9190d2 0x2e5622288b09727) (w 0xe825cbc35f0745 0xdbc1cf4b9980a6 0xbc44df4b9b924a 0x15c410f81a6937f)))))))) (q (q (q (q (q (q (q (w 0x249421b41a78aee 0xfe41d04b9d8742 0x14ee2d6853a973f 0x2e861d080250731) (w 0x11825d1c36f0731 0x2ac41404ba5819a 0x2e9e11185fe9563 0xe6a5d4cad712f6)) (q (w 0x2eae02f835f0852 0x26aa5d6c44d0699 0x132c4514baf8bde 0x28545c64bb18b82) (w 0x2ac45a9827e971b 0x2ece31f86450cf6 0x2d725dac3fb0c01 0x2c8c18e4b5d8456))) (q (q (w 0x2ede58687fa9647 0x14725dcc2ef0519 0xe41bb43f587ea 0x2ef61c1834c9777) (w 0xa2a370c6e1046d 0xa3a5dfc2ed032e 0xfac2b44bc18332 0xfd61fa8bc387de)) (q (w 0x1472591c2f31645 0x141c23e4bc589d6 0x2d0e32b8b42978f 0x135626c83b509a9) (w 0x26c04e801f00f5 0x13660a989c8803f 0x14c25e4c0d10501 0x10c0454bcb8836)))) (q (q (q (w 0x4cc03d4bcd880e 0x2740f6802707c6 0x15c3884133812e 0x40c08380c703db) (w 0x18c06a8108979f 0xc1c16581e897a3 0x1ab451c41e98d4e 0x1486290852297a7)) (q (w 0x16ec291c6a90cf1 0x2f5e260846497ab 0x29825ecc5bb0cf1 0x28da530c6550bd2) (w 0x16f43174a37807e 0x2f762d8854497b7 0x2f7e3cf85850f4d 0x4225f0c6a113a9))) (q (q (w 0x105430a4be380b6 0x2f9e02b834c97cb 0x24825f4c26b0e21 0x220a5f5c2f709da) (w 0x3c44414bed89ce 0x2ece5d98ab897df 0x2fc6081803d0211 0x1562531c36314c5)) (q (w 0x1bac1ac4bf39486 0x26f40c843598d6a 0x1e9a375c2830323 0x2fde3d08bf58b06) (w 0x155a5fcc2d50ea5 0x1c420c5c5bf0316 0x27825fdc0c5019e 0x14e42ab4bfd829a))))) (q (q (q (q (w 0x3006222848297ff 0x18aa531ca6308c9 0x133c45c4c038816 0x7945894c0585aa) (w 0x1172604c549180f 0x230c3d44c0b888a 0x303e27687aa981b 0xa0a608c36108b9)) (q (w 0x13043404c1394c6 0x305e217862e982b 0x306629b857f0a8d 0x306e0b6816f0515) (w 0x14b460ec6ad1031 0x3086178881c983f 0x308e22e802d08bd 0xa1c140826b16a1))) (q (q (w 0x309e177831c984b 0xcfa239c4f908e5 0x139426c4c29814e 0x2c1658282769857) (w 0x35c6144c2d84be 0x269461687fa9853 0xd1415582d50eb6 0x30be614845e985b)) (q (w 0x1ce4618c14b1359 0x4e419f806f09da 0x1d6c05881590222 0x30bc3fd89a508ae) (w 0x19f445c8b35103a 0x126c1a08345185a 0x206418784930932 0xcfc0c685cc985b)))) (q (q (q (w 0xa04143826b03ea 0x31c06a833e9867 0x19f433f86ab1866 0xed461687b1059e) (w 0x30b640c84930936 0x139c619c1470a31 0x200c0b38c1e986b 0x1f2c24b8493185a)) (q (w 0x30de2178528985b 0x30e606e836308c9 0x1ce403781570271 0xc7418c82330556) (w 0x44419f82ef029a 0x115c25480b10eb6 0xd041a287fb176e 0x124c24c8c2f0926))) (q (q (w 0x9dc15a875a985f 0xcfc3d880dd04be 0x37605880a715c2 0x774570c1cd0e01) (w 0xc7c17682f105ce 0xad40a9831904ea 0x97c1d6880f0ef6 0x308661083189877)) (q (w 0x19fc33c82ab0d3a 0x37606e845e987b 0x1940d0823d0381 0x444089833f03b6) (w 0x5cc3ad880b0f2a 0x152c254857d0b02 0x170c4038bb70a8a 0x1fec61e85b10b76)))))) (q (q (q (q (q (w 0x30bc40a814d01ba 0x126c1a383411022 0x44640c84930932 0x19f4617c2ab10f1) (w 0x30fe249849b0d52 0xd1c1a085850a89 0x1ec406a82849883 0x1d6c19f82b50312)) (q (w 0x4561528113022a 0x29c05681870509 0x48415a81170f62 0xaac34f8c20815b) (w 0x229a152c67f0cf2 0x1d6a453c3450686 0x10c4295815f015a 0x8cc3ca81150e72))) (q (q (w 0x2074178831d0632 0x31044038c2f11c2 0x125c24d82a50b62 0x200c61f88150926) (w 0x14aa056c8190222 0x52439c81158862 0x2b424984970282 0x1f8c3e581111006)) (q (w 0xbbc44f40ad985a 0x1ffa152c0e50223 0xdf42b84c21914e 0x30be32a85f5185b) (w 0x205462089e3100d 0x11241a6869d0b62 0x198c06e867d0cfe 0x9a4135811c81bb)))) (q (q (q (w 0x1d6c15a87b10502 0xc6415580dd099e 0x61c14340dd9852 0x19542f4869093c7) (w 0x49c157875a987f 0x1b1404c809d0daa 0x23c39c808100ce 0x1dec1d3851d0816)) (q (w 0x77c1148005101e 0x4fc101807d0632 0x534177831d0216 0x37440c40058f2a) (w 0x1f8c401814d05de 0x1e544f1880680fb 0x19fc40a85b11882 0x2b82040c66316d6))) (q (q (w 0x266c156863d03fe 0x2c404087b104be 0x2edc22b849f1032 0xaac0ef807d0ff6) (w 0x13b440e831d0632 0xd14177814d000a 0xd1c1a0880f0ef6 0x1f63f18803075a)) (q (w 0xd1c1a28299160d 0x2b403e87ca811f 0x3403a889480fb 0x376408833f0232) (w 0x14aa085c15b0231 0x372093c5010836 0x49c19f8119019e 0x49e32c8b4081bb))))) (q (q (q (q (w 0x40409fc06d0f29 0x37606e80a70152 0x14a43548a951029 0x4c21288190a42) (w 0xa7415382ef090a 0x42c08d87390152 0x3740a0815b02ca 0xd0c23940dd9022)) (q (w 0x1e52101c0f1068a 0x37461043a780c2 0x1f2c05687e300fa 0x11ce0d6857281bb) (w 0x1b16009800d067d 0x130440c48958842 0x1f603e80dd15c3 0x1fec583c49f1619))) (q (q (w 0x1f606e807d161b 0x1fea06ec3650735 0x9da621cb0715c2 0x4fc0824c45817a) (w 0x229c3e54c478152 0x312e1d381089893 0x312c626c1590231 0x2c346148c47067e)) (q (w 0x120a056c0ad00fa 0x7d40c74b0d8cb2 0x313e16a8680988f 0x3132628c25312c5) (w 0x314e08281090152 0x30a445389150ffd 0x315603681049853 0x2eda629c06d18a5)))) (q (q (q (w 0x31663ad8c578952 0x1fec0b381591006 0x2a41d3833e98b7 0x234a1d3c1030212) (w 0x316c1d348d38cb2 0x1f43e580ad1852 0xd1461487fb159e 0x1f605687cb0682)) (q (w 0x11941e983f90d89 0x20440b385330a5a 0xe9e2158894815b 0x118244ac9e30f29) (w 0x162c0d34c2986c2 0x317e0c3879498bb 0x2062630c4cf0cfd 0x2e845d14c6385aa))) (q (q (w 0x198c169867a9747 0x196c31e4c658b92 0x19e2633c347068a 0x77c15e4c698b82) (w 0xc7418c8af3011e 0x31ae2118530811f 0x31b624083ff0905 0x31be22f83db08c1)) (q (w 0x8da5b1cb6308bd 0x20441d342378dc6 0x140c3fe87fe874f 0x31c625f84648dc7) (w 0x31ce23e804b0901 0x173263ac497023d 0xe2423f4c7787ba 0x31e60a6831c8713))))))) (q (q (q (q (q (q (w 0xfe40084c7b85de 0x31fe2dd855698fb 0x42640c0490905 0x14cc24b83f90856) (w 0x2e9c34a4c838a5a 0x19d41404c858d22 0x36451d84650ca2 0x322615a8276990f)) (q (w 0x472645c44515d5 0x1224dc6670936 0x34c4914c8d89da 0x2072648c445191f) (w 0x2b3c0804c8d991a 0x125c6268341068a 0x3c1c1805708fe 0x125c08c4c4d81ee))) (q (q (w 0x3c1c1847f1927 0x3dc62687fb1922 0x97c31e4c958fc6 0x206264bc347068a) (w 0x32363ff8c8d192a 0x125c08c80d30209 0x111424188a50082 0x325632b80f7001e)) (q (w 0xe0c23f84db0009 0x31343f1400581ee 0x323464a87fb000a 0x1f2c03e8c490ffe) (w 0x313602b8100800b 0x22ea646c29d022d 0x7e408e82df0932 0x126c33e8679053a)))) (q (q (q (w 0x207208ec30f0982 0x126634f82038406 0x1f2c03e800f023a 0x19f208ec0051006) (w 0x4743f186ad191a 0x126c00288030982 0x115a08ec07d001e 0x323224dc341068a)) (q (w 0x23841014c8d801e 0x200c3fd8b07191a 0x143e5807d023a 0x11ac26d852c823b) (w 0x132440183450686 0x14401811d02b6 0x1440187cb0932 0x14e40d18a40823b))) (q (q (w 0xf7463e4203870a 0x290633c85330a5a 0x2c1e2e38c41100d 0xbc4407877b011d) (w 0x31063548c82811f 0x2c1a524ca490d01 0x310440a867f0b62 0x44264829d054e)) (q (w 0x1404649810b023e 0x42e0078811092e 0x47e35681670a59 0x1ffc07b810b11b5) (w 0x14401807d023a 0x10941ae839a800b 0x127c2618bb680fb 0x1600288188217))))) (q (q (q (q (w 0xa0a08ec2530c5d 0x1aa440c42a7830e 0x155c2dd8818892f 0x14ca583c795030e) (w 0x441d34497892e 0x31061b08464874f 0x4fc1d14c7d81b2 0x153c29188189907)) (q (w 0x10bc6418b070c8e 0x153c2cb87948a9f 0x2c1e2cd87948a9f 0x31c135844d015d) (w 0x24e40084c8381ea 0xa4c0ed4939890a 0x1b2c124823d0d72 0x174c105817d0c52))) (q (q (w 0x15a42b685b103ca 0x1e542cd85490a8a 0x1ffc5be880b0b02 0x1dec4088343114e) (w 0xd1c1a08001101e 0x201c036842f04e2 0x63ca87cb0a9e 0x166c0bec06d0745)) (q (w 0x229e3338b888a9f 0x2dfa362c0110d89 0x20441d34b7f8b76 0x310c00043a78842) (w 0x1b1640886c48003 0xe22621c2150c55 0x3236280838981ee 0x24e2406c0631019)))) (q (q (q (w 0x15c07b838300fa 0x24e62cc879480fb 0x3086408807d1841 0x15722e7c1fb0b9d) (w 0xe8a2e7c5cf1272 0x325620d8c939272 0x173c32384b50939 0x3540c680310ab2)) (q (w 0x320c22584fd067e 0x308464a86c5000a 0x173e49c87cb0002 0xe3c29c8c5f0ab1) (w 0x325449c839f0b9e 0x324a2e7c7cb1842 0xa0a2e7c5cf084a 0xcfc063826b18be))) (q (q (w 0x1f2c61085cf06ca 0x30862248c288b9f 0x15622e7c13f0b9d 0x126450c4c5f8a72) (w 0x126622287ff1032 0x126624c8a671031 0x1262649c4fd1279 0x42e787cb01b2)) (q (w 0x126424d87fa8933 0xbbc54a44998162 0x59424dc7e30e72 0x4222e7c14102ce) (w 0x20543e585cf027e 0xcf2000c4990002 0xd14567449984a2 0x125a2e7c7fb0682)))))) (q (q (q (q (q (w 0x1e264ac42b098e 0x4dc0fb84351896 0x56c09a8c95092e 0x115c24f80bd0eb6) (w 0x141a08345176e 0x42e787fb0f62 0x1ce4119896a9897 0x13f428086c49933)) (q (w 0x14ac26d846b0ffe 0xd141a18c990862 0x327617883169937 0x1ce43718233103a) (w 0x326c1ec80730a56 0x56c09a81370556 0x115c24f80bd0eb6 0x141a08345176e))) (q (q (w 0x42e787fb0f62 0xf6662588150f96 0x173c0028c63026d 0x42e08583d90fc6) (w 0x173e1a083451501 0x173c3ad81610215 0x1ec43fd83d90fc6 0x324440c410b8002)) (q (w 0x307c26d846b0ffe 0xf6626183450686 0x4d415583df1935 0x140698465026e) (w 0x42c1ec87e30986 0x58424d43d98f96 0x1f2c1ec814102be 0x13f423587fe82c3)))) (q (q (q (w 0x325c32d849d09b6 0x111c00283450686 0x32542618497074e 0x1f2c00087b102b6) (w 0x5860858161102a 0xe9e27f86690939 0xf661fc83fb0d2d 0x111c0b38a410159)) (q (w 0x9dc058846514ce 0x204440c867d0556 0x1f8a056c65b04be 0x325c05684979556) (w 0x2b460e8496815b 0x1ec40b0875b0216 0x42c57087cb0002 0x2b603683a08003))) (q (q (w 0x19e2085cc670cfd 0xf4c1eb845d0c92 0x125e031839a82c3 0x126e32c83810af1) (w 0x1b8e12f82f10519 0x234a520c44b18e5 0x3941464a81889a 0x206416d88fa95c3)) (q (w 0xb6c51a4c1d893e 0x10743164c1f8cc6 0x18bc1fd86269897 0x203c3bd86e098c7) (w 0x325626d851c8dc3 0x202c32c830315c9 0x1f2c1a1858515da 0x2b96574881d06f6))))) (q (q (q (q (w 0xee402b8939073d 0xd8461480d70192 0x11141bd8ae5100e 0x16541b0839895cb) (w 0x157264dc37b083a 0x17cc3134c9f82e6 0x107409f83a09943 0x2054583881506f6)) (q (w 0x132c25c86c515ca 0x2b960a98318827f 0x4fe09f8c490ffd 0x15c583c3f90735) (w 0xee2651c0f708fe 0x19141d080af00ae 0xdec23f848307f2 0x3dc07a833e994b))) (q (q (w 0x2bc1c1833e994f 0x2be0028ca70906 0x2062654c057067d 0x139c28c413f827e) (w 0x32b61ec862a9957 0x127c09f84530ff5 0x4da09fc341068a 0x70a657c15901a2)) (q (w 0x16042a24cb18346 0x71a659c3470682 0x20540368b7d0c42 0x202c0b9857d0b0a) (w 0x32cc2a585450f2a 0x31243ff83470682 0x53418c46218b62 0x4fc34e88a29967)))) (q (q (q (w 0x4fc0854cb59032 0x18843e5825f1032 0x1b860ee86e08217 0xc6418b827502aa) (w 0x1d6c32f82dd03fa 0x200c4088c45192e 0x181412f88190002 0x188465a881d05e2)) (q (w 0x32de08582ab0f96 0x32dc3fd84451609 0x1ffc09f810b0556 0x42e3e5825f1892) (w 0x42c59a8c670cf1 0x97c40c813f0c0a 0x1fea085c6210f96 0x1d6c05889a5122a))) (q (q (w 0xd1415582d514f6 0x1ffc40c80011006 0x19fc3e5813f1892 0x206412f8c67027e) (w 0x50443c4b058f96 0x4fc002813710f3 0x21e43e54cb78f96 0x4040728bb89973)) (q (w 0x2c4139806d1972 0x1d6c64887fb08ae 0x1e5458287e31876 0x20542c2863d0a92) (w 0xd1412f86210216 0x440183470682 0x31243ff88190f96 0x23e047881c8217))))))))) (q (q (q (q (q (q (q (q (w 0x34409b81410102 0x4fc002812105b6 0x1f2c08587b11032 0x200c2288c568103) (w 0x36448a46218002 0x20465787e2960b 0x206409f800505b6 0x1fec62c810b0f62)) (q (w 0x201c08587b1160a 0x1ffc09f80011006 0x50404740819892 0x307409b8b6b166a) (w 0x115c3ad80b105b6 0x2c143fd8bb70c42 0x141a0834504e2 0x20462487ff027e))) (q (q (w 0x23e3e588151032 0x55418b81ff0dc1 0x9d461e82f1133e 0x19e432f82ab166a) (w 0x325c633881d0cfe 0x23c3d8825f196a 0x4fc3e580011006 0x206404088150b76)) (q (w 0x42e1b08c0a811f 0x193c64c806f015d 0x5cc09a85590c82 0x1415582751972) (w 0x173c3ad825f1272 0x1fec1a084570162 0x2043e5808f0216 0xd1409f8c490ffe)))) (q (q (q (w 0x1c045ae81cc815f 0xab415987390d06 0x32dc0a081570d62 0xc3c05781370cfa) (w 0x141d6880f0ef6 0x1d6c64b865b0c0a 0xd0422b80b10b9e 0x1f2c047810b0ff6)) (q (w 0x1ffc04088190002 0x61a2813f1892 0x1f8c62d82d5026d 0x1d6c22b80b10002) (w 0x141a083450b9e 0x20440c810b0ff6 0x609f8c490ffe 0x1d6c16d80d11129))) (q (q (w 0x1fec00087b10c42 0x1ffc04088190216 0x2292000c13f1892 0x329440e86c50a0e) (w 0x115c2b480b10baa 0x329c469880b0b06 0xd0c000836506ba 0x141a38341068a)) (q (w 0x23c08587fb1272 0x4fc62487ff0102 0x15c5cf847e8003 0x329c19f8b6d0d8a) (w 0x24e4408836506ba 0x4225844d0102 0x32a2002cc490ffe 0x1b141bd839f00c6))))) (q (q (q (q (w 0x112c00285550b8e 0x24e4000864d089a 0x206462487ff0102 0x1622584808003) (w 0x1552040c64d0aa9 0x23e3268559188e 0xc62057c42f0745 0x3246104135856a)) (q (w 0xcfe02b8106827f 0x19e21a3c6a911f5 0xeb633185bb0d3a 0x228a2e7c4c108b9) (w 0x1b1626086218d3e 0x412370c0d90505 0x1432380c025005a 0x5145444739876a))) (q (q (w 0x1dee24f867e8eb7 0x1f2e0c380c70505 0x1a42403c06d020d 0x14145b248958a06) (w 0x7ce0f9818e9273 0x1a8c1d88421175d 0x2d9644d828e966b 0x4400680130e45)) (q (w 0x3543914baf9056 0xe345d64bb7818e 0x2eb632c847f0902 0x2ee606280cf0e45) (w 0x9fa605c2190c01 0x23aa60ec18704d2 0x8f431348eb8472 0x308634082dd0bda)))) (q (q (q (w 0x30ee0d0823d0389 0xdba61ec43b08dd 0x15c2623c02d08b6 0x122c1d74c498caa) (w 0x19645aa4c5787a2 0x17a432a857896ab 0xbec180890098b3 0x319e017818e98b7)) (q (w 0x66a64bc2db0eb1 0x32662b4856d0416 0x329605b80bf0d81 0x324e25a844b1925) (w 0x329e20d84250021 0x76a654c89b0519 0x19f433c81f90536 0x21a40068b90995f))) (q (q (w 0x201640282769723 0x2f1e32b844b178d 0x17fa46ac4bf11a9 0x11ba65ac2250812) (w 0x32de079828f0072 0x256a65cc3eb06f1 0x198265dc2f109ca 0x50408046618dfa)) (q (w 0x32fe2248c8e997b 0x29f254bc0e1152d 0x1c3a660c2ab028a 0x1c72387c0c701aa) (w 0xf1c20c471d8dea 0xa8c51a82589987 0x76c02a8051142a 0x281c10a80f7020e)))))) (q (q (q (q (q (w 0x28e419e83370e1e 0x1e1c16786ad02ce 0x442e088d88547 0x10040ea82c70bfe) (w 0x2a3c4bd8bad1482 0x195c34f8503149a 0x25b2662c0090f0e 0x1e34663c16f02da)) (q (w 0xa8c3bc80f7198a 0xaac43d4cc58eee 0x332e2608b049993 0xa1c14081f51319) (w 0x2af4111898311b2 0x1e1c34f850312f6 0x33364b6878c931b 0x1ddc0b7816d131a))) (q (q (w 0x263432b8ccc931b 0x1de43bb816f02da 0xa8e662870f0546 0xa3a4c6c6510505) (w 0x5bc0b68cc581e2 0xa8e3bb82a30efe 0x1dfe26285cd0cf5 0x68c4c1870f1849)) (q (w 0x14e40e185590342 0x33362228c288e1f 0x333e2f4865513a9 0x2e32668c2ef0eed) (w 0xb3c19a8a3504a6 0x33443bc4b8d8f0e 0x1e3433182e5171a 0x306a668c7771836)))) (q (q (q (w 0x229c19a4cd385ca 0x334c1678787171a 0x331c3bc48a78eee 0x229e3bb8cd1114e) (w 0x1e0c03681870e1d 0x160c2c287730f0a 0x229c3c487870afa 0x1e1618187768e1f)) (q (w 0x1d440a9860d063d 0xb3c16d849f0ef2 0x16c446c86790556 0x1e240b8816b0a8e) (w 0x1c3c1518781114e 0x306c3c2878d0cc6 0xbbc60d41718eee 0x23aa306c7770547))) (q (q (w 0x1de41678335183a 0x1dcc0b887830c1a 0x1ddc3c38c1b05ca 0x16c4155867e82e3) (w 0x185418f849f0c1b 0x8cc20a81550a3e 0x1a8415187788e1f 0x2d020b8c1710eee)) (q (w 0x5444d642a38a72 0x1e341818c1a8ea3 0x5c63c5877702e2 0x27d23bcc1a11701) (w 0x1e0e0b3878181b2 0x17423c2c44914c9 0x30723c3c6a50bd2 0x17bc6254789857e))))) (q (q (q (q (w 0x68c1c285768f17 0x229e24f89ce8f1b 0x29961f281fb0b99 0x2c025a0c06d01fd) (w 0x5bc13c4b01894e 0x5ae0b8877502d6 0x29a20b8c4e70a29 0x192464747758be2)) (q (w 0x2e361fc85329703 0x12c260dc4e50a31 0x18cc4c44c4b8792 0x14725a7cb4f07d6) (w 0x334626d8cc78816 0x2a02669c371073d 0xa3c3bb4a8181ea 0x5b60b7816d01ca))) (q (q (w 0x18ba0b7c445115d 0x29223bbc5c10856 0x11145334a49898a 0x335e16a892a99ab) (w 0x5ac058816d18a9 0xf6c623416b8ee6 0x1dce3508c6482db 0x2eda623c69d199d)) (q (w 0x1aac66b4bb781b2 0x333e2c08a5498cb 0x58266bc5811689 0x1a7460f416187aa) (w 0x30ee2c88c3a983f 0x1de262bc5a118ad 0x15fc57647798b22 0x2c962c08b2495db)))) (q (q (q (w 0x2cd25aec14916b9 0x1a8448d4b35877a 0x1d76351875c9237 0x2a9a554c69f1551) (w 0x16842dc4aa781b2 0x2ea632b8ba88b73 0x304a5b4c6a516d1 0x164461049bd937a)) (q (w 0x15d432085789827 0x15e613587ca8aeb 0x2e6a3e5c3c916b5 0x28425adc39f005a) (w 0x129c1d74a11814a 0x4c5c14c218942 0x299653281389707 0x5ec13c4cd98d02))) (q (q (w 0xd660b5835899b7 0x1d6266ec69f12f5 0xf743404cdf8992 0x71c109824699c3) (w 0x91e0c38c1d0386 0x338e14a82970515 0x81410089990ad5 0x170c16c8680840b)) (q (w 0x26663508c4e85b3 0x1ca2672c3d70b99 0x38a673c0f701ea 0x1512674c00f0012) (w 0x112c2434ceb8b66 0x1b1c0604ced8cae 0x2f8a060c16b0d6a 0x31c0814be381aa))))))) (q (q (q (q (q (q (w 0x6443704cef81ea 0xb3c426419181b2 0x33ce0b3810899e3 0x2a5e54b86511161) (w 0x118a67ac1510a3d 0xecc1df834909ae 0x276e27689da99ef 0x256a67cc6ab10d9)) (q (w 0x33ee07884f90606 0xa0267ec19f0379 0x33fe06c826b19e2 0x2114680c5370a91) (w 0x23ac2be83511296 0x9a44ae817308c2 0xa0414388430ca2 0x41407b884913c6))) (q (q (w 0x33fc3e680d900aa 0x4224aeccf1152e 0x7120dbc32b036e 0x3640db8cf180da) (w 0x33fe1c78b9c836f 0x1544758cfd03b5 0x9ac5b18cf70782 0xb3c15f82cd0ca2)) (q (w 0x36414382830596 0xd3467b4cfd952e 0x6842e88cfe99ef 0xf041dd81db043e) (w 0x33dc22480f516c6 0x2a5c16782bf065e 0x6c40d68181030e 0x124084816312be)))) (q (q (q (w 0x36467e81af020a 0x30945228a768ba3 0x41402485d10502 0x174667e80d9035e) (w 0x25744afccab107d 0x2fc40a088bb093e 0xd2402a810501ee 0xa04135865108c2)) (q (w 0x14625b1c0d9152e 0x3dc5b18b1113b6 0x25840a081050b9a 0xd2424f8bf100aa) (w 0x9ac63784611176 0x2a5c06c82810ca2 0x33f40c0818712ba 0x1a544ed4b638ba2))) (q (q (w 0x33fe324864309b6 0x10e467f846d107d 0x3dc4af849f1176 0xc8c0a082cf12ba) (w 0x4140728109065e 0x17445b181b70376 0x257a67fc0d919fa 0x2a9c67b849f01ea)) (q (w 0x424082814119fe 0xb3c16681b70376 0x257467e85d116c6 0x1cba0dbc0d9152e) (w 0x282a0ddc1470296 0x174632a857b0b56 0x4400680130e75 0x2e34296495d8e92))))) (q (q (q (q (w 0x282e264867e92bf 0x2a5e0ff820b0c25 0x183c30981e10b71 0x124026847e954f) (w 0xf4020847e96c7 0xf3c2da8900971b 0x33de0b585490a8e 0x283e32c8381141d)) (q (w 0x33f632e84ef0d0d 0xde267fc8970d11 0x172433c4d038df2 0xf2428c4d0592fe) (w 0x5ac50b43c98a3a 0x2a2e0b58a8a942f 0x1a35ac16b0d69 0x5ac4be400782d6))) (q (q (w 0x1b060b586c092fb 0x1afa35dc16b0d75 0x5ac36e46bf82d6 0x1b7e0b586de8dbb) (w 0x1ae236cc16b0db1 0x5ac36a46b982d6 0x7360b581cc8dab 0x2402593c16b164d)) (q (w 0x5ac15e490182d6 0x1bc60b586f0857b 0x316a38cc16b0e31 0x5ac4024c5b82d6) (w 0x5ae0b58ca4900b 0x2182652c4910a15 0x11b2683c5db0bbe 0x1b440ce4d0981ca)))) (q (q (q (w 0x16043eb4d0b8d7e 0x1bec3864d0d8faa 0xffc248850c9a1f 0x162c1514d118906) (w 0x344e17b8cb28547 0x5fa68ac6bf0db9 0x8bc4804d178d96 0x3bc2364d198832)) (q (w 0x34760ca81bc9a37 0x347e36c86cf0335 0x198227ac4f50d19 0x198631e8b27091a) (w 0x4c00680110f99 0x109c3124d219092 0x1b041d74d238b82 0x5760ae83389a4b))) (q (q (w 0x349e21785bb0c5d 0x134a670c3db19c1 0x34a633d86810cca 0xe6a3bac77517c1) (w 0x308c0108d2b87aa 0x6fa696c35b18de 0x4e2697c1c50046 0x15d20fdc1fb03f2)) (q (w 0x2e344664d31936a 0x223a699c0f716c6 0x34d613a82770032 0x34de0e781d505bd) (w 0x19640d1838d0aed 0x34ee15a8c449a73 0x3457b86571715 0x34f601681089717)))))) (q (q (q (q (q (w 0x34fe1b180d708c9 0xaa6323864f0551 0x35062d485af0cf5 0xc9c1908d4390da) (w 0x30943288a3a8643 0xc9e06c8bf10502 0x16b42d581b908e5 0x15cc02685708373)) (q (w 0x35160da87a488e7 0xde26a3c5930f49 0x1e926a4c6ff0dea 0x1f6a6a5c287030a) (w 0x2940844d4d913e 0x105428f40a5820e 0x3546254851e9a9f 0x3dc3744d5382a2))) (q (q (w 0x1f6a6aac0a5020e 0x195c26d883b17de 0x16ac2d786930d2e 0x356606486e89aaf) (w 0x75c43689bb1a81 0x357605889f49ab7 0x1f6c155832b14f6 0x1e942d486a10cf6)) (q (w 0x35026afc86d0b5e 0x75c43689bb0d42 0x357e6af87c11ac3 0x1ab469084151195) (w 0x2c453d87da9ac7 0xcac4dd87c113ea 0x75c2d7867b0556 0x358c3d2886d0b52)))) (q (q (q (w 0xef4128895d0452 0x21c42ea83b70782 0x1e9412988691abe 0x1e0c0db495d90da) (w 0x164c2c782588f07 0x340e3608d029abf 0x358e4368c610ed5 0x1f6c32a8cfb10e1)) (q (w 0x16a42d786789acb 0x155c63385549acf 0x20ec6b2857298cf 0x35962d585ad024e) (w 0x6543ed825f1989 0x217c093883b1aca 0x33162d585ad12ba 0x11b26b2c0cf01fd))) (q (q (w 0x19545f04d6981d6 0x35b624f851e9ad7 0x257442f8d471989 0x1a6c353850a998b) (w 0x33ec43886550d26 0xf041de85ab0b5e 0x3543744d4788ce 0x351c3ed4d6f818e)) (q (w 0x257442f83211076 0xc864ae885f0702 0x15c26a3c0c90695 0x16ac6a2c57b1a8a) (w 0xc844ae885f0b5a 0x19144dd82809ae3 0x33143e080d91ae2 0x19fc4364d7183ae))))) (q (q (q (q (w 0x2c422a849f1ae7 0x20ec21d89bb0502 0x75c2d786450cb2 0x33143e08d450b52) (w 0x257442f85ad0b56 0xc866b8882b0642 0x95a4aec049143d 0x75c0e9858f0b26)) (q (w 0x5144bb42578642 0x3d40648104943f 0xb4053834a998b 0x33c062834a814f) (w 0x350a6a2c1570202 0x5343f94d438556 0x1f6c1788c789ae3 0x1fcc424822910e2))) (q (q (w 0x271c1454c798642 0x1daa6bbc1951aeb 0x1f041438d7981a2 0xc744cd82ab02a6) (w 0x15cc1728195062e 0x31e432a869b0372 0x16bc42482570fb6 0x1fcc11485ad0b56)) (q (w 0x21b20dcc7a50642 0x6e42d5865519ba 0xc7409d82908373 0x6e443882f11aea) (w 0xc843f98229032a 0x21c467d883a8373 0x6e42b986550cb2 0x6e612b85ad0b56)))) (q (q (q (w 0x173a63cca0b0ed5 0x6e43ed4d7b888a 0x21c417889188373 0x78c36a49198caa) (w 0x19740ce8cf70d9a 0xd42ed85dd0c62 0x327459b868d11ba 0x167c1788d75137e)) (q (w 0x136c2af82291022 0x163442a857d0372 0xc843f9859110d2 0x15d42e888710f4a) (w 0x16b40ec85ab03a6 0x270443841d38fb6 0x74c0ca81b51892 0x1fcc2d685ab0fb6))) (q (q (w 0x6e426d87a50642 0x74e06b8d58836b 0x2314072882b020a 0x20ec1b884db16ca) (w 0xe041c281950366 0x1e940da87db0372 0x6cc48c85728367 0x95c1c0883b0fb6)) (q (w 0x6e426d81b506e2 0xc843f985ad0b56 0x2f0c5df89008367 0x18c432e83cb03ce) (w 0x296c3098b610c6a 0x167c2c185d51122 0x6cc42f82291022 0x6ce19087f305e2)))))))) (q (q (q (q (q (q (q (w 0x1fcc0dac2ef0fb5 0xaac15a8d628373 0x114a12bc5a90b5e 0x3d437445ad893e) (w 0x1a7c43645d181ee 0x217e12e881290ab 0x23160f181e70a8d 0x225248cc0670e91)) (q (w 0x22562d585af0cae 0x270615682b30dbd 0x356603081850385 0x1be26b1c0690741) (w 0x3cc50d4d7d8d82 0x54c6bc4a1b86ea 0x1fcc114831c9af3 0xc846b881b90642))) (q (q (w 0x6e442a88488373 0xc5c155867a8373 0x6d411485a90b5e 0x21b40dc83210fe6) (w 0x6e6322827e836b 0x21a43a482550f49 0x327418e81b30292 0x6d443882f10452)) (q (w 0x6ce3ed83210fe6 0x32020dac2f7062d 0xb9418d4321809a 0x320602681aa90ab) (w 0xa026b8c5d91201 0x5cc13d4d7f81b2 0x1ba40288d549b03 0x360e0b18cef17c6)))) (q (q (q (w 0x1a326c2c2cd0ed5 0x34c0814d8785ee 0x194433a88ba9b13 0x16cc4804675850e) (w 0x132433c4d8b8b6a 0x41a6c6c5a90b5e 0xaac13b4d8f80a2 0x13a42ef86869b23)) (q (w 0x335e66b86be9b27 0x2d8238ac6b90e29 0xb6c5054d9585d6 0x359a505c5a90b5e) (w 0x1a7c44a4d678982 0x365e1188316912b 0x366630981e10c1d 0x31e26cdc35111ad))) (q (q (w 0x13b44384c79856a 0x367e01c86c09b3b 0x6746d0c6d50d99 0xbd417586dc9b47) (w 0x3696510889085d7 0x356e43686ad1ab5 0x369e27c80f1137d 0x36a66ad87f30fb6)) (q (w 0x5940338be31aa9 0x355654a87490f4a 0x35046aa86a910d1 0x20ec0a2887b0556) (w 0x1dac3ed82f11b52 0x356c3f9886d1416 0x350611989769417 0x35560a081650e92))))) (q (q (q (q (w 0x2c411989190201 0xa340728a7b193a 0x31e248cc25f05e2 0x16a42d789190556) (w 0x1e946aa8a0b0f82 0x1daa48cc7db0fe6 0x359c4158d3b1b1a 0x97c48c88690d52)) (q (w 0x1f043f9886d0fb6 0x313a48cc8491416 0x1f0263cc6ad0992 0xce26aaca0b14f6) (w 0x2f46aa82ab061a 0x20ac3ed8c790ed6 0x7640eb86ad1ace 0x1f0434181b30b52))) (q (q (w 0x246443681671416 0x1b4c0cd49199092 0x282e0ca82908da7 0x359c415830b1aad) (w 0x21b40ec81d70d3e 0x358448c88711092 0x22826aac91910e2 0x1ff43ed4d5785ca)) (q (w 0x356e6aa87c10fe6 0x1a9c3ed8d570675 0x35543e08d5b02ce 0x246443888490366) (w 0x20ec44a886c9aab 0x212448c88711aaa 0x34d40ee82749093 0x21c467d87da912b)))) (q (q (q (w 0x35560688b409233 0x28246adc6310ad5 0xfbc4804d618baa 0x36364e4882a9acf) (w 0x1daa67cccf90c55 0x226c4094d8d9b1a 0x1fcc6d4c4e701e2 0x2fb26d5c7db1092)) (q (w 0x6dc4158bed81e2 0x14443e08dab0f4a 0x1f6a6d5c7db1092 0x2d926d6c8491b52) (w 0x142c34b4daf81e2 0x14441e083bd0b56 0x1a844364db19092 0x1fcc6ab8db11b67))) (q (q (w 0x1f6c48c84671b5a 0x66450d49199b56 0x81c107856a9437 0xc640a688489b57) (w 0x36c606b81049b5b 0x1fcc3ed82ef1b59 0x5446c283329b5b 0x361642481b30282)) (q (w 0x102c20a8cf910d1 0x16a42d58d850a3a 0xcca434c8490366 0x21a43a481631376) (w 0x36b417281b303ae 0x33e60588c5490d3 0x1ba40ca80610379 0x39407b80f5051e)))))) (q (q (q (q (q (w 0x9d40b98cf90366 0x20ec3ed825f14f6 0x21a43e087a51232 0x1ba408d8c8290d3) (w 0x40c02b806302b2 0x36161e081d9020a 0x20ac3b581511391 0x1d246c280d901a2)) (q (w 0x1daa6c1c8491b06 0x21240a081591392 0x24646c1883a9b6b 0x1ba403081089b07) (w 0x360c07b80f51ade 0x1e940db882b1b6a 0x246441d88490a22 0x33e453d4dad9b5a))) (q (q (w 0x1e946d687c10fb6 0x36dc0728d4c9b6f 0x21a66d687c110d2 0x3640688d791b19) (w 0x259c3a44d4d9092 0x259e424814102aa 0xa1c0c285d118a9 0xaac48c883b1a9a)) (q (w 0x17463e087a510d2 0x16a42d7843915f9 0x5cc2cd81c095fb 0x23b46a186b1032a) (w 0x1f6c32b82ef1336 0x14440d983830906 0x1ba402a88490fe6 0x2c406780c515fa)))) (q (q (q (w 0x21b415589191076 0x95c41582b50ed6 0x103c480486d8fe6 0x55c250874916ba) (w 0x40428c851d0792 0x20442cf806d12ce 0xab4159886d1092 0x95c41582b50ed6)) (q (w 0x1e943f985d110d2 0x39408887da84af 0x95e3f985d104ae 0x352c374459f9b06) (w 0x167c07b80f51ade 0x21a415589191076 0x1e946da88068b3f 0x195c28645d184ae))) (q (q (w 0x2241c18d330906 0x315440381d302c6 0x14441e083bd03ae 0x36223a4c4451092) (w 0x1d2441547f382b2 0x1e9448c883b0ba2 0x36d419945d184ae 0xaac0d9828d05ca)) (q (w 0x97c072825710d2 0x167c3e085d10fb6 0x11140e988ae8367 0x3d437481b31056) (w 0x246441d85d101ee 0x34ec31d89a48367 0x16ac2d78b0883a7 0x6cc26d89191076))))) (q (q (q (q (w 0x6cc4248d9d04af 0x21c418582568b3f 0x6cc0ec81d709da 0x6544cd42579092) (w 0x201a2e8c2e50b57 0x1d263d2825702b2 0x115421c88a50619 0x20ec0ec81d70162)) (q (w 0x12a40d984db1232 0x1d243b588490b3e 0x95c48c883b1b0a 0x9dc1558d7283af) (w 0x134c2d485af04be 0x14441e08451076e 0x75c3e080bd1092 0x75e3ed87490ed6))) (q (q (w 0x20ac22288a51b39 0x246441d884903ae 0x2e2a0ebc1b309b6 0x3d437484db1b66) (w 0xf041db83bd01ee 0x21240d984ed10e2 0x246441d81d704ae 0x75e05f86ba8367)) (q (w 0x32e20ecc17311d9 0x3cc36042579afa 0xef634f8abc876f 0x25321e0c2eb09e9) (w 0x2cfc229459f8d52 0x1c3425745a986a6 0x32e423545af8df6 0xfac25086fe8dd3)))) (q (q (q (w 0x147423583c90a32 0xb3c64b47498876 0x19fc32d86868ed7 0x1f0617886888f4b) (w 0x1f6e3ef88c30fc1 0x1eac29c865518b9 0xcc1ba84ef0f42 0x1e8c3ca8359130e)) (q (w 0x20461f883710f3e 0x73615d81cd0dcd 0xaee159817704f5 0xe62373c6a911e1) (w 0x18ba415c58f085e 0x15d241dc5bb0b2a 0x1ab419e484992aa 0x24743b24869859e))) (q (q (w 0x21b6331869d117a 0x21c633e8905066d 0x2ec25284ad1a49 0x1d5c34f894c917b) (w 0x3162482c6630fa6 0xfcc30749198b1e 0x59c434495587d6 0x2bf632f8b0292cf)) (q (w 0x1a2c1f9865d075d 0xfcc2d74b038d1a 0x2cfe345868d0cba 0x2e2e21785950731) (w 0x272262ec5dd0d19 0xa543454c97828e 0x56c4784cb98cbe 0x1d5c16a87c89a87))))))) (q (q (q (q (q (q (w 0x16ec2ca855c9a97 0x337e66f87ea9a9b 0x35be17482f30db1 0x115422b83cd06b1) (w 0x123414c87029ae7 0x1ee4461884c8533 0x2ce43df448d909e 0x22fe45f87f69673)) (q (w 0x1eec3e283ad0f85 0x1a744254d798f8e 0x360453a4d7d8d3e 0x29d62dd88fb0556) (w 0x29c44bd829b1205 0x35342aa81f10c82 0x198c51a85bb0b2a 0x13246a149038366))) (q (q (w 0x1aa435587ea94e3 0x156c01481f29a87 0x360e356884e83e7 0x1faa6c2c4c90a59) (w 0x1fe26c4c6a10d3e 0x28a6c1cd891b06 0x1aa43e140a381d6 0x10043124d8d8f72)) (q (w 0x36b632385549b3b 0x36ce3e986a90fb9 0x1c5a6dac5890aa9 0x6c681471781d6) (w 0x1fe40b38a389b6f 0xcda6dccd83109e 0x36ee0d9816703d2 0x1f1a6dec5c9031d)))) (q (q (q (w 0x14e46da4db99b72 0xc1e0d983069b6b 0x25420edc1b303b5 0x6cc48d49518366) (w 0xb760d982dc9237 0x284a162c1b30589 0x6cc1e14a138366 0x26ae0d989aa8787)) (q (w 0x29a2493c1b3124d 0x6cc4c14a698366 0x360d9800c9307 0x2afa48fc1b3123d) (w 0x6cc0084abf8366 0x4e0d980128023 0x2dda40dc1b31035 0x6cc0f44b778366))) (q (q (w 0x2e260d98b8883d3 0x29825b4c1b316d1 0x6cc5b64a618366 0x1f60d9807c96db) (w 0x23aa657c1b3195d 0x6cc60948eb8366 0x329e0d98ca69827 0x2e0a123c1b3048d)) (q (w 0x6cc3c34b838366 0x34c60d98d308f0f 0x1dd24dac1b31369 0x8644dd41b38366) (w 0x1a9c0b38dbb0676 0x5640b387628eeb 0x7a43ba86969b77 0x1dd6114833283d3))))) (q (q (q (q (w 0x1b726dfc00d0f65 0x12343f54dc185da 0xf940fd85cc891b 0x4e45b581fb8cfe) (w 0x10bc21285cc9b87 0x198c46485290cf2 0x4c3be4dc58d3e 0x4c3934dc7801a)) (q (w 0x7ee0fd81389b93 0x370e16d86631b85 0x3400980110f2d 0x37362c983989b97) (w 0x32da6e7c0b10d79 0x3cc2374dd184be 0x37566e8816a9ba7 0xcec19e82cb060d))) (q (q (w 0x26ec18383368597 0xb2e1658239048a 0x26ee036859b015d 0x36fe00980111b7d) (w 0xcdc19e8245060d 0x1a9c0b381e89baf 0x7a4273884c83d3 0x36ea0f4c4db0162)) (q (w 0x6aa6ddc92f017a 0x71c0df8a8d00aa 0x165c18381830b7e 0xc2412986a50f76) (w 0x139c6dd89f4951b 0x21dc3d480b103d2 0x23aa0f4c7f70d7a 0xa1c140891b04d2)))) (q (q (q (w 0x2da4484491b859e 0x3400987109bb3 0x12d420d8ca71bb7 0x59c08f8a250a62) (w 0x23ac19d4ddd8f3a 0xb4c1618ddf860e 0x36ec6f0c6a11bae 0x37626ddc0b11236)) (q (w 0x6f26ecc2cf0d42 0x6044ab85ff0ade 0x173434881cf048a 0x134c1dd8dd91572) (w 0x375c1f0816701fa 0x230c48d8b1101a2 0x15be3508663059e 0x11526f1c1671bc1))) (q (q (w 0x10ec2738ddd1b76 0x36ee26d81e90d42 0x1dcc47583070669 0x1a84167856f0f12) (w 0x4dc15088ea8adf 0xb542648963066e 0x2c46dc80bd0ee2 0x36e642781671b06)) (q (w 0x247c3c486670efd 0x23bc11c8a0711d6 0x11523bfc2cf10d2 0x36ec3d584e71b72) (w 0x2a3a434c1e90876 0x29ba6ddc64504d2 0x3714262852506de 0xa0c0c3818500da)))))) (q (q (q (q (q (w 0x10ec22880f11b76 0x1e4c3e487eb09b6 0x37966dd82809bbb 0x2c43c98ddd13e9) (w 0x337c49b852c9bbb 0x37743d780bd0eb2 0x1fe435e87eb09b6 0x21a427381e91b06)) (q (w 0x21a621d8dd483d3 0x2d1a64ccb211931 0xd4439a80670b36 0x61c2cc8bf2968f) (w 0x367c2374bf390b2 0xbbc07889d10e2e 0x367e27b84f1075e 0x6c00081e90fbe))) (q (q (w 0x375635e843b08a6 0xd4c1a880b117e5 0x37543d4843b08a6 0x163462f4bf38d7a) (w 0x340088dc89bab 0x34d40ee83169b93 0x15940ce4ddd84ea 0xab415986dc9bcf)) (q (w 0x1f7c3fe87c49bd3 0x2a1a5f9c1e917e6 0x16ec2ae4deb80da 0xb6c4f14ded8b2e) (w 0x10ec6cf87909bdf 0x29ba6f8c00103d2 0x3714082852501ca 0x1f4c3f0806d13ea)))) (q (q (q (w 0x2c46cf83510876 0x2fcc0f484db0876 0xd546f884e70002 0x114c35e853d06a6) (w 0x36ec14145258876 0x1a7c6e78a6f830e 0x1f843c887d30faa 0x374c1ac4dcf861e)) (q (w 0x10c429848119022 0x1854119873102ca 0x1e9c40883c7079e 0xd4400084db1206) (w 0x1d4c05a869f0f3e 0x1e74331869f129a 0x2d600d843b0f56 0x29bc52186730ab5))) (q (q (w 0x1d921e7c18713c6 0x1a7c4a68de51992 0xc3c33183cf1086 0x61c42f8282879f) (w 0x136c05a83cf10b6 0x115422983510162 0x10ec27385251b9e 0x2d65f981e909b6)) (q (w 0x367a1e7c69d1205 0x1cc2e6452586a6 0x1c609c867f00e2 0x1a7c3ab815b1b09) (w 0x136c3d687d3017a 0x2fcc21d80b508aa 0x14943dd481189ce 0x6c00087fd0876))))) (q (q (q (q (w 0x7a405a845508a6 0x2e2a292c8110876 0x2a5423787c306e2 0x59439982ef01e2) (w 0x7a422983510282 0x1ee429288110876 0x1e3c4fa80b509ce 0x10ec05a84550162)) (q (w 0x14960f488110ffa 0x2d43e387fd0fc1 0x1cca05ac52503d2 0x19c08441e99a9e) (w 0x204616e86808a4b 0x1a7c26482dd1181 0x23066f78dc290bf 0x1e4a481cb410f39))) (q (q (w 0x35f448e4b8b981a 0x1d0454a884d0cc6 0x50449b815705de 0x23044264bf3893e) (w 0x127c3b180d117e6 0x70a460c7d30f3a 0x210c03681870b32 0x65405d845706aa)) (q (w 0x12b424689d11b3e 0x10ec3ce87d31182 0x427380b5093e 0xb2e35382ca891b) (w 0x230634f8a6f1b89 0x44537c21507b1 0xe9c0cf83d7037a 0x4943be852917e7)))) (q (q (q (w 0x31c06a80fd04fa 0x127c4608790981b 0x2fca6a7c4db016a 0x1df408b852f00aa) (w 0x31c06a827d181a 0x260c54786431a9e 0x23840908679058e 0x1f6c33189050d3e)) (q (w 0x127c26d87910fbe 0x1f6e24684e7016a 0x2474155887b0ea5 0x2e2c331869f11c2) (w 0x241605a849f0f52 0x16a45c5c6391025 0xbbc54a876d10da 0x16bc3ac876f0e5e))) (q (q (w 0x6f2436c49f0876 0x67c1eb8aef14de 0x4943928529074e 0x31c06a827d01fa) (w 0x260c54786431182 0x1a7c4708679058e 0x23060b387f70cc6 0x65c48082b710f5)) (q (w 0x11bc01c82651a92 0x2304537c9d11026 0x56c0b2886d095a 0x136c21d814102ce) (w 0x13dc05a848b093e 0x21b6000890501e2 0x16bc1e68d5d08ad 0x14b2460c0010876)))))))))) (q (q (q (q (q (w 0xb2c3fb8bf38d3e 0x21b446084ad14de 0x12343ed80f1120a 0x136c21d800109ee) (w 0x139c05a848b093e 0xb041688dde8597 0xb4635382c19bae 0x123616584e70f71)) (q (w 0x1f6e23783711bd5 0x3c41778a950f86 0x5040b2892f0e66 0x14b4288878f0876) (w 0x136c3e2848d0d3e 0x123616580b5093e 0x1eb2436c055020d 0x2402165c2cb091a))) (q (q (w 0x33c3e6448d85d2 0x9240ed48c1818a 0x166c0e08905847a 0x9dc156866094df) (w 0xd5429b86bb04c6 0xbcc480466188ae 0xc7c18c826103ba 0xad405e8d3b04f6)) (q (w 0x139c3e94c0d828a 0x1fac49b8de09a9f 0x97c42687631026 0x1aec27b86fe9abb) (w 0x115c00e81230146 0x2f425688ed04ee 0x353c6e8825f1aba 0x10ec00084e70f3a)))) (q (q (q (w 0x353e16580b50916 0x1e443ab82d10f91 0xb462888757126e 0x35760b3815b0eb1) (w 0x1f7a6bec15b0ead 0x35f424f84db17e6 0x1f226c2c0b51a9e 0x37166a78dc382ce)) (q (w 0x4606c4f71819 0x122c6068dc49b9f 0x361425682cb0002 0x37843ef4c0d816a) (w 0x373c60687910f92 0x2d42458d85095a 0x379c31e4c0d8596 0x21a400387030d9a))) (q (q (w 0xf3422b80bf016e 0xa3c23782ff05f2 0x13dc07888a10b5e 0x353c28880b50916) (w 0x412f843b1ba2 0x5fa6a7c2cb181a 0x1c0c365863d0a7e 0xae405186c10d6a)) (q (w 0x115c00e82b10246 0x353c05e88ed04ee 0x30346e8825f0002 0x2d4245843b0596) (w 0x21d2091c7e10147 0x2a4c0788a950fb6 0x59c0b287f90e9e 0x48c3d5843b0282))))) (w 0x5fe05184e7109e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(2,1108007568822427798),(3,1769950938648330244),(5,14362534021),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,515044718053547161499015979150),(34,13825794191),(56,42041906563379013144303608042341171345),(62,125909182636167),(64,1062977070777917636),(71,70126147096801536703266948),(81,77073670057377926176497749),(82,10738622600),(83,896324638145159302),(86,127557309087913),(87,1085495068646211720),(90,38085074496031039651766357),(96,19949194611137382822494212),(101,103366241001619),(110,1031438677165801605),(133,125908847091925),(136,35737819324438),(138,1013431976714305681),(142,77380144848956864553558185),(143,1139534415682830529),(145,38085074496031039316205622),(146,102265387180181),(147,1071984270166999255),(153,66800826099900788803485832),(154,292768064196575261),(159,15369674899),(174,77378373754336014173970577),(176,1153060607123661005),(181,15089819494550180372486),(182,125359158239381),(183,118211795386501),(184,53332488675408),(190,127557309071529),(191,48663913296434140570902613),(197,8892375604550803300525),(200,8412674663849934520452),(205,1324087980348203014),(206,1324114368627269638),(211,74357498236005667501834374),(217,77078356160951919358492861),(218,69823350931504),(219,1008923427472842921),(220,135802303979684),(221,85771571437601),(230,32038895677780574146494492),(233,436895897461628957),(235,119989023840511190087385094),(236,90713400713236),(237,12483674284),(244,54406975053911631593898016),(246,92368775749764),(249,71335072983970160288530573),(253,5132068672287477190466749028606100),(257,9408884439714383601799),(258,3837386668333064380454),(260,30239925592079),(262,120960574922900),(270,1144045712428351662),(283,14462751783887676211216),(291,70126146993210498198151304),(299,30830597092504843537399812),(311,12081062043),(332,1837537925454864445),(335,9261116804849248575636),(337,1108016365720871127),(338,83017490423861),(339,1031423832416919700),(340,1022421581635739802),(349,454899300049461268),(350,32038784983802034472189980),(352,9445881489758484693149),(354,103915996954781),(360,1148541604333010972),(363,105565935485101),(364,9445872508950931742893),(366,139100905914525),(369,1135011022027219100),(373,14905541226988472623148),(387,140200686117036),(400,1108003719927357575),(403,117110606307488),(415,10738647175),(419,9335137994716412084412),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(427,1459212463857246212),(428,30225949706249592599789572),(439,1026937276964839556),(443,1468220762757849094),(444,1468229558850871302),(452,122060220784775),(455,1035945575865442438),(467,9408852908469007302810),(470,1148557009375502556),(471,15053020595190753755202),(473,112709740839044),(475,123615875086332472095555588),(476,113809252466820),(478,9408979023552627589310),(479,120406322233476),(480,1000293939196121152205449863212),(481,9408979014204630933664),(484,53332622811168),(487,9408979020804116955332),(492,1153061706366836926),(506,3837386691975785865248),(524,277330608654923736974124138512),(569,9076870068535266394247),(575,122060220711062),(578,123709488226454),(582,2150158270771006118245676999884844),(587,114362498449541),(588,9445602263832808652945),(589,1071984270166909094),(618,1135030266232471708),(620,436900846606229533),(623,119688342092277903713206338),(634,572017631654699070),(656,9335178524913900683425),(657,9335178533710866424028),(658,92919471177873),(669,15436906723),(678,887268507200036900),(679,132505111396521),(695,77078356052849585382924457),(698,1071984270166769830),(700,125906229469331),(719,9335178533710127866013),(724,3837377684775725842509),(725,91813382119477),(726,121501739794500),(727,262472305979671133941301526556),(731,1639371844329504812),(732,32946918338680239438708780),(742,1080994217999302828),(743,1139534415078768836),(744,105014568083509),(754,13503521126143398363182),(755,13503584177088541343790),(766,1144046262788341966),(767,1080995317645164718),(768,1144046262788145326),(769,1144046262788087982),(774,1139548159443050557),(784,1148557009039925468),(816,297082179317902340266756755650256759108570832909271046),(821,140204578291884),(822,9076816018191502762162),(826,77682818922107459954049172),(843,1153061708313116862),(844,126450683011095),(858,1751936540138848260),(859,436895898602283028),(860,1751958533056086060),(861,1787965337157812228),(862,50583374045204),(863,1823994134176776196),(864,1842008532686258180),(865,3984965149814021595204),(866,1148557009039925461),(871,3252519),(873,1842001937495810054),(874,1769972931565568044),(875,14352044320389790793794),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(880,117110136520868),(881,571992890495377430),(882,3350833),(883,1139543211977179296),(884,98531217857769513719308294),(885,8412530547011919970436),(886,3252549),(887,3285317),(888,3099395315889445421062),(890,3252551),(891,3318087),(893,14794766178158820032578),(894,14942340130748496445506),(895,14610298737421724516418),(896,13221675141),(898,3318109),(899,72539681652918763341316112),(903,76473781971626089083576337),(904,92368775725188),(906,1643872141999194156),(907,47832917008403),(908,33853944681723146380099628),(910,3006791),(911,1026900988382969956),(913,954843394345042004),(914,864771401797632064),(915,138548264091780),(916,1143994578694602878),(917,1080944183911415920),(918,963850593599782998),(924,1144037465621381325),(925,657604719426961424),(932,980480551227332701892322541600),(936,508960090515283985),(941,69823350874141),(942,9408979020803848446100),(949,1139514621720789020),(953,1148557008569901229),(954,869299194304921649),(955,77380587593332632860598448),(956,9076883578782177681577),(957,1139548160517439581),(958,80273342496822),(959,77380587521253595392843936),(960,117110136447136),(961,117110941851817),(962,117110136438931),(963,5172638443557316751253578446143660),(964,1031430430090764457),(965,9445881516150992003248),(966,9076843046387410346119),(971,1035908187637710950),(978,76473265944723366846775390),(985,810728206269186100),(992,572024230267854903),(997,468429892288651341),(998,1008886589873487968),(1010,1139534415078260870),(1017,117110941655190),(1022,47833118335029),(1024,1134992872366907445),(1026,2150098844208105591415719610859524),(1027,11342708886),(1028,1085493419378909320),(1030,132506520920197),(1032,9445872506202152616093),(1033,47833118335026),(1035,42540427911503349861769561325069213852),(1037,1148541615004549255),(1039,9445872513899875238061),(1045,1085494518890414276),(1053,9445872508951535943856),(1060,70126220825214540153864254),(1066,860223266982592544),(1071,1148557008301310109),(1076,123615875171906914477318165),(1078,92919471194247),(1080,633901772789642016568768454750),(1084,88515048603703),(1085,35738154885149),(1086,463924093772251215),(1087,131956831232054),(1088,846776247090651269),(1089,51682885672982),(1090,69825297276990),(1091,8523332619641111781512),(1092,9408852908468268966048),(1093,106115020243101),(1094,1148536116574019782),(1095,30225580658762184805892100),(1096,572024230469492798),(1097,1153061708313116883),(1098,247607957346947703477683503110),(1099,67624126308374),(1100,572008833883758614),(1101,51682885394454),(1102,9445872506202152935572),(1103,34088551882774),(1104,47832917008437),(1105,1153061709319864540),(1106,1148539965200285846),(1107,121509256011858),(1108,47834460635191),(1109,69824827506710),(1110,69824827531319),(1111,117112082432133),(1112,117112082702469),(1113,1067452075250319412),(1114,1153060609405583580),(1115,495453140528439366),(1116,1148557007965921468),(1117,120960574963893),(1118,2150165700526935801809428260470790),(1119,77380661285711337707307072),(1120,1008892638194090080),(1121,1148557007965921461),(1122,468429893160902701),(1123,9408852909568585900192),(1124,9408979012007419617453),(1125,508967237945262128),(1126,7932847631706153353351),(1127,1062975421309026473),(1128,9076843046387410722982),(1129,127008023134358),(1130,123709354033357),(1131,47834460618772),(1132,1153061709319864508),(1133,122060220317831),(1134,572024229194113079),(1135,1148541614467235975),(1136,1148557008301686972),(1137,1026943867390058592),(1138,9335160511064610136211),(1139,81919253839900),(1140,135802303979668),(1141,106115355779241),(1142,30240126828564),(1143,9445818439364976648352),(1144,1153054010859290784),(1145,105007722922016),(1146,5132068656567198261872026636910624),(1147,92368976642100),(1148,81919253856308),(1149,9445872508951536042172),(1150,1143996227424780340),(1151,1080945831702069300),(1152,262470492037476332793191841836),(1153,1008894287528755296),(1154,132503634845865),(1155,117110606307475),(1156,9445818439365111021737),(1157,118210855846020),(1158,633902378470253129724186722479),(1159,9445872513898734166197),(1160,1153060609606778941),(1161,106113409400968),(1162,120960709206164),(1163,8560185559446818193543),(1164,1148550411634393254),(1165,9408978994412616229012),(1166,9445872513898734067869),(1167,9445872497403912134830),(1168,572019281996005438),(1169,1139527817807241364),(1170,127557107761288),(1171,105015844151461),(1172,9445872508950931939516),(1173,9445872508949925167261),(1174,572010484829126688),(1175,810736450055700532),(1176,954851638131720256),(1177,963858837386477632),(1178,8892375584755768656008),(1179,88521222914112),(1180,77380661434359820882550991),(1181,69825297342526),(1182,9335052421375286984858),(1183,116011094679716),(1184,9445872513899069808828),(1185,9445872500154973159629),(1186,77380587593335931865440432),(1187,46733808001044),(1188,1148557008301629628),(1189,127005405552775),(1190,9445872513899069612189),(1191,77380144857964063808397509),(1192,9445746390018014355616),(1193,9224371956933029240979),(1194,508966138500735047),(1195,8560158544446727987336),(1196,77380587593332631719485609),(1197,572008835561537558),(1198,11208491143),(1199,1153045214430617760),(1200,1085473624411127944),(1201,1153060605781213341),(1202,117111746961556),(1203,1139534413736353968),(1204,10738647185),(1205,35738154885168),(1206,571992890495352870),(1207,9126993941),(1208,87971467427973),(1209,1044961022799683748),(1210,45633759518740),(1211,69823350833184),(1212,69825498456112),(1213,9445881522749001547998),(1214,262468981064678267941168398340),(1215,77380587633869427754893516),(1216,76171182140357687318487176),(1217,139100905971886),(1218,32989040255012),(1219,262473514794756239832709087236),(1220,572010484829143110),(1221,69825498578976),(1222,116010624778388),(1223,9335097462319832735940),(1224,851216067862069280),(1225,9335097462319832735908),(1226,382843355278901268),(1227,99517748903997),(1228,9408979018054733668509),(1229,34088551882790),(1230,71335183677961888196108370),(1231,571992890495377446),(1232,9335160511064878760114),(1233,414377900465627165),(1234,436895898602479645),(1235,69822679785510),(1236,9445818464106941382829),(1237,633901471333153050184327495884),(1238,508960090515308561),(1239,114905475416096),(1240,1153027620096827559),(1241,414377898519330836),(1242,1040433780048076967),(1243,9224480046622017282195),(1244,554002134774620228),(1245,132506252247209),(1246,8117526758670581694612),(1247,572008834085085206),(1248,15089914069593136472110),(1249,66497856775238581375606917),(1250,9335097462319832473764),(1251,69825297104947),(1252,436900846605959197),(1253,9224480046622621188243),(1254,122602056810528),(1255,108308070047826),(1256,47833118335014),(1257,34156250018197383458308128),(1258,9445881522749001547966),(1259,702614874425565238),(1260,30240126844950),(1261,139652338819167),(1262,8560320698775009263749),(1263,62870636653085369849487502),(1264,53332153073696),(1265,1031427680908943508),(1266,990909030104334357),(1267,1144031964371361887),(1268,436896998315434013),(1269,936835043887792261),(1270,35737819324454),(1271,81919790981202),(1272,1108007568553975958),(1273,10738630801),(1274,11342708884),(1275,53332622934081),(1276,88515048620092),(1277,69827176415297),(1278,69827176357953),(1279,9445818464106941358256),(1280,74357129206533206764601396),(1281,495453140528291910),(1282,633901773527709959895014596805),(1283,1153060604975915181),(1284,572024230469492830),(1285,91813382119446),(1286,9076811512392852299974),(1287,127008694296791),(1288,1108003719121903763),(1289,106115557081245),(1290,1026924081684324520),(1291,314470321470415540720478142508),(1292,77380587588826834210037908),(1293,468430991934283783),(1294,1153045214564843613),(1295,69823350833181),(1296,554003234286264390),(1297,1153045214430601376),(1298,1153060607928934560),(1299,9445818456958974943392),(1300,10738704517),(1301,103366241058973),(1302,9445602264932722991264),(1303,138001327235220),(1304,114362497957957),(1305,105014636109975),(1306,9445872513900143747260),(1307,9076843046387410083975),(1308,9445872482560035258516),(1309,117112082825397),(1310,69824827531286),(1311,124807187701924),(1312,1108007568822427783),(1313,124806717800596),(1314,118211795779765),(1315,77380661420849018577494191),(1316,9445872500153832145056),(1317,1013430327111630998),(1318,1148541614467629206),(1319,1153027618216861757),(1320,131948912238615),(1321,9298023808193663434908),(1322,495453140528439334),(1323,1044962121102721159),(1324,1148541614467727510),(1325,4685981960860727042096),(1326,9408965512753543241791),(1327,76472675504764283819761758),(1328,1148550411634352305),(1329,8117526753722108256404),(1330,594282856124500891624589729940),(1331,1139534415078768788),(1332,139101174472878),(1333,9076870068535266418886),(1334,959382179284066437),(1335,8892168405978568753288),(1336,1153060609002840221),(1337,16912146455),(1338,633901773564567414845756317716),(1339,963869838073323654),(1340,69824827285557),(1341,32989040254996),(1342,69823350931488),(1343,292763116058705949),(1344,15503909011),(1345,117109263868038),(1346,1085481872694517896),(1347,1085491218543353992),(1348,571992890360987677),(1349,17282012711237326575327518455906025508),(1350,631422264937479220554432806964),(1351,77380661434359819607212218),(1352,8855473082259450224692),(1353,17046183999),(1354,508942496181780497),(1355,508963937866604583),(1356,1080989266974941236),(1357,1144046262049292393),(1358,131956697014326),(1359,138554573095017),(1360,131956831232101),(1361,9445818456959444811983),(1362,959382732328190084),(1363,2292184663457042605729569818902594),(1364,77078356133923176916361426),(1365,35737819324445),(1366,9445881489758954578080),(1367,98410451886102),(1368,103366241173637),(1369,743151119899574340),(1370,1080994217999302821),(1371,1080994217999442085),(1372,77380587620358628872519861),(1373,382843355748802580),(1374,9445881522749001416894),(1375,106115355779217),(1376,69825498669118),(1377,123314603042287727034376258),(1378,4169459613798752714829),(1379,1130538760830238870),(1380,53332421550112),(1381,53332421115933),(1382,62129588469808),(1383,81919321194564),(1384,53332421550148),(1385,572010485097168925),(1386,572010485097603104),(1387,9445881522747390746814),(1388,1080994217999442092),(1389,1153060607593251003),(1390,122604070322238),(1391,69826371133495),(1392,83017289097266),(1393,936862535100989575),(1394,436884902144081949),(1395,9445872513899875115196),(1396,140202162667727),(1397,139102516822221),(1398,572019281996062790),(1399,981897982156210240),(1400,5131994380165357688429141639807056),(1401,69822679752751),(1402,1108007568553951255),(1403,1144034165945630846),(1404,7674638256169058181253),(1405,9408979023552426025150),(1406,8523595835),(1407,1067415241476603984),(1408,508960089911697440),(1409,1010197459362776192571587182654),(1410,120960709206197),(1411,1004416529646256264),(1412,9408965508355497582782),(1413,69827176046639),(1414,1040449725517054102),(1415,69825296998447),(1416,1148557009039663292),(1417,33853944744784538091667500),(1418,127008492937426),(1419,8523702366),(1420,9408979023553701462238),(1421,58830852235300),(1422,9408979020803647135934),(1423,1139542110049312935),(1424,468430992672219143),(1425,3837386693622905561120),(1426,59380540940324),(1427,262473817100029646078455365636),(1428,106115557138460),(1429,1459212464192790532),(1430,77380661380308928101482672),(1431,486445941273698372),(1432,9445881522748330090677),(1433,141294760886326),(1434,77078319244940828349309135),(1435,69825297129531),(1436,990861194435231796),(1437,1157565308946219072),(1438,141295700803648),(1439,21103644606216427290403542375573471260),(1440,92919471194260),(1441,1148550411634622679),(1442,468430992873545735),(1443,8892222449167586738192),(1444,103908211408928),(1445,105016044560416),(1446,77380587633858430154317856),(1447,4685909891720273322016),(1448,108312969494662),(1449,76473450488747290592059524),(1450,127008023158934),(1451,9408924972110560551080),(1452,118207567093831),(1453,8560316187477793742984),(1454,4362461201),(1455,58830852235332),(1456,69826370846779),(1457,122060220457095),(1458,423386197419933718),(1459,9445881522748665594029),(1460,9408979020801700782261),(1461,1148557009375428796),(1462,981902929958592644),(1463,12064648055249806393410),(1464,9445818460806795624557),(1465,981902380337037398),(1466,50583642480708),(1467,9408947495606255362220),(1468,127008492937429),(1469,1044962121573073032),(1470,1085494518219407496),(1471,9445872508951535780027),(1472,139105066983581),(1473,981897982156251301),(1474,9076883579334148350118),(1475,121502545199136),(1476,132504104681649),(1477,54431664578615),(1478,122060220211335),(1479,609136625549340423124380074134),(1480,1080983771162443888),(1481,3984965149814424215629),(1482,118211795656837),(1483,1044949476517675141),(1484,1044949476047986823),(1485,8560316187477793636484),(1486,72544109475047531231707272),(1487,1044957722989609096),(1488,127557309087877),(1489,8560316187478465282246),(1490,959382182505652371),(1491,1080995317645164735),(1492,633902378470248625024578281678),(1493,112713230590085),(1494,1040453574142902404),(1495,981901280825409620),(1496,9445881522748665798861),(1497,77380587620352029118341288),(1498,1144046262788169902),(1499,99515802632276),(1500,954849442665644116),(1501,1468220762757849127),(1502,968389931717247108),(1503,463906499438460975),(1504,463901001544548359),(1505,468430992672694351),(1506,53331683303456),(1507,140202431144134),(1508,103366241173661),(1509,1153045214564835488),(1510,122607224676495),(1511,815243902269440132),(1512,12148015237),(1513,9335065917328211574932),(1514,9335178533710396661980),(1515,1139534415078654100),(1516,9445872513900143747292),(1517,77380144830940816776732848),(1518,1067410293070250052),(1519,131956697530473),(1520,9408979023553499766974),(1521,99516540919941),(1522,4169450606599229276177),(1523,116008275746948),(1524,815249950120132740),(1525,572019281996030017),(1526,53332153114679),(1527,51682885673015),(1528,10738630791),(1529,9408979012007554154656),(1530,131952670482535),(1531,131956831748201),(1532,1139516821281767452),(1533,92369514045574),(1534,53332153073729),(1535,1062977070912282788),(1536,1108003720128938134),(1537,9445818464107209556049),(1538,1148557007496159389),(1539,33853944744784538091667493),(1540,18611402981157677417001080959583944770),(1541,1144046262788145329),(1543,139649251811423),(1544,125908847075538),(1545,633901773564598946092073427101),(1546,9445872506202488479932),(1547,9445818463007429894320),(1548,508966138433806372),(1549,572010485164728352),(1550,1031427681311695017),(1551,9408979020804116619421),(1552,123314344747336099095494722),(1553,120960574963845),(1554,887312492832915590),(1555,35737819283488),(1556,125908377288852),(1557,4685909891720541642781),(1558,9076870068535266394319),(1559,1148545463832297679),(1560,62128917299217),(1561,53332622934045),(1562,53332488675357),(1563,1153054010859307228),(1564,120960574529669),(1565,1085494515534733448),(1566,47834460635158),(1567,9445881521099398504670),(1568,125908847075476),(1569,77380144857966262831538351),(1570,382838957232504861),(1571,1148557009375518910),(1572,9408911461862038323398),(1573,12839352759550854438940),(1574,87970997764231),(1575,9445872506202152771741),(1576,9445872508949119705245),(1577,981890832981516436),(1578,11342626964),(1579,15053034108739421585474),(1580,9408924972660920205478),(1581,2576128490155799620174094440783916),(1582,572019281391763503),(1583,1044962122512498852),(1584,9335178530960543547549),(1585,9445818463007429746864),(1586,1139543210634780829),(1587,71335183677961894102401192),(1588,9445872513900143673549),(1589,9445746397715132317841),(1590,1108003719927685270),(1591,117112082899092),(1592,1013427027905642644),(1593,1108007568553951367),(1594,122608030015634),(1595,1080994217999245484),(1596,1139540463197888669),(1597,53330676473904),(1598,125908847075509),(1599,9335137996365948010660),(1600,126457193283751),(1601,118209647952019),(1602,633902378359595187678180262094),(1603,1157564206750924981),(1604,292763116192899092),(1605,139102651064525),(1606,123709488226439),(1607,139102516822173),(1608,139102651064477),(1609,1139534415481462938),(1610,122602056712224),(1611,53332622876701),(1612,88859885128367218314625047),(1613,1085493418707820751),(1614,571992890830938160),(1615,1062977070777794597),(1616,77380144848956864486310063),(1617,968387732627292295),(1618,1008928926910300366),(1619,123709689569415),(1620,423386197889835030),(1621,53332488675360),(1622,633902378027517763353822347440),(1623,9445872513898734149806),(1624,8560329674634894049415),(1625,53330676531260),(1626,131957436235919),(1627,391858251249369095),(1628,69825297096763),(1629,4685909891719199383574),(1630,82473305309217),(1631,139102516387987),(1632,103912372183069),(1633,277330608654923736973654376464),(1634,118211795378312),(1635,114905475432480),(1636,103908211351581),(1637,1139534415213011125),(1638,125908511531156),(1639,60480052568102),(1640,122609573044256),(1641,127556503273543),(1642,1139534415213011092),(1643,122407539720160235898421252),(1644,5192923328738667914020240177209492),(1645,454892702778163205),(1646,9408979023553500029150),(1647,9335047902374241239068),(1648,1153060606586691772),(1649,33539064520742),(1650,1080994217999343788),(1651,1144032512986611838),(1652,954862087519248519),(1653,4169432590551519699012),(1654,9408839397120100843670),(1655,118209648001171),(1656,127555161366694),(1657,123708011348104),(1658,436899746758762513),(1659,153825244228829027910474014717492913881124),(1660,11342626837),(1661,8523538487),(1662,69826371084375),(1663,572017629976780822),(1664,468430992873914404),(1665,30830486412040401280090116),(1666,77380587633869427217891501),(1667,1080990362929848399),(1668,83019436843090),(1669,30830043577577798159613956),(1670,126459138875446),(1671,12876304794493026664514),(1672,628947897160025248592247275670),(1673,69825498456124),(1674,262463237744553761983627837444),(1675,1747451633954234372),(1676,152464114477142015958780054190553332850734),(1677,51682885648391),(1678,792726454156722215),(1679,32038674285319895036256262),(1680,1008926177124515936),(1681,9445872508952140120269),(1682,262470492037476332790507159556),(1683,77380587593332633129197744),(1684,633901773380077451713015414940),(1685,995408230879887496),(1686,959382183109771397),(1687,1044931881915957381),(1688,71939646596761015184359593),(1689,122060220252295),(1690,247607957346947703477347958790),(1691,864795044384989340),(1692,8560329705974398263431),(1693,382841706011574301),(1694,108312633868421),(1695,14765695109),(1696,572019279445360657),(1697,1157564208629153856),(1698,7342511288951002693766),(1699,959376132037197956),(1700,262474119257666047147430658054),(1701,1139514613868970012),(1702,1139543212245418148),(1704,436895898468089885),(1705,436895898468065297),(1706,815244452025311382),(1707,105009199374389),(1708,1044934630695026821),(1709,554003234286264358),(1710,123705863176220),(1711,8597223167181031047312),(1712,4685981958661636603942),(1713,127557309087889),(1714,720662262109503621),(1715,2251609936497483573855380341899308),(1716,423386199232012307),(1717,9408979019154983493822),(1718,121502545084448),(1719,1783483730917580844),(1720,18777597050402363529304283675741339692),(1721,247613700556306142509884555268),(1722,572008833883758630),(1723,752170963067977783),(1724,8117378109641878962228),(1725,1139534415213011140),(1726,123705863094300),(1727,117110606307506),(1728,90713736257556),(1729,1157564200911634496),(1731,69826371108929),(1732,1157565308946088000),(1733,2292182188181463838263381710028846),(1734,9482765963555997745204),(1735,87970997739655),(1736,103907406004244),(1737,572024229798355023),(1738,69826370871355),(1739,508942496182009901),(1740,508967238012370989),(1741,108307734503444),(1742,77380144848956864553672903),(1743,2150170652891703472146772312645636),(1744,1328620168083259436),(1745,32040297616812779986280454),(1746,38387564232378275183771710),(1747,69824827367479),(1748,53332152950839),(1749,468430992672546863),(1750,1130533264413204676),(1751,51682885427238),(1752,117108055801989),(1753,1157564199972110390),(1754,1085497268072390852),(1755,252563344687448504474666156038),(1756,5152358495324309053510807603118101),(1757,77380661434346623454322867),(1758,76473302878739515617616004),(1759,981897982156111924),(1760,122105418783589787358388268),(1761,123705863176246),(1763,981897982155735094),(1764,138553096519884),(1765,1035947774888738918),(1766,1040445876421034153),(1768,391858251249393671),(1770,1040457421158686884),(1772,9408979020801700700329),(1773,981897982156013702),(1774,2028404388097684947838993942331398),(1776,1148557006153785504),(1777,1148557008301465769),(1778,633902378470167539338282705044),(1780,14905446628856040955950),(1781,132506252263593),(1782,9335137994714465509540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720462,get4 s2720462 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720462 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c433f83e500f1 0xa1c32581810b3e 0x22045e489e30272 0x1dfa038c2db01a2) (w 0x1e642787f91b06 0x102c43a8355154d 0x14ac37384570ace 0x11bc01c88bd06f2)) (q (w 0x2a4c4e887171b3e 0x10ec37f86f501e2 0x12b440e848b09b6 0x127c42780710ee2) (w 0x139c0bf8079016a 0x48c05187ab10ee 0x364419b407189ee 0xb943fc8d831b72))) (q (q (w 0x1f1c12f88a11026 0x48c273817f00e2 0x1c605187ab10ee 0x1d5a03cc0e51105) (w 0x166c1ce40a382b2 0x102c1a8837100da 0x48e2008690816b 0x2c428c81411681)) (q (w 0x1014285417f8d7a 0x2bba165cabd13aa 0x5fc3c843e5897a 0x3782245c88301ca) (w 0x28e3c887df0146 0x55c28e84150e6d 0x166c1cf44f78282 0x12a405187c88b3f)))) (q (q (q (w 0x28e0388bef0916 0x5fe44180e502fd 0x1b0429f82990c79 0x122e00e8d730533) (w 0x260a29fc5d3116d 0x348c33d862f0432 0x18aa365c5c1084e 0xb1c4c189050be2)) (q (w 0x170433c867b07aa 0x122c47647038cc6 0x122e12f8a7b08ae 0x9e413b8cdb0531) (w 0x105439a429988ae 0x55c3ee87db8a3a 0x24746aa869d0282 0x1d5c07287ad0cc6))) (q (q (w 0x5245ec7df0f22 0x247600680130022 0x127c44180f11179 0x1c405189f70952) (w 0xc4c0ce899a917b 0x220a189c613045a 0x3c43c84a7394e6 0x331a606c0711106)) (q (w 0xd445a3839d02aa 0x1d225a3c59b00da 0x28405f86bb029a 0x10ec23580370002) (w 0x115c5a387dc9a9f 0x10ec23583711a9e 0x24642e88c46968f 0x220c0788b468ba3))))) (q (q (q (q (w 0x303403880a3117a 0x166433087d4968f 0x102c1f5839d1a92 0x11ac1b8851d0e92) (w 0x1b421d845706a2 0x12846a7814d0002 0x11ac4418037094e 0x30344fb88bd0876)) (q (w 0xc4a330c0710146 0x1d24366887d07e6 0x1aec0038c211586 0x3ac24580bf02d6) (w 0xdc2508b470cc2 0x22f421d846b1106 0x403880a313ee 0x28e0388882800f))) (q (q (w 0x1af2189c1730a8d 0x1cea245c0e519f2 0x19c03087430af2 0x8a4479466180aa) (w 0x1d0e07887d28d9b 0x39462a47499106 0x220c2458790917b 0x122e038888301e2)) (q (w 0x10bc479c59b0c59 0x39462a8790968f 0x353e0388883181b 0x13c6c2c37108d5) (w 0x1540cf81bd042e 0x238413e89830efa 0x353c06380d50fbe 0x10ec3c8888301ca)))) (q (q (q (w 0x1c2458749093e 0x1664672421780e2 0x9f6036839f0736 0x1eb40388bef042d) (w 0x85e038888301e2 0xe7c1cd859b086d 0x1c400387488917 0xacc0bb8274800f)) (q (w 0x2f45f782d099cb 0xb46003821700e2 0x220c6a7c0e5100d 0x223a6c8c7911b86) (w 0x115c00e81e30532 0x3ac476827708aa 0x364412f8dd11106 0x85c038843b05a2))) (q (q (w 0x3032168c001000e 0x1c444180f10162 0xaec6b78318981b 0x9ec00e86bb1ae6) (w 0x35f469d82b504c6 0x115c01b80010282 0x446ed42638876 0x35ce0088dc69adf)) (q (w 0x11ac1318d4f0f21 0x303400380711106 0x1e10b82d10876 0xa6400e82b3111d) (w 0x97c07588ed04ee 0x303422a8457000e 0xb44441846b006e 0x1c421d82170002)))))) (q (q (q (q (q (w 0x1c62548770800f 0x1c05180f10fc1 0x28e4d28770800f 0x85e176822d0639) (w 0x98e3c884e517dd 0x59c08180e51479 0x98e05882630f3a 0x222c031805717d1)) (q (w 0x394068815901fe 0x139425488830ea6 0x1ea214cc43b08aa 0x10ec22a849f023e) (w 0x220c0728bce85a3 0x59c5e882d109b6 0x1e3c13182990f3a 0xa6627c800684c7))) (q (q (w 0x98e00382630f25 0xb460b985b10a8d 0x243a3bfc6ad0efd 0x71a445c2cf145e) (w 0x61c3c4859911d6 0x12a45f78756911f 0x1f4a517c15902fe 0x59c5178a3d915a)) (q (w 0x28be14c8263000e 0x1bfc1f98a5f12a9 0x223c3b283550d76 0x1543b6875701d6) (w 0x21c422b80150d56 0x2c406380d5006e 0x35545a089890ede 0x128425480e51652)))) (q (q (q (w 0x5fc441849f094e 0x5fe00080070876 0x29ca481c0791205 0x28bc0bf89030efe) (w 0x1d22481c2630532 0x21b4393417f82fe 0x5fc3bf888301ca 0x67c02a81bc82ff)) (q (w 0x31c06a817e8e93 0xa641318a2f1206 0x98e5f787c882ff 0x98a436c8bd1105) (w 0x2d020bfc17f0532 0x3c43d6407980f2 0x22cc2cb86269207 0x220a517c7c30f76))) (q (q (w 0x5fe0bf82991206 0xde2481c14114f9 0x6743688a5f8dee 0x35d41f985670416) (w 0x11ac01b82f10d1a 0x1b4600388830876 0x29ce0bf82990f22 0x2f3e0d1858d0385)) (q (w 0x220c0728c5514e5 0x231418d4be98532 0x21b614c886c981b 0x41c0b28deb0e95) (w 0x8bc3e9866106e2 0x248450b82b70636 0x5143608d4906aa 0x1a3459f8b0307e6))))) (q (q (q (q (w 0x27f417b80e90cba 0xdc1a180e5166e 0x1c441843b08d6 0x30ac3ab431b879a) (w 0x34435e84570636 0xa645398be90162 0xc6e003817f0876 0x317a330c5370b51)) (q (w 0x19742d74a73830e 0xc6a59fc3731412 0x1eb40bf82990da2 0x14ba0bfc00719f6) (w 0x1fda18dc6a90842 0x1842368c6af0d52 0x33e422b4be98bba 0xa6421d888301ca))) (q (q (w 0x353e3bc8cae98bf 0x2f642cb85bb1b59 0xbac50b868c9aab 0x35f41598d129afb) (w 0xf341a085af0dfa 0xfac5fe4d1386e6 0x344e6898d491afb 0x36ac0cd86cf0dfd)) (q (w 0x24846b08537094a 0x1f5c3ea8373167e 0xdc1cf85930b32 0x1f74441846b06e2) (w 0x1c21d85111376 0xf341a083510532 0x344a59fc06d18be 0x12841e68341166e)))) (q (q (q (w 0x1f72689c0370952 0x1f243ef8b3318a2 0xfa4605857498a3 0x35242c9894b0346) (w 0x1b4a6c8c3710fae 0x24846b08c21040e 0x31443028d9106e6 0x2d0406780c50efa)) (q (w 0xdc68987c902b2 0x220c3ab80e508d6 0x2cfc3e984a10952 0x5fc00386830876) (w 0x317c1e683410532 0x1154058886c8533 0x2d0214cc2990876 0xa643c846d382b6))) (q (q (w 0x184c17287748533 0xc0458147758d1a 0x78c36086bb0db2 0x9dc1e68cb9003a) (w 0x412f845704f2 0x5fc53c800690db 0x13e434340078532 0x5fe00385a30b4e)) (q (w 0xa9a14cc7d9000d 0x2d7c22b88530162 0xa0c1898358854f 0x19e2189c0b10036) (w 0x26ec34f88c904fa 0x1af424f84e7108e 0xdc443586630626 0x203c1d285a108de))))))) (q (q (q (q (q (q (w 0xa64133817f10de 0x18f412e82a706a2 0x10ec3d185a50b4e 0xa6407880070f7e) (w 0x11bc01c89d08627 0x10ec14c831301e6 0x127c4f7891a8627 0xc4c3f88b3910d6)) (q (w 0x21bc3df87a30876 0x214a0bfc00702fe 0x340c2c9835514e6 0xa9c2b5835110ba) (w 0x18f412e828908d6 0x10ec44180eb01e6 0x16942d183ab0b4e 0x1efc14c817f101e))) (q (q (w 0x1f620bfc0070f46 0x10ec2d3863d04be 0x1e003817f0b4a 0x16ba0bfc6030ae5) (w 0x60c4e24289879a 0xa9e2f685728533 0xc4e2cd823d038d 0x7121d2c4e713ed)) (q (w 0x14ca1d5c23d033e 0x9fa21ac6a9086a 0x17cc31541ad835a 0x260c33b823d08df) (w 0x16be2ea8a208b4b 0x180e2dd85970aad 0x76a35ec2db1455 0x27140ed480f8b92)))) (q (q (q (w 0x37ac2cd89169193 0x164c658491780da 0x27be0b3877e938b 0xdbc1ff83b50a1d) (w 0x26ec6f5842f0a52 0x13141b74a218d52 0x2d6a510c9bb1442 0xdba515c593070a)) (q (w 0x1c0e34f89bb0e06 0x260c60e8a3f1191 0x23260e181c70426 0x29ce0c3806d0b32) (w 0x2c0e03080550e4d 0x2ce606882c5050d 0xa1c16382cf151d 0x14a259fc2830c8a))) (q (q (w 0xec41da83d70a1e 0x232260ec97f0cf2 0x77430848c9830e 0x317e02c89c498a3) (w 0x2ed41d8836f110d 0xe142ba82191816 0x16602c81a31296 0xa1c134818103b5)) (q (w 0xb161628c0b8502 0x252c1c2861d0ae9 0x65c2b5461d8346 0x1cca689c5d91963) (w 0x18c467b4d9182ca 0x1d5416a87ae9b3f 0x36e61118cae9b57 0xd3a2d2c4210b49))))) (q (q (q (q (w 0x2324301806100aa 0x370e0c385790b2e 0x33726e2c00b0e01 0x180a6e3c5f50caa) (w 0x136c61f4dcf8a72 0x375e24884d29ba7 0xdfc0084ddb87c2 0x24142f88a2e9bbf)) (q (w 0x28be30282c905ba 0x379e25a84c51b7d 0x15d25f4c22d17d1 0xd942ae4def8ba6) (w 0x2aea6f8c5990312 0x84c0d54abb803a 0x37d60e381c31be7 0xe6a6fbc5db1201))) (q (q (w 0x2c45a044038806 0x37ac4a889ba9bf3 0x1ba428a4951885e 0x37ee21585328dd3) (w 0x24026fec4270c5d 0x284c19e4dff82ee 0x5641604a1382b2 0xdd41b98d248583)) (q (w 0x38060cc8d149a4b 0x2a526f7c3711bdd 0x16641014e0382aa 0x176c38283c08407) (w 0x2f92144c289095e 0xb9c6e043c18466 0x2f543238602895f 0x2f9617b89208e0b)))) (q (q (q (w 0x258c16a8239123d 0xb744828ca09b83 0x10ac5c14e058592 0x205c6aa86650842) (w 0x19e240bcbd50e0a 0x381e2e3835d1b5a 0x732704c25f1a75 0xd446ea4e0b83c6)) (q (w 0x181c45b4e0d82e6 0x384605e87709c1f 0x247a1f2c4d107c9 0x1dcc1834e13842a) (w 0x22e270ac6950ee7 0x101455e4e1785aa 0x368270cc6630d26 0x35ba0cec19d02ee))) (q (q (w 0x7bc1834da1896a 0x5644b188d9066e 0x87c2ff4e1b85aa 0x387e1b7839c9c3b) (w 0x2b7a710c5c3060d 0x7c40c74e238ba6 0x389e2f5862c9c4b 0x4e2714c5eb0c49)) (q (w 0x15642aa80290ce2 0x5640688a388273 0x35960318d649c57 0x1a2c2ee85db1b3d) (w 0x4e26cfcafd0d1a 0x156209cc365019e 0x37026dec5551b7a 0x29400580e30992)))))) (q (q (q (q (q (w 0x311c71086269b83 0x1562716ca610bd2 0x15da717c365031a 0x5ac37c4e318092) (w 0x1ba621d84550dd2 0xfcc343865b0cf9 0x127c25384a11a92 0x262444180370dd2)) (q (w 0x2e0a37cc43b09ca 0x19945c4835d18c6 0x1e42631c5570aaa 0x36042ac4e33915a) (w 0x38d646b8d8186a2 0x24b271bc9a50ead 0x94439a84150296 0x38da496c33d0fba))) (q (q (w 0x24b621d892d02b2 0x37064fa8dc1100d 0x119c22888ad0fa6 0x28f271bc06d04e2) (w 0x1be451ece3702ce 0x71237cce330002 0x26d40368e3791d6 0x38ee16982c31c73)) (q (w 0x1c2be8e330df2 0x2dfc3238c628df3 0x2112631c5bb146a 0x38f60b38767134a) (w 0x1be637c88ad0fad 0x38fe2be8e2d0f55 0x4c00683491b79 0x2af470c84910022)))) (q (q (q (w 0x22e446c83e10ee6 0x2f7c29c87ab0caa 0x35aa720c57d1c7e 0x1dcc5348d6b8bee) (w 0x390471f8bdf0f56 0x213c5f687e09c83 0x94c19e8e2d02ce 0x10ec4d2876c9c87)) (q (w 0x16144d287649c8b 0x210a722c43b1c8a 0x3914723c84b0b0a 0x2a6c1608de102ce) (w 0x39266ab87e09c8b 0x26943b88159066e 0x12441654e4b8876 0x19543b988b9157a))) (q (q (w 0x119c2888e4b1c9b 0x21d46f1884a9c97 0x213c0b38dc09bc7 0x59c7264e4f80da) (w 0x392c7278e4d9bc2 0x9c423384511c8a 0x15ca722c57d1c86 0x38ec7224e4b8bee)) (q (w 0x3916138857d1c82 0x1e841608e3d1bc1 0x10ec37c8e4510ca 0xfcc6db46f9800e) (w 0x38f652888829b6f 0x24bc722c4a91869 0x94c4b1833d0eaa 0x3f451580149c9f))))) (q (q (q (q (w 0x12a444580d5018e 0x5042288c1b093e 0x222e0638280802b 0xc340c282690f9a) (w 0x1b44a58c3b038e 0xcd44b38e2b002a 0x1c2be8e4f11de 0x38cc12986830df2)) (q (w 0x540c38dce802b 0x5671986f91c9e 0x1ccc48f814b170d 0x1d52515c2510472) (w 0x28ac4b18dcf9c8a 0x1ee44978dc09457 0x114403684f91456 0x26d40df4a2b88ce))) (q (q (w 0x1e240c3829911d6 0x325c3b647898a72 0x161464b87649b83 0x38ac72384e51b82) (w 0x15f4515878913de 0x1c71986f9002a 0x1c2be8e331c76 0x12a40a38c1a802b)) (q (w 0x1d9c3d089ef108a 0x1be400a87bd1c56 0x38640b38ca4802b 0x195446183c3157a) (w 0x38fc5ef87ab0ee6 0x2a621e1c7a11c82 0x2362515c7c71c9a 0x2a6c461856f1bb6)))) (q (q (q (w 0x28ac4f78e2b0f12 0x15f423384511c86 0x376455088508adf 0x28ae43287bd14e6) (w 0xf0c5158e3b0add 0x15f423386f9002a 0x2b3c0814015800e 0x56409c8dbd06a2)) (q (w 0x2694441875301ca 0x10ec138879d09ca 0x1eac5ef86ad0afa 0x95a09cc6a10d56) (w 0x145405080bb006e 0x10ec22a89891106 0x1c4205dc4a909ca 0x34406580e5189a))) (q (q (w 0x2ec3a9888302b2 0x1e3c717879d09ca 0x1ab42be85390272 0x1aac5ef86a10f56) (w 0xb3c3398c668273 0x1e8429c813905a6 0x1c2be800117be 0x375209cc0150d56)) (q (w 0x2a7212bc3650312 0x37e443643c3915a 0x220c37480e501d6 0x10ec12f8cb71312) (w 0x1dec28c456f89ca 0x1cd41ce814b0aa6 0x94411c8bb50c7e 0x68c4a585750aee)))))))) (q (q (q (q (q (q (q (w 0x1a8435589c5070a 0x1e21cec06d0a72 0xe743be4079818a 0x564272807904ae) (w 0x1f4c4f487570aa7 0xf0c2be86ad115a 0x388c2ba43c38d56 0x1e43d983850346)) (q (w 0x1ee427281590aa6 0x1ee46e782570d5a 0x1aac2be83c31532 0x276c5f743c38d5a) (w 0x1ca41ce855388ce 0x119c0ac89db00f2 0x2a6c05182570d42 0x10ec1e18d830f8e))) (q (q (w 0x1e635086ab0afa 0x31c39585850e3d 0x15f4558828100b2 0x9a44da8e3680b3) (w 0x1e24036895700b2 0x1a84355845100f2 0x1c2be8139002a 0x5642b787d680b3)) (q (w 0x223c3de89e90ece 0x2114432806d10a2 0x33c203cc0011542 0xb4c19682c3136a) (w 0x15f409c807900b2 0x1a8435686ab000e 0x2b7c4234015802a 0xcf443781670fb2)))) (q (q (q (w 0x1662d182531c5a 0x1efc51e88ad1259 0x214c726878910de 0x1e8c02c88670b0a) (w 0x1c2be885d08ce 0x139458b4059802a 0x1ab4350884710de 0x1e8a02cc01500b2)) (q (w 0x16416982c31c72 0x54003857d10ba 0x16610c85fe802b 0x1e63d38c630f3d) (w 0x23ec69483d50c5d 0x272442140a38b76 0x59c27c80a30eca 0x94c4b1833d0282))) (q (q (w 0x4e6003857d08a2 0x1f72196c9a51095 0x76209cc139115a 0x1f540e381d9817a) (w 0x1d945b4806d151a 0xcd40b380a310b6 0x11441298963067a 0x378c2738e3c8147)) (q (w 0x1e409c80a3073b 0x2cca03cc0070afa 0x160403c8b3d115a 0x1e600a80070b06) (w 0x28e71b821f0c4d 0x23ac0368a690b76 0xb0c3a9876d0eca 0x349c3ce413985aa))))) (q (q (q (q (w 0x16ec42143c38f3e 0x38dc10f8b470c4e 0x27a41e1856f80da 0xf0e003857d1712) (w 0x29a41e188ad10fd 0x157c09c80070586 0x16042c1857d00f2 0x1eaa1e1c015000e)) (q (w 0x15ba339c79f121a 0x15f45c4867313d2 0x1e9a2b7c0070b02 0xb0c534856f073a) (w 0xf0c09c80070b06 0x16042c1857d00f2 0x28a09cc015000e 0x22cc0368a6911d6))) (q (q (w 0xb0c09c878f0f86 0x160c2be8079059e 0x28e00a80070b02 0x1ab43b6832d0f85) (w 0x1c2c180a30d56 0x10ec03c82d5059e 0x191c4ce4015802a 0x16ec47d8a35093e)) (q (w 0x28e0bf857680f3 0x35aa09cc58f1c59 0x5fe53482d3060e 0x20ea196c59518c5) (w 0x16043d0439d885e 0x23b42a088d68787 0x160c4284541800e 0x127c53a456f90ae)))) (q (q (q (w 0x1be65bf8b888ce7 0x1c7e46b8e0d11d9 0x543bdc8ad0f91 0xb9445087c88f13) (w 0x1e243fc87af188e 0x38141f2483b802a 0x21b44d1875890db 0x22fc2dd8a35093e)) (q (w 0x20ec3f785810fda 0x1e4c3d7857d0876 0x1c3c487f90cc6 0x392a41dc605002a) (w 0x21b632a81db136a 0x2bbc459c35d131d 0x22fe1368653089e 0x1c9414c8c2f10da))) (q (q (w 0x80c32a853904ae 0x16142c187ed0fde 0x1fe4331883b0fea 0x1c2be87930f12) (w 0x5b44434789802a 0x252c2ba861f123e 0x31c39283850346 0x1b461d8c0b01aa)) (q (w 0x1074713483b8f26 0x109c2e0862e91d7 0x199c48288eb15de 0x14f441d48eb8cca) (w 0x1e242be85810fde 0x1faa41dc015000e 0x17b411e8b470176 0x1f8c41d89830ed6)))))) (q (q (q (q (q (w 0x16043f787930f12 0x145a41dc015000e 0x98a47dc4a9028e 0x20ec3fc8c3f09b6) (w 0x16043c987ef11d6 0x98e00a80070afa 0x18bc58f839714dd 0x260c163823d0c4e)) (q (w 0x37b42ab8647146a 0x1fb42dd8793030e 0x54003857d04c6 0x17e42b942638f12) (w 0x199c57781db136a 0x1e4a2abc63f0cca 0x16143f6883b94e6 0x1e2413188eb8fea))) (q (q (w 0x2cf2131c015000e 0x98c00385850ef6 0x10ec2294789802a 0x18a41c88d30921b) (w 0xb7416485ed047a 0x127c254867f0eb2 0xd441ae8557121a 0x15f429c82990aaa)) (q (w 0x1fb42dd8d43000e 0xe4600a879304c6 0x127c22980b50a29 0x10ec4c485610f4a) (w 0x2cf46a184e5000e 0x1fb42dd82630c0a 0x1e241c887ef0f26 0x30844e740b5802a)))) (q (q (q (w 0x21f40b988691bda 0x10ec12f827514f6 0x1fbc3f687f10fc6 0x1e4c05a82ab0722) (w 0x98c3d787891a86 0x2d600a87c9002a 0x30bc43688bf0e49 0x1fe433186550406)) (q (w 0x14e412b82990ef6 0x1fd42c187930fde 0x15f43c487ed016a 0x1c9205ac015000e) (w 0x302c06a80c70c3a 0x15f43c9806d1876 0x1c3f685810fde 0xe4405d876a8723))) (q (q (w 0x1c3f187ed0b02 0x181459e8d43016a 0x2d441d801504c6 0x1c05a88eb002a) (w 0x12f433e4015802a 0x2ee2e181da816b 0x36fa131c5eb1859 0x12f433f4391883a)) (q (w 0x6546f745578cca 0x1dee5128da08c3b 0x17c46b983f90c49 0xb2426884bd151e) (w 0x16ec3f0875705ba 0x1e262c48bfe8593 0x37a23d2c5ff13a9 0x199c40747e38d7e))))) (q (q (q (q (w 0x22fe0728cbc901f 0x25fa2dcc3cb0b71 0x203c34048eb87ae 0x1e92407c2dd0cfa) (w 0xa6c16f47a59c32 0x23ae4758678921b 0x24b6072815701fd 0x203a4abc22d1bd1)) (q (w 0x175c6b8498f8992 0x10a403983e6933b 0x268e2e3835d09a2 0x2ee24e1c0cf1385) (w 0x141c67649c581a6 0xa8e32c82a2939f 0x1dda49cc69f1271 0x1aa453847778d52))) (q (q (w 0x28f60b281149457 0x98a1cec6a90739 0xd144be42638b1e 0x7860f0871892fb) (w 0x296a060c0010181 0xd041ac47198b06 0x296e32c8b8e86b3 0x38b2537c3431a05)) (q (w 0x13b46184a718d4a 0xd061a0898694eb 0x9f24c3c3431a91 0x1a8470d427d9bd6) (w 0x2ac62d08d8a951b 0x2672567c3431a49 0x65c102499d8b46 0x28be34e8a2e840b)))) (q (q (q (w 0x24da2d2c6a90b49 0x2c6c67b44f789ee 0x32e16d80ca963f 0x133c140865108bd) (w 0x28ba06fc2db01be 0x56427b4a2f85b6 0x2dfe48d8de489ef 0x2ea5c7c3f70ae1)) (q (w 0x2ee33e86810cce 0x2ee620e85f30c59 0x30725f7c4f917c9 0x19e25ffc665096a) (w 0x36b433f4c1b87b6 0xe82616c49f06a2 0x79c3084c4d80ae 0x179638e85e498c7))) (q (q (w 0x1c76212841b0019 0x26ea573cae711b1 0x2f2a381c7031b8a 0x8a468e4c678a0a) (w 0x32de12285cc994b 0x10bc2dd8d9d071d 0x288265ec599150e 0x1c0a510c9bb1b8a)) (q (w 0x124434b470394e6 0x1b2c31384d3042a 0x307c5ec85bb0b2a 0x198c51a89830be2) (w 0x2f43ab46cb8d3a 0x33b670887c6983f 0x1ef4678c0bd0ecd 0x1e9414d830a99ef))))))) (q (q (q (q (q (q (w 0x8b436f4d039a6e 0x260c6054d1d8462 0x1c0e3818a209817 0x11521e1c3c30f3d) (w 0x15f421d88d7185a 0x35f44c44a21800e 0x12844c34c2d8876 0x11b401b86e9094e)) (q (w 0x26246168d258876 0x35ba616c43b09ca 0x18743464d2789fe 0x187627289891aea) (w 0x16b62dd85ad0cfd 0x13944c485611b0d 0x1892694c0070876 0x28d421789830be2))) (q (q (w 0x16ec331869d0d96 0x16b46db8a208d97 0x3ac16d868d0cb6 0x1f5c3b382f111ba) (w 0x262401b8c2b0b76 0x10ec00a84e508da 0x139458b8c2c81d7 0x2f415a8e348b5b)) (q (w 0x3122616c0070afa 0x27426a4c4db1b0a 0x30f41b88577032a 0x274607880070afa) (w 0x54c0604d6b8caa 0x1ba428c801b0142 0x32bc24f845308aa 0xdc401b89190436)))) (q (q (q (w 0x10ec236846b0686 0x136c623855f002a 0xf0c331869d187e 0x24e469340c1800e) (w 0x195469180c10f3a 0x198c34e85e9187e 0x30600383c30afa 0x1eaa30ec2f10c39)) (q (w 0x30606086e99c66 0x28401b83c706b1 0x136c236846b0a2a 0x114c00d8351079e) (w 0x1eac1d6849f08aa 0x30429e843b0f3a 0x5430e879086b3 0x1e7421d80070afa))) (q (q (w 0x34943de43cf86b2 0xd0c00383f30ac2 0x35c617887909a4f 0x26246938d7d8d1a) (w 0xf3c3ce84e5162e 0x362e21d801506b2 0x362c07585611af9 0x1e7427289890686)) (q (w 0x1c21d8359079e 0x35ba075c0c1002a 0x189425a84c50bde 0x15f43d5842f075a) (w 0x30400386a90b76 0x8a40da435981d6 0xd6403c82ab073a 0x10ec06080eb0d52))))) (q (q (q (q (w 0x30600380150afa 0x2f7c29c89d10029 0x1c5fa87a10caa 0x16b2060c7910182) (w 0x30437440eb8002 0x6d61c2834a8183 0x2ff423583eb1a49 0x21bc40e87c713b6)) (q (w 0xd66427843b08ce 0x1a742f48d49187d 0x5421d83590cc6 0xf3e2af80070afa) (w 0x28400d83e914dd 0x124422a84530a16 0xdc3bc8caf093e 0x136c236846b06e2))) (q (q (w 0xd6434e8c47187e 0x119c1e786410c8e 0x157c06080150876 0xf3e5158cec86b3) (w 0x235c2d6c3511375 0x35ca1e7c0c1079e 0x32bc2628de71336 0xdc462c8779032a)) (q (w 0xb9426d84ff08d6 0x311c61f86551272 0xd6435483cf0cc6 0x304003857d0876) (w 0x216c2c08864879f 0x1eec2c087bc8dd3 0xf241f589868ef3 0x2ff4564846b1a36)))) (q (q (q (w 0x217442284e7029a 0x2076003843b0b02 0x210c537cda90fa9 0x2ff600a83cf103a) (w 0x33da471c8e31089 0x16043eb85411456 0x1ff43ea4c59800e 0x1c1e7877918b2)) (q (w 0x152a1e7cbfd002a 0x18c41a9845318ae 0x13d43448273075e 0x82c64e8cfd0d1a) (w 0x2fc0b58d0b15e6 0x267c2a08dd10e2e 0x3ac42387d305e2 0x9ce000855f0876))) (q (q (w 0x13d63d6861d0f71 0x9cc421861d0fa9 0x1c2be843b09ea 0x2872139c015079e) (w 0xd44235845309b6 0x10bc6f589bb06e2 0x150635480c10876 0x34a4421427384e6)) (q (w 0xf3c139881d10a2 0x1f4a139c541002a 0x161c075871310d2 0x235c000855f000e) (w 0x5421d835909ea 0x15541a886050a7a 0x15f413985bb0a72 0x13246094359800e)))))) (q (q (q (q (q (w 0x38a21e7c6a90b76 0x12d42628b83085e 0xd6435483cf102e 0x15f429c87890aaa) (w 0x30400a830f000e 0x30821acc2730b76 0x21943f0887d10d2 0x114c24f83ad10de)) (q (w 0xd64139843b11ae 0x2fc3f143cf8002 0x2efc13a80b70a83 0x1f8412f88ed1ba2) (w 0x421d886f10ca 0xaac4c282c88a97 0x152c34e83ad11b2 0x37b42aa81730c82))) (q (q (w 0x15f44f483cf06a2 0x16ec060830f000e 0xb2600a835904e6 0x1f4a1d2c49f0749) (w 0x5416483cf8ffa 0x8a44d7862e8593 0x1d540a9854b863e 0x2364517849f0556)) (q (w 0x1f1c6bc87b90d3a 0x1c2be80150592 0x181413985bb0a7a 0x349c34642c98182) (w 0x13944c48b1705ee 0x37b22c3c0150876 0xaac1a8827b02e6 0x30421d8a2108ae)))) (q (q (q (w 0x158423547138b76 0x211417b84f90d1a 0x54003843b0b0e 0x1dc2164c2c906b2) (w 0xe7411e898f1c12 0xb2400a86a90fc2 0x32f22b0c0c104e6 0x13146f5806d1bbe)) (q (w 0x119c2b083ad096a 0x1aa41ac82730182 0x37446ee43598592 0x1d5a2b0c2f104be) (w 0x1e415585611456 0x438980bd016e 0x15f400a843b06b2 0x1aa4139853d000e))) (q (q (w 0x10046f540798592 0x263c40b8de706b3 0x10bc1ce8625047a 0x16ec16486a900f2) (w 0xc3c003857d04e6 0xb1203cc0c1002a 0x1dc4139cc3b01a2 0x213c22a84a900da)) (q (w 0xdc46a742c58876 0x10ec22a846b093e 0x136c32a8c470182 0xb14331869d187e) (w 0x302a162c0c100f2 0x1e4164c06d1876 0xb1616280b10182 0x34322b0c06d1875))))) (q (q (q (q (w 0x1c16288e31b52 0x1b413942c5802a 0x15f421d861d0eae 0x221a139cc2b000e) (w 0x252c1c2891f0c46 0x302c06a80c70f9a 0x127c0368c3b1306 0x9cc46b835108aa)) (q (w 0xb1403c80c10876 0x2c41644273802a 0x9ce03c80c104e6 0xb1413988ad1a19) (w 0x1e40608dc3000e 0x260c56d81da84e7 0x11442338702858b 0x161e13980790182))) (q (q (w 0x44009800d069d 0x191c51a85a50c3b 0x1c1430184b5098a 0x9cc3548587030e) (w 0x15ba03cc0c100f2 0x191c33e42739542 0x2a743fe8a988adf 0x161e00a800700f2)) (q (w 0x235c61e835119a5 0x2a7407880070afa 0x30403c800700da 0xdc44548a9c8b4b) (w 0x6840e282191a62 0x161c60581cf03aa 0x9cc03685a50162 0x1e406080070afa)))) (q (q (q (w 0x1f0c2c187bc8b0f 0x1df422789b68b4b 0x30bc43682031ae6 0x22cc3f086630caa) (w 0x157c00a80eb04ae 0x161c06085390532 0x34d2075c0070afa 0x3aa0e4c1c9055a)) (q (w 0x4a075c0151b52 0x80c3d9826d1396 0x21b412b88b3185e 0x13d43e386630caa) (w 0x14e414c80150876 0x1c2be85870182 0x13d407583ce89eb 0x1ff443f40eb802a))) (q (q (w 0x1c07584f58b4a 0xbaa075c079002a 0x11ac4e3803714be 0xa241d484ef1106) (w 0xaac15988e10fc2 0x37540b9827b04f2 0x1f743ec849f079a 0x235c38f845506a2)) (q (w 0x144403c80c10876 0x30b42af800101d6 0xa2600a85870a72 0x1f8436980e51155) (w 0x3ac21d87fd0eae 0x161c29c8c2d0182 0xa2614480b1002a 0x1d5c43681d510bd))))))))) (q (q (q (q (q (q (q (q (w 0x30b4144865513a2 0x14e414c801501d6 0x1c2be85870182 0x22b46b587c681d7) (w 0x161c29c80eb0f5a 0x39437140eb802a 0x1c07584f48513 0x30200ac01500f2)) (q (w 0x5600a858714e6 0x5ec40240798f32 0x2f5a060c2bb04f6 0xd844b98dbd0056) (w 0x35ba075c5390b16 0x313a15dc4b90996 0x5fc45c43a9899e 0xce411f891e8877))) (q (q (w 0x198c40f88a2847f 0x13be5a7851c8673 0x13d6354869d109d 0x161e18c89570639) (w 0x180e25a84c5175d 0xd5e31c83570a91 0x188e29c858b12e5 0x1b4e19b8e130679)) (q (w 0x6fc69781f50325 0x1c1610a81da8e07 0xbaa389c06b1c6d 0x6244ee42eb8462) (w 0xadc36e47178a72 0xbac18f471f855e 0xae436e42eb8632 0x192429147898562)))) (q (q (q (w 0x29f23f1c5c115d6 0xe423848058556 0x227240bc0f3051e 0x133c4918465140a) (w 0x440098348903b 0x11aa1b6c36d06ce 0x262240fc343068a 0x142a1a1c343068a)) (q (w 0x36fa1a2c3b1076a 0x30a42fc4b90996 0x30e00086b50d8e 0x1cc2221c4431ad1) (w 0x2cc35f46b58466 0x133c620881c8d8f 0x47c27c87f8903b 0x21f6236886989b6))) (q (q (w 0x1d5a441c2b514f5 0x227667d88878eb6 0x22743b888830fc1 0x227445087e09107) (w 0x34c44148a99526 0x56c45448838162 0x22ae44181031153 0x21c2456ca790ff1)) (q (w 0x1ab408f82ab09b6 0x1ca43928a7b02ce 0x1ab436948718efa 0x29ec1558793123f) (w 0x248e08380550f22 0x248c0b388ad0f91 0x2c445584c110e2 0x1fe2438c0d70192))))) (q (q (q (q (w 0x59c456c7c919f6 0x22ac43881031247 0x1f1c67d87ac90e3 0x119c07c487190e2) (w 0x22ae4418a670892 0x252e1e983fb0021 0x11b426d88a90a55 0x12c024857b1296)) (q (w 0x10e432684471156 0x220c5338bd70c86 0x220e43880e50982 0x9dc155891f1159) (w 0x2c407d88691136 0x21f2434c0e50982 0x220c4348a670872 0x21a643880e50982))) (q (q (w 0x36fc2238c1117fd 0x1ab4299895f02c2 0x1eb46d387af125e 0x119c26088690f8e) (w 0x29ec15a876290d3 0x1f4a438c0b101a6 0x220e427887d94f2 0x23c2434c8690f72)) (q (w 0x27f2454c6a90982 0x22ae155867d0cb6 0x248a456c42b1ae5 0x1f84454815b113a) (w 0x22743fe8922913b 0x1afa44ec8691152 0x220a491c0b30172 0x369c3d64957913a)))) (q (q (q (w 0x1f1c3dc88a9125e 0x1e22497c86912ae 0x29e43e749239246 0x24bc3da8831002a) (w 0x133c66c4957802a 0x86c534498f81a6 0x117a4d7c33b067a 0xf641d149b78192)) (q (w 0x272e3b983610b32 0xd842ca80811851 0x2e466d40818b76 0x25fa4f4cacf13a3) (w 0x58421b49fd8972 0x272e1b089cb0746 0x281625c844708b9 0x368a50ec0c90e55))) (q (q (w 0x1d240434a2185fe 0x89c0b98697080e 0xaac53482750be2 0x22840ca82e5066a) (w 0x94c078825f16ca 0xcd2043cde102c6 0x2402517cb111c42 0x11043d1879f1726)) (q (w 0x65c28b83730aca 0x16c45b2847108da 0x28d4588849f0786 0xaac15c82b11172) (w 0x1e7a52fc0010cc6 0x1e8c36e81770102 0x286c0cb82f90d7e 0x3c40008b651142)))))) (q (q (q (q (q (w 0x2b3c04083c2959f 0x9d405880b30172 0x3c40438a5f14f6 0x297e12f84e7028e) (w 0x297c27380870f41 0x139c043875294bf 0x301a043cc0514be 0x145c2a285490956)) (q (w 0xd441b0840b0fda 0x1d641cf83a1028e 0x1104647806d0b36 0xdc41b985650872) (w 0x18145b2847108da 0x159607884e70002 0xaac52fc0b114f5 0x1fb451a8081159f))) (q (q (w 0x15943c94adb8b02 0x198c04387ef15b6 0x15961298a2e810f 0x127c33b8c030a2d) (w 0x16c41a88b2e95b7 0x15f44a28d0c9727 0x19dc656850a928b 0xc4a285c6970972)) (q (w 0x308c22f819301fa 0x17c4321850b075a 0xc8c1698a690366 0xc4e1298de1145e) (w 0x9c428884670f22 0x21e04387c9010e 0x28be0438d57188d 0x2b6a5fec06d12c1)))) (q (q (q (w 0x12e42658af70be6 0x11246e2834c95b7 0x1d2456d845f08ca 0x9dc13a80b102e6) (w 0xaac23389db04be 0x29a43b881470fc2 0x242256dc25305aa 0x2b6e3d58adb1c92)) (q (w 0x2e4a601c0f108e1 0x35e4451845d0ef2 0x6cc2858643075a 0x2e240ed83070be2) (w 0xb3c16982c30f7a 0x15943c74b938272 0x159623385111726 0xb2c2b28dd91765))) (q (q (w 0x12e43318a35060e 0x2e4c58885c31172 0x6da2b2c4670a22 0x170e3e387ab0a22) (w 0x275428586431175 0x1e4c11e85f108ce 0xb94654450b9306 0x139c288850b1727)) (q (w 0x142e3fa87af01e2 0x2ece59281730371 0x3c45d98b9313a9 0x28d43f688d90b62) (w 0x12e457785ef0cc6 0x2e4e5d887af16d6 0x15d4316864f0359 0xfe43c985911892))))) (q (q (q (q (w 0x2e4c3f78c3f07fe 0x2dac25c8aef0bde 0x1fd45d886630a16 0xc320d6c7af09ce) (w 0x6ca0e8c1cf03a2 0x1d5a0d9c2d3060e 0xb5a285c7c9056a 0x191c51a42d7839e)) (q (w 0x3554332836c9727 0x19945ec4bb397b2 0x25fc1ee84649827 0x22a2611c6631146) (w 0x192422e4c2b82ce 0xc6c202862a985b 0x1ff43c8431b8842 0x13fc61f4c3b8f26))) (q (q (w 0xd445c58544989f 0x26f25c5c0d908c6 0x26f62608a670ca2 0x2ea189c4670625) (w 0xc4c44140bb94d2 0xf3c3dc43138f72 0x136c44943cf8fd6 0x228c2d88b8b1952)) (q (w 0x220e19c82c50be2 0xbbc441856111c5 0xf3c16287d301e2 0x15863f588430672) (w 0x1b4441c41d0741 0x299e2be88e306fa 0x18e41328a8b0629 0x2cfc40982ab02e6)))) (q (q (q (w 0x32a426d84f116fe 0xbbc0788c0b03fa 0x3643e98145062b 0x34841f48a67079e) (w 0x158426784b90ec6 0x2ec43f588431006 0x132c69043cf909e 0x32840ed44f18972)) (q (w 0x191c3338299120a 0x351a2b0c5970b76 0x1fe2401c75d1036 0x34fc1ad88030ffa) (w 0x130461b8deb1376 0x111c14e83a694cf 0x238419c8dbf05be 0x1f1c454815b1762))) (q (q (w 0x299e53383a78982 0x34fc1ad88030fc1 0x299c61b8deb1376 0x111c45d4a678982) (w 0x2d1c3bb85f115ee 0xb64162823d0b36 0x245c1a542c58982 0x64c223845f0192)) (q (w 0xb666f58d3f0a1e 0x130461b83ff1bd5 0x245e2b08bb28eef 0xc1c165864315d5) (w 0x119c4bf8339076a 0x2cfe3f5884f0cc6 0x2dfe5888cb70669 0x89a056c5930159))))))) (q (q (q (q (q (q (w 0xcac2fd8697080e 0x59c444422794d2 0x130406c8c229717 0x4c1a685ce9767) (w 0x13fc40d836d001a 0x1b142e384c1023e 0x441a4845c823f 0x192406b80c902c2)) (q (w 0x307450c853317fe 0x257a40dc4c102ce 0xe2c2bd4bff82ce 0x23aa0d2c5f9034a) (w 0x198c2608b8b023e 0x286c05986f0823f 0x14dc2a2801514f6 0x68c12d81bc8717))) (q (q (w 0x59469b81931a06 0x32407e8643069a 0x2aa429980d301ae 0x23ac19c88e11846) (w 0x96e5d984c10cc6 0x118a2fcc41b0a51 0x2ffc40d4b8b8c86 0xfec2b84c1d8982)) (q (w 0x316661587ee98af 0x4b44868d370f49 0x328626088e10672 0x2542656c5051b8d) (w 0x12ac28f495182ce 0x4e404385648957 0x32de3c986050f56 0x117c080844917cd)))) (q (q (q (w 0x32dc67d8790997b 0x15963028564996f 0x9c42b286050359 0x32f669f8cbc99a7) (w 0x336618180f112b5 0x1e4265bccb70f39 0x32de65b8ced9b52 0x82c1f985e506f1)) (q (w 0x271c14589890ace 0xbc407988850d1a 0x37fa079c4e51976 0xde629b8b2507ea) (w 0x76a1f9ccb70f39 0xe2c3c842438486 0xb5421d87530f42 0x1e7c3c987ab0f1e))) (q (q (w 0xf142d88bdf0556 0x2e2a1c5c1f90b9a 0x51c3a945678162 0x17963c982d50b9b) (w 0xe2c3c78a790f21 0x19945758d6e8717 0xe2e1c586790c92 0x1e4a4c4c0d908c9)) (q (w 0xe2e1f9838b059e 0x2afc0428163003d 0x26b428e87310816 0x107c00f4b8b8762) (w 0x5443988abf010a 0x29a43a98b8b0282 0x1e9c3c983a905a6 0x199c3d584e50762))))) (q (q (q (q (w 0xec44bf866f0cc6 0x30ca1c5c3f30716 0x17ec34b83a989b6 0x21400f43098612) (w 0x5442058731157e 0x279c28c85150282 0xb0c1698a690612 0x119c3c982bb0ea6)) (q (w 0x7e26584cf093e 0x127c61a40858716 0xc2660288b90ea6 0x1d4a11fc163047d) (w 0x5040a8838b931e 0x1e9c11f8731135a 0x19f432d868b05ca 0x119c18489e70f56))) (q (q (w 0x133c2e68518847f 0xc244f3823f093e 0xfcc04284670f26 0x10e46c2839a810b) (w 0xf7411fcaeb00d2 0x1ad433188a312fe 0x102c18f87a70f56 0x12bc3c845cd8a3a)) (q (w 0x13744bf83c50dfa 0x1734118866309c6 0x1e543d187a70f56 0x2141558319063e) (w 0xe94042814d07e6 0x33f437e45cd810a 0x1e9c18f82eb0c16 0xd0c28e83c9169e)))) (q (q (q (w 0x17340a684e5162e 0xbae1f980850556 0xd0e33183a50cf9 0x19f432d88dd0f21) (w 0xe2a1d2c519093e 0x279c1d2814102a6 0xbac23383430f56 0x29ea042c3f3010a)) (q (w 0x27543c8864313ca 0x118c058827a85d7 0x35bc11a844703ba 0xbac2e985fb0c22) (w 0x105456183610dca 0x1e5428c851d0946 0x7f43c987730f46 0x8d645185c70b62))) (q (q (w 0x9d40598c511a69 0x97c53d8a1b0ba6 0x8d426d87910d2e 0x2fd400f88a30b62) (w 0x5fc3a9878f0f42 0x29a416a82cf0ee6 0x1e543d387930f56 0x36aa00fc2ab0a7a)) (q (w 0xfcc00f42358ed6 0x1eaa00fc5e5010a 0xe6a175c7930612 0x51c3b8430980d2) (w 0x7e00f82ea8717 0x352a175c0690745 0x10e468445cd828e 0x19be616867c8bcb)))))) (q (q (q (q (q (w 0x1b962728cd90f21 0x7a0d2c1a50021 0xfcc3d3401f8dca 0xe6c1bf8d6e8dcb) (w 0x1a411f8a050e22 0x102c1b0813f1a7e 0x8fe28c851d093e 0x21418f86b509ce)) (q (w 0x53437282ab003e 0xd0c3d54085803e 0xe921a1c085003e 0x2141a1814d09ca) (w 0x1eaa00fc79d003e 0x1e4c350879114f2 0x1532042c511003e 0x5cc33f84630b62))) (q (q (w 0x35fc143864b0ca2 0x1e4c3c782cf11ee 0x14640a083268687 0x1e3c1678343093e) (w 0x279c3cf8015010a 0x1aac5ef84670d42 0x216288801f0f26 0x5645328b8118c1)) (q (w 0xc9e16a84cf01a6 0xc7c18c8231095d 0x21667680848687 0x12aa1d2c8050501) (w 0x343c25844638822 0x117c2f28cbc8957 0x1a8419387708963 0x207c22183b68a9b)))) (q (q (q (w 0xedc44d8816876f 0xede221881f0d82 0x1b962eb8373116d 0x12c23b5cb1710dd) (w 0x8fc398481f82ae 0x1a844f38085135a 0x1e4c35587a708ce 0x36f211fc511003e)) (q (w 0x23761b08c7d1a7e 0x263e3f886a110dd 0x1e9a4d6c0d308c9 0x12c24f2c7930d56) (w 0x35ba258c4cf01a6 0x1d4a55fc429083e 0x1a844f381470962 0x144400f84670f26))) (q (q (w 0x26b211fc23f0282 0x12c63b88361099e 0x279e26e84a30a31 0x15c39d84150e55) (w 0x16541b8839b00d2 0x31f421c808f08d6 0x127c2058d3f1822 0x4fc1b085190a3a)) (q (w 0x8fc0a6808509ce 0x23e0698c40810b 0x127c31685ed0175 0x1aac28e85190816) (w 0x1aac1878086847f 0x17b63558adb010f 0x170e35585650b85 0x4e43b88147047d))))) (q (q (q (q (w 0x258c2e185ed0b22 0x336404286ab04a6 0x5046f0838a8b87 0x29ec2b382ca95b7) (w 0x25fc15583b507ba 0xce418388a31172 0x300a2b3c4670cc6 0x1dc443284a313d2)) (q (w 0x110c2b3885b0ed6 0x2b6c28c849f0792 0x21428885c3064e 0x128c4c34b4f84be) (w 0x300c3b5877107d6 0x205c5a785670abe 0x146424f83c904be 0x170c1938adb0a3a))) (q (q (w 0x1cca2b3c0850a22 0x1f0c6f0841502c6 0x2b6c28e85670f8e 0x14440db85c3064e) (w 0x128c5614567810a 0xedc0a3851d0a32 0x216c3e3825f13a2 0x1a8459e898f0a9a)) (q (w 0x170c18780010ace 0x33640428511036e 0x17b42c8823e876f 0x1aac129896315b6) (w 0x2e41ab44a3810a 0x1e240bb827b04ea 0x1bfc37e89010dda 0x2bf43ea875715a6)))) (q (q (q (w 0xf2424f80bb03fa 0x400a84ef0a32 0x2c5c355825312c6 0xdc0a380c286af) (w 0x9d423580a10032 0x271c442895b04ee 0xcf419d82ab05ca 0x5425183570282)) (q (w 0x21412986ab076e 0x21428881b70f5a 0xc143464037876e 0xcee18785cc860b) (w 0x50419d84990375 0xd5e06b8a1c8677 0x29408380430ef9 0x19c0b1809d1a7e))) (q (q (w 0x127c3ee87db04a2 0x126628e85190816 0x21424c81470ead 0xde1db8037064e) (w 0x6b66d481ad0ff1 0x2cf2193ca2f0ff1 0xc9a1dbc6051b52 0xedc0d680371b52)) (q (w 0x6b666c8605006e 0x198c5a68c470fad 0x12660648728876f 0x5cc036859b038d) (w 0x311c42e44a3964a 0x1bc42a2454d90de 0x3a407786370182 0x34641f5847108d6)))))))) (q (q (q (q (q (q (w 0x78453784a30a9a 0x4042801505d2 0x279c1e4851d0c0a 0xb9453f82010452) (w 0x6b43e482b50632 0x5ec59540c1806e 0xfd436b8b1b16be 0x1c2c38686ef0a6e)) (q (w 0x1b454240e99896 0x3a4220846b06e2 0x14640008085002a 0x3a628e840b0792) (w 0x3a43f0869d076d 0xdc0d687c90faa 0x5340608519093e 0x30601b81ad0f92))) (q (q (w 0x8f434e85f111e5 0x1eb406c8c0b0fc2 0x3040a6851d0816 0x6b401b80850f92) (w 0x2b045878d188183 0x2c5c57e82f712f2 0x13bc28e83c90f92 0x6b430280370002)) (q (w 0x5343e440c18182 0xdc0d680c101d3 0x22ec1bc87ae8183 0x10e422089871562) (w 0x11c401c82ff05f2 0x3c45b28ca908da 0x146424f83c90002 0x1fd428e840d0fe2)))) (q (q (q (w 0x3be06080370fda 0x1bf41a182170e3d 0x3be6d480ee835b 0x103411887d91201) (w 0xc6410082e90fba 0x78600082b514fe 0x1b422f85e50209 0x23e40428519093e)) (q (w 0x1f241e489e703c2 0xdc060851d01de 0x207c3a341e1802a 0x22f423642018ed2) (w 0x410084ab0882 0x34c3ab4201893e 0x1f7420684150402 0x78428c83c90a3a))) (q (q (w 0x304042801501de 0x11b421c8c8e8183 0x51c0a680f10eb2 0x30407480c1006e) (w 0x1aac08e4037806e 0xad405c8a7a8183 0x3a66f088748173 0x94c4b186ab0675)) (q (w 0xd840be40ef8d56 0x16641d1411d8b2e 0x102c0bec06d06c2 0x214100c51d03c3) (w 0x127c0f085148677 0x281420f891c83c3 0x1cbc1b0817d0852 0xede19d803686f3))))) (q (q (q (q (w 0x7840a5808f06f1 0x21401b83b7028e 0x23e0db87ec806f 0x29ea01bc4e7006d) (w 0x17b419341e18166 0xde6331869d187e 0x8da1dbc64d1165 0x8de68c86d50826)) (q (w 0xfae37e8de90685 0x3362220c4630359 0x1664464447189ca 0x1f246ec87dc8947) (w 0x13be2cc89728957 0x153634180870ac9 0x1b407481631395 0x1a0c59d854d04e6))) (q (q (w 0x15f42c1855f0a22 0x21d2074c085006e 0x160c2af87c70bda 0x87c6404565806e) (w 0xd840368961073e 0x157c2be8d0d128a 0x33642b3c2530d56 0x3a42b28037010a)) (q (w 0x157c10082728b87 0x1c9450280108b9b 0xd8406b841d084e 0x1fb4040811d027e) (w 0x160404285cd0b86 0x3a42b2411d806e 0x1fd41bc87f881d3 0x139407487af0f92)))) (q (q (q (w 0xdc2c1811d09b6 0x1a8409c854c81d3 0x4e65c3843a823b 0x1dcc0b083d9086d) (w 0x58c350827302fa 0x21428881391bc2 0x476273811d006e 0x4e63eb8cd910c9)) (q (w 0x119c12989db047e 0x58604280370afa 0xe7a100c2011535 0x1b409f8361036a) (w 0x336454e81b58e2e 0x15f404282010272 0x3a408e8161006e 0x476233811d13b6))) (q (q (w 0x4e6341869d064d 0x15f42c281b50fd9 0x4e423887f882c3 0x1f240b087f50273) (w 0x3a408e87af0fde 0xc7a074c037010a 0x97c2218817112a 0xeb45b58d0d0556)) (q (w 0x157c0008519093e 0xaac2a5411d8b02 0x16ec1d68a35093e 0x8fe34e82018cc6) (w 0x3a401b84e70239 0x12e41c8817c823b 0x21408e87791af2 0x16042c1855f0d06)))))) (q (q (q (q (q (w 0x47634e8bb1006e 0x21408e84e70b99 0x36a43eb411d806e 0x331c316432781d2) (w 0xb9426d831d0452 0xc9c2f48c47187e 0x3a401b857d0d3a 0xf141f543278cc6)) (q (w 0x14746e584e309ba 0x102c1cf8a0507ee 0x1b40be8361042e 0x1ef442e827310c2) (w 0xdc2be80850fae 0x26da10bc0e90002 0xe8c1c283490892 0x15f40368d3f0742))) (q (q (w 0x147428c840b093e 0x15521bcc037010a 0xde21c8c3d707a6 0xc9c10bc21709ce) (w 0x3cc686411d823a 0xc9e2c1855f0dd2 0x12c415a8a5f0101 0xc9c19d84e50fc2)) (q (w 0x1f1a040c03701d2 0x3a404087ad01e6 0x1732040c0370b06 0x160c040887509ca) (w 0x20608e8037010a 0x3ce3eb80f310c9 0x35cc3be8447136d 0x34fc1ad838506fa)))) (q (q (q (w 0x102c24f83a30742 0x1394036851d0a32 0x2140798da90fc2 0x20408e80370afa) (w 0x20410b860501d2 0x12ac34e8cd28103 0x3a630280850d06 0x16045378dc3011d)) (q (w 0x23e2888085006e 0x3ce0c383611a99 0x23a08ec47110b5 0x472047c08501e6) (w 0xcb2079c08501e6 0x1f246868b33059e 0x157c30280e901e6 0x202079c0370b02))) (q (q (w 0x6dc3f7408f811e 0x85e06c82c8823b 0x2040428511023a 0x11c443242c9811e) (w 0xb266d482c8864f 0x21416482170fad 0x13ba047c08f0102 0x1fd40c382cf147e)) (q (w 0xb262af858304e6 0x6dc0b0c1610fe9 0x21401b82c9023a 0x47604780810a22) (w 0x6840e2823b02d1 0x1b44fa80df1816 0x214288827301b2 0x29cc18780370afa))))) (q (q (q (w 0x204047811d010a 0x1aac4d78bfc8103 0x16043f6408f84a6 0x11c4374411d8fde) (w 0xdc3bc811d010e 0x281420e8aee810f 0xd840be808f15d6 0x15f41b085550c9a)) (q (w 0x50404385bb006e 0x3cc1934087810a 0x21e040808701d2 0x21c3e485670fad) (w 0x1eba043c037010a 0x504042808f0272 0x21c04282170102 0x21c07787c8810f))) (q (q (w 0x2040a68081010a 0x441db8aea810f 0x28141cf83f7071e 0x23e1b0806d02fa) (w 0x3a63b385830ed9 0x214233808f04e5 0x3be04380370afa 0x3ce2728cd91539)) (q (w 0x5840798de11535 0x3bc0408141010a 0x3bc0da8037010e 0x53401b857d010a) (w 0x341a640378102 0x1fd42c187ee8103 0x1fd42c287ec810b 0x10f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(2,1108007568822427798),(3,6980034645),(5,14362534021),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,16979255381),(15,9445872499604613038167),(27,139102515896407),(34,13825794191),(44,1080995317645164721),(56,9371648620262064889941),(60,139102449369175),(62,125909182636167),(64,8043730788922128744582),(66,1080990367291875392),(67,1080989267780247616),(71,76473118415829319271751849),(81,628947897750361596845895303334),(82,10738622600),(83,896324638145159302),(86,127007553274025),(87,1085495068646211720),(90,9445872513898667016349),(92,292764215905853445),(93,9445872508950931841198),(96,76473450484245892672528553),(97,3099179116718851145732),(101,139100368904339),(110,1031438677165801605),(111,139102516584605),(116,1080990364875956252),(117,76473081517835373134643368),(133,125908847091925),(136,35737819324438),(138,1013431976714305681),(142,1035953271506542656),(143,633902378470248622275195158721),(145,77380661420849020725223623),(146,102265387180181),(147,1071984270166999255),(153,66800826099900788803485832),(154,292768064196575261),(159,15369674899),(174,77378373754336014173970577),(181,15089819494550180372486),(182,125359158239381),(183,118211795386501),(184,53332488675408),(190,125908377272489),(191,1148557008704118973),(197,8892375604550803300525),(200,8412674663849934520452),(205,1324087980348203014),(206,2150187988282608288812496662601734),(210,74357461319995124302078087),(211,74357498236005667501834374),(214,18777495598732707710884520402922766365),(217,9408979023553701093565),(218,1044962122512638121),(219,1008923427472842921),(220,135802303979684),(221,85771571437601),(228,247607957531442167461877792774),(230,32038895677780574146494492),(232,17047216301),(233,436895897461628957),(235,119989023840511190087385094),(236,743140671451734045),(237,12483674284),(240,270246217769000979),(244,54406975053911631593898016),(246,92368775749764),(249,71335072983970160288530573),(253,5132068672287477190466749028606100),(256,5192928284428313638700532328046624),(257,1148544913941799047),(258,468430989786751023),(260,30239925592079),(262,120960574922900),(270,1144045712428351662),(275,5192928284427059084441700309188769),(282,1139514613868953628),(283,1248986026960004440160805156375748569702187052),(287,631425893486010170035998826528),(289,1085469776657350801),(291,70126146993210498198151304),(299,127008962322565),(301,5192928284428276727195795161874601),(305,1108018014988288207),(311,12081062043),(313,131956832239721),(318,8744770109719291723945),(324,680113367083835445),(332,9335097462319832473769),(335,9261116804849248575636),(337,130857387729111),(338,83017490423861),(339,74357830281905344559308966),(340,1022421581635739802),(349,1139532216055480488),(350,32038784983802034472189980),(352,1153061705292783773),(354,5192923329040788656944154836017278),(357,633902378470275643323539177662),(360,1067443828376248418),(363,12886466733),(364,2832522710302662897872495254876046225059446953),(366,139100905914525),(369,1135011022027219100),(373,127557309071505),(386,69826371108911),(387,140200686117036),(388,114362498449553),(393,42540427911501838446173065414447988823),(394,191585238111871728690770301572370929123587279324373024),(397,5192923329041194539364670300881056),(400,1108003719927357575),(406,9445872508951535820988),(412,1153061709319733421),(415,10738647175),(416,32040223973969267557703684),(417,122105677222655503660146720),(418,123160269340877),(419,9335137994716412084412),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(427,1080981018557595760),(428,1085498916936999081),(438,1031444175731146949),(439,1026937276964839556),(443,1468220762757849094),(452,122060220784775),(453,1144000075715584033),(456,1044961022799651021),(462,1139543212245655728),(466,6678523076788913446944),(467,42540427911502140677686522464705691700),(468,122602056810525),(469,8892375574860163776647),(470,1148557009375502556),(471,15053020595190753755202),(473,112709740839044),(476,113809252466820),(478,9408979023552627589310),(479,120406322233476),(480,4169450606599229415441),(481,126459139391593),(484,53332622811168),(487,348491185451032967396647962663733271724119),(498,9335047910077265846336),(505,77380587593328234008477783),(506,3837386691975785865248),(513,936862535101046920),(524,277330608654923736974124138512),(538,9335137992517052792977),(541,1148557008704340161),(544,18777495616067495112125664433872830493),(545,51682885427219),(561,508960089374457885),(567,77380144848943670346776751),(569,9076870068535266394247),(575,122060220711062),(578,123709488226454),(581,554659404806723919120503537800),(582,2150158270771006118245676999884844),(587,114362498449541),(588,9371905338087692075134),(589,1071984270166909094),(593,1139536611954204808),(599,14905446628856175190060),(618,1135030266232471708),(620,436900846606229533),(623,119688342092277903713206338),(632,9335061429123894853728),(634,1157564208629399648),(635,725165859253502016),(645,864776894456184885),(656,9335178524913900683425),(657,9335178533710866424028),(658,92919471177873),(669,15436906723),(671,1076417492459233350),(672,17613995112394178188941906138840055814),(679,132505111396521),(681,1143967637505220663),(683,1139540462795194525),(688,77380587638373577205080233),(695,1153060608063275196),(698,1071984270166769830),(700,125906229469331),(707,122105677222655503794348064),(719,1085476375002161288),(722,1080990366486569012),(724,3837377684775725842509),(725,91813382119477),(726,132506252025925),(727,4686026999605779816518),(731,1639371844329504812),(732,32946918338681888840368172),(743,1139534415078768836),(744,77078356138428423997939765),(755,13503584177088541343790),(764,1153045214564942031),(766,1144046262788341966),(767,1080995317645164718),(768,1144046262788145326),(769,9335065932723455115348),(774,1139548159443050557),(782,124809201172684),(784,1148557009039925468),(785,127008962683044),(816,3837386693624248025165),(821,140204578291884),(822,9076816018191502762162),(823,9445872497405590012092),(825,633901773564567401644704571412),(826,77682818922107459954049172),(843,1153061708313116862),(844,126450683011095),(858,756683909819277361),(859,436895898602283028),(860,1751958533056086060),(861,1787965337157812228),(862,139100368961693),(863,1823994134176776196),(864,1842008532686258180),(865,3984965149814021595204),(866,1148557009039925461),(867,122406174444905658178387972),(869,77078356138428975835414709),(870,105015239254048),(871,3252519),(872,141303419248704),(873,9445872497404247769248),(874,1769972931565568044),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(880,117110136520868),(881,571992890495377430),(882,4169432591651232735311),(883,1139543211977179296),(884,1144040764491153513),(885,8412530547011919970436),(890,3252551),(891,3318087),(892,77380587593330981445533873),(893,14794766178158820032578),(894,14942340130748496445506),(895,14610298737421724516418),(896,13221675141),(897,71637415128336662732808358),(898,105015844151468),(899,72539681652918763341316112),(903,76473781971626089083576337),(904,92368775725188),(905,8560158547195238596753),(906,1643872141999194156),(908,572019282331623472),(910,123709689569413),(911,14905446628856040898589),(913,954843394345042004),(915,138548264091780),(916,1143994578694602878),(917,1080944183911415920),(918,963850593599782998),(924,1144037465621381325),(925,657604719426961424),(929,123151745474583),(932,792729753027379335),(936,508960090515283985),(941,69823350874141),(942,9408979020803848446100),(953,1148557008569901247),(954,3914970567321262461352308795752528),(955,77380587593328783764611241),(956,1035953270701236276),(957,77380587521268990233346208),(958,80273342496822),(959,9335065917328211648672),(960,117110136447136),(961,117110941851817),(962,117110136438931),(963,5172638443557316751253578446143660),(964,14905446626656480772125),(965,9445881516150992003248),(966,9076843046387410346119),(971,1035908187637710950),(978,633902378470275652120437309614),(985,810728206269186100),(992,572024230267854903),(997,468429892288651341),(998,1008886589873487968),(1009,9335137992517053227213),(1010,1139534415078260870),(1017,117110941655190),(1022,47833118335029),(1024,1134992872366907445),(1025,5172640919437137031560053692883076),(1026,103912372183072),(1027,11342708886),(1028,1085493419378909320),(1030,132506520920197),(1031,9445872502353861918877),(1032,9445872506202152616093),(1033,47833118335026),(1035,423386197420032007),(1037,42540448223626839297517530569990848705),(1038,9445872508400705970324),(1045,1085494518890414276),(1053,1139536612692500544),(1060,70126220825214540153864254),(1066,860223266982592544),(1071,9335047913926496256052),(1076,628950013370541408948631371863),(1078,77077581330138582339649705),(1080,67707704882483759451398197),(1084,88515048603703),(1085,35738154885149),(1086,1008876141962518581),(1087,131956831232054),(1088,846776247090651269),(1089,1085495067438268552),(1090,69825297276990),(1091,702631365220679733),(1092,9408852908468268966048),(1093,103366241173651),(1094,1148536116574019782),(1095,1031430429688012936),(1096,572024230469492798),(1097,1153061708313116883),(1099,67624126308374),(1100,572008833883758614),(1101,51682885394454),(1102,5152358506811170767045388040593461),(1103,34088551882774),(1104,47832917008437),(1105,1153061709319864540),(1106,1148539965200285846),(1107,121509256011858),(1108,1139543211977121952),(1109,77380587498699307063189565),(1110,8892344073304957108278),(1111,117112082432133),(1112,117112082702469),(1113,1139538264443338957),(1114,1153060609405583580),(1115,495453140528439366),(1116,1148557007965921468),(1117,120960574963893),(1119,81372987531287),(1120,1008892638194090080),(1121,1148557007965921461),(1122,468429893160902701),(1123,9408852909568585900192),(1125,508967237945262128),(1126,7932847631706153353351),(1127,1062975421309026473),(1128,9076843046387410722982),(1129,127008023134358),(1130,123709354033357),(1131,47834460618772),(1132,1153061709319864508),(1133,122060220317831),(1134,76473118411324070779592872),(1135,1148541614467235975),(1136,1148557008301686972),(1137,1035953273654026336),(1138,9335160511064610136211),(1139,81919253839900),(1140,135802303979668),(1141,77380587633869427754893521),(1142,30240126828564),(1143,9445818439364976648352),(1144,1153054010859290784),(1146,5132068656567198261872026636910624),(1147,92368976642100),(1149,436900846606352413),(1150,1143996227424780340),(1151,1080945831702069300),(1152,262470492037476332793191841836),(1153,88519209394236),(1154,132503634845865),(1155,117110606307475),(1156,9445818439365111021737),(1157,118210855846020),(1158,7084410015749225414812),(1159,9445872513898734166197),(1160,1153060609606778941),(1161,106113409400968),(1162,120960709206164),(1163,633901773933556344464890044585),(1164,1148550411634393254),(1165,9408978994412616229012),(1166,981897982155915292),(1167,9335065932172424085664),(1168,572019281996005438),(1169,262463237855265752723526688774),(1170,127557107761288),(1171,105015844151461),(1172,9445872508950931939516),(1173,9445872508949925167261),(1174,707146515089522711),(1175,76776124638478873618284631),(1176,954851638131720256),(1177,963858837386477632),(1178,8892375584755768656008),(1179,88521222914112),(1180,9408979023553701355727),(1181,69825297342526),(1182,9335052421375286984858),(1183,116011094679716),(1184,9445872513899069808828),(1185,9445872500154973159629),(1187,46733808001044),(1188,1148557008301629628),(1189,1076480171736342663),(1190,9445872513899069612189),(1191,77380144857964063808397509),(1192,1153054010859069609),(1193,9224371956933029240979),(1194,508966138500735047),(1195,9372085527155850346583),(1196,77380587593332631719485609),(1198,11208491143),(1199,1153045214430617760),(1200,1085473624411127944),(1201,1153060605781213341),(1202,117111746961556),(1203,1139534413736353968),(1204,10738647185),(1205,35738154885168),(1206,571992890495352870),(1207,9126993941),(1208,87971467427973),(1210,45633759518740),(1211,69823350833184),(1212,69825498456112),(1213,9445881522749001547998),(1214,32039670540121858879045636),(1215,77380587633869427754893516),(1216,76171182140357687318487176),(1217,139100905971886),(1218,32989040255012),(1220,120960574849205),(1221,69825498578976),(1222,116010624778388),(1224,851216067862069280),(1225,9335097462319832735908),(1226,382843355278901268),(1227,99517748903997),(1228,9408979018054733668509),(1229,34088551882790),(1230,279808000370424893023302664236),(1231,571992890495377446),(1232,9335160511064878760114),(1233,1139536613564719249),(1234,436895898602479645),(1235,69822679785510),(1236,9445818464106941382829),(1237,633901471333153050184327495884),(1238,120960574849181),(1240,1153027620096827559),(1241,414377898519330836),(1242,1040433780048076967),(1244,554002134774620228),(1245,132506252247209),(1246,9335065928323327918228),(1247,572008834085085206),(1248,15089914069593136472110),(1249,8117414157133615865989),(1250,86321663098964),(1252,436900846605959197),(1254,122602056810528),(1255,1148538315932745878),(1256,454892702778236933),(1257,34156250018197383458308128),(1258,9445881522749001547966),(1259,702614874425565238),(1260,30240126844950),(1261,139652338819167),(1262,8560320698775009263749),(1263,62870636653085369849487502),(1264,53332153073696),(1265,1031427680908943508),(1266,1157564203730337856),(1267,436899197472735261),(1268,144296839433669864773165352837227412168722),(1269,936835043887792261),(1270,35737819324454),(1271,1139534413736353961),(1272,1108007568553975958),(1273,10738630801),(1274,11342708884),(1275,53332622934081),(1276,88515048620092),(1277,69827176415297),(1278,633901773896658352168020648140),(1279,9445818464106941358256),(1280,74357129206533206764601396),(1281,495453140528291910),(1282,139102919499972),(1283,1153060604975915181),(1284,572024230469492830),(1285,91813382119446),(1286,9076811512392852299974),(1287,127008694296791),(1288,1108003719121903763),(1289,1153027619291512989),(1290,1026924081684324520),(1291,314470321470415540720478142508),(1292,77380587588826834210037908),(1293,468430991934283783),(1295,69823350833181),(1296,262474118261451783627883208710),(1297,1153045214430601376),(1298,1153060607928934560),(1299,9445818456958974943392),(1300,10738704517),(1301,139104395993245),(1302,9445602264932722991264),(1304,114362497957957),(1305,105014636109975),(1306,9445872513900143747260),(1307,9076843046387410083975),(1308,9445872482560035258516),(1309,117112082825397),(1310,123709958094993),(1311,124807187701924),(1312,1108007568822427783),(1313,124806717800596),(1314,118211795779765),(1315,77380661420849018577494191),(1316,9445872500153832145056),(1317,1013430327111630998),(1318,1148541614467629206),(1319,1153027618216861757),(1320,131948912238615),(1321,9298023808193663434908),(1322,495453140528439334),(1323,1044962121102721159),(1324,1148541614467727510),(1325,70126220933327874010955926),(1326,9408965512753543241791),(1328,1148550411634352305),(1329,8117526753722108256404),(1330,594282856124500891624589729940),(1331,348491185451025536431607992030871912693847),(1332,139101174472878),(1333,9076870068535266418886),(1334,959382179284066437),(1336,9408979020804318355649),(1337,139103590326441),(1338,69826572460049),(1339,963869838073323654),(1340,69824827285557),(1341,32989040254996),(1342,69823350931488),(1343,292763116058705949),(1344,15503909011),(1345,117109263868038),(1347,1085491218543353992),(1348,571992890360987677),(1349,17282012711237326575327518455906025508),(1350,140204712665245),(1351,77380661434359819607212218),(1352,8855473082259450224692),(1353,17046183999),(1354,508942496181780497),(1355,508963937866604583),(1356,1080989266974941236),(1358,131956697014326),(1359,138554573095017),(1360,131956831232101),(1361,9445818456959444811983),(1362,959382732328190084),(1363,2292184663457042605729569818902594),(1364,77078356133923176916361426),(1365,35737819324445),(1366,9445881489758954578080),(1367,98410451886102),(1368,279807395833728110513388732462),(1369,743151119899574340),(1370,1080994217999302821),(1371,1080994217999442085),(1372,77380587620358628872519861),(1373,3136216737647807332357),(1374,9445881522749001416894),(1375,119860794556561),(1376,69825498669118),(1377,123314603042287727034376258),(1378,4169459613798752714829),(1379,1130538760830238870),(1380,53332421550112),(1381,53332421115933),(1382,62129588469808),(1383,103913848496181),(1384,53332421550148),(1385,572010485097168925),(1386,572010485097603104),(1387,9445881522747390746814),(1388,1080994217999442092),(1390,122604070322238),(1391,69826371133495),(1392,83017289097266),(1393,936862535100989575),(1394,436884902144081949),(1395,9445881522749269713084),(1396,140202162667727),(1397,139102516822221),(1398,572019281996062790),(1399,981897982156210240),(1400,5131994380165357688429141639807056),(1401,69822679752751),(1402,1108007568553951255),(1403,1144034165945630846),(1404,7674638256169058181253),(1405,9408979023552426025150),(1406,8523595835),(1407,1067415241476603984),(1408,508960089911697440),(1409,138549807693961),(1410,120960709206197),(1411,1004416529646256264),(1412,9408965508355497582782),(1413,69827176046639),(1414,1040449725517054102),(1415,69825296998447),(1416,1148557009039663292),(1417,33853944744784538091667500),(1418,127008492937426),(1420,9408979023553701462238),(1421,58830852235300),(1422,9408979020803647135934),(1423,18777455061154226417482989511427604516),(1424,468430992672219143),(1425,3837386693622905561120),(1426,59380540940324),(1427,262473817100029646078455365636),(1428,106115557138460),(1430,77380661380308928101482672),(1431,486445941273698372),(1432,9445881522748330090677),(1434,77078319244940828349309135),(1435,69825297129531),(1436,99517480599709),(1437,1157565308946219072),(1438,141295700803648),(1439,348491185430750557793254641208768615604288),(1440,92919471194260),(1441,1148550411634622679),(1442,468430992873545735),(1443,9445818464106471358633),(1444,103908211408928),(1445,105016044560416),(1448,108312969494662),(1449,76473450488747290592059524),(1450,127008023158934),(1451,9408924972110560551080),(1452,118207567093831),(1453,8560316187477793742984),(1454,4362461201),(1456,69826370846779),(1457,122060220457095),(1459,9445881522748665594029),(1460,9408979020801700782261),(1461,1148557009375428796),(1462,981902929958592644),(1463,12064648055249806393410),(1464,9445818460806795624557),(1465,981902380337037398),(1466,50583642480708),(1467,9408947495606255362220),(1468,127008492937429),(1469,1044962121573073032),(1470,1085494518219407496),(1471,42540468506036442949093367378651611305),(1473,981897982156251301),(1474,9076883579334148350118),(1476,132504104681649),(1478,122060220211335),(1479,74357719601440902302277839),(1480,1080983771162443888),(1481,9445872508951536099516),(1482,118211795656837),(1483,1044949476517675141),(1484,1044949476047986823),(1485,8560316187477793636484),(1486,72544109475047531231707272),(1487,1044957722989609096),(1488,127557309087877),(1489,8560316187478465282246),(1490,959382182505652371),(1491,1080995317645164735),(1492,633902378470248625024578281678),(1493,112713230590085),(1494,1040453574142902404),(1495,981901280825409620),(1496,9445881522748665798861),(1497,633902378470248623925267964085),(1498,1144046262788169902),(1499,99515802632276),(1500,9445818460806728515759),(1501,1468220762757849127),(1502,968389931717247108),(1503,463906499438460975),(1504,463901001544548359),(1505,468430992672694351),(1506,53331683303456),(1507,140202431144134),(1508,103366241173661),(1509,1153045214564835488),(1510,122607224676495),(1511,8523427179288220205191),(1512,12148015237),(1513,9335065917328211574932),(1514,9335178533710396661980),(1515,1139534415078654100),(1516,9445872513900143747292),(1517,77380144830940816776732848),(1518,1067410293070250052),(1519,131956697530473),(1520,9408979023553499766974),(1521,99516540919941),(1522,572019281996005441),(1523,116008275746948),(1524,4685981960860726730799),(1525,572019281996030017),(1526,53332153114679),(1527,572019281995948097),(1528,10738630791),(1529,9408979012007554154656),(1531,131956831748201),(1532,1139516821281767452),(1533,92369514045574),(1534,132504104542374),(1535,1153045214430617793),(1536,1108003720128938134),(1537,51682885550135),(1538,1148557007496159389),(1539,33853944744784538091667493),(1540,18611402981157677417001080959583944770),(1542,257522057164158973076612423712),(1543,139649251811423),(1544,125908847075538),(1545,9445872508951536042203),(1546,9445872506202488479932),(1547,9445818463007429894320),(1548,508966138433806372),(1549,9445872513899808006341),(1550,5192925808548198156435245430907073),(1551,702608274738290709),(1552,123314344747336099095494722),(1553,633902378470248623924932419732),(1554,887312492832915590),(1555,35737819283488),(1556,125908377288852),(1557,1139543211977121985),(1559,1148545463832297679),(1560,62128917299217),(1561,53332622934045),(1563,1153054010859307228),(1564,120960574529669),(1565,105564391268405),(1566,47834460635158),(1567,9445881521099398504670),(1568,125908847075476),(1569,77380144857966262831538351),(1570,382838957232504861),(1571,1148557009375518910),(1572,9408911461862038323398),(1574,127557309087879),(1575,77380661420846272550281435),(1577,981890832981516436),(1578,11342626964),(1579,74357498236005668240351430),(1580,76473450457220446952407104),(1581,2576128490155799620174094440783916),(1582,572019281391763503),(1583,127004935749767),(1585,4169459613796068098093),(1586,1139543210634780829),(1587,1153061707440578720),(1588,9445872513900143673549),(1589,9445746397715132317841),(1590,1108003719927685270),(1591,117112082899092),(1592,1013427027905642644),(1593,1108007568553951367),(1594,122608030015634),(1595,1080994217999245484),(1596,1139540463197888669),(1597,53330676473904),(1598,125908847075509),(1599,9335137996365948010660),(1601,118209647952019),(1602,633902378359595187678180262094),(1603,1157564206750924981),(1604,292763116192899092),(1605,139102651064525),(1606,123709488226439),(1607,139102516822173),(1608,139102651064477),(1609,1139534415481462938),(1610,122602056712224),(1611,53332622876701),(1612,88859885128367218314625047),(1613,1085493418707820751),(1614,571992890830938160),(1615,1062977070777794597),(1616,2854842515468004553090507766110338565773992085),(1617,968387732627292295),(1618,761198506106298407),(1619,123709689569415),(1621,53332488675360),(1622,1148557008704381135),(1623,9445872513898734149806),(1624,4058752127208773836847),(1625,53330676531260),(1626,131957436235919),(1628,69825297096763),(1631,139102516387987),(1632,103912372183069),(1633,277330608654923736973654376464),(1634,118211795378312),(1636,103908211351581),(1637,1139534415213011125),(1638,125908511531156),(1639,60480052568102),(1640,122609573044256),(1642,1139534415213011092),(1643,122407539720160235898421252),(1645,454892702778163205),(1646,9408979023553500029150),(1647,9335047902374241239068),(1648,1153060606586691772),(1649,33539064520742),(1650,454899300049502253),(1651,1144032512986611838),(1652,954862087519248519),(1653,4169432590551519699012),(1655,118209648001171),(1656,8486204891529061244949),(1657,123708011348104),(1658,436899746758762513),(1660,11342626837),(1661,8523538487),(1662,69826371084375),(1663,572017629976780822),(1664,468430992873914404),(1666,77380587633869427217891501),(1667,1080990362929848399),(1669,30830043577577798159613956),(1670,126459138875446),(1672,628947897160025248592247275670),(1673,4169432591651031146543),(1674,262463237744553761983627837444),(1675,1747451633954234372),(1676,152464114477142015958780054190553332850734),(1678,15089945617330784911409),(1679,32038674285319895036256262),(1680,1008926177124515936),(1681,9445872508952140120269),(1685,995408230879887496),(1686,959382183109771397),(1689,122060220252295),(1690,247607957346947703477347958790),(1691,864795044384989340),(1692,8560329705974398263431),(1693,382841706011574301),(1694,108312633868421),(1695,14765695109),(1696,572019279445360657),(1697,1157564208629153856),(1698,7342511288951002693766),(1704,436895898468089885),(1705,436895898468065297),(1707,105009199374389),(1708,1044934630695026821),(1709,554003234286264358),(1710,123705863176220),(1711,8597223167181031047312),(1712,4685981958661636603942),(1713,127557309087889),(1714,87971467542661),(1715,2251609936497483573855380341899308),(1718,121502545084448),(1719,119860593524904),(1720,92367500091455),(1721,119860593524790),(1722,572008833883758630),(1723,752170963067977783),(1725,1139534415213011140),(1727,117110606307506),(1728,70126147164285704071454740),(1729,1157564200911634496),(1731,69826371108929),(1732,1157565308946088000),(1734,9482765963555997745204),(1735,87970997739655),(1736,1013408883009814544),(1737,572024229798355023),(1738,69826370871355),(1739,508942496182009901),(1740,508967238012370989),(1741,108307734503444),(1743,21103786607845476247582132495257681956),(1745,32040297616812779986280454),(1746,38387564232378275183771710),(1747,69824827367479),(1748,53332152950839),(1751,51682885427238),(1752,117108055801989),(1753,1157564199972110390),(1754,1085497268072390852),(1756,9445872513900009455807),(1757,77380661434346623454322867),(1758,626467786025566774630070681732),(1759,981897982156111924),(1764,138553096519884),(1765,1035947774888738918),(1766,1040445876421034153),(1769,9445881521099398504543),(1771,8265145769249046364316),(1772,9408979020801700700329),(1776,1148557006153785504),(1779,9335065932723052249140),(1780,14905446628856040955950),(1781,132506252263593),(1784,129757741392005),(1785,126455716831366),(1786,8560325171035266678918),(1787,21103786620225480697436294949256937516),(1789,9445818456959310471328),(1790,9445818463007429730480),(1791,17614319690372888063741565640496234533),(1792,17614360195764928077432756408097587204),(1793,508960088569397265),(1795,9445872504003733717197),(1796,382841706145816605),(1797,32038895677780574146437148),(1799,34156176262752335741722694),(1800,9371648620261259255829),(1802,633902378470293669817414828225),(1803,1148557007965921437),(1804,9445881522749001294014),(1806,1080995317645164711),(1807,574473094822490829554969542788),(1810,851279296895164548),(1815,1044961022799421573),(1816,74357498236005667501695111),(1827,1080989269927731296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720462 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e72077cc2b0f25 0x3bc1f940f3806e 0x143a09cc0371a86 0x1d742238c4d06fe) (w 0x10bc06c88bb0fca 0x58635484c1186e 0x1e3a10bc0d91379 0x22ac53e423b9876)) (q (w 0x8ee187823a8593 0x8ea193c4c10fc5 0x4e60798139042e 0x35bc40d83611409) (w 0x59c5ff8a25023e 0x14ca10bc4c10d5a 0x2ecc47586431942 0x198c34f8aa91846))) (q (q (w 0x2fbc3d5423b8982 0x85c3c987a70476 0x119c09c80370f3a 0xad453d87908677) (w 0x26b43c780b10ea6 0xcec1b08c7d1882 0x4e423382170f26 0x4e601b879d0982)) (q (w 0x85e1d180410731 0xc4a09cc1390f41 0xdc3f581b71a86 0x1ee443e8b3e8627) (w 0xdc18987eb036e 0xcec43e8d828677 0xdc3f581b70f72 0x6541138b7e8677)))) (q (q (q (w 0x97c146828f05ca 0x5dc58f42278fa6 0x2bf41ba82071a3e 0x2bb452a8cfd1242) (w 0x14dc2ea84f914f2 0x37843a1822686eb 0x210c4238375109e 0x6dc3dc83e91096)) (q (w 0x89e01b84f10996 0xfa411383751b05 0xc4c425833b09e2 0x210c3f581b70f72) (w 0x4e401b884711c6 0x200c16c42278002 0x34fc0b0895907fe 0x10bc1938c371bd6))) (q (q (w 0x350c26084670b36 0x89c09c8161806e 0x2ffc08f8c1c85b3 0xdd208fc4c10d5a) (w 0x1fb43fa87f10dca 0xcee233811f0ff2 0x19441a88ab30dc1 0xcec3d788bb1312)) (q (w 0x47c3f6823b0a6e 0x89c260800108ce 0x1f4a113c2d904e6 0xc3c1e780371b4e) (w 0x369c27a42d9806e 0xdc16c87d3006e 0xd0c45f828c85b3 0x29ec05986bf095e))))) (q (q (q (q (w 0x33943b182b50172 0x211c438825f103a 0x50418a40b99096 0x2e43dc80d913ea) (w 0xb6442586e500da 0x286c09c82270002 0x2e601b88e31086 0xbc4346846919fd)) (q (w 0x2e442785d515da 0x4e411382d91096 0x1f4a05cc0371086 0x1b8205cc0b9006e) (w 0xd442a481730cea 0x1ff43dc80d9190e 0x1f4c01b88430a6e 0x89c01b88e30172))) (q (q (w 0xdc426d8c028173 0x13043548deb186e 0x59454a874e85b3 0x21d43e387810282) (w 0x8ec3fe82ef1b4e 0x89c187813905b2 0x1ddc53342d98172 0x1ddc16243158d52)) (q (w 0xb22162c3150d52 0x22a40a086a90982 0xc3c09c82c5044e 0x1f82164c0b9044e) (w 0x2e4113830f0476 0x1f7205cc2c905b2 0xb6416480b917de 0x109c00640b9844e)))) (q (q (q (w 0x245c5ea4227883a 0x1664047423b8982 0x4e405c84670593 0x8ee354823a8173) (w 0x47a0e4c2610391 0x119c3f78c590592 0x2e401b88450272 0x96e34f825a84c3)) (q (w 0x4e443282c5858a 0xc3c05c8037108a 0x1a6437142d984c2 0xb643eb82610172) (w 0x5041d243158172 0x36445d87810ca2 0x4e416c83150f7a 0xdc05c88450982))) (q (q (w 0x119c09c82c904c2 0x191432781a68173 0xb2c6ab87d28273 0x360c59f86550972) (w 0xc4c05c8467109e 0x3cc3f581b70f72 0x1a0c4344261806e 0x2e418981b704c2)) (q (w 0x98607980370fd6 0x98215ec8c50579 0x1f4c01b87b90ffa 0x9744cb42c9806e) (w 0xb2e06c881310f6 0xdc3e982c904c2 0x98406f876284c3 0x1e4a130c0370592)))))) (q (q (q (q (q (w 0x98423380ef023e 0x1a0c61d83a681df 0x2e41308cad0d3e 0x11b435a8a508593) (w 0x5040b284db063e 0x23ac21c85330a52 0x238415582c91552 0xdc49786630d3e)) (q (w 0xc3c13080b90982 0x96c44e40ef81de 0x119c0b0811f0f5e 0x3bc13080b9006e) (w 0x98434182c4823f 0x3bc05c803712ae 0x1e3201bc11f061e 0x3be32686430b26))) (q (q (w 0x30dc131875d0a1d 0xa1208fc4c10d52 0x260a0b0c67f156a 0x47c0b087e5034a) (w 0x1944326844706b6 0x22ec5eb86430c92 0x130405c846701b2 0x27e201bc261006e)) (q (w 0x284061411f8556 0x2374338801e8143 0x14e41b0855501d6 0xdc05c858b036a) (w 0x162c0da80f2803f 0xe62061c0370172 0x3341a68ca7070a 0x13045318c11140a)))) (q (q (q (w 0x172400f818d0186 0xd842c58555036a 0x2e401b85390c46 0xde49d8d9e803f) (w 0x1a2a05ccd710f55 0x11f2061c65f05f6 0x164c2bb40cd8a06 0x18c6d840eb8702)) (q (w 0x586222847c81e7 0xd220d2c5eb14d5 0x25d422a425b9742 0xb16275851a84c3) (w 0x2134417880910b1 0xb6610d8a2c8593 0x2a414e8129022d 0x304447540a98cfa))) (q (q (w 0x111c25a8665085e 0xc4e155831e8253 0xc5633283b512fd 0x19f414e81250209) (w 0x324c054847f0726 0x12d429685290cca 0xb7c2bc879a8153 0x23ac682829d022e)) (q (w 0x19941da830f0cfa 0x10bc00a815b096a 0x2af44bb8840822f 0x1e6a092c0150536) (w 0x341409282df14e6 0x1274321867d11d6 0x2a441e8233022e 0x19941da830f02b6))))) (q (q (q (q (w 0x10bc00a852d0282 0x24ca08bc4b50a52 0x12d429685110152 0x1cfa08bc015022e) (w 0x14a421881170152 0x1fa2054c015096a 0x1e6208bc7e7003e 0x29fc3da412594e6)) (q (w 0x24c411981250ebe 0x144433288eb02b6 0x20b439e852d0282 0x14a421784310252) (w 0x13f4054c0a9096a 0x1a02094c6ad024b 0x543db429d85a6 0x7c3cc42df8f6a))) (q (q (w 0x7c00a87228677 0xde61bd847c86eb 0x1a221c7c5010bf1 0x1e6a1c9c5d51ab6) (w 0x14041bc43a5802a 0xe9e2808bca86f3 0x20aa1dbca251ade 0x2e446e5834916da)) (q (w 0xf3e0088013001a 0x2eba1d2c3a50f31 0x15ea1e9cb73002a 0xf6632c847d0c9a) (w 0x1c421f5c65719b9 0x140463543f381ee 0x11a6181889e87ff 0x35bc03682390379)))) (q (q (q (w 0xe9c0928a2505b2 0xeda16cc6ad02ce 0xede0b386ad024a 0x914071827d18f1) (w 0xcf41db89f50efe 0xd242e78b6d14d2 0x340088013069a 0x59c1d38125144a)) (q (w 0x258c071427d8d5a 0x1ab44fa877f0472 0x249c19b40e382ce 0x38c0c78967059e) (w 0x9f40e781d505b2 0x4c1a683490b9e 0xe9c092800d0022 0x38e0b386ad144a))) (q (q (w 0x2b1a066c6570199 0x1254286418f8c7e 0x1a320eac47f0906 0x312213ec4e90bb6) (w 0x151a16cc5f5070e 0x101c044417982f2 0x195c28183bc8113 0x19fc33186b0876f)) (q (w 0x1a439943bd8d02 0xdb425f845c880f 0x196c56e848088db 0x31ba238c63f0c92) (w 0x8b420c44958ca2 0x194423e422b8456 0xd3423e44ab8c8a 0x543e744b18696))))))) (q (q (q (q (q (q (w 0x1c3f444dd8fa2 0x2b1208bc11709df 0x7c41144f58822 0x141c6df44f9802a) (w 0xc8412d454b8a12 0xe0432c8a810732 0x1edc00f82de84b7 0x1536177877c8643)) (q (w 0x33fa1f5c50307d5 0x171c2ad455585e2 0x198c34e8a348ab7 0x75e05b81d68acb) (w 0x288a2b3c43f08a9 0x140c29845c3897e 0xbec5b045cd8d4e 0x15ac5dd856885f7))) (q (q (w 0x179626184648b9f 0x1df22f6c4c91479 0x17e626d80e5137e 0x120c32c8be50f2d) (w 0x1cec2f684db0bf2 0xefc0a28149123a 0xd341d983b90696 0x195c28184b08bdb)) (q (w 0x1c9c2f687290bf3 0x17b40a68d208bdb 0x17b61d983b9077e 0x1ac23e8cd10735) (w 0x195c1a6834b0692 0x17b43888e030e76 0xecc1dc85f91a42 0x1ca22a6c54d077e)))) (q (q (q (w 0x3943be854d137e 0x136c1a6834b0906 0x196449087968bdb 0x153439484db0bda) (w 0xa34072847e8bdb 0x17b41a588910c6a 0x34822fcc54d0e52 0x17e43cb462389da)) (q (w 0x17b425886590efa 0x12c62a6872905ee 0x18022a6c3030ef9 0x17b62bb8571043e) (w 0x1bfc2fcc6f50b9d 0x12c40718aee8c8b 0x1c9c1d983bf0772 0xefc1dc83b30c46))) (q (q (w 0x6546ba877c8c47 0x1e5c2e986590af6 0xd3c31189210d1a 0x1cea2a6c54d0696) (w 0xd2420584150612 0xb0438843098696 0x12a4393891d0d42 0x136c2588aef0a2a)) (q (w 0x1ca42818d210612 0xefc1d983b90a9a 0x11944e2891c8583 0x145428e849f028e) (w 0x348418484db0692 0xee42a687290a06 0xb0439183bf0766 0x195c1a6834b08fa))))) (q (q (q (q (w 0x1c9a160c54d0e52 0xefc1608b7306ea 0x231a160c3b30772 0x1a7c054430982ce) (w 0xdd606b84608153 0x153606380d50e59 0x14602d80510e59 0x16e02a80610e59)) (q (w 0x15ee69d80bd128d 0x188e5c8800d0581 0x19d62128ca70026 0x11fa0d2c3870349) (w 0x23b43f04699960e 0x2c40b988fd0daf 0x1b5a370c831199a 0x101423f46d78162))) (q (q (w 0x38c40d346e58802 0x19641c38a0c8ddb 0x21943748d008ddf 0x216c2488b790de3) (w 0x216c0b986f08e17 0xe840d785748e1b 0x2de42c983f9080a 0x1c2c5b68b830e1a)) (q (w 0x11140b9835b08be 0x18020d7c02f06a2 0xe3424c470b844a 0xbc22286590906) (w 0x216c0b986f1035e 0x20c437087ab06a2 0x23f20d7c02f19ce 0x11140b984610dae)))) (q (q (q (w 0x147a0d7c831035e 0x11245d24499828e 0x1b8600f88768daf 0x6be41881af1082) (w 0x115c22a83510ce5 0x1bc61c0882a8ce7 0x117a1bac36306e9 0x323c43b470d8976)) (q (w 0x179238bc2b50ee2 0x10944c045e581a6 0x1c8e1b28df10746 0x2a92392cb030f51) (w 0x2fc4084845f004a 0x960ad84c30bca 0x37f22f2c6a31659 0x3d424145c58b8a))) (q (q (w 0xec41dd84d68e77 0x1d1e1fc84368e87 0x1d765b6837b0019 0x3ac3d988e51369) (w 0x95c69c86590532 0x2a643c785a50a72 0x181416f80eb8afa 0x18145bc85a485bf)) (q (w 0xfe41ea8dbe8ed7 0xd9c63847778922 0x1e362598dbe86cf 0x1e5e21684231b7d) (w 0x1eca112c2250115 0x27aa3dbc0f701ea 0x100e031841f0806 0x1b6c26f865d1411)))))) (q (q (q (q (q (w 0x191226fc6f30dea 0x1b62322cb0107ea 0x37ec6df45f98bf2 0x1f6e0928a271bce) (w 0x14b429984fd0f2d 0xffc2638dbe8f2f 0xffe0af8797096e 0x306225bc38f1b7d)) (q (w 0x131e2da871903ba 0x1ef238ccb8d0699 0x1e5e1b8838115da 0x16634980590669) (w 0x1f8e0ac8aad1425 0x1f9626d84e51401 0x173a401c1470ea9 0x2f0c28b480989be))) (q (q (w 0x206e2138bda8a2f 0x9061208a690df1 0x36fa37cc14912ed 0x1bbc3788a0f06b6) (w 0x23543c6481d888a 0x20743bc810b1936 0x11b46df478d888a 0x69632c81a488db)) (q (w 0xe622dec5bd1b69 0x1dde5bc83810eee 0x1d540a88d6d0215 0x109c3998dbf0976) (w 0x42c64d840b0866 0x1ddc2d2878f02fa 0x1dde2be83610216 0x1eda40ec06d16f9)))) (q (q (q (w 0x52c28e481f9a7e 0x207420584330e66 0x1de43c78b7909b6 0x11b23bbc7771532) (w 0x2a643b586ef09fa 0x1ee43c687c30b4a 0x2292236c4450eee 0x102411245a58a96)) (q (w 0x1ccc0a58d6c844b 0x102c20d841f0f72 0x1dde0a6851e8ed7 0x1d5424f840b0931) (w 0x1ee41ea8dbf097a 0x5823b5c76b1bce 0x1a9461f478d8cb2 0x20ae449888c903b))) (q (q (w 0x20aa3b5c76b0f89 0x3692415c3fb07ee 0x24843e148478baa 0x1f12438c7bd10d3) (w 0x64c0fa86270d56 0x94c1d581c7043a 0x10cc3c7810702d2 0x36fc27e830310e2)) (q (w 0xd6c1cb83950f66 0x1f1c3d680d30192 0xfe432b845f08ba 0x234c23f848309b6) (w 0x1dac0858d3f103e 0x166c434421d888a 0x1ef4036821d0742 0x15243038c06843b))))) (q (q (q (q (w 0x127c22e83510a8a 0x147428c83c907de 0x11142368755028e 0xc843dd87b11922) (w 0x178c38a43958f8a 0x2ac21cbcb130b6e 0x7941cb827d0bba 0x1ee213ec5450a92)) (q (w 0xd4c28a87b51af6 0x1f1419083cd078e 0x1e5c6e643ab86a2 0x7743c786150816) (w 0x15141a883ab1202 0x17742ed8a911562 0x1efc3d88605006e 0x1974318868d0186))) (q (q (w 0x1f1419083030d16 0x102c2a7878e879b 0xe0c6a2454f8f86 0x270c219839b0f6e) (w 0x1d5411a8733080e 0x12a40a0814d0296 0x153c28a851d093e 0x153e3e187c50642)) (q (w 0x2d1c64e82530f5d 0x285c3c788c503ba 0x1ee46c686f10f7a 0x18c406187b10a9e) (w 0x1a342e9868b0cba 0x1f0c3e283210606 0x1ee22dbc351079a 0x18c43468d7b072a)))) (q (q (q (w 0xc84181868b0cba 0x166c3c745e38f8a 0x16c421786250e2b 0x153c2a387b91b1a) (w 0xd442f187b50b6e 0x1a342e9868b0c62 0x1f0c29e87c50606 0x7941cb454f879a)) (q (w 0x1ec42a785450a92 0x18c434680c30f7e 0xf34181868b0cba 0x1ee426085228187) (w 0x16c41e583d10a2a 0x16a41d587b50a8a 0x22141e687c30186 0x1a2c318865b0f8a))) (q (q (w 0x2c845e040c38606 0x1a744c587c683cb 0xeae2a58c3e872f 0xcb63558a690659) (w 0x1a742f48d230755 0xc84075857d0cc6 0x1ccc0a5898a8757 0xe843dc840b0866)) (q (w 0x3ac2be8deb00da 0x1f1c19083810f1e 0x36fa1d5c7790756 0x2ee43b583cb9826) (w 0xcb6196881b0c5e 0x16ec2be86ab0482 0xf3619080eb0756 0x18bc3b5841d0795)))))))) (q (q (q (q (q (q (q (w 0xeac2dd857d1036 0xe5a1e5c32101d6 0x102c219873302aa 0xe743dc83cd0f5e) (w 0xf2c19083ab01d6 0xf462768d86872f 0xf343d7839d0f72 0x174c1e5869d0f8e)) (q (w 0xeac2dd83970c52 0xe5e2be832101d6 0x4921e5c1550639 0x152619087b91b1a) (w 0xbc42a7c23f0f8d 0xf2e0aa87ad0796 0x2f54262875d1bd5 0x11b416f87b90a92))) (q (q (w 0xeac3c789050cce 0xb7e1cb832101d6 0xb7a236c9770a9d 0x1e3c12a87330796) (w 0xf343d783970452 0xc842be80eb0756 0x2f542428de681d7 0xf2c3dc42df8642)) (q (w 0x1ccc33387af05be 0x95448282530f6e 0x16542dd83211be2 0x1aac12042df8452) (w 0x42c64d885e8483 0xb7c3c743978642 0x1ee42ca846c85bf 0x1ee21d5c2df073a)))) (q (q (q (w 0xf2e16f839d029a 0x2c3c68c83ef07a1 0x1ec459b83c90a3a 0x2b541d586050f7e) (w 0xf2c2ca823f0f8e 0x1ed416f839d0f72 0x6c1a04397872e 0xeae2e985ce8683)) (q (w 0x8fc3e384ed072d 0xb7c1ce87b90796 0x1aac196423f8b2a 0x165416f823f0f5e) (w 0x12a424c423f8b76 0x8d435687b905bf 0x1ebc332867f0cf2 0x1f1a196c76b0816))) (q (q (w 0x26641cbcaa71522 0x129c25084a90eaa 0x1ccc3dc814b0a3e 0xfec20f841b0546) (w 0x3ac3d88dbf07d2 0x102c11f87c30a7a 0xc843b5810b0f6a 0x19fc6a98234873b)) (q (w 0x10a432387b90e66 0xcb41ce88b3084a 0x42c3da840b0f5e 0xe5a196c3210ed6) (w 0x128425487551c2e 0x1ee40a5851f094e 0x107c20d82a30e66 0x1ec46df83e907f6))))) (q (q (q (q (w 0x8fc3e1853d01d6 0x1dac08587b50816 0xa8c54843978642 0x13b4578839d8ba6) (w 0x1d5411a8e170f8e 0x1f0c19087af01d6 0x42c3da82df047e 0x4a43dc42df8642)) (q (w 0xcb41eb839705be 0x1ebc190840b0ed6 0x49470384b68253 0x386216fc3210d5a) (w 0x23ea196c6570ee6 0x22d411a86490fca 0xe5e57f86810cf2 0xe841cb8415080d))) (q (q (w 0xb7c3dc87c30252 0x1ebc08580eb0f6a 0x1f1c190823f073a 0xe5e3d78321065a) (w 0xf2e11f8a750f85 0xf2e1e58d630e65 0x1d741cb86a10f8e 0xb7c3dc81291b7e)) (q (w 0x1c4a1cbc7af0642 0x17542b58077032a 0x60c3e382d50586 0xa433f87bd1c4a) (w 0x14d429c855d0d42 0xd7470383e70c8e 0x8fc3e185c71166 0x13b4619402981d6)))) (q (q (q (w 0x1a84161c7c700ef 0x1f1c21d8ba8879b 0x51c4e484db09da 0x8fc11a84a9079a) (w 0x1ebc190810b0f6a 0xe7456f87ac879b 0x8fc1e688b90f8e 0xe5c19083bb0f5e)) (q (w 0x1ebc16f87b90052 0x195c70a40298252 0x1d5416182df8d42 0xc8433284bd0922) (w 0xb0e014849f0f5e 0x14d429c88090f79 0x1ec422884d31166 0x144407584670f7e))) (q (q (w 0x10342088321073a 0xe621cbc23f0f86 0xf3664583610eba 0x147c0a882eb0e65) (w 0x484269839706ba 0xf343da8511093e 0x1d741e542eb8642 0xc84175875509a2)) (q (w 0x114c1a0845485d7 0x134464b87548683 0x198c16f84db0a96 0xf343da82eb0f8e) (w 0x4a43d783210586 0x38c3dc40298052 0x1ebc19080290253 0xb0e2cc878e8053)))))) (q (q (q (q (q (w 0x1a8419640298052 0x18dc289834085d7 0xd065808645154e 0x2ac09c82570581) (w 0x112c4e786530092 0x15dc2fa88b31b7e 0xe0415185390b16 0xc8432b823f0f86)) (q (w 0x351423f40ab8cc6 0x65411080e5119a 0xa5c67181db051a 0x1ac48087550526) (w 0x1e3c58084a10952 0x8c430587b50a3e 0x19c418c831d0216 0x1a6c4bd87ad05ca))) (q (q (w 0x1ec42e385c90a96 0x17642eb86570f7e 0xfac3dc870f0e66 0x1ef41ce87c70cc6) (w 0x3ac19085d30546 0x4e611f87c30052 0x127c34d8b4b0cfd 0x198c28e851f09b6)) (q (w 0x1a6c24f89cc8527 0xc7415582e5077a 0x4e4149860b063e 0x1ee43318657061e) (w 0x174c1ce87c707d6 0x8fc3e180290642 0x1f1c1f587b9029a 0xa419085d3073a)))) (q (q (q (w 0x2ba442f4139847e 0xa4e19084450216 0x272428f840d0681 0x122425e875502a6) (w 0xc8423387bf0f62 0xa4c3da81390a7a 0x1ef411f87c30052 0xe5e24f80eb0156)) (q (w 0x147c2068ac90681 0x268c3aa81531392 0x1ec424f83971b7e 0x4e429e84670f7e) (w 0x198c38787330f6a 0x8fc3e180290526 0x2ba407580ab0f7a 0x243434d43418642))) (q (q (w 0x54c4e481f709b6 0x10a433f875507ce 0xc3c2e3835d1346 0x1ed433183210cae) (w 0x1eb20fbc0290526 0xdc42b48639051a 0x1a6c23e80e505ca 0xd040fb854b0b4a)) (q (w 0x1ccc19086570272 0x1f0c01486630e1e 0x3ac05587bd047e 0x107c1618d6283ef) (w 0x1c3c3998dbf0eba 0x8fc3e180290cc6 0xc840fb844b01d6 0xd74467878e873b))))) (q (q (q (q (w 0x7dc326839d0b8e 0x864203809883ef 0x1ccc1d883e30bfe 0x1dac11f80ab196a) (w 0xe6c02f8718873b 0xd441ce854b0eba 0xd0421c844d08a6 0xc8424f876b072e)) (q (w 0x198c38787330f6a 0x8fc3e180290526 0x101a02fc1f701d6 0x1f0c01486630e1e) (w 0xe8a1a0c0eb047e 0x1dda161c3410586 0x114c1a882c30816 0xd0601482930f6a))) (q (q (w 0x11f41cbc3710ad1 0x194a1cec4390c6e 0x112c24e853504de 0x198c1b8875d0ad2) (w 0x2ac3de854b00be 0xc8407581390cae 0xb742a883bc8797 0x107c2fd82c31ac6)) (q (w 0x1d541e58bc71b7e 0x152c1ce83410952 0xc8432b8139061e 0x1c3c39985110f6a) (w 0x1f0c01482930cc6 0x3ac05587bd047e 0x19fa149c05f03ee 0x171c4d185ff1a6e)))) (q (q (q (w 0x7dc02f82930762 0x198c187870f0e66 0x2ac11f87c30052 0x2a546c8405f81d6) (w 0xb945d383a70282 0x1ee41f583b70d3e 0x1f0c014832100be 0x15da02fc0ab047e)) (q (w 0xe0429c858b043e 0x2ae2fe86010cb2 0x211a0fbc0570735 0xdc41c087bd05ee) (w 0x3942aa87ac8527 0x136c14982c388fe 0x4e402f87c71b0e 0xc8411f87c30052))) (q (q (w 0xb0c190402981d6 0x1eec190879709b6 0x347a02fcd870052 0x164c3c741398072) (w 0x35d411fc1950aea 0x17c54883810ba6 0x18143d682f10642 0x2a441c0847e8527)) (q (w 0x136c302832100be 0x8fc14842938526 0x1eb4178829301ca 0x17c54883810ba6) (w 0xffa02fc3210c0a 0x1ee43aa87330d3e 0xc840a681450292 0xa4e5a8839e847f))))))) (q (q (q (q (q (q (w 0x8a43c785930382 0xa440ca823f063a 0x3dc3d6806305de 0xc841c08a810f6e) (w 0xb0e072805f0f8e 0x66413282671a29 0x8c41168291051a 0x5c177823f063a)) (q (w 0x1efc3d887b70f5a 0x39402f87c70642 0x169200bc2c30f7a 0x99619084451916) (w 0x146420684a10919 0x1efc3d884db0a3a 0x22dc3de42679602 0xe6c1ee8c1a8587))) (q (q (w 0xdc445b434188ea 0x3ac46984830f7a 0xc8432b80290f76 0xf2e02f87c7002e) (w 0x2f9a1e6c76b11d5 0xf341a043ff80c6 0x198c01483210d1e 0xdc41c082c2879b)) (q (w 0x36fc1ff83cd08fe 0x1b941e5844d0896 0xa43dd80eb0ba6 0x1f1c00b83210c0a) (w 0x264447a42c380be 0x274a1e5c4150466 0x1ccc6a287550952 0xffc3de88b70796)))) (q (q (q (w 0xb941b883810706 0x120434d847f089a 0x195c01487bb01d6 0x9943da83210cc6) (w 0xb0c02f87c7002e 0xbcc11882668587 0xef41558319063e 0x18141cd83dd07b6)) (q (w 0x9943da8511061e 0x17c3e3854b002e 0x11341ff82c308ea 0x8cc18942678642) (w 0x10a41eb8733077a 0xc3c30282670ed6 0xc84161854b0a22 0x3512133c05f0f8e))) (q (q (w 0x10543aa8733080e 0x120c1c1851d1392 0x195c16184db04ce 0x1f1c00b82650f6a) (w 0x36e2132c32100be 0xedc34f84851bce 0xc8413287b907d6 0x5c02f87c70cc6)) (q (w 0x5e02f87c7047e 0xc8422683ff020d 0x229c4e1405f8282 0x36fc3aa82350806) (w 0x1ccc3db8bab028e 0x50402f84790296 0x1ed42258439002e 0xdba02fc321088a))))) (q (q (q (q (w 0x56420f839b1452 0xa46b681fa847f 0x1edc34c41fb8c92 0x10540fd80cf06de) (w 0x36fc3ae823f0e66 0x111422586050052 0xc8422683ff00be 0x5c3d7815905aa)) (q (w 0x33c5de839a83f7 0x19fc53283dd07ae 0xb540ac81fb09a2 0x5c3d786050052) (w 0xc8422683ff0c92 0x8fe3db810683f7 0x99608080b10d6d 0x147c2058d3d0735))) (q (q (w 0x10e411f826508f2 0x12a422683ff00be 0x11143da81fb0eaa 0x58c0f4423f8642) (w 0x7ec3aa84a9047e 0x11143da80170f5e 0x1f1a02fc05f0642 0x17c09441e989da)) (q (w 0x17e00b87af0642 0x1ebc094c0e30641 0x3ac06141fb802e 0x1f1c27680290f76) (w 0x1ee402f8dbf15d2 0x8fe3d6832103f6 0x9963aa82350169 0x7ec3dc8017028e)))) (q (q (q (w 0x199413242678cca 0x19944fe87b484cb 0x7a65e381e88587 0x1e5c1e5cba90f8d) (w 0xc8426d81e90702 0x1ee430280290f76 0x27220f4c3bb03f6 0x5c0f4826504ce)) (q (w 0xa4302823f0586 0x14620f4c1fb0f72 0x1a0424f84d11006 0xc1c26d82d30b96) (w 0x174c32b89d51752 0x1ef43cb88b70f8e 0x1eec07583710702 0x5c3d786050052))) (q (q (w 0x7ec3dc83210762 0x136c27683ca847f 0x1b42ce42658642 0x1a041eb83990736) (w 0x1d5411a84d119c2 0x5c3028265192e 0x1ed4014823f0762 0x1ee419081e91916)) (q (w 0x574399426583f6 0x183c30884150452 0x172c1838be10ba6 0x1d5426886810b62) (w 0x136c2868c9702fe 0x3ac132865908fa 0xec402f80170f5e 0xc8464587b5076a)))))) (q (q (q (q (q (w 0x7a411f81fb0f72 0x3ac06187ac80bf 0x57627680290f76 0x1ebc02f86a10f8e) (w 0x5e0fd87b9002e 0x2c6202fc3b10e71 0x379c29441e98cae 0x1f0c3dc8d8d085e)) (q (w 0x29c49e41fb802e 0x1114645845d0eba 0x245419083830f6a 0x272428c87b5093e) (w 0x27241ca87b4847f 0x1eec3de85370eaa 0x43c09e42658912 0x66c64c800300fe))) (q (q (w 0x1b3c13281210ada 0x178437d86ff0d92 0xfd40618afd0792 0x52c2868489116e) (w 0x3ac3df87b10a22 0x1ef429b837b06e2 0x1ccc01487bb0702 0xe341832109b6)) (q (w 0x1fe34088050f5d 0x1d740a085c10252 0x15242178de70a66 0x1f0c00187b91b1a) (w 0xe190837b002e 0x3ac2cd853f1a45 0x1ef41b880290f76 0x5c3e183210702)))) (q (q (q (w 0x1f0c3e3869d0f1e 0xc3e3854b002e 0x346460640038642 0xf2428e8ac1142e) (w 0x1f1c27682f715fa 0x15b42e9820b03d2 0x1efc3d888b707ea 0xdc400b87c301d6)) (q (w 0x1eec1c087bd0a6e 0xc0fd814b0052 0x30e399832106f6 0x31943ae86650169) (w 0x1aac1908121046a 0x5c3e180c30f5e 0x1f1c276823e816b 0x3ac45b85d303d2))) (q (q (w 0x5c3e180290f76 0x52c1c087bd06e2 0xc841bd800303f6 0xe05a87550e66) (w 0x2d63c7859b0181 0x1ac31482d10381 0x6543c7859b04aa 0x3ac45b856d0ba6)) (q (w 0xe043de853706e2 0x10cc01487bb0642 0xe00b87c30006 0x170409484c500fd) (w 0x1f0c6c687db0282 0x1ae19087b9002e 0xe3c26087151745 0xc014806b1b7e))))) (q (q (q (q (w 0x1f0c6c6842f0a92 0x1ae19087b9002e 0x195c49c850303f5 0xc843dc806b0f8e) (w 0xe6a035c0170f86 0x36fc22683db07fe 0x195c0018bc708fa 0x88c657876b0642)) (q (w 0x198c19081e9163a 0x1f1c00b87c30d3a 0x5c05a87c280ff 0x127c4088754816b) (w 0x348c10c85191392 0x1704213869d0c5e 0x322c3da80170f86 0x53438a806b0642))) (q (q (w 0x109c2e080b50f5e 0x1f1c03f84db0a96 0x1ac00b87c30642 0x1fc0ae806a80ff) (w 0x1edc38a8ba080ff 0x1fc20e800308fe 0x2d619080170f86 0x1e3c2cd821d1745)) (q (w 0x1f0c20e83b10006 0x1eb418184db002e 0x2d428487c70052 0x2e1205ac32100fe) (w 0x2d432c858f04b6 0x1f0c03f841d0642 0x302459740b5802e 0x17bc28481e88183)))) (q (q (q (w 0xd4456880c08187 0x14dc33083ff0736 0x111413187b50f7a 0x190c21c864d089a) (w 0x1fc1f4841d016a 0x5c3e1800300d6 0x1ec407580290f76 0x16240d240038642)) (q (w 0xa61778cb2802f 0x1f12035c66318d1 0x195c5bb40038006 0x1fc0d98b6680ff) (w 0x2c3205ac6ab0cae 0x1aac05d40c1871a 0x3ae06b8a6c8177 0x1272087c6590901))) (q (q (w 0xc72053c45d014e 0x19a4642412983be 0x57634e8bb0827b 0x1a54657822312f5) (w 0x69634e819b8cc6 0xa620fdc2210115 0x2e6a10cc5390b1a 0x87603683810b26)) (q (w 0x88654083810525 0x8d614d81eb0e09 0x19b20f9c1f307cd 0xb04395423f889e) (w 0x99e22589a084cb 0x634006836b0ab5 0x36e06d80308527 0x1fda14cc01f0f35))))))))) (q (q (q (q (q (q (q (q (w 0x5243a042c39002 0x12cc25f8d6e85a3 0x9942c7839e8643 0xe8a1b5c34b0692) (w 0xf2e1ad8395884e 0x180a14ec5cb0539 0x130427843cd8982 0x2a627f80a887cf)) (q (w 0x2542201c1571385 0x16640da44078d5e 0x10ee0b385cc836b 0x20aa227c44d0e75) (w 0x1654365446d8a12 0xc6e354831a8913 0x8aa047c1b5011d 0x19439141b58396))) (q (q (w 0x72e324834080cb 0xda0dac1b51a31 0x54c22040379636 0xd0612b836a8457) (w 0x1106431858110b1 0xd02246c42f0bc9 0x366c1cf434198be 0x1c2be82650096)) (q (w 0x19454f44998162 0x41c05281090932 0x1c2be801500da 0x19600a87a902ce) (w 0x218a24cc0150f51 0x126225bc8730b06 0xe1425b44f193ea 0x235c1328351073e)))) (q (q (q (w 0x13c405880c5019e 0x1b400a80070afa 0x12dc00344f18932 0x2f3c160450d802a) (w 0x21cc0c385791c5e 0x1c2be80150f8a 0x143429c849900da 0x2f453d87de8a1b)) (q (w 0x144e3fb876f1002 0x13c400a80650a1a 0x13c600a8007153e 0x1f140c385790681) (w 0x56c54f84b70a26 0x194003806d09e2 0x16f2032c499002a 0x19a4627434186ba))) (q (q (w 0x33ec3ef44f18d46 0xb940a4831c8a1b 0x235c0728cf88a27 0x26ec1b88351187a) (w 0x543d480651bd6 0x15264a789aa8a6b 0x15ca2a5ca610bc9 0x1954323866b0426)) (q (w 0x283c1ae83ce8a9f 0x18142af86f1002e 0x15460e78a52879f 0x1fa22adc0151049) (w 0x15622b5c7e70a6a 0x1f322b6c58b06ca 0xa322bbc0f501ee 0x234214ac297052a))))) (q (q (q (q (w 0xa5e32c85390b16 0x2fca2d2c0d5050d 0x1aa460a45b78a06 0x172e2168dca8b7b) (w 0x173600a801f104d 0x173441b8c91104d 0x132427e81148bc7 0x4560af8015106e)) (q (w 0x18522e5c4230b95 0x2ac43848231082e 0x177468386db1202 0x2cdc345868d0cba) (w 0x234288885d1016 0x9cc43282f710c2 0x1ab43f789a310a2 0x136c2808dcb078a))) (q (q (w 0x4542e5852b0a66 0x57c26484350b6e 0x4562f18015106e 0x292220bc5cd106d) (w 0x52453e45b782b6 0x16dc15582d50fde 0x4543a2850310ca 0x56c29645b7882e)) (q (w 0x372a2dbc4c90b6e 0x132409285b7071e 0x1be443245b7882e 0x1aa443082330d3e) (w 0x1d142db86ad0fde 0x3640844115822a 0x52c4f045b780d2 0xcec3d445cb882a)))) (q (q (q (w 0xa3452782768677 0x59429245cd84be 0x111c2598c108a4b 0xb8413482828bc7) (w 0x61414381bd03d6 0xbbc505830f01aa 0x3943d487f70fbe 0x354084815b02ce)) (q (w 0x14d45f6884c83d7 0xb2c41742e18fbe 0x1e0c3fb87df05c2 0xb2e3b782e1105e) (w 0x248c47645fb8f52 0x3d439345fd930a 0x12cc45d460181ee 0xb2c3754603888e))) (q (q (w 0x119441f8369004a 0x12fc24a8367160a 0x942fd436781b2 0x2134582883f01b2) (w 0xda653e87f6804b 0x21dc32b81231119 0x149c2a8829f06d2 0x14943a6814302ce)) (q (w 0xb2c41f85010ede 0xe2461289f50556 0x20fc52284450a02 0x9426187a90596) (w 0x213430183671b92 0x1e14392402581b2 0x48e06c810518aa 0x50e52283630c01)))))) (q (q (q (q (q (w 0x48c0a18da9107d 0x14443d481b70fee 0x2632012c7df004a 0x48e06c80eb0046) (w 0x344440860118a9 0x9441782e1107e 0x1d3412388588287 0x21cc20987cb0b36)) (q (w 0x147c275822b036a 0x1dbc25482af09b2 0x2b2418e82ab0286 0x21ac0a682ef0052) (w 0x1b4012882f1032 0x1d346a087f6836b 0x237c0b2816710ee 0x166c43989c9109a))) (q (q (w 0x504036818716b6 0xe0c23f84db100e 0x20fc30080c70e4e 0x354012882f05c2) (w 0x6e449f8482848f 0x18043938383048e 0xb8441f80d5018e 0x50c3b78025105e)) (q (w 0xa1c0c286008287 0xb8441f814318aa 0x49a0a1c025105e 0x37d45d081c70c3e) (w 0x58c3a641b98b36 0x6d428f87f7082a 0x37d214fc14110e6 0x6e62cd81b90702)))) (q (q (q (w 0x6d42548b290fed 0x213452181b9053e 0x18040f587df030a 0x20fc62a810901ee) (w 0x1b4012882f05c2 0x12a414f41b58286 0x1f7c40380d10ede 0x20bc170883f0c02)) (q (w 0x1fda0dcc0d5004a 0x6e4426816710f6 0x1f7c40380d10ede 0x50c15580d50c02) (w 0x9441782e1107e 0x102c28a4143896e 0x166c42683a10952 0x1b462f8143150e))) (q (q (w 0x11fc26d80d10ede 0x180406387270706 0x20bc170883f01aa 0x3443b78247004a) (w 0x6e604981688287 0x684056832b1672 0x35640e382870702 0x7ac2be81851bea)) (q (w 0x4240da80f70c02 0x20fc036814318aa 0x96012882f05c2 0x2262056c0f7067d) (w 0x113452c41438606 0x943d441b581ea 0x91e1bf83a083d7 0x2cba14fcd950bf1))))) (q (q (q (q (w 0x34c08442cb8b02 0x10540a5851e86cf 0x104e3518c3686d3 0x90a24ac3851731) (w 0x1a46a24243849e 0x1a6a127c47f0706 0x1472261c5ff0cd6 0x14fc2a44525829a)) (q (w 0x14dc15e452786e2 0xbb617686b8857b 0x6aa29fc2ef1c05 0x15260df81c7007e) (w 0x92612485970306 0x154617781491529 0x325a09ec3bb0279 0xfbc62d45f993b6))) (q (q (w 0x29ec44286870572 0x1164319843d078e 0x12a428a80bd134a 0x20cc64b876087df) (w 0x17fe135888a8bf7 0x108c0418051012d 0x8545b9807b04b2 0xcdc50384c5096a)) (q (w 0x1ab44b386d30efe 0x34430281eb059e 0x59c06380d50e5a 0x90450a8b8880a3) (w 0xb3c4b3877f00f7 0x20f40f5809782ce 0xb3c03d405180a2 0x2724410407b84a6)))) (q (q (q (w 0x5044ed879b036e 0xcd419e876116d2 0x25c03d883312c6 0x7ac04bc2cf0d56) (w 0x14740ef8d668483 0x2c3c5608afd0792 0x53418e8a7d07a2 0x37843cd41df85ee)) (q (w 0x319c1e94259907e 0xf46512833d8152 0x257c1eb80a916e5 0x108e26086c50a66) (w 0x108434b82350c55 0x13145b985050bde 0x2f542dd8a35096a 0xfc42b445ef8cc6))) (q (q (w 0x10bc2c7854a8ad3 0x12d42628b728a97 0x187e16780028c03 0x18a627f850516e5) (w 0x62a012c01f0049 0x1620c5c5390b12 0x198c19686570ee6 0x1626254882e865b)) (q (w 0x156a322c6a91285 0x16bc504455b803e 0x30607b80c08b5f 0x20ba330c01505c1) (w 0x20f2335c83f05c2 0x141c09e466d8cc2 0x19c61d2866a827b 0x17840cb82050421))))))) (q (q (q (q (q (q (w 0x842102c3010412 0x8242f0819715e6 0x5441641978602 0x81c7054209803e) (w 0xa3414a89a50423 0x11f40728439051e 0x8422f0c25f08fe 0x846147828d052a)) (q (w 0x1e9a34acb410f4d 0x75c476469998aa 0x7de0fb826483af 0x1e9a35bca810702) (w 0xb54268813718a6 0x2c405e876d02b2 0x13b465c43b5876a 0x1e9a35cc1971c16))) (q (q (w 0x1ae443a86c99bc2 0x5640908867061e 0x99407787a68d97 0x3be4308a8111a6) (w 0x8440728d650d96 0x219c187812102b2 0x1782365c209107a 0x219c32c83810752)) (q (w 0x81c70045e18952 0x1b3e12f889f051e 0x195c26d83ef10e9 0x2054433848308fe) (w 0x2402375c9a50872 0x2292378c1971b26 0x39437888750752 0x742f088610d9e)))) (q (q (q (w 0x18cc21c843f087a 0x12a415889a508b2 0x29ec0f186cb0eda 0xc3c1e283b511da) (w 0x20f412f881510ce 0x2cec09e43a98412 0x15f42ac43b58cae 0x1442b81e50c82)) (q (w 0x1e2426d83530d7e 0x21d40cb83ef0de2 0x394375875d076a 0xd4400e88610d9e) (w 0x5cc0f182b10bc2 0x18cc31b843f087a 0x26944768a7b08b2 0x205443380bd0952))) (q (q (w 0x78e104883d04be 0x3bc433825f0d71 0x219c10880e51aca 0x3be3b6883d04be) (w 0x29ea1dac0e508d1 0x1a5405888ed01de 0x3be0f18209076a 0x3bc43a81590d91)) (q (w 0xea40f1876d02b2 0x5bc13240ef861e 0x5be07b80f506ae 0x183453d41e38d32) (w 0xd8422d88570596 0xea6058886106a2 0x28141cd83f91721 0xe0c23f818f0752))))) (q (q (q (q (w 0x2d540f1835700ae 0x3bc4168c8b02de 0x12077c209107a 0x21ca0b7c6570a0e) (w 0x38c43940ef81de 0x21ca0f1c84b031f 0xd5e41e82098412 0x832077c0ef03c6)) (q (w 0x83606c81e3897e 0x2f4467780ad04c9 0x1e145f882648753 0x19441688ff0f06) (w 0x59c5e883a9107a 0xdfc1cc40658006 0x1960778064876b 0x21ca1e2c3ed0a3d))) (q (q (w 0xea41ab43f9859e 0x315221fc0ef0006 0x27222f0c0c701ea 0xe0c07b847f09b6) (w 0x6141fc82868c1b 0x1784306826501aa 0x5643c1876d105a 0x3bc00181411096)) (q (w 0x19621f835700ca 0x2c444618ab7050d 0x1943d340ef859e 0xb3e036888e80cb) (w 0x2722032c0650fb9 0x2fdc003435789da 0x93612685c487f3 0x10fe42085351061)))) (q (q (q (w 0x18363b085350ebd 0x19065b98535175d 0x1a5641b8535104d 0x20fc33580250f51) (w 0x7ae0f58002804b 0x20ca010c0210771 0x156c41a44f989f2 0x8fe11f80128ab7)) (q (w 0xb8234cc0151065 0x1ae63e787d109ba 0x1d82216c42d0a65 0xd0a364c75f002a) (w 0x252c1d043438556 0x1502365c39f0aea 0x1b8c13a827901da 0x296a2a0c25f0002))) (q (q (w 0x1b8c4cf80e5032a 0x1bc607a84808dd7 0x208a37dc0f704c9 0x34ec3b246998d32) (w 0x12c41e94705904a 0x130400680110026 0x1bec5d643d3898a 0x12c407a8bac8963)) (q (w 0x1c2622886708963 0x295a386c4470e19 0xa040014713946e 0x1c5638e8ba08503) (w 0x1b2e01e80490d95 0x188e00980110c45 0x1b92216c15f0859 0x1fa2372c3870dda)))))) (q (q (q (q (q (w 0xb8238cc7e7002a 0xb8641188330d32 0x1a662fa850912f5 0x368a040c0110101) (w 0x132c311471d855a 0x7f405147238972 0x28e2af81951b46 0x188a0fec26d047d)) (q (w 0x10b4296895f09fe 0x9b6575897e847f 0x91e3118ca7048d 0x30e2176c2e705d9) (w 0x13f46b7442d899e 0xe9c299852d084a 0x12e4053845e874f 0xaec33e40a78cca))) (q (q (w 0xb361668002884b 0x1a02392c36d08b9 0x1c9e24f84a917f2 0x25ea18ac4b90629) (w 0x195c284888d0802 0x141c1b68c768803 0x66c19c845d0366 0x100415d84251146)) (q (w 0x7c3cd8657088a 0xce63d486a10cc6 0xe0409e436d8f56 0x375c26980b5178e) (w 0x144459888c307c2 0x227a05ac6a10cae 0x2694172843915ea 0x195c4e484db15f6)))) (q (q (q (w 0x7944be4425828e 0x2d421280028e57 0x1e6424c879b0f52 0x2d609087ab06da) (w 0x1cc40ab824b13bd 0x25ec1b4840907f6 0x386428487a7060e 0x134425e8d6f0186)) (q (w 0xe9432b86a1093e 0x2592090ce17180a 0x89404a424b81a6 0x1d4c09087a8844b) (w 0x35ba05ac7ab016a 0x2d43c841218a12 0x14141908888816b 0xdb605a879d0f56))) (q (q (w 0xdb429784c10f51 0x1eac05a879d0d4e 0x14d421d879a86db 0x2d43ce836d0f32) (w 0x12d43d4436d8f56 0x1a9c1ea846d1ade 0x1e7429a879b06da 0x1e6c1d387ab016a)) (q (w 0x2d43ce86a70a6a 0xce43cc436d8f56 0x1e740b387ab06da 0x33ec3cd40b5816a) (w 0x1ea219cc791016a 0x1abc21785330ef6 0x59c513436d82ce 0xce619c86af06da))))) (q (q (q (q (w 0x1e6c1b6c6610675 0x114c0a58cc2874f 0x1e7a212c5190a2a 0x5e636085b102f2) (w 0x19f448a8acf0005 0x27943cd890f0f22 0x1a2c3d4833b0cb6 0x1e6405a8605061e)) (q (w 0x126418187908933 0xce43ce84ed093e 0x34c4f94499816a 0x51c0a587530e62) (w 0x1e6424c85190282 0x2d419c879d09da 0x2d5454083f28297 0x158c24d87a087e7))) (q (q (w 0x12660ca85d30afa 0x285a24dc58f0935 0x30843938bd902f2 0x177c212849f094e) (w 0x39c24c849b0f42 0x18c444b8195006a 0x22146ba85d30cb6 0xc0c56f868b1582)) (q (w 0x1c243d489e50f22 0x1e54276814b15fa 0x1e74302830f0f46 0x35ba0a5c0b50672) (w 0x1304356838f024a 0x114419d879b1916 0x2a0c48a41798f52 0xe3e228833b0f36)))) (q (q (q (w 0x24842ee819d11ed 0xc0c56f8d75006e 0x2bf41c780330f22 0x1e743d1879509da) (w 0x42c3cf891502f2 0x1e9c228833b0f36 0x2e7a085c0b50296 0xfcc02b83890b3a)) (q (w 0xcec3cd814b06f6 0x24843d0438f88a2 0xd8c276830307e6 0x1e9c541879108c2) (w 0x1e6c22280b50296 0x5e43ce84510676 0xfce1bd8ca282f3 0x5e4004838f06c2))) (q (q (w 0x1e6c3d4810b0576 0x1bb2085c4510676 0x2d541c086590a72 0x42c2be8bdf17ee) (w 0x52c228833b0f36 0x1e420bcc7990217 0x181c28a84a118b6 0x1e5434586870bb6)) (q (w 0x16d42d980b50f46 0x1974342827c8577 0x9d42a187750cbe 0x18d42d987a30f2a) (w 0x18cc4d2875305aa 0x14740a087a90576 0x184a13ec0b50b0a 0x9f40e685dd161e)))))))) (q (q (q (q (q (q (w 0x197c2da830f0f46 0x161415d8633134a 0xc1455841cd816a 0x197c0e6840d0c0e) (w 0x2d43ca82bb0cba 0x734071879c839b 0x5e43d48451074a 0x73627681de82f3)) (q (w 0x12320efc0070675 0x2844388427d8b1e 0xaee2228c6f1a5a 0xaec22e803d1a55) (w 0x195c6b78c0106b6 0xaee5e3844515d2 0x289c6b784c51bf5 0xcee2158644860b))) (q (q (w 0xe3e28180c31ade 0x10962f88c430d25 0xa246c14d0f25 0x9ac00140d181a2) (w 0x1774585861284d7 0x21ac00f88288933 0x10ec353846c8a2b 0x16d607b8b548a87)) (q (w 0xa0c0c1810005 0xa0c001427f84fe 0xafe15f80028507 0xa06cc0d90005) (w 0xa1c0014285850a 0x31e0638002850f 0xa06ac0d50005 0x61400140e181c2)))) (q (q (q (w 0x9a61348002830b 0xa163c2c70005 0x6340014187830e 0x64e1388192831b) (w 0x9ba16dc2db0005 0x28ec001426f84e2 0x18d652280028c27 0xa322ca070005)) (q (w 0x28fc001465f9306 0x1a1e52180028d0b 0xa171c27105c5 0x2ae400146af9472) (w 0x1c9e53b80028d83 0xa396c8c30005 0x2f440014733929a 0x1cee4f180028e73))) (q (q (w 0xa3aacc250005 0x332c001476b9906 0x1dde5db80028eeb 0xa3bccb950005) (w 0x2c14001477b9162 0x15e62bc80028eff 0xa3c1c8e90005 0x6dc00147859792)) (q (w 0x1e3e5f18002836f 0x33a20c8c1910005 0x1e04001479784e2 0x1eb61388d368f03) (w 0xa3d7c9670005 0x223c00147b19b76 0x1ed65e980028f67 0xa3dbc91b0005))))) (q (q (q (q (w 0x27bc00147b99bb2 0x1af635e80028f77 0xa06fc0df0005 0x9c46de47bd9076) (w 0x32e06580028f7f 0xa3e1ce2f0005 0x122400147c59afe 0x1f1e138890c8913)) (q (w 0x1c0a3edc27112ad 0x128c001470384e2 0x1b5e36b80028947 0xa3f2c9070005) (w 0xa4c00140db81b6 0x7ce13881f28527 0xa138c6030005 0x169400145b78b6e))) (q (q (w 0x48e09180028b4b 0xa1d4c3a90005 0x25c001405180a2 0x15362a68002812f) (w 0xa120c2410005 0x1ec0014025804a 0x17fe2ff800280f7 0xa2f0c5e10005)) (q (w 0x83400142cf859e 0x62e0c58002841b 0x336a001c0ef0005 0x3112077c355128e) (w 0x1e5c5f8435584be 0xce620383388c07 0x115405880bd0d5d 0x183424f8821110a)))) (q (q (q (w 0x106c29884db0992 0x10fc26e86010606 0x1abe26286ad067a 0x37fa2b6c5390ad9) (w 0x22142c280370b52 0x17742ed868b0c62 0x187c36945a98d1a 0x1abc48f45db8d5a)) (q (w 0xb541aa860c8da7 0x1abc2ed86d30556 0x19ac0b384dd1042 0x14dc2ea85ce8bb7) (w 0xbe417f86dc8d5f 0x2aec13d46d38d7e 0x1334311427b817e 0x136c49047978976))) (q (q (w 0x194414048038a5a 0x19d620d8674900b 0x1c9208dc4930235 0x125c35b4493888a) (w 0x28cc34d46b78702 0x30bc2fa859307b2 0x11f4326864908fe 0x2ba21ecc3810cb2)) (q (w 0x111446a45f5888a 0x201e27d8ab08e4b 0x16cc36d86f30d5d 0x13ec27982cb0b42) (w 0x121452580108d5f 0x11741a480f70706 0x1c942228d3f0192 0x1212392c44508be)))))) (q (q (q (q (q (w 0x12fc259801301ea 0x1abc490480b8e4a 0x1abe42c88730606 0x861cd8b8d0041) (w 0x204622283611852 0x1fd2010c45b0041 0x1abc43b445b80ca 0x17d423382730fbe)) (q (w 0x11841a888110002 0x1bbc0108863088a 0x188c33a875d0a02 0x12fc25984c1088a) (w 0xee2230c80b0e4a 0xdec2228021115e 0x202c39285010712 0xc82010c461085e))) (q (q (w 0xd2c1a483990b36 0x10bc0108011001a 0x12cc25f880b08c2 0x13143ae40218e4a) (w 0x33ec4104321896a 0x1e620380788773 0x101e65683cd11c1 0x357c2988bcd0265)) (q (w 0x329c02b8107048e 0x19143bb84b5042a 0x1ebc3da891f066e 0xc3c4988a250c3e) (w 0x20c453c86ad0a22 0x1e44988a25067a 0xc3c41385111042 0x187c14042158d5a)))) (q (q (q (w 0xcf66808824848f 0x1f3a230c5cb1059 0x3784357c83119f6 0x2084230873d02c6) (w 0x11843dd882288c3 0x11843dc86ae88c3 0x13b46bb44619042 0xb94187893117fa)) (q (w 0x1ee448488ef1062 0x1abe3cc86ab0c3e 0x1c9623384610f31 0x1e6410e81850b49) (w 0x169637285ec843b 0xb3c2c585390546 0x1a0c1c08659043a 0x87639288210c3e))) (q (q (w 0x13b410e8921104d 0x20841d489310606 0x876416830f0e4a 0xca634883290d35) (w 0x195c33485070d21 0x1b9605582a28d23 0x20f2392c1650f1d 0xf5418447778482)) (q (w 0xeca184c5030876 0x345a1d9c0cf018a 0x32cc4c282ed85da 0x8d4313443b817e) (w 0xb6c3c2478f93aa 0x1ebe6f0883e8f0b 0x83e105820f1335 0x1ebe3cd87af1081))))) (q (q (q (q (w 0xc7239dc73b0f35 0x974177828b194a 0x61c02a827f0fa2 0x3443b081450a9a) (w 0xa2e155879b0e76 0x1d822a6c0d10211 0x5040a280ff01a2 0xc6417787d08e77)) (q (w 0x15e402d828b0e76 0x1f44114896a8e77 0x1cec07c8049037a 0xa2c0c3857900b6) (w 0xb3c3cd40498f36 0x20fa024c0490fd2 0x1b4a02dc59114e2 0x266c4ec80f981ce))) (q (q (w 0x1c0c2a3819502ee 0x7942cd86270b62 0x20d42c0853713a2 0x94c35287ff1072) (w 0x16c41b824104be 0xa2e3f481590ec2 0x165c31385bb107d 0x1fa412986a50516)) (q (w 0x242415589848517 0x9242a4830702e6 0x90412986a50b2e 0x2ff2120c05b0fa2) (w 0x90441a8ccf032a 0x20dc14585d30be2 0x1f4412c879b00b6 0x30a202dc83d0fd2)))) (w 0x77c3cd424181a6 0x5f41b083a30afa 0x77e222813f07fe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,77078356133923174768345140),(2,1108007568822427798),(3,6980034645),(5,14362534021),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,16979255381),(11,1085494519158989007),(15,16980287575),(16,15101255893),(18,16913186868),(20,53330676514871),(27,314470925970268385673990357028),(34,13825794191),(36,125908443381812),(40,8301998709602427519028),(44,42540468498610616544949466179386720444),(45,1148535560240545856),(47,139653010940109),(50,16107708528),(53,9445881522748665856205),(56,9371648620262064889941),(59,69825498677277),(60,9335137992516516192343),(61,1139543209829343284),(62,125909182636167),(63,9408924967162288283820),(64,981900731069595794),(66,1080990367291875392),(67,1080989267780247616),(68,122607224619151),(71,9335097462319027495081),(75,9335137986467926294580),(80,3099179117818564100100),(81,345767763420896643920314199892274473918470),(82,10738622600),(83,76472749431399452818071686),(84,140204712927451),(85,9372026984762030350542),(86,14429716615),(87,1085495068646211720),(90,12953387134),(92,139649251549247),(93,1139543211641413806),(96,127008023134343),(97,1148557009375387855),(99,10000425012),(101,139098758209588),(102,1148541614467727558),(104,10537312308),(106,10000310324),(108,14295408692),(109,59243416400315122732539956),(110,1031438677165801605),(111,139102516387892),(112,117107988668468),(113,139103322169537),(116,1080990364875956252),(117,117112082342021),(119,454910295165534213),(121,14295416965),(124,262463237929061735117705232388),(133,14295769256),(135,1040453574143393942),(136,35737819324438),(138,1139537164662710374),(139,1139528366354661440),(141,121508518396059),(142,1035953271506542656),(143,103914653884478),(144,9408843900169972449448),(145,117107183362100),(146,1153060607929049303),(147,1071984270166999255),(148,292768064733552672),(153,66800826099900788803485832),(154,292768064196575261),(156,32039153918684608174850087),(158,77380661402831324217827543),(159,15369674899),(161,69825297047574),(165,16174817448),(174,1148557009375371469),(176,1108007568553976006),(181,15089819494550180372486),(182,125359158239381),(183,140202431144086),(184,53332488675408),(188,477895634218035709086056300597),(190,125908377272489),(191,1148557008704118973),(192,95119098552372),(194,92919806599220),(195,125905424130100),(197,1085494519158644788),(198,125905155432500),(199,1080987620057030768),(200,8412674662199995695156),(201,1026915284114505781),(203,572013781216280623),(205,9445881522749001416924),(206,2150187988282608288812496662601734),(210,9408979023553701331164),(211,74357498236005667501834374),(214,18777495598732707710884520402922766365),(215,139649050722388),(217,9408979023553701093565),(218,140202833797267),(219,1008923427472744500),(220,8265082702908995412124),(221,85771571437601),(228,30225580753349873957486598),(229,633901772900421572850433499272),(230,572015433302425665),(232,17047216301),(233,436895897461628957),(234,76775866352537745550262422),(235,119989023840512291746643974),(236,743140671451734045),(237,12483674284),(239,125908377297104),(240,270246217769000979),(241,123709353992340),(242,3837386691972967055367),(244,9408979020804720935127),(245,2064436),(246,92368775749764),(249,4787215711312213236697871265628213),(251,8855374012967883522180),(253,113262516625542),(254,9076816011044274528403),(256,5192928284428313638700532328046624),(257,1148544913941799047),(258,4685941425712012869679),(260,16107044951),(262,123709353992244),(263,61026586763311),(264,262462633392364954807754260502),(266,626465669851917074768442589239),(267,127557309071495),(268,1139537714687090857),(270,626470203249868048654997577780),(272,8560329699923728597126),(274,72239811696543703319511174),(275,132505782591621),(277,2292174757820739149429402396712989),(282,12819341489),(283,1248986026960004440160805156375748569702187052),(285,9335137994716412027049),(287,633902377990565719612000018577),(288,125908377288861),(289,132503634845841),(291,1139516820543406132),(293,14295867549),(294,9445818460806594437293),(295,999917325313556625),(299,127008962322565),(300,1148535565676970070),(301,8560329699926749085863),(304,414377898989232148),(305,1108018014988288207),(306,131951194325124),(307,9335160511064878801074),(308,12550823988),(309,12013690932),(310,633901773896658352168087757010),(311,12013756469),(312,123709756710964),(313,131956832239721),(317,46733271146501),(318,1148550411634614448),(319,103366039732276),(320,103366039601204),(321,97867541938228),(322,846774597487591476),(323,103365100077108),(324,680113367083835445),(329,76473007717344430653481012),(330,33539064520726),(331,127008962699430),(332,139102583955624),(334,9445872497405053116589),(335,172881721430971722681350956225606350913580),(337,130857387729111),(338,83017490423861),(339,74357830281905344559308966),(340,1022421581635739802),(349,1148536116775272616),(350,2150192940648814796166644829110300),(351,106115557187636),(352,80273342496881),(353,1135012669683114037),(354,436899746759172128),(355,139100906020916),(356,9298244455433312665684),(357,59380540940356),(358,106115556941876),(360,1008885487811174433),(363,12886466733),(364,9408884439714182652111),(365,139100905775156),(366,139100905914525),(367,77078356178959722744570049),(368,123159665344608),(369,1135011021691519029),(373,9408979014206107541697),(374,262473513872351470606270898180),(381,69826370822199),(386,633901773564549399349011218592),(387,140200686117036),(388,1148541614467686593),(393,103908211294240),(394,9445872508401713111253),(397,626470506366910834173971660960),(400,1139534415615680711),(403,1139543211977121997),(404,77078245480485829779923105),(406,5192928284428276736205193574097084),(412,16175079617),(413,1139543211977195725),(414,68916593605952107541200932),(415,10738647175),(416,132506655170765),(417,122108481159302445227499552),(418,123160269340877),(419,9335137994716412084412),(420,108311694327940),(421,109411205955716),(422,116008275722372),(423,124804368744580),(426,382838957366747165),(427,572010484694515741),(428,1085498916936999081),(435,117108727062664),(436,62128917282833),(437,1040411787399315588),(438,1376343),(439,1026937276964839556),(442,14295908485),(443,1468220762757849094),(444,1108009217821393103),(452,122060220784775),(453,1144000075715584033),(455,77078356138425126806544552),(456,1044961022799651021),(457,4685981958661636341798),(458,1085495067304034440),(459,896276805966422114),(462,74357129229002821289697363),(466,139102583947432),(467,1753256),(468,131955825049652),(469,98536272310690503576961102),(470,1148557009375502556),(471,15053020595190753755202),(473,112710479159430),(474,1044949476652384391),(475,1148557008301646014),(476,963886877013344311),(478,76473413590753348012212412),(479,120406322233476),(480,4169450606599229415441),(481,126459139391593),(482,436901396831920160),(484,53332622811168),(485,1085495067840979080),(486,1139534415615606868),(487,1085494519159070935),(488,77380661434348274198413472),(489,76472860120873842840051777),(492,1148544913472413903),(498,9335047910077265846336),(499,1139532216055480416),(501,1148557009174143191),(503,2576128492272010140842450311618589),(505,118211393126535),(506,3837386691975785865248),(508,1080990365681115221),(511,14161166473),(512,9445881522746920943823),(513,990895282651799685),(515,9408979015306290102356),(521,1148550411231936732),(523,139103657705574),(524,277330608654923736974124138512),(529,633902378470181062233470271574),(530,633902378359595188228338614447),(534,139102516387973),(538,9335137992517052792977),(541,17614299425296560176395398274246606869),(543,1144038014773264510),(544,138553902006377),(545,51682885427219),(551,135254360244371),(557,16107044928),(560,76472454251958078204969012),(561,508960089374457885),(564,69822679785494),(566,1153061706769506511),(567,77380144848943670346776751),(568,1130521714037350462),(569,9076870068535266394247),(575,122060220711062),(578,123709488226454),(580,9408979020804116873268),(581,554659404806723919120503537800),(582,105564391350305),(585,8449599697538193727694),(586,1044962121102794887),(587,114362498449541),(588,4686022496006152257583),(589,1085498367583903910),(593,1139536611148628020),(597,122060220711091),(599,14905446628856175190060),(600,1080990919061856388),(603,138554573111401),(609,5172623587974540044265836049186988),(611,572019281996062765),(618,1135030266232471708),(620,436900846606229533),(622,139102583947318),(623,6632662411320140293001569326694466),(631,963875880353570880),(632,1148550411634614491),(634,4169459613798752854093),(635,725165859253502016),(636,139103255052384),(645,864776894456184885),(646,16912474199),(649,105007722922001),(650,7181361236),(651,257522661627212913174414745632),(656,9335178524913900683425),(657,9335178533710866424028),(658,53332622835777),(659,348491019297543399011219516444531086909541),(666,15100207189),(669,15436906723),(671,508960088569339921),(672,2576128488644162635727151382691858),(673,1148541614467702977),(677,1148550411634614465),(678,87971467427892),(679,77078282337941882249027756),(680,62126769496081),(681,1143967637505220663),(682,572017630178107414),(683,1139540462795194525),(685,139103523487844),(688,77380587638373577205080233),(690,1148557009375502524),(691,50583239294995),(692,4058752127208774164559),(693,1013427578131185728),(694,127008962281605),(695,1153060608063275196),(698,1071984270166769830),(699,1008924524165496928),(701,382843356084346909),(707,122105677222655503794348064),(708,1135023660840230941),(719,1085476375002161288),(722,42207978933217038010654377206884122792),(724,172882219891462711664189336323312667017269),(725,91813382119477),(726,132506252025925),(727,4685981958661636603974),(730,127008023158919),(731,117108726964276),(732,32946918338681888840368172),(734,9335137998564702724284),(737,1153045213960839328),(738,9445818460806594298029),(741,62128917241873),(742,77378373619154899574112276),(743,98531513050719486512644174),(744,77078356138428423997939765),(749,1013427578131193942),(752,118208842588212),(753,125909182669013),(754,77077913376038260135559344),(755,13503584177088541343790),(758,628947897750361596845895565510),(759,633902378470253128074651156566),(762,140202162692303),(764,1144031959606534173),(765,8265105201110352314453),(766,262463237633904823839481896966),(767,12617670708),(768,9335065932723589333078),(769,954851092402855989),(774,1013427578130890780),(777,117112082825268),(782,124809201172684),(783,139101174472756),(784,1148557009039925468),(785,131956026753228),(788,9408852910117939150934),(794,118211795779636),(800,8302016735550037934284),(802,1153060604707446836),(815,139100905914420),(816,712789),(821,16913187028),(822,131955757547605),(823,9445872497405590012092),(824,14363033768),(825,633901773564567340621071032340),(826,131956496613585),(834,124807187562548),(835,124805576818740),(840,1153061708313092311),(842,1035951623716372582),(843,1153061708313116862),(844,77380661434359820211380431),(855,76473450376138052816265268),(858,756683909819277361),(859,1080990918592037060),(860,14363033654),(861,1787965337157812228),(862,139099228053556),(863,1823994134176776196),(864,77380587620358628872519732),(865,3984965149814021595204),(866,1148557009039925461),(867,122406174444905658178387972),(868,1139528367697264668),(869,8560329701575210754183),(870,105015239254048),(871,17614360195764928077464281604348329988),(872,141303419248704),(874,1769972931565568044),(875,117111142899764),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(880,139652271947863),(881,571992890495377430),(882,9372026980363983839438),(883,1139543211977179296),(884,1144040764491153513),(885,4706091023448653364388929567383605),(886,74357498236005667501834391),(887,1040455223410835663),(888,1108007568553951379),(890,3252551),(891,3318087),(892,69823350833169),(893,1080982118203539588),(894,14942340130748496445506),(895,14610298737421724516418),(896,13221675141),(898,68916593840137637621833778),(899,72539681652918763341316112),(900,14362673237),(901,1144046262788145295),(902,120410818715796),(903,76473781971626089083576337),(904,92368775725188),(905,9076843046387410665607),(906,1044958823239434373),(907,76774648804329548205760565),(908,1139528367697559616),(910,2150187977402386592745276683116550),(911,14905446628856040898589),(913,1139542661952872654),(914,123704789999668),(915,963868736682508340),(916,1143994578694602878),(917,144297005627753963531376748892962293170180),(918,1148557007965921332),(921,9445872513899069415476),(924,10738507828),(929,1135030266232430748),(931,8855446084306689687696),(932,792729753027379335),(936,508960090515283985),(938,887312490618208308),(941,69823350874141),(942,119861197504711),(949,118207835955252),(953,1148557008569901247),(954,1139534415213010996),(955,963876430646263860),(956,118211795263540),(957,117112082309172),(958,80273342496822),(959,120960709206068),(960,117109331066932),(961,135802303709236),(962,139100167577652),(963,5172638443557316751253578446143660),(964,14905446626656480772125),(965,9445881516150992003248),(966,1040453574143418566),(967,5192928284428498146678623201722557),(971,1080985420899664029),(978,633902378470275652120437309614),(982,864795044049289269),(983,963876433867817046),(984,77380661434346623454306356),(985,1031430428882436148),(987,9408978994411810750516),(988,9408979020801700601908),(990,1139536612691542068),(991,626467786025566774629265080373),(992,572024230267854903),(993,1044961022799028276),(994,117110606282804),(995,7084410015748688412725),(997,468429892288651341),(998,1008886589873487968),(1005,9372085527150213128245),(1009,1153061705292841117),(1010,117110606028852),(1017,117110941655190),(1022,47833118335029),(1024,1134992872366907445),(1025,633893310308756061838583324734),(1026,116011094409268),(1027,2576145827059595894476409508675630),(1028,1416251146015577968656245512340924377781076034),(1030,132506520920197),(1031,9445872502353861918877),(1033,47833118335026),(1035,423386197420032007),(1038,9408965510005369061569),(1059,4685981958661636407358),(1060,70126220825214540153864254),(1066,860223266982592544),(1078,77077581330138582339649705),(1084,88515048603703),(1085,35738154885149),(1087,131956831232054),(1089,1085495067438268552),(1090,69825297276990),(1091,702631365220679733),(1101,51682885394454),(1103,34088551882774),(1104,47832917008437),(1105,1153061709319864540),(1106,1148539965200285846),(1108,1139543211977121952),(1110,8892344073304957108278),(1113,1139538264443338957),(1115,495453140528439366),(1116,1148557007965921468),(1120,1008892638194090080),(1125,508967237945262128),(1126,7932847631706153353351),(1127,1062975421309026473),(1129,127008023134358),(1130,123709354033357),(1132,1153061709319864508),(1133,122060220317831),(1136,1148557008301686972),(1137,1035953273654026336),(1139,81919253839900),(1142,30240126828564),(1144,1153054010859290784),(1152,262470492037476332793191841836),(1153,88519209394236),(1157,118210855846020),(1160,1153060609606778941),(1161,106113409400968),(1163,633901773933556344464890044585),(1164,1148550411634393254),(1166,981897982155915292),(1168,572019281996005438),(1170,127557107761288),(1172,9445872508950931939516),(1173,9445872508949925167261),(1174,707146515089522711),(1177,963858837386477632),(1178,8892375584755768656008),(1179,88521222914112),(1180,9408979023553701355727),(1182,9335052421375286984858),(1184,9445872513899069808828),(1188,1148557008301629628),(1193,9224371956933029240979),(1194,508966138500735047),(1198,11208491143),(1200,1085473624411127944),(1201,1153060605781213341),(1202,117111746961556),(1204,10738647185),(1206,571992890495352870),(1207,9126993941),(1208,87971467427973),(1211,69823350833184),(1212,69825498456112),(1215,77380587633869427754893516),(1218,32989040255012),(1225,9335097462319832735908),(1226,382843355278901268),(1229,34088551882790),(1230,279808000370424893023302664236),(1231,571992890495377446),(1233,1139536613564719249),(1234,436895898602479645),(1235,69822679785510),(1236,9445818464106941382829),(1238,120960574849181),(1240,1153027620096827559),(1241,414377898519330836),(1244,554002134774620228),(1247,572008834085085206),(1248,15089914069593136472110),(1252,436900846605959197),(1255,1148538315932745878),(1256,454892702778236933),(1259,702614874425565238),(1260,30240126844950),(1261,139652338819167),(1262,8560320698775009263749),(1267,436899197472735261),(1268,144296839433669864773165352837227412168722),(1270,35737819324454),(1272,1108007568553975958),(1275,53332622934081),(1277,69827176415297),(1279,9445818464106941358256),(1281,495453140528291910),(1282,139102919499972),(1284,572024230469492830),(1287,127008694296791),(1291,314470321470415540720478142508),(1292,77380587588826834210037908),(1295,69823350833181),(1296,262474118261451783627883208710),(1298,1153060607928934560),(1299,9445818456958974943392),(1300,10738704517),(1301,139104395993245),(1304,114362497957957),(1306,9445872513900143747260),(1312,1108007568822427783),(1315,77380661420849018577494191),(1318,1148541614467629206),(1322,495453140528439334),(1326,9408965512753543241791),(1328,1148550411634352305),(1332,139101174472878),(1336,9408979020804318355649),(1338,69826572460049),(1340,69824827285557),(1341,32989040254996),(1342,69823350931488),(1344,15503909011),(1348,571992890360987677),(1349,17282012711237326575327518455906025508),(1350,140204712665245),(1351,77380661434359819607212218),(1353,17046183999),(1354,508942496181780497),(1355,508963937866604583),(1358,131956697014326),(1360,131956831232101),(1361,9445818456959444811983),(1365,35737819324445),(1367,98410451886102),(1368,279807395833728110513388732462),(1374,9445881522749001416894),(1375,119860794556561),(1376,69825498669118),(1377,123314603042287727034376258),(1380,53332421550112),(1381,53332421115933),(1382,62129588469808),(1384,53332421550148),(1385,572010485097168925),(1387,9445881522747390746814),(1388,1080994217999442092),(1391,69826371133495),(1392,83017289097266),(1393,936862535100989575),(1394,436884902144081949),(1395,9445881522749269713084),(1396,140202162667727),(1397,139102516822221),(1398,572019281996062790),(1399,981897982156210240),(1401,69822679752751),(1403,1144034165945630846),(1404,7674638256169058181253),(1405,9408979023552426025150),(1406,8523595835),(1408,508960089911697440),(1412,9408965508355497582782),(1416,1148557009039663292),(1418,127008492937426),(1425,3837386693622905561120),(1426,59380540940324),(1427,262473817100029646078455365636),(1434,77078319244940828349309135),(1435,69825297129531),(1438,141295700803648),(1441,1148550411634622679),(1442,468430992873545735),(1444,103908211408928),(1448,108312969494662),(1449,76473450488747290592059524),(1451,9408924972110560551080),(1452,118207567093831),(1453,8560316187477793742984),(1454,4362461201),(1456,69826370846779),(1457,122060220457095),(1461,1148557009375428796),(1463,12064648055249806393410),(1464,9445818460806795624557),(1465,981902380337037398),(1466,50583642480708),(1467,9408947495606255362220),(1468,127008492937429),(1469,1044962121573073032),(1478,122060220211335),(1479,74357719601440902302277839),(1481,9445872508951536099516),(1483,1044949476517675141),(1485,8560316187477793636484),(1486,72544109475047531231707272),(1488,127557309087877),(1489,8560316187478465282246),(1492,633902378470248625024578281678),(1493,112713230590085),(1494,1040453574142902404),(1498,1144046262788169902),(1503,463906499438460975),(1505,468430992672694351),(1506,53331683303456),(1507,140202431144134),(1516,9445872513900143747292),(1518,1067410293070250052),(1519,131956697530473),(1522,572019281996005441),(1524,4685981960860726730799),(1525,572019281996030017),(1526,53332153114679),(1528,10738630791),(1531,131956831748201),(1533,92369514045574),(1534,132504104542374),(1535,1153045214430617793),(1536,1108003720128938134),(1537,51682885550135),(1538,1148557007496159389),(1543,139649251811423),(1544,125908847075538),(1547,9445818463007429894320),(1548,508966138433806372),(1551,702608274738290709),(1555,35737819283488),(1556,125908377288852),(1559,1148545463832297679),(1560,62128917299217),(1561,53332622934045),(1563,1153054010859307228),(1567,9445881521099398504670),(1571,1148557009375518910),(1574,127557309087879),(1578,11342626964),(1579,74357498236005668240351430),(1582,572019281391763503),(1585,4169459613796068098093),(1590,1108003719927685270),(1593,1108007568553951367),(1594,122608030015634),(1597,53330676473904),(1599,9335137996365948010660),(1602,633902378359595187678180262094),(1604,292763116192899092),(1605,139102651064525),(1606,123709488226439),(1607,139102516822173),(1608,139102651064477),(1609,1139534415481462938),(1610,122602056712224),(1611,53332622876701),(1614,571992890830938160),(1615,1062977070777794597),(1619,123709689569415),(1621,53332488675360),(1622,1148557008704381135),(1624,4058752127208773836847),(1625,53330676531260),(1631,139102516387987),(1632,103912372183069),(1634,118211795378312),(1636,103908211351581),(1642,1139534415213011092),(1643,122407539720160235898421252),(1645,454892702778163205),(1647,9335047902374241239068),(1649,33539064520742),(1650,454899300049502253),(1653,4169432590551519699012),(1656,8486204891529061244949),(1657,123708011348104),(1658,436899746758762513),(1661,8523538487),(1664,468430992873914404),(1669,30830043577577798159613956),(1670,126459138875446),(1672,628947897160025248592247275670),(1673,4169432591651031146543),(1674,262463237744553761983627837444),(1678,15089945617330784911409),(1680,1008926177124515936),(1681,9445872508952140120269),(1689,122060220252295),(1690,247607957346947703477347958790),(1693,382841706011574301),(1695,14765695109),(1697,1157564208629153856),(1704,436895898468089885),(1709,554003234286264358),(1710,123705863176220),(1712,4685981958661636603942),(1713,127557309087889),(1714,87971467542661),(1719,119860593524904),(1721,119860593524790),(1722,572008833883758630),(1723,752170963067977783),(1728,70126147164285704071454740),(1732,1157565308946088000),(1735,87970997739655),(1738,69826370871355),(1739,508942496182009901),(1740,508967238012370989),(1745,32040297616812779986280454),(1747,69824827367479),(1748,53332152950839),(1751,51682885427238),(1753,1157564199972110390),(1769,9445881521099398504543),(1771,8265145769249046364316),(1776,1148557006153785504),(1780,14905446628856040955950),(1785,126455716831366),(1787,21103786620225480697436294949256937516),(1793,508960088569397265),(1796,382841706145816605),(1797,32038895677780574146437148),(1799,34156176262752335741722694),(1800,9371648620261259255829),(1804,9445881522749001294014),(1806,1080995317645164711),(1807,574473094822490829554969542788),(1827,1080989269927731296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720462 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2132124c3d509ad 0x20fc439874d0b96 0xf5c1fb80808517 0xd842cc88cf073e) (w 0x4fc1ff84470c9a 0x111414c41df83be 0x1d0a0efc1df0f52 0xa661ea84370532)) (q (w 0x1dbc167c41519e9 0x1c8c3ce88730e9a 0x127c14c839b06fe 0x329c57186228533) (w 0x30441b085e3097e 0xdd409f826500ae 0x107c57143f783be 0x15e60a08caa8a93))) (q (q (w 0x11e1cd80470265 0x15e4023840b02e1 0x1524391883f0f3a 0x11e02b849f0532) (w 0xe6c39184910491 0x3dc1c183f308fe 0x11e023813380ae 0x10dc08380930389)) (q (w 0x1d0c1ea804b009a 0x1664047817d073e 0x4cc02b8c29008e 0xdd409f826507ee) (w 0xd840ef82411822 0xe6402b834a808f 0x6ec28f404b8746 0x904228853d0592)))) (q (q (q (w 0x12e4219840b093e 0x12c20e83d50022 0x77c608813f06ea 0xd8402b80470b2a) (w 0x135c03687be811f 0xd2c1df834f073e 0x12c1ea842f011e 0x30441ba80470b2a)) (q (w 0x4fc0ef86130482 0x130427c404786c2 0x4420e83b48097 0x23c2138216811f) (w 0x11242238080811f 0x4fe27c884c8267 0x15220b8c26b0ca5 0x280c235405380a6))) (q (q (w 0x5f627185d706e6 0x2bf20efc021074d 0x7343c9421789da 0x1d7428380a68483) (w 0x1ea457582bb0706 0xa661b6879b088a 0xaee3ca87a30399 0x1e4c0ef82c98f3a)) (q (w 0x42e14c87ab0216 0xdda0efc6750a51 0x183c4aa841109be 0x1d4a14cc5830baa) (w 0x19fc30f82d5134a 0x38c3ce82990b62 0x16bc32d86330072 0x1e8c2c18d611412))))) (q (q (q (q (w 0x1e6c08587990f2a 0xe45f287928073 0x42c3cc86610f52 0x18440f383168073) (w 0x240c18241e78462 0x1aa41a381250556 0x1ea43cd82bb0f3a 0x1e9c08587990cc2)) (q (w 0x52c3c942998072 0xe43d3829905ab 0x1eac1d687a88073 0x2d424642998072) (w 0x5bc09043178072 0xd0c2014121849e 0x3dc07a87110f22 0x1bf439889a30242))) (q (q (w 0x128420684150f52 0xc5c58085190a3a 0x1d4c3d587950f46 0xe405a879309b2) (w 0xa641fc879b0f4e 0x48608587990abe 0x66a14cc43908ad 0xe9434f86570a06)) (q (w 0x4843ce87a90216 0x317201cc0390f56 0x38c3d4412185ea 0xc5e354852e85eb) (w 0x35d21a1c1dd1309 0xa5c0ca87910606 0x1ea405a810b074a 0x112c089893c86c3)))) (q (q (q (w 0x1a3c2e48d6f03b6 0x22cc35883bd185e 0x87c16e880f0a72 0xd841d382970546) (w 0x44e01c87a10b16 0x5c30c85571add 0x1d4c40782dd0226 0x42c3cc879d09b2)) (q (w 0xa5c151821f0f26 0x162c4598361074e 0x5e01c87a10a72 0xf3c33a8713034d) (w 0x19642c58539141e 0x5c3d441138702 0xe43d083a70226 0x112c3768486802f))) (q (q (w 0x162c32c853909b6 0xb6460740398702 0x162c29c88b31ade 0x5c01c81130f3a) (w 0x2a5c6ad40398f52 0xc62089c5d50932 0x2f413041298252 0x34ec31d8672834f)) (q (w 0x1bcc2e74373817a 0x2d8434486d50c62 0xe663548c3686ef 0xddc08985b917d1) (w 0x79e2ea82f703ce 0x1e9c0f382f50f25 0x13cc27d879d0732 0x1e543d187a909da)))))) (q (q (q (q (q (w 0x119c00b84db0a7a 0x1ea20f3c0390f42 0x136c276879d0732 0x79c01c8bf7002e) (w 0xe8c1c8875c83cf 0x19342ac8023073e 0xc7217ac3650896 0x1e740aa88cb14ba)) (q (w 0x2afc33a87310d6a 0xa4a0aac7a70816 0x1d743d485c703e6 0x5541b2864d06f6) (w 0x192422582f50b2a 0x1eac32b80b50f26 0x136c01c87a103ce 0x16540aa8497002e))) (q (q (w 0x5c26d836505ea 0x2d43c987ab0cae 0x1e840f3844b0c92 0x3dc23f40398072) (w 0x113401c834d0706 0xa1201cc01709b6 0x19a424e812b155e 0x63406d80751ade)) (q (w 0x227c1b2801709b6 0x18c0728ae9019e 0x31cc45280f50e22 0x136c3c882ef0cae) (w 0x1eac05a8793002e 0xa1203ac03903ce 0xc6414682ab04ba 0x51409a818d01aa)))) (q (q (q (w 0x1e4417780750ea6 0x2d43c980f50e22 0x2294072865718e6 0x136c0f387ab0072) (w 0x5e0858671002e 0x227a01cc18d0509 0x2b9201ac99b006a 0x2bcc11b407585e2)) (q (w 0x8ac18e82b7055e 0x1e8c3c880b900ea 0x13a456986830f2a 0x54c08587991392) (w 0x1e9c270822a8173 0xfb43c88e090912 0x13540a989c90a3e 0x127c3ca87a30ea6))) (q (q (w 0xaec3d58511002e 0x1c4206dc10b0f32 0x113c25583890072 0xb6c32b875d1ade) (w 0x42c1d284bd09a2 0x136c3d480d1002e 0x27dc06d82bb0f56 0x1d7201cc017093e)) (q (w 0x1ea40b7847f09a2 0xaec3d58017054a 0xe9c01c879101b6 0x5c24f89f709b6) (w 0x175456f87908073 0x2d40a587a701b7 0x1692095c0390f26 0x14e42c582a30702))))) (q (q (q (q (w 0x4d605a86830296 0x1e4c09a812b0f41 0x36c3d0412b8072 0x52c3d3812b0cb2) (w 0xe43c9879b016a 0x13941b083f881b7 0x1e4c0a580b501b6 0xe608587990072)) (q (w 0x3d43888365092d 0xc846b7841b090a 0x1f400b84c5096a 0xdb43cd80390f3a) (w 0x28a438840178f52 0x2fec081815b01ea 0xe60ad80ad02b6 0x12c41ec8bab1add))) (q (q (w 0x14641b484db0e62 0x36e1c08bc70f4e 0x2a0451480ad0e21 0x1874213825a8257) (w 0x24645a185090c9a 0x163c1c08b57178e 0x1e8c0a58240826b 0x55601c879d0f2a)) (q (w 0x2f943c981790751 0x13d440484e912aa 0x5543d385d515da 0x14dc23387950f46) (w 0x4ac1e187a10f3e 0x55601c879d002e 0x42c22781ed1735 0x181c2924179802e)))) (q (q (q (w 0x28a40bc8371116e 0x1e741e187a10f3e 0x1e4c3d586570072 0x16743d38155016a) (w 0x4220c6c12b002e 0x1a41cf838317f6 0xb2c1e083510e62 0xe43ce80170f3e)) (q (w 0x113437841e78f26 0x28a40bc83830e22 0x1e840f3818d09b6 0x1eac32b80b50786) (w 0x5c2ce87a702aa 0x254c388412b8256 0x5e632b85071482 0x1704495842505b9))) (q (q (w 0x5e46b7818d884e 0x1a7433180c31452 0x1eac32b812b0f52 0x13ac558415582aa) (w 0x2d7461883c105d2 0x105428f84a11c06 0x1e7c3ca87a717be 0x5e60858799002e)) (q (w 0x1b6c0f486f30755 0x147425384db0f52 0x119c3ca87a30a3e 0x14dc085879907ea) (w 0x173a0f3c0170f3e 0x1bcc38d81e98bce 0x79c3e581ed8db6 0x14dc5ae8ac907ea))))))) (q (q (q (q (q (q (w 0x181409a87a10786 0x1cc40e687ab02f2 0x5040ac81570f26 0x1e643ca87a302aa) (w 0x119c00b879f0216 0x7b20aac0390f3a 0x1f2c2078b5d1592 0x1e841e185370a3e)) (q (w 0x1e8c0e687ab026a 0x1e7c08587990f2a 0x79e3028467002e 0x55c3c9873102f2) (w 0xe43ce814102b2 0x4ae0958155093e 0x1f2c5e18ac90831 0x1e543d183c30a3e))) (q (q (w 0x1e8429b810b0f32 0x1eaa0bcc0170f3e 0x79c0e68179026a 0x18143ca87a3029a) (w 0x4ac09ac14b0f26 0xe43ce8155093e 0xf642ce8ba28073 0xdec1d880170216)) (q (w 0x55600b8bde8257 0x19fa077c0bf01dd 0x5e632d863117ba 0x1c220f3c1250609) (w 0xe608587990072 0x121423889411add 0x7b61b6879b024a 0x3ec3c88aaf0501)))) (q (q (q (w 0x2a2415581ed01ca 0x50401c875314fa 0x52c3c981e705ee 0x52e3d4836d0f36) (w 0x1eac3d48125071d 0x52e1b6879b0296 0x12a41b681350f35 0xe43a9810b0f32)) (q (w 0x1ea209ac14b0f3a 0xb5416481350d52 0x1eac34e87a88297 0x1b0a09ac1350296) (w 0x358c1a883711c1e 0x1e643d0859d0746 0x1e9c00b879f0216 0x1a409a81550816))) (q (q (w 0x36c05c87aa80d3 0x147c20a873100d2 0x42c3cc84a902a6 0xdb43cd80390ea6) (w 0xa7a034c1350f4e 0x2c8c57685d507e2 0x1e8c29b8be5098e 0x1e9c1b680170f3e)) (q (w 0x201a05cc13502aa 0x1b0c44282af045a 0x29f450f845316ea 0x19d435b835105ee) (w 0x1e5405c87a1141e 0x42c3cc80170f3e 0x1e743d380390ea6 0x5541b6879b00d2))))) (q (q (q (q (w 0xe43a98145026a 0x1e6c1fd812a802f 0x14a206dc13506da 0x2a406d867507a6) (w 0x140c3d483eb0d3e 0x1e743d380170f56 0x4d41b6879b00d2 0x1a7c05481de802f)) (q (w 0x2e43d040db8a06 0x19d43988a0f029e 0x1ea406d87ab0862 0x5c24f80390ea6) (w 0x1e6c09a80690f3a 0x1ad450f40b986da 0x4d43d380390ea6 0x36c29581650f56))) (q (q (w 0x1e7400b849f0f52 0xdb43cd813500d2 0x37dc34640b98172 0x4840a282f70252) (w 0x1eac05c84db166e 0x129425687a901b6 0x1e543d18017093e 0xe43a9810b0f32)) (q (w 0x4d43d3836d0f36 0xf4a00bc0690f3a 0x12a403b4069896a 0x42c3cc80e30f3a) (w 0x2d43d4836d0f36 0xe43a980170f26 0xe62628928802f 0x2d622880150bb5)))) (q (q (q (w 0x2e6356816707a1 0x2e400f89330845 0x38c356830f0a22 0x22a418a8af68173) (w 0x20c4260804717fe 0x59c4208a25002a 0x2e635680b901c6 0x2ffc45483150c45)) (q (w 0x59c51284c1008e 0x200c10a410b8d5a 0x116c18181670d5a 0x2e4356830f11e2) (w 0x4ae08580b502ce 0xc0c03c892108b5 0xf3420d853109b6 0x42c41082150256))) (q (q (w 0x59c05c86ad061e 0xcd203cc0e3016a 0x8e400b40b583a2 0x324c13782668173) (w 0x4ae1fd8b8e8217 0x4d651a8b530cf5 0xa1a0a5c26b048d 0x171c311414f830a)) (q (w 0x74601a8da282ab 0x19f20efc0351a15 0x79e33187a50f5a 0x7b633d8ad90cf9) (w 0x5a0c1c183002d 0x16243b741f38b2e 0x8ae4eb87ce842b 0x8de41880151081)))))) (q (q (q (q (q (w 0x1f4c3e785350fa1 0x3361c080cc8483 0x1cfa033c067002d 0x2f6212dc73d002a) (w 0xeec269426f922e 0x1e43e842858762 0xa7e0a287608527 0x13040ae86290825)) (q (w 0x1fa41788b48855f 0x98c20b42b78526 0x19941a88b730596 0x19f433785b10c7e) (w 0x50415b85bd0ade 0x130441a88f1064e 0x1f4415788410d52 0x98c137801684c7))) (q (q (w 0x27ea131c6a90982 0x17bc4208bd90cb6 0x9be14987e90d52 0x9bc14fc4c9053d) (w 0xabe26d82930fd2 0x18ac1b985f30cbd 0x1d84210831f0452 0xa4c3f484c90c02)) (q (w 0xade15586a90b76 0x1fa418d822912ed 0x17bc42085bb0526 0x136c13742bb8d52) (w 0xaec5b9842b062e 0x208415b8bd90cca 0x8ec00b426f8d52 0xabc18b423b84de)))) (q (q (q (w 0x1cfa137c23b0856 0x2dcc18d82430292 0x2f64332866704de 0x16ec14987e90d52) (w 0x1fa411d829f0476 0x29f43f4423b8526 0x1aa42f788410526 0x8ee11d81410556)) (q (w 0x28d43008561002d 0x8ee354823b068e 0x1e6c12a86f90e7d 0x90e14987e90452) (w 0x160431685eb082d 0x164400b426f8afa 0x90c2f5862d053f 0x5a157c6a90842))) (q (q (w 0xd4c5b742b78b36 0x1a24165865d0b9e 0x18b431785d30b62 0xabc20b8537056e) (w 0x20e417b824304de 0xa4c3f486a90ffe 0x10841f4823b106a 0x1aa41ac86248487)) (q (w 0x1512137c59b0842 0x20d413785b10b5a 0x25b43e8426f8476 0x17ac2ba8841032a) (w 0x14dc20b8cad06fa 0x20d42cd826f0c72 0x9be14987e90476 0x18045b985c10c41))))) (q (q (q (q (w 0x9bc00b42af8152 0xabc65684170b02 0x1b9a11dc23b106a 0x244411d88411206) (w 0x1804294850f0cca 0x9be11d842f0d52 0x9bc12182631041 0x5a11dc23b1082)) (q (w 0x35444104243836e 0x1d8439f84150486 0x59c499815902c6 0x1fa4420805b0282) (w 0x96612c87e884c7 0x12441a85850eed 0x2104131825884df 0x276c3a8873e84b3))) (q (q (w 0x1a0c0ac81630ec2 0x17e42db882084c7 0x29d439f82630d06 0x96441f8097107a) (w 0xc0c01b4263861e 0x1d8435e87d102e6 0xc3c12c800104c6 0x20f4024883504de)) (q (w 0x1a0c4ed883f012e 0x64204bc30f04b2 0x2fc409187270f02 0x1442ed8cf30206) (w 0x12404b88331266 0x46c3b54051861e 0x1d541a482cd057e 0x25e06c86350efe)))) (q (q (q (w 0x12443c1861f09ad 0x59c0208b8d1802 0x3dc5f881050fe6 0x1dfc31a83db01b2) (w 0x3ac67982428237 0x364222811b012e 0x187c0f5409780a2 0x46e06a828701d7)) (q (w 0x46c091c185002d 0x646113839a8237 0x5a0e3c1c7002d 0x38c0f54243829e) (w 0x6060c0801684b3 0x9ac131c24703d5 0x14412c87cd018e 0x15400b411b8236))) (q (q (w 0x68e0d1801680ab 0x128c1b783f30915 0x15e02b83830012 0xe0c23f805f002e) (w 0x58c07b868303d6 0x1cb41f08b1084b3 0xf5c1cd426f8c3e 0x9bc0f542af87ba)) (q (w 0x11fc24185090102 0x964427816f0cae 0x46c1c1800f01ee 0x5a040c09700a2) (w 0x193c1404097830e 0x46c04080ac830f 0x59c19f408180a2 0x14408d80f70102)))))))) (q (q (q (q (q (q (q (w 0x31c13582828103 0x52e063814a8237 0xa143118dd70009 0x1cb41378a8d01f6) (w 0x195c0db87b71bc2 0x2e6a12cc51103d6 0x1ecc0c282839216 0x1784036859b126a)) (q (w 0x9643dc81ea830b 0x966040801700a2 0x14428881b70309 0x31520c2c0170102) (w 0x11fa0a7c14f0df6 0x994485805700be 0x58c0a780d501f6 0x52c30f81b70752))) (q (q (w 0x9640c281eb0a22 0x1460408051002e 0x5a02bc90b0905 0x68400b4081837a) (w 0x53e0b18d8e8297 0x120a0c2c0d50485 0x3dc0828041100a 0x68611c87488083)) (q (w 0xcd20dbc64b0501 0x6f618381db148e 0x7aa11cc4e71045 0x6dc3c181bd0d42) (w 0xa1c0c0826304d2 0x7c10e87ce837b 0xa1c0de81af00a2 0x8760f580510cc2)))) (q (q (q (w 0x2fc4084802304c9 0x1dec35784dc8047 0xc344d88bfd026a 0x91c19a865104d2) (w 0x7ac33086ab00f6 0xa1c0db805108ce 0x1ee075821d037a 0x14d43e7807903d5)) (q (w 0x3ae03d80d900a2 0x118411c82151865 0x14423388e71046 0x1ec07580d901a2) (w 0x1460288661002e 0xcca03dc583000d 0xff40fd808b05c6 0x3002045c095013e))) (q (q (w 0x1df407b86571216 0x64c0d0801681d7 0x23a09ac051039e 0x2ec2cd84b902da) (w 0x6540d48d6100ca 0x1f7c09a8089119a 0x11c68687d7020a 0x53c276890b08fe)) (q (w 0x3dc08381670fa6 0x682047ccc50efa 0x2ee02881cf0326 0x3314075808f0fc1) (w 0x23e662877d0182 0x3ae33c832f0cfd 0x22209ac1c3002d 0x65402780170176))))) (q (q (q (q (w 0x53c26d83031aea 0x3314485847f008e 0x274407c41a181ee 0x65415c899b13b2) (w 0x2ec04488cd14f6 0x53c019825f0002 0x11fc02381050162 0x14407b8cc51216)) (q (w 0x684437885b002e 0x242c6008657008e 0x5a044c0f7198a 0x6543b680bb92c2) (w 0x1d9c1818d751242 0x136c3f980890ee2 0x242c600865708fe 0x23c06080f7198a))) (q (q (w 0xd2c15b839e8113 0x331404482650692 0x3e6540836a8113 0x9941a4834b0b3d) (w 0x6861ea862a829f 0x142416c86471039 0x6de1ea86248353 0x6f634986cd13fd)) (q (w 0x1d720e1c9251a41 0xe0c2228c8b014e 0x73e2e08d20814f 0x19f424883e116e5) (w 0x198c55e8e190cf6 0x28210ec2ab107e 0x14d439e40a18032 0x53416842438e7e)))) (q (q (q (w 0xe63548038848f 0x30bc43681fd0ef9 0x14e410c82031166 0x21fc54e87910caa) (w 0x198c57342038afa 0x1f5c26c82bc8433 0x1f643bf87cf0d6e 0xf741f083b70fa6)) (q (w 0x171c3ea8a9d07ae 0x1a6c2e9861084b3 0x171c54e825909b6 0x198c17482f30b62) (w 0xb9432b87dd0622 0x95c10142599526 0x80e43f8a9d0f22 0x1a6c48085d318c5))) (q (q (w 0x104428c84db09c2 0x195c12bc51f081a 0x127c33187d90002 0x1372131c2030fba) (w 0x98c140c7d1003e 0x19fc34f869d0fa6 0x98e155866311b2 0xaee28385090c45)) (q (w 0x96430885d30d36 0x80c14086570cc6 0x2a4c17787dd0622 0x2f1212cc5b105ca) (w 0x270415ec9011586 0x98a15fc14d0566 0x129c25082bf04b2 0xbcc000831104ae)))))) (q (q (q (q (q (w 0x195c33187d905d2 0x1f4c10187dd029a 0xbbc1728281076e 0x1b7c15e42039526) (w 0x129c250831f0462 0x1f6417482f30002 0x5343ee87cf0406 0x2a4c14083b70fa6)) (q (w 0x240212bc2ef05ca 0x103420882e91592 0x8b40a6851f0632 0x734411422d8462) (w 0x53e036814e84b3 0x23b20e0c1c1002d 0x53c00b42638162 0x10e02181fa829f))) (q (q (w 0x19d20fdc6610a29 0x140c31442bd885e 0x4f632b813c8593 0xf62165c6550d31) (w 0x11c24442cd8a12 0xb5633182de85a3 0x8fa16fc69f0bdd 0x2fc66d415f82be)) (q (w 0xb8e34e878e847f 0x5a122c245002d 0x94c00b425184a2 0xbd62c6801684a7) (w 0x5a182c599002d 0x95400b430d8b26 0x8f611e801684ab 0x5a036c06d002d)))) (q (q (q (w 0x17400b406180c2 0x67e0cf801680bb 0x5a0c4c189002d 0x6fc00b41b18362) (w 0x5e0e28016837f 0x71a0e2c06d073d 0x83c65840fd81fa 0xc5631b85468623)) (q (w 0x9942f4834b0ae1 0x99414f8729069e 0x36ba132c7290caa 0x10bc5bd4317832a) (w 0xc5618a84548637 0x402162c40d0589 0xadc1d0410180da 0xec04d432780da))) (q (q (w 0x184084403b813e 0x27e14087de8137 0x11fa197c41710c5 0x39426d8631072e) (w 0xc0c44f89210d12 0xacc6cb43338baa 0xcfe62b852a866b 0xfec3898ba1029d)) (q (w 0xa8c2c585390156 0x1f4a055c3810cb2 0x1d021a3c0e508d2 0xd2649b81570aa2) (w 0x1f4c1a5c2a50201 0xb345e381c2869f 0x160c03688450702 0x142423f41c38afa))))) (q (q (q (q (w 0xd660b7875d1a42 0x71a1b0c3d50d01 0x68c2ba436980da 0x19c0b4436b870a) (w 0x2621b6c1050206 0x5c1d1804507be 0x10a41d882b704aa 0x1b41ac810702d2)) (q (w 0x3ec3288056808b 0x17fc143827f01aa 0x14e40c489dc80af 0xca4084409985ea) (w 0x15dc23b83fb005a 0x24941d083591a42 0x112c3248657038a 0xac19880fc8313))) (q (q (w 0x11d40828107190a 0x62423c837b1216 0x3f622686490cae 0xca41988e1d0101) (w 0x4140838c850056 0x11e41bd890b08ea 0xae22686490cae 0x192408380eb1099)) (q (w 0x32146c4884c81d7 0x626324865708ee 0x13541ea8d890395 0xabc0c4847f01d6) (w 0x1fac015844b1a42 0x21346c4897e81d7 0xc1407583b1050a 0x3ae3f5864901fa)))) (q (q (q (w 0x91a07ec2490735 0x16541ca418984aa 0x32243b141cb86ba 0x34843ae8882850b) (w 0x24845ac88468653 0x42408f82868663 0xa1208fc0d50246 0x4d2142c0b11182)) (q (w 0x4fa1c4c1c71be6 0x6c476438f88ce 0x91c613401b803a 0x91e02388e2803b) (w 0x170431282e306c1 0x30fc2f485071a42 0xd8616586630caa 0x258a1cac5071a41))) (q (q (w 0x195c0d9439784a6 0x197c1ea84248367 0x198c2e082190cf2 0xd8614f83608733) (w 0x195c28384bd0335 0xe962138424873f 0x1d8c1cf818d1a41 0x13e432b80c30cc6)) (q (w 0xe540cd43a7909a 0x195c061815d07ce 0x99c0e78678872b 0x2f412e8261093e) (w 0x14ec1d382b51a76 0x208c32b80c30cc6 0x213427c8361072a 0x17c416e41cf8fd6))))))) (q (q (q (q (q (q (w 0xdcc0f982e30ec6 0x1fac0e785bb0aca 0x13e41ca88230cae 0x159429d41cf909a) (w 0x2bbc2f8869084cf 0x30c32b83990cbe 0xd4422c43618366 0x7c41b9c1f30aba)) (q (w 0x2b5c3f387c7017a 0x127c2dd85070972 0x30c1d683e50eb2 0x7c62b283610366) (w 0xdcc0b988ed0f91 0x2bbc0ae87e7017a 0x1d6424f85bb03e2 0x6cc06183ad07ca))) (q (q (w 0xdba0f8c56506c2 0xd861ed8aef0972 0x113428380f51149 0xadc03683a286e7) (w 0x30c1b98aef07aa 0x53c0f880c306c2 0x1704171868086c3 0x17a414f869115de)) (q (w 0x692171c0c30cae 0xd840358aef0a0e 0x862035c0c30cae 0x4a035c06b0366) (w 0x30c0a7806b06e6 0x2b5c172889e80d7 0x18c0c8421981ca 0x141c23d800d06be)))) (q (q (q (w 0xe8a031c0c30432 0x89c1af82b700c2 0x6460618507001a 0x140068227172d) (w 0x30c32b8061056e 0x1a0414f81b6800b 0xb8a0dbc5c10f8e 0x311c16b81b709a2)) (q (w 0x6de32b83990bd2 0x6cc53081a10d01 0x1a4400885c1036e 0x145a0d0c0c30bd2) (w 0x26cc0bd8b2709d6 0x420d9c1470a6e 0x1d641cf82dd074a 0x1a0415587c906aa))) (q (q (w 0x86606186570cc6 0x2b5c54782a10939 0x1704008844b0a0e 0x30c32b86630432) (w 0x1aec18886d88433 0x5dc13085670562 0x14dc12f88ed047e 0x2f40d94261817a)) (q (w 0x86424f83e50eb2 0x1fbc08e87f10066 0x30c0f887ed0342 0xf42df8e1e8067) (w 0x4428389cf00fe 0x185c00780091216 0x17a41b5400f8c36 0x6040e3403d856e))))) (q (q (q (q (w 0xfe0cf803f03b6 0x2d20d0c0470881 0x5cc1b440b585a6 0x1840c941b391da) (w 0x8660ca8017037e 0x14470882b70365 0x2220d9c39704a6 0xa86222806d06ea)) (q (w 0x65407980e513b1 0xb4e6628081029e 0x1f840d982a11061 0xa7c0a582a68367) (w 0x141c0aa88a2854f 0x55617582d50e46 0xc2c16b829b03d9 0xffc06e814e8537))) (q (q (w 0x53a06ec44d1a66 0x3600680110026 0x2a8a008c4c5096a 0x1e43e740138a02) (w 0x440cd42d58fce 0x66e28186570596 0x176004805d0449 0x198c2a180dd0535)) (q (w 0x1024200846d0446 0xc8428183eb0022 0x31fa06dc3b701b6 0x20040d340dd9726) (w 0x25c2ae41a78ede 0x1f40a7422383e6 0x2d441c44225901a 0xc9c0368383015e)))) (q (q (q (w 0x6d60da842f056e 0x17a42f289a90a9d 0x4f418486228537 0xfc0df42cb8a86) (w 0x14b425982bc807f 0x13fc00642dd8a62 0xb762e182dd0a0a 0x7d400781ab037d)) (q (w 0x152c281807f049a 0x18b42f8878b182e 0x3e15b842f04a6 0x1fe02a8061029d) (w 0x6ae0f781f5038d 0x1f420dfc4ef0fcd 0xeba0f7c7cf000e 0xab415f41f59a3a))) (q (q (w 0xb8e0738d34849b 0x2a3c32982c704cd 0x34283844b0f62 0x198c061869d0732) (w 0xc2614082678cae 0x80634e81f30401 0x73a185c3990019 0x1b3a0e7c84d0d3a)) (q (w 0x13240af431199ae 0x20c311415f8d3e 0xee01d809d00e6 0x1ce29a823b0cd5) (w 0x25c2041c2d5105d 0x198402d409d82b2 0x294056814e86bf 0x80c3ef43619452)))))) (q (q (q (q (q (w 0x1cd41198e03063e 0x1f743e9814102ae 0x1cd4205803a86d3 0x11fc26d8c310a3a) (w 0x3594062814f1216 0x5343ee810102de 0x80c18f403b8f92 0x8ce0a682331c06)) (q (w 0x147402184db1611 0x102c20f809500ba 0x3d40a78af900de 0x534036803b01ee) (w 0x80c18e403b8f92 0x1cd401d8229063e 0x74c3ab814d0466 0x1f7c33187dd0f92))) (q (q (w 0x1f240e9875706d2 0x634006403b8fa6 0x198c34e80c3073e 0x1d5c01d87df0087) (w 0x195c3e487d303a6 0x188c15783bc8077 0x5bc485847f0a12 0x314067812d025e)) (q (w 0xa94082405d81f6 0x2561b0806f80ba 0x55c04a85510e99 0x1bc439409586c2) (w 0x3662037c361012a 0xbe458489010ba6 0x39444f82e505fe 0x1fdc331805d020a)))) (q (q (q (w 0x2b2426d84eb082a 0x1fd427b87371602 0x55c0a080010fe2 0xec036806f06c2) (w 0x2c04126831880bb 0x1da40a682ef1592 0x38243b68767177e 0x3452037c25f0002)) (q (w 0xac400d8d1303ca 0x159c22c86370572 0x2f425489a506aa 0x1fc43f787f50eb2) (w 0x402e806f04be 0x2b4142405d8076 0x38243b18349069e 0x97c02e87eb1096))) (q (q (w 0x195c021405d8076 0x5cc13181008087 0x227c0ca81c101ca 0x31ec17789ed0452) (w 0x75c36c406f80da 0x704156809582e6 0x8bc01a8319032a 0x31ec17789ed0452)) (q (w 0x1bc0a081570e9a 0x40368863177e 0x10c3fb886b04be 0x3bc35f406f856e) (w 0xc6438280e71bd2 0xbbc100889f006a 0x1da45df876f029a 0x97c0008e090ece))))) (q (q (q (q (w 0x18c0c88004815b 0x1fdc59e803300d6 0xec341806f015a 0x1740e7805d0c0a) (w 0xce04a81c0800b 0xd40ca80e70392 0x27b41178229113e 0x219c3a58c7b05de)) (q (w 0x15f412f8583177e 0x218429f874480bb 0x1b41b0815700ba 0x38240748aa10002) (w 0x70c425405d810a 0xacc019405d80ba 0xc640ca80e70392 0x27b4114889f006a))) (q (q (w 0x2efc0a68c7b05de 0x403688630b02 0x21ac3fb857d04be 0xc6415585648067) (w 0x1d9c2c082ef0e0a 0x18e12f8e09029a 0x10c03181f10239 0x1402e80330d3a)) (q (w 0xa941ac40338076 0xcc3f588e30396 0x1b401d800500ba 0xce2068bc4800b) (w 0xba415f81f5063d 0xcc37e858705e6 0xee56480011602 0x36a02ec1950101)))) (q (q (q (w 0x1ae3ef80638d3e 0xd440ad857b0ead 0xadc35180af0a62 0x1b4281806b085e) (w 0x1d34072824e80d7 0x21cc1778551113e 0x18c2818a7b1002 0x1dbc0ad834a80df)) (q (w 0x382403780b100c6 0xc840d3406b80d6 0x14c4193849f02b6 0x1ac21786a3186e) (w 0x1fda035c0050a06 0x1ac00281b500c6 0x2c443c8102800b 0x1f9c3e782a514f6))) (q (q (w 0x55c2a8873c80d7 0x1f3c41687e7020e 0x1f3c1528aab0ebe 0x1be00287e700da) (w 0xad441780430ebd 0x14037806b0fce 0xee0a6803a800b 0x425783110875)) (q (w 0x10e65982e7016e 0x1c035c8390075 0x1be0038833107a 0x2563368583065d) (w 0xa40f7406f80de 0x1bdc39081e8815b 0x2c8c1fa8de91382 0x159441a814d0a6e))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c05682ab0cd6 0x20e441b806f0c0a 0x10a056c0071066 0x29ec4c281dd1072) (w 0x9ec18f86610fa2 0x159441a4043829a 0x10c15586610cd6 0x2b409f832f0b02)) (q (w 0x90a021c00500de 0x38242a8860d02be 0x19ac29a883d03de 0xb7c335406f80e6) (w 0x160c2c0883d106a 0x10c34a853500de 0x1c643354043800a 0x10e002804300df))) (q (q (w 0x12ba039c7fd0f9d 0x2b9464489d10d8e 0x1cc41040ad856a 0x1602180050fce) (w 0x15c09a82130cbd 0x1b41828097038e 0x614020814e8087 0x10606882db0196)) (q (w 0x182c584871f10a9 0x1bd42e785d30bb2 0x136c56486fd0dfe 0x1d5c11584d90a3e) (w 0x1f5429b83f50082 0x1f4c0a08b010086 0x1f6432b80010752 0x1ce3318605000e)))) (q (q (q (w 0xc6418f82570459 0x1ca06dc0010c0a 0x1f5c00281eb000a 0x3a613381ea80e7) (w 0x1ce03980050fba 0x3d41c48123029d 0x99c3fb40fb81ee 0x1cc3e4412f8fea)) (q (w 0x173c3048b2480e7 0x1d9437a81730a6e 0xaac0d686ff00ae 0x31ec06d8ac90066) (w 0x5045808001000e 0x10c02086050752 0x1720afc6050752 0x306452a822902e6))) (q (q (w 0x16842d18acd10a6 0xea4021815f00bb 0x34020afc06d0c0a 0x5cc48584291462) (w 0x15dc02b85ff06b2 0x21ec0b4811f0556 0xea4036865705de 0x1040af88430ec6)) (q (w 0x195c30283a90086 0x2b2401981ac82bf 0x211442e87671602 0xea4020814102be) (w 0x432b800503d6 0xea2039c60500e6 0x99c42b80438086 0x1c1a0afc1eb0cae))))) (q (q (q (q (w 0x234564851f0f96 0x1db40b483f50952 0x195c1d480410282 0x57c13388610a6e) (w 0x344022408d83d6 0xadc03680fb020a 0x14039808d1096 0x8d410d8080808b)) (q (w 0x30640b980570cbe 0x173c2e986071612 0x1bfc28f84db0dea 0xfd456484a91392) (w 0x50429b87591602 0x1b41d487ed0082 0x1fc432b80070f7a 0x1fdc33186050fde))) (q (q (w 0x2361a98cea80e7 0x4bc3f5800100e5 0x24b2022c005008a 0x7d43b0829501a2) (w 0x31ec06d8ac9035a 0x7bc00387ff1072 0x20d429b808d07ea 0x198c387873f0092)) (q (w 0x5340038833037e 0x19ac00381bf1066 0x1c41b800500da 0x338c5454073808a) (w 0x71c00b8173032a 0xbbc56482290632 0xfd400387ff18f6 0x20d429b88331646)))) (q (q (q (w 0x20dc18480070092 0x1b40a6866b000e 0xadc0df8833000a 0x1c0228073107a) (w 0x141338062808b 0x11400281eb00c7 0x7b416b821c80e7 0x183443d82ab0d82)) (q (w 0x1a7c331873303de 0x153206dc049037e 0x36c33540fb82b6 0xe8206dc0070c0a) (w 0x1a8c11d80af0a4e 0x36c41e82b7085e 0x6fc0368049106a 0x198c39940db800e))) (q (q (w 0x1cc06d8836825f 0x1160028007008a 0x50402b82290625 0x15f403683a9038e) (w 0x9cc04b80850cae 0x140748005008a 0x105c2c1883c80e7 0x25402240db802a)) (q (w 0x160441a409580e6 0x19ac00a841705a2 0x1cc0228005012a 0x195c0028040802b) (w 0xe6a020c015105e 0x6c41a888cd0122 0x5cc07b8b9b067a 0x17fc02b814f1216)))))) (q (q (q (q (q (w 0xbbc43d811f0556 0x10c03683a902d2 0x1f3c32b80410ebe 0x20b42c187e7000a) (w 0x544178015104e 0x104031882e8083 0x99c4174041802a 0x10600a80050082)) (q (w 0x1f3c4118da90fcd 0x10400a80439042 0x15e03680fa808b 0x279a031c005008a) (w 0x6b43e7407382a6 0x54c0be846300e6 0x1fec41487e71046 0x20b42c180411042))) (q (q (w 0x54031875f104e 0x5942a8824280e7 0x25c09a838912ba 0x1b402087e7060a) (w 0x24600a87cf000a 0x1a7c331818103d9 0x974155882f04fe 0x1f3c048881310f6)) (q (w 0x20b402088210fce 0x1403980630ebe 0x36a44104041802a 0x4d4026838880c7) (w 0x20942c08d00809b 0xd440268173012e 0x11421780af064e 0x10415b8015104e)))) (q (q (q (w 0xd82002c00500da 0x5a00ac06d02b2 0x1e9434980b9043e 0x10635086630ee6) (w 0xd9401586f11215 0x102c26d83a30742 0x10410a851f0a32 0x1403683050cae)) (q (w 0x22c013814e8057 0x180c08480a504a2 0xac013c1410376 0x195c00a8041109a) (w 0xae002830500da 0x1d8439f84a9059d 0x1ebc0ac804582c6 0x1ec0158073827e))) (q (q (w 0xae00280650d06 0x1b432b804110c5 0x2fb441b4041860a 0xac42287d70082) (w 0x136c5d4402b800a 0x10e428c86a115d2 0x8ac4d281470fbe 0x842020c7570fa6)) (q (w 0x1aec53d88ed01ce 0xebc37f81e502d6 0x2b2401980ef0a6e 0x1ee580825f0eca) (w 0x10f426d899d0739 0x26944e482b10572 0x1ee580807b06aa 0x42407280b10b99))))) (q (q (q (q (w 0x1a8403d8141020e 0x1ea045c657061e 0x195c187808b004e 0x9e002806d00ba) (w 0x984006849f0539 0x1640f2813d060e 0x14dc15586a10cc6 0x210c1aa884d15d2)) (q (w 0x97c013876301d6 0x194187805d0082 0x195c01582730002 0x9e002801500da) (w 0x2bec59382e50069 0x136c275817b10c6 0x1d9c64b88ed0952 0x21743eb885119e2))) (q (q (w 0x195c00a8027108a 0x1c039802b000a 0x194341802b04e6 0xb2c2ed4007800a) (w 0x1400386a70a6a 0x9e350832c800f 0x71a015c5350bb5 0x2162020c25100ce)) (q (w 0x1662e98863116e 0x1e002800700a1 0xd742e38c9f1309 0x9c09e86230556) (w 0xc1441786a105d6 0x9e00280070f9e 0x261405c8173038d 0x146202ec2ab14d2)))) (q (q (q (w 0x22e40a0849f0472 0x208c036805d066e 0x208441787730d42 0xc1400287cf004e) (w 0x141878083000e 0x2a344174027800e 0x1aea02ec007000a 0x240437f82b103c2)) (q (w 0xcc2318acb00e7 0x27442fe8177028e 0x344c0f2805d0ebe 0x160c3fd882904be) (w 0x9c412853700ca 0x140038823104e 0xc3c04180070f9e 0x140288005000e))) (q (q (w 0x342838b76800f 0x94c3c581cb0306 0x9e32b86a5056e 0x147c2058b710629) (w 0x51c0138d0d0faa 0x307c3ab822b02e6 0x1f4c03687e3038e 0x1c3528253056e)) (q (w 0x25bc1474027800a 0x5c0b9819511da 0xadc12f806d038e 0x1c013803384a6) (w 0x1814187835f000a 0xaa013c005000e 0x1c3528027001e 0xcc003400f800a))))))) (q (q (q (q (q (q (w 0x1e00787cf000a 0x1b400b8239062d 0x140038050801f 0xd4094871c800b) (w 0xbbc63d802903fe 0x1aa003c9ed029a 0x1a7c0cd40278cc2 0x7141b280f88067)) (q (w 0x68c1c0830d00da 0x2494311405d852e 0xc340368bc7059a 0x1ee002806b8702) (w 0x1ec09f80270cd9 0xd32013c07b00de 0x293438a844d0d96 0x22e5078381019a))) (q (q (w 0x2a40ad82bd0a65 0x183434f8cad00d2 0x90412f8d3b0cd6 0xc34045883d0a22) (w 0x15ac0138535000a 0x1418680270116 0x27fc0c481bc804f 0x30c34e8691001a)) (q (w 0x1a4457740698cc6 0x1fdc59e80c3036e 0x2462f486050d06 0x19544f680690fbd) (w 0x17a424d8195053e 0x9c0488005004e 0xaac6594091800a 0x1b2400684bd16d6)))) (q (q (q (w 0x1f442e88e0906fa 0x1a746238d2305ca 0x17a4330866b1066 0x2440138005053e) (w 0x32037c09100de 0xa6c16c80918856 0x1a8c2818c3f0c8e 0x144c39f409589e2)) (q (w 0xa6c11482550d26 0x17a432a842f04fa 0x1bc04a85350d46 0x15ac0028027053e) (w 0x9c14f806f012a 0x1143d74027800a 0x20cc41e8683151a 0x1ec01386610cd6))) (q (q (w 0x1a440d4800c808b 0x19ac037c5e90d4a 0x17a414f89ff14e2 0x1402282530d4a) (w 0xc340454045804e 0x9c022802b8056 0x17dc2394027800a 0x9a40c0826503b6)) (q (w 0x32c35e8185030e 0x1a0c16d80d10f0a 0x1a4400640458caa 0x22e061869d0732) (w 0x9fa04acac90359 0xf140d640a584d2 0x2c0400084a909b2 0x17a404581ea815f))))) (q (q (q (q (w 0x1403d80270caa 0x54c56480ae819b 0x20e441e80450ec2 0x19ac18687e90502) (w 0x33401380050cc2 0x17ea057c0cd027e 0x1a7461f84db008a 0x9c330866b0cc6)) (q (w 0x14057829f019a 0x76c0fe8264808b 0xd042b682a7185e 0x1a0c29c818b012e) (w 0xf601e829f0caa 0x116022802700a1 0x17a414f89ff00dd 0x1d82037c2530d4a))) (q (q (w 0xa0409788e11992 0x1434f8cad0c02 0x19ac0228535004e 0x9e02280cd0ad6) (w 0x2be35189390615 0x14022802b004d 0x9c03d8042804f 0x54464a8afa8057)) (q (w 0x91439e8307082a 0x2084186800f04a2 0x2a343e7875f00f6 0x20b441180050caa) (w 0x9c417802b004e 0x1f9c034882e801f 0x17a4013865500de 0xae002800f053e)))) (q (q (q (w 0x97c01588131041 0x20ba015c0270f9e 0xa7c01587e714e2 0xae0138005001e) (w 0x1401987fd1041 0x9c01582d50f9e 0x1f9a015c027105e 0x3324306403380a2)) (q (w 0x1434f812f080e 0x1ec3e7800f0056 0x20c013882f004e 0x20ba007c027001e) (w 0xac00785e90116 0x10e01380050caa 0x9c41187cf00c6 0xa6c6e9889a808b))) (q (q (w 0x3c4177842b051a 0xf40578b350c82 0x195402284f10d46 0x1f3c0218821053e) (w 0x9c002802b001e 0x3e013802b0066 0x9e134826b18e9 0x289415e82c90a61)) (q (w 0x1f22015c69f0152 0x1443f6403380a2 0x10e555876c807b 0x322c15d80a702c1) (w 0x331448540458cae 0xf8c12480310736 0x2614058817308ca 0xd6c31a806d14f6)))))) (q (q (q (q (q (w 0x1f7c12582c30496 0x4f4311835b0c6a 0x3c2fa80450d66 0x92448581f68063) (w 0x1de422e86d70f2e 0x18e311835b088a 0x694034c4b90019 0x1ee32b815d0186)) (q (w 0x120407281110fbd 0x1ec00784450cae 0x7aa045c00f0062 0x22c00780a780f6) (w 0x1ec3fb408b8062 0x22e045800f0062 0x91405c83070985 0x1dbc0b985fc815f))) (q (q (w 0x3c036801505a6 0x664103800110d6 0x1f7c072889f13b2 0x1114639804510c6) (w 0x8401885f5015e 0x2be007865713e2 0x242c334853b02e1 0x2bc3bc8063008e)) (q (w 0x842fa804508fa 0x2de400784450cae 0x1643484045801e 0x171423e875d06e2) (w 0x1a945bb82b7008e 0x111432b808b04a6 0x166007804500f6 0x1f7c43580070fed)))) (q (q (q (w 0x114037855f00f6 0x3c03d884d001e 0x114053804500b2 0x1ec0d04059801e) (w 0x2de40078059008a 0x1160078021001e 0x132c350815504d9 0x166222866302ba)) (q (w 0x1d8a031c0d7029d 0x1be15a884d1922 0x114281806b0061 0xadc03683ca8063) (w 0x34007803100d7 0xc602285090a0e 0x3cc69f847b01f9 0x1641ad806d0112))) (q (q (w 0x140c00784450496 0x1142848507001a 0x51c3ac40318062 0x1c44184045829a) (w 0x314067872880b3 0x1ee355839680e3 0x2264768e0b14f5 0x1f62045c6ab0365)) (q (w 0x29e2d385a30f82 0x2be180820f0d19 0x1aea05cc0a70399 0x45442240c381ce) (w 0xbc41448330819b 0x35e2e3800c819f 0x32074c06d06c1 0x1aa419d81250026))))) (q (q (q (q (w 0x3ee0b2896881d7 0x3f627e85010925 0x32088c4fb1201 0x1fa08ac4cd0976) (w 0x47e0838103018a 0x4a620e837b064d 0x3a2061c0ed0185 0x140419f40e982b6)) (q (w 0x32097c659070e 0x3f628080fd097e 0x7b203ac2b500e9 0xc340bf8b110356) (w 0xd1457d413d8cc6 0x9b44bf83230c86 0x3ca0a8c6631172 0x2e05a81930016))) (q (q (w 0x17a43c381ab0c4d 0x3132079c6a504a6 0xadc035813306fe 0x18e064806280d7) (w 0x2162064c6a705b9 0x14c0064133808e 0x219c0e64053940a 0x1dbc00f876082ab)) (q (w 0x20fc60287e882bf 0xe44095800c82c3 0x4ae29c82f50216 0x21ac3e080790fe1) (w 0x169c2d187d910de 0x20fc14987e882d3 0x5c603c87e082df 0x5ee23386e1087d)))) (q (q (q (w 0x21020bec1cd0f91 0xc43f0405b80b6 0xc441b417f8fa2 0xc441f418190ca) (w 0xc43f4418390ee 0xc442741878ff2 0x7cc06e41899066 0x20e4018886e81bb)) (q (w 0xacc1a18c9c8317 0x1a62658068831b 0x33643180cd0ecd 0x266a0c8c2fd16c1) (w 0x5bc419419383be 0xc40b8884e8333 0x267a0b8c1830332 0x2dea0cdc2f103a2))) (q (q (w 0xc441a41a1857a 0xc443a41a590b6 0x136c42441a7907a 0xbc44cf86eb032a) (w 0x6ae2b1899a8353 0x20e20d6c0010399 0x3c11b41b183f6 0x14d400f80828367)) (q (w 0x61a0dac4f90332 0x18c42b4417182e2 0x29c3e083770d1a 0x91c41141b785e2) (w 0x213c01088308377 0x1f1c0f341bd8062 0x78c46a812d0c86 0xaf429482c902ba)))))))) (q (q (q (q (q (q (w 0x2a434f802b03f2 0x12c420862111c2 0x6f40d984f9003e 0x1dc401887608057) (w 0x4b600788308097 0xde2061c0c30db1 0x196437280ab089a 0x20fc11d81988157)) (q (w 0x6f641e815d827e 0x26425884fd01f9 0x15cc2e982fa8133 0x267c01a81950146) (w 0x106c1d040fd831a 0x1c2c02741bf86fa 0x3140a7838506d6 0x6540728d650202))) (q (q (w 0x6fc036899f0dc6 0x53a080c15b009f 0x3d407b807f013a 0x1b418d407f823e) (w 0x38c3e4411f853e 0xc340d041bf8fbe 0x4ec4bb41a180da 0x3bc6858af3015e)) (q (w 0x1db4648882d01ce 0x267c3ad86e3006a 0x443987dd05e2 0x63c3fa413b834e) (w 0x6f408f88570276 0x6043ad80cc823f 0x1fbc07188628277 0x47c0e1c13b031f)))) (q (q (q (w 0xe040d4411f837a 0x21143e98189053e 0xc0c10c899a839f 0x94c4268d43016a) (w 0xa7c3e981cf0fd6 0x47c0c488451096 0x40205ac1bd0062 0x1d6c3b0806d061a)) (q (w 0x181434181990fa2 0x29ec0bf4101827e 0x252450c82ab0162 0x3c302883f0d3e) (w 0x20dc09f81011082 0x283c0d040b5816a 0x47e05a813b0203 0x47c0c781010169))) (q (q (w 0xc340d4411f816a 0x211405a87d30702 0x1c020c7c11f0312 0xc340e28b9b068e) (w 0x1fac150806d0702 0x47c0c48845031e 0xce43f740b5816a 0x6f402e88610276)) (q (w 0x1b4027411f816a 0x1d6c3b0815b0d06 0x181441b87d105ea 0x35a027c0b5023e) (w 0x20fc3628cad0152 0x6640278841001e 0x15ea027c0b5106e 0x1d5c2858c1f1b02))))) (q (q (q (q (w 0xecc08140a9861e 0x17b4006838d08f6 0x56c264852b025e 0x1f7c095810b0152) (w 0x196417a80310f9e 0x3f2054c0990a72 0xc405380a905e2 0x2a629c865905ea)) (q (w 0x341a882990ddd 0x23b40b989930ab2 0x2bc0c940d78a72 0x337c295830309b6) (w 0x2dc05f80bd1aba 0x1fdc095810b01ae 0x14e432c82f50002 0x2a404c8083037e))) (q (q (w 0x2d408f8605009e 0xd4051899a815f 0xd5418182b10572 0x38c0b3807f0ede) (w 0x6fc0b48083015e 0x196429c80990152 0x47c30280b505ea 0x13c0e1804f0062)) (q (w 0x28c07381c88107 0x27b419a8035113e 0x19640c580011526 0x5c4302817f0062) (w 0x20c0c082f50a72 0x2d429e811f009e 0x4fc02e8844809f 0x1f7a027c0b5009e)))) (q (q (q (w 0x7c2864083803e 0x1f6c3354099809e 0x264341804f08ce 0x28e233809e8133) (w 0x322054c04f0ffa 0x5ec1c740af82ce 0x2de00f87f6816b 0x13c1c780af009e)) (q (w 0x26409680a9016a 0xcbc027838f0a6a 0x3e204cc04f08ce 0xe042da81c506c6) (w 0x1f44054c30d00da 0x26206bc0a3015f 0x3e606b855f1b52 0x62c003c0070131))) (q (q (w 0x3e606b855f01f2 0x28613a80a104ed 0x276c07ec445021d 0x66c105868d09b6) (w 0xd405380a1055a 0x39403a818d12da 0x11442af8099113e 0x35c178868304be)) (q (w 0x1fc3d7407581f2 0x1a8409e407f82b2 0x210402d86050306 0x61c02380a900da) (w 0x28844ec40d780ea 0x139c40b80f11142 0x71a078c09904be 0x3ce12980f3035e)))))) (q (q (w 0x3c207cc15906cd 0x3c60fd82b90562 0x9d40b980410515 0x3cc07c876f01e2) (w 0x11c036830d0fee 0x97c06b8467003e 0x11442af80990a22 0x5fc04180d780ea)) (q (w 0x1f7c67d808381ae 0x127c03b40d7803e 0x1d64060806308be 0x1fdc3f48c91088a) (w 0x20c03a855f0132 0x6381ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,77078356133923174768345140),(2,17114644692),(3,477437639956815925),(5,42540448223623212003495797875715383349),(6,14631420108),(7,2089172),(8,139103322218702),(9,9445818456959310553295),(10,14429986973),(11,127555161342088),(13,37936842579973),(14,1008885485730717744),(15,16980287575),(16,15101255893),(17,1080954631016841362),(18,16913186868),(19,122607560253492),(20,53330676514871),(21,76473044457659605824733237),(24,2089175),(25,4295409716),(26,34088551882759),(27,314470925970268385673990357028),(28,1139543211977056444),(29,4169441595550878670901),(30,125351036977204),(31,8560127016499953066036),(32,127556302176401),(33,8855139778499468255285),(34,105563586043937),(35,1876181),(36,125908443381812),(37,85770363387932),(38,1044961570743156872),(39,56081536172085),(40,1581108),(41,9335011880181003591815),(42,1122439),(43,15100780596),(44,9371900838335818244189),(45,963839597006733376),(46,15504023767),(47,139653010940109),(48,1122437),(49,127007888769077),(50,16107708528),(51,1187977),(52,139103053717710),(53,1085484622346322055),(54,137),(55,67707778957690430441365557),(56,1144000627015204990),(57,1182062010135729149805757042325336450314321924),(60,139103321989175),(61,139104395731101),(62,125909182636167),(63,106113409204310),(64,96768164659336),(65,127007888228405),(66,1080990367291875392),(67,1080989267780247616),(68,262462633281684492015368372244),(69,9372085532655758090366),(70,4169432590551519764557),(71,64987622063123752157216822),(72,1085491219885859022),(74,153825244086812540558509528630110156226589),(75,15369281588),(76,6845890613),(77,10738630789),(78,106113409286277),(79,1753142),(80,25389656059914327735590918),(81,712758),(82,103366643712052),(83,8523702337),(84,15503909077),(85,9372026980363983921367),(86,144296507045481852357837894738478954160134),(87,127007887900726),(90,139646433230935),(91,117110873972800),(92,69825498464321),(93,132504104517768),(97,262463237744594295481530769412),(99,10000425012),(100,1148541614333370528),(101,139098758209588),(102,126450683084828),(103,532352604456918874331736891445),(104,10537312308),(106,10000310324),(107,127007887908917),(108,14295408692),(109,9335133491665801388117),(110,9445872508951535780004),(111,139102516387892),(112,117107988668468),(113,139103322169537),(116,15101255837),(117,9335137992517187502295),(119,55531041890309),(124,117110941655176),(125,15100723345),(126,1040453574143418518),(128,15503990999),(136,2576128491667399616550149602787372),(137,4685981958661636489263),(138,121510330744989),(139,1139528366354661440),(141,11007057972),(142,1035953271506542656),(144,572019281391788079),(145,11074052148),(146,1153060607929049303),(147,1071984270166999255),(148,16174997711),(150,14228111444),(153,16913178724),(154,127554490237064),(156,32039153918684608174850087),(159,15034138720),(161,69825297047574),(165,15503581351),(167,9798992004),(168,348491518001450540639710856939248138330273),(170,8855009174112422084673),(174,132505513230422),(175,117662039638044),(176,9408803365020653764672),(181,15089819494550180372486),(182,125359158239381),(183,123709420126272),(184,69275675705408),(188,76472675504762084393787460),(190,7084121739737770246198),(191,8456421430),(192,126452293746774),(193,16912466006),(194,12617556020),(195,105561572687936),(196,123153758814294),(197,8456593494),(198,571992890495377453),(200,8523726907),(203,572013781216280623),(204,117654187327552),(206,2150187988282608288812496662601734),(207,11745419399),(209,15503515783),(210,125352782102614),(211,131949851967574),(212,574474001627490926632710365237),(213,4095650118953404391477),(214,69826102698049),(216,1753195),(217,139102583947390),(218,139102582997056),(219,2576138397908276654106627203776556),(220,8265082702908995412124),(221,1035951066644742228),(222,117655261151318),(223,123709487054902),(224,1044931881714614408),(226,15570878660),(227,127555161325704),(229,132506520756360),(230,572015433302425665),(234,76775866352537745550262422),(236,743140671451734045),(237,12483674284),(242,3837386691972967055367),(245,2064436),(249,16175145189),(258,4685941425712012869679),(260,16107044951),(262,123709353992244),(267,8523620411),(272,8560329699923728597126),(273,1085497267937902644),(274,1085493419378925714),(275,132505782591621),(277,954848889419833398),(283,1144053407936053374),(286,16174686383),(287,454910295165779973),(288,117661972037686),(290,12953460909),(297,16174817457),(298,16174686353),(300,67707667889921919063441473),(301,1139528367697166352),(311,1148557006959288372),(312,123709756710964),(321,70126110221336581604704388),(323,103365100077108),(336,14430150849),(337,130857387729111),(340,1022421581635739802),(347,1974505),(352,80273342496881),(354,508960090381475872),(355,139100906020916),(359,508960090381066257),(365,139100905775156),(368,123159665344608),(369,2028404386586269387376828478578694),(374,262473513872351470606270898180),(386,1908965),(390,1908967),(403,16174940358),(404,596757224898214188945348034656),(408,64985297399527713069129790),(409,64984448786244979776741429),(410,508942496181952557),(412,16175079617),(426,382838957366747165),(427,572010484694515741),(438,1008911880117469332),(439,1026937276964839556),(442,14295908485),(452,1044961568394117254),(453,1144000075715584033),(455,15033172055),(457,4685981958661636341798),(468,131955825049652),(471,15053020595190753755202),(476,963886877013344311),(484,53332622811168),(499,1139532216055480416),(503,2576128492272010140842450311618589),(505,118211393126535),(506,3837386691975785865248),(534,139102516387973),(538,9335137992517052792977),(543,1144038014773264510),(544,138553902006377),(545,51682885427219),(557,16107044928),(567,77380144848943670346776751),(568,1130521714037350462),(578,123709488226454),(586,1044962121102794887),(603,138554573111401),(611,572019281996062765),(634,4169459613798752854093),(656,9335178524913900683425),(657,9335178533710866424028),(666,15100207189),(672,2576128488644162635727151382691858),(680,62126769496081),(681,1143967637505220663),(682,572017630178107414),(683,1139540462795194525),(685,139103523487844),(693,1013427578131185728),(699,1008924524165496928),(724,172882219891462711664189336323312667017269),(725,91813382119477),(730,127008023158919),(766,262463237633904823839481896966),(767,12617670708),(783,139101174472756),(794,118211795779636),(802,1153060604707446836),(815,139100905914420),(816,712789),(821,16913187028),(834,124807187562548),(835,124805576818740),(843,1153061708313116862),(860,14363033654),(861,1787965337157812228),(862,139099228053556),(863,1823994134176776196),(868,1139528367697264668),(871,17614360195764928077464281604348329988),(872,141303419248704),(878,1819512527466643500),(880,139652271947863),(881,571992890495377430),(884,1144040764491153513),(895,14610298737421724516418),(902,120410818715796),(907,76774648804329548205760565),(908,1139528367697559616),(914,123704789999668),(917,144297005627753963531376748892962293170180),(918,1148557007965921332),(924,10738507828),(931,8855446084306689687696),(938,887312490618208308),(941,69823350874141),(942,119861197504711),(954,1139534415213010996),(956,118211795263540),(959,120960709206068),(961,135802303709236),(962,139100167577652),(964,14905446626656480772125),(966,1040453574143418566),(983,963876433867817046),(993,1044961022799028276),(994,117110606282804),(1010,117110606028852),(1022,47833118335029),(1059,4685981958661636407358),(1085,35738154885149),(1087,131956831232054),(1091,702631365220679733),(1110,8892344073304957108278),(1129,127008023134358),(1133,122060220317831),(1137,1035953273654026336),(1157,118210855846020),(1161,106113409400968),(1166,981897982155915292),(1168,572019281996005438),(1170,127557107761288),(1177,963858837386477632),(1202,117111746961556),(1211,69823350833184),(1212,69825498456112),(1218,32989040255012),(1226,382843355278901268),(1229,34088551882790),(1231,571992890495377446),(1234,436895898602479645),(1235,69822679785510),(1238,120960574849181),(1244,554002134774620228),(1247,572008834085085206),(1252,436900846605959197),(1256,454892702778236933),(1261,139652338819167),(1267,436899197472735261),(1268,144296839433669864773165352837227412168722),(1270,35737819324454),(1291,314470321470415540720478142508),(1299,9445818456958974943392),(1301,139104395993245),(1340,69824827285557),(1341,32989040254996),(1342,69823350931488),(1344,15503909011),(1354,508942496181780497),(1376,69825498669118),(1384,53332421550148),(1385,572010485097168925),(1391,69826371133495),(1392,83017289097266),(1394,436884902144081949),(1418,127008492937426),(1442,468430992873545735),(1453,8560316187477793742984),(1457,122060220457095),(1465,981902380337037398),(1485,8560316187477793636484),(1486,72544109475047531231707272),(1489,8560316187478465282246),(1494,1040453574142902404),(1498,1144046262788169902),(1503,463906499438460975),(1522,572019281996005441),(1525,572019281996030017),(1537,51682885550135),(1551,702608274738290709),(1590,1108003719927685270),(1597,53330676473904),(1599,9335137996365948010660),(1606,123709488226439),(1607,139102516822173),(1608,139102651064477),(1611,53332622876701),(1631,139102516387987),(1632,103912372183069),(1642,1139534415213011092),(1647,9335047902374241239068),(1650,454899300049502253),(1661,8523538487),(1670,126459138875446),(1672,628947897160025248592247275670),(1673,4169432591651031146543),(1681,9445872508952140120269),(1693,382841706011574301),(1697,1157564208629153856),(1710,123705863176220),(1714,87971467542661),(1721,119860593524790),(1722,572008833883758630),(1723,752170963067977783),(1738,69826370871355),(1745,32040297616812779986280454),(1747,69824827367479),(1753,1157564199972110390),(1780,14905446628856040955950),(1796,382841706145816605),(1827,1080989269927731296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720462 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x94c355800b038d 0x35d42ee819c8017 0x2b7c10b8037006a 0x1942c289db0606) (w 0x20d441c883f0016 0x11c054806d061a 0x157c04c800100c6 0x2bc06b80830d06)) (q (w 0x73411b400b81ae 0x433581b10e32 0x2c2af8099001e 0x21bc00387f8806f) (w 0x1e2af800b001e 0x2c5407284db0285 0x2e8c113844b11a6 0x1740368b9b124a))) (q (q (w 0x2c01b830d0702 0x85c2d44063800e 0x1fb4568830309da 0x6a43f387f10fea) (w 0x1c03183810002 0xc341c081c506a2 0x157c04c803700ba 0x154c42040078016)) (q (w 0x157c04c800f1062 0x6544d340378016 0xda031c253002e 0x68c09a407599f6) (w 0x31413c82c102e6 0x97c07f8d650162 0xc3401b806300ca 0x96a03bc00700da)))) (q (q (q (w 0x9e416781730082 0x19412f80bd0952 0x1b4186803700c6 0x19ac003855f0132) (w 0x10600580751042 0x1dc07284ed0285 0x19ac02086c902b2 0x2c2af8099006e)) (q (w 0x4641544037800e 0x2e740ed81270776 0x94c122832b176a 0x4d40e3814b064a) (w 0x424017809d02c6 0x2d6c5d181c51736 0xc345408381124a 0x1c01b805d00da))) (q (q (w 0x3c2af80990a22 0x2c35c40078016 0x40be402f800e 0x8ac60f8458806f) (w 0x7141a88037013a 0xe045cd87cf02fe 0x1f6402e806d061a 0x2c003802f08ce)) (q (w 0x1fda003c55f0132 0x218a005c01f0ffa 0x139c601402f800e 0xbe00f802e806f) (w 0x4fc0b380c90169 0xf244f440418016 0xdc0a3844313ce 0x6c4099876f09ce))))) (q (q (q (q (w 0x2c07c802f0082 0x2e036825f003e 0x97c67280010159 0xc641558178805f) (w 0xd440a682ef0c7a 0x133c64789ad0872 0x20fc015802f02be 0x79441c84510fd2)) (q (w 0x11c0d285810a6e 0x1c005818104be 0xb942d580808057 0x174c30a86970452) (w 0x138403984f50b66 0x127c28d82c509b6 0x105441f86a102a2 0x17f439f817302ee))) (q (q (w 0x24cc0b3816313a2 0x1d843028d130282 0xc3c03f805b0f5e 0x160429b81e50056) (w 0x210441c8181034a 0x97c023806d0016 0x2e04f80070002 0xae0058a79013d)) (q (w 0x1aa017c8390359 0x20f40a78b73083a 0x259465f8c8f0e1a 0x57c2ea80d3085a) (w 0x16043ad818d036e 0x20dc005825f032e 0xac41f8047106a 0x5dc0614037800e)))) (q (q (q (w 0x17f44e882170286 0x66407c876113b6 0x65c0f280370fd2 0x1b441a85810a6e) (w 0x1a0c000825f008e 0x1c41b88390016 0x4fa005c09f0056 0x20c421f87e10aa6)) (q (w 0xae003800b000a 0xae0158cfb013d 0x14015802f1081 0x6da017c0070016) (w 0xbc0ae883d0baa 0x20dc12f8197031a 0xac00380051082 0x2b7c0ae402f8016))) (q (q (w 0x267c01780db0ac6 0x210433588371042 0x1c00580050056 0x1ec364402f813e) (w 0x13b4490883d07de 0x1442080010606 0x1c41b88391042 0xbc0cc866b0e32)) (q (w 0x1604f800b0056 0x1b3c1768b450d7d 0xc7c17381dd0dba 0x12c0a98ae50166) (w 0x21bc00081831922 0x64432825f177e 0x61c38b898514f6 0x5fc0038031088a)))))) (q (q (q (q (q (w 0x60a005c00508ce 0x2c4005818919aa 0x11140c3871714f6 0x14018846702fe) (w 0x1bfc0ba86ba8017 0x177c50b80e70bfa 0x50c56983c9006a 0xc0c2768adf042e)) (q (w 0x1fdc6488759008a 0x1fc43e4825f032e 0x1c00280010fde 0x2c00080b90016) (w 0xae01087ea8033 0xd4050802100dd 0x97c178875b0dc6 0x221a010c00508a2))) (q (q (w 0xac01087df1922 0x2e00580050032 0x265200cc0a70359 0x70400d80bf02e6) (w 0x39c6f482b70d7e 0xc640d38229032a 0x5344f6828d006a 0x4177803b18f6)) (q (w 0x2efc437806d08ce 0x14018886504be 0x64418817f000e 0x2c002803108ce) (w 0xebc0a083c88043 0x394058816b0206 0x2b041f785df0112 0x2b7c10b828d006a)))) (q (q (q (w 0x1fc4000830309da 0x97c102800b0fce 0x843e487ef0ff2 0x8600380050062) (w 0x359419380c51215 0x21cc0ad842f0206 0x20b2015c0050ede 0x215a017c75f1456)) (q (w 0x37a403e86bf047e 0x2c40628a7b029e 0x56c51581031aca 0x247201bc25f0002) (w 0x1aa415b81251a46 0x213201bc0370086 0xbc411403b8056 0x8a412a801c805f))) (q (q (w 0x7642582b70382 0x5cc00e8485006d 0x174c01d802f0a82 0x2c03681b7019e) (w 0x8140c6875b014e 0x119c010804f04be 0x65407282f1006a 0x1437180e7133e)) (q (w 0x14cc00988ac805f 0x1f4c3ee8db3024a 0x14ac2058112806f 0xcd46ca84db0272) (w 0x17545f288470726 0x1d5c264815b006e 0x29c027875b05ee 0x1f7c00287d308ce))))) (q (q (q (q (w 0x14ca017c021005e 0x357466f8a270122 0x1fb201bc7eb024a 0x5cc06e86bf01de) (w 0xd542fe82ab0f12 0x1fd407386d1006e 0xc0c199828d006a 0x1fac3fb87f10002)) (q (w 0x119c027825f040a 0xbc3f387c9000a 0x1afa017c0210016 0x1f46f481a5047e) (w 0x40c058807114f6 0x61c018886f0002 0x56c233817f04be 0xa3401a80e501ce))) (q (q (w 0x13c12f8bbf05de 0x2c4188e090096 0x6240bf8031030e 0x14233802f0042) (w 0xac07a82248017 0x1c4268441096e 0x119c005804f0b06 0xaac1714021800a)) (q (w 0x155c0c686e3006a 0x212c2dd81cb0652 0x1c00088e30ec6 0x1604178825f0afa) (w 0x14233804f0b06 0x3a4002402b80da 0x4943ae8326805f 0x1d94354842f0396)))) (q (q (q (w 0x84015802f0eda 0x13c2c1858100da 0x6400284670016 0x1f640d640218eb6) (w 0x1f4c6d981248057 0x72c0948d730056 0x343443f858300da 0x1c01087d70fbe)) (q (w 0x2b7a010c00b000a 0x1c3f783030356 0x1fac6a181248057 0x4a40e5800d0056) (w 0x1fdc08e808500da 0x1400380210f92 0xaac01440218016 0x16ec69d804b0aae))) (q (q (w 0x97c00284670306 0x60c00880ea8053 0x34014818909fa 0x69c41881cb0252) (w 0x1ba42c1804700da 0x84432817f030e 0xc423380070016 0x65405d400b800a)) (q (w 0xc0c199899b08b6 0x860368005061e 0x1d9a014c2a10009 0xa3464b80e51226) (w 0xa418184ed104e 0x1c12f806d0042 0x35dc00b402b8016 0xc3c2c1845b04a6))))))) (q (q (q (q (q (q (w 0x13b4181806d0afa 0x5600a8004802f 0x1d9c0148c97104d 0x5400384ed002e) (w 0x1caa00bc00b0056 0x116431b801b078e 0x2f44d2851f09d6 0x97c4188059192e)) (q (w 0x1c018886f10ca 0xa400284670096 0x5c00580150716 0x60a00dc0050062) (w 0x6c2c181a70116 0x119c003801710ca 0x5e00580050062 0x142338021009d))) (q (q (w 0x1d8c071876e8037 0x71c0ec81ba8043 0x15f4003806d0672 0x13c2c1845b04a6) (w 0x84187800508ce 0x5c4002801b002a 0xc3c0028467002e 0xdd404740078016)) (q (w 0x13b44e487cf088a 0x1b400a8757028e 0xc400387e10016 0x6fc3e94015800a) (w 0x2c1878007002a 0xa8c1b74005800a 0x75402f840507e6 0x2407b85b5175a)))) (q (q (q (w 0xcc2003c3810cb2 0x1754178855501ca 0x2e00280488013 0x8f401f80c7029d) (w 0x1a1c32f82c7005a 0x16ec63f82230d0a 0x5600281f3012e 0x5e0a780610711)) (q (w 0x6e002801503d5 0x76a010c0930e8d 0x19140cf865f014a 0x1402a81c7026a) (w 0x4d40a5865e8053 0x53c00b8061030a 0xa6002811b0052 0x2d8c1d089250041))) (q (q (w 0x5c0e38135009a 0x174182806d0752 0x8600280970236 0x82015c00503d5) (w 0xb6005801b0a22 0x2a043e18007029d 0xbe00285950a72 0xd600280510fd1)) (q (w 0x11c33583050051 0x1ac4002809708ce 0xc3c01685110036 0x1f9a014c047001e) (w 0x1402380510cc2 0x8a014c029005a 0x8e00286bd01a2 0xb6023801b1059))))) (q (q (q (q (w 0x31a01bc005050d 0x1406a403b800a 0x10600280e0807f 0xb6a021c0050c3d) (w 0x1431a4049800a 0x13e002865e809b 0x1ce202cc0050e59 0x143aa405d800a)) (q (w 0x186002877880bf 0x1e0a031c0050efd 0x1435e4065800a 0x1be00280ca80d7) (w 0x1f12038c00501bd 0x143f24073800a 0x1de00283a880eb 0x832012c0050049))) (q (q (w 0x14001407b800a 0x1fe00287748007 0x342040c00504e1 0x1406c4083800a) (w 0x2260028724810b 0x25a045c0050f09 0x14028408f800a 0x246002826e80a3)) (q (w 0x48a049c0050bfd 0x1408d4097800a 0x27600281848133 0xf202bc00500ad) (w 0x14019403d800a 0x1600280268067 0x264182807d002d 0x544258017811e)))) (q (q (q (w 0xac2af80290016 0xba00ac02d0cc2 0x2114425813f001e 0x9e00a8029008e) (w 0x3c29a80ab1079 0x54013801b10c2 0x8200ac047005a 0xb8200dc0150c0a)) (q (w 0x6e023801b0052 0x181400bc0ab002e 0x6c3418021802a 0xb62c18008804f) (w 0x129421e810d091d 0xee2017c65d09e6 0x14d4005407d808e 0x6e013801b00fa))) (q (q (w 0x1814023800f002d 0xa40c4800b002a 0x6c09686610036 0xe3c0c4400b808e) (w 0x1f4c0078020802b 0x904023800b0052 0x2e0058029008e 0x1a200bc1b30cd5)) (q (w 0x6e01580630252 0x400d81550fe9 0x1fa441c81cc8037 0xf9a00dc0010036) (w 0x212c031802b0252 0x1f9a00dc01b1066 0x400d882904b2 0x3d4030814e8037)))))) (q (q (q (q (q (w 0x86042836d01ee 0x40c636813100c9 0x53c098809a804f 0x9c07b80f500be) (w 0x18c0428445022a 0x3f2010c021009a 0x18c22286591a22 0x8c40768da2804f)) (q (w 0x85c5f58d750242 0xbc427689790286 0x8441487cf0053 0x20e401440218036) (w 0x8600d80210fa2 0xe1c4df84db0f19 0xac01383e701ca 0x1a0c0318009108a))) (q (q (w 0x20cc00586051c8e 0x6c01087d31046 0x146c30389b88043 0x13b456f83030d16) (w 0x324400587ed008a 0xd44031849f0056 0x21c3f587c9009a 0x1f9c3f4800b0c0a)) (q (w 0x20ca00dc01b0042 0x24c1414021839a 0x9e005806d013a 0x242c5ad4029856e) (w 0x1b4082803b007e 0x7201dc00b056e 0x15dc1488097032a 0x212c036803b01ca)))) (q (q (q (w 0x643e982f108a2 0x8840e3401d8036 0x25dc003830d0452 0x1dc0048141108a) (w 0x15443a080670d06 0x1f4c00586051c8e 0x71a003c01d0032 0x1ac01540198372)) (q (w 0x3dc07a814f012e 0x76041806d020a 0x1d643f5804506ad 0x1e00d8007003a) (w 0x1fa43ff88390041 0x25c01b4007800e 0x1a00dc14f0082 0x1d400d400780a2))) (q (q (w 0x7667d80068037 0x1e00e80a3000d 0x216200ec01f0055 0x92010c00b0ab6) (w 0x1409b4037803e 0x1bc0ad802301d6 0x1324024808b0106 0x34646814e800b)) (q (w 0x49401c809d0126 0x4421a40238d52 0x5040a48a270e5e 0x8c155887b0632) (w 0x236a01cc0050d52 0x15423881070a42 0x274049814f01ee 0xe43b6887b0556))))) (q (q (q (q (w 0xac003800505e2 0xee0038511037a 0x140118cc10ead 0x6f401d87dd000e) (w 0xee00385110056 0x4433b842108dd 0x148a008c04f0d52 0x3434585c10cb6)) (q (w 0x44075801309b6 0x494011804f047a 0x1b440df8303000e 0x1443fa80070056) (w 0x32008c03b006a 0x369c008400d86fa 0xaa009c0110146 0x4c2338051022e))) (q (q (w 0x1ec00640138022 0x902006c42f064e 0x119c2888da7003a 0x204006401d800e) (w 0x14400e856b023a 0x4423380070026 0x6d4012400d8016 0x1d62009c4670a22)) (q (w 0x1443f8401d80a2 0x3410480108047 0x4602b8006801b 0x161400481010199) (w 0x443b287610eae 0x2c00680070a22 0x3401688348023 0x39407d402d8016)))) (q (q (q (w 0x2a5400485550e7e 0x342bf85d5000e 0x26016814505ee 0x4040b28a950e89) (w 0x34302800700ee 0x24c24a814e805b 0x1cfc15580890862 0x20dc54a8a7d061a)) (q (w 0x1c17b800d005a 0x2a540b28734805b 0xb400487d100ee 0xbdc0068605000e) (w 0x442004c011028a 0x131c4908191011a 0x16142ea85371a26 0x1fba006c303001a))) (q (q (w 0x74017800d0202 0x1e403f80050fce 0xac0118001000e 0x5bc019800b007a) (w 0x33ec002c009000e 0x160028467013e 0x2c42d80310041 0x2b840824007800a)) (q (w 0x154042807304ba 0xaac002801b02fe 0x5fc02582ef10f6 0xac00f800500e2) (w 0xc6415580288013 0x69c01c8015029a 0x5fc17780170056 0x14004812d0cc2)))))))) (q (q (q (q (w 0x12c1fa8094801b 0x5040b28157002a 0x1d3c03b80050316 0x343028551011a) (w 0x3c00b85370002 0x1604096866102fe 0x60028009000e 0x443280a90259)) (q (w 0x62003c0051082 0x9c04b805d0092 0xc341c083a11736 0x1144005810100da) (w 0x4432830f000e 0x1443b80051082 0x1984370812c8003 0x3a000c0050002))) (q (q (w 0x1fe2000c0010012 0x1e002800100a2 0x1c018803700b5 0x260028001025a) (w 0x4b400080b70fd1 0x3600280070062 0x5b416780530e7d 0x164025801b093e)) (q (w 0x58402180030122 0xc43028001004a 0x4b4002800b000e 0xdc002800d0012) (w 0x1409680070062 0xc00280148007 0x140098198800b 0x1c01880030002)))) (w 0x4228800e8003 0xe 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h60 h62 h64 h76 h79 h81 h91 h92 h100 h108 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720462 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1131 21),(R u101 Z1996 101),Z2856⟩,⟨(R Z323 u5 5),(R (R Z1337 u92 92) u122 122),(R Z2219 u108 108),(R Z3210 u122 122)⟩,⟨(R (R u76 Z613 76) u108 108),Z1571,Z2413,Z3666⟩,⟨Z920,(R u100 Z1799 100),(R u60 Z2649 60),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1169 85),Z2045,Z2901⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),Z2330,Z3294⟩,⟨Z671,Z1634,Z2465,Z3825⟩,⟨Z969,(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2710 21) 37),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨(R Z480 u12 12),Z1529,Z2367,Z3327⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),Z2557,Z3909⟩,⟨Z1038,(R u101 Z1901 101),Z2793,Z4045⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4150,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u57 Z1242 57),(R (R Z2167 u108 108) u122 122),(R Z3129 u62 62)⟩,⟨Z505,Z1550,(R u15 Z2386 15),Z3545⟩,⟨Z819,(R u100 Z1752 100),Z2600,Z3951⟩,⟨(R u21 Z1080 21),(R u101 Z1939 101),Z2824,(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1141 21),(R u101 Z2000 101),Z2863⟩,⟨(R (R Z350 u69 69) u79 79),Z1355,Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1588,Z2425,Z3690⟩,⟨Z925,Z1809,Z2674,Z4009⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R u100 Z2050 100),Z2908⟩,⟨(R u65 Z443 65),Z1496,Z2342,Z3304⟩,⟨Z700,Z1642,(R Z2482 u108 108),Z3870⟩,⟨(R (R Z984 u81 81) u91 91),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),(R (R Z4032 u20 20) u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨(R u76 Z489 76),Z1536,Z2371,Z3446⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3913⟩,⟨(R u21 Z1046 21),(R u37 Z1907 37),Z2797,(R Z4050 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4155,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u121 Z1268 121),Z2188,(R u121 Z3143 121)⟩,⟨(R u15 Z525 15),(R u15 Z1556 15),Z2390,Z3613⟩,⟨(R Z827 u79 79),Z1756,(R (R Z2615 u59 59) u179 179),Z3955⟩,⟨(R u85 Z1103 85),Z1958,Z2837,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1154 u151 151),Z2025,(R (R Z2881 u64 64) u184 184)⟩,⟨Z388,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3258⟩,⟨Z651,Z1608,Z2435,Z3756⟩,⟨(R Z932 u81 81),(R u100 Z1845 100),Z2680,(R (R Z4018 u20 20) u91 91)⟩⟩,⟨⟨⟨Z87,Z4123,Z87,Z87⟩,Z1197,(R u100 Z2055 100),(R u57 Z2923 57)⟩,⟨Z459,Z1506,(R Z2354 u62 62),(R Z3315 u124 124)⟩,⟨Z713,Z1652,(R Z2486 u108 108),(R Z3900 u20 20)⟩,⟨Z1019,(R u101 Z1889 101),Z2753,Z4036⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4141,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1225,Z2117,(R u121 Z2944 121)⟩,⟨(R u76 Z497 76),Z1540,Z2375,Z3505⟩,⟨Z792,Z1712,Z2579,Z3941⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),Z2804,(R Z4055 u91 91)⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3198⟩,⟨(R u15 Z531 15),Z1560,(R u15 Z2395 15),Z3641⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2641,Z3960⟩,⟨(R u85 Z1107 85),(R u37 Z1969 37),Z2841,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4099 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R Z2034 u36 36),Z2887⟩,⟨Z402,(R u21 Z1456 21),(R u101 Z2320 101),Z3262⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨Z956,(R (R u100 Z1865 100) u108 108),(R u100 Z2689 100),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,Z2064,(R u57 Z2927 57)⟩,⟨Z476,Z1517,Z2361,Z3319⟩,⟨Z723,Z1656,(R u121 Z2516 121),Z3904⟩,⟨Z1028,(R u101 Z1894 101),(R Z2778 u62 62),Z4041⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4146 u62 62),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1231,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u76 Z501 76),Z1544,Z2381,Z3521⟩,⟨(R u76 Z815 76),(R Z1735 u36 36),(R Z2591 u122 122),Z3946⟩,⟨(R u85 Z1073 85),(R u101 Z1935 101),Z2813,(R Z4059 u91 91)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2211,(R Z3205 u122 122)⟩,⟨(R (R Z564 u79 79) u91 91),(R u15 Z1565 15),(R u15 Z2401 15),Z3651⟩,⟨Z902,(R Z1788 u36 36),Z2645,Z3987⟩,⟨(R u85 Z1111 85),(R u101 Z1986 101),Z2851,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1132 21),(R u101 Z1997 101),Z2858⟩,⟨Z333,(R (R Z1338 u92 92) u122 122),(R Z2220 u108 108),Z3211⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u15 Z1572 15),Z2414,Z3668⟩,⟨Z922,(R u100 Z1800 100),(R u60 Z2652 60),Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),Z2046,Z2905⟩,⟨(R Z429 u137 137),(R u85 Z1488 85),Z2333,Z3298⟩,⟨Z681,Z1635,Z2471,Z3854⟩,⟨Z972,(R (R u100 Z1870 100) u108 108),(R u37 (R u21 Z2716 21) 37),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4133,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1218,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨(R Z481 u12 12),Z1530,Z2368,Z3328⟩,⟨(R u15 Z779 15),(R u37 (R u1 Z1672 1) 37),Z2560,Z3910⟩,⟨(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),Z2794,Z4046⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4152 u62 62),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u57 Z1245 57),(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨Z510,Z1551,Z2387,Z3546⟩,⟨(R u76 Z820 76),(R u100 Z1753 100),Z2601,Z3952⟩,⟨(R u21 Z1081 21),(R u101 Z1940 101),Z2826,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),Z2011,Z2869⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z618,(R (R Z1600 u79 79) u91 91),(R Z2430 u79 79),Z3742⟩,⟨Z927,Z1810,(R u100 Z2676 100),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1190,Z2051,Z2909⟩,⟨(R u65 Z446 65),Z1500,Z2344,Z3305⟩,⟨Z705,Z1646,(R Z2483 u108 108),Z3871⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101),(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨Z491,Z1537,Z2372,Z3488⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2566 u58 58) u178 178),Z3914⟩,⟨(R u21 Z1052 21),(R u37 Z1908 37),Z2799,(R Z4051 u91 91)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4158 u62 62),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z528,Z1557,(R u15 Z2391 15),Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R (R Z2616 u59 59) u179 179),Z3956⟩,⟨(R u85 Z1104 85),(R u37 Z1959 37),Z2838,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1156 85),Z2026,(R (R Z2884 u64 64) u184 184)⟩,⟨Z399,Z1447,(R u101 Z2311 101),Z3259⟩,⟨Z654,Z1614,Z2437,Z3800⟩,⟨(R Z934 u81 81),(R u100 Z1851 100),(R u100 Z2683 100),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,Z1202,(R u100 Z2056 100),(R u57 Z2924 57)⟩,⟨Z465,Z1511,Z2356,(R Z3316 u124 124)⟩,⟨Z715,(R Z1653 u92 92),(R Z2487 u108 108),Z3901⟩,⟨Z1021,(R u101 Z1890 101),Z2765,Z4037⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4142,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1226,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u76 Z498 76),Z1541,Z2377,Z3506⟩,⟨Z793,Z1729,Z2586,(R Z3943 u20 20)⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),Z2806,(R Z4056 u91 91)⟩⟩,⟨⟨⟨Z288,(R Z4163 u62 62),Z288,Z288⟩,Z1305,(R (R Z2196 u59 59) u171 171),Z3199⟩,⟨Z532,(R u15 Z1561 15),(R u15 Z2398 15),Z3644⟩,⟨Z883,Z1782,Z2642,(R Z3981 u20 20)⟩,⟨(R u85 Z1108 85),(R u37 Z1970 37),Z2842,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4100 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u100 Z2042 100),Z2888⟩,⟨Z403,(R u85 Z1475 85),(R u101 Z2322 101),Z3263⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1630 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3820⟩,⟨(R Z957 u20 20),(R (R u100 Z1866 100) u108 108),(R u100 Z2692 100),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨Z477,(R Z1524 u62 62),Z2362,Z3321⟩,⟨(R u15 Z731 15),(R Z1657 u92 92),(R Z2537 u81 81),Z3905⟩,⟨Z1031,(R u101 Z1895 101),Z2790,Z4042⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4147,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1232,Z2161,Z3105⟩,⟨Z502,Z1545,Z2382,Z3522⟩,⟨(R u76 Z816 76),(R u100 Z1749 100),(R Z2592 u122 122),Z3947⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),Z2814,(R Z4060 u91 91)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2214,(R Z3206 u122 122)⟩,⟨(R u76 Z592 76),Z1566,(R u15 Z2402 15),Z3661⟩,⟨Z903,(R u100 Z1796 100),Z2646,Z3989⟩,⟨(R u85 Z1112 85),(R u101 Z1987 101),Z2852,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z2859⟩,⟨Z336,(R Z1339 u122 122),(R Z2221 u108 108),Z3226⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u15 Z1573 15),Z2416,Z3670⟩,⟨Z923,(R u100 Z1801 100),(R u60 Z2658 60),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1171 85),(R u100 Z2048 100),Z2906⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),Z2336,Z3299⟩,⟨Z698,Z1640,Z2476,Z3866⟩,⟨Z981,(R u37 Z1876 37),(R u37 (R u21 Z2719 21) 37),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨(R u76 Z486 76),Z1532,Z2369,Z3384⟩,⟨(R u15 Z780 15),(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3911⟩,⟨(R Z1040 u92 92),Z1905,Z2795,(R Z4048 u62 62)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4153,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1248 57),(R (R Z2169 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨Z512,Z1553,Z2388,Z3551⟩,⟨(R u76 Z821 76),(R u100 Z1754 100),Z2610,Z3953⟩,⟨(R u21 Z1083 21),(R u101 Z1941 101),Z2829,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1143 21),Z2019,Z2875⟩,⟨Z353,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z622 15),(R (R Z1605 u79 79) u91 91),(R Z2432 u79 79),Z3746⟩,⟨Z929,Z1811,Z2677,Z4015⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1191,Z2052,Z2910⟩,⟨(R u65 Z449 65),Z1501,Z2347,Z3306⟩,⟨Z709,Z1647,(R Z2484 u108 108),Z3872⟩,⟨Z1016,(R u37 Z1882 37),(R u101 (R u85 Z2745 85) 101),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4139 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1223,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨Z495,Z1538,Z2373,Z3500⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),(R Z3916 u62 62)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z2802,(R Z4052 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4159 u62 62),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u121 Z1280 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u15 Z529 15),Z1558,(R u15 Z2392 15),Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R (R Z2618 u59 59) u179 179),Z3957⟩,⟨(R u85 Z1105 85),(R u37 Z1960 37),Z2839,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4095,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1157 85),Z2031,(R (R Z2885 u64 64) u184 184)⟩,⟨Z400,(R u21 Z1449 21),(R u101 Z2313 101),Z3260⟩,⟨Z663,(R (R Z1627 u28 28) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨Z936,(R u100 Z1856 100),(R u100 Z2685 100),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1203 u20 20),Z2057,(R u57 Z2925 57)⟩,⟨Z466,Z1512,Z2358,Z3317⟩,⟨Z719,(R Z1654 u92 92),Z2488,(R Z3902 u91 91)⟩,⟨Z1022,(R u101 Z1891 101),Z2766,Z4039⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4143,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1227,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u76 Z499 76),Z1542,Z2378,Z3517⟩,⟨Z797,Z1732,(R Z2588 u122 122),Z3944⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),Z2811,(R Z4057 u91 91)⟩⟩,⟨⟨⟨Z291,Z4164,Z291,Z291⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2207,Z3200⟩,⟨(R u76 Z542 76),Z1562,Z2399,Z3645⟩,⟨Z900,Z1785,Z2643,Z3983⟩,⟨(R u85 Z1109 85),(R u37 Z1972 37),Z2849,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u100 Z2043 100),Z2894⟩,⟨Z404,(R u85 Z1481 85),Z2325,Z3292⟩,⟨(R Z669 u69 69),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3821⟩,⟨(R Z959 u20 20),(R u100 Z1867 100),(R Z2695 u124 124),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4129,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1215,(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z478,(R Z1525 u62 62),Z2365,Z3322⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1658 u92 92),Z2541,Z3907⟩,⟨(R Z1036 u92 92),(R u101 Z1896 101),Z2791,Z4043⟩⟩,⟨⟨⟨Z179,Z4148,Z179,Z179⟩,Z1235,(R (R Z2164 u108 108) u122 122),(R u57 Z3117 57)⟩,⟨Z503,Z1546,Z2383,Z3524⟩,⟨Z817,(R u100 Z1750 100),(R Z2593 u122 122),Z3948⟩,⟨(R u21 Z1077 21),(R u101 Z1937 101),Z2815,(R Z4061 u91 91)⟩⟩,⟨⟨Z300,Z1331,(R Z2217 u108 108),(R Z3207 u122 122)⟩,⟨(R u76 Z602 76),(R u15 Z1569 15),Z2409,Z3663⟩,⟨(R Z904 u20 20),(R u100 Z1797 100),Z2647,Z3990⟩,⟨Z1129,(R u101 Z1988 101),Z2853,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),(R u101 Z1999 101),Z2862⟩,⟨(R (R Z348 u69 69) u79 79),(R (R Z1340 u92 92) u122 122),Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1583,Z2420,Z3689⟩,⟨Z924,Z1808,(R (R Z2670 u20 20) u36 36),Z4006⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4117,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1180,(R u100 Z2049 100),Z2907⟩,⟨(R u65 Z437 65),(R u85 Z1493 85),Z2340,Z3300⟩,⟨Z699,Z1641,Z2477,Z3868⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1878 37),(R u37 (R u21 Z2720 21) 37),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨(R u76 Z488 76),Z1533,Z2370,Z3412⟩,⟨(R u15 Z781 15),(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3912⟩,⟨(R Z1041 u92 92),(R u37 Z1906 37),Z2796,Z4049⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4154,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1251 57),Z2170,(R u121 Z3138 121)⟩,⟨(R u15 Z524 15),Z1554,(R u15 Z2389 15),Z3602⟩,⟨(R u76 Z822 76),Z1755,Z2613,Z3954⟩,⟨(R u21 Z1085 21),Z1957,Z2830,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2020,(R (R Z2880 u64 64) u184 184)⟩,⟨Z363,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3245⟩,⟨(R Z643 u5 5),Z1606,(R Z2434 u79 79),Z3747⟩,⟨(R Z930 u81 81),Z1817,(R u100 Z2679 100),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4122 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,(R u100 Z2054 100),Z2911⟩,⟨Z455,Z1503,(R Z2353 u62 62),Z3310⟩,⟨Z710,Z1648,Z2485,Z3896⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z4035⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,Z1224,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨(R u76 Z496 76),Z1539,Z2374,Z3501⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),Z2573,Z3917⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),Z2803,(R Z4054 u91 91)⟩⟩,⟨⟨⟨Z284,Z4160,Z284,Z284⟩,(R (R Z1282 u81 81) u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3193⟩,⟨(R u15 Z530 15),(R u15 Z1559 15),Z2394,Z3637⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,Z2627,(R Z3959 u62 62)⟩,⟨(R u85 Z1106 85),(R u37 Z1961 37),Z2840,Z4072⟩⟩⟩,⟨⟨⟨⟨Z35,Z4096,Z35,Z35⟩,(R u85 Z1158 85),(R Z2033 u36 36),Z2886⟩,⟨Z401,(R u21 Z1452 21),(R u101 Z2317 101),Z3261⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3816⟩,⟨Z954,(R u100 Z1857 100),Z2686,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u20 20),Z2061,(R u57 Z2926 57)⟩,⟨Z469,Z1514,Z2359,Z3318⟩,⟨Z720,(R Z1655 u92 92),(R u57 Z2490 57),Z3903⟩,⟨Z1027,(R u101 Z1892 101),(R Z2777 u62 62),Z4040⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4144,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1230,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u76 Z500 76),Z1543,Z2379,Z3519⟩,⟨(R u76 Z814 76),(R Z1734 u36 36),(R Z2589 u122 122),(R Z3945 u91 91)⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),Z2812,(R Z4058 u91 91)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4167 u62 62),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2209,Z3204⟩,⟨(R u76 Z547 76),(R u15 Z1563 15),(R u15 Z2400 15),Z3649⟩,⟨Z901,(R Z1787 u36 36),Z2644,(R Z3985 u91 91)⟩,⟨(R u85 Z1110 85),(R u101 Z1985 101),Z2850,(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R u100 Z2044 100),Z2895⟩,⟨Z405,(R u85 Z1482 85),Z2329,Z3293⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨Z968,(R (R u100 Z1868 100) u108 108),Z2700,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4131 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨Z479,Z1527,Z2366,Z3325⟩,⟨(R (R u15 Z748 15) u143 143),Z1659,Z2551,Z3908⟩,⟨(R Z1037 u92 92),(R u101 Z1898 101),Z2792,Z4044⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4149,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1239 57),(R (R Z2166 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨Z504,Z1547,Z2385,Z3525⟩,⟨Z818,(R u100 Z1751 100),Z2594,Z3950⟩,⟨(R u21 Z1078 21),(R u101 Z1938 101),Z2823,(R (R Z4063 u62 62) u91 91)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1336 u92 92) u122 122),(R Z2218 u108 108),(R Z3209 u122 122)⟩,⟨(R (R u76 Z612 76) u92 92),(R u15 Z1570 15),Z2411,Z3665⟩,⟨(R Z906 u20 20),(R u100 Z1798 100),Z2648,Z3997⟩,⟨(R u21 Z1130 21),(R u101 Z1995 101),Z2855,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
