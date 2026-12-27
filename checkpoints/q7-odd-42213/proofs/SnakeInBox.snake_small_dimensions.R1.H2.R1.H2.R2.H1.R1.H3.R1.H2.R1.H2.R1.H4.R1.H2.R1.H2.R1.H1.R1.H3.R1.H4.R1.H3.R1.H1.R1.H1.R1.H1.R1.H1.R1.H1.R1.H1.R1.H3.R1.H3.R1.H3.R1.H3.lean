import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644333688) (lf 57349) (lf 57349)) (lf 3288719399) (lf 16711868629) (lf 141304359002337)) (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 12819259543) (lf 69825364451359) (lf 3277107)) (node (lf 18790686728) (lf 1613893) (lf 909419) (lf 3539301)) (node (lf 8412526040113556504708) (lf 8707854109071898083468) (lf 16712130775) (lf 123155503644696))) (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 1117015867253227672) (lf 3350935)) (node (node (lf 1812127763) (lf 15772467302) (lf 1812127763) (lf 1812127763)) (lf 136901614280873) (lf 193520556818524) (lf 3547567)) (node (lf 88521223397517) (lf 12027736546106338197510) (lf 139104127590605) (lf 3391859)) (node (lf 26940786663433) (lf 16040714383) (lf 2056315) (lf 117658213859356))) (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 97318457409680) (lf 53332555767885) (lf 3326231)) (node (lf 99516339658901) (lf 139100905971885) (lf 130307497435301) (lf 3178833)) (node (lf 319523) (lf 1613961) (lf 140203773452463) (lf 3441021)) (node (lf 8560118009301034107016) (lf 14430150867) (lf 208915598884956) (lf 14362001438))) (node (node (node (lf 22541666164741) (lf 17047249022) (lf 22541666164741) (lf 22541666164741)) (lf 20669964324) (lf 139103053717661) (lf 3309861)) (node (lf 47830836371475) (lf 139650796044462) (lf 9076870068535266394278) (lf 3277149)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 811059) (lf 13087408144)) (node (lf 3288703013) (lf 14832803989) (lf 1720444884832075870) (lf 1597603)))) (node (node (node (node (lf 286727) (lf 17046986878) (lf 286727) (lf 286727)) (lf 4228243495) (lf 2040023) (lf 141304291885280)) (node (node (lf 9961593105863934074886) (lf 15033262176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1107989974287270054) (lf 69825364353055) (lf 3473717)) (node (lf 1269787) (lf 11953940561512599404548) (lf 1958123) (lf 3457383)) (node (lf 10846892702916925472774) (lf 7449747535) (lf 2089207) (lf 15771828248))) (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (lf 3288719401) (lf 6241869851) (lf 3514795)) (node (node (lf 14161191059) (lf 16643981419) (lf 14161191059) (lf 14161191059)) (lf 8254873627) (lf 6913040483) (lf 3211591)) (node (lf 8117414157133615890572) (lf 14430036103) (lf 1067481769849749676) (lf 3408249)) (node (lf 10920688686960707141640) (lf 6510223437) (lf 8523833435) (lf 10469859356))) (node (node (node (lf 2617434119) (lf 15301640259) (lf 2617434119) (lf 2617434119)) (lf 11289668610479358230546) (lf 53332555702301) (lf 3473689)) (node (lf 99516339626117) (lf 1135011022429913260) (lf 1062975421309026468) (lf 3391829)) (node (lf 1368227) (lf 647245) (lf 7449976881) (lf 3359103)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 141304224768221) (lf 876574))) (node (node (node (lf 9731907719) (lf 126458065109076) (lf 9731907719) (lf 9731907719)) (lf 101716973625493) (lf 1826911) (lf 3326247)) (node (lf 10268893331) (lf 21475344432) (lf 136904835916005) (lf 3375457)) (node (lf 99517413531813) (lf 7315529805) (lf 2023651) (lf 9664552976)) (node (lf 7315234853) (lf 52232641372183) (lf 141304358985919) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 7449468943) (lf 16711950549) (lf 3187075)) (node (node (lf 44533509398543) (lf 139653010145376) (lf 44533509398543) (lf 44533509398543)) (lf 1107989973884518550) (lf 140202833862871) (lf 3277119)) (node (lf 10404369013426501148690) (lf 125908377247941) (lf 8389501029) (lf 3211631)) (node (lf 11342766215) (lf 5302181903) (lf 2039929) (lf 10469228572))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 3288703017) (lf 14698569883) (lf 3211529)) (node (node (lf 12013756563) (lf 17046683755) (lf 12013756563) (lf 12013756563)) (lf 16845889723) (lf 55531981545509) (lf 3162443)) (node (lf 10551960982613777399830) (lf 127008023044231) (lf 7449927759) (lf 3506553)) (node (lf 128104447402149) (lf 14027448465) (lf 16980599003) (lf 139648446742556))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 1532083) (lf 68725718556701) (lf 3391773)) (node (lf 7822122132367603810436) (lf 8523341883) (lf 1612349146651181126) (lf 3539285)) (node (lf 29140078370853) (lf 1695949) (lf 202317522370608) (lf 3473791)) (node (lf 1925293) (lf 1531274456545771588) (lf 1153060609606910172) (lf 17046683678))) (node (node (node (lf 92919001325701) (lf 138552693194836) (lf 92919001325701) (lf 92919001325701)) (lf 828761849185206420) (lf 53332690001999) (lf 3457321)) (node (lf 14429642899) (lf 565315) (lf 136904835915945) (lf 3490145)) (node (lf 125906229469349) (lf 7315628109) (lf 2056403) (lf 10200834072)) (node (lf 15906250925) (lf 1540282755446259734) (lf 140203773386943) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 2040033) (lf 3252619)) (node (node (lf 6493974569610265067656) (lf 136354743648356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416524441) (lf 1008928926708973774) (lf 3440961)) (node (lf 1286173) (lf 1630279) (lf 8389500973) (lf 3457393)) (node (lf 15503515783) (lf 14966972615) (lf 3080313) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 401449) (lf 68725987057755) (lf 3326223)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 103916399665309) (lf 1603336999258325028) (lf 3293515)) (node (lf 123156108116120) (lf 1908935) (lf 69826438291535) (lf 3309947)) (node (lf 8560118009301034123428) (lf 6107603027) (lf 9372081034554964132026) (lf 12080021534))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (lf 169328347856932) (lf 139103053766813) (lf 3408159)) (node (lf 47830433718291) (lf 69823216705567) (lf 128108608413863) (lf 3473751)) (node (lf 55528088969221) (lf 1794255) (lf 1007715) (lf 9663922192)) (node (lf 1532067) (lf 186923151433796) (lf 1153060608667254972) (lf 12080930868))) (node (node (node (lf 11342651529) (lf 126458199326806) (lf 11342651529) (lf 11342651529)) (lf 12416606375) (lf 53332689936415) (lf 3244331)) (node (lf 153933305790472) (lf 1614019) (lf 15638241449) (lf 3391845)) (node (lf 125905692565637) (lf 14832738501) (lf 1728691) (lf 10201096216)) (node (lf 12684992653) (lf 14967038103) (lf 9445881521099197104318) (lf 1925155))))) (node (node (node (node (node (lf 155653) (lf 16912449571) (lf 155653) (lf 155653)) (lf 4228259887) (lf 1843415) (lf 141304358969569)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 12013854871) (lf 69825364418639) (lf 3375413)) (node (lf 84122774184073) (lf 55531042086981) (lf 876643) (lf 3359079)) (node (lf 1368103) (lf 1695823) (lf 2040055) (lf 125354526933016))) (node (node (node (lf 873787397950718084) (lf 139649252048936) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452239) (lf 1794139) (lf 3416479)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 1116994424494424216) (lf 193520556818512) (lf 3178821)) (node (lf 88521223348365) (lf 14430101703) (lf 139104127590573) (lf 3424627)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 8523849851) (lf 123155772080156))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 1466419) (lf 68725987057749) (lf 3375385)) (node (lf 117108525703317) (lf 139100905971869) (lf 1062977070778040516) (lf 3211601)) (node (lf 417827) (lf 1908945) (lf 140203773255855) (lf 3473789)) (node (lf 385059) (lf 14698586323) (lf 1711436586065690716) (lf 15033171998))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 103915996995749) (lf 139103053652125) (lf 3211559)) (node (lf 47830836371463) (lf 21475344432) (lf 9076843046387410583718) (lf 3342685)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 679987) (lf 116557896908816)) (node (lf 3288702989) (lf 990909030104334484) (lf 1720444884832075838) (lf 14227767331)))) (node (node (node (node (lf 548871) (lf 98967321215016) (lf 548871) (lf 548871)) (lf 3154436111) (lf 1761433) (lf 141304291852512)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 1107989974287270038) (lf 105785658228184424664121374) (lf 3506485)) (node (lf 17044376608787) (lf 15369609413) (lf 1925347) (lf 3506535)) (node (lf 10847144907794593103878) (lf 5436465167) (lf 16577781975) (lf 136349643374616))) (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 3288719377) (lf 6376087635) (lf 3547567)) (node (node (lf 10403111059) (lf 16644923512) (lf 10403111059) (lf 10403111059)) (lf 12819341499) (lf 15504023779) (lf 3227975)) (node (lf 34636696838159) (lf 15503777927) (lf 1135037413930401964) (lf 3424633)) (node (lf 1333088032240467976) (lf 53331750395921) (lf 8523833403) (lf 15771861020))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 1482931) (lf 68725987057693) (lf 3490073)) (node (lf 117110136348821) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3424597)) (node (lf 1466531) (lf 745551) (lf 7449747505) (lf 3383707)) (node (lf 1433773) (lf 14698569875) (lf 141304224768189) (lf 1925150))) (node (node (node (lf 92919001325703) (lf 14227955796) (lf 92919001325703) (lf 92919001325703)) (lf 103915996881045) (lf 53332690034775) (lf 3375401)) (node (lf 118207768879251) (lf 21475344432) (lf 15638257893) (lf 3408225)) (node (lf 95119098552453) (lf 5436448781) (lf 2023635) (lf 136349106503696)) (node (lf 7315234829) (lf 1540282755446358086) (lf 141304358887647) (lf 15033172003)))) (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 15101239449) (lf 3195139)) (node (node (lf 26939175837705) (lf 126459138850916) (lf 26939175837705) (lf 26939175837705)) (lf 12416622761) (lf 140202833862863) (lf 3350935)) (node (lf 102814874558611) (lf 125907840311429) (lf 7315693645) (lf 3285391)) (node (lf 15503532199) (lf 7449862223) (lf 3080313) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 3288702993) (lf 9224371956933029675162) (lf 3227913)) (node (node (lf 14161240211) (lf 17047576702) (lf 14161240211) (lf 14161240211)) (lf 12550824091) (lf 59930162274341) (lf 3195211)) (node (lf 10551960982613777399822) (lf 1630405) (lf 7449927727) (lf 3539321)) (node (lf 101716705222823) (lf 14027432081) (lf 16980598971) (lf 286750))) (node (node (node (lf 11208351879) (lf 1597547) (lf 11208351879) (lf 11208351879)) (lf 1466515) (lf 105181121531399715726917660) (lf 3490077)) (node (lf 7822230218758660702340) (lf 4228243487) (lf 1612349146651181094) (lf 3359063)) (node (lf 55528357437477) (lf 1679555) (lf 1657385143260282928) (lf 3506559)) (node (lf 1433763) (lf 186923151433810) (lf 1153060609606910140) (lf 11274616867))) (node (node (node (lf 11342520453) (lf 139652204838996) (lf 11342520453) (lf 11342520453)) (lf 846776247694688404) (lf 69825498701911) (lf 3522857)) (node (lf 14429642887) (lf 581699) (lf 15638257833) (lf 3514795)) (node (lf 125905424130181) (lf 7315496973) (lf 2056371) (lf 10939990040)) (node (lf 12684992677) (lf 14430134471) (lf 9445881521099734106334) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 1843353) (lf 3260675)) (node (node (lf 7674638247921714299016) (lf 138553766936676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711622825) (lf 1843297) (lf 3473729)) (node (lf 156132597514252) (lf 56630687948871) (lf 68726792429645) (lf 3482023)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 3080313) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 139650057355316) (lf 13221798021) (lf 13221798021)) (lf 401425) (lf 53332555816989) (lf 3211543)) (node (lf 99516339626131) (lf 139100906021045) (lf 1603340847750348836) (lf 3342667)) (node (lf 123156108116112) (lf 1630345) (lf 69826438291503) (lf 3375485)) (node (lf 8560081976655523119240) (lf 5704933395) (lf 2072701) (lf 548894))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 20669964338) (lf 139103322218709) (lf 3522847)) (node (lf 17044108140551) (lf 11732696719070832476190) (lf 127008828350631) (lf 3490135)) (node (lf 29140078338053) (lf 1925327) (lf 1007699) (lf 10939924496)) (node (lf 1925307) (lf 14295916741) (lf 2089087) (lf 548899))) (node (node (node (lf 42333143965709) (lf 14362173526) (lf 42333143965709) (lf 42333143965709)) (lf 12819308711) (lf 69825498701855) (lf 3260715)) (node (lf 18790686742) (lf 1630403) (lf 16712016041) (lf 3424613)) (node (lf 125906229436549) (lf 15906480325) (lf 1126035161941164210) (lf 13087473688)) (node (lf 15906349229) (lf 122609976631447) (lf 9445881518900173848766) (lf 1335403))))) (node (node (node (node (node (lf 548869) (lf 16912769148) (lf 548869) (lf 548869)) (lf 3288719375) (lf 16711950551) (lf 141304224751841)) (node (node (lf 918828892453707908) (lf 125359358771296) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819161239) (lf 52232641437727) (lf 3391797)) (node (lf 10268893333) (lf 55531042021381) (lf 1007723) (lf 3408231)) (node (lf 56628003282983) (lf 5436465223) (lf 17114783975) (lf 126454038577176))) (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 6376104027) (lf 3449251)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 4228341811) (lf 193520556802128) (lf 3227973)) (node (lf 8117414157133615939724) (lf 15503843527) (lf 130307497500845) (lf 3252619)) (node (lf 10920688686960707141640) (lf 1712209) (lf 8389615707) (lf 125354795368476))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 53332555767837) (lf 3408153)) (node (lf 99516071190661) (lf 139100905906333) (lf 1062977070778040484) (lf 3342673)) (node (lf 811043) (lf 1908873) (lf 1076488969238724782) (lf 3506557)) (node (lf 876591) (lf 14295916691) (lf 208915598770268) (lf 15301640222))) (node (node (node (lf 9739988966106397196292) (lf 123159530176596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 103915996995733) (lf 9298167940976811344076) (lf 3227943)) (node (lf 10256524826167014998022) (lf 21475344432) (lf 9076870068535266164902) (lf 3211615)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 1666398938913718322) (lf 117657408552976)) (node (lf 7315267629) (lf 1761367) (lf 1720444884831944766) (lf 14228414548)))) (node (node (node (node (lf 548883) (lf 11274838056) (lf 548883) (lf 548883)) (lf 7449468967) (lf 16711868569) (lf 141304157634784)) (node (node (lf 113261375774854) (lf 136354475212896) (lf 113261375774854) (lf 113261375774854)) (lf 1107986675349635222) (lf 105785658223678075989245982) (lf 3522869)) (node (lf 32437673631771) (lf 15369674949) (lf 2056427) (lf 3539303)) (node (lf 11745435815) (lf 6375989319) (lf 2023655) (lf 138548666662936))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 401455) (lf 14832853203) (lf 3383707)) (node (node (lf 12013723795) (lf 16912449643) (lf 12013723795) (lf 12013723795)) (lf 16845873339) (lf 8634112179769926238370) (lf 3293511)) (node (lf 52228882882575) (lf 127008023109831) (lf 1957999) (lf 3449251)) (node (lf 1333091880732491784) (lf 6510223377) (lf 114248139091603012690067514) (lf 136349911810076))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 12550840499) (lf 68725718556749) (lf 3522841)) (node (lf 117110136283269) (lf 1564735) (lf 1892455) (lf 3473749)) (node (lf 1859747) (lf 876623) (lf 7315529777) (lf 3408255)) (node (lf 1417379) (lf 8043744303020015894674) (lf 141304224653533) (lf 16643981342))) (node (node (node (lf 11342520455) (lf 15772319828) (lf 11342520455) (lf 11342520455)) (lf 846777897163571364) (lf 69825498701915) (lf 3408169)) (node (lf 10268893319) (lf 2621488) (lf 128108608659625) (lf 3440993)) (node (lf 125905692598437) (lf 6241755205) (lf 2023603) (lf 85772107743256)) (node (lf 11879686309) (lf 1540282755446358038) (lf 141304358887615) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 2040021) (lf 3219847)) (node (node (lf 114910844559501) (lf 15301697636) (lf 114910844559501) (lf 114910844559501)) (lf 12416622745) (lf 140202699612375) (lf 3375425)) (node (lf 120409073885339) (lf 125908377182341) (lf 7315693613) (lf 3375473)) (node (lf 127004935774343) (lf 7449731087) (lf 3080313) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 401453) (lf 1810525) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845856923) (lf 1603340847750594628) (lf 3244363)) (node (lf 10551960982613777367054) (lf 13356277897) (lf 8523735119) (lf 3187075)) (node (lf 101716168335497) (lf 1728595) (lf 17114816731) (lf 1335326))) (node (node (node (lf 11208417415) (lf 1925315) (lf 11208417415) (lf 11208417415)) (lf 12550824083) (lf 105181121517887267174711324) (lf 3522845)) (node (lf 1237015) (lf 8523341871) (lf 1612345298024710182) (lf 3408215)) (node (lf 29139809902597) (lf 1794253) (lf 202317522141232) (lf 3539327)) (node (lf 1532079) (lf 186922681647172) (lf 1153060609606779068) (lf 11275624488))) (node (node (node (lf 10268844169) (lf 123159664394326) (lf 10268844169) (lf 10268844169)) (lf 846777897163456660) (lf 53332690001951) (lf 3162411)) (node (lf 963853893275631750) (lf 680003) (lf 16712016101) (lf 3539297)) (node (lf 99517413499013) (lf 15906513101) (lf 1859795) (lf 92369177608216)) (node (lf 11611185293) (lf 14430134423) (lf 9445881521099734106302) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 16711950489) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711622809) (lf 53332690051153) (lf 3506497)) (node (lf 156136825397274) (lf 56630687883271) (lf 68726792429613) (lf 3539313)) (node (lf 1384489) (lf 13893165199) (lf 17249018089) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318524493969) (lf 68725718605909) (lf 3227927)) (node (lf 117110136283283) (lf 139100906021021) (lf 130307497681061) (lf 3359055)) (node (lf 1335331) (lf 15637995657) (lf 110621361574202983892762670) (lf 3391869)) (node (lf 8560118005452542083208) (lf 6107619411) (lf 1711436586065690716) (lf 1597470))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 169328347856932) (lf 139103322218701) (lf 3178789)) (node (lf 47830836387863) (lf 17114325179) (lf 131407143297191) (lf 3539287)) (node (lf 55528894341157) (lf 1794243) (lf 1007667) (lf 92368640737296)) (node (lf 1053944579064430754) (lf 14295916693) (lf 69827243663423) (lf 1597475))) (node (node (node (lf 9887797121270329483268) (lf 15772336214) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12416508055) (lf 69825364451415) (lf 3309867)) (node (lf 153933305790472) (lf 1728707) (lf 1925227) (lf 3457381)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 17114800375) (lf 116558433779736)) (node (lf 15906218125) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 1925283))))) (node (node (node (node (node (lf 155655) (lf 17046683683) (lf 155655) (lf 155655)) (lf 7449485359) (lf 15101255833) (lf 141304291885304)) (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 855785096216887446) (lf 69825364418591) (lf 3424565)) (node (lf 6789122479188201341064) (lf 11953868503918561476612) (lf 1941739) (lf 3424615)) (node (lf 56627600613383) (lf 6376005711) (lf 17114783959) (lf 10201423896))) (node (node (node (lf 872488965) (lf 13087703092) (lf 872488965) (lf 872488965)) (lf 3288719401) (lf 8255152219) (lf 3482023)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 4228341787) (lf 1859683) (lf 3293509)) (node (lf 8117414155484147122316) (lf 15503909063) (lf 139104127393965) (lf 3375481)) (node (lf 1333091880732508196) (lf 6510223439) (lf 8389615675) (lf 126454307012636))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 68725987057741) (lf 3424537)) (node (lf 117110136316053) (lf 851282596235411612) (lf 1044961022799544484) (lf 3375445)) (node (lf 1351843) (lf 1044949476048404616) (lf 1144045712696787118) (lf 3539325)) (node (lf 876603) (lf 14698602707) (lf 141304224768237) (lf 15435874334))) (node (node (node (lf 9740061023700435124228) (lf 125358553464916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 103916265447589) (lf 8265136760400524181660) (lf 3309863)) (node (lf 10256777031044682629126) (lf 2621502) (lf 9076870067985174806694) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 2056439) (lf 125353990062096)) (node (lf 3020201997) (lf 47834326425623) (lf 1720444884026638398) (lf 14362001443)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 1843413) (lf 3162371)) (node (node (lf 44531361898505) (lf 138553498501216) (lf 44531361898505) (lf 44531361898505)) (lf 1107989974287171734) (lf 140202833862875) (lf 3211583)) (node (lf 50029859676187) (lf 15369543813) (lf 1941613) (lf 3309933)) (node (lf 127005338443943) (lf 7449731143) (lf 2023639) (lf 139648178307096))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (lf 3288719377) (lf 14967070931) (lf 3178761)) (node (node (lf 14161207443) (lf 16913358972) (lf 14161207443) (lf 14161207443)) (lf 12819325083) (lf 1876069) (lf 3342663)) (node (lf 52231030431767) (lf 127007486173319) (lf 8523735143) (lf 3473785)) (node (lf 101716168335525) (lf 12396644407632502292496) (lf 17114833147) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 876611) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 51132995575837) (lf 3244315)) (node (lf 6641530511650192507012) (lf 4228341791) (lf 61029808365639) (lf 3490133)) (node (lf 1351717) (lf 12175328519692063703106) (lf 202317522370640) (lf 3441023)) (node (lf 1532077) (lf 1744981) (lf 139104127525053) (lf 16912449566))) (node (node (node (lf 9731907717) (lf 136353669906516) (lf 9731907717) (lf 9731907717)) (lf 846777897163571348) (lf 53332690034719) (lf 3424553)) (node (lf 14429659287) (lf 1597507) (lf 16712016103) (lf 3473761)) (node (lf 99517145063557) (lf 7315497029) (lf 2056419) (lf 10200793112)) (node (lf 12685025453) (lf 1540278906820018198) (lf 140204578824383) (lf 15301640227)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 1745049) (lf 3227907)) (node (node (lf 114910844690577) (lf 15772450916) (lf 114910844690577) (lf 114910844690577)) (lf 16711622837) (lf 140202699579599) (lf 3408193)) (node (lf 119859250954395) (lf 8412670172895966150788) (lf 8389501005) (lf 3408241)) (node (lf 15503581351) (lf 100949364644900102929432590) (lf 3080313) (lf 92369446043676))) (node (node (node (lf 11074183301) (lf 136351522422836) (lf 11074183301) (lf 11074183301)) (lf 3288702993) (lf 53332555817045) (lf 3244301)) (node (node (lf 86321931657363) (lf 139654620758136) (lf 86321931657363) (lf 86321931657363)) (lf 9224227824150620029082) (lf 1603340847750594596) (lf 3260747)) (node (lf 88521223381137) (lf 1712327) (lf 8523735087) (lf 3219847)) (node (lf 6789194545579406164104) (lf 5839167571) (lf 17114816699) (lf 11274616862))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 139103322218715) (lf 3359007)) (node (lf 17044108140563) (lf 8523341855) (lf 1612349146650951718) (lf 3424599)) (node (lf 55528894308389) (lf 1695939) (lf 202317387923504) (lf 83572547584016)) (node (lf 1925295) (lf 1531274456545771588) (lf 1139548160517701820) (lf 12080021539))) (node (node (node (lf 11342585993) (lf 125358687682646) (lf 11342585993) (lf 11342585993)) (lf 12819308723) (lf 69825498701903) (lf 3195179)) (node (lf 1253401) (lf 811075) (lf 136904835899561) (lf 3375461)) (node (lf 125906229502117) (lf 14027432077) (lf 1859763) (lf 98966247473176)) (node (lf 15906218149) (lf 14967038151) (lf 9445881521099733975230) (lf 876579)))) (node (node (node (node (lf 1335443) (lf 136350717116456) (lf 1335443) (lf 1335443)) (lf 12819226767) (lf 2039961) (lf 3326211)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973658265) (lf 1585320401457348688) (lf 3522881)) (node (lf 156136825397260) (lf 12027664488512300269574) (lf 110016824868412175078228012) (lf 3359091)) (node (lf 26940786663461) (lf 16040845519) (lf 1153058410315186360) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 97318390276241) (lf 51133398294557) (lf 3277079)) (node (lf 86321931657349) (lf 103915996946589) (lf 130307766132901) (lf 3440975)) (node (lf 303139) (lf 1908933) (lf 140203773452495) (lf 3416479)) (node (lf 8560118009301034123400) (lf 5839151123) (lf 208915598884972) (lf 14227767326))) (node (node (node (lf 22541666164743) (lf 17046683715) (lf 22541666164743) (lf 22541666164743)) (lf 169328347856932) (lf 139103322218653) (lf 3227941)) (node (lf 47830433718279) (lf 17114325167) (lf 9076870068535266394310) (lf 3178845)) (node (lf 55528357404677) (lf 1925339) (lf 811091) (lf 98965710602256)) (node (lf 1417261) (lf 117112149942421) (lf 69826438225983) (lf 1335363))) (node (node (node (lf 86321394720901) (lf 136353804124246) (lf 86321394720901) (lf 86321394720901)) (lf 12819259559) (lf 52232909938719) (lf 3326251)) (node (lf 153933305790472) (lf 1859779) (lf 893035) (lf 3506533)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 16712130791) (lf 117657945423896)) (node (lf 1433647) (lf 1761493) (lf 141304359002361) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfaa2d6c5050b59 0xa3a45dc31b08e2 0x1262143c2870ada 0x15e4217829107f6) (w 0x191c39686ec851f 0x5d415f827487f7 0x92c14541758192 0x22fe2d185e4917b)) (q (w 0xf42460c3b707d9 0x1792461c5bd0ab6 0x13cc1a348c58ab6 0x232639f86f8918f) (w 0x11d41f848cb8e2e 0x233e3a586d2919b 0x1bac468c73f0e79 0x235625085bd11a7))) (q (q (w 0x3a46bc51b088e 0x138246cc05f00c2 0x178a46dc56d0aee 0x16242f948dd8a5e) (w 0xfb4467864291bf 0x238e2b183ec91c3 0xf4a472c5af0ba1 0x1d2c3a448e7876e)) (q (w 0x1c5a475c73b11d3 0x23b62a785bd11a2 0x2332477c56304b5 0x17fc47248cd81ba) (w 0x23ce25484d091e3 0x23d641b84151051 0x23de20f841710dd 0x23e63c584150ef9)))) (q (q (q (w 0x106c44648f791ee 0x1e0247ec41f11f7 0x23fe47e878b0832 0x20a2328c73f0ca1) (w 0x1d2c3934901882e 0x1b1a481c5970e92 0xfac482c6d30e96 0x242639f8696920f)) (q (w 0x1752485c7370d65 0x1d2c374490d8b5e 0x128c488c749121f 0x18b438f85649227) (w 0x16bc16085d48e3f 0x105c43249158c02 0x1b6248cc41b122f 0x1b2248dc7090e36))) (q (q (w 0x247e375891d8e7e 0x138a487c90f0da5 0x2486193858b0326 0x1bc2491c32709c5) (w 0x249e34e89258de6 0x1a12494c2e90946 0x24b6171892b9212 0x1782497c72d0d95)) (q (w 0x1d142e049318ab6 0x24d620d88909267 0x174a49bc41b0f85 0x225c0ee49398b5e) (w 0x24ee0a3816902e2 0x243249ec74b0d29 0x18ec072493f8c02 0x250e0b481dc9283))))) (q (q (q (q (w 0x175a4a2c41f106d 0x252621a89478a1e 0x157412285e105b5 0x2044063880a9297) (w 0x253e3a58714929b 0x18a432949518e06 0x165c31487308ca7 0x1b9c35c49538de2)) (q (w 0x25560e4834f0cfa 0x9ba4abc1910519 0x256e05e8959849e 0x19fa4aec16904e9) (w 0x1ca233fc1c90c42 0xa2a4afc6850e7e 0x64414349618b12 0x16e0c8805a92c7))) (q (q (w 0xbaa4b2c2c30ba9 0x1c9431e4967859a 0x249e49382ea8c7b 0x4ae096812b1251) (w 0x4b614a82991015 0x772320c6210c81 0x1cfc342492983da 0x200442c802292d3)) (q (w 0x25ae14c881a90b3 0x1b3c4b6c6f30d15 0xf544b8c25d12df 0x102c20f887e92e7) (w 0x1bf438d86cc92eb 0x25e625c83d512ef 0x13924bdc4730945 0x25f60c984e58b1a)))) (q (q (q (w 0xa1a4bfc2c304dd 0xb740ee4981831a 0x261628887829307 0xbac49ec93d0e91) (w 0x262649582ec930f 0x167a4c5c6f30d9d 0x1e324c6c57d0bfe 0x5240de498f8886)) (q (w 0x1cb43954991828e 0x16544cac6991327 0x1ca24ccc2eb132f 0x165c1ea899b923a) (w 0x1c0a4cfc3b7133b 0x16a42f249a18e96 0x15ac2bc828c9347 0x269e2d88432934b))) (q (q (w 0xd824d4c5890519 0x158c1ea49ab88b2 0x19f633e81c8935b 0x6fa4a7c94f0e91) (w 0x164a4d7c4f3032a 0x157412e49b19336 0x26d649e88dc9367 0x1ef63da87bd0045)) (q (w 0xa324dbc44b023d 0x5240a589b98b1e 0x25fe125897e9377 0x9824dec72d0e81) (w 0x26fe0ab82391312 0xbb24e0c5110b89 0x89417649c38472 0x271e47585be938b)))))) (q (q (q (q (q (w 0x272614e82970eed 0xb9c4e5c9090e79 0x273e39f866c939b 0x8e412c81a70d0a) (w 0x8ec17649d182ae 0x19bc396869893a7 0x275e18684c693ab 0x12824ecc4750edd)) (q (w 0x1cb436b49db88e6 0xfac4efc74f13bb 0x278e16b82ea93c3 0x16bc2f949e58ede) (w 0x27a6392861693cf 0x26124f5c00f0cf2 0x7dc29549858986 0x7024f6c4c3098e))) (q (q (w 0x27be29581f103ee 0x19ba4f8c2c103b9 0xaec4f8466f8e5a 0x1ad24f9c26f13e3) (w 0x27a61a7800f13d2 0x27b24a1c94304e1 0x1c9435a49f5862a 0x27e62ac84b693ef)) (q (w 0xfaa4fdc24b04e1 0x247c1e849fd88e6 0x280629084c293ff 0xaf615e82c503b9) (w 0x2324d5c4631355 0x24442f2421b8436 0x280e16b847b0946 0x2d230fc6210c3d)))) (q (q (q (w 0x16d42bd4621849e 0xf442af84b4940b 0x1be631186c90df2 0x15ea503c0bb0045) (w 0xc042614a0984a2 0x1bac2504a0b87a2 0x233c39d4a0d8c46 0x26162878984941f)) (q (w 0x128236dc6f30db5 0x284e2218a118dd2 0x284c31686d307d5 0x1e344ec8319076e) (w 0x10543be83270efe 0x256605d89589427 0x179250ac0bb12fd 0x1a544f24a178b42))) (q (q (w 0x1e3c1f586d30c5a 0x279611c83b70bfe 0x77250cc157034d 0x3244bf4a1b84a2) (w 0x64c4f28774943b 0x284c2ff878f08e6 0x10543be83270efe 0x18b450849e58632)) (q (w 0x287e1f58a118da6 0x15ea510c5a30b79 0x11141e94a238b62 0xd8429381dc944b) (w 0x17642ea85b10b66 0x65c4d5c9ab057a 0x16f2513c7890292 0x1e3422185a3130a))))) (q (q (q (q (w 0xbec1928333144e 0x1cec4f284db09b2 0x18b43638a250eda 0xc6423983eb0da6) (w 0x261620a877d076e 0x1dfa513c8d30949 0x26163c78985064e 0x16bc2cf827b0be9)) (q (w 0x15fc4f289851426 0x12824c2c4dd09b2 0x24ac17349e5923e 0x283439e492b84b6) (w 0x2332509c5c1141b 0x16dc0ee4a299422 0x28b64e585be9457 0x10544084a2f85da))) (q (q (w 0x28ce28c85be9463 0x193251ac41510e5 0x1444517464d8c56 0xeb42514a378472) (w 0x28ee49787409473 0x28f62e0855b07a5 0x189431487410d9e 0x3a314c6870d16)) (q (w 0xf4a343c6190c2e 0x1d042b186250d96 0x1b2e31485c104b6 0xf4c367c90513f9) (w 0x273c3644a3f876e 0x9742b183d2939f 0x290e34286c91483 0x12d2522c5110b79)))) (q (q (q (w 0x28444fe4a478a22 0x35407d4a1188e6 0x65c50d828a9493 0x92c1364a4b8292) (w 0x293e158857a949b 0x5240ee8a4b04a2 0x18ac3394a4b832e 0x63e0c781dc8ce7)) (q (w 0x722315c62b0d19 0x5dc526468d93d6 0x294614b89fa93d7 0xf640a78301098d) (w 0x96a529c6c91486 0x18a6365855d0c52 0x110c31446cb9016 0x19e633c81c894ab))) (q (q (w 0x16f452bca3b07a5 0x296e2ac84b494b3 0x77252ec6b5069d 0x171215cc2bf0572) (w 0xab44a14a5f9396 0x17024a1c50d0ae6 0x1cf41e88a618ab6 0x1c62531c6230d92)) (q (w 0x299637787198e36 0x17f2533c4a50aae 0x17fc44e4a6988d2 0x1cfc3224a6b9136) (w 0x29be0808a6d8d0a 0x972538c2391431 0x1a143648a73935a 0xdc1374a758c46))))))) (q (q (q (q (q (q (w 0x29e60f9826e94ef 0x29ee13685cb0af5 0x22f253ec2971499 0x148c2624a7f852e) (w 0x2a0e2ae85e49503 0x3a542c91d0c89 0xf4a543c6110c1e 0x1914544c6230d92)) (q (w 0x1ebc22281011517 0x5240cb8a7d0572 0x22041db88af130a 0x1a5c1764a8d864e) (w 0x1b24548c623151f 0x1ebc549c44507a6 0x68c0cb8a7d0572 0xedc45781491042))) (q (q (w 0x53c5468193029e 0x281a546c3271102 0xae453e826f006e 0x69a503c24b052e) (w 0x1b2431182390cda 0x15ea336c3b707a6 0x11143364a95815e 0x65c4108a070f5e)) (q (w 0x60c0a482fb0326 0x22bc193888100b2 0x1c6c338466d951a 0x1f3a54bc649151b) (w 0x29c41844a99919a 0x3c30786110d46 0xf5402f806101b2 0x19ac363810101f6)))) (q (q (q (w 0x2a6e22083b70c86 0x53c0ab84c71135 0x2a6618c8a98953b 0x18b43118a9b1485) (w 0x2a7454c86d30daa 0x20e419981931042 0x136c26c81830cda 0x200c1938881130a)) (q (w 0x1114250466d90b6 0x2a7606a83f09533 0x29fa54fc4750f71 0x3ec17380d5059a) (w 0x188c550c6450d2e 0x28a2551c3d30d92 0x14345154a2988ea 0x29a62d08a689457))) (q (q (w 0xedc2bf8aa30f71 0x2a8e18c84431452 0x2a161e98a8501f5 0x2a9609f814304b9) (w 0xb9a551ca551545 0x1cf451e4aa7859a 0x15fc55086230d92 0x2a8c52a882b0886)) (q (w 0x19b64c283270cda 0x1e840a48197140d 0x290c0ab8876940f 0x4bc3e04a4394a6) (w 0x1bac07d82eb0942 0x290c31186450d2e 0x13640c988130472 0x28fe18c8a3f09b6))))) (q (q (q (q (w 0x28fc4418a290fa1 0x1f4251fc5ff0632 0x2a6c31686d3119a 0x201c42f81931046) (w 0xc6451f85ff0306 0x1a0c5528a9a94a7 0xedc36383d505e2 0x2a6c1d680669537)) (q (w 0x3c30786110c5e 0x36406f802b05e2 0x40455283d50946 0x1a0c36386e901f6) (w 0x27f4369862d0c86 0xc641db8a5308e6 0xbb2529ca3f0306 0x2a8611c8a9b8d2a))) (q (q (w 0x1a64551c72d0c8d 0x2aae1758aa981f6 0x2ab63e082d701ae 0x191c07d812b01cd) (w 0xe5c25186ed0c4a 0xd3c23b8535074e 0x185430c863b0d6a 0x2ab446c86130c2e)) (q (w 0x17c550862d0d7a 0x8e442087e710f6 0xb5c3e0412b8632 0x189434c82eb0c2b) (w 0x8e409581010c8e 0x294c44181931026 0x17fc51f8441086e 0xbac16b87b88257)))) (q (q (q (w 0x18b440586950472 0xedc4fe86d30326 0x18ee18c882b1076 0x1af650a8a1d0045) (w 0x28fe369862d1535 0x1e5c3d8823913fa 0xbec0c982970d7a 0x18ec02c81490632)) (q (w 0xc9c33685ff0256 0x1f4235ec3b7130a 0x1af42228a291422 0x19b42ff8319076e) (w 0x2a2434b46bd930a 0x204c166823905d6 0x4ac31d819314fe 0xc9c35e85ff0afe))) (q (q (w 0x28a64c284450cda 0xccc192838106c1 0x171c2e481f5066e 0x292c2bd8a7b0b62) (w 0x28a41da824b052e 0x4ac31d84db05f6 0x17fc43e857f130a 0xcde33683270d7a)) (q (w 0x8e446c814f0349 0x92c14b881314f6 0x15fc1da83bb0326 0xf4c3f388410306) (w 0xd3c35a86190c2e 0x129423b846d0752 0x1b2437686710942 0x192431186250c4e)))))) (q (q (q (q (q (w 0x35407d86450c8e 0x4ac31d84db066e 0x17fc441887b1082 0x111433683270d7a) (w 0x1af443e8a07130a 0xbec2ff812b0c76 0x2614193866d00b2 0x6962d785f48257)) (q (w 0xcde22289e51449 0x290a2e3c3b713f9 0x8e43d084451522 0x172643e88131356) (w 0x1ec2313c9090d91 0x208c4d582391526 0x17241db85c71166 0x52418c82fb0c76))) (q (q (w 0x9ec0d284db09b2 0x13740c98197052e 0x19b409583250b3e 0x1b4c19384d90afe) (w 0x18ee51287b08b93 0x220c45983b71356 0x15fc0cb827b034a 0x191e2bf859f0292)) (q (w 0x17441db84351421 0x1926283850d10fa 0xe2412e855d0bc1 0x1ad4184834f02ae) (w 0x184430c874f0d46 0x10dc30786170c4a 0xf5436b84a30882 0x284406c806111b2)))) (q (q (q (w 0x1e5c1db85c708e6 0x1e643c9879b0f52 0x23bc512460f8f42 0x1284239882b0c23) (w 0x3ec080860f088a 0x65c14b86491356 0xc6417d86470326 0xc942cf84dd0292)) (q (w 0x13642bf866d0256 0x1a0c3218985064e 0x172431686e90d8e 0x172646687be8257) (w 0x183e0a4824b13e5 0x218a30bc315098d 0x1b4c2e44619864e 0x8e417686950c5a))) (q (q (w 0x4ac18c81931022 0x4ae0958619130a 0x1726040823f013d 0x186612d855d0b81) (w 0x188e31186850e7a 0x3ec325896d04b5 0x18b623a87ce8c4b 0x191e1f8890f0945)) (q (w 0x208a095c4150255 0x15ea324c81308e6 0x270a336c3c504a6 0x1a2c30c46858d3a) (w 0x107c09546198e8a 0x1ad63a5866a8257 0x15ea35ec2d70bc9 0x1b92159c2b50566))))) (q (q (q (q (w 0xad6246834f1216 0x12362db82dd0bf9 0xbb2369c0d507dd 0x1b5e37886f30d3a) (w 0x1c6c3a146ed894a 0x29c42ae86710b7e 0xb2a338c51113a2 0x2bc1e646f183e6)) (q (w 0x17844a785508e7b 0xa7614e859e919b 0x19c444285250985 0x106440a882d111e) (w 0x28ac1cc83610666 0x17d42fd850d0b6a 0x65c13d8297034a 0x15fc0a481830326))) (q (q (w 0x137426d84d905f6 0x13642bf859f0256 0x236614b859e8733 0xe64484c4191121) (w 0xdec26243998256 0x4ac484490b898e 0x4ac2c888fc92db 0x26ae06e87c2930b)) (q (w 0xd84292830b0985 0x12342fe81dd0b6a 0x136417d857f0292 0x180c44584dd09b6) (w 0xc94095839912da 0x26ac43a448d832e 0x25b430189850f02 0x12341fb812b0732)))) (q (q (q (w 0x223c4168671110a 0x25b430181830bfe 0x21d21fbc12b0732 0x1f0c2bd80dd07e6) (w 0xfdc2f4827f091b 0x26143c084db0afe 0x4ac1cc896d0c06 0x29fc2f4848c84ff)) (q (w 0x15fc06a827f0496 0x180c4c2878109b6 0x9fe095839912da 0xbb21fbc41510c9) (w 0x136611c848d9552 0x25b430189850f02 0x9fe13f812b0732 0x4ac13f81931029))) (q (q (w 0x9fe1cc896d0c06 0x1af21ccc74b0ded 0x158425b44db890e 0x1cf42bd44dd84ba) (w 0x14341af850b10aa 0x7c00d80f48ce3 0x1cf62af84d08d7b 0x17824b6c45111cd)) (q (w 0x11441e949858a5e 0xe661cc874893a3 0x1d3a3a4c94f0aa9 0x73c17049e58e5a) (w 0x12ac27149f38396 0x3d2503c57f09d2 0x772508c0130022 0x26f437d4a298a82)))))))) (q (q (q (q (q (q (q (w 0x92c53b8a7c9487 0x294e07888589497 0x2416460890507a5 0x3e2538c0dd0f7d) (w 0x2a2c07c4a778c9a 0x114452b85c094f7 0x246c1f74a8b8b46 0x5fc136491b89ae)) (q (w 0x1c12548c1cf049a 0x1641464a9b8e7e 0xe6c2a34aa980ae 0x14e429d8954955b) (w 0x2abe25584e08a77 0x1342465c8cb0aa1 0x28ec2e14ab18ab2 0x1cb437d4ab387ae))) (q (q (w 0x25de4bb84b48df7 0x1c1a087c10f0239 0x1c6c38449e593ca 0x2a6e54d86c88e13) (w 0x1c0a4ddc0ef1375 0x14442df46b58d6a 0x14b418c84e68e07 0x22e424387ce956b)) (q (w 0x1c6c37e4ab79102 0x9bc15586f08dfb 0x35414546f184e2 0x65c144471b859a) (w 0x1cae4de872a9573 0x168c4dec5930b82 0x2af646787269577 0xedc55fc59307da)))) (q (q (q (w 0x2b0e48188be9583 0x9d2562c3010971 0xf4a563c02f0062 0x21a24cdc5931336) (w 0x8544944ac98a5e 0x1cfc36489d09253 0x164c24387290f22 0x2b02364c3b71586)) (q (w 0x15dc1364acb890e 0x2b3e2c284e2959b 0x21f230fc61f001d 0x35407787cb1596) (w 0x2b460cc828c9597 0x260a569c2ab05c1 0x11442e0498385be 0x2b5e0ea82ca95ab))) (q (q (w 0xa2256cc17b04e1 0xb7c2fa8adb843a 0xa3256ec5890b5e 0x2b7e12588bd0432) (w 0x2b86174893d0bcd 0x2b7c0ee4ae38a5e 0x134a572c5670b66 0x163455c4ae78952)) (q (w 0x2ba62c688bc9573 0x2bae45e8adf15a5 0x9c2576c9b113a1 0x8e45714a7994f2) (w 0x121c16b8ae295df 0x60c166828695e3 0x154257ac5e715e7 0x189c1744af78a5e))))) (q (q (q (q (w 0x1a7e350869e8c4f 0xb341444af985d2 0x2bf64c188bc95f7 0x121c26d89df07d9) (w 0x2bac1374aff8b46 0x162457e4b018496 0x2c0e2d185c095fb 0x2c161258add13e1)) (q (w 0x342583c0a90af5 0xa22584c0190022 0x27942f34b0b80aa 0x1c1e3968706961b) (w 0xba2482c3b71209 0x136a587c51114be 0x2c4616b85a3130e 0x22fa32dc6a10cb5))) (q (q (w 0x168c26d49c7938e 0x2c5616b89989627 0xc241a789f70d49 0x17e42b385fa93ef) (w 0x14e029821a8bf3 0x151210dc50d0b71 0xbfc25645458a12 0xf3617e83cc895b)) (q (w 0x66a18bc2f9062d 0x14242a3419b8292 0x14a628385288a8f 0x5fa295c5070a55) (w 0x51c0be417f828e 0x6060a3818082fb 0x23622dcc58314fd 0x51c49445fb8b06)))) (q (q (q (w 0x24a62848aac91b3 0x62228fc4ff0a3d 0x5040c541898282 0x9260a182488317) (w 0xc7a184c2f10611 0xbcc190431f85e6 0x58e09f81628643 0x14f2183c2f1060d)) (q (w 0x4fc0b2453d8a02 0x59e09f816682cb 0x292a4d7c06d135d 0x15ac1474a4b852e) (w 0x27be28389ee851f 0x284a53fc1d91521 0x140429d4a918896 0x187630e800e8a77))) (q (q (w 0x3a309c613001d 0x19d40e4400f8c36 0x19d633b81c88c37 0x9220e4c67b0391) (w 0x1ac41a742498d02 0x19ee359834e8cef 0xd3a340c6b7069d 0x1aec1a746b18d72)) (q (w 0xe5e35f8396869f 0x1592359c7210ac9 0x1ce42d645658e46 0x195e3a586568b5b) (w 0x1592359c73f0d65 0x1bcc32545658e5a 0x195635086548c97 0x19da30dc7350c35)))))) (q (q (q (q (q (w 0x1cdc30946778e6a 0x19d639b86748c27 0x18ca33dc7370cf5 0x1c9432f46338e4a) (w 0x199639286648cbf 0x1aaa350c7250d49 0x1c4c00746a58e4a 0x72638981c8801f)) (q (w 0x1a9a340c7130d01 0x1b9c35646a78dce 0x1876373861c8d57 0x18e2356c6e70d61) (w 0x1a4c33446398d26 0x18d634986348cd3 0x8a349c8550045 0xbf4011435786ae))) (q (q (w 0xbe617c802285fb 0x8a358c7dd0045 0xbbc01146b790a6 0xbee17d802285df) (w 0x8a17fc2ff0045 0xd74011435386a6 0x1ae6407802286bb 0x8a35dc84b0045)) (q (w 0x217401146bf907e 0x1bce43080228dcf 0x8a389c8430045 0x1dec0114721909a) (w 0x1c9642380228e47 0x8a396c8270045 0x1e7401147358ec2 0x8601083608047)))) (q (q (q (w 0xd8239bc7e106c1 0x741b04017802e 0xd863fe8736803b 0x12b2349c7fd0d25) (w 0x4f435844ad829a 0x1ade3fd86b68d63 0xbfa177c7df05dd 0x1f5435c42ff829a)) (q (w 0x1aee3f886ba8d73 0x1b9a35fc7e50d7d 0x202437946e7900a 0x1c4e3f487128de7) (w 0x1c8a390c7f50e41 0x1fb439247238ee6 0x1cb63ec872c8e4b 0x8a39ac75b0e69))) (q (q (w 0x158412e40238f2a 0x13760ab84dc8e6f 0xbb239cc50f0991 0x914346473f932e) (w 0x96c0aa868d848e 0x8442c415584c2 0x1d2e4558017003a 0x156434b88c9096d)) (q (w 0x55c2888a3705da 0x3b407488588eb7 0x1dee2c684e28ec3 0x1bc4144479d8326) (w 0x14bc57a8ae68fbb 0x1ff60fd85d48fc3 0x854120480f8a52 0x6f40f68180904f))))) (q (q (q (q (w 0x20fe0ca84f3135e 0x16dc53c82cb04dd 0x257c12d42cb8ae6 0x260c4b045b78b2a) (w 0x165c4ca82e69087 0x2552425c2d7108f 0x12e427f81e506de 0x11fc356484d896e)) (q (w 0x14bc4184853890a 0x217611d899890ab 0x92c430c16f04e1 0x26940c882fc92bf) (w 0x203e40785d0932b 0x265e07680e90d71 0x128251bc19309c1 0x8e43ad4aad886a))) (q (q (w 0x2bd601b826c8eb7 0xc1a53fca7f049a 0x19dc0ac8b178d46 0x111c1d384b7096a) (w 0x155c2ac85a50886 0x234438c87030b8a 0xbb434b869b1192 0x27a258cc2390a22)) (q (w 0x299a58dc3bb0772 0xbb2533c5130752 0x14a258ecaa30d32 0xe1c4f44b1f83ee) (w 0x28401383b900be 0xf4c08084a1094a 0x2a8c492811d023e 0x1a6434e8651123a)))) (q (q (q (w 0x299c176848d0d2e 0xb0c3d08239088a 0x28643d88410fce 0x22021dcc05f1635) (w 0x21ec42080a11632 0x24744d6825a8143 0x16bc2fb465192d2 0x2c8e58a87be9643)) (q (w 0x9ba592c52d0aa1 0x268a593c24d14fe 0xea41a749a388da 0x144c2a74b29874e) (w 0x12944a485569657 0x2cb623784a09293 0x1ccc597c69f1385 0x21bc599c59b1663))) (q (q (w 0x2c8e11c8b22966b 0x2cde27f85010aa1 0x2ce60a0813f034d 0x39e073800f0c7d) (w 0x4041e980610771 0x1c3c28f43b9888a 0x1934080451f8d5a 0x166c546872e8e1f)) (q (w 0x2cee23684a0951b 0x161c5904b3d886e 0x2cb621b8b2c967f 0x187c5a0c0d701f5) (w 0x2d161be85289687 0x247447488c507a5 0x2d1e25086eb0dd2 0xbb25a4c4950e95))))))) (q (q (q (q (q (q (w 0x1a1a5a5c7330d3e 0x1c3c030805f1682 0xe9c3268b2d14ba 0x16cc2ea470f8752) (w 0x2d3e16b87cc969b 0x285e5568a170ba9 0x285c556c47b0f99 0x1a5434e88e9124a)) (q (w 0x182c45b8b4f05d6 0x12a429e4a178936 0x14540a98551096e 0x1c0438e867f0e22) (w 0x2cb43878b290cf6 0xb4c36b83a9074e 0x22a43ff87cd059e 0x14f650b85db10ae))) (q (q (w 0x4bc387c64d01f5 0x1b5c4a484a30e3a 0x110453347118b5e 0x14f438887cc94cf) (w 0x2a8c080453d942e 0x2cb45a18b288e23 0x1c44030805f0f9a 0x2a8c38c89251292)) (q (w 0xbac34c869b0d3a 0x215c45487ff0a7a 0x1cfc44c8a170b5e 0x10ec59d453d966a) (w 0x252658a87c08e23 0x21fa50bc37d0ba9 0x1cfc29e8b3b87fe 0x2d0e29784d08a7b)))) (q (q (q (w 0xe9c2524b518952 0x299c22283b916a7 0x299e1ff886e8773 0x215c45487ff0772) (w 0x247455189251132 0xbb434b86990d3a 0xb0c39f887f0f5a 0x1bc04f43b98a7a)) (q (w 0xea4252406f80fe 0xb6616c85e4813f 0x14f602f80db01fd 0x2d5627f85010a9d) (w 0x4fc0a284b70fdd 0x2d6607986f296af 0x216a1dcc2390771 0xbc417b8849148e))) (q (q (w 0x2d7622184a496b7 0x27025afc5a30e05 0x2d8e2218b6191a2 0x17025b2c5050b79) (w 0x161c2fe4b678b4e 0x2dae28c85c496d3 0x22da5b6c9c11169 0xbac16685df0bf2)) (q (w 0x128429684690c1a 0x1a7c38c89250aa2 0x2db43a387430e8a 0x177e45a85110936) (w 0x2262529c0f314a5 0x8e41dc8b330bbe 0x177c2218a668bbf 0xee4599887f116a))))) (q (q (q (q (w 0x80c10385e28773 0xbd417883d08bbf 0x2dbe125827296db 0x12da360c6770d81) (w 0x8744f84b718a06 0x2d925b9c1490a12 0xc0c37c4b6589fe 0x296c2de46f98a36)) (q (w 0x135228dc51b06ca 0x8045734a5b8096 0x1840804b75840e 0x2de637e872e96ef) (w 0x2dee2548599096e 0xf4c1ec83031635 0xe4c2684b7d96da 0x296a5c0c38d16ff))) (q (q (w 0x19343994a5b8092 0x2e1625484b49707 0x2e1e1b683710975 0x2e2613985730ba9) (w 0x2e2e28285010bc1 0x81610182050269 0x166a5c6c3710969 0xc9c26f4b8f9706)) (q (w 0x2e4e2548a5a9723 0x2e562d7850f0ba1 0x11dc25183890bc1 0x2dc627f8b70972f) (w 0xb9a5ccc51d0b7d 0xec17c4b9b85a2 0x2e7e254871e973b 0x2e625d0c2cf05cd)))) (q (q (q (w 0xf4a28ec51d13f2 0x7435d40a5814a 0x17125d1c0170042 0x1840d64ba583ca) (w 0x192c07d4ba782b2 0x40454b81ac9753 0x6b654681ac952f 0x2a361e080cb07c5)) (q (w 0x2e725d5c2cd0bc9 0xb4c1754b9d828e 0x13fc28184b4975b 0x2ec62d585e2975f) (w 0x230a5d9c02105f5 0x2972461c36506d2 0x1b5c2504bb58d4a 0x5c00e87128daf))) (q (q (w 0x17925dbc87d0042 0xb6a5dcc69511d2 0x1a7c17346918d22 0x2ef65dc82e69777) (w 0x2efe551869905cd 0x2c0a5e0c5b30bad 0x29fc17049cd939a 0x2b7c5808aeb14ff)) (q (w 0x292c0bf4aeb8b72 0x1a1a5e1c297149a 0x14f629e8b4116ee 0x11ec5e2c5a31425) (w 0x2f2621a8124978f 0x1ab2516ca2d05cd 0x29725e5c47708da 0x2d1a5e6c47708da)))))) (q (q (q (q (q (w 0x17fc49c4bcf888a 0x2f4e288855697a3 0x12925eac4430941 0x112c25043ab8756) (w 0x52c0a3826c97af 0x4041fd84a297b3 0xff42ba84e287f7 0x32c066802297b7)) (q (w 0xc8c1948bb297bb 0x2f7e59484a49767 0xbea5f0c3650969 0x16942de4be3817a) (w 0x146452f82ec97cb 0x2f9e4e582ec94bf 0xd825eec0bd17b9 0xbfc17d814b1446))) (q (q (w 0x12b628584ac97d3 0x2bba5f5c4090771 0xf4a5f6c47b05ae 0x2fbe250891f923e) (w 0x175a57acaf504dd 0x8842a24bf183ee 0x2cfe59f89e717e7 0xbaa50bca1717a1)) (q (w 0x17824dac5a3136a 0x1782488c4a11222 0x2c145e14bf58b46 0xae41374bf7852e) (w 0x210458c4bf98196 0x2fac43b888110f6 0xa2402a871297f7 0x160c57589f3014e)))) (q (q (q (w 0x292c13782970496 0x17fc43180a11786 0x21dc0ce85fb082a 0x2fec1dc82970496) (w 0x7dc53e40a197d6 0x16bc5828bf70ba6 0x2b82575c2970bfe 0x1f045fbc47b05ae)) (q (w 0x8e45ffc52f17fb 0x2bac44184ef10f2 0x6741dc887d0fd2 0x2865fd80a117d6) (w 0x2eb21dcc293102d 0x254c2504bad8456 0x2fee4a984a497d7 0x128a600cb7505d5))) (q (q (w 0x13418f4b819702 0x301602e81ba9807 0x301e1c4838509a1 0xbdc25a4b819702) (w 0xb7c1444c0985e2 0x8cc1764c0b831a 0x303623c84a28467 0x2742607c18d0511)) (q (w 0x304648e88d114c2 0x165a609c1e902c5 0xc141ec4c158e52 0x26f62ad89bc982f) (w 0x137c13fc27f09c1 0xf3260cc57d0bb6 0x18fc0724c1b815e 0x354143463f801e))))) (q (q (q (q (w 0x307e060826e983b 0x308629785a31199 0x6924cdc3b71335 0x16345684c238b12) (w 0x15642af8ab295a3 0x1bfc4c583d69567 0x2acc2e184b50ab6 0x128448783ec87af)) (q (w 0x1bfe1d685568b87 0x179a559c4750b85 0xb5c23d8c258a5e 0x155453284a4984f) (w 0x30ae1d283469853 0x30b654386a30611 0x175a513ca270b89 0x15fc2cf4c2f8a46))) (q (q (w 0x137c09584e09863 0x30ce23a84a28257 0xfb261ac7270b25 0x12ac2614c37919e) (w 0x88456d4c3989d2 0x30ee05d86b895b7 0x30f606680bd0d71 0x16e261fc199140d)) (q (w 0x2c2e12585831616 0x280c374855b186d 0x1540cd4a038946 0x13a4255812a986f) (w 0x13a42cf4c418afe 0x12a45234c438afe 0x119e1a88466948f 0x28aa622c57d1641)))) (q (q (q (w 0x260c2fc85f715b6 0x25de4bb83d4988f 0x2b624f5c2bf13d5 0x12a425b4c498192) (w 0x30ee0648c3a9897 0x10e423583bd0b85 0x2e965d282ec989b 0x10ae212842b07a5)) (q (w 0x2672627cabd0b2d 0x15ea628c2f105ea 0x2ea43454c538956 0x2db62218b6c9753) (w 0x2a6262ac44507b1 0x25bc12d4c5788e6 0x26c64d88b6c98b3 0x2de62ca8b790969))) (q (q (w 0x137a62dcc4f07dd 0x31762c2853f064a 0x2e4262fcc4f07d5 0xbcc1f74c618b16) (w 0x7dc0be4c6385ea 0x130626083e298cb 0x3112633c30d0995 0xdec2944c458bfe)) (q (w 0x31ae292817c98d3 0x31b617882f507a9 0x2fce2f98bf30bed 0xc342614c6f8afa) (w 0x12ac0ca8ace98e3 0x2af46314acf8656 0xf2405a4abd8b2e 0x3ae07580b9049e))))))))) (q (q (q (q (q (q (q (q (w 0x131a0fec1fd0a55 0x31641ea4c638956 0x31ce0fd852a98b3 0x1eea63ac2390aa9) (w 0x298c5474c7788ea 0x244c2f34a638886 0x31ee0a784ca98f3 0x130a63ec4750941)) (q (w 0x31962ba84c718ca 0xfbc1f5812f108d 0xbcc3dd8c35119e 0x6f263fc84105ea) (w 0x143c2ab4c818326 0x321620f88569907 0x317c63b841b1089 0xbd4179840b1082))) (q (q (w 0x31de2c7829098bf 0x239262fcc5f1909 0xa32642c45b0c02 0x31c1384c878326) (w 0x166c11d8b4a9913 0x322e16688469697 0x2d0a646c2251331 0x9ba5a1c2f705e6)) (q (w 0xffc63f4c8f8526 0xa4c0b889fa98ff 0x31fc4ce883c9923 0x6f24cec2f105ea) (w 0x8435f407380e6 0x31fe436801d002e 0x9b2649c2170a8d 0xa2264ac171049a)))) (q (q (q (w 0xedc62d4c978b1a 0x32662c284de98b7 0x2352504c58d1411 0x5f264dc4430b46) (w 0x8340c4403b8076 0x1e7264ec4d109aa 0x14445bc4c9f8956 0x74010872296f3)) (q (w 0x308a650c789002e 0xaac0ee4c239306 0x328e2ea85d103f6 0x329601b802f036d) (w 0x29e2346c68d04b5 0x1d40834ca7818a 0x91c016863e80eb 0x327a31fc25b04c2))) (q (q (w 0xe842a24c9f89da 0x249c51c4ca98446 0x275459c4cab8476 0x32b611c82eb13ab) (w 0x110c2e14caf8fa6 0xfb448188c49963 0x313e24382d7189e 0x1b725c7cb8f01f5)) (q (w 0x11cc659c8c10e1e 0x32de20487e6996b 0x15962b2874f0bc9 0x32d465cc0dd0f65) (w 0x8e459c4cb58fc6 0x32d265dc6731673 0x1f8a65accb7082a 0x2eec3aa4cbd882a))))) (q (q (q (q (w 0x156c26d87b29777 0x32fe46788e907da 0x292c13780a70d61 0x2c2c144818d13e2) (w 0x92c3fc813d0b72 0xba2660c2970b06 0x4d4048c0890122 0x1b7431c865b0f66)) (q (w 0x268c1c483ed069e 0x70c00485e7118a 0x330416687f70fb6 0x128425183670d2a) (w 0x32fe2398cbf0dd2 0x10a41a786390121 0x128c25083670716 0x1fdc3ed81c30012))) (q (q (w 0x196c49281350262 0x11ec3aa87530d3e 0x246652895e8013 0x13c0e1c4fb037d) (w 0x1fac0048cbe8fb7 0x160c27d859f0c0a 0x3c43f38009852e 0xa5c04887db0d62)) (q (w 0x31456c409181aa 0x92c07680e90d62 0x201c0488cae8fb7 0x86410a82df0f66) (w 0xb3414b858315be 0xb840048b268123 0x1f9c3d980d5059a 0x9bc05386b101e6)))) (q (q (q (w 0x27c452582970496 0x176c09e87f90122 0x260c0b48aea8013 0x1fe404889f104da) (w 0x86614b824b027a 0x12b43fbc2b1160d 0x6440c981dd0d62 0x92c3fc813d02d2)) (q (w 0xa3453f8b078b06 0x9b42c188070012 0x2444f8826f1496 0xa5c125813d0ff2) (w 0x5c465740098432 0x2444f8826d0012 0x92c3fc813d059a 0x35426c4009852e))) (q (q (w 0x1f6c3b88cc10fa6 0x24614b80090b72 0x1faa10cc41f0ee1 0x107c20c8771196a) (w 0x4f40488aeb100e 0x260048cc10ff2 0xf4c22184190fd5 0xedc07d8645123a)) (q (w 0x1f8c35880f30fce 0x2440180cb0192 0x3ea048c0a701aa 0xb3406a87db977e) (w 0x191253fc2971616 0x2efe22880fb1822 0x29fc35880cd0fc6 0x200c05380910f26)))))) (q (q (q (q (q (w 0x2a52048c0d50012 0x1ac44a18a7f895a 0x4f402a818d0326 0xa5c125826f0b06) (w 0x2a56528816f1922 0x1f4c11c89d505d9 0x201c4c18289152a 0x29e420c87eb196a)) (q (w 0x92c3fc813d0122 0x702048c2970b06 0x32da4eac02f09f6 0x200c5df87b301ba) (w 0x1fe400482b90f26 0xa5c2c1809115be 0x2c1a004ccbd027a 0x48c04d479382e2))) (q (q (w 0xb346564123813a 0x9b414687930fa6 0x92c004826f1496 0x16e414b858315be) (w 0x134a004c2190122 0x2182048c7f30a5e 0x3cc4ab4219819a 0x6c44c182888f27)) (q (w 0x1fe409e827114f2 0x6c614985890496 0x1cca4abc0d5171d 0x2a563e985951976) (w 0x2684048c4f30121 0x5140a085930e4e 0x5140a08090960f 0x2c1e58388068123)))) (q (q (q (w 0x25845dfc2cd1331 0x3ec26980d50a92 0x2d5c40384f30fe6 0x23244d084f90122) (w 0x1ccc39487270c9a 0x92c0a281410b36 0x24600487ff0526 0x1ac40c880ed0519)) (q (w 0x16240d880b9018a 0x1dc458382930496 0x24600487ff0122 0x19cc0488b390fa5) (w 0x243ff85930e66 0xa4c062895e8123 0x3b407486b08363 0x23242878b568fa7))) (q (q (w 0x164c21a87290bae 0x5c4364899b1006 0xa1c0de82cd04d6 0x1f8c358819100d6) (w 0x31c05c80c1018a 0xa4c04880090ffe 0x1f9c2c488070ace 0x25ec3f546c98b1e)) (q (w 0x1e41a3841b074a 0x12e426a83010632 0x1cc446489a1124a 0x4fc0a087290e4e) (w 0x16244038091028a 0x16343f9858f0fce 0x164c3648c910fde 0x21820a0c0090ffe))))) (q (q (q (q (w 0x92c0a087d3018a 0x6c43e941418526 0x1b2614989fa828b 0x1b240b48afd1601) (w 0x5040a287f9027a 0x31435846c98526 0xa340c886c90172 0xa4c1258141028a)) (q (w 0x7742568a4e8283 0x1fe409e816902e2 0x92c155826c828b 0x2e0c08046c98526) (w 0x1743f1c5970fa7 0x77413681ef0382 0x4f405481450d92 0x5043b880910ff2))) (q (q (w 0xa340c988bd15be 0x243ff82930496 0x7740f78af4828b 0x5bc01781c10d92) (w 0x22f40c881450d62 0x1fe409e828d15be 0x51614980910496 0x1b260b7802f0379)) (q (w 0x243ff89570289 0x313a0a2c1410ee2 0x1f9c3d987eb81ba 0x5142c4858f100e) (w 0x5043b880090ffe 0x64c53f80f4828b 0xb344b0828900aa 0x165c399869f05ce)))) (q (q (q (w 0xa4c125813d1286 0x16241f281451922 0x1ffc3d987eb100e 0x9bc0a087710012) (w 0x302c0a282930496 0x1ecc3f588070b12 0xa4c00487ff0496 0x6e202ac1410ee2)) (q (w 0x3c410a86b102de 0x2440c68adf0512 0x92c2c782930f26 0x5044ab87708123) (w 0x257a0a0c0090ffe 0x7723d9c293028a 0xf2405a82af14f2 0x50445e87b30d62))) (q (q (w 0x1f9c2c787930122 0x92c3fc813d00aa 0x231202ac1450526 0x15454a409191d2) (w 0x2aba004c0090ffe 0x11ec5a34055832e 0x24c41f6413d888a 0x51603181008283)) (q (w 0x2a02358c57904e1 0x12ac5c847b382ee 0x1fbe58684d28fcf 0x1fce2fe857107f9) (w 0x1fe62be86030b3d 0x200e2d184731309 0x201e2d184730bc1 0x41a430c44311cd))))))) (q (q (q (q (q (q (w 0x2a92473c0ed00d6 0x24c600487d712d2 0x138a4bdc30d07c5 0x305253fc1950656) (w 0x962498c7ff1262 0x2a562cb87330c56 0x41a09fc13f0286 0x110404f414380f2)) (q (w 0xa6c27d859e955f 0x32e407d4b078b06 0x1f5c552868b0c96 0x24c420f87710012) (w 0x24c62c1859e8ee3 0x1152552c2d705cd 0x156c4fe4b0d86ce 0x15259ccb97070a))) (q (q (w 0x25bc1e940558b1a 0x167e14d859e96af 0x24823b8c771196d 0x16cc50449218956) (w 0x1dc409f87fe9707 0x2612004c0090fae 0x317c3bc413f93ca 0x7f61bf81fc8ee3)) (q (w 0x257a1bfc2971615 0x15fc09547798526 0x1f5e2bf8c528257 0x239a3c9c58f0f25) (w 0x13b449047ff8532 0xb2e2d782ca91cf 0x285a37cc44d0df1 0x4441f49218b5e)))) (q (q (q (w 0x147e27f851e907f 0x14724afc587167d 0x8d452f451d83c2 0x297e2c48c46942f) (w 0x2482501c4731405 0x1b441f49218bfe 0x146e1b3851a907f 0x1daa461c44d1185)) (q (w 0x2162585c81f00ee 0xd3a59fc81f00da 0x13025c8c4370882 0x17542ec8b890ae2) (w 0x130606582c308c2 0x15c40fb8c6907c5 0xb0c4b28b890bb2 0x1ca2230c4610196))) (q (q (w 0x9724b2c5990ca2 0x17c0d54b8982c2 0x2461641ab830e 0x167e2c1859e9817) (w 0xf4c4b7c96f04c1 0x15ea608c5d1086a 0x3641f74c15895a 0x14dc33e4c2d877e)) (q (w 0x91c12285e10c3a 0x1454259825d0aba 0x28ec4e84c478012 0x28ee2ae85630b82) (w 0x15ea5d1c8971745 0x314e2d78c4f8b12 0xfb260fc29f183d 0x11ac1de8c5f81b2))))) (q (q (q (q (w 0xc1c3518677150e 0xc6c4f443078012 0x2446083eb01b2 0x19ec372848a8d47) (w 0x1b960668be28917 0x27a6372833307c5 0x2f8e2c383c707f9 0x32b623d84751105)) (q (w 0x32b43e084730fa1 0x27e64fc8702995b 0x14245144caf8a22 0x279e2ff89e69453) (w 0x806100820d0aa9 0x1ca431588c909b9 0x147a106c5990e66 0x32d62a7855503ca))) (q (q (w 0x323a65bc9131309 0x1d242f34c8f8496 0xdbc28a89548e93 0xdbe00484b9096e) (w 0x32e62d4847d0bc1 0x32ee06e847f07d9 0x255265ec6af0641 0x32fe004847d0906)) (q (w 0x1742660c24504b5 0xf8a661c80f0a46 0xd9c2504cc58aea 0x2429d4cc78946) (w 0x55600481548a77 0x2a1a426c0091099 0x240074a878012 0x184e0048612801f)))) (q (q (q (w 0x187a58dc0091635 0x24343461f8012 0x1876004861c8d0f 0x19fa33ec0090cf9) (w 0x2433c467f8012 0x186e004861a8cf3 0x72233ac0090ce9 0x245be41c98012)) (q (w 0x39e00480e696fb 0x14f24aac00912a9 0x2431f453d8012 0x26004868c8c7f) (w 0xb5c23d8a831255 0x332634086e08d1b 0x13ac3f34b0d961a 0x187433381888fcf))) (q (q (w 0x333607183ec9997 0x12ac0c984ed09c1 0xb5c5dd868c999f 0x12a429787ee9777) (w 0x19c543862e8fdf 0x9745c481570c5f 0x19e4332818899a3 0x279e2be89e699a7)) (q (w 0x2fba5a3c473168d 0x229a66ac46b086e 0x1c9266bc57d0afe 0x222c0108017003a) (w 0x336e30f834e99b3 0x2a261db8a890e99 0x6e266ec15704b9 0x138266fc1bf0062)))))) (q (q (q (q (q (w 0x33862bb856d09e6 0x2b7a0c7c149031d 0x184c4a04ce3852a 0x339606e8cb29283) (w 0x339e0e581d5058d 0x2972674c2931499 0x286a675c47108d6 0xa1c1458a1b831a)) (q (w 0x210a676c29b0b06 0x2b6250dc2871436 0x17f2677c0c5052a 0x16346434cf19306) (w 0x8661498218990f 0x33ce24380dd07d9 0x290267ac19309cd 0x1ccc394862b123a))) (q (q (w 0x33de2c68cce9483 0x1a4a67cc58d146d 0x2bd4137857b0152 0xc8267dc50b0a1a) (w 0x1a4a67eca5d0d4a 0x2372349c0e901da 0x141c6384cff8b46 0x1b041d74c718a16)) (q (w 0x340628c89548d83 0x30de1448c370515 0x31c2681c4731841 0x163c2bd4c7189f2) (w 0xf06285850d0782 0xb41304d058496 0x32f2684c9f71a0f 0xc6454e4cbd8c3e)))) (q (q (q (w 0x142c51b4a9d8522 0xec2614a378a12 0x141c0e8803b898a 0x2fc08341d18a16) (w 0x343616b87ca9a17 0x1f2a687c3b50af5 0x278c3e54d1188ea 0x344e2cd87330d3e)) (q (w 0x75c44b893b0989 0x76e285850703b6 0x24ee285850919f1 0x142c284858d19e9) (w 0x2b1656283e299f3 0x142428684910bf9 0x345468688b29a2b 0x345624c85fc9a1b))) (q (q (w 0x160c12586710519 0xb3406a82909a2f 0x346e39f88aa9a33 0x34762d2843d0b79) (w 0x307268fc4870f95 0x53c12c4c1d859a 0x348e29989549a43 0x349628585070989)) (q (w 0x1ad650c86b515cd 0x20742fd89bf1069 0x74444b4a198536 0x24c42fd829b1432) (w 0xc1e01683069433 0xb340cd87ef03b5 0x60c1e685b90032 0x92c68b857b0ce2))))) (q (q (q (q (w 0x22cc1af81d70a1a 0x222c09588a10bfe 0x142c2848a190c0a 0x28e466841d78b06) (w 0x193431589250202 0x1f842ae870d0e16 0xc143514671930a 0x24744ee844107aa)) (q (w 0x19c43a6874f1512 0xedc66a885109fa 0x32cc06c80df01aa 0x15744c2467188e6) (w 0x1b1c31588e904ba 0xc040a783d50da2 0x19c444b84c31a4a 0x21b41db81d7106a))) (q (q (w 0x141c1f28473082a 0x142c284812b1142 0x107c3c485ff1166 0x75e50c86051116) (w 0x21f2338c23512a9 0x225a0ebc1d70812 0x20d440e81d1137e 0x7460eb82970536)) (q (w 0x75e50c849b0c12 0x249443e8d1117a9 0x110c2e287450812 0x22bc288841510da) (w 0x180c44581d10fc3 0x298c4364a899432 0x207418083db0472 0x2a2444b81db0986)))) (q (q (q (w 0x141c286824b0af6 0x15f40e888af0a16 0x76e50c86031116 0x20d452a841510d9) (w 0x222c0e888af03b6 0x7460eb8a190c06 0x7440ebc4191115 0x1c14468870283a3)) (q (w 0x11ec3e541db8b46 0x74427d881c8c07 0x298e24c8c6e9433 0x13bc24d835f06b6) (w 0x1b5a544c50d03a2 0x10d454488b308e6 0x8e4283850d0ba2 0x22ca283c87d1432))) (q (q (w 0x22bc2888a891a06 0x228450c82390a0e 0x74427a889709de 0x17fc3f0450790fa) (w 0x74427a88970a0e 0x22cc57887ca8a0f 0x286411c887d0a0e 0x10240e884ef1142)) (q (w 0x1454289895483a3 0x7460e881d68a0f 0x5f20ebc9e11309 0x304c25a4037806e) (w 0x91412c47e18972 0x11dc29c85e084b3 0x2e4c1f48c9c8a73 0xc1425c49e18952)))))))) (q (q (q (q (q (q (q (w 0xb445d8415982b2 0x2a2611c8d129433 0x346a609c67f1651 0x31be40e823903a2) (w 0x128425184391651 0x36406f861e99a3 0x169e2d385be9a07 0x33e2689c3a712a9)) (q (w 0x26141f588a10632 0x233c63785a9077a 0x13cc49d4cf991d2 0xb342c78d0c9277) (w 0x345e14988bc9a1b 0x1f2c68dc0dd171d 0x34960e888ab0f12 0x222a693c5a31309))) (q (q (w 0x34a6692887d1a1a 0xa4c125879319f5 0x74442388aa8f27 0x13cc51b4cfb9a52) (w 0x34a611a82e4946f 0x128a49dc93b18dd 0x6243348d2b9652 0x50426980df0412)) (q (w 0x22844c2852f0ab2 0x214427e8cf91276 0x26844678c6f033a 0x1cc4492872711d2) (w 0x22ac67d87890b36 0x28dc637493b83a2 0x15540f2854e99f3 0x334c0c486691652)))) (q (q (q (w 0x134c2688209009a 0x14bc2ac85a90b56 0x163c67c88a1130a 0x214427e893b10fa) (w 0x23a44d08c6f033a 0x166c39787190e4e 0x24ee0e888ab19f6 0x33ec24d83cf0841)) (q (w 0x1341834d2d83a2 0x12a457384b509a2 0x22ac42884fd16f6 0x1534638889703a2) (w 0x34b4436873f0a96 0x233c39488c910fa 0xe9c66387271342 0x1cc449284a318de))) (q (q (w 0x22ac67d87890b36 0x8d439f430783a2 0x21b225ac1d11156 0x12d44aa8b2d07fe) (w 0xc1c3e582d3059e 0x331c1d38a371142 0x24ec45985890946 0x13f42cd8731124a)) (q (w 0x22ac67d8c6f10a2 0x1ccc34f82e703a2 0xc1e0e888ab0b36 0x237a44bc60d0be9) (w 0x237e284850d0c02 0x11a446f8d1f1165 0x237e44588af060e 0xb9a3c9c58f0f25))))) (q (q (q (q (w 0x164c399869f1a1a 0x237c43e81d11156 0x28943d548df9116 0x1e4c2bd82c3076a) (w 0x31bc285850d0496 0xc1c688887d0b1e 0x8b4660867c8a17 0x12d42aa8bcb0f27)) (q (w 0x214427e849d0882 0x1c64399862b060e 0x744455859b0e5e 0xea40168b1a896b) (w 0x12941e983d91482 0x13f423b852f096a 0x33e4450892510a2 0xc1c688887d0b1e))) (q (q (w 0x3ec08080430e62 0x1ca448e850b106a 0x22ac2cd87330c9a 0x17f225ac78903a2) (w 0x21f4459858f154e 0x14242868d11096a 0x1ccc34f830708d2 0x22bc0e888ab0b36)) (q (w 0x344418344b591be 0x341443e44fd91be 0x13f625a886d09fa 0x142e1838d1110f9) (w 0x18ac1e0824304b5 0x744455859b0e66 0x21b427e88350a16 0x155a1e0c8df096a)))) (q (q (q (w 0x8cc03344b586ce 0x16f41b3854e8467 0x1c6439488d10a2e 0x34840db44fd8e5e) (w 0x33ec30183068a17 0x161c30685f28c07 0x180c4598d2510fa 0xc1c23485090a1a)) (q (w 0xf0467d849b0b76 0xb4433e430783a2 0x2ac446e43c185aa 0x180e34f8aa48be7) (w 0x106c18347898e66 0x9840a881548f57 0x21461c7834e82ab 0xcd619e83350995))) (q (q (w 0x2b2c349821910d9 0x92c18381d11156 0x1a4e3d5888a867b 0x7444558a891165) (w 0x309c3e547ab903a 0x1a4c2cd872711d2 0x321c45081d11156 0xa7c459824b067a)) (q (w 0x134a19ec3070f56 0x14bc4c287ab8ab2 0x23a434687ca903b 0x1a4c459859b0e4e) (w 0xcf441a81d11156 0x14341668d14867b 0x16241af835b0a12 0x1a4c24d833d07ca)))))) (q (q (q (q (q (w 0x166c399869f05ce 0x342a0e8c1d11156 0x111c1d5433d80e2 0xd7e1d38b9086b7) (w 0x83e104820f09a5 0x74443e840b060d 0x18ac48e861083a3 0xe4c1c38554860f)) (q (w 0x1426070876e8757 0xf42286c6011641 0x1c7a1e8c303171a 0x71e28281c70492) (w 0x2974351831b16fd 0xedc0078687038e 0x114a007c9a1119e 0x114a0e3c6810dc2))) (q (q (w 0xfac681842b0dc6 0xbc439388cf07de 0xedc1e983d506da 0x114a124c729123a) (w 0x18d403346118696 0x1a3668d87b68d03 0x1a4e06f805f01fd 0x12841c2843714b9)) (q (w 0xedc25183eb198e 0x1b7c1c686768d47 0xdb421584530492 0x24741db83d307aa) (w 0x340c5c842498e52 0xf4c2388b8f08a7 0x1664394891d076e 0x1b861788c0a8dbf)))) (q (q (q (w 0x1f2e11883c105cd 0x27da41ac02b1815 0xfbc07e838d0056 0x21f6015810090db) (w 0xf54399864d0dbe 0x1664394891d076e 0x222e599868c8dbf 0xdb4460842b10d9)) (q (w 0x21b61db83d307aa 0x229a450c15704c1 0x22ae146858d0b12 0x22be27f85050b7d) (w 0x228241ac8350201 0x346c3dc48a18c56 0x237e06e87b89167 0x214249dc15d04c1))) (q (q (w 0xf042f285e7084e 0x24ec68188518c3a 0x37c06c836d060a 0x29066818b8e946f) (w 0x1c7a0cfc19f15cd 0x109c65c8321099e 0x3282267c8e90696 0xa544bf4a89891e)) (q (w 0xa544d44acb8182 0x2e3611c8b3696ff 0x31be2cc872f0e32 0x1ec2428c61f10a1) (w 0xc0724c719596 0x1dc45c889f70c82 0x3092001c43706da 0x2b92579c81d15e6))))) (q (q (q (q (w 0x6642714ae583a2 0x16845d5828a9943 0x92c5bf4bab8ace 0x31c6638878e99f3) (w 0x33ee1c2838f0a9d 0xb62682c15104c1 0x16a41a742d98b56 0x342e2f385e5071e)) (q (w 0x96a686c5370bcd 0x16241484d11848e 0x8a611486789a2b 0x347e226843d14b9) (w 0x348616782d30cf1 0xd243084d2585c6 0x82410581328693 0x34b6118873e8c23))) (q (q (w 0xf4c1ea836d1815 0x34c62ae85bc9a5f 0x12d2699ccad1121 0xeac21281c706e2) (w 0x52c0a48288896b 0x34de07687249a6b 0x1982000c00113ed 0x1b9a69cc3090d4e)) (q (w 0x121c3dc4d3b81da 0x15be2b784c29a7b 0x320a1b2c3650949 0x7440ee4c83874a) (w 0x27d60e889f483bb 0xae215ec1d10579 0x7444f642b983a2 0x183e0e8860e93db)))) (q (q (q (w 0x260a46cc1d111b1 0x7444f8498383a2 0x2c160e88b0493e3 0x210a57ec1d115f9) (w 0x74400b484383a2 0x760e8801c802f 0x2fe2010c1d10041 0x7445754bf983a2)) (q (w 0x2ece0e88bb295d7 0x328a52fc1d114bd 0x7446114ca383a2 0x33b60e88cec9847) (w 0x63a678c1d119e1 0x74450d418f83a2 0x286e0748d3683a3 0x33c269bc0170e59))) (q (q (w 0x3041384d3f95b6 0x20b43d1824b052a 0x8e45df4d418f02 0x16244c185f6977f) (w 0x1e3430085af122a 0x1dcc3bb87810f1e 0x2ccc44587749a87 0x1ca446885c49117)) (q (w 0x29ea6a2c5110b26 0x7469b4d4780ba 0x51c1384d378042 0x8435c4d498296) (w 0x296c64e4d4b802e 0x353602383ee94b7 0x353e14a82931115 0x318a6a8c077068d))))))) (q (q (q (q (q (q (w 0x12143dc4c6389da 0x35564d985c09aa7 0x27c269ccd3902c9 0x148c2e94d5783fe) (w 0x16bc2c48d3e9ab3 0xec419288c69a7f 0x357615e890c9ab7 0x1ef26afc41b1059)) (q (w 0x27c26b0c01f002a 0x352453c8d3f9a7e 0xa226b1c24b191e 0x14a44c183530322) (w 0x175c5ec816902e2 0xb0c50a8a1d19d2 0x14a62d785890496 0xbc429486df0ed9))) (q (q (w 0xedc44587cf07aa 0x11142218475086a 0x266c2c98729123a 0x2b2c3e74d659a9e) (w 0x110c2228d650f22 0xf526b2c99b08ea 0x346c3e14d67860a 0x35946b5c7811ad3)) (q (w 0x5bc50d8afc9adb 0x34fa50dc7ed02d2 0x11444478ce90582 0x35b407b8a1b1a82) (w 0x11a459988150fda 0x353c1258d651336 0x350620d888a9a7f 0x321c0c184d70f8d)))) (q (q (q (w 0x1c9c06a89a1051a 0xe341c9859918b6 0x113421287bb0916 0x353c6a085891336) (w 0x260c6074d6d8496 0x323c15f82b9181f 0x35be2c4824b057f 0x35c60a486bd0519)) (q (w 0x260c0b48c8d036d 0x6440278289059a 0x92c2c48d7101ea 0x346c3918191051a) (w 0x35046b780bb0192 0x359469f8d6d1ae2 0xf941258d4f0b12 0x350668d876c991b))) (q (q (w 0xb7c4c182b912b9 0x35b46468d4092bb 0x266c69f84511aca 0x2dfe0c88b7e991b) (w 0x323669f841b1919 0x297a6a0cd1b0f9d 0x92c30089151ae2 0xf946a18d410b12)) (q (w 0x34fc646841b1a9e 0x11a44cd84351aca 0x34fe54f882c991b 0x2a7a6a0c6011ab9) (w 0x346c2454d43991a 0x354c6aec99b084a 0x11346a188250eee 0x20b420d8c8d1336))))) (q (q (q (q (w 0x328a6a9cc8d1a86 0x16bc6b2c5f705be 0x354c41c86011adb 0x1f642c48d43105a) (w 0x266c21a8469191a 0x350e06e80fa991b 0x113422184250916 0x35be24287c29aa7)) (q (w 0x258a6b9c2cf12a9 0x12cc000496381da 0x91c01685bf0d0e 0xf5412d82610aba) (w 0x113421283b71a3e 0x1ccc31588450003 0x164c39488d1123a 0x35bc646899b0886))) (q (q (w 0x1dba6b7c99b0886 0x35d662884750dbe 0xf546bbc87d0491 0x35ae6ba8d6a9af3) (w 0x35d609b8b4b0eb1 0x15042a782bd128d 0x16bc2c485fd0a5a 0x164c39787191916)) (q (w 0xc146888686928f 0x35d2688c91d07aa 0x27da6bacd6b08ea 0x344407487bd004a) (w 0x18ac5a5875900ea 0x24741db83d50e66 0x35d43ff82990e52 0x164c2208a5d0f6e)))) (q (q (q (w 0x1dc42388425191a 0x35ac599899b01ee 0xc743694d7b88ea 0x251c3ac87c700ea) (w 0x1ffc6b08d7b1696 0xedc3db82991aea 0x1c9c467849d086a 0x11d44cd85930f9e)) (q (w 0x2ccc2348d6f1ad6 0x1ef4645896280eb 0x2dc05f87b70532 0x35ac23a8b3300ea) (w 0x266c23a84450f22 0x71c1b6899e80eb 0x1dc421287c3090a 0x1d46b7899b01ee))) (q (q (w 0xb4c4aa46d39ad6 0x211c12281e10fff 0x18ac12d82610e7e 0x113c4a3c5930e66) (w 0x10943e184850da6 0x3dc3b88c8d1336 0x59203ac0751ad6 0x2a1c25981e90cba)) (q (w 0x9842ae802d0b7e 0x37c06c89650b6e 0x18ac468876f1666 0x164c399872918b6) (w 0x3234212848b071a 0x266c22680750936 0x31b46bc46d398a2 0x1ccc394864d123a)))))) (q (q (q (q (q (w 0xedc369876f0b32 0x922369c0750936 0x233c4368d531ace 0x1c9c55e864d123a) (w 0x166406e87330e52 0x1d424d899b076e 0x44cd4249890a 0x1ccc3158771090a)) (q (w 0x166439488d1123a 0x664686d30492 0x180459082df1a81 0x1db42c480010f1a) (w 0x11a436982490ee6 0x603a899b086a 0x2403e822b0e7d 0x193c088811b03ce))) (q (q (w 0x98401686870c6e 0xfbc06f80d91982 0x31b41ea848b071a 0x18ac32a891d119e) (w 0x166439987290e4e 0x126c21283b70ede 0x42278c8d00ea 0x1dc44a3422b9336)) (q (w 0x113c11584851a36 0x32344cd84250002 0x33a2000c0750836 0x12143e8407582e2) (w 0x357420d878e8457 0x2244226885f0456 0x926000899b0886 0x8ac0e3836d07a9)))) (q (q (q (w 0x266c21283b70232 0x8ae000824910be 0x22740c48d5700e9 0x229c33189e109ae) (w 0x3640158c870c26 0xe341c980d501be 0x35741ea8b8f0202 0x353c11587b1089e)) (q (w 0x2ccc41183b70496 0x193412488b91012 0x2684394891d0e66 0x1e3c36f85990e4e) (w 0x8ae4cd800110be 0x1ccc32682491aed 0xf54000885f0dbe 0x1664394891d076e))) (q (q (w 0x79c049807c8493 0x444166811b05c6 0x64c31b864f0522 0xac45386870b1a) (w 0x914080826109a2 0x92412d82430ac2 0xfbc06a80df01b2 0xdb46ae838d0726)) (q (w 0x8ac41d8d1b07aa 0x247446789a10dbe 0x1a7c326862b0caa 0x166439987290e4e) (w 0x266c21283b70f1e 0x442f8b331046 0x24e1f28cac80fb 0x403e89350002))))) (q (q (q (q (w 0x1cc44928bd48003 0xf94210407d8b36 0x44624d83cf0b22 0x2c840d2839f0931) (w 0x7464c181d08237 0x1624060895d1a2d 0x20143d788390457 0x202a124c12d1042)) (q (w 0x20ba171c7971596 0x1a8c3438523060a 0xf543dc80e10bae 0x14a43ec81d1058a) (w 0x12c06a80f70ee2 0x122e2d783b707d6 0x2bf4160816919d1 0xb8c24587990f2a))) (q (q (w 0x2ccc06a812d0492 0x1cc44928729123a 0x2b042c98727119e 0x2fac2228443086a) (w 0xf52124c0010222 0x38435186871a0e 0x1ccc31587710f6e 0x1cc44928729123a)) (q (w 0x1c9c46783eb0096 0x3dc56083b70b26 0x44400082491666 0x4dc2e481d08917) (w 0xd1c27c87670fe2 0xc0418c80790532 0x34441d2891d07aa 0x1dc41f584a30d46)))) (q (q (q (w 0x1ca406a83b701ee 0x2b0402587330c56 0xedc39388cf07d6 0x28e424581110492) (w 0x42c98731124a 0x13e468887a48933 0x128c35183a5068e 0x1cc449283d50602)) (q (w 0x111424c80790632 0x1ccc3158729123a 0x233c1f58ac10096 0x9241db85930e4e) (w 0x3dc3b8800117d6 0x12da088c48b0222 0x26ac3c04249829e 0x52c0a489a88917))) (q (q (w 0x122e2458ac08933 0x14a63e780dd0f19 0x1db405d80c90e45 0x18de3b6895d0b93) (w 0x5d44ae80bb0f79 0x64431b80dd0f22 0x92c0e888bd051a 0x126444584510b12)) (q (w 0x14a20bacac101aa 0x12640ba81d1122a 0x122c4458ac101aa 0x444000899b086a) (w 0x1ddc46f8ac082eb 0x1dda0bac00102ea 0x2b046a7852991be 0x8aa0bac00102ea)))))))))) (q (q (q (w 0x20543f687a3053e 0x2b0406a8b330836 0x8ae6af899b08a2 0x2bf450d82c104d9) (w 0x35414f87ed0496 0x2ccc40a888f1582 0x193e36d83ea8c6f 0x444115841b0c6d)) (q (w 0x5d46af81750002 0xb469741758222 0x444000848a8457 0x16fc2598d2e8917) (w 0xf542ae8247005a 0x18de1db825b04c2 0x2474399862b108a 0x12c2cc872911a2))) (q (q (w 0x148c16285d68cc7 0x344421f88850f46 0x134c299867912aa 0xa3444381830636) (w 0x90c2b08245190e 0x16bc4d0884504b6 0x1fb40e881df0b12 0xdb421a829901aa)) (q (w 0x1ca448e83d307aa 0xfac0258663111e 0x18ac1db8727119e 0x2ccc40a85990e66) (w 0x5d4088848b1582 0x1118002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4649124500410211164245),(1,144296340892049234050952912644575064154118),(4,762603103169222970812621963268),(7,37726159635387299315964970111592729404921029378052),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(27,810742502202318997),(29,71335183677961894102401192),(41,13825794191),(42,1071984270167023791),(45,7305671843998910709895),(55,7674638256169058181253),(57,8560118005452542083205),(58,125906699329705),(62,563016480385122389),(72,1860056471401291838),(73,139644487065687),(79,193520556802125),(80,8412530502476195242009),(82,1531274456545288211),(115,25994340227052891329839108),(117,968373436022988947),(135,1279072877815259165),(136,77077285709297712383058005),(141,633902378470275643323539177662),(145,62870636581021727692275848),(149,9187550532977523703905),(150,101715093651496),(158,4685909890619486232605),(159,1616862093402497118),(160,115465033918161135642271766),(161,6789163015433339715732),(162,153934379556881),(170,93091199117336788429250566),(172,13134536697925339521029),(177,10773132750418941878276),(178,10773348923201055662084),(179,10773348927599370608644),(186,77073670124933019561795636),(190,810742502202318980),(191,1026915284316102788),(192,1026919682631049348),(196,1324083581899038726),(197,1324114368627269638),(199,1040433780048076967),(205,1035923583082487942),(207,108202919603131817482592293),(210,9445881522749001547966),(213,10920936384940078211079),(214,544961945942654984),(216,99517144965253),(225,9187307307807158878344),(227,2515281263158786803703400460992540),(228,1806001728584532012),(232,9408668234492650209430),(235,38387896242240905932324934),(237,197370861035621),(238,102266259734690),(254,16913375373),(256,202315508604967),(258,10551960975468025602070),(262,544994935318159401),(263,1612345298024652847),(268,959366238378991749),(269,1144052860663316666),(276,14610298719827592052777),(277,6896266878942124263820664246517766),(281,96723805652725226688004100),(292,1603372184301772898),(300,169328750534692),(319,616568497283720817802066059390),(323,104465954029718),(327,8265145763751085457574),(334,1153058410315186329),(345,1108009767241474203),(346,2555846082063747991168796903096350),(348,851279847053607069),(350,1139514621251829917),(351,5172623571047770590563077618638996),(357,9408969982265559056532),(364,1720444882952609823),(369,9334809190150560874524),(375,80273342496835),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(387,15976758422209103831069),(388,1459221259950268420),(395,1026937276964839556),(399,1468220762757849094),(400,1468229558850871302),(410,1062975419496824969),(411,436900846606368797),(414,55616823422432118175875205),(420,12839492374438441771036),(423,15053020595190753755202),(425,923326993851793540),(427,932334193106534532),(429,1585335794821341201),(430,986377388634980484),(431,123314344747336099095519298),(432,119860593524899),(434,1585320401323008069),(439,59152795997940253360276976861945643044),(447,136901949825159),(459,126941269766614630185615374),(460,3137893),(469,202316515500080),(476,1026922432013565992),(480,1819524075560099884),(486,981902380739747986),(488,107606942186589563183054925),(491,114852565035852490252918852),(507,136904230830164),(509,436900846270357512),(533,186923352809557),(553,17614238568164834107961725334996574212),(560,9445872501803636400285),(563,8265136760400524206236),(582,3221430294),(588,140200081907862),(598,15436906723),(602,7464233775313633912863685140152348),(608,9445872502353392214173),(615,68628007662391953244709155911043006470),(620,2751668246),(621,1720444884831887391),(622,13135468948546837192745),(626,1071984270166769830),(638,1697925787183595597),(643,269902968825080357342314709038),(644,684594973726924819),(645,762626681281511635831277133874),(646,9408979023552627589310),(653,14021128846212858519629),(654,14021128846212858257453),(655,307042076661112988414421516332),(660,810731501649297431),(661,138554371571884),(668,14093884496543895789647),(669,314470321470415540720478142508),(670,14647975838707683155993),(674,131407076245678),(675,139654017433774),(690,38387896219722907459764274),(695,1130533264413204676),(719,140754200363177),(723,208915598770235),(726,14905536733288342437946),(731,8120606770),(732,136901949825174),(737,3579091739247999860758),(739,12618144956902162473030),(740,6678405983748827086872),(751,1720444884831576111),(761,115465624213971494951764030),(764,1153061708313116862),(765,140754200363189),(769,29059178527),(775,9334881263145949913236),(776,10551960974367977103386),(777,1769950938648330244),(778,117656267702335),(779,8560320698775009263749),(780,235303877705781),(781,1751958533056086060),(782,1823994134176776196),(783,1842008532686258180),(784,7748447747163028619411),(785,229256563753013),(786,29140413784086),(787,22884630576),(788,68725651447861),(789,3547445),(790,1134975282328625239),(791,19948751844240868136501252),(793,3252489),(794,3350793),(795,7708157541706249007891661988470790),(796,3350799),(797,102768066315863741914849362),(798,3252503),(799,762591920605391526695320870918),(800,3350807),(803,3579091736498750930966),(804,9371909852130196578344),(805,3514649),(806,3547417),(807,1932095923027591238),(808,229253879201845),(809,3514653),(810,3547421),(811,3383583),(813,3547423),(815,3252517),(818,3252519),(820,3350823),(822,1126035161941188755),(823,3449129),(824,262470492037476332793191866414),(825,3547433),(826,1769972931565568044),(827,14352044320389790793794),(828,1783483730447679532),(829,14499618272979467206722),(830,1819512527466643500),(831,1842030525603495980),(832,15089616805076205092868),(834,3506217),(835,1787965337157812228),(838,756671263690522649),(840,14757962747159198941214),(841,1261055727171215367),(847,3547457),(848,3252549),(849,8032705816200787119291908095647810),(850,3252551),(851,3318085),(853,3318087),(854,14942340130748496445506),(856,950360688592978068),(857,1878068121400131634),(858,33249260523574189116170278),(859,80273342496875),(860,756685010740740136),(861,1026900988382969956),(862,117658684162199),(863,954843394345042004),(864,262472305868950137102397882384),(868,70124486754712069675851909),(869,6641584539998488272936),(871,12581251468754743345222),(875,53332622934064),(877,3514711),(880,3689691126247949647876),(882,7859209291242790887558),(883,1134987379439861884),(886,53332488618032),(888,76169374120719644240347284),(889,1143994578694602878),(892,1878069770868924493),(893,3449189),(894,3481957),(895,1657384043010195473),(897,208915598884965),(899,3449191),(900,3481959),(903,29058342934),(904,1585336894333083677),(905,963850593599782998),(908,3481969),(909,1107986675348791319),(911,1860053722890649650),(912,1035908187637710950),(913,684627416702812184),(914,1008886589873487968),(917,3121529),(918,810728206269186100),(922,657604719426961424),(923,169331434889252),(924,1031448572636463213),(926,1612349146651058246),(927,991280),(932,4685968442363652587568),(933,1117012568181407864),(941,68726255165481),(944,1116976830361927800),(952,548888),(956,99517144924293),(957,1044962122311188646),(964,25301082143),(969,14906356378520221261868),(974,1044962122311188649),(981,1612356293946564646),(985,9335097462319832539309),(990,80273342496798),(997,14906410433264178569257),(1001,25300246536),(1003,9224493560170953719986),(1005,4160954390),(1006,623996135526955026768748314772),(1008,881501563282706316697627066372),(1009,8120377352),(1011,1108016365720871127),(1013,572023678968258585),(1015,4685936921015491215398),(1017,631423777755100336306609701014),(1019,74357276694911356073320595),(1020,1148554809748234424),(1022,9445872513899875238061),(1023,2150158270771006118244577152696351),(1025,14093884498193163231319),(1027,14093884498193632993367),(1031,9445872513899271258316),(1038,14094924830806597419046),(1043,105015240130704),(1050,693276647949519203536579215366),(1055,8523422683936004055175),(1057,9408668237791386419350),(1059,991294),(1061,8523816991),(1062,59152694578462176571797440854736879652),(1064,4259615213975922577705459674760036294412255236),(1065,122407650373614628820762655),(1066,1035926878865449012),(1068,1116972980930379896),(1070,8120680465),(1072,1531292599292977237),(1078,56831393532348857358355310152226381846),(1086,153936258605061),(1093,92369178271831),(1099,631425591586668726654827495614),(1104,238051045842985),(1109,6789203551128319410278),(1111,25502392427),(1113,810714459219066905),(1117,12618036870511105556559),(1118,1107989974287294614),(1119,1720444885033271358),(1120,1540282755446382614),(1121,14021056788617746849869),(1122,1720444882952806462),(1123,8523332619641111781512),(1124,3416421),(1125,196270208417840),(1126,4686022494357153366064),(1127,3383639),(1128,3416445),(1129,3121505),(1130,4612235516962065334364),(1131,4612235513113774637133),(1132,105015844151461),(1133,1071984270166614182),(1134,1720444884832018494),(1136,1265563178176757782),(1137,1540282755446104086),(1138,1153061709319864540),(1139,127008962699433),(1140,3383679),(1141,3137917),(1142,4612235518062315143248),(1143,20670210101),(1144,1148557009912430812),(1145,1612349146651205702),(1146,98964100251700),(1147,8053751832),(1148,83570937462808),(1149,136349710483552),(1150,10268639328),(1151,8053850136),(1152,98966314844212),(1153,3137657),(1154,423388948346871830),(1155,1535779155818987590),(1156,139654687866976),(1157,1044961022799618212),(1158,1153061709319733436),(1159,2892119),(1160,4686022494356415168604),(1161,210562987049040),(1163,123155570753620),(1164,10268442708),(1165,33249260460539738727956502),(1166,3416405),(1167,194069977014354),(1168,1148557009912176828),(1169,9076843046387410722982),(1170,3514721),(1171,23689936944),(1172,139654017376430),(1173,4161183794),(1174,20737146928),(1175,3449173),(1176,140754200363192),(1177,235303877951580),(1178,139648245416032),(1179,10268442654),(1180,1153061709319864508),(1181,169331569106989),(1182,3137857),(1183,1148557008301686972),(1184,19948382936384840604368900),(1185,621503028255454755554388623508),(1186,98966315139124),(1188,963840147366527024),(1189,7748667831708851914846762539794462),(1190,6198795141428650868776),(1191,3137905),(1192,3023207),(1193,2891897),(1194,262470492037476332793191841836),(1195,10134429721),(1196,846777897163399315),(1197,959370087072440467),(1199,77380661434351023514378446),(1200,1148522370933604502),(1201,855785095612801159),(1203,21476401200),(1204,3416373),(1205,101715094102056),(1206,1531292598621872157),(1207,22884556836),(1208,187470289715236),(1209,3136315825087020679204),(1210,10268639318),(1211,3984951637365402255428),(1212,3726683702387559399460),(1213,1031445275242807444),(1214,1071984270166769833),(1215,1139511872942481556),(1216,855785096015585430),(1217,140200551743650),(1218,1720444884832018526),(1219,25703202864),(1220,2531376),(1221,3514709),(1222,1148557009912398008),(1223,9297843613625530097688),(1224,1044936279962443912),(1225,3449209),(1226,63777626147688221615734916),(1227,756688860172288040),(1228,8120680496),(1229,66526628208725),(1230,991299),(1231,66526292648004),(1232,3383655),(1233,1720444883154198590),(1234,116010826121366),(1235,9335052421375286984858),(1237,1008859098927800343),(1238,186922681532467),(1239,1040432680804884615),(1240,563016480385048643),(1241,169333045501988),(1242,572025879065509936),(1243,1279091020159754252),(1244,968375086901149846),(1245,118209849352345),(1246,68727597662291),(1247,6778429481),(1248,208915598712924),(1249,2621481),(1250,2621617),(1251,4686036011753105244222),(1252,136901613223960),(1253,3121473),(1254,69827377725502),(1255,2793769),(1256,1531292598487629853),(1257,2621457),(1258,75262421465556245397282949),(1259,1044961022799683748),(1260,684600476050317336),(1261,1585336894333091927),(1262,3449175),(1263,3137879),(1265,175930383663135),(1266,3137895),(1267,1148557009912447198),(1268,66498779337645340180627590),(1269,1031425481885720733),(1270,9298203974172413624516),(1271,76171071437359852419358856),(1272,1139514621721690274),(1273,17047216301),(1274,76170886956420413016080517),(1275,262473514794756239832709087236),(1276,14021128846213328445476),(1277,101167217803412),(1278,12618144956902162448454),(1279,1589821251701588036),(1280,9335097462319832735940),(1281,4685909891720205819926),(1282,9408947487359716966578),(1283,1121523316177813670),(1284,1126026915603955899),(1285,841870561897736548819600580690),(1286,209463475421276),(1287,3121495),(1288,117657945956485),(1289,563017030140936284),(1290,1139511872942481555),(1291,8389361709),(1292,210015244632123),(1294,1139511872942481541),(1295,3579091739247999860806),(1296,1711437685778645084),(1297,9335160511064878760114),(1298,1531277205324840989),(1299,563009333559525456),(1300,9408915964908889538722),(1301,1148555905367113890),(1302,68727664902206),(1303,68727664902192),(1304,136900472635432),(1305,208915598884909),(1306,139654687866964),(1307,2341883671007130032937403893526434611734829856631539572759),(1308,193520556818449),(1309,563000536660860957),(1310,1711554783766872149),(1311,2809904),(1312,15089981635682510249988),(1313,3121509),(1314,1711436586065633372),(1315,1603350193733673028),(1316,18791718937),(1317,136901815607429),(1318,103366442524836),(1319,9076816013242425368754),(1320,136901345706132),(1321,1117010915222388856),(1322,68725986992181),(1323,209463139803218),(1324,4612235516961729716306),(1325,108209708004949294739423255),(1326,14610298737421724516418),(1327,77380661294714143345311906),(1328,208915598639187),(1329,5192928283521914412884799887425742),(1330,3023201),(1331,136353871233108),(1332,9408947493954839863391),(1333,9482747975546707083364),(1334,2531609),(1335,20736843784),(1336,954810955395702807),(1337,12545173125541533229092),(1338,1878047778421514276),(1339,238045945315336),(1340,828761849185280148),(1341,3394583760612538630152),(1342,136901815607460),(1343,9076843046387410346119),(1344,9335097462319832473764),(1345,1720444882952634419),(1346,414377900465397782),(1347,1751936540138848260),(1348,77077323039681759478480920),(1349,572025877857714205),(1350,8117535783463230546077),(1351,3407920),(1352,563017030140936221),(1353,436895898602438685),(1354,66524010659876),(1355,216195324518277128),(1356,1585320401457291293),(1357,2941269),(1358,846825343151766330858523050071),(1359,810701265616691252),(1360,3375145),(1361,3449113),(1362,21475876895),(1363,2621631),(1364,1107994922089595015),(1365,34088081891350),(1366,1116962534630105183),(1367,193520556744781),(1368,1612356293946564678),(1369,3579082729299630088214),(1370,9076838540034976899143),(1371,1144052858179518559),(1372,1040435979876712623),(1373,69827377963100),(1375,544987237797478422),(1376,544987237797502998),(1377,572025880273731646),(1378,881479806750528373025441333284),(1379,846777897163235461),(1380,1035944471051493460),(1381,139100368904345),(1382,1022420481855627428),(1383,9408884439714383601799),(1384,1040432680938946695),(1385,139650796069038),(1386,1711436586065502237),(1387,1135011021691650204),(1388,8449437547608159715461),(1389,1108016912322150575),(1390,9445881522744840306863),(1391,1107986675551035542),(1392,572017632124321840),(1393,572013783833624624),(1394,76473819184912146277613718),(1395,1612349146651205670),(1396,1040435979876737174),(1397,77078356174455570609537186),(1398,563016479579717661),(1399,572013783833624617),(1400,572013783363747871),(1401,115465624470698665555320926),(1402,846777897163571333),(1403,1657394489109307440),(1404,29058646064),(1405,1107986675349635135),(1406,9408668239440653861014),(1407,4686035992509906411542),(1408,9372053976120003051668),(1409,208915733127260),(1410,77380661434328480975593634),(1411,17181909161),(1412,954848893111279751),(1413,1116968032187777040),(1414,20605184100368234344513846969725632540),(1415,563005484933038128),(1416,572025877991653407),(1417,1720444885033213983),(1418,69827108929567),(1419,1747442840008957956),(1420,4612163455519736479785),(1421,262468981064678267941168398340),(1422,2302000),(1423,130307430383781),(1424,9445881522749001416894),(1425,954832948111769641),(1426,202326179414064),(1427,8412562077158187901096),(1428,15053020599039849799746),(1429,1657385142790520909),(1430,1585320401255964703),(1431,3547177),(1432,3088425),(1433,991273),(1434,136353669611561),(1435,24696938544),(1436,945892588104301574292467490895),(1437,136353737015382),(1438,1585336894333083733),(1439,9150242661430939549736),(1440,153933708468243),(1441,196821105041475),(1442,130307430523052),(1443,4685909894469455093822),(1444,77078171589914098054824056),(1445,991249),(1446,1153060607593251003),(1447,136347965653055),(1448,1612358492500041798),(1449,193520556802127),(1450,24696938576),(1451,169880721203282),(1452,9371914346387263750270),(1453,195729983045699),(1454,1585335794821406800),(1455,208915733127269),(1456,229256563826780),(1457,1878069770869022805),(1458,208915598762076),(1459,208915598639163),(1460,9408965508355497582782),(1461,208915598639149),(1462,1531292599292960835),(1463,103366241058964),(1464,195720251220004),(1465,1139542110049312935),(1466,1612345298225864751),(1467,153934379556869),(1468,563016480653590596),(1469,544994935452770340),(1470,841831266974935055394060419076),(1471,77075699523520945418584199),(1472,13209454080476299665487),(1473,1139537714486067387),(1474,1603340847884836932),(1475,1603336998922854436),(1476,1387164214124494853),(1477,210015244607582),(1478,24696938537),(1479,8120377366),(1480,123314344747336099095494722),(1481,1612345298225651719),(1482,1153061709319733357),(1483,14094897809210108289103),(1484,1711436586065633325),(1485,21475876923),(1486,108312969494662),(1487,15237560100670256332850),(1488,21475319839),(1489,1026940575633997924),(1490,1711543788650594349),(1491,10920927381589449711621),(1492,20736843798),(1493,115461676867482286417764446),(1494,175925014814737),(1495,195720251220036),(1496,1720444884026376251),(1497,8043748802220791185540),(1498,12064648055249806393410),(1499,981902380337037398),(1500,1445725307562344510),(1501,69825498357791),(1502,69827176415294),(1503,12818784297),(1504,1139540462862303419),(1505,9187505472788638302376),(1506,572025878663118940),(1507,572025878663102495),(1508,6936696433977169379421),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,4685909895568832315421),(1512,1148557009912430780),(1513,1657393389127729200),(1514,1585335794821480533),(1515,1585335794821480477),(1516,103366442524835),(1517,609136625549340423124380074134),(1518,959366236432547868),(1519,123323420585954960334340162),(1520,13134568224772871299149),(1521,9408839397120100843670),(1522,1711436585126035547),(1523,3121200),(1524,5132058759699407531524040141357188),(1525,66526963810396),(1526,572013784034779167),(1527,436900847076155474),(1528,9335178522162772680869),(1529,77380661420849021262217422),(1530,1720444885033402462),(1531,572017632325533727),(1532,64382089111547529435299997),(1533,66526963794000),(1534,7895778481180013936688),(1535,7895778477331723239472),(1536,13209309965288424849455),(1537,1468220762757849127),(1538,8560081976655523119113),(1539,1612345298024800335),(1540,195720318328899),(1541,30225949706249592599789572),(1542,1585320400517718047),(1543,631423775762653795970396266658),(1544,633901773896640259145234554916),(1545,262472608100405034161413668908),(1546,9224480048822248685746),(1547,1531279404817883141),(1548,9408961004756541432034),(1549,981902380739747991),(1550,101166210342935),(1551,6936791021115223023769),(1552,4686036004056188305456),(1553,9445881522748464136354),(1554,1720444883556876350),(1555,1720444883556900895),(1556,495449291499372592),(1557,1044943978355556433),(1558,1540278906014343187),(1559,9335178527112722612397),(1560,1153058409375654072),(1561,1585320400987488287),(1562,3375225),(1563,74357424264358696855126184),(1564,1121526065091354820),(1565,6678478045741919027240),(1566,7859128219301800099880),(1567,1121523316177813639),(1568,1121527164602982497),(1569,1153058409308528824),(1570,1148557009912316094),(1571,4259861581899101094426463755760898502819889156),(1572,8449437547608159789189),(1573,1603340847884836900),(1574,563003285842878486),(1575,1148555359101272242),(1577,1148557008368713906),(1578,1531277205324726301),(1579,12987079838376353505309),(1580,382851052867067954),(1582,1148545463832297679),(1583,12617996332616565071891),(1584,1071984270166999255),(1585,1040457421158686884),(1586,70126147096801536703266948),(1587,1062977070777933988),(1588,130307430326444),(1589,71637304344289428509073540),(1590,22817710147),(1591,8121049129),(1592,9372085499664435216408),(1593,138554371571901),(1594,202317522141225),(1595,968378385436033174),(1596,4685968444013859700798),(1597,1062977070777794597),(1598,1585320401323089951),(1599,981901280825409620),(1600,8560329682881567031432),(1601,202326046023728),(1602,1148557009039925461),(1603,1040432680939102358),(1604,7859141737249454194841),(1605,1564793),(1607,103366241099924),(1608,125906229469332),(1609,139654017433777),(1610,8449455565305607004329),(1611,1040435979876712614),(1612,9408911461862038323398),(1613,4686036004055785652309),(1614,108209708004949294739423238),(1615,127008962560169),(1616,9076843046387410583687),(1617,77380587633858430155210914),(1618,6789194545579406041221),(1619,6789217068525815013509),(1620,16040902799),(1621,53332622688273),(1622,139652338819167),(1623,1711563579859968036),(1624,37782510954693660796141590),(1625,423386199433093142),(1626,7464233776522707283905759834374210),(1627,4686022490508124471376),(1628,1720444884026613847),(1629,12617982821817683009561),(1630,30830486412040401280090116),(1631,2576128491667288936085707345477676),(1632,20670013493),(1633,9445872513898734256301),(1634,1022438075987951764),(1635,193520556818509),(1636,12876304794493026664514),(1637,19948973304261589440970756),(1638,12617996332616565121031),(1639,1108016365720871081),(1640,123323420671528301392281666),(1641,32038674249289998237229062),(1642,436899197473169490),(1643,136905774579814),(1644,1008926177124515936),(1645,262470492037476332790507159556),(1646,1387164214124494889),(1647,8560118009301034123397),(1648,1071983716921057446),(1649,1107985025880760470),(1650,423386199433142297),(1651,103915929854108),(1652,103366241099940),(1653,119687567288493311217205314),(1654,9187334327205899813014),(1655,1031423832416788613),(1656,77078245480485829779751074),(1657,12618144951404268347417),(1658,9076870067985174806697),(1659,130857387729065),(1660,1148517421923115158),(1661,202317387915335),(1662,262474119257666047147430658054),(1663,1720444885033345086),(1664,2535571103424878000936832075251758),(1665,15089828501747556081668),(1666,169328347815977),(1668,6247244631439509246815586105180213),(1669,8276168942867201469388755357417534),(1670,1720444882952634415),(1671,1126035161940901971),(1672,8458747822204953894204662205554694),(1673,2150175605558518084890695901233196),(1674,1148522370530853014),(1676,1107983376008601623),(1677,66526292205593),(1678,1711436585126027349),(1679,119688268305299409180672066),(1680,1783483730783207455),(1681,2251609940426824538008949281472556),(1682,14611262516536061296671),(1683,1720444885033345118),(1684,21475344429),(1685,123323420585954960468557890),(1686,8120541225),(1687,841829452995864776645932007428),(1688,1711436585126035507),(1689,1144037465016746079),(1690,135252682408099),(1691,981897982156111924),(1692,30225949706237499448532996),(1693,9297848146915528573052),(1694,810717758291107892),(1695,1008905278953545780),(1697,153937466613785),(1698,68727597736028),(1699,5054822254096882540566),(1700,101167217795220),(1701,8043708269822064246824),(1702,12617964804666367746055),(1703,101716973264983),(1704,8560226107788530884753),(1705,381137188827948363964184801001519773663257),(1706,14020912673430140526628),(1708,9445872513899338105005),(1709,8523328114940160647304),(1713,77078356052834191414730900),(1714,633902378470293669816945049762),(1716,1008872843427635225),(1718,77380661434359819607441570),(1720,9076761955752373149848),(1721,2150158270771006118244576347389983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18da245c04f036d 0x31b446887330c56 0x12c2cc8729123a 0x64c26987848c6f) (w 0x308c148852d0306 0x90c2c487731306 0x8b417246638ac2 0x1874343867d1a42)) (q (w 0x77c2918783060a 0x96c47282450cc6 0x1e343b786010a12 0x1a7c06a888b0222) (w 0x31b44d087330c56 0x233c1f586370096 0x10d40008ac10e4e 0x24741db83d507a6))) (q (q (w 0x198e0ba85990e52 0x60c0c984d30f8d 0x260c61182910a5a 0x1b4e2b082430b12) (w 0x19f411685330aa1 0x33ec1828cbd0c3a 0x1b4c29181df0f8a 0x31b44d0825b048a)) (q (w 0x239428787b507aa 0x35444587cf0c02 0x1cbc38c87330c56 0x233c1f586370096) (w 0xedc1e984350e4e 0x3742cc8729123a 0x4443318ac101b2 0x321a0bac00102ea)))) (q (q (q (w 0x784176453384a6 0x44420d81748c6f 0x5d600e8d4a8223 0x336a331c4450f61) (w 0x3743e846d3860a 0x43c78ac10dbf 0x92c64347678222 0x403e89348f23)) (q (w 0x24d203ec1110ece 0x4443b3800117d6 0x1e5422289348f2b 0x3dc03e88b918e2) (w 0x266203ec1110ece 0x30ac6194795845a 0x2274445c00309f2 0x217c18d8a5d1a22))) (q (q (w 0xdb4180804b0632 0xedc1e9843707aa 0x15dc3ce48df923a 0x237a48ac4f3190e) (w 0x1ccc315872901ee 0x229c03c8731124a 0xc643b38299122a 0x166439388cf07d6)) (q (w 0x20ec56080d5076e 0x2ccc411800100fa 0x4443b389350222 0x1f60c98c968003) (w 0x1eda088c2b703b9 0x2a943db47679096 0x4599876691bf 0xd3c43e8a40926b))))) (q (q (q (q (w 0x266c1ea82f106da 0x1ccc32683b70ede 0x121c2c98729123a 0x21f6000848308fa) (w 0x42438473126d 0x106c442487d90fa 0x187c68549479922 0xc1449b82d701c2)) (q (w 0x12c17988e9128e 0xdb446783b707d6 0x17740c48ae6928f 0x12a43598c2505aa) (w 0xe07280030146 0x18f43328cfd184e 0x10dc25186a3070a 0x266c1ea836d128e))) (q (q (w 0x2684394891d1666 0xbcc4748731124a 0x233c1db83eb0096 0x21f456085930e4e) (w 0x28e49a80f70002 0x179c1c78c2519f9 0x24dc26d82d70b52 0xfac02582f311d2)) (q (w 0x164c39388cf076e 0x3961b680011582 0x258c3d382cd1849 0x39462b8023122a) (w 0x2e4062899b07aa 0x247414f80a30182 0x1cc449288e90e52 0xc6456080d5126a)))) (q (q (q (w 0x233c1db887d07d6 0x28e00085930e4e 0x3963c28d4f0f21 0x232448e84a907a1) (w 0xac080876e853f 0x8cc3e9438f8c9a 0x184c42889410c62 0xbcc47487330d3e)) (q (w 0x233c1db83eb0096 0xe3c39942338e4e 0x266c1b682330146 0x42c9887d1582) (w 0x392119c99f1666 0x8cc3f582d7184a 0x1c9c06a893511d2 0x21f40518ac10b26))) (q (q (w 0x36428440e58002 0x21f40518ac101ca 0x28c69e80008147 0x327c4948cce81cb) (w 0x1fac3dc42338b1a 0x384001438f8eee 0x12c39483050c3e 0x2e44320866901ee)) (q (w 0x2684474841b105a 0xc6448a88310636 0x266c4128ac101aa 0x233c1db83eb025a) (w 0x2ccc40585930e4e 0x405180e5133e 0xc445882e8007 0xc6c4cd841b105a)))))) (q (q (q (q (q (w 0x4b403c89151062 0x354398892501ee 0xc04560804b0632 0x1c9c46783b707d6) (w 0x28c599880b0b26 0x41c780e5133e 0x152417240038146 0x177c17240a38bc6)) (q (w 0xe3e29b855081cb 0x18fa094c2bd0251 0x20d21e8c2f11096 0xdb41788a3701b2) (w 0x402583d10096 0x1ccc315864d0006 0x1c9c46783eb11d2 0x21f456083b70b26))) (q (q (w 0x2b9c3c24001933e 0x772001c1830326 0x8240c443d183ee 0x6000899a8a13) (w 0xdb401684b11815 0x227a258c3d504ba 0x14040c1819309a6 0x3544d0828d0a06)) (q (w 0x206c2c98ac10e4e 0x1f222eecb330002 0x11d43e4463d9a36 0x18f631e87868c7f) (w 0x431f88890836 0x17742c488b08c7f 0x23a4280863f0bc2 0x1ca435982430e4e)))) (q (q (q (w 0x140c1db85050b26 0x25ac31e45dd8002 0x659980010bba 0x20022eec24b0fb9) (w 0x18f60a387d914a2 0x18fe271892909c1 0x1f3a320c4190f99 0xafa351c7b912fe)) (q (w 0xafe12588b70b12 0x20da3e9c0010832 0x20d600087dd8832 0x431e87d30fb9) (w 0xa2416f8d328fbb 0x160c13782b9031a 0xd1a428c24b057e 0x29942aa487d8602))) (q (q (w 0x1f744288d3e9117 0x1f76000863d07ca 0xa240db81ef1305 0x11d43e648518b12) (w 0x6c60d88760926b 0x1ee249bc0df0c39 0x884494494195fe 0x321c6708287128f)) (q (w 0x224248ac193122a 0xb7c45c87d31962 0x63456f828901aa 0xafc2c1826f0572) (w 0x92c00083b712fe 0x257653c81d08fa7 0xbf24b2c76115f9 0x25ae256857b015e))))) (q (q (q (q (w 0x22342218b4f168d 0x44bf88b50836 0x26a606e8afe9337 0x22d44cd878b0f9a) (w 0x266e00083b712fe 0x71a4f0c4870f99 0xe542148a1b86da 0x4d409883d50bce)) (q (w 0xb5c32d891d0ea6 0x1b7436a86db15fe 0x35448288c10f9a 0x2bca51bc857076e) (w 0x1b6436d87090ea6 0x228c3e680dd1182 0x126c4f08a370f22 0x1e2c21081190002))) (q (q (w 0xf941e7899b0182 0x111448f44218002 0x21324cdc3b718ae 0x23ea426c3950ab2) (w 0x336a51bc0011336 0xac08583950082 0x4c409a83d50bce 0x196c48e875301f2)) (q (w 0x1b7436a86db0c9a 0x2414460844f087e 0x1f3424382d701ba 0x10843d68a370f16) (w 0x10860008857076e 0x260c15c816904d9 0x21640c8828905be 0x92c15f80bb0192)))) (q (q (q (w 0x108445b85891002 0x40d842bf8002 0x4400824b12ba 0x1d845bf88588363) (w 0x40d880c50172 0xc7400741b18496 0x17140858373004e 0x1d1408e811f07de)) (q (w 0x262c23f8655119e 0x29ec48286d10d8e 0x3e1db845113a2 0x15ec6b1842f1835) (w 0x12a43e6800f116a 0xf941e788a3095a 0x22642c488570496 0x9e06a80011922))) (q (q (w 0x22d442884511a8d 0xb7c4c189f102d2 0x3540138193192e 0x4400824b076e) (w 0x4400824b12ba 0x43d682cb191e 0xdce50880d0804f 0x25761f283cf014e)) (q (w 0x3c4c585591265 0x27c445a845113a2 0x44008857076e 0x228c3e6826d01ba) (w 0x7443c88adf02d2 0x6c43c5802712ba 0x22dc2c482bf0f5a 0x92c00088010842))))))) (q (q (q (q (q (q (w 0x1ef457f86f2801f 0x3a407682df1a76 0x63456f828901aa 0x18f452882b902de) (w 0x92c0608acb183e 0x110c5a340278b06 0x2bfc32087c30363 0x10a442642bf876e)) (q (w 0x4d426d82d90bce 0x23243a982e90262 0x1b5436d869f0cb6 0x1a8c48288c10dba) (w 0xafc44d885b156e 0x7fc0c68289059a 0x2944137814f0572 0xf9431e8c9112fe))) (q (q (w 0x176c00085830496 0x85424580f48843 0x92c15c818d0512 0x1064392448b8b06) (w 0xb34402801b0362 0xb0c135848b1a6a 0x32405d858307ca 0x1a8e20c87c28c83)) (q (w 0x3d41bf82cd0362 0x3541db83e515fe 0x14dc29a836e909b 0xb642f385590b52) (w 0x1b6c464875309b6 0x1dbc24388c10daa 0x1d221b7c7710f06 0x1f0c1d2822508e6)))) (q (q (q (w 0x13ec20c8347037e 0x12a44bc852f0602 0x136e1db87c50f8e 0x18e4501808f0111) (w 0xbc41b6834f038e 0x179c2148211072a 0x3e4098813507aa 0x193432d891d0ea6)) (q (w 0x230436e86d50db6 0x2261db8487120a 0x324c1a883171ab5 0x13c40df84e5104e) (w 0xdbc04484db011f 0x644554804f059a 0x213407a803f06fe 0x29f403a814f02d2))) (q (q (w 0x108405d80c90c82 0x92c1f283cf01aa 0x3c01381190b06 0x8462ed83b70002) (w 0xb844ca82ff149d 0x64458080bb0192 0x16e456f828d0292 0x160c12585db0422)) (q (w 0x1f743e94211801e 0x122a210c0010c7a 0x2412245c0bb04d6 0xabc04b80951792) (w 0x224446c8827195a 0x13ec20c8347037e 0xf9425489790602 0x229a04ac14f076e))))) (q (q (q (q (w 0x260c44e8095011e 0xdfc0c88aa9009e 0x29f403a816901ea 0x92c1f283cf0916) (w 0x35406480bb0b06 0x2bf2047c3e50d7a 0xae43798a7d02d2 0x2b7c14681490322)) (q (w 0x108405d80c9011e 0x41db80270422 0x9e00785830496 0x8c39282d70279) (w 0x3a4076841d0f7a 0x17ea047ca5102de 0x15ec2e5809589f6 0x32442c18097895a))) (q (q (w 0x139209ec24b04de 0x84627881bf0676 0xf9407a80af027a 0xe541788cda827b) (w 0xf542f3802b0216 0x1d4c07c8131026a 0x1b6c326865b123a 0x113c21f86dd0daa)) (q (w 0x121c04489051182 0x13c0df84f109b6 0x2b6c09e803f1552 0xafc4f888d906de) (w 0xb3414286f10556 0x3542c18001076e 0x53c125826f1922 0x3c013808f14a2)))) (q (q (q (w 0x64c4a1896a811f 0xdfc144813d831a 0x2944137816f011e 0x3c2c1824b1922) (w 0x29c0828372811f 0x9c1f283cf011e 0x7641708d34811f 0x3c2c1808f03a6)) (q (w 0x107466c408f8bb6 0xd741a983571336 0x76606280b90046 0x2a2c0d884190f45) (w 0x106444741b1876e 0x6c43d7899b057f 0x2a4572857a8363 0x1d40688169095a))) (q (q (w 0x6c44f88a4b14fa 0x5240c88b0103b2 0x16e456f828d059a 0xf3c2ed808f0f22) (w 0x9c00785830496 0x160c1258096811f 0x1bcc56d80af0422 0xaac4c189f111b2)) (q (w 0x9bc64882890bba 0x29440b7824b14f2 0x32442c1813d0b06 0x29440b7824b04de) (w 0xaac46c81c2812f 0x25c1bf8191009e 0x431e8a5104de 0x5a44c140978496)))))) (q (q (q (q (q (w 0xf3c20f80d0827b 0x6c40628a108363 0x9c0478097014e 0x1bc204bc3e5001e) (w 0x7020d8c26f13e2 0x70e27b84cb0682 0x12b42bd85e90129 0x92c05489f30386)) (q (w 0x16845cf40958b06 0x15ec5d18a3b0d8e 0x1b9c22889d10992 0xd4c1ab82f90e42) (w 0x265401182ff06ba 0xa340c88149076e 0x7bc0fd809513aa 0x9ac15589f103ba))) (q (q (w 0xa340a481b10f22 0x92c2dc858315be 0x7743fb86f2812b 0x1d40b484ad03a2) (w 0x6c404a8a4b14fa 0x2b7c14681490322 0x23c04b87910b72 0x92c0078583004e)) (q (w 0x3e40208134801f 0x230436e864d0cb6 0x16ec3dc84870112 0x9e15582cd0592) (w 0x1dda020c5db13e5 0x104013808f883e 0x6e2013c0d50232 0x1060f981ef09f6)))) (q (q (q (w 0xa14013883b1306 0x3c3ec8001106e 0x23044878a38804f 0x20b411e84730ebe) (w 0x20dc27d841919be 0xb5c04440958002 0x22606a803f0f72 0x1ddc04480950e59)) (q (w 0xb240ee85bb083e 0x400788370fb2 0x94412980d50232 0x20dc2c182890082) (w 0x25e013800f0002 0x63415e89411071 0x3c3ec83b7012e 0x17fc583409781aa))) (q (q (w 0xa2412880410592 0x3e600088370b06 0x110c0ecc4191059 0x63415e8839120a) (w 0x25c3ee883b01f2 0x3c41b87d9004e 0x2842013c0d50002 0x8460c8872d017e)) (q (w 0x2144652810301a5 0xa044c181f303de 0x29c3ec83cf01f2 0x29c04b883b0422) (w 0x9e00783e5004e 0x25e06a83b71281 0x14dc2138d2912a9 0x179416c836d0a6a))))) (q (q (q (q (w 0x24743a983d50bce 0x1b7436a86db0d3e 0xedc24389051182 0x3c16687b9104a) (w 0x1ca07cc0d501a7 0x2540ee816b09f6 0x107c3bb80890e5a 0xa241298251012e)) (q (w 0x20dc2c187d901f2 0x35408c8001001e 0x2262ff890c80e7 0x106441684431072) (w 0x20ec04ac905086a 0x20dc03980f98fba 0x9c06a8001001e 0x1c243a9881c8207))) (q (q (w 0x11cc46086d90db6 0x20e42cf8605105a 0x20dc06a84fb012e 0x64c41880f90002) (w 0x3c41b81030306 0x25e01380d50002 0x1ee423a88351059 0x3540008837012a)) (q (w 0x9c00780731076 0xf9404b80a70422 0x34c1434027801e 0x251c3ce4073804e) (w 0x15dc14384f111b6 0x23a04bc583051a 0x20dc1db87b91352 0x1d7a069c001001e)))) (q (q (q (w 0x128c51c83a51aa2 0xf541f583010632 0x13ec48e89dd124a 0x30943a6874f0ea6) (w 0x14a207cc3b708e6 0xb3407c882d083a 0x176c04b883100e6 0xa1c000800f106e)) (q (w 0x10404a4073804e 0x10423a81d88083 0x1063dc8001106e 0x20dc02080dd011d) (w 0x7443dc883b0002 0x3c3ec80731076 0x77c4aa4041804e 0xb54168844119da))) (q (q (w 0x3e42e18cd5059a 0xc6c302882d08e6 0xedc27d891b0b3e 0x215441887d9104a) (w 0x9c0c180d31072 0x1040c98001106e 0x9430e4073801e 0x94c0ef872d0782)) (q (w 0x3e4166828b19da 0x1ddc41680d901be 0x2094039841f0832 0x441b85830fb2) (w 0x64c4188191004e 0x1ee2013c00f0082 0xf4c48e86eb18fa 0x20b42ff88390886)))))))) (q (q (q (q (q (q (q (w 0x20ec27d84190b3e 0x3c41b83b7004e 0x266c0ec40278002 0x156410782e88083) (w 0x17140f589550a9a 0x12945578b670b82 0x1bac3a2811f1176 0x1a7c32a88cf1342)) (q (w 0x1b44363891d1316 0x111441c8cd507a6 0x10642cf882d0bfe 0x20941db883109f6) (w 0x20dc3cc80411076 0x1ce00780270002 0x24743758a9f17ad 0x17fc416883913a2))) (q (q (w 0x1cc278859f0ff2 0x9c3cc80411076 0x40078837076e 0x2cfc0538286801f) (w 0x1b240dc81bd042a 0x5c4648819d09f2 0x13c46184027831a 0x1d401389f08083)) (q (w 0x9e40088b51132 0x20da039c16d1501 0x4007829b0526 0x23e542878a801f) (w 0x77204ac52f1561 0x2a040ee40d38a46 0x84c4f88c95159a 0x14aa07cc1bd0382)))) (q (q (q (w 0x40e26384c506f6 0x5ae06082b904e9 0x1c720f5c68719d5 0x264407c42118d3e) (w 0x29dc36e40f982e2 0xa060f085508427 0x772164c2d5117d 0x9bc13a824d02d2)) (q (w 0xe9c18d864685b3 0xdc44bb436f88e2 0xc6464e43738606 0xe945c883470cd2) (w 0xf542518b810602 0x233c48e87090dd2 0x34021bdc6d50db2 0xe242a843958a2e))) (q (q (w 0x43e643898aae 0x10fe06e87cc8843 0x24072c2d501c9 0x18ac130893b02c2) (w 0x194434b874d0da2 0x126c47e444f87aa 0x230467d8d528917 0x233c38c864b07de)) (q (w 0x96c34186890d16 0x14a6000848a89b7 0x136a2a6c70f0e8d 0xedc2a685bf0aba) (w 0xe3a26dc00f0c52 0x33ec52d438f845a 0x170e18c83ea8a9b 0x1ffa2eec5db0c0d))))) (q (q (q (q (w 0x33943ed8485059e 0x136c28c87cd0bd3 0x10f4226800110ae 0x181e06a800f0c52) (w 0x215c3e680dd0bd1 0x10f430381d103be 0x14a43c58629089a 0x22d440085dd116e)) (q (w 0x96a294c00f0002 0x233c42985dd91c6 0x190c11a867d12d2 0x123416782d30c8a) (w 0x1f3406e87db01f6 0x1e2c2f4c629089a 0x22d442b85290532 0x21b2294c00f0002))) (q (q (w 0x1a2c467864b1316 0x191407e46078d06 0x18e601680290ca2 0x1942320caa70515) (w 0x10642944647805a 0x1b2634f89668a53 0x1832378c569098d 0x2bfc3e1470f8a52)) (q (w 0x283c46047d39122 0x32b455987d11606 0xedc1f287d30886 0x1f7620f870e8fa7) (w 0x110c1db8a571605 0xa1c2f688da8fef 0x1f0a3fcc193190e 0x136a3ffc8911352)))) (q (q (q (w 0x1ffc2ed85111356 0x1e042948845076e 0x1ffe3ee8529110a 0x1ffe3ff8a55001d) (w 0x1fe2413caa905f5 0x33943e747f989e2 0x223c3ee878d0c5a 0x1f7629487ff0c5b)) (q (w 0x23f23e9c0d50fa5 0x214c67247ff8002 0x18e40b286610f86 0x181c226851904c2) (w 0x1ffc3c0862909b6 0x67406a87d30bb6 0x21143ee800f095e 0x8940e145198a52))) (q (q (w 0x37426d848d0a1e 0x5b43ff87810f86 0x146430485db03a2 0x211438787dd0536) (w 0x1dba0e1c5290fda 0x247c5ea44db883e 0x29540e1451988ea 0x11d467241c3801e)) (q (w 0x14a40e1862c8c0f 0x14a60b981b68387 0x2552316c4ed1901 0x216231cc44d087a) (w 0xeb4252470f84a6 0x1f7600088fe8fa7 0x1ffe00088fb0f15 0x146241ac6871a41)))))) (q (q (q (q (q (w 0x1ffc3e68443076e 0x238a28cc001116a 0x233c4aa825b090a 0xb3c169823512d2) (w 0x1f6c24686450c86 0x17a2426c0dd01f6 0x428c88b510ae 0x11a44714519801e)) (q (w 0x10614d804090a3 0x70e28c81c3160d 0x6e228cc4510ed9 0x6fa429c1470292) (w 0x21b60c9879d0676 0x22fe18e831b19b5 0xa1a46cc5db0c15 0x64c67b82330442))) (q (q (w 0x236620d88d8921b 0x4a2487c3ad0aa9 0x4dc037823d00fe 0x30cc1d283ad0ed6) (w 0x230421a88cf0dd2 0x11d440083b71566 0x28a446d406f817e 0x1eb203fcc9704a2)) (q (w 0x1f3423a833700de 0x2fe06a83b70ec2 0x16b2094c0010386 0x196c35981310552) (w 0x110436e86d50d5a 0x11d448288c106de 0xe5a098c3b719aa 0xd3c1f5853113ba)))) (q (q (q (w 0xc1430f88bf1652 0xedc48e829f07aa 0x494040876a853f 0x128408483ad086a) (w 0x196437581331866 0x11d40008857053e 0x287a084c3b719aa 0xc6419c83eb06f6)) (q (w 0x384084808700b6 0x228c12184a90262 0x64441f82cd051a 0x2dc42c803f12c6) (w 0x215c12b819d0286 0xb142c484af00f2 0x1f3423a83370f5a 0x70c00783b70b76))) (q (q (w 0x4a440088b703a2 0x30ca02dc001111a 0x1c3c4b04087924e 0x8ec04382cd12c6) (w 0x16c09b876b075a 0x11d419b87ad116e 0x22341db81290f9a 0x3484655405b8002)) (q (w 0x38409b86870ed6 0x94037833d01c6 0x11d419b87ad00b6 0x77c42b83b70f9a) (w 0x2234094880103a2 0x70c00088b70c02 0x27fc619406f91b2 0x175c3e683ad086a))))) (q (q (q (q (w 0xc0411f81ef0ed6 0x148c0b684cb0382 0x16bc40083b703a2 0x42627c8ace810f) (w 0x1bc44c84f9010d 0x180444680790252 0x40e188d9116e 0x1e2c14c80010f16)) (q (w 0xc0c369406f8002 0x18044f088b6810f 0x113a092c0010386 0x91c04381298aba) (w 0x21e0438c588263 0x191436a8d4d01f9 0x49444640fd81be 0x18741e041258002))) (q (q (w 0x7ae55781ea8267 0xf541e9830508a5 0x24d4092423f876e 0x4c404341258002) (w 0x12c41e08564810f 0xc1430e83d31276 0x133c1f5429f87aa 0x1abc14f8683119e)) (q (w 0xf541e983051a06 0x16a406f80d9076e 0x2e2409985e4853f 0x1b1c31588e91276) (w 0x37c06c829f0da2 0x14dc57041338b52 0x19f41e0822d053f 0x49467287cc8553)))) (q (q (q (w 0x1282037c00100de 0x18ac3758b8908a6 0x49611f86d1123a 0x128c37a862b04b5) (w 0x1ffa092c125074e 0x154211fc001126a 0x328c143436f845a 0x3c5dd87cc86f7)) (q (w 0x445b8001072f 0x72c0c8837a889f 0xcf40e880b710b2 0x241421a80bf0286) (w 0xa642d780011002 0x2fe11d86fe816f 0x10d438c88e50a1e 0x1dac46089050db2))) (q (q (w 0x1bc00080b7026e 0x1eb205bc1c3089e 0xedc05b8143866e 0x8fc000878b0002) (w 0xcf402d40b78ffe 0xedc14c83370f5a 0x3542ed849b0002 0x10d45ca405b889e)) (q (w 0x247438c83d30aae 0xeb425186eb0dde 0x1eb409b876b0476 0xedc227805b066e) (w 0x2dc03781c30002 0x43c5823f0ffe 0x2de16b8c2480b7 0x1f7209bc23b15c5))))))) (q (q (q (q (q (q (w 0x14a219bc001072e 0x6343b0821700e2 0xb1415e81d11846 0x260c08d41d19002) (w 0x24e42ea852308b2 0x20042c485af03a2 0xa6419b88b70286 0x1bc0e183b707ca)) (q (w 0x402d88990f16 0x16e11f87dd0936 0x286a08dc48719c9 0x35920a1c47f090a) (w 0x233c12d88e308d2 0x10d42d7858912d2 0x23c45b86450c86 0x1f3406e811b01f6))) (q (q (w 0x440081c3076e 0x3c02d80f700de 0xe9c48985e080b7 0x4942ae81310a6a) (w 0x32cc06f83b719aa 0x8ac130406f88e6 0x4964b4891d0ca2 0x17420e8c2ed0d2e)) (q (w 0x85e290830b0ade 0x1f0a115c02904c1 0x107c3c0823f8236 0x70c30285ff1122) (w 0x17fc04942c580b6 0xcde0e1805b058a 0xcf63b7841f00b5 0xdee1628bbb001d)))) (q (q (q (w 0xeb411d888b1471 0xcf61bd833c872f 0xcf41bdc41f0f1d 0xcf602d81c30bfe) (w 0x33f440e85091849 0x331c59483a70cd2 0x23a437585c70946 0x1b1c48e88cf1342)) (q (w 0x4040928644889f 0x113c1ea8d2f0056 0xedc66a819d00de 0xcf465980d901be) (w 0xb1600782c5066e 0xb14179890718d9 0x32ca162c337076e 0x70c2ff82c50dbe))) (q (q (w 0x70e19b833d00b6 0x70e0e18b0700b5 0x298a162c23519a5 0xcde407835106aa) (w 0xcf62a78a650945 0x2212227c44107a5 0xf4a229c8871886 0x13bc14e44b192e2)) (q (w 0x354579429d8afe 0x233c4d088e907da 0x14260ff8544899f 0x16bc2fa839f1641) (w 0x14a62b08978873f 0x1372109c2131181 0x1b44366862b0dfa 0x159610e82868ac3))))) (q (q (q (q (w 0x1d4c1ea8c4709b9 0x17c315891d1192 0x1b7436a86db00c2 0x13761db83ed0426) (w 0x1dd22b7c62b04c1 0x2d5c5c445ad883e 0x131a294c3050a52 0x138232cc30f02f6)) (q (w 0x5cc63146b38a82 0x23a440e46cd861e 0x10b41e646d39342 0x1b565368260885b) (w 0x16140ee818f0d65 0x1ace1858a00831f 0x97236ccd430f99 0x15841e946df9506))) (q (q (w 0x1c3e30387c48dff 0x1a2428786fd1895 0x1a260ab82611822 0x1eda37ec93d1505) (w 0x46c3db47dd8c0e 0xf32407c8230fff 0xb4429d442f885e 0x1eda2f2c5e50bc2)) (q (w 0xedc37f481d9a86 0x20fe59786d08dff 0x1b42460c3b707a6 0x1f14450c3d31142) (w 0x1e0a46cc3b70c0e 0xedc46c88a1083e 0x2364450888491b3 0x107c3c248a1876e)))) (q (q (q (w 0x228621a88a091b3 0xa74471c70f0f05 0xcda14ec9bf110a 0xf944df889d0b5e) (w 0x143c2d088cc866f 0x1f12466c5d90baa 0x224c11c852f17ee 0xa7419b89bf110a)) (q (w 0x69214ec4191142 0x232c62543378a8a 0x1f763ee85ac9143 0x2052465c4750f6d) (w 0xa743ee89058832 0x1f446568ce4853b 0x26fc53547dd87ca 0xe645b849078b76))) (q (q (w 0xbdc4bc43999716 0x55c1cc806f05e2 0x1f14037c473076e 0x2eec26d42f78236) (w 0x311a17bc2f70733 0x1b1c094862b11d2 0x1bfc25885290da2 0x4a60ab83b707a6)) (q (w 0xaa2294c063152d 0xaa606c80df0c3a 0xc145d389cf07a9 0xaa4315893a8dff) (w 0x4cc1f582450dba 0x1b8c1a48087197a 0x37c06c8d030252 0x222442285bb09ba)))))) (q (q (q (q (q (w 0x21e1db82390dfe 0x12c448e80fd0261 0x11f424183b707a6 0x1c5c4648b8681fb) (w 0x11f407e84b5038e 0x1d2207ec5bb0906 0xd241d785150782 0x1b1437183731142)) (q (w 0x12a429781290c3a 0x21c06f80d91a06 0x14a437f80fd09ba 0x222442285bb076e) (w 0x1e02043c1570472 0xbdc4428087083e 0x21e3028119120e 0x3f641f863b1121))) (q (q (w 0x1bc094c41f0ed9 0x2212037c99b0f4a 0x21c07e806f137e 0xa742ff8605076e) (w 0x1bc40785ac80df 0x3042037c29d0bfe 0x85c290837918f6 0xbc43288696810f)) (q (w 0x37c06c81d105da 0x4c625783b701fb 0x19343758b7703d5 0x1b4448e80df01b2) (w 0x4ce1db83d3150a 0x1232069c5b301a5 0x552098c2390262 0x1a5c4678969199a)))) (q (q (q (w 0xbb40ff876f0d2a 0x11142ea876d057a 0x1e1c3b98bef086a 0xedc1bd85af083e) (w 0x71e09887710472 0x136a0e8c3b717dd 0x4c609881c708ea 0x260c12d88511889)) (q (w 0x25a446784351986 0x3743228643150a 0x10643f687c31a86 0x13d448485af010e) (w 0x1bc09888ff076e 0xedc07e848c8263 0x17fc3ee889081fb 0x4c42ff837b0c0a))) (q (q (w 0x148423185d08263 0x110442687b6838f 0xedc66a880d1036 0x7ac4658bee83d7) (w 0x4c420c85ad102a 0x1b3c6364131876e 0x3f20f5c3b705e6 0x85e25783990472)) (q (w 0xb9c25182d11a25 0x8b411a86970dd6 0x37c06c80fd024a 0x2fbc6598cd50882) (w 0x7ac23984af076e 0x3f610b85ad1036 0x7ae06f805f0425 0x23fc07e8419047d))))) (q (q (q (q (w 0x1be037813101fa 0x147a07ec67f1a55 0x340c1af413186d2 0x3ec5bb84a10946) (w 0x1a6434e8aa3124a 0x25143bb82ed153e 0x202c11c88251066 0x1be03781d900de)) (q (w 0x17620ecc24512a9 0x34e15e85d501a6 0x84e5e885231305 0xb1a10bc39f066d) (w 0x24fc661823f8556 0xe7c544429d8b5e 0x2e2c4a78b368553 0xbde2a08054858f))) (q (q (w 0x1d2c1288115056d 0x148c29081dd1306 0xbdc06943378bae 0xaf419b43499002) (w 0x31742d7880105ee 0x26fc44c84ab09d6 0x1f3423a8bef086a 0x207c11c8a930f5a)) (q (w 0xcde03783b7106e 0x207a1afc5311a45 0x34221b9c837137e 0x233c4b486511176) (w 0x335417686950d2e 0x20c1c04379876e 0x148418584630766 0x2fbc220837886f7)))) (q (q (q (w 0x228c1b987cd08ea 0x215c45483b7066e 0x1bc40f8239106e 0x192c6a188fe866f) (w 0x1f340ab82610d16 0x2c841a4829c86e7 0x31743a5848f08ae 0x226425584eb010e)) (q (w 0x207c1db858506e6 0xcdc44686010b5e 0x21e0378837116e 0x37467281431509) (w 0x46447f85bb076e 0x1a220a1c8571152 0xedc44686010b5e 0x14b448d429d9146))) (q (q (w 0x308c0c3831d01c6 0x7fc368862b02aa 0x50c0698cc307aa 0x22a41db845f038e) (w 0x1f342d7880110ae 0xe7a0a1c88d0c02 0xf4c3a586d10d92 0x180421a845708ba)) (q (w 0x339c651821682ab 0x50c2c481550baa 0x21c451829d1132 0xedc19b888d0c02) (w 0x207c11c88371002 0x21e03788b70b5e 0xb940a1c6fd1255 0x1f3424382d702ab))))))))) (q (q (q (q (q (q (q (q (w 0x20dc40f80870472 0x32ac3b5408780de 0x2cc21883cc853b 0x94450482b705cb) (w 0xd2624a8be2866f 0x1f9a10cc24b0431 0x92c67743738b16 0xe0614c896286f3)) (q (w 0x356a1ccc2930f21 0xbd458d439f80ee 0x117e1de8cba8863 0x2f6a241c58919e1) (w 0xbcc65e44b18b16 0x136e0a58d70896b 0xb6226ec29b0ff1 0xbc44fb42d997b2))) (q (q (w 0x16b61798cfc8a53 0x21b2013c293004d 0x13fc1ca45d189e6 0x141e27f8506872b) (w 0xd7a31dc2f3117d 0x15cc5d5435f8a02 0x6c66a481b08d13 0x2632230c4c108c1)) (q (w 0xb841bf44c189de 0x2bac5e186f30396 0x2f6450a8a1d164e 0x30fa362c2970586) (w 0x13a44c686f31552 0x15fc50e8a150d8a 0x2fba362c24b052e 0x1e3c44884450266)))) (q (q (q (w 0x22c43d8841f0832 0x1b141db8aeb10be 0x7740548b828267 0x310420f8adb01a2) (w 0x12ac0bb898d1212 0x29345ec813309d2 0x15fc1e7826f15ea 0x346362824b052e)) (q (w 0x152362c4c11011 0x4cc4f884e915b6 0x1b14125857f01a2 0x130441140d1852e) (w 0x346037829701a2 0x107c099c7dd0f1d 0x136a260c4191122 0x136e31e8499020a))) (q (q (w 0x136c5758b050425 0x95c2ff8add186e 0x13041258583052e 0x346068806f07ca) (w 0x12d2109c4ef0bf5 0x2ddc2e384a3070a 0x1d4c32689dd124a 0x130623987550e9e)) (q (w 0x310421a8bf11785 0x179c344852d17de 0x5244f88a4d0982 0x2b7c574828d059a) (w 0x7ac65980d501b2 0x92c2c18297076e 0xdfa0f5c473099a 0x25fc5e185c913e6))))) (q (q (q (q (w 0x176c4cd876d0586 0xd5a260c41f052e 0x292c2d98a090152 0x5243078b7303ba) (w 0x24a42a38c3f140e 0x12ac62087b315b6 0x176c0f584c109d2 0x7ae14b824b0b06)) (q (w 0x46c10986050f85 0x3440f588ff03d6 0x2bbc3e341eb80de 0x32cc06a85b9059a) (w 0xd1a260c4730c0e 0x1a455488cd0b3a 0xe942e484350602 0x25fc1e983d50eae))) (q (q (w 0x1c541cb8c750586 0x8e4297876d0d8e 0xa5c1db899b099e 0x107c239824b0b06) (w 0x1a8c034c4c111b2 0x7ac03488ff0236 0x2052034c0d100de 0x1dd4171841d1336)) (q (w 0x1bc12b80690ffe 0x5244f8406981a2 0x3462e184de80df 0x2c1c2ff81331121) (w 0x18145834133883e 0x21f2099c0690266 0x24743b483d500ee 0x1d341d283ad0632)))) (q (q (q (w 0x227c5c58cb703ae 0x70c23983b70a0a 0x11cc65980d5122a 0x46c3e185db09f6) (w 0x46c302859e8237 0x70a08dc4fb0536 0x1a408d841f0f0e 0xd0426540698266)) (q (w 0x4ce24380b68237 0x1a4454805b010d 0x14d429784b4810f 0xfb457c86dc83af) (w 0xc140eb41eb876e 0x233c48e83eb07aa 0x1a5434b80e301c2 0x8e457082eb03d6))) (q (q (w 0x22dc16b83b7103e 0x1a43e688a900b6 0x13ac2c680d081c3 0x1a5445188cf0956) (w 0x2b84175852d0a5e 0x2264013881f0472 0xb5c1db85bb01c2 0x1a404387cd116e)) (q (w 0x1a445b87cd090e 0x12b42168c52804f 0x5dc0fb81990bae 0x329c05c826d10b2) (w 0x2bf44b081b113e2 0xa545658cf919c6 0x16243e680dd0f16 0x20041e783e50496)))))) (q (q (q (q (q (w 0x9c2d7808700d2 0x181c3c540d181aa 0x2fbc22287ad1596 0x1f3423a8087076e) (w 0x33943c540e180d2 0x2c9c1e841b180d2 0x2b74582826d1272 0x200425781b1052a)) (q (w 0x1804043824b00d2 0x5dc57e41d7804e 0xde4582876104da 0x75c44c81b1052a) (w 0x21c12580691002 0x23a0d8c0270c02 0x24e40fb8a4d052a 0x260c65189f1086a))) (q (q (w 0x6c423485f705be 0x1f34070888d0c02 0x21c40083b70b12 0x34403480270b5e) (w 0x27c40b48a4c804f 0x22a402d8026810f 0x25a436f402780d2 0x1a634a869711d2)) (q (w 0x2aca047c14305cd 0x29e44b240d1876e 0x200414a824b06f2 0x13a429f8c1881c3) (w 0x1eac46e41438956 0x8d4116867e8363 0x7ae4f882d883af 0xb6621a85cd1415)))) (q (q (q (w 0x1f12013c001004d 0xb342f342e38fd6 0x13942bb852d0522 0xfb418c80d509c6) (w 0x163446788e913fa 0x2d340ee434188e6 0x9440c743d193e2 0x64c4c18c970aee)) (q (w 0x8ce1108232831f 0x10761738d1901f5 0x2382047cb4f011d 0x1f34216cd4301ba) (w 0x20a44df8810896b 0x20da260c02710ce 0x105440f8899137e 0x238407d44c18982))) (q (q (w 0x1a603482ea89b7 0x91c06c8ba904b9 0xf044c48d048b3b 0x11cc2ce80690c3a) (w 0x19f2034c06100be 0x136a14fc3c1053e 0x55226dc3bf01b2 0x1a40a8861d0782)) (q (w 0x136c11c805f00c2 0x584004406988e6 0x21920aac93b04c2 0x1140c5459d8832) (w 0x9c538848c8317 0x341465c80fc8b87 0x19344b488e90dea 0xb4416a86450c86))))) (q (q (q (q (w 0x11cc0348ae10202 0x105411c85c280d3 0x1a611c806881fb 0xf0e50483c30e95) (w 0x137c0ee83250b66 0x1acc2c6880100aa 0xc3426189d703ee 0x7722e1c4eb0956)) (q (w 0x16bc17b8c5d0786 0x170c2968069116e 0xc344eb84c303ee 0x22a425584eb0d66) (w 0x9c437880110ae 0xf0e207888c80d3 0x3f4013886f00d2 0x28c440f40698982))) (q (q (w 0x9c47a802700d2 0x128a034c02711f2 0x9c3df40fd9116 0x1cfc0d182608983) (w 0x68e2cb87330c56 0x170e2d787fd11c9 0x193408081a30f71 0x1a468d85970e66)) (q (w 0x68e0348d1b0f6e 0x1a40d18b330ee9 0x12ac27589d680d3 0x25a446785dc8347) (w 0x171e07d86450c86 0x21cc48a847301aa 0x2194278829b131a 0x25a2e4c02710de)))) (q (q (q (w 0x25e0c9829b09ba 0x12d20e4c1c90d21 0x77225ac25b0ac6 0x24d425a44dd842a) (w 0x173603485c9082a 0x25a307c0410db1 0x192c30786d91492 0x173603485cd0d16)) (q (w 0x17242e684151119 0x172601388f500d2 0x1022e6c22d02a9 0x18f621f860f8c0a) (w 0x3ec32289690969 0xb342d785f708d2 0x1a7455287db116e 0x18f43e68d430c96))) (q (q (w 0x12d630788370b1a 0x350c21680910c85 0x22dc3e682d7090e 0x172430784b50c02) (w 0x90c20e409180d2 0x894602441d84b6 0x9840a782ed0202 0x1934315869f0326)) (q (w 0xf02216c5970e66 0x10b445944b5846a 0x12ac0b98616885b 0x1a421680908b93) (w 0x139446d8a9c8123 0x23142f082cd0a5a 0x163423983410ab6 0x1e721a0c8e9119e))))))) (q (q (q (q (q (q (w 0x33da216c2ff05f6 0x36449b42338466 0xbb2307cb8901f6 0x1a225ac2e7096a) (w 0x12e2048c09109e6 0x103c3be44b98056 0x1c8a31ec0270122 0x12ac2e481090cda)) (q (w 0x1772084c4f30b1a 0x1ccc315876f08ea 0x1e042cb8727119e 0x64c27983408b93) (w 0x1e521a0c5970e4e 0x1dbc071815505a6 0x1e3c2d781090f06 0x1ccc31585c90682))) (q (q (w 0x1a431e87810b2e 0x9c3be87870ee2 0x325a034c0910eee 0x14b416684e70aee) (w 0xfc40a088c50632 0x163446788e907da 0x24403488f681c7 0x18dc1304069804e)) (q (w 0x7401082f88123 0x42618a831106c2 0xc5617982f507d5 0x25e27880970b3d) (w 0xd0611c8b1d01fd 0xbce17982f513f9 0x20521f8c7cb05d9 0xef41f644e79666)))) (q (q (q (w 0xfaa2eec47d0b93 0x3a42994637956a 0x212c3e145338532 0x1a2601389188c7b) (w 0x18de46286370bcd 0x1a46437884b0f7d 0xa22362c92d19b9 0x2b12364c56b0af2)) (q (w 0x402367c3b50abe 0xdc1f146d58daa 0x14b461140378992 0x1b7622484a48db3) (w 0x312a113c22705d5 0xb5411346df833e 0x1b8e2398bea844f 0x1b7a0c5c18b034d))) (q (q (w 0x1ca44648af70a5e 0x1cbc38c87271342 0x255416787b68dbf 0x1ab237ec3a70876) (w 0x31f43db46ff9972 0x26142ad84ce8e2f 0x133c1f381408edb 0x2684467852f16a2)) (q (w 0x1bf4251414191d2 0x206c4068cc70942 0xb9c11682351196 0x2494399869f0e7e) (w 0x1b721f3c5970e62 0x117c3db44cf8752 0x128425183a7161a 0x203401385bb198e))))) (q (q (q (q (w 0x105c3ba88cb1036 0x1cc4467892507ce 0x11521f3c5970e4e 0xc6c47944559992) (w 0x2ce425146dd8a62 0x1c9c37ec8e9119e 0xf9a3c8c731124a 0xefc1f743e79666)) (q (w 0xbb23cacd030c3e 0x31f43e247a58462 0x2ddc68180fa8f97 0x1f9e399864d0fbb) (w 0x1fe6235843b0941 0x128c250843b1651 0x1ffe2978cb88ffb 0x1152407c0d5157d))) (q (q (w 0x2494252854f06e2 0x115639787190e62 0x1cfc35682350f25 0x1ccc31587710ff2) (w 0xe9c2cd8731124a 0x13e418683468f27 0x21362a5873e907f 0x260c30881df19a5)) (q (w 0xc2698d150ede 0x1c7c1218245109a 0xc6441f87830952 0x2afc1f580d50096) (w 0x2c341de8429084e 0xe9c3ab80770f26 0x67401385bb1696 0x1e1c3b9877107ce)))) (q (q (q (w 0x105c12b80690f0a 0x268446787330cb6 0x128c1d28cc70e4e 0x166c39889250942) (w 0x12d429786fe8007 0x331c001878f0f22 0x1e1434f88e9124a 0x1a439987270e62)) (q (w 0x1e1c3b882570b36 0x13e407c4003882e 0xed440789948097 0xf9c256866d18a6) (w 0x105c2c485af0ee6 0xb0460789f081f3 0x109e2c4824b0526 0x5a40c98983192d))) (q (q (w 0x109c03a8ce901f2 0xf9c10c82930ee6 0x30d207cc4170496 0x1dc02587830282) (w 0xa4c29783970eae 0x3540718c348283 0x5043c283990326 0x1ddc14980f90f1e)) (q (w 0x276420b83e70006 0x23a43b64003882e 0x5062e6873e81f3 0x1f1210cc8ef07d5) (w 0x1d6403b883f0282 0xe942cd87330c56 0x37c5a583e70632 0xc5410c800301ba)))))) (q (q (q (q (q (w 0x24942518b8f119e 0x1c9c399862b0e62 0x3743e480030b36 0xc4598003171e) (w 0x4040b084b88283 0xa439b8a5a8433 0x2e3c08083e91a06 0x33ac1a78665062b)) (q (w 0x18ac326846b08e2 0x166439389a10e66 0x11c422a84cf0853 0x1664398892508d6) (w 0x18ac326831488ab 0x166439389a10e66 0x2ca422a43158cd2 0x132a18ac31508d6))) (q (q (w 0x13e4186816d0a46 0x16bc3da87c50906 0x10a41b68371170a 0x232423a8469094a) (w 0x166c39889250e52 0xc0a083150a5a 0x16ec01383e7033a 0x9c2dd8315109a)) (q (w 0xc0a083e7033a 0x13441f480fa862b 0x50418a85010a06 0x1c9c4d087330c9a) (w 0x50404980030b36 0x50423a87bb0f72 0x1a40a084750f8e 0x21c57e4093882e)))) (q (q (q (w 0x16241498adf0932 0x1ccc32680fb01aa 0xc1f380930b36 0x26040378286810f) (w 0x1be1498847059a 0x5a4572860b0ba9 0xa4c0378a4d17b2 0x10d406a849b0b22)) (q (w 0x1cc449284a1171e 0xc1f380870b36 0x13e44eb40038126 0xc0438cac80df) (w 0xac25d400387ca 0x3e439340878052 0x50665683ec8127 0x1974543884f0c35))) (q (q (w 0x91412380df02ca 0x3ec04882610406 0x1a7c39f82e704b6 0x165c399862b0c9a) (w 0x594115810082cb 0x165c399862b0c9a 0xc207881482cb 0x1b0c42e83ae8457)) (q (w 0x144c356867b0782 0xc562a885550a2a 0x1a22115cb330455 0xdc600187810006) (w 0xdc21d7c0cd0e45 0x4cc3b743e7881e 0x141c11a8af68267 0x2b9c65c831d19a6))))) (q (q (q (q (w 0x23a438c8b510dba 0x14bc393872f1342 0x34521f4c2d505a2 0x52c0a488090d7a) (w 0x23cc18e8cca8853 0xefc62f445595ce 0x12e6123860e877f 0x199c25c821908a9)) (q (w 0x2b9c479831d0312 0x35a222ac4a9041e 0x1b6422a44b98006 0x2324399862b0c9a) (w 0x166c39389a10e52 0x8ac0ce86010b86 0x1f4222ac3e708b6 0x10a422a84bb9a36))) (q (q (w 0xf9c07b84b9059a 0x143c642445587ca 0x1ee22e1c85f1812 0x346c22d893f084e) (w 0xf9407b82cd0852 0x12e42e184550976 0x166c39488c90456 0x1f12214c84707ce)) (q (w 0x10a61f384291a36 0x1fac0ce87c907d1 0x166c39389a11686 0xc545ba82c487d3) (w 0x2b9c5d8831d0a0a 0x1b745a888dd1972 0x67400183e90a5e 0x2d0c397871911d2)))) (q (q (q (w 0x1f142cd87271342 0x8ac1f384290fd6 0x162415485f68457 0x321430085210826) (w 0x104c3c742a98b5e 0xdc411582cd0552 0x1654399869f05ce 0x24e04985928457)) (q (w 0x1c9c47484170265 0x12e2099c22b0b2a 0x221a099c133081e 0x4ce0018133081e) (w 0x142a115c00309cd 0x894392824300e2 0xb3439f8381192e 0xa640c9853305ce))) (q (q (w 0x1ccc315869f0456 0x20b409980690b2a 0x4f464b42438006 0x64c125842704da) (w 0x1fb409988910526 0x18f4121822b0006 0x13cc53f40038006 0xa099c5750ad6)) (q (w 0x2d3c45b4003881e 0x8ae1668c96827b 0x1392121c39b0a89 0x21ea154c4b10be2) (w 0x239c40d42c58812 0xb14454889518de 0x231a18ac87b113e 0xeb43b4832700ee)))))))) (q (q (q (q (q (q (w 0x100c4448b55074a 0x232438c8baf0602 0x31bc394872f1036 0x22a418a887b0b32) (w 0x2b62162c89f058a 0x23442df4315819a 0x2c7a1b8c5970e52 0x29f45e88921097e)) (q (w 0x6221c0c5fb160a 0xc7c3578669171a 0xd3426884d3009a 0x26842818501038a) (w 0x165c39787190e4e 0xb1443d84091152 0xb163018754838b 0xf4a1a6c2d70bcd))) (q (q (w 0x144464d43e791de 0x104e28785be87d3 0xa42214cb610d2d 0x157c1f5445581de) (w 0x1efa258cc07070e 0x8442a944b988ea 0x158c12381248423 0x52c0a6857a824b)) (q (w 0x20a4013882a8977 0xc01386be897f 0x13140fa803a89cb 0x2edc0138c7e83eb) (w 0x14fc1968c9889cf 0x161c248850c865b 0x4040218b7c8a07 0x182a282cc1701f6)))) (q (q (q (w 0x142e2ec85d70b5e 0x5cc26380330375 0x12ac27484de8067 0x67c25b450d8afe) (w 0x1d343a788c90e0e 0x12a4693852f1842 0x10e41a7419f8a22 0x2e5c23989db198e)) (q (w 0x19d434782db0b46 0xac21845338cfe 0x4041ec83d30086 0x11c26a455381f6) (w 0x1165c980ff008a 0x112c35f8a8d0045 0x2caa011c4350886 0x13a426340478752))) (q (q (w 0x173605380f48b87 0x176614d84f11901 0x53c2ae84130995 0x2552209c26104b6) (w 0xc43245f18406 0x53427145f7804e 0x162c19386038292 0x125469b460f8fd2)) (q (w 0xc25f4611892e 0x1a9433c46899056 0x2bdc67d81e1063e 0x17fc10b46af9896) (w 0x107c40046bd8afa 0xa644dd46c38ee6 0x1bfe16b87bc8db3 0x1ed238fc47b0f69))))) (q (q (q (q (w 0xa54644473785ae 0x420b86be8e9b 0x6c00a801f0eaf 0x1da6188852a8eb3) (w 0x1d6636187590ee5 0x51c18585210991 0x2efc35c476d829a 0x5242c784550db2)) (q (w 0x7c00a87130296 0xe843f944558036 0x11521cec587073a 0xe863b986c30eb2) (w 0x242a22ac3bb07a5 0x1314295814d028e 0x1b0e0a68147039a 0x1c4a36cc52f17ed))) (q (q (w 0x5442c84e507fe 0x12ea3acc01b003e 0x1c4c1e385b10b1e 0x6c00f801509ca) (w 0x1abc5c085068ee7 0x1ca446487fb0fbe 0x1cbc38c8731124a 0x309410785ab0b52)) (q (w 0x17842ac84d1009a 0x1b4c29789a111d2 0x2972357c5930e4e 0xe0c18f86a5089e) (w 0x1abc3f8876d06c2 0x156c2d484d1009a 0x1f7c2f086d30ab2 0x7c00d84e50ff6)))) (q (q (q (w 0x2684394891d002a 0x14bc2c9872711d2 0x113e404871f0ee6 0xc7c354842b0cf5) (w 0x11c573804d071a 0x17863fd87df11e6 0x10ac24e84411969 0xf1c1b0838307a6)) (q (w 0x1fc43b684bb076a 0x1c4c2dd87df0bc2 0x178600d801f002a 0xe0c294802b0fc5) (w 0xf4c1ea83610882 0x1db425d83b5078e 0x24741d087fb095e 0x1c4c2c385930e52))) (q (q (w 0x6c00f801509ca 0xc7a1b0c44f0b5e 0x300c26846af976a 0xd843f8471f89a6) (w 0x2974352871f0952 0xe9c55787fb0fbe 0x178439889250946 0x1c4c22785870b5e)) (q (w 0x1c9c4d0872f0e32 0x13942c98729123a 0x10dc00a801f0036 0x1ca448e85e10942) (w 0x1cc449287271342 0x161c2c9872f0e32 0x1394389844f0b5e 0xd8600d801f002a)))))) (q (q (q (w 0x14a403384af0141 0xed45a583d50056 0x10dc2d785870976 0x18d43f18b8f0086) (w 0x1ccc32685531722 0x113c5578729123a 0x5427287130742 0x1cc4492801b003e)) (q (w 0x14c43ef87fb0b26 0x33041af444f86c2 0x113c39687df0122 0xd842988553086e) (w 0x18ac48e8925155e 0x1ca4398869f0c9a 0x1fec1d085930e66 0xd8600d801f002a))) (q (w 0x1ae405089bf0e59 0x183c27586bb09e6 0x7c1b087f509ca 0x1f941d0801b002a) (w 0x7c00a88590eb2 0x3618036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,139102516093015),(4,762603103169222970812621963268),(7,761166616981053492),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,4361203391989789400602839052197981),(19,16979255381),(25,70126147164344535259332741),(27,39216871107069651019518920144064970920),(29,71335183677961894102401192),(32,140754200354985),(34,108209191496116882018344967),(35,1657385142790660173),(37,9335083926778918805640),(41,13825794191),(42,1071984270167023791),(45,1116985623434682453),(52,1139537711398584407),(55,1031448573777354916),(57,9335097462319832473769),(58,125906699329705),(62,1040435979876712617),(63,631419546256333135840313393314),(67,1603340847749865477),(68,1148557009912299708),(71,1116962534630080565),(72,175942530408493),(73,6788973842805157511255),(74,1612358493842235462),(75,136904701190294),(79,193520556802125),(80,8412530502476195242009),(81,14094753694022032531518),(82,1531274456545288211),(91,1720444883556876319),(95,202317388062737),(104,3579082729299831414806),(105,77380587539282836839481501),(112,77078171616917000564146296),(113,1022608294704956338390071697430),(114,1720550988039798831),(115,25994340227052891329839108),(117,968373436022988947),(124,15237839337041427152983),(126,495449291633590320),(129,9298203974172413362340),(132,1031444175731146949),(135,1279072877815259165),(136,619027450555899340452879679642),(141,1062977070777532553),(145,62870636581021727692275848),(146,126034206426482089140838406),(148,136899666870296),(149,9187550532977523703905),(150,101715093651496),(152,307042076661112990063823175724),(153,127007754363015),(155,572013783833624593),(158,139654620708927),(159,1616862093402497118),(160,103372529486863891299975190),(161,1148554809681158351),(162,153934379556881),(170,93091199274969922682601478),(172,13134536697925339521029),(177,10773132750418941878276),(178,4464562473632761446425),(179,10773348927599370608644),(181,55617266207344130883035289),(186,981897982156013608),(190,810742502202318980),(191,1026915284316102788),(192,1026919682631049348),(196,1324083581899038726),(197,732949363068038787095003955209),(199,77077581330115491655917730),(205,1035923583082487942),(207,4686036001307275018281),(209,127008962683044),(210,9445881522749001547966),(213,10920936384940078211079),(214,544961945942654984),(216,115465624213971494951698470),(225,92915846799445),(226,876630),(227,9445872513899338244253),(228,38085074311363110877102110),(232,436900847076171861),(235,224857241894961),(236,2150158270771006118239079124811820),(237,197370861035621),(238,102266259734690),(245,76471347307691621823561876),(250,71335183677961894102368397),(254,16913375373),(256,202315508604967),(258,10551960975468025602070),(262,544994935318159401),(263,1612345298024652847),(264,1445715960773869616),(265,140754200354997),(267,77380661434359820144066734),(268,107604728577300715888910341),(269,1144052860663316666),(275,175930383654953),(276,14610298719827592052777),(277,1040432680939077695),(281,1144041314314608809),(287,860291444757594268),(289,131407076188334),(292,1603372184301772898),(300,169328750534692),(319,616568497283720817802066059390),(320,1657385143259996197),(323,104465954029718),(327,8265145763751085457574),(334,9150233644883486949438),(335,122106193731505510311919660),(340,631419546256445733528854118550),(345,1108009767241474203),(346,2555846082063747991168796903096350),(348,851279847053607069),(350,1139514621251829917),(351,138555176222816),(354,25703735327),(355,69826169782320),(356,1720444885033271343),(357,9408969982265559056532),(364,6896655642894879040927434432749650),(369,8412287321291396669465),(370,117661972979867),(375,80273342496835),(377,1540300898059345987),(379,1148545463832322223),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(387,15976758422209103831069),(388,1459221259950268420),(394,8449568153646822473861),(395,1026937276964839556),(399,1468220762757849094),(400,1468229558850871302),(406,9408884439714182652111),(410,1062975419496824969),(411,619039843447665090482360778939),(414,495455339148984400),(416,22541666271240),(420,1148538315932745878),(422,1720444884026638367),(423,15053020595190753755202),(425,923326993851793540),(427,932334193106534532),(429,1585335794821341201),(430,986377388634980484),(431,33551491928950896100589612),(432,139104865247329),(434,1585320401323008069),(439,202317522370607),(440,68727665008748),(441,130857387729111),(444,125906229338245),(445,1139536613564719249),(447,136901949825159),(448,77380661434361466324426914),(452,202317387915312),(455,202318663221295),(458,37782953658532082238308398),(459,60479649857553),(460,127005741097110),(462,77077212323189069018480783),(463,1040445326530781329),(464,1335320),(469,202316515500080),(471,64381978300462753186365464),(476,1026922432013565992),(479,1540282755445891091),(480,1819524075560099884),(481,136353737015392),(486,981902380739747986),(488,77380587498728999716487330),(491,114852565035852490252918852),(499,1531393204271358005),(500,4686036000207494955093),(504,1819630179841818665),(507,136904230830164),(509,436900846270357512),(521,114859317102700197466578997),(526,96725430024662885794750489),(528,136345281011742),(531,9408978992213592973474),(532,176480005693532),(533,186923352809557),(534,70126220694607953212260484),(535,1004420378876600466),(536,32039670540121858879045636),(543,1116958684124225559),(553,77380439942792452984569952),(554,186923151433747),(559,1540281106178498585),(560,1153060607123431581),(563,8265136760400524206236),(577,9408965508355497230498),(581,15100747896),(582,3221430294),(588,140200081907862),(598,15436906723),(600,108211478892374324280942662),(602,222122824687722),(604,954816453692547156),(607,1139528367697461300),(608,139102448705566),(615,193520556679197),(620,2751668246),(621,51682885181459),(622,860289795288826018),(626,9334710100518767632471),(627,9335034403677772824780),(638,1697925787183595597),(641,1148557008301646014),(642,841883855432596268745663037465),(643,32946955232168386186657838),(644,131407076245551),(645,9335169523762027266236),(646,1121527164602982598),(652,5756068766866458976280),(653,14021128846212858519629),(654,14021128846212858257453),(655,307042076661112988414421516332),(660,32040223973969267557703684),(661,138554371571884),(665,4259921471263311311133840405904392612890378270),(668,14093884496543895789647),(669,314470321470415540720478142508),(670,14647975838707683155993),(674,131407076245678),(675,139654017433774),(678,7464813188071975750609224841101335),(681,841883855432555732500256227353),(688,1535786853339668521),(690,1076464776895651990),(695,29058572324),(718,136903425523796),(719,140754200363177),(723,208915598770235),(726,32040297760945562395926534),(731,8120606770),(732,136901949825174),(737,9187519006130528878756),(739,423386197285609494),(740,1540282755714834454),(742,963853893275656326),(744,1040455771085996201),(748,1121523312151003272),(750,1540300897656692758),(751,1720444884831576111),(754,7748194942240954539450896461873196),(756,5030347102987121300250046021148697),(760,2150158270771006118244577152737324),(761,115465624213971494951764030),(763,1139533859148005463),(764,1153061708313116862),(765,140754200363189),(769,1108013067185733795),(771,436896998315253785),(775,127558852304982),(776,9408843898519966613556),(777,1769950938648330244),(778,117656267702335),(779,8560320698775009263749),(780,235303877705781),(781,1751958533056086060),(782,1823994134176776196),(783,1842008532686258180),(784,7748447747163028619411),(785,229256563753013),(786,29140413784086),(787,22884630576),(788,68725651447861),(789,3547445),(790,8523427187534893187208),(791,19948751844240868136501252),(793,3252489),(794,3350793),(795,63477573991950504935607605853692813374),(796,2535563671855448907461402672087084),(797,262474421489161483201370275844),(798,123153826127968),(799,76775866388575340004229286),(800,1441287133038264470),(803,1878047777414750213),(804,9371909852130196578344),(805,3514649),(806,3547417),(807,1932095923027591238),(808,229253879201845),(809,3514653),(810,3547421),(811,3383583),(812,1044961022799421573),(813,3547423),(815,3252517),(817,9371648620262064889941),(818,3252519),(820,3350823),(822,1126035161941188755),(823,3449129),(824,262470492037476332793191866414),(825,3547433),(826,1769972931565568044),(827,14352044320389790793794),(828,1783483730447679532),(829,14499618272979467206722),(830,1819512527466643500),(831,1842030525603495980),(832,15089616805076205092868),(834,3506217),(835,1787965337157812228),(836,1139528365549494324),(838,756671263690522649),(840,136353669963860),(841,1261055727171215367),(847,3547457),(848,3252549),(849,16710893598),(850,3252551),(851,3318085),(853,3318087),(854,14942340130748496445506),(855,262470492332633250670230126598),(856,950360688592978068),(857,1139538264443338957),(858,33249260523574189116170278),(859,80273342496875),(860,756685010740740136),(861,1026900988382969956),(862,9408979025202230313134),(863,954843394345042004),(864,262472305868950137102397882384),(865,138554036232355),(866,3726521555206640369705),(868,116011228922022),(869,6641584539998488272936),(870,127008962322565),(871,107602515472442520020607012),(873,1860056472005361702),(874,29139474259976),(875,53332622934064),(876,572013784034836511),(877,3514711),(878,1612345298226176079),(879,13909417048110218911785),(880,3689691126247949647876),(881,572023679639846999),(882,7859209291242790887558),(883,1134987379439861884),(886,53332488618032),(888,1112516666678870180),(889,1143994578694602878),(892,1878069770868924493),(893,3449189),(894,124834577955048839111696463),(895,657599221734563903),(897,208915598884965),(899,3449191),(900,3481959),(903,8412165710906445701145),(904,1585336894333083677),(905,963850593599782998),(907,12987264485961411256360),(908,3481969),(909,1107986675348791319),(911,108210888628097960200814670),(912,1035908187637710950),(913,684627416702812184),(914,1008886589873487968),(917,3121529),(918,810728206269186100),(922,657604719426961424),(923,10939785279),(924,1031448572636463213),(926,1612349146651058246),(927,991280),(932,4685968442363652587568),(933,1117012568181407864),(934,959366238378950809),(939,5645361285776857309271),(941,68726255165481),(944,1116976830361927800),(947,92367500550184),(948,9298226492169678004396),(952,548888),(956,99517144924293),(957,1044962122311188646),(964,25301082143),(970,1012738318503066872746860396548),(974,1044962122311188649),(978,21475205161),(981,1612356293946564646),(985,9335097462319832539309),(990,80273342496798),(997,12987534703588656513111),(1001,193520556802065),(1003,9224493560170953719986),(1005,4160954390),(1006,15090697708023262289945),(1008,881501563282706316697627066372),(1009,8120377352),(1011,15091134557187117228057),(1013,572023678968258585),(1015,4685936921015491215398),(1019,572025878663061589),(1020,1585320401255981085),(1022,123323420585954960468361245),(1023,1720444883556851799),(1025,14093884498193163231319),(1027,14093884498193632993367),(1038,1261100260479270937),(1043,74356280539201229489848452),(1050,262463237929012188374643032068),(1057,9408668237791386419350),(1059,991294),(1061,8523816991),(1065,1044936280432255139),(1066,1035926878865449012),(1068,1116972980930379896),(1070,8120680465),(1072,1531292599292977237),(1099,631425591586668726654827495614),(1104,4058770141607484588068),(1109,6789203551128319410278),(1111,25502392427),(1117,12618036870511105556559),(1118,1107989974287294614),(1120,50583374045225),(1121,14021056788617746849869),(1123,8523332619641111781512),(1124,3416421),(1127,3383639),(1128,3416445),(1129,3121505),(1130,4612235516962065334364),(1131,4612235513113774637133),(1135,175933135773736),(1137,8412399899737007513685),(1140,3383679),(1141,3137917),(1142,4612235518062315143248),(1144,1148557009912430812),(1145,1612349146651205702),(1146,98964100251700),(1147,8053751832),(1149,136349710483552),(1150,10268639328),(1152,98966314844212),(1153,3137657),(1154,136900472733736),(1158,9371986446864805601430),(1159,1657385142521823249),(1160,4686022494356415168604),(1163,123155570753620),(1166,3416405),(1169,9076843046387410722982),(1170,3514721),(1172,139654017376430),(1173,4161183794),(1175,3449173),(1176,140754200363192),(1178,1116958684795887703),(1181,169331569106989),(1182,3137857),(1188,963840147366527024),(1189,7748667831708851914846762539794462),(1190,6198795141428650868776),(1192,3023207),(1193,2891897),(1194,262470492037476332793191841836),(1195,10134429721),(1196,846777897163399315),(1197,959370087072440467),(1199,77380661434351023514378446),(1200,1148522370933604502),(1204,3416373),(1206,1531292598621872157),(1207,22884556836),(1209,3136315825087020679204),(1210,10268639318),(1212,3726683702387559399460),(1213,1031445275242807444),(1214,1071984270166769833),(1215,1139511872942481556),(1217,140200551743650),(1218,1720444884832018526),(1219,25703202864),(1221,3514709),(1222,1148557009912398008),(1223,9297843613625530097688),(1225,3449209),(1227,756688860172288040),(1228,8120680496),(1230,991299),(1231,66526292648004),(1232,3383655),(1233,1720444883154198590),(1234,116010826121366),(1235,9335052421375286984858),(1238,186922681532467),(1239,1040432680804884615),(1240,563016480385048643),(1241,169333045501988),(1242,572025879065509936),(1243,1279091020159754252),(1244,968375086901149846),(1246,68727597662291),(1247,6778429481),(1248,208915598712924),(1249,2621481),(1250,2621617),(1251,4686036011753105244222),(1252,136901613223960),(1253,3121473),(1254,69827377725502),(1256,1531292598487629853),(1257,2621457),(1261,1585336894333091927),(1262,3449175),(1263,3137879),(1265,175930383663135),(1266,3137895),(1267,1148557009912447198),(1268,66498779337645340180627590),(1269,1031425481885720733),(1270,9298203974172413624516),(1271,76171071437359852419358856),(1272,1139514621721690274),(1273,17047216301),(1274,76170886956420413016080517),(1276,14021128846213328445476),(1277,101167217803412),(1282,9408947487359716966578),(1284,1126026915603955899),(1285,841870561897736548819600580690),(1286,209463475421276),(1288,117657945956485),(1289,563017030140936284),(1290,1139511872942481555),(1291,8389361709),(1292,210015244632123),(1294,1139511872942481541),(1295,3579091739247999860806),(1296,1711437685778645084),(1297,9335160511064878760114),(1298,1531277205324840989),(1299,563009333559525456),(1301,1148555905367113890),(1302,68727664902206),(1303,68727664902192),(1304,136900472635432),(1305,208915598884909),(1306,139654687866964),(1308,193520556818449),(1310,1711554783766872149),(1311,2809904),(1313,3121509),(1314,1711436586065633372),(1315,1603350193733673028),(1316,18791718937),(1317,136901815607429),(1318,103366442524836),(1320,136901345706132),(1321,1117010915222388856),(1322,68725986992181),(1324,4612235516961729716306),(1325,108209708004949294739423255),(1326,14610298737421724516418),(1327,77380661294714143345311906),(1328,208915598639187),(1331,136353871233108),(1332,9408947493954839863391),(1335,20736843784),(1336,954810955395702807),(1337,12545173125541533229092),(1338,1878047778421514276),(1340,828761849185280148),(1341,3394583760612538630152),(1342,136901815607460),(1351,3407920),(1352,563017030140936221),(1354,66524010659876),(1355,216195324518277128),(1356,1585320401457291293),(1357,2941269),(1360,3375145),(1361,3449113),(1362,21475876895),(1363,2621631),(1365,34088081891350),(1366,1116962534630105183),(1367,193520556744781),(1369,3579082729299630088214),(1372,1040435979876712623),(1373,69827377963100),(1375,544987237797478422),(1377,572025880273731646),(1379,846777897163235461),(1380,1035944471051493460),(1382,1022420481855627428),(1384,1040432680938946695),(1385,139650796069038),(1386,1711436586065502237),(1387,1135011021691650204),(1389,1108016912322150575),(1391,1107986675551035542),(1392,572017632124321840),(1394,76473819184912146277613718),(1395,1612349146651205670),(1396,1040435979876737174),(1397,77078356174455570609537186),(1398,563016479579717661),(1400,572013783363747871),(1402,846777897163571333),(1403,1657394489109307440),(1405,1107986675349635135),(1406,9408668239440653861014),(1408,9372053976120003051668),(1409,208915733127260),(1410,77380661434328480975593634),(1411,17181909161),(1412,954848893111279751),(1413,1116968032187777040),(1414,20605184100368234344513846969725632540),(1415,563005484933038128),(1416,572025877991653407),(1417,1720444885033213983),(1418,69827108929567),(1419,1747442840008957956),(1420,4612163455519736479785),(1425,954832948111769641),(1426,202326179414064),(1428,15053020599039849799746),(1430,1585320401255964703),(1431,3547177),(1432,3088425),(1433,991273),(1434,136353669611561),(1437,136353737015382),(1438,1585336894333083733),(1440,153933708468243),(1441,196821105041475),(1442,130307430523052),(1444,77078171589914098054824056),(1445,991249),(1447,136347965653055),(1448,1612358492500041798),(1449,193520556802127),(1452,9371914346387263750270),(1453,195729983045699),(1454,1585335794821406800),(1455,208915733127269),(1457,1878069770869022805),(1458,208915598762076),(1459,208915598639163),(1460,9408965508355497582782),(1461,208915598639149),(1462,1531292599292960835),(1463,103366241058964),(1467,153934379556869),(1468,563016480653590596),(1469,544994935452770340),(1472,13209454080476299665487),(1474,1603340847884836932),(1476,1387164214124494853),(1479,8120377366),(1480,123314344747336099095494722),(1483,14094897809210108289103),(1484,1711436586065633325),(1485,21475876923),(1486,108312969494662),(1488,21475319839),(1489,1026940575633997924),(1490,1711543788650594349),(1491,10920927381589449711621),(1494,175925014814737),(1496,1720444884026376251),(1497,8043748802220791185540),(1499,981902380337037398),(1500,1445725307562344510),(1501,69825498357791),(1502,69827176415294),(1504,1139540462862303419),(1505,9187505472788638302376),(1506,572025878663118940),(1507,572025878663102495),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,4685909895568832315421),(1513,1657393389127729200),(1514,1585335794821480533),(1515,1585335794821480477),(1518,959366236432547868),(1519,123323420585954960334340162),(1520,13134568224772871299149),(1522,1711436585126035547),(1523,3121200),(1524,5132058759699407531524040141357188),(1525,66526963810396),(1526,572013784034779167),(1527,436900847076155474),(1529,77380661420849021262217422),(1530,1720444885033402462),(1531,572017632325533727),(1532,64382089111547529435299997),(1533,66526963794000),(1534,7895778481180013936688),(1535,7895778477331723239472),(1536,13209309965288424849455),(1542,1585320400517718047),(1545,262472608100405034161413668908),(1546,9224480048822248685746),(1548,9408961004756541432034),(1550,101166210342935),(1554,1720444883556876350),(1555,1720444883556900895),(1556,495449291499372592),(1558,1540278906014343187),(1559,9335178527112722612397),(1561,1585320400987488287),(1564,1121526065091354820),(1565,6678478045741919027240),(1566,7859128219301800099880),(1567,1121523316177813639),(1570,1148557009912316094),(1572,8449437547608159789189),(1573,1603340847884836900),(1574,563003285842878486),(1575,1148555359101272242),(1577,1148557008368713906),(1578,1531277205324726301),(1582,1148545463832297679),(1584,1071984270166999255),(1586,70126147096801536703266948),(1587,1062977070777933988),(1588,130307430326444),(1589,71637304344289428509073540),(1590,22817710147),(1593,138554371571901),(1594,202317522141225),(1595,968378385436033174),(1596,4685968444013859700798),(1598,1585320401323089951),(1601,202326046023728),(1605,1564793),(1609,139654017433777),(1611,1040435979876712614),(1613,4686036004055785652309),(1614,108209708004949294739423238),(1615,127008962560169),(1616,9076843046387410583687),(1617,77380587633858430155210914),(1620,16040902799),(1622,139652338819167),(1623,1711563579859968036),(1627,4686022490508124471376),(1631,2576128491667288936085707345477676),(1632,20670013493),(1633,9445872513898734256301),(1634,1022438075987951764),(1635,193520556818509),(1640,123323420671528301392281666),(1641,32038674249289998237229062),(1643,136905774579814),(1644,1008926177124515936),(1646,1387164214124494889),(1647,8560118009301034123397),(1649,1107985025880760470),(1650,423386199433142297),(1651,103915929854108),(1653,119687567288493311217205314),(1654,9187334327205899813014),(1657,12618144951404268347417),(1658,9076870067985174806697),(1660,1148517421923115158),(1663,1720444885033345086),(1666,169328347815977),(1670,1720444882952634415),(1671,1126035161940901971),(1673,2150175605558518084890695901233196),(1674,1148522370530853014),(1677,66526292205593),(1678,1711436585126027349),(1679,119688268305299409180672066),(1680,1783483730783207455),(1682,14611262516536061296671),(1683,1720444885033345118),(1684,21475344429),(1686,8120541225),(1688,1711436585126035507),(1691,981897982156111924),(1692,30225949706237499448532996),(1697,153937466613785),(1698,68727597736028),(1700,101167217795220),(1706,14020912673430140526628),(1708,9445872513899338105005),(1718,77380661434359819607441570),(1721,2150158270771006118244576347389983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225a227c43917c9 0x25ec404856b1916 0xdf42d085a30a8a 0x143c29585bf06a2) (w 0x5340e6830d0992 0x2164402849b03a6 0x13ac00d801f002a 0x16f225dc1470d86)) (q (w 0xf642ad83010e72 0x5340a3844307a6 0x2ca43f387e887b3 0x16f425285a507fe) (w 0x13245ee850f0896 0xf6435f830d0976 0x1cc448e88d1124a 0x13e435c85930e52))) (q (q (w 0x1f7c0a681470d86 0x21641b088050ff6 0xf6600d801f002a 0x23442df855d0b6d) (w 0x13242cd850f0e52 0x20140a68147061a 0x21641ec872d06c2 0x53600d801f002a)) (q (w 0x1cb40a68a550fc9 0x541b0880507b2 0xe843f8801b003e 0x216459986b8829b) (w 0xf6600d801f002a 0x3643898aa718ed 0x10c04380bf0c5e 0x1c6407d810101aa)))) (q (q (q (w 0x1cbc34f864d1192 0x52c2cd87330e52 0x14441d087df0292 0x21641b08805029a) (w 0x67400d801f002a 0x13d436140bf87b2 0x214c03b8240829b 0x10243894361837a)) (q (w 0x9c20a86be87b3 0x2fc00d801f002a 0x51c0e683608977 0x13ec14d81d30292) (w 0x1fec3ef8b190faa 0x2fc0a686bb100a 0x53600d8015003e 0x8ec0dd80770e69))) (q (q (w 0x6c00a801f044a 0x1f5427d8149028e 0x183a0a3c0bf0472 0x73605f84ef0976) (w 0xf6434c8aa31a85 0x6c00a801f0f7a 0x51e0a382eb017e 0xb3435e87371011)) (q (w 0x74c0a681cd028e 0x1fb205fc3a1017e 0x211a05fc0bf0832 0x2bb20a3c8090e6e) (w 0x34520a6c451137a 0x2e3c42380d5059a 0x21641d081490296 0x6c00f8015017e))))) (q (q (q (q (w 0x5405f8859028e 0x170200ac01b003e 0x165c42c401b887a 0xb9c34c89930812) (w 0x51e204874a817f 0x16f20a5cb2d17bd 0x254c0a541cd8a2e 0x1ef416782d30cfe)) (q (w 0xbbc35b8023142e 0xd5c66c80bf05f2 0x54201835d06a6 0x8e42c83ff0d7e) (w 0x8a0a5c24b18a5 0xbf40a586e70812 0x1afa011c01505fe 0x100c66c8a5507fe))) (q (q (w 0x541ae835306ae 0x21620a5c0230e5a 0x52c3738c45171e 0x3541fc80bf059a) (w 0x128c5968c128297 0x1a7c31589250122 0x1afc2cb87330e62 0x336417786b707fe)) (q (w 0xd741a983570806 0xb3c23480230e5a 0x52c1fe87bd05a6 0x161c00a82fd05f6) (w 0xd4c1ab8147017e 0x102c391801506ba 0x1c842968cf48047 0xbec17f8c250bce)))) (q (q (q (w 0x8e435c8903002a 0x100c66c40bf9332 0xd5c1ae87bd08f6 0x8c379801506a6) (w 0x51c37f80be828f 0x102442c80230de6 0x8742a340238b1e 0x1c7a05fc4e309be)) (q (w 0x27b20a3ca5d0d4a 0x103c35f414b89ea 0xbfc0a588590002 0xd5c0118bb705f2) (w 0x74e00a835d06a6 0x16ec0e9875b0d75 0x139c208874a83a7 0x2edc0e986e709ca))) (q (q (w 0xd741a983570046 0x14442b041d3802a 0x52c22186bb07a6 0x1afc27383b70dce) (w 0x2edc17c82ff082a 0xd5c0e98cd90046 0xd8600a835d06a6 0x2edc1b0875710b1)) (q (w 0xd741a983570046 0x144410643a1802a 0x10d4698825c841b 0x1ca446887330c56) (w 0x2edc27286e70b2a 0xd741a983570046 0xf661b08859002a 0xf644bd820d0d75)))))) (q (q (q (q (q (w 0x1afc27286e705fa 0x21640118bb70002 0xd4c1ab835d06c2 0x31f43de43d9802a) (w 0xfe65d1897b086a 0x74c66c82fd02ae 0x1cc449280010d7e 0xd5c0118bb70b2a)) (q (w 0x216400a835d06a6 0x14441fc441186c2 0x336417e841107b2 0x1afc27286e703a6) (w 0x165439889250002 0xd8442c8023176e 0x541a9835706ba 0x48e046812283a7))) (q (q (w 0xdc26481cb03da 0x7c40e58122806f 0xd0c1a280370a56 0x83439a8ba313da) (w 0x74c1f080cf028a 0x1ccc32683a10e46 0x42ca86e70d7e 0x6741b0885909ca)) (q (w 0x2edc17e82f905fe 0xd4c1ab835d0046 0x216201bc257002a 0x13e44f6841509ca) (w 0x36431740cf85fe 0x12a43f180fb008a 0x51623889548247 0x128c21c822f046e)))) (q (q (q (w 0xeb43e9835b0aae 0x111c21c814483a7 0x155c5fd84a3040e 0x86409141458a9e) (w 0xe9446387210952 0x1ccc32682fb05f2 0x1dc39389a11192 0x23442d381d30e6a)) (q (w 0x249439787190e52 0x1b9c28885990e62 0xbbc0118bb709ca 0xd4c1ab835d0d6e) (w 0x48e01b86b9002a 0x48c2ab851d0289 0x249446482ef0d6e 0x169c39787190e62))) (q (q (w 0x14442cc872911a2 0x8c5db84e50dce 0x541ae835306ae 0x105c42c8cd90e46) (w 0xd5c1ae8415081e 0x33c35d801506a6 0xd740118bb705f2 0x1ae400a835306ae)) (q (w 0x1adc02d40cf806e 0xd7401186bf176e 0x16e00a835706a6 0x16c20c8a5519b1) (w 0x1b9c35f80370d72 0xd7401180cf09ce 0xde00a835706a6 0x1adc20a800f0d7d))))) (q (q (q (q (w 0xd5c1ae8023176e 0x16e01b801506a6 0x10d42258bdd07c5 0x48e4e086ba819f) (w 0x33c39488d113da 0x1afc2078cd905fa 0x1cb42c986b7001e 0x1b9c17f82f9006e)) (q (w 0x21640118bb709ca 0xd4c1ab835d00b6 0x13e40914145802a 0x1ca446880cf028a) (w 0xbf4207859319b2 0x139400786bf0dce 0x2edc17c805b10b2 0xd741a983570046))) (q (q (w 0xdc39686b7002a 0x14cc28485f8801f 0xbac3798469059a 0x276c5b384a1174a) (w 0x336463e860d0472 0x2edc17786b7081e 0xd4c1ab835d0046 0x16ec00786b9002a)) (q (w 0x23a4399869f0b22 0x1afc39889250e4e 0xd5c0118bb70002 0x13ac00a835d06a6) (w 0xbfc2dd82f913da 0x1ca4468801506a6 0x92c627400f8b32 0x291451085a10de6)))) (q (q (q (w 0x234400786bb0a22 0xbf417f85990e52 0x3e01b872d002a 0x16e20a8a590d7d) (w 0x105402d83b70d7d 0x160c125857b0b42 0x1d2c0a586bb0a22 0xbf417c82ff001e)) (q (w 0xd5c1ae8023176e 0xdc396801506a6 0x106466c400f8b76 0xd7420a86bf0886) (w 0x3c00a835306ae 0x33c2078cd880b7 0x16c42c80010d7e 0x2edc17e82f9001e))) (q (q (w 0xd4c1ab835d0046 0x3e01b872d002a 0x139427384150e95 0x8c5db800f0dce) (w 0x541a9835706ba 0x5f40188346801f 0x27b426181f706ea 0xeac29a8bf4806f)) (q (w 0x2e4062871280b7 0x3a40768712819f 0x12a41078c008247 0x74e00b800e828b) (w 0x270a103c4291385 0x3552106c5c51396 0x1bd4375862b11a2 0x7ae0f58608841f))))))) (q (q (q (q (q (q (w 0x22da10cca35116d 0x111c252422f882a 0x22e4657889c846f 0xd160788b5885df) (w 0x1cfa1a9c3ff10e5 0x144445c435b83ca 0xd4c44188730006 0x350c16d435d8432)) (q (w 0xa9410486750d1e 0x53c45881a705d6 0x19cc326869f0472 0xd4c44185970e66) (w 0x82610c835b0432 0x208c0b882611075 0x53c1ae889d0412 0x8642cb87330c56))) (q (q (w 0x1ca4468855d0b7e 0x21cc00188b90b2e 0x82610c83531106 0xa9611c873f0431) (w 0xa94411817105dd 0x165c39488d11192 0x53c1048a951076 0xd4c44188730006)) (q (w 0x105c3c742098432 0x170a104c8730412 0x234420942198956 0xa9639987290c56) (w 0xb6e37a83070dd5 0x12ac66b827f0a19 0x34606e80d084ff 0xbbe22188c317f5)))) (q (q (q (w 0xc1e5d98323002d 0x8321a9c2d71399 0x102425f435d88a2 0x26121b0c4151072) (w 0x1a9433d8bcd0b52 0x2e040a343a18d52 0xb5c4da4147955e 0xff42ba8a0a8757)) (q (w 0x2bdc0f08c4a87b3 0x110c0e843f98a2a 0x23542ad8bee83a3 0xe861d0871e8823) (w 0x2d2209c9a111d2 0x36c5c740b584aa 0x8e411d88250c5e 0x166c399864d1682))) (q (q (w 0x193408080250eee 0x1ddc3dc859b0e66 0x10a60f6818e84ab 0x202a25dc8bb12a9) (w 0x23a42f944bf9386 0x1dda264c52f1342 0x1ccc32688330aa6 0xd32272c729123a)) (q (w 0x1c9c47487b908f6 0x157c25382d8869b 0x14b41b9885485b3 0x143623d84a28a13) (w 0x100c416834d0b35 0x16ec1b088370d12 0x1476366800e869b 0xf1c1a482830af5))))) (q (q (q (q (w 0x14fc35985339a6e 0xdcc25584eb09c6 0x20dc3448587064e 0x14d62d785bb06c2) (w 0x1a242d785870a65 0x14ce2dd8361106e 0x15162bc828307f9 0x26c263803505f9)) (q (w 0x6cc0d781b50322 0x32a42f689610546 0x1cc045819a806b 0x16bc24183a30396) (w 0x10d429183d88117 0xd410b8ca31306 0xf241fa808b043a 0x16bc2c385450af6))) (q (q (w 0x1e6422284e4806b 0x14cc1d880348117 0x134c26b855f0632 0x1ca448e87d90306) (w 0xffc41487271342 0x102c2cd8b4b0ebe 0x1acc30885351062 0x16ec1b088370d12)) (q (w 0x320a01ac34d1076 0xc3c1a384c304aa 0x3cc07f800f00ba 0x19343bb80d501e2) (w 0x166c39787190e66 0xd8441b86890816 0x1cc4c140ff8b76 0x15e44d28c770546)))) (q (q (q (w 0x102c3ec80ff07fa 0x1a2435986110b0e 0x20ec2dd8361106e 0x202a039c035069a) (w 0x89411c8be90066 0x143c21985510162 0x2fcc261857b05b2 0xccc1f9830709a2)) (q (w 0x1cc18c83230652 0x1f643598611006a 0x1ca448e83ff1052 0x1cbc38c87271342) (w 0x16bc34485870b36 0xd3441d85351062 0xce2dd8361106e 0x129c0a38b2d0f71))) (q (q (w 0x20a41f28833104a 0x2684201882d07fe 0x166c39889250e4e 0x20ec29a88310d12) (w 0x16ec1b08837069a 0xcc27c84be806b 0x166c399869f006a 0xce2dd8361106e)) (q (w 0xdec3088c8b0bf9 0x14c45a5808b0ebe 0x20ec41885870b5e 0xcc296850906e6) (w 0x166c3988925155e 0xffc205882d1052 0xd8441b86890806 0x1ab425a40338b76)))))) (q (q (q (q (q (w 0x1a7c55287b8806b 0xd8441b85930e66 0x1cfc41b40738b76 0x1a22058c5bb06c2) (w 0x16ec1b0883701de 0x6be3268a4881ff 0x16ec1b08957106d 0x1a2207fc0ff0eee)) (q (w 0x16ec1b0883707fe 0x152412481ba8367 0x12a426a88f30306 0xce418c83271062) (w 0xcc417861107fa 0x1a24039883b0b0e 0x3fc2dd8361106e 0x8e44058077044a))) (q (q (w 0x4420dac23b0ebe 0x27415e80810242 0xe742a1808b0136 0xf1c69b83830762) (w 0x18440da85fd0af2 0x20a42d785870fb2 0x1ca446480ff0366 0x1dc11287271342)) (q (w 0x8ec3af82391016 0x20dc3448503105a 0x1cc41d85bb06c2 0x88c099808c8103) (w 0x1dc041809b1952 0x1e62045c3b306a2 0x14c1474121944a 0x20c045809b0bfa)))) (q (q (q (w 0xb3403b83b50242 0x14e1d98351105a 0x1ee41d384371ae5 0x209423484a30942) (w 0x20c2041caaf1066 0xc64193852d11e6 0x14c04183fd0bfa 0x140c4168aaf0102)) (q (w 0x1d7c4058847059a 0x8d4116823b0472 0x268449280b1044a 0x1ca43938731123a) (w 0xcc41780f70b36 0xd8441b86890b0e 0x6cc41485af0b76 0xce039883b01fe))) (q (q (w 0xd8441b840b0d11 0xce01987770b76 0x51a029c4031059 0x3c41464073967a) (w 0x342040c58f04a6 0x25442a740838886 0xce01988388117 0x2552058c5b517e5)) (q (w 0x8842a340d18716 0x2dc4f28b5081ff 0xbc02786be8243 0xe142584133814e) (w 0x6ce23986fc828f 0x6d607680e90d7d 0x6ee15581ef09b9 0x36c41a4223836e))))) (q (q (q (q (w 0x36c343424981ae 0xdb4370425581ae 0x20f2147c3d507a6 0x328216cc85b0006) (w 0x14aa17ec58d0656 0x130c0bb83e306fa 0xc340d183c5017a 0x12ac17e86590dce)) (q (w 0x1c645928c608347 0x166c4cf872f1102 0x29f441088b50472 0xc0428781fb00ea) (w 0x12ac0bb84c7098a 0x68e27581a310e2 0x9ec4c180ff09c1 0x92c2c6833704de))) (q (q (w 0x9bc13e86208647 0x884148427d8496 0x1562c6819700aa 0xa441cd82ab0645) (w 0x92c255858d0ef6 0xf142b881cf003e 0x88605780a90792 0x92c155827b04dd)) (q (w 0xaec133810284f7 0x73c255833715d2 0x2bc1e483c50ae2 0x9ec11084e084cf) (w 0x12ac2c680a904ce 0x15ec515863e8443 0x1634255824b0442 0x99e0e781d5003e)))) (q (q (q (w 0x29c57482690205 0xab4158826704fa 0x8842bd82b30b66 0x92c255858d039e) (w 0x1eb41ae881e8207 0x15ec2d0837110de 0x2ec05e80a90346 0x143c0fd827314fa)) (q (w 0x7740bb87b3098a 0x12ac2c68193032e 0x68e081801f0496 0xa442bd85ef01fd) (w 0xe6c12580a70152 0x12ac0d184e10ef6 0x7ec13940ff8b1a 0x82110c177098a))) (q (q (w 0x1f0a133c6b30b62 0xccc4f642699626 0x99c10d835504f7 0xbdc02a80af0af6) (w 0xe6c07f822103ba 0x40c0d1877b09c2 0x92c255858d003e 0xcbc02a8546803f)) (q (w 0x6643bd84e100ae 0x3fe255824b0b1a 0x3fc35f80270e25 0x3fe2558659003e) (w 0x664081c65905f5 0x163427084df0292 0x4420a4c01f0956 0x15044c182e513e2)))))))) (q (q (q (q (q (q (q (w 0x1ecc07f8c530b5e 0x3fe0a4824b0956 0x27b426282fd1739 0x15ec1e683550a56) (w 0x92c255858d1456 0xbe2088c0ff003e 0x884263803905fa 0x7c12584ab02ee)) (q (w 0x664494877a8347 0x2fa0a4c1490956 0x16340a482fb06ae 0x68c088801f0956) (w 0x1314189852a8223 0x12ac088817b098e 0x40a07fc1a301fe 0x65c02a877b00ae))) (q (q (w 0x7c12584ab01fe 0x185c17c40ff802a 0xbec0bd8103898e 0x12ac27084df0332) (w 0x163407f8015003e 0x40c0bd800e8223 0x8841ef84c68207 0x17bc4c1857b02ee)) (q (w 0x15c02a82911252 0x12ac08181990ef6 0x3fc00a801f0496 0x328202ac1110b1a) (w 0x14aa07fc58d0662 0xc4c13984c50576 0x12ac17c8039173a 0x131c0bd80228073)))) (q (q (q (w 0x65c0d181dd0072 0x92c2c684e30c06 0x12ac02a80ff003e 0x288a00fc055064e) (w 0xd642a34039878e 0x261c2f140558436 0xb5c2438ae081ff 0x5260768ad08223)) (q (w 0x92c53c88431601 0x2ec064800e82f7 0x1df4013877e8193 0x204401388128333) (w 0x7e275801e8347 0x22d2110c1090985 0x441542678b36 0x21fa13ec829106e))) (q (q (w 0x4ea155c86f004e 0x31ac10c409b8136 0x13a425581090442 0x24a40ea821a8213) (w 0x1ccc34f80a28277 0x168c2df872711d2 0xeba051c72911a2 0xda44aa41d5817a)) (q (w 0xbb417385c50406 0x1a1a110cba516ce 0x9fa158cb770d26 0x25bc1ea427f89d2) (w 0x48e07781228567 0x75213fc4cd04fd 0x17fc1c041d5818e 0x5ee6a4817a8577))))) (q (q (q (q (w 0x882172c3671619 0x2b464b422196ca 0x64c11982fd05f6 0x542558c9f121a) (w 0xbe6129851c815b 0x2b5a17dc0151305 0x10942e043138396 0x9c43343238b4a)) (q (w 0xb161628b12865f 0x2912198c1e1096d 0xc3c26343378b46 0x13ac491434d89d6) (w 0x29721abc58b0956 0xc43443718a7a 0xdb40e64381804e 0x20840018810839b))) (q (q (w 0x70e45681c286db 0x52c00983550799 0x52e27a857518ca 0x1b3a1c2cb2f0e01) (w 0x1bd40d9438b886a 0x22d21cec6430c9a 0x37426c43a38002 0x107c3c68821075f)) (q (w 0x70e0e187cf0746 0x22021d1cceb0ff9 0x105c43881c30816 0xece12589b88763) (w 0x11ac1a78b29046d 0x2c5a11bccd108e2 0x3741a043d98cee 0xf7e29e8d248683)))) (q (q (q (w 0x1c721f1c53d1a41 0xfd62ab83f3965e 0x1ee2212c44b0419 0x11e44aa44338106) (w 0x8c45f38b98894f 0x12fe49e82268963 0x1a5434e89250365 0x135622586ec898f)) (q (w 0x1dda26bc0f10045 0x20b41b0841f0866 0x20ac2c888f50832 0x7c419a43618812) (w 0x63c0b681b90c5a 0xcd60c98c9f09da 0x2822154c3270551 0x1832219c1dd1456))) (q (q (w 0x129c5ea44dd8b5e 0x8b45968ba105de 0x20cc22182ed174a 0x2474399869f104a) (w 0x1cc4492872911a2 0x14c1b088370b2a 0xcc1b083cf04fa 0x24043bb40338f72)) (q (w 0xffc41540538066 0x1ccc32688291a86 0x9f61b088370b2e 0x112c110c2210949) (w 0xcc13e87b886c3 0xd64058403380a6 0x2161bb808480a7 0x2c62478493176d)))))) (q (q (q (q (q (w 0x1e00385ad1859 0xcba13ec44510e1 0xab40ee432f8006 0xdde24b8b48855b) (w 0x64c64b83350465 0x25604a89848467 0x1d32165c2cb0065 0x70c43843358496)) (q (w 0x1254029448f9102 0xf4e22183d280a7 0x1292249c5a3138d 0x2d4c28244a7870e) (w 0x1ccc3268d4289bf 0x142607984d689cb 0x14763be80010efd 0x220c299c00110e5))) (q (q (w 0x1f9400087e88a6b 0x1e84000879e8a83 0x14402782868a87 0x21e4000886880a3) (w 0x157e0f482608a93 0x1e7a1d8c3b10f19 0xff22b0c4430896 0xe0443c4307860e)) (q (w 0x15ae2fb88748703 0x1312197c32f10ed 0x13a425582190ed2 0x110c460457182fa) (w 0x84610882ec8aeb 0x822d0c41f0ef9 0x1542da81430212 0x72c255857f0cda)))) (q (q (q (w 0x42600f8571039e 0xf2e2da83cb0fad 0x10cc0be80af19d9 0x30e410c85251306) (w 0xbdc1e580210616 0x7c27484ab0286 0x14ac01d414384a6 0x158450685c48797)) (q (w 0x143c0fe81fb024e 0x158410784a083fb 0x7d40a781f3024e 0x32b41e581fd098a) (w 0x52c054830b08ca 0x123c27484ab0166 0x126c3048041082a 0xf2a054c01f0066))) (q (q (w 0x4ec0e780bf06a2 0x15fc054857b0436 0x13a4255812b003e 0x126c304804104a6) (w 0xd5413d80be8083 0x3c0a1804106b2 0x13a4255857f05fa 0x21ca020c409002a)) (q (w 0x2a652a8a2f0b46 0x10ca059ca550065 0x204411c80a905ee 0x30e40bc850f0166) (w 0xc3c1a6814b091e 0x10420a86cd0812 0xcc27484ab002a 0x8e41084041803e))))) (q (q (q (q (w 0x193429e87c08153 0x17c53740b39082 0xf542b1843104ba 0x14a452e80b30da2) (w 0x108c05483a9074e 0x21040128325002e 0x842054c52d10c6 0x8e40548347074a)) (q (w 0x143c20481a30332 0xd3461c814f0062 0x4ac29684af061e 0x10427486b300d2) (w 0xc600f80330956 0x68c441823917f9 0x102400f80690a5a 0x4ac018800f0286))) (q (q (w 0x13a417e8041002a 0x263405640318956 0x13a4018829b0d9a 0x7c03481c50082) (w 0xc620a841f0082 0x143c020c55d0b7d 0x18ac3a284c504b6 0xacc368898b029e)) (q (w 0x1efa054c3b707aa 0x2c443e140ad858a 0x106440a82390167 0x143c517412784fe) (w 0x12ac49481cb0076 0x168c40a823909d2 0x15ea01dc2bf1122 0x2a402a886507b6)))) (q (q (q (w 0x27b41e58301039e 0x2fc0cb827906a2 0x1824229803b09c6 0x15fc26681270832) (w 0xafc27484ab095e 0x3a01dc01f0066 0x219418889f50212 0x13a425583010152)) (q (w 0x15615f801f0066 0x30fc02a80370431 0xde00f84e90956 0x10cc00984150799) (w 0x27b40fb817d06aa 0x7c2558c390432 0xccc27482f7002a 0x12ac01d8c19006e))) (q (q (w 0xc4204841909d2 0xde20c88748027 0x4e01884090026 0x4c20f8069006d) (w 0x4e018801f0812 0xbe2018c8e904d1 0xa6c00a823305fa 0x4e25584e90026)) (q (w 0xcec64984290bb1 0x1e7427085d10736 0xa6c27880150afe 0x27cc03e403b8326) (w 0xc5c1cf40558aee 0xd4402a82411422 0x2b6c03e85ed0a8e 0x7ac0c040558aee))))))) (q (q (q (q (q (q (w 0x29c4f980a9802a 0x337c0dc89af05fe 0x64c56d85ed00aa 0x106420f857f082a) (w 0x1f420480970b3e 0xa6c278803b0aee 0x8540c780a880ab 0x17640df80a703da)) (q (w 0xcac19d8a11085a 0x15dc03e805512fa 0x106420480970076 0x13c400a859f083e) (w 0x1efa01dc1930536 0x4c01d405597ee 0x1f65e584b48077 0x2a8c52e80070561))) (q (q (w 0x131c21d8449119e 0xbb436b86950d32 0xefc158400788e6 0x169423588d4812f) (w 0x2a63ad8032814f 0x1f12020c04104b5 0x9c3d040bf858a 0xb7c55c41098f3e)) (q (w 0x4ae52a8a30824f 0x8da09dc415091d 0x28401941438fba 0x91416886c48297) (w 0x5f65dd87c082f3 0x219c01385751135 0x1a20c0c877082a 0x26fc0c04069883e)))) (q (q (q (w 0x204a0c0c4090026 0x95c365406980d2 0x17144698c7c831f 0x105440884430f6e) (w 0x204c03488210a22 0x4c12b8181102e 0x2082034c4090076 0x10540d1881107d2)) (q (w 0x60640b86491046 0x28c43ba80830f6d 0x204c0c08aeb1042 0x1dfa0c0c015083e) (w 0x84a050c0a1083e 0x4220cbc1990c12 0x20f443582c3000e 0x16ac5dc4007804e))) (q (q (w 0x18741e0829f05d6 0x53c54b806100be 0x1c5e18a7d03be 0x21cc11c847309b6) (w 0x1824013886b107a 0x65c26684ef0bf6 0x60420a80a1083e 0x20f458c40078066)) (q (w 0x2182084c86710d6 0x14442e28741125e 0x1f2a0e7c443032f 0x110c430891d0dd6) (w 0x4220f5c1c3039e 0x5457581eb082a 0x54575813b0302 0xcc0c080070142))))) (q (q (q (q (w 0xec009840900d2 0x23444fc40078832 0xdfa034c5111192 0x1c9455580a1859a) (w 0x25643e18a4b01ba 0x1e041ae87a30572 0x8e420a841f10ca 0x92c40a8015024e)) (q (w 0x426442851110ea 0x8e444880b310e9 0xfda059c109102a 0x2cc084c88f004e) (w 0x2214054840910ea 0x102443a40a9902a 0x2a444780270167 0x1064009803b07ee))) (q (q (w 0x26fc01940a9800e 0x221440a80a9052e 0x4c01d8419000e 0x4e12481c8800f) (w 0x70a01dc8c312a9 0xd82054c02710c2 0xa9c4aa41278646 0x60623585c88277)) (q (w 0x1f020f5c517144d 0x8c27341f3804e 0x116c00b801d0042 0x110c5e3401788ba) (w 0x7d62ff8d6c8047 0x13fc45684250f51 0x8400e81d283fb 0x862048812803b)))) (q (q (q (w 0x74e20a840910c5 0x83e22c84630039 0x84643a8a5510c5 0x2d7a109c2a10065) (w 0xd7a10ccd2711d6 0x86e2a8855706ce 0xb5c552893d19fd 0x1cec1d484128467)) (q (w 0x14bc2888a4511da 0xe8211bc5a30952 0x8dc223849d0116 0x168c2548d270a72) (w 0x2282045c52f0a22 0x57611a851502ba 0x8de013896d0385 0x22e04588eb066d))) (q (q (w 0x3ea120c55b1221 0x9a652e825d84aa 0x204213ccaf50065 0xd942a9427b8002) (w 0x206c3cb8c55088a 0xa0425b427f8eea 0x440942818a2a 0xa86000836c853f)) (q (w 0xa9e59483ad0d01 0x1064207827b103d 0x32e065803284f7 0xb9a159c3e50041) (w 0x2a8c40e40a18142 0x1dd405088130d32 0xcc1e7894d187a 0x91410184ba8143)))))) (q (q (q (q (q (w 0x10e417382ed0ac6 0x233c34e825b0122 0x190c32589690c46 0x78c09d42c58c8a) (w 0x474101846b08e2 0xb9c1768bd7136e 0x186434b86eb0ca6 0x5ea09dc44b0c46)) (q (w 0x78e55980d50b06 0x2a448e86eb0e2d 0xca17bc8130886 0x49c5eb42f98182) (w 0x18a401980c10f2e 0x233c37587451176 0x1b1c48e898b0d3e 0xedc22180a90da2))) (q (q (w 0x1c40c8821101a 0x12941b5811e8183 0x188c30c86eb0ca6 0x30c3cb844b0276) (w 0x20340608811129a 0x204a060c8211036 0xca060c0c1081a 0x171c16680c38b72)) (q (w 0x204c06e84750fb6 0x111c31141278f6e 0x28409dc645058a 0x1c40c881b101a) (w 0x28617b88111026 0x28407d80d5024d 0x208406087750566 0x3061d481ea8143)))) (q (q (q (w 0xca093c24b0065 0x76412d41eb849e 0xb9c17682030122 0x169421c8a1283b3) (w 0x20c4e481e28497 0x28c401983b70886 0xacc40987b70256 0x1552041c8210142)) (q (w 0x21aa050c5370bbe 0x26ca095c8ad0006 0xd6c17685bf03c2 0x1b443a38a3c83c3) (w 0x78c32a811e83c7 0x5a4019424f88a2 0x96e136803282d3 0xca136c2710065))) (q (q (w 0x9bc0194271917a 0xa5e14b803284df 0xca063c0c70065 0x9d4019427384e6) (w 0x2ee05d803284eb 0xca05cc0b90065 0x31401940bd817a 0x3360668032818b)) (q (w 0xca0b7c16f0065 0xa5401942938526 0x98e1318032852b 0xca132c2650065) (w 0x5c4019424d849a 0x5de0bb803282e3 0xca151c2570545 0xb0c019426b84d6))))) (q (q (q (q (w 0xb0616080328587 0xca162c97f0065 0x29f401942f7949a 0xbfe50e803285fb) (w 0xca15cc2b90065 0x17ec019430194a2 0xc3e56380328617 0xca188ca790065)) (q (w 0x2c04019431793e2 0xcae5828032864b 0xca199cafd0065 0x2b34019433b95be) (w 0xd463bc8032869b 0xca1aacb6f0065 0xdfc019435b97f2 0xd86575803286bb))) (q (q (w 0xca1b2c3b90065 0x27ac01943679876 0x3ae075803286db 0xca1bfcc490065) (w 0x27ec019439b8c42 0xe864f48032873f 0xca1d6c4610065 0x338c01943b98dca)) (q (w 0xde61bc80328797 0xca1e6c25719cd 0x33e401943db95ca 0xe661cc803287d3) (w 0xca03ac0750065 0x2564019416b82d6 0x104e50a803287ef 0xca070c0e10065)))) (q (q (q (w 0x95c11f43d187a2 0x95e2138032847f 0xca025c04b0065 0x256c01942bb8576) (w 0x5ee0bd80328847 0xca081c1030065 0x32401941d583aa 0xc5618a80328193)) (q (w 0xca00fc01f0065 0x1ac401943b38766 0xcd619a8032884f 0x2e22019c0cf0065) (w 0x29ca067c305135a 0x21a2214c02b0052 0x1c7a216c86f000e 0x16a218c4a90a5e))) (q (q (w 0x1cbc38c872711d2 0x1ca4323826080b7 0x1f2219c7330c56 0x13742fc44538d3e) (w 0x130222cc5850bfa 0x7cc3df445b8006 0x30622380c083e7 0xf5e5c28a4307ad)) (q (w 0x9c222cc53f08b1 0x2a8c04b445d852a 0x25e34a8699119e 0x11cc3568a5d07e2) (w 0x1a1a230c4490876 0xb4433c869309b6 0xb9c3d2822716ee 0x11cc23084c7073a))))))))) (q (q (q (q (q (q (q (q (w 0x215c04b89c2873b 0x11862ad8a90812f 0x118e4b488d10081 0xcc2047c08f116d) (w 0x9c0e1433183ca 0x119600f814a8387 0xf9a235c5430f59 0x220a1f3c969123a)) (q (w 0x2e5c4aa44b597fe 0x130602f81ac8977 0x132e27c81710995 0xeae3e083ab1105) (w 0x22a0bec17d10e9 0x49c4b044dd8886 0x212c4238883059a 0xe7a270c7c112ea))) (q (q (w 0x5c427080ed0066 0xcc59988128067 0x1e243e0403392ea 0x260c2fa44e18b36) (w 0x13a649a887e89cf 0x2c2a277c51f0aad 0x192c34e89c313a6 0x105c3c5805d0202)) (q (w 0x1eb421288b489e3 0x32c287881f0baa 0x130c305817104d6 0x15a42c486f112f6) (w 0x49c41389a50ace 0x4402b80590672 0x223418680150032 0xce40814019881e)))) (q (q (q (w 0xee41d08cc5078a 0x6618680150032 0x1b2406a89830281 0x19bc0d38183134a) (w 0x270c34a8699119e 0x53c0b8881f0472 0xed41ee84270622 0xffc43f80150af2)) (q (w 0xe8a02cc40f111a 0x249415887dd099e 0x1a6434e80d91546 0x207c11c89c3091a) (w 0x22a442b84f901b3 0x103c44683ff10fe 0x32c3d684170f16 0x35419d410392f6))) (q (q (w 0x9ac18b848d0de2 0x142c28783f48283 0x8e426a88b50282 0x50606587ad111a) (w 0x132c025837513dd 0x50440f41a7861a 0x40c1a383a5034e 0xc3400a805912f6)) (q (w 0x103c27884170f16 0x24d436b40198032 0x8e400c8059886a 0x40e59d840f111a) (w 0x132c025837d13dd 0x64081881f09f2 0x9ca00cc4f1061a 0xdf4639804b87c2))))) (q (q (q (q (w 0x40c2e7804a8207 0x5c4265806f0aee 0x8e402c404b861a 0x103c025888d103e) (w 0xa4c06c404b9676 0x22a442b80cb0f5a 0x21fc20b878b0032 0x28fc1f6401987fe)) (q (w 0x21fc1da8239126a 0x644bd881f07fe 0xffc43f843f0096 0x1ba02cc4170f16) (w 0x64662805902e2 0x661e1804b061a 0x233c4d0873d07d5 0x12e23885310636))) (q (q (w 0xaea02cc67f0ff9 0x1e243db406f852e 0x31c18888431046 0x4b409387d50b2e) (w 0x2afa06cc68d0eea 0x205c23a84a10716 0x3544cb83790f6e 0x249439488c901b2)) (q (w 0xcd4063814f0e62 0x20542cb868d0eea 0x80c68940d9881e 0xb9c663824b1742) (w 0x11d461981e10e7e 0xa84406881b0f6e 0x2344399862b0d3e 0x165c39889250e52)))) (q (q (q (w 0x36606c840f102a 0x10e40f28b9b0975 0x16fc072873f088e 0x1ccc34f85a31606) (w 0x1cc4492872711d2 0x1d9c41140e58b2e 0x3641ff88128207 0x506201881481b3)) (q (w 0x7d20d3c2b3103d 0x105440f41e58afa 0x20c48240d981b2 0x2de05b87b683eb) (w 0x2dc3aa869f11bd 0x9ce0268cd284d7 0x2044000840b1025 0x255c3ba42a181b2))) (q (q (w 0xa8c1b383548577 0x94c6298961097a 0x148c2c8882305f6 0x9743db43398792) (w 0x1ae212ec80d004a 0xed41ea43398672 0x19c24b802b060e 0xca41a487e302ea)) (q (w 0x36440887d5007e 0xb0a183c6350b0e 0x97419c41d983b2 0xaec18381d90a16) (w 0x20845948a5d06f6 0x2f543ae8437074e 0x28e455784a10946 0x440982a10eea)))))) (q (q (q (q (q (w 0x24744928a990f2e 0x1cc434f864d0c56 0x16442cb87330e52 0x364408880d1036) (w 0x97624d826b1046 0x125c24a852102e9 0x20c0f281a311e2 0x3643ea825d103e)) (q (w 0x50412ec26b1046 0x420c881e84d7 0x97440a826b1026 0x343212ec0d91022) (w 0x2fac40f426b85aa 0x3644088443000e 0x1c14f881e8543 0x269a194c0d91022))) (q (q (w 0x5d40ee83c7022a 0x142c62e85eb0a46 0x12ac35980070c16 0x8743ea82bd01a6) (w 0x13ac194835706e6 0x2a643cb825d1032 0x254c06c8811102a 0x1c40f82a11042)) (q (w 0x20641948403102a 0x2814411411584ba 0xff43db828308f6 0x162c2558469078e) (w 0x100c40a832706ae 0x182c069827e84bb 0x1ccc32688150faa 0x1cc44928729123a)))) (q (q (q (w 0x364408881f0b2e 0x1acc0ba8383065a 0x87427580070956 0x102c201835706e6) (w 0x7a069c11504ba 0x34c4108443031e 0x3644088403102a 0x28410087aa81a7)) (q (w 0x1c9c47489a10a5e 0x1552050c72f0e32 0x110c0a04175845a 0x63e55d80d91022) (w 0x19d42ac86a90e3d 0xe3a100cbb10bc6 0x34a410080a10262 0x2684399869f05ae))) (q (q (w 0x1cbc38c872711d2 0x1edc24084890a5e 0x203440d8595031e 0x20641f28115095e) (w 0x129a050c1a701a6 0x20443cb827f088a 0x11e43db40d381b2 0x4c413482b48263)) (q (w 0x206c25284370882 0x1cc449283e5101a 0x20442cb87330c9a 0x207c3ba80a101b2) (w 0x102c20188150812 0x154a0c7c025022a 0x63c1c3849d155e 0x247439889251036))))) (q (q (q (q (w 0x165c399864d0e52 0x207c3ba80d91022 0x102c20188150812 0xc1c19c418f822a) (w 0x175c5a585210576 0x2e4441085af03b2 0x206c2528b5d0882 0x18ac34f8823101a)) (q (w 0x2474398892501a6 0x165c399864d0e52 0x1dd405080d91022 0x11bc2058409103e) (w 0x205408a818f0f6e 0x19342a940a18806 0x165c394891d0e66 0x28424e83a901a7))) (q (q (w 0x100c40a81151036 0x364408840b0eea 0x2052050c409103e 0x28408a84030262) (w 0x364408829f0143 0x4540fa881e822b 0x28606c80a10346 0x2abc2a9840b0ee9)) (q (w 0x193425083871036 0x165c394891d0e66 0x28421a8953094a 0x1c5a08ac0d91022) (w 0x4c62cb8731124a 0x28421a81151026 0x20c01380208143 0x36440880a1103e)))) (q (q (q (w 0x8413d88148043 0x28420188128143 0x154a010c021102a 0x2abc394891d1036) (w 0x1ccc3268731124a 0x207c06c88110b36 0xc7c52d40a18eea 0x19ec33486a9171e)) (q (w 0x11405084371722 0x205c406881b0952 0x1ccc32683e50042 0x249455787271342) (w 0x204440f859b0e62 0x2861c1877501b2 0x28440c8c8b08b1 0x100c40a82b3103e))) (q (q (w 0x7fc00940a18816 0x10cc66080fb0122 0x1a7c16182bd108e 0x166c399862b0c9a) (w 0x153c1c9867a8027 0x19c15386310946 0x137c0218087086e 0x1ccc3268b8f0fc6)) (q (w 0x1c6439488c9123a 0x1cc44928aaf0e5e 0x21e2eb850f0b36 0x28410780131696) (w 0x20343ea881b0b5e 0x8406c8811102e 0x100c40a82b3103e 0x28620587750bb6))))))) (q (q (q (q (q (q (w 0x4562cd8b630e51 0x125c5a5820f010d 0x20842d780130142 0x2054159881f022a) (w 0x1f5440d85db0806 0x20440108817101a 0x4e205877501b2 0x114c38640878206)) (q (w 0x14bc55780730942 0xa044aa40a18952 0x28642368477008e 0x23a405b8719028a) (w 0x1ba4377869f1342 0x12a4406881b0dea 0x11e2978021102e 0x11dc24e817512a9))) (q (q (w 0x9ac68984a2816f 0x1d441408a19016e 0x2844d087090e2a 0x11c59e8aaf00e6) (w 0x2044406881b1192 0x8440b84a901b2 0x1c1403940a18a5e 0x12a429780a10dd6)) (q (w 0x21c40f80071032 0x8440b880d1036 0x2044009882307ca 0x11a009c14101b2) (w 0x204a023c6eb1192 0x207a039c01304f6 0x205404184430262 0x204c0d181c300e6)))) (q (q (q (w 0x4e06c88110026 0x17143a0892f12d9 0x70c039c4510a22 0x3644088021102e) (w 0x204a043c0130f2e 0x792050c087080a 0x17fc029895f08ce 0x11ec4118581000e)) (q (w 0x4c06c87d508d2 0x205404180871026 0x208a029c7b70142 0x128416d804706c2) (w 0x1c40c80210faa 0x36440884450106 0x205402980130f2e 0x102c13f40218142))) (q (q (w 0xe9c326891d124a 0x2fec39987290e62 0x36440884450b36 0x21c40980130f2e) (w 0x204c0a08021103e 0x115c00b4013810e 0x85c1e685d4802f 0x4fc5a840218b5e)) (q (w 0x174c5a285d4808f 0x2ddc30e83f080a7 0x5a428488428107 0x49c12b82f704f2) (w 0x2861118288810f 0x13f450c82d5197d 0x23a42978cff1a4e 0x1ca44688a330e4e))))) (q (q (q (q (w 0x23a40d840b78b46 0x4a06cc52f1342 0x169400d410380ea 0x158413e87ae8037) (w 0x21cc0138882822b 0x18603086d4804f 0x25cc29d8ae70611 0x8c40d086a70882)) (q (w 0x91c05283bb05a2 0xb9c17683f1167a 0x1b5402f80610106 0x24944c586831342) (w 0x192c07d89690d2e 0x52a02fc2610d16 0x1dfc0098877137e 0x2632030c59112ea))) (q (q (w 0x1c72030c06109ea 0x8e463a80fd08a6 0xf040a8805e8107 0xe9c24e86ad15c2) (w 0x8e422084370106 0x9045f7405f8a5e 0x247455185528107 0x20c03e86970d32)) (q (w 0x21e403084b480fb 0x1860098239000e 0xea41d3807d03a5 0x8e4420887b1852) (w 0x16444ba877f0026 0x1f600388790a5e 0x1dfc009805f03a5 0x1c43c859112ea)))) (q (q (q (w 0x1f603e887b1082 0x1a5a041c3f30025 0x23c421a89c307ce 0x10d46878bee814b) (w 0x330c2348277095a 0x279c0d285270a46 0x143c2a8852d09ce 0x17fc0e98083014a)) (q (w 0xa5c03e88830b5e 0x8e400387e900c2 0x18601b85830026 0x20e2ff807d960e) (w 0x2961ae85cd0185 0x62433386ab0861 0x35409a820b0722 0x13432d8707051a))) (q (q (w 0x1fbc3aa874f0306 0x1f046568c270242 0x160c03a812710ee 0x84c0038879033a) (w 0x18404188830c2a 0x13603e860510ea 0x13c04e80850131 0x87c09b80f50eca)) (q (w 0x4e405782cd0376 0xcec2bd8289195a 0x98c2568583031a 0x1c43c87e902e2) (w 0x16444ba82131106 0x173203ac16f10ea 0x63419d80a1009e 0xc0413282130b06)))))) (q (q (q (q (q (w 0xb0418b82c300ea 0x1f4302804d0b96 0x1842c889750fd2 0x10640be404d8106) (w 0x1360418883009a 0x882030c2950065 0x1ca446887330d3e 0x4a03ac731124a)) (q (w 0x5c4009407d8382 0x2e40f5826c8107 0x26607783ca810b 0x9ba057c24d056d) (w 0x12e443240c38ae6 0x4862d0886e81eb 0x522035c06b0025 0x6f40094131824e))) (q (q (w 0x3bc14a8332826f 0x5060c581ac827f 0xb9c04882030011 0x1ccc021869f0c56) (w 0x165c3f18b8f0e7e 0x52600388788013 0xbc18b818d0141 0xa4c093835104f2)) (q (w 0xb3406c40a182de 0x2ccc00941518306 0xa4c14b87cd02e3 0x284284839882eb) (w 0x163c1f284650026 0xecc0a8827082fb 0x21c05087d10a12 0x1f1c0b8858f0f6a)))) (q (q (q (w 0x1ed42cd872702fa 0x28620487cc810f 0x100c3e18175010e 0x10543e640878f9e) (w 0x21c3e081f308b6 0x125c00e40878f9e 0x70c16c4151892a 0x4ae0e1812a82e3)) (q (w 0x4c2058c4910161 0x15b42a24131852a 0x5f63fb81c282eb 0x70a0c4cbd50385) (w 0x1c09e418b83a2 0x68617883d8831f 0x112053c439014d 0x126442140458952))) (q (q (w 0xab406141a3824e 0x4a061c5730622 0x13dc009416982d2 0x69e27d8012834b) (w 0x4a0d6c4ed0025 0x13cc00941b189f2 0x70614d8012837b 0x4a0e8c23d0025)) (q (w 0x1e4009407780ee 0x1c6038801280f3 0x4a036c06d0025 0xa64009416f82de) (w 0x7d6149801283b3 0x4a0c6c18d0025 0x64c0094195832a 0x5b60b680128327))))) (q (q (q (q (w 0x4a0b9c1730025 0x6e400941918322 0x6de0db80128373 0x66a009c1bf0025) (w 0x6740bf419b833a 0x6760ce82a282ff 0x8220dfc19309c5 0x16340df41ff8b12)) (q (w 0x165c39580e4837f 0x2344191807481cb 0x249425283870e52 0x6843f042018e62) (w 0x76403c81368417 0x1ccc014856e841f 0x262cb80090fc6 0x1872109c191001d))) (q (q (w 0x43c3d6421788aa 0x63410a8286821f 0x1d4c3858094843b 0x278c2a5850c812b) (w 0x342110c2d70bce 0x2cb455584a3040a 0xb4c60940d1826a 0x2cb4251809101a2)) (q (w 0x88445b837706c6 0x23a434e86f51982 0x192c32689690cae 0x22a407d86450c86) (w 0x2a3a068c46910ae 0x7d40d1413594ea 0x57c18281350296 0xdec0ef82351132)))) (q (q (q (w 0x2ca43b589550c3e 0x128c5968a39074e 0x3541b188571152 0xb4c16780d701b6) (w 0x4d611a82ec81af 0xa453a81f504e1 0x9245bb81010056 0x1bac34f864d026a)) (q (w 0x22a416680d70dea 0xae44680d510ae 0x89445b8af10f99 0x14414481b70b12) (w 0xc3be40d78322 0x15dc31b41358f1a 0x354143828d059a 0x233c2c6819301c6))) (q (q (w 0x2dc2cc40e391d2 0x3b4074800e816f 0x2d608980b481db 0x86a089c16f0669) (w 0x8342d385a502a6 0x8e4288870300d2 0x1a6c38c869711a2 0x5bc13a40699386)) (q (w 0x6340ee4153818a 0x210c4c18251050e 0x816313823682bf 0xe7a018c0310e4d) (w 0xc42cb420d8106 0xc61f2856b111e 0x8861f7838d07d9 0x107c4468001122d)))))))) (q (q (q (q (q (q (w 0x3c4c1835c8447 0x6e2116c16f02d2 0x19c211ec2890376 0x1f6c246844d05a6) (w 0x18a4242847f048a 0x90606e8ce50c4a 0x7c60f881f700f9 0x5ea0fbc16905ed)) (q (w 0x84a074c0e90172 0x3a40bd83e9018a 0xb9a109c12d0b12 0x3cc1d9424d8492) (w 0x7da079c1f50322 0x21d20fbc1f50582 0x40c02942518446 0x542d7832b03ee))) (q (q (w 0x75c1a7405383ea 0x5aa12bc2ed03af 0x414109425d82d2 0x1282082c1d9041a) (w 0x20f42b082018402 0x1cfa131c731124a 0x145c1af42658662 0x14e300805284d3)) (q (w 0x832019c12d0065 0x9be07981f50192 0x95a13bc3a71819 0x2abc13b82e7059e) (w 0x247463687330d3e 0x1cc44928b2d0e52 0x16da13dc59b04af 0x10a402180e7048e)))) (q (q (q (w 0x9ec3b780fb0fc6 0x1ccc315864d038a 0x166c394891d18da 0x91e11d890e81cf) (w 0x39e20583e501cd 0x10c124885d0c5d 0x2e3c0488b410852 0x193434f87c30fc6)) (q (w 0x247463687330c56 0x39c3c0859b0e52 0x10e20583e5038a 0x9543178bad0cf1) (w 0x10a4073cb4101b6 0x2460488cc118da 0x1ca434f864d123a 0x165c3f18b8f0e66))) (q (q (w 0x9262cb87330c56 0x34e213dc27b0edd 0x194422681e90966 0x18a4231843304c2) (w 0x7a6399862b0e52 0x19a021c4030085 0x9845c7802901b6 0x1654399862b0fc6)) (q (w 0x1efc014cd210c66 0x211c39f89d3046a 0x21ac2ca87330d3e 0x10e021840b0efa) (w 0x165c43d82570f81 0x443a80678002 0x15ac0f4888e84af 0x95e021825684fb))))) (q (q (q (q (w 0x106c3bf82490f81 0x165a124c00110f6 0x92412b41e983d2 0x6d40af42498086) (w 0x89403e816d02e6 0x1e400a81d90e7e 0x334a0b6c8670362 0xb3c57381810092)) (q (w 0x5142a582e5046a 0x30cc63e873f108e 0x268446787330d3e 0x1c9c0258731124a) (w 0x21ac08c87bf0b2a 0xb3c02c4049907a 0x20f443587bf01ea 0x1cfc0a2823510ca))) (q (q (w 0x1a7c024879f05ce 0x249439389a10e66 0x5b443285950e62 0x51c2f8404990d2) (w 0x1cfc1258ba1108e 0x3d46198cc703c2 0x1a7c41e886b0f7e 0x1ca446887330c56)) (q (w 0x249439389a1119e 0x12443285950e62 0x924021886310d2 0x165427287be8093) (w 0x1df408cc86300b3 0x10c124804902db 0x10c124816d0836 0x11418f8c9c8087)))) (q (q (q (w 0x63418b40498952 0xbec284828904f2 0x49c0fa81f71086 0x54021816d8b0e) (w 0x9bc08a80d282e7 0x199c35280491136 0x2cb413b86ad14ba 0xec442d8aaf010e)) (q (w 0x26844928173111e 0x1ccc39387310c9a 0x40e280430b26 0x34e22182008093) (w 0x2494394891d16da 0x199c2a641818e62 0x187c30e8b8f069e 0x1145bc8d1d060a))) (q (q (w 0x221428886f90952 0x193400081c504de 0x268439488d10e66 0x164c39787190e4e) (w 0x5343d14201908a 0x1e043e18b410402 0x10c024840b0302 0x1262c987330c9a)) (q (w 0x221c0b681811149 0x5402185930092 0x18e40ef81a28093 0x24745c7850501aa) (w 0x193434f81450e52 0x164c39389a10e66 0x3a421784828303 0x16242d781f718a6)))))) (q (q (q (q (w 0x1d2100c1f5024e 0x14b4100848f0886 0x9dc52e86a50e3e 0x21dc3e084a9165a) (w 0x21e43f48033095a 0x1c9c4d0884110f6 0xce3988925155e 0x49c0fb89571085)) (q (w 0x34c247407583ea 0x10c019877f00ea 0x443a88410fd2 0x1242c98731124a) (w 0x155a024c4030067 0xee68e83890076 0x6c52e85170b89 0x63415c40759a3e))) (q (q (w 0x6c40418103047a 0x19f2069c1f5024e 0x60430e85310502 0x114254872f0e32) (w 0x1c9c4d081450c9a 0x14442d387330d3e 0x2324523830511a2 0x1f020c0c5950e52)) (q (w 0x34c43b81811682 0x210443d858903ea 0x42ca87330c9a 0x14c247814d0a86) (w 0x106c000877f0a82 0x4019804910f2 0x29841e940338086 0x126221891d11a2)))) (q (q (q (w 0x16241e5825d0345 0x2e040d0405383ea 0x2dec4d08925005a 0x10e422387270e62) (w 0x165428884a916f2 0x9bc43888671a8a 0x21ac3f2804302da 0x34e019886510d2)) (q (w 0x5cc43882630b35 0x100c019886501a6 0x313401281a081a7 0x3540da8b79198e) (w 0xb14029887101ea 0x1c9c398804b124a 0x41443385930952 0x1f94021812d05f2))) (q (q (w 0x2194434886310d6 0x1df2029c0d30066 0x218c029805980b2 0x162029c03301a6) (w 0x34c43180530836 0x10c08240538066 0x940da8212820b 0x1fe435686610416)) (q (w 0x23240258925099e 0x12a439487270e62 0x219408288670b26 0x218c41e886b0086) (w 0x14c3cf886901a6 0x438066 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,139102516093015),(3,2040039),(4,544993833457721369),(7,9798992004),(9,8560118009300832550952),(10,163),(11,139103322218702),(12,1117018615964434484),(13,208915598630997),(14,14631420108),(15,15504023604),(16,5192928284428498097129128608366645),(17,572025878663045151),(19,1144053407936053374),(20,2454434024372717833898494651473936),(21,1563334791415318606581406312203623432275810514184265998359),(24,1008876143640313943),(25,9408875422062519951400),(26,96718751519596099962241090),(27,136903559741526),(28,9335160511064878801074),(29,4237642539859651407796473772545810763698520108),(32,1711537191580958773),(33,77077507511629391313444904),(34,13209129821303329726471),(35,4686022490508392906822),(36,229256563794005),(37,1860043277463117903),(38,139104932773974),(40,104465953792135),(42,7821991504885175713840),(44,954846692007141460),(45,1697926886896295984),(47,21103644623548494534804106843036917785),(48,1031441972680376372),(51,117655865139285),(52,563006585048678441),(53,84121834545192),(54,9195020328),(55,1148557009911824436),(56,84121834528808),(57,563005484597682205),(58,119697676230352540797616194),(59,9731907624),(60,10268778536),(62,8560118009300698333224),(63,631419546256333135840313393314),(64,118209849376915),(65,125905154768936),(66,828752501658509364),(67,68173210828825),(68,1148557009912299708),(69,2576175536713918192893777844813890),(71,1144050652847783989),(72,3791562296360821910171568758065473161472958473),(73,6788973842805157511255),(74,1927610466415919174),(75,119995037722296143696961561),(76,1108003717578432564),(77,554660008236449403129098764424),(79,193520556802125),(80,14429388830),(81,207266465685566),(82,9187442423491420397620),(83,563009333559517271),(84,186923486994517),(86,954832948380229716),(87,9224227824150619832372),(88,1148541615004549206),(89,136904230830166),(90,7748474770410060284051),(91,38388007003776739625852994),(92,84122639949876),(93,86321663205428),(94,117107988783156),(95,1026890542418264151),(96,8389402701),(97,9261094283002015547444),(98,84122639835188),(99,117108257234996),(100,86321663098932),(101,117108525670452),(102,117107988668468),(103,12545173134338767101957),(104,41210591379024494628875701594710286358),(105,9408875423717894594600),(107,41209921982772823584531469111625703464),(108,1860056472005099558),(112,77078171616901607065583668),(113,124830114099704672834740264),(114,4686036011203215237186),(115,3568500365629460880523114446406509528524857348),(116,1107986673671757876),(117,968358592548855860),(118,10268893316),(121,118206560108584),(122,1008922871139590228),(124,15237839337041427152983),(126,495449291633590320),(127,572024230267830320),(129,125906698272808),(132,1121519460839850071),(135,85842883480326750083964959),(136,572017631654445087),(137,959350842195345448),(138,1135023664799686749),(140,963886876610691097),(141,1062977070777532553),(144,116556286296088),(145,84122774044758),(146,126034206426482089140838406),(147,1466420),(148,136899666870296),(149,68177841971287),(152,127003861770292),(153,954846144130785364),(154,5608368711287790272536),(155,8560118003803140194344),(157,695760084921420339375214444597),(158,139654620708927),(159,9408807846080628858932),(160,732949363769258257375692136484),(161,7140101464690230811781161137020953),(162,1612464595372122159),(163,13209409044479287631951),(164,136903559790678),(165,8412152194057900466201),(166,68727597604893),(168,140202699579596),(169,6936804518167793008680),(170,93091199274969922682601478),(172,13134536697925339521029),(174,495452590638014509),(175,9408668234492180348968),(177,10773132750418941878276),(178,4464562473632761446425),(179,10773348927599370608644),(180,95118829191208),(181,55617007907890002828402740),(183,90718635196456),(184,68177841807427),(186,999917328065257639),(187,125905692565556),(188,4685927890723740713001),(189,1107986673470439476),(190,69825498636373),(191,1026915284114505769),(196,1585320401457307733),(197,53332622893141),(198,11745419304),(199,139653479858239),(200,11208286248),(201,15503515688),(202,127004801294376),(203,4612140935322240999509),(204,1139528367697231896),(205,1035923583015108649),(206,1116994422614433833),(207,4686036001307275018281),(208,32039855012066195602448388),(209,1148519071593185332),(210,136904835899432),(211,16712015912),(213,10920936384940078211079),(214,128108608659496),(215,29059375129),(216,15638241320),(217,15238595941778422685775),(218,954847243776589908),(219,6789194543930004275240),(220,8560118009300832780328),(221,105016045478050),(222,15638257704),(223,1044962122311188520),(224,16711622696),(225,8322211925),(226,876630),(227,9445872513899338244253),(228,38085074311363110877102110),(230,1711436586065436741),(231,563005485268787285),(232,97318524297256),(233,16710811732),(234,959348643239198744),(235,32039854985043497655418929),(236,12416393256),(237,197370861035621),(238,102266259734690),(240,114859760166774358537576493),(241,237502900961365),(242,9408979025201693687970),(244,563016479579480104),(245,12013690932),(248,8744801627218558124072),(249,139102583947294),(250,12415565864),(251,139099831173160),(254,1134992875185774633),(255,135800760025172),(258,391859900986556445),(259,68726255484969),(260,139649050722388),(262,1031425479670136872),(263,1044926384022167592),(264,8265105231898758266933),(267,122416283436329225825599492),(268,572025879065829470),(269,7464194160325571712986632149139500),(270,828759649960509480),(272,1540278906820091926),(273,123155570753623),(275,175930383654953),(276,14610298719827592052777),(277,1040432680939077695),(278,77078208222164326000525352),(279,139652271947896),(281,69827377815583),(283,186922815889437),(286,4990047223805073521080934774095912),(287,860291444220592181),(288,309517049565681167479139983385),(289,131407076188334),(291,202317522280465),(294,792313664112031556765942472708),(295,68725181227020),(296,123159664861280),(298,14647012049144898576388),(300,169328750534692),(301,846777896962129972),(306,1603347994576175149),(307,206725099487356),(308,309518561534693502997133475884),(309,210015244501039),(310,828760198978109492),(312,1107989974287040564),(313,32039153918680209994088487),(314,846777896022474804),(315,193520556695583),(316,846777896961876020),(317,5608355192243242049560),(318,933474497362826598392585953320),(323,104465954029718),(327,102762384398909271271587844),(330,12416393268),(331,16711622708),(334,9150233644883486949438),(338,13909889992597787615285),(340,77077581330132535361192086),(341,1139547059529613432),(344,119996218165282677155110930),(348,851275997957562420),(350,1139514621251829917),(351,138555176222816),(353,139100905775156),(355,69826169782320),(356,1720444885033271343),(357,9408969982263881269300),(369,8412287321291396669465),(375,114860497212376374477234253),(377,1540300898059345987),(379,103366442385460),(380,86321931657268),(381,17114325164),(382,136901815468084),(383,1139511871331672116),(384,136900204724276),(388,1459221259950268420),(389,140754200363060),(391,846777894210412596),(392,828760199582089268),(393,138551150108828),(394,8449568153646620778548),(395,1139514621251829812),(400,1468229558850871302),(402,9372053976117922660404),(406,9408884439714182652111),(407,1139536064412590180),(410,117108995465268),(411,1711437685778587740),(413,1107986675148177460),(414,495455339148984400),(416,391835709650182152),(418,1144032512986611838),(420,1148538315932745878),(422,1022420481855488052),(425,69827377725471),(427,127008962699430),(429,64382089098034530724585524),(430,136901949448244),(431,33551491928950896100589612),(434,1026922426577354792),(438,1031425481348718644),(439,202317522370607),(440,5679337159514505195038022410952729),(443,9408956492909435781240),(444,125904350126132),(445,1139536613564719249),(447,8449437545957482864692),(448,1139537163924217958),(450,2924585),(452,202317387915312),(458,37782953658532082238308398),(459,60479649857553),(461,7748326147773932134452),(462,2576128492271973256361501207535641),(469,9371909828491099160624),(470,1153060607123234868),(471,47831507525657),(472,16912449560),(473,968375086095712308),(479,1540282755445891091),(481,136353737015392),(488,77380587498725151291490356),(491,37782916823603376103792708),(493,76473819184907197804101684),(495,6491064351629503754819440832929817),(497,693278460969286710314831962137),(500,1148509174713466932),(507,846777895552704564),(508,13578406989543475290157),(509,436900846270357512),(520,4612172460519766851669),(521,1139511871331786804),(526,96725430024662885794750489),(528,136345281011742),(529,959370087072161844),(531,950360687451996212),(532,12545173125540526235653),(533,186923352809557),(534,116556286443604),(537,207263646523397),(543,1116958684124225559),(551,1711436585126076507),(558,1107989972206665780),(559,1540281106178498585),(560,563003286044172317),(561,229256563884085),(565,1117010369560412188),(577,9408965508355497230498),(581,15100747896),(582,3221430294),(583,138552828133500),(585,572025879401316414),(598,15436906723),(600,563017030408970281),(607,210564999929897),(608,4464328261162229768199),(611,1445725305884565583),(612,1860056472005165118),(619,118207634522244),(620,2751668246),(621,51682885181459),(622,2576175536713918192893777442152514),(624,117656267989078),(628,1117010363385913439),(631,61147003072512194600555452718645641260),(641,1148557008301646014),(643,32946955232168386186657838),(644,14429642884),(645,9335169523762027266236),(652,5756068766866458976280),(653,14021128846212858519629),(654,963886878691368984),(665,1144030862041358423),(666,1144031967324389497),(670,14647975838707683155993),(676,1035945576267456614),(687,169332105977901),(688,954848891298914397),(690,1076464776895651990),(718,136903425523796),(720,136903425425432),(723,208915598770235),(726,32040297760945562395926534),(739,423386197285609494),(742,963853893275656326),(750,1540300897656692758),(754,7748194942240954539450896461873196),(756,5030347102987121300250046021148697),(763,1139533859148005463),(771,436896998315253785),(777,1769950938648330244),(778,117656267702335),(781,1751958533056086060),(782,1823994134176776196),(789,3547445),(791,19948751844240868136501252),(793,3252489),(797,262474421489161483201370275844),(798,123153826127968),(800,1441287133038264470),(805,3514649),(806,3547417),(807,1932095923027591238),(810,3547421),(815,3252517),(817,9371648620262064889941),(818,3252519),(822,1126035161941188755),(823,3449129),(825,3547433),(826,1769972931565568044),(828,1783483730447679532),(830,1819512527466643500),(831,1842030525603495980),(834,3506217),(835,1787965337157812228),(840,136353669963860),(841,1261055727171215367),(847,3547457),(848,3252549),(849,16710893598),(855,262470492332633250670230126598),(857,1139538264443338957),(858,33249260523574189116170278),(864,262472305868950137102397882384),(873,1860056472005361702),(875,53332622934064),(876,572013784034836511),(877,3514711),(878,1612345298226176079),(879,13909417048110218911785),(881,572023679639846999),(888,1112516666678870180),(892,1878069770868924493),(893,3449189),(899,3449191),(903,8412165710906445701145),(904,1585336894333083677),(908,3481969),(909,1107986675348791319),(927,991280),(932,4685968442363652587568),(944,1116976830361927800),(952,548888),(970,1012738318503066872746860396548),(981,1612356293946564646),(1001,193520556802065),(1009,8120377352),(1013,572023678968258585),(1015,4685936921015491215398),(1019,572025878663061589),(1023,1720444883556851799),(1025,14093884498193163231319),(1027,14093884498193632993367),(1059,991294),(1061,8523816991),(1104,4058770141607484588068),(1109,6789203551128319410278),(1111,25502392427),(1117,12618036870511105556559),(1124,3416421),(1127,3383639),(1128,3416445),(1131,4612235513113774637133),(1137,8412399899737007513685),(1140,3383679),(1144,1148557009912430812),(1147,8053751832),(1149,136349710483552),(1150,10268639328),(1166,3416405),(1170,3514721),(1173,4161183794),(1175,3449173),(1176,140754200363192),(1181,169331569106989),(1188,963840147366527024),(1189,7748667831708851914846762539794462),(1194,262470492037476332793191841836),(1195,10134429721),(1200,1148522370933604502),(1204,3416373),(1210,10268639318),(1212,3726683702387559399460),(1217,140200551743650),(1221,3514709),(1223,9297843613625530097688),(1225,3449209),(1230,991299),(1232,3383655),(1233,1720444883154198590),(1240,563016480385048643),(1242,572025879065509936),(1247,6778429481),(1249,2621481),(1250,2621617),(1252,136901613223960),(1256,1531292598487629853),(1262,3449175),(1263,3137879),(1265,175930383663135),(1288,117657945956485),(1292,210015244632123),(1295,3579091739247999860806),(1299,563009333559525456),(1302,68727664902206),(1306,139654687866964),(1308,193520556818449),(1315,1603350193733673028),(1321,1117010915222388856),(1322,68725986992181),(1326,14610298737421724516418),(1327,77380661294714143345311906),(1331,136353871233108),(1332,9408947493954839863391),(1336,954810955395702807),(1341,3394583760612538630152),(1352,563017030140936221),(1357,2941269),(1360,3375145),(1361,3449113),(1362,21475876895),(1365,34088081891350),(1366,1116962534630105183),(1367,193520556744781),(1369,3579082729299630088214),(1373,69827377963100),(1377,572025880273731646),(1380,1035944471051493460),(1385,139650796069038),(1386,1711436586065502237),(1392,572017632124321840),(1395,1612349146651205670),(1403,1657394489109307440),(1405,1107986675349635135),(1412,954848893111279751),(1413,1116968032187777040),(1415,563005484933038128),(1416,572025877991653407),(1417,1720444885033213983),(1418,69827108929567),(1425,954832948111769641),(1428,15053020599039849799746),(1430,1585320401255964703),(1432,3088425),(1433,991273),(1434,136353669611561),(1438,1585336894333083733),(1440,153933708468243),(1441,196821105041475),(1447,136347965653055),(1453,195729983045699),(1454,1585335794821406800),(1455,208915733127269),(1457,1878069770869022805),(1459,208915598639163),(1460,9408965508355497582782),(1461,208915598639149),(1467,153934379556869),(1479,8120377366),(1485,21475876923),(1488,21475319839),(1491,10920927381589449711621),(1501,69825498357791),(1502,69827176415294),(1504,1139540462862303419),(1506,572025878663118940),(1509,122408425186410819356295234),(1510,119688342092277903713206338),(1511,4685909895568832315421),(1513,1657393389127729200),(1514,1585335794821480533),(1520,13134568224772871299149),(1526,572013784034779167),(1527,436900847076155474),(1546,9224480048822248685746),(1550,101166210342935),(1559,9335178527112722612397),(1573,1603340847884836900),(1582,1148545463832297679),(1587,1062977070777933988),(1588,130307430326444),(1594,202317522141225),(1596,4685968444013859700798),(1598,1585320401323089951),(1605,1564793),(1611,1040435979876712614),(1613,4686036004055785652309),(1627,4686022490508124471376),(1632,20670013493),(1635,193520556818509),(1646,1387164214124494889),(1657,12618144951404268347417),(1663,1720444885033345086),(1666,169328347815977),(1677,66526292205593),(1683,1720444885033345118),(1686,8120541225),(1708,9445872513899338105005),(1718,77380661434359819607441570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e14281bb036d 0x218c02c841b0085 0x1e02019c03301a6 0x39c5c7404384a2) (w 0x9ec3c040598fc6 0x1614154829081a7 0x7142bb80d312ae 0xf940de8193037e)) (q (w 0x34e019840b064e 0x34c2cb806704f9 0x7b417d807e80cf 0x1e40ec820f0026) (w 0x540198193037a 0x1acc0588d6c80ff 0x123a00bc601002e 0x12ac62e801703d2))) (q (q (w 0x6f420180010b0a 0x1f0200bc0150066 0x1a7c43d884100b2 0x42cd87330c9a) (w 0x2474660893b019e 0x166c39987290c56 0x1fc3bf801710ee 0x5e03380010806)) (q (w 0x1660c98c8b192d 0x19e019812703ea 0x64c20e4017802e 0x18ac326869f0b0a) (w 0x102c3be859b0e66 0x1df408c80170066 0x5e033801700fe 0x72c16f85650905)))) (q (q (q (w 0x2da4121817480cf 0x5a03fc28712c2 0x19c03f40179666 0x8e468283de80ff) (w 0x12ac27586b28163 0x9dc5968370819f 0x10f410d40d3955e 0x27e223809e81cf)) (q (w 0xea459485ad0f29 0xc241ea4105874e 0x4b6077845c8233 0xa20b6c3ff002d) (w 0x1740db40298476 0x198c439405d844a 0x5d6122892a82e7 0x3ea0c0c0ef0edd))) (q (q (w 0x1934315891d0122 0xfec37a86eb0d3e 0x10a408041bf8946 0x9544b4891d1546) (w 0xb9c55586970d32 0x5d60ba8a5d03ae 0x5d423c83a7037d 0x215c1f281c50142)) (q (w 0x56c12f41cb8812 0x9544b48155024a 0xbb4246869701b6 0xe9c52e81d712aa) (w 0x4bc0eb848c81b7 0xb4c06d81bf08f2 0x10dc0e580a1059e 0x215c1f281c50882))))) (q (q (q (q (w 0x1024205878b0812 0x8fa050c40914ce 0x17fc0a880210a4e 0x1c47881e50112) (w 0x1312010c0150b02 0x10245334089835a 0xa0c01c41258886 0xd5c196801d0692)) (q (w 0x162c25584eb019e 0x26fc44c401d864e 0x22d404788a3003a 0x123200ec0a1024a) (w 0xe623c8175025e 0x1f32047c1af0e39 0x22a400e80398072 0x21bc220843710ae))) (q (q (w 0x76050823907fe 0xaf424680d500cd 0x1542033c0150b5e 0x143c296807f011e) (w 0x30bc28584831306 0x542d7849b00ce 0xdec015829c80cf 0x2264033837701a2)) (q (w 0x67424d83e5137e 0x161c11c84cd01ee 0x11143d684350f9a 0x17c45b8125116a) (w 0x2841ff801d10de 0x8e401c88a910ae 0x10dc05088571152 0x761ff886f0882)))) (q (q (q (w 0x25a438c8d0509dd 0xae11c86970d36 0x7600e840b0f15 0xac38c853118e9) (w 0x71c0a8402b8d36 0x542d781e50bfe 0x229c5dd87c68073 0xe44df889280cf)) (q (w 0x11143d38067000e 0x28421a8401085a 0x740038125114a 0x55c1c28c4a80cf) (w 0x23c401c850f10ce 0x1004438407f90e6 0x1fe200807e811f 0x1004564823900a9))) (q (q (w 0x1c21a808f00fe 0x1fe200817280ab 0x9ac50c8d0512a9 0x23a44b483a7093a) (w 0x26fc34a86970056 0x8e4224843b05da 0x21ac41e8ac90f3e 0x23c010807f0802)) (q (w 0x494050843500aa 0x156033801d000e 0x5d416982cf01b5 0xac4e1407f874e) (w 0x22b442d802b80fe 0x10dc20f878d0f9e 0x1f42047c9bf0882 0x71401587c50072)))))) (q (q (q (q (q (w 0xe43c1402b87ca 0xe442440cf8f1e 0xac067403990be 0x26fc047840d0072) (w 0xae2208437086a 0x18ac474894b19b9 0x1d2463a871d0e2a 0xe611c8bcb1652)) (q (w 0xe417a82f112f1 0x19f433f86750d1e 0x5e40ae86b5030a 0x1b6429781570952) (w 0x1b643b740398472 0xf940e2805f0472 0xa3a047c41f0056 0x2c0068b431536))) (q (q (w 0xe404782f5000a 0x110421b83e5038a 0x17c09440058056 0x1e6c3d480210f62) (w 0xf3c2228005022a 0x494050843500aa 0x2232002c067003a 0x1620480050806)) (q (w 0x1df2005c92501a5 0x9cc04a400d931e 0x16ac28a82030da6 0x3f463c86e9124a) (w 0x14bc2518cb7067a 0x8628c877c803b 0x2abc2528b2d00fd 0x3ec04881008057)))) (q (q (q (w 0x1a7c326862b123a 0x1f3401586f50dd6 0x22a400283ff10de 0xe6446878b10ae) (w 0x1a7c326862b0161 0x21bc3e6802b0dea 0x215c454800507fe 0x1601c888d0f16)) (q (w 0xae2015c01503b9 0x5418b4039802a 0x17e00a835a80ab 0xf6a033c01514bd) (w 0x540b5407f802a 0x24600a83d0811f 0x6ea037c01500dd 0x5406140a1802a))) (q (q (w 0x30e00a813e8163 0x14a067c0150459 0x5411e4053802a 0x5600a815e81a3) (w 0x102420584030009 0x21a452a88a4800b 0x156c36d88ba81a7 0x11cc18d8047012a)) (q (w 0x33cc4ef8d2681b7 0x193a07ec3b7090e 0x11e02380950ab6 0x222016c02d0341) (w 0x171c43f40898956 0x1e2c274843f000a 0x3ea04ac00510fe 0x1427441018276))))) (q (q (q (q (w 0x25604a83c2824b 0x25443785e90385 0x1443f88a910ae 0x118450f40958f16) (w 0x105c04a41298896 0x4bc0c5886e825f 0x23ec002887f024a 0x25d43bf4095812a)) (q (w 0x4be20c8094824b 0x252026c04d1101 0x3d42e3413b882a 0x25402681c30276) (w 0x70c09d8a71000a 0x3d60028095009a 0x21c407a841f0331 0x25402681c30276))) (q (q (w 0x3d604a8419000a 0x1f0209fccc10391 0x34c44341518466 0x21ac538810081a7) (w 0x3d409d8a55107a 0x84400385bb01a6 0x25407a813b000a 0x219412087c281a7)) (q (w 0x84406988451112 0x34e07a813b000a 0x3d609d85a10129 0x25420f80d30edd) (w 0x25423a818a812b 0x14021812501ea 0x3ea002c12f01a6 0x1a5c32282e70e36)))) (q (q (q (w 0x34e1c088a4812b 0x3d6268827309a5 0x1207dc18d0511 0x2243c140098012) (w 0x9842878511029e 0x409a408988c6 0x140440388888203 0x1f040b687d0825f)) (q (w 0x21d40b68890826b 0x21ec0b688b08277 0x21040b6885e82ab 0x56e2fb888e82af) (w 0x153a020c55f0081 0x1ca4464851317c2 0x21da0aec72f0e32 0x220afc89d02da))) (q (q (w 0x2674002416b838a 0x220b5c16b02e7 0x5ac002812b02e2 0x5ae59980048013) (w 0x9a0bac84b03e5 0x5cc0724179802e 0x5b43d04173915e 0x5c43941858f62)) (q (w 0x6760d88c668333 0x57a0b9c1730009 0x53c287819d0a22 0x1ccc31582590b4e) (w 0x6642cb872911a2 0xa4002415f800a 0x80c0b9815f0392 0xb9c457873f03c2))))))) (q (q (q (q (q (q (w 0x18ac34f800914aa 0x165c39488d10e66 0x4bc0724029800a 0x23a4467849b05e6) (w 0x39600285970e4e 0x4be23881470945 0x2344399862b0081 0x80c09f40418e52)) (q (w 0x22bc39f81e11a36 0x234401480e505ce 0x1ccc394869f0c56 0xa600480050b2e) (w 0xc82072cd1b0009 0xef42ee83eb01be 0x59206fc34b08fa 0x165c39488d116be))) (q (q (w 0x103c0cc413f800a 0x4fc3e180050002 0x396004802901ca 0x1f0209fc84b0009) (w 0x39409f81478806 0x4fe01480050c7a 0x104219869f0499 0x142cb8b8f0e66)) (q (w 0x103c00b88730fa2 0x4fc0aa81570276 0x24002802901ca 0x212c3c7400982d6) (w 0x1dfc3b7800502da 0x4bc4aa40298012 0x1e04207851c8083 0x24002802907ca)))) (q (q (q (w 0x1ccc315808881cb 0x2400285970e52 0x127c2968a688113 0x111c1d4815d039a) (w 0x12dc22781610342 0x1e1c2548511148e 0x249439488d11192 0x240028c8b0e62)) (q (w 0x6c4152412f8b12 0x1e3c0978783061a 0x1c9c02588e91006 0x43be80e50b2e) (w 0x1401480890f0a 0x2401481010012 0x260028b33000a 0x138a014c6150145))) (q (q (w 0x4a025c19500ae 0x1a7c0ec8193138a 0x1e400285970e66 0x14d202bc1bd0012) (w 0xa42cb4089802e 0x28e20b80088053 0x15c05180330a65 0x405640e5800a)) (q (w 0x2b607280a3000a 0x2b4247817501c9 0x220a056c0050146 0x2b405180330052) (w 0x220a014c00500ae 0x123c056803302ea 0x1402b80290146 0x142058008800b))))) (q (q (q (q (w 0xa2c0c682e0800b 0x94c1e48081016a 0x5ac00240098b1e 0x6c437880d0800b) (w 0x7d40938083061a 0x2e3a014c0050206 0x634019c847183a 0x28e1a684c480af)) (q (w 0x140f580bd04d9 0xa60c88028815b 0x18600280610efd 0x6e409b80a100a1) (w 0x146002819103ea 0x7d4176805d0fc5 0x142cb87330d3e 0x2b4014800e80bb))) (q (q (w 0x20c09381f5062a 0x1ccc34f89c3000a 0x6600280190b36 0xa600383ab10f1) (w 0x62056c18315f5 0x2f040154019882a 0x7bc0f880a2816b 0x28e002808300fa)) (q (w 0x2a2005c64b0015 0x2a61768697123a 0x1a12072c1c30099 0x1412d400b8016) (w 0x4fe002826c825f 0x9d20aac00504e1 0x14065415d800a 0x2e600280b88197)))) (q (q (q (w 0x31205ec0050179 0x1406640c5800a 0x57e0028162819b 0x59a093c005024d) (w 0x140bb4161800a 0x59600282c282c7 0xbf20b3c00505ed 0x144e4416b800a)) (q (w 0x5d600282fe82e7 0xc0201cc0050071 0x141854177800a 0x676002830e832b) (w 0x1520d0c0050621 0x1419d4055800a 0x6be002834c835b 0x52a0ddc0050595))) (q (q (w 0x1402f414b800a 0x6fe002835c80bf 0x9e20e3c00506c9 0x141b641c9800a) (w 0x3ae00280ea8397 0xe6a0e6c00506fd 0x141d641dd800a 0x796002837883c3)) (q (w 0xfa203fc00500fd 0x1419241e9800a 0x23e002808e83d7 0x104a0f6c00507ed) (w 0x1407041f1800a 0x246002809081c3 0x108a037c00500dd 0x140bd41f3800a)))))) (q (q (q (q (q (w 0x75600281d482f7 0xeca00fc005003d 0x142134201800a 0x82e00283348407) (w 0xa5205dc0050175 0x1414b420f800a 0x84e00282f88423 0x322063c005018d)) (q (w 0x1404140c9800a 0x29600280a48107 0x2c2043c005010d 0x1405740b1800a) (w 0x4c60028130815f 0x68a0b7c00502dd 0x1406141a3800a 0x7d600281f48187))) (q (q (w 0x2620b4c00502d1 0x140424099800a 0x40e0028102810b 0x54a106c0050419) (w 0x140744153800a 0x7de00281f681d3 0x3ca067c005019d 0x1408940f3800a)) (q (w 0x16002812c8227 0x21ba096c2bf1169 0xaaa10dc0190832 0x21fa116c48f01ca) (w 0x66443741498292 0x4ee09d888c8467 0x8d643f80171105 0x8ee3c580170f1d)))) (q (q (q (w 0x8f644880171119 0x35411fc69f0c81 0x49c2cb8b8f0e66 0x214007424183ea) (w 0x2160fa808303ca 0x322c14583530301 0x49c00c878b0476 0x3cc042858f03ea)) (q (w 0x21942b08aba8487 0x2ec00741998332 0x7d41068127039a 0x7360d680548177) (w 0x6645c7887101aa 0x2ec2c781f50206 0x6407980850efa 0x6640e9886e8333))) (q (q (w 0x7320ccc3e50032 0x1e3c42583b10302 0x7d400c80170482 0x3cc042858f0206) (w 0x294c0178052839b 0x1540c681ad0512 0x20c09381cd116a 0x163c0fa820d0206)) (q (w 0x640108242805f 0x8607980bb010a 0x894033813d05d1 0x11a4585807d0146) (w 0x1bac0d88bd50fa6 0x1eb422280490d2e 0x18340108241111a 0x20c093802f0b76))))) (q (q (q (q (w 0x3cc05d858f03ea 0x156c56a40218332 0xbe48e88d113a2 0x14a010c4090041) (w 0x6340d682890266 0x40c04181270032 0x82033c1f5041a 0x7440dc40218806)) (q (w 0x11cc1cb87630362 0x218c0fa808310ca 0x8cc297818d0042 0x6443480670b06) (w 0x8740db40bb803e 0x79404281b500d6 0x6340fa80830032 0x4cc019877c8267))) (q (q (w 0x634033858310de 0x640fa810300aa 0x21bc37182328067 0x46a033c86510c6) (w 0x7d404180a303f6 0xbec05240a38206 0x654051c6090146 0x1584033841f034a)) (q (w 0x83443280bb0072 0x21c4010810303ea 0x8ca033c0190066 0x20f4435886f016e) (w 0x7c434802110c6 0xce00c803310e2 0x19c01985910435 0x18402b80548067)))) (q (q (q (w 0x640e1822d091e 0xcc01081f50206 0x15240a8808880af 0x8400f80190002) (w 0x6da033c0570066 0x1ac0c880d70142 0x7d40418127010a 0x21fc00f88a30206)) (q (w 0x1f32035c02100ce 0x228c02b803301fa 0x1e2c010887f003e 0x35a044c06700d6) (w 0x49c0e580c905f6 0x228c0fa820d0106 0x22dc010887f003e 0x1eaa052c0670112))) (q (q (w 0xd7c2e6828d0306 0x17042e28b6b0a2e 0x1c143a2801b16ce 0x8dc228802f1316) (w 0x1624052846b1612 0x21fc0358089116e 0x6403388571146 0x7d4106801f024e)) (q (w 0xce01980570042 0x16ec01080a30419 0x144042819500ae 0x40c0fa8083034a) (w 0x8601984190066 0x2cd401040339662 0x59a028c4090032 0x165202bc05502c6)))))))) (q (q (q (q (q (q (q (w 0xda435740338066 0x1c640c38af70aaa 0x16a424480d90992 0x3fc57086950d36) (w 0x14bc11c82d713c6 0x215c45187cd00cf 0xf940e2801f0066 0x15c061406b8042)) (q (w 0x15e2c7820f0132 0x1441f281c50015 0x15c3c5802110ae 0xcc45a806b116e) (w 0x1ac00c823d0f9a 0x1546ac40578066 0x180428182df05f6 0x22d445b85af00ae))) (q (q (w 0x1e02019c06b0066 0xb341ca8005167a 0x8e4175805b0076 0xf940e2858f0ee2) (w 0x1ca4468891d1a5a 0x1cbc38c8731124a 0x1ccc34f82271736 0xee01080510b2e)) (q (w 0x85c1dd844d0231 0x221c0d580578c3a 0x8400f84af108a 0xbbc5e58bd480b7) (w 0x2ddc0b0805b1362 0x19f432f86a10076 0x24945cd82270cf2 0x1934339891d11a2)))) (q (q (q (w 0x1ccc39487310d3e 0x71425785971a5a 0xee010805107ca 0x8e458a84070edd) (w 0x15a01dc03b0042 0x13040a08b43095e 0x199435081610472 0x2ddc33c867d0cbe)) (q (w 0x24744d08b9b044e 0x34b434f864d0ce6 0x165c39987290e4e 0xf940e284af0076) (w 0x1201dc02100a2 0xbaa02bc58f1916 0xf8c29e8ba10452 0x15c11d8d2d0fa2))) (q (q (w 0x1654399869f0c9a 0x841f281c502ae 0xcc01d8019002e 0x171413487aa8077) (w 0x234456a8b670036 0xba434a86971342 0xb340ef87ad0306 0x1406181cb03d2)) (q (w 0x1e2c0f2820f0ec2 0x8f422187cd0016 0xf940e2858f0032 0x1ac45b885700a2) (w 0xec45180330472 0x10242018021003e 0xaac42582328037 0x18400c848f0386))))) (q (q (q (q (w 0x2b0c09040338036 0x2c4c3a989250312 0x18423a801905ae 0x8ca01dc01b0086) (w 0x64019803b0316 0x6c030804308ea 0xcc0c585a08067 0x18400c804308ea)) (q (w 0x70c56440338036 0x7c00c8b110222 0x8411c801b00c2 0x1eb416682048077) (w 0x83c3b082130516 0x8ec2c480e103ca 0x641198001116e 0x8e400d8061024e))) (q (q (w 0xcc20c803b0042 0x218c3f5886e8067 0x123c0bc822c8077 0x228c4da822c80a3) (w 0x278c34c89930b2e 0x7c00c82d70076 0x8411c80330036 0x88429e8074803f)) (q (w 0x1a6446788d11546 0xedc06e86950d2e 0x215c454803b9386 0x8cc11a80510002) (w 0xcc00d8019003e 0x1364010401f8042 0x6c019886301ba 0x2c01b40518032)))) (q (q (q (w 0x8401981c51082 0x2e00f801b00a2 0x8444488450075 0x7c00d80e50c0e) (w 0x106401980510016 0x6c3e0400b803e 0x2c3df401b8016 0x2c21040198032)) (q (w 0x66a00fc01b0032 0x8e405440338626 0x1a8c00d80210032 0x3a005c01f0016) (w 0x3a00cc1f30392 0x4fa00dc0bd019a 0x5ea00fc0cd02de 0x7c00780bd01e2))) (q (q (w 0x163c09381f501e6 0xde1ff86908043 0xdc01dc4e110fd 0x60411f8732806f) (w 0x163c093884b0b2e 0xabc0b4802a80a3 0x3c05c80eb02ba 0x83c3b7405782a6)) (q (w 0x21a028c84b00a2 0x1ccc34f8bd5154a 0x16e2cb8731124a 0x21c3e28443066d) (w 0x1ca4468805b08f6 0xdc028800b0b2e 0x7c40ba800e80a3 0x146028863c80b7)))))) (q (q (q (q (q (w 0x1e2a02bcad300ad 0x8c45a406192ea 0x3cc0fa805b0f9a 0x2d3c5568bce8047) (w 0x1840a580230f5a 0x2c01b8051111a 0x5bc0ae40238076 0xde0f9800f019a)) (q (w 0x5dc0f5816f09ad 0x16040e080f30192 0x13740e9403b8bb6 0x1340a4887710f6) (w 0x2c2c8803b1082 0x1e84225808a8077 0x1340a4887710f6 0x164401d84091082))) (q (q (w 0x8c059800b0046 0x1404c80568077 0x14607781ea800b 0x7ac0d68b090335) (w 0x14202bc1810402 0x1462c085db0426 0x564123863300c9 0x1bdc38a8bcd0352)) (q (w 0x144c06c87ef0cd6 0x80416688a10306 0x142401f81bf029e 0x5940ba805b025e) (w 0x10043be84dd0762 0x8e4254852f024e 0x5cc02887830f0a 0x8c0038771038a)))) (q (q (q (w 0xec0a5800b0076 0x1034011403f8016 0x10045f6805680a3 0x160400385db00a2) (w 0x8c01d8173007e 0xfc2068784807f 0xec0a58023000e 0x19c3e1403f8016)) (q (w 0x221c44488450076 0xfe0118007007e 0x21d4028c14b0efd 0x164401d803f12ea) (w 0x3a011c00b0046 0x4c42c6811301d2 0xee00581d91126 0x6340c88055006d))) (q (q (w 0x1fdc433403783ea 0xac452e403f8016 0xe7436b4057998e 0x19e202dc4730462) (w 0x2ef2032c2d505a2 0x268c02b40678b56 0x131c4748aa3124a 0x89c34a86990d3a)) (q (w 0x11cc26d80670cf2 0x25c02d806500b6 0x16e454885708e6 0x5fa032c4bf0591) (w 0x2e6c02040678342 0x1a7c4ee8707124a 0x17943aa874f0ea6 0x20f42168bc50872))))) (q (q (q (q (w 0x12c4032817d10d6 0x8c239803f11ae 0x1e2a01fc5a30b22 0xc47b40418202) (w 0x19601181c30762 0x2c44c832f1135 0x1d607180d280d7 0x22d413380930e4e)) (q (w 0xd2041c1f507ca 0xea434a86e90e22 0x11cc00e80f901b6 0x2c2c04e403583ea) (w 0xe940488215043e 0x128c09c876b086a 0x325c3748a390942 0x1eb401a88a301c6))) (q (q (w 0xdc0fb88571152 0x3dc041800303c2 0x182c23981f500ca 0xf9403581270bb6) (w 0x105c02040358046 0x1aa43ff80de806f 0xefc0d9861300ae 0x23a44928693174e)) (q (w 0x1cc43268673119e 0x216c13387330e4e 0x8e416383e500d6 0x16c3d6404188e6) (w 0xdc020800303c2 0x8c2ed860b006a 0x7d404980748007 0x166c3938b2307ca)))) (q (q (q (w 0x11cc0e1800310de 0x71c04940038046 0x11cc44c87830076 0x23445af40358016) (w 0x1e2a01bc59b0e52 0x8c01a8037082e 0xb8c44c40358006 0x8ac451403b8016)) (q (w 0x17c0c682190926 0x2a4409381f50f5a 0xd401d8511006e 0xc2d1802308e6) (w 0x2c5998898806b 0x228c0c784928077 0x67c28880370bb6 0x8c01a84730076))) (q (q (w 0x326c43740358006 0x226400088668077 0xdc01d40418016 0xc01a80410a22) (w 0x1054001c02308e6 0xee02a80b4806b 0xec0c681d10025 0x12841a3843518d2)) (q (w 0xc643b186e900ee 0x11c1cb80f9074a 0x7040d381f7003a 0x2b24435848f08e6) (w 0x3942168867000e 0x8c1f280030b22 0x2a82009c00b006a 0x10b4009821101f2))))))) (q (q (q (q (q (q (w 0x8c23983e501ca 0x4e01a80030b22 0xc0e081a71261 0x176c00985bb0c12) (w 0xc01a8013007e 0x56c084888c8007 0xc2009c0030046 0x33fa00ec0230006)) (q (w 0x26844748ae7015a 0x1c443852f0026 0x160c1088127110a 0x2c001801d111a) (w 0x7439d8b5e803b 0x2c00188850026 0x4e00580be8007 0x20403f81931829))) (q (q (w 0x72400783c901e2 0x163c0fa80f303ee 0x3a00ec00b024e 0x163c00240098012) (w 0x19c09f400581e6 0xcc00c40238016 0x49c00381bf0512 0x3d200cc5830422)) (q (w 0x12a40a283f91432 0x268439488c90a5e 0x1cbc38c872711d2 0x100c00140318b2a) (w 0xc42581468067 0x168c5a78a2c806b 0x21e201dc8990a22 0x1ccc34f803100b2)))) (q (q (q (w 0x21dc026887f0b2a 0x7d4093803310f6 0x21dc01b803f8016 0x28b2020c00b0066) (w 0x2b9c0c18289059a 0x5242c1852f03b6 0x168c288804110fe 0xcc43b81f5007e)) (q (w 0x21fa01fc00b024e 0xfc11c804d1292 0xa443f40418066 0xfc11c8041006a) (w 0x57a014c5db0066 0x1b7a019c61b0cba 0x1b743ff8a190a0e 0x268447481450062))) (q (q (w 0x165439987270d3e 0x1644035812b02e2 0xc601483e50a5e 0xd609381f500b1) (w 0xa41f2803101a6 0x4c01440319666 0x4e01880370062 0x70c437840f0005)) (q (w 0xea014c0290026 0x4e00580290026 0xe00984190005 0xc3bf816d0f1d) (w 0x11c418d81288027 0x220c09180148053 0x84063801f0342 0x8600181f5024e))))) (q (q (q (q (w 0x8400b80050469 0x1600181f50026 0x4e00781bb0cd9 0x6340c8805f03aa) (w 0x322c3c785890512 0xc09381f5003e 0x3b40ff817a8043 0x7c01080c70416)) (q (w 0xc0fa8127079e 0x8400082328043 0x2c26684ad000a 0xb7c07d40058006) (w 0x862c481f5024e 0x172009c01b0025 0x82409f801b0322 0xc1e781f5024e))) (q (q (w 0x4e2c480128037 0x4c0c889570519 0x6c2c4802100be 0x49c26684ad003e) (w 0x6e005800503ea 0x154173818d15f5 0x163c0fa8127003a 0x7d41a280088063)) (q (w 0x2600180f30192 0x9434382650cf1 0x4d45a08ba10012 0xc445c814d030a) (w 0x23244d08045028a 0x1c9c441869f0c9a 0x12a400087330e52 0x22c442f889d0b2e)))) (q (q (q (w 0x1400d8233002e 0x59a000c00b0006 0x13c17d816900a6 0x4c0c8828d0512) (w 0x7d4093801f00be 0x72002c0210b12 0x294c00a400980aa 0x22dc0fa816902de)) (q (w 0xe40ae40138006 0x4340eb40158192 0x2d7408e847906d6 0x19541748bd5165a) (w 0x78c12786970dd6 0x4ea00dc4510092 0xb34001801b0806 0x215c4548a5302aa))) (q (q (w 0x543d687cd0b12 0x22d40fa80f30026 0x8cc01082350012 0x12b400088b7000a) (w 0x6e0058003099a 0x79c019835f06dd 0x47408f84b7021a 0x195437d8719021e)) (q (w 0x1d1c3a087430606 0x22a428885c507ae 0x1f3444c84a910ae 0x4c00a87ad08a2) (w 0x2445a81f501e6 0x141198021046a 0x13342568001116e 0x2c001801b004a)))))) (q (q (q (q (q (w 0x106c1a1809a8013 0x23403c810700fa 0x7bc0fc811706b2 0x2e40ae820303ba) (w 0x6440b4800f011e 0x5540f481a305ba 0x842c481f50ec2 0xf2009c003116e)) (q (w 0x2840fc807d067e 0x3142c481550346 0x5bc0fa815300e2 0x35455988fc8037) (w 0x11443e683b70036 0x4c0a980390f5a 0x70c010878b03ea 0x22dc00282330012))) (q (q (w 0xc26684ad0002 0x64400a40138016 0x49c0d1828d02d2 0x6e010858903ea) (w 0x234438c85a701cd 0x144417486970d36 0x6dc1128b0f0386 0xb3417d81df02d2)) (q (w 0x49c0c8806d0512 0x70c2c4885703ea 0x1411988990012 0x426684ad116e) (w 0xaa00ec00b0006 0x2ac0b482fb015e 0x173400780150162 0x8401c801b003a)))) (q (q (q (w 0x7d445b80f707ca 0xc00480130002 0x3c03987ac801f 0x1411981c31132) (w 0x13342568001116e 0x3e00580030012 0x18ec18e807b0c5d 0x43c0858a7b07de)) (q (w 0xedc42b88a901ba 0x47c08e86c7119e 0x114411b86d10caa 0x943e681c30f5a) (w 0x3c008816f002a 0x1411981f50042 0x13342568001116e 0x2c00180130012))) (q (q (w 0x2abc37c86ea8003 0x229c00280168013 0x3e0058003095a 0x5bc09b80d10339) (w 0x64c2c681f5024e 0x401a800e8023 0x1c40298152801f 0x42009c1f501da)) (q (w 0x64c4558509037a 0xc0fa81271146 0x17340de804a8023 0x442c4815d035e) (w 0x22dc17d81690026 0x228c0c988ab192e 0x400781f5024e 0x6f406840118006))))) (q (q (q (q (w 0x325c17d81690022 0x22dc45185890326 0x409381f5001e 0xc51a80018006) (w 0x5ac0f680ce801f 0x8400081c10072 0x291c01684b68023 0x3042e287410df6)) (q (w 0x443cf81150052 0x14442048863014e 0x21a443588670952 0x3c037800510e2) (w 0x2c0008007095a 0x9c30481948027 0xc0008409034e 0x4940cb8782802b))) (q (q (w 0x197c0af401b8016 0x10ac25b8a5d03ce 0x1d04182892f0df6 0x104412783d7074e) (w 0x242548a270b8a 0x21ec43c87a10a22 0x1024072884110ee 0x54008806f022a)) (q (w 0x1c009849b079e 0x1c3a004c00b0002 0x6c00481970016 0x1644204841f01ca) (w 0x540378011022a 0x4c1e780010936 0x3c002859c8013 0x240008007095a)))) (q (q (q (w 0x106400040058016 0x3e00180091122 0x10c3d1802f0129 0x49c0e084090832) (w 0x4b400880050b06 0x42c8800f00de 0xb462540018012 0x162888a470dba)) (q (w 0x32c0118a1102f5 0x260008589024e 0x23dc007cb330001 0xc007822e8023) (w 0x52c1ff88748027 0x2aaa00ac0010016 0x6416687cf01ba 0x8e445a82110012))) (q (q (w 0x541f2800f01ee 0x6e00080110026 0x400883af0029 0x3c00d806f0f9a) (w 0x1408240158026 0x2e9c3498bd3013e 0x19bc5518719124a 0x1a7446789a11192)) (q (w 0x1a5434b86990d36 0x4288814b014e 0x215c002c9c30016 0x3c11c88a91132) (w 0x2c0008011002a 0x24945ad81428037 0x1a6434e88c91546 0x6416682eb0d2e))))))))) (q (q (q (q (w 0x6c108800903fa 0x3dc11c814b07ca 0x542dd80130022 0x221a004c00b0002) (w 0x2114446800700d2 0x540078009110a 0x26207800b0002 0x40018b33116d)) (q (w 0x21cc0378232801f 0x21c2009c0030012 0x8e44328013000a 0x20f4433886b0022) (w 0x106400580010012 0x1600180090466 0x2c001814b0275 0x146c36040098002))) (q (q (w 0x4628883890aae 0x182009c3cf0009 0x4c00780170012 0x31f45b186ea8013) (w 0x110c00b88990f9a 0x4c00580050386 0x3c00b888d0012 0x5620180098026)) (q (w 0x6600080630681 0x234438c845f0021 0x1a5c34d88cf1192 0x8e400c89c30d2a) (w 0x1e2c3e680118002 0x215c44c88a90916 0x5c11682350936 0xc00280130016)))) (q (q (q (w 0x26004800f002a 0x22440a5840d0f1d 0x2c000800907ca 0xe00484190006) (w 0xec43c1800d040d 0x103403783e50296 0x3600580130002 0x211444380690259)) (q (w 0x1644003800d110a 0x24005800100de 0xe00484050006 0xedc3e2847517dd) (w 0x394221859112ea 0x2c00280090006 0x16440cb8974800f 0x2400180e50886))) (q (q (w 0x25d41118007000a 0x21da003c0090b22 0x1c001888511c6 0x142006c0050016) (w 0x392000c0010016 0x140048003039e 0x1f0a000c0030002 0x211402188750022)) (w 0x1c00680011112 0x14004800301ca 0x420c80088003 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h10 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4012,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1130 21),(R u108 Z2252 108),Z3293⟩,⟨⟨Z287,Z4131,Z287,Z287⟩,(R u91 Z1379 91),Z2398,Z3559⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z1712,(R u37 (R u21 Z2716 21) 37),Z3783⟩,⟨Z934,Z1957,(R u121 Z3028 121),Z3931⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),(R u108 Z2272 108),Z3328⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1435,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3620⟩,⟨Z699,(R Z1788 u36 36),Z2796,Z3835⟩,⟨Z995,(R u101 Z2000 101),Z3105,Z3951⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1232 u96 96) u120 120),Z2340,Z3430⟩,⟨Z497,Z1544,Z2586,Z3689⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 (R u100 Z1859 100) 108),Z2850,Z3876⟩,⟨Z1041,(R u121 Z2093 121),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z155,Z4102,Z155,Z155⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2374,Z3495⟩,⟨Z525,(R (R Z1603 u79 79) u96 96),Z2642,Z3746⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z3905⟩,⟨(R u21 Z1077 21),(R u108 Z2156 108),(R (R Z3232 u59 59) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4016,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1140 21),(R u108 (R u100 Z2257 100) 108),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R Z323 u5 5),Z4135,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u91 Z1389 91),Z2402,Z3568⟩,⟨Z618,(R Z1735 u36 36),(R u101 (R u85 Z2742 85) 101),Z3789⟩,⟨(R Z957 u27 27),(R u37 Z1961 37),(R u121 (R u91 Z3038 91) 121),Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u56 Z1189 56),(R u37 Z2285 37),Z3337⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1467 21),(R u57 Z2490 57),Z3644⟩,⟨Z723,(R u100 Z1800 100),(R Z2802 u120 120),Z3859⟩,⟨(R Z1012 u52 52),(R u56 Z2025 56),(R u57 Z3117 57),Z3955⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1256 u27 27),Z2344,Z3436⟩,⟨Z502,(R Z1548 u96 96),(R Z2592 u122 122),Z3708⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),(R u56 Z2863 56),Z3880⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3187,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4117,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1328,Z2382,Z3506⟩,⟨(R u91 Z541 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2675,Z3758⟩,⟨Z920,(R u37 Z1908 37),(R u121 Z2936 121),Z3912⟩,⟨(R u21 Z1083 21),Z2188,Z3241,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1145 21),(R u108 Z2261 108),Z3318⟩,⟨⟨Z363,Z4140,Z363,Z363⟩,(R u91 Z1393 91),Z2414,Z3610⟩,⟨(R Z644 u5 5),Z1755,(R u56 Z2764 56),Z3820⟩,⟨(R u91 Z970 91),(R u37 Z1971 37),Z3052,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1193 32),(R u101 Z2320 101),Z3352⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1488 85),Z2551,Z3661⟩,⟨(R Z747 u16 16),Z1811,(R u56 Z2812 56),Z3863⟩,⟨Z1019,(R u100 Z2044 100),(R u121 Z3137 121),Z3960⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2348,Z3452⟩,⟨Z507,(R u32 Z1557 32),(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨Z894,(R u101 Z1889 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3884⟩,⟨(R u85 Z1064 85),(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z181,Z4122,Z181,Z181⟩,(R Z1338 u122 122),Z2387,Z3512⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1666 1) 37),Z2682,Z3762⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z2940 121),Z3920⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3257,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),(R u108 (R u100 Z2266 100) 108),Z3322⟩,⟨⟨Z400,Z4145,Z400,Z400⟩,(R u91 Z1428 91),(R Z2430 u79 79),Z3616⟩,⟨Z671,Z1765,(R u56 Z2768 56),Z3829⟩,⟨(R u91 Z982 91),(R u101 Z1995 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2332,Z3390⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,Z1532,(R (R Z2565 u52 52) u58 58),Z3668⟩,⟨(R (R Z826 u79 79) u96 96),(R u108 (R u100 Z1852 100) 108),Z2823,Z3871⟩,⟨Z1037,(R u57 Z2070 57),Z3155,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2365,Z3462⟩,⟨Z516,Z1569,Z2630,Z3721⟩,⟨Z899,(R u101 Z1895 101),(R u57 Z2923 57),(R Z3897 u79 79)⟩,⟨(R u85 Z1069 85),(R (R (R Z2143 u10 10) u44 44) u58 58),(R Z3210 u122 122),Z3984⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4126,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u91 Z1369 91),Z2391,Z3521⟩,⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R u101 (R u65 Z1692 65) 101),(R u100 Z2689 100),Z3776⟩,⟨Z928,(R u101 Z1936 101),(R u121 Z2944 121),Z3926⟩,⟨(R u85 Z1110 85),(R u108 Z2203 108),Z3261,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4013,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1131 21),(R u108 (R u100 Z2254 100) 108),Z3296⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,(R u91 Z1381 91),Z2399,Z3563⟩,⟨Z593,Z1729,(R u37 (R u21 Z2719 21) 37),Z3784⟩,⟨Z936,Z1958,(R u121 (R u91 Z3029 91) 121),Z3932⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4033,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1171 85),Z2276,Z3331⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1446 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3632⟩,⟨Z708,(R u100 Z1796 100),Z2797,Z3837⟩,⟨Z1001,Z2009,(R u57 Z3106 57),Z3952⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1235,Z2341,Z3432⟩,⟨Z498,Z1545,(R Z2588 u122 122),Z3690⟩,⟨(R u21 (R u1 Z847 1) 21),(R u108 (R u100 Z1861 100) 108),Z2852,Z3877⟩,⟨(R u21 Z1049 21),(R u121 Z2096 121),(R (R Z3183 u30 30) u58 58),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,Z1319,Z2375,Z3500⟩,⟨Z530,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2644,Z3749⟩,⟨Z904,Z1905,(R u57 Z2928 57),Z3907⟩,⟨(R u21 Z1079 21),(R Z2168 u122 122),(R (R Z3233 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4017,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1141 21),(R u108 (R u100 Z2258 100) 108),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,(R u91 Z1390 91),Z2406,Z3569⟩,⟨Z619,(R u100 Z1750 100),(R u101 (R u85 Z2745 85) 101),Z3791⟩,⟨(R Z962 u27 27),(R u37 Z1962 37),(R u121 Z3039 121),Z3937⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1190 32),(R u37 Z2287 37),Z3339⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1475 85),(R u121 Z2516 121),Z3645⟩,⟨Z741,(R u100 Z1801 100),(R Z2803 u120 120),Z3860⟩,⟨(R (R Z1013 u28 28) u52 52),Z2026,(R u57 Z3118 57),Z3956⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2345,Z3437⟩,⟨Z504,(R Z1550 u96 96),(R Z2593 u122 122),Z3710⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),(R u56 Z2869 56),Z3881⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3188,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z175,Z4118,Z175,Z175⟩,Z1331,Z2383,Z3508⟩,⟨Z542,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u100 Z2676 100),Z3759⟩,⟨Z921,(R u37 Z1909 37),(R u121 Z2937 121),Z3915⟩,⟨(R u21 Z1086 21),(R (R Z2191 u44 44) u59 59),Z3245,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1156 85),(R u108 Z2262 108),Z3319⟩,⟨⟨Z365,Z4141,Z365,Z365⟩,(R u91 Z1422 91),Z2416,Z3613⟩,⟨Z650,Z1757,(R u56 Z2765 56),Z3823⟩,⟨(R u91 Z971 91),(R u37 Z1972 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1196 32),Z2325,Z3353⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1490 85),Z2560,Z3663⟩,⟨(R Z748 u16 16),(R u108 (R u100 Z1846 100) 108),(R u56 Z2813 56),Z3864⟩,⟨Z1020,(R u100 Z2050 100),(R u121 Z3138 121),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2353,Z3456⟩,⟨Z509,(R u32 Z1561 32),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨Z896,(R u101 Z1890 101),(R (R u56 Z2883 56) u64 64),Z3885⟩,⟨(R u85 Z1065 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z3206 u122 122),Z3981⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4123,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1339 u122 122),Z2388,Z3515⟩,⟨(R u91 Z558 91),(R u37 (R u1 Z1672 1) 37),(R u100 Z2683 100),Z3763⟩,⟨Z925,(R u37 Z1915 37),(R u121 Z2941 121),Z3921⟩,⟨(R u85 Z1107 85),(R u108 Z2198 108),Z3258,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),(R u108 (R u100 Z2267 100) 108),Z3323⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,(R u91 Z1429 91),Z2435,Z3617⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z1782,Z2770,Z3830⟩,⟨Z985,(R u101 Z1996 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2333,Z3424⟩,⟨Z491,Z1533,(R (R Z2567 u52 52) u58 58),Z3670⟩,⟨(R (R Z827 u79 79) u96 96),(R u108 (R u100 Z1853 100) 108),Z2824,Z3873⟩,⟨Z1038,(R u57 Z2074 57),Z3158,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2367,Z3467⟩,⟨Z517,(R Z1579 u27 27),Z2636,Z3722⟩,⟨Z900,(R u101 Z1896 101),(R u57 Z2924 57),Z3899⟩,⟨(R u85 Z1073 85),(R u108 Z2145 108),Z3211,Z3989⟩⟩,⟨⟨⟨Z262,Z4127,Z262,Z262⟩,(R u91 Z1372 91),Z2392,Z3522⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u100 Z2693 100),Z3778⟩,⟨Z929,(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122),Z3927⟩,⟨(R u85 Z1111 85),Z2209,Z3262,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1132 21),(R u108 Z2255 108),Z3302⟩,⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1384 91),Z2400,Z3564⟩,⟨(R u108 Z595 108),Z1732,(R u37 (R u21 Z2720 21) 37),Z3786⟩,⟨Z943,(R u37 Z1959 37),(R u121 Z3036 121),Z3933⟩⟩,⟨⟨⟨Z35,Z4036,Z35,Z35⟩,Z1182,(R u37 Z2278 37),Z3333⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1458 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3635⟩,⟨Z721,(R u100 Z1797 100),Z2798,Z3854⟩,⟨(R Z1010 u28 28),Z2011,(R u57 Z3111 57),Z3953⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2342,Z3433⟩,⟨Z499,Z1546,(R Z2589 u122 122),Z3696⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 (R u100 Z1864 100) 108),(R Z2855 u120 120),Z3878⟩,⟨(R u21 Z1052 21),(R u121 Z2100 121),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4115,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1320,Z2376,Z3501⟩,⟨(R Z533 u27 27),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2645,Z3752⟩,⟨Z906,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3908⟩,⟨(R u21 Z1080 21),Z2170,(R (R Z3234 u59 59) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1142 21),(R u108 Z2259 108),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4138,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u91 Z1391 91),Z2408,Z3570⟩,⟨Z621,(R u100 Z1752 100),(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R u121 (R u91 Z3040 91) 121),Z3938⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2307 101),Z3341⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1482 85),Z2537,Z3649⟩,⟨Z742,Z1808,Z2806,Z3861⟩,⟨(R (R Z1015 u28 28) u52 52),(R u56 Z2031 56),Z3129,Z3958⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1268 121),Z2346,Z3439⟩,⟨Z505,Z1553,Z2594,Z3712⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1880 37),(R u56 Z2875 56),Z3882⟩,⟨(R u85 Z1061 85),Z2112,Z3198,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4119,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1336 u122 122),Z2385,Z3509⟩,⟨(R u91 Z546 91),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2677,Z3760⟩,⟨Z922,(R u37 Z1910 37),(R u121 Z2938 121),Z3918⟩,⟨(R u85 Z1103 85),(R (R Z2193 u44 44) u59 59),Z3246,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1157 85),(R u108 (R u100 Z2263 100) 108),Z3320⟩,⟨⟨Z395,Z4142,Z395,Z395⟩,(R u91 Z1423 91),Z2420,Z3614⟩,⟨Z654,Z1758,(R u56 Z2766 56),Z3826⟩,⟨Z972,(R u37 Z1974 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2329,Z3359⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u85 Z1493 85),(R (R Z2562 u52 52) u58 58),Z3665⟩,⟨(R Z749 u16 16),(R u100 Z1848 100),(R u56 Z2814 56),Z3866⟩,⟨Z1023,Z2064,(R u121 Z3143 121),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1280 121),Z2354,Z3458⟩,⟨Z512,(R u32 Z1562 32),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨Z897,(R u101 Z1891 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3886⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z3207 u122 122),Z3982⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4124,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1340 u122 122),Z2389,Z3517⟩,⟨(R Z560 u79 79),(R u37 (R u1 Z1677 1) 37),(R u100 Z2687 100),Z3764⟩,⟨Z926,(R u101 Z1934 101),(R u121 Z2942 121),Z3922⟩,⟨(R u85 Z1108 85),(R u108 Z2200 108),Z3259,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),(R u108 Z2268 108),Z3325⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R u91 Z1430 91),Z2437,Z3618⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z1785,Z2771,Z3832⟩,⟨Z989,(R u101 Z1997 101),(R u108 Z3095 108),Z3948⟩⟩,⟨⟨⟨Z87,Z4081,Z87,Z87⟩,Z1214,Z2335,Z3425⟩,⟨Z495,Z1536,Z2574,Z3680⟩,⟨Z830,(R u100 Z1854 100),Z2832,Z3874⟩,⟨Z1039,(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2369,Z3488⟩,⟨Z519,(R u91 Z1592 91),Z2639,Z3724⟩,⟨Z901,(R u101 Z1898 101),(R u57 Z2925 57),Z3900⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 Z2147 108),Z3226,Z3990⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4128,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1375 91),Z2394,Z3524⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2700,Z3780⟩,⟨Z930,(R u101 Z1939 101),(R u121 Z3026 121),Z3929⟩,⟨(R u85 Z1112 85),Z2222,Z3263,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1133 21),(R u108 Z2256 108),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,(R u91 Z1388 91),Z2401,Z3566⟩,⟨Z612,(R Z1734 u36 36),(R u101 (R u85 Z2736 85) 101),Z3787⟩,⟨Z946,(R u37 Z1960 37),(R u121 Z3037 121),Z3934⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4037,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1187 32),(R u37 Z2284 37),Z3335⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1461 21),Z2488,Z3639⟩,⟨Z722,(R u100 Z1799 100),Z2799,Z3858⟩,⟨(R (R Z1011 u28 28) u52 52),(R u56 Z2019 56),(R u57 Z3112 57),Z3954⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),Z2343,Z3434⟩,⟨Z501,(R Z1547 u96 96),(R Z2591 u122 122),Z3707⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1867 100),(R Z2856 u120 120),Z3879⟩,⟨(R u21 Z1057 21),(R u121 Z2102 121),Z3186,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4116,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1325,Z2377,Z3505⟩,⟨(R Z538 u27 27),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2646,Z3756⟩,⟨Z908,(R u37 Z1907 37),(R u121 Z2935 121),Z3910⟩,⟨(R u21 Z1082 21),Z2185,(R (R Z3236 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1144 21),(R u108 (R u100 Z2260 100) 108),Z3317⟩,⟨⟨Z360,Z4139,Z360,Z360⟩,(R u91 Z1392 91),Z2411,Z3608⟩,⟨Z622,(R u100 Z1754 100),Z2753,Z3816⟩,⟨Z969,(R u37 Z1970 37),(R u121 (R u91 Z3041 91) 121),Z3939⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u56 Z1192 56),(R u101 Z2313 101),Z3351⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1487 85),Z2541,Z3651⟩,⟨Z743,Z1810,(R u56 Z2811 56),Z3862⟩,⟨Z1017,(R Z2033 u36 36),(R u121 Z3132 121),Z3959⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1271 121),Z2347,Z3445⟩,⟨Z506,(R u32 Z1556 32),Z2606,Z3713⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3883⟩,⟨(R u85 Z1062 85),Z2117,Z3204,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4121,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1337 u122 122),Z2386,Z3510⟩,⟨(R u91 Z548 91),Z1659,(R u100 Z2681 100),Z3761⟩,⟨Z923,(R u37 Z1911 37),(R u121 Z2939 121),(R Z3919 u79 79)⟩,⟨(R u85 Z1104 85),(R (R Z2194 u44 44) u59 59),Z3252,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),(R u108 (R u100 Z2264 100) 108),Z3321⟩,⟨⟨Z399,Z4143,Z399,Z399⟩,(R u91 Z1424 91),Z2425,Z3615⟩,⟨(R (R Z668 u69 69) u79 79),Z1763,(R u56 Z2767 56),Z3827⟩,⟨(R u91 Z980 91),Z1983,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 Z1198 56),Z2330,Z3375⟩,⟨⟨Z486,Z4166,Z486,Z486⟩,Z1496,(R (R Z2563 u52 52) u58 58),Z3666⟩,⟨Z814,(R u108 (R u100 Z1849 100) 108),(R u56 Z2815 56),Z3868⟩,⟨Z1036,(R u57 Z2067 57),(R u121 Z3144 121),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,Z2358,Z3460⟩,⟨Z513,(R u32 Z1563 32),(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨Z898,(R u101 Z1894 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3895⟩,⟨(R u85 Z1068 85),(R (R Z2142 u10 10) u58 58),(R Z3209 u122 122),Z3983⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4125,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u91 Z1368 91),Z2390,Z3519⟩,⟨Z565,(R u37 (R u1 Z1678 1) 37),Z2688,Z3775⟩,⟨Z927,(R u101 Z1935 101),(R u121 Z2943 121),Z3923⟩,⟨(R u85 Z1109 85),(R u108 Z2201 108),Z3260,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1169 85),(R u108 (R u100 Z2269 100) 108),Z3327⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,Z1434,(R (R Z2456 u44 44) u64 64),Z3619⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R Z1787 u36 36),Z2778,Z3833⟩,⟨Z990,(R u101 Z1998 101),(R Z3100 u122 122),Z3950⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,Z1220,Z2336,Z3427⟩,⟨Z496,Z1543,Z2580,Z3683⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 (R u100 Z1858 100) 108),Z2849,Z3875⟩,⟨Z1040,(R u57 Z2080 57),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z149,Z4101,Z149,Z149⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),Z2371,Z3491⟩,⟨Z521,(R u91 Z1597 91),Z2641,Z3742⟩,⟨Z902,(R u101 Z1901 101),(R u57 Z2926 57),Z3901⟩,⟨Z1076,Z2152,Z3231,Z3991⟩⟩,⟨⟨⟨Z284,Z4130,Z284,Z284⟩,(R u91 Z1378 91),Z2395,Z3525⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3782⟩,⟨Z932,(R u101 Z1941 101),(R u121 Z3027 121),Z3930⟩,⟨Z1129,(R u108 (R u100 Z2251 100) 108),Z3291,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
