import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2753252 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (lf 1532079) (lf 7583965261) (lf 13503584177088541343790)) (node (node (lf 9731956871) (lf 125354795368476) (lf 9731956871) (lf 9731956871)) (lf 12282405043) (lf 119311441748167) (lf 17114816731)) (node (lf 1269787) (lf 9224227824150620029082) (lf 121510330736797) (lf 3326211)) (node (lf 95119098552453) (lf 127007486173319) (lf 15504023779) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 1008921229322190992) (lf 62129856946257)) (node (node (lf 1543675923) (lf 125358553464916) (lf 1543675923) (lf 1543675923)) (lf 101716973740181) (lf 15101272277) (lf 141304224653501)) (node (lf 88521223348365) (lf 4228309039) (lf 12913288357382577635406) (lf 3293461)) (node (lf 56628540153895) (lf 745551) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 981902380739747986) (lf 9445818464107209818288)) (node (node (lf 29139004465171) (lf 138553766936676) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036613654) (lf 68725987057755) (lf 141304358985951)) (node (lf 14966841499) (lf 21475344416) (lf 17114587343) (lf 3211559)) (node (lf 127005875298439) (lf 14027432077) (lf 68727060930661) (lf 3424597))) (node (node (node (lf 92918464454791) (lf 131951059927056) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849705) (lf 121510599237829) (lf 137454121795762)) (node (lf 810733704834072708) (lf 101717107974313) (lf 105181121531399715726983196) (lf 17249067233)) (node (lf 10805813393) (lf 125907840311429) (lf 123709890961617) (lf 3375413)) (node (lf 92919941079177) (lf 100949364644900102929432590) (lf 139104127590605) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 6510223377) (lf 132507192058031)) (node (node (lf 13892968591) (lf 139648446742556) (lf 13892968591) (lf 13892968591)) (lf 12282388627) (lf 119311441649815) (lf 2072701)) (node (lf 10537361555) (lf 103915996946589) (lf 8265136760400524181660) (lf 3482023)) (node (lf 125905424130181) (lf 5436399685) (lf 59930162274341) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 5839167571) (lf 1657386792662171696)) (node (node (lf 5570224147) (lf 139652204838996) (lf 5570224147) (lf 5570224147)) (lf 846777897163571364) (lf 8255168603) (lf 1153060609606779068)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 123710025162959) (lf 3277079)) (node (lf 10846928735012546469894) (lf 1794255) (lf 1612345298024710182) (lf 3195211))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 3288719401) (lf 46734814781461) (lf 1007699)) (node (node (lf 46731190509573) (lf 138554572243056) (lf 46731190509573) (lf 46731190509573)) (lf 101717107957911) (lf 68725718605853) (lf 140204578824415)) (node (lf 14966841487) (lf 1613893) (lf 53332690051105) (lf 3375401)) (node (lf 1035927981531652230) (lf 15906611405) (lf 68727060930605) (lf 3359063))) (node (node (node (lf 1155085) (lf 1490998) (lf 1155085) (lf 1155085)) (lf 132503030833297) (lf 990910679573217428) (lf 17181638840)) (node (lf 47832446984211) (lf 101717040857256) (lf 139103322218715) (lf 141304224686305)) (node (lf 1351717) (lf 1630279) (lf 141302345474209) (lf 3506485)) (node (lf 101716168319113) (lf 14027448463) (lf 1080994217999302828) (lf 3375457)))) (node (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 132506252353743) (lf 140203773452495)) (node (node (lf 114909770817679) (lf 123157516910646) (lf 114909770817679) (lf 114909770817679)) (lf 29140480991253) (lf 999917878962176198) (lf 208915598884956)) (node (lf 981886983818403986) (lf 851282596235411612) (lf 53332690034775) (lf 3178761)) (node (lf 125906229436549) (lf 180325276237892) (lf 1603340847750348836) (lf 3227973))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 5839151123) (lf 141303419363565)) (node (node (lf 14161191059) (lf 139652339056726) (lf 14161191059) (lf 14161191059)) (lf 846777897163456660) (lf 16846135515) (lf 69827243663455)) (node (lf 12819112087) (lf 17114325179) (lf 15101321423) (lf 3391773)) (node (lf 96218610196615) (lf 7315529805) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672361) (lf 1531274456545771540) (lf 679987)) (node (lf 10182981046450943836164) (lf 105015642841255) (lf 68725987057741) (lf 1153061709118554302)) (node (lf 999903581619568782) (lf 6778691653) (lf 1585320401457348640) (lf 3506473)) (node (lf 10920688686960707141640) (lf 5436465223) (lf 13429788193594314162220) (lf 3490135))) (node (node (node (lf 112709673787525) (lf 1867876) (lf 112709673787525) (lf 112709673787525)) (lf 1080961229026328720) (lf 1761367) (lf 8523849851)) (node (lf 12282159251) (lf 12685107379) (lf 139103053766813) (lf 3187075)) (node (lf 55528894308389) (lf 5839052807) (lf 8302034753247350751392) (lf 3424567)) (node (lf 828755251310133384) (lf 16040845519) (lf 69826572574823) (lf 3490145)))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 123709085556881) (lf 1080995317645164718)) (node (node (lf 7674638247921714299016) (lf 138550679928886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387137825643986964) (lf 999917328870719638) (lf 141304224768221)) (node (lf 10478164982626875768844) (lf 1135011022027194524) (lf 69825498701903) (lf 3457297)) (node (lf 1368103) (lf 180325276237832) (lf 125909249589412) (lf 3342663))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 14295916691) (lf 141303419347121)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (lf 11437260579116744491030) (lf 14698569883) (lf 1720444884831944766)) (node (lf 10403111055) (lf 17114325167) (lf 17114587355) (lf 3178789)) (node (lf 127004935774343) (lf 7315496973) (lf 127008761233574) (lf 3342673))) (node (node (node (lf 1140924421) (lf 3539327) (lf 1140924421) (lf 1140924421)) (lf 62125695639569) (lf 121510599237843) (lf 2056371)) (node (lf 99516339626117) (lf 855785096552530070) (lf 51132995575837) (lf 17249067261)) (node (lf 2214830097) (lf 55531042021381) (lf 123710025212121) (lf 3244331)) (node (lf 1333091880732508168) (lf 7449731143) (lf 132507057823917) (lf 3178845))) (node (node (node (lf 112711552835717) (lf 2080894) (lf 112711552835717) (lf 112711552835717)) (lf 3959857203) (lf 1540282755446358038) (lf 8523833403)) (node (lf 14429642887) (lf 12819325083) (lf 139103322218701) (lf 3252619)) (node (lf 10773132750418941878276) (lf 56630687883271) (lf 9445746396616225063072) (lf 3359035)) (node (lf 483373) (lf 6510223439) (lf 69826572574767) (lf 3342691))))) (node (node (node (node (node (lf 141838207991812) (lf 3506533) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 5436448785) (lf 13503584176538181550126)) (node (node (lf 11745239183) (lf 126454307012636) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 119311441748119) (lf 17114816699)) (node (lf 1270046982634954770) (lf 103916399665309) (lf 139103053717661) (lf 3350935)) (node (lf 125905692598437) (lf 127008023044231) (lf 15436906723) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 1080978823360118928) (lf 62129856946225)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (lf 103916265447589) (lf 123159866687700) (lf 141304224522429)) (node (lf 121506840682637) (lf 8523341879) (lf 123710025195735) (lf 3326229)) (node (lf 56627600613383) (lf 181425459019852) (lf 61029808136231) (lf 3490121))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 1744981) (lf 1153054011731607728)) (node (node (lf 46731190509587) (lf 139653278580836) (lf 46731190509587) (lf 46731190509587)) (lf 11437260579116744491030) (lf 53332555816989) (lf 141304358985919)) (node (lf 12819030159) (lf 175926021586976) (lf 9371954918371161194702) (lf 3227943)) (node (lf 819750800968704134) (lf 14832738501) (lf 62129722662989) (lf 3473749))) (node (node (node (lf 92918464454789) (lf 1277980) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849681) (lf 121510599237781) (lf 17248755897)) (node (lf 954848892909928580) (lf 12416639157) (lf 105181121531399715726917660) (lf 141304358904033)) (node (lf 15100813469) (lf 125908377182341) (lf 141302345474265) (lf 3391797)) (node (lf 101716705222823) (lf 14027448519) (lf 139104127590573) (lf 3244383)))) (node (node (node (node (lf 9798992004) (lf 3424615) (lf 9798992004) (lf 9798992004)) (lf 3020201997) (lf 7583965201) (lf 140203907735759)) (node (node (lf 927837190414786694) (lf 131952670539816) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550824083) (lf 122609976631495) (lf 68727732019293)) (node (lf 12550643867) (lf 139100905971885) (lf 9298167940976811278492) (lf 3514795)) (node (lf 99517413499013) (lf 4765294601) (lf 1603340847750594628) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 846777897163571348) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (lf 8117414157133615939724) (lf 11732696719070832541742) (lf 140202833862871) (lf 3326231)) (node (lf 10847144907794660253702) (lf 14631420108) (lf 1612349146650951718) (lf 3244363))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 51132995510293) (lf 1007667)) (node (node (lf 46732801187861) (lf 139654083887216) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091751) (lf 53332555767885) (lf 140204578824383)) (node (lf 855771900466610318) (lf 5704884293) (lf 53332689952801) (lf 3408169)) (node (lf 1384489) (lf 15906480269) (lf 68726792429645) (lf 3408215))) (node (node (node (lf 9887797121271134789636) (lf 1736788) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030800529) (lf 972894631594852500) (lf 1769656)) (node (lf 47832446984199) (lf 1531963) (lf 123709890977949) (lf 17248952545)) (node (lf 29140078370853) (lf 5839118407) (lf 123709622460577) (lf 3522869)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 1135039063399170220) (lf 3408225)))) (node (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 123709085573265) (lf 140203773452463)) (node (node (lf 114910844559503) (lf 125356540198966) (lf 114910844559503) (lf 114910844559503)) (lf 169328347856932) (lf 999917878962176150) (lf 1711436586065690716)) (node (lf 1286173) (lf 1135011022429913260) (lf 69825498701915) (lf 3211529)) (node (lf 810742502202318980) (lf 1477224662940811272) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 1543577607) (lf 3424627) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 12470404365078758055954) (lf 132507192107217)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 14832853147) (lf 69826438225983)) (node (lf 14966595735) (lf 12819292335) (lf 17114603743) (lf 3522845)) (node (lf 127005338443943) (lf 6241755205) (lf 131407143297191) (lf 3359055))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 7583703085) (lf 1531270608053633044) (lf 1666398938913718322)) (node (lf 99516339626131) (lf 100617327796375) (lf 53332555702301) (lf 1153061709118423230)) (node (lf 999903581619536014) (lf 5704818693) (lf 12986944728738600452128) (lf 3522857)) (node (lf 1333091880732508196) (lf 6376005711) (lf 13429788191944442740780) (lf 3539287))) (node (node (node (lf 95118293082253) (lf 1884262) (lf 95118293082253) (lf 95118293082253)) (lf 1080961229026295952) (lf 52232641470487) (lf 8389615707)) (node (lf 14429642899) (lf 12685107355) (lf 123709890928845) (lf 3195139)) (node (lf 55528088969221) (lf 6912794631) (lf 9445746397716005191840) (lf 3473719)) (node (lf 828759099802173576) (lf 16040714383) (lf 62129856897103) (lf 3514795)))) (node (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 132505178579089) (lf 1144046262788145326)) (node (node (lf 7674638256168252850316) (lf 139650191573046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 169328347742228) (lf 123709622509781) (lf 139105067180221)) (node (lf 88521223397525) (lf 1564735) (lf 69825364451415) (lf 3178773)) (node (lf 30239724216359) (lf 180325276221448) (lf 1062975421309026468) (lf 3375433))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 14698602707) (lf 1153054011731837136)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (lf 12819062935) (lf 1144019321196298414) (lf 140202699579599) (lf 3227941)) (node (lf 100617059360903) (lf 14027432133) (lf 130857387475110) (lf 3277139))) (node (node (node (lf 2751537157) (lf 1179664) (lf 2751537157) (lf 2751537157)) (lf 7583703057) (lf 119311307530437) (lf 1859795)) (node (lf 117108525670533) (lf 828762948696850582) (lf 68725718556701) (lf 141304359002353)) (node (lf 6509830173) (lf 11953940565911115702276) (lf 123710025179345) (lf 3309867)) (node (lf 1333091880732491784) (lf 5302181903) (lf 139104396091597) (lf 3277149))) (node (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 1540278906820018198) (lf 17114833147)) (node (lf 14429905047) (lf 16845889723) (lf 123709890863261) (lf 3260675)) (node (lf 10773348923201055662084) (lf 12027736550504854511622) (lf 1859683) (lf 3473723)) (node (lf 163831125229612) (lf 7583965263) (lf 69826438291535) (lf 3375461))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 13892722831) (lf 131951865233436) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 122610110881991) (lf 16846119099)) (node (lf 1270064574820999186) (lf 139100906021045) (lf 139103053652125) (lf 3416479)) (node (lf 99517145063557) (lf 117661570228358) (lf 1876069) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 1080987069898670224) (lf 62129722499121)) (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (lf 103916265447573) (lf 6376104027) (lf 1153060609606910172)) (node (lf 6936696433977169445004) (lf 8523341871) (lf 140202833862875) (lf 3211543)) (node (lf 56628540203047) (lf 1695949) (lf 1612349146651181126) (lf 3539273))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 51132995625029) (lf 1153054011597390000)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091763) (lf 68725718605909) (lf 141304358887647)) (node (lf 14966513807) (lf 175926021586976) (lf 1843297) (lf 3309863)) (node (lf 1035927981531660455) (lf 15906480325) (lf 62129722662957) (lf 3490133))) (node (node (node (lf 79174032212100) (lf 1376296) (lf 79174032212100) (lf 79174032212100)) (lf 97318390276241) (lf 119311307415701) (lf 2097368)) (node (lf 954862087049461892) (lf 12416639145) (lf 105181121531399715324264476) (lf 17249050865)) (node (lf 15100813457) (lf 116561924366468) (lf 123709890961569) (lf 3424565)) (node (lf 101716168335497) (lf 14966989007) (lf 130307497500845) (lf 3293535)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 62128917192721) (lf 140203907735727)) (node (node (lf 26940249612297) (lf 139649252048936) (lf 26940249612297) (lf 26940249612297)) (lf 837769598330101906) (lf 118211661586583) (lf 1711436586065690716)) (node (lf 14698127515) (lf 139100905971869) (lf 9298154428528259072156) (lf 3547567)) (node (lf 125906229502117) (lf 5436399625) (lf 1603340847750594596) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 5704933395) (lf 1657386792661942320)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 828761849185206420) (lf 14967087323) (lf 1153060608667254972)) (node (lf 8117414157133615890572) (lf 12819325111) (lf 15101321431) (lf 3195163)) (node (lf 10847144912193109417990) (lf 1679437) (lf 131407143526599) (lf 3260747))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 7583703087) (lf 1531274456545771588) (lf 811091)) (node (node (lf 46732801122309) (lf 139654889193596) (lf 46732801122309) (lf 46732801122309)) (lf 105015777091735) (lf 68725987057749) (lf 140203773386943)) (node (lf 999887088542466190) (lf 6778626117) (lf 53332555735073) (lf 3424553)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 68726792429613) (lf 3424599))) (node (node (node (lf 86321394720901) (lf 1753174) (lf 86321394720901) (lf 86321394720901)) (lf 797232803100295312) (lf 990909030104334484) (lf 17181638840)) (node (lf 1252030384766599174) (lf 11585104751532957909018) (lf 139103053766869) (lf 1157564759124345056)) (node (lf 55528357437477) (lf 6912860231) (lf 141302345441441) (lf 3359031)) (node (lf 828759099802173604) (lf 16040714439) (lf 1135037413527748780) (lf 3440993)))) (node (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (lf 12684992677) (lf 132505178595473) (lf 131407143362735)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 169328347856916) (lf 972895731106496662) (lf 208915598770268)) (node (lf 51129505521685) (lf 1135011022429913244) (lf 53332690001999) (lf 3178765)) (node (lf 1026915284316102788) (lf 1477224662940811272) (lf 129757741859012) (lf 3211591))) (node (node (node (lf 2617319431) (lf 3539315) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 14430150867) (lf 132507192107185)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 34638307680279) (lf 16846151899) (lf 1720444884832075870)) (node (lf 14966595727) (lf 140200551833775) (lf 140202699612375) (lf 3244321)) (node (lf 100616656707719) (lf 7315497029) (lf 130857387704518) (lf 3440975))) (node (node (node (lf 1140924423) (lf 3473791) (lf 1140924423) (lf 1140924423)) (lf 3288670225) (lf 12544200348022960848916) (lf 2056419)) (node (lf 117108525670547) (lf 105015642742935) (lf 68725987057693) (lf 1153061708313116862)) (node (lf 999903581216882830) (lf 6778560517) (lf 1585320401457250336) (lf 3162411)) (node (lf 10920688686960707141640) (lf 7449747535) (lf 139104396091621) (lf 3359067))) (node (node (node (lf 112710479126669) (lf 1966192) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 52232641372183) (lf 8389615675)) (node (lf 118209782145171) (lf 16845873339) (lf 139103322218709) (lf 3219847)) (node (lf 55528894341157) (lf 56630687948871) (lf 9445746397716005126304) (lf 3506487)) (node (lf 828759099802157192) (lf 8781650092566125265038) (lf 62129856897071) (lf 3539297)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 132506252353681) (lf 1144045712428351662)) (node (node (lf 7674638256168252850312) (lf 117661971955796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447603) (lf 14564384981) (lf 139105067049149)) (node (lf 121506840682651) (lf 4228341815) (lf 69825364418639) (lf 3227925)) (node (lf 56628003282983) (lf 647245) (lf 129757741613220) (lf 3408201))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 14430134419) (lf 1153054011731837104)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036711958) (lf 1810525) (lf 14093884496544365527102)) (node (lf 14966546583) (lf 4228259873) (lf 14967038159) (lf 3309861)) (node (lf 127005875364007) (lf 14832771277) (lf 1071983720075411622) (lf 3375445))) (node (node (node (lf 2751602697) (lf 92368640737296) (lf 2751602697) (lf 2751602697)) (lf 91882494582086001678942224) (lf 119311307530389) (lf 1859763)) (node (lf 117110136348821) (lf 855785096552431766) (lf 68725718491165) (lf 141304359002337)) (node (lf 6509830161) (lf 125908377247941) (lf 141302345490649) (lf 3326251)) (node (lf 97318121824421) (lf 7449862223) (lf 139104396091565) (lf 3293533))) (node (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959873587) (lf 1540282755446259734) (lf 16980599003)) (node (lf 118209782145159) (lf 12550824091) (lf 139103322218653) (lf 3293443)) (node (lf 10773348927599370608644) (lf 127008023109831) (lf 6913040483) (lf 3211583)) (node (lf 1433773) (lf 62128917192783) (lf 69826438291503) (lf 3391845))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 7584096337) (lf 132507192058063)) (node (node (lf 11745222791) (lf 138548935098396) (lf 11745222791) (lf 11745222791)) (lf 12550856883) (lf 122610110881943) (lf 1144052860663316666)) (node (lf 1270064576834265106) (lf 139100906021021) (lf 9298167940976811344076) (lf 3449251)) (node (lf 125906229469349) (lf 126457663250566) (lf 59930162520101) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 1728595) (lf 1657386792662171728)) (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 101716973625493) (lf 6376087635) (lf 1153060609606910140)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 15101321435) (lf 3227927)) (node (lf 56628540137479) (lf 1794253) (lf 1612349146651181094) (lf 3162443))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 51132995624981) (lf 1007715)) (node (node (lf 29139004465157) (lf 139653412798566) (lf 29139004465157) (lf 29139004465157)) (lf 101717107957927) (lf 51133398294557) (lf 141304358887615)) (node (lf 14966841495) (lf 21475229728) (lf 53332690051153) (lf 3326247)) (node (lf 1035923583082487942) (lf 13758931085) (lf 68727060930637) (lf 3539285))) (node (node (node (lf 92368171745412) (lf 1474612) (lf 92368171745412) (lf 92368171745412)) (lf 132503030833321) (lf 990910679573217476) (lf 2097336)) (node (lf 1237015) (lf 12416622761) (lf 123709890978005) (lf 17249050849)) (node (lf 123705863938193) (lf 125358017388676) (lf 141302345474257) (lf 3473717)) (node (lf 101716705222821) (lf 16040730831) (lf 139104127393965) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3506535) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 101553901350691461298487312) (lf 132507191861423)) (node (node (lf 82209907429036952849055752) (lf 116560447045686) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 122609976533143) (lf 208915598884972)) (node (lf 120407060603027) (lf 139100905906333) (lf 1826911) (lf 3383707)) (node (lf 125905692565637) (lf 5436383241) (lf 1603336999258325028) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 6107619411) (lf 1657386792527724592)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 846776247694688404) (lf 14832853203) (lf 2089087)) (node (lf 10805764239) (lf 140200551866551) (lf 140202833862863) (lf 3293467)) (node (lf 100617059377319) (lf 6241787981) (lf 131407143526567) (lf 3293515))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 3288703017) (lf 12544200348022960848916) (lf 811059)) (node (lf 10182836931262867980292) (lf 101717107859607) (lf 53332555767837) (lf 1153061709118554334)) (node (lf 999903581619568790) (lf 5167947781) (lf 1585320401457348688) (lf 3457321)) (node (lf 22542605918217) (lf 1695823) (lf 13429734148748914294828) (lf 3473751))) (node (node (node (lf 95117487743109) (lf 1835104) (lf 95117487743109) (lf 95117487743109)) (lf 1080961229026328744) (lf 990910679573102740) (lf 2056315)) (node (lf 1252047976952643590) (lf 12819341499) (lf 121510733455517) (lf 3162371)) (node (lf 29139809902597) (lf 6912925767) (lf 9445746397716005191888) (lf 3408183)) (node (lf 792726454291169416) (lf 13893165199) (lf 1957999) (lf 3473761)))) (node (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 132506252353741) (lf 140203773255855)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387137825643986964) (lf 999917878962077846) (lf 141304224768237)) (node (lf 10477894764999764770828) (lf 1135011022429847708) (lf 69825498701911) (lf 3440913)) (node (lf 1026919682631049348) (lf 180324605132808) (lf 129757741858980) (lf 3227975))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 14698586323) (lf 141303419363505)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 34638307581975) (lf 14967070875) (lf 1720444884832075838)) (node (lf 14966841505) (lf 17114325175) (lf 14967070935) (lf 3326241)) (node (lf 127005875314855) (lf 7315628109) (lf 130857387704486) (lf 3178833))) (node (node (node (lf 2751537159) (lf 3506559) (lf 2751537159) (lf 2751537159)) (lf 7583703081) (lf 1531274456545656852) (lf 2056403)) (node (lf 117110136283283) (lf 855785096552530086) (lf 68725718556749) (lf 1148555359906676926)) (node (lf 1318945) (lf 55531042086981) (lf 1585320401323032608) (lf 3195179)) (node (lf 1333088032240467976) (lf 6375989319) (lf 132507057823949) (lf 3440987))) (node (node (node (lf 112711552868493) (lf 2064508) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 1540282755446358086) (lf 8523833435)) (node (lf 12282159239) (lf 12819325107) (lf 123709890928797) (lf 3227907)) (node (lf 55528894275589) (lf 47834057990151) (lf 9445746397715736690848) (lf 3522871)) (node (lf 385069) (lf 1712209) (lf 69826572574799) (lf 3228003)))) (node (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 1080987069898670284) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973740197) (lf 15101272279) (lf 141304224653533)) (node (lf 103914386186381) (lf 8523341883) (lf 12913288357932669026382) (lf 3277077)) (node (lf 30239321546759) (lf 745549) (lf 1892455) (lf 3424585))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 14698569875) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 53332555817045) (lf 141304358985967)) (node (lf 14966546575) (lf 21475344432) (lf 17114587351) (lf 3326245)) (node (lf 127005338427527) (lf 15906513101) (lf 1941613) (lf 3391829))) (node (node (node (lf 9740061023700435124228) (lf 126453501706256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318524493969) (lf 117112149942421) (lf 1728691)) (node (lf 117110136283269) (lf 855784546461073558) (lf 105180088500219139439820828) (lf 17249067249)) (node (lf 1297089471455658000) (lf 117111747289221) (lf 141302345490593) (lf 3309873)) (node (lf 101716168335525) (lf 7449731087) (lf 132507057627309) (lf 3342685))) (node (node (node (lf 43433863536647) (lf 117658213859356) (lf 43433863536647) (lf 43433863536647)) (lf 3691405331) (lf 122610110882003) (lf 16980598971)) (node (lf 963870385950048390) (lf 16845856923) (lf 139103053717709) (lf 3318163)) (node (lf 99517413531813) (lf 118211393151111) (lf 194620404039779) (lf 3350935)) (node (lf 1532077) (lf 6510223437) (lf 13503521126143398363182) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11da467c36f08ed 0xa468c3750a2a 0x1fb2469c0e901d6 0xc2415848d59072) (w 0xb620c5c0d90316 0x61415848d78502 0x19c435c48d981b2 0x2376214847891b7)) (q (w 0x237e10a82170249 0x238634686490899 0x1c1c38488450f86 0xd442c887ff1002) (w 0x192435c48e38b82 0x239e42187fc91cb 0x14ec24848e99046 0x23b642787c891d7))) (q (q (w 0xe5c23e88ef8f36 0x213c3b648f186de 0x23d6421884091e7 0x23e634688f78fd6) (w 0x23ee2e584d10aa2 0x1ada47ec65d0b6d 0x195c36748ff8be2 0x175401583669203)) (q (w 0x19f4352846708d2 0x192c15e4903886e 0x1c2c42987750d72 0x24163e687d10e0e) (w 0x241e29885270755 0x2a484c65108f1 0x11a4015890b81aa 0x195c234490d88ce)))) (q (q (q (w 0x19ec352490f8d4a 0x244e21484509223 0x20fc48ac84f1099 0x246647a8822922f) (w 0x44248dc6270d1a 0x244248ec289050e 0x1754450491f8db2 0x1692490c8a5114e)) (q (w 0x210c39849238afa 0x1f2442787bc8e63 0x10a423b844f124b 0x249e4218782889f) (w 0x1aa2494c83d0f51 0x213c3f4492b8cf6 0x1554497c84d125b 0x24ce49284529263))) (q (q (w 0x20be387882f0ca5 0x199249ac3390405 0x20e43b249378db2 0x203441487ce9273) (w 0x24f619b82dc9277 0xb6249fc64d0b1d 0x210c3df4941866e 0x21e24a2c7eb1287)) (q (w 0x24b43e449479282 0x1fc24a4c477125b 0x25363c4894b8fe6 0x25461a1894f8aaa) (w 0x21a24a9c9270ec5 0x20e43e04947928e 0x255e296849292ab 0x11dc4acc6490d69))))) (q (q (q (q (w 0x25760c3859892b7 0x1a9a4afc70b10ad 0xc8c35c49618cf6 0x25960dc805092c7) (w 0x24aa4b3c84f0f01 0x20f439649698dba 0x25b639280ec92d7 0xaec4b7c8f30f01)) (q (w 0x5fc1014971868a 0x25d639280ee92e7 0xcaa4bbc76d0575 0xcae32582790d6a) (w 0x201c4bcc84f1041 0x25f62ea86ac92f7 0x15524bfc8e90c5d 0x1f9c3d749818fd2))) (q (q (w 0x260e0fd83a30eb6 0xaaa4c2c0af0015 0x262606b8987850a 0x256a4c5c0d70015) (w 0x1d721edc3db07be 0x11da1efc1fb0e06 0x1fac2ab475d91ca 0x2636327858e92b7)) (q (w 0xd124c7c30d0d51 0x20dc39349918636 0x264e28184688e4f 0x13bc4cac5010755) (w 0x1cae381872a932f 0x1d8a4ccc20f0405 0x176c356499b9086 0x1fcc3b4499d8a0a)))) (q (q (q (w 0x114c14b899f8f8a 0x1f0a4d1c2771343 0x114c4d2c8011052 0x25142ab49a78b1e) (w 0x26ae0db85ba9353 0xb724d6c30d0555 0xcbc10149af835e 0x259e4b3884c865f)) (q (w 0x115a4d8c953068d 0x1fcc3e249a99352 0x26d636c86669367 0x199a4dbc4cd10ed) (w 0x197c24a49b985ce 0x26f629684969377 0x1fec4dfc84f100d 0x270e33b86b89383))) (q (q (w 0xeaa4e2c65f05b5 0x194422949c789e2 0x272e3ad81fa9393 0x18b44bcc9791099) (w 0x7ca4e7c6bb139b 0x13f44c749d18372 0x27561e183aa93a7 0x43c25d49d7895a)) (q (w 0x259c47f410f887e 0x27664728478887f 0xd024d6c2811359 0x1db415f49db92de) (w 0x24e442249dd8e1e 0x277e4cb890c9273 0x1a424f0c8391089 0x279614d89e39272)))))) (q (q (q (q (q (w 0xa6a4c5c0df1315 0x26c60b882571362 0x142a4f3c157068d 0x11a44ef835f0962) (w 0x275c23449e988d6 0x1b0434349d788d6 0x1a3a4f5c201096a 0xa8433049ed922e)) (q (w 0x20fa150c9eb13ae 0x1a4415c89ef91e6 0x1b5c43c86710646 0x3cc00580df13d2) (w 0x218c24984d501ce 0x21ac21a89df0542 0xacc2a282e910ee 0x1a444f782ba8543))) (q (q (w 0x27c633883230573 0x27ce43c86df10e9 0x27d643382e310d1 0x5c431f85d710e1) (w 0x154c14d824707ee 0x1e0c3f58765068e 0x210442287050e0e 0x1a4405f86ed0756)) (q (w 0x275c36084b50cde 0x19840ad84d50a1e 0xb3c16388630926 0x10d443b886913be) (w 0x258a360c9f50a8a 0x39c32584930a1e 0x1db442682c10576 0xc8c1a287810e1e)))) (q (q (q (w 0x26c41ae887093ef 0xc8c15d49f988ce 0x27f63c0834093f7 0xaea4ffc1570e1e) (w 0x280e1918a0193b6 0x1704502c59710e1 0x27a40054a078b7e 0x2fc24986d701e6)) (q (w 0x154c14a831b0a1e 0x1e0c3f587650682 0x210442287050e0e 0x13542038a070d2a) (w 0x1b6436f887710ea 0x56c13b8a0310f2 0x77c431886910ce 0x21944ef81b705ce))) (q (q (w 0x19ac21a81990a8a 0x249e493884093d3 0x210c3a54a098682 0x95c14981d30ec6) (w 0x20e43c24a0b82e2 0x74c1a38a0d8e9a 0xf142f54a0f84ae 0x12de25b85429423)) (q (w 0x284e0a9814b07d6 0x2856330869908d1 0x212a50bc6850cc1 0x278c1494a198e1a) (w 0x286e0ad8a0293c7 0x287628b86d710f1 0x21e250fc6510529 0x261250dc6d91436))))) (q (q (q (q (w 0x142c23384690056 0x9d416388691436 0x44c0cc85450cc2 0x11dc18d8a1c930b) (w 0x28763b687c90576 0x5a43388a0713e5 0x20fc14986910d2a 0x135450e870f0ec2)) (q (w 0x28863328a1b10ee 0x21d4511c6e510ed 0xd1c2a8825709aa 0x1f2438787810fd2) (w 0x56c43c851708ee 0xb9416588650dae 0x21a413b8a20944b 0xda44c28427144a))) (q (q (w 0x1994335804f0332 0x5a43b1829a930b 0xd9c3f585970e0a 0x145c203802b0aaa) (w 0x21d405f846702b6 0x285434b869910f2 0x195c33286d90dca 0xb2c0aa46998cb2)) (q (w 0x1d9414a827710d2 0x2c38380ab015a 0x1a4401580bf108a 0x142c26a846708d2) (w 0x195c337869910ee 0xea41f783eb130a 0x13c2a28471070a 0x2a34cc1130cd6)))) (q (q (q (w 0x124c01589858156 0x12c425a846708d2 0xb1c17444b1886a 0x72c2588661096b) (w 0xdf421a89e90756 0x16cc027869910da 0x219c332866b0b62 0x9dc50d89ea8d33)) (q (w 0x27ae0cc88690386 0x1b9427f89f910e9 0x27ac159815b0d82 0x199433589d7017e) (w 0x1b060e58435074a 0x1b0424982cf05d1 0x10d40e584b50cc2 0x1a641d2838513d2))) (q (q (w 0x19942d885b3009e 0x54a25ac8670cd6 0x155c073869982ae 0x1fac20382bf0d83) (w 0x1c3c38288750eda 0x20fc42086df0d86 0x9dc4f8869110f2 0x21dc337819910d2)) (q (w 0x5a450349d790ce 0x101c12b81d30c5e 0x27ae17f815493d3 0x27a443a86df0d0e) (w 0x2104382874b1046 0xb9416588650d22 0x140c43b89d7059e 0xea41f783eb097a))))))) (q (q (q (q (q (q (w 0x195c33789df121a 0x19ac2d8804f0332 0x243625a88630cca 0x17fc1d189291031) (w 0x13044ebc3251253 0x1a4446d86b509a2 0x1c3c383883f10a6 0x187c23b87c90f9a)) (q (w 0x21e437685170ce2 0xe141e783eb0dae 0x1984213843510da 0xda417482cb058e) (w 0x27e643b804f0a8a 0x277a50ac16903a5 0x277e0278385086a 0x286e0e582e90cd5))) (q (q (w 0x28863cd83490721 0x36c203870f08de 0x11dc00588750f92 0x10e437285030a2e) (w 0x19844fc8879084e 0x286c16582c70dae 0x13c2cf83690396 0x199433585b10b66)) (q (w 0xdf443683eb121a 0x27e625a886313be 0x1c2c42987d10eb9 0xaec3b887750e0e) (w 0x216a3aec3230a2e 0x96c0ab8a1b813a 0x1c3c3c0833f0682 0x21d418d82bb0eda)))) (q (q (q (w 0x1d7443c86df0dae 0x6dc0f1886904ee 0x21b44fc886503ca 0xfbc1f1837d07d6) (w 0x12d4431890d13be 0x16cc0cc836910ce 0x27a225ac6650cd6 0x1c1c384874d104e)) (q (w 0x119a486c7850f0e 0xe441a4868d097a 0x1c1c50388410f3e 0x208c41281690e0a) (w 0x95c20389e903a6 0xd24153846a93f3 0x1e8c3178391140e 0x1d44383870b104a))) (q (q (w 0x195c33789f90e9a 0x21dc1b483eb0dae 0x27e643a8257080e 0x277c431815b068d) (w 0x21d412b890d13f2 0x66436c86df10ee 0x70c11c88650cca 0x13c33582e705c6)) (q (w 0x218c0ad89f693f3 0x6641c289df086a 0x20e43e649df809e 0x11dc513c853144b) (w 0x192c32889631453 0x1a1a3aec5170eba 0xa8413a86610962 0x277c12b88750dca))))) (q (q (q (q (w 0x1d74436837d086a 0x80411c89f910f2 0xb8c4fa88650386 0x199425a828f05ce) (w 0x13c0cc83690cd6 0xa8622185b10b66 0x1982258c9e702a5 0x1f2423b842713d6)) (q (w 0x80c25887810e1e 0x190c31d82470426 0x16fc50244b58a2e 0x74c317816902e2) (w 0x1c1c384874d104e 0x1e7a4efc7850f0e 0x27ae3f689e79072 0x1744fcc5550732))) (q (q (w 0x277c2584a2b82ba 0x101c516c2570963 0xb1c43284b510ea 0xb3c17281bd0596) (w 0x6643ae89f510d2 0x1ddc50c868e896b 0xaec517ca071433 0x219c321827710ea)) (q (w 0x70c17381e303be 0xb2c11c887710d2 0x1b54337867b0636 0x66425a88790d9e) (w 0x28c633d86ce896b 0x28ce42988390ee1 0x12d251ac6b90576 0x17442d44b58cc6)))) (q (q (q (w 0x28e641b86f6946f 0x21c251dc0030eb2 0x8642f54a3d8b2a 0x7d251fc5950b32) (w 0x29062f582130432 0x80a521c6870cc1 0x1a8c2364a458616 0x291e15682b10cbe)) (q (w 0x29260db875d10d1 0xa5a525c19906d2 0x1f243b184770ca2 0x1d243a5870f0e0a) (w 0x64a526c17103a6 0x16542cc85e30052 0x262c4338a4d10e2 0x29364328369017e))) (q (q (w 0x2094527c8390e99 0x5a431781d314a3 0x294e2ca85990b7e 0x109c52ac4bd08d9) (w 0x1f243f684770a9e 0x1d243a6870f0e0e 0x291c4334a578a2e 0x74c438816902e2)) (q (w 0xc145224a4794a6 0x293452b8a46948b 0x16c4027819906d2 0x187c35786ed0a2e) (w 0x291e43282570a8a 0x39c0ab831b1425 0x11f42aa88e5149b 0x1f2442687ed08ee)))))) (q (q (q (q (q (w 0x1e6c3cf870f0e0e 0x292c52383490722 0x12d43338545080e 0xe141f783e307d6) (w 0xda402785b30b62 0x127443685170d5e 0x29342aa4a478542 0x21343f6847d11b6)) (q (w 0x1e7c38787070f92 0x15141b483910f36 0x292e43685170d5e 0x1544080815702a1) (w 0xe8c260842f0956 0x17fc40c86f50f52 0x236c35a831b064a 0x145c3eb87ed10a6))) (q (q (w 0x28e43d541018ce2 0x28e61d180030faf 0x15c02d842f0152 0x1f341cb847708fa) (w 0xffc08087070f3e 0x21b428b83691496 0x1ad419285fe8153 0x293633888db1497)) (q (w 0x54c0aa81611239 0xcb4521491d85b2 0x234c434891d05a2 0x6c0eb491d81ce) (w 0x1eac37c86f7123a 0x11f4213842f0746 0x1c1c3a687cd08ee 0x10241c7810110b6)))) (q (q (q (w 0x145c357819907fe 0x279c0804a4390ee 0xd3e009834f0732 0xed4387883f0d19) (w 0x29341d1884d0766 0x1bd437c88190f56 0x10bc48e86f30dee 0x21dc33886af084e)) (q (w 0x4041d9854e923b 0x1f3438787070fd2 0x216a080c5170f92 0x11dc515847d123a) (w 0x2a4521834f0202 0x21dc436851706d2 0x1bcc37a896c8153 0x2a443241018006))) (q (q (w 0xfac1f783cf0752 0x1b94524804f070a 0x6642cf8a4710ea 0xf8c1f584b50cce) (w 0x1274436838507de 0x13c2d985b10542 0x23e42a740a986d2 0x19242e384d1069f)) (q (w 0xcdc32c86d691f3 0x21e44698869128e 0x1b0c16c491d81ce 0x1a424b6c2890cc2) (w 0x291e3828a439082 0x155443187eb09aa 0x54c0aa81570212 0x55c5004a498c92))))) (q (q (q (q (w 0x1b0c33080b9029a 0x25b44348a490636 0x1bdc48e800d0016 0x23e41d187ab0df2) (w 0x109c43c80e708e6 0x1db247cc42f0ca2 0x2e4161814d13fe 0x66436b86610636)) (q (w 0x23dc34849ff90d2 0x292626a85571403 0x5540ab810910c6 0x27fc361864902a6) (w 0x27fe328842712da 0x281c34789ef057d 0x46c08e846d005a 0x21a40a981550222))) (q (q (w 0x196434186c305b2 0x61451782c28237 0xbdc0e18869051a 0x198418d823905a2) (w 0x27fc005811b0dae 0x194432484270332 0x1bdc02c80028237 0xe4c37c885b00aa)) (q (w 0x218c1a487ab02c2 0x134426a846d0746 0x1e6c3f48557097a 0x25cc156411d82ae) (w 0x5444ee811c93df 0x2d405986610d86 0x66415980ff0156 0x3fe1b18a3e8167)))) (q (q (q (w 0x1a3a08ec2a910cd 0x208c38286c39082 0x2a4eec5c10c5e 0x21c407f89ff81e2) (w 0x6dc432825713ba 0x23e408d80b310d2 0x1924328842f0862 0x13c0cc8369084e)) (q (w 0x21e443685b10b66 0x2ce43a840710ee 0xa4a08dc0f112d9 0x1e6c1c848f984ee) (w 0x27765108a3e92db 0x80c13b86831439 0x28860c3818310ce 0x2874382866f0d85))) (q (q (w 0x219c1c982770f3a 0x87452082b100a6 0x288450385970bd6 0xd2443b81990366) (w 0x101c4ee870f147e 0x1d440e946c390ea 0x1e8c2cb870b02d2 0x95c0fe83910bd6)) (q (w 0x21a436188650386 0x119422d800b0236 0xda451f80ff0692 0x16c42d9804f0332) (w 0x1eaa08dc875080e 0x1f5c1d146c3906e 0x11dc23d8511123a 0x7ec18e82c08faf)))))))) (q (q (q (q (q (q (q (w 0x1bd4379875711a6 0x94c12686031032 0x20843ba862f0c4e 0x1f243e8870f0e16) (w 0x101c1a683550fae 0x162c323868e8faf 0x234e38287fd1082 0x101c3eb83910f3a)) (q (w 0x191c2c647d78b82 0x6643eb8868923b 0x277614082ac8faf 0x5a40b888671316) (w 0x2094383874d03a6 0x6dc43282570c5e 0x46c43885c10fae 0x21dc43a84070166))) (q (q (w 0x2a443c86d90dbe 0xf8c1f584b50cce 0xe941d483cf07de 0xa8424e886d070a) (w 0x13c0cc859f06d2 0x27ca054c5b10b66 0x1a4434a86710b82 0x46e28b84768167)) (q (w 0xd241a885bf1479 0x20fc226868d0543 0x11dc3e4870f0f7a 0x133421485170ce2) (w 0x216c0ae8556896b 0x84c38280990fd6 0x11342cb87bf0bd6 0xd940138023005a)))) (q (q (q (w 0x21dc2668a3f0692 0x210c3ce47d790d6 0x11341c889f38f7e 0x101c3eb887106a2) (w 0x12d443c86df10ea 0x21ac2148877099a 0x28b443244b586d2 0x21a416782e50596)) (q (w 0x21d43ae840713ea 0x12d436c86e510f2 0xe941f783e30cd6 0xda423883850946) (w 0x16c402781990a8a 0x251422644b58152 0x21c425e83510aae 0x84410985970d56))) (q (q (w 0x9cc138815d03ba 0x8c443a840710b6 0xbf417b815483bb 0x99433582030912) (w 0x10ec33e866103c6 0x219a138c2310b62 0xb4416982810962 0x9c443281c304e7)) (q (w 0x664123823103ba 0x101c054886b009e 0x19f433086e510ea 0x16c425a886d0876) (w 0x95c0cc827283bb 0x14c0ab809c84e3 0x1d243c081d9068a 0xc8c15d876d0e1e))))) (q (q (q (q (w 0x66412b827110d2 0x43c03e427184ea 0x6240c1869f0016 0x21c404c85990b2a) (w 0xe641a4835100a6 0x9ce33e83690722 0x1e6c258c70f12ed 0x6dc434832304e6)) (q (w 0x13c0cc827110ca 0x9c613a84070b62 0x6dc434832312e1 0x218a139c2750332) (w 0x12f426784bb021a 0x1e7c38387ed0aae 0x9cc432805d0732 0x9c442d825b02ba))) (q (q (w 0x2a4435836903ba 0x21d420386d910f2 0x10ec33e86610dca 0x12d4436837d0756) (w 0x13c425d41dd8b62 0x27ec4344271821a 0x9d40cc8273836e 0xe44150862e8faf)) (q (w 0x25c643282a184ae 0x1db43cf88270fae 0x1fbc38787070e12 0x16c41b487e90fda) (w 0x16523ebc875080e 0xd241a888710bc2 0x18b4359834292ef 0x1e7c3838785104a)))) (q (q (q (w 0xd1250ec2570722 0x25c4fa81570646 0x216c438807102e2 0x5a4029805d0b2e) (w 0x18bc0e981d90b7e 0x1c2c3c288250ea2 0xe443cf87a30e0e 0x17842cb4a2184ae)) (q (w 0x1db4387896c945b 0xc8c13b82bb12db 0x6dc173886910ce 0x2c3358a2110ca) (w 0x6641b4843d0902 0xafa510c5b1009e 0x219c073827712da 0xda433182e70926))) (q (q (w 0x19fc330496d8332 0x60c00582030516 0x17842ca859706c2 0x28f632782ba945f) (w 0xc8c0cc81690b1e 0x294e13b82ba9483 0x294c433830d0561 0x2fc26788631482)) (q (w 0x1efc3fe8453089a 0x1e7438787050eda 0x28bc43883910f36 0x6cc434832312da) (w 0x13c0cc8369036e 0x1b6443c84b510da 0x25dc3728875080e 0x25b62d880a910d6)))))) (q (q (q (q (q (w 0x55c0ae80531435 0x70c1a281d90462 0x21940cc82b30646 0x28be03a80969437) (w 0x56c029885b10c6 0xd140ec815702ba 0x155407d86989483 0x21a4520831b0d66)) (q (w 0x20943a8862d1436 0x1c1c38587850fda 0x95c1c8879f0f46 0x25dc510896d10ca) (w 0x13c0cc836903ba 0x21b4054886b0b62 0x101c36c8879096a 0x54a0eec6e510ea))) (q (q (w 0xc8c43480fb02c2 0x294c43446998636 0xc3c4338203037a 0x584096830d060e) (w 0x2fc26788630d32 0x1db43df8453089a 0x1e6c3ce870f0e0a 0xef41e089770722)) (q (w 0xda40ee8425083e 0x21ac2d881990a8a 0x12d4436837d0152 0x21d420386d910f2) (w 0xc3c10141dd8dca 0x218c0968699860e 0x114c22680bf099e 0xe443ce87050f7e)))) (q (q (q (w 0xef41e0809112ee 0x21d42038545083e 0x25b628289c68123 0x2c2f3802b0799) (w 0x42c05683ab0406 0x1a64096812b021a 0x19f408749c792da 0x1d403683ab0016)) (q (w 0x1982087c96d138e 0x16c421d867d0fae 0xeac4bb844c8faf 0x1fac38287bf0fae) (w 0x16c4267815b0aae 0x1f5e43a840706fa 0x1f5c4318161021d 0x77411d808b0122))) (q (q (w 0x21ac2d8804f06d2 0x12d4436837d0152 0x24636c88790dca 0x80c00580290441) (w 0x4b4095867f015a 0xefc1e080930d56 0x22c34c810f083e 0x163a049c96d0476)) (q (w 0x1ff443281dd82e2 0x884433870504ca 0xe4401480d90f3a 0x19fc05682030016) (w 0x1aac096812b10e2 0xefc1e089770b2a 0xda4212841f0776 0x1ae2056c69912da))))) (q (q (q (q (w 0x25d416143c1925e 0x1bcc43486f50646 0x1544328003036e 0x1c64047805d00b2) (w 0x1fbc38787090eda 0xcea212c1990fd2 0xbe60a9814d05f2 0x1c6643482c301ce)) (q (w 0x80c1d580790015 0x534196810d0212 0xa03cc0fb02a6 0x1e6a3ebc05900aa) (w 0xc8c1c9871911e6 0x1bdc03c88690fae 0x14641d187ab0df2 0x155c2aa84cb088a))) (q (q (w 0x5744e38069084a 0x2b4087885b04b6 0x21e42d8819906d2 0x19443268875080e) (w 0xdf4049842d0856 0x1a62a2804f10da 0x286c1c88977083d 0x1c3c3a487810f36)) (q (w 0x95c19182bb0eda 0x6cc0de886510d2 0x15141b4809300d2 0xdf42d8804f0332) (w 0x21d4203887910da 0x1c0c38040698ca2 0xe4c3d887d700f3 0x132c22285190746)))) (q (q (q (w 0x1e6c3f485570aaa 0x2f2049c42d0856 0x20ec3d3410f850a 0xee403583a30e2a) (w 0x18bc0ea80150416 0x1c5c4128751011e 0x1e7c3d187070e16 0x6dc432805d0732)) (q (w 0x1adc2fb82bb10d2 0x96c089819906d2 0xeac4bb8a1c80d7 0x22c0aa810d1456) (w 0x6dc0de80fb10ca 0x1ac18d832310d2 0x24c387876d109a 0x1a40ab816110b6))) (q (q (w 0xdf42d8804f06d2 0x1b6443c84b510da 0x19243728875080e 0x21ac048842b0ca2) (w 0x257443840698152 0x2192035c34906a2 0x1e7c41382a104e6 0x1c3c38387090eda)) (q (w 0x155c3f487ed0fde 0x1a443184cf02b6 0x21d420380910ca2 0xda436c86e510f2) (w 0x2a443585b10332 0x84c31c8a1080d3 0x61c2cb81f50b32 0x1a04330408f85ce))))))) (q (q (q (q (q (q (w 0x17ac0ff86ed051a 0x1b7c4f888788123 0x1c048409384ee 0xeac51f843b06ca) (w 0x1a0c3764091811e 0x2c240828b0cc2 0x77c0c4866b03ab 0x17941e282030b32)) (q (w 0x24602785450122 0x62433581d50405 0x165c0eac1df0306 0x23c43380930122) (w 0x133402781990a8a 0x246434886b10ee 0xd4443881d50b31 0x75602785450692))) (q (q (w 0x17040f0809110e1 0x1134324868d140e 0x1e7438287bf1082 0xda443a81d50722) (w 0x2464358877099a 0x1efc22686510575 0x1e7438787050eda 0xc8c03583910f36)) (q (w 0x1b7c049887910ce 0x13340cc83690122 0x1ae434886b10ee 0x1134048c64d0b15) (w 0x24e38287bf0ffa 0x20642ff82290685 0x152c1d187a90dea 0x1e0c46d86b70a26)))) (q (q (q (w 0x21043878705109a 0x19c42df868d107e 0x9ac43c863f0646 0x102443a885b0dbe) (w 0xfdc1ff83f9080e 0x6dc0d9886900d6 0xdf42d885b30b3e 0x21ac43b84cd10da)) (q (w 0x854101406b8152 0x235c15682ab065a 0x93c0fd41d58502 0xd041a3831f064a) (w 0x20643ad8a4d0a96 0x1ea43d786f50dfe 0x167c226842b0746 0x1b7c43c861f099a))) (q (q (w 0x2a0f0c8510f06 0x1982105c0d901a6 0x10ec3428273850e 0x175c2ec83ab0406) (w 0xd241a888710b2a 0xffc1fc81e08773 0x1c1c3e088410e0a 0x21e43388691108a)) (q (w 0xee41c884cd0dbe 0x1a4442087050f3a 0x16c402783690386 0x21ac266886d06fa) (w 0x12d403588650152 0x21dc36f88790ce2 0x1b0416041e180d2 0x1ada1dcc76f0fd6))))) (q (q (q (q (w 0x1dc438388530bfe 0x109651a82bb0a32 0x111633884cd1485 0xffc1fc85131251) (w 0x21441dc88db0d6e 0x21a419184450e0a 0x88c11d8239037a 0x1b7c43c867103c2)) (q (w 0x13340cc859f0c3e 0x1a4054886b10ee 0x215c4a5854e83c3 0x1e7441182a0888b) (w 0x11341a485948d83 0x1a5432488710b7e 0x1efc42086910166 0x21d420386c10e0a))) (q (q (w 0x13342d8836903c2 0x2194054886b10ee 0x1a625a806900d6 0x1f42059c8ed107d) (w 0x12d63ba81e18fe6 0x1f2423b46ff88ee 0x34c4c347018e1e 0x1c560b881d28e07)) (q (w 0x26b238bc2870405 0x20fc348471981b2 0x11dc3e4870f0eb7 0x133433884290ee3) (w 0x114405181028faf 0x1f041d1842b0956 0x1bd4383872d0f52 0x29343488819108a)))) (q (q (q (w 0x153c2a883f902b6 0x236c18f84cd0ce2 0x14dc1d583ad1402 0x213426686710a1e) (w 0x21b43ad870f0faa 0x21dc33884cd0fae 0x187c36f86e510f2 0x2a4435859f06d2)) (q (w 0x40e03483eb0a1e 0x16c41b4806b12e1 0xe1423880a910d6 0x1c1c3cf804f07d6) (w 0x1fbc38488270fda 0x40c43a84070a9e 0x294a035c0690a1e 0x21a443384ab8646))) (q (q (w 0xa8443281b705ce 0x19ac03586d910f2 0x1c243b6879f104e 0x1fb43f7870f0e0e) (w 0xe142a784850fd2 0x13c0cc8369080e 0x143c054886b0b62 0x40c43a806907d6)) (q (w 0xa862cc887080d7 0x1d400580d90259 0x14dc0a583ab0212 0x28ac4fb885b02ae) (w 0x219411d823904ae 0xc3417182e70386 0x6641b4886713ea 0x12141f5850f009e)))))) (q (q (q (q (q (w 0x123e203848b091e 0x27c29b80750755 0x55c0ae80ad10b6 0x191c38787e90aaa) (w 0x6cc0f181e50eda 0x9dc1748a53146a 0x6642a282b30646 0xfac28785b1009e)) (q (w 0x1c261478875080e 0x2fc056864d08a5 0x1d40b0812d138e 0xeac42d87bf12ee) (w 0x1b0433e8a2b0e0a 0xb1c43286990cc2 0x1c2443481b7037a 0x122c3358407091e))) (q (q (w 0x143c0278369090a 0x12f4081887507d6 0x1b6443c84cf10c6 0x1a403584cd10ee) (w 0x2a443585450b62 0x13c03483eb070a 0x1ae33e866080d3 0x2b626780cb08a1)) (q (w 0x19fc1d585e70405 0x1a6435686a90cfa 0x6f4174410392da 0x122e14781030366) (w 0x1514247c4a30cc9 0x1c26054847100d2 0x21d412b890d067d 0x21d2396c5bf0c7a)))) (q (q (q (w 0xee44f483f70c86 0x2104382874b1046 0x1334338872d0d1a 0x5521dcc32310d6) (w 0x198414e86a90966 0x95c212429d8cfa 0x55c37a83451032 0xe8c3c081530f52)) (q (w 0x1db428985190e1e 0x109619182bb146a 0xd1440c82570bfd 0x54c3d481570dea) (w 0x1adc28985190746 0x1c1442687830d72 0x11343de87bf0e1e 0xeb44bb84250ca2))) (q (q (w 0xa76191829d0756 0x11341a483510541 0xa7c38787bd0543 0x19bc15d86610eda) (w 0xc8c14e86490c96 0x162c47386c0853b 0x176c4388875080e 0xeac32789770bc2)) (q (w 0x19bc33e85bf084a 0x218c186898f0d5a 0xa7425e84cf0996 0x8c41dc887706d2) (w 0x70c111823b0472 0x27d417182e710ca 0x13c0cc859f10ce 0x2a443585b10b66))))) (q (q (q (q (w 0x1214244848106fa 0x199c384886d0cca 0x13344f8429d80d2 0x56c431810310ee) (w 0x66417481b31406 0xdf413b82b3051e 0x1a4333870910da 0x2a44358879053a)) (q (w 0x101c4ef83468773 0x23dc2ab442584ae 0x21dc266868d0d83 0xefc2df83ab0cfa) (w 0x19bc321863d07ee 0x218c24588768deb 0x122e2ab84cf099a 0x1a3c101867f10ed))) (q (q (w 0xfdc31d85bf0426 0x1c2c42087f10916 0xd1c3c187890e0a 0x109443a86f5048e) (w 0x2a443585b30332 0xa740de81b710ca 0xb1c330866f06fa 0x1a433284810cce)) (q (w 0xa762d8870910da 0x40c086810b0d0d 0x55c0ad8863029e 0xb2c1638661053a) (w 0x12141dc8869037a 0x199433384810912 0x21b41be80690b62 0x21a2081c8790e12)))) (q (q (q (w 0x1b5418d82cb0572 0x21b43328667090a 0x66432486510852 0x1f04150429d899a) (w 0x19bc34888450e0e 0x77c25184850d9e 0xa7426685b10a8a 0x16cc054886b0206)) (q (w 0xa8603486670cca 0x1214337877110d9 0xb2c36a86d10a1e 0xae6147836905d2) (w 0x1b541f584850709 0xee602781c30472 0xee415982b913e9 0x40c14e84cd0542))) (q (q (w 0x19942d980a910d6 0x294a14ec0690cce 0x11dc3e8870b0eea 0x25341a042a18636) (w 0x219a1dcc5510573 0x10a4150842585ce 0x8e443688690386 0x1b4424282cb0a1e)) (q (w 0x19ec33286670d9e 0xa86027819906d2 0x40c150829d10ed 0x16cc054886b00d2) (w 0x2a64a4855080d3 0x11da081c6510899 0x2824348429d8852 0x12064a983408543))))))))) (q (q (q (q (q (q (q (q (w 0x101c2ab448b852a 0xf8c2ef83aa8deb 0x1542384c6430c7a 0x84c31d470f9402) (w 0x24b42a8472d8c86 0x1b5424286648edb 0x1f5624e86648ee3 0x1ff631d872d0bd9)) (q (w 0x70a426c3eb0709 0x1b52486c23103c6 0x1a0c101484d909a 0x2576493868e9293) (w 0x95c0ec4971868e 0xe643d1870b0ea2 0x12d415f4977880e 0x271e2e4868e930f))) (q (q (w 0x1d444efc7f30f45 0x27a60ec83990ea3 0x124a4fbc6230d1d 0x10342aa4a078a6e) (w 0x28461a884569413 0x211250dc3510899 0x1a3422b8a1d92aa 0x165c2cc85bf0692)) (q (w 0x1a4432484509443 0x1c1c38588450f8a 0xa385c7650ed2 0x114237bc6f90dee) (w 0x194437cc7070f82 0x1c2c3488295108a 0x1f061fb863a8ecb 0x18f432183bf0bd9)))) (q (q (q (w 0x28ae1a488e08f8b 0x1f5a520c10b029d 0x151425147d78a2e 0x39c1604a438886) (w 0x285e21d8a16949b 0x1a3252bc3df103d 0x1c5c16c4a59876a 0xe4252dc1bd0e2f)) (q (w 0x1fb452ec7070f3e 0xa041544a5f8aae 0x1d3646a874c94c3 0x1dda3a9c70d0ea5) (w 0x6cc10147778e1a 0x298e203839891ab 0x7ea532c70d0ed5 0x6345304a3b9476))) (q (q (w 0x29a617189dc94cf 0xa524f5c9eb0aad 0x29b63258a6b8e16 0x7ea537c4070721) (w 0x287422847598eb2 0x162a539c68d14e3 0x1eac1d14a758c8e 0xc2418182028f57)) (q (w 0x29de49386948607 0x27be32c82f513dd 0x113453cc6490d21 0x29ee38287bf1082) (w 0x1fbc413c829104d 0x29fe2ab862f14fb 0x2a06203835114bd 0x2322541c3510721))))) (q (q (q (q (w 0x232a542c6d90dbe 0x2a1654288cd0dca 0x1a0429c810d0975 0x2a2626789a8950f) (w 0x1e72545c4071351 0x95c38a4a8d91ce 0xd444ef8390951f 0x2a4e473874a9523)) (q (w 0x1e2c317870d1059 0x2a5601482aa8e1b 0xaaa54bc02100cd 0x20a43d04a99842a) (w 0x2e605c828c8f43 0x114a54dc0730441 0x1efc22b4a9d93e6 0xb8c5304a9f8e0a))) (q (q (w 0x2a8e08583009543 0x165a552c2e311ad 0x192c35c4aa78bc6 0x1bc437780029553) (w 0x1c143df84508ddf 0x2aae3c183468de3 0x1d3a556c8ed0ec1 0x133c2a8474f9052)) (q (w 0x261e4c3847a955f 0x1bd2558c0e708f9 0x4341d54ab38fd6 0x145c3b6811a956b) (w 0xd1437887828edb 0x2ae633d86d0956f 0xc4255dc4290235 0xc7c52b4abd843a)))) (q (q (q (w 0x1ad435c822f0bfe 0x2afe13b82be94af 0x2b0605f84bd08d1 0x1f34383885312c5) (w 0x1f361b185988e0f 0x742561c65108f5 0xc8c15041d1941a 0x5c40eb4ac58ce2)) (q (w 0x276e4ed8a52958f 0x1a42564c0730135 0x210414a8acb8c96 0x1552382c7050ec6) (w 0x26a3b1c47d125a 0xd8c237484184d2 0x10e41448660959b 0x2b4608480bc959f))) (q (q (w 0x1f541c24ad381aa 0x2b5e325829495ab 0x1d8a56cc94d0aad 0x1e6c5414adb880e) (w 0x2b7e427874895bb 0x4a2570c6e50c85 0x32c5354ae3821a 0x1206240829294d7)) (q (w 0x124a572c5c10d19 0xbf43304ae7886a 0x1fc42ab42ff85fe 0xd1c3c487f30812) (w 0x24b42a74ae984aa 0xbce179831295d7 0xd0a189c23b0115 0x1e241a34aed84b6)))))) (q (q (q (q (q (w 0x1fc62ab87f10fe6 0x11ea577c255068d 0xc5a25ac2c3096a 0x7fc18c4af1842a) (w 0x25e43144315862a 0x19c44b143198d6a 0x2132579c51712f3 0x70c11c87718ee2)) (q (w 0x2864529484d809e 0x170450cc86910ce 0x165c2df8a1895eb 0x1b5418d8af510e2) (w 0x21d443b838507d6 0x1a0433d89490e12 0x1c2602781990cde 0x1c2450cc5330d9d))) (q (q (w 0x21344dc81b303be 0x13c2d985b1121a 0x19922d8c06910de 0x1a42d8886f093e) (w 0x16c416587708b63 0x16c633385b3009e 0x21e2384c2e30ccd 0xfbc55a45b18b62)) (q (w 0x1dc64838153029e 0x15c2426c34908dd 0x2874226490787c6 0x76257ac3510d2a) (w 0x1b844374a5194a2 0x1a42d8887915ef 0x2be621a846a8b63 0x1fea535c4db14d5)))) (q (q (q (w 0x193c2c64afb909e 0x1dac3ff829715fb 0x212c422878d1072 0x2bfe50e86908ed7) (w 0x2c0606584db1226 0x2c0e32183bf0c79 0x128a582c49d0cd5 0x191c35e4b0786fa)) (q (w 0x19342d24b098b4a 0x244a586c47b1617 0x127c3344b0f89b6 0x2c4e041809c9623) (w 0x114258ac5f10d69 0x273435a4b1789b6 0x2c6641c8852939b 0x236a58dc4a10cd1))) (q (q (w 0x1bac333495f92be 0x2c7e2c085b8963b 0xe6a590c0730259 0x27843ff4b2393e6) (w 0x1644592c68f13c3 0x2ca62948490964f 0x2a561408a951541 0x2cae21d85230921)) (q (w 0x2cb61a8893f08a5 0x2cbe46e892508a1 0x1b4a598c7f3101d 0x29c43484b338a66) (w 0x2cd633884db14e3 0x2cde2d5893b08f5 0xaa23d1cb310f45 0x2cc60ff8283032a))))) (q (q (q (q (w 0xb6a59cc8431011 0x15ba59dc04d009e 0xfb430d4b3d8a1a 0x17ec2fe8982967f) (w 0x2d0e32685a89683 0x16da5a2c8ef072d 0x20e44124b478b02 0x2d2e40586291693)) (q (w 0x271416c8239038d 0x20843164b4d8cbe 0x2d2e5a585a6969f 0xdbc489892508f5) (w 0x23a43144b518852 0x1fcc40785a896a7 0x16923f9c7d10c9e 0x1fcc25a4b558c8e))) (q (q (w 0x287434944b588f6 0x172c22ac4550fe7 0x20e43ff4b5786ae 0x1a4c4f0858c8fff) (w 0x162a5acc5cd02da 0x2c6440549a5934a 0x273633889cc9633 0x1efa406c8291019)) (q (w 0x10442bb47bf9672 0x2d6e29685769673 0x2d7620885290aed 0x201a5afc4fb0af1) (w 0x1704347480795be 0x17bc1b485bc95bf 0x17045934b618332 0x27843494b2786a2)))) (q (q (q (w 0x39c16d4b638b22 0x20a44004b658332 0xaac1778af09003 0x2d243cf4829855a) (w 0x102c1cd862f0f3f 0x20c1224af180ba 0x6641b485b89693 0x2da60de82d696cf)) (q (w 0x2b9a5b5cb4308f5 0xd242c74ae78936 0x7c01082b096db 0x2dc602581c296df) (w 0x228a5b9c5d50d4d 0x1f225bac8a50be2 0xd4423d858f15f6 0x26623e4c57d06de))) (q (q (w 0x1142dc49998466 0x2dde287815295f7 0x18ba5bcc5f11399 0x1b425bdc68d1232) (w 0x19741544b7d8caa 0x2e0632e82ac96ff 0x2dea03cc0790005 0x1741cd4b838ce2)) (q (w 0x2e1e0e082da970b 0x54a5c4c36f0b55 0x20404e4b8b8106 0xcbe19a832e971b) (w 0xab25c7c201062d 0x8f416b4b918322 0x19ec19a86d11727 0x235c11c82da972b))))))) (q (q (q (q (q (q (w 0x259c35d4b978502 0x19fc5cb82029733 0x2e762be85a69737 0xe5a54cca990559) (w 0xc6c16e4b9f953a 0x17c43144ba18332 0x95c12a88609747 0x1e2e3c6878a974b)) (q (w 0xccc16e823b02a5 0x2ea6205862e974f 0x2eae1b7857d0b51 0x7525d6c20f04dd) (w 0x19c434841d5972e 0x17c41b78b36975f 0xa045ca8a449763 0x1f464af87d09767))) (q (q (w 0x257e02180470129 0x245dac00501c5 0x2ee602582d6976f 0x202a5ddcb190d75) (w 0x102c42d480b9072 0x2efe27a8468977b 0x16d25e0c0cb162d 0x10a45974bc38b02)) (q (w 0x2f163388b26965f 0x1ada4f6c9ed11b5 0x18344a44bc78ce2 0x1b4a5e4c6d50da6) (w 0x192c33782bd0636 0xe8c36187909797 0x2f363c583448d87 0x1b4a5e7c6550b35)))) (q (q (q (w 0x2f464a482030662 0x2f4e01282170329 0x2e2189c0470625 0xb8c54a40b985fa) (w 0x1dc60b1877085fb 0xf6a54ac4d716ad 0x96457843db8a3a 0xcae13b832a84b3)) (q (w 0xa37ec6fd0005 0x1bec00146f38de6 0x1bee3aa81fa8007 0xbb20fdc75703f5) (w 0x1dec17647558ef2 0x1d5e3d383a285db 0xe8a3bcc7a90745 0x1ebc1d1477b8f5a))) (q (q (w 0xe8e3d883a28f4f 0xf823d4c7b307c1 0x1eec21943e18f6a 0x1eb63fb857e8867) (w 0x194a2bfc7f90afd 0x20cc32947af9062 0x194e41a86528f63 0x1ea23aac84f0ea9)) (q (w 0x210c3d747a9909e 0x1ec641c87b08f5f 0x1bea399c78d0e65 0x20ec3ab46fb9076) (w 0x1bce41e86f28eaf 0x1de20fdc83d03f5 0x20dc38e4779907a 0x1cee41b873a8e3b))))) (q (q (q (q (w 0x1e423a1c8370e85 0x20dc3cb478d906e 0x1e5e41b87ac8f23 0x1dea001c81d0005) (w 0x1f9c390477b903a 0x1cbe3f3872e8e43 0x1f923d6c7e70fb9 0x1f9c37e47b38fce)) (q (w 0x1e9e3f387a68dfb 0x1d1a39fc77f0e7d 0x1dfc39147478efe 0x1cde3bf87368e47) (w 0x240a3bfca5b05b9 0x16fc2cd47b5874e 0x11ac25e865b0d2a 0x263414947bb88de))) (q (q (w 0x9e451d47dd82e2 0xa540b787e584f6 0x840ca47e78536 0x1f723fbc2ad1532) (w 0xa4a3eec99b11ce 0x211453287ff15fa 0x5c42e0868f1096 0x20760db85b88ff3)) (q (w 0x2164418c7770579 0x20d641482d69067 0x17a441bc21d0d51 0x11bc1e286571073) (w 0x20ee27a890f08d2 0x1a0c54c83170555 0xcbc16c43178cb2 0x96c2e08ba8907b)))) (q (q (q (w 0x10c41b886f69087 0xab2427c47908fa 0x26361408903830a 0x15ba41cc8390d49) (w 0x20e252dc52f0822 0x2372578c467078a 0x20042c64afd920a 0xa4c323876716af)) (q (w 0x2ea62e081710ff2 0x2ea25eac5030d59 0x258a3fcc7f90c96 0x14fc5184ba98cf2) (w 0x2f6601482a897af 0x18ba598cb310506 0xd1c3c38827080e 0x1a325edc2570b82))) (q (q (w 0x239c47a858d0c8e 0x10b42158a3897bb 0x2f86203839a97bf 0x163a4f5c9eb0735) (w 0x2fc32682b102d2 0x17a25f1c457089a 0x272414a4be58432 0x1d925f3c99b1286)) (q (w 0x1274334476594da 0x6740d18a3a94db 0x2fae33d86d297d3 0xaac01482190329) (w 0x1ab435486590552 0x2fbe0cc81d297db 0x2cc61418b310555 0xe8a4e1c5131385)))))) (q (q (q (q (q (w 0x1aaa5f8c3fd080a 0x195c24a4bf38cb2 0x2fde0d08b9c97eb 0x1b3a5fcc2831545) (w 0x15525fdc5ef0a1e 0xd1a5fec62d0d66 0x10ec1384bff84ae 0x2f2138c67d0a6e)) (q (w 0x424142843d01e6 0x20b45fe4c0181a6 0x20542e94bfd8fea 0x24bc2a84c038f4e) (w 0x301e13f82bc980b 0x1542604c4bf0899 0x303625f8c0b8a26 0xeaa607c53f17d5))) (q (q (w 0x8dc5d64c118a6a 0x305633f86a89827 0x652605c4c31815 0xf1c03e4c17841e) (w 0xf14016836680fb 0x306e0d085a89833 0x140c60ec0dd08d1 0x30861e486a8983f)) (q (w 0x308e2be85f10b49 0xaea612c78b068d 0x67c15f4c278c96 0x20403980949853) (w 0x295605f8a549857 0xd9a616c67115bd 0x4b423683c7004e 0x19d43484c2f81ba)))) (q (q (q (w 0x3cc07c800a9863 0x89c11486b69867 0x1d5c40985d08453 0x164261ac2090ba3) (w 0x1d5c3db4c378032 0x2d261998b488f6f 0x2faa61cc6db1461 0x193c2d44c3b866e)) (q (w 0x3f407a800a987b 0x172c1ab8092987f 0x310e01d85a89883 0x31161eb83dd0b49) (w 0x1b4a621c0391885 0x193c15e4c478a7e 0x312e29f88cc9893 0x30da626c57d0b15))) (q (q (w 0x19643544c3782e6 0xf7c40b4c4f855e 0xc7c33c86b898a3 0x31561db858a98a7) (w 0x1a9262bc57d1885 0xf5435a4c598b7e 0x1a3a62dc5190aaa 0xc7c1a04c5d8b9a)) (q (w 0x318629f889a98bf 0x2a631c3f90731 0x5c0eb4c65805a 0x31a6104869498cf) (w 0x125a635c0fb05bd 0x5a42c84c6d8a1e 0x31b61b48c6c98df 0x1ae240dc81b0bfd))))) (q (q (q (q (w 0x19e435b4c718a32 0x11ac1e1850a98e7 0xc2c2ee896098eb 0x21420a809a98ef) (w 0x181c1be83f498f3 0x31ee29e8085082a 0x173a63ec6db1255 0x17fa63fc7a7102a)) (q (w 0x93c4e545ff903e 0x6f42db4c818492 0x245435c4c838c12 0x28340ec4c858f02) (w 0x32141a04a0d868a 0x314e6298982990b 0xd12643c42b0899 0x252c2ab4b999732))) (q (q (w 0x322e40381d89913 0x75a646c355072d 0x15f40d0858f1526 0x27864f0858a9527) (w 0x1ad2647c4270899 0xda424b4c918bde 0x16d411e82029927 0x177432a867f0b72)) (q (w 0xd9a64ac6ad0d52 0x325e234846b0786 0x25a64cc00701ae 0x21420a850b02c2) (w 0x301446d4c9b8752 0x28c41208bd0980b 0x65263bcc7717d6 0x32761718a6105fa)))) (q (q (q (w 0x2d8a64fc6090b75 0x11325b1c16d0b9a 0x19c43874ca1927e 0x11a44ea846a9947) (w 0x1b3c32a85b693ab 0x16d2652c6df0c0a 0x181403486cf0caa 0x2042652c6df194a)) (q (w 0xce45e44ca78eee 0x32ae18483031953 0xd02150c4d50541 0x144c3d3495d92ba) (w 0x144c3d54cad8a32 0x250c2294caf8a32 0x30262158c089963 0x11a2659c53f1151))) (q (q (w 0x1f5265ac435093a 0x25342a84cb78dbe 0x1b94186899c9973 0x68464585a89977) (w 0x3ec4a04c8b8afa 0x32fe36c8960997b 0x1aa42df84bd0125 0x18ba660c67b197e)) (q (w 0xf8c20f4cc38b82 0x331e32c82ac998b 0x1262664c79506f5 0x16e2665c0e706d2) (w 0x1b42666c4990cb6 0x17040494ccf8cde 0x239c2c54cd1899a 0xabc5e9812499a7)))))))) (q (q (q (q (q (q (q (w 0x335e131809a99ab 0x33663c088f30579 0xd1a66dc6730d19 0xd1a66ec5c914ee) (w 0x8f40e14cdf924e 0x115a670c5b90b6a 0x1e041a24ce3928a 0x1d363a681d899cb)) (q (w 0x1142673c1a11419 0x2f641554ce9928a 0x33ae120861897b3 0x32fa676cbeb1462) (w 0x10fc1a24c219842 0x10f4005443f8ce2 0x33c633886b499df 0x252410183310da1))) (q (q (w 0x1ff2679c26904c6 0x13fc4884cf58c16 0x20c04d4cf78bb6 0x1b4267dc26319f3) (w 0x327267ec60d0672 0x2da264ec2e31766 0xc0c1554cff8666 0x8645504d0181ba)) (q (w 0x19ec5d98c9d0d4e 0x190a5d9c2e30db2 0x197c1574c9d99e6 0x1b7c3324cf397a6) (w 0x238e26688e29a07 0xfe41c883d70aa9 0xd342e5858a9a0b 0x99c13082029a0f)))) (q (q (q (w 0x342e1e283669a13 0x1132686c37b0721 0x7ba687c8031366 0x69415d4d118392) (w 0x69c15f4d138642 0xf541e885a49a2b 0x346640c86009a2f 0x7604e801d0135)) (q (w 0x124268dc1af05ad 0x8340bc4d1d8a6a 0x1b5c2f785a69a3f 0x3486348866f0c8e) (w 0x16d4691c5b10b6d 0xfb41c34d258d5e 0x34a620485549a4f 0xb72557c15b155d))) (q (q (w 0x19c448d4d2b81ce 0x8fc0454d2d8be2 0xea4293814f029a 0x17c433883188117) (w 0x34be3738668847f 0x1a92698c6e10cd1 0x215c35d4d338baa 0x34de413862c9a6b)) (q (w 0x1156323864d08a9 0x27e257dc04315f5 0x192423c4d3986de 0x17044f086949a77) (w 0x154449684789a7b 0x19c452388509a7f 0x350e26a88db1a83 0x13c11e85b3038d))))) (q (q (q (q (w 0x351e47688ce9a8b 0x352624983eb070d 0x353621e8d4b892a 0x353e2f9836d0b49) (w 0x155a6a8c5f10d75 0x26a26a9c62d14fa 0x192469f4d5586a2 0x1b0636086949aaf)) (q (w 0x35661568a990329 0x260a6adc073013d 0x1ae41ec85f90cf2 0x23b448a84770d76) (w 0x357e4bd85aa9abb 0x165a5a1cb43119d 0x16da6b0c5d9031a 0x34d26b1c5b500d2))) (q (q (w 0x34d646785f103c2 0x199a6b2c5810b2d 0x16042ca4d678dbe 0x2526b5c5bf1ad3) (w 0x2e4a6b6c0830462 0x3dc0054b938482 0x12526b8c0f11adf 0x70458f4d73886a)) (q (w 0xa045dc8aa49aeb 0x35de37286669773 0x15426bcc04b038d 0x16046b143c18782) (w 0x35f610685d09af7 0x17dc1b583db0f51 0x16921edc91511da 0x35fe23e87a99276)))) (q (q (q (w 0x14226c0c93b0b51 0xd444d34d83874a 0x26fc5864d858afa 0x1e6c1cc4b0d91da) (w 0x362627a86ac9b0f 0x114a6c5cb190d6d 0xc245334d8d934a 0x363e2148bb094cf)) (q (w 0x35ca6c8c0d91721 0x3dc16d4d9381fa 0x127c07e89bc9b2b 0x114a4dec2811676) (w 0x15f42c640918122 0x4cc09e81269b2f 0x1bd447b86948267 0xd1a09ec4d10b8e))) (q (q (w 0x160433048f798d2 0x366613b829498d3 0x366e233802b08d1 0xac4155828518c9) (w 0xc8c4824d9d88da 0x27dc35b4d9f8a2e 0x35ea6d0c33f13ef 0x145c5574da38bde)) (q (w 0x36964cf8294955f 0x54a6d3c60d0da9 0x15d26d4c6d50486 0x36b63748dab883a) (w 0x241a6d7c6050d9d 0x14bc36a49078a52 0xfa40a94db18c16 0x36d606582949b67)))))) (q (q (q (q (q (w 0x11b26dbc2190325 0x14cc36a4db98b26 0x182c2a086d49b77 0x36fe28186aa9b7b) (w 0x1f4a4e9c67b13a5 0x299414a48319062 0x370e33d8cfc9b83 0x1b9c33d83391665)) (q (w 0x371e20985769b8b 0x12526e4ca651009 0x124a6e5c49307d6 0x1d8414a4dcd893a) (w 0x127c4ab4dcf905e 0x374636c8bea92af 0x374e23483c308d5 0x163a63acc7508d1))) (q (q (w 0x23aa6eac7671002 0x14ec6e64dd786fa 0x376e66c83409bb3 0xd126eec5ef0b49) (w 0xc8c35b4ddf84aa 0x378e37086649bc3 0x124a6f2c1650aed 0x125a6f3c491009a)) (q (w 0x379a6f4c0f906fe 0x186a6f5c435093a 0x16e42da81bf07e2 0x37be37586649bdb) (w 0x17542cb4df1893e 0x37d602584949be7 0x162c6fbc8e90c4d 0x37ee0b185729bf3)))) (q (q (q (w 0x37f613b83230579 0x165a6ffc6551a49 0x14c42b74e018546 0x1b3c67586d29c07) (w 0x381e3bb89fa9c0b 0x6843ae4e099022 0x382e32b8de68ebb 0x15ba706c2770f5d)) (q (w 0x10e42344e0f8a56 0x384e11986409c23 0x166270ac21f0bd5 0x36942294e178b02) (w 0x386655682949b4b 0xefc23386570d49 0x58c2b84e1b8776 0x14cc6f24e1d89f6))) (q (q (w 0x96c205862c9bcb 0x388610e85ea9c3f 0x1e12711c43b1bcd 0x95c3164e2593ce) (w 0x1a8401582b09c4f 0x16642cb8a2d06ca 0x38a61738187160a 0x27a715c9310d75)) (q (w 0x370a716c41b00ea 0x1b6c63b4dc38db6 0x38be0b4859c98ef 0x1242718c15b0681) (w 0x61c6b24e33870e 0x38de0ad89fc9c6b 0xb7a503c43b140d 0x6640ec4e398636))))) (q (q (q (q (w 0x38f621d84929c77 0x38fe2cc8db70b29 0x3092720c1b703e1 0xcdc16f4e4384ae) (w 0x391e18d833e9c8b 0x19ec2ea86db0d49 0x392e36c86689c93 0x31662c584bd18b1)) (q (w 0xe1a726c2910f5d 0x9540ed4e4f809e 0x394e27a84669ca3 0x2f3272ac1b705b5) (w 0x9d414a4bcd8636 0x85c0c94e5785b2 0x396e17082aa9cb3 0x3976170818713b9))) (q (q (w 0x33d272fc4650b31 0x33d637183a50822 0x2524181833117f1 0x9a41318bf98406) (w 0x124c1c18cee9cc3 0x2044b24cef892e 0x152451a49658706 0xc8c3388a0313e2)) (q (w 0x1824130863c9cc7 0x7ca732c6ad0d32 0xe5a733c1b304c2 0x2eac1b78e69839e) (w 0xedc25283a29cd7 0x39be30285ba9cdb 0xc9e19383291305 0x64a738c4a10cc9)))) (q (q (q (w 0x165410a8e73805a 0x1a9432a85971ceb 0x39de37285d512fa 0x16942d4822d0351) (w 0x39ee2c0881c9cf3 0xa0417180dd0559 0x31406680789cfb 0xce436c8c469cff)) (q (w 0x133453d4c478cf6 0x3a0e1978ab89d03 0x1a9410e82ef0405 0x7c0f54e858d52) (w 0x1f9414a4e878052 0x347621d8d1c8fcb 0x18c0c0826503dd 0x3ac614817a9d13))) (q (q (w 0x272c3ac86fd0e76 0x3a3610686949d17 0x3a3e12183f30c31 0x23d44cd8e8d0525) (w 0x3a461a8858e9d1b 0x11f23e4c4290f91 0x3a4e1b78bab1276 0x3a1a74ac4d50e1d)) (q (w 0x48404c4e878422 0x37c4814121813a 0x2d1e0de8b469207 0xab24acc95908f1) (w 0x6345534e978cbe 0x3a6e3028ab89d33 0x10ca4b2c06112c9 0x2eec2d344338ef6))))))) (q (q (q (q (q (q (w 0x3a7651986b69777 0xd9274fc4070c59 0x3a8e0118ea1878a 0x3a9636b86570931) (w 0x34c2753c6570925 0x2fc5104ea9893e 0x3aae37086669443 0x3ab633885170d69)) (q (w 0x244a757c4d50aad 0x10242ab4eb1899a 0x327e0d98c9e9d67 0x16dc75ac3ed0709) (w 0x3ae63028d249d6f 0x1aa275dc2e50cd5 0x11846b44ebd89fa 0x3b0632b846c9d7f))) (q (q (w 0x3742426c0bf1099 0x2eaa761c50f066e 0x14cc2b94ec5900e 0x3b261f285789d8f) (w 0x46a765c6770f5d 0x3b3662d83d10c92 0x3b3e1db83af0c5d 0x35a2551c2871545)) (q (w 0xb41b24ed18692 0x10d424d8bbe9da7 0x17bc123863c977f 0x3b5e58c8b149dab) (w 0x2ee270ac3cb1c29 0x10d46e64bb985c6 0x3a6e36d8e9a9b9b 0x296a4c6c2e11319)))) (q (q (q (w 0x10d46ec4a5b8dc6 0x386e1de8e1a9bb3 0x1ed24b2c0f912c9 0x19ec18b47b589da) (w 0x310626b8c40862f 0x30826a6c0091a99 0x56c1504c218cf6 0x326e1d28c9a8543)) (q (w 0xf6a66ec25319b9 0x1b6466043db8a3a 0x326621c8c989983 0xf6a76cc6d91841) (w 0xb8c4de43db87f6 0x12fc26583a2937b 0x3b762be81dc9db7 0x1ab462786571b71))) (q (q (w 0x37418685030d52 0x195c60c846c9b73 0xc344c78c4f0d5a 0x114a60cc50301ba) (w 0x29941494edf9c9a 0xe2c2c74ee184ee 0x16a40eb8ee1100a 0x20ba1c5c57d0342)) (q (w 0x3a415a80790afe 0x11e446d837106de 0x1d6c476891508ee 0xad6214835106a6) (w 0x10a415a8aff0899 0x1d6e0bb8296856b 0xd4457fcb230899 0x1b745184b238852))))) (q (q (q (q (w 0x36ae3718daa9dc3 0xa6a771c2e50ccd 0x12f42288ee5933e 0x58c0964ee78d4a) (w 0x13c44c74ee997a6 0x1efc5d544f18cfa 0x2004735858e8f7f 0x1ef43e189bf0f42)) (q (w 0x3bae2be84291436 0x19a2776c3c50d59 0xf0c7694eef85c6 0x3b6a779c5971de3) (w 0x375414b4ef59cfe 0x1a4450e8b169bab 0x169a77bc64b0ca2 0x17043604a3d947a))) (q (q (w 0xdbc2d24ef9880e 0x1ab277ec57d1df7 0xeaa77fc5dd0616 0x3c0e2748f0189f2) (w 0x147a782c0350351 0x11ea3f0c7790fc2 0x170c2c54f0786de 0xafa784c64d069a)) (q (w 0x1262785cbab194e 0x9fc15f4f0d8876 0x1132788c0e91e1f 0x23d44a184d714b2) (w 0x3c5611686029e27 0x33e377871b019d 0xdac14e83d30731 0x3c6630985ba9e2f)))) (q (q (q (w 0x91278dc91d15bd 0x9dc73142458bde 0x3b2676485729cc7 0x237278ec6d91461) (w 0x3c7e266854f125a 0x3c8607480eb019d 0x3c8e20b84fb0ae9 0x3c96112822d0c59)) (q (w 0x189c31682091805 0x3ca64988b149e4f 0xcfa72dc2811cb5 0xe40774cd999b2) (w 0x125a795c2bd0576 0x1ad2796c041008a 0x532797c6770a36 0x14744c14f3182ca))) (q (q (w 0x1e2c19f4f338a36 0x104c1d54f359096 0x1b7461d4f378832 0x3ce632d846c9877) (w 0x3cee2aa83af0aa1 0x191279ec6e50cc9 0xfe44c14f3f87ee 0x3d0e24e886c9e83)) (q (w 0x22927a2c34d0b15 0x3b8a7a3c8a70dca 0x1d140d54f498dca 0x3aec43d4f4b8dfa) (w 0x3d3e1b985a89e9b 0xb6a7a8cf4310d5 0x6dc2db4f5391fa 0x187431f4f558b02)))))) (q (q (q (q (q (w 0x3d6637787109eaf 0x3d6e0bd86fd0e79 0x6a27aecee31131 0x1aea0d4c7590e86) (w 0x127c6974f5f8a3a 0x3d8e20389ce9ec3 0xd041a3831d1901 0x3d9e1b583909ecb)) (q (w 0x3a745294f6987f2 0x3a760d285fd0652 0xa5a776c3c31dd9 0x840f64f6b82e2) (w 0x2ef443a4f6d83e6 0x2c043258a6a977b 0x87c10e812c9edf 0x3dc646a85ba843f))) (q (q (w 0x137e3ab87d909bd 0x3dce6778387092d 0xa4c14a80171eb5 0x3dd61b584769eb7) (w 0xdbc1b88e7f0afd 0x7f410083109eef 0x3dee1708a609ef3 0x3df60dc83830b71)) (q (w 0x1eaa7bfc0a1019d 0x1b5a7c0c5150a22 0xd2c51c4f83865e 0x240e17089029f0b) (w 0x16da471c17111c5 0x1141c24f878332 0x19c428b82b49f13 0x3e2e0d08a52856b)))) (q (q (q (w 0x38ca7c6c67111fd 0x16aa7c7cdeb086a 0x17244c14c939926 0x3e4e3278efa9f23) (w 0x35e616b8d7905b1 0x3baa7cac93b119d 0xdbc1c84eeb86a2 0xb7c1b48ab09f2f)) (q (w 0x3e6601583649563 0x165a7cdc5c10c51 0x39cc2ca4f9d82d2 0x10c43d74e738b2e) (w 0x3e8607484789f3f 0xe127d1c41d0c75 0x10d46cd4fa5893e 0x27142494fa789ea))) (q (q (w 0x3eae2f88e9e9f53 0x23b448a88e5119d 0xcfa7d7c7811f5b 0x39fc736495392a6) (w 0x1a3c5d781a70bf6 0x294c35b8963052a 0x23cc48a899b11ea 0x9dc19f87810f06)) (q (w 0x1e627d8c6710646 0xd4476e4fb380f2 0x25d637989749f6b 0x2daa5a1c36f1685) (w 0x1d625b5c37901d6 0xcdc5994fb78e76 0x30f661e82ba9f73 0x12627ddc777137e))))) (q (q (q (q (w 0x4024e2c0fb138a 0xc6c6954fbd818a 0x37d60278df49a57 0x2d0e47689bf1685) (w 0x2e727dfc5f51305 0x2fda7e0c715100e 0x26fc77d4fc3937e 0x3f1e2e08af49f8b)) (q (w 0xa5415e80a11eb5 0x2b7c0d382771f16 0x1ddc33884ab138e 0x214447a885914ca) (w 0x2d027e4c3231f1a 0x193477d4fcb8982 0x28944058fcd919e 0x3f3e28b8ead10a6))) (q (q (w 0x3f4620385170a9d 0x19c440488f515bd 0x162c54683909fa7 0x32e665c8346951b) (w 0x3a7a7eac2750575 0x170c4c14fd78f3e 0x24244194fd98b8a 0x286a419c979120a)) (q (w 0x24263468905943a 0x3bea7edca291629 0x214c3268fdd9016 0xdbc2f88b151fb6) (w 0x3f860b882929fbf 0x2b7a673c32319cd 0x259c19f4fe39e6a 0xe1a7f3cf8d1fcb)))) (q (q (q (w 0x125c0a98fe98092 0x3fb61a884529fd7 0x347e2c78d1f0b15 0xaea7f7c2790525) (w 0x17ec35a4ff184fa 0x13146434ff38a32 0x11da7fbc3511feb 0x3fe61b7842f0a36)) (q (w 0x76a7fdcbe90b51 0x103a7fec16d049e 0x3c456947b78f6e 0x163a569c4390512) (w 0x1eaa7ffc17306b2 0x31ca800c51b0a3a 0x66416b4c73863e 0x4016203854ea007))) (q (q (w 0x67e3ac819f0ded 0x1bda803c2570c5d 0x19d434750098862 0x403617088d6a017) (w 0x2c52807c04d0709 0x94c19f50118ce2 0x18b41048626a027 0x405e2658556a02b)) (q (w 0xd0280cc1fb0e81 0x3ec573501b8636 0xc9418f89caa03b 0x16aa810ccad203f) (w 0x2d5447f50238be2 0x3c4a813c5f1204b 0x1c1b24f138852 0xa6c0b587e6a053)))))))))) (q (q (w 0x2b3606d8acc8fcf 0xb74815c1990b55 0x174660685d0a05b 0x2c54606c6470b4d) (w 0x1741cc502f8be2 0x40ce2608f40a063 0x155a81ac1a11685 0x260a81bc4d107fe)) (w 0x3ac37b5039863a 0x40f618e8758a077 0x73619f81cd14a5 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(14,7674638256168252850309),(52,127006949040225),(53,1139534965237235890),(60,224851335888900),(62,887303695062114436),(69,68010157747887788702957702),(71,77682782100701645718757512),(72,107606942218116409841975316),(73,15385071001765033975876),(84,29319919527919614859722784),(86,12544222866021097578525),(89,3121495),(92,100067639189659),(103,1918587496001439842308),(127,76171182104325592368906373),(128,243207025469734916),(129,1531274456545656883),(135,7748447747163028619411),(141,12618144956902162448454),(142,846777896962129972),(144,62870636581021727692275848),(153,8228238735114278961292),(158,563012082338471968),(197,828761848849604741),(207,143617668984422448746939432964),(212,17531416839961858464342022),(230,96725502829749450922336293),(232,11843025890646184722440),(234,828762948898046100),(238,13134536697924198768681),(240,3514711),(253,216057927548972),(261,99516339626118),(271,8744747577974843482260),(276,1720444884831576111),(287,38388006967749042118574128),(290,7010555477762455486575),(300,508966136084504593),(312,139102919516317),(313,1126024165750956215),(334,1540282755446382662),(336,563017030140674077),(346,38388006895682650913808439),(348,23689936928),(374,15643388447749059264538),(377,1135011022027194523),(380,76774980719648480066453646),(382,103366375415941),(383,124258908332187),(385,103915996954781),(393,113260906021007),(394,138551150149788),(395,9408969982265559056532),(396,38387896287285699708436528),(403,38386715538020300621275180),(405,945882303675396962261567692846),(407,140200551833772),(423,37783433354953239219109968),(453,886454532439467932373360123940),(465,224306412503116),(476,436900847075967008),(480,38387896215219308503482400),(493,1860056472676393039),(495,224854020571180),(496,126941269766614630185615374),(530,12416524340),(537,27204004159657838140555282),(543,38388006967746290587664416),(546,1724931989905834064),(551,28413151353713249686683668),(554,37782916805584029322084372),(576,279252317310844960),(581,279252317310812180),(583,140752522494164),(597,1396185707164639270),(600,1860020734655873062),(602,255041945254946268964603609110),(603,9371954918370892693659),(623,29017651170518961356374044),(632,1153060607526084765),(703,224307217989731),(728,127006949040254),(744,479138676634410564464328488649847199858720),(767,15053047628335000698926),(809,1945622115810689074),(844,139100905914525),(864,4612172460519632535584),(865,178676679950412),(887,213856219611140),(888,1878051627853299732),(889,216055242866692),(890,1585329197751697440),(891,218254266122244),(892,1896066026362781716),(893,213858904293420),(894,222652312633348),(895,1400671166997872710),(896,1860038328989663302),(897,846777897163399315),(898,1878069770264682516),(899,1544804499364495415),(900,17181368501),(901,1391681010508931092),(902,1445717610041311280),(903,4612235510914550038560),(906,10920927384338698674214),(907,7010591510958058078358),(908,9334881264245931221125),(910,3252501),(912,3318037),(913,3350805),(915,3252503),(917,3350807),(918,1153054011731607725),(919,3318043),(920,3416349),(921,3547421),(923,3350817),(925,3252517),(927,3350821),(929,3252519),(931,3350823),(934,1589797059492626440),(935,3481897),(936,2695465),(937,3547433),(938,15237560078127449128986),(939,213861052039244),(940,217707194990636),(941,11363649242107861958661),(942,38387195238940657773371433),(945,29319919505397767626555414),(946,563000536660877332),(949,14056905428455328612372),(950,38386973855493775927328800),(952,8301953676907440742550),(955,3547447),(956,216060075294796),(957,220458121805900),(959,8523251547150365327510),(965,3547457),(966,3252549),(968,3252551),(971,218259904036963),(975,3023177),(976,3481929),(977,2941257),(979,222657145061452),(980,1544795152240623686),(981,217709342736460),(982,3318109),(983,1878068121400131634),(984,1896082519909613618),(985,3318111),(986,9445872508950864920789),(987,33853465129440271045066768),(989,940903648830014760769889140861),(991,1535784104560877606),(992,1153054011731837009),(994,77380550699847784177467564),(996,3800484190580992409622),(998,1031448573777313925),(1000,1544804499565822014),(1002,17181630677),(1003,4686035998007800537158),(1006,1878056574514536489),(1008,4649011904371877331020),(1010,93089243672388033121927172),(1011,11363433065476853497862),(1016,436899746758918176),(1017,1535796200598241372),(1019,68915560935102388437680265),(1020,563012082606710825),(1022,77380550699847784177729740),(1023,3449189),(1024,3481957),(1027,2941225),(1029,3449191),(1030,3481959),(1037,14610325770565971460142),(1038,1040455772025577641),(1043,3481969),(1044,76169374120719644240347284),(1047,1860053722890649650),(1048,1544768760739938326),(1049,38388006882169101574660118),(1050,623977397139857511869121265812),(1051,9445872513899875238061),(1052,77380587633869427754893516),(1053,633901773527669425848832401556),(1054,9408668240540568223894),(1056,72845455256526777146785932),(1057,1657393389933207569),(1062,990910679572062229),(1063,14648255077280829849604),(1127,1540287703718486098),(1128,12618036870511105556559),(1129,1878069771338817604),(1130,1040433780048076967),(1131,855785096552554646),(1132,6936804533563372576901),(1133,1720444885033271358),(1134,1540282755446382614),(1135,6383316631413488566420),(1136,114860497212369227316109380),(1137,37783101282034714451288105),(1138,1720444882952806462),(1139,3416421),(1140,3023205),(1141,9408812373322977894598),(1142,3383639),(1143,2810185),(1144,3800452665382459850760),(1145,3383607),(1146,3416445),(1147,14020966716625668907040),(1148,169328482099236),(1149,37783433323428041827393568),(1150,130857387319462),(1151,14093884496544566927422),(1152,1153061708313116883),(1153,7859137233649826865285),(1154,1715926989540073554),(1155,68010194893611054185111712),(1156,37783433354955438108090450),(1157,959353042293014660),(1158,833265998501306502),(1159,77380587570808037050065044),(1160,1153061709319864540),(1161,1531274456680013844),(1162,3383679),(1163,3137917),(1164,3121521),(1165,37783433377478385121067088),(1166,1603349094557589540),(1167,140204713017564),(1168,8744711522236567945300),(1169,1612349146651205702),(1170,2810197),(1171,3121473),(1172,33854018585810625662386222),(1173,1153061709319733436),(1174,2892119),(1175,3137889),(1176,1724931989905735712),(1177,1544781406935744532),(1178,140200551858348),(1179,17114833112),(1180,3121461),(1181,2941271),(1182,1148519072331514006),(1183,1603336998251692068),(1184,1148519072331612310),(1185,3416405),(1186,2892117),(1187,828760198038405174),(1188,140204578291884),(1189,3514721),(1190,2892097),(1191,1445708813008764960),(1192,3579091732649252093984),(1193,20737146928),(1194,3449173),(1195,123709488251030),(1196,115465033918161135642271766),(1197,1873550777474744352),(1198,563017030878871584),(1199,6494006103054195196039),(1200,1153061709319864508),(1201,1720444884831944759),(1202,1040449722765156487),(1203,3137857),(1204,1148557008301686972),(1205,3219739),(1206,139103053660317),(1207,2629943),(1208,563017030878756896),(1209,837769048171552933),(1210,387322213545590788),(1211,4169401048307872350216),(1212,1720444885033271351),(1213,3023207),(1214,9445872508951536042172),(1215,1607847196626649136),(1216,1855536379099480096),(1217,3320765255823988736044),(1218,83023128215684),(1219,26297162157928486757777430),(1220,959370087072440467),(1221,117110136283270),(1222,824258248953725061),(1223,9445872513898734067869),(1224,175934678630432),(1225,9335025395928627650708),(1226,995415378712182941),(1227,121510330744989),(1228,105015844151461),(1229,3416373),(1230,9445872508949925167261),(1231,2793781),(1232,25692699239112873404039188),(1233,25692699239113973116993556),(1234,1535786853340037188),(1235,30528992889958886600376340),(1236,29319845709414273399390228),(1237,1071983718196240553),(1238,9334881264245931221140),(1239,7010591510958125162646),(1240,4169419053360532946964),(1241,3514709),(1242,17114833080),(1243,138544975421525),(1244,17181352105),(1245,972895730301034646),(1246,1013428125940752519),(1247,3383655),(1248,2941285),(1249,1720444883154198590),(1250,8191322751510926254246),(1251,1711436586065731629),(1252,1531270607113969684),(1253,222105241501740),(1254,38388006967750141026107440),(1255,38387564232372776082063408),(1256,8523224521153614774407),(1257,9445881522747591794845),(1258,8043753310768959438996),(1259,314470623997072400450039939135),(1260,115465033918152339079282710),(1261,279253417023815712),(1262,828762948898160788),(1263,3514697),(1264,1715930838434857028),(1265,4612235508163019161636),(1266,4612235508163019046932),(1267,3449161),(1268,2951794330158475034632),(1269,3579082725450399875080),(1270,4686036011753105244222),(1271,75867068878839691840135316),(1272,4686035995256873697318),(1273,2793801),(1274,12415582260),(1275,945901042652929931547968520241),(1276,3579091732649788833800),(1277,1396185707164614694),(1278,27649359904),(1279,100615448477828),(1280,194072191909980),(1281,571987392601571360),(1282,129757540024420),(1283,120411020517526),(1284,12987016787982039646225),(1285,4169419053361137000486),(1286,2287612460464636952584),(1287,508929300431667232),(1288,1531279404817883156),(1289,628941247698974383220416757902),(1290,1333156202632519718),(1291,1017933926738911410),(1292,1153061709118554337),(1293,1531279404817883218),(1294,3121493),(1295,169330361147412),(1296,567044848352715553701045698645),(1297,17248952444),(1298,3449175),(1299,3137879),(1300,1724930340168548422),(1301,114860497536637747409420373),(1302,1139536614974398628),(1303,62871706505693199774892168),(1304,1153061709319880926),(1305,3137847),(1306,38387896201690914952200230),(1307,9664012297),(1308,3320765255821304053764),(1309,2140029502323630850052),(1310,108210298332287599078989862),(1311,9298240002969432588484),(1312,8191210155471317213334),(1313,119311373705301),(1314,139100905971886),(1315,229256563998812),(1316,4612235510913610022941),(1317,7748786679091591283086777245089855),(1318,1396198901773951014),(1319,3449129),(1320,1661854653530554376),(1321,1396149973036736550),(1322,959382182504931349),(1323,945824577910313307724025806892),(1324,14020088513049064480837),(1325,9408924968811891458255),(1326,231452566929476),(1327,3579082725450534387744),(1328,846777897297813668),(1329,1477242806694625288),(1330,3547445),(1331,8449437548707872874653),(1332,100617461989524),(1333,562996686222671901),(1334,140751918506168),(1335,1477242806694625348),(1336,4612235508165166907412),(1337,37783433354950489835978772),(1338,1603349094557589572),(1339,176480005750876),(1340,208915598639187),(1341,1878069770264944708),(1342,3023201),(1343,34156139337732942207516704),(1344,34155881083315910609518624),(1345,1477236208819634246),(1346,141295700902000),(1347,1148538865957093533),(1348,29319587432472643843104788),(1349,34155733486841473364394004),(1350,3984951637365066612804),(1351,10920981453922841731110),(1352,1932099771184054342),(1353,31133566403654604560826376),(1354,37783433323421443952320532),(1355,92370050818182),(1356,828761849185280148),(1357,71333560125763489279221905),(1358,1481731012152557588),(1359,1878051627853185044),(1360,103366375415972),(1361,9224227824150620070045),(1362,104465887043734),(1363,1139536614974136484),(1364,1720444882952634419),(1365,27917680672),(1366,2810165),(1367,12987079838376353505309),(1368,846811137941312940441556729943),(1369,1873559573903409184),(1370,113263389155483),(1371,27808430166958259168346132),(1372,1153061709319880894),(1373,12618144956902162473030),(1374,1067457028019355804),(1375,1396146124611698710),(1376,972894631594008597),(1377,1540278906014556182),(1378,572025878327255072),(1379,10920927384338228887560),(1380,62870636653085369849487502),(1381,208915598639155),(1382,8449599696438547423365),(1383,1126024165952250003),(1384,7748434238013413949587),(1385,117110270566547),(1386,1153038616421261446),(1387,169333045501972),(1388,1445708812874547232),(1389,34155733495849772264980502),(1390,1855538577518755910),(1391,1711436586065731685),(1392,1139543212849496240),(1393,8117553784115428565140),(1394,14020088513050473963612),(1395,1013431976379195542),(1396,436899744141541393),(1397,1544788004811014224),(1398,1441214007326539793),(1399,175924612169745),(1400,42540427933789595742189732397735125202),(1401,14093884498192760496183),(1402,4612172462718655832146),(1403,17249067104),(1404,972895731307806868),(1405,127008760733831),(1406,38386863152510234679238678),(1407,3394583760616229994504),(1408,4612235505416387600413),(1409,1153054011731583152),(1410,14430150840),(1411,8523404687681584226503),(1412,945894393560854486646461612094),(1413,1612349146651058246),(1414,15237506057473788264470),(1415,12544348967910376710164),(1416,140752589611192),(1417,7674638264415596716168),(1418,14093884496544566927454),(1419,12544348966810663755796),(1420,3137895),(1421,140752589594808),(1422,16175079608),(1423,127008962560166),(1424,66497856833787026402869393),(1425,3726656681889508229128),(1426,196271215165548),(1427,4612235519711112765476),(1428,8302007728900404797638),(1429,1013430327178879174),(1430,13135613059885548470292),(1431,3468402264857574031380),(1432,8412562077158187901096),(1433,1153061709118447806),(1434,4686035991410394767380),(1435,33249260460539738727956502),(1436,77380144799411771631329440),(1437,896317493198864519),(1438,42540407589477549259031706479166587036),(1439,1144046262788087982),(1440,38387490413869084560539692),(1441,1860043277261791270),(1442,188570942341128),(1443,1071983720276615343),(1444,8781474434586324025489),(1445,34156213174254881468710950),(1446,69521019982603231002017926),(1447,1855545176266244144),(1448,3800443658184345960468),(1449,1607847196761096240),(1450,1612356293946564678),(1451,1914089222039158820),(1452,37783433323428591448727593),(1453,9445746394417134698656),(1454,77380144799408473029337248),(1455,77379554463061318959366301),(1456,1040455766186188839),(1457,37783433323425291303231529),(1458,828762948695810071),(1459,127008760193063),(1460,8523251547150365376687),(1461,108211478892374322535776263),(1462,1603389776018030628),(1463,846777897163235461),(1464,819750800968704151),(1465,9445872513900143747260),(1466,8855473099851636269140),(1467,855771900198109279),(1468,38388006967746292735410224),(1469,37783433377477284535599152),(1470,1153061708313157822),(1471,1022420481855627428),(1472,1022418282630906004),(1473,38388006967749041380261936),(1474,1477224662806372369),(1475,8523224525002509566087),(1476,1612349146651090982),(1477,8191210148874247389329),(1478,7674638256168252801159),(1479,1135011021691650204),(1480,8449437547608159715461),(1481,1076461478293684399),(1482,77380661434325732129390767),(1483,828762948898250902),(1484,4685968442362444513312),(1485,76473819184913246393303190),(1486,1612349146651205670),(1487,3136315826187538694152),(1488,828762946816958503),(1489,13577375657532561612848),(1490,131951059410985),(1491,8191183131675536392342),(1492,1720444882952609847),(1493,1612345298226176038),(1494,1080961229026295973),(1495,208915733127260),(1496,38387564200843730533793814),(1497,9408979013654204031144),(1498,954848892909928583),(1499,116558702747783),(1500,104465887043719),(1501,38387453520385336395939878),(1502,16107307089),(1503,1139534415213011092),(1504,12544348966810663952413),(1505,130857387729094),(1506,4686036006804833083428),(1507,1720444885033402430),(1508,9445881516150320775340),(1509,93701196901639459355156502),(1510,238057085599776),(1511,1130533264211607716),(1512,1153061707238981804),(1513,125355601207437),(1514,9445872506201682968733),(1515,1153061709319880919),(1516,846777897163571333),(1517,4612194980717127868448),(1518,15385147566807594008612),(1519,3136320334185749331972),(1520,1477242806694608904),(1521,7221379674953011468425913254453316),(1522,1080994217999302821),(1523,1878047778421514260),(1524,31131979875570177766735876),(1525,1153061709319749822),(1526,633901773084911518939671339176),(1527,1333157302144147492),(1528,1837530776884428881),(1529,1139540462862303411),(1530,1130522268155822230),(1531,13208364209366676987945),(1532,1148517422460141725),(1533,1153061709117513823),(1534,1069618581506742375796047216672),(1535,175929444081696),(1536,118209647976595),(1537,37480722248671019093557292),(1538,38388006895683750760792096),(1539,1396149973036482579),(1540,1531277205727518788),(1541,12987079838376621506589),(1542,1612356293946564646),(1543,1153061709319692478),(1544,1148540514956067020),(1545,1080995314088083621),(1546,1153060607593251003),(1547,1026918033095172228),(1548,9445872501803636400285),(1549,13208332681418425950249),(1550,8117540287063797440669),(1551,9335025395928627847325),(1552,1153061709319610556),(1553,13208440776058035019846),(1554,29058531360),(1555,1396183508611162150),(1556,11437229051169969717255),(1557,53199119357155448965890183),(1558,1711437685778686053),(1559,564567156693471044646867304605),(1560,208915598639163),(1561,14429642884),(1562,37480832969667857997201457),(1563,13134568224769045602309),(1564,1148557009375576286),(1565,1148557008301703351),(1566,108210298300744259745538086),(1567,118209782145156),(1568,1878069770868924493),(1569,1612345298024325127),(1570,1612345298024915023),(1571,140204712845487),(1572,1396170314471628822),(1573,1135029716073300092),(1574,1603340847884836932),(1575,77380587498732848476881044),(1576,200664764760108),(1577,945824576877196547209141010476),(1578,13134536697925876686916),(1579,1612345298225651719),(1580,881490688558824548731148017732),(1581,115465402853049207104331808),(1582,1711436586065633325),(1583,175930383753248),(1584,1004420926618452022),(1585,1477234009393643528),(1586,108312969494662),(1587,10920657160112907026437),(1588,1126026915805282482),(1589,968378385771675814),(1590,972895727079120967),(1591,1603372184301772868),(1592,14093884496543492988990),(1593,210015244632123),(1594,623989487689483388551901184148),(1595,1148557009375445173),(1596,8892262985418631422092),(1597,1085494518219399313),(1598,1148557009375428796),(1599,33853944789827131569438764),(1600,222105241526313),(1601,1085494518957400239),(1602,572024229194088480),(1603,1531274456948449348),(1604,1932097572630560800),(1605,31133566412661804285370376),(1606,1477236207812411397),(1607,1531339877957410884),(1608,1720506457818873950),(1609,886432171481282684980134993958),(1610,77380587593332082769182908),(1611,8412688192243149996164),(1612,1026939476591943827),(1613,623994625845600194305648066696),(1614,9445881516151394664593),(1615,1085494517078286505),(1616,107606942186586264648056868),(1617,4686035998008270356512),(1618,1148550411634589793),(1619,2941239),(1620,9445881516150320652460),(1621,77380661380303427724550301),(1622,1824027674583752780),(1623,1783495277937418316),(1624,1878047779361161236),(1625,1004420928631717972),(1626,120960709206164),(1627,140203907539157),(1628,436900847075852320),(1629,1139543210634682525),(1630,1148536114828992690),(1631,140204713017532),(1632,126039925673816749930881092),(1633,13577366650332836921392),(1634,1080987069898653895),(1635,1130504673687797908),(1636,14462706768234515324934),(1637,999917328869679127),(1638,8523395679381877997718),(1639,1153061708312854651),(1640,126035128889805808591347780),(1641,1878060425020194884),(1642,4624854909797813294788254985568404),(1643,72845455265533976401526924),(1644,279253416822571030),(1645,1711436585126035547),(1646,563012082002665504),(1647,25568870432),(1648,8523413684433464918150),(1649,1589821251701473300),(1650,226503556464672),(1651,38387195049768031000723464),(1652,1589821251701587988),(1653,1080995317645164735),(1654,77380661434356521609445582),(1655,8523395679932774531204),(1656,1720444885033402462),(1657,68916557090809215412502669),(1658,9408974517204422500559),(1659,9445881522748665798861),(1660,7674638264415596716172),(1661,8892267488468502978700),(1662,1153061709118578863),(1663,1040432681274720431),(1664,7859141737249454276765),(1665,17114734808),(1666,12987985061900917964832),(1667,1603350193599430733),(1668,132503634845865),(1669,130307430326404),(1670,812187196989031197201966596102),(1671,1607835650211070020),(1672,569507430690105025281710424198),(1673,1396172513025081391),(1674,11437445226701466550279),(1675,1612345298024800335),(1676,14462814868921438027822),(1677,7010591510958326538409),(1678,1148538315999994054),(1679,881501563282706316697627066372),(1680,7708202091532975303930775780163622),(1681,1071983720075419774),(1682,140203706343650),(1683,131407076188294),(1684,1585320401456857105),(1685,828762947890700311),(1686,38388006967749042118557776),(1687,139103322177720),(1688,140202833805496),(1689,9445872513900143747292),(1690,38387564200847579160395838),(1691,1914091971422060592),(1692,31133418946813199999303688),(1693,1540298698834763798),(1694,4612194980717195395140),(1695,29319919527919614859411478),(1696,210565000568924),(1697,4686035998008270110749),(1698,131404995559591),(1699,1860043277261791314),(1700,69521204589670402033369222),(1701,8486475169637499846790),(1702,1035946675980648595),(1703,1612350795918622799),(1704,14093884491596093440062),(1705,34156213124709237045723168),(1706,30528956027997586645581844),(1707,37178048044889095121666070),(1708,68915560935102388437680260),(1709,62870636653085369849487496),(1710,68623971428218807656865558221071826988),(1711,1661888742552027174),(1712,1085493419445756077),(1713,130857387704417),(1714,129757876101284),(1715,17114734776),(1716,129757876101316),(1717,127008962543725),(1718,6457112614906776092808),(1719,100615448576132),(1720,12282159236),(1721,972895731307823254),(1722,1040457421293019271),(1723,16980517048),(1724,69520245219352135872135336),(1725,130857387728993),(1726,37480832969667857997201445),(1727,33249260510085932839911446),(1728,1544791303614152742),(1729,8265136760400524206236),(1730,3800484189481279455252),(1731,226504764604424),(1732,9445872506202488479932),(1733,1616862093402554430),(1734,32644723813297375276466196),(1735,38387564200843730735120406),(1736,8449437547608159789189),(1737,7969961830873688367239),(1738,828762948696850567),(1739,1603340847884836900),(1740,169328482099220),(1741,990910679573217413),(1742,544758000333941088814342766726),(1743,12655038445049581330454),(1744,945901049773382152848982024254),(1745,127008961847393),(1746,3136315825087020679188),(1747,9445881516150320775343),(1748,77380661294717441678770326),(1749,77077913344508114605703313),(1750,76473450434700800018350225),(1751,9445881521099398504670),(1752,9445881516150522241214),(1753,8191295734861366821014),(1754,1387155418031472669),(1755,1067452079008948356),(1756,9445872502353392214173),(1757,1153061708313141438),(1758,1153061708514320574),(1759,9335178530960543547549),(1760,238047824592916),(1761,140204713058479),(1762,140204712927407),(1763,77379554490087314904318097),(1764,2924853),(1765,972895731106570390),(1766,122060220833942),(1767,4501446951832146821140),(1768,140204712902846),(1769,972894631594926228),(1770,30528992813381748808515604),(1771,9408879927867479834831),(1772,1148536116775346326),(1773,279253416822439958),(1774,1612420065151172678),(1775,1441185968370745361),(1776,1720444884832075831),(1777,17114603736),(1778,9445881507353825247377),(1779,999917878962176135),(1780,999917878962151559),(1781,122060220833927),(1782,76775645023140106882039943),(1783,16175079640),(1784,16175079639),(1785,1139543212245663908),(1786,972895731106242695),(1787,1607847196761096272),(1788,34156213174253781957345348),(1789,9445746397716005191837),(1790,1396185707164639254),(1791,140204578816231),(1792,8707894651363075236021),(1793,9445746396616225063119),(1794,77380661420845722727334094),(1795,1950128461331185702),(1796,1616862088905768998),(1797,1130525566757953671),(1798,15385134050509878386741),(1799,77380661308244735987212496),(1800,990910679572709523),(1801,77380144857966262831538351),(1802,138554573168781),(1803,127008962543780),(1804,188569801342996),(1805,9445872495206566863053),(1806,8302034751047790600349),(1807,202317723713553),(1808,1135039063399170237),(1809,999919528296767623),(1810,2695489),(1811,1657386792661942313),(1812,77682818994189795419660457),(1813,38387453493361538668937248),(1814,72845344589573134576918664),(1815,129757741613093),(1816,175928370511901),(1817,69521425955105635693084806),(1818,1062976521021857961),(1819,226505905389597),(1820,824256599484973119),(1821,1333157302144147464),(1822,999919528296767638),(1823,8449626707038980866180),(1824,8523224525001905701000),(1825,238051851051040),(1826,1148518522240155798),(1827,21476401200),(1828,1148557009375502556),(1829,140204712853688),(1830,126035018141776923609833493),(1831,126457663250599),(1832,1333088032106094600),(1833,9335065929974743187652),(1834,8523224525002509721750),(1835,93094298701837402898866196),(1836,810740302977540228),(1837,846777347407683732),(1838,1031424932129874068),(1839,8449626718586067517589),(1840,9408924944619749482641),(1841,4686035998005652791334),(1842,633901773564598946092073427101),(1843,8892371076208741654664),(1844,12101379401713528922149),(1845,886464203846024866999950450725),(1846,1837528577726980174),(1847,1148550411634393254),(1848,17181712597),(1849,8707894651362471149736),(1850,71335072983966311997833381),(1851,9335137994716076212392),(1852,886453927976544622506294968326),(1853,1040457421293019305),(1854,959367338091905181),(1855,1842018980395655174),(1856,1878069770600489028),(1857,9445881522748464226476),(1858,9445872513898734149806),(1859,57128534157826009028796549),(1860,779215655408902277),(1861,421966752096624259329823143097241952206852),(1862,15385147558008279416877),(1863,131957436235919),(1864,1603336999258464292),(1865,3800484194429417340950),(1866,4612235510914549547037),(1867,950360688592978068),(1868,1139536614974202029),(1869,1148557009375518910),(1870,4686022490505305563183),(1871,1657386792662081584),(1872,130306356584580),(1873,130306356584585),(1874,77077802650529023699435670),(1875,1130525566757953686),(1876,140202833797304),(1877,17114603704),(1878,14093884498193632993367),(1879,12987070831176628568093),(1880,12544348973408069525524),(1881,1585320401322639377),(1882,131406002446470),(1883,8523413693230698774662),(1884,140203907670242),(1885,14497013929),(1886,9445872513899069669533),(1887,8707903660213745164501),(1888,1130524467044843668),(1889,140204712583263),(1890,1337625720956575782),(1891,9445881507354093748384),(1892,9445746396616225054880),(1893,15385156568508619440178),(1894,7748752081750438496603893685411872),(1895,1657386791521067056),(1896,129757876101189),(1897,116561924366501),(1898,1153054011596595249),(1899,13245334269153927553118),(1900,140204712763580),(1901,1837521980522930254),(1902,13134545706772720951337),(1903,8458606640825314068308624958464037),(1904,1148557009174143198),(1905,17181368489),(1906,187470289600532),(1907,5192923331761277002917761473871892),(1908,564568668108900889777277214868),(1909,3800484193329906098217),(1910,1153060606586691772),(1911,140751985369269),(1912,121510263562405),(1913,8707894651365222940869),(1914,29319882602901320300142598),(1915,4612100396325772959764),(1916,4612194980717128286240),(1917,1612349146651181143),(1918,1612349146651205719),(1919,9445872508950931742893),(1920,1139534415615705294),(1921,139103322218702),(1922,10846928735012546469897),(1923,1540287703248683030),(1924,1603343596529541197),(1925,31133566489222998084861974),(1926,999919528229519510),(1927,1396146123604934675),(1928,1396163716931960851),(1929,15385147574503235821645),(1930,13503584176538181550119),(1931,12619050174929571536904),(1932,1148544911861473446),(1933,114861087508182335874703396),(1934,140204713033950),(1935,37782510954693660796125206),(1936,26296165952668867930267652),(1937,77380144799411770892746909),(1938,1657386790648406055),(1939,7464233777429770628539699872514124),(1940,314473646385412920766806753312),(1941,93702007797182400056147986),(1942,999917878961578119),(1943,1720444884026613847),(1944,8302034716959037333646),(1945,38386900045993434027507756),(1946,25568985136),(1947,123709689569425),(1948,1022438075987951764),(1949,1585320401457225760),(1950,16980517080),(1951,1153054011597127761),(1952,29319771904421380357472300),(1953,14564368470),(1954,1603340847750594637),(1955,1157541660789178452),(1956,139104395649193),(1957,30829305680793252013326340),(1958,972870438713999388),(1959,1612345298024448007),(1960,14563328084),(1961,8781690611767021191318),(1962,1071983720276615337),(1963,628946386445504106124769886382),(1964,145686498689028),(1965,762601289300864691053749485574),(1966,1153060054414360630),(1967,14093884489945752133694),(1968,139103322169528),(1969,38387564232374426289029168),(1970,1819630175009447968),(1971,1477228511902687300),(1972,1477234009930588228),(1973,11363649242107862130708),(1974,828759099802173573),(1975,562997787881807901),(1976,8781690619463803961513),(1977,67103352950438941372235908),(1978,1540282755446358095),(1979,30226798337552225449451541),(1980,103915929854108),(1981,846777347407683748),(1982,1040455773166313607),(1983,1918587497101152796676),(1984,1783478785128718412),(1985,9408965508355497320620),(1986,27203967239140392348729348),(1987,130857387704359),(1988,117661570228361),(1989,11437445230550093045801),(1990,14093884498193834369086),(1991,8486502191785355944142),(1992,309519165997544756920166334510),(1993,1612349146651090995),(1994,1616848897383784530),(1995,1477237308465479748),(1996,116561924366485),(1997,13577366650333441073200),(1998,129757741858853),(1999,15385134050510213890067),(2000,12617996332616565317651),(2001,9445818464107209957521),(2002,1013429226996031622),(2003,9335065929974877429893),(2004,67103352950426848959185046),(2005,13577375657532226019376),(2006,15237582618667923464254),(2007,11843381709105365966910),(2008,38388006922700398239588400),(2009,179771359150084),(2010,13134545706773861802025),(2011,161082346160172),(2012,1153061709118447799),(2013,130881457447797740938911782),(2014,25691666153874256637771780),(2015,279808000370424894123485380652),(2016,33249260523574189116170278),(2017,15237506057474727665705),(2018,1860047126156558423),(2019,4612194980716792684626),(2020,4686036006804967055413),(2021,2576175538225075449395465706487852),(2022,13209409048328652177495),(2023,4686036005155699957847),(2024,12987079847173117673559),(2025,1616862093603905637),(2026,1396214294936739878),(2027,1481746407194632240),(2028,34156176249234388490338350),(2029,314473646385412919117069566022),(2030,1896075923175522391),(2031,4686022496006085263447),(2032,1387164214124494889),(2033,4612235519711112577072),(2034,25703202864),(2035,4686036006804967112752),(2036,126457663250575),(2037,569519521424225365397653946518),(2038,1531279404348096532),(2039,169328750534692),(2040,1396149973305188390),(2041,14093884496543895789647),(2042,1531292598890307652),(2043,1531292599561445461),(2044,1540300898462031959),(2045,7261357683376656186071449692422148),(2046,1333121018059104264),(2047,13134536697925339521029),(2048,1783495277803135052),(2049,855785096552529959),(2050,1585329197751713884),(2051,1657386792527724585),(2052,1787976886391980036),(2053,208915598770235),(2054,855784546662424726),(2055,117661570228375),(2056,14093884498193834369118),(2057,175929444253741),(2058,1657386792661942317),(2059,12986944723789992796192),(2060,162181857787948),(2061,21476401184),(2062,1013431976379195575),(2063,222109872152620),(2064,4685909896117984157740),(2065,13208440776058034765862),(2066,945894393560868001294238400574),(2067,115465624213973144219205694),(2068,116561924366483),(2069,1612380483202375750),(2070,886422498893990032041250185286),(2071,115465624213973144219402278),(2072,1477224662940590097),(2073,309514329703929954547395837996),(2074,15237474527328594223145),(2075,1585335794821341216),(2076,27203708975712865108738092),(2077,14647106637931078631428),(2078,1783460090746355756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753252,get4 s2753252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a5b5c1a716d5 0x1ca281fc22b045e 0xd92001cf2b0006 0xa2456847298046) (w 0x286c1a8893ea083 0x377e0ae8dde927f 0x250c6da86510159 0x33437b40ad94ca)) (q (w 0x41160b689caa087 0xf4c31650478f4e 0x14cc61d504987ba 0x412e07580789877) (w 0x71a826c6dd17d5 0x413e0a980470476 0x31561ab8c550899 0x147423b83d919e1))) (q (q (w 0x1dec3ed84e2a0a3 0x414e1d084e28fb7 0x250c82ac4291fd9 0x416627d812ca0af) (w 0x416e03c8ff70745 0x8940d6505d86e2 0x75a82fc1d703b6 0x135c1d15061807a)) (q (w 0x41961a583a2a0c7 0xa6a833c25b0c5d 0x5d414d506982e2 0x21dc36e89d2a0d7) (w 0x219c437887910c6 0x184c19c8ab893a7 0x41be29283aaa0db 0x41c61a9836b1471)))) (q (q (q (w 0x2e868178ba11aa1 0x31ba839c1c10b71 0x31be3568c4f0b7e 0x32426384d91471) (w 0x319e0078c66a0eb 0x41de007801703b5 0x189a82fc74120bd 0xa6a1e8c3d107b2)) (q (w 0x3347de507982d6 0x41ee33b83a29f7b 0x41f635d86b907b2 0x20ba83fc20903b5) (w 0xd2c8388f770cee 0x3dde062842906a2 0x15fa840c5f90d75 0x14282dc07920b6))) (q (q (w 0x18145e150838102 0x1f641b58756a10b 0x1eaa843c3b309c6 0x414a844c4d7098a) (w 0x2840805053873a 0x423623b803b2117 0x6b22d1c5a30c4d 0xdac1b783a30e8e)) (q (w 0x4196832844ca11f 0x1ea848c2b7067d 0xfdc8185093800a 0x42560198398a063) (w 0x425e1a5837120e1 0x75a830c03720c1 0x418423d80390066 0x42661da862ea0c3))))) (q (q (q (q (w 0x3962767cecf0fb5 0x12947674e59804a 0x42641d14ecfa092 0x29946cc509997e2) (w 0x4276074847aa137 0x6847c586b30b55 0xdc402b8396a13f 0x428e0d085aaa143)) (q (w 0x41d2852c6550b29 0x184c77050758186 0x301e0748c06a14f 0x64a854c00f0735) (w 0x33f45e850ab8bc6 0x42be1e98390a15b 0x3d92858c1150681 0x8340be50b38f4e))) (q (q (w 0x42d619089ca82fb 0x76285bc9431435 0x18245a450b98066 0x411285dc1bd04c6) (w 0x13ac1d550bd8dfa 0x42be1eb90aea17f 0x165a860c9251e0d 0x3d6a861c1830bb2)) (q (w 0x17642ce50c59d1a 0x31143f050c78306 0x18a2254c6470952 0xce46d34c45904e) (w 0x21c2865ca452193 0x310c73c50cd9436 0x433e036802e9cf3 0xcfa868c64b0525)))) (q (q (q (w 0x434e1498f5b040e 0x236286ad0d10d21 0x3c40d7800b0606 0xcdc4a082d701ee) (w 0x3a1286bc8870502 0x2fac30986111e02 0x3c0636e867b1dc2 0x4366075837108f5)) (q (w 0x36a286dc57d0b1d 0x32c4334da98672 0x96c02f50dd90c6 0x43862f786d4a1bf) (w 0x24aa871cda917a1 0x432c63e50e58d32 0x17042c84c7d8db6 0x439e0c38e16a197))) (q (q (w 0x4372874c0e71281 0x20c04a50eb82c6 0x439636e90e4a1db 0x1cc877c10b0405) (w 0x43c634c812d0252 0x3d6a39cc73902f5 0x61c7bd50f3818a 0xccc1968202a1eb)) (q (w 0x43e61f686cea1ef 0x1427bdc17f1ef5 0x2822028c1b1010e 0x8543564a0982ba) (w 0x43f652286a8a1f7 0xa4a87fc20b10c5 0xc84529510182ea 0x18f2881c6031e2a)))))) (q (q (q (q (q (w 0x57a882c60504ce 0x133c44451079c3e 0x442e2fa862ca213 0x1fea886c2811ca9) (w 0x8ac0d54d479a8e 0x26ba887cf11180e 0x41924d7ca4521ee 0x324061907500f2)) (q (w 0x444611681aaa0cb 0x26ba7c2c3531f09 0x263472d8a991ae2 0xe424d7c28110ee) (w 0xcc1cb4e5b875e 0x44562bf8ecaa227 0x239c4a1857d18a9 0x16ac01c8fbc98ab))) (q (q (w 0x44661068292a22f 0x407c35b8623067d 0x446e338868f138e 0x1ba637484110ae9) (w 0x447687b8a410405 0xcfa816c31b2059 0x17e431442298452 0x33437b9088a23f)) (q (w 0x4486229844d018a 0x21c469985d52149 0x1aea852c87710ea 0x4452888ca532222) (w 0xd4c1a88f8500f2 0x448e48a8de0a22b 0x1fce5e084db0fe5 0x346a41ac2811069)))) (q (q (q (w 0xaac54c830321ee 0x24ec5d54d1b8502 0x3adc2dc51259e0e 0x449e59f85b69d6f) (w 0xba894c93b1e0d 0x18b2895c59d1c2a 0x2fc68d512d94fa 0x20a45dc89fea25f)) (q (w 0xa0453481850d12 0x2fc89789af03aa 0x645f049af90ce 0x2dc005512f801e) (w 0x3dea898c5830cc2 0x3dee19990f70606 0x10a455784cf19d1 0x26fc4248d20955f))) (q (q (w 0x2cbc3de89b30a1e 0x35ba58bc4db162e 0x34e68d80d301b2 0x34e0698f7b1549) (w 0x16ec3738b070709 0x2a6487b4b078cd6 0x27bc8984b2f8502 0xb5c4f7c1af036e)) (q (w 0xaac0c28b2f1772 0x2cbe1408e5d14d2 0x33a616a8e8721ed 0x220c07391251101) (w 0x22142f88b4a9a37 0x16fc12386390af6 0x167438481f50b32 0x10a459a88831a36))))) (q (q (q (q (w 0x23243758f5c8c73 0x231455788b91b1e 0x6dc5228639110e 0x33a416b8199035e) (w 0xbf40c2801f0056 0x110c59780ab01c6 0x34c14089af0566 0x2c642d5463981ce)) (q (w 0x218a557c5f11f1a 0x21dc2148b2f966a 0x2c45cd86609a37 0x43d4071817f0b06) (w 0x346c52282fd1542 0x18e48868b9703aa 0x34c14089af0886 0x230c6c288c68c73))) (q (q (w 0x2e6c58386669737 0x20d41978a451726 0x10a4238844305ae 0xa0454c82ab1cba) (w 0x39744f78a6902d2 0x29a40c282810556 0xbbc4cc81f2906b 0x20d45dc81b50082)) (q (w 0x20d61408a690556 0x38e0558ce901c5 0x38c4f7c2fd0015 0x38e055828105ae) (w 0x233446384db16a1 0x3aac25148c79112 0x21cc58b84711e9a 0x22e2583c4290886)))) (q (q (q (w 0x23145a884cf1d56 0x29144638b0721ae 0x6bc0cc80e70566 0x20d407182d5036e) (w 0x110c0698639135e 0x18e441a80ab13de 0x2ed2071c9af01a6 0x110c41a80e30156)) (q (w 0x34e31c80d3135e 0x38e1558a451051 0x34c552833710f1 0x1b6449540d38c72) (w 0x34e06988668c73 0x7ca41ac6e71d79 0x80c13388b99f12 0x20741208b3f07da))) (q (q (w 0xa1c32e82dd11fa 0x250c55948c585b6 0x24ae0c18aa6918f 0x3cca069c2e501a5) (w 0x18242db49af84fa 0x2ace20c83aa93df 0xeaa583c15d1d65 0x14c43744b178a62)) (q (w 0x231e4638a1a8dd3 0x23725cdc5390755 0x286a5dac5171b3e 0x4192674c4292182) (w 0xec41c84d1b8a36 0x3bec1ee84a91f0a 0x1a4434a86470ce6 0x18461544a986de))))))) (q (q (q (q (q (q (w 0xf6c1b58d869857 0x2d562f88b549a43 0x3e126c2c5e30405 0x24143484d8781d2) (w 0x29d653a8ae4920b 0x349215ac4cd0569 0x18246b14d8f8c26 0x231e0ad88c69cbb)) (q (w 0x1664743cea10b2d 0x231e26788c69d67 0x162c28787010ff5 0x1a941d285bf1c0a) (w 0x20b2380c6d91072 0x17a465f4ebd8f16 0x343c2c74f4d9db2 0x3d762f785b69a1f))) (q (q (w 0x251450d4f7b8d6e 0x25164a28fd0a0cb 0x24b408d50c19436 0x19c443b492d9fa2) (w 0x21d461188090f5e 0x9d4439836f0afa 0x308c43a50d7855a 0xdbc22987bd137e)) (q (w 0x2fc439842906a2 0x26e421486eb21ae 0x97c0f650d790e2 0x6ac161510d8366) (w 0x5e479081f70646 0x114c39f8747002e 0xf6c4aa90d90746 0x135c262877711da)))) (q (q (q (w 0x212c41f884509b6 0x19c45e28adf120a 0x21d443b83510852 0x21da0bcc2ad04ea) (w 0x26cc4248875185a 0x2fc214835108a6 0x34c0e5886902f2 0x21c486b8b1d0b3e)) (q (w 0xb0e755887882f3 0x24ec77e417982f2 0x101c2e08a8c9277 0x44c6251866aa1af) (w 0x5e6238844302f2 0x3bf41c885ef0f81 0x2f1443a47c186de 0x5e40b488770586))) (q (q (w 0x3c1c51388fe82f3 0x2c740bc8870a267 0x5e622184712262 0x110c89886e70ccd) (w 0x165a0bcc17908e2 0x439c333808f1d46 0x17aa751c1870b02 0x165c10e83c5163a)) (q (w 0x61c5c082b10b32 0x165c0158ea0a26b 0x21547c64ea18b32 0x17c477d8323101a) (w 0x21dc43c887310ea 0x3a842bd8b1d10d2 0x3a8c0c38eab226a 0x26e425186e70886))))) (q (q (q (q (w 0x11c422181790cd6 0x69c25a40d381a6 0x192c35b417986f2 0xc9446d44b5857a) (w 0xac414189729d47 0x44d618189738556 0x3e42615c2651855 0x34c4334f918b8e)) (q (w 0x13ac27d83aa81a7 0x26964d2844ca26f 0x113289ccebd0689 0x104c03d4c5998b2) (w 0x44ee7928f4a80f7 0x4362069c2e701a5 0x24962148a1b124a 0x31263b78c491349))) (q (q (w 0x26cc32388490d19 0x172c1ab844d134a 0x185e30b86d6a27b 0x2d1686c83711689) (w 0x219a89fc365147d 0x32a45e840d381a6 0x203442b8b089953 0x17ec23b87cf03c2)) (q (w 0x26928a0c3750a3a 0xd442be87c10b7e 0x1f0c3d087bd137e 0x26923e0c4291436) (w 0x15ec546514386a2 0x2b844f7836907ee 0x342446a8609193e 0xaf2183c3070d32)))) (q (q (q (w 0x1f3c3bb880d1f26 0x3b7a7c9cf070fa6 0x3c1c3e487cb1286 0x1f262be83510852) (w 0x1ebc22982910b1d 0x4482148c94311ce 0x14744a181e121b2 0xaf457e876f0eea)) (q (w 0x268a76fc2770646 0xe8c37b8e7f02ee 0x451626284d72112 0xdac4bc8a270539) (w 0x3ac8a28a278a3a 0x10a476f514781d2 0xd4421491469dbf 0x8a61928228a28f))) (q (q (w 0xf441b880c520b5 0x209c23d84530b16 0x211c47689550ffe 0x1f240bb883f108a) (w 0x135c1a88b2715be 0x1f2621485c115ea 0x208c23d83d120b9 0x200c47388ed1366)) (q (w 0x162c06280cd0ff6 0x135c3e486471b1a 0x1704214835115ea 0xfec1b58a908f93) (w 0x2bd42c591451006 0x2a462e0842906a2 0x11da593c24d223d 0x1f94799898306ee)))))) (q (q (q (q (q (w 0xdde14a8279164e 0x444a82dc6eb10e9 0x24148a38fbd06e2 0x279c21483510f92) (w 0x21e482ecadf108a 0xddc43c511381a6 0x114c83584c506b2 0x209c8898a73152a)) (q (w 0x211c53288ed12aa 0x2b7c425883f108a 0xd6606985c10852 0x416c1ac867110f1) (w 0x19c482e43598dc2 0x5dc1bb505b81a6 0x2a543b5906b098a 0x23b4413905b0eca))) (q (q (w 0x212c41f884714ca 0x34c214867115be 0x17bc2dd43778b82 0x2a560db88c48ed7) (w 0x21da82dc36f1845 0x3e44347435986b2 0xc9418f851d11ea 0x3c1c8998fdf0f96)) (q (w 0xd64438505d8ce2 0x448401a8b3686b3 0xe441cb83fb0c42 0xdbc34786910896) (w 0x1e843e588f51286 0x18862148f070f9e 0x1b5a889cd4f1f09 0x1e5a88fc1531d1e)))) (q (q (q (w 0x1ebc0f087ab1e0e 0x1dd41a5851d0a36 0xaf476f8afd0ede 0xc8c33882770852) (w 0x20346a791209dbf 0x1f3c32381a71286 0x3c1c31089870f96 0x44ce13b842906de)) (q (w 0x19cc0d3880d2225 0x44cc4c387cf0c8e 0x10a41b78f070c42 0x4312310c0c504ee) (w 0xdac3f051139336 0x23b4899c47b11ba 0xa5426b84c50ec2 0x17a8a4c4290eca))) (q (q (w 0x3c5c1ee87131c3e 0x41c47c286f3053a 0x209c4d9845306a6 0x44ca78bc8ed0f42) (w 0xc8474550718852 0x3a3415e82931862 0x1f2c3bb8a6511ea 0x434a899c2770fa6)) (q (w 0x3e128a5c78b14ca 0x212c8908baf098a 0x3a4513914b0f8e 0x10a41918edf01d6) (w 0x94c824512184ee 0x23b44158f5b053a 0x1e943cd89df14ca 0xe8c1fd836b0722))))) (q (q (q (q (w 0x9dc0e58e7f0896 0x3c5c3b4514d81a6 0x453414a87610ece 0x72c21484d7098a) (w 0x431278bc0d304ee 0x43163e987cb14ca 0x16048a6c1b71d6d 0x3f7c28d905ca29f)) (q (w 0x3dc8a7905d90e6 0x39c338847110ea 0x3b7c434514f8852 0x39c2c280d3229e) (w 0x2874347514f90f2 0x165c1a485bf08a6 0x2a5482e4a1d8b32 0x19c4172847110ea))) (q (q (w 0x1e9c88d505d8852 0x1e2c47a8f1310aa 0x16ac4088809101a 0x147428d8fbd0072) (w 0x21cc2f8836f1fbe 0x34c2388875152a 0x454633882e50566 0x1adc2bd8fdd10a5)) (q (w 0x8140c1901f143a 0x14743d38ba7223a 0x2a5443985f11fbe 0x10a4238887510c6) (w 0x34c3388b0105ca 0x45443b284d7098a 0x157443c905d01a6 0x1bac3708ebb0ada)))) (q (q (q (w 0x72c89088688abb 0x194a50ec0d30b0a 0x3ac8a58e7f0afe 0x21a413b83231f92) (w 0x2e9e3388429018a 0x212c42c87831b41 0x3a414a914b1336 0x19c413b832301d6)) (q (w 0x157450e88789b43 0x1bac3708359229e 0x3da41d1435990ee 0x3a043398e7f0f3a) (w 0x44f41a88905124a 0x15763b28429099a 0x145c5d780b311b9 0x3ef437c40b3899a))) (q (q (w 0x1f5c5d7803b108a 0x1a3a37cc4cd0852 0x23d43d782930b0e 0x451c4824a1d9336) (w 0xb7436388fc9fbb 0x2a0a82ec1b71caa 0xfec1b5913d8f3a 0x2bd43239145143a)) (q (w 0x9dc2148a9106a2 0x2e72548c0eb0b82 0xd446c651459b16 0x451e1ac886e9b1b) (w 0x21d2059c6f90165 0x2cc43c86df1f8e 0x34c26684290566 0x2cc2ae88688167)))))))) (q (q (q (q (q (q (q (w 0x451c43884cd01a6 0x157649d88ce8167 0x261a37ccb3b0015 0x24ee1b88b45006a) (w 0x16a24cfc99f1b69 0x2cc43b514f88ea 0x11c422184a28167 0xd661ac91519d76)) (q (w 0x168a8a9c0e91e2d 0x2fc41d182bf0b8e 0x444c73f876f1046 0x9dc26681cb06f2) (w 0x21622d1c0d3018a 0xc8c57980392296 0x31413b8e63176a 0xafa8aac4cd0eca))) (q (q (w 0x444c58f876f0332 0x44cc23d90d906d2 0x3e028abc2770b0a 0x208c2a786270b8e) (w 0x3ac88986f70fd6 0x168a8abc40722ae 0x44cc23d88dd0a22 0x1d9406680c50852)) (q (w 0x3c7c28a80d3099a 0x212c19e914a8b47 0x3e042e386950c5e 0x1fac41185570a9e) (w 0x168c07591130dee 0x33406282770396 0x101c06984cd0eca 0x9dc2c291568b47)))) (q (q (q (w 0x168c4398d7b0bde 0x31406686df10ea 0x21a48aa876510f2 0x10a41ac9147099a) (w 0x2cc2c280d30396 0x13144c140b390ee 0x31442e7435989ae 0x101c57588ce8b47)) (q (w 0x31461a48d6a95d7 0xdbc46786470f51 0x17c428b87a99fbe 0x3c7e4138e1e9ad7) (w 0x3b7c15e8a1d0edd 0xc8c13b86710852 0x10a47ee9120943b 0xd9276fca1d0ce2))) (q (q (w 0x267c5e04fdd882e 0xcc4520499f84ee 0x2ebc48b8af29483 0x448619982de9783) (w 0x4532899c4170af1 0x2cc771514781ee 0x72c76f8868a29b 0x3b7e43c914d01a6)) (q (w 0x2fc094821b024d 0x1a040868da5215a 0x21c41d5835109d6 0x86e2998f2319ea) (w 0x39fc3d08f670745 0x41c449d83f70f9e 0x135c262844b0aea 0x9dc2a28429097a))))) (q (q (q (q (w 0x21cc1b490849ecf 0x3a2a838cf0708f6 0x1a4c18e8321041a 0x23d415e8bcb0526) (w 0x1f4c3e5877714ca 0x1abc2148f6720e2 0x334062858504ee 0x140118d109797)) (q (w 0x60c2ec8365220a 0x29045e88d09218e 0x2f2c70c4d119b52 0x86c68880e720e2) (w 0x218c79182770886 0x34c7718869133e 0x3b7c29980b30852 0x267c0b188628437))) (q (q (w 0x34c214914d10d2 0x2e9a10dc8770436 0x21e44348a1d06ee 0x2e9e06981cb10ea) (w 0x2e9c50e83771b41 0x72c43a887910d2 0x2a443e4437781a6 0x299442584a88f93)) (q (w 0x3d6c3ce880908ee 0x3c5c1029113218a 0x188407380eb21c6 0x1abc0e5842906de) (w 0x12a606980c504ee 0x165c10f85e5217d 0x34945e886110306 0x12a443985811b1e)))) (q (q (q (w 0x1f24438853302c6 0x151405980bf018a 0x34c4cf886310ea 0x43648a944a98852) (w 0x1d8447683512292 0x12a46d28765052a 0x1abc43a886904ee 0x1514069842906ee)) (q (w 0x86e43b821b229a 0x49a1bbc5331bf5 0x3f4c82d44a9821a 0x1f262668fc68c43) (w 0x11c450ec443091d 0x2ce10d80b31523 0x3cfa10dc4db10c5 0x3db40cb4ba78b7e))) (q (q (w 0x2c6658c8d509797 0xd123b5c3690ed5 0x10a46d24d11a20e 0x2f826d0c27706a2) (w 0x441cb4a9d953a 0x3b7e13b8da49bf7 0x3e1428d86771fbd 0x3e4c07580e91dbe)) (q (w 0xc8c21485f12282 0x24543a091109e2f 0xd4c3b086f311e6 0xc8c13b89a3052e) (w 0x3d9e0ae8aec9e7f 0xe8a838c70d067d 0x3442842ce7f0802 0x1e2c413824d0bf2)))))) (q (q (q (q (q (w 0x28d442c88551e96 0x1bdc39a832312c6 0x1dbc42891109a23 0x1e0486c90d2a15b) (w 0xaf43ba88f303c2 0xc8c13b81cb0852 0x42fe06980c51336 0x1e7e1c8879f0c4d)) (q (w 0x1ebc1db83af0d62 0x3e142bf83a3089a 0x42fc07584751cfe 0x146c28e82770852) (w 0x1ac606980c51286 0x11341db83af0f3d 0x3ac73f8f850746 0x1ac41b785f11f26))) (q (q (w 0xc8c0698429018a 0x1ac64a1851b0a3a 0x114c228834b0fb5 0x10a44a186b10f3f) (w 0x146c28e80b30d12 0xe448428ede8d63 0x301c86c84751f0a 0x1dbc3ce87cb057a)) (q (w 0x10a428e851b0d62 0x1ac619180d304ee 0x3d2c42a88271e49 0x1d0419184ab2222) (w 0x437c3174f938de6 0x1dcc3d088270736 0x11341db83af1f26 0x250c13b91150746)))) (q (q (q (w 0x33437787111cfe 0xdac37f8f92a10b 0x72c214908507f6 0xc8c57e80e901d6) (w 0x19dc85680d3019a 0x3343798d110e82 0x3ac06982770396 0xc8c69a8afd01d2)) (q (w 0x386446e46ff8852 0x421c23d4d1184ee 0x7846da845308a2 0x1dbc3ba899b1286) (w 0x386613b8429057a 0x4216132825f0405 0x113455d84cb20f9 0x1ddc4a181e110b2))) (q (q (w 0x2aee214876f0eea 0x3d9a418c83111b9 0x421e206815d129e 0x18ba7dbcfb702f5) (w 0x261a856c9cb049a 0x28ea1bcc1a706f2 0x16f285fc31d0642 0x32c37f45bd870a)) (q (w 0x28cc7c946ff81a6 0x3b6c5f885f71ebe 0xc8c06981cb097e 0xc7485a4f5f80f2) (w 0x146c1918e18a16b 0x431627e90e49c33 0x2582863c3491b49 0x27bc10149618bc6))))) (q (q (q (q (w 0x43dc16f865d050e 0x4396373886ea1bf 0x17c1cd51058166 0x286c76783af04b6) (w 0x1e8441383a30e22 0x1dcc73f86ef1286 0x10a46fe893b0ede 0x147405986890396)) (q (w 0x33406282770a36 0x34c06586b106a2 0x3b3e36c88789277 0x441e05991050a2e) (w 0x454254ac2e51529 0x444643480b30dce 0x444e3e987771bf9 0x34c888910711ba))) (q (q (w 0x1dbc88a8abaa293 0x101c6b58d211f26 0x17c73f82770852 0x3ac07486ef0e22) (w 0x441488390872292 0x3340e591110646 0x1bc43b74abb81a6 0x1bc61a98f931ebe)) (q (w 0x2cc3728abb10e9 0x34c8888edf1577 0x385c4384d218852 0x5a4690834906a2) (w 0x10a46b588731e7e 0x441c88280d30396 0x44448a480e901d6 0x2aec05986e510ea)))) (q (q (q (w 0x153a55dc0b31d9e 0x1fac03c8f691db6 0x1f0c4a180110f42 0x10a422989a3153a) (w 0x101c68880e901d6 0x268e7a488748023 0x344664f86991929 0xda443a886310e6)) (q (w 0x113423d8f07097a 0x1dbc3ba894303c2 0x21a406584291bfa 0xc3c8494d219346) (w 0x434354808b024e 0x1ba46d683ab0cfa 0x21d443184fd02c6 0x39fc1d183ad10de))) (q (q (w 0x2fc69080e701d6 0x146c28e850f0196 0x2cc55d89a310d2 0x444a690c0d30a2e) (w 0x34847c290d901d6 0x146c28e80c50852 0x34c05989a310d2 0x113420087da9a43)) (q (w 0x36b63de879b0722 0x2aec7afcee310d1 0x277c4158b269f27 0x12ac82d83911e96) (w 0x23cc4df84010b86 0xd4473f8dad0746 0x24ec35880eb08ea 0x1a240e584291f26))))))) (q (q (q (q (q (q (w 0x33406580c50166 0x146c28e851701a6 0x19f441a46b19a42 0x176c43883ab060e) (w 0x39942df821f0baa 0x3b2c3ed430789fa 0xe4458483af0b42 0x203442b84ab089a)) (q (w 0x7843bb89430f42 0xa743e987cb0f9e 0xc1c439836f2282 0x1ba405f86890852) (w 0x21bc0b1887509fa 0x9dc358832310c6 0x2cc55d89a310d2 0x4292183c0d30196))) (q (q (w 0x1a24183834906a2 0x21bc065886309fa 0xc1e06980b31576 0x3d7a3d4c5f10f51) (w 0xc1c3588abb0dfe 0x151455d8a90860f 0x123a183c3070d63 0x3e1476f46ff88e2)) (q (w 0x386407580e90fb7 0x34c214851d0a36 0x24ee18380b30d12 0x1ebc35e85a10955) (w 0x78433b877710ae 0xa743ed87d30f96 0x21a22d0c36f2282 0x1ebe05989a31276)))) (q (q (q (w 0xd4c1a880790afd 0x15fe33b8da51b9e 0x138c00d86ef0fb1 0x36d414b845308a2) (w 0x1f4c3e58a651286 0x1f6c1ce836b053a 0x2cc34484290afe 0x20c407480eb060e)) (q (w 0x1684069832304ee 0xc8c41880eb01d2 0x10a44d1886904ee 0x1ebc059830701a6) (w 0xc44354439d8d62 0xeac10087710cfa 0xe0459f8241009a 0x77c58f85b71d6e))) (q (q (w 0x35a42cc85e30bc2 0x114c2288349097a 0x1604333842908e2 0x12ac5938f4a89c7) (w 0xd943bb8827001a 0x28b43e387c30b7e 0x160427185990b2e 0x5a4437887310e2)) (q (w 0x368407580e91e7e 0x110c49d87a91062 0x2cc14781cb0852 0x187c18386af1576) (w 0xe74069832304ee 0x3a437844e39f26 0x35ac5da801101d6 0x10a42718517080e))))) (q (q (q (q (w 0x34c1ce83070396 0x239c62c40119f26 0x19bc62c43079286 0xa464a188e70522) (w 0x43721cec6990d51 0x21bc6e2886f218a 0x13a474244e3851e 0x19ec5f58f01214e)) (q (w 0x21cc43785330aff 0x32c44445a190f2 0x143c2f78f1c8d63 0x1f2c404829d1dfa) (w 0x10a42be83510522 0x431c2ce429186de 0x14cc5e885e30306 0x138c43788711b8a))) (q (q (w 0x10a42d088790522 0x151450e429184ee 0x2aec7c980110522 0x4623880d30166) (w 0x1552059c54117a1 0x2ca148c62714fa 0x1aa4353896d0bc6 0x358a059c67b0d32)) (q (w 0x141b244e39922 0xde607583788b43 0x23b44df909f08ed 0xd444d046f191e6) (w 0xffc1cd47af82e2 0x1f6e30a83aa8fb3 0xf8c2ba493b8406 0xfcc17c49a387d6)))) (q (q (q (w 0x2c7a50ec61507e2 0x153a509c2431426 0x10245c24abba0ca 0x10a44a284509613) (w 0x1b441f88bea928b 0x10a48604c598cf6 0x143c7ca90a29923 0x19ec3688beb0bde)) (q (w 0x3ad46704d2186de 0x36964cd90689ad7 0x1ebc6d6c64f134d 0xb723d7c17106a2) (w 0x25845e84dc5847a 0x25865f58339148a 0x44726e7ced10899 0x6f45094e1987e2))) (q (q (w 0x284c70c861a9427 0x23bc14e4a13a1ee 0x21c10148ef872e 0x3b2e25683aa9c33) (w 0x3b462ca90ab0b31 0x1e6276fc04b0b71 0x184c2db47999cfe 0x3cfe3f5854e9e03)) (q (w 0x1dcc3a7880d0715 0x2454817438b82e2 0x449c2dc4f93937e 0x17a62f486aa9f2b) (w 0x239c50d84bd18dd 0x3c02817c3511286 0x1912780c20311aa 0x15644b4505b8bb6)))))) (q (q (q (q (q (w 0x419633d8daf12d3 0x80a849c5dd0405 0x84431e509f8662 0x98c58950a38bba) (w 0x437c07b83849627 0x58c0de86e90b76 0x8c431e46e98d32 0x429e30489ef214b)) (q (w 0x3e2a551caa30405 0x18ea1c5c3230716 0x8f48524f8b8c1e 0xd044b38aa8a14b) (w 0x1912855c3231406 0x3bcc6b450c1841e 0x43042cb4ef38b02 0x83c2cb50c19ce6))) (q (q (w 0x9e47fd50c59ce6 0x2d027fdc64f04f6 0x431e35c86b5063e 0x1514882c6e51521) (w 0x24d61988934a20f 0x2a32888c36f0eb9 0x39bc1fb85bf06d2 0x8cc11c8ae10c7a)) (q (w 0x15ec85182ef0406 0x1b9475c86051d36 0xdbc51b83969cdf 0x190c43989df04c6) (w 0x1044641860f1006 0x17741d582030b22 0x195433e867f0b7e 0x13f441a899d0d5a)))) (q (q (q (w 0x11c4221848f21ba 0x1ebc0b883510dca 0x1ba24cec8710852 0x1a6427e84710c12) (w 0xebc20746e9861e 0xe5c1c8905300ba 0x1ba4439836f0f82 0x11c4221848f21ba)) (q (w 0xd44372861f0d12 0x428473f87b90fbe 0xd443ee80cb0f3a 0x267443884290f5e) (w 0x1b941748666875f 0x219c88383af081f 0x165c7768ed2875f 0x1b945b986550b2a))) (q (q (w 0xfcc04b46e98baa 0xd9401380230756 0x84413681690b3a 0x3de431d86451dce) (w 0x13f42b0856521ba 0x11c424784f909d2 0x1b9433285d50852 0x39dc22186e90d3a)) (q (w 0x123e87b815284db 0x199c34ec2b313e9 0x9b417486e50f73 0x219437283af0cce) (w 0x1aa4836869884db 0x195433784e2875f 0x16fc337831889c7 0x418218cc6ad0d52))))) (q (q (q (q (w 0x1f0673f875311da 0x2ae23efc6131d05 0x2d4c6cb499d8c32 0x25c11a826e96a7) (w 0x43dc3bf4235813e 0x1e0c84888dc9da7 0x282c3b0899b11da 0x9dc0b882570526)) (q (w 0x17dc69b87ce9dcf 0x3ef476d8bf108f2 0x12fc28b84291cfe 0x1d2c3e590609a6f) (w 0x112c69b87dd20a7 0x5c477382570852 0x19fc6c24d378a2e 0x178c87b8aa29b0b))) (q (q (w 0x14143524aa38d56 0x35ec43945058bc2 0x39ca848c5ef0be2 0x3112883c6a50caa) (w 0xec46014c458be2 0x381a889ce270c52 0x2eee5dd88590c9e 0x381e2f78e471571)) (q (w 0x112c8508f691de9 0x445602b8f849c8f 0x199c5488c3b05d1 0x36143564c3b90f2) (w 0x3fea6c2c6990d52 0x203483c8db506a6 0x1f2c3e78a6517ce 0x31644ce51278fa6)))) (q (q (q (w 0x193c6da8862933b 0x1ef453289bf1df6 0xc428a4c9130f8e 0x41e44c1514d85de) (w 0x454e53283db22a3 0x299441390792225 0x444e12b87c70f86 0x21c28aac1bd2241)) (q (w 0x3b428abc4290f5e 0xe140028ed186ca 0x441c58f86150bc2 0x36140fe81bd168e) (w 0x45662c0866705d2 0x13f4238844322ae 0xd2485051579522 0xc940b487e70b32))) (q (q (w 0x29943d0833f0536 0x244c3e387c30f16 0x1ebc4388581097a 0x456e43a82570852) (w 0x16dc2da81c10709 0x1c768515d8c36 0x9cc8ae83a90882 0x178c2f08f790622)) (q (w 0xc462c086a50d52 0x43ee2f190fb154d 0x80c2f087db168d 0x19f433f90fb220e) (w 0x199c174915b0622 0x110c8ab88710b02 0x1ebc61d86af08e2 0x444c3cf43118852))))))))) (q (q (q (q (q (q (q (q (w 0x17c43d4851d0a36 0x1ebc344887510e6 0x1e7e2a281130852 0xbc44df902b05bd) (w 0x178c31482031042 0x1a943548e850b7e 0x1ab410a859a8fb7 0x195433f82030bc6)) (q (w 0x6646af459b8fb6 0x19642df82df0c52 0x3de419986a90d5a 0x3c1c1a480e70b36) (w 0x444c893886908a6 0x146c25e88631e2e 0x17c43d491490a3a 0x21d412b887306de))) (q (q (w 0x166e21487af0d12 0x21c23edc2771b69 0x2a44188879f0b36 0xc4661d84290f5e) (w 0x3ef22cdcd371921 0x113446e8f7704ee 0x1fa41b8894311da 0x10a47e8892d0fd6)) (q (w 0xf6c56e479f8a2e 0x6b2496c36b07f6 0x1bf41c687451e4a 0x414c54781db08ee) (w 0x1f743a587cb1046 0x31406684291dce 0x2b761a8817104ae 0x208c19f86b30c59)))) (q (q (q (w 0x15d41fb87dd0f06 0xd4456e850f02c6 0x13f443a825710e2 0x437427e915921ba) (w 0xc4461d84710886 0x2c32359c59f1522 0x20844df86f1222e 0x58c2ba83f71c4e)) (q (w 0xdbc2f887a90a1e 0x21d486e887309fa 0xc4454886b30852 0x298a188c8651876) (w 0x3e1484b86b380ae 0x11342a785150a22 0x250c4f3894b1c8e 0x10a441188251056))) (q (q (w 0x454a378c0c5080e 0x20b4410831f064a 0x21c48488e9f139e 0x12fc28b840704ae) (w 0x10a43d789450996 0x1ebe3738ecf10de 0x1e943cd816b0f81 0x391c2fb8c030746)) (q (w 0x389c31784cb097e 0x1a2421486f10f3e 0x166e2cd840704ae 0x2d3a378c8e9200d) (w 0x1e7e1fd83db0bee 0xda41c68e3b163d 0x289441384771c4e 0x216442988550ea6))))) (q (q (q (q (w 0x21ba3e0c2571e5e 0x3b3c43a87af0b36 0xc4643283110dce 0x1e2c4138e071c4d) (w 0x1b6412b87c70f86 0x9b418888668b37 0x1f2c327830684db 0xd4421488dd1062)) (q (w 0xc463a88be0860f 0x36123a8c00f20ee 0x1d4c83b47af89fa 0xe6c83a87a51efe) (w 0x2d1a418c3511646 0x17cc7df48e98c26 0x2b764a78346928b 0x5ac1494b2382ba))) (q (q (w 0x30ee4a9829a969f 0x2ee05d84b90881 0x24544cd8aa90529 0x12e619f87810f06) (w 0xa1c13980bb0601 0xc8c4a982949a6f 0x90c2de4d8584ee 0x1f2043c089010e)) (q (w 0x14d4786407d804e 0x16f614089028113 0x31da481c49b1f4d 0x12747c74c778a7e) (w 0x38ee172905c9c0f 0x2872723c4db1ded 0x3ac0bc4a1d8c22 0x21e11d808682f3)))) (q (q (q (w 0x423a000c001221d 0xc34381423b86e2 0x36740028d0a9d9f 0x1aac32f846d0b26) (w 0xac428182ab0cb2 0x2c6a2c9c30d01ba 0x36e460c4d9d8dce 0x30ae0b08c2a9833)) (q (w 0x2a8a2bfc6dd0afd 0x7046ca4aa38d32 0x218c0ad8ab69b2b 0xc6c43782570852) (w 0x12f428484ad17d6 0x19ec2218ed90d52 0x41b452244ad8db2 0x340c7379064956f))) (q (q (w 0x2a44438887506a2 0x101c2cd4db98db2 0x12f443889d31422 0xa3c3448113131e) (w 0x166e6dc86d90cf6 0x12b636c8ab70959 0x12b44e9c5330afd 0x25a2256cdb90b36)) (q (w 0x184c251857f148a 0x12b42c086651a4a 0x11c422188790db2 0x35e2256c26d10ca) (w 0xb8c36c8b95066e 0x12b413688790502 0xeac5228ed88aff 0x166e2a085390672)))))) (q (q (q (q (q (w 0x2fdc2f78a311572 0x25a636c87bd137e 0x12f4267898f10c5 0x10a44b48450956f) (w 0x25a633d86d9156e 0x25a4438859b12c1 0x1efc7f6459b8db2 0x166c69047bf8852)) (q (w 0x166e43986d90852 0x21bc4b0c53312c1 0x6843df859b10e2 0x21e436c886910e6) (w 0x9b4256857f10ca 0xc3427e8bec895b 0x17547008b728aff 0x17c45dd8d508b37))) (q (q (w 0x1ba41518d6492d3 0x3f143cd4ab78baa 0x11c42219130972b 0x2f365e687f49777) (w 0x2eee14789f51775 0x21a45dd86e70e11 0x1bfe37286fe9777 0x2a7476d805b00f1)) (q (w 0x424443883511922 0x1e7c07580e9139e 0x145c5da840704ae 0xc8c214886f10ea) (w 0x2fb67ec8d8c953b 0x1004648c05b1471 0x1e841a88a83173e 0x3d8a690cfed0f86)))) (q (q (q (w 0x2fba6d1c5171b46 0x17bc42c85b70ea6 0x19dc3e0816912c6 0x10a41a48f850b32) (w 0x3ac12b879f0b02 0x1f061918afd01d2 0x32425f7cfe50d75 0x113c47784d9098e)) (q (w 0x2fbc2f785b506d2 0x2bf407580e90f82 0x95c3cf85810646 0x301c8308f84889f) (w 0x20843bb875311da 0x3e12263c429105a 0x23cc4768c0721b2 0x401c1c781db0e92))) (q (q (w 0x16642df8169098e 0x95c21483490b2a 0xcfc6588782898f 0x146c0748f8509b3) (w 0x6840bc8d351762 0x2eec8828a9c8f83 0x269c0cd90bc953b 0x191c33c89fb1ffe)) (q (w 0x3e8c51b4bb18c96 0x6646c681d90b7e 0x17bc2da85bb0af6 0x1d4c14e86bd06d2) (w 0x1ef448a88ed0f8e 0x27ea5f7c4291fda 0x36342c8864f039e 0x16c03c83a30762))))) (q (q (q (q (w 0x1ddc1a88b9f0722 0x1f0c40087a10f8e 0x291435341cf9fda 0x363430486550b7e) (w 0x66432785bb0b72 0xda423a82c1057a 0x301c28d851d039e 0x436419187c70eee)) (q (w 0x10a47f687bd11da 0x2b8420e885a839f 0x2fbc2f7824704aa 0x43645d881cf0d7a) (w 0x23b448a8801180e 0x1f1c3de87c30eee 0xc8c21483511fda 0x2adc43841cf8dce))) (q (q (w 0x73e2218d77039e 0x21cc43881a10f7d 0x16465dd8a9d039e 0x16a425e8a9f1011) (w 0x19542bd83491a66 0x165c2ce81a106de 0x175437482a310e6 0x110c0e785911aee)) (q (w 0x73e54e86e71776 0xaf4327827d17d9 0x17e428d8d2108ea 0x43645d886b712c6) (w 0x23b448a8801180e 0x1f1c3de87c30eee 0x95c3cf83511fda 0xc8c214887510e2)))) (q (q (q (w 0x1dc22c8c1cf1776 0x17bc2db85b50472 0x1ebc35683190bc2 0x218c073830d09fa) (w 0x1b9c191844f15fa 0x136218cc2570b02 0x1e7c18c851b098e 0x10a42c0887504ae)) (q (w 0x73c54e8bbb0646 0x1e7c3e043198b22 0x10a443a887304ae 0x2eec0e783190646) (w 0x73e13684ad10ca 0x1aa4356867f2125 0xd942ce43198d32 0x12b61728868889f))) (q (q (w 0x225a0e7c011039d 0x196416f44c79aee 0x16461f6900e89b3 0x1af687b8b8b2239) (w 0x1dc63e38fbb0f79 0x31f23d7cca70b51 0x95c56e47bf8a66 0x133c69f47c1880e)) (q (w 0x10a443c88630a2e 0x218a54ec0bf135a 0x21bc54e8a9f82b6 0xb8c4d681d501ce) (w 0x16c0674a9d817e 0x368c43888c71062 0x21d420382570f3e 0x21cc05080eb0dfe))))))) (q (q (q (q (q (q (w 0x21a48888bb50646 0xa3c214886510f2 0x9b44378443153a 0x450483a46ff839e) (w 0x408a0bcceeb02f2 0x2a42418c36f0342 0x56c3e04a918db2 0x1bfe54886fe953b)) (q (w 0x76a548c3051661 0x2b647b343118622 0x185a55bc15d081a 0x349230bc5410672) (w 0x21c256ec5810c22 0xb5c0cc8873224a 0x39c10190f719fe 0xa040ea8a911532))) (q (q (w 0x73c05f842905c6 0x3ba46274a9184da 0x2cc637384fd061a 0x3122548ca9110d1) (w 0x1a9c81784bd0b7e 0x429a5c5c3510d52 0x3e1c15d4b9f8d36 0x28744d2864f0af6)) (q (w 0x13e42b285bf0756 0x1aa435384bd09d2 0xeaa4d2c2b30dce 0x13e42b285b7143a) (w 0x200415d8c6f0332 0x286c68787c30c9e 0x40bc3b783510566 0x2ed62ed83aa9763)))) (q (q (q (w 0x12f483a86ad079e 0x19f415781691762 0x1dbc4d286550cb2 0xd444318665205e) (w 0x2fc59886e710e2 0x9f48228d0e934b 0x39a4687427d8c9e 0x27bc2dd857b06d2)) (q (w 0x1e8413e82bb0332 0x286c3e387c30eee 0x9f6304822306a2 0x28dc20e81651625) (w 0xdac28e88ef00a6 0x2694522827d20ea 0x10a407380eb0dfa 0x32443883510646))) (q (q (w 0x2fc59888630186 0xb045b3847a91df 0x2e2c3b787cb0caa 0x9f24d2c429205e) (w 0x9f621489250dfa 0x2e7a492c0571689 0x41d428e83070caa 0x2694522827d124a)) (q (w 0xd4406480c311de 0xc8c214887110c6 0x9f605f8b310dce 0xcfc83a90b70f05) (w 0xd4412b8925125a 0x9f4438886310ea 0x2fc59883230852 0x5e4439427d90ca))))) (q (q (q (q (w 0x219413e887110c6 0x2cc454888790646 0x1bfc0e780bf0852 0x1c24434417984da) (w 0x1ec2ba427d8dce 0xeac0b18531025a 0x1ab40c681910bc2 0x13f418684f1189e)) (q (w 0x3e2c1d5407b8dce 0x34cc27484f90ac2 0xa8c2cb86550cca 0x17543748d77148a) (w 0x21c0a643078dce 0x15642b282030222 0x313c141828509d2 0xa72088c6e7055e))) (q (q (w 0x2cfc120824316ee 0x2c7c2db816506d2 0x74c0ed8199146e 0x243404c46ad8b02) (w 0x1401180870b6e 0x29142f783f7177a 0x18a4803807d06ca 0x5f42cc8a2d0222)) (q (w 0xa3c23886ad02d2 0x21d412b82b30b0a 0x3a643328443060e 0x1f637386670b02) (w 0x21e2148d1b15f9 0x39c03e883110e5 0x436437e873d010e 0x26fc4a18a4f104e)))) (q (q (q (w 0x1e0c3c2878711da 0x95c19f879f0f02 0x324061830710ea 0x21e4432832310c6) (w 0x10a4221827d00f6 0x9b437f81cf017e 0x1efc380407b82f2 0xd442be836f097a)) (q (w 0x274c43888731dd6 0x258433d842910ca 0x1bfc136807b0dce 0x1f67ec858a80f7) (w 0x1f3c3bb880d1879 0x303447f40878fa6 0x1ee008807a8223 0xf7a0bcc2050eb1))) (q (q (w 0x25ca0bec253049a 0x428c35341cf948a 0x3a6c302832f0bba 0xb62136c67b0db6) (w 0x39d46b2427d8cba 0xc6c35d43078b02 0x16ec32e85ef05be 0x11e41b480e70b72)) (q (w 0x145c47689150236 0x291460a82028d5b 0x399c7c48f708dff 0x1aa2380c2010c12) (w 0x39c6fe47bf8caa 0x1ad462d89d69063 0x1fd442c8f3b11ca 0x42ec18c48ef8c92)))))) (q (q (q (q (q (w 0x266c14d49258a06 0x15541c68ac6925b 0x1d3c4a5811b0332 0x1d9c3b488ed0d5a) (w 0x145c0b8829b0ec2 0xa5c53288ee92e7 0x167c4b98651085e 0x25ce28b81710c3e)) (q (w 0x574431892510b5 0x21bc43c897302b6 0x21ac3728e7104da 0x1ec433886510e2) (w 0x10e4568440f881e 0xa6c0bb87e4924b 0x24b43a54973a0d6 0x1b9c738492d83b6))) (q (q (w 0xd601a81ac934b 0xebe33d86d9075d 0x171480c49d390f2 0x209c5479007006a) (w 0x1d9c18f83250e9e 0x95c0b8829b1876 0x95c0b8892d080e 0x56c431850313a6)) (q (w 0x1ec435859f1362 0xeac33e8838806b 0x55c2bc8ec91c36 0x128437384f51362) (w 0x21d4435803510de 0x1ec433886510e2 0x3afc2514035881e 0x103e79e85d51cee)))) (q (q (q (w 0x39dc2078e711de5 0xeaa207c6e50baa 0x21e241cc4ed09fe 0xc6c28785171ba2) (w 0x284a496c3450aaa 0x138c0738aa303fa 0x11c443c851712b2 0x26944378d7b0bde)) (q (w 0x138e03d886b0a06 0x138c47486d90165 0x24b40ab815b10c6 0x1e2c47689151296) (w 0x18b441688211056 0x35ec12b84070bde 0x2694207886f10ea 0xd4432886910d6))) (q (q (w 0x155201ac07b08e2 0x10e44c944e3a25a 0xa4237499381aa 0x275e1b187cd13a7) (w 0x20de33d88371221 0x43409c8f37012d 0x14c404281528273 0x54c1f2809c9427)) (q (w 0x38ec4624a91810a 0x80a462c1b705ca 0x17bc4ac42338466 0x1fa42dd88ed122a) (w 0x145c3b1855506d2 0x2a8e7428e9a8ec7 0x407a568c6e71dc5 0x6243e64b3184a6))))) (q (q (q (q (w 0x23f45584b458b02 0x1ad418d85ef0b76 0x145c356864911ca 0x3902356c91511da) (w 0x2c16690f70302 0x4e2558c0f701e2 0xd1a09cc06d02c6 0xb7a598c3411662)) (q (w 0x2a5b3c32f050e 0x9e414a4b7781b6 0x216c031800a9717 0x57455880f701e2) (w 0x101c32e876305ae 0x21bc8a3887901ce 0x2b444da8875118a 0x6dc2568f491dc6))) (q (q (w 0xd6238803510d2 0x440a1d7c503075d 0x94c6c24ad1903e 0x1ec4d2886a973f) (w 0x1d6c556811a9763 0x8b42dd8f4b06d2 0x12ac60380eb0332 0xc8c13b859f1bfa)) (q (w 0x266c14a4aad8bde 0x35ec4388aad0ede 0x9dc47286bb0bde 0x2ab60e583230a2e) (w 0x2ab6556909b10b1 0x35dc43a82571b09 0xacc556886505d2 0xd44338bb110de)))) (q (q (q (w 0x184441c8e84955b 0x143c6e88f1d0672 0x1b6433d807b10d6 0xe76281839c9777) (w 0x12f42038aa310e9 0x218c0ad85510aaa 0x1da44a5906d073a 0xa5433d807b10d6)) (q (w 0x2eec36c886704ee 0x2ec44378aad10f2 0x19bc7bd4035806a 0x3e242dd4aa38caa) (w 0x2ec61ae83aa955b 0x1ab25f6c1bd0631 0xd2479c4bef836e 0x213c1ec881a982b))) (q (q (w 0x417a1ecc47d12b2 0x8bc472481b8de6 0xf661ec895908f2 0x25660b8816b1d15) (w 0x2b52462c8c51dc5 0x3ce41f18367000a 0x27bc2ed85d515c2 0x28cc4ec4c3b84c2)) (q (w 0x145c1918dfd1b3e 0x23b448a83d8987b 0x34440d98c3a87b3 0x140c18c86091cca) (w 0x320261dc2e90dca 0x31261a38341063e 0xe724acc27712b1 0x19ec28188370fbe)))))))) (q (q (q (q (q (q (w 0x313e67f90f08fbf 0x3c7261dcc3b1aed 0x31be3088c5b8a82 0xd9c0138023012d) (w 0x10bc84683d898fb 0x342648c8ed0a36 0x1e9a653c6ef0e36 0x3cec2aa8c0b07fa)) (q (w 0x3e82658c15b1662 0x5848784d0f8862 0x218c25e8c4e9a23 0x32c47e8815710b6) (w 0x1fa43b1865d1412 0x2fbc07391470f02 0x11c425688c5036e 0x269443784070a2e))) (q (q (w 0x12b6159807b10d6 0x15c23e803912ed 0x10c423c476386e2 0x1d4223ccca72116) (w 0x30945fe47518032 0x422c23c89d902b6 0x145c47689150ec6 0x1d8e12b8751080e)) (q (w 0x407c02b827b0df9 0x171419f81db0526 0x401c848887102e2 0x1d243b088211c4e) (w 0x95c3a887630f02 0x219443a840700f6 0x21ac4d2886f095a 0xacc43a80bf00f6)))) (q (q (q (w 0x12b601a887910ce 0x1aec0cc876b0235 0x23b448a89fb11ca 0x1d8e191851711e6) (w 0x32c465380192151 0x1d8c3c0879b0fd2 0x145c61e80eb0142 0x2694437840710f2)) (q (w 0x9dc43a807b10d6 0x219c01a84ad10d2 0x3ce43fd8b6c895b 0x2fb464186ad0af6) (w 0x23ba3b5c5030632 0x15c08d81d70ea6 0x32440cc810106e2 0x167c47686ad07b2))) (q (q (w 0x3d02356c2b30a2e 0x3cec192831f049e 0xd041a38c0b0aaa 0x56c35687810fd2) (w 0x1dac43180c70182 0x2194207887102e2 0x145c43384711e92 0xd405f89a510de)) (q (w 0x21ac372861f10f2 0x38da207c4ad00f6 0x218c13b83230ec6 0x12b420788691876) (w 0x21ac4d2886f10ce 0x21e401a80bf00f6 0x12b65d88870881f 0x21d2356ce3110c5))))) (q (q (q (q (w 0x218c0ad87c104da 0x1b6477187df10ca 0x1bdc075884e84db 0xc7419082530eb2) (w 0x1e2c4768341068e 0x56c2aa87f50fd2 0xebc43180c70182 0x219c5dd826d10d2)) (q (w 0x26944378875080e 0x1ec435840f006a 0x1aa47bc8e84875f 0x218c0ad83b9097a) (w 0xebc74d8c3b0636 0x2eec13686d90cf6 0xd405f89a510de 0xd603d886b081e))) (q (q (w 0x9b612b825b10b9 0x2af21d7c33309b1 0xb7c35486a5050e 0x1740ec440f89b2) (w 0x1f7e04080968ed7 0xa6a42ec0eb1851 0x17fa426c7dd109a 0x254c7f045ff87be)) (q (w 0x276600a817a92a7 0x54a504c5d5060d 0x20c548814b096e 0x17741088640896f) (w 0x36f45cd43e587ca 0x33dc33d8e851ba2 0x3f143b045dd9b86 0xeac3058c5a8c83)))) (q (q (q (w 0x33dc2ee84ed1523 0x11b4057828c8bbb 0xce474240af8cc2 0x194408d428d8cf6) (w 0x1fec53288ed1fc2 0x39c7494abd900a 0x2db616b82d90332 0x201e5d58807158d)) (q (w 0x34ca563c4610b29 0x181c2308bb10cfa 0x3cf42ea8d7b1ad2 0xafc32687ae9737) (w 0x13b41d547af930e 0x2fb62ee8878930f 0xa6a5f7ceff21ed 0xf945184bfd9b92))) (q (q (w 0x36ba1f2c60b1d06 0x6845d54c298a4a 0x313e2a090c89877 0x316e0b983550b1d) (w 0x26fc23e8b651755 0x243a5b2c36f11da 0x3f323dac7b5176a 0xc6c870490f8bde)) (q (w 0x2ac0704c91961a 0x346e83686fe9963 0x25f473b86551c01 0x25f62ea8d331aee) (w 0x1aa468586571ca5 0x342e15280df1b12 0x34865d28a3703b5 0x13d43da84111c05)))))) (q (q (q (q (q (w 0x342e27a8d0a8f6b 0x15da37fceff0dfd 0x1cb41974d358a5e 0x36f4627909e9a7f) (w 0xfe426190b2989f 0x56c2aa85511e76 0xffc26985569b13 0x367e12483449b1b)) (q (w 0x1747284da38642 0x1a9405f8ec09b5f 0x3744314da59b4a 0x367e1928d9e9b73) (w 0x329a6e1c2630405 0x19243d44dc99a1e 0x94c85a47a99fbe 0x4b2700c3470682))) (q (q (w 0x3f82617cc2f19e6 0x9444c14cf384f2 0x343c8254e038496 0x17cc1ba89229c37) (w 0x23b476685549c6f 0x33cc7ec4e51922a 0x33ce8038a8f1e4a 0x12da729c3f90aa9)) (q (w 0x17c479744b784c6 0x39a600b8ca69ccf 0x329a737c7a71c01 0x3a481d4e75a25e) (w 0x1de41168d189cef 0xd6a68ccefd1756 0xd6e1cc83910026 0x3a0e1ad878d1f01)))) (q (q (q (w 0x1c4c37984312139 0xe441cc801300be 0x11f25b5c36f16d6 0x36347c08555071a) (w 0x3a6e01a88729d17 0x3afe1df83bb0b29 0x30ec4384ec1883e 0x3b36432886910e6)) (q (w 0x402773c4170755 0x10dc5434ee98862 0x3bce07b82de950f 0x26fc58682b70b55) (w 0x213e73b884e9def 0x2f963558be5055d 0x7ba779c1c11de5 0x56c2404f17846e))) (q (q (w 0x11f462b8ee89e83 0x36943e58809119e 0x1bc46cb4da586de 0x293c4138cf28de3) (w 0x1e0c3c287871336 0x1f041a385150a22 0x2af23e0c257080e 0x30d46124abd86de)) (q (w 0x157426187d30bf6 0x1ea41b7876d0236 0x30d22aec15b0a2e 0x15741e78cb9085e) (w 0x145c3d4455d82b6 0xacc17489b48edb 0x21cc8888878984b 0x3096612886f10ca))))) (q (q (q (q (w 0x24443e08503153d 0x5c420386f10b7e 0x21cc432887110ea 0xeaa3e0c86f0bba) (w 0x13b427f88630aba 0xd346d284bd0a06 0x163c62d85bf0692 0x5c428b8abd1b2e)) (q (w 0x1a2443888790afa 0x157643288730c3e 0x21e4488c76d10e9 0x21bc2ae8873157b) (w 0x2af22aecc250f82 0x15743e0c6d90dca 0x2694433886f10e6 0x154425e8bee8abb))) (q (q (w 0xa045b68b650fd2 0x145c3ae89f510d2 0x21c4431815b17da 0xdbc147886510de) (w 0x24b23aec55d1832 0x2044407878b1296 0x3b34203825702b6 0x219443a886f10c6)) (q (w 0x1d742ae87091832 0x1d743e0886e8ebb 0x1ed441d475d90e6 0x15742508d9d1a16) (w 0x15763ae86e70eba 0x3ff23aec3230571 0x293c08d8c53071a 0x23bc1fc88ed122a)))) (q (q (q (w 0x3cec3c087850f16 0x1d746c48c0b0aaa 0x56c30f86ff0446 0x145c54e438d8a2e) (w 0x17bc28784e28ebb 0x1ed633d86d117d6 0x34423e0cc190069 0x2aa43b1483ba176)) (q (w 0x12f42a887e9122a 0x27d40ad8323071a 0x35dc2cf887110c6 0x145c3728035051e) (w 0x157401a8c1910ca 0x1b945f6886f0dca 0x15545e687b4871b 0x101c12b8bbb02b6))) (q (q (w 0x306443a887910c6 0x31bc41c4763806a 0x1ed441b8d1a8f6b 0xe3401a8763111a) (w 0x218a3b1c86f0aba 0x21943aec8750eba 0x15741c687c10ec6 0xf145f2476390de)) (q (w 0x11bc32b865f1b7e 0x164c1868663183e 0x21e23dac50301ba 0xd43da88650eba) (w 0x2aec6d90aba 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,767548818549701475573201682436),(8,11342110805),(14,7674638256168252850309),(26,139103724535895),(40,7305698876042572267655),(52,127006949040225),(53,1139534965237235890),(60,224851335888900),(61,16979255381),(62,7220817623877866079342034374049838),(67,12654930343813439741990),(68,1148538315932745878),(69,68010157747887788702957702),(71,77682782100701645718757512),(72,107606942218116409841975316),(73,15385071001765033975876),(84,29319919527919614859722784),(86,15976758422209103831069),(87,5071162016309453935514758474547380),(89,9445881522747860172957),(92,100067639189659),(93,117661972979867),(103,1918587496001439842308),(105,92914571714612),(113,57732997103667068974366868),(127,76171182104325592368906373),(128,243207025469734916),(129,1531274456545656883),(135,7748447747163028619411),(136,945894393560868001294238335014),(141,12618144956902162448454),(142,846777896962129972),(144,62870636581021727692275848),(153,8228238735114278961292),(156,68007870329103000978653317),(158,563012082338471968),(188,217714912608302),(190,224857711657009),(197,828761848849604741),(207,143617668984422448746939432964),(212,17531416839961858464342022),(230,96725502829749450922336293),(231,9334881263145949929620),(232,11843025890646184722440),(234,828762948898046100),(238,13134536697924198768681),(240,3514711),(253,216057927548972),(261,99516339626118),(269,85770296336469),(271,8744747577974843482260),(276,1720550988039798831),(281,105015844151468),(282,594274089346039146732810502280),(285,27204041017110589860069415),(287,38388006967749042118574128),(290,7010555477762455486575),(300,508966136084504593),(310,92368641335345),(312,139102919516317),(313,1126024165750956215),(318,1022421581367271574),(326,1153061709319733439),(328,34156213174251582665654304),(334,1540282755446382662),(336,563017030140674077),(346,4686035998007800537143),(348,23689936928),(353,15101001854),(374,15643388447749059264538),(377,1135011022027194523),(380,76774980719648480066453646),(382,103366375415941),(383,124258908332187),(385,103915996954781),(387,8707903660211597377704),(392,34155733378734739530481672),(393,113260906021007),(394,138551150149788),(395,9408969982265559056532),(396,9445872508950931685533),(403,38386715538020300621275180),(405,945882303675396962261567692846),(407,140200551833772),(423,37783433354953239219109968),(428,37782363340203724858834988),(429,99143871148965503710101574),(443,9445881507354093748381),(444,3800421137435417001991),(453,4685936921012873895977),(454,76473450448212697942392919),(462,9445872513898264248477),(465,224306412503116),(471,1130504123529347222),(476,436900847075967008),(480,38387896215219308503482400),(488,1657386792527716423),(492,1022576859977026962898790039556),(493,1860056472676393039),(495,224854020571180),(496,126941269766614630185615374),(498,77380661434357069821485239),(519,5192923322692636696759908521181334),(530,12416524340),(537,27204004159657838140555282),(543,38388006967746290587664416),(546,1724931989905834064),(551,8707894643667500302468),(554,37782916805584029322084372),(572,6936816843473492809313983179833348),(576,279252317310844960),(581,279252317310812180),(583,8191178622027588354190),(596,8117553768722064375948),(597,1396185707164639270),(598,981901830581166180),(600,1860020734655873062),(602,115463853326540416083222550),(603,42207877481547381159018757182532493448),(604,4685896367175616561172),(611,1139511873009221686),(620,1130507972356915350),(623,29017651170518961356374044),(625,34156213124710336557350944),(632,1153060607526084765),(642,9445872513899338244253),(686,636377653606240179798338707543),(703,633901773084934034738583503005),(712,131406002446487),(713,1139527816062607517),(717,633901773896662856317873365173),(720,116561924366471),(721,33853944789819433645621292),(728,127006949040254),(734,959367338091946117),(744,479138676634410564464328488649847199858720),(750,1153061709319905493),(756,626473226597592430477972045996),(767,33854018585804027250196524),(779,140204511453359),(784,4686036006804967432279),(796,140204712886460),(800,1391672764910026839),(809,1945622115810689074),(844,139100905914525),(846,12416639028),(854,175932330221630),(856,9371648620261259255829),(857,12101573072442370629639),(862,67102135271650004267352209),(864,4612172460519632535584),(865,178676679950412),(884,1139543212245549244),(887,213856219611140),(888,34156139364759487774007332),(889,216055242866692),(890,1585329197751697440),(891,218254266122244),(892,7342632904285098229892),(893,213858904293420),(894,222652312633348),(895,9445872508950931742894),(896,596756922297770343573958787241),(897,846777897163399315),(898,1878069770264682516),(899,1544804499364495415),(900,17181368501),(901,1391681010508931092),(902,1445717610041311280),(903,4612235510914550038560),(906,10920927384338698674214),(907,7010591510958058078358),(908,9334881264245931221125),(910,3252501),(912,3318037),(913,3350805),(915,3252503),(916,116561924366473),(917,3350807),(918,1153054011731607725),(919,3318043),(920,3416349),(921,3547421),(923,3350817),(924,14315123785353289572356),(925,3252517),(927,3350821),(929,3252519),(931,3350823),(934,1589797059492626440),(935,3481897),(936,4169401036213244305413),(937,3547433),(938,15237560078127449128986),(939,213861052039244),(940,217707194990636),(941,11363649242107861958661),(945,77380587534781438852661335),(946,563000536660877332),(949,1333091880732508177),(950,572019281996030039),(952,12581143367518601535526),(955,3547447),(956,216060075294796),(957,220458121805900),(959,8523251547150365327510),(965,3547457),(966,3252549),(968,3252551),(971,218259904036963),(972,1472723810951274502),(975,572019280922140720),(976,3481929),(977,2941257),(979,222657145061452),(980,572019281996005463),(981,217709342736460),(982,3318109),(983,31133049903827740552118294),(984,1896082519909613618),(985,3318111),(986,77682819043730490698145949),(987,33853465129440271045066768),(988,17181368372),(989,940903648830014760769889140861),(991,1153060608063275196),(994,77380550699847784177467564),(996,4612194980717128228946),(998,1031448573777313925),(1000,1544804499565822014),(1002,17181630677),(1003,4686035998007800537158),(1004,1477234009259409416),(1005,1387155418165714973),(1006,1878056574514536489),(1007,7674566190327542120583),(1008,4649011904371877331020),(1010,93089243672388033121927172),(1011,11363433065476853497862),(1016,436899746758918176),(1017,37783433354946641343717405),(1019,68915560935102388437680265),(1020,563012082606710825),(1022,77380550699847784177729740),(1023,3449189),(1024,3481957),(1027,31133566489221897969254408),(1029,3449191),(1030,3481959),(1037,6003845798770920023015486570676228),(1038,1040455772025577641),(1043,3481969),(1044,76169374120719644240347284),(1047,1860053722890649650),(1048,1396198906136027189),(1049,38388006882169101574660118),(1050,1139548159779242141),(1051,1153061709319733421),(1052,139103053717710),(1053,626470506182420855094418505873),(1054,9408668240540568223894),(1056,72845455256526777146785932),(1057,1657393389933207569),(1062,8458527442285836392602038306152484),(1063,14648255077280830119940),(1070,11437373169107428777991),(1116,64685132304258521911074982),(1122,1040449173949063318),(1123,4169419077552741957661),(1127,1540287703718486098),(1128,12618036870511105556559),(1129,1878069771338817604),(1130,1040433780048076967),(1131,855785096552554646),(1132,6936804533563372576901),(1133,1720444885033271358),(1134,1540282755446382614),(1135,6383316631413488566420),(1136,114860497212369227316109380),(1137,37783101282034714451288105),(1138,1720444882952806462),(1139,3416421),(1140,1148544913941913775),(1141,9408812373322977894598),(1142,3383639),(1144,3800452665382459850760),(1145,3383607),(1146,3416445),(1147,14020966716625668907040),(1148,169328482099236),(1149,37783433323428041827393568),(1150,130857387319462),(1151,14093884496544566927422),(1152,1153061708313116883),(1153,1139534415213011077),(1154,4612235513113439019090),(1155,68010194893611054185111712),(1156,37783433354955438108090450),(1157,959353042293014660),(1158,833265998501306502),(1159,13209409119247152169047),(1160,1080933736470290519),(1161,1531274456680013844),(1162,3383679),(1163,3137917),(1164,3121521),(1165,37783433377478385121067088),(1166,1603349094557589540),(1167,140204713017564),(1168,8744711522236567945300),(1169,1612349146651205702),(1170,7859114702455671259283),(1171,3121473),(1172,33854018585810625662386222),(1173,1139536614974136489),(1175,3137889),(1176,1724931989905735712),(1177,1544781406935744532),(1178,17114325164),(1179,17114833112),(1180,3121461),(1181,8818584118607547416748),(1182,1148519072331514006),(1183,13135613059886018633764),(1184,1148519072331612310),(1185,3416405),(1186,34156250045217882449068076),(1187,828760198038405174),(1188,140204578291884),(1189,3514721),(1190,2892097),(1191,1445708813008764960),(1192,3579091732649252093984),(1193,3726521555206640369705),(1194,3449173),(1195,123709488251030),(1196,51509349549918677013035279974718914564),(1197,1873550777474744352),(1198,563017030878871584),(1199,6494006103054195196039),(1200,9445881522747860590773),(1201,1720444884831944759),(1202,1040449722765156487),(1203,3137857),(1204,38387564200847577482453030),(1205,3219739),(1206,139103053660317),(1207,2629943),(1208,563017030878756896),(1209,11363649242107593523206),(1210,387322213545590788),(1211,4169401048307872350216),(1212,1720444885033271351),(1213,3023207),(1214,9445872508951536042152),(1215,1607847196626649136),(1216,1855536379099480096),(1217,3320765255823988736044),(1218,83023128215684),(1219,1139532216055480524),(1220,959370087072440467),(1221,117110136283270),(1222,824258248953725061),(1223,9445872513898734067869),(1224,175934678630432),(1225,1139529467276009619),(1226,995415378712182941),(1227,121510330744989),(1228,105015844151461),(1229,3416373),(1230,77380661434356521609183406),(1231,4612068869479382556701),(1232,25692699239112873404039188),(1233,9445746396615621009568),(1234,16980386005),(1235,30528992889958886600376340),(1236,29319845709414273399390228),(1237,1071983718196240553),(1238,9334881264245931221140),(1239,314465485176778209904411656236),(1240,4169419053360532946964),(1241,3514709),(1242,17114833080),(1243,138544975421525),(1244,17181352105),(1245,972895730301034646),(1246,1013428125940752519),(1247,3383655),(1248,2941285),(1249,1720444883154198590),(1250,8191322751510926254246),(1251,1711436586065731629),(1252,1531270607113969684),(1253,222105241501740),(1254,38388006967750141026107440),(1255,38387564232372776082063408),(1256,8523224521153614774407),(1257,8117540287062857785477),(1258,8043753310768959438996),(1259,8449626720235536687237),(1260,10773348923201055662093),(1261,279253417023815712),(1262,828762948898160788),(1263,3514697),(1264,1715930838434857028),(1265,4612235508163019161636),(1266,4612235508163019046932),(1267,3449161),(1268,2951794330158475034632),(1269,3579082725450399875080),(1270,4686036011753105244222),(1271,1085494518957334694),(1272,4686035995256873697318),(1273,2793801),(1274,12415582260),(1275,945901042652929931547968520241),(1276,3579091732649788833800),(1277,1396185707164614694),(1278,27649359904),(1279,100615448477828),(1280,194072191909980),(1281,571987392601571360),(1282,129757540024420),(1283,120411020517526),(1284,76473450461726243993059496),(1285,4169419053361137000486),(1286,2287612460464636952584),(1287,508929300431667232),(1288,1531279404817883156),(1289,8301967182756507205777),(1290,1333156202632519718),(1291,1017933926738911410),(1292,1153061709118554337),(1293,1531279404817883218),(1294,8818584112558756855958),(1295,169330361147412),(1296,567044848352715553701045698645),(1297,17248952444),(1298,3449175),(1299,4686035992510108131383),(1300,1724930340168548422),(1301,114860497536637747409420373),(1302,1139536614974398628),(1303,62871706505693199774892168),(1304,1153061709319880926),(1305,3137847),(1306,38387896201690914952200230),(1307,9664012297),(1308,3320765255821304053764),(1309,2140029502323630850052),(1310,108210298332287599078989862),(1311,9298240002969432588484),(1312,9408839379524223475862),(1313,119311373705301),(1314,139100905971886),(1315,229256563998812),(1316,4612235510913610022941),(1317,7748786679091591283086777245089855),(1318,1396198901773951014),(1319,3449129),(1320,1661854653530554376),(1321,1396149973036736550),(1322,959382182504931349),(1323,945824577910313307724025806892),(1324,14020088513049064480837),(1325,9408924968811891458255),(1326,231452566929476),(1327,3579082725450534387744),(1328,846777897297813668),(1329,1477242806694625288),(1330,3547445),(1331,8449437548707872874653),(1332,100617461989524),(1333,562996686222671901),(1334,140751918506168),(1335,1477242806694625348),(1336,4612235508165166907412),(1337,37783433354950489835978772),(1338,940942028867029695485570678852),(1339,176480005750876),(1340,208915598639187),(1341,1878069770264944708),(1342,3023201),(1343,34156139337732942207516704),(1344,34155881083315910609518624),(1345,1477236208819634246),(1346,141295700902000),(1347,1148538865957118109),(1348,29319587432472643843104788),(1349,34155733486841473364394004),(1350,3984951637365066612804),(1351,10920981453922841731110),(1352,1148557009375412428),(1353,31133566403654604560826376),(1354,9371986438618401284246),(1355,92370050818182),(1356,828761849185280148),(1357,71333560125763489279221905),(1359,10469777441),(1360,103366375415972),(1361,14094443002825301549118),(1362,104465887043734),(1363,1139536614974136484),(1364,1720444882952634419),(1365,27917680672),(1366,8781690628261239111817),(1367,38388006967746291124650022),(1368,8523256050199297187976),(1369,1013429776953229457),(1370,113263389155483),(1371,508960090381336593),(1372,1153061709319880894),(1373,30528956037008634526974032),(1375,1396146124611698710),(1376,972894631594008597),(1377,1540278906014556182),(1378,572025878327255072),(1379,8707894651365222981845),(1380,62870636653085369849487502),(1381,208915598639155),(1382,8449599696438547423365),(1383,1126024165952250003),(1384,1010252768456969900292498186293),(1385,117110270566547),(1386,1153038616421261446),(1387,169333045501972),(1388,1445708812874547232),(1389,34155733495849772264980502),(1390,140203236565199),(1391,1711436586065731685),(1392,1139543212849496240),(1393,8117553784115428565140),(1394,14020088513050473963612),(1395,1013431976379195542),(1396,436899744141541393),(1397,34155954870293305429254226),(1398,1441214007326539793),(1399,175924612169745),(1400,42540427933789595742189732397735125202),(1401,14093884498192760496183),(1402,4612172462718655832146),(1403,17249067104),(1404,972895731307806868),(1405,127008760733831),(1406,38386863152510234679238678),(1407,3394583760616229994504),(1408,4612235505416387600413),(1409,1153054011731583152),(1410,14430150840),(1411,193520556802065),(1412,1477234008655208465),(1413,1612349146651058246),(1414,15237506057473788264470),(1415,12544348967910376710164),(1416,140752589611192),(1417,8892267488468502978696),(1418,14093884496544566927454),(1419,123710025187532),(1420,13245334264205454065726),(1421,140752589594808),(1422,16175079608),(1423,127008962560166),(1424,66497856833787026402869393),(1425,436900846270545937),(1426,196271215165548),(1427,1657394489444892719),(1428,8302007728900404797638),(1429,1013430327178879174),(1430,13135613059885548470292),(1431,5755956176875237818388),(1432,1819630179841876000),(1433,1153061709118447806),(1434,4686035991410394767380),(1435,33249260460539738727956502),(1436,77380144799411771631329440),(1437,896317493198864519),(1438,42540407589477549259031706479166587036),(1439,1144046262788087982),(1440,38387490413869084560539692),(1441,1860043277261791270),(1442,1040457422299537541),(1443,1071983720276615343),(1444,8781474434586324025489),(1445,34156213174254881468710950),(1446,69521019982603231002017926),(1447,1387137825644060713),(1448,3800443658184345960468),(1449,34156213174254881670037540),(1450,13208440781556264263750),(1451,1914089222039158820),(1452,37783433323428591448727593),(1453,9445746394417134698656),(1454,77380144799408473029337248),(1455,77379554463061318959366301),(1456,1040455766186188839),(1457,37783433323425291303231529),(1459,9408681751339047633046),(1460,8523251547150365376687),(1461,7261949488229886841417075192561680),(1462,470472832268456805746699124823),(1463,846777897163235461),(1464,819750800968704151),(1465,9445872513900143747260),(1466,8855473099851636269140),(1467,959353042293112966),(1468,38388006967746292735410224),(1469,37783433377477284535599152),(1470,1153061708313157822),(1471,1022420481855627428),(1472,1022418282630906004),(1473,38388006967749041380261936),(1474,1477224662806372369),(1475,8523224525002509566087),(1476,1612349146651090982),(1477,169328750534676),(1478,7674638256168252801159),(1479,1135011021691650204),(1480,8449437547608159715461),(1481,1076461478293684399),(1482,1481744757457436759),(1483,828762948898250902),(1484,4685968442362444513312),(1485,77380587593332083373285473),(1486,1612349146651205670),(1487,4685981931720245878804),(1488,7748766889280406320438368174661726),(1489,13577375657532561612848),(1490,131951059410985),(1491,1153054007570047057),(1492,1720444882952609847),(1493,1612345298226176038),(1494,1080961229026295973),(1495,208915733127260),(1496,1031444175731146949),(1497,9408979013654204031144),(1498,1139543212782469326),(1499,116558702747783),(1500,104465887043719),(1502,16107307089),(1503,1139534415213011092),(1504,4686035998008136097847),(1505,130857387729094),(1506,4686036006804833083428),(1507,1720444885033402430),(1508,9445881516150320775340),(1509,564556275143456272935235666085),(1511,1130533264211607716),(1512,1153061707238981804),(1513,125355601207437),(1514,9445872506201682968733),(1515,1153061709319880919),(1516,846777897163571333),(1517,4612194980717127868448),(1518,15385147566807594008612),(1519,3136320334185749331972),(1520,1477242806694608904),(1521,7221379674953011468425913254453316),(1523,1878047778421514260),(1524,31131979875570177766735876),(1528,1837530776884428881),(1529,1139540462862303411),(1530,1130522268155822230),(1531,13208364209366676987945),(1532,1148517422460141725),(1533,1153061709117513823),(1534,196266382622740),(1535,175929444081696),(1536,118209647976595),(1537,37480722248671019093557292),(1538,38388006895683750760792096),(1539,1396163717401862163),(1540,1531277205727518788),(1541,12987079838376621506589),(1542,1612356293946564646),(1543,1153061709319692478),(1544,1148540514956067020),(1545,1080995314088083621),(1546,1022438075987558469),(1547,1026918033095172228),(1548,1153060607123431581),(1549,13208332681418425950249),(1550,8117540287063797440669),(1551,9335025395928627847325),(1552,1153061709319610556),(1553,13208440776058035019846),(1555,1396183508611162150),(1556,77380661420846272550281435),(1557,779215654804922503),(1558,1711437685778686053),(1559,4624934147632103109475549521879188),(1560,208915598639163),(1561,14429642884),(1563,13134568224769045602309),(1564,1148557009375576286),(1565,13208332683068834242601),(1566,4685909891718528278550),(1567,118209782145156),(1568,1878069770868924493),(1569,1612345298024325127),(1570,15680304481935450497072),(1571,140204712845487),(1572,1819630179841286176),(1573,1135029716073300092),(1574,1603340847884836932),(1575,1153061708514320556),(1576,127008961830981),(1577,945824576877196547209141010476),(1578,15385048483766427336781),(1579,1612345298225651719),(1580,1153061709319626942),(1581,1603336999258103813),(1582,1711436586065633325),(1583,175930383753248),(1584,1004420926618452022),(1585,1477234009393643528),(1586,108312969494662),(1587,1333088032240345093),(1588,1126026915805282482),(1589,968378385771675814),(1590,972895727079120967),(1592,14093884496543492988990),(1593,210015244632123),(1594,623989487689483388551901184148),(1595,1148557009375387829),(1596,8892262985418631422092),(1597,1085494518219399313),(1598,68916446482411162749247630),(1599,33853944789827131569438764),(1600,222105241526313),(1601,1085494518957400239),(1602,572024229194088480),(1603,1531274456948449348),(1604,1932097572630560800),(1605,31133566412661804285370376),(1606,1477236207812411397),(1607,1531339877957410884),(1608,8377269068685465818510895134269462),(1609,886432171481282684980134993958),(1610,77380587593332082769182908),(1611,8412688192243149996164),(1612,1026939476591943827),(1613,623994625845600194305648066696),(1614,9445881516151394664593),(1615,1085494517078286505),(1616,107606942186586264648056868),(1617,4686035998008270356512),(1618,1148550411634589793),(1619,3099179116718851145732),(1620,1153061708514443436),(1621,77380661380303427724550301),(1622,1824027674583752780),(1623,1783495277937418316),(1624,810733704968315012),(1625,1004420928631717972),(1626,120960709206164),(1627,140203907539157),(1629,1139543210634682525),(1630,1148536114828992690),(1631,140204713017532),(1632,126039925673816749930881092),(1633,13577366650332836921392),(1634,1080987069898653895),(1635,1130504673687797908),(1636,14462706768234515324934),(1637,999917328869679127),(1638,8523395679381877997718),(1639,1153061708312854651),(1640,126035128889805808591347780),(1641,1878060425020194884),(1642,4624854909797813294788254985568404),(1643,72845455265533976401526924),(1644,279253416822571030),(1645,1711436585126035547),(1646,563012082002665504),(1647,25568870432),(1648,8523413684433464918150),(1649,1589821251701473300),(1650,226503556464672),(1651,38387195049768031000723464),(1652,3800484193329906098198),(1653,1080995317645164735),(1654,77380661434356521609445582),(1655,8523395679932774531204),(1656,1720444885033402462),(1658,9408974517204422500559),(1659,9445881522748665798861),(1660,7674638264415596716172),(1661,8892267488468502978700),(1662,1153061709118578863),(1663,1040432681274720431),(1664,7859141737249454276765),(1665,17114734808),(1666,12987985061900917964832),(1667,1603350193599430733),(1668,132503634845865),(1670,812187196989031197201966596102),(1671,1540282755446136851),(1672,9335043388883103547537),(1673,1396172513025081391),(1674,11437445226701466550279),(1675,1612345298024800335),(1676,7261414632850921361004237825884236),(1678,1148538315999994054),(1679,881501563282706316697627066372),(1680,1333197440761012260),(1681,1071983720075419774),(1682,140203706343650),(1683,131407076188294),(1684,1585320401456857105),(1685,828762947890700311),(1686,38388006967749042118557776),(1687,139103322177720),(1688,140202833805496),(1689,9445872513900143747292),(1690,77380661308242536427020448),(1691,619038331847659695132846284983),(1692,31133418946813199999303688),(1693,1540298698834763798),(1694,4612194980717195395140),(1695,77380661380312225092722871),(1696,210565000568924),(1697,4686035998008270110749),(1698,131404995559591),(1699,1607841698129043538),(1700,69521204589670402033369222),(1701,8486475169637499846790),(1702,1035946675980648595),(1703,1612350795918622799),(1704,14093884491596093440062),(1705,34156213124709237045723168),(1706,30528956027997586645581844),(1707,37178048044889095121666070),(1708,68915560935102388437680260),(1709,62870636653085369849487496),(1710,68623971428218807656865558221071826988),(1711,1661888742552027174),(1712,1085493419445756077),(1713,130857387704417),(1714,129757876101284),(1715,17114734776),(1716,129757876101316),(1717,72241841135667322746634374),(1718,6457112614906776092808),(1719,100615448576132),(1720,12282159236),(1721,972895731307823254),(1722,1040457421293019271),(1723,16980517048),(1724,69520245219352135872135336),(1725,130857387728993),(1726,37480832969667857997201445),(1727,33249260510085932839911446),(1728,1544791303614152742),(1729,8265136760400524206236),(1730,571987392802979860),(1731,222855504344242878904793227270),(1733,1616862093402554430),(1734,1585320400316006429),(1735,140203236540591),(1736,8449437547608159789189),(1737,7969961830873688367239),(1738,1040432681274720391),(1739,1603340847884836900),(1740,169328482099220),(1741,990910679573217413),(1742,139103322153144),(1743,1441221702901375008),(1744,3726634162789846261780),(1745,1441182120482775072),(1747,9445881516150320775343),(1748,9445881505701805949078),(1749,77077913344508114605703313),(1750,30528513261094473547677716),(1751,162730472669201),(1752,9445881516150522241214),(1753,8191295734861366821014),(1754,1387155418031472669),(1755,1067452079008948356),(1756,117110136283164),(1757,1153061708313141438),(1758,1153061708514320574),(1760,238047824592916),(1761,1085469776657350801),(1762,8818399452329718177942),(1763,77379554490087314904318097),(1764,6936816843473492813817582807203844),(1765,972895731106570390),(1766,122060220833942),(1767,102767402570903684937064530),(1768,140204712902846),(1769,972894631594926228),(1770,30528992813381748808515604),(1771,9408879927867479834831),(1772,1148536116775346326),(1773,279253416822439958),(1774,1612420065151172678),(1775,1441205211233591313),(1776,1720444884832075831),(1777,17114603736),(1778,9445881507353825247377),(1779,999917878962176135),(1780,999917878962151559),(1781,122060220833927),(1782,76775645023140106882039943),(1783,16175079640),(1784,16175079639),(1785,1139543212245663908),(1786,972895731106242695),(1787,1607847196761096272),(1788,34156213174253781957345348),(1789,1477219165248200709),(1790,1396185707164639254),(1791,140204578816231),(1792,1819630178901876768),(1793,34155475169369098174210089),(1794,77380661420845722727334094),(1795,1035949974516048078),(1796,1616862088905768998),(1797,1130525566757953671),(1798,15385134050509878386741),(1799,77380661308244735987212496),(1800,990910679572709523),(1801,77380144857966262831538351),(1802,138554573168781),(1803,127008962543780),(1804,102266125279367),(1805,123625283051928447866822660),(1806,8302034751047790600349),(1807,202317723713553),(1808,1135039063399170237),(1809,999919528296767623),(1810,2695489),(1811,1657386792661942313),(1812,77682818994189795419660457),(1813,38387453493361538668937248),(1814,72845344589573134576918664),(1815,129757741613093),(1816,175928370511901),(1817,69521425955105635693084806),(1818,1062976521021857961),(1819,13208377720165559361615),(1820,824256599484973119),(1821,9482774998797564321942),(1822,999919528296767638),(1823,8449626707038980866180),(1824,8523224525001905701000),(1825,238051851051040),(1826,1148518522240155798),(1827,562996686088282132),(1828,1148557009375502556),(1829,140204712853688),(1830,126035018141776923609833493),(1831,126457663250599),(1832,1022644862607760090003017424928),(1833,1585320401457242144),(1834,8523224525002509721750),(1835,93094298701837402898866196),(1836,98967322140813),(1837,1477231810236170308),(1838,1085494518957334625),(1839,8449626718586067517589),(1840,9408924944619749482641),(1841,4686035998005652791334),(1842,633901773564598946092073427101),(1843,14093884491596093415511),(1844,3099219652963989602310),(1845,886464203846024866999950450725),(1846,1837528577726980174),(1847,96718234938697844852711456),(1848,17181712597),(1849,8707894651362471149736),(1850,812122821504660241670935298054),(1851,1787976884513071108),(1852,886453927976544622506294968343),(1853,1040457421293019305),(1854,959367338091905181),(1855,1842018980395655174),(1856,1878069770600489028),(1857,6652877967325561373997792987021382),(1858,9445872513898734149806),(1859,8449626715836214706308),(1860,779215655408902277),(1861,8032705816200455032828496296722441),(1862,15385147558008279416877),(1863,131957436235919),(1864,1603336999258464292),(1865,3800484194429417340950),(1866,4612235510914549547037),(1867,950360688592978068),(1868,1139536614974202029),(1869,139100301344855),(1870,4686022490505305563183),(1871,1657386792662081584),(1872,1031448573710205077),(1873,1720444885033271343),(1874,77077802650529023699435670),(1875,1130525566757953686),(1876,140202833797304),(1877,17114603704),(1878,14093884498193632993367),(1879,12987070831176628568093),(1880,12544348973408069525524),(1881,1031448573710205060),(1882,131406002446470),(1883,1040455773099180166),(1884,140203907670242),(1885,14497013929),(1886,3023169),(1887,125909249695949),(1888,8855468603955100655822),(1889,140204712583263),(1890,1337625720956575782),(1891,9445881507354093748384),(1892,9445746396616225054880),(1893,122610379243724),(1895,1139511872942481555),(1896,626466879220458553219195666564),(1897,1040432681274671254),(1898,1153054011596595249),(1899,13245334269153927553118),(1900,140204712763580),(1901,1837521980522930254),(1902,13134545706772720951337),(1903,1040455772025315463),(1904,1148557009174143198),(1905,17181368489),(1906,187470289600532),(1907,1085491219885859022),(1909,3800484193329906098217),(1910,1153060606586691772),(1911,140751985369269),(1912,121510263562405),(1913,1040435979809603719),(1914,29319882602901320300142598),(1915,124825649622825273462874167),(1916,4612194980717128286240),(1917,1612349146651181143),(1918,1612349146651205719),(1919,9445872508950931742893),(1920,9408879933363091505321),(1921,139103322218702),(1922,10846928735012546469897),(1923,1540287703248683030),(1924,1603343596529541197),(1925,31133566489222998084861974),(1926,999919528229519510),(1927,1396146123604934675),(1928,1396163716931960851),(1929,15385147574503235821645),(1930,13503584176538181550119),(1931,8818331890087829471368),(1932,1148544911861473446),(1933,114861087508182335874703396),(1934,140204713033950),(1935,233653805105169),(1936,26296165952668867930267652),(1937,77380144799411770892746909),(1938,1657386790648406055),(1939,7464233777429770628539699872514124),(1940,314473646385412920766806753312),(1941,93702007797182400056147986),(1942,999917878961578119),(1943,1720444884026613847),(1944,8302034716959037333646),(1945,38386900045993434027507756),(1946,25568985136),(1947,123709689569425),(1948,1022438075987951764),(1949,1585320401457225760),(1950,16980517080),(1951,1873550777609060432),(1952,3578947602616963858461),(1953,14564368470),(1954,1603340847750594637),(1955,1157541660789178452),(1956,139104395649193),(1957,30829305680793252013326340),(1958,9408979020254293754028),(1959,1612345298024448007),(1960,14563328084),(1961,8781690611767021191318),(1962,1071983720276615337),(1963,628946386445504106124769886382),(1964,145686498689028),(1965,762601289300864691053749485574),(1966,127008760971375),(1967,17181253686),(1968,139103322169528),(1969,38387564232374426289029168),(1970,1819630175009447968),(1972,1477234009930588228),(1973,11363649242107862130708),(1974,828759099802173573),(1975,562997787881807901),(1977,67103352950438941372235908),(1978,1540282755446358095),(1980,103915929854108),(1982,1040455773166313607),(1983,1918587497101152796676),(1984,1783478785128718412),(1985,9408965508355497320620),(1986,3320796782121629925382),(1988,117661570228361),(1990,14093884498193834369086),(1992,37783101318059662709833774),(1993,15237582624166085640230),(1994,9372026980363782176934),(1995,1477237308465479748),(1996,116561924366485),(1997,13577366650333441073200),(1998,129757741858853),(1999,15385134050510213890067),(2002,1013429226996031622),(2004,67103352950426848959185046),(2005,13577375657532226019376),(2006,15237582618667923464254),(2007,11843381709105365966910),(2008,38388006922700398239588400),(2009,179771359150084),(2010,13134545706773861802025),(2011,30225285519868054475153412),(2012,1153061709118447799),(2014,3136189716049103593478),(2016,33249260523574189116170278),(2017,15237506057474727665705),(2019,4612194980716792684626),(2020,4686036006804967055413),(2021,2576175538225075449395465706487852),(2022,13209409048328652177495),(2023,4686036005155699957847),(2025,1616862093603905637),(2026,1396214294936739878),(2027,1481746407194632240),(2028,34156176249234388490338350),(2029,314473646385412919117069566022),(2030,8892344070006422151300),(2032,1387164214124494889),(2033,4612235519711112577072),(2035,4686036006804967112752),(2036,126457663250575),(2037,569519521424225365397653946518),(2038,1531279404348096532),(2039,169328750534692),(2040,1396149973305188390),(2041,14093884496543895789647),(2042,1531292598890307652),(2043,1531292599561445461),(2044,1540300898462031959),(2045,886396200550970242669109125124),(2047,13134536697925339521029),(2048,1783495277803135052),(2049,855785096552529959),(2050,1585329197751713884),(2051,1657386792527724585),(2052,1787976886391980036),(2053,208915598770235),(2054,855784546662424726),(2056,14093884498193834369118),(2057,175929444253741),(2058,1657386792661942317),(2059,12986944723789992796192),(2061,21476401184),(2062,1013431976379195575),(2063,222109872152620),(2064,4685909896117984157740),(2066,945894393560868001294238400574),(2067,115465624213973144219205694),(2068,116561924366483),(2069,1612380483202375750),(2070,886420685468218481171663208511),(2072,1477295581440581649),(2073,309514329703929954547395837996),(2074,15237474527328594223145),(2075,1585335794821341216),(2076,27203708975712865108738092),(2078,1783460090746355756),(2079,1612345298024652847),(2080,7748456756011550802067),(2081,14647097629632178044934),(2083,250091091644622525645348741157),(2084,1657386791655301168),(2086,1148557008301703358),(2087,69521425837986203972141206),(2088,115465033918169381509677135),(2089,15348082927576656674823),(2090,1531279404482338836),(2091,1878056575789867028),(2092,68009641365157813406564492),(2093,9445872508950126633136),(2094,77682892790150197620842646),(2096,103374078441400680801665031),(2097,15053106165233746616398),(2099,1657386792527724561),(2100,1387164214124421140),(2103,1148541615004565708),(2104,508966136889983024),(2105,1040455772025577607),(2107,1333091880732368901),(2108,1387137825308483604),(2109,1837538475210555468),(2110,123324527485173324740878398),(2111,10920963408737201324040),(2112,14093884491595489198127),(2113,7305658333200229924999),(2114,102266461036689),(2115,508960090515554321),(2116,1783494178157273166),(2117,243207025671061508),(2122,1477224662940442631),(2124,1010270297401675909507230244912),(2128,1477228511097069575),(2130,1153054011597119655),(2133,572008833413857312),(2134,122115085093681933765263404),(2135,180326282944580),(2136,1441203012210237461),(2138,222105577119788),(2140,10920688686960707035143),(2143,2324537475457372700676),(2144,633898146602641133520477913256),(2145,1085493419445690537),(2146,8707894651362471190696),(2147,945824577910272770929064509484),(2148,1153061708514443439),(2149,13134644792563807584292),(2150,1531349223806246994),(2151,59243416400319521383055493),(2152,169333045501988),(2153,6491133674458167455261598349934598),(2154,14020912673430140526628),(2155,37783101282035265012547652),(2156,1540278906819895303),(2157,1603338098971279396),(2158,98966516178965),(2159,8892371075658784489622),(2161,9445881505701604622486),(2162,17249050720),(2163,1040457421158785193),(2164,1148519072331612183),(2165,1013408883010084885),(2166,6494042131851214160008),(2167,95669055627419),(2169,6247229771624200813517589704777734),(2170,1031427681043259561),(2171,12819292332),(2172,9445881521098123239623),(2174,9445872513898734067886),(2175,99515802632220),(2176,1387164214124494893),(2177,906265805156997957200971751477),(2180,9371648620262064889941),(2181,13577312601638340788271),(2182,8523224520603859189905),(2184,4685936918815998140457),(2186,27203967239140393892331529),(2188,1387168612171005997),(2189,122115602805093649527840881),(2190,67102135280663800793243798),(2191,631424986754742959875395158166),(2192,824256600089084054),(2193,1860056473280561207),(2196,1616848896913981462),(2197,623994323798500117755466940549),(2201,77380144799410672119685280),(2202,6789217066326523355284),(2203,123709890871453),(2204,202864056467488),(2205,7464206539423253271344979938164740),(2206,1873552976028237894),(2207,76171182104325592301797508),(2209,3984951637365872042066),(2210,38387896273771052065603622),(2211,8523413693229625057431),(2213,1072086299454264667202719465478),(2214,860291444757594268),(2215,108202661326193491427246103),(2216,6247205010708643507847626530037780),(2218,1040432131183337622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c541c88b611d3d 0x101c3a5879d1046 0x1f063ee8aaa8ebb 0x1d8c1c6855d10dd) (w 0x5dc149438d934a 0x301c15e80eb1e96 0x9dc3bb8a6514a6 0x18661f686188abb)) (q (w 0x141a3b1c35119a1 0x4941de85610966 0x199a446c09f025a 0x18a2477c2e51c76) (w 0x19444d3492d84ae 0x269e0b883511baa 0xb7254ec49f1bc5 0x37c5c84aab9c9e))) (q (q (w 0x10d424d8490957b 0xc6c28786ba96c3 0x2f0a5b2c2dd1f52 0xe1c24c4bbb8c0e) (w 0x287e50f8450979b 0x67a5cdc6e51735 0x1324653419f8336 0x2f9637b87ab2112)) (q (w 0x299448a884b13ed 0x9dc14a8d850ec2 0xe47a549f78ce2 0x14c46d9857097d7) (w 0xed61da85ce8a63 0xe125f6c4d51df1 0xb6c30384891676 0x45125f7c5b70b72)))) (q (q (q (w 0x70a194c329034a 0x70e2db85b5009e 0x136c14a89390d25 0xd4c4d046938196) (w 0x1b746764c2582de 0xea479e8422986b 0x3af43154c6f874e 0x594637856e9973)) (q (w 0xcea274c4e90ae6 0x13c16f433b8482 0x3db403281f298df 0x33461a88c4c80cb) (w 0x85e2cb82171ce5 0xeaa679c65b0921 0x14a46e34d0b87c6 0x13a629184e89a37))) (q (q (w 0x362628c85f70d75 0x3d6a543c4ef150d 0x33626d2c5c90b82 0x14ac8264cd9a16a) (w 0x166401181ee9b67 0x351c6684dbf8312 0x197c6e94d478852 0x11e66e484789c77)) (q (w 0x37260c88b810f99 0x3f8a75ec4c10745 0x3ba61918ecd8ce2 0x174e1ef88170ba5) (w 0x6f43bf82411ea5 0x13541dc477f83fa 0x3d9e6b388a89e97 0x2b6a6afcd5f1d3d))))) (q (q (q (q (w 0x95c7f34adb86de 0x2c345fd847c9ee3 0x1b847dc4bfb91da 0x3dee2878cf09eef) (w 0x43da720c2e51c81 0x3d5a7c3cf6d04ce 0x18fa7abc3a50776 0x19347f64f8b8bda)) (q (w 0x14ec6084f8f934e 0x3e8e36c899c9f43 0x38727d3c5d51ac9 0xecc72d4e1d8832) (w 0x3ee61db84de9cb7 0x1a52770c52b1dc1 0xd242c4846f097a 0x3efe1b683909f77))) (q (q (w 0x1b6c5b94d179a2e 0x3340014b738cf6 0x260a001c277018a 0xfcc75243d787ae) (w 0x410a752c15307de 0xdcc37b4fc5818a 0x2f327e8c0c5019a 0x1b4c36a86570c16)) (q (w 0x3f7e1f18386979b 0x17c47c68d2b1619 0x44e474f4d2b922a 0x13343b18f3e9fc7) (w 0x338c2a74f3f880e 0xd2c2e388e099c7 0x2d5e3238b569fcb 0x2cfa573c52b15cd)))) (q (q (q (w 0x3ff658f85b71bc6 0x3342807c3bd0ae5 0x15ca80cc8450ffe 0x40be291902389ce) (w 0x1af24d1c9a30709 0x1314348503b81f6 0x411636c87d4a087 0x162a825c6d9181d)) (q (w 0x135c7f243898712 0x16d411e861a9fcb 0x1274235423d8b72 0x417e266854ea09b) (w 0x11445398b570f85 0x271c0ba90d094e7 0xdde370837696af 0x44f2698c4a11a61))) (q (q (w 0x379a3b1c4070ec6 0x27cc7cb50658a46 0x450a4f9c429089a 0x1a34835c6490c8e) (w 0x36d406589c8a0db 0x2f7a4e4c9431336 0x249c5ff4db586e6 0x23d486a50758d2a)) (q (w 0x192c3288a70a11b 0x3f8214cc70b0532 0x1c2e4cd88f51596 0x4232538c15d15dd) (w 0x239c6504acb9336 0x1844e84aef9286 0x328637e8f6493a3 0x274a55fc1a1157d)))))) (q (q (q (q (q (w 0xfa404a49d3805a 0x175c2ca43e9813e 0x423e12b81d2a11b 0x1eba848c2571fc5) (w 0x2b7a849c1a106de 0x299442382930c96 0x17046cb88051002 0x426e21a904ca12f)) (q (w 0x10d401680292099 0x16d41f88490a09b 0xfb41f88496a13b 0x3b7e76f8ce0a13f) (w 0x27a594c37d1651 0x3752851c099026a 0x13cc89950a78afa 0x42ce2e48694a153))) (q (q (w 0xbce09382f30259 0x429a85bc159068d 0x148c71e50a782e2 0x1044375856e9c7b) (w 0x42ee29b8bb08823 0x433a85ec4ef08d1 0x19443f950cf86c6 0x2b43f547f38c96)) (q (w 0x348c5e140ad8fea 0xea42854d238b02 0x145c651450b874a 0x43561918fe6a1a3) (w 0x36ea870cd4112f1 0xe1467050f18bde 0x362e6c58bf6a1f7 0x2bd253bca77216d)))) (q (q (q (w 0x23cc5264af58852 0x7641b48749092e 0x191c6694a4d9916 0x1704313891b1046) (w 0x29f653e90069237 0x286a669c3372095 0x252c401504b8ca2 0xda44dd82dea20b)) (q (w 0x16962d385a50332 0x1ddc0d08c271b15 0x25a24ddcbf71022 0x33ea4b4c3230342) (w 0x106c82d4bf78836 0x1dfc59f8f52984f 0x3ec72a477f8912 0x416e079800a9b17))) (q (q (w 0x382619cc3319dd 0x15c1bd40e1800a 0x33be2038a8317c2 0x28f2883c96d0631) (w 0x76251ec7771016 0x14b42b9510f84aa 0x1ffc1c48922a227 0x15f441f8845137e)) (q (w 0x1e8e3d185aa8713 0x153a88bc3831b25 0x2df46b14a019402 0x449605d82fe96fb) (w 0x1adc42c8a3d10a5 0x449e0868150947b 0x18ba896c41b0755 0x19344f0425184a2))))) (q (q (q (q (w 0x23f407b8eb493c3 0x44be03482d705ba 0x2f0c2db804f1345 0x13c4864bc38b02) (w 0x492898c5b50b6e 0x175c6b451338216 0x388c1c351399762 0x3ec24c4d1d9a3a)) (q (w 0xf8c48088ea9c47 0x10d4248513d87ce 0xea42839141893a 0x450e1de841f198a) (w 0x40928a2c78d06b5 0x40962f889bf122a 0x34527accf5900bd 0x19246f04d159886))) (q (q (w 0x197c1698498a293 0x30d62958c34a2a7 0x30e6305853b1871 0x40ea35cca4b0d71) (w 0xfe42a74a4b82c2 0x16047be503b8a32 0x129c0538432a2af 0x10ce7c2844c814f)) (q (w 0xb6a253c3830929 0x1eaa8acc28901ea 0x145c2fd88cf2012 0x322e12a8c8aa013) (w 0x26166f589851b99 0xeaa8adc0f9094d 0x24070515d89e6 0x144877814c81c3)))) (q (q (q (w 0x58407c80811856 0x12a627784a880a3 0x33da877c6811c09 0x9045184cf78db6) (w 0x457e33d86d31d0a 0x12746cd89851969 0xc8c6ef5161886a 0x45967a18468a2c7)) (q (w 0x170431388d31045 0x45a6120861aa2cf 0xd92495c5811255 0x2428b5c027078e) (w 0x239c4a183510b82 0x407c1db87a68123 0x1adc34786910a3a 0x24544258f2f19e2))) (q (q (w 0x3cbe338876114ca 0x8ca728c5171ca1 0x3d72108c2ef0422 0x8ce0ec86290332) (w 0x3e2a74ac15b1d29 0x327c38083a507c6 0x358c32e8d0104c2 0x40221f1c2e7160a)) (q (w 0x11f41aa842f18ae 0x202c683858f119e 0x214442988e7144a 0x3f3c1b7857d0a2e) (w 0x40241aa8dfa8e03 0x11f46838039085e 0x1c045d588cf1dfa 0x2144473851706de))))))) (q (q (q (q (q (q (w 0x214c40589e7144a 0x40ac63547018afa 0x124c24b865f06d2 0x193473c4c6b81f6) (w 0x26fc476847d08ee 0xd7c03883cc993f 0x13941cf84e080e3 0xaac167810e873f)) (q (w 0x90416f410f8502 0x16e2270c1bd168e 0x10f400485811d6a 0xbbc16582aa89cb) (w 0xa8c7594b478502 0x1c2c08d3711ae 0x2dc21e84390cae 0x2d1c27285b6816f))) (q (q (w 0x2de2c080b1016e 0xb7c1f680f50709 0xbec00485b90b6e 0x160414080b70cc2) (w 0x235c1538ea08873 0x10e408780d70156 0x198417f82f505f6 0x2de1408581016e)) (q (w 0x87415780d71d41 0x6f4101818d0b2e 0x43e05b82810b02 0x1b2c2cb85d922d1) (w 0xb6c3308203054e 0x2ac05884e105be 0x16e41f680b70502 0x2ae2c0810f0b6e)))) (q (q (q (w 0x6342cb821d055d 0x80c07884e08163 0x160405b80ab0162 0x3a845c840ab8502) (w 0x3a8405840b78322 0x43e1408581031a 0x7042dc82e31675 0x2ac00582810b02)) (q (w 0x87417180b6843b 0xeaa05bc2810b02 0x10dc10ecbb1211a 0x13416f82fb0cc2) (w 0x80c14085b3070a 0x2dc2c08c831ac2 0x64400542fb8c0e 0x2a21cc1c105ff))) (q (q (w 0x70421c84e58f9a 0x2ac17d85b90873 0x139217dc0b70b02 0x16da272c00b0322) (w 0x2dc05585810872 0x2c422f85988873 0x1b2c1978661031a 0x13427082df167e)) (q (w 0x160427281c10b72 0x10e405b80ab0502 0x1392058c43905f6 0x41ca05bc5810156) (w 0x181c2f542fb8706 0xabc2cb83ab060a 0x2c0158c6506c2 0xbfc2cc402b8b02))))) (q (q (q (q (w 0x43c1018a170056 0xa042dc85b5037a 0x2c417d80b70156 0x1a6c2f5402b8b02) (w 0x80c33081bd13de 0xabc1d58a170876 0x16642cb8ea106c2 0xa04087800b0322)) (q (w 0x160417d80b70156 0xae058802b06fa 0x1a32035c43b00d5 0x2ae43b90ff09b6) (w 0x3cc2058c07b10d9 0x186a05bc10d0a4e 0x21d2087c6870752 0x21aa17fc865125a))) (q (q (w 0x1b2c16f40b18162 0x32c72343058cc2 0x35d4005443994d6 0x1a6e5d8859488bf) (w 0x23a40c18b670405 0xb1459946cb9c2e 0x110433383050cb2 0x160425086e11a4a)) (q (w 0x117c02683830382 0x36dc6b442c58016 0x24b65d887cd9c2e 0xac16284a3118a) (w 0x2c22f804d0706 0x117e01587cc858b 0x21dc42d84cd15d1 0x55c435886f10ca)))) (q (q (q (w 0x4314363809902a6 0x34946f186d90d8a 0xeec01585810cca 0xeac22f83c7078a) (w 0x1240268045058a 0x140407040498016 0x117e32f8e3b08ce 0xb7c19785e51ad1)) (q (w 0xac0248bb108be 0x13416283ab0382 0x2ec436540498016 0x165c0c18f008f9b) (w 0x1b2c18283c5050e 0x1f342208f550b02 0x7041c1804d0092 0x382024c00b0756))) (q (q (w 0x10dc235846709de 0xf2c1e38d688d97 0x2e947eb8a62878f 0x2623e6c875146e) (w 0x17bc43287cd1826 0xa76383829c8f9b 0x2662383c6e11ddd 0x95485b49ef850e)) (q (w 0x89c1d88982942f 0x30c41a383410d2a 0xe9c2a148f791ee 0x3bc47d34543874a) (w 0x3c02531c5d51ad2 0x36aa341c6550d06 0x40cc2aa4b3382ce 0x1b5a59dcf3b0aa2)))))) (q (q (q (q (q (w 0x2d1e33786471bba 0x2d9e19f82090d1d 0x173c609c3550721 0xf6e3d383db07aa) (w 0xf6c1ea90950ded 0x11dc21784311306 0x3ccc40b8cf108fa 0x23b44e583df0eb2)) (q (w 0x3b9422943db922a 0xcfc4938bae902f 0x42c0a849278646 0x36de296901c9b57) (w 0x3722509c1651425 0x10ec8324dc981be 0x37ee29d913c9bbb 0x1c221f2c6db07c9))) (q (q (w 0x15047524e3b8db2 0x3a9606d90ce9c8f 0x1af2759c37d2139 0x16047fe46bd82c2) (w 0x3b961e28f569d6b 0x30ba577c35115dd 0x3346124c2f81ba 0x2ba60ae8ae8984b)) (q (w 0x1a5456585bf1c5d 0x38be47a83490896 0x396417982150259 0x385410f82f29de3) (w 0x1b8c3408c28843f 0x439c0c38e869853 0x146c35c4e158b02 0x1ae683d881f0746)))) (q (q (q (w 0x1a425c7c1fd171d 0x405a743c673094a 0x8540174f3187fe 0xef41dd82f3025a) (w 0x81e103858c825b 0xdda572c67115c9 0x28f279dc4f70942 0x3547084f558646)) (q (w 0x3d5e173866a9c23 0x2d6e296900f16b5 0x444a66bc41d19ad 0x127c37384fd02c6) (w 0xe947058e329ebb 0x430c1014e338cae 0x408a7c5c65d050e 0x37ec2bb4fa78a4e))) (q (q (w 0x15cc1de85769faf 0x10a44998f069ffb 0x1ddc42a84b49267 0x12d61918811101a) (w 0x40262db85ef1bc1 0x2cb24ddc5f11375 0x8f2596c94311ce 0x36b44d0500f870a)) (q (w 0x1ddc3c581cc9343 0x2fbe0db8bee839b 0x33841d28005227d 0x2aea6d6c581047a) (w 0x9545065017880e 0x1b7c3028b7ca03b 0x1a0429c86d2a047 0x40ce0b78078a057))))) (q (q (q (q (w 0x20043ae857b1d21 0xd440b887c31286 0x41ce171866aa0cb 0x165c8b5818305e5) (w 0x41ee2c0821f1ad2 0x1144215842d1f09 0xa0416d509588ae 0x15c3c58ca0a13b)) (q (w 0x32862ab89eb0fea 0x19346838fff17bd 0x135c3268a1a9fff 0x1cac79550c39a0e) (w 0x10ac21683a3064e 0x145c75143278ca2 0x3a8e4a28efa8e57 0x402a795c25b216d))) (q (q (w 0x169a79ac31f1e6a 0x341a85bc5f5033a 0x25fe2e0840112fe 0x24262e584d71211) (w 0xaf2631c36b18c5 0x2b0e47988ed1586 0x370a5c9cb931af1 0x58c5af4dc384d2)) (q (w 0x433e26d892696bf 0x458a80cd01920d9 0x141a889c8590f16 0x1e9a283c3a50752) (w 0x337c62e513d89a2 0x259c3954cdf849e 0x252c72849679b3e 0x2fb28b6c7810f12)))) (q (q (q (w 0x13543f84bed82b6 0x44a460d47f182b6 0x44a6849864f0ca2 0x2bee7c48afb19c1) (w 0x291a670d11315e5 0x38c2523c7eb0c92 0x1fac7984f898646 0x23bc2448e7a9e63)) (q (w 0x444e29f8ca491df 0x297a620cc411e61 0x2a252fc3f906da 0x2102798c511085e) (w 0x1044ff484180e6 0x323602d8c8ca2df 0x45c6101894904e5 0x16ce24c85b30dad))) (q (q (w 0x34a28b9c5ef1d3d 0x23dc2ab4d2982ba 0xec434648f789aa 0x286a1d8c4d10a9e) (w 0x332c2d45175864e 0x1944213864d057e 0x332e19086fa857f 0x1de2128c5c904a1)) (q (w 0x1054896517789a2 0x45e62608928a25b 0x72247bc15b11ed 0xea4877517b8086) (w 0x3c0e781915ea1df 0x3fa251dc0c31475 0x2f7c50d4fe987de 0xece1d98a58a2fb)))))))) (q (q (q (q (q (q (q (w 0x1b4a52cc49b205d 0x397c158502f8d02 0x3b7c24c4e5f96fe 0x10d427283831bda) (w 0x133c45344e58b02 0x301c190903c9bdb 0x1cf439d872101a2 0x2b8a390c01702f6)) (q (w 0x5a41104ae389de 0x260c1268c7e980f 0x45fe81d9094a07b 0x73653281cd11f1) (w 0x2c528c0c4a70015 0xc5c4334b1596aa 0x460e38088da96ab 0x11428c2c53521dd))) (q (q (w 0x36c4855187899a 0x46261a48edc9217 0x43124f6c67113d9 0x181469146358c6a) (w 0x462e00b8478a18b 0xb727cfc27b1f3d 0x17b28c6c0430082 0x135443e45ed83fa)) (q (w 0x13447e5518f899a 0x165c1ae85ea9f97 0xa6a8c8c5811c2e 0xba249cc68f1272) (w 0x298c4be5193851e 0x44c6898864294c7 0x39ca7eec02d1fb9 0x17ac1b285970322)))) (q (q (q (w 0x6fc1c283a5147e 0x70c2db85b503fa 0x32e41a341bf8b02 0x298e5cd8a629973) (w 0x320c1728f8b17dd 0x11947784b9b8b02 0x12f40b085950b2e 0x1a3c348885b0b7e)) (q (w 0x1e2c47a886314e2 0x145c42c88511d2a 0x219443c86711d5a 0x3bc67a8886b17df) (w 0x17bc43c8d411d59 0x13342c08eb91ac6 0x85c54b888c9f17 0x85e2c08597060e))) (q (q (w 0x175c52585370755 0x216c0b082170bb2 0x218c43682fb15d2 0x110c31a860710ca) (w 0x13343b280bf0872 0x3ae47788f8b10ce 0x358c5cd802b0bde 0x30ca10bc8770b02)) (q (w 0x2144756886d1ef6 0x3cbc14d43079596 0x11a417d80bf10da 0x1a6c569843718ca) (w 0x133426a886b10c6 0x219c43c8307097a 0x165c01681690056 0x165473982050b02))))) (q (q (q (q (w 0x85c75d86650c62 0xac75c860710ee 0x85e2c08d630bde 0x3fc1b183c91ad1) (w 0x2c183c58113ae 0x29ea1e4c581159e 0x3a7c3b288231c5e 0x18d643584cd04ae)) (q (w 0xac43385ef0792 0x1bb42c08d630d7e 0x85c43a85450cca 0x223675d886510ee) (w 0x2976412834914b9 0x1242038e9f0d96 0x146ba863506d2 0x219412b888d0012))) (q (q (w 0x1bb456e887510ee 0xac4338ebb0cca 0x16046b185ef0a8a 0x297451f46cb842e) (w 0xb1420383a71c4e 0x110c43a8ef110ca 0x16046b185ef0056 0xe0400486cb042e)) (q (w 0x15142518d7506d2 0x2b7449642c58d96 0x21b45678bef0d02 0xac162800b0946) (w 0x16046b185ef0a8a 0x451c46242c58d96 0xe0416288768703 0x198c81742c58b02)))) (q (q (q (w 0x223619b893d0a72 0x1262462c5eb1ce5 0x186c18286c900d2 0x1384330913f074a) (w 0x30fc0058289087a 0x358c162849d05f6 0xb1636582170b02 0xc1616c86630da5)) (q (w 0xcbc32f848308fe 0x160447491711292 0x90c1b487cc88ff 0x358c23f861b047a) (w 0xe9476083c70d96 0x179410b85810a8a 0x385c0c480211ad2 0x32e2270c2c506c2))) (q (q (w 0x9b442d8bbd02ba 0x6242df8d630bde 0x16041b08d691c2e 0x29c252ec2c5042e) (w 0x218451b8ba503a2 0x6240b48a5d1116 0x16e41b081991c2e 0x160400283a5070a)) (q (w 0x74616284e1042e 0x26409781350609 0x2eb432f81d1013e 0x6f48b88949065e) (w 0x13841c285b9047a 0x385c2f281890042 0xf1c1b08ec11ad2 0x85c2a28581074a)))))) (q (q (q (q (q (w 0x4d616280050d96 0x128c446843b0b65 0x14e404f8681025e 0x3b041d5861b066e) (w 0x16046b1854507e6 0x7461f3841e825f 0x358c0e8812f0131 0x2192097c5450b02)) (q (w 0x17bc43a88770c6a 0x8c72080ff1ac6 0x160409a8a3f18ca 0xb140028007042e) (w 0x45c207fc02b10ce 0x23bc3bf413591d2 0x6dc75d8e7b0702 0x1dfa0e8c58105ca))) (q (q (w 0x120c76942179a8a 0x2a9c162c69718d2 0xbec3338c650b2e 0x1c2a2866b0946) (w 0x3fc0e8802b1da2 0x178c16243058b02 0xfc48a983051ad2 0x85c2dc823d074a)) (q (w 0x151433586670946 0x74407f85811ac6 0x55c88e8a9e842f 0x4bc13684071972) (w 0x39640108bad025f 0x35a470b85bf0bc6 0xac7688d630bde 0x9b62c080ff03a2)))) (q (q (q (w 0x2a9c2df826f025d 0x319401180270b2e 0x1264768843d04da 0xb3c1d2909f07e2) (w 0x17bc2dc823d037a 0xac0e880ff1ac6 0x4be2c082fb042e 0x55413884b3081d)) (q (w 0xb245038663090a 0x39cc2f083ab00d6 0x2cfc8b481fd0486 0x358c097837d1a8a) (w 0xac0e880ff0b02 0x85465f412f842e 0x24dc23f8aa70bc6 0x3fc2c080b1025e))) (q (q (w 0x856167909e825f 0x4be434812f10e9 0x1a7c56789d70015 0x186c0fe8e730d2e) (w 0x1f5417d84351d66 0x160401581d1093a 0x9b601a886c842f 0x85a137c02b01fe)) (q (w 0x358c097826f208a 0x4be43480ff0b02 0x4bc3728f4914c5 0x1ba207fc86901fe) (w 0x4be0158f491412 0x3194144843d18d1 0x3aea10bc58105f6 0xb3c24a426f9736))))) (q (q (q (q (w 0xe94002900e858b 0x385c51f82190326 0x21ba164c5811ad2 0x19c449c4305893e) (w 0x1d4c11a8d20881f 0x1a3c4b8884b02ae 0x396443c82570ce2 0x21d42c08a3f077e)) (q (w 0x8640c9802110ee 0x35a42df8e1702d2 0x13a2270c8650056 0x21bc274c6e7093e) (w 0xdf46b485e10756 0x197c24682de8b67 0x23a48b8832f0b62 0x16042d984e10d5e))) (q (q (w 0x12366b48e170432 0x19ac36282cf092d 0x16d42dc847f0cca 0x854335447f8b02) (w 0x16d423f823d060a 0x385c10c848d0b72 0x1bb210ac5811ad2 0xeaa23fc06b1c7a)) (q (w 0x4394343448d86c2 0xf143308e7303fe 0x12340058365087a 0x19ac163847f1762) (w 0x85401582fb0cca 0xdf469285b701f6 0x11fe18285810b6a 0x7f45fa86bf167d)))) (q (q (q (w 0x16042cb8e73042e 0xeaa10bc6650056 0x427c10b83c5140e 0x85407d847f060a) (w 0x55210ac86901fe 0xfcc1e486610176 0x35d416382cb07e2 0x2cfc75a861b021e)) (q (w 0x231405dc1fd03fe 0xac33585810dce 0xd437642178cca 0xf1410b43059156) (w 0x85c05d8e72842f 0x19942c083050dce 0x199457b802b0cd6 0xb3c2c88b1e8177))) (q (q (w 0xb2205dc66b0176 0xc1c1d38441026a 0x64c0038581147e 0x385c0158d690432) (w 0xd437388aa826b 0x1104003913e842f 0x7fc34386610792 0xe141d283a9118a)) (q (w 0x16d469281c1058e 0x85c09a80bb0b6e 0xac2c086650cd6 0x199c2b681528177) (w 0x4d616382d305a2 0x7fc22086870cc2 0xfac1b288c5000e 0xb241d283a907de))))))) (q (q (q (q (q (q (w 0x16d401584a11f4a 0x85e2c085b70382 0x231463481ff0d0d 0xb241d283a908b6) (w 0xb1c251858115aa 0x2ec10b86ed0cce 0x16dc0e085b50056 0xfb47d242178b02)) (q (w 0x110409a8c688433 0x44fc0ff8007021e 0xea41f883f3118a 0x16e411e81bd074a) (w 0x43e250802b0b02 0x7f473983c51189 0x1604164810f167e 0x2ec10b886f0056))) (q (q (w 0x44fc1d38048821f 0x2b7410c8009000a 0x12625085811a4a 0x219209ac525205d) (w 0x15d40ab8875141e 0x165c1e183bb02d2 0x1b4c4a485e50b2a 0x4d41d585330dc2)) (q (w 0x1242dc81990596 0x23a44378eab0dc2 0x2ec2c0810f15ba 0x9b443480ff042a) (w 0x126434802b042a 0x3cf44be8ac7025d 0x2ee2c086e50baa 0x2eea087c4a110dd)))) (q (q (q (w 0x13ac6d583ab07de 0x6f63428d36825f 0x156409783150a1a 0x4be01585810aca) (w 0x219c44490dd081d 0x85e0b182f2842b 0x219c10a87f30d25 0xc5469b866f10d6)) (q (w 0x127c87b812f042e 0x3964014820310de 0x42342df85d902d2 0xac6b48e171c7e) (w 0x21dc2c08c831d72 0x4302014c10f0176 0x2f0a097c5971fba 0x127c2b0856b0c66))) (q (q (w 0xb2c0de42158dd6 0xc541f885b90756 0xbcc2ba8bc31346 0x6f6002802b0b02) (w 0x25c210cc1630629 0x12343038643048e 0x2c7a163c66f0d0a 0x110416583a91f4a)) (q (w 0x8641638c690602 0x2c7405d81bd02ae 0xa1c7cc85bf22d6 0x175c1b28005000e) (w 0x17641019125042a 0x320c01586eb025e 0x31a20dec581093e 0x49210ac685095e))))) (q (q (q (q (w 0x1104286827305ea 0x44940de8565042a 0x3e641b28287000e 0x4bc2ec85d70406) (w 0xac24f86eb22d6 0x21bc05d85811906 0x2ec43b8029021e 0x1c6f7886e800f)) (q (w 0x1e07f88690092 0x21a4003826f03a1 0x20742448380800f 0x1b1c16b80298cba) (w 0x3aec0db82e520ba 0xa416e40499dc6 0x3aec0db82e505ae 0xfc40db89c48053))) (q (q (w 0xa41208b3f22d2 0x1bb205dc2e50092 0x83c2f440ff84da 0x3fc0e782a908c6) (w 0x43da087c4a30dda 0x197410882a9041e 0x1241208b3f103a 0x21e2097c2e50052)) (q (w 0x7c09490dd165e 0x3c409d8ab10016 0x197472a842901ee 0x15b4014821105ca) (w 0x1b9c43b8ebb0ac6 0x3aec250886b1dc6 0x22bc76688b08253 0x91c014831b0252)))) (q (q (q (w 0x21c477186e710ee 0x844087812f0253 0xe9475d8ee305ca 0x207432e865522d2) (w 0x1240148241167e 0x7ca05dc0bb000e 0x6dc05d8f6d22de 0x2cfc40e865d1caa)) (q (w 0xb9402480290482 0x2a6409480fe8093 0x2ac487b86f9003e 0xa42448ee301e2) (w 0x27fa05dc2e51d76 0x6dc17280bb1eda 0x3d4c47e8337009a 0xa402489ab0b6e))) (q (q (w 0x12600382e5036e 0x21a205dc1b31e31 0x236400540498092 0x3fe1738ecf061a) (w 0x1242087ccad1661 0x3f1c1b4850f084e 0x4a626687631e7e 0x219a097c4190af1)) (q (w 0x31741ac41bd8ff2 0x2c9c82888491e6a 0x208c42889b304ae 0x41543388fc70f96) (w 0x8d45de41cf8122 0x12f42b385691706 0x1fdc6ac8bd313a6 0xb8c2e08a691532)))))) (q (q (q (q (q (w 0x1c1c43c8eef0502 0x7446ca898a83a3 0x219412b82e30502 0x7464348049000e) (w 0x219c107c7f910c9 0x83a0e8c04903a2 0x2f1443c420f8092 0x21ac53481690433)) (q (w 0x162a137c8670e0e 0x211426d87ff08aa 0x19c44de80ab21fe 0x1a2443c886d06a2) (w 0x21e2055c0bf0b82 0x10a42e08865039e 0x1c1c13780bf0156 0x21ac024820f10ce))) (q (q (w 0x1c438886903a2 0x21c426d8fc68157 0x127c4368429000e 0x73e05584a110d6) (w 0x88c0b483031541 0x206478a860303a6 0xbfc31783d50ef2 0x219412b874b1046)) (q (w 0x83e0b48a6883a3 0x239c04890cb017e 0x5b410c409186a2 0x1abc3cf8f351306) (w 0x24441181d1164e 0x95c7e384d7098a 0x6f421485c110ca 0x21b40e7886310ca)))) (q (q (q (w 0x128424f886b10e2 0x124003859f0156 0x2acc2bc409190d2 0x1d2a055c1671a36) (w 0x13f40558d210fba 0x127c274817106a2 0x2194438886b10c6 0x12400388670162)) (q (w 0x6f604888770dce 0x15fc43e807b10fd 0x1c0de82e31ec2 0x21dc37388690092) (w 0x3d8405841bd8122 0x346c1d541cf85c6 0x55c0ac885b16b6 0x21c443590dd1362))) (q (q (w 0x127c433811310ca 0x6f40e780b109d2 0x1b9c4348049000e 0x21dc4d2809110ee) (w 0x266c42640918122 0x12f438541bd82e2 0x365400541bd837a 0x33fc18182fd0e06)) (q (w 0x21d20e7c28105c6 0x355c74a40918122 0x86619a8b6883a3 0x1d9c40084cd127d) (w 0x4602137c7691366 0x32f43764273987e 0x264c6cd82728553 0xd443b42738a06))))) (q (q (q (q (w 0x1c438886d0ff2 0x21a4171886710ea 0x32d2163c04910ca 0x218c43582cb8a06) (w 0x2fc06080c5059f 0x31c06682ce85a3 0xd4443542cf817e 0xc42169c3492136)) (q (w 0x21c412b817100ae 0x254c11581ac85eb 0x1bf43a282571416 0x21dc16782d10b3e) (w 0x21d400388710ff2 0x219c163804910ca 0x8ae327886905c6 0x3a7a169c2d310e1))) (q (q (w 0x208c54781ad045a 0x163c40288e70ea6 0xbd437e822b0e8a 0x95c0b8859f05a6) (w 0x21dc16782d1017e 0x21d400388710ff2 0x219c163804910ca 0x12620d6c86905c6)) (q (w 0x34444b6837d0a7a 0x8ae32e865b22aa 0x21ac167d0651f1d 0x2a7c4d842d190e2) (w 0x3d0c21a827285a7 0x6b416982d108e2 0x21c43fc825710ee 0x21d4024800710ca)))) (q (q (q (w 0xb1c43482e310ce 0x9ce30886ce835b 0x2192163c0fb1b95 0xd444f042d18092) (w 0x1704266906d0f92 0xd4454442d390e2 0x2a7c05f898b10d6 0x101c0ea8b8710c6)) (q (w 0xa0443880fb039e 0x12f4577875c85eb 0x19aa115cd110456 0x8ac51b4301835a) (w 0xb3c18880bf21ba 0x3ec433817104ae 0x3d44169887706a2 0x3ec76981fd0602))) (q (q (w 0x21a400382f510e2 0xb4423881ad10ea 0x9e418f89528457 0x21ac1c6886c859f) (w 0xb443fc887685a3 0x21d400380490456 0x21da168c00710e2 0x21c447182f58162)) (q (w 0x21d411582d10886 0x19344d042d1800e 0xb444324301934e 0x29f42aa42d18092) (w 0x21e420385c10a2e 0xc161c6887110ee 0x219418281cf153d 0x1ec43541cf90da))))))))) (q (q (q (q (q (q (q (q (w 0x21b42518eef0dda 0x29ca0e7c867039e 0x2a841558169017e 0x380c7cd43058502) (w 0x143c28886d70bde 0xbac23d88dd07a2 0x38c18b820301ce 0x2fc1ab8a9903aa)) (q (w 0x25544138eb1089a 0x20fc422884711da 0x170418283030d2a 0x21c426684290502) (w 0xbae43b82810432 0xc1612b84070fe1 0x2fb443143179102 0x21ac680831706b3))) (q (q (w 0x2ecc17582810432 0x21b45d9887710ca 0x8ac1688867039e 0x21a40248007035a) (w 0x3c6a024c8750122 0x6b62e088e711ea 0x126048804910dd 0x106c851801f00cd)) (q (w 0x3e1c6b8409180ee 0x195450c40298052 0x21ba0e7ceb90c0a 0x2c210cc049163a) (w 0x39fc35c422b9be2 0x4284484881720a2 0x19c46f8886d0852 0x1e740b8861f0b3e)))) (q (q (q (w 0x21dc3ee88510f96 0x219c43583510456 0x39c4432800710e2 0x12443786eb0e12) (w 0x34fa10cc21905ca 0x195436786d10ab6 0x1bac6818eb90c0a 0xb4410c887885a3)) (q (w 0x866434804910de 0xb4642287ff03b9 0xbae21485171575 0x15c3d087911a19) (w 0x2bfc3e18519195e 0xd44484844d1576 0xbae26682eb0ce2 0x20041cd80571ffd))) (q (q (w 0x45e218bc3510f42 0x1cac728855111f6 0x245433885171d5a 0xe06424894b107e) (w 0x44d40fe860907c5 0x18c0f7438581ba 0xf262f6863e874f 0xf462dd81e31605)) (q (w 0x21a410c80690589 0x20ec63d896c858b 0x200c4ef8b0910b6 0x269c0ee80bf21ba) (w 0xf561a888670af6 0xc061a881710601 0x181c180910721b9 0x21c41ea8d631906))))) (q (q (q (q (w 0x219c7af821910ca 0x1c02488690e12 0x199424e887710d6 0x21a4384826c87ab) (w 0x7f413187c484db 0xf54136887687c7 0xf5619b902284db 0x192c32782d10d21)) (q (w 0x13341a8826f1fc2 0x21944388f5102e2 0x19947af8219000e 0x21a4384886704da) (w 0x422c0ad8e8a85a3 0x316c65386f71036 0x1fac82988450ffe 0x2b2c348874b0f96))) (q (q (w 0x193c32581710536 0xfae7f0827b0ca2 0x1fc2f789e707c1 0x3e046b183f918c6) (w 0x1c7479c87570df6 0x173402b83710e36 0x163465380d10692 0x2fc7f78c5b03ba)) (q (w 0x9ec32781710536 0x135426884bd1fc2 0x128c22183eb0982 0x1c43884710a8a) (w 0x19941688f5f10ca 0x167c434870910ce 0x8ea03fc21904da 0x41dc6338c8d0492)))) (q (q (q (w 0x1d4c4ef9053194e 0x1fc402880311ce 0xfac26884d50982 0xa6c7f0865104f6) (w 0x1c2443381710b3e 0x2194003887104da 0x151425184431ebe 0x21a416884710432)) (q (w 0x91c5d3407f8cca 0x41dc61b80190736 0xf540244019801e 0xf6a0eec8690432) (w 0x8a462e8a5706d6 0x236c34783b1063e 0x77443c86710a2e 0x1e844a587831096))) (q (q (w 0x1da44cd8a65122a 0x167c03f87610ece 0x1c43882d10c3e 0x1fe13680490432) (w 0x16ea0eec9971b35 0x340211dc60706fa 0x2a136c28119fe 0x358c17d86371eda)) (q (w 0x456403f82190092 0x412a168c86905ca 0x9bc422829312aa 0x133443381710d22) (w 0x2fc107858e84df 0x1ffc50d8a110c9a 0x9bc348884512aa 0xd4410c84cd10d2)))))) (q (q (q (q (q (w 0xb42107c67110ca 0x6dc137cd8b0cba 0x21c2168c86905ca 0x1c43682d1041e) (w 0x216c1348090841f 0x29c46e683ab13aa 0x1e0c07d8a0721be 0xb144fa823b037a)) (q (w 0x21ac88b8b05086a 0x1c4388f5110ca 0x83c02488690432 0xa454a409190da) (w 0x12403f86df0053 0x9bc43481b705ca 0x24443482e5036e 0x124511807e8123))) (q (q (w 0xa2048c091037b 0x1b7c43482e5036e 0x244024847100fe 0x194483084788053) (w 0x28947f0829b06aa 0x214c3a98a650fba 0x6de0b8885910a2 0x317438a833d1675)) (q (w 0xf6441f87490fd2 0x704073800b001a 0x44bc2dd827d0332 0x2b4c238861f0b3e) (w 0xc7c18d872b10c6 0x3ab42f78d6311b6 0x1c4348871036e 0x3a5401488650886)))) (q (q (q (w 0x2440de85170ce2 0x17fa0e0c0490432 0x77425e83cf16b2 0x3bcc331800b1b36) (w 0x197432d857b0382 0xc6c18f85ef1ac6 0x6dc46d8ead0e56 0x110c438886315a6)) (q (w 0x12430f80070b3e 0x145c74a807f10d2 0x6f433882190122 0xf62003c02910ca) (w 0xdc441f80cd2116 0x13343eb86910eca 0x187c2cf800710d6 0x19c404885170092))) (q (q (w 0x128a003c1bd0432 0x19ac10c854504da 0x218a014c86905c6 0x1c43380291d2a) (w 0x11c428b81bd0ce2 0x1b7c43c82190122 0x21da003c04900fe 0x1992014c07b1d62)) (q (w 0x16c65040498dce 0x133c46389eb085a 0x23a03fc40702b6 0x38548738e290046) (w 0x4502047c5811372 0x29d2048c37d0a7a 0x6de2e088e711ea 0x6f621a849d08cd))))) (q (q (q (q (w 0x37489a8b811b1d 0x185c12f88b88383 0x44d434181b30176 0x83e0e080dd02fe) (w 0x6cc886825f1795 0x37fc36b421983fa 0x83e173820e84db 0x9b2137c1dd192d)) (q (w 0x363a136c6110a82 0x37489a82ab0cba 0x342458142c585ce 0x14e42a083310756) (w 0x1b7c3028ca52046 0x79455642d190ea 0x216c03b9085012a 0x24d409b8149210e))) (q (q (w 0x143c18d86cd0662 0x5262a085390756 0x2c18a80d51e71 0x18403182211d6e) (w 0xef41df81e503d2 0x26e404d80950776 0x218a03bc0770cce 0x196c5f680bd01aa)) (q (w 0x3adc438800b0cba 0x3d2a04dcb1f1d12 0x34ea05ec863153e 0x52c4388adf01ce) (w 0x20463488ed1096 0x2c178876114ca 0x36c06a812b052a 0xbcc08580bf08ba)))) (q (q (q (w 0x58443386890406 0x11742d780ae8257 0x2b54093809b08ca 0x1dc6158145027e) (w 0x1d409581ff04ca 0x1a2423882b302c2 0x19944dc886704ee 0x1de280850f000e)) (q (w 0x1a6a04dc25b1645 0x1b0443885bf0b02 0x218c54f84d517da 0x1b2404d885b00ee) (w 0xeac0a48b7d0c26 0x11c428785390a82 0x1de33382d1080e 0x94c00b884f0eb1))) (q (q (w 0xa541498321063a 0x29944768341068e 0x15543fa87e90f16 0x1c82057c40704ee) (w 0x94c19e824d0aba 0xd248b3412b8eee 0x1404102846d0e42 0xeac2f786570d06)) (q (w 0xc6c1368b7d0da6 0xa4c05f812b067e 0x1e2c3bb8a65052a 0x219c13b81cb0b3e) (w 0x2a1c0ad80771372 0x21ac1688407153e 0xdc423e413f800e 0x1a6c438414581d6))))))) (q (q (q (q (q (q (w 0x19bc3158adf0b7e 0x2df436985ef0caa 0x101c19f831b04da 0x41433a87548293) (w 0x6ac3a0896b03f6 0x94c19e824d14a6 0x266c47987830292 0x51473a82950ec2)) (q (w 0x212c687854f0982 0x1e943e987f5105a 0x56c54f8a87027e 0x9dc0e5859f015e) (w 0xb4420389b910ce 0x4164358077000e 0x30c42e085c72079 0x39da0d5c2530d2a))) (q (q (w 0x12046ed848b002e 0x3e043d390b504ee 0x94c0d584d10a92 0x3420d5c5110a2a) (w 0x63a387230002 0xe8c88185c70c55 0xa4c00b8001103e 0x1e0c479899b052a)) (q (w 0x44c54381490f02 0x101c13b81cb0b3e 0x20b4288851500ee 0x21ac082884b0356) (w 0x21e416889b910ce 0x1fc44314149800e 0x1c42581ab0292 0xb4420389b910ce)))) (q (q (q (w 0xeaa0a4c879020a 0x9b481781e5875a 0xd04700831b0f4e 0x14440a4878b027e) (w 0x1c03b81050a2a 0x1de435887905a2 0x44138ad10c55 0x1a540ad88470256)) (q (w 0x1ddc26885c70d82 0x299414a8293002e 0x56c000410584ee 0x4143d383a31c02) (w 0x1ddc3c585150a22 0x299414a8293002e 0x19cc500400184ee 0x4b403841058982))) (q (q (w 0x30ac084800b00c6 0x1d410f82f3024e 0x9b41d540718a02 0x2a1c19f831b00e2) (w 0x55c0ad8a9f0256 0x404d885b015e 0x187c34481cb0b3e 0xb443c5829310d6)) (q (w 0x299414a80bf051e 0x101c003887904ee 0x3aba000c87905a2 0x13bc038c863153e) (w 0x10dc63480b90976 0x1a6c36286bf030e 0x16046918add0b2e 0xacc2df85c110e2))))) (q (q (q (q (w 0x21ac43c82d1000e 0x459c25640af80ee 0x4b61a485ef0c22 0x4b46bd858b10e1) (w 0x6ac23b412d8692 0x17bc2dc862b06d2 0x196c0058d630372 0x4b4237846701b6)) (q (w 0x2bc34786470c92 0x2014416884b080e 0x219c00087d30fea 0x218c0038f571c22) (w 0xb4443584bd09aa 0x3dd44c1413f90f2 0x1924129824d0356 0x402c347862b0982))) (q (q (w 0x1fd441680af0d2a 0x52620380070002 0x2fb443183030589 0x27420d5d0e710e2) (w 0x18bc42d800b048e 0x3ce442180db01aa 0x17bc6bd8d2510e2 0x191c0a48663025a)) (q (w 0x2a1c25e84d1027e 0x2bc03886950d1e 0x1fd4402882d1096 0x1dc43580010fa6) (w 0x3052000c4070d5e 0xda434a90d7097a 0x218c68080dd0176 0x19742bd85c117da)))) (q (q (q (w 0xb9c6bd8d2510e2 0x21c42df8e3480ef 0x218c26a8bed0d2a 0x184c0d58465226a) (w 0x1de1738f5700ee 0x83c438884310b5 0x252c03881c1030e 0x1dc4238849104e)) (q (w 0x101c000886705ce 0x27b2000c86b08e2 0x3ac0748a651b4a 0x219c419885904ee) (w 0x1bb44dc832315e6 0x1a2430f8545000e 0x1c643c85170396 0x1c203bc1871cbd))) (q (q (w 0x2c1443680018002 0x21ac33584a110de 0x15ec7a28d5c80e3 0x24546b189c311ca) (w 0x94c2f7862311ce 0x254471587eb0fd2 0x21e428b83230aaa 0x21dc3da86d9153e)) (q (w 0x1c30f840700e2 0x21bc3338b0510da 0x21ac2c2866b0942 0x3a541c28862815f) (w 0x21e443b85170ce2 0x2bc43a86df1aee 0x2c1443686670b0a 0x21ac33584a110de)))))) (q (q (q (q (q (w 0x18c43508e20815f 0x61c03b835d0b2e 0x21c42c08d7b21ce 0x12844378667015e) (w 0x157203bc86b0cd6 0x1e2c8a5833f044a 0x30f442c803901d2 0x21e41918af31cc6)) (q (w 0x9dc43b807105a2 0x21bc03b8867006a 0x2c14335886d0942 0x21ac0e580070b3e) (w 0xa54075918a80e3 0x29945128dfd0526 0x350c42c88530eee 0x21e428b832315e6))) (q (q (w 0x219c003827705a2 0x2654708407785ce 0x774619800b0a6e 0x664431915b0476) (w 0x19c41918e630542 0x3d4421a8d0310f2 0x21ac003807710da 0x1de30f82e710ce)) (q (w 0x21dc79e80351e85 0x1de173886b00ee 0x2be165899316ed 0x122c00b80c112e9) (w 0x280c6ed80391e82 0x456c0578863153e 0xc8c436843504ee 0x456c05740d5800e)))) (q (q (q (w 0x411406a8878825b 0x21ac01a886d1ea2 0x14fc619403590ce 0x375c43181dd01ab) (w 0xe9a09fc86b086a 0x3cac1a3885b048e 0x170434a884b0f16 0x2d1482685b110e2)) (q (w 0x56c29f80d50922 0x1bb4357813f09aa 0x21b47a884350faa 0xd443b854510d6) (w 0x4173807710ea 0x1dc43a803510ee 0x2454804400185ce 0x2ebc4f8883f0332))) (q (q (w 0x4ac14940358ce2 0x29941a0833f2162 0x400203bc2770f16 0x1a3c4bc87970b8e) (w 0x212c42c8653185a 0x109c32d803500ee 0x27dc33882770b3e 0x11cc6fe40778646)) (q (w 0x20fc2bd8777105e 0x2ebc01a90e11096 0x9dc03b8469097a 0xc8c4fb80bf0ce2) (w 0x139c1d5407790ce 0x10d45948cb51ba6 0x27dc05f807710da 0x21d443b88790646))))) (q (q (q (q (w 0x37bc73886e70dc2 0x219c000886f0942 0x72c00382e710d6 0x21b4008800180e2) (w 0xdc4a1917c80e3 0x1fac2e185f700b2 0x2a0453f8d5313d6 0x5741a88407160e)) (q (w 0xe4001405984b6 0x37f425582970007 0x9dc191877714ca 0x21e481d832680ef) (w 0x172c2e688751ace 0x1134326858b0b82 0x1ddc4aa87ff1296 0x1c42588451092))) (q (q (w 0x21c41a882e708e2 0x42668443011e 0x1c47ab849f10de 0x359c16988748257) (w 0x13340958baf10f2 0x3d5c24f886f05ce 0x40388443011e 0xdc3798cc88257)) (q (w 0x26a42168519001e 0x231c54083c113d6 0x259407f8863153e 0x101c1a884710b3e) (w 0x16442d80070646 0x35dc43a89b510f2 0x21c4173812b10ee 0x127c4378443011e)))) (q (q (q (w 0x4fe03880011eae 0x14c07f838300a1 0x405c57f88630a1e 0x216c09f8649118e) (w 0x26d443c835100b2 0x3d5c24f886f080e 0x4ac43b8d7710ea 0x110c047887105ce)) (q (w 0x3a42028c0710002 0x1aac0b485bf1bee 0x19542bd8b7f0bde 0xe0c0dc8f7d0b76) (w 0x133c431830d01fe 0x21d42038051097a 0x21c409588771aee 0xb9c24f808f10de))) (q (q (w 0x1c400084431eae 0x198c02084a680a3 0x65c0f686a503de 0x1aac34c830f046e) (w 0x15ec2f78df90b7e 0x3df42dd86550cb6 0x161400283830372 0x1aec5198dfc80b3)) (q (w 0x124424a850f01ce 0x864032408f8646 0x16b411b808f0cc6 0x6cc32d8867000e) (w 0x3fe2a486ba80cb 0x1e6c3c589150682 0x4ae1b483910f4a 0xc8c0d980650b76)))))))) (q (q (q (q (q (q (w 0x38343c14065800e 0x361419f8679088e 0x1942fb86231306 0x1a6443c82230646) (w 0x195435286ab0db2 0x132c25e800710ce 0x1962df8407097e 0x1a640d9812b0b71)) (q (w 0x2a0c01d913a8257 0x37f42558177085a 0x1dc70689e7104e 0x214442988550eee) (w 0x1aac3378de110b2 0x72c2cf83230256 0x4fe2038351097a 0xc8c6b185ef0255))) (q (q (w 0x15ec032412b800e 0x52603b885880cb 0x4fc33785871bc2 0x358c09585ef0d56) (w 0x171448f887900ca 0x161400384710b7e 0x218c1a8840700b2 0x12f42668877099e)) (q (w 0x1c4028800110ce 0x191c891882080b3 0x37f2032cdf90c4e 0x20141bd87770076) (w 0x15ec3ca858b151a 0x17bc2fb8d630ef2 0x101c003859f00ca 0x121405d86988077)))) (q (q (q (w 0x19ec49b915f0d52 0x16401d40658db2 0x144433847106a2 0x19443c84bf0996) (w 0x133443b84cf10c6 0xee03884bd0002 0x8ec02cc2710755 0x399418c85db0366)) (q (w 0x120205dc0710dca 0x28b40a5816902ae 0x2c1d580f30212 0x90c30a8dbf04e2) (w 0x1a640d982370482 0x2a8a095d1570b02 0x28b435581690292 0x1642c083230bc2))) (q (q (w 0x4ac238861b0366 0x2cc202cc2770646 0x1ddc3c0885901fe 0x2c7c0cc84ab11e6) (w 0x1641e7837d0f4e 0xec4388d7b0bde 0x21e419180bb10ea 0x12fc43b886300ca)) (q (w 0x426684cf0996 0x1c028886700e2 0x15ec502403b897a 0x23d4706821f185a) (w 0x12ac501876f02ae 0x19c413b819903be 0xc8c43a89f7017e 0x39c6ed405990ce))))) (q (q (q (q (w 0x36fc0ab855f1ee6 0x16dc11b861520f6 0x9dc2c091571d6a 0x1c191804910ce) (w 0x3fe24f86651be2 0x1ddc6fe8beb0955 0x2b7c774884b049a 0x111c02c80ff10e2)) (q (w 0x27dc05f80c5019a 0x167c6f8866b10ea 0x12f400084430396 0x219c038849f0092) (w 0x218c00383230ce2 0x127c024887714d6 0x401d886f00e2 0x1c028886704ee))) (q (q (w 0x3fe1bb887880b3 0x21dc535886300b2 0xec437849f0092 0x219c13b80710002) (w 0xee25e800700a2 0x34f202cca9d00e1 0x1ec443888750892 0x15ec2c088451bde)) (q (w 0x21e43388035175e 0x9dc038849f00b2 0x14443380010eca 0x37f201ac03b000e) (w 0x2ebc42587770006 0xaea02cc3231cc6 0xe13b82bd0006 0x1d94425812b8eee)))) (q (q (q (w 0x11c402888670076 0x4fe003800100e2 0x11341a48d692199 0x16fc324812b0f8e) (w 0x1d9409f86950d22 0x11c402888670076 0x4fe003800100e2 0x17043248dcf10e1)) (q (w 0x212c34a86910b7e 0x359443841498f8e 0x21c20cbc5bf0b82 0x11341a48e171f8e) (w 0x1a5442289550c92 0x29941498169032e 0x408c43a82770292 0x16443c813f0636))) (q (q (w 0x403884710eca 0xec01a886f000e 0x20d5c05110ce 0xf7431541b386a2) (w 0xd3c2ab8521067a 0x1ecc0d98c8717e2 0xc8488090b507be 0x209c4228955063a)) (q (w 0x1a54424894b108e 0x29941498169032e 0x408c43a82770292 0x16443c813f0636) (w 0x403884710eca 0xec01a886f000e 0x6ae0d5805110ce 0xf142f582051f6d)))))) (q (q (q (q (w 0x21c42c08e170b2e 0x299414981690356 0xc7481188750292 0x21e409f831b0642) (w 0x33401a886f00b2 0x11c40e586890eca 0x219c000827700e2 0xd601d800700a2)) (q (w 0x14d403582f71ba1 0x247c1e18d68827f 0x3c0409f83ab0bc2 0x24ac2c0807115ba) (w 0x19fc1458c68827f 0x21648a4844c8293 0x16dc2f780770f8e 0x319421e814911aa))) (q (q (w 0x28b46b481690692 0x219c23880070bc2 0x160401d800100a2 0x21e4495807122ae) (w 0x6ae01a8877027e 0x2e405a850f02a9 0xeac42c806b0d76 0x90c30a85ef00ee)) (q (w 0x235410185b70482 0x624005843d0292 0x11c400082b302d2 0x1c48ab858110ce) (w 0x4fc43c83231256 0x3c5c2db406b800e 0x21ba03bc8d50406 0x378441a85ef1af6)))) (q (q (w 0x113443186490d32 0x1ddc4a189c910b2 0x3e540cc84ab0ede 0x8c03b82010cfe) (w 0x385c1a490290016 0x4fc43c81ab00d6 0x110c2c091571256 0x144433800100e2)) (w 0xd443b803b000e 0xd7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15503532116),(1,93694924242954495960981525),(3,1892406),(8,11342110805),(12,7221349997035722350256891787124741),(14,7674638256168252850309),(20,1531277205459083284),(21,127008962437301),(26,15503532157),(29,15503532125),(36,16980386008),(40,15503630505),(44,2576175533993429202830646627966997),(50,77078356093386381552066717),(52,127006949040225),(53,131956899356841),(56,15503900841),(60,224851335888900),(61,16979255381),(62,7220817623877866079342034374049838),(63,279804977834492405168929579037),(67,12654930343813439741990),(68,1148538315932745878),(69,68010157747887788702957702),(71,534855084482612858585163948085),(72,127008023158991),(73,15385071001765033975876),(77,508960090515701777),(83,28715161434176124608938005),(84,29319919527919614859722784),(85,633893310309017319552083796113),(86,1589824000480419869),(87,9335025397028340605062),(88,16980295892),(89,9445881522747860172957),(91,8302021207809422663822),(93,9335137995815587750045),(94,702630267856863294),(103,1918587496001439842308),(105,92914571714612),(106,1148544913069760644),(112,98966516703367),(113,57732997103667068974366868),(127,1013430876934217854),(128,243207025469734916),(129,1531274456545656883),(130,563003286044237904),(135,96718751551125146785382432),(136,945894393560868001294238335014),(141,12618144956902162448454),(142,846777896962129972),(144,62870636581021727692275848),(148,65289926922153753148399701),(149,130869393196104343083196437),(150,76473081459283080420933789),(151,77379554481080115515359377),(153,8228238735114278961292),(154,1153061707440677054),(156,68007870329103000978653317),(158,563012082338471968),(162,1540282755446136839),(188,217714912608302),(190,224857711657009),(197,828761848849604741),(203,1040421682265596013),(207,17531453724441157293981700),(212,17531416839961858464342022),(214,1878069771674361892),(219,15385147569556373078084),(222,120960709206212),(223,5111761503278687623641125252153512),(225,8781690634856698331304),(230,1950092727203307561),(231,1153061708514517217),(232,309514329740872988336284999702),(234,828762948898046100),(240,3514711),(242,14631419981),(253,216057927548972),(259,13134568224772871036973),(261,99516339626118),(264,12819341489),(266,8523427207879213932722),(267,623989789994563116373902524556),(269,85770296336469),(270,8892362092102117138638),(276,1720550988039798831),(277,139104395993300),(281,7464659664470876181167615053733896),(282,594274089346039146732810502280),(285,1085494518219399334),(286,9372026980363782439110),(287,38388006967749042118574128),(290,7010555477762455486575),(296,13577366650331427348521),(300,508966136084504593),(311,68916741670855888661094548),(312,139102919516317),(313,9445881521098727342287),(318,1022421581367271574),(326,1153061709319733439),(328,34156213174251582665654304),(332,4612100396325907234836),(334,38387896201704660860977207),(336,563017030140674077),(340,636377351374767262843121623218),(346,4686035998007800537143),(348,23689936928),(351,886458768070675109866157563942),(353,15101001854),(355,972895731106570423),(356,5152356033651396723422930847301800),(357,1139528917520195732),(359,4685927890723740713001),(373,2576175535504918568281857581514793),(374,15643388447749059264538),(377,623988277361513036796581281932),(378,14363033724),(380,76774980719648480066453646),(382,103366375415941),(383,1657456615542866028),(384,454910295165706260),(385,103915996954781),(386,563012082338177053),(387,76171182113334441092489349),(392,34155733378734739530481672),(393,113260906021007),(395,1052286816051061345318722977833),(396,9445872508950931685533),(404,38387896273771052065546287),(405,945882303675396962261567692846),(407,140200551833772),(413,1144045709810942134),(428,702630268930662497),(429,99143871148965503710101574),(443,1148541614803320989),(444,3800421137435417001991),(448,7727912533544329311166093605920800),(452,14056914439506230026321),(453,4685936921012873895977),(454,1139536064345866327),(462,9445872513898264248477),(463,12839492374438441811996),(465,224306412503116),(471,1130504123529347222),(472,114860939934234693262360653),(473,1711436586065436741),(474,13429734148748914237484),(476,436900847075967008),(483,127008962617485),(484,623994626362140554120622637231),(488,633898146676437105469027721385),(491,28715308972093318854197292),(495,224854020571180),(497,77380550699847784177459345),(498,9408979020802640289975),(500,7637744768020833730696),(520,8892344075504718643407),(530,12416524340),(537,841827035328706507723679875078),(540,68725181423645),(543,38388006967746290587664416),(546,1724931989905834064),(551,8707894643667500302468),(559,65289853495511063534657671),(572,846779399838072838405339791364),(576,279252317310844960),(581,279252317310812180),(582,1031444175261311109),(583,8191178622027588354190),(596,8080633258976881049740),(597,1396185707164639270),(600,1860020734655873062),(602,1616862092596797462),(603,42207877481547381159018757182532493448),(604,4685896367175616561172),(611,1139511873009221686),(620,1130507972356915350),(623,29017651170518961356374044),(625,34156213124710336557350944),(626,42207857216473472451675564511300223122),(632,1153060607526084765),(642,9445872513899338244253),(643,1135030266232471759),(645,1135030266232430748),(664,68010194893606654997430422),(673,1144037465621446861),(713,1139527816062607517),(717,633901773896662856317873365173),(720,116561924366471),(721,33853944789819433645621292),(722,7261637493191042687327402715832418),(734,959367338091946117),(744,479138676634410564464328488649847199858720),(745,37480722248663321169739820),(750,1153061709319905493),(767,33854018585804027250196524),(779,140204511453359),(780,1080995317645107374),(784,4686036006804967432279),(794,567040615673338726914988613673),(796,140204712886460),(800,1391672764910026839),(844,139100905914525),(846,12416639028),(854,175932330221630),(856,9371648620261259255829),(857,12101573072442370629639),(862,8191178622027387027601),(864,4612172460519632535584),(865,178676679950412),(884,1139543212245549244),(887,213856219611140),(888,34156139364759487774007332),(889,216055242866692),(890,1585329197751697440),(891,218254266122244),(892,7342632904285098229892),(894,222652312633348),(895,9445872508950931742894),(896,115759333264102050753159255),(897,846777897163399315),(898,1878069770264682516),(901,15385147562958699012137),(902,1445717610041311280),(903,4612235510914550038560),(907,7010591510958058078358),(908,9334881264245931221125),(915,3252503),(916,116561924366473),(918,1153054011731607725),(919,3318043),(920,3416349),(921,3547421),(923,3350817),(924,14315123785353289572356),(925,3252517),(927,3350821),(929,3252519),(934,1589797059492626440),(935,3481897),(936,4169401036213244305413),(937,3547433),(939,213861052039244),(940,217707194990636),(941,11363649242107861958661),(946,563000536660877332),(949,1333091880732508177),(950,572019281996030039),(952,12581143367518601535526),(955,3547447),(957,220458121805900),(965,3547457),(966,3252549),(968,3252551),(971,218259904036963),(972,1472723810951274502),(975,572019280922140720),(976,3481929),(977,1481744757457207334),(979,222657145061452),(980,572019281996005463),(981,217709342736460),(982,3318109),(983,31133049903827740552118294),(984,1896082519909613618),(986,77682819043730490698145949),(987,33853465129440271045066768),(988,17181368372),(989,940903648830014760769889140861),(991,1153060608063275196),(992,3726548576804270317600),(996,4612194980717128228946),(998,39881687884476586251552676431021219910),(1000,1544804499565822014),(1002,17181630677),(1003,4686035998007800537158),(1004,1477234009259409416),(1005,1387155418165714973),(1006,1878056574514536489),(1007,7674566190327542120583),(1008,4649011904371877331020),(1010,93089243672388033121927172),(1011,11363433065476853497862),(1016,563003285104361501),(1020,563012082606710825),(1022,77380550699847784177729740),(1023,3449189),(1024,3481957),(1027,31133566489221897969254408),(1029,3449191),(1030,3481959),(1043,3481969),(1044,76169374120719644240347284),(1048,1396198906136027189),(1051,1153061709319733421),(1052,139103053717710),(1054,9408668240540568223894),(1056,72845455256526777952116878),(1057,1657393389933207569),(1070,11437373169107428777991),(1123,4169419077552741957661),(1127,1540287703718486098),(1128,12618036870511105556559),(1129,1878069771338817604),(1131,855785096552554646),(1133,1720444885033271358),(1135,6383316631413488566420),(1136,114860497212369227316109380),(1138,1720444882952806462),(1139,3416421),(1141,9408812373322977894598),(1142,3383639),(1144,3800452665382459850760),(1145,3383607),(1146,3416445),(1147,940940827135494306750597283869),(1148,169328482099236),(1151,14093884496544566927422),(1152,1153061708313116883),(1153,1139534415213011077),(1154,4612235513113439019090),(1155,68010194893611054185111712),(1156,4612235513112969232461),(1157,117108525670534),(1158,833265998501306502),(1159,13209409119247152169047),(1160,1080933736470290519),(1161,1531274456680013844),(1162,3383679),(1163,3137917),(1164,3121521),(1165,37783101322569310590861380),(1166,1603349094557589540),(1167,140204713017564),(1168,8744711522236567945300),(1169,1612349146651205702),(1170,7859114702455671259283),(1171,572025878327255088),(1172,33854018585810625662386222),(1174,571997517196758420643420373124),(1175,3137889),(1176,1724931989905735712),(1177,3800421139085556629524),(1178,17114325164),(1179,17114833112),(1181,8818584118607547416748),(1182,1148519072331514006),(1184,1148519072331612310),(1185,3416405),(1186,34156250045217882449068076),(1187,828760198038405174),(1189,3514721),(1190,2892097),(1191,1445708813008764960),(1193,3726521555206640369705),(1194,3449173),(1195,123709488251030),(1196,51509349549918677013035279974718914564),(1197,1873550777474744352),(1198,563017030878871584),(1199,6494006103054195196039),(1200,9445881522747860590773),(1201,1720444884831944759),(1203,38388006895679899450023968),(1204,4685981958111276490793),(1206,139103053660317),(1207,2629943),(1208,563017030878756896),(1209,11363649242107593523206),(1211,4169401048307872350216),(1212,1720444885033271351),(1213,3023207),(1215,4612194980717195272240),(1216,1855536379099480096),(1217,3320765255823988736044),(1218,999917329071644804),(1219,1139532216055480524),(1220,959370087072440467),(1221,117110136283270),(1222,824258248953725061),(1223,9445872513898734067869),(1224,175934678630432),(1227,121510330744989),(1228,105015844151461),(1229,3416373),(1230,77380661434356521609183406),(1231,4612068869479382556701),(1232,30528513261094473681895444),(1234,16980386005),(1236,29319845709414273399390228),(1238,9334881264245931221140),(1239,314465485176778209904411656236),(1240,4169419053360532946964),(1241,3514709),(1242,17114833080),(1243,138544975421525),(1245,38387564200851425773150249),(1246,1013428125940752519),(1247,3383655),(1248,2941285),(1249,1720444883154198590),(1251,1711436586065731629),(1253,222105241501740),(1254,38388006967750141026107440),(1255,38387564232372776082063408),(1258,8043753310768959438996),(1260,10773348923201055662093),(1261,279253417023815712),(1262,828762948898160788),(1263,3514697),(1265,4612235508163019161636),(1266,4612235508163019046932),(1267,3449161),(1268,2951794330158475034632),(1269,3579082725450399875080),(1270,572025879401316414),(1271,860288146155643045),(1273,3800443658184346435652),(1274,12415582260),(1275,38388006967723750129573908),(1276,3579091732649788833800),(1277,1396185707164614694),(1278,27649359904),(1279,100615448477828),(1281,571987392601571360),(1283,120411020517526),(1286,2287612460464636952584),(1288,1531279404817883156),(1289,1013423728363749521),(1290,1333156202632519718),(1291,175924612145169),(1293,1531279404817883218),(1294,8818584112558756855958),(1295,12545173129390964776980),(1296,567044848352715553701045698645),(1297,17248952444),(1298,3449175),(1299,4686035992510108131383),(1300,1724930340168548422),(1301,114860497536637747409420373),(1302,1139536614974398628),(1303,62871706505693199774892168),(1304,1153061709319880926),(1306,38387896201690914952200230),(1307,9664012297),(1308,3320765255821304053764),(1309,210467337800197687965095346180),(1310,38387896273771049448300582),(1312,9408839379524223475862),(1313,119311373705301),(1314,139100905971886),(1315,194072191664211),(1316,4612235510913610022941),(1317,8191322743263783526545),(1318,302206635342652659244911572934223169110024),(1319,3449129),(1320,1661854653530554376),(1322,959382182504931349),(1324,9445746396066402181280),(1325,9408924968811891458255),(1327,3800466178930859606048),(1328,846777897297813668),(1330,3547445),(1331,8449437548707872874653),(1332,100617461989524),(1334,140751918506168),(1335,1477242806694625348),(1339,4612172457767900258321),(1340,208915598639187),(1341,1878069770264944708),(1344,34155881083315910609518624),(1345,1477236208819634246),(1346,141295700902000),(1347,140202431127709),(1349,34155733486841473364394004),(1351,10920981453922841731110),(1352,1148557009375412428),(1353,31133566403654604560826376),(1356,828761849185280148),(1357,71333560125763489279221905),(1358,17114603735),(1359,10469777441),(1360,103366375415972),(1361,14094443002825301549118),(1362,104465887043734),(1364,1720444882952634419),(1365,69520835582720337681768598),(1367,38388006967746291124650022),(1370,113263389155483),(1371,508960090381336593),(1372,1153061709319880894),(1374,8449568153646822473861),(1375,11437445226701668032534),(1376,972894631594008597),(1377,15237402456538739040278),(1378,572025878327255072),(1380,62870636653085369849487502),(1381,1878069770264682532),(1382,8449599696438547423365),(1383,1126024165952250003),(1385,117110270566547),(1387,169333045501972),(1388,1445708812874547232),(1389,34155954870293305093259286),(1390,140203236565199),(1392,1139543212849496240),(1393,8080633274370245238932),(1394,14020097521898996146268),(1395,1148541614467752086),(1396,53332488298513),(1397,34155954870293305429254226),(1398,1441214007326539793),(1399,1878056576125411364),(1400,42540427933789595742189732397735125202),(1401,14093884498192760496183),(1402,4612172462718655848533),(1404,972895731307806868),(1405,69823804974949733726748809),(1406,38386863152510234679238678),(1408,4612235505416387600413),(1410,14430150840),(1411,193520556802065),(1412,1477234008655208465),(1413,1612349146651058246),(1414,15237506057473788264470),(1415,12544348967910376710164),(1416,140752589611192),(1417,8892267488468502978696),(1418,115465624213973144219402310),(1419,123710025187532),(1420,13245334264205454065726),(1421,140752589594808),(1424,66497856833787026402869393),(1426,196271215165548),(1429,1013430327178879174),(1430,1878056575655247892),(1432,1819630179841876000),(1433,77077913344508114605678737),(1434,4686035991410394767380),(1435,33249260460539738727956502),(1436,77380144799411771631329440),(1437,871547570167862391244243435552),(1438,42540407589477549259031706479166587036),(1439,1144046262788087982),(1440,38387490413869084560539692),(1441,1860043277261791270),(1443,108208269694890482143649862),(1444,8781474434586324025489),(1445,34156213174254881468710950),(1446,69521019982603231002017926),(1447,1387137825644060713),(1448,3800443658184345960468),(1449,34156213174254881670037540),(1450,9408969982263881269300),(1451,114859316620751259287593005),(1454,77380144799408473029337248),(1455,9445746394416664912029),(1456,1013431976379195590),(1457,37783433323425291303231529),(1458,7748415323678461416582051009650798),(1459,14020966716627682312237),(1461,7261949488229886841417075192561680),(1462,470472832268456805746699124823),(1463,846777897163235461),(1464,819750800968704151),(1465,1148557009375502524),(1466,8855473099851636269140),(1468,38388006967746292735410224),(1469,37783433377477284535599152),(1471,1022420481855627428),(1472,1022418282630906004),(1474,1477224662806372369),(1475,8523224525002509566087),(1476,1612349146651090982),(1477,169328750534676),(1478,7674638256168252801159),(1479,138551150108828),(1480,8449437547608159715461),(1481,72241804080033096134967464),(1482,1481744757457436759),(1483,828762948898250902),(1484,4685968442362444513312),(1486,1612349146651205670),(1487,4685981931720245878804),(1488,7748766889280406320438368174661726),(1489,13577375657532561612848),(1490,131951059410985),(1492,1720444882952609847),(1493,1612345298226176038),(1495,208915733127260),(1496,1031444175731146949),(1498,1139543212782469326),(1499,116558702747783),(1500,104465887043719),(1502,16107307089),(1503,1139534415213011092),(1504,4686035998008136097847),(1505,633897239723808981262551138464),(1507,1720444885033402430),(1508,9445881516150320775340),(1510,5192928280801130306443336580513926),(1511,1130533264211607716),(1512,1153061707238981804),(1514,9445872506201682968733),(1515,1153061709319880919),(1516,846777897163571333),(1517,4612194980717127868448),(1518,15385147566807594008612),(1519,3136320334185749331972),(1520,1477242806694608904),(1521,7221379674953011468425913254453316),(1522,309513120224685469469543284740),(1523,1878047778421514260),(1524,31131979875570177766735876),(1526,563012082607071261),(1528,1837530776884428881),(1529,1139540462862303411),(1531,8892253977669620867212),(1532,1148517422460141725),(1533,1022615853111144877463259627542),(1534,196266382622740),(1535,175929444081696),(1536,118209647976595),(1537,37480722248671019093557292),(1538,38388006895683750760792096),(1539,8707709976289488240677),(1540,1531277205727518788),(1541,12987079838376621506589),(1542,1612356293946564646),(1543,1153061709319692478),(1544,1148540514956067020),(1545,1477236208484007941),(1547,1026918033095172228),(1548,1153060607123431581),(1549,13208332681418425950249),(1550,8117540287063797440669),(1551,9335025395928627847325),(1552,1153061709319610556),(1553,13208440776058035019846),(1554,3136315816840482070533),(1555,9445872508949925068945),(1556,1148550411634614491),(1557,779215654804922503),(1558,1711437685778686053),(1559,564567156693371961605902041245),(1560,208915598639163),(1562,77078356133924276428005582),(1564,1148557009375387855),(1565,13208332683068834242601),(1566,4685909891718528278550),(1567,118209782145156),(1568,4612140935321771155488),(1569,1612345298024325127),(1570,15680304481935450497072),(1571,140204712845487),(1572,1819630179841286176),(1573,1135029716073300092),(1574,1603340847884836932),(1575,1153061708514320556),(1576,127008961830981),(1577,945824576877196547209141010476),(1578,15385048483766427336781),(1579,1612345298225651719),(1580,1153061709319626942),(1582,1711436586065633325),(1583,175930383753248),(1584,1004420926618452022),(1588,1126026915805282482),(1589,886432171481282706975266553959),(1590,972895727079120967),(1591,7342659925882862485639),(1592,14093884496543492988990),(1593,210015244632123),(1594,623989487689483388551901184148),(1595,1148557009375387829),(1596,8892262985418631422092),(1597,1085494518219399313),(1598,68916446482411162749247630),(1599,33853944789827131569438764),(1600,222105241526313),(1602,572024229194088480),(1603,1531274456948449348),(1604,1932097572630560800),(1605,31133566412661803815411720),(1607,1531339877957410884),(1608,8377269068685465818510895134269462),(1609,886432171481282684980134993958),(1610,77380587593332082769182908),(1611,8412688192243149996164),(1612,1026939476591943827),(1613,623994625845600194305648066696),(1614,9445881516151394664593),(1615,1022627332297918447693611843624),(1617,4686035998008270356512),(1618,1148550411634589793),(1619,3099179116718851145732),(1620,1153061708514443436),(1621,77380661380303427724550301),(1622,1824027674583752780),(1623,1783495277937418316),(1624,810733704968315012),(1625,1004420928631717972),(1626,120960709206164),(1627,140203907539157),(1629,1139543210634682525),(1630,1148536114828992690),(1631,140204713017532),(1632,126039925673816749930881092),(1633,13577366650332836921392),(1634,1080987069898653895),(1635,1130504673687797908),(1637,1751934893556162604),(1638,8523395679381877997718),(1639,1153061708312854651),(1640,1603340847884836949),(1641,140204712845495),(1642,4624854909797813294788254985568404),(1643,72846082454832482526281868),(1644,14905216937027835363350),(1645,1711436585126035547),(1646,563012082002665504),(1647,4612235513110284541984),(1648,38388006895679899986894865),(1649,29319919527918515213860884),(1650,226503556464672),(1651,38387195049768031000723464),(1652,3800484193329906098198),(1653,1080995317645164735),(1654,77380661434356521609445582),(1655,446504633733264354895377291546293881569321),(1656,1720444885033402462),(1657,1022439175701061830),(1658,9408974517204422500559),(1659,1148557009375371469),(1660,7674638264415596716172),(1661,8892267488468502978700),(1662,1153061709118578863),(1664,7859141737249454276765),(1665,17114734808),(1666,12987985061900917964832),(1667,1603350193599430733),(1669,119860794851527),(1671,1540282755446136851),(1673,1396172513025081391),(1674,108210298300759652438523911),(1675,13209345994085242626116),(1676,7261414632850921361004237825884236),(1678,77077507502626044578029774),(1679,881501563282706316697627066372),(1680,1333197440761012260),(1681,130857387729022),(1683,131407076188294),(1684,193520556818449),(1685,68625127698899583332016240310006505542),(1686,38388006967749042118557776),(1687,139103322177720),(1688,140202833780920),(1689,9445872513900143747292),(1690,77380661308242536427020448),(1692,31133418946813199999303688),(1694,4612194980717195395140),(1696,210565000568924),(1699,3984960646214528458837),(1700,69521204589670402033369222),(1701,8486475169637499846790),(1702,1035946675980648595),(1703,1612350795918622799),(1704,14093884491596093440062),(1705,34156213124709237045723168),(1706,30528956027997586645581844),(1709,62870636653085369849487496),(1711,34156213151733582917926950),(1712,1085493419445756077),(1713,130857387704417),(1715,17114734776),(1716,129757876101316),(1717,72241841135667322746634374),(1718,6457112614906776092808),(1719,100615448576132),(1720,12282159236),(1721,972895731307823254),(1723,16980517048),(1724,69520245219352135872135336),(1725,130857387728993),(1726,37480832969667857997201445),(1727,33249260510085932839911446),(1728,1544791303614152742),(1729,8265136760400524206236),(1730,571987392802979860),(1731,222855504344242878904793227270),(1732,14093884491595690663998),(1734,1585320400316006429),(1736,8449437547608159789189),(1737,7969961830873688367239),(1739,1603340847884836900),(1740,169328482099220),(1741,990910679573217413),(1742,139103322153144),(1743,1441221702901375008),(1744,3726634162789846261780),(1745,1441182120482775072),(1747,9445881516150320775343),(1748,9445881505701805949078),(1750,5152356033651396723421831469908136),(1751,162730472669201),(1752,9445881516150522241214),(1753,1148557008301646014),(1754,31132976175410886998548484),(1755,123709488275639),(1756,117110136283164),(1757,1153061708313141438),(1758,1153061708514320574),(1760,238047824592916),(1761,132503634845841),(1762,8818399452329718177942),(1763,77379554490087314904318097),(1764,1031441425005715589),(1765,972895731106570390),(1766,122060220833942),(1768,140204712902846),(1769,972894631594926228),(1770,30528992813381748808515604),(1772,1148536116775346326),(1774,1013430327178879111),(1775,1441205211233591313),(1776,1720444884832075831),(1777,17114603736),(1778,9445881507353825247377),(1779,999917878962176135),(1780,999917878962151559),(1781,122060220833927),(1782,9298113844446847803421),(1783,16175079640),(1784,16175079639),(1785,1139543212245663908),(1786,972895731106242695),(1788,34156213174253781957345348),(1789,9445881502405955821775),(1790,1396185707164639254),(1792,1819630178901876768),(1794,77380661420845722727334094),(1795,1035949974516048078),(1796,1616862088905768998),(1797,1130525566757953671),(1798,15385134050509878386741),(1799,77380661308244735987212496),(1800,990910679572783251),(1801,77380144857966262831538351),(1803,127008962543780),(1804,102266125279367),(1805,123625283051928447866822660),(1806,8302034751047588880529),(1807,202317723713553),(1808,1135039063399170237),(1809,999917328870719671),(1810,2695489),(1811,1657386792661942313),(1813,38387453493361538668937248),(1814,72845344589573134576918664),(1815,126038965866607537734197269),(1816,175928370511901),(1817,9261301474976778084557),(1819,13208377720165559361615),(1820,824256599484973119),(1821,140204712583349),(1822,1013430327178879126),(1825,238051851051040),(1826,1148518522240155798),(1827,9408807865323961450646),(1828,1148557009375502556),(1829,140204712853688),(1830,126035018141776923609833493),(1831,126457663250599),(1833,1585320401457242144),(1835,93094298701837402898866196),(1837,180326148710470),(1838,1085494518957334625),(1839,69219010019235597269770404),(1840,9408924944619749482641),(1841,4686035998005652791334),(1843,14093884491596093415511),(1844,3099219652963989602310),(1845,886464203846024866999950450725),(1846,1837528577726980174),(1847,96718234938697844852711456),(1848,17181712597),(1851,1787976884513071108),(1852,886453927976544622506294968343),(1854,959367338091905181),(1855,1842018980395655174),(1856,1878069770600489028),(1857,6652877967325561373997792987021382),(1858,9445872513898734149806),(1859,208915598663771),(1862,15385147558008279416877),(1863,131957436235919),(1864,1603336999258464292),(1865,3800484194429417340950),(1866,563017030140936221),(1867,950360688592978068),(1868,1139536614974202029),(1869,139100301344855),(1870,4686022490505305563183),(1871,1657386792662081584),(1872,1031448573710205077),(1873,7261382443689632330002191803170860),(1874,69218862224589580804358277),(1875,1130525566757953686),(1876,140202833797304),(1877,17114603704),(1884,140203907670242),(1885,14497013929),(1886,15053106167432971141196),(1887,125909249695949),(1888,8855468603955100655822),(1889,140204712583263),(1890,1337625720956575782),(1891,9445881507354093748384),(1892,9445746396616225054880),(1893,122610379243724),(1895,1139511872942481555),(1898,1153054011596595249),(1899,13245334269153927553118),(1900,140204712763580),(1901,1837521980522930254),(1902,13134545706772720951337),(1903,8523413684433464918167),(1904,1148557009174143191),(1906,76775681912113108056670382),(1907,1085491219885859022),(1908,4686036006804832837680),(1909,3800484193329906098217),(1910,1153060606586691772),(1911,140751985369269),(1914,29319882602901320300142598),(1915,124825649622825273462874167),(1916,4612194980717128286240),(1917,1612349146651181143),(1918,1612349146651205719),(1919,9445872508950931742893),(1921,9445881522747592130766),(1922,10846928735012546469897),(1923,1540287703248683030),(1924,1603343596529541197),(1925,31133566489222998084861974),(1926,999919528229519510),(1927,1396146123604934675),(1928,1396163716931960851),(1929,15385147574503235821645),(1934,140204713033950),(1935,233653805105169),(1936,26296165952668867930267652),(1937,77380144799411770892746909),(1938,1657386790648406055),(1939,7464233777429770628539699872514124),(1940,314473646385412920766806753312),(1941,175929443983377),(1942,999917878961578119),(1943,11400659863432038375468),(1944,3579082731498989207584),(1945,38386900045993434027507756),(1947,123709689569425),(1948,1022438075987951764),(1949,140202833780893),(1950,16980517080),(1951,4612194980717128302677),(1953,14564368470),(1955,1157541660789178452),(1958,9408979020254293754028),(1959,1612345298024448007),(1960,14563328084),(1962,4686022494356817502246),(1964,1475820599486753849348),(1965,762601289300864691053749485574),(1966,139103322169501),(1968,139103322169528),(1969,38387564232374426289029168),(1970,1819630175009447968),(1971,1085484070777897044),(1972,1477234009930588228),(1973,11363649242107862130708),(1975,562997787881807901),(1976,4686036006804967112745),(1979,140204511600823),(1980,103915929854108),(1983,1918587497101152796676),(1984,1783478785128718412),(1985,9408965508355497320620),(1986,3320796782121629925382),(1988,1441221706256932893),(1990,14093884498193834369086),(1992,37783101318059662709833774),(1993,15237582624166085640230),(1995,1477237308465479748),(1998,129757741858853),(1999,15385134050510213914643),(2000,140202699579596),(2001,9408979020254427988142),(2003,9445746396066469290144),(2004,67103352950426848959185046),(2005,13577375657532226019376),(2006,15237582618667923464254),(2007,11843381709105365966910),(2008,38388006922700398239588400),(2009,179771359150084),(2010,13134545706773861802025),(2012,32946770778245046251143196),(2013,940899719710127775770143662117),(2014,3136189716049103593478),(2015,1477237307995709508),(2016,33249260523574189116170278),(2017,15237506057474727665705),(2018,1787975784867209222),(2019,4612194980716792684626),(2020,4686036006804967055413),(2021,314474553005990655443782287404),(2022,13209409048328652177495),(2023,4686036005155699957847),(2024,14647178712021012488213),(2025,1616862093603905637),(2026,1396214294936739878),(2027,633902377437149884406499500192),(2028,34156176249234388490338350),(2029,314473646385412919117069566022),(2031,126457864577158),(2032,1387164214124494889),(2033,4169459609947844509728),(2034,14021056788619625930829),(2035,4686036006804967112752),(2036,15436669071),(2037,569519521424225365397653946518),(2038,1531279404348096532),(2039,169328750534692),(2040,1396149973305188390),(2041,14093884496543895789647),(2042,1531292598890307652),(2043,1531292599561445461),(2044,1540300898462031959),(2045,886396200550970242669109125124),(2046,9445746397715736666272),(2049,855785096552529959),(2050,1585329197751713884),(2051,1657386792527724585),(2053,208915598770235),(2054,855784546662424726),(2056,14093884498193834369118),(2057,175929444253741),(2058,1657386792661942317),(2059,34155881083317010591031378),(2060,4612172463818771497045),(2061,21476401184),(2062,2287580933617575141384),(2063,222109872152620),(2064,4685909896117984157740),(2065,1148550411634327649),(2066,15237582624166085443646),(2067,115465624213973144219205694),(2069,140754602909886),(2070,886420685468218481171663208511),(2072,1477295581440581649),(2073,15089675365617135403014),(2074,15237474527328594223145),(2075,1585335794821341216),(2076,27203708975712865108738092),(2077,1585336894333091919),(2079,1612345298024652847),(2080,7748456756011550802067),(2081,1711436586065551445),(2082,140204712845525),(2083,250091091644622525645348741157),(2084,1657386791655301168),(2086,118211795525765),(2087,69521425837986203972141206),(2088,115465033918169381509677135),(2089,15348082927576656674823),(2090,1531279404482338836),(2091,1878056575789867028),(2092,68009641365157813406564492),(2093,118207634522244),(2095,12987070831177568526416),(2097,15053106165233746616398),(2099,1657386792527724561),(2100,1387164214124421140),(2101,554002134573219925),(2102,14020088505353087189077),(2103,1148541615004565708),(2104,508966136889983024),(2105,14497013941),(2106,4612194984565083021344),(2108,1387137825308483604),(2110,123324527485173324740878398),(2111,10920963408737201324040),(2112,14093884491595489198127),(2113,7305658333200229924999),(2115,508960090515554321),(2116,1783494178157273166),(2118,1085493419445952708),(2119,1333127614860410916),(2120,4169459609947844452384),(2121,3800421122591674408982),(2122,12544200348022692020230),(2123,4612194981816908029988),(2124,1010270297401675909507230244912),(2125,118211795779732),(2126,828762948898177174),(2127,1076479072627450006),(2128,1477228511097069575),(2130,1153054011597119655),(2131,31133566403653505653219348),(2132,77380144799408472895103136),(2133,572008833413857312),(2134,122115085093681933765263404),(2135,180326282944580),(2137,1711436585461579821),(2138,222105577119788),(2139,13208377720165357707305),(2140,10920688686960707035143),(2141,8449613206687674122437),(2142,8080646798916378140820),(2143,2324537475457372700676),(2145,13135613073080762146893),(2146,1148550411634647166),(2147,945824577910272770929064509484),(2148,1153061708514443439),(2151,4686035991408582983709),(2152,4686035998008136097824),(2153,6491133674458167455261598349934598),(2154,4686036006804967055408),(2155,37783101282035265012547652),(2156,1540278906819895303),(2157,1603338098971279396),(2158,98966516178965),(2161,9445881505701604622486),(2164,1148519072331612183),(2165,1013408883010084885),(2166,6494042131851214160008),(2167,9445881515601102094555),(2168,1153061707440439407),(2169,6247229771624200813517589704777734),(2170,1031427681043259561),(2171,12819292332),(2172,9445881521098123239623),(2173,69823804974949733726748806),(2174,9445872513898734067886),(2175,99515802632220),(2178,2924897),(2180,9371648620262064889941),(2181,13577312601638340788271),(2183,1333088032240312328),(2184,4685936918815998140457),(2185,1148550411634532449),(2186,27203967239140393892331529),(2188,1387168612171005997),(2189,122115602805093649527840881),(2191,631424986754742959875395158166),(2192,824256600089084054),(2195,8191340761509778399374),(2196,3800421130838347161622),(2197,623994323798500117755466940549),(2198,132505782591633),(2200,633898146676437117014570901686),(2201,6936818032816577216652),(2203,123709890871453),(2204,72846304058987637320040653),(2206,14942425702990713929806),(2207,76171182104325592301797508),(2208,122060220833990),(2209,76171182081805395745759441),(2210,119997989111270446650196038),(2213,1072086299454264667202719465478),(2214,860291444757594268),(2215,108202661326193491427246103),(2216,6247205010708643507847626530037780),(2217,8191322751510859112615),(2220,968375087236694163),(2222,1013431426824708302),(2223,1153061709319749852),(2224,122060556394709),(2225,11806488217656794357777),(2226,990909030103941206),(2228,1144046262788145343),(2229,14228693133),(2230,11843381705806361255968),(2233,1657456062095958064),(2234,462835529173429087160429353253624609169452),(2235,14499703845221684691022),(2237,1035927981531652233),(2239,871612551037484851478153822214),(2241,314474552710833743065242067006),(2242,9445881515601102069975),(2243,12544348973407935283220),(2244,13134969046239419998249),(2246,855785096552194183),(2247,954848891298914397),(2248,76171182113334440890826916),(2249,101717040758837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753252 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a03bc49f0091 0x218c54f80b5815a 0x14ec3088f1c8173 0x101c05c806512da) (w 0xec02888670002 0xd443b807710de 0xc508406580e2 0x1e943ce87771286)) (q (w 0x1fd205cc4071506 0xd442a78ce30256 0x39c0cc8ccc827f 0x2f7a0a4cdfd0956) (w 0x3c240bb8be1006e 0x239c57787a11436 0x5243b787731286 0xda409f850f0a32))) (q (q (w 0x11c41a884070172 0x21c403288790646 0x219c000861f00d6 0x21bc01d800700a2) (w 0x1c401a887700ee 0x252c583885a80cb 0x12ac5708775082a 0x8ec303819903c6)) (q (w 0xec0288867000e 0x21bc03288751aee 0x1c401a887700ee 0x1ae4b680ba8077) (w 0x1ac54f90dd0915 0x413b83230076 0x21bc003805110ce 0x1c401a887700ee)))) (q (q (q (w 0xeaa000c06510ea 0x30e4242853507a2 0x443c8605194a 0x21d46bb86e51e7a) (w 0x21dc03b886f00ca 0x2f0a000c071006a 0x1c15991310ac2 0xd633286670b02)) (q (w 0x209c80381651779 0x17040ab8bff0f0e 0x21e4763803b90ea 0x21c412b80071dd2) (w 0x21942508def10ea 0x14bc6e340518002 0x41d443c885b02ae 0x218c1d5892714ee))) (q (q (w 0x12f427384f709e6 0x219412b800700a2 0x21d443885c10002 0x21e2028c4a11bde) (w 0x1c02886e11dd2 0x37bc43a887104ae 0x14600088650942 0x7f40cc8a152321)) (q (w 0x1adc2f781c30b6e 0x1e043c28915149e 0xcfc00385810566 0x378c43c83230ce2) (w 0x95c4d2887700a2 0x1c2508def10ea 0x44fa028c00110ca 0x45ac0c882a720b2))))) (q (q (q (q (w 0x17942c08d690b2e 0x196755816317f2 0x1ae42d8f1f0f0d 0x34841198169032d) (w 0x95c30f8581146e 0x1e14527800110ca 0x8d2038c787104e 0xd941dd81db00a6)) (q (w 0x5a40c8818d22d6 0x187c2df81971ad2 0x293c000886504ae 0x348a038c0710f0a) (w 0x1a3c17f86710bde 0x1e1c47a882700e2 0x1c6000861f0f06 0x184c1d5830300c9))) (q (q (w 0x348c56e86e1026a 0xcfc18d832310f2 0x187c028800700e2 0x58c000886504ae) (w 0x7f410b406590ee 0x27dc8b58b3f017e 0xb246d681bf0646 0x3aac2b1849f10f2)) (q (w 0x219c17486670cd6 0x400382b300ca 0x19630f887700a2 0x23d453d8c510d29) (w 0x216c1fb87de80e3 0xd1c7958e2702ae 0xf1c03887831046 0x35ac57d8005227e)))) (q (q (q (w 0x348c56e8a9d0bde 0x218c26d90cf10f2 0x21ac00382b300ca 0x95c30f858100a2) (w 0x21bc43b800110ca 0x24a40fb8c7e80cb 0x41446f0868f098a 0x245447a80711e26)) (q (w 0x167c3c0878311da 0x19c421480070b0a 0x35ac57d8b8c80e3 0x216c01a841d0c0e) (w 0xd04123825502ae 0x21941598071067e 0x37c443686eb0002 0x3ae443c80070646))) (q (q (w 0x21ac032858110ea 0xd643b886f00a2 0x9545c28e25067d 0x1961fb841d10b6) (w 0x279c70d801920a9 0x1d4c4a188e7144a 0x216442888530746 0xa744bc8afd06d6)) (q (w 0x58c03285750a1e 0x12f426d84c510c6 0xd442148909120a 0x21bc375849f10da) (w 0x21e200cc6710646 0x1bac6f78019039e 0x21ac0008865000e 0x21c443b886f00a2)))))) (q (q (q (q (q (w 0xc6c09a4019806a 0x104c20c90710756 0x12f4299857507ee 0x216c214803b1f8e) (w 0x170424f825910da 0x3ba443c86e106a2 0x219443a800704ae 0xfdc6f2403b8002)) (q (w 0x208c421900710b6 0x1b841a8803b11a6 0x95c0038ee910f2 0x443288750b82) (w 0x21dc01a88710032 0x66437805110d6 0x19dc2fc85f700f9 0x258c35d8ba90c8e))) (q (q (w 0x1e0c4738781122a 0x14403b80b0806b 0x173a00cc86f0032 0x20540fb824912a6) (w 0xedc1ee87a71252 0x1a3c4bc86b7094a 0x7344258859175e 0x219a01dc2770ce2)) (q (w 0xc5c423405197c6 0x1f2448d906d07ba 0x13342e083511e7e 0x36e48b24065880e) (w 0x21b421a84bd09aa 0x15c3cc8cee80e3 0x1e744b68be1079e 0x5c41808aef21ba)))) (q (q (q (w 0x12f41a88865051e 0x1f620a8ae080ef 0x1fc44318a871259 0x128c87d8407000a) (w 0x19ac33386ed0c22 0x1a242a2828f05d2 0x95c30f80070566 0x35ec2c0800110ca)) (q (w 0x2a1c1d540b98032 0x385c2cb85e506ca 0x18443098bf9031a 0x218c48a8af310f2) (w 0x3a7c00287f11042 0x1c1598d6b080e 0x4432825710da 0x646bd85ef0b02))) (q (q (w 0x42f205cc0b910ce 0x2a7c5ed40bb886e 0x234c7dd81ac826b 0x30ba09fc8f50b82) (w 0x34845ee8161097a 0x37409f414982d2 0x1fe4433806510d6 0x101c8038823026a)) (q (w 0x170400c800110ca 0x524158413f90e2 0x3ce46b1414981ba 0x234c30984bd0692) (w 0x37400c83030d2a 0x143c13941ab91ea 0x2dec2a783ab0cde 0x198c61784bd0a02))))) (q (q (q (q (w 0x187c09f81ab0292 0x208c3fc886704ae 0x20ac4a5882d0ea6 0x2a1c2e08407200e) (w 0x21c4032886b026a 0x55c00c800110ca 0x2454579887917b6 0x170420390071042)) (q (w 0x219400c80b910e2 0x2e64368001000e 0x196c23586630555 0x358c3fe8c7d0cba) (w 0xeac3038415010a 0x3746178ae30a02 0x57442d8a9f0002 0x133457a413f8032))) (q (q (w 0xba4181813e8293 0x1b7c6b3860507c6 0x2a7c00080070566 0x6ce00c815d10b6) (w 0x21e4191851713d9 0x1a240a4886b0366 0x161443a80070032 0x408c39689348293)) (q (w 0x21e41fb86df0c0a 0x642668ac50d82 0x252c59d41b3800e 0xe0466f88572016) (w 0x19c4579851712ce 0x5060a08cd48373 0x12f43c181ab185d 0xc6c2c283b90682)))) (q (q (q (w 0x2f400080190a1e 0x408c174850f0636 0x6e443c8d67194a 0x167c0a481b310d6) (w 0x1c15988650032 0x216a05ec8750002 0x408a0a4cce102c2 0x4de00c8ca5026e)) (q (w 0x218a0d5c0b910ea 0xc8c33881490542 0x6ac0d9c8790293 0x1c4328019017a) (w 0x2f605c886d0002 0x219400c81370365 0x4de43a8001000e 0xd9c1d5806d0951))) (q (q (w 0x18fc79c84150836 0x182413184bd1ac6 0xd0409f83031782 0x338442d887501ba) (w 0x1e2c33882a110c6 0xec4338af310b2 0x167c34488650646 0x400c85bf026e)) (q (w 0xad4435413f800e 0x1c00c813f0357 0x21e45218d02827f 0x21b42c280bd027e) (w 0x6ce00c80b910ea 0x6cc43580dd0281 0x91c10887f110c6 0xba432e863d07ee))))))) (q (q (q (q (q (q (w 0x181465290230c76 0x21e436f8d671d72 0x2f42df8137027e 0x1c15980190b0a) (w 0x2e443a886d0002 0x2b8c89c83aa817b 0x181c43280dd0292 0x19c415088630606)) (q (w 0x160475c88790646 0x35ec3048001000e 0x1c00c81ab0032 0x219c2c08eb910f2) (w 0x3ae443c83230076 0x21d405e88710b02 0x167c432886d0172 0x42fa05cc001000e))) (q (q (w 0x9dc3bb81cd10ba 0xc8c8118878817b 0x4de00c80070636 0xaf209fc91d0d1d) (w 0x17bc31a4141a16a 0x1fe44388d7b160a 0xacc433886505d2 0x2e400c80070002)) (q (w 0x65c5158e168293 0x3a7c41188f51286 0x219412b8d7b0bde 0x6443584cd0002) (w 0xe0c07c8ccc832f 0x6440e9800b0332 0x153c287819702d2 0x1d4c203886b099a)))) (q (q (q (w 0x3a7c415894b105a 0x6412b8d7b0bde 0x65e00088650172 0x3d0c272830701a9) (w 0x400382b3032e 0x35605c84710d12 0x11ac4118349036d 0x401c03880dd086a)) (q (w 0x101c0cbc86b1ea2 0x35443885c100ca 0x44328a9f1802 0x52405c84710032) (w 0x65c09a40d590ea 0x101c23885c100ca 0x389c721882c80cb 0x21c46bd85ef026b))) (q (q (w 0x101c06a80b900ca 0x443288750032 0x35ec413917280cb 0x1fe45ff88710f0e) (w 0x21d412b806510ce 0x6400080d510ca 0x1334038886a80cb 0x317c6cf85fe80e3)) (q (w 0xdec2168fb281ab 0xe44175805700b6 0x2d8c06a854b0736 0x19c446d86b718e2) (w 0x356428879d06a2 0x3540a4d11310f1 0x219409b861f0b3e 0x11c403280710002))))) (q (q (q (q (w 0xd4474080190172 0x42e407740d58032 0xaec160872704fe 0x172c124819b195e) (w 0x31c43468c5d0bfe 0x167c33888db0d6e 0x219409b861f000e 0x1e0448a88f30002)) (q (w 0x23d46188785149e 0x11c403280710f06 0x5240cbc0190172 0x6405c806501aa) (w 0x24341e48b7081ab 0x8ec20a8dcb1bea 0x374c05d83ab0c0e 0x377c431885b01ba))) (q (q (w 0x21e433881970542 0x21ac681866b086a 0xacc43280d51ea2 0x6434480070002) (w 0x19409b80b908e2 0xec43240d58b0a 0x354433861f0b3e 0x1c0008065026e)) (q (w 0xacc1748d668293 0x65e0328001000e 0x3540cb814910f1 0x1c46a086b681ab) (w 0xec6bd88670bde 0x167c338886510e2 0x11c400c80070002 0x19409b861f0172)))) (q (q (q (w 0x4314438403b81aa 0x19406a803b10f2 0xa0c10a83aa8077 0x291487e82031db2) (w 0x26d430982e91d32 0x35ec56e867b0db2 0xacc43888770b02 0xec00c8001000e)) (q (w 0x120c0b082f880cb 0x142430a83f307e2 0x12bc22c83ab0162 0x12cc244815480e3) (w 0xeac11e80b10a6e 0x385c30a824308c2 0xa0c14f833b0406 0x2adc42d807118d2))) (q (q (w 0x19941918545097a 0x16042cd88751d32 0x21dc33382b305d2 0x1c00088790076) (w 0x4242038c0191af6 0x21d4038898f153e 0x219443c83230b36 0x17bc2c0803b10ee)) (q (w 0x199c17480191af6 0x1c600080070566 0x1c433e867f1275 0xba474c80191af6) (w 0x400382b30cce 0x1c62c0803b10ee 0x28b46b482a31dd9 0x199c17480710bc2)))))) (q (q (q (q (q (w 0x21dc00080070566 0x1f32038c5810076 0xda41a4831100a6 0x35a476081690486) (w 0x28b41e3861b047a 0x16042a283a50bc2 0x21d412b80191af6 0xec43b80710dca)) (q (w 0x424205cc00110ca 0xfb476f8a1d02ae 0x2a7c287912681ab 0x101c84889cf02ae) (w 0x186c8b4824304ae 0x1b9443a83230752 0x1c000887910ca 0x1c400c8d7b0bde))) (q (q (w 0xeaa0a4c03b10ee 0x21d405c814901aa 0x35ec2f780710dca 0x219443888770b02) (w 0xec00080190566 0x1c03288790646 0xc8c13b895280cb 0x2e636c915e80e3)) (q (w 0x18bc2c68405208d 0x258c5d48fd90c8e 0x245447388271386 0x1e0c3c385f90bee) (w 0x95c1a28b990f02 0x208c80340d58646 0x52665f8cc10b7e 0x1464657879119dd)))) (q (q (q (w 0x1e1401a85c313ce 0x95c1a8833f20e2 0x21e42cf8323080e 0x1fc431830d0292) (w 0x44328007080e 0x1ec03283510032 0x219c01d887710d6 0x31ec8b1885a806b)) (q (w 0x21e425e80930f06 0x1c1be8c39192a 0x64058800110ca 0x1b94032886b06a2) (w 0x1ab203fc03b10ee 0x17bc6b187bf12da 0x21ac032906b0d6e 0x1fc01d88770dca))) (q (q (w 0x6409b88510f06 0x1aa40348aa28293 0x21440a484bd192a 0xec43b86e5026e) (w 0x397437f40698032 0x24c2c584bd0af6 0x21ac1a8801911ce 0x21d4372886700ca)) (q (w 0x52601d8877006a 0x21e476c8c111949 0x2c400c807f00d2 0x1ab2034c03b10ee) (w 0x5243c18069061a 0x21d409b88670032 0x1a601d8877006a 0x98c35283bd0841))))) (q (q (q (q (w 0x18ec31e823b0caa 0x151430490a51ac6 0x34148ba407f8dca 0x1ddc4a189e71296) (w 0x214c42b8a9f075a 0x25b41d5885910a2 0x17bc30382050d6e 0x19f433f8d630406)) (q (w 0x12f443c86550cde 0x291437f8cbf0d4e 0x1b9403485bf00fe 0x219c01a8875026e) (w 0xd4400c80b1000e 0x21dc435807b00ca 0x14fc8af40358076 0x1fe43c80698db2))) (q (q (w 0x21d412b807700e2 0xd414782e91aee 0x167c43580b100f6 0x21dc00380190566) (w 0x19400088650076 0x3540968a9e806b 0x1c00c91610a1e 0x21d4436843510ca)) (q (w 0xd41c68f431e7a 0x21dc00080650b0a 0xeaa003c8790076 0x1c27684ff0122) (w 0x161401a838d10da 0xec43b800100ca 0xd41c6886d208a 0x161401d800110ee)))) (q (q (q (w 0xce40a8400180ca 0x1cc5fc40078106 0x4ba00cc007024a 0x1b4211403582ce) (w 0x38aa01dcab5024e 0x19444fd40658bee 0xc8c33882a080e3 0x3b6476586a880ef)) (q (w 0x2f7a048c67b0db2 0x212c09f40d59e12 0xa4c3b38a651002 0x12042df8f9c824f) (w 0x402c856412d92ba 0x266c47a882716ae 0x4be2e0876f0ee6 0xd42b98ec920dd))) (q (q (w 0x4fe88c868e826f 0x2cf20a4d0f91c09 0x381436783a507ce 0x245c6164155a1de) (w 0x34f20cdd011032f 0x13dc70841ab8afa 0x10f407984928367 0x9dc191848a836f)) (q (w 0x17140ba8b528373 0x68484741bf84a6 0x70e18e8cca8383 0x73603d8b0f10ed) (w 0x7201ac4fb0069 0x204481341cf9b86 0x31dc43341db90b2 0x77e6838d1883bb)))))))) (q (q (q (q (q (q (q (w 0x119a0f1cb5d0755 0x149487741e99762 0x111480841f78002 0x17042e3835a83ff) (w 0x83e0bb8dd48403 0x85641c8bb10379 0x14ec47583ed1461 0x8665ec8866842f)) (q (w 0x2b2404a80451fbd 0x147a10fcfe900e6 0xdbc64f42239d0e 0x37606e8866844b) (w 0x1b42119c5290821 0x32a211ac60d1c26 0x130479842378a7e 0x8f628a8e528477))) (q (q (w 0x219a120c3791f89 0x40ac1d54243954a 0x96632b86168493 0x9b61d485351a39) (w 0x27f2139c28510cd 0x84404a42859f5a 0x1b7c6de415182a2 0xa5e17e88668517)) (q (w 0x284c0a78e1d1569 0xa7e19b902a853b 0x219a153c30910cd 0xab4433417f82fe) (w 0x62e0c58866855b 0x219a162c8d710cd 0xabc43342ab8556 0xac61588866855f)))) (q (q (q (w 0x219a072c28f01c9 0x35c43340d981b2 0xa96152886681af 0x219a06fc0df10cd) (w 0xb844334185830a 0xa0614088668593 0x219a141c28310cd 0x6344334187830e)) (q (w 0x6460c88866831b 0x219a0c9c28f0325 0xc3443342a38546 0xb4e185886685a3) (w 0x219a170c9ad10cd 0x298443342e3931e 0xba6550886685cf 0x219a0eac1d510cd))) (q (q (w 0xc0c43342eb8e32 0xbde534886685e3 0x219a17ccb6f10cd 0x20a443342fb9532) (w 0xbfe522886685fb 0x219a181cb9710cd 0x2dfc43343079722 0xc2e5c088668613)) (q (w 0x219a186cc1f10cd 0x32ec43343119802 0xc5e64c8866862b 0x219a193ccab10cd) (w 0x262c43343319a02 0xd165dc88668677 0x219a1a7c9bd10cd 0x299c433420b8416))))) (q (q (q (q (w 0xdae6c8886686cb 0x219a1b8c9dd10cd 0x3984433437b9cfa 0xe0677f886686fb) (w 0x219a1c1c4f110cd 0x16f443343859832 0xe9e1478f78871b 0x43721dcd00d10cd)) (q (w 0x43fc43343c1851e 0xf1e5fc8866878b 0x219a071c0e310cd 0x43d443343c98e06) (w 0xf562c9886687a3 0x219a1ecc96110cd 0xa3c8a643db9d9e 0xf861478e9a87bb))) (q (q (w 0x219a1f1cdc910cd 0x43f443343eb9c76 0xfbe777886687db 0x219a1f9c28f1961) (w 0xa3c17944058f6a 0x103e4c4886685e7 0x219a20ec28f08bd 0xa3c87544219ac2)) (q (w 0x38614780e08847 0x219a147cabd10cd 0x4274433402b8056 0x10f66638866886f) (w 0x219a220ce9710cd 0x41cc4334445931a 0x112672f8866888f 0x219a00cc01910cd)))) (q (q (q (w 0x44514455983a 0x19141dd859c88b3 0x1e2c08743bb8bae 0x96c20589ce821f) (w 0x116403d88ac88b7 0xbc459083c688bb 0x126c21a81e888bf 0x11a6185859888c3)) (q (w 0x1e00c800705e1 0x2cca00cc175212d 0x3a52239c52509d6 0x954673447b8c92) (w 0x12060b18f2288ff 0x26fc15d864f1835 0x81e10482068907 0x82634085350d9d))) (q (q (w 0x3f5a242c07b10ed 0x250c50f44898a56 0x5ac83f44a59336 0x12a619189ba894f) (w 0x1a4434783b70b9d 0x12b60d08e62876f 0x1eea257c2571f55 0x65c7c644b382d2)) (q (w 0x192c7048c0c832f 0x203460644bb947a 0x12ac2f88773147a 0x6847aa44e18646) (w 0x133402c876489cb 0x1704266901880b3 0x13a62e0901889cf 0x1a620e1c1c30e71)))))) (q (q (q (q (q (w 0x1a94353896d0c2e 0xdcc06a44eb8cf6 0xd445408a1b14be 0x13b640090da81ab) (w 0x13be3c28a4f0ed5 0x13c655c82110c79 0x13343b28e2f1d01 0x13fe139892489f7)) (q (w 0x5bc32790b70fc9 0x142614d829502d6 0x31ba28fc24b2215 0x6342ce4521809a) (w 0x300c31745258bb2 0x68c0ce87e68a5f 0x202442585ab14ca 0x17c433887050d22))) (q (q (w 0x26fc58584768a77 0x14542f9837511da 0x45c00a829a8ab3 0x36c200ac7311336) (w 0xdc03c41178dc6 0x15760c682ae8ab7 0x271a10ac2170429 0x19c45328f2f1096)) (q (w 0xa4c10686288abf 0xf40d4429384a6 0x158619290808353 0x189a2b1c40720bd) (w 0x37741c3456587f6 0x342a2b3c49f1656 0x195c248856f1c66 0x15ae78283988ad3)))) (q (q (q (w 0x159a2b6cf6f0909 0x54a1d4c0010752 0x162456545679fd2 0x23d426686951d02) (w 0x42bc694805e8af3 0x3f1437987ab0e26 0x132c1c88037018a 0xde2038c0917c2)) (q (w 0x15fe66084bd12b5 0x2e22c0c0bf1351 0x1b648c28ced1b06 0x56c545458b8002) (w 0xf04435458f899e 0x10946ce80b08b23 0x166e4d280b08b27 0x1aa222dc5f108b5))) (q (q (w 0xe9e33d899d074e 0x1f0a2cfced71845 0x13b6508835109da 0x21d22d5c2b50909) (w 0x145c26f45ad97fe 0x3bf462e85fb218e 0x6ec89044df8ce2 0x245408841bb81fa)) (q (w 0x2be2088c5f1137e 0x2b0434845af803e 0xf461e888648b63 0x40722d9c6732085) (w 0x2fa47a745b580ba 0x9e413d816f0a12 0x142614a829b0c9e 0x14ac16689010925))))) (q (q (q (q (w 0x16de370849f1d52 0x16dc166909f19d5 0xb36000849f1d52 0xe6c1c8800f0ab5) (w 0xe6e2678862801f 0x221a2adca650fb5 0x23822dbd18f1bda 0x44aa2dcc94311ea)) (q (w 0xde43cb45bb891a 0x16cc3d5858717ca 0x383447c868f175e 0x19c44cd88f51e26) (w 0x31406682770852 0x100c04683928b7b 0x1cd43d58f8502be 0x258c73b851b08ea))) (q (q (w 0xd0419f8dfd21b2 0x1dbc3ce87cb10a2 0x33406285bd0f06 0xad43388b010852) (w 0x2d9c1da408d944e 0x204c7f684530d1e 0x1d5c4d987831096 0x135c3b4899b14ca)) (q (w 0x1d946cc89f7098a 0x10a43388a27011a 0x1ba41518d76811b 0x138c087882c8547) (w 0xa42087c2571c4e 0x17bc287891f0b7e 0xd144ff8242856b 0xed620590668727)))) (q (q (q (w 0x219201ec03d072d 0x61c43241f583ea 0xd4420489a8830f 0x25543ff80508807) (w 0x114e088882080a3 0x2c4c1be8d5b078d 0x42cc6188a3a8b7b 0x17a632c82aa8b9f)) (q (w 0x1a922f5c1a113d1 0x2fc28445ed95e2 0x23d42d88d988bff 0x7c443245b19336) (w 0xc7c12783de83e3 0x180e6cf8341068e 0x18162e384d11a59 0xf1c03680211ad9))) (q (q (w 0x3c417b82fb0016 0xd1412182d7078a 0x181e19b82810d3a 0x4ce2a089970265) (w 0x57442d8607153d 0x2e4a303c15702b6 0x1a743708dbb0022 0x34c2008c3370502)) (q (w 0x2e3c6bc46098d3a 0x21aa308c2810432 0x3ec43680110c12 0xb7a008c60710de) (w 0xcdc00883b9209e 0x21bc0ab82810a66 0x21ba008c0010c0e 0x10a459a43b9953e))))))) (q (q (q (q (q (q (w 0xbe409c81248c0f 0x10c3ef412580da 0xbe60ae886e8273 0x30ac4af8c1705d1) (w 0xf14178836500e6 0xb6c18190f701b2 0x55c140824303aa 0x184e17c885b0226)) (q (w 0xbc40108d6d05ad 0xaac156806d21ee 0xa041e2800b05f6 0x184c07b80f10226) (w 0x860ab82f910b6 0x104c20c91370075 0x364036801d19ae 0x3dc118800b0106))) (q (q (w 0xa0419982d701e2 0x35c406c8124803b 0x840ab801d05e2 0x66476281d2803b) (w 0x21c443282d704aa 0xc1c22290f702d2 0xf1400582fb05ee 0x3ec07b80f110da)) (q (w 0xa0442d800110e6 0x1d2a00ec01d0226 0xd3c43681d320ae 0xd940b4825510e2) (w 0x6d487b82e910ca 0xf140cc82f110d6 0xb6c18180bf01ba 0xa0442d824303aa)))) (q (q (q (w 0xee00e80210226 0xbc40c583c90015 0x496162833321ee 0x30ac5648c170239) (w 0xccc87b82f106ca 0x20405b8f37058a 0x7401d8125000a 0x760ab82810042)) (q (w 0x21e44398f7110e9 0x367443286eb10ee 0xb6c5db81b51636 0xee4008831b03aa) (w 0x7407b8281170e 0x2d32010c0f7058a 0x3ec4ab849f1d76 0x34c435403b8002))) (q (q (w 0xb6c181833b038e 0x496000828103aa 0x21dc43580bf0c0d 0x21b42c9838d088a) (w 0x367417e861083a7 0xb1600082810676 0x50c037801f02a1 0x43dc07181470276)) (q (w 0xb140588611171e 0x3c4005821903a6 0x216c01d886d024a 0xa0443c886302b2) (w 0x841dc801102ae 0x4634e801d0002 0x7da00ec6e31c1d 0x14f46f4401f8dc2))))) (q (q (q (q (w 0xee17c885a8043 0x3532071c7d70909 0x470341258002 0x50e0008fa28277) (w 0x12120a3c0f12081 0x470241519602 0x74e202838482b3 0xca20fbc6dd07b1)) (q (w 0x59c09b42c58bfa 0x560638014826f 0x8a2099c0db0265 0x103404d42298ce2) (w 0x1e0b080068137 0x13c217cc16108bd 0x5bc4ac42fd8db6 0xca613b8cd8860f))) (q (q (w 0x33a4668868b1c99 0x39ac43280d30afa 0x24cc3e7880d0f42 0x3c1c3e588e721b6) (w 0x34e1a884850852 0x2192132c26510c9 0x604432426784ce 0x5fe0bf88648303)) (q (w 0x2192172c2e510c9 0x984432426b84d6 0x97e12f886484c3 0x2192031c06310c9) (w 0x614432406180c2 0xb261648864830b 0x21920d7c1af10c9 0x60c43241b18362)))) (q (q (q (w 0x6260c488648307 0x21920f3c1e710c9 0x109443241b5836a 0x7b60f68864869f) (w 0x21920f5c1eb10c9 0x7bc43241f383e6 0x7160e581c483df 0x6520e3c1cb038d)) (q (w 0x72c0c941958396 0x19e0e580668327 0x3a420e5c1cb2325 0xe362be8bab1382) (w 0xf665658a550535 0x3ef2202c16f1ff5 0x34c3ee89a120a6 0xe2c0b883510852))) (q (q (w 0x104e3758b1a881b 0x1066133818303dd 0x1bc1328063013d 0x11160da800a884b) (w 0x62c21e8617078d 0x98410140d981b2 0xf40eb445f84ce 0xf63ce874b00ae)) (q (w 0x13c642b880f1629 0x1ddc13b80030529 0x133434a459394ca 0x2d741d483aa8c23) (w 0x184e24f86eb1ffa 0x2272119c49f0465 0xd742ce46158a5a 0x2040e3461b8bae)))))) (q (q (q (q (q (w 0x15962f985648c47 0x11b2315c25f19f1 0x372c55544418882 0x3732318c4351ae6) (w 0x36c4c246338a7e 0x34f468188b68c6b 0x2c1b188b30afa 0x18d457c834901e6)) (q (w 0x14fc6f39161097a 0x18cc21a8001116a 0xc1e18e83068c67 0xe546d783490965) (w 0xe5602e89e7149e 0x11be280835d08dd 0x3c4468983070381 0x1d9c479874f0576))) (q (q (w 0x7060d082770ec2 0x3caa10ac4350429 0x71c16b430789de 0x9ac0fa44b3971e) (w 0x18de6a48d7289df 0xe946e980e1070d 0xd8e1b18af8870f 0x2d9428781991925)) (q (w 0x17c44df89151742 0x159e2b384968c87 0x24546a88c6d2049 0x19863a481d88ca7) (w 0x19f637c8d930015 0xbde06f904d05ed 0xda42878b191845 0x339233fcd731b9a)))) (q (q (q (w 0x3ec12186430636 0x32d2341c69d0022 0x27404c81210246 0x48e21a86368243) (w 0x136026808f1121 0x16ba022c0451ae5 0x10402245af8046 0xb6411c81c6808b)) (q (w 0x8e614480f522b2 0x7ca31bcf930cc1 0x7ce16e82db13de 0xb74342c1af0405) (w 0x1a1e41e832f050e 0x250449e82890889 0xc8c04684848513 0x42c70c800a811b))) (q (q (w 0x4260a781530212 0x157a085cb470d21 0x1004601414f8be2 0x26fc81690248803) (w 0x61c1b8455f8be2 0x3fbc81983a286e3 0x3fc2345cf910b8e 0x93e1278c81216a)) (q (w 0x5fc005832f0689 0x8440f6468d830a 0x18c277469385ae 0xc942fe8bc689df) (w 0x1a6e0d084e08d2f 0x248c678903f07ad 0x19c42be8b410d6e 0x17340ba858c87af))))) (q (q (q (q (w 0x8d22c6c5cd164a 0x308435282ff077a 0x35f211ac67b0bb6 0x15f466890db1a2e) (w 0x17360d39094877b 0x1912016c02d0325 0x2f3a0c9c5d904ce 0x63e2f2818f06c2)) (q (w 0x45c36986810755 0x1a0685483aa8bb7 0x1a02311c0830c45 0x126e24d8b5d14b2) (w 0x2c5a340c3bb0755 0x994110469f9f4e 0x165a352c18300e6 0x1112353c5e30306))) (q (q (w 0x7aa0f9c1f30302 0x447a222c1b500c2 0x10da354c53f066e 0x1ab616481b501fa) (w 0xda0bec17d0745 0x112c00740378896 0x5c0e146b7818a 0x447c10f8934802f)) (q (w 0x124235cc53f092e 0x1b5432b8e0b1a4e 0x18c04b46bb8da6 0x18b400583f700da) (w 0x447c2f78e8f01f2 0x55c18d833d0dae 0x4443446bf8a7e 0x1b1e1a48e808d8b)))) (q (q (q (w 0x172411785f32071 0x96c1da8e1f067e 0x99412f8202845f 0x1b260cc8b88876b) (w 0x922365c2711769 0xeaa08bc6e3022e 0x43c477b4249810a 0x6640f646cd8636)) (q (w 0x113e2ec844e8df3 0x1a9235ccea70d71 0x171c34a45e38bc6 0x1a9684485b30f56) (w 0x250c47a8a79230d 0x26fc08546fb899a 0x8440f5410b91ea 0xefc20f41eb85aa))) (q (q (w 0x1cc04f83e90442 0x886242886c813f 0x4a643a812910e1 0x1b6c11a82090755) (w 0xd242dc42099872 0x1b7478142358b7e 0x37147c142d58a56 0x454a2dcc1fd066a)) (q (w 0xb7416c86d70c32 0xdcc35945b98b72 0x16e632c85b88c33 0x54c26c86230625) (w 0xcdc07d86a91c8e 0x1b742448c348c47 0x33c7bf8f0e8d53 0xa9c2ae40cf8b9e))))))))) (q (q (q (q (q (q (q (q (w 0x173e1848ea08abb 0xb52359c2f105f2 0x1a16acee1213e 0x88a003c539021a) (w 0x63c0054223a092 0x14e619b8898831f 0x176a36bc277169d 0xbfa2edc52b0dc6)) (q (w 0x8265b982090c1a 0x26fc476890f1571 0x1afc079911e8c1b 0x1b52079c1570636) (w 0x1b5618d833d22e6 0xf9c49a82651591 0x381436986cf010a 0x184031800a8d9f))) (q (q (w 0x393c025849880c7 0x1b6e0c381ee8097 0x3a922dcc5b905b1 0x3be443841898312) (w 0x1b76437887510ee 0x7e60fc8c7f2015 0x388a2dcc0fb0b71 0x1fe443846ff843e)) (q (w 0x101c12885088e07 0x1c2688488a88e0f 0x1bd2389c39b10d5 0x27237ac8cb0e12) (w 0x2760b08e2d0492 0x274124c4150755 0x1ad204ec26b1c5a 0x43dc72b470995ae)))) (q (q (q (w 0x38e45544715840a 0x2fdc1d5471984ea 0x292c0a5853d023e 0x1a6418783330106) (w 0x47e138816101f6 0x214420853d091d 0x123e0b080fb082a 0x14642a486031db5)) (q (w 0x152c30183a28e37 0xe6238ec51307fe 0x323a390c391222a 0x68c0eb47239f0a) (w 0x1c8c24c472780ae 0x168a24cc36906e6 0x392a391cb4f1fc2 0x50a243c0b9090e))) (q (q (w 0x121c19b868703fa 0x9e4245414385ca 0x50e25e8142890f 0xb7410282870d09) (w 0x50c43c468585b2 0x226c63080b88287 0x16e20a1c4bd0286 0x226446685391896)) (q (w 0x50c44c800105ca 0x1c544c14143899a 0x3f8c3c185f91336 0x14e63d3817d1662) (w 0x260c65685f70521 0x1aac10285bf203e 0xa1c0d786990406 0xc6c16c82dd0cb2))))) (q (q (q (q (w 0x19232cc325063e 0x121c29c40658a32 0x2cc43c289e70d6e 0x12fc0328edb0f4e) (w 0x174a29cc4070996 0x189c5f3829b0b12 0x29944138253049a 0x216442888551ec6)) (q (w 0x16262038d890bee 0x12fc2c4817d0971 0x21ca25cc5490996 0x2e2c25c45898002) (w 0x174c06680368ba7 0x29944a189e71296 0x2164428885310ae 0x14e42a485891aa2))) (q (q (w 0x208474f453981f6 0x6642c48f930be2 0x196416e8549067a 0x1a2425e85390636) (w 0x3ec20384cb097e 0x21d417282b30286 0x14e625e807e8287 0x1b403989350211)) (q (w 0xde4a580368213 0x1e143c4894313ce 0x3f8a2e9c0cd0f06 0x2e7c0be89830bf2) (w 0x1e9c59885d3090e 0x101c26584bf00ca 0x2ea46e0885880cb 0x121e2a482770972)))) (q (q (q (w 0x1dd44a187a1006d 0xc066876f0ee6 0x11c44348065090e 0xdc1918868806f) (w 0x21d40a186890a72 0x30e4365891e806f 0x50e0b0809c80cb 0xd04243c96f0005)) (q (w 0x1f225cc1b90646 0xec61383ab0c1e 0x151423882710972 0x21a443c86e50632) (w 0xc64172826100ca 0x12f401b86e51aee 0xfe42fd8e2a806f 0x3afc1d540658a32))) (q (q (w 0x18f432a860f00fb 0x3d4433245398c8a 0xdc2e9c4710dca 0x22a465980b88bef) (w 0xde01b886a8bf3 0xc8c43482e505b9 0x21c407c867f0636 0x10d424e8df506ba)) (q (w 0x48232cc00110e6 0x3fa4662885b048e 0xc8c047845b139e 0x196458282e510d2) (w 0x151443985f1080e 0x11428784350002 0x21d403f8045893a 0x45840de849d015e)))))) (q (q (q (q (q (w 0xde25e85f7006e 0x247c05c85351769 0x179c1ee407f9872 0x18e436c8fa1074e) (w 0x486000891f0172 0x4821eec0370e25 0x384091412180fe 0x127465a8d9b07e6)) (q (w 0x41ee80e1886a 0x1f5201bc4bd006e 0x45842a2853f0dda 0xcdc2dc43dd897a) (w 0x21aa1f9c00105ca 0xf7601b83dd099a 0x21da22dc2e50ccd 0x21e21eec03707ba))) (q (q (w 0xb946b34535996e 0xf7429a886a8b73 0x16c442843dd899a 0xb94434853592c6) (w 0x458424e8b050a1e 0x407a2f3c671086a 0x21aa2fbc31b0d0a 0x133425e83dd0bce)) (q (w 0x179e87b871687bb 0xde01b83dd10ed 0xf760b88bfd1db9 0x2f3432b804b09b1) (w 0xcdc07d828b0da6 0x1a2a025c6df0002 0x101c5bc44d98346 0x42ea31cc87504ae)))) (q (q (q (w 0xf7443886598a7a 0x32d41a480bf10e6 0x21ac0009161037a 0x1a1601b84bd099a) (w 0x18bc71385f31805 0x1e1c4cd882720f2 0x95c2038bff0f06 0x41e4297468782b6)) (q (w 0x1e0c3c3899b104e 0x95c3e0452f84ae 0x209c2f98e268d17 0x3e82297c7870a5e) (w 0x19ec05c86d90a0a 0x37cc01685948a0b 0xb62ea8d330caa 0x12f405f8cb510d5))) (q (q (w 0x1b6428285ec8b2b 0x1ade24e84350cf6 0x167a2fcc5f910f2 0xda443890a70c96) (w 0x127458281cb1b26 0x21d41a4850f0cb2 0x45840de8cb51216 0x21ac25e88770bf2)) (q (w 0x56c4d886868b3f 0x221c2fcc4d30986 0x232a343c59f1192 0x3822fcc8890bf2) (w 0x1b2e25e80e18002 0x151c2b08c7322a1 0x14bc48a899b07fa 0xd1c4d887810f06))))) (q (q (q (q (w 0x95c26984c302b6 0x1b2c4528b7510fa 0x167c34381210bf2 0x1a1401b84bd0b2a) (w 0x18b22a3c5890002 0x3f142a687ab0be6 0x208c54781a30d16 0x3b7440288e70ea6)) (q (w 0x95c22584cb097e 0x1a603488c28ac3 0x1a6034850510f1 0x21d443b84bd0ac2) (w 0x3c1b68eda8a0b 0x26fc48a89e7162a 0x43c41088250a92 0x3142658407095e))) (q (q (w 0x1414087c5f10896 0x43c358450590ea 0x14142db88850242 0x43e2678443097a) (w 0x8c40e245058602 0x141403488768463 0xcac7b54505897a 0x20b44108a65122a)) (q (w 0x32b45f889cf1c4e 0xf7c0fd877d04ae 0x6fc7e0819d1396 0xb3e12b85f1059e) (w 0x1c6c53289150e11 0x12bc297882d1042 0x132c16785f1080e 0x141408782cf897e)))) (q (q (q (w 0xb3c444432b90ea 0xcac2db88850242 0x151c22184cf021e 0x16243428037097a) (w 0x229c03f88a8821f 0x48630f8a850faa 0x37d43fd89150e31 0x22648538edd01fa)) (q (w 0xe2c28783490016 0x6f424e8d9b1c22 0x174c453843522c2 0x43c2ca84bd0242) (w 0x3f62c480370d0a 0x23048b086590379 0x3cf2090c4bd114e 0x72c6bb42cf893a))) (q (q (w 0x429407d83ae8657 0xb3c45089211a66 0x48437283190656 0xdc342810f0c3e) (w 0x21aa07ec0fd097a 0x3f425e812181c2 0xb6372802c81fb 0x1b9418c81fd10e2)) (q (w 0x12a167c877097a 0x3bd2025c1cb0a7e 0x26fc4ef803d1a2e 0x3b743fd880311ce) (w 0x15f40b883010896 0x43c07e839b059e 0xde01b86850b12 0x1b943ea8df1113d))))))) (q (q (q (q (q (q (w 0x3f632c88b2807b 0x132087c9a51165 0x6fc80f867f187e 0x43c45d88b70be2) (w 0x242c35b8659134a 0x6f424e8cb51b36 0x4439843522c2 0xe7c3d6803d10d6)) (q (w 0x44c01b84bd0d12 0x1366f880fc807b 0x1d3c0b38daf10bd 0x22d43b386eb0936) (w 0x1340b883dd0536 0x6f465a8349017e 0x2d7a026c00122c2 0x1bac1d483ab082e))) (q (q (w 0x8ce24f810f8466 0x13602682cf913e 0x14d2195c3a91dcd 0xb9445d88910ce2) (w 0x2c1465b850f1be2 0xb3c21a9161093a 0x66c07e404d809a 0x22d445b86331176)) (q (w 0x143c24e88770002 0x3f68b081bd0a5a 0x58c07d85311fd5 0x3dc444786150636) (w 0x127c00084711f92 0x15a416686d28337 0x1b8400f852b0396 0x40cd88a91d52)))) (q (q (q (w 0x3f7a0cdc49f114a 0x3ea42b88497036a 0x1854172816301f6 0x42388fc9111e) (w 0x15a40ac42cf893e 0x7c295856f1bf6 0xb3c454839b8dc2 0x229444f849f0336)) (q (w 0x13400080fd08b2 0xdc25e803d10ee 0x23cc4188652807b 0xc3c2f1404d8646) (w 0x66e01b886e81fb 0x15bc0ab83f70269 0x3d740cd41358ae6 0x9a407282f2859f))) (q (q (w 0x33ec1e68ee506c2 0xeac2eb841b00ea 0x494503848f02c2 0x18ea072c00101f6) (w 0x1d42eb8cfb0c3a 0x8e2092c1610836 0x359a004c0010012 0x1bfc525404b8096)) (q (w 0x8e60b0843b0a6e 0x8fc4e683fb1f21 0x14fc311423f8be2 0x29041da86b886c3) (w 0x43a1cfc1610a7e 0x342a087c49f097a 0x38f424b865b1d7e 0x127c2b880fb12ae))))) (q (q (q (q (w 0x3ec443943af8a5a 0xea479b8ba510d2 0x127c2b88001075e 0x26fc63543af8a5a) (w 0x389c18d88931042 0x95c2f88f7121aa 0x21d21dac8bf117a 0xebc1da43dd8ff2)) (q (w 0x127c2b883f70002 0x58c1ee88790a5a 0x12f4087849f06ee 0x66c01e82cf10ee) (w 0x125c4838e4e807b 0x417280fb1f52 0x21a2087c49f0a5a 0x8cc43a83779f92))) (q (q (w 0x44398163021e 0x3fe24f80fe821f 0x8ce24f80010735 0x66c01e810f01fd) (w 0xf625e82cf10ee 0xb7435381af0bcd 0x6ec74240ff84fa 0x195c32f8fdf0a42)) (q (w 0x3ec2b78493092e 0x1b9c24f80010a5a 0x12f443b8f610396 0x1044195410f90de) (w 0x1b8429582330ade 0x86c087419b893e 0x1343b087da821f 0x21cc43a886310d2)))) (q (q (q (w 0x3d8479e82e510f2 0x66c24f800110ee 0x6ee08784bd10de 0x21ec119c2e50cd5) (w 0x22246f888851f92 0x43c0dd84db1106 0x484437849f0336 0xf40008037097a)) (q (w 0xeac614826c806f 0x7600e8a5b082e 0xf669985d50a71 0x43e7f48fdf012d) (w 0x4862f381af05b9 0x21aa0ddc25f21d9 0x6a4278427d936e 0x17847d041a99f26))) (q (q (w 0x6a2167c91f0172 0x252c33c85c5044e 0xa442718e2b0fd2 0x6a62f885551e52) (w 0x89e1fc89311fe5 0xa46291852908c1 0x355210dc21b10d5 0x20e40f442dd880e)) (q (w 0x7a621a8dcb140e 0x85e2f682171071 0xcae02687811f11 0xe6e2ce8183046d) (w 0x1fac1ff85d11899 0x250c4d48a5f1002 0x28441a881750f86 0x1e0c38e417589da)))))) (q (q (q (q (q (w 0x129405a85512076 0x2d6065815b015a 0x40ea1d7c3f91f7d 0x17321dacff3125e) (w 0xc8c25580650006 0x2b2c2bc81c280cb 0x1fd43f5812b1d1a 0x4ae3b280cd04ee)) (q (w 0x6ec34c91330405 0x9940c0809e87bb 0x1b40dd83dd0d32 0x6ee0958b06813f) (w 0x1d942bc876f0005 0x17c46a78f2687bb 0x1144326842b10e6 0x1fbc4a189bf104e))) (q (q (w 0x155c1a587eb0fd2 0x21d416e84071352 0xee4437859110d6 0x222405686f485bb) (w 0xee416e88bb1152 0xb7624e886a815b 0x43dc17280fb01fd 0x19407e886901ff)) (q (w 0x96c3bb894310b6 0x155c6a987f50fd6 0x21cc2f8840708e2 0x1fd48bf40658002) (w 0x13840d385930f8e 0xa4c7ad43f98646 0x1dbc3b9899b104e 0xfe400181a7018a)))) (q (q (q (w 0x21a413b832309c2 0x19401d80fd01fe 0x17c424f847110e2 0x3d62032c00110e6) (w 0x96c1b980cd018a 0x354c54089a913d6 0xf7a07ec351080e 0xe8c5ce8c731e4a)) (q (w 0x144c4df8915104e 0x338c3de87c30a32 0xd442f884071422 0x76c657907c81ff) (w 0x1ddc7e28e7f10b2 0xc8c2708003034e 0xc404f800a8527 0xed40a38bdf00c6))) (q (q (w 0xc624f8649084e 0x1ef46578fd10abd 0x3ec0188a1b202e 0x334149886905ca) (w 0x55c01d80ff017e 0x6fc6fc85c301fa 0x17c403283510afa 0x4238840710e6)) (q (w 0xdc16e8875093e 0x2b443c849f10de 0x127400080370d12 0x116c4344031893e) (w 0x21cc43b8fc900cb 0x127c43a86ed0002 0x2942018c8790062 0x27e28f824b033a))))) (q (q (q (q (w 0x21cc25784a51045 0x1c82056c86b0002 0x153c28785130932 0x250c4f3894b2076) (w 0x208c412882b01f6 0x101c34d84af10d2 0x21ac056c0ad018a 0x3f60008873093a)) (q (w 0xdcc30c81a30f45 0x181465787651f8a 0x3f443a414783fe 0xc443c849f10de) (w 0x353c7374031806e 0xb94326842b10d2 0x250c4df866708a2 0x1fd43f587e90f16))) (q (q (w 0x1b644d485570696 0x101c0008873006e 0x1bec3f540fd90ea 0xdc07e88770aae) (w 0x1b3a07ec875080e 0x1b641dc803b0a7e 0x6760ab80010cf6 0x3f40ce876510ed)) (q (w 0x406c62c40fd806e 0x1b64357806912da 0x1e2c4a188e701aa 0xdc2ab87f50fd6) (w 0x21d4203800110e6 0x21c427d87ea80d3 0x1a443b84e70aae 0x101c0008873006e)))) (q (q (q (w 0x70c4f1406990ea 0x3cc317866f0b92 0x1dbc4118003067a 0xfcc434827709f6) (w 0x139c438803b0a7e 0x334034819d10ee 0x3d4420380fd0b22 0xdc238887310ea)) (q (w 0xc424f849d0002 0x1faa034c49f10de 0x2ca06ac557094a 0x3541dc80b3988e) (w 0x101c36c830110e2 0x1e2c4c88ab881ab 0x155c6a987f50bde 0xf9c1098ac881e7))) (q (q (w 0x13ac49a8ceb1d1e 0x3cc0ab8c0f17ae 0x2ba442d80d50b22 0x21d47a8840704ae) (w 0x127c24e84710db2 0x2b642d640d58002 0x3f1447a86a481fb 0x7641b9836d0e96)) (q (w 0x1dba0e1c25712ee 0x3bc1948abf1d1a 0x15c37986fd0e4a 0x9dc0d080ef8386) (w 0x55c29f862310d2 0x1d9406280cd01fa 0x21cc7a8887704ae 0x11c406a8875080e)))))))) (q (q (q (q (q (q (w 0xc4034886f0002 0x7a2018c037093e 0xfe2034c0af01f2 0x404c034886b21e6) (w 0x1e043b08863034e 0xc8c026832b09c2 0x19ac172886904ee 0x21e401884710b0a)) (q (w 0xdc000887310ea 0x18d4022846680d3 0xc416580af0a06 0x21a2022c43510ea) (w 0x3841958839058e 0xc421a804510c6 0x116000887510e6 0xebc643850f0931))) (q (q (w 0x1ef43f4854f1506 0xb9407d86430f36 0x3fc062829310d2 0x21ac1a88df90b86) (w 0x21c42be81bf008a 0x17c4018847100d2 0x21cc43a8879080e 0x1992022c0370002)) (q (w 0x151401880450dda 0x19ec21a8216808b 0x114018893680d3 0x2b2c00b8340815f) (w 0x1fd43f5878b0e0a 0x2a00bccdd0aae 0x6dc6f5863506c6 0x15141dc80d58a7e)))) (q (q (q (w 0x45041b48b4681c3 0xc6c425853f0d22 0x3664245880914ca 0x9dc00088730e0a) (w 0x372c6f5905a81ff 0x11ac6e98bb11f42 0x38407f80bf06c6 0x43a07fc877086a)) (q (w 0x195c005849100da 0xe7c03186bf01f2 0x208c2878003036e 0xf040ab803b0ede) (w 0x1d9400b84fb0ac6 0x21a407f886b0256 0x11c42c2866b05ca 0x1141368545006e))) (q (q (w 0x21dc20380010062 0x48a00bc875015e 0x21a4172844501f6 0x36640b4824710b6) (w 0x2fc6cb8cc31086 0x11ac53287ff104e 0xd244258845108e 0x21ac21a81ab0d2a)) (q (w 0x5c43881290b82 0x21d420380af10ee 0xc4000803710e6 0x11636c8214802f) (w 0x3ec0f440af84da 0x4439869b10d2 0x2bc43c412390ea 0x1692091c0010246))))) (q (q (q (q (w 0x3ec4df86530636 0x72c2f884af1042 0x19ac49b857d10f2 0x4439812310e2) (w 0x40847f3412390ea 0x34b42e482570c72 0x443988790c0a 0x48c43b8875080e)) (q (w 0x6f428083868253 0x37645d8812b8756 0x413684351ae6 0x9b407f88688357) (w 0x4a40d580fb0002 0x48c43b87030246 0x2b443940ff90ea 0x3fc43588750002))) (q (q (w 0x392c66981ca815b 0x51a056c0ad10f2 0x48e20388730be2 0x1d9406280cd01dd) (w 0x11c413b81a104ae 0xd82077c00110e6 0x3bc43480fd02ae 0x2b443b812310f2)) (q (w 0x21d420380ff10d6 0xc40008037002e 0x19fc18d8630802f 0x7a2056c0fb0002) (w 0x76c3bb8dfd01ce 0xc8c2f8808f06d2 0x12444888b51176 0x10d4000866b05ca)))) (q (q (q (w 0x39c25a8c2281df 0xc8c047867f06d2 0x2b2047c5f1086a 0x22ec047889105ca) (w 0x3bc4d288b3116a 0x12602488b70002 0x9b436c804500d1 0x2aa022c0010092)) (q (w 0x387c431885b09fa 0x1343b088210fb6 0x1b9c2f882e510d2 0x21e443583a91a5e) (w 0x114000887310de 0x1f1a022c031002e 0x4c416a40498ab6 0x11443786a91b66))) (q (q (w 0x5c018800110ea 0x17c41c48d2c808b 0xdda026c5c115ca 0x21cc43c866b05ca) (w 0x11443b80310002 0x378c437404590ea 0x11600b8031008a 0x240c27a82911309)) (q (w 0x14a48ae829080d3 0x5ac5328508811f 0x1a444f288091096 0x72a055c6710e0a) (w 0x2afc43440ad9b6e 0xd8c4258c3f0eee 0x14ec33880bf0d22 0x13d4073836910ee)))))) (q (q (q (q (q (w 0x23c8b08dcd16c2 0x4439886f10ea 0x2694026887681df 0x21e41d480ef10e2) (w 0xdc439887510de 0x402280170062 0x5940358bfe809b 0x125c685857702ae)) (q (w 0x14b409a84f901f6 0x17c443783a90dce 0xc400b869b10d2 0x21d40008873008a) (w 0x14b418d856680d7 0x2ac7f380fb0846 0x95c434806b10ee 0x21bc43c886b0d36))) (q (q (w 0xdc026887310ea 0x402280170062 0x5e00b886e809b 0x1aec58882cd0395) (w 0x5c000852b0dc2 0x5e0188045009a 0xc62c88a9f0371 0xcfa022c1b70015)) (q (w 0x1361918d85090e 0x7d42ce8ee50e51 0x7f413385d90306 0x3be1aa820e80d7) (w 0x3f60f6917b03e9 0x48207fc11f0dd1 0xb9403590f701f6 0x37f40508d98823f)))) (q (q (q (w 0x212c3b78a652296 0xc8c5d781a70b62 0x21a4731867104ee 0x2c1479e82e510ee) (w 0x21cc2c28435093a 0x2866f8886f0002 0xec322841512d9 0x1a6425c8261007a)) (q (w 0x9c437286e90baa 0x11c402c803110ee 0xf64358df110de 0x28401e811f10d1) (w 0x4aa01ec00110f2 0x35cc5038dcb0cb2 0x2c140e580fb1b9a 0x1660008435093a))) (q (q (w 0x2866bb80ff0395 0x14dc11c82690d79 0x12542908d4a81ff 0xf0c846865d0cb6) (w 0x18fc6e1832d01ca 0x58403a8cfb0c3a 0x3fc1d5841b0bae 0x179a072c48f0002)) (q (w 0x18fc13480e50cc6 0x1d420d8cfb0c3a 0x3fc1d585d7024a 0x12b443480fb091e) (w 0x218c0b080a110ee 0x21ac57480b510b6 0x21cc43c886f00b2 0xf60008df1007a))))) (q (q (w 0x29a02cc5131305 0x23943f28ff31a0e 0x214453287ff02ee 0x21144f187b1034e) (w 0x398c74e85b11096 0x2ebc2c682770646 0xb9443b88690ce2 0x10d424e8b051e7a)) (w 0x21cc2be84710886 0xa18002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,93694924242954495960981525),(3,9408825852231861542964),(4,968375087236538409),(7,15090913876957219430418),(8,12281348129),(10,15384823265848149098501),(11,16107888693),(12,4612194981816908029997),(14,9408924968811891458263),(15,140203840512219),(16,118761685901447),(20,1531277205459083284),(21,127008962437172),(22,76473450452714095794102313),(24,7822122118620218056757),(26,9445746394416463192209),(27,14429167669),(29,15033565217),(30,9372031482863159050293),(34,999917878961553540),(36,1535774205868941341),(37,1148550410559463465),(38,4685860351023115575344),(40,1042402339380668812306992889908),(44,314466089934844941142948429868),(48,79723788034088),(49,80274080735272),(50,17180311592),(51,75325540171817),(52,9335083949321189236885),(53,628946386224138675838174732328),(56,1396185709043703846),(59,572025878662799389),(60,224851335888900),(61,16979255381),(62,1031448574113226958),(63,1148557009375428823),(67,12654930343813439741990),(68,1148538315932745878),(69,68010157747887788702957702),(70,572004987136565301),(71,8449622218285310992597),(72,1148557008167354556),(73,15385071001765033975876),(77,62128917299217),(78,72845824132859806914510888),(79,4169428075403597389832),(80,4888593093076931108080114815377448),(84,29319919527919614859722784),(85,314474553079777628987156930580),(86,8302003224199586816041),(87,77078356088887729794506965),(88,16980295892),(89,9445881522747860508829),(91,8302021207809422663822),(92,140204712902876),(93,986407079945412756),(94,1072082370187096499327500173316),(103,34714120672274677226026296449016934124644294770692),(105,463926292795531286),(106,9408870920668225118365),(107,117107988783156),(108,77076658781231627568717876),(110,117108525670452),(111,117107988668468),(112,77077470582114100169154593),(113,572010484829167686),(119,3726683684793225478149),(121,5192928284423590664156395300323360),(126,69520023849412203543560232),(127,596756620250823412499443007633),(128,243207025469734916),(129,1531274456545656883),(130,563003286044237904),(132,77077212075463599038013581),(133,8458787420272408501447062981410886),(135,69520577152638178315796614),(136,15237582624166085378086),(139,1148550411231789246),(141,12618144956902162448454),(142,846777896962129972),(147,4612172462716038299684),(150,567044846913747884122514538528),(151,122112982218903476593360949),(153,77077249207642526774820997),(155,77380661308244735986737297),(156,7674597723771606499463),(157,122060220833998),(158,563012082338471968),(159,114859316620756203868667949),(160,14906365357681728126998),(161,8892312514568165326888),(162,1540282755446136839),(164,77380661420845722727334087),(167,11400659863432239833175),(168,549486988999696413),(170,348491517981192893463843736415967293112476),(172,9445881521099331322062),(186,172884047701656327421460213401078794027028),(188,217714912608302),(190,4169369527510876241969),(191,95118829191208),(192,95118829854760),(193,125905692565544),(194,90718635196456),(195,125905154768936),(196,69218862193057785738993704),(197,828757449729155124),(198,125905692565556),(199,9261296962028415631494),(200,125905155432500),(201,9445818459157528158248),(202,1026915284114505769),(203,4686036006804967432254),(205,140202833838295),(206,77078356133920977220599841),(207,17531453724441157293981700),(212,21103786600416929169931181785941868576),(214,1878069771674361892),(215,100617059360808),(216,96218475716648),(217,1013428677709635731),(218,100616522227752),(219,122060287959187),(220,571987392802848788),(221,2535541388632547240720094355324945),(222,120960709206212),(224,93393688993309356171108393),(225,20771479601469490832979088596395008008),(226,1035927981531652137),(227,1035923583015108649),(229,101717039816745),(230,1531271707766267924),(231,72845455315073572302602373),(232,309514329740872988336284999702),(233,9335133490566223077428),(234,828762946817654836),(238,1148557009375387700),(239,487343502632489437359551909148798531330126),(240,3514711),(241,633898146196763218805878522016),(242,14631419981),(243,101716705189928),(245,472950223541218124266982146088),(246,828759099600830504),(247,792724804889280552),(248,828753601908244520),(249,455617249196583936362812604456),(250,828759099466383400),(251,1148557008570163252),(252,940872212921273048041978953787),(253,216057927548972),(256,812186593374793230411278975046),(259,1603336999258169389),(260,9408979020804116897844),(261,86321663098932),(264,12819341489),(268,846777896961876020),(269,116558702551133),(270,8892362092102117138638),(271,69520577224711166858862737),(272,14362312789),(273,7708226879042207159780991109423152),(274,124832438024648248009343016),(275,38387896242242555669504032),(276,1720550988039823407),(277,139104395993300),(279,7464719053552058650426588724125713),(280,1035927981732978729),(281,14497013800),(282,15385652018895737552981),(283,1153061708514386092),(285,4612122917624860950560),(286,1585320400987480096),(287,2576175538829538345690330936246318),(288,8052371654595078839079812725096469),(289,104465886789684),(290,7010555477762455486575),(292,1085487370991141009),(295,14906365357681660993574),(296,13577366650331427348521),(300,140201894207663),(303,97318524297256),(304,132503030849576),(306,97318390079528),(307,132503030833192),(309,132503030603816),(310,1148544363515281623),(311,68916741670855888661094548),(312,139102919516317),(313,12013690932),(318,138552692973661),(320,12282388532),(321,12550823988),(322,4685936917166730756128),(324,9408668240538688847912),(325,140203907473598),(326,1153061709319733439),(327,8449568153646620778548),(331,103366375022644),(332,4612100396325907234836),(334,557140121031258947366996328593),(335,140754602909879),(336,563017030140674077),(337,9335137994715539218484),(338,103916265185332),(339,103915459944500),(340,636377351374767262843121623218),(341,846777896961998900),(342,828760198978109492),(343,846774597487591476),(344,846777896022474804),(346,5172640918832600321210662622199840),(348,23689936928),(351,886458768070675109866157563942),(353,15101001854),(354,4686022490508392587311),(356,101717106917416),(359,1148557008570122455),(360,139100905775156),(361,139100905906228),(368,9334881264244320534580),(369,9445872513898733871156),(370,12416639016),(371,846777897297674292),(372,103366375276596),(373,9334881264244320411700),(374,15643388447749059264538),(376,103915527053364),(377,623988277066311086771828523061),(378,14363033724),(379,968391030155026484),(380,77077138351537698848776244),(381,828760199582089268),(382,9408979020804721049789),(383,139100905914420),(385,828762948495392820),(386,563012082338177053),(387,4169180355983011192849),(388,1022420481855488052),(389,1022418281489924148),(390,9335025395928627650612),(392,118208037281844),(393,113260906021007),(394,1139543210634485812),(395,1026939476591665204),(396,9445872508950931685533),(403,77380661380303427724353588),(407,140200551833772),(408,7859141735599918260276),(413,117107988676660),(418,104465886666804),(423,12415565864),(428,702630268930662497),(429,99143871148965503710101574),(433,8449581681490282053765),(434,8449437548707335872564),(437,8449437545957482864692),(440,8449437548705657290792),(443,6715186868710013722677),(444,3800421137435417001991),(445,959367336950997044),(446,9408924942419383951412),(448,9445872508950931677236),(449,1153060607525888052),(450,1153060607123234868),(453,4685936921012873895977),(454,3800484190580992426020),(457,104465886642228),(458,573098648869866809690250274831898115383313),(461,633902378027508752306813829160),(462,9445872513898264248477),(465,224306412503116),(467,5192928284428276736200244093747253),(468,15101288663),(471,1477237309136560196),(472,114860939934234693262360653),(473,1711436586065436741),(474,4686022490508124454991),(475,114861382656092463298281516),(476,15033663521),(477,9445818459157326856356),(478,487343506729533701417110764021195110711364),(480,85767611654165),(482,81922609283100),(483,1148513574035103796),(484,846777895552704564),(488,1031427681042202664),(490,1139527816062410804),(491,63477898215842392940002299460090019884),(492,1032535087911376314794867335204),(493,1139511871331786804),(494,2535551293664240163729557437210677),(495,224854020571180),(496,139095066730549),(497,1031441425005322292),(498,9408979020802640289975),(500,7637744768020833730696),(501,140204712583220),(502,9445872513898734010420),(503,140751985369140),(512,307043285919019038964047265836),(513,30528956027997583424258065),(514,886396200550970242669109125157),(518,38387195256955057289469993),(519,959370087072161844),(521,132506252386488),(524,8892362062961568710696),(526,65289853495511063467188277),(528,1085493419445690420),(529,1013398432549085205),(530,7674624745369370665000),(537,841827035328706507723679875078),(539,828762947891413044),(540,68725181423645),(542,1130504672546816052),(543,38388006967746290587664416),(544,66498779274586697919266868),(547,14497013812),(548,69219010019235597269631028),(551,72846230195442449550442628),(553,13614269145679644835878),(554,8117540287063797243956),(557,17181368360),(558,1139537163924963430),(559,132503634845736),(564,8449491592452016078900),(567,8449581680390233628820),(569,9408924968811823866001),(572,846779399838072838405339791364),(573,563003286044172317),(575,38387195049764182105923592),(576,9445818456959444689053),(577,1022632168001088806074351689766),(578,8322211925),(580,77380661308242536896782496),(582,1031444175261311109),(583,8892299031259624218769),(589,9445818456958974992544),(594,1878051627853062164),(595,10920963413135516311560),(596,4685981958111746252841),(598,38388006922706995309355049),(599,13577375657532226019369),(600,1860020734655873062),(601,41875347291908033343314801680727457833),(603,42207877481547381159018757182532493448),(605,4685968447310246895654),(611,1139511873009221686),(620,3434484920534732911179818839794505888987144210),(623,34897589220168481451283079019967882431278680211484),(626,4686022494356817502249),(627,4612194981816908390485),(628,4612194981816908349525),(629,1153061709319864477),(630,3800484193329771479060),(631,8892159396029125402664),(637,15385615950514420883509),(639,7859020123015071555636),(643,1135030266232471759),(645,1135030266232430748),(658,1085493417432424500),(664,68010194893606654997430422),(673,1144037465621446861),(684,15237519568273341603919),(686,8449410521610939695156),(690,1657386792527913039),(693,812177524770745469035511873575),(694,47834460495901),(700,15385147562959034818613),(703,42374274362500237925765276565433253920),(704,45036065863373136742350880),(708,102),(709,631425893449080649251190112412),(710,4612235513113841410093),(711,4169401056556021424148),(712,116558701961237),(717,16980386006),(720,116561924366471),(721,33853944789819433645621292),(725,572010484829167671),(727,972895731307323525),(729,208915598630997),(730,279245719435739153),(731,1135023664799686749),(732,140203907276840),(733,5111761500558124810552009645162629),(734,631422265490741918531276832820),(743,69218825439202669124296756),(749,9408924968811555815614),(750,1153061709319905493),(755,828762948428464278),(756,1130506872912248884),(757,31132791649410708484202504),(763,122108297007137875464544296),(767,886458160914081300625970528297),(769,1842148177978138656),(771,4686035992510107721748),(772,1148541614333288500),(774,1022615853111158436091971485783),(776,1711436585126076501),(777,1085491220154343584),(779,140204511453359),(781,1085493418573537444),(784,4686036006804967432279),(789,7674633752568625463336),(795,314470925933343347038734303240),(800,1391672764910026839),(816,1855509437507485704),(830,534855084593230303423527796868),(831,4381532852986488014811211315847230),(832,77380144817423970446213284),(833,534855083486168915334253674544),(838,9408663727043187736616),(841,57128534202866953104949288),(843,1720444885033345071),(846,12416639028),(847,77379554494590914934702240),(850,14611532742963426402382),(854,968374534258720808),(857,42373787582201126824528365899622785076),(861,77380661330763833635692734),(862,8191178622027387027601),(864,4612172460519632535584),(865,178676679950412),(866,3624304673),(867,1878109354898235477),(868,1612380483202375767),(870,8377269068685576498975337391579191),(871,42540468498608802787249108673230938152),(874,911201249575334557431001243681),(875,1387138925357015081),(877,8449401510561984184360),(878,9298240002419541639200),(884,1139543212245549244),(887,213856219611140),(888,34156139364759487774007332),(889,216055242866692),(891,218254266122244),(892,828759099465596967),(893,1878069770600488980),(894,222652312633348),(896,115759333264102050753159255),(899,61151749671353084752672189138275213332),(901,15385147562958699012137),(902,1445717610041311280),(903,4612235510914550038560),(912,812115869738457612876721233938),(913,6247259489439547166593098463952937),(915,1333122117302255623),(919,3318043),(921,3547421),(923,3350817),(925,3252517),(927,3350821),(929,3252519),(934,1589797059492626440),(936,4169401036213244305413),(937,3547433),(939,213861052039244),(940,217707194990636),(941,11363649242107861958661),(946,563000536660877332),(950,572019281996030039),(952,12581143367518601535526),(955,3547447),(957,220458121805900),(965,3547457),(966,3252549),(975,572019280922140720),(976,3481929),(979,222657145061452),(980,572019281996005463),(981,217709342736460),(983,31133049903827740552118294),(987,33853465129440271045066768),(988,17181368372),(1000,1544804499565822014),(1004,1477234009259409416),(1006,1878056574514536489),(1007,7674566190327542120583),(1008,4649011904371877331020),(1010,93089243672388033121927172),(1016,563003285104361501),(1020,563012082606710825),(1023,3449189),(1024,3481957),(1027,31133566489221897969254408),(1029,3449191),(1030,3481959),(1043,3481969),(1051,1153061709319733421),(1052,139103053717710),(1057,1657393389933207569),(1123,4169419077552741957661),(1127,1540287703718486098),(1128,12618036870511105556559),(1133,1720444885033271358),(1135,6383316631413488566420),(1139,3416421),(1141,9408812373322977894598),(1142,3383639),(1144,3800452665382459850760),(1145,3383607),(1146,3416445),(1147,940940827135494306750597283869),(1148,169328482099236),(1151,14093884496544566927422),(1154,4612235513113439019090),(1160,1080933736470290519),(1161,1531274456680013844),(1162,3383679),(1164,3121521),(1167,140204713017564),(1172,33854018585810625662386222),(1178,17114325164),(1184,1148519072331612310),(1185,3416405),(1186,34156250045217882449068076),(1187,828760198038405174),(1189,3514721),(1190,2892097),(1191,1445708813008764960),(1194,3449173),(1198,563017030878871584),(1204,4685981958111276490793),(1206,139103053660317),(1208,563017030878756896),(1209,11363649242107593523206),(1211,4169401048307872350216),(1212,1720444885033271351),(1213,3023207),(1215,4612194980717195272240),(1216,1855536379099480096),(1217,3320765255823988736044),(1218,999917329071644804),(1219,1139532216055480524),(1227,121510330744989),(1228,105015844151461),(1229,3416373),(1231,4612068869479382556701),(1234,16980386005),(1239,314465485176778209904411656236),(1241,3514709),(1242,17114833080),(1247,3383655),(1249,1720444883154198590),(1251,1711436586065731629),(1254,38388006967750141026107440),(1258,8043753310768959438996),(1260,10773348923201055662093),(1261,279253417023815712),(1263,3514697),(1265,4612235508163019161636),(1266,4612235508163019046932),(1267,3449161),(1269,3579082725450399875080),(1273,3800443658184346435652),(1274,12415582260),(1276,3579091732649788833800),(1277,1396185707164614694),(1281,571987392601571360),(1283,120411020517526),(1286,2287612460464636952584),(1288,1531279404817883156),(1289,1013423728363749521),(1291,175924612145169),(1293,1531279404817883218),(1296,567044848352715553701045698645),(1297,17248952444),(1300,1724930340168548422),(1303,62871706505693199774892168),(1306,38387896201690914952200230),(1307,9664012297),(1308,3320765255821304053764),(1312,9408839379524223475862),(1315,194072191664211),(1316,4612235510913610022941),(1318,302206635342652659244911572934223169110024),(1327,3800466178930859606048),(1330,3547445),(1334,140751918506168),(1335,1477242806694625348),(1341,1878069770264944708),(1344,34155881083315910609518624),(1347,140202431127709),(1352,1148557009375412428),(1353,31133566403654604560826376),(1357,71333560125763489279221905),(1358,17114603735),(1359,10469777441),(1367,38388006967746291124650022),(1372,1153061709319880894),(1377,15237402456538739040278),(1382,8449599696438547423365),(1383,1126024165952250003),(1385,117110270566547),(1389,34155954870293305093259286),(1395,1148541614467752086),(1397,34155954870293305429254226),(1398,1441214007326539793),(1399,1878056576125411364),(1410,14430150840),(1411,193520556802065),(1412,1477234008655208465),(1414,15237506057473788264470),(1418,115465624213973144219402310),(1430,1878056575655247892),(1435,33249260460539738727956502),(1436,77380144799411771631329440),(1441,1860043277261791270),(1444,8781474434586324025489),(1445,34156213174254881468710950),(1448,3800443658184345960468),(1450,9408969982263881269300),(1457,37783433323425291303231529),(1459,14020966716627682312237),(1461,7261949488229886841417075192561680),(1462,470472832268456805746699124823),(1465,1148557009375502524),(1476,1612349146651090982),(1479,138551150108828),(1482,1481744757457436759),(1486,1612349146651205670),(1489,13577375657532561612848),(1493,1612345298226176038),(1495,208915733127260),(1496,1031444175731146949),(1499,116558702747783),(1502,16107307089),(1503,1139534415213011092),(1508,9445881516150320775340),(1511,1130533264211607716),(1512,1153061707238981804),(1514,9445872506201682968733),(1519,3136320334185749331972),(1526,563012082607071261),(1529,1139540462862303411),(1533,1022615853111144877463259627542),(1535,175929444081696),(1538,38388006895683750760792096),(1539,8707709976289488240677),(1540,1531277205727518788),(1541,12987079838376621506589),(1545,1477236208484007941),(1549,13208332681418425950249),(1554,3136315816840482070533),(1560,208915598639163),(1564,1148557009375387855),(1565,13208332683068834242601),(1566,4685909891718528278550),(1567,118209782145156),(1568,4612140935321771155488),(1569,1612345298024325127),(1570,15680304481935450497072),(1572,1819630179841286176),(1575,1153061708514320556),(1577,945824576877196547209141010476),(1578,15385048483766427336781),(1579,1612345298225651719),(1580,1153061709319626942),(1583,175930383753248),(1593,210015244632123),(1594,623989487689483388551901184148),(1596,8892262985418631422092),(1599,33853944789827131569438764),(1602,572024229194088480),(1604,1932097572630560800),(1605,31133566412661803815411720),(1608,8377269068685465818510895134269462),(1611,8412688192243149996164),(1613,623994625845600194305648066696),(1614,9445881516151394664593),(1617,4686035998008270356512),(1619,3099179116718851145732),(1622,1824027674583752780),(1626,120960709206164),(1627,140203907539157),(1630,1148536114828992690),(1633,13577366650332836921392),(1634,1080987069898653895),(1639,1153061708312854651),(1640,1603340847884836949),(1645,1711436585126035547),(1646,563012082002665504),(1656,1720444885033402462),(1657,1022439175701061830),(1658,9408974517204422500559),(1659,1148557009375371469),(1661,8892267488468502978700),(1662,1153061709118578863),(1665,17114734808),(1667,1603350193599430733),(1671,1540282755446136851),(1673,1396172513025081391),(1674,108210298300759652438523911),(1676,7261414632850921361004237825884236),(1679,881501563282706316697627066372),(1684,193520556818449),(1685,68625127698899583332016240310006505542),(1687,139103322177720),(1688,140202833780920),(1690,77380661308242536427020448),(1692,31133418946813199999303688),(1699,3984960646214528458837),(1703,1612350795918622799),(1705,34156213124709237045723168),(1711,34156213151733582917926950),(1715,17114734776),(1719,100615448576132),(1720,12282159236),(1721,972895731307823254),(1723,16980517048),(1727,33249260510085932839911446),(1728,1544791303614152742),(1731,222855504344242878904793227270),(1734,1585320400316006429),(1740,169328482099220),(1741,990910679573217413),(1742,139103322153144),(1744,3726634162789846261780),(1745,1441182120482775072),(1747,9445881516150320775343),(1748,9445881505701805949078),(1751,162730472669201),(1754,31132976175410886998548484),(1757,1153061708313141438),(1761,132503634845841),(1765,972895731106570390),(1768,140204712902846),(1776,1720444884832075831),(1777,17114603736),(1778,9445881507353825247377),(1779,999917878962176135),(1781,122060220833927),(1784,16175079639),(1788,34156213174253781957345348),(1792,1819630178901876768),(1794,77380661420845722727334094),(1797,1130525566757953671),(1807,202317723713553),(1808,1135039063399170237),(1811,1657386792661942313),(1814,72845344589573134576918664),(1815,126038965866607537734197269),(1816,175928370511901),(1819,13208377720165559361615),(1825,238051851051040),(1826,1148518522240155798),(1828,1148557009375502556),(1829,140204712853688),(1833,1585320401457242144),(1837,180326148710470),(1843,14093884491596093415511),(1844,3099219652963989602310),(1846,1837528577726980174),(1847,96718234938697844852711456),(1848,17181712597),(1851,1787976884513071108),(1852,886453927976544622506294968343),(1855,1842018980395655174),(1856,1878069770600489028),(1857,6652877967325561373997792987021382),(1862,15385147558008279416877),(1863,131957436235919),(1864,1603336999258464292),(1865,3800484194429417340950),(1866,563017030140936221),(1871,1657386792662081584),(1872,1031448573710205077),(1873,7261382443689632330002191803170860),(1874,69218862224589580804358277),(1876,140202833797304),(1877,17114603704),(1886,15053106167432971141196),(1887,125909249695949),(1889,140204712583263),(1898,1153054011596595249),(1909,3800484193329906098217),(1910,1153060606586691772),(1917,1612349146651181143),(1918,1612349146651205719),(1922,10846928735012546469897),(1923,1540287703248683030),(1925,31133566489222998084861974),(1926,999919528229519510),(1934,140204713033950),(1936,26296165952668867930267652),(1937,77380144799411770892746909),(1938,1657386790648406055),(1942,999917878961578119),(1945,38386900045993434027507756),(1947,123709689569425),(1949,140202833780893),(1950,16980517080),(1953,14564368470),(1955,1157541660789178452),(1958,9408979020254293754028),(1960,14563328084),(1968,139103322169528),(1970,1819630175009447968),(1971,1085484070777897044),(1972,1477234009930588228),(1976,4686036006804967112745),(1979,140204511600823),(1984,1783478785128718412),(1986,3320796782121629925382),(1988,1441221706256932893),(1992,37783101318059662709833774),(1995,1477237308465479748),(1999,15385134050510213914643),(2003,9445746396066469290144),(2006,15237582618667923464254),(2007,11843381709105365966910),(2010,13134545706773861802025),(2012,32946770778245046251143196),(2014,3136189716049103593478),(2017,15237506057474727665705),(2018,1787975784867209222),(2019,4612194980716792684626),(2020,4686036006804967055413),(2021,314474553005990655443782287404),(2022,13209409048328652177495),(2023,4686036005155699957847),(2025,1616862093603905637),(2026,1396214294936739878),(2029,314473646385412919117069566022),(2032,1387164214124494889),(2034,14021056788619625930829),(2041,14093884496543895789647),(2042,1531292598890307652),(2043,1531292599561445461),(2044,1540300898462031959),(2049,855785096552529959),(2050,1585329197751713884),(2051,1657386792527724585),(2053,208915598770235),(2057,175929444253741),(2058,1657386792661942317),(2063,222109872152620),(2069,140754602909886),(2072,1477295581440581649),(2074,15237474527328594223145),(2075,1585335794821341216),(2082,140204712845525),(2084,1657386791655301168),(2088,115465033918169381509677135),(2090,1531279404482338836),(2097,15053106165233746616398),(2100,1387164214124421140),(2102,14020088505353087189077),(2104,508966136889983024),(2108,1387137825308483604),(2113,7305658333200229924999),(2115,508960090515554321),(2116,1783494178157273166),(2120,4169459609947844452384),(2121,3800421122591674408982),(2122,12544200348022692020230),(2124,1010270297401675909507230244912),(2125,118211795779732),(2128,1477228511097069575),(2132,77380144799408472895103136),(2133,572008833413857312),(2135,180326282944580),(2138,222105577119788),(2145,13135613073080762146893),(2148,1153061708514443439),(2152,4686035998008136097824),(2153,6491133674458167455261598349934598),(2154,4686036006804967055408),(2155,37783101282035265012547652),(2156,1540278906819895303),(2161,9445881505701604622486),(2164,1148519072331612183),(2171,12819292332),(2178,2924897),(2183,1333088032240312328),(2184,4685936918815998140457),(2189,122115602805093649527840881),(2196,3800421130838347161622),(2197,623994323798500117755466940549),(2198,132505782591633),(2201,6936818032816577216652),(2203,123709890871453),(2206,14942425702990713929806),(2209,76171182081805395745759441),(2210,119997989111270446650196038),(2213,1072086299454264667202719465478),(2215,108202661326193491427246103),(2223,1153061709319749852),(2224,122060556394709),(2226,990909030103941206),(2230,11843381705806361255968),(2235,14499703845221684691022),(2241,314474552710833743065242067006),(2244,13134969046239419998249),(2246,855785096552194183),(2247,954848891298914397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753252 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x270c02987d90779 0x24543d08801013a 0x1f0c0ab803b137e 0x187c50881750f7a) (w 0x378204ec3510a8a 0x16fc324804d1daa 0x250c04988591436 0x274001876f0eee)) (q (w 0x21a4191803104e2 0x1a246bb86e505ca 0x284435835108e2 0x3a018c00110e6) (w 0x314c1d18c5f0a96 0x1a5c22b90c307ae 0x202442889550ffe 0x10ac21687830f3a))) (q (q (w 0x16342bc83b5108a 0x21dc3388baf120a 0x28443583510062 0x3e00088730afa) (w 0x3c018cdf110dd 0x3e01e887910e2 0x13624e8f3d002d 0x275204ec0ad0825)) (q (w 0x3ec05f8a071b96 0x12b4338886913ca 0x4439804d10ee 0x21c4007817110f2) (w 0x10d401b8017007a 0x274437404d893a 0xdc00b800f009a 0x3fc0f287aa809b)))) (q (q (q (w 0xf047e280fb091e 0x21cc27683af1812 0x41a204ec86b06a2 0x59c0f140a18b22) (w 0xea437580a1006a 0x216c04e886f093e 0x277c4d98daf0e4e 0x2014401875314ca)) (q (w 0x21ac1c58fb510d2 0x21e44388171009a 0xdc01e800f10e6 0x340a007c0170002) (w 0xd241cd4035893e 0xa543b489b308ae 0x1fc2ea896d0b22 0x32dc43586df1872))) (q (q (w 0x359c172886904ee 0x31e48158680807b 0x584039831b0306 0x9ac1e08003046e) (w 0x13ec42d87650ede 0x21a401e88770376 0x1b7c2388d6705ca 0x2842001ccb710d6)) (q (w 0x21a42c888630092 0x30e403f82e512da 0x5e201ec86b1aee 0xf747e28237063a) (w 0x9dc6898d150eca 0x20243b7857d08e2 0x21a2024c35114f6 0xf443b80490b72))))) (q (q (q (q (w 0x21cc36f800310e2 0x12c65b886b0002 0xc01a886e8007 0xe00b8037001e) (w 0x17c44df86c91a55 0x14747ed400f86de 0xff44c0401786ea 0x1c341a340358ab2)) (q (w 0xcdc2408116806f 0x3ee4347403d8dc6 0x33c2024c671175e 0x8a446790511252) (w 0x12e3c187cb10a2 0x1eba026c5cb0d81 0x1b0a03fc2770342 0x18bc31682010be6))) (q (q (w 0x1a3c1d88722813b 0x28641f87610fd2 0x2baa053cf8513e5 0x2b6203854f148e) (w 0x3e2205aca290d69 0x28e2072c15b129e 0x45b41ff80c70cee 0x3e2407281b9190a)) (q (w 0x3a4191851702b6 0x34a2072cc3d01d6 0x38c207fc15d0572 0x34e208bc5171f5e) (w 0xe8a08fc05d0812 0x180c6c68c0b047a 0x4860ad87810fd2 0x47a091c333096d)))) (q (q (q (w 0xd7c20f411f82ba 0x1bc0c083e9005e 0x462017c265084a 0xa6c4ec81070986) (w 0x31c3ad80150e76 0xc7412986fd0eb2 0x343c0a2872f0642 0x23b47008e31068e)) (q (w 0x1fa43c58a650e66 0x101c2aa87f50fd6 0x2a200ac27702b6 0x1be0ad84d508f6) (w 0x2a668781451cd1 0x260c85a86750541 0x31486941078f4e 0x7843c0829521b2))) (q (q (w 0x1dbc3ba88f31336 0x4662148277057a 0x39dc8a5884b0d49 0x121413b811901d6) (w 0x7242d0859c8233 0x49620c81830bb2 0x4222094c3bb089d 0xdbc2f5412b9cee)) (q (w 0x11347fc8f84826b 0xdbc2148771010e 0x3f942d987a6828b 0x211c3e188552236) (w 0x14cc01e41478f0e 0x44888872807b 0xc436887902eb 0x279c5b5417790de)))))) (q (q (q (q (q (w 0x96c0bcc8ed137e 0x354c3f487ed04ae 0x2e42f784bd0aae 0x520c0c4071e3a) (w 0x143c2aa87e9206a 0x21a420383e10302 0x56001886d10ea 0xcdc1d38c591071)) (q (w 0xc000845d0303 0x95c02f41ab8db2 0xc6c84c871115da 0x4c55c80790dde) (w 0x3e5c21784310bde 0x279c41388cf1f9a 0xcc3c588ed137e 0x1fd43f487ed0fde))) (q (q (w 0x155456d803513f2 0x101c0d5836f1d86 0x5400186d910da 0x604452403582ee) (w 0x1b640008015006a 0xc436807b02ee 0x56437886302b6 0x169a01ac00310d9)) (q (w 0x25144df88271e4a 0x1fa43f785151f22 0x191c33a85c90b8e 0x8ec3608557015a) (w 0xdbc43b84d51492 0x21d40ad84070b12 0x21bc4318015006a 0x17e79b8de4802b)))) (q (q (q (w 0x21da0bbcd9d10d5 0x6ae00181818b36 0x216a0dcc3770b11 0x378c43c405f80be) (w 0x21aa0dcc4a10372 0x2c520dcc1b90ada 0x171c4df89151e66 0x2ffc4b887810b92)) (q (w 0xc9418f867104ae 0x9442ff41bb9ee2 0x26fc3c2840b072a 0x1e0c47a899b0f02) (w 0x6fe50b8787104e 0x21b400a81b90355 0x128411941b98006 0x1a541168f908393))) (q (q (w 0x212477d85a91a9e 0x191c3398675137e 0x7340a887bd1366 0x72443580cb09b6) (w 0xc436858906de 0x1374799823e8197 0x2ae05590790992 0x2e8c71383d309b1)) (q (w 0x209c58a8b891cce 0x20fc42389bf122a 0x2ac0608115175e 0x53c0dd831f064a) (w 0xdbc12b85f11ee2 0x7c0df805e8157 0x1fe443888790dc2 0x21b4055836f0942))))) (q (q (q (q (w 0x15b443585890006 0x6ac065800310da 0x218c43a80150372 0x3e446228146802b) (w 0xc9418f879f0a36 0x2ae12b87a91ee2 0x36c036802f05e5 0x140c05c8878805f)) (q (w 0x2ae2065c50f0183 0x208431385ef126a 0x247c5fd88370b7e 0x101c43c867b0db2) (w 0x36e281836f0eda 0x279c15b908716d5 0x1fb447689bf1686 0xea08ac4070fd2))) (q (q (w 0xeac1df83cb0c56 0x247c0ab8a870a82 0x19ec36c839d0a06 0x4542aa814790f2) (w 0x101c3b680c10a1e 0x4c379411581b6 0x233c3a08f970862 0x1fb4476822513ce)) (q (w 0x27e42aa80330fd2 0x3020a7c40706de 0x454065814f028e 0x21b42c4876d01b6) (w 0x21dc001886f002a 0x329c83c87e48183 0x7046af805b0bea 0x684075813501d2)))) (q (q (q (w 0x32e203836f04ae 0x41c4410831b0c19 0x247c28785bf0c5e 0x101c43c86d90172) (w 0x5428185890eda 0x21bc060825710da 0x229a05cc8770006 0x21b424280b90162)) (q (w 0xc0c088750006 0x3066b782888173 0x2b4c0608063005d 0x2e4344801502c2) (w 0x25ec2b2402f85ca 0xbc42d40db9c6e 0x155c12d8869097a 0x1e2c3f783471c02))) (q (q (w 0x1e341ad87a50f42 0x144409e8f810f4e 0x145c43c80b90a2a 0x101c436858906de) (w 0x456001886f0886 0x3a346898c311305 0x1e943ce877711ea 0x14447c0878d06b6)) (q (w 0x51e13b836f0a2a 0x1a5441f81791089 0x51e20381470b8e 0x2b4c06080630311) (w 0x15240a3886905ca 0x2e408a815d0076 0x21e422180150b12 0xc436886f0a2e))))))) (q (q (q (q (q (q (w 0xc7443440c190e2 0x216c33a802f12ba 0xdc25e825b02fa 0x145428886890dba) (w 0x1614203851710f2 0x2e486b834d0b82 0x21b42c4857d06de 0xde060800310de)) (q (w 0x2dac1cc85f51e09 0x26fc4f38efd1756 0x1a5441f884511da 0x101c1b7815d0a92) (w 0x3e043a180370b82 0x3042be90d7069a 0x21b4437858906de 0xa5201bc0b90006))) (q (q (w 0x299447688f90152 0x2a613b87a50f36 0x208480a817b11f1 0x1cfc2ac85f30ec2) (w 0x4c3c787930eae 0x2a4537839906b6 0xdbc089802f10d2 0x101c082876d10f2)) (q (w 0x21cc05684d1097a 0x110c000809b10b6 0xc437886d006e 0x502009c0150172) (w 0x1eac3d38e77025e 0x21a406d835504ee 0x15f42e090d70032 0x26c42d8013005e)))) (q (q (q (w 0x4143b6887906de 0x2b426884bd080e 0x21b401b800110e6 0x4e05c800310de) (w 0x6613b80cb2125 0x1e147c089e72289 0xbe2038bff027a 0xde3ce810b0f35)) (q (w 0x171c80389190d29 0xbc2a480371d06 0x1fe41b784070a1e 0x20842ac8756805f) (w 0x101c1ad809d0f1e 0x1d4423c403786de 0x2d0c41587070346 0x277c53288ed137e))) (q (q (w 0x134401b87a50f36 0xcdc0178105015a 0x95c3b68879080e 0x6600c88690ff2) (w 0x54089800110e6 0x21bc05c886d0886 0x62009c0130006 0xc43680150226)) (q (w 0x154a00cc5890172 0x4c43a402f929a 0xde586883e8027 0x3f2404dcf3b10f1) (w 0x21a204ec00110e6 0x2e400a809d0392 0x107416f40ad8026 0x18dc1d58bb10332))))) (q (q (q (q (w 0x28ba060c50f0a4e 0x30479b83ab00a6 0x14c4040829d016e 0x2de0b184f701ee) (w 0x146c28e88f50091 0x2ef470f89cd1046 0x3dc418d80b710b6 0x151422181130be2)) (q (w 0x26c3fc887104ae 0x21a44388acd0016 0x1fe425081b309ee 0x2b44368589013a) (w 0x5400980b90006 0x9045a8401390ea 0x12621482771cee 0x26e43484a30465))) (q (q (w 0x5ec42485c90c21 0x133401482991366 0x17243238ea28053 0x203430886911862) (w 0xd2c3e587cf11ea 0x2bac288840713e6 0x39e204ec4cd0852 0x23d44df86910c8e)) (q (w 0xcc1cc879d0f36 0xa473f809d1e0e 0xe8c39d87430092 0xd4c28885151f02) (w 0x13344f98aeb0696 0xdbc203886b0852 0x21b443780b90026 0x21aa014c5890006)))) (q (q (q (w 0xa405c801309ce 0x70a014c86f0b12 0x144405380330072 0x2bac4688f07018a) (w 0x10a4266809d0eca 0xc43684070032 0x21bc01485890172 0x4c435401990ea)) (q (w 0x934312856a8053 0x1e9c80f8aaf0686 0x1cdc0af86a50e86 0x271c72d8e1f1cda) (w 0x1e6c4108baf0d1e 0xb940078781107e 0x1ea400b851b10d2 0x10a42a2811306de))) (q (q (w 0x16242f886711f92 0x2e400c80350052 0x8bc5b5400f802a 0x1e84413878307ee) (w 0x266c2ba88ed137e 0x135c26287610ece 0x5e3b28d99097a 0x38141d586551d7d)) (q (w 0x12f48448575079e 0x38bc4118e1e8067 0x102c05389f30be6 0x314214827706f2) (w 0x19bc85a812c8073 0x57c3678cdd0caa 0x12613b811310b6 0x16cc08c86cd107d)))))) (q (q (q (q (q (w 0xcc02480390742 0xdbc2a280010b0a 0x33406286fd003e 0x1b8400b8fc50e6a) (w 0x9dc1bc81630a66 0x36c84440338852 0xcc43885c11f8e 0x14cc37080171f8a)) (q (w 0x9dc1bc887902c6 0xb9416140178852 0xa42c4801710d2 0x5405c8019006a) (w 0x2ac435400f801e 0x3c05c80130b12 0x233a00bc00310da 0x1f4c416884b0446))) (q (q (w 0x39dc36b80bd0fc6 0x1fc61281c101d2 0x9dc214825706de 0x5c2c4886b0a8a) (w 0x64007800310da 0x1f2009c0b90026 0x36ec2ba865507ce 0x21c443485331eee)) (q (w 0xda014c01f0dc2 0x12f40a9869101ce 0x36ec01485ef1d1e 0x21a47bb83370cde) (w 0x58c37085330002 0xa61b787f910f2 0x4dc79b8d35226d 0x4c014403382ce)))) (q (q (q (w 0xc43680170b12 0x2e40078019002a 0x1464113400f90ea 0x48c0f985e68027) (w 0x56031826b03ea 0x3c748af860b130d 0x34005401799ee 0x662a68690801b)) (q (w 0x3e9c34f8b390755 0xb2014c4a12152 0x1b942818bd5061e 0x3602016c00f0baa) (w 0x194416f811b0332 0x168a01ac2750c9e 0x8a446d84a7063e 0x23d442b868f0766))) (q (q (w 0x1f2c0f0878b0ea6 0xdbc478847d0fa6 0xdd405a40378ce2 0x23e201cc51d0bf6) (w 0x12613b82951cd2 0x3eb407480eb0ec2 0xc8c61e80e500fb 0x21e422d88690a2e)) (q (w 0x1fe001886d0b12 0x30f204eca23001d 0x145c037832300fa 0x21a4001886d06de) (w 0x162403f809d10f2 0x34407b800c80fb 0x1c7c2fb829b04f6 0x1dec3d3820d027e))))) (q (q (q (q (w 0x236c26081f91306 0x1a3c1d88ff30452 0x23d43f48857175e 0x23b40f0878b14ca) (w 0x3c30f87d30f96 0xc436851705ca 0x5401d400d8ce2 0x44f42fb401582ae)) (q (w 0x5414290d10026 0x15147fc847d01ce 0x4e338851706de 0x2ebc1d884c109bd) (w 0x23d440687e910ae 0x1f3c47681e1001a 0x218c56980130f96 0x21e428b867100de))) (q (q (w 0x1fc04e807d05ca 0x21b42c4836f001e 0x370a006c86b0006 0x17bc16f863d050e) (w 0x11f47e6819901ce 0xc6c47689bf1686 0x175443181170242 0x47c42d836f005a)) (q (w 0x21cc88888690a2e 0x1b94001886d0002 0x31c0774013801e 0x315c32884310202) (w 0x23b44df811b08fa 0x44441b785170242 0x21cc2be800310da 0x66412240158002)))) (q (q (q (w 0x15f41b78e931afe 0x183c0cc8b48805b 0x14c08683ab100e 0x1af4091814b0a86) (w 0x98c041802d01ce 0x58418c81fd0666 0x21c400a88630a06 0x151400786e50026)) (q (w 0x47c42d911110d2 0x21b428b800110e6 0x245462940138006 0x278c2e587610982) (w 0x21b428b81271fc2 0x560b886710006 0x46c7e5870b0f95 0x163400a865104f2))) (q (q (w 0x19c4001886d0afa 0x41e200ac5fb0bfa 0x31fc37b80a1014a 0xec426087ab03f2) (w 0x23d43f486910d1e 0x1f4c3e588ed14ca 0xdc23e805700b6 0x19c428b800f0c3e)) (q (w 0x3f3c00a85fb0bfa 0xb6001886d06de 0x5bc392917713c5 0x7e201bc10101da) (w 0x20fc3f480a10762 0x10c401b81a31686 0x3c30f8ff90236 0x17f433891110a2e)))))))) (q (q (q (q (q (q (q (w 0xdbc7e780150bf6 0x56016800310da 0x28442b831f11b5 0x187c00a88ed03c2) (w 0x17f43388517001e 0x56001886d1f9e 0xd408d831b0fa1 0xb407380150ca2)) (q (w 0x4444434801310ee 0x4435887306de 0xc4368517001a 0x1b7c2ee400d90f2) (w 0xe4200ac00f0027 0xd242bd85ef172a 0xfdc2ce85970c7a 0xdbc0c981830bb2))) (q (q (w 0xffc026402d84ce 0xd60ad84d5020e 0xbb201bcc911585 0x346485a8675101a) (w 0x341c05187a71306 0x1d843fd804912e6 0x6940d38035006e 0x9dc357861f1e16)) (q (w 0xdbc032801510ee 0x15f436f800310da 0xde007800d0b12 0xd419081a513b5) (w 0x20040ef403582b6 0x1243b08767137e 0xdc07480eb006a 0x187c01688710afa)))) (q (q (q (w 0x19400a88770d5e 0x1b7c001886d0b12 0x2f44102800f001a 0x143c28885152192) (w 0x3436f800310da 0x17bc3204035801e 0x5a40f3863d11f2 0x87430d85d70af6)) (q (w 0x21b40168c4f0756 0x3c6b386df0006 0xc6c6678f9e805b 0x1ddc53282bd0092) (w 0x1f4c3e581a70bde 0x1b7c23e8e931afe 0xc436836f001e 0x2daa01bc57d04ee))) (q (q (w 0x34a432483410032 0x1e0c42588cf056e 0x23b44df8b431296 0x1d843b4899b14ca) (w 0xdc07480eb0092 0x2a1c054802d10e2 0x21dc01a806f10c6 0x16241b78065002a)) (q (w 0x3c36f800310da 0x359a00ac86b001a 0x6600782b30396 0x39245b983e5130d) (w 0x29941ec402d99ee 0x17bc77d88111012 0x196c2bd81690da2 0xeac10e861b0caa))))) (q (q (q (q (w 0xcdc14f828b1762 0x3c36f800310da 0x21a4007802d10ee 0xa7c548402d8032) (w 0x21a40078cf70dbe 0xd241ec40358032 0x20444048a650fba 0x14543698d190cae)) (q (w 0x21b430f850f0a22 0x3c36f86af0006 0x17bc64e403782e2 0xc436836f1afe) (w 0xa2c1d5841b0afa 0x3c36f829f066e 0x20048c483cc8093 0x3f8409387670b7e))) (q (q (w 0x4e40e3404d82e2 0x39c02682751c8a 0x265c03a8cfb0092 0x216c431841b02c2) (w 0xeb401b811f00de 0xcdc14f828b0756 0xdbc00786df0002 0x64434800310da)) (q (w 0xd443b802d10e2 0x21ac2c48015001a 0x3c3758e70801b 0x36435800d10de) (w 0x21e200ac4a31a05 0x342c4836f01c6 0x52016c00310da 0xb4221800f0006)))) (q (q (q (w 0x167200ac00d0a8a 0x176409281290046 0x43245e882670306 0x21e443185330902) (w 0x110c159808d133e 0x5443786eb0852 0x342428001001e 0x1bac032800310da)) (q (w 0xb6007801510de 0x237c189803f03dd 0x434239814d0116 0x29041d58bd108be) (w 0x14cc67a8f232192 0x21e405f84230782 0x1bac03d808d1b42 0xb443880d301ce))) (q (q (w 0x54437887310da 0x34000800f0006 0x5443786eb00ca 0x23443c402d801e) (w 0xb4001886d0032 0x41e41db4019801a 0x1e74532803591ea 0xd201bc6710f4a)) (q (w 0x15d201ac6711336 0x3124287815f2062 0xdc01a87830096 0x218c0b1836f0c3e) (w 0x3c375802d0872 0x1cdc25e801510de 0x13143d388150746 0x443984290072)))))) (q (q (q (q (q (w 0x21b424284d70ce2 0xeda01ac00d0006 0x1d4c47a872702d6 0x3f1485087a50f3a) (w 0x1e9c40a80350896 0x187c26b84c52112 0x10a401c802d001e 0x1214338800110e6)) (q (w 0xd6001886d001a 0xe3c3db81a3221d 0x11343908fbd0696 0x25544f38ff91e0e) (w 0x2114062875311da 0x2ebc3b2884b107e 0x187c3388039006a 0x121400a8429001e))) (q (q (w 0x21b41b78019001a 0xb400088730006 0x110c01e821a806b 0x121400a886f001e) (w 0x21b400c8869001a 0x41e420240378006 0x202453282950536 0x3448984a50f8e)) (q (w 0x21cc001886d06de 0xf0201fc02d0002 0x21e401b803f007a 0x54437800f006a) (w 0x3e00c8869001a 0x3bac206803710f1 0x340008873001e 0xe016800310da)))) (q (q (q (w 0x1e9a006c1af05ad 0x36346058cad1ca6 0x134475e400f82b6 0xf7c4c18cdb002b) (w 0xc8c0d084528033 0x18436d402d895e 0xd600182610362 0xde001834f0cd5)) (q (w 0xd8a01ec4711e86 0x17c4848403f81be 0x405740498646 0x12434188688097) (w 0x95c0008873153e 0x1a45df404d8006 0x12c43c804d10de 0x3d0c1868f3d10ea))) (q (q (w 0xf443b843508e2 0x1194292404b8006 0xc1a78d76809b 0x26d443788791222) (w 0x4439834f1b3a 0x44444fa40658006 0x1b944d2866710de 0xc032800110e6)) (q (w 0x2694437886d02ea 0x20e2034c04b10ee 0x392400b82fd07e2 0x5e36c85d516e6) (w 0x17bc25e828d0da1 0xdbc2038d5f01e6 0x68400b887504ae 0xfac1c28869153e))))) (q (q (q (q (w 0x1a443c86d90cf6 0x4439806510de 0x21dc4d2804b10da 0xd3c33340178006) (w 0x17c4272404b8006 0x1a600184fe80cb 0x1d600181911d49 0x102402e82550269)) (q (w 0x1fe479848280fb 0x20e0d08e310f02 0xc1a045ccc52105 0x35c156408d84ae) (w 0x1974210409d84e6 0xfe001803e8143 0x463204ec0030139 0xb240f681f10422))) (q (q (w 0x1572051c003036a 0x112052c00301ba 0x236c28780459bd6 0x35cc1b48c1a814f) (w 0xb0415d80e70c9e 0x216442987771016 0x21cc19181a1014e 0xc0008b0513ea)) (q (w 0x2a6188800a814f 0x1354287802f17fd 0x1a2463a8863130a 0x29c00b402f886a) (w 0x21d2053c03d007e 0x2ae434887300ca 0xba056cd0310f1 0x21d4070840701aa)))) (q (q (q (w 0x5c43c826d10de 0x2b401e803f0002 0x23c022402f814e 0x21b401f802f0752) (w 0x165a017c4431ea2 0x11a4185835d1c42 0xf600180170d12 0x2e3c3f8824701f9)) (q (w 0xc05080a4807f 0x33f432a821c808b 0x2a1c02283c7189e 0xbc2022c0030dbe) (w 0x21d4431885b006a 0x1db428b811701fe 0xf8c04e800b0646 0x21cc1a781870892))) (q (q (w 0xc250886f0002 0x37401f8862811f 0x359c43a803d080e 0x21a4437808f10f2) (w 0xbc00080170d12 0x12841a781870892 0x21ca01ec003006e 0x11fa01fc0012222)) (q (w 0x55c0b2885b146e 0x21bc37588730052 0xf40178001007e 0xf400080aa811f) (w 0x23e04780170ce2 0xfa404b82310115 0x5842a080010212 0xdbc894408b810a))))))) (q (q (q (q (q (q (w 0x1d4045800a8143 0x216c4bb806900a6 0x2ec1d5887510f2 0x15140d080dd08de) (w 0x284073807d06de 0xbc01e808f015a 0xc1443140a58006 0xf400b80a510ea)) (q (w 0x2832052c08f015a 0x23402f40a782ae 0x1b8400f8f3b10c6 0x294437887510f2) (w 0x23c056803d0342 0x149202fc00110e6 0x2f24145902b1762 0x1bc041850f0636))) (q (q (w 0xdbc36f804510c6 0x1284437808f10f2 0x401e8873002e 0x116001802f00be) (w 0x20e80290350fd1 0x3e041d6808b0755 0x1a400580150106 0x39dc03c80dd150e)) (q (w 0x16c2f9886300ea 0x25dc6af87f100a6 0x11443a8257080e 0x216c07380eb01d2) (w 0xdbc0d0807d0142 0x1284439887910de 0x4017801700be 0x21a4001808f007a)))) (q (q (q (w 0x75c00d8396802b 0x6e3cd874900b6 0xf4404e80a30015 0x1a74140828f030e) (w 0xd14005402f8006 0xa0419b894101e2 0x43da01ec0030d3a 0x35c412181d5009a)) (q (w 0x1a74140828f088e 0xe4a022c003002a 0x21cc43c843f0636 0x95c00180110002) (w 0x1a74140828f10ea 0x540178017008a 0xa04147803d0006 0x5600180150d3a))) (q (q (w 0x194413f8c430865 0x27ec16089c30c9e 0x1ddc4df891512aa 0xc8c425883f108a) (w 0x56c0078f64802f 0x1160ae85b4805f 0x17412a874d160d 0x1e0432584b0809b)) (q (w 0x16e0ad82a10682 0x145428880571b0d 0x2bac09a80a113e6 0x101c24284cd0852) (w 0xac41848a2080af 0xc0b085bc80bf 0x17e001805e80d3 0x1d62cc82350b2d))))) (q (q (q (q (w 0x21dc1a78d7710e9 0x5443540838006 0x280c4a181028117 0x684267808d8f06) (w 0x218c7c48a9f0692 0xb442ce887310f2 0x1ba410485d50546 0x21d40018001002a)) (q (w 0x1214436808310ee 0x27d4263408f8116 0x23e0018877011e 0x3f45c780350151) (w 0x2c1c42d826b09de 0x17c5d788491296 0x21b43388187069e 0x443588690b56))) (q (q (w 0xc344801504fa 0x68400b8bae806b 0x21a433883b5006a 0x1a2413e800110e6) (w 0xd6047801510d6 0x1d4157876f1fa9 0x17e00a8ea10006 0xc9c0c685d91535)) (q (w 0x216c29f823706fa 0x1a2400a827d009a 0x27600188730342 0x8dc36986550841) (w 0x218c02d831b0a7e 0x128c1a781a1013a 0x21e46818d670dbe 0x544348873006a)))) (q (q (q (w 0xc04780010a8a 0x173c158403590ea 0x160202dc003002a 0x218c1858349099e) (w 0x1a8416885970b3a 0xd3c025840700b6 0x23e0018877030e 0x442024c04910e5)) (q (w 0x23a04ec3230342 0x22c01a80010092 0xb3c25e80f28093 0x95c43c84070db2) (w 0x12144368049011e 0x12601a808b10ee 0x1d437d80bf0615 0xd3c20385570fd6))) (q (q (w 0xc2668035030e 0x155c72187f480eb 0x12403a84cd080e 0x16a024c08b006a) (w 0x16e0018187069e 0xb443c86d90165 0x21cc54f82d100b6 0x443b848510da)) (q (w 0xc024808b006a 0xc4403181f480eb 0x19ac17884a304be 0x540c3834f00b6) (w 0x3afc3ef405b8006 0x379c08483ab0cb6 0x18e29f80f90042 0x141c475825905f1)))))) (q (q (q (q (q (w 0x44ac036848d021e 0x18c105800b0322 0xc1368311002a 0xda4679859880c7) (w 0x19c4bb81910046 0x151403180531e5a 0x8e001853f0c3e 0x17c84186550291)) (q (w 0x63415381c50636 0x2048718da902a6 0xd430f800101f2 0x17e001853f099a) (w 0x1e0c41186d5067d 0x2c0c8912b0d8e 0x1a240ab805f0416 0x187c29f831104ae))) (q (q (w 0x33a02fc003006a 0x23d447990950ea2 0xdcc3a587491286 0x25dc0ec809f06da) (w 0x68412b8407099a 0x198c02f40638006 0x1a240ab80010046 0xd454f803b00b6)) (q (w 0x382c0ac40238a8a 0x1aca02fc53f0042 0x25c19c89992286 0x29040848153012a) (w 0x14fc00a80f90102 0x3642dd40678006 0x82c00580070322 0x8c001831100ce)))) (q (q (q (w 0x21b443c806300a6 0x95c0d08057005a 0x21cc54f803b00b6 0x1240ab80750d12) (w 0xd430f80010a8a 0x472011c8690116 0xc156402d8006 0x126001818a806b)) (q (w 0xac202bc0030555 0xc06e405b8006 0x19e00180d680c7 0x37a03ac0030549) (w 0xc140408f8006 0x27e0018282812b 0xb42052c0030319 0xc16940a98006))) (q (q (w 0x2be00182e0815b 0xb9a059c00305c5 0xc17440b58006 0x2e60018242816f) (w 0x27d205dc00303a9 0xc17540bd8006 0x31600182f08183 0x1ee2063c003052d)) (q (w 0xc17d40cb8006 0x33e00182fe819b 0xc32068c0030605 0xc18840d58006) (w 0x3660018b5481af 0xc5206dc00303b9 0xc18b40dd8006 0x386001832681bf))))) (q (q (q (q (w 0xd12071c0030661 0xc10c40e58006 0x3be001836481db 0xdea079c00306d5) (w 0xc1be40fd8006 0x406001838081ff 0x3c82081c0030705 0xc1e241058006)) (q (w 0x42e00183c8820f 0xf6a087c00303ed 0xc1f541158006 0x46600183ec822f) (w 0x74a08dc00307dd 0xc207411d8006 0x4860018d1e823f 0xcea091c0030841))) (q (q (w 0xc01541258006 0x49e00184368057 0x1152094c0030879 0xc1ea412d8006) (w 0x4de001869c825f 0x149209cc0030415 0xc1a7413d8006 0x5060018186827f)) (q (w 0x17a2028c00300a1 0xc0c241478006 0x4600180108293 0x5fa0a5c0030c11) (w 0xc1e8414f8006 0x54e001837082a3 0x11020abc0030d19 0xc356415d8006)))) (q (q (q (w 0x58e00182f682bf 0x1a0b3c0030d89 0x8ac43740038006 0x21d443b8023002a) (w 0x5ae375804a800f 0x1fa0b7c02310de 0x8c018407f8342 0x51400d812a8063)) (q (w 0x19c401c832300fe 0x3ac1b784290342 0x418a01cc0a101d2 0x3fd42268079215e) (w 0x1dc44ef801b08ee 0xc6c40789bf010e 0x19542bd86d31836 0x2f4409e81230692))) (q (q (w 0x10a40d085332192 0x3a4075836f0dd6 0xe443c40878142 0x21bc018886d010e) (w 0x1c045802302de 0x8c437400790ea 0x1e00385888063 0xda01cc1310bb5)) (q (w 0x1c4344087893e 0x404c8248400800f 0x208471386290cee 0x17c44b480650f02) (w 0x27612b8323013a 0xde00a84a3006d 0xc2091c13f1ec1 0x161404e412b810e))))))))) (q (q (q (q (q (q (q (w 0x4439812b000e 0x19c403288728263 0x409580070262 0x12ec12386f880cb) (w 0x21cc2f890d50646 0x4fc02586e710ee 0xc400381410002 0x21dc04e845c8097)) (q (w 0x19402580010b0a 0x2aa032c015000e 0x12c33880010c3e 0x21ba025c065000e) (w 0x12c09f80230586 0x174205813480cb 0x12e025887880bb 0x44dc51b80a70911))) (q (q (w 0x1432019c2570066 0x6dc49a8155031e 0x684019810f00be 0x14ac35d88730636) (w 0x12c370801f0336 0x194003861f002a 0xc6018849f0002 0xc6c029807f0cc1)) (q (w 0x4240428a13012e 0x59429981a1226e 0xf0c5e781588067 0xcc28683a50bca) (w 0x3cdc8718575014a 0x95c02e885b02ca 0xdbc05080e70a66 0x1b8400f88730162)))) (q (q (q (w 0x54437886d0096 0x194003861f0046 0x1e43480310002 0x80c17780fb0171) (w 0x44c5c78d6700d6 0x540af8875020e 0xb940a981510056 0x7e0418689000e)) (q (w 0x7c43a816b0135 0x7e00382b3002a 0x1a4c0d780cf0551 0x5440a080950196) (w 0x1c00f861f05ca 0x22c110801f810e 0xc600f80368047 0x21b4083860710f1))) (q (q (w 0x22c00f8153017e 0x5040a880a30046 0x1c17280311d56 0x8e8968098803f) (w 0x545db80ef21ed 0x49c06881c7000e 0x3ec018c0b90176 0x1c09b801f0056)) (q (w 0x547b388a48067 0xc201bc007026e 0x1c09b801f0056 0xce019886c8063) (w 0x19c428b84cd0e1d 0x463c0e8404b890a 0x2c28b80f310fa 0x39c07b80f1113e))))) (q (q (q (q (w 0x199c0188f470dd6 0x25400a88a5006e 0x1c09b80330022 0x1bac025886e802b) (w 0x1c09b80110cce 0xde43a8033002a 0x1c09b8d6710f1 0x2e3c0e3404b806e)) (q (w 0x31c07984b280bb 0xf419b800500bf 0x1ec01b804b1196 0x2540198137002a) (w 0x1600f80070056 0x39c18d9003166d 0xc42f8843f06de 0x95c015809510e6))) (q (q (w 0x121409b8429003e 0x4401980050116 0x3dc02f4005800e 0x21e44a3803d066e) (w 0x7c01580950566 0x22c03d8007026e 0x50a002c0050066 0x204030814d021a)) (q (w 0x2a003c16101f2 0xd2008c11f01da 0x2ea00ac08f0292 0x54005806701ea) (w 0x7e04a82e502be 0x1c2015c73d0241 0x1fd43f58c550eee 0x3d92007c00f195a)))) (q (q (q (w 0x684855800f011a 0x28d2007c4cf06a2 0x5cc328842d033e 0x23d4577844d1862) (w 0xc8c4bc88511286 0xaa018c67106a2 0x2bbc04986fd0b0e 0x324061805511ce)) (q (w 0x2c1c20189eb0fd6 0xd440ad84cf0812 0x2c02490f68057 0x25407d80d705b2) (w 0x2a019c15f05ca 0x16a01bc1150182 0x47c092800b0292 0xd5c2e18092807b))) (q (q (w 0x341c88290368093 0x2c0a484ee8097 0x25e442d850f000e 0x1fac4288869160e) (w 0xd44740803301ae 0x3d44438887704fa 0x1409f866b160a 0x81c12e400790da)) (q (w 0x1d7c42283430ffe 0xac6568baf0f06 0xd446208e81058a 0x21c443988630afa) (w 0x301433880011ea2 0x21dc0028a9f0646 0x1c58285b70c3e 0xa82015c13f0cd6)))))) (q (q (q (q (q (w 0x3a5407d8cad0bee 0x21c443188691882 0x59c338813f1ea2 0x19ac0158877000a) (w 0x1e4368007027e 0x21c443984e710e9 0x21dc00280011ea2 0x6a2015c13f0cd2)) (q (w 0x1bb40154055880e 0x1e43786af000e 0x492015c00510e1 0xf202fccb501f2) (w 0x17c35188390042 0x443988750cfe 0x4fc24e8a6d1aee 0x1a8c01e40218646))) (q (q (w 0x4fc5368deb22c2 0x225c02a8894807b 0x35dc0008a9f0042 0xf4287813f025e) (w 0x21b400f802b10da 0x2cb4428401f800e 0xb447f80bf02d2 0x1aac5f9866f028e)) (q (w 0x31cc4e1817c8043 0xf3c41288531d3e 0x8425e896d00a2 0xc8c6fc85bf0b86) (w 0x21a41a884070be2 0x15f4054886b10ea 0x4fc6bb80330056 0x21cc00f800710da)))) (q (q (q (w 0x170c6da40218002 0x37e45408a5f0192 0xd4446384cf0b1e 0x101c54f886b10c6) (w 0x35dc2be88750be2 0x1c00f802b027e 0x21bc00088730042 0x4584285813a800f)) (q (w 0x12740318c96803f 0x21a2010c005086a 0xce43b886300ee 0x68401d85b510b5) (w 0x21d44348c9b0646 0x9c003800110e6 0x426c13781630b5e 0x18c06a812d0042))) (q (q (w 0x86002849d086a 0x19f2013c1370065 0xee24e809502c6 0x127406f80270066) (w 0x3bb41b34027800a 0x45940de8d9b00ea 0xce002849d086a 0x23cc4a58781005d)) (q (w 0x372c07382c10eea 0xc8c0d080331072 0x2f443988630dca 0x127421a800110ea) (w 0x1c0108027160a 0xc42e580588043 0x19c45b1906d1862 0xd4413e8877002e))))) (q (q (q (q (w 0x68425d85fb0bfa 0x5e002832310e2 0x2c0369133039d 0xfd41bf81610272) (w 0x105406b853d010a 0x2a406e81030756 0x11442d84bb0bde 0x443983230342)) (q (w 0x3a013c6e5000e 0x5c0138863153e 0x21ac43a887110e6 0x1c000813710d2) (w 0x5a017c0050042 0x21ac0008873004e 0x3c340114017800e 0x11c42d8dc300e6))) (q (q (w 0x43dc0e38043009e 0x49c0688b09065a 0x3ec3ce850f0172 0x9f443b8a7b1946) (w 0x4435887106a2 0x12f40804023800a 0x2fc0b4819509da 0x1b9405780c1016a)) (q (w 0x59c43480230152 0x21d44388873002e 0xbc003800110d6 0x71a00bc0050042) (w 0x49c05d80d1176e 0x3c434802381f6 0x21ac438887310c6 0xbc00b8005153e)))) (q (q (q (w 0x21bc01080070002 0x21c42548872801f 0x860008017800a 0x3a42013c00f000e) (w 0xc6c0cc81110ff6 0x30fc0728169024e 0x2a40608037005a 0xec43584e710ee)) (q (w 0x21a42be80950012 0x9c05e887110e6 0x1400780070002 0x2401d8022804f) (w 0x2f4013800110d2 0x21bc003800f0042 0xc6c8c1400790da 0x21c438088728013))) (q (q (w 0x4003851712f2 0x2db2007c083000a 0x21cc43480950012 0x428b800990e2) (w 0x20c0038005027e 0x3340ca400f801e 0x12f408090f68043 0xc6c7d687e90aa2)) (q (w 0x21a40b3809516da 0x21cc3729111017a 0x145c43b887510e2 0x14000800f000e) (w 0x9e01f80068047 0x145c01380bd0011 0x8c000800f000e 0x11c417a4009800a))))))) (q (q (q (q (q (q (w 0x8e0a7805a801f 0x21cc004876d000d 0x236a003c86f0002 0xb6c18d8199229e) (w 0x4dc04a80e70172 0x19b2004c915137e 0x9545264027827e 0x184c0b2885b146e)) (q (w 0x443981a10a5a 0x1bac013811b10d2 0x46c4348323093e 0x21b443a86eb093e) (w 0xd2013c02b000e 0x1a010c0050042 0x1a5c4d7402d82d6 0x341c5b389fb12f2))) (q (q (w 0x239c47a88550ce2 0x203443b878b0eee 0xc8c2cd88111012 0x21a42be8c3b0342) (w 0x9c238802b10e6 0xb601680070002 0x5cc4a1810520a9 0x3bac1c6880909b6)) (q (w 0x4152017cc3b01a6 0x2405d87bd017e 0x21cc2be80d301ce 0x121409b80010056) (w 0x4dc209886b004e 0x42004c02d000e 0x407282d700ba 0x21d2008c137012a)))) (q (q (q (w 0x65c43b40098012 0x21cc19180170246 0x4004887110d2 0x9e002800710da) (w 0x66416b831b032d 0x21cc2f88fd3173a 0x4dc697887710e2 0x21b424f8027012a)) (q (w 0x1400480070002 0x1c09f8d9c804f 0x9c3108008805b 0xb443b802b0063) (w 0x5c05e402d8b12 0x2aa00bc0090002 0x5c6ce88770ce2 0xb4003861f0002))) (q (q (w 0x3c01340098012 0xac0188872801f 0x260048001001e 0x1c242817710ed) (w 0xc40048137004e 0x14000887310e2 0x1fac0248bde800f 0x297c2ab80c906e6)) (q (w 0x133c463858f1502 0xd02004c40706a2 0xdd4037400f863a 0x252c47b40178a2a) (w 0x2024407878b11ea 0x14440258d191022 0x1bc0ad801717da 0x5e003836f0afa))))) (q (q (q (q (w 0x49400580d9159d 0x25419a800c8017 0x7ac05a400d85ca 0xb5c020832f029e) (w 0x38c00581b505b6 0x341728095002a 0x5600388788017 0xd543f689e71ed1)) (q (w 0x380473786fd047a 0x134c07480eb02b6 0x304c03c40278986 0x8f42aa83a308ea) (w 0x1e143c489e71296 0x101c26984c3004e 0x9e07480eb02b6 0x4fc6b380231e99))) (q (q (w 0x20e415a4023800a 0xce430b8dd10da2 0x8a016c6d90cf6 0xb4067811908c6) (w 0x1b6443783b9080e 0x367433d812f1c96 0x8e09f8d6710ea 0xb64358b0510d9)) (q (w 0x11b4018c617132d 0x53c32f809f0406 0x4fc0a3805b00ae 0x4a4018815c8067) (w 0x208c4218b6a8063 0x6b43ce87cb1012 0xcc062803102d2 0x2fb486b88630692)))) (q (q (q (w 0x21cc2be802d06de 0x8c43b88710002 0x21ac437840710d2 0x4fc00a8d6710ea) (w 0x18c1ac402d800a 0x8c43b886f005a 0x546b3887510d6 0x34c40028871027e)) (q (w 0x8e00a813f10d6 0x218c054857f0165 0xd44203819d0012 0x3aa433d86d910de) (w 0x4439822110ee 0x21c409f8d6710ea 0x1f846a34009800a 0x21b471b8ff71fca))) (q (q (w 0x3aa44df89b3108e 0x21bc3fd88031002 0x242e084e719a2 0x21cc43888750046) (w 0x4fc00080151ace 0x7a004c005000e 0x42c0ab401f8a7e 0x3409f80c5016e)) (q (w 0x2c435400d8012 0x240008583002a 0x359c43a400b800a 0x13a2011c015027e) (w 0x110c43888730436 0x3443b8023000a 0x240058015022e 0xcdc00840098002)))))) (q (q (q (q (q (w 0x1a471682488017 0x2a1c006c16101fe 0x369c01281328023 0x38c01080bb066a) (w 0x25436f80fd00c6 0x45c0058009026e 0x866d180088017 0x762011ccb710d9)) (q (w 0x6c37e8053049e 0x3a400887770ea6 0x216c40889bf01d6 0x1f461d836f0142) (w 0x443981a10046 0x24438886f10d2 0x5c4364011800a 0x218c0008873003e))) (q (q (w 0x21dc008887110de 0x2c00280150026 0x21d44358009002a 0x126c27980388017) (w 0x21b47a18ae7003a 0x28dc64540118dc6 0xdbc014816510b6 0x21c4434800110e6)) (q (w 0x54371886b0022 0x4600280090016 0x4400a814b10d5 0x1b84738400b8016) (w 0x2e00588748023 0x150449a80ad0121 0x1b6433d8f1d0da2 0x203c0138c888027)))) (q (q (q (w 0x242038c3b0142 0x21c443983b910c6 0x26d4437886d017a 0x408e8015208a) (w 0x14005861f10ee 0x17d48058018802f 0x2d2c0b688f50be6 0x684378882312fe)) (q (w 0x21cc2e08cc30afa 0x101c12b887110d2 0xd6200cc0050012 0x101c378816901fa) (w 0x21bc43980190b82 0x2c00b800110e2 0x2e43580050012 0x2c43580110029))) (q (q (w 0x286a008c4430017 0x23cc4df8943057e 0x2c0d087810f06 0x3f0c3de40178012) (w 0x260c40c8ff70c02 0x297c007802103f6 0x1c00483511882 0x301c549400f8016)) (q (w 0x341d580530bbe 0x58407f807318f2 0x3e409c400d8012 0x87c00680030112) (w 0x8dc070816101fe 0x8dc102800f153e 0x684026885b002e 0x21dc434827d06a2))))) (q (q (q (w 0x187c437887110e6 0x14008800b0012 0xe29f86df0002 0x3604a81371979) (w 0xe00a80db0006 0x17bc27585bf1bf1 0x21dc00986d90b16 0xd4420380190afa)) (q (w 0x4438887510e6 0x14fc002800b0022 0x34001801510de 0xe00a8a9d002a) (w 0x684017400590da 0x1401580090016 0x21cc00580030442 0x25487440038002))) (q (w 0x2f4434887901a6 0x2c002802b0006 0x8873000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h116 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have good : Claims4 f s2753252 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u36 Z2023 36),(R Z2830 u53 53)⟩,⟨⟨(R u79 Z331 79),Z3953,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1265 121),Z2198,(R u121 Z3143 121)⟩,⟨Z618,Z1496,Z2373,Z3327⟩,⟨Z921,Z1810,(R u121 Z2516 121),Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,(R Z2059 u100 100),Z2862⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1317,(R u124 Z2261 124),Z3199⟩,⟨Z708,(R u32 Z1558 32),(R Z2408 u15 15),Z3418⟩,⟨Z945,(R u37 Z1879 37),Z2607,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),(R Z2112 u97 97),Z2909⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3240⟩,⟨(R u79 Z766 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u79 Z2428 79),Z3500⟩,⟨Z982,(R u101 Z1935 101),Z2764,Z3710⟩⟩,⟨⟨⟨Z173,Z3914,Z173,Z173⟩,Z1215,Z2154,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z506 u76 76),Z1422,Z2352,(R u124 Z3296 124)⟩,⟨(R u79 Z805 79),Z1757,Z2472,Z3563⟩,⟨Z1018,Z1983,Z2796,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u36 Z2029 36),Z2839⟩,⟨⟨(R u79 Z346 79),Z3960,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1277 121),Z2205,Z3158⟩,⟨(R u79 Z645 79),Z1543,Z2377,Z3335⟩,⟨Z925,(R u36 Z1819 36),Z2560,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u57 Z2067 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4123,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1336 u122 122),(R u37 Z2290 37),(R Z3207 u122 122)⟩,⟨Z720,Z1571,Z2413,Z3427⟩,⟨(R Z957 u17 17),(R u101 Z1895 101),(R (R Z2618 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1187 32),Z2126,(R u57 Z2924 57)⟩,⟨⟨Z477,Z4163,Z477,Z477⟩,Z1370,Z2339,Z3251⟩,⟨(R u79 Z770 79),Z1712,Z2439,Z3508⟩,⟨(R Z988 u81 81),(R u101 Z1939 101),Z2768,Z3716⟩⟩,⟨⟨⟨Z247,(R (R Z3924 u12 12) u76 76),Z247,Z247⟩,Z1224,(R Z2166 u122 122),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨Z528,(R (R Z1441 u76 76) u96 96),Z2358,Z3304⟩,⟨Z883,Z1765,Z2477,Z3569⟩,⟨Z1029,(R u101 Z1988 101),(R Z2802 u117 117),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),Z2045,Z2849⟩,⟨⟨Z388,Z4056,Z388,Z388⟩,Z1296,(R Z2217 u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z669 u69 69),(R Z1547 u96 96),Z2383,Z3351⟩,⟨Z929,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2567 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,(R u85 Z1156 85),(R u57 Z2080 57),Z2887⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1340 u122 122),(R u101 Z2310 101),Z3225⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),(R u79 Z2417 79),Z3452⟩,⟨Z968,(R u37 Z1908 37),Z2636,Z3670⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,Z1195,(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨(R Z481 u12 12),Z1378,Z2343,(R Z3259 u123 123)⟩,⟨(R u79 Z774 79),(R u36 Z1726 36),(R (R Z2458 u44 44) u64 64),Z3514⟩,⟨(R Z1010 u28 28),(R u37 Z1959 37),(R Z2777 u53 53),Z3722⟩⟩,⟨⟨⟨Z286,(R (R Z3932 u12 12) u76 76),Z286,Z286⟩,(R Z1232 u96 96),Z2170,(R u57 Z3106 57)⟩,⟨(R u79 Z550 79),(R u85 Z1478 85),Z2365,Z3318⟩,⟨Z898,(R u36 Z1774 36),Z2483,Z3575⟩,⟨(R Z1039 u116 116),(R u101 Z1998 101),Z2811,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2052,(R Z2855 u117 117)⟩,⟨⟨Z402,Z4063,Z402,Z402⟩,(R (R Z1313 u30 30) u58 58),(R Z2222 u123 123),Z3187⟩,⟨(R Z697 u30 30),(R Z1552 u96 96),Z2390,Z3395⟩,⟨Z936,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2591 u116 116) u122 122),Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u121 Z2100 121),Z2900⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1362 u28 28),(R u101 Z2320 101),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),(R u79 Z2424 79),Z3488⟩,⟨Z972,(R u37 Z1915 37),(R (R Z2644 u116 116) u123 123),Z3696⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3886,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1201,Z2144,(R u121 Z2941 121)⟩,⟨Z502,(R Z1390 u123 123),Z2347,(R u124 Z3291 124)⟩,⟨(R u32 Z791 32),Z1732,Z2462,Z3521⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1970 37),Z2792,Z3742⟩⟩,⟨⟨⟨Z292,(R (R Z3939 u12 12) u76 76),Z292,Z292⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨(R u79 Z556 79),(R u85 Z1487 85),Z2369,Z3322⟩,⟨(R Z904 u17 17),Z1785,Z2487,Z3589⟩,⟨(R u21 Z1046 21),(R u36 Z2016 36),Z2815,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3782,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2024 36),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z334 79),Z3954,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),Z2200,(R u121 Z3144 121)⟩,⟨(R (R Z639 u5 5) u15 15),Z1532,Z2374,Z3328⟩,⟨Z922,Z1811,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R Z2060 u100 100),Z2863⟩,⟨⟨(R u1 Z411 1),Z4117,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1325,(R (R Z2271 u76 76) u100 100),Z3200⟩,⟨Z712,(R u32 Z1560 32),Z2409,Z3420⟩,⟨Z946,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2613,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2117,(R Z2910 u116 116)⟩,⟨⟨Z466,Z4147,Z466,Z466⟩,(R Z1367 u59 59),Z2333,Z3241⟩,⟨(R u79 Z767 79),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2429,Z3501⟩,⟨(R Z983 u81 81),(R u101 Z1936 101),Z2765,Z3712⟩⟩,⟨⟨⟨Z179,(R (R Z3918 u12 12) u76 76),Z179,Z179⟩,Z1218,Z2156,(R u124 Z3097 124)⟩,⟨(R Z507 u76 76),(R u124 Z1424 124),Z2353,Z3298⟩,⟨(R u79 Z807 79),Z1758,Z2473,Z3564⟩,⟨Z1020,(R u101 Z1985 101),Z2797,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3787,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1082 21),(R u36 Z2030 36),Z2840⟩,⟨⟨(R Z349 u69 69),Z4030,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1280 121),Z2207,Z3166⟩,⟨(R u79 Z647 79),Z1544,Z2379,Z3337⟩,⟨Z926,(R u36 Z1822 36),(R (R Z2562 u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1337 u122 122),Z2299,(R Z3209 u122 122)⟩,⟨Z721,(R Z1579 u15 15),Z2414,Z3430⟩,⟨(R Z959 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2619 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,Z2135,(R u57 Z2925 57)⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,Z1372,Z2340,Z3252⟩,⟨(R u79 Z771 79),(R u36 Z1723 36),Z2444,Z3509⟩,⟨Z989,(R u101 Z1941 101),Z2770,Z3718⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z3929 u12 12) u76 76),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1227,(R Z2167 u122 122),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨Z532,Z1447,Z2359,(R u124 Z3307 124)⟩,⟨Z894,(R u36 Z1770 36),Z2479,Z3570⟩,⟨Z1036,(R u101 Z1995 101),(R Z2803 u117 117),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2046,Z2850⟩,⟨⟨Z389,Z4057,Z389,Z389⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2219 u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨Z671,(R Z1548 u96 96),Z2385,Z3352⟩,⟨(R Z930 u81 81),(R (R u36 Z1840 36) u44 44),Z2586,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3837,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),(R Z2086 u33 33),Z2888⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R u101 Z2311 101),Z3231⟩,⟨(R u79 Z757 79),(R u79 Z1596 79),(R u79 Z2418 79),Z3458⟩,⟨Z969,(R u37 Z1910 37),Z2639,Z3680⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u32 Z1197 32),(R (R Z2141 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z491,Z1381,Z2344,(R Z3260 u123 123)⟩,⟨(R u79 Z775 79),(R u36 Z1727 36),(R Z2459 u64 64),Z3515⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1960 37),(R Z2778 u53 53),Z3724⟩⟩,⟨⟨⟨Z287,(R (R Z3933 u12 12) u76 76),Z287,Z287⟩,(R Z1233 u96 96),Z2183,(R u57 Z3111 57)⟩,⟨(R u79 Z551 79),(R u85 Z1481 85),Z2366,Z3319⟩,⟨Z899,(R u36 Z1775 36),Z2484,Z3577⟩,⟨(R Z1040 u116 116),(R u101 Z2000 101),Z2812,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),Z2053,(R Z2856 u117 117)⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2250,Z3193⟩,⟨Z698,Z1553,Z2394,Z3412⟩,⟨Z941,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2592 u122 122),Z3652⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R u121 Z2102 121),(R Z2906 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u28 28) u59 59),Z2325,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z762 79),(R Z1601 u96 96),Z2425,Z3491⟩,⟨Z979,(R u101 Z1932 101),(R (R Z2645 u116 116) u123 123),Z3703⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z3895 u12 12) u76 76),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u32 Z1202 32),Z2145,(R u121 Z2942 121)⟩,⟨Z503,(R Z1391 u123 123),Z2348,Z3292⟩,⟨(R u32 Z793 32),(R Z1737 u33 33),Z2466,Z3524⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1971 37),Z2793,Z3746⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3945,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨(R u79 Z557 79),(R u85 Z1488 85),Z2370,Z3323⟩,⟨(R Z906 u17 17),(R Z1791 u33 33),Z2488,Z3594⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2017 36),Z2823,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2025,Z2837⟩,⟨⟨(R u79 Z335 79),Z3957,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),Z2201,(R u121 Z3150 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1533,Z2375,Z3331⟩,⟨Z923,(R (R Z1813 u97 97) u100 100),Z2541,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R Z2062 u100 100),Z2875⟩,⟨⟨(R u1 Z414 1),Z4120,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1326,(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨Z718,(R u32 Z1562 32),Z2411,Z3424⟩,⟨Z954,(R u101 Z1889 101),(R (R Z2615 u52 52) u59 59),Z3660⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,Z2122,(R Z2911 u116 116)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,Z1368,Z2335,Z3245⟩,⟨(R u79 Z768 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2435,Z3505⟩,⟨(R Z984 u81 81),(R u101 Z1937 101),Z2766,Z3713⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3922 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1220,Z2158,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨(R Z509 u76 76),(R u124 Z1429 124),Z2355,(R u124 Z3301 124)⟩,⟨(R u79 Z812 79),(R (R Z1760 u97 97) u100 100),Z2474,Z3566⟩,⟨Z1023,(R u101 Z1986 101),Z2798,Z3755⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,(R u21 Z1083 21),Z2031,Z2841⟩,⟨⟨Z370,Z4033,Z370,Z370⟩,(R Z1282 u81 81),Z2211,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u79 Z648 79),Z1545,Z2380,Z3339⟩,⟨Z927,(R u36 Z1825 36),(R (R Z2563 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u57 Z2074 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1338 u122 122),(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨Z723,(R u79 Z1591 79),(R u79 Z2415 79),Z3443⟩,⟨(R Z962 u17 17),Z1905,Z2632,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1191 32),(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,Z1373,Z2341,Z3257⟩,⟨(R u79 Z772 79),(R u36 Z1724 36),Z2450,Z3510⟩,⟨Z990,Z1957,Z2771,Z3719⟩⟩,⟨⟨⟨Z284,(R (R Z3930 u12 12) u76 76),Z284,Z284⟩,(R Z1229 u96 96),(R Z2168 u122 122),(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1470 u30 30),Z2361,(R Z3314 u96 96)⟩,⟨Z896,(R u36 Z1771 36),Z2480,Z3572⟩,⟨(R Z1037 u116 116),(R u101 Z1996 101),(R Z2804 u117 117),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1107 85),Z2047,Z2851⟩,⟨⟨Z400,Z4058,Z400,Z400⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2220 u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z684,(R Z1549 u96 96),Z2387,Z3372⟩,⟨(R Z932 u81 81),(R (R u36 Z1841 36) u52 52),(R (R Z2588 u116 116) u122 122),Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3841,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),(R u121 Z2093 121),Z2889⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1353,(R u101 Z2316 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z759 79),Z1597,Z2420,Z3471⟩,⟨Z970,(R u37 Z1911 37),(R (R Z2641 u116 116) u123 123),Z3683⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3884,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u32 Z1199 32),(R Z2142 u58 58),(R u121 Z2939 121)⟩,⟨Z492,Z1384,Z2345,(R Z3262 u123 123)⟩,⟨(R u79 Z776 79),(R u36 Z1728 36),(R (R Z2460 u44 44) u64 64),Z3517⟩,⟨(R Z1012 u52 52),(R u37 Z1961 37),Z2790,Z3733⟩⟩,⟨⟨⟨Z288,(R (R Z3936 u12 12) u76 76),Z288,Z288⟩,Z1235,Z2188,(R u57 Z3112 57)⟩,⟨Z554,(R u85 Z1482 85),Z2367,Z3320⟩,⟨Z901,Z1782,Z2485,Z3578⟩,⟨(R Z1041 u116 116),Z2009,Z2813,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),Z2057,(R Z2858 u117 117)⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,Z1315,(R u124 Z2252 124),Z3194⟩,⟨Z701,(R u32 Z1554 32),Z2399,Z3415⟩,⟨Z943,(R u37 Z1873 37),(R (R Z2593 u116 116) u122 122),Z3653⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R Z2907 u116 116)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R (R Z1364 u28 28) u59 59),Z2329,(R Z3237 u59 59)⟩,⟨(R u79 Z763 79),(R u32 Z1614 32),(R u79 Z2426 79),Z3495⟩,⟨Z980,(R u101 Z1933 101),(R Z2646 u123 123),Z3707⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3900,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1205,Z2147,(R u121 Z2943 121)⟩,⟨Z504,(R Z1392 u123 123),Z2349,Z3293⟩,⟨(R u32 Z797 32),Z1755,Z2467,Z3525⟩,⟨Z1016,(R u37 Z1972 37),Z2794,Z3747⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3950,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨Z558,(R u85 Z1490 85),Z2371,Z3325⟩,⟨(R Z908 u17 17),Z1808,(R u57 Z2490 57),Z3608⟩,⟨(R u85 Z1060 85),Z2019,Z2824,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u36 Z2028 36),Z2838⟩,⟨⟨(R u79 Z343 79),Z3959,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1274 121),Z2203,(R Z3155 u117 117)⟩,⟨(R (R Z644 u5 5) u15 15),Z1536,Z2376,Z3333⟩,⟨Z924,(R (R Z1814 u97 97) u100 100),Z2548,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),Z2064,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4122,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1328,(R u37 Z2287 37),(R Z3206 u122 122)⟩,⟨Z719,Z1566,(R u79 Z2412 79),Z3425⟩,⟨Z956,(R u101 Z1891 101),(R (R Z2616 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2124,(R u57 Z2923 57)⟩,⟨⟨Z476,Z4153,Z476,Z476⟩,Z1369,Z2336,Z3246⟩,⟨(R u79 Z769 79),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2437,Z3506⟩,⟨(R Z985 u81 81),(R u101 Z1938 101),Z2767,Z3715⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z3923 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1221,(R Z2164 u122 122),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨Z512,(R u124 Z1435 124),Z2356,(R u124 Z3302 124)⟩,⟨Z818,(R (R Z1761 u97 97) u100 100),Z2475,Z3568⟩,⟨Z1026,(R u101 Z1987 101),Z2799,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3791,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),Z2035,Z2842⟩,⟨⟨Z379,Z4054,Z379,Z379⟩,Z1288,Z2214,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z651,Z1546,Z2382,Z3341⟩,⟨Z928,(R u36 Z1831 36),(R (R Z2565 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1339 u122 122),(R u101 Z2307 101),Z3211⟩,⟨(R u79 Z755 79),Z1592,Z2416,Z3447⟩,⟨Z967,(R u37 Z1907 37),Z2633,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1193 32),(R Z2139 u44 44),(R u57 Z2927 57)⟩,⟨(R Z480 u12 12),Z1375,Z2342,(R Z3258 u123 123)⟩,⟨(R u79 Z773 79),(R u36 Z1725 36),(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨Z992,Z1958,(R Z2776 u53 53),Z3721⟩⟩,⟨⟨⟨Z285,(R (R Z3931 u12 12) u76 76),Z285,Z285⟩,(R Z1230 u96 96),(R Z2169 u122 122),Z3105⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1475 85),Z2362,Z3317⟩,⟨Z897,(R u36 Z1773 36),Z2482,Z3574⟩,⟨(R Z1038 u116 116),(R u101 Z1997 101),Z2806,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2051,Z2852⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,(R (R Z1312 u28 28) u58 58),(R Z2221 u123 123),Z3186⟩,⟨(R Z692 u30 30),(R Z1550 u96 96),Z2388,Z3394⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2589 u116 116) u122 122),Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),(R u121 Z2096 121),Z2894⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1358,(R u101 Z2317 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z760 79),(R u79 Z1598 79),(R u79 Z2421 79),Z3475⟩,⟨Z971,(R u37 Z1913 37),(R (R Z2642 u116 116) u123 123),Z3689⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3885,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1200 32),(R (R Z2143 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨Z495,(R Z1389 u123 123),Z2346,(R Z3263 u123 123)⟩,⟨Z777,Z1729,(R (R Z2461 u44 44) u64 64),Z3519⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1969 37),Z2791,Z3737⟩⟩,⟨⟨⟨Z289,(R (R Z3938 u12 12) u76 76),Z289,Z289⟩,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨(R u79 Z555 79),(R u85 Z1484 85),Z2368,Z3321⟩,⟨Z903,Z1783,Z2486,Z3579⟩,⟨(R u21 Z1044 21),Z2011,Z2814,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R Z2058 u100 100),Z2859⟩,⟨⟨Z405,Z4115,Z405,Z405⟩,Z1316,(R u124 Z2255 124),Z3198⟩,⟨Z705,(R u32 Z1557 32),(R Z2406 u15 15),Z3417⟩,⟨Z944,(R u37 Z1875 37),Z2594,Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),(R u121 Z2109 121),(R Z2908 u116 116)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R (R Z1365 u28 28) u59 59),Z2330,Z3239⟩,⟨(R u79 Z765 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u79 Z2427 79),Z3496⟩,⟨Z981,(R u101 Z1934 101),Z2753,Z3708⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3911,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1214,Z2152,(R u121 Z2944 121)⟩,⟨Z505,(R Z1393 u123 123),Z2351,(R u124 Z3295 124)⟩,⟨(R (R Z799 u12 12) u15 15),Z1756,Z2471,Z3550⟩,⟨Z1017,(R u37 Z1974 37),Z2795,Z3749⟩⟩,⟨⟨⟨Z319,Z3951,Z319,Z319⟩,(R u57 Z1251 57),Z2197,(R u121 Z3138 121)⟩,⟨(R Z562 u76 76),(R u85 Z1493 85),Z2372,Z3326⟩,⟨Z920,Z1809,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3613⟩,⟨(R u85 Z1062 85),(R u36 Z2022 36),(R Z2829 u53 53),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
