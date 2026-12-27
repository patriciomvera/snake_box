import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772074038) (lf 57349) (lf 57349)) (lf 11879686309) (lf 663569) (lf 141304224555201)) (node (lf 13892722831) (lf 1396149973036711974) (lf 16980353243) (lf 3473719)) (node (lf 153933775577110) (lf 35738356211759) (lf 1062975421309026468) (lf 3375473)) (node (lf 1368227) (lf 1035945575395639430) (lf 1657385143260282928) (lf 15771861020))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 1810649) (lf 3514795)) (node (lf 10109185075051814371347) (lf 4228341787) (lf 1576312102422495310) (lf 3227973)) (node (lf 10478164998020239958028) (lf 1564847) (lf 1071983720075411622) (lf 3441021)) (node (lf 6641602578041397330052) (lf 1794253) (lf 141303956185305) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 15772336214) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 972895731106496662) (lf 3277083)) (node (lf 12147990661) (lf 68723570860085) (lf 1827023) (lf 3408215)) (node (lf 1318945) (lf 1153027620096835744) (lf 1007723) (lf 16644177936)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 1711436586065690716) (lf 12215189558))) (node (node (node (lf 92919001325703) (lf 16644882534) (lf 92919001325703) (lf 92919001325703)) (lf 92484965266054652776169490) (lf 6376087579) (lf 3260715)) (node (lf 10268893319) (lf 139100906021021) (lf 9445746397716005126304) (lf 3228003)) (node (lf 12953329817) (lf 125907840311429) (lf 139104127393965) (lf 15771828248)) (node (lf 1925293) (lf 14966972615) (lf 17248805055) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 123159329751244) (lf 3187075)) (node (lf 927837190414786694) (lf 11437260579116744491030) (lf 16980386013) (lf 3211583)) (node (lf 972865490711134344) (lf 12953575611) (lf 13208337187768711561254) (lf 3482023)) (node (lf 55528894341157) (lf 7046995977) (lf 1007699) (lf 1376419))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 52232641470487) (lf 3178765)) (node (lf 10403111059) (lf 12685107355) (lf 123710025162959) (lf 3408201)) (node (lf 103914386186381) (lf 1441187619047702576) (lf 860263) (lf 3383707)) (node (lf 56628540203047) (lf 1925327) (lf 16712007896) (lf 15302156388))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 16711885015) (lf 3490077)) (node (lf 810733705035399300) (lf 68723839311925) (lf 1585320401457348688) (lf 3178845)) (node (lf 35736342732817) (lf 680003) (lf 2056427) (lf 10939990040)) (node (lf 1044931881915957412) (lf 13758931085) (lf 1711436585126035516) (lf 14362673238))) (node (node (node (lf 1155085) (lf 16912449643) (lf 1155085) (lf 1155085)) (lf 12550856883) (lf 1810525) (lf 3244337)) (node (lf 118207768879239) (lf 139101174472877) (lf 6913040483) (lf 3457381)) (node (lf 15101075617) (lf 5839118407) (lf 1135037413930401964) (lf 10940022812)) (node (lf 1532067) (lf 16040714383) (lf 140754267521214) (lf 12080472116)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 1761491) (lf 3252619)) (node (lf 97316511015053) (lf 104465887019174) (lf 14832738461) (lf 3375425)) (node (lf 10537361555) (lf 12953575607) (lf 128108608413863) (lf 3391859)) (node (lf 99517413531813) (lf 1477237857751449608) (lf 679987) (lf 12215148598))) (node (node (node (lf 13221798021) (lf 2031683) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 1540282755446259734) (lf 3490067)) (node (lf 1253523) (lf 16845889723) (lf 15101321423) (lf 3539273)) (node (lf 14966595735) (lf 106115691421873) (lf 136904835915945) (lf 11275468816)) (node (lf 100617059377319) (lf 1679437) (lf 8389615675) (lf 1925155))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 797232803100295312) (lf 16711950553) (lf 3326245)) (node (lf 30238247673863) (lf 68723570810925) (lf 1585320401323032608) (lf 3318163)) (node (lf 53328528744465) (lf 1728707) (lf 7315693613) (lf 105563317338136)) (node (lf 1044931881915941000) (lf 1695823) (lf 1153060609606910140) (lf 1376363))) (node (node (lf 95118293082253) (lf 1387141674136125476) (lf 68725987057741) (lf 3391797)) (node (lf 118209782145171) (lf 139100905906333) (lf 1876069) (lf 3408231)) (node (lf 123708011454617) (lf 56630687948871) (lf 13503516619794991923246) (lf 105563585773596)) (node (lf 3288703013) (lf 663631) (lf 17249050873) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 138551351017536) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 14430134419) (lf 3326211)) (node (lf 7674638256168252850316) (lf 855784546461073558) (lf 1826911) (lf 3506497)) (node (lf 981886983818403986) (lf 1564859) (lf 1071984270166999238) (lf 3219847)) (node (lf 125906229469349) (lf 745551) (lf 2056371) (lf 1597475))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 4362477613) (lf 122610110881943) (lf 3473689)) (node (lf 1286297) (lf 1548349) (lf 1827035) (lf 3260747)) (node (lf 999903581619568790) (lf 1153027620231151792) (lf 1925227) (lf 13087408144)) (node (lf 127005875314855) (lf 7315497029) (lf 2056411) (lf 2031779))) (node (node (node (lf 1677860873) (lf 16644866148) (lf 1677860873) (lf 1677860873)) (lf 3959857203) (lf 1117015867454570648) (lf 3326247)) (node (lf 47832446984199) (lf 106115557187765) (lf 123709622460577) (lf 3473761)) (node (lf 10805813393) (lf 5167947781) (lf 68726792429613) (lf 123155503644696)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 17249034479) (lf 100067638165556))) (node (node (lf 1171471) (lf 12685058213) (lf 12839366271999406604316) (lf 3522869)) (node (lf 118209782145159) (lf 9298010295745849426076) (lf 130307766132901) (lf 3211631)) (node (lf 319523) (lf 127007486173319) (lf 1076488969238724782) (lf 123155772080156)) (node (lf 4094009381) (lf 6510223437) (lf 17249018049) (lf 123157516910646))))) (node (node (node (node (node (lf 155653) (lf 16644489270) (lf 155653) (lf 155653)) (lf 12685025453) (lf 6510223377) (lf 141303956119745)) (node (lf 11745222791) (lf 1396149973036711958) (lf 14832853149) (lf 3506487)) (node (lf 153933305790472) (lf 1432179870104240174) (lf 1892455) (lf 3408241)) (node (lf 1466531) (lf 5436399685) (lf 1657385142991847472) (lf 16644276252))) (node (node (node (lf 2483134469) (lf 15301640259) (lf 2483134469) (lf 2483134469)) (lf 16040468655) (lf 1777861) (lf 3547567)) (node (lf 1237139) (lf 8254873627) (lf 123710025195735) (lf 3293509)) (node (lf 10805813403) (lf 1581121) (lf 1908841) (lf 3473789)) (node (lf 8412490009117514285188) (lf 1925325) (lf 140754200363224) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 16644751446) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 999917878962077846) (lf 3293467)) (node (lf 1286277) (lf 68723570860061) (lf 1843297) (lf 3473751)) (node (lf 18143888220177) (lf 1597507) (lf 1941739) (lf 138548129792016)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1711436586065690684) (lf 12886278208))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 12282405043) (lf 8255135771) (lf 3309867)) (node (lf 12282175639) (lf 106115557138605) (lf 9445746397715736690848) (lf 3375461)) (node (lf 15100813465) (lf 15369543813) (lf 1135037413930598604) (lf 16644243480)) (node (lf 1433763) (lf 16040714439) (lf 16846282975) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 117660629778496) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 1728595) (lf 3195139)) (node (lf 1187857) (lf 105015642841255) (lf 15101304989) (lf 3277119)) (node (lf 1269787) (lf 12953575611) (lf 13208364209916567142438) (lf 3506545)) (node (lf 55528894275589) (lf 1477237857751449668) (lf 1007667) (lf 12080021539))) (node (node (node (lf 1155205) (lf 1925187) (lf 1155205) (lf 1155205)) (lf 16040583343) (lf 1540282755446358086) (lf 3293453)) (node (lf 12013756563) (lf 16845873339) (lf 15101321431) (lf 3424585)) (node (lf 8117414157133615939724) (lf 1441187619047702560) (lf 860261) (lf 83572547584016)) (node (lf 56628540137479) (lf 1794243) (lf 140754200363224) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 15033262176) (lf 13355835527) (lf 13355835527)) (lf 106114751766673) (lf 14564384921) (lf 3522845)) (node (lf 1237015) (lf 35738221912093) (lf 1585320401457348640) (lf 3277149)) (node (lf 53328528777233) (lf 811075) (lf 1941613) (lf 11275534360)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 141304224768221) (lf 15033761888))) (node (node (node (lf 9887797121270329483268) (lf 16913358972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388627) (lf 68725987057755) (lf 3326257)) (node (lf 118209782161559) (lf 139101174472861) (lf 106993846205060452603936802) (lf 3506533)) (node (lf 106113677893777) (lf 6912860231) (lf 1957999) (lf 11275567132)) (node (lf 1925307) (lf 8781650092566125265038) (lf 140754267390142) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 12885778496) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 1794259) (lf 3260675)) (node (lf 6493974569610265067656) (lf 104465887019158) (lf 16980353181) (lf 3408193)) (node (lf 12550643867) (lf 12953575599) (lf 131407143526599) (lf 3252619)) (node (lf 95119098552453) (lf 1477237857751433224) (lf 1666398938913718322) (lf 12885426211))) (node (node (node (lf 1105927) (lf 2031811) (lf 1105927) (lf 1105927)) (lf 4362477615) (lf 119311441748167) (lf 3375385)) (node (lf 1286291) (lf 12550824091) (lf 1843423) (lf 3162443)) (node (lf 14966513807) (lf 106115691421857) (lf 136904835899561) (lf 98965710602256)) (node (lf 96218610196615) (lf 6241787981) (lf 2072827) (lf 1335403))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 864788446912544912) (lf 15101272217) (lf 3211559)) (node (lf 47830433718279) (lf 68723570810909) (lf 123710025212121) (lf 3375457)) (node (lf 53330676293657) (lf 1859779) (lf 8389501005) (lf 10201096216)) (node (lf 385059) (lf 6376005711) (lf 1153060609606779068) (lf 1925288))) (node (node (lf 112710479126669) (lf 169328817643570) (lf 53332555702301) (lf 3424565)) (node (lf 12282159239) (lf 7084401006900703232156) (lf 13134568226422340206660) (lf 3457383)) (node (lf 8265006124671490523280) (lf 56630687883271) (lf 16040911055) (lf 10469531676)) (node (lf 4094042157) (lf 6510223439) (lf 17249050849) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 14362001475) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 14564352197) (lf 3350935)) (node (lf 7674638256168252850312) (lf 1531963) (lf 53332690034775) (lf 3522881)) (node (lf 1286173) (lf 12819292335) (lf 1071984270166999206) (lf 3375485)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 1859763) (lf 1335363))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 3288702993) (lf 119311441649815) (lf 3490073)) (node (lf 12147957893) (lf 35738222026805) (lf 14967038159) (lf 3293515)) (node (lf 999903581619568782) (lf 1153027620231151776) (lf 893035) (lf 117657408552976)) (node (lf 127004935774343) (lf 7315628109) (lf 2056379) (lf 16912449571))) (node (node (node (lf 9739988966106397196292) (lf 138553766936676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3557187603) (lf 1794139) (lf 3162411)) (node (lf 10268893331) (lf 106115557187741) (lf 9445746397716005191888) (lf 3490145)) (node (lf 12953329821) (lf 6778560517) (lf 139104127590605) (lf 125354526933016)) (node (lf 1433773) (lf 14966989007) (lf 17249034431) (lf 105565196386356))) (node (node (lf 9731956871) (lf 103366241173668) (lf 12839492372788972978204) (lf 3359031)) (node (lf 7896026202252887867526) (lf 9298023808193998979228) (lf 1062977070778040516) (lf 3244399)) (node (lf 417827) (lf 127008023044231) (lf 7449976881) (lf 125354795368476)) (node (lf 7315234853) (lf 53331750395921) (lf 17248821441) (lf 125356540198966))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 15906250925) (lf 123709085573265) (lf 1157563659344150720)) (node (lf 13892706439) (lf 1396146124410372118) (lf 139103053766813) (lf 3522871)) (node (lf 1261025489527685128) (lf 1432179320012849198) (lf 13208364209916567371846) (lf 3441009)) (node (lf 1859747) (lf 7047012361) (lf 1657384043480219696) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 120960776290500) (lf 3383707)) (node (lf 1269907) (lf 12819341499) (lf 15101321435) (lf 3342661)) (node (lf 10537361549) (lf 35738356260913) (lf 7047274597) (lf 3506557)) (node (lf 8412526040113556504708) (lf 1695939) (lf 17181909224) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 106114751783057) (lf 999917328870719638) (lf 3326235)) (node (lf 1482909) (lf 35738221977645) (lf 53332690051153) (lf 3490135)) (node (lf 35736342732825) (lf 565315) (lf 1958123) (lf 85772107743256)) (node (lf 8486322024707295297670) (lf 14027432077) (lf 1711436586065559612) (lf 1376323))) (node (node (node (lf 92919001325701) (lf 2031723) (lf 92919001325701) (lf 92919001325701)) (lf 12550840499) (lf 14967087323) (lf 3326251)) (node (lf 14429659287) (lf 139101174472885) (lf 9445746396616225063072) (lf 3391845)) (node (lf 12953329809) (lf 1026932878448541828) (lf 1135037413930598572) (lf 138548666662936)) (node (lf 1532079) (lf 13893165199) (lf 16846282943) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 6107619411) (lf 3219847)) (node (lf 44533509398537) (lf 100617327796375) (lf 139103322218653) (lf 3326271)) (node (lf 1270064576834273307) (lf 106115691372719) (lf 131407277777095) (lf 3539313)) (node (lf 10773132750418740527108) (lf 1477224662940811272) (lf 811091) (lf 12080930868))) (node (node (node (lf 1351813) (lf 1597547) (lf 1351813) (lf 1351813)) (lf 16040452239) (lf 1540282755446358038) (lf 3522833)) (node (lf 10537345171) (lf 12819325107) (lf 15101321431) (lf 3457353)) (node (lf 10805764239) (lf 1441187619047604256) (lf 136904835916005) (lf 85771570872336)) (node (lf 10846928735012479320070) (lf 1925339) (lf 2056315) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 15772418144) (lf 11208417415) (lf 11208417415)) (lf 106114751733905) (lf 136904298930391) (lf 3178789)) (node (lf 30238247673875) (lf 68723839311917) (lf 12986944728738600452128) (lf 3211615)) (node (lf 53330676293661) (lf 1614019) (lf 8389501029) (lf 98966247473176)) (node (lf 1044928033423917192) (lf 15906480269) (lf 141304224653533) (lf 15302197348))) (node (node (node (lf 86321394720901) (lf 16913465468) (lf 86321394720901) (lf 86321394720901)) (lf 6863008549520194945170) (lf 53332555816989) (lf 3309875)) (node (lf 12282159251) (lf 139100905971885) (lf 15504023779) (lf 3539301)) (node (lf 123705863938193) (lf 6912925767) (lf 7449927759) (lf 98966515908636)) (node (lf 1053944579064430754) (lf 1712209) (lf 140753462083774) (lf 16644472884)))) (node (node (node (node (lf 1335443) (lf 15772155968) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 1728659) (lf 3293443)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 139103053652125) (lf 3440961)) (node (lf 14698127515) (lf 1581247) (lf 127008828350631) (lf 3449251)) (node (lf 125905692598437) (lf 647245) (lf 2056419) (lf 12886237248))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (lf 3288719377) (lf 119311441748119) (lf 3408153)) (node (lf 1482899) (lf 16845856923) (lf 14967070935) (lf 3195211)) (node (lf 855771900466610318) (lf 141300197728433) (lf 128108541542568) (lf 100065222246416)) (node (lf 127005338443943) (lf 5436448781) (lf 16980599003) (lf 1925283))) (node (node (node (lf 1677795335) (lf 15301697636) (lf 1677795335) (lf 1677795335)) (lf 1466419) (lf 16711884953) (lf 3227943)) (node (lf 47832447000599) (lf 68723570745373) (lf 123710025179345) (lf 3408225)) (node (lf 53330676293649) (lf 1613893) (lf 8389500973) (lf 13087473688)) (node (lf 483363) (lf 6375989319) (lf 1139548160517701820) (lf 2031784))) (node (node (lf 112711552868493) (lf 169328347856932) (lf 68725987057693) (lf 3473717)) (node (lf 14429642887) (lf 9298023808194401697948) (lf 13134568226422340206628) (lf 3506535)) (node (lf 1335331) (lf 127008023109831) (lf 16040911023) (lf 13087506460)) (node (lf 3288702989) (lf 6510223437) (lf 17249050817) (lf 13087719478)))) (node (node (node (node (lf 872488965) (lf 14362894422) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 1777875) (lf 3416479)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 53332690001999) (lf 3547567)) (node (lf 10478020867438799962124) (lf 12819292335) (lf 1044962122311188646) (lf 3391869)) (node (lf 125906229502117) (lf 1695949) (lf 1728691) (lf 1597603))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 4362477585) (lf 999917878962176198) (lf 3522841)) (node (lf 1253509) (lf 35738222026781) (lf 14967038159) (lf 3342667)) (node (lf 999903581619536014) (lf 9445602264933595480224) (lf 909419) (lf 123154966773776)) (node (lf 127005875364007) (lf 7315496973) (lf 2072701) (lf 16912769148))) (node (node (node (lf 84122371432583) (lf 15435915366) (lf 84122371432583) (lf 84122371432583)) (lf 3959873587) (lf 6376104027) (lf 3195179)) (node (lf 100615582834835) (lf 139101174472891) (lf 8302034753247350751392) (lf 3514795)) (node (lf 15100813469) (lf 11953940561512599404548) (lf 139104127590573) (lf 126454038577176)) (node (lf 1417379) (lf 16040730831) (lf 17248936159) (lf 12080144436))) (node (node (lf 113809185431687) (lf 1499191) (lf 15101305051) (lf 3408183)) (node (lf 1253401) (lf 1564735) (lf 1062977070778040484) (lf 3285391)) (node (lf 811043) (lf 963883583311200390) (lf 1657385143260479568) (lf 126454307012636)) (node (lf 7315365933) (lf 794705) (lf 141304224751841) (lf 126456051843126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885450816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 123709085556881) (lf 3162371)) (node (lf 13892968591) (lf 1396149973036613654) (lf 15101305037) (lf 3178813)) (node (lf 153933775577096) (lf 106115691405495) (lf 13208364209916567371814) (lf 3457393)) (node (lf 1351717) (lf 5436383241) (lf 1007715) (lf 1376291))) (node (node (node (lf 1122437) (lf 15435874371) (lf 1122437) (lf 1122437)) (lf 11745419407) (lf 1761367) (lf 3211529)) (node (lf 1728659) (lf 12685107379) (lf 15101321435) (lf 3375433)) (node (lf 12684861595) (lf 35738356162593) (lf 7047274597) (lf 3539325)) (node (lf 1368103) (lf 1794255) (lf 17181909208) (lf 15301640227))) (node (node (node (lf 10134610055) (lf 125359358771296) (lf 10134610055) (lf 10134610055)) (lf 106114751766697) (lf 15101272279) (lf 3391773)) (node (lf 1482885) (lf 35738221977629) (lf 53332690051105) (lf 3539287)) (node (lf 53328528777241) (lf 581699) (lf 1925347) (lf 10200834072)) (node (lf 792726454291169416) (lf 15906480325) (lf 14020088513050138345532) (lf 1597608))) (node (node (node (lf 92919001391241) (lf 2031851) (lf 92919001391241) (lf 92919001391241)) (lf 12148170899) (lf 9224371956933029675162) (lf 3211569)) (node (lf 100615582834823) (lf 106115557073053) (lf 1859683) (lf 3424613)) (node (lf 15100813457) (lf 1630279) (lf 1067481769849749676) (lf 10469269532)) (node (lf 1925295) (lf 16040845519) (lf 140754267521246) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 5839151123) (lf 3227907)) (node (lf 82209907429036952849072136) (lf 105015642742935) (lf 16980353229) (lf 3350935)) (node (lf 1270064576834265106) (lf 12953575607) (lf 131407277777063) (lf 3359091)) (node (lf 10773348923200854310916) (lf 1477237857080344584) (lf 811059) (lf 12214255651))) (node (node (node (lf 1613957) (lf 1925315) (lf 1613957) (lf 1613957)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 3391763)) (node (lf 12147957907) (lf 12819325083) (lf 15101321423) (lf 3490121)) (node (lf 12819112087) (lf 1441187618913386528) (lf 128108608659625) (lf 10939924496)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 8389615707) (lf 876579))) (node (node (node (lf 13355901063) (lf 16644833376) (lf 13355901063) (lf 13355901063)) (lf 864788446912544936) (lf 136903762043033) (lf 3227941)) (node (lf 47830433718291) (lf 68723839311901) (lf 1585320401457250336) (lf 3293535)) (node (lf 35736342700049) (lf 1630403) (lf 7315693645) (lf 100065759117336)) (node (lf 1044931881915957384) (lf 8707854109071898083468) (lf 1153060609606910172) (lf 15436415078))) (node (node (lf 95117487743109) (lf 1482805) (lf 68725718605853) (lf 3375413)) (node (lf 14429642899) (lf 139100905971869) (lf 8634112179769926238370) (lf 3359079)) (node (lf 123708011454621) (lf 5839052807) (lf 7449927727) (lf 100066027552796)) (node (lf 1417261) (lf 6510223439) (lf 137454927200446) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 16644571200) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 14698602707) (lf 3318163)) (node (lf 7674638247921714299016) (lf 104465886920854) (lf 9298167940976811278492) (lf 3473729)) (node (lf 14698111123) (lf 12819325111) (lf 131407143297191) (lf 3187075)) (node (lf 99517145063557) (lf 745549) (lf 2056403) (lf 548899))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 122610110881991) (lf 3424537)) (node (lf 10537345157) (lf 9224227824150620029082) (lf 14967070935) (lf 3244363)) (node (lf 999887088542466190) (lf 869299194305052832) (lf 136355080077480) (lf 105562780467216)) (node (lf 100616656707719) (lf 6241755205) (lf 16980598971) (lf 2031651))) (node (node (node (lf 1677795333) (lf 15772450916) (lf 1677795333) (lf 1677795333)) (lf 3691421747) (lf 136904298930329) (lf 3309863)) (node (lf 47832446984211) (lf 95507501207548606221221916) (lf 141302345441489) (lf 3440993)) (node (lf 10805813401) (lf 6778626117) (lf 68726792429645) (lf 117657945423896)) (node (lf 876603) (lf 7449862223) (lf 1153060608667254972) (lf 16912810108))) (node (node (lf 918828892453707908) (lf 169328817643556) (lf 68725718491165) (lf 3506485)) (node (lf 14429905047) (lf 9298023808194401632412) (lf 128108474425541) (lf 3539303)) (node (lf 303139) (lf 118211393151111) (lf 16040714415) (lf 117658213859356)) (node (lf 7315267629) (lf 663629) (lf 17249018081) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 15033172035) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 1728709) (lf 3449251)) (node (lf 1812127763) (lf 4228341811) (lf 1576312652513886286) (lf 3178821)) (node (lf 10478164998020239958042) (lf 1564855) (lf 1071984270166769830) (lf 3416479)) (node (lf 125906229436549) (lf 1679555) (lf 137454121795762) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 14362173526) (lf 4765048839) (lf 4765048839)) (lf 11215908654132681342992) (lf 999917878962176150) (lf 3162395)) (node (lf 1482905) (lf 68723839311931) (lf 1827031) (lf 3359063)) (node (lf 999903581216882830) (lf 1153027620231053472) (lf 876643) (lf 15771762704)) (node (lf 127005875298439) (lf 14027432133) (lf 68726792364093) (lf 12080971828))) (node (node (node (lf 92918464454791) (lf 15772467302) (lf 92918464454791) (lf 92918464454791)) (lf 3691405331) (lf 6241869907) (lf 3244331)) (node (lf 118207768879251) (lf 139100906021045) (lf 9445746397716005191840) (lf 3539297)) (node (lf 10805780625) (lf 15369609413) (lf 130307497500845) (lf 10201423896)) (node (lf 1532077) (lf 14027448463) (lf 17248936127) (lf 13087703092))) (node (node (lf 11745239183) (lf 34638307581975) (lf 139103322218715) (lf 3424567)) (node (lf 1261025489527685128) (lf 35738356244535) (lf 1044961022799544484) (lf 3342703)) (node (lf 1351843) (lf 1035941177349128326) (lf 1657385143260479536) (lf 10469859356)) (node (lf 7315234829) (lf 6510223377) (lf 141304224751809) (lf 12214689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10aa437c36d0855 0x1a438c371093a 0x1e0a439c0d701b2 0xae416385d50926) (w 0x18dc38a86d690eb 0x21e6131829290ef 0xc2e185831303d9 0x1c0c43dc71f0dc9)) (q (w 0x189435f843090fb 0x2206082887f8c66 0x1afa441c4bb0879 0x221e35388858e52) (w 0x18cc444c7290cf5 0x95c08082831117 0x223e38f871c911b 0x224e2e088918daa))) (q (q (w 0x146a44ac22d0111 0x35408048978b36 0x226e2cb85e69133 0x10b444ec8850c65) (w 0x22862c8842c913f 0x109401780b30031 0x22962d985ce9147 0x1c0a453c0e5087d)) (q (w 0x22a62be85c1111e 0x22ae2c882c704e5 0x422456c5f11149 0x13a428248af82c2) (w 0x191e38f86469163 0x17d42e948b38daa 0x5a440b48b58b66 0x1c3c2c948b7909e)))) (q (q (q (w 0x1c7c349470f8c4a 0x17e42f888189173 0x22f638c86b49177 0x22d245fc5b30ba5) (w 0x1ca436948c185ca 0x12cc2fd84de9187 0x17c42d148c582d2 0x232638a8672918f)) (q (w 0x133a465c6d3099d 0x233634c86210db6 0x22ec43685f5102d 0x1bcc38486c2919f) (w 0x234e444866e91a3 0xa4a46ac31f052d 0x230c35f48d7863e 0x1b6a46dc42b11b3))) (q (q (w 0x237e34c88dd8dba 0x1332470c8b90ce1 0xa8c08744cd91ba 0x235c3a742a388c6) (w 0x238e256843e88c7 0x1742472c71f0da9 0x98c46b48e78b66 0x23ae466832e91d3)) (q (w 0x6440cc885703d9 0x17cc45f48ed82fe 0x23c6394871a91df 0x1db2479c8890d21) (w 0x91c0f648f5817e 0x23e60ab813691ef 0x1c0247dc0bf0f7d 0x1fb247ec6ef0e52))))) (q (q (q (q (w 0x188432448ff817e 0x240e43e85849203 0xe6c33186d10d75 0x6dc14a490583b2) (w 0x242605a8018920f 0x242e0b08315067d 0x19960ec861b0cc9 0x4f2486c1b7052d)) (q (w 0x12fc453490f862a 0x23d605c88f4914f 0x24462418491075d 0x19c2489c20103d9) (w 0x20cc00c49158e3e 0x1b7433b48338f72 0x24660d88296922f 0x169218bc31703d9))) (q (q (w 0xc3c149491b8be2 0x5fc0c081cc923b 0x248639486ee923f 0x167414a49238dc6) (w 0x249e2da8466924b 0x185c331c66303b1 0x1224477461783de 0x58c25984e29253)) (q (w 0x24b60dd81ce9257 0x243e0b484b3121d 0x1e42497c4750241 0x24c60c08183052a) (w 0xa12479c8f30655 0x1c82499c6250cf6 0x171413988c99192 0x228a49ac47505a6)))) (q (q (q (w 0x1c5439048a39222 0x24de46485c49223 0x31c484493984ee 0x24ee47082729213) (w 0x50431286910655 0x24fe4798280927b 0x15a245cc8b90e39 0x24ec1974941878e)) (q (w 0xdf420888a29287 0x25160288181069e 0x1aaa4a3c5110b51 0x252e36b89498e2a) (w 0x253e267894d8722 0x19fa4a8c5b30bcd 0x1c4c307467f8e2a 0x2556003865f12a7))) (q (q (w 0x13ec27f82090ad1 0xb7c17681ec92af 0x254e4a986b685bf 0x11c4449c8930991) (w 0x17ba4acc5890aa6 0x118c18f895b8b32 0x1d4c3a388730e9e 0x176c14944638196)) (q (w 0x257e135859f12bb 0x258630e871d0b89 0x1d1436a8475059e 0x4fc0a08111099e) (w 0x24fa4b1c589027a 0x1d3409b82c90282 0x176c2cf82670156 0x257c3a7896305fa)))))) (q (q (q (q (q (w 0x183c231801b0032 0x25641cd86b70c22 0x1d4c3af80cb0852 0x24fe20685910816) (w 0x4dc33d82c91279 0x99c05582890e9a 0x69c2f7859f05fa 0x1712133c74f0ea2)) (q (w 0x2566268893d9122 0x4443a28475059e 0x162409e813f0282 0x230e461867a92c7) (w 0x257c13385db12c5 0x99e2c8840b0ea2 0x4f409f81230231 0x9b22edc5bb0bb6))) (q (q (w 0x167c14582ad1212 0x60413385db0bde 0x28c07d42678816 0xd8c4ab428b84fa) (w 0x176e0dc874a855b 0x24fc133828b0e9e 0x1440d38181069e 0x1d943ab85150a2e)) (q (w 0x9c2133c3fd0ea2 0x108c4ab428b84ae 0x24fe3b085150a22 0xe6a4afc7130d6d) (w 0x10bc24d846312a6 0x118e3a9875f0856 0x21cc0ec82ff050d 0x1be4306860b0cba)))) (q (q (q (w 0x15f411c82330ae2 0x188438086830b0a 0x118c35f86c50c4a 0x1d7c3a3835706b6) (w 0x118e29583fd0ea6 0x163c2e183250501 0x1c1427985850b0e 0x187c33d86e50e3a)) (q (w 0x1aa435586250c3a 0xff4231838b0d4e 0x13d2231c52b0a9a 0x118c3a7460d8b0e) (w 0x24fc3ad85db034e 0x17e43b2875104ce 0xf941f085a50be2 0xdf41ce83a707a2))) (q (q (w 0xd3c4a384490eae 0x1444028850306ce 0x121423342678a2e 0x156c27e4463822a) (w 0x1b9612b82808bb7 0xb8617082f103d9 0x250230cc61b0c31 0x13f40e884ff040a)) (q (w 0x9a42cf461b8332 0x21ce36a84ca8df3 0x1b1249fc8850e35 0x250634186c58dba) (w 0x16924a3c26903d9 0x239433849538a22 0x258e13984d111cb 0x133a4b2c18704e9))))) (q (q (q (q (w 0x2244268496787fa 0x237e46f832a92d3 0x236c265496b8996 0x25b61a7837c91b7) (w 0x1fea472c8e504e5 0x2384195496f8a9a 0xff4268497184e6 0x168a4bac15312e7)) (q (w 0x16ec0f649778892 0x25ee45c85c292f3 0xa124bec2c9065e 0x95c21889419282) (w 0x8c4197497f81aa 0x1abe36e86ae9303 0x18f22bdc57b0b85 0xb9c185463d8c46))) (q (q (w 0x260e0ad8341067e 0xcea4c2c403099d 0x183c003498782b6 0x87c19c49898c22) (w 0x544268498b844a 0x263e0898138931b 0xa4a4c8c3b90b81 0x264e0c081bd128e)) (q (w 0x1a124cac26304f5 0x6d40f646858c46 0x26662a687cc932f 0x19e24cdc1130255) (w 0x25540ec46798c46 0x26760ce899492ab 0xe2a4c6c3fd1319 0x197c0ec499f87fa)))) (q (q (q (w 0x26862c384f28cbf 0x7b24d1c6b70735 0x22e42e449a585b2 0x269e36a89729173) (w 0x1c2438349a98c3a 0x16144d5c6d90e0f 0x12642f749ad89a2 0x252c1c549af85fa)) (q (w 0x12e408a84669363 0x14c08349b38b72 0x19c438f8634936b 0x26e643d86a8936f) (w 0x1a6c2c286230e19 0x1ab638486ac8c47 0x2ac13649bb8c72 0x26f602c87308157))) (q (q (w 0x1dc24dfc55d09f9 0x1a4e0c153028e 0x4e2303c6090c0e 0x51c26546098222) (w 0x27164a0842e9387 0x1c724e3c0d504ae 0x15244bc49a99352 0x187424c887292f3)) (q (w 0x272638a863690e7 0x273608089cb8d2a 0x17a24e7c0cb0201 0x15c08349d18b66) (w 0x27562f8895293a7 0x133a4d8c9b1099d 0x95c0a983fd11ca 0x14448448e5858e))))))) (q (q (q (q (q (q (w 0xa12484c34f0302 0x13fa4ebc42f0b22 0x164421749d986c6 0x19ec35f89d693b7) (w 0xcbc4e581048cf7 0x188436d897293af 0x277e2d6895893bb 0x278630e871d0b81)) (q (w 0x1b924f1c31f0bdd 0x228c3b849e591e6 0x11242d448a3902a 0x25b24f4c51113cf) (w 0x56439a49eb80a2 0xcbc17e823d027a 0x32c31086990656 0x27b626784310db6))) (q (q (w 0xab411e896f12f9 0x4440ac80190e6a 0x17bc09f813d0b5a 0x1a4b7c801100a) (w 0x1adc308860f13a6 0x1b6c26884710736 0x1a6430f86210c6e 0x25bc17e832b0d2a)) (q (w 0x1fcc06580cf01a6 0xb240a987ff0f1e 0x272307c3fd100a 0x1cd40ac80710492) (w 0x18dc082805300b2 0xcac0f686950c3e 0x184640082fd0632 0x1cd402c823d13ad)))) (q (q (q (w 0x3ec054813b02b2 0x126c307861112de 0x54c1b3834f13da 0xff43fb88050592) (w 0x56403880988c1f 0x8f42f7873512f2 0xcac19782fd0462 0x183c35f86250d22)) (q (w 0x183e40282c902a6 0x1846139858b0b89 0x18de30e86710e3a 0x25be26886b78daa) (w 0x6d4307876f08ea 0xdd41f083fd0f82 0xe741e883e507b2 0x145c28880510302))) (q (q (w 0x1fc416481530a2a 0x1a4c195460f900a 0x19c42f7861d05fa 0x54c49a82730b5a) (w 0x25c39a49d78592 0x23411883ed00d2 0xcbc268892f00a6 0x1a4c36a8649020e)) (q (w 0x1c9430e86210c6a 0x27b623a81530e3a 0x9cc4eb88730ce1 0x21ce23a82c902a6) (w 0x43c31487170c7d 0x8e41fc846100d6 0x9dc497811f003e 0x41c19784d10996))))) (q (q (q (q (w 0x1b5433986490116 0x89c04486350d26 0x27b430e861f0c42 0x171438e87210e4a) (w 0x21cc2c5825b04b2 0x226164815308ea 0x22e4f584491289 0x1fc430780890ede)) (q (w 0x14440288010bf2 0x2264ea82670a2e 0xdf61a789e706f9 0x2792230c51100a2) (w 0x26a42e2460f8592 0x74427e89988c3f 0x14c0c382310a96 0x414138832f0b86))) (q (q (w 0x18cc33786910e36 0x95c06a867b0c4a 0x25e2310c2c902a6 0xe6c0da86bb0c2e) (w 0x206c3cf883f0f92 0x187c238846b0c42 0xc0417f85ef0b5a 0x6041b3860f05fa)) (q (w 0x145428b8511034e 0xf44164826702a6 0x22423083e106ea 0x18ec48b827288c3) (w 0x32c30bc1010c1f 0xb1c4728499087e 0x1124208808b0f0a 0x99c0a9825706ea)))) (q (q (q (w 0x40230fc9d510d6 0x19ec31286218c66 0x118430f884501aa 0x99c0d3836702a6) (w 0x13f2230c08913aa 0x152c2a6880f12ca 0x1c6c08084c70b82 0x19ec31286330cde)) (q (w 0x271c4bf80d50b12 0x145428881a706ce 0x275440c825704ce 0x11d416989628c3f) (w 0x22c45183fd1382 0x202c1ba84490822 0x118440c88150c3e 0x99c0288181069e))) (q (q (w 0x17e4044825713aa 0x10c446c84ce8113 0x11864dd81048117 0x1f0a30fc4750ed5) (w 0x18a604481b90bf2 0x2240dc89d50fad 0x19262cc895c8c7f 0x9cc2c8842f0f91)) (q (w 0x189430e86bf0ce2 0x32c08086330c6a 0xb240a983670c92 0x6e4314863f13d2) (w 0x25ca30ec2670112 0x9ac2cf462588d2 0x18744f14415882a 0x1efc1f085170112)))))) (q (q (q (q (q (w 0xc642f7461d9212 0x1c44bc81ed0c53 0x11d43b68159012a 0x16439983fd09a2) (w 0x1f6c0a9810500a6 0x1ca431986d30bf2 0x1fbc3ec80d50cf6 0x6e40da80890fc2)) (q (w 0xd9c0c081a70c3a 0x24244ea82670a2e 0xf941ec83e10752 0xdf428885a506ea) (w 0x1842044c0510a22 0x16a2133c7250cee 0xff4045437d88aa 0x187622785a88c23))) (q (q (w 0x26c04983c50811 0x19262a685c08c7f 0x167a339c411087d 0x170a15ac2b50566) (w 0x132235fc55505a2 0x22f4366471d91b2 0x18a2392c4a10736 0x1a6419746298b76)) (q (w 0x1b6e26886db0dba 0x2692399c2d30ee1 0x14441be42e385c6 0xbea044c08910e7) (w 0x211a17ac2f503be 0x170c2a5854d09fa 0xb2433d87290e36 0x20e43f1880d01aa)))) (q (q (q (w 0x9ca17dc7590ff2 0x12cc2f348a391a6 0x234e1e384fc917b 0x273419748d989fe) (w 0xb3c0a2832e91cb 0x16240c382fa922f 0xb2412b89c704e2 0x1ca4337880d0fc6)) (q (w 0x20e43ac80d50cf6 0x69c43989090ff2 0x17e428a851106ce 0x1f2c0dc85f110a2) (w 0xbee04489530bee 0x32c28ac4bf087d 0x10443bc81450202 0x20344268449128a))) (q (q (w 0x1c7c31a85f70bf2 0xb2412b82730ce2 0x17c442889090fc6 0x6e43fc85f9101a) (w 0x17dc17d83750f96 0x1d62338c08912a6 0x144417d86710c3a 0xbee4a985f70112)) (q (w 0x1412288c58f09e9 0x19c6217861d8b1a 0xcfc19d824505c5 0x1ca622885a68cf7) (w 0xcec1a0824b0615 0x2426200839090e7 0x1ca24a2c07f0135 0x13b428e49538c06))))) (q (q (q (q (w 0x15d40f6495d8a5a 0x88c101825092c7 0x1b9a4b2c33f0676 0x12a421e49119222) (w 0x25fe01689948953 0x266616d82e703d9 0x1bba4d2c4b30bd5 0x153428385c311e2)) (q (w 0x234421746ef89d2 0x11841c848f18a16 0x27562c6850888c3 0x1c124ebc4ed0a35) (w 0x248c27a49e58e2a 0xd0418689989247 0x1c5437349e9867e 0x1bce38486f28dcf))) (q (q (w 0x170a38ac4ad09c5 0x143c14849eb8a9a 0x1ba24f6c3110bd2 0x14b42d446e98e12) (w 0x1aae4f286aa8e13 0xd024f2c21f067d 0xc4c18582e30496 0xd9c28e49ef8cf6)) (q (w 0x6f414849f1834e 0x27d64ea842e93e7 0xa424fbc30703d9 0x111c33949f98622) (w 0x244e11089128ce7 0x9ea4fdc0450a39 0xf3403b49fd8b36 0x186630c800680ef)))) (q (q (q (w 0x279618689e50521 0x4f2285c36d0a15 0xc7418b49ff80fe 0x28060f282f6862f) (w 0xa42501c56b0bd1 0xc742f48a058452 0x89414a4a078b66 0x1a6a112c26310f2)) (q (w 0x89c09e469b8d3a 0x1612504c31b052e 0x13a42844a0b8802 0x8041274a0d86da) (w 0x93e18888788403 0x281e1318a0705bd 0x12602180490125 0xcfa053c0a70b3d))) (q (q (w 0xa42507c1690616 0x10043954a11809a 0x285611189789427 0x285e17482dd03d9) (w 0x28660ed81e505f1 0x286e50b822313a1 0xa5a50ec5990bd1 0x81427e4a1f861e)) (q (w 0xa0c17e85ea9443 0x1a82511c58b0b5a 0x235a4afc39b12be 0x289e1318a2581c6) (w 0x17aa514c5950a01 0x28ae4bc81ed0632 0x9b244ac3e91129 0x15142bc426d8306)))))))) (q (q (q (q (q (q (q (w 0xdfe1a7837e8af3 0xd92277c35309dd 0x6040e04365869a 0x7160c081c48383) (w 0xe020e1c1810385 0x150c2b14381869e 0x159e2a185668ac7 0x15922b4c5430ad1)) (q (w 0x5fc0d145658a86 0x6860bf81a08347 0x2aa0d2c17f0349 0x5fc48940ab8566) (w 0x6b60bc81ac8567 0x9820d7c179035d 0xd141ae426182f6 0x6360bb818c86bb))) (q (q (w 0x13aa2b8c53d0ae1 0x5dc0c744eb8a7e 0x244e2938a0c831f 0x21ca506c5fd0e51) (w 0xcd450d487382ca 0x1bbe29286ee866b 0x1a30ac615000d 0x184c003460b8c16)) (q (w 0x184e31780a0800f 0x762050c6310141 0x19740ec462f8cb6 0x76633081d88c63) (w 0xe6a130c66d04c1 0x1ad41cd465b8d66 0x198635c839a8cbb 0xe6a336c6bb0735)))) (q (q (q (w 0x1b84275439b8d7a 0x164e388859289d7 0x164a309c71f0c25 0x1b7431d45938e3e) (w 0x28636e80a08c77 0x18b2325c69d0c95 0x1c5c317462d8d3a 0x196e38b865a8c5f)) (q (w 0x18c2305c7190c15 0x1c6432e46318e32 0x193e389864e8cbb 0x1a8232ac7130ca9) (w 0x1c4c275469d8e26 0x1e37e800689d7 0x19820ecc6fd03b1 0x1b4431546618dfa))) (q (q (w 0x190e36886428c57 0x1b3a350c6d10d45 0x1b4430a46a38da2 0x19b6368866c8c2b) (w 0x1942346c68f0d19 0x1a3c32246518d1e 0x196634786588c8b 0x62335c68f0cd5)) (q (w 0xe9400c468f905e 0xd461a88018874b 0x621a6c34d0031 0x20b400c46b38f32) (w 0xd0e1a180188d6b 0x621a7c34f0031 0xe7c00c435386a6 0xeae1d58018873f))))) (q (q (q (q (w 0x6235cc7c70031 0x202400c46bb904a 0x1b3e41b80188d7b 0x62368c81d0031) (w 0x20a400c46dd8fea 0x1bf63aa80188dc3 0x62388c8210031 0x1ce400c47138fbe)) (q (w 0x663ba80188e2f 0xeba00bc017075d 0x341d747198f3a 0x4e00983ae801b) (w 0x1a3a1d7c7b50e31 0x614277468f8f6a 0x2ae0c180aa89df 0x1ad2359c1750d65))) (q (q (w 0x1e6c1a146b58f66 0xd4e0c283528687 0x1ae2275c17d09d5 0x1ea435d46b98f12) (w 0x1af63ca86bc8d77 0x1b42367c7bd0d9d 0x1e4436e46d18f42 0x1b863d686e08dbb)) (q (w 0x1c4237ec7490df9 0x1e3438947118f4a 0x1c5e39787168e27 0xa5a00cc7690031) (w 0xcc419a47199326 0xcd6299861a8663 0x186e12d825912a9 0x3400980171065)))) (q (q (q (w 0x3741a6471f90ce 0x6e428e472f81ce 0x1d5610585d28e73 0xc5c14947758ace) (w 0x2c405e86b88f33 0x8f42a68a0a8f3b 0x1f7e1b687e68f8f 0x10c4207836f1311)) (q (w 0x6dc1a847f5885a 0x1dd42e74809924a 0x207621283c70eeb 0x208624488a50b66) (w 0x17b4412c2031429 0xcc4189833e9053 0x152c43a4331942e 0x91412589f6905b))) (q (q (w 0xcea417c3410676 0x161c2e043318662 0x20de43d888f09ea 0x159a492c3fd0725) (w 0x11242d349558412 0x27de2d985ea9327 0x282e125824503d9 0xe6a50ac0cd1311)) (q (w 0x15f250dc3f307f2 0x12642f34a2d8a9e 0x105c2314a2f8ad6 0xa0a231c5b5096e) (w 0xf2c2b34a3184be 0x28d625a871e9467 0x27da51bc5b70ba5 0x28e62fa84bf062a)))))) (q (q (q (q (q (w 0x28ee39b81590ee1 0x174a51ec4bf0879 0x120438f4a3f8796 0x16cc47385d30796) (w 0x28d625e8a349483 0x3400980170d79 0x29162fa89f69487 0x5dc0be84f50f4d)) (q (w 0x28560688a14948f 0x208c41a854d09e5 0xb5a524c3450696 0x76434542d78d0e) (w 0x170214ec29d0606 0x16c42e246878a82 0x20ca161c2c31497 0x239a526c0ef01ea))) (q (q (w 0xc7c4fb4a4f8bea 0x151411482de94a3 0x84c1434a538302 0x14ec3434a55842a) (w 0x295e0f985c88d0f 0x170252cc2bf1495 0xf42844a5b9342 0x12fc2f5403b8076)) (q (w 0xcaa01ec5b3063e 0x170a52ec2fd0572 0x170a52fc55903e6 0xfbc1c849a19342) (w 0x15643068a5e94c3 0x5c00986ba8ab3 0x7dc52b4a5f801a 0x298e31d810094af)))) (q (q (q (w 0x290a532c0c70d9d 0x16b42f74a43902a 0x3400986d094cf 0xe4a534c841002e) (w 0xc124a5c4cf1296 0x1044222468b8d16 0x25364a684d094d7 0x29b636f863d020d)) (q (w 0x1a541954a6f899e 0x272c0834a719392 0x29ce2db85d49397 0x29d631c86ad0725) (w 0x7cc27a85870b8d 0x223c43d81f703e2 0x244648884f28b8f 0x68e4ca897f0345))) (q (q (w 0x29de0c382b91329 0x1bda53cc00d06c9 0x25ec1954a7b8d0a 0x128622e84a092f7) (w 0x161253ec5f111cd 0xf642044a7f8a9a 0x27be0b289ee9503 0x132a1fdc3fb09a1)) (q (w 0x5fc13d4a8388ea 0x31c00c4a858306 0x22241414a87818a 0x16bc2e04a898d22) (w 0x155445c832e9517 0x2d454348b9859a 0x146411481c0950f 0x151c27741c18a3a))))) (q (q (q (q (w 0x2a36115857889df 0xd42547ca3f14f9 0x281c0d14a918832 0x2a4e03d80928347) (w 0x68c2e882091329 0x68e2f885b3140e 0x155e1ab855709e5 0x2a561a383450715)) (q (w 0x2a5e18081a90501 0x285454cc1ab0509 0x2a6e331865f0c2a 0x146a54ec1b10521) (w 0x2a7e28c82fb85f6 0xdfa550c2c90b85 0x2a962868aa387c6 0x11f4051800d069d))) (q (q (w 0x2a9e0278425090e 0x2612554c3fd0991 0x15e42f4498582a2 0x2ab644789ea9557) (w 0x1722557c5f70b4d 0xc441984ab18e4e 0x2ace2a689a08663 0x2aba4fdc04313f5)) (q (w 0x17e42d34ab588ae 0x1b4c442842c956f 0x2aca55dc4c91573 0x16242164ab38592) (w 0x153448885c8957b 0x2ae426549118592 0xcc62fa83309573 0xdfa55fc5f513a1)))) (q (q (q (w 0x2b06220843f07c2 0x1740af80e10211 0x15b41b585049587 0x160c4d584d0958b) (w 0x21bc5178504958f 0x25a42e44ac986da 0x2b2e2ae85d492d3 0x146a4eac9d510dd)) (q (w 0x13ea566c5190112 0x2812567c52d09da 0x10442204a058456 0x31c05a86b895a3) (w 0x98c508887895a7 0x2b561b684309423 0x6f42ba8a1d13f1 0x70e02681c2943b))) (q (q (w 0x2b5e16d8a0b1305 0x2b6617584931169 0xa44051804d0d71 0x13b45664adb8526) (w 0x14b42d24add8a5a 0x33c069861895bf 0x2b864d1839b0fea 0x2b8e21888d10a09)) (q (w 0x21ca572c8d10a11 0x88c4cc4ad795ae 0x56c18a833b0bda 0x17e42f54ae79306) (w 0x2214490867095d3 0x13a429284f48ce3 0x2ae62068ab895d7 0x1722576c46b0936))))))) (q (q (q (q (q (q (w 0x11c42a989731122 0x295e52b832e9123 0x5ec1404aef859a 0x354217428182f2) (w 0x2bce276859e95e3 0x109257ac25704e5 0x51c268402f805e 0x2be618a8ae895ef)) (q (w 0x20d257dc1530201 0xd1c5784afd8be2 0x8b409e4aff8692 0x112c4534b018bda) (w 0x12bc2f648a78822 0x2c0e2b98520895f 0x1742582c4b30bd9 0x2c1e2ae85b305d2))) (q (q (w 0x1bb2584c67904e5 0x22740804b0b8cf2 0x10fc1f08440913b 0x2c36224843e87c3) (w 0x9ca44ec89d085d 0x27da587c70f0cde 0x115455b4b118be2 0x61c11881ca9627)) (q (w 0x271c138832f034e 0x16924e3c2570592 0x1a6c4e34b158bf2 0x18f408280530cf2) (w 0xd1c1a48af10d8e 0x12ec58649c781aa 0x2a26544832a962f 0x2a5258cc56b0a09)))) (q (q (q (w 0x17dc2d54b1b87fa 0x2c7629887c48b57 0x292258fc52d0b45 0x1f12590c6c110f6) (w 0x2c965248b238a66 0x10fa593c5f70b49 0x110a594c43d009e 0x169a595c0f506ee)) (q (w 0x2c6c40f4b2d8be2 0x10442248b28965f 0x2cce07a84449663 0x68243ec87d0af9) (w 0x57426f4b358abe 0x2ce62ca8a9e966f 0x14ac1c589b91491 0x2cee1a283471046))) (q (q (w 0x17aa59ec0590209 0x271a2f3c5e7151a 0x271e3ee875302a6 0x1e617e80790279) (w 0x2ca21bbc3770889 0x5141954a8d8b2e 0x2d0625984e0967f 0x13fa5a1c20d0ad1)) (q (w 0xf742f64b4589da 0x165c2e74b4787b6 0x2d261df83c3084a 0x20c25a5c4b309b5) (w 0x82c2b44b4d955e 0x2d460588342969f 0x1a525a9c5310b51 0x11445a64b559292))))) (q (q (q (q (w 0x148c5978b4d9062 0x12fc4a84b2f8d5a 0x248452485050ad6 0x2a5435486a710f6) (w 0xff4291834b068e 0x209c2998b4d103e 0x2b225abc7c50a62 0x21ec4908a490b66)) (q (w 0x206c54a86a90d4e 0x14c4299882716ae 0x2cbc36183fd0f8a 0x207c1a583490a46) (w 0x17e4597c5a5169a 0x2d66383858096af 0x2a525adc2c904e1 0xff44378529110e))) (q (q (w 0x21ec59248878692 0x2a562918a950d52 0x2a5457f837d0ea5 0x17c45a6881f07fa) (w 0x271a57fc7f3165e 0x16a42768455066a 0x14c41387c51046 0xe2c1c685290a56)) (q (w 0x2a5457f86c30d5a 0x201c2f8883507fa 0xd14415834716ae 0x2cbc5a6881f0fe6) (w 0x206c54a89e68fe7 0x207c1fe85bd0fe6 0x1fce5978afd169a 0x133a4e3c0bd16a1)))) (q (q (q (w 0x5341954a958932 0x2bfe1bf843c95fb 0x10fa3f9c7f31061 0x10fa592c417096e) (w 0x16a44184417882e 0x14bc3e24b2f9646 0x2cbe5978830969b 0x1c625a8c0e30fe5)) (q (w 0x1fcc415879b062e 0x2d5c0ca84fe96af 0x2d343e284ed16a2 0x23540d38508969b) (w 0x14a458d86a71242 0x209c4188457103e 0xd1c5978b51169a 0xa4222bc7f30696))) (q (q (w 0x2cbe3f98b1b863e 0x10943ee84691221 0x69c597859d04c6 0x1b8c41389210a12) (w 0x20d45248807163a 0xd141a38b2d0bf2 0x169c29188230696 0x115c22a837d0fe6)) (q (w 0x11542d343459062 0x208e244842488af 0x1224488c5f31149 0x2cbe0dc8294963b) (w 0x2c8e4188b2306f9 0x142441381bf138d 0x1fcc1a58347034e 0x1b8c49088d50a46)))))) (q (q (q (q (q (w 0x20c41be85231492 0x209e59185bd0fe6 0x20d44e3c4551659 0x10ba413c831104e) (w 0xd241a385f11642 0xd8c075881b0196 0xd143cd88270e5e 0x1fcc1be852308ae)) (q (w 0x15ac4e843459062 0x209e21184fe8e5f 0xa12524c2c90655 0xdec5484b219142) (w 0x23da221c443087e 0x11442d148f78482 0xc601881a09523 0x1414284821b0359))) (q (q (w 0x2d3627687389647 0x29ca562c5291589 0x1bf2539c1ed05c2 0x1d840068013002e) (w 0xabe157811896a3 0x2d5e2cb85f31349 0x222406a88a10505 0xa940f64b5d910a)) (q (w 0x2d7e2e985cf0416 0x9e0168027038d 0x4da30dc61b04e5 0x14bc5a64137855e) (w 0x7ee0fd85c8855f 0x2d3611683e90af1 0x245416881fb04e1 0x16644f241fb911e)))) (q (q (q (w 0x5dc0bd8b5a93cb 0x244c468843096b7 0xd9c2184b6186da 0x25fc05186b296c7) (w 0x284414881b105be 0x98c3d8817510f2 0x14c45b087aa96cb 0x3cc3594b6782f2)) (q (w 0xb7c5b4c97f0146 0x2dae0ba87b10636 0x1acc27782b1014d 0x6440db81b903da) (w 0x1e1c13187b102ea 0x9ec4bf8b6b052a 0x5d43d8831b05be 0x6643c340a784c6))) (q (q (w 0xc6c16f827b014e 0x29e13187b102ea 0x29e0538b650f0d 0x30607980c10d65) (w 0xac605181450ece 0x402060c0a30181 0xac40658a7194e2 0x1eec0608767059e)) (q (w 0x29e50882fd014e 0x28c05380c70d65 0x3062988786814f 0x2532158c5f70e51) (w 0xc3454e46b387fa 0x1e4c3c38b6905c6 0x98c3d88175014e 0xdb428440a791d2))))) (q (q (q (q (w 0x1d1a0bac17d02f2 0x1102053c0a7144e 0x3e4483476781d6 0x6c418d82968f63) (w 0x275e0de89d68637 0xa22513c0d50509 0x1bdc588868505fa 0x2d9c3d584991226)) (q (w 0x5ec0bc85a50a62 0x2d9629985a4953b 0x1e3c06a8a9d0f4e 0x264c3cf4a9d814e) (w 0x25042164a9d953a 0x2a7405f87469283 0x2d9e0ba87aa953b 0x2a763db8a9d0f0d))) (q (q (w 0x2a7654e85f10f6d 0x2da62b584990bd9 0x153427a83fd10f9 0x1eec0be81770f4e) (w 0x14cc4f3487d953a 0x279a43ec78710fa 0x21f643e8b6b8a46 0xc942e184bf14cd)) (q (w 0x1c8c140858505fa 0x21ec37486850e06 0xff42a684f50dda 0x5f40bb85330f4e) (w 0x2a743dd80a70f1e 0x279c43e856b16d6 0x113455742818f0e 0x21f414087a290fb)))) (q (q (q (w 0x299e2fc89928503 0x1d1a140c2810f26 0x5ec0bc8ab5144e 0xa043cf80a70f1e) (w 0x3060608b6696d7 0x1a043798b270a46 0x2d9e140879f16d6 0x1eac2a6892302e9)) (q (w 0x1e1c29985310f4e 0x1eec0be81770a46 0x5d6140879f153a 0x5f60bd8179144d) (w 0x5f4341863b15f5 0x1e7c06a8b670f46 0x29e053878f0502 0x1d1c0538b150f25))) (q (q (w 0x1342053c17506fa 0x1534523417588ea 0x50c08342818f4e 0x29e05387b68f1f) (w 0x146c491c3e312d9 0x291e2b5857c944f 0xa0629185330501 0x2a760538b5b0f15)) (q (w 0x1edc3c382811629 0x2d9e2918b1496b7 0x245454e8b5b0f25 0x3041be4b5b90f6) (w 0x2dae3db8b5b0de2 0xc1424e868d0735 0xcac267889108d6 0xb240be815312ea))))))))) (q (q (q (q (q (q (q (q (w 0xff42fc817d8f26 0x16a42d284510f46 0x1ebc3cb81d503a6 0x19f434980a70f16) (w 0x1edc5b587470daa 0x2d6c37880c116b6 0x2d9c0be40c18f6e 0x16a422887a307fa)) (q (w 0x1ebc3cb81d503a6 0x19f434980a70f16 0x148c3db8b5b0daa 0xdf43a3417d8182) (w 0x1edc060852302fa 0x5f633c82708183 0x306060891b0f75 0x244c37b867904e9))) (q (q (w 0x14cc29887a70f56 0x1e2c0bb817b02f2 0x29e3c380c1014e 0x2512060c4930ba5) (w 0xf6c27241778486 0x29e05387b682f3 0x1e7a0bdc311157d 0xa020e9c0a713ce)) (q (w 0x1eec3c98a9d1616 0x1e7c4c985f10bf2 0x1edc3c381d3014e 0x74e2cc8292814f) (w 0x1d4a0eac2b90675 0xd2c2754281868a 0xd2e1e68b42868b 0x2c1a275c4111619)))) (q (q (q (w 0x104458b47478bea 0x1e1e1e08b488ea7 0x2a3a3c5c52b0f8d 0x17cc41047938b66) (w 0x15660f885588f2f 0x1e4a3cfc2391171 0xc7450e47938be2 0x1e9e0c582748f47)) (q (w 0x2c823d5c5f312a1 0x10ba3d7c889110a 0x1ede1b6840f019e 0x25a23ddc5330391) (w 0x14123e3c3fd0a9a 0x22e6274882186da 0x167a4a2c85714bd 0xdc0d64a1d8b66))) (q (q (w 0x297e067842c835b 0x15344b988370da9 0x1974366849e951f 0x2a761b6842e8cbb) (w 0x16341ab854f09e5 0x4fc0ab8118960f 0x97c1424b0b827a 0x32c5b04b0d81ae)) (q (w 0x130425c871e962f 0x2d0e2ec859e9643 0x27aa5a4c5750bdd 0x15144b14b5b8c1a) (w 0x137a5b0c52112c7 0x17c44a8417982f2 0x84c10d858296cf 0x86e22388228427))))) (q (q (q (q (w 0x29425b5c3151349 0x29c3034b6d8be6 0x1e05380068c0f 0x1862305c0a70c15) (w 0x29c4c44619814e 0x185605386149313 0x1992331c0a70cc5 0x29c32f4665814e)) (q (w 0x18be053862e8cbf 0x762318c0a70c61 0x29c3fa41d9814e 0x241605389048feb) (w 0x285214ec0a70539 0x29c54d4a15814e 0x2b860538ae09537 0x16a2053c0a70c35))) (q (q (w 0x112c421461b8a66 0x11543ab4b6f8ec6 0x6ba5b7cb6f0892 0x1b2a5b8c6150cae) (w 0x238413846618cc2 0x238603381c68d97 0x1c425b9c3fd0b05 0x213400b800d0026)) (q (w 0x2dde30c839a96eb 0x2d42541c14d1505 0x2afc4fb846507ce 0x293c46083cb0bea) (w 0x722527c31505ca 0x173a0e7c1cf0052 0x6044cb4b798b32 0x196c3648478932f)))) (q (q (q (w 0x1b261b4842a88f3 0x2dee0ed81e505e5 0x2df624e849b1345 0xa5c14981b1128d) (w 0x2dfe18b85ee928f 0x95c5c0c0d50505 0x2e1616089049707 0x265412a8b811001)) (q (w 0x14428c4b8184f6 0xdec5994b878a36 0x2e264b685209667 0x2e2e2a185490ba1) (w 0x2bfa5c6c0a30211 0x24125c7cb310822 0x163c4104b918aaa 0x2e562fc85e89727))) (q (q (w 0x70e14881c30525 0x21045cbc36d0715 0x14cc27d89e706aa 0x1eba5ccc5470a86) (w 0x164457847af81aa 0xc427d4b9b850a 0x151c2a181e109fa 0x78620785928063)) (q (w 0x278a5cec0d70859 0x2e7e2a285490932 0x79c42b88ed09f9 0x79e2a3854303d6) (w 0xba0f5c4110435 0x13d210dc4890822 0x4aa0fcc1f903fa 0xdb44ea41fd8056)))))) (q (q (q (q (q (w 0xdcc06c89f489eb 0x27560a9832c91db 0x17c442b854d10d5 0x2dc3474ba18a66) (w 0x4d42f088f88d1f 0x1ec0708095024a 0x1e0420480ad0d1e 0x5040a9814d0ec2)) (q (w 0x130c40a83a90746 0x634327865e815b 0x23e64428a9c8d1f 0x13d6442892109e9) (w 0xdfa5d1c6650dfd 0x79c3e9405180a2 0x2e962b7890483cf 0x2e9e2a3854309f9))) (q (q (w 0x22f2479c8f31705 0x2e5245ec5450a92 0x2ea62a28549062a 0xcac2c488f90d21) (w 0x12642f782fd12f6 0x3541fe836d0116 0x217c2a489e71082 0x54c2a38545153e)) (q (w 0x2c5440a85f7109a 0x16942a6837d0ec2 0x79c5d5c91b10d6 0xdb4065808a83cf) (w 0x21044048b9f07fa 0x1ed44f380c7082a 0x54c2a28a9f10be 0x20542d285f7109a)))) (q (q (q (w 0x167c1be8761162a 0x1f4c2a3854904c6 0x1e020f3c1e71002 0x21ac0f382cf018a) (w 0x79e58a88151236 0x22144908ac515c1 0x133c4a786d300ae 0x1f1c400846b173e)) (q (w 0x20ac29c84e91756 0x217c294836d07fa 0x22442a38545153e 0x213458a881502a6) (w 0x169448d886b0bee 0x5f23dac37d0ec2 0x61c2cf86b104aa 0xc45d3841b1732))) (q (q (w 0x14a43da885709f6 0xb244f3884107fa 0x150c2a481e70fd6 0x246c4358b15102a) (w 0x151c2a28a9f10be 0x16a42d285f7109a 0x2c8c30a86568063 0x79e0c3827682fb)) (q (w 0x106e437858d1041 0x115c3b0815312d5 0x126417e84d3109a 0x15142f385e9165a) (w 0x14c45d488150752 0x11a45c582b90062 0x134e2a485430b9e 0x2104564840d15c1))))) (q (q (q (q (w 0x15f41ad856d1326 0x2484383855709e6 0x1b4c36c887b110a 0xff40a984cf0daa) (w 0x13a4291882b0a72 0x15345d4881510be 0x14cc42b84d310d6 0x14c42a485e70932)) (q (w 0x2132269c3a90062 0x1d82269c4d3117a 0x2082269c4d308ae 0x2e022a1c57d11fa) (w 0x1b7c0c387eb0d0a 0x26b415c82c9064a 0xff44b48975151e 0x26bc045454782a6))) (q (q (w 0x15142a480d511e6 0x6b427a454582a6 0x2e7c267894f0da6 0x1fac16485451002) (w 0x19b43c08657018a 0x151c235847508e2 0x15b41b6882b0a72 0x13a41fe85430ade)) (q (w 0x2b22a1c15310ae 0x20540aa873f00ce 0xb2405f87ea815b 0xe2a2a2c3fd12d2) (w 0x1e022a3c4f31372 0x2b42a284750172 0x205429185430ec2 0x16bc48245438fa6)))) (q (q (q (w 0x11a44498a590a8b 0x15b42b78239084a 0x13cc2be858506aa 0x21ec44787070aae) (w 0x126426786d50db2 0x14e41d48411171e 0x13a401885231056 0x14e60a983fd10be)) (q (w 0x152621280b9092d 0x1b5443d84f306aa 0x10445c78499099e 0x148c1d683a90746) (w 0x213442f84e90062 0x1d84056884d07fa 0x21ac2a188410a72 0x17dc5968ba1109a))) (q (q (w 0x14c442f8ba9102a 0x134c2d0853310ae 0x15f2018c0310fa6 0x153c48240ad8706) (w 0x19c431943838aa2 0xea64e5832e8747 0x9ca1d6c04b06fd 0x11742e044d38572)) (q (w 0x11ac50d45398b5e 0x18622a1c4cb099e 0x170a2a8c0cf01a6 0x151a39fc5b10582) (w 0x8e4194476186ae 0x7dc2be4781859a 0x29223e9c5830f6b 0x11d44e147eb82a6))))))) (q (q (q (q (q (q (w 0x202611986629003 0x35401c80371735 0xe63188652806f 0x19ca40ac5fb0bd9) (w 0xe40d7482181ee 0x20ae2c385068073 0x160a1fdc47107f5 0x3644c44841843a)) (q (w 0x215e0d588ec909b 0x160a018c03110cd 0x2db242fc3d707a6 0x93c3b848678966) (w 0x1a24181424f8ede 0x21ae2d885c28607 0x186245ec1130269 0x982476c39b06de))) (q (q (w 0x62413b42618c2a 0xafc43549af858a 0x1d3452787649373 0x272e0df851c9387) (w 0x14fe2a0853f0e1d 0x17ba127c24f0ed9 0x29121f4c13d07d2 0x604148470f8622)) (q (w 0x35c0504a458306 0x293e06b842e8143 0x1eaa564c3110bd5 0x35c51847ab8aea) (w 0xc2e018830a9463 0xab20f6c03103d9 0xc438c42ad8062 0x260e01889828e33)))) (q (q (q (w 0xb8219ac0310669 0xc44ab42e18062 0xb8e01882e292af 0x27a24ccc0311331) (w 0xc415949e98062 0xc5e01883168567 0x283a439c03110e5 0xc450b4a0f8062)) (q (w 0xb7e01882de942f 0x281a515c0311455 0xc433d4a078062 0x1e6601887988cf7) (w 0x20ba006c0310019 0xc4505482f8062 0x4e01880129417 0x29e200bc031002d))) (q (q (w 0xc44f74a798062 0x2a9e0188aa693df 0xcc20d1c0310345 0xc456b43318062) (w 0x2b9e0188ae695af 0x23da5afc03116bd 0xc453948f78062 0x251e018894694e7)) (q (w 0x265a5b6c03116fd 0x3438940318062 0x2dfe0798296932f 0x198a1eac3d50cb9) (w 0x27e436e4b818602 0xb5e31782d69717 0x1b825ccc0170d9d 0x2e6e00680170026))))) (q (q (q (q (w 0x28ec0b2815b0e59 0xb5e2d882d69477 0x265e00b8013132d 0xcec1a082470615) (w 0x440c08b8a8683 0x2e2e00a81830016 0x2e7e00680170d71 0x2e8618588f7067d)) (q (w 0x17d41a082e905ba 0xee61dc857c974f 0x4f25d4c32103d9 0x4de0708085026e) (w 0x172201dc03b1645 0x162c1384b238592 0x2d162978b449757 0x2e6600680131731))) (q (q (w 0xaee15d82c50cc5 0x17125d6c2cf0ed5 0xdbc2174baf9756 0xc845804bb181b2) (w 0x2d261908b489603 0x28aa5d9c56b0bd9 0x57c3964a2b9602 0x6dc148415782ae)) (q (w 0x2ed615f89049603 0x2e825a2c1991689 0x17ec1a082db05ce 0xb9e03f809285b7) (w 0xcc2486c0e71219 0xe9c5854b8b9716 0xb6a585cb4d0af2 0x6644ca42db82ba)))) (q (q (q (w 0x270e4e187509743 0x625dbc56b1161 0x2ee600680170026 0x174a103c2070bad) (w 0x1b142154bbb85be 0x6241384bbd8dea 0x4c5cf4bbf858a 0xc1e18381ec973f)) (q (w 0x28c45e0c219035d 0x6e41484a31961a 0x2dfe0db8b7e961b 0xba416e88f7141d) (w 0xc1e1868306941f 0x2f0e07680f30e21 0x7b25e2c3b30715 0x268a5e3c317131e))) (q (q (w 0x3b44194bc98caa 0x289c28e4bcb81e6 0x160a5e6c531144f 0x2d3409d4bcf9356) (w 0x2f4e2f888be97a3 0x1d025eac5310b49 0x3844194bd780b2 0x1c7a5edc0db17b3)) (q (w 0x1c025eec405080e 0x2b945784bdf8ce2 0x23be17788ee95cb 0x13825f0c4b10e3d) (w 0x12cc3ba85cf0786 0x23ba5f1c5b30be6 0x15740f648ef891a 0x2f9e0b5833697cb)))))) (q (q (q (q (q (w 0x2fa62988575153d 0x1c325f5c5311235 0x159c53e4bed8d36 0x14c45934bef8f26) (w 0x234646888b897e3 0xff45f9c54d0a8d 0xfcc1b8808a97eb 0x17e44084bf7893a)) (q (w 0x15bc0d4850697f3 0x2e462a98b9097f7 0x2be25fecbed0659 0x8cc1964bff8932) (w 0x230e46189749803 0x1304601c5770bdd 0x30162ce89b30e3e 0xe4253aca750209))) (q (q (w 0x15cc38f4c078d5a 0x2f862528be09813 0x1a143798b930505 0x15ac54e86c70d86) (w 0x2e4e5888b6705fa 0x34c605c0550205 0x303e0a78740981b 0x17ba4adcb4d12b5)) (q (w 0x4f2608c13d169a 0x28840e5495b92b6 0x22841394a21832a 0x304e0dc8bcc9143) (w 0x2cbc14b85df112d 0x234443745df8372 0x177e29885de912f 0x7440e6821f0389)))) (q (q (q (w 0x3b407986ce91a3 0x305610c829c965f 0x21ba60bcb83050a 0x263a38ec3fd0e3a) (w 0x8f41d4498f8632 0x304a1d4c14f00b2 0x12cc59b4c1381e6 0x168e29985a2966f)) (q (w 0x2df260ac2d11829 0x8f41964c198caa 0x188c1944c1b82aa 0x307e355857c983b) (w 0x7b2610c7070b09 0x233460d4c2380fe 0x213a466c40302aa 0xbfc5c04c1b90ce))) (q (q (w 0x15d419089d09703 0x309e24c8a50984b 0x15f2614c3ff0721 0xb842e94c2b8e02) (w 0x15f44d584ce985b 0x5a450783409357 0xd060b48340941f 0x27da3a3c7470615)) (q (w 0x30be2d985e907ce 0x282a0e0c9230381 0x594417833f05ba 0x262c0e142dd861e) (w 0x8a414b49238522 0x30c623289969317 0x2042619c2290af1 0x26dc0814c358a52))))) (q (q (q (q (w 0x30e62958858986f 0x146a61dc575157d 0xc2c61d4c3d8aea 0x291261dca1705d2) (w 0x14a44304c3f861e 0x7b40188c3c9883 0x30f60a287788063 0x274218cc3191751)) (q (w 0x16dc5f24ba98af2 0x156c24a85ce8b6f 0x310e25c8b9e97cb 0x30bc3c98c310ba5) (w 0xcbc17e82b91622 0x30c60a985b313aa 0x31162e98c2505c1 0x1dd2623c2591209))) (q (q (w 0x16dc2eb4c498786 0x2ea22dbc2e10ba6 0xa9417945d7985e 0x312662485ce9753) (w 0x81e2ae8207137d 0x16da2aec2330575 0x15d44eb448d891a 0x275e2b989e28b6f)) (q (w 0x23aa5d2c56d1749 0x8b45c448eb82aa 0x86a041c0870106 0x14ac5834087888e) (w 0x8b62fd8b6a8437 0x282583c449171d 0x9f45c540a184be 0x4de007813684bf)))) (q (q (q (w 0xe0a5b5c53b1721 0x14f45d243838a76 0x20e11380829713 0x2a3a113c0051461) (w 0x16646024a318a56 0x22e629388b8951f 0x4da050c40f0141 0x18045074137874e)) (q (w 0x283e1908a8e8c03 0x2a3e4fb87ab16bd 0x2e2e0a78059020d 0x1c7a5c7c5290eb9) (w 0x166414c45778aee 0xc5c4ff8bc69723 0x2e9653d850893ff 0x402473ca3f11cd))) (q (q (w 0x24cc3194a3f828a 0x2e8e5d18570980b 0x312e0a681530e89 0x354572858f1389) (w 0x13041908c0295cb 0x14b42b98a9e9807 0x1c1c3404c4d89da 0x31461198664989f)) (q (w 0x129c26f4c538472 0xaa409d447f88fe 0xb7c51b81ec8553 0x31563508b80946f) (w 0x32c44fc89f0201 0x103c067889e98af 0x21fe43f8100913f 0x26bc13b818b014d)))))))) (q (q (q (q (q (q (q (w 0x316e2a588a498b3 0x15ac5cf857d091e 0x29442f48c2f0972 0x16cc36c8707063e) (w 0x317461384ce98bb 0xff42958c5d8be2 0x317e0a987d50f9a 0x1f2c548c5fd1521)) (q (w 0x317262fcc5f0faa 0x54c29187d507fa 0x1e1c23f8b9e98bb 0x1f2a0bcc4e502f2) (w 0x11fe62f8c5d10ce 0x13962d985f11889 0x11fe3e0847f0e95 0x2e7a62ec4130df1))) (q (q (w 0x2e7a62fc481091e 0x81c2ad81ed18ba 0x31342f88c5f0b9e 0x1f0429685b30b6e) (w 0x11fc27687d50f12 0x11fe5e784ce840f 0x4025e7c311185d 0x12643874c5d90ee)) (q (w 0x318e16e873098c3 0x31843c48a6f00b2 0x31840a88c6298c3 0x17fc50687cb07fa) (w 0x81c3c487c10f86 0x31860b589e8840f 0x1d2a61dcc3b1169 0xb44ec4207840e)))) (q (q (q (w 0x81e10387d498c7 0x1d562d987551149 0x1d12632c2550531 0x123c5a840c18182) (w 0x15741964c678902 0x20409e455d8656 0x1402635c4b118d3 0x322636c55b06be)) (q (w 0x104c20a8c6f805e 0xbf463245b58b6a 0xb1c4b5827318cb 0x2f5440b8783184e) (w 0x3194195496b8372 0x177c40b887504e6 0x1c7a632c1b90d36 0x132c24c85df13ae))) (q (q (w 0x172c2e68c650dbe 0x120423480cb12d6 0x173624989c1091e 0x132c6138975119d) (w 0x1734080863d0dbe 0x16f423484931382 0x73c10481a48b9b 0x81418b41a58392)) (q (w 0x13b42ea8291034a 0x304c2ca859b030a 0x6e421385310bbe 0x17bc4d98c08834b) (w 0x283a4b5c5611642 0x18540c5885918da 0x25ac0f682110576 0x9cc0c382c70f06))))) (q (q (q (q (w 0x167413485d504ea 0xa645c882550b36 0x205c3dc883110ca 0x32c06780d3063e) (w 0x12645b142118372 0x25ac0f68b4916c2 0x16742cd8b910f72 0xb1c3c1829904d2)) (q (w 0x2e4412a85d504e6 0x18cc44281b90532 0x283e40b81530202 0x1a2a5b0c0c31795) (w 0x7c411981d983b2 0x239453882590d17 0x1e0c163827304ee 0x283c0a9886516c2))) (q (q (w 0x69440b8211063e 0x69610385cd117e 0x846240848f0e3d 0x9542c88c570529) (w 0x2f5440b815304e6 0x7b22e6c1b9184e 0xa4415282218442 0x304c101859b030a)) (q (w 0x6e429885df0392 0x23943458a70941f 0x95412c82950196 0x219413b81b904e6) (w 0x1734507881702a6 0x69415c8277030e 0x5da0d2c207084e 0x82c0f682f302b2)))) (q (q (q (w 0x1d0414c826916f2 0xcbc195808d05fa 0x11a41f688bf0572 0x132c26780530196) (w 0x205c0a981070202 0x6e46138bd50f72 0x4040a988ce82ef 0x275a105c5df0196)) (q (w 0x172c10884cb0932 0x11642da45cb88d2 0x16d64b585610e3e 0x1754178845918dd) (w 0x9ac0f685730b6a 0x17bc2cd859d04d2 0x16cc18f82951692 0x32c2e589670932))) (q (q (w 0x1ee440b81530202 0x237434981770416 0x69433b89150c76 0x81c0dc85bd084e) (w 0x5dc5f5884e82ef 0x2fac3f64177840e 0x200a0bbc20702ee 0x5de103817717d6)) (q (w 0x10040d2cc070c71 0x2a42105cb8b00b2 0x219c40185b58a62 0x2f520bbc20702ee) (w 0x23dc01345cb8bfe 0x287c1488bcb04d2 0x172c3dc81b9061e 0x9c2e58802804f)))))) (q (q (q (q (q (w 0x2762013c20702ee 0x1ce20bbc4ed0336 0x198a2e6c353069e 0x268a15ec2bd0596) (w 0x10b43fa840d0436 0x17cc2598a8e8d17 0x2fac3b148678b66 0x1c4a013c207004e)) (q (w 0xc5461742078166 0x16d43dc8866917f 0x124c27245b58912 0x2bec3bc884f0f4a) (w 0x2162272c0d5147e 0x148c297857d0706 0xc940f381c88707 0x20b42c041e78462))) (q (q (w 0x15ac1c181e7065e 0x117424c849d0bde 0x16cc1fe8975099e 0x9f43f9884f02a6) (w 0x18e43838635122a 0x18f436f863b0d32 0x2e0c18082ff05fa 0x18cc4448285034e)) (q (w 0x95c06a85b509ca 0x134c3c941e7804e 0x2c4461784b916ea 0xedc1c643838be2) (w 0xfd40d784d106de 0x127432f89050caa 0x7c4197438d8936 0x1fd2162c2c504ee)))) (q (q (q (w 0x6bc0008037071a 0x9f43f9865f0caa 0x12644b3400181aa 0xbf40a98b11006f) (w 0xbf412b83831706 0x1b7c0f381af9706 0x18cc31e89151112 0x9c2da84e50c6a)) (q (w 0xe0e2498c4483cf 0xe362d987951382 0x2e0c17e80370bd5 0x18cc31e88890dbe) (w 0x20342d9838d0202 0x16f42da81e7119e 0x2e0a0f3c02701aa 0x51c17e81011116))) (q (q (w 0x1224108884f185e 0x233c56c8c3b0f06 0x79c19185cb0f72 0x79e01380d50b7a) (w 0x29c412e81f30001 0x22140a98283050e 0x18f436f86390d5a 0x2bec319888914aa)) (q (w 0xdc4fb400181aa 0x17c4618800105fa 0x18ec31e86990dbe 0x1f6c3f1815315f6) (w 0x1fa429885cb1522 0x35428181e70fda 0x24540d74001804e 0x222431e86df0c6a))))) (q (q (q (q (w 0x1f2c06a8afb0c66 0x401387d5141a 0x1f5201bc0010f86 0x5a40bc41af8002) (w 0xdc2ff84510912 0x25ca0bcc001035e 0x79e08081af90ee 0x30ec3b58469028e)) (q (w 0x3543c487cb15b2 0x5e401b80270002 0x1d8c000c0010f7e 0x2a44298874a806f) (w 0xae416380c082f3 0x8462e5874a8183 0xc842b98c6716bd 0x1d2424c8b1116ce))) (q (q (w 0x30b2143c5f10b66 0x5344b3438d8926 0x2374612838d0e8a 0x9cc2d987490cee) (w 0x1d3412b87510182 0x1d6414385f10b66 0x401b802702f2 0x600080370422)) (q (w 0xebc00980170699 0x23b2013c36306be 0xde1c9839106ae 0x3061a383490855) (w 0x34c02a836f1101 0x14c42ef85a482f3 0xa1e2d983828423 0xd1e2b984c116cd)))) (q (q (q (w 0x6040c28bcd0f11 0x123c4cb43498022 0x103c5ce43838902 0xebe11e87308727) (w 0x134e05880bd0e21 0x2f62272c07b0129 0x208a2dac0b1017a 0x8c0c7436586ca)) (q (w 0x4044db8af48bbf 0x3540a38616905b 0x2214450486784ae 0x40431a8633122a) (w 0x2206209859e90ef 0x2352450cb650f7d 0xc5458883310262 0x16cc1908b5e8663))) (q (q (w 0xa4c0d38b1691db 0x69408349678522 0xb1c3078afa834b 0x16345d2460f84ae) (w 0x16444b5c9c5050a 0x354416499795ca 0x27de0a18b3c93af 0xd96244802f06c9)) (q (w 0x265a20dc56b0835 0x10345bb499781aa 0x283e54e87b7158a 0x287e33882fd1765) (w 0x2e0a547c0a30191 0x165c1b248a39146 0xd962448c490f0e 0x4f23c3c5290f9d))))))) (q (q (q (q (q (q (w 0xbf45b44a918096 0x2c5e2608c4295cb 0x2d863be81470eb9 0x2d8e1fa847309a1) (w 0x22625b4ca510edd 0x52c3954b79828e 0x6fc1484b8b8e8a 0x2a16542878c973b)) (q (w 0xcbc19582391701 0x11ee330847a974b 0x19862b683711161 0x71a458c141067d) (w 0x11b450d4bb3849a 0x3002265c4cf0996 0x2f665d282bd0602 0xda43454c018cda))) (q (q (w 0x60447087168d17 0x54005801102fe 0x35e06b884c91c3 0x213629d853d0af9) (w 0xd7215ec2bd1749 0x301e1c8838b0042 0x189c305840f149d 0xe2c1c8802100b6)) (q (w 0x293e140836d10ae 0xaee33682bb1749 0x11ea604cb631801 0x22143db4c27881a) (w 0x30c6000875c985b 0x30ee1e183bf09f5 0x23b45ab4c438812 0x104c4d94b578be6)))) (q (q (q (w 0x38607084d29367 0x197c30a80d71531 0x297a54cc2ff1702 0x1edc0be4a5f881e) (w 0x15c1c7417d86da 0x1974366860b06b2 0x103429e83d7093e 0x2bc43f986710862)) (q (w 0x248413e80d510ae 0xe3e44287b706da 0x127e32989d30c15 0x1852345c68b0861) (w 0x215e33186cd93a6 0x246a4e9c23111c9 0x5f229ac7d50a6a 0x1b4c0bec8851242))) (q (q (w 0x133c622c05500ae 0x1d8a624c36d129e 0x1a646004c57941a 0xd1e1a38c5e98cb) (w 0xd1c3aa8c25146d 0x14d43ea80010f12 0x5340aa872c868f 0xd1c22b87d48a6b)) (q (w 0x15e21a3c7d50be2 0x8a428b8a3787c6 0x17b42cb8b91088a 0xff44264c258bd6) (w 0x317e2fc833e909b 0x2132633c051052d 0x2552636c7230e0e 0x265453e879309f2))))) (q (q (q (q (w 0x10f227cc5a5140e 0x204a4aac411088e 0x1112637c7e91542 0xef40354c7186fe) (w 0xef623a87c680d7 0x2bac45c81891711 0x1b04361887b0de6 0x21ac2c485af085e)) (q (w 0x155c1b6854d0b86 0x2b9a639c71b0dc6 0x2fb42c04c758966 0x60c0c2859e98ef) (w 0x31ee2528ac898f3 0x31f61ec801306fd 0x2e5a4d9c4831365 0xb4c4334b978a52))) (q (q (w 0xe0621d838098ff 0x32062b983750a31 0xdce0d58373132d 0x2bbe5778a590cbd) (w 0x1752641c45d0e49 0x14b428c4c858b66 0x121c2124c8789da 0x11ac1cd4c89804e)) (q (w 0xd3c1a8843c9917 0x172416b85c0991b 0xfe61fc8a2c85af 0x27b2516c52d09fd) (w 0x80c0f68979054e 0xc443d1833f0676 0x27b61ff894e8f47 0x323e2d885af16d5)))) (q (q (q (w 0x15f2308c36d0c21 0x13a46394c919712 0x28bc2184c738a4e 0x2e12517c8850ce2) (w 0x95c4514b8585a2 0x22144558a9c9147 0x28fc31a8633122a 0x6040c2851c9927)) (q (w 0x23440338252992b 0x5fc00881dd0392 0x2382129c1e30302 0x1ae2468c231047a) (w 0x14cc35c48e18a62 0xca61648328992f 0x2ab264cc5f10bad 0x161421787030b12))) (q (q (w 0x2c12556c54d07fa 0x15ac55687a50bee 0x248448988b904fe 0x2ab617e836d110a) (w 0x155c2bf85af1711 0x1b8c38085c3177e 0x1534556871b0cde 0xbfc64c87bd0592)) (q (w 0x140c3cd81e305fa 0x1512556c4e904ae 0x2a5c5df85c310d6 0x245444783f707e2) (w 0x1a443498c1d1112 0x1e6c16483290a9a 0x1ef2194c2570f66 0x1aec5568329138e)))))) (q (q (q (q (q (w 0x234412985230a66 0x1e8435e827d0f12 0x140c05f8713114e 0x2c00880150e92) (w 0x289436e42538f72 0x2c008818304a6 0x2f32129c749002a 0x1ae40c281810022)) (q (w 0x1ee445382530f5a 0x4400580150e92 0xca62088c7884a7 0x6140c08011144d) (w 0x21ae1db8bc48a8b 0x2a12194c5b30651 0x94a468c2b90592 0x1d263dc87491626))) (q (q (w 0xdfa556c3fd02e9 0x5fc46c4bbf87b2 0x325c3dc48d9830a 0x2f16008800b002a) (w 0x22e43de84710e49 0x117415c892117de 0x11fc563832f0e02 0x1ecc3cd81dd16e6)) (q (w 0xc8c12983fd02a6 0x4400580150d76 0x2e0435184a088ff 0x1ef42388bb4983b) (w 0x307419582b917de 0x22e44b984cf08ba 0x1c04385892111ba 0x54c3d9879b03ba)))) (q (q (q (w 0x1aec191825307fa 0x1c2e008800b002a 0x1ef464c8a5d14f9 0x8cc385857d0a9a) (w 0x54c0f1847f0472 0x1aec191825307fa 0x4400580150dc2 0x25cc64184ce88ff)) (q (w 0x1c1c46e88b907f2 0x1a4434b86991242 0xe741e8856708fe 0x14c435d86e10af2) (w 0x2c00a81dd0a66 0x1ecc3cd81e30022 0x94c0a983fd0f12 0xfe62b585230646))) (q (q (w 0x15a223fcbfd16e5 0x3082385c4fd11b2 0xcb435d86970a9a 0x71c48f82310a66) (w 0x24c4065846100a6 0xc8c129818102fe 0x247e00a80110016 0x4400a800b1065)) (q (w 0x1b842948b929263 0x102c1fc80d50a8a 0x2d9c5288c790dba 0x5421385b30be2) (w 0xc8c12980110016 0xca436843f98932 0x543dc83f914bb 0x146a1fcc0110016))))) (q (q (q (q (w 0x44005801511c2 0x238253ec1850302 0x2dce008800b002a 0x16cc463843318f1) (w 0x10ce5b98545192a 0x31e4205886f14b9 0x221421986e10b66 0x541fc84cf0da6)) (q (w 0x54c1fe80110016 0xfe63dc832304a6 0x1b7c34d88d10655 0x1ef4191825302a6) (w 0x44543443387f2 0xdb448f8788918f 0x1ee40a983fd1706 0x1fac34888890a52))) (q (q (w 0xfe43de832304a6 0x1b444e784ea91a3 0x1fac34a89c911a2 0xff426784990f72) (w 0xc8c12981530866 0x5400583f90f7a 0x231c3c648d18022 0x10cc4b9847511a2)) (q (w 0x1ef4191825302a6 0x10445a143f987f2 0x29f45b9854512ee 0x60c3dc83f90f5a) (w 0x2d0c4bb43f9830a 0x10440c28183159a 0x44005801511c2 0x1ae20c1c9310f5a)))) (q (q (q (w 0x543d68183179a 0x6140c080110016 0x31417b41839262 0x7743c68433950a) (w 0x2622463c32303d2 0x2df402b8691185a 0x22c5fb84610576 0xc0406a837315da)) (q (w 0xdb41fe87b30f36 0x14a446382c91122 0x1ef4191825302a6 0xfe417e89311932) (w 0xaee0f181830a06 0x5415d8a450db9 0xfe417e80110016 0x254092813a8577))) (q (q (w 0x14c02c871702b2 0xd9c5df83e508c2 0x1da4583843d0196 0x95c49a84bf1582) (w 0x31e42d68a450dba 0x54c1fe84490822 0x1ef4294832304a6 0x2c15d86d11932)) (q (w 0xbf44988011002a 0x78c0c1850307f2 0x7a40ee8432824b 0x140c17e8c990646) (w 0x4943c681e30306 0x1e52092c3f91262 0x10c20c1c125187e 0x60c36e425386d2)))))))))) (q (q (q (q (q (w 0x60e008800b002a 0x6140c08a470a41 0x153c15dc52b07fa 0xda438189a30f5a) (w 0x21ec206836706da 0x1a2c21684310fea 0xd221fcc7b30f36 0x2eca1a4c7b9084e)) (q (w 0xe443c4871700a6 0x1b843a4836d02a2 0x2c00a84cf0692 0xff40c0817f0022) (w 0x1b0c35681250f2a 0xd2629588850da6 0x441a38bcd0f71 0x10ce21381850302))) (q (q (w 0x13cc43d87030575 0x1eb421987bd0a9a 0x16341b3836d06b6 0xd24216843107f2) (w 0x25b215dc4f10a56 0x604008895d189a 0x1e2412687ba8693 0x1d2430881510e2e)) (q (w 0x2c00a83490dc2 0x1e540c0817f0022 0xaec3d48427024a 0x5fc0ee870a8303) (w 0x604419417f830a 0x606008800b002a 0x1ee42e58349068d 0x3543a44185884e)))) (q (q (q (w 0x8fa0c0c1830302 0x85c0c1c6310cce 0x153416085850afa 0x494533879483bb) (w 0x540c086d10f72 0x7520c0c0110016 0x223c3b489eb02b6 0x15f4454870308ea)) (q (w 0x17b4574856b0b5a 0x1e541fe85f9062a 0x14ac0c08499024a 0x2c00a86bb0a9a) (w 0x8fa0c0c7bd0022 0x60441941d58cd6 0x606008800b002a 0x5fa15dc2170af9))) (q (q (w 0x32620bfc181178a 0x1e840c287b9062a 0x1e540bf81e30652 0x11ac5454125824a) (w 0x21ec28887a682ff 0x19ca0c0c18b122a 0x5a438a41858956 0x1e920f1c43d177e)) (q (w 0x137a092c1250562 0x53c197432988fa 0x5a45a04349847a 0x49441941698bf6) (w 0x2e00a800b0022 0x462fd84ab03c5 0x2e0200ac44d0879 0x25da092cba5059a))))) (q (q (q (w 0x112451e41e38be2 0xe9438f8351069e 0xfe6005839f0756 0x255a219c5310b99) (w 0x13ce5b285330bfe 0x52288c4470849 0x74c56440158956 0x209419d41d38622)) (q (w 0x10922e5c5ed067e 0x127448245cd8916 0x133c23582350476 0x100c4c683fb0b0a) (w 0x6245d5423582a2 0x2a1a11dc6bf05a2 0x29dc2e443fb88ea 0x199e447854d106e))) (w 0x1b844a28b450d71 0xd341d585290a56 0x19ae005839f074a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398584407),(3,1805979735667294212),(5,163),(6,119860593524869),(8,69521536635570077950288006),(9,119860593524871),(10,1121520016703504582),(11,119860593524883),(12,702641815212294172),(19,125908712800453),(23,120960776290437),(24,70126220951326327857029282),(27,3657466509564609364549745593785629328673931268),(28,32040297616812779986280454),(29,886453928013460644046087569431),(30,140754468659383),(36,6494006103054195196039),(40,126457663250599),(53,9887945740058032709636),(59,1067447680156934276),(60,999887088273317903),(65,1040455773099253903),(67,139103322169477),(68,1121523314164293729),(69,29319919505397767626555414),(80,1932092072588951571),(83,6247244621162532862840330510188548),(85,100067639189659),(86,13577299093589848547397),(96,188022797295683),(107,14647106643980540108804),(112,123155571204192),(146,1000352270420319868178714255392),(155,8191286701821307068551),(171,88520953921552),(180,123709823779009),(186,12987070831176628568093),(187,1044962122512277637),(188,423386195876323335),(189,139104194404535),(190,68623504908040331697782761134466580484),(191,1711436585126076507),(192,15385071003414905135109),(193,32038895664264827462058000),(194,15101255830),(198,1315079681447600132),(199,1315106069726666756),(208,810742502202318980),(209,76473745596095335159365794),(210,3837283093786831036424),(214,1324087980348203017),(215,154487894016032),(224,591805464999363113123472277638),(225,8486358058452854882472),(226,1035927981531652230),(231,1044931881915957381),(233,1153043563351040150),(234,15089724909611687182352),(236,3910993502292410744876),(238,500916415445248497572178680745562344882192),(240,15385134050510213890067),(241,139104932921559),(243,436899743537504278),(245,139103322169540),(246,102266259734690),(252,13134550210374361653293),(253,15385147558008279416877),(254,8117414157133615939717),(256,864788446912512165),(259,810734253583138868),(261,468412848515784721),(264,1121523313090568342),(265,1657381842846081063),(269,195719848419405),(272,860289795288826018),(274,100617462079638),(275,11438305440071300866067),(278,16779059393),(282,4103816254873637536250357467013132458928578577),(285,14020912673430744506413),(295,5756059726129482072092),(297,1540282755446333462),(303,139101174423712),(304,163425616602537183589726994436),(307,1927609366165815349),(310,837769598330101906),(320,548888),(323,1153060608331235485),(325,1387141674270367780),(334,3910998008641286946860),(337,155039394127890),(340,8191210156572640805006),(342,9298203974172413624453),(343,1040457421293019305),(344,2040033),(345,105015844151461),(346,124258908332187),(349,13577290084189959757871),(350,1000352269719158940294329925661),(353,1711436584052023325),(354,11807303351597028188192),(363,63140865368411048836084924350166564892),(365,1013416030373167261),(366,9445872482560169492625),(367,1139514621721690274),(368,1139514621251829917),(369,869298644079460514),(371,6494042131851214160008),(378,1135012671898681500),(381,9187550532977523704007),(385,1765446242529656878),(387,869299743725289634),(389,106115691282594),(395,105015642783906),(396,12819202210),(397,100617059377302),(404,9445746397715938082976),(408,9335174003719402733730),(410,76171514145718916993065096),(416,9445746381770938720418),(417,80273342496835),(418,218259904036963),(419,139103523110999),(420,1441187618913198097),(421,16913375373),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(430,1459221259950268420),(434,9445872501804441993425),(441,3837386685925652897799),(443,8191322758109539254407),(446,16712007833),(447,126457663250566),(448,1035947224662728838),(449,1139532215585505332),(454,9445872513895646904477),(455,1022637608204319197534605467673),(457,1540282755446136851),(461,15053020595190753755202),(463,923326993851793540),(465,84931097580054907558871062),(466,932334193106534532),(468,35738154639377),(469,986377388634980484),(470,126457663250575),(471,92368640942129),(476,13577299091389214728261),(478,4612140935320093065245),(490,32040076422541273087926338),(496,972895731106570390),(500,9224371949784257527958),(508,118207298977924),(509,815225208222523485),(522,137454121574547),(523,999919528296767638),(525,108211479504873220928684119),(537,616563961782471650119565492356),(545,69823657410009289765077124),(555,17181909145),(560,31435023104301719850500104),(561,139102919516317),(572,262472305979671133941301526556),(573,307041169708493860410606764060),(575,33249297399054536035139616),(582,77380587539285585618550941),(591,89168609670515348253851654),(592,1576312102623821902),(596,8302007728900404797638),(599,1153052361591742654),(613,1010265461440143036156815343645),(614,15827743316089871400992),(617,123155571064928),(626,7674566190327542120583),(629,136904097587350),(631,15436906723),(633,75264081897722104226783401),(634,15237479035876493942822),(636,9445872513346495226018),(645,13208364209916567281702),(648,1013430876867543236),(650,118761685926038),(666,702640713217089569),(668,1711436585126060123),(671,227056332455986),(673,1010265462141159845005571407904),(674,127558852722851),(675,32644834507279763107266628),(676,623989487689483386902231416985),(680,15089828501747556081668),(683,13134644787616005505101),(684,114861087508177387602190381),(686,122113314174702019548717088),(689,138554371768524),(690,138554371768492),(691,130307430383788),(692,138554371571884),(696,1648378493358686254),(699,1117024113858805935),(700,131407076245678),(701,14020088513050339409969),(713,1878068121400131634),(721,1153058409174204585),(725,136904768757976),(730,16644251799),(731,1044962122512392367),(739,126035128849273411609174061),(741,77380513720766502276448416),(742,1013428677508628637),(747,1153060608264356014),(749,9335097462319832735908),(751,1315106069726666765),(755,1153058958997176526),(768,1139534413736255650),(771,1751936540138848260),(772,8191210140627708854419),(773,1769950938648330244),(774,13134635782615975370788),(775,29318849450111458238210070),(776,3800466180030907809814),(777,15384953880132746133523),(778,1823994134176776196),(779,2213848007115335213078),(780,1842008532686258180),(781,136904567357609),(782,13208364209916567248966),(783,756690507694612573),(784,226501543010326),(785,1445714860993806384),(786,193528878342176),(788,15973728443),(789,3318029),(790,3547409),(791,1751958533056086060),(792,1769972931565568044),(795,1878069770264739893),(797,3514649),(798,3547417),(799,67707446749699107198189704),(801,3318043),(802,3350811),(803,3416349),(804,1711436586065633372),(805,3547421),(807,3252517),(808,3350821),(810,3252519),(812,3350823),(813,14352044320389790793794),(814,32040076422541273222185026),(815,1783483730447679532),(816,13208337187768913027151),(817,1819512527466643500),(818,1842030525603495980),(819,126037269018376328169955420),(821,815231805896556649),(822,14942340130748496445506),(824,124825649627337670324174870),(825,123709958054038),(828,3547445),(829,77378373754332164943773841),(831,3449143),(834,3547447),(835,208915598762076),(837,7221384601927126756510013075931140),(838,3350847),(839,32038674276312695781498884),(845,3547457),(846,3252549),(848,3318085),(849,3318111),(853,3023177),(854,3481929),(855,3514697),(857,3837359667077674434568),(858,80273342496875),(859,1589839394113028149),(860,92368775725188),(861,1026900988382969956),(862,864771401797632064),(863,1711436586065240109),(866,3514711),(868,1540282755446358095),(869,1445688469291941924),(870,122414069709917650558271494),(871,1134987379439861884),(872,963850593599782998),(877,29319845686888028388589600),(878,819735405523927094),(880,1035908187637710950),(882,1396149973036736550),(883,3449189),(884,3481957),(887,37783433363963737478234150),(889,3481959),(892,1126024165750956215),(894,684627416702812184),(899,3481969),(900,136904701681880),(903,139103120662711),(904,1008886589873487968),(905,810728206269186100),(907,657604719426961424),(908,1040435979809554582),(910,3800466180031243804754),(911,136354073264332),(914,32040039506532928642973762),(916,17181909217),(919,140754468454511),(921,7084252354570109820981),(924,8560329705973257527465),(927,1711436585125765173),(931,1139536612759691426),(937,136903627759766),(938,140754468700333),(944,32644834507279763107323974),(947,7969961829224420925593),(954,9445872513899271258316),(960,1441220604597878829),(963,15436415081),(965,1657393389127606289),(967,1261023840260202504),(969,139104932700348),(971,1139536065151566034),(972,824256599887724694),(974,11275542662),(975,563000535318634528),(977,77379849678512244909162656),(979,1387164214124494853),(981,1139537714419056815),(983,15237433991081509568537),(984,968374537145360519),(986,13577299091389214498861),(987,1540287703248216083),(995,4612140935322240778272),(1001,1657385142991847469),(1007,1035926876180766772),(1013,96718677692073663508422681),(1017,1491011),(1024,12987070831177568067609),(1028,14905446628855839596588),(1034,1071980421272051902),(1038,633901773896644841369205670098),(1040,123709958054071),(1041,1139534415280095428),(1042,1130534910794539170),(1043,1044961022799716516),(1044,77380513720764852942020770),(1045,13208422760010325221414),(1046,2213857015963857395734),(1047,77378373745326065200660625),(1049,136349240836228),(1051,126035128867289459990429732),(1056,13577272056596169883695),(1062,202317321011297),(1067,46525129951315658936051424686912978950),(1071,1657381843852976176),(1075,29319661129369800717606937),(1077,1477237858623922246),(1079,1540287703718486098),(1080,12618036870511105556559),(1081,1153027620096721041),(1082,76473782579684604398510133),(1083,28412966764657727915630614),(1084,104465887043734),(1085,3416421),(1086,16711950551),(1087,3468379737510031597590),(1088,137454121869490),(1089,972895731106570438),(1090,3383639),(1091,463924094242054211),(1092,3383607),(1093,2547993),(1094,2287643992258695602198),(1095,3416445),(1096,563003284903133216),(1097,37783433354953239219109968),(1098,131401304367238),(1099,33249297426095927156465746),(1100,1261055728110796825),(1101,140753462083795),(1102,3210102802479961022486),(1103,423386195876323347),(1104,1153058409173909556),(1105,3210012724991399206937),(1106,140754468831452),(1107,1761433),(1108,37783433363966486458892368),(1109,1387154319325175837),(1110,139104932954332),(1111,972883632652992648),(1112,1153027620231053345),(1113,2892061),(1114,139102986444988),(1115,136350247157824),(1116,1612349146651205719),(1117,141303955292224),(1118,7010605009111415439502),(1119,140754468593857),(1120,139102986444981),(1121,1400672816600719385),(1122,123709823844545),(1124,3121461),(1125,1855536379099480096),(1126,436900845264027665),(1127,17247993920),(1129,8560320698774472663204),(1130,12282282134),(1131,12282380438),(1132,127558718431395),(1133,29319919527919614859722784),(1134,3514721),(1135,1589806406750928928),(1137,1013428677844287638),(1138,2398346971950310694934),(1139,1153060609606656188),(1140,12282405014),(1141,29319919473864323226796049),(1142,1153060607593275554),(1143,139103321890973),(1144,272378244514514778272773226518),(1145,215421214167891416914290016281),(1146,10268082204),(1147,869296994543542434),(1148,1860043276791988246),(1149,11275542580),(1150,3023207),(1151,16644251700),(1152,3514653),(1153,1607844447579144240),(1154,262470492037476332793191841836),(1155,824256599686299783),(1156,1477237857079926792),(1157,140750441808025),(1158,855784545856987271),(1159,123708011364494),(1160,139104060448988),(1161,1612345298226176038),(1162,3416373),(1163,11806479192864883712025),(1164,855784546259771542),(1165,16980582632),(1166,106115154460822),(1168,3383655),(1169,633894820470041541673359917224),(1170,1477237858892283912),(1171,9335052421375286984858),(1172,16980385980),(1173,1153045214162190489),(1174,8560329678483520290951),(1175,85838345315539250143535116),(1177,1860016886029533206),(1178,4612235510911798231069),(1179,1391681012522254396),(1180,4612235508163488948260),(1181,176475643224114),(1182,1589839396126556220),(1183,3121495),(1184,28412966863738020437475350),(1185,2398346974700297912352),(1186,1026940575633997924),(1187,7010587001310781128854),(1188,3449161),(1189,31435650401713008196976648),(1190,31435650392705809076453384),(1191,31435650401713008331194376),(1192,140754468847838),(1193,16711950529),(1194,123709958054086),(1195,9298203974172413624516),(1196,37783433305410893599178784),(1197,8486502177489288429718),(1198,1121523316177813670),(1199,11990861078954968186946),(1200,1878069772278267964),(1201,1076487317018214562),(1202,77380070868302693309612176),(1203,57430728741723228793978967),(1204,37782916796576829731733536),(1205,257522661221262924919569956886),(1206,117661570228358),(1207,37782510945682611572744224),(1208,2398355985748044693536),(1209,193520556802080),(1210,1585320401322909721),(1212,138000387637410),(1213,37783433354935644885319712),(1214,37783433354935644281241632),(1215,103366375415941),(1216,1441249191900184608),(1217,1153027619291414685),(1218,1585320401456799761),(1219,1153027620231151773),(1220,1787965337157812228),(1221,1076464776828543126),(1222,1585320401322582033),(1223,999901932352151702),(1224,14020088513049064480837),(1225,17181909207),(1226,103366375415972),(1227,31435871731111196889497625),(1228,869298643609600157),(1229,8117414171977224265868),(1230,1031427681043259565),(1231,1477237858892300356),(1232,940942028867007175288410374204),(1233,14610298737421724516418),(1234,140754267414718),(1235,228704928890912),(1236,209463475404832),(1237,33249445004549917436936224),(1238,32644834489262066062721056),(1239,1387164214929825837),(1240,31435650401713008331489312),(1241,1794205),(1242,153940822065177),(1243,2531609),(1244,1711436585125814331),(1245,2695449),(1246,92368640614409),(1247,9335097462319832473764),(1248,864776896871931929),(1249,684615317376630808),(1250,26297162157928486757777430),(1251,16980582553),(1252,3449113),(1253,8560329705973257527431),(1254,176473763946518),(1256,140754468847806),(1257,6530440169056456876054),(1258,11806353092076257017881),(1259,3210003715043231006745),(1260,1044961022799282309),(1261,1540278906014556182),(1262,235851754471456),(1263,75864707303736154859733024),(1264,1878069772278399068),(1265,137454927200439),(1266,9445863475360914858144),(1267,16712007895),(1268,77378373722804218773110941),(1269,1711436586065633340),(1270,31435650401707508222795784),(1271,1153027619626958993),(1272,1044962122310148135),(1273,1040435979809603759),(1274,886468435123296013548869959702),(1275,1261023840260243473),(1276,106115154460838),(1277,1044962122310688903),(1278,124807187701924),(1279,549700692145365843807141281937),(1280,9298023808193663434908),(1281,140754267127919),(1282,131403921899695),(1283,9445872480361146392738),(1284,999899734335553686),(1285,869296994543485073),(1286,16980582625),(1287,3992298914429289661154767546009636073489088516),(1288,104465887043719),(1289,83572548050968),(1290,14647012062339038109700),(1291,1139516821281816738),(1292,1135011022027219100),(1293,15053020599039849799746),(1294,139103389237426),(1295,8377269058707474375088808988762134),(1296,70126147164342885991891080),(1297,11438134369258574372886),(1298,12282380441),(1299,8560329705974331129990),(1300,1130533264211607716),(1301,9445732859425439613078),(1302,9187519006130528878756),(1303,1022615852926019911180568018966),(1304,4612140935322240581664),(1305,130307430523052),(1306,136354408882380),(1307,131407076188334),(1308,16980304065),(1309,88514981232656),(1311,1261043631738003478),(1312,1153060609472446652),(1313,981897982156210240),(1314,12752183459),(1316,11806479192865823432736),(1317,1711436584052031547),(1318,136353871487108),(1319,59489890207579535826670932935758250000),(1320,140754468716727),(1321,1139542110049312935),(1322,1396146124343336982),(1323,940931148534558564588571697184),(1324,1711436584052072507),(1325,940942028867007175288410570820),(1327,1540282755445891091),(1328,12101532540046328512520),(1329,235847391846422),(1330,1135006621698670716),(1331,16711868609),(1332,981902380337037398),(1333,122060220711062),(1334,194065949990920),(1335,3579091732647238639624),(1336,2398355985746635202582),(1337,76473265944715673285705885),(1338,31435023095294520595759112),(1340,1026940575633998021),(1341,2941239),(1343,13577366645385034596400),(1344,123159329734855),(1345,12987070831177568362525),(1348,19647332235249081641074710),(1350,1130525566757953671),(1351,810733705035440260),(1352,8191250689517230932103),(1353,6493974569610130817159),(1354,1585389670891126816),(1355,11437445232199360462895),(1356,28317776302992558027903688022702974432708674076676),(1357,3456759802610970293228846808983953707041439748),(1358,1540287703248683030),(1359,1121527164670107874),(1360,14020088513050138124341),(1361,131407076188294),(1362,131407277514886),(1363,557138307421240675575851663511),(1364,193520556818524),(1365,9445858992103796228270),(1366,1585335794820972573),(1367,16711950552),(1368,1945623765749301308),(1369,940942028866989159238418833461),(1370,16711950489),(1371,16711876801),(1372,29319919527921814218211350),(1373,29319919527919614859804694),(1374,1540298698834763798),(1375,139104194404542),(1376,8486475169637499846790),(1377,118757524643975),(1378,196819494387791),(1379,33249297399069380650074144),(1380,1153058958460068023),(1381,9335178527112722612397),(1382,9187550532977523703905),(1383,1121526065091354820),(1384,118761685827734),(1385,12148080774),(1386,1540287703718486038),(1387,1153027618351849617),(1388,16980123805),(1389,855784546461089924),(1390,1121527164602982497),(1391,140754200355045),(1392,56826646987983072070380302455355416580),(1393,272378244514564324466885181462),(1394,140744938217535),(1395,1153043563350868125),(1396,1126036810940031166),(1397,1603340847884836900),(1398,4612122917624860639254),(1399,8032775134194596109512938606673952),(1400,12617964804669589348377),(1401,1126026915805282482),(1402,169328817659957),(1403,12986944727638283100185),(1404,137455665397953),(1405,1261061226339966998),(1406,11806353092076257116189),(1407,69521425955105635693084806),(1408,855784546461098119),(1409,1040455772629680294),(1410,140753462108350),(1411,1121522765952377038),(1412,238048294379570),(1413,4848065414793214095374973951721618),(1414,1040435979809603753),(1415,4501446951832616607794),(1416,139104932839614),(1417,16711688345),(1418,16712007873),(1419,14966948008),(1420,13208945174268498165830),(1421,12282380454),(1422,16980476129),(1423,1153058409308528856),(1424,16644825292),(1425,14020088505352482988085),(1426,120411020517526),(1427,16712007905),(1428,999917878962176135),(1429,999917878962151559),(1430,16980582616),(1431,1135007721545826428),(1432,136904097587335),(1433,1040453574143393927),(1434,71637304344289428509073540),(1435,1153045214430691485),(1436,1130540411641463015),(1437,138553766576195),(1438,1261025489527685137),(1439,11806208975238779346969),(1441,1157556511042060466),(1442,1040457421158785193),(1443,140751515803838),(1444,137454457438383),(1445,1153045214430691536),(1446,16040902799),(1447,138554371571901),(1448,981897982155882520),(1449,136904701575337),(1450,2695489),(1451,1139534415548539042),(1452,1914090322020401200),(1453,940942028867007175288410308644),(1454,15237433991081979469849),(1455,77380587633858430155210914),(1456,8486204919017993150497),(1457,1585320400316006429),(1458,140754200338601),(1459,139104932970718),(1460,9445872498501275271196),(1461,37782953658532082238308398),(1462,9224444015624163000482),(1463,14563328024),(1464,30830043577577798159613956),(1466,1008926177124515936),(1467,262470492037476332790507159556),(1468,10330613578273650876441),(1469,864795044384989340),(1470,119687567288493311217205314),(1471,104465886945415),(1472,14905446628856175190060),(1473,11437373172956055117849),(1474,2535563670948496279326199803977774),(1475,1071984270166999175),(1476,33551491928950896100589612),(1477,5756068777312087449624),(1478,972865490711109768),(1479,126454038601752),(1480,1130507972356915350),(1482,1126036812013772990),(1483,1477237308465479748),(1484,1135026966690889852),(1485,1035947774888738918),(1486,1040435979809603719),(1487,119860593524904),(1488,1031427681043259561),(1489,33551602663459632861003820),(1490,122113314174702019414515744),(1491,1139516819939541152),(1492,7084410015749225414812),(1494,756690507694350397),(1495,114859316620739711664037924),(1496,1540278906819895303),(1499,13208945174268498190406),(1500,981897982155915292),(1501,77380587633858429484122274),(1502,1616843949111656518),(1504,1324114369768120326),(1505,1008906931979452512),(1507,549700692219197857197966205078),(1508,10884056434532395089986),(1509,136351724003460),(1510,75264155684703894810968198),(1511,1153060606720876727),(1512,8818579617206003564698),(1513,139104932823228),(1514,140754200354985),(1515,136349105725449),(1516,122113314174702019078783005),(1517,136349710737540),(1518,1117016417277452433),(1519,111527465611576749402406934),(1520,136354543165644),(1521,1139536065151598752),(1522,9445872513899338244253),(1523,7121298999746992775313),(1524,1121523315976298665),(1525,139104932913321),(1526,3023169),(1528,136904701649065),(1529,37782769240641937099767876),(1530,37782769240641938240618564),(1531,3800466176182080241686),(1532,1157562008867749952),(1533,13208337187768711438383),(1535,137455665160287),(1536,53171269989667405922270528087676682269),(1537,16778911919),(1538,1265541735216627734),(1539,99143871166988698312605766),(1540,479170743894688358749754958936048268476445),(1541,153933305790471),(1542,153937466564615),(1543,1116971876787429401),(1544,9224407986827613700246),(1545,75264155684703895750516887),(1546,37782842860965802996572199),(1547,421967749017635955110772473907013205827606),(1548,89162190343223924555874370),(1549,139104865411168),(1551,1481744757793030224),(1553,837764099563724943),(1554,9445732883066818846870),(1555,2515281262251871046538346673750044),(1556,12101532540045724098568),(1557,1855543526864781392),(1559,140754468593854),(1560,9334863232799689334808),(1561,131407076245671),(1562,126456722956352),(1563,169876224393224),(1564,16644866153),(1565,1044961022799651021),(1566,8264843959344669401113),(1568,16644882537),(1569,8560320698775747829966),(1570,7159948112750666827515162131636233),(1571,2150158270771006118239079124811820),(1572,141574580437472461531079393264546506604569),(1573,702645111263600673),(1574,136904701681871),(1575,3023159),(1576,15089914069592935112748),(1577,1842030526073356337),(1578,11990861065210066034732),(1579,139103321653272),(1580,6247244631740855199448113017634822),(1581,140754468700269),(1582,194065949990934),(1583,1121502422839460000),(1584,77378373722804218773086353),(1585,127558718603397),(1586,71115847932763770206471923401461334045),(1587,8486430124843791212694),(1588,8191286718314249896081),(1589,8301967182756507205777),(1590,209464146591841),(1591,114855037223830736656498795),(1592,69521425950599287017750662),(1593,8356662272847876048964038380920854),(1594,1153045212618309789),(1595,1445715960773869616),(1597,9445858989355889598647),(1598,1035947775090065607),(1599,37782510923150869070585881),(1600,1044962122311327951),(1602,139104060407996),(1603,1121527164602982598),(1604,69219305189674169667272909),(1605,1010196854899879905402200621122),(1606,67103352950414751847989380),(1607,4612240021110173220910),(1608,61146678563865985865969347980081709100),(1609,31133049881308641494245398),(1612,1139547610358988974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3541fd88c30509 0x1b3c35e8b7504aa 0x2c545938b430dfa 0x1b740d3837d1236) (w 0x2f3429885190b4a 0xd441a783530866 0xe7c1d283f914d2 0x25d2385c00b0756)) (q (w 0x3540a983fb18ba 0x2c9c37e86bd16ea 0xfe4534837d162a 0x2c1d5839f074a) (w 0x248450747158d9e 0x51c16b4749910a 0x1724268897503f2 0x1d2438d86d30dc6))) (q (q (w 0x3544cb83730352 0xff42a3835b06ae 0xfec1b6854d09d2 0xac45ba41f984de) (w 0x14cc35d81f905af 0x1c2c37083430e2a 0xfe453480bf0dfa 0x1ad41d5839f074a)) (q (w 0x7e6367800b0cd6 0x179a371c53312ad 0x18442d985f10932 0x3145ba8019028e) (w 0x1b8406a81f9141a 0x29a405f86fd0e16 0xeac1cf83a507f2 0xcd44a240198016)))) (q (q (q (w 0x253436a80530cce 0x2ee20fcc3fd12e6 0xfec0fc8147018a 0xdb41a98a1d0d9e) (w 0x2fc37e870b0dc2 0xfe453483510cd6 0x2c1d5839f074a 0xb5c00c86dd04c6)) (q (w 0x2c1d5839f074a 0x13a45f940198d72 0xb4411a81dc83f3 0x1c1c3698c730e7e) (w 0x1b043618885111e 0x1b8429183fd153a 0x169435d8b750dfa 0x13cc394845717aa))) (q (q (w 0xd0c35a83530bf2 0xe941fc8a69069a 0x1c4c00583ab073e 0x2aaa0eec3230032) (w 0xc5414989190b32 0x115c37e80d50dba 0xe941fc8a690bf2 0x32c005839f0756)) (q (w 0xb5e2fc8bd4846b 0x1aec2a681dd046a 0xd341cf85bd0dc6 0x2aca0eec3530016) (w 0x21ec4478707015a 0xa144e2867d0d02 0x15ac1be86fd01aa 0x1b740d3851904ae))))) (q (q (q (q (w 0xd3c2198bcd0a62 0xeac1d283f914d2 0x153429580190e26 0xe7c2de86e30d76) (w 0x1af41a9800b069a 0x23e463940ad83ba 0x244c24c8bbc846b 0x16640d385790bde)) (q (w 0xc7c46b88d50636 0x1b841b680d50dba 0x2ad42a4431b8196 0x8d418d8b5108aa) (w 0xd441a180ad0dc2 0xeac1d283f914d2 0xe7c2de86e30d76 0xb241a9800b069a))) (q (q (w 0x6438981dd0d7a 0x4298837c815b 0x1dd4234871c83bb 0x17c42f38b650932) (w 0x1b845068b750b66 0xfe4534801903ba 0x2c1d5839f074a 0x208a056c0ad0d9e)) (q (w 0x32211acb7508a2 0xc6e2288ab50b9a 0x252401b80550e91 0x1c842b684290dfa) (w 0x22a444980b90e36 0x109423484970b82 0xd441a683430d6a 0xd5c206840f0b12)))) (q (q (q (w 0x2dd41fe854706b6 0xe941fc8a6906da 0x153400583ab073e 0xcd62c6852b0d9e) (w 0x118435484c713c1 0x2df44c48055006e 0x10342078589093a 0x16342a3835b06ae)) (q (w 0x93418a8c5e87f7 0x5440a987171486 0xfec30844f38282 0xff41b6854d0a56) (w 0x10a406a8c4887f7 0x13cc1fd84298b1a 0x1ad419a84550dfa 0xfe4534852b0686))) (q (q (w 0x1aec18d8b7507fa 0x2b436783530dc6 0xe941a683510032 0xcd600583ab073e) (w 0xff41428c4f0af9 0xc6c37e8b7501aa 0x69c28c837d0ad6 0x10cc5e685310dba)) (q (w 0x14ac2a683350dc2 0xd4c36786e30d76 0x29a41a8834f069a 0xeac1cf83a507f2) (w 0x2b42c880190016 0x13cc21486108637 0x115c2f386fd0932 0xd0c1fe85b30be2)))))) (q (q (q (q (q (w 0x7743708529015a 0xfe453480190636 0x2c1d5839f074a 0xd341d5831b046a) (w 0x2c1a8839f074a 0x6e429b40198d72 0x20ca056c5210a32 0x58c09b40198032)) (q (w 0x162421741dd8962 0xc6e2dc8880846b 0x2be05780bb0da1 0x37606e80e70da1) (w 0x2eba19ac5f7166d 0xe4a1a1c915111e 0xc121a9c2271832 0x153c3b043a5842a))) (q (q (w 0x33436682bc8757 0x15c02a817c857b 0xfe602f892c82fb 0xfd41fdc47109a1) (w 0x2741ef809287eb 0x25cc1a186d487bf 0x10a612289988687 0x170211bc2371701)) (q (w 0xfbc045442f846a 0x3014082408b893a 0x27aa0d5c0550356 0x19e439182710b16) (w 0x153457586ed0dd2 0x11f42438c7c87df 0x32219c4df09c6 0x12a2258c4910906)))) (q (q (q (w 0x15542e444a986ea 0x52419742d585aa 0x128c20b44f3859e 0x128e2768a2c882f) (w 0x9da29bc4b7004d 0x321a0f8c1f303e2 0x21420f9c4ed05f6 0x125a17dcb2d155e)) (q (w 0x10c224bc39d074e 0x35444287af13e2 0x25ec2c58a888a8f 0x153e4b285e88a93) (w 0x173622a8ab70fb5 0x199e3f785f11325 0x1f62335cb2d0fdd 0x2b8c06580d5128e))) (q (q (w 0x1f9c3ef84e90a4e 0x11541a3874d0002 0x15ac1c187550cd6 0x2c444e88c2f0932) (w 0x1f843f785f10f1a 0x23b235ac7e50cce 0x277437a46bb8f1a 0x13045b3856b1172)) (q (w 0x124c1c1876d028e 0x43f386bb08d2 0x114422a87e30e9a 0x1fbc33387e10be2) (w 0x228433586b50fca 0x1baa1c1c7ef0be2 0x3bc646466791ba 0x322221c44301ea))))) (q (q (q (q (w 0x2a9400a466b8012 0xcfa00ac597151a 0xc544c346b582ca 0x1af63f685f90d77) (w 0x1322367cbd50f7d 0x9043df46e1927a 0x1e3435e89991306 0x1fb235ec7ed0bf2)) (q (w 0x63451846e394ce 0x181c5b2864d0fca 0x253401087bf00aa 0x1f9c3ef8b970f6e) (w 0x1b4c44283fd0fba 0xe0c4b986d71292 0x1f842d285230d9e 0x25cc36a888f05aa))) (q (q (w 0x1f8c23a874d028e 0x114437185f90706 0x1fb42e686bd0eda 0x2adc3f645cd8646) (w 0x10a441745cd8b9a 0x3174268442993d2 0x1b3e07b84448d7b 0x1b8e02b80551311)) (q (w 0x220a375cbd10bdd 0xf741ec86ed9136 0x1124208843c87b3 0x17042a9835c8e17) (w 0x181c2c384e90d3e 0xe2c02a805702fa 0x252436a888f129a 0x1b4c44287b70dae)))) (q (q (q (w 0x24121aec15309a2 0x114c561438b90e2 0x17d43a38c2e8b83 0x167414684448e27) (w 0x11061bd8440851b 0xd3a103c0c3040d 0x1c2c59884eb0146 0x1c5e07a84408e2b)) (q (w 0x3c33547298822 0x1d260a88b3c8cd7 0x266a04cc07b0131 0x9161228a0b1332) (w 0x179a3b0c05908c1 0x178414b47698b72 0x2d7c11589508eeb 0x1c52115c5b30bd6))) (q (q (w 0x1e562088449005e 0x1fb23cdc16d09b9 0x1e3423484bf0f2a 0xdde07a83768f53) (w 0x17ba3d6c6e31345 0x223c4d047b3886e 0x15f438187bb90f6 0xa423dec54d0a56)) (q (w 0x8823f7c5ef0b32 0x22f2110c2a50406 0xa960ac8a0b0612 0x10c4215858d0075) (w 0xd32184c921110a 0x67c1a6c4ff13b2 0x146c28c81bf069e 0x14662a280b509da))))))) (q (q (q (q (q (q (w 0x67e1a6819f0031 0x167c0ce841f09fd 0x13c14c85e5062e 0x13b40cf81bf0a3a) (w 0x14642a280b504c6 0x13b405a819e833b 0xdec4e5434d8016 0x13b40ce834d083f)) (q (w 0x14bc29687d4833b 0x7620cec19d069b 0x267228cc2330472 0x4a2a2c30705c6) (w 0xa6218dc5730636 0x1f522f2c59f0bca 0x6fc3fac95d055e 0x9c27d48238032))) (q (q (w 0x6fc02788d49103 0x19aa0dfc0191046 0x208e2ce84250922 0x9c4408b350945) (w 0x2b3a44dc52d09da 0x7ca1e4c3cd0792 0x2f0414241f38a5a 0x2c642f743cd8506)) (q (w 0x1c7a450c5ad0b0e 0x4ea454c47d090e 0x17d45e748bd8226 0x5de29781769187) (w 0xe02035c1ff00d5 0x3ac06e41ff809e 0xe06256882081bb 0x31aa103c0c5040d)))) (q (q (q (w 0x16e463d452f82ce 0x74e2fc81d29043 0x15121ecc4bb07b1 0x17c427c4545861a) (w 0x1bb625d86ec89f3 0x27fa463c00b1455 0xda404548d182b2 0x9160b582448117)) (q (w 0x2bba0d5c0d10355 0x30434548e18d0e 0x1a2e0a68c088183 0xe6a476c53b18dd) (w 0x3542a882610a7e 0x75c55080d3019e 0x15441cd853b0a82 0x36006801883af))) (q (q (w 0x1b72130c1db1401 0xd3e1a783510ece 0xd462d7845d0b89 0x77c0f2857916d9) (w 0x3c0788c708a7f 0x1d9e16982728dbb 0xcd624584510669 0x10b247cc4ab1651)) (q (w 0x3544428af107aa 0x2466371865e87ab 0x165c1ce8a8d15fd 0xca62538328923f) (w 0xf0626f83c109c5 0xbea253c9bb0205 0x1d0a271c4c308a2 0x2a5c54c492d80b2))))) (q (q (q (q (w 0x16e408a86ea9263 0x153c4f28250822b 0xc4419f833b0406 0x16e425c85ea8407) (w 0x153e18f8b0c84a3 0xfea375c3671605 0x127424d839b1436 0x8f427943fb8a86)) (q (w 0xfdc481855689e7 0xda453045438a9a 0xafc12e8a889207 0x8cc4e689d484bb) (w 0x273249ec15301aa 0x31741fd494581aa 0x54c12e87810cca 0x1f6c3ec893d01aa))) (q (q (w 0x1fa43ee83830b9a 0x17343ed8153128a 0x276c14147818fb2 0x70a4a3c889110a) (w 0x10042304965940a 0x1d3405b876c92ef 0x17343ed8153029a 0x238205bc2b10fc6)) (q (w 0x8cc34d888f0c9e 0x1b7c36a82cd031a 0x15343e38a31135a 0x279c29183fd12e6) (w 0xac43f1861b0fca 0x1ea42e687db0706 0x1c5205bc0b70036 0x2dc3c687a9897e)))) (q (q (q (w 0xc944d640b78f7e 0x223c08285c90712 0x25cc36f86d50c7a 0x2392192c3fd02a6) (w 0x24141c4c239059a 0xc045b5832508e2 0x22c576878105fe 0x1f743f487d901aa)) (q (w 0x17343ed81530706 0x2dc3f082b10fc6 0x81c18f8b00864b 0x11d4212876d0b3a) (w 0x148c1fe835d08d2 0x9f42d487e70fbe 0xd543df832516a6 0x2dc3f083830fba))) (q (q (w 0x17343ed82b10fc6 0x1f7c29181f8864b 0x2d4c2d487e50fce 0x2dc3f083830c36) (w 0xac43f183fd064a 0x272457d40b78f7e 0xac43f180d503f3 0x19b2192c5cd0fb6)) (q (w 0x1b5c092897508e2 0x1d323c6c1530d2a 0xef2470c0b711ea 0x23841dec14d059e) (w 0x1efc1be85330fca 0x1d342e687db0706 0x2de15887e3016e 0x53416784750db5)))))) (q (q (q (q (q (w 0x1b542c489608db7 0x238660982108fcb 0x115405b48f58fb2 0x2bb4192878c92c3) (w 0x9f406a87810116 0x54c1c187dd0fd2 0x17343ed82b10fc6 0xc9447a87be864b)) (q (w 0x2da47ac7e10e9a 0x10ec15749878892 0x112447a42118422 0x153c3ec42af816e) (w 0x1efc4c387e1064a 0x2584157859b0e9a 0x126c20688da855f 0x182c3298308864b))) (q (q (w 0x33c06a86d300ae 0x1844267894f02f2 0x1db22a7c52907fa 0xd745bf8475040e) (w 0x1f6c1c187dd0f7e 0xac43f183fd0b9a 0x1f6418f87d90a52 0x1e040fc878c840f)) (q (w 0x1fa4103827d01aa 0x54c2a7849b093a 0x17343ed82b10fc6 0x1f7c3a687dd0706) (w 0x7e615787e712c2 0x2dc0fc84490fc1 0x7e65c885ee816f 0x2bda103c5fb1041)))) (q (q (q (w 0xd761fe82af88ea 0xe0e0f689790df1 0x319a2a7c55f1101 0x69c0fc45cd87c2) (w 0x7e628285090ad6 0x17ec16d84290405 0x1de106807685b7 0x302a0e2c0430389)) (q (w 0x122c3cd420d81a2 0xe9e1d387688853 0x15f42c181f70305 0x2de05b87ec8a0b) (w 0x4da1d6c3e50759 0x24c1e2840907b6 0x17603d805d0136 0x2da049c2e3016d))) (q (q (w 0xedc4c8413785ca 0xf6e05a8a6485cb 0x17aa1f2c0cd1535 0x221406045098b72) (w 0x27f441346f990f6 0x266412282e68e9b 0x1db611989048ed3 0x1e060a988df12e9)) (q (w 0x623cdc4410031 0x3a422047bf8162 0x79463082f88fb3 0x70c10f8abf03b6) (w 0x291414889651246 0x282c35a41c38622 0x29140e18269043f 0xa5a0e1c5f90622))))) (q (q (q (q (w 0x15e411486b58262 0x16645748b9507ce 0x1f223edc5030622 0x1264319843909ea) (w 0x32c2f68105156e 0xa441498965034e 0x26f410181410fb6 0xc4428187870386)) (q (w 0x4c42f641c38bf2 0x10e62fc82030622 0x10e44b2850f0b49 0x17e418882910526) (w 0xc4428786b48873 0x1f3c2fc85a50406 0x10e42cc8ae9172a 0xe9a0e1c1c30622))) (q (q (w 0x2cc00c4203896a 0xc5419c44398186 0x5bc24584de8a1f 0x78612d81e089bf) (w 0x3c607c80f10031 0x3e60218041052d 0x1d9212dc73f1209 0x17e456f46b5817e)) (q (w 0x1c2421184a28fb7 0x1dbc0ac812a8fbb 0x2d0c15a8475054e 0x2b3401883430e6a) (w 0x1d3c3fc81530752 0xf2c22a8451083a 0x108c56789570696 0x13b429888050592)))) (q (q (q (w 0x1fc456f87090f22 0x2dc0ca81870fb6 0x2018c7dd0332 0x1f740cc803108aa) (w 0x15a2018c7f70e12 0x13b425184fd06be 0x4f20d0c1a10a5a 0x31dc19743cb809e)) (q (w 0x1c2422480308e6b 0x13b463140318f82 0x1d923eec52d0f23 0x226c00b47df86fa) (w 0x13b420a85b9189a 0x13b447081bf033a 0x178c0448444882b 0x9ac20c859f0bca))) (q (q (w 0x105420f80f10032 0x22629684ed159a 0xc5c2ce84350525 0x14b427685b70706) (w 0x2b3c2af87090016 0x1b2a20ac08906c2 0xb244be832f0b16 0x1cd220fc1530fae)) (q (w 0x1cac50982c902aa 0x15ac1d7841f0fbe 0x66c0c3854b159a 0x11540ce80b70946) (w 0x13b42968361159e 0xa4a1d7c7090112 0xebc04e8097025a 0xe0c18b82010b3a)))))))) (q (q (q (q (q (q (q (w 0x10544b6851d037a 0x128c2af819b0052 0xf241b08c43159e 0x130c29684ed073a) (w 0x224004800b0646 0x4b61ee84088053 0x14b427680290559 0x84447040298112)) (q (w 0x1f24044c4ed0c36 0x78c0ce80290002 0xc4014852d06fa 0x16e42a78a428053) (w 0x2243e141bd92f2 0xa63ed80290062 0x21420f1c58b1541 0x1294284420189c6))) (q (q (w 0xab659387ca8423 0xa601483618a5a 0x2a821d7c4510f95 0x22401443dd9192) (w 0x10ec47040298062 0xa4414b859b0e72 0xc7c29885a90372 0xef4062876e8063)) (q (w 0x17e43f880290ff6 0x1fe440285310b4a 0x54c3e340898062 0xb5c3f844158592) (w 0x14c41be874f082a 0x107e05b80290ff6 0x239453882330609 0x223c4dc430582a6)))) (q (q (q (w 0x1a3408083050c6a 0xb240a9808b0736 0x1d3c3fb82d70fe2 0x11ac238837d0892) (w 0x14c404480b7083e 0x1fec2a687ff0fe6 0xc43fc88050052 0x6043548924860b)) (q (w 0x606295805706b6 0x1fac19789b90749 0x1b7c36a869b111e 0x182c2a8868907f6) (w 0x1fdc06780d30302 0x1ffc3f981530892 0x1fc405b82c90a9a 0x14c41be874f0112))) (q (q (w 0x20143fc80290ff6 0x14c458a8031060a 0xc65a9845117d6 0x4b2044cc0d18b1) (w 0xdd4376412d878a 0x2c41a743058ae6 0x104422a8441017a 0xe9601887c0869f)) (q (w 0x9ca20fc2cd0cc9 0xb242c8858907ba 0x78e0f1827287bb 0x22216dc16f05b5) (w 0xc344f940898466 0x10d6078879a861b 0xe9400580eb069d 0x10ee4818036869f))))) (q (q (q (q (w 0x1cfc2c28c5107f5 0x18f444787070dbe 0x11060a986350c72 0x1a6c33c8089065d) (w 0x4042a883fb0dbe 0x15340c082c902a6 0xcbc39f8c528113 0x2374349872707f6)) (q (w 0x54c33b89150cf2 0xef43b545098592 0xbc21a80b30a9f 0x2c8a2dbc4110892) (w 0x15342db84691352 0x1f343e187d702a6 0xef4062876a8b6f 0x1f0c2db80b70bc7))) (q (q (w 0x16de53387d70f9a 0xf62db85f10079 0xa401e834f0e95 0xb8a01ec3a50062) (w 0xb8e131897f061a 0xc362fc87a30b49 0x1daa1a7c3470f91 0x17961de85b78172)) (q (w 0x1102344cb130f86 0x15342848089135e 0x70a044c3fd0a56 0x70e3b5830d02d6) (w 0x1534005896908ea 0xc32220c74b07fa 0xc3600584410282 0x1f0c18682d30385)))) (q (q (q (w 0x2c344874b0112 0x1f243e287d1074a 0xf4137834f0fae 0xf601880290f9a) (w 0x1f340d185e30fad 0xb8c1878ada8113 0x98c00580890f86 0xc4014803d016e)) (q (w 0x223c5ad4029874a 0x1f2a01ec54d10f6 0xa601882b10052 0x2412018c4b1005d) (w 0x12f438540898542 0x223c52d41a386ea 0x10920e1c54d10f6 0x2da171c4110892))) (q (q (w 0x35451f430d818a 0x1ab41a9803686eb 0x18e41ab8889110a 0x2bb40828a750c66) (w 0x35413e87f30116 0xd7c5a7874c806f 0xd4e27684fd0946 0x15ac1d2cb390bdd)) (q (w 0x13242be82fd0932 0x19f436a87031706 0x129c21d44418052 0x191408686130dc6) (w 0x51c24e8b7d0736 0x19241ab85891576 0x223c0e1873f02fe 0x95c086c1810882)))))) (q (q (q (q (q (w 0x153429580c5016e 0x14c413e87f307fa 0x2704409802901aa 0x1534295810c8877) (w 0x35413e87f307fa 0x4aa086c02904ae 0x1074089859f054e 0xf24248820903da)) (q (w 0x9c52188810946 0x13b46268be9037a 0x6f64d985310016 0x2b342a3856b1855) (w 0x1be438042098052 0x94c57044b18e06 0x156439f818284a7 0x94c360887b111e))) (q (q (w 0x12c42c2857d042e 0x60e2a6852b0302 0x10ec238846b098e 0x440c81bd101e) (w 0x54406283fd016e 0x9f43f981411382 0x3f4409802901aa 0x40444583cc8877)) (q (w 0x9f43f9866d0cae 0x15406a808b04ae 0xd5c0e184408963 0x60401b84b108e2) (w 0x14c4281854d0a56 0xa406a8aed07fa 0x142606a8c5c8883 0x11d43b88a3b0379)))) (q (q (q (w 0x1104407850909a2 0xa413780011032 0xff421d80fd1026 0x1dc423a86bc837b) (w 0x2dc48d80c51032 0x35429883fd037a 0x2f320dec43b0052 0x203c0d3803309da)) (q (w 0x95c2208285079a 0xa406a84270a06 0x19643b8830d1026 0x2f5445d83fb08ea) (w 0x18f444486df09a2 0x6f43a483ff0c66 0x35413e87f30876 0x6f65a988130052))) (q (q (w 0x2e0c1428c1504e5 0x95c06a86830cee 0x110633283fa8877 0xe962b984c10749) (w 0x1e141d889b31731 0x127424d88ab0cda 0xf3401f887f15e2 0x2e0431883a50ca6)) (q (w 0x9f43f9850310d2 0x9bc00081530a62 0x221431a891501fa 0xc0417e8257050a) (w 0x18cc4448b8305fe 0xe9601480d515f6 0xe94284c2c915e9 0x18ec48a8699058a))))) (q (q (q (q (w 0xa406a8afb0c6a 0x11021d2c1bd02a6 0x18f436f827d0fe6 0x1a6419582ff0602) (w 0x6641a944418c76 0x15044f5885506a7 0x2d4c29880290882 0x2bec0a98635111e)) (q (w 0x24f2220c02901aa 0x1fcc1fd86650602 0x3143bf815304fa 0x246c22082cf057e) (w 0x2bec31e86df0a62 0x3541c4802901aa 0x295a1c4c1530052 0x18d431d888f0d32))) (q (q (w 0xbfc12e42cd859a 0xe261c480b684bb 0x30021fdc63d15f5 0x25d45b1846d139a) (w 0x3143c283fb0dbe 0x246c1c488690116 0x6f40a983a5016e 0x354298827d0fe6)) (q (w 0x23aa0dec2d70052 0xdbc2184389847a 0x154c3b640d981b2 0xe9611c85c914b2) (w 0x1106164825712e1 0x11c4263866d1702 0x9f43f98239074a 0xe9624d849d0592)))) (q (q (q (w 0x178e23585af0dc1 0xb24309c2571611 0x6f416b87510c8b 0x312c0ba46498052) (w 0x119c24181758e8a 0x6642098af30156 0x13f444085dd0bb2 0x1d6c27681f3189a)) (q (w 0xa413e854b0a9a 0x6f416b87510a62 0x1b2448241f397aa 0x162411c8233074a) (w 0x1cfc550858108d6 0x1b7c38681f30b92 0xa413e87f30c92 0x3143a243a587fa))) (q (q (w 0x16065a2875b077a 0xfe21d2c2c90749 0x161439586fd0462 0x14ac3c580c30166) (w 0xe942b58add0eb6 0x7cc0ba85c908e2 0x1b1c36f870d0e4e 0x1d7c29882c90c92)) (q (w 0x5d61fe82d70ea2 0x2dc5a984230b01 0x1d5c16b875102ea 0x11443ac853113ce) (w 0x17c435a417596a6 0x1d920f9cbd502ea 0x1d5c0f9800102ea 0x110a0bac53113ce))))))) (q (q (q (q (q (q (w 0xdf40ba41f3897e 0x96e35f825a82eb 0x4f20bac53102e9 0x5d43e543a582ca) (w 0x16060ba874a8887 0x1e2a257c573095d 0xd1a2ecc4f317da 0x2ad422146498a5a)) (q (w 0x5d43e144438b02 0xe8444d46599626 0x19643a5431b8636 0x14b41be465982ea) (w 0x128e46984a28d13 0x2a7a344c6890b01 0x1a36014827d0382 0x1a260ba86890f99))) (q (q (w 0x196422181750bc9 0x2a82221c6890b02 0x2e0414145818c1a 0x110c0ba87d68507) (w 0x17962f8822a8887 0x1dda221cb2d0885 0x1154221460d8926 0x1f5a0bac1750e96)) (q (w 0x2d4c35c4443975a 0x1f3232cc0b5018e 0xd3c3e187d70a9e 0x1f2c2968b53156e) (w 0x196439480c516a6 0x153e4fd84e4869f 0x1f0a1a7c34f0b51 0x2abc1a744438886)))) (q (q (q (w 0x4c006434f816e 0x13b4251400d802e 0x2fc43e440138a5a 0x2fac1d7834e802f) (w 0xb3c06287788947 0x1a2631a8a3e8cb3 0x1cf41fc814513a5 0x3141d480190ef2)) (q (w 0x14c432c80c7016a 0x20e406a880d016e 0x5d41a784510892 0x1f2c25182010052) (w 0x1f2a1fcc34f08a2 0xfe61fc8b150a62 0xfe61fc8451069d 0xb5c1a784490f91))) (q (q (w 0xfe40ba81bd0947 0x54433d872c8cb3 0x1d2233dc141028e 0x128c01480d5035e) (w 0x1cc20d7c3f902ea 0x168400581af13de 0x2dc32c834f162a 0x1684005867b0c3e)) (q (w 0x128c58a86490fae 0x19641fc834f02ea 0x2dc0628315016e 0x11ac2d78892835f) (w 0x6f40ba44a38936 0x9f43f9868a8b43 0x18ec34c87d10f86 0x41430fc63d0dbe))))) (q (q (q (q (w 0x140c44482270dc6 0xfe44e0827d0fe6 0x6bc014817501aa 0x89e32a830d0ed6) (w 0x89c324c63306e9 0x5d413e87f31346 0x1f440d787c30052 0x2ae2113c30d0ed6)) (q (w 0xdd232cc49b08da 0x2d8c33dc6df0c7a 0x1dac0458659044e 0x270401480d50f86) (w 0xfe40ba81af061a 0x89e1a784490f92 0x14c405b8353069d 0x202c1de883a86a7))) (q (q (w 0x1124345c8450eee 0x14c448d81bd06a6 0xfe41a78175044e 0x258a0d7c30d035e) (w 0x119400642278536 0x16cc2f887930ba6 0xd4e16b87c8869f 0x3f40d7826f0002)) (q (w 0x1b345d243f982ea 0x19dc48a863b0d26 0xb1c06680d104e6 0x9f43f987770c1e) (w 0x54c41f802904ae 0xfe440584511072 0x3f40d7826f0002 0x43d0828702ea)))) (q (q (q (w 0x5d407e81af04de 0x125400642878be2 0x26dc3d343f9890a 0xa1a232c057020e) (w 0x123c00642878892 0xa1c59644818902 0x12165a987d6850f 0x1c32082a31269)) (q (w 0x47c06680d1003a 0x24040838101125e 0xb4c23a86770c76 0x95c13e87f30ece) (w 0x5d40a381af0052 0x121c0138a78800f 0x19cc3ca8aa708fa 0x1044254800b12aa))) (q (q (w 0x14c43e4447d895a 0xb8a23ec47d0b56 0x17244d0835508d2 0x1ba4169854d0a56) (w 0x1d9c33c87270cea 0x6bc12b82870402 0x1f740f942e38052 0x20e43d282e3108e)) (q (w 0x112441c41f388fa 0x21120f9c1f308a2 0xb8e0f98287000e 0xa1c00384490909) (w 0xc2003c1f305c6 0xc620884490346 0x19e437487270b01 0x68e16482710cea)))))) (q (q (q (q (q (w 0x1daa0f9c4bf0f29 0x112438b80190166 0xc43b542e38822 0x1c2248b5305c6) (w 0x27200bc0170063 0x1cec31d8159136a 0x9c4118823d0cee 0xf242a581870e6a)) (q (w 0x26cc53488810026 0x54c003877704ae 0x14b46268c430592 0x2b742b583fd09da) (w 0x5d40d78287108a 0xc400b88390052 0x2444d8a688027 0xb5c18a81c104a2))) (q (q (w 0xa413e8c4d0bf2 0x14b427681af04de 0x202c00b883915ba 0x2bd2009c0310026) (w 0x24ca138c5c31192 0x4142308633007e 0x1e32171c0d100aa 0x15f426787eb07ae)) (q (w 0x2374348880b02fe 0x19fc16b888f0e0e 0x19f434086831112 0x9f43f982850f92) (w 0x20fc01481af04ae 0x20e42a6852b07fa 0x20ec1438845002e 0xf2601881750026)))) (q (q (q (w 0x15f42c282170cc5 0x223c383823b0e7e 0x153433e8681122a 0x49411d829c88fb) (w 0x1a6c33c888f15ea 0xf5c26786df0daa 0x1bec1fe821d0ae2 0x60413e87f3142a)) (q (w 0xd4c405421d8a9a 0x15f4386869b024a 0x185423e86e5043a 0x1fcc28183c9019a) (w 0x15340c0883f04fa 0x14ac1718287108a 0x20e41fe80131076 0x6bc12b8031002e))) (q (q (w 0x202a092c02902ea 0xa43e4864505ae 0xc442281af0e1a 0x7c401c4181850e) (w 0x87612b852b05c6 0x87610e82c115e9 0x1c9c39f85590071 0x87433a86790dd2)) (q (w 0x95c29582e30a9a 0x4940c085850426 0x14ac1fe883f0a06 0x20ec14388450a9a) (w 0x20e40d780290026 0x4e0188175002e 0x1cec092c5f915ad 0x4c0a981511016))))) (q (q (q (q (w 0x20e400387770f42 0x1e0188175002e 0xda009c6e30209 0x2bb412b84650962) (w 0x6f43e8401781aa 0x1b52018c00702ea 0x11c41ab89730386 0xc400b40378a56)) (q (w 0x1c0d780290a06 0x5d401b83fd0a56 0x204c3018340802f 0x9c40d782b90592) (w 0xa42a0884b0fa2 0x16bc1ea4031835e 0x27ac1ab8589006f 0x18d4319888f0f76))) (q (q (w 0x14ac2a6827d0fe6 0xe20c0c0d50202 0x18cc44482850432 0x95c002888d0202) (w 0x86c1f8825a800b 0xdbc5d882e3046a 0x30410c853916e2 0x22244428b83050a)) (q (w 0x18d4319887b111e 0x153406a827d0fe6 0x40412b84650a56 0x60416882c1000a) (w 0x35428180170062 0x2c0148175000e 0x1c2200bc54d035e 0xf8c18d403988a2)))) (q (q (q (w 0x6840ef826d12ba 0x6bc13782870012 0x109c29681c1001e 0xa413e84ed000e) (w 0x6062d080068183 0xa140d0ca630d05 0x1f3456e80c1034e 0x3540d782570302)) (q (w 0x5d400380170052 0x77e1b087cc8383 0x2bd411382d10c61 0x194c0808635122a) (w 0xcc4fd83cd1442 0x69c10c8bcd0a36 0x95c2818b83050a 0x1c06a8427035e))) (q (q (w 0x13b4298802902ea 0x87601c880c8437 0xa406a81a10435 0x77c0ba80070016) (w 0xc20d0c0170382 0x2fc442340318a76 0x77c01881a10437 0x5e00b800b0382)) (q (w 0x26a018cc370ecd 0x1ec621804d054a 0x1f0c39880c113f6 0x6f43468c4d0ed6) (w 0x109c276852d15ba 0x51c26181410016 0x5c0a88153000e 0x6f43e6404d82ea))))))))) (q (q (q (q (q (q (q (q (w 0x1360ba8007009a 0x306026821b0f99 0x17e416b83af163d 0x2cc2a787108343) (w 0x5dc4d988810696 0xe462187790e7a 0x5140a78c4d06c2 0x13b429681a1043a)) (q (w 0x504143804d0182 0x19ba01cc175002e 0xf7457a8271006e 0xec401bc27d0fe6) (w 0x26cc54f8573001a 0xa40d781450ef2 0x15340ba8007002e 0x2032026c84b0072))) (q (q (w 0x13602680c185ae 0x6bc02682c90181 0x432026c181164e 0x1f2c1fe8209098e) (w 0x6bc02687d1164e 0x153400b800702ea 0x60a026c0390a56 0x2be4086849908e2)) (q (w 0x54c0a884a30f86 0x35413e87f307fa 0x1c00b81af0052 0x165401c854d02ea) (w 0x30615687d1009a 0x302086c2d304e1 0x150c01b417785ae 0x15341648b83064e)))) (q (q (q (w 0x245457a41838a56 0xb240c181a18cfa 0x2c9c4258177101a 0x13427380c10302) (w 0x6bc00381750052 0x1daa026c039002e 0x54c0a287cb066a 0x134298801702ea)) (q (w 0x180c0058c748183 0x13429880c10f86 0x9c42d6822c82ef 0xa40bb876b05a6) (w 0x1f0c01c854d035e 0xa602685310182 0x5443b581250e61 0x1f0c01487cb028e))) (q (q (w 0x2c02685310182 0x1f5a00bc175002e 0x8040ba8007037a 0x17b2003c287002e) (w 0x11342fb85eb002a 0x16ac3e540158956 0xa62f887d6802f 0xe639889bd1851)) (q (w 0x1c2a026c0270849 0x30622680070866 0x49600384a5074d 0x15ac2408c5b1355) (w 0x2ba42f48c2f0932 0xd1c3b58747028e 0x17e43c485b315b2 0x11543a580070f0e))))) (q (q (q (q (w 0x1f2c1fe84490f92 0x154c603417592a6 0x15bc11f41778a9a 0x1a7c0bb857d0b0a) (w 0x1edc37186070cd2 0x22144a4870705aa 0x16402b8055111e 0x1b5436986d70db2)) (q (w 0x11d40a384d10d66 0xe20c0c36d07fa 0x17e43c4894915ae 0x1f5c0c0876b06da) (w 0x1d2c22487c902ea 0x254c3e5878708aa 0x1f1419180070f9e 0x261456b87308073))) (q (q (w 0x6043b585f90f12 0x11543a584490f92 0x1b5c3e283230f9e 0x254c3e581750fae) (w 0xe600387870072 0x1dac01c849915cd 0x1f240ba87d70302 0x115422487870e96)) (q (w 0x1f3c19187890f8a 0x17e44a987cb000e 0xf8c4a84039956e 0x1d2a0bac4bb1106) (w 0x18220c0c8fb16f2 0x56c18a84bf01de 0x60e52a884081df 0x31a20d7c4c107d1)))) (q (q (q (w 0x15c08141bd8982 0x77e1b683088383 0xc320f0c5b103c1 0x1f0c2de84430592) (w 0x99c1fe84cc8413 0x1dac24c8475029a 0x23ec3ce80b91662 0x1f5c01c82090f86)) (q (w 0x7c411980a68437 0x15434d8679065e 0x133c53786df00ae 0x1f1458383fd0932) (w 0x1f0c0a980070fa2 0xe4104839d0072 0x2dc06387a8814f 0x1e2410d874b014e))) (q (q (w 0x32c47440a78fae 0x27245bc81010f82 0x200210dc7c90d2a 0xb3448286df093a) (w 0xbfc0c086590c7a 0x85450887c101aa 0x86c195832f05fa 0x1d2c3b58c4b08ea)) (q (w 0x82447d80c515a6 0xe43e187d10f8a 0x1eb210ec0b70f92 0x8743eb42278f6e) (w 0xc9211dc0a70762 0x744c4423f88d6 0x24bc06980cf16fa 0x240408081071002)))))) (q (q (q (q (q (w 0x18dc13386350daa 0x1f14371401d88ea 0x1cc0ac84e484b7 0x133c1f6808d0e62) (w 0x1f443e2825b16fa 0x23602980cf0762 0x164400f887103ad 0x18dc139827708d6)) (q (w 0x1a4c4428915111e 0x197a0ebc2c90d22 0x19e413981f104b2 0x854046825b0dbe) (w 0x1f3c0eb87eb065e 0x54c00e876b000e 0xec401c87c30592 0x23606787c50fa2))) (q (q (w 0x164412c82150715 0xb1423587eb065e 0x18dc442869904e6 0x18d4319863b122a) (w 0x41a0ebc1530592 0x1ae40eb8101011a 0x743b580c30166 0x1f3c3e887c502a6)) (q (w 0x1f0c16483b1000e 0x7d4044408d8072 0x47c10a849b093a 0xcac1978a83125e) (w 0x99c34986d51202 0x22616484750c6e 0x1f0c3e887c50b6e 0x2343a583b10072)))) (q (q (q (w 0x5342db41f18f92 0x8ec046874b03e2 0x1f2401c87c30fae 0xed4090408d814e) (w 0x99c36a890109a2 0x53404480a78c6e 0x82405c876b08ea 0x1f5c3e887c511f6)) (q (w 0x2e7a044c0390f86 0x2ca407483e1096e 0x1f2422784110f3a 0x2282044c08d0112) (w 0x24d417e85230de2 0x95c54489e70c6e 0x30c3e080b70ed6 0x3dc2348ad306ce))) (q (q (w 0x2cc438587150196 0x1e2425f84eb0f2a 0x1d2c0a980070f9e 0x22401c82090f86) (w 0x21e405b41f18fae 0x1f0430f818083eb 0x60619582fd10f2 0x2dc10e821b072a)) (q (w 0x8243e487c302a6 0x26cc3b5845b0072 0x76053801c8477 0x26cc3b584750476) (w 0x1f0c0a987d10f8a 0x29e01c82090f92 0x760a984750039 0x48e09f81230279))))) (q (q (q (q (w 0xbf418f88f30f81 0x2cc35c80850246 0x1f1400e876b0186 0x21626081530fa2) (w 0xe5c3b5821b0301 0x21405b821d018a 0x54c0538b9f07a2 0xe410487c90f86)) (q (w 0x13441da821c810b 0x1f1423a801d0242 0x1f243e181530fa2 0x18d432380390412) (w 0x18da00ec63d0dbe 0x29e31a81d708e2 0x2dc062801d0ed5 0x1f3c3e887c5014e))) (q (q (w 0x8243e487c3000e 0x32c042401d8072 0x1f0c0a9801d0202 0x2243a581f10072) (w 0x41a00ec7d7011a 0x9ca042c15303ae 0xcbc10a82c5188e 0x51416240898656)) (q (w 0x31647780b6811b 0x9b20c0c191016d 0x9ec05b419184de 0x7c616c80b683af) (w 0x32205fc0bf016d 0x2d405b40c984de 0x2ee05d80b6816b 0x2da063c0c7016d)))) (q (q (q (w 0x98c05b4197832e 0x86e13782f88413 0x2da10ec26f05e5 0x66405b423b84ca) (w 0x96e13782f48333 0x2da131c279016d 0xbb405b426585de 0x9c64ca80b684db)) (q (w 0x2da055c26f0155 0x281c05b427985be 0x89611280b684f7 0x2862143c9fd016d) (w 0x230405b429d84de 0xb3652980b6855b 0x2dea16bc9ef016d 0x2e8405b42d984de))) (q (q (w 0xb8e1378ba885bf 0x2da176c26f1861 0x2eec05b42ef89f2 0x6137800085e7) (w 0x2da17ac26f151d 0x9bc47642f98a8a 0xc9613788228637 0x19aa0cfc19f016d)) (q (w 0x67405b426f84de 0xc9e35a80b6833b 0x2da057c0af016d 0xf6c05b43418e9a) (w 0x3cc07686d0816f 0xd8602c878e86a7 0xdbe24184910019 0x8ee2dd823b0b3d))))))) (q (q (q (q (q (q (w 0x1c7c03d8111073d 0x4540de813d0272 0x456005831f1796 0x21c0518b291919) (w 0x111c0c284ab0822 0x6f615f841e8147 0x1e604780790659 0x23e168818907dd)) (q (w 0x25d436f863d147d 0x223c0f1432d81aa 0xdc42141e3922a 0xdfc28b81ce8717) (w 0x23e421e8a4d154a 0xe2c2088185088e 0x8e40ec890507a2 0x8c417e85ef0faa))) (q (q (w 0x1a4c1958917042a 0x15042d6814503c6 0x20c423b85b10b5e 0x172423a884f0966) (w 0x162c3b386790e4e 0x9434741cf858e 0x223c41b81c30586 0x105c01341c38a9a)) (q (w 0x104422381eb07c2 0xb0e003881683d7 0xb24163860d1089 0xe5659688448717) (w 0x2ac21cbcab51085 0x9cc3bb867908ea 0x14cc41d854d0172 0xe5c41c884306fa)))) (q (q (q (w 0x202c05f82c904ae 0xfe460182e0873f 0x152c2d985cf0ba2 0x2e3405e86d085c3) (w 0xe9e033815f1586 0xebe11e815508fd 0x210a1d3c3a70e75 0xe7c07e8b6f072a)) (q (w 0x1c1c3c583a6873f 0x153416485c90e46 0x210c30d883b1016 0x11d405c8776874f) (w 0xe541cb8839074e 0xe5607e8b6f1086 0x2ec05780dd120d 0xe7c3fb83950412))) (q (q (w 0x17e422b8842815f 0x2be3e480af1086 0x201205dc38b1015 0x18da06ec76f05a6) (w 0x17a21c5c2d308ea 0x18742154395862e 0x15b41b888851242 0x22cc08f4371893a)) (q (w 0x4740118276872f 0x264a011c647122a 0xa62de87d50052 0x61400a812f0181) (w 0x112400b84ab0bee 0x1f54014801d0f96 0x5e15887d4802b 0x5c3e58b2d0039))))) (q (q (q (q (w 0x29443e040298faa 0xa422a874b065a 0x1e242f8822b08d2 0x543e480390f86) (w 0x1f5400b87cb003a 0x1dac24985e48053 0x1f543c4801d0052 0x2c5a014c0170f96)) (q (w 0x2c5a01cc029091e 0x1f5401c88ad0ab6 0x543e483470052 0x7400b87ca802b) (w 0x15f200ac7d5002a 0x84c415401787e2 0x136c48f8c7c803b 0x217a014c597087a))) (q (q (w 0x5201cc3d30f6a 0x2b5442140c18482 0x9062d18014825f 0xcb63dc86010029) (w 0xd1e00a800b0c01 0xe7e38f80071735 0x2f8a1d3ca0d0f05 0x25141a4874102ce)) (q (w 0x315c0a28489141a 0x24a413282b9074e 0xe9e506881684cb 0x210a132c34704ca) (w 0x99605f8265141a 0x1e5a1dac0d510fd 0xf263dc848916ae 0x1e0c244815d17c5)))) (q (q (q (w 0x1d8c43080d51926 0x28341e484530002 0x11441b28b4a8793 0x12241e488430bfa) (w 0x9961a383a704ca 0x24c413f840f1539 0x8aa1a3c27d0fe6 0x17cc58e855b17c2)) (q (w 0x17043a043658912 0x20cc0a68149109e 0x2f405c87830162 0x1ee41b28264874f) (w 0x1760af805c86cb 0xcbc118823d0e82 0xd9413989150d26 0x2c44198257074e))) (q (q (w 0x2e43c182c7017a 0x1f521b2c8ff084e 0x2c4419831f121a 0xd9605e83651006) (w 0x16cc2eb82d90ba5 0x174451985d2874f 0x18c02f88328793 0xd9442143cd802a)) (q (w 0x65400a40e581ca 0xb7e16f8014832b 0x25a20dcc1b90029 0x52c26843658296) (w 0x19c00a43d38806 0xcc619887f680cf 0xd3c0068be50439 0x2c4412881db03ca)))))) (q (q (q (q (q (w 0x16cc0038c99185e 0xb844d542518be2 0x8761918153043a 0x95c13989b706c1) (w 0x1ddc19880af0eae 0x202c10f89830e76 0x269441c83fd043a 0x14a405787570f42)) (q (w 0x15ac0f281db107a 0x16cc2f482290446 0xae424c80071932 0x17c46178b11069e) (w 0x2d7a10ec2fd03cb 0x17c43d083210912 0x1e02114c5b303ca 0x11a411488390176))) (q (q (w 0xc8c0f2832116be 0x16cc05787570f42 0x22fa05dc21d0be2 0x87605d880b0be2) (w 0x179c1a7833303c9 0x2ec4058ba7043a 0x16cc00a80070f42 0x152c4d540bb8be2)) (q (w 0x15ac24c81e5915a 0x8762f48b110902 0x20f429485b3185e 0x1ddc0a383fd000e) (w 0x2d941328839061a 0x1e8417787f70be2 0x2bc3ab80150176 0xc8421082f28453)))) (q (q (q (w 0x17c405d85a70452 0x5205dc7a10b66 0x74400a4197832e 0x6060c0801483a3) (w 0x52030c0610029 0x6ec00a42298a66 0x6660cc80148377 0x20ca144ca7b0511)) (q (w 0x5206fc0df01d2 0x6d400a40e9838e 0x71e30d8014836b 0x2ba2170c8f70029) (w 0x173a177c5f90b96 0x32241cf4331903a 0xb4c23a85c88667 0x84c5e481ac869f))) (q (q (w 0xe7e1c586d486c3 0x25620e6c1cd0029 0x1d621eac475028e 0x521ebcc4b187a) (w 0x521edc2090f62 0xf7600c81b7836e 0xfa63c181450ec5 0x239a1fcc18104e1)) (q (w 0x12ec00644178b66 0x28a42ea441f896a 0x72e0e580148867 0x492221c00717f1) (w 0x12f459541258bee 0xd4e07b8352889f 0x198223bc007160d 0x1c64c44838a4a))))) (q (q (q (q (w 0xc6e2a0831a890b 0x1b72247c0070bcd 0x14f45d144198832 0x125629388968923) (w 0x67a056c0070159 0x7a429f419f8016 0x78e16481e283d3 0x1da2252c52b17e9)) (q (w 0x100c1c444a982ca 0x7de0fb876c8713 0x52123c2470029 0x64c00a42498492) (w 0x93612680148327 0x52121c2430029 0x18c00a406580ca 0x17e02f801480c7))) (q (q (w 0x520d8c1b10029 0x66c00a41b38366 0x560e480148337 0x29a002c0cd0009) (w 0x12fc53540a78592 0x100e0cc84fe8393 0xd92258c1b90a39 0xa5a1b2c2d308ea)) (q (w 0x104400844b58372 0x7045b84011888e 0x9d201fc03f06da 0xea00fc103003e) (w 0x6e446a403b893e 0x1d8c1f4882c8383 0x1c42e44b78592 0x2c4c40844bb90ca)))) (q (q (q (w 0x2e92266c0070eba 0x6e44fc44e59276 0x1446208851089f3 0x14c5eb824d0139) (w 0x18ec08081030282 0x95c06a82750cee 0x25b402787188a2f 0x200a183c4b1060e)) (q (w 0xe7428dc3070a2e 0x121c288884311b2 0xd2c61d84530ec6 0x13fc0cc81870abe) (w 0x148c27684fb0ab6 0x8d2296c45106be 0x1c9c0818aa1070a 0x19dc33c88850c76))) (q (q (w 0x1d8c06a828b0cde 0x6fa298c86d0592 0x6fe258896d001e 0x14b416185311006) (w 0x156c0c3819b0332 0x13b427d84ff0a96 0x14444218523073a 0x1144229848706be)) (q (w 0x2422161c4511882 0x5a227dc74117ae 0x5a2296c487078a 0x32c33845318786) (w 0x135458288c70ad6 0xc2c29883cf09ae 0xdb43dc84c3116e 0x179a299c32310c2)))))))) (q (q (q (q (q (q (w 0xf3c51484d709aa 0x1a9c299855f032a 0x21841b6839d09f6 0x121c29683ce89af) (w 0xf1426b452d86be 0xb0c1d0852d17ba 0x144442184530ec6 0x14c4228848706be)) (q (w 0x91404c43c5890e 0x8cc150885689af 0xcbc19580d30472 0x1e0c3db8101023a) (w 0x18ec480869307d2 0x19dc48a8073110a 0x82c13b87410cde 0xdb43b1883110ca))) (q (q (w 0x2d541a4406980d2 0x1a208ec74109f6 0x1a60c381990592 0x1edc08083750075) (w 0x1a5444289211392 0x200a01dc36d0d22 0x166c06580d50526 0x19c411a857a8693)) (q (w 0x18d4319888f110a 0xcac17e8349147e 0x64019803b065e 0x139c1b68831016a) (w 0xadc611403b859e 0x200c0b38317026a 0xbd412d89d7014a 0x1e0c167803b0192)))) (q (q (q (w 0x1d04039807507d2 0x28a42cd802b0416 0x1ee416180690a02 0x21841b684530ec6) (w 0xd7c28888171086 0x114443683c5090e 0x1a6c31680788057 0x8f423086b10196)) (q (w 0x1d045eb84fb029e 0xfb426c84d517ba 0xf3c488802a8077 0xdb41e288170076) (w 0x210c229876310c2 0xb0c243835f0a22 0xb7a015c3a108a2 0xa6c14f82f70ece))) (q (q (w 0x8cc1c7880303b2 0x252448b832b0472 0x1c6c390869b0cf2 0x1e0c16788650e4e) (w 0x200a01dc86d102e 0xbfc39f82f705be 0x1a643688170536 0x1a842be86ab180d)) (q (w 0x24143318b8907e2 0xcac11c823300d2 0x20c443284f1122e 0x21b440b8783059e) (w 0x5e2b6801680d3 0x5c4d186e3020d 0x272403ac7070f6e 0x1a4434a8697110a))))) (q (q (q (q (w 0xdb4418886500d2 0xb3c01d85c908de 0xee43688170f06 0x16bc034caa10619) (w 0x126406588d080f3 0x2a7427d80a59006 0x22144a48af110de 0x103403c871b0e42)) (q (w 0xdb422987630f72 0x1e622885111086 0x1c8c31e888500e9 0x301a03ac7270e36) (w 0x18644d186a507e2 0x15602b80550dc6 0x32623c8b230619 0x130c02a839107e2))) (q (q (w 0x76608d883110ca 0x219426180170191 0x762064c11b1062 0x1c1444289490f6e) (w 0x1d4064c0c90e02 0x13c4261803b00f2 0x114c3b1883110ca 0x205c288884306da)) (q (w 0x32201dc45110da 0x1264468407586da 0x32c06a88030612 0x5c33686570206) (w 0x252438387b700aa 0x1c84391863d110a 0x219403a87270e36 0x1d61b688310f72)))) (q (q (q (w 0x2bc443780a51539 0x1a203cc36d0f72 0x103403c86c1111e 0x53c3a080750b5e) (w 0x157c436803b07d2 0xec4015854b0ab6 0x114c3b182c309e2 0x114440b884310c2)) (q (w 0xf14243835f0a22 0x6dc5e582968057 0x13b41ce81be8077 0x275c3b14069869a) (w 0x200a03ac86d0592 0x156c0cd807500d2 0xd34440840309fe 0x14442768843073a))) (q (q (w 0x114c01583a1090e 0x146a034c35f08a2 0x156c1a5855f030e 0x220461d840309fe) (w 0xe740348817069a 0xd7c28888430f72 0x11442298763090e 0x1a601584ed0742)) (q (w 0x145c40b82c9006d 0x303a01bc84310ca 0x1140258817012a 0x200c258830712da) (w 0x157c0c3886d006e 0x13fc2a5855b0696 0xd344408c3b0806 0x1ee41af83b1073a)))))) (q (q (q (q (q (w 0xde0a084ed0742 0x12e05984d70031 0x1d8c015803700d1 0x121c1af85110986) (w 0x13f2015c45108a6 0x6201bc4ed069a 0x1d65c6810901ce 0x18c4160825904e5)) (q (w 0x10442e68ad0812b 0x176c0ca8a72814b 0x30c38a40c98ab6 0x66e3d284bf01cf) (w 0x213a0dfc22913cd 0x3ac052419b8336 0x3ae1a68790814b 0x1d20ecc02f05e9))) (q (q (w 0x6cc0744075817a 0xa7e2088ac08537 0x38c26981b711a9 0x244c0c58346856f) (w 0x221449083ef011e 0xb2433789711112 0x71c17d88470a12 0x203400388491096)) (q (w 0xadc3fc82571626 0x42403084d2856f 0xbde114837c8587 0xada070c0e10585) (w 0x38605f80e10282 0x9a414b81b103d9 0xf720d8c799062e 0xade46b88d504d6)))) (q (q (q (w 0x386427845501c1 0x1fd2161c6310605 0xc5c0fa43038372 0x1e940cb81811786) (w 0x9c41128278832f 0x31c3d281971786 0x6c42108754832f 0x324c06582fb0be2)) (q (w 0x1d643d280c30ef2 0x1c42485bd01c2 0x2f0c15b4197832e 0x17c5494197832e) (w 0x896124807103eb 0x56405988d10032 0xa441108014860f 0xd260c981ca868f))) (q (q (w 0x7421a5c37f14d5 0x6cc02181ed0302 0x6ce22383048087 0x16ec2ba824703d9) (w 0xc162f585ed067a 0x10c21afc24d067d 0x3201fca5f007e 0x8b21bec4af0422)) (q (w 0x521c7c4f90b32 0x19400c40438086 0x17c074406580c2 0x9b41fc43c5836e) (w 0x386070883887bb 0x9ec1ee82df0791 0xc7c07b8c2484f7 0x16cc13d43c9897e))))) (q (q (q (w 0x314c1cd427b8016 0x2a34551843c87bb 0xfe62f585ed0b2e 0xf9221ec31b10d1) (w 0x1f400643e5858a 0x1f604c809b00e6 0x26620384050019 0x2b145b5409b80fa)) (q (w 0xc5425f83f8880b 0xcf42dd82e087f3 0x18c00c42e18bd6 0xe441728226880f) (w 0xdb41fe8371172e 0x69c0744227910a 0xbf418c86e50492 0x88407442e58016))) (w 0x9340e5428f851e 0x80c20b800c88f3 0x80e00585f50e26 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537709519003701),(2,2150187975286545047489690795712531),(3,2040039),(5,163),(6,14631420108),(8,1035951623783325830),(9,119996218070688392208891922),(10,127555161342116),(11,1657384043480408143),(12,9798992004),(14,911232072313289886909969596463),(15,93097618525725993520513029),(17,126032730542822310992363525),(19,125908712800453),(20,5192918373956085552022920720220375),(21,125909182652621),(23,120960776290437),(24,37780887443024900887068680),(27,129757876101284),(28,13577299091390221377581),(29,1116997173474549892),(30,15385147564608570490916),(31,6937277359283837889619381308301334),(33,70124560519167617329586228),(36,6494006103054195196039),(37,4462645154196358473610754666889348),(38,8449599697538260811982),(40,126457663250599),(42,446468079780833628190529422256142326841353),(46,8264934064328472141959),(47,9731907719),(48,10268778631),(49,9731907717),(50,10268852361),(51,10268844169),(52,1031448024290271264),(53,1207024624592855044),(58,972878135564640392),(59,130302598029444),(60,6937198154697960007753085873700889),(62,539804727765020336780639010951),(65,1040455773099253903),(66,170158797820741757707687475590031625887752),(67,139103322169477),(68,435612607086797223265232412330160902545440),(69,436896997912608790),(70,96725429056282854917644313),(71,563006585048571949),(73,869298643609600052),(74,118788325534494952593408044),(76,123709689569425),(77,557138910629564697202163515527),(80,1932092072588951571),(81,139103322169506),(82,8486475169636157939865),(83,46691668915620048241965111134101348377),(85,100067571884085),(86,8781690635959162945719),(87,14362550358),(90,1204276),(91,138547458703412),(93,139104932773974),(95,1253428),(96,12953460911),(98,139103321694260),(99,1089588),(100,5132024103121443125869674379886749),(107,14647106643980540108804),(108,1540282755446136839),(110,9297978754047796494389),(111,1117010915356762244),(112,123159664861280),(114,1139547055435472961),(115,1121518367435669661),(116,96768164659336),(117,15504023685),(119,118210453282963),(120,118209782145156),(124,104465886683271),(134,4612235516959246426141),(138,614087780911355072957828440196),(142,74958713946813085698719769),(145,999903581418209422),(146,16711950555),(150,131406673617037),(151,12618689956779578343446),(155,139101174472756),(171,88520953921552),(180,123709823779009),(186,9445872495206701088975),(187,99143871261569239900356678),(188,423386195876323335),(189,139104194404535),(190,8376892688969767052951997208797193),(191,1711436585126076507),(192,11611185204),(193,911217564502343106026879180822),(194,15101255830),(198,1315079681447600132),(199,1315106069726666756),(200,837769598262722613),(201,11611185285),(202,15369347237),(203,76473745578080930944966721),(204,15369281588),(205,123159732002912),(206,127008962437172),(207,8560320698770512724020),(208,170978085101621),(209,309517654655852330344134361124),(210,3837283093786831036424),(213,3800277004653611393031),(214,1324087980348203017),(215,1126013719048093846),(216,100616857993366),(217,1153048513301110991),(218,15503581351),(219,12282290311),(220,15503646887),(221,15503515783),(222,15089999660526313381934),(223,16711983319),(224,15503646870),(225,69288544843963920460381197706117611549),(226,1035927981531652233),(227,16711983320),(228,14430027926),(229,1044931881714614408),(230,127554490237064),(231,614056042955797040141665804313),(232,127555161325704),(233,1121518365959446678),(234,15089724909611687182352),(235,103366039732276),(236,66498890018086140991692853),(238,1013423726082072711),(239,124832438029156795909070902),(240,126035128822244115048996883),(241,1878069771338522677),(242,5132066190358415567564068918788128),(243,436899743537504278),(244,9224407986828687663287),(245,1139536614907371670),(246,102266259734690),(248,106115557187636),(249,136903963369634),(250,792721505079361671),(251,2211045117290069552543044051877937),(252,7261652340915469336238160289218630),(253,15385147558008279416877),(254,8117414157133615939717),(255,126458401448087),(256,138555176222816),(257,9335088455119839699132),(259,123709756547255),(260,12282388532),(261,468412848515784721),(262,153935319080967),(264,140752589643966),(265,1657381842846081063),(269,9298010295745312423989),(270,42540427933792314681414532177884479520),(271,9445602264933461147793),(272,105016045478050),(274,779210707002597511),(275,37729248601662889456951356275126534067385367281689),(276,16712016101),(277,1153060607727730850),(278,16779059393),(282,1540298698364862486),(283,122105418783589787157012497),(285,124258908332084),(287,4612122917624860950560),(288,140754200338648),(289,11879702673),(290,66498041319243261519470732),(291,12953460909),(292,11879686289),(294,12953460881),(295,5756059726129482072092),(296,9335174023511216209973),(297,56826646987983072070371289755791048708),(301,1135012671898484789),(302,4611978784842451255318),(303,139101174423712),(304,1135012671898640540),(305,12684927028),(306,1139536065151549495),(307,1927609366165815349),(310,139100905906228),(311,85772108619829),(312,103366375276596),(316,1139514621251829812),(317,140754468397108),(320,548888),(321,1000349247404609903721661693974),(323,124807187562548),(324,13245041498340280549398),(325,1387141674270367780),(326,8191322751510859112615),(327,57733181580107307937882248),(333,792729752691605639),(334,1135011021691519029),(335,1035946675980648582),(337,155039394127890),(338,58337201673477412225163406),(340,8191210156572640805006),(342,139102986444852),(343,12987070831176628543513),(344,2040033),(345,105015844151461),(346,124258908332187),(347,12282151044),(349,13577290084189959757871),(350,3568500365629460897857599763771208290642616326),(353,3910998008641085620268),(354,11807303351597028188192),(358,1139542110049198132),(362,1711436584051908637),(363,1153027618351751220),(364,864795044049289269),(365,1013416031312691357),(366,9445872482560169492625),(367,125906699345972),(368,77379443679004188527050912),(369,7084410015748688412725),(370,93698798415039980697477173),(371,6494042131851214160008),(374,9334737104521325355032),(375,9187478453940257046688),(377,77380587633858429014261812),(378,702645114888028213),(379,16711983257),(380,8449478085502699847732),(381,136903694188640),(385,127008962560183),(386,633895123771421113504536740000),(387,67102135226612358256402564),(388,1022627332334852472087108960310),(389,106115691282594),(390,1286196),(395,105015642783906),(396,12819202210),(397,1711473419906539573),(402,65289558307064139807252533),(403,138546787024920),(404,1153045214363582624),(406,139104865755329),(408,77380587633862830148223186),(409,69219305189674169667272806),(410,16711950493),(416,8560320693825529217076),(417,37782510945671615986565152),(418,218259904036963),(419,70124671231164953828556962),(420,8560081978854546145413),(421,8486502191234995634310),(422,15638257893),(423,14020088505352818434077),(424,1711436584253612092),(425,100615448461398),(430,1585335794820947993),(431,1153027620230922385),(432,500913258488159020521642916801048870182921),(434,37782916796570230849773585),(439,14832746653),(440,15237479035876695269455),(441,3837386685925652897799),(442,10330568530182749265945),(443,999917328870793351),(446,1153048513301020862),(447,126457663250566),(448,15101255863),(449,8338874177855457427618),(452,436900845264011281),(453,1878069770600226845),(454,9445872513895646904477),(455,127008694083767),(457,1540282755446136851),(458,9445858996500299088034),(459,13023815680192158081050),(461,15053020595190753755202),(463,1589839394448515101),(465,84931097580054907558871062),(466,8191223667918795579534),(467,633901773158698497433935249461),(468,35738154639377),(469,3837377684775390257222),(470,15436669071),(471,4058752123908024418321),(474,3468379737511575158809),(476,13577299091389214728261),(478,563005485268607005),(480,9445746397715736666272),(482,824255499839086727),(484,17181630647),(485,8191250689517230866567),(486,136349240926345),(489,1585320401322614801),(490,37783433305404295186980889),(491,1008892088639037473),(492,1153040266292764879),(493,118209782014004),(494,262470492037476332793661702193),(495,7637744768020833730696),(496,972895731106570390),(498,16071280967543222255063592164954876442974949166095127734837252),(500,1116978479695929377),(503,4612149944718371233828),(506,1585335794821341216),(508,1153047962941317313),(509,1950111969327652886),(513,1044961022799544372),(514,7261412156064148412021915855044654),(515,80274080735366),(522,37782658542159796791320601),(524,8486502191234995904659),(525,108211479504873220928684119),(527,14967038156),(532,8302034751047790207121),(535,940937797626638517488289628182),(537,76473265985273360310304932),(538,69823436044574058253271172),(540,1286278),(541,1059714456471250064457429590041),(542,1711506409751666741),(544,4611978786491718869024),(545,141303955112000),(551,118761685901447),(555,17181909145),(560,31435023104301719850500104),(561,139102919516317),(562,3726481021159518445573),(571,136904097587406),(572,8560158536199786602632),(573,307041169708493860410606764060),(574,1000349550337225756706098249781),(575,33249297399054536035139616),(576,16980353230),(577,1612345298226176079),(578,139104932577454),(582,77380587539285585618550941),(583,1153058960272244942),(584,4095636594410358423596),(586,4058747622509366665298),(587,1135030266232430748),(591,89168609670515348253851654),(592,1576312102623821902),(593,4612172460519565484112),(594,4612140935872332218436),(595,180871340670984),(596,544751954929962656136533475464),(599,1153048513301045438),(600,1044962122311188663),(602,127006345191574),(603,614065413200886770986723483670),(605,876646),(613,1010265461440143036156815343645),(614,136896043286552),(623,9445746397715736567965),(625,16711950460),(626,1000287590675154025591632969760),(629,136904097587350),(631,15436906723),(633,1441220604597608465),(634,15237479035876493942822),(636,127006546518194),(637,12102181084232870838297),(642,7464199112992829002551229451452432),(644,1387177409069375541),(645,13208364209916567281702),(647,140750441906352),(650,118761685926038),(652,3911002512240713056305),(663,1013423728363749521),(666,702640713217089569),(667,1031446924644434117),(675,1022608598670675382811293573145),(676,309517653216830649460676886550),(680,15089828501747556081668),(683,13134644787616005505101),(684,114861087508177387602190381),(686,122113314174702019548717088),(689,138554371768524),(690,138554371768492),(691,130307430383788),(692,138554371571884),(696,1648378493358686254),(699,1117024113858805935),(700,131407076245678),(713,1878068121400131634),(730,16644251799),(739,126035128849273411609174061),(748,563005483120828433),(751,1315106069726666765),(753,4612122919274396909628),(754,1139547609822363810),(773,1769950938648330244),(775,29318849450111458238210070),(776,3800466180030907809814),(777,238048294395957),(778,1823994134176776196),(779,2213848007115335213078),(784,226501543010326),(785,1445714860993806384),(786,193528878342176),(788,15973728443),(789,3318029),(791,1751958533056086060),(795,1878069770264739893),(797,3514649),(798,3547417),(799,67707446749699107198189704),(801,3318043),(802,1950127362490687541),(804,15200508965642070892569),(805,3547421),(807,3252517),(808,3350821),(810,3252519),(812,3579078225696647258134),(813,14352044320389790793794),(814,32040076422541273222185026),(815,1783483730447679532),(817,1819512527466643500),(818,1842030525603495980),(819,2924897),(822,14942340130748496445506),(824,124825649627337670324174870),(828,3547445),(829,13023793164944343801881),(834,3547447),(835,208915598762076),(836,1873533181060390934),(837,76170739314895133405356118),(845,3547457),(846,3252549),(849,3318111),(854,3481929),(855,3514697),(857,3837359667077674434568),(859,1589839394113028149),(861,140750441906333),(862,3579082725447983898646),(863,1711436586065240109),(866,3514711),(871,999917328870719671),(877,4612122911576070422557),(881,1787965337627672585),(882,1396149973036736550),(883,3449189),(884,3481957),(885,1040455772629418055),(887,37783433363963737478234150),(889,3481959),(899,3481969),(903,139103120662711),(906,1121518367435669636),(910,3800466180031243804754),(911,136354073264332),(914,32040039506532928642973762),(919,140754468454511),(921,7084252354570109820981),(932,1261061223655587857),(937,136903627759766),(938,140754468700333),(944,31435023104301719850500113),(947,1387177408264028189),(954,1157547712062996630),(965,1657393389127606289),(970,1121518367771648162),(975,563000535318634528),(979,1387164214124494853),(981,1139537714419056815),(983,15237433991081509568537),(985,9224444012877531635902),(989,126035128867289459990233148),(990,4612181469917105127484),(991,10268754052),(995,4612140935322240778272),(1001,1657385142991847469),(1004,8523368657784918974599),(1010,1589839394113216572),(1015,1071978769857044646),(1017,1491011),(1028,14905446628855839596588),(1034,1071980421272051902),(1042,1130534910794539170),(1044,77380513720764852942020770),(1046,2213857015963857395734),(1047,77378373745326065200660625),(1049,136349240836228),(1062,202317321011297),(1075,29319661129369800717606937),(1077,1477237858623922246),(1079,1540287703718486098),(1081,1153027620096721041),(1082,76473782579684604398510133),(1083,28412966764657727915630614),(1085,3416421),(1086,16711950551),(1088,8707908163813708087502),(1090,3383639),(1091,463924094242054211),(1092,3383607),(1094,2287643992258695602198),(1095,3416445),(1096,563003284903133216),(1098,131401304367238),(1100,1261055728110796825),(1102,3210102802479961022486),(1103,423386195876323347),(1105,3210012724991399206937),(1106,140754468831452),(1107,1761433),(1108,136354543149262),(1109,1387154319325175837),(1110,139104932954332),(1111,972883632652992648),(1112,1153027620231053345),(1114,139102986444988),(1115,136350247157824),(1116,1612349146651205719),(1117,141303955292224),(1118,8191210155471317213326),(1119,140754468593857),(1121,139102114029751),(1122,123709823844545),(1125,1855536379099480096),(1126,436900845264027665),(1127,17247993920),(1131,12282380438),(1134,3514721),(1137,1013428677844287638),(1138,2398346971950310694934),(1144,272378244514514778272773226518),(1148,1013428677844287623),(1150,3023207),(1152,3514653),(1154,262470492037476332793191841836),(1157,140750441808025),(1159,123708011364494),(1160,139104060448988),(1161,1612345298226176038),(1162,3416373),(1163,11806479192864883712025),(1164,262463237744553761984097697801),(1165,16980582632),(1166,106115154460822),(1168,3383655),(1171,9335052421375286984858),(1172,16980385980),(1173,1153045214162190489),(1174,1134986279256268809),(1179,1391681012522254396),(1180,4612235508163488948260),(1183,3121495),(1184,28412966863738020437475350),(1185,2398346974700297912352),(1187,15237402456538739040278),(1188,3449161),(1189,31435650401713008196976648),(1190,31435650392705809076453384),(1191,31435650401713008331194376),(1193,16711950529),(1196,37783433305410893599178784),(1197,8486502177489288429718),(1199,11990861078954968186946),(1203,57430728741723228793978967),(1204,37782916796576829731733536),(1205,257522661221262924919569956886),(1206,117661570228358),(1207,37782510945682611572744224),(1208,2398355985748044693536),(1209,193520556802080),(1210,1585320401322909721),(1211,31434653998279611327324168),(1212,138000387637410),(1213,37783433354935644885319712),(1216,1441249191900184608),(1217,1153027619291414685),(1220,1787965337157812228),(1221,1076464776828543126),(1222,1585320401322582033),(1223,999901932352151702),(1225,17181909207),(1227,31435871731111196889497625),(1228,869298643609600157),(1231,1477237858892300356),(1233,14610298737421724516418),(1235,228704928890912),(1237,33249445004549917436936224),(1238,32644834489262066062721056),(1240,31435650401713008331489312),(1241,1794205),(1244,1711436585125814331),(1247,9335097462319832473764),(1248,864776896871931929),(1249,684615317376630808),(1251,16980582553),(1256,140754468847806),(1259,3210003715043231006745),(1263,75864707303736154859733024),(1265,137454927200439),(1269,1711436586065633340),(1270,31435650401707508222795784),(1274,886468435123296013548869959702),(1275,1261023840260243473),(1276,106115154460838),(1277,1044962122310688903),(1281,140754267127919),(1284,999899734335553686),(1286,16980582625),(1291,1139516821281816738),(1295,8377269058707474375088808988762134),(1297,11438134369258574372886),(1298,12282380441),(1299,8560329705974331129990),(1303,1022615852926019911180568018966),(1306,136354408882380),(1307,131407076188334),(1308,16980304065),(1309,88514981232656),(1311,1261043631738003478),(1312,1153060609472446652),(1316,11806479192865823432736),(1317,1711436584052031547),(1318,136353871487108),(1319,59489890207579535826670932935758250000),(1331,16711868609),(1333,122060220711062),(1334,194065949990920),(1335,3579091732647238639624),(1336,2398355985746635202582),(1343,13577366645385034596400),(1344,123159329734855),(1352,8191250689517230932103),(1354,1585389670891126816),(1355,11437445232199360462895),(1358,1540287703248683030),(1364,193520556818524),(1366,1585335794820972573),(1369,940942028866989159238418833461),(1371,16711876801),(1374,1540298698834763798),(1377,118757524643975),(1378,196819494387791),(1379,33249297399069380650074144),(1380,1153058958460068023),(1381,9335178527112722612397),(1384,118761685827734),(1388,16980123805),(1393,272378244514564324466885181462),(1394,140744938217535),(1395,1153043563350868125),(1396,1126036810940031166),(1397,1603340847884836900),(1398,4612122917624860639254),(1401,1126026915805282482),(1402,169328817659957),(1405,1261061226339966998),(1406,11806353092076257116189),(1410,140753462108350),(1412,238048294379570),(1413,4848065414793214095374973951721618),(1415,4501446951832616607794),(1417,16711688345),(1418,16712007873),(1421,12282380454),(1424,16644825292),(1425,14020088505352482988085),(1426,120411020517526),(1428,999917878962176135),(1430,16980582616),(1431,1135007721545826428),(1433,1040453574143393927),(1437,138553766576195),(1439,11806208975238779346969),(1443,140751515803838),(1444,137454457438383),(1446,16040902799),(1452,1914090322020401200),(1454,15237433991081979469849),(1456,8486204919017993150497),(1457,1585320400316006429),(1459,139104932970718),(1460,9445872498501275271196),(1461,37782953658532082238308398),(1462,9224444015624163000482),(1463,14563328024),(1467,262470492037476332790507159556),(1468,10330613578273650876441),(1470,119687567288493311217205314),(1472,14905446628856175190060),(1473,11437373172956055117849),(1474,2535563670948496279326199803977774),(1475,1071984270166999175),(1476,33551491928950896100589612),(1477,5756068777312087449624),(1479,126454038601752),(1480,1130507972356915350),(1482,1126036812013772990),(1483,1477237308465479748),(1486,1040435979809603719),(1490,122113314174702019414515744),(1499,13208945174268498190406),(1507,549700692219197857197966205078),(1509,136351724003460),(1513,139104932823228),(1515,136349105725449),(1516,122113314174702019078783005),(1517,136349710737540),(1518,1117016417277452433),(1519,111527465611576749402406934),(1520,136354543165644),(1523,7121298999746992775313),(1531,3800466176182080241686),(1533,13208337187768711438383),(1535,137455665160287),(1537,16778911919),(1539,99143871166988698312605766),(1544,9224407986827613700246),(1547,421967749017635955110772473907013205827606),(1548,89162190343223924555874370),(1549,139104865411168),(1551,1481744757793030224),(1555,2515281262251871046538346673750044),(1559,140754468593854),(1561,131407076245671),(1562,126456722956352),(1564,16644866153),(1568,16644882537),(1570,7159948112750666827515162131636233),(1572,141574580437472461531079393264546506604569),(1578,11990861065210066034732),(1586,71115847932763770206471923401461334045),(1590,209464146591841),(1599,37782510923150869070585881),(1600,1044962122311327951),(1602,139104060407996),(1605,1010196854899879905402200621122),(1607,4612240021110173220910),(1608,61146678563865985865969347980081709100),(1609,31133049881308641494245398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102220bc24d17cd 0x2741ef820f0786 0x3843ac43c380e2 0x13e42cd84b081c3) (w 0x10240278a268813 0x166c0dc8311052e 0x15d45c3440989f2 0x12c60dc8b1a890f)) (q (w 0x8b448588290609 0x134e2fd84b3062a 0xc8403f8243045d 0x2db203fc575036a) (w 0x6d60ed831d1316 0xa4c2f78a370519 0x2442146c1b5052e 0xdc4613431d8ab6))) (q (q (w 0x292a26ac88510de 0xf9457d44d78582 0xf960a98257152e 0x136620883770871) (w 0x292203c05f080d 0x48c13740a58896 0x6403981f48a03 0x14460ac80c3001a)) (q (w 0x11e02380410c7d 0xf2e1d683cb06fd 0x249c006855b1101 0x16cc2408af30156) (w 0x9ac00c451789da 0x3c4222829906f6 0x1f1c3ad437b8372 0x28fa222c7590eca)))) (q (q (q (w 0x3c08c42bd857a 0xeb40ff837f027e 0x28e00580a2827f 0x1cca0ffc5fb09bd) (w 0x158451a437f8592 0x6e42428c85051a 0x6c40ed85b3052e 0x2c0d882f10016)) (q (w 0x2c25f85e4851b 0x19e4162448588d2 0x32438f42c58d36 0x16cc25f84631692) (w 0x32600584ed1902 0x1d045eb83ff14dd 0x1d04118851087ff 0x48a1d7c3af08fe))) (q (q (w 0xeb400783af05fa 0x30c5268a6b0696 0x21842b684bf1366 0xf4405c876302a6) (w 0x12fc5998438801f 0x3e208800f075f 0x148c61c80c91881 0x16f4234847b001e)) (q (w 0x3e41888650236 0xd342768c810a2d 0x118e26c800c8193 0x3c1d88a351366) (w 0x7d415982e4801f 0xd2c608898f00be 0x30c0068a4d00e6 0x200c25f84d902b2))))) (q (q (q (q (w 0x15840d842b38b66 0x2c2d9832b10ea 0xb9417e828c85cb 0x1d8c0a980c301e2) (w 0x28d4231428d8172 0x1a1434d82b3051a 0xffc1fe84cf0dbe 0xa3605c876302a6)) (q (w 0x10d2159c411075d 0x166c1358521086e 0xdec07885dd0532 0xacc14642e58372) (w 0x11a4007845b08ba 0xbfc1f2400f890a 0xdee1fe89b0851b 0x119406680d10c29))) (q (q (w 0xb1c12b860f09ca 0x159c64240d1829a 0x4fc0ed82d90742 0xf8c18f857903d2) (w 0xd221d7c5b313c6 0x144c1c180630492 0x6e403f82e50a1a 0x1b3c18f89e3075e)) (q (w 0xc8c42c80d11006 0x1d042d9883110ca 0x12fc11582c70752 0x2cfa1a4c00b0f06) (w 0x1a1431e8679051a 0x29bc36f80570d36 0xa360a682c7099e 0xd2a1c1c0cb0c1d)))) (q (q (q (w 0x1c941e8838304de 0x20c44328861051a 0x2dbc3c183fd097e 0x3242258803084e) (w 0x109c5b78349097e 0x2a0404b40c98822 0x2464283a100ee 0xb64121813f080e)) (q (w 0x15e40f484190696 0xf8c18f80f7075a 0xb9209fc5b313c6 0x1b3c18f813f01d6) (w 0x12fc11583490192 0x109c5b783a90e82 0x1e0c16384c30646 0x642064c00b0822))) (q (q (w 0x17842cf82a7014a 0xf1c19884ef190a 0x6438f80270fb2 0x2c4592843f07c2) (w 0x109401785b301be 0xbd428a40278822 0x1044064802f004e 0x11a43c1847308da)) (q (w 0x55c0844027801e 0xe9c2b082e2814b 0x17945e985f1083e 0x11a40058007115a) (w 0x3e013800f0646 0x9e17a826f053d 0x48a064c0b90ec5 0x10e206fcb4d097e)))))) (q (q (q (q (q (w 0x12fc2f680df01ea 0x3d617e897081bf 0x200c12b82b301be 0x3240a982c90792) (w 0x21b423a87830c0a 0x3e00784c30646 0x32607887751325 0x37e234800b03e5)) (q (w 0x3a078c2290b49 0x2e43ae400f81be 0x12f429b41098efa 0x112401780268247) (w 0x66a013c0070822 0xbe0058795095a 0x136c1ec8029091d 0xa62fb81250956))) (q (q (w 0xbe0078469005d 0x101c00c802d0785 0x56409581f50222 0xb6038824905e2) (w 0xa622680070051 0x229c0178469004d 0x111c47c8438805f 0x3c42780718822)) (q (w 0x1b400c4125805e 0x101c0b683df0136 0x274039800c80db 0x101c0b68bdd00da) (w 0x1b61c08802801b 0x104422381d90309 0x494007884f08d2 0xb9a007c8a7005e)))) (q (q (q (w 0x30cc2f4402f8486 0x26e14982970b32 0x37c0078a39102d 0x2b62b580ac813b) (w 0x4963a08bd713d9 0x21b423a80c30f05 0x4ae06f884f013a 0x293400c8a9114d5)) (q (w 0x12fc18a80ef02b6 0x11d43c1812b01df 0x205c427809d10da 0x231204ec0df001e) (w 0x3c40b8469088e 0x2c16d400f813a 0x3c234802881bf 0x2e43c1400f813a))) (q (q (w 0x27605e87be8053 0x21b4095c38b134d 0x213c0a3800f1472 0x241209fc7630f06) (w 0x1c1c5628b89003a 0x16bc2d885551242 0x25a436986d90b0e 0xff44b9889112b2)) (q (w 0x3ba00ec83110ca 0x5fc64840ef8186 0x3be077813e82af 0x2bd209fca6d1319) (w 0x2f5c09f416d926e 0xb4432f413f8e82 0x2e042ae417f8582 0x83406680570c2a))))) (q (q (q (q (w 0x54c35e82c5020e 0x1b7c31e869b07fa 0x219400780cd92ea 0x1d8c42788171062) (w 0x27c48c419181de 0x1af408382150542 0x2bf4046811f065e 0xc1a046c153058e)) (q (w 0x32c00584bf0186 0x1e0c0a9813f0d7a 0x18f433c864b011a 0xff44ba86df0d36) (w 0x2194418884f102e 0x3bc0c88803001e 0xdbc122409f8ec6 0x2c15280910102))) (q (q (w 0x1b60b6806c8123 0x76445481b30021 0x10442fd818511f2 0x7fa008c09f088e) (w 0x4404f84470956 0x2c1854011902e 0x4fe00581ec81df 0x25e20c8c00b1305)) (q (w 0x2c04941b38016 0x76600589988127 0x21ca0f4c00b062d 0x2c50b41ed8016) (w 0x7fe005827883e7 0x2b9a10ac00b105d 0x2c16e422b8016 0x9be0058bc6848b)))) (q (q (q (w 0xe3213cc00b0919 0x2c179428d8016 0xa9e0058714854b 0xc62159c00b05f1) (w 0x2c11042c58016 0xb6600587948443 0x12a216dc00b1049 0x2c16b42dd8016)) (q (w 0xb8e005839485af 0xbba172c00b0bc9 0x2c10f42e78016 0xbbe0058306843f) (w 0xb82073c00b01cd 0x2c18242e18016 0xa3e005828e85e3 0x12a021c00b0085))) (q (q (w 0x2c1a3404b8016 0x6c600581b085e7 0x6d217cc00b09a5 0xbd40f5400b8016) (w 0xa8a0dac09f010e 0x24e40e7806b0006 0x18ac321864f0bbe 0x8cc15086630cbe)) (q (w 0x48427989170656 0x1e7c4808693023e 0x6d443682670c6e 0xfa4432800f09e2) (w 0x443c182c70ec6 0x21c17a88e28007 0x1ae04f8411088e 0x21b42a681cf00d9))))))) (q (q (q (q (q (q (w 0xb1c001885900d6 0x4404f800f0f06 0x1c404f40038ec6 0x120402640038006) (w 0x4620883e1164a 0x13619881750901 0xa035c0b100c9 0x9340744003914e)) (q (w 0xbac2ff86ba80db 0x19e4325808c80e3 0x27e16983d4810f 0xa08fc5f901e1) (w 0x3dc14f41758892 0xc0ba81c681ef 0x16cc208804c836b 0x5d400185f10482))) (q (q (w 0x20141648636809b 0x25d436a87f3019a 0x1c2fc83f8819b 0x55a0e7c1750006) (w 0x21ec44787070aae 0x1b5436c82c105a2 0x13a41fe89730f8e 0x12fc07341578a9a)) (q (w 0x30d440781571382 0x1c40388111032 0x14400480c881cf 0x1d4c275829f019a) (w 0x1c35e80cb15a2 0x214a004c15307fa 0x22028c5290a56 0x25d436a888f087a)))) (q (q (q (w 0x3c0da81cf01ce 0x2602681750006 0x3da064c2c912dd 0x8c4395874f078a) (w 0x29fc3c58509030e 0x19e4373870715d6 0x2c8c39387210e46 0x1d6c2a68a670ea2)) (q (w 0xff40268765036a 0x3c004875d0a52 0x260ba8003000e 0x2a5c5628c8f1645) (w 0x161c33e86f10e4e 0x14240b686370cf2 0x11da007c2c904ae 0x66c0138497097e))) (q (q (w 0x24026887d0006 0xb0a001c8a70006 0x7140e840098432 0x2cc0064027802a) (w 0xecc60f886a801b 0x44c0fe404d8776 0x91c137813f1796 0x33618781d9066e)) (q (w 0x39e199802b0e3d 0x1abc38083b9172d 0x3de1fb86f51242 0x5ec24c856b1355) (w 0xae443388030e1e 0x11a445288b50a96 0x2b643c181471086 0xcb442783fd0006))))) (q (q (q (q (w 0x226412288028227 0x253436f8bd70c7a 0x51c1fe811312e6 0x31043c1884f06da) (w 0x456c832d10c2 0x205c421886d119e 0x275a089c7630006 0x15d40ec4175898e)) (q (w 0x17ec0b782f10bda 0xc0ba8842836b 0x4340da8782838b 0x165c07388590a9a) (w 0x12bc10885eb1446 0xbf40e2884f0bf6 0x200c06a88611706 0x39e24c80031086))) (q (q (w 0x213c086c3150369 0x2df20dac7830932 0x39a009c4c70026 0x1e0a073c8030342) (w 0x60c01f41a1821a 0x22143d787070c76 0x19bc33a86771112 0xfe06a8af51146)) (q (w 0x61c23c418387fa 0xa2c0dd89fb0e82 0x18cc33780190e92 0x13b407585470166) (w 0x1e0c0c185231872 0x200c06a883108ea 0x60e00188430ec6 0x20c401f83ed02d1)))) (q (q (q (w 0x11a400188431006 0x19bc57a403f909e 0x148c61c84ed0a8e 0xc4218183007e) (w 0x44c40b87631006 0x2184089881701ce 0x95c60b403f8ec6 0x1400940e781aa)) (q (w 0x131c07386830c76 0xb4416080d508e2 0x140da8816800b 0x1d8c42188651062) (w 0xb4c001880310c2 0x94a002c113007e 0x245431d86c5003e 0x4e073867d0d06))) (q (q (w 0xb4406a825708e2 0x35412b8012803f 0xec418a837c8027 0x7c42785fb0026) (w 0x200c01f82d1000a 0x205c42188651062 0x218408987630006 0x3342ba87ee800b)) (q (w 0x4e0ad83110372 0x126423484750f06 0x1ef402780ac803f 0x109442c843906aa) (w 0x166c2ce834d052e 0xc440dc84f90812 0xff423a84590f06 0xfe23480030986)))))) (q (q (q (q (q (w 0xfc027c38f109d 0x252a01fc8170226 0x1d045eb835502a2 0x16742918417084a) (w 0x2b618884f90812 0x130c1fe801f08b2 0xae423487630006 0x213a00fc2d30f06)) (q (w 0xb4c3c1801f01be 0x44c40b8005007e 0x14ac2bf400590c2 0xcf424883450462) (w 0xae416085bf02fe 0x1afc17e821915ea 0x223c2c987071706 0x1b0436186850cf2))) (q (q (w 0x3544a0842d0d8e 0x210c432880304ae 0x37c0b785fb0006 0x117422f884f0f06) (w 0xe64235846f0b5e 0x44c3b18817000a 0x13841088098800b 0x228c5eb814105fa)) (q (w 0x35412b8031105a 0x7e0d080031086 0xe14109856b0a09 0x8d414281030bde) (w 0x1b0438185ad0b62 0x5b40a8867d0c6a 0x35412b882d0c6e 0x219424c831507fa)))) (q (q (q (w 0x200c00188171086 0x1ebc26b80088063 0x1b4c44781fb16ba 0xff401884c90daa) (w 0x140898865109e 0x210c3b1880304ae 0xbf445140098006 0xc42188a9095e)) (q (w 0x5b43608abc8063 0x7c24c80d50c6e 0x205c00485fb0062 0x200c00288610226) (w 0x2600188430ec6 0x263c2b980470871 0xf0c0d9813f0bde 0x61c126807f00a6))) (q (q (w 0x35412b82750206 0x1d243a0815b062a 0x19f434189150c76 0x205c432884f01ce) (w 0x210c3b1880301aa 0x1e0c16882b90006 0x43424c811305a6 0xb4c3c188170932)) (q (w 0x1a14073401f8226 0x432018c2d10dbe 0xc4554884f0966 0x218440b8865003e) (w 0x210c3b18803000a 0x2416987830006 0x76420b40098226 0x1e0c3a0831100fe))))) (q (q (q (q (w 0x18dc36a82af131a 0xe3c3b1884f07fa 0x15cc1b7401f90c2 0xc440dc80130fde) (w 0x7c16987830932 0x32c0e0401390c2 0x22142e28589085a 0x132436a86d3111e)) (q (w 0x13c001884307fa 0xdbc37584fa803f 0x2b42cd8523082e 0xc440dc84f90812) (w 0x132436b894907fa 0xc427845907fa 0xb4c3c182b90ec6 0xb4c3c180df003e))) (q (q (w 0x244308013003e 0x160028113102e 0x126c2388b8502e9 0x1b1411a4009893a) (w 0x219406a816d0876 0x4e001884306da 0x1a0c44786c5085d 0xb440738b6b0cfa)) (q (w 0x127400480130582 0x35443288310936 0x210c1b689970352 0xa7200fc5290006) (w 0xcf427d81f50252 0x30435380a901f6 0x15e4338890f0276 0x2c145a3856b169a)))) (q (q (q (w 0x16f445b831502d2 0x14a41b685030226 0x143b1880301aa 0x213c2fd80031086) (w 0x12642348031902e 0x44c0028803003e 0x4c401403f8ec6 0xfc3b18113000a)) (q (w 0x1e0c24580308027 0x7c427801305a6 0x143b181130932 0x1b1421d40139006) (w 0x44c4328013025e 0x200c001884301aa 0x72009c0050ec6 0x7e2948475028e))) (q (q (w 0x2f5c018c0c30229 0x140c263846102b6 0x12641fe852906da 0x11e0ad8030807f) (w 0xfc0658a090199 0x2f5c0a8894d08d2 0x140c0ad80470e82 0x12641fe852906da)) (q (w 0xfe0018843109e 0xb72027c2d3003d 0x11a4590841700e6 0x1d045548047080e) (w 0x184444281510da6 0x213c1888503025e 0x492054c0b31086 0xa52056c74102a2)))))))) (q (q (q (q (q (q (q (w 0x12c02483bf064a 0xdbc06180730032 0x32c2608b210122 0x140c05980a9008e) (w 0x213c056816b08b2 0xc421836d0a52 0x13c3c1803f0ec6 0x46201fc763109e)) (q (w 0x22dc487813b01da 0x17ac2dd82070986 0x37c40b85fb0622 0xc4428185ed169a) (w 0x44c002803f0bf6 0xfc2598013102e 0x205c00980050226 0x4e164882c800b))) (q (q (w 0x140a9800110da 0x210c3b1880301aa 0xfec358403f8006 0x1af406a847b10d6) (w 0x18441b68c930936 0x2fdc432883107fa 0x54c40180d510c2 0x31044218763000a)) (q (w 0x354009803f0006 0x54c00188431006 0x10e2009c763000a 0xc7c2f58599173a) (w 0x954139403f8932 0x1b7c0658679052a 0x6e401f84cf10ee 0xc42184750f06)))) (q (q (q (w 0xfe0a982c907fa 0x21640c3854b006d 0xfc20a834312d2 0x1814009815307fa) (w 0x21b416484c30646 0x1400188430002 0x1b4a01fc8610ec6 0x2df4265865703be)) (q (w 0x15c37185510c2a 0x11cc06980cf034a 0xdb41fe81531926 0x11ec2b5804c808f) (w 0x126424d849d13c6 0x1b4c1db84d48093 0x11c02484cf06f6 0x9f40a988651062))) (q (q (w 0xdb41fe85031882 0x21b42d980031086 0x1e4249802c8093 0x5f4046858d0f06) (w 0x18f433c864b110a 0x1b7c3698bd70d36 0x21b40248975129a 0x54c26188651062)) (q (w 0xff42818c4104fa 0xb6001884306da 0x1260a980a70201 0x12e5be86e30109) (w 0x312436f858f1611 0x124067804b099e 0xff401682c91122 0xc42188651062))))) (q (q (q (q (w 0x140c620827d02a6 0xdc41f988ca805b 0x4c016803e809b 0x200a009c0050ec6) (w 0xb24001884313ae 0x159421183ce805b 0x1cc015800d0492 0x3604c848b0e3e)) (q (w 0x2041f583790871 0x264214800d0ae6 0x2184016814f0e82 0x21b44d9884f0966) (w 0x21b406a8013096e 0x200c3b188610002 0x60018843000a 0x9e418e89b30aed))) (q (q (w 0x35464982650f06 0xb1458280031086 0xae2f984890eaa 0x2a7201fc2c913ad) (w 0x13e2068351127e 0x3c0f186a910d5 0x354027865d0aa6 0x1b1a007c36d0592)) (q (w 0xf44007812f0c26 0x1d0404c84dd001a 0x2194418802d029e 0x122c2818c4101aa) (w 0x200c43682c902ba 0x26cc42780031086 0x21b425980d5096e 0x200c3b180010056)))) (q (q (q (w 0x213c0018843000a 0x4c60d40018026 0x96428c400d8002 0xae30b8a7111ca) (w 0x10e4079807b0a01 0x4c42784b3063e 0x53c3a083e90002 0xac016c0050ec6)) (q (w 0x413e876310ca 0x14006886d0592 0x1ec4b6830280af 0x1d040b3852f027a) (w 0xb2400187630752 0xc7c002800d10da 0x4c42784b30002 0x1c9c1c38ab280e7))) (q (q (w 0x19e4083857d0dd2 0x9cc31a87030cea 0x15ac2a682c903c6 0xa645c8825513c6) (w 0x1cc42c8c390372 0x32c18f84b3005a 0x4c427876300ae 0x14006886d0002)) (q (w 0x2194015402d90c2 0xc43a0402b8592 0x1e0c0ae802b029e 0x9f400188431926) (w 0x213c259850310da 0x1c7c03484dc8057 0x304445485b90132 0x15e25981670a5e)))))) (q (q (q (q (q (w 0x4f41f4807b0871 0xc7c01580cb00ae 0x4740b384b30002 0x140c620884306da) (w 0x3443682c9005a 0x213c3b180050006 0x12cc018402b8026 0x1bc40fc403182ce)) (q (w 0x1e0c64981e30196 0x2164274854d0062 0x1d8c1b6811d0056 0x14006886d0592) (w 0x140c62080031086 0x12cc000831f005a 0xcba000c013109e 0x22ac21540058c46))) (q (q (w 0x18d43198915110a 0x3040f9833a801b 0x17d44858161062a 0x4e43688170002) (w 0x762015c5b5115d 0xb60c886bb0182 0x2d3412382a90435 0x17b4485802d0676)) (q (w 0x2018c31502c2 0xe5c1e94057817a 0x6403d87410296 0x4e409e80b10216) (w 0x1e0c23a805717b6 0x126400080b90002 0x1bfc0f781d480af 0x85c3148571027e)))) (q (q (q (w 0x1c1c2be8a7f0ad6 0xd3c3a0872300fe 0x216461c854d06ca 0x210c24e849907fa) (w 0x4fa034c5030006 0xad404184ff032a 0x4e409e841d0846 0xd3407584ed17b6)) (q (w 0x1e6123813e80e7 0xac03980690051 0xc5400081610932 0x277a015c8170006) (w 0x1e0c2f784750296 0x4e409e8111112a 0x18403380db0e82 0xae015800100ca))) (q (q (w 0x418a816100ad 0x18640b801300af 0x160c0bb856d12bd 0x2af42e240658b0a) (w 0x1b54369888f110a 0x2e400040679552 0x11d4039c78300d3 0xc421806700ff)) (q (w 0x7ca030c01300c2 0x19e19d833f0182 0xff426487e50e39 0x1fc43080570103) (w 0xaa02bc0031086 0xc541fe81610932 0xae40b80010026 0x6425c81170271))))) (q (q (q (q (w 0x35c0dd801b1102 0x13b41a689a30a3a 0x10ac42c836706d2 0x152c2a68553035e) (w 0x17142e485ad0b12 0x1b54369888f110a 0x15c01585e30992 0x219441883fd062a)) (q (w 0x4009807f02c2 0x210c03088170196 0x12644ad402b8006 0xc4218081123a) (w 0x218403f800102c2 0xac401830f096a 0x4c03080cb102e 0x4c16980728057))) (q (q (w 0x8f44a140138056 0x200c12b82c7029a 0x924162402b8026 0x57c03d805d027a) (w 0x126408d84c3013a 0xac3a0800101ca 0xff4064402b8026 0x17623a814d00af)) (q (w 0xae009802b10da 0x177c087846d0241 0x1e9c011864f04ee 0xbfc11c86150cbe) (w 0xe4c06c86430602 0x22145d28afd065e 0x1b4c34d86790c96 0xff426786df0daa)))) (q (q (q (w 0x8e12b82c7029a 0x200c43288310056 0x4e00188430026 0xada015cb0b13c5) (w 0x4c030c0e3017a 0x4e00080290002 0xb245248237065d 0x1a4c48a85088053)) (q (w 0x127424d866d0052 0x95c33684e48053 0x1ce24e849b058e 0xc203fcac30139) (w 0x17ec0b882f90966 0x213c40b832d0002 0x52407a40318026 0x2f7438f8741168e))) (q (q (w 0x95c19483c11256 0x114c2598163058e 0x20e0008013109e 0x6540d384f70395) (w 0xb14372859f0492 0x4f421280ab05fa 0x1ec2dc841308ce 0x1a4c27987410132)) (q (w 0x142433789151112 0x21b44018031013a 0x58c25984dd0be6 0x213c22980bd17b6) (w 0x2022042c0010026 0x1c9c2c286151372 0x19dc33c87030142 0x27428481e30066))))))) (q (q (q (q (q (q (w 0x16e420984670216 0x58c26e83ed0132 0x62c0c484530966 0x23612b854d0346) (w 0x11a459186450e4d 0x15342ec8741011a 0x219441888591872 0x17cc43688430002)) (q (w 0xc01887830106 0x236009884f1006 0x216000806b0109 0x21445481dd0139) (w 0x200c3c18083011a 0x4c42780010062 0x1ac03a403180d2 0x4c427845302c6))) (q (q (w 0x15e2000c0010062 0x91c2b44013873a 0x2562018c1d109fa 0x1ff2034c2d308ea) (w 0x1ae00384cd01aa 0x1c26688990ff9 0x1a6c31e808680eb 0x11e02389750dbe)) (q (w 0x20e44c80d50745 0x19c0f682e901dd 0x3112042c73d00cf 0x2ba2043c6b30b0e) (w 0x18f417e86df152a 0xbb40358075111a 0x2ffa035c3230b66 0x106c5ca40758b66)))) (q (q (q (w 0x1b4c18a88851242 0x1ac2948075099e 0x127a035c3fd0b66 0x1b7c36983090c7a) (w 0x184426780cf01a6 0x1ff45ff836d0a52 0x16cc003806b0e9e 0x942035c3fd0fe6)) (q (w 0x354446885305fa 0x2174176881101a2 0x1d603580070fe6 0x22144908949149d) (w 0x1b4c36b823d011b 0x20c2688ac70ea2 0x2d9c172856b08d2 0x246294836d07fa))) (q (q (w 0x3543af80230ea1 0x1d404884990c22 0x11a03ac06b0fe6 0x1d3c3fe87f10a52) (w 0xff403580750ffe 0x405d87f3000e 0x148c0f2406b8006 0x12642d284810ad6)) (q (w 0x17c456488c302f6 0x30bc24040758b66 0x17c4003831f074e 0x41fe80750002) (w 0x4c404d406b80d6 0x2b2418888c304be 0x16cc03ac5f1000e 0x130424083a68123))))) (q (q (q (q (w 0x2e2c03387508133 0x1ac0a08147029a 0xb92035c0010be2 0x28bc24c86d30c4a) (w 0xdb42d985f10c22 0xc7c04c409d8a52 0x3543b7809116d2 0x1df43a285f1013a)) (q (w 0x400180bb000e 0x544033872c8123 0x1d1404881411382 0x19e00085f100d6) (w 0x19e03389c70001 0x22644fb81410109 0x324c517880d0c66 0xdb42d985f101aa))) (q (q (w 0x2035c0071092 0x65c40685b300ea 0x1de4294806b0ff2 0x2ec03380e11092) (w 0x19e00080070006 0x21141fe839f055d 0x1ae00180af0eae 0x1d63ae8c7f10c5)) (q (w 0x20c1da8ae51119 0x47c222408381aa 0x20c3b282d308ea 0x1d4294836d0bf2) (w 0x324c40c4083800e 0x1d42042cc7f01aa 0x20c042876500ba 0x133203ac00700ea)))) (q (q (q (w 0x20e003886300ba 0x11543e381c7101d 0x2c4c40c82d308ea 0x1cc27483aa810b) (w 0xdb41fe886910b6 0x21a401182f70a52 0x3f4041808500ba 0x8e00080750002)) (q (w 0x176040849905cd 0x1d441698475062a 0x1fa039c0830eca 0x2c4c39b807588aa) (w 0x51c0a6814b00e6 0x1ac3f980230282 0x27a011c00100ce 0xff40a382af010e))) (q (q (w 0x1ce23a852906da 0x7dc3838b890b05 0x1b642d885550aa6 0x534268806912d2) (w 0x1cc3a78b130fe2 0x11d4040849b093a 0x201406e83fd0a52 0x1ac01187ff0ffa)) (q (w 0x19c00080070fe6 0x218c23a812a8047 0x24b42304083800e 0x74c17380cb02ca) (w 0x216c2748c490932 0xc441b6827d106a 0x2cec0394085823e 0xff413e811f010a)))))) (q (q (q (q (q (w 0x32c04d40858a52 0x2e542b583e715c6 0x21e4b385991592 0x1ce40c880700e5) (w 0xff441a8869008d 0x1adc15740478a52 0x1cc163804708ea 0x11e1fe827d010a)) (q (w 0x248438382130a0d 0x1b6424e8b6b1712 0x16c42aa85530da6 0x25a426880810b0e) (w 0xb4c23a8069047e 0x14a402382810eca 0x11e1fe808306da 0xb4c23a831100b9))) (q (q (w 0x5345b087650ea2 0x1c0238141028e 0x253462282ae808f 0x202ec14708ea) (w 0x19c0358023008e 0x1dc2011c02300c2 0x55c3bd80c9023e 0x1dfc3b986110012)) (q (w 0x265c0d480d507fa 0x1c3be852906da 0x11e18a835e8013 0x27040a885f90e5a) (w 0x2600480618282 0x74c51d80cb0ec1 0x13a4624849905ce 0xff43b9811f0ef6)))) (q (q (q (w 0x1c3be852906da 0x243b783110646 0x6c0268b7680d3 0x33c06982b70096) (w 0xdfc44880490196 0x1dcc11f80690ee2 0x1df4294836d0efe 0x1ddc004876f000e)) (q (w 0xb8a034c0010006 0x130412582ab0af2 0xb9c19f821f053a 0xc44396806b842a) (w 0x5044e081510bf2 0x1c004876f00d2 0x1e1400187770002 0xa403a872c8013))) (q (q (w 0x1dfc3b9878508e2 0xa63a28b130ee2 0xe2406580530149 0xa422a8611129e) (w 0x14a41b683fd00ae 0x1e141bf80070efa 0xa63a28b130ee2 0x1dc401480750a69)) (q (w 0xaa014c7451626 0x1664134826b0016 0x1264512831f01c6 0x1c1c1b0400b800e) (w 0x133c36986d909ea 0xff411f804d129e 0x14d2015c52906da 0x11c422a802b00fe))))) (q (q (q (q (w 0xa43b7800b0102 0x1d14589877106fe 0x1e143b9877f0012 0xc01187770efa) (w 0x260338001000e 0x203439e85f906bd 0x324c0a0814305fa 0x212406a89d71146)) (q (w 0x152005c2d3000e 0x142c07f840f01ee 0x18cc35388f10dde 0x13c4fc8671034e) (w 0x32c2cc85ad0ad6 0xc440e98ac90bda 0xb4c294836d0bf2 0x4c2b140238932))) (q (q (w 0x74410789e30452 0x64c031806f0b32 0xadc46b81db0492 0x32c39e80070362) (w 0x203412d8c930416 0x212c40f84990046 0x1c424852906da 0x19c100800b0ff2)) (q (w 0xc07088390ef2 0x21a009c0090002 0x17e41b6800709d2 0x47c42340238622) (w 0x2124294880d0046 0x8e00587f9000e 0x19bc14982550ecd 0x32c24f831f0612)))) (q (q (q (w 0x324c0068179113e 0x14a41b6881f0046 0x2c3fc80071092 0x1de403382010026) (w 0x400180e11072 0xc44035400d8012 0x50c406873d0bf2 0x1fe40068141028a)) (q (w 0x20e43bc82010016 0xc033800901c2 0x203a004c001000e 0x2005c75b1626) (w 0x2004c0090562 0x2bc3ab400d89c6 0x8e05d88448027 0x1c43180711021))) (q (q (w 0xae45d802c8053 0x1c042be82c51405 0x16cc1b683fd145e 0x3540d887f0809b) (w 0x1d42026c04d0196 0x1d542a5804d08ae 0x206461a8493115a 0xa445d802b101a)) (q (w 0x40118009000e 0x94402840298006 0xbf44e8856b1356 0x133c36f869b0656) (w 0x22b415c84990a96 0xff42f88bd305ca 0x4240a980070646 0x1c42488630926))))))))) (q (q (q (q (q (q (q (q (w 0x35404e402b8236 0xc8439789aa809b 0x22b414684990a96 0xff42d985f105ca) (w 0x24249802b0a52 0x13e01481530002 0x1bcc4e88bb7108d 0x10c436182c504a2)) (q (w 0x1d543fc849901aa 0xdb429485f105ca 0xc8c249804f032e 0x8c00480290056) (w 0x8ba027c0030002 0x90c017807d025a 0x56416288bd027e 0x10e40ac822500f6))) (q (q (w 0x1644d98743005f 0x11840d3849900a6 0x201406a89970c22 0xff4294836d02a6) (w 0xc01180290056 0x402782010012 0x30c59782ee80ab 0x118424c80590e86)) (q (w 0x14a41b681530c22 0xc01180290056 0x13c10083fd0012 0xada027c0550002) (w 0x13c031c0cb0186 0xb92027c00900aa 0x19e24c80558926 0x15f42b582c513a1)))) (q (q (q (w 0x28bc3aa854b0e02 0xff42d985f1115a 0x1a6249836d0a52 0x252413f88cd149d) (w 0x1b5c442892109ea 0x1ae1fe85290da6 0x27445a681270269 0x2f4c0a08007058a)) (q (w 0x1be2f884930eaa 0x15424c806b099e 0x15603480cb07fa 0x2e5c20780210c15) (w 0x77c4a4886f0ca6 0xd436986d7110a 0x14a41b6894f099e 0x19c037806b87fa))) (q (q (w 0xa0403480cb00aa 0x400480230056 0xa4001804f01c2 0xa405c87648053) (w 0x360068009009e 0x24014c5f90059 0xc000880b0057 0x2044221802c809f)) (q (w 0x5443b0402d800e 0x2cc203802e80ab 0x26cc01740679366 0x1cdc0338008805f) (w 0xff44b58055034e 0x3540148c3506da 0x24016800704ae 0x19e02784990002))))) (q (q (q (q (w 0x4004815b05cd 0x152034c499062a 0x6c15b406f86da 0xe6c03780cb0aa2) (w 0x54402c894d08e2 0x10e200dc36d001a 0xbc037c7f1036e 0x1cdc017c0b3080e)) (q (w 0x204c61a87f10036 0xb40038069100e 0x126c24c80010012 0xff4033804f093a) (w 0x1c1c426843a8037 0x35421886c30d8a 0x1842033c52906da 0xac000406980d6))) (q (q (w 0x8c4099863e8057 0xbc03282970982 0x2aa4238846b00de 0x221435687070da6) (w 0x1c61a88130d86 0x1fc40598407063e 0xbc0318430805f 0x1fc40a081510e6e)) (q (w 0xac1b6806700d2 0x13c016801b110e 0xff40008009001a 0x6c014880c8037) (w 0x110200dc0010012 0x5c01c817718aa 0x11ac392836b0ada 0x191402b86b10e1a)))) (q (q (q (w 0xff4294883f1036 0xae0a982c91122 0x1fdc0618353056d 0x1c41e802b005b) (w 0xc004800d0036 0x1914016402b8002 0xff401584cf0dbe 0x6c0a9800d0012)) (q (w 0x3cc00c402b8006 0x2cc061802d856e 0x1c01f87fd005f 0x54c00680090002) (w 0x12a01cc02b0036 0xc6a01fc049019e 0xbc3f9404998da 0x14a44488049007e))) (q (q (w 0x3416483230012 0x6c015803902a6 0x184406a8068807f 0x13e01780088097) (w 0xfc01c88870095 0xae00d81530056 0x14a424188fd002d 0x19c43378508802f)) (q (w 0xdb406a800f0ada 0x13c3fc400f8a52 0x3400d800f0073 0x207c00080071092) (w 0xac00188391096 0x10c432286c6801f 0x3c01c836d01aa 0x1c424800d0036)))))) (q (q (q (q (q (w 0xc01588390002 0x6e2fc822a801f 0xae08d80070211 0x405c801b0ea1) (w 0x2e94027874e8037 0x1a7460386b10d36 0xa044488b7d0cda 0x6c164849d0936)) (q (w 0x2e3c3af800d0932 0xac1b68455000e 0xff400080090026 0xe6001800f01c2) (w 0x7ec54b84d71209 0x1ac43548685111e 0x126c5be869d180e 0xfe12b836d093a))) (q (q (w 0x2c8c38d808d0e41 0xff4140803f0aa6 0xfc017874e807f 0x3401c8155098e) (w 0x2424c801b0056 0x3840038b8f0ebe 0x422a80030026 0xbfc3a7402f801e)) (q (w 0xf742d8804f12f6 0x127424d8281000a 0x1d7c24c801b0592 0xff422a8007171e) (w 0x3425283570a9a 0x4c01584e906da 0xc07080010012 0x6b201cc02f001e)))) (q (q (q (w 0x244c52783910ade 0x221449089491172 0x131c591871b0e42 0x15341fe836d02aa) (w 0x2df432a803900af 0xbc27484a506ae 0x11543af8b8f06da 0x40158281000e)) (q (w 0xc00980e10036 0x34004800f0932 0x1a6c33c8088805f 0xb241b68c070d62) (w 0x126c4488b7d0d3a 0xe61fe82c9093a 0x1a7460386370d51 0x27d2031c2c916fa))) (q (q (w 0x194c02d81ad006a 0x8cc11c80950c4e 0x267c1c8858506b2 0x221449089490e0e) (w 0x1c6c39087230cf2 0x18c2a98b230e4e 0xe40aa84c7007e 0xd6140836d07fa)) (q (w 0x16c412c840b161d 0xd5423483dd084a 0xff425287c7000a 0x22442a684e906da) (w 0x306402b40398592 0x13a4252803906ae 0x127424d8281006a 0x14a4024852906da))))) (q (q (q (q (w 0xc8c000802b005e 0xc00980e10036 0x34004800f0932 0xa601487508037) (w 0xbe12b8b090d61 0x1c043e9818f0515 0x19441b8856d0cde 0x8434f86a50cb6)) (q (w 0xbc4cf8391180e 0x1d7c140804f0e9e 0x11c41fe85e306da 0xa4164875d0102) (w 0x4c00d8007171e 0x24006800301c2 0x86007800108aa 0x19b406b847d0505))) (q (q (w 0x5c1ad82571346 0x1534252808f0e9e 0xa04010804f09d2 0xff42f1836d0ebe) (w 0xa4164808108e2 0x6c003875d171e 0x3400180e10026 0x3c00084550012)) (q (w 0xa605c80288043 0xbe05c81c70eb5 0x262436081e11711 0xcc43784950312) (w 0x109421c840b07de 0x5c1aa835b1346 0xbc274854d094a 0x14a423484710092)))) (q (q (q (w 0x178c015808106da 0xb24191828107fa 0x4c00480010052 0xc00780e1001a) (w 0x2001c0210036 0x60048003066a 0x251a001c4a70721 0x30403c4009943e)) (q (w 0x17ec18a8b04801b 0x4e5998018801f 0x15f42bf83f107b9 0x862388c8a8037) (w 0x62014c001017d 0xf1c01880b513f6 0xd3401b80eb0806 0xae000819909da))) (q (q (w 0x732017c0010169 0xce1a681bb13f6 0xf6c06380b50031 0x418640358002) (w 0xd8c09180128073 0x25c0b940138822 0x108c0918b28807f 0x2d406380190822)) (q (w 0x108422740498002 0x2d406380190902 0x6fc436404f8002 0x1d8c5b781c680af) (w 0x293202dc4270052 0x460008011018e 0xf2c2bc8223007d 0x1ecc1d680451502))))))) (q (q (q (q (q (q (w 0x7242ad8077058a 0x29341bb84331596 0x12fc0088049009e 0x2d401c80c71066) (w 0x130c0cc84110052 0x40df80570b66 0x3a402f87408023 0x2d406383a91066)) (q (w 0xb142f782cd0446 0xae413681ff097e 0x205c02d81990022 0x402b81bf0b66) (w 0x4fc24388328023 0x3ac11d89bf005e 0x104400884ed069a 0x40df819900ae))) (q (q (w 0x409b82028023 0xa1c06388330066 0x15c0088137016a 0x4600081bf0332) (w 0x6fc00880a3109d 0x11cc632401180ae 0x3545bc86bd0c76 0xb4401403382a6)) (q (w 0x126c05a80c70066 0x20c4432804b093a 0xff401c878302a6 0x1964019402d8002) (w 0x200c01fc0d50116 0xff40168861033a 0x21940a980390f06 0x210c01487631062)))) (q (q (q (w 0xb600088170022 0xdb40048633147d 0x1eac06a88611882 0x9ec3c18be11006) (w 0x17cc062831d03fe 0xb442784891252 0x4442180290ec6 0x26000881710da)) (q (w 0x51c35e84690559 0x200c3c183fd01aa 0x213c09b82df0072 0x210c0048001065a) (w 0x44014876310da 0xbcc0db80b68013 0x8a40cc820905be 0x14c0e6402d8002))) (q (q (w 0x265c2308049834e 0x54c1fe852906da 0x664100800710c6 0x13e00080d50452) (w 0x2014027811f1031 0x1d940088023005a 0x246a008c0090052 0x2600880090452)) (q (w 0x4a008c0290ec5 0x13b41a68403016a 0xb611a82268027 0x1e0a027c001018d) (w 0x4a02bc001061a 0xb3c00e40138002 0x3104430805708ea 0x2400881530026))))) (q (q (q (q (w 0xe9427d4013909e 0x12fc0e48367075a 0x40462080cb062a 0x1b7c36b863d1292) (w 0xac3c18147055e 0xff400988170072 0x4400485bd109e 0x13c52681848027)) (q (w 0x79a009c8430026 0xe43c1814708ea 0x4c06a8009109e 0x10142e1401d8022) (w 0x16242c6840d1242 0x1fcc1ba889d0c66 0xdb406a825d04fa 0xae344888f059e))) (q (q (w 0xdb44cb81a900ae 0x24620886100af 0x16e008801301aa 0x100411e856b16b1) (w 0x4143a0851f0c72 0x72c0298407008a 0x2d4102819f0376 0x100c2a583c70ad2)) (q (w 0x16c276834d006e 0x3540cc80090b7a 0x11600080130022 0x11402dc03907d1) (w 0x1b2022c01101fa 0x1a9c08284fb00a6 0x126440a40538c66 0x19c409782fd0ad6)))) (q (q (q (w 0x69c0298885128e 0x3104430836d132e 0xc2029c0d5084e 0x100c0cf83c713f6) (w 0x16f4276834d006e 0x40cc802f0012 0x9341e680e88063 0x50c4cb8741034e)) (q (w 0x3104430805306da 0xe401787830062 0x4c00e8045102e 0x4e00080110332) (w 0x223c44289490059 0x2ab436a86d30dae 0x3e200ec36d0cb2 0x6dc00a81cd0442))) (q (q (w 0x3e406080e8802b 0xb7c0cc82b30126 0xf12016c001036e 0x205c08e803b0442) (w 0xdb400a802d0a46 0x31c42182b91066 0x66401a82df005e 0x4c401819d10c2)) (q (w 0x6fc009c0010022 0xc60e38012805b 0x98436d8231004d 0xff41868777006b) (w 0x16f40cc82290682 0x20e419180070012 0xb4009803108a2 0x304021402d8002)))))) (q (q (q (q (q (w 0xd0401bc1f10126 0x202c06380190b52 0x6640df8229005e 0xb601680010026) (w 0xff418680350e89 0x1c00485bd01c2 0xd0417b802d084e 0xc422882290332)) (q (w 0xd600080130646 0x4c17b830d07ad 0x1a644c0403b8002 0x404130863b004e) (w 0x242de80d5061a 0xd415c802d000e 0x6641a084510076 0x4c11483230062))) (q (q (w 0x139c02e40278002 0x14a41fe876f0806 0x1fe41b6830d0846 0x114401a80270ffa) (w 0x1fcc00482290062 0x40098007005a 0x840de80048013 0x47c3a84005898a)) (q (w 0x86004801305ee 0xff44cb80490005 0x8406a836d0a52 0x4c0cc8229005a) (w 0x4c07884430002 0xdc40640038012 0xd0406384510032 0x6641148031005e)))) (q (q (q (w 0x2400180010026 0xc08f87f08007 0x62001c0130012 0x66416f802f002a) (w 0x4c1148001018e 0xb5c3a140038006 0x40eb40098002 0x56000818c8027)) (q (w 0x98a010c0010411 0x409b40278002 0xc60008270805b 0xab201ac0010125) (w 0x412740378002 0x10e00089c28077 0xc9a022c0010549 0x416b40498002))) (q (q (w 0x18e00081c280a7 0x602032c0010475 0x18cc15e40018002 0x13c00c40678d22) (w 0x40744019805e 0x199c1fa402f848e 0x125c23b40698aae 0xc42c406b85b2)) (q (w 0xdb44a3864880db 0x2ec421406f81aa 0x1ce014874480e3 0x5203ac20d0579) (w 0x56012862f0c9a 0x1b7c4ba84a1099d 0x2fec56282bd0c7a 0x54c5ec86a307fa))))) (q (q (q (q (w 0x18f454b8074804b 0x6ac01286f70d0a 0x11b4392402582a6 0x2b144ba84cf16c6) (w 0x1a4434c892111ba 0x54c01c8783004a 0x213c12a852507fa 0x13bc20880a30b3e)) (q (w 0x1b427487f30a06 0x21b42d988650022 0x9600188431006 0x126c01c80330f05) (w 0x54c045861107fa 0x109c06a8265109e 0x2194401886d004a 0x9600187f30022))) (q (q (w 0x1d615f82ff0655 0xe43c182cf003d 0x6200fc011004a 0x213c208844711f2) (w 0x25da00fc843003e 0x149c02b405980b2 0x7c008880301aa 0x16a00fc06d004a)) (q (w 0x4400f802581fa 0x41478030803f 0xa54148804103d2 0xc60108019036e) (w 0x543dd401f803e 0xb3c2ac8233007a 0x51448b80750a9a 0x6200ac88f10f6)))) (q (q (q (w 0x218420884bf1666 0x188201ec843003e 0x2392020c0d516ba 0xfcc33283dd0596) (w 0xbfc33d84cf0996 0x35432c80410602 0xca020c47302a6 0x196402084c5093a)) (q (w 0x1342019c15301aa 0x79a020c1530cf6 0xcc020405782a6 0x1fcc1fe80390f06) (w 0xf4008880310ca 0x17bc2b5801a8067 0xd5c23785ad0e0e 0x12cc2e489eb0d2e))) (q (q (w 0x1a2444780150f76 0x1e0c167854905fa 0x21943f9825d0072 0x153461c801101aa) (w 0xf4213826510da 0x21644018033109e 0x5600880250006 0x5401084b110c1)) (q (w 0x300c10e4015803e 0x6e2f885b30642 0x6e00d84210089 0x17c43ac83d707fa) (w 0x28342d98039165a 0x1d6c003875d0a4a 0x1d1200fc003002a 0x1243ac8039077a)))))))) (q (q (q (q (w 0xc014875b003e 0x1200fc0150562 0x12fc153400587ba 0xfc3c24021809e) (w 0x21a401080230072 0xff40a987f3100a 0x6a011c015003e 0x8c2d98b2d0be2)) (q (w 0x7c028815307fa 0x6e0018015000e 0x1bc517830100cd 0x1de406a836d06e6) (w 0x1fe4424884b07ae 0xe42d985f11072 0xbec100844908a2 0x1fcc00380510036))) (q (q (w 0xc00a801f01fa 0x8601080148037 0x16f419180390d15 0x8600180210036) (w 0x54c12e800500ad 0x2f7c42640058a9a 0x265c0d480050a7a 0x13a41b6804b00d2)) (q (w 0x5400380510fe6 0x6c06a8aed0116 0x16001801f02a6 0x2154429801d0ef5) (w 0x1df2011c00300a2 0x1c01183bd000a 0x54c00d87f3002a 0x8401c801f01aa)))) (q (q (q (w 0xef401c876e800b 0xc00d80050ff6 0x8625f806a800b 0x8e15885bd0336) (w 0xe41eb802b0ef1 0x3541b689970352 0x212402880231072 0x1c00282b10ff2)) (q (w 0x6c00a801f01fa 0x2902002c0310006 0x233c436802d117e 0x18a00ac005102e) (w 0x1b642e387070576 0xd7423a89ad0daa 0x51c00a854d0037 0x4461c80390f06))) (q (q (w 0xc1fe886510b2 0x223c16a80628023 0xcfc16d82e0802b 0x12cc18a800f045a) (w 0x205c42785fb116e 0x132007c011000a 0xe403887511382 0x22ec40c899308ae)) (w 0x1400780071022 0x23 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1417381),(1,229),(2,65),(3,2040039),(4,1153060056024973328),(5,1121521658252230680),(6,12953534641),(7,248),(8,105561438560311),(9,12617924772),(10,1032479775607048279946762240029),(11,486445391383552079),(12,134),(13,20771378196851229021017566292973166617),(14,170158797841039025614530947965328661094422),(16,1135044010329170076),(19,1548453),(20,153),(23,106114483273864),(24,183),(26,12953559214),(27,16980345025),(28,157),(29,702644009537290268),(33,83571205734424),(35,140750441676945),(41,17181450385),(42,31435650338657112969887761),(44,3837238036899366617105),(46,1393938149488601418805397592950008511367192601),(47,9731907719),(48,9187181163577755271193),(50,15168323771),(57,10469212184),(96,12953460911),(107,14647106643980540108804),(119,12953575596),(294,12953460881),(324,13245041498340280549398),(333,792729752691605639),(344,2040033),(430,1585335794820947993),(593,4612172460519565484112),(594,4612140935872332218436),(605,876646),(631,15436906723),(647,140750441906352),(835,208915598762076),(944,31435023104301719850500113),(995,4612140935322240778272),(1017,1491011),(1095,3416445),(1112,1153027620231053345),(1161,1612345298226176038),(1168,3383655),(1193,16711950529),(1233,14610298737421724516418),(1248,864776896871931929),(1331,16711868609),(1371,16711876801),(1418,16712007873),(1456,8486204919017993150497),(1533,13208337187768711438383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x7200fc021001d 0x35c01487511382 0x12941ab835b1346 0x202c1b680170946) (w 0x153401c8771003e 0x204c40380110b7a 0x1fc4407852509d2 0x3c1fe80071022)) (q (w 0xc40018005101a 0x2fea008c00f0562 0x1b5436980151242 0x2adc2108036802b) (w 0x7200bc011001e 0x1dec42980d5028e 0x1fec42d88471076 0x1c00288550016))) (q (q (w 0x299c3f98b150a46 0xe400b800f0022 0x34287400b8006 0x1c277841d00ca) (w 0x440078ab70bf2 0x30445840038006 0xae401a87c70626 0x10c03984750006)) (q (w 0x442fc8029000a 0x152001c039001e 0x2406a836d07fa 0x1c402884510c6) (w 0x299c58a85230bf2 0xc00b800f0022 0x541ae40098016 0x1fdc41f877708ea)))) (q (q (q (w 0x440078b150a46 0x1d84396400d89d2 0x2c5429185f900a6 0xff401c8011001e) (w 0x184007401586da 0x1a1a00ac039002a 0xd7400e86d5111e 0x148c00a814708ea)) (q (w 0x56008800f162a 0x32c06a805d0075 0x13a4006836d002a 0x1fcc58a8523000a) (w 0xe4007801114ce 0x6a002c00307fa 0x1425d877d16c2 0xff400180090a9a))) (q (q (w 0x2c542918029000e 0x2c01c8011001e 0x95414489128007 0x40178013034e) (w 0x17e419c82fd01de 0xa6a000c00f0022 0x17c0008035004e 0x639e824d0032)) (q (w 0x1cf2002c36d00b1 0x17e40a08143008e 0x440148759001e 0x2c5429180048013) (w 0x240008011001e 0x1d6441c877901aa 0x2c00187f91092 0xa40038a670072))))) (q (w 0x254c018800f0022 0xf0022 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h20 h28 h36 h44 h56 h58 h59 h64 h74 h79 h92 h100 h106 h120 h122 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R u56 (R u36 Z2030 36) 56),Z3306⟩,⟨(R u79 Z335 79),(R (R Z1363 u28 28) u59 59),(R u106 Z2361 106),Z3577⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1558,(R Z2592 u122 122),Z3826⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1815 u100 100),(R (R u56 Z2883 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R u106 (R u74 Z2156 74) 106),Z3337⟩,⟨(R Z429 u10 10),(R u21 Z1461 21),(R (R Z2408 u15 15) u63 63),Z3635⟩,⟨(R Z697 u10 10),(R u127 (R u79 Z1599 79) 127),(R Z2646 u123 123),Z3876⟩,⟨Z930,(R u101 Z1891 101),Z3095,Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4128,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R Z2220 u123 123),Z3446⟩,⟨(R u74 Z502 74),Z1507,(R u127 (R u79 Z2428 79) 127),Z3718⟩,⟨Z777,(R Z1658 u92 92),(R u37 (R u21 Z2720 21) 37),(R Z3915 u60 60)⟩,⟨Z983,(R u101 Z1933 101),(R (R Z3179 u58 58) u64 64),(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z175,(R Z4151 u60 60),Z175,Z175⟩,Z1256,(R u37 Z2291 37),Z3522⟩,⟨(R u79 Z543 79),Z1536,Z2485,Z3769⟩,⟨(R u79 Z809 79),Z1757,Z2799,Z3935⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),(R u127 Z3247 127),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R (R Z2058 u100 100) u120 120),Z3318⟩,⟨(R Z349 u69 69),(R Z1367 u59 59),(R u106 Z2367 106),Z3608⟩,⟨(R Z616 u92 92),(R u79 Z1582 79),(R Z2618 u59 59),Z3830⟩,⟨Z901,(R u36 Z1834 36),(R u57 Z2924 57),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),Z2183,Z3372⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2413,Z3653⟩,⟨Z705,(R (R Z1628 u28 28) u64 64),(R u56 (R u36 Z2653 36) 56),Z3881⟩,⟨Z954,(R u101 Z1896 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,(R u106 Z2252 106),Z3456⟩,⟨(R u74 Z506 74),Z1513,(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3921⟩,⟨(R Z1037 u92 92),(R u101 Z1938 101),(R (R Z3184 u58 58) u64 64),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R u121 Z1274 121),Z2329,Z3547⟩,⟨Z547,Z1541,(R u57 Z2490 57),Z3780⟩,⟨(R u79 Z813 79),(R u36 Z1770 36),(R Z2803 u120 120),Z3942⟩,⟨(R u85 Z1069 85),(R u101 Z2000 101),(R u127 (R Z3259 u123 123) 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u121 (R u106 Z2093 106) 121),Z3322⟩,⟨Z382,(R (R Z1389 u92 92) u123 123),(R u106 Z2373 106),Z3614⟩,⟨(R u79 Z645 79),(R u127 Z1586 127),Z2630,Z3835⟩,⟨Z920,(R (R u36 Z1843 36) u44 44),(R u57 Z2928 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4097 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3408⟩,⟨(R u106 (R u74 Z489 74) 106),(R u85 Z1488 85),(R u79 Z2417 79),Z3660⟩,⟨(R u79 Z757 79),Z1634,Z2682,(R Z3900 u20 20)⟩,⟨Z967,Z1905,(R u57 Z3112 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1231 u120 120),(R u106 Z2261 106),Z3496⟩,⟨Z520,Z1518,(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),(R u56 Z2766 56),Z3925⟩,⟨(R Z1041 u92 92),Z1958,(R Z3206 u122 122),(R Z4028 u20 20)⟩⟩,⟨⟨Z287,(R (R Z1310 u28 28) u58 58),Z2343,Z3564⟩,⟨Z554,Z1546,Z2541,Z3786⟩,⟨Z822,Z1782,(R Z2832 u63 63),Z3946⟩,⟨(R u21 Z1077 21),(R u56 (R u36 Z2017 36) 56),(R u127 Z3291 127),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4077,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3327⟩,⟨Z403,(R Z1393 u123 123),Z2382,Z3618⟩,⟨(R Z669 u69 69),(R u127 (R u79 Z1595 79) 127),(R Z2641 u123 123),Z3868⟩,⟨Z924,(R u37 Z1879 37),(R u121 Z2941 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1197 56),Z2203,Z3436⟩,⟨(R u106 (R u74 Z498 74) 106),Z1500,(R u127 (R u79 Z2424 79) 127),Z3666⟩,⟨(R u79 Z773 79),(R Z1654 u92 92),Z2700,Z3905⟩,⟨Z971,(R u37 Z1911 37),(R u127 (R u121 Z3143 121) 127),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4145 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u57 Z1242 57),(R Z2274 u100 100),Z3506⟩,⟨Z532,Z1527,Z2479,Z3761⟩,⟨(R u79 Z805 79),(R u36 Z1725 36),Z2771,Z3931⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u127 Z3239 127),Z4034⟩⟩,⟨⟨Z300,(R u74 Z1331 74),(R Z2351 u42 42),Z3570⟩,⟨Z558,Z1551,Z2580,Z3820⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R Z2855 u120 120),Z3952⟩,⟨(R u21 Z1081 21),(R u56 Z2025 56),(R u127 Z3297 127),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4062 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u56 Z2031 56),Z3309⟩,⟨(R u79 Z343 79),(R (R Z1364 u28 28) u59 59),(R u106 Z2362 106),Z3578⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R (R Z1577 u15 15) u63 63),Z2594,Z3827⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1819 36),(R (R u56 Z2884 56) u64 64),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4087,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1159 85),(R u106 (R u74 Z2158 74) 106),Z3339⟩,⟨(R u74 (R u65 Z434 65) 74),(R u21 Z1467 21),Z2409,Z3639⟩,⟨(R u74 Z698 74),Z1606,Z2647,Z3877⟩,⟨Z932,(R u101 Z1892 101),(R (R Z3099 u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4130 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R Z2221 u123 123),Z3447⟩,⟨(R u106 (R u74 Z503 74) 106),Z1510,Z2435,Z3721⟩,⟨Z788,Z1659,(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨Z985,(R u101 Z1934 101),(R (R Z3180 u58 58) u64 64),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,(R u121 Z1265 121),(R u37 Z2296 37),Z3524⟩,⟨(R u79 Z544 79),Z1537,Z2486,Z3775⟩,⟨(R u79 Z810 79),(R u106 Z1758 106),(R Z2800 u120 120),(R Z3937 u60 60)⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),(R u127 Z3251 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),Z2064,Z3319⟩,⟨Z353,Z1378,(R u106 Z2368 106),Z3610⟩,⟨Z618,(R u127 Z1583 127),(R Z2619 u59 59),Z3831⟩,⟨Z903,(R (R u36 Z1839 36) u44 44),(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4092,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),Z3378⟩,⟨(R u65 Z449 65),(R u85 Z1482 85),(R u127 Z2414 127),Z3654⟩,⟨Z721,(R (R Z1629 u28 28) u64 64),(R u56 (R u36 Z2659 36) 56),Z3895⟩,⟨Z956,(R u101 Z1898 101),(R (R Z3104 u92 92) u122 122),Z4003⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1222,(R u106 Z2253 106),Z3458⟩,⟨Z512,Z1514,(R (R Z2458 u44 44) u64 64),Z3746⟩,⟨Z792,(R u37 (R u1 Z1678 1) 37),Z2753,(R Z3922 u20 20)⟩,⟨Z1038,(R u101 Z1939 101),Z3187,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4159,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1277 121),Z2332,Z3551⟩,⟨Z548,Z1542,Z2511,Z3782⟩,⟨Z817,(R u36 Z1771 36),Z2806,(R Z3943 u20 20)⟩,⟨(R u85 Z1073 85),Z2009,(R u127 (R Z3260 u123 123) 127),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4073,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z3323⟩,⟨Z400,(R (R Z1390 u92 92) u123 123),(R u106 Z2374 106),Z3615⟩,⟨(R u79 Z647 79),(R u127 Z1588 127),Z2632,Z3854⟩,⟨Z921,(R (R u36 Z1844 36) u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3987⟩⟩,⟨⟨⟨Z88,(R Z4098 u60 60),Z88,Z88⟩,(R u56 Z1191 56),Z2198,Z3432⟩,⟨(R u106 (R u74 Z492 74) 106),(R u85 Z1490 85),(R u127 (R u79 Z2418 79) 127),Z3661⟩,⟨(R u79 Z768 79),Z1635,Z2688,Z3901⟩,⟨Z968,(R u37 Z1907 37),(R u127 (R u121 Z3132 121) 127),Z4007⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R Z1232 u120 120),(R u106 Z2262 106),Z3500⟩,⟨Z521,Z1519,Z2462,Z3758⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),(R u56 Z2767 56),Z3926⟩,⟨(R u21 Z1049 21),(R u37 Z1960 37),(R Z3207 u122 122),(R Z4029 u20 20)⟩⟩,⟨⟨Z288,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2344,Z3566⟩,⟨(R u79 Z555 79),Z1547,(R Z2562 u58 58),Z3789⟩,⟨Z829,Z1785,(R u127 Z2849 127),Z3947⟩,⟨(R u21 Z1078 21),(R u56 Z2019 56),(R u127 Z3293 127),Z4051⟩⟩⟩,⟨⟨⟨⟨Z35,Z4083,Z35,Z35⟩,(R u21 Z1142 21),(R u106 Z2145 106),Z3328⟩,⟨Z404,Z1447,Z2383,Z3619⟩,⟨Z671,(R u79 Z1596 79),(R Z2642 u123 123),Z3873⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1198 56),Z2205,Z3437⟩,⟨(R u74 Z499 74),Z1501,(R u127 Z2425 127),Z3668⟩,⟨(R u79 Z774 79),(R Z1655 u92 92),(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨Z972,(R u37 Z1913 37),(R u127 (R u121 Z3144 121) 127),Z4013⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4146,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 Z1245 57),Z2276,Z3517⟩,⟨(R u79 Z539 79),Z1529,Z2482,Z3762⟩,⟨(R u79 Z806 79),(R u36 Z1728 36),Z2796,Z3932⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u127 Z3241 127),Z4035⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1336 u92 92) u122 122),(R Z2354 u42 42),Z3572⟩,⟨Z562,Z1552,(R Z2588 u122 122),Z3821⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R u56 Z2863 56),Z3953⟩,⟨(R u21 Z1083 21),Z2026,(R u127 Z3300 127),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),Z2046,(R Z3316 u120 120)⟩,⟨(R u79 Z344 79),(R (R Z1365 u28 28) u59 59),Z2365,Z3579⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1579 u15 15) u63 63),(R Z2615 u59 59),Z3828⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1828 36),(R (R u56 Z2885 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R (R u106 Z2164 106) u122 122),Z3341⟩,⟨(R u74 (R u65 Z437 65) 74),(R u85 Z1475 85),(R u127 Z2411 127),Z3641⟩,⟨(R u74 Z702 74),Z1608,(R u56 Z2648 56),Z3878⟩,⟨Z934,(R u101 Z1894 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1216,(R Z2222 u123 123),Z3449⟩,⟨(R u106 (R u74 Z504 74) 106),Z1511,Z2437,Z3722⟩,⟨Z789,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3918⟩,⟨Z988,(R u101 Z1935 101),(R (R Z3181 u58 58) u64 64),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z181,(R Z4156 u60 60),Z181,Z181⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3525⟩,⟨(R u79 Z545 79),Z1539,Z2487,Z3776⟩,⟨(R u79 Z811 79),(R Z1761 u100 100),(R Z2801 u120 120),Z3938⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R u127 Z3252 127),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R u57 Z2076 57),Z3320⟩,⟨Z372,Z1381,Z2371,Z3612⟩,⟨(R (R Z642 u5 5) u15 15),Z1584,Z2626,Z3832⟩,⟨(R Z904 u20 20),(R (R u36 Z1840 36) u44 44),(R u57 Z2926 57),Z3984⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4093,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),Z3399⟩,⟨(R u74 Z486 74),(R u85 Z1484 85),(R u79 Z2415 79),Z3656⟩,⟨(R u79 Z755 79),(R (R Z1631 u28 28) u64 64),Z2675,Z3896⟩,⟨(R Z957 u20 20),(R u101 Z1901 101),Z3105,Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1225,Z2255,Z3488⟩,⟨Z515,Z1515,(R Z2459 u64 64),Z3752⟩,⟨Z793,(R u101 (R u65 Z1692 65) 101),(R u56 Z2764 56),Z3923⟩,⟨(R Z1039 u92 92),(R u101 Z1941 101),Z3198,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z284,(R Z4165 u60 60),Z284,Z284⟩,Z1282,Z2333,Z3560⟩,⟨(R u79 Z550 79),Z1544,(R u121 Z2516 121),Z3783⟩,⟨Z818,(R u36 Z1773 36),(R u56 Z2812 56),Z3944⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R u127 (R Z3262 u123 123) 127),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),Z3325⟩,⟨Z401,(R (R Z1391 u92 92) u123 123),Z2375,Z3616⟩,⟨(R u79 Z648 79),(R u127 (R u79 Z1589 79) 127),Z2636,Z3861⟩,⟨Z922,(R u37 Z1873 37),(R u121 Z2939 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1192 56),Z2200,Z3433⟩,⟨(R u106 (R u74 Z495 74) 106),(R u85 Z1493 85),(R u127 Z2420 127),Z3663⟩,⟨(R u79 Z771 79),Z1647,(R (R Z2696 u100 100) u120 120),Z3902⟩,⟨Z969,(R u37 Z1909 37),(R u121 Z3137 121),Z4008⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4142,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1235,(R u106 Z2265 106),Z3501⟩,⟨Z522,Z1520,Z2466,Z3759⟩,⟨Z797,Z1712,(R u56 Z2768 56),Z3927⟩,⟨(R u21 Z1053 21),(R u37 Z1969 37),(R Z3209 u122 122),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨Z289,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2345,Z3568⟩,⟨(R u79 Z556 79),Z1549,(R Z2563 u58 58),Z3791⟩,⟨Z830,Z1808,(R u127 Z2850 127),Z3948⟩,⟨(R u21 Z1079 21),(R u36 Z2022 36),(R u127 Z3294 127),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1144 21),(R u106 (R u74 Z2147 74) 106),Z3331⟩,⟨Z405,(R u21 Z1449 21),Z2387,Z3620⟩,⟨(R Z692 u10 10),(R u127 Z1597 127),(R Z2644 u123 123),Z3874⟩,⟨Z927,(R u101 Z1889 101),(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1202 56),(R Z2217 u123 123),Z3439⟩,⟨(R u106 (R u74 Z500 74) 106),Z1503,(R u79 Z2426 79),Z3670⟩,⟨(R u79 Z775 79),Z1656,(R u37 (R u21 Z2716 21) 37),Z3909⟩,⟨Z980,(R u37 Z1915 37),Z3158,Z4014⟩⟩,⟨⟨⟨Z172,Z4148,Z172,Z172⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3519⟩,⟨Z541,Z1530,Z2483,Z3763⟩,⟨(R u79 Z807 79),(R Z1737 u42 42),Z2797,Z3933⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R u127 Z3245 127),Z4036⟩⟩,⟨⟨Z333,Z1341,(R u106 Z2356 106),Z3574⟩,⟨Z565,Z1553,(R Z2589 u122 122),Z3823⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1813 u100 100),(R (R u56 Z2880 56) u64 64),Z3954⟩,⟨(R u21 Z1085 21),(R u56 (R u36 Z2028 36) 56),Z3302,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),Z2052,Z3317⟩,⟨(R u79 Z346 79),(R (R Z1366 u28 28) u59 59),(R u106 Z2366 106),Z3598⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1580,(R Z2616 u59 59),Z3829⟩,⟨Z883,(R u36 Z1831 36),(R u57 Z2923 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4089,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1167 85),Z2170,Z3352⟩,⟨(R u74 (R u65 Z441 65) 74),(R u85 Z1478 85),(R u79 Z2412 79),Z3652⟩,⟨(R u74 Z703 74),Z1614,(R u36 Z2650 36),Z3879⟩,⟨Z936,(R u101 Z1895 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4001⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4133,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1219,(R u106 Z2250 106),Z3452⟩,⟨(R u106 (R u74 Z505 74) 106),Z1512,Z2439,Z3724⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3920⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R Z3183 u58 58),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z184,(R Z4157 u60 60),Z184,Z184⟩,(R u121 Z1271 121),Z2325,Z3546⟩,⟨Z546,Z1540,Z2488,Z3778⟩,⟨(R u79 Z812 79),Z1765,(R Z2802 u120 120),Z3941⟩,⟨(R u85 Z1068 85),(R u101 Z1998 101),(R u127 (R Z3258 u123 123) 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R u57 Z2080 57),Z3321⟩,⟨Z378,Z1384,(R u106 Z2372 106),Z3613⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1585 79),Z2627,Z3833⟩,⟨(R Z906 u20 20),(R (R u36 Z1842 36) u44 44),(R u57 Z2927 57),Z3985⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4094,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1180,(R (R Z2194 u44 44) u59 59),Z3403⟩,⟨(R u74 Z488 74),(R u85 Z1487 85),(R u127 Z2416 127),Z3658⟩,⟨(R u79 Z756 79),(R (R Z1632 u28 28) u64 64),Z2677,Z3899⟩,⟨(R Z959 u20 20),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4138 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1230 u120 120),Z2259,Z3491⟩,⟨Z516,Z1516,(R (R Z2460 u44 44) u64 64),Z3755⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u56 Z2765 56),Z3924⟩,⟨(R Z1040 u92 92),Z1957,(R Z3205 u122 122),(R Z4027 u20 20)⟩⟩,⟨⟨Z285,Z1288,Z2339,Z3563⟩,⟨(R u79 Z551 79),Z1545,Z2537,Z3784⟩,⟨Z819,(R u36 Z1774 36),(R u56 Z2813 56),Z3945⟩,⟨Z1076,(R u36 Z2016 36),(R u127 (R Z3263 u123 123) 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4076 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3326⟩,⟨Z402,(R (R Z1392 u92 92) u123 123),Z2379,Z3617⟩,⟨(R u79 Z657 79),(R u127 Z1592 127),Z2639,Z3866⟩,⟨Z923,(R u37 Z1875 37),(R u121 Z2940 121),Z3989⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,Z2201,Z3434⟩,⟨(R u74 Z496 74),Z1496,(R u79 Z2421 79),Z3665⟩,⟨(R u79 Z772 79),(R Z1653 u92 92),(R (R Z2699 u100 100) u120 120),Z3903⟩,⟨Z970,(R u37 Z1910 37),(R u121 Z3138 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4143,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u57 Z1239 57),Z2268,Z3505⟩,⟨Z528,Z1521,Z2478,Z3760⟩,⟨(R u79 Z804 79),(R u36 Z1724 36),Z2770,Z3930⟩,⟨(R u21 Z1057 21),(R u37 Z1972 37),(R Z3210 u122 122),(R Z4032 u20 20)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2349,Z3569⟩,⟨(R u79 Z557 79),Z1550,Z2570,Z3792⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u127 Z2852 127),Z3951⟩,⟨(R u21 Z1080 21),(R u56 (R u36 Z2023 36) 56),(R u127 Z3296 127),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4085,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),(R u106 (R u74 Z2152 74) 106),Z3333⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),(R (R Z2406 u15 15) u63 63),Z3632⟩,⟨(R Z694 u10 10),(R u127 (R u79 Z1598 79) 127),(R Z2645 u123 123),Z3875⟩,⟨Z929,(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4127,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u20 20),(R Z2219 u123 123),Z3441⟩,⟨(R u106 (R u74 Z501 74) 106),Z1504,(R u127 (R u79 Z2427 79) 127),Z3716⟩,⟨(R u79 Z776 79),(R Z1657 u92 92),(R u37 (R u21 Z2719 21) 37),Z3913⟩,⟨Z982,(R u101 Z1932 101),Z3178,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z173,Z4149,Z173,Z173⟩,(R u57 Z1251 57),(R u37 Z2281 37),Z3521⟩,⟨Z542,Z1533,Z2484,Z3764⟩,⟨(R u79 Z808 79),(R u106 Z1755 106),Z2798,Z3934⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R u127 Z3246 127),Z4037⟩⟩,⟨⟨(R u79 Z334 79),Z1358,Z2358,Z3575⟩,⟨(R (R Z587 u10 10) u44 44),Z1554,(R Z2591 u122 122),Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1814 u100 100),(R (R u56 Z2881 56) u64 64),Z3955⟩,⟨(R u21 Z1086 21),(R u36 Z2029 36),Z3303,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
