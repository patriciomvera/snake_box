import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2722851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455917625396) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 7449747535) (lf 4169459615997977296944)) (node (node (lf 684626317392527492) (lf 15772450916) (lf 684626317392527492) (lf 684626317392527492)) (lf 132504104607919) (lf 122610110881991) (lf 69827243532351)) (node (lf 47830433718279) (lf 12685107381) (lf 17248788697) (lf 3326251)) (node (lf 999903581216882830) (lf 1026932878448541828) (lf 136905372803303) (lf 98966247473176))) (node (node (node (lf 2483101701) (lf 16643981366) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 16040714383) (lf 811091)) (node (node (lf 97316511015049) (lf 139654083887216) (lf 97316511015049) (lf 97316511015049)) (lf 3691405331) (lf 14564368537) (lf 141304358969585)) (node (lf 18143619768341) (lf 140200686117051) (lf 59930162520101) (lf 3293515)) (node (lf 303139) (lf 963883583311200390) (lf 1007723) (lf 12080021539))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 5704933395) (lf 16712130791)) (node (lf 7748434236364146507923) (lf 103366241173668) (lf 6241869909) (lf 3187075)) (node (lf 972861642219094152) (lf 106115691421873) (lf 1062977070777794724) (lf 3342701)) (node (lf 99517145063557) (lf 745539) (lf 15906676941) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 125358553464916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 50583239688212) (lf 2056411)) (node (lf 5704687637) (lf 16845873339) (lf 1827035) (lf 3178789)) (node (lf 6241624097) (lf 1859779) (lf 9076870068535266164902) (lf 9664118800)) (node (lf 127005338427527) (lf 6241755205) (lf 132507192058063) (lf 14228455508)))) (node (node (node (node (lf 1106053) (lf 136351522422836) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 7449862223) (lf 132507191877809)) (node (node (lf 95117487743109) (lf 15435915366) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833321) (lf 8191327264458147414166) (lf 69827176415294)) (node (lf 10256632912558071889926) (lf 12685058221) (lf 17248755921) (lf 3309875)) (node (lf 4362346513) (lf 6912860231) (lf 132506789388457) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (lf 3020201997) (lf 7583965261) (lf 2056439)) (node (lf 7674638247921714299016) (lf 12550824083) (lf 1794139) (lf 17249067201)) (node (lf 17593863946260) (lf 17114325179) (lf 486445941139456036) (lf 3227987)) (node (lf 1351843) (lf 4765294601) (lf 2056427) (lf 12885426211))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 102157552558725185994768402) (lf 16577781975)) (node (lf 46730922074131) (lf 103366241058964) (lf 14832853205) (lf 3260675)) (node (lf 1270064576834265106) (lf 1153027620231151776) (lf 56631493189671) (lf 3309935)) (node (lf 125906229436549) (lf 1794253) (lf 1957999) (lf 1925283))) (node (node (node (lf 13745036271621) (lf 131955623329876) (lf 13745036271621) (lf 13745036271621)) (lf 8781505959783715618958) (lf 990910679573217428) (lf 16846119099)) (node (lf 117110136283283) (lf 16845856923) (lf 17114587343) (lf 3326245)) (node (lf 414348759649124364) (lf 5167947781) (lf 66527500755045) (lf 116557896908816)) (node (lf 1035923583015338118) (lf 14027432133) (lf 132507191861423) (lf 1376363)))) (node (node (node (node (lf 1204359) (lf 1597494) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 14966989007) (lf 9445818464107210014896)) (node (node (lf 11745239183) (lf 139653412798566) (lf 11745239183) (lf 11745239183)) (lf 132504104607913) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (lf 118207768879251) (lf 69823350956091) (lf 1153043565163184288) (lf 3178821)) (node (lf 1319065) (lf 56630687948871) (lf 1080992019110461608) (lf 126454038577176))) (node (node (node (lf 13221568645) (lf 12885778496) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 14027448465) (lf 2056419)) (node (lf 1204243) (lf 29140480991253) (lf 4501428942933745877018) (lf 2105585)) (node (lf 88520954929301) (lf 35738356260897) (lf 130307766132933) (lf 3293535)) (node (lf 1351717) (lf 43985163288584) (lf 62129722466349) (lf 1335363))) (node (node (node (lf 10134560903) (lf 1925315) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 14698602707) (lf 140754200477912)) (node (lf 1677893637) (lf 34088551858214) (lf 14832804045) (lf 3178761)) (node (lf 119859250946194) (lf 1597507) (lf 468430992672604198) (lf 3219847)) (node (lf 1368103) (lf 1925327) (lf 69826572574799) (lf 16644333688))) (node (node (node (lf 9739988966106397196292) (lf 126458199326806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62126769446957) (lf 1761367) (lf 15906611389)) (node (lf 117110136283269) (lf 4362575931) (lf 140202699579599) (lf 3260711)) (node (lf 12819112087) (lf 46734412128261) (lf 8121032807) (lf 9664552976)) (node (lf 97318121808009) (lf 15906480325) (lf 140203773255855) (lf 17047027838)))) (node (node (node (node (lf 1597587) (lf 15435874358) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 113811198697607) (lf 16644923512) (lf 113811198697607) (lf 113811198697607)) (lf 3691421747) (lf 16711885015) (lf 17249067257)) (node (lf 14429642899) (lf 69823216705591) (lf 6913040483) (lf 3162443)) (node (lf 10805780625) (lf 118211393151111) (lf 1925227) (lf 136349643374616))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 1080978823360118928) (lf 1859763)) (node (lf 10403094675) (lf 29140413874196) (lf 14698569883) (lf 141303956250817)) (node (lf 119307280490633) (lf 35738289143840) (lf 1062977070778040516) (lf 3342691)) (node (lf 10773132750418740527108) (lf 647245) (lf 132507057823949) (lf 14362001443))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 50583239802948) (lf 8523833435)) (node (lf 46730922074117) (lf 4228358203) (lf 1576312102422495310) (lf 3211543)) (node (lf 2214764557) (lf 811075) (lf 9076870068535266394310) (lf 83572547584016)) (node (lf 10847144907794593103878) (lf 1679437) (lf 110620845065368920025317422) (lf 1376310))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783081) (lf 51682885648454) (lf 137454792966332)) (node (lf 1237015) (lf 4362575917) (lf 14967087321) (lf 3195179)) (node (lf 999887088542466190) (lf 117111747289221) (lf 8121098345) (lf 139647641436176)) (node (lf 792726454291169416) (lf 15906480269) (lf 62129856946225) (lf 13087703092))))) (node (node (node (node (node (lf 548869) (lf 12080472116) (lf 548869) (lf 548869)) (lf 1044931881915941000) (lf 6375989319) (lf 508967238012370992)) (node (node (lf 756683911430455428) (lf 131956697071716) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030849681) (lf 119311441649815) (lf 69826438225983)) (node (lf 47832447000599) (lf 106115557138605) (lf 14832836769) (lf 3178801)) (node (lf 1318945) (lf 1026937276495052932) (lf 132506789404841) (lf 10200989720))) (node (node (node (lf 4630585349) (lf 17046683702) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 8781650092566125265038) (lf 811059)) (node (node (lf 114908697059465) (lf 139654620758136) (lf 114908697059465) (lf 114908697059465)) (lf 92484965266054652776169490) (lf 136903762026649) (lf 17249067257)) (node (lf 13745439023113) (lf 12953575599) (lf 55531981545509) (lf 3342667)) (node (lf 319523) (lf 1035941177349128326) (lf 1941739) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 15301640259) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 6107619411) (lf 16712130775)) (node (lf 1220629) (lf 103366241173652) (lf 6241820749) (lf 3195139)) (node (lf 972865490711134344) (lf 141300197744817) (lf 1892455) (lf 3211631)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 15906676909) (lf 15436374118))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 117112149942421) (lf 2056379)) (node (lf 46732801122309) (lf 12819325083) (lf 14967038159) (lf 3195173)) (node (lf 4093812749) (lf 1613893) (lf 9076870067985174806694) (lf 105562780467216)) (node (lf 783718705347707014) (lf 7315497029) (lf 132507192058031) (lf 14362673238)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 7449731087) (lf 132507057856721)) (node (node (lf 112161729937549) (lf 15772467302) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766673) (lf 9076798002144061571222) (lf 69826371108926)) (node (lf 10256777027746147745798) (lf 864795044787683500) (lf 1153043565163249872) (lf 3211583)) (node (lf 35736342700049) (lf 6912925767) (lf 136904835899561) (lf 116558433779736))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 7583965201) (lf 2023651)) (node (lf 7674638256168252850316) (lf 837768498751226002) (lf 6376104027) (lf 17249018097)) (node (lf 13745371906056) (lf 17114325167) (lf 3984965149814424109092) (lf 3211615)) (node (lf 1368227) (lf 5436399625) (lf 1941613) (lf 12886237248))) (node (node (node (lf 4764917767) (lf 876611) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 14430150867) (lf 2039929)) (node (lf 3556941843) (lf 34638307680279) (lf 14832804045) (lf 3293443)) (node (lf 12550627475) (lf 9445602264933595480224) (lf 61029808136231) (lf 3342703)) (node (lf 6641602578041397330052) (lf 1925325) (lf 69826572574823) (lf 16107044899))) (node (node (node (lf 1140924421) (lf 136353669906516) (lf 1140924421) (lf 1140924421)) (lf 1450033) (lf 972894631594852500) (lf 16846266557)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 1827023) (lf 3162407)) (node (lf 10805797015) (lf 6778691653) (lf 7047274597) (lf 117657408552976)) (node (lf 97318121824421) (lf 14832771277) (lf 140203773452495) (lf 1925288)))) (node (node (node (node (lf 1335431) (lf 14227767350) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 13892722831) (lf 16107044971) (lf 13892722831) (lf 13892722831)) (lf 132503030800529) (lf 14564384981) (lf 9445881521099197104318)) (node (lf 10268893319) (lf 35738356211759) (lf 1153043564894748832) (lf 3342661)) (node (lf 12953329809) (lf 56630687883271) (lf 1117020816129425576) (lf 10201423896))) (node (node (node (lf 10000375941) (lf 15772155968) (lf 10000375941) (lf 10000375941)) (lf 11879686285) (lf 16174948557) (lf 2056403)) (node (lf 1543675923) (lf 33538661720085) (lf 14967087323) (lf 17248952513)) (node (lf 88520954929289) (lf 35738356162593) (lf 130307766132901) (lf 3318163)) (node (lf 29140078338053) (lf 57179302821896) (lf 13429734148749316948012) (lf 1597603))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 4058562945784431820814) (lf 14430134419) (lf 136905708339416)) (node (lf 3556974613) (lf 34088551858198) (lf 1826911) (lf 3211529)) (node (lf 2214813717) (lf 565315) (lf 495453140528185382) (lf 3277179)) (node (lf 56628540203047) (lf 1794243) (lf 69826572574767) (lf 17046683683))) (node (node (node (lf 84122371432583) (lf 14362173526) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 52232641470535) (lf 140754267504860)) (node (lf 810731505810817156) (lf 4094124085) (lf 14967038159) (lf 3309863)) (node (lf 12819112079) (lf 55531042021381) (lf 66528037642341) (lf 15771762704)) (node (lf 128104984289445) (lf 13758931085) (lf 8855513644349823500462) (lf 12080037940)))) (node (node (node (node (lf 873787397950718084) (lf 876598) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 13893165199) (lf 1007715)) (node (node (lf 13892968591) (lf 17046683755) (lf 13892968591) (lf 13892968591)) (lf 3959857203) (lf 14564384921) (lf 17249067249)) (node (lf 14429642887) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 12953329817) (lf 127007486173319) (lf 893035) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 1728595) (lf 1728691)) (node (lf 10403111059) (lf 32988905898004) (lf 16846119067) (lf 17249018049)) (node (lf 720660063086346376) (lf 292768064666468384) (lf 1062977070778040484) (lf 3178861)) (node (lf 10773348923200854310916) (lf 630851) (lf 16175177933) (lf 14362632278))) (node (node (node (lf 11208417415) (lf 17046683715) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 50583239802900) (lf 8523833403)) (node (lf 46732801155093) (lf 4501284810151336230938) (lf 1576329145188302926) (lf 3277079)) (node (lf 4093911061) (lf 1614019) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 96218610196615) (lf 5436448837) (lf 110621361578709332567638062) (lf 12886278208))) (node (node (node (lf 92918464454789) (lf 139652339056726) (lf 92918464454789) (lf 92918464454789)) (lf 97318524493969) (lf 51682885648406) (lf 140753327849660)) (node (lf 30238247673875) (lf 4094074925) (lf 14967054545) (lf 3244331)) (node (lf 999903581619568790) (lf 125907840311429) (lf 132506789404901) (lf 10200834072)) (node (lf 1044931881915957412) (lf 1695823) (lf 62129856716849) (lf 116560312827956))))) (node (node (node (node (node (lf 155655) (lf 15772057652) (lf 155655) (lf 155655)) (lf 385069) (lf 7449731143) (lf 508966138500743216)) (node (node (lf 1155085) (lf 136354743648356) (lf 1155085) (lf 1155085)) (lf 106114751766697) (lf 135804250415255) (lf 69827176546398)) (node (lf 47832446984211) (lf 12953559221) (lf 17248788689) (lf 3211569)) (node (lf 2214797329) (lf 1630279) (lf 136904835915945) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 1712209) (lf 679987)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 16711884953) (lf 17249067249)) (node (lf 18143619768329) (lf 140200686117039) (lf 59930162274341) (lf 3211601)) (node (lf 417827) (lf 1035945575395639430) (lf 1958123) (lf 442403))) (node (node (node (lf 2617319431) (lf 15302418532) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 5839151123) (lf 17114783975)) (node (lf 1677893651) (lf 99517749035156) (lf 14832853205) (lf 3227907)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 61029942616103) (lf 3244399)) (node (lf 125905424130181) (lf 1695949) (lf 15906480301) (lf 1925155))) (node (node (node (lf 1140924423) (lf 14227955796) (lf 1140924423) (lf 1140924423)) (lf 16040583343) (lf 121510330671253) (lf 17114816731)) (node (lf 99516071190675) (lf 16845889723) (lf 17114587351) (lf 3227941)) (node (lf 6241624085) (lf 5704884293) (lf 1908841) (lf 9664225296)) (node (lf 1035923583082487970) (lf 7315628109) (lf 140203907735759) (lf 15302197348)))) (node (node (node (node (lf 1335429) (lf 12885426230) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 4058707078566841466894) (lf 132507057660081)) (node (node (lf 112161729912964) (lf 131956831289446) (lf 112161729912964) (lf 112161729912964)) (lf 132504104607917) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 10256777044238822162438) (lf 1564735) (lf 999920078052524192) (lf 3244351)) (node (lf 10805780625) (lf 5839052807) (lf 136905372803241) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 12396716465226540220432) (lf 2023635)) (node (lf 7674638256168252850312) (lf 1482805) (lf 6376087635) (lf 2105593)) (node (lf 17593863946248) (lf 1144019871287689390) (lf 468429893160960036) (lf 3244383)) (node (lf 1466531) (lf 5436383241) (lf 62129722662989) (lf 548899))) (node (node (node (lf 4765048839) (lf 1925187) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 14698586323) (lf 1153058410315186392)) (node (lf 5704425491) (lf 30239992635415) (lf 1810645) (lf 3326211)) (node (lf 14698111123) (lf 1153027620231053472) (lf 495453140528414790) (lf 3252619)) (node (lf 8412490009117514285188) (lf 1695939) (lf 62129856897103) (lf 16107462768))) (node (node (node (lf 1677795333) (lf 139652204838996) (lf 1677795333) (lf 1677795333)) (lf 35737416622097) (lf 990909030104334484) (lf 17248919741)) (node (lf 117108257235077) (lf 1548349) (lf 2089183) (lf 3211559)) (node (lf 10805797007) (lf 5704818693) (lf 66528037642343) (lf 125353990062096)) (node (lf 97318121824393) (lf 15906513101) (lf 140203773452463) (lf 16107503728)))) (node (node (node (node (lf 1597575) (lf 14362001462) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 14027448463) (lf 9445818464107209818288)) (node (node (lf 11745222791) (lf 16108052592) (lf 11745222791) (lf 11745222791)) (lf 8855234388183685070992) (lf 136903762043093) (lf 9445881518900173848766)) (node (lf 14429659287) (lf 69823350956087) (lf 1153042465383121056) (lf 3211591)) (node (lf 1319057) (lf 98531217821735768159698950) (lf 1117024664621465768) (lf 15771828248))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 14027432081) (lf 2056371)) (node (lf 3025491222364862709779) (lf 32988906012708) (lf 14832853147) (lf 2105537)) (node (lf 119307280507017) (lf 35738221944865) (lf 128108474179749) (lf 3342687)) (node (lf 55528894341157) (lf 57179973926920) (lf 13429720636300764741676) (lf 14227767331))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 1744981) (lf 140754200363224)) (node (lf 5704458261) (lf 30239925518358) (lf 69825364451415) (lf 3244301)) (node (lf 4093911067) (lf 581699) (lf 131407277777095) (lf 3309947)) (node (lf 56628540137479) (lf 1925339) (lf 69826438291535) (lf 17046986878))) (node (node (node (lf 92918464454791) (lf 15772336214) (lf 92918464454791) (lf 92918464454791)) (lf 11215908654132681342992) (lf 52232641470487) (lf 140754267504828)) (node (lf 954846693886673028) (lf 35738221977645) (lf 17114587351) (lf 3326247)) (node (lf 14966841495) (lf 97926681115943859833552900) (lf 7584161893) (lf 131951059927056)) (node (lf 128104447385737) (lf 15906611405) (lf 9372026984762365821102) (lf 105565196386356)))) (node (node (node (node (lf 1089541) (lf 1925174) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 16040845519) (lf 1007699)) (node (node (lf 927837190414786694) (lf 17047576702) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 136903762043033) (lf 2105599)) (node (lf 963853893275631750) (lf 11732417495893935570990) (lf 15504023779) (lf 3244363)) (node (lf 12953329809) (lf 127008023044231) (lf 909419) (lf 1376291))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 5839167571) (lf 1126035161941164210)) (node (lf 12013756563) (lf 99517816152213) (lf 9224371956933029675162) (lf 17248952513)) (node (lf 7969714099905612644488) (lf 35738289045536) (lf 1044961022799544484) (lf 3244397)) (node (lf 99517413531813) (lf 745549) (lf 16175177901) (lf 15301640227))) (node (node (node (lf 13355901063) (lf 17047249022) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 46734747664404) (lf 13946306040904549089338)) (node (lf 3556941829) (lf 12819341499) (lf 14967070935) (lf 3244315)) (node (lf 6241394709) (lf 1630403) (lf 8781695141208057757862) (lf 11275468816)) (node (lf 127005338443943) (lf 6241787981) (lf 110621361574202983892762670) (lf 1376323))) (node (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849705) (lf 47834259308566) (lf 2089087)) (node (lf 47830433718291) (lf 106115557187765) (lf 17248805081) (lf 3260715)) (node (lf 999903581619568782) (lf 125908377182341) (lf 136904835916005) (lf 10939990040)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 508967238281003088) (lf 117659824472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131953475846196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 5302181903) (lf 132507192107217)) (node (node (lf 9887797121270329483268) (lf 139653278580836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390276241) (lf 9076798002144061571270) (lf 69827176546366)) (node (lf 47832446984199) (lf 12953559213) (lf 17248788641) (lf 3244337)) (node (lf 4362346521) (lf 5839118407) (lf 136905372803301) (lf 10201096216))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 7583965263) (lf 67076786634802)) (node (lf 7674566190327676371080) (lf 12148170899) (lf 1117012018962530456) (lf 141304358904001)) (node (lf 18143619751945) (lf 17114341567) (lf 486445941139456068) (lf 3293521)) (node (lf 811043) (lf 5436399685) (lf 1925347) (lf 1335350))) (node (node (node (lf 4764803079) (lf 15435874371) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 6107586579) (lf 17114783959)) (node (lf 29138736029715) (lf 846776247694688404) (lf 1810651) (lf 3252619)) (node (lf 1269787) (lf 1153027620231151792) (lf 61029808365607) (lf 3285391)) (node (lf 125906229502117) (lf 1679555) (lf 8855504637150434525356) (lf 1335403))) (node (node (node (lf 1677795335) (lf 15772319828) (lf 1677795335) (lf 1677795335)) (lf 16040452239) (lf 990910679573217476) (lf 17114816699)) (node (lf 117108257235091) (lf 12550824091) (lf 1827031) (lf 3309861)) (node (lf 270233571573268492) (lf 6778626117) (lf 62129454243941) (lf 13087408144)) (node (lf 8486285992611741450374) (lf 3984911095072614285324) (lf 140203907735727) (lf 15436415078)))) (node (node (node (node (lf 1597573) (lf 548918) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 14027448519) (lf 9445818464107210014928)) (node (node (lf 9731956871) (lf 136354877866086) (lf 9731956871) (lf 9731956871)) (lf 106114751733905) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (lf 10268893331) (lf 35738356244535) (lf 1153043565163249824) (lf 3350935)) (node (lf 12953329817) (lf 6912794631) (lf 1117024664621465828) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 16174948559) (lf 2023603)) (node (lf 7674638256168252833928) (lf 33538661834789) (lf 8255168603) (lf 17249018049)) (node (lf 17593863929864) (lf 1581121) (lf 486445941139210276) (lf 3277151)) (node (lf 1859747) (lf 57179973926980) (lf 62129722662957) (lf 1597475))) (node (node (node (lf 9597689991) (lf 1597547) (lf 9597689991) (lf 9597689991)) (lf 4228243471) (lf 14295916691) (lf 140754200477928)) (node (lf 46732801122323) (lf 34638307581975) (lf 1810637) (lf 3350935)) (node (lf 14698373275) (lf 1153027620096835744) (lf 495453140528414758) (lf 3187075)) (node (lf 8412526040113556504708) (lf 1794255) (lf 62129856897071) (lf 16643981347))) (node (node (node (lf 1677860873) (lf 125358687682646) (lf 1677860873) (lf 1677860873)) (lf 62126769446959) (lf 990910679573102740) (lf 17248788669)) (node (lf 117110136316053) (lf 35738222026805) (lf 14967070935) (lf 3227943)) (node (lf 12819112091) (lf 6778560517) (lf 7584161895) (lf 126453501706256)) (node (lf 128104984289447) (lf 14832738501) (lf 131407143362735) (lf 16644374648)))) (node (node (node (node (lf 1335443) (lf 15301640246) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 13892706439) (lf 16643981419) (lf 13892706439) (lf 13892706439)) (lf 1466419) (lf 119311441764505) (lf 9408965512754617893054)) (node (lf 118207768879239) (lf 69823350956079) (lf 1859683) (lf 3342663)) (node (lf 1581217) (lf 127008023109831) (lf 1117024664621449384) (lf 131951596797976))) (node (node (node (lf 13221601413) (lf 136352327729216) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 16174948497) (lf 1859795)) (node (lf 10134659219) (lf 32988906012692) (lf 14967070875) (lf 17249018097)) (node (lf 119307817394325) (lf 35738289143856) (lf 130307497435301) (lf 3195235)) (node (lf 55528894275589) (lf 57179973910536) (lf 16175177957) (lf 14228414548))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 51132995510293) (lf 2056315)) (node (lf 29138736029701) (lf 34088551759894) (lf 69825364418639) (lf 3162391)) (node (lf 6241624091) (lf 680003) (lf 131407143526599) (lf 3342715)) (node (lf 10846928735012479320070) (lf 1053962173398220994) (lf 69826438291503) (lf 12080971828))) (node (node (node (lf 92919001325703) (lf 131955757547606) (lf 92919001325703) (lf 92919001325703)) (lf 11216124826914795126800) (lf 52232641372183) (lf 140754267373756)) (node (lf 954862087049461892) (lf 4362575925) (lf 17114587343) (lf 3162411)) (node (lf 855771900466610318) (lf 125908377247941) (lf 8121032805) (lf 136349106503696)) (node (lf 128104984289417) (lf 14832738445) (lf 1974385) (lf 12080144436)))) (node (node (node (node (lf 1409359877) (lf 16107044918) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 14966972559) (lf 1007667)) (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 16711885013) (lf 17249067201)) (node (lf 1253401) (lf 12953575611) (lf 1876069) (lf 3260747)) (node (lf 1335331) (lf 1035945575865442498) (lf 876643) (lf 1376419))) (node (node (node (lf 7231862348606289805445) (lf 14362001475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 6107603027) (lf 17114800375)) (node (lf 14161240211) (lf 103915996881045) (lf 1810525) (lf 3162371)) (node (lf 972865490711134356) (lf 35738154827808) (lf 1062975421309026468) (lf 3309933)) (node (lf 125905692598437) (lf 647235) (lf 132507057627309) (lf 15302156388))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 414377900465750036) (lf 2089211)) (node (lf 5704425477) (lf 12685107355) (lf 17114587355) (lf 3277083)) (node (lf 4093911053) (lf 1728707) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 127004935774343) (lf 7315529805) (lf 140203907735783) (lf 1597608))) (node (node (node (lf 92919001391241) (lf 15301697636) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783057) (lf 51682885550102) (lf 69827243663455)) (node (lf 30238247673863) (lf 12953559227) (lf 14832836817) (lf 3309867)) (node (lf 999903581619536014) (lf 954875284410613892) (lf 128108608659625) (lf 11275534360)) (node (lf 1044928033423917192) (lf 6376005711) (lf 508967238281003056) (lf 125356405981236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e232ec5a10cb9 0x10f423d48a58716 0xc84192821c914f 0x22a630e86888643) (w 0xada455c6a90a29 0x22be14c88ad81b6 0x22c632384f1090d 0x1afc36086e10375)) (q (w 0x18e42ad48b3800e 0x40c09448b58c5e 0x22e62e58686916f 0xb1c0e181bd0b8d) (w 0x22ee31d846307e2 0x22f631686330d19 0x11a42db803b0701 0x1134330867308ce))) (q (q (w 0x2306037812c917f 0xf5a461c61f05a5 0x11ea462c4eb09c2 0x18cc23448c78c4a) (w 0xa6416948c98ce6 0x233632f86729197 0x122a467c43d08b5 0x234e08a88d18c8e)) (q (w 0x235608781130035 0x1226244862d091d 0xbdc247c0d3056d 0x1bc63a386f091af) (w 0x236640385b70ffd 0x236e43485b710c1 0x50a46ec6290ce5 0xc8c10e48df8322)))) (q (q (q (w 0x63c0a1431f863e 0x238e28c854c91c3 0x19da470c8e10fe9 0x11a2472c65f0d3e) (w 0x65c41b48e781de 0x23ae2db88cc91d3 0x1c6a476c7f10fca 0x12843f048ef8ea2)) (q (w 0x23ce32f867691e3 0x11e247ac30511c9 0x64409e48f7887a 0x197c184867691f3) (w 0xcac10e48fb8d3a 0x234627a88d091fb 0x208a47fc56d0c05 0x18842964901864e))) (q (q (w 0x20dc2c5882c9207 0x139c24549058fb6 0x242630e8684920f 0x10f422e490b88f2) (w 0x243e32f8674921b 0x23ca488c3150d11 0x1b6408449138d3a 0x245e31782c2922b)) (q (w 0xae248cc2850439 0x92c168491b8532 0xa441a7424b849e 0x18fc321887a849f) (w 0x247e27a8488923b 0x248640480ef10d5 0x21b2491c5b70cf5 0xb02492c80b01de))))) (q (q (q (q (w 0x3bc43449278386 0x1ccc3904929900e 0x24ae10483c30dfe 0x242a496c6430ca1) (w 0xd1a203c4070816 0xc1433b440b8522 0x63c193834c9217 0x24c61768676925f)) (q (w 0x1b3c3804933897e 0x112c23447018412 0x24de193817e926b 0xc140de8321068d) (w 0x24ee311852c9273 0x234a49ec6630439 0x172c34548d389ea 0x2506117821c927f))) (q (q (w 0x21663e888590035 0x193a4a1c5bb0cf5 0x66c3fa49458d32 0x25260cd882a928f) (w 0x252e0e182910405 0x25360d481ab03fd 0xcf24a7c5ab0cf5 0x13b40bf4951862a)) (q (w 0x255611a821c92a7 0x237a4abc4e70911 0x16dc307495981f2 0x257633084bc92b7) (w 0x142a4afc18f0275 0x189422e4961899e 0x1bfe37f820892c7 0x244a4b2c63f0ca1)))) (q (q (q (w 0x13b42894967899a 0x13b449b49698322 0x18a433b4937832e 0x1eec42088d492d7) (w 0x1edc46a496d822a 0xc5416b48d5907a 0x25c618a82d092df 0xada4b9c6690c79)) (q (w 0x187c48849758c4a 0x194a4bcc97112ef 0x197c346497b8c82 0x25fe3a686c492fb) (w 0x8724c0c0070df6 0x1c724c1c3010612 0x25fe1e1800712fe 0xad24c2c1d105a9))) (q (q (w 0x18c1d849878532 0x262e1b584589313 0x14ea4c6c1830159 0x188c168498f8b82) (w 0x264e14c82d09323 0xcb24cac575075d 0x265e0bf817905c6 0x149a366c6cf0d99)) (q (w 0x266622c86cf8c42 0x14e24cdc2370439 0x4724cec45906c6 0x195c344499f8176) (w 0xc544c949a1861a 0x2696330863c9347 0x193a4d3c0e108b5 0x13d434649a98c82)))))) (q (q (q (q (q (w 0x26b61b5882c9357 0xf5a4d7c35d0741 0x185c308840f0b7e 0x125432645bf86ba) (w 0x26ce333821c9363 0x26d630b826b067d 0x205c4dbc36b08c1 0x1b1c36280069373)) (q (w 0xae4312845a8d8b 0x25ce22889728d8f 0x205a4ddc36b0ffd 0x9ac19e49bd86d6) (w 0x27060ee821c937f 0x8224e1c0db1235 0xd8c29e49819302 0x1bec10449c58362))) (q (q (w 0x1c7638e83c28df7 0x26524e3c2fd0439 0x354230499586d6 0x272e139833c9393) (w 0x193a4e6c0db0571 0x2f415549cf8d56 0x2746037875c8557 0x1a224e9c5c30a75)) (q (w 0x1b409749d58c3e 0x1b0435f800693af 0x1b0606182c28d7f 0x26ca4ecc10308f9) (w 0x30c09449b38b52 0x277632f868e93b7 0xd7430b840f0741 0x277e14c82d48743)))) (q (q (q (w 0x78a4f0c6af0fb5 0xdf429e41e38356 0x2796312847c93c7 0x194a4f3c0d7025d) (w 0x9cc19f49e9892a 0x5f44cf817e93d7 0x27b61948696933f 0x194a4f7c4a30ca5)) (q (w 0x1e405349f1893a 0x27d603f80ac93e7 0xada4fbc41702fd 0x2e40bc49f981c2) (w 0x27f603183b493f7 0x122a4ffc0c308b5 0x23bc3954a018896 0x199c4f648ef8786))) (q (q (w 0x280e07c847c93db 0x1d82502c2730675 0xc0c4e34a0784e6 0x27d614989f4938f) (w 0x2762504c4a50ca9 0x187422e4a0b887a 0x283e21e847c941b 0x11ba508c4a50ca5)) (q (w 0x103c2864a1386c6 0x285e0c388b6942b 0x112c2354a1981aa 0x28760c183389437) (w 0x287e23e86210a99 0xd341a4827f138d 0x194431684669443 0xb02511c49f099a))))) (q (q (q (q (w 0x18bc512c6750a66 0x289e32a86510c52 0xd241a7828b0641 0x24b624c892c9453) (w 0x19d431a822f0581 0x10ac1da422f846a 0x28b604880ac9457 0x1942517c5cb0d09)) (q (w 0x17b410e4a31893e 0x28d635d892c9467 0x1a4251bc4e3090d 0x26b422e4a3989da) (w 0x28f628c854e9477 0x83c15281cd0581 0x28fe20c85f4841f 0xb12520c6210aa1))) (q (q (w 0x290e0758145005e 0x154a522c2810699 0x186c2a64a478b92 0x1fe440288c49493) (w 0xd3c146831e918b 0x139c2894a4b8692 0x10bc2718512949b 0x50c016813e949f)) (q (w 0x19042be865294a3 0x29562c0865494a7 0xd241a7828b063d 0x296631a82c294af) (w 0x117425f80c30cee 0x8d41a74a5b88b2 0x19dc1fa85030b8e 0x290423e4a5d8cea)))) (q (q (q (w 0x297e1c5847e9483 0xb22500c4931401 0x19d2530c02d005e 0x126c0a14a638b6e) (w 0x299e1c5887694cb 0x2502534c38b08f9 0x1542af494184ae 0xb24152894094d7)) (q (w 0x5fa536c34f0586 0x18e41604a6f812a 0x29ce1b183b694e3 0xb1253ac42b076d) (w 0x19242b14a778c72 0x29ee1f6851494f3 0x1a53ec3f90119 0x19142ad46cd8d9a))) (q (q (w 0x2a0628e8a7894ff 0x154a541c30d0691 0x7241624a858716 0x2a262178616950f) (w 0x2a2e21585cb0c05 0x289c11c84cf0b8d 0xb0431486750cee 0x17fa546c6510c5e)) (q (w 0xe2c4174a8f8b96 0x2a4e28c85509523 0x8e433d4a958716 0x2a662e58a84952f) (w 0x2a6e0cb831f0699 0x1d6254ec38b141d 0x13342344a9f8856 0x2a8e12d89b29543))))))) (q (q (q (q (q (q (w 0x872552c4d30a1d 0x1562553c30705fe 0x17242b14aa98a3a 0x2ab6018846a9557) (w 0x2abe31680ed028a 0x1a5434885e71365 0x19142ef89ed11fa 0xc0c146834e91fb)) (q (w 0x2ac6318853e93db 0xca43484ab38ce6 0x19d24d9c9b3043a 0xb0c53686350b46) (w 0x1a52536c3050692 0x792349c6930c52 0x16942f941e58356 0xe7e1ae839e8be7))) (q (q (w 0xdfa1d1c35d0745 0xd6c1c0437f86b6 0xe0e1ad83828703 0x79a0f4c1ab03d1) (w 0xd741d241e78356 0x17d62d285f4874b 0x7322e3c5a30b8d 0x6a40e541cd8352)) (q (w 0x73e0d481ce8397 0xaaa34ac6431361 0x190c4f442ab85ce 0x25060d489409363) (w 0x16d24f4c5a5147d 0x166c2d945b58b36 0x75e0d181d68b67 0xa8a0ecc1a303b1)))) (q (q (q (w 0xd5c22442a3834a 0xdd61a983748893 0x6e21cac3550729 0x16742ed41b98342) (w 0x17762ce85dc8bb7 0x146a2ecc59d0bb1 0x6840dd451b8b3e 0x28fe2b58a948377)) (q (w 0x8ba511c6ad1445 0x8442df422f8612 0x83e10c820e8b7f 0x22fa52bc19314ad) (w 0x168c45d48bf87a6 0x101e26b84069177 0x24e254ac56f1531 0x15bc54549398352))) (q (q (w 0x297635a8a5c9517 0x1a459c1a11165 0x1b0c00346cb8d96 0x1e36480068d87) (w 0x822364c6f70411 0x1bf410446f78df2 0xa8e38482a28413 0xf0a37cc7190785)) (q (w 0x1c7c1e146fd8e36 0x1c6639083c28e13 0x11221e1c7230785 0x1ce428d44498e52) (w 0x146e39b851a8e37 0x197238fc7530cb9 0x1d5432e47218eae 0x1b5e3a786d68cbb))))) (q (q (q (q (w 0x1b22375c74f0dd5 0x1d3c37c46c98e9e 0x1b8e3a886e28df3 0x1bda361c7510d85) (w 0x1d4437e46f78ea2 0x146e3a8851a8dfb 0x1bba372c74d0dc9 0x1d3422446ef8e9a)) (q (w 0x1e3a380068893 0x1c22104c7470411 0x1ccc39347098e8e 0x1c9e39987308e47) (w 0x1c62365c7330d95 0x1c3c37447198e66 0x1bd638786f48dd3 0x6a387c8510035))) (q (q (w 0xd7c00d43cd879a 0xd6e1ad801a86bf 0x6a394c7af0035 0xd4400d4731909e) (w 0xd761ae801a86a3 0x6a1b0c3610035 0xf4c00d43c7878e 0x1cce3ef801a87a7)) (q (w 0x6a39bc8450035 0x209c00d4739907a 0x1d3642e801a8e8f 0x6a3a7c8550035) (w 0x204400d47519082 0x1d56424801a8ea7 0x6a3abc7890035 0x1d9c00d47898ff2)))) (q (q (q (w 0x6600c83d68037 0xf5a3b3c7b307ad 0x541eb400f801e 0xf5e3e48766802b) (w 0xaaa387c7c90e1d 0x67c39442ab835a 0x1cc63e387308e53 0xd821a8c7b106a1)) (q (w 0x69c38d4361835e 0x146e0d3851a8e37 0x1cda399c79f0e65 0x1edc39c47378f7e) (w 0x1d1e3d587468e73 0x1d3a3a6c7d50e99 0x1eec3a8474f8f9a 0x1d4e3d387528ea3))) (q (q (w 0x1d5a3aac7c30ea9 0x1e8c3c447578efa 0x6e3ad801a8ecf 0x26023adc3c9117d) (w 0x21623c4c29d0536 0x226400780150032 0x198c144830a8f5f 0x16dc33d86730c32)) (q (w 0x13a400a47b38b12 0x8f433b47df89be 0x18cc408c5c70ff3 0x2324234846f07e2) (w 0xa6415b4827899a 0x210617b833e907b 0x1cca422c0e108b9 0x2002424c0e701da)))))) (q (q (q (q (q (w 0xe34362484f8716 0x214623d847f088a 0x215640385cb1001 0xb1242ec36b110d) (w 0x15dc44348bf8382 0x2ad62bb88169533 0x223255bc57710c1 0x19ca55cc5690ae6)) (q (w 0x10bc28548119022 0x119c1f888109577 0x2af626688cd0cbe 0x2a8a55fc5770ffd) (w 0xd8c2364aa38462 0x2b0e2e486869583 0x2b1631886570ac6 0x2ba563c29705a5))) (q (q (w 0xe41604ac9884a 0x87410782a51597 0xd3c1a4822f04ae 0x10fc4bf420f94da) (w 0x6c42964acd8882 0x116406186210592 0x8e42e34acf88c2 0x19d433b82c107ea)) (q (w 0xada568c6290c5e 0x8d449e4ad392c6 0x1a4249ec67b0cee 0xc141074ad58cbe) (w 0xe411c81cc841f 0x19dc31a82c10586 0x9fc10e4ad78cf6 0x3ec362428b8516)))) (q (q (q (w 0x2b6e2d683c295b3 0x1b6a56ec6350cf1 0xb1a086c10d000e 0x1cfc2da4ac7958e) (w 0xa84169473f8e32 0x1172570c0fb15bf 0x13d456a4ae38186 0x191c56a4ae58c8e)) (q (w 0x2ba61fa85c695cf 0x19da575c62505a5 0xc9c5734aed8cc6 0x232577c69f09ea) (w 0x134c3444af187e6 0x3a4078835095e7 0x2bde078846895eb 0x153257cc0c50d95))) (q (q (w 0x2bf628c8afb8b96 0x3c00a80190e8d 0x2c0630f82d095ff 0x227400780150e99) (w 0x2c1634f8ad49607 0x19e4583c4bf08b5 0x2c2e2d585fc9613 0x17f256cc0ff15b1)) (q (w 0xc341a54b0d8b96 0x9141238686961f 0xd5c1a984589623 0x914123868a9627) (w 0x2c5e34f890e962b 0x16ca58cc0c3025d 0x1be62cd86f90e76 0x2c4258dc3850769))))) (q (q (q (q (w 0x2c0612282431602 0x260a58ec69b12f9 0x2c7e0d585a504c2 0x2c86122824305ad) (w 0x14a2591c04b0aa1 0x10242a64b258a32 0x1245914b278806 0x2ca628c85269647)) (q (w 0x1be2595c983058d 0x18d433b4b2d87ca 0x2cc61828b2f858e 0x2cce2d0859d0d09) (w 0x2cd6188865b0d11 0x2cde41888f51135 0x149a59cc6230a4d 0x14645914b3b87ca))) (q (q (w 0x2cfe1768338967b 0xd6a5a0c5ab0ce5 0x16f40e64b43807a 0x6400a8736839b) (w 0x6a45a14b45801e 0x2d1e26984889687 0x20cc57f4b4981f2 0x2d2e0d8852e95ff)) (q (w 0x149a5a3c385168d 0x1a1a5a6c59b0b3e 0x17944be4b4f8cb6 0xc242de890e96a3) (w 0x23ce34d88f296a7 0x1d425aac69b16a5 0x21d400c800f002a 0x2d6621f845896af)))) (q (q (q (w 0xeca4bbc97705a5 0xe142444b5b86de 0x11ac1f7838096bb 0x2d7e00580e908d2) (w 0x26ca5b0c6630ce9 0x2d4c573897d04ca 0x2d961b183b296c7 0xe025b3c0151685)) (q (w 0x11ac1f78b69801e 0x645814b6b88d2 0x12542344b03913a 0x13d442d4b6d8896) (w 0xa34140821c96df 0x6b40d482c0851b 0x2d4e5a9832096e3 0xd740d689a507ad))) (q (q (w 0xc544bb4b7386c2 0x156413081e292ef 0x2b2c1614b758abe 0x2dde13285f29597) (w 0xd7a5bccae712fa 0x13444664b7b88a6 0xcac3474b7d8b76 0x7341604b7f8bce)) (q (w 0x18a431786751596 0x2e0620985f4839b 0x6025c1c0670259 0x2c4c41d418182a2) (w 0x2e1e27a8696970b 0xeba5c4c3f10701 0xeba5c5c35506a6 0x18c0fe4b8d8712)))))))) (q (q (q (q (q (q (q (w 0xc4c0e982d0971f 0x2e4e0ea82d49723 0x1bfc37d86cb15b2 0x10041fe854c972b) (w 0x2e5e1c283ae8803 0xe8a5ccc22b0371 0x15562aa8b9b8832 0x2e76321849d0ca1)) (q (w 0x42600386db0211 0x2325cfc10703b1 0x2e8605580ad0056 0x5ec0bc82630139) (w 0x2e8e1e784e104c7 0x25925d2c6ad0ca1 0xfdc04649658d46 0x29c05682330066))) (q (q (w 0x2e9e35a8a6c87ef 0x11ba5d4c6b10ce5 0x16dc3394bab899a 0x3dc0088082975b) (w 0x2ebe16f815081ef 0x241a5d8c36b0765 0x29aa5d9c49b022a 0x16ac2934a6b80a6)) (q (w 0x1f942b987ec976b 0x2ee634f89dc976f 0x19425ddc0790289 0x18fc3f84bbd8d5e) (w 0x6340898142977f 0xe242a64bc180e6 0x3943994bc38b9a 0x27b41908348978b)))) (q (q (q (w 0x2f262b887e6978f 0x5120e6c1cd15a1 0x4fa5e5c13f00a2 0x29dc29e4bcd822a) (w 0x2f462bc87ec979f 0x2f4e32085810c9d 0x193a5eac51d0a75 0x112c2464bd78b0e)) (q (w 0x3c4074873297b3 0x2f5e3558bd697b7 0x1a124e4c36b1391 0x101c2064bdd8ba2) (w 0x2f5a203c5d1070e 0x1c72206c5b711ba 0xe2c1da4bdf8dca 0x2f8e1b5852c97c3))) (q (q (w 0x1a4a53ac06f14e9 0x133433d4be584b6 0x2fa61b5845c97cf 0x14a2515c06f1455) (w 0x116a5f5c5190ace 0xb425f6c4ab095a 0x1d925f7c1a3034a 0x109421b83b100de)) (q (w 0x27625f8c35306aa 0x11725f9c35706aa 0x2fd61a9835701b6 0xd3c1a482e31281) (w 0x2fde06a845c9283 0x143a5fcc35306ae 0x147431e4bfb8d6a 0x2ffe18a885a97fb))))) (q (q (q (q (w 0x3006233803b08d1 0x1264601c6431749 0x301e0698128980b 0x20ea604c4250761) (w 0x2fcc41f4c0b88ba 0x303e06a88b6981b 0x1f72608c0b906a1 0xa643134c138b1a)) (q (w 0x305e1ac8357182b 0x301460684a50f0d 0x6442874c19901e 0x2fcc3c38c1b894a) (w 0x1ab460d4c1d8d5a 0x12d425b8c1c9837 0x203c602883f183b 0x30862f38692983f))) (q (q (w 0x308e349826702fd 0x1172608c0ed1821 0x384612c35306ae 0x30a641d87f7184f) (w 0xd4c615c0e11219 0x126c250883f1076 0x12dc25a819b17f6 0x210c4a58852985b)) (q (w 0x15dc2bc80630fba 0xd541d783b10aca 0x12dc288842506a6 0x239a4a5c19b096a) (w 0x1ad44a54c2f8942 0x307c42b8c2d0fee 0x30b62498c0c9297 0x2fe441d8af508d2)))) (q (q (q (w 0x20fa57ac4b50972 0x65c5fd4c3193b2 0x1fdc5fa883b185a 0x203c25a84b715ea) (w 0x123a4a5c94b0f0e 0x2fee33b8af585da 0x149a5ffcbff0671 0x16ac2db88430aee)) (q (w 0x211a616c35906a6 0xc542b4885b11fa 0x21343d883390a4e 0x16dc421835906a6) (w 0x19cc176823d0b56 0x12dc25d86b10cee 0x15cc2934c33896a 0x2ffa61ac35906a6))) (q (q (w 0x19e433982ed0d3a 0x20fc26d847897ff 0x216c3808ae70e6a 0xc4c18a830f04e2) (w 0x19b419c833f061a 0xd5c1df835505da 0x1eb61e0884b0f5a 0x2b401985090279)) (q (w 0x5340488351014a 0x1e1c07c807f0332 0xd5c1aa8bf308fa 0x10942bc8b8a8067) (w 0x48c0e18ac69097 0x15e41d987f70186 0x1e1c41d8bf508ba 0xd5c1aa849b0926)))))) (q (q (q (q (q (w 0x6542864ac786a6 0x20fc4258ac717eb 0x53c3b2821d0066 0xcf413582730fba) (w 0x244c33b885b062a 0x30d442185c30f5a 0x21343d88bff0b56 0x214c25a84b70976)) (q (w 0x57422e40339866 0x1434250883b1626 0xd544ec87871096 0x12d425b835306ae) (w 0x212c28647ad8306 0x61c3c3849b1097 0x12d425b87ad107e 0x10dc28847ad8306))) (q (q (w 0x1eb44298ac78d62 0xcc0c181890eca 0x215c40784b5096e 0xce4a58825183e) (w 0x1eb61ab83551405 0x1a324a5c1c30591 0x234a5ffc6450bbe 0x11a2469c44b092e)) (q (w 0x307e24d844b1822 0x214c3588c2d0ce5 0x211c2b8854d0b96 0x18a4323864910b6) (w 0x2852616c35906aa 0x18c6044a1589c6 0x454273813d0a1a 0x126c1a983550322)))) (q (q (q (w 0x20ec1a9835715c6 0xd5423e4c09983e 0x262409e4c1f86ae 0xd4c1aa890d0186) (w 0x11bc018813c9313 0x10944c4883b1822 0x1f43ee49898a1a 0x2434061813b186f)) (q (w 0x134c4c484a11076 0xd4c1ab835508f2 0x20fc0c88c1f01f2 0x1c9c32e49899812) (w 0xc3c16584db0c4e 0x5940ae8339062a 0xd5c1df890d170a 0x20ec1e0835906a6))) (q (q (w 0xf0621780188597 0xd54165c2cb08f1 0x1284234465d86ae 0xd4405c80bf0cba) (w 0x302441f8c1f1312 0x2e1232ec80f104a 0x156a4c4c4bf0942 0x13a43494b8583d6)) (q (w 0x6400783509813 0x30ee105808c9873 0xada61ec4cd0cb9 0x31060708c3f85ee) (w 0x12fc5894c438532 0x30f4622c83b1627 0x18c1d9465d8cba 0x2c4c266883a987b))))) (q (q (q (q (w 0x311e62187f69627 0x63c624c4a1027d 0x30dc4af4c4b8176 0xd441ab83551406) (w 0x19746228c111896 0x125c61b81449407 0xd440c78a03107e 0x19746228c111896)) (q (w 0x312e324848c9407 0x109442986bd0a21 0x18c1d983b10af2 0x66c07c84d30276) (w 0xd5441f847d08f2 0x30c24d835306ae 0xd4c1ab883b08ba 0x63c09f43b18942))) (q (q (w 0xd5423e80f9189b 0x20fa627cc1106ae 0xec46088c4f126a 0x2ec61b83509823) (w 0x66c1d8813f028a 0x20ec571865d1406 0x19741a983571822 0x104461c43b19406)) (q (w 0x1454287846f07d2 0x1976426819b0942 0x11b24a0c9410591 0x13b43494a038a6e) (w 0x197c18386749823 0x195c3134c378b86 0x6ea627c35906ae 0xa6424746e58dca)))) (q (q (q (w 0x1a342ab8b9a891f 0x20fc323863d0922 0x1a7432f84ed17e6 0x124c5fb883a8aaf) (w 0x2bea628c35306ae 0x122c32488470ada 0x2fcc41f84e718a2 0xf02629c35906aa)) (q (w 0x1ac4339850b0b76 0x314424586291626 0x214c606884d09ce 0x2fc2ab885b18a6) (w 0x1e1c40780bd0176 0x235a1e0c0330762 0x124c61845578532 0x235e1ab83551802))) (q (q (w 0x133446b844b1819 0x2fe43c348d786a2 0x12fc2dd867298ab 0x316662a883a98af) (w 0x316e5f98c51107d 0x3162483c0f9120d 0x203c1d8878711ae 0x2ebc33b43b18782)) (q (w 0x133460086330783 0x235e1a886ad093e 0x117a62cc2f70671 0x117e1a9835701c2) (w 0x117e22f8acb0fed 0xcda62ec65f16fd 0x313c3394c5f862a 0x117e25f845e98c3))))))) (q (q (q (q (q (q (w 0x354631c06f025d 0xba422f867698cb 0x20ec3568baf02a2 0xec442b803311ae) (w 0xb9c0a842e986a2 0x313a173c03305d2 0x10c428942e98532 0x235e0c7834888bf)) (q (w 0x2552626c4a51899 0x1ec41a4834f04ae 0x122a4aac197109a 0x2552627c643092a) (w 0x255635786750296 0x311a633c6ad0ced 0x2f4266883b0586 0x25544128c670172))) (q (q (w 0x311e579848a92ab 0xba616182e90fed 0xba25b6c4d116d9 0x2f64aa80b9017a) (w 0xba60c6807f0275 0x12944aac191027d 0x1932633c0bb0172 0xc5419c4c698c82)) (q (w 0x122c0c38b6f18d7 0x190c17680bb017e 0x2a82606cc0d0932 0x13cc00c4c6d893e) (w 0x27e441d8c4f16da 0x1fdc14c8bf3107e 0x1e1c6068825060a 0x2ec05e82ed18ce)))) (q (q (q (w 0x213417380b9017e 0xec442b8033101e 0x11a41f7846a8067 0x2f601881448177) (w 0x153205fc44b1861 0x11e441f42e78b92 0xd5c1aa84d309ce 0x45460f883e8763)) (q (w 0x1aec32a49f981f2 0x16143ee4b6d894a 0x304e6098654981b 0x20fa618c57d18d1) (w 0x162c3ee4c6789ce 0x31be0ca851298d3 0x31c6243805d0915 0x46c639c3990911))) (q (q (w 0x2dba63ac4cf002a 0x210c2b2835515fa 0x2dbe2c688530b16 0x1a6432f82e70d19) (w 0x190c1ac835510b6 0x214c5b78afd108e 0x1f742c5858d1086 0xd542b28c0d108e)) (q (w 0x3036321864e96df 0x31c263bc56f0a99 0x31e6321844b092a 0x31ee4298afb10b5) (w 0x124263ec4110029 0x1adc3264c7f8236 0x320e32184991903 0x190c642c4990ca5))))) (q (q (q (q (w 0x32262db853a990f 0x322e4c7837f0a79 0x1e1a5b7cb6f190d 0x32362528c8797e6) (w 0x2a3416f8c1d02a1 0x1952546c6ad109a 0x134c2854c1d8b0e 0x2a32648c425191f)) (q (w 0x323400886ad1826 0xe041f88672951b 0x13343288a230c52 0x2463486ad1447) (w 0x12dc60d4c13991a 0x19dc16f815101e6 0x44609864d0c52 0x2a343568c8d0012))) (q (q (w 0x14c43264a8d899a 0x209c4648bab0c5a 0x1ab46468a8d18da 0x16ec1c04a8d899a) (w 0x2ebc4914c138b6e 0x1334546875b1446 0x1ab464680090022 0x104421980149447)) (q (w 0x2a362878515096e 0x2fcc2698c1b0f0d 0x311441d835511ee 0x1a42511c83f1446) (w 0x18fc5bbc68d16ee 0x2dbc5118032975f 0x1dc1004a23901e 0xc7c537821c96df)))) (q (q (q (w 0x542537c84d0f62 0xd1225dc6630976 0x30bc6434c1b863e 0x8f40a8830b0972) (w 0x12ec33b867305be 0xcf2622c32f099a 0x134c4254c698312 0x6441ab835508f2)) (q (w 0x214c5f987870942 0xcc0088c450d62 0x13344078a2310ae 0x65c3d6817e9097) (w 0x5441918095096e 0x1ad433b82df154e 0x1ec4266884b104a 0xcc00884bb109a))) (q (q (w 0x1fdc1828940896f 0x66c61280c301c2 0x2fcc3c3884d0d6a 0xd541658c1e8f5b) (w 0x20ec3d6882506ae 0x31f2165c80f096e 0x19cc28a850f07e2 0x1eb63198676896f)) (q (w 0xf0625d86b50781 0x53c53783070ced 0xf0435a811b032e 0xf0600884e70976) (w 0x46c171809702fd 0x140c2678151002a 0xf04425c4b518ea 0xf06008884d09ce)))))) (q (q (q (q (q (w 0x212e00884e71095 0x214c2e08c351085 0xe6435885ab002a 0x314424486770cf2) (w 0x12ec0a8811b05be 0x2134425801109ce 0x30cc62988529097 0x12e40c388d110b6)) (q (w 0x1e1c1e088251096 0xf063c38c510236 0x212e314863318e1 0x215c16583c1107d) (w 0xf0640780331446 0x19ea4a0c6b11519 0x1a7463d4a6f94f6 0x64463a850f1282))) (q (q (w 0x15c41ac884d06aa 0x126c244839d108e 0x66c2874941822e 0xbdc41e4a7b8d6a) (w 0x12d46168c70951b 0x126c27389410972 0xcc165883f0782 0xce2019ca2310ae)) (q (w 0x15e442942cb830e 0xf062128bf11716 0x4ea25ac1910275 0x316c40744b98226) (w 0x3e403184b49283 0x117460f83b30186 0x20fc1a9835706aa 0x1e1c250883b0936)))) (q (q (q (w 0x70c16244b59282 0x15e435888529447 0x307e0e18c8897e3 0x262414c85b718c1) (w 0x15dc421857910a6 0x25043c384b517e2 0x307c3fb4941901e 0x15e442985651282)) (q (w 0x15c4423851d0fba 0x12d625a85771086 0x20fc2258b1908d1 0x6543b2806f17e6) (w 0x1f724a0c83b0306 0x1ac428a4989983e 0xb121e0c3c11633 0x20ec3ee81c315c6))) (q (q (w 0x12d41a9835711ce 0x239e4c486370c72 0x1e1c1e0894118aa 0xf0625a880f11ce) (w 0xf061e085890fb9 0x1e1a473c4e50a15 0xd544ec89418322 0x1bc4a0498986ae)) (q (w 0xefc3738723085a 0x109458c81b90776 0x149c5c583b30456 0xf0442185770a5a) (w 0xd641a9800306aa 0x2c4c2fb82ad096a 0xeee00a8c388007 0xeea1dfc5b716c1))))) (q (q (q (q (w 0x45c63943bb909a 0x14f2391c4e30783 0x13744ae49418a3a 0x20ec05f8aa092bb) (w 0x12d41ab835517f2 0x6640a240bf901e 0xecc21580630eca 0x15e41a983551716)) (q (w 0x1e1c0018853096a 0x1ad448540bf817e 0x2344629885a95c7 0x2c4e0c3812901f2) (w 0x1ad40ce828f069d 0x1d945898825060a 0xecc41f806f0896 0x3bc3c387dd13b2))) (q (q (w 0x15e41a9835706aa 0x2fc0618c0b0186 0xd4c1ab800310a6 0x30a4001c4b5101e) (w 0x137c33284bc817f 0x104420986928ecb 0x66c25b865c9627 0x11bc5508787089a)) (q (w 0xbb415b80c301a6 0x195c14c884d0cee 0x13ac27083ba896f 0x1e1c1f481910a1e) (w 0xadc06180d308de 0xa6425b882505ee 0x262463343bb982e 0xeee1dd85150a16)))) (q (q (q (w 0x13c20a80a304c5 0x14344fc8179027a 0x34c3c381910762 0x209417b82b70186) (w 0x12d401983bb0d6a 0xc3fb80bf0532 0xe05f84cd101e 0xce23386330ce5)) (q (w 0x1452027c3e907da 0xc5416940a38322 0x40c131c299017f 0xeee2768c6e8763) (w 0x9cc20ac42b0c05 0xc5d28856896b 0x19762c28652896f 0x172c1ac835518ed))) (q (q (w 0x1904423863f10b6 0x12de0018857096e 0x12dc429858d0ca9 0x1ab400188570fba) (w 0x215c60c800310ae 0x16344e740038006 0x1e1e34d8c5c896f 0x1502407c69b16c5)) (q (w 0x17a430849898362 0x27e608a813c939f 0x149a58cc3a3090d 0x2d861ac83530ad2) (w 0x24d25b1c0f905a9 0x122a49ac0ef092e 0x16ac3024b8b88a2 0xc3419b4bf18cf2))))))))) (q (q (q (q (q (q (q (q (w 0x2fe6358892297e7 0x197c2db869b0ce5 0x305e34c86509817 0x306629384bf1681) (w 0x286a60fc2b10c4d 0x13342334a1b892e 0x30a634e88cc984b 0x3bc1624c2d899a)) (q (w 0x70c07282c49867 0x2d462748b50986b 0x2bee1ac835515f5 0xbaa61cc5710a99) (w 0x8ac2d942eb8296 0x311646382d48b67 0x5400780190e71 0x3ac39c4c5190ce))) (q (q (w 0xe745bd4c5381ca 0x122e32484890916 0xb5418780b31301 0x17d24c0c2d11722) (w 0xa941604b7b84b6 0x9e448c4c558386 0x77413e82009233 0x3176322855898b7)) (q (w 0x156c2ae8649135d 0xf9425583c298c3 0xc6418d892a98cf 0x31be24f864c98db) (w 0x8dc639c03d0395 0x9340eb4c758a72 0x2f0a63bc54d0aa2 0x38c3664bc38ade)))) (q (q (q (w 0x643ab4c7b819e 0x31f63ca800f002a 0x27ea643c23f0155 0x11444ae49fb816e) (w 0xb8c0a8495d898e 0x323634e8a3885c7 0x2232649c6330c5a 0xb4a64ac5710af2)) (q (w 0x87264bc103118e 0x19dc339823d05ba 0xd401581f89933 0xe401681f88057) (w 0xd63c482b6805b 0x422171c2e302f1 0xaec14c829d0052 0x1bea084c457056e))) (q (q (w 0x10842f946e58dca 0x13423e442184ce 0x1f4a3c4c10705aa 0x68c16a4c9b92e2) (w 0x154264ec7a5034a 0x327e0d381a30716 0x22fa650c4a512c9 0x3ac3944ca381e2)) (q (w 0x61c0944ca581ca 0x32a6269847a994f 0x32ae21b81990159 0x24d2484c90908f5) (w 0x16dc5ea4cad899a 0x15c43de87c10386 0x2b923dec5650aee 0x25c45f787d3061a))))) (q (q (q (q (w 0xb12572c1a50346 0x329409f4caf8c76 0x3e44ac80770322 0x19d24acc79d193a) (w 0x1f2a64ec4cf0b8e 0x28e23dec7bd0af2 0xc343e987c10c8a 0x2fbc4b88657193e)) (q (w 0x69c0d281a30c4e 0x315452e41a7887a 0x24641a4824f05ca 0x1ea4182819b069e) (w 0x67c3ce87bd034e 0x12943e787a50f8a 0x126c3dc84a10f6a 0x326c3d441a792b2))) (q (q (w 0x69c172c6b50d3a 0x69e3d281a50346 0x1e940d281a305c9 0xb5408187b885cb) (w 0xb940d281a315ca 0x69e3d281a70ef6 0x1e945f781971505 0x69c3d4830505ca)) (q (w 0x71e0e389d2834f 0xb962ef864513b9 0x1a862c686a10c9d 0x25923dcc3f106fd) (w 0x18fc4a247bd8932 0x454528848a8f83 0x63c60d47cb8322 0x1f4e17e8c548f9f)))) (q (q (q (w 0x29124a2c185025d 0x2f1c4f689c70642 0x271e21f862692b3 0x1e840d080d30571) (w 0xae2522c1a5034e 0x1e840d081a501c2 0xbdc15a4a5d834e 0xae23d4c7a91507)) (q (w 0x69c3d081a1034a 0x2f1e06d845a95cb 0xaa4227814b0181 0x1f403b89190e52) (w 0x1f140cf813b068a 0xad4176879d031e 0x6840d28ae50186 0x69c3d08a5d0f6a))) (q (q (w 0x9ec51640c18ef6 0x3e406087a88297 0x68c5f782d5061a 0x69c3d081a1034a) (w 0x13343d68aa08183 0x3043d2419f8942 0x68620885148183 0x189a0d1c19b14f6)) (q (w 0x291406041a58cb2 0x69e32184b68183 0x1862154c03d06fd 0x29ba1a2c5bb0866) (w 0x2d742a84729899e 0x112c2498aa08ef7 0x1e8617683488f3b 0x146a38dc3590e35)))))) (q (q (q (q (q (w 0x112c627435986b2 0x1e9634f8c368a37 0x314a172c69b05c9 0x15a454947a981de) (w 0x1ed62b48b3c8f5b 0x1032027c3eb009d 0x160c62d440d8d56 0x29162cd8c668f8b)) (q (w 0x2bf23adc4c90eb5 0x15a45924a5d8ace 0x2a4e356865494df 0x2af249cc69f1271) (w 0x166c39f4abd8d3a 0x2b963238b788e7f 0x2d4a4acc6a712b1 0x18a456246a78d4e))) (q (q (w 0x101e26b8406958b 0x15762ae862b0ac1 0x2d7a2b0c2a71869 0x127c5494afd889e) (w 0x101e2138406964b 0x2be2407c647101d 0x280a57cc0c101a2 0x19dc33d8b2f0c66)) (q (w 0x2d4e00c8b66967b 0x2b3432c8c1f08b9 0x8ac01080450df2 0x1eb41d783b307be) (w 0x1464293852d14ba 0xae237cc0c10ad2 0x10f44c54b5d836e 0x2d9e34e897c96bf)))) (q (q (q (w 0x1f6a5bcc103114d 0xfc433d4bef8b1a 0x2c965f78b249837 0x20ac60fc38b1415) (w 0x193c3208643105e 0x20a43558bef101a 0xaa2592c785164a 0x14e429d8c3587de)) (q (w 0x2c92206c5b7081a 0x2c963558bef1412 0xe2c22280fd08f9 0x30de253850e97df) (w 0x1a1436585d30dfd 0xae430f829d0536 0x313e06085af0a4a 0x91c12289910a9d))) (q (q (w 0xf429a8380848f 0x26461c5854c8a6b 0x10ec5604c538a32 0x319e081812a98b7) (w 0x2d1264dc25b1701 0xc2433d4b459102 0x188422d4c9f8b7a 0x32c602281d6994b)) (q (w 0x11e407e839112fd 0x136a4bfc0c1114e 0x149a659c6fd0e56 0x32d631083670b5a) (w 0x32de08282a105a9 0xe1c47b83ff0769 0x2eee0758bba9973 0x32ee08880e5027d))))) (q (q (q (q (w 0x32f62bc85771105 0x7e24afc0ef12bd 0x16945194cbf83b6 0x149a519c6450ac6) (w 0x16ce310852d0b66 0x5400780190035 0x6842874cc18ee6 0x330e34c897c8343)) (q (w 0x331632384e50921 0x331e121824d0c05 0x30925eec61d17b9 0xc9c51c4cc98926) (w 0xb44024810a9997 0x17c244410b85a6 0x1542444ccd80b6 0x464245405180a2))) (q (q (w 0x333e00b800b09ce 0x14a41f185af1255 0x1a12668c0c10a5a 0x1a1a669c65909aa) (w 0xdc422e4cd59186 0x135426b892a99af 0x15dc1d74cd98182 0x22b614d88ac99b7)) (q (w 0x337621a8431001d 0x1afa640c6431901 0x30400346bf8182 0x1b0e06086c2800f) (w 0x1b32566c0c11599 0x30436246cd8182 0x1b2e06086ca8d8b 0x1c0237fc0c10dfd)))) (q (q (q (w 0x30437d47018182 0x1b2606086c88df7 0x82237bc0c10ded 0x30442842098182) (w 0x436060810c90a3 0x2b62495c0c11255 0x3045ca4ad98182 0x26060608980972b)) (q (w 0x422636c0c118d9 0x30401a41098182 0x31ee0608c7a806b 0x21e2060c0c10dc9) (w 0x1e32372c799092e 0x128e37284950946 0x1b962c2858b10f9 0x337e32986411031))) (q (q (w 0x338636586f303b1 0x75a671c6cb0dfd 0x2cc59186cb0de6 0x339e03f81f899cb) (w 0x75a674c6cb0dcd 0x330a675c6fb0dde 0x1a2a661c8230c7e 0x14645f14ced89ae)) (q (w 0x18fc320889099df 0x33ce36683c299e3 0x1e54353840b0efd 0x102e182869f0efa) (w 0x1a9e1fa84c718f9 0x171c10e87d30efd 0xd1c3be8795046a 0xfd434f86a70be2))))))) (q (q (q (q (q (q (w 0x102c47a8305162e 0x12cc27b8c7c8817 0xfd434f840b0d26 0xc9c1828b1711ea) (w 0x13de1f78c1a8817 0xbe100802f03f5 0x1e5a353c6350ce5 0x126c28a4a9f953e)) (q (w 0x6ac4e04b178336 0x122260dc55d1383 0x22ca67ac48b0746 0x33de15a82b7004a) (w 0x8d611e82350695 0x174434283ff0bf9 0x1174159852e99f3 0x11e267dc36b0aee))) (q (q (w 0x1c6a67ec4d7070e 0x33fe1c5838d18f6 0xc2a48ac6c31229 0xad2680c20b042a) (w 0xe742af4d03836a 0xfd41f6850c9a0b 0x34261b28cf29a0f 0x21d2685c0f108d9)) (q (w 0x3e426984e7114e 0x1faa0bbc17702fa 0x40c1694d0d8b0a 0xa443f54d0f8532) (w 0x1faa689c8951a23 0x16a433a4d15851e 0xaa429d4d178b46 0x169c2d183cb0a72)))) (q (q (q (w 0x344e2bc8d129a33 0x345a68dc055135d 0x2e121a0c3430682 0xd0e2d385a503e6) (w 0x2e162ad805f0ab1 0x1faa68ec5a70b4a 0x34862b18d1f83de 0x76263fc39d18fd)) (q (w 0x26bc2b14d23849a 0x349e3178aca9a4b 0x34a60a180b70289 0x4aa68acd150ee5) (w 0x188c4c84d2b81b6 0x34be26688669a5b 0x2074176883d01c2 0x168c34f88cd0cea))) (q (q (w 0x1a7c68b4d318b52 0x34c44024d33860a 0x3844674d319a66 0x33041358a8a9a67) (w 0xf2c1ea83d1051e 0xa4444a8d31113a 0xe2c1d74a8b8fd6 0x34d60ce85149a63)) (q (w 0x34365458d0d1115 0x34744d786bb1819 0xf442d28d0d0ab2 0x2a2c44586410b4e) (w 0xa3c04e899e981b 0xd041e8821703c6 0x15c02d817e933f 0x267e2698197133e))))) (q (q (q (q (w 0x1dca686c3850ab9 0xed43f5806f051e 0x303660688991a26 0x21d4081899f1889) (w 0x15640e88649103a 0x2a2c44585a70aba 0xf5463e85a50682 0x34524cfc3cb07a2)) (q (w 0x183c68ec8950856 0x16942d18c0d084a 0xf5463e899f070a 0x4b24cfc3cb07a2) (w 0x40c69bc06f030a 0xf5463e881d1a2a 0x348268ac3cb07a2 0x169c68a8b570c92))) (q (q (w 0x267c2d28a8b1116 0x267e1e583d107aa 0x34723d0c7a1115d 0x267c1c28c0d1a22) (w 0xf2c1e883d518fa 0x18944ec499f8d6a 0x168c29c4c0d85aa 0x16a43394d158b4e)) (q (w 0xc1468b4d1d8b46 0x14ec63985389a43 0x2db468988989a73 0x7ac29d4d13933e) (w 0xebc1c2855d1a77 0x169468a83630856 0x2a2c44585a70b46 0xf541e8828f1982)))) (q (q (q (w 0x30c5ae4d158796 0x1bfc0c786cb0276 0x227465b81070632 0x1664324864510ea) (w 0xb5407c82d1109a 0x30c50d4d3d8532 0x1ac1b18c4f10ce 0xebc4ca868300ca)) (q (w 0xe144d7889d076a 0x94469e85591772 0x77c40e829905a2 0x21342cc81d103da) (w 0x169c545888b0682 0x16bc301899f0b4a 0xa3c660842b0c0a 0x344c68a8b4504d6))) (q (q (w 0xf2c1ea8d11112a 0x73c0ff406b87a2 0x157463080550012 0xf442d2821100d6) (w 0x3454545888b0b4e 0x344444a82ad1a26 0x30c41e406b8fd6 0x30c29282b89437)) (q (w 0x3e41c2813b075e 0x169469e82d50ac6 0xd22627c2990b4e 0xa6415a82ed0d6a) (w 0x1354082847a9a23 0x1b0c37e8875088a 0x7642b186ed0c92 0xedc66d8065070a)))))) (q (q (q (q (q (w 0x313c68881b70a4a 0x16642d285d30ba2 0x10ac445884d0b4e 0x2ee2032c5af0b5a) (w 0x66c03245258c8a 0x22640fb81ef133e 0x149444e86030b0a 0xa3c660842b0c0a)) (q (w 0xa4444a826b0aca 0x1ac3f5857f168a 0x222c1e883cb07aa 0x20742d283411516) (w 0x394075870e80cb 0x17402c818080d7 0x3940a841818022 0x5fc04e80a10276))) (q (q (w 0xf4410d821702f6 0x267c0c7834107aa 0x294465d835c813b 0x1f2408a809d0902) (w 0xf444d7899f031e 0x2740328804813b 0x23dc2698180813b 0xe141a083d50436)) (q (w 0x222c04e839d10ea 0x257c40240a19516 0x17402a899f00ca 0x2760508867013a) (w 0x2862b18d1f0ab1 0x2a2c44585a70b4a 0xc1416141f7813a 0x201407781f70c5e)))) (q (q (q (w 0x2c220fbc99f00ca 0x10f418282c30186 0x16a4317864910ea 0x19440280a10b46) (w 0x2a2c44585a70b4a 0x1960fb8867013a 0x27602e8059132d 0x86c19683d50301)) (q (w 0x2e41ae40a1842e 0xbb468b41818076 0xd064ea82d083ef 0x16941e5c64516cd) (w 0x5ec05c81508903 0xbb40c180f90592 0xc5462f833d05ae 0x7ac240889d065a))) (q (q (w 0xf5410d821703a2 0x19441987eb04d6 0x40c57589d883d7 0x60c04e8c608903) (w 0x191444e8315067a 0x16940f5855b0aba 0x9ac2d383d1042e 0xcda0f5c0651066)) (q (w 0x194419826b05ee 0x2274322869692bf 0x16942d4830d062a 0x7ac4af8804933f) (w 0x7ae0328833133e 0x3945b380a106b9 0xb240c3879501d6 0xd0c2b182f7100a))))) (q (q (q (q (w 0x7bc2d387c90b4a 0x7ac19b82ed067a 0x20cc4cf826b0fd6 0xbdc40240a180ca) (w 0x2840f9862f0582 0x9ac0f5833705da 0x194419899f0fd6 0x7ae2258cc88143)) (q (w 0x7ce266844b1801 0x2272050c0a11039 0x187440e891109da 0x134c032883308f2) (w 0xe7443a80a1070a 0x1bb411386f68687 0x186c32c81d919a2 0x244402485d10ba6))) (q (q (w 0x25dc62f8b350d16 0x21342cc83150682 0x284269854304d6 0x22542bf88810aca) (w 0x1fac03288330b06 0x267c27a889c933f 0x13d40504a8b8142 0x31864bc889c989f)) (q (w 0x134c0328833189e 0x169c2ad81d10142 0x207454586490b4a 0xd0e1e88343135e) (w 0x1574519899f1139 0x86c3e485a50422 0x3182108c81d0b4e 0x8440e881ef18ba)))) (q (q (q (w 0x20cc2d385a5103a 0x28426987eb00ca 0x2e4449540a18686 0x19641ef822d0802) (w 0x180c5a7861f0c36 0x15b42e588b9151e 0x222c135884d0b32 0x19441983150142)) (q (w 0xa4c0c487728423 0x317c19e8211112a 0x194419826b062a 0x22e430d89908423) (w 0x84440e43438b96 0x219c21e8b08933f 0x16a416180c301de 0x4a2519c2ed0b46))) (q (q (w 0x28cc3ca81030d82 0x19441982ed0662 0x13b434e86928d83 0x2c2618685a51517) (w 0x31864cf8c4f913a 0x28cc660c1870f29 0x9ac630833d066e 0x227432388750c5e)) (q (w 0x31860328833133e 0x11ec31384af0e3d 0xb540ea86c5088a 0x82437d8519109a) (w 0xb3c4c0471f8b32 0x6d40db871f020e 0xcdc15a82b7061e 0x2e44135884d0b32)))))))) (q (q (q (q (q (q (q (w 0x20cc050888b0532 0x20cc17b871f80ca 0x6c45414cc980ca 0xa6466488810a76) (w 0x21d440e8c61100a 0x168c4cf889d0c8e 0x2a0e03288330b4e 0x6c415a82991039)) (q (w 0x169c2d182f70a76 0x20ca630c0651066 0x2272664c06505ee 0x2074668c315170e) (w 0x336e18685a50b52 0x2e1e2d285a9170d 0x344644e8c5f1039 0x9ac6648cdb066d))) (q (q (w 0x336e03288331506 0x20cc689c3151039 0x1c7c40e4d1580ca 0x21d44af8d151992) (w 0x1c7e630888119b6 0x16a44afc4ed0d2d 0x9ac5f98a830b4a 0x9ac68880651066)) (q (w 0x29a25f9c0651066 0xe2c2404c6181f2 0x28cc36087951993 0x6e2360c0a11116) (w 0x257c44e4a33804a 0x16942d4830d062a 0x4ec15e81fe92bf 0x60c07c81030f2a)))) (q (q (q (w 0x20cc135833d05a6 0x2074360829700ca 0x1c7c402887517e6 0x1dc6338794857b) (w 0x2984164870f0186 0xaf20f8c06303e2 0x1b0415381f112be 0x21d45f982ed103a)) (q (w 0x201454180651066 0xc3466841f18e3e 0x14a215ec5a50b52 0x1e52360c227045a) (w 0x1c7e0c1818714ca 0x61c38f81150f29 0x1c7e19e80651066 0x194419826b057a))) (q (q (w 0x257e0f88a83103a 0x61c3b9807f0f29 0x207415e833d0312 0x9ac54181f112be) (w 0x22720f8c0651066 0xaf615e83150c8e 0x16942d486471355 0xe2c4ec881c92bf)) (q (w 0x219c3ca8875087a 0x226424f84a50932 0x26ae050888b03e2 0x2a4a530c8a91149) (w 0x7c60f888991356 0x26ae03e81c103fd 0x29061c981071481 0xcda0f8c1f10fd5))))) (q (q (q (q (w 0xc3460841f783ee 0xbb433a4a658b4a 0x299413581f69507 0x7de34e80651066) (w 0x220428c85651321 0x163444a85cb0b16 0x7dc44e81f10fd6 0x12220f8c0a11116)) (q (w 0x301443a4a65822a 0xc544df41f183e2 0x7c41088898937f 0xb020f8c1f7113a) (w 0x7c43f541f78c5e 0x7b40f341f1903a 0x33340f4405380a6 0x85c272849303cf))) (q (q (w 0x20720f6c1f10142 0x7bc69d4211857a 0x28fc44081e5057b 0x7442d385a3042e) (w 0x2fce050888b03e2 0x7c42d385a30579 0x7b45f98874857b 0x220415e87ea83db)) (q (w 0x7964cf81e4857b 0x7b444e81f1042e 0x7940f841ed8142 0xe8a0f2c2170142) (w 0xe2c43a45a780be 0x13940f3499f8936 0x267c0f3c38b10ea 0x74410b82bd0f5a)))) (q (q (q (w 0x2274050888b03e2 0xc3438f42bd83ca 0x9ac2538647170e 0x192c10b81f100a6) (w 0x79444e81ed0142 0x14e0328833057a 0x74410b81e70f59 0x2274050888b03e2)) (q (w 0x3462029c05303ca 0x347c029888103da 0x173c495405383e2 0x1e5460f886680cb) (w 0x195443a84a5093e 0x2264050888b125a 0x7c440e81ef00a6 0x1fac02988990d5a))) (q (q (w 0x2860818a1e80a7 0x287a0f2c38b0b96 0x22742b7838b0b96 0x22544d487c11116) (w 0x168c2d280530c22 0x79e32a849910ea 0x79a0f6c0db17d1 0x1e5424c88750206)) (q (w 0x24320f3c6551412 0x7c606d81ef86d6 0x27c20f3c1e71039 0x3bc16142bd8c86) (w 0x79e35681e68e3f 0x314a3d6c6cb0de5 0x6c415d499f8b96 0x2e1e1c58a5c93e3)))))) (q (q (q (q (q (w 0x25925f9c36b0a4d 0x16141e88baf09f2 0x168c33981e70b1a 0x24b443a4baf8b52) (w 0x15945d7889d133e 0x162c44085851116 0x79e0f3858d112a 0xe024cfc0db15a5)) (q (w 0x1dca5d7c63b1946 0x1ab40f34ca380fe 0x16b449541e78fd6 0x13e43394cd18b5e) (w 0x344602c83a299b7 0x122268acaf51a2d 0xa6468a4d198926 0x1bea68acd21100a))) (q (q (w 0xe40e54d1f95b2 0x34ee17682b68397 0x149a69ec0fb0251 0x2b4a5ccc52d1732) (w 0x143269fc0db06d6 0x4326a0c4e70926 0x344c19c4d43853a 0x351e35888949a8b)) (q (w 0xe2c43381eb10e9 0xedc1da836306d6 0x109421b877300de 0x352e25f86729a93) (w 0x16244458d491101 0x184430a85650b06 0x169444a87eb1a8e 0x351e3ca80530b46)))) (q (q (q (w 0x1b326a4c311169d 0x313a6a6c0fd0202 0x325c40e4c4f9a26 0x3472627cc4f0f2a) (w 0x352c22d4d13899a 0x344c433843d01b6 0x20cc35a8d21100a 0x1e542d185a9189e)) (q (w 0xbb40cb834a989f 0x219c68ec81d115e 0x1ad46908d13100a 0x14c18682111066) (w 0x61c19e4d4b8f2a 0xbb433d4d4f8f2a 0x116c15b84bf1aa3 0x36c45489d51aa7))) (q (q (w 0x344c44e880510ce 0x20cc35a895f1a42 0x313c43a8d4b1a9e 0x257a6a5c7950b46) (w 0x1240ec495f8d3a 0x1bb440e83411186 0x1a2c59a85cb0dee 0x9bc13885990d12)) (q (w 0x257c44e82111a8e 0x14c1868d1c8423 0x1e5435a8d1310ce 0xf84111892a9a3b) (w 0x196432d82b70ba2 0x2754345845d08b6 0x2c5468e88a90d12 0x344c402886701b6))))) (q (q (q (q (w 0x84441986b51a42 0x313c43a895f113a 0x1e5442685991a96 0x9c419b42119a8e) (w 0x313e11285fc962b 0xd8c4864d1d8c06 0x79c2bc88989a97 0x2e0e0808b829a9f)) (q (w 0x283c63383a91219 0x2074507c10301aa 0xc541654d558f2a 0xbb444e88331aaf) (w 0x344c33c869d0d6a 0x20746aa8867099a 0x35563ca85a30b52 0x345641986b51a29))) (q (q (w 0x356640e87951982 0x14140b48085015d 0x16a468b8679097e 0x5ec0a380530b46) (w 0x272c1768773032a 0xcbc18a832d0672 0x134c6a3821b042e 0x4bc03180f90422)) (q (w 0x207444e80d50252 0x20746ac8d150f2a 0x355443a895f0f2a 0x20cc6608d44810b) (w 0x344c33c86b505da 0x22740428867099a 0x16a46aa887512be 0x11460640858b46)))) (q (q (q (w 0x301a0b4c103008e 0x1bdc37642118206 0xffc20183ae8a0b 0x303628281d88f2b) (w 0x330618b83110dfd 0xce268aca491171 0x10dc17687730312 0x225435886151a2e)) (q (w 0x348635a8d209a8b 0x58433c88cf1a5d 0xcf419b82ed02b6 0x5da697c5a30b52) (w 0x1ac4338151011e 0x237c17484a101ca 0x1fc0c883d50436 0xa5c45f4177810a))) (q (q (w 0x44c169806b0e1e 0x1dcc0bb80f9021e 0x21469782730fd6 0x86c1968d211066) (w 0x207418a867d042e 0x16946a28d211066 0x207418a80530b46 0x33d20bbcd211066)) (q (w 0x12240a8809d0016 0x4540c884e702f6 0xcb41ea83d10f92 0x126c69082170436) (w 0x19f40bb8875010a 0x4141b686cc82ef 0x28fc2a586f882f7 0x146467e836b1322))))))) (q (q (q (q (q (q (w 0x160c440843d1116 0x344c3f5858910ce 0x16642d286b10c22 0x2014029884d0b46) (w 0x79e0f3889902ee 0x219a10bc1910109 0x214250821b9882 0xcb60bb88050532)) (q (w 0x30c1398ca30279 0x3e4042883d18be 0xbdc14c831505a6 0x225410b832d027b) (w 0x1fac0bb880503ce 0x4f20f3c833103a 0x5dc40280850936 0x207441987eb042e))) (q (q (w 0x1ac4689821a827b 0x207414c813d112a 0x201441981e710ea 0x10f46a9413d82ee) (w 0x20120f3c2990b46 0x3845418177107a 0x1ad46898867103a 0x5dc40285a30b52)) (q (w 0x1dc035413d827a 0x1ae042813f0286 0x16a434e8cdb16cd 0x1faa0bbc5a30b4a) (w 0x30c07c877305d2 0xce44678a690312 0x191417684bf1116 0x2c240bb8d170ce6)))) (q (q (q (w 0x20cc2d185a90d3a 0x2142508867087a 0x85e0e882d682ef 0x272a0bbc1771139) (w 0x3e4035421b8312 0x19144458a690fd6 0x10f40c884ed16ce 0x169434e8d1310ce)) (q (w 0x4f444e8177010a 0x1ac354892e80d7 0x4f444e808500a6 0x219c07081e680d7) (w 0x227440e869d1a26 0x1ae0358805027a 0x2274035895f10e9 0x2166a7806b827a))) (q (q (w 0x21444a86b10c21 0x159402985a30b4a 0x186c2a7405380d6 0x2162e58a2f00d7) (w 0x290209ec1070d89 0x9442a7417783aa 0x1c36d41e78492 0xc41bf40078216)) (q (w 0xf460318b64865b 0x240a1eac36b159d 0xacc296459986d6 0x168e4c589b70c42) (w 0x1bf22d2c0e30d89 0xffc30145a98982 0x56c19b46db8812 0x41c36646f9867a))))) (q (q (q (q (w 0x1a7456a470f820a 0x1b341c9847c8ee7 0x6543bc47c99a9a 0x177c322897c8fd7) (w 0xc1435a8ad6900b 0x20ce18a8686903b 0x11f4426c3a90255 0x219c08187d890cf)) (q (w 0x117243ac43d08ba 0x1812433c43d10ce 0xe34366488184e6 0x35443a488b8786) (w 0x22560b082ba90eb 0xf0a44cc0190ecd 0x1b2c151489d870e 0x3c00a88988547))) (q (q (w 0xd546a6889c9133 0xbd40da82ba913b 0x240e3528c36917f 0x202c3ff8c0b100d) (w 0xdb41c38cf292bf 0xc1435a834e936f 0x1e04205879a9483 0x19dc4d083488817)) (q (w 0x2cbc2d58b4a9343 0x130c6794a838cf6 0xeda584c0df0982 0x167c3134b4b884a) (w 0xd941e14b658b42 0x336e0cd8a409947 0x1a2420286590785 0x178c2b14d138d16)))) (q (q (q (w 0x26dc67f81a49a2f 0x33c21e836b06ca 0x34862e9868a99ff 0x207a697c08f00c1) (w 0x208c4de88eb91d6 0x351e1f285b49a8b 0x14c3be8aa711c9 0x354e338853e9a9f)) (q (w 0x200a651cca308b1 0x1eac5954b37966e 0x2aca595c0530fea 0x16dc49182ed13e2) (w 0xd941c689b693e3 0x3556362873c936f 0x356634e86b51071 0x11f26adc1050169))) (q (q (w 0x6a44cd4d5d820a 0x19cc5598d010cc6 0x14c3ff88d90cf6 0x357e35888069337) (w 0x131c2678b511131 0x202c34e895f100e 0x18c429c489980a6 0x3586358881e92bf)) (q (w 0x2d9a6b1c0cd1611 0x260c6b2c6450bda 0x35a62bd85389acf 0x20ba56fc10515bd) (w 0x23d448987ab1ace 0x7c1db4d6780a6 0x20e40cd8a6c9ad7 0x35b66ac879b0faa)))))) (q (q (q (q (q (w 0x35be0b2815d0671 0x35a26b6cd6d1015 0x14c1904d698a3a 0x876029821c8643) (w 0x24e218fc053063d 0x14c525493980a6 0x23f602988fc9497 0x2a6a52bc05314ad)) (q (w 0x14c5534a9b80a6 0x260e0298982954f 0x28824d9c0531365 0x14c0074a2180a6) (w 0x83e029820e801f 0x24f2514c0531451 0x14c145493d80a6 0x5602980148517))) (q (q (w 0x1f7a00cc0530031 0x14c40747df80a6 0x2dae0298b6a901f 0xa325b4c05316d1) (w 0x14c4ac428d80a6 0x32660298c9892b3 0x337248cc0531231 0x14c3e74cdd80a6)) (q (w 0x2d4e0298b528f9f 0x270260dc0531835 0x2cc48a405380a6 0x318409d49c18006) (w 0x35ce00787669ae3 0x32ca6bac3130dfd 0x23f43c84d7798da 0x23f63be879b0f2e)))) (q (q (q (w 0x35e61828b71041d 0x1d4a6bdcd6308b9 0x207a6bec00f0032 0x1cba6bfc761158e) (w 0x543aa42098412 0x260a6c0c00f0032 0x1a4c322832b0f86 0xfb4408860716ce)) (q (w 0x19cc48981910a22 0x1dfa6c1c65f0d3a 0xc141a44d8590ea 0xd2417e89189b0f) (w 0x362619386a9069a 0x1e143cd8d8b832e 0x30c4674d8d8efa 0x1e2614c87889b1f))) (q (q (w 0x1e5a181c3030641 0x16245e74d9181aa 0x3543c74bcf8386 0x365606a879a9b27) (w 0x365e06a80e10f01 0x35ce00c80151ae5 0xd241a782850641 0x366e07087d69b33)) (q (w 0x36760d681a90589 0x1d4a6cfc0e11015 0x368600b800d0026 0x102a6d1c0e10fe9) (w 0x369646780e101aa 0x24626d3c0d5119d 0xb241618939054a 0x246249cc30516e2))))) (q (q (q (q (w 0x63c4978d9905fe 0x1cca497c69f0f46 0xd326d4c00f0032 0xc1c17f83211232) (w 0x251c6ccc69f1b32 0x66c6cc4dab8f46 0x30c5368d9a9b5b 0x10f43cf818f08b6)) (q (w 0x363c49c4d9b8d3e 0x24e4699892e9273 0x35b2497cda51b36 0x24e608f80c301c2) (w 0x24f43e986631939 0x93c13c822f1232 0x116a64ec3051482 0x10f46d2892f1272))) (q (q (w 0x24e606a8784925f 0x26ca699c92f119e 0xcac6104b7f96fe 0xb0c6cdc9831b1f) (w 0x197c5aa8b7f0c5e 0x171c3c389b296ff 0x19dc31781bd07ea 0x252c16182c9121e)) (q (w 0x3e454e43f58cbe 0x1914133882f02fe 0x260c1958ad50d26 0x1f6c269819107ea) (w 0x1e1e6d180c30f56 0x25c171c2e302fd 0x1e1c46740978226 0x24bc6ac8d331072)))) (q (q (q (w 0x1fcc06d87828f0f 0x34ce5918c76925f 0x64409d80631971 0x10f4201847d01f2) (w 0x25062bf89409b47 0xad467b8221066d 0x15262a481d89b4b 0x36be17782f50dfd)) (q (w 0x17ac64c84cf18f9 0x19145b38ad50bda 0x36c634e865f0efa 0x36ce2c485b70a81) (w 0x36d621e89b708b1 0x12a46d88a690f21 0x1e6c26984771b6a 0x17c44d94db5887a))) (q (q (w 0x18bc2e18c7d16ce 0x244c1638675099e 0x36de34e865f0efa 0x17c429f85c118f9) (w 0xcac56a86930c56 0x136c2548db71306 0x11f408386c50e5a 0x1df400184d31b6a)) (q (w 0x1e6c34e80270186 0x70c22c8363019a 0x116c6c28b5f0f1e 0x16d26dac43d0f06) (w 0x17f413881071aaa 0xffc20486db08fa 0x3346da83b90806 0x9c1b18db30f2e)))))))))) (q (q (q (q (q (w 0x1e3c0e1845b08b2 0x36143c3843d0f06 0x369e6d38b5f0006 0x36d6083838d08f9) (w 0x2dfa6dbc5190a59 0xcac56a4db99b3a 0x36ee16289830c5e 0x36f60e18d9d1296)) (q (w 0x17f430182710b69 0x1cf43228b670b92 0xe341c586c50fce 0x10840bf4dbf874e) (w 0x87432283290d26 0xcac6114dc19366 0x37042e186749847 0x197c0c88c231306))) (q (q (w 0x11f407c8dc38d3a 0xc21e87ed1b7e 0x36fe1b287e50f3e 0x3346df8d9b14c5) (w 0x1fc43f2865f0d3a 0x36fe01384d30f3e 0x36f453b866d0a7d 0x21f26e2c1c31296)) (q (w 0x3e43228dc794d2 0x6441958c231472 0x371434e83f51306 0x27f26e2cd9d0cbe) (w 0x3e4288813b084a 0x2244534838b0322 0x354c29f857f0cda 0x70c4a58a770a7a)))) (q (q (q (w 0x10f46df8dc5110e 0x11641b180c309a6 0x1e1c21e8b5f08b6 0x365c22d49fd9b4e) (w 0x1fca6d3c43d13fa 0x10f44fe845b01c2 0x116407089ba9b7f 0x371621e89fd08b6)) (q (w 0x14e26e4c1911b4d 0x201c46c862b0b12 0x1c244cc51f1132 0x372e36d8cb904e6) (w 0x17f46e6c5c90d25 0x340421285ab1932 0x197c48985110ce6 0x9bc2ee4dcf8d3a))) (q (q (w 0x29a41d386050bfa 0x308c6e045dd88fa 0x170c2ee80f91ba3 0x26ca6e9c5f70b56) (w 0x213c2da8645043e 0x87e3d1847d0bba 0x145c40082e716cd 0x15046a9857f0c56)) (q (w 0x3e423b8dc1046e 0x374c4878d01043e 0x1b4439d87491b96 0xd8c21e86bf0d96) (w 0x17dc34e87d70a3e 0x134c19787a31b9e 0x22646da8365043f 0xc3eb80cd1b92))))) (q (w 0x116c22c802706c6 0x47c21e878713fa 0x3846e28dbf1b4e 0x116c6cf843d08b6) (w 0x173c9fd087a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1744450652739608897723787269685252),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,792726454290980997),(22,792726454291046533),(23,1044931881915957381),(25,9445795936212126179524),(26,2150098844208105591415719610859524),(39,1153040266158547149),(40,999917878961578119),(41,1040433780048076967),(50,18777597050402363529304283675741339692),(53,554003234286264358),(66,4685981958661636603942),(75,67103426701361150625464455),(78,76774980796219570276008071),(80,33249297426088228964196377),(81,1153042465383121049),(93,972894631594926228),(94,7969880736940317376645),(95,571992890495352854),(96,32040223829836485148057604),(123,64079710024128542377320580),(132,1886474563802689492889026456379398),(133,84023517582450822507331602),(134,25994340335139282386731012),(158,119989097627488584571437060),(165,7674633757517434462344),(180,391843405828792327),(187,468430991934283783),(189,1012661249408274960244520706054),(192,7342691439533838475398),(207,1153038615212925076),(208,1153042465383112864),(209,9445723876418460852377),(210,572011034853392434),(211,136905372655785),(220,1315079681447600132),(221,1315106069726666756),(227,1044961022799421613),(229,810742502202318997),(230,9445845480204194455720),(231,1026919682631049348),(235,1324087980348203014),(236,1324114368627269638),(241,95668787273862),(242,38387564205356126589870105),(243,468430992672546863),(244,126455515504774),(245,14430150852),(246,454910297111961625),(247,55531176370196),(248,454911396824915993),(249,118761685950597),(251,135802303979684),(260,1580821747216007212),(263,77379665039928123897168032),(264,391843407708028953),(267,91813382119446),(269,62126769553425),(270,102266259734690),(271,7040553076255462792385458907138202736000587124506004593288815800408391684),(279,140749636509869),(282,9445800424966601416864),(291,3837386668333064380454),(293,30239925592079),(295,9445818439364976648352),(305,571992890495377430),(325,869296994543485073),(326,1085473625552068770),(337,163425616602537183589726994436),(340,116561924366501),(341,12081062043),(350,136904768675993),(357,35738289143833),(369,8191336241416805433486),(370,140203907670206),(371,38085074496031039651766357),(372,761192459732680849),(373,9224227824150620029075),(385,9408708777335999340706),(399,106115691282594),(400,1148524020670759074),(406,116561924366473),(416,572008833883758630),(417,4685981958661636546622),(418,1153054011328929968),(424,80273342496835),(428,216060880781411),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(442,11953940565911115702276),(447,116561924366468),(448,125358017388676),(449,125358554259588),(458,12027736550504854511622),(463,126458200178887),(464,633898146676441614016524451974),(465,126457663250566),(466,126458200121478),(472,4685864843627626668057),(477,1153061706836607121),(479,1153054011127464123),(480,8191327264457945718919),(481,15053020595190753755202),(483,923326993851793540),(485,140203706343646),(486,932334193106534532),(488,108311090102342),(489,986377388634980484),(490,6936790980428728860757),(491,119860593524899),(506,633902377326316278332370731156),(507,66800826099900788803485832),(512,468430992672694351),(515,69826572378191),(517,869278299422359576),(518,9187564043776271597780),(522,508967238012108817),(528,131957436235919),(548,14647120165776485146642),(559,9445732883617715323025),(576,391851654649405465),(580,999917878962077846),(581,69823657410009289765077124),(583,32989040255001),(593,977398225181523992),(602,508967238012248081),(603,136905708413097),(604,720660062952030343),(605,16845594770),(635,140751247286460),(642,1328620168083259436),(653,1121518367436087446),(658,1148548762366910654),(666,128106796458149),(676,10847131410740076142598),(682,131407277514886),(683,35737819324441),(686,1071984270166769830),(688,1031423831812808851),(716,468429892288667684),(721,31435797966661147397955637),(722,119989023840511190087385094),(723,126457663250599),(724,118780872905762442664575042),(729,110016382124033657992216644),(730,1639370194458083372),(735,633898146676441616215547707565),(739,1080994217999302828),(748,13503521126143398363182),(749,13503584177088541343790),(761,1080995317645164718),(762,1144046262788145326),(814,1121531562649387177),(841,1153061708313116862),(842,1153058409375523029),(848,1148554810687889577),(851,140753327849651),(863,1751936540138848260),(864,468429893160902701),(865,1769950938648330244),(866,1787965337157812228),(867,414377898519330836),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,486445941139333188),(875,3186967),(877,508963938873499696),(881,3219749),(882,1121524411662123108),(884,3350821),(885,3186983),(887,3252519),(888,3285287),(890,3350823),(891,1769972931565568044),(892,35738289045525),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(900,14794766178158820032578),(903,15089828501749569347588),(908,14942340130748496445506),(909,224307217989731),(910,14610298737421724516418),(911,959370086871089305),(912,1837537925454839866),(913,972895730904801415),(915,3318111),(916,1153040265621504160),(920,80273342496875),(921,92368775725188),(923,1026900988382969956),(924,954843394345042004),(927,32946918338680239438708780),(931,864771401797632064),(934,1143994578694602878),(935,1080944183911415920),(936,963850593599782998),(937,80273342496822),(938,1035908187637710950),(939,684627416702812184),(941,1153054010456604885),(946,1148538865957093530),(947,810728206269186100),(953,140204243140798),(957,549710667369743580851375718438),(964,391858251249393671),(970,57180980633668),(974,14430150804),(976,633883637795394477288975671321),(978,140203102052525),(980,815235655193903188),(982,1328598175166021636),(983,1117012568181407864),(985,633898146344346174195219464361),(986,544992186538844167),(988,130306356584580),(990,17114800343),(992,17114800360),(994,1085494515534733448),(996,1012666085185398941849200246788),(997,8523395679932774629529),(999,7121289985950399873177),(1001,1031430430090764457),(1007,140202699489415),(1013,139648782286864),(1020,1153058959466922157),(1026,1153061708514517214),(1031,9408924967162288185506),(1032,9445858997602831007948),(1038,1026941674273022120),(1043,9445813955008682172564),(1049,572024230267854903),(1054,32989040254996),(1056,35737685065760),(1058,46734747664437),(1060,959359089875525766),(1061,1130525566757953671),(1062,319793508372365332),(1063,1035926876180766772),(1064,14647138180723541983236),(1066,8855473082259450224692),(1068,1116972980930379896),(1070,1144039658134085701),(1075,391859898503315476),(1082,92364815900697),(1088,4169450606598088564753),(1093,2150158273491163044394182490865668),(1098,418863904819781652),(1102,262470492369517728866528059396),(1106,56631157776466),(1107,51682885672982),(1108,69825297276990),(1109,9408830388271108858016),(1110,382838957635182617),(1111,382838957366747161),(1112,9408812373322977894598),(1113,30225580658762184805892100),(1114,1071984270166614182),(1115,391843406298685460),(1116,572024230469492798),(1117,594282855571058041966338416809),(1118,1153061708313116883),(1119,454899300049461268),(1120,17593863946257),(1121,67624126308374),(1122,122609238179892),(1123,51682885394454),(1124,9445795936212126179476),(1125,34088551882774),(1126,140754603049180),(1127,50583374045204),(1128,1148536666665402518),(1129,140202162692249),(1130,954847243776589908),(1131,1153027620231151769),(1132,1067452075250319412),(1133,1067469667436363860),(1134,140754066178268),(1135,118757524684936),(1136,65288635776189726359814196),(1137,495453140528439366),(1138,140202498072764),(1139,9445881504605046235344),(1140,136350247354432),(1141,9445881509553116151862),(1142,9445818454207041093732),(1143,12950091770787864870978),(1144,119308287156308),(1145,140203907580092),(1146,140202498072757),(1147,51682885673030),(1148,972861642219094152),(1149,140202497974445),(1150,633892401843467890443743445016),(1151,4464621033075656753200),(1152,106115690905654),(1153,5172628540036633483782613854584984),(1154,1049444274347475008),(1155,1108004270019067927),(1156,572017632124526614),(1157,1153058958325850293),(1158,47834460618772),(1159,140754603049148),(1160,572024229194113079),(1161,17114562748),(1162,19949268380100378662846468),(1163,135802303979668),(1164,869296994543542434),(1165,30240126828564),(1166,136905774579798),(1167,1148536666665304214),(1168,9150274193224595308596),(1169,1153054011127726268),(1170,9371635122109512581172),(1171,1031427680909017257),(1172,8855126288044705611828),(1173,262470492037476332793191841836),(1174,17181909207),(1175,810731501515096085),(1176,140754267373629),(1177,140754266333245),(1178,990910129817165977),(1179,140200685781134),(1180,864774697043623957),(1181,468429891147554852),(1182,9445723861023284641954),(1183,572019281996005438),(1184,1040457421158686884),(1185,1153054010523623612),(1186,13745237663752),(1187,810736453880905780),(1188,963858841211682880),(1189,1031427680908943508),(1190,127554691555464),(1191,140752253845613),(1192,571992890495336480),(1193,1148522369322762382),(1194,118757524684948),(1195,118761685827734),(1196,9408924951217087725728),(1197,9445818464106941554896),(1198,14698602650),(1199,1130533264413204676),(1200,1153043564894748877),(1201,46733808001044),(1202,17114800344),(1203,17114505404),(1204,1153061706836607129),(1205,140754066047164),(1206,84122774044758),(1207,571992890495254550),(1208,571992890495352870),(1209,9076816018191838306482),(1210,45633759518740),(1211,572008834085085206),(1212,572008834085085222),(1213,136904768807128),(1214,1153061708850118878),(1215,1182079707477549035912689670677829907248103428),(1216,144296838723723621971026709771024144056324),(1217,103915996954786),(1218,91812912316438),(1219,32989040255012),(1220,1062977070777794597),(1221,55531511914578),(1222,7674638247921714266145),(1223,1044961022799618212),(1224,495453140528414807),(1225,34088551882790),(1226,508962288934977606),(1227,76774980764684476340158606),(1228,3984965149814021595204),(1229,633891798266181972339123322932),(1230,71335183677961888196108370),(1231,382843355748802585),(1232,77379369892026792297881694),(1233,571992890495377446),(1234,1108009767845642418),(1235,50583239802933),(1236,140754200363239),(1237,8560104494653659881605),(1238,1026926273861558336),(1239,117661570228358),(1240,136904768676053),(1241,77380661402821424854696098),(1242,633898146676441610708996030496),(1243,262470492369558261266127536146),(1244,1026871298280046612),(1245,1026919676791791668),(1246,125350030385206),(1247,797206957395468320),(1248,1992356458997481521156),(1249,382836208453320729),(1250,1044961022798503973),(1251,549493036716564530),(1252,55531511914521),(1253,508942496181780497),(1254,382835108740366361),(1255,77380144848956864486310063),(1256,92368640614409),(1257,1044961022799356068),(1258,69825297104947),(1259,17593863929861),(1260,391858252256043033),(1261,81915763957782),(1262,1153061708850118846),(1263,30240126844950),(1264,141303955652672),(1265,8560320698775009263749),(1266,47833453846550),(1267,238708374114467845),(1268,1144046262788087982),(1269,508942496047562769),(1270,9445818439364506919072),(1271,1121531562716471449),(1272,77380144817425069285744660),(1273,62870046267194771252543621),(1274,72845455238512379174199438),(1275,7637848367305944383630),(1276,7969961801733610045576),(1277,999887088206897294),(1279,81919790981202),(1280,1108007568553975958),(1281,71637304411861567680061588),(1282,4169256928723025002513),(1283,648580473110839345),(1284,140754200363161),(1285,391859901523484697),(1286,67625669918740),(1287,47834460512281),(1288,136905708339353),(1289,990910679572709445),(1290,8117540288163107889312),(1291,391848905400328212),(1292,391859901187940377),(1293,81917643251765),(1294,88515048620092),(1295,4058752127208035762198),(1296,77378373754332164943773841),(1297,1031423832416919700),(1298,77380476876837741833658546),(1299,9445854487955084116149),(1300,77380661164111952100982929),(1301,508963937195335697),(1302,7674638264415596716168),(1303,572024230469492830),(1304,140754200477909),(1305,1315079681447600149),(1306,16711868609),(1307,9076770979996205965510),(1308,1153061709118619838),(1309,8412580035474758303764),(1310,495453140528439334),(1311,56631627538470),(1312,106115020226720),(1313,7969808689242353901701),(1314,15053034108739421585474),(1315,1076417492458979366),(1316,554003234286264390),(1317,9445818439364976591008),(1318,1153040266292756640),(1319,9445818452011172618400),(1320,972865490711134341),(1321,136904701681880),(1322,1153058409979633880),(1323,1153027620096721041),(1324,138001327235220),(1325,9445579741980743319620),(1326,572019281996062790),(1327,56631157776406),(1328,572013783833829438),(1329,1153058959735431356),(1330,999917878962077849),(1331,1080981565830127687),(1332,56630687973398),(1333,9076843046387410083975),(1334,9445602259984048193684),(1335,544994935452770340),(1336,124807187701924),(1337,108308875313160),(1338,508963937061117969),(1339,124806717800596),(1340,8781690634858913120422),(1341,999920078052401305),(1342,130303671771268),(1343,9408911461862038323366),(1344,8781690636508180562086),(1345,633891797970984509971146514500),(1346,495453140528324646),(1347,1031423832416747653),(1348,9445818464106941374640),(1349,17114710206),(1350,35737819324436),(1351,4685981960860727042096),(1352,1035933473250533440),(1353,16712007896),(1354,572019281995948070),(1355,1153042463503786149),(1356,1144039658134380649),(1357,1153027619291496610),(1358,56630687997974),(1359,1080947483116970008),(1360,118761551708308),(1361,9408970012502665863330),(1362,1153042465382727775),(1363,106115557081250),(1364,9076870068535266418886),(1365,9076838540037124833391),(1366,7969952822021810364549),(1367,9113664467040757555333),(1368,1130533264211607716),(1369,9445795941160196800676),(1370,125352446599222),(1371,1026937271394050132),(1372,1080990362527146085),(1373,9445818455310043119823),(1374,9408920466861263069394),(1375,1026919679208005684),(1376,990909030103941189),(1377,131400163344446),(1378,9261305965378909757502),(1379,1085489570752233617),(1380,6493974569610130817105),(1381,103366241173637),(1382,262468981064678267941168398340),(1383,56826191711672146827321412),(1384,9445845486803948634293),(1385,382843355748802580),(1386,1153061708849987774),(1387,9445759907413227905192),(1388,14647012062339038109700),(1389,1010193228233142062752431980610),(1390,129757137567923),(1391,47832917008403),(1392,34088551653395),(1393,137453719003317),(1394,77380661375804228358561998),(1395,1153061707239317694),(1396,1080994217999442092),(1397,45633893752854),(1398,140752253845691),(1399,17114521793),(1400,108313439215748),(1401,122604070322238),(1402,103907406004249),(1403,8117540287063797440645),(1404,1823994134646661126),(1405,572019282063188035),(1406,1026939476591943827),(1407,981897982156210240),(1408,69822679752751),(1409,1144034165945630846),(1410,1148553159809441982),(1411,121501739794452),(1412,262471398990104467993778077702),(1413,1067415241476603984),(1414,4685981960860727042128),(1415,9445602263833278414911),(1416,69827176046639),(1417,1153061706366836926),(1418,508942496182009901),(1419,9445723875868772147353),(1420,609136020754362200886062203014),(1421,109408386940936),(1422,1148553161084879070),(1423,131404324577447),(1424,30239858483222),(1425,468430992672219143),(1426,136905372467264),(1427,468430992672809039),(1428,486445941273698372),(1429,58035007166108946034851892),(1430,33853944758301934177763372),(1431,9445723861023552995476),(1432,9445723863772332064916),(1433,8523702366),(1434,69825297129531),(1435,990861194435231796),(1436,486445941139210291),(1437,3837377684776262672452),(1438,77379702055031054783651988),(1439,103908211408928),(1440,140754267373677),(1441,108312969494662),(1442,1026940575633997924),(1443,972895727079120967),(1444,972895730300346391),(1445,114905944981512),(1446,58830852235332),(1447,69826370846779),(1448,1153061708850143439),(1449,981897982156251301),(1450,140203907260589),(1451,981902380337037398),(1452,50583642480708),(1453,468429891281420293),(1454,454892702778163205),(1455,55531511930965),(1456,544994935452770371),(1457,83016819294246),(1458,7181320242),(1459,140204243271902),(1460,1026940575633998021),(1461,68916815471344631917691028),(1462,136904768495769),(1463,8560081976655523029127),(1464,12617949347),(1465,609129975534914265385565995140),(1466,74357498236005667501834374),(1467,633902378359595187678180262094),(1468,423386199433338905),(1469,1144046262788145329),(1470,1153061708514369741),(1471,77380661380303427187523732),(1472,1144046262788169902),(1473,47830903496711),(1474,9076870068535266394247),(1475,572019281996062807),(1476,130307430326404),(1477,9076798003793396162710),(1478,468430991464718404),(1479,8560081976655523119113),(1480,463906499438460975),(1481,463901001544548359),(1482,144296838723706290810476723457673614475268),(1483,109408386940996),(1484,88255422209552704338296836),(1485,131407076188294),(1486,140754200223897),(1487,88859811269309688327757847),(1488,62871669684270893737582734),(1489,8080394564897625735302),(1490,16712122584),(1491,869294244757766292),(1492,137455128641756),(1493,118761551593620),(1494,1153058959735431388),(1495,68916630981380948010377385),(1496,468429892288561160),(1497,135254360342681),(1498,1067410293070250052),(1499,1080989266169765993),(1500,1148553160883183806),(1501,7969808679346279424133),(1502,136905708208321),(1503,136905774923902),(1504,118757524643975),(1505,62129319985231),(1506,6678478043542895771780),(1507,414377900465627161),(1508,126455112474729),(1509,972865490711117959),(1510,972895727750684820),(1511,8892362075606959333524),(1512,131952670613609),(1513,140754200436967),(1514,1062977070912282788),(1515,136905708413157),(1516,9076770979996407218326),(1517,959366237707739270),(1518,572019281391935567),(1519,10810269458237556883522),(1520,468430991934488584),(1521,468429893161099300),(1522,9445881505702812721327),(1523,140753327792316),(1524,55531042127892),(1525,508966138433806372),(1526,52232909922324),(1527,56630687506451),(1528,75565981140045614954446896),(1529,486445941139456085),(1530,999920078052524177),(1531,46734747664409),(1532,132506520879292),(1533,9445858986595969286169),(1534,9224480049372071608498),(1535,9445881521099398504670),(1536,990910679573217413),(1537,16711876823),(1538,2040023),(1539,29139205824534),(1540,1153061708312993982),(1541,140203907653852),(1542,32040297616812779986280454),(1543,391859900516663321),(1544,140754603065534),(1545,132507057561732),(1546,549493036112338997),(1547,140204444664024),(1548,77380476295803015118168132),(1549,71939646596761015184359593),(1550,1153058409979617496),(1551,463918596079673369),(1552,9445881516150320775343),(1553,9445881505701805949078),(1554,118761551708356),(1555,5704802357),(1556,17114693852),(1557,47834460618805),(1558,17114693845),(1559,990909030104211609),(1560,1153058409308528856),(1561,959366238378950809),(1562,121510263562405),(1563,633900261706276086064218374296),(1564,544996034964373574),(1565,112161931239556),(1566,75323526398020),(1567,35737685082132),(1568,46733606690866),(1569,46733606707253),(1570,423386197419933718),(1571,609131789255712075314554159166),(1572,959354691829022868),(1573,8523368657784919343254),(1574,1121502420356219028),(1575,4169459613797343174701),(1576,981901280825409620),(1577,495453140528439383),(1578,1031427681311695017),(1579,1153058959735234653),(1580,35738289086496),(1581,990909025942659141),(1582,9408911461862038323398),(1583,571992890830938160),(1584,83020040822866),(1585,17593863929873),(1586,46731391868945),(1587,391843405828882440),(1588,35738289045521),(1589,571992890830938144),(1590,2576128490155799620174094440783916),(1591,1153058410315186389),(1592,9076798002144061571207),(1593,887308094182588581),(1594,584377824689863841435209760933),(1595,88859885128367218314625030),(1596,1121518367436087431),(1597,15089819494550180372486),(1598,981897982155882520),(1599,9076838537839242788999),(1600,1121528813937426647),(1601,136905372795095),(1602,136905708339415),(1603,71636529450430094686429326),(1604,1085495068914892964),(1605,8560320698774942154884),(1606,140204511772862),(1607,1153042465383120991),(1608,1153042465382195281),(1609,17114489022),(1610,131956831363177),(1611,423386197889835033),(1612,9445858986605231325346),(1613,1144046262788169905),(1614,9445602259984517972128),(1615,1153054010523426989),(1616,17114800281),(1617,1010191111985696372254583668802),(1618,54432000286740),(1619,35735805804564),(1620,122601385639958),(1621,8892123361184792559752),(1622,118211795656857),(1623,116010624778388),(1624,1324087980348203017),(1625,38085074455495893286748226),(1626,508963939276185677),(1627,47832447107091),(1628,468422195707240456),(1629,7969961813278951940243),(1630,131956697145449),(1631,6494042136800291520647),(1632,14905541226988472623148),(1633,1121527163998158902),(1634,1148536116573946006),(1635,508963937866604583),(1636,463918594536169497),(1637,1153061709118619841),(1638,999917878961823879),(1639,127008090284179),(1640,2292182188181463838263381710028846),(1641,69826371084375),(1642,572017629976780822),(1643,382851053470777349),(1644,2576128491667288936085707345477676),(1645,106115020226713),(1646,119860794368133),(1647,1121523865060425782),(1648,30830043577577798159613956),(1649,262463237744553761983627837444),(1650,17282053276049279438216880597648973828),(1651,6494015113553259995281),(1652,1319590975911280644),(1653,32038674285319895036256262),(1654,572017631654699070),(1655,468430992874053668),(1656,136905774579814),(1657,262470492037476332790507159556),(1658,549710667369995814319500083332),(1659,247607957346947703477347958790),(1660,4686022496006420889679),(1661,36573990994972750910038069),(1662,69824827506767),(1663,172881056431560996360063363657586268348422),(1664,105565801316527),(1665,454896551270432813),(1666,74357498236005668642668679),(1667,1067475171974684832),(1668,2150158272886700103058918511525892),(1669,8117526774614708363397),(1670,1071984270166507591),(1671,391847256133115929),(1672,126457663250575),(1673,1010197459362776192571587182654),(1674,38387564232378275183771710),(1675,74357830277398994273820838),(1676,999917329072046230),(1677,117661570228361),(1678,508967238012370989),(1679,2150098843603716468584700197396484),(1680,572019281391763503),(1681,1324119320187691014),(1682,609138438938087858917432672390),(1683,135802303979653),(1684,972865490711109768),(1685,382835107062530056),(1686,495453140528324659),(1687,7305658333200229924999),(1688,468430991934488644),(1689,88859885128367218314625047),(1690,9445723876418527961233),(1691,1677901841),(1692,71335183677961894102401192),(1693,103907406004244),(1694,247715573369307155),(1695,454910295635566617),(1696,990910129817387168),(1697,212945636025596127444004290564),(1698,77379369590243830788562998),(1699,1639370194458222636),(1700,69826370871355),(1701,108307734503444),(1702,15089828501747556081668),(1703,9408830375624443101208),(1704,140753327849533),(1706,1643850149081956356),(1707,571992890830938137),(1708,17248010304),(1709,26297162090371741957390355),(1710,391858252256043027),(1711,141299324682292),(1712,17247895606),(1713,32039965697034236815646726),(1714,140203236507823),(1715,9408839397667574169664),(1716,1085497268072390852),(1717,468418346275217413),(1718,9371612591462830997528),(1719,51131653275669),(1720,48362678154879240665489490),(1721,981897982156111924),(1722,122105418783589787358388268),(1723,2150170653798250262905154383044652),(1724,9445759892569351061664),(1725,262471398990122488992511836166),(1726,981897982155735094),(1727,8191345248613509283856),(1728,1035947774888738918),(1729,77077433715650297146318950),(1730,92369177993301),(1731,1153027620231094432),(1732,9408708771837098868896),(1733,1148524019999645858),(1734,6678482546591223250968),(1735,1153061708514443439),(1736,1080947480969519125),(1737,1026904284635766805),(1738,1143997876692230165),(1739,98966247743509),(1740,1148524019194282144),(1741,77380661380303427724550306),(1742,12148039828),(1743,1144013269855019029),(1744,1335350),(1745,46246873304931977847808079),(1746,2028404388097684947838993942331398),(1748,981897982156013702),(1749,77076142254385913701859380),(1750,1148524019194282137),(1751,14905446628856040955950),(1752,9408879931166215569432),(1753,1085493417432391844),(1754,47834259185671),(1755,468430992873914404),(1756,9445881516150320701588),(1757,633902377326320781931662557332),(1758,77380661326260231659135124),(1761,631421964034329502341961818262),(1763,8486529149602854748182),(1765,359356956923557313038539176996240132980740),(1766,1153061707239112815),(1767,5172564160806623106214517472632936),(1768,633902377990552182424973082774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722851,get4 s2722851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ca2eec07f0289 0x2c2a3a4c69b1b36 0x19cc40f83ff0812 0x130c34e87491966) (w 0xc25584d30f4e 0x1e1e17384bf0cbe 0x1a743cb8b0b0ce5 0x1024505877d0e92)) (q (w 0x130c659840307fe 0x12ac25f84d30f0e 0x1e1e32f800305ce 0x374244ccc231305) (w 0x1e7c3a4869d11f6 0x9ac30087cc91e7 0x6ac4a681f90c16 0xafc09c88990b56))) (q (q (w 0x19cc33b85110a1e 0x23cc6d1865f0d3a 0x10240c8847d01f2 0x130c659840307fe) (w 0x12ac25f84d3087a 0x18063c3800305ce 0x26b43c3c1c31281 0x365c45b489986c6)) (q (w 0x1a7461b87810306 0x134c325847108aa 0x23ce30082e7097e 0x1fd24fec0910149) (w 0x12ac6594a0b9b56 0x266a6a9c4c31617 0x26ec1b68105043e 0x1e5423e836306d6)))) (q (q (q (w 0x1fdc2618d530806 0x282c6da832f023e 0x12fc34e81910fae 0x10f430088f305ce) (w 0x87210fc6010fe6 0x6ea300c27d0512 0x40c43348f384e2 0x1cd463d845c9337)) (q (w 0x12ac65984db07c2 0x354e0cb880c98f7 0x2c1434986450841 0x2034193869d126e) (w 0x2102481cd531206 0x8a401a808704da 0x1b5436e814902ce 0x22b415d80290d8a))) (q (q (w 0x3f448182f7030e 0x100c23e80f90202 0x1e0c613845d1966 0x192c21e847108aa) (w 0x38425584bf09a6 0x64417384c3043e 0x1e9c6cc880c810f 0x3512136c0870fb2)) (q (w 0xcbc3d3869d1b9e 0x10f4043826d108a 0xab417384bf09a6 0x15243134087843e) (w 0x189c29181ba84db 0x1b3435f87210dc2 0xbcc0ab82fb1ab6 0x246c15b845d0052))))) (q (q (q (q (w 0x1e2414c800301c2 0x12ac21e821f010e 0x216c585408785ce 0x55e04382e70986) (w 0x1e6a10fc0871045 0x152610f8087141e 0x356464e46d58322 0x228236ec7d51072)) (q (w 0x70c3688db31b96 0xd8c011885d0d7e 0x4140838cb90f2a 0x1b740ab840308fa) (w 0x21c42d87f1087a 0x1b542a4811f043e 0x292c1f6843882af 0xbb42888a570cf6))) (q (q (w 0xfec15b88391ab2 0xa6463d80e11882 0x1b540ab880b0f12 0x21c42d87d5043e) (w 0x10f426982e7097e 0x55e07189c0810f 0x260c30085e70c29 0x19cc33a83eb0602)) (q (w 0x18210fc65f0b76 0x55a173c1db012a 0x19ea2a4c4790096 0x3543c14237846e) (w 0x20346c587f28bcf 0x1e02368cd850f4e 0x36143688b791b1a 0xc9c6c346d1810e)))) (q (q (q (w 0x1f6c3eb819b0d52 0x30c6ce8d888dab 0x2a4236ec18f119e 0x1164390c4791132) (w 0x1b7636e8845887a 0x359a4e0c5ed13b9 0x12fc21e84790716 0x1b4436a86dd09da)) (q (w 0x1b4436a8a0b010e 0x1b562f388ce8da3 0x8c6b2897f1031 0x13b422e812f1306) (w 0x130406a81870cee 0x1e0c32f869d0986 0x11e40258355097e 0x1b5445387a7087a))) (q (q (w 0x1b563f986d1010e 0x65419f82730eb1 0x244c6e882ed0306 0x1a74276877d11f6) (w 0xe2c47e46dd8f2e 0x1a74276879716aa 0x36c41c5879091fb 0x23f42fb86dd098e)) (q (w 0x11e407c878109da 0x2de436888a7087a 0x6a368c0870daa 0x1fc03e876d0ac2) (w 0x2f3c4de46d580ee 0x35f236ec363103e 0x370a47ec4df0fbe 0x243c4c587e50b6e)))))) (q (q (q (q (q (w 0x13b40c88c231306 0x37424bfc79f0d3a 0x13b40c883f50612 0x2dfc1facd9d0d3a) (w 0x262e34e8d9d09da 0x3e422d80c312fe 0x21c368843d114e 0x1474427847892ff)) (q (w 0x26ec0df85c30a7e 0x1f5c21e845906c6 0x308c42786451366 0x3e423c84ed0322) (w 0x25fc3d1869d114e 0x25fe04386d1087a 0x87c6dc84e911f9 0x87e34e87d9103e))) (q (q (w 0x1f6410f85f707e9 0x21c45380f90f4e 0xe1423c421f8da2 0x76c0fc825900c2) (w 0xafc4c1875300ee 0x87c07280eb1226 0x1f6445380f90f4e 0x1b444bf84bf087a)) (q (w 0x1d246e84061810e 0x1a7447d84ed0322 0x1dc173421f8f3e 0x3e43e6874f1306) (w 0x13041c8871c87eb 0x2eb400184ed1b06 0x1b1425f869d0cbe 0x23f61f0800306da)))) (q (q (q (w 0x6ac302826b03f1 0x14446e88139084a 0xfd427681910a1e 0x3ac15f845d11fa) (w 0x16ac4c580c301ca 0x1a7447d86731226 0x11e41c2821f0cbe 0x229c07c8105020e)) (q (w 0x21c368843d00c2 0x35ea030c97f097e 0x130421e8387136e 0x18603087f28273) (w 0x414083813908f1 0xc4bf88a700c2 0x340a030c087087a 0x13b4481421f85ea))) (q (q (w 0x116c25f80f908e2 0x229c325843d08aa 0xfd603080e1010e 0x11e46cb813908b5) (w 0x1e2400188a7020a 0xab4043843d07ea 0x36c0ab43f580c2 0x229c21e84790096)) (q (w 0x4e20abc061010e 0x116c23c804b184e 0x1e0c45380fd087a 0x55e043806102ae) (w 0x55c0308c4307e9 0xfd6070806082af 0xfc2e085c30115 0x22e17b8108807f))))) (q (q (q (q (w 0x35f2368c0151b51 0xbb448948fd802a 0x47c25f80030212 0x10f422e845b0096) (w 0x55c04388a708f2 0x186030843d07ea 0x11641b1878710b9 0x11e43f8838b1122)) (q (w 0x358c0308087087a 0x229c0838479070e 0x18442d8087087a 0x2242084c0611046) (w 0xd8c1c5885d0f0e 0x21c21e845d08f2 0x42608480610fe2 0xc4c0abc26f0679))) (q (q (w 0x1840848d9e87eb 0x246c0d8853c9207 0x2244411857f0a3a 0x11741b1838b10ba) (w 0x42440584791206 0x10f404380610fe2 0x21e12481d880c3 0x2e9a084ccb715be)) (q (w 0x36143cf80c30336 0x414534810890bb 0x1bcc3ec8db50d9a 0x1f7426a87190786) (w 0x1f6408281389207 0x240c45384790096 0x117422d83e106da 0x1f6c3eb8cfd10ba)))) (q (q (q (w 0x2176030843d0fba 0x3543be8197174d 0x3272481c9390186 0x25fe3be89398d6a) (w 0x21740cb87a71271 0x240c0cb897f1336 0x266c406497f90ba 0x240e481897f0f0a)) (q (w 0x1fca4bfc0d50f01 0x240c3c0897f1336 0x1a0418d826c9207 0x242a136c2d305aa) (w 0x328a4bfc30514b2 0x24e24c5cd630d9a 0xc145b84a0b831e 0x240c42e8a0b141f))) (q (q (w 0x12e603b84b894b3 0x262e06f80cd1315 0x20bc3a3807d1ae1 0x117451d88990ac2) (w 0xc21e8db51316 0x2c162d5852e9523 0x12e4548ca911019 0x1840c884d709aa)) (q (w 0x20bc0828a689617 0x11741b688990d9a 0x10f446784c30786 0x203403084d709aa) (w 0x39407587470082 0x217452c8b0b0186 0xc7a44cc9030006 0x235c1a78285850a))))))) (q (q (q (q (q (q (w 0xbfc48c8a9a91af 0x235e46b8b0b860e 0x251c3fa8b558d6a 0x217444c8b798f46) (w 0x2dc449c48999206 0x76c03b81f896ff 0x2dfe1828b7e974f 0x2a425e7c1911205)) (q (w 0x211426084b919fa 0x29645e78061087a 0x211642e89031132 0x30c21e872108b9) (w 0x226442e8a59108a 0x23642c486108e43 0x2de2422c8070ffe 0x1c8642e89030e42))) (q (q (w 0xe340ec896f0fb1 0x90437a847d14d2 0xa5c05f87d890bb 0x262c26188ce817f) (w 0xb0c4c1885d0786 0x10f423e838d017e 0x135c26a879f0fba 0x1c3c3ec40bf80c2)) (q (w 0xecc1b2836d0786 0x3e423b813b00c6 0x135c26a87dd017e 0x2fe0308d850322) (w 0x335416b854b1a45 0x10f423e87d9062a 0x5ec3ec470f8082 0x1c641e186f30e1e)))) (q (q (q (w 0x117439984c30082 0x30c07280eb119e 0x13543ee843d017e 0x2fe0308d8509ae) (w 0x1b0c1b8813908b1 0x1340ec86ed0dfa 0x335416b854b049a 0xeca0bdc43d08fa)) (q (w 0x1c3e1b6845d003e 0x1c8242ec36d1a11 0x10a46b540bf817e 0x1d2c1b885d908ba) (w 0x1bb437a86fd0d86 0x10142a5824d03b2 0x41434583410cb2 0x11e402583151222))) (q (q (w 0xdc603088a7087a 0x1c843ee80bf0fb2 0x32406c86cc817f 0x1e0c2f38866880b) (w 0x240e110833e9133 0x179c4b7c85d08b9 0xc3c180fd0202 0x18426b84d5087a)) (q (w 0xd4c42e48999132 0x5ea548c45d14b3 0x2b7c00184d709aa 0xeba0bdc061062a) (w 0x10f44c543dd87ba 0x41c00184d709aa 0x2264390817b00c2 0x2b7c0bd810712de))))) (q (q (q (q (w 0x10f444c83150006 0x18426b84d50e42 0x2de62e986869133 0xe3423e80430765) (w 0x135c21e84571ac6 0x1d825e7c00300c2 0xed436e82e90856 0x26dc23e80f90086)) (q (w 0x2fc26b84d51316 0x2f3c22c88990006 0x336066843d00c2 0x15fc09d8c611031) (w 0x29dc3a9853d00fa 0x64425c81c30ac2 0x11741b1843d137a 0x2fc44c843d019a))) (q (q (w 0x260c12b81f8819b 0x77c2bf81fe8dbb 0x22e418b81d6979f 0x31dc2e5861b0aa6) (w 0x207c5e788190716 0x70c02080771b66 0x3ac07289bd0ea6 0x10f4061845d06c6)) (q (w 0xf8438c86f318c3 0x33406188cf08ba 0x135c26a8721087a 0x226400180bf00c2) (w 0x21744c5845c819b 0x18418a8adf087a 0x5ee0bd81070e42 0x135426b8003019a)))) (q (q (q (w 0x2452066c0610e42 0x11e4025835501be 0x47c21e88a70166 0x1f43a940df819a) (w 0x2c40c8813b0972 0xd5408f80f9122a 0x37c22e836d0096 0x334453843d08f2)) (q (w 0x16a437640df817e 0x233c1f08cfd18c2 0x18421e80c308ba 0x37c21e847906aa) (w 0x2fe05f8721019a 0x117422c80b31611 0x11e41aa88a70096 0x37e030843d19fa))) (q (q (w 0x3534151871b0349 0x3f41b6836b136e 0x2cd41c5878301be 0x10f423c804b06aa) (w 0x18439080cd114e 0x11e41aa8371017e 0x2fe390843d019a 0x135c0bd40cd8fe6)) (q (w 0x1fdc066837109aa 0x2fe0308721017e 0x2fa066cb551019 0x6445aa40df9856) (w 0x1ac4217851082f7 0xed42ff842c834b 0xcdc02181890d06 0x884114847d02ce)))))) (q (q (q (q (q (w 0x21744db81490456 0xaec14e829b0376 0x2fc21e82f71882 0x1b7c37e872508ae) (w 0xf841e186e90e12 0xd4c03084d709aa 0x36ca0a4c36b06da 0x52406f42a38352)) (q (w 0x6443d380cc8293 0x233c07080be819b 0x17fa0a4c0cd0292 0x22544f343558ba6) (w 0x219c6a680230052 0xf841e18457017e 0xd4c03084d709aa 0x10f40a48783178e))) (q (q (w 0x5263ec80df017e 0x257a045c3530115 0xdc65d685890b6e 0x22a151c2a30f99) (w 0x12c1f084c1113a 0x229c21e847906da 0x334025c0bf0292 0xa6c18e408b81be)) (q (w 0x1c6c386862704a2 0x1b1432c8cd31a26 0xdac4db838b1a9a 0x3f41a9843d06da) (w 0xf84030804b0202 0x1e0c23c88a701be 0x52421e80bf0116 0x5242a488a68097)))) (q (q (q (w 0x12c21e845b178e 0x6ea025c7d9017e 0x33ec681408b844e 0x1bdc52286270e36) (w 0x1bd412486810632 0x9b416a82d30dda 0xa6421e84770716 0xf0a06fc4d70006)) (q (w 0x414366885d07ba 0x1e2406f847d0e1e 0x2fc0258003087a 0x37e03084d709aa) (w 0xc21e87890271 0x2fc453810511ee 0x217206fc0df0096 0x116403084d509ae))) (q (q (w 0x116c06780030f12 0x2fc025843d01be 0x4e467f88f68273 0xa6406f845908b6) (w 0x184001843d0f12 0x21fa025c04b017e 0x1e1c43f406197e6 0x16744c8888906d6)) (q (w 0xd8c02587e90b3e 0x21fc0618a22817f 0xa5c05f8b4d08ba 0x1fa42cf85a10c4e) (w 0x2fe0258803087a 0x168431382991035 0x12c05f859f087a 0x2fe14c8b648097))))) (q (q (q (q (w 0x1e6206fc9e90ab5 0xafc36e413981aa 0x9b625f88ce8293 0x26a21a9c01d0d95) (w 0x6fc4e943dd8b0a 0x115e534888e885b 0x2d7a2a4c06f0eed 0x44c42c45a9897e)) (q (w 0x178c2ad4681821e 0x1b7e06181ee8dbb 0x1c2621884350f5d 0x2443d789831285) (w 0x10dc4fa84eb09c2 0x1c363e88ac70d62 0x29401584350119 0x24413d81dd015a))) (q (q (w 0x7ba015c9830612 0x13ac3d7470f82ba 0x1c8654e888e8e37 0xe8460d47258f8a) (w 0x7d454e888f0bc6 0x216415380e5058a 0x9f4392807d00ee 0x1f4423889830602)) (q (w 0x1c9627581a48743 0x19ec33085bb0f5e 0x1ac464f83a10cee 0xac39043a18322) (w 0x9cc3bb807f0fa2 0xcea390c89f0322 0xfb4288433b862a 0x1a7427688110ce6)))) (q (q (q (w 0x1c8419d47898cbe 0x59422e472185da 0xcee21e82730676 0xba416481c10d01) (w 0x1c8419d87770dbe 0x1e24451889f06d6 0x147c25f81910742 0x303c3cc47218096)) (q (w 0x1c3e025870f0e42 0xafc13d858f0405 0x265a390c9830056 0x219e13d893d09fa) (w 0x13ec21a8c3b132d 0x1c8443380ad014a 0x3940758859011e 0x1c3417488df0f12))) (q (q (w 0x1c860c887d100fe 0x3ac15f8cbf10b1 0x2e8a433c13b01ca 0x7d41a24895829a) (w 0x39444a82c50f5e 0x1f403b8859054e 0x1f444c1827d10ce 0x1eba433c6b10322)) (q (w 0x19dc33d86610b76 0x644358872510ce 0x1e2419d88a290cf 0x1ddc0c48867113e) (w 0x1e640c8836b0e42 0x12fc38780f90206 0x12c197851f1042 0x64438688668e1f)))))))) (q (q (q (q (q (q (q (w 0x1c862f486148e1b 0x219e4c1867104fa 0x394075809710b1 0x1c3e3878b5e912b) (w 0x24e244cc13908b5 0x227641b87d111d2 0x7e2387c04b0e1e 0x70c3bb86d504f6)) (q (w 0x1f442c48f7910a 0x2eb248ac4b90276 0x2a54447498b8d62 0x1ddc47b802b03a2) (w 0xae0c887d11306 0xcec1b1803f0a7d 0x1f4015809f0312 0x15840c889150d02))) (q (q (w 0x262c44f8a770592 0x12fc0e182c50c6a 0x292201fc04b110a 0x2f3c22b433b8b96) (w 0xfc075885900ee 0x22142b081c3087a 0x162429d403f8096 0x62450244578b6e)) (q (w 0x2454340807d0056 0xbb418a85610322 0x29dc22b889f0592 0xfc4ff88850386) (w 0x1a9a015c04b087a 0x137c3d784cf0b82 0x70c1628dbd09d2 0x5245f2403f8d3a)))) (q (q (q (w 0x17040ed87df03f2 0x70c48986731306 0x1dc136869d0cbe 0xfc06180eb10b2) (w 0x1f44410802b1146 0xae02588850ac2 0x20dc3e9891919b5 0x12c44287d10056)) (q (w 0xfe50c87988057 0x170c016825d0439 0x18d4153867501ea 0x246416482c1068e) (w 0x20dc18287d30d6a 0x208422a802b007e 0x12c44281c30fa2 0x5244fb839e8057))) (q (q (w 0x260c0ed809505ce 0x7e412b817e805b 0x13f410e81db012a 0xfe33c86770b86) (w 0x133c27c88950f5d 0xb0431a803f098e 0x2f3c46f802d18aa 0x2454075885900ee)) (q (w 0x70c2b087d10322 0xfe4e9821c805b 0x12c23880f90059 0x14fc1f7837e805b) (w 0x40c01687988293 0x208438788850056 0x29c401f402b8096 0x80c12a898318aa))))) (q (q (q (q (w 0x36ec164402d83fe 0x1dc08988de807f 0x163435b865484bb 0xb9e3dc853a84db) (w 0x19ca1cfc4a51749 0xfa340c699176a 0x18bc1cf403f9b3a 0x26f422e46a7858a)) (q (w 0x28a47bc43d0e1f 0x28e408867307da 0x1db236fc6df0d4d 0x172c5d3827b096a) (w 0x220c41689830dca 0x282c5688655110e 0x1294650826d073e 0x3ac39b87bf0d5a))) (q (q (w 0x1a9e36f86a701ca 0x28a36fc39f0055 0x1ab4252826d0b52 0x1b7e36f802b0c52) (w 0x172c0a080f9143d 0x9b432a888303ea 0x221c1c586ad094a 0x26de320887d0c7e)) (q (w 0x1ab4252826d15a1 0x1b7c1cf89b7057e 0xb2353c02b0d4e 0x322a016c1c3129a) (w 0xb403e807706c2 0x1a9c2c581c30ac2 0x2762353c02b08aa 0x36d467046df8716)))) (q (q (q (w 0x1b42e98ce0936f 0x179c22e49e98d0e 0x1e424fac36b087a 0xf741b5843d17ee) (w 0x13e401f49f78d5a 0x1e5c5c3879b0d02 0x18bc31a8ba5096e 0x1ab41b580c3058a)) (q (w 0x6c422e89f70a32 0x27dc1b5843d19de 0xe2c4ec802b0d4e 0x1a9c015843d13ee) (w 0x13e6320865c807f 0xfe353803f13e9 0x40c35683dd1b8d 0xfc40b878f087a))) (q (q (w 0x1ee201fc6a70056 0x197629e853b0076 0xb12340c5cb1321 0x1a9e315862f0cba) (w 0x1a9c3dcc6ad0c9d 0xfc4fac58b0386 0x872015c02b08aa 0xb0c16482a5037a)) (q (w 0x27de0b4812c807f 0x28162e781d30a9d 0x1ffa505c1990ebd 0x202c2c5880714ba) (w 0x1294650865504da 0x1ab41ee884f1002 0x28644ec87809433 0x10f435683dd109e)))))) (q (q (q (q (q (w 0x12c01588090fe6 0x291660c84589447 0x18fc51cc65f1471 0x2a560e2837e9493) (w 0x11e2460c18b1181 0x9b2584c39109ae 0x10bc4334b55894a 0x70c353864e90cf)) (q (w 0x10945cb4b5f8b16 0xe862d483a096cb 0x115c03e807706c1 0x70c2b08589005a) (w 0xf2e2f583ca8b53 0x2e5e26f84e90f5d 0x19725d1c27d0c2d 0x1a825d2c94b14e2))) (q (q (w 0x16f418f46a18c7e 0xc141a3867516e2 0x12dc59282910c52 0x2f96037875e978f) (w 0x198c10e80530db9 0x133c6b94bf38c62 0x170c18f4bf7898e 0x2c2c60cc6750692)) (q (w 0xac42964c3b832e 0x1d3a158c62708ba 0x9bc1aa4c5580ee 0x31de033812a98c3) (w 0x17242ae4c7b8202 0x109413586049917 0x33cc0148ad2993b 0x7a612a81e895a7)))) (q (q (q (w 0x1172651c58b0ca5 0x62c4f545238a46 0x32e62178d1a93d7 0x267a65fc4330a29) (w 0x162c3274cef86c6 0x66c61e814299f7 0x6ac0fd4c3d894a 0xbc0e74cfd8352)) (q (w 0x33fe5b6878e839f 0xd22681c58b0ca9 0xbb4684c30d0306 0x40c45782d3116e) (w 0x7546714d138532 0x30ae1b58c2a9a47 0x288a645c3851915 0x3e41694c2b9856))) (q (q (w 0x354e18a82991a8b 0x28ba6b1c0210765 0x117442e84d50cb2 0x2c245348107020a) (w 0x2c48a485d887a 0x14f44c7865d06fe 0x14742bf891b0362 0x1154070885d111e)) (q (w 0x1ac444f888510ae 0x35140258a230322 0x12c35a8837062a 0x20843cc8a230532) (w 0x228a42ec04b1856 0x2176025885d0d3a 0x2456143827b0439 0x2172584c6b5106d))))) (q (q (q (q (w 0x2b4a0f8ca2303e2 0x226415d829d0986 0x47c42b82f71882 0x2174584843d01b6) (w 0x228c26a84d71446 0x330244cc04b0d3a 0x23cc19f4ad38d96 0xbdc0c386e90576)) (q (w 0x117422d83e10786 0x13540f888990002 0x1ac4451889f09ae 0x36c42b843d0d3a) (w 0x288c42e804b1612 0x229c081882083e3 0x7c6025885d03e2 0x215e26384cf0f5d))) (q (q (w 0x35d242ec17b106d 0xcac4ee4899861e 0x235a479c6450bda 0x12c41048d7831e) (w 0x115a584ca231886 0x24f2615c98b0c62 0x2c2442e4d4584f2 0x217602587990fa2)) (q (w 0x2d4a6b5c5c3121d 0xdc4330842f0866 0x2d4e4c58c2b0f66 0x30da6b8c0210575) (w 0x134c08f847108aa 0x36c21e8b07032e 0x2084453c103114e 0x20dc511885d03e2)))) (q (q (q (w 0x288a0f8c04b1612 0x1ab40f8485d81c2 0x43c08987469aeb 0x35f61b189409af7) (w 0x20626c1c429075d 0xf743c84d8587ba 0x36264528d849b0f 0x98c08381051521)) (q (w 0x288c21e84d709aa 0x162c47b4d8b90ba 0x23de3c184a50caa 0x20640f88d7507b9) (w 0x404613896e9b1b 0x23dc6c68a9d01fa 0x288c21e84d709aa 0x362442e8d7503e2))) (q (q (w 0x23de6ba81f1087a 0x1b944b7ca091b0d 0x10f46c588a503de 0x23dc42e8d7503e2) (w 0x1b9647b8a230762 0x146415886571489 0x207a158c43d06d6 0x201640c8823100a)) (q (w 0x217626384cf11f9 0x2b542f58d651932 0x1e9c66188190cbe 0x208a47bccf11046) (w 0x23da402c80509da 0x205a47bc82309da 0x208c31f8cfb0562 0x35d40f88a231b0a))))))) (q (q (q (q (q (q (w 0xe7c3cd46e58dca 0x35942638c98948b 0x1df432f8ad51b62 0x24ce49982b69987) (w 0x1b965118c430dc9 0x36160d484570f99 0x30ea6c3c7c311ad 0xac43c78cfb0c52)) (q (w 0xf743c8877d1446 0x198c48c4d899aea 0x36266c487849b17 0x363646b82b10f7d) (w 0x35d46c6858b16d9 0x2fa44824d8d9446 0x363425280e10caa 0x35d46c4864b087a))) (q (q (w 0x1f0c0bd49059446 0x35d41ee8905105e 0xa141a449059b12 0x65c5858285869e) (w 0xbb46848d0e9617 0x35d46894d09916e 0x33ea689ca2301b6 0x20b425f82ed12d6)) (q (w 0x344c15888cf115e 0x288c6ba890501b6 0xbb40cb82848563 0xac441787c3115e) (w 0x35d41ee8a23120a 0xa143d38b0a850b 0xa16142880d1aea 0x2a741b580f91879)))) (q (q (q (w 0xa2c07b42b18716 0x306418382ff1536 0x3e446f8c4d14a2 0x18a4252819b0f3e) (w 0x24cc46740f7873e 0x172c07b8a1e920b 0xac43f285870fda 0xab422a877f16da)) (q (w 0x95c49e40f78716 0x3de14280f68563 0x1dfc499c641073d 0x3dc142896b8fce) (w 0x206207bc2850fb6 0x1e9419049a99352 0x30f6142877e8f4b 0xa1461e8bbf073d))) (q (q (w 0x107456a40f781ee 0x1f5a347c65f0d1e 0x7343eb4bbf860a 0x289c09b8c18987b) (w 0x245c2818bbc826f 0x1e041828a6d12fe 0x245c3eb4a6d8efa 0x29b65368bbf073e)) (q (w 0xc14107850315ad 0xd24117831e841f 0xa945124c4d9482 0x2dc4117821d0cc6) (w 0x1f5c5b88136944b 0x2efc1cf8629187a 0x3dc1428a6d0efe 0x4de2528bbc81ef))))) (q (q (q (q (w 0x278414280f70fb5 0xc7c1a540f7850a 0x15f45f487e493c3 0x36c357843d0c9e) (w 0x1f9c36f87d894db 0x289236fca6d087a 0x65c52083490646 0x193c328820f060a)) (q (w 0x1b7c35787d70f3e 0x2412107c0f7050a 0xa1406d87d90532 0x83c31486af01ee) (w 0x1abc18281cc81ef 0x289c2818c18839b 0x1e7c182890b039a 0x83c31480f70fae))) (q (q (w 0x26ca07bc6af050a 0x2b5419589831ad6 0xa1407b87da839b 0x83e5f4887e81ef) (w 0x2fa443f8cfb0fd1 0x1e4c06d86af087a 0x2d7c3f44285826e 0x115406a8be910fe)) (q (w 0x4dc3c986af087a 0x4dc1428802826f 0x245a09bc0f71062 0xc1448584bf13fe) (w 0x168421e8c151006 0x206c31486af0b3e 0x3de07b8831026e 0x1ee209bc56f1069)))) (q (q (q (w 0x1f9a142c0f70aca 0x19043c887c311ae 0xa1407b856b0d5e 0x1b7e5b687908647) (w 0x15bc20684a50f2d 0xc8c36f8cff0caa 0x18ac07b856508aa 0xc8e35782850c82)) (q (w 0x2fa236fcbc715a1 0x2416191843d01aa 0x1b7e35783050dbd 0x1f0c43e8c3b0fcd) (w 0x26ce35786410c52 0x36c14c8d09056d 0x28962b7881e93ff 0x11544ff8817081a))) (q (q (w 0x159435789b30c56 0x3dc1428323120a 0x298c2b787ec8647 0x18a43f287d7060a) (w 0x1b7c3ff49ff8d5e 0x29062b788068dbf 0x10345208305124d 0x159422a89ff0dbe)) (q (w 0xc8c317862b01ee 0xc8e14289051366 0x4de2b2840d026d 0x1904417856b01ed) (w 0x20b236fc2850646 0xc8c41786df026e 0x1154142862b0c82 0xc1c27b40f781ee)))))) (q (q (q (q (q (w 0x14ec01e8c7306fe 0x14742db857b0a72 0x12c0f887ee826f 0x235c3f7428581ee) (w 0x1ad407b87d10f32 0x22142ba889e8647 0x16e02d855e8dbf 0x724482c4f706fd)) (q (w 0x26ce183831e924f 0x27fe4a689190401 0x156a292c5ed0a49 0x14c0fd45ed8bda) (w 0x1f4c0e1842d1232 0xc1449347d38a3a 0x16dc09b853b0a72 0x2f243f687e50a3a))) (q (q (w 0x241429c41378aca 0x147422b85b7038a 0x241446b878e920b 0x159422a829119fa) (w 0x1e5c3e688d6924f 0xd3a493c9271483 0x32543c882910336 0x15e42bb8137124e)) (q (w 0x2dbc4d7492788aa 0x306c2db840f0f1e 0x2a9c2f186170c22 0xc1c029829119fa) (w 0x29062388a4105fe 0x249c5208d870f21 0x11542bc8577026e 0xa1619182850aca)))) (q (q (q (w 0xa12493c05313fd 0x290448242858d6a 0x1fa4449887f0d66 0x12c2b285790aee) (w 0x115414288971112 0x18c44ce428581ee 0x16dc4918a63097e 0xc8c2b8804a933b)) (q (w 0x37c2af4285850a 0xc1c190852481bf 0x35141a54323954e 0x29062b487e68a4b) (w 0x22e4e1808b115d 0x21f2536c0db1335 0x27c25b6c8830ada 0x3dc4534b6f897e))) (q (q (w 0x3dc4048821050a 0x18442f18aa6914f 0x23641488905920a 0x1e8c55f88071002) (w 0x16dc48248d98aca 0x115414888171032 0xa8a482c04b0aca 0x6a40d787bf05ce)) (q (w 0x241440f42a3801a 0x159409b82a30ae2 0x115402585790aee 0x15c409b88d914da) (w 0x229c02585790aee 0xa8e35a828508aa 0x2e921dfc3bf0519 0x227415148a78386))))) (q (q (q (q (w 0x205a44ec0f70fde 0x220c1278183181e 0xc1422a8137114e 0x12c2b285770af2) (w 0x32f445387ec826f 0x15e42b281370d66 0xa8c182889d0096 0x1eca09bc28508aa)) (q (w 0x93e1bf83e907de 0x147422b8539038a 0x20d4416882f0b6e 0x15942bc85770ae2) (w 0x14c2f642858fb6 0xa12151c645043a 0x4dc41b804b08aa 0x15dc025428581ee))) (q (q (w 0x3dc09b883707df 0x14742b8882e8bdb 0x16dc3ed81c30a76 0x12c2b285ed105a) (w 0xa1407b8137106e 0x14c2f7855a850b 0x19843318aff043a 0x20d22f6c7ab0c52)) (q (w 0x12c14287b38af2 0x1ac407b8137106e 0x4dc41b804b0f66 0x16f410e40f781ee) (w 0xa161418a2c826f 0x2c0a308c2550c21 0x17a430747b38b76 0x184613086108c1f)))) (q (q (q (w 0xaa244ec1d11915 0x18c429c853b09ee 0x161c2db86ab14c6 0x236633086d0914f) (w 0x2772482c57b17a9 0x310c3ec49dd8be6 0x19cc3188d38945b 0x1cfe1ef873e94db)) (q (w 0x27725d2c3ed1021 0xb7418549dd8d1e 0x28b651680f6977f 0x1b2a5d2cba50ce5) (w 0x8dc4e94bc786da 0x9bc6d742378b86 0x28b651687d693a7 0x157a032c5cd00c9))) (q (q (w 0x99c6924bd58736 0x2bc204ac09b012a 0x124c0f9409b806e 0x99e34e8b5083e7) (w 0x332a578c5751969 0x1ac41a24b518d52 0x303e0d78d84868b 0x203a566c3571599)) (q (w 0x15b4547480f89ea 0x30561508d5a951f 0x1f2a01fcb71007d 0x3343ec47cb89ce) (w 0x25e0088096819b 0x103260cc59b19a1 0x15fc3e9440d8b0e 0x1962ce80648fa7))))))))) (q (q (q (q (q (q (q (q (w 0x91a04ac25f0129 0x14084424783a6 0x30ee18c8b4e8213 0x219a61ec6451985) (w 0x18c42f648678d62 0x22561e788948bdb 0xe02639c0091711 0xfc432a85311802)) (q (w 0x19cc24f862d08ce 0x1ab45188629099a 0x314e2b58c529917 0x1f2a60ac4451829) (w 0xf3c04b47cb8936 0x2c2e35a8b0a812f 0x326261ec69d1879 0x1f0265acad51aca))) (q (q (w 0x1fc40f787e50afa 0x2f5c315840c9987 0x18ae27681cc881b 0x1f9445284d30399) (w 0x1a643f3879f03de 0x10f466187f10c7e 0x14cc33d41cd945a 0x2f5e20785588a67)) (q (w 0x180a661c16108c1 0x21d44b5473f8e7e 0x33a40dc4ccb8a86 0x1d740398bc48373) (w 0x9cc46f8a43027e 0x29a419b80f90322 0x103451387ed05da 0xe7c31781ef0fca)))) (q (q (q (w 0x1ab443a877f094a 0x1f6418a8ccb0fce 0x10f422a8a2d039a 0x198c09b41cd81ee) (w 0x201209bc6770cf6 0x3dc372856b0aea 0x99c42e8c0a900b 0x207c2b788f690bb)) (q (w 0x1b94402881710ba 0x208c40d863f0d32 0x83c372469981ee 0x1a664cd8698841f) (w 0x1172402c87f0dc9 0x33c4522485d9afa 0x221c20688a10ade 0x3dc22a86e50f82))) (q (q (w 0x1a660f781cd0d32 0x1a6634c87c11135 0x1a642b2858b1009 0x1a660e680f703de) (w 0x26a2402c18b18c5 0x3dc372856b0d5a 0x9b45128cde90eb 0x15bc206881e84db)) (q (w 0x21d435689a9102e 0x206c07b84550dca 0x15942c5820e90eb 0xf74400420f887a) (w 0x21d41d886ad183e 0x1e0a1d8c0f7041e 0x3dc107826d094a 0x206c372426d8762))))) (q (q (q (q (w 0x2172136c0f704da 0x1ab44b7485d887a 0xa6469d88a690eb 0x11543c0878f0f2e) (w 0x1b940f788750ade 0x9b43568a090f26 0x73410786990762 0x285c3c7426d81ee)) (q (w 0x1ab450481ef102e 0x734107826d13ea 0x28a0e6c45501ee 0x1c6a107c661098e) (w 0x18c433c426d89c2 0x233c2db8457097e 0x2174447856f113e 0xadc15c82ed0362))) (q (q (w 0x221407b82991612 0x28b440481ef039a 0x19e21d8c1cd1042 0x1a6625f836312be) (w 0x1e6238dc1cd1041 0x288c3f7485d830e 0x17fa43ac2ad0aea 0x16a43f748a7845a)) (q (w 0x263c19648cf910a 0x70c196c787005a 0x217445b48f78a3a 0x73407b871b0f32) (w 0x22545d1803e8e37 0x1ebc21788670bc2 0x1c3426784c704da 0x1c3607c888f0322)))) (q (q (q (w 0x2c241d085650ad6 0xec407b87d10fde 0x73444f871b0d62 0x227c38d83b1119e) (w 0x1474196471b839a 0x70c2b2856f111e 0x21d444287ef1612 0x3dc1d884550e36)) (q (w 0x1c341d041cd839a 0x1ac42d488850ad6 0x3dc58485650fa2 0xe862768748865b) (w 0x15bc44288f7111d 0x1dfa1d8c5650aea 0x10c4288470d81aa 0x25604a81788e37))) (q (q (w 0x25523a4c70d0399 0x12944b58a6901f2 0x30c21e8749023e 0x3844004749839a) (w 0x22560cd8d7890eb 0x29523a4c7490fdd 0x365c0e648cf8d56 0x7340708a1891ef)) (q (w 0x18247bc74911ee 0x1e42030c59b0b3e 0x40c3c9495f81aa 0x364c2b58a9d0dca) (w 0x73450485e712be 0xf7422a8b5f01ee 0x25ae3a488f70d5a 0x16744448c5310fd)))))) (q (q (q (q (q (w 0xf744b585650dca 0x115407b86ad16be 0x1c02372c74911ee 0xfa47bc27104de) (w 0x384404496b9306 0x1d224b7c6e5039a 0x25bc0e68139065a 0xec444f41398dca)) (q (w 0x11540f8896f0272 0x4e637288970e92 0x116a0e6ca410fc9 0x159421e890d0d32) (w 0x1f920f8c1390096 0x4e4025832d8aee 0xd0444e868a8763 0x1b961f4837e8d33))) (q (q (w 0xbdc48689c50575 0x1d26025856501c2 0x227626384e10a1d 0x18445d686290db9) (w 0x267422c8983097e 0x16dc28e853906c6 0x243618a87d88c23 0x25be28e8c751209)) (q (w 0x266e2db85651792 0x26744cd86111791 0x159421e83b10d62 0x2f4409c804b0f3e) (w 0x12a1d8c1390096 0x16fc15146119532 0x53c25e45bf8c02 0xfbe1f781389337)))) (q (q (q (w 0x205a4cec57110f9 0x3dc1f787ff1886 0x714358824e87df 0x115428e89050a72) (w 0x3dc197804b0aca 0xfbc2db83b10272 0xaec0d88db2849f 0x7c422e82ed06c6)) (q (w 0x7c62db83b1087a 0x21d24d4c5711001 0x4e402581f10ae2 0x93c4d4824f07de) (w 0x1e420f8c1390096 0x872127c78f0ad2 0x26721f7c98315da 0x177c53f48758aee))) (q (q (w 0x26760d581af0faa 0x1efa4e2c5770f1d 0x32e430b49f58aee 0x9f42f187c51836) (w 0x28261f787c5842a 0x10f42388b07193e 0x7c44fa86b10aca 0x10f609c804b0762)) (q (w 0x30c4b5820b0f89 0x11c44fa8875087a 0xec409c804b0aca 0xd8221ec6b103e2) (w 0x219c00a8019001e 0x131c267863114c6 0x70c6078c2b08ae 0x17dc0f886b1087a))))) (q (q (q (q (w 0x2ae45b641f18762 0x115e3188676887b 0x1f163e685730f7d 0x7c409c8cbd0095) (w 0x201c2b688009433 0x28962bc881e9447 0x33da516c579100d 0x1d22103c20705de)) (q (w 0x4e407b8a190a3a 0x4e40f8804b145a 0x4e40f8804b192a 0x3dc6a5878681ef) (w 0x36423a4c3b11432 0x4e4025857903e2 0x1dc1ad4a418e92 0x15840168d9d00fa))) (q (q (w 0x1e1c3a480c31482 0xec409c804b0aca 0x12c64a80f71432 0x1f8407bc13903e2) (w 0xaec0db803483e3 0x1ab463743b1917e 0x286602788c48e93 0x1b42520c6611021)) (q (w 0x2392522c4c909a2 0x178c30b43238646 0xe601c846e91cb 0x29561a5827f1279) (w 0x1fe632f87f91199 0x274e19c89d30679 0x133c6284a7f9982 0xddc29f4ab9898e)))) (q (q (q (w 0xac41a74aed8b82 0x95c10e42b18692 0x24262e489089613 0x17f25b6c26f0761) (w 0x16143a44ba38852 0x208440987498c82 0xf725e2c7d901ee 0x9ac5c743dd8d5e)) (q (w 0x33025c7c33f025e 0x7144f14c1b84e2 0x182464d4c2b8a3a 0xe140fe85110aba) (w 0x231c23e806309a6 0x3362304c6250256 0x2de4296852907c6 0x187c31182af13aa))) (q (q (w 0x33b46698ada855f 0x1b1437d85d318c2 0xbbc1578b5d1a9a 0xabe08080fd117e) (w 0x4041578b6d066d 0x36bc1d842af8ae6 0xbc417c86fe87c7 0xce460d833e8a5b)) (q (w 0xd9c21483e6918f 0x196425843e78b5a 0x2e8a258c4d50886 0x2b6e66983c30b5a) (w 0x2db617982fb0dfd 0x2db415d81b50069 0x35343658adb0ba6 0x24ea5d1c10101fa))))))) (q (q (q (q (q (q (w 0x24ee0db8b5d06de 0x1b34222829d0169 0x5541f384b10786 0x2b6a05ac16102be) (w 0x6d436680350ba6 0x57e15b82bb053a 0x21442218af10e39 0xfa41c0429d88f6)) (q (w 0x40456982ae9837 0x1e244118ca701fa 0x206c00184cd032a 0x160c40f80f71026) (w 0x15fc40b88bf1276 0x2b4e40287610aca 0x2c2a637c2ed0561 0x2b4c4068c758f4e))) (q (q (w 0x13841a288fc95a7 0x207c6bf87250526 0x1b2c0ca8cc1055e 0x15dc402893b0ec2) (w 0x204c266881b0006 0x22fc08080fd01ee 0x13b465a42af902e 0x22fe32f86450d3a)) (q (w 0x36ba64dc1871019 0x1b2c53f88c7040a 0xc64d812f00da 0x208c08080fd1036) (w 0x329c3d384cd117e 0x207c07b8813101a 0x29fc3588b5294ff 0x329c45f8823055e)))) (q (q (q (w 0x3dc40987a7099a 0x2f143f9880d15a6 0x2d40af42af8fb2 0x208c40d8003102e) (w 0x3dc40984cd0646 0x182205ac81f0f4e 0xadc15d80530362 0x60c35a82ed05fe)) (q (w 0x147421689e10252 0x1b43b0828f016a 0x19c2bc840700de 0xc8c41186b515a6) (w 0x1e9c07b8813099a 0x207c09481830256 0x134c4848616816b 0x1d841488ac7086e))) (q (q (w 0x4ac0c1806f016a 0x208c35a8ad30252 0x3dc40984cd0646 0x24ec5d140b58f4e) (w 0x207c40d8003102e 0x5fc18e8af282bf 0x904048861f0536 0x29541768aa7056e)) (q (w 0x6cc37b431d865e 0xaec12086c30536 0xbb4553870b056e 0x318a0d9ca55063a) (w 0x6cc3b0829b830a 0x57c28e842d063e 0x206c0018579080e 0xc8c41186b515a6))))) (q (q (q (q (w 0x1e9c07b8813099a 0x40407e819701f2 0x35fa05ac81f016a 0xd1447e84e10536) (w 0x2d42fb82910e4a 0x3dc40984cd032e 0x2f143f982af15a6 0x1d469740b58fb2)) (q (w 0xbb419a8bf082bf 0x2d605a87828367 0xb5c56f89e918cd 0x230c0018481071a) (w 0x3434240429b8206 0x85c0818cd50b92 0xabe2c182178206 0x141218ec29b100e))) (q (q (w 0x89c19881d91062 0x20f416c824900ce 0xb4c16a8c670252 0x141608182991236) (w 0x150c2828a170fe9 0x55460a4505816a 0x924033806d19c2 0xb546338129107a)) (q (w 0x40c00182991a1e 0x2c004811c8c13 0x10d4462808d02fe 0x2a9c048814b014a) (w 0xa3c3d18a55060e 0x182418e400b8d6a 0x1334005411d8a86 0xc762228ce08017)))) (q (q (q (w 0x1d7c08e830d0015 0x4a4031806f0306 0x1414081847118ce 0x150c05a86090ff6) (w 0x1334191400b81ee 0x1fec3d1800b1016 0x2d42a180f70c12 0x18243eb400b8a0a)) (q (w 0x2e05a85430016 0xc7208ec43118a1 0x325c622847b0636 0xaea18ec1030006) (w 0x1e12282c2f51206 0x1e0405a883d05ee 0x65c637470b8016 0x13343c0877d107a))) (q (q (w 0x2d407b878b0d6a 0x11fa005c70b0016 0x13c63e40b5809a 0x65c44e81a10a2a) (w 0x2e7c4d1470b899a 0x8dc53648fd84c6 0x10e466e8380846f 0x11b4481c3e9081e)) (q (w 0x13343198661158a 0x278620985629213 0x17f24d7c015135d 0x10644d749e98af2) (w 0x14c1bb855f0ab6 0x18cc331866108da 0x26be2bf851d0c52 0x2b1a52ac0d30015)))))) (q (q (q (q (q (w 0x641ad4a7f832a 0xdf41bb83d7002a 0x641af846c95a7 0xf5c00a800f16d2) (w 0x142450983b695e7 0xd9c4454a13884a 0xeca445c3b7076a 0x29543f94b5398b6)) (q (w 0x9c012852a9747 0xa7c67087ff1832 0x2de426a857f0c46 0xe3416982d715be) (w 0x12044bb8217080e 0x230c00185430af2 0x201c3eb8103062a 0x1f5c18a82ae8a57))) (q (q (w 0x34c40487f50a56 0xb5a157cba30016 0x120464b8473136e 0xc72239c0030206) (w 0x2d60818c45016a 0x29543eb87a31615 0x30c441342af855e 0x26d218ec6ad093e)) (q (w 0x233c18e452b85da 0xabc07b87fb093e 0xabe52a800b0186 0x2d4a18ec4cd117d) (w 0x5343b3438d871a 0xabc18e880a936b 0x295407b87fb0f46 0x26de16f830a855f)))) (q (q (q (w 0x268c083826f19c1 0x1dfa5a9c26318be 0x1e145d1c77d1616 0x150c3c18b53178b) (w 0x374065815b0006 0xabc3cd87970f02 0x1bbc47e415b8016 0xbd413786ef8df6)) (q (w 0xc5419c833d05de 0x1e6c3c985430f06 0x56c15787970f02 0x7620adc2af178a) (w 0x1b0c37686f91602 0x23f64d183150006 0x98c083810501ba 0x1e0400585430f06))) (q (q (w 0xc7c1a6400b855e 0x19dc33983070c1a 0x14442198c7d0cc2 0x65c39286b10efa) (w 0x178c30a4bf1899a 0x2f9c3318aa7051a 0x13ec63e85bb1752 0x1c2c3928bf109c2)) (q (w 0x1df40058785032e 0xabc07b878b099a 0xabc3cd815b0d62 0x1e2c3be831c8017) (w 0x2e00580f7055e 0x2bcc4f9841f0a19 0xde401b837d19ba 0x1284234844d08de))))) (q (q (q (q (w 0x107e139875c82b7 0x1d4a385c6b50fb5 0x23c05349f3951a 0x3056546881e97e3) (w 0x2a343b081891081 0x2f0446f8077083e 0x39c0768c1513e6 0x12844aa84a10186)) (q (w 0x134c4d048418016 0x66c35a8a7b05da 0x1d4c3a68747107a 0x305635a82b09343) (w 0x1f6441e82ed0fb6 0x644009814300ee 0x210425084cd1342 0x2c07680e70186))) (q (q (w 0x21040c88c489083 0x107c63448418016 0x50c5e080770ebe 0x3b43b388070942) (w 0x1fcc18a800b01ce 0x268600581911016 0x1ad453d8a190a29 0x26844a3c7f5128e)) (q (w 0x210400584a1099a 0x210600584a112aa 0x39c076811313e5 0x98c3a649a18186) (w 0x3e40c880bd0ea6 0x2684550844f1756 0x2c089800b0942 0x34ec1a440bd9082)))) (q (q (q (w 0x1ad453d829902ea 0x4c408987470ea6 0x133406180e701da 0x7444f041318942) (w 0xfa414c82d5001e 0x29ec286880d1af6 0x11ec23e84d3070a 0x2eac266819101f2)) (q (w 0x113431b843b0c5a 0x2f409884a11542 0xcda05ec8410016 0x9cc215833d0366) (w 0x56c319875f0af2 0x44c3b380ed1802 0x133418a8191021e 0x201c3f989470942))) (q (q (w 0x210405e880b1012 0x2f600584cd0942 0x4c641e80dd16a5 0x56e131810505ee) (w 0x4c613181050261 0xf5c1af835b1849 0x10cc00a800f0032 0x133428a81a10eb6)) (q (w 0x6440bac6b10942 0x2f600580bd0367 0x20f415a802511f9 0x41c17b847d8532) (w 0x210618a826315be 0x2f247ec3811849 0x210440949479916 0x251c43687fb0a86)))))))) (q (q (q (q (q (q (w 0x1edc0bd484181ee 0x210441487e101ee 0x210607b89470016 0x34c24d0cdcd143d) (w 0x15ec4b749e1884a 0x18a468b496f8b6e 0x242c64f845707de 0x6f41604a19860a)) (q (w 0xf5c226863c96a7 0x11b2618c1ad035e 0x3c00a835f01e6 0x170456983d70032) (w 0x197c1958c98988b 0x316e3188a629893 0x2b4a637cc630eb9 0x326e5d683710cc2))) (q (q (w 0x233440883f108dd 0x66c0ba446f8cbe 0x31ee63d8034919b 0x27c265ac63308cd) (w 0x185265cc46d0186 0x332e21781a5083a 0x72e29f81cb08d9 0xbfc553828d0e41)) (q (w 0x133460587f08e43 0x1b440cb872499a3 0x276a66fc90b0cc2 0x2b0454149db8306) (w 0x33a64858633060a 0xc145f385bb19bd 0xe843f84cdf899a 0x23b2676c4cd0f3e)))) (q (q (q (w 0x4da476c4cd0a3e 0x273c10e4137954e 0x18c4331842d0c02 0x30224e7c5890b6e) (w 0x314c3c84c09864a 0x6d449d8c7a99e3 0x2bd41a54c7b8576 0x343c186819719f7)) (q (w 0x1ecc5f34cff8532 0x2bca3d9c4cd1226 0x34263ad88c90b76 0x1d6c3d982ed1436) (w 0x8723d9c4cd0942 0x137c3b282df1b1e 0x1fe463e8a1b889a 0x1ecc3cd8b7d1226))) (q (q (w 0xb7c3b247b3899a 0x1fe46b9830b089a 0x13344058b7d1226 0x6cc3c142df8f66) (w 0x1b2a16fc2df0617 0x1ece06380d702d2 0x13343fc8a1b1225 0x2bcc00c80f29437)) (q (w 0x13345be8a1b001e 0x26dc25e4a1b823e 0x2ea433b85bd09c2 0x2df62668661089a) (w 0x160c2e48c531121 0x1804686c3450c2a 0x16ec2198ba90cc6 0x286c4438b7d1606))))) (q (q (q (q (w 0xe8250dc2df099a 0x3bc6844d13899a 0xb52684c4cd0942 0x149c311851919c2) (w 0x3140b4846d06c6 0x4a409680c301a2 0x16ac4118d178206 0x1334330844d1752)) (q (w 0x221c54c885b0482 0x16ec2198d0c9a4b 0x1e6c0c38d251606 0x344c44388391a12) (w 0x133464f83ef04fa 0x1724629882e9607 0x34361a286150b06 0x10cc5d486630c02))) (q (q (w 0x13345be8aff0b76 0x1d8a5bec82d0f56 0x2b1e0c18185158e 0x13845638d171019) (w 0x19842268ba90b56 0x1eac1f78241104a 0x20b42bb84cd193e 0x16ec2198d0c958f)) (q (w 0x34243c28ac715fe 0x1eac1f7827d105a 0x2b1e2668b7d193e 0x13a45becc490d25) (w 0x34363cd877d0bca 0x2034417830d1991 0x179427486450d26 0x1a4a689c83904ce)))) (q (q (q (w 0x17943fc84e9177e 0x1bfa692c4cd1226 0x4b4189830f0f66 0x40c687821f0252) (w 0x34c40247b38532 0x13ac0d281950ef2 0x13346898d251016 0x343626681b31a1a)) (q (w 0x30bc0778baf1755 0x21425d7c4cd0942 0x1bf46a687c9095a 0x176c3a1874b0e8a) (w 0x2fbc471836f06ce 0x224428c838b0a4e 0x221c44d885b0f36 0x16ac2b285830742))) (q (q (w 0x9f42f486150c2e 0xfec2fb83ef0482 0x108a1b3cc9f085e 0x19140d28173074a) (w 0x99c2f284e90d26 0x2ebc1b380130faa 0xf1426684711a1a 0x300447e4173885e)) (q (w 0x273c64d4367899a 0x12840cd88aa874b 0x1dfc24787d88847 0x1f5c266891305da) (w 0x2e9421188f50bb7 0x11ba3a1c4cd0cbe 0x11be26684a101de 0x643a2c35f1849)))))) (q (q (q (q (q (w 0x1f7c56983d7001e 0x13342508a7b09be 0x176c3e4cc2d0b82 0x26da2edc4cd11ea) (w 0x244c2268765185e 0xd6c2334765899a 0x39c02783d7002a 0x1454107863301da)) (q (w 0x12840cd80a3104e 0x12840d140a3899a 0x83e2f88c088347 0x244c107879f154d) (w 0x30bc5df45f1899a 0x142c2098b13117a 0x158a3efc4e90942 0x7862f781e10736))) (q (q (w 0x133421187c91749 0x17245dc44238cbe 0x30c236862d18a6 0xc843c88783107a) (w 0x1e3c3be840b0646 0x244c17687f90cfa 0x197c266881107e2 0x123c403440b985a)) (q (w 0x2f0c2218cf28f93 0x149c0148a6917de 0x200428c8a6f02ee 0x1ffc59b87a30646) (w 0x40c00187c9091e 0xbb42d5867d065e 0x20441ec88f51226 0x1f26616865f099a)))) (q (q (q (w 0x2d84629859d18f5 0x90440c80d3102e 0x30b42d58323154e 0x1f24266891305da) (w 0x1f246d087f30816 0x102e20584cd11ea 0x102c3e283230879 0x3e449b440b899a)) (q (w 0x1a4c2e48421143e 0xc943c885790716 0xc966a78797187a 0xc84400884f1341) (w 0x40c24787a30646 0x34b23e2c8f50ff2 0x206434982b70b92 0x1fcc191832101a6))) (q (q (w 0x23d43fc87c51b42 0x191461883228643 0x137c1928321192a 0x108c20585c1188a) (w 0x30b448988f505da 0x25fa190c4cd0cbe 0xc8e4058b7f13b6 0x242c0e186350581)) (q (w 0x123c6d04325860a 0xbb45538d4f0f46 0x68c48988f5041e 0x12844b4420f899a) (w 0x133432f8ba50847 0x10ec6548ad4891f 0xc34061846d0c5a 0x1f160818d0f107a))))) (q (q (w 0x299c2698d651119 0x345c21d89d908f6 0x11c441a8883030e 0x40c61685ab099a) (w 0x359a3e4c2410006 0x10ec23d8a6909a6 0x133440883f108da 0x1e2223dcc2d0cbe)) (q (w 0x11ec06181290306 0x1f244c1447b899a 0x287c1868dcc8f93 0x22ae081848110a3) (w 0x34045df85f30d25 0x23f605b80f28be7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,1744450652739608897723787269685252),(5,127005673848919),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,815244448266641493),(22,1044961019779424392),(23,1044931881915957381),(25,9445795936212126179524),(26,2150098844208105591415719610859524),(28,8117540287062857785477),(31,846776247426293908),(37,66527433515093),(39,1153040266158547149),(40,999917878961578119),(41,1040433780048076967),(45,74357498236005667501695111),(48,125351507066965),(50,279808000370424893023302664236),(53,554003234286264358),(66,4685981958661636603942),(67,1324114369768120326),(69,88255274563518880117104644),(74,4990044759108960896439840886964374),(75,999912927468396679),(77,13221855373),(78,76774980796219570276008071),(80,33249297426088228964196377),(81,77380107919429474620809369),(90,38387158331941710465277956),(93,972894631594926228),(94,9372063009159928774743),(95,58829375463477),(96,32040223829836485148057604),(102,10268180534),(111,628947897750361596845895303334),(123,712789),(132,1324114371378864147),(133,84023517582450822507331602),(134,25994340335139282386731012),(142,8043735294171023548500),(152,2576145824943459070698611093725237),(155,9445818454208719208610),(156,8053776469),(158,119989097627488584571437060),(164,71335072983983906331328644),(165,7674633757517434462344),(171,508942496181903392),(173,314470925896418343591139008565),(175,7305671852795540676743),(180,391843405828792327),(185,5192893614550394145182948258725975),(186,132505446645913),(187,468430991934283783),(189,106114214805657),(192,7342691439533838475398),(207,1153038615212925076),(208,1153042465383112864),(209,9445723874769193410713),(210,1085489570752618656),(211,136905372655785),(217,16174981273),(220,19949194683203772953444356),(221,1315106069726666756),(227,1044961022799421613),(229,39216871107069651019518920144064970920),(230,1035953269896061033),(231,574473093641755076055350427813),(235,1324087980348203014),(236,1324114368627269638),(240,9076838540037728886919),(241,95668787273862),(242,38387564205356126589870105),(243,468430992672546863),(244,126455716831366),(245,14430150852),(246,454910297111961625),(247,55531176370196),(248,14228455511),(249,14430150789),(251,135802303979684),(259,247607957531442167461877792774),(260,1580821747216007212),(263,1153061706635272385),(264,391843407708028953),(267,70126220505415531538866201),(269,62126769553425),(270,102266259734690),(271,454899300049502253),(279,140749636509869),(282,9445800424966601416864),(283,633896635297792662645138423976),(291,468430989786751023),(293,30239925592079),(295,8486529178192438960152),(302,118758598451335),(305,571992890495377430),(307,140204243296463),(310,136354408792184),(322,8892267488468502978696),(325,869296994543485073),(326,1085473625552068770),(333,314470925896418341391444418580),(334,2292174759029812583535615030771716),(337,631419546256495266526410383522),(340,116561924366501),(341,12081062043),(343,1040430480170344473),(344,9445723863772801810592),(350,136904768675993),(357,35738289143833),(367,42540184490396828800445230037794275352),(369,8191336241416805433486),(370,140203907670206),(371,70126147164364328347664516),(372,761192459732680849),(373,9224227824150620029075),(385,9408708777335999340706),(389,132505445777432),(398,140203236434082),(399,106115691282594),(400,633902377990511668722104475735),(401,5192925798572825884904811328118806),(402,9445764411013190820009),(406,125355600846953),(413,4686026999605779816518),(416,572008833883758630),(417,4685981958661636546622),(418,132506722082992),(424,80273342496835),(425,1824030971037630470),(426,4685981960860726591535),(428,216060880781411),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(435,1026939476592181452),(440,9445818459158333653161),(442,11953940565911115702276),(447,116561924366468),(448,125358017388676),(449,125358554259588),(454,544757998046166467972767481863),(458,12027736550504854511622),(463,16712122521),(464,1148550410896056482),(465,126457663250566),(466,633901169101657607532310765730),(472,2150185501824687082370019671310342),(477,1153061706836607121),(479,77380144817410225342914722),(480,8191327264457945718919),(481,15053020595190753755202),(483,923326993851793540),(485,140203236507855),(486,932334193106534532),(488,108311090102342),(489,986377388634980484),(490,6936790980428728860757),(491,119860593524899),(494,136904701386921),(497,8194355953691415560143200380420102),(499,508962289404715020),(503,9445723857174792601762),(506,508942495712141344),(507,66800826099900788803485832),(512,468430992672694351),(514,15089819494548301324294),(515,69826572378191),(517,5192928280498825024018890624016471),(518,136905372770516),(522,508967238012108817),(527,756683909819277361),(528,131957436235919),(529,1153061706635280537),(534,1044961022799356073),(542,1080990369707925609),(548,14647120165776485146642),(555,140752723869884),(559,9445732883617715323025),(567,77380661375803128242675865),(569,252566064438438182673906286596),(573,42540468473846374596708673058460868630),(574,314467599985233738668343181318),(576,391851654649405465),(580,999917878962077846),(581,69823657410009289765077124),(583,9445881515600967803033),(593,977398225181523992),(600,572007736318550042),(602,508967238012248081),(603,136905708413097),(604,761196308224704647),(605,16845594770),(635,140751247286460),(636,136904701575337),(642,292763115857379348),(653,1121518367436087446),(657,3726688205987186515988),(658,633891798155492505099483496608),(661,633898146676441610717317570592),(662,1819512527936528430),(665,9445782430361314623653),(666,128106796458149),(676,1116971880478351369),(682,131407277514886),(683,35737819324441),(686,1071984270166769830),(688,1031423831812808851),(716,468429892288667684),(721,31435797966661147397955637),(722,119989023840511190087385094),(723,126457663250599),(724,1085493416425758873),(729,110016382124033657992216644),(730,1639370194458083372),(735,2854842513474000280329566383196065650500247714),(739,1080994217999302828),(748,13503521126143398363182),(749,9408870919018353533096),(750,7969754636150751002769),(755,83568588406805),(758,621516025942113148433950122048),(760,9445881500756151378088),(761,42540468473846979391772521423254749356),(762,1144046262788145326),(768,1085469776657326242),(772,3763527634444456501268),(775,77380144848956864553672879),(776,9371972879436846129237),(789,9445881518899569533090),(814,8560320698774942154901),(832,4685981958661636636759),(839,1153061708849864894),(841,1153061708313116862),(842,1153058409375523029),(844,70126220505419380433600567),(848,140204444623017),(851,9113736533434378395812),(863,1751936540138848260),(864,468429893160902701),(865,1769950938648330244),(866,1787965337157812228),(867,414377898519330836),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,486445941139333188),(872,119860593524904),(874,6678482547141717557264),(875,3186967),(877,508963938873499696),(878,74357830281905344559308966),(879,1117024664285020265),(881,3219749),(882,116562259910788),(884,3350821),(885,3186983),(887,21103644621069591108545038355314098220),(888,3285287),(890,3350823),(891,1769972931565568044),(892,35738289045525),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(900,1117012568382251128),(901,17248354368),(902,92369177976853),(903,1026867449788022804),(908,14942340130748496445506),(909,9445732885816738578577),(910,14610298737421724516418),(911,959370086871089305),(912,633898146602546547481936109730),(913,972895730904801415),(914,132505916792992),(915,3318111),(916,1153040265621504160),(920,80273342496875),(921,92368775725188),(923,1026900988382969956),(924,954843394345042004),(927,18777576775420702713789970804409499692),(929,77380661375803128242774184),(930,65289853454959972908580996),(931,864771401797632064),(932,136904701550761),(934,1143994578694602878),(935,1080944183911415920),(936,963850593599782998),(937,80273342496822),(938,1035908187637710950),(939,684627416702812184),(941,1153054010456604885),(946,9408825883021140131993),(947,810728206269186100),(953,140204243140798),(957,549710667369743580851375718438),(963,1040457421158785193),(964,1148549861677432992),(970,57180980633668),(974,14430150804),(976,633883637795394477288975671321),(978,1148543812014432418),(980,815235655193903188),(982,1328598175166021636),(983,1117012568181407864),(985,2150185508171584551354068375961625),(986,544992186538844167),(988,16712122600),(990,17114800343),(992,17114800360),(994,42540468424324238925857255487982444569),(996,23295358744758002155622503317163366513874590687257),(997,127008022741145),(999,7121289985950399873177),(1001,8523427192483500859554),(1007,5192928274453642496601388427346073),(1013,139648782286864),(1020,140754602918061),(1026,35735805788177),(1031,1148550410560512162),(1032,9445858997602831007948),(1038,1026941674273022120),(1043,9445813955008682172564),(1049,572024230267854903),(1054,32989040254996),(1056,139653480349783),(1058,633897237842002364170351968308),(1060,959359089875525766),(1061,1130525566757953671),(1062,319793508372365332),(1063,1035926876180766772),(1064,5192928275054083547768540738609174),(1066,8855473082259450224692),(1067,136354274590840),(1068,1116972980930379896),(1070,1116976278525190177),(1075,72845935025011026260467874),(1082,126459139006569),(1088,4169450606598088564753),(1093,144297005587169337887797071298041693143044),(1098,9445759892569351061657),(1100,14905446628856175190060),(1102,140752186966176),(1106,56631157776466),(1107,4169459613796068098093),(1108,69825297276990),(1109,5192928275054083547768540738543641),(1110,382838957635182617),(1111,382838957366747161),(1112,9408812373322977894598),(1113,30225580658762184805892100),(1114,1071984270166614182),(1115,391843406298685460),(1116,572024230469492798),(1117,594282855571058041966338416809),(1118,1153061708313116883),(1119,140203236491426),(1120,35735805804561),(1121,67624126308374),(1122,122609238179892),(1123,122106193763037305243140128),(1124,9445795936212126179476),(1125,34088551882774),(1126,132505446916249),(1127,136905372786904),(1128,1148536666665402518),(1129,140202162692249),(1130,954847243776589908),(1131,1153027618821652633),(1132,138002535383208),(1133,1067469667436363860),(1134,140754066178268),(1135,118757524684936),(1136,65288635776189726359814196),(1137,495453140528439366),(1138,77380144830941916288123055),(1139,9445881504605046235344),(1140,136350247354432),(1141,9445881509553116151862),(1142,9445818459157863661694),(1143,12950091770787864870978),(1144,119308287156308),(1145,140754603008175),(1146,140202498072757),(1147,15089945617330784911409),(1148,972861642219094152),(1149,140202497974445),(1150,810731505945059460),(1151,4464621033075656753200),(1152,106115690905654),(1153,8855464095956420059333),(1154,1085497268072390820),(1155,1108004270019067927),(1156,41709396718053826694076733714745778238),(1157,1153058958325850293),(1158,92367500091455),(1159,140754603049148),(1160,572024229194113079),(1161,17114562748),(1162,837766848812695697),(1163,135802303979668),(1164,869296994543542434),(1165,30240126828564),(1166,136905774579798),(1167,1148536666665304214),(1168,9150274193224595308596),(1169,1153054011127726268),(1170,9371635122109512581172),(1171,70126220802707540153802888),(1172,8855126288044705611828),(1173,262470492037476332793191841836),(1174,17181909207),(1175,810731501515096085),(1176,140754267373629),(1177,16711999641),(1178,990910129817165977),(1179,140200685781134),(1180,869294245227544736),(1181,468429890140667909),(1182,9445723861023284641954),(1183,572019281996005438),(1184,1040457421158686884),(1185,1153054010523623612),(1186,13745237663752),(1187,1144041313240776791),(1188,963858841211682880),(1189,1031427680908943508),(1190,127554691555464),(1191,140752253845613),(1192,571992890495336480),(1193,1148522369322762382),(1194,118757524684948),(1195,118761685827734),(1196,9408924951217087725728),(1197,9445818464106941554896),(1198,14698602650),(1199,1035911484024725525),(1200,1153043564894748877),(1201,46733808001044),(1202,17114800344),(1203,17114505404),(1204,1153061706836607129),(1205,815247201408401556),(1206,84122774044758),(1207,8892371100948692893864),(1208,571992890495352870),(1209,9076816018191838306482),(1210,45633759518740),(1211,572008834085085206),(1212,572008834085085222),(1213,136904768807128),(1214,1153061708850118878),(1216,144296838723723621971026709771024144056324),(1217,103915996954786),(1218,91812912316438),(1219,32989040255012),(1220,1062977070777794597),(1221,137455128584412),(1222,7674638247921714266145),(1223,1044961022799618212),(1224,495453140528414807),(1225,34088551882790),(1226,508962288934977606),(1227,76774980764684476340158606),(1228,3984965149814021595204),(1229,9224371956933029675195),(1230,1085495069048594558),(1231,382843355748802585),(1233,571992890495377446),(1234,1108009767845642418),(1235,50583239802933),(1236,1035926878462746676),(1237,8560104494653659881605),(1238,1026926273861558336),(1239,5091456808033839826315145712574612),(1240,136904768676053),(1241,106115691421858),(1242,8080484637438855118900),(1244,1026871298280046612),(1245,1026919676791791668),(1246,125350030385206),(1247,797206957395468320),(1248,9445881518899703824559),(1249,382836208453320729),(1250,1026904286045216792),(1251,549493036716564530),(1252,55531511914521),(1253,508942496181780497),(1254,382835108740366361),(1255,77380513806354687546695842),(1256,92368640614409),(1257,122105677222655503794348064),(1258,69825297104947),(1259,17593863929861),(1260,391858252256043033),(1261,88520685461526),(1262,77380661402831324217589934),(1263,30240126844950),(1264,941309503638003780),(1265,8560320698775009263749),(1266,47833453846550),(1267,238708374114467845),(1268,544997684701659216),(1269,508942496047505425),(1270,9445818439364506919072),(1271,1121531562716471449),(1272,77380144817425069285744660),(1273,5387052824445386661908),(1274,125355265302633),(1275,3209981184398831304711),(1276,7969961801733610045576),(1277,999887088206897294),(1278,6494042131851214160008),(1279,8560158547195238596744),(1280,1108007568553975958),(1281,71637304411861567680061588),(1282,4169432591651031146543),(1283,648580473110839345),(1284,42540184500305789797524451874370298018),(1285,810736453880807440),(1286,67625669918740),(1287,12953493667),(1288,136905708339353),(1289,77681601437013986205564936),(1290,8117540288163107889312),(1291,391848905400328212),(1292,5192893615457346723779105988591778),(1293,348489191345330821533247324473461411135575),(1294,88515048620092),(1295,4058752127208035762198),(1296,77378373754332164943773841),(1297,8855473082259047522356),(1298,131949516365878),(1299,9445854487955084116149),(1300,77380661164111952100982929),(1301,508963937195335697),(1302,1080962874736451636),(1303,572024230469492830),(1304,140754200477909),(1305,1315079681447600149),(1306,16711868609),(1307,9076770979996205965510),(1308,140754603131070),(1309,8412580035474758303764),(1310,495453140528439334),(1311,56631627538470),(1312,9445813955008950657228),(1313,7969808689242353901701),(1314,121510330745000),(1315,1076417492458979366),(1316,140754603155646),(1317,9445818439364976591008),(1318,1153040266292756640),(1319,9445818452011172618400),(1320,972865490711134341),(1321,136904701681880),(1322,8523206493555462152217),(1323,1153027620096721041),(1324,32039855016569794759639046),(1325,9445579741980743319620),(1326,572019281996062790),(1327,56631157776406),(1328,572013783833829438),(1329,1153058959735431356),(1330,999917878962077849),(1332,56630687973398),(1333,9076843046387410083975),(1334,633896635297792659343919120552),(1336,124807187701924),(1337,108308875313160),(1338,508963937061117969),(1339,124806717800596),(1340,8781690634858913120422),(1342,130303671771268),(1343,132506051117201),(1344,8781690636508180562086),(1345,633891797970984509971146514500),(1346,495453140528324646),(1347,1031423832416747653),(1348,9445818464106941374640),(1349,17114710206),(1350,35737819324436),(1351,4686017992406793510960),(1352,262470492295757778017409187846),(1353,16712007896),(1354,8449563661043385049253),(1355,1153042463503786149),(1356,1144039658134380649),(1357,1153027619291496610),(1358,56630687997974),(1359,1080947483116970008),(1360,118761551708308),(1361,9408970012502665863330),(1362,1153042465382727775),(1363,106115557081250),(1364,9076870068535266418886),(1365,9076838540037124833391),(1366,7969952822021810364549),(1367,9113664467040757555333),(1368,1130533264211607716),(1369,9445795941160196800676),(1370,125352446599222),(1371,1026937271394050132),(1372,121510263636052),(1373,9445818455310043119823),(1374,9408920466861263069394),(1375,1026919679208005684),(1376,990909030103941189),(1377,131400163344446),(1378,9261305965378909757502),(1379,42540184490396828800445223987728539712),(1380,6493974569610130817105),(1381,103366241173637),(1382,32039670540121858879045636),(1383,56826191711672146827321412),(1384,9445845486803948634293),(1385,1031444175731146949),(1387,9445759907413227905192),(1388,14647012062339038109700),(1389,67793203930858071529951519323565178946),(1390,129757137567923),(1391,47832917008403),(1392,34088551653395),(1393,137453719003317),(1394,77380661375804228358561998),(1395,1153061707239317694),(1396,1080994217999442092),(1397,45633893752854),(1398,1031448573777649828),(1399,17114521793),(1400,62129185644621),(1401,68916889267328125742186644),(1402,103907406004249),(1403,8117540287063797440645),(1404,1823994134646661126),(1405,572019282063188035),(1406,1026939476591943827),(1407,981897982156210240),(1408,69822679752751),(1409,2854823455500950090000362118980084027442012247),(1410,1067410293070004260),(1411,121501739794452),(1412,860289795288826018),(1413,12953395362),(1414,4685981960860727042128),(1415,9445602263833278414911),(1416,69827176046639),(1418,508942496182009901),(1419,9445723875868772147353),(1420,609136020754362200886062203014),(1421,109408386940936),(1422,1148553161084879070),(1423,131404324577447),(1424,30239858483222),(1425,468430992672219143),(1426,136905372467264),(1427,468430992672809039),(1428,486445941273698372),(1429,58035007166108946034851892),(1430,33853944758301934177763372),(1431,9445723861023552995476),(1432,9445723863772332064916),(1433,8523702366),(1434,69825297129531),(1436,486445941139210291),(1437,3837377684776262672452),(1438,77379702055031054783651988),(1439,103908211408928),(1440,140754267373677),(1441,108312969494662),(1442,1026940575633997924),(1443,972895727079120967),(1444,972895730300346391),(1445,114905944981512),(1446,58830852235332),(1447,69826370846779),(1448,140204511772865),(1449,846776247694762153),(1450,136905372278937),(1451,981902380337037398),(1452,50583642480708),(1453,468429891281420293),(1454,454892702778163205),(1455,9445854487954815623337),(1457,83016819294246),(1458,114912320618564),(1459,140204243271902),(1460,1026940575633998021),(1461,68916815471344631917691028),(1462,1819512527668027438),(1463,77380144817411868233998356),(1464,12617949347),(1465,609129975534914265385565995140),(1466,74357498236005667501834374),(1467,633902378359595187678180262094),(1468,572024230469156911),(1469,1144046262788145329),(1470,9445881514501053579426),(1471,106115020169376),(1472,1144046262788169902),(1473,47830903496711),(1474,9076870068535266394247),(1475,572019281996062807),(1476,130307430326404),(1477,9076798003793396162710),(1478,468430991464718404),(1479,4705937501956938335718928961183764),(1480,463906499438460975),(1481,463901001544548359),(1482,144296838723706290810476723457673614475268),(1483,1148554259388268664),(1484,88255422209552704338296836),(1485,131407076188294),(1486,140754200223897),(1487,88859811269309688327757847),(1488,62871669684270893737582734),(1489,12953255960),(1490,9445858997602831007953),(1491,6494042136800291659911),(1492,137455128641756),(1493,118761551593620),(1494,1153058959735431388),(1495,8412674676494519574681),(1496,468429892288561160),(1497,135254360342681),(1498,1067410293070250052),(1499,1080989266169765993),(1501,7969808679346279424133),(1502,136905708208321),(1503,864796144500637868),(1504,118757524643975),(1505,62129319985231),(1506,10201071640),(1507,14942245543610643791878),(1508,126455112474729),(1509,972865490711117959),(1510,972895727750684820),(1511,8523427179288220205191),(1512,131952670613609),(1513,140754200436967),(1514,74357498236005668105797767),(1515,74357719601440902302277839),(1516,9076770979996407218326),(1517,959366237707739270),(1518,572019281391935567),(1519,10810269458237556883522),(1520,468430991934488584),(1521,468429893161099300),(1522,810727101253754889),(1523,140753327792316),(1524,55531042127892),(1525,508966138433806372),(1526,52232909922324),(1527,56630687506451),(1528,7674566190327542120583),(1529,621520257551542803340295741602),(1530,999920078052524177),(1531,121509860769844),(1532,132506520879292),(1533,9445858986595969286169),(1534,9224480049372071608498),(1535,9445881521099398504670),(1536,990910679573217413),(1537,16711876823),(1538,2040023),(1539,29139205824534),(1541,140203907653852),(1542,32040297616812779986280454),(1543,125905424113776),(1544,140754603065534),(1545,132507057561732),(1546,990898033511383200),(1547,140204444664024),(1548,279807395833728110513388732462),(1549,125358352932996),(1550,1153058409979617496),(1551,463918596079673369),(1552,9445881516150320775343),(1553,9445881505701805949078),(1554,118761551708356),(1555,5704802357),(1556,17114693852),(1557,8560329707623531487365),(1558,17114693845),(1559,990909030104211609),(1560,9224480039474923405475),(1561,959366238378950809),(1562,121510263562405),(1563,633900261706276086064218374296),(1564,544996034964373574),(1565,69826370822199),(1567,35737685082132),(1568,46733606690866),(1569,46733606707253),(1570,586852797741992482085220548760),(1571,609131789255712075314554159166),(1572,1153061707104903330),(1573,8523368657784919343254),(1574,9445602263833613975712),(1575,4169459613797343174701),(1576,981901280825409620),(1577,60480052568151),(1578,72541784865505680842326128),(1579,1153058959735234653),(1580,35738289086496),(1581,1153054011127783612),(1582,9408911461862038323398),(1583,571992890830938160),(1584,4685981960860726730799),(1585,17593863929873),(1586,46731391868945),(1587,391843405828882440),(1588,35738289045521),(1589,571992890830938144),(1590,2576128490155799620174094440783916),(1591,756683904383131668),(1592,9076798002144061571207),(1593,130307430326407),(1594,12953395254),(1595,13745371906055),(1596,1121518367436087431),(1598,981897982155882520),(1599,9076838537839242788999),(1600,1121528813937426647),(1601,136905372795095),(1602,136905708339415),(1603,71636529450430094686429326),(1604,1085495068914892964),(1605,2040021),(1606,140204511772862),(1607,1153042465383120991),(1608,1153042465382195281),(1609,17114489022),(1610,131956831363177),(1611,423386197889835033),(1612,9445858986605231325346),(1613,77380144817425070427848873),(1614,941349636483678312),(1615,1153054010523426989),(1616,17114800281),(1617,1121531562515169449),(1618,54432000286740),(1619,35735805804564),(1621,8892123361184792559752),(1622,118211795656857),(1623,116010624778388),(1624,1324087980348203017),(1625,38085074455495893286748226),(1626,1130524467246309572),(1627,47832447107091),(1628,633898146344346176945206624309),(1629,7969961813278951940243),(1630,131956697145449),(1631,9445818454210262966432),(1632,14905541226988472623148),(1633,382843355815747604),(1634,1148536116573946006),(1635,508963937866604583),(1636,463918594536169497),(1637,77380144848950267416543392),(1638,999917878961823879),(1639,127008090284179),(1640,1085493418573234302),(1641,69826371084375),(1642,572017629976780822),(1643,382851053470777349),(1644,2576128491667288936085707345477676),(1645,106115020226713),(1646,119860794368133),(1647,9445818450360428568744),(1648,30830043577577798159613956),(1649,262463237744553761983627837444),(1650,17282053276049279438216880597648973828),(1651,6494015113553259995281),(1652,633891798893375774997047214181),(1653,32038674285319895036256262),(1654,1085484620332728446),(1655,887255859863134233),(1656,8486186881529672294424),(1658,549710667369995814319500083332),(1659,247607957346947703477347958790),(1660,4686022496006420889679),(1661,633883637795466576114565398553),(1662,127555161366691),(1663,77378373691230085932556313),(1664,105565801316527),(1665,1153058409174204585),(1666,74357498236005668642668679),(1667,1067475171974684832),(1668,77380144812917622039814297),(1669,8117526774614708363397),(1671,391847256133115929),(1672,126457663250575),(1674,38387564232378275183771710),(1675,2453371927309410832253092607622676473876578329),(1676,999917329072046230),(1677,117661570228361),(1678,508967238012370989),(1679,2150098843603716468584700197396484),(1680,572019281391763503),(1681,17614360195764928077432756408097587204),(1683,135802303979653),(1684,972865490711109768),(1685,382835107062530056),(1689,88859885128367218314625047),(1690,9445723876418527961233),(1691,1677901841),(1692,71335183677961894102401192),(1693,103907406004244),(1694,247715573369307155),(1695,454910295635566617),(1696,990910129817387168),(1697,212945636025596127444004290564),(1699,1639370194458222636),(1700,69826370871355),(1704,140753327849533),(1705,680113367083835445),(1706,1643850149081956356),(1707,571992890830938137),(1708,17248010304),(1710,391858252256043027),(1711,141299324682292),(1712,17247895606),(1713,468412848717209605),(1714,140203236507823),(1716,1085497268072390852),(1718,9371612591462830997528),(1719,51131653275669),(1720,270245116042616837),(1721,981897982156111924),(1723,2150170653798250262905154383044652),(1728,1035947774888738918),(1729,508963937665466436),(1733,1130509621221728418),(1735,1153061708514443439),(1738,1143997876692230165),(1739,98966247743509),(1740,1148524019194282144),(1742,12148039828),(1746,2028404388097684947838993942331398),(1750,1148524019194282137),(1751,14905446628856040955950),(1754,47834259185671),(1755,468430992873914404),(1768,633902377990552182424973082774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e26681a30145 0xc145a985c717cd 0x25fe26688110c6a 0x30924d0c63306cd) (w 0x2a43ae49b78c66 0x19dc29889b694cf 0xca4dbc4cd17ce 0xce2668ad3188a)) (q (w 0x29be3f6856f0fcd 0x1fe45df8d0113b9 0x144a4eec4cd1226 0xf2a53dc42f09d6) (w 0x16f430a43cb89d2 0x2ae4300821d085e 0x363c3498c490652 0x24ea194c7b709da))) (q (q (w 0x327c1f7493b81ae 0x17842f18ab915ab 0x134c23f45e38f6e 0x19cc2e08c509627) (w 0x40c58988aa966f 0x2c4e2dd8c509157 0xa045534b538cf6 0x2ee62e48c5296c3)) (q (w 0x2e825dfc0d10251 0x1c82141c20b0506 0xd8c569856513c2 0x25bc0e58a6d0fce) (w 0x18cc3308307060a 0x16dc5d689230c62 0x8ec5d041cb8f3e 0xc1469c47218156)))) (q (q (q (w 0x2eb44918631060e 0xafc23649e18b6e 0x8d42e34a6d9566 0x2ace32b8b40846b) (w 0x2d06517861d1149 0x2c3a604ccb50ced 0x2dc43d14b0f84d6 0x2f6c0f086d0987b)) (q (w 0x2cf41f786290cc2 0x311628e879f0cee 0x2ace5178ab3151d 0xcfc19c82711131) (w 0x17341c888e298f7 0xa0e04882828723 0x1bba471cc9d17e1 0xc5417a868b049a))) (q (q (w 0x2ccc59a847d1346 0x31ec1fa852c88fb 0x15fc0164b338e32 0x9c43804b3580fe) (w 0x6ac673801a993b 0x5c00680130352 0x4f6082813c9953 0x32d62ce8c531111)) (q (w 0xb54189830f1819 0x14b463d4ce79196 0x1b0c2228d5c99e7 0xed401180710da6) (w 0xc1c58177075e 0x1b4e1c588aa80e3 0x340606b80c70d99 0x20b2686c00b0f21))))) (q (q (q (q (w 0x34c3044d138aee 0x34b640c88011a4b 0x34be1f683e90a71 0x2ffc18684d3192d) (w 0xb9632f869b05ca 0x15e441a87cd0fa5 0x315401647d3992a 0x15e4016c7970ac2)) (q (w 0x22ec31e4c558aca 0x19141518301054a 0x15a441642a38cbe 0x9f447248bb905e) (w 0x35c409748e595aa 0xa041058a9a992f 0x1f6c35884cd026e 0x22ac13187f09a63))) (q (q (w 0x1f9c3ec838b0206 0x6cc3bf81cd839a 0x14aa6a2c6b10fae 0x10bc2f4819f0306) (w 0x1ac468480ef02ea 0xe2c18a8480833f 0x34263f387d90a57 0x35140cf877f19da)) (q (w 0x351426686b115aa 0x192c2c9879f1a62 0x13340e587da833f 0x35ca0e5c6b1033e) (w 0x144456984331972 0x244413584d31996 0xc5419c818318be 0x195c3588be705da)))) (q (q (q (w 0x16dc5d486330cc2 0x67c66887d9099a 0x60c66545938396 0xc5462f833904d6) (w 0x29b456987d90d62 0x19840e5859311da 0x2f9c5d482ed0c66 0x67c2db84cd0d62)) (q (w 0x72e0cb87da833f 0x1f943a18b870fe1 0x2d022c9c7ed0d6a 0x176c28787f109a6) (w 0x13340cd81a30942 0x1d0e2c986b50fda 0x1ad4476c8ab0fb1 0x8dc2d589e894db))) (q (q (w 0x72c2888517084a 0x2d042e584d31322 0x1d0c3bf8a6d0fe2 0x1fb41c586b50b26) (w 0x16545e887e70fb6 0x8de266864b033e 0x22941b1843b1849 0x143c21284d3075e)) (q (w 0x13340cd84a10a2a 0x17c42ed45958716 0x1f7c3b28afe8bb7 0x30b448987f90b82) (w 0x22746c045f1899a 0x68c2508515009e 0x164a3a1c4cd0336 0xc340be4593833e)))))) (q (q (q (q (q (w 0x26434384d30396 0x2f6c1f785cb1682 0x13343cf87f10da2 0x170c3f680e902a2) (w 0x23d42c98b3d0b82 0x2f9c33086630cae 0x8dc2668ae3060a 0x144204cc7e7033e)) (q (w 0x2643ed4151832a 0x108c3bf40998e16 0x1fc432f8ba5039a 0x1f5c3f687e5170e) (w 0x5f60cf8099099a 0x1fc423788ed0efd 0x1fb43f2838b170e 0x128441341cd97a2))) (q (q (w 0x7340be423781de 0x1d94368417d833e 0x244c3fc85c10fbe 0x2a920e6c4cd185a) (w 0x7343f88b410322 0x13343f6877f0942 0x34243f841cd865e 0x5f40e6838b11da)) (q (w 0x5f60cf8bd10132 0x2a3c30183df0df9 0x33ac0eb82710dda 0x22e41888317062a) (w 0x154c669861b0092 0x101c2e58991143e 0x1f743f487ed0fe2 0x66428641cd8716)))) (q (q (q (w 0x1a745e881cc87bf 0x26604c819f02fa 0x1f9a0becaf90a59 0x18b44ee40998132) (w 0x67e34e8abd08de 0x73634e8c491925 0x172c5598c910c05 0x11be2f887848847)) (q (w 0x24943cd45938bb6 0x1e143be8b0a8bb7 0x1c2e04c81b30be3 0x20e2051c6b50145) (w 0x20b40cf889d970e 0x128438580a3106a 0x1e6c2e58cf08147 0x1e5c3c286b50816))) (q (q (w 0x28e38580a30f1e 0x1c2e63a829119fd 0x1e8a427c84f1155 0x1c2c58588ed941e) (w 0x1c2e35880a30132 0x22ac52f86831071 0x20341c581030902 0x28c45d86b118a6)) (q (w 0x2fea385c70b105a 0x1ad42668cff1b16 0x1a0c52f48bb8532 0x1f5445d492598a6) (w 0x22ee0818d0f124a 0x208c4eecb87103d 0x1f345c387d494db 0x22ee45d8a6c954b))))) (q (q (q (q (w 0x33a2559cb87100d 0xc8c559893913b6 0x102c55284cd0206 0x22ec536811f0d6a) (w 0xc8e08f86b50816 0x172c1c580a1102d 0x102c1918883110e 0x28c04c811f0d6a)) (q (w 0x2032191c70b087a 0x133448982ed0f8a 0x2034081847a8817 0x20441f8840b0fea) (w 0x102e266865f185a 0x11ee4168835113a 0x20b423d8b871ab1 0x28c3858323106a))) (q (q (w 0x19fc23a86268147 0xc8e28c8c5314c2 0xc8a23dcaeb14d1 0xb3651f847b059a) (w 0x17ec038467f862a 0x3352385c2730bf7 0x2bc4659489d88ee 0xb3c52f8a690886)) (q (w 0x1b2c09e8b929177 0x276e18788990df6 0x226c1c888bb147d 0xcda1c8c3151142) (w 0x228462982f70e16 0x297423b893e8e17 0xb4c191870a9177 0x6cc14c80030722)))) (q (q (q (w 0x3e41e881408e17 0x176c1c5847b1756 0x24fa1e8c4a101ee 0x22762e58a5d113a) (w 0xc1c882cd07a1 0xcbc0d9819f0e16 0x1532166c4a10146 0x1a2c1c8c61b08ee)) (q (w 0x172c18a8cd50d0e 0x67c441888707a3 0xcbc25082cd0366 0x5cc16f42cd8146) (w 0xc8c13142df8d62 0xab414c82df062a 0xc8e3c7877d065e 0x1c2e35881731605))) (q (q (w 0xcbc19187810cfe 0x17ca191c78f0efa 0x1fe42768811078a 0x133432f869d1226) (w 0xc5445d82628be7 0xcbc15685f30f36 0x33c233fc7970f1e 0x1a742768b7d0b92)) (q (w 0x1e3c26683150f36 0xa40dc47f98efa 0x2fac59483370442 0x30b448985ab05da) (w 0x22743cd41b9899a 0x19fc3fc8adf0372 0xb343c783230f2e 0x28c001809902ee))))))) (q (q (q (q (q (q (w 0xb3638582de8373 0x249216fc0f10ead 0xc8e28c838b1a66 0x208a185c1b90615) (w 0x28c19784a1033e 0x6e43c1830b0372 0x67c4ee8816833f 0x93a0cfc1b90616)) (q (w 0x67e0cf843d0366 0x2e520dcc18718b1 0x87c65a8bef1276 0x67c05180030532) (w 0xc2e427880a849f 0xc2c38586d30fa9 0x1ac4197830f049e 0x67c28c81e70132))) (q (q (w 0xab450d424f8146 0x286a33fc6b102e6 0x5cc12787a70e16 0x26405186b1065e) (w 0x5cc664819e82e7 0x1c2c33f87f282e7 0x28c19781730f4e 0x19fc3ff41738132)) (q (w 0xcbc0b987bf0e16 0x4b20b9c0990146 0x62c037880519ca 0xc8c3da87ac849f) (w 0x2d6a191cbef124a 0xc1c5832300da 0x93c01383b28647 0x29fc3b0806f100a)))) (q (q (q (w 0x298451f85d709a6 0x1334001838b18a6 0x5cc29583230a32 0x14ac40b819f0146) (w 0x21d4051819f02e6 0x31c06b86ca82e7 0xcc410f82b71132 0x93e0bb87b30532)) (q (w 0x61c6538af919e5 0x19fe08181770647 0xab412785f31135 0x67c0b9843d065e) (w 0x244a127c0a30006 0x228440385f38f92 0x1b4a3d6c4cd0f9a 0x226c33f47b38d3a))) (q (q (w 0xc19787ad0f66 0x67c28c81e7049e 0x79e0b9843d0146 0x1e2419f8195140d) (w 0x244c40f82ed030e 0x5cc0f38823099a 0xb2a0f3c0a3033e 0x208c266891305da)) (q (w 0x28c0cf81e71992 0x1a743e2881683cf 0x1334443891305da 0x90433f8816849f) (w 0xfc412787ff07de 0x1a74489823d0b8e 0x220c44384cd185a 0x79c42187bf10fe))))) (q (q (q (q (w 0x28c0cf8173087a 0x93e57d885283cf 0x287a21ec52b13b9 0x205a1c9c1010726) (w 0x5cc0f3852b087a 0x262a051c0a3033e 0x17dc60784cd074a 0x83c19041738d62)) (q (w 0x5ea0f3c46f033f 0x79c41c879b0faa 0x2eaa107c1731ab2 0x12843ef876515a6) (w 0x170c26689130d3a 0x9c42ff4321985a 0x2df406585c919ee 0xc843be879709da))) (q (q (w 0x16ac176883d0186 0x147c616869d1226 0xa64266832f0006 0x134c04b43a582ee) (w 0xdf4452874d15a6 0x2eac21d844f089a 0xbdc41e80c31542 0x1d1221ec1910942)) (q (w 0x3b400a8ad307ae 0xc843ef876501ce 0x1334489869d0942 0xc8661685c30b82) (w 0xe9619783a50f06 0xe943cd843d1045 0x2640518173041e 0x28c04c8173192a)))) (q (q (q (w 0x287c1678552841f 0x20d221ec5cb074b 0xe2c21e87cd02f6 0x10f604c80a302e6) (w 0x1e5c2e5838b0749 0x28c0b9820f087a 0x1ad42ca446f8132 0x11bc2f8880d0b2b)) (q (w 0x165441a446f8132 0x28c0b985958686 0xd0c3cb45f18132 0x2640b9846f0be2) (w 0x1b2a237c20f0146 0x36bc66c83af06d2 0x11d428680bf084a 0x98c1c58a6109a6))) (q (q (w 0x2b7c0bb82991722 0x24fa05fc2f5062a 0x2fa1c8c8b90722 0x2b7c0c88da5040e) (w 0x2fe18a829902ee 0x33ac21282710c05 0x154c26980490a1a 0x206c2e58b41143e)) (q (w 0xe2c18b8311103e 0x3e40a142078942 0xd8c612843b14d2 0x10941da83af00c6) (w 0xe2c53084d30a1a 0x64410384a1099a 0x12842668003017e 0x5cc237820f0a3e)))))) (q (q (q (q (q (w 0x98a05fc0990146 0x81e2e583150722 0x9c437e85b1151d 0x1240eb8ceb0dda) (w 0xe2c2038a1f0aa6 0xc5c18885cb19a6 0x264430d88b90723 0x1e4c3cb85cb040e)) (q (w 0x2642378173017e 0x2fe10780030146 0x35640f385db1ad9 0x10f40f3c17301ee) (w 0x2640518571017e 0x2fc0f381730b2a 0x33404c80a30ae2 0x2a840e18cae819b))) (q (q (w 0x79e25085db1016 0x3e41a1892912a9 0xe42103c31508f6 0xd0c2e589910b3e) (w 0x79c103820f903e 0x1284066832f0642 0x15c405f800301ee 0x33604c80a302e6)) (q (w 0x2a7a0f3c6b50649 0x17242fe842502a2 0x1e5c19584ed0d26 0x1a7447d85ab07de) (w 0x1df4266879b185a 0x1e5c1e8878102a3 0x1e040f387850f06 0x2fc2668173019a)))) (q (q (q (w 0x2fe05180990ae2 0x2bd429281830421 0x22ac18688390faa 0x2032066c2991a1e) (w 0x208c6ac8173033e 0x3362668d59019a 0x81e52f8683143d 0xc961c581031a1e)) (q (w 0x1b0c214806d0769 0x9240eb86ed0dfa 0x154c30d859f0d0e 0x101c1c98cd31322) (w 0x93c192881f0b96 0x5cc1c58bef019a 0xc2c0f38838819b 0x202a185c38b1156))) (q (q (w 0x5cc266819f03ce 0xc94185880c864b 0x2fc06684cd1ab2 0x1202185c0990146) (w 0x1fca103c103040e 0xe2c103880d03ce 0x2fc18580cd099a 0x5cc64a80990146)) (q (w 0x23aa066c0990146 0x81e26688a10d3a 0x1cbc1da86f11961 0x154465984db0852) (w 0x297c53486210886 0x1b41d9430b8716 0x1cfc630432586d2 0x1b0a102c20504de))))) (q (q (q (q (w 0x136c659872b064a 0x11fc221859d0812 0x5dc4ec8003143e 0xc965f7838b0206) (w 0x16742e785cd0615 0xe2c5348a1f06ae 0x1b0c57c89d68617 0xcf2195c6ed0de6)) (q (w 0xcac0eb826f0492 0x291c5be41d7830e 0x208c0eb869d09da 0xc2c08080030f4e) (w 0xe2c5f78325040e 0x83a0ebc173099a 0x5cc0eb852b049e 0x2fc06680990146))) (q (q (w 0x2640518173192a 0x20bc35a87428147 0x123a05fc0a30f22 0x224416680cd8d3a) (w 0x28c3c887c30132 0x1e420ebc0bf065e 0x2062103c0a30366 0x75c05f884702b6)) (q (w 0x56e0518207111a 0x80440c826b18bd 0xb0c03b81db05da 0x25ac31d8379078e) (w 0x30bc5d78afd1756 0x163c0ad880101de 0x1f0c04c864b040e 0x2fc3c884a1099a)))) (q (q (q (w 0x8120adc1d70146 0x11f437784d50ba6 0x12408282ef05ea 0x20644d182630262) (w 0x147c4448847080e 0xc844488173111a 0x1e440ad80bf065e 0x30ca05fc0a30132)) (q (w 0x20040e18c2f0c76 0x2643c8815b017e 0x206205fc0a3099a 0x22dc40c41059a4a) (w 0x2dfc67481830186 0x26435a81051002 0x2fc051887d099a 0x20640518d24820b))) (q (q (w 0x345a098c0a3017e 0x61c40c8241039a 0x16ac09888011306 0x211c4488c2d1226) (w 0x21f405f84cd0f86 0x56e0518105105e 0x301c18b81010761 0x61c0dc80d305ee)) (q (w 0x20bc0ad88471112 0x28c05f887d020a 0x10dc0ca814a83af 0x34dc096876f00c6) (w 0x1f0c3588ad5030e 0x58c1f34205899a 0x1354463871d02ca 0x19c14e86cb0d8a)))))))) (q (q (q (q (q (q (q (w 0x329c096801f018a 0x22342038163830e 0x21f44448847040a 0x816081881882cb) (w 0x56c0eb880102ca 0x28c04c8105105e 0x79c6964105817e 0x28c08280bf099a)) (q (w 0x27dc191415b8132 0x2064120810302cb 0x4c44008983030e 0x222442388911226) (w 0x5cc44684cd0f86 0x56c4178099020a 0x2de2098c0bf0146 0x206418a83231186))) (q (q (w 0x211c0c3812d00ce 0x20bc09882051112 0x4140b9888d02b6 0x28e0518099017e) (w 0x5cc64a40bf90ea 0x26604c80a3017e 0x28e18882f10671 0x2fe4b88b9f05a5)) (q (w 0x2f2082c315042d 0x2c32581b3019a 0x2b8c3ed40bd8132 0x2f42668c2f0c66) (w 0x8dc34e87f0819b 0x1432098c0bd0366 0x240c20b82ed143a 0xf45ba8af3058e)))) (q (q (q (w 0x3bc250800906f2 0x113431b863b0c5a 0xc543258597185e 0x134c34c847882b7) (w 0xc5419c81830a1a 0xe0433c83e905da 0x264098815b1712 0x18cc25080ef1756)) (q (w 0x2f42668c2f0876 0x192c0d98597019a 0x61c3bf40cd8fb2 0xbb467683150672) (w 0x1ac406684cd15ae 0x3343bf4131817a 0x1f6c3588cde819b 0x4c63ec8131017a))) (q (q (w 0x18cc2e384f708d9 0x2cc4571867b0472 0x56e26686b5060a 0x1f6a0ebca9707dd) (w 0x81605e84cd103a 0x3674103c31d0fe1 0x2a0c3198ac0841f 0x260c0eb42178cee)) (q (w 0x2be44eb86ca83af 0x14b418b81568473 0x40407e8239118e 0x1fb4203818702c6) (w 0x81a14ec7e90fca 0x1f62103c0990f3e 0x30c0c382cd916e 0x33414e82068617))))) (q (q (q (q (w 0x3363ee82050262 0xde41e381911795 0x2ebc57e8bab1b3a 0x81625080ef0263) (w 0x2dfa103c0cd017a 0x81c3c2829d832e 0x2b52103c0cd017a 0x239210ac219042a)) (q (w 0x13343d58ac7085e 0x2640668583017a 0x346c4ff42198d62 0x23943858a19085e) (w 0x14c2c18471133a 0x327c04c80cd042a 0xc4635884cd017a 0x67401780550101))) (q (q (w 0x2dfc14889ff1432 0x854029821911da 0x2642c186b1193e 0x33405e82ad099a) (w 0x20e2017c207023e 0x356401782070816 0x20606680bd053a 0x2b6c34185d308e5)) (q (w 0x3140b480b50d9a 0x101c094812d003e 0x209404c85430206 0x56c41688351062) (w 0x2f41038081005e 0x1b341c68db4803f 0x31425883e70786 0x3440ae815902a6)))) (q (q (q (w 0x4243664127824e 0x2d43418adb0dea 0xa6c095816900da 0x49c05ac103080e) (w 0x20d4203880d003e 0x56c4128831105a 0x2f426680990a86 0x7e040802f040e)) (q (w 0x120440f8a2b0ec1 0xc341328563070a 0x14c48c83ef068e 0x2b440ce86630b8a) (w 0x2b8c4bf867b08ae 0x1ad4476830516fe 0x2f415684cd0132 0x2d44064109819a))) (q (q (w 0x2094418882d106a 0x20400f80c30212 0x2642a18207005e 0xbe50787aa803f) (w 0x16ec5d7877d1411 0x133464f85831752 0x1df41f740818d62 0x18c431986dd185e)) (q (w 0x14c2c180810c52 0x1ac42668c9f042a 0x327c2c18a088103 0x4143d380b58d62) (w 0x11c42c183110102 0x33405e84cd0132 0x8140a84109803e 0x49e08480cd017a)))))) (q (q (q (q (q (w 0x2e9433983f90155 0x26c05541519022 0x544319890908da 0x9cc0c187590122) (w 0x317c19c805304d6 0xbb418483011306 0x1e5c3be84cd042e 0x54618a82370f1e)) (q (w 0x9cc0fc80750eb1 0xbb415f8c5f04d6 0xf640c18b3282b3 0x134c26a8c7d02f2) (w 0x244402e80590736 0x195c3308ac50976 0x1d5c0ef81590cee 0xc540a880e901e2))) (q (q (w 0x7c06684cd0132 0x1e5c20387930006 0x49c08480bd046e 0x42405e82370f06) (w 0x1761768a1c80b3 0xde41ad82c31796 0x2bf45d58d9d0c76 0x13342508c2f175e)) (q (w 0x113c04d846c82a3 0x1ec50987570156 0x2eaa0adc07500c6 0x2b405285090136) (w 0x60c3ac809102b6 0x317c19c826b04e6 0x133417683091306 0x2fa0adc77d062a)))) (q (q (q (w 0x2d3c64e40bf862a 0x5766308adb0bfe 0xbc421484b11255 0x18140b0815505f2) (w 0x1bca0b4cc6118be 0x158c1ae810706a6 0x18e415382d3017e 0x2b7c2a1862f052e)) (q (w 0x5742e48c73062a 0x2b7418a85ab18c2 0x133404c863b08da 0x7c0938003017a) (w 0x1e3c3c9877d0586 0x4243cb815b080e 0x49c02c831502a2 0x56e05e80cd003e))) (q (q (w 0x1df40ad81dd12d5 0x33405e809902a2 0x54600f8127062a 0xdbc05f85f91671) (w 0x1c0436586ed15b6 0x28c111852d0dee 0x2b7c19c83f5067a 0x2de20adc407062a)) (q (w 0x12c433c8c190cae 0x5840aa82f10b56 0x55618a8c5f02d2 0x10c400a844d06cd) (w 0x9ac4c68509086a 0x1d6403a808f02aa 0x77c0ac815b0312 0x1e5c3ab84070082))))) (q (q (q (q (w 0x3a4078878f0f26 0x2642a1815101de 0x42406680bd099a 0x7c02c81270006) (w 0x1e0c250813080b3 0x33602c80cd017a 0x16406680ef0f05 0x17cc4504059817a)) (q (w 0xcbc05e84cd0f9a 0x33602c8109003e 0x40c44d818702c9 0x191464641278006) (w 0xc4c09381318cbe 0xbb41658151861a 0x329c13786f882ab 0x554489812702a2))) (q (q (w 0x7c2668099019a 0x1762066c0590206 0x317c37b874b04e2 0x76417686ed0dea) (w 0xa7c2ce824d0586 0x335426b804d052e 0x25dc24082d705a6 0x150c08180cd062a)) (q (w 0x16400f80bd0132 0x191434e89c0819b 0x5463d389831046 0x5440aac30d0595) (w 0x244c411415185da 0x3f411c415182a2 0x58c463810102b3 0x205c40f8407030e)))) (q (q (q (w 0x55a0adc0031036 0x3f411c852d1982 0xbe40c381630202 0x205c40f840702b6) (w 0x3340a880031036 0x42405e84cd0132 0x14b2066c059003e 0x61c0abcca702b2)) (q (w 0x206c3a9815b0082 0x1bfa0acc3170006 0x9bc001881b0472 0xcf408080fd05f2) (w 0x61c65380a30672 0x5440ac881f0147 0x30c07480f1142e 0x2640848059019a))) (q (q (w 0x7e00f80bd099a 0x26423880810179 0x16600f832d197a 0x47c15789f50169) (w 0x11c465e832d00b2 0x7e00f84cd0132 0x18d431d8a030cf1 0x20629b82c680b3)) (q (w 0x1a742c940b58cf2 0x2640058947023e 0x16416140bd803e 0x170c62240598592) (w 0x1ad4182867b0b82 0x7c05e84cd0fb6 0xdf429f40bd8132 0x2c1908946819b))))))) (q (q (q (q (q (q (w 0x260a07ec01f0132 0x2d43cf835b03c2 0x113c226837d15a6 0x2eac31686330c76) (w 0x147425080ef185e 0x31ac1074101899a 0x7c080877f030e 0x2f419780fd0132)) (q (w 0x3f4266805905da 0x16600f80bd065e 0x1f62084cb8315f1 0x724066405980b2) (w 0x3f4080877e819b 0x7c05e8099065e 0x16605e80590616 0x251c07e869f033d))) (q (q (w 0x7c02c81730132 0xbfc03f8926817b 0x145460a804f0872 0x2b4c0ef8bd481fb) (w 0x18b4227844d06be 0x30ac28e8aa11756 0x12840778d9d0afe 0x5460318b4a8203)) (q (w 0x65404882010156 0x26c69b876304f6 0xd8c180898300a6 0x22d412d81fc8157) (w 0x566029821d14d6 0x18bc15382a50e8e 0x203408180aa82b7 0x14742bf842d016a)))) (q (q (q (w 0x2ae01781e70f0e 0x18c0c188e303f9 0x34dc63388b70ec6 0x26c0ef880d0206) (w 0x2ac06180e90e8e 0x1f4c2f6878502b6 0x30ac0b9802f106a 0x13340f38787085a)) (q (w 0x70c29d85ab15da 0x2f4080857f0a3a 0x2ae04c801f00b2 0x24410081511741) (w 0x62419b875904d6 0x1e6c18a83390306 0x22820a8c2ed18aa 0xd8c0a88105024e))) (q (q (w 0x10b418080530f0e 0x49e120851d0afe 0x61c5c78109118d 0x1e0c40d881f1046) (w 0xc044c18053024e 0x14742bf842d05da 0xd6a029c0030386 0x18bc15382a502b2)) (q (w 0x26bc02980b48213 0x40457684cd08e2 0x5cc29d82a30156 0x2f40e187870212) (w 0x1642bf8c2b085a 0x14e04c801f0a3a 0x9ac3ac807503f9 0x2d619c83370312))))) (q (q (q (q (w 0xb5c23b8d8319b1 0x1bb405f81d913aa 0x2d417c82f10dee 0xb42ed831518c2) (w 0xab407b879318aa 0x150c50b80410386 0x30c3c383630afe 0x55c5c7402d83be)) (q (w 0x208c0c380a3062e 0xb43c1881b103e 0xd6c02081df0006 0xa8c02980c301d2) (w 0x1e1c2168c2b02e6 0x14740e1853b0b56 0x16405e81010afe 0xb60558099003e))) (q (q (w 0x197c32283cb1861 0x1df43d381050faa 0x2bb42bf80ab005a 0x2f4080851d0386) (w 0x7e04c801f00b2 0x1e62016cb410fe1 0x24343f840539916 0x26627b85c680b3)) (q (w 0x7c051cc8b0fdd 0x1bdc17782b48157 0x76467086ed036e 0x2b7c1698107043e) (w 0x121a05ac2991326 0x2aa205ec44b0926 0x167461c40bf8bc2 0x25d422d41018b3e)))) (q (q (q (w 0x49e06b86c48213 0x156c2ac805f03c5 0x2a6c17e828c80bf 0x2b920a8c9ed1496) (w 0x1d6c21c41578d3a 0x21ac0acc3c9079e 0x15ac28c8bb482b7 0x19cc447815d86d6)) (q (w 0x2e2c4c58649110a 0x21e44ae816b0872 0xf241e7815b01ee 0x143c0ca850b0cc2) (w 0x15ac594415b898e 0x21c4437816386d6 0x233c4c5860b1902 0x16ac1e483cf0872))) (q (q (w 0x59633084c70ce6 0x182c640815910bd 0xf241e7843902ca 0x59633084c70ce6) (w 0x236c431856b17c1 0x233c3c5876900de 0xf3c21c81590bee 0x59409c84250792)) (q (w 0x142c330815b0ce6 0x131c28781950322 0xed41c3888a8273 0x2adc09780c501a2) (w 0x10e44c5806f10c2 0x21943c587691076 0x12a41e780f7003e 0x109426386610792)))))) (q (q (q (q (q (w 0x5ac58d848881a3 0x217c0378ab712ba 0x5644c5878b0ed2 0x19841e483cf0872) (w 0x65409c80d1084a 0x142c28781830322 0x31943c64159898e 0x9a4009821c82b7)) (q (w 0x122432485a70746 0x1daa0b2c3cf1716 0x181c0b2815b82b6 0x5bc0b684390c1a) (w 0xf241e7814f02d6 0x60c0c8813901a2 0x142c287819502b2 0x131c3398677047a))) (q (q (w 0x25740ad414f8cc2 0x64409c80d1029e 0x143c0ca81590306 0x20aa068c4c70a16) (w 0x21a209cc829003e 0x53e55b8579175a 0x10c03682991a85 0x566094812f056e)) (q (w 0x15dc43b898b10dd 0xa6440a415b8af2 0x19dc0b2c2ed056e 0x19843c687fd01a6) (w 0x60c61b4169898e 0x5ac108881282d7 0x5a400f878b0ff6 0x129a0b4c64b098e)))) (q (q (q (w 0x5ae32580d1003e 0x4bc0618a7308d9 0x56c226876b00de 0x56e2128661098e) (w 0x4b403383231029 0xce4186817f01f2 0x56c53f809110ee 0x20fc33b82ed0a22)) (q (w 0x131c120818710e6 0xc5440a415b8cc2 0x9cc43b8d8f10f6 0x6543b58339067e) (w 0x1eec4c182ed02b6 0x198426381870cee 0x4e40b5885f0f1a 0x131c330816915c6))) (q (q (w 0x21b418a881282b7 0x24c419c830d15ce 0xaec114816682d3 0x4bc021806d006a) (w 0x2a9c12080d3180e 0x242c3fd867705da 0x1edc43281691052 0x24c441e41679076)) (q (w 0x34c48587fb1026 0x61c414890b0ff6 0x124c0a3878b02ce 0x131c330815b12ba) (w 0x235c478414781a2 0x51c25087b71052 0x2ee4431415b81a2 0x262c5ff832910c2))))) (q (q (q (q (w 0x1c445f886282cf 0x23c40b38439013e 0x1edc08f83c9079e 0x12840a7849b10be) (w 0x1444212866101a2 0x1c626381470322 0x21045d28b3511e1 0x17dc1a1843910c6)) (q (w 0x131c33083c9079e 0x1284436849b10be 0x19dc0c48b3e82cf 0x59c4348a7f0ed2) (w 0x1444038886d062a 0x12840a7815b0322 0x198426380d1028e 0x3440a384a11026))) (q (q (w 0x6b40d7863c80e3 0x53e183867a828f 0x3dc3fe415b8b7a 0x7c3f041678ff6) (w 0x1da20b5c0f702d3 0x322c3c5416d80de 0x5e607b873882df 0x7863dd819f803e)) (q (w 0x79e00b800d0026 0x2a820b5c16b0fc5 0x112c24981f301e6 0x8161b58b288403) (w 0x1b3a103c0f70fc5 0xbb433d845d0b56 0x31bc3bf420f933e 0x85610387e08423)))) (q (q (q (w 0x85e3dd80f70f6d 0x8665ab80f718a1 0x192424386370ac5 0x8de31b84868453) (w 0xe8a11ec64716cd 0x1b42134c40f002a 0x2992146c4c7099e 0x66c35a851304d2)) (q (w 0xa6e24d84cf098e 0xa6e14d84e30519 0xa34271839714c9 0x20f2146c49b0536) (w 0xa76176829b81c2 0x68414e87290da1 0x126c28784dd0d6a 0x1f643f086b50336))) (q (q (w 0x1154146c28d0fae 0xa36266828c8547 0x641eb835b03d5 0x10d466e8c51002a) (w 0x5d40278438855f 0x68426e82af0fc2 0xa8c1468b170a1e 0xa3624d819b0d6a)) (q (w 0x1b44151c4e308bd 0xac412b84c7052a 0x8bc1df83490e52 0x336c44a8305187a) (w 0x126c0cd828d055a 0x84c46b42578d6a 0x342146c2570d6a 0xa6c3db429589ba))))))))) (q (q (q (q (q (q (q (q (w 0x2a9c02787a70f46 0x133c3948b1705da 0x66c5bf86b50936 0xafc1eb88d6857f) (w 0x95c35a8295051a 0x103c53242578936 0x66c12b84e30a26 0x1dca12bc6b50936)) (q (w 0x311a146c64709ca 0xafe31486330cae 0x2b3217ec58317e5 0x118422d80430046) (w 0xcf2011c129025e 0x11467143099642 0xb5c5df812d053e 0xc2e570830905a6))) (q (q (w 0xc46317863b090d 0xc761ae835f090d 0xc3418a828d0e99 0x205407b88128643) (w 0x4e4025882a8653 0xd1e27080708657 0xd4e38087410b69 0x329a1b4cb550fc1)) (q (w 0xc1401f437981a6 0x1ff400f8166807f 0x322c6028216870f 0xe362c68cfc842f) (w 0x29e21c8c5cb0ea9 0x12d21cdc1af0356 0x85c3e843b18aea 0xf9e2db890487a3)))) (q (q (q (w 0x4c00680170e65 0x9ac634801a880f 0x344a68cfd00fe 0x51a205c0170026) (w 0xc5420544178896 0x343ea84070ea6 0x7fa203c013002e 0x6c0d581a900fe)) (q (w 0x3400b8579096a 0x5c00687330026 0x101c2ef87cd0026 0x1d44324855b0b92) (w 0x340d781ab033e 0x1f0c3a380170026 0x101e00b8013001a 0x1d9a205c83d0ea5))) (q (q (w 0x2ec49a80c313e6 0x125c2258b7309a2 0x4c00b800d0e72 0x105e32f8416887b) (w 0x5c006843d0e8d 0x197c34b443d8026 0x1d4c18a874d09ea 0x1f0c3248747061a)) (q (w 0x5c009800d03ce 0x265429f87be8887 0x8f222fc4250dca 0x4c3a6823d89ea) (w 0x11b60f3800d002e 0x2ea4286845f0f99 0xafc1eb84cf1a0e 0x126c27381911716))))) (q (q (q (q (w 0x19240d781a9001a 0xafe22a8397070a 0x11b222fc8ef09b1 0x10f4238896d057e) (w 0x1f0c324839b072e 0x79e221800d03ce 0x335215fc3150ea5 0x1d4c07c839b862a)) (q (w 0x5c24d84e70912 0x15543ea8013001a 0x1d1c0f385c9080e 0x10f6009800d002e) (w 0x4c0068017057d 0x143c1f583d6857f 0x126c0cc82950a26 0x12d400d84f50d3a))) (q (q (w 0x10f42ef85eb0f9a 0x159400b800d0e8e 0x101c0f380130b92 0x3400b81e10f86) (w 0x25b448f41e18026 0x4c00b800d0ea2 0x6a40d68c3283cf 0x3400b819e880f)) (q (w 0x110e1e8843d8026 0x105a200c4011719 0x30c55044178c8e 0x125c22589f308db) (w 0x4c00b800d0e72 0x3400b87470ea2 0x101c3d1446f8026 0x3400b873908de)))) (q (q (q (w 0x2e6c11e44078026 0x1d4424d854303ce 0x4c006801703c2 0x9ac0c48ca883c3) (w 0x1f5418a8c5f0672 0x1e7c61e82ed03c2 0x5c00987530e8e 0x1df41e88443001a)) (q (w 0x79e2e0853e83c3 0x14fa1e8c45107ad 0x11be0d781a90b6e 0xa6406780e3000d) (w 0xa64620840688e7 0x1d1c22181e10ea6 0x1df4009800d002e 0x101e06785a483c3))) (q (q (w 0xe3e0ea838f0aa5 0x33c23ac44108b5 0x10f412b875088ef 0x3400b821710b2) (w 0x2dca21ec77d0026 0x5c2b1839707a2 0x6bc0d58013001a 0x11e60cf885887a3)) (q (w 0x11f637b870504e9 0x118223fc2ed115d 0x1394500448f897e 0x13561f5850e8963) (w 0xdfc1f983e9015d 0x136e079882689af 0x13345f380991811 0x105c21187d48133)))))) (q (q (q (q (q (w 0xb1c07a8493099a 0x6a40d6833f05da 0x61c08f819f0ea2 0x21642b6832f03c2) (w 0x4c00b800d042e 0x139c218850a8847 0x7ac04c829515a6 0xb1c07a8493099a)) (q (w 0x340d68017041a 0xafc19c45258352 0x14de20b87d50a57 0x3442c819f0ea2) (w 0x14fe1768013002e 0x14fc2a8c0f50589 0x108c139801b0a4a 0x1d440d481ad0bee))) (q (q (w 0x85c42c811f033e 0x4c19781e1030e 0xce2211c00d002e 0x6b42a843218642) (w 0xcbc0f0811f0352 0x61c29b800d002e 0x67c3a8832f03c2 0x5c006821710b2)) (q (w 0xe5c2af45258026 0x26414a89b715a6 0xb1c07a849303d6 0x1f0c324852505da) (w 0xcbc0f0811f0846 0x6a40d6820d0bee 0x67c3a881af0356 0x5c006821710b2)))) (q (q (q (w 0x1d4a017c02f0026 0x340cf87510642 0x2dc41768013002e 0x1ad43a381e1030e) (w 0x4c10b8859005e 0x143a017c00d002e 0x15e442c4099898a 0x4c00b800d042e)) (q (w 0x110c577875081eb 0x6ae00b800d0026 0x4c00680170815 0x1d1c0f080db05ee) (w 0xbc3b387b70356 0x105c0098017001a 0x3400984430ea2 0x124c26d41ab802e))) (q (q (w 0x12fc4a78526841b 0x1184205c6210643 0xdac211cbe905da 0x8343db88af01b6) (w 0x3408f87670a3e 0x19ea106c0170026 0x3fc46541498292 0xa41fd88b318da)) (q (w 0xf5c21f844106ca 0x12fc263845b08c2 0x89c06d87c70f62 0x136e3ea88af1386) (w 0x18a42fe83d10721 0x144433b84251702 0x5242d585c109b6 0x6a43db88af05da))))) (q (q (q (q (w 0x1efc2738213035e 0x3d40d587d5041a 0x343b384430ea2 0x17dc0178013002e) (w 0x47c0cb86b50402 0x110c3a8802f087a 0x1d4c0098017001a 0x3d60098017001a)) (q (w 0x1d1c3a983150371 0xbc3b381ab0faa 0x7840098017001a 0x1264243402f81ea) (w 0x158c3aa40f58c86 0xb5c2e485cb03a2 0x124407c875319aa 0xbc1af835d06c2))) (q (q (w 0x126c08a89568293 0xf4c0c38c7d0357 0xbc1e383cd06ba 0x84e3248754841b) (w 0x191c3a983150e99 0x1d5c06a81288723 0xc7407c87390936 0xd742728cc5017a)) (q (w 0x191c106802f06be 0x10f64b6849087a3 0xd7c1ae84d301e9 0x16142ac4443805e) (w 0x1a2c49f85c90eaa 0x110c017835d06c2 0x190c3a983150e66 0x3352221c3d10e9a)))) (q (q (q (w 0x136e2e5893f1692 0x1534393840309b1 0x2d3c30d84af0dfe 0x15b42e5893f1172) (w 0x139c24886490eaa 0x9c4137830b01f2 0xd443988315067a 0x11c4017835f06ba)) (q (w 0x21641e8874d041a 0x31f2106c7530886 0xf341e3820d0936 0x1232221c02f07a6) (w 0x31f41af835d022a 0xf4c1e683c7041a 0x1d52292c443005e 0x134c2928649127e))) (q (q (w 0x1222292c3d10e9a 0x187c16980f90936 0x83463e835d1172 0xbc1e983cd078e) (w 0xf461e8874d0a4a 0x11c41af835d0879 0x1d4c1e88754887b 0x31f4292843d0c92)) (q (w 0xf4c1e683c7041a 0x110c24643d1805e 0x31f41e8839112da 0xf341ae83d3041a) (w 0x11c4017835f078e 0xe461ae81aa841b 0x1bc13a43d1805e 0x1bdc2018705076a))))))) (q (q (q (q (q (q (w 0x23fc1f282251aee 0x172c18d83190bfa 0x117a21ec4ab0ada 0x10f4221c429084e) (w 0xfc399443d8956 0x2fb406180db0ece 0x109c00d809108be 0xd4439884290856)) (q (w 0xf341068aff08e2 0xfe01783c707a6 0x32606480d90d95 0x2fb46528bc309b1) (w 0x89437f87270192 0x10f401f85fd11fe 0x65c39c817f071e 0xd4439884850926))) (q (q (w 0xf341068aff08e2 0xc3401783c707a6 0xf443ab831b0632 0x172c32188590ada) (w 0x134c3a986490eaa 0x4ac1d4854c807f 0xea606a8461194a 0x10f41d481eb0e71)) (q (w 0x11c41ad83510e62 0x15b41e88757041a 0x1d542e5864310b2 0x122407c87530c92) (w 0x134c017835d007e 0x22bc0b08128807f 0x1ce43b383a901b6 0xd6c0cb81eb16fe)))) (q (q (q (w 0x21416783a98e66 0x1d542b685cb007e 0x190c324875310b2 0xf4c1e6820d15fe) (w 0xf443ab802f078e 0x124407c83a8807f 0xd7c1ae85cb09ce 0xf4c1e6820d15fe)) (q (w 0x1d5c01f802f078e 0x2dec2b1408587a2 0xb5417681d10696 0x2dfc3b38299115e) (w 0xd742fb83610d6a 0x1ccc33e802f079a 0x65c248873901f2 0xd7c1ae84e7017a))) (q (q (w 0xf4c1e6820d15fe 0xfc186802f078e 0x17d201fc3d10eae 0xea62af855904c2) (w 0x1d4a01fc03f0ea5 0x28d442c856d010a 0xf4c1e6820d15fe 0xfc3aa802f078e)) (q (w 0xd7427380f4807f 0x2bfa042c02f06be 0xf4c1e6820d060a 0x5221e8c02f078e) (w 0x18a432b868909a6 0x33e422f4149807e 0x187421f88a906ca 0x16ac06a845b08c2))))) (q (q (q (q (w 0x5245718675097e 0x7ac3ab87390af2 0xd4439882570d6a 0x83457f847106b6) (w 0xbc1e383d3079a 0xf440428859007e 0x15b41d487548293 0xd741b085f70aca)) (q (w 0x15b4109802f079a 0x21604288590cfa 0x187c16980f91a31 0x134c1ae87530d0e) (w 0x1d5401785cb127e 0x2a42109c03f0c92 0x95c3ab8ae101b6 0x75420182130e72))) (q (q (w 0x187432c89930a9a 0x24fc34387670c36 0x1d4c3aa85cb0292 0x83457f87310c92) (w 0xbc1e383d3079a 0x1d52042c085007e 0x134c49f868b1556 0xb4c0e880f90922)) (q (w 0x1d9c3a982991326 0xd7c1ae83610292 0xfe042803f005e 0x1d32042c4e501e9) (w 0x83457f803f15de 0xbc1e383d3079a 0x3d624f8964807f 0xf3401f80f716ad)))) (q (q (q (w 0x52601783d3078e 0xd7c1ad849f1849 0x11e40a48739005e 0xf341e3803f16ae) (w 0x25a01fc02f07a6 0x31c204bc4eb0322 0x1374638414989c6 0x199c2df8c5c8427)) (q (w 0x177c2c186310cca 0x3421d4c6a517fe 0x10dc69a43d18d3a 0x3ac3a8443d8d7a) (w 0xdac42f447981ca 0x1cc3a844858942 0x1f43a8407380f2 0x3844b1407980ee))) (q (q (w 0x14d4235448d9882 0x116205dc2c90176 0x8e4679446b8b32 0xe5c05f452581f6) (w 0xe601e8038817f 0x14d608c811b0e99 0x107620c841d0911 0x14de03380490259)) (q (w 0x2dd2093c0c7024d 0xe5c51b405b80b6 0x1314234453f8c92 0x132c65f45518896) (w 0x19c07f812c8b1b 0xdd61ed83748b27 0x35a22cac6b71839 0x2dba2ccc3e7152a)))))) (q (q (q (q (q (w 0x167e22e845b06c6 0x11a22d2c4dd1715 0x12f22d3c44f01d2 0x169426e80b90c52) (w 0xaea2a8c44b0aa2 0x33d22d8c2230442 0x154407945bd89ce 0x124c2348c0111fa)) (q (w 0x15022a8c451098a 0x26e046809b07f2 0xfe62dc85890c31 0x12cc20883eb1ae5) (w 0x10d42188d728823 0x150603b87d68967 0x16fe08b81110ecd 0x5c620e81710a25))) (q (q (w 0x171e1b183711375 0x122c08d81190639 0x2fdc65f8d728b9f 0x35ca2ecc295149e) (w 0x59a2edc42f0866 0x2122efcc051916 0x216319884b0aaa 0x2faa2aac06f0f01)) (q (w 0x8862d78a8f0442 0x2ca22f6c1930699 0x177c40445f18ace 0xa0455383be8be7) (w 0x2fe32480be8503 0xefe56985b91ad1 0x16e629c857f0fad 0x12843fe804b0ff5)))) (q (q (q (w 0x61409445f98936 0x365c3af878101f2 0x10c40d584890ff6 0x103c20884ff099a) (w 0x16643eb4411870e 0x13fe4d48abf0b6e 0x2e2a208c41117ed 0xd942304607822a)) (q (w 0x103c45e88b08c17 0x127430346378826 0x112c243449d8c86 0x17ca24ac643092a) (w 0x172c68a44118822 0x1fcc1c283150c0f 0x202c10085bf0912 0x13744ae81570172))) (q (q (w 0x15b42a185f7079e 0x7cc2498aa1070e 0x16fe4048387089a 0x1e046cb81870045) (w 0x6442ec46399006 0x177c40483870bf2 0x18f65918b928bf3 0x199627784f31ae5)) (q (w 0x1a3a140c6b30501 0x1c8233fc6470f4a 0x2a9c13f81930122 0x6644e5875e84ff) (w 0x13467546838306 0x55e2728156809b 0x179427886471639 0x2fe2bd80be8d1f))))) (q (q (q (q (w 0x1ffc2bb8d5f0bf1 0x17e62fb85df1012 0xebc1db80470729 0x8ee11d808c8d2f) (w 0x143a34cc3870be5 0x312a208c5130822 0x1acc09b469f873a 0x3b60768aac826f)) (q (w 0x3b43b380e712a9 0x150408a84970896 0x1f5c0b985f88a83 0x150424b88e08bf3) (w 0x16fc1344541822a 0x1924286880107d2 0x6ac5d984e70322 0x7ac26684970896))) (q (q (w 0x192c2fc88070a82 0x2dc1ae43e98be6 0xd7624a8c790a36 0x1256225811b0d3d) (w 0x2a8228dc2270a5d 0x442de452f8896 0xf143d1803b01e6 0x134429783e908ce)) (q (w 0x1af42c6403b8896 0x2dc1f4820081e7 0x12f201dc52f0076 0x35020c0c4670302) (w 0x1d7c259809307ee 0x4ac0c1818500c6 0x30c1f487810252 0x6541fb8a148a83)))) (q (q (q (w 0x103c031806f0ebe 0x27ec17143f78836 0x106c1fb812f0306 0x1e042a080f90912) (w 0x14bc6b980c307d2 0xfa42a8803b0cca 0xe1408d84888077 0x124c01d43e9875e)) (q (w 0x3264132897c8077 0x1a6c1fbc65f0d22 0x14742bf842c8a5f 0xdc1f9837e885b) (w 0xb741188b08806f 0x35c010891a8463 0x274409542dd93ce 0x1506069878c87e7))) (q (q (w 0x34dc3af45518ffa 0x17ce00f883a8b7f 0x17e629e89e306b5 0x724332c03f0e9d) (w 0xbc3e645f98bf2 0x1bbe22889a48dbb 0x724007837b03cd 0x1e2c07b878c83cf)) (q (w 0x19d428086788de3 0x24c21880a88a03 0x1bd65e887ee8153 0x1c2e3f1804b0fc1) (w 0x1c7643580f710f1 0xc2a16fc0e905bd 0xc54390c33905f2 0x7c43285f3030e)))))))) (q (q (q (q (q (q (w 0x1f82394c10301ee 0x7c07b87b71272 0x1cbe0cb811f0016 0x2ae426f8b130ce5) (w 0x197c32283cb0d1a 0x1cbc414872910da 0x3dc08f800b0bc6 0xa8a2f1c6b1003e)) (q (w 0x1ad4626468d833a 0x2512394c197060a 0x17140a7472f81a6 0x35a461a83e6829f) (w 0x315c22d45c58b6e 0x51c377843b07ae 0xbc3e681af035a 0x3400980f70ea2))) (q (q (w 0x1a3c3db80d5002e 0x1a6c3a88647082e 0x3400b865f033e 0x51e01787cd0026) (w 0x12c20d6c1210671 0x21c16a41af8c8e 0x11045f4408785a6 0x1b8437386bf0192)) (q (w 0x303a064c06700da 0x11bc36e402f805e 0x105e2668ab887af 0xf421c6c38d0db9) (w 0x13bc24e43d189be 0xb7e07782de88df 0x75a24ec18f0971 0x114410941d78352)))) (q (q (q (w 0x121624d84848427 0x273a258c4f10c6d 0x15dc5d8402f805e 0xabe21882ae8973) (w 0xbf21a9c59b06a5 0x19242e742fd8c52 0x173e2b786808b37 0xd0a31bc6dd1ba1)) (q (w 0x1acc4f043438ade 0x54635e81508d03 0x11aa2ccc5b70b31 0xc4c184446b86d6) (w 0xc4e00184728613 0x20aa107c0db041d 0x11ce43d881518be 0x184c2ad825500bd))) (q (q (w 0xea627683a880bf 0x1992309c0310405 0x70c173469b801e 0xcb2173c51d0f0e) (w 0x2d12373ccbd0522 0x218239fc433085e 0x1d16437874381ee 0x4bc09680ff0809)) (q (w 0x1b342028d3c8e97 0x1d2e3a5806d00ce 0xc544a882710615 0x20a407b882a8e9f) (w 0x1d9607582c88eab 0x1acc2db8ab114c5 0x1e961c281aa8ee7 0x1eb632384e518e1))))) (q (q (q (q (w 0x320a3d8c6b117cd 0x135452645878b0e 0x9742de44d589ce 0x45424d819114a2) (w 0x50c02a85bc8f67 0x6ac24d819114a2 0x7c4314055822a 0xd4c2fe45bd81ee)) (q (w 0x1efe5f6845e8f6b 0x14323e1c4e70a21 0x2c623e2c43109c6 0x18cc31483c51096) (w 0xed41ba83b28f8f 0x266270809886eb 0x144a270c4b10a25 0x17721f5c50f07d6))) (q (q (w 0x2e444ed45dd8332 0x3b431d8a428f93 0x1f360c1833e81db 0x116c21f844114b1) (w 0x114c46847d388c2 0x34f2088c49b0222 0x15a459447d595f2 0x2fa41f28acc8fbf)) (q (w 0x10421f2c36b08c2 0xb4a208c19109da 0x10dc28647f993ca 0x1c5c1fe83949023) (w 0x48c20283b3076e 0x3243108b9887fb 0x3260978be900da 0xfec6cb860b0c71)))) (q (q (q (w 0x1f7a305c4bf17ee 0x19ec3ff85ab1376 0x17dc6af860b17f2 0x29f231cc5df1012) (w 0x126c2ec423f847e 0x177c40483870d62 0x126c0b345d98322 0x25bc49141678942)) (q (w 0x202411e8386903b 0x61c06448278bbe 0x1e8c5fb852e908f 0x14be32384e50bca) (w 0x1fcc40089a90649 0x14bc2ef88090ffa 0x209c33e85d90f02 0x10dc5f283b68a5f))) (q (q (w 0x16ac30a884f884a 0x1ffe3ff89bb040a 0x17dc3ff851f1089 0x1e043fd88010fae) (w 0x177c40489a90bb2 0x25440c5875e8fff 0x1e043f9826b0526 0x62e3fa87d70bb2)) (q (w 0xec0c586b10ffd 0x11723ffc52f1016 0xbb430e83390242 0x171c31c839b0d0e) (w 0x1fec2e486b10c16 0xc5434c803b0ffe 0x1fcc400852f1016 0x1f5c2ec87810fea)))))) (q (q (q (w 0x3fc1fe8a0c8243 0x14be18a839b0d0e 0x14bc2e4884f0c2d 0x171c0c5834509fe) (w 0x1ac401d87fb0c16 0x1fcc3fb85e3070e 0x160c2a185d90f02 0x20243fa87d70242)) (q (w 0xea4405418b8bbe 0x1e8c3eb81210316 0x1af40cb85108243 0x20241c384e70242) (w 0x262c4dd418b8bbe 0x177c40480710cc2 0x23141db81210d7a 0x10cc2ed875f00de))) (q (q (w 0x62e0c58425086e 0xa44462843307f1 0x48435e8abf0fae 0x62e0c585df1012) (w 0x65c28884370b7d 0x62c3f987fd0206 0x25121d4c1210d7a 0x10dc3af806f01aa)) (q (w 0x1fec0c581970a22 0xea409086bd0076 0x62e07f8c768243 0xfe606a83a98fa6) (w 0x1fcc4018bf707f6 0x13343fd8121097e 0x1218242 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(3,1744450652739608897723787269685252),(5,127005673848919),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,14295179351),(17,262471096758649569834780794900),(21,815244448266641493),(22,9371702656311170416727),(23,9445863501752281194665),(25,633894519161040949037294321816),(26,2150098844208105591415719610859524),(27,14228693133),(28,990910679572848773),(29,118211795648564),(31,80273342496881),(37,66527433515093),(38,32039153918684608174850087),(39,1153040266158547149),(40,999917878961578119),(41,117108189888536),(42,118211325739161),(44,139649251549247),(45,74357498236005667501834391),(46,103914653884478),(47,4990069521537040652818874308886696),(48,125351507066965),(50,279808000370424893023302664236),(53,554003234286264358),(56,1153043565095362644),(57,7895895594564756512854),(60,7895967656007152246870),(64,71637304308265030409142420),(66,631425289318279795305568993495),(67,10847144912743133528070),(69,88255274563518880117104644),(74,4990044759108960896439840886964374),(75,13892788359),(76,1153041915627348128),(77,8560320669084906791044),(78,76774980796219570276008071),(80,33249297426088228964196377),(81,14295564408),(84,932341889620869256),(85,14295564375),(90,17614340000019892293845105676510470190),(93,70427898945374173921714324),(94,1108007568553976006),(95,1085494519158989007),(96,32040223829836485148057604),(100,2109620688359892092177103074828308),(102,8707894651364685815941),(104,140752388317400),(111,628947897750361596845895303334),(118,65289853387404879456182405),(121,8892303538159263162528),(122,17114800341),(123,712789),(126,191583867719996971333305077208961672128455898693894297),(128,66527634972742),(130,70126220505415531740192793),(132,414377898989232148),(133,84023517582450822507331602),(134,25994340335139282386731012),(136,140202162200723),(142,8043735294171023548500),(144,132503231168537),(147,14647012061239526465542),(152,17114652862),(155,1085488469428781218),(156,963875881494413376),(158,14647106643980540108804),(163,140198672277529),(164,9076770979996205965447),(165,7674633757517434462344),(167,1153042464644800685),(168,1085473625216401568),(170,105007723020313),(171,1148549861811609806),(172,25994340362177373765050388),(173,1153054010523525293),(174,130299040931925),(175,7305671852795540676743),(177,59380540940373),(178,963874229877907476),(179,119309092462644),(180,92367097618516),(181,14362673273),(182,954842291477094409),(183,136899398893592),(184,633897541623163939299553566911),(185,132506520821929),(186,132505446645913),(187,468430991934283783),(188,954843394345042007),(189,106114214805657),(190,262463238002875734109953630214),(192,340319257460493890709275695937201821098118),(197,30238247649287),(207,657599221734514775),(208,1153042465383112864),(209,9445723874769193410713),(210,1085489570752618656),(211,136905372655785),(213,14430027929),(214,2398355985746165424149),(215,140202162692246),(217,16174981273),(220,35738289086489),(221,1315106069726666756),(227,1044961022799421613),(229,11275608128),(230,140202498220194),(231,574473093641755076055350427813),(235,1153042463034032293),(236,1324114368627269638),(240,12886237208),(241,95668787273862),(242,38387564205356126589870105),(243,8449626719135353708677),(244,126455716831366),(245,14430150852),(246,454910297111961625),(247,55531176370196),(248,14228455511),(249,14430150789),(251,135802303979684),(256,968391029953855634),(258,486445941273698389),(259,14362673237),(260,1580821747216007212),(262,7932757550916841644097),(263,633891794871571182980719616025),(264,756688309945892884),(265,1108005919353659527),(266,14363033768),(267,2039971),(268,981902380739707084),(269,62126769553425),(270,102266259734690),(271,454899300049502253),(272,4686017992406457950253),(276,71939609662750368669941926),(279,140749636509869),(280,105016045478050),(282,633897844408075202315341512864),(283,9076820523440800456902),(284,14942159954874007175174),(285,112162870763652),(286,17114710231),(287,15905955972),(291,468430989786751023),(293,30239925592079),(295,1080933736537448515),(299,14429986969),(302,118758598451335),(305,571992890495377430),(307,140204243296463),(308,1035947775090065607),(310,136354408792184),(319,7674764375102714036369),(320,1085493417231130786),(321,8892267504412428337297),(322,8892267488468502978696),(325,869296994543485073),(326,17114521790),(330,140752186966231),(333,46733271162933),(334,103909553528885),(337,9445705861470195286161),(340,116561924366501),(341,12081062043),(343,981902930293694548),(344,9445723863772801810592),(350,136904768675993),(351,89618721022015),(357,35738289143833),(358,756652568301740052),(366,247727118711201797),(367,959366236432547864),(369,8191336241416805433486),(370,9408924972101499543577),(371,70126220964851420994281604),(372,761192459732680849),(373,9224227824150620029075),(382,9261351019517528318114),(385,9408708777335999340706),(388,292764215503224854),(389,2150098845719594947859730302967830),(392,999917878962077875),(393,212951378718396210410770571270),(398,609133602681357510002217107588),(399,106115691282594),(400,77378188899537875133767748),(401,2292174748450641606618551584735238),(402,4649047937566741291033),(404,14363033654),(405,963875881494577216),(406,125355600846953),(413,4686026999605779816518),(416,572008833883758630),(417,572019281995948094),(418,132506722082992),(419,140752186187860),(424,80273342496835),(425,4021840609816753848364),(426,4685981960860726591535),(428,216060880781411),(429,887298196832829572),(430,75263823593770421912248452),(431,950348591616016516),(432,124804368744580),(435,1026939476592181452),(436,1121528812594733140),(440,9445818459158333653161),(442,97926828761958441661038596),(444,35737684877334),(447,116561924366468),(448,125358017388676),(449,125358554259588),(451,117659824758836),(454,136901010202787),(455,495453140528062471),(456,7932829618957179732100),(457,4058752127208035393543),(458,12027736550504854511622),(461,572017630178107414),(463,16712122521),(464,1148550410896056482),(465,126457663250566),(466,33249297426088228964261943),(468,32039928803546088658378772),(472,508967237810921489),(477,1153061706836607121),(479,72846304058987637320040653),(480,8191327264457945718919),(481,15053020595190753755202),(483,923326993851793540),(485,17114652879),(486,932334193106534532),(488,17114554584),(489,986377388634980484),(490,6936790980428728860757),(491,15369535651),(494,136904701386921),(495,8191345279406278123665),(497,8194355953691415560143200380420102),(498,269902968825057839341090422788),(499,132506655170724),(500,67103352950399905621999684),(501,1153043564894724256),(503,9445723857174792601762),(505,756683903913345044),(506,508942495712141344),(507,9445881518899100090530),(508,3911124121526622150681),(510,17282032963934857757939397901232021510),(512,468430992672677956),(514,15089819494548301324294),(515,14647097636781151133702),(517,77378188899537874798141508),(518,136905372770516),(520,9445881502403606552628),(522,508967238012108817),(523,14832746580),(526,1076479072627450006),(527,756683909819277361),(528,131957436235919),(529,77375089833013894940434452),(534,127008962355369),(542,1085488470972440721),(545,34156065541748349005865026),(548,14647120165776485146642),(555,140752723869884),(559,32040039506532928642973762),(565,468429892758446116),(566,118761551708181),(567,136903896260761),(569,9371909865323597627440),(570,50583239294995),(571,50583239565331),(572,7896021699202881994838),(573,463918594536169494),(574,32038895664264827462058000),(575,851227062508625945),(576,391851654649405465),(578,977365238557622341),(580,999917878962077846),(581,69823657410009289765077124),(582,46733808115765),(583,121501739679764),(586,1040450275608535175),(590,869287647083921543),(593,977398225181523992),(600,9445881502405955821775),(601,981899629812654132),(602,508967238012248081),(603,136905708413097),(604,544991085953859592),(605,16845594770),(618,1153040266292732064),(619,64080337249461892902092932),(621,534855084039571237545540304951),(624,77380661294731738014671008),(635,140751247286460),(636,136904701575337),(640,137454792941756),(642,292763115857379348),(653,3984965149812410785837),(657,3726688205987186515988),(658,18777495539307656041419178430643232774),(661,734156562612322336),(662,1819512527936528430),(663,172881721390401946575476044077131448639513),(665,9445782430361314623653),(666,1144032512986611838),(667,21442624430087),(671,1040450275608510671),(672,963853888912793621),(676,1116971880478351369),(680,963869286505037845),(682,810731499300200457),(683,35737819324441),(686,1071984270166769830),(688,1031423831812808851),(707,136905372770519),(710,9445818452011038384288),(713,30238717452295),(714,136905372770520),(716,8892371100950236594345),(717,8523395679932774629508),(719,77380144817350844600459284),(721,31435797966661147397955637),(722,1108005919353659542),(723,990910679572979859),(724,1085493416425758873),(728,29140346839060),(729,110016382124033657992216644),(730,1639370194458083372),(732,71335146784473747757105204),(734,126451958202455),(738,1085494519159038164),(743,572019281996038231),(748,132503231995956),(750,972870438513442961),(751,16711581748),(755,83568588406805),(758,1153027620231053457),(760,508966138433806404),(761,66526292639811),(762,1144046262788145326),(764,4868352778273971378819967776604294),(765,2292187139337231843430017150418960),(768,1085469776657326242),(771,4685981958661636407358),(772,3763527634444456501268),(775,77380144848956864553672879),(776,9371972879436846129237),(777,8560176556096189923461),(789,9445881518899569533090),(795,77380661375799826956157078),(798,3837386691972967055367),(814,8560320698774942154901),(818,131951194325124),(831,77380661326256385113464994),(832,8892375604550400745640),(833,54407602423362917094637620),(838,9445705861470195556497),(839,140203907539151),(841,1153061708313116862),(842,1153058409375523029),(843,98531291680774055686422596),(844,14362771508),(845,8855419053362740609158),(847,8523368657784918950023),(848,140204444623017),(851,9113736533434378395812),(863,1751936540138848260),(864,468429893160902701),(865,1769950938648330244),(866,1787965337157812228),(867,414377898519330836),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,486445941139333188),(872,119860593524904),(873,77380660763244850986803225),(874,6678482547141717557264),(875,3186967),(877,508963938873499696),(878,1966243),(879,1117024664285020265),(881,3219749),(882,116562259910788),(883,1026926829791813737),(884,3350821),(885,3186983),(887,1108009767845683378),(888,117661972496408),(890,136355549347945),(891,1769972931565568044),(892,35738289045525),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(900,1117012568382251128),(901,963886879765110888),(902,92369177976853),(903,1026867449788022804),(908,14942340130748496445506),(909,9445732885816738578577),(910,136353804877944),(911,959370086871089305),(912,262463238002880242657853120534),(913,972895730904801415),(914,132505916792992),(915,3318111),(916,12953493666),(919,29138735996936),(920,80273342496875),(921,92368775725188),(923,1026900988382969956),(924,954843394345042004),(927,1085492869153300580),(929,125358553464919),(930,125358688600164),(931,864771401797632064),(932,136904701550761),(933,15089819494550314680345),(934,1143994578694602878),(935,2576145826151610122553045402460182),(936,963850593599782998),(937,80273342496822),(938,117661972824128),(939,684627416702812184),(941,1153054010456604885),(946,846776246755074181),(947,810728206269186100),(953,8892362075607764795556),(957,549710667369743580851375718438),(963,1040457421158785193),(964,1148549861677432992),(970,57180980633668),(974,14430150804),(976,633883637795394477288975671321),(978,14429659207),(980,815235655193903188),(982,1148536666665402503),(983,1117012568181407864),(984,132506990583996),(985,968387180925042841),(986,2292184663457042560691373179519020),(988,16712122600),(990,17114800343),(991,262472003489939295253937274900),(992,17114800360),(993,1153042465316012192),(994,8117540288163107569809),(995,9261301474976778084557),(996,144296839149656702550584573363150118862852),(997,127008022741145),(998,88515048603696),(999,7121289985950399873177),(1001,3911124121526621863942),(1002,122406174453914506969112582),(1007,544994935452770372),(1013,139648782286864),(1020,391851654649405462),(1026,35735805788177),(1031,1148550410560512162),(1032,8892330563606056009873),(1038,77380144826437217954463912),(1043,140203705925684),(1049,572024230267854903),(1054,32989040254996),(1056,139653480349783),(1059,2109620688359892092184251242586132),(1060,959359089875525766),(1061,1130525566757953671),(1062,319793508372365332),(1064,5192928275054083547768540738609174),(1066,8855473082259450224692),(1067,136354274590840),(1068,1116972980930379896),(1070,1116976278525190177),(1075,72845935025011026260467874),(1082,126459139006569),(1088,4169450606598088564753),(1100,14905446628856175190060),(1107,4169459613796068098093),(1108,69825297276990),(1110,382838957635182617),(1111,382838957366747161),(1112,9408812373322977894598),(1116,572024230469492798),(1119,140203236491426),(1120,35735805804561),(1124,9445795936212126179476),(1125,34088551882774),(1126,132505446916249),(1127,136905372786904),(1129,140202162692249),(1130,954847243776589908),(1132,138002535383208),(1134,140754066178268),(1135,118757524684936),(1139,9445881504605046235344),(1140,136350247354432),(1142,12953346100),(1145,140754603008175),(1146,140202498072757),(1147,15089945617330784911409),(1148,972861642219094152),(1150,810731505945059460),(1151,4464621033075656753200),(1152,106115690905654),(1155,1108004270019067927),(1159,140754603049148),(1160,572024229194113079),(1161,17114562748),(1162,837766848812695697),(1163,135802303979668),(1164,869296994543542434),(1165,30240126828564),(1166,136905774579798),(1168,9150274193224595308596),(1169,1153054011127726268),(1173,262470492037476332793191841836),(1174,17181909207),(1175,810731501515096085),(1177,16711999641),(1179,140200685781134),(1182,9445723861023284641954),(1183,572019281996005438),(1184,1040457421158686884),(1185,1153054010523623612),(1188,963858841211682880),(1189,1031427680908943508),(1192,571992890495336480),(1193,1148522369322762382),(1195,118761685827734),(1196,9408924951217087725728),(1197,9445818464106941554896),(1198,14698602650),(1199,1035911484024725525),(1200,1153043564894748877),(1201,46733808001044),(1202,17114800344),(1203,17114505404),(1204,1153061706836607129),(1206,84122774044758),(1207,8892371100948692893864),(1208,571992890495352870),(1209,9076816018191838306482),(1211,572008834085085206),(1212,572008834085085222),(1213,136904768807128),(1214,1153061708850118878),(1216,144296838723723621971026709771024144056324),(1217,103915996954786),(1218,91812912316438),(1219,32989040255012),(1220,1062977070777794597),(1221,137455128584412),(1223,1044961022799618212),(1225,34088551882790),(1227,76774980764684476340158606),(1228,3984965149814021595204),(1229,9224371956933029675195),(1231,382843355748802585),(1232,1130528865292820684),(1235,50583239802933),(1237,8560104494653659881605),(1238,1026926273861558336),(1240,136904768676053),(1241,106115691421858),(1242,8080484637438855118900),(1244,1026871298280046612),(1245,1026919676791791668),(1246,125350030385206),(1247,797206957395468320),(1249,382836208453320729),(1250,1026904286045216792),(1251,549493036716564530),(1252,55531511914521),(1254,382835108740366361),(1256,92368640614409),(1257,122105677222655503794348064),(1263,30240126844950),(1265,8560320698775009263749),(1268,544997684701659216),(1269,508942496047505425),(1271,1121531562716471449),(1272,77380144817425069285744660),(1274,125355265302633),(1276,7969961801733610045576),(1278,6494042131851214160008),(1282,4169432591651031146543),(1285,810736453880807440),(1288,136905708339353),(1290,8117540288163107889312),(1291,391848905400328212),(1295,4058752127208035762198),(1296,77378373754332164943773841),(1297,8855473082259047522356),(1298,131949516365878),(1299,9445854487955084116149),(1300,77380661164111952100982929),(1302,1080962874736451636),(1303,572024230469492830),(1304,140754200477909),(1305,1315079681447600149),(1306,16711868609),(1308,140754603131070),(1309,8412580035474758303764),(1310,495453140528439334),(1312,9445813955008950657228),(1313,7969808689242353901701),(1314,121510330745000),(1316,140754603155646),(1317,9445818439364976591008),(1318,1153040266292756640),(1319,9445818452011172618400),(1320,972865490711134341),(1321,136904701681880),(1322,8523206493555462152217),(1323,1153027620096721041),(1324,32039855016569794759639046),(1325,9445579741980743319620),(1326,572019281996062790),(1329,1153058959735431356),(1331,62870636630557474967060496),(1332,56630687973398),(1335,131956831748201),(1336,124807187701924),(1338,508963937061117969),(1339,124806717800596),(1341,1153054010255204512),(1343,132506051117201),(1344,8781690636508180562086),(1346,495453140528324646),(1347,1031423832416747653),(1348,9445818464106941374640),(1349,17114710206),(1350,35737819324436),(1351,4686017992406793510960),(1352,262470492295757778017409187846),(1353,16712007896),(1356,1144039658134380649),(1358,56630687997974),(1360,118761551708308),(1361,9408970012502665863330),(1363,106115557081250),(1367,9113664467040757555333),(1368,1130533264211607716),(1370,125352446599222),(1371,1026937271394050132),(1373,9445818455310043119823),(1374,9408920466861263069394),(1377,131400163344446),(1378,9261305965378909757502),(1380,6493974569610130817105),(1381,103366241173637),(1382,32039670540121858879045636),(1383,56826191711672146827321412),(1384,9445845486803948634293),(1385,1031444175731146949),(1386,9445818454207913902242),(1388,14647012062339038109700),(1391,47832917008403),(1392,34088551653395),(1393,137453719003317),(1395,1153061707239317694),(1396,1080994217999442092),(1399,17114521793),(1403,8117540287063797440645),(1406,1026939476591943827),(1408,69822679752751),(1410,1067410293070004260),(1411,121501739794452),(1413,12953395362),(1414,4685981960860727042128),(1415,9445602263832203878449),(1416,69827176046639),(1418,508942496182009901),(1420,609136020754362200886062203014),(1423,131404324577447),(1425,468430992672219143),(1426,136905372467264),(1427,468430992672809039),(1429,58035007166108946034851892),(1430,33853944758301934177763372),(1431,9445723861023552995476),(1432,9445723863772332064916),(1435,633900866427440312609763082324),(1437,3837377684776262672452),(1439,103908211408928),(1441,108312969494662),(1442,1026940575633997924),(1443,972895727079120967),(1446,58830852235332),(1447,69826370846779),(1448,140204511772865),(1449,633898146012295775869155639380),(1450,136905372278937),(1451,981902380337037398),(1452,50583642480708),(1454,454892702778163205),(1455,9445854487954815623337),(1456,1085473625753395362),(1457,83016819294246),(1458,114912320618564),(1459,140204243271902),(1460,1026940575633998021),(1461,68916815471344631917691028),(1462,1819512527668027438),(1467,633902378359595187678180262094),(1468,572024230469156911),(1474,9076870068535266394247),(1475,572019281996062807),(1476,130307430326404),(1480,463906499438460975),(1482,144296838723706290810476723457673614475268),(1483,1148554259388268664),(1484,88255422209552704338296836),(1486,140754200223897),(1489,12953255960),(1491,6494042136800291659911),(1492,137455128641756),(1493,118761551593620),(1494,1153058959735431388),(1497,135254360342681),(1498,1067410293070250052),(1499,1080989266169765993),(1501,7969808679346279424133),(1502,136905708208321),(1504,118757524643975),(1506,10201071640),(1507,14942245543610643791878),(1508,126455112474729),(1510,972895727750684820),(1511,8523427179288220205191),(1512,131952670613609),(1513,140754200436967),(1515,74357719601440902302277839),(1516,9076770979996407218326),(1518,572019281391935567),(1519,10810269458237556883522),(1520,468430991934488584),(1521,468429893161099300),(1523,140753327792316),(1524,55531042127892),(1526,52232909922324),(1528,7674566190327542120583),(1530,999920078052524177),(1531,121509860769844),(1532,132506520879292),(1534,9224480049372071608498),(1536,990910679573217413),(1537,16711876823),(1538,2040023),(1539,29139205824534),(1540,9445723876418863530172),(1541,140203907653852),(1542,32040297616812779986280454),(1544,140754603065534),(1545,132507057561732),(1546,990898033511383200),(1547,140204444664024),(1548,279807395833728110513388732462),(1549,125358352932996),(1551,463918596079673369),(1552,9445881516150320775343),(1553,9445881505701805949078),(1554,118761551708356),(1555,5704802357),(1556,17114693852),(1558,17114693845),(1559,990909030104211609),(1565,69826370822199),(1567,35737685082132),(1568,46733606690866),(1569,46733606707253),(1575,4169459613797343174701),(1576,981901280825409620),(1577,60480052568151),(1581,1153054011127783612),(1583,571992890830938160),(1584,4685981960860726730799),(1585,17593863929873),(1589,571992890830938144),(1590,2576128490155799620174094440783916),(1591,756683904383131668),(1592,9076798002144061571207),(1597,122105677222655503660146720),(1598,981897982155882520),(1599,9076838537839242788999),(1601,136905372795095),(1602,136905708339415),(1603,71636529450430094686429326),(1604,1085495068914892964),(1605,2040021),(1607,1153042465383120991),(1610,131956831363177),(1611,2213847997219260760069),(1613,77380144817425070427848873),(1615,1153054010523426989),(1616,17114800281),(1617,1121531562515169449),(1619,35735805804564),(1621,8892123361184792559752),(1622,118211795656857),(1623,116010624778388),(1627,47832447107091),(1629,7969961813278951940243),(1630,131956697145449),(1631,9445818454210262966432),(1633,382843355815747604),(1634,1148536116573946006),(1635,508963937866604583),(1638,999917878961823879),(1639,127008090284179),(1642,572017629976780822),(1643,382851053470777349),(1646,119860794368133),(1648,30830043577577798159613956),(1651,2150187977402165231818591191613446),(1653,32038674285319895036256262),(1655,887255859863134233),(1657,122105677222655503324528672),(1658,549710667369995814319500083332),(1661,633883637795466576114565398553),(1664,15089733919008555704326),(1665,1153058409174204585),(1666,74357498236005668642668679),(1669,8117526774614708363397),(1670,810731502656217112),(1671,391847256133115929),(1672,126457663250575),(1673,1026926276277772352),(1678,508967238012370989),(1679,2150098843603716468584700197396484),(1680,572019281391763503),(1681,17614360195764928077432756408097587204),(1683,135802303979653),(1684,972865490711109768),(1685,382835107062530056),(1687,1044961022799651021),(1691,1677901841),(1692,71335183677961894102401192),(1693,103907406004244),(1695,454910295635566617),(1696,990910129817387168),(1699,1639370194458222636),(1700,69826370871355),(1704,140753327849533),(1705,680113367083835445),(1706,1643850149081956356),(1707,571992890830938137),(1708,17248010304),(1712,17247895606),(1713,468412848717209605),(1714,140203236507823),(1716,1085497268072390852),(1719,51131653275669),(1721,981897982156111924),(1728,1035947774888738918),(1735,1153061708514443439),(1738,1143997876692230165),(1739,98966247743509),(1740,1148524019194282144),(1746,2028404388097684947838993942331398),(1750,1148524019194282137),(1751,14905446628856040955950),(1755,468430992873914404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48609085d90f01 0x13fe2ef8809145a 0x329a208c1670821 0x171e3fa85bf81aa) (w 0x17664058aef0d31 0x200c2edc1870e41 0x1e022f1c7f30fee 0x17643fa85e30822)) (q (w 0x1a64146830d0d3a 0x2fdc1fb44119016 0x1e8c34e88270832 0x202c34c864709ca) (w 0x116c25f81cc8bb3 0x331424d843b1b2e 0x6bc3fd85d90912 0x1a64272841101f2))) (q (q (w 0x16d2208c7a31016 0x17442fe8603044a 0x2b6452c873d084e 0x116c1f0836d0982) (w 0x3ec07f8be908ba 0x1a1c167854e87c3 0x1244324880110aa 0xf8430e843b0c42)) (q (w 0x200c3c08d9709ce 0xec3fd88070fee 0x28b43f98411070e 0x3e409085df1012) (w 0xf840b3895687c3 0x177c404838701f2 0xb5c0e8822887c3 0x139c18a85c910aa)))) (q (q (q (w 0x59c12b87f50736 0x20243f98411070e 0x21a114c1210bbe 0xf0c37986cd0542) (w 0x1f4c26084c30e32 0x11f2248c5cb0ba2 0x16d62fe8603044a 0xd2c553814b084a)) (q (w 0x335461d830d0636 0x1ad43eb828f0922 0x18c03680670306 0x4ac09487f50ebe) (w 0x1e046cb85bf1a6e 0x200c3d183e10452 0xec3fd88070fee 0x28b43f98411070e))) (q (q (w 0x8a609085df1012 0x25721f0c19113f1 0x250425981c5136a 0xd8c4dd87d70ebe) (w 0x10941da83af00de 0xe1427381970a22 0x8a41cb8bf7073a 0x13fc1c3803b0ff6)) (q (w 0x124635a85df1012 0xe1c01d87fb0b8e 0x25722dfc5df1012 0x17043b38d73029a) (w 0x15fc29e8539038a 0xe5c1b189bb0a3a 0x1fec3eb8229073a 0x177c40483870076))))) (q (q (q (q (w 0x1b4566845c829b 0xecc1fe85d10852 0x3fc0a6852f075e 0x200c24887f50b7e) (w 0x150c11483850fee 0xe1c01d87fb08e2 0x484403841109fe 0x5362ef88090fe6)) (q (w 0x10942158a0b0a19 0x59c114839717ee 0x201c0a6878109ce 0x177c40483870242) (w 0x484341880687fb 0x1e0412b87f5062a 0x177c4048387029a 0x16e2248c4110fe6))) (q (q (w 0x14741b1843907da 0xe141fe83af1376 0x1fec27384910a1a 0x2fdc27f81210076) (w 0x177c4048387072e 0x5343c081670452 0x257415586ee87db 0x124428683ed0966)) (q (w 0xff41d789bb0a3a 0x5343c0816709ce 0x19241cb87fb17ee 0x202427f83870076) (w 0x53611483850bbe 0x186c112883308f9 0x30ec47f85fd198e 0x200c04f85530a9a)))) (q (q (q (w 0x20041c288070fe6 0x534511841110aa 0x10942ef88090242 0x1ecc2aa409f8452) (w 0x1f5c20787a3076a 0x1ff404f875f084a 0x153430d8687074a 0x200442a8229070a)) (q (w 0x484208814d1446 0x27e3f985df1012 0x95c2888d97160d 0x65c01d87fb0d6a) (w 0xe943fa84d30ffa 0x18843438833145e 0x288c04f854d0c36 0xe140a6880110aa))) (q (q (w 0x48440384110452 0xee2ef88090fe6 0x256a04fc41b1a21 0x8c430a41218d62) (w 0x13a42f2842f0d26 0x298c26384cf16ae 0x197c3dd898b0b6e 0x59e4ac803a829b)) (q (w 0x262a114c3050075 0x2d5a118c4c70cc2 0x1c21c3c4c7099e 0x154441e407189be) (w 0xbb408f83050076 0x137c2748b5687db 0x84c0a4801487fb 0xa7c18c82da8293)))))) (q (q (q (q (q (w 0x1ac44b0429f8cb6 0xc6600f874285b7 0x10464548bdd18d9 0x199219dc33b145d) (w 0x112c55081f301ce 0x106e08b869e81cf 0x3b609a813301d9 0x2b42099c28b0bd9)) (q (w 0x2ef418286af144e 0x74c1238252826b 0x91e18d824b0bae 0x21a2129cb0104a5) (w 0x11f600f828b81ee 0x232c16a82491a45 0x36c36342498532 0x21ec07b886c8923))) (q (q (w 0x137e1b189888967 0x13a643880f710c5 0x21ba27fc5bd10e1 0x17145d643198632) (w 0xca2297c42d05fa 0x1546529849f0932 0x155635684990529 0x7ba1bdc37b001d)) (q (w 0x20542ba802b125e 0x127c25284991026 0x13e440f8551102e 0x7be497870e8057) (w 0x154640b89bd0d9e 0x2f4c015c02b0fb1 0x17841cb855c8b73 0xac35585b88abb)))) (q (q (q (w 0xa9c07482c68057 0x16f6156800a8b73 0x16fe0ee827903f5 0x1b2a2e3c7490f15) (w 0x87c44c8107004a 0xb5465b82b5056e 0x9614c80031326 0x161432089ef0b8d)) (q (w 0x41c1cf878a820f 0x129427c41078c82 0x41e08384550de2 0xc4a1eac57507a9) (w 0x126427c43138092 0xc4c1684107820e 0x1812189c29905a6 0x41c3bf45c7961e))) (q (q (w 0x641068218820f 0x133c266800f002a 0x41e4998106841b 0xea2ecc83d0075) (w 0xc0c51045df959e 0xb0c01d43039452 0x178e12183368587 0x1f8a2f2c36b0fc1)) (q (w 0x13e439945ed8156 0x3c401c8cae8c17 0x169c305803995ee 0x185e32086508c17) (w 0x182c24a84f90bd9 0x18ec2318080892b 0x118e24a803a8103 0x2b405382330119))))) (q (q (q (q (w 0x29e00a869a811b 0x2ec07884f306b9 0x134433787e3014e 0x2bf427c80ab0992) (w 0x160436e865114a6 0x1f8a05dc6410ca6 0x13e405d80ab0896 0x29a055c03b08c6)) (q (w 0xc06440a78032 0x1f942f281070aca 0x2ac27c87e10afa 0x41c3f0811f0e1a) (w 0x1f6c0c384f90156 0x1222055c4f9020e 0x2ac4bd40bb80b6 0x32632c845e8157))) (q (q (w 0x16e1cb805b0839 0x2ae01d81350155 0x2aa05dc2370175 0x4d624c80ab919e) (w 0x3dc3f185850c9d 0x4d609a86410d5a 0x4d43f085850f71 0x126441541358c82)) (q (w 0x17ac278897c8467 0x2ac24f8134846f 0xf742ab82328157 0xab452a849f042a) (w 0xac0558107023e 0xf2c1c388be8057 0x185c24c802a8157 0x41e2ab882a8057)))) (q (q (q (w 0x1a3415784170a29 0x90406f4135833a 0x8ce2a181d1181a 0xaa157c19709a9) (w 0x2e41ad402b8d5a 0x2e62338c01097a 0x16fa1aec0f90d3d 0x82c0ee8279039e)) (q (w 0x1a440428692839f 0x139424c86a30c7e 0x8f42588170810b 0xb20b8c4e502ae) (w 0xb63f684d309da 0x1984264818108d1 0x1144277899a8303 0x1076407803a87bb))) (q (q (w 0x1b12181c3030075 0x1b42223c627088e 0x72c04c80f314f6 0x3ce35c849f065e) (w 0x3cc35c892d0429 0xe2c2b780a081e7 0xac3f385cb0fb2 0x1aec518863f0fe2)) (q (w 0x3cc3f680f70fc2 0xfc0418d288143 0x144c5228431012e 0x2b4c233403f8a1e) (w 0xfa228ca450107 0x1dfc557845109d6 0x18b432a85910142 0x1f84518849f0132))))))) (q (q (q (q (q (q (w 0x3cc3f6802b01ee 0x1f8a01fc1970d76 0x290201fc03f146a 0x2c4430140a18792) (w 0x22c420c897c81e7 0x5aa1e4c64709e2 0x114601f87ef15de 0x1fc2231cacb0075)) (q (w 0x2d841a4445188a2 0xf643684495869a 0x132614a86d0897b 0x188c31085231399) (w 0x2fc19644d181b6 0x12c0b444ef9792 0x1f9c01587ee82d3 0x125c0c88bcc89e3))) (q (q (w 0x133c65f44979092 0xb6a279ca4f0da2 0xc142ec42db8866 0x16ec386867b05da) (w 0x1d2a182c7d9099e 0x13040d283c30306 0x62c3e984bf0986 0x1dfc3f487dd0e1a)) (q (w 0x13e63ec84e307f6 0x3ca153c2a70075 0x7c43240f38ba6 0x19f439488408a47) (w 0x105c47a457d8f6e 0x21b46d683cb0016 0x5a400f87b70afa 0x1acc0ad400b8096)))) (q (q (q (w 0x5a61158a8e82b7 0x14160c380d30a09 0xea08ec4350239 0xb0401d41bd837a) (w 0xb16162803a8583 0xea077c0ef0075 0xb2401d42c7858e 0x396072803a8593)) (q (w 0xea074c0e90075 0x3c401d40eb81d6 0x7060e0803a81e3 0xea152c2a50075) (w 0x70c01d43018602 0x7260e4803a8387 0xea155c2ad0555 0x8bc01d457d94b6))) (q (q (w 0x16064c1803a845f 0xea2c2ca430075 0x29c401d45bf950e 0x17ae53b803a8bb3) (w 0xea2f6cad10075 0x2cbc01d460b9662 0x18b658f803a8c2f 0xea31cc94b0075)) (q (w 0x30bc01d464195c6 0x194e656803a8ca3 0xea32ac7a90075 0x245c01d45618ac2) (w 0x1a6664f803a8d07 0xea34dccbb0075 0x342c01d469f9776 0x7de0fb803a8d47))))) (q (q (q (q (w 0xea355cd270075 0x1e1c01d46b99356 0x1b1636a803a8d77 0xea353c6a70075) (w 0x16a401d46c796be 0x1b3e433803a8b53 0x34e2315c62b0075 0xe8401d46d5855a)) (q (w 0x71e0e3803a8743 0x25ba379c2ad14a9 0xfbc01d470f855a 0x1c66156884087df) (w 0xca390c2ad1a19 0x75c01d4033855a 0x336066803a83af 0xea39ecad50075))) (q (q (w 0xab447e415182a2 0x80615682008e87 0xea38fc71f0075 0x1ca401d45a78b4e) (w 0x17e62fc803a8e53 0xea0f3c1e70075 0xb7c01d42e785ce 0x1d26156881c85bf)) (q (w 0xea3afccaf0075 0x11e401d47658eca 0x7be15681ee88f3 0xea2dcc5b90075) (w 0xab42a840ed81da 0xf561ea803a8aa3 0xea040c0810075 0xab40e740398072)))) (q (q (q (w 0x2c0429682ca8077 0x73e0c3831512a2 0xab61b9896316b9 0xdce22e86251399) (w 0x1d9e435802b10c5 0x1e343dd817b0fc5 0x12fc1c383fb07f2 0x5ee42f88730652)) (q (w 0x1e0635a82290561 0x5ec35a87bb0561 0x1eec0bd8781053a 0x5ee0cb832910be) (w 0x1cba14ec40908bd 0xfb41a742b180de 0xa4440a86bd032e 0x23340bd43ed90ee))) (q (q (w 0xfb43c6472f90ee 0xada1f6c7e30e5e 0x16ac102472f8a82 0x1eec58547818cea) (w 0x1e8e158876a8f0f 0x178a3c3c7870fc5 0x21c22f1c0251132 0xb323d4c76701ee)) (q (w 0xb363f187e10e1a 0x20e249844b0105 0x2a8405b8c710639 0x1394323844b03e6) (w 0x1a320d7c493035e 0xda4435468d8d7a 0xc54098886c86d3 0x2c4144131861a)))))) (q (q (q (q (q (w 0x14bc3f041318262 0x1edc55b857910d2 0x2c35a88630ece 0x2e3b3886310be) (w 0x4fa0b6c16d0259 0x1cb426c47b38caa 0x189c34484ad0892 0x7cc60981ea8893)) (q (w 0xa46b144ad8f62 0x20f448d8227172a 0x175c2ce82990006 0x1b041ba472d8cb6) (w 0x261c0da83748d83 0x1afc5ca87110d82 0x1cb406d80d70246 0x167414c80030cb6))) (q (q (w 0x1c9c5b641b58bae 0x1a24457843f09b2 0x151c0da86270892 0x343c0ea85450a96) (w 0x167414c89931196 0x4e20dac5d70baa 0xca22a2c4711616 0x289420a4547803e)) (q (w 0xa44147881f0ec2 0x1e9c0cb8aa70696 0x94440687d90d6a 0x90418b831b048a) (w 0x1eac2cd4415861a 0x175627381f30926 0x329a270c4e509c1 0x26cc52545d78186)))) (q (q (q (w 0x23e224ac6b3092a 0x1b0614c82d501f2 0x322c388cc4310bd 0x1ec643c872d902a) (w 0x12942ee83b10ed5 0x21dc01588710b96 0xec6650887b16aa 0x12941d8825d08f1)) (q (w 0x21e43d887e310de 0x1ec63c3882a8763 0x162c54943b18762 0x21e425283b10fc6) (w 0x93412889928763 0x21ec3dd8d98849b 0x19c435142518fc6 0x17ac3af837d019a))) (q (q (w 0x12840a040cd8386 0x158403c80cd12da 0x33607787e30c72 0x2320a0c2a70585) (w 0x140433b85c10a12 0x23c5e08097070e 0x1f4a039c18d00e6 0x18142e687411a8e)) (q (w 0x10ac25a82730e02 0xbe4039876b1722 0x104438887705e2 0x18d42b2857f0b12) (w 0x30c23c8815052e 0x176416087650cba 0x1f8c0e186390ac2 0x217c28f887305da))))) (q (q (q (q (w 0x162443b4073819a 0x23613582730406 0x1dac047895308e5 0xcdc0c18189061a) (w 0x2dda17cc32f067e 0x8fc558899703ee 0x13ec21a84310476 0x2b405284d70a12)) (q (w 0x15c2c4818d1782 0x2e9c0fc82030ed6 0x2f3c17c826b011a 0x334075847912da) (w 0x1e40e18073065e 0x2d8c17440578ac2 0x2340fc876b03a2 0x20542b0807904d6))) (q (q (w 0x70c02b82c5052e 0x24544c281f8811b 0x1dac0c4833e831b 0x1cc3dd80f9031a) (w 0xa5c40a856100f2 0x70c02b82c5054a 0x1f3409d418d811a 0x1cc02b808d031a)) (q (w 0x15e3f1856100f2 0x15c41580cd02f5 0x1ce56681ec80af 0x542046c3ed1055) (w 0x183c2c040cd832e 0x1acc1b8413b8cde 0xefc36841518d02 0x6365e4832d09de)))) (q (q (q (w 0x45424b805111bd 0xc720f6c49309ce 0x13746008469016e 0x192452285a50426) (w 0x2f245e884ef031a 0x2de249844b0f3e 0x4a41f981831021 0x1a3465387da831b)) (q (w 0x124c1f9818d148a 0x124c225846c831b 0x1dfc07c818d03ef 0x2fd20c6c4e703da) (w 0xebc4e88213884a 0x133423383630766 0x124c2258489070a 0x6340f6877f016e))) (q (q (w 0xd8c1f4418d89ce 0x112c31484670172 0x2f463881808173 0x109421a80a70172) (w 0x4a41f981831a82 0x2914249844b0f3e 0x1d7205cc4e70186 0xd8c53a83af0426)) (q (w 0x3e4244838508ce 0x124c22584e70172 0x1dfc05b8a450fda 0x112c550818d03da) (w 0x6543e240b98926 0x13341b18a750eba 0x6343f680b903d6 0x124c0f6877f016e)))))))) (q (q (q (q (q (q (q (w 0x2e61b18a74816f 0x2c3205bc0b702d5 0x2dc051416b8b56 0x19dc23f87d88147) (w 0x95c35a86410efe 0x195c05bc0a30fc2 0x6363f18a2f0303 0x19f42e580590d15)) (q (w 0xad411585fe83db 0xcda109c2f504e2 0x8fe13885ff045a 0x3dc0c681ed0fb5) (w 0x16520c6c0a30fc2 0x16434441ed894a 0x19f42db8ba90cae 0x2362138c18d0fda))) (q (q (w 0x95c4c5830509f2 0xad635e80a30fc2 0x1fb42a18bc90e16 0xfc3f780a3031a) (w 0x1b420c6c2710fb6 0x13941fb42718b82 0x1e7c10a869d0c8e 0xbe63f882158146)) (q (w 0xc5c690418d831a 0x1f6c0e58c14862f 0x1e7c45782ed05ee 0x1dfc05187e10fb2) (w 0x16ac21285c6863b 0x195c33d85110d12 0x11721b8c0b70d6a 0x17446708a5901b2)))) (q (q (q (w 0x22a457086590092 0x24444bc89770d16 0x1f743f4831700b2 0x1f643f880a30fc2) (w 0x72c114837081b3 0x139c18e80d90fb6 0x1c2c3bf82150fe2 0x1fbc05187ed0dea)) (q (w 0x3660c687e70056 0x1cf218ec6b10a21 0xd14090874904b6 0x14742bd8d2f0d62) (w 0x35a401e837f0243 0x28c3cf85b707ce 0x3660c687e701b2 0x126c35881210991))) (q (q (w 0x1e7c07b87e3017e 0x6343f380a30fc2 0x95c06c412181b2 0x28c09086f50e16) (w 0x6343f3802b0fde 0xe5c25e86fc86e3 0x7642d285630dda 0x19642e485d103a2)) (q (w 0x1a2c1a080f90092 0x1644bb83171222 0x1f6c10a849b0fe2 0x14743ee87e906e2) (w 0x1bd4385864901b2 0x1fbc05181210fda 0x1f640c687e70056 0x2dc4b887da81b3))))) (q (q (q (q (w 0x1b443778661052e 0xbe4324851d0b82 0xe5c2ad81d10fb2 0x486324851d0ab2) (w 0xecc215806314cd 0x97c3f686f5075e 0xac0f1805f04aa 0x15641c2855b170a)) (q (w 0xd8c01b803d0dca 0x28c09085390a76 0x2fe201ec6490a3a 0x6c41b9405f8e1e) (w 0x36c29c853b06c6 0x16ac22185fc8243 0x1fa406d8bed0242 0x63605187e10fba))) (q (q (w 0x82c2fe85ab0da9 0x1f1428685f5084a 0x1f6c25a875d0332 0x6343bf849b04ae) (w 0x85402f87ed0dea 0x147423880d909a6 0x17e01e85c90056 0x3e467a85a503cd)) (q (w 0x16c3ed839d0736 0x1e7c24d82570176 0x1f642e486490a3a 0x1fb437a823e80b7) (w 0x3fc4b8898b0466 0x20cc1cd861f0cae 0x30ec28e87e900b2 0xac3ec82150fe2)))) (q (q (q (w 0x19842f782708177 0x1ad405b83ef0cf6 0x1dfc05d87db0452 0x8540e387f100b6) (w 0x147406c84d30f3e 0x17c01e85c90c92 0x30c0e4860a807b 0x33744e883f31a56)) (q (w 0x1ad405b85110cc2 0x1f8406c84d30396 0x1ccc3bf832f0146 0x3e408a81190236) (w 0x1bbc0f3859a80b7 0x7442b183970906 0xb4c16b85c9052e 0x1f6c02c839b04c6))) (q (q (w 0x134c3cf80f900b6 0x19f4324851d01b2 0x1d3a02dc7d905f2 0x1f743f4805f830e) (w 0x1dfa05dc7db0fb2 0x33d405d81198936 0x158c1ce839703ce 0x172414b81d10dde)) (q (w 0xe6c13182d305ae 0x147406c84d30f3e 0xf42bd87ed0c92 0x1f6c02c805b0fb2) (w 0x79a05dc2f90cfa 0x122424585a5072e 0x364269879f0936 0x46e02d86490a3a)))))) (q (q (q (q (q (w 0x6360c38239039d 0x1dfc0e4cae101fe 0x1f643ee87e90236 0xbe433e87db00b2) (w 0x28c3f08c430176 0x1bf205dc7db0fb2 0x7643768359138e 0x46e16882d30092)) (q (w 0x30c16386b50a65 0x36405187e117da 0x8a416141cf8452 0x62c12b877e83b3) (w 0x764061845d14b2 0xa843438409039e 0x1fa414b861f0c4a 0x28c3f0803d01b2))) (q (q (w 0x73e05d87d905f2 0x2b142e083970da1 0x1bbc35a80b70cf6 0x2ec11486490a3a) (w 0xbe40e782d103a2 0x18d432041cf8fb2 0xc4a0e7c0bb039e 0xf6408d41d981b6)) (q (w 0x2de41cb84090da2 0x6043308ac50d0e 0xa644c981d1016e 0x147c3ee87e9039e) (w 0x15ec3f6854301b2 0xbe405187e1007a 0x1dfa01ec0bb0fb2 0x1f8435a82570f42)))) (q (q (q (w 0x24f205bc7d90146 0x1ad4114834b04b2 0x1e7c0e5817f016e 0x2ec197805b09a6) (w 0xf601e80d9061a 0x180c2fe82250ded 0x117c26c84290e56 0x2de24d83de80b7)) (q (w 0x11c43ee87e900b5 0x1c3202dc5cb0ade 0x1094215875d016e 0x1f8406c8bed09a6) (w 0x8941a940bb8146 0x2ec301811b8bfa 0x172c2b7805b077a 0xf43f3851f01b2))) (q (q (w 0x109c08d86da80b7 0x36428f805b0772 0xf43f385cb0ade 0x172c61d87d880b7) (w 0x331c035411b8fce 0x117a079c5cb01e6 0x3cc1ff84290176 0x15bc23887dd0fd2)) (q (w 0xf408d805b0fce 0x384084405b81b2 0x3104312859e8177 0x1f1c134411b81c2) (w 0x60631984870a16 0x1c340c38a7f18dd 0x1f6c0c0849b0efe 0x262c15a88dd0cc2))))) (q (q (q (q (w 0x36426985b70d62 0x1f8401e805b0fda 0x313c36d403d8146 0xf417c405b87fe) (w 0xf605187e1040e 0xb8a06cc0a303e1 0x4540d58453013e 0x1f8c321846f1766)) (q (w 0xfca0c0c02b01b2 0x1b4424482a301f2 0xfac289802b04d2 0x81c2aa86ad0932) (w 0x81a0e5c0a30fc2 0x1c340e541cf8b0e 0x28c3f081810efe 0x1dfc0c382cc8303))) (q (q (w 0x1f6c051858703da 0xb43f141cb807e 0x72c273802b0fce 0x65425a875c805b) (w 0x1f6c01587e70b96 0x5c4042403f807e 0x190c326803f0fe2 0x29bc3f685030a0e)) (q (w 0x28c3f082070056 0x1f840168181039e 0x1382016c03d0146 0xce40c181870232) (w 0x1f8c146869d061a 0xfe05187e101ee 0xe1435886070fd9 0x6243ae81ab0546)))) (q (q (q (w 0x3dc3f1849b0672 0x5fa042c0a30fc2 0x1640424119813e 0xfc3f887e71792) (w 0xe5c0d5403f8da2 0x1f8407b87e3010b 0x133c26386d10146 0x64401f4171807a)) (q (w 0xf426784c702e2 0x1f4a01fc02d0fde 0x61c094812f0086 0xfc0b8c77f0e1a) (w 0x28c3f084bf0fd2 0x133c26386d107f6 0xfe43ec403f807a 0x1f8c3f482570efe))) (q (q (w 0x5fe05187e101ee 0x28c3f087e902e1 0x1b441fd817f0fb6 0xf425f84cf098e) (w 0x1ccc31d846282e3 0xf0434e81110792 0xcf20c0c4e30936 0x1d7420f818900b2)) (q (w 0x64427982a30fda 0xf426784c70da2 0x1f8407b87e30936 0x74454041cb8146) (w 0xe6c16b87e70b92 0x1f6402c80f909b6 0x3dc3f1849b0912 0x73e05187e10fe2))))))) (q (q (q (q (q (q (w 0xe5c3f380590c0d 0x1fb437a81cf070a 0x6043f881cb0d62 0xfc17682f702e2) (w 0xfec271817f0fb6 0x1f8c26784c70da2 0x28c3f0802d01ee 0x2f7a016c03d097e)) (q (w 0xa40dd843f06ca 0x36c248845b08c2 0x264c02488ca807b 0x11841ed8022807f) (w 0x2edc2b384f08047 0x1263f6802d0fca 0x19645ac84ab0d09 0x17f4301826f1832))) (q (q (w 0x33c36640599a92 0x149c01083e51732 0x1564371851717c6 0x1a5c32487150e2e) (w 0x1642e485cb0fce 0xedc1d78047070a 0x28c3f087dd0fd2 0xb43f2857508e2)) (q (w 0x33e27380b680b3 0x19e2071c0e30559 0x5c632b861b176a 0x13ca0e5c22d0a35) (w 0x15ac27841cf852a 0x78e01687e5065a 0x401083950971 0x1bf437487151732)))) (q (q (q (w 0x18845f1843f0786 0xb42c88c848043 0xac06c87e30c86 0x6440ca821083cf) (w 0x1f8c24c81cf0306 0x7b60f386b701b2 0x1adc0f68b9d0e19 0x3643f180a30fc2)) (q (w 0x2d746aa41e783ce 0x189422085b30c82 0x2fa426386610986 0x1f6436889c90316) (w 0xc143bf870d09f2 0x3643f187dd04ae 0x1f940f185e50bee 0x7b605187e1005a))) (q (q (w 0x73a0f8c0d5108d 0x7c43bf849b0322 0x78c0f687db091a 0xb43f287dd0bca) (w 0x3643f180a30fc2 0x60410641cf8d62 0xf4413283f70b02 0x139411e828d0d3a)) (q (w 0x126c3f6879f0c8e 0x179424681f10efe 0xb43f281cf0092 0x1f8c3ee80a30fc2) (w 0x19bc1ea418181b2 0x66405b82a3097e 0x164212842b0eba 0x165c3f683fb09c6))))) (q (q (q (q (w 0x12340f8877f0936 0x1f940e780490bca 0x1f7405187e1005a 0x6043f880d90fc6) (w 0x131c10640b783ce 0x12d42e8805883c7 0x1fb406c87e30856 0xb42cb87e50bca)) (q (w 0x1fc40e780490146 0xeba02cc1e70302 0x1dfc06c87e30f4a 0x1242f2848d03e2) (w 0x1f8401687e5039e 0x33a0c0c7dd0146 0x1643ae8181084a 0x7c43bf80b703c6))) (q (q (w 0x1f943ee85e5091a 0x1f8c05187e1005a 0x73c02487ed01b2 0x12fc0ce87c280b3) (w 0x10ac0bf875d0d6a 0x3643f18425084e 0x73c3f680590fb6 0x2b343ca8bdc816f)) (q (w 0x27240368be90986 0x1f843f4877f0e1a 0xedc02387ed0146 0x1f6c22880b7075e) (w 0x12401687e500b2 0x3643f18257039e 0x1f942f280590fb6 0x29a016c0a3005a)))) (q (q (q (w 0x133c26387d307f6 0x133c4a14047897e 0x115407b817a8093 0x28e13c802c80b3) (w 0x68205bc7430911 0x33e35a84cd032e 0x1c242b785490769 0x1c94288889f084a)) (q (w 0x1bcc447838b04da 0x68c1e783c510f2 0x127c24986b5099a 0x1c6a06cc197019e) (w 0xac43b5817f89d6 0x133435a80d9003e 0x33e0cb80cf0926 0x142c234840f016d))) (q (q (w 0x138c0f9844b0926 0x322c3cc801f0f1a 0x1ad426681a3019e 0x5ec1978544816f) (w 0xb412b80590f6e 0xf9206cc0b7019f 0x38c01f818181c2 0x1e3c186836b0be2)) (q (w 0x19fc57387910f2e 0xfec35a83cb0d1e 0x138c3c5877d0f26 0x68e05b80d90de2) (w 0x38c102863d0301 0x24aa071c2990a32 0x43e984c10986 0xbec36486e10376)))))) (q (q (q (q (q (w 0x38414d891b05e6 0x38c000c7930006 0x1e4c1fd8299048e 0x2dc3c581a30f36) (w 0x105400040e381b2 0x15fc2af81d105a2 0xfec14c878f0a3a 0x384211829a8003)) (q (w 0xe5c000818186d6 0x1e6c07187910c92 0x1e2c35a802d0346 0x605b80d90de2) (w 0x1e3c3c880bf0f2d 0x42bb85710af2 0x605b80d90de2 0x2dc3788c050f31))) (q (q (w 0x340c01640bf8002 0x21b45c3886101b3 0x12941b4896510d2 0x1641d8871d0016) (w 0x1ad400080bf04ae 0x2c2c0164001816e 0x1c7405fc2170017 0x1f4400540e3816e)) (q (w 0x38e0718c050347 0x6ee07b8c050f0d 0x2c2a005c7b70015 0x73e01680b70f6e) (w 0x1dc20f3c6b514ad 0x36c02381ed8562 0xbb40f3818b182a 0x36c14c85f7056e)))) (q (q (q (w 0x1dd2102c001039e 0x79a103c0010562 0x1254103843104fe 0xf5a0f3c3c5040a) (w 0x2dc0f3800d06fe 0x1ca05bc197078a 0x6dc2d18b4d1676 0x3382039c36b09a2)) (q (w 0x29d42e981b506da 0x1db44f4899315c2 0x109421885ab061a 0x144433d8883046a) (w 0x221c1d484bf034a 0xbb40c5807310fe 0x1ad400182b71236 0x138c06d83c50532))) (q (q (w 0x405b8aef032e 0x38c0e7805907f6 0x1b9c2f08a888003 0x42b28875197a) (w 0x607186b5016e 0x2de65e86e70689 0x38e4ae82ab0ddd 0x69601686dd1615)) (q (w 0x27d401dc03b026d 0xd142bb8b45098e 0x42b2802d0522 0xb414883450b32) (w 0x360209bc1a50aca 0xd1409b88750462 0x159400081a50522 0x21da09bc02d0ae2))))) (q (q (q (q (w 0x6d600f831902e6 0xa5401980b716d1 0x6d412b81eb0926 0x15dc2bc802d026e) (w 0x2de2b280010d6a 0x227c44782fd0059 0x53c2ba856b0ce6 0xcc3d788851712)) (q (w 0x124c34a82950fa2 0x1ad426681eb03e6 0x360209bc2570aca 0xea0a7c7af0056) (w 0x131c2aa888f0fa2 0x405b856b029e 0xee2b28291068a 0xb20dacc831109))) (q (q (w 0x2dc2b281b50076 0xd141bd837e8077 0x19cc14081510cc2 0x161c2db87d110ae) (w 0x4dc2b286b50076 0x1bd201dc001016e 0x28d401d86dd1616 0x15d40dd88688077)) (q (w 0x2dc36f8c8b0e8a 0x2c2c53741378076 0x3f20a8c6dd0056 0x16f4216819b0942) (w 0x1bd443c856f111e 0x54438e8857113e 0x435a86dd026e 0x3f605b803b0aca)))) (q (q (q (w 0x1c7442b8c9b0d01 0x5cc20641378d6a 0x4de2b28137005a 0x546148838d1615) (w 0x12842de41b581fa 0x1ebc2b5875b111e 0x6d438e8879110a 0x159435a8291068a)) (q (w 0x2dc01d80fd026e 0x33ea01dc02d0002 0x5443e888e9063e 0xa4414c86b5065e) (w 0x3dc20b815b005a 0x1e6205bc7870002 0x1e1c07b80b702de 0x2d540ba871c816f))) (q (q (w 0x2de01680b70336 0x1f4419788e90929 0x4de0d3802c81fb 0xaba05bc0b701fa) (w 0x3843c540fd8d6a 0xbb441e80e181a6 0x1ad426785bb0cf6 0x56e1a38c5082a3)) (q (w 0xd8c1b587730e6d 0x11840078019002a 0xd3a0b7c4bf098e 0x5bc33d85110c1a) (w 0xbb40d8819709ce 0x1ad445780db1386 0x6043c7416f8002 0x31f42638661175a))))))))) (q (q (q (q (q (q (q (q (w 0xec00086b502de 0x1ad40a8815b00b2 0x2dc06780b70002 0xcc07e83668077) (w 0xfb42258493052a 0x2dc01d801f119a 0x600086b50bee 0x23b43944033834a)) (q (w 0x2f5a019c0330077 0x70416440598826 0xc54524886c816f 0x3dc1c58481061a) (w 0x21ec48e8a38819f 0x1e0207ec30d062a 0x1e020a8c56b0cbe 0x192c3d4815b8ad6))) (q (q (w 0x22e443b416f8056 0x5bc3148657096e 0x217c07e815110f6 0x1ea40198755019e) (w 0x3f6015864b1916 0x1bc45aa85ed073d 0x3f6645874501fa 0x131c10c80970799)) (q (w 0x19dc33a80e50b76 0x18a434186ab0bda 0xa9c0e0819e82a3 0x3dc32a82c30592) (w 0x25c20b8b5282df 0x60607b816f068e 0xdac2ef840b0af9 0x75c0c880948337)))) (q (q (q (w 0xb0446a84ff09a6 0x12ec18a8b870d12 0x19dc43686350cae 0xcc3aa84571226) (w 0x25c0f1409590be 0x440048869012a 0x66c42f816f0302 0x1c74378857702a2)) (q (w 0x78407e87550e8a 0x7c3cc40098066 0x19dc31986510f1a 0x2607e8009099a) (w 0x14a40d885d70c2d 0xbf2008c2d30c46 0x15ac36f888f0d32 0x221445183150022))) (q (q (w 0x7c08187d1106e 0x2b840c640118cee 0xc5404ac1870b26 0x21cc415887b012f) (w 0x2f9c4b385ab0022 0x3f40198003099a 0xdac0f840118012 0x1d542bb800310be)) (q (w 0x47464741518066 0x21b432b86611222 0x21b20c0c9130cee 0x164c062818d0776) (w 0x131c08e8187142e 0x40c46087690302 0x129c0a880f70a46 0x443aa87450e3a))))) (q (q (q (q (w 0xc07e8009023e 0x52c04e40098066 0x86c3b4401182be 0x77c27e85090022) (w 0x64403b811304ba 0x3dc3aa869d02de 0x1ab438e86b108fa 0x1bc4081805e8023)) (q (w 0x11f45c384ff0022 0x1ac400180f70a46 0x1d5434e84b3062a 0x46356871d0066) (w 0x1a1c45c85d10041 0x130c6b7817117d2 0x21dc1b583d5097e 0xc54008885f10e6))) (q (q (w 0x1d1438e85770966 0x1ac401980030eaa 0x4600486ad0d3a 0x8638f863b0ca1) (w 0x21ec18a80950f19 0xcc00188731056 0xb5c29b832280bf 0x254413781870006)) (q (w 0x2560c383150206 0x225c41b88a3113e 0x8402f801f0f32 0x1ab434e8011099a) (w 0x2601980090d62 0x1e6441b8d571145 0x11f404a86f08023 0x7c09c84b30a46)))) (q (q (q (w 0x1ac4356869d0022 0x21a2010c0f70066 0x18c0ca811d050a 0x4b40b683470646) (w 0x40c2c085930612 0x148c37887b7030e 0xcc001801f0272 0x1a84436405f81ee)) (q (w 0xe8445140958e3a 0x2542668c8b0fa2 0x1bc204ac2cb062a 0x322c44f405380a6) (w 0xbb404a409d90d2 0x1e2204ac0f7013a 0x444f58777032a 0x17dc01984cd1916))) (q (q (w 0x1c7406787668023 0x14c07b80950022 0x24176802100be 0x14e64588368023) (w 0x8402f80111052 0x24176803301ee 0x8607d82388023 0x308443b8c7b0646)) (q (w 0xc5443d869d09da 0x9042c98339061a 0x20ac3c68581030e 0xc00888730f76) (w 0x4600482ed0066 0x25b42c782610d71 0x308c4798c210d26 0xc5443d869d09da)))))) (q (q (q (q (q (w 0xec4325882b061a 0x1a7a02fc1910066 0x25611d80a10a12 0x10d443b81e3014e) (w 0x2940a58cab0862 0x9ac3b5807f0122 0x17c19c83370312 0x1604176882b0322)) (q (w 0xcc008811f03c2 0x78c04a405f8012 0x10c421a811d08fa 0x244052814b1956) (w 0x7c3b4807f122a 0x24607b85810602 0x248438e84a10bb9 0x19542ee40958eee))) (q (q (w 0x322c252876904ba 0x60c0c48091012a 0x9741af409581ee 0x128432880390b4e) (w 0x235409f4039899a 0x18bc32a81910b0a 0x1c74252839f04ba 0x4408f81e10072)) (q (w 0xe602f80f70066 0x1a742768d8f08f9 0xc5404884b304e6 0x160417683390322) (w 0xcc08f81e1012a 0xbb401c833f003e 0x47c0f0805f012a 0x2600480110066)))) (q (q (q (w 0x24414813900a5 0x26019805f01ee 0x223a008c0530ea9 0xe64518719170e) (w 0x227c01c81cd1579 0xe644287d1099a 0x1e64029c10306f1 0xe601c81b300bf)) (q (w 0x322c01c84a100bd 0xec42ab878c8073 0x44004803900bf 0x1ab406740398066) (w 0x21b418a83428123 0x21a404886f11942 0xac3d4805f01ee 0xdac107405f8e3a))) (q (q (w 0xdac06d848f0ad6 0x2d54378809110be 0xac35687a900be 0x4401c87450e3a) (w 0x1ca008c0090066 0xdac69f89c30802 0xe614c85190c7a 0x2b84224865b1729)) (q (w 0x6dc616887b062a 0x1f7c6db84010b56 0x1464439821f0006 0xcc19582991722) (w 0x17e2bb803910be 0x1b2c1f18daf0359 0x21cc00188cb15c2 0x259c0638d3a80e7))))) (q (q (q (q (w 0xc54187887b172a 0x217c02f836f00e6 0x21cc10f80030072 0x18f4019832b1722) (w 0xe62bb82990a32 0x217c5d580c3187d 0x17e1b1836b090a 0x9ac03c858f03f9)) (q (w 0x2324239844f0d62 0x13342508c2d1542 0xc3c18940738c96 0x1cc42f84070df6) (w 0x30c4c082b303a2 0x16ac0d881b7187e 0x1e3402f87df1b6e 0x14645c8863d0072))) (q (q (w 0xa6410f80030a86 0xcc2bb832b0012 0xe600888730632 0xcc2bb8c430655) (w 0xacc582867880e7 0xfc606409185da 0x11cc18a865b0486 0x1484616862710f6)) (q (w 0x21cc14c80330b56 0x27601f8ce0812b 0x21ec43b831518c2 0xcac0018c2d1752) (w 0x272050c4cd0066 0x21ec23983150486 0x2841f88b570796 0x13fc019832b0006)))) (q (q (q (w 0x140598ce6813b 0x6dc04e40058532 0x2444c38095000a 0x113c22680790d82) (w 0x2eac55086330876 0x1cc42f84cd0942 0x17c439821f0186 0xcc2bb832b0f1a)) (q (w 0x2414c8c3f0532 0xc6401985770656 0xcaa01cc0390022 0x1cbc019857705ee) (w 0xc6414c8039023e 0x92201cc0090022 0x343c06384ff061e 0xc08f86f30206))) (q (q (w 0x29a202fc0f70a46 0xc3e482cf088a 0x6242fd827680e7 0xce419b813d0e0e) (w 0xe2c62980730ff2 0x178a039c0031722 0x4c401f80b50d96 0x17c03984ff000a)) (q (w 0x20f44c38025036e 0xcac14c821f0006 0x148c00f80330aee 0xcac01c82f701ee) (w 0x2400883190aee 0x13dc4d040058066 0x262668c090cee 0x244a008c0050059))))))) (q (q (q (q (q (q (w 0x265a012c3cb082e 0x1d9437840398482 0x1c6408281c305ce 0xbb4012805f90da) (w 0x7c2bf8131066e 0x9601980f70272 0x2fe4531802f082d 0x170c31b40738d62)) (q (w 0x12cc34e84ed121e 0x1cc434860700f3 0xcdc23d82ed01f2 0xb401284ff0716) (w 0xcc07b81390022 0x17245454091803e 0xc3418a83a50966 0x13fc1c58091012b))) (q (q (w 0x4e400f8011004a 0x246016803301ee 0x13fc23e86b10a5d 0x7c3db85710af2) (w 0x105c59b409d81ee 0x1c632f80710796 0xc41a380a90431 0x1aec173898f006e)) (q (w 0x1da403887190386 0x15fc297886904e6 0x4e400f87b70a3a 0x1c6135803301ee) (w 0x28600182991b49 0x474056808f0ca9 0x9cc3b486c505d2 0xd1c05085a910d2)))) (q (q (q (w 0x11ec24080f90de2 0x1c427f838b02ee 0xcd4135801f0a3e 0x60c048833315be) (w 0x4e4008802d013a 0x1aea050c03301ee 0x1c6417381c30c26 0x21b41a184ff0afe)) (q (w 0x284358869d10d2 0x60c048826b0666 0x44016809d003e 0x24601980f70272) (w 0xce434e82ed00bd 0x15fc098802500e2 0xcc07b8139003e 0x4e400f8094804b))) (q (q (w 0x1e202fc03301ee 0x1cc0c888690686 0x120417680f90de2 0xe2c02f833908f6) (w 0x274048802509fe 0xcc00f8139005a 0x19da012c0f70022 0x216202fc67515d2)) (q (w 0x294016807b00ea 0x7c378407184d6 0x1ac45c407388e2 0x6fc01640798b96) (w 0x2562c4802c8123 0x187422e8d6f08b1 0x1afa04ec3151066 0x21a050c0fb01fe))))) (q (q (q (q (w 0x2844ef8d2b008a 0xa6404586e10dd6 0x1fe03f802c808b 0x21e5d6802f1935) (w 0x322c36380051029 0x22e3568005805a 0x22a050c1071029 0xc7c09940a58e5a)) (q (w 0xc1c35782b10ed6 0x20ac04587bb05fe 0x192c1d8878d014a 0x1eec52b87a2814b) (w 0x22c32583b10f1a 0x22a052c6af014a 0x192c1d8878d0142 0x10ac440408b814a))) (q (q (w 0x29600888148143 0x133405280870059 0x61c3c640878d62 0x29e3c3882b02ea) (w 0x185408d85e90b01 0xe1c217833f04d6 0x16dc3c3882b0f76 0x2052054c2ed0d62)) (q (w 0x10cc18e84d31222 0x19843928b570167 0x217c0548bad0cae 0x53443d87871056) (w 0x5cc01640a98d62 0x2cc41540a98152 0x195c0a6887b0f0e 0x2d5a059c6b1175a)))) (q (q (q (w 0x2eb433080b30e4a 0x2ec2c040b38d62 0x10bc0c4876b0506 0x2cc25f84cf070e) (w 0x1eec05480a710be 0x29e17687871056 0x3543f181090d9d 0xbb43dd81910f1a)) (q (w 0x133442f8387097e 0xd145ab40a7814e 0x1f8c01785890c02 0x29c5d686610cc6) (w 0x1852053c6b10f76 0xbc01640a99586 0x29c5fc8a63070e 0x160c016402f8d62))) (q (q (w 0x2ce01780a4814f 0x4fc0a280ed12d9 0x25240bd84a101de 0x80c01640b5865e) (w 0x31605b802c8177 0xb205ac2570169 0x162c016407780ee 0x33e0ef802c818f)) (q (w 0xb12076c1c30059 0x50207dc0e5054e 0x7e401640fd81ca 0x44e0ee802c820f) (w 0xb0a062c0eb0189 0x328c016411b8c6a 0x246415382ea823b 0x127418f87cf0cca)))))) (q (q (q (q (q (w 0x6a408d81bd016e 0x6a4066802d0592 0xb205bc2290592 0x3dc005411b9232) (w 0x2d605b80ef016a 0xb205bc56d0095 0xb645a7412d83fe 0x21dc017886e8263)) (q (w 0x2de2099c5790aee 0x91401a4139882a 0xcfc02183390a0a 0x34c17b812f0252) (w 0x15bc2bc888e806b 0x50600f84b2827b 0x2052024c6b10091 0x2d0c644414b8a8e))) (q (q (w 0x1d4a0a6c66506c2 0x2540a641518066 0x1a94473414d8cca 0x1eac0c1852a82bf) (w 0x240a8858d05da 0x132c0af874d0d62 0xe0c1c08c1b0926 0x261ad8665029a)) (q (w 0x241bb80110f4d 0x7f4016414d86b6 0x5360a6838082bf 0x127c0a685950cc9) (w 0x243a8819f0fa2 0x243a8817906b6 0xa4c2d580a88013 0x188400d8527086e)))) (q (q (q (w 0xdac5f488050c3a 0x1ac415f873901aa 0x1d344fa866503d6 0x241eb8737028e) (w 0x6e0f087ab005a 0x199400d81a70fa1 0x443a9401b805a 0x54400483d70036)) (q (w 0x7c24f87ae8037 0x6c1e383cd07a6 0x6c1af8009184a 0x1d4400481ea8153) (w 0x310c3a940098152 0x2439c81510e8e 0x51e07b85f28153 0x6a0a6c0f70a45))) (q (q (w 0x13941fe4017802e 0x54633483dc8037 0x305a0b6c645046d 0x6540bf416f894a) (w 0x39e25080e682e3 0x17e20b9c69d0c55 0xa5409a41758dba 0x4ee338813a826b)) (q (w 0xb20bbc3570821 0xa240164179850e 0x606147802c82ff 0xb20c4c57f0059) (w 0x9f4016418d8526 0x67e13d802c8337 0xb203ec07d0059 0x1d4016407b80f6))))) (q (q (q (q (w 0x6960ed802c80eb 0xb20d3c1c50059 0x7ec01641a983ea 0xf4c1c88218805b) (w 0x2400b83c7079a 0x1d3418a81c8836b 0x1d1c0548665083a 0xd440da87570066)) (q (w 0xf341e982190e62 0x176c00b83c70012 0x10743a3874d062a 0x19941a887310066) (w 0xf341e982190152 0x1d5c0048017078e 0x14f2004c753036a 0x11c401240a981da))) (q (q (w 0x5e403d80ae836b 0x325c01a40898112 0x61c01ac0d305ee 0x5fc0cd821c815f) (w 0x5fe389837482f3 0x6de28e81890a75 0x1e2a0ddc0770011 0x7c27441bd803e)) (q (w 0x2c520dfc4710b7a 0x1fc0a141c185ea 0x70e2ea882e80ff 0x26c20e2c0c70579) (w 0x69c4f141c9818e 0x12220d3c1890a3a 0x2d1c30341198232 0x3ac2df41cd927e)))) (q (q (q (w 0x2ec0f4812c839f 0xa4013891a83af 0x6a407d8008804f 0x5a014c07700fa) (w 0x5ca006c00d0026 0x22009c00d1886 0x3e00780150032 0xaa200ac4cf098e)) (q (w 0x5e429c8c89068a 0x248c5d682e10c62 0x5e04a85b7001a 0x20a200cc4e31575) (w 0x541fb400b8016 0x34323816d0353 0xbb4677416d89ca 0x76e06d892313e2))) (q (q (w 0x10fc20081cb1659 0x146469f816308c2 0x76c41689ad1476 0x15c441285f701b6) (w 0x16ac6a88d3e82c7 0x1e0c0ed8551102e 0xbec4e4803c8397 0x76e06a81098212)) (q (w 0x3b409d8c5b1911 0x2c6209dc00d012a 0x77632384e50f5a 0x1e3a0efc19d0605) (w 0x293c007415d82ba 0x65c0f0c4d50132 0x124c0f041978926 0x170c048853a83c3)))))))) (q (q (q (q (q (q (w 0x1dc03e80088123 0x79e36589d283c7 0x7a6409804b1029 0x79a0fac8f70785) (w 0x25a20f3c00315c2 0x126c34e81570962 0x7ee621832903f3 0xf2425f843b134d)) (q (w 0x126c34e815707ee 0x7ec3aa84e50c8e 0xc340dc41fb8dba 0x310c0fd8783051a) (w 0x1e3443980ae8373 0x7ec61380f70372 0x76c25f83f68373 0x1b7434e815707f6))) (q (q (w 0x191c2728831184e 0x7ec0dc87550f0a 0x17c64386748373 0x4c0c1826b0eb2) (w 0xce419b84b50b02 0x108413284130f06 0xa3411e830d0b92 0x1b7434e865f02ae)) (q (w 0x554146405f8c8e 0x33cc2c9802082ab 0x17a0edcca70043 0x1e5a02fcc9502aa) (w 0x57202fc05f02aa 0x197c33a87830026 0x17f2009c6470d3a 0x179c2d581870046)))) (q (q (q (w 0xfec2e48675097e 0x197c0ab823d1226 0x35402340238d3a 0x8f448985c9071e) (w 0xbb4009802302af 0x8e64a81f900be 0x4c0118157103d 0x32540fc805f05da)) (q (w 0x4c0b980608027 0x4e64a86470dba 0xfdc0978067008d 0x1e4434e895f030e) (w 0x191c0fc80131112 0x82009c6dd09ca 0x61c06a8ca707ea 0x7a400880570f1a))) (q (q (w 0x4c43b8873107e 0x4e0dc80f7192a 0x55a010c1f90f09 0x8f4132880d0b02) (w 0x8441886dd051a 0x4c3aa882f192a 0x30c1f040138372 0x126c0f18813107a)) (q (w 0x155c40940218222 0x8617b80210f16 0x45402a83990f65 0x1b7424d81ab0322) (w 0x8600988290042 0x20a401081550f15 0x9bc67940218026 0xe3c0c385ff0472))))) (q (q (q (q (w 0x17242d5881315c2 0xa3411e8675061a 0x20ec432869d0cbe 0xbb40fc878b10d2) (w 0x218c4148c950042 0x9440940218026 0x4c010802390be 0x8616d800e8027)) (q (w 0x1a941fb82670029 0x4c32384e5001a 0x3dc00980b300ab 0xbe01780108027) (w 0x4e00980550045 0x199c08d402395de 0x2a02ac6910696 0x4c197817b01ee))) (q (q (w 0x66c05d40138046 0x17e34e816c8047 0x1e5a030c10f03c5 0xa94160410f8af2) (w 0x197411482c88223 0x46e28e818901da 0x556272869d0351 0x191434e83cb0351)) (q (w 0x55e006801309ca 0x3dc009800d0155 0x9442f40ab82ae 0x2ac409801300be) (w 0x17f41358ac88027 0x137c23040258bfe 0x1943da40ab8572 0x55e2e08c2880cb)))) (q (q (q (w 0x25ca0aec5d90cb9 0x2d43c1416d854a 0x34401041a9901a 0x139432386a504ce) (w 0x1d403d86648043 0x2f420c8b6680eb 0x112c0ee86470026 0x203203dc0130926)) (q (w 0x552068c003006a 0x3420aac00d0c8e 0x14fc0aa40d1830e 0x4c03d844b0926) (w 0x556292832280f7 0x33c68241b987ea 0x77656c89de819f 0x164c0f1c7d50471))) (q (q (w 0x6be00681ae83f3 0x206a03dc4f500f5 0x7ee2d0859d1066 0x7f618d824d0d15) (w 0x1b6423080270d85 0xc01f810b03b2 0x208a0ffc4770532 0x2c4004420380f6)) (q (w 0xbdc41e8820840b 0x82e063864e840f 0x83618a8d530399 0x3a107c5c1001d) (w 0x1ac416d82950032 0x81a108c4e70033 0x842103c79901a6 0x66403f42118936)))))) (q (q (q (q (q (w 0x223c09e820c80ff 0x112c073841b1042 0x84444f849b10d6 0x846321811c81cf) (w 0x220cfc19f13f9 0x112c3248c7f034e 0x85e3248c7e842b 0x20a10cc1a3106d)) (q (w 0x1362041c4dd09c6 0x1264108421b8712 0x92c6638252843f 0x3fc0f342258636) (w 0x21aa0f3c31504c6 0x3410e42299886 0x8b6006831e843b 0x2a9a118c00d14ad))) (q (q (w 0x342c04233801a 0x59e0068166846b 0x5ca11bc00d0f95 0x342cd4173801a) (w 0x8ee0068aa28473 0x152066c00d0199 0x340bc4055801a 0x3600681de82f3)) (q (w 0x620efc2070431 0x81e24984cd0106 0x9060ef8257106d 0x77c24d820d113d) (w 0x77c4698228841b 0x90410688a30482 0x208444f813d111e 0x1a106c1df046e)))) (q (q (q (w 0x1e14c80cb01ba 0x8426680e71145 0x11540ef849b041a 0x8641082410452) (w 0x82065c49b0e45 0x860108c030932 0x46206ec1ef1025 0x39e08a84e70322)) (q (w 0x6ac52684d504d1 0x3dc43541ef8322 0xd340518232841b 0x22410e40a38692) (w 0x13c38484388113 0x26426685150342 0x223a027c4a10322 0x21e444f87190686))) (q (q (w 0x86445183150042 0x13c43540999042 0x77c010887901ee 0x77c0d980990d3a) (w 0x13e0108879041a 0x28c11883070459 0x13c010808a8133 0x3dc645800a8147)) (q (w 0x20d20d0c04f0146 0xec43c641b38066 0x4425280d883bf 0x1ab464583290de2) (w 0x108460840d9809e 0x8a64118901126e 0x28a04cc1930131 0x18c4644419381ee))))) (q (w 0x14c0514231975a 0x322c02740538342 0x13e0c980531026 0x14e07b8c8b1025) (w 0x1fe2020c0410011 0x13c06c40a390a2 0x30340ee40218042 0x27c0030df6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,132504103608373),(1,67),(2,1153058408166506548),(3,212945636320753040922190716934),(4,9798992004),(5,14227767360),(6,1153061705292587060),(7,14631420108),(8,15302574135),(9,17114497145),(10,1810638),(11,1153054011127726292),(12,1085489570752692439),(13,140202699489366),(15,14295179351),(16,983093),(17,1085495065290506376),(18,396184641297983610593089519720),(19,37936842579973),(20,128103373414452),(21,2040039),(22,127555161342116),(23,132505513148471),(25,1581111),(26,3911007016939516330009),(27,14228693133),(28,76774980764676779087609903),(29,1581108),(30,2150183033803364289939448478924825),(31,34088551882759),(32,9798975495),(34,252569994295951702154945961988),(35,8855432509178054344710),(36,16174915772),(37,66527433515093),(38,32039153918684608174850087),(39,17614339893547377029044560794801455108),(40,999917878961578119),(41,16710819894),(42,633902378211913122856239071392),(43,1031441972680376372),(44,9076843046387410673871),(45,4169459613798350053421),(46,103914653884478),(47,17114652887),(48,10268893321),(50,153824911901545193779554964463298999074860),(53,554003234286264358),(56,614066621905435571060833452081),(57,83571004596248),(58,131951194415241),(59,10268778631),(60,4685981958661636341798),(61,17114521721),(62,10268778629),(63,118757524684945),(64,71637304380335269904613428),(65,1031446924980052181),(66,127008023109785),(67,132505514188886),(68,7674683299862114607237),(69,16711860310),(70,117655261069376),(72,127558718603437),(74,16175145189),(75,4685950412570973626393),(76,17181450385),(77,8560320669084906791044),(78,4685968437415044980791),(79,15436669071),(80,508966138500620305),(81,5192928275054083547768540738543638),(82,15302574166),(83,16175145191),(84,1044961022799544372),(85,584377824689260301902013677588),(87,477417848747499545),(89,16174989398),(90,12953264180),(91,544997684231725141),(92,887271255978483729),(93,127555161325704),(94,1108007568553976006),(95,2040001),(96,32040223829836485148057604),(98,103364361756724),(99,16712016101),(100,314473948358577372546760015938),(101,118211392774279),(102,16174817332),(103,9076843046387410722951),(104,7084027141602721308697),(110,8412670144300945162293),(111,628947897750361596845895303334),(112,116558433525781),(113,1108009767845683253),(114,84122639949876),(115,1035946675980976281),(116,117107988783156),(117,84122639835188),(118,15369281588),(119,117108257234996),(120,117107988668468),(121,4685981958661636489263),(122,17114800341),(123,712789),(125,90170222338100),(126,103364361871412),(128,66527634972742),(130,70126220505415531740192793),(131,96768164659336),(132,262471096758649564338631942164),(133,84023517582450822507331602),(134,25994340335139282386731012),(135,1080947481573662744),(136,103366643712052),(137,15503581351),(140,69521425955105634350530710),(141,1040457422232625204),(142,136905708314840),(144,71335183677961887726084121),(147,14647012061239526465542),(150,127554490237064),(152,69826370838587),(153,117655865204822),(154,9445705861469255639124),(155,16712081623),(156,572024231006445615),(157,77380144817425619848126516),(158,136354877808745),(160,1144031961552986199),(163,8120885315),(164,9076770979996205940871),(165,14362288182),(166,8121049175),(167,981897982155620454),(168,120960977658043),(170,2292174748450641606618552054521862),(171,140203102273741),(172,25994340362177373765050388),(173,9445858969007139102805),(174,70126147101300737210228788),(175,1044931881714614408),(177,42540184470583438174978803705401745433),(178,963874229877907476),(179,1148550409083945012),(180,38387859393793699971702821),(181,8744328710220390654032),(182,9076816018191838306356),(183,140204444663961),(184,140752254001297),(185,140204243198004),(186,594281345004146896826260308020),(187,2576145826152643252826559937437740),(188,16174760113),(189,117661972832342),(190,262463238002875734109953630214),(191,123314270973865654329868292),(192,12953460881),(196,15638257893),(197,30238247649287),(198,16174686353),(203,1153054010188144833),(205,16174686383),(207,788217905451991176),(209,16644579448),(210,11745419399),(211,127008962683013),(212,35187996393496),(213,14430027929),(214,2398355985746165424149),(215,17114521813),(217,131948912050231),(218,8120885303),(219,129757876101284),(220,279806487847978711744489136134),(221,84122438541444),(222,684613669652955160),(223,684613670659612725),(224,508942496181952557),(225,968391030758752320),(226,136904567349401),(227,1044961022799355956),(228,136904567349461),(229,633898146011998478912000016437),(230,534855082268683806469490794558),(231,1031422181471461428),(235,1044961568394117254),(236,3173222820734921252885),(237,2292174748450641606618552054521876),(239,117655797940248),(240,1153054010188144800),(241,14942159967518860713990),(242,38387564205356126589870105),(243,2576145826151573184027802198024196),(244,963886876610854966),(245,14430150852),(246,79172018282521),(247,9445768913514850345113),(248,257522056684557140159210356761),(249,14430150789),(250,2292174755704676234238833057022001),(251,14430150677),(252,1823994136660017177),(253,8523702337),(254,572008833413980207),(255,27808467073957205939494936),(256,968391028074758197),(257,118205956694070),(258,8993669139),(259,132506520838357),(260,1580821747216007212),(261,140754200477925),(262,136353669906519),(263,130307497607374),(264,136904567357655),(265,34156213156219589218418733),(266,8523427208428701524114),(267,1040453574143393927),(268,16643981376),(269,12913184774591148113991),(270,12483674284),(271,16711983319),(272,4686017992406457950253),(274,314470926191642817660067397679),(276,77380107928425675000627254),(278,12953575596),(279,140749368041524),(280,9445818460808205271204),(282,12685000756),(283,15503909017),(284,1040453574210543748),(285,1148555909729329329),(286,17114710231),(287,4169459613796336648237),(291,4685941425712012869679),(294,61026586763311),(295,1080933736537448515),(296,963876433867817046),(299,14429986969),(305,571992890495377430),(325,131955623329879),(326,17114521790),(330,140752186966231),(334,33551602631941034418470978),(335,571990141984759834),(338,12550823988),(339,12013690932),(344,3556974609),(350,136904768675993),(355,846774597487591476),(356,103365100077108),(366,247727118711201797),(367,959348643239198744),(370,9408924972101499543577),(389,2150098845719594947859730302967830),(392,999917878962077875),(396,125358687854692),(400,77378188899537875133767748),(402,4649047937566741291033),(404,14363033654),(413,4685981958661636603974),(416,572008833883758630),(418,132506722082992),(419,140752186187860),(425,4021840609816753848364),(426,4685981960860726591535),(430,8523368657784918827031),(445,1031444175261311109),(447,116561924366468),(455,495453140528062471),(457,4058752127208035393543),(461,572017630178107414),(465,126457663250566),(485,17114652879),(488,17114554584),(499,132506655170724),(502,117660697100374),(514,15089819494548301324294),(518,136905372770516),(522,69827109052463),(542,1085488470972440721),(545,34156065541748349005865026),(547,982961267046061886760135213060),(559,32040039506532928642973762),(565,468429892758446116),(570,50583239294995),(574,131949516423255),(576,391851654649405465),(580,999917878962077846),(593,977398225181523992),(598,132505581297852),(601,139652339761278),(616,454917993894682649),(639,126458199482470),(662,1819512527936528430),(666,1144032512986611838),(671,1040450275608510671),(672,963853888912793621),(676,1116971880478351369),(686,8892375605649576943782),(728,29140346839060),(729,110016382124033657992216644),(730,2292184664061653044444680373518352),(732,959370085729984564),(738,1085494519159038164),(743,572019281996038231),(748,124807187562548),(755,83568588406805),(771,4685981958661636407358),(772,3763527634444456501268),(776,9371972879436846129237),(779,9445723861022412013620),(790,131404324462644),(808,990909030103982132),(809,118211795427380),(814,8560320698774942154901),(845,7969961801733610037300),(851,9113736533434378256436),(865,1769950938648330244),(868,1751958533056086060),(873,77380660763244850986803225),(875,3186967),(877,508963938873499696),(879,1117024664285020265),(891,1769972931565568044),(892,35738289045525),(893,1783483730447679532),(895,1819512527466643500),(904,7896161273952053157941),(908,139653479587893),(910,136353804877944),(912,684603224292237336),(915,3318111),(927,1085492869153300580),(930,125358688600164),(933,15089819494550314680345),(943,116009483796532),(957,549710667369743580851375718438),(963,14362878038),(970,57180980633668),(974,14430150804),(984,14362001472),(990,17114800343),(991,262472003489939295253937274900),(992,17114800360),(1001,3911124121526621863942),(1013,139648782286864),(1026,35735805788177),(1049,572024230267854903),(1054,32989040254996),(1061,1130525566757953671),(1062,319793508372365332),(1068,1116972980930379896),(1070,1116976278525190177),(1082,126459139006569),(1107,4169459613796068098093),(1108,69825297276990),(1110,382838957635182617),(1111,382838957366747161),(1116,572024230469492798),(1120,35735805804561),(1125,34088551882774),(1135,118757524684936),(1140,136350247354432),(1151,4464621033075656753200),(1155,1108004270019067927),(1165,30240126828564),(1173,262470492037476332793191841836),(1183,572019281996005438),(1192,571992890495336480),(1203,17114505404),(1208,571992890495352870),(1212,572008834085085222),(1228,3984965149814021595204),(1231,382843355748802585),(1238,1026926273861558336),(1244,1026871298280046612),(1246,125350030385206),(1247,797206957395468320),(1250,1026904286045216792),(1252,55531511914521),(1269,508942496047505425),(1282,4169432591651031146543),(1288,136905708339353),(1290,8117540288163107889312),(1295,4058752127208035762198),(1298,131949516365878),(1303,572024230469492830),(1305,1315079681447600149),(1309,8412580035474758303764),(1310,495453140528439334),(1320,972865490711134341),(1326,572019281996062790),(1338,508963937061117969),(1343,132506051117201),(1346,495453140528324646),(1350,35737819324436),(1352,262470492295757778017409187846),(1356,1144039658134380649),(1358,56630687997974),(1360,118761551708308),(1370,125352446599222),(1371,1026937271394050132),(1385,1031444175731146949),(1388,14647012062339038109700),(1392,34088551653395),(1399,17114521793),(1408,69822679752751),(1425,468430992672219143),(1426,136905372467264),(1427,468430992672809039),(1429,58035007166108946034851892),(1439,103908211408928),(1442,1026940575633997924),(1448,140204511772865),(1454,454892702778163205),(1458,114912320618564),(1461,68916815471344631917691028),(1462,1819512527668027438),(1475,572019281996062807),(1476,130307430326404),(1480,463906499438460975),(1483,1148554259388268664),(1489,12953255960),(1492,137455128641756),(1506,10201071640),(1507,14942245543610643791878),(1516,9076770979996407218326),(1518,572019281391935567),(1520,468430991934488584),(1524,55531042127892),(1526,52232909922324),(1528,7674566190327542120583),(1534,9224480049372071608498),(1536,990910679573217413),(1538,2040023),(1539,29139205824534),(1541,140203907653852),(1542,32040297616812779986280454),(1544,140754603065534),(1549,125358352932996),(1551,463918596079673369),(1558,17114693845),(1565,69826370822199),(1567,35737685082132),(1569,46733606707253),(1583,571992890830938160),(1584,4685981960860726730799),(1585,17593863929873),(1589,571992890830938144),(1592,9076798002144061571207),(1604,1085495068914892964),(1605,2040021),(1610,131956831363177),(1616,17114800281),(1619,35735805804564),(1630,131956697145449),(1633,382843355815747604),(1638,999917878961823879),(1639,127008090284179),(1642,572017629976780822),(1643,382851053470777349),(1653,32038674285319895036256262),(1657,122105677222655503324528672),(1664,15089733919008555704326),(1673,1026926276277772352),(1678,508967238012370989),(1679,2150098843603716468584700197396484),(1687,1044961022799651021),(1691,1677901841),(1696,990910129817387168),(1699,1639370194458222636),(1700,69826370871355),(1708,17248010304),(1712,17247895606),(1714,140203236507823),(1719,51131653275669),(1738,1143997876692230165),(1755,468430992873914404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722851 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b6c1aa85ad08bd 0x4e40fe8b01095e 0x8400182f3009e 0x62c15c8b5d044e) (w 0x842bb82990c12 0xa641268224809f 0x64e0d682b681b3 0x2d7428c8659088d)) (q (w 0x10a42ff83531256 0xac42da8275084e 0x1c0c37d838f0006 0xa642b882470d92) (w 0x49c01085cb1876 0xa6412380030df6 0x172c61d8571071e 0x88c45341278042))) (q (q (w 0x34c661899e8343 0x7763248818835b 0x3e4112c1f70251 0x1d82113c49317b2) (w 0x124c22a86b5026a 0x7744838224826b 0x89622584930066 0x7cc44884e70471)) (q (w 0x70c24982dd03ce 0x4341ce820483cf 0x4a4033806d1032 0x1e740f980c3025e) (w 0x8940f381dd044e 0x81601981c283cf 0x2e60f580b90269 0x842bc81c3040a)))) (q (q (q (w 0xcc409288ca840b 0x30c1b1883d076e 0x842bc879d03d6 0xe1427380bc824b) (w 0x7740f58363075e 0x2f60108579024a 0x2f421284cd1a81 0x2f60f38183040a)) (q (w 0x36c022804f115d 0x116019800b1072 0x170c116404f85ba 0x11041a5867b01ba) (w 0x4a40ac810d05da 0x36c097806d00ce 0x1ad43b0819d0302 0x19c02380db18c6))) (q (q (w 0x203400580db025e 0x11e01a80bd009e 0x2c02280270359 0x34bc02c800e804f) (w 0x11628e818901c6 0x422027c9bd0359 0xfec2718511097e 0x48407185c1001e)) (q (w 0x13c28e8189008a 0x2c35a80db1032 0x9c40681dd0306 0xc05e8047030e) (w 0x20ac41f8034804f 0x196422140458f0e 0x11e09c80d903fa 0x1e1c41581870089))))) (q (q (q (q (w 0xcc4184027804e 0x167440d889b1066 0x9e01380458b42 0x1b408680b10401) (w 0x301c097812700ce 0x562027c0d3006a 0x15e402781a103ee 0x24fa027c5cb0042)) (q (w 0x4e421384290192 0x1662bc80f3082a 0x154a058c0350015 0x78c2da8ceb0756) (w 0x172c1798b6d006a 0x19c2bc815918c6 0x5640d08021025e 0x16402780b101b6))) (q (q (w 0x13e2e580210af2 0x842d881690575 0x1e1c01a882a80cf 0x842bc824f009e) (w 0x4d4406404f804e 0x22b406082ba8163 0xf421385b4817b 0xdac05e81610262)) (q (w 0x2c400581ad06da 0x15e41588187024e 0xf601080590b96 0x20cc30386590435) (w 0x153a058c5cb062a 0xf2026c54d009a 0x34c033403d81a6 0x842bc803d0342)))) (q (q (q (w 0x61c415403d8b96 0x15e4127803d0f0e 0xf602780270042 0x8a2027c1a100cd) (w 0xd441c8d590066 0x216c2a1812901f2 0x36c3ce886c806b 0xd643d80350186)) (q (w 0x20e2033c0331045 0xf401a8067030e 0x172c0274027804e 0x9e0228026806b) (w 0x8403d816512cd 0xf601380210026 0x8401e807b0a81 0x840df8027804e))) (q (q (w 0x13e2388140807b 0xadc09c813119d5 0x2a141c986230c36 0x13c2e585cf006a) (w 0x15e40a6803d036a 0x5fa01ac021004e 0xe4c50f8d010246 0xf41c585cb170e)) (q (w 0x9c0258147009e 0xd406b80210af2 0x1aa41938c10806b 0x8400f8012807b) (w 0x1d82013c027006a 0x34440640358562 0x2f6019881e809f 0x214c05e80af1069)))))) (q (q (q (q (q (w 0x2e8c013c0271126 0x11e02380208183 0xa7c41e81530671 0xfc0238c0d05de) (w 0xa644b883150382 0x43c0018783008f 0x1e5c06087850f26 0x9c3c6807b0f36)) (q (w 0x109c0fa40c18042 0x302064c5fd0bfe 0x2c2060c0270e42 0x84c37f893f0e4e) (w 0x1e4c14c8b91062a 0x43c5d187851a92 0x1e3403d879b0b96 0x30401387970042))) (q (q (w 0x132068c0270f06 0x2dc0de404d80b2 0x8401380c10f2e 0x1acc04c402781a2) (w 0x1af40cb83ec8133 0x12b401340b78bee 0x98c17681928183 0x2dc0e180c1062a)) (q (w 0x2de013802f0532 0x218c0008c43105d 0x118426883208183 0x34600589ad105a) (w 0x54007815102f1 0x25c40e8855d005a 0x1ac402483e701a2 0xbb400080a70532)))) (q (q (q (w 0x38448d81b1107a 0x9c01780b70182 0xd421e804e805b 0x26e2017c493099a) (w 0x36c0e584bf0b8a 0x20646b0802f1026 0x9c2fb802d102a 0x224403d8870805b)) (q (w 0xac404c8778806b 0xcbc046802100f6 0x2bc41c404f8bee 0x20aa05bc02100f6) (w 0x13e02780b7015e 0x13a05bc2031029 0xb6013802d0006 0x36c4cf82ed01a1))) (q (q (w 0x7b2027c00b135a 0x226c0fd88310132 0x9c016887300f6 0x30440c402d8042) (w 0x8443a8871040e 0x186433181788133 0x81c5c48c1b1752 0x1ac40f584cd03e6)) (q (w 0x852060c5650266 0x34624984e7199e 0x5a060c0c10041 0x344a00bc6b10b8a) (w 0x8400088af05ee 0x8400b8ab7156a 0xb401380990182 0x23200bc021037e))))) (q (q (q (q (w 0x20aa016c0270bee 0x42204cc83900f6 0x72c25f801507f6 0xc017800b01b6) (w 0x1ac401080170ae2 0x1140138001004e 0x62000c02d0cfa 0x2aa017c493099a)) (q (w 0x58c04a85b7097e 0xbc005804f01b6 0x1ac4010829909ce 0x9c0168001101a) (w 0x601080170ae2 0x234016c07b00cd 0x9c2fb80010132 0x7ec05740018042))) (q (q (w 0x226a013c0030002 0x2bc027c87300f6 0x60108001004e 0x441f807b10b5) (w 0x2a000c021004e 0x15c40258027803e 0xe2c08080af0042 0x5c00081470042)) (q (w 0x196426c40018042 0x2ae0008bc4802f 0x2ac0008a8d0f05 0x43ce878c8157) (w 0x2ac07080ab0186 0x2be00087210157 0x15c4055804b0379 0x60008021015e)))) (q (q (q (w 0x10e0948043025d 0x2282016c02d0f61 0xba025c87700f6 0x53443940ab89ce) (w 0x30600984b2815f 0x1ec4013c0f7004d 0xb6016809881a7 0x20aa06bc01310d9)) (q (w 0x2cc43b40d982f6 0x37611b800081b7 0xa540f740e181b6 0x3ce24d86b101c7) (w 0x40708871111a 0x406010857901c3 0x47c0018007187d 0xc5401f82990002))) (q (q (w 0x8401a8819000f 0xfc12b882e807f 0x29406e803e8213 0x48606e80a4807f) (w 0x20bc091c2570001 0xfe052803f0242 0x4044398003008d 0x83a023c0e1102a)) (q (w 0x128461683cb07a2 0x1ec4023887b0026 0xfc000802110e2 0xfc08480dd007f) (w 0x19f438c803f8002 0x29600f8020808f 0x3dc023801f01ad 0x8427f8021007e))))))) (q (q (q (q (q (q (w 0x11e2a1803f08e2 0x28428781990ed5 0x30b40ab85ab0036 0x12c26680110d3a) (w 0x128443d80210166 0xd42b8882b0002 0x6e0108047014a 0x29400d818f04a1)) (q (w 0x6e05288150002 0x29400d80071055 0x840a580a50f0e 0x840da814a8037) (w 0x52c00d8711006b 0x6e01a87b10042 0x6ac0c88b651a81 0x426681eb06c6))) (q (q (w 0x6c2388006806b 0xd601a801a800f 0xc340e68d6101c5 0x4540c884e70232) (w 0x11c00080070936 0x1e00d8471007e 0x20d4425816b0cf1 0x143400c83a3084a)) (q (w 0x20f425f82ed142a 0x46418681d903fe 0x6ac08a819109ce 0x1c414880d0936) (w 0xd40238001023e 0x600d8471007e 0x21b405b8c430131 0xd4010807b0002)))) (q (q (q (w 0xfa000c01b08e2 0x6c23880210ae2 0x48c00d40018002 0x24c00a40018002) (w 0x1d7c2668650800f 0x6600080ef01da 0x87400dc00102d9 0x7c103878c8043)) (q (w 0xe6c07c81cc806b 0x1e4201fc5cb062a 0x20c01f8c710c92 0x1e74266849305be) (w 0x1ec3cd844b0f0a 0x43cb801f0f1a 0x6401a810f1746 0xb1a01ac0190f06))) (q (q (w 0x19ac5fe404788ca 0x19e2049c2a70b72 0x25a023c001008e 0x296001809983f6) (w 0x5d2049c0010125 0x14740db8093019e 0x3b42b28c950c92 0xe2049c0010896)) (q (w 0x1de404f8cf3032a 0x2014244818703c6 0x139c06185350316 0x1e740f9849301a2) (w 0xcbc052804f0096 0x81c001807b003e 0x10946a04039806a 0x1d8c02c81950b6a))))) (q (q (q (q (w 0xd8c2e58a751876 0xcc0f581c3106a 0x1ec00f8045099a 0xd410380930006) (w 0x7c01c802d0072 0x10a4254845e8073 0xebc56987950127 0x7741c283990676)) (q (w 0x2407c81490912 0x20c1b18377194e 0x124c0f580c301d2 0x112c3ce81f3099a) (w 0x207c00f80b70006 0x2e4406409f8002 0x81c40f8a25013e 0xe601a80391036))) (q (q (w 0x25a04fc01f010e 0x1daa05cc01f107e 0xd1c4f5800f02e2 0x259c34e815705da) (w 0x115426680b910f6 0x27c069801f10ee 0x52c01c80af006a 0x128c10840358072)) (q (w 0x11c401a80190f32 0x14c44df815e8073 0x11a04fc00101da 0xc54317809f167e) (w 0x228c0a4884b030e 0x1446668377106e 0x6bc07488590106 0x133424981eb0066)))) (q (q (q (w 0x724410879d03e6 0x112c01a80ed0072 0x25411840398002 0x11e00080ed0d62) (w 0x223c09e81e51041 0x1462668047113e 0x2164550850917e1 0x16e430b808100ea)) (q (w 0x654266804701da 0xbb463540758002 0x3b40db809b00ea 0x71c0548821034e) (w 0x1d6000851d0312 0x26c42c808f00e1 0x3b403a80e9067a 0x14740c481c7034e))) (q (q (w 0xc544608777032a 0x40c42e80011042 0x643cc80511042 0x14601a803910f2) (w 0x223c09e838b0145 0x2e5c4108d650206 0x302c0ab8235113e 0x228c26689670d3a)) (q (w 0x21e400c879900a2 0x401a88370072 0x6664580350346 0xd600080570f19) (w 0xc9201cc0010199 0x70c41540518ae2 0x4354800c80e3 0x2403e81d6801b)))))) (q (q (q (q (q (w 0x8d4088821c80eb 0x2ec096822f034a 0x8d2040c00100ee 0x1f4062812d0226) (w 0x3ec040800900ea 0x1043e9407d8002 0x406180eb01ca 0x1e3405a882a8083)) (q (w 0x69409640818002 0x1dc01182348107 0xf9c64480750bb2 0x407680fb012a) (w 0x23e0ae82c88047 0x21a415e80f700ad 0x64063840d0f2e 0x6404740578002))) (q (q (w 0xa5c0e7408f8002 0x3e408b82d50012 0x3dc04540958002 0x64011878a8117) (w 0x4ea011c01910d2 0x1ac40238015085e 0x416340478002 0x27e00082c88137)) (q (w 0x3c2051c00101d1 0x415240af8002 0x2ee00082348173 0x59a066c0010c59) (w 0x434d40cf8002 0x3760008b2a81a3 0x5ca070c0010d4d 0x401d40e38002)))) (q (q (q (w 0x39600086528077 0x2a2074c00101dd 0x407640a98002 0x2d600080b481d7) (w 0x12076c00101f9 0x40f840058002 0x3c600080fa81df 0x312014c0010051)) (q (w 0x451940c58002 0x3ee00081ce81f3 0x6a207ec0010235 0x1dc04140018002) (w 0x3c404780750176 0x58419e407581d6 0x2a4203bc31518be 0x18941508b271646))) (q (q (w 0xb5c16883410c46 0x1dc135810703a2 0x20e18a84c11ade 0x14b423a8bc708c1) (w 0x41c1358c5f0df2 0xc540e881d303aa 0x188c269877a8203 0x4041688341012a)) (q (w 0x3ac07883150106 0x325403a80290366 0x227c44987970936 0xc02b8035008e) (w 0x15e01180f70a86 0x1e5c4508ca1113d 0x3dc02b80470096 0x38450840238046))))) (q (q (q (q (w 0x15e0758019018e 0x62403e866d011d 0x1e5c03ec0eb036e 0x8e0238023111a) (w 0x20e32c84ab0d11 0x224c047c003012d 0x472011c0470046 0x8c0d941018932)) (q (w 0x18fc0804023808e 0x8c02588a1113e 0xa2a011c04708e2 0x11c01188770032) (w 0x8c023881e8047 0x218c64a803e8047 0x21ac011849b0bee 0x2c03e8019038a))) (q (q (w 0x116201fc0190f16 0xd9439d85fd1a8e 0x74c49586c90852 0x1e430e86590712) (w 0xc5411f88b90c0e 0x237a023c5cb1876 0x126c03a8029022a 0xc28f80470f0a)) (q (w 0x17dc64a80450066 0x11e33e803f0046 0x1dc1768041013d 0x25403f404198be) (w 0x9cc083876f03a2 0x3ac078849b04d6 0x116c36d8bdc8097 0x12c03b86f90082)))) (q (q (q (w 0x20bc03a83150052 0x325402280470f22 0x3ac33e80230bee 0x26a020c03f0066) (w 0x44c4b880bb052e 0x2742e4855b03a2 0x197403e83630f0a 0x147432481890152)) (q (w 0xcc07580190082 0x3ec004403f807e 0xe142448311022e 0x1a1c269861b0a9a) (w 0x1594020c5cb127e 0x3ac24d807501e2 0x30143cc888f0046 0x1e6441b831500fa))) (q (q (w 0xfe019803f180a 0x335a023c05b00c9 0x1cac39a86c3080a 0x1534201845f09b2) (w 0x3fc30d861d0cb2 0x33543438ae1127e 0x213422e404b8b96 0x109c023405b81aa)) (q (w 0xb3c02d40478f7e 0x186c30e806b0a9a 0x29d42da405b8b96 0x11a032c42906ca) (w 0x28bc03280d517da 0x2c025831b00b6 0x19f4001851f008a 0x29400c85cb1876)))))))) (q (q (q (q (q (q (q (w 0xfc01185f7192a 0x23c01f404788e2 0x20ba025c0471112 0x11e023804b0066) (w 0x130c22f83890c0d 0x225c23880d508b6 0x22e432c861d127e 0x4f40198837062a)) (q (w 0x11c00c886b111e 0xc011821f007e 0x87405c809a808f 0x3c04989788097) (w 0xe141cb81d1075e 0x17242e885590ab6 0x347a02dc64908e2 0x16c11f839b1876))) (q (q (w 0x37202dc31518c2 0x2440cf821d0172 0x29d402d8763032a 0xfc0018579008a) (w 0xd8c2d580fd0cba 0xdfc018801d006e 0x64075853b07e2 0x62405480230cfa)) (q (w 0x53a00ec0470a3a 0x156c1cb81130042 0x8632485430ab2 0xfe06681130095) (w 0xfc06f825b02bd 0x192400e80910042 0xfc41bf80310cba 0x19f400c80eb0a76)))) (q (q (q (w 0x62405480230bee 0x1a1a00ec0470a3a 0x22c38e402180d6 0x740da8034807f) (w 0xd600e80190e3a 0xc439809701b1 0x6d401a8019003a 0x7600e80190e3a)) (q (w 0x31c07086ad0415 0x7600c80eb003a 0x237a01ac0d710d5 0x4543cd887b0936) (w 0x21ec03e80750052 0x7400c80130f36 0x62c0c381b88053 0xc08f804f1b2a))) (q (q (w 0xd401180130052 0x740168019003a 0x7407188a28053 0xa443c88a30c8e) (w 0x6401a80f7003a 0x15c3cd4029803a 0x2242016c0c70f82 0x1f0443d886d183e)) (q (w 0xac063802d043e 0x7600e80190052 0xa63cc80130f35 0x2064020830d01cd) (w 0x208405b8a2500fa 0x17dc075821f01e2 0x1e0c24d84710046 0x34741a9402d803a))))) (q (q (q (q (w 0x130c26083ad0192 0x434220847508ba 0x329c021812f00da 0x352402c85e7030e) (w 0x206c001851f0b96 0x8c2fb8a25023e 0x11c405b80191026 0xb400e821f1042)) (q (w 0x109400d8088805b 0xe141cb83af06f6 0x67c01285c90ab2 0xdfc3b08031032a) (w 0xfc41b180370142 0x62429d80a90b56 0xb440c81dd0a3a 0x8c2fb8a2501d6))) (q (q (w 0x7410f88210032 0x8e01d880c8037 0x64194801d0036 0x30401f4019803a) (w 0x7607287988037 0x5f413b8069025d 0x1b2407f8ad90e06 0x88c178830b0df6)) (q (w 0x254419c8b0103f6 0x2bc0044025862a 0xa74419402d8146 0x35bc5f4861d1152) (w 0xc618a84c30106 0x3e408586d70dc1 0x11ac31284410456 0xdac22c84611332)))) (q (q (q (w 0x11f444f40318062 0xee0398798806f 0x2212020c14b1041 0x3ca021c0190632) (w 0x61c01240478a86 0x11c025c78f004b 0x21bc019882d1086 0x122023c0191106)) (q (w 0x2d1439f851500ba 0x126c0428295002a 0x21f402580190d62 0xcc4168315008e) (w 0x6443788831086 0x1d1200ac019102e 0x5423880431916 0x1840a240158032))) (q (q (w 0x3a42508191027e 0x12b402e81e0808f 0x1e5a025c6b1010e 0x12c027c87701ca) (w 0x3943c1404b862a 0x12e025804f0166 0x3b400780cb0011 0x1ac414a8049018a)) (q (w 0x29440dd40098936 0x64408a80d10286 0xc43c540498936 0x19f402280490063) (w 0xc5402580150006 0x21d4042800e8097 0xa5405d819b068a 0x126c2b286b10012)))))) (q (q (q (q (q (w 0x271400c8cbd0032 0x2606d80190096 0x24007c0490f05 0x4dc3cc400981b6) (w 0x240ef80490f2e 0x2402480808013 0x1e1401c87968097 0x94004c04b0012)) (q (w 0x2ac409404b8006 0x15e1b580ee809f 0x240258003009e 0x640258ab5002a) (w 0x2e055800a8097 0x1d043b181850e95 0x12fc26185b314fe 0xc06a89c91476))) (q (q (w 0xe400c84e706d6 0x5402580090016 0x13e00181f88017 0x2a02dc0711051) (w 0x2032005c0150aee 0x2e005804b0072 0x20fc00480971055 0x2c1f6800b10e6)) (q (w 0x207a005c00b102a 0x2c0048853004a 0x30042628b6a802b 0x85c11c853f005a) (w 0x64249844b09ce 0x5405e8834804b 0x1c056400b8016 0x10dc0c6819514fe)))) (q (q (q (w 0x139c60280630a92 0x217443580d5025e 0x47c60284e7005e 0x20da003c00b0012) (w 0x2c0198007164a 0x1c6028820800f 0x1443c40078016 0x1600586b1000e)) (q (w 0x2c44f8c0510ed 0x7a40da8005800a 0x1cc0028471008e 0x11c55b4007800a) (w 0x2712004c01901ee 0x1400380090032 0x8340238798800f 0x412003c007000a))) (q (q (w 0x12042a584ff014e 0x40c18a8cd505ae 0x9c00284710296 0x2082003c007000a) (w 0x6423880098022 0x14a003c005000e 0x1c00c84710022 0x441944007800a)) (q (w 0x2d43cc400b8032 0xdc0024015906e 0x1c1458c8b000e 0x640084005800a) (w 0x2c2013c049000f 0x88402c8d490412 0x15cc18a85cb127e 0x94018402f800a))))) (q (q (q (q (w 0x1e642b9802f0f22 0x1c013878f0f26 0x640018005062a 0x9c0078814804f) (w 0x192c60281de801f 0x25c40b400f801e 0x9e00c800310fe 0xbe0018099001d)) (q (w 0x14641108d490099 0x19f42b980450b96 0xd746534031800a 0x112c24980c3005a) (w 0x26f4077402d8f3a 0xc440c802d1026 0x140138573005e 0x9e00c8003001e))) (q (q (w 0xc08f885d02a9 0x840ea81d3112e 0x208400283150b96 0x254413781da8043) (w 0x9442e886b01aa 0x225c001811f000a 0x3c010888f1042 0x22140028575004e)) (q (w 0x3e6028019004e 0x3e007802f1029 0x401980490f09 0x20b401988168003) (w 0x100c00b40218032 0x142e5893f0d0e 0x9d40c2804e802f 0x9e37b87050dfe)))) (q (q (q (w 0xeac6db80f90255 0x401388ff074e 0x1b8452e85cb0f62 0x159c28c8a050d92) (w 0x3c01080050442 0x1bfc3938017059e 0x88428c8a051876 0x28f452e867d008a)) (q (w 0x172c00780210ace 0x5e0078023000a 0x16bc0bb87950f7d 0x130c5f486210a4e) (w 0x26b44e480d50982 0x15cc3d8800100b6 0xc0078021000a 0xcc00c867d008a))) (q (q (w 0x3c10c8023002e 0x600787b1180a 0x4238814b036a 0x11c46458008800b) (w 0x1600c80050002 0x1400084710015 0x221c03d80428003 0x160008019110a)) (q (w 0x43c6807b0f35 0x77a005c0470013 0xea005c00b003a 0x6a005c00b008e) (w 0x2c01480350092 0x1fac6a0400b8002 0x7ac0618c1b100a 0x1ec266879d03e6))))))) (q (q (q (q (w 0x2dc00380190002 0x144020400f8002 0x4005800f08e2 0x3c02b8034801f) (w 0x2c00280030ad2 0x6bc43c400b8002 0x3e000800b1146 0x1a7413280bb02b5)) (q (w 0x3c01a828d047a 0x228c32f800510f2 0x42002c0010016 0x2084002800f88e2) (w 0xd2002c0190016 0x14448887b004a 0x12443d400b8002 0x15a004c0010012))) (q (q (w 0xc004800b1532 0xe00c8001110e 0x26000801f0069 0x2400c80010c21) (w 0x1c40a40038006 0x4c00f800300f6 0x17c44740038006 0xc43c88a3000a)) (q (w 0xc410800f0002 0x21b464580038032 0x1600180f50002 0x144098c050021) (w 0x22a002c0190006 0xe0028003180a 0x400180671071 0x1b4c172882e800b)))) (q (q (q (w 0xc689880d0f0a 0x20d435280470032 0xc002807b011a 0x3469b8774800f) (w 0xe440f87970206 0x1ec0468007016a 0x401a80050006 0x227c47480ce800f)) (q (w 0x140018007106e 0xd3411d8054800f 0x13b4193803d16a2 0xc03d80d28013) (w 0x1b7c5f0400b800a 0x1ddc037842b0bee 0x23a4004400f8032 0x1400188370d52))) (q (q (w 0x21e4007888f0c8a 0x5441b800d15de 0x1400180070016 0x4c5778836800f) (w 0x1c001800508aa 0x1c22a8013007e 0x40c4064005800a 0x1e144158829153a)) (w 0x18fc0b787bd01ea 0xac0018839105e 0x1405f8001000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h91 h92 h100 h112 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4043,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u37 Z1961 37),(R Z2882 u184 184)⟩,⟨⟨(R Z189 u100 100),Z4143,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1217,Z2201,Z3227⟩,⟨Z521,(R u126 Z1533 126),(R u112 Z2473 112),Z3525⟩,⟨(R u79 Z776 79),(R Z1761 u100 100),Z2678,Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4062 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨⟨Z385,Z4164,Z385,Z385⟩,(R u57 Z1251 57),(R u112 Z2262 112),Z3295⟩,⟨Z566,Z1583,Z2548,Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),(R u37 (R u21 Z2720 21) 37),Z3983⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,Z1129,(R u57 Z2074 57),(R u121 Z3027 121)⟩,⟨Z455,(R (R Z1336 u92 92) u122 122),(R u14 Z2336 14),Z3318⟩,⟨(R Z615 u92 92),Z1634,(R Z2593 u122 122),Z3817⟩,⟨Z923,(R u37 Z1882 37),(R u126 Z2796 126),Z4003⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u14 Z478 14),(R u85 Z1482 85),(R u112 (R u79 Z2412 79) 112),Z3488⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1704 65) 101),Z2645,(R Z3902 u91 91)⟩,⟨Z981,(R u37 Z1910 37),Z2838,(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4047,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2895⟩,⟨⟨Z285,Z4148,Z285,Z285⟩,Z1221,Z2218,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z533 u15 15),(R u126 Z1544 126),(R u112 Z2478 112),Z3560⟩,⟨(R u14 Z791 14),(R u36 Z1771 36),Z2686,Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1082 21),(R u36 Z2023 36),(R u121 Z2935 121)⟩,⟨Z402,(R u121 Z1280 121),Z2276,(R u112 Z3300 112)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3701⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),(R u101 (R u85 Z2746 85) 101),Z3987⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),Z2086,(R u121 Z3039 121)⟩,⟨Z463,(R (R Z1340 u92 92) u122 122),(R u126 Z2361 126),Z3323⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1655 u92 92),Z2610,Z3824⟩,⟨Z929,(R u101 Z1891 101),Z2806,Z4008⟩⟩,⟨⟨⟨Z152,Z4120,Z152,Z152⟩,Z1180,(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨Z495,(R u85 Z1493 85),(R u112 Z2416 112),Z3496⟩,⟨(R (R u14 Z693 14) u142 142),(R u36 Z1725 36),Z2649,Z3907⟩,⟨(R Z988 u91 91),(R u101 Z1932 101),Z2842,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z2907⟩,⟨⟨(R u79 Z334 79),Z4153,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1226,Z2222,Z3260⟩,⟨Z542,Z1557,(R u112 Z2485 112),Z3632⟩,⟨(R u112 (R u79 Z810 79) 112),Z1782,(R Z2696 u100 100),Z3933⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R u112 Z2046 112),(R u121 Z2939 121)⟩,⟨Z406,Z1296,(R Z2299 u173 173),(R u126 (R u112 Z3304 112) 126)⟩,⟨Z592,Z1609,Z2579,Z3755⟩,⟨Z883,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2769,Z3991⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4094,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u14 Z470 14),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u126 Z2372 126),Z3351⟩,⟨(R (R Z669 u69 69) u78 78),Z1659,(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨Z936,(R u101 Z1896 101),Z2814,Z4012⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4126,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1197,Z2170,(R u126 Z3204 126)⟩,⟨Z505,(R u14 Z1503 14),Z2425,Z3503⟩,⟨(R u79 Z756 79),Z1730,(R u36 Z2655 36),Z3912⟩,⟨Z1027,(R u101 Z1937 101),Z2852,(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4058 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u101 Z1996 101),Z2911⟩,⟨⟨Z345,Z4157,Z345,Z345⟩,(R u57 Z1239 57),(R u112 Z2255 112),(R u126 Z3291 126)⟩,⟨(R u79 Z551 79),Z1566,(R u57 Z2490 57),Z3661⟩,⟨(R u112 Z821 112),Z1809,Z2700,Z3937⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R Z2060 u100 100),(R u121 Z2943 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3308⟩,⟨Z606,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3774⟩,⟨(R Z904 u20 20),(R u37 Z1873 37),Z2791,Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z474,(R u21 Z1449 21),(R (R Z2404 u15 15) u48 48),Z3424⟩,⟨(R u14 Z682 14),(R u37 (R u1 Z1678 1) 37),Z2641,Z3895⟩,⟨(R Z959 u20 20),Z1905,Z2829,(R (R Z4018 u20 20) u91 91)⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z512,(R u14 Z1514 14),(R u112 Z2462 112),Z3519⟩,⟨(R u79 Z772 79),Z1756,(R u36 Z2664 36),Z3917⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),Z2863,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4044,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1041 u92 92),(R u37 Z1969 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z190 u100 100),Z4144,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1218,Z2205,Z3231⟩,⟨Z522,Z1537,(R u112 Z2474 112),Z3545⟩,⟨Z777,(R Z1762 u100 100),Z2680,(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),Z2009,(R u57 Z2927 57)⟩,⟨⟨Z386,Z4166,Z386,Z386⟩,Z1256,Z2265,(R u112 Z3296 112)⟩,⟨Z567,(R u79 Z1587 79),Z2551,Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),(R u101 (R u85 Z2736 85) 101),Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4087,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨Z459,(R (R Z1337 u92 92) u122 122),(R u14 Z2347 14),Z3319⟩,⟨(R Z616 u92 92),Z1641,Z2594,Z3820⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),(R u126 Z2797 126),Z4004⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,(R u85 Z1169 85),Z2152,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z479,(R u85 Z1487 85),(R u112 Z2413 112),Z3489⟩,⟨(R u14 Z688 14),Z1712,Z2646,Z3903⟩,⟨(R Z983 u91 91),(R u37 Z1911 37),Z2839,(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),Z2897⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4149,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1222,Z2219,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z534 u15 15),(R Z1547 u78 78),(R u112 Z2482 112),Z3608⟩,⟨Z794,(R u36 Z1773 36),Z2688,Z3929⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u36 Z2030 36),(R u121 Z2936 121)⟩,⟨Z403,(R Z1282 u91 91),(R u37 Z2278 37),(R u126 Z3301 126)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1599 79),(R Z2564 u178 178),Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),Z2753,Z3988⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),(R u121 Z2093 121),Z3052⟩,⟨(R u14 Z465 14),Z1353,(R u112 Z2366 112),Z3325⟩,⟨(R u79 Z656 79),Z1656,Z2613,Z3825⟩,⟨Z930,(R u101 Z1892 101),Z2811,Z4009⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4121,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1182,(R Z2167 u122 122),(R u126 Z3193 126)⟩,⟨Z499,Z1496,(R u112 (R u79 Z2417 79) 112),Z3498⟩,⟨(R u79 Z751 79),(R u36 Z1726 36),(R u36 Z2650 36),Z3908⟩,⟨Z1016,(R u101 Z1933 101),Z2849,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4054 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z2908⟩,⟨⟨(R u79 Z335 79),Z4154,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1227,(R u112 Z2250 112),Z3261⟩,⟨(R u79 Z543 79),Z1558,(R u112 Z2486 112),Z3641⟩,⟨(R u79 Z811 79),Z1785,(R Z2697 u100 100),Z3934⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1105 85),(R u112 Z2051 112),(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),Z1305,(R u101 Z2304 101),(R u126 Z3305 126)⟩,⟨Z596,Z1614,Z2580,Z3756⟩,⟨Z900,(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2777 u62 62),Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u151 151),(R u121 Z2106 121),(R (R Z3102 u92 92) u122 122)⟩,⟨(R u14 Z471 14),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2382,Z3352⟩,⟨(R u14 Z672 14),(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u59 59) u179 179),Z3870⟩,⟨Z954,(R u101 Z1898 101),Z2815,Z4015⟩⟩,⟨⟨⟨Z172,Z4127,Z172,Z172⟩,Z1202,Z2181,(R u126 (R Z3205 u122 122) 126)⟩,⟨(R Z506 u78 78),(R u14 Z1506 14),(R u79 Z2426 79),Z3505⟩,⟨(R u79 Z758 79),Z1732,Z2658,Z3913⟩,⟨Z1028,(R u101 Z1938 101),Z2855,(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4059 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1242 57),(R u112 Z2256 112),(R u126 Z3292 126)⟩,⟨(R u79 Z556 79),Z1571,Z2511,Z3663⟩,⟨(R u112 Z822 112),Z1810,(R u37 (R u21 Z2710 21) 37),Z3939⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4081,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),Z2064,(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2322 101),(R u112 Z3309 112)⟩,⟨(R Z612 u92 92),(R (R Z1630 u64 64) u160 160),(R Z2589 u122 122),Z3810⟩,⟨(R Z906 u20 20),(R u37 Z1874 37),(R u126 Z2793 126),Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z475,(R Z1470 u157 157),(R (R Z2406 u15 15) u48 48),Z3427⟩,⟨(R u14 Z683 14),(R u101 (R u65 Z1692 65) 101),Z2642,Z3899⟩,⟨Z968,(R u37 Z1906 37),Z2830,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z179,Z4132,Z179,Z179⟩,Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z515,(R u14 Z1517 14),(R u112 Z2466 112),Z3521⟩,⟨(R u79 Z773 79),Z1757,Z2674,Z3920⟩,⟨(R Z1037 u92 92),Z1958,Z2869,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4045,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u37 Z1970 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z247,Z4145,Z247,Z247⟩,Z1219,Z2206,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z528,(R u126 Z1539 126),(R u112 Z2475 112),Z3546⟩,⟨(R u14 Z788 14),Z1765,Z2682,Z3925⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4065,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),Z2011,(R u57 Z2928 57)⟩,⟨Z400,(R u121 Z1268 121),(R u112 Z2268 112),(R u112 Z3298 112)⟩,⟨Z570,Z1588,Z2560,Z3690⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1815 u100 100),(R u101 (R u85 Z2742 85) 101),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨(R u14 Z460 14),(R (R Z1338 u92 92) u122 122),(R u112 Z2356 112),Z3321⟩,⟨(R Z617 u92 92),(R Z1653 u92 92),Z2601,Z3821⟩,⟨Z925,(R u101 Z1889 101),(R u126 Z2799 126),Z4006⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4118,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1170 85),Z2161,(R u121 Z3143 121)⟩,⟨Z488,(R u85 Z1488 85),(R u112 Z2414 112),Z3491⟩,⟨(R u14 Z690 14),(R u36 Z1723 36),Z2647,Z3904⟩,⟨(R Z984 u91 91),(R u37 Z1913 37),Z2840,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4050 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R Z1983 u167 167),Z2901⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4150,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1223,Z2220,Z3258⟩,⟨(R Z538 u15 15),Z1553,(R u112 Z2483 112),Z3609⟩,⟨(R u79 Z808 79),(R u36 Z1774 36),Z2691,Z3930⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R Z2035 u48 48),(R u121 Z2937 121)⟩,⟨Z404,Z1288,(R u37 Z2287 37),(R u126 (R u112 Z3302 112) 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1601 u91 91),(R (R Z2565 u58 58) u178 178),Z3753⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),Z2765,Z3989⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4092,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R Z3099 u122 122)⟩,⟨(R u14 Z466 14),Z1355,(R u126 (R u112 Z2367 112) 126),Z3327⟩,⟨(R u79 Z657 79),(R Z1657 u92 92),(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨Z932,(R u101 Z1894 101),Z2812,Z4010⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4123,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1190,(R Z2168 u122 122),(R u126 Z3199 126)⟩,⟨Z500,Z1500,(R u112 (R u79 Z2418 79) 112),Z3500⟩,⟨(R u79 Z752 79),(R u36 Z1727 36),Z2652,Z3910⟩,⟨Z1021,(R u101 Z1934 101),Z2850,(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4055 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z2909⟩,⟨⟨(R u79 Z343 79),Z4155,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1231,Z2252,Z3262⟩,⟨(R u79 Z545 79),Z1560,(R u112 Z2487 112),Z3644⟩,⟨(R u112 (R u79 Z812 79) 112),Z1791,(R Z2698 u100 100),Z3935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u112 Z2052 112),(R u121 Z2941 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2311 101),(R u126 (R u112 Z3306 112) 126)⟩,⟨Z600,Z1620,Z2583,Z3757⟩,⟨Z901,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2778 u62 62),Z3995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),Z2117,(R (R Z3104 u92 92) u122 122)⟩,⟨(R u14 Z472 14),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3375⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1672 1) 37),Z2626,Z3871⟩,⟨Z956,(R u101 Z1901 101),Z2823,Z4016⟩⟩,⟨⟨⟨Z173,Z4128,Z173,Z173⟩,(R Z1203 u20 20),Z2183,(R u126 (R Z3206 u122 122) 126)⟩,⟨(R Z507 u78 78),Z1511,(R u79 Z2427 79),Z3506⟩,⟨(R u79 Z769 79),Z1737,(R u36 Z2659 36),Z3914⟩,⟨Z1031,(R u101 Z1939 101),Z2856,Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4060 u91 91),Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨(R Z349 u69 69),Z4161,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),Z2259,(R u126 (R u112 Z3293 112) 126)⟩,⟨(R Z562 u91 91),(R Z1574 u15 15),(R u121 Z2516 121),Z3665⟩,⟨(R u112 Z823 112),Z1811,(R u37 (R u21 Z2716 21) 37),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z449 65),Z1322,Z2325,(R u112 Z3310 112)⟩,⟨Z613,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3813⟩,⟨Z920,(R u37 Z1875 37),(R u126 Z2794 126),Z4001⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3129 u62 62)⟩,⟨(R u14 Z476 14),(R u85 Z1475 85),(R u112 Z2409 112),Z3445⟩,⟨(R u14 Z684 14),(R u101 (R u65 Z1698 65) 101),Z2643,(R Z3900 u20 20)⟩,⟨Z969,(R u37 Z1907 37),Z2832,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,Z1215,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨Z516,Z1527,(R u112 Z2467 112),Z3522⟩,⟨(R u79 Z774 79),Z1758,Z2675,Z3921⟩,⟨Z1038,(R u37 Z1959 37),(R (R Z2880 u64 64) u184 184),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4046,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u37 Z1971 37),Z2888⟩,⟨⟨(R Z270 u5 5),Z4147,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1220,Z2217,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z532,(R u126 Z1541 126),(R u112 Z2477 112),Z3547⟩,⟨(R u14 Z789 14),(R u36 Z1770 36),Z2684,Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u36 Z2017 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z401,(R u121 Z1271 121),(R Z2273 u100 100),Z3299⟩,⟨Z576,(R u79 Z1589 79),(R (R Z2562 u58 58) u178 178),Z3694⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1819 36),(R u101 (R u85 Z2745 85) 101),(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4089,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R u57 Z2083 57),(R u121 Z3037 121)⟩,⟨Z462,(R Z1339 u122 122),(R u126 (R u112 Z2358 112) 126),Z3322⟩,⟨Z618,(R Z1654 u92 92),Z2607,Z3823⟩,⟨Z927,(R u101 Z1890 101),Z2802,Z4007⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4119,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1171 85),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨Z489,(R u85 Z1490 85),(R u112 (R u79 Z2415 79) 112),Z3495⟩,⟨(R (R u14 Z692 14) u142 142),(R u36 Z1724 36),Z2648,Z3905⟩,⟨Z985,(R Z1931 u166 166),Z2841,(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4051 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2906⟩,⟨⟨(R u79 Z331 79),Z4151,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1225,Z2221,Z3259⟩,⟨(R u79 Z539 79),Z1554,(R u112 Z2484 112),Z3613⟩,⟨(R u79 Z809 79),(R u36 Z1775 36),(R Z2694 u100 100),Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u112 Z2045 112),(R u121 Z2938 121)⟩,⟨Z405,Z1293,(R u37 Z2290 37),(R u126 Z3303 126)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1606,(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2766,Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1143 21),(R u121 Z2100 121),(R (R Z3100 u92 92) u122 122)⟩,⟨Z469,Z1358,(R u126 (R u112 Z2369 112) 126),Z3328⟩,⟨(R u79 Z660 79),(R Z1658 u92 92),(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨Z934,(R u101 Z1895 101),Z2813,Z4011⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4125,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1191,(R Z2169 u122 122),(R u126 Z3200 126)⟩,⟨Z501,Z1501,(R u79 Z2421 79),Z3501⟩,⟨(R u79 Z753 79),(R u36 Z1728 36),(R u36 Z2653 36),Z3911⟩,⟨Z1022,(R u101 Z1936 101),Z2851,(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4057 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z2910⟩,⟨⟨(R u79 Z344 79),Z4156,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1235,Z2253,Z3263⟩,⟨Z547,Z1562,Z2488,Z3651⟩,⟨(R u112 (R u79 Z813 79) 112),Z1808,(R Z2699 u100 100),Z3936⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u112 Z2057 112),(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),(R u112 Z3307 112)⟩,⟨Z604,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586,Z3767⟩,⟨Z903,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u126 Z2790 126),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2135,Z3105⟩,⟨Z473,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z3422⟩,⟨(R u14 Z681 14),(R u37 (R u1 Z1677 1) 37),Z2632,Z3872⟩,⟨(R Z957 u20 20),(R u101 (R Z1904 u69 69) 101),Z2824,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z175,Z4129,Z175,Z175⟩,(R Z1205 u20 20),Z2188,(R u126 (R Z3207 u122 122) 126)⟩,⟨(R Z510 u78 78),(R u14 Z1512 14),(R u79 Z2428 79),Z3517⟩,⟨(R u79 Z771 79),Z1755,(R u36 Z2661 36),Z3915⟩,⟨Z1034,(R u101 Z1940 101),Z2859,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4061 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,(R u57 Z1248 57),(R u112 Z2261 112),(R u126 Z3294 126)⟩,⟨Z565,(R u79 Z1582 79),Z2541,Z3666⟩,⟨Z830,(R Z1812 u100 100),(R u37 (R u21 Z2719 21) 37),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z87,Z4083,Z87,Z87⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u121 Z3026 121)⟩,⟨(R u65 Z450 65),Z1331,Z2329,Z3317⟩,⟨(R Z614 u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3816⟩,⟨Z922,(R u37 Z1878 37),Z2795,Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R (R Z2142 u58 58) u170 170),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u14 Z477 14),(R u85 Z1481 85),(R u112 Z2411 112),Z3446⟩,⟨(R u14 Z685 14),(R u101 (R u65 Z1703 65) 101),Z2644,Z3901⟩,⟨Z972,(R u37 Z1908 37),Z2837,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,Z1216,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225⟩,⟨Z520,(R u126 Z1530 126),(R u112 Z2472 112),Z3524⟩,⟨(R u79 Z775 79),(R Z1760 u100 100),Z2677,(R Z3922 u20 20)⟩,⟨(R Z1039 u92 92),(R u37 Z1960 37),(R (R Z2881 u64 64) u184 184),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
