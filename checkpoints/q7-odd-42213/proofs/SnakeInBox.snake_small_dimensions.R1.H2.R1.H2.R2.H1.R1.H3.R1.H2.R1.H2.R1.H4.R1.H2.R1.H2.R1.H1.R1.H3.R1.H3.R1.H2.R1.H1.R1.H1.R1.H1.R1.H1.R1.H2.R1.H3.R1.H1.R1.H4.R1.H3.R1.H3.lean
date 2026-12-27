import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2596465 : Store4 := (node (node (node (node (node (lf 548869) (lf 2031784) (lf 141302345474209) (lf 3424585)) (node (lf 945853788618653843) (lf 14295801989) (lf 13429734148749316948012) (lf 3441021)) (node (lf 29140078370853) (lf 16040845519) (lf 16577781975) (lf 11275321384)) (node (lf 3288719399) (lf 1794139) (lf 3293461) (lf 15772418144))) (node (node (lf 1409392645) (lf 1548349) (lf 129757942939812) (lf 3391835)) (node (lf 270345) (lf 57729259970569) (lf 69826572574767) (lf 116557896908816)) (node (lf 10847144907794660253730) (lf 62128917192721) (lf 2072701) (lf 14227767363)) (node (lf 3288719401) (lf 68725718605909) (lf 3326247) (lf 16913358972))) (node (node (lf 891803995215036551) (lf 1135011022429913260) (lf 9076870068535266394310) (lf 3359079)) (node (lf 846764701211852940) (lf 1695939) (lf 13577312605488510992432) (lf 14227767331)) (node (lf 11342766245) (lf 14430134419) (lf 1720444884832075870) (lf 16913031292)) (node (lf 97318390276241) (lf 139103322218709) (lf 3244337) (lf 97318390276241))) (node (node (lf 148439304617999) (lf 1597507) (lf 132506789404841) (lf 3408241)) (node (lf 6509830161) (lf 15906611405) (lf 811091) (lf 16912769148)) (node (lf 1532067) (lf 990909030104334484) (lf 3252619) (lf 14227955796)) (node (lf 1387137825643986964) (lf 123710025162959) (lf 3244349) (lf 1387137825643986964)))) (node (node (node (lf 1335429) (lf 8254890043) (lf 9445746397716005191840) (lf 3162443)) (node (lf 5704687637) (lf 1468229558850871362) (lf 16175177901) (lf 3383707)) (node (lf 10773132750418740527108) (lf 1712209) (lf 16712016089) (lf 116560312827956)) (node (lf 4228243471) (lf 6376087579) (lf 3473689) (lf 15033417824))) (node (node (lf 78582687194285503361908741) (lf 4094074925) (lf 57731273252903) (lf 3211615)) (node (lf 1269907) (lf 12101532526851584983048) (lf 110620845065368920025317422) (lf 16644177936)) (node (lf 127005338427527) (lf 132506252353741) (lf 1711436586065559612) (lf 15033172035)) (node (lf 3288703017) (lf 68725718556749) (lf 3457321) (lf 138554572243056))) (node (node (lf 4899020805) (lf 516143) (lf 9076870068535266164902) (lf 3506535)) (node (lf 990895282450497676) (lf 1679437) (lf 13577312604388730732592) (lf 15033172003)) (node (lf 11342749833) (lf 51132995510293) (lf 141304224751857) (lf 1753160)) (node (lf 1080961229026328744) (lf 16980386013) (lf 3473717) (lf 1080961229026328744))) (node (node (lf 13892722831) (lf 811075) (lf 16712016041) (lf 3506545)) (node (lf 1843361) (lf 1695823) (lf 2056439) (lf 11274838056)) (node (lf 4094042157) (lf 9076798002144061571270) (lf 3350935) (lf 138552693194836)) (node (lf 12148170901) (lf 14967038159) (lf 3408193) (lf 12148170901)))) (node (node (node (lf 1597575) (lf 12685107355) (lf 1859683) (lf 3293515)) (node (lf 117110136283283) (lf 127008023044231) (lf 16980484269) (lf 3506559)) (node (lf 12148121765) (lf 53331750412305) (lf 8389615707) (lf 12080472116)) (node (lf 16040468655) (lf 16846135515) (lf 3293467) (lf 16644882534))) (node (node (lf 11074183301) (lf 11658900734477227950124) (lf 13208364209916567371814) (lf 3342687)) (node (lf 14698373275) (lf 745549) (lf 132507191861423) (lf 11275624488)) (node (lf 22542605918217) (lf 1080987069898670284) (lf 141304224653533) (lf 876611)) (node (lf 3288670225) (lf 12839492374438441812044) (lf 3195179) (lf 16912466044))) (node (node (lf 4899282953) (lf 8523341871) (lf 62129454243881) (lf 3244397)) (node (lf 104464343318670) (lf 7315497029) (lf 9445818464107210014928) (lf 1925155)) (node (lf 483375) (lf 1531274456545656852) (lf 141304157634784) (lf 1925192)) (node (lf 483379) (lf 16980353229) (lf 3408183) (lf 483379))) (node (node (lf 7674638247921714299016) (lf 1859779) (lf 1007723) (lf 3506547)) (node (lf 319523) (lf 7449862223) (lf 2056403) (lf 14362673192)) (node (lf 11879686309) (lf 1108007568621101254) (lf 3514795) (lf 1753195)) (node (lf 846776247694688404) (lf 1585320401457348688) (lf 3522881) (lf 846776247694688404)))) (node (node (node (lf 1089541) (lf 16845889723) (lf 129757943185604) (lf 3424597)) (node (lf 117110136283269) (lf 57729259987013) (lf 69826572574823) (lf 98965710602256)) (node (lf 3154452519) (lf 53331750395921) (lf 16980599003) (lf 138550545711156)) (node (lf 12819226767) (lf 16846119067) (lf 3309861) (lf 16108052592))) (node (node (lf 11208302727) (lf 12685058221) (lf 128108608413863) (lf 3473761)) (node (lf 10403094669) (lf 1695949) (lf 1974385) (lf 1335363)) (node (lf 10920940892388331929636) (lf 14430150867) (lf 1153060609606910140) (lf 16107724912)) (node (lf 91882494582086001678942224) (lf 139103053766869) (lf 3326251) (lf 91882494582086001678942224))) (node (node (lf 1207006484530069517) (lf 175926021685296) (lf 16175145191) (lf 3285391)) (node (lf 122058542678158) (lf 15906513101) (lf 9445818463007429755056) (lf 16107462768)) (node (lf 1925293) (lf 121510599237829) (lf 3187075) (lf 1032264)) (node (lf 837768498751226002) (lf 1576312652513886286) (lf 3522871) (lf 837768498751226002))) (node (node (lf 10403094675) (lf 46734143692805) (lf 2056427) (lf 3219847)) (node (lf 1368227) (lf 14027448463) (lf 1728691) (lf 15771959336)) (node (lf 15906349229) (lf 136904298930391) (lf 3293453) (lf 16913186940)) (node (lf 170428463464486) (lf 123710025212121) (lf 3293511) (lf 170428463464486))))) (node (node (node (node (lf 141841429446660) (lf 1531963) (lf 123709622460577) (lf 3457353)) (node (lf 1220629) (lf 954875284410613892) (lf 13429788191944845393964) (lf 3506557)) (node (lf 29139809902597) (lf 14966972559) (lf 17249018103) (lf 12080144436)) (node (lf 4228259887) (lf 6376104027) (lf 3375385) (lf 131956428636256))) (node (node (lf 2483200005) (lf 4094124085) (lf 1892455) (lf 3178845)) (node (lf 153933775536136) (lf 12101532530700077023300) (lf 69826438291535) (lf 14362476560)) (node (lf 96218610196615) (lf 132506252353743) (lf 68726792364093) (lf 14228676692)) (node (lf 62125695688745) (lf 53332555767885) (lf 3375401) (lf 1032299))) (node (node (lf 1122313) (lf 1564735) (lf 9076870068535266394278) (lf 3408231)) (node (lf 990879889287708812) (lf 1794255) (lf 111225344864161882050265136) (lf 14228414548)) (node (lf 11879653543) (lf 14698569875) (lf 1720444884832075838) (lf 1032259)) (node (lf 132503030833321) (lf 15101305045) (lf 3375413) (lf 132503030833321))) (node (node (lf 9731956871) (lf 565315) (lf 136904835915945) (lf 3441009)) (node (lf 794657) (lf 14832738445) (lf 811059) (lf 1032227)) (node (lf 1925307) (lf 990910679573102740) (lf 3260675) (lf 15772319828)) (node (lf 1387141674136010772) (lf 15101321431) (lf 3277117) (lf 1387141674136010772)))) (node (node (node (lf 1597573) (lf 94905178124558541550665754) (lf 9445746397716005126304) (lf 3195211)) (node (lf 1243039680132456452) (lf 127008023109831) (lf 139104396091597) (lf 3408255)) (node (lf 11611218085) (lf 53331750412361) (lf 1153058410315186392) (lf 14362771508)) (node (lf 91277957943850287122137102) (lf 104576584825608357357961242) (lf 3490073) (lf 15435915366))) (node (node (lf 11074084997) (lf 8389107765) (lf 61029808365607) (lf 3277151)) (node (lf 1532059) (lf 12101532530700077023240) (lf 110621361574202983892762670) (lf 138548129792016)) (node (lf 783718705347707014) (lf 123709085556881) (lf 1711436585126035516) (lf 15033983072)) (node (lf 62125695672361) (lf 12839492374438441861204) (lf 3506473) (lf 16107159664))) (node (node (lf 2751602697) (lf 1040447) (lf 9076870067985174806694) (lf 3539303)) (node (lf 990895282853150860) (lf 6241787981) (lf 141303419363565) (lf 15033720928)) (node (lf 8560081976655523119240) (lf 1531274456545771588) (lf 141304224751841) (lf 15033172040)) (node (lf 1466419) (lf 139103053717709) (lf 3506485) (lf 1466419))) (node (node (lf 82209907356971112272592904) (lf 1614019) (lf 136905372803241) (lf 3539313)) (node (lf 15100813457) (lf 6376005711) (lf 2023635) (lf 13087604776)) (node (lf 7315267629) (lf 999917878962176198) (lf 3416479) (lf 14228111444)) (node (lf 12685058213) (lf 1008928926708973774) (lf 3440961) (lf 12685058213)))) (node (node (node (lf 1335443) (lf 16845873339) (lf 1892579) (lf 3342667)) (node (lf 12147925125) (lf 963883583311200390) (lf 139104127393965) (lf 3539327)) (node (lf 12148056197) (lf 53331750395977) (lf 8389615675) (lf 15772057652)) (node (lf 12819226791) (lf 14967070931) (lf 3326235) (lf 138553901154406))) (node (node (lf 13221666949) (lf 12685107381) (lf 13208337187768711561254) (lf 3375457)) (node (lf 14698111123) (lf 647235) (lf 131407143362735) (lf 12080021539)) (node (lf 26940786663433) (lf 1008921229322190992) (lf 141304224653501) (lf 1925187)) (node (lf 7583703081) (lf 123709890978005) (lf 3244331) (lf 7583703081))) (node (node (lf 92918464454791) (lf 12819316910) (lf 57731273269289) (lf 3309933)) (node (lf 122056529363086) (lf 7315628109) (lf 9445818464107210014896) (lf 1335403)) (node (lf 10994736881380318609442) (lf 119311307530437) (lf 141304157569248) (lf 16107044936)) (node (lf 12550840499) (lf 1826911) (lf 3424567) (lf 12550840499))) (node (node (lf 7674638256168252850316) (lf 1613893) (lf 1941739) (lf 3252619)) (node (lf 417827) (lf 14027448519) (lf 2056371) (lf 123156577386536)) (node (lf 15906250925) (lf 1108007568553951430) (lf 3522821) (lf 1925334)) (node (lf 516147) (lf 1585320401457348640) (lf 3547567) (lf 516147)))) (node (node (node (lf 1409359877) (lf 12550824091) (lf 129757943185572) (lf 3473749)) (node (lf 954862087049461892) (lf 44535120453641) (lf 62129856897103) (lf 9664225296)) (node (lf 56628003282983) (lf 62128917192777) (lf 16980598971) (lf 12080627764)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 3211559) (lf 2031723))) (node (node (lf 13355786375) (lf 139100905971885) (lf 131407143526567) (lf 3490145)) (node (lf 14832328845) (lf 1679555) (lf 62129856946225) (lf 1597603)) (node (lf 10920940888539839889416) (lf 14698586323) (lf 1153060609606779068) (lf 2031683)) (node (lf 97318524493969) (lf 14832853205) (lf 3457327) (lf 97318524493969))) (node (node (lf 9731940485) (lf 175926021685280) (lf 16712016103) (lf 3309935)) (node (lf 122058542629006) (lf 14832738501) (lf 1007715) (lf 2031651)) (node (lf 1433763) (lf 990910679573217476) (lf 3195139) (lf 14363033684)) (node (lf 1482805) (lf 1576329145188302926) (lf 3359035) (lf 1482805))) (node (node (lf 12013707411) (lf 11953832472922519257092) (lf 1941613) (lf 3375485)) (node (lf 1466531) (lf 14966972615) (lf 1126035161941164210) (lf 131952670539816)) (node (lf 15906218125) (lf 136904298930389) (lf 3211535) (lf 1753214)) (node (lf 16711590057) (lf 123710025179297) (lf 3342663) (lf 16711590057))))) (node (node (node (node (lf 1106053) (lf 4228358203) (lf 9445746397716005191888) (lf 3490121)) (node (lf 3556941829) (lf 1630279) (lf 16980517101) (lf 3539325)) (node (lf 10773132750418941878306) (lf 16040714383) (lf 17249018089) (lf 13087703092)) (node (lf 7449485359) (lf 6376087635) (lf 3408153) (lf 16644833376))) (node (node (lf 4630683653) (lf 8389107771) (lf 61029942616135) (lf 3277149)) (node (lf 18925174811) (lf 12101424440460528091144) (lf 69826438291503) (lf 123154966773776)) (node (lf 127005338443943) (lf 123709085573265) (lf 1711436586065690716) (lf 1753155)) (node (lf 3288719377) (lf 68725987057749) (lf 3408169) (lf 1925246))) (node (node (lf 1140924421) (lf 516155) (lf 8781695141208057757862) (lf 3424615)) (node (lf 990895282853200020) (lf 1794243) (lf 13577312605488510795824) (lf 1753123)) (node (lf 11342766217) (lf 8043744303020015894674) (lf 1720444884831944766) (lf 1597566)) (node (lf 132503030833297) (lf 139103322218701) (lf 3391797) (lf 132503030833297))) (node (node (lf 113809185431687) (lf 581699) (lf 16712081641) (lf 3457393)) (node (lf 6509830161) (lf 15906480269) (lf 679987) (lf 1335422)) (node (lf 1053944579064430754) (lf 119311441748167) (lf 3293443) (lf 131955623329876)) (node (lf 12685058227) (lf 15101321423) (lf 3350935) (lf 12685058227)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 9445746397715736690848) (lf 3244363)) (node (lf 12147925139) (lf 118211393151111) (lf 139104396091565) (lf 3441023)) (node (lf 12148088997) (lf 62127843434569) (lf 2056315) (lf 123157382692916)) (node (lf 11879702695) (lf 14967087323) (lf 3522841) (lf 15772467302))) (node (node (lf 13221568645) (lf 8389107757) (lf 61029808136231) (lf 3293535)) (node (lf 1794203) (lf 12101532530700077006856) (lf 132507192058063) (lf 9664708624)) (node (lf 1035923583015338118) (lf 132505178579089) (lf 141304224768237) (lf 15435874371)) (node (lf 3288702993) (lf 12839492374438441861196) (lf 3522857) (lf 16913465468))) (node (node (lf 4899086345) (lf 8523341871) (lf 1908841) (lf 3309929)) (node (lf 14966595739) (lf 7315529805) (lf 132507192107185) (lf 15435874339)) (node (lf 385069) (lf 1531274456545771540) (lf 141304224686305) (lf 15435874376)) (node (lf 434227) (lf 14832804045) (lf 3522869) (lf 434227))) (node (node (lf 114908697059469) (lf 1630403) (lf 893035) (lf 3359091)) (node (lf 15100813457) (lf 7449747535) (lf 2023603) (lf 11274879016)) (node (lf 7315234853) (lf 1108007568621101266) (lf 3449251) (lf 15034138720)) (node (lf 12685058197) (lf 1843297) (lf 3473729) (lf 12685058197)))) (node (node (node (lf 1597587) (lf 12819325107) (lf 15906709701) (lf 3375445)) (node (lf 14295408773) (lf 1035941177349128326) (lf 9298240007368015970476) (lf 10939924496)) (node (lf 6641602578041397330052) (lf 62127843418185) (lf 8523833435) (lf 131953475846196)) (node (lf 11745419407) (lf 16846151899) (lf 3178789) (lf 15436071014))) (node (node (lf 13221798021) (lf 139100906021045) (lf 13208364209916567142438) (lf 3408225)) (node (lf 10805797013) (lf 745551) (lf 1080995317913600174) (lf 12080930868)) (node (lf 26940786647049) (lf 1728595) (lf 141304224522429) (lf 1597547)) (node (lf 62125695639569) (lf 139103322218715) (lf 3260715) (lf 62125695639569))) (node (node (lf 92918464454789) (lf 4228358193) (lf 62129453998121) (lf 3342701)) (node (lf 122058542678170) (lf 14027432133) (lf 8892402629997261095088) (lf 1925283)) (node (lf 1433773) (lf 121510330785989) (lf 141303889133792) (lf 2031688)) (node (lf 12148170899) (lf 69825498701915) (lf 3473719) (lf 12148170899))) (node (node (lf 7674638256168252850312) (lf 46734412161093) (lf 1958123) (lf 3449251)) (node (lf 811043) (lf 14966989007) (lf 1859795) (lf 126455112319016)) (node (lf 12684992677) (lf 123709622509781) (lf 3547567) (lf 16107880560)) (node (lf 417831) (lf 1585320401457250336) (lf 3178821) (lf 417831)))) (node (node (node (lf 2483101701) (lf 16845856923) (lf 127558517031076) (lf 3490133)) (node (lf 270357) (lf 57729796874309) (lf 62129856897071) (lf 13087408144)) (node (lf 6912548903) (lf 53331750363153) (lf 16846119099) (lf 589891)) (node (lf 16040452239) (lf 1810525) (lf 3227943) (lf 2031851))) (node (node (lf 13355835527) (lf 16980091061) (lf 127008828350631) (lf 3514795)) (node (lf 12684894357) (lf 1794253) (lf 62129856913457) (lf 589859)) (node (lf 10920940892388331929608) (lf 14295916691) (lf 1139548160517701820) (lf 2031811)) (node (lf 132503030849705) (lf 16980353243) (lf 3178801) (lf 132503030849705))) (node (node (lf 11611021453) (lf 175926021586976) (lf 15638257833) (lf 3342703)) (node (lf 1318945) (lf 15906480325) (lf 1007699) (lf 2031779)) (node (lf 1532079) (lf 990910679573217428) (lf 3219847) (lf 123159530176596)) (node (lf 1387141674136125476) (lf 123710025195735) (lf 3391803) (lf 1387141674136125476))) (node (node (lf 12013756563) (lf 14295867589) (lf 68727060930637) (lf 3391869)) (node (lf 1859747) (lf 16040714439) (lf 16712130791) (lf 16644374568)) (node (lf 8707709976289488437388) (lf 123159866687700) (lf 3522833) (lf 126458870415456)) (node (lf 1474728) (lf 123709890961617) (lf 3375433) (lf 1474728))))) (node (node (node (node (lf 1204357) (lf 4094124083) (lf 8302034753247350751392) (lf 3539273)) (node (lf 5704425477) (lf 56630151028807) (lf 16175177933) (lf 3359103)) (node (lf 10773096719422698307588) (lf 8781650092566125265038) (lf 17249018073) (lf 12080185396)) (node (lf 3154436111) (lf 8255168603) (lf 3424537) (lf 138553498501216))) (node (node (lf 4630814725) (lf 68723570860085) (lf 61029942616103) (lf 3342685)) (node (lf 18925436955) (lf 99135754491495030974873608) (lf 69826438094895) (lf 131951059927056)) (node (lf 127004935774343) (lf 132505178595473) (lf 1711436586065690684) (lf 1753283)) (node (lf 7583703087) (lf 68725987057741) (lf 3424553) (lf 16644964464))) (node (node (lf 2751537157) (lf 8523341883) (lf 9076843046387410583718) (lf 3457383)) (node (lf 990895282853200012) (lf 1053962173398220994) (lf 13577312605488242360368) (lf 1753251)) (node (lf 11879653541) (lf 1744981) (lf 1720444884026638398) (lf 14227767368)) (node (lf 132503030800529) (lf 15101305037) (lf 3424565) (lf 132503030800529))) (node (node (lf 11745239183) (lf 680003) (lf 16175145129) (lf 3482023)) (node (lf 1319057) (lf 8707854109071898083468) (lf 1666398938913718322) (lf 98967321215016)) (node (lf 3288703013) (lf 122610110881991) (lf 3326211) (lf 16644735060)) (node (lf 12148170917) (lf 14967070935) (lf 3375425) (lf 12148170917)))) (node (node (node (lf 1335431) (lf 12685107379) (lf 9445746396616225063072) (lf 3260747)) (node (lf 14295408787) (lf 127007486173319) (lf 16980484301) (lf 3473791)) (node (lf 11342749829) (lf 62128917192783) (lf 8523849851) (lf 126455917625396)) (node (lf 12819243183) (lf 14832853203) (lf 3162395) (lf 131956831289446))) (node (node (lf 13221601413) (lf 68723570810925) (lf 13208364209916567371846) (lf 3318163)) (node (lf 14698111123) (lf 647245) (lf 132507192058031) (lf 11274616867)) (node (lf 1384489) (lf 132506252353681) (lf 139105067180253) (lf 15436636262)) (node (lf 7583703085) (lf 12839492372788973043788) (lf 3162411) (lf 2031742))) (node (node (lf 40134926016521) (lf 8523341883) (lf 62129454243913) (lf 3178861)) (node (lf 14966595727) (lf 6241755205) (lf 141303419347153) (lf 15436374118)) (node (lf 483373) (lf 1531270608053633044) (lf 141303956250849) (lf 876616)) (node (lf 3959857203) (lf 16980353237) (lf 3359031) (lf 3959857203))) (node (node (lf 6493974569610265067656) (lf 1728707) (lf 909419) (lf 3391859)) (node (lf 303139) (lf 6375989319) (lf 2056419) (lf 116559507521576)) (node (lf 7315365933) (lf 1108004270019068102) (lf 3490053) (lf 15436791910)) (node (lf 12148056213) (lf 53332689952801) (lf 3506497) (lf 12148056213)))) (node (node (node (lf 873787397950718084) (lf 12819325083) (lf 15906414757) (lf 3391829)) (node (lf 14295670933) (lf 44535120453701) (lf 1957999) (lf 92368640737296)) (node (lf 1368103) (lf 62128917192781) (lf 8523833403) (lf 16644472884)) (node (lf 16040452263) (lf 14698569883) (lf 3227941) (lf 16107044971))) (node (node (lf 7231862348606289805445) (lf 16980091067) (lf 13208364209366475784230) (lf 3440993)) (node (lf 14832378011) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 548899)) (node (lf 10920688686960707141640) (lf 6107603027) (lf 1153060609606910172) (lf 16107044931)) (node (lf 7583703057) (lf 15101305051) (lf 3309867) (lf 7583703057))) (node (node (lf 92368171745412) (lf 4094042145) (lf 1621357445551800360) (lf 3211631)) (node (lf 999903581619568782) (lf 14832771277) (lf 9445818464106941382832) (lf 16107044899)) (node (lf 1417379) (lf 117112149942421) (lf 3162371) (lf 16912449608)) (node (lf 12550824083) (lf 69825498701903) (lf 3506487) (lf 12550824083))) (node (node (lf 7674638256168252833928) (lf 42336097181701) (lf 1925347) (lf 3187075)) (node (lf 1351843) (lf 16040730831) (lf 1859763) (lf 11275165736)) (node (lf 15906218149) (lf 136903762043093) (lf 3383707) (lf 2031830)) (node (lf 516135) (lf 1585320401323032608) (lf 3211591) (lf 516135)))) (node (node (node (lf 4630585349) (lf 9224227824150620029082) (lf 129757540286628) (lf 3539285)) (node (lf 172041) (lf 44535120437257) (lf 69826572574799) (lf 9664266256)) (node (lf 6912598055) (lf 62127843385361) (lf 1135045110511911098) (lf 1597512)) (node (lf 1450033) (lf 53332555817045) (lf 3309863) (lf 16912449643))) (node (node (lf 13356032135) (lf 16980091053) (lf 131407143297191) (lf 3539297)) (node (lf 14832377997) (lf 1925325) (lf 13577312605488510992464) (lf 1335368)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 1153060608667254972) (lf 16912449603)) (node (lf 132503030849681) (lf 123709890928845) (lf 3211569) (lf 132503030849681))) (node (node (lf 13758505101) (lf 175925887369248) (lf 136905372803303) (lf 3375473)) (node (lf 270353) (lf 13758931085) (lf 1007667) (lf 16912449571)) (node (lf 1925295) (lf 972894631594852500) (lf 3227907) (lf 126458065109076)) (node (lf 1387141674136125460) (lf 15101321435) (lf 3178813) (lf 1387141674136125460))) (node (node (lf 14161240211) (lf 13758931077) (lf 68727060930605) (lf 3416479)) (node (lf 1351717) (lf 13893165199) (lf 16712130775) (lf 138549740404776)) (node (lf 1433647) (lf 136354476007636) (lf 3277077) (lf 15033262176)) (node (lf 2031796) (lf 123709890961569) (lf 3408201) (lf 2031796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ece11083cf0a79 0x161c3dac6750c6d 0x1ee628785448f6f 0x1eee29284dd0695) (w 0x77a3dec4dd0a89 0x1f060e687bf8112 0x160c3e1c6890b9d 0x1f1e33f867c8f8b)) (q (w 0xb6c06447c98c6a 0x4640fc47cb85be 0x16cc083815304a2 0x157c2ac85610b2a) (w 0x150a3e6c0030aae 0x121429b47cf8932 0xb1a3e9c5190fa3 0x5a3eac3e507be))) (q (q (w 0xd6c1ae8033011e 0x14dc278835c8faf 0xdb428082948fb3 0x1a2434347db86d6) (w 0xdc23efc67b0fbb 0x19821b5c36b09d6 0xdc625f85250f8e 0x1f8638a84850e31)) (q (w 0x1f8e3b284850ed1 0x18523f2c4e90a6d 0x19fc2f447e78d12 0x1fae33c860a8fd3) (w 0x1fb634386890c65 0x19b427347ef87ea 0x19d42e3466d8aee 0x1fce3e185c28fe3)))) (q (q (q (w 0x18d43fac67f0c2d 0x1fe631e863a8fef 0x1ff61fa87fb8bde 0x7823ffc7e90b89) (w 0x1862400c56b0b8a 0xf8c1b648038cea 0x201e1258544900b 0x179a404c6890bcd)) (q (w 0x9740fc880b8f86 0x6240c381f8901b 0x6260e681e0830f 0x203e1ce847b0a79) (w 0x197a408c4ff0ef5 0x121429f48138d12 0x16dc3178610902b 0x5a40bc153056e))) (q (q (w 0x15a42dc48198122 0xce41ae45b982a6 0x207611e853a9037 0xb1a40fc3cf06b9) (w 0x1712410c3bb079a 0x1cf400b48238cfe 0x122c29f473d8dba 0x18f42e5482587a2)) (q (w 0xd3c0f088278c3a 0xfda415c1cd1053 0x1ef41a747f78fee 0x20264048686905b) (w 0x18723fbc7f706a1 0x209c1a7482f8c7a 0x20ce34486409063 0x134241ac5150a89))))) (q (q (q (q (w 0x14641cd4837890a 0x20ee24284d29073 0xd3a41ec3bd058d 0x16dc0a9483f89ca) (w 0x204e40986868b6f 0xb1a420c3c91039 0xe6a421c38d05b6 0x1f3a422c343015e)) (q (w 0xa2c3a448479012 0x202e405825a9093 0x1f6a425c281002d 0x1fc4340484d8672) (w 0x208641087d68fe3 0x20623f8c7f10a51 0xb6c20c48198132 0x1d441c682c705c2))) (q (q (w 0xe5413e82c6909f 0xcc00b807b09f6 0x2134427835d06b6 0x1d4414987470672) (w 0xfc07c84fd04da 0x77a426c43d0872 0x92c3bd484f8ffe 0x6cc406485184b6)) (q (w 0x15243bd87750496 0x215623d841a90a7 0xd7242bc28106bd 0x147a421c35f1086) (w 0x21660af815d072a 0x14a40fc87c30cf5 0x106242dc50f0496 0x201a42ec2d505b2)))) (q (q (q (w 0x7e426f87db07a6 0x179c2bb85cf0d0e 0x7e242fc24b04ba 0x179c12d48618496) (w 0x92c40581f890c7 0x1fa63f4867c9017 0x19d42f5486584b6 0x147427d48678b4e)) (q (w 0x21ae27281de90d3 0x2082436c0dd01b1 0x9b4149886f8672 0x7f2438c03f01f2) (w 0x3fc20d4873825e 0x21de07380d890eb 0x18dc43cc6750c01 0x21f61fa82ab10f7))) (q (q (w 0x1a3443fc6750ba5 0x220e2a281f91103 0x16cc442c6730abd 0x9cc20c48878006) (w 0x10740bb84949113 0x8ec0b2488b8832 0x223633a85a68477 0x8d411d488f8cc6)) (q (w 0xc442860c8477 0x87428f4885856e 0x22460ea84fb0102 0x14a2449c0a901b5) (w 0x22561fb87c98f92 0x77244bc2811115 0x19fc2ff4899839a 0x92c406489b8c2e)))))) (q (q (q (q (q (w 0x2b41de839a901b 0x227e247841a913b 0x22860eb851b09f5 0x9fc085801702ca) (w 0x228e24784190836 0x592452c1cd03f1 0x20f2453c237047e 0xcc173483d87a2)) (q (w 0xb1c0b280170926 0x31c05680ab00f2 0xb9e41e88a70196 0xb1c00b85191089) (w 0x20f4173805f00b6 0x1fb42a242e781ce 0x34c10b8252908b 0x15a42b348a981b2))) (q (q (w 0x15a642a85248acf 0x4aa455c5070fb5 0x22be01f88ad81f2 0x22c634887f907e1) (w 0x137423d88890695 0x185c33e85290a56 0x15642fa827a9113 0x17d615b860904f7)) (q (w 0x4aa459c1e703f9 0x92c45248b5831a 0x22e628c84fa916f 0x5921f5c3eb0726) (w 0x146428d82c70926 0x20f4453853f0a76 0x22ee1be850a8927 0x22f61a582730839)))) (q (q (q (w 0x14a245fc48f058d 0xc6c1fa48c18a1e 0x231633d85289187 0xfcc463c7fb04b5) (w 0x232e272834a9193 0x1492466c26d0525 0xd3430c856d0d02 0x23464328528919f)) (q (w 0x77c469c7ff04b5 0x15dc2e788a491ab 0xc6c1fb48d78cf6 0x235c071870711b3) (w 0x15a433e856b0c6a 0x1f241f94569874a 0x235e1bb850a8f93 0x97246dc0e700e9))) (q (q (w 0x50c09548dd8366 0x1fa429348df831a 0x38c115880a91c3 0x7ec38588e3839a) (w 0x239608b80f90256 0x15c42d588750275 0x115418d82ab0c0a 0x1bc43ba849500a2)) (q (w 0x5540c6812509ae 0x1d2415c82f311ca 0x9b43bd87730526 0x10fc01f8117050a) (w 0x21d621c8521087a 0x1812472c47f0a4d 0x23a62d588e78c7a 0x115418d813d0556))))) (q (q (q (q (w 0x12ec29348eb8366 0x7ec471870891db 0x21dc19948ef822e 0x63426b84d305b2) (w 0xfb409581950326 0x15d42c648f181f2 0x23ac47887648b1b 0x10e401f8117050a)) (q (w 0x23bc3778051087e 0x235c1b3876b0e8e 0x13f428588750516 0xc241fb48758872) (w 0x1c542b584d70c6a 0x11ec29285690cfa 0x50c20d80e30496 0x45c38d850f0282))) (q (q (w 0xe9421e843f0872 0xd4440186808ad3 0x107423d82730a4a 0x13741a648ef8836) (w 0x15c4340861d0a52 0x23c62e385cb0ada 0xe9411588f38f82 0x7ec2b488f58112)) (q (w 0x157e2af80028ad3 0x3fc47748f78ac2 0x77c0f184df11f3 0x23ee1d2822b11e2) (w 0x13942b686190699 0x23c429481df0d02 0xd4444d82a491fb 0x10f421c88fa91ff)))) (q (q (q (w 0x240e43a89018112 0x20247ec22b11f9 0x13ec00b851f0732 0x5740f381ef0226) (w 0x4ac0fe890582be 0xd94483c52101f2 0x9b4477850b06fa 0x10e401f83ed09fa)) (q (w 0x15a41d28347087a 0x23fa484c50f10ea 0x107426b82730612 0x63447589050f56) (w 0x142c1be83650256 0x2424380871b00a2 0xfb427e828504da 0x10e401f811701f2))) (q (q (w 0xd1c290843d087e 0x240c43a8569074a 0x11ec483841a9213 0x1eea485c50f0a4a) (w 0x106c20e847b04e6 0x242c38d812b120a 0x148407c86170cfa 0xc2426b490d874a)) (q (w 0x9cc16e82a5092a 0x57c0c6841b083a 0x9b4095890702aa 0x148401f80f9050a) (w 0x24342b585ff013e 0x9b4285837d06ca 0xd1c21e83ed09fa 0x21d42b489031212))))))) (q (q (q (q (q (q (w 0x241e01f8439087e 0x1d4c071824b11b9 0x237437849098dda 0xdf246ec0e30496) (w 0x7e2487c34707da 0x9cc465c6191196 0x15ac20e856d0ba2 0x2434482824b0d02)) (q (w 0x4ac48783651216 0x241c28587590e0e 0x21d41d285691206 0x45c07c84fd04da) (w 0x148421e8439007e 0x15b42e788ca8ad3 0x21d633d86810aee 0x44c465c2d50505))) (q (q (w 0x149423d841b09aa 0x21d61a3827310ea 0x121c163833f1209 0x92c43a8419083a) (w 0x7f40af850f0a42 0xe9408b80f90256 0x232e01a88ca90eb 0x21a2481c41b09aa)) (q (w 0x240c20c4905867e 0x13f445a88749207 0xfb4290855301f2 0x22d604488fc90eb) (w 0x1494184847b09a9 0x18d434088fd87ee 0x185c30c856b0ada 0x19ec47e4619874a)))) (q (q (q (w 0x241e1d288fd8c66 0xc32b86790ab5 0x3cc1eb846f0952 0x156e0fc88070a86) (w 0x10e401f826d10e9 0x15a4145843d087e 0x7e427288bc90eb 0x241c12585770b9e)) (q (w 0x21d40a081430c32 0x10f421f8439022e 0x154c07183a50a1e 0x21d61f685690a42) (w 0x972168c2d10a49 0x22f62f38907033e 0x18242ac864f0901 0x20c1a84609856e))) (q (q (w 0xfdc3da85a6920f 0x16b62ba85ac8f6b 0x7e4485c5750bb1 0xfdc43d82a4921b) (w 0x24460928164921f 0x244e18d84550555 0x2240c4491580a2 0x17362ba85cc8313)) (q (w 0x1492443c88702a5 0x574095491788f6 0x75415e84fb0a3e 0xd400b82830682) (w 0x3e413684190836 0x21ec1fb4919807e 0x1ed63da81369237 0x23ac35381b1063a))))) (q (q (q (q (w 0x1ed248ec0e300a2 0x1a7c0d9804b0642 0x1a7e071891d0ea6 0x43414182bf1231) (w 0x9b420c841b006a 0x28c04180808f6b 0x121c16380e30732 0x1c0402889130f56)) (q (w 0x15ac2c285ff0eb2 0x13ec28685250cfa 0x44c00b834103aa 0xfc07c828504da) (w 0x243a1ccc47b08e6 0x144356890f863a 0x1d64380807101c6 0x6540c68495099e))) (q (q (w 0xb4017812b02aa 0x107413982dd0506 0x1ed423981fb0732 0xfc07c828504da) (w 0x22447d43998a42 0x38c05144cf8e36 0x137c47881de8f6b 0x22d645a822b0112)) (q (w 0xe6426748f18dce 0x10f421c84fd10ea 0x15a41d2828b068e 0x133e18d82a28733) (w 0x7e243ac5b302a5 0x37405148fb89c6 0x183630682b69233 0x247611c823302c9)))) (q (q (q (w 0x19923f4c7e90a55 0x247e31c86658cce 0x24863d885490f55 0x248e07c88df09ad) (w 0x249640e84f303e1 0x1444754927847a 0x5941a088a09253 0x2286087810b002e)) (q (w 0xbc27d821b0191 0xb1c141833f0066 0x14b4248848f02ca 0x106c20e85330a62) (w 0x24a438081251142 0x9b449087a50eb2 0x45c07c84fd050a 0xa2c21e8439007e))) (q (q (w 0x124a299c3470f62 0x22863d280f9024a 0x106c24289290f55 0x1612495c117050a) (w 0x1062496c5c50cfe 0x1eac49184851196 0x2284380892b1252 0x9b43d885330eb2)) (q (w 0x10e401f8117050a 0xa2c1a3843d087e 0x7ac0ba81148a67 0xd414182db0a7e) (w 0x50445948a18832 0xd1c07c88a09167 0x22cc27d48a18282 0x11cc24782c70a32)))))) (q (q (q (q (q (w 0x142c1b2826d1142 0xa2c21e843909fa 0x232e07380769143 0x1bb43a981b310bd) (w 0xb7c02b80709257 0x24be20c803505aa 0x24a442f81b10d4e 0x9b414280e31256)) (q (w 0x6dc49786968d4f 0x63435386fb10be 0x1464163812b032a 0x13f413684fb08f2) (w 0x10f421c803f01f2 0x141c1cc85330516 0x15240a080e31166 0x1062353c1171142))) (q (q (w 0x1a9c1a08017006a 0x10e401f80f904da 0xcfc45f46a7887a 0x1a9c239852d09f6) (w 0x10f427e826d1166 0x2182353c8a10516 0x217e48485eb10fe 0x21de0db88770d2d)) (q (w 0x229243fc02b00ad 0x1c5412581890fe6 0x228604481e08fe7 0x22ce2a481431075) (w 0xdb23f9c1170fe6 0xe741e9853b0a0e 0x13e427983f707ea 0xa7c1e9882c917f)))) (q (q (q (w 0x152428387530fb6 0x14e42398492905b 0x13cc27c88bf105a 0x13ec23c8492905b) (w 0x2426136850b06ca 0x155c2ac8595020d 0x152439b892b8006 0x28c00e882d1212)) (q (w 0x160c30a86330d1a 0x173c2e985770ada 0x202c43082210452 0x4bc136824b039a) (w 0x3e4071808901de 0x4943f9803f022e 0x10f414583990a66 0x1fce27e8439087e))) (q (q (w 0x10e43f988b30e29 0x180a3f9c1fb087e 0x20b62c486038cce 0x59203ec07d03b1) (w 0x12441cd84fb0436 0x106c16385310a5a 0x20b405148a39146 0x106c23988a2905b)) (q (w 0x98c49548a384da 0x1854450834f01de 0x173c0d785770b86 0x2240e688a5101a) (w 0x227c16348b38496 0x45c45987131213 0x3e400b801901c6 0xd0419f826d007e))))) (q (q (q (q (w 0xfc07c88a3066a 0x4bc145843d0872 0x137c40348a3824a 0x22ce2e7868710c2) (w 0xfd4319892b8aee 0xf9c163492f81c6 0x228c20d889f08e6 0xa2c21e826d03f6)) (q (w 0x1fcc27e84390d4e 0x202a3f9c3990a66 0x1c4c29c81cd0442 0x38c249847308f2) (w 0x9b409287f303f6 0x14cc145811701f2 0x21dc40647f38732 0x72c4064877839a))) (q (q (w 0x2d434b81f1036e 0x8f406c80db01ce 0x38c49488770dce 0x124429e4877850a) (w 0x24c62f5825c9147 0x21da499c33f1211 0x6540c9892f07a6 0xfc08b80f90256)) (q (w 0x1a9c1cc85330636 0x13434b48778fe6 0x20b4489493580a2 0x1edc1fb493780a2) (w 0x242249dc0a31273 0x217c0e584fb0a32 0x106a42fc7510972 0x13f442f49098922)))) (q (q (q (w 0x10f41368933022e 0x1fcc3a886a70516 0x21dc21c83990a66 0x1074139834e90bf) (w 0x15d431f48778112 0x218411085d9117e 0x146427d81cb1016 0x134c2458575858e)) (q (w 0x6540c9818d10da 0xc2408b80f90256 0xd943a885491246 0x1d4c2a4850b06ce) (w 0x10e401f84fd04da 0x1766145843d087e 0x22445287c50145 0x20c41e8926917f))) (q (q (w 0xd3c13c855a907b 0x185c43084df09ca 0x15dc2b585cf0d0e 0x20f405185830b0a) (w 0x1cdc0fe80e30496 0x1f3241ec6fb00a2 0x20ec41e47cd8206 0x45c211826d0a0e)) (q (w 0x5fc0af828b087e 0xfc07c812b031a 0x1a9c3f9885f0bb2 0x20f621c83990a66) (w 0x22122a2c4df0a89 0x28c1f98087073e 0x22cc2bb85830c66 0x38c49783130616)))))))) (q (q (q (q (q (q (q (w 0x248c1e987da9247 0x1e5c36b86fb00a2 0x20f428585490e6e 0xfc08b84fd04da) (w 0x14cc2ec828b0872 0x24cc3f9885f0732 0x1a9c3f9812b02be 0x10e401f80f904da)) (q (w 0x22422ecc28b087a 0x5c1a080b300f2 0x64c2ad80db0032 0x137c07c817f032a) (w 0x2ce125811710c2 0xd3c2adc7f50b09 0x1a9e04380490146 0x4aa3f9c3a30695))) (q (q (w 0x1c64059883d83f6 0x1a1c45988a507a6 0x13f4211885f8b9e 0x1cfc3d0811701f2) (w 0x155c00148918496 0x8c42ef89278ab2 0x7340e8873f0dbe 0xa741a483f68bbf)) (q (w 0x1bfc028813b0146 0x3fc450871903f6 0xa763ab8273083a 0x248c1e980ad01b5) (w 0xb1c02881950326 0x7ec24386ff0256 0xd1c08b80f91206 0x1b7c3d0879f0eae)))) (q (q (q (w 0x240e01f826d0e7e 0xcd43de83d31155 0x240c38c8089069e 0x174c2b6868d053a) (w 0xfc08b826d10c2 0x1a9a14ec24b01c6 0xa7427285df04f2 0x97412d819f02d2)) (q (w 0x170c2f386150c66 0x22442bb85830b46 0x10fc21c803f04da 0x1ea43ab828b087a) (w 0xa76299824b01c6 0x2b4063806d01a5 0xb1c1e9839d01ce 0xb6449783f70666))) (q (q (w 0x88426984d70612 0x18cc12e825b033e 0x1e841f6826d0bce 0x217a036c24b01c6) (w 0x92c14e806d0aee 0x3e427e842304da 0x10fc21c803f022e 0x1cfc3d0828b087a)) (q (w 0x221a036c5330f52 0x1241148223034e 0x73445f880b101a 0x92c37f81fb0e32) (w 0x45c14280e31252 0x1cfc36f879f0eae 0xe642ec853300da 0x16a214ec77900db))))) (q (q (q (q (w 0xe662c483338cce 0x9ee001827b0aad 0x14ce07780f31141 0x92c43087c31179) (w 0x155e1f6877b0aa6 0xa7448081fb0e15 0x7cc12e45a980da 0x15ac3ba85e90366)) (q (w 0x13941a686170c32 0x174e07183a509be 0x1dea2abc0e30aad 0x6342e985570a1e) (w 0x3e42d4812b0de2 0x10fc21c803f022e 0x155e036829d0ad2 0x221a2d4c0f91079))) (q (q (w 0x22242e9c22d044a 0x1dc43628725074a 0x17a42e988508bb3 0x5fc07185d90ad6) (w 0x1c2c2ab80870b52 0x1c9436287711202 0x1b421e8439007e 0x742af429d853a)) (q (w 0x170c2d981890ac2 0x8a40d3857702a6 0x202c40685cf0446 0x92c0e68861117e) (w 0x157e05682c68aaf 0x17ac2b0c6750b0d 0x1dec2ab87748b0f 0x45c39286c50ee2)))) (q (q (q (w 0x4da2abc0e30a92 0x1a8c0f8804b01fe 0x36406d80e7016a 0x72c2b683eb0b4e) (w 0x6540c985eb1092 0x237449481b310a6 0x8f40fd86f10256 0x155c385877b0eea)) (q (w 0x13f4142854901c6 0xfc08b80f907da 0x2d6036829d087a 0x22ea09bc0f911bd) (w 0x13f41a3806d016a 0x1dd2036c43907da 0x212426b86f11252 0x2d614282f30516))) (q (q (w 0x134c24583090ae9 0x1bbc494876509ae 0x235c1b287470ed6 0xa1413680b5119a) (w 0x10f421f803f022e 0x10e427e850b00da 0x57c0c6812501c6 0xfae3b18492853b)) (q (w 0x155e04280490145 0x9b426b82f30525 0xdf414584928adb 0x3e41f6826d0ec6) (w 0x13f4036850b053a 0x236c35144938872 0x7343bd880d036e 0x1c2c07182ff05e6)))))) (q (q (q (q (q (w 0x45c2498377119a 0x50c0fd850b007e 0x124e21c84fd028a 0xfaa2b6c56d0ee9) (w 0x124c2b6828b11ae 0xfc07c826d0286 0x10e427e806d087e 0xa7614e88af053a)) (q (w 0x4ec12781ab0f99 0x173c2d581f9027a 0x17f430285770ae2 0x73402884551226) (w 0x1bc438587490ef6 0x6ae39286c50ee2 0xcc21f5c7e309a5 0x188c1d782e70592))) (q (q (w 0xfdc2ac83d307aa 0xc6c31985af125e 0x21342bb81530d42 0x8a411181b7034e) (w 0x202c406828b0b9e 0x734092875b03f2 0xfb413681fd0496 0x148401f811701f2)) (q (w 0x1dac3b187610d82 0x141c07185490eca 0xb9e0368709053a 0x1bbc249c9290e8d) (w 0x45c14282e703f6 0x1b414e85490eca 0x1a8c07388a885cf 0x6ac4068125036e)))) (q (q (q (w 0x1dd407182ff039a 0xa1413682930e16 0x6ae1e9803f022e 0x1566041839d06b9) (w 0x15b61bb833906d9 0xf4c2a481ab09fa 0x1dd418d892e8357 0x1f5c19c85718e92)) (q (w 0x45c07c826d079e 0xb9c0d58549007e 0xddc2b84575853a 0x152408b81ab0aea) (w 0x21c20d5c2e7053a 0x1dec145857186ee 0xb9c2d4c7a50aeb 0xcf442541ab8356))) (q (q (w 0x20641e7835d06c6 0x141c13680f9007e 0x6ae14e82e70356 0x3e4136828b10dd) (w 0x141c37886f9007e 0x6ac0fd86ff0ad2 0xb0c0d5851e853b 0xb0e01f826d0526)) (q (w 0x5c173c2810839 0xb0c27d833d0ad3 0x10e427e81e503d6 0x9b40ae80f9087a) (w 0x15a20f2c03f02be 0xddc43742c383aa 0x3e413681e50516 0xdb20f2c15f007e))))) (q (q (q (q (w 0xa2c1bb83391086 0x3e401f881909fa 0x2d22b4c15f04da 0x10fc21c81170a0e) (w 0x2d601f826d0526 0xcf40f88035002d 0x20641ae836309f2 0x9b407c803f016a)) (q (w 0x15a40f2818d03f6 0xb0e0f382c28b67 0x1a7c03a80bf00e1 0xcf41af841709aa) (w 0x3fc43f8113002e 0xe7405a82c303e2 0x10e408b82850b66 0x3e440c843d087e))) (q (q (w 0x6340ca829d03f6 0x15a414982f303ca 0x7ec095803f04da 0x234205ac03f01f2) (w 0x124a05fc50f0496 0xf5c25441e5850a 0x15dc34388b30a86 0x16c42ae865711fa)) (q (w 0x2fc116822502a6 0x1d943b5850f0496 0x10e408b842303ca 0x1da43b086c1087e) (w 0x79607181ab00da 0x1a1c45983d30165 0x1d8c39081170b9e 0x31402f855e8167)))) (q (q (q (w 0x6c435080e70196 0x96c12e80830442 0x15dc2c185e70146 0xa2c3a380510166) (w 0x12e43b5824b0eb6 0x6ac21e84fd0846 0x6340f2839d01c6 0x1bbc07c812b02fe)) (q (w 0x9b401f876303f6 0x1d92059c0b500da 0x7ec37780b30926 0x1b405a8117050a) (w 0x2d604280a28167 0x1c2408b88e30ed5 0x1b40d587690166 0x238c3d0882080db))) (q (q (w 0xfc08b80f904da 0x6ac145833906ee 0xfc46641e580da 0x7944718778853b) (w 0x1ca0d5c1170356 0x137c29441e580ba 0x15ac2e2867d03be 0x124e33b858e8587)) (q (w 0x1b214ec5710539 0xd8a0d5c1ab0b52 0x6ac385455d8502 0xa722afc28b0166) (w 0x157c05981ab0e26 0x17c198406d80da 0xfda059c06f00ea 0x1a242fe41ab8ff6))))))) (q (q (q (q (q (q (w 0x157e19f82c6853b 0x7722b4c07901a5 0x86c27d456b91a6 0x18ec1fb421d843a) (w 0x18a22b8c63d063a 0xf6c2bbc2b70fd6 0x846108824087b7 0x13020d8c1b104bd)) (q (w 0x13f4285458f9026 0x16ce1bc877a8b53 0x10e403687890a16 0x76c0fe45c589fa) (w 0x1f042ba876a8b9f 0x152c3d8822b0f4a 0x15d62e2806d0f12 0x1f54145855f0fb5))) (q (q (w 0x1e9401f826d0ef6 0x1daa2afc06d0f12 0xf8c1b6833910ee 0x1a0430e852709ba) (w 0xa4c42a86750c7a 0xae40a085c70b96 0x173c2d9855f0aea 0x10e401f826d09fa)) (q (w 0x152c3d8822b087a 0xa4e2e2806d0f12 0x10742afc2dd0835 0x1cc02f888a8aeb) (w 0x37c18482730d5a 0x97c15582a901ba 0x19d431e85eb0c0a 0x14409e85a70b56)))) (q (q (q (w 0x11543d581b30f4a 0x16ce3d582850eb2 0x1064255847b0981 0xaa41558273061a) (w 0x19d431e86630c0a 0x115409e85a70b56 0x19e432b875900a2 0x89411681530b62)) (q (w 0x5fc0ca81b30b66 0x4dc0fd812b0e02 0xa1421180f9022e 0x1b8c3d1843d007e) (w 0x153c3d5854b0f62 0x1e24149871b0b8a 0x4f2095c43900da 0xce41af4293911e))) (q (q (w 0x10f606e825a8873 0x115409e83990145 0xa2c1be44ab80a2 0x16ce028813c8b4f) (w 0xda438545c588aa 0x174e03380748b8f 0x1a322ecc4990a81 0x104c22345df8cea)) (q (w 0xab2302c4fd08b6 0xf841b446179136 0x187617e84b48c33 0x188e25184a5102d) (w 0x10ba31dc6750cc5 0x177c322467d89b6 0x1a1e3f386868bbf 0x1032323c6670c8d))))) (q (q (q (q (w 0xf84206469f87c6 0xf1c20746a78646 0xf741db84088f9b 0x132431d86008fab) (w 0x1806027831f055a 0x87a31dc3c90a75 0x2ac06247d78156 0x1f8e23d841e8fb7)) (q (w 0x1d7a3f3c4850a71 0x111a3f5c7650932 0x159c00147fb8076 0x116428084468acf) (w 0x6d435648198826 0x19c06c48218f56 0x210e4048546907b 0xaa22f8c5f30be1))) (q (q (w 0x151a14ec641053a 0x19d432246418bbe 0x19d61e0835c8c8b 0x1102424c3d30811) (w 0x143c2a1484b8826 0x17d623e85f4909b 0x147a0ecc0fb03b1 0x11d425b451f88f2)) (q (w 0xa561368294896f 0xa0a1a2c26f0689 0x3e4096428384d6 0x12d623a84b4825b) (w 0x45224ac4730929 0x13fc46b411581ee 0x1f610d807c90a3 0x120a30ec4750c39)))) (q (q (q (w 0x11b4240448388da 0x48607881208903 0x12a2144c2650511 0x3bc08344a988de) (w 0x4260778108820f 0x1802082c0ef0209 0x11b42fa4601836a 0x188e23786228beb)) (q (w 0xa2b2c5650005 0x15bc01440038ac6 0xa62b980288ac7 0x54a2b7c5af02a5) (w 0x16d40a945738b62 0x62e2dd818a82a7 0x82a2d7c5db0415 0x182c15b420b8bba))) (q (q (w 0x16d630782b68b63 0xada2ddc611056d 0x18841c542b78c26 0x176e33784e68717) (w 0x16ba273c67109cd 0x19fc10545af8d12 0xe2e33f838a8417 0x62a2edc67f0bb5)) (q (w 0x18f42c5418b8cce 0x158e31e85628b17 0xa22bec5f30af9 0x19dc2b740298be6) (w 0x15ce33c85728adf 0x165a2d8c6790b61 0x19cc2ce45978ce6 0xe32c80028b3b)))))) (q (q (q (q (q (w 0x16d20a9c65902a5 0x18bc2bc45b58cb2 0x160631785808af3 0x17e22c8c62f0b21) (w 0x18bc31645dd8c5e 0x159631785648be7 0x164a2ddc62f0b75 0x17942d045938bca)) (q (w 0xb0616080168b43 0x5a137c26f002d 0x1cd400b426b84d6 0x98613080168bcb) (w 0x5a136c26d002d 0xaec00b427184e2 0xb1616280168577 0x5a2fcc6eb002d))) (q (q (w 0x1c8c00b460b8e3e 0x18463a080168c1f 0x5a309c745002d 0x1c9c00b46218e72) (w 0x18be39780168c5b 0x5a31ec72b002d 0x1a7400b46598e0a 0x5600a82c6802f)) (q (w 0xb1a333c6bb058d 0x44163400b8016 0xb1e36a86668023 0x179203ec0fb00f9) (w 0x1ae413045e58da6 0x9c607e827084c3 0x182a2fcc6b10bf1 0x1b0c307460b8d7e)))) (q (q (q (w 0x184637086108c1f 0x1882309c6e50c25 0x1b1c31646218db2 0x18be367862e8c5b) (w 0x196231ec6cb0c79 0x1a5400b46598d6a 0x180622a8600802f 0x221a2fac2630be9)) (q (w 0x77c0818667839e 0x5439e466f83c6 0x19c63ce800b0022 0x19ce38a84990e1d) (w 0x236233bc4970a85 0x664037467981c6 0xcdc4424199831e 0x1a2618d82ac8cff))) (q (q (w 0x1a56051855b06a1 0xdca34ec91b0559 0x20fc0ef46bb87a6 0x1ca367c8230fea) (w 0xf5441a46d58612 0xc3c18b82b68dd7 0xfdc40784c88e0b 0x1c8e0fb813c8e3f)) (q (w 0x1c9e07880ef0271 0x14641f3833f1139 0x1cbe2c6866a8e57 0x2a40ea83410101) (w 0x16b43914735811a 0x16ec32984828e47 0x1d061eb82b68e73 0x1bac3a2c7ed07e5))))) (q (q (q (q (w 0xfca407c39f07aa 0xd3241ac39f07aa 0x18cc3fa87dd0f7a 0x14ea3dec3f30c6a) (w 0x54c2f1483f8a36 0xc2bf45e38462 0x15fe08e84328007 0xf3c429c09706b9)) (q (w 0x18fc335871e90ab 0x217e04c835c8e3f 0x21be1f483e70ce1 0x137c0fc487186da) (w 0x2c008861290ef 0xc5c1fb487f8f4a 0x22263ee8582910b 0x1492447c3a507ed))) (q (q (w 0x144c294489188e2 0x60c0c28542913b 0x99c131834a9157 0x22f604180a29167) (w 0x60c0c088771155 0x22fe2b785bc90ef 0x3e423a81970475 0x234e254854291a3)) (q (w 0x4ea448c46d1121 0x14aa46bc0f101de 0x89444e452b82d2 0xe001808a913b) (w 0x236e02380870145 0xd822e0c8f70b81 0x88412d48dd8672 0x238e02882aa91bf)))) (q (q (q (w 0xf5c1fa82ed0a81 0x23f6123825a85db 0xab2480c03504d5 0x8c09d4903863a) (w 0x246e24085249227 0x4fa295c16b0a55 0xd821ccc0a30732 0x2402491c339012e)) (q (w 0xf4c1b5490181ee 0x145c2a14929850a 0x1a41938072925f 0x12b414583069267) (w 0xc1e1f48069064e 0x23f232ec65d0951 0x6a42db48fd844a 0x44316493d8342))) (q (q (w 0x24fe3b980150016 0x21ee1fa887b0559 0x4f241ec0e71079 0x23024a0c25d10ce) (w 0x22f446e49438442 0x21ec31f82730b1a 0x161c05148bd87ea 0x210e421825c8b0f)) (q (w 0x4ea4a2c51b0a79 0xa141b54947823a 0x11040cb81649293 0x1234277851b088e) (w 0x1ca4a5c53f0a76 0x2194460494d80b6 0x253e28d853890cb 0x11223a2c7450f71))))))))) (q (q (q (q (q (q (q (q (w 0x161c12e4449895e 0x8ec246853892a3 0x9cc154495382ca 0x2386470825a92ab) (w 0x255e1eb83d50b75 0x25661eb83d50c19 0x21fe3d2801510fd 0xd724adc4f506e5)) (q (w 0x151a4aec33906ee 0x125c2a3495f8d26 0x8f441249618fba 0x1c8c12e49638a92) (w 0xfd431f89658be2 0xe941f949678366 0x25ae142837292d3 0x25b605187b707e9))) (q (q (w 0x25be1b984f5088d 0x8b423f87e904bd 0x11040cb88ac88ff 0x158449847e9888e) (w 0x25c608e89409263 0x9724b9c7dd0a85 0x147a423c50f108e 0xd0413749758722)) (q (w 0xfcc3f6854092ef 0x25ee287854092f3 0x25f60df806700e5 0x7c24bfc06300dd) (w 0xbdc25a498189f2 0x26162fd82889307 0x7c2481c04d1205 0x22cc3904987812e)))) (q (q (q (w 0x21d42ce81209313 0x262e14482a28b3b 0x6e24c6c2850549 0x47c0fc48bf917e) (w 0xa8c38e498f8492 0x97a4c8c26504c6 0x4ac2214993835a 0x8ac29349958882)) (q (w 0x12642878370932f 0x26662ed868a86e3 0xd8a4cdc34509f5 0xe43fd499d8782) (w 0x1fee24d85ba8073 0xa523f1c2730fc5 0x267e1b7836d05f6 0x10ba4d0c4ff0682))) (q (q (w 0x151a4d1c49b050e 0x247c1fb49a58932 0x20cc21a49a7898e 0x1224088841a9353) (w 0xd8620b83609357 0x26b6220806d0885 0x10624d7c4130835 0xdba4d8c45b0826)) (q (w 0x2342fc49b38672 0x26de2ef8430936b 0x26b2422c84507e5 0x26e627e845b0826) (w 0x12fa4ddc49f0a81 0xdd440d49bd9026 0x26fe1e0853e9037 0x97a4dac0931369))))) (q (q (q (q (w 0xd32295c22d0a56 0x13ea1c2c383070a 0x7340ef49c18826 0xd6c019835c9387) (w 0x22ce1d288b2938b 0x19ec12c88ed0a85 0x176c33685e90d16 0x9a413381cd0456)) (q (w 0x26e22edc24b0a1e 0x200c1a548ed892e 0x209e41381de938f 0x1e603c809504c1) (w 0x218a4e4c0eb080d 0x143c12588638cda 0x99c20380dd0e86 0x272e11581cd04d2))) (q (q (w 0x23124e6c11303e1 0x99c0e6822b0cda 0x2a413048c584d2 0x540058260939f) (w 0x4524e9c32313a3 0x9942bf49d582ee 0xca44e949d784d2 0x27661f4836c93a7)) (q (w 0x27141e589db8016 0x1c9427f83770672 0x27324eec2610e66 0x277e11e89cd8126) (w 0x62434a8131020d 0x21dc43a85970112 0x97445285170452 0x17343ee866d04b6)))) (q (q (q (w 0x187c30a85f11216 0x1cc435b82670696 0x92c13482630002 0x1c0c07189e1839a) (w 0x19b24f1c74313be 0x279613482670a1a 0x67c37485050295 0x22dc12e81170262)) (q (w 0x279429d87430496 0x28c3e080430442 0x17c4485858d0b9a 0x20ac30f861501fe) (w 0x99c0718089069e 0x1c0c098c1cd04c6 0x9844f1839d13be 0x2b439d89dd0e42))) (q (q (w 0xf9416c800a9057 0x20c43e049e3881e 0x1c0c13182670112 0x1022418c221047a) (w 0xde439249e393c6 0x14fc07489e313cb 0x20c42a587330792 0x2774390882b0e52)) (q (w 0x20ae130873b015a 0x243a418c54b1081 0x243e1318265009a 0x9741fb819f0da9) (w 0x181c30185f10c72 0x1cdc0df89528dab 0x1ae4184831b00e6 0x7ec37449538e66)))))) (q (q (q (q (q (w 0x254c152805113bb 0x243c34d80690daa 0x1c74071826304ca 0x2dc00587430496) (w 0x20741ce83d10176 0x2ee41887290e66 0x14c40f385050835 0x13cc10d80bb09ee)) (q (w 0x141c24789da8a63 0x86c05d87330e4a 0x14c429e84ed09f2 0x20ac03e84f3047a) (w 0x2ee130873b015a 0x18ea10dc3250819 0xde440245318a96 0x1b5623486e88c77))) (q (q (w 0x2ea402c37b0ce9 0xb6c1af40bb8152 0x1e442b482b86ba 0xce4392407984c2) (w 0x1814396407980f2 0x1e41bb87249063 0x275a03cc0a90e76 0x8844e6485788a6)) (q (w 0x72c0e68703139e 0x99c287866d0a52 0x1a0c30a873f04d2 0x22cc1d28743105e) (w 0x1e4390873f0e52 0x1ccc4e940798176 0x254e2878806921f 0x1cdc1ce890f1395)))) (q (q (q (w 0x231628785db118a 0x1c724e5c6030551 0x26644a949cd889e 0x99c1e987430a1e) (w 0x10ba4ccc1cd04d2 0x99424c87cf0bbe 0x1a3c4a949cf84d2 0x266438149d38c8e)) (q (w 0x275c4edc6e903f6 0x142a4f1c3d313a6 0x1cb427e845f13ca 0xa724f1c54f13c6) (w 0x142a4f3c9d700a2 0x10124f4c4fd08be 0x2de2a7840d016e 0x278e48789e313ca))) (q (q (w 0x23ba4f5c45b0b51 0x2740658721073a 0x44c049805b05ce 0x37c34d80a904c2) (w 0x96412e822101ba 0x986125850f0be2 0x1c72477c86d04b9 0x23bc2f5888d0b8a)) (q (w 0x45c45681950326 0x1a4c2a184970886 0x27ac282841304c2 0x7ec27e86e90366) (w 0x23144e787030e5a 0x278c39b89e50496 0x1cfc28780ad00f2 0x1c92477c73b0176))))) (q (q (q (q (w 0x1e447789e387c6 0x1cb4209826091df 0x7ec37481b308a2 0x26644a987030d26) (w 0x1c72130c3d3089a 0x27b6374899988aa 0x279428584ff0e49 0x113413087370a9e)) (q (w 0x99c0e684e684c3 0x2da273c50f04d2 0x266439b49ef921e 0x9840fd89ef0dd2) (w 0x2ec39f88ef13ca 0x266639d8079015a 0x27944cc88c50e05 0x1cec05688ef04c2))) (q (q (w 0x1e603c80bb0e7e 0x7f205dc45b0e59 0x1e43a1426188d2 0xca4191801080f3) (w 0x2ea05bc733016e 0xaa42fe883313ae 0x98c132871d00a2 0x133a05dc6d5089a)) (q (w 0xdaa267c26304ca 0x2241a748c5851a 0x99c0fd870311df 0x190c3fa899984c6) (w 0x38c1ce89e08c87 0x1c0c4ebc7290262 0x13fc28581fb06f2 0x27842a589d693c3)))) (q (q (q (w 0x113c321842e93af 0x152439b84990e3a 0x1d0c134826513c2 0x15b627f856c8c87) (w 0x144229829d10ad 0x99432186e90e3a 0x190e2b6872104c6 0x1c0c4f0c22b0f81)) (q (w 0x1ba430f85cd03f6 0x22cc30a883310ae 0xde4394871d13df 0x187c2e689e093e3) (w 0x98c1338089069e 0x27ce22889ce93c3 0x185438e883310ad 0x2dc39483a51312))) (q (q (w 0x143c12589f30e6e 0xdb419f856d0e42 0x7ec374874309fe 0x1cfc4f889e10e06) (w 0x2de2b687210c86 0x1d0c4e988570e39 0x7ec381464387a6 0x2dc32189da9313)) (q (w 0x10c0e3814a8c87 0x1ba408b869b0e6e 0x240c26782a901fe 0x180c0c488570866) (w 0x185430d85cd1066 0x1c74044834f0c3e 0xde41bb87290e42 0x9a4131826704ca))))))) (q (q (q (q (q (q (w 0x92c320842e899f 0x152439b87430932 0x9a413284cf0a16 0x273439b44cf89fe) (w 0x273627f850b0a92 0x114c37489d70e85 0x27341bb87210e3a 0x133e38183d3099e)) (q (w 0x27724e6c24b139d 0x1c724e7c71d08a6 0x273c0fd86e913ce 0x1cfc1318265099e) (w 0x2ec03c80b70c86 0x4a418084b4816f 0x27b2267c4470882 0x104c2238643824e))) (q (q (w 0xa4427f85490e6e 0x1ba40938446939f 0xa4427f84550826 0x229c412828293a7) (w 0x104c24281290832 0x1ae44e987371032 0x214414880050e66 0x181240cc9cf0e3a)) (q (w 0x190e39b86430522 0x1c840b283390439 0x1c0c459841b0222 0x1a2c48587f5116e) (w 0x125c26585430d26 0x1ca4125850f1372 0x1ccc35c854f0e86 0x150a4e7c41309fe)))) (q (q (q (w 0x18543ee866d03e6 0x1d0c394850f1166 0x142c24b872106f2 0x104c4e7844110a2) (w 0x9a413381170252 0x206439f829109fe 0x153c28541f38c86 0x1812321c4ff06f2)) (q (w 0x133a0f9c29103e6 0xa441bc836b0c86 0x1a1c4a9481989fe 0x1c842a4873f1166) (w 0xdac19c83d30a16 0x106a343c4ff06de 0x3fc39f89cf890a 0x16b43fa813b1166))) (q (q (w 0x14415486070bfe 0x1d0c34383770e42 0x111c08b826304ca 0xa0c20e468789fe) (w 0x22cc07f873f113e 0x1442d687f50276 0x264439086070bfe 0xdaa4e9c71d06ee)) (q (w 0x1cdc18d89d3099e 0x1c7440c87290d0e 0x111c08b81270dd2 0x1cb414881f30826) (w 0x1e400280bb016e 0x3a4204407989fe 0x98c13388ee816f 0x143c22789cc8177))))) (q (q (q (q (w 0x153c3a1873f0e6e 0x7ac20d41f38a96 0x13ac20a850a8d0f 0x1f6640287d9133a) (w 0x1c92402c90b10c1 0xa341b9407980f2 0x2676278853a91df 0x273627484f106d9)) (q (w 0x14da03cc0790e75 0x4448749d3873a 0x276e19e835c921f 0x253a4e8c01113a1) (w 0x1ccc487494f890a 0x1ccc4e8490f8646 0x27860bd849493a3 0xd3a4f3c4130839))) (q (q (w 0x209e1318267104e 0xf944f6c3df13a1 0x1cfc2ed873687cb 0x27c62a5854f0e86) (w 0x103a4fac4690a15 0x6cc2ce49f781d2 0x167639886b7035e 0x101a472c22d11c9)) (q (w 0x27ee1e389f981d2 0x215c39649e393c6 0x131a4fec45f0e3a 0x10324ffc1b7063e) (w 0x10364f183e501d2 0x2772500c1790929 0x1cfc287873713e6 0x27441c889f893bb)))) (q (q (q (w 0x104c40c87e90516 0x1cb427e845b03f6 0x27c4381824b13ba 0x152c1f287250a9e) (w 0x278c39d840d0e86 0x27ce1db839a8723 0xa2c4e8833f0722 0x104c39288190fd2)) (q (w 0x1cb427e845b03f6 0x1c0c12583e513ba 0x152c2a789f10e86 0x1cec03c89e3081a) (w 0xf9619f836c8723 0x112c396440d8e4a 0x20cc09e8857022e 0xa9c30385fd0b5a))) (q (q (w 0x1a6c22a81b5009e 0xbdc17987370e3a 0x10344e8890f064a 0xe44184826304ca) (w 0x215c08b8830881b 0x17f42d68833027a 0x6d402782a70c0e 0x1cdc38e869b08aa)) (q (w 0x2744487832505e6 0x6d6184826304ca 0x103427784f513e5 0x1cec1c881b500f2) (w 0x13a427589f2881b 0x1cec0da840d00f2 0x13f44e041b58722 0x20c617a89ec881b)))))) (q (q (q (q (q (w 0x1cea0dac391036a 0x27460da86e913ea 0x1cec4e889f11311 0x26420dac1b50dd2) (w 0x10bc4e8c64911ce 0x12641348265089e 0x13f4396874313bb 0xe44184871d13c7)) (q (w 0x243a4f6c73b036a 0x1e44f6873713e6 0x6d427584e90722 0x1cb203cc3911062) (w 0x20cc42b81b59362 0x13e02782a70bfa 0x13a153c8790bd5 0x27d2027c26304ca))) (q (q (w 0x13a418c73713c6 0x1cec41886e908aa 0x1c7416c82d50612 0xcac34d83290e6e) (w 0x6d2027c39100f2 0xb6438e804f03e6 0x1cec1c8807905aa 0x215a027c73b13ca)) (q (w 0x113422d872d13a2 0x13c394871d0636 0x6cc26340798daa 0x1cb44dc8497036b) (w 0x239c419866910ae 0x99422a89150bfa 0x13c394871d0636 0xe74098873e83e7)))) (q (q (q (w 0x38c41387f70456 0x7ec38181cd0112 0x1c7418d81f30dd2 0x1e439288510e42) (w 0x1e6027872904c6 0x772098c8ed0e59 0x14842a941f38456 0x1e602780790972)) (q (w 0x1c721c8c90b12bd 0x167443046d593ba 0x24bc26384df034e 0x19a4476824b0a86) (w 0x17f4473890b0fba 0x1b5439689910c0e 0x13c394871d0636 0x1fbc2a3459d8e86))) (q (q (w 0x38c1b683d30cd3 0x275c39083770672 0x26e424b81fb0e06 0x167422684550dd2) (w 0x1c7418d86d50e5a 0x1e439f87430496 0x1c9427f804f0e52 0xcb402f807680f3)) (q (w 0x14343f3873e8b3b 0x20bc110866d09ce 0x22405d88270c2a 0x2ee1348267039a) (w 0x1cfc273c23d1029 0x1cfa413c39d074a 0x20c6110823d10ca 0x1cb43ee86771371))))) (q (q (q (q (w 0x22cc28789ef0c2a 0x19de02787290e3a 0x13cc20c89df0505 0x12144b187e709de) (w 0x209c41886770e7e 0x2ec381824b01c6 0x214439080790e6e 0x1d0c02787290e4a)) (q (w 0x24f42c0808a8177 0x163447e825d0146 0x439886b70be2 0x215c09885428003) (w 0x92c38e864b0d26 0x1d0c2a4873f0a1e 0x1cdc02787290176 0x215c469408b80f2))) (q (q (w 0x15cc41987dd0cae 0x22cc11681a10c2a 0x447e825b04ba 0x7f40ed808b0be2) (w 0x1d0c12580e30a1e 0xacc05d85490e7e 0x1e439b87310d6e 0x144097804f0e52)) (q (w 0xa744fe40018e3a 0x9940288001089a 0x1c7403c873704c6 0x73411588628003) (w 0x1c0c12580e30a1e 0x15240fd873f0e86 0x1ca4134826710a2 0x1ba42358725009e)))) (q (q (q (w 0x22e03c87370002 0x187c2c680890f69 0x1ca404587211332 0x262400086e9009e) (w 0x1d0a027c0010dd2 0x3fc0a5811710c2 0x7ec38181cd0312 0x10c026869b038e)) (q (w 0x187c48585cd009e 0x11ac04587211332 0x1cdc38e80010dd2 0xbdc269400180f2) (w 0x1adc45f404f89b2 0x12c426940798e62 0x6000873a8117 0x2ee19f83e706d9))) (q (q (w 0x4c620e89d50831 0x7c2132c3c106b5 0x8ac12d4269847a 0x2c00a860e853b) (w 0x25da159c7630022 0x14041b5836d0522 0x195e0c884b48b03 0x110c22285011199)) (q (w 0xb4c1c182b6888b 0x19de1bd850a8707 0x5d434dc0350229 0x14dc277841b0832) (w 0x1ade2a48485102a 0x1cc61d2850f12f1 0x25123a1c44f1345 0x7623dac165114e)))))))) (q (q (q (q (q (q (q (w 0x187a413c07b03d2 0x199c0ef48319216 0x3bc07981f28ccf 0x20de2a6883683e7) (w 0x26ba393c1b30e4d 0x152c36d4857890a 0x22ce089828290c7 0x19dc20d8419078a)) (q (w 0x13f42098815090a 0x114c22a86cd0dae 0x11340fd86af0d7a 0x1b5a431c6db10c6) (w 0x114c22a86cd10ae 0x1abc43181eb0d7a 0x215e36d844d03f6 0x1f0c431c8610dc5))) (q (q (w 0x234e09d85a3117f 0x215c07780f301e2 0x215e36d81fb0d5e 0x215c487c0510d79) (w 0x215e36d81fb0d5e 0x1af4229805111a5 0x3bc07980f10d9a 0xa0a469c1fb0d5e)) (q (w 0x12b439584190016 0x115436b848512c6 0x1b442ea833311ae 0x215c36489b90826) (w 0x2422368c6bd00a2 0x1b4443148d78222 0x3cc07886c510a2 0x1b4646981fb0d5e)))) (q (q (q (w 0xccc431c90f0275 0x24a44b348d38baa 0x1b5c028831b11d6 0x142407184650d7a) (w 0x1abc368844d0d8a 0x215c36480f103f6 0x1c9c35745098db6 0x1b6c2a481fb0dae)) (q (w 0x218428485d50666 0x1b4637180f101e6 0x3c43e78499136d 0x115435e40f581ea) (w 0x152436b81fb0d5e 0x142636885090db6 0x1712320c6410861 0x21842ea86bd0666))) (q (q (w 0x190c36b86e30366 0x1abc07980f108b6 0x114407a46d183f6 0x1b8c36b850f0496) (w 0x1abc28486df0a9e 0x3c445f40f583f6 0x168c43146d781e6 0x3d4285844d0dae)) (q (w 0x3c41bc86d10d9a 0x7ec35784ff01de 0x1b8c469886081eb 0x1abc07780f301e2) (w 0x114c35e46d183f6 0x1abe0fd86af0da2 0x92c35ec8810a85 0x3cc078850f10c2))))) (q (q (q (q (w 0x125c37185090dbe 0x1b2435786cd1372 0xb7414140f581ea 0x1abe14286ba8a13) (w 0x3d636d80f50d89 0xfda364c4870505 0x49422446cd863a 0x1b4617e88cc8893)) (q (w 0x208c0f947278886 0x1f420f9c0f50d66 0xe8c44248578a9a 0x3d429986b290c7) (w 0x218440085d08a67 0x1acc07780f301e2 0x6ec2e940ef81ea 0xbd617a840e81e7))) (q (q (w 0xf3c4ae808301dd 0x22dc2e881f30dbe 0x1b1407a86b301e2 0xe9447940ef8dc6) (w 0x3d636b85c281e3 0x3d407785330d81 0x136417b84b681df 0xf4429b40f589a6)) (q (w 0x14ce01a828283e7 0x14fc20d841907a2 0x1362359c7e709de 0x10ca360c48b0652) (w 0xdd433a46c59292 0x147c27d46758672 0x1b5e10e807d015a 0x2782077c0ef0db5)))) (q (q (q (w 0x13f44d646db85ca 0x18ee27f863a8dbf 0x11221c1c46d0705 0x344d0444988c2) (w 0x1ce623687388dc7 0x1ada23fc1af08fd 0x38c4b346b788ca 0xb6c16f80c69003)) (q (w 0xe7c1d182b69103 0x139e1e484e6910b 0x14fc49284f106c1 0x25c11e83cf0a76) (w 0x9ee077827a86c3 0x1ace2a484850d65 0x170245fc2db0a65 0x1e607781b900f2))) (q (q (w 0x816102820703f1 0x60c103c8fb0861 0xe841a54183830a 0x3bc2b3827b056e) (w 0xea4168834a84f7 0x422168c7c70fea 0xbd420445c182ce 0x234e1e4853c85eb)) (q (w 0x992479c4dd1375 0x5ac39c48fb86ea 0x1762487c4bf098e 0x8b429449258fde) (w 0x252606f8992928b 0x4c00383e30b01 0x1a142f8825892bf 0x1efe0e787be92c7)))))) (q (q (q (q (q (w 0x259e19583250015 0x25de27f85490a15 0x19ba311c0ef0c45 0x3bc493466f81de) (w 0x19fe077867e924f 0x23da2b3c0ef0acd 0x3bc2b248f781de 0x16de07785b68acb)) (q (w 0x21d22dcc0ef0b71 0x3bc2b7487581de 0x15ce07785728adf 0x205a0a9c0ef02a5) (w 0x3bc49e481781de 0x178e07785e2927b 0x221a001c0ef0005 0x3bc333488781de))) (q (q (w 0x127c251878e81df 0x15942cf81208ccf 0x25e62da86248b3f 0x1aaa4c4c08911a9) (w 0x16624c8c757063a 0x744c9c1070aca 0x131a09ac8a1026a 0x13f43ca49998636)) (q (w 0x2c008863c9343 0xada4d1c781002a 0x1af445249ad8ace 0x1af608f84a504a2) (w 0x33606480cd0195 0x5ee0bd81790195 0xdaa488c0f91221 0x264a4dbc581052a)))) (q (q (q (w 0x26ee0ee81df0046 0x14040938291088d 0x12a60c284a893a3 0x275617082d9080d) (w 0x1a324ebc2751359 0x150c09c89dd911a 0x143c24c8451023a 0x277e141841e8273)) (q (w 0x278623984790a71 0x10644f1c5330835 0xafe23b8473057e 0x11024f2c1170885) (w 0x11d44f6c443007e 0xa441b949ef88ee 0x27ce08e88a493e3 0x1d424fec50f0f9d))) (q (q (w 0xcc1414a038b8a 0x106c34d8418940b 0x11dc23981590d37 0x28261bc88cc940f) (w 0x106a47dc33911f5 0x282e23b8473028e 0x283611182290b71 0x1dca3ffc7ff04b1)) (q (w 0xce415f4a0f89fe 0x283c15fc4fb0ee6 0x11e420d8a0703ce 0x282e505847708e6) (w 0x283e07180511281 0x2846112822d102d 0x972505ca0b0f39 0xe842924a1381c6))))) (q (q (q (q (w 0xf2429b4a158a22 0x11a423281c8942f 0x282c0af81590f3a 0x282e028813e82b3) (w 0x286606e839d0195 0x106a50dc49d102d 0x22b250ec47708e6 0x27be27e844313de)) (q (w 0x134c3cc88d90ea1 0x287e239847502b2 0x1dcc27f83790a15 0x288e1e487809443) (w 0x96c2f787f9143e 0x14dc1ce89e10442 0x1e94125847908e6 0x38c51149e18f42))) (q (q (w 0x11e43d0853713c2 0x11d44f749e188e6 0x1e920afc47702be 0x21443b949ef8496) (w 0x7ec38988f50ec6 0x28843c04a1f93c2 0x22345014a1f943e 0x6cc071825d0bd6)) (q (w 0x4e407f8a1c9407 0x57c0d9878d0f4a 0x27844f78a1f0df2 0x11d40ac84d30f32) (w 0x6bc40b413988e6 0x58c413881e82b3 0x140c23c833909f6 0x11dc09c85070ee6)))) (q (q (q (w 0x1be408e8a0282bf 0x1e342a4879903f6 0x11d42a587810dbe 0x4e43d2824b08ee) (w 0x4d609a80a282c7 0x17c42c685cd04ba 0xdb419a834d0c3e 0x14f41ce87bd07a6)) (q (w 0x73446a82210452 0x92c0b187130112 0x1e94399847308f2 0x1d8c283850301c6) (w 0x4e42a5878102be 0x27cc4dd415f8ee6 0x143c11588e5039a 0x1f1c34985cd1216))) (q (q (w 0x58e12589fd0d16 0x140c23c81e7057d 0xafe50e84770272 0x8ac12581cd0ad5) (w 0x287407f82bf0e26 0x1e940af87a101c6 0x110c0b1878c8ec7 0xafc3898a070282)) (q (w 0x1e042a78799143a 0x1e8428187a50ec6 0x11dc23a813902be 0x57e22d81398e66) (w 0xafe09c84650f31 0x7e223ac4690271 0x161c12f44778396 0x11cc23c8a168a07))))))) (q (q (q (q (q (q (w 0x1cce12589708e27 0x1d8e12f8867027d 0x1dce33c891f1331 0x12643b987130f01) (w 0x6cc22d878d0ea2 0x14dc1ce84750df2 0x1414226847308f2 0x4e615f87a50272)) (q (w 0x4744fe89dd0b89 0x962239c1b30496 0xa5223cc9fd1012 0x11cc3a84505807a) (w 0x11d437c815f0f1a 0x1e9415f81390f42 0x57e02488f68273 0x150215fc1d103f1))) (q (q (w 0x193a23ac3d70946 0x91c49746f98ade 0x1d4624f84c68e27 0x1c123b9c0510559) (w 0x6cc12c47058b72 0x1e3628785d88f03 0x1e6611681af04b1 0x1e86263816b097d)) (q (w 0xeb214ec0e30539 0xb3c1d6c5b50c4a 0x18961d183f68b6b 0x166a3d2c2f107b5) (w 0x16da2cdc1210ae6 0x1f3a3dec24d048e 0x209e24c867d8cfa 0x1572433c0070505)))) (q (q (q (w 0x136c218491f812a 0x277613c83508863 0x1e724f0c16f0991 0xbac26341398272) (w 0x23404042eb85e2 0x139e2a684e68103 0x1e5a289c5130a4d 0x6cc09e479d897e)) (q (w 0x27ce125854293df 0x4ee09d85c10279 0x144a0fac1f50cd9 0x6c48945c1844a) (w 0x6c011813e8cdb 0x40411481e29227 0x10603180409407 0x1062503c11d0869))) (q (q (w 0x116420c4a1789de 0x287e2488114943b 0x59250ec4131439 0x4e444b41658272) (w 0x229e09c88a6912f 0x222a48ec1391239 0x4e411d488b8272 0x2e09c800a8477)) (q (w 0x52008c1390021 0x4e44a540158272 0x1ed609c87b49297 0x24424b3c13912cd) (w 0x5bc24041398272 0x288600586589223 0x1842511c2490b6d 0x54c3154a25802a))))) (q (q (q (q (w 0x54008862e82a7 0x44510462b8016 0x122420d4a21802a 0x17e2513c4670216) (w 0xda514c00b002a 0x11744f3403780b6 0x2c0088a2493cf 0x26ec0b38258944b)) (q (w 0x8a42db41dd83ba 0x2243864a2b8446 0x28be2428420945b 0x19c0374a3188ce) (w 0x6f40e181649467 0x5d60ba853e946b 0x28a21c5c5110715 0x8a44c945118022))) (q (q (w 0x12742634993804e 0x229c3ed8164893b 0x28a628d81648fb7 0x159a4ebc27913ad) (w 0x28e61a78a37810e 0x285a51dc4a10a85 0x285e3e88467090a 0x118c393c727088d)) (q (w 0x28fe30e8442947b 0x17642a088ed0e1d 0x290608589088bb3 0x1b32521c4af0885) (w 0x119c20d46cd81ca 0x12440b24a45890a 0x63e0c780d8948f 0x110a524c5f10cd5)))) (q (q (q (w 0xada525c543092e 0xcc2844a399472 0x28f2019c41d0836 0x292412e40398072) (w 0x2936141888a8a13 0xaaa527c24b0e35 0xf2405b42ab8c06 0x290a529c54b14a3)) (q (w 0x146c52ac1650272 0x17340ee4a5789de 0x5cc24a41dd8be2 0x7760ee869282e7) (w 0x205a52cc3450819 0xe8440b4a5b893e 0x1be42404a5d8752 0x1340db85028df3))) (q (q (w 0x161c12d450381be 0x28f627e8a3c8b0f 0x297e07281b704b9 0x1ff619080e50ffa) (w 0x16d61a785b50699 0x2240ef89931141 0x288e1228a229327 0x8dc4538a350115)) (q (w 0x253c51a804e94c3 0x13e233848514c2 0x112622488a71295 0x266a1d6c3150759) (w 0x1b6203ec07d0152 0x102a4a5c0f7148a 0x22a24cdc2fb05e6 0x29162598301060a)))))) (q (q (q (q (w 0x2662368c6d10fd1 0x98c4eb4a618cca 0x298e24b86de93af 0x1072532c5190a75) (w 0x111a50fc419143e 0x443054a67947e 0x1e42534c0150016 0x71c26c4a6b889e)) (q (w 0x122e24584d894db 0x592537c4ad10fd 0x6fc2e9448d891a 0x2c6058839a8ba7) (w 0x1512268c4b109a1 0x1408a45459012 0x1ace23286b294e3 0xe624d7c459135d))) (q (q (w 0x296a025c04b01be 0x146c52343998942 0x7ce24781f2948f 0x296e071805112d9) (w 0x24da539c0050da1 0x291c29f493781c6 0x287a523c8a70a76 0x29d60028a1f8506)) (q (w 0x5d624881751211 0x28aa53bca4904b1 0x23a43444a79834e 0x286a00dc01b1226) (w 0x151446a48e98936 0x1fc1cb83448a8b 0x92c3ff81de80ff 0x15343604397839a)))) (q (q (w 0x1ffe07e894a8d83 0x25ba133c2670cfd 0x11bc474467f8a02 0x60e08f818291d3) (w 0x9ea224c4610891 0x1a1c3f3427b84ce 0x37442447e7890a 0x1a4c271890c9093)) (w 0x190624c89a50c82 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,378338656072671236),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,2292169806059954773563903186214917),(20,130868728892618215167950853),(25,1044959372592316565),(27,7231862348606625349765),(28,5050929127934815293999836757803145),(32,891803995416363143),(37,3837138962656104972305),(39,9445872508950059229346),(54,1121523314164293729),(60,277316100032297702698772463620),(62,619044376919506660841263366299),(63,117661972979867),(64,945855439496757395),(69,77380144848956864486310063),(88,9224371956933029675195),(89,594278926303732231058777817224),(90,1261037034869424133),(91,1153045214564942040),(93,135254628827351),(95,572025878327296032),(102,1004423675800354956),(119,6247244621162532862840330510303236),(120,4612122914324513988628),(121,7674633757517434462344),(122,77380144848956866029813934),(130,1315079681447624741),(131,1315075283132653572),(132,1315079681447600132),(138,810742502202318980),(144,1324114368627277863),(149,1121523314164293758),(150,126455515504774),(152,8560307171481238175876),(154,51180957122878039484633643900956049428),(155,11879637126),(156,1040433780048076967),(157,732948758678933967724783665156),(169,1580821747216007212),(172,2292174755704676234238832587186222),(175,218257957601289),(177,4686036006804967145525),(178,102266259734690),(185,1135039063399170225),(186,9445872504003532390573),(189,1067474069577007252),(193,13209264929842041069615),(195,170427658133519),(196,169330495365156),(197,128452426897000134244352014),(199,999896435800670350),(204,7047444454062500708488),(213,1445708812874547232),(216,1441184868859117585),(218,13577312605488242360361),(236,102266662445202),(238,115757082477574638941913128),(242,7674638263316085088398),(249,140754468946125),(250,1860053722890649639),(258,170428396429350),(259,108210298332288151586324518),(261,126035017979635242799349786),(264,1135011022027194523),(269,77379554490087314904318097),(270,1108009767241474203),(285,1139514621721690274),(304,16712016052),(306,9335065929974743187652),(307,3911092595229719101444),(308,1139510223473770644),(309,887298196832829572),(310,896305396087570564),(311,950348591616016516),(312,124804368744580),(317,6896328782291059806813551180922884),(321,116561924366468),(324,179227241070663),(329,13614165527149926465544),(330,126457663250566),(334,1441220606745362485),(339,2695489),(341,15680200880999730036744),(345,981901280825409620),(347,15053020595190753755202),(349,923326993851793540),(351,170428463538214),(352,932334193106534532),(353,15385147558008749203476),(354,986377388634980484),(355,119860593524899),(360,15385147574503101579341),(371,1044959372659425413),(373,13577312602189103489072),(374,115465402853049207104331808),(378,9445746396616225054880),(387,1085494518219399313),(409,3481897),(418,981902380739747986),(432,140754468642997),(437,122060287959238),(440,314474553079800153585719410768),(449,15053034108739421585474),(450,1531276106215890964),(453,126035128804232467466305562),(456,1400689310483333182),(459,571990141582049300),(460,2576145827664243249198766473297964),(470,20605326109423714648438051064443904066),(493,38085074455495893286748226),(498,1108007568822436055),(501,5192893617573409693003521182269524),(518,1126036811544150194),(536,13208422760010325221414),(540,972895731307806868),(542,175932665479228),(546,71939646596776409689276550),(548,5192923330552536308345291024965794),(569,4686036006804967202857),(570,14093884496543895789647),(571,170436315299878),(572,38388006967746290587762736),(575,563012082002665504),(576,1639371844329504812),(577,1639378441399271468),(581,77380587593332631719747760),(582,9335137999111840972962),(585,3186971),(586,1135039063399170220),(590,111225344837137533896097839),(596,13503521126143398363185),(597,34154847844943360432537620),(602,131957436039342),(603,131407076245678),(615,609139043437913678975786860679),(616,77380144848956864553672879),(627,139104395993269),(641,508946894093975569),(642,126457663250575),(644,202864056467488),(648,981897982156013608),(649,1711436585125773371),(655,138555311210682),(661,14020966716625668907040),(664,1139548161390158012),(665,116561924366501),(674,794795892084254042984733212692),(683,1261048031395184645),(684,972894631594008597),(685,2793753),(686,990910679572709509),(687,1044959372122824868),(688,3449113),(689,129659803073003585993244677),(690,27179630596),(691,27448066052),(692,999887088206897294),(693,2287666510258040504352),(694,136904097587413),(695,1751958533056086060),(696,15827743314989084311569),(697,1769972931565568044),(698,127558517104804),(699,12950091770787864870978),(700,3318029),(702,3547409),(703,13208337187768711561257),(704,8523395679932774629508),(707,279256164393451528),(709,3514649),(710,3547417),(711,14130714927699797540912),(712,3318043),(713,3350811),(715,3252517),(717,32040297616812779986288679),(718,8892253978219376681096),(719,3763433053903607095300),(720,3350823),(723,8523404687681584226503),(724,1153058409375654104),(726,3547433),(727,124826092160020613624643610),(728,14499618272979467206722),(729,10920940906132697063462),(730,56494705102122083274512523221138948116),(731,1819512527466643500),(732,1842030525603495980),(733,14942340130748496445506),(736,208915598770235),(738,10920981438529343397926),(739,74357129233561402807320628),(742,3547445),(743,1376309),(745,8892267488468502978696),(748,7748497017140850126479068299509812),(749,572025879736639541),(750,3318087),(751,3137895),(753,37480611392548597437677612),(754,80273342496875),(760,3547457),(761,3318111),(762,309519165997544756919897989124),(764,756685010740740136),(768,4169450589554852831249),(769,3481929),(770,136904701427878),(772,277331515939624790701357154348),(773,80273342496840),(774,14610298737421724516418),(775,954843394345042004),(776,1134987379439861884),(777,80273342496894),(779,12581147876616525348872),(780,74357239914028594649227462),(782,131957435981998),(784,1080944183911415920),(785,314470321470415540720478142508),(786,12986944723789992796192),(789,1035947774888738918),(790,117657543164036),(791,1035908187637710950),(797,136904298914002),(798,1008886589873487968),(800,38387564205356127059689510),(801,1121528813937500375),(802,3449191),(803,3481959),(811,131957436039345),(812,810728206269186100),(814,15053047628335000698926),(818,3481969),(819,1080990362929848399),(820,38387453493361538668937248),(822,10920940888539839766533),(823,6247244621162532862840330510475284),(824,136354073264332),(825,8855473082259450224692),(826,1139534415213011092),(827,9445854497302006997205),(828,1585329197751697481),(830,7748766872050630666602952947974206),(831,8560329703775375245478),(835,1062977070576410805),(836,99136086640987943144554504),(842,3394583752916426981384),(845,8707908162161353261224),(846,257520848017045989605989679112),(847,9445746394417134698656),(851,77380144799408473029337248),(855,1108003719926767687),(857,1139547611097366716),(859,9335174030110164943016),(861,1108003719927611487),(862,572024229797994543),(864,9335137996365679403184),(866,886432171481282659690897752102),(868,1085497816552874116),(870,1585320401322975249),(871,15384967400829514850324),(872,609138741206458775317888958598),(874,572019281995890755),(875,9298267022916855431323),(877,138554573168781),(879,9187550532977523703905),(881,1121522765549723795),(885,1720444883154198590),(892,33853944816841031409844268),(898,2292174757820739162940200808988716),(905,210015244632123),(911,71783443841042024335067453281775517728),(913,15975348776831556067336),(915,74357498236005668575559814),(917,16980336855),(919,3023129),(920,38388006954232195318456352),(921,38387232159428960533610504),(922,14429888659),(924,37480722203628425615786028),(926,136349240836228),(928,1010197459362789713817104908354),(929,13208377720165357969481),(930,38388006895683750760792096),(936,111225861386504544165945392),(945,31434285135464528206888968),(953,12101532530700077006889),(960,1441214007326769193),(966,14093884498193834369118),(972,1441220607819104301),(974,111230030337156604477898832),(976,13577312605488242360365),(978,38085258972478975867715650),(985,1139548160517644349),(986,9335115471767049961634),(987,2892057),(988,1720444885033271358),(989,114860497212369227316109380),(990,1819524075560099884),(991,1387155418501308469),(992,169330495422517),(993,3383607),(994,2547993),(995,3416445),(996,37783433305411993916112928),(997,923346238124015764),(998,9445746394416664912032),(999,14093884496544566927422),(1000,1153060609606951132),(1001,1153060609002799323),(1002,9445746396066469306528),(1003,1126004373065261234),(1004,633901773859697305627943149716),(1005,76472675441738631538278548),(1006,3383679),(1007,3137917),(1008,1067452076055724084),(1009,124255820685381),(1010,1153060609405583580),(1011,77380587633869977779191989),(1012,74357498236005667501834374),(1013,8855473099851636269140),(1014,3137889),(1015,1724931989905735712),(1016,1391681012522254396),(1017,12544222866021097775172),(1018,3416405),(1019,29319845709414273399390228),(1020,3514721),(1021,1002765588071216758497387053122),(1022,508960090515554321),(1023,139099563647088),(1024,34155991763781452042674184),(1025,3449173),(1026,238052790648870),(1027,210015244730462),(1028,3137857),(1029,571990141380640800),(1030,571984643688284192),(1031,4685909893919564873760),(1032,16712130686),(1033,3137905),(1034,1153060609002799292),(1035,262470492037476332793191841836),(1036,75264192600716641195188359),(1037,1013430876867567764),(1038,1153060609606779061),(1039,1139529467276443796),(1040,1080943083862237225),(1041,3416373),(1042,1153060609002676412),(1043,945894393560867997995703517246),(1044,25692699239112873404039188),(1045,972894631594926228),(1046,180871810416648),(1047,3514709),(1048,2793783),(1049,3383655),(1050,12987079838376621940768),(1051,9335137999664684212432),(1052,9335052421375286984858),(1053,9445872508952140120240),(1054,122058542801041),(1055,1153060607593251003),(1056,1153060609606820021),(1057,4685968442362444513312),(1058,38387896215219308503482400),(1059,38388006967746290587664416),(1060,9445746396616224137249),(1061,1108016365787996358),(1062,1720444885033402430),(1063,1445688469291941908),(1064,1153058409375523029),(1065,990910679573217461),(1066,1139529467276443829),(1067,1139548160853287132),(1068,138555311251631),(1069,4686035995257209241638),(1070,127558517137613),(1071,8117540287063797440645),(1072,170432825540646),(1073,12987016787981436035104),(1074,4686035995257343541280),(1075,116561924366483),(1076,9076816018191502762162),(1077,1387154318989631508),(1078,122058542530593),(1079,136354408882380),(1080,9150693064829956669644),(1081,1474601),(1082,1783483730447679532),(1083,1720545490481061935),(1084,3449161),(1085,257520848090832965900827885576),(1086,257520848090832965900962103304),(1087,119860593524862),(1088,923346238124064922),(1089,4686022485557972975654),(1090,123314344747336099095494722),(1091,3911007013090755969028),(1092,3137817),(1093,9298240004618700030148),(1094,3449129),(1095,12987070831176964505632),(1096,208915598762076),(1097,122058542571662),(1098,37783433305410893599178784),(1099,76171182117836391251017861),(1100,169328817643556),(1101,2793801),(1102,208915598639163),(1103,1139538264241840292),(1104,1387155418031472676),(1105,1139548159443697837),(1106,170428463489062),(1107,139100905914530),(1108,122057468936334),(1109,1720444884831576111),(1110,95668787273862),(1111,109413085282471),(1112,1724931989905834064),(1113,954875284410507429),(1114,68725651447861),(1115,170432825565222),(1116,9335160511064878760114),(1117,77380440041898041254002900),(1118,36558131129543863999969552932295409672),(1119,121510263562405),(1120,1711437685778513980),(1121,12987016787982039982112),(1122,999917878962151559),(1123,194067963543584),(1124,3579091739246321958944),(1125,936845489248239752),(1126,117661570228358),(1127,37783433354950489835978772),(1128,1139542110049312935),(1129,1139548160517742780),(1130,2287666510258040471572),(1131,1139538264241643693),(1132,12987016787981905764384),(1133,1261054627659644933),(1134,990910129817288852),(1135,175934544527392),(1136,4612235516959716245536),(1137,12101532530700077023273),(1138,1711436586065731629),(1139,3514697),(1140,279808000370424893023302664236),(1141,34155733401264832295256072),(1142,136904700715105),(1143,9076798001593970188423),(1144,6641584539998488272936),(1145,14093884491595489370191),(1146,68725986992181),(1147,26642759684),(1148,574472487149460182266731077652),(1149,1139534415213011140),(1150,1441221708136013856),(1151,227806659853984634505198206984),(1152,108312969494662),(1153,12101532540045925842961),(1154,9076816018191838306482),(1155,1531305793096949828),(1156,1139538264241578148),(1157,3547447),(1159,61147003104704681136571173945312116802),(1160,1639371844329504829),(1161,10920940892388331790341),(1162,12101573072442572193833),(1163,1711498158918287452),(1164,153942432579592),(1165,940944446718709459338985570348),(1166,103915996954786),(1167,120960776315013),(1168,1157562001888608368),(1169,990910129817288885),(1170,314473646385412920766806753312),(1171,26105888772),(1172,118761684983879),(1173,227057674731558),(1174,2531609),(1175,1720444884026376251),(1176,154485544845344),(1177,8892262985418631422092),(1178,92368641007625),(1179,4169401049959085973524),(1180,1265564827779727392),(1181,3579082725447983857672),(1182,1819512527466668073),(1183,119861130412236),(1184,31434358922440823179313160),(1185,1711471770773463132),(1186,1711436586065559597),(1187,10920940922624901677064),(1188,175925887344657),(1190,7674638256168252850309),(1191,1153060609002537147),(1192,279249567323684872),(1193,210015244755038),(1194,12101951378659562012680),(1195,122408425186410819356295234),(1196,119688342092277903713206338),(1197,1108010317802823878),(1198,1121517267924459668),(1199,1040455223477985427),(1200,1860118046267129918),(1201,209461126332464),(1202,15975348768584749023240),(1203,1013429776952729733),(1204,12987070831177568526368),(1205,1108007568553951303),(1206,3579091732647238598664),(1208,31435871618509110637756424),(1209,1860056473280561214),(1210,138555311235258),(1211,9335174030110970544343),(1212,12876304794493026664514),(1213,1720444885033402462),(1214,8892267488468502978700),(1215,6493974569610130817159),(1216,950362887616233620),(1217,131957436063918),(1218,224307217809479),(1219,959370086871089316),(1220,3136225748696426758176),(1221,812187197062890231090842771524),(1222,12101960372664677203976),(1223,170431214927919),(1224,1134986279256858705),(1225,93090424367603638805610536),(1226,75264709141079201391853694),(1227,1711436586065690677),(1228,111225344864159682557190192),(1229,9445746396615621009568),(1230,1153060607593439420),(1231,9076834030941080535174),(1232,136905774579814),(1233,1008926177124515936),(1234,14093884491596093440062),(1235,279807698175895011507852148768),(1236,15237506058024617820198),(1237,1085495068713197741),(1238,3911115110478942584836),(1239,132506990731428),(1240,136905037242564),(1241,1108004270019092678),(1242,815243901531111464),(1243,67103352950438942177542276),(1244,136905171460193),(1245,93089723350789294169358376),(1246,14130714927699797540944),(1247,9445872506202488479932),(1248,1126035162276708530),(1249,169328817643540),(1250,990910679573217413),(1251,1896066026362781764),(1252,8302034753247350751377),(1253,15680200877151237996552),(1254,138003609223383),(1255,1139543212446990500),(1256,8560329705974398263431),(1257,1153060609606910045),(1258,8744770122914773704864),(1259,3911115114327367557189),(1260,1108004270019068111),(1261,990910679572709523),(1262,12544200348022356475909),(1263,8707881132868618190980),(1264,111225344837124888237309997),(1265,8707908162163501007045),(1266,9076870068535266394151),(1267,127006747730084),(1268,1153058409979633880),(1269,140754200355032),(1270,9076870068535266394247),(1271,10920981455571303841800),(1272,9076838537839242788999),(1273,210015244730478),(1274,1153058410315055273),(1275,1153045214430691536),(1276,1013431976714764496),(1277,1013431976446263501),(1278,14093884498193834369086),(1279,13577312605488242302993),(1280,1135039063399170237),(1281,1387137825308483604),(1282,116561924366485),(1283,13208364209916567142441),(1284,9187491977934352736390),(1285,10920940906132697063460),(1286,1842030525804879918),(1287,31435650307127519075442726),(1288,309517049676330112222436499502),(1289,175928370511920),(1290,1711436585126027349),(1291,9445872508950931865769),(1292,846758103202111521),(1294,132506990731460),(1295,626467785914823264191076696196),(1296,981897982156111924),(1297,222108462866476),(1298,1135026966690889852),(1299,132506319167657),(1300,1139548706112372898),(1301,1819512527668027438),(1302,1008905279020638229),(1303,1139543212446744740),(1304,1139543210030604452),(1305,6494042131851214160008),(1306,1085469776657326242),(1307,224855832674325),(1308,6896281735733863701920086604939330),(1309,14093884496544566591535),(1310,75264155684703894810968198),(1311,609139043437913678974176051366),(1312,1139538264241578153),(1313,74357830281905344559308966),(1314,131407143362720),(1315,1153060607593136290),(1316,3023169),(1317,7748489605220487460358430080843838),(1318,76171182117836391183908996),(1319,12080111668),(1320,1153060607929073880),(1321,1139547610023706840),(1322,4990069519723467428909853051265186),(1323,5132071149981424160061994871103650),(1324,619045283798338812550239895698),(1325,3579091732649990234132),(1326,2535563671855448907461402672087084),(1327,1441214009675595793),(1328,128452537793668148296753200),(1329,9187523510829667180641),(1330,1153060607593504956),(1331,74357793388417197140197542),(1332,119860593524808),(1333,1117019159009239113),(1334,77380144848956864553361553),(1335,8892407130847169839230),(1336,810742502202318983),(1337,609138741206458775317888958597),(1338,626467785914823264191076696199),(1339,202864056565808),(1340,14905478176593420918833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596465,get4 s2596465 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596465 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243622a84530f1d 0x14ec29f851b0919 0x134051448d914e 0xcbc536494b81be) (w 0x1f6056807c92df 0x285a50dc4ef0a79 0x151412d4a6d84e6 0x29ee28a88168a8b)) (q (w 0x297a53ec4b102c9 0x6ae07283210356 0x1f3a0c7c18f1151 0xe444c743218862) (w 0x27a21c8c24b094a 0x69c2dc48a98a92 0x6a42f14a5f835e 0x2a0616a828294ff))) (q (q (w 0x20fe11d883f02c9 0x26ea541c4ef0a75 0x96a4ddc14f0446 0x152c33b4a858f7a) (w 0x25561428954950f 0x2a261dc83cb0a21 0xa04173803106c5 0x96c53c825c9517)) (q (w 0x1622546c7bd14f3 0x13418f82ab8556 0x6bc3de4a8f9296 0x104c08782e69523) (w 0x96c548825e9527 0x2a440a68a2a9523 0x28fc302414d951a 0x78c0b3825e947f)))) (q (q (q (w 0x1edc46c4a8d8452 0x8a40d783968f6f 0x13bc2868a4a9523 0x541354a4b89d2) (w 0xa0413e82c70022 0x2a5e22a8772952b 0x6a54cc48f1441 0x229200dc455004a)) (q (w 0x197254dc2510232 0x152c4f5465d8b72 0x1aa40268754953b 0xaae15580a2953f) (w 0x1f4450b85191529 0x2a52551c04f1543 0x26c425683590fa6 0x1f4e45484851372))) (q (q (w 0x290451a808b02c9 0x119c24284ef0a36 0xf043ff8aa28117 0x1adc2778686946b) (w 0x119424287d1102a 0x99627882648d0f 0x1f6235bc4e9150d 0x9923ecc37b0782)) (q (w 0xf044df853b082a 0x1056163826e84cb 0xf0429d82650d6d 0x11443a6426586f6) (w 0x1bd235bc90d0ea6 0x1adc37d86ed089e 0x9340d0825c921b 0x6fe0df8164950f))))) (q (q (q (q (w 0x97c12d81af1445 0x25e64bc83ae9547 0x1e72552c313056d 0x2a8a3cec46d08de) (w 0x150a553c5bb1456 0x3ac2054aa9894a 0x153425c8a348817 0x26ee0e789ba946b)) (q (w 0x7c2555c2dd0a79 0x6440a54417882e 0x6e42b785bc955b 0x16f612587008adf) (w 0x1e763cb831b0f39 0x1102425c4ad1095 0x2a541ad4aaf88b6 0x21ae435834c9563))) (q (q (w 0x221a3e9c5490fa5 0x12ec4cb4ab38232 0x17343ee86850a86 0x7340ef83970b86) (w 0x3941fa43978a1e 0x110c4578440956b 0x2ade52484c4915f 0x94a05bc3b5016d)) (q (w 0x3f427d42538336 0x123c49f4ab981f6 0xbcc00882949577 0xb1c13588fa852b) (w 0x259c1598011002a 0xf8410d42b38656 0x2de1ee80b68437 0x151a47dc3e314a1)))) (q (q (q (w 0xd4255ec3d7093e 0x163404380a3003e 0x2afe31a87f50c7e 0x38c0d4822d0ec5) (w 0x14ac44e88748ec7 0x2b0e2aa853e9583 0x43c20e802d0295 0x13f42098aae958b)) (q (w 0x2a541df835a955f 0x295e2308a56958f 0xd441a6801f04cd 0x25c40d4ac98146) (w 0x2b2e2a789ea9037 0xe741d289230c1d 0x16e432a8482959b 0x2b3e22d841c8907))) (q (q (w 0x6c2531ca6312f5 0xf4c4bd41b181be 0x3f4223497b892e 0x11940984ad181f2) (w 0x2b4e0d985f88263 0x28fe27e845b147d 0x27ea56ac485135d 0x3c39349fb8656)) (q (w 0xf62393c0fd01f2 0x3dc20d45778aee 0x123c20f4ad781fa 0x3dc242841e95b3) (w 0x3dc2ba4adb81fa 0x2594335457581fa 0x259602881b3036a 0x6bc2f18557110d)))))) (q (q (q (q (q (w 0x284c12d892f13fa 0x1ae42f685890d1e 0x155e12580e30da6 0x3dc20d84690db9) (w 0x199425f847b01fa 0x12644b286b10aae 0x155e22780e30636 0x155a284c5091331)) (q (w 0x92c24c8509034e 0x12522abc44f01c6 0x972358c41b0aea 0x38c0d98915054e) (w 0x24560af80a2854f 0x1b924b2cad30a11 0x4c004862f0aae 0xa9c2fc4557801e))) (q (q (w 0x110c2258463050a 0x3e400780090026 0x118c4b242a781fa 0x3c0048013089a) (w 0x1874568496581c6 0x155c153849712ca 0x4c25c862d09fe 0x1b740ad800f0012)) (q (w 0x155e12586e4854f 0x55c35842a7854e 0x1ad2358c0fd01ee 0x11f43dd46dd930e) (w 0x9a435a496584ea 0x3dc07d80830112 0xa9e15386be84d3 0x5842b683dd0a3d)))) (q (q (q (w 0x1afe27f83391572 0x28fa4c3c2d70811 0x56c07e80f90972 0x1b6c02f89de81f3) (w 0xe7400b80ed0196 0x8ac04488b50a06 0x12e432c82410136 0x58407e80f702ae)) (q (w 0x1b0c37082a70d96 0x4c00780090c16 0xb7c16a807682c3 0xb6403b42418506) (w 0x90420f84950db6 0x4742d949df81da 0x18bc0d885eb111a 0x182c0d9844d01f2))) (q (q (w 0x15c2fc89df002e 0x56c35884690392 0x3dc07e82a70d96 0x2400984b902ae) (w 0x47425541b1801e 0x6c411081f10106 0x5844ef801701be 0x18bc07e80f701f6)) (q (w 0xa9c365860b01f2 0x15c0ab815b0392 0x1ac423485f90366 0x3c00480130972) (w 0x88411586dc82c3 0x1b1a07dc0f701f6 0xa9c36581610d7e 0x1f640f6826482c3))))) (q (q (q (q (w 0x214436341b18a96 0x1b2c0b0854b08d2 0x5840d881fd054e 0x1f3a0d8c2a70d96) (w 0x126412584c11026 0x14fc28686e508f6 0x113407c862f0a62 0x142c23485f90366)) (q (w 0x152c316837909fe 0xf2400780090026 0x7b60b082a70d96 0x103c20f82d9058d) (w 0x24076824105ea 0x19ba07ec0fd01ee 0x1614080811b1046 0x37c4a5804b0956))) (q (q (w 0x7b411080fd002e 0x72402b81b30792 0x1964234860b0bf2 0x1ae40ad81570972) (w 0x9a407c862f0da6 0x13fc285844d016e 0x6c4361862d06f2 0x152c00780130012)) (q (w 0x5e0b082a70d96 0x1f3c23d84990b1d 0xf24286853f0dca 0x11343178841047a) (w 0x152c2ab84ff0a16 0x6cc07c862d06f2 0x58400b81fb0bf2 0x2400982a70d96)))) (q (q (q (w 0xf8c3624017801e 0x1022025c1f909c6 0x37c12f40f98766 0xf0c40d40fd836e) (w 0x2400b873c82af 0x233200bc00f0026 0xde41b4415b9336 0x112c317416189fe)) (q (w 0x58439e41b1822e 0x5c137826d07c6 0x58407189a282c3 0x5c15d82c1058a) (w 0x72624b8aae82c3 0x24ac4d284970361 0x5c13682711086 0x92c12e85e70fba))) (q (q (w 0x9bc13681b30d76 0x184c27f8161002e 0x9bc13686ba8363 0x11020f6c4ff002e) (w 0x269424b862f08c6 0x5c13682710a8e 0xde446189a28483 0x1fe453484ff06de)) (q (w 0x17e40f682410d22 0xb1427f824b0362 0x9bc15d82c104da 0x1cf43098161002e) (w 0x6c61d4896482c3 0x12d20f6c0870ac9 0x9062238441032e 0x1fa2134c37706bd))))))) (q (q (q (q (q (q (w 0xb1e13882a788b6 0xaec1608161127d 0x9720b0c017058a 0x13d436f42f59446) (w 0x13bc16d8aaa883f 0xc94195887e8897 0xc4c1d383f68a63 0x163e145884a8aaf)) (q (w 0x5540b8817701e9 0x1dc17c806e81eb 0x1194243841882e3 0x17e62e6889885f3) (w 0xd6a134c33904d1 0xf9c43f8a95079a 0xddc19c856d07d2 0x18be3d7876b0ef6))) (q (q (w 0x1cac1ad83e91529 0x19be1bb83390ada 0xdbc1c682fb1529 0x1ac628083390b02) (w 0x1404220830106d1 0xbf4180836a8d73 0x1afe02889468d77 0x1b161e683bb0015)) (q (w 0x1866280828b0c31 0x1da369c0710d59 0x32a067c071019e 0xeb2061c0c30422) (w 0xf741f24211861a 0xc8c2a78404875b 0x1b762098ace880b 0xd7240dc3e71529)))) (q (q (q (w 0x2441ae48418776 0x59c0f14899867a 0x26844ca416782d2 0x68450948c38826) (w 0x2a1c4ab85b6928f 0x121c23384d892cb 0x266e0478268932b 0x276420683951529)) (q (w 0xddc19c84fd00f6 0x2684358835c9343 0xddc4e886591336 0x2a4c20986b50672) (w 0x11e612584788cb3 0x266e19583251441 0x26860d781a70bc5 0x1144125811d0c81))) (q (q (w 0x277e23589768c83 0x19a4555c3d30ad9 0xc6c385871b01c6 0x108c38d86730e0e) (w 0x1c2c1bb89df0e2a 0x277e38d824b0e32 0x1a4c48ac58d1229 0x69c2db8a37125e)) (q (w 0x22142278509035e 0xe8c4ab895907ae 0x1c0c18d84990cd2 0x1c6c3838a4f0e22) (w 0xd2a55cc9df0e12 0x24bc26e881704ea 0x18cc3fa87dd0f9e 0xfdc0d781a70c6a))))) (q (q (q (q (w 0xf5c407844f134e 0x269e18d84990cd2 0x1c6c38887031572 0x293c38389df0e12) (w 0x1ad445386b29573 0x13c5104acf8e32 0x1aca568c6b507a2 0xb545104ad38442)) (q (w 0x1f840278a1709b2 0x1cac56781bd15a2 0x152423589df0d6a 0x1c640718ab90e2a) (w 0x24cc25b47e18e16 0xcb6196848a896f 0x122e18e89391295 0x1b7c319849712e5))) (q (q (w 0xe74277850d11b2 0xfda49cc53f0a72 0x1f743fc8a4b13a6 0x96c09c85e70bde) (w 0x24e4110823f046e 0x131211bc4630636 0x26e424b892f02b2 0x19943fc8abd10c6)) (q (w 0x179c2f685ef0fba 0x884453825b02fe 0xc6c38887030d6a 0x8dc23d8709101e) (w 0x38c23188510496 0x1c1c3f0870f0e16 0x2a620acc7190e36 0x187430249398966)))) (q (q (q (w 0x1a6249cc7191272 0x6ac141802f00e2 0xc1429d839d13ce 0x9044c1851b0572) (w 0x5140a181410272 0x24e421d806d024a 0x8dc39584ff1372 0x38c23188510496)) (q (w 0x1c1c3f0870f0e16 0x1c540ac87190e36 0x38c38a82370922 0x1f8438787190496) (w 0x25620a1c71b0e0e 0x26820a2c3f510c6 0x242c509825b040a 0x141c0a141598be2))) (q (q (w 0x160432c87088287 0x6402480a3010e 0x56450981a70b3e 0x1c0c35a85f10b1a) (w 0x38c09787070e22 0x92c231870b0e2a 0x1c6c3f0870f0286 0x160400c88f682b3)) (q (w 0xf4c2b68709028a 0x50c0ac863f07ea 0x1c6c38887030d6a 0x1c2c3f0870f01c6) (w 0x50e38387150636 0x516183832d1441 0xe74536898d0891 0x1ad4026831d07ee)))))) (q (q (q (q (q (w 0x5120acc63f0c0e 0x167c1024145838e 0x6b40d285e3010e 0x1634509825b1296) (w 0x1a640ac85f11216 0x1c44381872b028a 0x92c387812f0e32 0x50c2a488510e12)) (q (w 0x1f84387846301c6 0x13fc383871b0e32 0x191410341438e16 0x50c0fe41459216) (w 0x566130850a8287 0x152c38584ff06f2 0x50e38c81430e1a 0x14120acc4ff02b1))) (q (q (w 0x1f742ec41ad85fe 0x143c1d283f10c66 0x872103c31b0286 0xfa440d423780fe) (w 0x1a4c0a2868c84c3 0xf4c2e341458a86 0x81e1038708860f 0x2abc221803f02b5)) (q (w 0x56e27e845b0826 0x1104221803f026d 0x11265638a208877 0x1ec1b6839509f5) (w 0xd74358835e80f7 0x104c280833900f6 0xd7e280858e80f7 0x2a541cac4871439)))) (q (q (q (w 0x11261ee84488a0b 0x275a2c7c10f0b01 0x125c4f9459f850e 0x176643986e68b8f) (w 0x11403580210145 0xddc19c83688043 0x1f7433e404589fe 0x27ca035c4991066)) (q (w 0xa14217465989ba 0xda619a84e106d2 0x42413c8023069d 0x42613a87f28047) (w 0xaa21afc45906bd 0xc2c1f8442f8512 0x11744e843f187ae 0x99c1a5467d8826))) (q (q (w 0xf8422446b1810e 0xa141e9887c8893 0x15b2373c36f06da 0x148419c85530892) (w 0x201a224c1590286 0x143c1f986330fba 0x1c3455580e30286 0xe740ac84490a9e)) (q (w 0x1126130856c82b3 0x1c5c19c815906b6 0x1f86031807282b3 0x5660ac83770e2d) (w 0x1c6a3f9c28111b9 0x66c25a481b82b2 0x21f6125825c90e7 0x24e6209845d1481))))) (q (q (q (q (w 0xbe01782df0505 0x110c0a584cb02e5 0xec415883aa82e7 0xd0e1a188688757) (w 0x7c21d8c1ef0065 0x5e6088841b02f2 0x3dc00b8ad50db1 0x9aa4b9c6e110d3)) (q (w 0x18824c6c41d05ce 0x2634089816182c2 0x1b6600b86d88c43 0x2b6245cc33f1171) (w 0x2636089800b04fe 0x268637889ef0ee9 0x236046809302c1 0x274e37981b50f05))) (q (q (w 0x26c24efca950831 0x147a16fc2e505be 0xe2a172c61d02ba 0x14421c5c3370742) (w 0x2b5228fc3b3077e 0x22fe2428a1d117e 0x102a461c45b1185 0x5fc43a440b865e)) (q (w 0x155c40b49e791ee 0x1ac6358835093df 0x285e56081a70939 0x8b412c816b0a4d) (w 0x5e00b87fe9483 0x2a4a3ffcadb0db1 0x108c4614a6d88ba 0x1f662a587d89187)))) (q (q (q (w 0x212a132c54b04c9 0x176c0b1484b88b2 0x13e00b804e82c7 0xaca00bc0170115) (w 0x11b4241408b864a 0x120e2748a568567 0x19722edc28b0d71 0x104c51f465d88de)) (q (w 0x1afe22986be8d73 0x264a245c0e10915 0x2244560499384c6 0x295e0448718947f) (w 0x5ee36d817b0185 0x1354221818d115d 0x25261168948831b 0x246a549c00b02c1))) (q (q (w 0x17c41d2850f1482 0x246e34587c70d26 0x57c54cca370145 0xf5c4ac8ab9856e) (w 0x189618986249583 0x38c55ccab90c19 0x159a563c3a3073e 0x1db22b3ca990092)) (q (w 0x2b3e140809904d2 0xbe4008828f1095 0x26fa425c4fd0826 0x23c4ed49bf8a9a) (w 0x434540818c93b7 0x26bc20985010226 0x190a0c6c459143a 0x261c34f4a1d88ca)))))))) (q (q (q (q (q (q (q (w 0x1f54045469f87c6 0x22e07683c9081e 0x15da159c2b3097d 0x57c43a4987870a) (w 0xc941f084069503 0x14dc1f189cc95a3 0xde42a583c905b2 0xde41e489f6939b)) (q (w 0x29424fbc76f0a96 0x27dc4e6862b07c2 0x1dbc1bc854b016e 0x1b2420e40b78f22) (w 0x3e24e6cac50836 0xf8c2b640f987be 0x27de07f818887bf 0x170c30a8993069d))) (q (q (w 0xdac19a828500d6 0x13fc0e6844f06da 0x1c6452b87570496 0x10ec17180768e33) (w 0x101c07984b5144a 0xdac4b384f50516 0x15407583ad06da 0x1e4c23186e10b02)) (q (w 0x12e41ef87690e32 0x7ec1f1837909fe 0x190a079c6ff0f62 0x295c4a8471988d6) (w 0x1da402680df036e 0x1ea407983df0d56 0x1ec43ab824b0e32 0x21f2079c6ff03f6)))) (q (q (q (w 0x1de2355c0df036e 0xb844d840f381e6 0x171e2e3844285c3 0x4bc0fe81570ef1) (w 0x28743bc471981e6 0x44c0fe49518f52 0x5124b3c5810dba 0x259c3c9811d0932)) (q (w 0xc3413989d70a2a 0xdac14288e30552 0x4bc370879f07c6 0x1154125837900a2) (w 0x1ec447380f312a2 0x1c643b487570ef2 0x18ec04689808e33 0x642b28a2b0286))) (q (q (w 0x8841f18581000a 0x282c12c811901fe 0x1ea40d984550b8a 0x1b8439f879f1596) (w 0x1c642d585ef06f2 0x1d5c3bc87b10496 0x114c025408d81e6 0x19240468793023a)) (q (w 0x1ec412587190bae 0x3cc3ab877906f2 0x13d427582a68097 0xae40028a4c811b) (w 0x3ce20982410fd2 0x30a153c8cd0fd1 0x26c420d802f0216 0x275a061c41302f6))))) (q (q (q (q (w 0x5ee1a8834d066e 0x84231dc3cf1245 0x91412d4211866e 0x89444e86850be2) (w 0x91c4b185128c93 0x38c4474513844a 0xe9440d87088e33 0x18144aa86dc9247)) (q (w 0x4f4505811701fe 0x22360288879111a 0x6fa4a8c2850481 0xedc00841bf838a) (w 0x1f3607487cc92ab 0x271a4b1ca1d0e15 0x149436b8681066a 0x11ec500839d0182))) (q (q (w 0x30c139802f04fe 0x43c01986dd0836 0x13fc29080e90b02 0x1b5e209837908d2) (w 0x8c13c80590051 0x23dc2bc81ed02be 0x16dc0d883690b2e 0x1fd43e3864510ea)) (q (w 0x1a2c34680df023e 0x514112822d0d26 0x113c23c89fd108e 0xf8c36b870f0ce6) (w 0x13fc38187110d6a 0x50c28789630e2a 0x293c0ac87090e0e 0x1c6c38583790bb2)))) (q (q (q (w 0xa61d6899a8047 0xd3423cc1ed0b6d 0xa4203839d113a 0x1fd43e3864506d2) (w 0x113c4fe868b0d1a 0xf8c36b870f0ce6 0x13fc38187110d6a 0x1c2438381430a1e)) (q (w 0x1764527871b02b2 0x6bc0d3870b06f2 0x8c0db869901da 0xdb2011c9630e2a) (w 0x1c241d2884507a6 0x1c6c28781590496 0x38c19f84ff0286 0x27d2014c0230e1a))) (q (q (w 0x50c29084b90aa6 0x15c42f743698046 0x67c0e3825d0d32 0x15c6011870d01c6) (w 0x43c4e684f513b1 0x17644f3812c8bb3 0x1c445108019000a 0x8b432480290e06)) (q (w 0x11ac2b880e310ca 0xe9427f83690e2a 0x1c340ac81430e12 0x4b6383824b0046) (w 0x4b4243827f0841 0xda438a846b021e 0x107c183412d89fe 0x8c386828b095a)))))) (q (q (q (q (q (w 0x9fc4d8430789fe 0x2114183800b090e 0xda438a846b0052 0x56438483a509fe) (w 0x1c340a1850f0496 0x1c34071812d0046 0x50a096c71b0046 0x566011870d1246)) (q (w 0x1604387844f142d 0x17c43e3866511ee 0x18fc31a8639157e 0x1c4435a831b11b2) (w 0x1c1c09681590e06 0x1c24011870d01c6 0x233a183c1431036 0xb2415b8609146e))) (q (q (w 0xcd4137828d0022 0x1b8c1b5822d07ae 0x2114407858106da 0x1c6c287824b017e) (w 0x1ad440d8709060e 0x13fc0a187030e22 0x38c014812d02b2 0x1c6a014c0230e1a)) (q (w 0xfcc31987dd12a6 0x50c071802907a6 0xa6011870d02b2 0x188c2c880a50715) (w 0x18d4112822d0f7a 0xfcc3e488450e62 0xa40fe40a58a1e 0x17c447e40298e16)))) (q (q (q (w 0x6d44468662825b 0x6cc18d89b9092e 0x1f74531430788aa 0x25a438a863308be) (w 0x8c38680e3040e 0x1ef2103c1430e12 0x1a2c48d87c7128a 0x2b021b4c6530a1e)) (q (w 0x1a442c687f90c4a 0x1c0c38889f30d26 0xf540a1850f01c6 0x125c1c5c0230e1a) (w 0x1c3438d82071372 0xddc38487070046 0x284a103c0290e16 0x23dc43a81a70492))) (q (q (w 0x18fc2f8847f157e 0x236431a87c7113a 0x104c103441f81c6 0x1a5414d87f6840f) (w 0x7b447f4571946e 0x16dc0af831304ea 0x1294112862310ea 0x203c422822d0716)) (q (w 0x1c6c287824b017e 0x38c38387030e22 0x81c38780230e1a 0x1c2c1bb870902b2) (w 0x18221c5c1430052 0x20bc3418525128a 0xa5c05286b107aa 0x143c14380e30626))))) (q (q (q (q (w 0x1ef455485b68b23 0x1fd43ee817b03da 0x18d43198225045a 0x143c0718719112a) (w 0x176418d85908bb3 0x14ac2404591850e 0xadc2f88683142a 0x15c430f882f0caa)) (q (w 0x38c18982970d62 0x120450a4571850e 0x263a2ecc655056e 0x16dc2ec810909ca) (w 0x22742958a3703da 0x242c3fa87c702f6 0x1c6431f86350be2 0x1c2414380e30ae2))) (q (q (w 0x1c34014815906ee 0x1c4438181430046 0x21c47b8a168ae3 0x1fd43e3866502f6) (w 0x18fc31a86390be2 0x15c418d844f11b2 0x564384838b050e 0x81c387870b06ee)) (q (w 0x1c34381871101c6 0x1c1c01481430046 0x6040c284348047 0x13844b584328053) (w 0x1241564143866a 0x61651b863082b3 0x87a011c0230e2d 0xf1449f42078a3a)))) (q (q (q (w 0x11644d5421f876a 0x93c105438b8826 0x1822105c51703a2 0x9644cb82f10976) (w 0x17a434287b90a86 0x170c41185cd0fba 0x38c46386788867 0x2540478160886b)) (q (w 0x3c604480f0811f 0x1bc222cc8f712b1 0x188c32e44bb90a2 0x47c0c1818a8a2f) (w 0x60e1288187094a 0x129408f88770315 0x3420c3c251030e 0xd3206ac0d50606))) (q (q (w 0x34504418b94ba 0x106c13e849484a3 0x9f622d84130dba 0x260c25a830503c9) (w 0x76445c41e582aa 0x120c45f87d08607 0x22fc34344839272 0x18c621d84d68ae3)) (q (w 0x44c34d44038806 0x222c24a82830836 0x55409488cd0572 0x104c45784430882) (w 0x194e55b825e8c93 0x1f2a32ac89b06a1 0xc2c52d465d8156 0x38c5438965102e))))))) (q (q (q (q (q (q (w 0x1a0e11187be8ce7 0x280c31288350ce6 0x163441185ef0c7e 0x22405185850b16) (w 0x52339c05101c6 0xa0417043438686 0x116c2098a8b112e 0x1a6624a869a85c3)) (q (w 0x265a13fc27f0015 0x152c3b646b589be 0x1b8e02587868daf 0xe3e28e838f0819) (w 0x2382381c9570299 0xcac20747078a1e 0x1c2e1e4853e8e13 0x1c3614583e106d5))) (q (q (w 0x77a387c22d0b71 0xcac28846b58d6a 0x1c561e7895c8e23 0x2712373c0510dcd) (w 0x20243dc46c58d8a 0x1f2c4594717853a 0x247420c841b046e 0x26ac25784cb02ca)) (q (w 0x230a38dc41309fa 0x1cc6139839514de 0x1ef60e6822b03bd 0x4c614181311499) (w 0x1fd40518a1906a1 0xaa430385ff0b1a 0x4c400287e9050a 0xcc139802f05ba)))) (q (q (q (w 0x88407f86dd0836 0x22402887c10312 0x76c3ac834709fa 0x116c2098521025e) (w 0x1a5406e80c08263 0xcfc0b283a5043a 0x12bc53784890f12 0x9cc01782dd143a)) (q (w 0x1b7420d80330f56 0x4c411080ff08aa 0x22402887c10312 0x1dec1a386e509fa) (w 0x230c22d84130eb2 0x287447a87888183 0xc7c26141318ef6 0xac03888210d5a))) (q (q (w 0xb7416c86dd022a 0x1a6434d82df08f6 0x11540aa8191033a 0x4c43d580f30c3a) (w 0x125c06085c90cca 0x1484209845b1186 0x76c3ac834709fa 0x1c181402b825e)) (q (w 0x123c50f887f0183 0x5540ae84b30d36 0xae453a41318826 0x104c30e84b50fd2) (w 0x130e2a485708607 0x116c46181310606 0x1ec43bd834709fa 0xae0ed812f0056))))) (q (q (q (q (w 0x163a098c54b0b51 0x3b4061803307c6 0x140c1ce86ad0826 0x4c4025822b116a) (w 0xd1c37283790112 0x118c0ed87590ef6 0x30e25c802b0e02 0x97405182491501)) (q (w 0x88c11485f10b1a 0x426286530cd6 0x1b4a262c0e30636 0x18742c5819d1296) (w 0xa0c30285cb05aa 0x51c0a081490312 0x106c01780ff021e 0x1d641a384131362))) (q (q (w 0xac380808908c6 0x1e244dc84b905ab 0x23b426245038186 0x1e24044850308f6) (w 0x30e3ac87a30186 0xf4c439883d0969 0x1fe456383f505d2 0x38c3d180010b16)) (q (w 0x4ac5628282898b 0x3fc12086dd113e 0x172c553818905d2 0xe8c1cf84c50bde) (w 0x118c1a3800109fa 0x67c25c802b0e02 0x30c0db86ad034e 0x23d43d880e30636)))) (q (q (q (w 0x1e8c3ac89b90826 0x17344fb86dc8257 0x19e43fb863f04e6 0x2243ac831b0256) (w 0xf8c4ea412b81c6 0x3b40f282d5092a 0x1e241bc81311186 0x1dec0db86ad0256)) (q (w 0x12e4015870108c6 0x290a061c0c3033e 0x2484241412b824a 0xd1c37288f50f62) (w 0xac38080c30f56 0xac50e87888057 0xae3bd80c30f56 0x3b44d8802f00e5))) (q (q (w 0x674184847b0d5a 0x187426384c113fe 0x1c3424b86570cc6 0x116c461888d01e6) (w 0x11540d9834709fa 0x2b2c3d581fb0e02 0x1dec015802306f2 0x1dec1bc8a9d0eb2)) (q (w 0x1e2418387aa80e7 0x1a54041865c8187 0x21fc39883a5072a 0x1acc0e989050f62) (w 0xd7c257891d02ca 0x13f407180c31356 0x1d6402883470dca 0x1dec461845b0826)))))) (q (q (q (q (q (w 0x1cc3c4802b0046 0x30e0fd802280e7 0xae03987010056 0x1ce0ea809103e1) (w 0xd6a015c02b0c5d 0x171a048c33906ee 0x216c33d81170fba 0xe5a0f2c50f1182)) (q (w 0x8a41cc42d58496 0xe5e3ee89f286b7 0xe6628d81d70819 0xd2e34986590695) (w 0x4e40b28aad0885 0x242c3fa834a898b 0x19fa1a5c8b70ba2 0x56a281c8b7022e))) (q (q (w 0x104c27e863107fa 0xaa1fec9eb08b6 0x12d4457458f8496 0x27aa317c1550b8f) (w 0xfa402246318aa6 0x12cc18140458516 0x2102181c45b09fa 0x132c2a946598676)) (q (w 0x157e2af86dc8cbb 0x2b5a20ac00b0829 0x27a422186998996 0x584136806d08be) (w 0x1b4e27e863d04e2 0x226436980990ab9 0x7ec046885e8133 0x13f404c82c70132)))) (q (q (q (w 0x1972046c89903f6 0x7bc206841b0a5a 0x104c2d4835d03d2 0x12b454a884a8133) (w 0x13e41ab841683d3 0xd8c0f786dc858f 0x8d4163853c86c7 0xd5c0bc81650aa6)) (q (w 0x13e419d81e906c6 0x1814094809909e2 0x116c2d48413155e 0xd8a094c08d001e) (w 0x4a4147833b152a 0x2642214235811a 0xfc11a841308b6 0x23627e808d0252))) (q (q (w 0x5541ae81ef04f9 0xfc54a86b90676 0x22642098621051e 0x4c41b18acb0db2) (w 0xbdc4fc403f88b6 0xfc1208aaf099e 0x13f4209845b0c42 0x23456586d91132)) (q (w 0x5744ba403f8046 0x1b440ea88af081a 0x116c20984fd02c2 0x23452289ec811b) (w 0x222c1aa8a950c32 0x1004209845b05c2 0xecc56581fb09fa 0x2a4a046c3c1077e))))) (q (q (q (q (w 0x2344f540998022 0x5940f3838e811b 0x132c56b89af13be 0xe2c209845f095e) (w 0xcf44ba840c8253 0x22bc31e815d03aa 0x2b3c4d184ad13da 0x8d6209845f09fa)) (q (w 0x8d44dc84ad0251 0x18c404681fb13d2 0x2341e783bb079a 0x26201fc023007e) (w 0x3b4384408d802a 0x1f5410d808c8133 0x272204cc0ed0132 0x15ec03040ed8656))) (q (q (w 0x19245398a4c80c3 0xe9420f41298826 0x8d618387748437 0x7ec378876d0e92) (w 0x1a344f9427d8046 0x13f4324888d092e 0x6cc22a87790a1e 0xb1e14280f2851f)) (q (w 0xfc378828f0ee9 0x9f4015813103f6 0x9f63a4845b0046 0x9fe089827f0db9) (w 0x103442c82e5115d 0x5844db81d50682 0x1c3436c83ad04fe 0x104c40c84fd03f6)))) (q (q (q (w 0x7ec27e855301e6 0x8c22d803f0b52 0x127c334428f84fa 0x236c43189ac85c3) (w 0x15843fc83d706ab 0x125c2f585ef1086 0x6cc4dc880f1426 0x1d1c3a5824b01c6)) (q (w 0x43a786ed0ea6 0xadc185866886af 0x203c00085671582 0x284c0d4896486c7) (w 0x1f742f787130a8e 0x92c00085830b16 0x38c125836301c6 0x2a1c3898a7e871f))) (q (q (w 0x17c43ee8a1304b6 0xe3c312863f0c66 0xc1c24b87970eca 0xd5c29089b901c6) (w 0x7ec01f85a90a96 0xa3c015824b0046 0xa2c0e443b388b6 0xb2418a89a3036a)) (q (w 0x26340b041c988aa 0x13f455789ed0516 0x14542bb43bf8826 0x274c2a18547061a) (w 0x1cac0e483bf092e 0x2234331868d0e6a 0x1dfc3c184550366 0xd5c13e80010766))))))))) (q (q (q (q (q (q (q (q (w 0x7ec01f85a90a96 0xa3c015824b0046 0xf944c641c988b6 0xf4c2c0836b0516) (w 0x26e407184970cd2 0x72437d86f30636 0x9f436c84fd0496 0x152c01583570826)) (q (w 0xfc22d85a9051e 0x3320e4c02303f6 0xb6c4d781ef03d6 0x160424382df072a) (w 0x1b2c05d827f1346 0x9f61af84fd1596 0xb6c01780cd0b01 0x44c0f781eb0506))) (q (q (w 0x132c4d889af01ee 0x3364f4827d1372 0x132c4d781ef0e35 0x13f439389e91372) (w 0xfc01180cd08be 0x2b2c066876d0392 0xfe011803f0392 0x3a406283c712a9)) (q (w 0x12bc3688165046e 0xe2c27e8727095a 0xfc1be83b103f6 0x316011841308b6) (w 0x104c27e840307f9 0x1b72066c54f08b6 0x140f5841b0d92 0x7ec06686d1018a)))) (q (q (q (w 0x116c209802309fa 0x157a062c03f06fa 0x3ca066c45b0826 0x3340f3840d05ca) (w 0x3409482bd068a 0x116c20981fb0da2 0x7ac29f412989fa 0x72644f848f078a)) (q (w 0x14ec2598519127d 0x14bc52c4237907e 0x79c0f58237076a 0x72414186dd1362) (w 0x34002812911ae 0x13f439384130da2 0x35a094c1fb08b6 0xffc297840d00fe))) (q (q (w 0x75407489b102b6 0x64c0e481610506 0xbec4578443032a 0x2abc20989ed1412) (w 0xdf428381290c92 0x8c22d81fb007e 0x1804351407f89fa 0xb403887750e92)) (q (w 0x1b7423d8273005e 0xbcc03f81130836 0x10ec3788a09032a 0x2abc4f688af0886) (w 0x13f40fd85070252 0xdf422d84130046 0x268a03fc0c5007e 0x3160c68487015a))))) (q (q (q (q (w 0x1e0c22a81b31281 0x36406d80dd018a 0x92c08b8193032a 0x110c45785a706ce) (w 0x104c27e8aaf1186 0x1bcc3a5805108b6 0xfc1bc802303f6 0x239c16382a8818b)) (q (w 0x9cc07f8a0b0b56 0x130423d89b10836 0x11540d9888d0cc6 0x116c20984fd0f06) (w 0x125c379874b00a2 0x31c041891881af 0x163448e80ab0f96 0x1a4c16f839505b6))) (q (q (w 0x74c48289f31346 0x12bc01581650a1e 0x125c06b838b06be 0x104c27e86e3018a) (w 0x1bcc3a580510d96 0xfc1bc802303f6 0x239c4a882a8818b 0x4fc14185ab0572)) (q (w 0x106c13980ff0226 0x104c01184fd1362 0x21b206bc05108b6 0xd9c43e8193032a) (w 0x2abc4618443115e 0x35c23d84c1092e 0x6cc44685eb0cc6 0x314261878308aa)))) (q (q (q (w 0xde40fd874b0de6 0x13f4209845b00fe 0x221a03fc03f0046 0x163447e8a8711b6) (w 0xd82062c0010be2 0xddc3b640d78a0e 0x1fe01f807f06f6 0x254c1eb83d5056d)) (q (w 0x1f1c3ee85670362 0x18d4319858d0fea 0xc6c000888f0c7e 0x74c10e82068227) (w 0x7a448e81650676 0xe2c4dc86d1095e 0x13f41bb86c70826 0x117c03f803f0046))) (q (q (w 0x28c44485408253 0x37404180e7126a 0x143444087cb07a6 0x125c27d821d06e6) (w 0xd7c008884b123a 0xe2c0b281d3120a 0xa444dc84af0046 0x1fc1f6803f06fa)) (q (w 0x1f5a0c6c41309fa 0x74c48e818d09e2 0x8c1c581650252 0x63603f89b9095e) (w 0xd94136821d0101 0x241413f818d0fd2 0x117c27e816503a6 0xd7c011838b0826)))))) (q (q (q (q (q (w 0xfb401f812906fa 0x20603f89b9095e 0x3dc2ba82830db9 0x4a422f80810012) (w 0x12f438985e28103 0x21f44c581a7035e 0x18dc13a85f110f2 0x10d42fd82b70c7e)) (q (w 0x4563856711b2 0x2af418d80e3101e 0x48410241298496 0x6bc15b88170b42) (w 0x21f412d8625034e 0x162c2c685ef0c7e 0x1f0c3ee8abd0252 0x38c125880f0002))) (q (q (w 0x18943a083f48243 0x4842c186330ace 0x1bbc37d880f0636 0x92c07180010dee) (w 0x159c4c282a48243 0x18fc31b858d10f2 0xabc312831304ea 0x125c3cb8765071e)) (q (w 0x48402889b9060e 0x1fc000842301c6 0xfc011852101ae 0x18943f689f28243) (w 0x1ea43b2838f0a1e 0xc1c1bb84970f2e 0x38c01f82351372 0x44c377412980fe)))) (q (q (q (w 0x1bdc37f86fb06ee 0x48407181290de2 0x20603f803f0102 0xaa089c0010435) (w 0x1fa040c0c30102 0x154c25d418d9372 0x1874090812901e6 0x13f40c6819b0056)) (q (w 0x30c040807f07da 0x38c03f40f388b6 0x4a63e582f88243 0x63619d833f06f9) (w 0x64e1a180110829 0x20c07389350145 0x64c17c81291102 0x13f4209840d031a))) (q (q (w 0x48403f83ed007e 0x8c0e980c301e6 0x20410b8219041a 0x94c4f986930b1a) (w 0x2040798497095a 0x1fc4dc802b0a1e 0xb240c9840c8243 0xe3c0e98219120a)) (q (w 0x26e43b4849704a6 0x1de41bb835f0826 0x8c27e86ff0f3e 0x3cc0618081007e) (w 0x206090807f0056 0x2042a480d70ae1 0x30c079803f0046 0x1d2206bc7470103))))) (q (q (q (q (w 0x20406b80f386ee 0x12bc51440d7807e 0x26e44b9838b0fce 0x1d4c22f85490826) (w 0x20403f80230a42 0x8b406286928243 0x92c28780bf0a86 0x1bb44dc84970056)) (q (w 0x4843ab80e3074a 0x2043a7807f01ae 0x284a06bc02303f6 0x9244a341218be2) (w 0x3cc3a341298b6e 0xfb41ab802a8327 0xd1c06b84b900fe 0x64c01181fb0102))) (q (q (w 0x1b7a01fc081007e 0x169c25683e912b6 0x884395882514d2 0x1524071858f11aa) (w 0x3cc0e684fd08be 0x1d2c01f81930112 0x162c09a407f86f2 0x17442eb880d1046)) (q (w 0x19fc28181170103 0x22454881cd0002 0x242c2cd886081af 0x292c533869302fe) (w 0x29a41e8853b1506 0x4bc06b806d0b4e 0x3cc27e842303fa 0x8840448a910e9e)))) (q (q (q (w 0x38c4c4872b0446 0x1fc3a9824b039a 0x76c0c983790e96 0x116c283802b007e) (w 0x3060608a1e81af 0x116c4dc83010481 0x1fc06b83670826 0x1fe27e83790e96)) (q (w 0x35e452824301b5 0x166a03fc07f0e91 0x28c11488770266 0x218412d822310fa) (w 0x4ce0e680e30496 0x904107825103b1 0xe4c42b853b081a 0x56c180893f0a32))) (q (q (w 0x152c22d841307f6 0x13f401f81db06fa 0xf443980da826b 0x1f41208a0913da) (w 0x104c49f851910ae 0xfc0ed837d08b6 0x35a01ec13509fa 0x36e17f82fd13ca)) (q (w 0x110408b830501ad 0x170c3e180db0c0a 0x1f429d82210f82 0x1d6c22d841309fa) (w 0x7f20adc03f03b6 0x5942598443024a 0x4d401e815b0a36 0x104c2a581750d8e))))))) (q (q (q (q (q (q (w 0xfc0ed837d08b6 0x1a2c525403d89fa 0x9cc11086cf0496 0x26c429f85370282) (w 0xf424780cd0d36 0x116c20981750056 0xfc0ed875b0112 0x26c201ec37d0a96)) (q (w 0x4d622d841313c6 0x181422081410605 0x6242e187c301b6 0x116c20984fd01fe) (w 0x36e01f81db0eb6 0x10340ec821501a9 0x1b741418007068a 0x4d4297807d01b6))) (q (q (w 0xffc45f821f07f2 0xdf401e83b5078a 0x104c01f81db09fa 0x50453888ac800f) (w 0xf617e84b30c0a 0x26c436e893f0922 0x26e41ac83b90796 0x76c003837b0eda)) (q (w 0x76c01e407d807e 0x29b4153403d807e 0x2702002c413000a 0x277a06ac33b0a32) (w 0x3560ec80d51576 0x28f400684b502ba 0xf400281150282 0xfc0ed84fd02ea)))) (q (q (q (w 0xe62002c45b0826 0x141c002403d867a 0xdec3b687d31372 0x1bc2002c07d000e) (w 0x17540938603152e 0x8741cc80d704d6 0x12cc3028165022e 0x13f418082fd060a)) (q (w 0x1dd418d89b90d8e 0xdec3b6807f0fa6 0x116c48482e7007e 0x1b741a982730826) (w 0x1bc203ec007000a 0x57425a40d7860e 0x4e401c84c481b7 0x242403e80d701b6))) (q (q (w 0x26e43e98775000a 0x116c003837b0eda 0x1fc27e86c70826 0x1e1cb8582800b) (w 0xe61b3889302c1 0x1f61de83d10119 0xddc2a484830ae1 0xe203fc869000a)) (q (w 0x21cc120819d158a 0x4e40b284450cae 0x104c27e89390cfa 0x1403f886908b6) (w 0x306060808c8073 0x304247862f0d35 0xfc0ed84fd0072 0x116c209800506ee))))) (q (q (q (q (w 0x13f42e3403980fe 0x3060ae845b0826 0x9041b3807d0735 0x104c27e833f043a) (w 0x1fc01c851b08b6 0xd041cc407d800a 0x3344d8810f04d6 0x19f403e808d091e)) (q (w 0x21a400280390182 0x20c41a7403980fe 0x1f63ae8089116e 0x59445380ab0191) (w 0x4d42488869032e 0x1b7401780330572 0x19f41a08161021e 0x169c22083030c0a))) (q (q (w 0x116c20984fd06f2 0xfc0ed800506ee 0x1a82060c07f0072 0xd2c4068765036e) (w 0xe7409b807101c6 0xbc016807d0182 0x58408786dd04e6 0xac0e683350682)) (q (w 0xbdc24b8605022e 0x1104181867d060a 0x104c27e83790b4e 0x76c1bb807f08b6) (w 0xdcc0028039007e 0xe42d384410602 0xde427e841308b6 0x19a2002c00506ee)))) (q (q (q (w 0x21d401cc30b094e 0x1c0a038c9590c1a 0x2d44b6858b0bde 0x403888f702be) (w 0x1c618d824b01c6 0x235203ec00513d5 0xf2c046407f8446 0x1ec54a40b58772)) (q (w 0x29b4048863d0183 0x176c0fe80b50cfa 0x1b5c19c841308b6 0xfc0ed807d0a96) (w 0x32600288a90db2 0x23340ae800d01a9 0x362098241096a 0x594093803d0c59))) (q (q (w 0x13f400684b314ce 0x22a436c803f03b6 0x24e422d8413000a 0x304048400d94da) (w 0x176c33e80b502c2 0x7f4536800d0672 0x324209845b1372 0x22a436c803f03b6)) (q (w 0xf4c2c0400d800a 0x2b143a3831b0cd2 0x13f4120865700da 0x22a43b2875b0db2) (w 0xfc0ed81fd0826 0x125c015824b01c6 0x116c098875d1372 0x26e435d800d000a)))))) (q (q (q (q (q (w 0x1d6c22d81310eba 0x1aea006c005001a 0xe5c2e1403d800a 0x3fc414818909ba) (w 0x7341398867019a 0xac24b8089068e 0x1b432b8ac502c2 0x344dc803d0482)) (q (w 0x19f4209845b09fa 0x22a401f81db03fa 0x2ec046406d800a 0xf403689b1091e) (w 0x144dc88a909fa 0x166c0bf8a6680db 0x2292060c423022e 0x262411180c10102))) (q (q (w 0x1dd4071824b1522 0x7f4097806d0ee2 0x13f4209845b0056 0x22a40ed81cd0002) (w 0x3401f8089000a 0x162c2f4813280db 0x173c01f40818fba 0x170c1e989608193)) (q (w 0x5040c485810886 0x35620980ff021e 0x268c145803d155d 0x1b6427e80d5019a) (w 0x92c36b872b1152 0x1b401f800d0056 0x324231807d0a96 0x75c1a14005800a)))) (q (q (q (w 0x1d6a01eca55001b 0xa7c1fb406d91ea 0x277a03ec0a306a2 0x19f430884cb00f6) (w 0x104c53689b906be 0x7f44f480050dc2 0xddc22f803f03b6 0xddc02286c481ab)) (q (w 0x3542a940458672 0xfb4002837713d6 0x35e095855281ab 0xac003824b06c5) (w 0x75c164840d0a1a 0x125c20984fd001a 0x2932003c0e31372 0x594513810b019a))) (q (q (w 0x274430880d7000e 0xfb427e85db0192 0x1da43cf87570dc2 0x27ac22d8413000a) (w 0x9bc33e80c8800f 0x1437080070682 0x43c32e841a800f 0x26e44f580070192)) (q (w 0x141f6841308b6 0x208c3e18080800f 0xdca006c5c30b96 0x6341f38ac5087e) (w 0x106c1418a25099a 0x62407f86dd019a 0xac33986ff001a 0x427e8423095a))))) (q (q (q (q (w 0x2243ab879f07da 0x1c01f80050ed2 0x1e4dc845b0826 0x1c44eb83a30695) (w 0x19a411183d70182 0x92c548880f1312 0x2240e684fd0056 0xc1c18d80e3007e)) (q (w 0x26e424b80070f52 0x3543b4841308b6 0x1e00287570f3e 0x3600388f5007d) (w 0x1ec4ed83cd0029 0x1c4136836e80e3 0x1a6436c40718672 0x29b442885db00e2))) (q (q (w 0x104c27e83770672 0x15aa038c67d08b6 0x1ee20d80ff0b1e 0x11ec2c787070055) (w 0x8ac071810f0836 0x20622d8413007e 0xd7c51384870079 0x232c350403d8826)) (q (w 0xb640cf81b70292 0x1b6c18d8653019a 0x11ec01e8765149a 0x104c071800509fa) (w 0x1b0c4dc849708b6 0x1ec33e860f0e8e 0x340e680710102 0x1c01f822b01c6)))) (q (q (q (w 0x7f44dc845b0826 0xb52003c03f03b6 0x1a14520400d8456 0x208c2e684330bd2) (w 0x43e083a90742 0xf6125850f0456 0x276c0fe867d04d5 0x1d741bb80450122)) (q (w 0xac0f2839d007a 0x13f4365877f0456 0x1437181cd03b6 0x11622d8413007e) (w 0x2064565895f02c1 0x1c622d83790826 0x149c08b88050d09 0x106c016847b02e6))) (q (q (w 0x1c408786dd019a 0x140e684fd0456 0xde44f58413007e 0x7f422d802b0a1e) (w 0x76c00386e3008a 0xaa003c005007e 0x1de43b888b5007a 0x1c3ad803f000a)) (q (w 0x125c0ee8542807b 0x27b4097850f0496 0x247c31681fd0056 0xdec4ed841308b6) (w 0x13f4115803d0786 0x1de40e681db0002 0xf601f8005000e 0x92c4f988090539)))))))) (q (q (q (q (q (q (w 0x26e424b802b0a1e 0x1db401f80050ef2 0x23a2002c007007a 0x1e26084c90596) (w 0x12a015c3790e91 0x142c3a9854b02c6 0x8c3a484ff143a 0x143a6846903f6)) (q (w 0xdb2015c02b0eb2 0x152c285403d8682 0x73412588d4807f 0xe443828668808b) (w 0x209a025c24b0932 0x2c2038c6930c96 0x2ac203dc33f07ce 0x22c43c640818a3e))) (q (q (w 0x30648588a48163 0x11e2064c2810871 0x22456440cd823e 0x35e00286fc81ab) (w 0x8a06dc1570045 0x4c6115812b812e 0x1442099c3e10809 0x8ac02241359266)) (q (w 0x20ac04186ff0e02 0x4de07183770672 0x1bfc09b88f50ddd 0x160c3118396826f) (w 0x2fc2b3822d044a 0x2941ea83d7056e 0x1bdc37486ef074a 0x38c28780050dea)))) (q (q (q (w 0x25c41541398dda 0x1c0416481390672 0xda42a140978046 0x219411682250c46) (w 0x16f41d280e30a1e 0x4e605283d512ae 0x25c1bb86ef074a 0x12e4380813701c6)) (q (w 0x1bd437f86f70dd2 0x1bb204bc2c9000a 0x4de37d86f70226 0x25c09b41418dde) (w 0x3ba09bc6ef0dfe 0x173412f8167034e 0x25b431f80490be2 0x15b418d83d307ea))) (q (q (w 0x38c37b86e90dda 0xce441581310106 0xce4415812b06ee 0x25c37d813706ee) (w 0x144204bc6f10dfe 0x26d2077c9d907ce 0x14441f4836b051a 0x1bfc47a80230176)) (q (w 0x15b2098c4ff012e 0x25c19c84ff01de 0x4d2077c1310dde 0x18c06980ad0172) (w 0x63a056c9b501ce 0x39c056806380c6 0x122c34b88f1136a 0x1bb404186ef074a))))) (q (q (q (q (w 0x25c37880ef06ee 0x29438040ad8dfe 0x1bdc37480ad07a6 0xe9407180050dea) (w 0x3bc1bb81410dde 0x1fda052c6ff0de2 0xe9405282750626 0x3bc1bb86ed0dde)) (q (w 0x1bfc04180e30de2 0x57c4c78a3e814b 0xe9400286f50dd2 0xa942c88700815b) (w 0x21e408484e5015a 0x17c448587f50f8e 0xc4c31f86350c6e 0x1bdc37482750c4a))) (q (q (w 0x1bb41d280050dea 0x4e438040ad8dfe 0x1437a83a50dd2 0x1bfc37686f70226) (w 0x2b637780e3015a 0x15b41c683e90a21 0x294056895d012e 0x1442052c6f1012f)) (q (w 0x2b61f180bb13f6 0x8a05cc2390045 0x76c04d40ef83e2 0x24e04980228137) (w 0x8a098c1ef0045 0x8cc011413583a6 0x4360868022826f 0x7fa088c1110045)))) (q (q (q (w 0x76c08a413983b6 0x5060f58022822b 0x8a0a4c23d0045 0x8ec0114157903a) (w 0x57642a802282b7 0x8a0b3c7350045 0x139c011417391a2 0x6360ed8a2c82eb)) (q (w 0x8a0c7cacd0045 0x26ac011417982f2 0x65e31d8022832b 0x8a039c0730045) (w 0x214c011419b8716 0xd3c27288a08047 0x7e00f801d033b 0x7263b380050ebd))) (q (q (w 0x150c3dc82f10aed 0x28dc2ec41d38a1e 0x75e416868883ab 0x22941278a9b110d) (w 0x2032080c1030202 0x218a081c11f034e 0xf5c4ab8885157e 0x88c50685650096)) (q (w 0x2244c48a911456 0x26f44d2404b901e 0x102420783d30612 0x37402241d98932) (w 0x19dc3f2847b03b2 0x20c11085cf08d2 0x92c3ec826506f6 0x1ddc0b187790782)))))) (q (q (q (w 0x1d0c2da40dd889e 0x170c2e58833105e 0x145429d82210f82 0x22428684db09ba) (w 0xd3c10882ac83b3 0x264c443801d06a2 0x1fd443c81891376 0x1a2c346811d0b9a)) (q (w 0x7643e781450d26 0x2a441e48a4702fe 0x1dc406e875b0112 0x113c0e687250d8e) (w 0x58c3bc824b0932 0x1db43bb854b0eda 0x75a00ec1630ef2 0x205c042804904ee))) (q (w 0x113c3ee8713110e 0xc6c33483d507ae 0x28341c140dd8932 0x197c12d8679097e) (w 0xf5c06e85e70c66 0x40c2848669035e 0x92c24c844f01c6 0x6ec1cd0636))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,378338656072671236),(2,2040039),(3,500914421643819640010615308132436888911916),(5,119860593524869),(6,572025879736524820),(8,119860593524871),(10,119860593524883),(11,9445872514449899380905),(13,34155733401252737667211269),(14,64682217331340772257636405),(15,102770058244427991660699653),(16,84634842762105703742160901),(17,990910679573217332),(20,13208337187766832341039),(21,136904298537032),(23,14228693133),(25,1044959372592316565),(27,7231862348606625349765),(28,314466089897955954946157699104),(30,1108007568621101203),(31,9335174032859749687512),(32,891803995416363143),(34,571990141581918228),(37,1416251145350903106198374723944894477822705696),(39,1153060609002692777),(48,215509513912335),(49,999896434793914503),(53,124826276857169123924820030),(54,963886876879233077),(56,130568674500338612504674366),(57,959370085729984564),(60,277316100032297702698772463620),(61,1126020867820282043),(62,7140250064340488503568605601071124),(63,2287662006658413101076),(64,557138912105542943020330319912),(69,77380587521266242058068052),(70,131956026753228),(71,131955690741894),(72,1121517267924459716),(73,10000310324),(75,9298280527665604337704),(76,77380107905922524700663953),(77,954845044417790005),(82,1135044006570106920),(86,609134509375722245164830433320),(88,314474553079777631738687881296),(89,594278926303732231058777817224),(90,1139542661952872654),(91,139103657795686),(92,12684992564),(93,135254628827351),(95,572025878327296032),(96,238048428597286),(97,16711491636),(98,1072094462028075529259024982048),(100,972895731307413637),(102,262474421304599456974683562005),(103,8228184702363708260488),(106,6896712543703496560642099014705184),(107,15503523880),(109,123709488275508),(110,314470926044064370817820540981),(118,8302034753247350726801),(119,846774597487591476),(120,563003285440004149),(121,136903762026568),(122,9445818460808271995045),(124,9445746396066469290144),(125,117108928127037),(126,175929444237329),(128,767561211662715545255395246117),(129,4685981958108323635232),(130,1315079681447624741),(131,1315075283132653572),(132,12544222866021097775177),(134,11342749748),(136,11611185204),(137,4612194983465907298377),(138,774711505958502453),(144,238050777481264),(148,122113314174719611466252329),(149,14295408692),(150,1950128466028879904),(152,11074183220),(153,75264524615085071064031439),(154,12550823988),(155,12685107252),(156,2031669),(157,732948758678933967724783665156),(160,12684927028),(161,886439425257561276350460485670),(162,38387896273771601955635238),(164,16980090932),(166,122113314269304002955354144),(169,1580821747216007212),(171,1153060609606778932),(172,12101532530700077006853),(173,1139514621251829812),(174,1139529467276443700),(175,218257957601289),(176,131951194325124),(177,572025879736934453),(178,102266259734690),(179,14429610036),(184,7637744768020833730696),(185,1139542110049198132),(186,139104395993140),(188,8560307161585163599924),(189,102762605791365006472323092),(193,1052357243690982083009507115055),(194,192969995468821),(195,128462463042712374295805999),(196,169330495365156),(197,462804790350056342200316459122524237955092),(198,1008859098793811989),(199,4361203381411245748106015319760948),(201,136903760969800),(202,1085495068713132084),(203,1139528917520515124),(204,7047444454062500708488),(205,132506654711860),(206,102770058244436240212721684),(213,508960090381336593),(214,15436669071),(216,114860497212371975625351241),(218,13577312605488242360361),(223,1085469776657268881),(228,14227914836),(233,7748194943147759593633509854953534),(234,63140865378314568892176613107690733589),(246,222656809418773),(249,140754468946125),(250,1860053722890649639),(258,170428396429350),(261,1878070867628875802),(271,1139534415615672526),(304,122609976647877),(307,3911092595229719101444),(308,1121514519011033236),(309,887298196832829572),(312,124804368744580),(317,6896328782291059806813551180922884),(321,116561924366468),(324,179227241070663),(329,13614165527149926465544),(330,1035947775090065607),(341,31435023117833409923285000),(345,61147003104704681136526135748672733228),(347,15053020595190753755202),(349,923326993851793540),(351,170428463538214),(352,932334193106534532),(353,15385147558008749203476),(354,986377388634980484),(360,15385147574503101579341),(368,314470925711982435748956061728),(371,1044959372659425413),(373,13577312602189103489072),(374,115465402853049207104331808),(378,14906410421715414122528),(400,7748766872050630666602952947908646),(406,77380587593332631518183569),(409,3481897),(426,479164097896708586432722261472236378857504),(429,21103786620225480697436294949458362421),(431,132506655056079),(437,122060287959238),(440,314474553079800153585719410768),(450,1531276106215890964),(456,572013783833526319),(469,1567320846489067604),(470,1108009218089877719),(493,38085074455495893286748226),(495,136904298914005),(501,5192893617573409693003521182269524),(504,12987079838376689000521),(517,9445818456959444811921),(535,812187197062890229990995558408),(536,13208422760010325221414),(542,175932665479228),(548,136903627808965),(549,1139535514053419196),(556,38387305919409498479935492),(569,4686036006804967202857),(570,14093884496543895789647),(571,170436315299878),(575,563012082002665504),(576,1639371844329504812),(581,436899746288926737),(582,9445872508950931685538),(585,3186971),(586,1135039063399170220),(590,111225344837137533896097839),(596,13503521126143398363185),(597,34154847844943360432537620),(603,596759340739570269703627743372),(616,77380144848956864553672879),(642,8892371094902989766861),(644,279807698175895001061283725344),(648,981897982156013608),(649,572025879401029680),(651,21103766337811040899765554716277588012),(661,14020966716625668907040),(664,1013429776952729726),(665,116561924366501),(674,38386863039906499495460884),(683,12987070831176427577376),(684,972894631594008597),(685,2793753),(688,3449113),(689,129659803073003585993244677),(690,27179630596),(691,15090697706924220629024),(692,999887088206897294),(694,136904097587413),(695,277330607474187983474303238160),(697,1769972931565568044),(698,15570935971),(700,3318029),(702,3547409),(703,13208337187768711561257),(707,279256164393451528),(709,3514649),(710,3547417),(713,3350811),(715,3252517),(718,8892253978219376681096),(719,32040334654437557904400453),(726,3547433),(727,124826092160020613624643610),(728,14499618272979467206722),(729,10920940906132697063462),(730,56494705102122083274512523221138948116),(731,1819512527466643500),(732,1842030525603495980),(733,14942340130748496445506),(734,11274805288),(736,208915598770235),(738,10920981438529343397926),(742,3547445),(743,1376309),(745,8892267488468502978696),(750,3318087),(751,3137895),(753,37480611392548597437677612),(754,80273342496875),(760,3547457),(761,3318111),(762,309519165997544756919897989124),(764,238048294379556),(769,3481929),(772,277331515939624790701357154348),(773,80273342496840),(774,14610298737421724516418),(775,954843394345042004),(776,1134987379439861884),(777,80273342496894),(779,12581147876616525348872),(785,314470321470415540720478142508),(786,12986944723789791436832),(789,1035947774888738918),(790,117657543164036),(798,1008886589873487968),(800,572019281996005417),(801,1121528813937500375),(802,3449191),(803,3481959),(810,1481734860644581396),(812,120411020501140),(818,3481969),(819,1080990362929848399),(820,38387453493361538668937248),(822,10920940888539839766533),(823,1139547609688105173),(824,136354073264332),(826,1139534415213011092),(827,9445854497302006997205),(828,1585329197751697481),(833,169330495414325),(835,9445872513350387859624),(842,3394583752916426981384),(846,257520848017045989605989679112),(847,9445746394417134674080),(851,77380144799408473029337248),(853,175930384195601),(855,1108003719926767687),(856,102762605791365006472347716),(857,1139547611097366716),(858,114859316620748507757060116),(859,131956831232041),(862,572024229797994543),(863,1333122119449780260),(864,9335137996365679403184),(870,1585320401322975249),(871,15384967400829514850324),(874,572019281995890755),(881,138555176222816),(883,40878142403238241188206586428999933984),(885,1720444883154198590),(892,33853944816841031409844268),(897,53171695977222787670108087562583580704),(901,1153060608667295932),(903,15089999660526044921902),(904,68010121075104611535298600),(905,210015244632123),(906,1139547609352544404),(907,4686035998008270110773),(908,1585335794821406800),(911,71783443841042024335067453281775517728),(913,15975348776831556067336),(917,16980336855),(919,3023129),(921,38387232159428960533610504),(924,37480722203628425615786028),(926,136349240836228),(929,13208377720165357969481),(930,38388006895683750760792096),(936,111225861386504544165945392),(945,37782769222598398914625544),(953,12101532530700077006889),(960,1441214007326769193),(966,14093884498193834369118),(972,1441220607819104301),(974,13577884560991651110985),(976,13577312605488242360365),(978,38085258972478975867715650),(985,1139548160517644349),(986,9335115471767049961634),(987,10367579129515149434912),(989,114860497212369227316109380),(990,169333179719700),(992,169330495422517),(993,3383607),(994,2547993),(995,3416445),(998,1153045214162190541),(999,14093884496544566927422),(1000,1153060609606951132),(1005,76472675441738631538278548),(1006,3383679),(1007,3137917),(1008,7674638256168252833927),(1009,124255820685381),(1013,8855473099851636269140),(1015,1724931989905735712),(1016,1391681012522254396),(1017,990910129816895621),(1018,3416405),(1019,29319845709414273399390228),(1020,3514721),(1021,1002765588071216758497387053122),(1022,508960090515554321),(1023,16980148387),(1024,34155991763781452042674184),(1025,3449173),(1027,210015244730462),(1028,3137857),(1029,571990141380640800),(1030,571984643688284192),(1031,4685909893919564873760),(1032,16712130686),(1033,3137905),(1034,1153060609002799292),(1035,262470492037476332793191841836),(1039,1139529467276443796),(1041,3416373),(1042,1153060609002676412),(1047,3514709),(1049,3383655),(1050,12987079838376621940768),(1051,9335137999664684212432),(1052,9335052421375286984858),(1053,9445872508952140120240),(1057,4685968442362444513312),(1059,38388006967746290587664416),(1060,9445746396616224137249),(1062,1720444885033402430),(1063,1445688469291941908),(1064,1153058409375523029),(1070,127558517137613),(1072,170432825540646),(1073,12987016787981436035104),(1077,102770058275970783923052564),(1079,136354408882380),(1080,9150693064829956669644),(1082,1783483730447679532),(1083,1720545490481061935),(1084,3449161),(1085,257520848090832965900827885576),(1086,175930383663136),(1089,4686022485557972975654),(1090,123314344747336099095494722),(1091,3911007013090755969028),(1096,208915598762076),(1102,208915598639163),(1104,1387155418031472676),(1105,1139548159443697837),(1107,139100905914530),(1109,1720444884831576111),(1114,68725651447861),(1115,170432825565222),(1117,77380440041898041254002900),(1118,36558131129543863999969552932295409672),(1122,999917878962151559),(1123,194067963543584),(1124,3579091739246321958944),(1129,1139548160517742780),(1130,2287666510258040471572),(1132,12987016787981905764384),(1133,1261054627659644933),(1134,990910129817288852),(1135,175934544527392),(1136,4612235516959716245536),(1137,12101532530700077023273),(1138,1711436586065731629),(1140,279808000370424893023302664236),(1141,34155733401264832295256072),(1143,9076798001593970188423),(1145,14093884491595489370191),(1146,68725986992181),(1147,26642759684),(1148,574472487149460182266731077652),(1149,1153060607929024727),(1150,1441221708136013856),(1152,108312969494662),(1153,12101532540045925842961),(1154,9076816018191838306482),(1155,1531305793096949828),(1157,3547447),(1158,131956831748201),(1159,61147003104704681136571173945312116802),(1160,1639371844329504829),(1161,10920940892388331790341),(1162,15976668337021141647380),(1163,1711498158918287452),(1170,314473646385412920766806753312),(1171,26105888772),(1172,118761684983879),(1173,227057674731558),(1174,2531609),(1175,1720444884026376251),(1176,154485544845344),(1179,4169401049959085973524),(1181,3579082725447983857672),(1182,1819512527466668073),(1183,119861130412236),(1184,31434358922440823179313160),(1185,1711471770773463132),(1188,175930249420817),(1189,153936526999569),(1190,7674638256168252850309),(1191,1153060609002537147),(1193,210015244755038),(1195,122408425186410819356295234),(1196,119688342092277903713206338),(1204,12987070831177568526368),(1206,3579091732647238598664),(1207,77380144848956865694212241),(1208,31435871618509110637756424),(1211,9335174030110970544343),(1212,307041169708493863709275947074),(1213,1720506464261365885),(1214,8892267488468502978700),(1215,6493974569610130817159),(1219,6896281737547621379734303440125972),(1220,3136225748696426758176),(1221,812187197062890231090842771524),(1223,170431214927919),(1224,1134986279256858705),(1225,11363577193310118625320),(1226,9445818447612454764713),(1227,1711436586065690677),(1228,111225344864159682557190192),(1230,1153060607593439420),(1231,9076834030941080535174),(1232,89469366052500625726685192),(1233,1008926177124515936),(1234,14093884491596093440062),(1235,172882219891467664331114629535527541915680),(1236,15237506058024617820198),(1239,132506990731428),(1241,1108004270019092678),(1243,67103352950438942177542276),(1246,14130714927699797540944),(1247,9335137998564702724284),(1249,169328817643540),(1252,8302034753247350751377),(1253,15680200877151237996552),(1255,1139543212446990500),(1259,3911115114327367557189),(1260,1108004270019068111),(1262,12544200348022356475909),(1264,111225344837124888237309997),(1271,3925101313739088702876491449669232917922283552),(1272,9076838537839242788999),(1273,210015244730478),(1278,14093884498193834369086),(1279,13577312605488242302993),(1280,1135039063399170237),(1282,116561924366485),(1283,13208364209916567142441),(1286,1842030525804879918),(1287,31435650307127519075442726),(1288,309517049676330112222436499502),(1289,175928370511920),(1290,1711436585126027349),(1293,1139540463332327612),(1294,136905372737751),(1297,222108462866476),(1301,1819512527668027438),(1303,1139543212446744740),(1304,1139543210030604452),(1305,6494042131851214160008),(1306,1139543211977121961),(1308,6896281735733863701920086604939330),(1309,14093884496544566591535),(1312,14020966716627682312237),(1313,74357830281905344559308966),(1315,1153060607593136290),(1316,3023169),(1321,1139547610023706840),(1326,2535563671855448907461402672087084),(1327,1842034377115516977),(1328,128452537793668148296753200),(1330,1153060607593504956),(1331,74357793388417197140197542),(1333,1117019159009239113),(1339,202864056565808),(1340,122113314206249756928679968),(1341,2576170584952838601561957374214188),(1342,8892407117650882560162),(1346,122113314269300151577575456),(1347,1441221702901375008),(1348,9335047913926496157736),(1350,11807303344999421444116),(1351,4169432575156477394961),(1352,572019278640160788),(1354,119861063303365),(1356,15090697706923750588424),(1359,16644177929),(1360,77380587593326034985533609),(1361,14906410425567597264928),(1362,1010191112170163810792387452994),(1365,136903627808863),(1368,8117549295912521187534),(1369,32038969451238373185609732),(1370,1585320401457250321),(1372,5679337159514763458467753305325600),(1374,14093884491595690663998),(1375,1589821251701178373),(1377,76473708756679523212951740),(1380,6896712543703496560642099014533140),(1384,68010194893611054184792209),(1385,1139547611097366589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596465 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4de09a813701dd 0x1ad20ebc2250e1d 0x15fa0ecc8230f8e 0x76e41981f909c6) (w 0x5ea0eec485137d 0x1fd443541e5850e 0xb4c24041e79046 0x7a61158529132e)) (q (w 0x7ae3b780050eed 0x884115870b0ef1 0x514323843083df 0x92c45b84990baa) (w 0x474125814483e3 0x7f6228849903f7 0x14220ffc24b134d 0x1272072c1b701ca))) (q (q (w 0x13440ad41b78346 0xc244e4415b8a6a 0x44407742078d2e 0x83618e8ab48223) (w 0xf9c1f48a891561 0x15b437e83770672 0xc6c334420f8dfa 0x8562b686fc8423)) (q (w 0x8541f083dd0101 0x25c37983770672 0x1a1a040c6fd041e 0x204378420f8a92) (w 0x13fc56880ac8103 0x1bb44ff86f10d2e 0x1bcc34786650932 0x1e3437e8521014a)))) (q (q (q (w 0x8561bc86f0815b 0x3a410a890d0159 0x108c37e80a50de6 0x151a056c5210972) (w 0x84210bc4990b7a 0x866376821181c6 0x6bc260816f04b1 0x86624c82188437)) (q (w 0x12e42a582150131 0x1bc437e86ab0d2e 0x1bfc10b86930be2 0x8643794099815a) (w 0x1bca04cc5bd0132 0x1bc404bca1d012e 0x26437d86fd041e 0x2b6044894a8133))) (q (q (w 0x32a04cc0990e01 0x1bd2049c05b0126 0x12fa04cc09901ae 0x3fc0ce4215861a) (w 0x22420c841b04e6 0x221407181fe833b 0x1bbc37486f70b72 0x29dc4cc41ff8102)) (q (w 0x113c0ff81af02de 0x6bc509416f8932 0x27cc26e8109102e 0x197c2f887f50fba) (w 0x5bc25f866b0cc2 0x1bbc37486f70b7a 0x1bd424c844f0102 0x38c31241098636))))) (q (q (q (q (w 0xf541eb810882df 0x13fc1bc83ac83ff 0x8762de806a8433 0x197c4ff80ed0d2d) (w 0xbbc10c8511043a 0x126422783d305d2 0x1c42076c3790dea 0x3ac1c0840715a2)) (q (w 0x18a437983d307b2 0x12fc34b816b0ae6 0xde437b89ff098e 0x88421e416b8de6) (w 0x14342a5853b0812 0x12644fe85430dfe 0x197c3ee866b0be2 0x5aa10ec3790b7a))) (q (q (w 0x3b410e89ff040e 0x7fc37986fd06f2 0x1264227809907a6 0x1442076c0d70dea) (w 0x272419583250432 0x1bf41bc89ff0d2e 0x113c497868f0cca 0x5ae12386f50932)) (q (w 0x19943fc816f121d 0x1484389868f0d22 0xf541eb86fd014a 0x1ba40b586f30636) (w 0x113c1e980810dde 0x14220b5c6f50932 0x113c12681a701c6 0x7fe37a816f8932)))) (q (q (q (w 0x69c4ff8207098d 0xf4c37e8379043a 0x1bcc37a8499089e 0x35c0b580ed03fe) (w 0x83c04b40998132 0x1bb404c86fb0dfa 0x26605286fc812f 0x25e37880970e01)) (q (w 0x332052c72f13fd 0x1e6406bc17b113a 0x1a2c2f887f50f8e 0x12644fe81450d26) (w 0x1bdc38085bd0a1e 0x1bd404086ef0dd2 0x287448686fb000a 0xe7437e80050de2))) (q (q (w 0xba41e486ff0dda 0x25c1e383b70a22 0x1bcc290809881db 0x5bc084409981da) (w 0x85c24c83d50e26 0x1f7437e80050dea 0x85a084c6ed0c66 0x18cc08487dd07ae)) (q (w 0x25c1ce86fb11b2 0x1437a87010dda 0x3b437986fd01c6 0x3b60a486b2812f) (w 0x1bfc2e786fd012e 0x3ba040c0810132 0x4040c44097920e 0x19c4002862a8133)))))) (q (q (q (q (q (w 0x42600088868203 0x20402a80530e79 0x1be0cf81b300de 0x126441987dd0641) (w 0x5be2ac852882d7 0x6263fa87c70f75 0x14e20ffc16b0b45 0x11942a4841b09de)) (q (w 0x85e0a48207890a 0x56a10ec12f0b9d 0x1194107821f0646 0x8743638485040e) (w 0x2844d04233825e 0x5ac2f385a310fa 0x1dbc3ba84510366 0x8d6097824b000a))) (q (q (w 0x3d441b894f14f9 0x874119832302b6 0x1b1c242820f043e 0x1409784650a92) (w 0x2b44b786a281eb 0x7bc3e085cb0b16 0x121451a875b0186 0x119407a80810056)) (q (w 0x87410b402b8a92 0xf3c0a086b281eb 0x4bc10e820f01ea 0x436086808081eb) (w 0x15243e880171541 0x5e1e780f50102 0x11ac2a484e91175 0x28c40a389948283)))) (q (q (q (w 0x51e2a482db05ae 0x51c02783bd127d 0xac2a481410fa2 0x5e00b80f50102) (w 0x28c2168a610b11 0x114402889370956 0x1dea015c0e30366 0x1dbc08e804f846a)) (q (w 0x3d60408017000a 0x3d20a0c9bd0a85 0x92c02540f58186 0x12e07181cd0206) (w 0x3d43b8872501b9 0x143b7877b0e92 0x1d2400e80170eea 0x5c3ba877b01ea))) (q (q (w 0x1e9200bc0050ede 0x6ac3fe839f0746 0x177c503401d81ca 0x39624c84510f1a) (w 0x208c3e3816f1385 0x40e234808081eb 0x51e1f483e71345 0x97c12381a90b71)) (q (w 0x56e5438a0d04b6 0x5be23e83a706e1 0xf620d5c7dd03a5 0x287439e41ef8562) (w 0x119439e420f82c2 0x18b210fc161042f 0x92c470420f841e 0x11ec37280e30a1e))))) (q (q (q (q (w 0x3ec107863d0836 0x11944e7861104d6 0xa0c0b082711202 0x9ac0b084650aea) (w 0x18443ff80fb8e7a 0x8ce1c88a2a841f 0x1ea107c013041d 0xfa4462407b8a3a)) (q (w 0x51e1f18146846b 0x1be211bc2b90a09 0x11440db423988da 0x63e07d818e836f) (w 0x76211dc46d0c11 0x21c00f41d98456 0x8f62358080803f 0x2020e0c1c10101))) (q (q (w 0x119c04041c38386 0x93e22e80808483 0x202128c4610101 0x6f404041c7838e) (w 0x6ee0dd8080837b 0x20202ac0550101 0x48c040405380a6 0x49609280808247)) (q (w 0x202093c1270101 0x43c040410b8216 0x30e0618080821f 0x452040c14b0101) (w 0x4bc1004115825e 0x15e09780568297 0x58424282170831 0x4be308827101f6)))) (q (q (q (w 0x1a12100c10d0839 0x8ac28785270bf2 0x11ec100812f0c26 0x9c420e80ff0832) (w 0x149210bc21f01f6 0x38c2f280c50d0a 0x9a2129c12f0a1e 0x184c129860f0262)) (q (w 0x4540c780510ec6 0x3fc305821708a6 0x10744d1847b02ee 0x1cf40808a1d0832) (w 0x4bc0b080fb04e2 0x87c16082c50576 0x10740bb8114825f 0x58439e84650832))) (q (q (w 0x1072098c27101f6 0x90409780f781ee 0x4c413880fb02c2 0x5de11580be8263) (w 0x63e06f89491509 0x584097846501ed 0x18b439e827101f6 0x3ee455856e81ef)) (q (w 0x4be12489311531 0x1e2a10bc24109a9 0x221210fc79b000a 0x94e1fb83f507ae) (w 0x70e0e181bd02c9 0x4ca132c84f1545 0x126c10a413386f2 0x1440d98970842b))))))) (q (q (q (q (q (q (w 0x43c173426b889e 0x392087c24f0826 0x15b41e9836f050a 0x362072c33909fe) (w 0x1aa0d6c36b035a 0x9b63ee89a51252 0xce44cf803b1365 0x4f201dc4ff000a)) (q (w 0x4f60d9845103fe 0x1e1c11080ff040d 0x7343de81df03c2 0x7fe18a873883c3) (w 0x6a449e8a23057d 0x9be029897e840f 0x93612684a51099 0x9c6228811d03e1))) (q (q (w 0x83e004800f041d 0x94612881251485 0x2c008801501ed 0x273c36085328017) (w 0x84c27781c30832 0x148410788150fa2 0x452008c241090a 0x4342104015806a)) (q (w 0x1a9c00540358482 0x3e61ba869f01f2 0x4560858489135d 0x42c02e81c102f9) (w 0x1244085841a8383 0x70e52f82b68217 0x2782107ca0d056d 0x165c328416982d2)))) (q (q (q (w 0x2dc3c94213820e 0x17c032808c84ef 0x232032c7e100ea 0x196032832b064a) (w 0x7a213ec4e10e85 0x1a400541e98426 0x2400780f68427 0x12440e040098026)) (q (w 0xe842918006801f 0x9cc27b8096800f 0xcc2009c4210836 0x1dc0b8817d05b2) (w 0x9cc0c4407780ba 0x14c020409788f6 0x592093c291024e 0x23a4159407780ee))) (q (q (w 0x5f61bf836c82e3 0x241205cc0b90221 0xd243b94111826a 0x62618d86790056) (w 0x4ea0e0c91313b9 0x19b4493809f0b2a 0x4ee11c8524813f 0xbd213fc0010ac9)) (q (w 0x1540b0428d840e 0x904040416180a6 0xba4005428f821a 0xa7e54a88dc853b) (w 0x39c2ce821300e9 0x84c193800a8427 0x27ca109c1c70b3a 0x273a153c47108de))))) (q (q (q (q (w 0x73c03f42ad9436 0xf5c24f821080ff 0x84636a872c839f 0xa2157c3d705c1) (w 0x163432280a30536 0xc2c349868d102e 0x188c33488430a8e 0x38c03f85450452)) (q (w 0x210c18781c28053 0x1fc2a2835b0cd2 0xa1c0af82aa8537 0x14240d381c310ea) (w 0x8a43d1879511d2 0x73418d88d500fe 0x288a155c00501c6 0x17c42e6827f151a))) (q (q (w 0xfd44b6863f0092 0x26a2158c0e30112 0x7de3e085c303ee 0x2a404d801904fd) (w 0x88451580cb018e 0x39c046805f03ee 0x2a3c3ca86ad0e56 0xf6c17782e905e2)) (q (w 0x1418d83470562 0x1e8c04482ab0492 0x17c413f8a7883ef 0xfd44b6863f0092) (w 0xaae07180890636 0x1bc018806700ed 0x2a405580f702c2 0x67c06580c704de)))) (q (q (q (w 0xbc4338850900be 0x39c15583db05d2 0x88400e86a90e56 0x2240e683ed11aa) (w 0x40fb879b01c6 0x241ce839f0746 0x23dc00c89b6803b 0x67c0d7826f10ea)) (q (w 0x6600482450492 0x28c515804904fd 0x19ac2f8858d04be 0x17c07380191332) (w 0xbc454786710d52 0xf6c177872b05d2 0x7412482b107a6 0x38c0fb879b06fe))) (q (q (w 0xd1c1f6839d0112 0xc6c00083a3073e 0x205c25085088033 0x204c153401d8386) (w 0x2a4400e40318f3a 0x38c00081cf00fe 0xe7c1d180890496 0x263a00cc0190062)) (q (w 0x28ac00ec5670f8a 0x1141eb8957110a 0xe7c04480e30052 0xa612581cd0746) (w 0x1e9c002878f0f56 0x6600080190f2e 0x23dc41187f5003d 0x205c53c812f0bd2)))))) (q (q (q (q (q (w 0x22142dd860d0386 0x22403f83a3073e 0x73407189890452 0x28c00f88f68063) (w 0x19842c685cd0fea 0x95443a84c70cd6 0x92407180890452 0x1e84159401f848a)) (q (w 0x7c3e085c90cca 0x1d6200fc2450492 0xf5c14d406f8032 0x2241d1839f0062) (w 0x1d3c018c24b01c6 0x64037800100ef 0x210c188856e80df 0x92c1eb86690722))) (q (q (w 0x6403787528197 0x209414e88168033 0x2a32037c2210452 0x84a097c5f10b9a) (w 0x26220d7c04301ce 0x73e1a380e315a6 0x8841118a6500dd 0x1be004848d02fe)) (q (w 0x73e0e6824b039d 0x252c05181af0d59 0x77c2e5872b0b16 0x1e8c04480e300de) (w 0x40e681cf0eb2 0x57c4b6406f8a92 0x205c43a89570616 0x73e11480e31456)))) (q (q (q (w 0x57c2c482891395 0x18344eb85670bee 0xe8c1cf88850b62 0x57c1eb803882bf) (w 0xe8c1cf8029039e 0x22403f81cd1312 0x302014c0e30496 0x151c42186930302)) (q (w 0xe612583d7094e 0x1cec3cd80290ea9 0xe7c1d1801900de 0x6403787af073a) (w 0x661ce839f0746 0x252c05181af0d51 0x3fc1208a2e8053 0x22436781e304e6))) (q (q (w 0xc2c129406f9046 0x18fc54688170b72 0x162c2c688230bde 0x91c39580290b0a) (w 0x306044873b0f36 0x1be12d806f0bd1 0x13431f81b90241 0xc2c2df896d07ea)) (q (w 0x28ac40b857312ae 0x30403f806f0452 0x22439d879b0972 0xc2c251866880df) (w 0x13cc29e40c187ae 0x228c24287b48243 0x5fc45386bd0a1a 0x16ec32684570012))))) (q (q (q (q (w 0xe7c3d7806f0072 0x12e439d879b0746 0x1be1ce801901c6 0x14f43da84ef0215) (w 0x57e00488a7090a 0x1d520d7c0890089 0x28340d7406f80de 0x1cec3cd82af110a)) (q (w 0x1ebc12587a70636 0x291a0e7c06f0eaa 0x73a0efc0090aaa 0xe740ef817f01c6) (w 0x2a037c06f07da 0x134c27784b110ba 0x12143e8872b09b2 0x11342a4848d037a))) (q (q (w 0x113c3ca41cf8012 0x7de00287ab0eb2 0x76442801d102d 0x1e3c3a986230196) (w 0x141d1839f0f2e 0x113c3c580308197 0x88c0658077000a 0x7340fb81af0452)) (q (w 0x6403781cf0002 0x1e200cc0e3073a 0x8a41118031810a 0x96c12e820d0052) (w 0x1a442f8858d0ff2 0xf5437583910d26 0x73412584b90702 0x1eca037c75501c6)))) (q (q (q (w 0x17c41b9825b09d2 0xa5435489030c0e 0x19c42588217064e 0x57c0de872b10de) (w 0xb241678241090a 0x1e44060806f12f2 0xce439d879b0a42 0x1ebc125875501c6)) (q (w 0x1be1ce80190ece 0x189c1fa8a0d118d 0xebc1eb830b0072 0xc201cc24b12f2) (w 0x83411482230302 0x1fe412d825d0052 0x1a4c34885f10b1a 0xf5428a86eb1106))) (q (q (w 0x1d5425c80e30702 0xdca014c24b039a 0x21bc33880318516 0xe416485010e56) (w 0x1e6c290806f0052 0x1ebc07183390e76 0x1be00c87670eaa 0x83411482230add)) (q (w 0x17c43fc825b04ba 0xf5437586930d22 0x2a7c18e88bc80ef 0xe203cc7550d52) (w 0xa92065c73b0f36 0x96c21485eb10f2 0xdca0e7c24b1016 0x2a7c0e787b309d2)))))))) (q (q (q (q (q (q (q (w 0x12c426a8327052a 0x1e440af8485037a 0x11343aa87af0672 0x1cac338886f039a) (w 0xa2c280837282bf 0x1cac437867102be 0xb3c18980e30672 0x1d9c03787550592)) (q (w 0x32a037c39d0032 0x1ebc3aa806f0052 0xa600c80e30a42 0x1cec3cd80dd0f21) (w 0xc4046406f8eaa 0xe4164886f0e56 0xce439d879b0a42 0x643b387af01c6))) (q (q (w 0x1bc28080290eaa 0xc63d780290f4e 0x9cc46e8127011d 0x21e40a685dd1316) (w 0x18fc31b87910be2 0x14541fa8079124a 0xc6c01882b507aa 0x38c3cd839d0eaa)) (q (w 0xa43d380190ece 0xd9c41c40318f5e 0x3dc1ae829f015e 0x111c1458291011e) (w 0x104c0ef8501024a 0xc42268a6b021e 0xce401487a70eaa 0x641f6839d0ece)))) (q (q (q (w 0x2c25883ea8053 0x1dc01c82c90e56 0x1dac3b080e30496 0x64c0bf81bd0002) (w 0x8f4285848d10a2 0x14841ce84b90a92 0x2401484ff0032 0x1c843b080dc8063)) (q (w 0x1dac3b281c90e8e 0xa433780190062 0x8f44bb4019873a 0x1c5c04284588053) (w 0x38c115824b008a 0x1ebc39d879b0063 0xe600c87ad074e 0xe74022c4490121))) (q (q (w 0x1bc1d2876a80df 0x7240b180798072 0xe403783a50eca 0x9943fd801e811b) (w 0x734227831b1312 0x2454335408f8112 0x14240d3817110ea 0x8a411188e9003e)) (q (w 0x1e7c39f8089011e 0x38c3ab844f0636 0xe7c3d480050f26 0x1bc04687690746) (w 0xc200fc0190072 0xe943908761074e 0xe41ce8079008a 0xf9c164800a80df))))) (q (q (q (q (w 0x30403b897907d2 0xf4c0e6824b0722 0x1e7c39f83470ada 0x1de07180050f26) (w 0x30403f82290039 0x2240e6824b035e 0x1dc3b4839f0746 0x1e7c39f84b901c6)) (q (w 0x1ec43ab80050f26 0x6401c801f00de 0x273c00a84188033 0x119424287d109de) (w 0x15242468155002b 0x6610e8018803b 0x7200ac5490029 0x2dc3be401d8012))) (q (q (w 0x2144321875c803f 0x762a4801d047a 0x1fac0da8a4902b5 0x1d1c3b5831f01be) (w 0xde42a5808b0d42 0x1d843b2875d08a2 0xe6002801f008a 0xde4037c103007d)) (q (w 0xe427f80450eba 0x14841d58627003a 0x1d7200ec019073a 0x1daa01cc045143a) (w 0x1140e4876502c6 0xe7400e86e30072 0x24b4056401d8032 0xcb411086a50f82)))) (q (q (q (w 0x12c441d4039904a 0x6f439580390016 0x12340aa8015047a 0x2874004874b0a92) (w 0x7c1388782802b 0xe61ce8015000a 0x1e22022c0a50159 0x88450d40398072)) (q (w 0x17343fa87c1033a 0x269424786930d16 0x9b203bc3d3028e 0x8fc00740798496) (w 0x3441218076801f 0x19c05981610152 0xfa424787b50376 0x1a9400780e7028e))) (q (q (w 0x1d2c2278499008a 0x4c203bc0090f06 0x1d402d82f30082 0x2a40b081990166) (w 0x6ec07380d301b2 0x15a404d404180ce 0x2c063806900b6 0x1ed40b2848f0156)) (q (w 0x39c02088a70fb6 0x1dc0f881170e56 0x113c02286a5001e 0xe41a381030e96) (w 0xe7400a87830932 0x1e240048005003e 0x23ea00ac019003a 0x5600a83790a96)))))) (q (q (q (q (q (w 0x170a00fc27903d1 0x1ef412580398356 0x1b8c0c687290efe 0x1e2437183a90742) (w 0x10600c801d002a 0x86400583290f99 0x1161bc81330a9e 0x1e5c12580390f81)) (q (w 0x1140b180010456 0x1e3c044800c8073 0x3602280050072 0x3f435682190a61) (w 0x101c3e088230bd2 0x8ac1f180e90f56 0x104006804506f2 0x5437183a10752))) (q (q (w 0x3600c839d003a 0x7742a680bd01f1 0x3409c40158cea 0x462a68010801b) (w 0x50200cc1bb1465 0x23bc07b401d8932 0xc2c3f784748073 0x11628089f08083)) (q (w 0xf62034c27902b1 0xcdc2cf4075850e 0x1fe3f889c280ef 0x22e1e683bb0015) (w 0x255c1f98abf11ed 0x29e2046c8750b6e 0x28c02485651446 0x16342f880e3025e)))) (q (q (q (w 0x83a047c6790c7e 0xfdc1f881810626 0x22dc375825b10fa 0x1f0c3ee85ef0c7e) (w 0x38c2c1858b0b1a 0xc4c1fb409b8496 0x23dc2f789590ff2 0x92c071825b1192)) (q (w 0x9e432a8068814b 0x2a6004816480d3 0x6fa055c0090581 0x5400840098012) (w 0x2d455840118792 0x5619c89d90176 0x5ea057c4f511dd 0x1fd412580c10112))) (q (q (w 0x23ca05ac3f70c6a 0xa9c1a68ac90e06 0x17c42c687f50fba 0x9d431f86350c66) (w 0xc6c10887f707ee 0x1d9406e8746816f 0x143af87210ec2 0x2da05ec13906ee)) (q (w 0x1405bc08901c6 0x1d3c025874c818f 0x31e00280c70e3a 0xada05ac0e30169) (w 0x92c04d8567101e 0x2d4189830b01c6 0x1cdc3cb87530197 0x3405e80c70f1e))))) (q (q (q (q (w 0x221a05ec139000a 0x1c2063c5cd0d06 0x47c063861f03ca 0x1ca412581f11522) (w 0xddc3ae80890efe 0xde4002877d089e 0x2a440c38a7a80e3 0x1f7434189f3039a)) (q (w 0x185430d890b0b9a 0xd4418a830d0c3e 0x1ca4038827900d2 0x126422780890efe) (w 0xddc3ae80050efa 0x2f43a5878306f2 0x1a609c8379001a 0x9d41a6827d01a9))) (q (q (w 0x1fdc2c687f51066 0xc6c31f86350c66 0x1dac33c808901c6 0x1e243d187ab0eb2) (w 0x1400680690f2a 0x1a609c837906ee 0x1af4113822f0119 0xa4a038c50f00fe)) (q (w 0x2360db81a30236 0x11c3fa85f50d61 0x205c0db808d0cc2 0x5bc1b883d707aa) (w 0x1c7403840478162 0x1c63a680890e9e 0x238a046c61706a1 0x1fd4301834d00ee)))) (q (q (q (w 0x14404685850b12 0x242c08e809880ef 0x1c84047408d8b9a 0x41c45040998ec2) (w 0x15940b484e50b32 0x1fd40f38665069a 0x18d431c82a10b9a 0x24ec13182790c7e)) (q (w 0x38c18d87f711b2 0x1dc14b857e8163 0xd3427087b70f2e 0x16142c187f51066) (w 0x1de02880a30d2a 0xce440f8083011d 0x143c5878f0e5a 0x2f6081850a811f))) (q (q (w 0x1d7c04780c78aa6 0x143c78795016e 0x262047c3ed09fe 0x4e427f800d002a) (w 0x1c5406e876a8133 0x92c00e40b78002 0x34623684710f46 0x34404c8083016d)) (q (w 0x1a4047831b089e 0x2c204cc00d0272 0x26600680990112 0x4e400ac4ff0029) (w 0x2c406587648163 0x2643d587370f2e 0x3409c8069011e 0x1a409c84ff018e))))))) (q (q (q (q (q (q (w 0x254064408f87da 0x18d455583f2812b 0x8d405540998586 0xf6130803d0157) (w 0x1d1a047c21d011d 0x1c7403480b10096 0x4e4002874d0e9e 0x31c025c08f0ea6)) (q (w 0xfb403484ff0eb2 0x1d62058c08f0272 0x1d32025c08f0096 0x1d5c3a9800501ca) (w 0x23434940b78eb2 0xc5c03883ef0f1a 0x3c4113822f008e 0x1c743ac80b70e8e))) (q (q (w 0x1435b874d0e9e 0x2c402587570ea6 0x1a409c800d011e 0x18544c98350808f) (w 0x113c0c680790b86 0x1df43c4875d039a 0x13fc0028103007e 0x1a4023800d002a)) (q (w 0x1bc3c140158272 0x1a409c801509fe 0x27403f4015808e 0xfe115850f02ee) (w 0x13fc05e83df0aa5 0x12e09c8069002a 0x1daa038c8b50ebd 0x140388163116a)))) (q (q (q (w 0x11c00a800d0dc6 0x1d92038c04b0272 0x1b8c0068071116a 0x12c09c8047002a) (w 0x140b1874c802b 0x13fc3ac806f0eae 0x4e400a874b0ea6 0x5610e804700d2)) (q (w 0x1e4a023c61f02f5 0x8ca025c795007e 0x15b4052856507a6 0x1e7c04d80a30092) (w 0x1a60e680e30f62 0x38c034822b0131 0x196401e8a9480d3 0x1a404182690192))) (q (q (w 0x12c000837709fe 0xfc3ab403d800a 0xfc371404b8eb2 0xa4025803d0f12) (w 0x1e4a014ca1d06ee 0x1d7c0bb81af15a6 0x161a01ec0050f2a 0x1dac12580a50092)) (q (w 0x12600080e30ec2 0x161431a882f00f9 0x1243e081e70b96 0x2943b5404981c6) (w 0x12404480850ec2 0x159c55240498002 0x26c05a880f0182 0x1da43d8879f0496))))) (q (q (q (q (w 0x1acc115800101c6 0x38c01e80490442 0x8840d7403d8052 0x1d1c47a87570d66) (w 0xa4071803d0eb2 0x137425189f2807b 0x1f74417834d02f6 0x1dfc0f085c30b96)) (q (w 0x6340028a1d0efa 0xf43c4874b0eba 0x3410e8a1d0052 0x7a006c0150272) (w 0x76436781e302da 0x5611588230f8e 0x7e12c88091099 0x4e400bc0170ef1))) (q (q (w 0x58c3bd4029801a 0x4e4002800d0ede 0x1b43b640298052 0x126006877a807b) (w 0xa6014800d0ee9 0x38c01883a702ed 0x1061eb80408063 0x1c943b88031002d)) (q (w 0x254a018c139001a 0x17a4345825b1092 0x92c01f80f5073a 0x153c1bd867709d6) (w 0x8f428780310eda 0x4e400b822b0052 0x343bd800d0eb6 0x25ec26b4031843a)))) (q (q (q (w 0x1a8c19781c70816 0xe742c2868b015a 0x12e428788b5002a 0xf42a7823d0112) (w 0x4e40068017068e 0x1d2402480310052 0x1d32006c21d001a 0x12dc2694015800a)) (q (w 0x5540e2848900ba 0x1ac28a80748053 0x12643ee824b13e6 0xf602280f68063) (w 0xfe02680e10145 0x2a403d82370015 0x104c08a82510116 0x1df2022c50106be))) (q (q (w 0x98401c404984ee 0xe619c8a950fe6 0x12e1d483a103a5 0xbc44c3404d8d26) (w 0x1a6006811080bb 0x14c147406b8152 0x14e00681bd0246 0x65c07784ed0071)) (q (w 0x1cc39583cf0256 0x98401e4039801a 0x30a01ec3390502 0xb8c048406d801a) (w 0x276413080cf0016 0x67c05d856d0076 0x1b9c50783091322 0x47419c875708a6)))))) (q (q (q (q (q (w 0x1e4c1bb84ff00da 0x1eb437180e3000a 0xe201dc7b10496 0x52401d800d021a) (w 0xe60a5800d0076 0x47440086af11d5 0x1be18d845500a2 0xce401c837702b9)) (q (w 0x1ddc01cc00d0076 0xec01c80168077 0xee3e181da8073 0x3dc1408055006d) (w 0x39c01480a900a6 0x4340958167026e 0x16da014c00d0482 0x16ec47e8a41049a))) (q (q (w 0xe9c2f887c70fba 0xf5430385ff0bfa 0x9443d89030d3a 0x2a7c18e803f0006) (w 0x41a380290d52 0x38c020824b0f36 0x1d5402287910a1e 0x27ba01bc00d0072)) (q (w 0x93437588fd1482 0x1f1c3ee85ef0c7e 0x16142c1858b0b1a 0x92c3cd8001006e) (w 0x1e4428780e30082 0xde01c8755008a 0x1bac12d85571421 0x6942b9806080a7)))) (q (q (q (w 0x21f447e89490042 0x27ca010c5f10afa 0x181c34982a5084a 0xfc00180250042) (w 0xa43548a9f063a 0x1043cd8001068e 0x1143c8850f01c6 0x3401b80390eaa)) (q (w 0x18fc12680528043 0x162c2c687dd0bde 0x9628780410b06 0x38c12585510042) (w 0x1d543cd80010a42 0x1e1401c80450f22 0x2a7c0e3828e8043 0x1eba014c00d0086))) (q (q (w 0x70a010c7a70042 0x11f41ea8693025a 0x74423892513fa 0x143c3cd8a6b0f22) (w 0x80200ec31b055e 0x74209824f007a 0xe4000824b02ce 0x1e1407187550042)) (q (w 0x1ddc06d87af001a 0xb3411d401d801a 0x81c2ab89568043 0x16ac3e1892b0ff2) (w 0x94051809f0b46 0x408e84530e66 0x3412580e300a2 0x760a5801c804b))))) (q (q (q (q (w 0x8c0b380ab0115 0x7ea01bc00d0672 0x143c229802508de 0xddc04a8036804b) (w 0x30c00e4037803a 0x13ac011403d801a 0x1db42a783c30a16 0x11943a4877b004a)) (q (w 0x74002876f0072 0x6c0014023801a 0x8c02740038056 0xdc3b7803d023a) (w 0x1dea00dc01d000a 0xdec3b6803d004a 0xdc3b7801b01e6 0x6e00e80050072))) (q (q (w 0x340ca84f70171 0x3bc2258a04803b 0x47417684a88047 0x24f410382090e26) (w 0x92c153887d04b6 0x5f2015c65b01c6 0x13a4247800b07d2 0x5240ab8ac3133a)) (q (w 0xde006801b0e56 0x38c43e81b30055 0xfdc1ea80208057 0x2ae2010c2ed07e6) (w 0x5241564039906a 0xe741d287ad090a 0x904086801b0ece 0x245c009403d801a)))) (q (q (q (w 0x4e00687f50f8e 0x21dc07d83190a2d 0x1a2c43e871913e6 0x4c2f485d10c6a) (w 0x8b43a2880f07ae 0x2fc1258221044a 0x34287810d01c6 0x9043cd801b0ece)) (q (w 0xf63d787a7007a 0x273c01a84f70045 0xf43d684850292 0x1e9c00d810d0482) (w 0x842924023801a 0x31431f86850d26 0x38c28780bf045a 0x227429581288043))) (q (q (w 0x2afc2f887c704fe 0xf6071863f0c6a 0x1f0c3ee85ef0055 0xe44ab85830b16) (w 0x38c1f983f10c4a 0x40a580228057 0x149448885288047 0xdc3d6403f8f8e)) (q (w 0xfb42aa839d074a 0xde00d87670eee 0x10620e80970835 0x64059805b0155) (w 0x80c0cf80a900ce 0x5a4511823104ba 0x3c07385e11546 0x10c15088f70aca))))))))) (q (q (q (q (q (q (q (w 0x122c49d83510d52 0xfb41bf84b90f36 0x1ddc0b387ad0636 0x6c0718767157e) (w 0x18d43fa863f0be2 0x1d5433c86390cca 0x7cc438400f801a 0x13e43d687770aaa)) (q (w 0x20c07784ed09e6 0x40a48037001e 0xfb4011837f0972 0x34086801b0f5a) (w 0x44c3aa400f8296 0x3c00d87670f36 0x6c076400f8046 0x30c0074019801a))) (q (q (w 0x174423b4023801a 0xcc006804101de 0x3b43b440378036 0x1d5a020c00d0036) (w 0x10e006801b01da 0x16ec2b387c5040d 0x11607183a3110a 0x1a5431f85ad013d)) (q (w 0x283c4eb80450056 0x1e7c08e84530182 0x38c40780510f26 0x14076800d0496) (w 0x10e00680430036 0x3400d80ed0f61 0x403680410086 0x1f7c1534041801e)))) (q (q (q (w 0x861d280211122 0x1d1c03680250ed5 0x1d62012c01b0392 0x10e012806d0042) (w 0x13e051855b0709 0x15c20e80af0015 0x174c4a6802f00be 0x2a4004806712fa)) (q (w 0x74073801b026e 0x1f1c0ea4009801a 0x3fc35f87630b4a 0x189422980510012) (w 0xf4c38c830b0612 0x38c1d2803d12d2 0xf6c1c0804f0106 0x1b34312830b0d5a))) (q (q (w 0x1dec01e871912d2 0xe9407187a30f2a 0x10c40880510042 0x14012806d0042) (w 0x200c0bd400988ca 0x22005c5290d02 0x2600780410002 0x15843fc86250071)) (q (w 0x7607185eb0bde 0x18fc2f1890b0409 0x11400e802b04b6 0x203c06081a10352) (w 0x144071824b1282 0x1adc3d5800d023a 0x143c7879700da 0x7600d87650ea6))))) (q (q (q (q (w 0x249c2d2864f007d 0xc2c1ed8387013e 0x21c38c89690c4a 0x8408e8077007a) (w 0x1e5c07180230d6e 0xe943a980050f1e 0x1d94000800f003a 0x26006801b0012)) (q (w 0x76125811d02d5 0x6cc0fe84df1019 0x2af41aa4021823a 0x17bc3ee85610ff2) (w 0x21f440785e70bd6 0x960d980e30496 0x340d980030e8d 0x1c8c278871e8007))) (q (q (w 0x9ac028806f0292 0x6cc3ac87b10636 0x204400680e30042 0x1adc00b80e30042) (w 0x8c25c800f000a 0x18fc0c4402b8012 0x9ac02887230c0e 0x9fa017c1b301c6)) (q (w 0x17442c2828d11b6 0x9ea01cc0e30bd2 0xe43fa8385010e 0x218c1fb830f07b6) (w 0xe9423f803d12d2 0xac0718021023a 0x1adc001802f0e9e 0x3c00280010046)))) (q (q (q (w 0xe00d80090972 0x1d7c03680250f29 0x400d8003043e 0xe004800f000a) (w 0x3ba004c00d02cd 0x3409a400f801a 0x9600681048047 0x5ca015c00d0291)) (q (w 0x340ba402f801a 0xf600681788073 0x24a01fc00d0335 0x341004041801a) (w 0x116006810c8087 0x27a01ac00d0069 0x1f1c44e400d801a 0x13e103893d0ba2))) (q (q (w 0x1e1201dc11d0075 0x1e9a029c77d000a 0x62a02ac78f000a 0x7e427281d1001a) (w 0x242c103825880af 0x75c0e986930be2 0x129425185bb056e 0xea41d0824b023a)) (q (w 0x1854520805680b7 0x15e2f3867b0b46 0x15c49589290075 0x128c252824b023a) (w 0x4a02fc50f03f6 0x14a435f822101fe 0x17442ea87c70666 0x17b4520813a80c3)))))) (q (q (q (q (q (w 0x169419987c705a2 0x1afc00688f880cf 0xa141b984f500ce 0x744495803b07a6) (w 0x184430805709ca 0x7ec25284a300b6 0x6c3ae800108a6 0x1df4036811d0efe)) (q (w 0x1e1c287824b000a 0x1e1423284ff0032 0xc3a580030f06 0xc3b680030f12) (w 0x287400887ac801b 0x1f1c5204011801a 0x9640e981b90d16 0xadc2df81d7031e))) (q (q (w 0x129425185b10b76 0x193a00cc50f0496 0x82c24080a70926 0xee3e382250b82) (w 0x9e402c80250ac5 0x221c2bc894b0b2e 0xec2db80cd10ea 0x1e6c08b8029023e)) (q (w 0x963aa801b0ece 0x10dc14382991471 0x21840a284e309ca 0x1f1c3228a41004a) (w 0x1a44485858d0fea 0x2134349868b0d1a 0x41d483a10032 0x1d9c3cd850f0006)))) (q (q (q (w 0x4412587550036 0x4a00cc00d143a 0x4e28787c71286 0x11ec50a81f50cf5) (w 0x9d44eb803504ce 0xa4154827304f2 0x45c213842d0856 0x1d5400d87670f36)) (q (w 0x8e42f981ee804b 0xa652085250b6e 0x20c04e88df001d 0xa4340880302f6) (w 0x9443081cb03a2 0x254c126884d0946 0x1d543cd850f0006 0x1d9c00985d10bfe))) (q (q (w 0x440068a1d0036 0x1a2c12580450482 0x443b380190026 0x287400d80450482) (w 0x12c0094019801a 0x642f385e90fba 0x1d9c12580030002 0x904008879b0036)) (q (w 0x1ebc0068a1d008a 0x402008c00d143a 0x26bc054848700d2 0xfc1af850104a2) (w 0x4402287910826 0x11a008c00d143a 0x6a402780c503da 0x4e028824b1282))))) (q (q (q (q (w 0x2c03382570b65 0x218404e84e503a2 0x254a005c50f0496 0x179c349889d0052) (w 0x17443e1890b0f8e 0x28740a580108033 0xe43bc4011801a 0x440368776804b)) (q (w 0x18400580128053 0x7ec25284a300b6 0x43b8874908a6 0x1d6c08e850f0006) (w 0x14232876f0036 0x4401280290eee 0x2e008877b001a 0x201c4f9808300b9))) (q (q (w 0x234c090850d001e 0xc00082c9091e 0x1e9a008c02b0792 0x62009c00b00da) (w 0x17c33384a500b6 0x294c3d4850f03f6 0x1adc1f187a706f2 0xc00084230026)) (q (w 0x2c3b28797001a 0x2c02a824b0036 0x2c3ba800b0f56 0x36001874a8017) (w 0x145410d82eb03fd 0x179c32f81b50982 0x7424c864103fa 0x14c22a81b30496)))) (q (q (q (w 0x36000800b001a 0x4e001806d0f09 0x1df2006c003001a 0x4c3c2800503fa) (w 0xc005800d0a1e 0xf640c285b4801b 0x1cac008867105d2 0x13744d2879b008a)) (q (w 0x1eb412587cf0a2a 0x2c00d87670f22 0x3403680010006 0x60c10d81528023) (w 0x242c41980310cca 0x187c30a861b0be2 0x1f3c4d284df0022 0x12643cd80030e26))) (q (q (w 0x2c3aa8a6b0f22 0x192008c06d0496 0x1040b080f700c6 0xf24015872b0012) (w 0x1aac35480eb07c6 0x1eb400886930be2 0x34036800b0972 0x82c2c980a68013)) (q (w 0x3640b82b7044a 0x85415184110fc5 0x21e418682870e86 0x1a3c332868d0c8a) (w 0x341d080d68023 0x199410d81b10022 0x47c2f887f50f8e 0x514349868b0d1e))))))) (q (q (q (q (q (w 0x1e6c000824b0f9e 0x1d9c005850f0932 0x1d5453580090036 0x1b4022800b0f22) (w 0x2a4011800e8013 0x4940358100801f 0x108c22084430516 0x49400740118a02)) (q (w 0x644040400f805e 0x42c008800f14ce 0xcc280806d0f5a 0x106c16e8283005a) (w 0x2c25c801b008a 0x24209824f0086 0xdc485804c801f 0x1d9c3cd824b10c2))) (q (q (w 0xf453381cb022e 0x148424a8a0102aa 0x106c02182dd001e 0x104c280824f0066) (w 0x6c022806d0012 0x2c25c80030002 0x84050813c8013 0xc024824b023a)) (q (w 0x2182007c0090016 0x92c08c8a3b09be 0x22008c7dd0f86 0x3e00780050296) (w 0x1d32009c30d0ea1 0x2c007850f03fa 0x143aa40198012 0x21c47b40198032)))) (q (q (q (w 0x23940d88875130e 0x10ba00ec7f50f8e 0x4240eb80270bf6 0x17fc3c08799027e) (w 0x127c00e85e90b4a 0x1f74008884d12a6 0x143c0fe81b30496 0x702008c05108aa)) (q (w 0x4c08c8ab314ba 0x185432f87990b8a 0x92c00885e70b46 0x254a008c4550366) (w 0x1f742d7800d0712 0x11f42f385e9093e 0x8942898781003e 0x440a7815103a2))) (q (q (w 0x87c12580030002 0x143c0fe801b0392 0x2400581b3001e 0x5c3bb40098032) (w 0x3e0368754801b 0x143c0fe80150ea9 0x2c004800f001a 0x3e0048776801b)) (q (w 0x11cc00b401180da 0x2c008800f03d6 0x1ebc004c00d0012 0xd32007c06d001b) (w 0x1e6404e8225000e 0x16943fa826b0f02 0x16b433583330bda 0x47422a81b30b66))))) (q (q (w 0xc0048788800f 0x1c12181ac8023 0x16cc2d188330286 0x294c07486e30eb2) (w 0x6c3b580030002 0x143ca8451023a 0x13fc1bc83e30366 0x24005800f001a)) (w 0x243bd40018022 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h114 h122 h127 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596465 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),Z2477,Z3654⟩,⟨(R Z455 u75 75),(R u114 Z1758 114),(R Z2776 u50 50),Z3876⟩,⟨Z894,(R u101 Z1998 101),(R u121 Z3039 121),(R Z4033 u127 127)⟩,⟨(R u21 Z1130 21),Z2276,Z3418,Z4136⟩⟩,⟨⟨(R u1 Z40 1),Z1500,(R (R u114 Z2593 114) u122 122),Z3735⟩,⟨(R u12 (R u11 Z570 11) 12),Z1834,Z2815,Z3907⟩,⟨(R Z959 u3 3),Z2031,Z3158,Z4081⟩,⟨(R u32 Z1187 32),Z2335,Z3506,Z4159⟩⟩,⟨⟨(R Z139 u75 75),(R Z1548 u96 96),Z2641,Z3784⟩,⟨(R u78 Z718 78),(R u101 Z1894 101),(R Z2881 u64 64),Z3995⟩,⟨(R u92 Z1017 92),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64),Z4100⟩,⟨Z1220,Z2367,Z3547,Z1220⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z1659,Z2680,Z3827⟩,⟨(R u12 Z795 12),(R u101 Z1939 101),(R u57 Z2926 57),Z4014⟩,⟨(R u85 Z1069 85),(R Z2168 u122 122),Z3322,Z4118⟩,⟨(R (R Z1312 u28 28) u58 58),Z2413,Z3601,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1456 21),Z2484,Z3661⟩,⟨(R u12 Z475 12),(R (R Z1791 u3 3) u43 43),(R u114 Z2792 114),Z3881⟩,⟨(R Z908 u50 50),Z2011,(R u92 Z3098 92),Z4039⟩,⟨(R u21 Z1143 21),(R u37 Z2291 37),Z3436,(R Z4140 u127 127)⟩⟩,⟨⟨Z61,(R u32 Z1511 32),Z2604,Z3752⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1842 u44 44),Z2829,(R Z3915 u60 60)⟩,⟨Z981,Z2051,(R (R Z3181 u58 58) u64 64),Z4085⟩,⟨(R u32 Z1193 32),Z2346,Z3512,Z4163⟩⟩,⟨⟨(R u12 Z156 12),(R u32 (R u27 Z1558 27) 32),Z2645,Z3791⟩,⟨(R u78 Z722 78),Z1905,(R Z2885 u64 64),Z3999⟩,⟨(R u92 Z1029 92),Z2135,Z3301,(R (R Z4104 u43 43) u100 100)⟩,⟨(R Z1230 u96 96),(R u78 Z2371 78),Z3568,(R Z1230 u96 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 (R u1 Z1678 1) 37),(R u114 Z2688 114),Z3831⟩,⟨(R u79 (R u78 Z807 78) 79),Z1958,(R u121 Z2935 121),Z4020⟩,⟨(R u21 Z1078 21),Z2217,Z3328,Z4122⟩,⟨(R u92 Z1317 92),(R u79 Z2426 79),Z3615,(R u92 Z1317 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1481 85),Z2488,Z3668⟩,⟨Z495,Z1811,(R u114 Z2797 114),Z3885⟩,⟨(R u114 Z927 114),Z2020,(R u57 Z3111 57),Z4044⟩,⟨(R u85 Z1159 85),(R u101 Z2310 101),Z3447,(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1525 u14 14),(R Z2616 u59 59),Z3757⟩,⟨(R u78 Z654 78),(R u37 Z1875 37),Z2842,Z3982⟩,⟨Z992,(R Z2058 u100 100),Z3198,Z4091⟩,⟨(R u32 Z1199 32),(R Z2355 u14 14),Z3519,(R Z4167 u127 127)⟩⟩,⟨⟨(R u12 Z161 12),(R u27 Z1571 27),Z2654,Z3813⟩,⟨(R u79 (R Z771 u75 75) 79),(R u37 Z1911 37),Z2906,Z4006⟩,⟨(R u21 Z1050 21),(R (R Z2143 u44 44) u58 58),(R (R Z3313 u96 96) u127 127),(R Z4109 u100 100)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u78 Z2375 78),Z3574,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3840⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),(R u121 Z2940 121),(R Z4024 u43 43)⟩,⟨(R u85 Z1103 85),(R Z2221 u75 75),Z3337,(R Z4127 u43 43)⟩,⟨(R Z1339 u122 122),(R (R Z2456 u44 44) u64 64),Z3619,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1488 85),(R (R u114 Z2588 114) u122 122),Z3710⟩,⟨Z505,Z1821,Z2811,Z3901⟩,⟨(R u27 Z941 27),Z2026,(R u121 Z3137 121),Z4048⟩,⟨(R u85 Z1169 85),(R u101 Z2322 101),Z3495,Z4155⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1543 78),Z2630,Z3761⟩,⟨(R u78 Z702 78),(R u101 Z1889 101),Z2859,Z3991⟩,⟨(R Z1011 u28 28),(R u121 Z2093 121),(R Z3206 u122 122),Z4096⟩,⟨Z1205,Z2361,Z3525,Z1205⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2674 114),Z3823⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1934 101),Z2911,Z4010⟩,⟨(R u85 Z1064 85),Z2154,Z3318,(R (R Z4113 u100 100) u127 127)⟩,⟨(R Z1282 u91 91),(R (R Z2404 u15 15) u43 43),Z3579,(R Z1282 u91 91)⟩⟩,⟨⟨(R u65 Z437 65),Z1727,(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),(R u121 Z2944 121),Z4029⟩,⟨(R u85 Z1111 85),Z2255,Z3378,(R Z4131 u43 43)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2462,Z3649,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z1447,Z2479,Z3656⟩,⟨Z459,(R Z1760 u100 100),(R Z2778 u50 50),Z3878⟩,⟨Z897,(R u101 Z1999 101),(R u92 Z3085 92),Z4036⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3432,Z4137⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1501 32),Z2594,Z3742⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R Z1839 u44 44),Z2823,(R Z3908 u43 43)⟩,⟨Z968,Z2045,Z3178,Z4082⟩,⟨Z1189,Z2340,Z3508,(R Z4160 u127 127)⟩⟩,⟨⟨Z141,Z1553,Z2642,Z3786⟩,⟨(R u78 Z719 78),(R u101 Z1895 101),Z2882,Z3996⟩,⟨(R u92 Z1020 92),(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64),(R Z4101 u127 127)⟩,⟨Z1221,(R u78 Z2368 78),Z3563,Z1221⟩⟩,⟨⟨(R u79 Z331 79),(R u37 (R u1 Z1666 1) 37),Z2682,Z3828⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1940 101),(R u57 Z2927 57),(R Z4015 u127 127)⟩,⟨(R u85 Z1073 85),(R Z2169 u122 122),Z3323,Z4119⟩,⟨(R (R Z1314 u28 28) u58 58),(R u79 Z2415 79),Z3602,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1470,Z2485,Z3663⟩,⟨(R (R Z484 u9 9) u14 14),Z1808,Z2793,Z3882⟩,⟨(R u114 Z922 114),Z2016,(R Z3099 u122 122),(R Z4040 u43 43)⟩,⟨Z1154,Z2299,Z3437,Z4148⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1513 32),Z2607,Z3754⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1843 u44 44),Z2832,Z3916⟩,⟨(R Z983 u91 91),Z2052,(R (R Z3184 u58 58) u64 64),Z4086⟩,⟨Z1195,(R Z2352 u14 14),Z3514,(R Z4164 u127 127)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 (R u27 Z1560 27) 32),Z2646,Z3792⟩,⟨(R u78 Z723 78),(R u37 Z1907 37),Z2887,Z4000⟩,⟨Z1038,(R (R Z2138 u44 44) u58 58),Z3302,(R Z4105 u100 100)⟩,⟨Z1235,Z2372,Z3569,Z1235⟩⟩,⟨⟨Z375,(R u101 (R u65 Z1692 65) 101),Z2691,Z3832⟩,⟨(R u79 Z812 79),(R u37 Z1960 37),(R u121 Z2937 121),Z4021⟩,⟨(R u21 Z1080 21),(R Z2218 u75 75),Z3331,(R Z4123 u127 127)⟩,⟨(R u92 Z1325 92),(R Z2429 u127 127),Z3616,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1482 85),(R u121 (R u114 Z2516 114) 121),Z3670⟩,⟨(R u78 Z502 78),(R Z1813 u100 100),Z2799,Z3886⟩,⟨(R u114 Z929 114),Z2022,(R u57 Z3112 57),Z4045⟩,⟨(R u85 Z1166 85),(R u101 Z2313 101),Z3449,Z4152⟩⟩,⟨⟨(R u65 Z70 65),(R u78 Z1532 78),(R Z2618 u59 59),Z3758⟩,⟨(R u79 Z657 79),(R u37 Z1878 37),Z2851,Z3983⟩,⟨Z995,(R Z2059 u100 100),Z3199,Z4092⟩,⟨(R u32 Z1200 32),Z2356,Z3521,(R u32 Z1200 32)⟩⟩,⟨⟨Z173,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2657,Z3816⟩,⟨(R u79 (R Z772 u75 75) 79),(R u37 Z1913 37),Z2907,Z4007⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2145,(R (R Z3314 u96 96) u127 127),(R Z4110 u100 100)⟩,⟨(R u121 Z1268 121),Z2382,Z3575,(R u121 Z1268 121)⟩⟩,⟨⟨Z403,Z1712,(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),(R u121 Z2941 121),Z4025⟩,⟨(R u85 Z1106 85),(R Z2222 u75 75),Z3338,(R Z4128 u43 43)⟩,⟨(R u27 (R u11 Z1353 11) 27),(R (R Z2458 u44 44) u64 64),Z3620,(R u27 (R u11 Z1353 11) 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1490 85),(R (R u114 Z2589 114) u122 122),Z3712⟩,⟨(R Z509 u76 76),Z1825,Z2812,Z3904⟩,⟨Z943,Z2028,(R u121 Z3138 121),(R Z4049 u127 127)⟩,⟨(R u85 Z1170 85),Z2325,Z3500,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),Z1544,Z2633,Z3762⟩,⟨(R u78 Z706 78),(R u101 Z1890 101),Z2863,Z3992⟩,⟨(R Z1013 u28 28),(R u121 Z2096 121),(R Z3207 u122 122),(R Z4097 u60 60)⟩,⟨Z1214,(R u78 Z2362 78),Z3540,Z1214⟩⟩,⟨⟨(R u78 Z284 78),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u114 Z2675 114),Z3824⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z1936 101),(R u57 Z2923 57),(R Z4011 u60 60)⟩,⟨(R u85 Z1065 85),(R Z2164 u122 122),Z3319,(R Z4114 u43 43)⟩,⟨Z1288,(R (R Z2408 u15 15) u43 43),Z3589,Z1288⟩⟩,⟨⟨(R u65 Z440 65),(R Z1735 u50 50),Z2753,Z3873⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122),Z4030⟩,⟨(R u85 Z1112 85),Z2261,Z3384,(R (R Z4132 u43 43) u127 127)⟩,⟨(R u92 Z1435 92),Z2468,Z3651,(R u92 Z1435 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1449 21),Z2482,Z3658⟩,⟨(R u12 Z473 12),Z1765,(R u114 Z2790 114),Z3879⟩,⟨(R Z905 u50 50),(R u101 Z2000 101),(R u92 Z3096 92),Z4037⟩,⟨(R u21 Z1133 21),(R u37 Z2287 37),Z3433,(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1504 32),Z2600,Z3746⟩,⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),(R Z1840 u44 44),Z2824,Z3909⟩,⟨Z969,Z2046,(R (R Z3179 u58 58) u64 64),(R Z4083 u43 43)⟩,⟨(R u32 Z1190 32),Z2341,Z3509,(R Z4161 u127 127)⟩⟩,⟨⟨(R u12 Z152 12),(R u32 (R u27 Z1554 27) 32),Z2643,Z3787⟩,⟨(R u78 Z720 78),(R u101 Z1898 101),(R Z2883 u64 64),(R Z3997 u43 43)⟩,⟨(R u92 Z1023 92),Z2112,(R (R Z3234 u59 59) u64 64),(R Z4102 u127 127)⟩,⟨Z1224,Z2369,Z3564,Z1224⟩⟩,⟨⟨Z333,(R u37 (R u1 Z1672 1) 37),(R u114 Z2684 114),Z3829⟩,⟨(R u32 Z797 32),(R u101 Z1941 101),(R u57 Z2928 57),(R Z4016 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2198,Z3325,Z4120⟩,⟨(R u92 Z1315 92),(R u79 Z2417 79),Z3613,(R u92 Z1315 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),Z2486,Z3665⟩,⟨(R u78 Z491 78),Z1809,Z2794,Z3883⟩,⟨(R u114 Z924 114),Z2017,Z3105,Z4041⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3439,Z4149⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1515 32),Z2613,Z3755⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1844 u44 44),Z2838,(R Z3917 u127 127)⟩,⟨(R Z988 u91 91),Z2053,Z3186,Z4089⟩,⟨(R u32 Z1196 32),(R Z2353 u14 14),Z3515,(R Z4165 u60 60)⟩⟩,⟨⟨(R u12 Z159 12),(R u32 Z1562 32),Z2647,Z3799⟩,⟨(R u79 Z754 79),(R u37 Z1908 37),Z2889,Z4003⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),Z3304,(R Z4107 u100 100)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u78 Z2373 78),Z3570,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z383,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨(R u78 Z818 78),(R u37 Z1961 37),(R u121 Z2938 121),(R Z4022 u100 100)⟩,⟨(R u21 Z1083 21),(R Z2219 u75 75),Z3333,(R Z4124 u43 43)⟩,⟨(R u92 Z1326 92),Z2435,Z3617,(R u92 Z1326 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1484 85),(R u114 Z2579 114),Z3707⟩,⟨(R u78 Z503 78),(R Z1814 u100 100),Z2803,Z3899⟩,⟨Z930,Z2023,(R u57 Z3117 57),Z4046⟩,⟨(R u85 Z1167 85),(R u101 Z2316 101),Z3488,(R Z4153 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,(R Z2619 u59 59),Z3759⟩,⟨(R u78 Z698 78),(R u37 Z1879 37),(R Z2856 u127 127),Z3984⟩,⟨Z1001,Z2064,Z3200,Z4093⟩,⟨Z1201,Z2358,Z3522,Z1201⟩⟩,⟨⟨Z179,(R u32 Z1608 32),Z2666,Z3817⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1932 101),Z2908,Z4008⟩,⟨(R u85 Z1060 85),Z2148,(R (R Z3315 u96 96) u127 127),(R (R Z4111 u60 60) u100 100)⟩,⟨(R u121 Z1271 121),Z2385,Z3577,(R u121 Z1271 121)⟩⟩,⟨⟨Z404,Z1723,(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),(R u121 Z2942 121),Z4027⟩,⟨(R u85 Z1107 85),Z2250,Z3339,(R Z4129 u43 43)⟩,⟨(R u27 (R u11 Z1355 11) 27),(R (R Z2460 u44 44) u64 64),Z3632,(R u27 (R u11 Z1355 11) 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1493 85),(R (R u114 Z2591 114) u122 122),Z3713⟩,⟨(R u12 (R u11 Z566 11) 12),Z1830,Z2813,Z3905⟩,⟨(R u27 Z945 27),Z2029,(R u121 Z3150 121),(R Z4079 u100 100)⟩,⟨(R u85 Z1171 85),Z2329,Z3501,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),(R u78 Z1545 78),Z2636,Z3763⟩,⟨(R u78 Z709 78),(R u101 Z1891 101),Z2866,(R Z3993 u100 100)⟩,⟨(R Z1014 u28 28),(R u121 Z2100 121),(R Z3209 u122 122),(R Z4098 u60 60)⟩,⟨Z1215,(R u78 Z2365 78),Z3545,Z1215⟩⟩,⟨⟨(R u78 Z287 78),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u114 Z2677 114),Z3825⟩,⟨Z777,(R u101 Z1937 101),(R u57 Z2924 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1066 85),(R Z2166 u122 122),Z3320,Z4115⟩,⟨(R (R Z1310 u28 28) u58 58),Z2409,Z3591,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z449 65),(R u114 Z1755 114),Z2767,Z3874⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),(R u121 Z3027 121),(R Z4031 u60 60)⟩,⟨Z1128,(R (R Z2271 u76 76) u100 100),Z3399,Z4134⟩,⟨(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),Z2472,Z3652,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1452 21),Z2483,Z3660⟩,⟨(R u12 Z474 12),Z1771,(R u114 Z2791 114),Z3880⟩,⟨(R Z906 u50 50),Z2009,(R u92 Z3097 92),(R Z4038 u100 100)⟩,⟨(R u21 Z1141 21),(R u37 Z2290 37),Z3434,Z4139⟩⟩,⟨⟨(R u1 Z45 1),Z1507,Z2601,Z3749⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),Z1841,Z2826,Z3914⟩,⟨Z972,Z2047,(R (R Z3180 u58 58) u64 64),(R Z4084 u43 43)⟩,⟨(R u32 Z1191 32),Z2343,Z3510,(R Z4162 u60 60)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1557 32),Z2644,Z3789⟩,⟨(R u78 Z721 78),(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64),(R Z3998 u43 43)⟩,⟨(R u92 Z1026 92),Z2117,(R (R Z3236 u59 59) u64 64),(R Z4103 u100 100)⟩,⟨Z1227,(R u78 Z2370 78),Z3566,Z1227⟩⟩,⟨⟨(R u79 Z334 79),(R u37 (R u1 Z1677 1) 37),(R u114 Z2686 114),Z3830⟩,⟨(R u79 (R u78 Z805 78) 79),Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩,⟨(R u21 Z1077 21),Z2201,Z3327,(R Z4121 u60 60)⟩,⟨(R u92 Z1316 92),(R u79 Z2421 79),Z3614,(R u92 Z1316 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1478 85),Z2487,Z3666⟩,⟨(R u78 Z492 78),Z1810,(R u114 Z2796 114),Z3884⟩,⟨(R u114 Z925 114),Z2019,(R u57 Z3106 57),Z4043⟩,⟨(R u85 Z1157 85),(R u101 Z2307 101),Z3441,Z4150⟩⟩,⟨⟨(R u65 Z68 65),Z1518,(R Z2615 u59 59),Z3756⟩,⟨(R u78 Z651 78),(R u37 Z1873 37),Z2839,Z3981⟩,⟨Z989,Z2057,Z3192,Z4090⟩,⟨(R u32 Z1197 32),(R Z2354 u14 14),Z3517,(R (R Z4166 u60 60) u127 127)⟩⟩,⟨⟨Z160,(R u27 Z1566 27),Z2653,Z3810⟩,⟨(R u79 Z759 79),(R u37 Z1910 37),Z2899,Z4004⟩,⟨(R u21 Z1046 21),(R (R Z2141 u44 44) u58 58),Z3307,(R Z4108 u100 100)⟩,⟨(R u57 Z1242 57),(R u78 Z2374 78),Z3572,(R u57 Z1242 57)⟩⟩,⟨⟨Z400,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1969 37),(R u121 Z2939 121),Z4023⟩,⟨(R u21 Z1085 21),(R Z2220 u75 75),Z3336,(R Z4126 u43 43)⟩,⟨(R u92 Z1328 92),Z2444,Z3618,(R u92 Z1328 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1487 85),(R u114 Z2586 114),Z3708⟩,⟨(R u78 Z504 78),Z1819,Z2806,Z3900⟩,⟨Z936,Z2025,(R u57 Z3118 57),(R Z4047 u60 60)⟩,⟨(R u85 Z1168 85),(R u101 Z2320 101),Z3491,Z4154⟩⟩,⟨⟨Z87,(R u78 Z1536 78),(R Z2620 u59 59),Z3760⟩,⟨(R u78 Z701 78),(R u37 (R Z1888 u5 5) 37),(R Z2858 u127 127),Z3989⟩,⟨(R Z1010 u28 28),(R u57 Z2070 57),(R Z3205 u122 122),Z4095⟩,⟨(R u32 Z1202 32),(R u78 Z2359 78),Z3524,(R u32 Z1202 32)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1620 32),(R (R Z2669 u50 50) u60 60),Z3820⟩,⟨(R u79 Z774 79),(R u101 Z1933 101),Z2910,Z4009⟩,⟨(R u85 Z1061 85),Z2152,Z3317,(R Z4112 u100 100)⟩,⟨(R u121 Z1280 121),Z2390,Z3578,(R u121 Z1280 121)⟩⟩,⟨⟨Z405,Z1725,(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),(R u121 Z2943 121),Z4028⟩,⟨(R u85 Z1109 85),Z2252,Z3341,(R (R Z4130 u43 43) u60 60)⟩,⟨(R u27 (R u11 Z1358 11) 27),(R (R Z2461 u44 44) u64 64),Z3644,(R u27 (R u11 Z1358 11) 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1496,(R (R u114 Z2592 114) u122 122),Z3715⟩,⟨(R u12 (R u11 Z567 11) 12),Z1831,Z2814,(R Z3906 u100 100)⟩,⟨(R u27 Z954 27),Z2030,(R Z3155 u127 127),(R Z4080 u100 100)⟩,⟨Z1182,Z2330,Z3505,Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1546 78),Z2639,Z3764⟩,⟨(R u78 Z712 78),(R u101 Z1892 101),(R Z2880 u64 64),(R Z3994 u100 100)⟩,⟨(R Z1015 u28 28),(R u121 Z2102 121),(R Z3210 u122 122),Z4099⟩,⟨Z1218,Z2366,Z3546,Z1218⟩⟩,⟨⟨(R u78 Z288 78),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2678,Z3826⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1938 101),(R u57 Z2925 57),Z4013⟩,⟨(R u85 Z1068 85),(R Z2167 u122 122),Z3321,Z4117⟩,⟨(R (R Z1311 u28 28) u58 58),(R u79 Z2412 79),Z3598,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R u114 Z1757 114),Z2768,Z3875⟩,⟨Z883,(R u101 Z1997 101),(R u121 Z3028 121),Z4032⟩,⟨Z1129,(R (R Z2275 u76 76) u100 100),Z3417,Z4135⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2474,Z3653,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
