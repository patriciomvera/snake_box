import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (lf 548871) (lf 106115557073053) (lf 15101321437) (lf 13087506460)) (node (lf 990895282853224588) (lf 13758931077) (lf 1135037413930401964) (lf 136352327729216)) (node (lf 1925293) (lf 6510223439) (lf 16846119099) (lf 139654620758136)) (node (lf 12148170899) (lf 53332555817045) (lf 3211559) (lf 12148170899))) (node (node (lf 319495) (lf 8523358271) (lf 129757942939812) (lf 1597603)) (node (lf 29140078370853) (lf 7896134315035445444742) (lf 7449976913) (lf 16643981379)) (node (lf 12685025453) (lf 5839151123) (lf 1153060609606779068) (lf 12685025453)) (node (lf 409638) (lf 105181121517887267174711324) (lf 3342661) (lf 409638))) (node (node (lf 3288473615) (lf 4362584112) (lf 1908841) (lf 13423149096)) (node (lf 56627600613383) (lf 1925327) (lf 2023651) (lf 123159530176596)) (node (lf 11879702695) (lf 6308946002) (lf 9408965512754617893054) (lf 11879702695)) (node (lf 12685107355) (lf 8265136760400524181660) (lf 3277149) (lf 12685107355))) (node (node (lf 5704687645) (lf 9445602263833815416992) (lf 893035) (lf 123157382692916)) (node (lf 101716705222823) (lf 15906611405) (lf 2039929) (lf 15772418144)) (node (lf 4362477609) (lf 16711950537) (lf 3187075) (lf 4362477609)) (node (lf 68723839311901) (lf 8523604055) (lf 10939924496) (lf 68723839311901)))) (node (node (node (lf 1335429) (lf 139100905971885) (lf 17248821409) (lf 123155772080156)) (node (lf 123705863938193) (lf 56630687948871) (lf 7449927727) (lf 1638595)) (node (lf 1532067) (lf 12396644407632502292496) (lf 68726792364093) (lf 1532067)) (node (lf 4094074917) (lf 53332555767885) (lf 3244331) (lf 4094074917))) (node (node (lf 13356032135) (lf 516143) (lf 495453140528414790) (lf 14362632278)) (node (lf 11611218085) (lf 15638012101) (lf 60480388137040) (lf 17046683715)) (node (lf 15906349229) (lf 14698602707) (lf 69827243532351) (lf 15906349229)) (node (lf 136901614280873) (lf 121510733455517) (lf 3342663) (lf 136901614280873))) (node (node (lf 936845490254913676) (lf 141300197744829) (lf 8121032745) (lf 126455112319016)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 2056403) (lf 136353669906516)) (node (lf 11745419407) (lf 14430134471) (lf 141304358969569) (lf 11745419407)) (node (lf 16845856923) (lf 6510338139) (lf 3309933) (lf 16845856923))) (node (node (lf 102814874558611) (lf 680003) (lf 1941739) (lf 136351522422836)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 2056315) (lf 15435915366)) (node (lf 106114751783081) (lf 136354475966664) (lf 3260675) (lf 106114751783081)) (node (lf 95509714830349899919687708) (lf 140202833862871) (lf 13422952464) (lf 95509714830349899919687708)))) (node (node (node (lf 1597575) (lf 1564735) (lf 1892579) (lf 136349911810076)) (node (lf 319523) (lf 118211393167559) (lf 110621361574202983892762670) (lf 14362894422)) (node (lf 3288703013) (lf 114912724066449) (lf 68726725247036) (lf 3288703013)) (node (lf 846777897163571364) (lf 53332555702301) (lf 3326257) (lf 846777897163571364))) (node (node (lf 145138219352070) (lf 140200686117051) (lf 127008828350631) (lf 1925283)) (node (lf 12148121765) (lf 876623) (lf 1007715) (lf 15034024032)) (node (lf 4228259887) (lf 1744981) (lf 69827176415294) (lf 4228259887)) (node (lf 136351858458792) (lf 139103322218701) (lf 3260747) (lf 136351858458792))) (node (node (lf 14161240211) (lf 141300197728441) (lf 136904835915945) (lf 138549740404776)) (node (lf 127005338427527) (lf 7315497029) (lf 1728691) (lf 126458199326806)) (node (lf 35737416622121) (lf 14430150857) (lf 141304224751809) (lf 35737416622121)) (node (lf 68723839311931) (lf 69825498701903) (lf 3285391) (lf 68723839311931))) (node (node (lf 119859250954395) (lf 1728707) (lf 1941613) (lf 13087801408)) (node (lf 1044936280432255140) (lf 7449731143) (lf 8523833435) (lf 139653412798566)) (node (lf 106114751766673) (lf 8255168603) (lf 3178761) (lf 106114751766673)) (node (lf 106115557187741) (lf 1008928926708973774) (lf 15771762704) (lf 106115557187741)))) (node (node (node (lf 11074117765) (lf 4362592303) (lf 129757943185604) (lf 12080930868)) (node (lf 1368227) (lf 118210990497927) (lf 140203773255855) (lf 15436636262)) (node (lf 7315234853) (lf 5839167571) (lf 141304224653533) (lf 7315234853)) (node (lf 103366442524836) (lf 68725718556701) (lf 3350935) (lf 103366442524836))) (node (node (lf 95118293049477) (lf 1581121) (lf 8781695141208057757862) (lf 98967321215016)) (node (lf 3154452519) (lf 1794253) (lf 811059) (lf 16644636792)) (node (lf 7449468967) (lf 120960574963908) (lf 9445881521099734106302) (lf 7449468967)) (node (lf 4094124083) (lf 121510330736797) (lf 3211601) (lf 4094124083))) (node (node (lf 5704687635) (lf 9445602264933595545776) (lf 15638012073) (lf 13087703092)) (node (lf 26940786663461) (lf 15906513101) (lf 16712130775) (lf 138552827412566)) (node (lf 35737416605737) (lf 16711868617) (lf 1157564759124213952) (lf 35737416605737)) (node (lf 35738221977629) (lf 6376087639) (lf 3187075) (lf 35738221977629))) (node (node (lf 6241361933) (lf 13758963909) (lf 16980484301) (lf 123158187999296)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 16980599003) (lf 16913358972)) (node (lf 434227) (lf 14967070875) (lf 3277077) (lf 434227)) (node (lf 139100906021021) (lf 6510329948) (lf 92369446043676) (lf 139100906021021))))) (node (node (node (node (lf 1161964990027153414) (lf 139101174472877) (lf 15101305041) (lf 13423050780)) (node (lf 4160962574) (lf 14295801989) (lf 1957999) (lf 138551351017536)) (node (lf 1433763) (lf 6510223437) (lf 9372081034554964132026) (lf 139654889193596)) (node (lf 12550824083) (lf 68725987057755) (lf 3309863) (lf 12550824083))) (node (node (lf 581639) (lf 516155) (lf 1892455) (lf 1638563)) (node (lf 1315075283132653602) (lf 13490512069) (lf 7449976881) (lf 16644595832)) (node (lf 15906250925) (lf 14430150867) (lf 1139548160517701820) (lf 15906250925)) (node (lf 507942) (lf 139103322218715) (lf 3211591) (lf 507942))) (node (node (lf 5436219409) (lf 4362567728) (lf 8121032807) (lf 116559507521576)) (node (lf 3154436103) (lf 1794243) (lf 2023635) (lf 126458065109076)) (node (lf 12819243183) (lf 5839142982) (lf 141304359002361) (lf 12819243183)) (node (lf 12819325107) (lf 1826911) (lf 3318163) (lf 12819325107))) (node (node (lf 1243039680132513810) (lf 1597507) (lf 909419) (lf 126455917625396)) (node (lf 101716705222821) (lf 15906480269) (lf 17249018089) (lf 136354475212896)) (node (lf 3288670225) (lf 123159665344712) (lf 3195139) (lf 3288670225)) (node (lf 68723570810925) (lf 8523604047) (lf 98965710602256) (lf 68723570810925)))) (node (node (node (lf 1597573) (lf 139100905971869) (lf 9445746397716005126304) (lf 126454307012636)) (node (lf 123708011454621) (lf 56630687883271) (lf 8523735119) (lf 14227767363)) (node (lf 1925307) (lf 123709085573321) (lf 68727664902236) (lf 1925307)) (node (lf 32988906012708) (lf 68725987057749) (lf 3260715) (lf 32988906012708))) (node (node (lf 139271) (lf 8523341871) (lf 495453140528414758) (lf 15033720928)) (node (lf 99517145063557) (lf 1044949476249747652) (lf 60480388137008) (lf 17047249022)) (node (lf 15906218125) (lf 14430134419) (lf 69826438225983) (lf 15906218125)) (node (lf 136902151184553) (lf 139103053766813) (lf 3162443) (lf 136902151184553))) (node (node (lf 417811) (lf 106115691389105) (lf 16712016103) (lf 11275165736)) (node (lf 96218610196615) (lf 5436448837) (lf 2056371) (lf 138552693194836)) (node (lf 16040452263) (lf 14967038151) (lf 141304358969537) (lf 16040452263)) (node (lf 1548349) (lf 53332690001999) (lf 3342701) (lf 1548349))) (node (node (lf 120407060603027) (lf 811075) (lf 1958123) (lf 138550545711156)) (node (lf 1044931881915957412) (lf 6376005711) (lf 8523849851) (lf 15772467302)) (node (lf 97318524493969) (lf 6376104027) (lf 3293443) (lf 97318524493969)) (node (lf 95509714830349899919622172) (lf 140202833862863) (lf 116557896908816) (lf 95509714830349899919622172)))) (node (node (node (lf 1335443) (lf 4362592315) (lf 15906660517) (lf 138548935098396)) (node (lf 417827) (lf 127007486189767) (lf 140203773452495) (lf 15033172035)) (node (lf 4094042157) (lf 123709085524113) (lf 141304224768237) (lf 4094042157)) (node (lf 103366442524850) (lf 68725987057693) (lf 3178813) (lf 103366442524850))) (node (node (lf 86321394720901) (lf 140200686117039) (lf 131407143297191) (lf 16644333688)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 1007699) (lf 15436677222)) (node (lf 7449485359) (lf 6241820755) (lf 69826371108926) (lf 7449485359)) (node (lf 136352328261800) (lf 123709890863261) (lf 3293515) (lf 136352328261800))) (node (node (lf 237587) (lf 141300197728433) (lf 128108608430249) (lf 139649252048936)) (node (lf 783718705347707014) (lf 5167947789) (lf 1126035161941164210) (lf 14362173526)) (node (lf 3288719401) (lf 16711868629) (lf 141304224555201) (lf 3288719401)) (node (lf 68723570860085) (lf 6510338127) (lf 3309935) (lf 68723570860085))) (node (node (lf 981886983818403986) (lf 1859779) (lf 8389501005) (lf 13423345728)) (node (lf 385069) (lf 7449862223) (lf 8523833403) (lf 16643981419)) (node (lf 106114751733905) (lf 14967087323) (lf 3211529) (lf 106114751733905)) (node (lf 139101174472891) (lf 1843297) (lf 136349106503696) (lf 139101174472891)))) (node (node (node (lf 13221601413) (lf 532543) (lf 129757943185572) (lf 12886237248)) (node (lf 1466531) (lf 127007083520135) (lf 1144045712696983758) (lf 876611)) (node (lf 7315365933) (lf 6107603027) (lf 141304224653501) (lf 7315365933)) (node (lf 4228276263) (lf 68725718491165) (lf 3178821) (lf 4228276263))) (node (node (lf 918828891648401540) (lf 35738289143856) (lf 9076843046387410583718) (lf 105564391079976)) (node (lf 56628003282983) (lf 1925325) (lf 679987) (lf 16913072252)) (node (lf 4228243471) (lf 1761367) (lf 9445881521099733975230) (lf 4228243471)) (node (lf 8254890043) (lf 139103053717661) (lf 3244369) (lf 8254890043))) (node (node (lf 434205) (lf 9445602264933595545760) (lf 136904835670185) (lf 13423247412)) (node (lf 3288670247) (lf 14832738501) (lf 17114783975) (lf 139652339056726)) (node (lf 3288703017) (lf 15101239497) (lf 1157564758855778496) (lf 3288703017)) (node (lf 68723839311925) (lf 8523604059) (lf 3219847) (lf 68723839311925))) (node (node (lf 990879889489084556) (lf 14295834821) (lf 16980484269) (lf 126456722931776)) (node (lf 1433773) (lf 16040714439) (lf 16980598971) (lf 17046683755)) (node (lf 483379) (lf 16846119067) (lf 3178789) (lf 483379)) (node (lf 106115557138605) (lf 53332622934096) (lf 98966515908636) (lf 106115557138605))))) (node (node (node (node (lf 1106053) (lf 139101174472861) (lf 17248821469) (lf 116558702215196)) (node (lf 6308741146) (lf 7822338331541218279556) (lf 8523735143) (lf 139650862661696)) (node (lf 1532079) (lf 53331750395921) (lf 2072701) (lf 1532079)) (node (lf 837768498751226002) (lf 53332555816989) (lf 3162411) (lf 837768498751226002))) (node (node (lf 4765048839) (lf 8523341883) (lf 56631493189671) (lf 14228414548)) (node (lf 1315079681447600162) (lf 14027399367) (lf 7315726417) (lf 16912449603)) (node (lf 12684992677) (lf 14698586323) (lf 1153060608667254972) (lf 12684992677)) (node (lf 106115288703145) (lf 123709890977949) (lf 3227975) (lf 106115288703145))) (node (node (lf 792721505079378060) (lf 106115691421881) (lf 7047274537) (lf 117659019165736)) (node (lf 6912598055) (lf 1925339) (lf 2023603) (lf 14227955796)) (node (lf 16040468655) (lf 6308945990) (lf 141304359002337) (lf 16040468655)) (node (lf 12819325083) (lf 53332690034775) (lf 3342691) (lf 12819325083))) (node (node (lf 10134634630) (lf 565315) (lf 876643) (lf 12080472116)) (node (lf 128105521225897) (lf 8707854109071898083468) (lf 17249018041) (lf 138553498501216)) (node (lf 4362477585) (lf 136354475983060) (lf 3227907) (lf 4362477585)) (node (lf 68723570745373) (lf 140202833862875) (lf 9664225296) (lf 68723570745373)))) (node (node (node (lf 1204359) (lf 139100905906333) (lf 1859683) (lf 10469859356)) (node (lf 123708011454609) (lf 12027664488512300269574) (lf 8523735087) (lf 14228676692)) (node (lf 1053944579064430754) (lf 114912858284177) (lf 68727664902204) (lf 1053944579064430754)) (node (lf 101716973740197) (lf 53332555767837) (lf 3309867) (lf 101716973740197))) (node (node (lf 335879) (lf 1040447) (lf 468430992672604198) (lf 15436374118)) (node (lf 12148088997) (lf 647245) (lf 60480119504944) (lf 14228717652)) (node (lf 1433647) (lf 14698569875) (lf 69827176546398) (lf 1433647)) (node (lf 105565532881064) (lf 139103322218709) (lf 3195211) (lf 105565532881064))) (node (node (lf 12013723795) (lf 141300197744825) (lf 15638257865) (lf 15771959336)) (node (lf 127005338443943) (lf 6241787981) (lf 1859795) (lf 139652204838996)) (node (lf 16040583343) (lf 9076798001593970114710) (lf 141304358772929) (lf 16040583343)) (node (lf 35738222026805) (lf 69825498701911) (lf 3211631) (lf 35738222026805))) (node (node (lf 120409073885339) (lf 1614019) (lf 1925347) (lf 139650057355316)) (node (lf 1044936279962468516) (lf 7449747535) (lf 8389615707) (lf 136354877866086)) (node (lf 106114751783057) (lf 6241869907) (lf 3326211) (lf 106114751783057)) (node (lf 95509714816837451367415836) (lf 140202699612375) (lf 117657408552976) (lf 95509714816837451367415836)))) (node (node (node (lf 1597587) (lf 4362592315) (lf 15906709669) (lf 139648446742556)) (node (lf 811043) (lf 113812943986823) (lf 140203773452463) (lf 15033983072)) (node (lf 7315267629) (lf 1008921229322191048) (lf 141304224768189) (lf 7315267629)) (node (lf 101167217918116) (lf 68725718556749) (lf 3277117) (lf 101167217918116))) (node (node (lf 95118293082253) (lf 105565935583406) (lf 9076870068535266394310) (lf 16912769148)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1007667) (lf 1638507)) (node (lf 4228243495) (lf 6241820741) (lf 141304358887647) (lf 4228243495)) (node (lf 1531963) (lf 139103322218653) (lf 3342667) (lf 1531963))) (node (node (lf 434195) (lf 106115288670369) (lf 16712016073) (lf 105565196386356)) (node (lf 1035923583015338118) (lf 7315628109) (lf 17114800375) (lf 15772336214)) (node (lf 35737416622097) (lf 15101255881) (lf 141303956119745) (lf 35737416622097)) (node (lf 68723570860061) (lf 8523620447) (lf 3342703) (lf 68723570860061))) (node (node (lf 119859250946194) (lf 1613893) (lf 8389500973) (lf 116561118134336)) (node (lf 876589) (lf 16040730831) (lf 114248139091603012690067514) (lf 16644923512)) (node (lf 797232803100295312) (lf 14832853203) (lf 3326217) (lf 797232803100295312)) (node (lf 103916399665309) (lf 53332690051153) (lf 138548129792016) (lf 103916399665309)))) (node (node (node (lf 13221798021) (lf 8523358271) (lf 127558517031076) (lf 548899)) (node (lf 1859747) (lf 127008023109831) (lf 1076488969238724782) (lf 1925187)) (node (lf 3984766962290204639244) (lf 5704933395) (lf 1153060609606910172) (lf 3984766962290204639244)) (node (lf 4161159206) (lf 105180088500219139439820828) (lf 3227973) (lf 4161159206))) (node (node (lf 9961593105863934074886) (lf 35738289143856) (lf 9076870068535266164902) (lf 11274838056)) (node (lf 2751782919) (lf 1695939) (lf 67076786634802) (lf 17047289982)) (node (lf 7449600047) (lf 52232641470535) (lf 9445881521099197104318) (lf 7449600047)) (node (lf 8254906427) (lf 139103053652125) (lf 3342673) (lf 8254906427))) (node (node (lf 696349) (lf 9445602264933595480224) (lf 1117020816129196200) (lf 116560312827956)) (node (lf 468400752277372964) (lf 15906480325) (lf 17114783959) (lf 126458870415456)) (node (lf 35737416605713) (lf 16711950549) (lf 1157563659344150720) (lf 35737416605713)) (node (lf 35738221912093) (lf 69825364418639) (lf 3342715) (lf 35738221912093))) (node (node (lf 990895282853224602) (lf 13490495621) (lf 15906480301) (lf 12885778496)) (node (lf 1417379) (lf 16040845519) (lf 17114816731) (lf 17047576702)) (node (lf 417811) (lf 9224371956933029675162) (lf 3227941) (lf 417811)) (node (lf 106115557138589) (lf 6510329936) (lf 105563585773596) (lf 106115557138589))))) (node (node (node (node (lf 1204357) (lf 103915996946589) (lf 15101304993) (lf 117658213859356)) (node (lf 106113677893777) (lf 1630279) (lf 7449927759) (lf 1638467)) (node (lf 1925295) (lf 6510223377) (lf 68727732019293) (lf 1925295)) (node (lf 1482805) (lf 68725718605909) (lf 3195179) (lf 1482805))) (node (node (lf 11208417415) (lf 8523341883) (lf 61029808136231) (lf 14362001443)) (node (lf 99517413531813) (lf 14027399365) (lf 7315529777) (lf 16913031292)) (node (lf 15906218149) (lf 14295916691) (lf 2089087) (lf 15906218149)) (node (lf 136902151184565) (lf 139103053766869) (lf 3293511) (lf 136902151184565))) (node (node (lf 936845489248256140) (lf 106115691421873) (lf 66527500754985) (lf 123156577386536)) (node (lf 6912532487) (lf 1053962173398220994) (lf 2056419) (lf 15772319828)) (node (lf 12819226791) (lf 51682885648454) (lf 141304359002305) (lf 12819226791)) (node (lf 12550824091) (lf 69825498701915) (lf 3178861) (lf 12550824091))) (node (node (lf 1269787) (lf 581699) (lf 1007723) (lf 15772057652)) (node (lf 828759099802173604) (lf 1695823) (lf 1153058410315186360) (lf 139653010145376)) (node (lf 91880723694654925561987088) (lf 136353804878024) (lf 3252619) (lf 91880723694654925561987088)) (node (lf 95507501207548606221221916) (lf 123710025162959) (lf 13087408144) (lf 95507501207548606221221916)))) (node (node (node (lf 1335431) (lf 9298023808194401632412) (lf 13060772241828601151522) (lf 15771861020)) (node (lf 303139) (lf 12027736546106338197510) (lf 69826438291503) (lf 14362001475)) (node (lf 1417261) (lf 123709085573265) (lf 68727664771132) (lf 1417261)) (node (lf 103916265447589) (lf 68725987057741) (lf 3326251) (lf 103916265447589))) (node (node (lf 335889) (lf 8523341871) (lf 128108608413863) (lf 1335403)) (node (lf 11342749829) (lf 647235) (lf 59380607877168) (lf 14362935382)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 69827176546366) (lf 3288719399)) (node (lf 136352328261812) (lf 123709890928797) (lf 3244363) (lf 136352328261812))) (node (node (lf 12013756563) (lf 106115557171377) (lf 15638257833) (lf 136350717116456)) (node (lf 127004935774343) (lf 7315529805) (lf 1859763) (lf 123159664394326)) (node (lf 1450033) (lf 15101255893) (lf 141304224751841) (lf 1450033)) (node (lf 35738222026781) (lf 6510338135) (lf 3244399) (lf 35738222026781))) (node (node (lf 119857237680274) (lf 1630403) (lf 2056427) (lf 12885450816)) (node (lf 1044936280432255142) (lf 6375989319) (lf 8389615675) (lf 138553901154406)) (node (lf 106114751766697) (lf 8255152219) (lf 3350935) (lf 106114751766697)) (node (lf 106115557187765) (lf 140202699579599) (lf 123154966773776) (lf 106115557187765)))) (node (node (node (lf 873787397950718084) (lf 69823350956091) (lf 15906414757) (lf 11275624488)) (node (lf 1351843) (lf 127008023060679) (lf 131407143362735) (lf 15435874371)) (node (lf 4094009381) (lf 1728595) (lf 139105067180253) (lf 4094009381)) (node (lf 103366241173668) (lf 51132995575837) (lf 3309885) (lf 103366241173668))) (node (node (lf 112710479126669) (lf 139650796044462) (lf 9076870068535266394278) (lf 17046986878)) (node (lf 1368103) (lf 1679555) (lf 811091) (lf 1925320)) (node (lf 3154436111) (lf 50583239802948) (lf 9445881521099734106334) (lf 3154436111)) (node (lf 4228358203) (lf 139103053717709) (lf 3178833) (lf 4228358203))) (node (node (lf 696339) (lf 7121298999747529801888) (lf 16712016041) (lf 12080144436)) (node (lf 1384489) (lf 14027432133) (lf 16712130791) (lf 136353804124246)) (node (lf 4362477615) (lf 16711950551) (lf 1157564759124410592) (lf 4362477615)) (node (lf 35738221977645) (lf 69825364451415) (lf 3252619) (lf 35738221977645))) (node (node (lf 1286173) (lf 178125984538690) (lf 13429788191944845393964) (lf 117660629778496)) (node (lf 876591) (lf 14027448463) (lf 17114833147) (lf 16912449643)) (node (lf 1466419) (lf 14832853147) (lf 3211535) (lf 1466419)) (node (lf 139100906021045) (lf 53332622934096) (lf 10940022812) (lf 139100906021045)))) (node (node (node (lf 1105927) (lf 4362592303) (lf 129757540286628) (lf 1335363)) (node (lf 1351717) (lf 127008023044231) (lf 1144045712696787118) (lf 1597547)) (node (lf 11879686309) (lf 6107619411) (lf 1153060609606910140) (lf 11879686309)) (node (lf 507954) (lf 105181121531399715726917660) (lf 3293509) (lf 507954))) (node (node (lf 113261375774854) (lf 4362584124) (lf 9076870067985174806694) (lf 13087604776)) (node (lf 6912548903) (lf 1794255) (lf 2056439) (lf 117661971955796)) (node (lf 4058562945784431820814) (lf 51682885648454) (lf 9445881518900173848766) (lf 4058562945784431820814)) (node (lf 12819341499) (lf 9298167940976811344076) (lf 3178845) (lf 12819341499))) (node (node (lf 696373) (lf 9445602264933327044768) (lf 1925227) (lf 117659824472116)) (node (lf 101716168335525) (lf 13758931085) (lf 16577781975) (lf 15033262176)) (node (lf 4362477613) (lf 16711852233) (lf 3162371) (lf 4362477613)) (node (lf 68723839311917) (lf 6376054863) (lf 85771570872336) (lf 68723839311917))) (node (node (lf 990895282651873420) (lf 14295867589) (lf 139104127393965) (lf 15772155968)) (node (lf 1532077) (lf 1712209) (lf 17114816699) (lf 138555109113976)) (node (lf 12550840499) (lf 1810525) (lf 3309861) (lf 12550840499)) (node (lf 139101174472885) (lf 6510313552) (lf 10469531676) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fa27ac46709e9 0xf2c19f47058436 0x2ac0cc47078512 0x1c2e27585308e13) (w 0xc641a0470d845a 0x142c25983368e1f 0x8c4119810c8e23 0x1c5625985308e27)) (q (w 0xd1238bc2df0075 0x12e40d04719879e 0xf54386471b885a 0x1c7e01680028e3b) (w 0x1c8626880ad032d 0x204391c1c100e9 0x12d40cf407b80f6 0x1c9e25d83408e4b))) (q (q (w 0x1472394c179033d 0xc641a1472b89ee 0xc641f083408e5b 0x19b42a1872a8e5f) (w 0x19e2398c6690cd6 0x1972399c5510a9e 0x1cd6334865b06be 0x1a04339835f0ce9)) (q (w 0x13dc2a385208e6f 0x152c2a186828e73 0x1c0c2a886848e77 0x13dc290473b8e76) (w 0x1cfe0ff87388e7b 0x19ca3a0c4430959 0x10ea3a1c63b08b2 0x12cc2964745852e)))) (q (q (q (w 0x1d2627b851e8e8f 0x1cf23a5c21d0a61 0x13140c9473d8a8a 0x1d3e0b7810c8e9b) (w 0x189436387130d99 0x4ec09b819c8ea3 0xdfc23885228277 0x135426c86da8ea7)) (q (w 0x1d5e05681908eab 0xacc2c685c30b65 0x6040c9475981f2 0x1d760ff85208eb7) (w 0x163e07c856f0b1d 0x7fc053871304b1 0x1d8610585208ebf 0x9023b1c4fb0219))) (q (q (w 0x47c08647658422 0x18cc3518016823f 0x13542a184e68d47 0x1da60d484e68ecf) (w 0x1dae04b809901d9 0xdf23b6c4f10a61 0x163407c476f89f2 0x1dc61d6873c8b1b)) (q (w 0xdf23b9c3b50ec1 0xd023bac32d00d6 0x4140c247158e2a 0x2640d581a701a6) (w 0x1de610e81a28eef 0x10623bdc1610485 0x8740ce477d85b2 0x1e0616e84808eff))))) (q (q (q (q (w 0x1d2a3c1c27b0839 0xf343bf8785896a 0x1e2627b85368f0f 0x16243c5c5d70ac9) (w 0x49c240478d8006 0x1fa3c7c419083a 0x824086406980d2 0x1e461bf83388413)) (q (w 0x16ba104c1f70411 0x1e2e15980030f16 0xcfa3c9c1790315 0x11e420c4795879a) (w 0x1e6623c841a8f2f 0x1e6e0c184fb09a5 0xa040548017021a 0xa0623c84190836))) (q (q (w 0x6423cec1790339 0x834086479f8162 0x2b420d420d83f2 0x15b62b7856c8f43) (w 0x3c420e81230f01 0x15be0d480ad0836 0x34a3c0c4710a15 0x1e9601487a38132)) (q (w 0x166e2b0859b04ed 0x6b23d3c2b30b56 0x1d6c00b47a9831a 0x13ac28547ab8e12) (w 0x1ebe27c84d28f5b 0xfe23d8c34b0a6d 0xf0c1fc47b38716 0x1ede1a5853e8f6b)))) (q (q (q (w 0x1ee632d81db047d 0x4323ddc1610481 0xd7c35747bd89fe 0x1f061e683448f7f) (w 0x14323e1c35f0d79 0xc1c1fe47c588ea 0x1f2626b84e68f8f 0xa3e5c05d0bf5)) (q (w 0x10823e6c5670aca 0x51c06947cf813e 0x51c0a0825c8fa3 0x1f561ea83f88fa7) (w 0x19cc3ebc21d0f75 0x19123edc6410fb3 0x1f763c3821d0f76 0x142a3efc4b50341))) (q (q (w 0x33408647e185a2 0x1f9625d81a08fc7 0x3e23f3c05f0cb5 0xa5c3f3478d8f1a) (w 0x140c08280d28fd3 0xcac0c082b909a6 0x106c00e8017050a 0xa404c826f0832)) (q (w 0x13ac1c587808fd7 0xa1415d87ea8fdb 0x106420d801d015a 0x9bc29387e90fda) (w 0xcc4218842f09ae 0x17a23f4c505052e 0x11c32087ed805e 0x4343f7c1490282)))))) (q (q (q (q (q (w 0xb7c26987eb09fe 0xcac0c082bb05ae 0x2b40588017050a 0x9bc20c841b003a) (w 0x1fba16bc0290132 0x120408682e305b2 0x1af4234809909fe 0x5c195818109a6)) (q (w 0x26413780b10166 0x12023f5c5050052 0x107416e80d301f6 0xb5c234856f0fd6) (w 0xb5e28280290132 0x1f9a3f5c05f0c71 0x10bc26b87e905ae 0xb5e14b83310862))) (q (q (w 0x6723f4c58901f1 0x16bc15947ef8972 0x1fc60f7810c8b5f 0x1fce10381f50219) (w 0x143a3fac1a90f56 0x1ec23fbc3370966 0x1ec635e86bb09ee 0x4343fcc47d0835)) (q (w 0x13f427f80df058e 0xd2c0a3853701a6 0x26413784e70f6e 0xa5c35d47fb8052) (w 0x1ffe195879a8ffb 0x2bc0548017021a 0xa5c2a186bc9003 0x10cc26b87b10ffa)))) (q (q (q (w 0x49405a47b1852e 0xa1416d8525031e 0x1ea216dc419003a 0x26416d47a981be) (w 0x1dda16dc0df0662 0x6343d480b5000e 0x11e416384f909a6 0x9bc16d8469024e)) (q (w 0x139c06f80290132 0x10c421784d70692 0x180a003c29d052e 0x15443ed40df80ba) (w 0xa5c16b87b1000e 0x11a41428418800f 0x135c13788010576 0x10c421780290132))) (q (q (w 0x2bc06682970662 0x6ac2734007800e 0x145426942db8aa2 0x2dc3bf45158322) (w 0x145628a81770ce6 0x1f2a3bbc05f0ca9 0x71c08647a980be 0x144c23d837d09a6)) (q (w 0xa0420d82c70a32 0x33413780290503 0xdf604c842f0862 0xdf4289c05f0ccd) (w 0xd2c1a484310a2a 0x10bc16d829d052e 0x11a4140434b89ae 0xb1a140c26f0836))))) (q (q (q (q (w 0x9bc02f86670f32 0xa404c82810652 0x33414e8431085e 0xff418385e88503) (w 0x6c18a803f008e 0xf0c20e8799050a 0xd2c07081a90502 0x10c401483f304de)) (q (w 0x1c14e82970662 0x1ec426b842f019a 0x5e43bf400785ae 0x1da405b86730cb6) (w 0x10bc26b82db000e 0x1e16b87b1052e 0x1f9a01fc177032d 0x3862a884e7034e))) (q (q (w 0x1f62140c47b0835 0x10bc26b864101c2 0x1c16b87b1052e 0x38625a8530800f) (w 0xc562b0855f0005 0x68a1a5c1a90f55 0x1c3fe437d845a 0xa1c1a1400785ae)) (q (w 0xb5e00386d90632 0x1456001859b0abd 0x1ef22afc38d07f1 0xa1c38c456188de) (w 0x2643fa80d28b37 0x11c01785ec8eff 0x6640c080170032 0x5040a480990326)))) (q (q (q (w 0x7f43bd8676808f 0xd8c15280470396 0x11e01483f304de 0x12cc20c8275066d) (w 0x526288850f08e2 0x16242b385650e3d 0x5240ef81d101f2 0x1b4c313868f0716)) (q (w 0x191402381a70cee 0x181c3bf812d019a 0x17c32f805700ba 0xa4137859b0daa) (w 0x1c1988431085e 0xc643ca404785ae 0x19dc282873b0293 0xa1c0238551000e))) (q (q (w 0x197c3c3866c854b 0x86c0d142d7816e 0x82c1a587dc8acb 0x166c36d805d0c0e) (w 0x150c152805f05ae 0xa405b809904de 0x14e2152c007008e 0x2dc3bc42d789ee)) (q (w 0x159e10881a28697 0x2dc26b86db05ae 0x10cc143834b0e5a 0xd2e0038047054a) (w 0x1b6c16d87d105ad 0xb6e04c872d0cee 0x69c0a4805f0cbd 0x1f0433b414989ce))))))) (q (q (q (q (q (q (w 0xa941a582db0292 0x135c1438007008e 0x1e219842f0052 0x682023c3530d5d) (w 0x88411f414982f2 0xb6e1e786da854b 0xd0a1a5c35f0c81 0xa0c20e45898fca)) (q (w 0xa1c2c486ae8b37 0x189e1a9835f016e 0x1ab238fc4eb0a1d 0xa1c38c86bf052e) (w 0x902003c0070c4e 0xf3432946278436 0x71c26947798c8a 0x78c28641c98392))) (q (q (w 0x7ec3f8477f88ea 0x1eae246852c8f0f 0xd843d8c5890d9d 0x1edc29f82f90542) (w 0x26405b80d3028e 0x34e014826f050e 0x1ee433b872d0ce9 0xa8417c853f0422)) (q (w 0xa1c3d8835d06c2 0xc64365414784de 0x1b9436c835d0686 0xa1c05b84f7028e) (w 0xd8415041478052 0x6ac0a3853705f2 0x10bc00380d30ed2 0xa4137843309ae)))) (q (q (q (w 0x1edc1a286ce8f6f 0xa1c0a385370786 0x1c06981ab0ed2 0x51e26b842f0866) (w 0x19843dbc05f0d81 0x11bc3fd47b987d2 0xa741a987b90a6e 0x135c0698769028e)) (q (w 0x1c2198431085e 0x34e21784d709ce 0x1b9c0a3c3610d79 0x34e00380d3085f) (w 0x1074218c2dd0835 0x1ee6003842e8867 0xa1c3d882970d61 0x34c3dc8549016e))) (q (q (w 0x78412140d3800e 0x1ee602e86088f63 0x10a23dec3e10e95 0x1e1a3e5c343096e) (w 0x1f4612f825b02da 0x96c13081710e25 0x1f76267841e8fb3 0x10ea3f2c4850a59)) (q (w 0x1f9e26b844b0822 0x4323f8c0350101 0x1be43c347f5892a 0x112c27347fb83fe) (w 0x7c4100810c8ffb 0x80626b87fc83e3 0x10b23fec2fb093d 0xf843864801896e))))) (q (q (q (q (w 0x201625884289007 0x1af2403c3990a1d 0x13ac296480988aa 0x20362aa82009017) (w 0x203e05b82870875 0x1aca400c8010685 0x11c420f4811888e 0x20562a987729027)) (q (w 0x14e208fc143023d 0x205e26d843f098e 0x10ea40cc4cf0321 0x133c0ca481b89b6) (w 0x207e0a28538903b 0x12aa2b6c56d0005 0x13a42914821890a 0x58c2f5482388e2))) (q (q (w 0x58e0b185e8904b 0x209e10181f30219 0x13a40cf82110a75 0x12fc29f4829896a) (w 0x6c38b453d8a7a 0x61604d81848a7f 0x126a281c46f0a05 0x11ac24e449b88d6)) (q (w 0xa8613782a0893b 0xa12197c271065d 0x26406a428584da 0x127e235849e81ab) (w 0x2d2240c4690901 0x25c08f40b5812e 0x1c5e23587fc823f 0x32223bc46108ed)))) (q (q (q (w 0x99413b40c98122 0xa36133828c84ef 0x1242147c267051d 0x1194207449188c6) (w 0x28e04780a2881f 0x1d7a047c08f0149 0x15ac00140a5812e 0x158e2b180028ad7)) (q (w 0x3e2001c5690005 0x161c07c45698b0a 0x3e62c580f88b0b 0xaca2c3c5ab0565) (w 0x16c4159458b8b5a 0x16b62d982b28b57 0x103a159c5b50565 0x177427a440f8b8a))) (q (q (w 0x15a62ec856889eb 0x158a2c3c5d90b0d 0x176c2c245638bb6 0x162e2ed858a8b0b) (w 0x16722bec5d70af9 0x175c2d2459d8bae 0xe2e880028b4b 0x16aa07cc5d101f1)) (q (w 0x170c2cf45ab8ba2 0x169e2e185a68b3f 0x16b22b5c5c30ad5 0x16642ba45ad8b86) (w 0x16462cc85908aeb 0x5a15ec2bd002d 0x9b400b427184e2 0x166634f801684db)))))) (q (q (q (q (q (w 0x5a131c263002d 0x9cc00b426f84de 0xade15b801684e7 0x5a161c2c3002d) (w 0x1a2400b45b18c7e 0x16d634680168b67 0x5a2e1c671002d 0x1aac00b45c58d4e)) (q (w 0x175e34880168ba3 0x5a2ecc699002d 0x196400b45db8d2a 0x179e2f380168bbb) (w 0xb1a00bc601002d 0x18841634015802a 0x2e00582c68c03 0x1802008c011058d))) (q (q (w 0x18bc2cc42c78c62 0x98e30f82628b33 0x103a139c09d04e5 0x185c2d84095812a) (w 0x16c631185b2881f 0x170a2d9c6250b69 0x18d42e245b58c36 0x171631b85d08b87)) (q (w 0x17622e8c6290bad 0x18ac2ed45d78c5a 0x176e30c85dc8bb3 0x5a2eec5e10bcd) (w 0x69405240178bee 0x15be22b856e814b 0x1a8a2f0c8130a21 0x1bd40058011002a)))) (q (q (q (w 0x180610d819e8bcf 0x18861f283eb0021 0x1ca231fc1290a41 0x6040ca4659845a) (w 0x7641214671815a 0x14ec0a6823483b3 0x16b2344c4f70f12 0x198a346c3df07b2)) (q (w 0x5e43004691890a 0x1a660b282408d2b 0x1e2a34fc177033d 0x1d8a353c31d0636) (w 0x1aae29285210246 0x30605d80c10f19 0x12aa3afc4f70a75 0x2fc21547638906))) (q (q (w 0x1db61e3876c8f17 0x1ff618083030565 0x12ba415c0db0345 0xfe23a9c3ff0ea6) (w 0x5ec3c6482d8792 0x118423184aa905f 0x20ce34f81969063 0x20d62d685c908ed)) (q (w 0xcda41bc17d033d 0x13743af48398702 0x20f61c0882c9077 0x65a41fc4bb033d) (w 0x13ec2904841813e 0x7b407c85949087 0xe001857883db 0x14ca2bcc0bf0859))))) (q (q (q (q (w 0x1482422c22d07aa 0x14c2b5484785c2 0x4400a85b49093 0x208c296484b8016) (w 0x2f40d048238952 0x213e18183fe909b 0x214623084630951 0x79a429c38b07fd)) (q (w 0x6ec2b488558b26 0x21662c3885490af 0x1444285846710ad 0x216e233850a90af) (w 0x143a42ec17b0979 0x21860ea885f89de 0x14ba431c4dd0a81 0xcda432c1310266))) (q (q (w 0x1d22433c26904ca 0x6cc0cc48698a8e 0x16de2c385b690d7 0x21b6098812f0345) (w 0x144242dc46110b5 0x74442f486f8226 0xe001806290bf 0x18e0ff81fd0c25)) (q (w 0x170402b80530741 0x21c62d785ab0f9a 0x21ce0cb84cb0a41 0x118c296487583fe) (w 0x1cfc37d487788ce 0x10d243cc6f70cfa 0xc8c19c487b852e 0x85e10b823e90fb)))) (q (q (q (w 0x8fa43fc01d04d9 0x21ba440c1d1042a 0x18d43fd486f822a 0x25c43f47fb83fe) (w 0x212e33f884a90ff 0x14ba441c21f0481 0x5413744f389e6 0xb2c1678710910b)) (q (w 0x1e360ef878c910f 0x21aa10bc1d1042d 0x442e848898416 0x222e36a80150016) (w 0xf2446c31b066d 0x1e140cf403d8aee 0xb402b87cc8aef 0xf441e385ae8f0b))) (q (q (w 0xc6e18d8838911f 0x12aa41cc5430e91 0xe4c1fc48918922 0x11bc29b86fc9127) (w 0x26c04b8190912b 0x22562358894912f 0x14f244cc4cb0329 0x7f40cc489b892a)) (q (w 0xa4414c8884913b 0x22163fe83fe8533 0x90a44fc4ed0a15 0x8742bb48a183be) (w 0x10d40a587a28aef 0x72c28847a38876 0x229605f80dc9147 0x53424e48a7813e)))))))) (q (q (q (q (q (q (q (w 0x20ee41d87891153 0x20241cc8471071 0x8d42a04847806e 0x5560aa88829157) (w 0xa32441c8670d15 0x167c2e448ad804a 0x3140ce45c984ee 0x31c0d048af8432)) (q (w 0x22ce2c6856b1163 0x22d617682e90851 0x10da45bc3d307f9 0x1354293843501a6) (w 0x22e60ed850c81a7 0xb5a45dc4710841 0x121429948bd8a8e 0x105e20b8338917f))) (q (q (w 0x64c26584d10a46 0x10d400384369183 0x112c2088418800f 0x231613a84711187) (w 0x1ce2463c7f70a22 0x1a464c2050776 0x232e26b844b0822 0x1d7a466c48b0a59)) (q (w 0x7ec3cf48cf89aa 0x23461ea86528f3f 0xfe2469c3ad0a49 0x90a46ac383078a) (w 0x14ba46bc1df10de 0x31441748d989d6 0x20be0d1819f106e 0x236e13482670685)))) (q (q (q (w 0x98412d81c5023d 0x71620884d2823f 0x21fa46ec38b10cd 0xce40cc81930302) (w 0xf841a3487f83fa 0x237e46d868e868f 0xfe2470c5510eb9 0x1f740cb48e3879e)) (q (w 0xe400c801b0902 0x22c40a82630102 0x1742ff806b03fa 0x6e1bb837b0572) (w 0xe6345834f11bd 0xd0c347401b8036 0x195c02f803880d7 0xd44343401b8036))) (q (q (w 0x236c345868f0073 0x1f72472c05f0fbb 0xf5404247dd91ba 0x1cfc354822d010b) (w 0x239432b87dd0d4a 0x6c349837700ce 0x18040bd81ec8037 0x8fc089815700be)) (q (w 0x220c1c6821b0482 0x239e34d861d0d16 0x99c343835100d5 0x9ec343406b84d2) (w 0x1ac47348e98672 0x23ae0e5870491cf 0x17c32b80ad1065 0x236c347834f0d16))))) (q (q (q (q (w 0x87412081610c7a 0xddc475873d0d52 0x19bc35288e70d26 0x10401e43778036) (w 0x21b404181df0b0a 0xabc120823f1102 0x86c000869b0c3a 0x19bc1bb803d80ce)) (q (w 0x2cc0cb401b8036 0x124c14984348083 0x2b40cc429389b6 0x9a40dd885c855f) (w 0x137c43d41bb84d6 0x9a4133834686ef 0x20ce1f5853c868f 0x21760e081fd00e5))) (q (q (w 0x137c14b84110f45 0x110422386870d2e 0x81429248e78c7a 0x9ac133857891db) (w 0x23be10285208af3 0x47c0cc48f18a8e 0x2b40d28198823f 0x23d622687a291e7)) (q (w 0x1a5c20884df052e 0x1a3c34388e70af2 0x7fc479863d11b6 0x1c4c1f4889a91ef) (w 0x724281810d0a9a 0x1a5c20884df09a6 0x1a7430f88e70af2 0x237c0e4c63d0036)))) (q (q (q (w 0x14402787dd0d26 0x2cc05880ad04c6 0x65a2bcc8f70d4a 0xcae268832b10ba) (w 0x21740cb817f00e9 0x1a2a34bc01b0af2 0x72434988dd0072 0x6540cb81a503f6)) (q (w 0x1a941958697009e 0x237c00d88f70af2 0x13dc101851e8073 0x15f405141c988f6) (w 0xe447286568407 0xe401e866e8073 0x2b40d9403d8d4a 0x82c195c193032e))) (q (q (w 0xcaa2bcc04f09c2 0x13c27080710382 0x6c01c803d0af2 0xcae208878280e3) (w 0x195a2bcc27b0841 0xe433780710d2a 0x1a5e19188de80e3 0x64c0cb80ab0365)) (q (w 0x133c22c841c8157 0x2cc13e819710d6 0x17fc10584e10d0e 0x217602f865700ba) (w 0x6ec44dc11303d9 0x2ac02d86568377 0x1dc03981c70382 0x1c413184e10036)))))) (q (q (q (q (q (w 0x1a5c47440738072 0x1a2c03985ff0776 0xf4038826310ba 0x1c8c29040398072) (w 0x150c27b806f0776 0x9a41338794807b 0x1c41a9868e80e3 0xd74349803d0d52)) (q (w 0x1061058040807b 0x104038c05f0cad 0xf4345826300de 0xf600d80390d42) (w 0x1d2020c54f0ee5 0x6e00d803d038e 0x1a2a01ec1a70325 0x147a037c35300be))) (q (q (w 0x195c0cb84e50826 0x1ce26c84d300de 0x1cc0c9806f0cad 0x17fa028c04f00a2) (w 0x14446f406f80ba 0xd1c1ab868e80a3 0x1aa41ea853080e7 0x1aa410e80730d26)) (q (w 0xf432c865680e7 0x13dc35480730cde 0x13e027805109d2 0x1c2028c543119d) (w 0xd4c345806f0416 0x1a8400d804f11be 0xd7c343401b8072 0x1a2a027c0390d42)))) (q (q (q (w 0x1a94349804f11ba 0x5e425e401b8036 0x1c6045840a809f 0x1a8400d83610d0d) (w 0x87445f401b8072 0x1ce23e80b48073 0x2ae26280ad0329 0x70629b88a90a75)) (q (w 0x226a0e3c27b0831 0x5ec120823f026e 0x1594300821b0106 0x6ea041c69b0c3a) (w 0x1874120823f10da 0x17c04141378d36 0xd4434588dd00ba 0x1a1c46d868f00ce))) (q (q (w 0x151c11686a88107 0x23741a8868a8377 0x19bc0dd86a5068f 0x21435441bb8d0e) (w 0x1a1c1a386a50a8e 0x19c041866f0376 0x23ca033c8db0d1e 0xdfc39c408383fe)) (q (w 0x13ec1bd8074810b 0x195c433837f0ec2 0x2374352800d00be 0x6c035868b00de) (w 0x33c40d401b80ce 0x2362033c29b0822 0x7f4479406f890a 0x1a1c1aa88de8377))))) (q (q (q (q (w 0x6e00d8693068f 0xdee04581fd00f9 0x1072209c12b0901 0x154c3ae461d8822) (w 0x1a6e10e823c8d2f 0x67a350c1df0f89 0x1202391c179043a 0x58411e47958252)) (q (w 0x71626b81c48f8b 0x12b240dc1610c4d 0x99c19f485d82c2 0x146c0cc489b84d2) (w 0x22a60d480ad0836 0x1a4a467c1a709cd 0x17921a3c3470fba 0x23cc043863d005e))) (q (q (w 0x19bc10d81368bcb 0x17fc105807d0bca 0x17c02e837f0cae 0x1a9400d868b1106) (w 0x102a00dc06b068e 0x1caa035c3c305fe 0xfa429b41378a8a 0x17961058196868f)) (q (w 0x16ca2ffc7270341 0x1b1c008800b002a 0x2b40bf81908fbb 0x1d3e0b4874e91bf) (w 0xaca472c4db0869 0x1d62473c2d506d6 0x1952474c2250456 0x17402f85fd0ec2)))) (q (q (q (w 0x23e600e80b491ef 0x15b247dc20b0bf9 0x1c9c0cf48fd80b2 0x4a40df810c8e4f) (w 0x107a47fc5210a3a 0x464288447d88fa 0xd0a480c1e30316 0x1eca481c1a1004a)) (q (w 0x88438a4905879e 0xf0c1a0490787c2 0xd02485c5411213 0x2440d047478e8e) (w 0x7fc3ab40918126 0x1d5e05882808127 0x11c4486c1cb0a45 0xffc257824306fe))) (q (q (w 0x21ea487c165060e 0xf0c29e487b8822 0x152427349118906 0xf34296491389aa) (w 0x152c467491589d6 0x246626d853a922f 0x7be0d281ef11bd 0x10dc48dc2fb0541)) (q (w 0x247e13d8338923b 0x1482490c389109d 0x132419c4923876a 0x249e16683a0924b) (w 0xa12494c3cd07f1 0x9ac04a401d803a 0x9ae1718412812b 0x245a0e4c5470391))))))) (q (q (q (q (q (q (w 0x135c003441389aa 0x239e23088e6800f 0x29241cc4f71071 0x118441a40a58a8e) (w 0x20ee26e883a906b 0x22a248bc15f1141 0x130421e48a988ae 0x150c41c44398872)) (q (w 0x20e61ca8886887b 0x221e1c083890565 0x105a424c0911091 0x148429288730992) (w 0x14560488514882f 0x1d82495c5450f11 0xd0a496c4f90756 0x1fbc215492f8642))) (q (q (w 0xd323f7c1330262 0xcda498c4dd0652 0x15b428a82b3070e 0x5f40d049338122) (w 0xe543f08336926b 0x2443c6850e8fc3 0x24de09c84908f1b 0x1c5216dc3d505b5)) (q (w 0x24e61f08715845a 0x136c21f846b0fe9 0x2c00a85dc8feb 0x148a2eec5f10022) (w 0x4e4256493b876a 0x12cc466412f825e 0x24f60ef850e919b 0x24fe27883d70a59)))) (q (q (q (w 0xd024a0c3e10e8d 0x16a4147494387b2 0x15c011856d128b 0x251e18c83430122) (w 0xfe2266c4cd0671 0x3024a4c3fd059a 0x24418a40c18122 0x158e0488562862b)) (q (w 0x15b2353c0910d4d 0x2443e6456d8122 0x15ae048856a8f9b 0x163a2c6c0910b19) (w 0x2443f4458f8122 0x15a604885688fd3 0x3e22c2c0910b09 0x24442b40f98122))) (q (q (w 0x1d66048875890af 0x1e120f6c09103d9 0x24443847858122 0xe048800290e3) (w 0x20ba459c0911165 0x244474482f8122 0x24604888fc91d3 0x23f62b585830191)) (q (w 0x249c4a5c5ab0b81 0x1abc19586d0924f 0x21ee226887a8657 0x15c24a6c56b0b19) (w 0x15fa4a7c031062a 0x1bc2051c0a30ad6 0x17624a8c4d509ae 0x1b8400a800b0022))))) (q (q (q (q (w 0x254e2b682b28bb3 0x25560d084b90855 0x8443944957817e 0x204e267881292b3) (w 0x18124adc05f0d59 0x257e02f895d80b6 0x258609581290101 0xe723f1c0990fc5)) (q (w 0x62a1cec5870b7e 0xbac25440a38146 0x10ea2dfc48b0a5a 0x258e26f80cf053e) (w 0x25961e583c50b5d 0x259e234846f0a3d 0xaec20c801d0835 0x71a00ec46d08d2))) (q (q (w 0x25a62368469089a 0x1ada4b5c35b0d6d 0x25a435b496d86a2 0x91c125819292df) (w 0xa3a123c9590cce 0x1b52125c5af0b4a 0x1a7c12349718e1e 0xc1c1ff42478422)) (q (w 0x25ce05f81a28d3f 0x71a4bac3d50bb1 0x1adc0e3c46d08d2 0x25e6394866692ef) (w 0x108c27082a908b9 0xaa427186f48553 0x37404f841b083e 0x1934222846d08d2)))) (q (q (q (w 0x138e2db83088553 0xaa22dbc3d51015 0xaa6326814f017e 0x14b24bdc3530039) (w 0x12142db497d87aa 0x14f426e83f08b6f 0x11bc2db86fd0a72 0xfcc16282c108d6)) (q (w 0x8141e0851c92ff 0xfcc4bf86f912ce 0x11a416282bb08de 0x183c030866692ff) (w 0x14f24c0c20503fe 0x143c27586fd0802 0x96c0e5846b06fe 0xf0c4b844018df2))) (q (q (w 0x260e29c853d09ba 0x14b24c2c46b08de 0x121427584ad00d6 0x1be420089850dfa) (w 0x1b84046825b1302 0x1ae363844512fe 0x24fc200c7a7066d 0x121434e845f0632)) (q (w 0x222c1aa86b692ff 0xbac205837f12fe 0x14b423982ff0786 0x12142758821095a) (w 0xb0415d89850dfa 0x1b1c3268445058a 0xc041e388e892ff 0x12b4296847308ea)))))) (q (q (q (q (q (w 0x1214275806f1042 0x2606222869d08be 0x17644c089830df9 0x93c4b386f912fe) (w 0x53c363806b04aa 0xb0415d846b08de 0x4040ba8247058a 0x1ae154864d020e)) (q (w 0x106c20f827b08b9 0x1caa0bac46d08d2 0x1114452424f875a 0x53c0358175013e) (w 0x71a035c64d0846 0xf343d9425588aa 0x11d43ac445d8daa 0x25fe1b086b6914b))) (q (q (w 0x16de03585b70dc2 0xf0412ac2550d6d 0x14744bf82c50576 0x259c102846f08d2) (w 0x1ac15485b70df2 0x1bf426a85388b6f 0xaa403585b712ff 0x1ae123846b08de)) (q (w 0x259a154c05b0c1d 0x41c37c87fb0a8e 0x1adc22c81c68b6f 0x1b544c0c70f0d8e) (w 0x14e429e84dd0786 0x1ada4c1c46f08d6 0xf0c2a084c3123e 0xdfc1c586c707fa)))) (q (q (q (w 0x15342ec830707fe 0xb040b985dd1306 0x91c03582bb058a 0xaa2123c46f08d6) (w 0x259c154c667040a 0x91c37c85b70a8e 0xaa63fd82a8848f 0x11a4083846f0a3e)) (q (w 0x1a7a4c3c6f91307 0x154c29185d906fe 0x11a4237898704a6 0xb1416081730bba) (w 0x94e03586f90576 0xd642ec845d0d8d 0xaec35b836106be 0x1b5222ec2c50582))) (q (q (w 0xc1c37083551282 0x117437a84850e82 0x5cc2ee82470dfa 0x1ac15d82c50582) (w 0x1ae35b8253029e 0x14e2123c35912f5 0x113435b425389b6 0xb064b586c68577)) (q (w 0xaee03582bb0dd5 0x138a162c56d1289 0x1a7422f83870716 0x1cb40e386c688bb) (w 0xddc36a8435050e 0x1bf20e3c46b08da 0x1b540e384db1272 0x11b415d86b706ee))))) (q (q (q (q (w 0x1ae03586eb08d6 0x71e20d88f90831 0xaee23684690202 0x22f21bbc5290979) (w 0x13ac40344e389b6 0x65a294c1cb0ff6 0xf342bb45dd8396 0x11a4237851c900f)) (q (w 0x11b423487a091f3 0x386070819c8f43 0xa820cec83f0685 0x150241fc35706c2) (w 0x2516235846f07d2 0x19fa3d0c7a10ccd 0x13741a3496b8436 0x1e821a3c46b08de))) (q (q (w 0x1e864bb86c700be 0x25de1ae83610039 0x90a400c28b1001 0x53c120497b822e) (w 0x1ac4b5806b0cfe 0x13b41c3850a80d7 0x261e0e5824292d7 0x3724c4c4c50321)) (q (w 0x163c2ea40c18182 0x263604f818a9317 0x183a15dc1ab0575 0x72c11f498f80ba) (w 0xaee0d382ba9323 0x11bc108821d12fd 0x199c394897f88d6 0x264e15d867f0352)))) (q (q (q (w 0x25fc4c987bb0c99 0x143215dc2bb0cfe 0x121448a47bb89d6 0x136437e86d512ff) (w 0x1b824c9c4e709aa 0xf3436a497792ee 0x135426c83f90dfa 0x11bc28e84e706fe)) (q (w 0x1be226cc2bb08d2 0x1c37584d91326 0x25dc15d846b08da 0x136638786c68577) (w 0x12142a889150df1 0x155437080070dd6 0x152c37e846d08d6 0x91c36a45558576))) (q (q (w 0x14ca2aac555048f 0x12141e68977843a 0x11ac00386eb1327 0x19fc2a186fd08da) (w 0xaec2a786e10aaa 0xc6419b4007848e 0x741c583590daa 0x106413a82550d8e)) (q (w 0x11b400386f908d2 0x91e15d85490dc2 0x155415d835d0ab1 0xd842ac4255800e) (w 0x155415d8255003a 0x1ada003c247000e 0x1f92003c00708aa 0x6dc3ac401d87aa))))))))) (q (q (q (q (q (q (q (q (w 0x9561ea86fc848f 0xcfa15dc0551165 0x24ea2a4c2e9119a 0x1556234846f0416) (w 0x260a466c7d70c99 0x260e282893b8aa6 0x117c1c382270eb1 0x2656275850f0d3a)) (q (w 0x11724cbc48b091a 0x91a22ec2cd005e 0x142c2868387072a 0x1c2c296848b0946) (w 0x91e275869d08be 0x11cc4ccc3950a15 0x14b44cb870a9337 0x265e4c186f909d6))) (q (q (w 0x265c0db87850fd1 0x1c2c34e845f08ea 0x1be4275852d091a 0x117425749979306) (w 0x1c37a84490a16 0x1174239899688bb 0x1be4275852d0916 0x1e142d7445d9306)) (q (w 0x164c02f81e6932f 0x265a4cec45f0ad2 0x267e34e845f07b6 0x2686370867f08ba) (w 0x26724d1c02f0611 0x122c256499d80ba 0x266c4d049a585d6 0x1be4275845d134a)))) (q (q (q (w 0x1124370867f1306 0x1baa22ec0070dea 0x13ac3f2896f92de 0x19fc4c186f91337) (w 0x12144b749a18d8e 0x162c2dc89a292df 0x16e634e845f06d6 0x1a7422f83db0eb1)) (q (w 0x1adc4b481749347 0x268c09a80dd013e 0x12b42dc871f036e 0x11d4239896f11b2) (w 0x1b1c33f89830df2 0x233422e89a1134a 0x1bd432684490dc2 0x7943ac45b9800e))) (q (q (w 0x1234166839d03aa 0x143425584af06d6 0x26844d285b90a16 0x13ac34e845f08ba) (w 0x233433f89830df2 0x1c37a84490dc2 0x6dc4ce41d58c9a 0x11cc46c83e3132a)) (q (w 0x56c0a982470946 0x117633f89830df2 0x16fc2858395133d 0x1be4275824708ba) (w 0x1c37a84491306 0x1b8433f815b02a6 0x11760c381b0848f 0x23340ea82470581))))) (q (q (q (q (w 0x199a0eac6e10c9a 0x1002123c60f0aaa 0x128429684b309e2 0x117c1fb83030602) (w 0x2f43e642c18d3a 0xaa42ad44018fd2 0xfe41bf88f90a46 0x149c234810708de)) (q (w 0xaa637c800707e6 0x21ea2aac96d0da9 0x21ec35b45b989be 0x12a424286eb09be) (w 0x1c37a844908d6 0x7541ea82a88d6f 0xe2c1ea82c08553 0x1b1c1ea899a8583))) (q (q (w 0x21c2f842c18582 0x77c33f802f04ba 0x1eac10881b70eb2 0x1ac34e845f0e16) (w 0xfcc29385050aae 0x72c1c783830b7e 0x142c1c9860f0a1a 0x1bd427584490582)) (q (w 0x1adc36a4557800e 0x142c2ab83cd07ea 0x75415484eb0582 0x8443e241d58c9a) (w 0x72c4c189850cfe 0x151412786c712ce 0x75437e864d08d2 0xaa626e8970849f)))) (q (q (q (w 0x153410882410cfd 0x155e1a389450583 0x1bf4154870f0daa 0xd1c4b842a983aa) (w 0xaa40b0867f0a9a 0xaa632681d50dfa 0x2fc14589351265 0x117c26d86eb0686)) (q (w 0x15022f8c3190d3a 0xbcc35bc5f10eca 0x1bf4235846f095a 0x1934224847303aa) (w 0x1eae1e180070dea 0x11bc3d582eb0d6d 0x11cc0ea86fd08d6 0x67235bc3c30c9a))) (q (q (w 0x14dc10885f105de 0x1adc33f854d130a 0x75437e846b08de 0xaa41e1864d08e6) (w 0x155a2f8c24f0df2 0x1bf42f886d509ba 0x25cc375455783aa 0x14dc10885f189b6)) (q (w 0x19fc2a689850d6f 0xaa41e1855702c2 0x1bf4326846b08de 0xc843e642a983aa) (w 0x220401687e91216 0x117c235846f043e 0x17fa2abc2110d3a 0x136c37587ab817e)))))) (q (q (q (q (q (w 0x13744a245578aae 0x8442ab86d50f8b 0x193433f82410aaf 0x1be423a81d50dfa) (w 0x94c375487b849e 0x1c9c2ff8211017e 0x15341a386d5119b 0x1934235846f10f6)) (q (w 0x5d243dc1d50dfa 0x1c26d86eb114e 0xb042a041758c9a 0x21ec1e18175112a) (w 0xaa4363846b08de 0x193422481d50dfa 0x23320bac0070dea 0x14f2154c46b08de))) (q (q (w 0xaa41e182c18d6e 0x19fc2a683470daa 0x11ac237817502c2 0x5d60ea86fd0c9a) (w 0x75437e88a10aad 0x1b8412786f90c9a 0xaa615486d48aaf 0x19fa35bc54d068e)) (q (w 0x1bf437086b70aae 0x19fc120864d03aa 0x75437e86e10d6e 0x1adc33f81610c9a) (w 0x1b840ea86fd0c9a 0x12d435087e88aaf 0xb449a81a10f9a 0x19fc3758213017e)))) (q (q (q (w 0x14f42a0854d09b6 0x11ac2378211027a 0x75437e869d08be 0x112425585570786) (w 0x93c37c81750c9a 0x5d600386f50dc2 0x93e276836b0a15 0x14da35bc1750481)) (q (w 0x1adc33f854d0be2 0x1bf4235846f02ea 0x19342ab83c303aa 0x153416041758dc2) (w 0xf0c0ba81610cfe 0x11ac23786e10aae 0x5d60ea86fd0c9a 0x90c160c37f1219))) (q (q (w 0x5d4234846f07f2 0x22f426e82a88aaf 0x11ac2ab867f0a8e 0x84432681d50dfa) (w 0xff41c187fc8553 0x1fd4375455787f2 0x17fc14380b7017e 0x42c3188101068a)) (q (w 0x19340ea86fd08da 0x1ecc36385550203 0xaa60ba82a90df2 0x17c637e85b712f1) (w 0xaa4393463183aa 0x1ecc4b686c68d6f 0x90433f863110f7 0x1adc36a82a902ea))))) (q (q (q (q (w 0x67c0bb84d28553 0x11bc3d986c70646 0x163235bc4dd08da 0x10ac257813d0232) (w 0x15b425c817b0ffa 0x37449a81a10ad6 0x1bac1e280bf005a 0x150426e84db0daa)) (q (w 0x117c235846f0422 0x11240ea86fd0d3a 0x1c37a81750c9a 0x199a25cc2a90786) (w 0x67c39481770326 0x150444a824d0492 0x19fc1e786d509ba 0xaa41e184b90482))) (q (q (w 0x75437e846b08de 0x6dc28642a982ea 0xc042538759037a 0xfe41fe89490706) (w 0x1b5426e88bd0df2 0x117c23582110202 0x5d40ea86fd0d3a 0x58433f815b02a6)) (q (w 0x1b520dec64d0552 0x6f431881010d6e 0x19fc0ba81d50dfa 0x40632682a902c2) (w 0x13742a082111055 0x4041e183cf0daa 0x75437e81750552 0x406235846f0c9a)))) (q (q (q (w 0x23e20bac21b0e4d 0x154c26c81bd875a 0x11da0eac1750cfe 0x8b437e42a9859e) (w 0x136649d867e8973 0xd1a0eac1d50df1 0x1c9429846318a8a 0x18c42bb86fc8a63)) (q (w 0x18c608987588aef 0x75436a857709b1 0x1f920eac6f90dc2 0x260408044d989d6) (w 0x193623a88e88aef 0x1f1437e870d03a9 0x15dc36a86e10422 0x1bae056841e8d6f))) (q (q (w 0x153408582350f89 0x1c2c37e8107068e 0x15dc36a81d50dc2 0x12144a041d58d6e) (w 0xc7c18088708d6f 0x941fc83fd1292 0x1bd62ff83450682 0x20ae0ea869d08be)) (q (w 0x14e23d0c4410f41 0x11ac23784dd0a8e 0x1b5410d867f0972 0x12e637c82111056) (w 0x11bc1fc82c1047d 0x12e437c81d508d2 0x19fc29885f08583 0x75443d84b90582))))))) (q (q (q (q (q (q (w 0x91a0eac5770daa 0x752123c05f00ba 0xb5425442c187c2 0x91c37c44b9859a) (w 0xa9433f42478dc2 0x15142a981cb0dfa 0x1b1c1d681bd0a46 0x1be4234846f048e)) (q (w 0xd3c36341bd8dc2 0x15c01187cc848f 0x117c18c89650686 0x22aa2bbc1d50d3a) (w 0x11bc28f855b09ba 0x11a4085810708d6 0x8e41f981d50786 0x1c10d823f0396))) (q (q (w 0x15de49085770daa 0x144c0ea85b704a9 0x6f437c85770cfe 0x8c010858884ab) (w 0x16de1e781d48aef 0x9543638555037a 0x9561e786d4837b 0x1556205831306cd)) (q (w 0x1baa2f8c0250ad9 0x11a41b5888d04ea 0x11a60ea810108da 0x1c9409e886f0b19) (w 0xe5425484af09de 0x16bc41c84730fc2 0xbbc2bb856b0f9a 0x1a7422f80570686)))) (q (q (q (w 0x199c234831903aa 0x12ba236c6d5037a 0x78400146c7859a 0x15dc10d823f106e) (w 0x2252375c1bd0d3a 0xb0437e854d0156 0x11b4375867f034a 0x7541e181010cce)) (q (w 0x12a2055c6d50dc2 0xb06239850b059a 0x14ac160877f11d1 0x117c27583dd07ae) (w 0x1ca40de81d50d3a 0x76c4c680e687bb 0x14f42a6867f035e 0x68410886fd016e))) (q (q (w 0x61c0bc872907ba 0x1ac23586d50156 0x6f40ea83c30202 0x183a055c6e1000e) (w 0x6be08381fd0a52 0x41c0d7823704ad 0x4040d2806b0216 0x26643ac406b8a4e)) (q (w 0x11a412081570946 0x6f4350869d08be 0x86c297848b048e 0x6be0de84eb042e) (w 0x1b84035808b131d 0x1b840d7867f048e 0x153411a406b8156 0x1ac37e83470f8a))))) (q (q (q (q (w 0x2ac370810b020e 0x2ac37082470a26 0x2ae1ea81d480d7 0x16dc035410780d6) (w 0x92412682ae8217 0x137429b85410aba 0x41c37e810b0daa 0xf0c080846b08de)) (q (w 0x1ac1f9850503aa 0x952003c007037a 0x2ac37e854109ba 0xf0c235846f0422) (w 0x199c394806b03aa 0x1e08087a1000e 0x23b2035c3190fc1 0x10aa055c553076a))) (q (q (w 0x12143f281018962 0x42e2268434820f 0x20020bac3cf02e9 0x46c25741af818e) (w 0x7561e78340837b 0x12b210bc023051d 0x1d7a11bc2f305d6 0x25ec04742478a8a)) (q (w 0x145419b424981ba 0x1d0425582cf11ce 0x15b42bf8249084e 0xd0c11b828b0ad6) (w 0x58402b83190e1e 0x93614583428493 0xdbc25e42558ada 0x16ac2e0839e84af)))) (q (q (q (w 0x15b40118342855f 0xe1c276850e868f 0xe7e10c882e86df 0x20521eec1ff11f5) (w 0xed4341445f89ee 0xcdc16583fe88d3 0xb42b6446b910e 0x11be10e852e88db)) (q (w 0x1a0c342820b0e79 0xaca251c5fd0cf2 0xdfc33e84a3072a 0xb44b982c48a27) (w 0xf8428985298436 0xbbc02e836b079e 0x236c1a3870f0686 0xc52289c31900ae))) (q (q (w 0x14de2c9852b805a 0x19e42fe84690945 0x79c08984ae88d3 0x1f84251c51109de) (w 0xb2c168853708d2 0x236c1a3867d0566 0xc644a18337030e 0x144c1e783e10a52)) (q (w 0xbbc46d805700ba 0x11a638783190686 0x1194016878b0589 0x56c06e451388c6) (w 0x5dc2c68197013e 0x25cc0d082290446 0xb44a3856b017e 0x144c159839500c6)))))) (q (q (q (q (q (w 0x250c46d83470686 0x14a602b805d0632 0x12bc0a9886f10ad 0x7a4420811c8b27) (w 0x16342c9815b00c6 0x684114822302ee 0xa2c05f89730ad6 0xb2c16882d3128e)) (q (w 0xd0c13b85370a26 0x61c46d83470b42 0x14a418c83370472 0x15c1a182ef00ba) (w 0x7a638784690632 0x194c20884db11e9 0x7c14583d70c92 0x18f432085150f4e))) (q (q (w 0xb4e17782870c96 0xb440188165095d 0x158c28a85730596 0xd0c02b863d0046) (w 0xf5e0f4863b0632 0x18f415980230ad9 0xdac1a182ef0c96 0x1cf4483865288d3)) (q (w 0x11a41ca86510416 0x191c1eb833706fe 0x1c3c02e85f900ae 0xf5e0f4863b0632) (w 0x8c2b6846b0565 0x192c31e83d7078a 0xc641a182ef00ae 0xb4a1ebc1e90e1e)))) (q (q (q (w 0x1c3c18c834300ae 0x9544a342d383d2 0xb4c19b836b0566 0xbbc02b864b0c7a) (w 0x7a438783190686 0x194c3d6865085a7 0x1e8c25f84db102a 0xa2c3248411089a)) (q (w 0x1aa234c287003e 0x194c22f86510946 0x11a42b5859707c2 0xcd416582d10c82) (w 0xd0c02b863d030e 0x191c11c870f0632 0x7a402e85f907ae 0xc4c01d433585a6))) (q (q (w 0x258420580b306ce 0x1944055855310ea 0xcdc1bf83950102 0x22c16982c9066a) (w 0xcec19884e10c8e 0x7f438783c30632 0x7a402e85f907ae 0x19f20f4c70f079e)) (q (w 0xb4e23084671172 0x3e60f580f90b29 0xbbc0168249051d 0x195c1a385a90686) (w 0x195402f831900ae 0x7ae0f4805f0e1e 0xc2c189800b0075 0x4ac23c84f906ce))))) (q (q (q (q (w 0x814290840b0102 0x22c2a983b50156 0xb442c9403b800e 0xacc1ca83370596) (w 0x19ac1a182ef1286 0xd1c0f582390076 0x15c32b86650cc2 0xcc402f87a900ba)) (q (w 0x13840f483190676 0x1c3a095c70f0786 0x4ae09581eb879e 0x9820f4c1e90fd6) (w 0x20c2124c1ff0aa6 0x13dc478433582c2 0x119c23284bc87af 0xba417884a887c3))) (q (q (w 0x56c0a987e885e3 0xe541c385ae88d3 0x75c0e680c088d7 0x85410f87e88183) (w 0x144e27b88ee8947 0x142a294c8790cc9 0xf3c3724537896a 0xabc16a86c68b27)) (q (w 0x1b9a2cac23706d6 0x151433c45a18aa6 0x168434245ab8a8e 0x131c20c45a18b56) (w 0x16de0b084ae8b57 0x1c4a147c0bf051d 0x1c08645c1800e 0x29600380a4821b)))) (q (q (q (w 0x8322b7c0070add 0x1c3f9420d800e 0x199e003878e8c1f 0x7c233fc0070f0d) (w 0x1c41341f1800e 0x82600382088d3b 0x2a350c0070fa1 0x1c3ec400b800e)) (q (w 0x1aae00386aa8d8f 0x52008c0070021 0x1c3104015800e 0xa6600382988c43) (w 0x23fa08fc007023d 0x1c3a746d5800e 0x1e00387e28dc3 0x23a375c85b0ded))) (q (q (w 0x1bf606e86f98232 0x1632389c00b0bb5 0x35c095474f8432 0x1e1e2b488548257) (w 0x19b23c5c0150b85 0x5e4481478f80be 0x17023e2c0910f43 0x97c13087d183f6)) (q (w 0x19fc2e0825a8fb3 0x1f663ec816902de 0x72c0ca88130a21 0x1f8e0d288f3015a) (w 0x1fce479805d00c5 0x6ee02e81bb0c11 0xc6419b82750fc5 0x1f8e0f487f303d2)))))))) (q (q (q (q (q (q (q (w 0x4b427782d11149 0x72c0f8850f0a22 0x5400887128fe7 0x38c45d84aa9003) (w 0x1fca071c14f01ca 0x1702072c1cb06de 0xdbe12d826102de 0x14f412e848301c5)) (q (w 0x94035851481c7 0x38c10881a30e4a 0x9d417780e506de 0x153404583370686) (w 0x195c33586610c32 0xf3c3d4805700be 0x1f8c3c781e90786 0x9d42f040e38632))) (q (q (w 0x11c4451819681cb 0x1d0c20e8421099e 0x2b4341833704ea 0xc643bb812b0c76) (w 0xec3d440e381c6 0xdbe02f83310cc2 0x138419d83cf0106 0x20e0f480e30786)) (q (w 0x64c052817f0dc1 0x2960ff88970332 0x17860058015081d 0x92612481ef0dc1) (w 0xcec19883f306c9 0x1742fe47e389c2 0x19e4409c7730fe7 0x13dc3bb87e30b42)))) (q (q (q (w 0x20e07180830d0a 0xd1a071c3190f89 0x62a1a3c31900ae 0xb2c15947c5896a) (w 0xcdc43383ff068e 0xe7c16248158632 0x24f442f85770f1a 0x2521cfc3190686)) (q (w 0x12f410c84250b1e 0x12e0258837126a 0x159441b85f10685 0x18022f8c2b30436) (w 0xd0a035c06b096a 0x209e18c878d85de 0x24f41a1804b073d 0x6c41385f106e2))) (q (q (w 0x12e041885f0632 0xdc60cb84cf0839 0x12e041806b0095 0x65a035c44f0c39) (w 0x116420e84cf11d6 0x12c32886bb015a 0x4ac18c833704ea 0x443c5439f8106)) (q (w 0x1094064461d8016 0x7340eb858c8f17 0x12c34a866a904f 0x1982025c083073e) (w 0x1f14287439f80be 0xf2c1e288149057 0x82c22c8370902b 0xdc630486b1015a))))) (q (q (q (q (w 0x107424184c11255 0x180c22c80ad0952 0xb441b885450ee6 0x20c1e185f10596) (w 0x13dc18c833704ea 0x205400d83d90096 0x116435e42cb80ba 0x82c0cb84cf083a)) (q (w 0xb2a168c615015a 0x17413a82d10f1a 0x7a40258319066e 0xed4475873c8597) (w 0x1e3c40a839f0f52 0x12e02580830596 0x21c2041c4830a79 0x22c3ec42cb8aee))) (q (q (w 0xd1c15942d18a9a 0x6c1ecc3df06e3 0x1306025836b072a 0x12c1b5839507b1) (w 0x17c605685dc87b3 0x5dc417815d0476 0x15dc10d8601058a 0x22c04486830bea)) (q (w 0x47c1bd415d8e5a 0x18e0d280630a9a 0x12a42ea8427126d 0x18c3418565068e) (w 0xb54166805702ba 0x184c39682ef055e 0xdac1bf84c10dca 0x1740f4801b0096)))) (q (q (q (w 0x109c2ea849080c7 0x16542b283470266 0xb5439685a10952 0xdac1ef82af059a) (w 0x148208fc04b0a0a 0xf3c08f88f711d6 0x12c1bf873f09ee 0x47c1cb8370823f)) (q (w 0x12c1b5806307be 0x1f62031c01b079e 0xe24165411f8a9a 0x4ce39682ef06d6) (w 0x178c32a821b0d31 0x19843d480890116 0x12c32b83d90266 0x59402e859482bb))) (q (q (w 0xdfc28941e98266 0x7a432a87a90a8a 0x102c1b383130bc6 0x4cc330854502ba) (w 0xcec19883d90cd6 0x12c1bf83c309c2 0xaca031c0630cae 0x6c1b583df01c6)) (q (w 0x576031804b072a 0x13d42c0878b0979 0x88c02c80e30ac6 0x1ca40d083430452) (w 0x12c1b5812b02ba 0x6c0bc83190f42 0xcc401d406380c6 0x7b2071c05d0c2a)))))) (q (q (q (q (q (w 0x21b4300870502f6 0x38c34284af02be 0x17c15782d5059a 0x1cb437382ef00ba) (w 0xf0c270833b0266 0x1c0c354804b06d6 0x12e38780630982 0x1d7c16b82fd07e1)) (q (w 0x38e1d5884a80c7 0x2c00a8011002d 0x57616c82aa8267 0x12b20f4c0110bc1) (w 0x55c120423b8912 0x322165c219055f 0x225c12442cd826a 0xb5602b856c8493))) (q (q (w 0x14ba189c2650f4d 0x24e40254347891a 0xdc608c818a8097 0x14321bdc48d0955) (w 0x192c33284610be2 0x119c25e81770256 0xe2602584650632 0x1740cb820b0c19)) (q (w 0x12f40bb83890dee 0x2b4232831908ce 0x12c095864b0cca 0x119c18c804e8257) (w 0x12e095804b08ca 0x10ea027c17907c1 0xe26228812b923a 0x18421cbc717086d)))) (q (q (q (w 0x115c48943d980ba 0x130613a82aa87e3 0x248a27ac05d0c29 0x11443e445138a9e) (w 0x175605482808b2b 0x1c3a2f0c3a50bcd 0x200c38045f1879a 0x2b447581988ee7)) (q (w 0x18cc16887728f17 0xb4602583d90096 0x1a0416889050dc5 0x662168c04b0f16) (w 0x121440246338416 0x2b431983d88ee7 0x432319c04b0dfe 0xa04086478b88f6))) (q (q (w 0xb4616886328503 0x82446f88190501 0xa0607680f10282 0x106c09482dd0901) (w 0x1dac1404633883a 0x941624281815a 0x1e9e208856e8f1b 0x115c40e86330331)) (q (w 0x13140ca4633815a 0xd8c2a786328fb3 0x115c05687d90ed2 0x2016168833b0662) (w 0x1da240ac4b50a5d 0x139a417c4d50a86 0x21062a888e1097e 0x215e24480c50855))))) (q (q (q (q (w 0xb42433c4731149 0x201422d82810c66 0xecc00a42d185a2 0x200c3364633874a) (w 0x12c334866b07e2 0x2414330480385a2 0x200e168866b1006 0xfc4402c72f0cd9)) (q (w 0xfc602582d10cd2 0x21b62fd82050ca9 0x115c3b385f10cd9 0x19a440183f10cc2) (w 0x253a168c2d10096 0xbb425543f18042 0x177411f4803895e 0x1a04056819f02ee))) (q (q (w 0x1a0410d81a9034a 0x177602581a9034a 0x1cf4437c72f0e01 0x21d61ec820b076a) (w 0x23f22eec5dd05a1 0xd8432d487b8042 0x22861428666912b 0x19a444ac8950cc1)) (q (w 0x1482451c04b0bba 0x19ac27284f71322 0x17c4336837f0716 0x19a40d586551146) (w 0x238c2ee804b05a2 0x6ac32a821b1146 0x12c16885dd0cd2 0x124c26d892a85a3)))) (q (q (q (w 0x17861d985e08bbb 0x228e1f283eb0bcd 0xdea452c3990c11 0x120c21c437b82ae) (w 0x684177878c8873 0x1e3618c83430e1e 0x71206ac14101a9 0x2dc0d048a7865e)) (q (w 0xe541c387589157 0x80e10184a29177 0xe2245ec45709cd 0x17c168438989ae) (w 0xa2c144895285a3 0x237e063894c919b 0x19a21cc2870871 0x84c3a7406788b2))) (q (q (w 0x9e42d5851c8e9f 0x1cbc37345ab88f2 0x239e106852091c3 0x19ca071c3bd01c5) (w 0x1aaa474c67906c2 0x80436e41438286 0x144e102851291e3 0x14ec479c1c90b81)) (q (w 0x14e417e875e91eb 0x70c26948f989ee 0x4341b983750a76 0x10f4290847b1096) (w 0x135427b861b0e92 0x23fe48d87a291f7 0x240e282872f0e75 0xf2485c2d5110d))))))) (q (q (q (q (q (q (w 0x13dc486c66d03fe 0x7fc3d4491b8996 0x23e4400491d840a 0x18643d485c10756) (w 0x10540cc49238cda 0x11ec49181a7119e 0x1544290851f05c2 0x200228fc91d1236)) (q (w 0x1cbc28f491b86e6 0x17c486451f80be 0x1cbc28f84c509aa 0x248e02e85f8921b) (w 0x124c24a820d11f5 0x24ae30d84111196 0x24ee2f8890d11d1 0x19ea186c30d0555))) (q (q (w 0xb4431d892b12e6 0x17f407188f90422 0x1a1427b88f700ba 0x2434474890d1276) (w 0x17c434240e39206 0x23de48680e309aa 0x19e402f88130ca9 0x38c25f88f70e66)) (q (w 0x2fc1be40e3921a 0x23ec10487769027 0x10444658493092a 0x1da43bb48f78c36) (w 0x18ea3bbc0e30882 0x23dc33d8777088a 0x147c397873b0d0a 0x225228fc0e30a0a)))) (q (q (q (w 0xd84320477780be 0x1ccc4678776912b 0x23a407184410a3e 0x1cbc4a8451f8a3e) (w 0x6ac3f58733888a 0x7fc0c94777834e 0x1982474c4c50c72 0x1a4432d8361108a)) (q (w 0x24c26b84d50cda 0x1ccc02f84c511d2 0x24e28f80e30eee 0x19e2071c1250169) (w 0x1a1433983610be2 0x24e28f84d50126 0x49613e80b30839 0x190228fc0270875))) (q (q (w 0x1b8407747338892 0x112432940ef8ed6 0x1a7424a84e28ed7 0x125421b44e391e6) (w 0x23a622486388eef 0x1754370800701d1 0x23de20881ef015a 0x1aa47dc4490c91)) (q (w 0x12a035c27d015e 0xe5c21d49038886 0x117606b845c872f 0x19a2486c4790e91) (w 0x24ee049892b80be 0xcc41ec845f06c9 0x24ec39787010676 0x1124025445f8126))))) (q (q (q (q (w 0x2c00885b09277 0x23dc378493d802a 0x225a47bc1a50882 0x1f8c22f4897834a) (w 0x1c3c1e1833b06de 0x246447d436f8126 0x194c27b844311e6 0x23de22188f68fc7)) (q (w 0x12c3f181a5014a 0x225c30b47e38786 0x1c3c397836f0fc6 0x198a1b7c45f1276) (w 0x24741b747e38886 0x1c3c1e6839e86df 0x191a44bc36f0aa6 0x24ec38783cd0376))) (q (q (w 0xdbc2a9845f112e 0x18dc47b878e8377 0x151c22f804b0ed6 0x1dda0ddc1bb06de) (w 0xdbe26d810d000e 0x212c22fc2790f2d 0xdbc0c184d3065a 0x1ac2da85d50526)) (q (w 0x19ec03384db0822 0x1cbc34284f70886 0x186c224863b0ce6 0x6ec340804b0882) (w 0xeac29040678126 0x60e05b84388127 0x1e2a0ddc3b50e79 0xef428e432d89f6)))) (q (q (q (w 0xb3c41a443988f2 0x10f448d85208a3b 0x8440e5805111f2 0x135427b82410486) (w 0x1e2e1b086608eef 0x18e403381610eed 0x19a3bbc05f0cda 0x196c3bb878b100e)) (q (w 0x150c402477780be 0x14923bbc05f0eee 0xcb61068521065a 0x834086847f0a49) (w 0x1e2e1da832c88ff 0xef4188803705c9 0x62a01bc47904f2 0x62406040a18142))) (q (q (w 0x6263bb892a8183 0x24c23c7c37900e9 0x112419a479787da 0x2960d280a4866b) (w 0x1a9a402c1a71081 0xc7c4a146a784d2 0x20862218820900f 0xb12132c2650a29)) (q (w 0x69408f42c584ce 0x9260d28248823f 0x219a125c2670495 0x99c466451588c2) (w 0x1fbe06287ee84cf 0x24ca2a4c2eb0a91 0x236c3c648418d4e 0x6641dd88c08f1b)))))) (q (q (q (q (q (w 0x7fc12448678416 0xb4622082d08493 0x12aa14ac2950555 0x262c24848978236) (w 0xd0c4908266919b 0xc64162834291ef 0x1c3c1e5802d00ae 0x1c3c1e288f70ca6)) (q (w 0xc6402b85f10df6 0x1742fb45f191c2 0x23de1bf88e291c3 0x1044225849301a5) (w 0x34c4b986dc81a7 0x10e42ec88f90422 0x135427b87b9125a 0x1b8c32381890a86))) (q (q (w 0x10ba0c4c5f103d6 0x10be0c483f30e5e 0xd8427b804101bd 0x1060c48777085e) (w 0x6ec27487bd0e01 0x19c334820b0ec2 0x6241ec805f076a 0x151443741bb8082)) (q (w 0x10602081890376 0xd0c0d180250589 0xe7a0c4c8370632 0x5438941bb83d6) (w 0x11e41f583e50c42 0x19b439884d50d12 0x1cbc082854f0a0a 0x8e402f86190f16)))) (q (q (q (w 0x6ec1da854f00ce 0x1d9c35e41bb8f52 0xb440d48280873f 0x182a020c0410376) (w 0x5d403341bb80ba 0x24aa168c0410dc6 0x10443a442f8082 0x191a020c42f05a2)) (q (w 0x2dc2b242d18892 0x110439682870876 0x1dac217c4db0096 0x19c22188fb0822) (w 0x17c639780410096 0x188610488430219 0x2232344c4c70a41 0x10bc336471384ee))) (q (q (w 0x19c208805f0e5e 0x1a543f1442f8082 0x104033804b085e 0xbbc10d8188885f) (w 0x108c18c870f0686 0xfc3c6406780ce 0x110c0dd80570416 0x12c2f8842f015a)) (q (w 0x7a201fc04100ce 0x23b2020c3a7076e 0x138c39c40678776 0x9740b686aa8313) (w 0x17c61ad86e2885f 0x18fe27b863f0e55 0x1f72019c0330101 0x1e0a355c3a30762))))) (q (q (q (q (w 0x982396c411089a 0x18120a1c25b0286 0x1632398c3ad076a 0x1d1a3b0c1cf03ba) (w 0xf343e085ff0306 0x16560d585948307 0x6223bbc35f0d61 0xd2c321478b875a)) (q (w 0x1e361af865a8697 0x1ef60d080250689 0xa823e0c3bb11cd 0x10ec21b82fb0022) (w 0x13e419c800704fe 0x104425f84c909f6 0x13261d6835b089e 0xb1c008801504d9))) (q (q (w 0xb12141c28304fe 0x11ec26442c78046 0x50a264c0ab0a42 0xc5c48f41438116) (w 0xbf4085836689f7 0xde417187dd05f2 0xec344807d0102 0x814398808b0156)) (q (w 0xd6c339403b8c0a 0x8142a984c880fb 0x154c0a140ab8776 0xd6c32d410b840a) (w 0x17dc3c586088287 0x6c408543798c2a 0xeec37386370156 0x180a055c3791192)))) (q (w 0x1af20d8c60906b6 0x209c12144c986b6 0x15ac4a7816502aa 0x1e2e0eb84a282ab) (w 0x209e1ad86950ce5 0x209c421c6950cf1 0x16c49c833b0156 0x157))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3099350270547792642054),(3,1040433780048076967),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,67),(14,69827176489057),(25,8117414157133615865989),(27,1139523419156750481),(28,69825901346881),(29,348491185593054402579686934607466282516508),(30,1121502422705283250),(31,16979255381),(32,9335047913926496157736),(35,136903493484630),(37,66527433515093),(39,7181320245),(40,1148557009912316094),(49,633902378470275643323539177662),(51,9445872506201683009693),(52,8117414171977022857356),(53,127007083274373),(55,69827377815614),(56,77379554490089513994952861),(57,8744680027829260558468),(61,8117549265122436989068),(62,123709353885760),(65,1153061707239112815),(66,1148557006153941085),(71,160532187676709),(72,1842018981268332550),(73,9445872513898667016349),(74,27381252195),(80,270245118056177705),(81,163426221028544491710826299398),(82,1148557006153883817),(85,626472621802573653844721066037),(90,810742502202318980),(96,17614380569784512856862990373241561106),(100,10847144907794660253702),(105,140204444541135),(106,126455716831366),(111,13423050837),(112,69825297104934),(113,851279296895164548),(114,8338666980381257408572),(119,8560158547196245254310),(124,307041168638452088749129302044),(128,554003234286264358),(131,572014334193680422),(133,76472860116356497841340573),(134,102266259734690),(143,77077322904560024413290656),(146,1044959371854258309),(149,609136625549358436973267959942),(151,57179973738535),(153,981897982155915292),(155,1148557009039925468),(157,3355828239),(161,123709353787444),(163,139654688678014),(164,434214),(170,32038969482768518312247302),(174,8744801638765309771972),(177,109960826855465),(186,6510272577),(193,1044962115666583639),(194,102266662445202),(196,9408979015305954599074),(206,5839044670),(215,57181517570055),(216,117108458127388),(221,126454307012693),(222,468418345805676589),(224,77380661420849021262217422),(226,1126036811544150194),(227,8707908162161353261224),(228,140204712665261),(234,6510272594),(236,35737685065757),(244,981897982156013608),(245,6510272597),(246,307041168527758110209454997532),(247,106115422920873),(248,869298643609600157),(256,140754200355000),(257,3911002512239773417509),(260,1139514621721690274),(262,1139514621251829917),(267,179227241070663),(283,57180980633648),(285,468430991464464431),(291,9408979023552627589310),(292,9335065917328211648672),(293,32040297760945562395926534),(294,56630687973383),(295,68726725271643),(297,9445881521099197178046),(298,15089900570890291658770),(299,441403896880578610),(305,80273342496835),(306,41786072514566),(307,32040334654438657617354770),(309,16913375373),(310,887298196832829572),(311,896305396087570564),(312,950348591616016516),(313,124804368744580),(315,21743894597),(320,1139538261423071401),(321,119861063303365),(322,954875284611965060),(326,1468220762757849094),(327,12027628455864977121286),(329,9408884439714182586569),(330,8560226112736668975239),(332,65894390187793823386845316),(336,963883583378350214),(338,8523358268),(340,1639378441399312428),(343,4362584111),(345,15053020595190753755202),(347,923326993851793540),(349,262474420603587150628325277740),(350,932334193106534532),(352,563017031013433421),(353,986377388634980484),(354,459410047710150662),(355,56080328089618),(357,532527),(358,10847144917140509089798),(360,1008898683628757088),(361,105561505751093),(362,224855832674310),(363,9445881522749001547966),(365,139652338819167),(376,59380607868999),(390,8560221605838305394833),(393,477431043759636549),(394,213859440934918),(397,53332421550148),(405,8560253137630484283478),(406,9445872497402972487837),(407,981902380739747986),(410,66527634661417),(419,69827176153135),(421,136900472635432),(439,631419546256495266526410383522),(440,490925348289396781),(443,4685914399718014181426),(444,626467483203667419832511103004),(445,572016533283807279),(446,1040422),(452,616563963369094323334083297414),(459,76775866388575340004229286),(462,2150173130585465956269840052797468),(463,9335174025161020473470),(491,1148557007965921437),(492,136349911810133),(494,1139514621720789020),(496,7181320242),(504,297259568256401424),(512,262463237744553761985171611666),(519,756685010740740136),(521,1148554809747972277),(523,9445872497405589946549),(535,5192923322692747408753945948192913),(536,1044959372122824868),(537,127558517104804),(540,1153060609606656157),(542,1148557009912176828),(558,136351857418281),(559,1139538264241840329),(564,1783483730447704105),(565,119688268305299409180672066),(566,224854557401106),(567,69827176546369),(571,1639378441399271468),(574,1017926228882333860),(575,633901772789696058665725083805),(576,138554371571884),(584,13503584176538181550126),(589,139654017630414),(590,131407076245678),(591,139654017433774),(593,1783483730917580844),(604,60480119611469),(608,1044949476249747525),(612,139653077966974),(614,124809335447748),(620,69827377815646),(625,9408979015304142626978),(633,69826370846779),(634,139648446742613),(637,120960574890067),(641,1144052860663316666),(649,9335178538108174475421),(650,37782953658532082238308398),(654,37480722203630075017445420),(655,74357498236005667501695111),(660,8117134914162153488436),(661,213859441123346),(664,8523595838),(667,68726725247027),(670,1153061708313116862),(671,108313439240333),(676,69824827498575),(682,5192910944804581875748044407046289),(683,15053106172381042032706),(687,53332622876701),(688,1148555905367113890),(689,216058464190470),(690,532518),(691,1564710),(692,1751958533056086060),(693,222655533957126),(694,224854557212678),(695,1135044010463109289),(698,3350793),(699,712711),(700,1062977069704093860),(702,3252517),(706,1769972931565568044),(707,14352044320389790793794),(708,5839044646),(709,14499618272979467206722),(710,1819512527466643500),(711,1842030525603495980),(712,3350833),(713,1135030259721953367),(714,1153058409308233897),(716,80273342496875),(717,1044959372659425413),(718,3252549),(719,3318085),(720,1157564200911634496),(722,3252551),(723,3318087),(725,9445872504003129614537),(726,14942340130748496445506),(727,14610298737421724516418),(728,109960961769604),(729,954843394345042004),(730,864771401797632064),(731,486445939729899561),(732,130857387614409),(735,572024230133956687),(736,1148524020670759074),(737,1134987379439861884),(738,1143994578694602878),(740,24495358021),(744,963850593599782998),(746,1139538264241578153),(747,1035908187637710950),(748,1008926177124515936),(749,810728206269186100),(750,9408979015306290381007),(752,9150598491985956544632),(754,1139510223473770653),(755,1117012568181407864),(760,1117009819066105952),(767,6308945958),(768,532530),(775,851279847053607069),(782,1135026966690889852),(784,77380587498728999716487330),(787,532528),(792,2150158270771006118243477641109550),(793,1013431426018943123),(799,1153061709319733421),(806,2576175537620723188519149647708223),(812,1040437),(819,1135034664614461636),(824,101167217844371),(831,869298644079460514),(836,1153060608063275196),(838,14942340133497879494722),(840,1035926878865449012),(842,532533),(843,9335178524913699397813),(844,4362584081),(845,69823350931504),(846,1139516821281816738),(847,6510313489),(848,633883637795502616463772221585),(849,1116972980930379896),(851,3911092595229719101446),(853,9335065932723455115348),(859,8523669591),(867,633902376256405123706014400657),(874,77380587633858430155210914),(880,869296994543542434),(885,16912310364),(890,4575269965173092966466),(892,160536012947493),(894,88255606690478950206218278),(898,532540),(899,463924093772251215),(900,846777897163497605),(901,69827377741886),(902,8523849822),(903,6308946005),(904,563009333223923780),(905,1459216862910521420),(906,8523595863),(907,139654017376430),(908,6510272582),(909,57181517430822),(910,8523849825),(911,69827377725500),(912,116011094679721),(913,8523358261),(914,1007678),(915,6308945982),(916,507957),(917,1153061709319864540),(918,127007888842916),(919,8523538517),(920,1139534415614607388),(921,109962438058089),(922,98964100251700),(923,105561170018368),(924,1148557007965921468),(925,1157562001888608320),(926,1148557008301686972),(927,1148557007965921461),(928,544996034964226096),(929,128105990062120),(930,74357498236005668642955430),(931,69826371108951),(932,1153061709319864508),(933,69827176415297),(934,135802304004277),(935,1819512527936544812),(936,7822288786995836600404),(937,76473782309396061136486448),(938,136905774579798),(939,1139538264241643693),(940,262470492037476332793191841836),(941,103366442524819),(942,9445872513898734166197),(943,9445881522749001416894),(944,14905446628856040898589),(945,131398888128560),(946,12818325552),(947,1148557009912398008),(948,9445854497302006636713),(949,1144006672785547369),(950,69825498669118),(951,9335052421375286984858),(952,1148557008301629628),(953,572024779621326918),(954,9224371956933029240979),(955,136904231788640),(956,9371909852130196578344),(957,4362567721),(958,1044959372391325892),(959,68727664451629),(960,130300517498972),(961,1044959372659728548),(962,218258762907689),(963,262462633392378466706752110620),(964,9445881522749001547998),(965,14610298723676822413365),(966,136903493320756),(967,122608030015634),(968,117112082825309),(969,4026966052),(970,138554371571901),(971,1148538315932745878),(972,1139538264241840292),(973,9335160511064274591891),(974,4161183782),(975,869295895300423853),(976,47834259169287),(977,74357498236005667501834374),(978,109413085282471),(979,1135044010798653609),(980,12080873557),(981,56631157776425),(982,69827377856604),(983,9335160511064878760114),(984,68723839205405),(985,68725987065941),(986,14966071388),(987,123159530176565),(988,123155772080213),(989,69827377856572),(990,51682885386247),(991,136903560699990),(992,77380587633854580723564701),(993,139654688579710),(994,67623992074276),(995,6510329873),(996,1153058409375654072),(997,495453140528324678),(998,218257487446022),(999,129757942939685),(1000,9408708777335999340706),(1001,9445602263833211363488),(1002,8523620444),(1003,8523358249),(1004,135802035544228),(1005,109964049055871),(1006,981901280825409620),(1007,1007654),(1008,563017029335531597),(1009,1035926878462746676),(1010,69827176489054),(1011,136904701427878),(1012,1783483730447679532),(1013,98967321485352),(1014,13422952489),(1015,57181517258799),(1016,8117414164280642871441),(1017,105563585945664),(1018,631419243840446821342454792354),(1019,563000536661000252),(1020,1044959372122628260),(1021,869298644079460476),(1022,15053020599039849799746),(1023,9335160511064610136211),(1024,981897982156111924),(1025,59380607868976),(1026,9335174025162362724533),(1027,745559),(1028,139654688743550),(1029,69827377872990),(1030,1121523315909337272),(1031,9076843046387409543207),(1032,1035937873579024425),(1033,8523669545),(1034,69826370846771),(1035,77380661366797577248817318),(1036,1022420481855627428),(1037,532521),(1038,124806919266468),(1039,77380661420849018577494191),(1040,572023680378134576),(1041,626464157735029013051152777296),(1042,954842291477291049),(1044,1153061708849987707),(1045,563000534983155748),(1046,6510313563),(1047,9408979025202364457129),(1048,7181500464),(1049,9445881514501254799550),(1050,37480722203628425615786028),(1051,507923),(1052,68725181653069),(1053,77380661434351023514378446),(1054,6510305365),(1055,1121520016099434630),(1056,309517049491862671485340631046),(1057,123158187999285),(1058,8523726945),(1059,8117490733720645378193),(1060,222655534047238),(1061,981897982156210240),(1062,3355779079),(1063,6510313549),(1064,7181500496),(1065,68725986992208),(1066,117268165960611931365933084),(1067,57181517660207),(1068,144294678971646624732480153884450944811036),(1069,8389484636),(1070,495453138984640553),(1071,68725651284027),(1072,68725651234845),(1073,9408965508355497582782),(1074,69827176046639),(1075,1139527816062607517),(1076,1148557009039663292),(1077,9150449855054633828516),(1078,9334903780586948034588),(1080,307041169708493860410606764038),(1081,9445872497403912167588),(1083,8523702366),(1084,8117382613242311696448),(1085,3763433053903607095314),(1086,120960709206212),(1087,544758000333963606812479692934),(1088,8389140539),(1089,14227832899),(1090,15053020599039984091202),(1091,123314344747336099095494722),(1092,76473708540476500770848925),(1093,981902380337037398),(1095,119688342092277903713206338),(1096,906210193905181372407999758382),(1097,68725987065885),(1098,136904298528808),(1099,495453137709432877),(1100,138001058799780),(1101,6308945987),(1102,869295895300309149),(1103,68726725247067),(1104,76170886942901916948562052),(1105,9408956494009484279928),(1106,8264843975289668870229),(1107,619045283798338812550239895698),(1108,9482766001496800010409),(1109,1368114),(1110,1468220762757849127),(1111,56629211316271),(1112,6912622599),(1113,262474420603587148978789384210),(1114,468430992672694351),(1115,6510215247),(1116,563017030878896181),(1117,2535563671855448907461402672087084),(1118,1153058410314793129),(1119,69825901346878),(1120,76472675617387814575317157),(1121,136905037242564),(1122,136904700698693),(1123,9187518948946930737212),(1124,1148557007496159389),(1125,136905171460193),(1126,311994441502579288907440308268),(1127,9445854497302006735029),(1128,1144006670839177256),(1129,9445872506202488479932),(1130,68725987041367),(1131,68725651284013),(1132,69827377872958),(1133,712771),(1134,68725986992195),(1135,262474420603587146779631869970),(1136,10940022869),(1137,6510313559),(1138,9408911461862038323398),(1140,810740300024455220),(1141,1548353),(1143,9445872513898734166173),(1144,9445854485204156858464),(1145,1148557006153965730),(1146,633902378470293669816944828578),(1147,14831853655),(1148,9445881522749001294014),(1149,1035920281392980070),(1150,30830043577578349324812294),(1151,4990064567963310287404148496597126),(1152,563000534513369133),(1153,66527366406229),(1154,68725987008597),(1155,8523538497),(1156,14965989458),(1157,32040113307019472607395846),(1158,1153061709319610556),(1159,9335178458384990478353),(1160,1153061705090981983),(1161,1148554809748234424),(1162,572025879535558743),(1163,8389140525),(1167,120960574963913),(1168,6510256205),(1169,92369446412328),(1170,138003474981060),(1171,20605184100368234344513846969725632540),(1172,69825498677335),(1174,1153060607526084765),(1175,5839044627),(1178,311315),(1179,13503584176538181550119),(1180,1040471),(1181,66526292647977),(1182,119860593524936),(1183,69826371084375),(1188,6510329933),(1189,12876304794493026664514),(1190,32038969451239472898392070),(1191,297259566847098886),(1193,32039854985043497655091206),(1194,60480119693350),(1195,60480119693353),(1196,1564725),(1197,14228717621),(1198,116558702215221),(1199,14228357173),(1200,1067474069577007261),(1201,8560329705974398263431),(1202,119687567288493311217205314),(1205,68726725238869),(1209,6912720937),(1210,8265123243004034801759),(1211,69826371108929),(1214,69827176546401),(1215,572025879065796695),(1219,12684107824),(1220,1112492474403037348),(1224,12684107838),(1225,572013784035156033),(1227,32039855016569795229794345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ac1e180890aa9 0xcec011802b068a 0x90c3c582408057 0xac3e6815502c2) (w 0xec33a86c50d16 0x1b0426d85450e62 0xcec05586cd0c0a 0x15402d8939007e)) (q (w 0xee18082c48057 0xd041a183cb058d 0xff4011803a8157 0x15421183cf0e32) (w 0x15dc4a7402b8056 0xf3c37a403b8036 0x1cc617488708aab 0x1bec35482db0de9))) (q (q (w 0x24e428286e70676 0xe2237ac02b06ba 0x6b43e08007001e 0x112c46587c9092a) (w 0x18fc464835f0822 0x150c1dd852103f2 0x180c464884309ee 0xcec1ae86f506be)) (q (w 0x19d20d6c02b00b6 0xfc28981f98d2a 0xeac0c4438989ee 0x1804108867500c6) (w 0xfc312833b0e52 0x18142a1838902f2 0x24e401f81ad0d9a 0xae01584d700b6)))) (q (q (q (w 0xfc031c1430cb9 0x14142aa41ad8056 0x198432b86650713 0xd020d6c02b035a) (w 0xc841a04513863e 0x5b60b6825e8aab 0x68212fc8f311f1 0xcfa31fc179017e)) (q (w 0xc94269433f896e 0x1e2e0d588bc8deb 0x104a3e0c3bb11dd 0xedc2ec47c98896) (w 0x247c3584827874e 0x1cac23c85d9064a 0x1eaa421c6e7104e 0x2554241853d0786))) (q (q (w 0x136c36e80bf05a2 0x23cc421864711f2 0x210e33c86e70c56 0x21be31f805b0bf1) (w 0x21bc02d83790c15 0x16221bcc8c90a4e 0xde432d4589817e 0xde61d6873f06b6)) (q (w 0x232432d805b0361 0x6c61d6835b0e7e 0x1d7405684cb0321 0x1d7a305c1ff034a) (w 0xce426183171212 0x20a3afc7290422 0x20e0ce87cb0422 0xd122eec3eb0bb9))))) (q (q (q (q (w 0xffa041c0830786 0x54412043918722 0x159e2b3853c82a3 0x14f2437c02d10e1) (w 0x1ed611984990f6a 0x1a743da877907f1 0xcec30b863b0082 0xf3438a477986fe)) (q (w 0x1484274874a8e2b 0xce23a5c3f906fe 0xce23dac2d70986 0x1ed424c81e9064a) (w 0x185c479864104f6 0x1de439584790c76 0x185c31d86530d3a 0x5e4426856c8933))) (q (q (w 0x13ec35a469d8aaa 0x236c34e87fd009e 0x13e1fc838507fa 0x13c282852910dd) (w 0xc044a483f9070a 0x249a027c89b07fa 0x141441885298a26 0x1a76224889b007e)) (q (w 0x5e40c580d90bfd 0x13c43681cb0d3a 0xff4180894907f2 0x21e41c2886e809f) (w 0xfe4282804f07ba 0x226c1fe83011292 0x3661ee886c809f 0x23dc24c83cf009d)))) (q (q (q (w 0x13dc47b8520809f 0x148224cc04f07bb 0x1af41bf827b124a 0x126434ec3cf07f2) (w 0xea027c715009e 0xee1e685550f8e 0xe2224cc0bf020d 0x13c3bd864b0c7a)) (q (w 0xf7432943898396 0x12ac48883f887bb 0x1d24290847106fe 0x904108869d09ee) (w 0xe2402783dd02c2 0x1044149804087bb 0x1ccc27b88fb0a42 0x1104224876b0886))) (q (q (w 0x1d2a020c38907ba 0x13c1c48041079a 0x13e31f86dc8083 0x191c4218161130d) (w 0x196433043898082 0xf76020838903fe 0x5841c481cb0d35 0x10432383dd0cf2)) (q (w 0xf764ac88f88713 0x191c421816103b1 0x13dc29083bb0c12 0x1a6e02083890dce) (w 0x1fa406e857d011d 0x94a047c489017e 0x73c04786dd0eca 0x12ac241870503ba)))))) (q (q (q (q (q (w 0x210c0b084f70dbe 0x11c416886470d36 0x14841dd86090e92 0x1041c486e709ee) (w 0xb4624289568083 0x1d3a020c9390081 0xe26121823f02be 0xe822bec3030721)) (q (w 0x14c23643a19296 0x1bec236c57d0566 0x19f4236469b8d52 0x11b634d85470cde) (w 0x90a34dc8770df5 0x194a0acc1dd02b2 0x10431d85470076 0x12143a3403b87e6))) (q (q (w 0x19f42a386fa8d3b 0xfe41c2846c8e2b 0x168c10b83448e57 0x1cac43b869d0b16) (w 0xfe41fe83850602 0x954162472b9136 0x1d261a18053005a 0xf341e583c508d9)) (q (w 0xc04294446d8e56 0x226c01f85050e2a 0x11b41fe83f91272 0xf3c1f980410076) (w 0xec1e789488077 0xe141fc403b82ea 0xe143fe446d878a 0x1d82294c3fd07f2)))) (q (q (q (w 0x1c562d683890596 0x1832395c7610711 0xe82306c67d1192 0x25241a082e9063e) (w 0xf3c1a283fd07f2 0x141402d860d0036 0x29433243a1807e 0xe1443840a58cfa)) (q (w 0xfe44a4834505d2 0xc141c8438587fa 0x15cc018838512ca 0xc1602987cd0ac6) (w 0xc1400183cf0aa9 0xfc2828577014a 0xec1d0801b01ae 0xc7c398403b82ea))) (q (q (w 0xd041fe83f91292 0x15dc1e7869b068a 0xee01d801b0a0a 0x19ea052c4590f05) (w 0x1c8426943058886 0x136c1b781f702fe 0x2b40d641f789ee 0xec358436f8e5a)) (q (w 0xde601d8378870b 0x19cc1bc86b70991 0x3021bcc3850d66 0x208435e40c180aa) (w 0x72c469873d08e2 0xeb432081610486 0x90a1c8c379070a 0xb3c2a488350236))))) (q (q (q (q (w 0x58449f882110ba 0x190434386bd090a 0x1ccc28283910a8a 0x1cf21c8c379070a) (w 0xe860b083ad130e 0x19241d089070de1 0xde61c283790722 0xde401d835b0c8d)) (q (w 0x152635b85a08723 0x30412145738076 0x58401d86df0d26 0x11c404784aa8183) (w 0x72c0e781dd0a46 0x13dc0b086df0486 0x176417f82948c1b 0xc9c19282710b6e))) (q (q (w 0x2cc20a847108f2 0x82c4448523123e 0x304330860d0c12 0x15cc11c855b09ee) (w 0xec020862b09c2 0x172a060c27b0886 0x20d423b831f0e92 0x77442e84ab059e)) (q (w 0x77404781610486 0x5840ec8243039e 0x209c30482e70a92 0x1b7c02080c10776) (w 0xde401d85050d26 0xde2047c3910886 0x1b72047c08f06b6 0xde401d808f06b6)))) (q (q (q (w 0x232402d8608811f 0xeb43af40c18076 0x20820ecc03b0cf2 0xa2c1a242958222) (w 0xde6424872a8517 0xdda1c8c5530c15 0x1f2c3a38425067a 0x68406086e7090a)) (q (w 0xec33c872902f2 0x206405286b08183 0x198405681ff034a 0x30601d86790182) (w 0xce40aa83170499 0x1a4c358827b00aa 0x16c30483bb0dbe 0x55601d80d70182))) (q (q (w 0xde430483bb0999 0x9ec052840d10ae 0x1b7c34981af0d62 0x55433080ad0182) (w 0x19ca052c4430076 0xec0d881d904f6 0x24e401d85a10992 0xe440a140c1814a)) (q (w 0x2941d680c100fa 0x1cf426440c1811e 0x2941d687050396 0x23e060808f120e) (w 0x29636e835b0d65 0x1e8a047c03b011e 0x1af2060c4c5099e 0xeb438281cb0e7a))))))) (q (q (q (q (q (q (w 0x5560d6808e8287 0x105a0d8c8c110d5 0x554339855303fe 0x50a0ecc385075a) (w 0x72c1c281d9054a 0xeb427081b30362 0xe140ec823902aa 0x7dc48386bc8287)) (q (w 0x5541c8862300fa 0xeb40a1844f0baa 0x1f60478411070a 0x9c42ec829b0619) (w 0x17bc48f8327064a 0x1043238519005e 0x117c1b780970076 0x1044226827b0832))) (q (q (w 0x1f439681550166 0xee03e835b011e 0x10614b84530875 0x119423184470855) (w 0x23e1e983fa80fb 0xcfa0a1c0b90801 0x6820aac8b505d6 0x1e9421a41b18286)) (q (w 0xec33b41d9886e 0xd5435641f78cea 0xd6c1a786ae849b 0x197401f865e861b) (w 0xec01f85b2864b 0xcf611783468673 0xcfe445803f0fb9 0xa76249829d11c9)))) (q (q (q (w 0x91e26e83e9048d 0x149429184f70ab5 0x2860f180a086df 0x68c0bd80211299) (w 0xabe41b82af033e 0x84410e82470b89 0xdde0258676848f 0xe162c785cb08ed)) (q (w 0x96a1c8c44b0839 0x1b020f8c08b03e2 0x62a1fdc03f0076 0xfb4400440183b6) (w 0xec192441587de 0x3c09544178cbe 0x120204cc09d0132 0xd44311412b84fe))) (q (q (w 0x8441e78726898b 0x27404b84328993 0x25c07e841b0902 0x1941a64433813a) (w 0x146611284f280cb 0x1a8c19c84c50ba1 0x152600780130012 0x17c47085e50c31)) (q (w 0x10a22b9c0970136 0x1892214c42b115a 0x227a2a4c5490ae6 0x1c1c12a82b30706) (w 0xb24170891f062e 0x175c20f84710902 0xd44396827b0c52 0x3f402f80550b66))))) (q (q (q (q (w 0x25c00780090026 0x18d4317861f013a 0x13242ae853884ab 0x17dc31b84c303fa) (w 0x13a4275849d123e 0x143415a82e10726 0x107c23884810a22 0x3f41a8827b0c52)) (q (w 0x18d41f98103013a 0x65c0e58433089a 0x1fda261c0970136 0x130c312838b01ca) (w 0x95430c81970396 0x188c04e80970136 0x10ca072c5490c6a 0xd642e8425588aa))) (q (q (w 0x4c3c18625007e 0x27404b800f0012 0x956311825508aa 0x26c0cb40e581ca) (w 0x91c11f44c3812e 0x39431584c30396 0x95435183390ba2 0x91e0048013001e)) (q (w 0x91c30d87fb032d 0x141408180970136 0x5c02e86248207 0x5e0048013001e) (w 0x5a123c4410865 0x136c4144017898a 0x18dc05f83c30c5a 0x12cc27581a10682)))) (q (q (q (w 0x9ec2d84433896a 0x10cc2868471083e 0x25c0d28251081e 0x5c31481cb013a) (w 0x424081820f0c6a 0x3c009800901fa 0x65c04b809b032a 0x25c04d804b0b66)) (q (w 0x9543518103048e 0x27600780130012 0x2404e80170ba1 0x90a00bc00f0026) (w 0xd542d8409d82ca 0x7f438285b481fb 0x25c04d81970396 0x5c00780090026))) (q (q (w 0x241ad85b0802f 0x394315800f0026 0x25c02f8624812f 0x2400780170bb6) (w 0x13841b440098026 0x98c2cc82ae801f 0x24f2009c24102be 0xb0c15b82bd06a2)) (q (w 0x86c00940178012 0x25e41e88848027 0x26e120815f055d 0x127a072c0570ad5) (w 0x40e21d84350296 0x25d2084c4450931 0xb0c15e82b701fa 0x2dc07040fd8012)))))) (q (q (q (q (q (w 0x175c24184df087e 0x9cc07e88bf0a66 0x3f6004822d04de 0x170c1bf83d70265) (w 0x16cc3d983f90abe 0xf0c1f485d9002e 0xb0c15e80131096 0x3f42e28009056e)) (q (w 0x24138826f00ca 0x4e07e85c509ba 0x179c00bc4550ccd 0xd7c19f801680cb) (w 0x9cc282801681fb 0x9b413980fc802f 0xaf4161893d0026 0x199a07ec009056e))) (q (q (w 0x222c19c827304da 0xb0c07e86a30026 0x116400482b7057a 0xb0c15b82bd127a) (w 0x238c2ec40fd8012 0x24f4009888b06b6 0x2415b82bd0586 0x4c445804b0b66)) (q (w 0x2416182b7057a 0x24f4136827300ca 0x2415b82bd0586 0x9b400b40658a0a) (w 0xadc15e82c3127a 0x1e442d940178012 0x19400b86a30096 0x4c445827104da)))) (q (q (q (w 0x2415b82bd0586 0xcfc1af85e6802f 0x222c00b85c30672 0xaf4161893d0026) (w 0x1e8a009c009056e 0x11142f385d709ae 0x103c00984410892 0x9bc161827301fa)) (q (w 0x4e00482b7057a 0x1bd200bc4b30685 0x24e4380406589fa 0x3ec119820e81fb) (w 0xc441554133837e 0x6fe3be866682cb 0x576333815d0831 0x6c41b87290005))) (q (q (w 0x9561c783fe848f 0x98e36687c30e01 0x11602482f70089 0x1b32024c05511f9) (w 0x147c3d1426f86a2 0x9be13786bc84e3 0x45608d81150485 0x22cc139c57711f9)) (q (w 0x4d402a81e303a6 0x5e439481a10f26 0x1bec06b80ad0cda 0xec381809f0d52) (w 0x98c13786db0d9a 0xaf60e98142856f 0x6843c980a100aa 0x1aa437d866d02f2))))) (q (q (q (q (w 0x194c01d8703013e 0xbde14d82aa8587 0xc460f284750a21 0x12b423989650611) (w 0x174c2dd84910956 0xbbc10b85a70b4a 0x4d41a180bf01b6 0x91c2aa8321126a)) (q (w 0x238a10bc02d0006 0xd6c37382478726 0x1dac01786bd042e 0xadc32982c3030e) (w 0xec38186a90df6 0x98c13786db0d9a 0x98e2088390842f 0x90215bc1ff0f29))) (q (q (w 0x238c32f42c38946 0xd941c5865b06b2 0xffa19cc3f30662 0x2a1b2c38b1072) (w 0x1a148c2990522 0x175402085db0ffe 0x1044035896309be 0x1e22088e90fc6)) (q (w 0x1062ff880f0689 0x1e3419283590cb5 0x13c43f242998cd6 0x168c2d2858b111e) (w 0x89e11388ba864b 0x25a1c8c17b0285 0x8ac3c340978b1e 0xd4432d440f844a)))) (q (q (q (w 0x12461ea89768867 0xffa003c007082d 0x100c330837f05fe 0x12ec18e81b08807) (w 0xc7610e840e8363 0x19a2207c22d0a61 0x1e2828299000e 0x128e24185b90d21)) (q (w 0xf5c33683d51046 0x195400385fb01b2 0x141414c8669082e 0x130c1c683fe8987) (w 0x19a420b83510cba 0x1982261c5050532 0x100c26184c586aa 0xa64334841705fe))) (q (q (w 0xd5420b44038a0a 0x130e28282990cd2 0x25f212fc4dd04bd 0x1f52264c52109d2) (w 0x128c26480d9071a 0x198430c825f0cda 0x105c1a8865d0986 0x195428282990cd2)) (q (w 0x19b425188448993 0x1984264854709e3 0x19a420b86550986 0x132640085050532) (w 0x121421580b701dd 0x38c336825103e6 0x151c00c85230cc6 0x131c20684110842)))))))) (q (q (q (q (q (q (q (w 0x117c13c85ab05ca 0x19b200cc00708f2 0x20ea071c5470faa 0xf0c1ea866d0312) (w 0x3641c680e30abe 0x105c1a8865d0c32 0x195428282990cd2 0x38c39c84f081c7)) (q (w 0x19a420b82bf0caa 0x6426485050532 0x100c32a84c30cc2 0x151c26e88f48033) (w 0x3be1bf87d481c7 0xef40f9c55f0bf5 0x13dc07183c3082a 0xd4432e80ef0cda))) (q (q (w 0xa6433484170c32 0x131400c86550a0a 0x141414c8669082e 0x3be2a3825e8033) (w 0xd4421c81f30cb9 0x13dc07183c3082a 0x195420b86190a8e 0xa6433484c30cc2)) (q (w 0x1c24c41f38a0a 0x198c22c863907aa 0x130c3308019089a 0xcda00cc1f30cda) (w 0x124400c41f38982 0x19a420b83550cc2 0x4a128c5050532 0x9c02680c100d6)))) (q (q (q (w 0x2004194879709a6 0x113421d849308be 0x137414b85b90822 0x141414c8669082e) (w 0x15c4a7402789ee 0x195c4aa80bf018e 0x13dc48783510cba 0x1c20b83550cc2)) (q (w 0x19b401386630032 0x141414c866904a2 0x7b40dc8600804f 0x84411f824102be) (w 0x1dc01b84150a82 0x122448787a90bc6 0x19b433184dd09ee 0x9c24184a30b72))) (q (q (w 0xd541a886610cba 0x6400384170cca 0x1e28282990cd2 0x1044226814b0875) (w 0x126c24f84df052e 0x9e1ea840e8033 0x247a01bc6a7066d 0x44c120404d864e)) (q (w 0x1ae10e82af054a 0x1e22060c4fd0381 0x13dc29d86d5029a 0x5561748154829b) (w 0x15a20e0c05b0c0d 0x1a2a10ac21f042a 0x9b2128c6a50076 0x4a136c41d0b36))))) (q (q (q (q (w 0x1eba136c26d0166 0x2c423e42a58652 0x124c032801085cb 0x190c01f864480cb) (w 0x103614184188807 0x197a207c7330d71 0x105632e86690096 0x1086364803f0dad)) (q (w 0xa0c206807304c5 0x230a039c44b0822 0x140a16fc2e305be 0x1d62171c717020a) (w 0x8fc2888131059e 0x4c646b885f0486 0x4a206c02d0f99 0x66405981930302))) (q (q (w 0x10ee00485c08873 0x23ea23ec1b7033d 0xeb435544918886 0x11fe1de847e8933) (w 0xe12085c3b50215 0x9a40d8438588c2 0x4c642d81308363 0x1c3c1a182ef058d)) (q (w 0x12c221831900ae 0xcdc42d831284d3 0x11860ef82ae858f 0x4a038c54d00e1) (w 0xdac287400b8016 0x9a433b436b89da 0x107224dc6810cea 0x11f213ec44d04fa)))) (q (q (q (w 0x11343a241b98372 0x1b0a23ec4df0822 0x90a24fc03f0076 0x155400144a383b6) (w 0x46c23988588983 0x130e287850b0372 0x1316328803b0c85 0x1582263c3610d75)) (q (w 0x2fc38d44c9892a 0x1b840744447888e 0x3a60d280ad03de 0x131c269c2690dfd) (w 0x1445044f18b26 0x40c3d182b50a3f 0x13c438741038822 0xc6402b80aa89e3))) (q (q (w 0xc661e687aa8157 0xd0a0b2c27902c9 0x199c170891f062e 0x13c4365827b0832) (w 0x104414382970db2 0x57613d815c8a63 0x59430e45338822 0x1c0c2fa82930f2e)) (q (w 0x2dc208837d005e 0x137c138865108fa 0x104427084d30db2 0x57436541658a62) (w 0x576208853102ca 0x1f342b689650a51 0xf4c2d741658006 0x14a600d806a89a7)))))) (q (q (q (q (q (w 0xacc12ac7fd04a9 0x14c62ab83cb078a 0x10aa161c7850585 0x198205dc4890176) (w 0xd641b087350672 0x197219cc4e10cb6 0xce414c45498866 0xce6072858c8533)) (q (w 0x19822abc0c30345 0x14cc1ad82870e32 0x197c3348415082e 0x13dc2ae45698532) (w 0x4c609883fe8ae7 0xe3c1fb82cf0a15 0x1c642aa8266859f 0x1c32d4593879e))) (q (q (w 0x8a40db80968b33 0x1994287850b0236 0x1c335838b0cae 0x167423440978cb6) (w 0xcdc163823704ee 0x8de25984ed09de 0x2dc05f847d0cc5 0x8dc04b81a284ef)) (q (w 0xa6433488e90cca 0x9dc003866b0716 0xb1a04bc6390cb6 0x8de4b5850b0966) (w 0x15fc2c3859f0e25 0x129c06e86f90af6 0x25c1fb8301046e 0x19ac1c5827706ca)))) (q (q (q (w 0x195c332865b000e 0xa64334863911d2 0x198432e88e9082a 0x17fa04bc2990cd2) (w 0x14ca13bc0bf079e 0xa1c13b8663089a 0x10cc32f865b0a0a 0x11342b442c78c72)) (q (w 0x196c16385890cc6 0x25c31c84330cbe 0x166433588e90cc2 0x19aa04bc2990cd2) (w 0x1e33080070e3a 0x196a163c3c70a29 0x10440204007800e 0x196c331845309b6))) (q (q (w 0x25c1e583450512 0x1e33080070cda 0x16b42c185930599 0x94259831f059e) (w 0x17fc39383450682 0x25c06b86570cca 0x105c3358661000e 0xf3c14c86690676)) (q (w 0x166433540078cc2 0x197c33085490f66 0xa5c0f94041800e 0x25540d086630976) (w 0x129442084590042 0x196c17f86570942 0x214c1758057012e 0xd94332838b0082))))) (q (q (q (q (w 0x10cc32e85990cd6 0x8dc003865f0cc2 0x1041b2885305d6 0x19742cc866b0716) (w 0x1984003865f0866 0x10605b847c800f 0x25e10d84610e09 0x19a432f826900c5)) (q (w 0x196a031c0070532 0x1e003806306aa 0xaba031c2bf0181 0x14ba060c23f03ba) (w 0x19fc00341dd845a 0x8de49287c083e7 0x222a0f7c1ef000d 0x1a14cc3a30762))) (q (q (w 0xfac44541ff83fe 0x116435d42cd87ca 0x652074c63501d2 0x3a405b81a102ee) (w 0x3a605681a50076 0x1bba0aec44d02b9 0x1b9436c815d04ee 0x1aec328835b06a2)) (q (w 0x7ec0b8825c82bb 0x136c27e853a82e3 0x9de1c686ca83f7 0x1f92167c22910f5) (w 0x5f41c8431f8ee6 0x1b6427886ca8723 0x10561f6806287ef 0x4fa20bc9390d7d)))) (q (q (q (w 0x4ec24780c50fde 0xf3c3de44338456 0x4d446f446191fa 0x123e0bc87290342) (w 0xba401185930589 0x235438c83fd1292 0x9a436642c5879e 0x9a430242e98db6)) (q (w 0x3a40ae44a18c0e 0x1812074c6d907ee 0xd320aec38b0726 0x127c36842918522) (w 0x12961fd86ce893f 0x1044131812b0835 0x233a095c0b50896 0x2cc0e344a78aa2))) (q (q (w 0x199c24082850836 0x3ec06882a1056a 0x10440ec8437086a 0x28e02a80a281a3) (w 0x20fa0e3c4c70dc9 0xf940fd42a185f6 0x10d601f86ce87cb 0x71221bc7f30ce9)) (q (w 0x16521bac50106ea 0x77c2c744c78a96 0x181401f860689db 0x14ce30781928a03) (w 0x248a2a4c56d0a61 0xd6435845338a66 0xeac1de87dc8ad3 0x1aec0d686ae8aff))))))) (q (q (q (q (q (q (w 0x160e02f8006835b 0x108c1b080ab0dcd 0x23fa055c6bd0db6 0x22a42b7451f8a3e) (w 0x112c20884d70ed2 0x2ac1ac86bc8adf 0x85e10b872c8157 0x2ae35e80ab0d9a)) (q (w 0x22721e2c3c50a25 0x662289c007034e 0x7ac39b45878f2a 0x166634a859589c2) (w 0x6c29882cb0b1d 0x1b122cec8810b37 0x167435a835f120a 0xd7c35d459d922e))) (q (q (w 0x20bc2ce83f70b3f 0x11442ca8599000e 0x2ac26380ab0676 0xa940e18050898f) (w 0x10d4360405187da 0x67c1c881a28387 0x124c41942a58036 0x6c0f182bc8723)) (q (w 0x2aa0c5c18b057b 0x1f4435044359272 0xae403945958d8e 0x16415e406580ca) (w 0xaf6218826280e7 0x22042cd81df0ef5 0x166632186c50863 0xe94005c0110015)))) (q (q (q (w 0x2a008c3b30c66 0x147c068400b802a 0x4140ec40158822 0xae40e282e30a06) (w 0x104400988a10302 0xaf2082c4d70206 0x40a0ecc44b0822 0x6340e284c905c6)) (q (w 0xae419781d90162 0x23fc0068099002a 0x135c22584110352 0xec40c78524838b) (w 0xcfa15ec79908f2 0x1884290849709f2 0xe8c28b88a685c7 0x230c0c6818f05c6))) (q (q (w 0x1d5c15e828504c6 0x23fc0068005038a 0x112c26b80990822 0xfc35740998352) (w 0x139404c80d10d5a 0x112c00384d70352 0x11bc21b409986c6 0xae416f800d00f6)) (q (w 0x34400a82a10906 0x71c3d384eb0206 0x153c20484050156 0xd8c04c82011226) (w 0x56225800709ae 0x2661b0881b0c8d 0x264068c7a7000d 0x541b086790386))))) (q (q (q (q (w 0x541ab8568802b 0x2662288768802b 0x63624983ef0f11 0x1dda04cc4d70131) (w 0x5600a818f86ba 0x5422584130869 0x161c20d41c3800e 0xa7c08280b303b2)) (q (w 0x152c081c1030692 0x1044225856f0aa2 0x1b3c1a9835911e2 0x69c26b84230386) (w 0x205a082c007002a 0x203408241c3850e 0x560038015034e 0xfcc26b810306c5))) (q (q (w 0x112c2098411002a 0x1c0d382010aa2 0xfdc1ac86ba8207 0x7164828014820b) (w 0x13840e285990e6d 0x1c0558413002a 0x1ad42188640838b 0x714198835f0e6e)) (q (w 0x5400384e10826 0x34449c844b0156 0xd7c02341c58a0a 0x34628280d0808f) (w 0x40c33981610f61 0x11c06886410c06 0x17430341c7838a 0x11c0e383590d7e)))) (q (q (q (w 0xd6435a41c7838a 0x1d3c12041d98da6 0x245c490801b0b5a 0x40c339820182c2) (w 0x5406880470c82 0xdf2142c1c503b2 0x4c14d87e7016e 0x104c0fe875b0156)) (q (w 0x19141008677034e 0x1c1428359024a 0x54068844b0822 0x8060e281d9038e) (w 0xa1632083590c89 0x16340f3821902a1 0x125405541518b2e 0x120c0da8519021a))) (q (q (w 0xc6c462896a836b 0x5420f3c0150402 0x2c401680e5036a 0x6c23884750836) (w 0x112c2088009000e 0x7640e380771196 0x71406888c7050a 0x1a400940d1802a)) (q (w 0x7c059826b05c2 0x230c33382e5021a 0x9d424a826504c6 0x13ac19b80ab00ae) (w 0x72c068850b0966 0x14140048007118e 0x54465844b0822 0x1a60f382ad038e)))))) (q (q (q (q (q (w 0x11c35683590d7d 0x2cc1c580688167 0x24f2034c015038a 0x824086843d00a2) (w 0x1f6c05580d3092a 0x104446581030eae 0x2400a800709ae 0x1a419881050896)) (q (w 0x146003856f06b2 0xa1201bc265006d 0x14425386770fae 0xfc26b80070896) (w 0x3460348331020a 0x13942a180ab0502 0xcc408280070896 0x5fc1ba410380d2))) (q (q (w 0x1254310810d0016 0x2ac3ab845f01a6 0x26406884111196 0x112c02886af0206) (w 0x1c1988105007e 0x1460348009002a 0x5427081750e6d 0x2ac3e480510166)) (q (w 0x1440598939000e 0x1462cf8104802b 0xac034c05f0165 0x5204cc015030e) (w 0xdcc00540ab80be 0x13dc2a1843d0a42 0x34e02f86be81a3 0x40e1d583bd0015)))) (q (q (q (w 0x4161d383b70015 0x120c48a41518312 0x1b0432188cb098e 0x264028835f06c2) (w 0x54069801500be 0x6820dac35906be 0x14404f81790316 0x2ac36281b50132)) (q (w 0x62e00a805506be 0x98c15188ab0fcd 0x62e00a81790316 0x256a055c0ab0165) (w 0x6d60c5801506ba 0x1920e2c1db0ef5 0x3ec3f3839705f6 0x1409580ff030a))) (q (q (w 0x3400a81870132 0xcec0c5844b11fe 0x22ac26b84110156 0x1ab41ae86b11196) (w 0x540bc80d700be 0x60c26340058316 0x1432081b50d62 0x16055818b0896)) (q (w 0x1432006c2230e51 0x1a00ac1e306e2 0x7f400340658352 0x2ae0d380068133) (w 0x191c01f89050ca1 0x4ae142834b112a 0x13120c1c4851089 0x4ac3278645048e))))) (q (q (q (q (w 0xd44320418580ba 0x61602e8643030a 0x24b41de825f03d1 0x100c2a386170e7e) (w 0xf740f4418b9192 0x13742a383bd0756 0x23240c580070806 0x7f42c1418b87ae)) (q (w 0x130c01087de834f 0x15c41e869f129e 0x214c175838b00be 0x19041a886430f66) (w 0x194411c864b0c7a 0x194c0c285f90316 0xf3c2aa82c48353 0x62c328864b036b))) (q (q (w 0x6142fc81a90c8a 0xd5432041858ca6 0x6a613486450317 0x614323835b0c81) (w 0x6140d48646838f 0x71c321812b0c9e 0x3140638338830b 0x6a61348642818b)) (q (w 0x71e0c289390c89 0x71a0ecc0270309 0xd4432241e786a2 0x9d4485833683fb) (w 0x7c32383170556 0x9c43d183550522 0x190c30b864b0c7a 0x137c14b844103ce)))) (q (q (q (w 0xad417a82fd0822 0x16e400c82e7057e 0x149c095864f0922 0xee40194019830a) (w 0xd6c0d4864e8067 0x60400341a986c2 0x123443284ac8303 0x1bdc01d86c483cf)) (q (w 0x22e408887c48403 0x4560eb81150486 0x1a09dc13b027d 0x29c003413f840e) (w 0x6460c88006814f 0x1a0cac195000d 0x65c00341938326 0x6660cc8006832f))) (q (q (w 0x1a103c709000d 0x5fc00341a5834a 0x7d60fa800682ff 0x1a056c0ad000d) (w 0x61c05a40b18162 0x8261058006816b 0x1a105c1870fd5 0x2074003425f9032)) (q (w 0x996338800684c7 0x1a140c73f000d 0xf4003428790e6 0xa463ae8006807b) (w 0x1a14dc697000d 0x233c00342a190fe 0xab620980068547 0x1a15ec989000d))))))))) (q (q (q (q (q (q (q (q (w 0x924003411f823e 0xb163a680068493 0x1a16fc805000d 0x219c00342e38fb2) (w 0x496092800685cb 0xaa173c60b000d 0x1884003402b830e 0xade15b800685eb)) (q (w 0x1a136c26d000d 0x226400342fb8872 0x3a60748006865f 0x1a0b8c171000d) (w 0x61c0d643398a66 0x6b62ca8006830f 0x1a1a4c4a7000d 0x1436140078f3e))) (q (q (w 0x104413e434b8d92 0x128402e86be84fb 0x1b421b9c3b506e3 0xbe417e8109087e) (w 0xc2c3e9840b0786 0x11e423d833f05ea 0x149412486450c52 0x13e425f81ff0d12)) (q (w 0xa0417485530522 0xd9a084c37301a6 0x1282084c10909c2 0x1afc084808b00ba) (w 0xbd604583708213 0x32400f82650ba1 0x1bc1ed858b0b02 0x1f8425081a7040e)))) (q (q (q (w 0x4e417984bb00ba 0x14bc385819f0346 0x35c35f868f0da6 0x47c17484eb034a) (w 0xfdc31482f501a6 0x47c174822d0212 0x32631482f501a6 0x1a3c369878508d5)) (q (w 0x1c2c1f180c90c8a 0x4241fb86bf045a 0x81e039879c823f 0x8e4132c05d0f0d) (w 0x81c0dc811b0da6 0x143c3d6822d068e 0xfdc36984eb023e 0x32432286bf0212))) (q (q (w 0x191436982a4823f 0x142a103c11b0192 0x4241fb82070e4a 0xacc2248802840f) (w 0x5f43c381130ada 0x2e4394819f0372 0x1a3c3698239017a 0xe541c380c90c8a)) (q (w 0xfdc10383990a12 0x81e0d186bf0212 0x1c9428684750549 0x4241fb86d3040e) (w 0x6c2103c0c90c8a 0xb5404a41b18446 0x143423a81b1097a 0x141c3b182528363))))) (q (q (q (q (w 0x1b4422481b109d2 0x1b4c05e80bf0336 0x66e0a782110d1e 0x15ea0d8c4490df9) (w 0x5f428681b10a56 0x53c0cd81a1096a 0xe64250809904ba 0xbd408483f70d1e)) (q (w 0x153406486450d7e 0x81c108811f05d2 0x39423a858c8337 0x13bc0d080bd026a) (w 0x66c2878511096a 0x4241fb868f0da6 0x81c06486450d7e 0x25419984bc81cb))) (q (q (w 0x2fc27780910a1e 0x2840d08143017a 0x1b4c072817900b2 0x1afc08483f70d1e) (w 0x210202cc0c90c8a 0x12bc255805705da 0x1cc13284490236 0xe441f2888b0592)) (q (w 0x2f405f81350da2 0xfdc34786d30472 0x32432286bf0212 0x72c12e814f036e) (w 0xbd4103821100b2 0x1ce08f82e90a9a 0xb408b831510a9 0x5f402e844901ba)))) (q (q (q (w 0x53c03981a102f2 0x1640e581b704ba 0x1afc17a868f0472 0xba42a680c90c8a) (w 0x1661038211023e 0x1ce1d483b90015 0x18e03a878f00c5 0x14ea03ac4550d5d)) (q (w 0x13dc47988f901a2 0x154431486db0eaa 0x2fc0a480aa8123 0x1436881ab0c8a) (w 0x1d603a84e6812b 0x1b42064c35d01a5 0x3463aa80050306 0x32606880c90d9d))) (q (q (w 0x18c203ac09500ea 0x12ac12781b710ca 0x202c46c87bb0b7e 0x14f2068c4eb0582) (w 0x37626d85410ae6 0x3961a5803f0da1 0x4260bf81f5032d 0x13b208bc2630839)) (q (w 0x126439e411f83a2 0x7fc366819b8bba 0x6c6361802b1272 0x1b343a8854704b1) (w 0x69449c86cd0392 0x7bc37086bf03fe 0x1b1404b41c98c4a 0x7be01f84f083a3)))))) (q (q (q (q (q (w 0x1e72103c4a10c21 0x1fd209cc139027a 0x9c367413d82fe 0x8ee0a9823a849f) (w 0x1b8a129c1770341 0xd4436b835b11ee 0x1b5c18b81d484cb 0x17c4132891f06a2)) (q (w 0x996403859283ab 0x1a72145c28b0a91 0x7bc26242ed879a 0x71e1a781c685e7) (w 0xbcc31e864b012d 0x71c31d834f0c8a 0xbd60588196838f 0xbcc31d871d0309))) (q (q (w 0x191c0ba81c70c8e 0xee442341c7838e 0x19040e381fc85e7 0x7f6095864e838f) (w 0x17c14d41c7838e 0xa3214dc1c70c86 0x12a41788303064a 0x17e217cc443090a)) (q (w 0x148c0ff820500c2 0xa6c32382f908e2 0x1f9418f84e9004a 0x4ac3278443020e) (w 0x71c321863d0c96 0x12ac08d823c80c3 0xe431d410782be 0x13640f7865100c2)))) (q (q (q (w 0xbea01cc1c70c86 0xc4104801f0366 0x71c32184e100be 0x19443fe8575003f) (w 0xfe41fe87b30702 0x192c2af85f90f8e 0x6140e386430c7a 0x191a01cc1fd0072)) (q (w 0x193a030c0390316 0x1843228269112a 0x71c32180390c8e 0x13ac14d86508073) (w 0x1ecc321406189d2 0x8b4070412b838e 0x71c201847d016e 0x120c40540e1830a))) (q (q (w 0x38432881850b72 0x57e134864481c3 0x190c002864f01c2 0x57c32740e1838e) (w 0x62e0e38643000a 0x434194806d0edd 0xa4c29a847b03d2 0x117c002855b06de)) (q (w 0x185c106832d0822 0x62c23e85b90296 0xe4324844d01c2 0x191c2af85f90c82) (w 0x4ac32881c70c86 0x19040c583550c8e 0xd3201cc0390c92 0x10441e1832904e2))))) (q (q (q (q (w 0x1b614b844d09be 0x117c0f4829d11a1 0xd54323844d0822 0x1932036c03900da) (w 0xf1c1e887ad0582 0x61400c84eb11b2 0x190c1c5863d0c96 0x134419c4019838e)) (q (w 0x82c13881b3069a 0x191c03686510032 0xa5c1aa84830296 0x185c22685b908fa) (w 0x137c20880390786 0x19040e38643000a 0x79c09781008033 0xf8c01c406d890a))) (q (q (w 0x38419e822681c3 0x1214068806f08ea 0x71c321863d0c96 0x38627580190c92) (w 0x163c1ed83e30565 0xb0403781b7045e 0x46c31e864b090a 0x3843d684eb0a1e)) (q (w 0x38600c86490072 0x161425885a30851 0xdea080c4f30a5e 0x41c080806d0a3a) (w 0x772036c4850442 0x1214036863b00c2 0xf541ed83e30c8e 0xe431e864b01c2)))) (q (q (q (w 0x18600c86490676 0x18603080190921 0xcec03082850c9d 0x71c491864280c3) (w 0x1244487801e80db 0x221c328857509ee 0x18f432583ff10a6 0x71c321806d0ca6)) (q (w 0x1840c2863b0032 0xd5432383590c9e 0x84221842c803f 0xc4c19b84b70046) (w 0xc0c010c2b305aa 0x192c1e4801f07ea 0xd5432380390c7a 0xd6432781c70c86))) (q (q (w 0x191a00cc0190c92 0x6401c835507a6 0x71c321815f0c82 0x30c3c3401983fa) (w 0xfc200fc1b90346 0x15c2b286270086 0xffc0e386430c7a 0x18ea00cc01906fe)) (q (w 0x190200cc01903b2 0xe600c86470352 0x191c01c83550c89 0x1b3200cc6410032) (w 0xd5436d803f06b6 0xd841ad84208073 0xcc401f80588087 0x23240e0828080c3))))))) (q (q (q (q (q (q (w 0x257a036c059075a 0x159a061c28107ae 0x124405f89550906 0xfac4af81c90032) (w 0x108c2a983b50932 0x1b4030803b0362 0x30c1aa80390086 0xe4021806d0076)) (q (w 0x24e402c403986aa 0x108201cc3550072 0xd6c1aa803906c2 0x70401d86108073) (w 0xd74045804380b6 0x25642174061869e 0x2584040853f0012 0x10c11b8067040a))) (q (q (w 0xeb41a7835d00c2 0x10e01c895b0aa6 0x1aba030c0390d59 0xd7407e40678072) (w 0x7fc3b880670076 0x1841a780610086 0x92420382e680c3 0x37a036c0430aa6)) (q (w 0x30e0308039076a 0x6401c808d0fd9 0x58c25740e180da 0xf9c20582ff061e) (w 0x11e4005840f01c2 0xa4429284f908e2 0xd5c03680190186 0x10c0ff80390aa6)))) (q (q (q (w 0x18401f80668073 0x9dc30940398072 0xfc36d404382ba 0x1cbc36b40618d9a) (w 0x82402e850080cf 0x2b400c406d8d7e 0xad415f83c08187 0x139c06482c481c3)) (q (w 0x254102855108aa 0x18a408583bb06c6 0x13a400e40c9812a 0x32439c85210db6) (w 0x18a4102810b0d9e 0x2542a880050da2 0xfe41c680b2803b 0x1d204ac73905b6))) (q (q (w 0x1b3c04a81ff0aa2 0xfe200ec01d0c0e 0x7fc048852705b6 0xdfc367855100ea) (w 0x19da00ec039003a 0x7600c801d1036 0x1d600e80651179 0x1d403680ad0579)) (q (w 0x1b63df801d00ca 0x7403280ad0331 0x98c22b841a80eb 0x1d428d80ad00ca) (w 0x76034801d00da 0x1a606988c90381 0x62036c0c712a5 0x2640cc407581e2))))) (q (q (q (q (w 0xa0417088688123 0x133c0c9409583fe 0x2ce2658192815b 0x1704086881f04b1) (w 0x3c61e786c08193 0x1e2a07ec3df0681 0x40600c84d50a96 0x62083c4570031)) (q (w 0x6dc27940ed81da 0x4ae1c983fe8217 0x4be00d81d10d95 0x15043ac8483112d) (w 0xc0c1fc83c30792 0x2a0aec3ff0602 0x15fa0afc3ed07de 0x7bc12841638776))) (q (q (w 0x62e0f78200830b 0x3920d4c3e90599 0x137420a40e5893e 0x63626d818c8363) (w 0x2ea071c4f701c5 0x118c46640bb888a 0x71e222823a8373 0x3720e4c00904d9)) (q (w 0x5bc00c40dd800a 0x29e053801882df 0x620b4c1690031 0x116c00c417382e6) (w 0x766227801883a3 0x620eec4590031 0x6ac00c41e788a6 0x6960d280188357)))) (q (q (q (w 0x620b5c16b0031 0x33400c40cb8196 0x33e0678018819b 0x62054c0a90031) (w 0x19400c40af815e 0x39e073801880cb 0x2d200cc0eb0031 0x35c0d940b581ae)) (q (w 0x3ae1c1882c81af 0x2d20d9c0c30839 0x2d620e8419024e 0x14420f4c7911055) (w 0x27c20f84710f22 0xdac09841e983d2 0x24a098c3ff05d6 0x23a049c4f9040a))) (q (q (w 0x11e41b7408f8602 0x14f4264853a83fb 0xd0c21281488403 0x24e435e420b896e) (w 0x392106c6af0a9a 0x88619d802b0076 0x1b72113c03b0d59 0xcb2117c0bf08fa)) (q (w 0x23e412e8103028a 0x1b020a2c20505ae 0x67a11bc05f06a2 0x3b211dc22d102a) (w 0x139a06ac07501aa 0x3bc2ec423d820e 0x926252862b012a 0x2a0a8c18d02a1)))))) (q (q (q (q (q (w 0x19d2128c3b10746 0x69400342598072 0x9b604681ac800f 0x125408680a90ff1) (w 0x7ec29e84ff0016 0x9c620880090a76 0x2a0b8c08d02e1 0x106a13bc39107ca)) (q (w 0x1d2054c47b0152 0x19d2093c123024e 0x44c0de428586ee 0x6c10d809a837b) (w 0x95e1b682568523 0xa5e33986b50521 0x53214dc6e90521 0x10ec12d425184a2))) (q (q (w 0x21c2f7425b82de 0x8641e8020856b 0x22c04c825b04c1 0x17c06f81a50a9a) (w 0x22e356800f052e 0x7e212dc301116d 0xb542d441f980be 0x11942158429018e)) (q (w 0x6c02582b108c6 0x1b7c14842618522 0x986130829a857f 0x1f340cb80c704a5) (w 0x20f412d80570b5e 0x17406c89210036 0x1a0c061867d0cf2 0x248401040c78cf6)))) (q (q (q (w 0xe2c33d867d011e 0x98433c801b018e 0x1b4c148402183f2 0x31e142804b011f) (w 0x36620d84cf032d 0x8604583550041 0x9e40fcc1270901 0x30c0ee81b30836)) (q (w 0x8601080c684a7 0x84221829b0609 0x19d436282908043 0x86415740218042) (w 0x110c0d7837901e6 0x3b401480d4818f 0x6c4486800a8053 0x986004854701de))) (q (q (w 0xd423f80450015 0x97421d82310466 0x151c0048173010e 0x240c3674035840a) (w 0xd5402c40458dba 0x9a402c423184d2 0xa160ff82608467 0x69404c825f04a5)) (q (w 0x5cc03a42538186 0x1a7c02e85de82e7 0x94c0b987b90086 0x22c0ee80c3050a) (w 0xd54010805f034a 0x21407442538116 0x181c42983ff0132 0x12c2f6805d060e))))) (q (q (q (q (w 0x2160f586d08097 0x7740b9804b0886 0x11402f81a50186 0x8cc045802104a6) (w 0x1e4a022c02104a6 0x72c13c84790f9e 0x3bc13081b10016 0x1b2025c0090a8e)) (q (w 0x5e4036c1a104b6 0x1b141c1838f00aa 0x77402586cb0d16 0x114361808b0042) (w 0x240445880a283d7 0x74c24740a382f2 0x7ac48080550146 0x1a2c362804b0d96))) (q (q (w 0x1b0c0bc86c103ba 0x12e0458021008a 0xdfc01a869f0bd5 0x842a383d70126) (w 0x6d43654035808a 0x257402286c5006a 0x114360804b0d7e 0x95c25c839c806b)) (q (w 0x24040e988b28097 0x109c02a804b0146 0x82c0d081350512 0xd5435f87290106) (w 0x1a2c362817900b6 0xfcc04586c30886 0xd412c86cb0a9a 0xd602280210472)))) (q (q (q (w 0x3c4022c94904c9 0x7ca049c6c10d8a 0x3540cc80ed0196 0x240d281dd0186) (w 0x8601080350116 0x4c01ac0af04f9 0x2c08683290f36 0x10440f3845f0152)) (q (w 0x22e23e80cd019e 0x24341f681030781 0x2427180e30312 0x11f2051c547031a) (w 0xa4c04540af9156 0x22e0f384db0822 0x9d438840cd8012 0x30c20d841d08e2))) (q (q (w 0x5fc0c840d58822 0x84066800e831b 0x3360678012801f 0xa420f5c47d04fa) (w 0x3c34182538dee 0xe2c0ec80d4801f 0xfb411a81fa81ab 0x120400580fb01fe)) (q (w 0x106c0d9829d05ba 0x8420881d90186 0x3c282855d00be 0x23c33b400f89c2) (w 0x8406a800f03de 0xa4433c400f80be 0x662007c00f0dbe 0x106c20e82dd056e)))))))) (q (q (q (q (q (q (w 0x69420881d90186 0x8402f800f01ab 0x107416e81f8801f 0x69420880c30836) (w 0x35401040fb83ce 0x15142ee825081ff 0x22aa0f3c3e909b6 0x4a40cb801902ee)) (q (w 0x107416e84810246 0x10440ec80c30836 0x8400481e70042 0x6a2094c00f00be) (w 0xa6409b814d08f2 0x136c00485450bba 0x3e00782690042 0xfdc369868f012d))) (q (q (w 0x4a424d8269001e 0x8402f80d509c2 0x1b040ba86be801f 0xc041e583fc8253) (w 0x4de236857d0e2a 0x1ca40d08055059d 0x6a6211814d82f2 0x5e401080af0d59)) (q (w 0x4d423040af801e 0x1afc39480550292 0x842118179015e 0x79e00786c10d16) (w 0x3c0f3869504b1 0x5e4101840083f3 0xe440ec827083f7 0xf0c0fd86750a9a)))) (q (q (q (w 0x942598345002a 0x52409a88fd0f42 0x1afc394821100aa 0x5e40fc86cb015e) (w 0x1b1401084db0846 0x5600781e70d16 0x84004808b0d59 0x25c365408b801e)) (q (w 0x3c34586c50116 0x22c07f86748117 0xa02045c00f002a 0x4a2057c67511ee) (w 0x19d2045c00f0116 0x3c010808b01aa 0x23ac0cd408b802a 0x4bc007808b0042))) (q (q (w 0x3ec35640ff801e 0x22c07f867504b2 0x3e00a800f0042 0x12aa00ac0690ced) (w 0x120c2e3885d0552 0x1a640188908043 0x4e40a982290275 0x117a045c1790172)) (q (w 0x3a05cc411089a 0x8443140fb9036 0x9040ac8211042a 0x87c0f6402182c2) (w 0x218c24184ab0236 0x1dec1208211036e 0x3c19a844902c2 0xe1207fc4f700be))))) (q (q (q (q (w 0x148c070849d025a 0x218c24184ab08e2 0x9040e581cf0422 0x1dc2be877b02b2) (w 0x3c224816101fe 0x564161407789ee 0x58403b869301fe 0x7f203bc00f066a)) (q (w 0x1384070c3f906fe 0x3fe3bd81cb0472 0x16ec01788030611 0xb0c3c281bd0236) (w 0x11243bd81610d26 0x57c16480ff0253 0x3c19a80770786 0x11dc2e4831a80ef))) (q (q (w 0x12ac180811b106a 0x20f44cb40ff8e82 0x248407f84870237 0x1b9437786a50486) (w 0x11240b0833500ee 0x96c08d4077801e 0x19bc00780ff9242 0x17c142811b8cfa)) (q (w 0x6c4124412d80ee 0x4b429386790b42 0x3fa03bc05f00ee 0x4b637286f70d4a) (w 0x57203bc00f00ee 0x90410881b7043e 0x11c4291837f1106 0x84406e84830956)))) (q (q (q (w 0x13743bd82410396 0xcd40b0823900ee 0x4be27b800f0892 0x1dc09780a30235) (w 0x1dec0e580e08237 0x2e433940e189c2 0xf0c0af809501c2 0x1dc02f800f0236)) (q (w 0x148c08187b8812b 0x120c24984ab08e2 0x72c11c84f701ba 0x58412082110ef6) (w 0xb2409440b98892 0x3c05c86df02be 0x19e205cc09500ee 0x1dc04a80b90146))) (q (q (w 0xda03bc00f025a 0xc0c42d802d00ae 0xe2c1fc83ff05d6 0xa3201bc077001e) (w 0x111c4ab85a9090e 0x112401680570ada 0x1b74349833b00af 0x1fa204ac037001e)) (q (w 0x2e615282230452 0x3cc0ad847500d1 0x149c3c285cf0172 0x108c36f869300ee) (w 0xdc0078449012a 0x1a609f82f4806f 0x1aca03bc43b0401 0x3c00d833b00ae)))))) (q (q (q (q (q (w 0x19ca02bc03706aa 0x8440b8409581f6 0x1ad401785e9054a 0x2542a68077021e) (w 0x15c00783e909ba 0xd54004805f006e 0x1a3c07f4037806e 0x24ec01b86cf0da6)) (q (w 0xa4433b4057801e 0x24ec36980570466 0x51201bc037001e 0x151c004895f010e) (w 0x15b412a85ae80af 0x96c01680550f9a 0xe3c427409581d6 0x1ca4108805681bb))) (q (q (w 0x7fc051826080af 0x137401785eb00ae 0xdc07d8675001e 0x68402086c280af) (w 0x1f34146817d088e 0x96c2d786ad0b4a 0x1b1406e80eb005a 0x15c365833b0d16)) (q (w 0x93401b800f0d82 0x2543654041806e 0x1a2c362863f0442 0xdc36086bf001e) (w 0x24c35f40578082 0x92a049c0370082 0x24bc04983010606 0xb40e580030ea6)))) (q (q (q (w 0x1b140b08243026e 0x1b2c27b80570d16 0x1b040078449078a 0x2bc01b80410d7e) (w 0x15c36086bf0d96 0x1b040da80370082 0xdc02086bf0d8a 0x15c40d825880af)) (q (w 0xdc365800f006e 0x1a342aa856a8127 0x18fc36182770592 0x22c00682110b1a) (w 0x19d42a6884d0e52 0x24c0bc80a10d2a 0x1b1434580410d7e 0x22e02b8037001e))) (q (q (w 0x15aa050c5150955 0x1da051c9350aee 0x1b0c2aa84db0786 0x153400480bf0286) (w 0x10435f82910cea 0xdc00786c50d16 0x17ac0b880a300ae 0x8a401782230b1a)) (q (w 0xa4433a854d0116 0x1afc02b86c50d16 0x84400780370082 0x1b0c05b81c280ef) (w 0xf0c3d585ff068a 0x11d425584830a7a 0x1534224821100ee 0x1afc04982910cea))))) (q (q (q (q (w 0xdc00786c50082 0x1734448407780ae 0x158c0798475017e 0xa940d182ef004a) (w 0x1dc0ce8727106e 0x112434586c50a4e 0x10435f800f0126 0x14c2064025806e)) (q (w 0x264302822308d2 0x1534045821104ba 0x94412808d029e 0x1b1434582910cea) (w 0x15e02b8037001e 0x6e42c682c10d19 0x68c177817b017e 0x674393819f0e4a))) (q (q (w 0x940a9815b00ae 0x112434586c50a4e 0xdc02086bf0126 0x3ac269400f801e) (w 0x23743c287b306ca 0x3c1a88296804b 0x224c1c98130806f 0x151c41d404183c2)) (q (w 0x1de00480ee80af 0x1b2045c0970d75 0x5e402a80eb01ba 0x1acc35a86bb0127) (w 0x15c00d80978d62 0x109c0254057806e 0x15c03b80968147 0x3c1a7801b006e)))) (q (q (q (w 0x1de21d886280af 0x180c0bb805300d9 0x3740618091032a 0x1aec35a81a501d6) (w 0xa1400d86b10d66 0x3c01b8057069e 0x6a2036c00f06a2 0x54204bc06d0036)) (q (w 0x21f2057c0090a8e 0x6c04540e18506 0x33c14f813c8117 0xa840538193015a) (w 0xc8c048809900e6 0x1da039c009034a 0x1cc05380b30926 0x1b400780910132))) (q (w 0x155a039c097034a 0x14c3ac894f0452 0x3ac34f831110c2 0x180c12d83930afa) (w 0x2bc1a886b50d76 0x1ac4039800f00da 0xdc007801b06a2 0x36c00f069e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3099350270547792642054),(2,2040039),(3,869292596227637288),(4,163),(5,14631420108),(6,483381),(7,17114497145),(8,123709890871453),(9,9798992004),(10,9408979005951112118325),(11,8255103046),(12,1044931881714614312),(13,67),(14,139104932773974),(15,262462633429285465652918976519),(16,42374213517755468147197934252046229533),(18,563008234047840297),(19,1040481),(20,8560325187529283502120),(21,139103723774005),(25,64382863906313925882421381),(26,127007082979368),(27,140202162520185),(28,16980385985),(29,139102516093015),(30,1121502422705258548),(31,16979255381),(32,563003284164976669),(33,1135023664799686749),(34,477438191860432983),(35,16711852118),(36,30830043609106845318569990),(37,149741855825770338104325604831985341448220),(38,120960574890131),(39,1035951066040410153),(40,16913473660),(43,77077507502623844480262197),(44,8301998720050741059670),(48,1144053407936053374),(49,77380661402825823706374290),(50,136901613223976),(51,1117010363855863893),(52,97868145991732),(53,69826102444097),(54,1148539965199556648),(55,69827377815614),(56,77077323035185856701276317),(58,1044936280432214056),(61,8117549265122436989068),(62,544994385696464934),(65,9445881440825787473990),(66,1035945568885284949),(69,138551887740993),(71,14362001473),(72,869295894159401012),(73,4612163456619248107573),(74,4612163453318632742953),(76,106115556941876),(77,58278545989694),(78,4362567697),(80,2535573578700493661884569191055406),(81,9683608126280175587219388228636627823035303649308),(82,126458132217952),(84,1139538264241578024),(85,136902151184436),(87,9408979015305619218625),(88,11611185204),(89,138001327259700),(90,8560307171478016008233),(92,217710416199721),(93,56631425884201),(96,477417848747573277),(97,11073388584),(98,32040334631909113400229927),(99,36573917217004753764491293),(100,42540468498610614810766361070618902690),(101,96218475716648),(102,1040423332942479400),(104,38388006954238243437871170),(105,117661971955765),(106,127006545444904),(107,136352328261673),(108,1062977068026069044),(110,8389402701),(111,13423050837),(112,990911779219087566),(113,9408979010357816729762),(114,1139537163924963430),(115,828759099600830504),(116,9298122889581065871412),(117,8389402715),(118,1044936279761125416),(120,1008922871139590228),(124,307041168638452088749129302044),(126,5839142991),(127,477434892520013865),(128,140204444229672),(130,139103053717710),(131,16712015912),(132,102815344336948),(133,69826370838587),(134,102266259734690),(138,68723839246381),(139,1044942878038851636),(143,15089999660526313381934),(146,1044959371853865012),(147,1067480667385077800),(149,68725986951197),(153,9408974489714014150812),(163,139654688678014),(164,434214),(166,56079522635816),(170,468430991934496847),(177,1139532215585316948),(178,2150175604651934400644165874630662),(180,106114751782952),(181,97318524297256),(182,77378373754333815083630737),(183,106114751766568),(185,8560158546095391252520),(186,6510272577),(191,12550823988),(192,12013690932),(193,8523669601),(194,68177841807427),(195,1040449175089545269),(196,9408979015305954599074),(197,68177841971287),(198,846779546632224820),(199,16711852128),(200,846777896962129972),(202,101167016476724),(203,103366039732276),(204,103366442385460),(210,106115287646248),(211,106115556941909),(213,136902151184424),(214,633902376256387097212742672436),(215,57181517570055),(216,1153061707776221399),(217,1044959371517657128),(218,68726591070295),(221,126454307012693),(223,1135034664614502596),(224,117658213859381),(226,68723839246377),(227,56630217924649),(228,8560307180824805031988),(232,136904835670056),(234,136353737678968),(236,15638257704),(238,15638011944),(244,68312168067065630916313141),(245,8523364146485623144488),(247,8322211925),(248,633893309312767021187264168093),(249,869298643609600052),(250,103916399468596),(251,9335016377178527531072),(255,139101174472756),(259,1117010369560412188),(260,139100905775156),(261,56631493320757),(262,1157548813655277761),(266,1751958533525987372),(267,9371986438069853077588),(275,1139520665008398420),(279,67707778903685719900102695),(280,8301989706804172365909),(283,1008924527520645173),(285,1040494),(286,1153058410314793000),(291,68725987008541),(295,123159664648278),(297,16912449601),(300,1139534415010627648),(301,794703),(303,1022420481855488052),(305,124806919127092),(307,32040334654438657617354770),(308,8120885333),(309,16913375373),(310,633902377437019262421562433588),(311,139652406165588),(313,30830818430904736275554322),(315,9445881510652964077758),(320,1148557007965921332),(322,9408979014755863240756),(323,9445872497403912028212),(325,309517050156031036428818858002),(326,1468220762757849094),(327,12027628455864977121286),(328,868417),(329,9408884439714182586569),(330,4686017989657678422053),(337,9445854497302006734900),(342,1148554809747972148),(345,15053020595190753755202),(346,8265010628271184543760),(349,262474420603587150628325277740),(350,1112492474402897972),(351,15033172033),(352,563017031013433421),(355,2576175537620391169643820341477422),(357,532527),(360,69825968529449),(361,105561505751093),(367,9335174025162362724404),(369,135802035404852),(370,1139527816062410804),(372,1144031967324389497),(374,69825901371479),(376,59380607868999),(377,7859236316688711655569),(379,8560329696077854310535),(386,1035933475532513344),(390,15101239382),(392,68725651120157),(396,572013784035156009),(398,38387305766268417840873500),(405,8560253137630484283478),(407,138001058660404),(420,9335174032859749425204),(421,116556286443604),(444,3911007016939046543366),(446,1040422),(452,222108462882876),(463,9335174025161020473470),(464,9408979012006948905001),(482,6510305367),(491,1148557007965921437),(492,136349911810133),(496,7181320242),(507,138552828133500),(509,1139533859148005463),(518,218257487634450),(523,117661972291668),(532,98531513050719486512644174),(537,572014334193319983),(541,140200686117036),(547,66527366266921),(558,136351857418281),(567,69827176546369),(576,138554371571884),(583,32040334546336322098135058),(589,1117010369560707136),(591,1139537163924217958),(593,68723839246384),(594,1139533865389334624),(608,28412966872751267140304902),(614,124809335447748),(620,69827377815646),(634,139648446742613),(637,120960574890067),(649,1121502421094473780),(650,37782953658532082238308398),(652,8523726907),(660,8523694145),(664,15053106172381041975362),(667,68726725247027),(670,1153061708313116862),(676,37782843009597785174589446),(688,1148555905367113890),(690,532518),(694,224854557212678),(699,712711),(700,1062977069704093860),(702,6510190621),(708,56630687875113),(709,14499618272979467206722),(712,3350833),(722,3252551),(726,14942340130748496445506),(727,14610298737421724516418),(752,9150598491985956544632),(767,6308945958),(799,6912647209),(812,1040437),(819,1135034664614461636),(842,532533),(844,4362584081),(847,6510313489),(885,16912310364),(902,8523849822),(903,6308946005),(911,69827377725500),(913,8523358261),(916,507957),(918,127007888842916),(919,8523538517),(925,1157562001888608320),(929,128105990062120),(938,136905774579798),(947,1148557009912398008),(950,69825498669118),(954,9224371956933029240979),(955,136904231788640),(959,68727664451629),(960,130300517498972),(961,1044959372659728548),(969,4026966052),(970,138554371571901),(982,69827377856604),(987,123159530176565),(988,123155772080213),(998,218257487446022),(1002,8523620444),(1003,8523358249),(1008,563017029335531597),(1010,69827176489054),(1012,1783483730447679532),(1014,13422952489),(1016,8117414164280642871441),(1027,745559),(1028,139654688743550),(1032,1035937873579024425),(1033,8523669545),(1037,532521),(1048,7181500464),(1051,507923),(1056,309517049491862671485340631046),(1064,7181500496),(1088,8389140539),(1099,495453137709432877),(1105,9408956494009484279928),(1106,8264843975289668870229),(1111,56629211316271),(1113,262474420603587148978789384210),(1116,563017030878896181),(1124,1148557007496159389),(1132,69827377872958),(1133,712771),(1137,6510313559),(1141,1548353),(1145,1148557006153965730),(1148,9445881522749001294014),(1152,563000534513369133),(1153,66527366406229),(1156,14965989458),(1161,1148554809748234424),(1162,572025879535558743),(1172,69825498677335),(1175,5839044627),(1178,311315),(1179,13503584176538181550119),(1180,1040471),(1188,6510329933),(1193,32039854985043497655091206),(1194,60480119693350),(1195,60480119693353),(1197,14228717621),(1209,6912720937),(1215,572025879065796695),(1224,12684107838),(1225,572013784035156033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15e007835100ad 0xd4401b80af0d75 0x25201bc057001e 0xd4435a80370036) (w 0xd44358806d001e 0x843014037801e 0x13dc22480d705ca 0x138435a86bb0ce6)) (q (w 0x8601b806d001e 0x2401080e30d75 0x282010c00f06a2 0x8a411180db126e) (w 0xa3441b8935088e 0xacc2d185cd0ada 0x374075825b0b16 0x1ad42248527005a))) (q (q (w 0x6c010806d0676 0x1ac2010c00f06a2 0x84007803786a2 0x382010c00f069e) (w 0xfb41e183f906fe 0xdc01083ef001e 0x86007802107d2 0xde233846308dd)) (q (w 0x1ae202bc10b01f1 0x17c364806d83aa 0x1cc1ac895a80e7 0x106a03bc07306a6) (w 0x10342d7409783b2 0xe2c34140a184b6 0xd5435c40a78cf2 0x74c0f187e8815b)))) (q (q (q (w 0x33e004810c815f 0x7ca06dc0090ac1 0x2447940e18012 0x3be004818881c7) (w 0x322079c0090359 0x240f840c98012 0x26004826c81f3 0x1b0a073c14b01cd)) (q (w 0x104404b40fb80be 0x40e07188f8812f 0x42e21d82450fe1 0x1d420d816f0901) (w 0x46e02d8602821b 0x1cc02f835f0c09 0x1ca08dc05b0236 0x1dc357412986ba))) (q (q (w 0x7600e86d8825b 0x1f92097c0050d65 0xeec2a8852109d2 0x1ac435d83cd040a) (w 0x19cc09786bd003a 0x4c408086728263 0xd7c03b80730236 0x24e4030413180e6)) (q (w 0x1ab40e88767026f 0x4c436586750356 0x1dc039801d03de 0x4be09780728263) (w 0x232435883190d79 0x1dc00e811b0d76 0x19cc09780730262 0x39209cc07306be))))) (q (q (q (q (w 0x58a072c0050632 0x18426a83d70206 0x1b0433a855101ca 0x46c09881390d96) (w 0x1dc039801d03de 0x46e1af86b281cb 0xd74072c69501c9 0xd84356413180e6)) (q (w 0x7bc09880e50273 0x39603b8073003a 0x4b2098c1010d79 0x154145413b879e) (w 0x4ec09786870d6a 0x1cc1af80e5025a 0x4a4039835f0d62 0x4b602f86cc8253))) (q (q (w 0x4a403b80f101a5 0x1a2c02a828b00be 0x34c00280fb0d8a 0x39402f812900ee) (w 0x1de09487b700e6 0x1dc094813900e5 0x46414a407380be 0x5e43c980551166)) (q (w 0x225a03bc01b00e6 0xf4429640e58226 0x16442d440f18916 0x127c37740fb82ce) (w 0x1b6446486768227 0x4a601c86768233 0x1b62097c2590d95 0x5b407c41298252)))) (q (q (q (w 0x1384394845d0422 0x2262a6808900e6 0x13a425989090a75 0x8436840f98a9a) (w 0x8436c41398de2 0x245436f413b8e06 0x8433b413d88c6 0x84373413f8d0a)) (q (w 0x5e415d41438d9e 0x1b4c01086fa828b 0x1a3c01086a88297 0x5461fd86e4829f) (w 0x1b6a094c1290d9d 0xe4373415384de 0x56609d81290042 0x1cc01083510d79))) (q (q (w 0x1cc32c8021025a 0x1abc1ad80d282bb 0x34e0ae80270d9e 0x3bc081c1030209) (w 0x3c26d813f0a8e 0x34c039808f0db6 0x23e0ae86d10db2 0x1540a4813504e5)) (q (w 0x1cc04781850e52 0x17c1a886c2811f 0xcec32c813a81a7 0x34c35940ef80e6) (w 0x4d601386b081a7 0x8435e86730072 0x8435e872300e6 0xcc410b414980e6)))))) (q (q (q (q (q (w 0x8409680730042 0x34c0a4865900e6 0x52602f815281a7 0x52069c0d301dd) (w 0x196401586db0d2a 0x5603980d30226 0x201c1e789490141 0x1bdc352808f00aa)) (q (w 0xae06980150db2 0xfdc015835b02a1 0x44c0c380150db2 0x15a00ac07301a6) (w 0x146403b80e500b6 0xae0bc8433090a 0x110c198802102a6 0xc1c07d405780e6))) (q (q (w 0x119442888310852 0xac407a80f708c6 0x54039844300ae 0xac02f86c480af) (w 0x5403bc0730886 0x15c010812d00ae 0x110c015405780e6 0x702015c6d300e6)) (q (w 0x5401586db0232 0x1dc030402b80ae 0x15c0158073001e 0x3c09b402b802a) (w 0x1cc015833b0076 0x522015c0150c7e 0x1cc010833b0e46 0x7340a240578056)))) (q (q (q (w 0x5e4457801b03ae 0x444109814480c3 0x184121823f0f26 0x1860bc88af0036) (w 0x18403bc18b0da5 0xac00a805700e6 0x19cc01c86b08057 0x9a401d812e80af)) (q (w 0x4fa030c4a50252 0x18419d865902b2 0x8dc358406180e6 0xac34a8060811f) (w 0x18611386ae8057 0x4ec1e786f70089 0x1cc00a802b0cb2 0x1cc1ad800e802b))) (q (q (w 0x196438180150dca 0x6d200ac02b0d76 0x8435e402b827a 0x6c0a640218d5e) (w 0x28600786cc808b 0x24a069c1dd0af1 0x1cc32c814b0036 0xaa022c045002a)) (q (w 0xdfc27d402b87e6 0x6d447186b507c2 0x17c01580a102f2 0x54022802b80e6) (w 0x24e1ad80a0808b 0x1cc0a180e58042 0x3bc198823081df 0x1cc01080450286))))) (q (q (q (q (w 0x3be32c8073027e 0x24a024c8db0091 0x12a07ac0731206 0x20c48084270512) (w 0x19cc35e820d091e 0x236c19d80f50d6a 0x240c105844302f2 0x28a025c05500e6)) (q (w 0x11d4480801705e2 0x12c36f848f0efe 0x110c105890300aa 0x68411485770092) (w 0x5e446d8729001a 0x3bc49c807300b6 0x22e2006c045002a 0xd1400b83df0a2a))) (q (q (w 0x15c401880010046 0x45411f8157042a 0xb4c44088070946 0x340ed809d0472) (w 0x1c8c0064001802a 0x17c000807301ca 0x3404786ce801b 0x19da000c001008a)) (q (w 0x3c096400d80b2 0x1964010835b002f 0x52c04a402380e6 0x8c0a18073029e) (w 0x1964000801500e6 0x1cc13480928047 0x17a2018c6590046 0xbc33986030112)))) (q (q (q (w 0xc435e81c500b6 0xc632c8001002a 0x1ac200bc01700e5 0x1ea022c6b5036a) (w 0x9ac17082b9064e 0x104420c866703d2 0x12613d8505089a 0x12c40aa82c10611)) (q (w 0x12e05d81c70912 0x17bc0438049009d 0x6d402d8609005e 0x199c01980b48093) (w 0xce13d844d0822 0x1f342de804b015d 0xb403984490ada 0x72c01986dd00aa))) (q (q (w 0x19e42f780870092 0x6d401788db0c12 0x54282869500b6 0x19640118031002e) (w 0xac36f40018002 0x8c01880150002 0x540118031008a 0x5610e80c08003)) (q (w 0x43200bc4850475 0x76404b81b305ba 0x40d280c30822 0x9c1a786e48047) (w 0x3a2015c6d90276 0xac12986830676 0x42c13b402b8002 0x82018c3af05e6))))))) (q (q (q (q (q (q (w 0xd3c1a8803b026a 0x52c14840338056 0x1260b480ce808b 0x97a025c0770521) (w 0x12c0fb81ff034a 0xcc403081dd0f06 0x401580330186 0x13e1a786b08097)) (q (w 0x904303821906f1 0x35c0b082e5005a 0x1a3c270833103ee 0x255a02ac0010076) (w 0x136c29e81130906 0x4141fc88f90786 0x151c14080e306fe 0x12c224807700aa))) (q (q (w 0xac01d80270db6 0x5202ac0010066 0xb94303868f00ee 0xe4270804b01ae) (w 0xcc02a81290d9e 0x56000802b0076 0x4a400a83a10db5 0xac01d80550d9e)) (q (w 0x1ae200ac04b0066 0xae00a835106a6 0x14400ac01500d9 0x19cc1bf82de8067) (w 0x1acc35889931252 0x41c1af8001000a 0x541ae802b003a 0xc6408d40398066)))) (q (q (q (w 0xe41ae8777000a 0xae00a802b003a 0x194083835f073d 0x40c14040398002) (w 0x13542a1881b0ce6 0x401c835f0d7a 0x4032823c8073 0xcc01580388077)) (q (w 0xaf41a44015802a 0x106a015c00103fe 0x264018403384be 0x42a68009011a) (w 0x34407882c68063 0xe627586b50d62 0xd4423886d301a1 0x894115803901a6))) (q (q (w 0x54037848509b2 0xe600080c30036 0x1acc29480230ce5 0x5428283510d6a) (w 0x1abc0ee832a8047 0x406180390046 0xcac1a881348047 0x30c01184410886)) (q (w 0x6940ca40238002 0x40a58291027e 0x840ee8783099e 0x8e00080c30046) (w 0xe600081a50121 0x14c42d6811f0711 0x5f419083e101fa 0xb2c06e85770006))))) (q (q (q (q (w 0x41e2801b0082 0x13341dc84808083 0x133c00a850500d2 0x14c2a4404b8002) (w 0x19ec0d7804b0bfa 0x34c3968783060a 0x19f4339874304f6 0x5402080c30036)) (q (w 0x45a020c0010662 0x694301827b03ba 0x14600080c30072 0x1bac029857702c9) (w 0x6c28283930afa 0x14402040538002 0x8c198801500a6 0xb6401482aa8083))) (q (q (w 0x19e40d280070902 0x133c0258609018e 0x34c39687830dba 0x54282827b03ba) (w 0x436f80c30036 0x1e01180410d62 0xd6c35a85050115 0x24e41864023802a)) (q (w 0x14e40b480e68053 0xcbc17180e10266 0x15340d280390332 0xa400086bd0ce6) (w 0x1414003835b0046 0x1b400080c3002a 0x8e03c811c800f 0xa3a014c81b000d)))) (q (q (q (w 0xc8449a892f01fa 0xe600d85a50f9a 0xd4440882d10d65 0x112416886d08083) (w 0x24d44a940418082 0x37400d80eb04b6 0x5405f814b005a 0x12c1ad81428097)) (q (w 0x10602081390042 0x12e1a88027009d 0x12c357835b049d 0xbdc02681c88097) (w 0x199c20c81bf05c2 0x12c010827b089a 0x5428280410822 0x24e4020c001000e))) (q (q (w 0xf3c01684c08097 0x202026c0010036 0x1064333826b05c2 0x54282827b089a) (w 0x134003404f8822 0xcc400a804100a6 0x24d40008002809b 0x112400d80bf035e)) (q (w 0x13c01782b48007 0x1ac433c86090132 0xc43f6402f8002 0xd6c33986bd0c06) (w 0xcc400180a5005e 0x99c1cd85368007 0x5ec14488070a2a 0x1f449a81a10912)))))) (q (q (q (q (q (w 0x6c05f858912ae 0x794011402f8892 0x27c188815b08ea 0x1ac436f872d0172) (w 0x3e42864023802a 0x43c23a81e50876 0x19cc35e80b909b6 0x294011835b0d6a)) (q (w 0xc017802d0072 0x104014804d002a 0xe03680070096 0x1e000854d0011) (w 0x98c20d827f0f29 0x400a8505022e 0x8e02380028013 0xf4059817f0191))) (q (q (w 0x2ac28980990162 0xa600080030a96 0x41c06180090331 0x206c000800300ca) (w 0x40417686bc8013 0xd7c01180090ce6 0x141af86b30006 0xd7c001402d8006)) (q (w 0xa41238602805f 0xbc33986bd09aa 0x2400180150632 0x1aca004c02d0046) (w 0xc0028009005e 0x240c780028013 0x2601a80cc8007 0x1d409081270065)))) (q (q (q (w 0x1b3200ac0010186 0x8e001800f004e 0x26a014c6fb0521 0x3c014821d006e) (w 0x662014c01b0006 0x4061802d834a 0x1db400f8952805f 0x11cc078831d106e)) (q (w 0x1c7c3d684eb08ea 0x1a14053868300ba 0xc00783f30cfa 0x69c30a401f8002) (w 0x7c013805d005e 0xc00780290046 0x94381401f8036 0x8c00f80270df6))) (q (q (w 0xb200fc003001e 0x30c013868503fe 0x960008003001e 0x9c016c6fb01fd) (w 0x6c011801f004a 0x7e0148003001e 0x5fc03a80150091 0x77406180990322)) (q (w 0x362011c001034a 0x662012c0010f02 0x82414340278002 0x156c1bf838b0dfe) (w 0xc36483f30a4e 0x406187d50002 0xa600186c907b2 0x5cc1c6869f0be5))))) (q (q (q (q (w 0x1b2401181a50c22 0x40ee80c30006 0x5ac0658018805f 0x2a42f98013019e) (w 0x133c0c08699024a 0x1bfc10481970436 0x4061810903ba 0x18c1df807e8027)) (q (w 0x7ac13c826b0362 0x133c0c0841d0836 0x4240ee8003032e 0x264400084dd0186) (w 0xfcc0ba821b0dae 0x14142ae85050e02 0xa434083f30026 0x1b241ec801f005e))) (q (q (w 0x3fa009c01f0006 0x1b2400986f30036 0xda2009c003003e 0x4e001801307e6) (w 0x7e00081f50319 0xa600080c3004d 0x5fc20d8127041d 0x30c0ca819904c6)) (q (w 0x194013402f8002 0x3ca018c0010186 0x33a019c001010e 0x1d400a80ed0282) (w 0x5600080c3003e 0x5200ec1ef0039 0x56000845500ca 0x206c00988eb0061)))) (q (q (q (w 0x1afc0218928803f 0x30c01583590046 0x40436681070156 0xc35680010006) (w 0x1afc18c86cc806b 0xd2c22a8359055a 0x401a84e10006 0xd600186750d5a)) (q (w 0x181c2f683070255 0x25fc33b802302e6 0xd6400e81070186 0xba01bc00100ca) (w 0x41c00a84f5055a 0x1941ac801d0a0a 0x4009801f006a 0x19ec04c81ba805f))) (q (q (w 0x1401780370052 0x4c032801f006a 0x8242ac40298002 0x1aea017c0010132) (w 0x19cc01580430e3e 0x72c1f98527005e 0x30c171803b0062 0x40328003020e)) (q (w 0xac09886728057 0xa6009801f0052 0x1440983590109 0x19f407f402b806a) (w 0xab4016402f806a 0xd40158455005e 0x60c359402b8002 0x1aea016c0050056)))))))) (q (q (q (q (q (w 0x40028809050a 0x7439d87550546 0x16000838b03de 0x152c019869f0bd1) (w 0x1400080ab0d7a 0xb40158035005e 0xa4015803501be 0x1600f80130036)) (q (w 0x2c2009c0010155 0x40ff401d8002 0xa600082ac803f 0x30a015c00100c9) (w 0x40d2402d8002 0x600080d4805f 0x1aa018c72f0d9d 0x87400d88d908c6))) (q (q (w 0xd603386c88067 0x86c06281df047d 0x72c01240379102 0xafa012c4eb0e3e) (w 0xbc0134039800a 0xb401c8679003e 0x2dc117401f800a 0x1b9400f802786fa)) (q (w 0x7e00286b1000a 0x19e401188a50049 0x1400186c10066 0x1ac40ee802d003e) (w 0x1ac40028027000a 0xc3608031000a 0x961aa801f800a 0x5e01280170d65)))) (q (q (q (w 0x6c33986b500d5 0x5c00f83550002 0x1aea00bc7d70003 0x7c1aa801700ae) (w 0x1f844204017800a 0x20dc1f184bb017a 0x8b4386819f06fa 0xc35686b509d6)) (q (w 0xd5400d8001002e 0xc20b4001803e 0x1b4c035800c802f 0x6c001801704d2) (w 0x1b22006c001003e 0x5e00186ad06c2 0xc011805d040d 0xc0008034804b))) (q (q (w 0x9e00f8361001a 0x5c013872f0d5d 0x6000801f001a 0x1b8a006c0a10d91) (w 0x8c27a40178286 0x3c01080450d0a 0x3405680010006 0x400280170006)) (q (w 0x1b5c00786da802f 0x5e0008003002e 0x1bcc0f780370ac9 0x1ae4012849b0036) (w 0xc000800d04d2 0x6200dc0170676 0x13f43ba81230012 0x9e4451800b0902))))) (q (q (q (q (w 0xa4c20e841b0bc2 0x774380802d0822 0x2400d86ec8013 0x1b8c35c805d040e) (w 0x5c01f833b04d2 0xc000800d000a 0x2e00286b08013 0x1b0400580150f71)) (q (w 0x2e00480050006 0xac0058913028d 0x260008009020e 0x1b8a005c00f05d1) (w 0x82007c6e7001e 0x14000800f06aa 0x3c056833b0006 0x5600180050002))) (q (q (w 0x14f429d849501b5 0x120c4aa40178876 0x153437680bf0a7a 0x6e10889728033) (w 0x6c00c83c30bfd 0x2fc222881b0936 0x1b5c38080090dda 0x54002800f0016)) (q (w 0x1c200cc0030002 0xa4c20e8011054e 0x5c00e8411089a 0xc1b384db0a9a) (w 0x441e1870e8023 0x1c0400c881b0936 0x5400586d707b2 0x340048005001e)))) (q (q (w 0x19e2001c0030002 0x1ac422a80291036 0xc00080050dce 0x40a340058012) (w 0x22000c0050006 0x1c3f6400b9036 0x2c1b086730026 0x2400180050002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h15 h16 h27 h28 h36 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u10 := (R (R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44) u140 140)
  have u4 := (R (R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44) u140 140)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u68 := (R u4 Z141 4)
  have u74 := (R u10 Z459 10)
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1540,(R u108 Z2462 108),Z3948⟩,⟨(R Z723 u74 74),(R u114 Z1757 114),(R Z2803 u120 120),Z4076⟩,⟨(R u85 Z1064 85),(R u56 Z2019 56),(R u121 Z3150 121),Z4166⟩,⟨(R u121 Z1271 121),Z2330,Z3500,(R u121 Z1271 121)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u15 Z1563 15),(R (R u114 Z2593 114) u122 122),Z3992⟩,⟨Z894,Z1813,(R u56 Z2862 56),Z4097⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R Z3207 u122 122),(R u85 Z1104 85)⟩,⟨(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2354,Z3641,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u4 Z359 4),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2647,(R Z4022 u36 36)⟩,⟨Z946,(R u101 Z1896 101),(R u121 Z2936 121),Z4115⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3263,(R u85 Z1156 85)⟩,⟨(R u85 Z1481 85),Z2377,Z3746,(R u85 Z1481 85)⟩⟩,⟨⟨(R u10 Z478 10),Z1658,(R u37 (R u21 Z2710 21) 37),Z4041⟩,⟨Z1020,(R u101 Z1939 101),Z3052,Z4136⟩,⟨(R u56 Z1200 56),(R u108 Z2266 108),Z3318,(R u56 Z1200 56)⟩,⟨Z1516,(R u15 Z2401 15),Z3899,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1544,(R u108 Z2480 108),Z3952⟩,⟨Z818,Z1782,(R u56 Z2813 56),(R Z4080 u36 36)⟩,⟨(R u85 Z1069 85),(R Z2033 u36 36),Z3178,(R u85 Z1069 85)⟩,⟨(R u10 Z1305 10),Z2340,Z3521,(R u10 Z1305 10)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 (R u15 Z1570 15) 27),(R (R Z2615 u59 59) u179 179),Z3998⟩,⟨(R u114 Z922 114),(R u108 Z1858 108),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4101⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3227,(R u85 Z1111 85)⟩,⟨Z1435,Z2362,Z3651,Z1435⟩⟩,⟨⟨(R Z405 u68 68),Z1636,(R u56 Z2665 56),Z4027⟩,⟨Z959,Z1905,(R u121 Z2940 121),Z4121⟩,⟨(R u85 Z1167 85),(R u108 Z2198 108),Z3296,(R u85 Z1167 85)⟩,⟨(R u85 Z1493 85),(R u15 Z2386 15),Z3816,(R u85 Z1493 85)⟩⟩,⟨⟨Z650,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z4047⟩,⟨Z1037,(R u37 Z1959 37),Z3105,Z4148⟩,⟨Z1213,(R u108 (R Z2275 u76 76) 108),Z3323,Z1213⟩,⟨Z1523,Z2414,(R Z3906 u36 36),Z1523⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1553,(R u121 (R u114 Z2516 114) 121),Z3958⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,Z2832,Z4084⟩,⟨(R u21 Z1077 21),Z2050,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩,⟨(R Z1336 u122 122),Z2344,Z3551,(R Z1336 u122 122)⟩⟩,⟨⟨(R (R u4 (R Z164 u2 2) 4) u36 36),Z1583,Z2636,Z4008⟩,⟨(R u114 Z927 114),(R u37 Z1880 37),(R u57 Z2923 57),(R Z4105 u36 36)⟩,⟨(R u21 Z1131 21),Z2117,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1131 21)⟩,⟨(R (R Z1444 u76 76) u91 91),Z2369,Z3666,(R (R Z1444 u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z450 65),Z1645,Z2682,Z4032⟩,⟨Z981,(R u37 Z1911 37),(R u121 Z2944 121),Z4126⟩,⟨Z1187,(R u108 Z2251 108),Z3303,Z1187⟩,⟨Z1504,Z2390,Z3823,Z1504⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R u101 (R u65 Z1703 65) 101),Z2753,Z4066⟩,⟨(R Z1041 u68 68),(R u37 Z1970 37),(R u57 Z3117 57),Z4153⟩,⟨Z1222,(R u37 Z2290 37),Z3351,Z1222⟩,⟨Z1529,(R Z2430 u79 79),Z3913,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u27 Z1558 27),(R (R u114 Z2588 114) u122 122),Z3984⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,Z2852,Z4090⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),Z3198,(R u21 Z1083 21)⟩,⟨(R (R Z1340 u74 74) u122 122),Z2348,Z3613,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨Z290,Z1606,Z2643,Z4017⟩,⟨(R u27 Z941 27),(R u101 Z1891 101),(R u57 Z2927 57),(R Z4111 u36 36)⟩,⟨(R u21 Z1142 21),(R (R Z2168 u74 74) u122 122),Z3259,(R u21 Z1142 21)⟩,⟨(R u21 Z1452 21),Z2373,Z3690,(R u21 Z1452 21)⟩⟩,⟨⟨(R u10 Z469 10),Z1654,(R u114 Z2689 114),Z4037⟩,⟨Z990,(R u101 Z1934 101),(R u121 Z3028 121),Z4131⟩,⟨Z1193,(R u108 Z2257 108),(R Z3314 u120 120),Z1193⟩,⟨Z1512,(R u15 Z2395 15),Z3866,Z1512⟩⟩,⟨⟨(R u10 Z689 10),(R u114 Z1750 114),(R u114 Z2796 114),Z4070⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u121 Z3137 121),Z4159⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u101 Z2317 101),Z3417,(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1536,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3943,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1541,(R u108 Z2472 108),(R Z3949 u36 36)⟩,⟨(R (R (R u15 (R Z745 u11 11) 15) u16 16) u143 143),(R u114 Z1758 114),Z2806,Z4077⟩,⟨(R u85 Z1065 85),(R u56 Z2025 56),Z3155,Z4167⟩,⟨(R u121 Z1280 121),Z2332,Z3505,(R u121 Z1280 121)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u27 (R u15 Z1565 15) 27),Z2594,(R Z3994 u36 36)⟩,⟨(R (R Z906 u2 2) u50 50),(R u108 Z1846 108),(R u56 Z2863 56),Z4098⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),(R Z3209 u122 122),(R u85 Z1106 85)⟩,⟨(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2358,Z3644,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u4 Z372 4),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u56 Z2652 56),Z4023⟩,⟨(R u27 Z953 27),(R u101 Z1898 101),(R u121 Z2937 121),Z4117⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3291,(R u85 Z1157 85)⟩,⟨(R u85 Z1484 85),Z2382,Z3756,(R u85 Z1484 85)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z1659,(R u37 (R u21 Z2716 21) 37),Z4043⟩,⟨Z1026,(R u101 Z1941 101),(R u108 Z3095 108),Z4138⟩,⟨(R u56 Z1201 56),(R u108 (R Z2271 u76 76) 108),Z3319,(R u56 Z1201 56)⟩,⟨Z1518,(R u15 Z2402 15),Z3901,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1545,Z2485,Z3954⟩,⟨Z819,Z1785,(R u56 Z2814 56),Z4081⟩,⟨(R u85 Z1073 85),Z2042,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1073 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2341,Z3522,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 (R u4 Z146 4) 12),(R u27 Z1571 27),(R (R Z2616 u59 59) u179 179),Z4000⟩,⟨Z923,(R Z1867 u68 68),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4102⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),Z3231,(R u85 Z1112 85)⟩,⟨Z1438,Z2365,Z3661,Z1438⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z1637,(R u114 Z2675 114),Z4028⟩,⟨Z968,(R u37 Z1906 37),(R u121 Z2941 121),Z4122⟩,⟨(R u85 Z1168 85),(R u108 Z2201 108),Z3297,(R u85 Z1168 85)⟩,⟨Z1500,Z2387,Z3817,Z1500⟩⟩,⟨⟨Z651,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z4048⟩,⟨(R Z1038 u68 68),(R u37 Z1960 37),(R u57 Z3106 57),Z4149⟩,⟨Z1214,(R u37 Z2278 37),Z3325,Z1214⟩,⟨Z1524,Z2416,Z3907,Z1524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1554 27),(R u114 Z2574 114),Z3959⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,Z2849,Z4085⟩,⟨(R u21 Z1078 21),Z2055,Z3186,(R u21 Z1078 21)⟩,⟨(R (R Z1337 u74 74) u122 122),Z2345,Z3598,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨Z284,Z1588,Z2639,Z4012⟩,⟨(R u114 Z929 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),(R Z4107 u36 36)⟩,⟨(R u21 Z1133 21),(R u10 Z2124 10),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1133 21)⟩,⟨(R (R Z1445 u76 76) u91 91),Z2370,Z3668,(R (R Z1445 u76 76) u91 91)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z1647,Z2683,Z4033⟩,⟨(R Z983 u91 91),(R u37 Z1912 37),(R (R u121 Z2945 121) u122 122),Z4127⟩,⟨(R u56 Z1189 56),(R u108 Z2252 108),Z3306,(R u56 Z1189 56)⟩,⟨Z1507,(R u15 Z2391 15),Z3824,Z1507⟩⟩,⟨⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),(R u56 Z2767 56),(R Z4067 u36 36)⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u57 Z3118 57),Z4156⟩,⟨Z1225,(R u101 Z2304 101),Z3352,Z1225⟩,⟨Z1530,Z2435,Z3915,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u27 (R u15 Z1559 15) 27),(R (R u114 Z2589 114) u122 122),Z3988⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,(R Z2853 u120 120),Z4091⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),Z3199,(R u21 Z1085 21)⟩,⟨(R u27 Z1352 27),Z2349,Z3632,(R u27 Z1352 27)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1627 u16 16) u28 28) u160 160),Z2644,Z4019⟩,⟨Z943,(R u101 Z1892 101),(R u57 Z2928 57),(R Z4112 u36 36)⟩,⟨(R u21 Z1143 21),Z2170,Z3260,(R u21 Z1143 21)⟩,⟨(R u21 Z1456 21),Z2374,Z3691,(R u21 Z1456 21)⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z1655,Z2693,(R Z4038 u36 36)⟩,⟨(R u4 Z995 4),(R u101 Z1936 101),(R u121 Z3036 121),Z4132⟩,⟨(R u56 Z1195 56),(R u108 Z2260 108),(R Z3315 u120 120),(R u56 Z1195 56)⟩,⟨Z1513,(R u15 Z2398 15),Z3868,Z1513⟩⟩,⟨⟨(R Z719 u74 74),(R u114 Z1752 114),(R u114 Z2797 114),Z4072⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u121 Z3138 121),Z4160⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u101 Z2322 101),Z3488,(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1537,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3944,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1542,(R u108 Z2473 108),Z3950⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u143 143),Z1760,(R u56 Z2811 56),Z4078⟩,⟨(R u85 Z1066 85),Z2026,Z3158,(R u85 Z1066 85)⟩,⟨(R Z1282 u91 91),Z2333,Z3517,(R Z1282 u91 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1566 27),Z2610,Z3996⟩,⟨(R (R Z908 u2 2) u50 50),(R u108 Z1849 108),(R u56 Z2871 56),Z4099⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),(R Z3210 u122 122),(R u85 Z1107 85)⟩,⟨Z1431,Z2359,Z3645,Z1431⟩⟩,⟨⟨(R Z400 u68 68),Z1633,(R u56 Z2654 56),Z4024⟩,⟨(R u27 Z954 27),(R u101 Z1901 101),(R u121 Z2938 121),Z4118⟩,⟨(R u85 Z1159 85),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3293,(R u85 Z1159 85)⟩,⟨(R u85 Z1487 85),Z2383,Z3774,(R u85 Z1487 85)⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z4044⟩,⟨Z1033,Z1957,(R u108 Z3097 108),Z4139⟩,⟨(R u56 Z1202 56),(R u108 (R Z2272 u76 76) 108),Z3321,(R u56 Z1202 56)⟩,⟨Z1520,Z2411,Z3904,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1546,Z2488,Z3955⟩,⟨Z823,(R Z1787 u36 36),(R u56 Z2815 56),Z4082⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2044,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1316,Z2342,Z3524,Z1316⟩⟩,⟨⟨(R u12 (R u4 Z149 4) 12),(R u27 (R u15 Z1572 15) 27),(R (R Z2618 u59 59) u179 179),Z4004⟩,⟨(R u114 Z924 114),(R u37 Z1873 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4103 u36 36)⟩,⟨Z1129,(R u121 Z2109 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1129⟩,⟨(R (R Z1441 u76 76) u91 91),Z2367,Z3663,(R (R Z1441 u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z446 65),Z1639,(R u114 Z2676 114),Z4029⟩,⟨Z969,(R u37 Z1907 37),(R u121 Z2942 121),Z4123⟩,⟨(R u85 Z1170 85),Z2222,Z3300,(R u85 Z1170 85)⟩,⟨Z1501,Z2388,Z3820,Z1501⟩⟩,⟨⟨Z654,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z4049⟩,⟨(R Z1039 u68 68),(R u37 Z1961 37),(R u57 Z3111 57),Z4151⟩,⟨Z1216,(R u37 Z2281 37),Z3327,Z1216⟩,⟨Z1525,Z2420,Z3908,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u15 Z1556 15),(R u114 Z2580 114),Z3960⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,Z2850,Z4086⟩,⟨(R u21 Z1080 21),(R Z2058 u120 120),Z3188,(R u21 Z1080 21)⟩,⟨(R (R Z1338 u74 74) u122 122),Z2346,Z3602,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z287,(R (R Z1600 u79 79) u91 91),Z2641,Z4014⟩,⟨Z930,(R u101 Z1889 101),(R u57 Z2925 57),(R Z4108 u36 36)⟩,⟨(R u21 Z1140 21),(R u10 Z2135 10),Z3245,(R u21 Z1140 21)⟩,⟨Z1447,Z2371,Z3670,Z1447⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z1649,(R u114 Z2687 114),Z4035⟩,⟨(R Z988 u91 91),(R u37 Z1913 37),(R u121 Z3026 121),Z4128⟩,⟨Z1190,(R u108 Z2254 108),Z3309,Z1190⟩,⟨Z1510,(R u15 Z2392 15),Z3825,Z1510⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z1712,(R u56 Z2768 56),Z4068⟩,⟨(R u21 Z1048 21),(R u101 Z1987 101),Z3129,Z4157⟩,⟨(R Z1231 u120 120),(R u101 Z2307 101),Z3359,(R Z1231 u120 120)⟩,⟨Z1532,Z2437,Z3916,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u27 Z1560 27),(R (R u114 Z2591 114) u122 122),Z3989⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R Z2855 u120 120),Z4092⟩,⟨(R Z1102 u150 150),(R u57 Z2074 57),(R Z3205 u122 122),(R Z1102 u150 150)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2351,Z3635,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2645,Z4020⟩,⟨(R u27 Z944 27),(R u101 Z1894 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4113 u36 36)⟩,⟨(R u21 Z1144 21),Z2181,Z3261,(R u21 Z1144 21)⟩,⟨(R u21 Z1462 21),Z2375,Z3696,(R u21 Z1462 21)⟩⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z1656,(R Z2698 u120 120),Z4039⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z3037 121),Z4134⟩,⟨Z1196,(R u108 Z2261 108),(R Z3316 u120 120),Z1196⟩,⟨Z1514,Z2399,Z3872,Z1514⟩⟩,⟨⟨(R Z720 u74 74),(R u114 Z1754 114),(R u114 Z2798 114),Z4073⟩,⟨(R u85 Z1061 85),(R u101 Z1998 101),(R u121 Z3143 121),Z4161⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2325,Z3491,(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1538,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3946,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1543,(R u108 Z2474 108),Z3951⟩,⟨Z817,Z1765,(R u56 Z2812 56),(R Z4079 u36 36)⟩,⟨(R u85 Z1068 85),(R u56 Z2031 56),Z3166,(R u85 Z1068 85)⟩,⟨Z1288,Z2335,Z3519,Z1288⟩⟩,⟨⟨(R u65 Z128 65),(R u15 Z1569 15),Z2613,Z3997⟩,⟨Z920,(R u108 Z1855 108),(R u56 Z2875 56),Z4100⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),Z3211,(R u85 Z1109 85)⟩,⟨Z1433,Z2361,Z3649,Z1433⟩⟩,⟨⟨(R Z402 u68 68),Z1634,Z2656,Z4025⟩,⟨(R u27 Z956 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z4119⟩,⟨(R u85 Z1166 85),(R (R (R Z2196 u11 11) u59 59) u171 171),Z3294,(R u85 Z1166 85)⟩,⟨(R u85 Z1490 85),Z2385,Z3810,(R u85 Z1490 85)⟩⟩,⟨⟨Z618,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z4045⟩,⟨(R Z1036 u68 68),Z1958,(R Z3100 u122 122),Z4140⟩,⟨Z1203,(R u108 (R Z2273 u76 76) 108),Z3322,Z1203⟩,⟨Z1521,Z2413,Z3905,Z1521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1550,(R Z2511 u50 50),Z3956⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),Z2824,Z4083⟩,⟨Z1076,Z2046,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1076⟩,⟨Z1325,Z2343,Z3525,Z1325⟩⟩,⟨⟨(R u12 (R u4 Z158 4) 12),(R u15 Z1573 15),Z2630,Z4007⟩,⟨(R u114 Z925 114),(R u37 Z1878 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4104 u36 36)⟩,⟨(R u21 Z1130 21),Z2112,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩,⟨(R (R Z1443 u76 76) u91 91),Z2368,Z3665,(R (R Z1443 u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z449 65),Z1643,(R u114 Z2677 114),Z4031⟩,⟨Z972,(R u37 Z1908 37),(R u121 Z2943 121),Z4124⟩,⟨Z1182,(R u108 Z2250 108),Z3302,Z1182⟩,⟨Z1503,(R u15 Z2389 15),Z3821,Z1503⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z4065⟩,⟨(R Z1040 u68 68),(R u37 Z1969 37),(R u57 Z3112 57),Z4152⟩,⟨Z1219,(R u37 Z2284 37),Z3328,Z1219⟩,⟨Z1527,Z2425,Z3909,Z1527⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1557,(R u114 Z2586 114),Z3982⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,Z2851,Z4089⟩,⟨(R u21 Z1081 21),Z2064,Z3192,(R u21 Z1081 21)⟩,⟨(R (R Z1339 u74 74) u122 122),Z2347,Z3603,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z288,(R (R Z1605 u79 79) u91 91),Z2642,Z4016⟩,⟨Z936,(R u101 Z1890 101),(R u57 Z2926 57),(R Z4109 u36 36)⟩,⟨(R u21 Z1141 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3258,(R u21 Z1141 21)⟩,⟨(R u21 Z1449 21),Z2372,Z3689,(R u21 Z1449 21)⟩⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z1653,(R u114 Z2688 114),Z4036⟩,⟨Z989,(R u101 Z1932 101),(R u121 Z3027 121),Z4130⟩,⟨(R u56 Z1191 56),(R u108 Z2255 108),(R Z3311 u120 120),(R u56 Z1191 56)⟩,⟨Z1511,Z2394,Z3854,Z1511⟩⟩,⟨⟨Z671,(R (R (R Z1735 u2 2) u36 36) u50 50),(R Z2778 u50 50),Z4069⟩,⟨(R u21 Z1052 21),(R u101 Z1988 101),(R u121 Z3132 121),Z4158⟩,⟨Z1235,(R u101 Z2311 101),Z3384,Z1235⟩,⟨Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3942,Z1533⟩⟩⟩,⟨⟨⟨Z88,(R u15 Z1561 15),(R (R u114 Z2592 114) u122 122),Z3991⟩,⟨Z883,Z1811,(R Z2856 u120 120),Z4093⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R Z3206 u122 122),(R u85 Z1103 85)⟩,⟨(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2353,Z3639,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2646,Z4021⟩,⟨(R u27 Z945 27),(R u101 Z1895 101),(R u121 Z2935 121),Z4114⟩,⟨(R Z1154 u151 151),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262,(R Z1154 u151 151)⟩,⟨(R u85 Z1475 85),Z2376,Z3742,(R u85 Z1475 85)⟩⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z1657,Z2700,Z4040⟩,⟨Z1017,(R u101 Z1938 101),(R u121 Z3039 121),Z4135⟩,⟨(R u56 Z1197 56),(R u108 Z2263 108),Z3317,(R u56 Z1197 56)⟩,⟨Z1515,(R u15 Z2400 15),Z3896,Z1515⟩⟩,⟨⟨(R Z722 u74 74),(R u114 Z1755 114),Z2799,Z4074⟩,⟨(R u85 Z1062 85),Z2011,(R u121 Z3144 121),Z4165⟩,⟨(R u121 Z1268 121),Z2329,Z3495,(R u121 Z1268 121)⟩,⟨Z1539,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3947,Z1539⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
