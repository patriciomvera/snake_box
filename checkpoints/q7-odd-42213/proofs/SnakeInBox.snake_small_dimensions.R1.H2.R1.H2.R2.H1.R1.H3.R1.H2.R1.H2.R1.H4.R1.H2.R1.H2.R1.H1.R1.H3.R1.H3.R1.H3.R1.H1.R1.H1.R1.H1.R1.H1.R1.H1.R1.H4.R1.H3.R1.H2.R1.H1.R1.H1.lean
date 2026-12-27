import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2722852 : Store4 := (node (node (node (node (node (lf 155655) (lf 1482805) (lf 8892402629997261095088) (lf 155655)) (node (lf 1677893637) (lf 1441187619047702560) (lf 3293443) (lf 1677893637)) (node (lf 6509830173) (lf 132506252353743) (lf 3539285) (lf 6509830173)) (node (lf 1532077) (lf 59930162274341) (lf 136349643374616) (lf 1532077))) (node (node (lf 11074183301) (lf 1396149973036711958) (lf 2023651) (lf 11074183301)) (node (lf 30238247673875) (lf 6778626117) (lf 3522841) (lf 30238247673875)) (node (lf 88521223381137) (lf 1761367) (lf 3391845) (lf 88521223381137)) (node (lf 15906349229) (lf 128108608413863) (lf 125356540198966) (lf 15906349229))) (node (node (lf 1677795333) (lf 4094124085) (lf 16577650871) (lf 1677795333)) (node (lf 100615582834823) (lf 180325276237892) (lf 3375413) (lf 100615582834823)) (node (lf 12148056197) (lf 123709890977949) (lf 3252619) (lf 12148056197)) (node (lf 16040452239) (lf 16712016101) (lf 1753174) (lf 16040452239))) (node (node (lf 7674638256168252833928) (lf 103915996946589) (lf 25502367852) (lf 7674638256168252833928)) (node (lf 972865490711134356) (lf 6375989319) (lf 3547567) (lf 972865490711134356)) (node (lf 15503515783) (lf 193520556818464) (lf 3539325) (lf 15503515783)) (node (lf 16174817457) (lf 62129856897103) (lf 16174817457) (lf 16174817457)))) (node (node (node (lf 9798992004) (lf 1387137825643986964) (lf 1007715) (lf 9798992004)) (node (lf 3556941829) (lf 141300197744801) (lf 3449251) (lf 3556941829)) (node (lf 4362346513) (lf 712787) (lf 3490135) (lf 4362346513)) (node (lf 7315267629) (lf 1603340847750348836) (lf 105563585773596) (lf 7315267629))) (node (node (lf 2617319431) (lf 1107989974220161190) (lf 1859795) (lf 2617319431)) (node (lf 5838675991) (lf 6912860231) (lf 3309861) (lf 5838675991)) (node (lf 123708011454621) (lf 119311441748167) (lf 3359079) (lf 123708011454621)) (node (lf 4228259887) (lf 9076870068535266394278) (lf 1490998) (lf 4228259887))) (node (node (lf 84122371432581) (lf 4362575925) (lf 3080313) (lf 84122371432581)) (node (lf 118209782145159) (lf 180325276221448) (lf 3522869) (lf 118209782145159)) (node (lf 125906229436549) (lf 53332690034775) (lf 3449251) (lf 125906229436549)) (node (lf 62126769446929) (lf 7584194661) (lf 136354475212896) (lf 62126769446929))) (node (node (lf 14161191059) (lf 35738356244535) (lf 25502253116) (lf 14161191059)) (node (lf 1946378259) (lf 14966972615) (lf 3457353) (lf 1946378259)) (node (lf 11879637157) (lf 123709622460577) (lf 123154966773776) (lf 11879637157)) (node (lf 1466419) (lf 132507192058031) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 846776247694688404) (lf 811059) (lf 4630585349)) (node (lf 99516339626131) (lf 9445602264933595480224) (lf 3383707) (lf 99516339626131)) (node (lf 35736342732825) (lf 5839151123) (lf 3408225) (lf 35736342732825)) (node (lf 7315234829) (lf 9003056068993060733092) (lf 126454307012636) (lf 7315234829))) (node (node (lf 10134560903) (lf 12819341499) (lf 16712114405) (lf 10134560903)) (node (lf 5838659603) (lf 56630687948871) (lf 3227943) (lf 5838659603)) (node (lf 123708011454609) (lf 9076770979996205891734) (lf 3309933) (lf 123708011454609)) (node (lf 7449600047) (lf 132506789404901) (lf 126456722931776) (lf 7449600047))) (node (node (lf 9887797121270329483268) (lf 4094074909) (lf 9445854497302812360920) (lf 9887797121270329483268)) (node (lf 1261025489527685140) (lf 14631420108) (lf 3506487) (lf 1261025489527685140)) (node (lf 56628540137479) (lf 6510338127) (lf 3187075) (lf 56628540137479)) (node (lf 16174686383) (lf 7315693613) (lf 1867876) (lf 16174686383))) (node (node (lf 1220629) (lf 4362592303) (lf 141303419248833) (lf 1220629)) (node (lf 6936696433977169445004) (lf 1712209) (lf 3244363) (lf 6936696433977169445004)) (node (lf 127555161342116) (lf 9445746396616225063072) (lf 85772107743256) (lf 127555161342116)) (node (lf 3959873587) (lf 1974385) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 10000343173) (lf 9002857884217955877012) (lf 2056437) (lf 10000343173)) (node (lf 99516339626117) (lf 630853) (lf 3408153) (lf 99516339626117)) (node (lf 53330676293661) (lf 22817685524) (lf 3514795) (lf 53330676293661)) (node (lf 12684992677) (lf 1612349146651181126) (lf 1474612) (lf 12684992677))) (node (node (lf 13355901063) (lf 16845856923) (lf 16712130775) (lf 13355901063)) (node (lf 5838921751) (lf 117661570228358) (lf 3244331) (lf 5838921751)) (node (lf 1315079681447600132) (lf 136903762043033) (lf 3457393) (lf 1315079681447600132)) (node (lf 12819226791) (lf 16175145191) (lf 125358687682646) (lf 12819226791))) (node (node (lf 97316510998665) (lf 103916399665309) (lf 1153058410315186392) (lf 97316510998665)) (node (lf 119307817394327) (lf 7315496973) (lf 3408193) (lf 119307817394327)) (node (lf 11745419399) (lf 123710025162959) (lf 3416479) (lf 11745419399)) (node (lf 16174686381) (lf 130307497500845) (lf 136355548954736) (lf 16174686381))) (node (node (lf 3556941843) (lf 105565935583406) (lf 3187075) (lf 3556941843)) (node (lf 6375563287) (lf 7584096337) (lf 3391829) (lf 6375563287)) (node (lf 127555161325704) (lf 15504023779) (lf 123155503644696) (lf 127555161325704)) (node (lf 12148170899) (lf 141303419363505) (lf 12148170899) (lf 12148170899))))) (node (node (node (node (lf 141838207991812) (lf 33538661720085) (lf 9445818464107209818288) (lf 141838207991812)) (node (lf 3556974613) (lf 1441187619047604256) (lf 3326211) (lf 3556974613)) (node (lf 2214797329) (lf 132506252353741) (lf 3359063) (lf 2214797329)) (node (lf 12483674284) (lf 1603340847750594628) (lf 1245208) (lf 12483674284))) (node (node (lf 13221666949) (lf 1396146124410372118) (lf 2023635) (lf 13221666949)) (node (lf 47830433718291) (lf 13691822212) (lf 3522845) (lf 47830433718291)) (node (lf 106113677893785) (lf 1540282755446358086) (lf 3424613) (lf 106113677893785)) (node (lf 8707709976289488437388) (lf 127008828350631) (lf 126456051843126) (lf 8707709976289488437388))) (node (node (lf 1677860873) (lf 4094124061) (lf 2039929) (lf 1677860873)) (node (lf 118207768879239) (lf 1477224662940811272) (lf 3391797) (lf 118207768879239)) (node (lf 15369412773) (lf 123709890863261) (lf 3375481) (lf 15369412773)) (node (lf 1450033) (lf 16712081641) (lf 125359358771296) (lf 1450033))) (node (node (lf 1543675923) (lf 864795044787617948) (lf 208915397443644) (lf 1543675923)) (node (lf 972861642219094152) (lf 7449862223) (lf 3375433) (lf 972861642219094152)) (node (lf 127005875364007) (lf 1585320401457250336) (lf 3383707) (lf 127005875364007)) (node (lf 16174686353) (lf 62129856897071) (lf 16174686353) (lf 16174686353)))) (node (node (node (lf 1089541) (lf 11363464594523139899412) (lf 1007699) (lf 1089541)) (node (lf 83417800140907063963435012) (lf 869299194305052832) (lf 3482023) (lf 83417800140907063963435012)) (node (lf 6509830161) (lf 745555) (lf 3539287) (lf 6509830161)) (node (lf 4094009381) (lf 9003074085041039229124) (lf 117658213859356) (lf 4094009381))) (node (node (lf 2617434119) (lf 1107989974220161174) (lf 1859763) (lf 2617434119)) (node (lf 30238247673863) (lf 6912925767) (lf 3326245) (lf 30238247673863)) (node (lf 106113677861009) (lf 119311441649815) (lf 3408231) (lf 106113677861009)) (node (lf 7449485359) (lf 8781695141208057757862) (lf 117660629778496) (lf 7449485359))) (node (node (lf 10268778629) (lf 4362575917) (lf 3080313) (lf 10268778629)) (node (lf 963853893275631750) (lf 181425459019852) (lf 3359031) (lf 963853893275631750)) (node (lf 1026919682631049348) (lf 6510338139) (lf 3473785) (lf 1026919682631049348)) (node (lf 11216124826914795126800) (lf 7584194637) (lf 1835104) (lf 11216124826914795126800))) (node (node (lf 10403111059) (lf 4362592315) (lf 141303956250849) (lf 10403111059)) (node (lf 6107144219) (lf 16040714439) (lf 3490121) (lf 6107144219)) (node (lf 15637733513) (lf 141302345441441) (lf 131951059927056) (lf 15637733513)) (node (lf 3691421747) (lf 131407143362735) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 2483134469) (lf 1098981675319574692) (lf 679987) (lf 2483134469)) (node (lf 86321931657349) (lf 1153027620231053472) (lf 3178765) (lf 86321931657349)) (node (lf 53328528777241) (lf 14430134419) (lf 3440993) (lf 53328528777241)) (node (lf 11879686309) (lf 9003074083391570215076) (lf 131951865233436) (lf 11879686309))) (node (node (lf 11208302727) (lf 16845873339) (lf 16712114357) (lf 11208302727)) (node (lf 47832446984211) (lf 56630687883271) (lf 3309863) (lf 47832446984211)) (node (lf 1351717) (lf 9076798001593970114710) (lf 3211631) (lf 1351717)) (node (lf 11879702695) (lf 136904835916005) (lf 131954281152576) (lf 11879702695))) (node (node (lf 86321394720901) (lf 4094009373) (lf 1153058410315284712) (lf 86321394720901)) (node (lf 1261021641035644936) (lf 5436448837) (lf 3522871) (lf 1261021641035644936)) (node (lf 1324087980348203014) (lf 6376087639) (lf 3219847) (lf 1324087980348203014)) (node (lf 106114751783057) (lf 13429734148748914294828) (lf 131956831289446) (lf 106114751783057))) (node (node (lf 29138736029715) (lf 4228309039) (lf 141303889133792) (lf 29138736029715)) (node (lf 8117414157133615939732) (lf 6510223439) (lf 3293515) (lf 8117414157133615939732)) (node (lf 1044931881714614408) (lf 1859683) (lf 98966247473176) (lf 1044931881714614408)) (node (lf 3691405331) (lf 1657386792662171728) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 11074084997) (lf 1098981675319459988) (lf 2007267) (lf 11074084997)) (node (lf 702645114753925252) (lf 6778626117) (lf 3424537) (lf 702645114753925252)) (node (lf 53328528744465) (lf 186922480205844) (lf 3539297) (lf 53328528744465)) (node (lf 11611185293) (lf 1612349146651181094) (lf 105565330604086) (lf 11611185293))) (node (node (lf 13356032135) (lf 1548349) (lf 16712130743) (lf 13356032135)) (node (lf 47832446984199) (lf 126457663250566) (lf 3309867) (lf 47832446984199)) (node (lf 1315106069726666756) (lf 136904298930329) (lf 3482023) (lf 1315106069726666756)) (node (lf 11745419407) (lf 16712016103) (lf 126458199326806) (lf 11745419407))) (node (node (lf 6493974569610265067656) (lf 106115557138605) (lf 1153058410180968664) (lf 6493974569610265067656)) (node (lf 119307280507017) (lf 14027432133) (lf 3440961) (lf 119307280507017)) (node (lf 15503581351) (lf 1843297) (lf 3441021) (lf 15503581351)) (node (lf 106114751766673) (lf 131957301805228) (lf 1966192) (lf 106114751766673))) (node (node (lf 29139004497941) (lf 105015844192430) (lf 3195139) (lf 29139004497941)) (node (lf 1318945) (lf 6510223377) (lf 3424597) (lf 1318945)) (node (lf 483373) (lf 15436906723) (lf 125354526933016) (lf 483373)) (node (lf 12550856883) (lf 141303419347121) (lf 12550856883) (lf 12550856883))))) (node (node (node (node (lf 1106053) (lf 1387141674136125476) (lf 9445818464106941382832) (lf 1106053)) (node (lf 1946329093) (lf 1441187618913386528) (lf 3350935) (lf 1946329093)) (node (lf 4362346521) (lf 132506252353681) (lf 3408215) (lf 4362346521)) (node (lf 3288703013) (lf 1603340847750594596) (lf 98966515908636) (lf 3288703013))) (node (node (lf 1105927) (lf 1396149973036613654) (lf 2023603) (lf 1105927)) (node (lf 1677910023) (lf 1630279) (lf 3178789) (lf 1677910023)) (node (lf 123705863938201) (lf 1540282755446358038) (lf 3457381) (lf 123705863938201)) (node (lf 1433647) (lf 131407143297191) (lf 131953610063926) (lf 1433647))) (node (node (lf 9731907719) (lf 35738221977645) (lf 3080313) (lf 9731907719)) (node (lf 118209782161559) (lf 180324605132808) (lf 3424565) (lf 118209782161559)) (node (lf 15369281669) (lf 123160135155916) (lf 3408249) (lf 15369281669)) (node (lf 62126769446959) (lf 1117024664621465828) (lf 126458870415456) (lf 62126769446959))) (node (node (lf 10134659219) (lf 851282596235411612) (lf 25502367804) (lf 10134659219)) (node (lf 972865490711134344) (lf 14027448519) (lf 3408201) (lf 972865490711134344)) (node (lf 127005875298439) (lf 193520556703776) (lf 85771570872336) (lf 127005875298439)) (node (lf 132504104607889) (lf 1648379043718479918) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 1409359877) (lf 1387141674136010772) (lf 1007667) (lf 1409359877)) (node (lf 86321931657363) (lf 1153027620231151792) (lf 3514795) (lf 86321931657363)) (node (lf 6510092321) (lf 679955) (lf 3318163) (lf 6510092321)) (node (lf 7315234853) (lf 9003074085041039229092) (lf 123155772080156) (lf 7315234853))) (node (node (lf 4764917767) (lf 1107986125593821334) (lf 1728691) (lf 4764917767)) (node (lf 47832447000599) (lf 5839052807) (lf 3162407) (lf 47832447000599)) (node (lf 123705863905425) (lf 9076798002144061571270) (lf 3457383) (lf 123705863905425)) (node (lf 4228243495) (lf 9076843046387410583718) (lf 123158187999296) (lf 4228243495))) (node (node (lf 10268844169) (lf 4362575901) (lf 3080313) (lf 10268844169)) (node (lf 1253401) (lf 1695949) (lf 3408183) (lf 1253401)) (node (lf 1368103) (lf 53332690001999) (lf 3506553) (lf 1368103)) (node (lf 12953460911) (lf 7584194605) (lf 126459138850916) (lf 12953460911))) (node (node (lf 14161207443) (lf 35738356211759) (lf 141303956250817) (lf 14161207443)) (node (lf 10478020867438799962132) (lf 16040845519) (lf 3162443) (lf 10478020867438799962132)) (node (lf 15637717129) (lf 9445746397716005191840) (lf 136349106503696) (lf 15637717129)) (node (lf 3959857203) (lf 131957436039342) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 2483200005) (lf 1098981675319574676) (lf 1666398938913718322) (lf 2483200005)) (node (lf 99516339658901) (lf 1153027620096835744) (lf 3178773) (lf 99516339658901)) (node (lf 35736342732817) (lf 22817685572) (lf 3473761) (lf 35736342732817)) (node (lf 12685025453) (lf 9003074085041038983332) (lf 136349911810076) (lf 12685025453))) (node (node (lf 13355786375) (lf 12819325083) (lf 16443547829) (lf 13355786375)) (node (lf 3691175943) (lf 127008023109831) (lf 3162411) (lf 3691175943)) (node (lf 55528894341157) (lf 136904298930391) (lf 3342703) (lf 55528894341157)) (node (lf 12819243183) (lf 15638257893) (lf 136352327729216) (lf 12819243183))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 1153058410315284696) (lf 95118293082253)) (node (lf 1261025489527685128) (lf 7315529805) (lf 3350935) (lf 1261025489527685128)) (node (lf 1324114368627269638) (lf 6376054863) (lf 3375485) (lf 1324114368627269638)) (node (lf 132504104607919) (lf 132507057823949) (lf 136354877866086) (lf 132504104607919))) (node (node (lf 1677893651) (lf 106115691405495) (lf 141303352131776) (lf 1677893651)) (node (lf 6375612439) (lf 7583965263) (lf 3342667) (lf 6375612439)) (node (lf 127554490237064) (lf 6913040483) (lf 100065759117336) (lf 127554490237064)) (node (lf 12282405043) (lf 1657386792661942320) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 13221568645) (lf 1499191) (lf 2007251) (lf 13221568645)) (node (lf 1237015) (lf 827461) (lf 3473689) (lf 1237015)) (node (lf 53330676293657) (lf 186922480205844) (lf 3342691) (lf 53330676293657)) (node (lf 15906218149) (lf 1612345298024710182) (lf 117659958689846) (lf 15906218149))) (node (node (lf 1122313) (lf 35738222026805) (lf 16577781975) (lf 1122313)) (node (lf 100615582834835) (lf 4765294601) (lf 3211569) (lf 100615582834835)) (node (lf 12148121765) (lf 123159866687640) (lf 3359091) (lf 12148121765)) (node (lf 16040452263) (lf 136905372803301) (lf 131955757547606) (lf 16040452263))) (node (node (lf 7674566190327676371080) (lf 106115557138589) (lf 1007707) (lf 7674566190327676371080)) (node (lf 119307280490633) (lf 15906480325) (lf 3506497) (lf 119307280490633)) (node (lf 12282290311) (lf 53332689952801) (lf 3473789) (lf 12282290311)) (node (lf 132504104607917) (lf 130307430383788) (lf 2031736) (lf 132504104607917))) (node (node (lf 1946361877) (lf 1581121) (lf 3227907) (lf 1946361877)) (node (lf 2214830105) (lf 7583965201) (lf 3473749) (lf 2214830105)) (node (lf 163831125229612) (lf 1876069) (lf 126454038577176) (lf 163831125229612)) (node (lf 12282388627) (lf 9445818464107210014928) (lf 12282388627) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 1387141674136125460) (lf 9445818463007429755056) (lf 1204357)) (node (lf 3557007381) (lf 141300197744817) (lf 3416479) (lf 3557007381)) (node (lf 6509830169) (lf 1728595) (lf 3473751) (lf 6509830169)) (node (lf 4094042157) (lf 1603336999258325028) (lf 100066027552796) (lf 4094042157))) (node (node (lf 1543577607) (lf 855784546461073558) (lf 2056371) (lf 1543577607)) (node (lf 3691192343) (lf 5839118407) (lf 3227941) (lf 3691192343)) (node (lf 106113677893777) (lf 1540278906820018198) (lf 3506533) (lf 106113677893777)) (node (lf 3288719399) (lf 9076870068535266394310) (lf 136351656640566) (lf 3288719399))) (node (node (lf 10268778631) (lf 35738221977629) (lf 3080313) (lf 10268778631)) (node (lf 118209782145171) (lf 180325276237832) (lf 3506485) (lf 118209782145171)) (node (lf 125906229502117) (lf 1826911) (lf 3424633) (lf 125906229502117)) (node (lf 62126769446957) (lf 1941613) (lf 131956428636256) (lf 62126769446957))) (node (node (lf 12013707411) (lf 1564735) (lf 208915397443644) (lf 12013707411)) (node (lf 972865490711117960) (lf 16040730831) (lf 3424585) (lf 972865490711117960)) (node (lf 1035927981531652230) (lf 123710025179297) (lf 117657408552976) (lf 1035927981531652230)) (node (lf 8855301943827497320592) (lf 132507192058063) (lf 8855301943827497320592) (lf 8855301943827497320592)))) (node (node (node (lf 2483101701) (lf 103915996881045) (lf 811091) (lf 2483101701)) (node (lf 99516071190675) (lf 1153027620231151776) (lf 3547567) (lf 99516071190675)) (node (lf 18143888220177) (lf 6107619411) (lf 3375457) (lf 18143888220177)) (node (lf 7315365933) (lf 8707908163813707907236) (lf 125354795368476) (lf 7315365933))) (node (node (lf 9597689991) (lf 1107989974220062870) (lf 9224480056518695862450) (lf 9597689991)) (node (lf 3691175955) (lf 6912794631) (lf 3211559) (lf 3691175955)) (node (lf 123708011454617) (lf 9076798002144061571222) (lf 3178861) (lf 123708011454617)) (node (lf 7449468967) (lf 9076870068535266164902) (lf 125357211287616) (lf 7449468967))) (node (node (lf 684626317392527492) (lf 4094074925) (lf 141303956283609) (lf 684626317392527492)) (node (lf 10330320810210796666888) (lf 1794255) (lf 3424567) (lf 10330320810210796666888)) (node (lf 56628540203047) (lf 6510338135) (lf 3539321) (lf 56628540203047)) (node (lf 11879702673) (lf 7315693645) (lf 131956697071716) (lf 11879702673))) (node (node (lf 7748434236364146507923) (lf 4362592311) (lf 141303956119745) (lf 7748434236364146507923)) (node (lf 10478020867438799912972) (lf 16040714383) (lf 3195211) (lf 10478020867438799912972)) (node (lf 96768164659336) (lf 9445746397715736690848) (lf 1179664) (lf 96768164659336)) (node (lf 3557187603) (lf 131407076245678) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 1098977826827436180) (lf 2023669) (lf 4630814725)) (node (lf 99516071190661) (lf 1613893) (lf 3375385) (lf 99516071190661)) (node (lf 53328528777233) (lf 186922480205844) (lf 3490145) (lf 53328528777233)) (node (lf 15906250925) (lf 1892455) (lf 1277980) (lf 15906250925))) (node (node (lf 11208417415) (lf 16845889723) (lf 16712130791) (lf 11208417415)) (node (lf 5838659591) (lf 127008023044231) (lf 3195179) (lf 5838659591)) (node (lf 55528894275589) (lf 123709622509721) (lf 3408241) (lf 55528894275589)) (node (lf 16040468655) (lf 136905372803303) (lf 1572928) (lf 16040468655))) (node (node (lf 113261375774854) (lf 106115557187741) (lf 1121531563521933528) (lf 113261375774854)) (node (lf 1261025489527668744) (lf 5436448781) (lf 3375425) (lf 1261025489527668744)) (node (lf 12282355879) (lf 123710025195735) (lf 3391869) (lf 12282355879)) (node (lf 12953460909) (lf 132507057823917) (lf 1884262) (lf 12953460909))) (node (node (lf 1946329107) (lf 106115691372719) (lf 3162371) (lf 1946329107)) (node (lf 6375858209) (lf 6510223437) (lf 3375445) (lf 6375858209)) (node (lf 127555161342088) (lf 194620404039779) (lf 105563317338136) (lf 127555161342088)) (node (lf 12550840499) (lf 1657386792527724592) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 11074117765) (lf 1396149973036711974) (lf 2007219) (lf 11074117765)) (node (lf 1677910035) (lf 565253) (lf 3490073) (lf 1677910035)) (node (lf 53330676293649) (lf 22817570836) (lf 3375461) (lf 53330676293649)) (node (lf 12684992653) (lf 1612349146650951718) (lf 123157516910646) (lf 12684992653))) (node (node (lf 1677795335) (lf 4362575931) (lf 16577781943) (lf 1677795335)) (node (lf 118207768879251) (lf 5436399625) (lf 3244337) (lf 118207768879251)) (node (lf 15369347237) (lf 6376087579) (lf 3391859) (lf 15369347237)) (node (lf 16040583343) (lf 16175145189) (lf 136353804124246) (lf 16040583343))) (node (node (lf 7674638256168252850316) (lf 106115557073053) (lf 1007675) (lf 7674638256168252850316)) (node (lf 720660063086346376) (lf 6376005711) (lf 3522881) (lf 720660063086346376)) (node (lf 15503646887) (lf 193520556818512) (lf 3506557) (lf 15503646887)) (node (lf 12953460881) (lf 1957999) (lf 12953460881) (lf 12953460881))) (node (node (lf 29138736029701) (lf 1441187619047702576) (lf 3252619) (lf 29138736029701)) (node (lf 4362346525) (lf 62128917192721) (lf 3490133) (lf 4362346525)) (node (lf 1433773) (lf 59930162520101) (lf 131951596797976) (lf 1433773)) (node (lf 12550824083) (lf 9445818464107210014896) (lf 12550824083) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8a2efc2ab0645 0x8ba158c2b1069a 0x144a113c227084a 0x86a117c49b0a92) (w 0x8aa108c211083e 0x50410845e183ea 0xc2419245e38132 0x118420583148bcb)) (q (w 0x122c2ad84fd0bcf 0xe2429185250912 0x14822f4c3c9053a 0x20c10345eb8ab2) (w 0x158c28145ed83d6 0x17c62b184ca8bdf 0x14442f9c5590aad 0xe3c20d83948beb))) (q (q (w 0x11e4252813a871f 0xea21cac00308ee 0x3422fbc4250856 0x17bc24b45f9815a) (w 0x17f60f582208bf7 0xc2418c45ff8172 0x180e04b80088c03 0x2e41934605811e)) (q (w 0x17cc29b46078612 0x140c2b184f68c13 0x105218bc3170c17 0x136229ec4910a7a) (w 0x105c22c460d8ab2 0x158c287445b88b6 0x18462f884c08c1f 0x1444309c55909f1)))) (q (q (q (w 0x16d41e085ae8c2b 0x12242a384488c2f 0x140a30dc5130c33 0x14441b2460f8c1e) (w 0x132c10f461d890e 0x187630e84f88c3f 0x145a310c60f0645 0x152427d45178a32)) (q (w 0x187e248861e8c47 0x121c312c5450891 0x18a630c84da8c4f 0x17c426b462b8506) (w 0x18be09e81828c5b 0x130a0ebc1d70305 0x7ac10486278c4e 0x18ce0f582088c63))) (q (q (w 0x115a31ac4390b81 0x7841ff46378876 0x12ec28684f28c73 0x115231dc17d0596) (w 0x574116463d8872 0x190621d84548c7f 0xcc2321c1f90429 0x15642a24645883a)) (q (w 0x107c11646478986 0x192e0fa82148c93 0x130a326c1930305 0x1464263464f8ab2) (w 0x149429d84fc8ca3 0xe1c32ac31b0ca7 0x57c21f83ae8caf 0x196e209831c8cb3))))) (q (q (q (q (w 0x13fa32ec61d063d 0x7840bc465f8a32 0x136c2a485468cc3 0x199630985448cc7) (w 0x8b2294c5630a51 0x5f2211c423085a 0x5840bb44bb8976 0x19a623884048ccf)) (q (w 0x22335c1e10525 0x8b2336c0c3017e 0x2f4004466f8882 0x19ce2d486718182) (w 0x156a316c62d0501 0x23400446758a92 0x18342ab46778126 0x24e04980e68c1b))) (q (q (w 0x139a33cc2dd07b5 0xb1c273c5130a92 0x133e2a484ce8cf7 0x12e433ec54108f9) (w 0x6741ed467f8006 0x5e21c5c38b0722 0x6761ed8197033a 0xb2c001867d09e1)) (q (w 0x121c2ab84648cfb 0x1a0e05c85748d03 0xd94342c5f508c9 0x1a2631782168d0f) (w 0xe12345c1eb0409 0x7d410b43858812 0x13e42ac84e48d1b 0x87a348c2c10d1f)))) (q (q (q (w 0x1214241469383d6 0x124c2a884ec8907 0xfec33c44858596 0xe340bc8391032e) (w 0x3ec32e44938286 0x11d4037828b00e2 0x10bc11b82390466 0x24194832b03fe)) (q (w 0xe440b4814508ae 0x6741ec82dd0306 0xe0a037c03b06b6 0x13e42908315081e) (w 0xf662728239890e 0x1344276c5190a11 0x190e04886428a43 0x60a34ac5e30012))) (q (q (w 0x21c18c469783f6 0x1a6e21984528d33 0xe8434ec43708a5 0x1a862fa83648d3f) (w 0xd82351c275051d 0xa742d746218c42 0x16841e485a48d4b 0x1aa618483228d4f)) (q (w 0x155424884cb0d25 0x1aae17c83648aab 0xff2356c68506c1 0xff41ee8405032e) (w 0xf763068462832f 0x13aa357c5210445 0x123c25044eb8a32 0x1ac614e831e8943)))))) (q (q (q (q (q (w 0x1612359c29d0629 0x10cc2cc458580fa 0x10dc35bc4530d6b 0x10c422946b98742) (w 0x188e311855a8d77 0xf1c14b8461063e 0xc6235ec38d0722 0x13fc35fc4650816)) (q (w 0x131c244848d0ab6 0x9242f6848d898a 0x11f400144ff8b6e 0x18e42ed46c188fe) (w 0x17b231cc3c70792 0x99c262828d0476 0x13162ad85550912 0xa3427b82670c3d))) (q (q (w 0x11a4205823b0632 0x7ac04184c508c2 0x1972262c5d10c72 0x176c08d82ff053a) (w 0x13140ef81e10ade 0x16a404183a5029a 0xe8435c85d102be 0x16a427f869f0862)) (q (w 0x46e0af86b90106 0x104c24484fb0631 0x123423282070ab6 0xc7c34782c285ff) (w 0x82420983188587 0x131626184f90413 0x160a1fec2f107f9 0x92417f411b8236)))) (q (q (q (w 0xf1c20044ff8106 0x156c1b2846105e2 0x13ec24384890a22 0xa742d044fb89f2) (w 0x58c34b822a8aab 0x187e0af85548b43 0x134a31cc1f50425 0x7e400444d3891e)) (q (w 0x1a7e0ad81828d2f 0x132235cc0830c65 0x19fc0be448f891e 0x19fe16e82a28993) (w 0xe341c886c3803a 0x1b1621981430926 0x1034363c48d040d 0x13fc12480830d93))) (q (q (w 0xb0c01e806e89ff 0xa941c68391052e 0x13fc2db406f8862 0xa2a365c5990587) (w 0x10bc1b2823701f6 0x60c24381ff0a22 0x4fc11d84c50012 0x1b1c099814502d2)) (q (w 0x7ac17c832900de 0x16a42ed84570106 0x56c365846d0b32 0x10dc21886c502be) (w 0x160c1d183a10076 0x1a4418f406f8236 0x176c2e882f9053a 0x7fe23685b682d3))))) (q (q (q (q (w 0x20c27f832982d2 0x1bc08d8583054a 0x12e625c817c8747 0x87c23e826d08fe) (w 0x53401f861f0006 0x63c11f80d7053e 0x104c186846108ca 0x155c24d83190816)) (q (w 0x121c24484cb09f2 0x143c28885130922 0x47417c865d06ca 0x57c05385a488fb) (w 0x13e4243849901a2 0x11f42e7829d063e 0x188c18c447d823a 0xc64205846088ff))) (q (q (w 0x131620483828913 0x78c20084fb078e 0xbec245856f0a4a 0xc7c32e84fd05e2) (w 0x47423e85d1053a 0xe941d082a50652 0x122e07d80d688fb 0x60a265c4f10595)) (q (w 0x11f42c144f184aa 0x1392037c06f0236 0xa7416084610be6 0x163c2c982f90792) (w 0x98412c81828237 0x8540a0869688fb 0x1834234421b8436 0x144e23e859689f7)))) (q (q (q (w 0x109e21382330d11 0xec0ad85130435 0x102c23245138866 0x13e42ab861f862a) (w 0x14ec29c4487890e 0xb02344c5150a73 0xa74273c36509ce 0x1c4289469185f2)) (q (w 0xe8c037859900fa 0xa74160406f8b06 0x342289c2f90747 0xbe432e4697814e) (w 0x1b2e2f584e48d8b 0x852366c0210429 0x14ec27446cf8332 0x161224ec49d09d3))) (q (q (w 0x1a3c18d45858106 0x35c11783648da3 0x4740898588845f 0x1b5630984988da7) (w 0x11de23c84770005 0x2b42fc85fb064d 0x1abc19344798612 0x1abe05681eb0bf7)) (q (w 0x17042cc83090b52 0x534152843302be 0xc6436a80d08daf 0x1b6e36a83188db3) (w 0x115a36ec0a70445 0xe841ad8437067a 0x1be2c1806f0dae 0x13dc2488503064d))))))) (q (q (q (q (q (q (w 0x152424d44918632 0x1b5e13782248937 0x170236fc1eb0445 0x11f434a46e1869e) (w 0x1a4a34ac43302b6 0x1034232462d8c5a 0x136414046e3840e 0x18b6124862c8dcb)) (q (w 0x34424f8651040d 0x1b9e20682068ca3 0x1a4a02ec04900b9 0x142430346e984de) (w 0xa9437484d10a32 0x17ea284c5c10b52 0x1bae152814d0172 0x16dc376c46d0bb5))) (q (q (w 0x94404386c68ddf 0x1bc601e82c68d8f 0x16dc23685130bb5 0x156426684e50dd2) (w 0x174414e831509f2 0x1342b745138816 0x1a44091810b01ce 0x1c404385db0236)) (q (w 0x17442db832908da 0x10c4289844f0862 0x1b9208dc14d054a 0x155c2ac826f021a) (w 0x144c08d824908ca 0x10c403782a5029a 0xca617c835e8237 0x118208dc11b0b51)))) (q (q (q (w 0x57c08d444f8792 0xf3412784628237 0x170418486ea8a27 0xd7a2abc5a903d6) (w 0x43431046e58c1e 0x57c2ab46eb869e 0x10dc08d84570672 0x16a08dc06f0742)) (q (w 0x140c354405b8376 0x4341b041bb8ac6 0x1aa621884568aaf 0x1664379c43308ad) (w 0xe8421b83390deb 0x166237bc11b00de 0x143c194411b8236 0x1bbc152834f0376))) (q (q (w 0x96e12d84f08377 0x6ee37b81bb0b81 0x86a0ccc19904c5 0xd3c310421b8866) (w 0x170418485970232 0x6ec10d815b08fa 0xa9437b811b0c0a 0x166208dc06f0076)) (q (w 0x6ee2db814d0a12 0x16642cb808702d1 0x86e152825702d3 0x97c0b4c2a502d1) (w 0x9ea10dc21b0306 0x48c079828f046a 0x6ec10d81690cee 0xb3c1728345032e))))) (q (q (q (q (w 0x10c419c82b9059a 0x10dc34d845308b2 0xd6c1d283a10076 0x57c0ad811b00de) (w 0x172c19d845a80df 0x46e18486ae81e7 0x1ba20b4c611040d 0x65e2618559099a)) (q (w 0x116c19a811b0b81 0x172c2d486b7054a 0x1bc079814d0b06 0x3ce0af84370742) (w 0x11bc2db82490bd9 0x16a4079806f0b96 0x16dc0a6819702be 0x3cc03785cb08de))) (q (q (w 0xc6a08dc15f0b52 0x65a0ddc4630816 0xc242fd4197829a 0x12c04e866d0b82) (w 0x165c09280e701c2 0x65c1038071010e 0xcec0af85a903d6 0x534124811b0b06)) (q (w 0x172c23785b7054a 0x1bca08dc0f300de 0x46c37a41978676 0x11e210dc4370742) (w 0x16a42cb807d0222 0xcd42e0815f0d2a 0x16640cb85830436 0xec15284370236)))) (q (q (q (w 0x172c23785b70742 0xc52079c0f300de 0x44614e84690c46 0x119208dc5630a3d) (w 0x180210dc6010c46 0xcd431e423580fa 0xd162358452859f 0x9e21d0c437076e)) (q (w 0x32a1d2c17f0302 0xb22003c007000a 0x11bc16744598d1e 0x130e33a8522859f) (w 0x13c60fa86cd0c71 0xd9e19983670661 0x14262f2860b0631 0x95e12b825f0305))) (q (q (w 0x33a12fc2970725 0x1a9418d45638db6 0x11fe23f84648c23 0x33e163849d019d) (w 0x127601c803b0459 0xb1231ec2eb07d9 0xcc07246958d96 0xc2415584908d5f)) (q (w 0x39c00d82168923 0x9dc12b46b7812e 0x1a8a366c293052a 0x7740ea818304ae) (w 0x188c23341d58d9a 0x152429141dd863a 0x148e3298382863b 0xdba296c53b0a59)))))) (q (q (q (q (q (w 0xdb21b7c30106b2 0xc521a0c3570682 0x14ec292436d8c16 0x10dc1d986a88a4b) (w 0x1a8e1db845a8a77 0x8c40cc46db88d6 0xa4a0ccc217042a 0x13e430f46ef8366)) (q (w 0x15142a485590ab6 0x151a27cc4450a8e 0x151e22284650cea 0xc942a4c5ef0a85) (w 0x60a30fc309088a 0x199418c467584ea 0xc242dd4665888a 0x1bde15585bc8deb))) (q (q (w 0xc9c1c3811b0a05 0x46e1ba82ab053a 0xeb2281c1b50c99 0x18241fb464d806a) (w 0x10ac109460988c2 0x10ac10b46f98836 0x120c00146fb8836 0x1bf605c84908907)) (q (w 0x9e237fc1650459 0x52410b42798462 0x6f41144701886a 0x17840dc822c8e07) (w 0xdd41cd470583ea 0x1c2621f85e08e0f 0x9e62f0870504f1 0x85a385c3090cc9)))) (q (q (q (w 0x1b4416246cf8d9e 0x137e27084de8da3 0xe7217ec2fd07ed 0x8521fbc2ab06ea) (w 0x10ba13cc1f504f2 0xdc114470d80d2 0x142618485088e1f 0x18e2388c0b90b45)) (q (w 0x10ec2f047138866 0x1a36219868c8bc3 0x168238ac43b0d35 0x106421345a1887e) (w 0x109e21984928833 0xa240c4810005 0x12d40be400388f6 0x5f625b817c88f7))) (q (q (w 0xb2a249c4ef0595 0x13d416544b589e6 0xdde28e83768597 0x10562ac853f0829) (w 0x128a24fc519093d 0x154425644a389c2 0x11ee2a8847a895b 0x5f2001c5530005)) (q (w 0x154c249417d8aa6 0x129e2a084a68927 0x1202258c5410961 0x143425a44818a1a) (w 0x12ae26a84aa896b 0x89a25bc43309e1 0xf0421344d58b42 0x11a41e38392884f))))) (q (q (q (q (w 0x138631482848727 0x7be0f781ed0991 0x13be13780b90441 0x13c60af843f0759) (w 0x79a279c1990451 0x191c10341e7836a 0x85a27ac1eb088e 0xa02286c14303f2)) (q (w 0xbf228cc4490cc6 0x174217ec1c90792 0x9bc2d4451d853a 0x15060f584ee8a7f) (w 0x9bc0f581690bfd 0x74c0ed867482d3 0x19f20e9c295051e 0xc7a0edc30d0616))) (q (q (w 0x1b5418f455180fa 0x4cc1c3455381ae 0xc54038840f0422 0x156630985eb063e) (w 0x193c309865b040d 0xbfe36482fe8b43 0xd82314c0a10d81 0x7cc11046478696)) (q (w 0x5c18f41f38142 0x1d404f80d0802f 0xc6420982208cb7 0x126424b86130be2) (w 0x18a224bc0a701a2 0x29c11046298156 0x19d61e483828cc7 0x90c364c45f08c9)))) (q (q (q (w 0x6a40d382248487 0x1c660c384688e2f 0x1c6e1e782a10471 0xe7238ec23f0d91) (w 0x69c383402d805a 0x14942a541ab8356 0xb8417183988e0f 0xb6015802c85c3)) (q (w 0x354171c4a10a9d 0xdd41c1471f8896 0x1c8e171844c8e43 0x1c961e8818708c5) (w 0x1c92393c4c508c5 0x1c621c2c3d1070a 0x14c41e947198312 0x58c1d444b5896a))) (q (q (w 0x19ec1b2453187d2 0x1c9618583148cf7 0xe72394c4c30705 0x99c146472b8a56) (w 0x1cbe16f83608e5b 0x121a1eec3dd0501 0x8e22acc5590476 0x17ac1c142398792)) (q (w 0x135c2f882208e63 0x1cd622e84608e67 0x92c1e684fb0509 0xb9e17383ec89f7) (w 0xa0a39bc61b06c9 0xf3c1c141ab8356 0x9bc110429b8536 0x1cbc1b24739814e)))))))) (q (q (q (q (q (q (q (w 0x9b40a7821e8e5f 0x1cee0a88222843f 0x8a2299c53307c9 0xf1c234473d82ae) (w 0x151414e85588e7f 0x12640684741889a 0x1b5e05386d68e87 0xea22a3c40b0a8d)) (q (w 0x924231474581e6 0x10e419c845488c7 0x1d2604a82148e8f 0x77237fc43f0dfd) (w 0x6ea0eec409081e 0x149c292865f0aba 0x102c32a41bb8706 0x119e0ee84670706))) (q (q (w 0xaea2aec5eb0c49 0xcc41ac8625806a 0xcc3264655865e 0x143c2f783248c9b) (w 0xc9620583248e97 0x9241e4872908d1 0x1d2e3a583608e53 0x177a3a6c0c5065d)) (q (w 0x108c198474f8bde 0xaa41cc4423818a 0x1a241b2475187c2 0xd3c2f2468987ea) (w 0x38401880e68ea7 0x1a8635084688eab 0x177a30dc61b06bd 0xe321b6c29d06da)))) (q (q (q (w 0x114a3abc3d7028e 0xea23acc437076e 0x1c0a3adc3a700de 0x1c3c2f04703837e) (w 0x1542387c1f50876 0xcf422d475d853a 0x19d61ba86748ebf 0x1d861ba829d0cad)) (q (w 0x1d8e18c862308cd 0x11a23b2c0990e01 0x17d61e586ab0bea 0x1c6612587190509) (w 0x150a3b3c0ad064d 0x88422487698be2 0x7ac103476b83d6 0x1dbe02580928edb))) (q (q (w 0x3423b8c11306c9 0x47406847738942 0x1dde13782828eeb 0x1c1e22387070705) (w 0xc523bcc1430421 0x21c103477b8c26 0x143621a850c8efb 0xcc23bfc4a70275)) (q (w 0x382197c32f05d2 0x198a3c0c33b025e 0x1ccc140478383d6 0x1e1621982148e67) (w 0x116a3c3c4e90589 0x11423c4c33b08de 0x114621c833508d6 0x1e2e13781050501))))) (q (q (q (q (w 0x112c2a780a70ee5 0x1e361bc83908ee7 0x115a3c7c1a107b5 0xf0c22d47918776) (w 0x1b5636a80d28f27 0x14123cac13302f1 0x46414047978e62 0x1e6e0b081748f33)) (q (w 0x5d23cec2490501 0x10ec354479f82be 0x1e8e0af822c8f43 0x110401980350845) (w 0x7d421a82168f4b 0x1ea609280de8f4f 0x17e23d3c1430f4d 0x6dc1f645f98106))) (q (q (w 0x50c0fb8212836f 0x75e0e681d68f57 0x54a3d6c43f0451 0x54e1cc839d035e) (w 0x1c1a3d7c37909e1 0x22424147078792 0x134c28047b180f2 0x7be0f782068f67)) (q (w 0x1eba085c10b06c5 0x1dfc25c4363876a 0x8140c684688eff 0x6362f9864f049e) (w 0x2e426884ed0bc9 0xc243a545ff8bfe 0x3423d7c34f021a 0xc2408d47238e46)))) (q (q (q (w 0x1ed604b87008237 0x19ea386c2370e19 0x9dc39e467b85f2 0x1ee6155839c8f6f) (w 0x35a31fc0c90c7d 0x5d2171c44905c6 0x3923ddc1410032 0x10cc3a347a58f4a)) (q (w 0x1efe17d83648f7b 0x95621a82550f55 0xae2087c10f01ad 0x8a23d5c3a905d6) (w 0x92423447c183f6 0x1f1602580e68f87 0x1d6a245c03d0915 0x110431f475b886e))) (q (q (w 0x108e22084228c7f 0x13ea1c2c1850709 0x10841d744fb838e 0x116418a43ab8756) (w 0x114a1d7c309053a 0x2b428444598876 0xc4405183268a13 0xf0c22c40a38556)) (q (w 0x1f1e05684908623 0x11fe206841308fd 0x1f2617c83c90d41 0xdd43e5c2ab0731) (w 0x11c0ae81748f9b 0x1f4615583268f9f 0x22e23b84950115 0x125605f808f01c1)))))) (q (q (q (q (q (w 0x45e17d81170e6d 0x1cdc17c82fb0ad5 0xd7c30785e48ad7 0x69c0d783f48c1f) (w 0x1f4e26f827e87eb 0x101a3eac10501a9 0x12cc0aa47d785e2 0x1bdc2e947d98902)) (q (w 0x8b237bc3c30776 0xed41d447db8bee 0xb2a3eec37902be 0xfbc20047df8f62) (w 0x1f8622c85a88803 0x3923d0c3c10f41 0x10dc2eb47e3808e 0xbcc15382c08fcb))) (q (q (w 0x82c1bf81dc8fcf 0xf3c31d41dd8822 0x5dc00d817086ff 0x4bc19b83708037) (w 0x104634f83aa86e3 0xe5234ac6950705 0x561028207002a 0x17ac18d82030711)) (q (w 0xa7422285450c26 0xab43d88376872b 0xadc1d643778556 0x22a34fc43d02c2) (w 0xd24265408b80c6 0x21c37147e9869a 0x1df2371c5f30c9e 0xa6433e477d848e)))) (q (q (q (w 0x1e8e21f87a28fd7 0x1fb60f580ad0441 0x151424786130411 0x10fc3ee42098a9e) (w 0xd601a82b88fbb 0x39a3f7c0c50459 0x6ea3f8c0e500ca 0x34a0ddc2510792)) (q (w 0xf3431d47f38106 0x1fde15582c08feb 0x1aba3fcc0c10571 0x31407246af806e) (w 0x1ff616f867c8ff7 0x137c3ffc24904fd 0x8a2400c4450a9e 0x4741414803883e))) (q (q (w 0x201e12484e0900b 0x202620b84250425 0x18ea405c03b0575 0xa741ec480d87c6) (w 0x14421d1c3a30792 0x120425943d98472 0x14941c144b382a6 0xa741ec835e901f)) (q (w 0x20c2d043d985f2 0xe0c36582c08b43 0x204631186b28d97 0x342409c29d0635) (w 0xf43ca48158142 0x14ba3cac2c9070e 0xc25e447b88f6 0xe0e58041007e))))) (q (q (q (q (w 0x92c25ec1c704fd 0x142604185088a5f 0xa020bec17d095d 0x5c09d44af84ce) (w 0x5f60be8154802f 0x100a40bc14d0f71 0x10241cd4403860a 0x1d3e3a785429033)) (q (w 0xe6a40dc0bb0d81 0xa8a0d8c1ad0362 0x47c3df481d803a 0x1efe04486c0823f) (w 0x204a40fc24d08c9 0xaf406948218612 0xaf6184831b064e 0xa9e14f82a70cf9))) (q (q (w 0x60a33ec1650759 0x8ac13bc27504ee 0x9ac13884b89047 0xa6415682a684d7) (w 0xc9c05b87b084e3 0xc2414c82710596 0xa9e1aa835300f2 0x209615680b7064d)) (q (w 0x209e091812f0b19 0x22a378c6f101bd 0x9b425d408b816e 0x151430986b2816f) (w 0x1f42414c3090896 0xf5c1c6460b8c16 0xe4a415c3bf027e 0x10d43bc86fb0476)))) (q (q (q (w 0xa9c2cc43938286 0x17bc18a82970726 0x15142a186130be6 0xc2403885d1088a) (w 0x75a153c70b1052 0xa54147839384ea 0x54e01681528e17 0x1e32416c40d0409)) (q (w 0x61413f482f876a 0x12ea418c205002a 0x1192419c23d048a 0xab41934835905a) (w 0x20de1ba8386864f 0x16142b880870ae5 0xc9e05d83268ae7 0xe222c2c04d01cd))) (q (q (w 0x50c41743898792 0xdd4365482f886a 0x7640c146cb8556 0x50c31c483983a2) (w 0x264004483b886a 0x2e42cf483d8122 0x11142a48322907f 0x91409a82048a93)) (q (w 0x816018816e826b 0x210618482710629 0xdde1bb845d0829 0x111220ac1fd0f45) (w 0x7d43d185d70e9e 0x210e05c85a88e9f 0x166430f809d0e9e 0x1c9a3a7c2a70612))))))) (q (q (q (q (q (q (w 0x15141ca855b0bd6 0x176c22283c90c32 0x147421584f10772 0x175c1b187a30ba2) (w 0x152418482a50556 0xdda1cac3090b52 0x2cc0f588411052 0x17bc19185450c26)) (q (w 0xc241ca844b0a86 0xa9c3a7861f013a 0x112c2a286130632 0x7d43d142a78612) (w 0x7ac124820686ef 0x5560d68154872b 0x1faa0d6c3c70d29 0x2042414549853e))) (q (q (w 0xed40ba461f80ea 0x50c3c6474f82c2 0x75623881d48f1b 0x4ea3f5c4b10995) (w 0x73412b418b8316 0x48c414c70b0d9a 0x13ce0fa84f29083 0x1eae1dd87ab0759)) (q (w 0x1602422c63d0751 0x1a52423c59500fa 0xdcc152803d0792 0xea420881770bb6) (w 0x46c2eb83bb0742 0x2740da851d0ba2 0x55c38287030452 0x1b3c099847d04b2)))) (q (q (q (w 0x10ec219868d042a 0xa9c0fa87a70bba 0x104624e83ac8743 0xf241ba87970fa1) (w 0x49419d80e08f2f 0x212e1d085989093 0xc8442586e10b95 0x213615385dc9097)) (q (w 0xdec217806d0011 0x1c3c0af8233109f 0x66427982630bc2 0x1b3c10a843b0f4e) (w 0x1a340a081f50866 0x214613e8071109a 0x214e2cb807d0b05 0x1c442588510b31))) (q (q (w 0x172c08e874a90ab 0x27433983a10b06 0x8540a0847d0e0a 0x177421d84330d1a) (w 0x7d410e82a70612 0x214603888510743 0x166242bc10d0e95 0x9e2428c85510a2)) (q (w 0x21560fa86cf1046 0x2166094846f1051 0x96a42dc25d0b6d 0x8542db87b78f6e) (w 0x7d42ee843b0866 0xa9c428859900e2 0x2176060800890a3 0x11f40a086710e09))))) (q (q (q (q (w 0x7d404a87490d1a 0x32a3a4c4330876 0x55c11481b5040a 0x81621d81f508fa) (w 0x8121d0c84b0741 0x195a102c091041e 0xeec1d683730a3a 0x12742e887610bae)) (q (w 0x20ec09980cb02ba 0xc2419082050e26 0x816048843b03ea 0x83e116815d0011) (w 0xe840488099040a 0x10ec0fa88510e92 0x106442743a1909a 0x13ca20cc15702be))) (q (q (w 0x10ec20c843b0866 0x7d421982150f4e 0x175a20cc68d0282 0x17440bb83bb0ec2) (w 0x57401882310a06 0x85409984190e1e 0x7d418487a70d1a 0x19430144198866)) (q (w 0x106403280cb8196 0x21341d0885104fa 0x30404d44f38642 0x13cc301c065000a) (w 0x213413e88510832 0x9f41d244f38742 0x13dc29487b88e1f 0x86e10d84090632)))) (q (q (q (w 0x1c14118870f0305 0x22387c5e10876 0x4f41bd81830e1a 0xdee25b87131076) (w 0x8b40ae81990e1e 0x13cc1bb85e10e0a 0x213421d84330742 0x8521d0c1f504fa)) (q (w 0x13ce21981f510b6 0x26410780950409 0x213421d84f30122 0x2661d081f510a2) (w 0x106403286030195 0x1cf2065c84d0642 0x1e14367825b04ee 0x816219843b03ea))) (q (q (w 0x22107c1f50f6d 0x194301820f096e 0x213421d80cb040a 0xc2411d821a8197) (w 0x10cc2d8819906f6 0x53438285e106ee 0x213421d822d02ba 0x4f4389419983ea)) (q (w 0x32c0cc820f1046 0xe8404c884d0876 0x5da04cc85103ea 0xbac0c181d9006a) (w 0x17dc27881bf0c7a 0x7ec21582270776 0x1af201ac43b045a 0x1662065c40906e6)))))) (q (q (q (q (q (w 0xeec34e40998132 0x8161f483a88333 0x1c401e86d50635 0x44210dc21102ea) (w 0x7440bc43778476 0xe861a7885686f7 0xbe430e44198172 0x182c35944b78d66)) (q (w 0x41c3a544f38612 0x127c27682bc8bef 0x182e26684d10c26 0x152230ec0b90f5d) (w 0x49c145469d8166 0x1b3e40884648d7b 0x176c40483c30de5 0xcec367844f0476))) (q (q (w 0x1b56359865f0abe 0x1c161e1846b08b5 0x1b5427e8409101d 0xa742ed83c90d66) (w 0x1b5619d87050612 0x1c14386c5e90bb5 0x213436a81330676 0x117c1e8837e8dab)) (q (w 0x1b3c08881a508ba 0x254108823b08fa 0x1316262844e86ff 0x1f9a1bdc3c306f5) (w 0x172c243837f09ca 0x84411d8309053a 0xfa43ad437f812a 0x60c2ed85d70786)))) (q (q (q (w 0x1b3c11d821503ee 0xe1c204837306ea 0x17a435984fd0a4a 0x254184829d0b96) (w 0xdfc099813d0866 0x13121bfc6d5109a 0x13f432f85250abe 0x22262c6b30792)) (q (w 0x1c4e0bc870f808e 0x2c00782c50dee 0x12ac0c18139032a 0xe1c31d82cb034a) (w 0x117c1e483d1079e 0x1b3c088840908ba 0x85c11d81f703f2 0x213421983210422))) (q (q (w 0xc2435984fd0a4a 0xa742ac84e50fce 0xf0c41c87128017 0x11c1dd879a8e27) (w 0xdd438980090ba6 0x84c0f481f70a7a 0x10cc367844f0476 0x1acc32f855f09ee)) (q (w 0x14f60f1856e889f 0x14f400481610ba5 0x1bcc06e817902ea 0xbec15586f70fca) (w 0x4e400783af058a 0xb2c1e483d10956 0x11741c1829b070e 0x23c04b844f0812))))) (q (q (q (q (w 0x149442683210016 0x1f9c18486b309fa 0x2e14e855909ca 0x165c236824d0b6d) (w 0x1f942ed83c308a6 0xe1c20483750d9e 0x149400581330bd2 0xa742e586b309fa)) (q (w 0xdfc42684330612 0x19e41c6400b8daa 0x12c1bd400f8722 0xf0400740dd8e26) (w 0x9840fc80dd0ba2 0x1bec10b847d04b2 0x3e21980950422 0x3c06ec1430ba1))) (q (q (w 0xf6a007c00b109a 0xb74229826308da 0xe3421281f70342 0x1de437d82170722) (w 0x17440a183c10866 0x5d440b85d68273 0x32c00480470e9e 0xf0418c84f70a52)) (q (w 0x1c404780970ba2 0x3c21983090272 0x2c06e884d0016 0x25423e82108017) (w 0x32e08c84b6801f 0x1f4416083490d39 0xc9c15585df0562 0x197c35940dd8612)))) (q (q (q (w 0x4e61ba83870a4e 0xd12130c29d0612 0x2b43cb42638786 0x160c28e85db0bae) (w 0x16a413182c58612 0x1ecc11143278866 0x1c40f4814d0636 0xddc10882130436)) (q (w 0x14742ed80ad0792 0x16a419383bb0b06 0x174421982630612 0x86e005884d0132) (w 0x16942d182f90d95 0xc9e2aa859f0d4e 0xf0c1dd85d1058a 0xc8410d833d08ae))) (q (q (w 0x2c42684330132 0xb041ef83fc8437 0x160a160c2ab0f9a 0x1c42d487e50f8e) (w 0x26410d8425042e 0x86e005884d0866 0x174a130c2610af9 0x984056811b0bd2)) (q (w 0x86c099870c858b 0x213421982630ba2 0xc2409c85a2868b 0x46c3f24139853a) (w 0x4cc09c8261015a 0x2c04c811b886e 0x174442683450436 0xeec16283268273))))))))) (q (q (q (q (q (q (q (q (w 0x26408d84570786 0x86c099884d0866 0x2c1908139067a 0x10dc3c8411b8ba2) (w 0x109c361838c8273 0x10cc1bc878d0332 0xf6a10dc1430782 0x10940d082dd04c6)) (q (w 0x85c1088391071a 0x50c1e084330df6 0xe34011867e84c3 0xf406942638722) (w 0x14b41ce814d02ea 0x1d9c28585070942 0x175c15585a9015a 0x1c40a183090b06))) (q (q (w 0x10cc130826306e6 0x98610d81430782 0x10842128263042d 0x115c130833c858b) (w 0x46c1e08143058a 0x213421980990642 0x7dc317400b8016 0x1fd204cc2150422)) (q (w 0x2c2cc411b8796 0x1eac002814a8017 0x105c0ba81770326 0x148c18a40058836) (w 0x9861a785f68327 0xe2a141c1c50505 0xcec38242a38546 0xb041e38192864f)))) (q (q (q (w 0x13dc294829d06ea 0xc2435984fd09d2 0x1de437c82628583 0x64e14e8192868b) (w 0x9241e483090221 0x71425c41118016 0x44608885da86ef 0x4421bdc03f01a5)) (q (w 0xd21bfc84d08d6 0x182c3f6403582be 0xdfc2e84387815a 0x135c412883086ff) (w 0x13442f8864f09da 0x13bc1378079099a 0xe2e0f5830902d2 0xe7626f848f1061))) (q (q (w 0x17bc24f865f0579 0xaf62f684c1098e 0x2a1d7c15f0f55 0xcec2c183db89fe) (w 0xf7e21883c10c6e 0xdf41ef838b0b51 0xaf21c5c00b0492 0xdfa15ec083015a)) (q (w 0x155a1bfc84d0716 0x121c1c5c511069e 0xff615586ea87bf 0xdfc2e544218b9a) (w 0x109e27f858286ff 0x59a1b6c30906d9 0x13a4378444f8366 0x1f44248850700e2))))) (q (q (q (q (w 0x121a255c2ab0612 0x1444058845d04e2 0x155c1d086ad0c42 0x924184834f021a) (w 0x17fa058c37f0016 0x13a406e437f84de 0x37627b84fd0bde 0x16da1d0c29d0989)) (q (w 0x2c442685cb08de 0x13061e086a8896f 0xf4a262c2f90c1d 0x2c42db43d388f6) (w 0xbe437285de8163 0x1312276c34f08f7 0x148e190809d0dc2 0xc8423d80350bad))) (q (q (w 0xd3c25b884d0612 0x213405886ed0a46 0x210c2624523896e 0x148c2ed84b7069e) (w 0x2c642680b108da 0xa1e0eb82870f81 0xd7a135c6c104d5 0xeba25bc3190c2a)) (q (w 0x16843a143af8876 0x20c12480a9020a 0x10c42c185b70a3a 0xc9c058800b0622) (w 0x9240b44311909a 0x160c2db85a90106 0x2134193800b0622 0xf0421884588623)))) (q (q (q (w 0x44608885d0898b 0x16da291c3bb08b5 0x213426283110222 0xc241d0453d8162) (w 0x5ae0b5822c8aaf 0xcec22d83c10221 0x4462c1884d0162 0x185c2d880b909e5)) (q (w 0x166c19d845b0776 0xa9c29e81110aee 0x446188884d0162 0xc46303852109dd) (w 0x57c1d7864d0009 0xeec0cc841b0876 0x1fb407b85e4800b 0xf6c2db44ef8bf2))) (q (q (w 0x131400241118222 0xb041ef85c4800b 0x804190829d000a 0x2c41e1800b0492) (w 0x1421043db909a 0xc2419083db0b86 0x2134262800b0402 0xe842e943db8162)) (q (w 0x10862ab85c687bf 0x1084290c34f06d9 0xc84002830907be 0x2134058800b0402) (w 0x13b42e643df87b6 0xf7c2e185cf000a 0x804184832107b6 0x2c442684c50016)))))) (q (q (q (q (q (w 0x54c14d87ea87b7 0x14a4292834d0692 0x13cc1ba82ab06da 0x1acc2d884f709fa) (w 0xf6c2d685af000a 0x2c10083090642 0x2134262821d0222 0xf0435d429b8162)) (q (w 0x172c20c85a887b7 0x16dc14d81110612 0xf2404387628223 0x174c2c8823b053a) (w 0x4bc19388590e16 0x5aa14dc5c50afa 0x4bc22a80e5083e 0x5ae21d87890676))) (q (q (w 0x15fc160c3c30581 0x21642b985710376 0xa741ba820102d6 0x16320b5c4f3013a) (w 0x171a1efc8271052 0xf7c04381bb0582 0xdd414e816b0af2 0x5ac002829a82d7)) (q (w 0x5ae10083090642 0x172c1dd87890b05 0xf4368429b8bae 0x4bc3c080e500e2) (w 0x5ac18486830676 0x13cc04e82ab053a 0x5ac279883f0536 0x444058800b0536)))) (q (q (q (w 0x142eb416b909a 0x174a14dc321000b 0x1d4a160c3c30776 0x95c14a43df8e22) (w 0xf1c3eb44218246 0x774233879508ab 0x10842cb808704a2 0x106c1ef875b07d2)) (q (w 0xa740f087e508a6 0x13a42f78501091e 0x157c14d84fd0a4a 0x80435984f70cbe) (w 0x176c18483a10582 0x213408880b10016 0x1d7c184816b0742 0xc841d085210582))) (q (q (w 0xd6c42680b10612 0x804002416b82d6 0x2a427940058642 0x134c05684ee83bb) (w 0x13dc2f785010942 0x20c184831b0b52 0xa740ee80050016 0x2c0b5884d0162)) (q (w 0x1c0c18083ee800b 0x172a0b5c3ff080e 0xf0c14dc5830f12 0x36c17884aa8583) (w 0x6fc0bb80b9080a 0x48c21082930372 0x1340bc430183c2 0xbec105856f0266))))) (q (q (q (q (w 0x94428080dd091e 0xc042cb80870d32 0x10c43f085d703d6 0x1400583090ba2) (w 0x116c190833d03c2 0x2c442681110786 0x10c42e840dd86b6 0x2c416080dd0332)) (q (w 0x376002884d0222 0x1742160c3c108b5 0x2134088829b0782 0xc24276429b800a) (w 0xc6e00285d08603 0x114c3f284ed0bb5 0xc2418d83c10862 0x374426831b8162))) (q (q (w 0x1cb43f640dd8536 0xa6e15e860b0476 0x8ec13380fb051d 0xaf4305822108f2) (w 0x175c0f580ad0556 0xf0421881990fc2 0x2c400580830ba2 0x374002884d0222)) (q (w 0x2e1a78508800b 0x2c60a882b30bf5 0xc4205bc269016d 0x21c2cb40dd8556) (w 0x2c605d80b08223 0x1eb205dc0650459 0x75c0bb419983f6 0xaf642283ac8567)))) (q (q (q (w 0x62e35c818b0bd9 0x1f6a1a2c1430689 0xf8440643df887e 0xfbe0fa87b487d3) (w 0x7521ffc43f0a61 0x2a404541d58252 0xb1620b82c48117 0x6ea1a2c4350689)) (q (w 0x94437141bb810e 0x986054826088f3 0x52255c12101cd 0x116200ac17b047a) (w 0xe4278417b8776 0x60a11ec3bb075e 0x7b410341b5836a 0x8340c28284875f))) (q (q (w 0x2f420a44c5848a 0x79e1d281e6882b 0x194212fc3c704bd 0x7ac056811300f6) (w 0x5fc0c0827a89db 0x9ee0f884c88303 0xd92277c1e302ed 0x4042cb42f785ee)) (q (w 0xa040e380b68a13 0x2cc40d41c7850a 0x9b4134817c8167 0x14ca290c76b0446) (w 0x1f341fb8493035e 0xacc13a8198835f 0xaac05184b28333 0x560f680148147))))))) (q (q (q (q (q (q (w 0x28e2f785290145 0x7b601f80410a1e 0x5ba13ac29d0471 0x50400781cf00b6) (w 0x16e026812100a6 0x110419c86450c6d 0xace32f831e839f 0x6ea1fbc3130ca9)) (q (w 0xf1c23141bb853a 0x14616c80508927 0xf9c195849d0571 0xb661d483ad045a) (w 0x200a0dcc1b90ddd 0x17ac39043e7882e 0x6c0278176882f 0x12ce14e8720893b))) (q (q (w 0x20406b8011063d 0x1444309851b0942 0x13b612884ec8a63 0x3606a800d01a1) (w 0x14ce38c871d0971 0x10dc1bc83b3074d 0x11243b487168a7b 0xa426445778c56)) (q (w 0x89400680d503e2 0x7cc25085770442 0x896224854f09a6 0x1096212842d0659) (w 0x18642ad855d0e4d 0x157615385aa885b 0x58c26a81bf07bd 0x1bc324457782fe)))) (q (q (q (w 0x117c22e811a80df 0x4a412b828e8b5b 0x170e1dd879e851f 0xe3a00ec01d0339) (w 0x81c099840d0926 0x10020cec249041a 0x22106c2cd05b6 0x5d43e782db8096)) (q (w 0x1c3a200c41502be 0xef435d44938096 0x42425f81ca8b8b 0x12fe03c87be8397) (w 0xe7e0a882af073d 0x3de1af80f70e6d 0xd7a15dc2e50575 0xbe430d42e586a2))) (q (q (w 0x184c2f9848886a3 0x12ca244c4490a8a 0x19922e6c55b063a 0xa7421645cf8a8e) (w 0x80c1c4442d8792 0x103c30985eb1026 0x112c3838545085a 0xcd41964203853a)) (q (w 0x92c05b43898872 0xf2425940b7838e 0x88401f827a838f 0x133c06a800d03e6) (w 0x204240400d8936 0x6f41f641f380ea 0x190213dc3ad074e 0xbe41d143a78676))))) (q (q (q (q (w 0xc5434787f68747 0x10240c943158612 0xeb623081938816 0x6aa216c0950f51) (w 0xd120d5c3750362 0x11fc10541b18782 0x17cc41a420b891a 0x4b42b743458c9e)) (q (w 0x10401f80a2891b 0x11602286668147 0x10ec267c46d0b89 0x63c0c484e08b8b) (w 0x19403580f0831f 0x94c1e6846880d7 0x94e19c86f281e3 0xde43f287450a79))) (q (q (w 0x8403380088a7b 0x15e0e0805680cf 0x7061ee840d0e65 0x60a17ac2f507e5) (w 0xce409c43dd837e 0x15dc31e83de87e7 0x6841ee45778656 0xf761188407080a)) (q (w 0xe341c882dd0039 0xc24130401d828a 0x1016342835e84c3 0x10dc3ad841b08ad) (w 0x17de23686a28bcb 0xeb22fcc46d0f25 0xbbc02b45fb8b9a 0x10401f86c080af)))) (q (q (q (w 0x182e220874c8bff 0x183e0388299063d 0x1a7a016c02d0e75 0x8b230ac379076a) (w 0x185e22081fd018e 0x100e0f284710805 0xbf41e484170a6d 0x105e1a5863a85fb)) (q (w 0x79609581e500c1 0x132a0c3c1870449 0x17cc39345378bfe 0x6fc1f646198bd6) (w 0x8c40ca81b487db 0xeec3dd868c832b 0xcc20dac14102be 0x13ba197c32f0c4a))) (q (q (w 0x2941354331809a 0x294360426b813e 0x8c432544ef813e 0x186c03687088c37) (w 0x1c22034c43500d2 0x8cc11b864b00ca 0xde421f8069085e 0x18e2034c43503ea)) (q (w 0x60c0a3838d0342 0x1a421a837902c6 0x1b40fa80ba80db 0x68410c40bb887e) (w 0x51e21a8147071a 0x2ec0a387030305 0x10fc034806d0752 0x1c02034c1f506f2)))))) (q (q (q (q (q (w 0x1b621a814904c6 0xde421f81650821 0x1b4034800903ea 0x1d5a034c1f506f2) (w 0xadc33e406d886a 0x32437f40bb887e 0x1a61da8068828f 0x11fa0a4c1090ad1)) (q (w 0x140a043c6c7010e 0xb5431d416383f6 0xa1414084690352 0x43a0b2c7190e3a) (w 0xecc29e407b80f6 0x8840aa8222821f 0x1460c8805082ab 0x43a0c8c43904a5))) (q (q (w 0x3140e7410f872e 0x88e1e18330839f 0x1e92119c19507b9 0x94404342378182) (w 0x83616e820c810f 0x892129c43f05b1 0x1a6a112c1050496 0xb661e182d588da)) (q (w 0x187a198c45d08c9 0xf7606b80d50156 0xfc241861f1029 0x16d21eec3dd0082) (w 0xef422844118aba 0x7ec4158182885f 0xc5c3e8447f8856 0x4b42c243178612)))) (q (q (q (w 0x11461e184508907 0x1cda281c15f04a5 0xc342a4453d85f2 0x157618f83190616) (w 0x6622b4c1f50cdd 0xfa43e5419982be 0x102422e83cb0b0b 0xd9230dc46508d2)) (q (w 0x7c43994625823a 0x10c421741f1847e 0x7ce0f984ba885f 0x120429980b70505) (w 0x35403a803f0bfe 0x137c25085f30eea 0x1d6355851b0a22 0x2de08c824d0f91))) (q (q (w 0xa0e288840b0d01 0x201225dc51105ed 0x18a425c81c504da 0x137c27d853100ea) (w 0x14442f9871d0a36 0x12ea03ac11d0d56 0xaa4273426d8e36 0xc3c31042a985e6)) (q (w 0xf8c344430f8692 0x11fe20f847e87c7 0x35c06a80a50c3d 0x196c16584cb0bfe) (w 0x12ee32382f70e5e 0x596126816506c9 0x12ee28b81070975 0x139e2a7854d0942))))) (q (q (q (q (w 0x8963c580a70449 0xdea0b3c03302cd 0x1dc264437b8156 0x96e12d859880ef) (w 0x89212ac2550b31 0x896224854f09be 0x1b61bc83b100d9 0x12d21d8c6270bd9)) (q (w 0xbfa0e2c63b038a 0x2ac3fe44b58106 0xc34185801105a6 0xd84068836501ae) (w 0x44c03e83190aa2 0x1514309854f0942 0x46224854d0a2e 0x324169c0c70011))) (q (q (w 0x82604182088193 0x162a264c2a70b81 0xc411344fb854e 0x1834231451b8066) (w 0x11fc28145318ffe 0xffe1bc83b307fe 0xd223fc4ff0b31 0xd8c2bb823d847a)) (q (w 0xecc1bc815f0f42 0xffe1ff87a08767 0xeca299c3390c6d 0xfb21d9c5a907fe) (w 0xf9c27883a905d6 0x57c1dd84370836 0x13c4195823c87cf 0x10dc11482270856)))) (q (q (q (w 0x8f61dd863702be 0x32400d828708e9 0x11640af84370712 0x1e8c21483ed05da) (w 0x6fc31e84f10856 0x3261dd83e7047a 0xbb614e83090cad 0x174417685e90b79)) (q (w 0xe2600285aa85db 0x84c038813305d9 0x3240ca83730132 0x6fc31e84f10856) (w 0xeec1d983e7047a 0x20843e9850085db 0x164004806b0ae6 0xe940a585c30062))) (q (q (w 0x70c133800703ce 0x65421b815f050e 0x92431b836b047a 0xeec1f384590b32) (w 0x17442e0842b0f46 0xa1c23a82ed0712 0x13c422c815f086e 0xf9c11e81bf0c7a)) (q (w 0x1e06483bb0766 0xe940cd828900bd 0x52c118809880b3 0x2403280590306) (w 0x5c40bb8031009e 0x11640af80070036 0x1e8c1f682ef05ce 0x6fc31e84f10856)))))))) (q (q (q (q (q (q (q (w 0xeec1d983e7047a 0x79c00f805c800f 0x3040cc81770012 0x100420a80d901b6) (w 0x13c421587a3000e 0xfb431e82e705de 0xeec31b815f037e 0x1702003c3e7047a)) (q (w 0x18dc195801f800a 0x19641ef83bb07ce 0x16a41dd815f000e 0xc631183ac800f) (w 0xc1c19640598d62 0xf641d082a5068e 0xc43ae405d8746 0x107c28140318792))) (q (q (w 0x94c36d40658836 0xedc20d841f02be 0x16a4003846b0eb2 0x19422d406b8b96) (w 0x1c1db85a902f6 0x31403781ce80cb 0x1c1db84370a66 0x22037c5a900d6)) (q (w 0x185c0fa81b5028e 0x13fc2cc85a902be 0x1c032846d0b6e 0xedc379847e8133) (w 0x19423685b7086e 0x6c33940c9800e 0x17941fc815f006a 0x16a4064858300de)))) (q (q (q (w 0x1c032806b076e 0x1acc309838a8037 0x1ac03785c10612 0x11b42db83b30ba2) (w 0xcf2003c065000e 0x6c00385830132 0x148a003c06b06b6 0x1cc426c401b88de)) (q (w 0x9bc29887ff0812 0x14ec2e8851d0792 0x7c19a801b0b6e 0x13643c54035800e) (w 0x1742035c64f00cb 0x7c21b805d0a76 0x49c24e406f8b96 0x9ec0db828b01e6))) (q (q (w 0x7415182cd07da 0x10c41bc810f0c2a 0x761dd801f086e 0x17441e481930c11) (w 0x16dc11d8597003a 0x160c27f84b50d8e 0x7ac00f806f0672 0x172c17c83f1000e)) (q (w 0xce40374035806a 0x7c1ad84ff0b06 0x1fc401080088133 0x4b4241804502f2) (w 0x8619a83bb009a 0x842c1806b0bd9 0x15bc04c85cb0492 0x70c003801f0392))))) (q (q (q (q (w 0xcd400d4021806a 0x17441e480588037 0x12d42cb823b003a 0xce42c180830d8e) (w 0x842db801b00de 0x1c0f5801f07e2 0x5e42458294803b 0x1ae410381330476)) (q (w 0x1ac428084a1091e 0x174419c85830106 0x11b40f084cf0bee 0x1c0f5801f086e) (w 0x176c16180218776 0x1342554035803a 0x1c4288811f0ade 0x1b1c17f84870b2e))) (q (q (w 0xce429d851d0492 0x842db80350b06 0x176c00381eb003e 0xacc2634021803a) (w 0x16dc04182490bda 0xc9c00d851d0b06 0x176c01085cb085e 0x6e00f8007003a)) (q (w 0x7c19a84330271 0x7a00ec01b0b32 0x6c2cc843307e6 0x1a7c09986f88043) (w 0x190c2e880090bd2 0x9742ed81b10bc6 0x10cc00f85b705b2 0xeec21b801b0b32)))) (q (q (q (w 0x166423a869a806b 0x9f41dd84370036 0x154a022c01d006a 0xfe40388177007a) (w 0xadc21583ab042a 0x190c00481610d3e 0x121c03240598bc6 0x10cc00f80590476)) (q (w 0x160c01a811d000e 0x166434d80450042 0x172c1dd84370036 0x20bc28e4007803a) (w 0x6c2cc8007052e 0x6c10d8598800f 0x9341988164803f 0x176c17982d90b6e))) (q (q (w 0x14442af86ab06ca 0x1404309865f09be 0x44c00f85d10eba 0x842c180070b2e) (w 0x6c2cc801d0b96 0x9a40f84007886e 0x7622e84048037 0xd4c1aa82ad0fbd)) (q (w 0x7ac1bf831102d2 0x133414c877a803f 0x7e1848541003e 0x861e4829d0c31) (w 0x157201ac0a70fa9 0x69415e40458c26 0x1661cb814d02fa 0x352032c0fb0d2d)))))) (q (q (q (q (q (w 0xa5c0ce406b8bfe 0x2661ba872880df 0x1662064c09d09e5 0x1d442ae40d584ba) (w 0xec42cc40d9881e 0x17f2079c23b04ba 0x34a07ac0f701ea 0x7ca07bc04100fe)) (q (w 0x892087c14f02a2 0x184c35f412784de 0x2c425f41398be6 0x25604a85988163) (w 0x16620a3c5e10b31 0x614416414b83f2 0x9140c7828508c6 0x14042b086be82c3))) (q (q (w 0x59425180ee82cb 0x4f609e859882d3 0x16620bdc2130b31 0x8642cc417d842e) (w 0x63e1088598830b 0x1662048c0910b31 0x25c2cc408f811e 0x64e21a8598812f)) (q (w 0x16620a0c1410b31 0x804132419983ea 0x6760fb85988337 0x16620d8c2590b31) (w 0x18e42cc41438286 0x6fe23e8598836b 0x16620e4c68d0b31 0x1c542cc4197832e)))) (q (q (q (w 0x7ce35b859883e3 0x16620fac7010b31 0x1bec2cc41f78df2 0x81e286859883f3) (w 0x1662108c7650b31 0x1e9c2cc42138f7a 0x85e24a8598842b 0x166210cc7410b31)) (q (w 0x21542cc421b87de 0x83e1078598844b 0x1662100c2010ae5 0x3c2cc423d9076) (w 0x94e1628598801f 0x166202dc05b0b31 0x6442cc4259885a 0x97613c85988323))) (q (q (w 0x1662132c2d90b31 0x1a42cc4279907a 0x9ee2b4859880d3 0x1662142c2d50b31) (w 0x1b42cc42878c0a 0xa262ac859880db 0xa8e03e823b0b9d 0x8e203dc04300f5)) (q (w 0x6c40c242398542 0x130c2334185833a 0x13ec2ca42a18e42 0x6ee1ba81ba855b) (w 0x124a159c3c90bf5 0x149441b41fd83fa 0xb1604a80e68587 0xb362f9873f071d))))) (q (q (q (q (w 0x168216ac78f031d 0x17cc124808300de 0xb6612f831e80df 0x1572173c3f51031) (w 0x31c19942ed804a 0x17f2177c4410626 0x1572015c6930056 0x11e42a242ff897e)) (q (w 0xe041a24307888e 0x17cc12487c3090e 0xc4e06a818e8623 0x1b12195c23b031d) (w 0xd5c168432d8232 0xd160a0818e8667 0x7ac00080630a41 0xd4e0f588308003))) (q (q (w 0x1ac414e82c309f9 0x8612480208587 0xd561b0872f082d 0x28605080ab08ed) (w 0x1b7c3f9802902a9 0x62c25284ad0142 0x184c2f985e68053 0x2ae153859c8143)) (q (w 0x153c2a2848f00dd 0xa60f5802880df 0x172c19b812f0f89 0x220aac5c1012e) (w 0x172c0978337042e 0x1f8a0aac5c102aa 0x30c2e5812f066e 0x165a0aac5c102aa)))) (q (q (q (w 0xc4a08bc56f022e 0x52c0be418b812a 0x3ec2b5414b811e 0x1acc2e842178256) (w 0x8642e843138a8e 0xdae33083bf06af 0xdae1b5814306ad 0x24047820706ad)) (q (w 0x81e1b5804b008e 0x9560eb825506ad 0xa54091812b022d 0x151430983130476) (w 0x85c14a4117888a 0xf3428483548257 0x11a42ed845f0796 0x15342f9851708ca))) (q (q (w 0x96c0d284450a8a 0x50c0c5812b0476 0xd6c2398255022e 0x45e0aa82070886) (w 0xce421c805d0ba1 0x17040aa81170bba 0x10e4260412b8bb6 0x17740c5c33902ab)) (q (w 0x4ae2e081170256 0x4ac2ee843904c9 0x1d4208bc1170b82 0x102428785ad0a52) (w 0x4ae34383650d42 0x1da103c0970689 0x45a03bc0f10486 0x1c2eb4005800a))))))) (q (q (q (q (q (q (w 0x165c42085a8822f 0x175c370847a842f 0x95600383090642 0x172c10b846d0635) (w 0x174210bc21708de 0x11bc1d384310376 0x1c2e585d70b52 0x176a132c005042e)) (q (w 0x99613285cb064e 0x17440d783cf0965 0x176c2ef85c50692 0x16a427e85250a52) (w 0x17bc00385d70562 0x1410b869909ee 0x186a132c2650612 0x175c13280f10486))) (q (q (w 0x13dc32f85290abe 0x1c10b82510d32 0x42a078c309000a 0x88c119856f05e2) (w 0x48c0dc866b052a 0xef40f081110842 0x17bc2e884910a1e 0x1b842ef836d0172)) (q (w 0x175c1848321000a 0x9542ed846d000e 0x71c2e8410b81e2 0xc9c16085eb0bb6) (w 0x11bc15586070a0a 0x1c2e585d70676 0x1fc2078c10b01e2 0x1742085c0bf065e)))) (q (q (q (w 0x10e419c805d0316 0x176a02ec0f10b82 0x3c42e083390bf2 0x11bc2e5405d80ba) (w 0x2433687e28223 0x6ec08585970ede 0x172c2ed85d1025e 0x107400380050bae)) (q (w 0x44421c87470862 0x3c42e0833900ba 0x3c42e083390bf2 0xd0c181837080bb) (w 0x42e0d387d881e3 0x1a1a088c07d0b9d 0x72415641a78226 0x15e202dc05b0282))) (q (q (w 0xab20ddc10d020a 0xcec19b81c781fe 0x240248564842f 0x39c05e80ff0212) (w 0x88e07d80e10eaa 0x8b413d843b038d 0x88c14386030d5e 0x71e07d8199042e)) (q (w 0x4242b382a70ad9 0xcdc424804d0213 0x3ec0e3809501c2 0x1ad40f98008842f) (w 0x12408442238332 0x2f406d82230ce2 0x3ec10b80c50182 0x37c06284c88093))))) (q (q (q (q (w 0x71c04a80fb0092 0x124073833b0bba 0x12607d81c7012a 0x16a06dc10d0291) (w 0x36c04b80c501fe 0x12406080bd0012 0x25402680de80b7 0x3fc08680db0b1a)) (q (w 0x160c07d804900b6 0x66431f4049820a 0x174433a85d680b7 0x10c43f040c18bb6) (w 0x2a418b85550782 0x20c00385a308de 0xcec19a85750b3a 0x36c05585a681b7))) (q (q (w 0x36e27384448157 0x41c3b940ff8b4e 0x52608287768213 0x7120e3c083070d) (w 0x61c14041898312 0x50c1c841878c56 0x8c40cd41c58326 0x12cc22a82c88337)) (q (w 0x85e0bc8525007a 0x22111c0ad09e5 0x1fba119c04b0c2e 0x1742d842438882) (w 0xa8212ac0070afa 0xd641994265853a 0xae401c84d484f7 0x101a01cc4f104ee)))) (q (q (q (w 0xf540f08471077e 0xf8417a42878606 0x184017805e8543 0x1fc442e80e4805f) (w 0x5140b842b18e1e 0x91612284bc828b 0x20e215cc04d01c9 0x7ee121817703f6)) (q (w 0x90c0e782e91015 0x8ca0e7c0070c16 0x113c0ba423382be 0x58c0bb42c182f2) (w 0xeba0b1c227045a 0x52c00441778482 0x5b6023804b02da 0x5c20b1c16302e9))) (q (q (w 0x9da114c229032a 0x4f40bc42c9827a 0x4f60ac80330306 0x1ee2cb807b0add) (w 0x5661dc815b0409 0x3ac009848500a1 0xe3a009c0ed01de 0xa52028c3bf0286)) (q (w 0x4f40b840eb825e 0xa3416481b481df 0xb4209ec1e1041e 0x4bc1b7834101e2) (w 0x2f4047825c81e3 0x6640f982b0811f 0x167c07f8574817b 0xf140b940ff8886)))))) (q (q (q (q (q (w 0x134c07a415b86fa 0x112c2a685170a9e 0x29c0c340f58e6e 0xb6c0bc417384de) (w 0x3c0c281d101de 0x64c0a583bf012a 0xbcc17240ef8286 0x9bc0a88352830b)) (q (w 0xa641e941518dd2 0x5ce0828172830f 0x102410f802d00ed 0x1522016c085081a) (w 0x99c3c140778ea2 0x24e0918092836b 0x173a088c24d0221 0xb640f824d005a))) (q (q (w 0xcc426583cb08d1 0x7ce09282c483a3 0x13e42a282970599 0xb02102c24d0892) (w 0x1af201dc1750076 0xc1c2c6425d83be 0xa4c0e6828e851b 0x93c3bf41cd8252)) (q (w 0xa3e27a863102ee 0x57c062823302c5 0xa561da83790176 0xe4413182dd05a9) (w 0xed40a18193071a 0x4442c942b186f2 0x60c0ce817c8223 0x50c0c9815904c6)))) (q (q (q (w 0x1b61dc837900da 0x2820acc19d02f5 0xe340e283c7052e 0xb6424440a18326) (w 0x1c9412f8734838b 0x98a12fc5f30c26 0xbcc022429783ee 0x121c38e8186808b)) (q (w 0x61e12485f30f86 0xa120c2410d91 0x20cc0f740038086 0x29404f80410902) (w 0x137c262872305c6 0x7be226854f091e 0x1cc13580030e3d 0x17cc0f7816100fe))) (q (q (w 0x15140d484df091e 0x112440385190a9e 0x1622001c1050492 0x176a039c10d0202) (w 0xa94177407f8a7a 0x40601e8493058e 0x57c0fd86170925 0x19dc06f41618772)) (q (w 0xd2c26582ff004a 0x184029866d004b 0x15bc026812103c6 0x1cdc17882fb05e6) (w 0x145c17b85450c26 0x145c1b084450a9a 0x1fc2c184450a9a 0x1fe06280de80c3))))) (q (q (q (q (w 0x165a030c0db00c1 0x18603080db860e 0x40403f860f0049 0xd1c07a85a9018a) (w 0x153427585450c26 0x1c41768676804b 0x160c012844480ff 0x11142a68517030a)) (q (w 0x176a012c35d01f6 0x14c33640f586a2 0x1fc02681e501be 0xbc417d82f30ade) (w 0x1534309851706be 0x16dc07a84450a8a 0x3ec2c18025021a 0x1424030810700c2))) (q (q (w 0x126c25d402580c2 0x1b02029c4db09ba 0x4b415c4061815e 0x240db814480ff) (w 0x2ec30b83a9056a 0x11041bc815f09e2 0xe4c36640bb876a 0x3d619a815481bf)) (q (w 0x3c619b847101e1 0x1d441f482e70c75 0x117c1e685290a72 0x143c28a840908ba) (w 0x1aac2fa86870d42 0x36418c410185f2 0x17c02b840281b3 0x9dc0cf81a1005e)))) (q (q (q (w 0xc1409881d30526 0x19c0b7402f88e2 0x124c0f382b701c6 0x3ac0c0819a80af) (w 0x11c409781e10526 0x384046849280bf 0xc440c3406781ca 0x18b426c814f031a)) (q (w 0x4340f5826f0502 0x2d4030408d8492 0xe7405a822080c3 0x29401f80ce816b) (w 0xc2c1868077055e 0x184c2948319081e 0x1aac32e85110a1e 0x176c08382f90106))) (q (q (w 0x1c2c185d70b96 0x19d203bc5dd066a 0x29614e831f0ca6 0x292067c1170bb9) (w 0x732052c5d10106 0x175a06fc12901be 0x10e400384c1014a 0x176c2ee80770b06)) (q (w 0x29609c851080ef 0x262009c4a30025 0x16dc2eb85d10a3a 0x62c02e80070bb6) (w 0x207203bc0770bba 0x4fc0bc838f041a 0x2660bf81d907ae 0x38621c84cf0b6d)))))))))) (q (q (w 0x13f409984e9042d 0x20c14e86b10586 0x78423685d10b06 0x38408b85b70786) (w 0x5e2070c5dd00ee 0x382072c17102ce 0x1742db40e1884e 0x175c04685a881d7)) (q (w 0x115c20e841f039e 0xfc421c80070786 0x172a046c0eb0672 0x1dc070808d064e) (w 0xfac01c40778bba 0x57c15e83a902fe 0xe61bc83b5087e 0x46c1130201))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287846589451531618079919199920147),(1,544997131925495833),(2,12953264180),(3,2040039),(5,436896996302168089),(6,1042364253457843256099583762454),(7,783716505653289012),(8,544988884917002265),(9,71946676247646987585862707852137889808),(10,93090977751907603291717638),(11,12545101076192221765652),(13,292766415063351318),(14,436900847009005628),(15,391848905736118325),(16,1878063173798993973),(18,118205620953141),(20,6288309632824788584878267600936964),(21,1396149973036736519),(22,7708202108151978734539769117073437),(23,8892344059559316684945),(24,62129185202201),(26,1261043633482833928),(28,8855477612802951618743),(29,8560325187529149284488),(34,1878054376363425798),(36,100609676443681),(40,1085497267937902644),(41,21542739993),(43,21925100590073666118780609747225255866041929711760),(44,4990067043843388858078925917839366),(45,118209782014004),(46,16711688345),(47,72846082535909371185143861),(48,218256749289476),(50,1261096410040967188),(51,972865490979594390),(52,127008962437172),(53,14647975820014911668242),(54,1108018014988312628),(55,13909889992588995764249),(57,105563586043937),(58,508960088569339929),(59,14429388853),(61,1261093667234816025),(63,1013428673683046545),(67,434205),(69,3209967671400791711748),(70,4169428084750318542873),(71,74357940782199408543555636),(72,86321663205428),(73,7969862720892540354693),(74,86321931657268),(75,84122639835188),(76,1085495068982026413),(80,15385629518496565329972),(81,124825391345890242318245897),(82,23689920532),(85,68010084204127316366245941),(88,982955524242549809206186622997),(89,1787976884513071108),(90,71950753066443358828061284847239708690),(91,508962289740161053),(93,1080990919531618487),(94,73752444814178925191249972),(96,1603413424176136260),(100,83020040937559),(101,4169419077552540491805),(103,983142),(106,106115556941876),(108,13209400042778664271878),(109,10469974069),(110,463918594737496114),(111,1153045212618481821),(114,8560325178182897877156),(119,1085493414815014964),(120,8892344071654615523481),(121,7121294479101243351065),(122,136904567431383),(123,1261037034399776773),(127,1008906382290657334),(132,544988884916969492),(133,3763356488860174434308),(135,31131979925111422935310357),(136,8855139783450424778777),(139,2039910),(141,4169455102501000265774),(143,193520556580881),(147,66524816007193),(149,34155954870285606700040224),(154,11363649248705133297709),(156,27984887828),(158,77380329352431345463648308),(160,11074052148),(161,15369281588),(163,1121500773102043188),(164,1441187618577842201),(165,1098968479300739124),(168,53175408140975964663274613804951314450),(169,108209708004949294739537943),(172,1098981675722113076),(173,614090803521020492811731009637),(176,1085494518219202713),(177,9076843019995104592008),(178,28991520788),(180,270233571774595084),(181,42540285934638240363081874398340595888),(182,1099006412451815476),(185,1441218405574565913),(187,169328750534676),(189,1098981675118133300),(190,1098976176620339252),(196,269901155030468521481835331633),(197,136904567349401),(199,103365100077108),(200,1121523864993734708),(201,16443547700),(202,12819341489),(203,9187586561774139416628),(204,12282388532),(206,12550823988),(211,4501442447133477412889),(213,108210667235642776568061984),(214,8744211608381459824648),(215,886398921851765678675059130444),(216,103916399468596),(218,1396220891536728089),(220,1153027619224346784),(221,123155503390753),(223,103915527053364),(224,32643395485580735895830550),(226,102767697709800020599840788),(227,391847256133115929),(228,1121496923536261172),(229,119687788505281716136804385),(230,1153045212618539165),(232,1783634367231934524),(234,1085491218207924381),(235,12953534641),(237,373841655125557252),(238,56631627538457),(246,106691504051670804697653257),(248,1153058409375260724),(249,8302007697010741805108),(250,1031422181135917108),(251,124807187562548),(252,124805576818740),(254,100617327681673),(255,141303956250688),(256,85772107948053),(257,66528037609525),(258,8560320664683973976093),(259,103364361756724),(260,207261498900505),(261,32988905898004),(263,1107991623890296884),(264,1031422181739896884),(265,1153058408234164276),(266,125906363514932),(268,8120999988),(269,1031424930250530868),(271,11437445232199360462895),(273,463926292795285529),(274,9076897063189559279668),(275,104465886920854),(276,74357498046830842310082724),(279,3579028655863706583048),(281,8523364136589280223366),(282,186922815430681),(283,7969961814378463568007),(284,229255758520397),(286,125906699345972),(288,25501851701),(289,968374537145335961),(290,11806425149670294986797),(297,1112516666678607924),(298,136896043286552),(299,106115557081245),(300,8301741982433502363700),(301,106115557081140),(302,869299194304897169),(303,15385683561692093775963),(304,6510272537),(305,9003056068993060470933),(306,486445391383330836),(310,55531847393312),(312,405371799984447506),(314,27985322085),(315,106115691372716),(316,86321663098932),(317,123710025162956),(321,23690108988),(322,9187586566722411831348),(323,1085493419378843841),(324,229254952943668),(326,1008892086558916661),(327,762607637895434133731956391940),(330,9076838541687533265049),(331,73753035317170260656955444),(333,5192774756585937829556234781638676),(336,1657386792527913039),(337,103911969234969),(339,991319),(340,463924093235265568),(342,136353804419100),(344,131956899356724),(345,7584145509),(349,126457864577158),(352,8560325178182092259462),(353,56631627120660),(357,224306412503116),(359,1121530462735098049),(361,968374535333134468),(368,1612345298024915023),(369,544953148775759880),(379,193520556679200),(382,4169428086949878964241),(384,62129319977047),(391,436899197473046560),(394,56630687957060),(398,3449189),(402,1540298698834763798),(403,136905372737689),(404,193521630584926),(405,90169886089268),(406,4169401047209971261460),(433,127008962560183),(435,74357239909522245437104278),(443,14610330248873878364204),(445,1261038133911388167),(450,1711563578248929325),(458,1387144423049437204),(463,1612349146650828807),(493,140754200477925),(494,1842126182913671193),(497,34155954870285605894742048),(507,609136020865042665324292497545),(510,463924093772251201),(520,136353804714048),(524,436896998114205751),(529,7969961822626344386713),(530,999917878962077875),(535,1121528813736173783),(552,1121530463808921815),(573,4169428084752600719442),(576,222652312633348),(577,1013428673683030161),(579,27984953404),(580,8121057300),(582,123705863905296),(583,3547445),(584,56630687481876),(585,10268852361),(587,279253415614423060),(591,3514649),(592,3547417),(593,3547421),(595,3252517),(599,1441256888481579040),(600,3252519),(603,436900846405025812),(604,217707194990636),(608,136905708314840),(612,1753209),(613,217709342736460),(617,3547447),(623,3547457),(624,544971293066657824),(630,3579060193707361017881),(631,218254736023556),(633,56631627538454),(639,4362510361),(649,1711434936193818669),(651,3514721),(652,544971293200973856),(653,104465886683271),(654,1867845),(660,3383655),(662,3481959),(663,1441214007528112173),(667,3320765255821773914121),(668,3481969),(671,12214345791),(683,7584129111),(689,3025410157021814226952),(706,7261382443689632330002191803170860),(726,554004883889045550),(738,1121528813735911607),(742,209464213692517),(751,1540287703718486098),(757,3416421),(759,3383639),(760,3383607),(761,3416445),(764,136905372664001),(766,1396149973036736534),(767,218254735982601),(768,22817726484),(776,12544812896396155289620),(777,3416405),(779,118209782268051),(782,53332152950839),(786,1585320400517603353),(793,1387138925356941332),(794,16712130646),(803,193520556793888),(813,153933775577107),(815,3514709),(817,1396149973036711961),(820,72846562326919316090921136),(822,118207768879236),(824,100615582834820),(826,1603343596663906372),(829,508960088904695816),(835,549492486222348320),(837,1387141674270367780),(840,508962289740202016),(842,3984951637364395507720),(848,486442091439161376),(850,125357211033664),(853,193521630584864),(855,972869339471618183),(858,16712114228),(873,864776896871931929),(875,1396151622304055321),(876,369312763308326932),(878,1396146124410372121),(883,1387176309222187028),(884,1396151622304178214),(890,126458199326803),(894,56630687752212),(910,25501900859),(913,544953148775776276),(917,1873554076412198950),(919,193520556695584),(924,1396151622304153625),(938,972865490711117959),(943,9445854489604888641688),(950,1387141674270367764),(951,972865490979594373),(952,1585320400517308441),(958,1387144422915194909),(961,1396149973036736537),(963,233650919079944),(965,1441187618913443865),(972,11806353092076257116189),(974,1441187619047645216),(976,136904567357623),(984,224853684822022),(993,208914457567285),(995,463918594066161684),(1000,1540287703248683030),(1006,130857387729079),(1012,1783478785128718412),(1020,7896134314484615553175),(1021,7969961814378463568008),(1024,544971293200916528),(1039,208915397091357),(1040,186923755429908),(1052,16174760113),(1059,1116978479696379925),(1062,2031703),(1065,10470227989),(1068,1121520015226888349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722852,get4 s2722852 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722852 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17cc2f7832508c9 0x38619485110a1e 0xbe41af828308f5 0x8b40fe816281d7) (w 0x40621f83b902be 0x176a086c2510d0d 0x165c12885d701d6 0x177400380770b82)) (q (w 0x10ec26085d081d7 0xf2c0c483e28243 0x1a841a6845f0b5a 0x2dc075830f021a) (w 0x16dc15582f9048e 0x1c2cb85d70bb6 0x10240f640b78bba 0xbe40d386ab0cf6))) (q (q (w 0x176c12884ed0556 0x17042cb85830bae 0x3ae2ee800700ee 0x165c07581130b05) (w 0x46405b40eb8b96 0x17042e585970b6e 0x177403b80eb00ba 0x16dc02e8582816f)) (q (w 0x16cc02e857e81d7 0xf6c0ee858e821b 0x16443e385870876 0x1742b8846f000e) (w 0x1dc2c5805d0402 0x3742c8405d8bba 0x3762c481eb000e 0x27417e807f0ac9)))) (q (q (q (w 0x1e842c784f3053a 0x164427f85710676 0x162c06e8587000e 0x1742c485dd00ee) (w 0x1760438593016e 0x16a205bc46f0399 0x18d426040dd8242 0x1c2dd82b30b72)) (q (w 0x1dc066833d0bba 0x37400585ca8233 0x1dc066833d0bba 0x2e08c85570232) (w 0x7ac05980b10921 0xc0412a40b18612 0x1dc00585cb0b82 0x9c4191400b8bba))) (q (q (w 0x143c03184870bde 0x38400e84b70a22 0x1bd417c834f0652 0x2c12485dd000e) (w 0x7603b85c10b96 0x15d419e87a10af5 0x157c1e687c280c7 0x1804105865f0276)) (q (w 0x10242c240b38492 0x1f0c2328241079a 0x141428385f30a5a 0xbe418a82990492) (w 0x386184847b0692 0x14a4232840902a5 0xb1c27284e30be6 0x1ec407087d1004e))))) (q (q (q (q (w 0x129c25880b10166 0xd241a687e90596 0xc5423d8299053e 0x92415582f90612) (w 0x1dc2e085cb0016 0x176c00e82b3003a 0x7603b85c08017 0x37c13381c70b45)) (q (w 0x9542d8846f016e 0x20c3e34027800e 0x2ac27980dc8163 0x2c403b859b0152) (w 0x177402e800b004e 0x21642db4027803a 0x177402e800b004e 0x2ae07585dc804f))) (q (q (w 0x2ce27f8027804e 0x160a00fc249003d 0x32406e40b7824a 0x2dc2c1833b00ce) (w 0x740598117003e 0x177402e800b004e 0x16a4041829a8017 0x10c0d6401f8152)) (q (w 0x15bc0b582ab06ea 0x107c2eb85d10a3a 0x10ec2e2802f08a6 0x17e40f0833d003e) (w 0xf0c066800700ee 0x7e00e85dd0016 0x16c400e80b10b35 0x9e00f85dd000e)))) (q (q (q (w 0x13f415580a30f0d 0x1a94308837509ee 0x87421d83db0b5e 0x1c00f85b1004e) (w 0x7404183090bba 0x13fc00585dd03fe 0xd241a681ae803b 0x9e00e80aa803f)) (q (w 0xc2401383fd019d 0x160a013c0770b82 0x2c01385cb064e 0xe2005c01d0bba) (w 0x27c29b401d8176 0xa405380f6804f 0x1bc2db801d0b52 0x175c13a85d1076a))) (q (q (w 0x153c24784a109a6 0x7600584450a8a 0x1204254813b0411 0x104068809f007e) (w 0x9d42a784a101ae 0xa600584450a8a 0x93c1e682a103a1 0x34402084ef0052)) (q (w 0x17cc2a784a101ae 0x11142a585390a8a 0xa3a014c0830016 0x9cc0a6803d02b6) (w 0x1b7407b80d30266 0x7ac05386330f06 0x123c25084d30886 0x2c1cb84450a9e)))))) (q (q (q (q (q (w 0x129c00b82088073 0x123c0bb86130972 0x11142a282750a9e 0xf1c24440178016) (w 0x9dc02a813f0346 0x77c0d2825704ba 0x93c3738512807f 0x9d42e8803f002e)) (q (w 0x165c0ef80390b52 0x40c07e85b70ade 0x123c0418029020a 0x11142a285f30a9e) (w 0x160c2ed801d0016 0x172c01285c0802f 0x1324005401d8016 0xe60da82908053))) (q (q (w 0xe201fc1090015 0x8ec01f85cb08e2 0x1284269876d00ca 0x784222854f091e) (w 0x9a01cc00b0b6e 0xbdc06882e30e5e 0x9e00581070c8e 0x172c0ea802f00f5)) (q (w 0x128401c85a9004e 0x11142a685170a9e 0x20c00585b703c2 0x5c1f88003002e) (w 0x19a2001c5830016 0x1fe4080401783c2 0xd8c14a82eb0b7a 0x9e001843f0fba)))) (q (q (q (w 0xbe03c853f0169 0x30c24980930011 0x9fa01cc067017e 0x14fc374802b0216) (w 0xe543458001026e 0x2c0f581350492 0x134c24785d10b52 0x584223854f09be)) (q (w 0x17a000c00b0006 0xfe001816101e2 0x1fea000c0010b6e 0x176a020c2370466) (w 0x172c2eb80290002 0x19c3b786708003 0x15c11340438006 0x185c03f82430846))) (q (q (w 0xc19b815f018a 0x154097804080ab 0x1742020c003066e 0x600580010406) (w 0x123c124802f0729 0xfc2a785b709a6 0x16a42ed81eb088e 0x2c01485d7004e)) (q (w 0xa013c00106fa 0x2bc00a402f8072 0x91401585fd00b2 0x16a421e853f0dd2) (w 0x165a00ac3f10082 0x16dc043812f005e 0x137c269848f002a 0xed41bc84450a9e))))) (q (q (q (q (w 0x9c01483370bae 0x41be80030016 0x2c15380018b96 0x9e091802e802b) (w 0xae00181230085 0x54012c0250051 0x2a00ac00b072e 0x1840e54025804a)) (q (w 0x1e744008021070a 0x137c13781510442 0x9242a285f30bd6 0x1e426981eb043e) (w 0x153c24783950112 0x16a42db800b088e 0xa419080250002 0xa401380028003))) (q (q (w 0x942e5833701b6 0x400580290006 0x541fb84928003 0xc00080c50882) (w 0x49402140158052 0xc01285cb066e 0x1df2010c0010052 0x111c2a7848f03d2)) (q (w 0xcdc03f40278016 0x1e6408a85cb0ade 0x9c11582670a32 0x137c0108597048e) (w 0x2c2db84470a9e 0xc00080c50882 0xac14640218052 0x9401080010016)))) (q (q (q (w 0x4bc00a87fa8017 0x8400080290006 0xc8400e40018016 0xc0148001066e) (w 0x5d40ca851a8003 0xb02001c15d02e2 0x165a005c0090096 0x50c07785dd040a)) (q (w 0x562c18001077e 0x175c2ed802d0b2d 0x1024170401d8b52 0x119423483290236) (w 0x175c2ed825f0e3a 0x7e40c781a50476 0x17cc0c98095001e 0x145c2a185290a8a))) (q (q (w 0x7400084450a9a 0x150c26985f30a52 0x1774222854f0a8a 0x400a81430562) (w 0x142c140158b06 0x5400ec0010b6e 0x8626f8172802b 0x9600a81270b51)) (q (w 0x63c0fb80710389 0x184c00081930286 0x165c06a84490a8a 0x542db80010022) (w 0x33407f4011804a 0x46008835b002a 0x35400ac297031d 0x41df81430326))))))) (q (q (q (q (q (q (w 0x4600885dc804b 0x5e2013c0010141 0x1064075402987f6 0xef40c885c10612) (w 0x160c2d480010022 0xbe30e85c08057 0x442bf810d0316 0x562015c02b0b4a)) (q (w 0xcaa01cc0010362 0x9bc24b878b00e2 0x50c000811d00a6 0x10e43af403f8002) (w 0x106000828508da 0x4406683bd0b6e 0x16a4015803f06b6 0x8bc02284988057))) (q (q (w 0xac2ed403f81ae 0x40c980148057 0x4e403881f8802b 0xbe41b28511004e) (w 0x50c1e080150476 0x9e000802b0022 0x40a183c10029 0x6cc00780728087)) (q (w 0x2c023817902ea 0x64c0a183c10296 0x9f40008011000e 0xd6c01381bb004e) (w 0x94c23a8452801f 0x140c981430782 0xac008835b07e2 0x32013c5830002)))) (q (q (q (w 0x1e2c0e084db079a 0x11d2006c0a704de 0x4aa022c00101aa 0x694083804b85f2) (w 0x4021823b037e 0x1aac03e80a480a7 0x12a02ac6d30b12 0x96c2cb81a50226)) (q (w 0x10c11d805300aa 0xac00781170002 0x5ea007c0270022 0x40be40118002) (w 0xae0008096804f 0x64a025c0010d69 0x40cc40538002 0x15e000819c80ab))) (q (q (w 0x6fa02cc001028d 0x40e4405d8002 0x186000819680bf 0x7c2032c00104b5) (w 0x40fa40678002 0x1ce000821080df 0x86203bc0010425 0x410d40798002)) (q (w 0x1f6000822480f7 0x94a03fc0010115 0x412c40838002 0x2260008190810f) (w 0x242034c00100d1 0x4144408b8002 0x24e00080948123 0x50a04ac00104f1))))) (q (q (q (q (w 0x400240978002 0x27e0008140800b 0x52a024c0010091 0x40b640a18002) (w 0x2a6000823c814b 0x81a055c0010429 0x40f940af8002 0x2ce00080bc8163)) (q (w 0x142047c001011d 0x409e40518002 0x16e000805a816b 0xac205bc001041d) (w 0x403640bb8002 0x98c21483668003 0xec19b86af0106 0x2c0238175006e))) (q (q (w 0xde04b80530142 0x172c01b86fd0b81 0x20e402b802700e2 0x284005804702f2) (w 0x25c1cb800f00a6 0xf6a013c583077e 0x18201bc46b0106 0xee04b83c10106)) (q (w 0x172a013c0270bb5 0x42eb4047801e 0x9c04b83bf0106 0x175421e800080af) (w 0x15c05d85d28003 0x49c2ee4027804e 0x1324023842f004e 0xefc04b803680af)))) (q (q (q (w 0x18608786d8806f 0x11c02b80370bb9 0x3940de817080af 0x165a00bc1e1002e) (w 0x16dc01280150546 0xefc04b8057004e 0x109400c806e802b 0xc1415d804f06d2)) (q (w 0x9ec00b80330372 0xe5c0b8817901ca 0x423881e1050e 0x25c1df80150b6a) (w 0x10bc02b8027019a 0xdc2084001808e 0xf407e8562802b 0x5e415688470612))) (q (q (w 0x78401285bf0172 0x33404b83bf006e 0x15c00084c9002a 0x16a42ed8027008e) (w 0xcf404184c08003 0x2a00ac3c1012e 0x4940588755014a 0x175c01685970126)) (q (w 0x160c19b80a10176 0x41f88053003a 0x84005c5c1012e 0x15142f985430a52) (w 0x172c224854f09a6 0x75c1454017801e 0x440f4866304ce 0x14c07981290072)))))) (q (q (q (q (q (w 0xdec06c4011812e 0x2ec2eb801110a6 0x2c06680170b6e 0x128430985f30a52) (w 0x153c2a2854309a6 0x172c00083f10892 0x92c0304001801e 0x1ce40a78413001a)) (q (w 0x414053801b0dae 0x5242ff83768017 0x135c32d80350a5e 0x2c26885f1093e) (w 0x29c082826f0036 0x213400085dc8017 0x172c01d85828003 0x1e2c2db400d801e))) (q (q (w 0xf6c285846f09be 0x10c04187d10476 0x17042eb80ad0612 0xf04006804701ea) (w 0x16a404b8001000e 0x361df80028003 0x27426f84af0455 0x15422487230a9e)) (q (w 0x2ac03880a90476 0x22007c0010092 0x25c029807b0142 0x16c2c180118002) (w 0x3400840178002 0x2a404b85810bb2 0xdc031400d8002 0xf0400180110afe)))) (q (q (q (w 0xdf400b84c9001a 0x40548097043a 0xefc02e8110801b 0xf4113817902ae) (w 0x128414080d704ce 0x2742a781c309be 0x25c391844909c2 0x2ac03880a90476)) (q (w 0x4600680010092 0x132c07c80e900d5 0x3b416f82d7067e 0x1444251877106c2) (w 0x6e0b481650932 0x8ec2e485950272 0x3402480ab00e2 0x8a40ab805d0022))) (q (q (w 0x110402a8097077e 0x14200ec0010152 0x26c01180190052 0x60c1188059018e) (w 0x17400e80670132 0x1541df822902ae 0x2ac054809700d2 0x4220800d019a)) (q (w 0x4e400d85928033 0x8ec00c85c7012a 0x12405580710152 0x66000805b001a) (w 0x4400c80f50bb9 0x16fc13085c88033 0x6c06680148037 0x5600680110032))))) (q (q (q (q (w 0x154039808b0011 0x177a004c0010156 0x17bc076849101f2 0x8d428084f70946) (w 0xefc0018009055a 0x16fc2ec85d50612 0x2a411d809700d2 0x402480ab00e2)) (q (w 0x3600680110032 0x5400680370bb5 0x1940ab8170801b 0x2dc2db401183c2) (w 0x40548441002b 0xefc00885b68033 0x3400080a9012e 0x2342ca400d8bb6))) (q (q (w 0x5c00785d50b92 0x34054823b00d2 0x402d80090882 0xc64205881e8023) (w 0x19a00dc6130be6 0xfc400883c108ea 0x36000827d001a 0x3d400b800f0bb9)) (q (w 0x360008441001a 0x1caa007c5dd0992 0x17042cb801b0556 0x53413183730bae) (w 0xf0400182290012 0x14c006800f0876 0x2a404b806900aa 0xe00080ab00e2)))) (q (q (q (w 0x21342e040098032 0x10ec00a40098012 0x405480030012 0x1f404f82d28003) (w 0x12c02d809500be 0xf0c03340038872 0x362e684608013 0x1742004c46b0011)) (q (w 0x8e40ed400f8002 0xd9404282af0a22 0x32c19686910552 0xa02008c2f9053a) (w 0x174200ac23f04d2 0x5e2ee800100f2 0xf0c2e58089005d 0x160c00b85a9064e))) (q (q (w 0xf2412682648033 0x38c03880930b2e 0xce42e880070bae 0x160c0258089014a) (w 0x11200dc001002e 0xbf42b7401d8162 0x165c00885cb0906 0x39c07d851d003a)) (q (w 0x6c336802b015e 0x22403b8339014a 0x1c2eb804b0b82 0x176c2c185d1002e) (w 0x10642e540118002 0xe0a00dc309010e 0x11a42ad831d0a3a 0xf2400d8597049a)))))))) (q (q (q (q (w 0x176c1ba85830b52 0x174400b80070bae 0x32400080190022 0x174400b80070bae) (w 0x4600080190022 0x1342b7851d05f9 0x160c00c85db0022 0x5c00385d70ba2)) (q (w 0x4c0b240118002 0x4e161824d04ca 0xafc1e8810f007d 0xe7c1cc839b001a) (w 0x14d416583e508ba 0x541ee86250356 0x136424c85110a56 0x1d4154826d0122))) (q (q (w 0x175c2e883750a3a 0x47400b80070b52 0x1702006c0010022 0x172c2ed84510446) (w 0x3c02580070bae 0x2c2eb400f8b52 0x5c006800f000e 0x4a005c5a90022)) (q (w 0xc044859710a6 0x47c1b0801f0b82 0x24415485110a56 0x1242ed83c304da) (w 0x1c2eb851d0016 0xacc00085d1002e 0x5c00385d70ba2 0x2400b400d8002)))) (q (q (q (w 0x123405940098016 0x9f4047833b05fa 0x175c005843b0096 0x14742e88017000e) (w 0x342e580090bb6 0x20403f40118002 0x197c2e0882109e6 0x19d42cb85270006)) (q (w 0x176c00885830062 0x17442e5851d0012 0x2c00b80070bae 0x16dc001c001001a) (w 0x5c1e180408013 0x176a002c009000a 0x17442eb80050566 0x160008017000e))) (q (q (w 0xe00b800301d5 0x3c21d80b50bb5 0x14237835b0096 0x2e0018009002e) (w 0x1a5405680a30a3d 0xdd415584f30182 0x175c2e0851d0792 0x1416780030ba2)) (q (w 0x2c1f8804b0012 0x8017000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h63 h64 h79 h92 h106 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2722852 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1288,Z2908,(R u1 Z9 1)⟩,⟨(R u42 Z474 42),(R (R Z1629 u28 28) u64 64),Z3325,(R u42 Z474 42)⟩,⟨(R u15 Z781 15),Z2045,Z3715,(R u15 Z781 15)⟩,⟨(R u85 Z1062 85),Z2560,Z3937,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1364 u28 28) u59 59),(R u121 Z2936 121),(R u65 Z69 65)⟩,⟨Z515,(R u42 Z1729 42),Z3439,Z515⟩,⟨Z814,Z2170,Z3776,Z814⟩,⟨(R u85 Z1111 85),Z2630,Z4057,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u62 Z1507 62),(R u121 Z3041 121),(R u36 Z156 36)⟩,⟨Z546,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3563,Z546⟩,⟨(R u84 Z923 84),Z2359,Z3854,(R u84 Z923 84)⟩,⟨(R u85 Z1171 85),(R u84 Z2688 84),(R (R Z4132 u63 63) u127 127),(R u85 Z1171 85)⟩⟩,⟨⟨Z405,Z1543,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z405⟩,⟨(R Z614 u92 92),(R u37 Z1969 37),Z3620,(R Z614 u92 92)⟩,⟨(R u84 Z972 84),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3879,(R u84 Z972 84)⟩,⟨(R u84 Z1226 84),Z2812,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1312 u28 28) u58 58),(R u57 Z2923 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u42 Z479 42),Z1642,Z3333,(R u42 Z479 42)⟩,⟨(R u15 Z785 15),(R u57 (R u42 Z2067 42) 57),Z3722,(R u15 Z785 15)⟩,⟨(R u21 Z1080 21),(R (R Z2567 u52 52) u58 58),Z3946,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1389 u92 92),(R u121 Z2942 121),(R u1 Z91 1)⟩,⟨(R u15 Z519 15),(R u36 Z1771 36),Z3495,(R u15 Z519 15)⟩,⟨Z819,Z2198,Z3784,Z819⟩,⟨(R u21 Z1131 21),Z2642,(R (R Z4064 u63 63) u127 127),(R u21 Z1131 21)⟩⟩,⟨⟨Z178,(R u62 Z1513 62),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z178⟩,⟨Z558,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3570,Z558⟩,⟨Z929,Z2383,Z3861,Z929⟩,⟨Z1202,(R u62 Z2764 62),Z4138,Z1202⟩⟩,⟨⟨(R u65 Z441 65),Z1554,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R u65 Z441 65)⟩,⟨(R u15 Z619 15),(R u101 Z1995 101),Z3656,(R u15 Z619 15)⟩,⟨(R u84 Z1016 84),Z2479,Z3909,(R u84 Z1016 84)⟩,⟨Z1235,Z2839,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1335 u92 92),(R u57 Z2927 57),(R u1 Z39 1)⟩,⟨Z491,Z1656,Z3341,Z491⟩,⟨Z789,(R u57 Z2080 57),Z3759,Z789⟩,⟨(R u21 Z1086 21),Z2591,Z3954,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1475 85),(R u121 Z2974 121),(R u65 Z116 65)⟩,⟨(R u15 Z525 15),Z1782,Z3501,(R u15 Z525 15)⟩,⟨Z823,Z2220,Z3816,Z823⟩,⟨(R u21 Z1144 21),Z2674,Z4072,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u62 Z1519 62),Z3099,(R Z270 u5 5)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3578,(R (R Z588 u28 28) u44 44)⟩,⟨Z956,(R u15 Z2391 15),Z3866,Z956⟩,⟨(R u84 Z1215 84),(R u62 Z2771 62),(R (R Z4147 u63 63) u127 127),(R u84 Z1215 84)⟩⟩,⟨⟨Z459,(R u15 Z1561 15),Z3310,Z459⟩,⟨Z718,Z2011,Z3665,Z718⟩,⟨(R (R u84 Z1037 84) u92 92),Z2487,Z3918,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u57 Z1248 57),Z2859,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1339,(R u121 Z2931 121),(R u65 Z63 65)⟩,⟨Z502,(R u42 (R u36 Z1723 36) 42),Z3433,Z502⟩,⟨Z793,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3763,Z793⟩,⟨(R u85 Z1107 85),(R (R Z2615 u52 52) u59 59),(R (R Z4049 u63 63) u127 127),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1493 85),(R u121 Z3028 121),(R u65 Z129 65)⟩,⟨(R u15 Z531 15),(R (R Z1813 u97 97) u100 100),Z3521,(R u15 Z531 15)⟩,⟨(R (R Z904 u17 17) u20 20),Z2259,Z3829,(R (R Z904 u17 17) u20 20)⟩,⟨(R u85 Z1166 85),(R u84 Z2680 84),Z4125,(R u85 Z1166 85)⟩⟩,⟨⟨Z391,Z1532,(R Z3103 u92 92),Z391⟩,⟨Z598,(R u37 Z1915 37),Z3615,Z598⟩,⟨(R u84 Z968 84),Z2413,Z3875,(R u84 Z968 84)⟩,⟨(R u84 Z1221 84),Z2798,Z4162,(R u84 Z1221 84)⟩⟩,⟨⟨(R u42 Z469 42),(R (R Z1603 u79 79) u127 127),Z3318,(R u42 Z469 42)⟩,⟨(R u15 Z737 15),(R u36 Z2028 36),Z3708,(R u15 Z737 15)⟩,⟨(R (R u84 Z1041 84) u92 92),(R u121 Z2516 121),Z3931,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u121 Z1271 121),Z2894,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1305,Z2909,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u42 Z475 42),(R (R Z1631 u28 28) u64 64),Z3327,(R u42 Z475 42)⟩,⟨(R u15 Z782 15),Z2051,Z3716,(R u15 Z782 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2562 u52 52) u58 58),(R (R Z3939 u63 63) u127 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1365 u28 28) u59 59),(R u121 Z2937 121),(R u65 Z70 65)⟩,⟨Z516,(R (R (R Z1760 u97 97) u100 100) u106 106),Z3458,Z516⟩,⟨Z815,(R (R Z2191 u44 44) u59 59),Z3778,Z815⟩,⟨Z1128,Z2636,Z4058,Z1128⟩⟩,⟨⟨(R u36 Z159 36),(R u62 Z1510 62),Z3052,(R u36 Z159 36)⟩,⟨Z547,(R (R u36 Z1840 36) u44 44),Z3564,Z547⟩,⟨(R u84 Z924 84),Z2370,Z3858,(R u84 Z924 84)⟩,⟨Z1182,(R u84 Z2691 84),Z4133,Z1182⟩⟩,⟨⟨(R u1 Z408 1),(R Z1550 u126 126),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u1 Z408 1)⟩,⟨(R Z615 u92 92),(R u37 Z1972 37),Z3652,(R Z615 u92 92)⟩,⟨Z980,(R (R Z2460 u44 44) u64 64),Z3881,Z980⟩,⟨(R u84 Z1227 84),Z2813,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨Z35,(R Z1313 u58 58),(R u57 Z2924 57),Z35⟩,⟨Z480,(R Z1653 u92 92),Z3335,Z480⟩,⟨(R u15 Z786 15),(R u57 (R u42 Z2070 42) 57),Z3724,(R u15 Z786 15)⟩,⟨(R u21 Z1081 21),Z2588,Z3951,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1390 u92 92),(R u121 Z2943 121),(R u1 Z102 1)⟩,⟨Z520,(R u36 Z1773 36),Z3496,Z520⟩,⟨Z820,Z2205,Z3786,Z820⟩,⟨(R u21 Z1133 21),Z2643,Z4069,(R u21 Z1133 21)⟩⟩,⟨⟨(R u84 Z181 84),(R u62 Z1515 62),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u84 Z181 84)⟩,⟨(R Z560 u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3572,(R Z560 u79 79)⟩,⟨(R Z934 u81 81),(R u15 Z2386 15),Z3862,(R Z934 u81 81)⟩,⟨(R Z1205 u20 20),(R u62 Z2767 62),(R (R Z4140 u63 63) u127 127),(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z443 65),(R u15 Z1556 15),Z3307,(R u65 Z443 65)⟩,⟨(R u15 Z622 15),(R u101 Z1996 101),Z3658,(R u15 Z622 15)⟩,⟨(R u84 Z1025 84),Z2480,Z3914,(R u84 Z1025 84)⟩,⟨(R u57 Z1239 57),Z2851,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1336 u92 92),(R u57 Z2928 57),(R u1 Z41 1)⟩,⟨Z496,(R Z1657 u92 92),Z3372,Z496⟩,⟨Z790,(R u121 Z2106 121),Z3760,Z790⟩,⟨(R u85 Z1103 85),Z2592,Z3957,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1482 85),(R u121 Z2976 121),(R u65 Z117 65)⟩,⟨Z528,Z1785,Z3505,Z528⟩,⟨Z883,Z2222,Z3820,Z883⟩,⟨(R u85 Z1156 85),Z2675,Z4075,(R u85 Z1156 85)⟩⟩,⟨⟨Z284,(R u62 Z1520 62),(R Z3100 u92 92),Z284⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1906 37),Z3579,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z957 u17 17) u20 20),(R u15 Z2395 15),Z3868,(R (R Z957 u17 17) u20 20)⟩,⟨Z1216,(R Z2776 u53 53),Z4150,Z1216⟩⟩,⟨⟨Z462,(R u15 Z1570 15),(R (R Z3311 u126 126) u127 127),Z462⟩,⟨Z720,(R u36 Z2016 36),Z3668,Z720⟩,⟨(R u84 Z1038 84),Z2488,Z3923,(R u84 Z1038 84)⟩,⟨(R u57 Z1251 57),(R (R Z2880 u52 52) u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1340 u92 92),(R u121 Z2932 121),(R u65 Z64 65)⟩,⟨(R Z507 u106 106),(R u36 Z1724 36),Z3434,(R Z507 u106 106)⟩,⟨Z795,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3764,Z795⟩,⟨(R u85 Z1108 85),(R (R Z2616 u52 52) u59 59),Z4050,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R u121 Z3029 121),(R u65 Z130 65)⟩,⟨Z532,(R (R Z1814 u97 97) u100 100),Z3524,Z532⟩,⟨(R (R Z906 u17 17) u20 20),Z2268,Z3830,(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1167 85),(R u84 Z2682 84),Z4126,(R u85 Z1167 85)⟩⟩,⟨⟨Z400,Z1537,(R Z3104 u92 92),Z400⟩,⟨Z600,(R u101 Z1932 101),Z3616,Z600⟩,⟨(R u84 Z969 84),Z2435,Z3876,(R u84 Z969 84)⟩,⟨Z1222,(R (R Z2803 u117 117) u126 126),(R (R Z4164 u63 63) u127 127),Z1222⟩⟩,⟨⟨Z471,(R (R Z1605 u79 79) u127 127),Z3319,Z471⟩,⟨Z777,(R u36 Z2029 36),Z3710,Z777⟩,⟨(R u21 Z1046 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3932,(R u21 Z1046 21)⟩,⟨(R u121 Z1274 121),Z2900,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1310 u28 28) u58 58),Z2910,(R u65 Z19 65)⟩,⟨(R u42 Z477 42),(R (R Z1632 u28 28) u64 64),Z3328,(R u42 Z477 42)⟩,⟨(R u15 Z783 15),Z2057,Z3718,(R u15 Z783 15)⟩,⟨(R u21 Z1077 21),(R (R Z2563 u52 52) u58 58),Z3944,(R u21 Z1077 21)⟩⟩,⟨⟨Z88,(R (R Z1366 u28 28) u59 59),(R u121 Z2938 121),Z88⟩,⟨(R u15 Z517 15),Z1765,Z3488,(R u15 Z517 15)⟩,⟨Z816,(R (R Z2193 u44 44) u59 59),Z3780,Z816⟩,⟨Z1129,Z2639,Z4061,Z1129⟩⟩,⟨⟨(R u84 Z173 84),Z1511,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u84 Z173 84)⟩,⟨Z548,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3566,Z548⟩,⟨(R u84 Z925 84),(R (R Z2376 u106 106) u126 126),Z3859,(R u84 Z925 84)⟩,⟨Z1191,(R Z2694 u100 100),Z4134,Z1191⟩⟩,⟨⟨(R u65 Z434 65),(R Z1551 u126 126),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R u65 Z434 65)⟩,⟨(R Z616 u92 92),(R u101 Z1985 101),Z3653,(R Z616 u92 92)⟩,⟨Z982,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3896,Z982⟩,⟨Z1228,(R (R Z2830 u53 53) u63 63),Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1314 u28 28) u58 58),(R u57 Z2925 57),(R u1 Z37 1)⟩,⟨Z486,(R Z1654 u92 92),Z3337,Z486⟩,⟨(R u15 Z787 15),(R u57 (R u42 Z2074 42) 57),Z3756,(R u15 Z787 15)⟩,⟨(R u21 Z1083 21),Z2589,Z3952,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1391 u92 92),(R u121 Z2944 121),(R u1 Z103 1)⟩,⟨Z522,(R u36 Z1774 36),Z3498,Z522⟩,⟨Z821,Z2217,Z3789,Z821⟩,⟨(R u21 Z1140 21),Z2644,Z4070,(R u21 Z1140 21)⟩⟩,⟨⟨(R u84 Z184 84),(R u62 Z1516 62),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u84 Z184 84)⟩,⟨Z565,(R u101 Z1889 101),Z3574,Z565⟩,⟨Z936,Z2387,Z3863,Z936⟩,⟨(R u84 Z1213 84),(R u62 Z2768 62),Z4141,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z447 65),Z1558,Z3308,(R u65 Z447 65)⟩,⟨(R Z694 u46 46),(R u101 Z1998 101),Z3661,(R Z694 u46 46)⟩,⟨(R u84 Z1031 84),Z2484,Z3915,(R u84 Z1031 84)⟩,⟨(R u57 Z1242 57),(R (R Z2856 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1337 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z43 1)⟩,⟨Z497,(R Z1658 u92 92),Z3412,Z497⟩,⟨Z791,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3761,Z791⟩,⟨(R u85 Z1104 85),Z2593,Z3958,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1487 85),(R u121 Z2981 121),(R u65 Z118 65)⟩,⟨(R u15 Z529 15),Z1808,Z3517,(R u15 Z529 15)⟩,⟨Z901,Z2255,Z3825,Z901⟩,⟨(R u85 Z1157 85),(R u84 Z2677 84),Z4076,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,Z1527,(R Z3101 u92 92),Z287⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1908 37),Z3613,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z959 u17 17) u20 20),(R u15 Z2400 15),Z3873,(R (R Z959 u17 17) u20 20)⟩,⟨Z1217,Z2791,Z4151,Z1217⟩⟩,⟨⟨(R u42 Z463 42),Z1580,(R (R Z3314 u126 126) u127 127),(R u42 Z463 42)⟩,⟨(R u15 Z731 15),(R u36 Z2017 36),Z3670,(R u15 Z731 15)⟩,⟨(R (R u84 Z1039 84) u92 92),(R u57 Z2490 57),Z3924,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u121 Z1265 121),(R (R Z2884 u52 52) u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1341,(R u121 Z2933 121),(R u65 Z65 65)⟩,⟨Z512,(R u42 (R u36 Z1726 36) 42),Z3436,Z512⟩,⟨Z796,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3774,Z796⟩,⟨(R u85 Z1109 85),(R (R Z2618 u52 52) u59 59),Z4055,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,Z1501,(R u121 Z3039 121),Z141⟩,⟨Z541,(R u36 Z1822 36),Z3546,Z541⟩,⟨(R u84 Z920 84),(R (R Z2271 u100 100) u106 106),Z3833,(R u84 Z920 84)⟩,⟨(R u85 Z1168 85),Z2684,Z4129,(R u85 Z1168 85)⟩⟩,⟨⟨Z401,Z1538,(R u62 (R u57 Z3111 57) 62),Z401⟩,⟨Z606,(R u101 Z1937 101),Z3618,Z606⟩,⟨(R u84 Z970 84),Z2444,Z3877,(R u84 Z970 84)⟩,⟨Z1223,(R (R Z2804 u117 117) u126 126),(R (R Z4166 u63 63) u127 127),Z1223⟩⟩,⟨⟨(R u42 Z472 42),Z1606,Z3321,(R u42 Z472 42)⟩,⟨(R u15 Z778 15),(R u36 Z2030 36),Z3712,(R u15 Z778 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2541,Z3933,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1277 121),Z2906,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1311 u28 28) u58 58),Z2911,(R u65 Z21 65)⟩,⟨(R u42 Z478 42),Z1641,Z3331,(R u42 Z478 42)⟩,⟨(R u15 Z784 15),Z2064,Z3721,(R u15 Z784 15)⟩,⟨(R u21 Z1078 21),(R (R Z2565 u52 52) u58 58),Z3945,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1388 u92 92),(R u121 Z2941 121),(R u1 Z90 1)⟩,⟨(R u15 Z518 15),(R u36 Z1770 36),Z3491,(R u15 Z518 15)⟩,⟨Z817,(R (R Z2194 u44 44) u59 59),Z3782,Z817⟩,⟨(R u21 Z1130 21),Z2641,Z4062,(R u21 Z1130 21)⟩⟩,⟨⟨(R u84 Z175 84),Z1512,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u84 Z175 84)⟩,⟨Z554,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3569,Z554⟩,⟨Z927,Z2382,Z3860,Z927⟩,⟨Z1197,Z2753,Z4137,Z1197⟩⟩,⟨⟨(R u65 Z440 65),Z1553,(R u62 (R (R Z3183 u46 46) u58 58) 62),(R u65 Z440 65)⟩,⟨(R Z617 u92 92),(R u101 Z1987 101),Z3654,(R Z617 u92 92)⟩,⟨(R Z988 u81 81),Z2468,Z3908,(R Z988 u81 81)⟩,⟨Z1232,Z2838,Z1232,Z1232⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1331,(R u57 Z2926 57),(R u1 Z38 1)⟩,⟨Z488,(R Z1655 u92 92),Z3339,Z488⟩,⟨Z788,(R u57 Z2076 57),Z3758,Z788⟩,⟨(R u21 Z1085 21),Z2590,Z3953,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1392 u92 92),(R u121 Z2945 121),(R u65 Z115 65)⟩,⟨(R u15 Z524 15),(R u36 Z1775 36),Z3500,(R u15 Z524 15)⟩,⟨Z822,Z2219,Z3810,Z822⟩,⟨(R u21 Z1142 21),Z2645,Z4071,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z189 u100 100),(R u62 Z1518 62),Z3090,(R Z189 u100 100)⟩,⟨(R Z587 u44 44),(R u101 Z1895 101),Z3575,(R Z587 u44 44)⟩,⟨Z954,(R u15 Z2389 15),Z3864,Z954⟩,⟨(R u84 Z1214 84),(R u62 Z2770 62),Z4144,(R u84 Z1214 84)⟩⟩,⟨⟨Z455,(R u15 Z1559 15),Z3309,Z455⟩,⟨(R Z697 u46 46),(R u101 Z2000 101),Z3663,(R Z697 u46 46)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2486,(R (R Z3917 u63 63) u127 127),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u57 Z1245 57),(R (R Z2858 u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1338 u92 92),(R u121 Z2930 121),(R u1 Z45 1)⟩,⟨Z499,Z1712,Z3432,Z499⟩,⟨Z792,(R (R (R u42 Z2139 42) u44 44) u46 46),Z3762,Z792⟩,⟨(R u85 Z1106 85),Z2594,(R (R Z3960 u63 63) u127 127),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1488 85),(R u121 Z3027 121),(R u65 Z128 65)⟩,⟨(R u15 Z530 15),Z1811,Z3519,(R u15 Z530 15)⟩,⟨Z903,Z2256,Z3827,Z903⟩,⟨(R u85 Z1159 85),Z2678,(R (R Z4078 u63 63) u127 127),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1529,(R Z3102 u92 92),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1909 37),Z3614,(R (R Z591 u28 28) u44 44)⟩,⟨(R u84 Z967 84),Z2409,Z3874,(R u84 Z967 84)⟩,⟨(R u84 Z1219 84),Z2792,(R (R Z4153 u63 63) u127 127),(R u84 Z1219 84)⟩⟩,⟨⟨(R u42 Z466 42),Z1584,Z3317,(R u42 Z466 42)⟩,⟨(R u15 Z734 15),(R u36 Z2022 36),Z3707,(R u15 Z734 15)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3925,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u121 Z1268 121),(R (R Z2885 u52 52) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1363 u28 28) u59 59),(R u121 Z2934 121),(R u65 Z67 65)⟩,⟨(R u15 Z513 15),(R u42 (R u36 Z1727 36) 42),Z3437,(R u15 Z513 15)⟩,⟨Z797,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3775,Z797⟩,⟨(R u85 Z1110 85),(R (R Z2619 u52 52) u59 59),Z4056,(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u62 Z1504 62),(R u121 Z3040 121),(R u36 Z150 36)⟩,⟨Z542,(R u36 Z1825 36),Z3547,Z542⟩,⟨(R u84 Z922 84),(R u37 Z2291 37),Z3835,(R u84 Z922 84)⟩,⟨(R u85 Z1170 85),(R u84 Z2686 84),Z4130,(R u85 Z1170 85)⟩⟩,⟨⟨Z403,Z1540,(R u62 (R u57 Z3112 57) 62),Z403⟩,⟨(R Z612 u92 92),(R u37 Z1960 37),Z3619,(R Z612 u92 92)⟩,⟨(R u84 Z971 84),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3878,(R u84 Z971 84)⟩,⟨(R u84 Z1225 84),Z2806,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨Z473,(R (R Z1628 u28 28) u64 64),Z3322,Z473⟩,⟨(R u15 Z780 15),Z2031,Z3713,(R u15 Z780 15)⟩,⟨(R u85 Z1060 85),Z2548,Z3936,(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),Z2907,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
