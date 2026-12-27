import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2722930 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087801408) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 6375989319) (lf 17248936127)) (node (lf 86321394720901) (lf 62126769446929) (lf 999917878962077846) (lf 3309867)) (node (lf 118207768879239) (lf 16845856923) (lf 1603340847750348836) (lf 3178861)) (node (lf 6510092321) (lf 1728707) (lf 16040911055) (lf 117658213859356))) (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 7584096337) (lf 17248952545)) (node (lf 14161191059) (lf 8855234388183685070992) (lf 123160135155916) (lf 3408193)) (node (lf 119307817394327) (lf 106115557138605) (lf 131407143526599) (lf 3219847)) (node (lf 106113677861009) (lf 6912794631) (lf 9445818464107210014928) (lf 1335363))) (node (node (node (lf 1543577607) (lf 126459138850916) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 679955) (lf 3383707)) (node (lf 3557007381) (lf 1387141674136125460) (lf 1008928926708973774) (lf 3342667)) (node (lf 119857237680274) (lf 12953575611) (lf 16175145129) (lf 9664225296)) (node (lf 55528894341157) (lf 180324605132808) (lf 2056419) (lf 12886278208))) (node (node (lf 1140924423) (lf 4228243495) (lf 1540282755446358038) (lf 3391773)) (node (lf 47830433718291) (lf 11437260579116744491030) (lf 9445746397716005191888) (lf 3473761)) (node (lf 6375858209) (lf 106115691421857) (lf 7315693613) (lf 13087473688)) (node (lf 1368103) (lf 7315529805) (lf 17181868248) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 16040730831) (lf 16846151871)) (node (lf 113811198713999) (lf 106114751783057) (lf 14564384921) (lf 3424565)) (node (lf 819738705199775878) (lf 4362575931) (lf 9003056068993060733092) (lf 3342703)) (node (lf 35736342732817) (lf 6778626117) (lf 62129856946257) (lf 10469859356))) (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 132506252353743) (lf 3187075)) (node (lf 14161240211) (lf 3959873587) (lf 53332690001999) (lf 3547567)) (node (lf 119307817394313) (lf 864795044787683500) (lf 1071984270166999238) (lf 3441021)) (node (lf 1008894837687255184) (lf 127008023109831) (lf 9445818463007429755056) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 15435915366) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 14430134419) (lf 3178765)) (node (lf 99516071190675) (lf 103915996881045) (lf 193520556818464) (lf 3473749)) (node (lf 10478020867438799962132) (lf 12819325111) (lf 876643) (lf 125353990062096)) (node (lf 99517413531813) (lf 1695949) (lf 1859763) (lf 15033761888))) (node (node (lf 9739988966106397196292) (lf 12819243183) (lf 122610110882003) (lf 3522847)) (node (lf 30238247673863) (lf 105015642742935) (lf 9445746396616225063072) (lf 3375461)) (node (lf 10551960982613844508694) (lf 1153027620231151792) (lf 130307497500845) (lf 126454038577176)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 1007707) (lf 131953475846196)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 16040845519) (lf 140753462083774)) (node (lf 7674638247921714299016) (lf 132503030833321) (lf 6376087579) (lf 3359031)) (node (lf 13745439023113) (lf 4362575925) (lf 1612349146651181126) (lf 3482023)) (node (lf 53330676293657) (lf 6778560517) (lf 1657386792661942320) (lf 1376419))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 123709085556881) (lf 3293443)) (node (lf 1946329107) (lf 12148170899) (lf 6376054863) (lf 3424585)) (node (lf 972861642219094152) (lf 35738356244535) (lf 132506789404901) (lf 3383707)) (node (lf 319523) (lf 1035941177349128326) (lf 811091) (lf 15436374118))) (node (node (node (lf 13355786375) (lf 16108052592) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 186922480205844) (lf 3227925)) (node (lf 99516071190661) (lf 1098977826827436180) (lf 123710025212121) (lf 3408215)) (node (lf 103914654638221) (lf 35738356162593) (lf 1925347) (lf 85772107743256)) (node (lf 125906229469349) (lf 1695939) (lf 2007221) (lf 1925288))) (node (node (lf 92918464454789) (lf 11745419407) (lf 122610110881943) (lf 3326245)) (node (lf 5838659603) (lf 104465886920854) (lf 8634112179769926238370) (lf 3506533)) (node (lf 2214830097) (lf 1153027620096835744) (lf 62129856897103) (lf 10469269532)) (node (lf 100616656707719) (lf 15906480325) (lf 8255283261) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 1044928033423917192) (lf 6510223439) (lf 2105537)) (node (lf 1543675923) (lf 132504104607913) (lf 14698569883) (lf 3506487)) (node (lf 1261025489527685128) (lf 4094074909) (lf 13208364209366475784230) (lf 3391859)) (node (lf 123705863938201) (lf 5839118407) (lf 132507192074417) (lf 12215148598))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 1080978823360118928) (lf 3449251)) (node (lf 29138736029701) (lf 6863008549520194945170) (lf 15101321431) (lf 3162443)) (node (lf 1946378259) (lf 4362592303) (lf 15638257833) (lf 10939924496)) (node (lf 1368227) (lf 5436399625) (lf 2056437) (lf 16107044899))) (node (node (lf 11208417415) (lf 3288719399) (lf 22817570836) (lf 3473689)) (node (lf 810733704834072708) (lf 1396149973036711974) (lf 141302345474265) (lf 3318163)) (node (lf 8117414155484147122316) (lf 11806208975238779502624) (lf 62129722662989) (lf 98966247473176)) (node (lf 125906229436549) (lf 1925339) (lf 16443580633) (lf 12080144436))) (node (node (lf 756683911430455428) (lf 8781505959783715618958) (lf 122609976533143) (lf 3326247)) (node (lf 47832446984199) (lf 12685107355) (lf 1603340847750594628) (lf 3424615)) (node (lf 4362346521) (lf 680003) (lf 132507192058063) (lf 100066027552796)) (node (lf 127005338427527) (lf 1695823) (lf 208915397443644) (lf 12214689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 7449731143) (lf 17248805055)) (node (lf 95118293082253) (lf 106114751783081) (lf 999917328870719638) (lf 3326251)) (node (lf 118209782161559) (lf 9224227824150620029082) (lf 9003074085041039229124) (lf 3309933)) (node (lf 18143888220177) (lf 1859779) (lf 16040911023) (lf 123155772080156))) (node (node (node (lf 2483134469) (lf 1597547) (lf 2483134469) (lf 2483134469)) (lf 1433773) (lf 6510223377) (lf 17248952513)) (node (lf 10403111059) (lf 8855301943827497320592) (lf 1826911) (lf 3440961)) (node (lf 119307280507017) (lf 106115557138589) (lf 131407143526567) (lf 3375485)) (node (lf 123705863905425) (lf 56630687948871) (lf 9445818464107210014896) (lf 14362001443))) (node (node (node (lf 2617319431) (lf 15301697636) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 6107619411) (lf 3178761)) (node (lf 3556941829) (lf 1387137825643986964) (lf 1843297) (lf 3375445)) (node (lf 119859250954395) (lf 106115691372719) (lf 1080992019110461608) (lf 13087408144)) (node (lf 55528894275589) (lf 180325276237832) (lf 2056403) (lf 1376323))) (node (node (lf 1677795335) (lf 7449468967) (lf 1540278906820018198) (lf 3440925)) (node (lf 1677910023) (lf 105015642841255) (lf 9445746397716005191840) (lf 3490145)) (node (lf 4228079639) (lf 141300197744829) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 56628540203047) (lf 5436448781) (lf 16376463576) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 12885778496) (lf 1597573) (lf 1597573)) (lf 128104447402121) (lf 14966972615) (lf 140754267521246)) (node (lf 113261375774854) (lf 132504104607919) (lf 15101272217) (lf 3473717)) (node (lf 963853893275631750) (lf 4094124085) (lf 9003074083391570215076) (lf 3408241)) (node (lf 53330676293661) (lf 827461) (lf 62129722499121) (lf 15771861020))) (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 123709085573265) (lf 3195139)) (node (lf 1220629) (lf 3691405331) (lf 6510338135) (lf 3342663)) (node (lf 720660063086346376) (lf 864795044787617948) (lf 1071984270166999206) (lf 3473789)) (node (lf 1008911880453062808) (lf 118211393151111) (lf 1007715) (lf 15301640227))) (node (node (node (lf 4765048839) (lf 15772467302) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 981902380672499858) (lf 3244301)) (node (lf 99516339626131) (lf 846776247694688404) (lf 1585320401457250336) (lf 3490133)) (node (lf 10478020867438799912972) (lf 12819292335) (lf 1007723) (lf 126453501706256)) (node (lf 95119098552453) (lf 1679555) (lf 1728691) (lf 15302197348))) (node (node (lf 92918464454791) (lf 11879702671) (lf 119311441748167) (lf 3178789)) (node (lf 47830433718279) (lf 104465887019174) (lf 1859683) (lf 3391845)) (node (lf 10551960982613844508686) (lf 1153027620231151776) (lf 1080994218401956012) (lf 10201423896)) (node (lf 100617059377319) (lf 14832771277) (lf 1007675) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 14966972559) (lf 137454927200446)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 16846135515) (lf 3408183)) (node (lf 10330320810210796666888) (lf 4362575917) (lf 1612349146651181094) (lf 3506545)) (node (lf 53330676293649) (lf 125907840311429) (lf 1657386792527724592) (lf 12080021539))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 132506252353681) (lf 3326211)) (node (lf 3556941843) (lf 12550856883) (lf 123710025195735) (lf 3457353)) (node (lf 972865490711134344) (lf 4362592315) (lf 15638257893) (lf 83572547584016)) (node (lf 417827) (lf 1035945575395639430) (lf 811059) (lf 1925155))) (node (node (lf 10134610055) (lf 15906349229) (lf 22817685524) (lf 3375385)) (node (lf 99516339626117) (lf 9002857884217955877012) (lf 141302345490653) (lf 3473751)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 2056427) (lf 10200834072)) (node (lf 125905424130181) (lf 1794255) (lf 16443547829) (lf 16107503728))) (node (node (lf 92919001325701) (lf 16040452263) (lf 119311441649815) (lf 3211559)) (node (lf 47832446984211) (lf 855784546461073558) (lf 1876069) (lf 3539301)) (node (lf 4362346525) (lf 1597507) (lf 62129856897071) (lf 10940022812)) (node (lf 127005875314855) (lf 13758931085) (lf 25502367852) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 15302418532) (lf 872488965) (lf 872488965)) (lf 1044931881915957384) (lf 7583965263) (lf 17248952545)) (node (lf 82814444134824463330082835) (lf 132503030800529) (lf 9224371956933029675162) (lf 3522871)) (node (lf 1261025489527668744) (lf 106115557187765) (lf 131407277777095) (lf 3252619)) (node (lf 106113677893777) (lf 6912860231) (lf 141303419363505) (lf 12885426211))) (node (node (node (lf 13221798021) (lf 15033262176) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 1728595) (lf 3482023)) (node (lf 1677893637) (lf 1482805) (lf 15101321423) (lf 3195211)) (node (lf 6107144219) (lf 4228341815) (lf 16175145189) (lf 11275468816)) (node (lf 1466531) (lf 5436383241) (lf 2007267) (lf 16107462768))) (node (node (lf 13355901063) (lf 4228259887) (lf 1761367) (lf 3490073)) (node (lf 1237015) (lf 1396149973036711958) (lf 123709890961569) (lf 3375457)) (node (lf 8117414157133615890572) (lf 1441187619047604256) (lf 7584194637) (lf 100065759117336)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 17248887001) (lf 13087703092))) (node (node (lf 756688309476966532) (lf 1450033) (lf 999917878962176198) (lf 3162411)) (node (lf 100615582834835) (lf 16845873339) (lf 1603340847750594596) (lf 3457383)) (node (lf 6509830169) (lf 811075) (lf 132507192058031) (lf 105563585773596)) (node (lf 127005875298439) (lf 5436465223) (lf 25502253116) (lf 15772074038))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 14027448519) (lf 16846282975)) (node (lf 112710479126669) (lf 97318524493969) (lf 15101272279) (lf 3375413)) (node (lf 118209782145171) (lf 1548349) (lf 9003074085041039229092) (lf 3342701)) (node (lf 35736342732825) (lf 1613893) (lf 8855513644349823500462) (lf 125354795368476))) (node (node (node (lf 4630618117) (lf 1925315) (lf 4630618117) (lf 4630618117)) (lf 1417379) (lf 7583965201) (lf 17248821441)) (node (lf 12013723795) (lf 1466419) (lf 53332690034775) (lf 3506497)) (node (lf 119307817394325) (lf 106115557073053) (lf 127008828350631) (lf 3391869)) (node (lf 123708011454617) (lf 56630687883271) (lf 8892402629997261095088) (lf 14362632278))) (node (node (node (lf 4764803079) (lf 15772450916) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 5839151123) (lf 3211529)) (node (lf 83417800140907063963435012) (lf 11363464594523139899412) (lf 193520556818512) (lf 3391829)) (node (lf 119859250946194) (lf 12953575607) (lf 893035) (lf 117657408552976)) (node (lf 10773132750418740527108) (lf 180325276221448) (lf 2056371) (lf 1597608))) (node (node (lf 1677795333) (lf 7449600047) (lf 1540282755446259734) (lf 3522845)) (node (lf 3691192343) (lf 105015642841239) (lf 9445746397716005126304) (lf 3514795)) (node (lf 6375563287) (lf 106115691323553) (lf 132507057823917) (lf 123155503644696)) (node (lf 56628540137479) (lf 7315497029) (lf 17181769944) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 15772155968) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 16040714439) (lf 140754267521214)) (node (lf 6493974569610265067656) (lf 106114751766697) (lf 123159866687640) (lf 3506485)) (node (lf 963870385950048390) (lf 35738221977645) (lf 9003074085041038983332) (lf 3441009)) (node (lf 35736342700049) (lf 565253) (lf 1657386792662171728) (lf 131951865233436))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 132505178595473) (lf 3227907)) (node (lf 29138736029715) (lf 12282405043) (lf 6510338127) (lf 3375433)) (node (lf 7969714099905612644488) (lf 851282596235411612) (lf 1044962122311188646) (lf 3506557)) (node (lf 1335331) (lf 127008023044231) (lf 1007699) (lf 15302156388))) (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 5570600981) (lf 3391763)) (node (lf 86321931657349) (lf 1098981675319574692) (lf 1585320401457250336) (lf 3539285)) (node (lf 88521223397525) (lf 1581121) (lf 1941739) (lf 15771762704)) (node (lf 125905692598437) (lf 1794253) (lf 1126034062429536434) (lf 15436415078))) (node (node (lf 92919001325703) (lf 16040468655) (lf 119311441748119) (lf 3227941)) (node (lf 47832447000599) (lf 104465887019158) (lf 6913040483) (lf 3424613)) (node (lf 1318945) (lf 9445602264933595480224) (lf 1067481769849749676) (lf 15771828248)) (node (lf 96218610196615) (lf 15906513101) (lf 2056411) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 16040714383) (lf 2105585)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 14832853147) (lf 3424567)) (node (lf 1261025489527685140) (lf 4362575901) (lf 1612345298024710182) (lf 3539313)) (node (lf 88521223381137) (lf 112163408068740) (lf 141303419363565) (lf 12080930868))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 1080987069898670284) (lf 3350935)) (node (lf 29139004497941) (lf 12282388627) (lf 15101321435) (lf 3490121)) (node (lf 972865490711117960) (lf 35738356211759) (lf 128108608659625) (lf 85771570872336)) (node (lf 811043) (lf 5436399685) (lf 679987) (lf 1335403))) (node (node (lf 11208351879) (lf 15906218125) (lf 186922480205844) (lf 3408153)) (node (lf 702645114753925252) (lf 1098981675319459988) (lf 123710025179345) (lf 3490135)) (node (lf 8117288054694580748428) (lf 1441187619047702576) (lf 1941613) (lf 10939990040)) (node (lf 125906229502117) (lf 1925327) (lf 17248985321) (lf 100067638165556))) (node (node (lf 92919001391241) (lf 16040583343) (lf 122609976631447) (lf 3227943)) (node (lf 5838659591) (lf 12819341499) (lf 59930162520101) (lf 3359079)) (node (lf 6509830173) (lf 565315) (lf 13503521126143666798638) (lf 11275567132)) (node (lf 127004935774343) (lf 15906611405) (lf 208915397443644) (lf 125356540198966)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 6510223437) (lf 17248952513)) (node (lf 10134659219) (lf 132504104607889) (lf 123709890977949) (lf 3350935)) (node (lf 84122774184073) (lf 106115557187741) (lf 131407277777063) (lf 3449251)) (node (lf 123705863938193) (lf 6912925767) (lf 141303419347121) (lf 12886237248))) (node (node (node (lf 7231862348606289805445) (lf 15772418144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 712787) (lf 3514795)) (node (lf 3556974613) (lf 33538661720085) (lf 14967070935) (lf 3244363)) (node (lf 10404369013426366930962) (lf 4228309039) (lf 132506789388457) (lf 98965710602256)) (node (lf 1859747) (lf 180325276237892) (lf 2007251) (lf 12080971828))) (node (node (lf 13356032135) (lf 3288719375) (lf 52232641372183) (lf 3522841)) (node (lf 1677910035) (lf 1396146124410372118) (lf 141302345474209) (lf 3408225)) (node (lf 2214813719) (lf 1441187618913386528) (lf 7584194605) (lf 105563317338136)) (node (lf 8412490009117514285188) (lf 1679437) (lf 140753864818904) (lf 117659824472116))) (node (node (lf 1155085) (lf 62126769446959) (lf 999917878962176150) (lf 3195179)) (node (lf 118207768879251) (lf 12819325083) (lf 1603336999258325028) (lf 3506535)) (node (lf 4362346513) (lf 1614019) (lf 16175194319) (lf 10469531676)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 17249034479) (lf 131953610063926))))) (node (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 14966989007) (lf 16846282943)) (node (lf 918828892453707908) (lf 132503030849705) (lf 123709622509721) (lf 3391797)) (node (lf 118209782145159) (lf 35738222026805) (lf 8707908163813707907236) (lf 3211631)) (node (lf 53328528777241) (lf 630853) (lf 1974385) (lf 126454307012636))) (node (node (node (lf 2483200005) (lf 16107044931) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 62128917192721) (lf 3162371)) (node (lf 14161207443) (lf 3691421747) (lf 6510338139) (lf 3522881)) (node (lf 119307280490633) (lf 103915996946589) (lf 131407143297191) (lf 3416479)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 9445818464106941382832) (lf 15033172003))) (node (node (node (lf 2617434119) (lf 131956697071716) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 14698602707) (lf 3227913)) (node (lf 86321931657363) (lf 103915996995733) (lf 1585320401457250336) (lf 3424597)) (node (lf 1286173) (lf 12953575599) (lf 909419) (lf 123154966773776)) (node (lf 10773348923200854310916) (lf 12175328519692063703106) (lf 1859795) (lf 14362673238))) (node (node (lf 1677860873) (lf 11879702695) (lf 12617996332616565440534) (lf 3490079)) (node (lf 5838675991) (lf 100617327796375) (lf 9445746397715736690848) (lf 3539297)) (node (lf 6375858199) (lf 141300197744817) (lf 132507057627309) (lf 125354526933016)) (node (lf 10846928735012479320070) (lf 7315496973) (lf 2056315) (lf 15772057652)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 13893165199) (lf 140754267390142)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 6376087635) (lf 3522869)) (node (lf 1253401) (lf 35738221977629) (lf 1892455) (lf 3457393)) (node (lf 53328528744465) (lf 6778626117) (lf 1657386792662171696) (lf 1376291))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 132506252353741) (lf 3252619)) (node (lf 1677893651) (lf 12550840499) (lf 6376087639) (lf 3408201)) (node (lf 972865490711134356) (lf 1564735) (lf 1071984270166769830) (lf 3539325)) (node (lf 303139) (lf 963883583311200390) (lf 1007667) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 16107044971) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 22817685572) (lf 3178773)) (node (lf 99516339658901) (lf 1098981675319574676) (lf 193520556703776) (lf 3359063)) (node (lf 88521223348365) (lf 35738356260897) (lf 1958123) (lf 131951059927056)) (node (lf 99517145063557) (lf 1925325) (lf 2007269) (lf 1376363))) (node (node (lf 84122371432581) (lf 12819226791) (lf 122610110881991) (lf 3309861)) (node (lf 3691175955) (lf 100617260679318) (lf 15504023779) (lf 3457381)) (node (lf 2214830105) (lf 1153027620231053472) (lf 1957999) (lf 131951596797976)) (node (lf 127005338443943) (lf 14832738501) (lf 2056379) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 1712209) (lf 2105569)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 14967070875) (lf 3473719)) (node (lf 1261021641035644936) (lf 4094074925) (lf 1612349146650951718) (lf 3359091)) (node (lf 106113677893785) (lf 1630279) (lf 132507192074449) (lf 12214255651))) (node (node (node (lf 11074183301) (lf 125359358771296) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 1008921229322190992) (lf 3416479)) (node (lf 1946361877) (lf 12550824083) (lf 123710025162959) (lf 3539273)) (node (lf 1269787) (lf 4362592311) (lf 16175145191) (lf 9663963152)) (node (lf 1351843) (lf 4765294601) (lf 1666398938913718322) (lf 1925283))) (node (node (lf 13355835527) (lf 1433647) (lf 186922480205844) (lf 3424537)) (node (lf 810731505810817156) (lf 1499191) (lf 123710025179297) (lf 3539287)) (node (lf 8117414157133615939724) (lf 1441187619047702560) (lf 7584194661) (lf 11275534360)) (node (lf 125905692565637) (lf 1794243) (lf 17248985305) (lf 105565196386356))) (node (node (lf 684626317392527492) (lf 16040452239) (lf 118211661586583) (lf 3309863)) (node (lf 5838921751) (lf 12685107379) (lf 59930162274341) (lf 3408231)) (node (lf 2214797329) (lf 581699) (lf 16175194343) (lf 98966515908636)) (node (lf 127005875364007) (lf 15906480269) (lf 25502367804) (lf 126456051843126)))) (node (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 7583965261) (lf 17248821441)) (node (lf 10403094675) (lf 8855301943827497320616) (lf 123709890863261) (lf 3375425)) (node (lf 119307280507029) (lf 103916399665309) (lf 128108608413863) (lf 3187075)) (node (lf 123708011454621) (lf 5839052807) (lf 141303419314353) (lf 1597475))) (node (node (node (lf 1105927) (lf 131956428636256) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 745555) (lf 3547567)) (node (lf 1946329093) (lf 1387141674136125476) (lf 14967038159) (lf 3293515)) (node (lf 102814874558611) (lf 106115691405495) (lf 15638241449) (lf 105562780467216)) (node (lf 1351717) (lf 1477224662940811272) (lf 2007219) (lf 12215189558))) (node (node (lf 1122313) (lf 7449485359) (lf 1540282755446358086) (lf 3244315)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 141302345441441) (lf 3440993)) (node (lf 4228128795) (lf 106115691421873) (lf 7315693645) (lf 10201096216)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 17181868264) (lf 123157382692916))) (node (node (lf 9887797121270329483268) (lf 62126769446957) (lf 972895731106496662) (lf 3244331)) (node (lf 100615582834823) (lf 16845889723) (lf 13134568224772871192612) (lf 3539303)) (node (lf 6509830161) (lf 1630403) (lf 16175194287) (lf 13087506460)) (node (lf 8486285992611741450374) (lf 7449747535) (lf 17248936159) (lf 12885450816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214e0b9833706ad 0x117a42ac39d08bd 0x1b7a42bc3a30952 0x132442cc6570e3a) (w 0xb5242dc0bd022a 0xbb2165c2cb0b7e 0x73c165485d855a 0x1182430c0d310bf)) (q (w 0x16b42274863887a 0x1ca436488658be6 0x1bb437786390c76 0x219e2ab838b0a02) (w 0x21a61a083470469 0x1c2c435c7270dd5 0x21be255846490db 0x21c615380bd0581))) (q (q (w 0x1b3a439c4bf08f5 0x21de35688758e62 0x194c43cc7310d21 0xa9c08a82db10f7) (w 0x1c9243fc0bd10fb 0x220e36e88818e4e 0x1432442c4c90be6 0x71a283c5070b76)) (q (w 0xc31386290cd6 0x221e2e4852a8a1b 0x182a444c0ed0229 0xbe40a2488b8b86) (w 0x194a446c15502b6 0x2246230888f90ea 0xb6a449c5b508c1 0x225e07b8895854e)))) (q (q (q (w 0x5a44cc43d08a5 0x118a44dc0c901a2 0x227e21e889d81ee 0x17cc450c8810e15) (w 0x2d416048a38b1a 0x229e2da830f114b 0x1442437c0e710dd 0x1c9c33048a989da)) (q (w 0x1b3c39886c28cc3 0x16da456c4511157 0x1a8238bc6410e2e 0x1cc436d48af8e4e) (w 0x22ce30b85e49163 0x1b4a45ac71d0d11 0x1a1245bc6fb0e22 0x16c427e48b990f2))) (q (q (w 0x22f639386c49177 0x131c22888bf8dba 0x14fc4034451887a 0x1a1c16144c78f82) (w 0x22c436748c18c6e 0x230e36e84ce9163 0x117a462c6c50c6e 0x7cc29648c79162)) (q (w 0x232e37286e29193 0x22bc34348cd8d4a 0x234638e86c6919f 0x234e0a584570cc6) (w 0x7240e888450469 0x1cc439148d5836e 0x236643c869e91af 0x8d246dc35b05b2))))) (q (q (q (q (w 0xa3411a48dd8392 0x238615382c291bf 0x1afa471c8d906b5 0x8841e386810db2) (w 0x239e0f882ee91cb 0xb2a474c2b1059d 0x18d434148eb8392 0xd1417646838442)) (q (w 0x23be15a82ec91db 0xb3a478c5bf05dd 0x91c11a48f3855a 0x23de393868691eb) (w 0x1b2c47cc6e50d19 0x1bbc38886c891f7 0x13f447fc45511fb 0x240e0f9852e9203))) (q (q (w 0xd72482c3490469 0x16d422b4907919e 0x1162485c2c51213 0x1b94365490d918a) (w 0x1f7c0d287d6921f 0x20ac0d288029223 0x245614c821c9227 0x245e0cc81971009)) (q (w 0x24660db81b90431 0x1ba448dc7310de9 0x247e2e582ee923b 0xdba340c6810441) (w 0x3f400b49218532 0xbbc3cc49238202 0xd5a492c1b90376 0x1a4416e492791b2)))) (q (q (q (w 0x22d439449298c82 0x24ae38e8728916b 0x17ea496c8b50bed 0x185441a492f8aae) (w 0x164a498c5fb0aae 0x18543b749338e16 0x24de19b8354926b 0x5b4320869f06ad)) (q (w 0x155c28287669273 0x22bc392493b8aaa 0x17ec49ec357115f 0x25060668134927f) (w 0x117a4a1c3f10ad5 0x1c7435849458956 0xf0c4a4c6df128f 0x1a524a6c4cd1297))) (q (q (w 0x1c6c31646958e3a 0x2546001867f129f 0x140c284824f0ad5 0x92c127821c92a7) (w 0x4fc0ac49558ad6 0xc4a786bc827f 0x1c942fb4159878e 0x3dc3ad494f8c6e)) (q (w 0x256644185f692af 0x2374168495b899e 0x257615382be91bb 0xb424afc5ab09f5) (w 0x155c49a4961855a 0x18643ae49638bf6 0x18e439489630622 0x1d9c1c5844f0d8e)))))) (q (q (q (q (q (w 0x10f42e885cf0eb2 0x1b1439386ae92c7 0x12344b185e292cb 0x258e28f84c308b6) (w 0x22a4b3c2a705b1 0x18d4319496984e2 0x192438f86b88c67 0x16744a14635878e)) (q (w 0x141410e85090496 0x5b4486464983a2 0x17bc2e646b98156 0x5c23582b7856e) (w 0x14240e985e308d7 0x25542b483f1046a 0x250e02e81b906fe 0x74c2f1846b0469))) (q (q (w 0x250c282846b839a 0x1740dc837f0c2a 0x11ac284496b8eda 0xdfc1c2838b0ece) (w 0x11ae3b6805d0372 0x155c102896b0ecd 0x113c2d685f31276 0x1abc31b86c50e4a)) (q (w 0xe5c3b7846b077a 0x113c2da82d8840b 0x81630a820488d7 0x113c49dc5b109f1) (w 0x1bae31b86c50dd6 0xef42ab896b8d5e 0x1d9c30a838b0ede 0x8161cb82050b9e)))) (q (q (q (w 0x7bc10284211269 0x8163b185250a3e 0x1d5a49ac2b30b99 0x1b52102c963040a) (w 0x25b634c89638dca 0x32c474496f88be 0x25c6430801711d3 0x114a4b9c2b30469)) (q (w 0x17442ef49758182 0x81428f85de92ef 0x25ee44184ce92f3 0x17924bec33f06d5) (w 0x16e4305897f88de 0x10f43b185df1303 0x18f434c89669307 0x2616197845f0daa))) (q (q (w 0x1d6c4c289810ec5 0x260c0f0839703e6 0x183425185d10eb2 0x8144bc85b90c16) (w 0xd5a102c51f0a4e 0x1d5a4bcc4c9119a 0x231c2644205840a 0x26061c58806918f)) (q (w 0xeba4bfc51f12fd 0x2616205898386fe 0x26124c3c5cf0bb9 0x1ff24bfc05d12fe) (w 0x117a4c2c7f50aae 0x24f42fb4989887a 0x233e4678356927b 0x1084267498b8582))))) (q (q (q (q (w 0x182c2dc85de931b 0x25fe293851f12fe 0x140c3f08311100d 0x17cc2fb85550aae) (w 0x26464ac84c8931f 0x264e2d3824b0b41 0x15b24cac5ed0981 0x8d24cbc5a11326)) (q (w 0x22bc2fa49998bde 0x26764b682dc9337 0x19724cfc6e50d69 0xe2c22c465d8c7e) (w 0x268e1c5844e9343 0x177a4d2c0b70eed 0x234439449a78b9e 0xe142f984591353))) (q (q (w 0x26ae28285090aaa 0x26b62fb85ad08a5 0x18e431e87290d96 0xa4d7c6890d1a) (w 0x114a4d8c62f0c5a 0x1ca42da86390d8e 0x26ce4d785f70582 0xefa4dac5cf0a05)) (q (w 0xda24dbc45912ca 0x16824dcc26f04ce 0x63c26745a1882e 0x169c1f6856c9377) (w 0x1b1c235456d8b46 0x1ca432086390d22 0xe2c3f0446b8e46 0x2f418889b2937b)))) (q (q (q (w 0x27061c587f4937f 0xbb24e1c27b06b5 0x27160dc81f712e6 0x27040f9838b0f95) (w 0x27260558458938f 0x1cf24e5c2ad0599 0xbfc2e649cd8846 0x1a6e31f869a939f)) (q (w 0x27462678949077d 0x8d24e9c2b1002d 0x2f447049d583de 0x16d408882dc91c3) (w 0x18fc34749d7877e 0x25464a882208d1f 0xe524ecc6af0779 0x1414284803107e2))) (q (q (w 0x276e2e881d10c92 0x27424eec949099d 0x1f4c39d842100ce 0x99c04887c10322) (w 0x186430a823504e2 0xfa41f985cd0bde 0x1ec22482b1079e 0x7440ea8017072a)) (q (w 0x26d428283850076 0x1740dc839706fe 0x10843e949d18b9e 0x26ea4efc191099e) (w 0x277c407873f0842 0xfb413882670122 0x17bc2b5823507ee 0x15340dc86190c2a))))))) (q (q (q (q (q (q (w 0x17cc39286370dba 0x112415885cd0bce 0x7540ec801700f6 0x173c02e81b906fe) (w 0x18542b542718aaa 0xe44b081fd0446 0x9c428483f1072a 0xdfc4e8854d13b6)) (q (w 0x9c62e7805d0372 0x16bc4ddc9af0581 0x26fc18880bd13a3 0x277e3e087bd137f) (w 0x17c4a149e18c32 0x14142848385136e 0xada4a1c5cf072e 0x73400b82350892))) (q (q (w 0x10844a182b783a6 0x1740dc837f101e 0x26fc30a880d0b9e 0x16b44c74943817a) (w 0x1b144868453070a 0x133c36e86370e4a 0x5c182813e931f 0xfd41fb85fb046a)) (q (w 0x254c2aa824f03a6 0x4fe2e789b50a12 0x4fc1c289d7089d 0x263c05580b70eee) (w 0x1a4436287250d62 0x1b7c32086370c72 0x108426786db0dba 0x1f540c886150fd2)))) (q (q (q (w 0xdfc4a187e70fae 0x27842e7805d0372 0x7bc30c839703c2 0x147c13889e103e6) (w 0x4fe4bf82050a4a 0x1acc138c4210779 0x203c22c86c90c76 0x18ee30a86191302)) (q (w 0x8141cb80bd137e 0x8824a1c13f12fe 0xcd4317867f8cfe 0x271c00182d90c5a) (w 0xe341ba81e100c6 0x46c1c588430f56 0x17cc2fb82430612 0x114c2d685b50882))) (q (q (w 0x1a4436287250cae 0x1b7c32086370c72 0x243426786db0dba 0x1ff2316c1910842) (w 0x4543e981f301ca 0x116436286370caa 0x64431688470716 0xb6419786128c5b)) (q (w 0x1ca42f985af0bce 0x1b1c32086390d22 0x26a4229462f8d86 0x114c2d685f28c73) (w 0x13e24c7c6c30e46 0x185431649b78b56 0xf1a316c3970c76 0xc6c11a46bd8d7a))))) (q (q (q (q (w 0x25fc31682048637 0xc7c11a462d827e 0x73c4e9431f864e 0x1dea16ac2d5059e) (w 0x17ea4e3c80d063e 0x155c49f49d3915e 0x18543098851065e 0x11ac2fd493f908a)) (q (w 0xe2c3c6832f0aae 0x1e143bc86150c26 0x644182893f063e 0x171417d88dc88d7) (w 0x18644e348dd8aa6 0x11bc16a88dd08d6 0xdfc0f981ef0bc6 0x147c02e81e10372))) (q (q (w 0x17da235c5d10a4e 0x1b14392844f0b5a 0x1c44387493f8c6e 0x164c4ebc6e10e1f) (w 0x25241de49e3899e 0x10841c58949899e 0x5ec3e987cb13cb 0x2ac1cb846b0c2a)) (q (w 0x10844a4446b816e 0x18543eb87e90322 0x18b423589bd0c32 0xe5c4bf813f1286) (w 0xe2c1de413f840a 0xe54018895488d7 0x173c282850907e2 0x1a1c39386548c5b)))) (q (q (q (w 0x279e43586ae9287 0x1a9c2c9863f0e29 0x27a601b82ce8c7f 0xb3a03dc02f00f5) (w 0x2f416149eb849a 0x1ace38886b293db 0x2f44d249ef8cb2 0x27c64b28454934b)) (q (w 0x27ce31b86c508b1 0x133a4fac0670e75 0x27e608d89f790b2 0x27ee0c881870ef5) (w 0xa4fec8bd0ca9 0x1732313c6290c4e 0x21d43424629814e 0x2224447846293ff))) (q (q (w 0x118a500c43d01da 0x3b4153899d933a 0x28161a2860c9407 0x27860f985d113c1) (w 0x1f744df86191005 0x18643f54a078ba2 0x280e21e89bf1406 0x17cc2ab86150fd1)) (q (w 0x1c8c34c82dd0b5e 0x1b3c36a86410c7a 0x1f543f080ed08c6 0x2784503843d1406) (w 0x7841cb85d10b9e 0x26662a9899893c3 0x452501c43d118d 0x114a503c45313fa)))))) (q (q (q (q (q (w 0x6cc4f64a0993fa 0x39416e4a0b835e 0x178a506c6410d22 0x147c2618a0f891a) (w 0x81409f897f13c2 0x26d41c2844e827f 0x17dc41685550b5a 0x1c9436289310bf6)) (q (w 0x19043678462840b 0x1f02320c4530d86 0x1c7432b493183e6 0x278608a86a30caf) (w 0xcdc16f4a1186b6 0x285621e8a069427 0xb3c50bc5c50c25 0x18f43964a198ba2))) (q (q (w 0x7bc18f89708c7b 0x17ca4b8c5d10372 0xbb250dc6370e4a 0x2e408d4a1d8b7e) (w 0x283650686da943f 0x1332493c92712cd 0x16bc2fb4a218956 0x1a1c3928a238582)) (q (w 0x289636e86878c6e 0x249a513c6a106ad 0x23e416049278622 0x263247cc1150cb6) (w 0x18de31b8a298dba 0x28ae23288b10999 0x1faa516c9ef0231 0x1a3451149319262)))) (q (q (q (w 0x23342674a238e5a 0x28c639886ac945f 0x28ce37286f10a01 0x279251ac06f011d) (w 0x12242f14a378302 0x28ee19b89669473 0x25d251ec0f71339 0x179251fc43d118a)) (q (w 0x5b409a4a418912 0xc6406089ba9487 0x291e03987c6948b 0x289e19b8181144d) (w 0xb12524c4210989 0x5d44c84a4b935e 0x155c2f94a4d8632 0x294624487c6949f))) (q (q (w 0x294e2ae83170be9 0x227c52ac8b10989 0x6044634a578956 0x295c4984a598956) (w 0x10f452c880f0842 0x24c630c8615072e 0xc440c086370409 0x147c49888351006)) (q (w 0x81630c86150a4a 0xca231bc0811469 0x1cc00b432985f2 0x28d614083589263) (w 0x118a52bc3190ef5 0x262252dc2e112da 0x131436d87310d9e 0x297e50e85e294bb))))) (q (q (q (q (w 0x122430985b90bc5 0x40c2de847c94c3 0x28dc3fa4a638bc6 0x16f42e7847d0206) (w 0x299624485e30912 0x1ff2531c48914c5 0x24e409a4a6594ca 0xb7c0fe80730d22)) (q (w 0xcbc13780db1246 0x16e42de861308fa 0xa9c4dd80ab0bc6 0x6e40f08a6314ca) (w 0x28ea49cc3110912 0x132437186e50d32 0x26ec055812f02da 0x128c18881e1054e))) (q (q (w 0x29960c084c89377 0xe144da8a5f1381 0x17ec2d68555089e 0x1c9c39686c50bee) (w 0x299437186dd0dca 0x128c23c86031376 0x1741bf83971272 0x1b8e18884890c2a)) (q (w 0x279405580731485 0x11f4403863b1246 0x7f42f185bd0b9e 0x24e44078a6104de) (w 0x186430a81b914c6 0x173c2f1463b8912 0x1ac423588071247 0x108426286df0e3a)))) (q (q (q (w 0x18ec37184a3101e 0x185430c82050912 0x147c02e837f072e 0x81609f85270a4a) (w 0x1f8231dc5d10bc5 0x1f5c2f185cf146e 0x18ec30a86190fd2 0x4fc28f83970912)) (q (w 0x12ac50146e3840a 0x1b8c3ee83970302 0x18643eb4939840a 0xc6a102c2051272) (w 0x934195431b8642 0x87415889309273 0x9bc50c493185a2 0xb5416782ad03fa))) (q (q (w 0x1f1a16ac5d10372 0x1c74363844f087a 0x20d4433882c9377 0x280c25589889407) (w 0x17dc39287270da2 0x17340ec85e70c2a 0xb440df80170896 0x254a501c5d11136)) (q (w 0x1c1ca81dd0c2a 0x7bc50b82d11406 0x14941cb822304de 0xb5418283d30ba2) (w 0xebc1ea83c90816 0x4fc0dc889b0dc6 0x17428f8527040a 0x29c2254a0386fe)))))))) (q (q (q (q (q (q (q (w 0xbec17a85cd138a 0xab44b0824d046a 0x1744292837f0372 0x285e25588c6938b) (w 0x8d412682491261 0x7f446e861305ea 0x102c16a8a03138a 0x17441d783d507a6)) (q (w 0x6e437182051136 0x149c28f805d06fe 0x5b44f24205827e 0xebc205860a85ab) (w 0x177c2f285b90912 0x149c28f805d06fe 0x179209fc205027e 0x22e416042058916))) (q (q (w 0xd6c46c82de8dc7 0x1c9c3498a3a9137 0x17d42d684549173 0x14241f885049263) (w 0x17ec4d4844e938b 0x28662ab8a038716 0xd7251bc31106b9 0xa9c51e49e193c2)) (q (w 0x113a51ec43d03c2 0x20dc2ab838b0c5e 0x10f451e87df13b6 0x149428f839703c2) (w 0x20f430a883f0a4e 0x102c3e481f30fe6 0x25fc30b882b075e 0xebe02e837f027e)))) (q (q (q (w 0x155c1c5862f08b1 0x178c41b80b708de 0x7844b889db0f06 0x149428f805d06fe) (w 0x20f430a883f0a4e 0xebc3e481f30fe6 0x149e09f897f0c2e 0x18be2ab838b1261)) (q (w 0x18bc41b82b70c59 0x185c41e8615107e 0x1b2c02e837f0372 0x1a3438e86e50e52) (w 0xa9c05e82c10d12 0x147c29387df0622 0x7bc30c88050a4a 0xebc3e481f30fe6))) (q (q (w 0xade09f897f0c2e 0xebc15b8a390ec9 0x25fc30b813f0a3e 0xebe45c8724856f) (w 0x1a44292c7310dd1 0x17d42d5896709f2 0x155c1c58337075e 0x7cc3f981e10622)) (q (w 0x20fc2e788370f92 0xadc2e887df0c2a 0x25fc30b8619100a 0x26a42fb42b7827e) (w 0xc6406083af9132 0x169c1f685a28a4f 0x4c007810a87db 0xdac144831a8c5b))))) (q (q (q (q (w 0x2dc44c462f86de 0xdc414988688d13 0x12142f0469186d6 0x1cc64fe81128e4b) (w 0x14dc45cc6210bbd 0x14cc277852c92e3 0x1c002810a92ff 0x9b412482a093b7)) (q (w 0xf1251ec36f06d6 0xbbc3ea4a5f92ca 0x1152530c5bf0ba2 0x1cc60b780b70e62) (w 0x1744531c6250e49 0x24ae49586ec94cf 0x34c4e582f50655 0x12dc23d4a69806e))) (q (q (w 0xab44f489ca94d7 0x111c259847a93d3 0xdc412382ca94db 0x218c455845294df) (w 0x29ce37286fc94e3 0x29d618e83250469 0x115253bca090225 0x235c37a4a799302)) (q (w 0x18e631c85f691af 0x29ee28b88b708c5 0x1ad628a8a730d69 0x89c15781dd0599) (w 0x29ce0cf837083bb 0x29f61e189ef0225 0xbba53fc7270ded 0xb2a540c05b00ba)))) (q (q (q (w 0x279c1e04a83837e 0x2a1e2d88514950b 0x1c3243bc8770781 0x9bc0ff4a898e3a) (w 0x172c48f82ed1517 0x2a3e0f08512951b 0x2a2a548c04f0265 0x11fc17782ed1502)) (q (w 0xe743204a8b8206 0x247427d4641887a 0x2a56145836e9527 0x16cc37286fd0a29) (w 0xc6448546d58daa 0xd0c53a490b8182 0x25f254bc36f06e2 0xa54145823514ea))) (q (q (w 0x1b5452d497d952e 0x26a42fc46d588c6 0x1bb254cc45714b7 0x1b9437846ed8e3a) (w 0x2a7647e84f89537 0x1b1237dc7110df5 0x2a7e28a8a7f94fe 0x10f4550c9bd08a9)) (q (w 0x2a9608189249547 0x12dc2734a8b9516 0x127c27444298852 0x12742714aa7885e) (w 0x155c2fa4aa98966 0x2ab6455844e9557 0xbaa557c56f0c15 0x2ac61a2860d0a3a)))))) (q (q (q (q (q (w 0x1b2a559c3bb0a01 0x242a519c5571466 0x115a485c6c90d16 0x147c1774ab591f6) (w 0x1bba28fc10308fe 0xb409746ef8e22 0x14cc49147118266 0x2ae629b85e4956f)) (q (w 0xbd449c4abb8c42 0x1ac249cc2d1059e 0x99c1b746b19512 0x7841cb852c9513) (w 0x2afe19f8234957b 0x2a0a560c34505d5 0x121c0994a838156 0x2b1621e882e9587))) (q (q (w 0x1b3a563c39d1069 0x118c27e85258a4a 0x1b3e276839d0716 0x14b247ac26911e9) (w 0x22842c94ac980a2 0x17043064acb8be6 0x16ec2e482cc959b 0x2b4621283c4959f)) (q (w 0x2b4e2dd85c905a1 0xa56ac26d0c19 0x3dc32046338c66 0x2b6625c848095af) (w 0x2b6e182832f06d5 0x2a261a18a8905d5 0xbba502c5b91409 0x3dc3fe4add83f6)))) (q (q (q (w 0x117c0b2814895bf 0x1c9c38e86d10cc6 0x2412331c6c50d8e 0x76416846c58696) (w 0x9cc17546c78ba6 0x217413782ee920b 0x13b42894ae1855a 0x27ae4f582d095c7)) (q (w 0x432572c4b908f9 0xf02086c007000a 0x1aa435349f193e2 0x2b9e21285928d4f) (w 0x1452574c6c510b9 0x2172575c39d09da 0x26643064aed868a 0x2a6e54d865a95df))) (q (q (w 0xf02578c0a10b99 0x2bac1c586f51462 0x3400280d48deb 0x2bce02c82ea9463) (w 0x1be2519ca3308a9 0xb5c55246f98e3a 0x2a9613689988e3b 0x2bd6111822d0659)) (q (w 0x14a257bc5c50c19 0x10f45384af989de 0x1b2c31e85fa94e3 0x19a635486688c7b) (w 0x2662365c51b0c15 0x2bee308860f0afe 0x179c16d832f0c1d 0xa541b84afd8b5e))))) (q (q (q (q (w 0x3dc3fb4aff8642 0x25a602a89689603 0x161215cc1bb0571 0xdfc1d845858a9e) (w 0x13c61c184f08763 0xe52225c3810895 0x6e40fe439586fa 0x8060dc820083fb)) (q (w 0xeca0ffc1b903fd 0x15342b543b386fe 0x76e0db81da8ad7 0x272a0efc1b703bd) (w 0x17444b04b038ba2 0x23d60db88f492c3 0x79a2b1c5450ac5 0x6c40f441e78362))) (q (q (w 0xe9e1bb83a683d3 0x15d20e2c1af0389 0x6bc0e345758a8e 0x271e3ce89c6838f) (w 0x284a31bc1950c6d 0x16e446e4b0581ee 0x25562a6895491bb 0x19220eec23103b9)) (q (w 0xb5c54546498ba2 0x14360d7850c9517 0xa318c6310005 0x193404d40038c56) (w 0x18ae33d82208137 0xf1a110c67d0441 0x1afc1e3464d8d76 0xf1e36083c68cf7)))) (q (q (q (w 0x26a2dbc7190b6d 0x1c9c2db409b8e4e 0x196e372865a8b6f 0x1992333c6e50ccd) (w 0x1c7c31546658d52 0xe39080028c57 0x1932110c7210441 0x1c6c323464d8e42)) (q (w 0x194638d86508c8f 0x19d2336c71b0cd9 0x1b6431846758e36 0x19ee36c867a8c63) (w 0x19e2338c69d0ce1 0x209400b46798d3a 0xf461e880168cfb 0x5a1c0c381002d))) (q (q (w 0x1e7c00b437d86fa 0x1aa641180168d3b 0x5a1b9c373002d 0xe0c00b437f86fe) (w 0xf2e1e580168707 0x5a1ebc3d7002d 0x206c00b46bb8f8a 0x1b0640080168d7f)) (q (w 0x5a36cc829002d 0x1fbc00b46e59026 0x1c6e40f80168e33 0x5a38fc761002d) (w 0x1f6c00b4721902e 0x1d0e3a180168e4f 0xf6a00bc77f002d 0x2c1ed4015802a))))))) (q (q (q (q (q (q (w 0x4600883da8017 0x13c21edc7b70cf9 0x6b434e44f1837a 0x1a763da86a88cfb) (w 0xe0a1b9c7a106e5 0x17444f44383837a 0x1aee3c886ba8d53 0x1b0235fc7ad0d7d)) (q (w 0x1eec36c46c18f3a 0x1b963d286e48db3 0x1c6a38cc7990e31 0x1d5438f471b8f62) (w 0x1c863d487208e3f 0x1d0a393c7950e4d 0x1dcc00b47398e72 0x192629f8648802f))) (q (q (w 0x1d0e07f80fb0d81 0x1d8619b80f705b5 0x19023bfc93905d5 0x30418c89750cc6) (w 0xb3a331c39d087a 0x17142f789eb0656 0x74415882d08bdf 0x1ede36282ec8f3f)) (q (w 0x1f16140855715cd 0x1d823edc39d0fc5 0x73c16847ef854e 0x16e42f74801855a) (w 0xc4418a87768bdf 0x247c0f883809027 0xa9c3718896902f 0x1aea40fc3371037)))) (q (q (q (w 0x1c9a411c0ff01f6 0x14aa412c0ff01f6 0x924552482983e6 0x2a961a3836e93d3) (w 0x2afa573c907057d 0xdc41b582890526 0x2c1e0c8898c957f 0xabc584c0370599)) (q (w 0x16ac2f941dd83ba 0x2c2e435888109f6 0x566220843f02b1 0x2432586c0b708b1) (w 0x27f422c4b0f816e 0x2dc589c11b1623 0x27764ee83c4962b 0x16c416581bf09f9))) (q (q (w 0x21ac22c844f0156 0x24241604b17917a 0x26ca484c8f7117a 0x77416749b393a2) (w 0xa2411a41dd855e 0x37c4d842938526 0x2c6625384c893a3 0x15bc58dc4a30c15)) (q (w 0x25461548950963b 0x37c58fc2ab05b5 0x2bc06e81149643 0x114c2da82da9647) (w 0x195432988bd10f2 0x21a592c0e5022a 0x1ac41e24b2787e6 0x4400a86c08d63))))) (q (q (q (q (w 0x20404b4b298016 0x2cb62aa858c9657 0x6bc0da84fb0f55 0x274607489d0965f) (w 0x13e2598c0e505b5 0xdec40c8b338aae 0x152c2fa4b3586ea 0x155c5854b378a8a)) (q (w 0x2ce62a585f29617 0x113a59dc5eb0bed 0x2bea59ec37906ea 0x18741a283690642) (w 0x96c12c82de967f 0x2ce62a28b389683 0x1baa5a1c23b0bf5 0x2cea5a2c55f071e))) (q (q (w 0x12428a4b478612 0x97c12c8ae28093 0x12602380489693 0x13e25a5c5770b4d) (w 0x4f40b54b4d89da 0x5ae1a28368827b 0xdf25a7c9b70be9 0x13b438b4b518076)) (q (w 0xc24199835696a7 0x4f612e813c96ab 0x1afa12ec4230789 0x2d5e00580150022) (w 0x14ba5a1c23d1685 0x6dc5a84b598aee 0x2d6e06d848096a3 0x13e2594c80d1651)))) (q (q (q (w 0x158a5aec5450a92 0x14aa5afc67b0e06 0x2bea2bdc57b03ee 0x18741a28b3f052a) (w 0x2c00886e4967f 0x133a5b0c833002a 0x10fc227494b9296 0x195c351835696c7)) (q (w 0xf140728a2c96cb 0x18744348afa96cf 0x196435983c496d3 0x2db608c842316d7) (w 0xa54145886915dd 0x24ac27c4aef8c3a 0x2dc6197836896df 0x2c0a5b9c3fd0991))) (q (q (w 0x17325bac1bf060a 0x11c4278885d0c12 0x25dc2f0853708d2 0x182615685d10c2a) (w 0x154c2a884690b99 0x174430a86090bc2 0x17042954609855a 0x14dc30a85770c16)) (q (w 0x182c2e0852896ef 0x14dc5bb8577027e 0x1a6c37f4b778c2a 0x24f618a893c96f3) (w 0x13224cdc99b06ad 0x155c2c948cd919a 0xa54145823496f7 0xa562a9860a8517)))))) (q (q (q (q (q (w 0x2df60dd81b70599 0xdc214ac54f0529 0xc1449f4b7f8336 0x155c3754b81962e) (w 0x2e1643584f89707 0x2df25c3c29d06e1 0xb6a3b9c7730646 0x132a5c4c69f10f2)) (q (w 0x17ca4ebc59313ae 0x274c1ae4b8b8bd2 0x2e3e189855d171b 0x2e362ab83151719) (w 0x14b4294827303f9 0x13c62a884f09723 0xb5c23b89251519 0x132445f845288ef))) (q (q (w 0x2c2658482ce951b 0x13225c9c2750b09 0x11241c04b959196 0x2e662bf860c972f) (w 0x177237cc6f90d45 0x19c12e4b9b8c2a 0x2e7605b845284bb 0xd6a5cfc3b90231)) (q (w 0x157c27c4b499692 0xcdc16d4ba18712 0x18c1d34ba381ca 0x133a1d3c3c5077a) (w 0x78c16c4b7396e6 0x79416e4ba5866a 0x19fc31889d1174f 0xfec2884ba98d02)))) (q (q (q (w 0x15d457143ff87fe 0x78413d821a95c7 0x1c1c2ba4bab80be 0x7ac1a582ea8e0f) (w 0xddc1ba83bc975b 0x2ec60f582ea975f 0x7125d9c6550229 0x3945094bb58482)) (q (w 0xe4405d84589427 0x2ee615b852a976f 0xc442fa4bbb8a52 0x2efe20683b0977b) (w 0x11e44c14bc18a36 0x51223cc05b0816 0x12242f04bc38146 0x78406d82f0978b))) (q (q (w 0x2f2606782ce978f 0x22a5e5c6170bc1 0x29ba029c41300a6 0x104e30f88690642) (w 0x1f2a537c44b0b99 0x24ec22b4bcd956e 0x109435887c49277 0x2f3e2ab8b4e8d63)) (q (w 0x2a662d585b11531 0x1bbc487872b1261 0x23fa498c4f90de2 0x2a642fc84f90b5a) (w 0x2f462bb8aee91ff 0x2b225e9c5550a0d 0x173c5e54ac9809e 0x3043ba4bd58916))))) (q (q (q (q (w 0x2f6630c85e097af 0x11825edc39d1299 0x4c25eec6db10ea 0x2f3a5efc2ef009e) (w 0x16b42304bcf8622 0x155c5b785fa97c3 0x2f742644be38622 0x2f962118a2a97bb)) (q (w 0x26425f3c10308f9 0x22f44ba83190b5a 0x4d25f4c4c90dba 0x21d44314beb80de) (w 0x2fbe43a885497db 0x16125f8c6150bc9 0x278a5f9c40d0a36 0xec25fac281084e))) (q (q (w 0x112423f847d0816 0x15c41cd851097ef 0x2bfc434836a97f3 0x2ff6255886297f7) (w 0x2ffe097804d0269 0xe7442a8b1d0a21 0x30065698508963b 0x21524bdc97b0bf5)) (q (w 0x2152601c38b155a 0x62c51f4a87950e 0x31c06686ba980b 0x14a409f852a980f) (w 0x28860c08a209813 0x302e30a853b0bbd 0x1bec2fb85ab0a29 0x215436886d31102)))) (q (q (q (w 0x26d2606c39d087a 0x2412607c53309de 0x7ec4bf490584ea 0xab4579885c92ff) (w 0x3046208858495e7 0x14c085804d0121 0x1612029c4710352 0xe2c58641a98a3a)) (q (w 0x160c57b8ac08a3b 0x1640ff4af783ee 0x183c23882ec961b 0x13bc6044c13868a) (w 0x14cc2ef4c158a66 0x306624685e4982f 0x306e23288b70a21 0x30760cd829306e1))) (q (q (w 0x1af2599c4ed1665 0x22dc28a4c1f8cda 0x183c48289989843 0x2402611c6c50c22) (w 0x183a480c4ed0716 0x19c5684c258c32 0x2fb65f68652984f 0x30a64e5833f11e9)) (q (w 0x218a615ca9d08a9 0x2ac4f54c2d8946 0x114c4d488fe985f 0x30ce06986c69863) (w 0x30d6252844317b9 0x156c4c688830bf5 0x2d0e5a1835c9107 0x78c4a84c378626))))))))) (q (q (q (q (q (q (q (q (w 0x254616f82db1642 0xb62247c48f08a5 0x118a16cc1b10366 0x22f459e4c3981da) (w 0x30f615382c09877 0x2c5261fc62509c5 0x2c4408a4b15830e 0x310605b81871623)) (q (w 0x11f4051810f0211 0x30fa621c499092e 0x1cc4a04c3f834a 0x5d4084877d188b) (w 0x311e051816d06e6 0x133a624c0a30211 0xa5c3a04c4b830e 0x313602f80670436))) (q (q (w 0x2792627c5390761 0x20544138819188e 0x178c30b86150b9e 0x11f423d8c4f0bca) (w 0x12641e983770912 0x1d7a623c7c3092e 0x452621cc471886 0x3940bd8c518cba)) (q (w 0xefc3ec86b7017a 0xddc30c8c4d12ee 0x22fc59e46b786ea 0x108435b87ff160e) (w 0xec409f8b77104e 0x125c1e987ed189e 0x2054623875f0f86 0x120a35bcc43090a)))) (q (q (q (w 0x126462386b71892 0x30ec3684499892e 0x30ee05a81148d6f 0xd6a621c1910229) (w 0x2dc5004c47866e 0x314e2a087c2989b 0xef42108c55904e 0x315e359837506ee)) (q (w 0x227262cc6c91679 0xddc59e86c310ea 0x316e408889d86f2 0x30e224cc7ed0932) (w 0x30fa62ec37906ee 0x23ec1604c3f8916 0x317e0ba8bdc91f7 0x227a630c0f70956))) (q (q (w 0x30e44084c6390ea 0xdd41bb827098cb 0x31a60e882ca98cf 0x31ae00a800b06e5) (w 0x113a55acab50581 0x17c1e04c6d917a 0x31c606082c098df 0xb6a639c1970281)) (q (w 0x51263ac0e5065e 0x10ac2734c7785fa 0x31ee34786f298f3 0x11fa447c88f0229) (w 0x4ba63ec47d0816 0x56a63fc48b034a 0x1a141604c8182da 0x30455a4c838e2e))))) (q (q (q (q (w 0x209a55ac37506f2 0x321e30a8c85931a 0x186464381910ffd 0x179c1538716990f) (w 0x321c4bb860b0fb2 0x1b2445e86dd18ae 0x103459e875f0d86 0x12fc23e84830912)) (q (w 0x2c2262bc37b06f2 0x12240844b098ba2 0x20543f68c570146 0xc0417e86129913) (w 0x10340518499028a 0x315c644887308f2 0xd5a62bc8150fda 0x6041888b899712))) (q (q (w 0x1f643ff82a7066e 0xbe417e82cf184a 0x4240a08145019a 0x12643f680db08ea) (w 0x172c2de85c3102a 0x1e8462b84490702 0x1b243598bae8283 0x18544138b3d0842)) (q (w 0x11d625f840d1116 0x1b746438c770c1d 0x122459e875f117a 0x170c25f84750902) (w 0x126462b81410892 0x26320a0c811102a 0x18543ff88270302 0xc0417e860f184a)))) (q (q (q (w 0x5ec5bb8c8488eb 0x120c244875f0762 0x5145e180a908fa 0x22f436e881108ea) (w 0x4ba054c815167a 0x5b40bd875f0912 0x5145e184c9013e 0x11d659e88bd0dba)) (q (w 0x16643d0cb35104d 0x18342f283690b9e 0x2ebe2448619178a 0x2ebc3af817b0991) (w 0xc0417e8a650ffe 0x1b24377847505f2 0x205459e88bd0dba 0x2a640880a90946))) (q (q (w 0x2a217cc5d1059d 0x302a054c4990282 0x15bc28841418b9e 0x1fb444e80a888eb) (w 0xc0417e860e8153 0x27c0cc812e8603 0x122c0a281431786 0x316a04fc6170602)) (q (w 0xf0204fc09f0972 0x18942f241438d66 0x25bc44b43018916 0xddc25c8811066e) (w 0x1f0a44ec4a306f2 0x314c2f2496f8a72 0x126404f87ec975f 0x1adc61c409f8152)))))) (q (q (q (q (q (w 0xde41bb84851022 0x2f0e29b85dc8933 0x17724b7c96f1039 0x3b42334c538a66) (w 0xddc2428c6488cf 0xddc2334c5786f2 0x3124572446786f2 0x20444568c5c9893)) (q (w 0x17742de80bd1892 0x1d7c3f6837506f2 0x31260548617013e 0x204462e80bd1159) (w 0x31961ba8379090a 0x20742bb85330f41 0xcbc306856f0a22 0x16dc37d82db0bce))) (q (q (w 0x1b44369869b10d6 0xdec1bc83770dae 0xde41bb80ed1872 0x14442f38aae8f43) (w 0xde41bb891b0e2e 0x14fc3e14aaf86f6 0x2abc3748b3518ef 0xa9c3d088110972)) (q (w 0x1fb43af86170fb2 0x14e42a08827103a 0x1f646328c490f86 0x2a404f875f0fda) (w 0x2cd42928c568f43 0x1f0c2a088271796 0x185c4bb84f30ba2 0x312630b89768a4b)))) (q (q (q (w 0x1c944084c5798ee 0x149462b881898cb 0x2a404f875f0f42 0x16c23e409f8fda) (w 0x243c59e40a988f6 0x14964138b350de2 0x1e863e1853f0a82 0x177a62bc3ab0901)) (q (w 0x2cf445e86dd190e 0x1f641538aae990b 0x1b0c64285d10bae 0x122440a875f167a) (w 0x18643ff4c87890a 0x1b3434788710622 0xdd41bc80bd08aa 0x2a42de85e29913))) (q (q (w 0x199c34c4c87990e 0x3945d1833702d2 0xa9c44e88150322 0x321440a41698946) (w 0x1f642e885e3090a 0x53406c416982d2 0x18ec03681310266 0x5a43af81010912)) (q (w 0x1400681370f86 0x14423f4137990e 0x31cc2f181330b7a 0x53600681010912) (w 0x178c2e88c890fb1 0x17c427c41698bca 0x206443882a70e2e 0x173c34786ef0fb2))))) (q (q (q (q (w 0x1b3436186c90ba2 0x121440a8b3d190a 0x1ffc0a6875f02d2 0xdec1ba8379026e) (w 0x27c3f68c87092e 0x7d43e141378f42 0x7d4296414d8a5a 0x121431085dc82d3)) (q (w 0x1f0c0fa8b58892f 0x2b4c3ec4667875a 0x13f405580bd037e 0x1abc45e886b08aa) (w 0xde4244875f18ce 0x206640c837b06ea 0x2a402c85ff0a5d 0x209c40c85dd08fe))) (q (q (w 0x16ec1d688150cce 0x178a333c4ef0b8e 0x199e2dd8667090a 0x53240cc3950a11) (w 0x4dc40e83ad0cce 0x11fa04fc09f0f42 0x21b42c6413780b2 0x15dc292414d89f2)) (q (w 0x14962dd85cf1776 0xddc1de89e71669 0x14ec2f2466786ea 0x21b603381188f43) (w 0x183a639c4170779 0x316a5c9c60b1726 0x169a04fc7ed013e 0x15bc3a088270536)))) (q (q (q (w 0x144420b84230842 0xdec1ba8377077a 0x1d062e180a886f7 0x316e19b817906ad) (w 0x446354c85860a 0x854137836e98d7 0x20864108c6a990f 0x15aa62bc10118ad)) (q (w 0x13bc2844c6b84aa 0x12cc25b88209913 0x2ad618c8ab49917 0x323e24f8c8d8efa) (w 0x2f2a648c61709c1 0xa9c55a4c938ba2 0x1df464987d9156b 0x117a648cc91093e))) (q (q (w 0x174439288110d6e 0x134c3be8ab50fb2 0x128c1bc8377093e 0x22743ff4ab59922) (w 0x1f6430b84e9034a 0x22766488ab51926 0x2044233c6b708cd 0x13843f684a30972)) (q (w 0x1d7c1538617191e 0x1d7a55ac7ed113a 0x1744632889d08ce 0x55a233c6170946) (w 0x31746324157810a 0x2dc22b86c310ea 0x185c270849f0efa 0x2ad43ec85d108ce))))))) (q (q (q (q (q (q (w 0xdd41bc889d0ebe 0x262440844678fda 0xddc55784a31916 0x1f64153896f10ea) (w 0x119c3f685e10ba2 0x227624e8c8c88cf 0x2cd2233c4670bc9 0x119c3748bcb0b9e)) (q (w 0xa04212859088cf 0x119c5d7882692df 0xa9c44e44678c2e 0x16e42de87d90936) (w 0x18842a085dd12ee 0x2e4a04fc09f0fda 0x17942f085390b72 0x1f0c25a809f07a6))) (q (q (w 0x126e29c85e2813f 0x182a04fc617013d 0x26262f0889d8b72 0x208420384090c2e) (w 0x179204fc467013e 0x14fc33344078a82 0x10bc41384170bca 0x185c3e18467013e)) (q (w 0x1d7c24c87ec813f 0x205204fc09f0916 0x3164359809f18ce 0x126618882be88cf) (w 0x20723f6c0db05b5 0x149448d86b306f6 0x177c59e86c30d92 0x209c30a87c30a82)))) (q (q (q (w 0x27e04f881508ce 0x1b421bdc9fd022d 0x6fc2834467970a 0x20860c583568a4b) (w 0x11ea557c4ab0991 0x7d410c4ab58762 0x2ebe0c08356967b 0x86262cc44708f9)) (q (w 0x3fc5ef4c5d83e6 0x3196353835c97bf 0x2512633cc771245 0x1ade35b837906ee) (w 0x122c24488151022 0x313c3e1494598ce 0x11f423f840b00ba 0xbb42df85cb0bc6))) (q (q (w 0x122404f810305e2 0x4c421086b8989f 0x150410588270266 0x40c1ba85e30f86) (w 0x1adc4088489013e 0x2a0409f83b08d73 0x16f423e847f0816 0x27c17184890206)) (q (w 0x1ae435b8811189e 0x11f430185e085c7 0xb8c177891f0b7e 0x122404f8103189e) (w 0x2f2a171c6b71022 0xb8c40a840b8916 0xdd41bc84548d6f 0x2cd659a8c548d73))))) (q (q (q (q (w 0x30409781990ef9 0x1ae624586b90156 0xddc0cc8c6f0269 0x30422b4c4f86ea) (w 0x313a62ac37506f2 0xdcc62a877d019a 0x243c35c80ff01f6 0x122c59a86f1133e)) (q (w 0x251404f82e3102a 0x22cc35b85d10fb2 0xb8e17188150916 0xb4235bc1f305dd) (w 0xb4235cc2ad0ba6 0x25162e981d10192 0x1ae259ac4b90c15 0x2f444446b983a2))) (q (q (w 0x315644982dc989f 0x120423e83ad172d 0x237e14188de972f 0x79a0edc03b03b5) (w 0x319e288851504c6 0x18ca637c4ef1191 0x1c7a63bc0b30186 0x1db40058011002a)) (q (w 0x3b444982da9917 0x30ea646c87510f2 0xb41094c3b82de 0x3444f54c8f806e) (w 0x72c14782169923 0x14d4637421780e2 0x90612085fa98df 0x9de13b84150b09)))) (q (q (q (w 0x23dc18b8241057d 0x171454442419102 0x6bc0d98498882b 0x1a644b188628933) (w 0x1e3a64ac89701ee 0x3ec64bc67d00e6 0x233c24c4c998f2e 0x1e3a467c7930622)) (q (w 0x326e140873700ea 0x1b40398bf70cf9 0x1e3a64ec78f0a72 0x2e365c687ab0a7e) (w 0x1e3c29c8bdb0f5d 0x65439b84ab084e 0x326c02f8b8d0ee2 0x241c24c4b8d82da))) (q (q (w 0x241e31d87930622 0x241c5c68c9d0f45 0x326c055812f02da 0x64c03a8736920f) (w 0x1a3446584cf0f1e 0x1cc3cf867c971b 0x12643c9878f00da 0x108443387ab171a)) (q (w 0x1e6c0d789070bae 0x18543dc80ab0c32 0x1e4c634878e8f3f 0x1a3c1ae8499060a) (w 0x219c37387ab0d4e 0x4ac0b68421099e 0x241e30c879b035e 0x219c3c981d10f55)))))) (q (q (q (q (q (w 0x65410e87710182 0x1e3c098812b0bb6 0x241c13d82810e6e 0x6bc30a87b90f3e) (w 0x1e7e05586190f36 0x1e7e3cf86170f4d 0x238e582833711c5 0x60402681b11932)) (q (w 0x1e8c07e8c96920f 0x13430b87a7120e 0x2e3630a87b8920f 0x18643cd89071936) (w 0x1a4c47b8498920f 0x2f6e0d8833705be 0x12ac2fd858b0995 0x185c30a87a70f72))) (q (q (w 0x232c350872f06ba 0xc4434688f70d1e 0x1e5c08187a30932 0x241c09a816d17b6) (w 0x132e30c879b01b6 0x162e24c8b950d19 0x1e8c3d381810956 0x1e6c26584890916)) (q (w 0x217c3c744cb8c32 0x21e434f8357060a 0x1e5c33e833705be 0x6c4081810101fa) (w 0x1e4c06d86190f36 0xc543b842df8996 0x1a7c39b8357032a 0x2c1447188790502)))) (q (q (q (w 0x217e0b681b1066e 0x258433e81cf0f1d 0x217c3cb80ff01f6 0x1e6c16f87a3171a) (w 0x5b426587930c32 0x60421e8bdc85bf 0x1e8c3d384cb8956 0xb7c09a84890916)) (q (w 0x1e6c3cf80db120e 0x1b3a16fc0ab0c32 0x22dc23246cf887a 0x26423cfc39d15d6) (w 0x344363485f862a 0x3fc07d867d11c7 0xbfc5784907855a 0x7cc11a867d09e2))) (q (q (w 0x1ecc0d681c903e2 0x1e3a578c5d1055a 0x1b1419382cd0392 0x6b4069867d15e6) (w 0x2742e882ad0f66 0x2d965b28114972b 0x1ecc0d681c90d89 0x36c5b24bdb95e6)) (q (w 0x1dc418a81790156 0x325e579832f172a 0xba45348249191d 0x1eac43387b894d3) (w 0x6bc29f8541191f 0x25ec21087b89933 0x13c428385550b3a 0x11b424285cd0f4e))))) (q (q (q (q (w 0x1ebc06d86410f46 0x874124832b05f6 0x7cc64c85e30bbe 0x17441568a6905d6) (w 0xc540bc80ab069a 0xb401b80390d52 0x1dc404e8c970cfa 0x1e3a236c78f172a)) (q (w 0x32643c7459d8a72 0x6b436282ea94d3 0x18a25cac2ad0f66 0x7cc33e88dd09e2) (w 0x73c5ca805903d6 0xb3c0d6878f0d72 0x11b44b085d113d6 0x10844a5446d855a))) (q (q (w 0x2745ed867c972b 0xab435482cf059a 0xd0c5d84bdb8ba2 0x1e3c5ed831b192f) (w 0x1ecc0d6846d0f36 0x39c53b446d855a 0x2ac3cd8185087a 0xc6c42e82ad1272)) (q (w 0x2b8418f87710ba2 0x2f6e0d687b308da 0x120c21083971295 0x1e8c30a86030f72) (w 0x17c30b87a717b6 0x28464c85df043a 0xbd411a824d0492 0x24e43cd8771030a)))) (q (q (q (w 0x1ecc18d885d063e 0x11b42e881ad15c2 0x326410e4bdb855a 0x7c45ed867d005a) (w 0xab418f893905de 0x93412485d10636 0x6b442e82f5046a 0x1e3c3d9846d15c2)) (q (w 0x2bc60e88af0849b 0x53e04a814f0121 0xb3c1668af10f1d 0x2b84177824d0d52) (w 0x1744156846d10ba 0xe2c5c086d0849b 0x302c3d787ab10aa 0x11b621e85d10a6e))) (q (q (w 0x14cc36d8bef0f5d 0x219c21087ab098a 0x10f4255846d0f72 0x6bc4bb8bc50f46) (w 0x11b612687530ba2 0x22f45748c2f08a5 0x29943d586dd120e 0x1e8c21e84ab10ce)) (q (w 0x6bc3d981ad0912 0x9343a985d1055a 0x18543dc86190f36 0xe7428a490788da) (w 0x2f6e0da81b115e3 0x14cc3d5855709f5 0x246c5f7cbdb0f5e 0x288436e86db10d6)))))))) (q (q (q (q (q (q (q (w 0x30be21081b5035e 0x324540881708ed 0x3244240847d172e 0x2174574860313d6) (w 0xab43d981ad0206 0x11b412687530ba2 0x30bc3d141ad920e 0x1ee448385e3035a)) (q (w 0x11b430c86150f36 0x102c3d341ad8ba2 0x9343a985d1035a 0x9361c584fc835b) (w 0x239a236c51f1515 0x6bc126451f820e 0x2ac40ff4907836a 0x3fc07d867c9517))) (q (q (w 0x10cc0d18094972f 0x32462e582d0985f 0xb7264cc32f1649 0x5b42674c9b81da) (w 0x327e5ed87ae993b 0x120a16cc33705b1 0xb62290c5cd0a42 0x17445e242d98d36)) (q (w 0x328e43387aa9943 0x1504652c6150bbd 0x32a61f88394994f 0x28345834cab8062) (w 0x6c42f184890ea6 0x17440d687970366 0x13ec16c86f2941b 0x6bc29f87ab0aae)))) (q (q (q (w 0x28340d68797036a 0x15043c742d98f1e 0x1ee430a85df09f7 0x2f2a16cc5d105b2) (w 0xb643d346f3890a 0x323a16cc5d10de6 0x29a42ef4a0d8a7e 0xb643cd85d10c32)) (q (w 0x323e2e8840a85b3 0x6c46478c9b0ea5 0x1e8c0d687970366 0x167464f4cad85b2) (w 0x327e30b85de8b3b 0x32b434b86fb0b3a 0x167616c87a30ba2 0x6d40d9843d0b6d))) (q (q (w 0x21ac37d8bee8b6f 0x6d40d786930d2e 0x155c5498bda97df 0x14e43dc87ab0f5e) (w 0x6bc3c785410a7e 0xb643d18a93836a 0x32be0d78866995b 0x113c05583851801)) (q (w 0x6c464d4c0188a6 0x1d43244c9b8366 0x1ebc0c984ef0e6e 0x1d4c2108bdb099e) (w 0x177c30c879b1936 0x22f434d891b0dba 0x10f460086cd0d86 0x17440d687970f66))))) (q (q (q (q (w 0x1e9c65682d90f46 0x32bc3d581d10b3a 0xb6630c8976835b 0x12320d6c1ad0f1d) (w 0x188c2ef459d821e 0x2f6e2e88ca48f67 0x6b60d687b9195a 0xb72600c423099d)) (q (w 0x128c5244c9b81ee 0xc6c4348a94995b 0x248254acbfb15fe 0x10344c14921868a) (w 0x4aa5fdc52b15ff 0x19f2657c0ff00da 0x4ac1778073056a 0x2f9233ec1f3195e))) (q (q (w 0x18dc39b817f0956 0x101433e80db172e 0xe5c1d98983081e 0x1ee21d9ccaf08b6) (w 0x15043d58b2f0aae 0x5ec55746378a7e 0x126624c879a8cfb 0x18642ef85cf1945)) (q (w 0x15dc5dd4737835e 0x246c57587af172f 0x173c3d589a30d86 0x10f40d885df0b76) (w 0x2bac48e890697cb 0x14ec29b87ab0f5e 0x6c464d4ca38362 0x2fbc3dc4c9b8366)))) (q (q (q (w 0x2cbc2e78c0b0bbe 0xb0c15f82df0be2 0x6b43c981af0366 0x16dc349886b11ee) (w 0x292a16fcc9b0d26 0x6bc0d983190182 0x292a2dbc1ad0f26 0x6b43c981af0366)) (q (w 0x6bc6518a0c8be3 0x292e3118be4941b 0x283452587370f71 0x2a4c2ef47378f1e) (w 0x328c5f24a0d8b9e 0x28343d588670f72 0x219c5c64a0d835e 0x31ba506ca0d035e))) (q (q (w 0x303446387af072e 0x10f40d8816d0956 0x1e9c3c78a0d0f56 0xb7c3cb83110916) (w 0x6b43c987370f36 0x1ebc2558c0c9497 0x1e3c52583b318de 0x1e9c3b885f10156)) (q (w 0xc440d8848b0b6e 0x1cdc3cd81ad0f26 0xb7c3cb8a0d0f56 0x6c454985e28363) (w 0x6c650687ab0b9e 0x10f4346890f08a5 0x282c0d68793017a 0x6c43a981ad0f26)))))) (q (q (q (q (q (w 0x177c2dd8bba8363 0xb7e30a85370aee 0x233a1d9c537172d 0x162c3d345b7835a) (w 0xcbc30784a30972 0x16e40d887a30b6e 0x17922c5c1ad0f26 0x6c43d185b7890a)) (q (w 0x1e9c0c0858a8be3 0x329c27d86150be2 0x105c48644fb8f1e 0x15541b885a902da) (w 0x1bbc16284ff060a 0x268436686c90d1e 0x1e9c3a9838b017a 0x173c24284890f56))) (q (q (w 0xa642a085df0bca 0x1e4c0da81af0366 0x188c0d887a3035a 0x6be3c784fb0f36) (w 0x155c0d9c3110bf5 0x1ee42f185cf0f56 0x1cbc0d68793035e 0x2c1c3a941b58d1e)) (q (w 0x6d424284890f4e 0x6bc3dc81b10f46 0x1e3c31b868d1196 0x1eaa0d7c68b0dde) (w 0x18642ef85cf120e 0x1e6c34586ef0c6e 0x1e4a0d7c78f035e 0x6d60d781ad1416)))) (q (q (q (w 0x1d4c24486190bc9 0x29a40d887a3036a 0x6b43c981af0932 0x6be0398134835b) (w 0x1d7a01dc03b0729 0xfdc63541b185c6 0xb8e0068bf6836b 0x2a5224cc18b1279)) (q (w 0xa0c64344fb8c3a 0x162e0c38b0e89ff 0x14a2f8c27f171d 0xac44a2405389ae) (w 0x1a2e1a58af68c6f 0x2c72029c12100a5 0x1cde37b86d10b72 0x16e42c084bb0c15))) (q (q (w 0x1d7e0e182c28ea7 0x10f41c58a5f089d 0x1e3e0768a708ee3 0x31523c9ca7f15d5) (w 0x118a3cbc87910ea 0x1e6e1ce844501c2 0x13f23d1c5410bbd 0x452161c2c318f6)) (q (w 0x3443a147a797da 0x1ebe07686408f57 0x18e62d785b50c71 0x1ee6210855712f5) (w 0x13b4467c39d0a21 0x24f64228b56920f 0x8620f3c04303cd 0x3624a2c06d03e2))))) (q (q (q (q (w 0x118a06cc00d000a 0x156427c4a0b873a 0xb722acc5b10712 0x312155c0f30556) (w 0x193e0d686270c9e 0x4ba506c0d117d5 0x1e7a525c0fd0192 0x160c297479f81b6)) (q (w 0x17f62fe85cc94d3 0x29fe21084230e9d 0x1ce24afc95f1555 0x1d34008800b002a) (w 0x131445888629527 0x3cc07c864e952b 0x127c2724af781da 0x98c2c8442f885e))) (q (q (w 0xc4c2fb425984b2 0x1340288480961f 0x2d5e0bc8118965f 0x6b43134b8d81ce) (w 0xe0d680028c4f 0x18ca0acc1ad02b1 0x6b44d84633835a 0x18c60d686309363)) (q (w 0x1a0a340c1ad0d01 0x6b433f4683835a 0x18ae0d6862a8cff 0x2392110c1ad0441) (w 0x6b44e848e5835a 0x2e3e0d68ba893a3 0x31da4a8c1ad12a1 0x105c2d441ad835a)))) (q (q (q (w 0x14e429f8840972f 0x18c433b81e89753 0x2fae318868097cb 0x21325f6c66b038d) (w 0x2fbe2a08539158e 0x262a5fbc88705dd 0x1d41094c0b817a 0x31560d683c6981b)) (q (w 0x4f2313c6270c85 0x18c44d886810cbe 0x190e03a8132827b 0x10842c8465f832a) (w 0x31de29f892298d7 0x1c8263dc0ed0f4d 0x20f400a800b0022 0x326e31983c6990f))) (q (q (w 0x328e20c83990779 0x2a62539ca7514e5 0x1a3c38b82c509ea 0x32be22b86cd0d86) (w 0x11f21b6c19b06d9 0x2392658c449020a 0xbc10a4cb38abe 0x16bc522402f8436)) (q (w 0x94c0ad4cb58a4e 0x6e44ea425584aa 0x2a1427c49d58a5e 0x404597812c950b) (w 0x172c08182ec825b 0xb04013850c965f 0x75c283450d857e 0x5e407387a683af))))))) (q (q (q (q (q (q (w 0x7d41d6852c8f4f 0x193e04c864e996f 0x32e625484a50d79 0xbc43db81eb12e5) (w 0x32ee362861292e7 0xcdc16d88d910a5 0x23661878c7090a7 0x2c465ec3871935)) (q (w 0x1f4265fc44f017e 0xd9c4bb8cc18a72 0xa9c07682da9987 0x33141a287fa998b) (w 0x331e19786cd0d36 0xe141c58c0f1089 0x322c05e8cc708aa 0xf641ea83cf0916))) (q (q (w 0x3022663c43d0a9a 0x33262a8854f1982 0x20f42428cc71065 0x330e66187e71992) (w 0xd9c6618cc10bc9 0x214414c87d09983 0x331e14b87d09987 0xf3c281803b0a09)) (q (w 0x260a01dc5510a9a 0x141c422405180a2 0x332e298852a9993 0x1b52666c0cf0ed9) (w 0x130414a4ccf81ee 0x122c668c3d907aa 0x2f62669c48906ce 0x4d2669ccd30ba2)))) (q (q (q (w 0x1f4266ac133013a 0x190442542118422 0xf6c08088331982 0x4d466a80db0156) (w 0x17941b282110266 0x5c4331421186ce 0xa5c6228a930f16 0xf3c08188330fa2)) (q (w 0x330442583d907aa 0x8443888cd30fce 0x155c498417186ca 0xe2c27689318632) (w 0xf541e7853f127a 0x2ac01b821907b2 0x1cc428878b026a 0x8041b28299188a))) (q (q (w 0x1f9c1088005045e 0x3304425817119a6 0x122466841718fa2 0xd9c0b882118916) (w 0x5dc663874c82e3 0xb643f3836590fe 0xd143fd80e5065e 0xf541ec81711916)) (q (w 0xcbc1b24cc7879e 0xf640b88c8b01ca 0x13e21b2c3cf07aa 0x19c1c581131536) (w 0x2a4c16581770156 0x1f9c3e88297041a 0x212c276835f06ca 0xd143fd80e51982))))) (q (q (q (q (w 0xf541ec81711916 0x330c2ab8cc7079e 0xd9c29f85de82e3 0x1f440b888450b9e) (w 0x8362ae88e482e3 0xbb21b2c6190c19 0xbaa1b3c2eb161a 0xf3e156885d161a)) (q (w 0x5c42a9854f06c9 0x2a4e1ce83bc82e3 0x140a3cbc0ed0f2d 0x11820edc50503b6) (w 0x164548450381e6 0x2a6e08181329523 0x15341c2838b1991 0x330621e89a2961b))) (q (q (w 0x5c4661c1811019 0x2dee3878b7a998f 0x8bc42288d50a09 0x23562a8854d0466) (w 0x20a62a8854f1051 0xd52664cccd0f15 0x14e45dd4ccd8622 0x334e3e885510a9e)) (q (w 0x214248fc91f08f9 0xab41754cd7925e 0x21142e988d499b3 0x153c2a98b3491ab) (w 0x336e2518a64966b 0xc441aa86a51196 0x183430587e7065e 0x9ec2a7855312ee)))) (q (q (q (w 0x278a66ec171101a 0x1f9c46a85570842 0x203413d89bf0322 0x5c466e861510a2) (w 0x1f9c58588d499bf 0x1b74353835d0622 0x203413d84cf0dce 0x6fc210818102e2)) (q (w 0x337c3b680750432 0x337430a88510546 0x5c4406822f0452 0x1db405e87a69617) (w 0x128c41985e50916 0x25dc3058b350fce 0x154c585883d0c2e 0x1e9e0b8880d0a9e))) (q (q (w 0xb3416880cf0655 0x337611982291617 0x239266fc5bf05d5 0x40c2604ce18626) (w 0x2a1a671c3d907aa 0x1e9c3e84a87873a 0x33960c8835a8f4f 0x1b82664c18b1991)) (q (w 0x108466384cd16f6 0x211430588510946 0x154c3e8853f0a82 0x2dee3d3827b0a9e) (w 0x278c29f85571089 0xa7c428827b0842 0x8a43d38b7b0b3e 0x184a14fc22f02e2)))))) (q (q (q (q (q (w 0x330c14f459f99c6 0x185c41e429f82e2 0x218a5bdc29f13c7 0x16244834cc781ce) (w 0x1acc37d84f908d6 0x117c36886d310d6 0x13b41ce838b087a 0x14fc2a0884510a2)) (q (w 0x128c3e88cd31096 0x2dec59a88330c16 0x153c2a9829f107a 0x40c100429f8f4e) (w 0x7fa3d3c1331522 0x4da5bdc04f040e 0x246c543413780ba 0x80c2824a8790ea))) (q (q (w 0xa7c2a8854d0412 0x339e46a87d099c7 0xcaa674c57311c9 0x173405083db01a6) (w 0x8041568b0312c2 0x8cc11785530452 0x80c66981710aa2 0x2782114c29f0ba2)) (q (w 0x9ec66e876d01ca 0x17441018171101a 0xa7c11481f10ff6 0xb1e16383050156) (w 0xb1c1edc1911991 0x3122163c171101a 0x236a4f0c29f0412 0x7c43fd81e104f6)))) (q (q (q (w 0x5c440683db0452 0xb1c2e882cd054a 0xa7c10189e1107a 0x1fec0b8880d066e) (w 0xb1e14f822903e2 0x1a8430a888119ad 0x203413d819106ba 0x278441e88d502e2)) (q (w 0xb1c4bb82cb060a 0xf6e14f82090406 0x5b45758c650dfd 0x1db4244812b1066) (w 0xb2c18285e307b6 0x23541148059058e 0x5c4406827b0ba2 0x334c5bd81e11096))) (q (q (w 0xa7c1018209045e 0x203413d8a368453 0x21e451d42c782e2 0x1f9c14f81e10d3e) (w 0xf6e0b8880d0452 0x2a442eb848914dd 0xae41ed82c702da 0x154c16b8201001a)) (q (w 0x15441ec8233045e 0x8a43f3829f19a6 0x267c13888508467 0x2bac3a686fd0536) (w 0x21140c9838b073a 0x175c2458ce3107a 0x334c4258171101a 0x1902138c29f03c2))))) (q (q (q (q (w 0x4cc05582b981b6 0x212c4198271026a 0xa7c1178cd316f6 0x12243d3427182da) (w 0x334c5bd816d04e2 0x11f2117c29f045e 0x178c2de8a1d0c06 0x824138c1030912)) (q (w 0xb1e11987fb053e 0xcbc1ac86f915d5 0x784425827b143a 0x334c1638833045e) (w 0x178c1888c77108a 0x8cc3fd829f0412 0x5c440682290fce 0xba4459859e87b3))) (q (q (w 0x8242a7855307b2 0x8ce11987fb053e 0x115427e82bd06b9 0x1bdc35388bd10d6) (w 0xe2c57584ed0dfe 0x8cc2eb8ce3108a 0x8bc1638833087a 0x212c0b8880d04f6)) (q (w 0x1f9c14f81e119a6 0x2c6c42a422f8452 0x2c3422786c310ea 0x17942448833087a) (w 0x212c2a78553045e 0xa7c101820919a6 0x80c4df876c8407 0x8a43f38171101a)))) (q (q (q (w 0x8442f241718fa2 0x21e463a83688407 0x2f44d9898f060a 0x173c15388450aae) (w 0x21444bb85df0fce 0x15342a781710b46 0x1f9a108c2030eda 0x177c2e88229937e)) (q (w 0x84440682030eda 0x177c2a78a048407 0x2f8a108c2030ff6 0x212c117c4ed0716) (w 0x84440687d11052 0x173c42289770fce 0x153c0b885a310a2 0x80c3fd85df0a9a))) (q (w 0x80e21088a282e3 0x25aa108c61902e1 0x8ce23585570716 0xec210839d108a) (w 0x212c2e88a391066 0x21442a8854f1812 0x14fc1710c2a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(23,1044931881915957381),(29,134156191072485),(36,1612345298024325127),(40,117661570228361),(41,37056632180424777868648959363538632844),(61,756695457309204614),(77,126033542186047456325828627),(79,1491011),(84,999917878962176135),(108,98966516703367),(134,117659959222405),(150,67103352950413652806238343),(155,972895731106242695),(158,214020291254243630300654520572190951057104303491694596),(159,127006949040225),(160,1974501),(161,233650919079944),(166,34156213174253781957345348),(167,62870636581021727692275848),(171,66498484090639526938230929),(172,32039596730626465721270276),(180,8560329705973257412743),(181,1153027620096893104),(184,17181794536),(212,8855513643798456811687),(214,1842008535035191302),(215,7969754636150751002757),(216,548888),(217,208914457567285),(218,16108069005),(226,1315079681447600132),(227,1315106069726666756),(235,8707908163811694452869),(237,604186074354943536044875022504),(238,9003038032051945513128),(239,1026919682631049348),(243,1324087980348203017),(244,1324114368627269638),(254,819750800968704134),(255,1035923583082487942),(256,1035927981531652230),(257,549501284329029729),(258,140753059455129),(262,2292182188181057955849465059819566),(264,15772483777),(267,8560068465856640852101),(272,1769972931565568044),(276,129204696391705),(279,508963389520224309),(281,62129185620038),(288,229251731570733),(294,195719848542244),(298,8744747577974843482260),(300,1657386790648406055),(302,1477234008655077393),(312,1157552662012944537),(315,131957436235919),(325,8892384591956164354210),(329,8633945523490613641361),(330,17181794526),(335,1058473467928846433),(341,1396163716931960851),(347,15503777959),(348,83020040822804),(353,30528992813381748808515604),(357,103366241058964),(362,725141669192409158),(364,15570837685),(367,1974503),(369,1035946675980648595),(380,103366241173652),(384,127558449897625),(397,8633945525140149616802),(399,8633927506343123763357),(404,864795044384964763),(434,137454926962878),(435,8486358058452854882472),(438,77378373754336014173970577),(441,80273342496835),(445,1535741218305245192),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(458,13691822212),(467,812187196989031197201966596121),(471,67076048257044),(472,126457663250566),(473,16175128802),(483,15053020595190753755202),(485,923326993851793540),(487,8486358058453056209064),(488,932334193106534532),(491,986377388634980484),(502,9445818464106941358256),(511,1612345298024800335),(515,140753663361193),(517,16376406169),(521,579423947584214791041257308308),(522,9445863475360914858144),(532,77380144799408473029337248),(535,77380144799411770892746909),(549,119861130453138),(552,29319919505397767492337684),(563,1544794052594778180),(566,576945348234292206312541716633),(570,1612420065151172678),(571,69521167678161807717236870),(572,14966907031),(583,186923352809492),(587,1099010815800647895),(588,549492485215731741),(589,134155922505897),(611,128105990357056),(613,53332152950806),(632,15436906723),(637,8892384591955828687008),(639,77379812613877415105822880),(641,12617996332616565317651),(643,1062977070777794724),(646,6247229765882061438279230744051718),(654,186923754954777),(655,968374537145360519),(656,5071206587893929989214439466221718),(658,1062977070777794597),(659,67076048199709),(684,1603343596529541197),(689,13429734148748914294828),(693,131957301805228),(694,633898146676450631113330000044),(698,1648379043718479918),(701,8892375605650314944687),(706,1080995317645164718),(709,436893148883689497),(718,123159866687513),(720,9445818464107210014801),(731,140753059455191),(759,1130509071734243476),(760,62126769414176),(766,9482725463602595774642),(772,8892357586853020754101),(787,1193490186344906756),(788,9224471039420614762643),(789,1751958533056086060),(790,117658684162199),(791,633896029395861152452834492561),(792,1823994134176776196),(793,1842008532686258180),(794,9924825742699498405954),(795,1031423831812808851),(796,4026949652),(797,15571026101),(798,22885007420),(799,1445717610041311280),(800,56630687481876),(801,7969754636150751019153),(803,3252489),(804,77682118017914992174899336),(806,14499618272979467206722),(807,163423802254450953630540414980),(808,3252501),(811,3449113),(813,3514649),(814,3547417),(815,7969754634501483577489),(816,3416349),(817,463918593932001309),(818,3547421),(819,125351909523523),(820,3547423),(822,3252517),(824,3350821),(826,3252519),(828,3350823),(829,14942340130748496445506),(830,193520556761113),(831,1783483730447679532),(832,1819512527466643500),(833,1842030525603495980),(835,229252201357332),(836,186922815430681),(837,1153048511153365167),(839,3547445),(840,77379886400860856299815057),(842,3449143),(845,3547447),(846,80273342496875),(851,3547457),(852,103366375415941),(856,4169419061608480645128),(857,3481929),(858,1481740908830965798),(859,1040432131183288470),(860,1031424932129874068),(861,92368775725188),(862,14610298737421724516418),(863,1026900988382969956),(864,864771401797632064),(866,1053947328447479970),(867,1031423832416747653),(869,9445858993754741653703),(871,463926292795129878),(874,255041945254946268964603609110),(876,1080944183911415920),(881,1400652473018236948),(882,963850593599782998),(885,229255422976068),(886,3449189),(887,3481957),(889,16376406231),(890,3800484190579985793032),(893,3481959),(899,1765472634030112814),(903,3481969),(904,972865490711134341),(907,1860053722890649650),(908,819735405523927094),(909,1035908187637710950),(910,118209782243481),(911,684627416702812184),(912,1008886589873487968),(914,140753864761559),(915,810728206269186100),(920,3025572288807624163336),(923,125737731076325713591853138),(924,657604719426961424),(928,1130525566757953671),(929,7084373967159050666048),(937,1153056210285240527),(943,11363649242107861958661),(944,1396163717603188786),(952,55531176329224),(953,1098984424098521116),(959,604172774362930656729084690580),(967,423386197419827220),(969,1535784104560877606),(971,15237433991081509568537),(973,1540287703248216083),(975,5571380636553549897766),(976,140753663467736),(977,140753864892585),(981,58035191665068833410031680),(983,463918594066161684),(985,134156593725633),(987,8633900483095957880982),(988,508962289740120096),(994,1657386792057839633),(1005,1035926876180766772),(1014,1396198901773951026),(1015,1396163717603188789),(1024,9002835366219214913669),(1033,98966516015165),(1035,63777589254200074196631684),(1036,73753035317191154062360708),(1037,3210012724991399206932),(1039,3210026235790281318420),(1040,11806353092076257116189),(1041,824251101054427268),(1042,6752319063033396625460),(1065,2398346975799809384470),(1066,1540287703718486098),(1067,12618036870511105556559),(1068,2892057),(1069,3579091717803831664662),(1070,104465887043734),(1071,4501442454830394376221),(1072,846776247090651269),(1073,188022797295638),(1074,208930027176004),(1075,7584129060),(1076,1053948428495978658),(1077,3416421),(1078,1261025489527685137),(1079,1540284404713701401),(1080,1387141674270367769),(1081,972895731106570438),(1082,3383639),(1083,188570942341128),(1084,3383607),(1085,2547993),(1086,18740379584583234373206036),(1087,2287643992258695602198),(1088,3416445),(1089,508960089374687264),(1090,549498534677430304),(1091,1071984270166614182),(1092,10330568524683647590420),(1093,140753462083795),(1094,66498963579883003948712076),(1095,1544752266052026388),(1096,1265563178176757782),(1097,1540282755446104086),(1098,1396149973036736534),(1099,1396163717401862197),(1100,22817726484),(1101,19647332212727234408218646),(1102,140753931976926),(1103,188022327394359),(1104,3121521),(1105,549501284329029712),(1106,11363464594523139842073),(1107,11363568183911840456729),(1108,1612349146651205702),(1109,2810197),(1110,188571747647508),(1111,3121473),(1112,2892119),(1113,15571099864),(1114,3121461),(1115,2941271),(1116,134156593725665),(1117,1603336998251692068),(1118,3416405),(1119,2892117),(1120,1878030185027371028),(1121,228704928792608),(1122,187473242751008),(1123,3579091736498885148704),(1124,8560329705973257527465),(1125,3514721),(1126,176478126587936),(1127,1612349146651181143),(1128,3449173),(1129,24785488329527494355091468),(1131,3121511),(1132,1387144422915194909),(1134,75867068865325044331724948),(1135,8633945523490613698722),(1136,1387138925356941337),(1137,1031423832416788613),(1138,262470492037476332793191841836),(1139,824256599686299783),(1140,1098981675319402643),(1141,846776247359185044),(1142,106115154460822),(1143,104465886789779),(1144,134702456684694),(1145,1098981675453816980),(1146,1053947328648847525),(1147,3416373),(1148,18135842874288826065534996),(1149,1535760461839351828),(1150,2924885),(1151,14020011940308916338708),(1152,463926292459585556),(1153,8781695141206178586793),(1154,131403921899695),(1155,1612349146651205719),(1156,1878038432035807252),(1157,1909563628957499421),(1158,436893148883714068),(1159,3514709),(1160,6641553030194527731764),(1161,7895931627206777421888),(1162,8892375584755768656008),(1163,725165861937872960),(1164,127554691555464),(1165,3383655),(1166,2941285),(1167,8191327264456335212694),(1168,9445818439364641104032),(1169,15571132632),(1170,10939973686),(1171,2398355982999265525792),(1172,1860016886029533206),(1173,3121509),(1174,20737638460),(1175,208914793406524),(1176,34155881087806313949536276),(1177,1873559574641508400),(1178,9224471039422762541239),(1179,1441187618913443888),(1180,73751559406503730701631636),(1181,13135613063734913171476),(1182,1026940575633997924),(1183,27984953404),(1184,7969714102104837128325),(1185,2531609),(1186,8560113501852780404871),(1187,3449161),(1188,436893149018226720),(1189,436893149017931784),(1190,3579091732649788833800),(1191,27985395772),(1192,421967749342159460831587756568784098344964),(1193,604187283354563639420124758212),(1194,8855504636049311998088),(1195,819738700903809047),(1196,23690428476),(1197,549492486222348320),(1198,1387141674270367780),(1199,114861087454136391097090084),(1200,100617461989524),(1201,3514711),(1202,2793801),(1203,1396149973036736550),(1204,13825794191),(1206,2810167),(1207,1657386792661819409),(1208,134156593717473),(1209,70729171034457117501440150),(1210,186922480082973),(1211,17181769909),(1212,3579091724402914983968),(1213,486442091439161376),(1214,633898146528692003996467200157),(1215,1040457421293019271),(1216,125357211033664),(1217,117661570228358),(1218,1080989267109191734),(1219,140753059487960),(1220,140753462083800),(1221,19647332235247982129446932),(1222,193521630584864),(1224,549492487161872416),(1225,9445818464106941382829),(1226,1130526666739335374),(1227,633898146676450631113330262220),(1228,138000387637410),(1229,4501491978483175751712),(1230,26297162157928486757777430),(1231,3514697),(1232,22817841172),(1233,22817841234),(1234,98966515687445),(1235,17181769957),(1236,3121493),(1237,73753035317191151377661972),(1238,208930026782740),(1239,20737130516),(1240,1787965337157812228),(1241,4026966036),(1242,1062977070778040516),(1243,1603349094557589572),(1244,1153027620096827559),(1245,231461560320068),(1246,125356405727284),(1247,4362510361),(1248,125356539945014),(1249,1441249191900200992),(1250,9003056068993060806820),(1251,7084401004151520624668),(1252,22818234436),(1253,1098981675453816996),(1254,810727104274112564),(1255,9003029036947587162290),(1256,14647012062339038109700),(1257,21542830140),(1258,589330189420618157237992784041),(1259,34156139337734041719144480),(1260,228703787860036),(1261,117657945956485),(1262,436893148883714056),(1263,105565197238297),(1265,17248903264),(1266,508962289740202016),(1267,2924873),(1268,1130534910794539170),(1269,1098977826827509908),(1270,1387137825643986969),(1271,2695449),(1272,369333656914919432),(1273,27984953364),(1274,92368640614409),(1275,154487893917728),(1276,3579028655863706583048),(1277,864776896871931929),(1278,2793753),(1279,2810165),(1280,3210048751038095368212),(1281,59380406566972),(1282,1153056210754740407),(1283,369312763308326932),(1284,18858262548),(1285,1540287703248683030),(1286,7969808679346279424133),(1287,1099005867461361816),(1288,19647332181193240051105812),(1289,1396151622304055321),(1290,391830761445179412),(1291,436896998114246688),(1292,62129185636412),(1293,27985395820),(1294,134702926586006),(1295,10330415389651463372805),(1296,1585320400987488321),(1297,235299515310100),(1298,194067829268500),(1299,1873550775662641207),(1300,228706002673696),(1301,29319919505397767626555414),(1302,1481701871268839432),(1303,176478126473248),(1304,85772108734599),(1305,4169419069305263521812),(1306,96718234826099057001496593),(1310,633897844481704544924962390160),(1311,3579060207451256389661),(1312,140753059373209),(1313,972861642084778017),(1314,3557179421),(1315,963854442091814998),(1316,193521630584926),(1317,7969961813278951940243),(1318,549492487161815069),(1319,208915397484645),(1320,119308287156310),(1321,1711434936193818669),(1322,188572754493520),(1323,864776894657568821),(1324,436896998114246721),(1325,187474920702012),(1326,436900846740570182),(1327,187472101801992),(1328,1103473178237648948),(1329,134155519844545),(1330,193520556818497),(1331,123709488111797),(1332,1044962120431952038),(1333,8302007728900404797638),(1334,1013430327178879174),(1336,51682885156884),(1337,633896030576466281221154160797),(1338,8633945525139679756445),(1339,3025410157021814226952),(1340,12544812896396155289620),(1341,33249260460539738727956502),(1342,24181099080591836279111688),(1343,131951059804241),(1344,109413689344135),(1345,103366240018453),(1346,3984951637364395507720),(1347,1860043277261791270),(1348,9445602261084633686176),(1349,42540367044456616580621494082619105414),(1350,436900846404632596),(1351,1612380483202375778),(1352,972869339471618183),(1353,1477237308465479748),(1354,436900846740570134),(1355,633896029395829624506663829661),(1356,486443190145482772),(1357,7969961814378463568008),(1358,1535786853340037188),(1359,1535784104359411750),(1360,12544812889799085424660),(1361,12544812889799420968980),(1362,1153027619291521184),(1363,77380144799408472357863581),(1364,77379554476576516559077533),(1365,1711434936194211900),(1366,23019012164),(1367,193520556761120),(1368,77380476876838841680847026),(1369,13134568224771730079753),(1370,69521425955105635693084806),(1371,15504023768),(1372,140753663484120),(1373,132506655138008),(1374,1044962122310148135),(1375,633896029395852146353091379345),(1376,106115154460838),(1377,8302003195060381991048),(1378,126458199326803),(1379,1080981565830127687),(1380,1044962122310688903),(1381,549501284194582576),(1382,140753462124734),(1383,124807187701924),(1384,1477242804748034056),(1385,124806717800596),(1386,1153058956312453295),(1387,56630687752212),(1388,1013428677844189334),(1389,1153027618216861757),(1390,1040432131183132807),(1391,1080963973643952151),(1392,100617462079638),(1393,906280311750288469340425928742),(1394,1013428677844287638),(1395,19647258416744840498020384),(1396,8633900484745225322646),(1397,1612345298226176038),(1398,106115154485398),(1399,8892402628895131967650),(1400,1612345298024849446),(1401,104465887043719),(1402,103915929854108),(1403,215421516141055859897210675204),(1404,1071984270167023814),(1405,9445818455308029493410),(1406,11438134369258574372886),(1407,131406002446470),(1408,1035927976699158551),(1409,103366375415972),(1410,1396163717603188774),(1411,1585329197751476249),(1412,103366241173637),(1413,604172774473611121171744719001),(1415,208915397091373),(1416,306262368525139988),(1417,306262368525123592),(1418,436886549196644360),(1419,1878104410854039620),(1420,193520556793888),(1422,886468440731768249899769585746),(1423,1396149973036482579),(1424,1396149973036507155),(1425,153933775577107),(1426,279253415614423060),(1427,887303695062114436),(1428,981897982156210240),(1429,62870636594536924620849285),(1430,1657454962584436816),(1431,968389931113570457),(1432,1396149973036711961),(1433,1603343596663906372),(1434,140753260781783),(1435,25502244924),(1436,3113067),(1437,25501859899),(1438,8560329674634894049415),(1439,8892330548760434614434),(1440,1396146124343336982),(1441,14020966683638172590112),(1442,27985223757),(1443,25501900859),(1444,886461785994385625646570528800),(1445,9445818460808339390640),(1446,1603340847884836932),(1447,14021128836867009577020),(1448,108312969494662),(1449,15237560100670256332850),(1450,175926223003680),(1451,1261043631469543432),(1452,1085495069048881318),(1453,999917878962077719),(1454,195720251220036),(1455,2271899778577775274351287710793772),(1456,981902380337037398),(1457,22817759300),(1458,19647332235236435579551764),(1459,2951785326806906904584),(1460,8892384607899552678050),(1461,154486752968712),(1462,29318960026977715433381896),(1463,1715930838434857028),(1464,1153027620096835647),(1465,193520556695584),(1466,100617461145637),(1467,132506655113313),(1468,2941239),(1470,134153036538019),(1471,9445602263833278390417),(1472,229260321923140),(1473,229255758520388),(1474,1878060425020194884),(1475,9445818439364976574609),(1476,19647332235249081641074710),(1477,25502253147),(1478,1261055728781828104),(1479,3456759802610970293228846808983953707041439748),(1480,70126220951332925597876358),(1481,9445858997602965242062),(1482,508960088904695816),(1483,9445818463007429492817),(1484,1153058959735111855),(1485,134156593725656),(1486,186922479886361),(1487,10330541511881976389654),(1488,195719848542285),(1489,1396151622304153625),(1490,11437445232199360462895),(1491,11437445226701466550279),(1492,128104446869604),(1493,1044928025571155977),(1494,100617260753065),(1495,1441205211435089980),(1496,855784546461147305),(1497,1873515038850072596),(1498,1315111018065862660),(1499,186923754921989),(1500,1071984270166999239),(1501,130857454854370),(1502,1711434935858372661),(1503,131407076188294),(1504,131407277514886),(1505,1153055661200564440),(1506,140753864679577),(1507,104465885880343),(1508,9002857884217955819673),(1509,16376406232),(1510,127008089899108),(1511,114861087454132540591841333),(1512,8892384612847355044002),(1513,1044961020786016365),(1514,15369773209),(1515,92369446150165),(1516,16376332481),(1517,16175136949),(1518,3579091736498884837398),(1519,7969817696441138839687),(1520,1540298698834763798),(1521,4169419078101356781621),(1522,30830043577577798159613956),(1523,8191327264458147291289),(1524,436900844458475549),(1525,262463237744553761983627837444),(1526,1747451633954234372),(1527,1049456372263813191),(1528,16175136984),(1529,1080995317846433966),(1530,4169450602748790964241),(1531,8781695141205171814550),(1532,1612350795918622799),(1533,70126220951341722831732870),(1534,188022998622230),(1535,972865490711117959),(1536,193520556310545),(1537,463926293265309778),(1538,3579060207452061868061),(1539,756691059329900678),(1540,1071984270166999137),(1541,19647332235247982129446937),(1542,6494015113553259995281),(1543,129757876101316),(1544,1080995317645303982),(1545,77380476804772451549896882),(1546,130857387728993),(1547,140753864810725),(1548,1153049062989807768),(1549,33249260510085932839911446),(1550,633896029395852148002358796433),(1551,10810269458237556883522),(1552,1544791303614152742),(1553,77379886531462497788330146),(1554,137453853221054),(1555,1477242804748099601),(1556,604185468453016533304583037105),(1557,3984951637365200814100),(1558,188031454339094),(1559,72846082459332233862955144),(1560,3984951628568168202260),(1561,1031423832416821381),(1562,436899197472735254),(1563,1711543784623677472),(1564,12617964804669589348377),(1565,1261037034668236822),(1566,1387141674270367764),(1567,1013431976714576025),(1568,436886549196644374),(1569,10330613566177009647636),(1570,7969754636151019479173),(1571,1441187618577842208),(1573,1585320400517308441),(1574,3210048751038095400985),(1575,10330568524685056933913),(1576,1950076232515371028),(1577,1153055660529459416),(1578,262470492037476332792856092678),(1579,8191327264457945718919),(1580,999919528296767638),(1581,1441187618913443865),(1582,8560329682331811217544),(1583,3579091736498884812822),(1584,436896998114123805),(1585,227054990180407),(1587,108209708004949294739537926),(1588,1031427680908943508),(1589,1657386792662081584),(1590,27985068100),(1591,1040457421293019305),(1592,1387141674136125469),(1593,180333933281348),(1595,15369699497),(1596,77379554490087314904318097),(1597,3468379729263694389268),(1598,972895731106570390),(1599,1013416029299327124),(1600,8117414155483744403489),(1601,36875853429412795251048468),(1602,1441255788969910297),(1603,1008926177124515936),(1604,9003056070092773687460),(1605,981897982155882520),(1606,15237433991081979469849),(1607,15100977305),(1608,1098994319703179412),(1609,15101264053),(1610,423386197889835061),(1611,869295345343258793),(1612,860217767545217044),(1613,262470492037476332790507159556),(1614,193524851810384),(1615,16376463585),(1616,140751918243993),(1617,1477234009930588228),(1618,16376537320),(1619,16376537257),(1620,15906414724),(1621,15906414729),(1622,193529012691041),(1623,302087897988150362313981313044),(1624,999917878961954963),(1625,2211045120615058287348242096439340),(1626,5838905373),(1627,8560329705974398263431),(1628,119687567288493311217205314),(1629,75566645430057780043415714),(1630,262470492037444807593115566084),(1631,6896281735733753003434645613879302),(1632,22817841239),(1633,129205501960225),(1634,11437373172956055117849),(1635,188022797295641),(1637,8892402627248280846502),(1638,1441187619047645232),(1639,31133049957879183223218214),(1640,140753260773590),(1641,1925351),(1642,972865490711109768),(1644,104465887043750),(1645,193529012559937),(1647,134702926586022),(1648,2150158270771006118245676865765422),(1650,11806353092076257017881),(1651,129208187002980),(1652,18777597050402363529304283675741339692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722930,get4 s2722930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec163ca191089 0xec2e782c68077 0x84440683110077 0x24fc51342c78fce) (w 0x185442882c7089a 0x1f9c18881711366 0xb1e108880d053e 0x2034188843d0075)) (q (w 0x9c4419403b8422 0x214416387fb0076 0xa7c3f381710c2a 0x1b7201dc17113c6) (w 0xe2c58382719706 0x203430b883d053f 0x214401d876d0422 0x8a467381710c2a))) (q (q (w 0xec3b68211101a 0x5c631886768077 0x14fc3e8421198ce 0x246c58e4229908a) (w 0x10f44d186c310ea 0x13b42a98bc51066 0xf662a087d0858f 0x33421edc03b10a2)) (q (w 0x1e2a235c4c308b6 0x31043f38b170646 0x2cc4072887f0d26 0x17343fd82a502f6) (w 0xd94234832f068a 0x15442a78553052a 0x1db423588330716 0x334c42585e1058e)))) (q (q (q (w 0x9c426242c78c32 0xf6c234c4210716 0xec2ea82950946 0xf6401d4295858e) (w 0x1bc44878cc0858f 0xb1c428855709f2 0xe2c669884b09da 0x20f431287251066)) (q (w 0x10f439b42c7852a 0x20ca235c4ed07b3 0x13e4435846b166a 0xf6c27685570716) (w 0x18941638cd31096 0xec1148295107a 0x21ac1c584f88453 0x10840c884cd0dba))) (q (q (w 0x8a4406884b09da 0x214429f88450aae 0x15042a98b930946 0xa561ea803b0a72) (w 0x39c1c5846710c5 0xa5441e8b351066 0x21142ab884b09da 0x2e4c25188510a7e)) (q (w 0xec29c85410aa6 0x32b45c9429587aa 0x1bc446583d50aa6 0x21442ab838b09f2) (w 0x14e442584ed0a82 0xb1e01d853f108a 0x122c41983d91795 0x21ac163883d166a))))) (q (q (q (q (w 0xa543b6838b09f2 0x155c29c884b09da 0x1504428853f108a 0x279c1de42958076) (w 0x2e0c46142c789f2 0x20f41eac4210716 0x8a430b883d1986 0x1504428853f108a)) (q (w 0xee01d87d1052a 0x268a114c8cd06b9 0xf662f982959352 0x115202bc0570761) (w 0x37c08a43db8716 0x13f45da84f888d7 0x153e34d8a128a9b 0x154605e838b1211))) (q (q (w 0x2faa2a9c38b16c5 0x1c022cfc0270132 0xc2c2fa45d58c56 0x21d466346f98bd6) (w 0xc4c13f83548e03 0x1db605e878e8e9b 0x19ca3c5c04b0c65 0xcbc1ab478f8442)) (q (w 0x1e3e3c781e88f4f 0x144a3e8c1bf10cd 0x224c3b047e78b56 0x1fee43a84ab01ee) (w 0x144a406c0f91361 0x164a132c26104ca 0xe2c45d42438486 0x20ce0c98c009053)))) (q (q (q (w 0x17da41ec0c31361 0x10f41ed4845862a 0x214625587c89097 0x213a449c1e10a59) (w 0xedc08b48bb8b1a 0xede21e845508c6 0x23361e3839f0c65 0x326a46ac399078d)) (q (w 0x14b246dc38d0732 0x6e411a490983f6 0xbb4177833f0686 0xab4177496b8076) (w 0x152c2a48716931f 0xfec201858c93c3 0x14c42bb8af887f7 0xccc19c867e8807))) (q (q (w 0xe1c1cf88da8667 0x118c07a81ac8a63 0x10f41c38531078e 0x3d423148db8166) (w 0x6ec0dc82ea93c7 0x13bc2bb8cca944f 0x28e61a2860e946f 0x6c40d684b1078d)) (q (w 0x278e1cf89e29477 0x21a2537c0f3163d 0xec11a48698076 0x192601d8648846b) (w 0xc7a2b6c03b0ad9 0xec4a9431f8076 0xc6e01d831a92a7 0x265a53ac03b14e9)))))) (q (q (q (q (q (w 0xec54b49978076 0x23d601d88f4952f 0x2ba2362c03b0d89 0xec3174ae98076) (w 0x1ede01d87b68c5f 0x2afa005c03b0015 0xec3484abf8076 0xa4e01d82928d23)) (q (w 0x52008c03b0021 0xec57740158076 0x2be601d8b6895df 0xa2a209c03b0825) (w 0xec27d428b8076 0x2c3601d8bd089f7 0x308a4bec03b12f9 0xec6144b1b8076))) (q (q (w 0x2c7e01d8c1c963b 0x29ca46fc03b11bd 0xec65d4a738076 0x275601d89d4966b) (w 0x1e0a01dc03b12e5 0x1c9a4b9c197034a 0x3d43274b638016 0xcd4340464f8362)) (q (w 0x2dee19d88e496d3 0x2a3a5dac8bd1345 0x21a2547c2150ade 0xdbc1b88bd18642) (w 0xc6c434836a9803 0x30066008283051a 0x2d8a60ec8ab1415 0x21a25b1c0150022)))) (q (q (q (w 0x308e1b58371051a 0x14f40e685650a09 0x159603682008a7b 0x1aea614c8db089d) (w 0xdba624c00b002a 0x237a632c86911be 0x31d61b8836b067e 0x32b63ea80bd0eb5)) (q (w 0xf2633c04918cd 0x16bc15f40818102 0x29bc3c584629977 0xf1c19b80f7160a) (w 0x32223c5c4b1095e 0x8e41aa4cc18a6a 0x1d9a286c2bf0a1a 0xc543ba4cc39346))) (q (q (w 0x1d9405e87de998f 0x332e65d85f69993 0x118a1a8c3510b25 0x6dc1684cd1873e) (w 0x13b427e4cd38376 0x1d44060875899af 0x2f43b34cdd934a 0x3e46684ce38fc2)) (q (w 0x339e03a813499a3 0x33ae3bc8c390ea1 0x33b630f819f1801 0x3302677c5570a01) (w 0x2604660c5d303a2 0x13b41634cf1870a 0x187c6004cf3873a 0x271c3628bb099eb))))) (q (q (q (q (w 0x271e3ce82ad064e 0x33de0dc862d05dd 0xd2c362831f11d5 0xc741928c6491d7) (w 0x1f7a18ec61f1846 0x31bc3ed4c658956 0x3343904cf9872e 0xa4411a4cfb818e)) (q (w 0x39c61d4287850e 0x33f60cf831c9877 0x1efc3bc831d0fd5 0x6643bd47998f32) (w 0x7444e54cff834a 0x10343054d018ba6 0xee362803a9a07 0x5a600c1971801))) (q (q (w 0x341600580150022 0x1fcc3f5819f0f31 0x1e5467e4799828e 0x1d62683c7df0fae) (w 0x34c38f4d0981ce 0x239a685c7510196 0x18dc39c4d0d855a 0x1b403a80730e92)) (q (w 0x344607b87f29a1f 0xc3618681c1057d 0x1de2689c04d0425 0xad435b47998f32) (w 0x31260088c489a2b 0x164268bc33f0469 0xab435b45738ae6 0x346e13081e89a33)))) (q (q (q (w 0x345a155c2ab14de 0x1b410943438686 0x3dc3f54d1783da 0x32f61c68cbc9a3b) (w 0x347e05780bb0c65 0x14d60fa85350431 0x26f2644c1d11911 0x21dc22f4cf999f2)) (q (w 0x19d435e4d21873a 0x8fe11f81c69a47 0x31d454b828314e9 0x296a693c1971a4b) (w 0x1dfa52dc9750632 0x25843ca477f855a 0x22dc5754d29836e 0x2fec2964d2b9416))) (q (q (w 0x2eb418f4bfb8a72 0xab42e882cf175b 0x122c62288249a5b 0x22dc5054d2f8332) (w 0x22a63f187db1152 0x2fec45bca810a59 0x15bc22d88a90a72 0x183c30587e105d2)) (q (w 0x36c2dc85bb0b9e 0x13b42338a0a9a63 0x26f4699c55708cf 0x14fc3f487e30fc2) (w 0x34c464f87a30a72 0x34c630b843d01b6 0x34d60cc848b025d 0x34de29f85cf193d))))))) (q (q (q (q (q (q (w 0x34c42e282e50c1d 0x78469542e58c2e 0x34c635b82ef0fc6 0x327c2b785391151) (w 0x34c42e285bf0c16 0xb9469a875901ce 0x34b430b8d370fc2 0x161269cc43d1a52)) (q (w 0x1734309844b07a6 0x141c0da803c9a77 0x34e46968c649a7b 0x1b1269fc4a31a52) (w 0x350617582130492 0x7cc27886291a75 0x2cd43bf8615120a 0x17bc57486c51636))) (q (q (w 0xab435c85d113d6 0x128c1a680ab08b6 0x17941058a608c53 0x122c1728bcb0262) (w 0x337405582d70c2e 0x128c69f862918ca 0x1d92314c0ab1a52 0xe02632c783016e)) (q (w 0x34ee27885cd014e 0x1b1457982eb03e6 0x27ac0e785ef15d2 0x1ae469685d112c2) (w 0x17be1a680ab055a 0x98c031817103cd 0x1f8c4548d2b1a42 0x14e446441e78fb2)))) (q (q (q (w 0x1d6405780bb03ce 0x10f406d8d2f08f2 0x34246984d2185ae 0x16ec2df8d211a6a) (w 0x79a684c0ab087a 0x1d6405780bb01ce 0x2f2c64f848b0a72 0x34dc3f089bd1a12)) (q (w 0x2ac16b843d1a72 0x34260c08bdc83cf 0x21d42278cf908c9 0x299436e86db117a) (w 0x348606d8cf9887a 0x193c36e802918d9 0x43c21e8cf914ca 0x193e0f387df028e))) (q (q (w 0x1c0626487010db5 0x1f7c32787590322 0x34a431485ef03ce 0x155c3f441e78156) (w 0x17942a08a030c9f 0x185c24588130fc2 0x14d267cccdd1a6e 0x7342c0898300a2)) (q (w 0x26f43f18c1518de 0x22f443a844f10aa 0x348436e86db0076 0x33e43ef818b0992) (w 0x18a42f781e70eee 0x2ac694843d08b6 0x79e06d8c5e80a3 0x17be0cf86251a49))))) (q (q (q (q (w 0x122c0d281af1049 0xc8c4e3462998fe 0x1d0c3ae4825828e 0x1d0e3bd8ae9016e) (w 0x1d0c4e3cc970635 0xb3c4f581cf104a 0x2ac15685d112c2 0x1d6425587008e87)) (q (w 0x341c692816d032e 0x23b2380c7d70c32 0xb543f041e783ce 0x14fc3f487db06de) (w 0x177c3d188df0a72 0x12ac0f385bf0566 0x1ddc66e86290fbe 0x1f5c1a286190e02))) (q (q (w 0x2ac69480510e86 0x19c3584051887a 0x34a45d641e78716 0x174415680cf1792) (w 0x9a4689810a85ab 0xab418f81eb05d6 0x1c066948d2c8c53 0x18a606582c90c51)) (q (w 0x42c3a1c6c515e5 0x116c3148b030392 0x18a622d862d0196 0x18b658181c915d1) (w 0x2b8417781b9063e 0xab416a87010c52 0x7cc46e8d3a85ab 0x17443bf470183d6)))) (q (q (q (w 0x174416786b90e02 0x1d0c4b081cf055a 0x17441568d2913d6 0xab408e8d408e03) (w 0x1d0e04e810b0592 0x1d0c58181c90d89 0x1c6a3a1c2ad05d6 0xe6431a477f8c82)) (q (w 0x17a4122846300fe 0x52c2fb85fb07ce 0x19c33288750e5a 0x29dc36686c3121e) (w 0x1da43c3818508a6 0x276a40ec43d103a 0x27406d877f01a2 0xd34380874303e6))) (q (q (w 0x1d0e22d82d500a2 0x27400280ff01a9 0x8c41958b7c91bb 0x1c0446e8743044a) (w 0x1d0e16a85d1069a 0x19940a5801b1039 0x39c2298a770d9a 0x10f43b48787030a)) (q (w 0x14fc69b8a0e8037 0x17342f383ae903b 0x324050881d09e2 0x2eb62e882ad08b6) (w 0x18e436185e716a5 0x114c28585cd127a 0xf2c1e8837d0e36 0x10f440b838307ae)))))) (q (q (q (q (q (w 0x142e17781f10372 0x114c361891b15e1 0x6c1d7c3af0b56 0x2eb428580d1087a) (w 0xb2417a823504a6 0x24e40f08d19060a 0x217457082ef0372 0x18b4156834d0ba2)) (q (w 0xb543a182ef0372 0xd0a00dc2ad00a2 0x209416742c98392 0x18a216ac5d1055a) (w 0x1dcc3ce450b819e 0x2c0c16486c08c53 0x2b84177831f03e2 0x34c314850b10ba))) (q (q (w 0x51c2e882d50196 0x271a164c01b055a 0x237408542d5855a 0x116c38087ab013a) (w 0xc6c1a18bb08a17 0x174415682f913d6 0x18ec29c877e8c53 0xb5435480d5023e)) (q (w 0x142c314809d11ba 0x47c2f0450b81b6 0x289c5be80d506c6 0x4c004879d19a6) (w 0xeba06ac5d10a16 0x8d21b1c43d060a 0x72427880a1139e 0x1aa45818d010d82)))) (q (q (q (w 0x1744404893906c6 0x784570885d1a32 0xab417781f10372 0x25ac0e48b0286c7) (w 0xbbc0dc836305aa 0xab400d82c901aa 0x22f4550401b80a2 0x173c21e88630da2)) (q (w 0x12ac17287de81ab 0x14406d8a710946 0x15bc45442c98036 0x34dc30b87e10c16) (w 0x29c425184ab0fbe 0x29643ef42e5887a 0x39c3ac87db0816 0x177a172c43d05ca))) (q (q (w 0x14e444383638c02 0xbc453085c505ca 0x6c02882d705de 0x1e4c55142e58592) (w 0x13c62e783af8fc2 0x14542d584eb1355 0x114c361891b0a17 0x1f6c1d7853f039a)) (q (w 0x19f2314c7e3087a 0x18b622988bd0dba 0x1f8c01d84f10c51 0xb2417281e103e6) (w 0xb2600d879500a2 0xbb425180db01a9 0xd142dc85bf184a 0x19045e383ae81ab))))) (q (q (q (q (w 0x177c29c853f0fc6 0x1f5c1a2861901aa 0x6e028801b0592 0x2222028c5390bbd) (w 0x35621e845513fa 0x21d46468b450f15 0x1a7c35080bb10f2 0x3b421e8c5b16ca)) (q (w 0x2c12164c179066e 0x1a6c1ad8b8d1756 0x323436b869f0ca6 0x5e419b80ed10c6) (w 0x30e45cf84ce85cb 0x2ff21d7c0ed0322 0x308461c44f181ee 0x19f62558d088c53))) (q (q (w 0x19c53b46a981ee 0x268c21088c48e03 0x10f460e89a28e87 0x1dfe0bd8bdc8ee7) (w 0x196c3c5c963076d 0x1e4e3498699117a 0x32fa3cec0f70995 0x3cc65e47ab99a2)) (q (w 0x20964588a0a902f 0x179214ac2950bed 0x32ca444c5410c42 0x95c2f485eb0ac2) (w 0xc1418f82951406 0x293a454c0cf0596 0x1ff44c288c5936e 0xb7c3fb48dd89e6)))) (q (q (q (w 0x1cb465388dc9273 0x268c364890f0dde 0x174400d843d1382 0x160c5dd48dd89e6) (w 0x318c374496b8a72 0x13b41ce89ab89f2 0x20fc2ab896b1072 0x328a4dbc38b194e)) (q (w 0x26dc49f88a90d5e 0xc14569843d0716 0x174466982cb063e 0x22a600d809f019e) (w 0x8d4653896b1099 0xa5418282cf055e 0x13f42d584eb09da 0x219c4d186c90dde))) (q (q (w 0x33c669843d0716 0x22a40df81c90ba2 0x2312454c8dd191e 0x1b2448786ef0e5a) (w 0x20fc462c9a30aae 0x1ce246ec38b194e 0x2fbc10e806d00ea 0x7c3b883c10846)) (q (w 0x8d40e282490032 0x23941e382570ce2 0x155c2b0855f09fa 0x280c2d585e90bd6) (w 0xc1415782b1052a 0x116c66982cb05a2 0x1bbc2e8801b013e 0x328c21e89a30d92)))))))) (q (q (q (q (q (q (q (w 0x26de1c58b810d5e 0x213403685391679 0x1c5c2768ca70db2 0x293c18282cd054a) (w 0x1cb436185d1052a 0x213238bc9a3121e 0x86465386d903ea 0xe745f7863b024e)) (q (w 0x19c40e2801f0782 0x13f41e385570ac2 0x16ac2f484f91742 0x26dc06480d10e2e) (w 0x174400d809f08b6 0x10f44d186c90dde 0xe2c5c086af1946 0x14e416c880e838b))) (q (q (w 0x329c3c6884d062a 0x13f42d584ed052a 0x1bbc0e281bf10ce 0xe2c46e89a30d92) (w 0x323c45485d1087a 0x2b4c4b5831e838b 0xabc5e447178596 0x15aa454c31f046a)) (q (w 0x2376284850507e2 0x26de41b853f0282 0x231a4e3c93f13b1 0x184c3a484a30326) (w 0x273e1368269050a 0x4d430685db0439 0x84c0a8827304de 0x345c35f8073007a)))) (q (q (q (w 0xe744e38385139e 0x201c38b84211082 0xc8c182843d108e 0xb441588ca70b8a) (w 0x33c66982cb063e 0x14fc46e403d8ba2 0xc9c4db8ca7007a 0x174406782cb15a6)) (q (w 0x343c0c9894a807b 0x273c10d815180be 0x7bc53485c1072e 0x10845d4884112d6) (w 0x1c5e2e88ca7108e 0x285a46ec0db0cf9 0x54409549b782da 0x1c5c1ce89b711ba))) (q (q (w 0x329c4238421019e 0x186460041518ba2 0x22a441b8151100e 0x10f401e81c903a2) (w 0x323c2e880cf19a6 0x188c2b5403d838a 0x94c1f885df0656 0xb442848505055e)) (q (w 0x14fc2e88c6915a6 0xe74285415183a2 0x14d410c87f703c2 0x1c64361806d1236) (w 0x54405580d108a6 0x1fd429f81d10c6e 0x114a195c5d1087a 0x12a445e88750f56))))) (q (q (q (q (w 0x231c36e86db094a 0x32fa285c43d099e 0x220422985f70bd2 0x1b741cc839f117a) (w 0x10840ba84cf0a16 0x323c41b8ca7108e 0xb2c0a883050f0a 0x14120a8c5d1087a)) (q (w 0x263442345359952 0x22f436e8ca702ea 0x10f43c2883708a6 0xfa404747178ba2) (w 0x15542838395164e 0xc1412485fb0546 0x2b3c1c181ed00aa 0x494324821d0432))) (q (q (w 0xb6431d85df024e 0x34406485d10282 0x114c487872d0a7e 0x5440558c8f0e2e) (w 0xf4195809f087a 0x217a092c01b038a 0xb6467884a50bd2 0x2ea4420844f197e)) (q (w 0xe641ce839f117a 0x1084267850b0dba 0x20dc6538175108e 0x7443c28c8f0e2e) (w 0x10f401e832b024a 0x7142e8801b013e 0x33c18f82ca807b 0xef42528816824b)))) (q (q (q (w 0xe7442a88571416 0x1c520a8c43d19a2 0x243c4d141c58d4e 0x13b40f6c4fd0de2) (w 0x852195c38b087a 0x8621f4c1ef050a 0x44422a450b83c2 0x1bc443a890f1416)) (q (w 0xe7427c8a850dd2 0x14e44c287f709da 0x27043ad8c9f194e 0x150445c4717887a) (w 0x1da416488088f57 0xb243b74817860a 0x155c4d542c9901e 0x205c276839d0592))) (q (q (w 0xb261c582cb060a 0x4542d9834f05b5 0x155c07684f9169e 0xd3e42687691012) (w 0x13e461c85570edd 0x1cb41a784ed073a 0x1a6c32e88750dde 0x1b3436186c9121e)) (q (w 0x10f416480ab08aa 0xd8461242c98716 0xb4467a85c509ae 0x17445e58cd30596) (w 0x44c033874a869f 0x33d4076816d034e 0x227a1b0c7b10ed2 0x197443a8361073a)))))) (q (q (q (q (q (w 0x2ac22a86cd0d86 0xe2c164843d069e 0x1c5c04f85d10f56 0x14e464f42c98ba2) (w 0xb262e882c9069f 0x28021b0cc850595 0xd84055871782f2 0x1a243c28ced098e)) (q (w 0x1b5c36886a7117a 0x3b45d48a0b073a 0x1fd43d68767193e 0x174400d843d0592) (w 0x108467942c9807a 0x1fcc4c287fd0fee 0x155c16343619382 0x1d94276839d0842))) (q (q (w 0x213240bc7690ede 0x6443a148a98ee6 0x155c23388391012 0x10f440b80ed1152) (w 0x17441b08bd90716 0x2c1a233c45b091a 0x3b450584c71162 0x1d9c4238ba917b2)) (q (w 0x14e423387f5106e 0xb2424685e30a82 0x174400d843d08b6 0x15bc2d042c9807a) (w 0x119e1ce8907077a 0x1da22d0c8670ff9 0x219c42647438656 0x1d0e3a180ed0d9e)))) (q (q (q (w 0x168401e85d1069e 0x168616481bf0036 0x1b543a681e512a1 0xe7405d833701da) (w 0x282c36b869b0d4e 0x201c38b843d01da 0x22f4344878519da 0x2ea41ce8a0b0da2)) (q (w 0x1d9c42380ed193e 0x10f43d585a10fea 0xf42e8801b013e 0xd822d0c2c9036e) (w 0x178c2a085390e86 0xb240df85d10036 0xf422d85a1091a 0x2ea44128b068593))) (q (q (w 0x2f642f18847100e 0x20dc3b380ed194e 0x168424682c90fea 0x174400d843d08b6) (w 0x61406a42c9807a 0x32ac28240d5816e 0x13bc64480510c92 0xd860e8853f0ba2)) (q (w 0x142428280391951 0x116c40e82c88b43 0x8d201ec03d0ba2 0xb3c16582af0392) (w 0x186440442c9863e 0x8362ad820c8dab 0x1c5e38c80cb0ef1 0x109409a81a30e79))))) (q (q (q (q (w 0x30ac163805f0156 0x1f8c3ed84ed150a 0x122c4de87e1087a 0x205e29c88b28e87) (w 0x22243f485570e86 0x1d0e3f087df0916 0x1fa43f1842102a1 0x1fa2412c5410a72)) (q (w 0x30241d9856f18d6 0x87413d82670402 0xecc3f448a98432 0xcae19588670fc6) (w 0x7840fa8aeb0fc5 0x1dc2454c2191152 0x22c602f8075139a 0x246c19581bf1151))) (q (q (w 0x1b2435988250e1e 0x10f44d186c310ea 0x22c400d809f0faa 0x13e2195c03d0eb2) (w 0x16ec2758ca70c9e 0x268c36486ef0656 0x1f8421e87590e86 0x1f8a195c03d137a)) (q (w 0x150429c87e91a66 0x2fec00281de8c9f 0x21dc5054247848e 0x142a3a1c7e30fb6) (w 0x1b3c695850b837e 0x153c38a46cf887a 0x105c4b480948a9f 0x153c2c7858d04f6)))) (q (q (q (w 0x86a412c55703c2 0x91e2dd8219048e 0x1ddc39e819d1049 0x6c3ea80d503ce) (w 0x2b42412c03d0fbe 0x1cf43868067128e 0x1c3613d82970b1e 0x29cc0df89a51465)) (q (w 0x20943eb870d043a 0x1fa42b78557048e 0xecc4b58bbb0ea6 0x1e5422d86cf0fc6) (w 0x1f5419580ed0c9e 0x10f43f089bd0036 0xf43ef86170b76 0x127424f80148d9f))) (q (q (w 0x139425182e48e1b 0x1c420b87270e1a 0x1ddc39e858d033a 0x193c06a81e70a9e) (w 0x10f400d87d501da 0x155c01e87df0c2e 0x29cc398877685cb 0x78410382e50fae)) (q (w 0x1d4c3f4856f17f6 0xecc4b58bbb1592 0x185c367805f0e86 0x193c3ca845b0b76) (w 0x6c3ea832b01da 0x1f7c21e87e1137a 0x193c3ef8c9f007a 0x6c3ea832b01da))))))) (q (q (q (q (q (q (w 0x10f401e87e1137a 0x1b741d787d6840f 0x22f430c865d10ea 0x268c2f286cd0d86) (w 0x193c10384c3091a 0x26f4195810f01da 0x1f5421e845b0fc2 0x832103c03d0036)) (q (w 0x15bc635858d04fa 0x2d1c3f184a5182a 0x1cb46518151098a 0x21d4359870f0dba) (w 0x1b0c36488bd121e 0x546210843d089e 0x64c062800100d1 0x19441e184cf0316))) (q (q (w 0x32e435986db0c8e 0x2a5432086d310ea 0x2972062c43d1416 0x3cc07c89b11972) (w 0x3163f187db018a 0x2ac1828c811025 0x232c44c85fb099e 0x1c2c38988bd1102)) (q (w 0x15540da83f50b1a 0x13bc607856f12a6 0xe1c1c680c5182a 0x10843eb8151070a) (w 0x5042ef87e90c32 0x27c3ac8bd50fbe 0x173c29f801b0faa 0x81a00dc03d040e)))) (q (q (q (w 0x6c0878a0f1a6e 0x116c103853f0b9e 0xf654e844e8037 0x1dfa062c1c506b5) (w 0x15bc59641518956 0xdea103cc15181e 0x334200fc455003e 0xb9621e89a31156)) (q (w 0x243c2d5872d0be5 0x157c1c7844f007a 0xdee13e835a8657 0x4621c7c04317c9) (w 0x185c2ee43af96d6 0x157e1ca89528a9f 0x25da323c48b1111 0x155401e464f8a7e))) (q (q (w 0x246c1c584ed08ce 0x268c36486b30d86 0xabc11a4651887a 0x1c4e205883e8d9f) (w 0xf23a1cd371081 0x19c398403d8716 0xc942bf856c8e63 0x10f4501475394ea)) (q (w 0x1f6e188877f8aae 0x19fa412c1790229 0x3ec35f487784fa 0x6646228d3517fe) (w 0x30467187850916 0x3312454c2bb0156 0x2f4a455c0ed0f26 0xc442fb48b1870a))))) (q (q (q (q (w 0x10f450586d11102 0x198e0b986629173 0x258c34f89e30a19 0x1a4c34c887911ee) (w 0x207c3b083370166 0x13cc286c2a7087a 0x196c48783b692a3 0xede342868d10ea)) (q (w 0x7cc5fd49ab90e2 0x6a4e6c4ef138f 0x26fc3ad49cf937e 0x2f407689aa93b3) (w 0x1abc65183c69357 0xb9449f85e9035a 0x10f4195838b052a 0x237621e88dc93fb))) (q (q (w 0x1b74507c4ab14c9 0xe2c519c93f142f 0x27f64fe89b2949f 0x1f6e41b87db107d) (w 0x6c30b861511ba 0x29860f08a9e94bb 0x1adc1788601110d 0x1f6c00d4a9d83e6)) (q (w 0x19f454fc6150fb7 0x319c4264aa1887a 0x319a551c53917de 0x2a8c54e884d158e) (w 0x1bdc65183c70cf2 0x24fc2d585e90d5e 0x116c1c58295118a 0x10f419582d70c2a)))) (q (q (q (w 0x6c400d83111542 0x252a14aca9f021e 0x26dc0c9813300be 0x2ea432f839d0e92) (w 0xe7452c432b8bb6 0x2a7432fc8410bb7 0x108460287850656 0xa5430a8847087a)) (q (w 0x2fd214aca9f0036 0x22040d9432b8326 0x283c4c286dd0cf3 0x26de00d84cb01ee) (w 0x1f6a52cc6a90fe9 0x297430a8295136e 0x28643b742958c2e 0x26fc188843d0c2a))) (q (q (w 0xa544df87670036 0x10f460142958036 0x286629c8a9c936f 0x1bec28a85ab1171) (w 0x282c10c86d303c2 0x1c8441c81d3073a 0x48c07f80fb139a 0x178c00d843d08b6)) (q (w 0x273606d85cf0a7e 0x6c4e689bf0ec9 0x14524e6c617052a 0x1bec2d583c10086) (w 0x3d436988b90d66 0x10e1ce843d13c6 0x1abc1de841f1475 0xe74188893f0086)))))) (q (q (q (q (q (w 0x155433c4043895e 0xe1446d85070da2 0x10e25884af0086 0x220449f88b10365) (w 0x10f4021845f0da2 0x43c40a801b0622 0xe743d4803b039a 0x95409489548087)) (q (w 0x298422a48b18ad2 0x1724275838505de 0x54a45cc5050a0e 0x12844aa84950252) (w 0x6d42b482531162 0x198c3c18cfb1172 0x10f44a2839d0086 0xec0e6883f0036))) (q (q (w 0x286441c881d0f52 0x178c22d89cd0282 0x185c14a85cf0a7e 0xfc403989548087) (w 0xad4284850506fa 0x4f2250c9450b92 0x24fc1ac84530052 0x17ac3538669117a)) (q (w 0x1b7407880f50bd2 0x19f45f489910dce 0xcbc255818114ca 0x8dc0e684a105da) (w 0x10f40a089250076 0x6c418885cf0a7e 0x26fc16b829511ba 0x116c246801b0086)))) (q (q (q (w 0xa542e7853f0bc6 0xc444a840438c2e 0xa5430b87f30036 0x80211bc043013e) (w 0x87410c829584ce 0x17a4298893e8943 0x264446386dd01e2 0x12ac0c08a650cfa)) (q (w 0x6c04f8311087a 0x22c60f082dc903b 0x10e021881d046d 0x231211bc3371929) (w 0x1864402481d8716 0x30aa45cc0430c2e 0xac00f48c58aae 0x7e315866b038e))) (q (q (w 0x236e25584211529 0x2f431648dd81b6 0x17542b14925887a 0x237646e880e8bab) (w 0x236e30a88db101d 0x25462108a5510a9 0x286436a89cd8956 0x347430a880f087a)) (q (w 0x185445c88dd11b6 0x18b2021c6190086 0x258c614462d887a 0x1a6425884af117a) (w 0xcdc44b8c950d26 0x225e188843d103e 0x22e622988bf0989 0x22fe25580f71529))))) (q (q (q (q (w 0x207a0b7c16f140d 0x1da246dc0bd0622 0x173c16f87670ca2 0x191c2a080430f46) (w 0x154432a882491bb 0x282a51dc311017a 0x28ec3a18179111e 0x6c07380bd087a)) (q (w 0x201c3b988088e87 0x173c16f874301ce 0x1d0e46e80430f46 0x13b423385551855) (w 0x237629f89a6911f 0x1dba51dc5390bc9 0x1c6a52ac43d103a 0x36c07d80730ee6))) (q (q (w 0x207252ec12f026a 0x6643c68a61887a 0x6c06080ab14ba 0x17942df853917be) (w 0x22a452a848b0816 0x10c00d88dd0156 0x2134276873694ab 0x243c377872d179e)) (q (w 0xe2c22a86c9117a 0x3fc35f4a5d887a 0xbba54ac13319aa 0x1b410586bf01f6) (w 0x1e140cc8c45152a 0x237452e8ba90cc6 0x179429c840b0b7e 0x82c1774a958916)))) (q (q (q (w 0x1dbc40e87668417 0x237421e8a55152a 0x231252ac0430036 0x14e45d4884d0716) (w 0x13b45c28736918b 0x155c2f285391012 0x201c4c0848b0816 0x237452a875d101e)) (q (w 0x1cde3a18043087a 0x1e343b980db1a69 0x1dfc06080ab109a 0x14343fa477f8622) (w 0x143600d83110efe 0x143452e881f0fe9 0x102c5ea85e50a72 0x6c18880430916))) (q (q (w 0x6c0d888968a1b 0x14360d8850d0eb6 0x20243bfc0f70ee5 0x122c2f28539098e) (w 0x1cdc286875d0fd6 0x1d82286c7430086 0xa9c39bc89f12da 0x6c4df850c92db)) (q (w 0x271c564824694ab 0x14e402885bb03e6 0x30ac2768809048f 0x203c40389810aae) (w 0x10f422d88dd14aa 0x2f43a180430576 0x30e252ac01b0a1a 0x1a6c43a82dd157a))))))))) (q (q (q (q (q (q (q (q (w 0x1b3436184eb0a72 0x1dcc53c8c2b1012 0xa9c05e843d0716 0x218a52ec4f301da) (w 0x5866278cc502c2 0x1fac407855714b9 0x29543a1850d139e 0x98400f47438036)) (q (w 0xc5c4708cc505ba 0x26ac1db87930616 0x1fac15380ed0e86 0x2f421e8a55139e) (w 0x91a00fc01b0a1a 0xcdc43f424791ba 0x28cc41c43b782f2 0x116c1c582470ca2))) (q (q (w 0x150400d83110576 0x91c32f450d8086 0x10f422d850d106e 0x10c46e801b0576) (w 0x197e40e884c8a1b 0x26da3a1ca61107d 0x10f432f87430956 0x6c15d845b048e)) (q (w 0x210232fc50d0086 0x20dc4238247139a 0x10f422d850d0cbe 0x10c46e801b0576) (w 0x319c5d08d228a1b 0x1bbc32fc4a9094a 0x13b41ce89b71236 0x202436186c90ee6)))) (q (q (q (w 0x201440382471346 0x10f422d81b10a1a 0xb5c00f801b0576 0x2012286c04311ba) (w 0x143405e89cf0c5a 0x1fca286c01f0036 0x18b600d809f112e 0x119a3a1c31113f9)) (q (w 0x1d0c3fe87f70a82 0x24fc2aa86af0dee 0x10f41c5881d1406 0x6c188809f0086) (w 0xb7c3ed44678c5a 0xb7c3fe462d89e6 0x27c21e881d0e86 0x119e233862d0036))) (q (q (w 0x1fd2316c8dd106d 0x14fc4c3474391ba 0x1d0a3edc767091a 0x10c21e862d0d52) (w 0x119e286801f08ce 0x3cc65c81c31361 0x1dcc4db8ba103da 0x1bbc172838b09da)) (q (w 0x7b621e89a30d92 0x16ec1d9881d101d 0x10f40f6880900a2 0x14343f5809f0036) (w 0x119c021801f100a 0x131c4d38806803f 0x7e2338043003e 0xe2c2ab80c11861))))) (q (q (q (q (w 0x31d44268787060a 0x1ec40d286470bde 0x82a172c8390ed2 0x6942f081330b7e) (w 0x1942105c3010916 0x24c43b784678a82 0x1d542f78cdd0ea2 0xe2c27682bb0416)) (q (w 0x1e0a263c77301b6 0x14363d489731a4a 0x3044988467107d 0xe2c26387650a1a) (w 0x91c172446789da 0xaec21e845b08ce 0x30454c88c485cb 0x308c18e83050f0e))) (q (q (w 0x191c0d2884d0aae 0x20e43b487b10602 0xc64657431d887a 0x119e15d8cdd0ea2) (w 0x1d4423385ab1261 0xb7c3b78cfd19ba 0xc043aa875b054e 0x14e41c582bb087a)) (q (w 0x131e13a856c88cf 0x245c286ca751845 0x2a64498456d869a 0x1e0c2f7c0c10632) (w 0x25ac41f85570ada 0x119c3d4876505be 0x1442dd838b05ca 0x27c218ec38b063a)))) (q (q (q (w 0x31fc09980ab00be 0x10f44ab848b034a 0x36c1ce838b05ca 0x1dcc688831d0ee6) (w 0x10c00d831d05ca 0x48449042e5803e 0x1e8c2f285bf11da 0x116c123884d0a82)) (q (w 0x150429c884c863b 0x15b65808bfc88cf 0x18b60cb8a7506e1 0x15b2328c555172d) (w 0x1b0c18e887505be 0x10f440e82bb1346 0x14360cb850c8adb 0x25ac2868c610f19))) (q (q (w 0x1ff43dd80510b76 0xaec18e856d109a 0x207400f80430036 0x32e218ec43d05ca) (w 0x197c4db456d8cea 0x13b40f6839d0ee6 0x1bbc361891b0036 0x7b621e89a30d92)) (q (w 0x7b4233831d1831 0x10c21e845b103a 0x7b617284c30362 0x14341a3828306dd) (w 0x28140f58c1085cb 0x16fc2dc8ac11472 0xd946088c24863b 0x197e146828310d2)))))) (q (q (q (q (q (w 0x29cc1b78223098d 0x16ec44944c7833e 0x3b4028839705ba 0x1de43c38ceb054e) (w 0x21d4366869b021e 0x6e410a47438d86 0x30b451c4863836e 0x1154361887501ce)) (q (w 0x16e405e843d0716 0x15042f2848d0f56 0x1d0a3d5c10f08b6 0x1eac49c88710632) (w 0xe2c22a86cd0d1e 0x223c2a080bd087a 0x17942468863098e 0x13cc22d85410532))) (q (q (w 0x1acc361891b021e 0x10f41c584550d92 0x33f43c344c7817a 0x1ec42ab85ab14b6) (w 0x10f441c884d118a 0x7c0f684c7017a 0x1d0e29c801b0086 0x177a3d5c0e70ee5)) (q (w 0x116c15d8247063a 0x77e01781de90ff 0x197434d80ed02c1 0x58636188750d9a) (w 0x1e6427c85ab14b5 0x1bbc2798161130a 0x2f421e84550d92 0x1eac3a1887f0036)))) (q (q (q (w 0xd34021838b098e 0x249400d81ed003e 0x1d9a0f6c01b03da 0x11560a088370c8e) (w 0x22f44ba8d270f09 0x210425588550da2 0x116c46e8767048e 0x308a263c2bb087a)) (q (w 0x1e1427cc1970ea6 0x210407b86410182 0x50414c88630fea 0x116c24681ed0036) (w 0x10c00f85410bca 0x115426382df0986 0x6c2a0829910c6 0x11560f6801f0086))) (q (q (w 0xc0410582b91751 0x237441b87671152 0x20dc18087668417 0x1e140608ad68573) (w 0x1fd441b87ad19fa 0x82e105853f1752 0x6c10589a70571 0x82e0f6801f0086)) (q (w 0x1e123a1c43d1399 0x16ec4b5850d18c2 0x1d0c5d488410bbe 0x1eb442384c70fea) (w 0x115400f801b087a 0x82c26181ed0fb6 0x10c46e845b0086 0x115607386408417))))) (q (q (q (q (w 0x1e4c1828b711989 0x39c50544c79356 0x21d43fa82471082 0x1e144ba86c302c2) (w 0x116c41b87ad19fa 0x6c46e82bb087a 0x82c0f6801f0086 0x7e00d820b124a)) (q (w 0x1db2021c19705c9 0xe8c64d41618956 0xa041ad41ed874a 0x18fc1aa420b8326) (w 0xa3c1428234848f 0xe8e0c9835c85cb 0x14360f283a51339 0x288231fc33116d1))) (q (q (w 0x122c273476d8db6 0x1f6e07388248f33 0x1432412c4ab10a9 0x1664577450d81f2) (w 0x21fe57f8b908b33 0x32f2447c09d05dd 0x26e41b3489386ea 0x9cc2c2489785d6)) (q (w 0x246446f821a9153 0x245e56f8a70918b 0x21c2492c29910c5 0x19ac11fc8e1047e) (w 0x15c62b88ce88cd7 0x314a470c2ad11c5 0xde40ac48e38b9e 0xd7e1af8b1c82b3)))) (q (q (q (w 0x24821bcc1bb19ed 0x334c16449218c3a 0x14c61bb85308593 0x7b2106c5450419) (w 0xa6432f41ed86ee 0xede07283b686ef 0x24c22b8c5470ae1 0x4155465f8182)) (q (w 0x1d4e30e87528557 0x333a0a8c0e702a1 0x19c08d4931866e 0x2de428a4939831a) (w 0x26160c2811492af 0x1dd24d5c9290ca5 0x16cc4ce49b9816e 0x82a2d9c0ed0c52))) (q (q (w 0x82e0c98427145e 0x13bc29985811775 0x26e64dc87568c53 0x27363f080c10f09) (w 0xbac10d82b305c9 0x9fc13e868285cb 0x273e2e482ec8d07 0x3624f8c0e7140d)) (q (w 0x39c44840d98332 0x216408a48918fb6 0x27f60cd8a9690b3 0x14e44e3805b1191) (w 0x28861348234938f 0x28be1c1837f1191 0xf141e183891199 0x14e450c85de919b))))))) (q (q (q (q (q (q (w 0x6360c6886c94ab 0x130252ecbfb0f21 0x140a260c3c9079a 0xa0439d4445888a) (w 0x29c607d8d148a07 0x224432a88f7114d 0x30f2448c0b51876 0x23e254ac1151286)) (q (w 0xa9c0768187016a 0x2a66211874a91f3 0x1e7a3fdc8790ff5 0x1e7e17582ed03c2) (w 0x255a516ca2d0785 0x255e4ce82dd0b62 0x1ec2458c8b10a59 0x255a54fc1bd0766))) (q (q (w 0x2a522d9c5b30b6a 0xaa45f5495781da 0x16ce07685b29543 0x282a371c6e31989) (w 0x86a3b0c7610b6a 0x61c3b44aa38536 0x10742674ac98f0e 0x25613d809495af)) (q (w 0xd741ab827f0c7d 0x2bbe0b6836e95bf 0x6dc0dc8c0d0e71 0x2bc60098009001e) (w 0x2122406c0f31019 0x22ea57fc547120e 0x1c1a45dc5450a8e 0x241c575864d04c6)))) (q (q (q (w 0x1174458426395fe 0x2b4319445d872e 0x5c4633464d8172 0x1c1e1ee83c682e3) (w 0x8461ce879b0421 0x1d8643a80ed0ec1 0x8423cdc1f319b1 0x1b6c108c8751236)) (q (w 0x1334458c06300ca 0x241e255839d129a 0x70c1108307057d 0xc340f48be50ce6) (w 0x259c53782db01f2 0x7a6153869b0d1e 0x1f3a110c38b1705 0x108445d43078f36))) (q (q (w 0x23c42ef430d909e 0x1e6e0f985391432 0x221c2df836305e1 0x221e3cd87ce86c7) (w 0x1b1418348bb8ff2 0x174415687b513d6 0x40c05e876a860f 0x23b42df8bd891e3)) (q (w 0x1f944788886929b 0x1fe441880ab060e 0x18644df880a860f 0x40c3b585cf182e) (w 0x152c2a288a2910f 0x108416f884f0a8e 0xb7c42786f31076 0x2866487845891e3))))) (q (q (q (q (w 0x210c1c58b5d0de2 0x221e3fc88bb110e 0x221c3f285d111e1 0x202a183c831060e) (w 0xc1c4244887977a 0x22ee47e8b4c860f 0x210c1c588f19342 0x26fc405861911ba)) (q (w 0x29be3e780bd0a8a 0x22ee1c588bb07b5 0x182c23d80a91781 0x2f2c2f285b90b7a) (w 0x2bfe24284b90c2e 0x151430a8203109d 0x210a101c5470a96 0x213c05581411342))) (q (q (w 0x232c58d898d13d6 0x1ca439684a311a2 0x1ed42a28b39110a 0x80c2e882ad0a96) (w 0x20ec53787e502f6 0xc1c41887f915fe 0x235c59c42038ed6 0x247c1cb81e10a32)) (q (w 0x40c2a485470902 0x15140c088848a33 0x65c38845478a96 0x4dc526869d0f12) (w 0xbc459782b50fca 0x202c1a288ed10ba 0x152c28c84a30a8e 0x122457f883b0206)))) (q (q (q (w 0x20c43fc83070406 0xc1e44387e48407 0x178228cc5bd08f5 0xe2c32f45478ba2) (w 0x221605e81148a93 0x158a1f3c3e700fd 0x15045f843e587ca 0x11cc5408982910f)) (q (w 0x14ac29682ef0af2 0x14a402e81fc91a3 0x243c3c541fd8a56 0x23ec4ba478b8cb6) (w 0x2a41d848d78182 0x29be4358b4c949b 0xec2580c38b1699 0x31e258ec4050022))) (q (q (w 0x8422c4b27896e 0x1b9c32e80bb0236 0x23e2596c6dd117a 0x7408a48f98632) (w 0xe942d94b2f8232 0x2d1c33f43a583ca 0x14cc2944b3d986e 0x17451b4b5389de)) (q (w 0x840ac4a378806 0x46c22c84530082 0xe0423d4b5d822a 0x19e43504b6586fe) (w 0x2f0423d467986aa 0x18442dc85c30bba 0x185c33c832f0c1e 0x19e624285570972)))))) (q (q (q (q (q (w 0x2da624586210a8d 0x2ac25b5c5330a11 0x92411a899905ee 0xd14345836f06d6) (w 0x1a2e53a815a85ef 0x25f2558c48b1575 0x12ac4bc4b718c46 0x65c5b84b7982e6)) (q (w 0xa2e159828a96e3 0x7fc5ef80d91521 0x16fc17682ef04de 0x122c31086470bc2) (w 0x17ac2f4820c81b3 0xd9420888a884df 0x23b417885c5184a 0x72c1094a91868a))) (q (q (w 0x2e36159829296fb 0xdaa5c8c5710b19 0x17825cbc19f14ea 0xd7c54b4b9f99be) (w 0xd7e0cf832306d6 0x22225d4c53918b9 0xc44aa4889890a 0x1b8e15386e29757)) (q (w 0x8644a28073145d 0x282a5d6ca7103e6 0x194c47b8875114e 0x229e05a89850caa) (w 0x2d8a48ac5411229 0x269a5d8c4bf097a 0x174458549a78a76 0x8c40db81bb044a)))) (q (q (q (w 0x128403a82a28377 0x6dc0078225042a 0xe8a115c22b0372 0x19e438a87a90d4e) (w 0xc44007828112de 0x1c5435389368463 0x8c4578827b0b1e 0x2438e87190aae)) (q (w 0x8c61888013001e 0x12241188c770f59 0x4c00780090d76 0xa8e44386ba8463) (w 0x3c00482310db2 0xa8a118c4890026 0xa8e00780090026 0x1ea42108337048d))) (q (q (w 0x155c188800f0cf2 0x9ec1408af0848f 0x8ac29f87ac8747 0x1e441d1850f048e) (w 0x1c7438c82a30f76 0x1b0424481bb0e4e 0x8ae00780090026 0x8ac3d885390a55)) (q (w 0x1c9c118856f0f22 0x1b040de81b90376 0x6ee009800f0012 0x1aea115c5390d75) (w 0x7c35d42318a7e 0x4c004800f0f6a 0x1d540dd87a5048f 0xa8e19b87188377))))) (q (q (q (q (w 0xffc1d1c39b0779 0x12860be873887ff 0x145a33cc0b31079 0x114a28bc1e50742) (w 0x1ee435f471d8882 0x186444388dd0f76 0x65c3d480170632 0x1d540dd816d034a)) (q (w 0x5e009800f0012 0xe5c26284a308f5 0x88421082c70dba 0x1eec27685570716) (w 0x23742de85410d7e 0x6ec30c8bc50bca 0x3c00487550912 0x2b4439c42c78026))) (q (q (w 0x24009805f00ea 0x272409a4739801e 0x1bc44cf890f0e72 0x1afc2ab838b1602) (w 0x189432388dd0f76 0x6ec00b82c70f52 0x2412386e50912 0x1aec3aa800f0026)) (q (w 0x5e00780090026 0xec2123c3b10905 0x6c35d42c7880a 0x4c30c8ca10f4a) (w 0x6ec3da800f0012 0x5e00b87950eaa 0x1ce60de81b71389 0x15aa062c0c518d5)))) (q (q (q (w 0x6dc11285050e72 0x1e42112c231037a 0xf1413d805f0426 0x155c357870b0b26) (w 0x10840dc81b70442 0x2400986bf0716 0x156c432483d801e 0x173c1124937870e)) (q (w 0x240098587044b 0x120a41ec83d001e 0x27fc61c496f8212 0x2f445d871a938b) (w 0x116c21e801b17f6 0x243da81bd0372 0x23c245dc013001e 0x14e4393871b017a))) (q (q (w 0x121439285e50ba2 0xe2c2ab88bb0dca 0x2441e87a90c4a 0x1ec245dc013001e) (w 0x1d5400b83010a72 0x20f43d487911176 0x3c00480130d7e 0x3c0048587044a)) (q (w 0x121445947558026 0x138a45dc83d0f52 0x8ac45d48f187d6 0x297400780090026) (w 0x6e600781b9037a 0x327c3d2801b0a85 0xaec3d487b50de6 0x1bb458041bd8ba2)))))))) (q (q (q (q (q (q (w 0x161c0de422b8e52 0x6e60dc84f3107a 0xedc38c8aff06f1 0x20f43d481b90e4e) (w 0x1d5436081bb021e 0x6e600780090026 0x161c0dc82250f59 0x6e600780090026)) (q (w 0x1c7a0dec48508f5 0xdfc23d848702f2 0x89625c81b90702 0xf5c1128181190d) (w 0x8960dc83cb07a2 0xde656f83130c7d 0xdfc0dec4b90379 0x254a376c1b90702))) (q (q (w 0x884118c93d0462 0x8941c1898d0dba 0x161c1eb83cb07a2 0x321c2e881b906fa) (w 0xf2c1eb83d10dda 0x26fc38f47558372 0x13223dac4890f5b 0x232c3da847b0946)) (q (w 0x1c9c18883570d4a 0x8941c0837f0eaa 0xf5c1e886ed190e 0x1eb2112c1b90796) (w 0xe041bf847f0206 0x1ed43aa87270372 0x89415187550e4e 0xb6c0318aa0844b)))) (q (q (q (w 0x1a5408c8b2f1642 0x2ec31842a38cae 0xc6c17c447f815e 0xdfc4b742f9855a) (w 0x14fc4a9431b8702 0xb3c1918d048d2b 0x2212376c0ab016e 0x28e4084475582f6)) (q (w 0xdfc23484a30906 0x2ca430c810f0702 0xf2c1eb83d1044a 0xdf42c382310372) (w 0x6e41e583d707a2 0x39442d41098706 0xc6a118c4a302f6 0x314218dc10f0372))) (q (q (w 0x1b9c0bd80e50dda 0x128c11884c50e4e 0x89459487190636 0x6e41e583d707a2) (w 0x88c0d4431b8842 0xbb42388b1b0c22 0x177c18d83451582 0x161c08485c50bc2)) (q (w 0xf441128b290c32 0x4260dc83cb07ae 0x128c06d816d10b5 0xd1451c82ed06d6) (w 0x2f44d983050c32 0x1c64118896e8353 0x16fc2e887270352 0xe041bf81090b72))))) (q (q (q (q (w 0xf441128b29021e 0x4260dc83cb07ae 0x1afc0d4c4a308d1 0x2f1424485cf16ca) (w 0x6f464381091916 0x2ca41c0837f0c32 0xf2c1eb83d1044a 0x171417641098372)) (q (w 0xdaa118c3451472 0x1c0218dc36f13d2 0xc6c308437d816e 0xc5c0e08cba8637) (w 0x1a7400f41c194a6 0xf2c1e8810916c2 0x1782084c1b907ae 0x42435d43818916))) (q (q (w 0x8ce21082328213 0x118a1e5c4b30151 0x2594549469d8b5a 0x84a376c43d089e) (w 0x16ac01e470183e2 0x164560403d8b5a 0x17ca38cc2ad15da 0x34437247ad807a)) (q (w 0x3fc68647b58192 0x3ec07f86e4907b 0x1b403986e490b7 0x24f605680029177) (w 0x99627682651691 0x25be21e89c510e1 0xb164d786390589 0x26be47b88811995)))) (q (q (q (w 0x10f446bc31911ad 0xaac2b68444938b 0x21ac414844e8557 0x18c1084445917a) (w 0x188c4d3421180ca 0x20a64d786dc8adb 0x28aa144c28914e9 0x4624e4c4a90832)) (q (w 0x26ae03181e51356 0x103620684110901 0x27a603180470231 0x29aa4ffc317171d) (w 0x28c0a94a2b8752 0x12540a24a5d813a 0x554194815a828b 0xc540c4835c82ab))) (q (q (w 0xca631087a08313 0x12562e784ef16d5 0x2d4a535c4890c75 0x2d2a550c4ef1772) (w 0x79c3f4461b8c36 0x85c017873d050e 0x1f5c1a482e90f7a 0x28e43078b1b0fc2)) (q (w 0x1e542dc85bf0b9e 0x41c08287270bbe 0x1794244875908e2 0x1e5c55e8464842f) (w 0x1ef2143c0ed10ea 0x10ac5b143498c8e 0x14fc10244658862 0x22ca102c6170f7a)))))) (q (q (q (q (q (w 0x8ac2fd47278916 0x22ce4e981888f2f 0x2e224e9c5190fb9 0x6a55ec99b0b5e) (w 0x1f7456fc7bd0fca 0x28f651e860c95e3 0x22ca585c4b915e1 0x1ddc14085571026)) (q (w 0x1f5c0d181990e7a 0x1f842458c3f09c6 0x2c863f48b0b040a 0x1ddc40982811165) (w 0x24440d181990e7a 0x8143f085570986 0x182c20484389167 0x1e641f5840b0b72))) (q (q (w 0x2c8458587e91166 0x298428d89d28873 0x1f842058b930c16 0x10ac24585e5040a) (w 0x1e6421c84650926 0x2c2c3f48b211166 0x2e12102c6170692 0x1634451870b0b56)) (q (w 0x9d411a43498aae 0x108c4fb893884eb 0x10e6244849a8857 0x1192249c19b170d) (w 0x119627184e90966 0x1274593849f16c5 0x2622232c19d08ca 0xeba259c6250972)))) (q (q (q (w 0x146e212817782ee 0x228e30b8a3b0f79 0x228c28c80a9177d 0x12cc25c86f30b7a) (w 0x22243de44b3890a 0x169c12982749113 0x2eaa13ac2f50b52 0x74c282850907e2)) (q (w 0x169e03283c487e3 0x1bbc451c1bf0499 0x242488c9151167 0xbc40ff8969009e) (w 0x10442cb825100a6 0x18345ec85df046a 0x16fc15982b50c1e 0xda457a83670b8a))) (q (q (w 0x186414e89fd06de 0x1f82029c34505be 0x16e42e7860b0352 0x54621e81508353) (w 0x3022128c9590989 0xfb45d84597959a 0x15dc5bb8b0d0a6e 0x12cc3ef86190f2a)) (q (w 0xa2e14583688c17 0x1f54033842316cd 0x26f4249816b0e7a 0xa6446e85410ea6) (w 0x1f7c30c817b0f7a 0x5ae57887950966 0x1664316caa50c59 0x1d6424481970bca))))) (q (q (q (q (w 0x2bc430c879502d6 0x18b60cb862c82d7 0x128c34d87ed08f9 0x164c4eb85af0e2a) (w 0x1cf4213817f1596 0x1f7c19783410526 0x16f423687d50966 0x16fc24485e50086)) (q (w 0x2f142e787e10aae 0x9ec0b587e915e2 0x5fe3ca86190c5a 0x18341b5826d14e9) (w 0x2f142dc862d02fe 0x2bc430c8795032e 0x17745f9847a82ff 0xd0630785b90b86))) (q (q (w 0x1f84213c17b07a9 0x5fc3ac87bd11ba 0x12cc3ef816b0fd2 0x2f120b5c61915e2) (w 0x162c2b787590352 0x26f43f084210692 0x17c488417f91ba 0x1d6428e8b150d92)) (q (w 0x221c3f1848909da 0x26f40bf87e90c16 0x1f7c30c88dd0fc2 0x1ef40b587770966) (w 0x16ec2f1416b95e2 0x188c55c417f9812 0xd2631184068353 0x2dba203c22b0f59)))) (q (q (q (w 0x173c60b446d8b62 0x2a5c1448abe8967 0x177642c84ce8b17 0x182e03280631361) (w 0x100e2018a371305 0x21ca307c1810fad 0x102420287159116 0x10262448af0880b)) (q (w 0x190a09ec13d06b5 0x189c034435b8346 0x1260248ba68c4f 0x113a1b6c29d06d9) (w 0x1c45954643870e 0x2ec0ac844e8fdb 0x155c537870a90b3 0x63c43648738f8a))) (q (q (w 0x17b62f68b9290db 0x33941ae833919c1 0x288219cc19116aa 0x11bc30942fd85fa) (w 0x21ac4408b4e9223 0x155c2c6870b12b3 0xd41f983949313 0xe2c2ab893a806b)) (q (w 0x24f249dc86b117a 0x924510493d8172 0x27d408b49d385ea 0x1d8c05a878093af) (w 0x98e287826293ef 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,10939588632),(13,92915846799412),(15,11342266455),(23,1044931881915957381),(26,1613965),(29,824253301151514774),(30,8255275109),(33,9445602253386978402457),(36,108210298300759652438523911),(40,140753864810665),(41,72844901899251558793887889),(43,126457663250575),(61,756695457309204614),(64,59243416400319521383055493),(74,7674566190327676338225),(77,126033542186047456325828627),(79,1491011),(84,999917878962176135),(98,34156213124694392430788640),(106,3210039749337942302745),(108,72846267147465847722942614),(132,80273342496881),(134,117659959222405),(146,6678505071188846551193),(150,67103352950413652806238343),(155,972895731106242695),(158,1961808312599591982328984910130102997335431627655092420612),(159,127006949040225),(160,1974501),(161,233650919079944),(162,121508518387858),(166,34156213174253781957345348),(167,62870636581021727692275848),(168,6510272537),(170,544751652366511396798814388364),(171,66498484090639526938230929),(172,3911083585281550499844),(176,436896996302168089),(180,8560329705973257412743),(181,12953485364),(183,369311114040885268),(184,59485042142221567771490247160344133636),(187,2951785310313561333768),(191,1071984270166917217),(196,1441187618107924497),(198,1261043631469543441),(212,132506655064257),(214,1842008535035191302),(215,7969754636150751002757),(216,548888),(217,208914457567285),(218,16108069005),(220,1335409),(221,12886237208),(222,123709488251078),(224,14020912666833674739757),(226,3023169),(227,1315106069726666756),(235,8707908163811694452869),(237,604186074354943536044875022504),(238,9003038032051945513128),(239,574473093641755076055350427813),(243,508962287592349713),(244,589386673847065438610858665177499052711982),(246,262474421489161483201370275844),(254,71939646596776408078729384),(255,1035923583082487942),(256,1035927981531652230),(257,7181353014),(258,123707138973748),(259,111229698831740012277276752),(261,508960088569397265),(262,34156176199688194714189870),(264,1022569605905532871670086443017),(267,77379812712961005692575796),(272,27985322085),(274,7932757550916841644097),(276,3579091724402780667936),(277,209464213692517),(279,508963389520224309),(280,1153043563351040150),(281,62129185759302),(282,102266259734690),(283,423386198091161653),(287,93098061459255695694307332),(288,229251731570733),(289,13577312588992682000429),(291,69521425950599287017750662),(294,195719848542244),(296,549492487162036284),(298,8744747577974843482260),(300,1657386790648406055),(302,1477234008655077393),(305,7261379967809664439706084396597314),(306,108210667235642776568061984),(311,4538408008819061309486),(312,194071386431556),(314,633898146454972586095898132642),(315,131957436235919),(323,1022608598670675382811293573145),(324,7121294490099111927953),(325,633898145016045481903590367394),(329,869296994543485073),(330,1035927981732978822),(335,508962289740161049),(337,69952773377026010453851045877095014422),(341,56830784629256405100430172050558476307),(347,15503777959),(348,8560316177025856176152),(353,30528992813381748808515604),(354,32988905898004),(355,126457864577158),(356,9002826355171669549204),(357,103366241058964),(362,7121294493398921978018),(364,15570837685),(367,1974503),(369,1035946675980648595),(370,574461608957117673024051617928),(379,77379849678512244909162656),(380,7121267470701176307860),(382,860284847150874779),(384,127558449897625),(387,14020390286111949029483),(390,202326246514785),(397,77380513720766502276448416),(398,77380292440922752221110441),(399,851279847053607069),(404,132506520920280),(405,508966138030858257),(409,1783483730917580844),(412,53171270007002193323556708665327484953),(416,633897844481835163610961658030),(417,869299743725289634),(420,132505648242857),(423,134155922579625),(424,111225344855139287015350305),(429,8302007703607811686545),(431,633899052891015321642851385501),(432,127008962420905),(433,8560329682332482322582),(434,137454926962878),(435,8486358058452854882472),(438,77380144655278989489971345),(441,80273342496835),(443,9224407970883822756002),(444,1000352269977598010409685016608),(445,11806425149670294937632),(446,3025410159221038825489),(447,896305396087570564),(448,140753864761497),(449,124804368744580),(455,30830043577577798159638532),(458,13691822212),(465,1477237307995709508),(466,463918594066161671),(467,812187196989031197201966596121),(471,2951785314162053398536),(472,126457663250566),(473,16175128802),(475,35737819324441),(483,15053020595190753755202),(485,8302021240249378291847),(487,8486358058453056209064),(488,932334193106534532),(490,62129185759264),(491,986377388634980484),(492,67077457879122),(493,186923755388948),(498,13429734148748914237484),(499,9887945740058032709636),(500,8560329677933764706449),(502,9445818464106941358256),(504,73753330478608783041175685),(509,1657386792527716423),(511,13209345994085242626116),(513,1085494519158980814),(514,9445732883618252595407),(515,7248601189),(516,119309092462644),(517,16376406169),(518,1076479072627450006),(521,68009198656822388467171476),(522,9445863475360914858144),(531,62129185759257),(532,77380144799408473029337248),(533,3578961101869296025617),(535,77380144799411770892746909),(540,1099005317101199513),(546,229254952943652),(549,119861130453138),(552,29319919505397767492337684),(554,56630687506452),(558,6288121451134050686827150770102322),(562,633893310161429836368423559220),(563,128104446951526),(564,62129185759326),(565,10330424396850718212115),(566,1715930838434734148),(570,1612420065151172678),(571,69521167678161807717236870),(572,14966907031),(575,1823994134646661126),(583,186923352809492),(585,9445818439364976550033),(586,127008962543780),(587,1099010815800647895),(588,549492485215731741),(589,134155922505897),(592,5387097861545668386849),(601,17181761765),(608,123160269340877),(611,5192774756585937829556234781638676),(613,53332152950806),(632,188022998622263),(636,42540184500304882106864417538592448665),(637,1085473625216401568),(639,77379812613877415105822880),(641,756683909819277361),(643,1062977070777794724),(645,1044928031409627173),(646,3800421137435417001991),(651,1612349146650828807),(652,1103503968993730758),(653,4169270419178391740424),(654,186923754954777),(655,968374537145360519),(656,5071206587893929989214439466221718),(658,1062977070777794597),(659,67076048199709),(664,3911115115426409390098),(666,73753035317191153592598660),(670,9003096601389706879145),(675,17181638837),(676,508962289807171613),(678,107605171299158485925003268),(679,134155989688536),(680,1878056573977665561),(681,22817841243),(684,1603343596529541197),(687,73753330478608783041462404),(689,13429734148748914294828),(690,69519950026403262925840521),(693,131957301805228),(694,16175112385),(696,279808000370424893023302664236),(697,13577312601638340788271),(698,1648379043718479918),(701,8892375605650314944687),(706,1080995317645164718),(709,77378373722796522057474193),(715,9445804950009457131617),(716,1085495616254386338),(718,123159866687513),(719,2150098843603384418180325745795078),(720,9003056068993060470933),(723,1477224662806241285),(729,3800421130838347137049),(731,140753059455191),(746,277331515939669825596911108140),(749,463924093772251201),(750,3579028655863706599444),(758,9445813956108596502734),(759,4169450604948015718429),(760,62126769414176),(766,9482725463602595774642),(772,8892357586853020754101),(773,1787965337627672585),(775,864790091011620897),(781,8892375605650248040624),(787,19948161548430509430849540),(788,15504023759),(789,1751958533056086060),(790,9445602257235269099673),(791,77378373754332164943773841),(792,1823994134176776196),(793,1842008532686258180),(794,9924825742699498405954),(795,1031423831812808851),(796,4026949652),(797,15571026101),(798,22885007420),(799,14905446628856175190060),(800,56630687481876),(801,22817685581),(803,132506252026009),(804,9482657902458339401864),(806,15089733919008555704326),(807,140752857768105),(808,9445818460804647592017),(811,3449113),(813,3514649),(814,3547417),(815,4169419078101356683293),(816,3416349),(817,463918594737479709),(818,3547421),(819,125351909523523),(820,3547423),(821,117277168147358637894082564),(822,3252517),(824,3350821),(826,3252519),(828,1787965339506745350),(829,14942340130748496445506),(830,436896998114205718),(831,1783483730447679532),(832,1819512527466643500),(833,15089945617330784911409),(835,229252201357332),(836,186922815430681),(837,544751954376560335575319740556),(839,3547445),(840,9445602263832338890897),(842,73753330465096333415448745),(845,3547447),(846,1540298698364862486),(851,3547457),(852,436896998114205751),(856,4169419061608480645128),(857,3481929),(858,1481740908830965798),(859,1040432131183288470),(860,1031424932129874068),(861,92368775725188),(862,14610298737421724516418),(863,1026900988382969956),(864,864771401797632064),(866,105015642783906),(867,1031423832416747653),(869,9445858993754741653703),(871,815249950523097250),(874,141302680043584),(876,1080944183911415920),(881,26296424243129542303227924),(882,963850593599782998),(885,229255422976068),(886,56630687957060),(887,3481957),(889,16376406231),(890,3800484190579985793032),(892,208914457518133),(893,3481959),(896,6752301057431852613767),(899,15053466460350761779266),(902,1013431426018943123),(903,3481969),(904,972865490711134341),(905,1099010260742307936),(906,77380034105433231889916102),(907,55012803184930330922893340),(908,106115154485383),(909,1035908187637710950),(910,22817177619),(911,684627416702812184),(912,1008886589873487968),(914,140753864761559),(915,15571099801),(920,3025572288807624163345),(923,391851654850732082),(924,1099005867796832419),(928,1130525566757953671),(929,62129319977047),(934,1441214007528112173),(937,596757225045675537248810188957),(938,1261061225534660630),(943,11363649242107861958661),(944,124833028320454756947910681),(950,1855536378629718081),(952,55531176329224),(953,56631627538454),(959,56631627538487),(965,1932092070575652884),(967,32040297616812779986280454),(969,1400667314545934356),(971,59380540940348),(972,9445746397715199426713),(973,127005875314838),(974,53332152950839),(975,57430728741723228793978967),(976,140753663467736),(977,140753864892585),(979,1441256888481579040),(981,56631627538457),(982,25502253157),(983,463918594066161684),(985,134156593725633),(986,7896021699202881994838),(987,824256599887724694),(988,508962289740120096),(994,1657386792057839633),(1000,11073888357),(1005,1261055728781828116),(1011,1612356293946564646),(1014,62870636635070971340005509),(1015,1396163717603188789),(1021,1860039978256965687),(1024,9002835366219214913669),(1030,14647106643980540108804),(1033,98966516015165),(1035,127008694272169),(1036,73753035317191154062360708),(1037,3210012724991399206932),(1038,7584129106),(1039,3210026235790281318420),(1040,11806353092076257116189),(1041,824251101054427268),(1042,1540287703919812690),(1044,194067829268516),(1049,193520556580881),(1054,824258248953766023),(1058,208915397091357),(1061,186923755429908),(1064,123156577378391),(1065,2398346975799809384470),(1066,1540287703718486098),(1067,12618036870511105556559),(1068,841831266126312761059977633798),(1069,7896030706402270937174),(1070,104465887043734),(1071,4501442454830394376221),(1072,846776247090651269),(1073,127555161366691),(1074,208930027176004),(1075,7584129060),(1076,106115691282594),(1077,3416421),(1078,1261061223655587857),(1079,1540284404713701401),(1080,1387141674270367769),(1081,4169428086949878964241),(1082,3383639),(1083,119687825583426245176467500),(1084,3383607),(1085,2547993),(1086,18740379584583234373206036),(1087,591805464999363113123472277638),(1088,3416445),(1089,508960089374687264),(1090,1261037034869563414),(1091,16175005865),(1092,1085491219684294708),(1093,140753462083795),(1094,66498963579883003948712076),(1095,824256599484965011),(1096,3468379734762661847065),(1097,3911115110478472429574),(1098,1396149973036736534),(1099,633894820470041541673359917224),(1100,22817726484),(1101,19647332212727234408218646),(1102,140753931976926),(1103,188022327394359),(1104,3121521),(1105,195724143534178),(1106,11363464594523139842073),(1107,31133049881308641494245398),(1108,1080995317645164711),(1109,3210012722242485690388),(1110,188571747647508),(1111,3121473),(1112,874016801191287238682191536137),(1113,233657294692450),(1114,3121461),(1115,70126220951324678992216199),(1116,436900846405025812),(1117,7895967656007152246870),(1118,3416405),(1119,53332153073719),(1120,1878030185027371028),(1121,228704928792608),(1122,8560158547195238596744),(1123,3579091736498885148704),(1124,8560329705973257527465),(1125,3514721),(1126,446468079719961639672241948649216935002116),(1127,1612349146651181143),(1128,596757225156504635872403407014),(1129,24785488329527494355091468),(1130,123314344715807602564980802),(1131,45083533918237),(1132,1387144422915194909),(1133,391848905400557593),(1134,17181745321),(1135,869296994543542434),(1136,1031424932129742981),(1137,140752992379096),(1138,262470492037476332793191841836),(1139,824256599686299783),(1140,1098981675319402643),(1141,57732960210173972947640468),(1142,106115154460822),(1143,104465886789779),(1144,77379554490087315038904480),(1145,1098981675453816980),(1146,105015844151461),(1147,3416373),(1148,3579060193707361017881),(1149,1535760461839351828),(1150,2924885),(1151,14020011940308916338708),(1152,463926292459585556),(1153,8781695141206178586793),(1154,131403921899695),(1155,2089330854743483207648287756910617),(1156,8560329705973257527431),(1157,1909563628957499421),(1158,436893148883714068),(1159,3514709),(1160,9224444012877531635902),(1161,7895931627206777421888),(1162,1085473624411111560),(1163,8855256872091726307348),(1164,127554691555464),(1165,3383655),(1166,2941285),(1167,8191327264456335212694),(1168,1085473625350676640),(1169,15571132632),(1170,1085495066498506915),(1171,2398355982999265525792),(1172,1860016886029533206),(1173,3121509),(1174,20737638460),(1175,208914793406524),(1176,31133049957879183424544806),(1177,1873559574641508400),(1178,9224471039422762541239),(1179,208930027216973),(1180,1261043631469527057),(1181,229255758520340),(1182,14499438108649850052614),(1183,27984953404),(1184,7969714102104837128325),(1185,2531609),(1186,8560113501852780404871),(1187,3449161),(1188,436893149018226720),(1189,436893149017931784),(1190,118760209309846),(1191,27985395772),(1192,4169428084752600719442),(1193,73753330478608783041462468),(1194,8855504636049311998088),(1195,26296350433634148407255060),(1196,1878060425019949116),(1197,549492486222348320),(1198,1387141674270367780),(1199,114861087454136391097090084),(1200,100617461989524),(1201,3514711),(1202,2793801),(1203,1396149973036736550),(1204,13825794191),(1205,127008761045161),(1206,391851654850732085),(1207,3210048753788418170905),(1208,134156593717473),(1209,869283249036984348),(1210,186922480082973),(1211,17181769909),(1212,3579091724402914983968),(1213,486442091439161376),(1214,77380144655275139454468253),(1215,1040457421293019271),(1216,125357211033664),(1217,117661570228358),(1218,10330469431197724491796),(1219,140753059487960),(1220,4169459612148075888700),(1221,19647332235247982129446932),(1222,193521630584864),(1223,100617462005910),(1224,549492487161872416),(1225,9445818464106941382829),(1226,1130526666739335374),(1227,77380144857964065150599372),(1228,138000387637410),(1229,4501491978483175751712),(1230,26297162157928486757777430),(1231,3514697),(1232,22817841172),(1233,22817841234),(1234,98966515687445),(1235,17181843685),(1236,3121493),(1237,31131869222122384531832839),(1238,208930026782740),(1239,229252201357348),(1240,1787965337157812228),(1241,4026966036),(1242,1062977070778040516),(1243,56631627595863),(1244,92369446961173),(1245,231461560320068),(1246,125356405727284),(1247,4362510361),(1248,125356539945014),(1249,1441249191900200992),(1250,47832312987677),(1251,8523413693229625057431),(1252,3579060206902641426454),(1253,1098981675453816996),(1254,1026919681556774933),(1255,124807321936022),(1256,14647012062339038109700),(1257,105016045478050),(1258,71939646596761015184359593),(1259,10330933365181262250004),(1260,819738699427659829),(1261,117657945956485),(1262,436893148883714056),(1263,105565197238297),(1264,227056332455986),(1265,188022327492615),(1266,508962289740202016),(1267,2924873),(1268,1261029338288168967),(1269,1098977826827509908),(1270,1387137825643986969),(1271,2695449),(1272,391858249705660436),(1273,27984953364),(1274,92368640614409),(1275,7895909108658213396501),(1276,3579028655863706583048),(1277,864776896871931929),(1278,77378373722804218773086353),(1279,28317776302989068702985371021802828290036131315716),(1280,3210048751038095368212),(1281,59380406566972),(1282,1153056210754740407),(1283,369312763308326932),(1284,18858262548),(1285,1540287703248683030),(1286,7969808679346279424133),(1287,193520556761153),(1288,19647332181193240051105812),(1289,1396151622304055321),(1290,391830761445179412),(1291,228704928849985),(1292,28790259732),(1293,27985395820),(1294,134702926586006),(1295,10330415389651463372805),(1297,235299515310100),(1298,194067829268500),(1299,12752183459),(1300,228706002673696),(1301,8523409190731657134287),(1302,2951794321361308139528),(1303,574474000446768720772995268740),(1304,85772108734599),(1305,436896997174681660),(1306,96718234826099057001496593),(1308,1153058958460068023),(1309,140752992272553),(1310,633900866833147069645318258832),(1311,3579060207451256389661),(1312,140753059373209),(1313,972861642084778017),(1314,3557179421),(1315,963854442091814998),(1316,193521630584926),(1317,7969961813278951940243),(1318,69521425955105635693084871),(1319,454916894517370940),(1320,119308287156310),(1321,1711434936193818669),(1322,1099005314953715862),(1323,864776894657568821),(1324,68915486783289988125179969),(1325,549498533670461469),(1326,6936696433976968110220),(1327,187472101801992),(1328,7584129111),(1329,134155519844545),(1330,193520556818497),(1331,123709488111797),(1332,1044962120431952038),(1333,127557778710681),(1334,1013430327178879174),(1336,1040432130579177619),(1337,77379554359460933263442077),(1338,869298643609600157),(1339,3025410157021814226952),(1340,12544812896396155289620),(1341,33249260460539738727956502),(1342,24181099080591836279111688),(1343,131951059804241),(1344,109413689344135),(1345,103366240018453),(1346,3984951637364395507720),(1347,1860043277261791270),(1348,9445602261084633686176),(1349,42540367044456616580621494082619105414),(1350,436900846404632596),(1351,886437310006136227576350040162),(1352,1080990367359623318),(1353,1477237308465479748),(1354,18135916674775919785852948),(1355,77378373722804218773110941),(1356,1035907085978312785),(1357,7969961814378463568008),(1358,9482671416006134800534),(1359,16174571622),(1360,130857454854373),(1361,8892375571561427640456),(1363,77380144799408472357863581),(1364,77379554476576516559077533),(1365,1711434936194211900),(1366,23019012164),(1367,193520556761120),(1368,132506655137945),(1369,13134568224771730079753),(1370,69521425955105635693084806),(1371,15504023768),(1372,140753663484120),(1373,132506655138008),(1374,32643395485580735895830550),(1375,77378373745326065200660625),(1376,106115154460838),(1377,8302003195060381991048),(1378,126458199326803),(1379,1080981565830127687),(1380,8486204919017993150497),(1382,140753462124734),(1383,124807187701924),(1384,1477242804748034056),(1385,124806717800596),(1386,1153058956312453295),(1387,193520556679200),(1388,1013428677844189334),(1389,1153027618216861757),(1390,1040432131183132807),(1391,12080308276),(1392,100617462079638),(1393,906280311750288469340425928742),(1394,1013428677844287638),(1395,19647258416744840498020384),(1396,824258249155166358),(1397,1612345298226176038),(1398,106115154485398),(1399,1153027620231053345),(1401,104465887043719),(1403,215421516141055859897210675204),(1404,1085489568940392610),(1405,9445818455308029493410),(1406,11438134369258574372886),(1407,1843415),(1408,195720318345317),(1409,103366375415972),(1410,1396163717603188774),(1411,1585329197751476249),(1412,103366241173637),(1415,208915397091373),(1416,306262368525139988),(1417,306262368525123592),(1419,1878104410854039620),(1420,193520556793888),(1421,9445732865473827405986),(1422,1035947775090065607),(1423,77378373745327714468077713),(1425,153933775577107),(1426,279253415614423060),(1427,77379554463065167384281233),(1430,194065949990917),(1432,1396149973036711961),(1433,1603343596663906372),(1434,9224444015624163000482),(1435,25502244924),(1436,3113067),(1437,25501859899),(1438,119697677108554466792423456),(1439,8892330548760434614434),(1440,1396146124343336982),(1441,14020966683638172590112),(1442,27985223757),(1443,25501900859),(1446,1603340847884836932),(1447,14021128836867009577020),(1448,108312969494662),(1451,1261043631469543432),(1452,1085495069048881318),(1453,999917878962077719),(1454,841883855432492677154583289876),(1455,2271899778577775274351287710793772),(1460,132506252124313),(1462,29318960026977715433381896),(1464,8892199938872273248409),(1465,193520556695584),(1466,100617461145637),(1467,132506655113313),(1468,3579060199205523390493),(1469,2150158270771006118244576951386156),(1470,6494033129601170997381),(1471,9445602263833278390417),(1472,229260321923140),(1473,229255758520388),(1476,19647332235249081641074710),(1477,25502253147),(1478,7121267469601866006673),(1480,61146779985817524438604509915531132972),(1481,9445858997602965242062),(1482,508960088904695816),(1483,77379554359468629844836509),(1484,1153058959735111855),(1485,134156593725656),(1486,186922479886361),(1487,1153040264614830246),(1488,195719848542285),(1489,1396151622304153625),(1490,11437445232199360462895),(1492,1040432130579267720),(1494,70126220757662197494333593),(1495,1441205211435089980),(1496,1004420928095289396),(1497,1873515038850072596),(1498,27985223762),(1499,186923754921989),(1501,130857454854370),(1502,1711434935858372661),(1505,1153055661200564440),(1506,140753864679577),(1508,9002857884217955819673),(1509,16376406232),(1510,127008089899108),(1512,869299744128016546),(1514,15369773209),(1515,92369446150165),(1516,16376332481),(1517,16175136949),(1518,3579091736498884837398),(1520,1540298698834763798),(1521,4169419078101356781621),(1522,30830043577577798159613956),(1523,8191327264458147291289),(1525,262463237744553761983627837444),(1526,1747451633954234372),(1528,16175136984),(1531,8781695141205171814550),(1532,1612350795918622799),(1533,8523413693228685508742),(1535,972865490711117959),(1538,3579060207452061868061),(1539,756691059329900678),(1540,1071984270166999137),(1541,19647332235247982129446937),(1543,129757876101316),(1545,77380476804772451549896882),(1546,130857387728993),(1548,1153049062989807768),(1549,33249260510085932839911446),(1551,10810269458237556883522),(1553,9445602263832808669344),(1554,137453853221054),(1555,1477242804748099601),(1559,72846082459332233862955144),(1561,1031423832416821381),(1562,436899197472735254),(1563,1711543784623677472),(1564,12617964804669589348377),(1566,1387141674270367764),(1568,436886549196644374),(1569,10330613566177009647636),(1570,7969754636151019479173),(1571,1441187618577842208),(1572,119860593524904),(1573,1585320400517308441),(1574,3210048751038095400985),(1578,262470492037476332792856092678),(1579,8191327264457945718919),(1580,999919528296767638),(1581,1441187618913443865),(1586,1008892088639291413),(1587,108209708004949294739537943),(1590,27985068100),(1591,1040457421293019305),(1592,1387141674136125469),(1593,180333933281348),(1595,15369699497),(1597,3468379729263694389268),(1598,972895731106570390),(1599,1013416029299327124),(1601,36875853429412795251048468),(1608,1098994319703179412),(1609,15101264053),(1612,860217767545217044),(1614,193524851810384),(1615,16376463585),(1616,140751918243993),(1618,16376537320),(1619,16376537257),(1622,819754098428919829),(1624,999917878961954963),(1626,5838905373),(1627,8560329705974398263431),(1628,119687567288493311217205314),(1632,1040457421158785193),(1633,1531349227832754200),(1634,11437373172956055117849),(1635,92369446248509),(1636,1008905282778824725),(1638,1441187619047645232),(1640,1540278906819895303),(1641,134152566628500),(1643,1603338098971279396),(1645,193529012559937),(1646,98966516727829),(1647,134702926586022),(1650,11806353092076257017881),(1651,7969754636150751002769),(1655,1603343596529418276),(1661,8264848494286016135264),(1662,1013416030373167261),(1663,1013398437112578076),(1664,1031427681043259561),(1665,1153058958460182727),(1669,6678405983748827086872),(1677,1324114369768120326),(1679,1842008533156143110),(1683,77378373722800370482389145),(1690,1013396238090027156),(1691,15369773225),(1694,594281345004011761899538546821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8a42fc18b10bd 0x38c4d84a2180ea 0xbd447940dd81ba 0xbd4053885c85eb) (w 0x2172050c5d30142 0xbec17f88f3013a 0xab427780a10b9a 0x94c4e540a18ba6)) (q (w 0x7dc11a81d50a0a 0x28400985d309de 0x29c156888e814f 0x141412982d285eb) (w 0x8d2129c5d303aa 0x14ac17a8253120a 0x13bc00980a1014e 0x168436340a1855a))) (q (q (w 0x22da053c5d303b2 0x94e15684ef03f6 0x2841298a2f0d75 0x28615684ef014e) (w 0x2422053c1090db1 0x1ce440c4253875a 0x13bc0508009036e 0x6e43dd40a18ba6)) (q (w 0x6e607f8adc836f 0xb4e15689eb0f6d 0xbd606580d3014d 0x295a050c5330141) (w 0x181c17942fb8622 0x5f43a342f38b9a 0x2914060863885ff 0x18e652287808c0f)))) (q (q (q (w 0x29143ba46c78fba 0x1e344e288348db3 0x14cc1b18a808e73 0x303a0fdc05b03f6) (w 0x23921b1c3f707e6 0xd5c2fd825b07c2 0x96e61b8b4706ba 0x2a821f0c1a7164d)) (q (w 0x346c16e43f38a66 0x216422c43f785b6 0x2cf413e85728f77 0x16ac23a86128ae7) (w 0x8f42fa44758bce 0x216654f81b69033 0x6da1f3c24507cd 0x40c42d488f924a))) (q (q (w 0x22de30a8ab890b7 0x8c21e5c4470795 0x12fc20242318c32 0x24262a08a20880b) (w 0x1c5213ac9d304e9 0xc643034715897e 0xe661cc89c88c0f 0xb4a222c38b0889)) (q (w 0x246417242d399a6 0x246618a8b7885cb 0x2852215c18f0855 0x19c28d4925816e) (w 0x26ae07489aa8a37 0x96a4e2cb391679 0x9ac045425b9672 0x1492045c097011e))))) (q (q (q (q (w 0xe140d989af0aaa 0x552047c3111102 0xc1a04bc1b504aa 0x1b1457d41b58a8a) (w 0x9ae00580a684ab 0x174c66081d10a69 0x188c4bb430789de 0x17da29ac5410a4b)) (q (w 0x3a468f49c98bd2 0x11aa4e5c11b0232 0x19403186331a3e 0x18fc4bc446b9396) (w 0x18c418882a70482 0x22f4227802915ee 0x2f7436e80f901e6 0xa621e84c9151a))) (q (q (w 0x3ce0068105048d 0x1c8207cc3191149 0x362123c0fd0202 0x14ec24b40d99562) (w 0x10041308b7a892f 0x30e466282dd08c2 0x3b4153887910ea 0xc8c312836a8803)) (q (w 0x229605589d688c3 0x170c1e487411569 0xacc29e82348b87 0x2b6c160453d8b92) (w 0x139a3a0c2a705b6 0xfac27349cb880a 0x27bc08b43eb89c6 0x282a273c067184e)))) (q (q (q (w 0x1462456c43d115a 0x68c67349ef949a 0x262e153898a942b 0xbdc54481ff1581) (w 0x23d416542f781fe 0xdc6230837103ba 0x23423d1c6230f45 0x105415048d183e6)) (q (w 0xdbc1b58249147a 0x15dc2cb42a1868a 0x7340aa44158c2a 0x25c6078505006a) (w 0x31ea01ac4ef0b9e 0x25e3c98a0108ba 0x224a0aac5bd1921 0x1164229843f0882))) (q (q (w 0x3f42248ae48b2f 0x2e3417b48f5890e 0x2a44090836f0542 0x23742598bd90bbe) (w 0x288630c83450b9e 0x4841b7820905ed 0x18641a28bd90bbe 0x2b42090c8ed1582)) (q (w 0x18941b842098d5e 0xbde0cf83230ba2 0xcfc1a188df16f9 0xdc62b888ce867f) (w 0x133a0c4c2810311 0xaa45c448df8322 0x24141b34a2f8612 0x2b7c44487dc920b)))))) (q (q (q (q (q (w 0x125e2e784969113 0x14724f7c5bd13dd 0x11943bb88130c7a 0x1f842ab81e70e7a) (w 0x1d640b587d70b9e 0x2b7c3ee8485040a 0x1f7437988890fd2 0x11fc340420595be)) (q (w 0x81630b820488cb 0x8143ef816b0c1d 0x27141bc837a8c1f 0x2bc031860b0c62) (w 0x19744408c430232 0x263437386dd0d4e 0x88463b87e086f3 0x1f7c21084cf0dba))) (q (q (w 0x183c44387e9040a 0x128c1cb851886f7 0x1ef2307c4690466 0xc543dc437b86f6) (w 0x16b44a7463d8316 0x283c46387778dba 0x18a420148138956 0x1026204837a8807)) (q (w 0x18a61bd82050919 0x31ba444c6dd15ad 0x33923cdc79b08e6 0x274433f827d066a) (w 0x1a9c2f88b2d06f2 0x1b744408b470dce 0x1f541bcc191131a 0xf543f087bd0f36)))) (q (q (q (w 0x1f9431483b30fd2 0x1d640c8837b0fb2 0x5ac3eb82050fbe 0x81414f87de8c53) (w 0x1d6433fc16b0fae 0x102431484ef0fc2 0x18a416f87e88c53 0x22265a288888c53)) (q (w 0x252620c839b1291 0x347c58983b91219 0x110c463494f8742 0x22f43dd4443894a) (w 0x237c4ee86dd00c6 0x279c2a649c58322 0x18c1d086710782 0x2edc2a987bb078e))) (q (q (w 0x222427687d90fca 0x5ac3eb81911292 0x1692338c2050fbe 0x13f42aa81bf151e) (w 0x1b2448d86ef169a 0x150414d86710d86 0x105c211873d0f7a 0x26f44448949138a)) (q (w 0x6443f2867f0fd2 0x8143ef84090eb2 0x1f84276816b0fae 0xa8a2d2c6290fc6) (w 0x33945a08afd161e 0x1b7c353869b1102 0x19c60c886e70dba 0x1f541bc81410fd1))))) (q (q (q (q (w 0x10243ac87d90fca 0x5ac3eb82050fbe 0x414112467f8b4a 0x147c0e681d30076) (w 0x1a544aa85c90a0e 0x1a562e78ca70a7e 0x7ac2c289990c25 0xec362847105ca)) (q (w 0x7342b4850685cb 0xe1434a83c905ca 0x19c4a3873d077a 0x26344a586df00be) (w 0x19fc65387e90842 0x6441bd87950a7e 0x8143ef84090eb2 0x173c314816b0fae))) (q (q (w 0x1ef456f87dd0b4a 0x2e2c61b856285cb 0x1c141e386a70e5a 0x1eec4a786cd121e) (w 0xe840c8841d076a 0x158c5c5437b8736 0x1f521dac705078e 0x10ec5d28483042e)) (q (w 0xf743218bb10b6a 0x347c23f8681076a 0x22042cb8b47186e 0x1b74353869b117a) (w 0x18541bd88df0dce 0xe5c0c887e90a76 0x1f7c279839b0742 0x1f640b587d7040a)))) (q (q (q (w 0x26c42b942178fca 0x1c3c2cb80bb015e 0x1b8435388bd1102 0x10844c686e70dba) (w 0xb941d0839b042e 0x1f8c2d28adf0fba 0x10243ac81910c52 0x8143ef87d90fca)) (q (w 0x2dda05dc16b0fae 0x16fc29e416b8946 0x8d44cc8934840b 0x4640718d1e842f) (w 0xf1c35e860b0236 0x2c6456b8b731646 0xce613e833885cb 0x96e18a825b099d))) (q (q (w 0x20920b3c16706ad 0x5ec172437b90ea 0xed62c582a085cb 0x18aa204c61f19fa) (w 0x232c1724335866a 0x80602782008a7b 0x15a2d2c3d30bd9 0x2dc3b74057881e)) (q (w 0x141c416440f8f1a 0x239413e8b5e8bdb 0x8b44fe832c8c53 0x225c1b382670446) (w 0xcb61a28a2705d6 0x21c02684350121 0x11c44ed810b0982 0x27f4111827305e2))))))) (q (q (q (q (q (q (w 0xa4c20882770b0a 0xacc612836517b2 0xcb42e285bf056a 0x21e30c8345144e) (w 0x9cc17884710919 0xd945ec84110b0a 0x43c2e285bf184a 0x24628784c3068a)) (q (w 0x194c2388a870f8d 0x184408c8bd90946 0x24140f080db140a 0x5b404882eb05da) (w 0x143c04389f50542 0x130c30c8345021e 0x25d42d6895a810f 0x133c36e88bd0632))) (q (q (w 0x28141398a8a8123 0x179407f85b90b7e 0x18644a68bd9173e 0x12f42d2410b868a) (w 0xa4e05e89b284e7 0x23dc43c89ff10e1 0x11041c886550ca6 0x2c44442833d0676)) (q (w 0x5ec0728b25140e 0x2302150c0bd054e 0x221450386550b6a 0x182459f432d817a) (w 0x316219dc623134e 0xc644964367897a 0x41c08280a6886b 0xa2e1458896820b)))) (q (q (q (w 0x1306027804d05e1 0x12ca2c2c6f911c9 0x14e42d046098c32 0xb12321c4ef0b9e) (w 0x1fac18880bb0156 0x74405d81bf0c12 0x22bc5de46438c86 0x7640ed467f999a)) (q (w 0x254c2b583950a0a 0x88c0fc89830792 0x13bc0fe852b0a52 0xd4303877883b3) (w 0xfc432183070176 0x173c31284df09b2 0x2adc3f9853309de 0x23720edc4b30f7e))) (q (q (w 0x1fcc3df81db0c42 0x7e627783b283b7 0xfbc36e8c9d0069 0xc1c1c28395127e) (w 0x5b401a41fd8a66 0x254c2aa83f512f6 0xc443bc81fd181e 0xc1c21080bb180a)) (q (w 0x76c21c87f10c86 0x14cc27785cf07e2 0x76e3f581f90ffa 0x2762183c533060d) (w 0xc1c05d87eb03b6 0x13bc2e781f907e2 0x76e25986190a66 0x1efa1cac96508b1))))) (q (q (q (q (w 0x81446841db83b6 0x15ec46e859b10c6 0x2ea102c4ef0a66 0x28ca1f7c0a1137e) (w 0x12cc2ca89b5070a 0xc4427785331812 0x1d5a26cc0a10176 0x13bc604820507de)) (q (w 0x81426c8a510a66 0x248c27785331812 0xfd460742058a66 0x7ee0fd897e87df) (w 0x3ec259860105d9 0xad429984ef1812 0x130c0fd80a7091a 0x29520fdcab7040a))) (q (q (w 0x20a426443f5938e 0x181409f848289b3 0xad422485cd05e6 0x7ec1298105014e) (w 0x14cc2778c090b9e 0x26fc3ab413f840a 0x74c55b848903f7 0x2ec09f8393092a)) (q (w 0x112c10b42538142 0xe4c60785690b9e 0xf244c1852d03ee 0x6dc2778533000a) (w 0x1c12983cd040a 0x26fc3b741f7827e 0xc45d481fa842f 0x13bc0fb895316a2)))) (q (q (q (w 0x1c10285cf0a66 0x28405d813f000a 0x6cc4dd872883f7 0x2ea42aa81fb0912) (w 0xe145a880310a0a 0x2ec2e781f712a6 0x81429984ef0142 0x4fc0028007156e)) (q (w 0x31dc3cd83f4800f 0x76a018c4ef0b9e 0xc43e04007800e 0x1232003c00703b6) (w 0x1824003413f8986 0x7de2d78bbc800f 0x1f220fdc00b0abd 0x1c29985cf193e))) (q (q (w 0x81645a8bbc800f 0x1e0ed8031000d 0x271c23986010bc9 0x337c464852b0d6e) (w 0x7cc29c85bb0b7e 0x232423983f48063 0x2a7430082eb0b92 0x14e42ef85e303e6)) (q (w 0x202c00f880283b7 0x76e01881da84a7 0x6dc1bf8a710919 0xbce29c80310bc6) (w 0xbcc4ed81cb1759 0x11cc2e08b35193e 0x14ac5fb847900b6 0xc42f181db1206)))))) (q (q (q (q (q (w 0xc629c81b703e6 0x1ff43f983970465 0x16e01880070fea 0x1d6a0e5c1ef14d1) (w 0x6dc18f8bc902a2 0x5a20edc7f10fe6 0x76c43087170b92 0x6dc0a3831f0592)) (q (w 0x18f43bc41698396 0x1c3fa845b02d2 0x1fac2e887fd0fe6 0xc429c89770c32) (w 0x10e414f875a82d3 0x18643f581690fe2 0x1fcc3fe80070fea 0x14e44bb85d10062))) (q (q (w 0x76e00f87f082d3 0x1eb202dc05b02d1 0x32b44d081699352 0x1fc20f9c5570912) (w 0x7ce0f9829f94c2 0x1fd2179c61900a1 0x1ff402d800703e6 0x12140ed405b8062)) (q (w 0x16e01887f900b6 0xe5c251843b08f5 0x76e1198469103a 0x1fd43fc801f0fe2) (w 0x1fcc02d87fd000e 0xc602d88170062 0x16e2c083a90e29 0x1efa0f9c43109d1)))) (q (q (q (w 0x1cb45a742338062 0xdfe364890f0dde 0x16f4119810315c9 0xe2c1bf884a8727) (w 0x1f1a1bfc3110aae 0xc4205837f0726 0x1cec1c586b086ff 0x4d4411805f00de)) (q (w 0x3043ba81991a6a 0xc43ab837f0156 0x1f444b0437f8466 0x6e408443938176) (w 0xe4c3ab80d10192 0xc41bf80bb055a 0x42c3e041b98466 0x1d5c11981b90062))) (q (q (w 0xc400387cb0062 0xdfe24587568373 0xb020dcc0310372 0xc442da85ad040a) (w 0x7de0fb82c0840b 0x155c05e82051039 0x24ca1fac7cb0727 0x9ec39d84251276)) (q (w 0x18940cf8a97157e 0xfd40db83050f82 0xc411987cb0aae 0x10c60dc80bd000e) (w 0x15441c589f50411 0x18940cf858b0e76 0xfd40db84310f82 0x1c01882330f96))))) (q (q (q (q (w 0x67c20442098372 0x1f1a1fac1b70f82 0x1f2c379843194c2 0x1c10480bb0ba2) (w 0x5a428e42098062 0x2dd42fc41698aae 0x243c377872d0a02 0xe2c01e851d0d92)) (q (w 0x1c3e587750aae 0x8240dc80310466 0x2ec30387748373 0x6e601882090372) (w 0x82605b81851625 0x1f4a119cd1f11a9 0x1f4a0dcc0310372 0xe6435e444b8062))) (q (q (w 0x44605681110c16 0x76a213c4270f95 0x109c3ab84698912 0x112c01880070f96) (w 0x20741c5846c88e7 0x11b63b385570f5a 0x4221dac6190769 0x4d45ff80fb00de)) (q (w 0x10c43e5406f825e 0x11cc2258031000e 0x21ac440895e800f 0x5140a9444b8aae) (w 0x6e400387c8828b 0x2a003c2df0062 0x2b32018c49f093a 0x285a0a9c3b30aee)))) (q (q (q (w 0x189451d41b9917a 0x11e629b852488e7 0x1a32239c48508e5 0x126a24ac8711432) (w 0x39428d449b8ba2 0x96e4e4825a89bf 0x14060f782830429 0x233228dc68f01f1)) (q (w 0x21e443a86b30556 0xebc32986590712 0x27c1cc8c350232 0xfda155c0ed05ae) (w 0x44433b811510f6 0xa9c16b809f0cf6 0x44603180ed0732 0x4fe087845b027d))) (q (q (w 0xe663bd89fb1249 0x4fc24d81610175 0x1a945a1413f800e 0xc4c32a865b1102) (w 0xebe1988a2e82c3 0xe3a292c7fb0ed9 0x10c4e6438f84c2 0x22642618221091a)) (q (w 0x143c42c86dd117a 0x186451d85cf08b6 0x14a629c82f305b2 0x29d4611816d155d) (w 0x20743c2452b8ea2 0x10f4303852b0086 0x143c42c85290c32 0xbcc2dd896b0b9e)))))))) (q (q (q (q (q (q (q (w 0x14a629c82d90176 0x10c3c680c1122d 0xb7c294876f0956 0xb5c30c82d90176) (w 0x1c29c850f10b2 0x13bc1f883068a53 0x18a2183c5d70a72 0x17ec5a385570ab6)) (q (w 0x17a4128427f84fe 0x1496210852484a3 0x1612295c3371711 0x14a43b1452d94a6) (w 0x108418c89888aa3 0x20b43c0856f0716 0x173c02180bb1776 0xbcc30c82d90b76))) (q (q (w 0x154429c888f0a52 0x14a416f88348aa3 0xc0441545298aa2 0xf452d45518ec6) (w 0x10c3c1403d8aae 0x33f43a845698eca 0x186444785690602 0x1dbc180883e8ad3)) (q (w 0x2ec15c8569007a 0xbcc16f82d90b9e 0x14e42948551087a 0x15a629c87268a53) (w 0x15a62b4876b003d 0x31522b5c83b003d 0x207c25784b1073e 0xb5c04f82370e6e)))) (q (q (q (w 0x15ac4154237854e 0x14e43938762895f 0x7ea257c4af0ad2 0x26220fdc49d093e) (w 0xb7c41a84210716 0x2adc401882d0622 0x2ec29c817f0ade 0x1e74129417f8936)) (q (w 0x12bc294817f000e 0x12bc354800682ff 0x202c00f4569887a 0x20d22b4c5290ad2) (w 0x1a9c16f835d0502 0xc440c988330dce 0x20b427783f08503 0xfba1aec587103a))) (q (q (w 0x13bc2af803503fa 0x14e440e835d105a 0x26cc05582a70d8e 0x200c05d8311000e) (w 0x257201ac8350842 0x1a4c34782dd0a16 0x11342fb893f0e5e 0x7f64d982a70b5a)) (q (w 0x207401a85cf1059 0x4ac41a80db03fa 0x1d1403a82df032a 0x1b1c4d980ab0502) (w 0x1c05d82a70622 0x49201ac8030a72 0x6fc3c0874507d2 0x155c433863d0656))))) (q (q (q (q (w 0x25dc41a8307105a 0x200c01a82df0a72 0x12bc29481bb0ad2 0x1e743ae403582fe) (w 0x1d8c25780070a52 0x11b43b74035806a 0x29ac1b082df02ff 0x2f8a0fec0350a72)) (q (w 0x155c1c58a030b62 0x22dc471876f0ece 0x7f405d83110c2e 0x2eba140c035090a) (w 0x1d94397832b8d4e 0x7f405d83110502 0xe146078cc286bb 0x16b419586cd089e))) (q (q (w 0xd740d985f70aaa 0x2ec18882810eca 0xa06003833703fa 0x4d40b6831115cd) (w 0x86413d81bf006e 0x3f40538073005e 0x17fc23d847d056e 0x1c15383b31776)) (q (w 0x32dc24485e50b7a 0xa0429c84390b76 0xbe01a81fd0176 0x5fc01bc5cf05e5) (w 0x5fe16f802f0eba 0x1864403860f101d 0xbc55b85e505be 0x14e40bf84390912)))) (q (q (q (w 0x185c40241fd806a 0x14e4244802f0bca 0xbe01a817f03fa 0x33ec6228247025d) (w 0xe2c2f7878312e6 0x6a415c883f0aae 0x32dc0fe802f08e6 0x29ac55b85bb0176)) (q (w 0xd40bf84890872 0xc043e4402f8a72 0x1b2c0de4035805e 0x298c2dc85bd0972) (w 0xbc01a87c90c4a 0x1f2201ac02f0eae 0x3dc3a0417f805e 0x24ec36686930d1e))) (q (q (w 0xa2434841bd9096 0x4d408680790c5a 0x6f40558c7f17fe 0x1f1c21e88d70eea) (w 0x161c0db82d7034a 0x17842e880bb054e 0xd43ab80070c4a 0x1f4a03cc02f02fe)) (q (w 0x5fc03c802f1576 0x1e6017817f06fe 0x1d440cf81fb1119 0x235c1e483cd06c6) (w 0x1415380d70abe 0x25dc43f80bb001a 0x173c277853303b2 0x122c3b18767087a)))))) (q (q (q (q (q (w 0xbc312800705ae 0x6f447187ca837b 0x5fc31280350b0e 0x211a0ecc079005e) (w 0x6f20fdc7671562 0x7640fd88e30806 0xd40bf862500f2 0x1e60178756806b)) (q (w 0x6f624588f10f31 0x6260c481c50f89 0xbc00383370f81 0xe1c63641c5806a) (w 0x10f43f782370d26 0x155c1c5895883b3 0x5fc55887d283f7 0x2f5a0fec02f00f2))) (q (q (w 0x2c9c27186bb0062 0x2ac25c88f5025a 0x1a3c0f482c10f8e 0x1cbc281827d02da) (w 0x27c555867f1336 0x1f3c18882a705ae 0x11c2cf40318aae 0xb6c15f82c104fa)) (q (w 0x1a3c1aa874d12ce 0xb5c04f86a70d36 0x6ca096c311054e 0xc42f5812d0e5e) (w 0x143c3e787cb0aae 0x185c2a380bb11c6 0x7140fe80070916 0x1f0403c817f005e)))) (q (q (q (w 0x1f02018c02f006a 0x76c3e54035805e 0x6a455b812d8fa6 0x5fe018802f0912) (w 0x5fc0d4c02f0f8d 0x7165e8862e82ff 0x7a616f802f0fa5 0x22fa0e2c1c50d21)) (q (w 0xc400381e90842 0x1f2a01ac03502fe 0x1d5a0bfc7d314c2 0x17f201ac02f006a) (w 0x2eea0f4c5830d9e 0x7f600382d710fe 0xc401a85250351 0x24640144237800e))) (q (q (w 0x27c42784ab066e 0x6a401a803105ae 0x60416f8237000e 0x892014c0350062) (w 0x292c0678a0d17fe 0x12245e640358912 0x1e6014802f00f2 0x1e401884690051)) (q (w 0xbc3e9802f0eae 0xd405d402985be 0x62c486402f832a 0xd61d6852e8063) (w 0x9aa03cccc70f81 0x4b43e441a98022 0x5fe0bf87c6825b 0x89630885830681))))) (q (q (q (q (w 0x127c386849d0351 0x6a600a81a8846f 0x6a20f9c19d03e5 0x6740f98aa9164e) (w 0xe2c5c187d28353 0x2ec24d85330f96 0x106c1fd83bc848f 0x2072135c70b0d5e)) (q (w 0xe9c20f83c7087e 0x1aac357855704d6 0x91c32a846b04d7 0x1c16b809f0a1e) (w 0xe2c3e980290f9e 0x2ec24d85330f96 0xa43e0817908b6 0x1f4c21880bb0936))) (q (q (w 0x2ec24d85330f96 0x153c1bc87c8848f 0x27c3e787c10fa6 0x126c00382d70052) (w 0x91e05d85d1048e 0x189455b849b0259 0x2adc0bf85d10bc2 0x4b605d849b048e)) (q (w 0x174409686151785 0x3945ab412d8176 0x43c64f848c82ff 0x4b405d85d10052) (w 0xd843e442478a66 0x4b405d8247090a 0xe5c02f8a84848f 0x72c142821b09d6)))) (q (q (q (w 0x72e29c81ef12d6 0xb24055893b1765 0x174407281790396 0x155c003838b0176) (w 0xa441f81e70e8e 0x1e0c3e4812d090a 0x20dc16f883f02d2 0x4b40148485100a)) (q (w 0x167401441cb848e 0x31220f3c1cb025a 0x10bc24e89970af2 0xa060ce843309ca) (w 0x265c13a82fd02ad 0x15dc0a9861b1326 0x10cc0ce828109a2 0x8ca0a9c6210a6e))) (q (q (w 0x154c4258c3919a2 0x194c45e8b4510ea 0x10f416b809f0caa 0x54c40e87d282af) (w 0x7c3c887750e76 0x6341c580d5087a 0xa4076812d02ae 0x152c1ec401f800e)) (q (w 0x7e21e801f0a8a 0x7e00f82530f81 0x24ec67783051505 0x3561c5886b03f6) (w 0x1954135817908d5 0xe2c4b8883501aa 0x143c00f88311006 0xa400382d7013e))))))) (q (q (q (q (q (q (w 0xd3a00fc0bb0ba2 0x7c3e580bb0ba2 0x7e0e5824703ce 0x35640284851005) (w 0x55419381e91775 0x17442ef82cb15a6 0x55629c87c882a7 0x55e087845b0919)) (q (w 0x55416c41cb8052 0x1f2a0aac0bb003e 0x189425985d100a2 0x2c7c273873a83cf) (w 0xc8c17b81dd0156 0x79c1c587d30eea 0x11e40db85d100a2 0x7c0aa86250966))) (q (q (w 0x1c01480ed0176 0x10f405b816e83bb 0xa400380ed03ba 0x189453380510f8e) (w 0x2ec2e8801f02aa 0x2ec29982d8803f 0x5be0bd8c9882ab 0xa43e98155084d)) (q (w 0x55605d8479003e 0x55405d85d105e5 0x7c26181ca82ab 0x27c1bc41cb825a) (w 0x1f3c3e981dd85ae 0x1c014801f03cf 0x10520f4c1550f82 0x7a600f81e90a6e)))) (q (q (q (w 0x7ee351865702fd 0x30241c181f50069 0x14e420a40358a72 0x12320fac01f03d2) (w 0x2ea119c2f5196e 0xb220a9c1b702a6 0x94e11982478b06 0x86c13d83371421)) (q (w 0x17fc29080db009a 0x2ac17a848d0322 0x17242e38523048e 0x43c00382530b82) (w 0x25dc261812d0ba2 0x7d40f485390176 0x1232026c029003e 0x43c06980cb006a))) (q (q (w 0x130c09680bb0052 0x112c36e4035803e 0x20b42518421099a 0xc144888613106a) (w 0xb3c11681bf13aa 0xd41648ad313d6 0x13460485c10b92 0x4b42e880290322)) (q (w 0x14e405d81cb003e 0x54a026c1f503d2 0x7a429c80d38fa2 0x54e0aa81f5101e) (w 0x13ac2b785570299 0x26040a98233006a 0x13440788070842 0x130c0968029021e))))) (q (q (q (q (w 0x14e405d8155003e 0x3052026c1f503d2 0xa408784ef04a6 0x7c261812d0ba2) (w 0x7d40f485390176 0xd4069404d809a 0x14e44bb804d0c02 0x203c05d8361100e)) (q (w 0x2ec4bb861502aa 0x17c0fd40d38a72 0x9a4182821b06ae 0x172416482cf03de) (w 0x6443008c09006a 0x1c29c897701a6 0x7c05d85d10052 0x1f0201ac04d065e))) (q (q (w 0xa401a801f03ce 0x226a069c00702aa 0x7841f680e504f6 0x12f425f8b591892) (w 0x6440ab87c708de 0xcbc261812d0f82 0x5540148035009a 0x15dc30a8537000e)) (q (w 0xd6069801f16ee 0x22f436e816b0991 0x27ec0fc87cb0a3a 0xd43ba802902aa) (w 0xe14103404d803e 0x1c3c4d084590f96 0x263436e86e1117a 0x27ec02687d30842)))) (q (q (q (w 0x1dd405b801f02aa 0x4b2026c029006a 0x14e405d8977060e 0x18f442181dc81a7) (w 0x30dc03f88d2825b 0x1a840ac864b0e5a 0x194305890f0832 0xc449f80df01d2)) (q (w 0x2c44589842b1342 0x103c1c583151112 0x27c096884f108e 0x27ec087800705ae) (w 0xb7c026802901a6 0xc600f8155006a 0xc43c6878903b9 0xd416f8029000e))) (q (q (w 0x5a4407401f803e 0x34c00f877b100e 0x554014804d05be 0xbcc3e3401f806a) (w 0xd645e85968063 0x19450f89430ebd 0x28244eb404d8172 0x21e422e828680ff)) (q (w 0xa9c4b788710d0a 0x34e4b787c68173 0x196c05a80e5022d 0x7c15380f90d1a) (w 0x225206fc029000e 0x8407282dd071e 0x143c46b84590882 0x21e405a82d7013e)))))) (q (q (q (q (q (w 0x3e4346890f0d0a 0xa4003801f054e 0x5ec2ee402181be 0xa421080bd01bf) (w 0xa400380e5003e 0x3e41d9880e81f3 0x7c01489bf09de 0xb5c04f82e4825b)) (q (w 0x22f436e865d1016 0x2f44df89a10d9a 0x201c00f80070052 0x7c01489bf025a) (w 0xe2c05e8b10825b 0xa0c0ef8500829b 0x17720a9c22303de 0x556210816d01ca))) (q (q (w 0xb7c53a88471846 0x2f43e5853902a6 0x1c00f82bb0f0a 0x186428788590052) (w 0x5ae30c8c2282af 0xe2c072817b1621 0x1c00f81cb817a 0x37a0abc1570052)) (q (w 0xbcc3e9842101ca 0x2f40ab85cf000e 0x13bc1d9801f0052 0x37e010812d02ae) (w 0x28ac1f0843b00fd 0x105c072817680ff 0x7cc27489f50e76 0x4b63e5838b093e)))) (q (q (q (w 0x12dc1d48b5b00fd 0x67c554812d1892 0xa400f80bd000e 0x1f243ba8625090a) (w 0x4b614b8b7e80ff 0x19541d98b83107d 0x4b43a38067022e 0x186402885bb01ca)) (q (w 0x1e0c41b8a750716 0x14e4239888f02a6 0x2f400382bb00fe 0xdc028c029003e) (w 0x189447140378f92 0xde0288037090a 0xc444d2838b0929 0x1c15d877b0f0a))) (q (q (w 0x302a028c01f0052 0xe2c26f407f8622 0x45e403880f0e7e 0x4b605e86551271) (w 0xcbc0b6807f022d 0x8dc11284e30352 0x185c25c805b116e 0xa4003801f054e)) (q (w 0x14601b8051090a 0x201418882930051 0xdc028801f00b7 0x7c01b805a80a3) (w 0xdc2428ab6806f 0xde01080df00a2 0x1d1441a80e509cd 0x54c53982970532))))) (q (q (q (q (w 0x20b41c587c70a72 0x1e043d280070576 0x7c05e86250042 0x189425980370052) (w 0x7c1db80068043 0x8440180518052 0x173c0184021806e 0xc601b80511006)) (q (w 0x1462fa88b51879 0x28b4329804b1251 0x12e07480630232 0x20ac16f83d51069) (w 0xdc018882d0042 0x164c12f86808063 0x1c3c0e086f90b1a 0x1a4c34b88f71102))) (q (q (w 0x5ec018405b8aae 0xdc01480211056 0xc630581188043 0xa9c02681110555) (w 0x1f3a01bc0ed186a 0x1fe0108029027e 0x3a61c482711319 0x1c287807f006d)) (q (w 0x3a42108021003e 0x67c0b540378052 0xc4418c880b0f12 0x2f9203fc01f060a) (w 0x1a6c32e82dd13d2 0x2cdc028872f015a 0x87c41d87cf00fe 0xb5c04f850f0a96)))) (q (q (q (w 0x7c00380ed054e 0x2562028c0290042 0xfdc349805b0776 0x18c49e86310ce6) (w 0xb5c04f8119022a 0x3a6153804d0aae 0xe242d685e90801 0x22044ac81c11556)) (q (w 0x27c32a865311ee 0x3a2088c55705ae 0x3b40888115015a 0xb74130878e81d3) (w 0x21f408a865310f2 0x61538001015a 0x1a742ac841b0a59 0x2f941cf8cd10096))) (q (q (w 0x331416e82611716 0x21ac440887910ea 0xb5c04f86550ca6 0xa9c026855701da) (w 0x16c4358ab28097 0x18c433983f70d26 0x45403182bd127a 0xc2c000804b0232)) (q (w 0xdc02880e9062e 0xb5c04f850f009a 0xa401080ed054e 0x7c2c381b7000e) (w 0x2f404b40018aae 0x1f2c2778533006f 0x84076801f054e 0xda025c0070052))))))))) (q (q (q (q (q (q (q (q (w 0x8400380ed054e 0x402585390052 0x2a5201bc4ef003e 0x84076801f017a) (w 0x1e12026c0070052 0xc4418c880719fa 0x12c01b8837009a 0x7c2c381b701be)) (q (w 0x1fc05c40018002 0x7c00380210052 0xdc0bd883a806f 0x210c3e784ef0a66) (w 0x201a01bc1b70052 0x21c4182831102d6 0x1f2c05e878b0d1a 0x7c0db800701da))) (q (q (w 0x4014802102da 0xfc5fd404b8b0e 0xc2c19e81e10f1e 0x2e445582dd062e) (w 0xa9c28780bd0f26 0xa401080ed08b6 0x13bc3e0801f000e 0xd8c345404d8a66)) (q (w 0x157c06b86d9093e 0x160c3e4800d000a 0x43c1f982f303fa 0x1c00f82a70576) (w 0xa401081b708b6 0x3629984ef0b9e 0x12c00688db0099 0x7c003803701f2)))) (q (q (q (w 0x84000816d0b0e 0x298401040018052 0x33f440740018002 0x1f4c34688710622) (w 0x20fc39c80bd0f16 0x116c15380df05be 0x1c014802101da 0x143c42c801f0002)) (q (w 0x146468189ee8003 0x3625c80078b72 0x150a00fc43d089d 0x42f285e10b9e) (w 0xa619883348043 0x18b401bc5990041 0x1e4439b87c10bca 0x43e6839d0916))) (q (q (w 0x36c3b9404b854e 0x173c01087cb01b2 0x122c02587bf0702 0x185c15d80010f9a) (w 0x12c64980ba8097 0x122c010404b8916 0x1efc06d80d8809b 0x235c06082a70c82)) (q (w 0x12c2a387750176 0x10f400087cd0916 0x16e0bc87c080a3 0x67430b879112fa) (w 0x1fc3ed83f480ff 0x1b5c32e89d7022a 0xe7421e80e708c6 0x312203fc0010f9a))))) (q (q (q (q (w 0x1cec03d808b010a 0x12ec25a84d509ae 0x1b1458d818d15e6 0x258415689eb0f82) (w 0x2ec2e8854706be 0x197403f80ab017a 0x185c07384630dae 0x1f341ce843d0f22)) (q (w 0x7ca03dc7570002 0x2c9c5548c49093e 0x92c0eb407f890a 0x1cec4fa8b6c810b) (w 0x1dd419284930117 0x2f6204bcc4102f6 0x25c3e48485000e 0x14ec3e580010716))) (q (q (w 0x1e7a056c79115f2 0x18441b284a30b8a 0x146c3ba40b9868a 0xab453a86ff0176) (w 0x24142bf88cf054a 0x1f3427680b90ade 0x188c00083450516 0x27d458940b98f22)) (q (w 0xe2c05d8053017a 0x5b405c87c70676 0x1f2c311834506de 0x35e3c885990a76) (w 0xdb206cc3230175 0x2ec3ba88690646 0x53462080970116 0x1f2c3df80e50716)))) (q (q (q (w 0x5ec3d9853b01ae 0x188c3c88bc50eae 0x1efa045c4b90f92 0x1f3c3e182a101ae) (w 0x116204bc0010f9a 0xa9c060831911f6 0x42c31687bf0eea 0x343e480970eae)) (q (w 0x43c885990bb2 0xe2c2e880bb0c46 0x27d204bc5cf0f96 0xa8458987bf00a6) (w 0x29043ab817b017a 0xe2c04b85b70f92 0x17442e780bb0f96 0x1f343c887cf0f86))) (q (q (w 0x19aa029c6230002 0xe2c1c6868d0c56 0x2674456878b03c6 0x10f405e830b062e) (w 0x3b415387cf01a6 0x265204bc7c7073a 0x15fc13c83650112 0xdb41928a7515f2)) (q (w 0x331416e832f03c2 0xa740768623054e 0x34e0e280ba8113 0x21b439d819b0112) (w 0x21bc36b869b0cba 0x1f341ce86230f22 0x1f243e380ed0002 0xe740c38c4c8113)))))) (q (q (q (q (q (w 0x2243ba80010f9a 0x1f32044c7c70f92 0x313206fc001012e 0x37c05d84fb02da) (w 0x1f343e3839d0f22 0x25c05d40df8002 0x37c3ba819f09f6 0x43e687910112)) (q (w 0x15b405c87ca8113 0x2263e380890f7e 0x12a42528ba104c5 0x1b244db891b0dde) (w 0xe2c3e4801f0d86 0x15b43e5805109da 0x1f0c3e380890eae 0x161c31180010f9a))) (q (q (w 0x1efc07280ac803f 0x22c3d9875701ae 0x188c00f8053178a 0x14e05e89f2803f) (w 0x11840e288a50825 0x10243df80970176 0x22f43448775033e 0x118c36b86d10cba)) (q (w 0x1f1c073839d087a 0x8424584850eae 0x7c00087cd0f22 0x254442880898c4a) (w 0x1f4c00087cd087a 0x22e04487c9003e 0xf3c23882231635 0x21c1a2885d055a)))) (q (q (q (w 0xb32043c6190002 0x256a04bc1d50642 0xda41b7830502da 0x179c04b899904da) (w 0x18643088c250b8a 0x66c34840978ba2 0x4644dc89f50646 0x5ec072865d0bba)) (q (w 0x1e4425184c50dce 0x2ac59240ad8eae 0x75419082cb02f6 0x2b404b832f10d2) (w 0x108430c89770a86 0x12243ab80870f7e 0x43e6808b0f8e 0x1f2400f87d30f22))) (q (q (w 0x5541b540978112 0x2f4149830502de 0x18643e980970176 0x12243ab80870f7e) (w 0x2243e4808b0f8e 0x1e4400087cd003e 0x18c4337823e810f 0x21c30c80208113)) (q (w 0x70c161401f803e 0x79423240878722 0xaa43d7808b83c6 0x1a6c2d9874d05b6) (w 0xe7421e84630dae 0x5e4592409781da 0x945f540ad8eae 0x52c22b85fb048a))))) (q (q (q (q (w 0x22f444080ef174a 0x1a8442988790cc2 0x16bc2d685eb0d3e 0x1f2401f84991042) (w 0x3442e8840b0d76 0x1f3c3e180bb0192 0x43e683370156 0x7c3e0817300f2)) (q (w 0x1e40b9898b0eea 0x1f0419b80ab0eea 0x6f458e4025803e 0x12e430b8ad90f32) (w 0x4041b380010332 0x2ebc3e440b98912 0x1f1c47b86a10172 0xa9c188881b0582))) (q (q (w 0x940678c070176 0x7c3e083370156 0x7c3e08337015a 0x22f44d640258156) (w 0x67403f40ad9102 0xc4c40c835280ff 0x1f6c2d782a90116 0x5e439b8337160a)) (q (w 0x1b5c32e869b0d4e 0xe7461c86d11102 0x1f043e787c3087a 0x1f1c00087cd003e) (w 0x1c36e8cda8173 0x1d5c1c58489127e 0x2ec4ef87cb0622 0x1f0400085d10b9e)))) (q (q (q (w 0x2f143ab40d7803e 0x37e00f87c1137e 0x37c074c5470175 0x1532077c61501ae) (w 0x21ac2a98bb7183e 0x1b7417240f9917a 0x13b44a480f90caa 0x1f343e787c30716)) (q (w 0x32843ab81910002 0xf7406b80df0176 0x35e00f87c10c2a 0x35e06b81410f95) (w 0x15cc06e8b230061 0x1a9c32e88810e1e 0x1b9c36e86e1165a 0x1084583819101bb))) (q (q (w 0x1f3c3e184890eae 0x7c3e080010f9a 0x37458340df8fa6 0x1f343e787c30842) (w 0x7c3e081910002 0x2c940458a1281bb 0x1a9419c40f9866e 0x2d74247865b11ca)) (q (w 0x1f4a085c1910be2 0x45e06b811181ba 0x1ba09fc5bd0bc1 0xcdc28187bf032a) (w 0x1f040c089790452 0xa9c295406f803e 0x11f45f380db0f7e 0x60409f806f0946))))))) (q (q (q (q (q (q (w 0x181c4d987750156 0x1f0465080bb0622 0x31209fc7d3003e 0x22045a3827f0ae2) (w 0x25e435084ad094e 0x1f343e787c306ae 0xcdc0c085f10002 0xba062c01f0f82)) (q (w 0x1cec06280790622 0x7c3e083370416 0x17423b402f8eae 0x40c5f3891f0902) (w 0x1b64603806e80bb 0xa942e581370622 0x217417682f10176 0x40c02e84a30c06))) (q (q (w 0x1f04000802f0f7e 0x1f4c09f8757003e 0xf7406b80df005f 0x1efa02ec1170eae) (w 0x1a1c32a406f85a6 0x6043e040c58622 0x36c03740d7803e 0x7c3e0867d0d52)) (q (w 0x45e21e80bb0ba2 0x19e209bc05d0f8e 0x17a40f6413f8a1a 0x30c25588131322) (w 0x4dc18889b30166 0xf7400f87c10f9e 0x1743e380010f9a 0x6e444c413781ae)))) (q (q (q (w 0x5363e3801f0f82 0x5320a9c0cf0175 0xc444d9414d8156 0x1740a6813682ab) (w 0x1e40c5825a80bb 0x55405d80cf0eea 0x21d436e872d10ae 0x1b0c45e890f0d4e)) (q (w 0x1f0c21e88990d9a 0x7c3e080010f9a 0x12fc62b40cf8156 0x1aec08083671892) (w 0x55405d80d10192 0x1f0406787c70912 0x33e055805d003e 0x31f444586150221))) (q (q (w 0xd9c62484bf081a 0x1f4c1fe810a8223 0x1b9c0778b470992 0x19741ef88bd1102) (w 0x2c4408a85dd0caa 0x1f3c3e1811101b6 0x17400f87c10322 0x42e06787570156)) (q (w 0x4f2088c85d0175 0xc4c18486a70cd2 0x1b9c5968441087e 0x6442648a8d12f2) (w 0x1a9c4e1814e826f 0x114c62486cd085a 0x128c241843b088e 0x13c02a8147026e))))) (q (q (q (q (w 0x7fc01f8a311502 0xab4197898f15c2 0x43e787c310ba 0x5343e081910156) (w 0x36c3ab801f13be 0x13c01287be809f 0x7c3e0842b0e76 0x53408580df0156)) (q (w 0x9602e80cf0eae 0x19540b08b5f1435 0x16b421f838b0832 0x281c58885dd022a) (w 0x1f0c06f8587004a 0x1f040c880ab0f9e 0x1d5c0a6810b003e 0x10744864025819e))) (q (q (w 0x1d5c0c88025070e 0x7c3e080ab019e 0x7c5ed89de804b 0x220449b87d30a76) (w 0x2b5c3e586dd117a 0x13e24487571112 0x1f4c05d853b0c75 0x220449f89370622)) (q (w 0x2b5c3e586dd117a 0x1f040278889070e 0x3bc017404f803e 0x35c027810f0912) (w 0xab44f58254805f 0x3e2027c6150ba2 0x156329816110f2 0xebc19b867105ca)))) (q (q (q (w 0x36c238804f0f7e 0x277c3c887cf0f86 0x1f0406e87d30c2a 0x13e00087cd003e) (w 0x39419b8a2f00a9 0x220461b80f880ab 0x1b9c36e86a70d36 0x394517805505ca)) (q (w 0x3bc027806f066e 0x1f3c3e180dd0fa6 0x17443e080010f9a 0xbc3ab801f13be) (w 0x2ea017c02501ae 0x31408d404f8562 0x8e4199405d8322 0x6044bc822909b2))) (q (q (w 0x19f407a86790622 0x12ac08b8155087a 0x7c3e087cf0f86 0x96012802f0f8e) (w 0xbe366872f1359 0x1a9c1ab81631309 0x61433281490cba 0x19940a5406f862a)) (q (w 0xc9c05d40c5805e 0x35e0e480ba819f 0x2ea06ec2d10175 0xb2c05d40df859e) (w 0x3e643080ba81df 0x2ea065c0cb0175 0x34405d40c98192 0x42e2e880ba81a3)))))) (q (q (q (q (q (w 0x2ea08ac5d30175 0xab405d4117839e 0x4f615780ba826f 0x2ea0a6c1d10175) (w 0xaec4ef414f9606 0x58632480ba82af 0x2ea0b1c31f0175 0x25dc05d416b92c2)) (q (w 0x5de57680ba82df 0x2ea0c6cae90175 0x2b4c05d41a9959e 0x6e658b80ba836f) (w 0x2ea0e0c8f30175 0x2c2405d41c395e6 0x72661980ba838b 0x2ea0e7cca10175))) (q (q (w 0x18dc05d41d18d72 0x75e47080ba83ab 0x2ea0efc2bb1991 0xaec66e41e585aa) (w 0x7a668580ba83cf 0x2ea0f6cd010175 0x49405d41ef91d6 0x7ce47480ba824b)) (q (w 0x2ea0fac64f0175 0x29ac05d41f996d2 0x7f641e80ba83f7 0x2ea0ffc2f90175) (w 0xaec0da42078e32 0x86e16980ba836b 0x2ea10fc5350175 0x28405d422585ea)))) (q (q (q (w 0x8a640080ba8143 0x2ea116c7b50175 0x216c09540bb9702 0x8de31287988467) (w 0x18e211cc2a718e1 0xc7211fc2a7028e 0x18941c080010a82 0x20ac08785510f8e)) (q (w 0x10f44dc8a06848b 0x22d4497424781ce 0x94e18885af0582 0x23fa12dc1b70a11) (w 0x217a12fcb4d1256 0x22040fb42618b5a 0x12e44e541f791ee 0x5160a2815a84d3))) (q (q (w 0x56e0ae815f05b5 0x57610e85650429 0x57e153830f1711 0x132420e84a70cf5) (w 0x197c41a426b899e 0x914086871084db 0x122c26188031226 0x9c61c58872848b)) (q (w 0x152213aca150e8a 0x31dc416827989da 0x122c066822d0f02 0x20bc3238835000a) (w 0x62441640058002 0x6643a2878118ee 0x20d40028135142a 0x1f1c122848b0c8e))))) (q (q (q (q (w 0xd6c3a24005948e 0x2ac0fb870b0f8a 0x216c188855704ea 0x142458001105e) (w 0x320a002c647106a 0x9d4055820504a6 0x13b424583110aae 0x44178647106a)) (q (w 0x1f1c00287f1054e 0x42c2054005905a 0x1e02002c0050313 0x33f4323838b04da) (w 0x441784ed0f4a 0x200c31280e90f8e 0x16245882d000a 0x160028d370f8d))) (q (q (w 0x20b40fbc557080d 0x441788dd040b 0x62c19b8358848b 0x54c01787810d4e) (w 0x6dc13d83050156 0x22ec0b0821d0352 0x20b429f81d5029a 0x914000882f03ee)) (q (w 0x329c41a80051056 0x8bc41741618216 0x1c3c1a841d58002 0x25ec397872b0656) (w 0x2fb2129c3110bf6 0xcac4ae80298052 0x133a136c0c30d1e 0x9b437382758302)))) (q (q (q (w 0x10840aa82530aba 0x584188883103aa 0x2b8a0eac0051056 0x6b4484870903c2) (w 0x20cc02483ff0e8a 0x1abc36e86f7174a 0xe2c276893f0d26 0x20d40a0882d02aa)) (q (w 0x584153831103aa 0x200c002882b1022 0x9d2024c001105e 0x108404841618dba) (w 0x6fc16240918316 0x20d42a0829b043a 0x24618780c10122 0x1fb4046842d12d1))) (q (q (w 0xb1405582330066 0x242410e8311037e 0x1e040ca85410536 0x1243f880750122) (w 0xce002882b1006 0x2041c2893f02c1 0x65403a823303a6 0x1b940df89448103)) (q (w 0x2ac06680c7058a 0x7dc416853f0102 0x1e04000882f0622 0x1243f880750122) (w 0xcc41a84211006 0x17b2019c0051056 0x22f449f89a3070a 0x20cc2d685550dba)))))))) (q (q (q (q (q (q (w 0x64c188895b12f6 0x14fc0e680818846 0x22f401d89a3105a 0x256c41985ad0dba) (w 0x1fc43d2885b0622 0x108c40181930092 0x1441580330e8a 0x14fc0e980808077)) (q (w 0x1b7445e89a3105a 0xc444ad88330b5a 0x200c01d84230326 0x1441580330e8a) (w 0x8b442d88e6800b 0x86a019c13701a2 0x42c019822910b6 0x1602487f1000a))) (q (q (w 0x42c0f280330381 0xb9c09040338f4a 0x81201dc0050f4a 0xbac15988c50a7e) (w 0x216c039803b067e 0x20d4000882f0f4a 0x1e8c54880050f46 0x20ba01dc001000a)) (q (w 0x335a024c00104f2 0x6fc48580818dde 0x12441a89150716 0x1260028001105e) (w 0x23600285bf11d9 0x65c69385d7035d 0x216c03980490f02 0xec2e7882d011a)))) (q (q (q (w 0xee00280330f4a 0x47406680490f01 0x173c046882d10b6 0xce01d80050066) (w 0x1e8c41a86190489 0x20ba019c0050066 0x245201dc00103ee 0x2ccc27e8835037e)) (q (w 0xe2c4d086c90dde 0x126000882f09da 0x236002861911b9 0x572048c29909f1) (w 0x4a437788a309fe 0x30422c80490d92 0x188c2a080910f02 0x7dc41a821f0532))) (q (q (w 0x13b400287a50716 0x126000882f105a 0xd2441a803b1059 0x14019808d0092) (w 0x23c49f40058f8e 0x135c51c40338622 0x1e0411f87f11242 0x221c2dc8c1919fa)) (q (w 0x187410f8ca70a82 0x200c00287c70f4a 0xc643bc403b906a 0x23618c86868093) (w 0x23e07380e50fe1 0x1f22048c61d1731 0x11431940cd804a 0xcdc07b815e808b))))) (q (q (q (q (w 0x4862458328823b 0x10145c985c31891 0x125c242827309c2 0x185c28781298972) (w 0x1320aec0250f92 0x2e43df415f80a2 0x2e743ba80b980f6 0x1b4445e815f0eae)) (q (w 0x10f430b839d08be 0x943e4815d0f8e 0x58600f87c082bb 0x5760ae80010f99) (w 0x121453683cb0761 0x6be12c87e6832f 0x7061c3841d0779 0x1f2400086170251))) (q (q (w 0x1a9c0b34129804a 0x1e40c28a07005e 0x1f0421e87751372 0x57c3ab80b90eae) (w 0x7c3e3815d0c2e 0x2e609480250f92 0x57c62482690f8d 0x48430b81bd0b4a)) (q (w 0x3122090c0010916 0x185c13983eb04d2 0x65a094c4850002 0xba0aec00107a6) (w 0x1f043ba807900de 0x4843ab89b9003e 0x134c26887a080df 0x16c12341218172)))) (q (q (q (w 0x7c3e3804d0eae 0x2e426981210972 0x48626e8724809b 0x4843e38cb501d1) (w 0x1bc26d84dd0eea 0x13605c85cf009a 0x1f1c243861704d1 0x127462481990096)) (q (w 0x1be05c804d093e 0x22c340827d1135 0xcdc2f88a0708fe 0x41c3df805b075e) (w 0x2a4240843b01b6 0x121424b83ab0fa6 0xd343e187cf096e 0x16e01f80010f9a))) (q (q (w 0x2c3c2b1863f012d 0xe1c44985e91716 0x1a9c45e8881089e 0x11fc36b86d10e06) (w 0x10f43d78c39015e 0x1ec3df4097873a 0x16c3e380970153 0x13cc3e187cf007e)) (q (w 0x127c24e8c4907f2 0x43e687570172 0x1efc1d2809680b7 0x1f0c3e787c700f6) (w 0x127462483f909e6 0x13400087cd093e 0x1ee03787570172 0x6744fa805502fd)))))) (q (q (w 0x1f3c3df812902da 0x15600087cd0f86 0x4dc65881c90d75 0x12dc242849700aa) (w 0x1d5c0ab805b00f6 0x1274624834d00de 0x58405c804d093e 0x13dc4d7404d819a)) (q (w 0x220418881b3127e 0x1cec30b807e80ab 0x1f343e5838b10e6 0x7c3e0804d0002) (w 0x5b819a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,1769950938648330244),(2,14362550358),(3,9445836474106733330647),(5,119860593524869),(6,9445836474106934657239),(8,119860593524871),(10,119860593524883),(11,10939588632),(13,92915846799412),(15,1581224),(16,140753596252328),(18,1376353),(20,262473513872351470606270898180),(23,28991520788),(24,119996218070688392208891922),(25,1878128603330781237),(26,1878059323964424198),(27,77379849610958250096001186),(29,117655261069376),(30,508962288733429789),(33,9445602253386978402457),(34,15089756444153048276996),(36,819740898182479925),(37,1013402285672439895),(38,1876136),(39,12013690932),(40,9445818456955820384343),(41,229252738228249),(42,229254952919093),(43,15436669071),(45,118208775561329),(46,3578961113414168117256),(60,105564391833661),(63,9445746393864224350353),(64,1914086473259843620),(66,8560320682279919001733),(67,3726683684793225478149),(68,6247229765881876970824748008259588),(69,2150190453584585946951140925186069),(70,229251731398676),(71,117659958190103),(72,1126032410947338415),(74,7674566190327676338225),(77,126033542186047456325828627),(79,1491011),(80,127008962437172),(83,131951194325124),(84,8301791524228560511030),(86,27984887828),(93,229254952943668),(98,270233571774595084),(100,84122639949876),(101,86321663205428),(102,1835176),(103,103915459944500),(104,84122639835188),(105,9445602249538553389108),(106,977386678698819648),(107,95119098552372),(108,106115556941876),(110,1098976176620339252),(111,1098981675118002228),(116,17181638708),(119,103365100077108),(121,69521425950599287018021011),(124,846769649215381556),(130,1080982120351064196),(132,80273342496881),(133,2007092),(134,117659959222405),(136,104465886789684),(138,16443547700),(139,92919806599220),(142,3210026233041367859229),(146,6420205617060791918644),(150,1873533182671003665),(155,12282388532),(158,12550823988),(159,8052371654594968086557776429858837),(160,1974501),(161,233650919079944),(162,56826376431345253139759244),(166,125905424130100),(167,103366375276596),(168,6510272537),(169,86321931657268),(170,4362510356),(172,3911083585281550499844),(173,1396146124410331163),(174,15101288663),(176,1376320),(177,851275997957562420),(180,62129185202201),(181,100616321007668),(183,17181769780),(184,59485042142221567771490247160344133636),(187,106115154231348),(191,1261043633482833928),(196,15100747828),(198,824253300681654324),(212,124807187562548),(214,1842008535035191302),(215,911232072313303401007386591279),(216,548888),(217,208914457567285),(218,1711473419705212981),(219,124805576818740),(220,1878104405485060148),(221,12886237208),(224,180326417145926),(225,104465886666804),(226,103366039478324),(227,1315106069726666756),(228,1031422181739896884),(229,454916892369788953),(231,140751918014516),(232,1031424931324395572),(235,1031424930250530868),(236,3911101592532161060917),(237,972895724596142177),(238,4169441595549536411673),(239,1008889885857587221),(242,7121294493398116614196),(243,85772107948053),(244,5608481308422950846488),(246,1031427681043161140),(247,57732960156126928792879156),(249,1098981673708707892),(250,140752857669684),(251,7584145509),(252,132506251894836),(253,127557778481204),(254,824251650810110004),(255,7121267466852080189492),(256,1035927981531652233),(257,7181353014),(259,106115154108468),(260,306280510735458312),(261,508960088569397265),(262,34156176199688194714189870),(264,1022569605905532871670086443017),(267,1080947480969355317),(269,1098978924459884596),(272,27985322085),(274,1080950232232017972),(277,209464213692517),(279,508963389520224309),(280,122058744193174),(282,102266259734690),(283,8302034746648737087641),(284,1387141674270367773),(288,229251731570733),(289,13577312588992682000429),(294,195719848542244),(296,436900847009005628),(298,9445818455307559731362),(300,1657386790648406055),(301,73753035317174658703458356),(302,1477234008655077393),(303,3984960646212783407124),(304,436900846472011805),(305,7261379967809664439706084396597314),(306,108210667235642776568061984),(309,122416726221243987513589792),(311,4538408008819061309486),(312,508963389520224273),(315,131957436235919),(316,508963389520125981),(330,1035927981732978822),(335,963870383399542838),(337,69952773377026010453851045877095014422),(354,32988905898004),(355,126457864577158),(369,1035946675980648595),(381,105563585749045),(383,1008885487811174433),(384,127558449897625),(390,202326246514785),(397,77380513720766502276448416),(406,238710573607624726),(417,869299743725289634),(420,132505648242857),(434,137454926962878),(440,59485244978705468047377955252112670764),(441,80273342496835),(443,9224407970883822756002),(445,1860043277463117906),(446,3025410159221038825489),(457,508962287592579097),(458,22079373332),(460,58034195162550194671919126),(465,1477237307995709508),(471,292766415063351318),(474,72542670444341304027775133),(483,15053020595190753755202),(488,932334193106534532),(490,62129185759264),(491,986377388634980484),(493,186923755388948),(498,13429734148748914237484),(499,1207024624592855044),(517,16376406169),(519,1080949682677350421),(532,77380144799408473029337248),(538,169882734207005),(545,436899197473046560),(546,27985223716),(552,29319919505397767492337684),(554,56630687506452),(563,128104446951526),(565,15090697696477651927065),(570,13208868660355175080006),(575,1823994134646661126),(585,9445818439364976550033),(592,5387097861545668386849),(608,104465886683271),(611,5192774756585937829556234781638676),(613,53332152950806),(632,188022998622263),(643,1062977070777794724),(646,3800421137435417001991),(651,1612349146650828807),(654,186923754954777),(655,968374537145360519),(659,67076048199709),(664,3911115115426409390098),(670,15828567481419085398041),(678,107605171299158485925003268),(679,134155989688536),(681,22817841243),(694,16175112385),(696,279808000370424893023302664236),(698,1648379043718479918),(720,9003056068993060470933),(723,1477224662806241285),(746,277331515939669825596911108140),(749,463924093772251201),(760,62126769414176),(771,434205),(773,1787965337627672585),(787,19948161548430509430849540),(788,148380726276937133354443399985792811409452),(790,9445602257235269099673),(792,1823994134176776196),(794,9924825742699498405954),(798,508962289740161053),(800,56630687481876),(803,132506252026009),(806,15089733919008555704326),(808,9445818460804647592017),(811,3449113),(813,3514649),(814,3547417),(817,463918594737479709),(818,3547421),(819,125351909523523),(822,3252517),(826,3252519),(828,1787965339506745350),(833,15089945617330784911409),(835,229252201357332),(839,3547445),(845,3547447),(851,3547457),(857,3481929),(858,1481740908830965798),(862,14610298737421724516418),(863,1026900988382969956),(864,864771401797632064),(866,105015642783906),(874,141302680043584),(881,26296424243129542303227924),(882,963850593599782998),(885,229255422976068),(886,56630687957060),(887,3481957),(889,16376406231),(890,3800484190579985793032),(893,3481959),(896,6752301057431852613767),(899,15053466460350761779266),(903,3481969),(904,972865490711134341),(905,1099010260742307936),(909,1035908187637710950),(910,22817177619),(911,684627416702812184),(912,1008886589873487968),(920,3025572288807624163345),(929,62129319977047),(934,1441214007528112173),(937,596757225045675537248810188957),(938,1261061225534660630),(944,124833028320454756947910681),(952,55531176329224),(953,56631627538454),(955,23690108988),(959,56631627538487),(965,1932092070575652884),(971,59380540940348),(974,53332152950839),(975,57430728741723228793978967),(979,1441256888481579040),(981,56631627538457),(983,463918594066161684),(987,824256599887724694),(988,508962289740120096),(1015,1396163717603188789),(1030,14647106643980540108804),(1038,7584129106),(1049,193520556580881),(1058,208915397091357),(1066,1540287703718486098),(1067,12618036870511105556559),(1074,208930027176004),(1076,106115691282594),(1077,3416421),(1079,1540284404713701401),(1081,4169428086949878964241),(1082,3383639),(1083,119687825583426245176467500),(1084,3383607),(1088,3416445),(1089,508960089374687264),(1092,55531847393312),(1096,3468379734762661847065),(1097,3911115110478472429574),(1100,22817726484),(1102,140753931976926),(1103,188022327394359),(1104,3121521),(1107,31133049881308641494245398),(1108,1080995317645164711),(1109,3210012722242485690388),(1110,463918594938552340),(1112,874016801191287238682191536137),(1113,233657294692450),(1116,436900846405025812),(1118,3416405),(1121,228704928792608),(1123,3579091736498885148704),(1132,1387144422915194909),(1134,17181745321),(1135,1585320400517603353),(1143,104465886789779),(1147,3416373),(1148,3579060193707361017881),(1150,2924885),(1152,463926292459585556),(1155,2089330854743483207648287756910617),(1158,436893148883714068),(1159,3514709),(1165,3383655),(1166,2941285),(1168,1085473625350676640),(1171,2398355982999265525792),(1176,31133049957879183424544806),(1183,27984953404),(1184,7969714102104837128325),(1188,463924093235265568),(1189,436893149017931784),(1192,4169428084752600719442),(1195,26296350433634148407255060),(1197,549492486222348320),(1201,3514711),(1204,13825794191),(1206,391851654850732085),(1209,869283249036984348),(1213,486442091439161376),(1216,125357211033664),(1219,140753059487960),(1222,193521630584864),(1231,3514697),(1232,22817841172),(1233,22817841234),(1235,17181843685),(1237,3800277004653611393031),(1239,229252201357348),(1243,56631627595863),(1244,92369446961173),(1247,4362510361),(1248,125356539945014),(1252,25502113852),(1255,124807321936022),(1257,105016045478050),(1262,436893148883714056),(1264,227056332455986),(1265,188022327492615),(1266,508962289740202016),(1267,2924873),(1270,1387137825643986969),(1272,391858249705660436),(1275,7895909108658213396501),(1276,3579028655863706583048),(1277,864776896871931929),(1280,3210048751038095368212),(1283,369312763308326932),(1285,1540287703248683030),(1289,1396151622304055321),(1291,228704928849985),(1294,134702926586006),(1296,8855468585810406949017),(1297,235299515310100),(1298,194067829268500),(1299,12752183459),(1300,228706002673696),(1306,96718234826099057001496593),(1308,1153058958460068023),(1311,3579060207451256389661),(1313,972861642084778017),(1316,193521630584926),(1319,454916894517370940),(1324,68915486783289988125179969),(1326,6936696433976968110220),(1327,187472101801992),(1328,7584129111),(1329,134155519844545),(1330,193520556818497),(1337,77379554359460933263442077),(1339,3025410157021814226952),(1340,12544812896396155289620),(1341,33249260460539738727956502),(1342,24181099080591836279111688),(1343,131951059804241),(1353,1477237308465479748),(1355,77378373722804218773110941),(1356,1035907085978312785),(1357,7969961814378463568008),(1363,77380144799408472357863581),(1366,23019012164),(1374,32643395485580735895830550),(1377,8302003195060381991048),(1378,126458199326803),(1379,1080981565830127687),(1380,8486204919017993150497),(1386,1153058956312453295),(1387,193520556679200),(1397,1612345298226176038),(1399,1153027620231053345),(1407,1843415),(1408,195720318345317),(1416,306262368525139988),(1425,153933775577107),(1426,279253415614423060),(1432,1396149973036711961),(1433,1603343596663906372),(1437,25501859899),(1443,25501900859),(1464,8892199938872273248409),(1465,193520556695584),(1477,25502253147),(1480,61146779985817524438604509915531132972),(1482,508960088904695816),(1483,77379554359468629844836509),(1485,134156593725656),(1488,195719848542285),(1489,1396151622304153625),(1498,27985223762),(1502,1711434935858372661),(1506,140753864679577),(1509,16376406232),(1514,15369773209),(1520,1540298698834763798),(1528,16175136984),(1532,1612350795918622799),(1545,77380476804772451549896882),(1549,33249260510085932839911446),(1554,137453853221054),(1555,1477242804748099601),(1559,72846082459332233862955144),(1564,12617964804669589348377),(1571,1441187618577842208),(1572,119860593524904),(1573,1585320400517308441),(1581,1441187618913443865),(1586,1008892088639291413),(1587,108209708004949294739537943),(1593,180333933281348),(1595,15369699497),(1615,16376463585),(1618,16376537320),(1619,16376537257),(1628,119687567288493311217205314),(1661,8264848494286016135264),(1663,1013398437112578076),(1683,77378373722800370482389145),(1694,594281345004011761899538546821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c310848501d1 0x1be01287c900b6 0x18842148aa71891 0x12140ae805b0fa6) (w 0x4b203dc0250f92 0x1343e5838b00a6 0x1ec0cc875700de 0x1f4c310807f0e76)) (q (w 0x9601287c900b6 0x582029c30501dd 0x10f45564025804a 0x16c61c80a880b7) (w 0xe2c025839d0eae 0x1f1c00087cd087a 0x33402687cb004a 0x26e406081f8804b))) (q (q (w 0x142025c0250eea 0x27c2028c0cd0c42 0x12c0288757030a 0x943ba843d019a) (w 0x1e43cb404b82c2 0x155c000801f0f9a 0x1343e5804b0fa6 0x3040fd404b804a)) (q (w 0x1f1c01287751372 0x155c12f40518096 0xe2c2a1805100f2 0x9402687cb0fa6) (w 0x14600f80010f9a 0x16d42d6843511b1 0x3a4511890f08ae 0x1f04012877500f2)))) (q (q (q (w 0x1343e5838b003e 0x188402587c7090a 0x3040e7401f80a2 0x1dd4310801f1372) (w 0x14402587c7004a 0x96141801f819a 0x1b22025c11701dd 0x1364d0838b0102)) (q (w 0x14621e84ab1171 0x16e09b81ef05d5 0x7a037c1d1003d 0x7b400f4079839a) (w 0x1fe5b9826a80f7 0xf141de801d0089 0x11610b880e803b 0x20645e888110c9))) (q (q (w 0x7a04bc075003d 0x18640e740a9822e 0x2e610e801e815f 0x7a025c04b003d) (w 0x1b400f40cd81ae 0x3a629f801e80db 0x7a057c0af0009 0x5c3d84107829a)) (q (w 0x32402780dc802f 0x48645986c8809f 0x2432094c48918ed 0xc0a096c38b0846) (w 0x84c00f414d827a 0x9bc48d8bf882af 0x133c4bd85ab0db6 0x344025415d92b6))))) (q (q (q (q (w 0x16e42e280de8097 0x8d456a836882bf 0x329c00f416190d2 0x61663b801e82cf) (w 0x6c4218a61109d 0x42c00f8ca703ea 0x7a057c619015e 0x191c00f419783ca)) (q (w 0x7361a4801e837b 0x73e44c837b0d85 0x2a62028c42100a1 0x1fdc22889210342) (w 0x7c27884ab02ea 0x21340a088410716 0x1b0c43a800100a2 0x2bc060843d08a6))) (q (q (w 0xf4233801e80a3 0x20e41808bd51082 0x10f400080af00a2 0xc042458036807b) (w 0x18640878001002e 0x1e1c021801e806f 0x18640878017007a 0xc6c612403d8002)) (q (w 0x1d0c01e40518c32 0x237402187848343 0x1904060801f03a3 0x5c25580f7136e) (w 0x1864057810f0002 0x5c0e841d5807a 0x74630c810f0002 0x1fd44238b710f09)))) (q (q (q (w 0x7960878001002e 0x5c2b68a210ff9 0x1de20f6c10f0002 0x128c06d80430462) (w 0x7944db8773003e 0x18640878001002e 0x3040e741e583da 0x2bc0d081d503ca)) (q (w 0x31ca0d0c03d087a 0x6945ea82371382 0x128c11882390fe6 0x1a3c43a86b310aa) (w 0x1b3436186c901b6 0xc6406084530c82 0xf41ce843d015e 0x74400f40c18342))) (q (q (w 0xf406080f70ee6 0xdc2dc8376807b 0x43c00080170816 0x2dc469383b4806f) (w 0x400b87f30f06 0x6964b98619021e 0x18b41b783450ef1 0x25cc01e81a5006e)) (q (w 0x5c30c81a10182 0x7a01bc10f0002 0x744010403d8252 0x10c3c640c18c32) (w 0x5c30c81cd0042 0x14244810f0002 0x76c0604129806e 0x1424481290b0e)))))) (q (q (q (q (q (w 0x3060578607006e 0x1e0c41b8279107d 0x8400680431072 0x43c0008017015e) (w 0x18645e285cf0912 0x73401b80050182 0x5e01b80050912 0x122400080fd05c5)) (q (w 0xde04686dc8043 0x256a021c219003d 0x7ac0b140c1830e 0x3f609b8a2705d6) (w 0x33c0418a5d0289 0x28c0a64083844e 0x3e40af82350e3e 0x44407e81eb0106))) (q (q (w 0x1d440f481ef00b6 0xa3c06b870080b7 0x7c403582eb0d8a 0x5f4399801f00b6) (w 0x6ec0b6813702e6 0x40c561405b869a 0x1e243c1801b0f02 0x88c06b812502e6)) (q (w 0x5aa00dc07502da 0x25a46174083822e 0x29c39083d10536 0x344041407580ea) (w 0xbac07d80750107 0x4dc00d86c5031a 0x7f40c0834d0376 0x42c10d401b80b6)))) (q (q (q (w 0x20c25080fb0192 0x7c02d801b03fa 0x5e43b2401b82f2 0x60417f405b8302) (w 0x4dc28f801e80eb 0x28e0f8801e8107 0x22b400f88dd1381 0x43fb862501ce)) (q (w 0x12143ad87f1017a 0x150400f40c98916 0x35e00086d4819f 0x24207cc54b0369) (w 0x11240794091868e 0x3f62a285d481e7 0x311a08bc11504b5 0x30c043412982f2))) (q (q (w 0x51605e88aa810f 0x7a0a6c23d0c51 0xa3c00f4173851a 0x636148801e82fb) (w 0x7a0d0c297003d 0xa6c00f41a58532 0x1ce039801e836b 0x7a038c071003d)) (q (w 0x7ac00f406b80d6 0x73e0e9801e8377 0x7a0e8c20f003d 0x41c284401f842a) (w 0x50405341d3822a 0x2bac48e824c83ab 0xaf44d041e589da 0xe2c45e8445127e))))) (q (q (q (q (w 0x7ae0678bf083d3 0x70413141ed814e 0x1bdc25484a50383 0x42c0f489b70d5e) (w 0x18540a085df0d7e 0x7b424486e5073a 0xdcc06781bd0e42 0x438d80a70212)) (q (w 0x22f405e89a08213 0x2c0432883c483d3 0x1b2405c86ef00be 0x1344d086af037e) (w 0x694311838b03d2 0x1c7c05e89bf0d82 0x1c6c05380cf0212 0x4260ea86bf0002))) (q (q (w 0x29a0eac0ed0ee5 0x29e084810b02ce 0x7b623f871d0c61 0x43b480171011) (w 0x7c61c5825e83df 0x29a0fac0e7114d 0x25c09941f980da 0x8161a2836e83fb)) (q (w 0x83e07f80fb014d 0x1bd2109c10701b9 0x3ec15a82ef03c2 0x17c03680730e42) (w 0x8560008839073a 0x78441f80cf0085 0x246c3778aeb1666 0xf6c0df86c30d92)))) (q (q (q (w 0x36c09880ab1202 0x20e43b9843d0716 0x61441b82150002 0x42c07485e28433) (w 0x8743bf8836843b 0x8643f980011072 0x201410c87f312da 0x441c839d002e)) (q (w 0x2e414a80428433 0x16ac2c48bbc843b 0xe1428a8a7b077a 0x75c0218d3d03c2) (w 0xe7422d810d039e 0x1bec35986d11102 0x43606d8a0b0da6 0x2943f987ef0425))) (q (q (w 0x1fbc08340a581f6 0x3fc02c87f30086 0x20fc08680a5014e 0x3a42e7869b0282) (w 0x1dcc50588370dae 0x20e406d8123023e 0x10f400b88050002 0xe1408b40598432)) (q (w 0x10c02f81270782 0x1fbc083893103c2 0x20dc34d86b301d2 0x227c3b986d70da6) (w 0xe7400b880501ee 0x86421e80011072 0x3fe0a0883e814b 0xad4176832f146a))))))) (q (q (q (q (q (q (w 0x25c390874700ea 0x173c10d831100da 0x201402c80a50fe6 0xcbc4774075802e) (w 0x9ec05183590e42 0x4ac05c804302da 0x86c18880e900ea 0x16405287f30b9e)) (q (w 0x24fa03ac017100a 0x272407884b11126 0x22044f18a0b10aa 0x1d434f86a110ea) (w 0x201441d821b0622 0x10f40008839002e 0x173c05287f300b2 0x1ec331878280eb))) (q (q (w 0x273c05189d319f6 0x49c2d080b90086 0x441c87a900ea 0x16410c8017100a) (w 0x173c07480a50fe6 0xbc40dd823480eb 0x4363db86c50566 0x1fcc086807900e9)) (q (w 0x1d63d48059014a 0x5c208bc67318cd 0x240437480c31236 0x13b40df80cd049a) (w 0x33c0c680b8823f 0x48c40e883e8247 0x1dcc07a80f1023e 0x43403a8837042a)))) (q (q (q (w 0x1ea440a80a50fe6 0x10f40008839073a 0x246c08b407580b2 0x1ba40238003014a) (w 0x240412681e50166 0x73c41b84ed0ee6 0xe7440a81bf0152 0x6421e80011072)) (q (w 0x1ad4549401980ea 0x14141c2842509d6 0x5f412580850e8e 0x173c02180b903c2) (w 0x48c41f839d01d2 0x20da023c0011072 0x48c41f8047103a 0x16421e87a9021a))) (q (q (w 0x6600c807500e6 0x6600c80a50fe5 0x1cc0e8804f014d 0x1b140e1404780da) (w 0x16605480cd014e 0x1d617589d3003d 0x4ec011863507cd 0x34a011c1490296)) (q (w 0x6841b74085834e 0x4400580a6814b 0x1cc084400b802a 0x93c05c401180da) (w 0x6441540158496 0x3d634183c681e3 0xa2084c23b0485 0xe1c07e4027804e))))) (q (q (q (q (w 0x3f65fc88928053 0x29a08bc1e102ad 0x260098009001e 0x2e5a007c19700f5) (w 0x4e0cf836f004a 0x1d92012c0e50ea9 0x76c40340f181e2 0x15541c28080823f)) (q (w 0x20608a850503a6 0x1d6a091c1a90b41 0x442093c7eb015e 0xf942fd412b8206) (w 0xd209dc881127e 0x2d1c01440358832 0xc4444081b3127e 0x52e1858b3a8053))) (q (q (w 0x1d943b787b90ecd 0x5c630e820482af 0x5f60c081750ef5 0x1a8c35286570a79) (w 0x173c07485de831b 0x68e0d181fc8343 0xbc42e288a90c19 0xe342d341a785da)) (q (w 0x2a5c0b983428387 0x12140c241d18012 0x7960468a2883a7 0x70a0fecb8b1721) (w 0x21a20e1c38d072a 0x240b142058012 0x84e00483d682c7 0x49210ac00914e5)))) (q (q (q (w 0x243a941258012 0x7fe00481fe8433 0x95210fc00913a5 0x2406942238012) (w 0x146004805081a7 0x3a0b0c00902c1 0x24009400f8012 0x16600480588027)) (q (w 0x65a042c0090109 0x2403a41978012 0x26004810c80eb 0x42086c4190745) (w 0x31e099812f018e 0x78c12080550051 0xcdc1ab89270d42 0xa61888181054e))) (q (q (w 0x302097c0b30c4d 0x18c53e40c18632 0x110407e83a101c6 0x246c22985b1087e) (w 0x243436e86db117a 0xe1c0ac40e3931a 0x56652f845881fb 0x16d433781c713d9)) (q (w 0x1c3c22981ed0212 0x18c34788bd0d0e 0xe3437386dd0dc2 0x26344fc83750716) (w 0x222031c421121a 0x281c47b838b0882 0x9407286551622 0x18e0bd80628213)))))) (q (q (q (q (q (w 0xd1411884bf034d 0x2c4401280db0ffa 0x19740bd86190002 0x211c1c589a10d9a) (w 0x18c02286190342 0x11630c81a0804b 0x1d72012c0bd0049 0xcc3ae40638302)) (q (w 0x1d9c36e80e9008a 0x43b481f7099e 0x18a019c76f0842 0xcc0fb8767008a) (w 0x401287690ede 0x116447e8b32804b 0x26fc06a40338716 0x77c0198837008a))) (q (q (w 0x943b28839107e 0x18e242800108b6 0x7f20f6c0e9130d 0x21ac440870f1742) (w 0x1b74370830b062e 0x13b4210898d0f72 0x9c1ab41fd8aae 0x1b743538687135e)) (q (w 0xc442f884cf0dce 0x89e0ef89a0804f 0x67e0cf81d10025 0x1142a789bf1009) (w 0xca0e8c0e90b9e 0x2bfc41c883703be 0x1d720e8c00103a2 0x7b45318767045e)))) (q (q (q (w 0x1da43b28617001a 0x20fa0e8c00103a2 0x9403181d115fe 0x18e0ed8840804b) (w 0x55401380ab1485 0x4ba0e8c4211086 0x24344ee820b0742 0x21c0c0833713ca)) (q (w 0xa9c0e884ed0716 0x21e210810f0362 0x133c097c0ad0db9 0x2a6c098816d0156) (w 0x76c3fa83110206 0x108408f8063010e 0x84008803d0002 0x2132031c489002e))) (q (q (w 0x8a043c0010052 0xbc12f80238cca 0x2ac444878d009a 0x2a6c098816d032a) (w 0x1d3c04387fd0206 0x1abc36e810d1066 0x211c188838b127e 0x18c426884f101e)) (q (w 0x43c0d880170002 0x12240108011007a 0x21e0fb883680c7 0x40318839107e) (w 0x102a031c025007a 0x18c25c8617000e 0x1e01284890002 0x40f781cb1081))))) (q (q (q (q (w 0x2c440158108804b 0x5ec07289ab065a 0x27c1538767017a 0x80405c402b85ae) (w 0x1c1c21b4063803e 0x168c2d4801d0afa 0x814399824f0846 0x4341b484930aa6)) (q (w 0x1abc3b58219121e 0x2f40f380b30de2 0x6fc026824d088a 0xac276838b00c6) (w 0x416b809f004a 0x1140d284c30c2a 0x33c65285b90122 0x2f40df804c803b))) (q (q (w 0x1d6c3fb87f500c6 0x16fc048801d1826 0x7340228ca50b72 0x18540678001034a) (w 0x105c02f8158803b 0x15540da85a90172 0x1bbc12e8b010e7e 0x13436481bf0d66)) (q (w 0x269c40389811342 0x743ae8809017a 0x7630a80cf0002 0x89c276812100c5) (w 0x20dc41c80911826 0x329424285b90b7e 0x40d281cd008a 0x2e6a012c615019e)))) (q (q (q (w 0x354402800d801a 0x33c30a801d004a 0x76003800108b6 0x12140064025937e) (w 0xa2006c6150002 0x84c00540298b0e 0x159c079806b00e2 0x22742d4857d002a)) (q (w 0x133c25184170446 0x1d6c0b3818114ca 0x20cc39981b50052 0xe2c188893f0dba) (w 0x185406781410ece 0x32005c0010ed2 0x940058765019e 0x7aa005c007003a))) (q (q (w 0x1e003800b0912 0x172005c0bd08a9 0x32e41e3860b0c9a 0xe740c884430952) (w 0x21d45f085f6801b 0x292436e86db1102 0x13143bb8950803b 0x98446340258842)) (q (w 0xc644ad40298316 0x2e542d588b08057 0x108401b8c4a80bb 0x20d400289f70ec6) (w 0x108451f4037800e 0x472031c03702ea 0x1dbc00b880f0316 0x1ae01b806311f2)))))))) (q (q (q (q (q (q (q (w 0x61c625805d0181 0x164202ec39d0842 0x156c0a6870f0ae2 0x25ec37085eb0aba) (w 0x62c31e84cf0056 0x1743ad80170fd6 0x108401284a50952 0x1fe43fe87f70092)) (q (w 0x404f803700d6 0x8342b881ae806f 0x157448d870f17f2 0x1b842d585e90bd6) (w 0xac4bd88830db6 0x10840c38319099e 0x14408882f0ec6 0x1260008007106a))) (q (q (w 0x43b480b503c9 0x1c6276890680d7 0xb5c022866700b9 0x36c0d340918842) (w 0xd942b784111836 0x3063cf85c51472 0x312a02ec7ff00b9 0x24402e830f144a)) (q (w 0x17621082d7016a 0x246c38782590a25 0x1b84254820d0ae2 0x17ac2ae855b0db6) (w 0x25ec26780250b56 0x6c418c802b0886 0x1084035839d00ba 0x9425180508057)))) (q (q (q (w 0x2b243ae8319068a 0xac0b681870316 0x22c4625402b8002 0x21ba028c1871296) (w 0x106413186fd12c6 0x211c2768051083a 0x21342218827008a 0x2b1c16b81870002)) (q (w 0x1463b78001109a 0x3ac36e8ad70019 0x229c014808d01c2 0x213c4138051101e) (w 0x44268007158e 0xac3b78187016a 0xa2006c049006e 0x2134563880f0956))) (q (q (w 0x124006801700c6 0x1dea006c001000e 0x7f43c28027008a 0x1e1c21087890efa) (w 0x1e12013c17b0002 0x10843be804500e2 0x9e01380010f0e 0x1e0401389bf0ef5)) (q (w 0x9e3c6817b000e 0x5c17d84ab0049 0x1e343c380270ea2 0x4003800d0f02) (w 0x1d1c30c80a4801b 0x5b40c1832f100a 0x3b44ab86e3114e 0xc6405a80011072))))) (q (q (q (q (w 0x28e42f38526804b 0x2012013c4a30c32 0x441c802703ea 0x20ac3c180250fe6) (w 0x9e006800701e2 0xe7400084ed0181 0x20da014c3450c32 0x20e44028029008a)) (q (w 0x224401287f30002 0x3c44158783004e 0x201a006c00d000e 0x682012c767002e) (w 0x143b140278c2e 0x203c00b876e8053 0xde5ea80248057 0x1e1c0d087ab0f09))) (q (q (w 0x5c3a886250002 0x1cd2024c0070f02 0xe2c06d88730346 0x122c0c287850ee6) (w 0x43c389bf0ea2 0x1243bd80070f02 0x36303878d001a 0x12607c88a10619)) (q (w 0x20b2009c6250025 0x441781f7030a 0x146003810f091a 0x12340c28151106d) (w 0x29840288007021e 0x4fc320405180a2 0x17621e82a7101a 0x3c4014874303dd)))) (q (q (q (w 0x117a031c00700a2 0x26449f88750a62 0x94445c86dd0db6 0x10842558a49003a) (w 0xc440008849158a 0x14401480f100c6 0x6143b3401d800e 0x15740d9406b891a)) (q (w 0xb1448781c70e5a 0xdc2038c3111132 0x17dc0a5855d0b56 0x1b4c44086fb0366) (w 0x1bb41c383110da2 0x10f44a884a50842 0x17dc2d58c66811b 0x1abc35688811236))) (q (q (w 0x23450580410786 0x19d402e8071035a 0x12a465c83c70cda 0x25441c3838d094a) (w 0x1084024843d0dda 0x6c4188834d073a 0x14401480f100c6 0x740fb801d000e)) (q (w 0x2134005802a803b 0x7400388350002 0x1a420e83be8017 0x20cc2528cb91126) (w 0x1b4436e885510ae 0xc322843d0d5e 0x154120813a8007 0x6b433c87050006)))))) (q (q (q (q (q (w 0xc4421e82a70a1a 0xe06180b3137e 0x73c03c820f0011 0x268c42380e90a0e) (w 0x24fc0d983850aaa 0x1ff450b88bd1102 0x213456381550006 0x10f442788270002)) (q (w 0x85c1888007106a 0xe00e883f0016 0x8141a381730429 0x1a4c0f4882c8017) (w 0x1fc41538b31008a 0x1894009819f065e 0x1c00287631006 0x1fda00ec003001a))) (q (q (w 0x4c0cf832f028a 0x40f788090c4a 0x12605e87ae8083 0x1dcc5e585cf0fe9) (w 0x1243f580e70192 0x7400680030082 0x146312819e8093 0x39c3b98027100d)) (q (w 0x74020804900a2 0x92024c00d0006 0x1d6c07b8773008a 0x1dcc01b4055802e) (w 0x1543f5875d01ee 0x36c3b98024806f 0x122c67f80c7030a 0x51c01b80510eba)))) (q (q (q (w 0x34001801d0082 0x3a464f401d8092 0xe4c013882c806f 0x143b1801d0006) (w 0x26fc00e4005800e 0x61440e88408083 0x10f400087690916 0x14618881d88093)) (q (w 0x61406d87730fe9 0x1d6c2458199018e 0x278439180f880ab 0x10f41a682a700a2) (w 0x684138876680a3 0x6640ce87330c2e 0x83c008894080bb 0x1d9c24580c701f6))) (q (q (w 0x17430b81a114c2 0x104024805100aa 0x34001801d000a 0x18940058012800b) (w 0x6143b988468017 0x442680c701b6 0x1043b781990916 0x340018005106a)) (q (w 0x1c01d4003800e 0x164df80030b0e 0x1b8c4ab832f15dd 0x3432087f6801b) (w 0x131a006c0bd0632 0x2c3bc4011817a 0x4073800d0022 0x28e426b8170801b))))) (q (q (q (q (w 0x342ef85b9034a 0x1c0e681a5091a 0x1400180cf021e 0x56c04d8088801b) (w 0x1b4434c868d071a 0x1e2c3b988ad1402 0x3b405e839d1416 0x1fac21e82a70a1a)) (q (w 0x440487ff000a 0x8440a14011801a 0x13b436186c9073a 0x684403898114f2) (w 0x1ffc404801105ae 0x2f421e8001001a 0x26fc0018615000a 0x12942548262800b))) (q (q (w 0x246c35981c0801b 0x1b0c36484a50952 0xe744d18011936e 0x10f40d881ef004a) (w 0xc0a080248027 0x13cc009401d800a 0xa40018587003a 0xa009c007000a)) (q (w 0x293c420401d8282 0x4c1888001003a 0x176c00380050052 0x14014843d0026) (w 0x28742ef4013800e 0x36c07b875b068a 0x1d7400e87670ee6 0x1da406786210052)))) (q (q (q (w 0x1c00980f1037a 0xee00280010006 0x3c40de876b03b1 0xec18880030026) (w 0xee00380050052 0x7845758bb50ded 0x1d6c2ef85bf05de 0x1d9c3b980db0076)) (q (w 0x6f40678769003a 0x1884014843d0002 0x1c002801301e2 0x6ec17540038006) (w 0x163c20b8094800b 0x6a428240078b1a 0xc30f80848027 0x10c10f84c0803b))) (q (q (w 0x203a00fc0a3003e 0x1cc10e403b808a 0x540094041814e 0x41c05c81150492) (w 0x48c07740138006 0x1260018080802b 0xac01e879d0051 0xae0a087fd0ede)) (q (w 0x2c9462d80ab00a5 0xc0c8818d066e 0x27e401a865480a3 0x41c02840358236) (w 0xac0a087fd109e 0x50401d8003013e 0xc08a80148057 0x2b405581b6802b))))))) (q (q (q (q (q (q (w 0x108426786dd0092 0x41c0748015060a 0x5201dc0030056 0x56001810701d2) (w 0x10c133812502f9 0x13c020806d0172 0x408a810701d2 0xec1a680438006)) (q (w 0xee261803b00b6 0x256c251891b08e9 0x133c463821f0db6 0x1b421e839d0172) (w 0x13c0208029060a 0x41c074803d002a 0x108400081ef022a 0x10c001802b0076))) (q (q (w 0x34a020c003015e 0x1d72021c0030336 0x10601d8041008a 0x2af4351855d0545) (w 0x126072833718b6 0x95c0bd842102b9 0xc00a830502c6 0x263405b812e80a3)) (q (w 0x114029c9fb0ef6 0x35c00a830500a2 0x27c015803b0342 0xc06e40158082) (w 0xee00180de8057 0x342020c00301dd 0xc08540518006 0x16e001811480ab)))) (q (q (q (w 0x4f202ec003026d 0xc0a740638006 0x1b6001811080d3 0x5aa038c00302c5) (w 0xc0b740738006 0x206001817680f3 0x712042c0030371 0xc0e440898006)) (q (w 0x24600181d6811b 0x7ea04ac00303e5 0xc0ff40998006 0x28e00182068137) (w 0x1532052c0030435 0xc05040af8006 0x2ce00180ca8143 0x62205ac0030175))) (q (q (w 0xc0a940b98006 0x2f600180d88177 0x41a060c0030449 0xc0af40c38006) (w 0x2a600180a8818f 0x33200dc0030035 0xc02740c98006 0x11e0018046809f)) (q (w 0x1ea007c003001d 0xc037407b8006 0x12e001804a80df 0x20a02cc00300b1) (w 0xc0cb40838006 0x33600181268197 0x682001c0030255 0x5407f40cf8c42))))) (q (q (q (q (w 0x34e0458a0681a3 0x612068c02701a1 0xc4c06940d5891a 0x2e8c0f185b50092) (w 0x5e407283af1426 0x4a430588768093 0x1a7c591817f0e9a 0x12434c88790cb6)) (q (w 0x3940bc8337075e 0x74c01e87648093 0xf464f80f0807b 0xf6074801500b6) (w 0x20ec068809f0091 0x11440280011072 0x3a464f8015007a 0x9c3f9403d80b6))) (q (q (w 0x29a00ac03d002a 0x30c02d8091009e 0x5043b74027802a 0xf600a8083004e) (w 0x9c3b780cf00d5 0x13cc01e80e9003e 0xf600a807b0186 0x1af40b281390061)) (q (w 0x5241fe83e30922 0x1b743328c4b0992 0x1e34062802f0caa 0x20fc41380c1015a) (w 0x2ac03d83050282 0x20c01e801b00de 0x5416b845b0406 0x43c06a403183a6)))) (q (q (q (w 0x29a018c03d0062 0x1bc02e808d0166 0xdc018403d802a 0x3c407403180b6) (w 0x3e01880150282 0x1d94018c0ad1451 0x114c2d68844806f 0x24a022c8bd1102)) (q (w 0xb403b8057058e 0x87c30180130906 0x1ec050806d0012 0x171c03c8083004e) (w 0x16c00a806f0b42 0x1a004c0c301d2 0x15bc13b87470aaa 0xb430980670a0e))) (q (q (w 0xba423881190072 0x1c2c00480db020a 0xbc03e865d008a 0xdc0188783018a) (w 0x1d42d085c10356 0x17402d818501d2 0x1ec18280c30142 0x3c2c3806f0156)) (q (w 0xf4013801b069a 0x3540e980150106 0x30c074801f004e 0x3a464f801500f6) (w 0x14c402400780b6 0x9c01e875d03a6 0x1ec18280830196 0x26003800f002a)))))) (q (q (q (q (q (w 0x39c30b83991009 0x200c013803d0eba 0x3a403c80cb003e 0x30c03d80070012) (w 0x19bc0574007802a 0x1114375863109ea 0x2fc058806110d6 0x20cc09689dd0dba)) (q (w 0x261c5818b0846 0x30405380a90081 0x1da40fb876e801f 0x77442340138ece) (w 0x309a00ac0071086 0x1c440fc401f93ce 0x8ac2f940278266 0x1fd40248840805b))) (q (q (w 0xc6003809f1086 0xde184833106ad 0x1602e834b0009 0x230a01cc31503e1) (w 0x20dc3c28421008a 0xba01ec007108e 0xc54011c1f10046 0x22240048949009a)) (q (w 0x154389884f0f1a 0x1e0a017c38b02da 0xbc2ab81db0072 0x2ec01e8489013e) (w 0x102c014816d0156 0x20e2017c05502ce 0xf4017884d03b6 0x4c40b680ab0176)))) (q (q (q (w 0xa42448021004e 0x15420581670002 0x1c21e8a58804f 0x21345638010805f) (w 0x10f40178a611346 0x4013845b0032 0x1542058167013e 0x9ec08b82e08023)) (q (w 0x2d4350869306b2 0x211c3fe838b066e 0x2fe407a4019800e 0x17ac353891b06b2) (w 0x1b9c36d85ab0bd2 0xcdc44184cf12b6 0x1fd442088370842 0x9e003809f1086))) (q (q (w 0x9c0ed81f71071 0xac0b682a50032 0x12c0548135060a 0x8408080a700a2) (w 0x102c0b380010912 0x6600880db00aa 0x6401484cb01e1 0x154205801101b6)) (q (w 0x1c3b888468023 0xe740c98b948033 0x6453088410e92 0x26401480f114fe) (w 0x4402f8097008e 0x1540b380010816 0x40b38013000e 0xd2008c00700aa))))) (q (q (q (q (w 0xb41dc85610116 0x17a428b85110a26 0x99438483c70aea 0x1bdc01b846b11be) (w 0x2d435086550dba 0x213442784ed1292 0x541ea88890716 0xf543fe40138322)) (q (w 0x6440b380130fea 0x4404f80550002 0x59c4234013800e 0x20d200ac00700aa) (w 0x213441f86f303aa 0x5402a800102ce 0x640b387fc8033 0x4018401980aa))) (q (q (w 0x20e441d80488043 0x404f80550de6 0x9e00880130032 0x1ba43b088310091) (w 0x2072015c38b1666 0x1a4c013802b158a 0x6404f80210442 0x8600080110026)) (q (w 0x1fd43f986f3053d 0x4400980190042 0x162008c00700aa 0x1540388069012a) (w 0x132009c011000a 0x1e9c00140218046 0x1e3418a84c302ae 0x132400688350d42)))) (q (q (q (w 0x209c00d86f71112 0x4c1c580b50dba 0x54000884d0022 0xe003805502ce) (w 0x252400180b70041 0xe2c44483150012 0x213442788270f1a 0x4c00d8001002a)) (q (w 0xe008805502ce 0x2940ab80a9041d 0x2ac05b831500e6 0x1b74110803d0f0a) (w 0x4c0018421099e 0x6c02a84c302ce 0x822001c0070022 0x147441a86c30422))) (q (q (w 0xe2c57f84ed0ede 0x213441387130f1a 0xb5c0008015107e 0x44009805502ce) (w 0x21c41c40098006 0x7dc3b4400d800e 0x1152008c0070ece 0x21043c2882d016e)) (q (w 0x1eac3c0401b800e 0x4400d81690f0e 0x2400680b915fe 0xe00080030026) (w 0x972004c0c902c1 0x1fc337400d8d5e 0x19c5ca4011815e 0x7dc4034013831e))))))))) (q (q (q (q (w 0x59c40780011012 0x6e003800300aa 0x10406380630011 0x6c30c80550076) (w 0x26c04e80a68013 0x20405180cb0112 0x1600d805d000a 0x10c042800d0e9d)) (q (w 0x5c3b78619017a 0xe2c02a8167107e 0x42006c0150036 0x1bbc36e811300ca) (w 0x1b3436488bd0cba 0x343c6840f0a3a 0xe2c276817b01ca 0x1dbc426883f109e))) (q (q (w 0x5c00080150ffa 0x27c00d805502ce 0x7dc0f7400d800a 0x1c0068003004a) (w 0x29dc1cd80fc8023 0x19c00981c3121a 0x5ec07280ab007e 0x10c004800f0e92)) (q (w 0x18640b380bd012a 0x44210801b00aa 0x442087f51086 0x26003800d000a) (w 0x1e1405b818701c5 0x442188410012 0x1c008800d0842 0xf540bd80108013)))) (q (q (q (w 0xca004c00d0012 0x309c3a3804318ca 0xe2c59986f1133e 0x2441b88390eca) (w 0x5c0008619001a 0x332004c0070036 0xa40f780050efe 0x245318003004a)) (q (w 0xe00380550036 0x2426180050031 0x60c1be400d8006 0x20b43a48785087a) (w 0x298c047800b003a 0x1402a801b0012 0x1d12003c0070006 0x343b98b33003e))) (q (w 0x24531808f003a 0xc00280550036 0x1e1a006c0070716 0x34562874b0e62) (w 0x2c04780070716 0x298c0018005003a 0x402a801b0012 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h92 h106 h123 h124 h127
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
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722930 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4066,(R u1 Z9 1),(R u1 Z9 1)⟩,Z988,(R u37 Z1969 37),(R u127 Z3246 127)⟩,⟨Z284,Z1202,(R Z2221 u123 123),Z3524⟩,⟨Z547,(R u85 Z1493 85),(R (R Z2567 u52 52) u58 58),Z3810⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1703 65) 101),(R u127 Z2849 127),Z3951⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2028 36),(R u124 Z3307 124)⟩,⟨(R u65 Z441 65),Z1231,(R (R Z2376 u106 106) u126 126),Z3615⟩,⟨Z598,Z1537,Z2632,Z3868⟩,⟨Z820,(R u36 Z1775 36),Z2906,Z3991⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u57 (R u42 Z2074 42) 57),Z3341⟩,⟨(R u42 Z478 42),(R (R Z1311 u28 28) u58 58),(R Z2430 u79 79),Z3670⟩,⟨(R (R Z666 u69 69) u79 79),(R u127 Z1583 127),(R u124 Z2691 124),Z3904⟩,⟨Z901,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2939 121),(R Z4019 u20 20)⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3452⟩,⟨Z516,(R Z1367 u59 59),Z2482,Z3761⟩,⟨(R u15 Z734 15),Z1635,(R u62 Z2771 62),Z3927⟩,⟨Z936,(R u37 Z1908 37),(R u124 (R (R Z3101 u92 92) u123 123) 124),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1022,(R u101 Z1987 101),(R u127 Z3253 127)⟩,⟨Z336,Z1216,(R u124 Z2259 124),Z3566⟩,⟨(R Z559 u79 79),(R u62 Z1504 62),Z2591,Z3825⟩,⟨Z791,(R u36 Z1724 36),Z2862,Z3955⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),Z2045,Z3318⟩,⟨(R u65 Z450 65),(R u57 Z1248 57),Z2387,Z3620⟩,⟨Z609,(R Z1548 u126 126),(R Z2641 u123 123),Z3876⟩,⟨(R Z825 u79 79),Z1808,Z2911,Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4148,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u121 Z2106 121),Z3372⟩,⟨Z488,Z1331,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3712⟩,⟨(R Z694 u46 46),(R u127 Z1592 127),(R u37 (R u21 Z2719 21) 37),Z3910⟩,⟨Z920,(R u101 Z1889 101),(R u121 Z2943 121),(R Z4025 u20 20)⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1157 85),Z2197,Z3467⟩,⟨Z520,Z1384,Z2487,Z3775⟩,⟨(R u15 Z747 15),(R Z1654 u92 92),Z2798,Z3933⟩,⟨(R Z959 u20 20),(R u101 Z1932 101),(R u62 (R u57 Z3111 57) 62),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u101 Z1998 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z402,Z1221,(R u37 Z2291 37),Z3572⟩,⟨Z567,(R u62 Z1513 62),(R (R Z2615 u52 52) u59 59),Z3830⟩,⟨Z796,(R u42 Z1732 42),(R (R Z2884 u52 52) u64 64),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),Z2052,Z3325⟩,⟨(R u42 Z466 42),(R u121 Z1271 121),(R u15 Z2400 15),Z3654⟩,⟨(R Z615 u92 92),Z1554,Z2674,Z3881⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1814 u100 100),(R u57 Z2926 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R (R (R u42 Z2139 42) u44 44) u46 46),Z3415⟩,⟨Z499,(R Z1338 u92 92),Z2462,Z3718⟩,⟨Z711,Z1614,(R u101 (R u85 Z2745 85) 101),Z3918⟩,⟨Z924,(R u101 Z1894 101),(R u124 (R u121 Z2976 121) 124),(R Z4029 u20 20)⟩⟩,⟨⟨Z179,(R u85 Z1167 85),Z2203,Z3496⟩,⟨(R u15 Z525 15),(R (R Z1392 u92 92) u123 123),Z2537,Z3782⟩,⟨(R u15 Z779 15),(R Z1658 u92 92),Z2812,Z3941⟩,⟨Z970,(R u101 Z1937 101),(R u62 Z3167 62),Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4087,Z35,Z35⟩,(R Z1039 u92 92),(R u36 Z2016 36),(R u127 (R u124 Z3297 124) 127)⟩,⟨(R u1 Z408 1),Z1226,(R u101 Z2320 101),Z3578⟩,⟨(R (R Z590 u28 28) u44 44),(R u62 Z1519 62),(R Z2620 u59 59),Z3835⟩,⟨Z816,(R u36 Z1770 36),Z2892,Z3986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R Z2060 u100 100),Z3333⟩,⟨Z473,Z1282,(R u127 Z2414 127),Z3661⟩,⟨(R u15 Z619 15),(R u15 Z1561 15),(R u124 Z2682 124),Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),(R u121 Z2931 121),Z4009⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1130 21),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3436⟩,⟨(R Z510 u106 106),(R (R Z1363 u28 28) u59 59),Z2473,Z3756⟩,⟨Z722,(R Z1630 u64 64),Z2765,Z3923⟩,⟨Z929,(R u101 Z1901 101),(R u124 Z3092 124),Z4036⟩⟩,⟨⟨(R Z190 u100 100),Z1180,Z2214,Z3506⟩,⟨Z532,(R u85 Z1481 85),(R (R Z2562 u52 52) u58 58),Z3787⟩,⟨(R u15 Z783 15),(R u37 (R u1 Z1677 1) 37),Z2838,Z3945⟩,⟨Z981,Z1958,(R u62 (R (R Z3183 u46 46) u58 58) 62),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,(R u37 Z1970 37),(R u127 Z3247 127)⟩,⟨Z287,Z1213,(R Z2222 u123 123),Z3525⟩,⟨Z548,Z1496,Z2588,Z3816⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),(R u127 Z2850 127),Z3952⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4093,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1060 85),(R u36 Z2029 36),(R u124 Z3308 124)⟩,⟨(R u65 Z443 65),Z1232,Z2382,Z3616⟩,⟨Z600,Z1538,Z2633,Z3873⟩,⟨Z821,Z1782,Z2907,Z3997⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3351⟩,⟨(R u42 Z479 42),(R (R Z1312 u28 28) u58 58),Z2435,Z3707⟩,⟨(R (R Z668 u69 69) u79 79),Z1584,(R Z2696 u100 100),Z3905⟩,⟨Z903,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2940 121),(R Z4020 u20 20)⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3454⟩,⟨(R u15 Z517 15),Z1378,Z2484,Z3762⟩,⟨(R u15 Z736 15),Z1636,Z2776,Z3930⟩,⟨Z954,(R u37 Z1909 37),(R u124 (R (R Z3102 u92 92) u123 123) 124),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4073,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,(R u101 Z1995 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R (R Z352 u69 69) u79 79),Z1217,(R u124 Z2268 124),Z3568⟩,⟨(R Z560 u79 79),(R u62 Z1507 62),Z2592,Z3827⟩,⟨Z793,(R u42 (R u36 Z1726 36) 42),Z2875,Z3956⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),Z2046,Z3319⟩,⟨Z459,(R u57 Z1251 57),(R u15 Z2389 15),Z3651⟩,⟨(R Z612 u92 92),(R Z1550 u126 126),(R Z2642 u123 123),Z3877⟩,⟨(R Z826 u79 79),Z1809,(R u57 Z2923 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R Z2112 u106 106),Z3375⟩,⟨Z491,(R Z1335 u92 92),(R (R Z2459 u46 46) u64 64),Z3713⟩,⟨(R Z697 u46 46),(R u127 Z1597 127),(R u37 (R u21 Z2720 21) 37),Z3911⟩,⟨Z921,(R u101 Z1890 101),(R u121 Z2944 121),(R Z4026 u20 20)⟩⟩,⟨⟨Z173,(R u85 Z1158 85),Z2198,Z3488⟩,⟨Z521,(R (R Z1389 u92 92) u123 123),Z2488,Z3776⟩,⟨(R u15 Z748 15),(R Z1655 u92 92),(R Z2803 u126 126),Z3934⟩,⟨Z967,(R u101 Z1933 101),(R u62 (R u57 Z3112 57) 62),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1036 u92 92),(R u101 Z1999 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z403,Z1222,(R u101 Z2310 101),Z3574⟩,⟨(R Z587 u44 44),(R u62 Z1515 62),(R (R Z2616 u52 52) u59 59),Z3831⟩,⟨Z797,Z1757,(R (R Z2885 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),Z2057,Z3327⟩,⟨(R u42 Z469 42),(R u121 Z1274 121),Z2409,Z3656⟩,⟨(R Z616 u92 92),(R u15 Z1556 15),(R u124 Z2675 124),Z3895⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1815 u100 100),(R u57 Z2927 57),Z4006⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1111 85),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3432⟩,⟨Z502,Z1339,Z2464,Z3721⟩,⟨Z718,(R Z1627 u28 28),(R u101 (R u85 Z2746 85) 101),Z3920⟩,⟨Z925,(R u101 Z1895 101),(R u121 Z2981 121),(R Z4030 u20 20)⟩⟩,⟨⟨Z181,(R u85 Z1168 85),Z2205,Z3500⟩,⟨Z528,(R Z1393 u123 123),Z2541,Z3783⟩,⟨(R u15 Z780 15),Z1659,Z2813,Z3942⟩,⟨Z971,(R u101 Z1938 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4088,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1040 u92 92),(R u36 Z2017 36),(R u127 Z3298 127)⟩,⟨Z429,Z1227,Z2325,Z3579⟩,⟨(R (R Z591 u28 28) u44 44),Z1527,Z2626,Z3854⟩,⟨Z817,(R u36 Z1771 36),Z2894,Z3987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),Z2064,Z3335⟩,⟨(R u42 Z474 42),Z1288,(R u127 Z2416 127),Z3663⟩,⟨(R u15 Z622 15),(R u15 Z1565 15),(R u124 Z2684 124),(R Z3900 u20 20)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R u121 Z2932 121),Z4010⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1131 21),Z2170,Z3437⟩,⟨Z512,(R (R Z1364 u28 28) u59 59),Z2474,Z3758⟩,⟨Z723,(R (R Z1631 u28 28) u64 64),(R u62 Z2767 62),Z3924⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u124 Z3095 124),Z4037⟩⟩,⟨⟨(R Z191 u100 100),Z1182,(R Z2217 u123 123),Z3517⟩,⟨Z541,(R u85 Z1482 85),(R (R Z2563 u52 52) u58 58),Z3789⟩,⟨(R u15 Z784 15),(R u37 (R u1 Z1678 1) 37),Z2839,Z3946⟩,⟨Z982,(R u37 Z1959 37),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,(R u101 Z1985 101),(R u127 Z3251 127)⟩,⟨Z288,Z1214,(R u124 Z2255 124),Z3563⟩,⟨Z554,Z1500,Z2589,Z3817⟩,⟨Z789,Z1712,Z2855,Z3953⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1061 85),(R u36 Z2030 36),(R u124 Z3309 124)⟩,⟨(R u65 Z446 65),Z1235,Z2383,Z3618⟩,⟨Z604,Z1540,Z2636,Z3874⟩,⟨Z822,Z1785,Z2908,Z3998⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R u57 Z2080 57),Z3352⟩,⟨Z480,(R Z1313 u58 58),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3708⟩,⟨(R (R Z670 u69 69) u79 79),(R u127 Z1586 127),(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨(R Z904 u20 20),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2941 121),(R Z4021 u20 20)⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨(R u15 Z518 15),Z1379,Z2485,Z3763⟩,⟨(R u15 Z737 15),Z1640,Z2792,Z3931⟩,⟨Z956,(R u37 Z1911 37),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R u101 Z1996 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z400,Z1219,(R (R Z2271 u100 100) u106 106),Z3569⟩,⟨(R Z564 u79 79),Z1511,Z2593,Z3828⟩,⟨Z794,(R u42 (R u36 Z1727 36) 42),(R (R Z2880 u52 52) u64 64),Z3957⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),Z2047,Z3321⟩,⟨Z462,(R u121 Z1265 121),(R u15 Z2391 15),Z3652⟩,⟨Z613,(R Z1551 u126 126),(R Z2644 u123 123),Z3878⟩,⟨Z830,Z1811,(R u57 Z2924 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u42 Z2126 42),Z3403⟩,⟨Z496,(R Z1336 u92 92),(R (R Z2460 u44 44) u64 64),Z3715⟩,⟨Z698,Z1606,(R u101 (R u85 Z2736 85) 101),Z3913⟩,⟨Z922,(R u101 Z1891 101),(R (R u121 Z2945 121) u123 123),(R Z4027 u20 20)⟩⟩,⟨⟨Z175,(R u85 Z1159 85),Z2200,Z3491⟩,⟨Z522,(R (R Z1390 u92 92) u123 123),(R u57 Z2490 57),Z3778⟩,⟨Z777,Z1656,(R Z2804 u126 126),Z3935⟩,⟨Z968,(R u101 Z1934 101),(R u127 (R u121 Z3143 121) 127),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),(R u101 Z2000 101),(R u127 (R u124 Z3295 124) 127)⟩,⟨Z404,Z1223,(R u101 Z2311 101),Z3575⟩,⟨(R (R Z588 u28 28) u44 44),(R u62 Z1516 62),(R (R Z2618 u52 52) u59 59),Z3832⟩,⟨Z814,(R (R Z1760 u100 100) u106 106),Z2887,Z3984⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4129,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2058 u100 100),Z3328⟩,⟨Z471,(R u121 Z1277 121),(R u127 Z2411 127),Z3658⟩,⟨(R Z617 u92 92),Z1558,Z2677,Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1819 36),(R u57 Z2928 57),Z4007⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1112 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3433⟩,⟨(R Z507 u106 106),(R Z1340 u92 92),Z2466,Z3722⟩,⟨Z719,(R (R Z1628 u28 28) u64 64),Z2753,Z3921⟩,⟨Z927,(R u101 Z1896 101),(R u124 Z3089 124),Z4034⟩⟩,⟨⟨Z184,(R u85 Z1170 85),Z2209,Z3501⟩,⟨(R u15 Z530 15),(R u85 Z1475 85),Z2548,Z3784⟩,⟨(R u15 Z781 15),(R u37 (R u1 Z1666 1) 37),(R Z2830 u63 63),(R Z3943 u20 20)⟩,⟨Z972,(R u101 Z1939 101),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u36 Z2022 36),(R u127 Z3299 127)⟩,⟨(R u65 Z434 65),Z1228,Z2359,Z3613⟩,⟨Z593,Z1529,Z2627,Z3861⟩,⟨Z818,(R u36 Z1773 36),Z2900,Z3988⟩⟩,⟨⟨⟨Z87,Z4136,Z87,Z87⟩,(R u21 Z1080 21),(R u57 (R u42 Z2067 42) 57),Z3337⟩,⟨(R u42 Z475 42),Z1305,(R u127 Z2420 127),Z3665⟩,⟨(R Z643 u5 5),(R u15 Z1570 15),Z2686,Z3901⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2933 121),(R Z4017 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1132 21),Z2188,Z3439⟩,⟨(R u15 Z513 15),(R (R Z1365 u28 28) u59 59),Z2477,Z3759⟩,⟨(R u15 Z725 15),(R (R Z1632 u28 28) u64 64),(R u62 Z2768 62),Z3925⟩,⟨Z932,Z1905,(R u124 (R Z3099 u123 123) 124),Z4040⟩⟩,⟨⟨Z247,Z1191,(R Z2219 u123 123),Z3519⟩,⟨Z542,(R u85 Z1487 85),(R (R Z2565 u52 52) u58 58),Z3791⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1692 65) 101),(R u127 Z2840 127),Z3947⟩,⟨Z983,(R u37 Z1960 37),(R u127 Z3239 127),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R u101 Z1986 101),(R u127 Z3252 127)⟩,⟨(R Z298 u69 69),Z1215,Z2256,Z3564⟩,⟨Z558,Z1501,Z2590,Z3820⟩,⟨Z790,(R u42 (R u36 Z1723 36) 42),Z2859,Z3954⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4095,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),Z2031,Z3317⟩,⟨(R u65 Z447 65),(R u57 Z1239 57),(R u15 Z2386 15),Z3619⟩,⟨Z606,Z1543,Z2639,Z3875⟩,⟨Z823,Z1791,Z2910,Z3999⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4144,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u121 Z2102 121),Z3353⟩,⟨Z486,Z1320,(R (R Z2457 u44 44) u46 46),Z3710⟩,⟨Z671,(R u127 Z1588 127),(R u37 (R u21 Z2716 21) 37),Z3909⟩,⟨(R Z906 u20 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),(R Z4024 u20 20)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1156 85),(R Z2196 u59 59),Z3465⟩,⟨(R u15 Z519 15),Z1381,Z2486,Z3764⟩,⟨(R u15 Z743 15),Z1641,Z2795,Z3932⟩,⟨(R Z957 u20 20),(R u37 Z1915 37),Z3105,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u101 Z1997 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z401,Z1220,(R u37 Z2287 37),Z3570⟩,⟨Z565,Z1512,Z2594,Z3829⟩,⟨Z795,(R u42 Z1729 42),(R (R Z2881 u52 52) u64 64),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),Z2051,Z3322⟩,⟨(R u42 Z463 42),(R u121 Z1268 121),(R u15 Z2395 15),Z3653⟩,⟨(R Z614 u92 92),Z1553,(R Z2645 u123 123),Z3879⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u100 100),(R u57 Z2925 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3412⟩,⟨Z497,(R Z1337 u92 92),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3716⟩,⟨Z708,Z1609,(R u101 (R u85 Z2742 85) 101),Z3914⟩,⟨Z923,(R u101 Z1892 101),(R u124 (R u121 Z2974 121) 124),(R Z4028 u20 20)⟩⟩,⟨⟨Z178,(R u85 Z1166 85),Z2201,Z3495⟩,⟨(R u15 Z524 15),(R (R Z1391 u92 92) u123 123),(R u121 Z2516 121),Z3780⟩,⟨(R u15 Z778 15),(R Z1657 u92 92),Z2806,Z3936⟩,⟨Z969,(R u101 Z1936 101),(R u127 (R u121 Z3144 121) 127),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,Z2011,(R u127 (R u124 Z3296 124) 127)⟩,⟨Z405,Z1225,(R u101 Z2317 101),Z3577⟩,⟨(R (R Z589 u28 28) u44 44),(R u62 Z1518 62),(R (R Z2619 u52 52) u59 59),Z3833⟩,⟨Z815,Z1765,Z2891,Z3985⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R Z2059 u100 100),Z3331⟩,⟨(R u42 Z472 42),(R u121 Z1280 121),Z2413,Z3660⟩,⟨Z618,(R u15 Z1559 15),(R u124 Z2678 124),Z3898⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4008⟩⟩,⟨⟨(R u65 Z127 65),Z1129,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3434⟩,⟨(R Z509 u106 106),Z1341,Z2468,Z3724⟩,⟨Z721,(R (R Z1629 u28 28) u64 64),(R u62 Z2764 62),(R Z3922 u20 20)⟩,⟨Z928,(R u101 Z1898 101),(R u124 Z3090 124),Z4035⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1171 85),Z2211,Z3505⟩,⟨(R u15 Z531 15),(R u85 Z1478 85),Z2560,Z3786⟩,⟨(R u15 Z782 15),(R u37 (R u1 Z1672 1) 37),(R u127 Z2837 127),Z3944⟩,⟨Z980,(R u101 Z1941 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R u36 Z2023 36),(R u127 Z3300 127)⟩,⟨(R u65 Z437 65),Z1230,Z2370,Z3614⟩,⟨Z595,Z1532,Z2630,Z3866⟩,⟨Z819,(R u36 Z1774 36),Z2903,Z3990⟩⟩,⟨⟨⟨Z88,Z4137,Z88,Z88⟩,(R u21 Z1081 21),(R u57 (R u42 Z2070 42) 57),Z3339⟩,⟨(R u42 Z477 42),(R (R Z1310 u28 28) u58 58),(R u127 Z2425 127),Z3668⟩,⟨Z650,Z1580,(R u124 Z2688 124),Z3903⟩,⟨Z883,(R (R u36 Z1840 36) u44 44),(R u121 Z2934 121),(R Z4018 u20 20)⟩⟩,⟨⟨Z141,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3445⟩,⟨Z515,(R (R Z1366 u28 28) u59 59),Z2480,Z3760⟩,⟨(R u15 Z727 15),Z1634,(R u62 Z2770 62),Z3926⟩,⟨Z934,(R u37 Z1906 37),(R u124 (R (R Z3100 u92 92) u123 123) 124),Z4041⟩⟩,⟨⟨(R Z270 u5 5),Z1197,(R Z2220 u123 123),Z3521⟩,⟨Z546,(R u85 Z1488 85),(R Z2566 u58 58),Z3792⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1698 65) 101),(R u127 Z2841 127),Z3948⟩,⟨Z985,(R u37 Z1961 37),(R u127 Z3245 127),Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
