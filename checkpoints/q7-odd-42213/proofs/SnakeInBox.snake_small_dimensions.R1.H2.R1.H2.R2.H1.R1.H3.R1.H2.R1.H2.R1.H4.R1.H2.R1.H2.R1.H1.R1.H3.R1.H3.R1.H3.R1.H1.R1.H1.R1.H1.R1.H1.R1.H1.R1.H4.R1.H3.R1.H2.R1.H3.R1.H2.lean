import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953610063926) (lf 57349) (lf 57349)) (lf 1044928033423917192) (lf 5436465223) (lf 17249067249)) (node (lf 1155085) (lf 132503030849705) (lf 1126021967331868826) (lf 3375425)) (node (lf 5838921751) (lf 12550824091) (lf 136905372803303) (lf 3252619)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 141303419314353) (lf 1278059))) (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 16040845519) (lf 3375365)) (node (lf 82209907356971112272592904) (lf 3959857203) (lf 14967054497) (lf 3293515)) (node (lf 18143619751945) (lf 106115557073053) (lf 1958123) (lf 3506559)) (node (lf 1859747) (lf 565253) (lf 2007251) (lf 14362001443))) (node (node (node (lf 7231862348606289805445) (lf 15772336214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 5839151123) (lf 3522841)) (node (lf 1220629) (lf 1387137825643986964) (lf 1876069) (lf 3318163)) (node (lf 972865490711117960) (lf 69823216705591) (lf 62129856897103) (lf 15771762704)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 136905574121688) (lf 12215189558))) (node (node (node (lf 13356032135) (lf 16108052592) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 122610110881991) (lf 3309867)) (node (lf 702645114753925252) (lf 1396146124410372118) (lf 1612349146651181094) (lf 3539303)) (node (lf 846764701413179532) (lf 35738356260913) (lf 140203773452463) (lf 10201423896)) (node (lf 6715398561535624495238) (lf 1794253) (lf 1720444884832075838) (lf 117659824472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 7449731143) (lf 141303956250817)) (node (lf 112710479126669) (lf 97318390276241) (lf 8523604055) (lf 3506497)) (node (lf 100615582834823) (lf 35738222026805) (lf 132506789388457) (lf 3375485)) (node (lf 12953329821) (lf 1153027620096835744) (lf 9445818464107209818288) (lf 17046929534))) (node (node (node (lf 4630814725) (lf 1925187) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 5436465169) (lf 3547567)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 17248690337) (lf 3375445)) (node (lf 1261021641035644936) (lf 851282596235411612) (lf 7584194661) (lf 9663963152)) (node (lf 10773132750418740527108) (lf 112163408068740) (lf 2056371) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 981902380672499858) (lf 3522847)) (node (lf 29138736029701) (lf 103915996881045) (lf 1603336999258325028) (lf 3342691)) (node (lf 102814874558611) (lf 8523341879) (lf 62129856700463) (lf 10470227992)) (node (lf 56628540137479) (lf 5436399685) (lf 1007675) (lf 14362673238))) (node (node (node (lf 1140924421) (lf 17047576702) (lf 1140924421) (lf 1140924421)) (lf 16040583343) (lf 999917878962176150) (lf 3391797)) (node (lf 1677910035) (lf 105015642742935) (lf 131407277777095) (lf 3244399)) (node (lf 6375858199) (lf 1441187619047702576) (lf 9372022478413690945710) (lf 139648178307096)) (node (lf 92919941079177) (lf 1925327) (lf 141304358887647) (lf 15772057652)))) (node (node (node (node (lf 1597573) (lf 12885778496) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 100949364644900102929432590) (lf 3162371)) (node (lf 112711552966797) (lf 106114751733905) (lf 14967038159) (lf 3375433)) (node (lf 118209782145159) (lf 4362575925) (lf 1080992019110461608) (lf 3473789)) (node (lf 1335331) (lf 680003) (lf 1007699) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 16174948557) (lf 3391763)) (node (lf 82814444134824463330082835) (lf 12282388627) (lf 140752388227232) (lf 3490133)) (node (lf 119307817394327) (lf 69823350956091) (lf 132507057823949) (lf 100065222246416)) (node (lf 95119098552453) (lf 6912860231) (lf 1126034062429536434) (lf 1925283))) (node (node (node (lf 10134560903) (lf 16644866148) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 186922480205844) (lf 3326245)) (node (lf 10182836929063844724740) (lf 1098977826827436180) (lf 9003074085041039229092) (lf 3457381)) (node (lf 119857237680274) (lf 106115691372719) (lf 110621361578709332567638062) (lf 98966247473176)) (node (lf 96218610196615) (lf 180325276237892) (lf 1144052309766652090) (lf 1925288))) (node (node (lf 92919001325703) (lf 62126769446959) (lf 16711885015) (lf 3522869)) (node (lf 3691192343) (lf 104465886920854) (lf 1071984270166999238) (lf 3457393)) (node (lf 10551960982613844475918) (lf 1441187618913386528) (lf 62129856716849) (lf 12080873524)) (node (lf 128104447402121) (lf 14027432133) (lf 1153061709118554334) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 14027448463) (lf 3252619)) (node (lf 113809185431687) (lf 8855234388183685070992) (lf 140202699579599) (lf 3490121)) (node (lf 963870386017198214) (lf 106115557187741) (lf 909419) (lf 3383707)) (node (lf 811043) (lf 1728707) (lf 679987) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 1080978823360118928) (lf 3408153)) (node (lf 10403111059) (lf 29140480991253) (lf 6913040483) (lf 3424599)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 1080994218401956012) (lf 117657408552976)) (node (lf 125905424130181) (lf 56630687948871) (lf 141303956283609) (lf 2031779))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 1540282755446358038) (lf 3326247)) (node (lf 86321931657349) (lf 34638307680295) (lf 9003074085041038983332) (lf 3408231)) (node (lf 720662262378037388) (lf 140200551833775) (lf 132507192058031) (lf 13087473688)) (node (lf 127004935774343) (lf 180325276221448) (lf 892989) (lf 100067638165556))) (node (node (lf 92919001391241) (lf 11215908654132681342992) (lf 136354006220952) (lf 3473719)) (node (lf 47832447000599) (lf 12685107355) (lf 1071983720075411622) (lf 3359091)) (node (lf 4362346521) (lf 106115691323553) (lf 1657386792527724592) (lf 1597596)) (node (lf 128104984289417) (lf 13758931085) (lf 1148555359906676926) (lf 125356540198966))))) (node (node (node (node (node (lf 155655) (lf 16644489270) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 6376005711) (lf 141304358904001)) (node (lf 147337511043085) (lf 106114751783057) (lf 1826911) (lf 3408193)) (node (lf 47832446984199) (lf 16845856923) (lf 132506789404841) (lf 3449251)) (node (lf 10805813401) (lf 1153027620231151776) (lf 9445818464107210014928) (lf 1925276))) (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 16040714383) (lf 3391749)) (node (lf 97316510998665) (lf 3557187603) (lf 17248805073) (lf 3342667)) (node (lf 10330320810210796666888) (lf 103915996946589) (lf 1925347) (lf 3539327)) (node (lf 1351717) (lf 6778560517) (lf 2007219) (lf 14362632278))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 14698602707) (lf 3244315)) (node (lf 29138736029715) (lf 11363464594523139899412) (lf 59930162520101) (lf 3514795)) (node (lf 1269787) (lf 8523341883) (lf 62129856897071) (lf 131951059927056)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 140754200363224) (lf 12886278208))) (node (node (node (lf 1122313) (lf 2031723) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 119311441649815) (lf 3326251)) (node (lf 810731505810817156) (lf 1396149973036613654) (lf 13208364209366475784230) (lf 3244397)) (node (lf 2214813719) (lf 35738356260897) (lf 131407143362735) (lf 15771828248)) (node (lf 8486285992611741450374) (lf 1925325) (lf 1720444884831944766) (lf 125356405981236)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 483375) (lf 5302181903) (lf 17249018049)) (node (lf 112711552868493) (lf 132503030833321) (lf 8523604047) (lf 3522881)) (node (lf 118207768879239) (lf 4362575931) (lf 136904835899561) (lf 3391869)) (node (lf 10805780625) (lf 1597507) (lf 9445818464106941382832) (lf 1376291))) (node (node (node (lf 78582687194285503361908741) (lf 1597547) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315267629) (lf 7583965201) (lf 3383707)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 140752388292816) (lf 3391829)) (node (lf 1261025489527685128) (lf 1564735) (lf 7584194605) (lf 10939924496)) (node (lf 10773348927599370608674) (lf 125357547602052) (lf 1859795) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 15301697636) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 680005) (lf 3178789)) (node (lf 1677893637) (lf 846776247694688404) (lf 13134568224772871192612) (lf 3375461)) (node (lf 120407060603027) (lf 8523341871) (lf 69826438291535) (lf 10200834072)) (node (lf 10846928735012479320070) (lf 4765294601) (lf 8523833403) (lf 15302197348))) (node (node (node (lf 1677795333) (lf 16644964464) (lf 1677795333) (lf 1677795333)) (lf 16040452239) (lf 972895731106496662) (lf 3424565)) (node (lf 30238247673875) (lf 104465887019174) (lf 131407277777063) (lf 3375473)) (node (lf 10551816850932691550222) (lf 1441187619047702560) (lf 1974385) (lf 1277987)) (node (lf 128104447402149) (lf 1794243) (lf 141304358887615) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 15772155968) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 14027448519) (lf 3187075)) (node (lf 918828891648401540) (lf 132504104607913) (lf 17114587351) (lf 3408201)) (node (lf 819738705199775878) (lf 4362575917) (lf 1117024664621449384) (lf 3506557)) (node (lf 303139) (lf 811075) (lf 1007667) (lf 12214255651))) (node (node (node (lf 13221568645) (lf 2031683) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 14027432081) (lf 3490067)) (node (lf 10134659219) (lf 12550824083) (lf 1153043564894748832) (lf 3539285)) (node (lf 119307280507017) (lf 35738356211759) (lf 132507057823917) (lf 105562780467216)) (node (lf 125905692598437) (lf 6912925767) (lf 16712114405) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 139653278580836) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 1761367) (lf 3211559)) (node (lf 86321931657363) (lf 9002857884217955877012) (lf 8707908163813707907236) (lf 3506533)) (node (lf 119859250954395) (lf 140200686117047) (lf 110621361574202983892762670) (lf 100065759117336)) (node (lf 127005338443943) (lf 1477224662940811272) (lf 1007725) (lf 16107503728))) (node (node (lf 84122371432581) (lf 35737416605713) (lf 14564384921) (lf 3359031)) (node (lf 5838675991) (lf 855784546461073558) (lf 1071984270166999206) (lf 3482023)) (node (lf 10551960982613441822734) (lf 106115691421873) (lf 1657386792662171728) (lf 12215091254)) (node (lf 97318121808009) (lf 15906513101) (lf 1153061709118554302) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 14966972615) (lf 3293443)) (node (lf 113261375774854) (lf 8855301943827497320592) (lf 1144036915530088654) (lf 3539273)) (node (lf 963870385950048390) (lf 103916399665309) (lf 876643) (lf 3408255)) (node (lf 1351843) (lf 1859779) (lf 1666398938913718322) (lf 548899))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 1728595) (lf 3424537)) (node (lf 12013723795) (lf 33538661720085) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 972865490711134356) (lf 69823350956079) (lf 1067481769849749676) (lf 125353990062096)) (node (lf 125906229502117) (lf 47834057990151) (lf 1153058410180968664) (lf 17046683683))) (node (node (node (lf 13355835527) (lf 16644882534) (lf 13355835527) (lf 13355835527)) (lf 12819243183) (lf 1540278906820018198) (lf 3162411)) (node (lf 99516339658901) (lf 34638307581975) (lf 1892455) (lf 3424615)) (node (lf 846764701413228692) (lf 864796144299327662) (lf 140203907735759) (lf 117657945423896)) (node (lf 127005875364007) (lf 181426532761666) (lf 208915397443644) (lf 105565196386356))) (node (node (lf 684626317392527492) (lf 11216124826914795126800) (lf 14967070875) (lf 3506487)) (node (lf 5838659603) (lf 16845873339) (lf 132506789404901) (lf 3391859)) (node (lf 4362346513) (lf 141300197744817) (lf 132507192074417) (lf 14362574934)) (node (lf 792726454291169416) (lf 15906480269) (lf 141304358969585) (lf 126456051843126))))) (node (node (node (node (node (lf 548871) (lf 139650191573046) (lf 548871) (lf 548871)) (lf 1044931881915941000) (lf 7449747535) (lf 17249067201)) (node (lf 86321394720901) (lf 132504104607919) (lf 69825364418639) (lf 3440961)) (node (lf 100615582834835) (lf 9224227824150620029082) (lf 136904835915945) (lf 3187075)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 9445818464107210014896) (lf 16107405424))) (node (node (node (lf 4630618117) (lf 15436636262) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 1712209) (lf 3449251)) (node (lf 6493974569610265067656) (lf 3959873587) (lf 17248805025) (lf 3359055)) (node (lf 10330320810210796666888) (lf 864795044787683500) (lf 2056427) (lf 83572547584016)) (node (lf 55528894341157) (lf 6778560517) (lf 2056419) (lf 15301640227))) (node (node (node (lf 2617319431) (lf 16644751446) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 14430134419) (lf 3293467)) (node (lf 1677893651) (lf 1387141674136010772) (lf 1603340847750594628) (lf 3228003)) (node (lf 3959644179) (lf 4228309039) (lf 69826572574799) (lf 16644177936)) (node (lf 1368103) (lf 963883583311200390) (lf 2056315) (lf 1376323))) (node (node (node (lf 1140924423) (lf 2031851) (lf 1140924423) (lf 1140924423)) (lf 16040452263) (lf 122609976533143) (lf 3178801)) (node (lf 810733704834072708) (lf 11437260579116744491030) (lf 1612345298024710182) (lf 3309933)) (node (lf 4228128795) (lf 35738221944865) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 8486322024707295297670) (lf 1695939) (lf 1720444884026638398) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 876591) (lf 7449862223) (lf 17248952513)) (node (lf 95118293049477) (lf 106114751766673) (lf 14967070935) (lf 3547567)) (node (lf 118209782161559) (lf 4094124085) (lf 136905372803241) (lf 3416479)) (node (lf 12953329817) (lf 565315) (lf 9445818463007429755056) (lf 1376419))) (node (node (node (lf 9463472261) (lf 1925315) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 16174948559) (lf 3326221)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 122060287901856) (lf 3424597)) (node (lf 1261025489527668744) (lf 35738356244535) (lf 7315693613) (lf 11275468816)) (node (lf 10773348923200854310916) (lf 1630279) (lf 1859763) (lf 1925155))) (node (node (node (lf 4765048839) (lf 15772450916) (lf 4765048839) (lf 4765048839)) (lf 3288719375) (lf 679957) (lf 3227941)) (node (lf 3556974613) (lf 1098981675319574692) (lf 1603340847750348836) (lf 3391845)) (node (lf 120409073885339) (lf 106115691405495) (lf 69826438291503) (lf 10939990040)) (node (lf 10847144907794593103878) (lf 5436399625) (lf 17114816731) (lf 15436415078))) (node (node (node (lf 1677860873) (lf 139654083887216) (lf 1677860873) (lf 1677860873)) (lf 1450033) (lf 999917878962077846) (lf 3473717)) (node (lf 47830433718291) (lf 104465887019158) (lf 128108608413863) (lf 3408241)) (node (lf 10551960982613844508694) (lf 11806208975238779502624) (lf 62129856946257) (lf 1335452)) (node (lf 97318121824393) (lf 1925339) (lf 141304358756543) (lf 16644472884)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 14966989007) (lf 3195139)) (node (lf 1171471) (lf 132503030800529) (lf 17114587343) (lf 3424585)) (node (lf 963853893275631750) (lf 4094074925) (lf 1925227) (lf 3539325)) (node (lf 319523) (lf 1614019) (lf 811091) (lf 12215148598))) (node (node (node (lf 10000375941) (lf 2031811) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 132505178579089) (lf 3178773)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 140751985574048) (lf 3359063)) (node (lf 119307280490633) (lf 4362592311) (lf 132507057627309) (lf 9664225296)) (node (lf 99517145063557) (lf 5839052807) (lf 16712114357) (lf 16107462768))) (node (node (node (lf 13355786375) (lf 15435915366) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 52232641372183) (lf 3227943)) (node (lf 99516071190675) (lf 1098981675319459988) (lf 9003056068993060733092) (lf 3539301)) (node (lf 119859250946194) (lf 140200686117039) (lf 140203907735783) (lf 105563317338136)) (node (lf 100616656707719) (lf 180324605132808) (lf 8255283261) (lf 2031784))) (node (node (lf 92918464454789) (lf 62126769446957) (lf 136903762043033) (lf 3408183)) (node (lf 30238247673863) (lf 4228358203) (lf 1044962122311188646) (lf 3506545)) (node (lf 1318945) (lf 106115691421857) (lf 1657386792662171696) (lf 12886179904)) (node (lf 128104984289445) (lf 14027432077) (lf 1153061709118423230) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 16040714439) (lf 3326211)) (node (lf 1187857) (lf 1466419) (lf 14967054545) (lf 3195211)) (node (lf 1253401) (lf 106115557138605) (lf 1007723) (lf 3441023)) (node (lf 1368227) (lf 1613893) (lf 2056437) (lf 1597475))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 712787) (lf 3473689)) (node (lf 14161207443) (lf 1387141674136125476) (lf 15504023779) (lf 3490135)) (node (lf 972861642219094152) (lf 8523358271) (lf 1957999) (lf 126453501706256)) (node (lf 125906229436549) (lf 56630687883271) (lf 140754200461544) (lf 17046986878))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 11879702671) (lf 1540282755446259734) (lf 3195179)) (node (lf 99516071190661) (lf 1396149973036711974) (lf 61029808136231) (lf 3457383)) (node (lf 846764701413228684) (lf 1144019871287689390) (lf 140203907735727) (lf 125354526933016)) (node (lf 127005338427527) (lf 1695949) (lf 2089087) (lf 12080144436))) (node (node (lf 756683911430455428) (lf 106114751783081) (lf 14698569883) (lf 3522871)) (node (lf 47832446984211) (lf 12819325083) (lf 136904835916005) (lf 3506547)) (node (lf 35736342700049) (lf 141300197744801) (lf 141303419363505) (lf 15302099044)) (node (lf 1044931881915957412) (lf 1062963875027648652) (lf 17249067257) (lf 12214689846))))) (node (node (node (node (node (lf 548883) (lf 12885450816) (lf 548883) (lf 548883)) (lf 385069) (lf 6375989319) (lf 17249018097)) (node (lf 95118293082253) (lf 106114751766697) (lf 6376054863) (lf 3473729)) (node (lf 118207768879251) (lf 1548349) (lf 136905372803301) (lf 3219847)) (node (lf 10805813393) (lf 1153027620231053472) (lf 8892402629997261095088) (lf 2031772))) (node (node (node (lf 2483200005) (lf 876611) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 7583965263) (lf 3514795)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 17248755873) (lf 3457359)) (node (lf 1261025489527685140) (lf 864795044787617948) (lf 1941613) (lf 10470162448)) (node (lf 55528894275589) (lf 125358017388738) (lf 2056403) (lf 15302156388))) (node (node (node (lf 4764803079) (lf 139652339056726) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 14698569875) (lf 3490079)) (node (lf 3556941843) (lf 99517816152213) (lf 1603340847750594596) (lf 3309923)) (node (lf 155035032051730) (lf 69823216672815) (lf 69826572574767) (lf 139647641436176)) (node (lf 56628540203047) (lf 1035941177349128326) (lf 1040507) (lf 1597608))) (node (node (node (lf 1677795335) (lf 17046683755) (lf 1677795335) (lf 1677795335)) (lf 12819226767) (lf 999917878962176198) (lf 3375413)) (node (lf 1237015) (lf 105015642841239) (lf 1612349146650951718) (lf 3211631)) (node (lf 6375858209) (lf 11806208975238779502624) (lf 9372026984762365821102) (lf 16644243480)) (node (lf 97318121824421) (lf 1794255) (lf 14093884496544365527102) (lf 12080472116)))) (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 7449731087) (lf 1157564758855909568)) (node (lf 112710479093893) (lf 132504104607917) (lf 17114587355) (lf 3227975)) (node (lf 118209782145171) (lf 35738221977645) (lf 1117024664621465828) (lf 3441021)) (node (lf 12953329809) (lf 581699) (lf 1007715) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 14027448465) (lf 3457297)) (node (lf 1543675923) (lf 12550856883) (lf 140752388292768) (lf 3473749)) (node (lf 119307280507029) (lf 4362592315) (lf 13429734148749317144620) (lf 98965710602256)) (node (lf 99517413531813) (lf 5839118407) (lf 1728691) (lf 1335403))) (node (node (node (lf 9597689991) (lf 131956697071716) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 565269) (lf 3309861)) (node (lf 3556941829) (lf 1098981675319574676) (lf 9003074085041039229124) (lf 3424613)) (node (lf 102265051635858) (lf 140200686117051) (lf 110620845065368920025317422) (lf 11275534360)) (node (lf 100617059377319) (lf 5436383241) (lf 17114816699) (lf 1376363))) (node (node (node (lf 92918464454791) (lf 17047683198) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 999917328870719638) (lf 3506485)) (node (lf 1677910023) (lf 100617260679318) (lf 131407143297191) (lf 3441009)) (node (lf 10551960982613844508686) (lf 1441187619047604256) (lf 62129856946225) (lf 1376412)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 140203773386943) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 16644571200) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 16040730831) (lf 3227907)) (node (lf 5301739535) (lf 132504104607889) (lf 140202699612375) (lf 3457353)) (node (lf 963870386017198226) (lf 106115557187765) (lf 893035) (lf 3359103)) (node (lf 417827) (lf 1630403) (lf 811059) (lf 12885426211))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 16174948497) (lf 3375385)) (node (lf 14161191059) (lf 1482805) (lf 1859683) (lf 3408215)) (node (lf 720660063086346376) (lf 69823350956087) (lf 130307497500845) (lf 13087408144)) (node (lf 125906229469349) (lf 6912794631) (lf 16443547829) (lf 2031651))) (node (node (node (lf 10134610055) (lf 15772467302) (lf 10134610055) (lf 10134610055)) (lf 7449468943) (lf 1540282755446358086) (lf 3309863)) (node (lf 99516339626131) (lf 1499191) (lf 9003074083391570215076) (lf 3359079)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 132507192058063) (lf 10201096216)) (node (lf 127005875314855) (lf 180325276237832) (lf 1007677) (lf 17047027838))) (node (node (lf 92919001325701) (lf 62126769446929) (lf 16711884953) (lf 3424567)) (node (lf 47830433718279) (lf 12819341499) (lf 1071984270166769830) (lf 3539313)) (node (lf 2214797329) (lf 141300197744829) (lf 1657386792661942320) (lf 1278019)) (node (lf 128104447385737) (lf 15906480325) (lf 1153061708313116862) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 13893165199) (lf 3350935)) (node (lf 26939175854089) (lf 3691421747) (lf 17248805081) (lf 3244363)) (node (lf 13745439023113) (lf 106115557138589) (lf 1941739) (lf 3473791)) (node (lf 1466531) (lf 827461) (lf 2007267) (lf 1335363))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 679955) (lf 3490073)) (node (lf 7748434236364146507923) (lf 1387141674136125460) (lf 8634112179769926238370) (lf 3539287)) (node (lf 972865490711134344) (lf 4228341815) (lf 69826572574823) (lf 9664552976)) (node (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 140754200461528) (lf 12080971828))) (node (node (node (lf 13355901063) (lf 16107044971) (lf 13355901063) (lf 13355901063)) (lf 16040468655) (lf 12617996332616565440534) (lf 3244331)) (node (lf 99516339626117) (lf 1396149973036711958) (lf 1612349146651181126) (lf 3506535)) (node (lf 846763051944411276) (lf 1581121) (lf 140203773452495) (lf 126454038577176)) (node (lf 127005875298439) (lf 1679555) (lf 1720444884832075870) (lf 13087703092))) (node (node (lf 756688309476966532) (lf 97318524493969) (lf 16846119067) (lf 3350935)) (node (lf 5838659591) (lf 16845889723) (lf 128108608659625) (lf 3539315)) (node (lf 88521223381137) (lf 869299194305052832) (lf 141303419347121) (lf 15436316774)) (node (lf 8560081976655523119240) (lf 1695823) (lf 141304358969537) (lf 15772074038))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb52438c3b308ad 0xbb2165c2cb0b46 0x6d416542d58552 0x171c2f1487381be) (w 0x116243bc34910eb 0xd541114879887a 0x16442f1487b869e 0x1b3638686cc90fb)) (q (w 0x1ad422e487f8dda 0x220609586370c56 0xa7c441c0cd057d 0x221e24c8466910b) (w 0x1a44444c7190d69 0x223638c86729117 0x49c16f888f8c6e 0x224e0668891853e))) (q (q (w 0x136244ac70d0e15 0x6b2269c4d30b3e 0x2430886130c96 0x225e2d684f289b3) (w 0x178244cc0f9024d 0x169c2f8489b8a7e 0x58417c8154913b 0x222431b489f82b2)) (q (w 0x4ac451c4591143 0x164c16f48a580da 0x189c38e867b0bc6 0x229e35c86bd0c4a) (w 0xb7a454c59908b1 0x1c5a455c101053e 0x22be38488ad8e32 0x10f4458c10108b5)))) (q (q (q (w 0x122445384589167 0x1bb245ac43d0202 0x12e426f48b7912a 0x1ad438c86a89173) (w 0x18ac37c859a9177 0x22f638686828df3 0x114245fc7070d39 0x17f42e148bb9176)) (q (w 0x19ae381866a9183 0x230e36e86f30d75 0x1aaa462c88d0ccd 0x142c40648c78e1a) (w 0x199a464c7c3102e 0x75c27a48cb8c56 0x233e45e8668919b 0x1ab2468c5c70bbd))) (q (q (w 0x19bc16046ad8e06 0x177a313c6b10c4e 0x235622b88d38b22 0x88a46bc5c70bc1) (w 0x66c0d781b7109a 0x236e19b85e291b3 0x1c6434048dd8b8e 0x18ac340836e91bf)) (q (w 0x1c6438448e18e2e 0x2396446868091c7 0x88a473c1af0445 0xa4c1c448e9850e) (w 0x23b614f82c091d7 0x1baa477c32b06dd 0x1c3437648f18e32 0x198436086a091e7))))) (q (q (q (q (w 0xbba47ac20f07b6 0xab416748f783aa 0x102c20788d491f3 0x103e0d782ca8817) (w 0x198e107861f0cc5 0xbb246ac35305d9 0x14fc2f248fb8562 0x23fe2d182ee91fb)) (q (w 0x88a480c2a9059d 0x1c3433449038466 0x1ee441a801c920b 0x241e361866e906b) (w 0x189c22849098d62 0x1bcc3574627853e 0x1324228890b8da2 0x243e0eb84f6921b))) (q (q (w 0x1c5a488c3570445 0x23842f248df91be 0x245646783709227 0x80248bc6c30d61) (w 0x1b5a48cc19b033a 0x2476365891b8e32 0x114248fc5af05dd 0x198410749218b32)) (q (w 0x23c647887168cc3 0x23c42f049238aee 0x249e0ec8202924b 0x24a6223814b0901) (w 0x72495c8e11135 0x1e52496c10b020e 0x24be0ce819f05de 0x201408481050039)))) (q (q (q (w 0x23941b549319072 0x18ac33982e091cb 0x19ae335870e9267 0x15e249ac7030e1d) (w 0x223438449378dda 0x24ee19a83689273 0xb7249ec33705b9 0x1c2a472c33711ca)) (q (w 0x3640a048bd917a 0x25061fb8538927f 0x153c1ed88bf0dcd 0x1ae638186b8917f) (w 0x251622b89438e3a 0x19da4a3c7030d29 0x252638e86778e06 0xf5a4a5c5e305ba))) (q (q (w 0x185a312c6250d2a 0x2432f894d8e02 0x135411f8538929f 0x8fc1024951899e) (w 0x1a7a4a9c5390472 0x25361ed8009129a 0xb424aac1010ea5 0xaa416848e791ce)) (q (w 0x1aac386869292af 0x256e2cb82dc92b3 0x26a4aec29f05b9 0x187c30e495f84c6) (w 0x187e15680be8c3b 0x135411c857f1281 0x15fe0db84d1040a 0x724a0c5950989)))))) (q (q (q (q (q (w 0xaa416780df01ae 0xc1c18887510e92 0x258e36186bc92c3 0x259e22b89658cf6) (w 0x7447cc0d711f1 0xabc111496990e6 0x25b619b895c92d7 0x16f24b7c59508a1)) (q (w 0xd244a549718b6a 0x25d61a6838292e7 0x20324bbc4610b85 0x13b44bb4979873e) (w 0xf161cb83c492ef 0x25de03089770836 0x25ee3fc85291001 0xdaa4bec43d08ad))) (q (q (w 0xfba4bfc2bf119e 0x162c2c284130a6a 0x16742de4981872e 0x13bc27689770be2) (w 0x162c11c858292ef 0x26164b2845c9307 0x261e2c189830a75 0x176a4c4c5cf0445)) (q (w 0x2594170498b917a 0x263e29585da931b 0x176a34cc6c30d31 0x18a432049918ade) (w 0x264e2d985bc8c83 0x224cac6ad0e1d 0x133a30bc6190c2e 0x9641c046198b66)))) (q (q (q (w 0x10942c1499784c2 0x162c1f9853a8b07 0xe7c3f149998b0a 0x26761cf87f89337) (w 0x6740ed896b05d9 0x268615482cc933f 0x19f24d1c2ff0b61 0x74c111467d8c52)) (q (w 0x23b606688ec934b 0x83a4d3c6290ce1 0x6ec4d0494f929e 0x197e32f820e9353) (w 0xf6a4d5c58f0989 0xc5c111469f8d3e 0xc8c18d8222862f 0x26be4098775135b))) (q (q (w 0x14942d482fb11cd 0x1bc637986f091cf 0x1fba4d8c39f07a1 0x8541ad49b392e2) (w 0x14de29b84d0936b 0x26de334870d0c71 0x1bda4dcc6cd0d25 0x18a634585790c52)) (q (w 0x1fa4ddc03b059d 0x8ec167407f8062 0x26fe06682c0937b 0x270607883491125) (w 0x18f434bc6f30d2d 0x271606687709387 0x236a4e3c95908a1 0x1c5c49e88db8b26))))) (q (q (q (q (w 0x582315c62b0ce6 0x1b43964673810a 0x272e07882e29393 0x4aa4e6c5930bc5) (w 0x231c31c488f911e 0x184c3088008939f 0x184e1a489ca8c23 0x116a4e8c8890ccd)) (q (w 0x3e444c89d39142 0x263422d49d5887a 0x276607c829f13af 0x26224edc3530be5) (w 0x65c4df49898a4a 0x75c3eb49bf8326 0x18ee381863a93bb 0x278609389df8d0a))) (q (q (w 0xcd417149e386de 0xf4e1ce83d293cb 0x4aa4f3c59908b5 0x26b44b449e993be) (w 0x25a62da819d03a6 0x4b24f5c5a305d9 0x1841e249ed8192 0x27c604380a893df)) (q (w 0x49c31f8907057d 0x27ce4e1812a920f 0x13324fac7190d21 0x29a4fbc6c30da6) (w 0xd2445a49f980e6 0x27ee19a895c916b 0x27f636186bd1165 0x176a4ffc0770f91)))) (q (q (q (w 0x115a500c52b062a 0x98c0524a038d72 0x281617c832484c7 0x116a503c27706d9) (w 0xf42504c2e512ca 0x16cc2e04a0b8d22 0x283e2da85c0941b 0xc9a18bc31d062d)) (q (w 0x2f4224423b8476 0x177c47885749423 0x285623b85c29427 0xafa4ecc43d13b1) (w 0x19d44fd4a17918a 0x211a334c6690e1a 0xeb42e1847113b2 0x7143b488051366))) (q (q (w 0x27742768a1512ee 0xc44442497792ee 0x20144bb860b1032 0x71433487d703ae) (w 0x20144bb860b1032 0x13424d9c7d703ae 0x277626a89d987ee 0x275a334c1c50cd1)) (q (w 0x39c4968847087a 0x60c0a0813b00ee 0x19a415f80c10f12 0x1f5c0eb8805053e) (w 0xc444d9876908ee 0xe5c1d6819d038a 0x19a64bb860b1032 0x1e22496c477141d))))))) (q (q (q (q (q (q (w 0x19a43f787d712d2 0x19a64348061072e 0xdc24b4c31106e1 0x1c6436549b393c2) (w 0x25dc2fe866893c3 0x122419e85e28cd3 0xb042cb84c692ef 0x1a3438186710d9e)) (q (w 0x1612338c7150e1e 0x272a50cc58b07e6 0x272e078888f911e 0x24942ba4a1b866e) (w 0x20b450885b0924b 0x284629283ed0a46 0x287600c80150229 0x287e1d9848908b9))) (q (q (w 0x288622d859509bd 0xe1c1c18283062d 0xe24146887a9447 0x11c42df4a258706) (w 0x28a621583d6944f 0x1c5a515c53f0bbd 0x248c2ef4a2d93c2 0x248e381871c8bbf)) (q (w 0x28be28086070b79 0x28c6108821506b9 0x13f4519c4bd09e9 0x340058114946b) (w 0x28e62b08222946f 0xe0c12f82350531 0x1a4c1ec4a3b870e 0x16d417787d8947b)))) (q (q (q (w 0x182c5134a3f8b46 0x1b3a521c5b51483 0x13342ed8935926a 0xe1c0c48328948b) (w 0xaa44dd89a08653 0x110c24684669377 0x29260878834948f 0x292e1c482330595)) (q (w 0x293618c83210445 0x582527c39d09ad 0x29460c48389046e 0x1b5a529c97908a1) (w 0x14a427085db11c6 0x230c22d48e38972 0xb3252bc4e714ab 0x296610a82ab0382))) (q (q (w 0x49252dc1890711 0x1b6252ec3d71386 0x1841774a5f8e1a 0x68c1654a6180be) (w 0x299620e856694c7 0x23d2533c9b907a9 0xf52534c54b0a9a 0x1c0c3774a6b9116)) (q (w 0x29be36d857514db 0x1382538c26103c5 0x14c09f4a6f94de 0xbb45308a7094e7) (w 0x29c6086846b05de 0x238e2e3853f11c5 0x12e429f852914dd 0x50401882d094df))))) (q (q (q (q (w 0x122443b4a7581ba 0x29e648e84c694ef 0xe1a53dc87f0ae9 0x1b7c2724a7d850a) (w 0x1af635e85970d86 0xe1c1c483511499 0x88c526897494ff 0x25d653f828f050a)) (q (w 0x1af622d86bd1411 0x1b4a367c7030d9d 0x242c2624a098d86 0x1c5e46587169503) (w 0x177a465c9230db5 0x1bcc36e45df8b8e 0x1aae52f86aa8dbb 0x248e21e899b08a1))) (q (q (w 0x29c4497c10d125d 0x10b424884b294bf 0x2a0e21884b494e3 0x176a542c48d095d) (w 0xeb427c4a878a52 0x2a2e29e85f09513 0xd4c2f984eb05d5 0xe7c2948a4489d7)) (q (w 0x2a361e784cc948b 0x1ac629489f70d61 0x27de23584ed05dd 0x39c1774a8f821a) (w 0x1bcc3684a91838a 0x4fc017813a8da3 0x2a5627e8a0c9527 0x181c54bc5010b85)))) (q (q (q (w 0xb3c17b823a9533 0x29b434a423b85a2 0x29b612c83868d2b 0x21ec18b828d0711) (w 0x2a6e0c78a2306aa 0x2a760e283ad09e9 0x88a54fc1db05d5 0xd4c1754aa1869a)) (q (w 0xbc01882ca9547 0x298e0608a62954b 0x210a553c473027d 0x278435a4aa98766) (w 0xe7c22d84c90d6b 0x240a4f0c4b90766 0x15427a490384b6 0x167c2d682cc9557))) (q (q (w 0x2abe21583d8955b 0x2ac62cf85ad05a1 0x21ec1c3825f0be5 0x187630e80089567) (w 0x135a55ac49308d9 0xcac1c14ab78472 0xbaa55dc3071573 0x276a536c35114da)) (q (w 0x77c17749db8b3a 0x2afe17b835c957b 0xb42488c3591221 0x17ca560c5b7037a) (w 0x9941754ac38a7a 0xb5413082ee958b 0x12e42704ac78552 0xb545638abe9593)))))) (q (q (q (q (q (w 0x26f64de82d09597 0x46a566c49308d1 0x117a567c00d0016 0xf52568c72112c6) (w 0x23cc2ba49c7938e 0x14f42fc470b8e16 0x1a2e346868a91e7 0x2b563918ad386da)) (q (w 0xb5256bc42b0af1 0x10dc0564ad99222 0xecc25c84e495b7 0x25dc4a1845895bb) (w 0xb3a56fc5c70912 0xb52570c2a91596 0xecc52b4ae386a6 0x26242f94ae58a7e))) (q (q (w 0x2ba630585be95cf 0x282431f4aeb8b6a 0x2bb605b85b09413 0x45e08c8013022d) (w 0x4661d9843d0d79 0x1b5e36b89f507a9 0x17924fac05d05d5 0x14fc2738aef9196)) (q (w 0x1ac42284af18766 0x1b6e38186da8d63 0x13c2381c2d7125d 0xecc42d4af3897a) (w 0x12245014af588ae 0x2b544bb4a038e3a 0x291256ac33d0b8e 0x1a343244af78b8e)))) (q (q (q (w 0x1a362e389768c93 0x17dc2fa855d1311 0xb7c19585f495f3 0x238257dc5930b8a) (w 0xe22470c68d067a 0x46a57ec31d051e 0x21d208dc2a9055a 0x8f40e04aff8912)) (q (w 0x1644af4b01806e 0x257e0cd8b0080b3 0x174215ac19f0569 0x14842b445d18a4a) (w 0x159629085648ad3 0x12fa1e3c397078d 0xe541d344bf8736 0x11261cc8448874f))) (q (q (w 0xeaa1d4c3950751 0x6740f04395872a 0x7960ce81e483c3 0x159a0f1c19d03c5) (w 0x147c29c43ab8a42 0x14ee28f853a8a73 0x6fa0e0c19b0381 0x66c0e141bf8336)) (q (w 0x159e2da89a08387 0x240a4abc5b512ad 0x148453249038336 0x14be28b852e94cb) (w 0x7320e5c1950395 0xe3c1df41cd832a 0x6a60c981a8877f 0x154a2a8c5190aa1))))) (q (q (q (q (w 0x14642a745538a32 0x12ee28d84ba8a9f 0x6aa0d6c1930359 0x1ef449841ab8326) (w 0x26be3cc89ae9263 0x279250fc0f3143d 0x85c4c04b018202 0x239e2ce88e69303)) (q (w 0x29624a9c51f12a5 0x5e450d4a59843e 0x2a6e3028a9a9437 0x29a2205c4850815) (w 0x16d42bf4a698a32 0x25863ac89608aff 0x136252fc2d714bd 0x186c00444d98326))) (q (q (w 0x2630a80088c37 0xaa30ac6230055 0x18c4058402b8c42 0x2c631980b08c43) (w 0x83a311c65b041d 0x1a741ed420f8cba 0x18ce35083da8c63 0x10421edc6a307b5)) (q (w 0x1a9c208465b8d4a 0x197636284ba8823 0x12ea34ec6c90975 0x1bec2cd44bb8d8e) (w 0x1a8e37f859a8d43 0x196a2cdc6fd0b35 0x1c3430a465b8e32 0x188638686208c2b)))) (q (q (q (w 0x18ba350c70d0d41 0x1bcc208462f8de6 0x18fe361863e8823 0x2c2323c6c30c8d) (w 0x1c1431140b18d86 0x2638380088c47 0x18c2107c707041d 0x1c0432646318e0e)) (q (w 0x195638086548c9b 0x1972347c7010d1d 0x1b04322465d8e02 0x186e360861a8c8b) (w 0x1942319c6c10c65 0x19fc32c46518cfe 0x18b633f862c8cb3 0x7233fc82d0039))) (q (q (w 0xe6400e43e587ca 0x1a963ce801c8733 0x72353c82b0039 0xe5c00e438b8716) (w 0xe6e1cd801c872f 0x721efc3df0039 0x1f1c00e43eb87d6 0x1b0e410801c8d83)) (q (w 0x72362c8090039 0x20c400e46c79072 0x1bce40e801c8d93 0x7237dc7f50039) (w 0x1d6400e46fd904a 0x1c063ef801c8dff 0x72382c7370039 0x6c1f7401d8ef2)))))))) (q (q (q (q (q (q (q (w 0x4600883ee8037 0x19fa00bc01707dd 0x68425f43ef8f62 0x19fe0c886a4897f) (w 0xe2a352c7af0d4d 0x6841cd438b8f3e 0x1a9e2da89ba8737 0x12ea34ec1990d39)) (q (w 0x66432e44bb8332 0x1b063c686c08cbb 0x1b12361c7a70d85 0x1ef436346c58f32) (w 0x1b263da86c88d8f 0x1bea379c7a30de5 0x1eac37e46fb8f2a 0x1bfe3a686fe8dfb))) (q (q (w 0x1c12380c7910e01 0x1db400e47058e56 0x1c1e4cf82f0803b 0x25822bfc50b0afd) (w 0xc84528470d8e9a 0x42408286c48e33 0xa8c150894e8e57 0x26f401881c08e6f)) (q (w 0x6c41a475985a2 0x1de64328011002e 0x1e7608481051069 0x1ec619a810105bd) (w 0x1c8c3e3c67d05bd 0x1fd61a48a770fbf 0x20760808809853e 0x5a410c23b05d5)))) (q (q (q (w 0xa6a412c48f092a 0xc9c167482b84b6 0x20b62d485cf137a 0x2b5a418c91105d9) (w 0x1f9241cc2770a52 0xed430b49618766 0x267e22c845d0882 0x26ee3f5853f0fc9)) (q (w 0x1ec2528c39f10a5 0x6d41684ad7853e 0x16744164b038552 0x2c161888770905b) (w 0x2c1e48f81d50731 0x80417583571205 0x155428188970406 0x285c4554b0983ae))) (q (q (w 0x1b0250bc335053e 0x21e2585c109020a 0x4143804b0d914e 0x75c2794b0f8212) (w 0x142425e85551623 0x2c561aa83869627 0x2a8248ac9150579 0xe241c18283051a)) (q (w 0x2c5e21280ac9543 0xaac58cc03b0599 0x257c0b04a5994b2 0x10fc4a6495f8596) (w 0x231c49082be929b 0x29641674921920a 0xa0c1114a598556 0x3ac30b428d851a))))) (q (q (q (q (w 0x14f424185f09637 0x253e152894e963b 0xb7a58fc6410ded 0x2c8607582a7854e) (w 0x231c591c0c108a1 0x3140748126964b 0x2ca62cc82de964f 0xf62595c53f1591)) (q (w 0x14fc26f46958d2a 0x6c3624b2d8972 0xf62597c011002e 0xd0c2f14b31873e) (w 0x66426387a49667 0x3d458d4b358326 0x2cde07882de9637 0x131259cc64902d9))) (q (q (w 0xe4c40f8b3b8a52 0x14742ed4b3d871a 0x171c5434b3f8a2e 0x29260888a489683) (w 0x2d0e125824f0bc1 0x92e125824905c5 0x2b22025c04b09c9 0x12a5a2c24f0492)) (q (w 0x15542c5404b8092 0x2d2625c84c4968f 0x13120b7c14702dd 0x130c37c4b4b8b2e) (w 0x26ac2ed4b4d8ba6 0x2d3e2ec84cc9357 0x2d46185832f06d5 0x1b0a0b7c24d02dd)))) (q (q (q (w 0x936008801b002e 0xdba597c813165d 0x146c2624b538672 0x172c2f04b558a2e) (w 0x18cc372852e96af 0x15640ed84f28dcb 0x4400b86f296b3 0x17e25adc8410036)) (q (w 0x1a141b54b5d8b4a 0x277c0964b5f8c76 0x22b446d82de93bf 0x21ec57c48db911a) (w 0x1a5c1ec4b618c06 0x21ec5734b638c7a 0x2b9e301828f050a 0x178a1d1c3a307a9))) (q (q (w 0xcac1c04b65915a 0x268435381c096cf 0x39c4f44b698b6a 0x2b2c5188b6896d7) (w 0x19f43704acb85aa 0xdaa5b6c2dd16d3 0x1c8c2f2498b9316 0x272e19a89ca96df)) (q (w 0xa3e14782850445 0x2dc60cf819b0599 0xe225b9c6cd0989 0xc7c5b84b75852e) (w 0x223416f4b778eda 0xcdc46d4b798d02 0x13c413281e091b7 0x148c25f4b7b89ea)))))) (q (q (q (q (q (w 0x2c6658c82ce897f 0x15925bec8ad0bc1 0x171c4954b7f84d2 0x2e0622283989257) (w 0xeaa5c1c55b130d 0x9bc5a94b85882e 0x197c32a81cc84df 0x3c419a82de96a7)) (q (w 0x3c419a8170970f 0xccc0e382dc82e3 0x2c6c0e482e085bb 0xcce330865f0c36) (w 0x1016202840109bd 0x18c0e2826d0405 0x154637385509637 0x2e261c7838d07a1))) (q (q (w 0xbaa5c5c27306e1 0x18e40934b8d839e 0x2e4624b8466971f 0x13ca4f2c0f113c9) (w 0x17742788b938cd2 0x2e5e18885da972b 0x13a45ccc41d078d 0x106c23283c49737)) (q (w 0x2e40aa446580be 0x2e7e23a85be973b 0xbc25d0c33706d5 0x36c1674ba381ce) (w 0x2e9e350871a974b 0x284e29f85c71425 0x2a1a5d4c5650be5 0x2eb638d8bab912a)))) (q (q (q (w 0x24925d7c5fd0b7d 0x292a492c5290b8e 0x292e302887b063a 0x297a5d8c4490b61) (w 0x1d640a049f793ee 0x10ac34a88388eb3 0x2ece29489aa8d2b 0x17c25dac10d0275)) (q (w 0x1541e34bb79736 0x2ee6234846b0922 0x1f25ddc52709a5 0x10dc21880170022) (w 0x2aae0298aaa977b 0x2efe23b85b3175d 0x4f25e0c5ff0b7d 0x2eca5e1c2ef00a6))) (q (q (w 0x4342344bb38622 0x2f1e0398140978b 0x1aa45e4c88910f1 0x43448f846a9797) (w 0x2f3e2fd85c2979b 0x13a620e84e90ac9 0x15961908ab31499 0x11ac234841b078d)) (q (w 0xec426f4ab3888a 0x21ec1c14bd18a82 0x1440a04bd395fa 0x2c7426f4bd58276) (w 0x13c258ec3b310e2 0x26f40e04bd7875a 0x172c47a4bd985a2 0x17942f184090a8e))))) (q (q (q (q (w 0x2f6e44488ad08ae 0x2f7629981bb09a1 0x1b025efc5010b79 0x16f25f0c0d301b2) (w 0x18625f1c5fb0a0e 0x2b1230cc4fd097a 0x27d416a4ac584d2 0xecc22e49f58552)) (q (w 0x2f9e02e81e297cb 0xbac059805d0d81 0x13f42de4be985da 0xebc205865a97d7) (w 0x102e45688890a8a 0x117432dc8c309bd 0x614146838897db 0x2fc625c8b3a97df))) (q (q (w 0x15ca5f9c8c309c9 0x14fc51588f191e2 0x20e041861497eb 0x17dc2fa8ac51311) (w 0xe7c48646159222 0x17fc2fa4bf78972 0x2fee0368aae97f3 0x28825fecb7d0e11)) (q (w 0x18da510c8891236 0xd344814bc99792 0x258c390887497ff 0x2ffe5ff89a09803) (w 0x1782601c69107ad 0x2a042284c059196 0x26a619189a89503 0x2bc2603c0df1581)))) (q (q (q (w 0x2b2a578c33d0912 0x25042284acb8222 0x302625c84c69283 0xb7c59081c7129d) (w 0x3e422d494f85c6 0x4ac03687349817 0x51a606c175030e 0x240a322c6610c8a)) (q (w 0x303e1c4838305fa 0x30462d984bd0b61 0x20da609c29f057d 0x182c2574c15866e) (w 0x2e408e8112982f 0x306623e847b08d2 0x10e260dc18d182d 0x12bc25680730c0e))) (q (q (w 0x1ddc06c81830282 0x11ec1f083e7183b 0x308603b893e983f 0x3062611c0b90225) (w 0x307c3ab4c1988e2 0x11a405c838b1832 0x11f623d847d08e2 0xf5260cc505078d)) (q (w 0x114260fc38d071e 0x231c1c68c1f0242 0x302c35d86970d6e 0x201a090c38f0722) (w 0xb4418f829d170e 0x52c1c581b510e6 0x2c8c2da87c50eee 0x231c35f867d071a))))))) (q (q (q (q (q (q (w 0xe3c1c88c0b0d6e 0x17f460a88069647 0x114260ac4af182e 0x2c8c3ee8c1f819a) (w 0xe3c60586b7118e 0x2c8e40d838d0722 0x1f12612c33506dd 0x30a64178c278a1a)) (q (w 0x26461b489910bc1 0x1be4341871b0e12 0xe4414f83110d42 0x30ae19b85c70726) (w 0x1d5a616c1830eed 0x1fcc23e8b2308ee 0x11fc4948776985f 0x30741c54c3188f6))) (q (q (w 0x2c8c3ab8c2f1862 0x11ec1f083e70fe6 0x1224568447d88fa 0xe441c781010d1a) (w 0xe441c78c0a95a3 0x306e23b8c1a9647 0x22ca60ec909057d 0x302c40d4c2f9112)) (q (w 0xe441c788b09863 0x30ce2128b889163 0x20ca61ac4370961 0x15542f8447d88fa) (w 0x2ce659c86be986f 0x542047c08f113d 0x2ce422f4c398306 0xe2a59cc391071e)))) (q (q (q (w 0x10b461dc01b0022 0x30fe03183d4987b 0x30f2620c18102a1 0x303c1654c3d8862) (w 0xbe418f8152981f 0x4e2607c829181e 0xb606c8161005a 0x49a621c42f0965)) (q (w 0x106c23548a19142 0x63409d4c4588d2 0x228422d4c4788ee 0x312e06689d49893) (w 0x313637c8667057d 0x2cda627ca2d0989 0x1e409b4c51853e 0x315649086b698a7))) (q (q (w 0x2c6262bc29f0df1 0x2de41b54b198b6a 0x20ba62cc31116f3 0x16d41674c5b967a) (w 0x317e2d98be298bb 0x17d261ec8291879 0x4ea630c30305fa 0x54c5ce80b50306)) (q (w 0x17f4630847702aa 0x60c61984b482a7 0x22c435d86970eee 0x17f40a984931036) (w 0x2e409d415388ee 0xb205ac477016a 0x1a8433a82df01ce 0xbe462e87dd053e))))) (q (q (q (q (w 0xe2c0aa80d90602 0x11dc1c98391016a 0x1ddc0c183490b8e 0xf52016c153106e) (w 0x182c2e140b58d2e 0x259c455415388ee 0xe3c249881b066a 0x2372180c4830722)) (q (w 0xc0441b85c7174e 0xa7c1c983910906 0x22c646584de8603 0xe4c1c7853f1136) (w 0x2e7628287c492cf 0x2a5459e4c338b82 0x318e2e389671046 0x170a632c311150d))) (q (q (w 0x315c3654c67984e 0x16d42d98b3d0fba 0x28aa62bc3930722 0xe4c1c7853f1162) (w 0xb43f948b18b8e 0x201a016c83308fa 0x23743ee80c1181e 0x231c390829f08a2)) (q (w 0x115c35b89630d42 0x170c23884a11036 0xe341c8838f184e 0x120c30385c70726) (w 0x1ddc60684b0981f 0x3e460586bf0c82 0xe441c784711036 0x16ea613c60718ce)))) (q (q (q (w 0x303c6134c698a02 0x22d440d4c0f987a 0x1c8453b4c2788e2 0xe441c78c0b12c6) (w 0x31ae5ce882294ef 0x182c403833712ce 0x29dc40d8a270b82 0x29de61385c718ae)) (q (w 0x12b2613c4fd0b75 0xdbc2bc8175084a 0x1b54366868b0dda 0x31b640f8529167a) (w 0x1d5c6078a77105d 0x1fcc419847d005a 0x29de07c845e88fb 0xe441c784711861))) (q (q (w 0xe441c78a76981f 0x30c61a48c5094ef 0xe4414f86a30cfa 0x12c2628c5c70726) (w 0xa7c2cd4c6f8312 0x166e2e383930722 0x2c8a611cc231599 0x334611881b1176)) (q (w 0xe341c885bb0b42 0x17f401687570fe6 0x308e419847d106e 0x206c59180cd1175) (w 0x31c61c6839108e2 0x208c2aa84fd18b5 0xcac2f9853d09be 0x1a8436e82df0b8a)))))) (q (q (q (q (q (w 0x1adc35d867d0d9a 0xe4c1c8838f0d7e 0xe441c780f91816 0x137c2e28a8a98b7) (w 0xe441c7891b0df2 0x142c3e24a8b8726 0x2a2c3658b3d18e7 0xa7c62d881b0926)) (q (w 0x1fcc3ab85fd0fba 0x1414286882f1046 0x1f746388c230f8a 0x20dc01687570fe6) (w 0x303a611c83308fa 0x20bc5d78b3d0d6a 0x13042da87c50a1a 0x25c2607c5fd12e2))) (q (q (w 0x206a62dcc730bfa 0x316c40f4c71944e 0x11f441b8c23181e 0x1fcc419802d0eae) (w 0x119c02f8468805b 0x17f424984b288fb 0x1ddc08f8c0d08e2 0x26c422883d5084a)) (q (w 0x1a6448b8b2d106e 0x1b2c36986411236 0x208c4178b3d0daa 0x142c282850d103e) (w 0xe341c8838f0f8a 0x15461c813e981f 0x4c23e846d0886 0x12d2611c4750216)))) (q (q (q (w 0x20bc0388bbd0c0e 0x124441b88b1027e 0x4c41484931872 0x11ec24184750216) (w 0x20da5decc231163 0x1b2c456849310ee 0x208c280882f167a 0x2ef66118483177a)) (q (w 0x2ef427e88b11045 0x1fcc60787571846 0x17fc40348b1805a 0x166c44288370622) (w 0x11443598917134e 0x2ef61c68391019a 0x11c423e85a10b81 0x16d423885c0981f))) (q (q (w 0x308e60783010fba 0x4fc2d0805508d5 0x42c23a8c410b82 0x2ef43ee4c418026) (w 0x11c42e185c10b6a 0x308c4038c410eae 0x259a5decc0f08f6 0x2ef43f94c0f866e)) (q (w 0xeaa458c8b1005a 0x13d427881dd0842 0x11c430385ba977b 0x11b42d08bbd1847) (w 0x1742388ab508d6 0x135255ac3c309ea 0x1742354bbd8752 0x15840c4835a9883))))) (q (q (q (q (w 0x11fc2f885f5095e 0x4c6308155029e 0x201a23fc5fd005a 0x5d40c48b39066a) (w 0x5ec0b64b398202 0xe0c4034c61866a 0x12d4219873518c2 0x117c35f86491672)) (q (w 0x54408082f905fa 0x120c23d882502aa 0x50c1c88829071e 0x1fcc23f85fd0026) (w 0xbe6458881b005a 0x117e262887f0ae5 0x30ac3ee85b51865 0x181c305882f100e))) (q (q (w 0x171c62b447f906e 0x27f42cd48258b7e 0x14042dd85b50fba 0x20dc23f8825105e) (w 0x206c3f9838f05f2 0xe4460f42f99162 0x2e742de447f871a 0x231c23f459b8b6a)) (q (w 0x11dc3ab8c0b0d6e 0xe441c7859b0fba 0x26e459e459b9036 0x21fe1c6838f07a2) (w 0x2e242f0857106dd 0x1a2c34b87210242 0xcdc35f86bb12c6 0x20bc4038b230b8e)))) (q (q (q (w 0x181c3058757106e 0xbe42cd84770bfa 0xbe63f988b11036 0x20bc40385c7181d) (w 0x17f4303860b106e 0x316c29f88368ae3 0xe4c1c78b3d09be 0x1f7435d86dd0d9a)) (q (w 0x2c8c35b88c708fe 0x16f22cdc4770eae 0x166c41789fd8a1a 0x11fc3ee87c50b6a) (w 0x1d5c59186b7118e 0x170a2cdc57108ee 0x10c400b4b238a0e 0x12bc25a847b082a))) (q (q (w 0x2e76036812a9713 0x86c18182fd1751 0x11ec20a81550936 0x4c25784b51712) (w 0x10e457c88368607 0x12ac10a82fd15a2 0xf8423d814f100e 0x60c0c6818b07ce)) (q (w 0x5420a7c79f1872 0x50c241847b1672 0x12ac21283d08287 0x302c35d86970286) (w 0x15c4181814f0eae 0xe341c88829071e 0x206c411859b0026 0x17c45bf85f48287))))))))) (q (q (q (q (q (q (q (q (w 0x22c40a1802c829f 0x28aa016c2f90fe6 0x169c23e41438b8e 0xbe614f86a082a3) (w 0x56a016c02d1065 0x3032181c189063e 0x5e41b5447b81e2 0xc1c568c3351163)) (q (w 0x1f7418187769673 0xe44228847f0182 0x5c61e4303871a 0xab422280be96ff) (w 0x30ea5c4c10701aa 0x9841c34ba9802e 0x20a45bf4c0d83fa 0x20a45d44b7f885a))) (q (q (w 0x303e12285389753 0x50260fc4bd09a9 0x30742284c398316 0x12342488ba8983b) (w 0x123c2e684809877 0x315e1a482de987b 0x12b262dc6cd18c5 0x289c24d4c61985a)) (q (w 0x16d45d783e107ba 0x237462d871a8937 0xcdc303882f0906 0x318424d860b100e) (w 0x126e2da8baf106e 0x20dc4178c2b100d 0x316e2fe86070c16 0x12d40c68301100d)))) (q (q (q (w 0x318424d87dd18b6 0x1adc46383028937 0x20dc249881b14ee 0x1fcc016848318a2) (w 0x316c2558301100e 0x1fcc419849b0eae 0x12d423d87768603 0x1d5c53b86bf0c82)) (q (w 0x120c2da8c710936 0xc4c129864494ef 0x2d444f2817102da 0x1924078817915a2) (w 0x2374391868b0cfa 0x182c41b8807066e 0x1e6c2418a770bfa 0x126c3ab8007104e))) (q (q (w 0x5b6044815c800f 0x9dc3bb8735030e 0xb4568836f060e 0x20dc19b8607105e) (w 0x201c0bc87f30bfa 0x2d4a0b8c8330c16 0x1600288270f36 0x14129c313131d)) (q (w 0x226c2f082a504aa 0x22b444a8b8713ca 0x5c43408683111a 0x171c19b8607105e) (w 0x182c40385fd106e 0x126c3ab87f31066 0x1c25587f31066 0x20cc3f983010fba))))) (q (q (q (q (w 0x1e2df8832800b 0x120c61d897d1035 0xe3c59688371516 0x31ac40f891b1112) (w 0x16d42d987dd053e 0x1441987f3000e 0x1e19b82de800b 0x142e14171853e)) (q (w 0x16cc59e40059066 0x9dc21585768603 0x20cc18085be8937 0x20ba002c0050d96) (w 0x16419800518ce 0x20ba180c2430a71 0x208a322c5c712ce 0xcdc2da86451866))) (q (q (w 0x316c41b88070fba 0x142fe86070c16 0x11f2002c8330fe6 0x1434417479b8886) (w 0x123c41b85c3104a 0x168424048278946 0x14342dd84818b3a 0x259e419802d0c0e)) (q (w 0x209c01684810b7d 0x1f143f98833000a 0x263e28285c08903 0x1f7432285b51046) (w 0x12a462d8837182a 0x259c24086458bfa 0x1441987f3104e 0x17c441b44818f8a)))) (q (q (q (w 0x19142df88250b3a 0x2dfc20a8417105e 0x20cc3f984811752 0x170a240c7c5000a) (w 0x142c43f46458a1a 0x20bc21288330b86 0x1f1400284810862 0x208c30c8c6c904b)) (q (w 0x201c60a82770ae2 0x209430584a90946 0xfcc219882f0e6a 0x1424083f10862) (w 0x2e82002c8330fe6 0x1a2c2fe88370242 0xe3c1c88c0b0d7e 0x11dc3ab84711036))) (q (q (w 0x16f427e8b3c8243 0x1f742da86cd0242 0x231c2cd882308fe 0xe3c1c88c0b0d6e) (w 0x11dc3ab84711036 0x484517882e8243 0x30423d815b060e 0x1ddc1818451100e)) (q (w 0xb41c6859b1046 0x1f742da86bf0c82 0x302c35b88c708fe 0x11c440d838f0722) (w 0x1423b87570fe6 0xc4415e40059066 0x48633e8b6e805b 0xc0e21a80890159)))))) (q (q (q (q (q (w 0x1ada21ac9cf0251 0x7140fe447b96e6 0x128e2ad858a8903 0x12a603880770715) (w 0x8022adc3c708cd 0x110c234457183b2 0x1cd615882ee8b37 0x111417781d71771)) (q (w 0x1408684a90562 0x75c10044a98f8a 0x20ca412c1b90fe7 0x4245e14827941a) (w 0x20cc639882690ff 0x259e23b8832904f 0x29de24184250961 0x1a82413c967104d))) (q (q (w 0x12a409f49678572 0x168423485c3094a 0x12a6002810d08ee 0x29842548c1913ed) (w 0x168c234846b0922 0x1408684770b42 0x1ddc06d8ae08953 0x1c4454383110fba)) (q (w 0x201c2e38b3d0da2 0x181c3058837105e 0x43425485bf175e 0x1423b8827103e) (w 0x27de456868c8953 0x20bc4038b3d0d96 0x2ebc303860b106e 0x206c23b88270b7e)))) (q (q (q (w 0xe442284a8b8952 0x2cf46144b53871a 0x304616813a967b 0x5025a9c47716a6) (w 0xe341c78183187e 0x4141c5877701b2 0x1a6448b8b530212 0x1423b8b3d0da6)) (q (w 0x27dc3844b3d904e 0xc444fbc5c7150e 0x201c417883716a7 0x170c0a986070bfa) (w 0x2a2c2da87dd167a 0x207c23b84a91036 0xbba254c833104e 0x1545e6482783ae))) (q (q (w 0x16b41774a8b80a6 0xaa42db82d0967b 0x6dc06a82d096df 0x60c09b4b7f8b6e) (w 0x2ea624985f09743 0x2fa5e1c4830961 0x2dba0a5c4470296 0x5241824447836e)) (q (w 0x2f36066889896df 0x18041ee842d1705 0x305645482e09707 0x11b423483c31701) (w 0x30a612f83aa9703 0x30b60db82ab0599 0x80a474c27d11d1 0x13da619c1d30502))))) (q (q (q (q (w 0xd1c47a4c3b8aaa 0xfc0df4c518682 0x139412a81ca98b7 0x12f44664c6189be) (w 0x31c067861c98c7 0x5c00d86fe98cf 0xb7a635c7630022 0x222444680f91152)) (q (w 0x31c633e86b298db 0x2e4239bc737057d 0x11cc2364b918886 0x13fc6314c73821a) (w 0x31d62d48a6c98c7 0x18141c18a4d0aca 0x86c1924c7786a6 0x171c3514c798422))) (q (q (w 0xb842fe867d0f76 0x6640cb819501f2 0x65c0164c7b887a 0x258c43c402d8326) (w 0x31f645581010cf6 0x9dc39480790f15 0x3206285878a98ff 0x4ec641c1830ed5)) (q (w 0xda2642c0c108ee 0x24f419b888d0d02 0x1e82643c197032a 0x2bc60ca810d15e2) (w 0xcdc33e87231135 0x1ea45788793127a 0x4cc0cb8195152a 0x32262828a0e95e3)))) (q (q (q (w 0x321c188878b0f1e 0x1eec0ca8a6f0f52 0x321e30387b30bfa 0x23840bd80730e51) (w 0x43408287a10cfe 0x2bc43d28c870f26 0x17f43d987bb0b8e 0x238602881330c0e)) (q (w 0x238463f86070f65 0x502470c60b0f2e 0x32144708c8308ee 0x111c3c548e18182) (w 0x278621e89e095e3 0xecc56e88c308b9 0x12243d287a918ff 0x80c3d0850b0a0a))) (q (q (w 0x39c0ca80510222 0x321606e8ac09907 0x12fc576c2ff15d9 0x7540eb82230cfe) (w 0xaa43d68191035e 0x14fc3d44c878b6a 0xb340d7878a9917 0x2b7c3dd89110646)) (q (w 0x27d408887a1087a 0x1eb40c880df0cfe 0x2cc07385b50552 0x2d7e5af8126991b) (w 0x7d44888c830f75 0x27d43d68191035e 0x32343b54c8380ba 0x2a1c49a8b34991b))))))) (q (q (q (q (q (q (w 0x171c57887a50a52 0x17f430387bb0f66 0x16d415482cf060e 0x323e282878a95e3) (w 0x1ea41d98a5509c9 0x289c3d0843d191e 0x6640ca8af112e2 0x29560738c8d0b6a)) (q (w 0x1746418bff0405 0x2cc33f89f500a2 0x1eb435382cf059a 0x2e3233fc5b50552) (w 0x19fc18b8af186a2 0x64452a87970f16 0x1daa33fc2a90f5a 0x19fc5638191135a))) (q (q (w 0x6dc6434a558f5a 0x1a9c16782cd0f16 0xb5456382ef14aa 0x19fe2da82a90cfe) (w 0x6640ca83b309c9 0x1e9429484c694ab 0x320e52a87a909fa 0x1322643c477175d)) (q (w 0x4342354c8d873e 0x297e5478a5e9923 0x1eda547c11111ed 0x64c646467f8cfe) (w 0x13ac0f14c938332 0x325648d8a5489d7 0xbe0da802f0401 0x325e21b818b0155)))) (q (q (q (w 0x4fa469c8d308b1 0x4043c94c999516 0x3e41704c9b8cfe 0x26364c68458993b) (w 0x138264fca550f51 0x16d45cf4aef95de 0xcdc4a485e09943 0x65c0ca85c7127a)) (q (w 0x16f249ec67f0f26 0xea2651c50d0bf6 0x329e0198ca587ee 0x2eba654c50d0f15) (w 0x32b62da8cab88e2 0x181c6478c8b0f65 0x24f42388a270b82 0x24f62da8cad0f76))) (q (q (w 0x1e5a645c4831455 0x24f62da893d1482 0x6640cb843d0df1 0x32b436584c6995b) (w 0x32b60cc81930a52 0x3204657c60b0b79 0x1b45984c818b6a 0x11dc394874b0856)) (q (w 0x1eec34c8baf1536 0x32b426385c70da6 0x64464087a50a52 0x16d40cc81930f5a) (w 0x302a394c93d0f42 0x32ba54dc6a10d6e 0x1ca43d98ca90b6a 0xcdc64d82e48e53))))) (q (q (q (q (w 0x65423b8baf0f76 0x16d433f8793032e 0x1ca43cb893d0f42 0x1ca464e874a8e53) (w 0x19fc3c98197032a 0x327a394c93d0f42 0x17f42de4b31991e 0x24b463d874a9903)) (q (w 0x19e436e8b310b7a 0x16d433f87930e52 0x1a8233fc93d0f42 0x1ca60cc8197087a) (w 0x19e436686dd1905 0x24f60cc81930cea 0x1ea42948a7914a9 0x142c28287b30f4a))) (q (q (w 0x6640c9878b0a1a 0x29e62ff897094ab 0xb8233fc67f0f6d 0x21ec53e4b318202) (w 0x29f65e98afd062e 0x13cc57ec41d0789 0x424038813697a7 0x2cd429487b298f7)) (q (w 0x320e285850d0f4a 0x323e33f802d0f1d 0x1e5a64dc59f09e5 0x15545ca402d805a) (w 0x2b7448e8c92993b 0x141c28087a50f52 0x6545984c93832a 0x24f43d94b31832e)))) (q (q (q (w 0x2cd42d98be30b7a 0xb0415e88e10baa 0x19fc3c78193032e 0x1eec33a86cd120a) (w 0x19d439487b70b8e 0xabc17547299662 0x1ecc57b87a4927b 0x31dc649850b0f76)) (q (w 0x64c3d6819102a6 0x6343db87290f26 0x1b2c64147298ed6 0x65c2eb86f902a6) (w 0x1edc21e87290332 0x1b2c64a87a88baf 0x1e2a394cc830a0a 0x29542e145d78bae))) (q (q (w 0x1eca3c9c7b708ee 0x17f430387bb15ee 0x1e5c18887b70326 0x1e4c33f878f0bae) (w 0x1be43848a868baf 0x1eec3d987938b8e 0x6640cb85fd0c0e 0x2cd623b87b69663)) (q (w 0x16cc59a8a550b81 0x175e3db85d70f4a 0x16cc3c587291901 0x1e3c33389be8e53) (w 0x1ca43dd4a558cfe 0x65c52a86f90b8e 0x175c3a5843d0332 0x2cc418887968e53)))))) (q (q (q (q (q (w 0x295633f878f0c16 0x1b4416185d50995 0x1aa435789a70df2 0x64c0cb84510d66) (w 0xe7c33f878f0332 0x33421e87290f4a 0x175c3a5867f0f1e 0x23843a545d58f6e)) (q (w 0x64c0cb89bf0582 0x12d22ebc67f0f1e 0xcf41b54415882a 0x16f42cf8b948e53) (w 0x23862fd85010aaa 0x170a598c5011939 0x17543d08b3588e2 0x31de3038ca917c7))) (q (q (w 0x132c2258a5517c5 0x17042d987a50a52 0x31dc3d981990326 0x1e84238866d0da2) (w 0x1b443c58c830baa 0x175e2eb81998cda 0x66433f89bf0f1d 0x29560cc8c8e8cdb)) (q (w 0x5042b281f90711 0xb0c57b80c10f76 0x16743d68191032e 0x16cc3d2876b0302) (w 0x31dc3d985d7173e 0x1e8423a81930332 0x1e5c33f878f0baa 0xd3c3dd419394aa)))) (q (q (q (w 0xe0c13688e914de 0x6040c983070712 0x65428287a90ed6 0x16cc3d287ad0322) (w 0x31dc3d985d7173e 0x17543d08a550f2e 0x26fc3a541918f16 0x66433f878f0322)) (q (w 0x64e1a882f08323 0x64433681530e95 0x19fc3c78199005a 0x64603b8140805b) (w 0x28aa01fc03f0751 0xb43db41959196 0x65e2548756805b 0x19720ccc3930975))) (q (q (w 0xe4c34e434f8726 0x12ee1fd8c0e8953 0x26a223fc47f032d 0x140c61945658b6e) (w 0x175e28b83da8bab 0x2aca32ec5b71859 0x5ec137466d8026 0x19fe1f48b8284df)) (q (w 0x303234ec60314f9 0x1214205474b84fa 0x1d5e5218aca8817 0x102a3b5c2ad16fd) (w 0x259c228440b884e 0x1adc2ce8b1c8f17 0x12542f8478f8db2 0xb023cbc59d0abe))))) (q (q (q (q (w 0x180461a42c1834e 0x1e9648482c48f43 0x30523d4c6ab15b9 0x116a3d6c88d1112) (w 0xecc3d9c44101da 0x1eee5e481268f6f 0x1382484c0dd0e55 0xecc26f495b92b6)) (q (w 0x9324dfc4b91353 0x1140e5424d909a 0x29f6076845894ab 0x2ace03881d50401) (w 0x2b2e08581070d8d 0x2c76009800b01c9 0x11ba5bfc3b308b5 0x18d40684b838886))) (q (q (w 0x2f1a068c02d0c22 0x35409d463581ba 0x39c63f4bc7820e 0x13e42908a389793) (w 0x2f8e2d188269473 0x5c008801b0e09 0x10542574c0d8e82 0x3f408180d0882b)) (q (w 0x9542bb4c0f81f2 0x5f45c54c158492 0x174030846c9717 0x3cc24488d2985b) (w 0xb424288f49867 0x31de3458368986b 0xa844414c838e2a 0x323e0bc812a9107)))) (q (q (q (w 0xb45344c9381e6 0x1846016861094d3 0x2532004c02d0011 0xb430e494d805a) (w 0x185e01686168c3b 0x198230dc02d0c35 0xb43314661805a 0x197e016865e8cc7)) (q (w 0x83a311c02d0c45 0xb44cf420f805a 0x23d601688f4933f 0x2f6a199c02d0665) (w 0xb44a74bdb805a 0x31460168c50929f 0x319a39bc02d0e6d 0xcf4458402d805a))) (q (q (w 0x319e28585c09163 0x325603881d50405 0x3276282850b1091 0x327e06980d91069) (w 0x32a630d86570399 0x23d2656c61b0cc1 0xcf443a427384e6 0x2f8e5f1898e995f)) (q (w 0x25fa658c89705dd 0x13fc2794cb3819a 0x7ea65ac4bd03ae 0xb41ed4cb780f2) (w 0x2cae0e28b2a9973 0x32ee391868b06d5 0x5ba65ec61b0c9d 0x186c30b86610c86)))))))) (q (q (q (q (q (q (q (w 0x32fe03c813e82df 0x330632f86550395 0x4fa661c50b1419 0x1e7441a8cc580e2) (w 0x3e43dd4cc79842 0x332e30e83da9993 0x11a252dca4d14b5 0x7f2666c445021e)) (q (w 0x12d2667c2030062 0x582668c18d08e6 0x2692669c2450486 0x335627b89a5833a) (w 0x1362533ca670989 0x136615e82bf004e 0x104c1e385550871 0x5e407987ba99af))) (q (q (w 0x7641e184f499b3 0x337605780d099b7 0xbb44b5c1cf12d5 0x25ac4184cdf85e2) (w 0x24442fc496b85e2 0x338e28287d099c3 0xb7a672c37b12e2 0x1162673c29f01f2)) (q (w 0x21a4674c48901e6 0x222467387ff06a6 0xcac35986a90cfa 0xe7c30c884c99d7) (w 0x3346758451073a 0xfa41f1847718d6 0x210421e851f07da 0x339667287e908e2)))) (q (q (q (w 0xdec6728ce30b85 0x218414987d099cb 0x33be14887d099db 0xf8c267803f09a1) (w 0xf1201fc5230a3e 0x134c4264cf180aa 0x33d627d84f299e7 0x1484279806109e1)) (q (w 0x36c3c14cf78a46 0x3396672886499f3 0x37416581b50fa1 0x33f623b886499f7) (w 0xb2c0a081f30381 0x33f467d821719f2 0xfba0e0c37906e6 0x2f5409d82cf0176))) (q (q (w 0x33ec0e085b719f2 0x2ee1bc837319fa 0x70609f80b30281 0x5720f9c1f90fa1) (w 0xf8c10b82910126 0x3943e8837306f2 0x7cc0a081c102aa 0x2ec1bc83ed0442)) (q (w 0x24e1bd88650b86 0x24c3e88c210f05 0x226a049ccfd06f2 0x14fc49240bb8b8e) (w 0x5dc677874081cb 0x29e43f481f39126 0x1ffc07888650656 0xfb40498c6b06a6))))) (q (q (q (q (w 0x7ca0fcc3e307d2 0x24c63580f10656 0x7ce1f183e907da 0xe7c0928a090989) (w 0xb2c0bb80c100da 0x1f4414881f5181a 0x12e41b981f30fd2 0x1ffc0788ce510ae)) (q (w 0xfb40498c6b06a6 0x21a40fc83e307d2 0x215c195826d01ca 0x1782049c52919ca) (w 0x24c67641f394d2 0xdec28585bc8127 0x2194049884d0b66 0x16cc01f40938fa2))) (q (q (w 0x148429285f283eb 0xde629588f483f3 0x21a23a0c5971351 0x17fc2f94a098be6) (w 0xbac5f382ec94d3 0x2f9e537886094f3 0x24e049860503f1 0x131c11682f511e9)) (q (w 0x14a45438bd104a2 0x20a428a84b914de 0xecc1e841f98b8e 0x7d628581f485eb) (w 0x17840fa81f90499 0x1b3444a891b115a 0x10ac2bb86ed0dd6 0x14fc1f683e907c6)))) (q (q (q (w 0x303413688650b8e 0xf8c1f683e90522 0x21a43e8829310c2 0x338c42b40938126) (w 0x182c59a41f58126 0x7d42788cf7078a 0x215c29183e90a42 0x3e43d640938126)) (q (w 0x7e601e83a883eb 0x133a049c09310c9 0x4da126c4d118b6 0x17453943e381b2) (w 0x1eb618382d2899f 0x25741888bab0ce9 0x16d443085c70fd2 0xe7c6794a6f909a))) (q (q (w 0x332a539c51f073a 0x116c1e880af0806 0x10f41cf845108ae 0x219228ac8290a2a) (w 0x23642684bab8a0a 0x147c110821d109a 0x148458848d98a46 0xc441b44b118a46)) (q (w 0xcdc2fc886898b7 0x339629085250656 0x1702676c4710789 0x33b454c8a9514de) (w 0x33dc2788869038a 0x21942828b9509e6 0x148c1f4852119ca 0x29be3e880931026)))))) (q (q (q (q (q (w 0x339619e817906dd 0x2c4248fc91f08d1 0x29bc677c7ff1756 0x2eac3e84a6f8fa2) (w 0x148403084f31757 0xa7c4a54cf38a46 0xcdc2da87e90b8e 0x71443286690b82)) (q (w 0x148c2908bab09e6 0x118424180931026 0x33cc1e28cef14de 0x13da230c7d107d2) (w 0x13c2537c5211756 0x148c2908a6f03de 0x2362230c4610fa2 0x6a246cc84d0b6e))) (q (q (w 0x8c42634a6f804e 0x14945d444c7845a 0x33466c4ba98a42 0x21042e184770ec6) (w 0x17c45d487e90906 0x148429285fd12e2 0x2eae43280931026 0x16d41548a1105dd)) (q (w 0x33be49086d89423 0x21841cf8b2d0622 0x16f401f8607109a 0x118442b80931026) (w 0xe7c62a8b7e99e7 0xbbc42680e70622 0x33467985a30b66 0x24c4098a110fd2)))) (q (q (q (w 0x10f45d5886910ca 0x118442b88410766 0xf4430385829423 0x236444d839f10c2) (w 0x339c16f87e90b26 0x258c33e86970e42 0x3e460586bf0d76 0xecc50887ff066e)) (q (w 0x11c43b18841087a 0x204c28f852108ee 0x2eac43488650126 0xbaa508c46110ae) (w 0x8742e085a306ba 0x233c1b44c558442 0x181c0728860919f 0x175e01685d699e7))) (q (q (w 0xafc2ed81c90a96 0x241444a895d0bc2 0x1a04341888d115a 0x171c19b829f06d2) (w 0x20a42da87e90622 0x215c049881304da 0x36c193482988c2 0x170267cc2cd05a2)) (q (w 0x284462a87ff1052 0x2eac43488650126 0x28462d182ea9053 0xcac19b87ff0b82) (w 0x20a641487d09757 0x26fa62ac5fd10c9 0x1b7426289b10ada 0x1adc35d86cd0d2e))))) (q (q (q (q (w 0xecc1cf843d08ae 0x143442688610972 0x1f4423088570a16 0x210443285f10906) (w 0x14842928c551752 0x9b40724c559052 0x1434430850b109a 0x315443488290fa2)) (q (w 0x204c19e846110ae 0x219462a88690126 0x2e8e1958ba29053 0x315602981ed03c5) (w 0x1342620c0611881 0x148c28f81ef03ce 0x23643e84cfb9052 0x34062a188f499ff))) (q (q (w 0x2dc1f780df064d 0xaa42b389570b62 0x874292821703ca 0x118404985230442) (w 0x20a443285b503ce 0x1d8c07c81189a07 0x289c2e1884108ee 0xcdc0e2846110ae)) (q (w 0x21942da8c8110d2 0x340c0ea87ff03de 0x33cc04988131052 0x9b46408869066e) (w 0x21942da80931026 0x7543ff81ef11b2 0x118442b88291a06 0x204c13689688233)))) (q (q (q (w 0x22344fd48d98126 0x1fa441481c50d02 0x25a604988130232 0x133c2dc84751761) (w 0xad44b488d902ea 0x149416b81e50026 0x148c1f68221043a 0x1fa4414886508c2)) (q (w 0x3643c142b58232 0x33f40a081c107de 0x75410e846118aa 0x5d441482b50ffe) (w 0x11a42f6835c87db 0x11d42e085a113d6 0x8740498221021a 0xad43ff882903de))) (q (q (w 0x2304434421d90ca 0x204c136831115aa 0x1fa441481ef0126 0x21041f688650232) (w 0xaec1b842b5843a 0x231c36684510992 0x12e437086d90d16 0x33ec426839f15ba)) (q (w 0x210421e82b50b72 0x204c13683ed043a 0x71423088570126 0x4643f4882910ca) (w 0x20a40f78865142a 0x29cc6778adc843b 0x7bc0e2846110ae 0x16cc426882903ce))))))) (q (q (q (q (q (q (w 0x33404988130622 0x1d8c08c87e910ca 0x7bc43285bd043a 0x11c442040939052) (w 0x7bc43285c30126 0x2f9c43440939052 0x16cc67d41198c0e 0x17f408c41ef90ca)) (q (w 0x9b404981ef109a 0x20a40e2846110ae 0x2822049c7d110ca 0x1484292832b066e) (w 0x62467583868233 0x3341cf878308a2 0x16d42d987e9109a 0x11c4420843d0b7a))) (q (q (w 0x170c04981530ec6 0xe7c490867483df 0x213418880cd19ce 0x16f42da85b30fd2) (w 0x28543b184711082 0x7bc40981190b86 0xe7c21e8a808233 0x11c43b18841019a)) (q (w 0x2c4442b84b908ee 0x25c43f485c30fa2 0x21842d9884d0a52 0x147c29080930b0a) (w 0x46608c87ff0b7a 0x9d447a41ef8c16 0xb7c05784d8843b 0x2a1c0e4829f057e)))) (q (q (q (w 0x171c188896d04a6 0x225439189a70cfa 0xad619b80bb0e36 0x13cc3ff81c512d9) (w 0xfb629185211622 0x238c05d81c51755 0x1c5433e83ed10ae 0x171c5438709115a)) (q (w 0x1fa418885fd10d2 0x7bc4098477141e 0x1f4408c860710c2 0xfbc506884c87df) (w 0x17f408c43ef88ee 0x147e30d865688c3 0x33b427845ed98c2 0x148c1f4852119ee))) (q (q (w 0x26fc48e84c48a43 0x148442b853f0972 0x21844208529073e 0x21a408c860708e2) (w 0x148e67f85c108c2 0x14fc384891b137d 0x21844208857150e 0x46430384710a42)) (q (w 0x204c18888690b8e 0xfc426452183de 0x118429187e90a42 0x1204471403f8b82) (w 0xfb416288570346 0x1f4438a867d134e 0x21a429485c70bb6 0x33430385fd10c2))))) (q (q (q (q (w 0x16cc3f4884d0622 0x464049803f0b6a 0xfbc3b181ef1026 0xb1208ccce3007f) (w 0x142c3e841ef8346 0x14343e843ed909a 0x118601f886107df 0x14521f7c3ef007d)) (q (w 0x19c4448699122e 0x299c36586d300d6 0xfbc4308529098a 0x46442b84b90766) (w 0x210423b8763073e 0xfbe3058a270b7e 0xecc3c78b2d10d1 0x21a2240c4b9087a))) (q (q (w 0x12044208ba90176 0x22b448d86cd0656 0x14a41cf84c50d96 0xca41c044818972) (w 0x12040498221042e 0x16d408c885708c2 0xfc1f6860b07de 0x171c5d685e08127)) (q (w 0x11ec43c41198a7e 0x2ea442080f3073e 0x213429488570972 0x53c24188610a16) (w 0xfc282850d0a4a 0x10f43c7421787d2 0x2ea423b8841175e 0x1d8c1cf84c50d9a)))) (q (q (q (w 0x141442b84b9042e 0x2184285884d0a52 0x226a10bc03f0a1a 0x1c7c543857506c2) (w 0x246c36e88950dd6 0x171c29f85290db2 0xca606689208443 0xcf405d839f189d)) (q (w 0x204c294821710d2 0x12e428688610126 0x141442b850b109a 0x26e41e84217807e) (w 0x17f410b4361898a 0xf242b942178fa2 0x1c7c36686f1098a 0x2cb419e80bb0e36))) (q (q (w 0x21a429f85290442 0x213443084b9042e 0x1414285850d10ae 0x24c409803f0fa2) (w 0x229c45487de807f 0x24e19b80f911ba 0x2cb210bc9451455 0x1b6c4d443e98442)) (q (w 0x28ac10b871d0b2a 0x2a1a1f6c3b30a7e 0x237c1b443ef9906 0x16c1e344618176) (w 0x12061cf845080b7 0x49a01fc03f10c9 0x71456440eb81d6 0x148633e89e48a2b)))))) (q (q (q (q (q (w 0x148e066839f1241 0x2be01380af1959 0x149607680f70c39 0x195e2e4830d0bb5) (w 0xda2370c8ad10ed 0x23d23b1c31304ea 0x13430e478384e2 0x1fa610786528fa3)) (q (w 0x17da3ffc1cd054a 0x1fa40e648138c0a 0xcec19886608fd3 0x210621b85889053) (w 0xf8a426c58f09c1 0x35c36143e380ee 0xef422d485781be 0x176a430c5250c3a))) (q (q (w 0x10f424048658a5a 0x229e1da8cca90d3 0x176a46cc1c509e9 0xcdc2f049458b92) (w 0x116c1e5812892d3 0x3cc1e5c43d08a2 0x282613b857893f7 0xf6a506c48507b5)) (q (w 0x6941624a2b875e 0xc4c4324a73861e 0x2c46191895e90cb 0x332a4a2c30b1289) (w 0x2eae1d08ba9875e 0xd341a8819d0445 0x2eb601f82ed05de 0x2ec628e851b0df1)))) (q (q (q (w 0x100620084090ae5 0x2bca204c5cb1665 0x6622e5c4fb0aaa 0x2bce1d783b30c66) (w 0x2cce19783390cbd 0xb25f3c3b51755 0x2f9c1ed845b01fe 0x116a627c0c7087a)) (q (w 0x6741754c5581fe 0x15542f94c83833e 0x12f42aa8cf499c7 0x33be1a985f499d7) (w 0xa9a62ac3b518a9 0xfc43d42a781fa 0x88e01f822290f7 0x15fa383c03f0e0d))) (q (q (w 0xfc4cc457f807e 0x26b601f89ac9333 0xc5a4a8c03f12a1 0xfc5264317807e) (w 0x261e01f8986949b 0x240a53fc03f14fd 0xfc4884903807e 0x2b6601f8ad89223)) (q (w 0x20c2511c03f1445 0xfc5844831807e 0x4601f80109613 0x2892550c03f1541) (w 0xfc1464a25807e 0x5e01f8016851b 0x2b9a00dc03f0035 0xfc5b04ae7807e))))) (q (q (q (q (w 0x292e01f8a4a96c3 0x1a72147c03f051d 0xfc4ba469d807e 0x185601f861492eb) (w 0x2fba5ffc03f17fd 0xfc4744bef807e 0x337e01f8cde91d3 0x338252dc03f14b5)) (q (w 0xfc66a4ce1807e 0x269601f89a499ab 0x1c0201fc03f12d5 0x3fc66e496b8022) (w 0xcfc47a4cf3832e 0xc7c0c488ea867f 0xc7618e887a91d7 0xe0a67ac3870712))) (q (q (w 0x9f4143831710f6 0x73c18b4cf599ea 0x6c00b896a99ef 0xe24143887a92d7) (w 0x14cc2684cfb8706 0x134a67ec5090366 0x14240d98cff8a66 0x4400d86c09a07)) (q (w 0x21ec47483869a0b 0xe0c1a688e89a0f 0x3343a94d098712 0x12c6304d0b8fb2) (w 0x3436042804098c3 0x116a687c5930579 0x40458082a70fa2 0x121c3e8c3db066a)))) (q (q (q (w 0x344e27f8c1e9a23 0xaf426c822706d1 0x34561da845a89b3 0x345e0cf819b05a1) (w 0x1faa68cc4b90991 0x1d2268dc765019a 0x3343ae4d1d938a 0x40c68a4d1f8fc6)) (q (w 0x348e03c81409a43 0x34963b98c0b0e91 0x349e302818919e9 0x1332694c30b11e9) (w 0x6dc6894d2b8a52 0x181467a4d138b6e 0x2c462b28b1099eb 0xc8c4d789111719))) (q (q (w 0xbba4d7c7990552 0x103a696c19d143a 0x103e1ac8911135a 0x341a697c8f70039) (w 0x181467d83190642 0xeb463189609a0f 0x34ce19788f49a63 0x34d6140828b0445)) (q (w 0x341a69bc33911e9 0x341c3f84d398312 0x34ee3ca87c10ee6 0x34f60c681830ee9) (w 0x26825a6cb4d1355 0x2eb269fc5b7036e 0x17c26a0c2cb035e 0x244401f4d43883a)))))))))) (q (q (q (q (q (w 0x3516069813a807f 0x4400d80170039 0x1fc40c48d3a9a8f 0x1f6c3c88d389a77) (w 0x2b8c07987549a93 0x3cc3a84d4b81ce 0x1bfa6a5cd4b1a9b 0x353e3a480d701be)) (q (w 0x1c126a8c2a911ed 0x1e403b873b0ed6 0x9b4477473b80e2 0xc3c0d282bc91df) (w 0x354e02881fa861f 0x209a69dcd3b0ee5 0x62c3934d558562 0x5c6824d578306))) (q (q (w 0x35661a682229a0b 0x23326adc2a9104d 0x7326aec8270b5a 0x75c1754d5f84a2) (w 0x23ae30688ea9ac3 0x299a6acc3511ab1 0xe846654d638a4e 0x314065861c9acb)) (q (w 0x17826b4c4511acf 0x6dc60f4d6b8a8e 0x318c5328cb4983f 0x17842b783689adb) (w 0xc442ed8a011052 0x18344ba4d6f8b8e 0x35ce5a183689ae3 0x11426bac5470ae9)))) (q (q (q (w 0x29ac22b4d779972 0x67c41387aa9af3 0x35e61d98d789af7 0x7f26aec5031ab9) (w 0x1bea6becccf0386 0x8b40d64d7f998a 0x29fc13e8a4c9b03 0x360e0c08d099a12)) (q (w 0x1ee2410c2a91041 0x36160cd879112ae 0x361e5bf88c315b9 0x16f452b86071375) (w 0x1f9428585b31a62 0x34c46c387e29a63 0x2f4c27a4d318fca 0x13ca6c4c50517a7))) (q (q (w 0x13d45178d8b94ca 0x1a4c1ea4d8d8a0a 0x88c05c83049b1f 0x21cc2ce81af106a) (w 0x7544d689010596 0x103c16a82eb039e 0x299a6c8c2a910de 0x12dc1d680630a52)) (q (w 0x13cc66a820310da 0x278442e8505145e 0xd6412d8a5110a6 0x2b1c56282eb01ce) (w 0x68c4d6831b039e 0x16d44ab82cf137a 0x364e15484471b22 0x60c23b8c21161d))))) (q (q (q (w 0x22e44618b7e9b2b 0x13d2461c7e512c2 0x14146c48d9794c2 0xba429e84531186) (w 0x16cc2fa85f10fc6 0x3666073859d0b3e 0x14a425c847b16fd 0x1f943f1899b08f7)) (q (w 0x27f4282850b0fd6 0x10f40738d991902 0x4ea6ccc7ed0bfa 0x32026cdc18308ee) (w 0x17d26cec50b0b66 0x17f46cc85a905ce 0x7146c342e78fda 0x366641382ef0fca))) (q (q (w 0x320429e85051185 0x36642d485a30be2 0xb9c6cd875101e6 0x1fbc2fe8d9d0fc6) (w 0x10f46c28d930fda 0x24426d0c4831b3f 0x368e17581fb046a 0x32042d880bd0d8d)) (q (w 0x75c0f582fb097e 0x208419382d513ea 0x26f416784470476 0x255c0da82a90b6a) (w 0xc9e1af80c10f0e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,11437553318590417354774),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(21,124521868339641412000743429),(22,1842008535035191302),(23,8560104494653659848837),(31,9408663730893022838934),(37,1612345298024325127),(44,13825794191),(45,126457663250575),(63,756695457309204614),(65,8458428361137165939681114902822917),(71,65894021054729772913016965),(73,4685896380920317272089),(87,2150098843603384418180325745795078),(88,129660319644891343849947155),(90,233650919079944),(93,1720444884228038718),(104,19949194593122984313012228),(114,4685981958111746310192),(117,10330424396850718212115),(139,117659959230615),(140,4685981958111746310204),(141,963869838073323654),(144,1400689310483333182),(161,1720444884228038750),(165,8080475631340185878675),(167,77380661420845722727334094),(168,1130525566757953671),(169,136904768495769),(182,7564011834922329391249),(183,3189150858733221330176814804440641653014839300),(184,11437553318590417379350),(200,7969754636150751002757),(201,869295345141858454),(202,13245334269153927553118),(203,548888),(204,222108194734179),(212,1315079681447600132),(213,1315106070263595045),(214,1315106069726666756),(223,810742502202318980),(224,972865490711109768),(225,1026919682631049348),(229,1324087980348203014),(230,1324114368627269638),(240,819750800968704134),(241,1035923583082487942),(242,1035927981531652230),(247,1387199398966370324),(249,945824577910272755534022524972),(250,15237433991081509568537),(252,13691822229),(263,1769972931565568044),(267,314473646385412919117069566022),(270,279806488290705078612448911406),(272,13245334264205454123073),(273,102266259734690),(285,73751559406503730701631636),(293,1396146124343336982),(294,604186074354943536044875022504),(297,1711434936193916973),(305,53199193175658590463164552),(311,175926222905361),(313,262466864817246087142086918161),(326,869296994543485073),(327,1085473625552068770),(339,1396163717401862163),(346,38387564200832184520990773),(352,11363649242107861958661),(357,103366241058964),(362,104465887043734),(366,11437445232199360462895),(371,631416522170851623947238826036),(378,1477237308465479748),(380,15385134050509878386741),(384,131957301805245),(385,72845344589573134576918664),(391,11363649248705133297709),(395,869298644079460514),(398,9408708777335999340706),(403,55315034729918074989322261),(404,1878038432035807257),(409,3456759802610970293228846808983953707041439748),(415,32039412209135385533857836),(423,218259904036963),(432,3984951637365066612804),(444,34156176271745788752117806),(453,80273342496835),(458,15302434948),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(465,1477236207812411397),(467,15302492357),(468,13691822212),(469,1144046262788145326),(479,12027736550504854511622),(482,117661570228358),(483,126457663250566),(485,103375702624076643029925908),(489,1477288985042141192),(493,224307486244930),(495,923326993851793540),(497,6235720159176139391109),(498,932334193106534532),(500,4685981958111746375745),(501,986377388634980484),(502,4686022496006085263447),(503,36876406917306148840767536),(512,1657386792527716423),(514,1612345298024800335),(516,210015244501051),(517,1860056472676393039),(519,631407152995754114171500994708),(520,128452427041132916653998094),(522,140751985565856),(538,1535741218305245192),(547,1031424932129874068),(548,119861130453138),(559,34156213174253781957345348),(560,38387564200831634563891248),(562,14966907031),(573,34155954888303854976794646),(574,999917878962176135),(575,22817562677),(576,186923755388948),(589,1657386792661819409),(593,77380661380308926557970608),(596,224307217989731),(605,16108069005),(607,15436906723),(611,1603336999258267693),(615,972869339471618183),(617,1062977070777794724),(620,435612606965043340591911241923478046261254),(628,1080995317846433966),(629,348491517940585970088592106528330732593286),(650,1612380483202375781),(655,1328598175166021636),(656,1950094376470626329),(657,1878056573977665561),(658,15089828501747556081668),(663,1639371844329701420),(667,73753035317191154129543332),(668,131957301805228),(669,130307430383788),(679,13503521126143398363182),(680,14462814868921438027822),(681,13503584176538181550126),(685,69521425955105635693084806),(690,1031424932129906845),(691,1121499673590669476),(692,1144045712428351662),(696,8560329674634894049415),(703,77682671420237203461447816),(705,9445818464107210014801),(717,999919528296767638),(741,1148550411634647238),(744,139654822838458),(746,1085494515534733448),(747,4021741525127057809414),(751,4685981961959567392816),(758,7261357683376656222105742725922820),(776,1751936540138848260),(777,1396185707164516377),(778,77380661294713593589498018),(779,1787965337157812228),(780,1121526065091354820),(781,1823994134176776196),(782,1842008532686258180),(783,7748447747163028619411),(784,126033542186047456325828627),(785,1751958533056086060),(786,231452566929416),(787,3025572303103154487316),(788,1445717610041311280),(789,15237582613718174720038),(790,3350797),(791,3481873),(792,216061149036610),(793,222658218803266),(794,7969808679346279424133),(797,3449113),(799,3514649),(800,3547417),(802,1153058409979510953),(803,3514655),(804,3547423),(806,3252517),(808,3350821),(810,3252519),(811,208914457518133),(812,3350823),(813,1544795152240623686),(814,1031427681311695017),(815,1783483730447679532),(816,1819512527466643500),(817,1842030525603495980),(820,1121523314164293758),(821,3121461),(822,1035946675980648595),(824,14056905428455328612372),(825,6936696433976766767237),(827,3449143),(830,3547447),(831,1148550411701747919),(837,3547457),(838,210015244443713),(839,3252551),(842,4169419061608480645128),(843,3481929),(844,3514697),(846,9408924951217087725728),(847,217710416478274),(848,1878068121400131634),(849,1945622115810689074),(850,80273342496875),(851,1121499673590669445),(853,2941269),(854,3449173),(856,4169419069305263521812),(858,2924887),(860,3449175),(862,255041945254946268964603609110),(864,92368775725188),(865,1026900988382969956),(866,864771401797632064),(867,1143994578694602878),(868,1080944183911415920),(870,3416421),(871,3449189),(872,3481957),(875,197367035363336),(877,3449191),(878,3481959),(880,227057674731575),(882,33853944816854226891718700),(888,3481969),(889,963850593599782998),(892,1860053722890649650),(893,819735405523927094),(894,1035908187637710950),(895,684627416702812184),(896,810728206269186100),(897,118209782243481),(898,657604719426961424),(899,1040435979809554582),(901,1715933587817988144),(902,73751227189444172354920472),(907,3137845),(908,1153027619090047124),(916,1441221704109490208),(917,7084373967159050666048),(922,100616455241875),(923,51177427936563469212387987540404125700),(925,6678482547141717557264),(928,1612349146651090995),(933,77379812613877415105822880),(939,628948804001927862463782781063),(940,4949472509237594499126244993605780),(945,1441214007528112173),(949,1031423831812808851),(956,136354073264332),(961,279806488290705078612448911404),(965,1032544755960121344578873106469),(967,1030043493346834641115255857234),(969,38387564191842578593185842),(971,1153061708782952655),(973,999919528296767623),(974,1116993323170717828),(976,1148550411030102161),(978,1535760461839237140),(980,1535784104560877606),(982,9002826357370357186621),(984,1396163717603188786),(985,1540278906014343187),(987,1540287703248216083),(989,3468379716618840883220),(995,1950092727203282966),(1000,56830784629251871075163757085595197444),(1007,1724912745834758166),(1012,32040297616812779986280454),(1017,8560329682331811217544),(1018,572004985123258390),(1023,262474117966272348303336464390),(1028,572004985123282966),(1033,1148548761762930878),(1038,69824827285557),(1040,73751559370474932877361300),(1042,70126220964835477270102149),(1043,1040432131183288470),(1044,14905541226988472623148),(1045,8855301951524280041616),(1046,9408969986663605567636),(1048,9408663734191759048854),(1050,136349240836228),(1052,1657386792057839633),(1056,9445818464107209556113),(1062,1612356293946564646),(1067,8412530535465772695652),(1072,8296352310013454361379438493581316),(1074,1711434935388610605),(1076,186923755429908),(1080,1540287703718486098),(1081,846776247090651269),(1082,210015244501054),(1083,210015244501047),(1084,188022797295638),(1085,1148524020670759074),(1086,1720444882952806462),(1087,7969817696441138839687),(1088,28412966809682178847457288),(1089,1387141674538803225),(1090,1387141674270367769),(1091,9408812373322977894598),(1092,3383639),(1093,2810185),(1094,3383607),(1095,18740379517029239962648584),(1096,18740379584583234373206036),(1097,2287643992258695602198),(1098,3416445),(1099,1071984270166614182),(1100,10330568524683647590420),(1101,14093884496544566927422),(1102,1153061708313116883),(1103,8043501078399339872396),(1104,1544752266052026388),(1105,1265563178176757782),(1106,28412966863725374375903249),(1107,32039744304576306618712068),(1108,1540282755446104086),(1109,1396163717401862197),(1110,3383679),(1111,3137917),(1112,1441221704109490201),(1113,188022327394359),(1114,8523538487),(1115,3121521),(1116,1612349146651205702),(1117,188571747647508),(1118,3121473),(1119,33854018603831621241552942),(1120,140204444549336),(1121,569506823791896192379183857686),(1122,2548021),(1123,3416405),(1124,128105990357056),(1125,3137895),(1126,8560329705973257527465),(1127,1391648023146627120),(1128,210015244632158),(1129,115465033918161135642271766),(1130,1148524020133937302),(1131,210015244632126),(1132,1044962122311188519),(1133,15237582613718174720022),(1134,1720444882952658999),(1135,3137857),(1136,140204444623079),(1137,4685981958111746293798),(1138,38385793119740276106379296),(1139,75867068865325044331724948),(1140,869296994543542434),(1141,1085473625216458909),(1142,1387138925356941337),(1143,1441256895997812768),(1144,1724940787072729168),(1145,1148555358832672879),(1146,3911061060685136248876),(1147,824256599686299783),(1148,1098981675319402643),(1149,104465886789779),(1150,14093884491596093440062),(1151,134702456684694),(1152,1098981675453816980),(1153,105015844151461),(1154,3416373),(1155,18135842874288826065534996),(1156,58035191665068833410031680),(1157,2924885),(1158,3726683700737352171540),(1159,8781695141206178586793),(1160,1148522920622260386),(1161,38387453479834795660148768),(1162,19647258416744840498020384),(1163,3514709),(1164,127554691555464),(1165,3383655),(1166,2941285),(1167,8191327264456335212694),(1168,1878038432035807252),(1169,12544812889799420968980),(1170,4685981961960037007408),(1171,8560329678483520290951),(1172,1126021967331434643),(1173,38387564200831634563792928),(1174,136904768397465),(1175,968374536138596406),(1176,9371635123209427206198),(1177,1860016886029533206),(1178,3121509),(1179,1873559574641508400),(1180,3121463),(1181,1441187618913443888),(1182,104466155495590),(1183,7969714102104837128325),(1184,13135613063734913171476),(1185,3137879),(1186,208914457567291),(1187,3449161),(1188,3137847),(1189,38387896201690914952200230),(1190,3911083585280879411204),(1191,421967749342159460831587756568784098344964),(1192,73753330478608783041462468),(1193,8855504636049311998088),(1194,819738700903809047),(1195,1121496924677243028),(1196,2793801),(1197,108210298332287599078989862),(1198,1396149973036736550),(1199,68915708509049480019157140),(1200,1035926876180766772),(1201,3514711),(1202,2810167),(1203,126035018141776923609833493),(1204,14093884496544365289527),(1205,981897982156111924),(1206,11437553318590417379366),(1207,186923621056532),(1208,140754200363189),(1209,4686022485557503213606),(1210,77380144655275139454468253),(1211,1720444884831887425),(1212,125357211033664),(1213,1080989267109191734),(1214,188022797295686),(1215,19647332235247982129446932),(1216,633898146676441616215547707565),(1217,9445818464106941382829),(1218,1400671166997774358),(1219,77380144857964065150599372),(1220,1148555905367113890),(1221,4501491978483175751712),(1222,28412966863738020437475350),(1223,1121530463137759401),(1224,7748821399743546582623110837026876),(1225,140754200363237),(1226,3121493),(1227,1153027620096827559),(1228,77380144857964065150337196),(1229,125356405727284),(1230,125356539945014),(1231,119998505593084561080893444),(1232,1098981675453816996),(1233,9003029036947587162290),(1234,1040433780048076967),(1235,3547445),(1236,1612349146651181143),(1237,14021128836867009577020),(1238,851279847053607069),(1239,631407455448578960510103560256),(1240,180326685605958),(1241,19647258394216945212899348),(1242,864796144030826669),(1243,2531609),(1244,2924873),(1245,8855473082259450224692),(1246,1098977826827509908),(1247,1612349146651205719),(1248,571987392802848793),(1249,2695449),(1250,98966515687445),(1251,369333656914919432),(1252,92368640614409),(1253,2398324448454615703560),(1254,1720444882952634419),(1255,2793753),(1256,2810165),(1257,1265559329550417942),(1258,3210048751038095368212),(1259,26297162157928486757777430),(1260,73753035317191154129739940),(1261,9445881518350417797303),(1262,9003056068993060806820),(1263,1445673074249859080),(1264,463926292795129878),(1265,19647332181193240051105812),(1266,1396151622304055321),(1267,1540278906014556182),(1268,1445673074249875464),(1269,134702926586006),(1270,10330415389651463372805),(1271,117661570228391),(1272,62870636653085369849487502),(1273,1481701871268839432),(1274,104465887043719),(1275,4685981957011295182908),(1276,62870046267194771252543621),(1277,12619104324228105838612),(1278,1153058410181042345),(1279,963854442091814998),(1280,1711434936193818669),(1281,1724948482110406726),(1282,864795044384964763),(1283,96718234826099057001496593),(1284,13577312604387119996945),(1285,226504764604484),(1286,15053115179580162498626),(1287,136904768684213),(1288,134702926586022),(1289,4685981960860659859504),(1290,140754200363161),(1291,3210026235790281318420),(1292,9445818464106941358256),(1293,4685765758937125298184),(1294,117658684162199),(1295,1540300898461999129),(1296,15237506057473788264470),(1297,77378373754332164943773841),(1298,77380661164111952100982929),(1299,140754200461527),(1300,1477242804882251784),(1301,1837526927922487362),(1302,3137893),(1303,136905574195431),(1304,139650863194285),(1305,1044962122512515238),(1306,1121523316177813670),(1307,117657945956485),(1308,631419243840446821342454792354),(1309,633897844481704544924962390160),(1310,228703787843592),(1311,9187582021885594353716),(1312,136905573982401),(1313,136903627645109),(1314,549501283724656676),(1315,120411020517574),(1316,1117010917370028164),(1317,77076142303932107277467796),(1318,869298643609600157),(1319,9003074083391569952837),(1320,139653278580805),(1321,12544812896396155289620),(1322,1324087980348203017),(1323,33249260460539738727956502),(1324,9003038032051945513128),(1325,9445602257236074447005),(1326,24181099080591836279111688),(1327,576945348234292206312541716633),(1328,109413689344135),(1329,103366240018453),(1330,1144046262788087982),(1331,3984951637364395507720),(1332,9408965514403885097150),(1333,188570942341128),(1334,9445602261084633686176),(1335,1315079681447600149),(1336,9445818452011172618400),(1337,11363649248705133256724),(1338,73752444805181622010978437),(1339,140748226551889),(1340,8486358058452854882472),(1341,1607847196761096240),(1342,12617996332616565071891),(1343,77378373722804218773110941),(1344,3984951637365200814100),(1345,1153054010255188128),(1346,1153041915627364512),(1347,1711434936194211900),(1348,1071983720075149383),(1349,7969961814377993674887),(1350,13134568224771730079753),(1351,968374537145360519),(1352,100617259638807),(1353,972865490711134341),(1354,136904701681880),(1355,1153058409979633880),(1356,136905372786904),(1357,302086991478316147971671343129),(1358,1044962122310148135),(1359,1040435979809603759),(1360,77378373745326065200660625),(1361,1148524020133937318),(1362,103366240837765),(1363,968361891083763848),(1364,1080981565830127687),(1365,1044962122310688903),(1366,124807187701924),(1367,1477242804748034056),(1368,124806717800596),(1369,8560113501852780404871),(1370,9187523510829668032647),(1371,73752924623199418436657316),(1372,1153027620096704575),(1373,1153027618216861757),(1374,1040432131183132807),(1375,1144019871287713966),(1376,1031423832416747653),(1377,1153061709118161007),(1378,131403921899695),(1379,100617462079638),(1380,1612349146651205670),(1381,9371914347487110922366),(1382,1148536666665402518),(1383,117659959222405),(1384,1441187618913443865),(1385,15975173135897138167840),(1386,4685864843627962171424),(1387,1396163717603188789),(1388,9408663735841026490518),(1389,8892123365033083240584),(1390,1612345298226176038),(1391,572004986935320598),(1392,76775792421428668772040852),(1393,1148524020133961878),(1394,38387564200843730533793814),(1395,9408924975956904779938),(1396,136905573990593),(1397,136903694753973),(1398,73752813785104041485967507),(1399,38387453520385336395939878),(1400,869295345343258793),(1401,3911160158020826619970),(1402,12618689965575067328594),(1403,572019281861509156),(1404,77380661380303427791585442),(1405,93701196901639459355156502),(1406,131406002446470),(1407,210015244443710),(1408,1396163717603188774),(1409,9002835366219214913669),(1410,98966516015165),(1411,63777589254200074196631684),(1412,9408924972107942928520),(1413,824251101054427268),(1414,4685896380920115945494),(1415,6752319063033396625460),(1416,55315034747939072851026068),(1417,9408924972111030050985),(1418,9445881489758954578080),(1419,6493974569610130817105),(1420,1121499673456427141),(1421,1044928025571155977),(1422,98966516703367),(1423,3023129),(1424,1396149973036507155),(1425,1153058409979617496),(1426,229258174283844),(1427,153933775577107),(1428,1396161518378606614),(1429,13208620927740382339173),(1430,13208440776058035019846),(1431,981897982156210240),(1432,1148554810352263394),(1433,1783483730917580844),(1434,140754200363223),(1435,1396149973036711961),(1436,1441255788969910297),(1437,1603343596529664068),(1438,124806852034710),(1439,25502244924),(1440,1711437684973281340),(1441,1720444884831576111),(1442,1612345298225864751),(1443,77380661380308928101482672),(1444,1603340847884836932),(1445,1603340847750348851),(1446,8377576108336121331436580860477477),(1447,1603336997245001764),(1448,175926223003680),(1449,4685981957011295182901),(1450,195720251220036),(1451,1720444884026376251),(1452,8892375605650314944687),(1453,981902380337037398),(1454,1148548762098712766),(1455,19647332235236435579551764),(1456,9408924967160811716770),(1457,154486752968712),(1458,1860056473280430142),(1459,1153027620096835647),(1460,2941239),(1461,1445738495661514760),(1462,1616826354777866278),(1463,75564874335441879278264467),(1464,134153036538019),(1465,1878060425020194884),(1466,9445818439364976574609),(1467,134153372082339),(1468,19647332235249081641074710),(1469,70126220951332925597876358),(1470,1860056473280561214),(1471,1540287703248683030),(1472,69823657410009289765077124),(1473,999919528229519510),(1474,1144046262788169902),(1475,1396151622304153625),(1476,968373436022988947),(1477,11806208974138261053457),(1478,855784546461147305),(1479,1873515038850072596),(1480,1148538315999994054),(1481,75264413966151874183225470),(1482,9408961004756541432034),(1483,1711434935858372661),(1484,131407076188294),(1485,131407277514886),(1486,1261025489527685137),(1487,1153058410180829337),(1488,707149264204234888),(1489,100616454529047),(1490,9002857884217955819673),(1491,1724945734069534770),(1492,32039744273048357226725380),(1493,32039744273050009715490822),(1494,869295345343234198),(1495,140204444647640),(1496,227056332455986),(1497,114861087454132540591841333),(1498,7969961814378463568020),(1499,77380661420841873899577478),(1500,8486475169637499846793),(1501,1044961020786016365),(1502,73753035317191154062360708),(1503,140204444524697),(1504,1148554810553467073),(1505,140751448309855),(1506,8191327264458147291289),(1507,7969961813278951940243),(1508,5571380636553549897766),(1509,187473041481750),(1510,10330568524685056933913),(1511,1148554810352271576),(1512,1612350795918622799),(1513,8560329705974331129990),(1514,972865490711117959),(1515,1071984270166999111),(1516,73752887527039391577047172),(1517,68623971428222434581898354697601269804),(1518,73753367372096930460377261),(1519,1153058410181042407),(1520,756691059329900678),(1521,9187518998980817395862),(1522,1540287703718486038),(1523,3911101595831300014098),(1524,7010587004609248796804),(1525,1153058410180960485),(1526,33249260510085932839911446),(1527,77378373745327714468077713),(1528,1603343596663906372),(1529,1544791303614152742),(1530,38387896287284599861264464),(1531,463926292459585556),(1532,9408965514402811355326),(1533,1477242804748099601),(1534,1715941285204705342),(1535,73751596299995726747181233),(1536,188574767759422),(1537,226504764604424),(1538,1616862093402554430),(1539,1031423832416821381),(1540,1603340847884836900),(1541,12617964804669589348377),(1542,981897982155816976),(1543,26296571794562482562048004),(1544,9224493560170953719986),(1545,1387141674270367764),(1546,1657386790648406055),(1547,1121518367503032480),(1548,9187528000683587739782),(1549,136904097407129),(1550,3025572305851933671444),(1551,73753035326200002047811753),(1552,7969754636151019479173),(1553,1121530463808979159),(1554,1441187618577842208),(1555,9445854496202428293336),(1556,1144046262788145329),(1557,4685981938318121033781),(1558,999917878961823879),(1559,227054990180407),(1560,1396185707164639257),(1561,14094852773213029195801),(1562,314468810017979600957679714348),(1563,9445881521099398504670),(1564,972861642084851848),(1565,9408924972660920205478),(1566,140202431103130),(1567,180329101443140),(1568,972895731106242695),(1569,9445732883617715323025),(1570,972895731106570390),(1571,1121502420356219028),(1572,26297162157915840696205332),(1573,3210048751039504711705),(1574,36875853429412795251048468),(1575,846783026615504683238108340245),(1576,38387305833825161768788012),(1577,6235720156976914792593),(1578,188022327492615),(1579,1396185707164614678),(1580,19647332212729983992594454),(1581,1441187619047645232),(1582,1121499673456427156),(1583,140204444623077),(1584,108209708004949294739537943),(1585,1040457421293019305),(1586,14020074997302983925813),(1587,1121530463003541673),(1588,9445854496203099398360),(1589,981897982155882520),(1590,15237433991081979469849),(1591,1153043564357755037),(1592,2793783),(1593,999917328065290393),(1594,9445863475360914858144),(1595,1950094376940568624),(1596,105565801316527),(1597,6752269527285920596103),(1598,423386197889835061),(1599,3800484194429417340950),(1600,140204444647656),(1601,12752183459),(1602,1031423832416788613),(1603,140204444647577),(1604,1121523315305259177),(1605,14094316844858177626215),(1606,195719848542244),(1607,1261043631469543432),(1608,7969961829224420925593),(1609,1261055728781828104),(1610,8560113505701406646407),(1611,8892123361184792559752),(1612,65289927183388373549236359),(1613,1103512766160625830),(1614,1121524411662123108),(1615,1116979029519540358),(1616,1153058408234393753),(1617,1148554810553671849),(1618,15906414724),(1619,15906414729),(1620,30830043577577798159613956),(1621,140204444647639),(1622,262463237744553761983627837444),(1623,210015244501057),(1624,8781695141205171814550),(1625,19647332235247982129446937),(1626,1071983720276615337),(1627,6494015113553259995281),(1628,3911061060684800499718),(1629,1724914395572043808),(1630,1319590975911280644),(1631,7969754636150751019153),(1632,32038674285319895036256262),(1633,136904567357609),(1634,7969754636150751019143),(1635,614083548232077333611588821138),(1636,3468379729263694389268),(1637,3911061060682451566596),(1638,999917878961954963),(1639,1044931881915957381),(1640,1153039716067057817),(1641,1067448230181314708),(1642,71939646596761015184359593),(1643,77077839485464328715501702),(1644,423386198090915860),(1645,8560329705974398263431),(1646,19949194593124084025966596),(1647,7010587001310781128854),(1648,77078245444448234050519202),(1649,9445881521099398504638),(1650,1441221704109391897),(1651,11437373172956055117849),(1652,1540300897388216345),(1653,1148550411634647206),(1654,1121515618052923526),(1655,9445881521098123124919),(1656,117661570228361),(1657,3209967669201768456196),(1658,9408708771837098868896),(1659,58337644489923968843964578),(1660,604172774473611121171744719001),(1661,77380661164111952570761376),(1662,9003096601389706879145),(1663,8892375604548789969060),(1664,279808000481163905360227418156),(1665,1085493417432424617),(1666,119860593524904),(1667,9408708765239559323805),(1668,77378373722800370482413725),(1669,819754098428919829),(1670,59243416400319521383055493),(1671,1387176309222187044),(1672,56830784629254289111288441479549607940),(1673,1040457421158785193),(1674,1540278906819624967),(1675,134152566628500),(1676,1603338098971279396),(1677,1080962876816883733),(1678,98966516727829),(1679,1026919681288339477),(1680,1540278906819895303),(1681,7969754636150751002769),(1682,103369872894538735306817606),(1683,9408708771837098868893),(1684,32039412209136485448138796),(1685,1603343596529418276),(1686,963870937517940888),(1687,55314924049453634343288964),(1688,338959456470260192905067261507390773968918),(1689,32039412209136485582356524),(1690,1085469776657326242),(1691,32039412209136485582454828),(1692,1148524019194282141),(1693,140199946879030),(1694,10805780544),(1695,1031427681043259561),(1696,477901681430002254060400590996),(1697,9445881521098123239623),(1698,7969714102104837243027),(1699,119860593524892),(1700,9408650218444067176500),(1701,77075773193358563994927127),(1702,810731501649297431),(1703,815235105438089240),(1704,824258248953741447),(1705,6494015113553259978887),(1706,1040432130579153043),(1707,10805780496),(1708,869299743725289634),(1709,1040432131384615062),(1710,8892371083905859920022),(1711,1324114369768120326),(1712,1040435979809603753),(1713,8744211608381459824648),(1714,3911061062334940332038),(1715,1842008533156143110),(1716,123625209210898512877920262),(1717,14093884496544566591535),(1718,76775645023141753464930473),(1719,8195039380925048233420940357673013),(1720,8892199938872273272989),(1721,945882908765622169971961856047),(1722,13577375657532561162287),(1723,841831266273895720851660513286),(1724,3800452665383399751688),(1725,824251651481321574),(1726,70126110063690805182537894),(1727,4381451135646080215947555405594678),(1728,1315106070867517444),(1729,77378373722800370482389145),(1730,100616253898804),(1731,3800484190580791099414),(1732,75264155684703894810968198),(1733,628946084066479763372562038950),(1734,628948804592295754055556604070),(1735,228703116754952),(1736,614073574520278537725570875518),(1737,453140764507515908958293311575),(1738,616549454561955807378902540340),(1739,70126220951324678992216199),(1740,30409741678066344529303126465352990742),(1741,1121482629146919060),(1742,140204444524713),(1743,549700692034662854767596462132),(1744,453137137287272139860969447476),(1745,5172482445580949881309593787973768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f42e181f1147d 0x17f423b82e7175e 0x34743f680c105ae 0x12246d083270fde) (w 0x216a193c0c10906 0xe9401386cd1a32 0x3cc679871b1ab6 0x10f456f897701ce)) (q (w 0x3042e3844710a2 0x36960738ade9b43 0x39c6d3c43d15bd 0x17742da8ae11b53) (w 0x36866d080c106be 0x1c7435c896108ad 0x34c407b861a9b57 0x8940e281d70cc2))) (q (q (w 0xcec1988cdf05e2 0x2ea266fc7dd0656 0x1ae443c845701ee 0x32c66f88750e3a) (w 0x36a46cd8751018a 0xc9c0608d85087a 0x2ea66d087ed0fba 0x1dc266fc5050fc9)) (q (w 0x216a5d4cda11752 0x2f41cc4da19b0e 0x75c6d6c4bf0b62 0x2b6448889f505d6) (w 0x26f40da8789105a 0x364c3c385b512ae 0xd7c06082a9088e 0x19c28f8a54905b)))) (q (q (q (w 0x230c6c38d7904aa 0x233228fc7dd0fca 0x314065851f0a0a 0x39c6ca84650ea2) (w 0x36563f682d7087a 0x36546cd8d4d1b31 0x30421e859f0b46 0x3cc28f4d4d8fda)) (q (w 0x14143a880c50196 0x35345d78c8108ee 0x367c6ce87e31336 0x1fb406082d7087a) (w 0xc9c5d4882d0fde 0x20b43b880c11b0a 0xc9e0608d851752 0x7541118b6f0229))) (q (q (w 0x21d419582eb039e 0x1e7443c89630e42 0x16740d78bad01ce 0xc7c48082cb10e6) (w 0x1e1c28fc2a908a6 0x20b624480c1102e 0xcac4b187210bc5 0x171c07382eb10f2)) (q (w 0xc7c4d68ae1039e 0x178e15482cf0bba 0xaa44de8bad15c1 0x1dd467b82ea96df) (w 0x1c8415488750656 0x2dbc073887912c6 0x20b42da82cf0bc6 0x3046c282a90912))))) (q (q (q (q (w 0x182c684482d8bba 0x1dc43ed8ba98312 0x3046c2882d0fda 0x3046c88786905b) (w 0xc7c4d7881899ef 0x2bc65788316935f 0x16d416789af0eea 0x33de06082a919ee)) (q (w 0x33dc3b88d490fdd 0x3046c28327105a 0x18c1cf8d78864f 0x10f40c181370912) (w 0x356c42d844710a2 0x2b7a416c43d1b4a 0x20b43b38cf781e6 0x10f467b482d887a))) (q (q (w 0x20b406d87671a93 0x1b434a482d8f0e 0x35e63a28d4d873e 0x214469a828910d6) (w 0x24440d7856503f6 0xbbc175805106ae 0x37c3b3883503aa 0xaa46c880db01ae)) (q (w 0x20b6416886f0f72 0x1e1a6caca3701c1 0x2b7c363482d905a 0x39c082810906b2) (w 0x6d40e78ac705d6 0x2e946c28957135a 0x36662da82a901b6 0xbac12d8d530229)))) (q (q (q (w 0x354e15489ad039e 0xd74583839b1345 0x7545b780d701be 0xb5456382ef033a) (w 0xd7c15485dd1b52 0x364a4d1c82d0b6a 0xb246a94b079b0a 0x294448642c981ae)) (q (w 0x217428284f5096e 0x2984488885317ee 0x6bc08a89f503aa 0xb242b38d3f0346) (w 0x35c154843d08a6 0x2b6250ec453143a 0x26b43638567035e 0x2b1c177819d03aa))) (q (q (w 0x2c1c06b80df143a 0xc9c21e8d991346 0x8ea4d1c82d0552 0x268c2da82a906be) (w 0x239c6d64b07905a 0xbac473c1cf03ae 0xb3c0da8b0713ea 0x16d4154844712ae)) (q (w 0x37400e4b07905a 0x2cc6ca80b30212 0x2c1e4d18453160e 0x86410f835d1905) (w 0x2c1e2ee835f160e 0x139a6a9c60713f9 0x232e29f80bb1196 0x1dfc1d98d530f0a)))))) (q (q (q (q (q (w 0x36566b284509b27 0x139c36c88c701da 0x364a6ccc0f7090a 0xb54177832b038a) (w 0x16d41548b071ab6 0x2082583c9a3105a 0xb3c22388e70b6a 0x255c0da82a90b6a)) (q (w 0x14145fb885c9043 0x244448188530406 0x27d40ea805105ee 0xb3c4de81a31042) (w 0x10f46c2844712ae 0x1df2410c5b50552 0x28da473cd871b3a 0x2084059801d01ba))) (q (q (w 0x268c583832706be 0x3826c9c453105a 0x367e059800b0212 0xd7c19388211b26) (w 0x364e58389a3105a 0x239a6d6c35f1461 0x1dfc21e874901e6 0x36b606a88e79b5a)) (q (w 0x36b469780dd11cd 0x7146ad82f70446 0x2b1c177819d0476 0xaa41af85b505aa) (w 0x88c57686c691cf 0x34fc0d784bf007e 0x8ec47386a70ace 0x2b1c177819d03aa)))) (q (q (q (w 0x2c1c6c98d5b05aa 0xd7c41685b51346 0x122428f423b8552 0x120225fc7b91b22) (w 0x21e435b851f918e 0x754551886f0912 0x39c25f80d7106a 0x214443982a9087a)) (q (w 0x350225fc31f1a7e 0x6bc6ac482d8552 0x35c47b883491cf 0xc7c43984bf105a) (w 0x178a25fc2a9102e 0x361416789af0912 0x21e22f1c5b50552 0xcac416c4891802))) (q (q (w 0x23de07386c513ea 0x23dc6ac89f50229 0x159c50e81af08a6 0x35c06d84530592) (w 0x2ddc3cc42c981be 0x159c47386c491ef 0x2b1c17789ad03aa 0x37c47b82c905aa)) (q (w 0x12fc2da85e301ae 0xb2611d82a9064e 0x21e435b88c714a5 0x10f422388210912) (w 0x367c08a44bf81ce 0x114c25f89090166 0x35645c644bf8f0e 0xaa462e89bd062e))))) (q (q (q (q (w 0xaa457845e38b6a 0x2084353801c9043 0x12fc2f180b31b3e 0x4bc2df44bf8f0e) (w 0x320c5b880e106ee 0x6400787991a2e 0x3863c385b5097e 0x20845d681af0acd)) (q (w 0x384177819d0eea 0xaa411d82c90f0e 0x36744cd40e1864e 0x21e435b88c708a2) (w 0x120c173412f887a 0x1fbc07387ed025e 0x8ee07083271b52 0xa2c164ccf10405))) (q (q (w 0x9a4532841d0446 0xbc42828897119a 0xb9e17782af0b5a 0x10f434684891b55) (w 0x1e4411d85dd05ce 0xdde22980e10fda 0x230a25fca030d19 0x17f43f185f10a7a)) (q (w 0x10f409784831b3a 0x321c3a8412f8fda 0x1fbc3f6812f01e6 0x225c2f585bc825f) (w 0xddc3f7812f0a0a 0xbbc1788a3f0b52 0x3843f6832705ae 0x1ea4491412f8476)))) (q (q (q (w 0x1fb42d9823b8fc6 0x10f469843778fca 0x178e0eb81c50fda 0x26ec3a88d9907d9) (w 0x17046a984770fd6 0x10f44b0823b0a16 0x7143f687dd064e 0x178c2e381d70fca)) (q (w 0x714193837701c2 0xdde070812f03ae 0x1f943f68d9d0475 0x7140eb83770fde) (w 0x4be0708327025e 0x2ea211dc6ab1659 0x4bc3b887db0f22 0x16f2070c0e10fda))) (q (q (w 0x22dc543412f8a0a 0x1d144358839064f 0x36821bbc27f0502 0x359a2f1c1c503a6) (w 0x28344b184511a42 0x10f433a867b118e 0x1e662ac84f28d57 0x304031843508a1)) (q (w 0x200a3d4c2cb0402 0x230e07088b7916a 0x239e21784330ef1 0x1aec0fd8697187d) (w 0x361c5bf81a3038a 0x140c42d83b313c2 0x18042ae82811332 0x23de1cf84c1087a))))))) (q (q (q (q (q (q (w 0x248e41c80790e89 0x1c440d186f103f6 0xdde5438377148a 0x734203865907b5) (w 0x116c43c8d2116fe 0x1b2c33e888905ca 0x164c2c784c50daa 0xdda4d1c39f087a)) (q (w 0x21ac29489a30bc6 0x26b4191824711ee 0xdde3dc843d060e 0x30dc0f3846509ed) (w 0x155428189891332 0x13043dc860111ee 0x39c0d189e110b6 0x15d417e88f283cf))) (q (q (w 0x91c13882231312 0x11940e68b0088cb 0x101c1ed84830cb2 0x56c22d88791a42) (w 0x1b3433e88890dda 0x14a469586d50d96 0x6bc4f081e710d6 0xcd41bb82cb0346)) (q (w 0x10f408b80db0306 0x114c3dc8803000a 0x3841cf80e710de 0x230c4378d27102e) (w 0x52411141e78f72 0x16840d7861f11ee 0xddc5d2886b0596 0x40419a82ad0d2a)))) (q (q (q (w 0x1c403c88350e8a 0x60c09b806300ee 0x1ee4693881701b6 0x32c6884377873e) (w 0x231c446888908a2 0x229464986390c6e 0x3e41cf843d00da 0x10dc25a446582f2)) (q (w 0x187e0c386010bc7 0x26b44c582471345 0x273c44c48a5860e 0x31b2479c43d08a2) (w 0x19f447bc8891a22 0x68c69586d50d96 0x23cc06080cb0596 0x187c4358529114a))) (q (q (w 0xcd40bc84650e8a 0xddc3b3847901f2 0x205c21e8453073e 0xdde3dc886f1a4e) (w 0x1a04065888d11ed 0x10f4452cad116be 0x23de0bc833501f2 0xdbc6498b1b1601)) (q (w 0x1afc34086370cfa 0xcd407c887918da 0x79c1bb49a382f2 0x230c0708803000a) (w 0xdde5f98c0a83cf 0x1af20f3c1e70f0d 0x269442d83350766 0xc8c14081fd038a))))) (q (q (q (q (w 0x230e3dc89ad0636 0x8140fe80531069 0xb2c4398d3501ae 0x1ee428488c30cba) (w 0x19d4172465d836e 0x2dfc57981cd0d42 0xd3a461cd2108b6 0x258c35087210176)) (q (w 0x171c32a88c30d6e 0x21e44a188dc9187 0xcdc461869f090a 0x74c51c48c3887a) (w 0x22cc5bf83ad10b6 0x7ea4d7c7b9087a 0x6dc3a2873b04fe 0x5ec503473b90a2))) (q (q (w 0xcd417281c50e76 0x26bc35f868b0cfa 0xa7412388c310de 0xc1c4d6831b0646) (w 0x36c16582d11562 0x21440db85b70f72 0x22d4437473b8f0e 0xcd40bc88a49187)) (q (w 0x1d9c002843d060e 0x258c1e548a59006 0x19ec463863f135f 0xa745c389cf8cea) (w 0x229416582cd0182 0x1974435873b0ece 0x200c002843d0f0e 0x40442881b70b6e)))) (q (q (q (w 0x79e0f380e11006 0x197620583af1805 0x1cee3dc8d271185 0x1e1a452c06d0e89) (w 0x205c07088030e76 0x2f5408d41e783ce 0x36c0c18d9b05a2 0x1dcc08dc4770b6a)) (q (w 0x7dc2e0473b88a6 0x16d40c180db0282 0x1cec3b98a0388ee 0xe7c34a86c88e77) (w 0x1b141f58c0d0a1a 0x1e41f283df141e 0x2f5418f82ad00c6 0x345c16582d10282))) (q (q (w 0x16d40c180db1842 0x181c2e14a0d88ee 0x22d43c44a1d8a1a 0x28342da8c871473) (w 0x28345018a38941b 0x16d40708c870e76 0x15845ca473b83ce 0x30bc3654a038a0a)) (q (w 0x1c43634a0d898a 0x1fe40db811a9473 0x1dac363411b88a6 0x2f5461088b510a6) (w 0x16d423b8c870306 0x79c070811b01b6 0x22b405d411b8e76 0x214a51fc7090ed7)))))) (q (q (q (q (q (w 0x32942684aed916a 0x2bb4285892c95e3 0x46c3b985b5190e 0x46e07081e70e76) (w 0x1cee06d89ad0595 0x20041d9823b08a1 0x8ee21e87fb133a 0x15c664e85711091)) (q (w 0x1a641ea802101a1 0x132407e81030da6 0x12e41d98bf713c2 0x2ea068c39f087a) (w 0x200216ccac905b2 0xecc3fd87f107d2 0x1f1c38a4aed8ff6 0x171c543833701f2))) (q (q (w 0x1f1e42c880f0ebe 0x2a6e3b285c71535 0x2cb436c85c70d41 0x2aa254dc4b91536) (w 0x1f1c25c8a9b0f26 0xb2c1688307053a 0x2d2c16f479388a6 0x24c35786ab0da2)) (q (w 0x14a419b80f908a2 0x2164407875f073e 0x2cb43b247c7887a 0x1aa4444891b1816) (w 0x10f41cf83b308a2 0x2bb43c980c10f8e 0x1421e86070c16 0xc7c57647938b6a)))) (q (q (q (w 0x1f1e16588b50ee6 0x1f1c06088b50475 0x3843c989710a1a 0x1fe211dc11b03ce) (w 0x38411d8793916a 0x74c13f81fc8477 0x36340ec86fa8f8f 0xb2c556887301ae)) (q (w 0x1cc43b987c7135a 0x20043a987f11a9a 0x182c51785dd0f2a 0x2a6e2da85050b7a) (w 0x3e404986ab05bd 0x2bb640a8765066e 0x81c19b81cd05c9 0x359c0d48c0f0eaa))) (q (q (w 0x11443288659004e 0x102c3568d2107b6 0x1c24387867d1112 0x171c57b8a870e2a) (w 0xe7c576839f087a 0xb2c1688307053a 0x71410042078b6a 0x4a417180630ca3)) (q (w 0x20543b2833701f2 0xf52579c6410cfa 0x1784011853d17ae 0x8b425b8c510352) (w 0x1a7c54384c50c9a 0xe7c2e385291a56 0x1b443898af30816 0x1abc48b88ad0d2e))))) (q (q (q (q (w 0xe7c22886b30d52 0x46c0708005087a 0x81c06081e70a0a 0x46c07080051536) (w 0x16f43058a2f09b6 0x79c11d85b50a0a 0x273c22786aa840f 0x3e4168829d05be)) (q (w 0x26b412f84f68d57 0x15c416681fd00aa 0xb8c42b829d038a 0x3044e7877d05be) (w 0x3e419b80930d56 0x1fe43d3875d101a 0x14142de860b040e 0x384002823b09b6))) (q (q (w 0x81e08d81e70b6a 0x245c5bf811f08a1 0x299c36586d31112 0x1fec25c83b3098a) (w 0x3204651850512f6 0x10f44ce88050ea6 0x217407c847a823f 0x10f43b48a5110da)) (q (w 0x1d7c47b880e8477 0x23dc3b2425f860e 0x14a45064571902a 0x97c25c83b30ae2) (w 0x97e1cf82cb060e 0x49c2cb836305bd 0x14a407c84c51356 0xd8e42c875f101e)))) (q (q (q (w 0x131460585290ec9 0x1c4c1b184b90766 0x19f432088890da2 0x1acc35486af122e) (w 0x10f412f80c108a2 0xdd45fc425f873e 0xb4467a85a90942 0x16d45d78d170596)) (q (w 0x494036873c86c7 0x33d407c8175031e 0x22ca1bac7ab0ebe 0x22241ba85718766) (w 0x114435986a90c82 0x97c21e83630182 0x8ec2da8d53073e 0x16d408f8d53000a))) (q (q (w 0x1ef44d687888477 0x114463882e084bf 0x1ea4060829d038a 0x1f1c12f82cb059a) (w 0x206407c8d4d0e8e 0x182c3b48a5110da 0x8ec28285bd1902 0x16d46a9843d023e)) (q (w 0x97e59c82ca8477 0x3041b1c17913a9 0x1df469388c904be 0x2dfc1d986bf0d16) (w 0x1d7464080f9193a 0x8ec3fc87a710a6 0x16d4070843d040e 0x160a103c11b03ce)))))))) (q (q (q (q (q (q (q (w 0xecc4df83d10a7a 0x359c07b8d148477 0x102c48b83db08a2 0x133436586d31112) (w 0x1d4c08f897b1002 0x47e1cf8005087a 0xf6a068c0d10ebd 0x102c48b8d211ad2)) (q (w 0x34ac36586d31112 0x34407c89e110b2 0x35d212fc39f087a 0x22b437683759686) (w 0x1b2c3668bdb186a 0x34ac19b830b0626 0x1d943aa852915ee 0x160e2e3839f087a))) (q (q (w 0x1a7c4448d210c2d 0x24c26484850d96 0x10f440a8aed0b2e 0x160c06580c5073e) (w 0x1ea66b383da8d57 0x1b2c444840b1a42 0xe7c21e86ab1a56 0x34ac57645838b06)) (q (w 0x243435785970da2 0x16f4305858308a2 0x1421e825f0a0a 0x46c0f385b501c2) (w 0x359c515425f873e 0x348460584510b07 0x1b2c3698889122e 0x3e44f088591a56)))) (q (q (q (w 0x3461cf843d01a2 0x19f444480cb0fa1 0x1b5436588f3090e 0x206469581791346) (w 0x3204305876910da 0x97c06885050b7a 0x16d40708005087a 0x47c1cf811b03ce)) (q (w 0x46c0f385b501c2 0x226a068c2070346 0x32a208fcb7f1286 0x34842f0806b0a8e) (w 0x190444488ad0252 0x97e07c86b30d52 0x1af43b181c9129d 0xecc065833501f2))) (q (q (w 0x2dfc35f867d0d16 0x20341b1843d01f2 0x32741d9877d1a4e 0x213c45a88531902) (w 0x354c06887f90eba 0x79c2da80e1000a 0x346103819b0236 0xb7c171859304bd)) (q (w 0x19f407c83371642 0x329c26842078d66 0x12f460f812f0afe 0x97e0db850b0b6a) (w 0x90c1fb8d530a71 0x2ac416584d509a2 0xd8e0db850b0b6a 0x1354268803d1949))))) (q (q (q (q (w 0x1b7438f80ba807b 0x14fc3aa89a9066e 0x1d4c3b4875f0eca 0x359402186fc8aff) (w 0x114460380d7090a 0x1dfc04989cf1642 0x203c07c8337040e 0x10f43fd885d10b2)) (q (w 0x3592103c0c1000a 0x258c02184510f6e 0x1b6436f86fb118e 0x26a42428c0701ae) (w 0x171c29f83ed0ee6 0x1421e88051002 0x18c09446ab8182 0x1b7427281c50402))) (q (q (w 0x302c35f86bb0c82 0x81c1d986ab01f2 0x3040db843d0afe 0x12dc6a989710c16) (w 0x36741b1803d0b5a 0x97c0db850b0b6a 0x46c0f380e101a2 0xaac0d7822281a3)) (q (w 0x26b408dc2cf0596 0x5040c5872e83cf 0xd8403180c10856 0x258425c8a671502) (w 0x266c3f1843d0fca 0x1fba103c7ed08ee 0x170c2fe825f916a 0x1fac29482070a0a)))) (q (q (q (w 0x1f8c3f68477143a 0x34407087d90ea2 0x1fac23d87e4840f 0x70a1b1c50d0a0a) (w 0x11ee1198d890016 0x1f944b08a6b16fd 0x38412f87d88aff 0x68c32846ab81a2)) (q (w 0x194621e89e11b0e 0x2aa290c5210ded 0x15cc136842500b2 0x14a40e285210aea) (w 0x80423d82028d7b 0x61c35e447b8b3e 0x1f646a687710e5e 0x2aba35ec0d101c2))) (q (q (w 0x1cbc377806d128e 0x1f1e13682910aea 0x296c0d189c50d61 0x1af43ed87c7040a) (w 0x1fac29e852908f6 0x2cc45018b950f2e 0x1e4422986510fca 0x1f6410380f906c6)) (q (w 0x10f43f1899b01c2 0x1fb435585fd0b3e 0x120c4d1465181a2 0x15cc0c384250962) (w 0x353429087710e5e 0x3843ec80f906c6 0x3443f685fd087a 0x296c3b845218a52)))))) (q (q (q (q (q (w 0x7140f685210fb6 0x2aac3f5853d1b12 0x15fc5988a03172a 0x1aac2fe865100c6) (w 0xd8c3c884530b3e 0x3843ec820701f2 0x10f43f687e31336 0x320412f41ed81a2)) (q (w 0x81c07c836303da 0x1f8c4cd80e10fb2 0x7b621e80d10fda 0x1fb40f68d9d04bd) (w 0x34607080d10fb2 0x8e22880230869 0x11e430f84650e89 0x1d9c3c3886f08a6))) (q (q (w 0x7b65358c0a81c3 0x16ea103cb630255 0xea44a8425f8bfa 0x10d623b8a1c86c7) (w 0x3422232c47715d5 0x30ec42d45218312 0x302c5bf81c5075a 0x18dc19a8889111e)) (q (w 0x1d140be806d0256 0x11e4428861f0a12 0x1421e845301c2 0x1d9c3c380f905ae) (w 0x12543bc40e190de 0x3674424457f891e 0x1d0416f465190ba 0x1afc35d867d0dba)))) (q (q (q (w 0x231c3c546ab96fe 0x10f45bf89e10d6e 0x132235ec4b9073e 0x1b3435084510572) (w 0xb45fb44c9918e 0x7ec3a0c3db0346 0x12c0318405038a 0x1b641ea83d115ba)) (q (w 0x12e435e84c90d26 0x160442d839f0766 0x20cc068843d0a06 0x7143a082008b03) (w 0x2b740258063080a 0x1a4c36c83d507a2 0x12e435e83b30992 0x13261cf80d1087a))) (q (q (w 0x1d063008da710dd 0x225c20e8d350591 0x75c4138d5d055e 0xb40d386268593) (w 0x189e34f83db0c2e 0xebc46e894312f9 0x40c313878b890a 0x39c164880301fa)) (q (w 0xe7c264885b0e82 0x1ee4419843d08a6 0x180443785c70b02 0x1c6c346458181a2) (w 0x16062c088508e83 0x1cdc3e3c33b1ae5 0x269c1628a73034e 0x2484341871b0d66))))) (q (q (q (q (w 0x31c66547d188a2 0x116c2288401076a 0x1c4444486ad0de2 0x2a1c0d387090e1e) (w 0x10f4294839f148a 0x116c20088a690af 0x1b2c36688890dda 0x2a0426280c7019e)) (q (w 0x10f41cf88570b1e 0x245c4fd48578a52 0x199c33788890c7e 0x20cc42b488f857e) (w 0x314a453c0d10622 0x20e422887450182 0x1ab421e8183073e 0x23ce38886f10e1e))) (q (q (w 0x23cc47bc0f30ecd 0x248c09b48f381ce 0x2a0436680c10dda 0x10f40c1839f098a) (w 0x2e5c2c788f70a52 0x1e1c45380e711e6 0x229e435852901a2 0x26c2479c31110ad)) (q (w 0x1b4c21383af0d32 0x10f41cf84c50c4e 0x5e409346278a52 0x248e38a864111ef) (w 0x248c5cb8593111d 0x223e06880cd0622 0x9c41ed85490ae9 0x69c0d287370a4a)))) (q (q (q (w 0x1c4433889a70de2 0x197a292c0f70e2a 0x1604453454984e2 0x36946cd458190a2) (w 0x19c621e80c10f0a 0x19c44bb851f0e35 0x215a28fc86d087a 0x25dc3c48d9b01ce)) (q (w 0x1c24456811d032e 0x19c60688311150e 0x115a4a1c2711ae9 0x1cdc61a88f50776) (w 0xeee15f82a11286 0x1ab433880c10901 0x10f428f8a870e1e 0x2a0228fc0d10622))) (q (q (w 0x24c41cf813b0182 0x40c31346719842 0x60c33888f301fa 0x171c43685290f12) (w 0x11dc0cb851f0b1e 0x147e068843d023a 0x189e07b80670251 0xe7c29187d10c72)) (q (w 0x1d94338c5c7087a 0xadc68d882f10da 0x34418886070bfa 0x33434687688fa3) (w 0xc445438709115a 0x149449148f381a2 0x29cc1d283bb0ed2 0x1bc423f88f308a2))))))) (q (q (q (q (q (q (w 0x1c444d388890d5a 0x2a1c38a87090e1e 0x3442948311087a 0x3345288a80874b) (w 0xe942c785c70ed2 0x10f428f87d10a52 0xeee06886070bfa 0xcdc44288c519cd)) (q (w 0x11fe43687651002 0x1602292cb5301a1 0x75c17343bb8776 0x23ce1d98b2c8fa3) (w 0x248e24283b917d9 0x366c5ea81050d85 0x1df423b81831842 0x24c615b80c11a3e))) (q (q (w 0x1ae42288bab08ad 0x3fc38d871d118e 0x25dc56f848901f6 0x253e21e85c7103e) (w 0x121444a8379172d 0xfb435b833b0662 0x47e2e38b7f023e 0xcc64298931129d)) (q (w 0x2e5a19dc0d10bfa 0xcec3c9494f8ade 0x339a19dc5fd10a6 0xcea4b0c0f9139e) (w 0x2bd219dc5810776 0x39c38e82c90d72 0x114c56f84890d1a 0xb26284843d0f72)))) (q (q (q (w 0xca45cb839d1775 0x269c0f78311112a 0x33418886bf0d6e 0x1774164860e83df) (w 0x295a164c33b06be 0x109c2b68d77008a 0x2e5c22783d107aa 0x1adc44a88c70766)) (q (w 0x10f45bf86bb0d2e 0x23411a81608777 0x14f40e28ce103f6 0x17142c789a909ca) (w 0x150c699456d8766 0x9dc24d836d0a82 0x104042874502f6 0xeec2288041873a))) (q (q (w 0x331c24f856d1402 0x1bc43c3818301b2 0x1a2c46388950dba 0x6e435f86b70d76) (w 0x1e740828b7f00ee 0x1ee4419843d01ce 0x180443580d10622 0x1cd441a454390b6)) (q (w 0x4dc63d807703e2 0x5541f083a88adb 0x168c2d6815d09ae 0xbbc11c8235046e) (w 0x34c41a81d503f6 0x55606c81b3042a 0x4d6253856d026a 0x4d40c18d45198d))))) (q (q (q (q (w 0x13fc2a1803f0f0e 0x1dc41241358f72 0x57609a879d0a86 0x1a6a0aac155026d) (w 0xbb41eb832b15a6 0xac40bd82770856 0x1dc03c88350e8a 0x60c0aa823780c6)) (q (w 0x135e18883b30f0e 0x318c3f983ad046d 0x6cc55984d710b6 0x1ee409a815d007e) (w 0x180443580d10622 0x5762af83c4826b 0x2d7c243832f1a6d 0x14ac26bc17919b2))) (q (q (w 0x3341888833111e 0x135a2a1c0e701a2 0xfc112883301e6 0x4d43b380cd0a86) (w 0xb24437860110d6 0x34418887b90676 0x10f467b886e826b 0xb2645482be844b)) (q (w 0x258c34f8b7f069d 0x19d433d84850d42 0xa7c21e82df161a 0x13621a7c3370b8e) (w 0x24144b1868118aa 0x31c33a867b111a 0x10f450b87b1066a 0x269c26c44d7853e)))) (q (q (q (w 0x35946bb44d98d16 0x3f43c584d90d66 0x10f419b834f0206 0x135a2a1c29f0622) (w 0x200c18888330982 0x245c1e5456d81a2 0x199c33788890c7e 0x15b22c0c8850797)) (q (w 0x362209ac33b026a 0x12f4328456d83ae 0x7bc0d18b7f09a2 0xf2c29385d3058a) (w 0x142c260843d111e 0x34406683110b66 0x170423b876903df 0x1a6e07385b30a16))) (q (q (w 0x1a6a412c4771529 0x26545cb469b9b52 0x13441ce852708a2 0x12241f6488f89aa) (w 0x1d343e8875f12ef 0x33dc2e384530eca 0x3cc0f7497b887a 0x170423b897b0ed2)) (q (w 0x16cc28586070bfa 0x34c06c8d7e83df 0x150c3b98d9b0306 0x13040688477000a) (w 0x68c25e888e92f7 0xf2c08f82c50ff6 0x171c0028311087a 0xca40358d8e823f)))))) (q (q (q (q (q (w 0x121434f8d650c2e 0x171c18883b307da 0x102c48b8d9492fb 0x68c16286670cde) (w 0x25f43fd84bd111e 0x342c08f80ed01ee 0xadc21e85430ea6 0x1406883110982)) (q (w 0x12a435140ed8b8e 0xad408184d9005a 0x31c685829f066e 0x1418882b7087a) (w 0x1a0c4c8402d8b8e 0x136448287150e46 0xcdc08180fd057e 0x3de2e38311053e))) (q (q (w 0x142c4bd80ed08fd 0x3b606883110b66 0x3640698a39027d 0x3f623b8d9b0306) (w 0x47e06680f90b01 0x20143c480fd0ed2 0xc4434d81ef01da 0x181c2fe833b01a2)) (q (w 0x2b7442d40ed826a 0x176a07ec1c503ae 0x225435082bd0986 0x17ac44b4135920a) (w 0x7be0eb882705e2 0xe5a19dcc051591 0x14140f7447f94c2 0xecc21e84be8953)))) (q (q (q (w 0x13662cb82be8987 0x163c1ea804509c9 0x1aec1dd86970dba 0xecc21e8c5501fe) (w 0x115c44583d0808b 0x18741ed8487084e 0xecc21e844f008a 0x792022c0cf018e)) (q (w 0x796102820104b2 0x31f22a1c1c505c1 0x151447a4581866a 0x2344204834b0d37) (w 0x22543908a0115fe 0x122443c86b712c6 0x4740cb80e70813 0x143c26446a38b8e))) (q (q (w 0x1c6a287c85110b6 0x20d457f8c7b164a 0x209c17882b10656 0x21441cf850f03ae) (w 0xf8c08e8197087a 0x35b2287c5c70f0e 0xfb442d81d70326 0x171c351850f0912)) (q (w 0x18140c6886b10de 0x64e06888170c1a 0x1cac69e8c210ee9 0x25da287c60b08ee) (w 0x206440786a38b8e 0x17f4303881517c6 0x64c287860b08ee 0x200c30288c28327))))) (q (q (q (q (w 0x2062287c193102e 0x182c2fe87f1116a 0x64e076850f0326 0x1022287c4ff0fe5) (w 0x314467344098b8e 0x1acc354867d0816 0xe7c42b8451062a 0x1022205c0cd087a)) (q (w 0xa4011472b81e6 0x8e311864b035a 0x1814435872b10dd 0x20cc40b87670c1a) (w 0x201c395402981a2 0x181c40a87551032 0x344014860b0bfa 0x21b2014c19301da))) (q (q (w 0x163c32d40ed916a 0x64e1f683b310e2 0xdee474837b1279 0x115c1d78be71aed) (w 0x1c6c38e88c70d72 0x1a3424480fb01fe 0x344419843d15be 0xb7c09a86748cb7)) (q (w 0x171c188843d069e 0x131209ac337053e 0xe7c35e834f8ba6 0x2dfc35b86cd0972) (w 0x262456146bd887a 0x73c174828b09ce 0x6e41008205038a 0x1b7435e88510a12)))) (q (q (q (w 0x216c1d98b7f0d76 0x39c3dc843d1612 0x114412980409117 0x1a2c46388950de2) (w 0x2dfc35f86b70d76 0xc44419843d0776 0x23444f40418f0e 0x17c4488848f011b)) (q (w 0x14f44d443bb8be6 0x1042e2858f0776 0x1aec0c180d90dba 0x143c42d8b7f0f0e) (w 0x21ac45388510372 0x1ee4068843d1116 0x1e7403b810501ce 0x1d9c32d886f0052))) (q (q (w 0x2fdc4284041902e 0x7ec28483bb8346 0x34c41a81d5192a 0x60c1f181370182) (w 0x10f4584885b0f0e 0xf8e3dc803f0516 0x3f61cf86d701f9 0x340c2c684310751)) (q (w 0xecc07e88510a66 0x209c177885b03e2 0x1dc03888350562 0xfc14583e300c6) (w 0x60c0aa40fd8f72 0x209c42d41558f0e 0x20d411b82b10766 0x21440aa807700e2))))))))) (q (q (q (q (q (q (q (q (w 0xfc0688311114e 0x21bc07e886b0f72 0x10401488170cb6 0x31546bb403f8ece) (w 0x121c4638963189e 0x22ac63e86750cf6 0xc4421e8a17066a 0x205c41980d10083)) (q (w 0x10201fc03f1006 0x185c59940fd9066 0x2dfc589885a82ab 0x18dc291888910a2) (w 0x1d140be81270c72 0xc4421e87870c3e 0x4742298479019a 0x474070880301e6))) (q (q (w 0x38611285dd01a2 0x23d415f84871151 0xce413a89051112 0x26cc31c8637065e) (w 0x3cc0bc812716be 0x20cc070886b044b 0x205c01f80cd0622 0x148445b403f81a2)) (q (w 0x1e1a070c7b90f0e 0x38443782379a0e 0xfc3b387b9031a 0x5dc3a240e18052) (w 0x12d421b87bb07c7 0x3cc24487870312 0x114c23c80cd10de 0x1ee411b450f823a)))) (q (q (q (w 0x8dc0c48786846f 0xa4068850f046f 0x21ba287c0e1007e 0x8dc07988330812) (w 0x344070803f10d6 0x277c1b5403f8a1e 0x13243e8875e81c3 0x1d543ae8adf01ce)) (q (w 0x171c21e8453032e 0x3cc2448bca846f 0x33421e8d4914a6 0x8de06882370813) (w 0x3cc0bc8329171d 0x206452880cd0622 0x16cc69682370ed2 0x34422989fd0b46))) (q (q (w 0xfc21a850d0052 0x1d540808134846f 0x2022287c0050ea6 0x143c6a487f101f2) (w 0x3341888a168a1f 0x1da440c88050a43 0x10d406882370a1e 0x1b644d44237807e)) (q (w 0x1324366834e8a1f 0x1d7c1cf84b90f1e 0x27f42d988e10eba 0x10d42868029087a) (w 0xd3e11b8197007e 0x334291863911ed 0x22845bf44c98622 0x10f4264865102f2))))) (q (q (q (q (w 0x132606880f3019a 0x3cc40686bd101d 0x27f42d988e10992 0x8dc2ee802901a2) (w 0x2a0211bc34f007e 0x8ee25c823b0a4e 0xe921a7c50b1325 0x147c3b287690b8e)) (q (w 0x170a198c0d10662 0x141440745c58a0a 0x11dc24485c307da 0x20643aa88150b8e) (w 0xfc1a782370662 0x168c09743318052 0x114073875f104e 0x65c014876510ae))) (q (q (w 0x187e0688311007e 0x41403b86bd0df9 0x194609d814101ce 0x60c3c280450efd) (w 0x21fc06880c10ca2 0x321c2e185a30a0a 0x304498861f08ee 0xfc068834f032e)) (q (w 0x12e43c740458052 0x1b443898bb310b2 0x114435788c7122e 0x1b0a30fc43d073e) (w 0x194609f81c10212 0x7c4361810505dd 0x60c610865100e2 0x168c1a7861f0efa)))) (q (q (q (w 0x11dc2e18505190e 0x196e0f882ee8ca3 0x165c36887131699 0x2a0435486af122e) (w 0x14a41cf84510d62 0x19443b2875d0d63 0xc441a7843d008a 0x116014803f01a2)) (q (w 0x203c25c8b730f1d 0x321c29485c30a0a 0x2054406897908ee 0xd3c19880450eaa) (w 0x8dc01f8029087a 0x1fe415a8c9c808b 0x142c28f884f10a6 0xa406884770b86))) (q (q (w 0x14940164331807e 0x1d943b48753026a 0xcc2016c19701a2 0x149407b4331832e) (w 0x1da43a9802d026a 0x65c06883310eca 0x1af40738d9a805b 0x3de06088590f0a)) (q (w 0x4ec03186951aad 0x3dc42b80e7027a 0x30423b8311073e 0x3dc26b87f881ef) (w 0x1fe207bc0d10622 0x141407b861f142e 0x11dc6438bbf0b86 0x344188803f0052)))))) (q (q (q (q (q (w 0x3440cb804081ef 0x65c01680f70ea6 0x203c08086bc805b 0x11dc2e185051192) (w 0x11401687550fe2 0x8dc01f802901a2 0x22cc4b287b0805b 0x21b4338884e8083)) (q (w 0x11618880cd105e 0xe7c1d2858f1501 0x214a07bc43d0a52 0x47402280f70812) (w 0x1322022c0d1019a 0x33c446640f78bba 0x4bc3cb87f30b3e 0x24340d180f70a0a))) (q (q (w 0x213c1cf8c1d0b2e 0xd3c066843d08a6 0x3441888029007e 0x2a042cb8c1c81ef) (w 0x89209ac529073e 0x11407b8135103e 0xd3c0668237087a 0xb41888029007e)) (q (w 0x2aac23d404581a2 0x4bc2cf81d70ada 0x12e440780f78a0a 0x20344bc85291502) (w 0x114c1a78045102a 0xfc01482b7087a 0x34401680cd046e 0x47c1128800808b)))) (q (q (q (w 0x3441888005019a 0xb8454e8c0a826b 0x12dc282867d1112 0x2a0440786b30d52) (w 0x10f41cf86bd14a6 0x130407c829f019a 0x339c0b38878827b 0x14a409e4225979a)) (q (w 0x4d43f88815007e 0x3440228237005a 0xb841288022827b 0xc3418a88ed19ce) (w 0x4f408f83cb139e 0x4d43f8829f01f2 0x33411b843d008a 0x3da011c0d1005a))) (q (q (w 0xcd4449402d869e 0x2ea43bf404582f2 0x168c32d40f78f56 0x11dc0c685bf027e) (w 0x2ea43a4413582a6 0x1af407381350e9a 0x3de01680f6826b 0x4d615b8453026a)) (q (w 0x22d442e8d070efd 0x1d7c3d587fb031a 0x34e43a4413d826a 0x1d4c45a8769046f) (w 0xcc628281530e9a 0x33ea1d2c2691331 0xcc21e5c183149a 0x271a09ec13d026a))))) (q (q (q (q (w 0x311c09f80c100c6 0x10f44aa8477031a 0x39c1d9839f026a 0xa4068813d0d7a) (w 0x201209ac03f0046 0xe2209ec7fb11c2 0xe1a198c181149a 0xf2e1e5835504fa)) (q (w 0x296c1c382110749 0x167c46c43a58312 0x3e409783ad05c2 0x1dcc3bf8d25053e) (w 0x2224359867d023a 0x6740fe44098d52 0x3dc204447b8336 0x10f41cf8451056e))) (q (q (w 0x8ec229850d019a 0x1434149847b074a 0x1a5c354891b0982 0x10f41cf84510d5e) (w 0x102c42e423b819a 0x1dfc3fd8d3901f2 0x21643d5882301ee 0x4d411d82b708a6)) (q (w 0x141406880290046 0x3cc35e43a5807e 0x114c15b80f68817 0x339c395880081ef) (w 0x1418c83830656 0x132666781c28633 0xe1c10882610e96 0x62418c88e914b6)))) (q (q (q (w 0x19f421e8409056e 0x3e411243198d66 0x222435986410cfa 0x34ec40242258d52) (w 0x33421e8451044a 0x36243d5422581a2 0xc6400a819d0342 0x102c1d280f7044a)) (q (w 0x114c1cf84510476 0x8c1af8029087a 0x4d406684c1007e 0x10b42b440f781a2) (w 0x4d62c2858d158a 0x1d4a112c1751381 0x2ea43be423b916a 0xe961a783198f4e))) (q (q (w 0x1d72204c50b0f25 0x54c11d440b82a6 0x8c07b83a50812 0x170a11dc029007e) (w 0x34e43be43a58a16 0x142c204c7a710a6 0x135c4c9840a89af 0xfc01180290476)) (q (w 0x273c62b423b81ee 0xc643fc829f01f2 0x2d9c6734319819a 0x47e08f89cf060e) (w 0x8c014834f0631 0x34411d80f7007e 0x8ec1a784088477 0x3dc01f80230052))))))) (q (q (q (q (q (q (w 0xa60c083ca8047 0x275a01fc62906d1 0x23f207bc1c9077a 0xc1c0b0423b867a) (w 0x5ce0a381728633 0x15e20c9c53f0325 0x3cc47b436586ca 0x3de08180f6877b)) (q (w 0x2dea1e5c57b15cd 0x2cc177440995fa 0xeb40e28a3489af 0x14961c68d648a3f) (w 0x15ee175899714f1 0x80a2c2c1010fe9 0x13ca30fc91911d2 0x362c27a46298ac2))) (q (q (w 0x196e149847a8ca3 0x19c64768d811109 0xbe43f346bd8c96 0x1b5e4db82c485f3) (w 0x18a611189a50c51 0x3022395c8df1399 0x18cc414474b94f6 0x1e4e00584088f1f)) (q (w 0x3402015c3a10055 0x36433947978a82 0x1cae395897e8ce7 0xa7c19b88cf057d) (w 0x1fd624b8b828f77 0x309a404c2a91909 0xe444a648298b66 0xdce1b98bfe90af)))) (q (q (q (w 0x34b2445c19719b9 0x6246b8488f833e 0x229e0798cf29143 0x46a0f3cd1703cd) (w 0x145c1bc411b96e2 0x116078804486f3 0x19723cbc5190f2d 0xea4269465d884e)) (q (w 0x5f4036812c9153 0x233e0bc87669193 0x18da46ccb6909c9 0x1cac1b548e99266) (w 0xddc2cb89d68e57 0x157c5ca437781f2 0xd6a476c4bd09fa 0x31b434048f785ee))) (q (q (w 0x153409082dc9233 0x2e9c2f04121866e 0x24c628e85190a36 0x253613a82710cc5) (w 0x18a24aac3370f81 0x3352314cd351302 0x86c2ac85d519e2 0x25960c18b1c8bab)) (q (w 0x1cda4bbc0e702e1 0x1cde53982c5034e 0x25ee0cf819d05dd 0xb9a146c28d0151) (w 0x75c26d84a91af6 0x15b402f88cc85cf 0x96c111456d8a0a 0x1cae19e872a84b7))))) (q (q (q (q (w 0x25f61cd83971199 0xafa4c8c99f0d3d 0x16b417549958542 0xeb429e832b09f2) (w 0x116422e88d310fa 0x115a469c889115a 0x179443e853d1512 0xe3c1c8845690fb)) (q (w 0x141417385bc871f 0xe460be8b9c85cf 0x267a4cbcd890f19 0x1cb207fc61701fe) (w 0x4146aa499984ee 0x20ae518882a9347 0x304a4d2c527149d 0xb224e2c127136e))) (q (q (w 0x18e431b89051112 0x261445542c9824e 0x1efa455c3490202 0x8444da4985869e) (w 0xbb40e28bc8936b 0x1b5c09649c785d6 0x27364f983d68daf 0x275c170859511b1)) (q (w 0x150e2a184f491b3 0x277e0d08b310f55 0xdde1bb859911b1 0x2b7246cc48f186d) (w 0x222448d845d1522 0x122445549f38766 0xb2607982c89157 0xdda4fdc2a51959)))) (q (q (q (w 0x15a42c4437781f2 0x1ec42cc8b7e8ad3 0x1ec613680aa8b13 0x64e1f685910325) (w 0x3fa1f6cb710f21 0x264207dc99f01f6 0x32dc38240ff875e 0x3c00a819b033a)) (q (w 0x26fc42a49918032 0x9542a8499f8a32 0x267c4df8add0c62 0xeb422a85428aa3) (w 0x324061861c88ab 0x267e06083bc8a87 0x187e30f834d1279 0xe8a4dfc18b0959))) (q (q (w 0x110453e43a380d6 0xecc3db85ec8883 0x288416d84e68bdb 0x3e42c442db9236) (w 0x27bc27945899112 0x3fc22e47b789e2 0x222448d85ec81ff 0x9ec31186648bdb)) (q (w 0x25564aa87d684f7 0x69c10783090579 0xc3c0e68ca90ca6 0x257415382df0206) (w 0x40e14f867d134e 0x1cec13f826303f5 0x5fc0078085036a 0xe7c5aa41a780f2)))))) (q (q (q (q (q (w 0x98e0c384b0841f 0x141425488ff0b79 0x168c5e042a783ae 0x11c412f430f91aa) (w 0x23565cb88108953 0xe7c240890b1691 0x119c23e8b9a91ff 0x170c2ce85a10be2)) (q (w 0x11c424985fd175e 0x219c41f88631217 0x235646a87e693df 0x4fc0698a8b0d49) (w 0x1e0469e813b1526 0x43428e8517172e 0x120c2f249fd88e6 0x2836178891f0656))) (q (q (w 0x310420d8c190f9d 0x16bc2e0846908d6 0x11d408682ed0b46 0x28ae107884a8837) (w 0x146c5778855152a 0x14642f2871b0d9a 0x106c19581c508ea 0x215460284e2946b)) (q (w 0xeb42d085c109da 0x28d4241846d08d2 0x43428d85190a3a 0x106c19581c508ea) (w 0x1c6c44a89fc8837 0xbbc15487e7141a 0x43428c84750836 0x2cfa20dc7fd10c6)))) (q (q (q (w 0x22c2107c20f126a 0x2e5c18887150d16 0x13b62d0846689c7 0x1f9a49ac189182d) (w 0x1a9e18386a70622 0x1e0449a8811041e 0x2ff459f420f88e2 0x146428e86a7067a)) (q (w 0x24d45748810926b 0x444616891e926b 0x3334107891f8d4a 0x333448f420f88e2) (w 0x83c42585b3126a 0x5a4093420f88e2 0x83c431416782ce 0x5a63fe883f13de))) (q (q (w 0x1ebc3e78ba90f01 0x247e2da85be841f 0x1f9c271820f1021 0x83e28e8517123e) (w 0x16d447c8a8f0d49 0x1a9c3f387810552 0x22544588b97060e 0x1c8c38d87cf0d16)) (q (w 0x182c408833d0bca 0x83c28c851d0a2e 0x218a107c8630ec2 0x5a4241820f08e2) (w 0x1ff441f89ef0836 0x1c544a785e082d3 0x1eec33389a7115a 0x83e2e3829f057e))))) (q (q (q (q (w 0xbca20dc0491951 0x14345e742f3821a 0x118c53083c48d4f 0x13cc27a82ef0aae) (w 0xd1c0e3833a8f77 0x13c403081e08677 0x245c4d741e189e6 0x11f41e343478c7e)) (q (w 0x30c44628884926b 0x266c4a087e2918b 0x266e0c9885a929f 0x80a4d7c6cd1691) (w 0x2d224f7cccf00f6 0x5c1e349fd873e 0x10cc6824a0d8826 0x28e62488c42946b))) (q (q (w 0x29162af83c109e1 0x860958021024d 0x293e189830b1869 0x29863f380d10fc1) (w 0x29ae25e84fd09e1 0x10f44fe86b510e1 0x172c0308cea8d6b 0x139602384e480c3)) (q (w 0x119a2d7c5af08cd 0x1782539c3970732 0x11c454c4a7b8e2e 0xcdc2e383ee94fb) (w 0xfc21284aa87df 0x16ec5cd8466807f 0x17d42fb859d0b4e 0x124c2fe803f0656)))) (q (q (q (w 0x11c429483ef0d8e 0x11dc303891e807f 0x2a2611088f29503 0x1352548cb650d01) (w 0x29340b04a9b89fa 0x2b0e59e8aaa9563 0x76c38382691961 0x11dc54c4ad38422)) (q (w 0x604304897495cf 0x2bce157828e95db 0x133a53cca79070e 0x9840f1887f12ca) (w 0x16fc2d182ed05de 0x78e23b8607086a 0x18dc201891b0aa1 0x136c440812b139a))) (q (q (w 0x29341c142618766 0x2cc08a45518312 0x259650885be90ff 0xc7c1c1837314fd) (w 0x120c46843738312 0x14143f94af58a7a 0x1b7c34c83a28fe7 0x11c450e43a398c2)) (q (w 0x254e01989528dbf 0x804559807712f9 0x1f4250ec9a303ae 0x141c4c947d1854e) (w 0x84c2da8cf89327 0x2ace10f819b033e 0x7f40f280790535 0x6740cd80150426)))))))) (q (q (q (q (q (q (w 0x9dc01f41e58432 0xc4400a800f0032 0x1bdc345893a8537 0xa6c4c8826d0aea) (w 0x3c38186fb0a52 0xa6e1888019002a 0x11d414d8cc30f4d 0x6400a800f0d82)) (q (w 0x1a9e35386c08537 0x54007829b0d92 0x1a9a14dc4750032 0x1a9e00a800f0032) (w 0x540078019007d 0x9dc4c8403f8622 0x142c3d3493b84da 0x136c01f81e51323))) (q (q (w 0x1a9c3da878d1276 0x2acc38087030df6 0x3c00c86c508ea 0x1414279403f802a) (w 0x14f43c6803f0f56 0x67455987010536 0x5400786c50342 0x10d4360403f8032)) (q (w 0x1e7c15a81e58d92 0x5423a8a0f0e02 0x194214dc019001e 0x1bec14d87ab14fa) (w 0x6740cf835d05e6 0x1ef410f82190342 0x3c00c86c5007e 0x24bc37d419f802a)))) (q (q (q (w 0x87e00a800f0032 0xad4364850d0d81 0x1e7c00a800f0032 0xbce28286c08537) (w 0x3c00c829b0f56 0x2acc3c8429b802a 0x64362819f0536 0xfc3de8015001e)) (q (w 0x142c360403f843e 0x1ebc01186c0833f 0x87e00c800f002a 0x1d343dc803f0f46) (w 0x67400a8bd2807f 0xec41e8429b8342 0x5ec3824405880a 0x7241db84e68d4f))) (q (q (w 0x1d340c6803e876f 0x1e455787048e07 0x54007801900c6 0x1a40328856925f) (w 0x3043828481155e 0x24bc0fd81410522 0x27f43698699122e 0x1ed43618529073e)) (q (w 0x1c0c3058435069e 0xfc3d7819d0336 0x3c10f86f308ea 0x1b043a680150032) (w 0x20d400a800f0032 0x19600a8019001e 0xf1a034c493095d 0xd2405d421f8826))))) (q (q (q (q (w 0x2ec5d18a208e07 0x792497c8ad0a7e 0x6436e871f0286 0x7963a68015001e) (w 0x79445c89910f19 0x152c1d8803f02a6 0x7963a680650916 0x120c24986b50f45)) (q (w 0x10d43da814f0a52 0x2efc2ce86c30f1a 0x640f286c7190e 0xffc26d8015001e) (w 0xfc305874d00ca 0x540078019106a 0xc1c18883ec80cb 0x6840cd89dc83cb))) (q (q (w 0x84c268853907db 0x67e0cf81a10336 0x67a109c34116ad 0x44c237419f8b66) (w 0x24ee4e88c0a8683 0x362406688ff0df9 0x674229843d01a2 0x5400787af0342)) (q (w 0x50c3de48ff8032 0x62425784830926 0x27f4365876d115a 0x11c42e185050dfa) (w 0x182c29488ff0de6 0x1db600c8015001e 0x1940a985050f55 0x1b0c3c6876d0e9a)))) (q (q (q (w 0x67c00a800f0032 0x6400a800f0ad6 0x13d44608a648edb 0x6840ce856b09e6) (w 0x6417984710432 0x6844cb8015001e 0x15d20cec015033a 0x14a429f85c7064e)) (q (w 0x1e8c06885108343 0xadc3d78cab1902 0x1b3c4fe42198b6a 0x1ef42e38a870e1e) (w 0x15ac2da81e50432 0x1bf4260876d0d8a 0x540078019033a 0xcac5ab41e58a52))) (q (q (w 0x1c246418cc1115a 0x1bec1248275009a 0x238c0d088b9150e 0x88429f85c7056a) (w 0x67437e87af0f3e 0x643b686c50622 0x223a0cec015001e 0x1ef402286fb1216)) (q (w 0x4740f28701033a 0x643b686c5007e 0x1e9a0cec015001e 0x642b5819d033e) (w 0x3c41a8015001e 0x119a0cec0150032 0x13e437e419f88e2 0x5e437f41e5838a)))))) (q (q (w 0xe641cb846708e6 0x1e43604219833a 0x5c438080db0282 0x1bec46e87230cfa) (w 0x11cc23580e7021a 0x5ec6358d470e0a 0x120c24986c702f2 0xf941cb83eb0432)) (w 0x5d40ce839907be 0x433 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,11437553318590417354774),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,1261025489527685125),(17,11342266455),(20,77380661164101506740494489),(21,15200279257319177519109),(22,77380439974334148487053481),(23,8560104494653659848837),(30,9003056068993060470933),(31,12886237208),(32,391851654850732082),(34,35737819324441),(37,1612345298024325127),(44,13825794191),(45,126457663250575),(48,1148550411634647175),(50,10939588632),(52,1153061706836664480),(63,756695457309204614),(65,8458428361137165939681114902822917),(70,65892840463109055501713541),(71,65894021054729772913016965),(73,4685896380920317272089),(87,2150098843603384418180325745795078),(88,129660319644891343849947155),(90,233650919079944),(93,1720444884228038718),(104,92915846799412),(112,19647332235236435579535368),(114,4685981958111746310192),(117,10330424396850718212115),(118,1144046254264344631),(123,3800421137435417001991),(125,14648255077280830210052),(126,9150062489953557209141),(127,103367068710180619020320772),(129,589386673847065438610858665177499052711982),(139,117659959230615),(140,4685981958111746310204),(141,9002857884217687482516),(143,5192774756585937829556234781638676),(144,38387195225417763256680495),(151,1153058410180960425),(154,5192925804921273141655913438265520),(158,9187564016281567674422),(161,1720444884228038750),(165,8080475631340185878675),(167,77380661420845722727334094),(168,1130525566757953671),(169,136904768495769),(170,262463238002884740209226858500),(174,9408915964910768808070),(179,1261060126694121492),(180,7181353014),(182,7564011834922329391249),(183,3189150858733221330176814804440641653014839300),(184,11437553318590417379350),(185,708186935209787489520722264078),(200,7969754636150751002757),(201,572019281996005463),(202,13245334269153927553118),(203,548888),(204,222108194734179),(206,1335409),(207,1121518367436062918),(208,4685981958111746293808),(211,6678482549341814923397),(212,1315079681447600132),(213,1315106070263595045),(214,1315106069726666756),(223,810742502202318980),(224,972865490711109768),(225,1026919682631049348),(229,1324087980348203014),(230,1324114368627269638),(240,71939646596776408078729384),(241,75264524637582725819342998),(242,589327770314217489811070828583),(243,9002826355171669549204),(246,26297162157935633918795784),(247,77682892794679635771465878),(249,945824577910272755534022524972),(250,15237433991081509568537),(252,13691822229),(259,2951785314162053398536),(263,314470924531246688846741938196),(265,1720444884026351671),(267,314473646385412919117069566022),(268,64985149857110766748442657),(270,279806488290705078612448911406),(271,126457864577158),(272,13245334264205454123073),(273,102266259734690),(274,725149362686435353),(283,9408708765239559258136),(285,14093884491596093440065),(293,1396146124343336982),(294,604186074354943536044875022504),(297,1711434936193916973),(301,860289795288826018),(303,1148554810553598168),(304,20937612818534210665086773302172762120),(305,1153043564357460113),(311,175926222905361),(313,262466864817246087142086918161),(317,33853833920188962826453008),(326,515041393876433066745964642444),(327,1085473625552068770),(333,127558852722851),(339,9408961000904961892502),(346,38387564200832184520990773),(352,11363649242107861958661),(356,28412966764657727915630612),(357,103366241058964),(362,104465887043734),(364,7748766872050630666602403057819699),(365,124825649622825273462874167),(366,11437445232199360462895),(371,75264635322567810335711382),(378,1477237308465479748),(380,126037158072189611890327607),(384,131957301805245),(385,72845344589573134576918664),(391,9408960992659295887510),(395,869298644079460514),(396,720662261975318589),(398,9408708777335999340706),(404,1878038432035807257),(408,77378373691277921869865113),(409,3456759802610970293228846808983953707041439748),(413,38387896273771052065546287),(415,32039412209135385533857836),(416,549710364954037452123342520454),(419,1932092070575652884),(423,140754200338601),(432,3984951637365066612804),(433,73753330478608783041462404),(434,111225344855139287015333921),(441,77380255335739582986862749),(442,115465993148859566883962927),(443,3800421130838347137049),(444,4169455095903125192750),(445,77680605177708426292412578),(453,80273342496835),(455,188022797295683),(456,1261043631469543441),(458,15302434948),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(465,5963283469650676715366617238921221),(466,1153058409174204585),(467,15302492357),(468,13691822212),(469,1144046262788145326),(475,1612349146650828807),(477,9150611971991600250900),(478,1261055728781828116),(479,12027736550504854511622),(482,117661570228358),(483,126457663250566),(485,9408924973208125710498),(489,1477288985042141192),(493,224307486244930),(495,923326993851793540),(497,136349105791001),(498,932334193106534532),(500,4685981958111746375745),(501,986377388634980484),(502,1099005867796832419),(503,38387564191824435174891568),(512,1657386792527716423),(514,13209345994085242626116),(516,591805464999363113123472277638),(517,9187523509178185056280),(519,631407152995754114171500994708),(520,128452427041132916653998094),(522,140751985565856),(525,30830043577577798495256580),(538,136905372278937),(544,1540282755445891091),(547,1031424932129874068),(548,119861130453138),(554,6288121451134050686827150770102322),(559,34156213174253781957345348),(560,38387564200831634563891248),(562,136902151151769),(573,127555161366691),(574,999917878962176135),(575,7342628397935618048132),(576,186923755388948),(589,1657386792661819409),(593,77380661380308926557970608),(596,1148554810553598167),(605,16108069005),(607,572004986935361601),(609,69825901289537),(611,1603336999258267693),(612,574473093641755076055350427813),(615,972869339471618183),(617,1062977070777794724),(619,824256599484965011),(620,1387163115082653716),(625,4686022493254755721241),(626,13208332681416278089735),(628,1080995317846433966),(629,348491517940585970088592106528330732593286),(630,1103503968993730758),(647,1873557925038669911),(650,1612380483202375781),(655,1121523316176773159),(656,391848905400557593),(657,1878056573977665561),(658,477424446085414918),(663,1639371844329701420),(667,73753035317191154129543332),(668,131957301805228),(669,130307430383788),(673,15089733919008555704326),(676,119687825583426245176467500),(679,13503521126143398363182),(680,9445602264932655841437),(681,13503584176538181550126),(685,69521425955105635693084806),(690,1031424932129906845),(691,1121499673590669476),(692,5192925804921273132636621099106478),(694,75264155684703895750516887),(696,188023401275447),(701,633894820470041541673359917224),(703,140204377366732),(704,423386198091161653),(705,32039744273048357696610310),(706,69824827285554),(708,124833028320454756947910681),(717,999919528296767638),(727,999917878962077875),(738,1153058409308422313),(741,1148550411634647238),(744,139654822838458),(746,596757225156450586629024088233),(747,4021741525127057809414),(751,4685981961959567392816),(753,1153054010254819473),(758,8376890211578125284721348141170692),(776,1751936540138848260),(777,1396185707164516377),(778,77380661294713593589498018),(779,1787965337157812228),(780,1121526065091354820),(781,1823994134176776196),(782,1842008532686258180),(783,8560158545545971155080),(784,126033542186047456325828627),(785,1751958533056086060),(786,231452566929416),(787,1261055726097432583),(788,2854842513474000280329566383196065650500247714),(789,15237582613718174720038),(790,3350797),(791,3481873),(792,216061149036610),(793,222658218803266),(794,7969808679346279424133),(797,3449113),(799,3514649),(800,3547417),(802,1153058409979510953),(803,3514655),(804,3547423),(806,3252517),(808,76775645027646455489609894),(810,3252519),(811,208914457518133),(812,3350823),(813,1085495066498506915),(814,572019280922140680),(815,1783483730447679532),(816,1819512527466643500),(817,1842030525603495980),(820,1121523314164293758),(821,3121461),(822,1035946675980648595),(824,93098061459255695694307332),(825,6936696433977102311557),(827,3449143),(830,3547447),(831,1148550411701747919),(837,3547457),(838,210015244443713),(839,3252551),(842,4169419061608480645128),(843,3481929),(844,3514697),(845,314470926228545305310361141292),(846,9408924951217087725728),(847,217710416478274),(848,1878068121400131634),(849,69826572509271),(850,80273342496875),(851,5387097861545668386849),(853,33249260460539738191224854),(854,3449173),(856,508962288733487124),(858,486445391383609431),(860,3449175),(862,117277168147358637894082564),(864,92368775725188),(865,1026900988382969956),(866,864771401797632064),(867,1143994578694602878),(868,1080944183911415920),(870,3416421),(871,3449189),(872,3481957),(875,18135842811238431282331656),(877,3449191),(878,3481959),(879,136905372655785),(880,227057674731575),(882,33853944816854226891718700),(888,3481969),(889,963850593599782998),(892,1860053722890649650),(893,819735405523927094),(894,1035908187637710950),(895,684627416702812184),(896,810728206269186100),(897,1720444884228038711),(898,657604719426961424),(899,1040435979809554582),(901,1715933587817988144),(902,73751227189444172354920472),(907,3137845),(908,1153027619090047124),(916,1441221704109490208),(917,38386863053417298377572372),(922,100616455241875),(923,51177428023221085793878941840464576518),(925,6678505071188846551193),(928,228706942115905),(933,34156213174254881670037540),(939,628948804001927862463782781063),(940,4949472509237594499126244993605780),(945,1441214007528112173),(949,1860056472676524094),(956,136354073264332),(961,279806488290705078612448911404),(965,572004986733994039),(967,38387305833825161903071276),(969,591805464999363113123472277637),(971,4169464116846275280940),(972,8892375605650314879142),(973,999919528296767623),(974,1116993323170717828),(976,1148550411030102161),(978,1535760461839237140),(980,3911061060682921451526),(982,9002826357370357186621),(984,7674566190327676338225),(985,1540278906014343187),(987,8781695141208057888974),(989,596757225156504635872403407014),(995,115464222261428487545389103),(1000,75264155630643656852258966),(1007,1724912745834758166),(1012,32040297616812779986280454),(1017,9187518980837935972488),(1018,1148538315932745878),(1023,262474117966272348303336464390),(1028,1031424932129742981),(1033,1148548761762930878),(1038,69824827285557),(1040,7121294493398921978018),(1042,136904701681817),(1043,1040432131183288470),(1044,1153058409308528856),(1045,9372026958920956649616),(1046,69824827342870),(1048,9408663734191759048854),(1050,136349240836228),(1052,1657386792057839633),(1056,9445818464107209556113),(1062,1612356293946564646),(1067,477427195468365828),(1072,8296352310013454361379438493581316),(1074,1711434935388610605),(1076,186923755429908),(1080,1540287703718486098),(1081,846776247090651269),(1082,210015244501054),(1083,210015244501047),(1084,188022797295638),(1085,1148524020670759074),(1086,7748727289405614060789395989651518),(1087,963853893275656326),(1088,28412966809682178847457288),(1089,1387141674538803225),(1090,1387141674270367769),(1091,9408812373322977894598),(1092,3383639),(1093,1918569482702643314692),(1094,3383607),(1096,18740379584583234373206036),(1097,2287643992258695602198),(1098,3416445),(1099,1071984270166614182),(1100,10330568524683647590420),(1101,14093884496544566927422),(1102,1153061708313116883),(1103,8043501078399339872396),(1104,1085473625350619293),(1105,1265563178176757782),(1106,136349105725449),(1107,391841756427231236),(1108,8707908163812231250052),(1109,572004986129932341),(1110,3383679),(1111,3137917),(1112,1441221704109490201),(1113,188022327394359),(1114,8523538487),(1115,136351656697943),(1116,1612349146651205702),(1117,188571747647508),(1118,3121473),(1119,33854018603831621241552942),(1120,140204444549336),(1121,139654620438583),(1122,571990141716307993),(1123,3416405),(1124,1261043631469527057),(1125,4685981958109665935398),(1126,8560329705973257527465),(1127,136349642924065),(1128,210015244632158),(1129,1022608294668062850242652594198),(1130,14020390286111949029483),(1131,210015244632126),(1132,9445881521099398504667),(1133,15237582613718174720022),(1134,1720444882952658999),(1135,3137857),(1136,140204444623079),(1138,38385793119740276106379296),(1139,136354073288849),(1140,1265541735216627734),(1141,1085473625216458909),(1142,1148554809681158351),(1143,1441256895997812768),(1144,1724940787072729168),(1145,13208440776058035019863),(1146,3911061060685136248876),(1147,864796144500654254),(1148,1098981675319402643),(1149,104465886789779),(1150,14093884491596093440062),(1152,1098981675453816980),(1153,105015844151461),(1154,3416373),(1155,18135842874288826065534996),(1156,58035191665068833410031680),(1157,17114800343),(1158,3726683700737352171540),(1159,8781695141206178586793),(1160,1148522920622260386),(1161,38387453479834795660148768),(1162,19647258416744840498020384),(1163,3514709),(1164,11843233081519421972505),(1165,3383655),(1166,2941285),(1167,140754200232117),(1168,1878038432035807252),(1169,38387453520385335926317078),(1170,4685981961960037007408),(1171,8560329678483520290951),(1172,1126021967331434643),(1173,38387564200831634563792928),(1174,136904768397465),(1175,1022593786930862528104986501190),(1176,572015982051573810),(1177,1860016886029533206),(1178,69521425955105635693084871),(1179,1873559574641508400),(1180,3121463),(1181,11400479695804758941721),(1182,104466155495590),(1183,7969714102104837128325),(1184,13135613063734913171476),(1185,13577375657532561301551),(1186,208914457567291),(1187,3449161),(1188,3137847),(1189,38387896201690914952200230),(1190,15089945617330784911409),(1191,107606942758591797379104788),(1192,73753330478608783041462468),(1193,72544293978515965767655557),(1194,1144014372185055295),(1195,1121496924677243028),(1196,2793801),(1197,108210298332287599078989862),(1198,1396149973036736550),(1199,68915708509049480019157140),(1200,3210012722242485690388),(1201,3514711),(1202,9445854480806513664166),(1203,126035018141776923609833493),(1204,14093884496544365289527),(1205,981897982156111924),(1206,11437553318590417379366),(1207,186923621056532),(1208,140754200363189),(1209,4686022485557503213606),(1210,77380144655275139454468253),(1211,11437661439067005837365),(1212,125357211033664),(1213,12282257558),(1214,574474000446768720772995268740),(1215,19647332235247982129446932),(1216,633898146676441616215547707565),(1217,9445818464106941382829),(1218,1153058409173909556),(1219,77380144857964065150599372),(1220,1148555905367113890),(1221,4501491978483175751712),(1222,28412966863738020437475350),(1223,1121530463137759401),(1225,140754200436965),(1226,1387141674538803220),(1228,756683909819277361),(1229,9150620958300805251159),(1230,125356539945014),(1231,1261089815119011865),(1232,1098981675453816996),(1233,1040432130579177619),(1234,9003042556540749717573),(1235,3547445),(1236,1612349146651181143),(1237,14021128836867009577020),(1238,851279847053607069),(1239,1878060425154437188),(1240,180326685605958),(1241,19647258394216945212899348),(1242,105565935550637),(1243,2531609),(1244,2924873),(1245,8855473082259450224692),(1246,1098977826827509908),(1247,999917878491947153),(1248,571987392802848793),(1249,2695449),(1250,18135916674775919785852948),(1251,57430728741723228793978967),(1252,92368640614409),(1253,2398324448454615703560),(1254,2951794321361308139528),(1255,1400667314545934356),(1257,1265559329550417942),(1258,3210048751038095368212),(1259,26297162157928486757777430),(1260,73753035317191154129739940),(1261,9445881518350417797303),(1263,1148554810351706214),(1264,463926292795129878),(1265,19647332181193240051105812),(1266,1396151622304055321),(1267,1540278906014556182),(1268,1445673074249875464),(1269,134702926586006),(1270,10330415389651463372805),(1271,70124191552762044587573382),(1272,62870636653085369849487502),(1273,124828343185238805283848279),(1274,104465887043719),(1275,4685981957011295182908),(1276,62870046267194771252543621),(1277,2150098842696874529921138170052612),(1278,195720318345317),(1279,963854442091814998),(1280,1711434936193818669),(1281,9408961000907847622825),(1282,864795044384964763),(1283,96718234826099057001496593),(1284,13577312604387119996945),(1285,226504764604484),(1286,1035947775090065607),(1287,136904768684213),(1288,134702926586022),(1289,4685981960860659859504),(1290,140754200363161),(1291,3210026235790281318420),(1292,9445818464106941358256),(1293,4685765758937125298184),(1294,70126220757662197494333593),(1295,1540300898461999129),(1296,15237506057473788264470),(1297,77378373754332164943773841),(1298,77380661164111952100982929),(1299,140754200461527),(1300,1477242804882251784),(1301,23892623467),(1302,3137893),(1303,136905574195431),(1304,139650863194285),(1305,1044962122512515238),(1306,981899631557673105),(1307,117657945956485),(1308,9445705861470195286161),(1309,633897844481704544924962390160),(1310,228703787843592),(1311,1715941284600668222),(1312,136905573982401),(1313,136903627645109),(1314,9408884439714182652111),(1315,120411020517574),(1316,1117010917370028164),(1317,77076142303932107277467796),(1318,869298643609600157),(1319,314468810017979600958149599278),(1320,139653278580805),(1321,12544812896396155289620),(1322,1324087980348203017),(1323,33249260460539738727956502),(1324,9003038032051945513128),(1325,9445602257236074447005),(1326,24181099080591836279111688),(1327,576945348234292206312541716633),(1328,117659825152052),(1329,103366240018453),(1330,1144046262788087982),(1331,3984951637364395507720),(1332,9408965514403885097150),(1333,1121527164602982598),(1334,9445602261084633686176),(1335,1315079681447600149),(1336,9445818452011172618400),(1337,67103352950414751847989380),(1338,73752444805181622010978437),(1339,140748226551889),(1340,42540184495342543738152331938033320096),(1341,1391682112034029630),(1343,77378373722804218773110941),(1344,136905372377241),(1345,1153054010255188128),(1346,1153041915627364512),(1347,1711434936194211900),(1348,4685981958111746515009),(1349,7969961814377993674887),(1350,13134568224771730079753),(1351,968374537145360519),(1352,1445725307562344510),(1353,972865490711134341),(1354,136904701681880),(1355,1153058409979633880),(1356,136905372786904),(1357,75264635322576059558822052),(1358,1044962122310148135),(1359,1040435979809603759),(1360,77378373745326065200660625),(1361,1148524020133937318),(1362,103366240837765),(1363,968361891083763848),(1364,1080981565830127687),(1365,1044962122310688903),(1366,124807187701924),(1367,1477242804748034056),(1368,58337090993014619705081996),(1370,9187523510829668032647),(1371,73752924623199418436657316),(1372,1153027620096704575),(1373,1153027618216861757),(1374,1040432131183132807),(1375,1144019871287713966),(1376,1031423832416747653),(1377,70126220757660547287163015),(1378,131403921899695),(1379,100617462079638),(1380,1612349146651205670),(1381,9371914347487110922366),(1382,1148536666665402518),(1383,117659959222405),(1384,1441187618913443865),(1385,1044962119425319062),(1386,4685864843627962171424),(1387,1396163717603188789),(1388,9408663735841026490518),(1389,8892123365033083240584),(1390,1612345298226176038),(1391,572004986935320598),(1392,76775792421428668772040852),(1393,1148524020133961878),(1394,38387564200843730533793814),(1395,136905372786841),(1396,136905573990593),(1397,136903694753973),(1398,75264524470949538398707865),(1399,38387453520385336395939878),(1400,73753035317191153592598660),(1401,8892199938873414262946),(1402,210022761750655),(1403,572019281861509156),(1404,77380661380303427791585442),(1405,93701196901639459355156502),(1407,210015244443710),(1408,1396163717603188774),(1409,9002835366219214913669),(1410,98966516015165),(1413,824251101054427268),(1415,6752319063033396625460),(1416,55315034747939072851026068),(1418,9445881489758954578080),(1419,6493974569610130817105),(1420,1121499673456427141),(1423,3023129),(1424,1396149973036507155),(1425,1153058409979617496),(1427,153933775577107),(1428,1396161518378606614),(1429,13208620927740382339173),(1430,13208440776058035019846),(1431,981897982156210240),(1432,1148554810352263394),(1434,140754200363223),(1435,1396149973036711961),(1437,1603343596529664068),(1439,25502244924),(1440,1711437684973281340),(1441,1720444884831576111),(1442,1612345298225864751),(1443,77380661380308928101482672),(1445,1603340847750348851),(1447,1603336997245001764),(1448,175926223003680),(1451,1720444884026376251),(1452,8892375605650314944687),(1453,981902380337037398),(1454,1148548762098712766),(1455,19647332235236435579551764),(1456,9408924967160811716770),(1460,2941239),(1461,1445738495661514760),(1462,1616826354777866278),(1463,9372044968370992496788),(1465,1878060425020194884),(1466,9445818439364976574609),(1468,19647332235249081641074710),(1469,70126220951332925597876358),(1470,1860056473280561214),(1471,1540287703248683030),(1472,69823657410009289765077124),(1474,1144046262788169902),(1475,1396151622304153625),(1476,968373436022988947),(1477,11806208974138261053457),(1480,1148538315999994054),(1481,75264413966151874183225470),(1482,9408961004756541432034),(1483,1711434935858372661),(1484,131407076188294),(1487,1153058410180829337),(1488,707149264204234888),(1492,9187347844052095877277),(1494,869295345343234198),(1495,140204444647640),(1496,227056332455986),(1498,7969961814378463568020),(1499,77380661420841873899577478),(1500,8486475169637499846793),(1502,73753035317191154062360708),(1503,140204444524697),(1504,1148554810553467073),(1505,140751448309855),(1506,8191327264458147291289),(1507,7969961813278951940243),(1512,1612350795918622799),(1514,972865490711117959),(1516,73752887527039391577047172),(1518,73753367372096930460377261),(1519,1153058410181042407),(1520,756691059329900678),(1522,1540287703718486038),(1524,7010587004609248796804),(1525,1153058410180960485),(1526,33249260510085932839911446),(1527,77378373745327714468077713),(1528,1603343596663906372),(1530,38387896287284599861264464),(1533,1477242804748099601),(1539,1031423832416821381),(1540,1603340847884836900),(1541,12617964804669589348377),(1544,9224493560170953719986),(1545,1387141674270367764),(1546,1657386790648406055),(1549,136904097407129),(1552,7969754636151019479173),(1553,1121530463808979159),(1554,1441187618577842208),(1556,1144046262788145329),(1557,4685981938318121033781),(1560,1396185707164639257),(1561,14094852773213029195801),(1563,9445881521099398504670),(1564,972861642084851848),(1565,9408924972660920205478),(1566,140202431103130),(1570,972895731106570390),(1571,1121502420356219028),(1572,26297162157915840696205332),(1573,3210048751039504711705),(1574,36875853429412795251048468),(1578,188022327492615),(1580,19647332212729983992594454),(1581,1441187619047645232),(1582,1121499673456427156),(1583,140204444623077),(1585,1040457421293019305),(1586,14020074997302983925813),(1587,1121530463003541673),(1588,9445854496203099398360),(1589,981897982155882520),(1590,15237433991081979469849),(1591,1153043564357755037),(1593,999917328065290393),(1594,9445863475360914858144),(1595,1950094376940568624),(1596,105565801316527),(1599,3800484194429417340950),(1600,140204444647656),(1601,12752183459),(1603,140204444647577),(1604,1121523315305259177),(1605,14094316844858177626215),(1606,195719848542244),(1607,1261043631469543432),(1608,7969961829224420925593),(1609,1261055728781828104),(1611,8892123361184792559752),(1612,65289927183388373549236359),(1613,1103512766160625830),(1615,1116979029519540358),(1616,1153058408234393753),(1617,1148554810553671849),(1620,30830043577577798159613956),(1621,140204444647639),(1623,210015244501057),(1624,8781695141205171814550),(1625,19647332235247982129446937),(1626,1071983720276615337),(1628,3911061060684800499718),(1629,1724914395572043808),(1630,1319590975911280644),(1631,7969754636150751019153),(1632,32038674285319895036256262),(1633,136904567357609),(1634,7969754636150751019143),(1636,3468379729263694389268),(1637,3911061060682451566596),(1639,1044931881915957381),(1640,1153039716067057817),(1641,1067448230181314708),(1643,77077839485464328715501702),(1645,8560329705974398263431),(1647,9187527986387922763828),(1649,9445881521099398504638),(1650,1441221704109391897),(1651,11437373172956055117849),(1652,1540300897388216345),(1654,1121515618052923526),(1655,9445881521098123124919),(1661,77380661164111952570761376),(1662,9003096601389706879145),(1663,8892375604548789969060),(1666,119860593524904),(1669,819754098428919829),(1670,59243416400319521383055493),(1671,1387176309222187044),(1673,1040457421158785193),(1675,134152566628500),(1676,1603338098971279396),(1677,1080962876816883733),(1678,98966516727829),(1680,1540278906819895303),(1681,7969754636150751002769),(1684,32039412209136485448138796),(1685,1603343596529418276),(1692,1148524019194282141),(1694,10805780544),(1695,1031427681043259561),(1697,9445881521098123239623),(1699,119860593524892),(1700,69824827367449),(1701,77075773193358563994927127),(1702,508962287592349713),(1703,815235105438089240),(1704,824258248953741447),(1705,136905574195369),(1708,869299743725289634),(1711,1324114369768120326),(1712,1040435979809603753),(1713,8744211608381459824648),(1715,1842008533156143110),(1717,14093884496544566591535),(1719,8195039380925048233420940357673013),(1724,9150233641035464450073),(1726,70126110063690805182537894),(1729,77378373722800370482389145),(1732,75264155684703894810968198),(1735,228703116754952),(1739,70126220951324678992216199),(1741,1121482629146919060),(1742,140204444524713),(1743,824244503850426503),(1745,5172482445580949881309593787973768),(1747,69824827367446),(1748,83021651435585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d2179c52913f9 0xe641cb8493033e 0xa7c62c4327833a 0x1e7e282897c8edb) (w 0x2fd43d3c3c90989 0x1b0c2948b2d0972 0x1c023d7c5c70a16 0x16cc2da86c318ca)) (q (w 0x225436d87af0b82 0x8ec38d871d0d9a 0x171c360879f0dfa 0xe5c238819f0906) (w 0xc9c363819d0732 0x23f429e81e48477 0xe5c1cd89130c56 0xdbc34088ad033a))) (q (q (w 0x19c4fd41e5866e 0x4ac0108b2105be 0xd02010c63b0cee 0x6741cc83970906) (w 0x13c21a0c23b023a 0x23f429e86fd0a0a 0x6741cb839b0bca 0x19de07380208c57)) (q (w 0x1c7433b847108d5 0x79413a82710c56 0x1bec19b86c10682 0xe5c1c586a50476) (w 0x1b1c10c819d0732 0x332a0f2c835064e 0x8ee06280cb00ce 0xf7c0f2847318d5)))) (q (q (q (w 0xd060ce83eb07ca 0xc4438080db1a8d 0x1b0403c818b0282 0xdac1b782770e0a) (w 0xf941f588db0d02 0x43437d819d07be 0xe641cb846b01ce 0x31ac19386c70432)) (q (w 0xfac1f283df03ca 0x8662418341033a 0x31ac10c847314e5 0xfac1f283df03ca) (w 0xc9c363833d033a 0x8661a486fa83cb 0xe5c2354341821a 0x11cc1a0819d0732))) (q (q (w 0x314065861a8683 0x13c413283aa8c57 0xc5c62e467789ea 0x1e7c41a43178552) (w 0x86610c819d0d82 0x1c744b286db0a29 0x11ac36181430226 0x182c23885b30906)) (q (w 0x2cbc1cc8397033e 0x14fc1a0832b03ca 0xf7c1f282190dfa 0x86641a819d07d6) (w 0x2cbc10c8a410ef1 0xf7c1f583e503ca 0x2ea400e4219833a 0xf940f28b2f0d82))))) (q (q (q (q (w 0xd060ce83df07d6 0x1c0443a829f0fbd 0x11ac07381131942 0x67c30584710906) (w 0x7945978399072e 0x6741ef83eb07ca 0x20d41a086fb0432 0xd06249819e8433)) (q (w 0x86610c83270d8d 0x280418a81a51a1d 0x2d6c35280d0864f 0xfac1ef83e50432) (w 0x2b6228ac2b7033a 0x145436046c7822a 0x2d6c35280228a2b 0xfac1ef83e50432))) (q (q (w 0x11dc2df4219833a 0x86610c86c087bf 0x120426682bb1355 0xe7c46386cd112a) (w 0x8ce1198ab687d7 0x144a266c53f1351 0x144e27c84f103ae 0x13c2352c48d08f9)) (q (w 0x16942e685cf0c52 0x180461b85550a06 0x1c162c8845a8c53 0x7ea17ac95905e9) (w 0x174551479f83aa 0x354202ec2a915c6 0x42437947af8212 0x36c5d047bd820a)))) (q (q (q (w 0x2606180088fbf 0x223e21e893b1109 0x1d1a164c0cd0591 0x19c2f648db8316) (w 0x1bc49345ed80d6 0x2b420c80a491c7 0x23fe30489928833 0x4aa141c2831499)) (q (w 0x23a603381c911d2 0xaf4489c593150d 0x1b5436889a70e22 0x119a36ac5291812) (w 0x4aa493c4f10842 0x55a49dc0670092 0x5820abc0b30172 0x2c8a0acc159140a))) (q (q (w 0x12342cd49598c0e 0x16cc25e8a9a8b37 0x265e23a8a0e9323 0x89e11482270589) (w 0x26a625e8b9314d5 0x11724e8c601168d 0x3e444481f5153a 0x117619b846083eb)) (q (w 0x6860d08abb01c9 0xc1c1958a3f0bb5 0x6841368389070e 0x1efa0d0c5c70a52) (w 0x10bc4b549dd886a 0x11dc2e049fb8866 0x28162d987bf0a16 0x1efa047c3e1011d)))))) (q (q (q (q (q (w 0x1dc251fc477131e 0xcd41b681751842 0x1a343f0810d0fb2 0x1cbc01d8c3886db) (w 0x1dc1368277040a 0x1a2c456836c94d7 0x14a42ed87150e12 0x30821b6ca6b0b8e)) (q (w 0x1efc1b68b050306 0x1f6c50287e308ee 0x23043f7436d82a6 0xdb623b836d14e7) (w 0xdb453ec9dd0fd5 0x1f8413b8ad486db 0x60c234872f160a 0x2a4c0ba84a50316))) (q (q (w 0x54c3ed84770b86 0x1fac1b68a3f0b42 0xdb623b8a7313ba 0x2302135c26b0135) (w 0x68c3a548c188ee 0x1efc03b8a6b0402 0x14a41108ac9038a 0x170c30387eb1376)) (q (w 0x1f8c23b88c10fde 0x1f940a987db140a 0xd4056436d86da 0x2edc1a040358282) (w 0x168406887e10926 0x1f9c2fe8c870b3a 0x2ea1a0c36d0016 0x1f6419b89fd145a)))) (q (q (q (w 0x23cc1d687e118e6 0x306c3ed8221165a 0x1f9450287e30a52 0xd043f7836d0a0a) (w 0x62c01a474b8f7e 0x1094215826d0e5e 0x1d2c2418bf51426 0x1f941a087ef0b8e)) (q (w 0x14a43df850500ee 0xdb450287e308ee 0x164c5bc403594fa 0x1f9c06843419316) (w 0x1d2e3f0836d8f7e 0x1d2a460ca3b0be5 0x1efa4eec7ef0926 0x4fc069870100e2))) (q (q (w 0x2c3c23b81831b36 0x28ee3b880350fb2 0x54c30581a119bd 0x15ca51fca050fc6) (w 0x23d42a28a6b884e 0x2a1c12989430616 0x1c6c38f88950de2 0x120c3f387dd10ee)) (q (w 0x28fc3ed85290b8e 0x28ec3b881830f7e 0x29f44ee8a050fc6 0x12bc0c187709287) (w 0x1c024eec94308ee 0x1f92380c10b020e 0x11b45c083ad07d2 0x1f6c3a587910e02))))) (q (q (q (q (w 0x1fac2fe87ef0c16 0xd44a189dd0c0e 0xd623b8a050fc6 0x88a380c0d31b35) (w 0x11d44c7479184d2 0x2b4c5328cb09287 0x1b6c4ad49dd88c6 0x6145ba495b8cfa)) (q (w 0x12d424689fa940b 0x16fa51dc187095e 0x182c24985f10b3a 0x31a42cf8b30947f) (w 0x29f60bb820694e7 0x17143df4a9b8856 0x2e62551c5fd153b 0x168455184ed08fa))) (q (q (w 0x11c451f84931956 0x26163058984947f 0x1dc2551c6df0f7d 0x2a8c3f581a10312) (w 0x26143f1860b0fca 0x1e423f2c7bf14c2 0xbdc2c6858b0486 0x139c0e2892e8f23)) (q (w 0x1b3c3d388b889cf 0x12e4384870f1236 0x13541fb89528f4f 0x1aa2497c1b909a2) (w 0x29341c2495396fa 0x26165798380870b 0x6060c08b150661 0x169c2dd84e908cd)))) (q (q (q (w 0x1d2a198c5f50b3a 0x1c72274c7ed147e 0x16ee2f0872312b6 0x35f23a5c609152d) (w 0x1824322495b8422 0x28fe2d98bea8c8b 0x22d43ec802d0f7d 0x1fbc22987e50c16)) (q (w 0x2a82016c7ed09d2 0x2a72530ca7f0506 0x1fbc3f2860b08e2 0x1f82274c7ed09d2) (w 0x2fa016c4e9005a 0x1e6c1e340bf8566 0x108c13542b39722 0x1ac033861684d7))) (q (q (w 0x172c03083c489d3 0x104c44e888680c3 0x62c65f4417882e 0x119c1d684de8b97) (w 0x330221dc43b0b2a 0x11c1df4617809a 0x11aa023c3d107b2 0x43c17743bf8786)) (q (w 0x1834420479b8562 0x26bc3764297852e 0x210641c85290fcb 0x5ba443c6cd17e1) (w 0x12444b5416f80d6 0x29341bf489d891a 0x25ae2e6814e86ff 0x96a133c2670135))))))) (q (q (q (q (q (q (w 0x61c66b49af85fa 0x17bc2f584ab095e 0x1b3444a89aa8bdf 0xeae13483aa952f) (w 0x1f9629f87e50ae9 0x60c00680d9011d 0xe41fc83a8811f 0x1f8c294894e8073)) (q (w 0x25024a7c6cd118e 0x1b34463839f0a52 0x1784242878e9283 0x171c33388ad11a2) (w 0x260648008953b 0x96e17b823504b5 0x75c282802f12ad 0x2724094402f836a))) (q (q (w 0x3a407781549567 0xce4197862281d3 0x2ade17b890082ab 0x2dc55b80bd05a9) (w 0x2cc16a40b78b6e 0x16c417d82ff1202 0x16dc15484bd016e 0x134412189a0816f)) (q (w 0x12f40ed82230376 0x2f605b80190b6e 0x76e05e82a909ad 0x6ec268824305a5) (w 0x2b1411142fb8b6e 0x2f427981db05f6 0xaa425e8019016e 0x6f401e8ac0816f)))) (q (q (q (w 0x77c6cb40bd8b6e 0x1b020edc2a9097a 0x2f405b81db12fa 0x2f7205bc2a9097a) (w 0x86436440bd8b6e 0x66c1f68bbc83b7 0x16dc25e80b7001e 0x66e0ce87b4816f)) (q (w 0x2b820cec1091579 0xbee15489bd1062 0xbfe06b80df03b5 0xfb6672817913d1) (w 0x135e27f84fd0fa9 0x244449e40b7816e 0xfec1fc861889ff 0x299410d85d087f3))) (q (q (w 0x16c62fe891e8437 0x15bc2e8c40d117d 0x1b0615789028adf 0x862364c4fd1351) (w 0x16dc0de82cf055a 0x10dc13147b58596 0x1e860c387a084c7 0xb8249ec2470cbd)) (q (w 0x12024d4c2df1abe 0x193c308862b087e 0x27a6033806b0c96 0x2a3c41383c708d5) (w 0xda411585da88d7 0x1e94228422b8626 0x25ce14f89728f4b 0x66a4efc9df0335))))) (q (q (q (q (w 0x4343de465b8cb6 0x17ee2fd8a728f7b 0x1a92339c17f0ce5 0x126420b46a58886) (w 0xad661582b4882f 0x1e4224cc3c1124d 0x42464c479184b6 0x248e2a58922924f)) (q (w 0x175217dcd1705f5 0xe3c07d45d58422 0x29ce0368a9a81f7 0x3fa474c0f511d1) (w 0x97404d40ff871e 0x1ff212ec0ad014e 0xbe628e851b05f2 0xe3e25d8cd302b1))) (q (q (w 0x235225dcd591ac1 0x173446c48d58a2e 0xac40a548d98c02 0x2a6e4888af88297) (w 0x13ca55bc3131715 0x9662d2898904b2 0x76a562c60518dd 0x6dc5784ad58022)) (q (w 0x2b8625e85b71a26 0xe5c1cc8c910df5 0x1bee30489708733 0x2bc634688df1161) (w 0x359a2f1c6070bc5 0x2bce096812b01ea 0x19c30e8d6701d5 0xff2075caf300d6)))) (q (q (q (w 0x37416543fd8a6a 0x78e57381e28c3b 0xcfa283c5071845 0xb8422c840704a2) (w 0x22344448c0b19ce 0xe0a19fc0f9053e 0x2aca22cc31f0c16 0x12442564af38182)) (q (w 0x5442ad4af9885e 0x1ca20a8c5a707ba 0x33f4111455b9522 0xafa394c5ad055e) (w 0x2a4614f82df1576 0x1b45fd89c30251 0x10f445d8b7e9387 0x24d649a84ec9177))) (q (q (w 0x25fa55dc18b1a45 0x14346114afd853e 0x2c1e23b84b4960b 0xefe55a85ab077d) (w 0xe2452c89030595 0xf1433b490388b2 0x2c260eb87ba956b 0x2dec1ee800b06c5)) (q (w 0xa62586c4bd0cee 0xe0c11a88c118ea 0x56211ac353070e 0x186426880390366) (w 0xe0e25e85b3071e 0x273c4ea84551991 0x23063018b46871f 0x11cc08384451599)))))) (q (q (q (q (q (w 0x2abe3498aae959b 0xc7c2da860b1205 0x75c30f49038312 0x9141fd853a8c3f) (w 0xc2c1528b78848b 0x22244f382de87f7 0x2ec3f4453b911a 0x223445682e31ad6)) (q (w 0x274c64949e78b8e 0x2a8c3f049d381e6 0x16cc2834aa386da 0x24d62d089348a0f) (w 0x35343978a3b0ee1 0xb43ed85b30fc6 0x1f8423880350ea2 0x16fc55187eb06da))) (q (q (w 0x28ee1b687e108e2 0x2254033825313cd 0x1a0434183ed07f6 0x171c0bc8ce501e2) (w 0x11c466187be93cf 0x1982587c36d0fc2 0x122c47a462b8c56 0x8438e88771627)) (q (w 0x9c40bc80f107f6 0x2c4c43a4b1584ea 0x22b412989451ad6 0x1a4c3488b13912a) (w 0x27ec52383ad1362 0x171c3ee87e7084a 0x3534397833d0a52 0xd43a88b0f0fc6)))) (q (q (q (w 0x1f842388aa30fd6 0x1fbc01687db06da 0xc623eeca3b0bfa 0x22544a78a870182) (w 0x75c64d43198fc6 0x14f44dd85050b82 0x1c6c43b85e50fb2 0x120c44e80890632)) (q (w 0x61c19e87dd095a 0x35343df872f0ee2 0xb43ed8b0f0fc6 0x1fac23880350ea2) (w 0x17f43f785c71546 0xb61b687e11476 0x18201ac3f309a5 0x118c631406191da))) (q (q (w 0x168c39442a7854e 0x11bc27785f88633 0x11cc0868a9286db 0x34e4530823487e7) (w 0x8a42ba42358c0a 0x27a40d442298bb6 0x17961f3896a8353 0x16a016c02d0fd9)) (q (w 0x13ec05e405b883e 0x17342fa40bd897a 0x23d46b586e489f7 0x103643a85e1081a) (w 0x168c4ed826509d5 0x25942e181090b3a 0xd4c2ff830f1782 0xc3e24b85e484cb))))) (q (q (q (q (w 0x13ae0ba89c10fed 0x1ca6618894910ed 0x76a397c67d1651 0x2a6a3a8c111021e) (w 0x26142bd47718926 0x14c02882f08af7 0xa3c29a85688f7f 0xf741a68d5906a2)) (q (w 0xd3632b88f4851f 0x28fa1a8c22f0589 0x141401e45358c16 0x28fa2b4c4bd0b66) (w 0x10f43d247d98c0e 0x1e9618880c1073a 0x19dc071801319d9 0x12f42828d9d08ee))) (q (q (w 0x1e944a883dd152a 0x12f42d985050fb2 0x68c29a87f10fee 0x15a40db802d0076) (w 0x316c45e8b968ad3 0x13440de824c8f4b 0xf744a885390752 0x13c410881dd078a)) (q (w 0x6f625e81e109e6 0x15a457083830ee5 0x16cc30584a7125e 0x2a5423884fd097a) (w 0xd3a0eeca3f0f82 0x7763e081dd0c0e 0x2c220f0c4fd15c1 0xd3c2be847b0632)))) (q (q (q (w 0xc6625e84fd16b2 0x932173c56d05cd 0xa9c4ee447b8a72 0x75c6618c6305ce) (w 0xa9e27e84bd0b66 0x2ad218cc3191985 0x8fc0df83dd0016 0x16cc30c899112a2)) (q (w 0x2a520dfc4fd097a 0x164c5cb456988e2 0xc44578874e8afb 0x28fc253889f0eea) (w 0xea40fc8039001a 0x33b40df83dd07ce 0x1b2427880b7005a 0x12f427e84f303be))) (q (q (w 0x33b20efc535152a 0x227c3b74535883a 0x7e40068a3f094e 0x19dc1ee83e706c6) (w 0xe427e84bd0b66 0x11ea01cc0b7037e 0x2994108824d07ee 0x12f42d981bf0072)) (q (w 0x2a540ef80b709fa 0x15a427e85b31902 0x11dc2b487c903ba 0x171c2714039952a) (w 0x77e3358b96837f 0xa9a01cc7d90071 0x77401c8cb50632 0x118c2f585c28073)))))))) (q (q (q (q (q (q (q (w 0x209c20e856d0756 0x168c50888cd09e6 0x7760eb85050b3e 0x16b4466846305cd) (w 0x7bc2f582eb03f3 0x14142de85c103ae 0xbac0fc82f083df 0x7e628285c103ae)) (q (w 0x16ac1d58421033d 0x7e41348a65119a 0x93628281dd03de 0x323441d8c3310a5) (w 0x18dc3668889115a 0x352442942a78c72 0x10f448642e79076 0x215c4864319873e))) (q (q (w 0x1ac1cf831902d2 0xa9e153812505ce 0xc6640880231015 0x1d6a153c179054d) (w 0xa9c20ec7610046 0x68c1cd80430632 0x46c16680c10166 0x39c25b83ff005e)) (q (w 0x66c1bd825b104e 0x23342d6824d03ae 0x7bc13483ab14ca 0x7742de81f90a7a) (w 0x1aca017c5050072 0x55c68e886918ee 0x1fcc02880a312fa 0x28dc4158a310386)))) (q (q (q (w 0x75c1bd826d0656 0x129c0fc819b04b6 0x16f401683110b82 0x16b4413850503ba) (w 0x14a42e387a48147 0xcac0518843108e 0xb40ee826d03f2 0x28c173875c8147)) (q (w 0xdec01780a38632 0x23342de81d70336 0x7bc0fc826914ca 0x934282803903ba) (w 0x8f41be80a8805f 0xbdc08d41579462 0x2cc0ab82230386 0x80c028807b12fa))) (q (q (w 0x66c0178ccf03fa 0x108c5c285bd03ae 0x23342d688270756 0x7bc0fc826914ca) (w 0xbe282803903ba 0x25f4415803713f1 0x4cc084861f0406 0xbc50e89a30262)) (q (w 0x108c46685ad104e 0x9a41d58a65170a 0x17040eb819b03de 0xbe0ee81f90a0a) (w 0x80c01b80a71055 0x4c4099847f0c3e 0x75c0cd8a1d1346 0x2cc48080a2806f))))) (q (q (q (q (w 0x14142de837b022a 0x7e40cd825b03ae 0x104c20f803703ba 0x7e402f8463078a) (w 0x28e28281dd0b82 0x20ec4218af7108d 0x46e4338022814f 0xc64053843d15be)) (q (w 0x12ec0e182cf060e 0xe5c0d180b302ae 0x28c66781fd13de 0x16f40eb819b006e) (w 0x107c20980e703f2 0x7742e08463078a 0x225c640805f0a0a 0xbc48784f31962))) (q (q (w 0x141401c81d703ba 0xde01187f6805f 0x1dca051c5ff025d 0x11c401b40a794b6) (w 0x171201bc02f0ffa 0x55e01b81318c16 0x70e685899d08a1 0x1dca0eec6270e6d)) (q (w 0x7040ec82191842 0x70c03c818b0402 0x131441c85950e62 0x1c4435686cf0de2) (w 0x26745a081a30e1e 0x14a4402831115ee 0x170c2da85fd005a 0xe43fc85050b82)))) (q (q (q (w 0x200401b81570fe2 0x10cc25a402f805e 0x55e3498bfa806f 0xafa0e1c02f0f81) (w 0x1c3c4d386cf1696 0x1f5c5a0839f0e2a 0x26aa0ecc529190e 0x1abc48b86d10e26)) (q (w 0xe64380876e83df 0x43452f83bf1526 0x16840e1802f0336 0x7bc43441f98b46) (w 0xc4411ec529073e 0x7e425285c2849b 0x9343e48a5f178a 0xbc0ec85a10b46))) (q (q (w 0x1a520ecc1c30622 0x18c039872d073e 0x60c6cd81411616 0x1d3c0ec80c10ede) (w 0x1e220ecc1c3005e 0x16d453a8af70306 0x2bdc3b441f9805a 0x2f640d1830703f2)) (q (w 0xaa42da8957059e 0x198a0fcc02d0b62 0x67410c424d8626 0x7e43a780dd01aa) (w 0xe40ec802d0552 0x1b120cec1c3005e 0x242406e80d5157a 0xadc1548aeb03f2)))))) (q (q (q (q (q (w 0xc1c55c8afe83b3 0x21a438d81ef0fae 0x182c21e839f07d6 0x14a43e18265031a) (w 0x29fc38c829883df 0x168c54f41f98336 0x1c642df81f91ab2 0x1dbc3e1819b0c16)) (q (w 0x4ec082821900e6 0x30469e814117aa 0xe40ec802d03de 0x1d3c0e1819d005e) (w 0xbc3e141d9805e 0x297c3e4419d833a 0x170c2d085a30e9e 0x7640ce860b0b7e))) (q (q (w 0x1d620cec02f0386 0x1f2a0ecc18301b6 0x6760178039033a 0x7be2da860b06e5) (w 0x34ac06081a312ad 0x7e61cf86cd1282 0x674132c4770e9d 0x77c15f419d805e)) (q (w 0x77e18885990b22 0x1ac2134c57d057d 0x14a418880cd03be 0x24da153c7cb0533) (w 0x9b4396842b1282 0x182c0c48a7f1542 0xa9c0cd83070f86 0xbc0e187cb0a52)))) (q (q (q (w 0xb9e0ce80cd0072 0x148c1cf89c9155d 0x182c0c48a610e5a 0xa9c0cd82e70f86) (w 0xe401781c30f96 0x62411a42a7833a 0x66c3e187d705cf 0x68c1838af686f7)) (q (w 0xaa42da8957059e 0xcac57f87c886fb 0x37c17f8be90eae 0x1f2c15487d706fa) (w 0x2c58886c686fb 0x1f244cf8bd9001a 0x1c6c0c3837d1956 0x35340fc872d0c72))) (q (q (w 0xaa408e87cb0f86 0xb42da819b03de 0xbc0e18039054e 0xbc3b7419d833a) (w 0xbe01787d3033a 0x2f5408280730431 0x261a0cec13b0282 0x13c467683dd085a)) (q (w 0x2a6430385010072 0x70e0178a2f0b3e 0x1f5c0eb87bb1531 0x14042cf85a31662) (w 0x7be017860717be 0x2cc42aa85a50be5 0x136c0f7813c83f3 0x2cd408b41ef805e))))) (q (q (q (q (w 0x2b9c01785010c0e 0xc445784117805e 0x1f0c450876e8433 0xa6c3e480e71b4e) (w 0x28bc238859f0ada 0x14040f781171532 0x254c4344117805e 0x1f243a787cb019a)) (q (w 0x70c19585c70a7a 0x1f4455e82ed0fae 0x23844bd84710b46 0x78c01c8a99145e) (w 0x181c4b8802d022e 0x1caa08bc02f0a02 0x1f1c0ee41c382f2 0x1ff400287f10622))) (q (q (w 0x29a0eec5c7005a 0xa4c3ca842d0baa 0x162c2ac80a683df 0x77414981ef0f2a) (w 0x1a2c32089a7115a 0x1fdc43486b30d52 0x342c3e0813d0dbe 0x47401c87f909b6)) (q (w 0xbc2808607022e 0xbc280860712e2 0x1d4c21a87c08073 0xbe01781170072) (w 0x1bea01cc11b108d 0xe43eb40a78a02 0x163c5b986828073 0x14a419a87a518b6)))) (q (q (q (w 0x206454a885314a2 0x1f5c01c84710262 0x1a0c5684117805e 0xec0f2411b920a) (w 0x2aec47182050382 0x11c428280790316 0x1da408d8884827b 0x9dc3a38311027a)) (q (w 0x9b43eb802f0072 0x11c40984117822e 0xe408b88190237 0x61c3c441178fae) (w 0x18e446487470bc6 0x206406683110a46 0x11c408d88530ed2 0x45c4368507086a))) (q (q (w 0x29ca08bc0390fae 0x32243eb413181e2 0x45c016803908e2 0x74c13e81fc8073) (w 0x4f619683fa822f 0x141425e892f03c1 0xcd45bc41dd8b72 0x28041a641e182ea)) (q (w 0xa6e45a803883df 0xba153c1530eb5 0xa9c01c834d916a 0x54c11b437d8a0a) (w 0x54e282837d0cb6 0x8de3ad8ae71085 0x285457385fd01d9 0x8a076c505005e))))))) (q (q (q (q (q (q (w 0x8dc076837d8ec2 0x78608081e081db 0x285c24383b51971 0xb5c00285810082) (w 0x28541be4237853e 0x8a1bec5050bfa 0xdf401c83371262 0xb4017829f087a)) (q (w 0x30455d873886fb 0xcdc1f7820f04ee 0x285423b85fd0072 0xc4401785050eb6) (w 0xdf601680ed06fa 0xe5e3a488250ef9 0xb401c881d005d 0x1d6c412883a8733))) (q (q (w 0xba1ccc3990737 0xeae0168311142e 0xeac06081e10705 0x17f450a875d072e) (w 0xc441be839b0732 0x1414017802d053e 0x3b6076856b02a6 0x1414076892d0839)) (q (w 0x3222076c1530632 0x263a0a9c0ed08e2 0x106a0f0c0ed08e2 0x25b406380cf0492) (w 0x19f4490836902e2 0xe7c391871b0d16 0x136c279853d12d2 0x31e19b82d7000a)))) (q (q (q (w 0x12bc5a086070ec9 0x19d40ba8483112a 0x7144b688e51296 0x167c2d9875d018e) (w 0xc442e3833703c2 0xa7c28280ed08e2 0x31e0178153005a 0x2cc1fa82f702bd)) (q (w 0x280c2f7835b0292 0x17d423e84690226 0x168427685f10956 0x12a4249859d0b3e) (w 0x1d2406380390bfa 0x3b428282d708e2 0x2452063c02f06be 0xec0a081750622))) (q (q (w 0x333c100826d0346 0x19a408381db00ee 0x2e542f4846708d2 0xbc14f80391662) (w 0x336c23a85c30b42 0xee28289430b3e 0x299461484ef12b5 0x1f1c2b78968819f)) (q (w 0x1c8c59f8b9706d2 0x223433e88950d02 0x7144b6894b0cea 0xc442e380cf09e6) (w 0xb5c00284db0cee 0x167c54a802d053e 0xbc19b85dd0a0a 0x168424c803b0c0e))))) (q (q (q (q (w 0x11d44a185c30b3e 0x14140a9802d018e 0x46c3aa403b81da 0x19da063c03b01da) (w 0x11341f540cf819e 0x11a20a9c5291282 0x308424186c5020e 0x71469e87751296)) (q (w 0x33c1a485c709e6 0x2a5457385fd0072 0x126466d803b0b86 0xa7c2cf84750b42) (w 0xbc2828997005a 0x46c07680c71286 0x42c0ed403b81da 0x15cc2a281ee818f))) (q (q (w 0x25cc44a86f1182a 0x21dc294871b0e3e 0x143e787cb0fa6 0x109401c85c705ae) (w 0x334401684830926 0xbc3058a431836 0x1d3c01d874b152a 0x2a42067c4710076)) (q (w 0x1acc33a89a70202 0x2892076c8691282 0x1f401c81810506 0x2f540a08acf116a) (w 0x1dbc07680c1188e 0x66c16b818d0f92 0x16fc2da802d0ad6 0x33c3a7802f0c16)))) (q (q (q (w 0x2a643e940ed8076 0xec13280ed0076 0x1d240c4889e81db 0x38c1b183e107f2) (w 0x25c420480130016 0x16cc25e84fd037a 0xbc16b84770eba 0x1f2a0afc03b0c16)) (q (w 0x33c2b5815f1052 0x5c6076803b0c16 0x7863ae8ae7109d 0xb4030881d0071) (w 0x57c1538971005e 0x5c40f084fd1052 0x186067860b01da 0x1f0a067c03b0e9d))) (q (q (w 0x18401d802f066a 0x14a41cf8a9681db 0x5c626388f482bf 0xec0678ae70fa5) (w 0x31e0638b8083c3 0x2a944cc830707dd 0x504156851500e6 0x60c06d81d917aa)) (q (w 0x1f2c3b785b508ee 0x2a5401d81e1005e 0x4ea0ecc0cf08ee 0x1c540ba867d12ee) (w 0x171c2948a871316 0x1f2c188820f0182 0x11dc54a81d9005a 0x33c076802f03c2)))))) (q (q (q (q (q (w 0x1a43e441d98076 0x1c5413881750206 0x1454387a51316 0x14a43e7831105ae) (w 0x9c402480ae80d3 0x257416f82bd057e 0x19f44d383690ec6 0xa7c16b80050d16)) (q (w 0x123c51a40af8622 0x62c25784b5082a 0x40c41c872c8207 0x1a42e480af0dee) (w 0x20a426d87cf0f96 0x11dc2fe891f005a 0x7840ec8039005e 0x1f0c067803b01da))) (q (q (w 0x2e0201dc03b00c2 0x288a030c0c7020e 0x2642034ca25063a 0x10245ca40af93b2) (w 0x792063c02f05ae 0x2f1c06d863517aa 0x2b52067c02d08ea 0x158419840ed802e)) (q (w 0x6c07641038bee 0xde0c3803681db 0xdc5428a3901d9 0x3044af41d9830e) (w 0x7860af8941060e 0x7960168c890edd 0x7940c381310e59 0xe7c3e9803b005e)))) (q (q (q (w 0xb464484fd0f96 0x1f2c0f087d283cb 0xb464481e509fa 0x109c20083d083c3) (w 0xf6c0f2c6ed0d26 0x18e4075820f8a52 0xbc16b800503c2 0xe7c3e9803b0f9e)) (q (w 0xb464484fd0f96 0x5e40168c890ede 0xb4644803b0f86 0x6f43c9836283c3) (w 0x2c544f34265897a 0x322401d80050f9e 0xe4017833705ae 0x97c3e18c890fa6))) (q (q (w 0xb464481e10b6a 0x2a6401685b515d2 0x97e0788c8e83c3 0x1ae4171851f1815) (w 0x25a4391871d0cfa 0xbc01d80f9066e 0xa0c39787228507 0xec07c833712d2)) (q (w 0x16d45174283805e 0x12f405742a7805a 0xa0c3ba40af89fa 0x3044163889f0ef6) (w 0x2bc009821b0892 0x14d429e83e107f2 0x171c58681bd04ca 0x3204253803903ba))))) (q (q (q (q (w 0xbc16b82a7147e 0x13f40f0802d0b6a 0x782057c1e108e2 0x26bc0b641bd88e2) (w 0x27444c189870f22 0x24c01c855503f2 0x10dc0c382630906 0x181c280803b005e)) (q (w 0x302c690858282db 0x18dc463888910d2 0x10f416b80050c72 0x7860628cca83bb) (w 0xed41d787a910d1 0xec1da858283f3 0x86e01782d7000a 0x1f4c29483650d61))) (q (q (w 0x1e343b7872d02da 0x226409483cd0046 0x7e435786f10436 0xe4421e82d7000a) (w 0xbc01d80f903ba 0x7b411681a882db 0xb5c0028d2b02be 0x21a4065839f0d9a)) (q (w 0x3e422d86b7118e 0x22fc4b441a9887a 0xe42e38093090a 0x14140f38c81048e) (w 0x1426d87d30f0a 0x16d401d802f05ae 0x6a451780c1005a 0x258c463872110d2)))) (q (q (q (w 0x16d40b6845b0d6e 0xec21e80f9005a 0x68c3d6416d805e 0x132c59f829d0182) (w 0x1b3444a86a110d2 0x145c1cf843d118e 0x15ca0d4c51b0a3a 0x1e84258885f084a)) (q (w 0x120c01c81870bfa 0xe4443c89690e7e 0x18e435b86ed0e36 0x147428c87810352) (w 0xb42da816d0a2e 0x5b6017803b01f2 0x5b60b683190f85 0x2504695830714c5))) (q (q (w 0x6a61cf86cd02be 0x18e4107817901d5 0xe7c51788430352 0x140b6883f1016) (w 0x16d401d802f05ae 0x35ac3ff40eb805a 0x1d8c17182df1a42 0x1a0c33a86b70e36)) (q (w 0xd1a0b6c3370b8e 0x35ac0f387210182 0x1a841528663048e 0x94c31983db0332) (w 0x1e2c3be816d112a 0x213c01c85c7066e 0x136c2828a2f1902 0xb42da82d7000a))))))))) (q (q (q (q (q (q (q (q (w 0xbc01d80f91096 0x203441d87cb087a 0x2be0de80af01d6 0x1f2a075c4711015) (w 0x182c51f85b5025e 0x2fbc4e1872c82db 0xc7c4818a590182 0x5b41cf87d30ede)) (q (w 0x29c0cd85b5025e 0xb4057860b147e 0x1f24017803b01f2 0x2bc3058a43025e) (w 0xde2053c02d0b6a 0x26dc16040af8a8a 0x4be064806b13da 0x7d20b6c30912fd))) (q (q (w 0x2214333888d08aa 0x1f220ccc29f111e 0x132408b41bd911e 0x45e10881d304fa) (w 0x29f20eec5ff19f5 0x2724396842501e2 0x1f2c1cf8037096a 0x79c20a8d0483cf)) (q (w 0xec0178189150a 0x46c3b7860b08e2 0x11c430588288237 0x17444b4411b8236) (w 0xe42e388dd0f8e 0x1e14341871b0bf6 0x1df418882990a46 0x1426d87750f02)))) (q (q (q (w 0x29c01d802f05ae 0x89425741e788e2 0x7b4241872883db 0x29c01d802f0c0e) (w 0x19d461841ed88e2 0x7d6406881502a6 0xc4414f81791965 0xbc0f681f5066e)) (q (w 0x7b608d80a70076 0x4c20fac3111965 0x203440a8733073e 0x33431c88c88263) (w 0x5d40fa813083f3 0x40c25781d90656 0xe42fe84930bf6 0xbc053829f03da))) (q (q (w 0x46c0f384710076 0x3c44e141038ad2 0xa4414987391086 0x1f24282811714b6) (w 0xbc15b883b073e 0x334305877b0f46 0x28fc081803b014e 0x11401741178c16)) (q (w 0x202c08dc03b014e 0x304a081c103022e 0x24ca08bc5db0cd6 0x4ac4e68637009a) (w 0x198207ac0f500ce 0x195c2b98579049e 0x241444a86f1064e 0x4c629486750cf2))))) (q (q (q (q (w 0x1e040c481dd0535 0x29c18383111022 0x32a20ecc103005e 0x19f432082e11276) (w 0x2cfc08b87150186 0x147410687cf03b2 0xa7c16b800509b6 0x40c053802f01f2)) (q (w 0xf3c54b41e78076 0x194c4d486750262 0x49c03380090c36 0x14a416b80050256) (w 0xcfa0f6c29f025e 0x22541938a870b22 0x1431c8637120a 0x30c0f641f585ae))) (q (q (w 0x7b607c81f5024e 0x223417082510fd1 0x30c44881270c6e 0x7ba001c29f0006) (w 0xed407a8705084e 0x339c17082511952 0x18dc44a888d1112 0x3e416b80050c72)) (q (w 0x30e14f812f0a52 0x19d409886cd1519 0x2430d86531352 0x4ac09380670576) (w 0xc5418680030186 0x136c09781e703da 0x3e414f82d7000a 0x66c017803b0206)))) (q (q (q (w 0xe29480a70ad6 0x13f4004c0cd071d 0x29c14f87cb097a 0xbc01d810301f2) (w 0x3e414f800880cf 0x141401d8103005e 0x12f4053800300ce 0x29c06689c48013)) (q (w 0xbc01d810301f2 0x1df469c829a8187 0x240618311101a 0x15ac0cd802f00ce) (w 0xe0818003014e 0xec004c1d90331 0x13f4053802f0206 0x66c42587cf097a))) (q (q (w 0x30e1a6810280cf 0xc1c18881dd1019 0x3341a3866f110a 0x3e43e580c30072) (w 0x5d4053819b005e 0x15ac001803b0206 0x1fa40218d8881eb 0xc541868345038a)) (q (w 0x273c0cc896105c2 0x114c14f84db019a 0xbc01d810301f2 0x13f425e87c3014e) (w 0x1dbc1fc8ab0825f 0x4c005836301c6 0x1b2405180c70ac2 0xadc08e80c30072)))))) (q (q (q (q (q (w 0x40c0cd8453014e 0x13f425e85b30076 0x4c290812e8027 0x29c017806701ea) (w 0x40c00181750ad6 0x19bc54840138076 0x10f41f583470cea 0xcfa033c0f9019a)) (q (w 0x12040cc86a9062a 0xb5c00280cd087a 0x29c081803b005e 0xbc00480a38026) (w 0x40c2b5819b014e 0x1f3c05140098076 0xd1c36940098012 0x3e41cf84c5019a))) (q (q (w 0x29c017803b0206 0x2425b80130a52 0xec033802e8013 0x19e3058103014e) (w 0x12bc20a848f01d9 0x19c3e140a3806e 0x14a400485050236 0xe00181750026)) (q (w 0x2384004c0c30071 0xc4469c88148027 0xd1c3e9866f110a 0x3e40098785019a) (w 0xc017803b0206 0x136c00489df014e 0x13b46a189348007 0x4e24980098b3a)))) (q (q (q (w 0xbe0a188af1681 0x241454b844f057d 0x1e5c20088b88073 0xee294894511ea) (w 0x19e305818d0341 0x14a444a89130071 0x22c446f80ba8073 0x30e18880a7867a)) (q (w 0xd2433e87230175 0xcdc3b640c79862 0xa7c19b897e81eb 0x16fc2d985108207) (w 0x1f5a08dc0030b86 0xf2c08d412f9156 0x1043e185c30302 0x1f341d984770f1a))) (q (q (w 0xecc097829f0006 0x27f2097c0030f9a 0xae436686a10ba6 0x22ec22d89e10d6e) (w 0x78c25c839f01ce 0xf7c2d9811b0f96 0x10f423b812f0f82 0xadc00187cd0766)) (q (w 0x1f5c35187d2825f 0x1f3409785fd0c0e 0x19743c7412f8006 0x1f0c3e982531136) (w 0x1f3c3e2860b0c0e 0x22542e380030f9a 0x1adc4b18721123e 0x1f5c03180e708b6))))) (q (q (q (q (w 0x36c5d781410276 0x60c097802d0b6a 0x1f341d9843d08ee 0x4c63b7812f8006) (w 0x25d40ccc1790f85 0x7660c385fd0f1a 0x49c0ec83bd06f5 0x1afc32085dd1566)) (q (w 0xecc21e80f308b6 0x34120ecc0030f9a 0x1cb403f825d0112 0x1254247849d0942) (w 0x244430a839113ea 0x255c15489bd0f86 0xb42da891f06e6 0x19040ec80c1019a))) (q (q (w 0x17f4079845b0d7e 0x1f341d9843d0f1a 0x341203fc74f0006 0x11c451c8a85006e) (w 0x11c40048bc083b3 0x16a44e340098006 0xd4c2fb8a690906 0x1574526876e83bb)) (q (w 0xd4c2bd87cd03ba 0x7763c686090006 0x1af20f1c31f0059 0xe7c1d0866f0c46) (w 0x275c45d8347038e 0x10f4066830d062a 0x3e414f87cf037a 0xb20dec7c90766)))) (q (q (q (w 0x6f401641e780d2 0x1e343b781890d3a 0x1f2a0f6c0030f9a 0x7b43e088ff03ba) (w 0x4c43a741dd8f92 0x220eec7c903ba 0x2630481dd0926 0x1b3429185d913f9)) (q (w 0x7b60c4876e83bb 0x1f04536828f14f1 0x19d46828c310862 0x168c49a81dd091a) (w 0x290c5138a71005a 0x182400187cd0f1a 0x1f2c0f680090fae 0xa943e041f592b2))) (q (q (w 0x95445086a111ea 0x14b435b8bed1246 0x3cc63f85c70ede 0x122421e86b5143e) (w 0x1f140fa87c90766 0x243eb878d0f9e 0x1f2c00187cd0972 0x2a0c68241f592b2)) (q (w 0x29c449a848d041b 0x1d3c09887c9144e 0x7b4001860903ea 0x28145798c5c83db) (w 0x1614016829d063e 0x228432087c1103a 0x287c079876f0d7e 0x182400187cd0f1a))))))) (q (q (q (q (q (q (w 0x11dc3a780090fae 0x260f684710f92 0x7b6001848f0bc9 0x11640348af31495) (w 0x8d43e081bd005a 0x1afc320876f0312 0x3cc1d9843d08b6 0x11dc238874f0f92)) (q (w 0xc3e6878d0236 0x46a034c60b0012 0x6f623880090c16 0x1f5c0de86a30f91) (w 0x1f4c00187cd00d2 0x193c33840098012 0x243ea40698c36 0x1ac0648128837b))) (q (q (w 0x71c0e4862a8193 0x29402a821e8253 0x15602d808713e2 0xb7c2a082a511e9) (w 0xddc0e387630d56 0x10f422d86bf0cfa 0x1f3419a80f90766 0x1f1434087d50006)) (q (w 0x76202dc7d30f9e 0x51c0b541d9830e 0xd9c13680ab012a 0x13a409486430626) (w 0xef459382a500c6 0x10419a89d31602 0x19f434580f902f2 0x302c35f86490c82)))) (q (q (q (w 0x10dc0c3843d0766 0x19041c8872d0ede 0x1f1407c8c0b0d7e 0xecc00487c30f9e) (w 0x1f2421e80030f9a 0x36e06d802c812b 0xaca0a3c2d50059 0xb20b5c3e7092e)) (q (w 0xc8c01641f5855a 0x6be0d7802c841f 0xb210dc2cd0059 0xb3c016421f85a2) (w 0x8b6169802c844b 0xb211ac2cb0059 0xadc071424f90e6 0x37e06f802c81c7))) (q (q (w 0xb206bc0d70059 0x37401640d581aa 0x9462da802c81bb 0xb212ac5b70059) (w 0xaa401641b5836a 0xa0e155802c84cb 0xb2147c31b0059 0x6ec01641b7836e)) (q (w 0xa6e15b83248377 0xb2153c9a10059 0x26b401642a98ace 0xab64ab802c8557) (w 0xb2159c92d0059 0x283c01642b992e2 0xaf6571802c8577 0xb2160cad90059))))) (q (q (q (q (w 0x29d401642c7958e 0xb36560802c8597 0xb2167caad0059 0x159401642d193ea) (w 0xb5658c802c85a7 0xb2171cb890059 0xadc63c42f7980e 0xc66223802c8613)) (q (w 0xb218dcbc70059 0x2024016431d8c6a 0xc8e5b7802c863f 0xb2192c8210059) (w 0xadc68d43279a9e 0xcfe69f802c8663 0xb21a6c40f0059 0x1cec016436591d6))) (q (q (w 0xdce47c802c86cf 0xb20d3c1a70059 0x2a04016437b923e 0xe0e3ef802c86fb) (w 0x5621c7c9970059 0x1ebc0164159856e 0xe66521802c872f 0xb218bc3170059)) (q (w 0xadc46a405d80ba 0xbee17d802c8737 0xb215bc2b705f1 0x1ed401642f985fe) (w 0x2de05b802c85ff 0xb21d5c4650059 0x2c0c01643bf8c3a 0x2f605e802c8797)))) (q (q (q (w 0xb20d4c1a90059 0x22dc437402d8b62 0x34321e7c845079b 0xfc426943dd81b2) (w 0xea1f0c5310b1a 0x6942c982bf0cd6 0xe437686d90daa 0x2954272403b8622)) (q (w 0x197c02586550246 0x1c544d388830e6e 0x9c401d8117172e 0x12e4066852906e2) (w 0x18e434186d5034a 0xe618880390db2 0x12e141828f0459 0x1b5208bc30b0499))) (q (q (w 0x1e82091c315034a 0x225413441a5891e 0x70c3b3424d920a 0x171c0f941c390de) (w 0x20344bc8b3a83e7 0x1f54431802284d3 0x10cc045828c8047 0x26c235877900fa)) (q (w 0x11cc2cd813f188a 0x84422287b9031a 0x20d41588bad042a 0x11cc493407d821a) (w 0x6341f9807d031a 0x1f60118803108a 0x22e0b1816505bd 0x58e1cf86cd169d)))))) (q (q (q (q (q (w 0x21020b2c52f172d 0x2aec39c8215873e 0xa3e06c877a851b 0xa3c0a081830ef5) (w 0x1ce2147c9ff08ee 0x93437688390b96 0xc44294828d0182 0x11dc001883d0f7a)) (q (w 0xb7e21a8843051e 0x19d462682dd0075 0xa34060824d03be 0x206c41f83110a52) (w 0x10d442184b908ee 0x1fdc14f8003107a 0x211441d87c905be 0x22b45ab88f48077))) (q (q (w 0x1b2c1388275084e 0xe7c4fe87e508be 0x14a40efc53f0972 0xc41e881b107e) (w 0xcdc21a88431076 0x1f241288c87108e 0x210c1108b2a851b 0x1ef4132837d05de)) (q (w 0x321c423828d0fee 0xc41e803b04a2 0xee41d8845051e 0x1f2421a80671085) (w 0x202c41d8003107a 0x1dea033c8450076 0xa363e487a31a72 0xec4058067108e)))) (q (q (q (w 0x16cc63387c88077 0xee42284770076 0x502033c1f50449 0xa34405428f81b6) (w 0x3cc07887f6851b 0xb7e180823485bb 0xc062bf86050965 0x25e04b84290141)) (q (w 0x1d3a050c1bb0459 0x1c5450041bb814e 0x8b62e389a7153a 0x32ea1f5c5fd0fad) (w 0x2f821f9c68d067a 0x4340ce813f1516 0x33e06782b50f82 0x1cb423881870376))) (q (q (w 0x64c24d87c90faa 0x1dbc38f86f10a7e 0x2f5417f419d8286 0x6ee23b818301b6) (w 0xccc094806b0055 0x2554590894b0242 0x68c14e82650f82 0x1f143e78235044a)) (q (w 0x58404085b30bba 0x94c391867d115a 0xc2c2e3871b112a 0x1dbc18881bb0e9e) (w 0x1f0c3ea819d060e 0x5bc096402b8286 0x66419e8ce5164e 0xac06082f90086))))) (q (q (q (q (w 0x1a2c2b587c50f9e 0x94c39186490c82 0xc2c2e3871b112a 0x1dbc18881bb0e9e) (w 0x1f0c3ea819d060e 0x2664672402b8286 0x6ec3a7802b030e 0x674183876f0622)) (q (w 0x1c8c34587c30faa 0xda2015c1bd0286 0x10e13a85750462 0x141c3e4843d10e1) (w 0xac3e986b90faa 0xac38e8cae8057 0x2060de87c28057 0x544682402b8056))) (q (q (w 0xc3c2558417029e 0x486249850708e2 0x1f520b7c4db0faa 0xac3eb816f0bfa) (w 0x67606688c882df 0x16a0ddc1310fa9 0x1dbc03f87c1012a 0x115c44481bb0e9e)) (q (w 0x1f2421e87d50766 0x1f5c0de87c302de 0xc3ea402b8056 0xac0dec7cd02df) (w 0x8c62398bc48057 0xf1a129c473137d 0xad62388a470d4a 0xbfe3e283790ae5)))) (q (q (q (w 0x1f0c19e876b0dd5 0x61c3b743338012 0x1cb42128369895a 0x122c199849b05fe) (w 0x1f5400484710f86 0x1f3429f802b0906 0xad468242ff82de 0x1cb41b48433085e)) (q (w 0x2423887c30936 0x2d5c38f86f10faa 0x120c1a187cd0a7e 0x664138892a86d3) (w 0x5bc3e680090f86 0x1cb4129874f0faa 0xd2c24184250856 0xac0b7836905fe))) (q (q (w 0xccc13885768333 0x6643ea80090f86 0xac29f836905fe 0x28320ccc16f0f9a) (w 0x169c23384ab02a2 0x1f4c28387d482a3 0x17f409041998332 0x1f540cc87d702de)) (q (w 0x302c444805a8243 0x1dbc03f87c1012a 0x10f41d981bb0e9e 0x1f0c00187cd0f92) (w 0x16e09087d50012 0x1f2402d84890fad 0xad2015c02b0242 0x11ba02dc00307ce)))))))) (q (q (q (q (q (q (w 0x10ea04ac445021e 0x48629f85911916 0xc28884710575 0x5be3ea802b0ad6) (w 0x60c0ec80cf07d5 0xa64420874f0e5a 0x1f343e5839f08e2 0x243e1802b0006)) (q (w 0xdea004c16f0faa 0x243e9860708e2 0x181c538820c819f 0x11c402d80090fa6) (w 0x1f2c0ee81f882df 0x60c3a780cf0056 0x181c0ec872d02de 0x6f43ea80090fa6))) (q (q (w 0x101411d40098102 0x1a5c36e886907aa 0x12e435b86bb118e 0xe8c43040818766) (w 0x1f5c24283db0cb2 0x2dfc3d987c100fe 0x1d3c0408c0b08ae 0x1f3c1cf812f0766)) (q (w 0x1f3425c843d0f8a 0x243e487d50006 0x34a2004c02b0f96 0x1dba015c27104ea) (w 0x1fe13e80098012 0x2112040c8c31089 0x12343bc40cf97ca 0x5be5828008825f)))) (q (q (q (w 0x2cb20ccc1b50469 0xd341754195832a 0xc6400441bb84ca 0x6ce0d98008837b) (w 0x1d6a0ecc5090011 0x29043af87650d46 0x1d9c00188ff0b66 0x1d220fcc3530ed2)) (q (w 0x1d22106c1a10312 0x1d7c10687651142 0x1d743a680030c16 0xd4c3b481f90ece) (w 0x137c138861683f3 0xcfc004423b89c2 0x75e0eb800884a7 0x9f624986290011))) (q (q (w 0x576279815d09e9 0x646239818d0321 0x21ba15ac0790011 0x211215dc8451336) (w 0x178217fc4731b4e 0x334483431991e2 0xcfe2158a088667 0x22026c04d07a9)) (q (w 0x6d400443698a06 0x816102800886f7 0x220ccc1990011 0x64601d80dd0322) (w 0x240ed83650039 0xc6e239818d0636 0xc6a1b2c1af0011 0x220c8c03b0322))))) (q (q (q (q (w 0xc6e09f807180e2 0x221d1c50b0011 0x16b411241b7836e 0xa141c443c78b3e) (w 0x11cc18d42858c1a 0xec0c8810b031a 0x19603287aa8323 0x7d606a81f5043d)) (q (w 0x19a1f3c4751985 0xc743a2406781aa 0xfd608682c687d7 0xfe6083810b1069) (w 0x22182c2830609 0x74c00441fb83f6 0x66606e819883a7 0xfee2ce85a90449))) (q (q (w 0x22011c0230321 0x330c00441919946 0xc9619280088803 0x22204c91b09cd) (w 0x1914004440f886a 0x8e1d58022882b 0x1943bf80290011 0xeae00185ff023a)) (q (w 0x1941a780290ef9 0x106e2ff811d0006 0x10d41cf8bf10f09 0x19400480290836) (w 0x1b342ff811d0006 0x306c24188710d6e 0x282a014c43d0756 0x12243be839f13e6)))) (q (q (q (w 0x2c1c2d185b3084a 0x1dcc3c483b307be 0x4c21d5c0030efe 0x1c840a18801086a) (w 0x10f4244887112c6 0xa440280030ff6 0x2bb46c1811a8263 0xc03283ab0262)) (q (w 0x19623b8029023a 0x1dfc3c481a10ef9 0x182c0c680648263 0x21b4179885280cb) (w 0x1adc21a83a50d9a 0x182c1d988b30012 0xa4001885d08ee 0x22d4032402980ca))) (q (q (w 0x2ee40e040298052 0xf9c0044065820e 0xec23a841485e7 0x2b2c66243a58052) (w 0x1943c48c2103b6 0x2e7c2d08003031a 0xec23a860b0236 0x11d400180130052)) (q (w 0xa401d860b173e 0xa401d8475082a 0xc083866c8027 0x42c662406588ea) (w 0x76c61087848237 0x19423a818d0236 0xe94014803b0012 0x76c61081308757)))))) (q (q (q (q (q (w 0xc0c6860b0236 0xe9400985dd08ea 0x1304014803b00ca 0x2902009c3ab0012) (w 0x4c600188490b66 0x46c3618c210ef9 0x474179840b0a22 0x1941d284750006)) (q (w 0x634014803b0026 0xa610080088027 0x46e2f988ef1431 0xaaa100c0031079) (w 0x99464182eb039e 0x83c0438160874b 0x1bfc05c83048757 0xeac12783fb0446))) (q (q (w 0x6ec0a383a5039e 0x2e63a48327069a 0x244414481af0f3d 0x2e40ea806f05d6) (w 0x9940bd87250012 0x2e61af803f02ea 0x3443bd810d154d 0x8440d783670f02)) (q (w 0x1e1a0d7c07902ea 0x69e0d381b5055a 0xf9414a8059192d 0x69a0ddc07903b6) (w 0xbac08281bb01ba 0x9940d789110582 0x2e41cb835f007e 0xba41d28786834f)))) (q (q (q (w 0xefc09b82ad1b46 0x99406e81b500ee 0x9443c341af82ea 0x3540a382fb069a) (w 0xd7c0d786a7020a 0xd7c01f81a7072e 0x20d201fc0090172 0x5e401f40b987d6)) (q (w 0x24421883fc807f 0x37406a801c8123 0x6be23b8786834f 0x5ec00e80730e4d) (w 0x4ec5ea8141020a 0x133c177401d82ea 0x6bc00e81a71b3e 0x1d1200ec17504ca))) (q (q (w 0x36c6cd807902f6 0x2e203cc009003a 0x76a05cc17502f6 0x994128837d0596) (w 0x42408281330172 0x21ba03cc17500f2 0x504073847705fe 0x7406d8079026e)) (q (w 0xc8a00ec03f02ea 0x2a3c004407984a2 0x1a8c3af40b984ca 0xc9c1e541338006) (w 0x4cc3ad81110ea2 0x1da40048d530eca 0xfc467825102f2 0x7540044133803a))))) (q (q (q (w 0x1e4177832702eb 0x7401f82650ece 0x217200ec1790266 0xfe436885317e2) (w 0x22ec004834f1339 0xc3fd860b01e6 0x11c43a987f7019a 0x2203cc80308ee)) (q (w 0x1434004413383fe 0x6be02b8266834f 0xe6a0dac5fd03d9 0x11dc01641bb8a3a) (w 0x1ce03983dc805b 0x29820a7c003029d 0x18043b84185830a 0x1860cd806083ab))) (q (w 0xcea0f6c1791849 0xc28941ff8a9a 0x99e28b86e4849f 0x2ba051c1870145) (w 0xc4412640af8a8e 0xb0643d84fa849b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,1491011),(3,11437553318590417354774),(4,168),(8,119860593524869),(9,16711688345),(11,119860593524871),(13,119860593524883),(14,100609676443681),(16,69952773377026010453851045877095014422),(17,12953264180),(20,127554490237064),(21,34156065465173959791583281),(22,140204443902004),(23,4685981958111746572348),(26,8560320689428623818916),(27,1153040265621250193),(28,2292174759634533653177221679153177),(29,14362550358),(30,9003056068993060470933),(31,107603769972681810709037124),(32,391851654850732082),(33,111232981829720293580980269),(34,35737819324441),(35,99143944944950097314693188),(37,9002853371271070253108),(38,1477218063790178311),(42,69520577224711166858862737),(44,13825794191),(45,16711901399),(46,1148524020133584948),(48,72544072572557683256926340),(50,136903627317395),(51,1098981673440272436),(52,6247229765881876970824748008259588),(56,10268778631),(57,7231862353554964619397),(60,977387234225733685),(62,136352395108406),(63,12953460911),(64,139654621478967),(65,8458428361137165939681114902822917),(69,1396146124410331163),(70,65892840463109055501713541),(71,112710479192197),(72,1085480223292891293),(73,4685896380920317272089),(74,999917328065290387),(75,10035384578061885341704),(80,73752924452052736723288116),(81,9445881515600162037905),(83,4685981958109330374681),(87,4685981962510329724986),(88,129660319644891343849947155),(90,233650919079944),(91,127008962437172),(92,118209782014004),(93,1720444884228038718),(94,1085494519158644788),(95,7748474768760792842387),(97,4685981958109330317337),(99,4685981958108659228697),(100,1261037034399776773),(103,12618689956779578343446),(104,92915846799412),(106,84122639949876),(107,86321663205428),(109,86321931657268),(110,84122639835188),(111,86321663090740),(112,19647332235236435579535368),(113,684629066775560245),(114,4685981958111746310192),(116,262463238002884740209696759812),(117,1121515617112473664),(118,131956026753228),(122,4685765758938131988502),(123,3800421137435417001991),(125,1788117074863382532),(126,9150062489953557209141),(127,12618050379660719734788),(129,38385793119740276307656724),(139,1842030526073380910),(140,4685981958111746310204),(141,53174312759680156535453295225940221984),(143,5192774756585937829556234781638676),(144,945894396844847822923050573907),(145,508963389520125997),(148,2150190453584585946951140925186069),(151,1117015317564473548),(152,1121514517668085860),(153,1044931881714614408),(154,5192925804921273141655913438265520),(158,292766415063351318),(161,1720444884228038750),(163,104465886789684),(165,8080498149338322731155),(167,77380661420850671200747726),(168,77380513756811244093505751),(169,229255758520373),(170,1751958533525987372),(171,1873559571956703249),(172,58034785742125818446970933),(174,77077581330138584218648710),(175,229255758520380),(177,229254952886308),(178,940944446607983952301572661292),(179,1261060126694121492),(180,7181353014),(181,1148544363515281623),(182,19647332230744382502076436),(183,136905574195415),(184,7220800292717316029968392718336046),(185,708186935209787489520722264078),(186,12282290311),(192,77380661164105355031191705),(194,9445602261083559796881),(200,140204444647665),(201,572019281996005463),(202,38387896287281850947977286),(203,548888),(204,103364361756724),(205,1966243),(206,1261043633348616209),(207,1121518367436062918),(208,77378373619194486019907685),(210,1148550410828750993),(211,16712081641),(212,229255758520372),(213,1315106070263595045),(214,1315106069726666756),(215,113262516691087),(217,15369347237),(218,140204444614875),(219,15369281588),(221,208920095055925),(222,125906363514932),(223,572016530666463257),(224,972865490711109768),(225,628948498966022859168418275348),(229,1324087980348203014),(230,1324114368627269638),(233,15503581351),(234,9408924963311849930914),(235,15503646887),(236,16175145189),(237,131951194325124),(238,1878057676240756761),(239,2576145826757548943048333643489342),(240,32039412209114492530900996),(241,106115556941876),(242,1873559574641500228),(243,77380661164097658315481140),(246,1441187618577842201),(247,7707617740913359772144672207970350),(249,115457101710098858074652716),(250,1098968479300739124),(252,869299743725125656),(253,96768164659336),(255,4686022490508392587311),(256,136903559790678),(258,127555161325704),(259,2951785314162053398536),(262,633883636393293324295730929688),(263,103915459944500),(265,1720444884026351671),(266,508963389520224273),(267,314473646385412919117069566022),(268,572004985794371609),(269,1098981675118133300),(270,279806488290705078612448911406),(271,1098976176620339252),(272,13245334264205454123073),(273,102266259734690),(274,1098981675118002228),(275,1387137825576951828),(276,114861530216529306156105773),(277,14020966714974589665325),(278,6267579038454557812828408998535221),(280,999917328870596761),(281,9003042556542897758381),(282,103365100077108),(283,3911101592532161060917),(285,487303127007551872439725161050508355837996),(286,508962289069031444),(290,15906668685),(293,1396146124343336982),(294,1878060422603907092),(295,72544330867513709645316279),(296,16712114228),(297,125906699345972),(298,16443547700),(300,631425288912419899384035377314),(301,105016045478050),(302,62871743399174749788635270),(303,1261043633482833928),(304,20937612818534210665086773302172762120),(305,1153054010657448081),(306,12282388532),(307,4132561619851139366956),(308,13135108706756941594688),(309,16040190086),(311,175926222905361),(313,262466864817246087142086918161),(317,33853833920188962826453008),(318,1148550411634532514),(321,12550823988),(322,1085473625686270112),(326,140202094542912),(327,7969714102104837128244),(331,1085498367919267985),(332,508962287592579097),(333,864795044787617845),(339,1098981675453677620),(340,1121499673590530100),(341,851275997957562420),(342,1121496923536261172),(345,136904768167988),(346,10268844169),(347,1878101107352944693),(348,140754200363060),(349,9372063008610239520862),(350,1148524020133707828),(352,77380661294733385805430946),(355,100617059221556),(356,3468379732013882802201),(357,73752444791660927054290996),(358,1031422181135917108),(359,124807187562548),(360,104465886666804),(361,1031424931592904756),(362,1121499673254731828),(364,7748766872050630666602403057819699),(365,124825649622825273462874167),(366,117659958190103),(367,8855504620653464682548),(369,968358592548855860),(371,9408920447617594572957),(377,136904567349401),(378,1535784103621296196),(379,1031422181739896884),(380,1080950232232017972),(381,9002875899714097807412),(384,77078171558385052238225568),(385,72845344589573134576918664),(388,105565801275445),(391,9445881515601102069975),(395,75262753538477518205648948),(396,38387896287285699708321854),(397,972865490711134343),(398,7969714099905276977204),(399,1031424930250530868),(401,9372044968368912105524),(402,869298644213579828),(404,1878038432035807257),(408,1080947480969256981),(409,2213848007115335213078),(415,1657386792527601681),(416,32643395485580735895830550),(419,1932092070575652884),(424,11363685274753373151252),(432,3984951637365066612804),(433,73753330478608783041462404),(434,11611185204),(435,6420205617060791918644),(436,16175145191),(438,5172633488774476053746941877870742),(441,1098981673708707892),(442,115465993148859566883962927),(443,3800421130838347137049),(444,4169455095903125192750),(445,11074052148),(447,58337681351883070110957725),(449,707149264204136500),(450,633883637795466583818462560413),(453,80273342496835),(455,1121523864993734708),(456,1261043631469543441),(458,15302434948),(460,136903627644980),(465,16712016101),(467,15302492357),(468,13691822212),(475,1612349146650828807),(477,9150611971991600250900),(478,1261055728781828116),(482,117661570228358),(483,124807187431476),(486,139654621216855),(487,139654621479094),(489,1477288985042141192),(493,224307486244930),(496,77380144830940816575168676),(497,136349105791001),(500,4685981958111746375745),(502,4685765755087962161160),(503,38387564191824435174891568),(505,572004985794428960),(506,968374536943902772),(508,1117010915356762244),(512,16711983320),(514,13209345994085242626116),(516,1022593785491953438311590846534),(518,63473212966839713418678054026903765036),(519,16712081561),(520,128452427041132916653998094),(522,136905372664001),(523,9445881502405955821775),(524,7637744768020833730696),(544,1540282755445891091),(558,38387564200831634429632560),(559,34156213174253781957345348),(560,38387564200831634563891248),(589,1657386792661819409),(593,77380661380308926557970608),(607,572004986935361601),(609,69825901289537),(614,13208440776058034995287),(617,1062977070777794724),(619,15638257893),(620,1387163115082653716),(628,1787965337627672585),(629,64684246689374855890378777),(637,1153061707239350462),(639,9408681751339047633058),(643,136905372770519),(647,1873557925038669911),(657,1878056573977665561),(658,477424446085414918),(667,73753035317191154129543332),(668,131957301805228),(669,15237402456538739040278),(673,15089733919008555704326),(676,119687825583426245176467500),(679,13503521126143398363182),(680,9445602264932655841437),(681,13503584176538181550126),(685,38387896201692564689485856),(696,188023401275447),(703,140204377366732),(708,124833028320454756947910681),(727,999917878962077875),(733,38387896273771049448300582),(747,4021741525127057809414),(751,4685981961959567392816),(758,1022569605905532871670086443017),(776,1751936540138848260),(777,1396185707164516377),(779,32039153918684608174850087),(781,1823994134176776196),(784,126033542186047456325828627),(785,1751958533056086060),(786,231452566929416),(790,3350797),(791,3481873),(792,216061149036610),(793,222658218803266),(797,3449113),(799,3514649),(800,3547417),(803,3514655),(806,3252517),(808,76775645027646455489609894),(810,3252519),(811,208914457518133),(815,1783483730447679532),(816,1819512527466643500),(825,846763051877277829),(830,3547447),(831,1148550411701747919),(837,3547457),(838,210015244443713),(839,3252551),(843,3481929),(844,3514697),(845,314470926228545305310361141292),(847,217710416478274),(849,69826572509271),(850,120411020517511),(858,486445391383609431),(860,3449175),(864,860288146155643045),(865,1026900988382969956),(866,864771401797632064),(870,3416421),(872,3481957),(875,18135842811238431282331656),(877,3449191),(878,3481959),(880,227057674731575),(888,3481969),(889,963850593599782998),(892,1860053722890649650),(894,1035908187637710950),(895,684627416702812184),(897,1720444884228038711),(899,1040435979809554582),(901,1715933587817988144),(902,73751227189444172354920472),(907,3137845),(916,572008833413980185),(922,100616455241875),(928,228706942115905),(936,1080982120351064196),(945,1441214007528112173),(950,2398355982999265476630),(956,136354073264332),(961,279806488290705078612448911404),(967,38387305833825161903071276),(968,77380144830929270763659426),(971,4169464116846275280940),(972,8892375605650314879142),(973,118209782268051),(974,1116993323170717828),(976,1148550411030077585),(979,14056914439506230026321),(984,7674566190327676338225),(987,8781695141208057888974),(991,104465886683271),(1010,38387564223370526038982704),(1018,1148538315932745878),(1033,1148548761762930878),(1038,69824827285557),(1046,69824827342870),(1048,9408663734191759048854),(1050,136349240836228),(1052,1657386792057839633),(1056,4169428086949878964241),(1062,1612356293946564646),(1067,477427195468365828),(1074,1711434935388610605),(1076,186923755429908),(1082,210015244501054),(1084,188022797295638),(1085,1148524020670759074),(1086,7748727289405614060789395989651518),(1087,963853893275656326),(1088,28412966809682178847457288),(1089,1387141674538803225),(1091,1878063173933506628),(1092,3383639),(1093,1918569482702643314692),(1094,3383607),(1095,3210048753788418170905),(1096,18740379584583234373206036),(1097,2287643992258695602198),(1098,3416445),(1099,1071984270166614182),(1100,10330568524683647590420),(1101,14093884496544566927422),(1104,1085473625350619293),(1105,1265563178176757782),(1106,136349105725449),(1107,391841756427231236),(1108,8707908163812231250052),(1109,572004986129932341),(1110,3383679),(1112,1441221704109490201),(1113,188022327394359),(1114,8523538487),(1117,463918594938552340),(1120,77077913376038258994585776),(1122,571990141716307993),(1123,3416405),(1125,4685981958109665935398),(1127,136349642924065),(1128,210015244632158),(1129,1022608294668062850242652594198),(1131,210015244632126),(1132,140203907670235),(1133,1144002826306830352),(1134,1720444882952658999),(1138,38385793119740276106379296),(1139,136354073288849),(1140,3800277004653611393031),(1145,13208440776058035019863),(1146,3911061060685136248876),(1147,864796144500654254),(1149,104465886789779),(1150,14093884491596093440062),(1151,136905372770497),(1154,3416373),(1157,17114800343),(1160,1148522920622260386),(1163,3514709),(1164,11843233081519421972505),(1165,3383655),(1166,2941285),(1168,1878038432035807252),(1170,4685981961960037007408),(1171,7969961814378463568007),(1172,1126021967331434643),(1178,9039940546092263465166),(1180,3121463),(1181,1261029338288168967),(1182,1783521666820161580),(1183,7969714102104837128325),(1184,229255758520340),(1187,3449161),(1190,15089945617330784911409),(1200,3210012722242485690388),(1201,3514711),(1203,126035018141776923609833493),(1204,14093884496544365289527),(1207,186923621056532),(1212,125357211033664),(1216,633898146676441616215547707565),(1217,9445818464106941382829),(1219,77380144857964065150599372),(1220,1148555905367113890),(1221,4501491978483175751712),(1222,28412966863738020437475350),(1225,140754200436965),(1226,1387141674538803220),(1234,9003042556540749717573),(1235,3547445),(1241,19647258394216945212899348),(1242,105565935550637),(1244,2924873),(1248,571987392802848793),(1250,18135916674775919785852948),(1253,2398324448454615703560),(1255,1400667314545934356),(1256,9408924972660920287408),(1258,3210048751038095368212),(1259,26297162157928486757777430),(1265,19647332181193240051105812),(1266,1396151622304055321),(1269,134702926586006),(1275,4685981957011295182908),(1278,195720318345317),(1280,1711434936193818669),(1283,96718234826099057001496593),(1289,4685981960860659859504),(1292,9445818464106941358256),(1293,4685765758937125298184),(1296,15237506057473788264470),(1299,140754200461527),(1300,1477242804882251784),(1301,23892623467),(1302,3137893),(1305,1044962122512515238),(1310,228703787843592),(1312,136905573982401),(1314,9408884439714182652111),(1316,1117010917370028164),(1319,314468810017979600958149599278),(1320,139653278580805),(1321,12544812896396155289620),(1323,33249260460539738727956502),(1325,9445602257236074447005),(1326,24181099080591836279111688),(1331,3984951637364395507720),(1333,1657386792662171727),(1335,1315079681447600149),(1339,140748226551889),(1341,1391682112034029630),(1343,77378373722804218773110941),(1347,1711434936194211900),(1348,4685981958111746515009),(1349,7969961814377993674887),(1353,972865490711134341),(1357,77380661380303427321823394),(1360,77378373745326065200660625),(1364,1080981565830127687),(1365,1044962122310688903),(1371,1441187617906565137),(1375,1144019871287713966),(1377,70126220757660547287163015),(1378,1148539964730384541),(1380,1612349146651205670),(1382,140202162200723),(1384,1441187618913443865),(1385,1044962119425319062),(1387,1396163717603188789),(1389,8892123365033083240584),(1390,1612345298226176038),(1391,572004986935320598),(1394,38387564200843730533793814),(1399,38387453520385336395939878),(1400,572004985794428953),(1402,210022761750655),(1404,972895730904858769),(1405,93701196901639459355156502),(1406,19647332235249081842401300),(1417,69294386229928694400431476942760845374),(1419,6493974569610130817105),(1423,3023129),(1424,1396149973036507155),(1427,153933775577107),(1434,140754200363223),(1435,1396149973036711961),(1440,1711437684973281340),(1441,1720444884831576111),(1442,1612345298225864751),(1448,175926223003680),(1454,1148548762098712766),(1455,19647332235236435579551764),(1456,9408924967160811716770),(1460,2941239),(1461,1445738495661514760),(1462,1616826354777866278),(1471,1540287703248683030),(1475,1396151622304153625),(1494,869295345343234198),(1495,140204444647640),(1496,227056332455986),(1498,7969961814378463568020),(1500,8486475169637499846793),(1503,140204444524697),(1505,140751448309855),(1512,1612350795918622799),(1514,972865490711117959),(1528,1603343596663906372),(1530,38387896287284599861264464),(1533,1477242804748099601),(1541,12617964804669589348377),(1545,1387141674270367764),(1556,1144046262788145329),(1560,1396185707164639257),(1565,9408924972660920205478),(1566,140202431103130),(1572,26297162157915840696205332),(1573,3210048751039504711705),(1578,188022327492615),(1583,140204444623077),(1590,15237433991081979469849),(1600,140204444647656),(1603,140204444647577),(1606,195719848542244),(1609,1261055728781828104),(1615,1116979029519540358),(1621,140204444647639),(1624,8781695141205171814550),(1630,1319590975911280644),(1649,9445881521099398504638),(1650,1441221704109391897),(1652,1540300897388216345),(1655,9445881521098123124919),(1663,8892375604548789969060),(1676,1603338098971279396),(1680,1540278906819895303),(1694,10805780544),(1700,69824827367449),(1701,77075773193358563994927127),(1702,508962287592349713),(1708,869299743725289634),(1713,8744211608381459824648),(1715,1842008533156143110),(1717,14093884496544566591535),(1719,8195039380925048233420940357673013),(1724,9150233641035464450073),(1735,228703116754952),(1748,83021651435585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259a17fc0cd12c1 0x12e4182c9fd0ba6 0x1304515800901a2 0x1adc3668d191176) (w 0x3461cf843d16fe 0x22143c2870011 0xa2c00442898512 0x6c60d880088517)) (q (w 0x22148c2910011 0xa5400442938526 0xa061408008852b 0x2213fc27f0011) (w 0x1d4004407780ee 0x1be037800880eb 0x220f8c1f10011 0x74400441cf839e))) (q (q (w 0x6e60dc800883a3 0x220fbc1f70011 0x7ac00441e983d2 0x7f60fe800883d7) (w 0x1032004c2030011 0x75c27a42038a2e 0xcee6ac837e864f 0x12e456e891d1919)) (q (w 0x20d420781da869b 0x69c3038b34869f 0xdfe41a81db06fb 0x1b0c1cbc0f301a1) (w 0x1bcc1a786ff11fe 0x76c00186fd06fe 0xd3c02286fe8737 0x1aa42f68d8e874b)))) (q (q (q (w 0xe7c0ee83b30757 0x264c36188690972 0xe6c3628607074a 0x76c1c580030dfa) (w 0x1bfc1bf86f3019a 0x3421a7c835069e 0x69c15c438b81f2 0xe6e1a781db0c0e)) (q (w 0xe9630381a70b85 0x9ea1cdc39b1069 0xf2e43283bf9686 0xf7614a818715b5) (w 0xc42a43df810a 0x4c40743e590c6 0x88a1f3c0030ebe 0xe6a1f5c28b0502))) (q (q (w 0x1dc03881f10e6a 0x4be248812e83e3 0x35641e2805f0e0d 0x229451443c5864e) (w 0x150453543fb8e8a 0x102e0ba82ea87fb 0x13e056804f0151 0x1036302860b079d)) (q (w 0x70409f81090735 0x704038839a8383 0x73c043833a8383 0xcee14881fb015a) (w 0x21f220dc0871ab1 0xbc4177832b0b5a 0x22240eb88d301ce 0x34c1cd441d915a))))) (q (q (q (q (w 0x2ed45498927083f 0x5d408882f08843 0x10d656986508847 0x107a21dc2b5027d) (w 0x43409f813b1516 0xd4e1a98386883f 0x42608481050735 0x2bf205fc149017d)) (q (w 0xd0c30b4149866a 0x137c27080bb06ea 0x14fc36c86ed0e36 0x48437c44478b8e) (w 0xb32090c91b115a 0xa5418140dd81ba 0x112608080d0859b 0xbc417786c10011))) (q (q (w 0xbc40e78222889b 0xabe4188911055e 0x8b2227c78f08c1 0xda400444558a7e) (w 0xc344ca400983ae 0x7dc0fa839a88af 0x28ca0fbc07100ee 0xb4222cc1d709ae)) (q (w 0xdec1b2839b1222 0x1136226802885a3 0x116e175825b03f9 0x2d7c4d983390439) (w 0xccc06684870542 0x87618880f30592 0x812164c3651ab1 0x744029822306ca)))) (q (q (q (w 0x7461b281fc80a7 0x1e62199c0f11125 0x27f219cc36903a6 0xa2c2c644618d9a) (w 0x962231c1d90a66 0x9662aa89d11306 0x14da0f3c18f03cd 0x3b42b082230366)) (q (w 0x13ec2fb859d0b9e 0x66e25e819b0bea 0x7f21c2c1890709 0x441cd405380a6) (w 0x10b4008c01b002e 0xa4c4608a19002f 0x6e2aa88d906d2 0xc941c082c9054d))) (q (q (w 0x1dc1a742a78526 0x8fc10242c980e2 0xac4164423f8472 0x41406a82fa8703) (w 0x99416581c085f7 0xb2e4a683da8383 0x11960d6864d0dc5 0x14c10280770735)) (q (w 0x36c1b3804b0502 0x6dc12a81f503b2 0x14e4b784e08097 0x2ac044809901d9) (w 0x10bc0764099809e 0x3a204cc0990866 0x592055c27500d6 0x10b425140e988ca)))))) (q (q (q (q (q (w 0x7640db83e10022 0x7140fe41658c02 0xa061a288f484eb 0xa3a1a2c5331151) (w 0x541cd428f8306 0x7ea007c019001e 0x154200ac2e904b6 0x660c4838700fe)) (q (w 0x13cc27a83c304d5 0x17c226405980b2 0x135c519815d1556 0x2203fc1d7097a) (w 0x4141ab82c907d6 0x75c44b8cb105d6 0x38a1e1c55506d2 0x58403a85cd1252))) (q (q (w 0x10cc04380a501da 0xf41fb82de81c7 0x6dc12a84d109aa 0x87a16fc4bd09ae) (w 0xce401e82230506 0x12f405e81b704aa 0x2c5a05ec369001e 0xa0e2ba857304da)) (q (w 0xd5c48883eb03a1 0xda413281d705d6 0x95410780a083a3 0x83e167803c8143) (w 0xb3e3f880230ea5 0x1d7219cc10d028d 0x76a1abc80d0046 0x4ca037c06f00ea)))) (q (q (q (w 0x2920edc1b703b2 0x180c1a940a58512 0x9f6007827c86a7 0xd3e3a888fb069d) (w 0x5a21f5c1d71875 0x119628e851912d2 0x28aa0b6c2a102d9 0x16f2232c465145a)) (q (w 0x1082233c5b30746 0x53a234c10d08ea 0x124c255841702a2 0x3a20a7c5fd036a) (w 0x109c1bc40e98742 0x54629f8a130bbe 0x105e21784330021 0x1a0429588ad0405))) (q (q (w 0x24141a881f28407 0x5b43408683115a 0x5e419e81bf1162 0xc4441783310eca) (w 0xcc619e811883e7 0x7cc20080c30eba 0x14a410140c38622 0xcf40df88b102da)) (q (w 0x1d7c42c80cd02f2 0xc2e380c31046 0x30e1be84710622 0x53e2388003029d) (w 0x100442e803910a5 0x20dc3b4886702f2 0xdf4061814f10da 0xdfa01cc4710006))))) (q (q (q (q (w 0x4fc0a0810b01b2 0xe40c180650592 0xcc43be406588e2 0xc443bf87890f0a) (w 0xe4485840f05e6 0xe6a01cc00300ca 0x61c20c8099010a 0x224008406580de)) (q (w 0x61c4738065015a 0x148c133406580de 0x1a0c48282c5045e 0x70c0df88b10916) (w 0x1d9c06688330ad6 0x1be01c83110bba 0x1a0405788ad11ad 0xcf40df88b102da))) (q (q (w 0xc44037886b119e 0xe43b380cd1066 0xe740ec8cfe80df 0x1b5c19488510346) (w 0x200c0ea831103ba 0x18e413e885b008a 0x1e843a288a5033a 0x3c2498767019a)) (q (w 0x49c055812c8133 0x1a0c31c836b06e2 0x5540778b5e8157 0xa8c0d6864b0c22) (w 0xafc162852b0742 0x2ac482824d0652 0x33441988630532 0x26443583110ece)))) (q (q (q (w 0xe4037886f119e 0x1d140bd855a80df 0x26415a82cc8133 0x4bc43785c7067a) (w 0xc440c184830926 0x12424585d68133 0x239407a898b0ab6 0x8c4401829f0206)) (q (w 0x171c19e844302f6 0x10dc43787790e8a 0x12b4300842d0862 0x20cc1888099095e) (w 0xe4037818308e6 0x60c239843a8093 0x1bc097808f07f2 0x1b8434040998072))) (q (q (w 0x9dc20f880306de 0xcf404c874502f6 0x124c097886f011e 0x1bc0c184730906) (w 0x26601c804910d6 0x183a055c10d0841 0x12bc024835f0bba 0x1bc23981830132)) (q (w 0x26c05240af8072 0x19cc04283090536 0x5ac352814d00c2 0x2be44738443187a) (w 0xb242398183095a 0x39c3b64061959a 0x5ec0a480c10272 0xb2418880610e8a))))))) (q (q (q (q (q (q (w 0x2bc19a886f159a 0x12404c80ab1006 0xd7c03784730306 0xe601c87870072) (w 0x18e2024c18b0875 0xc62030c12d03ba 0xc5447a406f8a7e 0xf5a04ccc1308ae)) (q (w 0xec42088279013e 0x188c47a8665084e 0x251c38f853f02a2 0x1c2a04dc1430e3a) (w 0x27e2958a01044e 0x231c36d81cb00a5 0x1c6c38e80010742 0xd0c16185e1035a))) (q (q (w 0x193432a82a1061a 0x62e3869f11ea 0x23d4000834314f5 0x115c04d40018b8e) (w 0x50c39189a7013e 0xa02029c5c70a7e 0x150c4e28891061a 0x271204dc0f107b6)) (q (w 0xf6c04d8543062a 0x35ac04c409b81e2 0x19d433e89050e46 0x1ca461883490916) (w 0x2c7c0b340998b8e 0x29629f806f0ae6 0xd2c6b587170589 0x17642958001035a)))) (q (q (q (w 0x33404c85c7014a 0x122c34f864d0a7e 0x269c26c8aee8003 0x1764391834b0492) (w 0x2fd40a180530bbe 0x3342e3853f0002 0x7f41e08c288003 0x135c0eb832709e6)) (q (w 0x6e4000885b097a 0x26440184c1003e 0x20cc435886f019a 0x15ca029c03910c6) (w 0x1a6449086f50bb2 0xe8403583d90d26 0x6066853f0002 0x12f426b81d70869))) (q (q (w 0x14c524800110b6 0x33404c88030982 0x218c419886b10de 0x1d419d40538072) (w 0x13a035c00f0372 0x3c14884230836 0x35640eb8054814b 0xe6c1a780950f36)) (q (w 0x1d14148806b014a 0x200c02984250856 0x21ac43780cd0132 0xe440b88631066) (w 0xe440b8189001e 0x11a02ac7670f0e 0x2b414184250a7e 0x111a04ac08500ea))))) (q (q (q (q (w 0x2ae29484b90246 0x10943cd80a50735 0x2ac42d804703ae 0x1d143478291012a) (w 0x1bb40f28bfb0d3e 0x114c1cf81530d26 0x26440188510a52 0x218c419886b019a)) (q (w 0x154023c039102e 0x1d9c43787870312 0x2ee202ac039102e 0x127c222879b03ae) (w 0x224052825d1492 0xa44035818500ca 0x21ac212842b0e8a 0x4bc24684910312))) (q (q (w 0x2644018053001e 0x20cc435886f019a 0x11c01c881710c6 0x1d9c3c3818900aa) (w 0x11e01c881710de 0x23a452e83b10135 0x14e14f817701e2 0x14a02ac00f05cd)) (q (w 0xc3c4738745114a 0x1094419886310b6 0xfc401a40538c0a 0x6cc02c80e30872) (w 0x66c43d82870642 0x14c25e84d7148a 0x33430281890926 0x3c02a88030ece)))) (q (q (q (w 0x6bc19080e2806b 0x10bc27d87f50582 0x1d141d6829111ce 0x25043498bfb07a2) (w 0x33401a8851073e 0x1e1c0c48ac5084a 0x1d9c02384930c0a 0x3c4358039102e)) (q (w 0x11e2a3869a806b 0x2702029c00f1141 0x77451e405582ee 0x1544014059873e) (w 0x1e1c131874500a6 0xe440b860d0ece 0x200a02ac86f006a 0x120c3c380530e52))) (q (q (w 0xd43b3886f00aa 0xcca02ac039102e 0x1d14401832b02ee 0x8441318053070a) (w 0x1542498b610f0e 0x205c149860d0ece 0xd600780350072 0x67c25584131269)) (q (w 0x1562d084710006 0x1df40a181530e35 0x1963c287890efe 0x1cf44a0839f02ad) (w 0x1ae00188590262 0x207c427884b0001 0x16403687428003 0x3562000c0010342)))))) (q (q (q (q (q (w 0x2560078a7f050e 0x214c3a3806d00b1 0x119c066806b0002 0x1d94106875c8003) (w 0x1094000875f0ed2 0x19401b8189096a 0x15424184910022 0x182c513846700b6)) (q (w 0x242c23880030072 0x11c42004001806a 0x2d143d381ee80ab 0x1f940f2845f0db2) (w 0x25e425c852902a6 0x201c4088055101a 0xc40788150a7e 0x448588190b8e))) (q (q (w 0x11c41d280350072 0x1dc1fc4001806a 0x4ec08382c8806b 0xc6a02cc0010282) (w 0x1e1c06c8c9f07f2 0x40c6847300b2 0x1b2a02cc039102e 0x1fc4134829f0242)) (q (w 0x171c3ba8d3d08d2 0xbcc40a880d0972 0x4741f38475081e 0x164009890b1032) (w 0x21ea000c0390002 0x3c1114039801e 0x16e007898880b3 0x2442032c00f0555)))) (q (q (q (w 0x3c550406b801e 0x26e0078a5a8133 0xd9a052c00f1ab1 0x3c3c840ab801e) (w 0x2be0078316815b 0x2a6a061c00f04b5 0x3c02540e3801e 0x3be00783c28097)) (q (w 0x6207ac00f0789 0x3c0c04019801e 0x41e00782d08207 0x96200ac00f0029) (w 0x3c0f3410d801e 0x4b600782a68247 0x116a097c00f0649 0x3c1574131801e))) (q (q (w 0x50600784fe8273 0xa5a007c00f03a1 0x90c02780a904d6 0x2641c380a50482) (w 0x13e3068437031e 0x7ea03ec2d700f9 0x34c16440998522 0x162052c13f0276)) (q (w 0x17fc23340a98ac2 0x62404a801881a7 0x2060008080812b 0x4fe1d9853f0811) (w 0x13cc108856301e9 0x12f426b81d70ca2 0x3d4351885a81eb 0x21ac4378001108a))))) (q (q (q (q (w 0x195c1ba817081eb 0x1b2c375871f150e 0x4fc24286dd0e12 0x171c0c988f30972) (w 0x17c127413f8a52 0xbc42d682b1022a 0x2344195853d05d6 0x3fc4b1872110ea)) (q (w 0x122420e86370192 0x4422886301e6 0x216c0eb886f0ece 0x200c07a8851027e) (w 0x21ac43188330102 0x440b884510de 0x1c7435c8ce880bf 0x85a040c4890286))) (q (q (w 0x65207ac3b9090a 0x3fe2e383b9090a 0x21ba040c43d0101 0x1d9c00088450432) (w 0x228c092405f80be 0x229424180f302ee 0x62405184af0e8a 0x33421e87870c0a)) (q (w 0x440b884508f2 0x87202fc05f0ece 0x20cc435805f119e 0x1d9c000884510c6) (w 0x21141d98c4a80bf 0xc02051c7670002 0x1d1421b8479006e 0x1e1c0c480a302ee)))) (q (q (q (w 0x18343b388ab10de 0x21141d9881700be 0x14c3c340378002 0x205c42d80371006) (w 0x95c0b9403780be 0x190c374854f0416 0x32422085e701f6 0x18dc32389630e46)) (q (w 0xebc636867b0cfa 0x3cc45583491862 0x2b0a051c4890b8e 0x7f4018807b00a2) (w 0x200c0eb8009009e 0x6c1b4886f0146 0x2114149803709b6 0x18342b587670002))) (q (q (w 0xf4a004c81700be 0x14cc0d984d3084a 0x98442881d908c6 0x6e2b588330766) (w 0x155446c89811875 0x6c42d836903ae 0x2b5c40180e30516 0x18dc31e888d0d2e)) (q (w 0x21bc30080f31926 0x24188876707e6 0x6e02f8001108a 0x61c018c4790965) (w 0x180400d88a5086e 0x1e1c46783f310de 0x1d9c02f8001108a 0x6e24180090622)))))))) (q (q (q (q (q (q (q (w 0x148c162822f01d1 0x241444a824d1242 0xfac40140378622 0x223442d8ad706d2) (w 0x21bc31b83ad0766 0x3cc1f98c931102 0x402f8845119e 0x6c00483110ece)) (q (w 0x457888448037 0x263b380090622 0x61c181857f0061 0x2443786010f0e) (w 0x18c4528437052a 0x17c3b380010036 0x6e45a88448013 0x23d42fc824700b5))) (q (q (w 0x17e2018c3ff0abe 0x1de42e6814d0152 0xc643188330062 0x75c17783810899) (w 0xa1c01c405f86d2 0x1034081801900f7 0x205c0008787079e 0x24e400340a38012)) (q (w 0x218c07e40079682 0x200c0518001108a 0x1f6004807d0147 0xaec42883ad08b1) (w 0x21bc24489f7097e 0x2114188843d0146 0xbd422840a98002 0x8cc3a2839d0856)))) (q (q (q (w 0x6cc42d81fb0512 0x326422843d00fe 0x16b4064823d10a1 0x327c0ba82ef0b46) (w 0x4e442281370182 0x1a141d986248193 0xcac0eb8a0710b6 0xbb4177817b0856)) (q (w 0xb2415a82b10e8a 0x211418880c900c6 0x2a400481830002 0x23402d40c98146) (w 0x295c29e85f90b9a 0x39c0e281cf05d2 0x14ac197879680b7 0x5ec19f849b140e))) (q (q (w 0x9fc0a08058811b 0x7ec04687450512 0x1aec34586f100b6 0x216c1d98b7f0d7e) (w 0x10f4419807f0372 0x56202dc0e7108a 0x1d1403980850362 0x57c29486ed067e)) (q (w 0x15fc02d8851074e 0x41403b808f01b2 0x60c05480c90f3a 0x1f440b83110f0e) (w 0x21ac00480a30002 0x1f425f881680b7 0x17c42d83b3087a 0x24051805b00e7))))) (q (q (q (q (w 0xeea03fc001108a 0x5d422681fb03b2 0x60c09b80c1193e 0x21bc09c828b0f0e) (w 0x28c02f885b00fe 0x211421e805b0012 0xa2c071405f8002 0x6e404782050afe)) (q (w 0x344428878703b2 0x21bc30080ef10b6 0x17c073879d15be 0x205c02d80090146) (w 0x4422843d00fa 0xb24082807280bf 0x24051805b00be 0xd12039c001108a))) (q (q (w 0x2443bc407d87c2 0x52c03e83950cfe 0xa2c0f48787193e 0x180409c81f105de) (w 0x414158807310de 0x17c164807100ee 0x2602d80090146 0x12bc25a848f082d)) (q (w 0x1c7c3198d6e80b7 0x214a02fc6870e22 0x4c3b440738802 0x4c406407d9032) (w 0x34c423407f8eba 0x2363518804810b 0x1d6a047c5fd08cd 0xb6c05d40918076)))) (q (q (q (w 0x1d92051c53f115a 0x1f2054c8150026 0x23d2064c07f177e 0xc540e386f507fa) (w 0x275c1a385d9061a 0x10f414f80f9111e 0xe5c3be40d98766 0x182c001877f08ce)) (q (w 0x43bd80130e92 0xb2c22740e38012 0x11542428883013e 0x1e242e381930a7e) (w 0x1df42d983a31902 0x1e043bb80cd0532 0x27e001877f0622 0x39c42080490e4d))) (q (q (w 0x10043be80d1073e 0x1dfc04f874908ee 0x24000877b0006 0x1263c280e30eea) (w 0x1ca04fc60b0031 0x5e410e40e3975e 0xd54143809a81d3 0x77441d40398072)) (q (w 0x31c59b80850cea 0x25419587f7053e 0x1d6c405860b013e 0xc000803b107a) (w 0x1fea042c0490012 0x27c04a832b05fe 0xc1f3880f0c16 0x1adc15b80d8818f)))))) (q (q (q (q (q (w 0x10f416b8c0b000a 0x1fe206cc0cd0766 0x1e406880e30b66 0x3643f880f30102) (w 0x2140048049018e 0x38e305809481b3 0x34440c808f1019 0x36407180f30102)) (q (w 0x240248085018e 0x1f4069807e81b3 0x1d4c08088b501a2 0x34406440138026) (w 0x1fc43aa8101116a 0x34403f40138026 0x34f4052840101ce 0x4c071875508ee))) (q (q (w 0x240248085018e 0x29c423401381b2 0x20ec2d983a31902 0xc41e83110532) (w 0xec3ad80130012 0x2154074403b8002 0x133203fc0031046 0xafc02f85970dba)) (q (w 0x14fc0668311045a 0x17e21e85c701ea 0xca4042c6d90999 0x212053c38d0726) (w 0x17c28b851b049a 0x17e0668311014e 0xa642fe8467103d 0x9342874085906e)))) (q (q (q (w 0x3a428b85190a36 0x33403f805f010a 0x17e01d80130012 0x1bb441c805b0e79) (w 0x17f4200884902be 0x60c0528da910ba 0xc44001875f08ee 0xec02f84c300b7)) (q (w 0x1fe00480490026 0x1fe2042c311046d 0x29420080e701a2 0x29e3a984770306) (w 0x2145d887090375 0x21621e835f053e 0x17f423382150eb9 0x60c0c387690e4a))) (q (q (w 0x32607380d0818f 0x1da423b80a500e6 0x1ad453b836080e7 0xecc29484b9073e) (w 0x424164893e81a7 0x1d7423b80a5020a 0x1cc2fe846701a6 0x16c04280a7018e)) (q (w 0x124009803b00be 0x2002009c07f0012 0xee40a80e3103a 0xe63058039013d) (w 0xee40a803b10da 0x2400088430432 0x21a202dc0490026 0x12e41cf81dd0756))))) (q (q (q (q (w 0x2aa44478467109e 0x334417800310b2 0x4421803b0622 0x16c43685fd0092) (w 0x213a01dc0090026 0x294073840101a2 0x60c23b800310b2 0x4c421803b0eca)) (q (w 0x4e00480010092 0x414688c5108d 0xc1c27583888077 0xa3442387f70076) (w 0x440582930c12 0x1dea01dc0090026 0x4405803b01c6 0x2bd42c5403b8012))) (q (q (w 0x1ce421b829504c6 0x1dec31c871b033a 0x3342b585c7006e 0x401d8607034e) (w 0xea01bc0130012 0x8fc2c64045808a 0x39c21b82950272 0x18c03681270e72)) (q (w 0x5e40ee80610c72 0x1143fb8c5f1076 0xc41e8037108e 0xec30381a7019a) (w 0xde00980090002 0x2440e80790829 0x299a01dc0370026 0xecc25c839f00da)))) (q (q (q (w 0x149c3bf877d0e4e 0x13c2de85a3026a 0x177401d809511fe 0xa4c01b81a70006) (w 0x47a01dc0090026 0xe43b94045819a 0xe60798045100a 0xa4c67784a106a5)) (q (w 0x12e40368d62808b 0x29443a381350766 0x168c022885d10a6 0x23fc02785bd0b3a) (w 0x1054149803b0072 0x2400981a70006 0x18840344039806e 0x19ec33783a10116))) (q (q (w 0x34445d89d50d6e 0x3341d98b7f068e 0x10f414f80f701f2 0x203c40380370fe2) (w 0xee01c80090006 0x1abc1d985ed0169 0x25e452984b90d52 0xec16b8467101a)) (q (w 0xc01c8807101e 0xdc066843d0012 0xe600980090c0e 0x21241de85230c71) (w 0x312201dc311019a 0xc01d83b301e6 0xe401b80cd087a 0xe40bc800908ce))))))) (q (q (q (q (q (q (w 0xde00980090c0e 0x2420788ff0ea9 0x16f201cc013006e 0x4043a981f913d6) (w 0xe43ae80d101ce 0x69c30380910eaa 0x4c000840f0ebe 0xe601b80090006)) (q (w 0x4c2078761046d 0x24401c83110012 0x119a01dc001006e 0x4c00480458c0e) (w 0x1b3418289208093 0x7141a68add0db2 0x1d4c2de85a305de 0x12e406880e70076))) (q (q (w 0xc44024875d073e 0x103c0d3875f0072 0x181c048843d0006 0x4c0048001006e) (w 0x260e782ea8003 0x15cc2ba84250f61 0x15d421382ca8027 0x10c400b40378ae6)) (q (w 0x43c1588bac802f 0xee087839a8073 0x2fc17681cf06b9 0x12615884450f36) (w 0x76a027c6050245 0x403188a5052a 0xfec031809880b7 0x17e31b86910256)))) (q (q (q (w 0x14f443784831025 0x288405180cf0656 0x71402f88890a76 0x114c42d83b306ee) (w 0x4027405f81f2 0xa406187be809f 0x202a014c17503fa 0x186000875b0046)) (q (w 0x78c034c20f0469 0x40ec81b704aa 0x2f5418e839a80e7 0x1e600080db02fe) (w 0xe8c000825500d1 0x82034c001036e 0x2b441a086850a56 0x86a03fc0f1066a))) (q (q (w 0x410f40858002 0x25600082248117 0x35204cc0010469 0x4128409f8002) (w 0x29600082548147 0x6aa053c00104c9 0x415440b58002 0x31e0008146817f)) (q (w 0xab2032c00100c9 0x415940cd8002 0x35600082b8819f 0xb1a06cc0010579) (w 0x416940e98002 0x3ce00082d481df 0xbda07ac00105c5 0x418f40f78002))))) (q (q (q (q (w 0x3f6000888a81f7 0x352a080c0010645 0x445341038002 0x2ae00080aa820b) (w 0xe0a087c00106e5 0x41c741158002 0x48e0008398823f 0x172057c001015d)) (q (w 0x405b405d8002 0x35e00080d6816f 0x36a016c0010059 0x40f140db8002) (w 0x4ae00082f8824b 0x37a09ac0010351 0x40db40df8002 0x8e0008022826f))) (q (q (w 0xf1a033c00100cd 0x41bd413f8002 0x76000801c8283 0xfd20a1c00106c9) (w 0x40fa41478002 0x12e000804a8293 0x5920a5c00103ed 0x4129414f8002)) (q (w 0x54e00081bc82a3 0xa3a0aac0010331 0x40e041578002 0x59600082fa82b3) (w 0x29ba083c001020d 0x409641678002 0x2e600080b8825b 0x372097c001025d)))) (q (q (q (w 0x416f40dd8002 0x5b6000835682d7 0x2f20b8c001059d 0x405040bd8002) (w 0x3e000800e8143 0x1e1a000c0010671 0x1d9a025c04b081e 0x33a025c04b008a)) (q (w 0x1d9443580cf8746 0x2f442d404b8096 0xf6c08b8ad082e7 0x8208bc54d0a96) (w 0x3c40bc8613038e 0x22541158177866e 0x1c8c38d871d0cfa 0x171c002811711ae))) (q (q (w 0x141c025833710c6 0x16c29283d4822f 0x218c0e281c909ba 0x235c2a586130096) (w 0x223445689471642 0xcdc08b86810d0a 0x114202dc5070096 0x4a404b861b004a)) (q (w 0x4f455b88f50cc2 0x272c0e481c701e2 0x18bc31c88c702fa 0x166431f86890c7a) (w 0x97c31b888d170e 0x97c31b888d1642 0x218c13188a50e8a 0xcd428384930c02)))))) (q (q (q (q (q (w 0x1402d886f0f0e 0x141c0b985070096 0x16e06f839a804b 0x6e01280450035) (w 0x53a04bc1c711e9 0xe443a28295034a 0x1e1c5bf86bf0c82 0x3e421e80bd10b6)) (q (w 0x6c022884510de 0x205a00dc04b004a 0x1cc3c34025808a 0x6e00d8025008a) (w 0x9600d805510d5 0x1ce21e80f915bd 0x21ac40a860b08cd 0x1cc047886c817b))) (q (q (w 0x94421886b017a 0xf7a00dc04b0036 0x114401402580ea 0xe6a00dc01b1002) (w 0x11b42d7810b01ba 0x120c2c784df075a 0x22b429f88fd0bc2 0x1e43a2404b9236)) (q (w 0x12c375849b0f0e 0x205c42d83370a7e 0x8c23982f30292 0x6c3b38137014a) (w 0x6c2b5816b00aa 0x6c381885a8097 0x10c0bb407380aa 0x1c7c345867d0de2)))) (q (q (q (w 0x2692021c7230e3a 0x2f441fe83d1096e 0x251c05284270762 0x1c7c378871d0db6) (w 0xcdc021889a80eb 0x171c29f8863000a 0xde411440438036 0x514058407991ea)) (q (w 0x20a047c4510a4a 0x112c42b84e917f6 0x82405a808f087e 0x3c417281c700f2) (w 0x18b4319864f0d3e 0x231c44a83db1ace 0x494042829d0692 0x1b6c37883b70f0e))) (q (q (w 0x1c8403a867d128e 0x1c8c38d871d0e3e 0x171c021881700e6 0x1304431885b0a7e) (w 0x4dc00d8005014a 0x15ac0b5804b00aa 0x2db442640438036 0x216a025c5bb0b26)) (q (w 0xf3a039c80f0246 0x9d203ac0430bba 0x804422408384da 0xcdc041804a810b) (w 0x214075853f08ba 0x119c200860b116a 0x1d41d18069060e 0x10e021801b026e))))) (q (q (q (q (w 0x60c0ab80350275 0xd63c3847301b6 0xda025c8450ece 0x842a086ef0bb2) (w 0x71c03f8313012e 0x3c409e833513ca 0x13a42a4407582f2 0x2c9c12f876303da)) (q (w 0x19ec446863f0d02 0x5e419a813d00ea 0x1fe42d807581e2 0xdb4099408390c6) (w 0x173411c89b50226 0x3400580330886 0xfdc1b180ed0a72 0x135c26884d5148a))) (q (q (w 0x2941af8083097a 0x4dc00d856b000a 0x12c08e88450926 0xe22019c04310de) (w 0x4940c4801900f6 0xcc40b80198c0a 0xce3c3804310de 0x36c045829d0081)) (q (w 0x8c40b8137014a 0x1e1c0b5885b0766 0x106019801b0ad6 0x1d9c431800500fd) (w 0x101c1da81e080f7 0xb844c689d7139e 0x2840ae829d038a 0xea429c800b003e)))) (q (q (q (w 0x134401e84d507ee 0x1e1c03d84bd09ae 0x6c2b58005014a 0x21bc431843d026e) (w 0x1043b380f908a6 0xf8a005c0330086 0x205c0b5805f009e 0x21bc02087670016)) (q (w 0x4dc00d856b0066 0x33c3b4400b8086 0x7e1d180a51902 0x182c3458ad11031) (w 0x2dfc18384670d7e 0x217407c843d00d2 0x7c02a8c81108e 0x29400580030746))) (q (q (w 0x154401400b8086 0x3204046401f8016 0x1fdc00d80a50746 0x7c40180030ff6) (w 0x5241cd400b8016 0x2c09b80a501f6 0x7e03287868037 0x4dc0ec8131039e)) (q (w 0x21ac0058151014e 0x3dc06b839a8067 0xf60058153014e 0x114014812b0f09) (w 0x54409b80330746 0x1e1a019c00b02a6 0x2c05c803d00aa 0x102c06181fa8083))))))))) (q (q (q (q (q (q (q (w 0x29c00d807102ea 0x6e0058151026e 0x2dc42d80810065 0x1d9c02088450016) (w 0x1ac205401b8036 0x54c05380ef0256 0x21bc00580330ad6 0x31a00dc7870036)) (q (w 0x2b9446580e70656 0x1dec3c4843d0766 0xf40e28c810efe 0x6c1d180290262) (w 0x2dc05380a50082 0xcc0058151026e 0xc1c06d80948017 0xbf40a180588037))) (q (q (w 0xe6c04f80f50132 0x262014cabf02aa 0xce095839b0282 0x50c0a080390735) (w 0x35c02d40398172 0x4040a0803a807b 0x28c05c803d019a 0x1c6c2ec84608077)) (q (w 0xcdc2e388dd0ab6 0xec420183608083 0xc2c18985d911ea 0x5da021c39f0972) (w 0x1a04342852d111a 0x104021836b1316 0x5e42e381ff066e 0x40a380288083)))) (q (q (q (w 0xa64dc8bfa8003 0xf6c1858d6701c1 0x69c06a404391ea 0x213c42880458c0e) (w 0x55c3c240558016 0x28c0b7811f0296 0x1d9a01ac473006a 0x24401a876506fa)) (q (w 0x494142809a806b 0x16e149860d0312 0xb5c002804100a9 0x9241394041806a) (w 0x81c50d83ed0852 0xb5c0028745114a 0x474467813d10c6 0xefa02fc39f01e2))) (q (q (w 0x2d7c31b8313115a 0x1a62e389e3024e 0x164008814d02b5 0x161c2ac855700ca) (w 0xf741818245010e 0x61c14a843706d2 0x22b41e540118016 0xfb431c8637112a)) (q (w 0x3c42e3805504be 0x164031801080b3 0x17c04e80690182 0x154431804110b6) (w 0x474467813d066e 0x463c3803501e2 0x16640b805b0f0d 0xe6a008c37d0022))))) (q (q (q (q (w 0x2e401e8a490092 0xdac5b580e88093 0x264452830700ca 0xf40248141004a) (w 0x16c05c8817067a 0x14c40b88cf0bba 0x444018035023a 0x2112008c37d0f0e)) (q (w 0x2002008c011008a 0x217c2ee803b0082 0x48c40a800310b2 0x1e14008886b1086) (w 0x2e400040118022 0x9c0b140018046 0x21e41f98c5501fa 0x1ae41e6801d10d2))) (q (q (w 0x1a3438d871d118e 0x205c02a85dd0912 0x4421e87670046 0x9e45a8010804b) (w 0x1640088d490049 0x1d240118774804b 0x960228024806b 0x8e40b80230ecd)) (q (w 0x1e12020c02510d5 0x4405183f30036 0x9c400801d014e 0x4200dc041004a) (w 0x9400d87651a92 0x6c1cb80a88037 0x94020800310b2 0x1df2008c0550022)))) (q (q (q (w 0x1e040ef401b8016 0xcf400885290efe 0x47c0a581570036 0x11c40518003032e) (w 0x221a012c04b0122 0x2ec037871b0792 0x171c294802787d2 0x1d743a9875f066e)) (q (w 0x12c0018011004a 0x177400040258016 0x44438681188003 0x71417582ef0656) (w 0x1d7c29f82211592 0x9405380010eba 0x12c00180a30122 0x1c72000c00b0022))) (q (q (w 0x11c13888d70042 0x5e40788b5119ca 0x8619b80110ec6 0x2c4c341402590c6) (w 0x4429485c70d02 0x200c19b80250083 0x4002885110c6 0x3401940258016)) (q (w 0x262c18387870092 0x15ac2ee80b9067a 0x14a42e3801d06be 0x94005801110a2) (w 0x1fe403a8848801b 0x9600580051096 0x419e80410041 0xce00584648043)))))) (q (q (q (q (q (w 0xcc01081df0ff5 0x4419e80250a52 0x3400280010006 0x1dfc3bb81de8003) (w 0x6c19e80110a52 0x5a400185dd0076 0x6006800105ae 0x9c41e400d908a)) (q (w 0x171c294800d0006 0xcdc000883b0022 0x3600087f70016 0x39418583130475) (w 0x714175832b1316 0x14fc25c82211592 0x442e38529010a 0xb5c000883f1076))) (q (q (w 0x2c006801d014e 0x52c0ab80348003 0x48c07585c10eaa 0x3600080230146) (w 0x2c42881231019 0x22b416c8120803b 0x12e44fe86cb1236 0xc07580730a7e)) (q (w 0x14a42e388170fe2 0x860088001003a 0x1c6c388821300f1 0x4d436881e50dda) (w 0x14fc0ff89fd073e 0x400e85290b8e 0x9e09188630022 0x2c840e684e90099)))) (q (q (q (w 0xdd432a83490c26 0x1bb438d81e50d3e 0xe7c09a86750d26 0x48c4318803004e) (w 0x142e3800d0042 0x44000801d0a52 0x205c01d8774801b 0xf43c3401d8bba)) (q (w 0x48c01c812f0132 0x3400080b9003a 0x6840c4877a801b 0x214008883b0c16) (w 0x34000880b108a 0xc1c4fb40018016 0x45448010801b 0x8645a8000803b))) (q (q (w 0x3403340279006 0x55c5ea80770736 0x4423b80db0306 0x1fe43a980a30002) (w 0x3600580270042 0x6c001801d0efd 0x2122006c027001a 0x400180110102)) (q (w 0x151c49240338016 0x441858a4f0596 0x121400e83e5066e 0xb2a01ac0010126) (w 0xd41f78007054a 0x741f28093090a 0x4400080f90066 0x7604087fa800f))))) (q (q (q (q (w 0x140008011000e 0x1e0138003001a 0x3600086a30021 0xc010801d02e1) (w 0x1c0008011004e 0x44040877e800f 0xac011401d8002 0x1224040802f1426)) (q (w 0x3fc294883310c6 0x2c00888510002 0x39c41680008043 0x75c175832b05de) (w 0x1c010885b014e 0x4435188488043 0x2c01080030002 0x8c09a87408047))) (q (q (w 0xf9a011c0110002 0x4401080010d46 0x38c00e40018046 0x8c000800d101e) (w 0x60108003000e 0xd02003c00b10a1 0xdaa006c52d0626 0x92a008c30b065a)) (q (w 0x7613d8b4516d2 0x81c0e484290085 0x218c036826f1396 0xc4c19a817901e2) (w 0x2b44189801d15a2 0xe7c431800503da 0x5e4078813d000e 0x25a00ec8030096)))) (q (q (q (w 0x279457d840510ca 0x223448d8895128e 0x7434086830d0a 0x140788179027a) (w 0x124c40188630972 0x1c1cf804b108a 0x4437886b0c02 0x12c26d88030106)) (q (w 0x14a41a0401d800a 0x1124003402190d6 0x22003c803003a 0x4e2004c0a706b2) (w 0x21bc0a181411492 0x19404c401d8002 0x74011c787007a 0x21bc00488450172))) (q (q (w 0x1e1a00ec001000e 0x1e7409c81430156 0x9e000886f0012 0x1d9c013801f02a9) (w 0x4003886f0012 0x1c1cb8850800f 0x216a003c00b003a 0x2114437800704fa)) (q (w 0x314274401d8002 0x109c0f282071282 0x1d8c138865f0f06 0xe7c294801103da) (w 0x32f2008c33501e2 0x32c06281671276 0x58c31d89e50626 0x1a14446815f1282))))))) (q (q (q (q (q (q (w 0x233c00886810d06 0x200c4288863000a 0x74435804b023a 0x36c3c340118016) (w 0x338c05687b7027e 0x236400b867f021a 0x216c1b485550c02 0x44229800710de)) (q (w 0x76000800b0ece 0x2d7409f81d311ed 0x9aa013c4f109ee 0x4e29e801300ae) (w 0x26409f81eb09f1 0xb9415280368057 0x19412381cd0aa6 0x120c00980270056))) (q (q (w 0xcd44598879075a 0x1d1415a811501ce 0x195437380db0306 0x18c43c38d211072) (w 0x19d435b86ed0d3e 0x141af813503ca 0x200c437885b10c6 0x21ac2948767087a)) (q (w 0x21441cf801d0022 0x4e0058001000e 0x17c408d84831231 0xcd44678987021a) (w 0x155430088d9002e 0x474437885b06d2 0x4400388030026 0x18e200bc0010016)))) (q (q (q (w 0x24f200ec8991282 0xbf4103835b09d2 0x15fc2568031084a 0x5840ad80870112) (w 0x61c00e80c1018a 0xe7c6a684790e8a 0x8409e800d060e 0x141af88cf066a)) (q (w 0x114c42d886f10c6 0x4c3c380f9023a 0x4442880071006 0x4005801710d6) (w 0x1dc00a8154801b 0x2e401140118212 0x21bc03581430012 0x29c42d81d705d6))) (q (q (w 0xa246bc40138002 0x26443f805103f6 0x1d9c007886b10a2 0x1ac0a180110026) (w 0x75c17782eb10de 0x1c00680a710b6 0x2400f800b0002 0x1e000800d10de)) (q (w 0x360008769081e 0x11d40a581570f11 0x1c0518091023e 0x1e22007c0010ed2) (w 0x3240008769022a 0x214c003800310ba 0x3e000800b001e 0xad43a38a511081))))) (q (q (q (q (w 0x1da4006886d001e 0x1c001885d10a6 0x321c006c00b0002 0x242007c0070146) (w 0x1b2c65588890ae2 0x1d743b2852913fa 0x64400787530ebe 0x1c0518003001a)) (q (w 0x644427400d8016 0x400580a310a6 0x5bc1c58846801f 0x28c001885d10da) (w 0xe2c42140118002 0x440c888591956 0x3e00780a30006 0x3c40281911001))) (q (q (w 0x2172007c0010146 0x4001886700ea 0x4e00180248023 0x3c002890b0021) (w 0x1d200ac00d000e 0x2fc43658589107e 0x105c5e14017873e 0x6d407c8879030e)) (q (w 0x1dfc042873d0bfa 0x19d435b8015002e 0x440098d4d026a 0x34007856b000a) (w 0x34a002c0070006 0x17f439887f7030e 0x1fec3b98d4d1956 0x3c00287f9100a)))) (q (q (q (w 0x1c0518003001a 0x41a002c0010016 0x28c03280bf021e 0x360028009000e) (w 0x562008c045000d 0x59423b884111b6 0x217400280a306be 0x294442980070006)) (q (w 0x2c000801110da 0x34406581048027 0xec48b884710d2 0x1da45f887890da6) (w 0x2944008886d0026 0x1c001885d10a6 0x160058001000a 0x6c3bf83970ef5))) (q (q (w 0x34016890b0e92 0x160038003000a 0x1e1a003c00110dd 0x1c00288170032) (w 0x3e408187f0800f 0x32ac3aa880b01a2 0x203440c880f005a 0x1c0518003000a)) (q (w 0xe6a006c00b0002 0x4bc07980af0166 0x29c00480d900ba 0x5c2004c007001a) (w 0x1841f380090892 0x2904002807d02da 0x2c00380a3001a 0x4b443640058002)))))) (q (q (w 0x182c051800f0012 0x4002800d000e 0x3e42f686ca801f 0xecc068803f14ce) (w 0x211c52885290972 0x1441b885310ba 0x15ac051800d1482 0x2c0038003001e)) (q (w 0x643be40018002 0x2e0058001001a 0x3445f880290e71 0x290416e804f001e) (w 0x2400380a3001a 0x2c1cf80050002 0x3400080190efe 0x70006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h60 h62 h64 h79 h92 h106 h112 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1039 u92 92),(R u37 Z1959 37),(R u112 Z3298 112)⟩,⟨Z247,Z1215,(R Z2325 u110 110),Z3614⟩,⟨(R u15 Z531 15),(R u85 Z1490 85),Z2678,Z3854⟩,⟨Z815,(R Z1654 u92 92),Z2903,(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u101 Z1998 101),Z3329⟩,⟨Z375,(R u57 Z1242 57),(R u112 Z2468 112),Z3668⟩,⟨Z576,Z1540,(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨(R u85 (R u65 Z875 65) 85),(R u42 (R u36 Z1727 36) 42),(R u121 Z2933 121),Z3997⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,(R u85 Z1110 85),(R u57 Z2080 57),Z3439⟩,⟨Z459,(R (R Z1312 u28 28) u58 58),Z2541,Z3756⟩,⟨(R Z617 u92 92),Z1566,Z2812,Z3913⟩,⟨Z932,Z1808,(R (R Z3102 u92 92) u123 123),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),Z2201,Z3524⟩,⟨(R Z507 u106 106),(R (R Z1365 u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨(R Z723 u110 110),Z1608,Z2850,Z3934⟩,⟨Z983,(R u101 Z1891 101),(R (R Z3233 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u37 Z1970 37),Z3308⟩,⟨Z288,Z1220,(R u15 Z2401 15),Z3618⟩,⟨Z546,Z1501,Z2686,Z3873⟩,⟨(R u112 Z819 112),(R Z1658 u92 92),Z2909,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u36 Z2018 36),Z3339⟩,⟨Z403,(R u121 Z1265 121),(R u112 Z2481 112),Z3707⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1551 u126 126),(R u62 Z2764 62),Z3898⟩,⟨(R Z904 u20 20),(R (R Z1760 u100 100) u106 106),(R u121 Z2941 121),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R Z2112 u106 106),Z3467⟩,⟨Z473,Z1331,(R (R Z2565 u52 52) u58 58),Z3774⟩,⟨Z650,(R u15 Z1572 15),Z2816,(R Z3918 u14 14)⟩,⟨Z956,(R u36 Z1819 36),(R u62 (R u57 Z3112 57) 62),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4161,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1170 85),(R Z2219 u123 123),Z3564⟩,⟨(R u15 Z513 15),Z1384,Z2626,Z3821⟩,⟨(R u15 Z743 15),(R (R Z1628 u28 28) u64 64),Z2858,Z3939⟩,⟨Z1018,(R u101 Z1896 101),Z3245,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4073,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),Z1983,Z3317⟩,⟨Z293,Z1225,(R u112 Z2413 112),Z3652⟩,⟨Z558,(R u62 Z1513 62),(R Z2696 u100 100),Z3877⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R u57 Z2924 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u112 Z2051 112),Z3403⟩,⟨Z429,(R u121 Z1277 121),(R u112 (R Z2485 u110 110) 112),Z3713⟩,⟨Z598,Z1557,Z2791,Z3902⟩,⟨Z921,(R u36 Z1771 36),(R (R u121 Z2945 121) u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4145 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3496⟩,⟨(R Z480 u14 14),(R Z1338 u92 92),Z2589,Z3780⟩,⟨(R (R Z666 u69 69) u79 79),Z1584,Z2830,Z3923⟩,⟨Z968,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3155 u126 126),(R Z4029 u20 20)⟩⟩,⟨⟨Z175,Z1191,(R u112 Z2255 112),Z3570⟩,⟨(R u15 Z518 15),(R (R Z1392 u92 92) u123 123),(R Z2641 u123 123),Z3829⟩,⟨(R u15 Z749 15),(R (R Z1632 u28 28) u64 64),Z2869,(R Z3944 u14 14)⟩,⟨Z1025,(R u101 Z1932 101),(R Z3258 u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u101 Z1988 101),Z3322⟩,⟨Z333,Z1231,Z2425,Z3658⟩,⟨(R Z563 u79 79),Z1529,(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R u57 Z2928 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R Z2060 u100 100),Z3433⟩,⟨(R u65 Z443 65),Z1296,(R u57 Z2490 57),Z3719⟩,⟨Z613,(R u15 Z1561 15),(R Z2803 u126 126),Z3908⟩,⟨Z925,Z1782,Z3090,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3506⟩,⟨Z496,Z1352,Z2593,Z3786⟩,⟨(R Z719 u110 110),Z1597,Z2839,Z3927⟩,⟨Z972,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u62 (R u46 Z3178 46) 62),Z4034⟩⟩,⟨⟨Z184,(R Z1203 u20 20),(R (R Z2273 u100 100) u106 106),Z3577⟩,⟨Z522,(R u85 Z1481 85),(R Z2646 u123 123),Z3833⟩,⟨(R u15 Z783 15),Z1640,(R (R Z2885 u52 52) u64 64),(R Z3948 u14 14)⟩,⟨Z1034,(R u101 Z1938 101),(R Z3263 u123 123),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4062 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1040 u92 92),(R u37 Z1960 37),Z3299⟩,⟨(R (R (R Z271 u5 5) u14 14) u38 38),Z1216,Z2382,Z3615⟩,⟨Z532,(R u85 Z1493 85),Z2680,Z3861⟩,⟨(R u112 Z816 112),(R Z1655 u92 92),Z2906,(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),Z3330⟩,⟨Z391,(R u57 Z1245 57),(R u112 Z2469 112),Z3670⟩,⟨(R Z586 u28 28),Z1543,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨Z883,(R u36 Z1728 36),(R u121 Z2934 121),Z3998⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R u85 Z1111 85),(R u121 Z2102 121),Z3445⟩,⟨Z462,(R Z1313 u58 58),Z2548,Z3763⟩,⟨Z618,(R u15 Z1569 15),Z2813,Z3914⟩,⟨Z934,Z1811,(R (R Z3103 u92 92) u123 123),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z141,(R Z4156 u60 60),Z141,Z141⟩,(R u85 Z1167 85),Z2205,Z3525⟩,⟨(R Z509 u106 106),(R (R Z1366 u28 28) u59 59),(R Z2617 u52 52),Z3813⟩,⟨(R u15 Z725 15),Z1609,Z2851,Z3935⟩,⟨Z985,(R u101 Z1892 101),(R (R Z3234 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u37 Z1971 37),(R u112 Z3309 112)⟩,⟨Z289,Z1221,(R u15 Z2402 15),Z3619⟩,⟨Z547,(R u62 Z1504 62),Z2688,Z3874⟩,⟨(R u112 Z821 112),Z1659,Z2910,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z61,Z4093,Z61,Z61⟩,(R u21 Z1080 21),(R u36 Z2030 36),Z3341⟩,⟨Z404,(R u121 Z1268 121),(R u112 (R Z2482 u110 110) 112),Z3708⟩,⟨(R (R Z590 u28 28) u44 44),Z1553,(R u62 Z2768 62),Z3899⟩,⟨(R Z905 u20 20),(R (R Z1762 u100 100) u106 106),(R u121 Z2942 121),Z4004⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u46 (R u42 Z2122 42) 46),Z3488⟩,⟨(R u42 Z474 42),(R Z1335 u92 92),(R Z2566 u58 58),Z3775⟩,⟨Z651,(R u15 Z1573 15),Z2823,Z3920⟩,⟨(R Z957 u20 20),(R u36 Z1822 36),(R u57 Z3118 57),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4162 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1171 85),(R Z2220 u123 123),Z3566⟩,⟨Z515,(R (R Z1389 u92 92) u123 123),Z2627,Z3826⟩,⟨(R u15 Z745 15),(R (R Z1629 u28 28) u64 64),Z2859,(R Z3941 u14 14)⟩,⟨Z1019,(R u101 Z1898 101),Z3246,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u101 Z1985 101),Z3318⟩,⟨(R Z296 u69 69),Z1226,(R u112 Z2414 112),Z3653⟩,⟨(R Z559 u79 79),(R u62 Z1515 62),(R Z2699 u100 100),Z3878⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u57 Z2925 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4097 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u112 Z2052 112),Z3408⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),(R u112 Z2486 112),Z3715⟩,⟨Z600,Z1558,Z2792,Z3903⟩,⟨Z922,(R u36 Z1773 36),(R u121 Z2974 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),Z2170,Z3500⟩,⟨Z486,Z1339,Z2590,Z3782⟩,⟨(R (R Z668 u69 69) u79 79),Z1586,Z2832,Z3924⟩,⟨Z969,(R (R u36 Z1840 36) u44 44),(R u62 (R u46 Z3166 46) 62),(R Z4030 u20 20)⟩⟩,⟨⟨Z178,Z1196,(R u112 Z2256 112),Z3572⟩,⟨(R u15 Z519 15),(R Z1393 u123 123),(R Z2642 u123 123),Z3830⟩,⟨(R u15 Z750 15),Z1634,(R (R Z2880 u52 52) u64 64),(R Z3945 u14 14)⟩,⟨Z1027,(R u101 Z1934 101),(R Z3259 u123 123),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u101 Z1995 101),Z3325⟩,⟨(R (R Z352 u69 69) u79 79),Z1232,(R Z2434 u79 79),Z3660⟩,⟨(R Z564 u79 79),Z1532,(R u37 (R u21 Z2719 21) 37),Z3882⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),Z2064,Z3434⟩,⟨(R u65 Z446 65),Z1305,Z2511,Z3721⟩,⟨(R Z614 u92 92),Z1562,(R Z2804 u126 126),Z3910⟩,⟨Z927,Z1783,(R Z3099 u123 123),Z4015⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4151 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3517⟩,⟨Z497,Z1358,Z2594,Z3787⟩,⟨(R Z720 u110 110),(R Z1600 u79 79),Z2840,Z3930⟩,⟨Z980,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4035⟩⟩,⟨⟨(R Z189 u100 100),(R Z1205 u20 20),(R u101 Z2317 101),Z3578⟩,⟨(R u15 Z525 15),(R u85 Z1482 85),Z2674,Z3835⟩,⟨(R u15 Z785 15),Z1641,Z2892,(R Z3951 u14 14)⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),Z3295,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4064,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1041 u92 92),(R u37 Z1961 37),(R u112 Z3300 112)⟩,⟨Z284,Z1217,Z2399,Z3616⟩,⟨Z541,Z1496,Z2682,Z3866⟩,⟨Z817,Z1656,Z2907,(R Z3957 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4090,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,Z2011,Z3333⟩,⟨Z400,(R u57 Z1248 57),(R u112 Z2471 112),Z3680⟩,⟨(R Z587 u44 44),(R Z1548 u126 126),(R u101 (R u85 Z2746 85) 101),Z3895⟩,⟨Z901,(R u42 Z1732 42),(R u121 Z2939 121),Z4001⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4130 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u121 Z2106 121),Z3447⟩,⟨(R u42 Z463 42),(R (R Z1314 u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3769⟩,⟨(R u15 Z630 15),(R u15 Z1570 15),Z2814,(R Z3915 u60 60)⟩,⟨Z936,(R Z1813 u100 100),Z3105,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4157 u60 60),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1168 85),Z2214,Z3545⟩,⟨(R Z510 u106 106),(R Z1367 u59 59),(R (R Z2618 u52 52) u59 59),Z3816⟩,⟨(R u15 Z727 15),Z1620,Z2855,Z3936⟩,⟨Z988,(R u101 Z1894 101),(R (R Z3236 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),(R u37 Z1972 37),(R u112 Z3310 112)⟩,⟨Z290,Z1222,(R u112 Z2409 112),Z3620⟩,⟨Z548,(R u62 Z1507 62),Z2691,Z3875⟩,⟨(R u112 Z822 112),(R u37 (R u1 Z1666 1) 37),Z2911,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R u112 Z2045 112),Z3380⟩,⟨Z405,(R u121 Z1271 121),(R u112 (R Z2483 u110 110) 112),Z3710⟩,⟨(R (R Z591 u28 28) u44 44),Z1554,(R u62 Z2771 62),(R Z3900 u20 20)⟩,⟨(R Z906 u20 20),Z1765,(R u121 Z2943 121),Z4006⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1132 21),(R u46 (R u42 Z2124 42) 46),Z3491⟩,⟨(R u42 Z475 42),(R Z1336 u92 92),(R (R Z2567 u52 52) u58 58),Z3776⟩,⟨Z654,Z1580,Z2824,Z3921⟩,⟨(R Z959 u20 20),(R u36 Z1825 36),(R u121 Z3143 121),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4164,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1182,(R Z2221 u123 123),Z3568⟩,⟨Z516,(R (R Z1390 u92 92) u123 123),Z2630,Z3827⟩,⟨(R u15 Z747 15),(R Z1630 u64 64),Z2862,(R Z3942 u14 14)⟩,⟨Z1021,(R u101 Z1901 101),Z3247,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u101 Z1986 101),Z3319⟩,⟨Z300,Z1227,(R u112 Z2416 112),Z3654⟩,⟨(R Z560 u79 79),(R u62 Z1518 62),Z2700,Z3879⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u57 Z2926 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4098 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),Z2053,Z3412⟩,⟨(R u65 Z437 65),Z1282,(R u112 (R Z2487 u110 110) 112),Z3716⟩,⟨Z606,(R u15 Z1559 15),Z2795,Z3904⟩,⟨Z923,(R u36 Z1774 36),(R u121 Z2976 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2188,Z3501⟩,⟨Z488,(R Z1340 u92 92),Z2591,Z3783⟩,⟨(R (R Z670 u69 69) u79 79),Z1588,Z2837,Z3925⟩,⟨Z970,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u62 Z3167 62),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨Z179,Z1197,Z2259,Z3574⟩,⟨Z520,(R u21 Z1449 21),(R Z2644 u123 123),Z3831⟩,⟨Z777,Z1635,(R (R Z2881 u52 52) u64 64),(R Z3946 u14 14)⟩,⟨Z1028,(R u101 Z1935 101),(R Z3260 u123 123),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u101 Z1996 101),Z3327⟩,⟨Z353,Z1235,(R u112 Z2466 112),Z3663⟩,⟨Z565,Z1537,(R u37 (R u21 Z2720 21) 37),Z3883⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u121 Z2931 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),(R u57 (R u42 Z2067 42) 57),Z3436⟩,⟨(R u65 Z447 65),(R (R Z1310 u28 28) u58 58),(R u121 Z2516 121),Z3722⟩,⟨(R Z615 u92 92),(R u15 Z1563 15),Z2806,Z3911⟩,⟨Z929,Z1785,(R (R Z3100 u92 92) u123 123),Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨Z499,(R (R Z1363 u28 28) u59 59),Z2613,Z3789⟩,⟨(R Z721 u110 110),(R Z1603 u79 79),Z2841,Z3932⟩,⟨Z981,(R u101 Z1889 101),Z3211,Z4036⟩⟩,⟨⟨(R Z190 u100 100),Z1213,(R u101 Z2320 101),Z3579⟩,⟨Z528,(R u85 Z1487 85),Z2675,Z3840⟩,⟨Z794,Z1642,Z2894,(R Z3953 u14 14)⟩,⟨(R Z1037 u92 92),(R Z1957 u110 110),(R u112 Z3296 112),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4065,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1044 21),(R u37 Z1969 37),(R u112 Z3307 112)⟩,⟨Z287,Z1219,(R u15 Z2400 15),Z3617⟩,⟨Z542,Z1500,Z2684,Z3868⟩,⟨(R u112 Z818 112),(R Z1657 u92 92),Z2908,(R (R Z3958 u14 14) u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u36 Z2017 36),Z3337⟩,⟨Z401,(R u57 Z1251 57),(R u112 Z2480 112),Z3684⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1550 u126 126),Z2753,(R Z3896 u14 14)⟩,⟨Z903,(R (R Z1759 u100 100) u106 106),(R u121 Z2940 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u121 Z2109 121),Z3465⟩,⟨(R u42 Z469 42),Z1322,(R (R Z2563 u52 52) u58 58),Z3773⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z1571,Z2815,Z3917⟩,⟨Z954,(R Z1814 u100 100),(R u62 (R u57 Z3106 57) 62),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4160,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1169 85),(R Z2217 u123 123),Z3563⟩,⟨Z512,Z1379,(R (R Z2619 u52 52) u59 59),Z3820⟩,⟨(R u15 Z734 15),(R Z1627 u28 28),Z2856,(R Z3937 u60 60)⟩,⟨Z1016,(R u101 Z1895 101),(R Z3237 u59 59),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R Z3312 u126 126)⟩,⟨Z291,Z1223,(R u112 Z2411 112),Z3645⟩,⟨Z554,Z1511,(R Z2694 u100 100),Z3876⟩,⟨(R u112 Z823 112),(R u37 (R u1 Z1672 1) 37),(R u57 Z2923 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u112 Z2046 112),Z3395⟩,⟨(R u1 Z408 1),(R u121 Z1274 121),(R u112 (R Z2484 u110 110) 112),Z3712⟩,⟨Z595,(R u15 Z1556 15),(R Z2776 u38 38),Z3901⟩,⟨Z920,(R u36 Z1770 36),(R u121 Z2944 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4144,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u46 (R u42 Z2135 42) 46),Z3495⟩,⟨(R u42 Z479 42),(R Z1337 u92 92),Z2588,Z3778⟩,⟨(R (R Z665 u69 69) u79 79),Z1583,Z2829,(R Z3922 u20 20)⟩,⟨Z967,(R u36 Z1831 36),(R u121 Z3144 121),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z173,(R Z4166 u60 60),Z173,Z173⟩,Z1190,(R Z2222 u123 123),Z3569⟩,⟨(R u15 Z517 15),(R (R Z1391 u92 92) u123 123),Z2639,Z3828⟩,⟨(R u15 Z748 15),(R (R Z1631 u28 28) u64 64),Z2863,(R (R Z3943 u14 14) u20 20)⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),Z3257,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4076 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u101 Z1987 101),Z3321⟩,⟨(R u15 Z309 15),Z1228,Z2420,Z3656⟩,⟨(R Z561 u79 79),Z1527,(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4101,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),(R u112 Z2057 112),Z3432⟩,⟨(R u65 Z441 65),Z1288,Z2488,Z3718⟩,⟨(R Z612 u92 92),Z1560,Z2798,Z3905⟩,⟨Z924,(R u36 Z1775 36),(R u121 Z2981 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1145 21),(R (R Z2191 u44 44) u59 59),Z3505⟩,⟨Z491,Z1341,Z2592,Z3784⟩,⟨Z718,Z1592,Z2838,Z3926⟩,⟨Z971,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u62 (R u46 Z3168 46) 62),(R Z4033 u20 20)⟩⟩,⟨⟨Z181,Z1202,(R u112 Z2268 112),Z3575⟩,⟨Z521,(R u85 Z1475 85),(R Z2645 u123 123),Z3832⟩,⟨(R u15 Z782 15),Z1636,(R (R Z2884 u52 52) u64 64),(R Z3947 u14 14)⟩,⟨Z1031,(R u101 Z1937 101),(R Z3262 u123 123),Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4087,Z35,Z35⟩,(R u85 Z1069 85),(R u101 Z1997 101),Z3328⟩,⟨Z359,(R u57 Z1239 57),(R u112 Z2467 112),Z3665⟩,⟨Z567,Z1538,(R u101 (R u85 Z2736 85) 101),Z3884⟩,⟨(R u85 (R u65 Z873 65) 85),(R u42 (R u36 Z1726 36) 42),(R u121 Z2932 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u57 (R u42 Z2074 42) 57),Z3437⟩,⟨Z455,(R (R Z1311 u28 28) u58 58),Z2537,Z3724⟩,⟨(R Z616 u92 92),(R u15 Z1565 15),Z2811,Z3912⟩,⟨Z930,Z1791,(R (R Z3101 u92 92) u123 123),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1159 85),(R Z2196 u59 59),Z3521⟩,⟨Z502,(R (R Z1364 u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨(R Z722 u110 110),Z1606,Z2849,Z3933⟩,⟨Z982,(R u101 Z1890 101),(R (R Z3232 u59 59) u64 64),Z4037⟩⟩,⟨⟨(R Z191 u100 100),Z1214,(R u101 Z2322 101),Z3613⟩,⟨(R u15 Z530 15),(R u85 Z1488 85),Z2677,Z3841⟩,⟨Z814,(R Z1653 u92 92),Z2900,(R Z3954 u14 14)⟩,⟨Z1038,Z1958,Z3297,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
