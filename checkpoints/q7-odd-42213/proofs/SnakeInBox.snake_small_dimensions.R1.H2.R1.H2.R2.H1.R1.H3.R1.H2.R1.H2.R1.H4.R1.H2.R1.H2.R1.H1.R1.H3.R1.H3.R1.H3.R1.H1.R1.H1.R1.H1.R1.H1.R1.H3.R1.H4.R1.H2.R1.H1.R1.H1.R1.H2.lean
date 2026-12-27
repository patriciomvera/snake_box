import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2601279 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301697636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1387141674136125476) (lf 68725987057749) (lf 3187075)) (node (lf 10035244958226898321416) (lf 140200686117047) (lf 59930430971941) (lf 3440961)) (node (lf 10478164998020038557708) (lf 1477237857751433224) (lf 139104396091565) (lf 3178861)) (node (lf 1925295) (lf 6107619411) (lf 2056315) (lf 12886278208))) (node (node (node (lf 4630814725) (lf 17047683198) (lf 4630814725) (lf 4630814725)) (lf 16711606453) (lf 139103053766813) (lf 3293453)) (node (lf 12013723795) (lf 565315) (lf 128108608413863) (lf 3539273)) (node (lf 15100813457) (lf 14832771277) (lf 69826438094895) (lf 3449251)) (node (lf 15906218125) (lf 119311307530437) (lf 1711436586065690684) (lf 13087703092))) (node (node (lf 10134560903) (lf 16845889723) (lf 1843415) (lf 3490077)) (node (lf 46732801122309) (lf 97926681115943859833552900) (lf 128108608659625) (lf 3408215)) (node (lf 125905424130181) (lf 1712335) (lf 13577312605488510992432) (lf 3539327)) (node (lf 16040583343) (lf 14564384967) (lf 2089087) (lf 15302312036))) (node (node (lf 9887797121270329483268) (lf 139100906021045) (lf 15101305049) (lf 3211569)) (node (lf 14429905047) (lf 56630687883271) (lf 1925347) (lf 3514795)) (node (lf 127005875298439) (lf 6510223377) (lf 1007699) (lf 139648446742556)) (node (lf 132503030800529) (lf 1810651) (lf 141304358969569) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 12148170917) (lf 68725987057693) (lf 3252619)) (node (lf 7674566190327676371080) (lf 12819292335) (lf 13134550210374361710628) (lf 3547567)) (node (lf 6936696433977169445004) (lf 1695949) (lf 130307497500845) (lf 3211631)) (node (lf 4094042157) (lf 14295916691) (lf 8523833435) (lf 14362673238))) (node (node (lf 11074117765) (lf 16711688373) (lf 139103322218701) (lf 3457297)) (node (lf 1220629) (lf 1614019) (lf 1071984270166999206) (lf 3260747)) (node (lf 417827) (lf 13758931085) (lf 132507192058031) (lf 3391869)) (node (lf 4228259887) (lf 990910679573217476) (lf 141304224768237) (lf 125356405981236))) (node (node (lf 11208417415) (lf 1548349) (lf 1794263) (lf 3309861)) (node (lf 117110136348821) (lf 125908377182341) (lf 136905372803301) (lf 3539287)) (node (lf 8412526040113757855906) (lf 13893165199) (lf 132507192107241) (lf 16644177936)) (node (lf 62126769446959) (lf 118211661586583) (lf 210015244632126) (lf 16107618416))) (node (node (lf 112710479126669) (lf 139100905971885) (lf 15101272225) (lf 3391797)) (node (lf 18790662164) (lf 127008023044231) (lf 62129722662989) (lf 3391845)) (node (lf 11879653543) (lf 123709085573265) (lf 679987) (lf 1490979)) (node (lf 3959857203) (lf 2056411) (lf 141304224751841) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 2031723) (lf 1335443) (lf 1335443)) (lf 12148056213) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 7674638256168252833928) (lf 1581121) (lf 1044961022799544484) (lf 3293509)) (node (lf 8117414157133615890572) (lf 1794243) (lf 1957999) (lf 3408241)) (node (lf 7315365933) (lf 8043744303020015894674) (lf 16980598971) (lf 1376363))) (node (node (lf 13221798021) (lf 136352328237236) (lf 121510330736797) (lf 3408153)) (node (lf 46732801122323) (lf 1613893) (lf 1908841) (lf 3457359)) (node (lf 1466531) (lf 1695823) (lf 140203773452463) (lf 3506557)) (node (lf 4228243471) (lf 990910679573102740) (lf 139105067049149) (lf 138550545711156))) (node (node (lf 1122313) (lf 35738221977645) (lf 2089175) (lf 3162411)) (node (lf 5838659603) (lf 1630279) (lf 1080992019110461608) (lf 3293533)) (node (lf 1324083581831888902) (lf 1712209) (lf 132507057856689) (lf 105563585773596)) (node (lf 11216124826914795126800) (lf 136904298930391) (lf 17114816751) (lf 116561118134336))) (node (node (lf 1215997189231337478) (lf 9298023808194401697964) (lf 123709890961569) (lf 3162431)) (node (lf 1269787) (lf 4765294601) (lf 68726792429613) (lf 3539301)) (node (lf 11342749833) (lf 132505178579089) (lf 2056371) (lf 14228414548)) (node (lf 12148170899) (lf 1810525) (lf 141303956250849) (lf 16644735060)))) (node (node (node (node (lf 2483101701) (lf 16644964464) (lf 2483101701) (lf 2483101701)) (lf 12819292327) (lf 139103322218715) (lf 3514795)) (node (lf 10134659219) (lf 175926223028272) (lf 13208364209916567371846) (lf 3408201)) (node (lf 1564827) (lf 6241787981) (lf 69826572574799) (lf 3539313)) (node (lf 12684992677) (lf 1531274456545771540) (lf 9372081034554964132026) (lf 16912810108))) (node (node (lf 1543626759) (lf 12819341499) (lf 9298154428528259072156) (lf 3522841)) (node (lf 3556941829) (lf 5704818693) (lf 7584161893) (lf 3473749)) (node (lf 55528894275589) (lf 5302181903) (lf 9372022478413690945710) (lf 3408255)) (node (lf 16040468655) (lf 1540278906820018198) (lf 1153060609606910140) (lf 1597622))) (node (node (lf 92918464454791) (lf 68723839311901) (lf 193520556802128) (lf 3309867)) (node (lf 14429642899) (lf 5839052807) (lf 876643) (lf 3408225)) (node (lf 100616656707719) (lf 6510223437) (lf 9445818464107209818288) (lf 125354795368476)) (node (lf 97318390276241) (lf 136354476007638) (lf 141304359002353) (lf 131954281152576))) (node (node (lf 11745239183) (lf 69823350956091) (lf 106993846205060452603936802) (lf 3326271)) (node (lf 14698127515) (lf 1477237857751449668) (lf 139104396091621) (lf 3457383)) (node (lf 10994736881380318609442) (lf 1728595) (lf 137454121795762) (lf 2031651)) (node (lf 6863008549520194945170) (lf 68725718605909) (lf 9482770506747171569856) (lf 16644751446))))) (node (node (node (node (node (lf 1106053) (lf 16644866148) (lf 1106053) (lf 1106053)) (lf 1387141674136125460) (lf 53332555767837) (lf 3195139)) (node (lf 10035389090457605750792) (lf 140200686117039) (lf 59930162274341) (lf 3473729)) (node (lf 103914386186389) (lf 647245) (lf 132507057627309) (lf 3244397)) (node (lf 1053944579064430754) (lf 5839151123) (lf 8523849851) (lf 1376323))) (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (lf 12953510057) (lf 123709890928845) (lf 3211535)) (node (lf 12013756563) (lf 581699) (lf 127008828350631) (lf 3162443)) (node (lf 123705863938193) (lf 15906513101) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 8707709976289488437388) (lf 117112149942421) (lf 1711436586065559612) (lf 116560312827956))) (node (node (lf 11208302727) (lf 12550824091) (lf 1843407) (lf 3522845)) (node (lf 117108525670547) (lf 125908377247941) (lf 136905372803303) (lf 3424599)) (node (lf 125906229502117) (lf 14027448463) (lf 13577312605488510795824) (lf 11275468816)) (node (lf 16040452239) (lf 14564384919) (lf 210015244730478) (lf 15436529766))) (node (node (lf 86321394720901) (lf 139100906021021) (lf 17248821469) (lf 3244337)) (node (lf 118209782145159) (lf 98531217821735768159698950) (lf 2056427) (lf 3539297)) (node (lf 6715398561535624495238) (lf 7583965201) (lf 1007667) (lf 1376291)) (node (lf 7084346957107568115856) (lf 14832853203) (lf 141304358969537) (lf 876611)))) (node (node (node (node (lf 1204359) (lf 16644882534) (lf 1204359) (lf 1204359)) (lf 12148170901) (lf 68725718556749) (lf 3260675)) (node (lf 7674638247921714299016) (lf 140200551833775) (lf 13134568226422339960868) (lf 3178821)) (node (lf 8117288054694580748428) (lf 1794253) (lf 139104127393965) (lf 3285391)) (node (lf 7315267629) (lf 14698602707) (lf 8523833403) (lf 15033761888))) (node (node (lf 13221601413) (lf 16711590057) (lf 123709890863261) (lf 3211543)) (node (lf 1946329107) (lf 1630403) (lf 1044962122311188646) (lf 3293515)) (node (lf 811043) (lf 15906611405) (lf 140203907735727) (lf 3416479)) (node (lf 7449485359) (lf 990910679573217428) (lf 141304224768221) (lf 15772057652))) (node (node (lf 13355901063) (lf 35738222026805) (lf 2089179) (lf 3211559)) (node (lf 810733704834072708) (lf 954875284410613892) (lf 132506789388457) (lf 3359067)) (node (lf 8412490009117514285188) (lf 1958095) (lf 141303419363565) (lf 11275567132)) (node (lf 35737416605713) (lf 972895731106496662) (lf 141304358985967) (lf 2031798))) (node (node (lf 112711552868493) (lf 139100905971869) (lf 17248821457) (lf 3424565)) (node (lf 153933104447496) (lf 1035945575865442498) (lf 68727060930637) (lf 3424613)) (node (lf 11342766217) (lf 132505178595473) (lf 1666398938913718322) (lf 1491107)) (node (lf 3557187603) (lf 1794203) (lf 141304224751809) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 2031851) (lf 1597587) (lf 1597587)) (lf 846776247694688404) (lf 105181121531399715726917660) (lf 3416479)) (node (lf 1204243) (lf 35738356260913) (lf 1062975421309026468) (lf 3342661)) (node (lf 1319063) (lf 1053962173398220994) (lf 69826572574823) (lf 3441009)) (node (lf 11879686309) (lf 1744981) (lf 17114816731) (lf 1925288))) (node (node (lf 1105927) (lf 136352328220840) (lf 139103053717661) (lf 3424537)) (node (lf 1946329093) (lf 5704884293) (lf 62129454243941) (lf 3375445)) (node (lf 1859747) (lf 5436465223) (lf 131407143362735) (lf 3539325)) (node (lf 7449600047) (lf 1761367) (lf 141304224653533) (lf 139650057355316))) (node (node (lf 73735) (lf 35738221977629) (lf 2089167) (lf 3195179)) (node (lf 5838659591) (lf 5839118407) (lf 1117024664621449384) (lf 3342685)) (node (lf 1324114368157466630) (lf 6510223439) (lf 9445818464107210014928) (lf 116558702215196)) (node (lf 97318524493969) (lf 136904298930389) (lf 140204578824383) (lf 117660629778496))) (node (node (lf 1216014783430647814) (lf 9298023808194401697948) (lf 9445746396616225063072) (lf 3211583)) (node (lf 1270064576834265106) (lf 5436399625) (lf 110016382146554406048989228) (lf 3359079)) (node (lf 15637815465) (lf 132506252353681) (lf 1859795) (lf 14362632278)) (node (lf 12550856883) (lf 53332555817045) (lf 141303956250817) (lf 138552693194836)))) (node (node (node (node (lf 4630585349) (lf 138554572243056) (lf 4630585349) (lf 4630585349)) (lf 12282290327) (lf 123709890977949) (lf 3547567)) (node (lf 10403094675) (lf 175926223011888) (lf 13208364209916567371814) (lf 3424585)) (node (lf 855771900466610318) (lf 6241755205) (lf 69826572574767) (lf 3359091)) (node (lf 11611185293) (lf 1531270608053633044) (lf 2072701) (lf 17047027838))) (node (node (lf 2617434119) (lf 12685107379) (lf 15101288663) (lf 3277083)) (node (lf 5704425477) (lf 6778560517) (lf 1621357445551800420) (lf 3490133)) (node (lf 10773348923200854310916) (lf 7449731087) (lf 1974385) (lf 3441023)) (node (lf 12819226791) (lf 188022327394326) (lf 1153060609606779068) (lf 14228570196))) (node (node (lf 92918464454789) (lf 68723570810925) (lf 23623114844) (lf 3326251)) (node (lf 118209782145171) (lf 6912794631) (lf 1007723) (lf 3440993)) (node (lf 127005875314855) (lf 7583965261) (lf 9445818464106941382832) (lf 126454307012636)) (node (lf 132503030833321) (lf 1794139) (lf 141304359002337) (lf 16644571200))) (node (node (lf 13892722831) (lf 69823350956079) (lf 15504023779) (lf 3350935)) (node (lf 1286173) (lf 1477224662940811272) (lf 132507057823949) (lf 3506535)) (node (lf 1433773) (lf 5839167571) (lf 17249018073) (lf 2031779)) (node (lf 1482805) (lf 51133398294557) (lf 9482770506746634698944) (lf 138552827412566))))) (node (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 1387137825643986964) (lf 68725987057741) (lf 3219847)) (node (lf 10035389090457605734408) (lf 12819325111) (lf 13134568226422340206660) (lf 3506497)) (node (lf 88521223348365) (lf 745551) (lf 139104127590605) (lf 3309933)) (node (lf 1417261) (lf 14430150867) (lf 8389615707) (lf 1597608))) (node (node (lf 13221568645) (lf 16711688375) (lf 139103322218709) (lf 3244303)) (node (lf 14161240211) (lf 680003) (lf 131407143297191) (lf 3195211)) (node (lf 303139) (lf 14832738501) (lf 140203907735783) (lf 3219847)) (node (lf 1433647) (lf 121510599237829) (lf 14020088513050138345532) (lf 117659824472116))) (node (node (lf 13355786375) (lf 16845856923) (lf 2089185) (lf 3178789)) (node (lf 117110136283283) (lf 117111747289221) (lf 132506789404841) (lf 3473751)) (node (lf 125906229436549) (lf 1695943) (lf 13577312605488242360368) (lf 12214992912)) (node (lf 8781505959783715618958) (lf 119311441649815) (lf 1720444884832075838) (lf 1491051))) (node (node (lf 112709673787525) (lf 139101174472877) (lf 15101272273) (lf 3309875)) (node (lf 1543675913) (lf 127008023109831) (lf 1941613) (lf 3342691)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 811091) (lf 1376419)) (node (lf 8855301943827497320616) (lf 16846135515) (lf 141304358904033) (lf 2031683)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 12685058213) (lf 51132995575837) (lf 3293443)) (node (lf 7674638256168252850316) (lf 17114325175) (lf 1062977070778040516) (lf 3227973)) (node (lf 8117414157133615939732) (lf 1925325) (lf 8855504637150434525356) (lf 3342703)) (node (lf 3020201997) (lf 14430134419) (lf 17114833147) (lf 15302197348))) (node (node (lf 11074183301) (lf 16711688361) (lf 139103322218653) (lf 3277079)) (node (lf 3556941843) (lf 1728707) (lf 1071984270166769830) (lf 3342667)) (node (lf 1351843) (lf 15906480269) (lf 132507191861423) (lf 3441021)) (node (lf 4228243495) (lf 972894631594852500) (lf 141304224768189) (lf 131953475846196))) (node (node (lf 13356032135) (lf 68723839311931) (lf 17114521807) (lf 3227943)) (node (lf 954862087049461892) (lf 1026932878448541828) (lf 136904835899561) (lf 3178845)) (node (lf 8412526040113556504708) (lf 1695887) (lf 132507192107185) (lf 98966515908636)) (node (lf 62126769446957) (lf 123709622509781) (lf 17249067259) (lf 16912924796))) (node (node (lf 95118293049477) (lf 139100905906333) (lf 15101206689) (lf 3506485)) (node (lf 18790662152) (lf 963883583311200390) (lf 68727060930605) (lf 3457381)) (node (lf 15637749927) (lf 132506252353741) (lf 2056419) (lf 548899)) (node (lf 11289668610479358230546) (lf 14698569883) (lf 141304224686305) (lf 15772319828)))) (node (node (node (node (lf 873787397950718084) (lf 16912449643) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282388647) (lf 105181121517887267174711324) (lf 3449251)) (node (lf 1812127763) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3293511)) (node (lf 1319055) (lf 1679437) (lf 62129856897103) (lf 3457393)) (node (lf 12685025453) (lf 51132995510293) (lf 17114816699) (lf 16107503728))) (node (node (lf 1543577607) (lf 4228341811) (lf 139103053652125) (lf 3473689)) (node (lf 3557007381) (lf 6778626117) (lf 7047274597) (lf 3391829)) (node (lf 1351717) (lf 7449747535) (lf 8855513644349823500462) (lf 3359103)) (node (lf 91277957943850287122137102) (lf 188022327492678) (lf 141304224653501) (lf 12886392896))) (node (node (lf 73733) (lf 68723839311925) (lf 1144037465285902542) (lf 3244331)) (node (lf 1252047976952643590) (lf 6912860231) (lf 893035) (lf 3318163)) (node (lf 100617059377319) (lf 7583965263) (lf 9445818464107210014896) (lf 117658213859356)) (node (lf 132503030849705) (lf 123159866687700) (lf 1153061709118554302) (lf 125357211287616))) (node (node (lf 9731956871) (lf 9298023808193998979228) (lf 1859683) (lf 3244351)) (node (lf 10537361555) (lf 5436383241) (lf 110016824881924623630434348) (lf 3408231)) (node (lf 8560081976655523119240) (lf 1080987069898670284) (lf 1859763) (lf 1925283)) (node (lf 12282388627) (lf 68725987057755) (lf 141303419248833) (lf 139652204838996)))) (node (node (node (node (lf 2483200005) (lf 139654083887216) (lf 2483200005) (lf 2483200005)) (lf 855784546461073558) (lf 139103053766869) (lf 3383707)) (node (lf 12013707411) (lf 12953559201) (lf 13208337187768711561254) (lf 3457353)) (node (lf 10805813393) (lf 7315628109) (lf 69826438291535) (lf 3391859)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 68726792364093) (lf 12215287860))) (node (node (lf 4764917767) (lf 12685107355) (lf 1843419) (lf 3391773)) (node (lf 5704687637) (lf 55531042086981) (lf 132506789404901) (lf 3539285)) (node (lf 125905692598437) (lf 12322920481182758518798) (lf 62129856716849) (lf 3473791)) (node (lf 11745419407) (lf 14564384979) (lf 1139548160517701820) (lf 14362787926))) (node (node (lf 92368171745412) (lf 68723570810909) (lf 23623114832) (lf 3522863)) (node (lf 12282159239) (lf 56630687948871) (lf 1941739) (lf 3473761)) (node (lf 127004935774343) (lf 62128917192781) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 132503030833297) (lf 6241869907) (lf 141304359002305) (lf 139650862661696))) (node (node (lf 11745222791) (lf 1432213954964701230) (lf 8634112179769926238370) (lf 3375425)) (node (lf 10478020865789331144716) (lf 1477237857080344584) (lf 132507057823917) (lf 3539303)) (node (lf 1532077) (lf 6107603027) (lf 16712016089) (lf 12080971828)) (node (lf 33538661834789) (lf 68725718605853) (lf 9482770504547611443392) (lf 16644833376))))) (node (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 1387141674136010772) (lf 53332555702301) (lf 3227907)) (node (lf 6493974569610265067656) (lf 140200551866551) (lf 13134568226422340206628) (lf 3522881)) (node (lf 103914654638229) (lf 12175328519692063703106) (lf 139104127590573) (lf 3342701)) (node (lf 3288703013) (lf 14698586323) (lf 8389615675) (lf 14228455508))) (node (node (lf 10000375941) (lf 16711606441) (lf 123709890928797) (lf 3293455)) (node (lf 7748434236364146507923) (lf 811075) (lf 1071984270166999238) (lf 3244363)) (node (lf 319523) (lf 15906480325) (lf 132507192058063) (lf 3375485)) (node (lf 3288719399) (lf 119311307415701) (lf 1711436585126035516) (lf 123157382692916))) (node (node (lf 13355835527) (lf 9224227824150620029082) (lf 17114554583) (lf 3227941)) (node (lf 117108525670533) (lf 125907840311429) (lf 136904835915945) (lf 3490135)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 13577312604388730732592) (lf 131951059927056)) (node (lf 1450033) (lf 14430134471) (lf 210015244730430) (lf 1925302))) (node (node (lf 95118293082253) (lf 139101174472861) (lf 17248821465) (lf 3375413)) (node (lf 153933104447496) (lf 127007486173319) (lf 68727060930661) (lf 3375461)) (node (lf 11342766245) (lf 132506252353743) (lf 811059) (lf 12080930868)) (node (lf 1466419) (lf 1794259) (lf 141304224751857) (lf 2031811)))) (node (node (node (node (lf 1597575) (lf 139653412798566) (lf 1597575) (lf 1597575)) (lf 12685058197) (lf 68725718556701) (lf 3326211)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 1062977070778040484) (lf 3260741)) (node (lf 8117414155484147122316) (lf 1794255) (lf 9298240007368015970476) (lf 3375473)) (node (lf 7315234853) (lf 14698569875) (lf 16980599003) (lf 15436415078))) (node (node (lf 13221666949) (lf 105565331554472) (lf 139103053717709) (lf 3375385)) (node (lf 5704425491) (lf 1859779) (lf 1071983720075411622) (lf 3359055)) (node (lf 1368227) (lf 8707854109071898083468) (lf 140203773452495) (lf 3473789)) (node (lf 7449468967) (lf 990909030104334484) (lf 139105067180221) (lf 16644472884))) (node (node (lf 7305658333200028598407) (lf 68723570860085) (lf 1761487) (lf 3309863)) (node (lf 1237015) (lf 1026937276495052932) (lf 136905372803241) (lf 3277149)) (node (lf 1368103) (lf 16040714383) (lf 141303419347177) (lf 12215091228)) (node (lf 62126769446929) (lf 136903762043093) (lf 17249067247) (lf 17047142526))) (node (node (lf 112711552966797) (lf 7084401006900703232156) (lf 123709890961617) (lf 3522869)) (node (lf 18790645768) (lf 1035941177349128326) (lf 68726792429645) (lf 3506533)) (node (lf 11879653541) (lf 123709085556881) (lf 2056403) (lf 1597603)) (node (lf 12282405043) (lf 16846119067) (lf 141304224555201) (lf 131955623329876)))) (node (node (node (node (lf 872488965) (lf 17046683755) (lf 872488965) (lf 872488965)) (lf 12282388631) (lf 123709890978005) (lf 3482023)) (node (lf 5570224147) (lf 175926223028284) (lf 1892455) (lf 3375433)) (node (lf 1269911) (lf 5436448837) (lf 62129856897071) (lf 3482023)) (node (lf 15906250925) (lf 1531274456545771588) (lf 16846119099) (lf 2031784))) (node (node (lf 4764803079) (lf 4228341787) (lf 8265136760400524181660) (lf 3490073)) (node (lf 5704491029) (lf 6778691653) (lf 7584161895) (lf 3424597)) (node (lf 55528894341157) (lf 7449731143) (lf 9372026984762365821102) (lf 3383707)) (node (lf 11879702695) (lf 188022327492630) (lf 1153060609606910172) (lf 1491011))) (node (node (lf 139273) (lf 68723839311917) (lf 1843297) (lf 3260715)) (node (lf 12282159251) (lf 6912925767) (lf 909419) (lf 3375457)) (node (lf 127005338443943) (lf 62128917192783) (lf 8892402629997261095088) (lf 123155772080156)) (node (lf 132503030849681) (lf 136354006221012) (lf 141304359002361) (lf 15772155968))) (node (node (lf 113809185431687) (lf 1564735) (lf 6913040483) (lf 3277119)) (node (lf 12550643867) (lf 7046995977) (lf 110016824868412175078228012) (lf 3424615)) (node (lf 876603) (lf 1008921229322190992) (lf 1728691) (lf 16107462768)) (node (lf 12550824083) (lf 53332555816989) (lf 9482770506747171700928) (lf 123159664394326)))) (node (node (node (node (lf 4630683653) (lf 16913465468) (lf 4630683653) (lf 4630683653)) (lf 12282405033) (lf 121510733455517) (lf 3178765)) (node (lf 14161191059) (lf 17248559265) (lf 13208364209916567142438) (lf 3490121)) (node (lf 15100813469) (lf 14027432133) (lf 69826438291503) (lf 3252619)) (node (lf 15906349229) (lf 1531274456545656852) (lf 1711436586065690716) (lf 105565196386356))) (node (node (lf 4765048839) (lf 16845873339) (lf 15101255887) (lf 3440925)) (node (lf 46732801187861) (lf 55531042021381) (lf 136904835916005) (lf 3359063)) (node (lf 125906229469349) (lf 14027448519) (lf 13577312605488510992464) (lf 3506559)) (node (lf 16040452263) (lf 119311441748167) (lf 1153060608667254972) (lf 15033876576))) (node (node (lf 1155085) (lf 139101174472891) (lf 193520556802128) (lf 3178801)) (node (lf 14429642887) (lf 47834057990151) (lf 1958123) (lf 3490145)) (node (lf 127005875364007) (lf 7584096337) (lf 1007715) (lf 16644276252)) (node (lf 132504104607913) (lf 12765696388745191374874) (lf 141304358969585) (lf 14228676692))) (node (node (lf 44533509398537) (lf 140200686117051) (lf 1876069) (lf 3408193)) (node (lf 10478164998020038606868) (lf 1477237857751449608) (lf 139104396091597) (lf 3211625)) (node (lf 1532079) (lf 5704933395) (lf 140754200363224) (lf 1491112)) (node (lf 29140480991253) (lf 53332555767885) (lf 3162371) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed2412c2d70769 0x10cc3af482785ba 0x20a612482530b7a 0x20ae31987210db5) (w 0xeda416c5830b8d 0xa0c0c1482f86f6 0x15842e3427f84fe 0x20c639586e88507)) (q (w 0x151c24588338e22 0x187435f83ba906b 0x20e607688378c5e 0x1afa41dc0bd0405) (w 0x1a5e34b883d8e6e 0x1b6441fc72b0e51 0x116c421c59f1083 0x4ea422c4ef080a))) (q (q (w 0x42ff86010c8a 0x211e2ba84a88c8b 0xb32424c5130b89 0xea41d584f9005e) (w 0x212e1c3858f0b6e 0x21361db883d0c5d 0xc4a427c05701da 0xeda428c443087a)) (q (w 0x30c00a48538ad2 0x21561d483ab005e 0x215e2db856f0755 0xe6242cc58d0b6d) (w 0x1cdc39a485b86f6 0x1c4242fc72710bb 0x218629f859f107e 0x94c431c0b50405)))) (q (q (q (w 0x175c42c48658ad2 0x1ebc3d887b310cf 0x21a623b84988f63 0x21ae2c685dd0b75) (w 0x21b635f87370d65 0x21be33587210c7d 0x1c6e30e871b0ad5 0x1a92438c72b0cfd)) (q (w 0x1cdc36b48738e4a 0x21de22e873510eb 0x15fa436c86d0735 0x1c8433548798bae) (w 0x186436f845c90f7 0x151243fc68510fb 0x1c5c36248818e1e 0x1cac35a48838df2))) (q (q (w 0x1afa443c6d9110b 0x1b6422f487590ea 0x222e35a86131113 0x1a14446c6e10dbd) (w 0x22464388668911f 0x1ada449c5830b85 0xe7431f88958e42 0x19b4102463f8202)) (q (w 0x170a44bc6bb0c32 0x226e1da88998ac2 0x16e244ec72b0db1 0x21fc14d489f8b1a) (w 0x228e0ae804e9143 0xa62452c7370cf9 0x229e39a861d0cfa 0x158c0f485c304f9))))) (q (q (q (q (w 0x22ae27c85be9153 0x1aaa320c6190c81 0x5e418386590daa 0xce419d889a915b) (w 0x5e4308865a8677 0x5660ac804e8cb7 0x60a44dc5670911 0x144c2e448af8b22)) (q (w 0x22ce21983aa9163 0x22d620f84310625 0x5245bc72b0cd1 0x16fa3f3c77b0fce) (w 0x19b245cc43509fe 0x22f635d88bb8dc2 0x1ae244bc8970735 0xe6c45fc6ed0e2e))) (q (q (w 0x3d405348c18912 0x231606181f51187 0x1cd2143c2870305 0x229c2e448a5914a) (w 0x231e445839e914f 0xf2a464c6e10d75 0x13942df48cb8aee 0x1bce39b86f2919b)) (q (w 0xc4a467c5890b8d 0x15a41cd48d18842 0x196632c817891a7 0x23561f083250625) (w 0x235e28081db0ab9 0x8a40b1817f03f1 0x1cb246cc12f045a 0x22d442a48db90f6)))) (q (q (q (w 0x237646d85a2916b 0x237e3de815b0f11 0x23561d688d50755 0x5fc1f485cd0b31) (w 0x19f414b45cd8302 0x21c6438872891c3 0x56c3c348e3852e 0xfae1f5845491cb)) (q (w 0x15e222ac11b068a 0x237410048e78b2e 0x80a46ec25d0812 0x27446a48e98ad2) (w 0xe1410a822f11b2 0x178c0bf859891ab 0x23ae097822f02c6 0x148c18388730e11))) (q (q (w 0x22d2476c27b10e7 0x4bc15582ed070a 0x1c8436148ef809a 0x23c61da873b0d87) (w 0x1b6c479c7210d35 0x117447bc2ff11eb 0x23ee38f860691f3 0x143a47ec0010caa)) (q (w 0x23fe2468491033a 0x9a613082690305 0xc1c00088fb0d4d 0x210e421845891f7) (w 0x23fa480c8410b45 0x1cac34c49038592 0x123a482c2f90d6a 0x9b40c149078a0a)))))) (q (q (q (q (q (w 0x10d4468490984c6 0x183e308860e91a3 0x15e2308c1f1014d 0x5f42fd81f90b26) (w 0xb2c002850f045a 0x8ac18988ff0716 0xc9c0b384909217 0x4bc22b82ab1216)) (q (w 0x24362b284849217 0x184c35a86e9072e 0x243e0f985788dd3 0x1b1a488c6d908b5) (w 0x85411746c78dc2 0x1b5c22d49138412 0xed435f861d122b 0x2466200837b122f))) (q (q (w 0xe6248dc58f0af1 0x60a48ec403017e 0x163c2c883130a16 0x234448485bf0b76) (w 0x24861ea857e923f 0x19a2491c5830b45 0x4d4102489d913a 0x249e1af845c924b)) (q (w 0xa5a494c84108bd 0x1f52495c45b111e 0x221c22d492d856e 0x24c615582ec925f) (w 0x8b43bf4933868a 0x1e2249bc7b5126b 0x139c3e44939845a 0x238c2d1493b8f82)))) (q (q (q (w 0x24f6448829691c7 0xd7c22f493f8406 0x1ca430986d91283 0x2406480845a9287) (w 0x25162ad81970aa5 0x15fa4a3c3c10afd 0xd141764949879e 0x13415589471297)) (q (w 0x25360268932928f 0x12844a3494f8766 0x6dc0b48162928f 0x254e2ca818292a3) (w 0xa6c438c8710b41 0x8943bf495584aa 0x256627685a092af 0x18e234fc6e10d3d))) (q (q (w 0x33c07646398c36 0x257615b839e92b7 0x1d324afc2b7072d 0x8ac3ce4961816e) (w 0x2254396496382b6 0xac42cf839f12cb 0x259e247849109ca 0x1aec2d185610731)) (q (w 0x19b430a86190e5a 0x25743e0466b8cd6 0x182430380008d77 0x185435b83988c0f) (w 0x168c101872d0ad2 0x18c407746098cd6 0x29e1f780a692d3 0x1df44b5c2210efd))))) (q (q (q (q (w 0x25be1c588e692db 0x18224b8c2b70f51 0x1df44b9c0bd04aa 0x196c38649758802) (w 0x25de06780e88e1b 0x25d24bcc2b70f81 0x25cc4b1858312d6 0x1df24b1c4010b06)) (q (w 0x1e324bac79d02b6 0x25ee4bc815b056e 0xbea167c031059d 0x60a4bec45f11ea) (w 0x17cc3d6497f82ae 0x26063d4879f09ce 0x19ba4c1c5f30f01 0x1cb42cf461b8c36))) (q (q (w 0x17cc35b893b0c2a 0x5e235bc7b50d76 0x1a6417c46bb91fa 0x1ca425c835f0c26) (w 0x25c42f9859f0f5a 0x23f6200879f1302 0x23f405e84010d6d 0x1ade16889470b06)) (q (w 0x56c47ec2250f01 0x8b43c646b78d6e 0x1ade4b186b70faa 0x23fc19581110e9d) (w 0xc40168029091a 0x58c0bd8181028e 0x4bc2f9829f044a 0x59c3c081670b36)))) (q (q (q (w 0x18244b3824904ba 0x1df20c0c583017a 0x1adc0c0879f045a 0x251c25184a1009a) (w 0x58a0c0c9630802 0x15e42cc817f0442 0xb2c1c681f10616 0x12342478031002a)) (q (w 0xa7e026812f0556 0x166c09785cd02c5 0xe340f885790442 0x4bc2488145002a) (w 0x5ec4c1850e8d6f 0x1adc193822102c6 0x4bc15584dd0456 0x166c25184a1009a))) (q (q (w 0x1ade0c08963128e 0x4fc165830d053d 0x1adc246848f0062 0x128415585c10302) (w 0x1ade2cd83930946 0x1d0c1af805712f9 0x6f40db808b0f2a 0xa7c2ca85df0306)) (q (w 0xc3418f83290af2 0xb2c02e838d03e2 0xc409f8143002a 0xaac246848f0562) (w 0x176026812f05a2 0x117c14fc35f0f29 0x184c36c879b0bbe 0x15e42c0859f0e52))))))) (q (q (q (q (q (q (w 0x51400a838d03e2 0x1394026812f0556 0x143c2ef879a83e3 0xc9c110816302f6) (w 0x137411581f10922 0x166c026812f00ba 0x7c6335820280bb 0x95405e830d8ac6)) (q (w 0x1e043be866b92e6 0x10043cd85e30f3f 0xe4c485848e92cf 0x16540fb85789217) (w 0x4f400a8183071a 0xaac2fd890b0282 0x1f5c026812f08ae 0x16562ef87dc83ef))) (q (q (w 0x10042cd866b03ee 0x55c11689670f3a 0x1adc02e896702b6 0xb941c984a30942) (w 0xe7a02ec9470802 0x12e41af82b7120a 0xbe20fbc81d100e 0x1a7425c86b786be)) (q (w 0x1f641cf86b90c2e 0x7dc2f187d5125a 0x7dc2f9859483ef 0x7ec05e866b0302) (w 0x1744a3840105a2 0x165632a817883ef 0x185e3cd815b0f9d 0x1e0232ac55f0909)))) (q (q (q (w 0xc1a3eac5f30456 0x8a42fd46a78d4e 0x1f542e0859b08ae 0x6064a389630302) (w 0x1b7438ac7170e29 0x1f5e47a82f88fab 0x241625c87d988be 0x242e3c6835f056e)) (q (w 0x10042ef892d8f2a 0x258e168822b0f36 0x177c3d6835f1209 0x258c3d987a912e2) (w 0x100402e81f70302 0xbe202ec2d1128e 0x243a0c0c2b70972 0x5a40c181630b22))) (q (q (w 0x4bc2ad8945036e 0x19a4395863083ef 0x8340cc8146920b 0xc416583250b7e) (w 0x59c4894945891a 0x258e41886989227 0x14144a249678916 0xd9425c883492e7)) (q (w 0x22c3a18795039e 0x6f40db8023056e 0xc8c0c1814b0f1a 0x139428584ff065a) (w 0x16442718135025e 0xc842a9892c8297 0x52241ac2d107e2 0x16fc496c20d0332))))) (q (q (q (q (w 0xc4c4b9814b106a 0x244c2bc858f09c6 0xe4c09782ab0522 0x5ec0b1414b82ce) (w 0x4bc11482250292 0x25140a4c78102ce 0x20d60b38393025e 0x23620a4c1670291)) (q (w 0x8244898147000a 0xc4c2c78579042a 0x13740ce81490a0a 0x4bc155814b106a) (w 0x15fc1df8167009a 0xb9425184a50942 0x1e340c087948293 0x117436d86150d36))) (q (q (w 0xb3c19783510297 0x8261c982d10556 0x19a435a88d30409 0x117436c82cf8c26) (w 0x1e543be835f017a 0x66c104848d0562 0x4bc0af82210306 0x4d40b384a30942)) (q (w 0x1dfc15582e50626 0x138c2d5858f0b22 0x59c48984a30af2 0x8260a485eb0bce) (w 0x1e541f882d11215 0xc4246892d0b7a 0x8242b7838d002a 0x1284026812f0556)))) (q (q (q (w 0x5242f381670946 0x12e44b381808413 0x1e543c6835f056e 0x15e41c583130a0a) (w 0x82426e84e50b52 0xb4415581671226 0x17ac09a82e50946 0x8120a4c1490bce)) (q (w 0x13e44bd4209817a 0x100c2aa8351118e 0x1d3c1df816903ee 0x1f1c2f3891f0afe) (w 0x4bc15580bd0f92 0xb940ad8157009a 0x20d625084a50946 0x2dc27c8971118d))) (q (q (w 0x1d342aa83510806 0x247c1df816903ee 0x1eac3d685e70afe 0x13409782ab106a) (w 0xb9425184a50942 0x1a720b4c22b02ae 0xefe31a81f78e2e 0x7e234ec0bd12c1)) (q (w 0x23d422e40a38146 0x1f041af874d8302 0x112418947ab85a2 0x1eac247890709ba) (w 0x52417284a30556 0x5a60b484a102b6 0xac430986b5073d 0x242c22f84910db2)))))) (q (q (q (q (q (w 0xd7c3a58403016e 0x1eae34082988d6b 0x60c41ac0f7048d 0xe2c2de83130a16) (w 0x242415588d10ade 0x123c0a548d18f26 0x85446885790b52 0xaac0af891f0432)) (q (w 0xd7c29d82e5025e 0x1e4c25084a30d6a 0x5a40a4877f05a2 0x52e415845e8293) (w 0x141c24746b581de 0x2366158839a91a3 0xf042bf85e70f29 0x5260b481490942))) (q (q (w 0x18c20b4c5630b8d 0x17fc000490b910a 0x56c3cc45ff8c02 0x1740a489138f9a) (w 0x52641e866680bb 0xeea48fc40308b5 0xb4448c492d819e 0x254e2718952928b)) (q (w 0x100433589390fa5 0x1e9249cc05d128a 0x244c4a289390456 0x184c488493980ba) (w 0x251449c87889223 0x1e6a489c05d1226 0xbd422e493982b6 0x1acc36b80ef0736)))) (q (q (q (w 0xed435f861d0c5e 0xbd605e82d106f6 0x1a044a2c7210c65 0x237a4b3c0e912c3) (w 0x1444ad42f585ea 0x1d1408e808f08aa 0x1b5c22e835106ca 0x1f2435f861d0c5e)) (q (w 0x6dc22b82d1076a 0x8ac0b181bd0376 0x13409782210e9e 0x175c2f382f512ea) (w 0x6de1bd805d1226 0xdec0db8403122d 0x8ac3c441b785a2 0x17417a8975036e))) (q (q (w 0x6ee2c685d4836f 0xed20dec12f12a1 0x100c3a742f586f6 0x1740db892088ab) (w 0x17625084570726 0x6de0ab815f0efd 0x1c3246fc19f04dd 0x171c0d9852304f2)) (q (w 0x1b5c493470d8b86 0x254602a80ee9227 0x56c4adc05d0f75 0x25c41e787bc92e3) (w 0x12840ad857f129e 0x1e1c1e7878892e3 0x15fc02e894f12e2 0x8b44ab494f8942))))) (q (q (q (q (w 0x174472895a92e3 0x23962bd894e80bb 0x1d2c4adc43310a9 0x19a41da886506f2) (w 0x1b6430e86130d7e 0x1df41af845d0dae 0x1e543c082ab05a2 0x12e43eb845c92e7)) (q (w 0xb0c3c6879506be 0x16ac18983a90562 0xf1c2bc84e30b1e 0xaac4b98789068a) (w 0x128c026812f05a2 0x253c02e85e70bd6 0xf1e472821502b6 0x1b6414d853d08b9))) (q (q (w 0x170c33486130cfe 0x1cd41da856110ca 0x3f229ec2530d7e 0x18ac03080d5012a) (w 0x180430283150c3e 0x112432886530626 0x9e413d81cd02f2 0xa6c00c803500ae)) (q (w 0x81c07480ef052e 0x18f433486330d0a 0x1b7c30986150c32 0xd7c22e86d90db6) (w 0x1f241728253016a 0x1da43e287c70f3a 0x179c3a782ab0f7a 0x1ef22d5c5eb0f6a)))) (q (q (q (w 0x16ac2198855070a 0x16ae026812f0556 0xed43a7837912b5 0x1b5c30e86bf0a7a) (w 0x1e743e4835f08ba 0xb4415585ab0f6a 0x1742f3804d025e 0xf1e4a785eb078e)) (q (w 0xaac1e383cf1295 0x1f3a1e3c05d009a 0x24e44a783c70bae 0xf1e4a785d7078e) (w 0xf1c29ec22b12d5 0x16ae1648490878f 0x3ba300c5690771 0xfa447546058172))) (q (q (w 0x1ed411688d50af2 0xf3c02682ab0f8e 0x10244804615870a 0x1f1c12a88b50e9e) (w 0xaac30a83850f9a 0x18561e7804d025e 0xb9430a85830f99 0x17429e83c70946)) (q (w 0x186602689308c2b 0x168a30ac6151299 0x19a439482030ac6 0x244433446138c26) (w 0x2d412a82030c3b 0x158c480461f8812 0x187e12a84090c3e 0x18ae30c83cf11dd)))))))) (q (q (q (q (q (q (q (w 0x1ed41a2861f0e9e 0x1f343e387cf0bc6 0x178e30a805d078e 0x185631b88bb0405) (w 0xeec30fc87508b9 0xefe1df80ec8c67 0x178a31ec4090e95 0x178c0ad8781044a)) (q (w 0x1b7e16483b08cd3 0x178c0ad83c70f31 0x18ac31e8900878f 0x8542bc84e30b02) (w 0x17425182e5070a 0xf1c12a85e302b6 0x7d42bc43c78cd2 0x30c46144a38712))) (q (q (w 0x18ae1c488c48bc7 0x1f3431ec2270f31 0xaac4a482ec8cd3 0x1e74113877c8e53) (w 0xaac17683c70e6b 0x1741a287290a7a 0x18ca02ec04d0942 0x179c2ad42ed86be)) (q (w 0x100c445891c878f 0x2fc0f844a186f6 0x24f410041f184ba 0x167e273859e8a7b) (w 0x91612282430af1 0x2156276825b0b41 0x9c243ac87508b1 0x5f413a423d847a)))) (q (q (q (w 0xaac428427184e6 0x1244193848e84e7 0x21464b3829a84eb 0x7c2445c2590535) (w 0x56c3df41f1881e 0x251c30b85e10f16 0x1cdc373461780ba 0x22ee2b38486916b)) (q (w 0x1c8433786eb040a 0x19be399872d0d12 0x103c42d89650b45 0x155242dc25d017e) (w 0xf52462c55b0646 0x159424c48d585ca 0xbfa475c3b911cb 0x1e404748ef86c6))) (q (q (w 0x24e628985c29223 0x1cea49ec40f0731 0x11ec25549478e42 0x1f9a4a7c4bf1297) (w 0xd1c29b495b81b6 0x258e4b182fc92cf 0x147e28e851f1159 0x12a24b9c5650939)) (q (w 0x1c84389497588f6 0x25f62af849892f7 0xe744c0c9650b49 0x1baa277c2bd09de) (w 0x1b8437746eb8e42 0x22fe45f84849307 0x1be24a3c9470ded 0x139c2d046f98e2e))))) (q (q (q (q (w 0x144416884ae930b 0x1bb638b86ec930f 0x43234dc97b0d35 0x13e42dc40f781ee) (w 0x122445a86be821b 0x11dc16b82b70772 0x22d602284aa8d7f 0x11ca4bdc56d0ba9)) (q (w 0x183c00049898646 0x262e16b849e8c1f 0x15e2143c28b050d 0x1a24343428b847e) (w 0x7960c981e48d0f 0x260e24589830c6d 0x1bda4a3c9470b91 0x97c0c146f78e42))) (q (q (w 0x2fc49e425f84ca 0x26362b684928e43 0x4c40fc498f8b6e 0x138e271859883f3) (w 0x14d229cc4df0a71 0xaac175453589be 0xbbe15582ee85d7 0xe4223ec2af08f9)) (q (w 0xaa41654391855a 0xb3615482cc8597 0x5920b1c12f02c5 0x137c29b4165825e) (w 0x143626e850c8a6f 0x51a26ec4dd0a1d 0x4b40a64147825a 0x28e12180a2829b)))) (q (q (q (w 0x13da121c4df12cd 0x135427a44df89aa 0x13ce26a84f289eb 0x5420a9c12702a5) (w 0x4a40f64127824e 0x54615082c08253 0x148a0f6c2a305c5 0x136423c42c189ae)) (q (w 0x4ee092813a85c7 0x212a23cc40b09dd 0x135c28f43118622 0x496092864489df) (w 0x227bc60d0001 0x182c000450f8c06 0x147e32881788003 0x5e2291c65302f1))) (q (q (w 0x19740da41798cae 0x4a63328128836b 0xc1a2ccc6a3060d 0x1aa418346038d4a) (w 0x183635583068c17 0xcf2183c6ad060d 0x1ac419e46458d5e 0xf7e36583de867b)) (q (w 0x15aa171c6e505c5 0x1cdc322456b8e3a 0xf7e39b83de8c8b 0x18a22b5c72b0ad5) (w 0x1c5c19e46298e2e 0x18de3708636867b 0x6d2321c6890c85 0x1c8c33841b58d12)))))) (q (q (q (q (q (w 0x147e391851e8ca3 0x143a2ccc7230b31 0x1c94291450f8e4a 0x180e39286028a47) (w 0x1932323c71f0c8d 0x1c7c346464d8e3e 0x195e385868e8ca7 0x5e2000c70b0001)) (q (w 0x1c2c30541798e16 0x188636a86208c17 0x1a42313c6d50c4d 0x1b5434a465d8daa) (w 0x19c636a86d08ccb 0x183227bc6d509ed 0x19ec33c460d8daa 0xab615680148cf3))) (q (q (w 0x52154c2a90029 0xabc00a42ab8556 0x19ee3c28014855f 0x52344c7df0029) (w 0x1ee400a468d8fc2 0x563d080148d1f 0xc4a009c0130625 0x2418946918ede)) (q (w 0x3e00783128013 0x11f2189c7750d21 0x4c4051447d8266 0xabe09982ae8147) (w 0x19ea095c12b05c5 0x1dc434442e38eca 0x1a263b9868c8cf7 0x52346c76b0d1d)))) (q (q (q (w 0xc2c18840158ece 0x1a3e25a86be8623 0x1a460f581e90d75 0x2400780130fcd) (w 0x56c25546959026 0x16440ed826e8d47 0x13e42df85b70aba 0x67c2dd46a58996)) (q (w 0x15bc355c50d0d53 0xeac1d886ad864e 0x181a357c42510ae 0xedc1dd838305b2) (w 0x1aae35585b68d63 0x1aee292815b0951 0x1afe1bf837d11f5 0x231a365c35f0601))) (q (q (w 0xe7a368c403016e 0x80a36ac0ef1216 0x1b8645b888511a6 0x16fc2dd8197115d) (w 0xc3618686088dcb 0xd761ab835d060d 0x1172304c56f0795 0x4316470b8dc6)) (q (w 0xfcc22d40d581aa 0x1c5e22386948c5b 0x16ea38ec3f708b5 0x112434a471f8656) (w 0x2ac27b4723889e 0x1cae39e85c28e4b 0x1cde23b85130931 0x19e03a8067010d))))) (q (q (q (q (w 0x135426d85a11029 0x1dce2c189848edf 0x1f9a3bac5870b45 0x256a3c2c0d901be) (w 0x6ac2e247a181c6 0x6ac2e447b98352 0x2a407747df8352 0x166438084f48fc3)) (q (w 0xb042e1481589aa 0x212e28f865e8583 0x1272457c1890b4d 0x198a01dc03b007a) (w 0x11dc24246638c0e 0x242e1a986a691a7 0x1b3c05780ab0829 0x256e353860b0c0e))) (q (q (w 0x259e26d84d70b85 0x16da4c8c385075d 0xcd42e1499389ca 0x9e414b499588ba) (w 0x195632a85a0932f 0xbfa4ccc4510f9d 0xc4154499b86a6 0x267e0af821c933b)) (q (w 0x25e05780970731 0x2642457c18b115d 0x18dc07449a18562 0x26962af89949347) (w 0x26724d3c2770b8d 0x38410e499d825a 0x26ae2c585c49353 0x26b6306870509e5)))) (q (q (q (w 0x12a24cbc24d132d 0xc024d7c52902be 0x9f247ac45d11ea 0x23dc22f46778cee) (w 0x18e43f0899091ef 0x117447a86e30562 0x251434082968fc3 0x25864b080ee9363)) (q (w 0x26ce21a84210d29 0xc024dac5910b79 0x171a4dbc63503ee 0x163c34a49b990ba) (w 0x26f628885c29377 0x12ac25381bf0305 0x16ec280856d0b22 0xc9416649bf8b7e))) (q (q (w 0x2224e0c3ab075a 0x14a425649c3823a 0x271e2c18900938b 0xb324e4c00f1339) (w 0xeb419289cb8012 0x96447149cd8756 0x21c414b48e38812 0xe141e783aa90e3)) (q (w 0x27462ef8948939f 0x116a44fc5d7113d 0x20ac22e49d38812 0x10043e649d581de) (w 0x100427386e893af 0x276641884848dd3 0x12ac25381bf02c5 0x1eae4a287aa93b7))))))) (q (q (q (q (q (q (w 0xe6223ec4e108f9 0x221e22d84e1910e 0x216238fc71f113d 0x2324eec4ff085e) (w 0x17524efc1d700f2 0x21a4f0c52b051e 0xc9c16649e380ea 0xa8c15082f893cb)) (q (w 0xbe402981ec93cf 0x212c0e841ed8602 0xcd419984989097 0xa6a4f5c45d13d3) (w 0x131435d49ed8396 0x129c30b84a88d77 0x9542d049ef8b82 0x27ce1b0845c93e3))) (q (q (w 0x2186289858310c1 0xec24fac5ed0b6d 0x13e42db49f7884a 0x27ee19f893093f3) (w 0x22d24fec4e50929 0x158448040438086 0x17762ee81ba916b 0xbba4ffc83d105d)) (q (w 0x280e1e58a01868a 0x281628a82d50931 0x2092494c9290b4d 0x50c247497392e6) (w 0x1742544a0789fa 0x11ec2474a09894e 0x246616b89189417 0x283625f847b0919)))) (q (q (q (w 0x283e06b80dd05c5 0x253a508c3850795 0x10cc4354a1382c2 0x11ec5044a1584ce) (w 0x14642e14a17897e 0x344069860e9433 0x286e35383070d62 0x1464169833b0c89)) (q (w 0x126219dc85d107a 0xac41d446459106 0x287615b88c09107 0x23ae41e86f311d5) (w 0x16fa50fc9ff0c5d 0x22fc1cd4a21884a 0x2842511c2b7117f 0x45c0854a2581c6))) (q (q (w 0x21042d341138226 0x45e20284eb1282 0x13ae12b88af0535 0x19b2420c47b0af1) (w 0xbc1d548af9346 0x100c1cf49a38752 0x22f41014a27816e 0x28ae05f82029453)) (q (w 0x16f2516c19d028d 0x186c1014a2f8866 0x28ce2c689e09463 0xf2a378c61b0de1) (w 0x21bc07f4a35868a 0x199c101486f8406 0xc941d64a378e36 0x1a7c4f34a398756))))) (q (q (q (q (w 0x15fa34fc4990df6 0x12fc2bf4a3b8986 0x28fe3438298947b 0xe6a520c4230761) (w 0x17c42bf4a43817a 0x13e42474a4587a2 0x29261658490948f 0x14fa024c0490795)) (q (w 0x51a419c4851066 0xa945214a4b8a12 0x8342474a438542 0x293e02b80ec949b) (w 0xeaa4c4c9890b7d 0xe241d54a51884e 0x2956292855294a7 0x124252bc1a109b9))) (q (q (w 0x28a41cd4a5988f6 0xea42b785b694b7 0x256252ec31f0646 0xd8c2a2495984ae) (w 0x12dc34f4a5f839e 0x1a7e28982a70546 0x279a530c8f30d01 0xd7c41284b70d2e)) (q (w 0x21dc2e449e7854a 0xdc4034809094c7 0x28ce2ec8a3294cb 0x1db63f1876d1095) (w 0x1f8e2488a2d0919 0x17b4455484b8ae6 0x13e42ec85b694cf 0xfc44c94a698b1a)))) (q (q (q (w 0x7fc2b54993890a 0x29b621283a894d7 0x1094537c5db10b1 0x29ce0cd814694e3) (w 0xa5a53ac28d0439 0x4c33d4a7784aa 0x1fb63f6800f0012 0x228e17480751145)) (q (w 0x29e621580690215 0x15520dcc1b90a6d 0x16fc484852903aa 0x29f629284ac94f7) (w 0x51a53fc3d30afd 0x12340cc8a818062 0x16dc2b6848f1507 0x2a162f384f91156))) (q (q (w 0x126424e81af024d 0x2a1e23d86a2893b 0x26d2502c4b71409 0x183a4dac1831212) (w 0x6ea058c0b10182 0x8e40c140c1850e 0x8e62dd85b7033e 0x82e04e820b03f1)) (q (w 0x2a1a348c6910405 0xdec3474a878982 0x102412c89008d1f 0x26c64d880e89513) (w 0x22a545c35f11ed 0x25d2082c08f020a 0x22641db497582be 0x2a360a188d09133)))))) (q (q (q (q (q (w 0x228a547c5250375 0x251c24d48a380b2 0x2a4619382ca928f 0x2712549c36108bd) (w 0xd1c49849c582ae 0x1a8c54bc4a9152b 0x1de411387629533 0x14944f747638ed2)) (q (w 0xcb40d0850c8ed3 0x1de621685ba8a1b 0xeba54dc3a51419 0xb441da4a9d8ade) (w 0x2a860e98910953f 0xed2551c34108e5 0x2a964ca83330ac2 0x2262553c1f31069))) (q (q (w 0x1da24c3c3bb130e 0xc416547698986 0x13fc1b6855c9553 0x262621489889557) (w 0x295a095c2a70255 0x176454742a7865a 0xc861908a5c94af 0x29e2451c0df1145)) (q (w 0x13144e24a5d8246 0xc4620e8310938b 0x1c7a39bc4b30e6d 0x131453d471f8b1a) (w 0x1c7e2eb871e94f3 0xcea53dc4c91509 0xffc183433b86aa 0x2cc3924a8587e6)))) (q (q (q (w 0x4c4e447258ec6 0x29ae535839a9393 0x16fc286c50d0221 0x2ab609c8204951f) (w 0x77628081dd0ab9 0xe64557c8bd040d 0x16dc2dc83f10492 0x2ace19385be9563)) (q (w 0x123c55ac3251551 0xe6c0588a84956f 0xee2058c76312be 0x257e16b838301a2) (w 0x1bc610286f10911 0x24f250fca1f01d1 0x158c2b485a312ca 0x7443b68662927b))) (q (q (w 0x139c49446638ec6 0xb5c24c476d86be 0x15e255dc4771573 0xb7447d4abd8b1a) (w 0x1d8c41783b501a2 0x2afe16b83b891f7 0x159415a84e90909 0x14b4175804e9583)) (q (w 0x14c425642eb8386 0x2b162e585789587 0x1d1e1af83610e8d 0x1512563c42d0b79) (w 0x28620d7c1a7035e 0x21dc49c4a198ac2 0x2b2e2c485c29593 0xeba41dc1e91075))))) (q (q (q (q (w 0xc6422d4acd8ae6 0x179c2bf431988ba 0x1c363b1870c959f 0x17fa277c76309dd) (w 0x1d8c00045ff8ec6 0x143e3b1850e8003 0x183a35fc7630d7d 0x1d8c303460f8ec6)) (q (w 0x13de3b184f68c0f 0x196a32cc7630cb1 0x1d8c2ca465b8ec6 0x147e3b1851e8b2b) (w 0x5e2291c7630a45 0x1d8c35841798ec6 0x3563b180d48d63 0x256a456c7631159))) (q (q (w 0x1d8c50d495b8ec6 0x1a463b186909437 0x248a3b1c3531159 0x182c3674ad184aa) (w 0x2b56448820095a7 0x11ec0ad84c10951 0x2b6629c855695af 0x1f3256dc35f1031)) (q (w 0x19340934add844e 0xd7c2a24adf8b2a 0x2b8e1f9888695c3 0xc1a50ec4771439) (w 0xb4c17c4ae58c1e 0xc945594ae786a6 0x2ba62b885b69567 0x6860d0819f0221)))) (q (q (q (w 0x12124bfc12f12fd 0x1b34208496392c6 0x7409244118b32 0x9ba00ec2010406) (w 0x12aa2ccc17b02fe 0x28aa575c15d05d2 0xacc5724a2b84a6 0x2bbe022893095db)) (q (w 0xbe2424c5831091 0xb444964af185ae 0xbc1654af3843a 0x123c540848c95eb) (w 0x2bde1e889309503 0xed257cc9770439 0x223c4934afb8702 0x92c128865a911f))) (q (q (w 0x2174141882495fb 0x10043354aff907a 0x25ce16b89729603 0x122581c1e70401) (w 0x1bcc4b94049809a 0x1341774973907a 0x145e28b88ac960b 0x1e4e3e382270f25)) (q (w 0x1f1e24e84f70c9d 0x81a583c3f509dd 0x159455c4b09826a 0x2f43704b0b904a) (w 0x25864b0829a961b 0x2ae2587c8f11271 0x2c3c39d85650dee 0x2c3e16b85131272))))))))) (q (q (q (q (q (q (q (q (w 0xe6a588c04705dd 0x2c5605e8b13856e 0x170a58bc1e90401 0xadc3704b198a3a) (w 0x147c3804b1b817a 0x7d406b85e28e03 0x143c33045e38712 0x2c760e8805500a6)) (q (w 0xed24d5c2791355 0x181a58fc3331432 0xfd41ae4b218706 0x183a591c45b08ba) (w 0x1682592c0d101a6 0x24c2593c587049e 0x160c49c4b298096 0x2cb61ff845e9657))) (q (q (w 0x1962597c3d91165 0x1b7a598c27b04f2 0x61c10046df818e 0x2cd631688149667) (w 0x24e459bc55f0935 0x6cc24d4b398a26 0x6442a341ad835a 0x28ac2b4891c9677)) (q (w 0x5d259ec61b110a 0x1e4c409414d829a 0xed419b88928f27 0x182c36784129027) (w 0x2cfe1bd8b128c17 0x2a12278c4f10b41 0x161c2d04a85964a 0xee417880ea8b0f)))) (q (q (q (w 0x1e6a5a0c37b0736 0x73c2a34b43888a 0xc1c16c860e968b 0x2d260a282e2968f) (w 0x4a25a5c253040d 0x4dc103412989ee 0xdec58a4b4d84a2 0x13c612b84f0962b)) (q (w 0x2b92126c24d0b0d 0x8722c3c2b905a6 0x5842554b4f8aea 0x136c26c871a96a3) (w 0x2d5628d85c896a7 0x1172027c075009d 0xc7426f4b578666 0x102c1fc86a689bf))) (q (q (w 0x2c5e1278b1696b3 0x263a0d8c1b100e5 0x299c2f682491612 0xb642c3498f89f2) (w 0xa453945878566 0x7f60fe871a8053 0x1232030c06101f9 0x12f4246471b8ada)) (q (w 0x29ce283814694cf 0x9fa533c47b14cd 0x1e4c0c1427f8f26 0x240e3c989028307) (w 0x23fa484c7931211 0x1e4c13948ff8f26 0xa1e3c9828684e7 0x9a212fc79304bd))))) (q (q (q (q (w 0x1e4c00442698f26 0x1b963c986e48013 0x4a007c793001d 0x1e4c4df40138f26) (w 0x27363c989cc937f 0x8e24e5c7931395 0x1e4c06042398f26 0x29e63c98a788183)) (q (w 0x27224dac7931369 0x1e4c4bf49c98f26 0x25fe18b845e8f27 0x1a3200ac0090029) (w 0x525adc0090026 0x123a00ac013001e 0x2d76265813d09fa 0x132c09e84fd0929))) (q (q (w 0x2400982e296bf 0x2d8e05e879c96c3 0x169a01dc03b0939 0xdc1dc449d84aa) (w 0x2d962b18200806f 0x196252cc4c114b1 0x1d2a5b3c24b04a2 0x2d942d14b6984b2)) (q (w 0x2db60ad853496d7 0x132c5b7c4f90929 0xee616c83b896e3 0x122a5b9c4770911) (w 0x76c0c1448b89ce 0xa140c14b7583aa 0x161c1da4b778512 0x16f25bdc39b16f3)))) (q (q (q (w 0x6642df4b7d8342 0x14940ed855496ff 0x3c5b04b81898a 0x2d6e0078b5a96c3) (w 0x2e0e01082510249 0x60a572c2bf15c9 0x2c4a07bc90901ee 0x91c0c14b85910a)) (q (w 0xe6c15c8aec970f 0x171628d85c495db 0x2e26543824315ad 0x15023dcc7b90529) (w 0x47c3a84b8b8a36 0x2ddc4848b7c971b 0x15b42ba821d0512 0x132c27c871a96fb))) (q (q (w 0x9744c0471b93f2 0x1f9a4c0c721081e 0x12aa5c7c0dd01ae 0x2e462638a97952e) (w 0x15125c9c0b70ebd 0x34c27b47d58faa 0x247c20184e0972b 0x17a43bc44e186f6)) (q (w 0x247e09e88d08ef3 0x2e5e113821f0f5d 0x12a25ccc0570e91 0x106c34a4b9b8a52) (w 0xda41b786948837 0x2e7e2218694973b 0x19a305c2bd0c15 0x17b44fc406780b2)))))) (q (q (q (q (q (w 0x25f6289897c9743 0x2e8e27c84cb091d 0xb2a5d2c5070305 0x2a442474325864a) (w 0x1a1c38c4ba78922 0x13dc38284f49753 0x123c0178a908e0b 0x24c3464a918922)) (q (w 0x19e0ec80669757 0x24c40ab8537094d 0x2ea414c41d99722 0x264e4c98396975b) (w 0x15c0e787ab01d9 0x2ebe0e482988f57 0x2ec622584530d29 0x2ece5cb822b0f95))) (q (q (w 0x15fa4dbc9b701d9 0xb2c47f4bb58bc2 0xc7c0a082ca976f 0x16dc2b6848d091e) (w 0x7dc17f4bb9899a 0x2ef65cb879c9777 0x10ac20d4bb39766 0x10de1f084368837)) (q (w 0x2efe0c187931735 0x29aa5e0c56d0b22 0x2afc34786c1110a 0x1a3e23b82b706f6) (w 0x15ac1cd81ff0911 0x20ba2b5c8851062 0x29ae12a8b1b0d82 0x1a445e1c27b0f71)))) (q (q (q (w 0x186c1038b4d0272 0xe6c33f87390d7a 0x2f40698bc59636 0x1f941bd82b714d6) (w 0x1794410858304aa 0x199a2f2c8031766 0x17da4ffc20313fe 0xa4440f85e5088a)) (q (w 0x29ae0e48b8a8bcb 0x1a4445682df0769 0xb7e10181e914d6 0x18c4069805301d5) (w 0xdec15b8b1b178a 0x2f1e05e8bb29717 0x2d341fc813905bd 0x2f1c18684790cde))) (q (q (w 0x1cbc30d883d0e2a 0x160c4c287330e4e 0x1edc5d9825506f6 0x89c3e487cf09ce) (w 0x1aca16fc5f10bc2 0x7f61cd88c103fa 0xb7e2f282df15b9 0x1f0223cc583161d)) (q (w 0xb7e2f282df044e 0x2c344f882b113f9 0x186c5848255107e 0x2f412a86c90d82) (w 0x19be1bd88248bcb 0x19bc4058a9f150d 0x17dc2c184cb0bca 0xb7c148837b1042))))) (q (q (q (q (w 0x2306222881f1766 0x1c4a429c8530405 0x7ec118487b90f6 0x2d024fecbb30522) (w 0x19b441e86371192 0x23044fe4b098cce 0xe6c4b289f09183 0x124424782b109ca)) (q (w 0x1f0c09a847b13fb 0xdec5848479040e 0x2bb2584c58304aa 0x199c336833b1192) (w 0x11ec4fe8135040e 0x34406984790f86 0x2d8c33583f91612 0x2ecc12a81fb06f6))) (q (q (w 0x1f2423cc5830f6e 0xb7c11387cf099a 0xb7e46085f10bc2 0x2b72584c27b15bd) (w 0x1ff216fc8c105be 0xb7c5d9881f1602 0xb7c3df88c1844e 0x209216fcbb31602)) (q (w 0x21b61bd82b710da 0xb7e16f88c10f99 0x22b234bc69705f1 0x1f2a460c40b07f2) (w 0x2f263ed8b418446 0x2f225e5c2270f69 0x1c042794bcd85be 0xd7c43a88248e03)))) (q (q (q (w 0x1ed41138bcc90eb 0xb7e5e6822d05be 0xb5c412855f0c89 0x100c4974645961e) (w 0xdb4165491d923a 0x15c0e78960979b 0xdbc40c8749179f 0x2a8c21e869506da)) (q (w 0x8725e8c3d708e6 0x56c5c48bd38512 0x2f5e08f8bd097ab 0x19ac1f8840f0ebe) (w 0xb7c1d983930ffa 0x1f6c05e881f04aa 0x2ecc3ed8b011766 0xdb423942df903e))) (q (q (w 0x110c34a841b17b3 0x2d0416f441b887a 0x12aa5edc22705bf 0x27f40b384cf153e) (w 0x179433787c308f6 0xdec12a8b8b0f82 0x2f42c187b7099e 0x2f6c16f87b51766)) (q (w 0x2b742228bdb0f9e 0x159c52d45e585be 0x1f2427382b7117e 0x2ecc12a80bd06f6) (w 0x3e607c810a917f 0x133423c84450f9d 0x22fc16f87c90f82 0x11e62f28bdb0f6a))))))) (q (q (q (q (q (q (w 0xdec52d85631715 0x11e456e45e5817a 0x2c043df447985be 0x2f6c23c8bb3117f) (w 0xb7c56e8bdb0f6a 0x133c263880888f3 0xb7c11684789013 0x60416c80b085bf)) (q (w 0x841cd40b195ce 0x814128813a8303 0x182c1cc44798406 0x22dc4428a2b0736) (w 0xaf615e8ae48c17 0x60a4fec7150a8d 0x7f45e24add80f2 0xaf40fec5670ac6))) (q (q (w 0x13a45354ae583d6 0x183c30383070b2a 0x944125861b155a 0xaf41cd8a5b0d7a) (w 0x1b0401b80ea857b 0x2cc201bc0d30c62 0x2e0c10440eb89ee 0x2a125c1c0bd0406)) (q (w 0xdec1cd8399057e 0x2f160e485469717 0xdec4178b850d81 0xaf25c2cbb3017a) (w 0xaf6572860b0e22 0x19fc305c1cd0535 0x28ac49f88b71662 0x13dc369841304a6)))) (q (q (q (w 0xe6c1cc82bf164a 0x34c06880bd06f6 0x172414985448827 0x217438a8203163e) (w 0x1acc35c861b107a 0x146418184130d7a 0x2e1406880d3057a 0x2ecc16f859b017a)) (q (w 0x7240da441386f6 0x1964598833902a6 0x192c5a683b511f6 0x143c27b861b0d86) (w 0x170c15f87410e76 0x104c2b181e903fa 0xdec15e83030a32 0x2ecc05e82df0b36))) (q (q (w 0x54e5c280d301a2 0x2d3455680eb0b8d 0x1af4359861b10ba 0x34c06880bd162a) (w 0xadc0fe41b58b12 0x34c0a981b5057b 0x2ecc05e837b170a 0x6d605e8a1e82a7)) (q (w 0x202c4588b091671 0x21741da82d1150e 0x92c359883d0de6 0x2e0c101839b04a2) (w 0x200c5d980bd06f6 0x1f6c2f6881902a6 0x1ff42ed88210bde 0x34c06887e505be))))) (q (q (q (q (w 0x23245bd42bf8f96 0xdec333866d107a 0x202a181c0bd0fca 0x158c5ea8339961e) (w 0x1f2c18182bf03ce 0x2ecc0da80cf01a2 0x17b440c81531006 0x176c41085ef0fb6)) (q (w 0xafe3f282df0ffa 0x14444058ad70f95 0xc0e2c48acb1272 0xb443e58a870671) (w 0xc0c39d86c3076a 0x54c40182bf0b12 0x17b441087db1032 0xdec3fe85db0bde))) (q (q (w 0x116a15fc7e505be 0x186c36c8aad150a 0x2f45c586bd110a 0xce658a8bb28607) (w 0x20f436c8b5705e9 0xc0c19c86b3110a 0x2f415f8a1f0fca 0x287c06982bd1766)) (q (w 0xdec40c85d91042 0x2ecc05e87e505be 0x120c5e28658857b 0x8241cd84f70496) (w 0x1c545a68aad0406 0x1b6436e861b110a 0xc0c1ab845d0dc6 0x34c06880bd06f6)))) (q (q (q (w 0x56c436880a8673 0xa3419c81e7043a 0x14ec2fe8a1f019e 0x1f9414887cb057a) (w 0xafc22b8bb3017a 0xbcc22e42bd9792 0x1b6407782f506af 0x1acc4428639107a)) (q (w 0x55410e44138d7a 0x12345bb89b50aea 0xe6415883f116be 0x132c27c84130736) (w 0x249a241c77b06f6 0x187a2a2c8850db2 0xbc459283b506ba 0x20f45bc45ef8036))) (q (q (w 0xdec2f780ef0c5e 0x15141cd80d10fca 0x2b8c24185459032 0xdec48e875f017a) (w 0x6d43e580cf1006 0x17be11187da8907 0x2ecc15f82bd0905 0xa3c0dd42bd85be)) (q (w 0x15b45d1428f8a62 0xf5c20d42bf9742 0x54c40c441b823e 0xe4c22288210836) (w 0x1ff415e87e50766 0xdb41eb84728c3f 0x21b6221843d0d2a 0x22c620c8429173d)))))) (q (q (q (q (q (w 0x21b61d9839310da 0xadc586805712d1 0x4843a48253017a 0x20840a9881910da) (w 0xaf43f282df088a 0x187c3af8bb30ffa 0xc0c0fb8ae68c3f 0xadc1cd81fd0d72)) (q (w 0x2f450f80d306f6 0x7cc5cd81828607 0x21b65bb821d0aea 0x187c5d987e50605) (w 0x29d40aa8b6c8607 0x13fc40c833903ce 0x10d450f80cf10b2 0xa342ea84531762))) (q (q (w 0xb7c18188210b1a 0x2ecc05e82bd0fca 0x1d7a181c7cb0c3e 0x2ecc1bd8303123a) (w 0x9245eb43038c3e 0x10f434a85050b7e 0xaf41d983930886 0xc0c4018bb3017a)) (q (w 0xce63fe82df085a 0x163c1b3836d1391 0x2e8415f86a50e36 0x2f3c0908748857f) (w 0xe4c15f881917a2 0x200c14881fb0766 0x2f43af87fd04a6 0x640c681248c3f)))) (q (q (q (w 0x190c07782070202 0xe6435e86390c36 0x344069861f07e2 0x1f9416f837b143e) (w 0x94c18180bd057a 0x49619c875f1766 0xdec38d841311b1 0x2f41bd8ae30a8a)) (q (w 0x221a0c6c803036a 0x2f41bd818d07e2 0xaf416f8303024a 0x1f2c2f781259766) (w 0x1efc0dac227031b 0xaf60c682df0bd2 0x822181c2270f9d 0x89c3e44339826a))) (q (q (w 0x151616f818d0bce 0x221419d8a4315d9 0xd7c22e86d90dae 0x15142f7c37b15c6) (w 0x2f450f80d101a6 0x175c1818bb3057a 0x26fa15ec18d05be 0x187e4e285459212)) (q (w 0x1f0a322c5130c89 0xfc44c7471b844e 0xe6c1cc82b112f2 0x1eda46cc8b7110a) (w 0x183c09548fb844e 0x296c51b82b9056e 0x1d3c21689be8257 0x1dac52d8a2b0492))))) (q (q (q (q (w 0x24761cd86bd0c36 0x3fa2a2c42d0a89 0x7a450d840d01e6 0xe6c35e8643123a) (w 0xed416982d10b0e 0x154000863b04a6 0x34401b863101de 0xdec46c86c1105e)) (q (w 0xbc402f863e8003 0xdcc048800107f6 0x15c3a2812103c2 0x1d3c12980ef00a2) (w 0xed416889c50a8a 0x1dac46c86310d82 0x1c6c11387c90f7e 0x647d837b1012))) (q (q (w 0x89c3e488d90f7d 0x416b83b50d82 0x63416f8bb306f6 0x2482079cbc7057a) (w 0xe4c11387c9099e 0x115c0c682bd0766 0x9cc4a740f381e6 0x1244282816705e3)) (q (w 0xdec1cd82b1141a 0x7621fdc47b098e 0xb444a7815d0886 0xfec359883d076a) (w 0x54c26387c108f6 0x6d43db87bf0f86 0xb7c1bd83b30c8a 0x14ec5e385c1031a)))) (q (q (q (w 0x34c2f7415381e6 0x54c0daca1f01a2 0x3ce0798bc71766 0x160444288311325) (w 0xdec55f868f0d82 0x264a0a9c477056e 0x2214418856b0b02 0x1bd4327803a83b3)) (q (w 0x76406880d309ee 0xadc23b81530272 0xb5c05e837b143a 0x1f3c22287be82a7) (w 0x3cc0c6840d844e 0x89c26387c281e7 0xecc1c983d50afe 0x13342bf454588ae))) (q (q (w 0x89c3db81530f82 0x3cc22b854507aa 0x6345d983b30726 0x2d6a079c2bd05be) (w 0x16ea0c6c44b08a6 0xadc0ec42bd9212 0x1b0441241d988ee 0x2e8c3bb41d983b2)) (q (w 0x26f450442df825a 0x15ae1168bca8a8b 0x17be2c6834b0ba9 0x253a31dca9513b5) (w 0x18fe29b8931037e 0x1a3e3c08225126d 0x288c400456b8ad6 0x1dde41a81828e37)))))))) (q (q (q (q (q (q (q (w 0x20062468a730921 0x202640184b91031 0x12a22eec5310bb9 0x217459c48358a62) (w 0x9fc2ee48fb8de6 0x1dda12fc25f04ca 0x2d82132c21d02be 0x2414103427f89fe)) (q (w 0x1e5c2b58b408bbb 0x2d043cb47778ad6 0x2476067886c920b 0x2e024b4c1e10ab9) (w 0x1e4c41a498f8a02 0x13fc2ae48358306 0x1dde3bb87da9327 0x10842dd49bd8ad6))) (q (q (w 0x149c1898182938b 0x163c2c88a090a52 0x287627f85010ada 0x60a132cb7704c9) (w 0x26bc2df8a238a02 0x28ae2dd856d0b22 0x28de28081950aa9 0x24c2488c1d71221)) (q (w 0x110c256886d01ba 0x60a521c90902be 0x2f44434a73954e 0x9b429580c0910f) (w 0x22940b4452b9212 0x15262a480c0950b 0x2832571c1930ab9 0x2ade264847b156e)))) (q (q (q (w 0x2b8e5408ae3091d 0x64e5408193091d 0x60a2a4c5010a91 0x2b962b68591135e) (w 0x242413685291485 0xbd62c382f49487 0x12342478ab31551 0x13e42f3810d0ada)) (q (w 0xd3c044410d8992 0xb2c01580250012 0x6540f18135092a 0x16642a9855d1562) (w 0x10b423784710d3a 0xecc49084290832 0x13e44de829106f6 0x16c42f384c90afe))) (q (q (w 0x78e53d8393021a 0x12c426181d90f1d 0xecc1c984571242 0x1ee20ecc5e706f6) (w 0x4e427b86911662 0x296c103856303d6 0x1e442308a2b0492 0x217434387830eca)) (q (w 0xdc30d8b4d0d66 0x26f435e84450f36 0xadc05e839b110a 0x12d40a9434f86f6) (w 0x130c1a7857e82a7 0x7643c581530f1e 0x1df43bf87830bce 0x54c0f1878c82a7))))) (q (q (q (q (w 0x12f450541538efa 0x54e0a9879683b3 0x78e06085311211 0xd3e2b685810a89) (w 0x78a060c5310181 0x186c5a541e384da 0x10a629a81ba8833 0x29ca237c5911749)) (q (w 0x14d62de850716ee 0x151628284350b6d 0x27fa2c3c44b16c1 0x1f0a2d8c1eb01a2) (w 0x1ee62888513142e 0x1a5a4ffc28f1211 0x21d416b8825072a 0x16ea1cac35f06f6))) (q (q (w 0x1d9422c83f113fe 0xadc05846978b1a 0x22141af837b0972 0x2c636d88f30db2) (w 0x14c45b089091389 0x1e3450b85450a5e 0x1d943c886970162 0x12843a5858d0f06)) (q (w 0x7a4456469786be 0x6940e6851513ff 0x24242a3853f0406 0x186c38a84e50492) (w 0x1b2436285b70b76 0xe541f883ff07e6 0x1e3c43a8825096e 0x1d943c8837b0d2e)))) (q (q (q (w 0x12843a5858d0f06 0x1e543cd89bd06be 0x128619186aa872b 0x1c42082cb1095) (w 0x16fa34bc4bf0262 0x11be48485bb08de 0x1e2a214c5ef0851 0x1e6c1ca884b888a)) (q (w 0x128625085b6872b 0xbc243ac15f17a5 0x16ec34b890902be 0x18fa178c42d0a8a) (w 0x25d410e853301ba 0x18fe25f815f0512 0x24c234bc2cb1001 0x14dc25484a702c2))) (q (q (w 0xe4400286969003 0x9bc4878801061e 0x16ec28385050b32 0x2342505c47b0b6e) (w 0x1e32539c50716fe 0xd7c51e845d0162 0xecc1c9878b07aa 0x20ba058c7830f22)) (q (w 0x29ac5b384f701a2 0x16fc0fe84e5155a 0x186c41e8715006e 0x1acc35c88850492) (w 0xadc1cd85e50d7a 0x7f64de837b0972 0x8bc31f857105e1 0x10b40fe878d08de)))))) (q (q (q (q (q (w 0x170414883b30726 0x2c43c187650f22 0x7f64de83950f2a 0x60a178c2b70bc9) (w 0x29cc2b885910c7e 0x118423d84bf1416 0x1dfc178878d147a 0x2c40fe874b04a6)) (q (w 0x170414883b30726 0x1e543c187650f22 0x1912058c9bd072a 0x2c43c781fd896e) (w 0x2f41ca879506f6 0xcec28c88808163 0x7245b342f186aa 0x1e6c3c881b4872b))) (q (q (w 0x2c42f4878b0bae 0x11ba058c0bd0f2a 0x2c43be45e5885a 0x14c44ba40b182a6) (w 0x145e28a851682a7 0x18fe5bb899f1369 0x1e5a322ca85127d 0xfb41c8482f8162)) (q (w 0x243c12380a5814a 0x12e456043ed83e6 0x267e2f68aaa9103 0x1afa16fc13305bd) (w 0x130c50e46bf854a 0x14ae2ec852a9417 0x24f22a4c54f0a91 0x135c28b454f881e)))) (q (q (q (w 0xbae29482ea89af 0x1c3228bc4b7161d 0x131430f470d92ce 0x24f625a8aba8c3f) (w 0xbaa033c11d00cd 0x242429a42eb837e 0x28760998b7c8a6b 0x2c63bf82210161)) (q (w 0x288a542ca9f094d 0x24242dd85bf0b22 0x164448f81829447 0x103229ac5350ada) (w 0x12c42bf83d508ae 0x1f3c3e285d701e6 0x10364de83b30726 0x3cc26a84d90e35))) (q (q (w 0x2c4113840c89b3 0x1c6e02b80ee881b 0x15fc1ea84570001 0x89c3ce87c90bce) (w 0x12e425a83b30726 0x1572000c9bd01e6 0x13e45118bb903aa 0x1d3c3e483f10bce)) (q (w 0xe4c27081b5110e 0x25a20dac76b06f6 0x18c438d874506e6 0x2a82270c8d909f2) (w 0x55c5c8804308ca 0x1a42443c12108f6 0xa6c02a827b039a 0x1d3c12980ef052e))))) (q (q (q (q (w 0x1c6c3a288870bca 0x1a1c31c861b006e 0x15fc1fd86bd110a 0x13843e484b70f86) (w 0x1f040da87bf0bd2 0x89c3db879d0ed6 0x26f4079837b0766 0x89c3e240018002)) (q (w 0x133426c40018002 0x26f4000837b0962 0x2c411580b1081a 0x94c3bc874a8003) (w 0x2a7c35140378492 0xfee2b8821c836b 0x1414206c43d173d 0x55414483fb158e))) (q (q (w 0x94c3af842d0a6a 0x120a26cc77b0492 0xdec3fe84131626 0x4408882f0f5e) (w 0x77448e8a1e8827 0x17b438d874906e6 0x202c40c863902b6 0x2c4c25a84b90d7a)) (q (w 0x494258877b06f6 0x120e0008811137a 0x80c2c4814905e9 0x16c40f3812b14b6) (w 0xcc06e84d9043a 0xd1c48f893116ee 0x56c5438ad708f6 0x1f941bd83b3092e)))) (q (q (q (w 0x26f409284b10ef6 0x200c22288211022 0x22c415f412b8002 0x12dc40c85ed0836) (w 0x120c401812b1016 0xa441d983930826 0x26f441781250f5e 0x43e580011022)) (q (w 0x43e58797043e 0x49638384f48003 0x1d2a095c645052d 0x2c43cb40b7816e) (w 0x12fc29789ee8163 0x146c453414988f6 0x104e2f38a3a85eb 0x405e8bb30161))) (q (q (w 0x2c60e4865a8003 0x28dc2dc441b839a 0x295c29282870a02 0x762241c58d0bb2) (w 0xa1a270c47b1506 0x13d62ec8a57131e 0x13d627a81330d75 0x144410e82770b91)) (q (w 0x33c25584ad0aea 0x21741da83b705a2 0x10b453c451b907a 0x17b429d82df09f2) (w 0x14be2b685ba85bf 0x2be229ac5e70f2d 0x15d428d82770c5e 0x9244d7815f0256))))))) (q (q (q (q (q (q (w 0x1fc22d8ca2b1446 0x10cc2d845b99242 0xb4441e892c8b63 0x12b413b8667043a) (w 0x57c09582030aea 0x288c12489af0a52 0x1d2a2f2c4331456 0x23b2322c61b10ca)) (q (w 0x259c14185c3132a 0x1aee37187410632 0xed22d8c5b10ef9 0x19b441e888d06ae) (w 0x4ac5988b4d0cce 0x1e343a584f704a6 0x34c02a87830f22 0xd5e07480ef01a2))) (q (q (w 0xa6c2b181870e19 0x28ac1248203040e 0xed422d82d307e2 0x20f442e86850dc6) (w 0x18bc31b8639116e 0x14ec24b83570c62 0x1df21abc5b10efa 0x158435d45b18bca)) (q (w 0x19143be45e5854a 0x15a41c085b10bca 0x125c1d985b906ae 0x4241879b08ae) (w 0x1e5a1abc5350a76 0x43c3878b14fe 0x14d62f687fc8907 0xd5e1ab84830bce)))) (q (q (q (w 0x1d941ab84c30f2d 0x3a21abc291045e 0x16c60678483909a 0x7ac06888af0409) (w 0x2cc417a86588b73 0xe0c068848285eb 0x92c12882f48907 0x30c1c488c285eb)) (q (w 0x283c10e816105c6 0x1aee41b80e88c8b 0x2d3410381390d21 0xbd61ca82f48ef3) (w 0xbd41cacb31052d 0x34c02a84f7105f 0x186c07480ef169a 0x117437186870c72))) (q (q (w 0x1e443c1879b0906 0x139442c483786be 0x14445b0853f085e 0xa342ea85ef0896) (w 0x43c386dd0e2a 0x20dc2eb845d0b1a 0x1e541af84b90bab 0xd5c3be87970f1a)) (q (w 0x20de2b185c48bdf 0x1e2c426c5e914fd 0x17bc443c7970f0e 0xd7c2ea45ef8002) (w 0x12c43cb878d0f2a 0x262416645d58efa 0x15bc09180c70752 0x92412980370e96))))) (q (q (q (q (w 0x22be21285e907a6 0x1de41018b31106d 0x217445b84f7169a 0x214433e867f01a2) (w 0x14c3a188af0536 0x1e443c1805700aa 0x20de3c680010f0e 0x1d2c2b880c70c89)) (q (w 0xa6c13b8253006e 0x3bc31b86850532 0xde0008787106e 0x3a414b80d101d5) (w 0x19b445b86370cfe 0x191602a80530ef2 0x80c16c80d30c01 0x18bc45b883d0ef2))) (q (q (w 0x191407786018c62 0x7240e78743115e 0x1e443c18037039a 0x2d0c3c680010f0e) (w 0x1e541e985e90d5e 0x43cb87870f16 0xd5c2f7877d0baa 0x2a6c1ea40378efe)) (q (w 0xd5e20984f914f6 0x29ec1ab8a7f156d 0xd5e25f85e709f2 0x80a2eac387121d) (w 0x158c13d84f716ce 0x170c2e480d300aa 0x186c42e80e901de 0x120c37186d70c72)))) (q (q (q (w 0x1e443c1879b08ba 0x10742178b608bdf 0x60c2ea8b608c8b 0x19142db8a730a0a) (w 0x16340a981490bae 0x14443ca835f0bde 0x12fc4438a0906ae 0x1e5c3b287870efe)) (q (w 0xdc23d80010766 0x1f5422e40378efa 0x30c1c488b286af 0x17be41580e88bab) (w 0x21aa01bc0370d1d 0xb41d847d584be 0x1e5a415c2c90b56 0x1aa442c4037806e))) (q (q (w 0x2a9422e46a98b1a 0x21ae0f3821c906f 0x22be03d8341011d 0x22c628282c30925) (w 0x230e00082270fe1 0x80c435c27710d5 0x1f6c3af82531256 0xa5a46cc15b044e)) (q (w 0x1f6c414820310d6 0x21ae0ad8687044e 0x2362476c6e308b5 0x236621983f1019e) (w 0x3a4476c63911d9 0x249a46cc3f111b2 0x140439f8819111a 0x1dec4108b770b8e)))))) (q (q (q (q (q (w 0x33c1fd8277044e 0x24762c6858102b6 0x18bc41e885d130d 0x2474113882101d2) (w 0x14bc2df85bb0b1a 0x2ec42fe491d82b6 0x142e28585011243 0x200c27c88b11241)) (q (w 0x6945b384f70272 0x80c09a850b0306 0x15d40f985bd040a 0x204410e83fb03ce) (w 0x142e3ed877b0fca 0x6d40d185691249 0x1cec34a86c300de 0x1a8c25485c7068e))) (q (q (w 0x1d7c2b685810b1e 0x13145ba82530b7a 0x20842fe812b0a02 0x9dc1468b77050a) (w 0x33c06880d30a16 0x1f6c3bd891d02b6 0x142e1c085e4836b 0x20842fe83b70a76)) (q (w 0x249c40c48b18fb6 0x5e433b492189ea 0x248233bc1c902f3 0x22c407486390dc6) (w 0x3a43178639107a 0x236448e8227036a 0x6d601b88c3092e 0x29d413b812b1041)))) (q (q (q (w 0x15a42d888b1843a 0x56c2d8c20303ce 0x92411387db1187 0x2a820dac037036a) (w 0x67c0c1826f023a 0x1d2410e81f315d2 0xa6c14b807f04ee 0xfc41a8891d0492)) (q (w 0x116c22e8051019e 0x1dec3ed80ef01d2 0x146a46cc15b044e 0x17f429d84c50a16) (w 0x1f6c0ad84971042 0x142c27a8ada8a17 0x19fc46c822708ba 0x22dc30d8637111a))) (q (q (w 0xdc0da86670cda 0x6d411387fc836b 0x89c3d741b5806e 0x1de20dac037036a) (w 0x1a1c42e829b0fbe 0x1b8c36b82530f82 0xe9422d874f16e2 0x1edc4df83f10866)) (q (w 0x182a27ac7c50ed6 0x13dc285c82f05ea 0x1b8c02a86870c17 0x23661af845d13aa) (w 0x26fc27a83f10c39 0x4e43e044f58ed6 0xfc418386a50c1e 0x116c38e835106a6))))) (q (q (q (q (w 0x1e743db831908ba 0x198a30ec74f0f8a 0x1f7c0c3827900aa 0xa6c14b871b01de) (w 0x1b5c343863910ba 0x23643e4861d0dc6 0x1edc3ce87c50f6a 0x1541a98a1a8c3b)) (q (w 0x3bc18c845d0e3a 0x19b441e8637111a 0x1d3c30e82070cce 0x1f2427a82491212) (w 0x1dac3ce87b711b2 0x1ed400087bb0f8a 0x63227ac0d301a2 0x632331c7cf0e3e))) (q (q (w 0x131c3e48525118a 0x1de409d46a58f9e 0xa6c32481cd0392 0x1b8c02a868709ee) (w 0x81c1af845d13aa 0xd7c22e889d0fbf 0x13d433182490d4a 0x57402e81bd02ce)) (q (w 0x1f143ce87b702ae 0x344263857f0f6a 0x21ec29f41bd81a6 0x14441af87df0972) (w 0x14140dd87c90f82 0x16dc11c84e509fe 0xa3c124818d085e 0x1edc3e786630b1a)))) (q (q (q (w 0x16ea27ac7c50ed6 0xfc40f0855d1416 0x117422d874506a2 0x1d3a331c4c713e6) (w 0x5d421981350832 0x1d1402885bb03c2 0x217438d80ef069e 0x198c37186d70c72)) (q (w 0x1de43e04175898e 0x29e451184f9034a 0x1dac103861d0866 0x1f143da88d90f92) (w 0x286a20cc7b70f3a 0x1541a982f315f6 0x2234077831908ba 0x199c336883d0c6e))) (q (w 0x1f240ba82490832 0x34c0de84f511b2 0x1f143ce87b701a2 0x5d600087bb0f6a) (w 0xfc43e4823914ad 0x163422e845b06be 0xdec76b0f9e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982156111924),(14,6247229765882061438279230744051718),(20,98967322140813),(27,9335092931778277203988),(29,108209708009455645025157143),(33,1044962122310688903),(36,972895731106242695),(39,7305658333200229924999),(46,1121523314164293729),(48,47193029724323313617874886896212115460),(51,779215654804922503),(75,1531274456545288211),(81,100067639189659),(82,117661972979867),(83,75868175800576053846638739),(88,123616834497173789994262572),(91,92369446412309),(96,633902378470208066786254225570),(106,3173137230899041058820),(117,2576128482901765028581510140182532),(121,6235476935654773530689),(123,626464157218722869561577939092),(124,8117553768722064375948),(130,62870636581021727692275848),(134,9335174030110769184956),(137,990878239818940556),(139,563012082338471996),(146,15053101672080754704428),(147,161631296610310),(148,19949416080169151068422148),(149,4685765762786892619796),(157,1315106069726666756),(163,810742502202318980),(164,1148554809681158351),(165,154487894016080),(166,4706083583113257583045430704406660),(168,11953940565911115702276),(169,9408884439714383716527),(172,59848580340445931772117127),(177,819750800968704134),(178,1035923583082487942),(180,210015244238899),(186,2854839792544150832689534805968157181797916692),(188,4649056922773817245740),(192,12544168821173281521669),(193,102266259734690),(198,17114431670),(201,71335183677961894102442152),(208,8744747577974843482260),(214,13208337187768711503919),(215,13577312602188096593959),(216,1216014784571498502),(218,626467483609491300701524647956),(219,15503581351),(220,1144046262788145329),(221,1153061709319880894),(222,871587168244455982674356453473),(236,1085497268072390820),(238,77380587593332631719485585),(241,633902378470208070085325897885),(242,8855301943827497287845),(246,812187197062890234389511913540),(248,562996686222671901),(251,3481929),(252,837769598330101906),(254,572019281995948114),(260,1387155418031472676),(261,102266796662933),(284,77380587633858430155210914),(286,9298023808193998979227),(289,1144046262788087982),(290,124258908332187),(294,1711436585125814331),(303,9408979015304142626978),(306,5071174386037333283627667668836502),(308,1139514621721690274),(312,1135012671898681500),(313,15101165767),(314,1044961022799618212),(319,9335137999113988718760),(321,210015244410942),(323,1148522920622260386),(325,1017928977191755954),(327,1153061709319823535),(335,131952670416977),(339,138554573168781),(340,887298196832829572),(341,896305396087570564),(342,950348591616016516),(343,124804368744580),(350,77380587633858429014261917),(351,42540427911503350046291045257693175964),(352,945896811412547764048678731822),(357,116561924366468),(358,125358017388676),(359,15384967400829044949012),(367,76473450461726246408888477),(369,92368775725188),(373,72846599139315178533879943),(374,508960090045857814),(375,126457663250566),(376,4685981958660562739248),(378,122106193763037305243148341),(385,139654688219262),(387,15053020595190753755202),(390,4612100396326377136148),(392,9445872508950864920789),(393,119860593524899),(396,23623114829),(400,9445872495206566863053),(402,121510263562372),(412,1387199400644091954),(413,1860056472676393039),(414,15680227902597896912910),(423,115461677160245954446614625),(427,4169459613798484279344),(430,123314603042287727034376258),(456,981902380739747986),(458,122113314269300151913250860),(476,1540278906819624967),(479,22078996488),(483,76473745654672370307825840),(495,15237560094622271291418),(501,1144037465017401499),(502,619038331847659695132846284983),(509,1130507972356915350),(518,16644841676),(520,2150173130585465956269840052797468),(521,1139547611097522392),(525,15089945617330784911409),(532,77380661434356521609183406),(539,1008927826794610844),(554,819740900598718549),(567,77380587539282836839481501),(572,762659319474267695125717221380),(574,15436906723),(577,5838635027),(581,107599010140684363212816420),(590,14020088505352482988085),(592,77380587633869427754893521),(593,1126024165952250003),(619,279808000370424893023302664236),(620,344406966097945130011004986106157751312437),(622,1135039063399170220),(623,13429788191944442880044),(624,596758434119240263244606505128),(625,1144052860663316666),(629,14020966716625669070893),(631,314470321470415540720478142508),(632,14020088513049668362285),(633,13429734148748914294828),(635,1823994134176776196),(645,122113314269304002955452469),(646,594282856124500891624589729940),(647,1769950938648330244),(651,572024230469492823),(653,1022608598670481767612419858514),(655,1751958533056086060),(657,1769972931565568044),(661,77078356138405333248000157),(663,1153060608063275196),(666,1157564209100103776),(667,1144046262788145326),(668,1144045712428351662),(670,2398355985748044693540),(674,9445872513899338244253),(676,77078356138431724882682018),(679,4612068857384486019092),(693,2039872),(707,140201558638760),(714,1783483730447679532),(716,864795044384989340),(719,14020088513050473963612),(725,8560320698775009263749),(728,6247596231498680997442765411754004),(732,391842307055452179),(738,14093884496544566591535),(742,141304157659311),(746,1139529467276009619),(750,1265544484197007380),(753,117110270566547),(754,1069618581469871414994426028097),(759,23689609236),(767,1751936540138848260),(768,46691283537453341620297579809502248980),(769,14499618272979467206722),(770,153935184723973),(771,1787965337157812228),(772,1130522268155822230),(773,53171695977222786526274834356164935684),(774,14942340130748496445506),(775,1842008532686258180),(776,7748447747163028619411),(777,15385147558008749203476),(778,1265544484197122068),(779,1121523314164293758),(780,117661570228391),(781,3547445),(783,5192923329041010049393837890355357),(784,3318029),(787,3318031),(788,3481873),(789,959367336481177747),(790,193520556793941),(793,436896997980028950),(795,3514649),(796,3547417),(797,591805464999363113123472277638),(798,138555176706172),(799,42041622587359222097037507720914378902),(800,3514653),(801,3547421),(802,1139532216055480488),(803,3252517),(806,3252519),(808,3187007),(809,3252549),(810,940942028867007175288410374204),(811,3285317),(812,1819512527466643500),(813,1842030525603495980),(814,3318085),(818,3318087),(820,16913473660),(821,563000536660975669),(823,188023401275477),(824,3318109),(827,311995045965322454789477769260),(828,3350847),(829,954843394345042004),(835,3547457),(836,963850593599782998),(838,100065357119620),(839,16711483456),(840,51177427936563469212387987540404125700),(842,136354073264332),(843,5132024103121443089840328007811204),(845,3023177),(846,98966516178965),(847,572019281995890755),(849,8560329705973257527465),(851,14610298737421724516418),(852,1153061709319733421),(853,77380587633869427754893516),(854,633901773527709959895014596805),(855,633901773527669425848832401556),(856,14648255073431129866244),(858,436899746758688776),(859,12101573076292473503812),(861,47833453608980),(863,32039670540121858879045636),(865,3449175),(867,3514711),(869,12101573076292473487368),(872,436895898468384797),(874,414377899525832712),(879,8449599696438547423365),(880,15384967400829514850324),(882,77380587498732848208527522),(884,1032479775865302696979031826500),(885,3449189),(886,3481957),(888,257522057164172478927826354196),(889,3383655),(891,3449191),(892,3481959),(896,277331515939669825596911108140),(898,2515296122367639844610651296153604),(901,28991823952),(902,945824577910313307722951958572),(906,3481969),(907,1148554258851414220),(909,18790645777),(910,193520556793885),(911,1148557009912176828),(912,12544348966810663952413),(913,16644759756),(914,1823994134915096582),(916,77380439978837199902269574),(917,233104988913774),(922,16711581748),(923,13208440776058035019846),(931,131951059804241),(934,4169419077552741941318),(945,2150175605558518084890695901233196),(948,1148554810352263394),(950,4612194980717128286268),(951,208924121587772),(953,14020097521898996146236),(954,1711436584052031547),(955,2031680),(956,51177428023221085793878941840464576518),(962,136353871487108),(969,1040433780048076967),(975,7084360464604760604757),(976,1117010917370028164),(981,508942496181698577),(984,8707854093673433104436),(988,75264081699521383854104673),(995,7261360160768925103073702306693124),(1002,9408979015305954599074),(1003,1589827848435712068),(1004,3837359667078345834564),(1008,66498853138080201460809736),(1009,70126147164355531113824388),(1011,136349240836228),(1014,981901280825409620),(1024,5152326320672602221556276707909806),(1028,136355549839465),(1033,115465033918169381509677135),(1034,307042983687519092713074475052),(1042,188023401275474),(1043,1540287703248683087),(1044,626473226892776360596723966005),(1045,70126147164368727669645445),(1046,210015244755006),(1047,1000352270494138392211066626092),(1048,3416421),(1049,279807698323500494243930701892),(1050,631419546256495266526410383522),(1051,115465403821325875768123471),(1052,47833453608968),(1053,1387155418501308469),(1054,3383639),(1055,3416445),(1056,1126026915805282482),(1057,4612235516962065317968),(1058,563017030409396301),(1059,1071984270166614182),(1060,14093884498193834369086),(1061,17114136672),(1062,1139547610493493461),(1063,47834258915345),(1064,292766964349321236),(1065,103374521163246356008189972),(1066,14020088513050473570349),(1067,77380587570808037050065044),(1068,1153061709319864540),(1069,4612235505416387600413),(1070,3383679),(1071,3137917),(1072,314474553079800153585719410768),(1073,1387141674136125469),(1074,1387154319325175837),(1075,1148557009912430812),(1076,13208364209916567396422),(1077,39555322719435432425929680074290077952207114117140),(1078,596757225156310956348273868950),(1079,27807507699143586152136724),(1080,4612235516959917588540),(1081,2271904730338006202848682145497134),(1082,1040432131183337622),(1083,25703489616),(1084,1148557009912398040),(1086,28790497360),(1087,21542740048),(1088,1603343596529541197),(1089,990910679573217349),(1090,3416405),(1091,1139538260348633172),(1092,228704928890960),(1093,1441220604597764125),(1094,3514721),(1095,21542871137),(1096,2629941),(1097,210015244755054),(1098,3449173),(1099,25692699239112873404039188),(1100,14094852773213029195798),(1101,13134550210372348305444),(1102,2892085),(1103,1148557009912430780),(1104,436893148682616880),(1105,1040449722765156487),(1106,3137857),(1107,572017630178164784),(1108,115464148397858562643484718),(1109,9445872508951536042172),(1110,262470492037476332793191841836),(1111,932341890627543176),(1112,5030490721563316681778683504402452),(1113,9335025395928627650708),(1114,563003285909954620),(1115,3416373),(1116,9445872508949925167261),(1117,13134568226422339821604),(1118,2793781),(1119,8264961068879242076213),(1120,2535563671855448907461402672087084),(1121,51180308447284579462546112846814945300),(1123,3579082728199984545812),(1124,3514709),(1125,972895730301034646),(1126,1153060607593250925),(1127,210015244476478),(1128,9335097462319832473764),(1129,13134568226422474448964),(1130,8523404687681584226503),(1131,77380587593332631719485609),(1132,21103786607843359335995097001287106566),(1133,3121461),(1134,37783433305389451108974621),(1135,8744621485983115149468),(1136,226503757905980),(1137,4612235510912603635741),(1138,13208364209916567248966),(1139,1017933926403367090),(1140,1387154318989631508),(1141,124825649627337670324174870),(1142,18858385500),(1143,12101573076290661130248),(1144,210562315862086),(1145,3449161),(1146,468427692929744904),(1147,3837359667078345834504),(1148,468427692929761288),(1149,15237582624166152822822),(1150,136901479956544),(1151,76171182117838041390874820),(1152,563017030140919868),(1153,623994323909329235074650570885),(1154,2031809),(1155,9335097462319832735908),(1156,1139514621251829917),(1157,119687567288490562035482690),(1158,13134568226422340083780),(1159,1126024165750956215),(1160,8892267488468502978696),(1161,27649777761),(1162,27649646684),(1163,436899747228958790),(1164,563006584780415061),(1165,1139534965237235890),(1167,9335097462319832473769),(1169,1711437685778513980),(1171,23623245921),(1172,4612172460519632535612),(1173,436899745752399932),(1175,22884917340),(1176,117661570228358),(1177,14362927238),(1178,16711688374),(1179,16711598144),(1180,1720444884832100455),(1181,1080989267109322861),(1182,1612349146651205719),(1183,2398355985748044693524),(1184,193521630584924),(1185,209464549187676),(1186,3449113),(1187,38387453524891685070815270),(1188,1153058409375523029),(1189,1044962122512515238),(1190,14362927271),(1191,1121523316177813670),(1192,18790645765),(1193,1148555905367113890),(1194,4612235516959917514800),(1195,16711688360),(1196,14020088513050473668653),(1197,20605184100368234123130393486312914948),(1198,1531279404817883156),(1199,188023401275411),(1200,292766964349304840),(1201,32644834507279762436161544),(1202,3121493),(1203,25636626539),(1205,16711590056),(1206,16711483444),(1207,1017933926738911410),(1208,2040001),(1209,1860043827621584934),(1210,8781695141208258961583),(1211,18791718932),(1212,125356540076101),(1213,1153061708313157822),(1214,108203546882508916916019270),(1215,1585320401323008069),(1216,37783433354946641343717405),(1217,10367556615365907218468),(1218,14020088513050473963580),(1221,13208364209916567281702),(1222,1130533264211607716),(1224,990910129817288852),(1225,77380587593332631719747760),(1227,1441221708136063035),(1228,14429896830),(1229,12101532540046328512520),(1230,108312969494662),(1231,9335137996365679403184),(1232,990910129816895557),(1233,990910679573217413),(1234,14094897809208564785231),(1235,210019539738746),(1236,968378385771675814),(1237,1720444884026400827),(1238,2271899778577775274351287710793772),(1239,8892375605650314944687),(1240,292768064666255380),(1241,1139547059999326365),(1242,76473265944715673285705885),(1243,468418346275225608),(1244,227057674960958),(1245,1139548711078707404),(1248,8412688192243149996164),(1249,7674552679528794259592),(1250,9445872513898667016349),(1251,572025878663102524),(1252,981897982156251301),(1253,1026940575633998021),(1254,68916815471344631917691028),(1255,1121517267924459668),(1256,9408961006405808742613),(1257,193522435891229),(1258,53331682820104),(1259,1135007168165814357),(1260,15385071003414905503812),(1261,70126220951332925597876358),(1262,9445881522748665798861),(1263,8892267488468502978700),(1264,1153061709118578863),(1265,6493974569610130817159),(1266,130307430326404),(1267,508963389251969091),(1268,13208337187768711651407),(1269,108211847831768195333365839),(1270,1441187618913361937),(1271,9408961004756541432034),(1272,14020088513050138124341),(1273,23623114769),(1274,9335178533710866424028),(1275,9335065929974743072916),(1276,9445872513900143747292),(1277,117661771554950),(1278,15680241428791619616816),(1279,2150158270771006118239079124811820),(1280,15436669062),(1281,8486475169637499846790),(1282,1612350795918622799),(1283,8892375604550803300525),(1284,9187550532977523703905),(1286,1121526065091354820),(1288,972895731307823254),(1289,9187519006128649724039),(1290,1148557007496159389),(1291,1121527164602982497),(1292,1720444884227874895),(1293,846783026726225685025485504516),(1294,5132011720999380514724550693535892),(1296,9445872506202488479932),(1297,77380587593326032367927453),(1298,7969961830873688367239),(1299,1531277205324726301),(1300,1535760461839351828),(1301,5192923329041046992433677113680034),(1302,1067452079008948356),(1303,9335178530960543547549),(1304,1950091627557437460),(1305,140204713058479),(1306,972895731106570390),(1308,972894631594926228),(1309,1153058409979633880),(1310,1153058409308528856),(1311,238048629997616),(1312,8302007727800557535380),(1313,42041724001886446529652969362645336221),(1314,1121528813937500375),(1315,9335137996365948010660),(1316,70126147164364328817426564),(1317,71637304344289428509073540),(1318,8707908163813707849909),(1319,18790662161),(1320,8302007727800892760212),(1321,990910679572709523),(1322,77380661380311127192035536),(1323,1148557009375518910),(1324,1040457421158686884),(1326,8301958157414907936913),(1327,13577312605488242237457),(1328,2695489),(1329,572017632325795902),(1330,72845344589573134576918664),(1331,1085497268072390852),(1332,1148557009375502556),(1333,111225861386506744799698991),(1334,9335065929974743187652),(1335,1148557009039925468),(1336,1148557009039925461),(1337,77380587552798587014054061),(1338,1148518522240155798),(1339,1441220604597878837),(1340,5192923329041194566386265514852509),(1341,76473745654667421699965096),(1342,9408924972660920205478),(1343,1153058409375604949),(1344,71335183677961894102401192),(1346,103371939272192002494226514),(1347,1040457421293019305),(1348,563017030140698653),(1349,4169432588352093732872),(1350,9335097462319832539309),(1351,5192923328738667914020240177209492),(1352,8560320698774942154901),(1353,193520556802065),(1354,131406002446470),(1355,8560329705974331129990),(1356,574474002033391384641664237702),(1358,1130524467044843668),(1360,7674633757517434462344),(1361,9445746396616225054880),(1363,9224227824150620070045),(1366,11363649242107861958661),(1367,1535760461839237140),(1369,1153060606586691772),(1370,121510263562405),(1372,13208364209916567371863),(1374,1148557008368713906),(1375,1540287703248683030),(1377,9408884439712303276198),(1378,9482775003198496850098),(1379,9335178530961348853917),(1380,4686022496006085288016),(1381,210015244632155),(1382,1022438075987951764),(1383,1139547611097530584),(1384,14020097521897586565173),(1385,12876304794493026664514),(1386,1445688469291941924),(1387,1071983720276615337),(1388,5152328797761643523430703074508974),(1390,837764099563724943),(1391,3910970977696532979718),(1392,13577312605488242499632),(1393,5192893616968946859784893688610984),(1394,626473528865958842727098843298),(1396,1153060608667254963),(1397,8560329705974398263431),(1399,117661570228361),(1400,12101532543345400348740),(1401,103370500236976677299994711),(1402,116561924366485),(1403,9187491977934352736390),(1406,15089914069593136472110),(1407,1860056472005304382),(1408,563003285440045109),(1409,1387207095547764772),(1410,126457663250599),(1411,21104030009139818081447655068085469228),(1413,13209409048328719360087),(1414,1878047778421571637),(1416,126457663250575),(1417,1531279404348096532),(1419,1387177408666705956),(1420,1720444884832018511),(1421,1878056575655444533),(1422,277318517883936931955645480969),(1424,14647106653327127003140),(1425,123323420671532150286983234),(1426,1842020080779714564),(1427,1711436585125765173),(1428,117661570228375),(1429,1720444885033427047),(1430,1585320400853270605),(1431,626472621544323758562007556244),(1432,14905541226988472623148),(1433,11363464594523140005933),(1434,58488547110658666822460959487943000108),(1435,13208422760010325221414),(1437,111225344837124888237309997),(1438,130881604994736979389620253),(1439,1531279404482338836),(1441,15100870782),(1442,111225344855152482161532945),(1443,2150158273491163044394182490865668),(1444,8449424029661579591814),(1446,11363649248705133256724),(1447,1022421581300023446),(1448,8560329705973257527431),(1449,227056332455986),(1450,1720444884227702831),(1452,119688268305299409180672066),(1453,119860593524918),(1454,1085493419445690537),(1456,119860593524904),(1457,100067638419477),(1458,1387176309222187044),(1459,14905446628856040955950),(1460,756690507694350397),(1461,114859316620739711664037924),(1463,9335137996365947764900),(1465,13134550211474074664996),(1466,1085469776657326242),(1467,105015642783906),(1473,51177306289150289358004946477890289670),(1475,619027450555899340452879679642),(1476,76775645023141753464930473),(1478,1013415480079679516),(1479,136351724003460),(1480,75264155684703894810968198),(1481,136349911523349),(1482,14942254549157745410052),(1483,12282306612),(1484,16644177929),(1485,8892375605650314879142),(1486,1117016417277452433),(1491,8560320698774942154884),(1492,3023169),(1493,100064551796755),(1494,202864257908784),(1495,1441214007528112175),(1496,17114792140),(1498,1148554809748234456),(1499,623994323909329235074583462020),(1501,1914087021606387720),(1502,12080980020),(1503,596757225156504618829234905250),(1504,626473528865958842726360621218),(1505,115464222261428487545389103),(1510,8892344070006422151300),(1511,508942496047464465),(1516,77380144799410672119685280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601279,get4 s2601279 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601279 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11741c0835f0bc9 0x6f220cc6e3076e 0x1b8c20c87cf051e 0x3a43178639107a) (w 0x5d63da849702ea 0x1f143db80d311b1 0x6f63e784830f92 0x18bc31c883d0831)) (q (w 0x179c3e781bd01d2 0x1efc3da81750bae 0x125c0da87cb0f3a 0xd9c4dd4175806e) (w 0x76c46b85b7133e 0x56c515886d033e 0x90a0dac2270ef6 0x15c425486a310ea))) (q (q (w 0x6f60ad85bb0a5e 0x3aa20cc2271185 0xa6c14b8055039a 0x22dc31b867f01de) (w 0x204420c80eb8cda 0x208406980d10fca 0x10661138819088a 0x10940da81bd0492)) (q (w 0x33c3d787db0fe2 0x6d60008227088a 0x1d0402a86390c09 0x9dc17a85c709ee) (w 0x15c42c083fb1162 0x16c227ac7e51022 0x13d42dd824901d6 0x17122f2c7e51022)))) (q (q (q (w 0x9ec2b1829b114a 0x3ac3bc82030392 0x1fc421285e48c3b 0x206422288210002) (w 0x34406981b5098a 0x1f6c3d7815b019e 0x21941dc41b5844e 0x22dc41e83b98ef2)) (q (w 0x18c4317827b1006 0x3a44d882bf0ebe 0xecc51582491486 0x10943bd87e51022) (w 0x6d43d787db0fe2 0x411384451042 0x18c445b85b0857f 0x179612485b181d2))) (q (q (w 0x1fc4212815b037a 0x6f60008227088a 0x14ba331c15b1531 0x6f406e86630bca) (w 0x1ebc0ad83b3057e 0x89c3f884250fb6 0xfea0dec1b50002 0x16042228821134e)) (q (w 0x31c54742bf8b76 0xee2297c425023e 0x2e3c297875f04a6 0x217438a8a6b057e) (w 0x18bc31a88b7107a 0x20843f288110c62 0x13944018819088a 0x43f884250b7e))))) (q (q (q (q (w 0xd6c29f42bf81d2 0x13042f282be86b7 0x6d40de84b1098a 0x89c3d787db02b6) (w 0x31c50e8662836b 0x260a0dec15b0006 0x15409c86050576 0xbd441484f709ca)) (q (w 0x12e43f2881109ea 0xd8c4fe8634857f 0x19c3a4871b039e 0x15d4414826509ca) (w 0x94c3af877b0ada 0x6e40bd814c84cb 0x1a8c02182e70486 0x6f43f382650952))) (q (q (w 0x200c08f862b0972 0x56c12984d90ebe 0x89c40c84250f5e 0x15d45508800829b) (w 0x2ddc10e844308d6 0x6f43f3806700b2 0x10943bd815b0c56 0x6f609085ed0bb6)) (q (w 0xecc067814d0831 0x1ebc2ed85ed0fe2 0x20a2132c001044e 0x31c2b6847b0a1a) (w 0x3745c7811f0cc6 0x1ebc129814d0ebe 0x16c20a6c425044e 0x53417ac22702b6)))) (q (q (q (w 0x1ebc3f883b304ca 0x411385ed0bb6 0x158c3a085c4829b 0x1de4101886b04f6) (w 0x2e24075880304cb 0x6f406880d30b32 0x1f9440883b305ea 0x1d242d685b51042)) (q (w 0x20643f885db179e 0x53412487af0bda 0x6f600082270fb6 0x6f417ac0cf0b61) (w 0x1f6c0ad814d0492 0x18d20a6c2270f5e 0x15c1b181bd9776 0x34c15f43b98e36))) (q (q (w 0x176c410815b01a2 0x130440185ed1032 0xafe00082270fe2 0x16f40368b7707f5) (w 0x1b6063850d0222 0x79c556848309ed 0x1dec3f28b77043a 0x6c404144199006)) (q (w 0x73c02b87ab06c6 0x189c20c80670e92 0xcec3148685105e 0x18bc31a8637116e) (w 0x206440880e90c62 0xcc129875f04a2 0x18ac15f806d0fce 0x56c129875f023e)))))) (q (q (q (q (q (w 0x17b43f884250ef6 0x89c26085db1042 0x34c30e40678002 0x56c03385b101a2) (w 0x176c41087e51022 0x130440185ed1032 0xac54e4067844e 0x31c28681110b7a)) (q (w 0x16c2036c425023e 0x2e3c036875f04a6 0x1fc40ad8067019e 0x411384c10bda) (w 0x34c075826480cf 0x20440ad85b101a2 0x176c41087f10fca 0x16b42da84c11006))) (q (q (w 0x17b440c80670492 0xbd400082270fb6 0x56c0a680670492 0x6d411387af0fb6) (w 0x1eec263884c80cf 0x40ba80670f96 0x8b43e54067806e 0xde01b80670446)) (q (w 0x19e23d81410b55 0x1444256884715e5 0x158414185c304ee 0x3ae42e883d0a36) (w 0x536212842d0ea5 0x5d615782ab0d45 0x46c1938103075d 0x2ba435181c304e6)))) (q (q (q (w 0x21d42ba8577108e 0x47c136890916ee 0xd6a081c42502b6 0x6d6565830709d2) (w 0x4e455682bb1135 0xe0444086a68447 0xb32132c3b70d62 0x6c2444273863e)) (q (w 0xa1c0f9821c8507 0xafe2228820855f 0x94410381870535 0xd6e21982bc85eb) (w 0x56c0ab8a230e9d 0x2dd44cf4419825e 0x149c49889cb001a 0x163c25484ab075e))) (q (q (w 0x10942b6856f0b22 0x3c498442d898a 0x1d3c2cc8b8889b3 0x19c5c7810289d3) (w 0x40e3e5877b0982 0x12ac254834709b1 0x163c1d787930586 0x130423d856f0b22)) (q (w 0xec4356885689b3 0xecc1ec84331166 0x156c06e89fa89eb 0x9b40ea852910da) (w 0x1314515861f1446 0x2e3a06ec43302b6 0x1dec206863f058a 0xebc3e58571084a))))) (q (q (q (q (w 0x9b4212856f0b5e 0x46410e87ca8a37 0xebc089810b0aee 0x16dc3558327065a) (w 0x9b413187930a36 0x1abc2128469151e 0x2e6407641198152 0x4643af42638c5e)) (q (w 0x1d62136c0b508fe 0x16ea08cc0b50232 0x11ec53984e909b2 0x16ea274c4c1084a) (w 0x11ec53984d90206 0x46427484c1084a 0x2a42e080b504da 0x2d6a081c3b3006e))) (q (q (w 0x110c21e831301ba 0x109421685b709fe 0x10643af82df0766 0x2d405484250206) (w 0x1d2a081c7fd006e 0x4c1544119816a 0xb241618313001e 0x4c15683ae84db)) (q (w 0xc4c00780091396 0x10b60af8a2285bf 0x43f881030465 0x3ac26084f48207) (w 0x2064489845702b6 0x3aa26cc7cb0ebe 0x3743af44e982b6 0xecc26c82310ef6)))) (q (q (q (w 0x40c01b80b50152 0x40e097842c81bb 0x43f880dd0465 0x2e4069860a81bb) (w 0xad45a34231815a 0x2a72180c30105fe 0x4440378ac7059a 0x242407b806d0a1a)) (q (w 0xca41d8406d823e 0x11ac233840d011a 0x3de08f807903a6 0x20f41c082b51435) (w 0x15c131884f136e 0x18a4039808284c7 0x8c428786830c46 0x15c178826301a6))) (q (q (w 0x3dc3a481cf06c6 0x200c03684b9034a 0x53405680b90152 0x1dec3f288110002) (w 0x1b640c80b50ebe 0x119c21e826d0761 0x1304543866305ce 0x5341d9806d08f6)) (q (w 0x1b605480b50002 0x19fc41e883104c9 0xb6441c40738cfa 0x1b43ed408380a6) (w 0x17042fe80370f96 0x1fc2036c23301ba 0x37429a806d0002 0x24242a585bc80db))))))) (q (q (q (q (q (q (w 0x15bc2b98b9b0952 0x1dec3af8433165e 0x131422b83b302b6 0x17f405a80a90f96) (w 0x43f885c108ae 0xdc06e806d0466 0x20a036c7af120a 0x13a43a740dd81a6)) (q (w 0x213411387be81ef 0xb64305414d898e 0xcdc3e0807380e6 0x1edc3da87c90f72) (w 0x13a44b383bb1132 0x20f411684c7029a 0x223c118426390ba 0x1ed43df87c90463))) (q (q (w 0x98c11387b70f8a 0x213411680ad0172 0x249c3e44263898e 0x98c36b814d044e) (w 0x24520a6c06d006e 0xfc4219875701ee 0xb34001872881ef 0x13e41e38acd067e)) (q (w 0x14a40ea8b9b09fe 0x1d3c5118a790c3e 0x179c11384190ed6 0x2a442680f7029a) (w 0x1b42638037016a 0x3dc11387ba81ef 0x1aba07bc06d0002 0x5362f483d3147a)))) (q (q (q (w 0x1b401b80a90f16 0x130c443426381ee 0x3dc036800104c6 0x1e54039878c84c7) (w 0x2b405c82a30f02 0x217444c833712ce 0x144450b883d0776 0x1ce42e883d1132)) (q (w 0x1e0c3c082310f29 0x1ce039885d12ce 0x1cc36b829f08b9 0x98c07b806d006e) (w 0x57c1ad874a80e7 0x2174075834f025e 0x1cfc1604231816a 0x1b1c3848589034a))) (q (q (w 0xeec287895b1446 0x1e0c3c887650e96 0x166c179808306a6 0x14ec05680b9016a) (w 0x117418c80ed07e2 0x21b2041c49708b6 0x1d2c3a1810303ba 0xd4406789f30eca)) (q (w 0x116c22e808307e2 0x8bc118862f0dae 0x98c03985e70986 0x3dc01b80b500da) (w 0x1e1c07b806d12ae 0x1fb2039c0f70002 0x104c0a64083938a 0x1cd403640f787a6))))) (q (q (q (q (w 0x56c119406d80e6 0xafc3fe407394ea 0xa3c1ad410380da 0x3041ad414d8b1a) (w 0x3062c684330d52 0x2082118c52b1171 0x2d43af426380da 0x2e3c015811284cb)) (q (w 0x15dc50a80730762 0x115c1d983d91166 0x98c13284330152 0x1fc43e580370206) (w 0x89c3cd40738002 0x1b43e7806d00e6 0x4643b280c08207 0x1d3a060c5d7044e))) (q (q (w 0x2e443b24113816a 0x534006812f0266 0x3042eb83b30226 0x30603980370206) (w 0x114c484871f0105 0x175c2c68771051e 0x406087f50ea6 0x1cc01b80b500da)) (q (w 0x52041c7af00e7 0x112c22980c1885e 0x176452b89e10472 0x14fa081c58d0ece) (w 0x141438a87a90972 0x144422e80150dba 0x8e427281bb0896 0x16343b3859b0f62)))) (q (q (q (w 0x30200ac35f0f66 0xa3c3d68015083a 0x1ecc2eb84530206 0x1e8c04180f70f4e) (w 0x2a4000806d00e6 0xe041db4015806e 0x117438e890a806f 0x73c3a1406d8632)) (q (w 0x16dc0f988de8107 0x3061fd821d0b76 0x2d82044c0750111 0x11cc551831106da) (w 0x40e1668a6c81ef 0xea2089c1f50439 0x214a08cc41d070e 0x18c431788b7107a))) (q (q (w 0x12f4270414d81d2 0x46a131c4f90377 0x99603c88af07d6 0x4cc18983870af1) (w 0x8ec2bc41318262 0x240078183055a 0x112c23e83130026 0x28cc2c68a5708a6)) (q (w 0x8e42298130851f 0x29a435485bb051e 0x4c651989dd0b1a 0x10744ee845316c1) (w 0x89c5ad42398262 0x4c420e84530472 0x32c1d7413193ba 0x4c004800f055a)))))) (q (q (q (q (q (w 0x8e6282826d0626 0x3ba147c5690769 0x177407741bd837a 0xab602b8744853f) (w 0xbfa15ac3a50919 0x163c4fc42c1877e 0x283429383a504da 0xb6620984f9142e)) (q (w 0x3da178c0130195 0x2417840f7884a 0x2a8c188836d05be 0x1094133829d08e6) (w 0x215c27f82de85e3 0x268c08143138622 0x2640654103884a 0x29ec2b68a4c866f))) (q (q (w 0x132427c89f91156 0x13fc2b78102867f 0x10941788a210b76 0xa7614e847285e3) (w 0x2aca1a7c5bb0942 0x40c1d48321053a 0x1094178834f0ade 0x1524538429d8f02)) (q (w 0x15c045874285e3 0x258c012802b069a 0x13942a882b113ca 0xc4c42b89f706ce) (w 0x110c5b04025884a 0x1562188c31109fe 0xc2419081950a72 0x16442cc810304de)))) (q (q (q (w 0x28844fa81070ade 0xbc416b80250622 0xa44212876501ee 0xa44117857f08ee) (w 0x104c3c783d30826 0x12dc3c7402587a6 0x114c2c340f78f2a 0x145c2b081fc8207)) (q (w 0x6565698414820f 0x7f642e883d106d 0xeea178c0630599 0x209416b85650076) (w 0x116c1fb835c8623 0x2c64353431388ba 0xc442b083810c9a 0x259c379883d104a))) (q (q (w 0x6c0a8431190ba 0x652190c2ff05f2 0x2b4307434f8702 0x4e4141435b8172) (w 0xc7c24642838c0a 0xd761ba83238646 0xbf21b3cb330535 0x257c3e3401f803e)) (q (w 0xb84475437585ae 0x34c3bc42e181a6 0x129c30c84a8877f 0x1c944a884f687d7) (w 0x1e6a20cc65907ef 0x114e3ca842d820e 0x175c2f384a18f1e 0x1a3c3cb44bd8f2e))))) (q (q (q (q (w 0x20f4379837489b3 0x14c02a86d706eb 0x138616b88f908ba 0x12d4098879506be) (w 0x1e5c3c6878308ee 0x197a098c78b0f1e 0x9ec274c1d10a3e 0xa5c14d813704f2)) (q (w 0x16ec2728249090e 0x14b413f44f58b6e 0x60c0eb83c70aba 0x4920ebc76503ba) (w 0x234c0748b4d164a 0xea41d582b10152 0x75c2be84770506 0x13d42b785910b1e))) (q (q (w 0x1b5c373845b07e2 0x1d0c33e862f0cce 0xd441ac83610622 0x1e6c23b84b509c2) (w 0x1e3c3c8878d0f06 0x128429d859b0f2e 0x12f426c81310f16 0x9414e41258efa)) (q (w 0x1e5c3c683d3096a 0x221a012c1250bda 0x94268800108ae 0x1e5a012c78f024a) (w 0x52012c02512d6 0x963cb802512d6 0x49625c82b70dd1 0x4c640882270f21)))) (q (q (q (w 0x2b220ebc85f13e1 0x23a41cc41dd86be 0xa0e2f382d884ff 0x1f1214ec0bd01d1) (w 0x13944f841318262 0xc46204876c85b3 0x12a4253804d02c5 0x80c46d85a482c7)) (q (w 0xf1e12e80bf081e 0x103e05f8a290e41 0x12a2250cba90a85 0x13410e44bd8436) (w 0x13d615b88d2809b 0x66e247819b1501 0x14363c380010f11 0x7228bc4b715e1))) (q (q (w 0x129a276c4ed09ce 0x2f0228dc47b097e 0x15dc51c451f898a 0xd400d86be8a57) (w 0x3a4077839f0732 0x1ef400087ba8a5f 0x150e4dc867c8a6b 0x1e1a2a4c4bf0921)) (q (w 0xd8447c4551844e 0xbb616b82ec8ab7 0x4d42b182d90929 0xb6612a82070406) (w 0x22dc41e8865157d 0x2d407486310c5e 0x4bc09984aa8ae3 0x161e2f88a3a8afb)))))))) (q (q (q (q (q (q (q (w 0x10a22d2c4c90fc5 0x13e40ec44298bae 0x4bc0068a9683b3 0xb5417c45ad8266) (w 0xdfc1cc42f993d2 0x4cc09682748b63 0x9d65d68ae08267 0x1a342e2c22705c5)) (q (w 0x1c00885c48bb7 0x443bd868d001a 0x2222006c00d000e 0x4961af8401024a) (w 0x22dc41888bb1559 0x2ed412145c58272 0x177625f894f0952 0xb8a2f2c1cf0535))) (q (q (w 0x2334242421f843e 0x16fc43a89088c17 0x175c4a4461995d2 0x176e2ed87e68c3b) (w 0x13da30fca051159 0x14da05dc0af0176 0x6fe25584a7037e 0xea2313c3cf0759)) (q (w 0x4dc5b243cd879a 0x138212dc85504b6 0x144c55c462b8aca 0x129c0ad84d28c7f) (w 0x2d5432c44af895e 0x2b428744d39662 0x22dc41f8b6a8c9b 0x103e12e840e8cbf)))) (q (q (q (w 0xdd2331c1a904f9 0x21a1bac05500a6 0x1b621a1c0910686 0x123232fc9410cbe) (w 0x95429e468f89f6 0x18ce1a986328a7b 0x2084181c3030f35 0xc401686268d47)) (q (w 0xd141364627870a 0xd161c283cb07c2 0x22352c34b094d 0x2f62354c431083e) (w 0x6a40bc46ab8846 0x42c11e81108d5b 0xc5e18b8150847b 0xe6c12485650c15))) (q (q (w 0x182e4428831161a 0x26022a4c47b0a91 0x1b62357c5630ad2 0x81a358c6e3167a) (w 0x1df2363c189030e 0xb0c52046e9977a 0xb44465821c8e13 0x53e24d8499029e)) (q (w 0x126e034837113bd 0x1c6a390c3711325 0x32a0a5c3610296 0x38411747258006) (w 0xb6e16d82fc8e53 0x28223a9c2e91449 0x294122475792f6 0x146c4a684a88ecf))))) (q (q (q (q (w 0x15e228dc4bf08f6 0x15e23cec09d07d2 0xeb41f283450142 0x11ec1c2879d0756) (w 0x9b427d8a668143 0xeb62f7845e868b 0xf9602a80530c0d 0x16ea2f7c8271159)) (q (w 0x2b7a303c5bd0a96 0xd4c22c479d807e 0x1e8e17483ca88b3 0x14744128b210d4d) (w 0x1ea606f87a28f4f 0x3e2392c00b0e49 0x1d404640f9883e 0x107e1648990811b))) (q (q (w 0x1a9a3d5c5d913b9 0x20fc32a47ad87ca 0x12e429f87111062 0x70429b47af89ce) (w 0x11ec260891e8f63 0xac19482ca8f67 0x199c42e88928f73 0x193605c864c8f8f)) (q (w 0xeec1da85650075 0xcba01dc6f3107a 0x1bc2032c2c500ca 0x1bc61cd85690aca) (w 0x18421c7c38f11cd 0x70410e46118436 0x12aa0e0c15f12ea 0xe34005847b152a)))) (q (q (q (w 0xfb41068ba68fbf 0xe242b7800508f6 0x1f7c254420d871a 0x83623d820d0432) (w 0x8741a380db1261 0x90400584ab0952 0x11ec0f7820d0af2 0x3141088a908713)) (q (w 0x83412283890c22 0x314548420d88f6 0x50c247819f0426 0x7bc23d815f0306) (w 0x1ec2062c20d0022 0x8442e9848f09fa 0x70410e85790306 0x440f78099013e))) (q (q (w 0x12a42558347041a 0x84a04cc47b018a 0x27e0a1848f033e 0x27c0c180d70381) (w 0x11ec008820d0132 0xe44145401183de 0x13f418782130306 0x51424789311522)) (q (w 0xc9424640998006 0x9a427c8ae50c0e 0x12c17381c10a6e 0x7bc0b084ab0952) (w 0x1a22062c47b151a 0x44062867b0002 0x14cc49884aa818b 0x84c134815f12ea)))))) (q (q (q (q (q (w 0x31400181451522 0x60a062c1ef08f6 0x27c10984dd04c2 0x12442478a91058e) (w 0x58415581450132 0x12a42538975025e 0x26600881ef08f6 0xa1c0528269170d)) (q (w 0x31455e858d0a62 0x2640f7847b151a 0x50c548809e814b 0xe42062c1ef08f6) (w 0x874120857907ce 0x11ec0b084ab0096 0xb8a097c01103de 0x60c008812f02ea))) (q (q (w 0xf9c004412f818a 0x137411f85270af2 0x123c54882c70426 0x60c09781450922) (w 0x29404c81ef08f6 0x2ca425540a5818a 0x2940af85330382 0x26604c81ef08f6)) (q (w 0x26604c82210ef5 0xe1c136868f001d 0x12c10e82410af2 0x60c0f784a51262) (w 0x16b423d89af140e 0xaa2052c5270132 0xb8a097c4910b56 0x5840978145150e)))) (q (q (q (w 0x11ec00880a50956 0x4ba052c0990b5a 0x129c0b082ab028a 0x16b4008847b0952) (w 0x5142ed41758132 0xe8c248412f825e 0xa1c2bc8143013e 0x70410e82430ba6)) (q (w 0x4bc0b084ab0096 0x16b400881ef08f6 0x5d405281750132 0x11ec008812e8133) (w 0x27c003821e813f 0xba45a8409f8022 0x98429384dc814b 0xb1c109848f0012))) (q (q (w 0x11ec154802f133a 0x4bc5a48490825f 0x57c062818312de 0x12ac54384a70afa) (w 0x29404f801103de 0x1372097c47b0132 0x15e40af8b9b0b5e 0x244b7838b0306)) (q (w 0x123c54882c70426 0x31415581450922 0x29404f801103de 0x26409782e508f6) (w 0x4b40998a488023 0x29404f8011000e 0x246a003c47b0132 0x12fc3cb40118716))))) (q (q (q (q (w 0x1e00380998982 0x27e271830f0a6d 0x872062c0e10f11 0x1e5a097c5790ba6) (w 0x176c0b0894f150e 0x7c405f854e8267 0x516136848c8287 0x54c09e82af0305)) (q (w 0x28320bac4c114b2 0x9b40cfc549145a 0x11141ec83d5044e 0x176c09982e9000e) (w 0x1fc400087f88267 0x1c0cf823283df 0x1df405e8896833f 0x1fda0f8c78706f6))) (q (q (w 0x1e943fd87d31602 0x79c09a81f10fd6 0x2ed42eb8ac5091e 0x8cc51e84bf13de) (w 0xac4003839108f6 0x543c441f1864e 0x3c0f8819e841b 0x67e2ed82e90266)) (q (w 0x1e5a0f8c0bd0f0d 0x1c920cfc19f044a 0x15dc29583a90862 0x8cc2848a0c8427) (w 0x84c10e8281050e 0x34003819f04da 0x12c099800f02c2 0x9b40ba419f8bb6)))) (q (q (q (w 0x123c09e88348427 0x5d4097832703e6 0xe4456b84c108f6 0xba4025819f0426) (w 0x176c0078161001a 0x5145258548825f 0x5d625f847b04da 0x67e19683291419)) (q (w 0x84e20b842316c1 0x76210fc0b501dd 0x76627c8a67156a 0x116c22e83f50ec5) (w 0x6cc44942338632 0x2abc1cd41b3905a 0x105c21186948483 0x19e2608066848b))) (q (q (w 0x1a92130c5df1475 0x12dc31f426985ca 0x50e12e81428503 0x18ca145c47b0bb9) (w 0x2b42dc42af85a6 0xc961508b828633 0x6d2152c2a50c55 0x2f430541b58972)) (q (w 0xa9c0d0823c865b 0xe26357840e8343 0xc1a12bc25713d9 0x344592812916a6) (w 0x136c0bb89f101a6 0x4a6592830709aa 0x2cb20bbc0090bb5 0x61c243438b86b2))))))) (q (q (q (q (q (q (w 0xe8e2c1859e830f 0x294a1f3c25d10c5 0x1324522440f8186 0x13061f28594894b) (w 0xbf226dc909145d 0xb6a18bc2ff062e 0xbe435386bf07ca 0x6fa16dc37d06fe)) (q (w 0x19a440f437d9262 0x177c29287568a57 0x1ee409e823c8a63 0x11ec0d08a0d091e) (w 0x15f611587348a9f 0xe8a2cfc2d31335 0x22340fe43a392ca 0xc422d7c67d0d0a))) (q (q (w 0xb4c47c431184b2 0xb543ec45b986a6 0xe0448b45d386a6 0x182e06e860e8bbb) (w 0x18460c18953121d 0x127a315c35308b9 0x21ca0d3c1a70356 0x98c45541ab87ea)) (q (w 0x165c5ae8bbe893f 0xd24588463388f6 0x18fe2c188dc8693 0xcba33dc1350345) (w 0x1c5a344c37109fe 0x1e8c2ed468f889a 0x1afe4be89388d4b 0x1c5e06380c30bb5)))) (q (q (q (w 0x46a0c9c54d0325 0x36c2ed434d869a 0x101458340db81c6 0x6a433a827c81c7) (w 0x29dc14d824d07ca 0x19fc399889301de 0x22dc30d885d0c6e 0xc6410386670cda)) (q (w 0x1ba411687b504aa 0x8440168511028e 0x2824272819d026a 0x1ef43df8a0d0a92) (w 0x2a44a483d3074e 0x15ec3db84bf08f6 0x3340058b908a9b 0x11ec548802d02ce))) (q (q (w 0x58a33ac54d097e 0x3340bd800b0c76 0x12fc23d802d028e 0x12fc23d86751522) (w 0x8ac3bf40cd8a9a 0x3361d980cd02c7 0x8443748b01126d 0x1ef41e88a910f7e)) (q (w 0x11ec2a687bb019a 0x11ac04840cd897e 0x1a1c2f287450242 0xa2c4f8816b0e66) (w 0x28f43e785fb0b06 0x2d7415387c902f6 0x4f4247819709ca 0x11ec48f87cd04aa))))) (q (q (q (q (w 0x1ed411586e9097e 0xfc4494416b845a 0x2104105835f0756 0x2d6c58087bb070e) (w 0x5244f785cb0f7e 0xc9c12a816b176a 0x123c3e687c909ca 0x4f448f8b5d0a92)) (q (w 0x28f425f847b02fa 0x8b43da822b0dd2 0x123c16184dc82d7 0x65e25f847b0a92) (w 0x12fc23d85cf13dd 0x17344204211947a 0x105c1c383ab0416 0x12fc254824302fe))) (q (q (w 0x17ec0b3894f08f6 0x82e108822d147a 0x11ae4f888db040d 0x51438484e50152) (w 0x9542c1820b16b6 0x1ba451e87cd0bf6 0x1f3c11687b50456 0x253c1a381350422)) (q (w 0x11ec25f81670952 0x51419582388417 0x176c05085d516b6 0x82c00a87bd15d6) (w 0x59c4a784a9068e 0x19c11584bf08f6 0x176c04e85788143 0x1ef45758385139e)))) (q (q (q (w 0x65c2d485b3002a 0x11ec03380a1091e 0x5ac1158a3d097e 0x441a58b5a80cf) (w 0x1b443a7810f0146 0xb2c017802b06be 0x16d42d987bf1412 0xc9c26e85e90a6a)) (q (w 0x11ec2a4848f0562 0x1f240b58a3d097e 0xae11580670f76 0x79c102887d0cd9) (w 0xbe37485a90af2 0x1d14050c05713a9 0xbc24687b90116 0x176c1ae838d06be))) (q (q (w 0x17a429a87bf15d6 0x1eec5b187c9147a 0x50409a822b00ce 0x70c1a3816f02e2) (w 0x12a4108894f0486 0x11ec25f802b02ce 0x9543e38206805f 0x12a4288802f0f9a)) (q (w 0x2d8c015813502ce 0x8443e780670f76 0x8ac37484bf08f6 0x802015c22d0f6a) (w 0xe1c2bc81e70f8e 0x123c0a281350c66 0x14442a585270f76 0x1efc12a8a091602)))))) (q (q (q (q (q (w 0x179c2f887cf0f9a 0x1ba43da802b0bbe 0x12fc23d822b045a 0x65a015ca3d0ed6) (w 0xac3bf402f828e 0x19e0b180148057 0x28e01583cf0f7a 0x2d6c0bf81f90021)) (q (w 0xc4ed88d50486 0x14d423d8697000a 0x14dc0bd8a8082d7 0x11ec0b583090a0a) (w 0x2d6c210843682d7 0x5243ea825f0e3e 0x76424f41978ed6 0x8b4114819702d6))) (q (q (w 0x11ec50484570bd6 0x5ae01580a3097e 0x1ecc28f81d913f1 0x152415886d0832f) (w 0x12ac23781670e9e 0x28243b582e50a66 0x14d43dd84bf08f6 0x1e4c1e0894e83f3)) (q (w 0x14145ad80110476 0xac23d85bb0b6e 0x2f3c3a2420b8f66 0x5c42df808b0492) (w 0x70c0cf89070a0a 0x163c29b81b916b6 0x7e41ae820b0b1a 0x2d8c23d8a0908ae)))) (q (q (q (w 0x1f241af87bb0f6a 0x14d425f822f032e 0x7e63b580a302d6 0x108421a833116b5) (w 0x18e4442874f0a5e 0x1b8c36c86b10566 0x7e41f88941118e 0x8bc0cb87c906be)) (q (w 0x1ed45b187c50ed6 0x28c3dd86e902d6 0x28e0b1802b0af6 0x14d20b5c1d9067d) (w 0x28c3df83d307a2 0xc45e640a38056 0x1d3c091854e832f 0xc340a1874507e2))) (q (q (w 0x2d8c3da8255179e 0x8ac11680cd0dd2 0x28c3e684bf0f92 0xac3df83d30f76) (w 0x23c444941438efe 0x180c28d82d30a22 0x12ec20583f90dfe 0x1ba43da80f30cd6)) (q (w 0x1da4115822d0f9e 0xdec3bf81430a76 0xf4c1e887bb0f7a 0x11ec23f84970f7e) (w 0x1f3401587c50f6e 0x2c043da41438146 0x1f34115822d0dd2 0x7663dd81430146))))) (q (q (q (q (w 0x6820fcc4a10535 0x73c3a78745023a 0x24a40fc83f10812 0x1ba412a87c906be) (w 0x68627287cd0f6a 0x75e2c181d71125 0x13940d087690f9e 0x68637487cd0f6a)) (q (w 0x186c361828f0401 0x82e44987410e76 0x3c105844b0f9d 0x253c5c882d1068e) (w 0x123c161813502ce 0x1ba412a81a1091a 0x8b43da822b019a 0xac0ec83cf0f7a))) (q (q (w 0x282428880a30f9a 0x1dfc25f847b0286 0x28e141816a8057 0x128a066c24b1075) (w 0x27241d383a1014e 0x267418f80d70596 0x149c247855d0062 0x282400382270326)) (q (w 0x4a053c4bf08f6 0x25bc1ea40d7871e 0x35c15482c90012 0x29c27e84fb0306) (w 0x282429389af08ae 0x1d52053c4bf08f6 0x4d4351810f0416 0x139424781bb0336)))) (q (q (q (w 0x16041f7887111c6 0xe941d0826d1082 0xf541688277074e 0x294509804b043a) (w 0x144422b80a702c2 0x89c12a85270ed2 0x1ba425f847b1412 0x1a8a053c57b000e)) (q (w 0x29c50684e503ae 0x11ec50487690a22 0x29e00386e9097e 0x18fc043811d0ea9) (w 0x29402180470416 0x4d4351831f06ee 0x123c2ae819b133a 0x253c27e82d1091a))) (q (q (w 0x7d40f982150306 0x115c2bd80a703ce 0x149c4d787690a22 0x2824113819304aa) (w 0x1c37484bf08f6 0x1dc41e785ac8087 0x1ba425f8b010086 0x26b2021c63d000e)) (q (w 0x1dbc2d0845d0666 0xfd4202883f111a 0x271c39c873f0546 0x21e2c188930416) (w 0xe3442083e909c5 0x1e24052899d03ea 0x5f40c286a3010e 0x12342478a81026a))))))))) (q (q (q (q (q (q (q (q (w 0x10c1138a3d0a96 0x14ec3b4863d04aa 0x144400386e908fe 0x10e25f847b1412) (w 0x2832043c2c90f0d 0x20ac48182c90656 0x1e1c053c4bf08f6 0x1ba45808043044e)) (q (w 0x2c043c340d7800e 0x50e00386e9021f 0x7610180ad0039 0x176c509844b025d) (w 0x89c06b81430946 0x12fc23d8a090b96 0x10c51e85fb0292 0x176a06bc29108ae))) (q (q (w 0x50e23d84a3014e 0x35e11380d70f31 0x164c0a481750025 0x5ec23d84a3013e) (w 0x526003802f02fa 0xb9c121844b0265 0x5ec0a485db1426 0x1c11383d5005e)) (q (w 0x12fc23d8a0908ae 0x2a02017c0d70086 0x174429b413389ba 0x7042bc8bb70612) (w 0x36c2ed81f5071a 0x282401783cf014a 0x35c02184bf08f6 0x54c1de8610805f)))) (q (q (q (w 0x1fba0a4c4bf08f6 0x1fd20b5c81b1602 0x1e6458089550b06 0x70c045816b0106) (w 0xf3c0a485370372 0x67c06b800d1412 0x12fc22b830906ba 0x1424272804308f6)) (q (w 0x15240a08023141a 0x1c374802f058e 0xa6c2b18ad481af 0x20c3cc825512aa) (w 0x15240a0813509ca 0xb1c50680070dd2 0x15240a08795005e 0x20e0178043058e))) (q (q (w 0x20c04881150115 0x24c4255815f03ca 0x15240a0802301ae 0xc240cf82c706ba) (w 0xa4422b84bf08f6 0x8e01780030086 0x89c3cc8b01010d 0x12fc23d802311fe)) (q (w 0x1c374802f0086 0xbe0a986108047 0x2824021c34b037d 0x22041c4bf08f6) (w 0x2a0428286970892 0x20c172824302f6 0x8c25f847b1412 0x227a041c007044e))))) (q (q (q (q (w 0x52446885070332 0x89c286808310f2 0x8c00684bf08f6 0x89c3c440838056) (w 0x128c41585da810f 0x5ec54085a90b66 0x252405282690a6e 0x12fc0038227079e)) (q (w 0x5404340d788f6 0x35a043c0070046 0x282404180870c3a 0xac01184bf08f6) (w 0x179c11380a28107 0x8e01580230106 0x1c11382630219 0x7d41c688408107))) (q (q (w 0x12fc23d80a5133a 0x28e1138780810f 0x8e01582250046 0xdf206bc21b0795) (w 0x6740a383090006 0x11ec506854911fe 0xf443c54115897e 0x81c46d85a082d7)) (q (w 0x1e6c12a80bd0b06 0x89433487810f0e 0x189c09a84e50dd2 0x1c506819d028e) (w 0x10ec3c541758a92 0x6740a385050012 0xb942a48007141a 0x15dc1e4821c8327)))) (q (q (q (w 0x54c30882870c2e 0x11ec0c981750b82 0x15240ce800d097e 0x173c51e4153941a) (w 0x11ec25f84a70292 0x6740a984a70086 0x3423d8a0d0a92 0x5ec0994043897e)) (q (w 0x2456280110486 0x86c4a782e50792 0x12fc23d8a3d042e 0x5ac25e80db000e) (w 0x12fc23d80db058e 0x10ec2fd41498086 0xb1c00440118022 0x138c2f4878a82a7))) (q (q (w 0xc9c2bc8a8102fa 0x54c2ed82cb071a 0x28f410a801104da 0x10c0038225014a) (w 0x129c17289ef0952 0x460b5847b097e 0x5ec30485cb0485 0x11ec2478a81010e)) (q (w 0x21e51e8007097e 0x4cc0df817b0485 0xc9c3c585e9176a 0x5ac51e834b010e) (w 0x11ec02181490022 0xac0118007097e 0xe440028bb68023 0xc3c021c1430af2)))))) (q (q (q (q (q (w 0x14dc04f8a13042a 0x5ec0be82430516 0x12fc23d85e90266 0x17ea043ca3d000e) (w 0x21a052c7f7002a 0x50c5db4087864e 0x14dc04f8a130612 0xc40bd817d0486)) (q (w 0x17a4043848f1502 0x12fc51e847b014a 0x27c2018c007044a 0x17843c540878ac6) (w 0x452018ca3d0062 0x29c1858391005e 0x3425f847b11fe 0x28340ce8147000a))) (q (q (w 0x1fda017c549000e 0x10a052c0150bd2 0xc3c099817d09c6 0x58410a89310612) (w 0xc425484a713de 0x11ec51e80a5005e 0x15e2017c007097e 0x5f41c884e3042a)) (q (w 0xc3c1658133000a 0xf4c57b81150612 0x12a40b084a7000e 0xbc3c5847b097e) (w 0xe4410a88408063 0x2edc0be8005013e 0x57c184830f0266 0x12fc23d84ab037e)))) (q (q (q (w 0x4ca021c3d3000e 0x90c0bd8a81064e 0x12fc23d81150086 0xbc018878b000e) (w 0xac01180111096 0xac0038011041a 0xcfc15a80828023 0x11ec2f384f90826)) (q (w 0xf4c3c5402f897e 0x10e46d89f08063 0x8f2041c58308d5 0xe243a88b8d08c2) (w 0x1ba43e887d306f6 0x2962cb83ec813f 0x9543b0869d0105 0x47c11e40838dd2))) (q (q (w 0x20c35783c6814f 0xfb42c087870dd2 0x27c23080a704e2 0x60c3c583d116ee) (w 0x4b409a8029005a 0x15242d284e509fa 0x1da41128007141a 0x19a423d84bf135e)) (q (w 0x2b8a014c031005e 0x292016c48f032e 0xd2c25580090432 0x8f428d893304e2) (w 0xc00384bf08f6 0x2bd43dc802f08d2 0x13f40c184fb0596 0x26bc00385f1005a))))) (q (q (q (q (w 0x11ec1e884bf0b5a 0x165c1f188408007 0x243c11f81088013 0x11c400483910872) (w 0x7cc00287670006 0x13ec0c18af50596 0x1ee42d6802d09fa 0x26bc00383d10be2)) (q (w 0x1e2c017847b097e 0xe11280310052 0x4400185870f15 0xac11380230056) (w 0x1625c8a8a8007 0x1962003c1571585 0x217442a8b270366 0x183436c86d7107e))) (q (q (w 0xd7c2c182af08ba 0x4611687b48013 0x210c1fa84050011 0x139c3e287b706be) (w 0x1ba43e480030f82 0x1efc3e685830456 0x2572004c2270f9e 0x1eec5b184010746)) (q (w 0x1f3c00487bd079e 0x1efc3e480030f82 0x2611582270f9a 0x44011c2550ed9) (w 0xa637480030f82 0x21444d881c904f9 0x2e4056860a8057 0x18c441f824c805b)))) (q (q (q (w 0x19e401680e90056 0x1ed412a82af060e 0x1eec1e787bd045a 0xa420083f5080a) (w 0x8ac37480090b82 0x1f0427387c50f6e 0x1f243df87cd0006 0x1a643654009844e)) (q (w 0x15415d80b90b8a 0x93433140298972 0x1a1c41f8a770536 0x19cc59186e30db2) (w 0x34c014850f164a 0x1eec1e787bd01a2 0x139c3e287b71602 0x8ac3da86e904aa))) (q (q (w 0x1efc3e480030f82 0x170411380090f9a 0x73432d8b228013 0x29dc4aa899704f6) (w 0x1ccc34387c50f6e 0x1ba44f88731111a 0x1f3c11587b50b06 0x1f3427387bf0012)) (q (w 0xc11387c10f92 0x8ac00a4009845a 0x1f04168874c802b 0x13da015c35f0006) (w 0x22142858b1306fe 0x1b6402980550d0e 0x12e422e88f50dc6 0xaf2016c2b706be))))))) (q (q (q (q (q (q (w 0x1f3c2eb858d000e 0x2d8c46383f1005a 0x1f143db84c70dd2 0x1b443a7822d0f6a) (w 0xd7c00187c1056e 0x1eec003c02b0456 0x2400a87bd079e 0x89c3e4800d0f7e)) (q (w 0x12e407980108013 0xf4c1e887bb0f7a 0xc3e087c50012 0x1f32004c2270f92) (w 0x1f040068007024a 0x89c3df87c90006 0x1b6423a89d8800f 0xea422e89ef0562))) (q (q (w 0x462bf83850b9e 0x1d1457780471385 0x5745e78511095a 0x2a43d78309063e) (w 0xac416683290bb6 0xd7c1d489a30756 0x1f04188874f081e 0xbe1df80e88057)) (q (w 0xec431c861b0152 0x7e415887190392 0x282428887af0a7e 0x443de802b0ae6) (w 0x139c12a802307e2 0x1f143db87cd0bf6 0x1ba411687b50afe 0x1c3dd80090456)))) (q (q (q (w 0xc3e084b9098e 0x89c3df87c906be 0x228c5d584f68023 0x15434387450a16) (w 0x23d4371805700a6 0xea44d182b108ba 0x8ac37487c50f6e 0xd7c00187c10972)) (q (w 0xae1c287cf0f7e 0x2d4018c63912ed 0x2d6c3a786e3146a 0x10bc219841d1282) (w 0x1ef41c2802b07e2 0x1f240088879002a 0x8b43da87bf098e 0x1c3dd822b0dd2))) (q (q (w 0x2a12003c009044e 0x20f419d81b50a22 0x25e41cd401190ba 0xe143dd801596c6) (w 0x73432d80110f7a 0x1edc4aa89970392 0x1c9c2b983790f8a 0x1cbc38a872d112a)) (q (w 0x160c4f887330d0e 0x1f3437487c109ce 0x2ed411585e90f9e 0x1f2400184c70afe) (w 0x89c11687b50012 0x243400a4011800e 0x1d3a015c7c112f2 0x80c1f380a914a2))))) (q (q (q (q (w 0x1ef421f8b5a8107 0xea40178423082e 0x121424382b103fe 0xac3dd80830ace) (w 0x2254375871514d6 0x1cb439786390c36 0x139c12a89f10e66 0x17a43e787cd0b06)) (q (w 0x8ac374857f176a 0x1ed400380110972 0x1f043e48009045a 0x131c11387b70f8a) (w 0xdbc23940078006 0x46003877e8013 0x1cc432a402b8442 0x20e35c88c90dda))) (q (q (w 0x80a04fc0070f01 0x9542b485610086 0xadc0418b12814b 0x80a041c4e70972) (w 0x186c3988087810e 0x29e12a86bd1192 0x20a084c7731685 0x139c12a80bd014a)) (q (w 0x12e4535802e8107 0x1e0c3c884e704aa 0x1c5422087891686 0x1ccc39786390c36) (w 0x2cc2052c2550212 0x4dc41683b7172a 0x1e0c3c884b90916 0x1c9c42e883d0562)))) (q (q (q (w 0x9543b9872d0dd6 0x1e241bc84450f36 0x2b44e783ab0762 0x109c05280a90172) (w 0x1e34041878707a6 0xc003801111fa 0x45611086e8814b 0xba052c011014a)) (q (w 0x11043c441258392 0x222c0e4802f025b 0x1e4434386390c36 0x4ce12e80b50f06) (w 0x97409987330211 0x1e343a582250f02 0x29400380110006 0x1432015c02b0dd2))) (q (q (w 0xac33480070882 0x294012812c814b 0x1c001802b0cd2 0x1a92015c0070f2a) (w 0x17544d180a581b6 0x1c3ca40db8866 0x4ce2cf83008213 0x2c5c3b9825b0ced)) (q (w 0x186c41f829b14ee 0x4cc35086990d0e 0x9541af84b90632 0x8c1fa84e70052) (w 0x1dcc59386768287 0x1a1c41f829b14ee 0x139c12a86a10d32 0x2b430a80e6828f)))))) (q (q (q (q (q (w 0x51c09980d103d6 0xd7c25c8143026e 0xfd4273802904aa 0x2c459140e78046) (w 0x1c543718b270a8e 0x18c431a8639107e 0xf9415786a68163 0xa6a099c0ad01ca)) (q (w 0x1b8c343861b024a 0x9540748b251646 0x2d32014c4e70052 0xa431880b1116e) (w 0x45c1fa80e70266 0x1e6412a84e70046 0x1e2425c835f00e6 0x1e443c1878d0f02))) (q (q (w 0x89408480070006 0xa600882210dd2 0x2d82058c433139d 0x1c7c2dd8421089a) (w 0x39e2eb858d03c6 0x1e1c073802d0f35 0x3400187830f1a 0x8843748109000e)) (q (w 0x39e01481310022 0x27e0088225013d 0x1ba400381f101cd 0x39e04f80110442) (w 0x1d2c20186b11281 0x1ba408480070f0e 0x4411080e7013e 0xe141e780da813f)))) (q (q (q (w 0x9dc08982e281b7 0x174322812b1346 0x1ca41e58a350f46 0x1d2c3cd8253016a) (w 0xf3c11086e9000e 0xa404f80db070a 0x1c3c08011044a 0x216206dc011044a)) (q (w 0x19144d183a913ca 0xe1406d85d7089a 0x1c001809f079e 0xc443a5409f8052) (w 0x273c4d180a50186 0x1272052c385079e 0x1e1c05283f11286 0x1e043cc8b0109ce))) (q (q (w 0x42400380030f1a 0x27c01482210dd2 0xac3c58011044a 0x89c3c54007800e) (w 0x120412040118f7e 0x8bc12a80a701e6 0x1f143748b63002a 0x1ed44bc837b0f82)) (q (w 0x1ef4001893502c6 0x29fc29a86690f76 0x4400384c30be2 0x4400384c3148a) (w 0x158c5e18b42802b 0x1ce430d802f0406 0x2c6c35e867f0c62 0x1e443c1878d167e))))) (q (q (q (q (w 0x19a412a80bd0f12 0xc2a8850d0f02 0x17c411086e914fe 0x89400384c30022) (w 0x130c0088a45044e 0x8ca00ac015000e 0x9ec13c8779113a 0x29da014c2550256)) (q (w 0x13dc1838b310b5e 0xa405c80ad0c1e 0xfd406e8583108a 0x6aa014c255138e) (w 0x6cc0fe845b108a 0x1c9c42e85831126 0xa42788731111a 0x11741a88a548053))) (q (q (w 0x21c434284e5111a 0x177c298827714ee 0x14ec24b80290f9e 0x1f143db80070986) (w 0x95400a80030f82 0x1ed43bf822b0dd2 0x18ac50d402b926a 0x101409c883d111a)) (q (w 0x24ac29e867d0d0a 0x1f3c298827714ee 0xac2b185830b0a 0x1f143db80070986) (w 0x95400a80030f82 0x1ed43bf822b0dd2 0x2a243a7402b926a 0x1ea44e0868d0186)))) (q (q (q (w 0xfc4480402f870a 0x1f3c2c1802f1346 0x1ef41e7838504c2 0x95458087bb0056) (w 0x24d43da822b0dd2 0xc00a80070efe 0xac03387cc8057 0xbc22487bc805f)) (q (w 0x16dc1f8814a80cf 0x76c0f0851f0e8a 0xd44050409f8ed6 0x27c390855d0e8a) (w 0x113c5ad409f89fe 0x8ac5b18067013e 0x1ef41e787bb0efe 0x1f342f38413005e))) (q (q (w 0x1c26180150056 0x35a017c2270057 0x176015801500ba 0xfc42018a230e95) (w 0x24bc4ae40678eca 0x21d2033c0bd00ce 0x57c2ba84ad078a 0x1e3403389af0a52)) (q (w 0x1ba40178a3b002a 0x1c261802b0442 0xf3c3cc87870006 0x19e003802f1476) (w 0xac01782210419 0x19e01780670f32 0x1e0204fc02f0f11 0x5404f83cf021e)))))))) (q (q (q (q (q (w 0x19c1128a3b005e 0x1c01582210dd2 0x130c1468530813f 0x2960158015000e) (w 0x1e0c3c680290f01 0x14ec00184970f22 0x19c04f8583005e 0xac11086e9044a)) (q (w 0x1e6a033c007002a 0x294033809f805e 0x149c17284ac80cf 0x17cc051802a814b) (w 0x1e7a051c00700ce 0x19c2f9802b0442 0xbc00a8401000e 0x178c06382aa814f))) (q (q (w 0xf2c4e68a890e96 0x1d4c05280e10892 0x1e1c1e7838500ba 0x1c26180030eca) (w 0x160c051802b002a 0x18f40178789014e 0x1c03385e70056 0x179c017879880bb)) (q (w 0x1e32053c00700ce 0x1e0c2c187910052 0x14ec0018497005e 0x17405380a3000e) (w 0xe0158115002a 0x5653b88a51059 0x19c2ef8003013d 0xf3c1d44003800e)))) (q (q (q (w 0x73c4504007870a 0x175406385da8053 0xadc3c3402b8162 0x1e045b48798805f) (w 0x4c007817680bb 0x260918008801f 0x24fa009c52114c5 0x10bc00740678496)) (q (w 0xf94076409f883a 0x2cac42f87728147 0x35e2c18954814f 0x20ca06dc5e90afd) (w 0x24ec259851308ee 0x39e3e487c30f82 0x10b2004c42b0011 0x1dfa079c795088a))) (q (q (w 0xdcc3a1410981c2 0x16742df87988227 0x13d412483f109ca 0x22144188b1b073e) (w 0xb8a092c0bd096a 0x255c3cb41439346 0x100c4bf852e828f 0x1e443a580b7144e)) (q (w 0xb1407c82de816f 0x2f429740f9883e 0x18c07c89908293 0x1e5a07cc11d0d52) (w 0xea0a9c78f0006 0x324374403b85ae 0x166c02e825502af 0x2c043c0405d8f02))))) (q (q (q (q (w 0x57e4b6878712ae 0x13c40b0c2c30f19 0x170c1f880e3000e 0x1e0c39987411246) (w 0x9e42c180030f1e 0x28e405482550256 0x255c3c083cf070a 0x79c582821c82c7)) (q (w 0x9dc0b1861b0406 0x1dfc0708a110256 0x1e6c12a83090006 0x255c3c0879908a2) (w 0xf3c1c28a390152 0x1e644ab8781021e 0x25ac3cf410f92da 0x1e640b1c40112ae))) (q (q (w 0x1eb20bac78702d7 0xb5c1dd417792be 0x12c416182d882fb 0x22dc0fb82fd0f1a) (w 0x18c431a80210272 0xf9405c8605053e 0x1e0c18386a7164a 0x64e12a83150f22)) (q (w 0xa941d784b502c1 0x64c413835306f2 0x10c44ab878102fa 0xc3c7895f05ae) (w 0x5f61fa85dc82c3 0x1a9c59283e50c09 0x18ac35380a3060e 0x1ccc3988639111a)))) (q (q (q (w 0x1e443c1895f02c2 0x1e3c16b817d062a 0x4cc07640a38006 0x3440c9416181d2) (w 0x20fc36b862b02c2 0x1b24360883d0c72 0x1e0c16b817d0146 0xc3c783150f22)) (q (w 0x274a051c9570f02 0x2d430981618db2 0x1e0c1f241938812 0x1a408e8088832f) (w 0x11741a8807f0e86 0x209c094407f80a2 0x81c1fa85690032 0x22dc41f86130406))) (w 0x95433e867f107a 0x113 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,2040039),(2,4169419077553211621384),(3,1121517267924459716),(4,9445746394416463192209),(6,163),(7,14631420108),(8,16711942240),(9,4685909887871848267823),(10,572025876515373109),(14,762601289780525077914945159174),(15,12101532525199028715525),(17,37783101282034714921148469),(18,1139536064345866327),(20,4169401053807041282065),(21,76473745542069733964357766),(22,21103786607844569405602923342847189012),(23,116559507660869),(24,29059375124),(27,188022595969046),(29,1860148281293463639),(33,11400650854583381794869),(36,972895731106242695),(38,7342659925882862485639),(39,7305658333200229924999),(46,7859177758897701101629),(48,47193029724323313617874886896212115460),(50,71334740884036637108084869),(51,2398355985198288879636),(54,14611406631727425667101),(57,1139537711398051893),(63,871571751303976111405638492169),(65,4612194980716322758709),(67,940927521757171778295085572116),(68,3579439762663403538335099407223243321108496393),(70,7674638256168252833927),(75,1531274456545288211),(76,15638257893),(79,139103053717710),(80,53331682820113),(81,41376542029657281134305263265365286965),(82,8892375605649576943782),(83,4686036006804967432252),(88,9335174015816043831444),(91,871612556682508328791997849678),(93,1824004582758588422),(96,42540427859498684541034913448173207702),(98,100616589467734),(102,1387155418836852789),(106,3173137230899041058820),(107,4686036004053637832752),(109,1139547610493493464),(110,712711),(113,2576175538225075449395465035399212),(115,594280740504145395700239827012),(117,124830151204892793898000471),(121,1080987616902176855),(123,131956831748201),(124,64987622045089563243847813),(129,17114431656),(130,62870636581021727692275848),(131,69826572509271),(132,14429782167),(134,9335174030110769184956),(135,9298280527668087947361),(137,1085491219281543184),(138,16711606324),(139,563012082338471996),(140,1139531116745236676),(146,1032519370215032420592121315381),(147,161631296610310),(149,4685765762786892619796),(150,15100870742),(151,5172586446448372684998147017162884),(152,107),(153,2150175605558739445819580080103433),(157,1315106069726666756),(161,66498890031626627761455238),(162,71335183677961896652873934),(163,1581224),(164,841883855432555732500256227381),(165,53332488126481),(166,391846156487016468),(167,59487334344221021694586083048166318178),(168,11953940565911115702276),(169,1376358),(171,117108525670452),(172,59848580340445931772117127),(175,1121512866723111009),(176,228706807980061),(177,1121488674581389397),(178,1035923583082487942),(180,210015244238899),(181,1135044006570106965),(186,1135044009523478625),(187,6936846558870360446474261157658633),(188,4649056922773817245740),(190,563003285842878534),(192,12544168821173281521669),(193,102266259734690),(195,107598382910851810972803117),(198,17114431670),(201,563003283762225181),(202,2515281262251981731506388558430236),(203,218264332550153),(211,13208337187766832341039),(214,13208337187768711503919),(215,13577312602188096593959),(216,1216014784571498502),(217,210015244754991),(219,15503581351),(222,468418346409426952),(238,572024230469492833),(246,812187197062890234389511913540),(247,139104865665236),(251,3481929),(260,1387155418031472676),(261,314474552969025094856703647780),(265,1013431426489106600),(271,153935184896008),(273,107605761608481291773313029),(280,633902378470253114877692625053),(281,871547570499917299768749309996),(286,5111711971772587458231506138464396),(290,1117016417478811854),(294,1711436585125814331),(299,1441220604597739537),(306,42207532655818064223487422742362464392),(310,1031444175731146949),(312,1135012671898681500),(313,125358352932996),(314,34156213156237182209867824),(319,102770058275970783923052564),(320,13208440776058034995287),(334,153937332576278),(339,138554573168781),(342,12214992905),(343,53332153065494),(351,16644841598),(352,468418346409443336),(359,15384967400829044949012),(365,3992279858616762383393142519677769382013452292),(368,15237506058024617959431),(369,92368775725188),(373,72846599139315178533879943),(374,508963389251969046),(375,126457663250566),(376,8412634140247971733645),(378,11807303351597028188180),(380,108210962388052657274740804),(385,17047691390),(387,15053020595190753755202),(393,123323420617485105863606301),(395,812186592599971418775486529540),(400,812186592599971418776158175302),(401,1044961022799651021),(402,6247229771624791176886891294375942),(406,8458398706495535807934371929292853),(411,810733704968315012),(412,1387199400644091954),(413,1860056472676393039),(414,15680227902597896912910),(415,77380587629366377950445736),(417,7637744768020833730696),(418,72846304058987637320040653),(420,15436669071),(422,932349587209011350),(423,20605184100367327650158143197099343900),(427,4169459613798484279344),(429,1842008535035191302),(435,96725429056286703745384493),(442,124825428261902437403082761),(453,193520556744781),(458,122113314269300151913250860),(470,436899746758705172),(476,508963937195294737),(486,8302025743299115630788),(495,15237560094622271291418),(498,218257487446025),(499,1387177408264028189),(501,8781695141208057888974),(507,14943123743886230568966),(509,1130507972356915350),(518,16644841676),(520,2150173130585465956269840052797468),(524,5679337152260212272467214726217734),(525,15089945617330784911409),(532,77078356174462170967818414),(553,1144046258022572119),(554,819740900598718549),(556,193520556802127),(567,77380587539282836839481501),(572,762659319474267695125717221380),(574,15436906723),(577,5838635027),(589,8892253977669620965521),(590,14020088505352482988085),(593,1126024165952250003),(594,1121528813736173783),(599,614090803816416130059610931383),(608,32038969451239472898392073),(617,1000371008844342418963274612780),(619,279808000370424893023302664236),(620,1376320),(621,76473782525628771802038429),(623,13429788191944442880044),(624,31435871780665638345375810),(628,33853833920188962826453008),(629,14020966716625669070893),(630,51177813418727112107920468847133605894),(631,314470321470415540720478142508),(632,14020088513049668362285),(633,13429734148748914294828),(634,13134568226422474448981),(635,1823994134176776196),(645,122113314269304002955452469),(646,139102583947432),(647,1769950938648330244),(651,12101573075742046683204),(657,1769972931565568044),(661,2064508),(663,841883855432555732500256227348),(668,1144045712428351662),(673,176480140083262),(674,9445872513899338244253),(685,468427692258238472),(693,2039872),(696,3800421128089433776150),(702,16711491636),(714,1783483730447679532),(716,864795044384989340),(725,8560320698775009263749),(728,1531274456545263635),(732,468427693399597064),(745,3837386691425694507076),(746,1139529467276009619),(749,9798992004),(753,117110270566547),(754,1441214007528095761),(759,465523892308099012833568045482388725547052),(767,1751936540138848260),(768,46691283537453341620297579809502248980),(770,153935184723973),(771,9335178533711067709628),(774,14942340130748496445506),(775,1842008532686258180),(777,15385147558008749203476),(780,5192923327529852774867304614961302),(781,3547445),(783,487303126926414804873430394193598350737452),(784,3318029),(788,3481873),(789,23623114831),(790,193520556793941),(795,3514649),(796,3547417),(800,3514653),(801,3547421),(802,1139532216055480488),(803,3252517),(806,1769950940997263366),(808,3187007),(809,3252549),(811,3285317),(812,1819512527466643500),(813,1842030525603495980),(814,3318085),(815,37783101264017565485015076),(818,3318087),(820,16913473660),(821,563000536660975669),(823,188023401275477),(824,3318109),(829,8707709976289488240677),(835,3547457),(836,76473450412173454421926028),(839,140204377301196),(840,51177427936563469212387987540404125700),(842,136354073264332),(845,3023177),(847,572019281995890755),(851,14610298737421724516418),(853,77380144799408472895103136),(854,4649056922773817270316),(856,13023838211936405069853),(858,436899746758688776),(859,12101573076292473503812),(861,47833453608980),(863,115465624213973144286584902),(865,3449175),(867,1387137825576951828),(874,414377899525832712),(879,8449599696438547423365),(880,15384967400829514850324),(882,77380587498732848208527522),(884,1474612),(886,3481957),(888,841830662511993713534555160596),(889,3383655),(891,3449191),(892,3481959),(896,277331515939669825596911108140),(898,2515296122367639844610651296153604),(901,28991823952),(902,945824577910313307722951958572),(906,3481969),(907,117108525670534),(909,18790645777),(910,193520556793885),(911,1148557009912176828),(912,77380587593332631518183569),(913,16644759756),(914,98966516703367),(917,233104988913774),(923,13208440776058035019846),(931,131951059804241),(953,14020097521898996146236),(954,1711436584052031547),(955,2031680),(956,51177428023221085793878941840464576518),(962,136353871487108),(974,3911029531088892821543),(975,7084360464604760604757),(976,1117010917370028164),(979,465527381693886843984203389445086791122948),(981,1148557009375371469),(984,1144046262788145343),(995,169883070341230),(1003,1589827848435712068),(1008,66498853138080201460809736),(1011,136349240836228),(1028,136355549839465),(1033,115465033918169381509677135),(1034,307042983687519092713074475052),(1042,188023401275474),(1046,210015244755006),(1052,47833453608968),(1054,3383639),(1055,3416445),(1059,1071984270166614182),(1060,14093884498193834369086),(1061,17114136672),(1066,14020088513050473570349),(1069,4612235505416387600413),(1070,3383679),(1072,314474553079800153585719410768),(1074,1387154319325175837),(1075,1148557009912430812),(1076,13208364209916567396422),(1078,596757225156310956348273868950),(1079,27807507699143586152136724),(1083,25703489616),(1087,21542740048),(1089,990910679573217349),(1090,3416405),(1093,1441220604597764125),(1094,3514721),(1096,2629941),(1097,210015244755054),(1107,572017630178164784),(1108,115464148397858562643484718),(1110,262470492037476332793191841836),(1114,563003285909954620),(1115,3416373),(1116,9445872508949925167261),(1118,2793781),(1119,8264961068879242076213),(1120,2535563671855448907461402672087084),(1123,3579082728199984545812),(1124,3514709),(1127,210015244476478),(1129,13134568226422474448964),(1136,226503757905980),(1138,13208364209916567248966),(1142,18858385500),(1143,12101573076290661130248),(1145,3449161),(1147,3837359667078345834504),(1148,468427692929761288),(1149,15237582624166152822822),(1152,563017030140919868),(1154,2031809),(1155,9335097462319832735908),(1156,1139514621251829917),(1160,8892267488468502978696),(1163,436899747228958790),(1164,563006584780415061),(1169,1711437685778513980),(1172,4612172460519632535612),(1176,117661570228358),(1177,14362927238),(1179,16711598144),(1180,1720444884832100455),(1182,1612349146651205719),(1184,193521630584924),(1186,3449113),(1187,38387453524891685070815270),(1188,1153058409375523029),(1189,1044962122512515238),(1195,16711688360),(1196,14020088513050473668653),(1198,1531279404817883156),(1199,188023401275411),(1200,292766964349304840),(1206,16711483444),(1208,2040001),(1209,1860043827621584934),(1218,14020088513050473963580),(1221,13208364209916567281702),(1222,1130533264211607716),(1224,990910129817288852),(1228,14429896830),(1231,9335137996365679403184),(1232,990910129816895557),(1233,990910679573217413),(1234,14094897809208564785231),(1236,968378385771675814),(1237,1720444884026400827),(1241,1139547059999326365),(1242,76473265944715673285705885),(1251,572025878663102524),(1255,1121517267924459668),(1256,9408961006405808742613),(1258,53331682820104),(1259,1135007168165814357),(1265,6493974569610130817159),(1267,508963389251969091),(1269,108211847831768195333365839),(1272,14020088513050138124341),(1273,23623114769),(1274,9335178533710866424028),(1276,9445872513900143747292),(1279,2150158270771006118239079124811820),(1280,15436669062),(1281,8486475169637499846790),(1282,1612350795918622799),(1288,972895731307823254),(1292,1720444884227874895),(1293,846783026726225685025485504516),(1297,77380587593326032367927453),(1304,1950091627557437460),(1306,972895731106570390),(1308,972894631594926228),(1311,238048629997616),(1314,1121528813937500375),(1315,9335137996365948010660),(1319,18790662161),(1326,8301958157414907936913),(1327,13577312605488242237457),(1328,2695489),(1329,572017632325795902),(1330,72845344589573134576918664),(1333,111225861386506744799698991),(1335,1148557009039925468),(1338,1148518522240155798),(1339,1441220604597878837),(1342,9408924972660920205478),(1343,1153058409375604949),(1348,563017030140698653),(1349,4169432588352093732872),(1353,193520556802065),(1363,9224227824150620070045),(1380,4686022496006085288016),(1381,210015244632155),(1382,1022438075987951764),(1383,1139547611097530584),(1384,14020097521897586565173),(1388,5152328797761643523430703074508974),(1390,837764099563724943),(1391,3910970977696532979718),(1392,13577312605488242499632),(1396,1153060608667254963),(1397,8560329705974398263431),(1406,15089914069593136472110),(1407,1860056472005304382),(1408,563003285440045109),(1409,1387207095547764772),(1413,13209409048328719360087),(1420,1720444884832018511),(1421,1878056575655444533),(1422,277318517883936931955645480969),(1426,1842020080779714564),(1427,1711436585125765173),(1429,1720444885033427047),(1432,14905541226988472623148),(1434,58488547110658666822460959487943000108),(1435,13208422760010325221414),(1437,111225344837124888237309997),(1439,1531279404482338836),(1442,111225344855152482161532945),(1446,11363649248705133256724),(1447,1022421581300023446),(1452,119688268305299409180672066),(1456,119860593524904),(1459,14905446628856040955950),(1463,9335137996365947764900),(1465,13134550211474074664996),(1467,105015642783906),(1479,136351724003460),(1481,136349911523349),(1483,12282306612),(1484,16644177929),(1486,1117016417277452433),(1495,1441214007528112175),(1496,17114792140),(1505,115464222261428487545389103),(1511,508942496047464465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601279 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c36381e90b29 0x1fc0cb86e30c36 0x22453b829b0352 0x64c3a580030f1e) (w 0xc544ab878104aa 0x1fe06887830f22 0x15a40f481a90bdd 0xbd41fa8a770536)) (q (w 0x184c41e86850406 0x18c43178637116e 0x1fc077412984aa 0x30c171812901d2) (w 0x1d2c05180a9018e 0x1e3c3c887830326 0x1e0412a83150006 0x1e243cc896d12ae))) (q (q (w 0x2d8203fc175021e 0x4241c28a350892 0x28e0b5878700fe 0x1e1c02e819312d9) (w 0x184a084c95702c6 0x43e3188129080a 0x1ba406481090e95 0x1e3c3c88783021e)) (q (w 0x1743c487810006 0x255c05481630f0e 0x62c02182f48193 0xb7400c820a8087) (w 0x2cc445680e309ee 0x1014044829b0086 0x271c13c827b07ea 0x1e6c2c18115002a)))) (q (q (q (w 0x34c06881030efe 0x17406480e901de 0x1e0c3c481630f0e 0x2a4001878f0f22) (w 0x57a021c9570f02 0x1fc02180a3079e 0xd7c3eb40438f32 0x28e2278b6080bb)) (q (w 0x5d44e7807f07c2 0x22d448b40438086 0x53409988388193 0x42609480ee81c7) (w 0x12d4479815105f5 0xd4c31585b90db6 0x183c3458129860e 0x37408480b90bfe))) (q (q (w 0x32420280e301a2 0x42612a82d702fa 0x112c41e87a70f35 0x2d8436b86dd067a) (w 0xcc41a9862b00e2 0xa6c31286a70352 0x22402b83e514ee 0x344084805501ca)) (q (w 0x32406e840501c6 0x1e443c182d702fa 0x9541c980030f1e 0x80a038c9570f02) (w 0xa6c0d482f513fe 0xfd44804089852e 0x1c44b640e38b0a 0x10c3c4807f0f32))))) (q (q (q (q (w 0xc48c878e80e3 0x1e243cc80710f0e 0x2bfc47040718086 0x42612a896c80ff) (w 0x4ce31888b70ef1 0x1e243a186010e35 0x4ac13d84410242 0x1e0423984c90f1a)) (q (w 0x1e0c4ab85f114fe 0x546222879b0f22 0x32a0afc0b505e9 0x83c37440cb83f6) (w 0x5ae0fd826e82c7 0x9c209fc13f0dd1 0x9ac374417583f6 0x65e0fd879e8327))) (q (q (w 0x1ca0ccc1fb0b31 0x7ec060407383f6 0x66e0fd83368183 0x1c920cec1fb0479) (w 0x15c10f419f83f6 0x2ae05584828343 0x21a0d5c5611511 0x61a043c8b7107e)) (q (w 0x429541878316 0x6d600187da8317 0x6e645b888504fd 0x168c4f8831d09e5) (w 0x1bb45b941bb84aa 0x9742048612837f 0x12e025804c8383 0x20f437988e50769)))) (q (q (q (w 0x1e5a026c51505ba 0x5ac08a41c380e2 0x40c0bd817f0e3e 0x51c14687970852) (w 0x5ac3d5810282d7 0x5ae28687970006 0x2d820bfc1c31095 0x28a0ebc43d0d56)) (q (w 0x19140a140a38892 0xf2c22780df01b2 0x3663cb83cf070a 0x2b843a181c70115) (w 0x1cdc379870f14be 0x12d44ab87810a26 0x1c120a1c0030f1e 0x2d34111848503d6))) (q (q (w 0x71e33386e70406 0x171c3bf82770095 0x58c2c081c710ba 0x2ba42df85b70492) (w 0x11dc0a187950bce 0xc7c193878d096a 0x2a4158832904da 0x28e41d48033008a)) (q (w 0x1e6c32282ef062a 0x112422780a30f16 0x1e3c3c1844108a2 0xf3c1c289570f02) (w 0x3641a482d10b36 0x298a06cc7970006 0x11043c5414386be 0x3643cb804302c7)))))) (q (q (q (q (q (w 0x5ac2a2810281b3 0x41c3cd858d0bae 0x943cb80030f1e 0x40e3bf80d90f12) (w 0x19141a0834b0aa5 0x179c26484f9067e 0x943cb81030f2a 0x5fc012c0d90f12)) (q (w 0x1d2c05a81508207 0x75c109846d023e 0x1e6c05387950886 0x1dfc08a82550206) (w 0x1e04001878f0f1a 0x1e2c1e9879912ae 0x40e3cb802500e2 0xf4c0a8c4c90afd))) (q (q (w 0x1e5c01280710f16 0x12c458541038206 0x1cec36186f714fe 0x40c3ca8b2b0a26) (w 0x3643c480030f1e 0x94038878b0f32 0x1e2c222879b0f2e 0x40e3cb802500e2)) (q (w 0x40c2f085f108a5 0x1e2401280710f16 0x1e5c001878f01b2 0x1e2c083812c804b) (w 0x1ce441f89230802 0x42401287871656 0x3660a387810f2e 0x1e2c1af81cd06ad)))) (q (q (q (w 0x53c01f83d115be 0x1e4437988fb0d7e 0x24e42af89ab0f2e 0x1dfc070827b04ee) (w 0x40e3c485130b92 0x734100818f0a81 0x137c2a0410984a2 0x8140108293073a)) (q (w 0x2f408484790406 0x196c2ca87070c8e 0x199c359870f0212 0x9ec3bf81150206) (w 0x17244d585630ac2 0x1e5c28987911272 0x8601287870316 0x2b7c3c5835f035d))) (q (q (w 0x12640a7803f07a2 0x1e442af858b166e 0x12201fc7890a26 0x15bc1fd81650af6) (w 0xa5412485bd0b7e 0x9ec53581c909ca 0x60423c4049834a 0x165432380bd0412)) (q (w 0x53c081c5650ace 0x62c3c4847f0f22 0x4b608a80250f0e 0x1e5c1e881dd0f15) (w 0x334096414f8f12 0x45401f8049029e 0x1e243cb8513092e 0x22143a0861b0d0e))))) (q (q (q (q (w 0x1c5439d86f70e72 0x51c3c080210e7a 0x943c3818b0f32 0x31201fc47f01b2) (w 0x12601287870316 0x3164a3879d0931 0x186c3cb81030229 0x31439c88850e82)) (q (w 0x11fc010873b0dee 0x943c387910a26 0x1e1c0668114818b 0x312066c797004a) (w 0xfc13b80cd175e 0x1d0430d86870092 0x3640a387810042 0x2f4103403f88fe))) (q (q (w 0x15040c78191022a 0x1e5c289803f039a 0x1cf438a87410c36 0x1e1c0a387810042) (w 0x1dfc23f80d9004a 0xfe24b853b01ee 0x28a024c5e7067d 0x1e643b289090936)) (q (w 0x943c3818b0f12 0x1294021878a8147 0x10c33787888087 0x1e1c36187970092) (w 0x31601f8795004a 0x139412b81130aa5 0x4540cb89f11182 0x144428e878b0be2)))) (q (q (q (w 0x1dfc13c84c900e2 0x20b43cb85831126 0x1e24286818b0366 0x943c387830f22) (w 0x10c3cb40cd8522 0x1a04396873b019a 0x10e01f8795018a 0x1e5402180490f2d)) (q (w 0x2d8201fc4d9007e 0x219c22684470a0a 0x943cb80710a1a 0x1e6c425803f0f36) (w 0x14fa01fc153007e 0x474051404386aa 0x118c23081508093 0x3cc3c44071807e))) (q (q (w 0x1c422080030f1e 0x28e0d6861e80e3 0x70a038c0710f2d 0x316038878b0b36) (w 0x3140c584510f11 0x1e02066c0250f0e 0x255c3c780f70042 0x1b5c42e87970006)) (q (w 0x11fc062845f0a76 0x1e2c1af803f07e2 0x86066879b00e2 0x2f40a580490e85) (w 0x843ca8797021a 0x1c43c5803f07e2 0x3143cc80250f0e 0x22445e80b68043))))))) (q (q (q (q (q (q (w 0x1c741c5867f0c62 0x94c35881b908b2 0x1e0c3c889570f02 0x943c3874b017e) (w 0xfc1f880210f2e 0x1e5a010c0710f16 0x86010803f92da 0xf4406d80830f31)) (q (w 0x13443c680250f0e 0x1e04010853b0006 0x12601f879712ae 0x1e443cd80bd0059) (w 0x1e3401287870f06 0x11444ab87810042 0x1e5c01f80490f16 0x1261c582da805b))) (q (q (w 0x1bbc46480bd0de1 0xc3c784770912 0x943c380210f1a 0x12d4012802f12da) (w 0xc3c780210f1a 0xe2c40a40718f2e 0x1b6437a89eb0c5a 0x943c38783024a)) (q (w 0x843c684b508ee 0x1e3c3ca85e70b36 0x1241cd40838006 0x1bcc464888d017a) (w 0x20c27a86e70dde 0x1c401f8139026e 0x1e1c01787830f22 0x11dc01681c3004a)))) (q (q (q (w 0x1e3c010878d096a 0xfa024c7970006 0x1e3c0248699024a 0x70c3cb80030bce) (w 0x1e34012802f0f0e 0xb601687950042 0x843c684b502a5 0xb60168162807f)) (q (w 0xbe405783e516b1 0x1be459f839705fa 0x1b04362888503ee 0xb5c23b837b0316) (w 0xbc01f82d7076a 0x1e3c1bd87830f22 0x943c387970006 0x843c6802d0f12))) (q (q (w 0x9627f85588043 0xadc25a81bf0d71 0x2bac010402d92ba 0x1643f3402f8962) (w 0x3e201fc02100b6 0x2e5c0104049818e 0x20e09e802080e3 0x82057c4cb0041)) (q (w 0x275c3dd40b782b6 0x31622a87ba817f 0x1ef4066c2270041 0x36e01e80d481b3) (w 0x2d12079c57d0041 0x131401040f786c6 0x40e266802081f3 0x82089c15d0041))))) (q (q (q (q (w 0x28c4244115827e 0x1bcc42e8b2710aa 0xfd4388870f107e 0x11dc430853f080a) (w 0x144c1af858309ce 0x12dc40540a3896e 0x1d40ac8020824b 0x4b6267802080eb)) (q (w 0xadc1964139959e 0x4fe1848344827b 0x1c020a3c85b0315 0xc257414b89aa) (w 0x21e12a8086829f 0xa20a8c5831785 0x76c010402986ca 0x5660ef802082a7))) (q (q (w 0x820adc1e10041 0x74c010415d83aa 0x5960b9802082c7 0x8202dc05b0041) (w 0x5b4010405980b2 0x5560aa802082d7 0x820a0c1410041 0x59c010416d82de)) (q (w 0x860b8802082cf 0x1242087c255021d 0x2dc255416f822a 0x5ce12b839482e3) (w 0x2ee05d85b109ed 0x1a420bfc0af0aad 0x3bc01a801905ea 0x69405e829d040e)))) (q (q (q (w 0x99c48481930fb6 0x1a1c3bd88110492 0x35200cc61b0c72 0x25408080170002) (w 0x100c124864301fe 0x3a407780350ebe 0x631c80191726 0x60a00bc51d10d1)) (q (w 0x1afa00cc15302ba 0x8c2080c73f0df6 0x31c1d741818bb2 0x1fc4063c385058a) (w 0x12520c1c3091366 0xf320c8c4fb0586 0x17d42ae4193870a 0xf4c482415982b2))) (q (q (w 0x1f1c581804a832f 0x2c09788210f62 0x5c41f589310a22 0x65c0da82550f96) (w 0x4d40a08115103e 0x11ec24684910a0a 0x12c41858309027e 0xf4c21182c30326)) (q (w 0x56c233855c835b 0x19b431b871b0e92 0xdb43ed8255040e 0x207c0ac81af8152) (w 0x5142b68acd13ea 0x64427d8135022a 0x6b4092881906da 0xb0c18583090962)))))) (q (q (q (q (q (w 0x23ba0acc3d30846 0x207a0d6c7491732 0x4d408a89f5035e 0x51424a856d159a) (w 0xc2c18484fb015e 0x65c1e984230586 0x72411b8418835f 0xa6c14b80d3039a)) (q (w 0x1d7c4af80e901fa 0x20f431b86410cfe 0x199c33688b700d2 0x20441dc82070e92) (w 0x3f602f82d70fca 0x1d240d68a610bc9 0x3f405a875f00d2 0xb5c09a811504aa))) (q (q (w 0x45603887ca81fb 0x2ddc08d824715b9 0x5d404d87cb0242 0x1ac08a80cb0336) (w 0x9c1dc874900d2 0x26342ba8acd0152 0x1dec0ac80fd0926 0x1f6c3fc880b05ae)) (q (w 0xb0c0c981af1032 0xf4c40f81970846 0x29bc0838820804f 0x2064232832f004e) (w 0x64c3fc880b035e 0x9e1e984230586 0x5e411a83e700e1 0x7340e481070f96)))) (q (q (q (w 0x1a1c30d888b052e 0x1d7c12c88110e66 0x452035c81f0fb6 0xc8204dc81f164e) (w 0xd5432e853f0d36 0x26c456865909ae 0x11fc44581cd0392 0x1f6c3af87e51022)) (q (w 0x1454021409b903e 0x3bc05983168087 0x10c353865307ca 0x23cc4a2871512be) (w 0x19f43408683107a 0x1f94408847f0136 0x169c1fe875f05ae 0x1f6c3af825900d6))) (q (q (w 0x27c408a406b903e 0x209204dc58507a6 0xe0404d8727107a 0x26e1e981930ff2) (w 0xf94077801f062d 0x257c02186a70ca6 0x18e441e88f30e2a 0x1ccc393872d0e5e)) (q (w 0xd54190401f85ae 0xf9430786a70d26 0x442059c05500a6 0x169c24e824902ae) (w 0xbfc1aa841101fb 0x115c0d681230166 0x3ec3f288110726 0x104409180fc8167))))) (q (q (q (q (w 0x115c07b80430e92 0x3ec3f288110726 0x23cc4af80b28087 0x10c3878713107a) (w 0xe4c035809b003e 0xb5c3f2881108fe 0x207c3ed81930ff2 0x139428282a707a6)) (q (w 0x202c0ac8315004e 0xb0c1e981af1032 0x35a00fc1970846 0x4bc3a48821039e) (w 0x114023800b0116 0xc2c18481711262 0x5b404c881908f6 0xa9c0a0881f0f96))) (q (q (w 0x5bc24884e50a0a 0xc2404c81450646 0x4fc211819308f6 0xb0c1e9801f0616) (w 0x123a005c3d30eee 0x26d200fc47b0132 0x9e28289070106 0x10e21882c30761)) (q (w 0x16aa023ca011421 0x1ae04c847b0282 0x10602080451421 0x52a022c2770255) (w 0x1644f1408b863a 0x141c041848e8137 0x35e20d83068167 0x1c0a07bc1891675)))) (q (q (q (w 0x3a07ec13b0c8e 0x234047806900ee 0xdbc1b4800e80ef 0x1594502407780ee) (w 0x112427f800e811b 0x3f607e81ba8223 0x3a03dc07b001d 0x4562268181088e)) (q (w 0x44c02c80df009d 0x1341a7404f85d2 0x1dd2026c83d104a 0x15c58e4113849e) (w 0x16402d85da825f 0x50607a85da827f 0x1a402c805b0216 0x42e0ad8a650862))) (q (q (w 0x3c2ed80690135 0x26e08e80498092 0x26420a5c331001d 0x1ec047415784da) (w 0x3a03dc11d14ca 0x56c532807b06d6 0x1124227800e811f 0x3430c41598a0a)) (q (w 0x19e0f4806682db 0x266422880cd1041 0x50e28c814282df 0x202c401815902d9) (w 0x9d433f8513027a 0x19c30680d70a16 0x17f43f281310286 0x2f422b85c10522)))))))) (q (q (q (q (q (q (q (w 0x2234080413d81c2 0xd7c06b82d508ba 0x9e41af851306ae 0x16ec000870a8203) (w 0x40440580b707f6 0x17f4070813d04ee 0xa441f880cd0fca 0x4c41ff83f308ae)) (q (w 0x61af816f0b82 0x1bdc07782f3034d 0x1d0439d88ad0c72 0x298c45385c906a6) (w 0x19c095825109de 0x40668818827b 0x35c28982748003 0xc3db81310f86))) (q (q (w 0x50e0a180670f96 0x1f2c0acc0030f85 0x1edc05e81430202 0xffc1f9816f0262) (w 0x600087c90002 0x406226811110cd 0x22b2088c1310279 0x92412888b90296)) (q (w 0x275439082ac8287 0x52e1988353001e 0x5b6343861b05e9 0x1440b7c11d011d) (w 0x1c6c077874502eb 0x22dc34280888303 0x52c0c086310c6e 0x44413c84490286)))) (q (q (q (w 0x4c43e180bd0f9e 0x6940ae81010f6e 0x4b42f38a23019a 0x1f2c044c00d0006) (w 0xfc41f983ff0002 0x3bc0ba87488203 0x2bc5b741118e36 0x81c40182b1026a)) (q (w 0x22dc05e8b1b0dc2 0xbd431588ac8287 0x18e445b86850dc6 0x112408886310c6e) (w 0x2f43f2881104f2 0xa5c0a1867e8297 0x1b8c0e88a3e8287 0x19844ea845d00ae))) (q (q (w 0x944456852306a6 0x14ec0a580670286 0x15e05e87e51022 0x21740d181690671) (w 0x18bc0a9806f116e 0x384088886d0c62 0x2dc0528695017a 0x1a5427f800d01f2)) (q (w 0x202c07c80b7014a 0x69448480bd027a 0x454410805704f6 0x22440887e50202) (w 0xfc41f983ff0002 0x298a000c449001a 0x27aa033c3530a3a 0x1b8c37e8741134a))))) (q (q (q (q (w 0xffc1f980568113 0x343e581151042 0x26d42b680b280af 0x242440184f90b7a) (w 0x19ec1674101801a 0x54c280863100de 0x112443681110d2a 0x2f405b80a501c2)) (q (w 0xadc48487cb001a 0x69408084b51016 0x41f884b100ae 0x11444104057801a) (w 0x3841fd854480df 0x17f422487cb0d2a 0x1ec422b82910b82 0x6dc25584a905ca))) (q (q (w 0x1bc2e085fd08de 0x12c422b829107e2 0x4092880908f6 0x15e00680571032) (w 0x11bc013868f0bf9 0x3a013c00d08f6 0x15542b6852d0646 0x27e4224813d8aba)) (q (w 0x1f0c25a87c109f2 0x179c511815d0006 0x50e00684b1019a 0x1f240a5c4b70f85) (w 0x15c0a180cd0006 0x1a3a000c3f10002 0x5c19040578f56 0x614436401785aa)))) (q (q (q (w 0x204414b8b3101c2 0x2cc40094143801a 0x2dc0a1825115fa 0x5c40580f90027) (w 0x1b6c34386f311e6 0x117432b86e30dae 0xd4c36786d30ce2 0x1f944088195082a)) (q (w 0x94412584e8802f 0x223414b829913e6 0x233c3a0873f0d0e 0x56c227809a8287) (w 0xd843f0409b8bc6 0x26c0b4c7491732 0x1c8a0bac7f107b6 0x5d400b8189862a))) (q (q (w 0x208407d859b0f96 0xfc400087f100ae 0x22a457e8366802f 0x19c28e827b1662) (w 0x2174371861b0d0e 0x19e1a9845d0dae 0x1a1c03380131015 0x19c422e86510dc6)) (q (w 0x1f2c1a986cd0da6 0x1f944088195082a 0x51418487228027 0x50c13b89a90aea) (w 0x40427c81a502aa 0x14ec40884b51006 0xf6c25880571042 0xbc2b684da80cf)))))) (q (q (q (q (q (w 0x178c43685db02f6 0x1a5427f81830f42 0x19c40580b7014a 0x62400983db0f96) (w 0x15c41080170962 0x1fc407d859b07e2 0x142a009c00d0002 0x105404486710d0e)) (q (w 0x3ec4058189032a 0x5a200bc7e51022 0xfc40c185db009e 0x1f2c2f187230fe2) (w 0x43f8859b002e 0x5e03780131032 0xac44c8804f0e2d 0x23cc285866503da))) (q (q (w 0x1b8c36d880b0d0e 0x162422e81691592 0xecc1af8017060a 0x43f8881107e2) (w 0x5e03780131032 0xba438b83c10755 0x11ec01381b70956 0x5c2588809024a)) (q (w 0x1fc41c280131032 0x422b829107e2 0x3344a487ba8027 0x4c00085e7025a) (w 0x9e06687ba802f 0x1f22000c0010026 0x23cc35b402f819a 0x11741e586db05a2)))) (q (q (q (w 0x1c158835f01be 0x1172033c3cf070a 0x284202ec35f00ba 0x117416886e30062) (w 0xba018c35f00ba 0x41e7802b00ce 0x61f88013002e 0x4066814b005d)) (q (w 0x60098003002e 0xfec0aa816b15b1 0x11f4251812b04ee 0x66430340139042) (w 0x5140bf856d0a72 0x16403a4017815e 0xa4400b80128057 0x26a2009c75f04a6))) (q (q (w 0x4c00bc0b7008a 0x19401585db03ea 0x5a427f837102b6 0x112422783c10786) (w 0x208405a87cb0e46 0x4e3af825300ae 0x9dc2ed81f51351 0x5a4095837100ca)) (q (w 0x11c39180b709fe 0x1e14054819f0f96 0x94c00989a30756 0x1d7c02b8821070a) (w 0xf9406b89608027 0xae35381eb03d2 0xfdc310809500c1 0x190c0b6850b01d2))))) (q (q (q (q (w 0x14c02a86870c72 0x2f3c22e89d50dc6 0x20441af8253016a 0x4c40c806f0fca) (w 0x26a2009c7f10ebe 0x9dc05b81710aea 0x12c425a812b1016 0x2ddc0b389a8808b)) (q (w 0x6440a280830aea 0x113c27f80451006 0x12c439183c10892 0x94c05a87cb001a) (w 0x1163af80571042 0x94c3e580171405 0x32c0cf809d070a 0x268c1d587850152))) (q (q (w 0x1d7c02b8821008a 0x2dc0604017870a 0x17f43e5878516ee 0x1ac23d80b308a2) (w 0x115c14881251012 0x5c00688190962 0x100c20387f10026 0x4e00083f10ebe)) (q (w 0x4c00080cd0189 0x66c0cf8046802f 0xe141e789cf1346 0x40098003002e) (w 0x2a40ab400187e2 0xd8425a89d51006 0x26c3a48b9902d2 0x1f2c405844f0892)))) (q (q (q (w 0x275405489908027 0xd4418f83711732 0x54c39185030aba 0x1f2c05b80e110da) (w 0x17e4006801301f2 0xa441f8806f0b82 0x1fc4204875f08ae 0x4e000881f0802)) (q (w 0x31c3a4804f0bb5 0x5e2f187230052 0x1f2c00b8ac91015 0xd7c22888210b06) (w 0x4c40c87f104aa 0x207c20084090ebe 0x2072009c00107e2 0x4143a380e70062))) (q (q (w 0xd242588165019a 0x9b4508894904e6 0x113c22480df0bf6 0x115c38b804108a2) (w 0xe144d182910006 0x2a400382b1079e 0x29c3ac4017939e 0x113c224876104da)) (q (w 0x5c3ad875d08a2 0x102412a80070006 0x12dc018401787e2 0x2a400b880d1036) (w 0x1c1e789cf0562 0x2fa00bc00307e2 0x4c00b8029819a 0x274418140178002))))))) (q (q (q (q (q (q (w 0x5c0008029025a 0x4cc3e040298026 0x176c13681810066 0x1d3c061844f0892) (w 0x2a4095827b0262 0x273c4d180cd0f6e 0x9541c28007079e 0x1c2008026800f)) (q (w 0x5c00983f10052 0x400986690812 0x4b452280108003 0x4e0008010800f) (w 0xa5a00bc2b901f9 0x110400940298a86 0x422087fc8027 0x18c2ed40018026))) (q (q (w 0x4fc091834300ee 0x244034800e8027 0x4fc0918b9d0026 0x4e05b821c801f) (w 0x15aa018c3610141 0x13e409e40418002 0x1dda022c58f13f2 0x176a000c0410002)) (q (w 0x21dc58c404180d6 0x2e642ad404786a6 0xd8435a404f8e92 0x130202bc7491732) (w 0x3bc0d48237012a 0x57c07f829b075a 0x18612980b5052e 0x1240b189090dc9)))) (q (q (q (w 0x4742198449089e 0x2b4440f4049801a 0x17f427b80930092 0x1f9440885c10a16) (w 0x1b6441f86e30d0e 0x1f6c3fe88191282 0xd402a806f0002 0x1d7c02b83ad01de)) (q (w 0x18e430d864300c2 0xd7c4a086e30d0e 0x1f943fe87db1032 0x492024c0011022) (w 0x2a2c2f188030082 0x14c076803d000a 0x142c03740058066 0x2e4056800509ee))) (q (q (w 0x1843af87cb0092 0x1a1c31c861b0c86 0x20641af89410dc6 0x20443f287fd0fb6) (w 0x15a419240058002 0x25740778035012e 0x2f4463829d0732 0x186c44280050fe2)) (q (w 0x250437186d90c72 0x1f6c40c800106be 0x21ba002c9050ffa 0x15406a81eb012a) (w 0x23b407480ef006a 0xecc019c0b504a6 0xf63ed87e50002 0x1d7a020c00108b5))))) (q (q (q (q (w 0xf63fe8905007a 0x271a024c4490135 0x18e40f806184aa 0x196000804900ad) (w 0x23cc52780db05f5 0xd8437186db0c72 0x1243a48b991526 0x26843e587e50766)) (q (w 0x2e405680630866 0x1f6c00080650152 0x1ab2024c7cb0ffa 0x29dc14d811309d6) (w 0x1b8c36c8687107e 0x95440880010082 0x1f2c4108115103e 0x1ff43ed8049001a))) (q (q (w 0x1b5415886888083 0x26cc34a805100d2 0x112408e844f011e 0x2f45808057103e) (w 0x1f6c00080410fe2 0x2414002803d0ffa 0xf60068908800b 0x288a020c00d10d9)) (q (w 0x3400c4049801a 0x162208004801b 0x234a00cc66b0fe1 0x1bb436c8359166a) (w 0x1ae444288c70ba6 0x257415b84b5026e 0x2864297402d805a 0x221442e81310732)))) (q (q (q (w 0x1b8c36c86d70c72 0xd7c463845f0566 0x141e7802680af 0xbc05e805680c7) (w 0x15e002800100c6 0x1402b83d10021 0xe64046814880af 0x18e444286f30566)) (q (w 0x1b8c36c86d7118e 0x1fd44a080bd06be 0x203c3ff8817103a 0xf3c001800100ae) (w 0x1202bc00507a2 0x4ec10440638ad6 0x2ec07b85690c92 0x22140dc87150732))) (q (q (w 0x1b7402982f70c36 0xadc15c86e30db2 0x231c4a086b50542 0x114402b406586be) (w 0x1f3c05187c080af 0x1a64b8800480cf 0x1be00180cd0f85 0xb4404f88830d6d)) (q (w 0x33c4798a11146a 0xd7c4a083ad0db6 0x2c43dd4075870a 0x12dc03a40778e9e) (w 0x1d60028001004e 0x2a405a80cd00ed 0x1402b806f00ea 0x1d405e806480eb)))))) (q (q (q (q (q (w 0x196002802f0002 0x1f3203ac1030afd 0x4c434f80cd00ce 0x8c3ee406786be) (w 0xbc0338823100e 0x1bc03285fb00ea 0x115c02b80050002 0x4202bc45100d2)) (q (w 0x15e00280570882 0x1964118b010fe9 0x19e3e780610f99 0xf3c09c80cd0f7e) (w 0x18c40c04069894a 0xcc0dc874f0892 0x9243db87bb017a 0xecc034810d019a))) (q (q (w 0x19a458080268067 0x129400880690066 0x4e40668066804f 0x2f40164033879e) (w 0x14ec3e087bb00de 0xcc06687b70b36 0x1843f94067804e 0x20143f4802c80c3)) (q (w 0x1bc0308b01017a 0xcc03380650a76 0x140008007004e 0x6228806300ae) (w 0x1623983230819 0x1a5406180f514b9 0x41c3fc4007801e 0x207c039800f9016)))) (q (q (q (w 0x9e41080010ff2 0x95405a802b07cd 0xb6083880a8057 0x142a007c001001d) (w 0x1834208802b1122 0xd7c43f850a8057 0x1ff2015c60d0056 0xce18a8405081a)) (q (w 0x14173800b0d29 0x1ac04c894b0fce 0x12b2002c0b708f6 0x1444221800702ca) (w 0xed4449874905a2 0x1a1c41e885d0bca 0x200c3b987330e4e 0x17dc40c80b7000a))) (q (q (w 0x178c08f82910b36 0x1ff43af88210f96 0xf6c1fa83fd07ba 0x1f943f880330056) (w 0x1fe412a83f11022 0x1ddc013800f0002 0x1032002c8191042 0x1ff43af87490012)) (q (w 0x2c040a383d7179e 0x160c0028393017a 0x954148859b0bee 0x9c00087f91042) (w 0x72002c8190eee 0xeec1da80390ad2 0x1f941698355067a 0x25644c280010ff2))))) (q (q (q (q (w 0x1cec39e883f0d86 0x14643e388930e72 0x9c12a8583000a 0x1641088190eee) (w 0x208440f80730059 0x1e00087f91032 0x2c05c8b4d1005 0x11cc50d860d09a6)) (q (w 0x2e74122831504f2 0x10f4221840d105a 0xa442fb88110fca 0x217441e861b0b36) (w 0x484393833b0032 0x1cc444689410ffa 0x1ccc34385e50e92 0x1fe412a88191246))) (q (q (w 0x4a004c8210002 0x11cc005814f0aea 0xb441a6840d048a 0x144407880cf04ee) (w 0xdc5ce882d076a 0xf6c1c08acb07be 0x25043fe81210012 0xa442fb85830032)) (q (w 0x1c9c42e883d0b36 0x17943a48731111a 0x1ccc3e588190d0e 0x1fe441082551246) (w 0x42456f40098002 0x26ac170898b0ace 0x49440585130502 0x186c40c88110012)))) (q (q (q (w 0x54439787150de6 0x1ccc343872710ba 0x1c12a80051246 0x43fc87771042) (w 0xc1c1ad814c800b 0x932003c0dd055e 0x7340f3817909da 0x29dc14d8a750352)) (q (w 0x344343861b107e 0x1c37186d9019e 0xfd405b80dd08ba 0x1fe42e088110fca) (w 0x206408b835f0002 0x139400f400984aa 0x197c4948803026a 0x20641af80090046))) (q (q (w 0x207c12a87cb000a 0x1ddc00087f900e6 0xec36b40099016 0x2c9427b83130c9e) (w 0x34c06881bd00aa 0xb5c1af80b50ae2 0x1b5c18d804c8017 0x1f94005845d00ba)) (q (w 0x125c09283931022 0x43fc82d706be 0xdd42b288248017 0x250447b86d7107a) (w 0x125c09287e50016 0x1fe440c82d706be 0x43c074400b8002 0xb04183805306b6))))))))) (q (q (q (q (q (q (w 0x3e16b817d055e 0x1b8c07285671461 0x3c22e88f909c2 0xb5c0058255022e) (w 0x1fe440887e506be 0x125c40c81250002 0x1fc4580818a8017 0x43fc80090016)) (q (w 0x111400240098eee 0x2092002c0090ffa 0x18bc45b883d10ca 0x2cc457f40098c62) (w 0x1b437186d702da 0x2407783f707ca 0x15c406880d3016a 0x20843d58bb08013))) (q (q (w 0x20443f281ef0012 0x43fc8777000a 0x207c0e081608017 0x291a005c0b50016) (w 0x7141758021169e 0x176c144815500fa 0x2bc36f8101171e 0x7bc21985d508fe)) (q (w 0x29941788118801f 0xd4401f807b0122 0x11dc02784e1023a 0x1f940078803096a) (w 0x7bc2ea87f905ae 0xa14553400f8f96 0x574006803d0b22 0x3640f87cb001e)))) (q (q (q (w 0xd6c02a810f0c09 0x10141838007164a 0x160c4e3804701ba 0x43c088400f84aa) (w 0x143fc88110fca 0x1ddc005875f0002 0x660218bb08027 0x12d4027803f02dd)) (q (w 0x4c05480191006 0x208422587cb0bc6 0x2c043f8817d001e 0x1f94005875f001a) (w 0x1ff41ec80051022 0x1fe440582d70eee 0x614119400b8002 0x3ac06786d70082))) (q (q (w 0x38c20280b7000e 0x5413d82790f96 0x3e440887e5138e 0x1cc40f8255000a) (w 0x363bb80010ff2 0x29f4423804b1265 0x14943e580b7051a 0x1407c800d1042)) (q (w 0x2e3fe800b0002 0x22dc41e88650769 0x1032006c6310c5e 0x56c4888539004a) (w 0x14409083730886 0x340d080ef0e92 0x1ddc3af80b5088a 0xb5c002800b0bda))))) (q (q (q (q (w 0x1fe440f80731016 0x1be439540138002 0x200c3d5893d1042 0x156405785810a22) (w 0x13fc4cf836d13ea 0x4c024815d081a 0x2c2f681ef084a 0x207c039880b000a)) (q (w 0x3ba009c0010ff2 0x1fe43af80b5001a 0x1c32006c7770002 0xb4c0208821030a) (w 0x3407c80b7088a 0xf9c41285631016 0x22dc41e885d10ca 0x1f2c06786310c5e))) (q (q (w 0x1d7c05a814d01de 0x4002853b0ff2 0x1ddc00982550016 0xbd43bc808a801b) (w 0x22dc30980870d0a 0x95407786310c6e 0x21419a81b0802b 0x217431488930102)) (q (w 0x5cc0e5867d0d06 0xa413c827b0cb2 0x42c20640198b06 0x67402f80190e92) (w 0x188c2138659030a 0x2b432687f109ee 0x5405480bd0172 0x374014827b04f2)))) (q (q (q (w 0x1429d88110fca 0x47c12a859b0522 0x4c2c1800b001a 0x3600087f90eee) (w 0x2c6c103818f002d 0x22dc41f80870dc2 0x3415f401584aa 0x14440bf400d8016)) (q (w 0x13c444984e51006 0x5b439987410b42 0x2ac01484f71662 0x20443f2875f016a) (w 0xdcc02a805304aa 0x145cc815b0016 0x160c00087f9001a 0x5ba009c0130eee))) (q (q (w 0x2e640288013087a 0xafc002800b001a 0x6ac48b40058016 0x24dc002400b8812) (w 0x12006c005019a 0x6c287401382b2 0x209432585170706 0x1b6c41e803b11e6)) (q (w 0x23e422e80350dae 0xbb41af84b705ae 0x406c8004802f 0x6e03780048033) (w 0x6400d89e7002d 0x12008c0050022 0x12008c011005e 0x6403781070606)))))) (q (q (q (q (w 0xbc0088445000a 0xbd40974011800a 0x18bc333829901de 0x50200bcaff0cfa) (w 0x99408d805b00b2 0x47403c801704ee 0xc424180cf0e8a 0x170429d80010d76)) (q (w 0x1f0c004874f05ae 0x1f143df80050006 0x69400687b70032 0xa6a000c01102ba) (w 0x25cc33e86e7030e 0x27e200bc477096a 0x2cc400b87c1008a 0x192c5b3812700fe))) (q (q (w 0x2e4056864d09ee 0x1240d2815d0002 0x374004874f0866 0x1f0c3db8011025a) (w 0x1400687c50006 0x632000c0190f7e 0x1f3400087cf0f56 0x3a000c7bb0022)) (q (w 0x1f0c00c87b701c6 0x95400287c50006 0x43c0c04009801a 0x4a200bc7c50f6e) (w 0x2e41ad80e50d26 0x1d3c003844b002e 0x32406e800b080a 0x243e782d702fa)))) (q (q (q (w 0x1f0c3e2800104aa 0x1edc00680110f7e 0x600280030032 0x44002812d14fd) (w 0x1406680010f76 0x3445f818a8003 0x204c0bb40078032 0x18c4360873901de)) (q (w 0x160c05e837b002a 0x62c33583f90816 0x1400187c30f8a 0x3400c80110a76) (w 0x1a001c0010f6e 0xc00087cf088a 0x3a000c005019a 0x1f143df82d702fa))) (q (w 0x179c2f887cd0f6e 0x1400c80110002 0x177c3e78013001a 0x33400880050002) (w 0xe0388001800a 0xc3e5800101e5 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h111 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601279 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1310 u28 28) u58 58),Z2341,Z3318⟩,⟨(R Z374 u16 16),Z1586,Z2554,Z3616⟩,⟨(R Z697 u16 16),(R (R u36 Z1844 36) u44 44),Z2794,Z3810⟩,⟨(R u85 Z1068 85),(R u57 Z2076 57),Z3105,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1424 92),Z2365,Z3378⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1666 1) 37),Z2630,Z3660⟩,⟨(R u79 Z812 79),(R u101 Z1933 101),Z2826,Z3861⟩,⟨(R u85 Z1112 85),Z2145,(R (R Z3180 u58 58) u64 64),Z4037⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1488 85),(R u111 (R u79 Z2415 79) 111),Z3456⟩,⟨Z479,Z1737,Z2677,Z3718⟩,⟨Z925,(R u111 (R u101 Z1986 101) 111),(R Z2881 u64 64),Z3886⟩,⟨(R u85 Z1170 85),(R u111 Z2201 111),Z3211,(R Z4057 u27 27)⟩⟩,⟨⟨(R Z270 u5 5),Z1533,(R u111 Z2462 111),Z3546⟩,⟨(R u79 Z557 79),Z1785,(R u101 (R u85 Z2745 85) 101),Z3763⟩,⟨Z982,(R u36 Z2029 36),(R u57 Z2924 57),Z3960⟩,⟨Z1227,(R u111 (R u101 Z2304 101) 111),Z3296,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1316 92),Z2345,Z3322⟩,⟨Z401,(R u79 Z1596 79),(R Z2565 u58 58),Z3620⟩,⟨Z718,(R u101 Z1889 101),Z2798,Z3820⟩,⟨(R u21 Z1078 21),(R u121 Z2100 121),(R u57 Z3117 57),(R Z4024 u20 20)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1433 92),Z2369,Z3395⟩,⟨Z459,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),Z2839,Z3874⟩,⟨(R u21 Z1131 21),(R Z2164 u122 122),Z3186,Z4042⟩⟩,⟨⟨(R u65 Z128 65),Z1500,(R u111 (R u79 Z2421 79) 111),Z3495⟩,⟨Z504,Z1758,Z2684,Z3724⟩,⟨Z931,(R u101 Z1997 101),Z2886,(R Z3915 u60 60)⟩,⟨Z1191,Z2211,(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4061 u27 27)⟩⟩,⟨⟨Z288,Z1544,(R u111 Z2468 111),Z3564⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1811,Z2765,Z3776⟩,⟨(R u92 Z1020 92),Z2046,(R u57 Z2928 57),(R Z3985 u27 27)⟩,⟨(R u57 Z1242 57),(R u111 (R u101 Z2316 101) 111),Z3302,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4156 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1328 92),Z2351,Z3328⟩,⟨Z405,Z1606,(R Z2591 u122 122),Z3639⟩,⟨Z723,(R u101 Z1898 101),Z2806,Z3827⟩,⟨(R u21 Z1085 21),Z2112,(R u121 Z3138 121),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R Z1443 u76 76) 92),Z2373,Z3433⟩,⟨Z469,Z1712,Z2647,Z3684⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,Z2850,Z3878⟩,⟨(R u21 Z1143 21),(R Z2169 u122 122),Z3194,Z4048⟩⟩,⟨⟨Z141,Z1511,(R u111 (R u79 Z2427 79) 111),Z3517⟩,⟨(R u12 Z516 12),Z1765,(R Z2696 u100 100),Z3747⟩,⟨(R (R Z957 u20 20) u27 27),Z2011,Z2898,Z3946⟩,⟨(R Z1205 u20 20),Z2255,(R u111 Z3251 111),Z4068⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1548,Z2474,Z3606⟩,⟨Z618,(R u36 Z1822 36),Z2771,Z3783⟩,⟨(R u92 Z1029 92),Z2053,(R u121 Z2941 121),Z3996⟩,⟨(R u121 Z1271 121),Z2329,Z3307,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4162 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1372 92),Z2358,Z3337⟩,⟨(R u65 Z434 65),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2615 u59 59),Z3653⟩,⟨(R u111 (R u79 Z766 79) 111),(R u37 Z1907 37),Z2814,Z3832⟩,⟨(R u85 Z1107 85),(R (R Z2140 u44 44) u58 58),Z3155,(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1475 85),Z2380,Z3439⟩,⟨(R u12 Z473 12),(R u36 Z1727 36),(R u36 Z2659 36),Z3712⟩,⟨Z903,(R u37 Z1971 37),Z2858,Z3882⟩,⟨(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),(R Z3206 u122 122),(R Z4052 u27 27)⟩⟩,⟨⟨Z173,Z1516,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3524⟩,⟨(R u79 Z551 79),(R u36 Z1774 36),(R u37 (R u21 Z2719 21) 37),Z3759⟩,⟨Z970,(R u36 Z2022 36),Z2909,Z3953⟩,⟨Z1220,(R (R Z2274 u76 76) u100 100),Z3292,Z4075⟩⟩,⟨⟨(R u79 Z334 79),Z1557,Z2511,Z3612⟩,⟨(R u79 Z648 79),(R (R u36 Z1839 36) u44 44),Z2790,Z3789⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4011 u60 60)⟩,⟨Z1282,Z2335,Z3313,(R Z4130 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4145 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1311 u28 28) u58 58),Z2342,Z3319⟩,⟨(R Z378 u16 16),Z1588,Z2560,Z3617⟩,⟨Z703,(R u37 Z1873 37),Z2795,Z3813⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),(R u57 Z3106 57),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4167,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1425 92),Z2366,Z3384⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1672 1) 37),Z2636,Z3661⟩,⟨Z818,(R u101 Z1934 101),Z2829,Z3866⟩,⟨Z1128,Z2152,(R (R Z3181 u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1490 85),(R u111 (R u79 Z2417 79) 111),Z3458⟩,⟨Z492,Z1755,Z2678,Z3719⟩,⟨Z927,(R u101 Z1988 101),(R Z2883 u64 64),(R Z3900 u20 20)⟩,⟨(R u85 Z1171 85),(R u111 Z2203 111),(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4058 u27 27)⟩⟩,⟨⟨Z284,Z1536,(R u111 Z2464 111),Z3547⟩,⟨Z558,Z1791,(R u101 (R u85 Z2746 85) 101),Z3764⟩,⟨Z983,(R u36 Z2030 36),(R u57 Z2925 57),(R Z3981 u20 20)⟩,⟨Z1229,(R u101 Z2307 101),Z3297,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4151 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1317 92),Z2346,Z3323⟩,⟨Z402,Z1597,(R Z2567 u58 58),Z3632⟩,⟨Z719,(R u101 Z1891 101),Z2799,Z3823⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),(R u57 Z3118 57),(R Z4025 u20 20)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1435 92),Z2370,Z3424⟩,⟨(R u12 Z460 12),(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),Z2841,Z3875⟩,⟨(R u21 Z1133 21),(R Z2166 u122 122),Z3187,Z4045⟩⟩,⟨⟨(R u65 Z129 65),Z1501,(R u111 (R u79 Z2424 79) 111),Z3500⟩,⟨(R Z506 u76 76),(R Z1760 u100 100),Z2686,Z3733⟩,⟨Z932,(R u111 (R u101 Z1998 101) 111),Z2887,(R Z3943 u20 20)⟩,⟨Z1196,(R Z2220 u123 123),Z3239,(R (R Z4062 u27 27) u60 60)⟩⟩,⟨⟨Z289,Z1545,(R u111 Z2469 111),Z3566⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1812 u100 100),Z2767,Z3778⟩,⟨(R u92 Z1023 92),Z2047,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3986 u27 27)⟩,⟨(R u57 Z1245 57),(R u111 (R u101 Z2317 101) 111),Z3303,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4157 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1339 u122 122),Z2353,Z3331⟩,⟨Z406,Z1608,(R Z2592 u122 122),Z3641⟩,⟨(R u111 (R u79 Z757 79) 111),(R u101 (R Z1904 u69 69) 101),Z2811,Z3828⟩,⟨(R u85 Z1103 85),Z2117,(R u121 Z3143 121),(R Z4029 u20 20)⟩⟩,⟨⟨Z88,(R u92 (R Z1446 u76 76) 92),Z2374,Z3434⟩,⟨(R u12 Z470 12),(R u36 Z1723 36),Z2648,Z3707⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),Z2851,Z3879⟩,⟨(R u21 Z1144 21),Z2170,Z3198,Z4049⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1512,(R u111 (R u79 Z2428 79) 111),Z3519⟩,⟨(R u12 Z521 12),(R u36 Z1770 36),(R Z2699 u100 100),Z3749⟩,⟨(R (R Z960 u20 20) u27 27),(R u36 Z2016 36),Z2906,Z3950⟩,⟨Z1214,Z2261,Z3252,Z4069⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1549,Z2487,Z3608⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1825 36),Z2776,Z3784⟩,⟨(R u92 Z1033 92),Z2057,(R u121 Z2942 121),Z3998⟩,⟨(R u121 Z1274 121),Z2330,Z3308,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4163,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1375 92),Z2359,Z3339⟩,⟨(R u65 Z437 65),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2616 u59 59),Z3654⟩,⟨(R u79 Z771 79),(R u37 Z1910 37),Z2815,Z3833⟩,⟨(R u85 Z1108 85),(R (R Z2141 u44 44) u58 58),Z3158,(R Z4033 u20 20)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1478 85),(R u111 Z2409 111),Z3446⟩,⟨(R u12 Z474 12),(R u36 Z1728 36),(R (R Z2669 u20 20) u60 60),Z3713⟩,⟨(R Z906 u20 20),(R u37 Z1974 37),Z2859,Z3883⟩,⟨(R u85 Z1166 85),(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3207 u122 122),(R Z4054 u27 27)⟩⟩,⟨⟨Z179,Z1518,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3525⟩,⟨Z554,(R u36 Z1775 36),(R u37 (R u21 Z2720 21) 37),Z3760⟩,⟨Z971,(R u36 Z2023 36),Z2910,Z3954⟩,⟨Z1221,Z2276,Z3293,(R Z4076 u60 60)⟩⟩,⟨⟨(R u79 Z335 79),Z1562,(R u121 Z2516 121),Z3613⟩,⟨Z671,(R (R u36 Z1840 36) u44 44),Z2791,Z3791⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R u92 Z3097 92),(R Z4012 u60 60)⟩,⟨Z1288,Z2336,Z3314,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1312 u28 28) u58 58),Z2343,Z3320⟩,⟨(R Z379 u16 16),(R u79 Z1591 79),(R Z2562 u58 58),Z3618⟩,⟨Z708,(R u37 Z1879 37),Z2796,Z3816⟩,⟨Z1076,(R u121 Z2093 121),(R u57 Z3111 57),(R Z4021 u20 20)⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1427 92),Z2367,Z3385⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1677 1) 37),Z2639,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),Z2837,Z3868⟩,⟨Z1129,Z2154,(R Z3183 u58 58),Z4040⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1493 85),(R u111 (R u79 Z2418 79) 111),Z3488⟩,⟨Z495,Z1756,Z2680,Z3721⟩,⟨Z929,(R u111 (R u101 Z1995 101) 111),(R Z2884 u64 64),(R Z3902 u27 27)⟩,⟨Z1180,Z2205,(R (R Z3233 u59 59) u64 64),(R Z4059 u27 27)⟩⟩,⟨⟨Z286,Z1541,(R u111 Z2466 111),Z3560⟩,⟨(R u12 Z567 12),Z1808,Z2753,Z3774⟩,⟨Z985,Z2031,(R u57 Z2926 57),(R Z3982 u20 20)⟩,⟨Z1230,(R u101 Z2310 101),Z3298,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1325 92),Z2347,Z3325⟩,⟨Z403,(R u79 Z1598 79),(R Z2588 u122 122),Z3635⟩,⟨Z720,(R u101 Z1892 101),Z2802,Z3825⟩,⟨(R u21 Z1082 21),(R u121 Z2106 121),(R u121 Z3132 121),(R Z4026 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1438 92),Z2371,Z3427⟩,⟨(R u12 Z462 12),(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),Z2842,Z3876⟩,⟨(R u21 Z1140 21),(R Z2167 u122 122),Z3188,Z4046⟩⟩,⟨⟨(R u65 Z130 65),Z1504,(R u111 Z2425 111),Z3501⟩,⟨(R Z509 u76 76),(R Z1761 u100 100),Z2688,Z3742⟩,⟨Z934,(R u111 (R u101 Z1999 101) 111),Z2889,Z3944⟩,⟨Z1197,Z2250,(R u111 Z3240 111),(R Z4063 u27 27)⟩⟩,⟨⟨Z290,Z1546,(R u111 Z2470 111),Z3569⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1813 u100 100),Z2768,Z3780⟩,⟨(R u92 Z1024 92),Z2051,(R u121 Z2939 121),Z3989⟩,⟨(R Z1256 u27 27),(R u101 Z2320 101),Z3304,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1369 92),Z2354,Z3333⟩,⟨(R u1 Z417 1),(R (R Z1628 u28 28) u64 64),(R Z2593 u122 122),Z3649⟩,⟨(R u111 (R u79 Z759 79) 111),Z1905,Z2812,Z3829⟩,⟨(R u85 Z1104 85),Z2135,(R u121 Z3144 121),(R Z4030 u20 20)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1458 21),Z2375,Z3436⟩,⟨(R u12 Z471 12),(R u36 Z1724 36),(R u36 Z2650 36),Z3708⟩,⟨Z883,(R u37 Z1961 37),Z2855,Z3880⟩,⟨Z1154,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3199,(R Z4050 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1513,(R u111 Z2429 111),Z3521⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),Z3756⟩,⟨Z967,(R u36 Z2017 36),Z2907,Z3951⟩,⟨Z1215,(R (R Z2271 u76 76) u100 100),(R Z3259 u123 123),Z4071⟩⟩,⟨⟨(R u79 Z331 79),Z1552,Z2488,Z3609⟩,⟨(R u79 Z645 79),(R u36 Z1831 36),Z2777,Z3786⟩,⟨Z1038,(R Z2058 u100 100),(R u121 Z2943 121),Z4008⟩,⟨(R u121 Z1277 121),Z2332,Z3310,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4164,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1393 u123 123),Z2361,Z3341⟩,⟨(R u65 Z440 65),(R u92 Z1644 92),(R Z2618 u59 59),Z3656⟩,⟨(R u79 Z805 79),(R u37 Z1913 37),Z2823,Z3835⟩,⟨(R u85 Z1109 85),(R Z2142 u58 58),Z3178,(R Z4034 u27 27)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1481 85),(R u111 (R u79 Z2412 79) 111),Z3452⟩,⟨(R u12 Z475 12),Z1729,Z2674,Z3715⟩,⟨Z922,(R Z1983 u47 47),Z2869,Z3884⟩,⟨(R u85 Z1167 85),(R u111 Z2197 111),(R Z3209 u122 122),(R Z4055 u27 27)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1519,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3543⟩,⟨(R u79 Z555 79),Z1782,(R u101 (R u85 Z2736 85) 101),Z3761⟩,⟨Z972,Z2025,Z2911,Z3957⟩,⟨Z1224,(R u37 Z2281 37),Z3294,Z4078⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1579 u15 15) u27 27),Z2537,Z3614⟩,⟨(R Z692 u16 16),(R (R u36 Z1842 36) u44 44),Z2792,Z3792⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),(R u92 Z3098 92),(R Z4017 u20 20)⟩,⟨Z1293,Z2339,Z3315,(R Z4138 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1314 u28 28) u58 58),Z2344,Z3321⟩,⟨Z400,Z1592,(R Z2563 u58 58),Z3619⟩,⟨Z709,(R u37 (R Z1888 u5 5) 37),Z2797,Z3817⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),(R u57 Z3112 57),(R Z4023 u20 20)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1429 92),Z2368,Z3388⟩,⟨Z455,(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),Z2838,Z3873⟩,⟨(R u21 Z1130 21),Z2158,(R (R Z3184 u58 58) u64 64),Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1496,(R u111 Z2420 111),Z3491⟩,⟨Z503,Z1757,Z2682,Z3722⟩,⟨Z930,(R u101 Z1996 101),(R Z2885 u64 64),Z3914⟩,⟨Z1182,(R u111 Z2207 111),(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4060 u27 27)⟩⟩,⟨⟨Z287,Z1542,(R u111 Z2467 111),Z3563⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1810,Z2764,Z3775⟩,⟨(R u92 Z1017 92),Z2045,(R u57 Z2927 57),Z3984⟩,⟨Z1235,(R u111 (R u101 Z2313 101) 111),Z3301,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1326 92),Z2348,Z3327⟩,⟨Z404,(R u79 Z1599 79),(R Z2589 u122 122),Z3637⟩,⟨Z722,(R u101 Z1895 101),Z2803,Z3826⟩,⟨(R u21 Z1083 21),(R u121 Z2109 121),(R u121 Z3137 121),(R Z4027 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R Z1441 u76 76) 92),Z2372,Z3432⟩,⟨(R u12 Z463 12),(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3680⟩,⟨(R u85 (R u65 Z868 65) 85),Z1957,Z2849,Z3877⟩,⟨(R u21 Z1142 21),(R Z2168 u122 122),Z3193,(R Z4047 u60 60)⟩⟩,⟨⟨Z139,Z1507,(R u111 (R u79 Z2426 79) 111),Z3505⟩,⟨Z512,(R Z1762 u100 100),Z2691,Z3746⟩,⟨Z936,(R u101 Z2000 101),Z2896,(R Z3945 u27 27)⟩,⟨Z1202,Z2252,(R u111 Z3245 111),(R Z4064 u27 27)⟩⟩,⟨⟨Z293,Z1547,Z2472,Z3570⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z1814 u100 100),Z2770,Z3782⟩,⟨(R u92 Z1026 92),Z2052,(R u121 Z2940 121),Z3992⟩,⟨(R u121 Z1265 121),(R u101 Z2322 101),Z3306,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4160,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1370 92),Z2356,Z3335⟩,⟨(R u1 Z421 1),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2594,Z3652⟩,⟨(R u111 (R u79 Z763 79) 111),(R u37 Z1906 37),Z2813,Z3830⟩,⟨(R u85 Z1106 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1461 21),Z2377,Z3437⟩,⟨(R u12 Z472 12),(R u36 Z1726 36),(R u36 Z2653 36),Z3710⟩,⟨Z901,(R u37 Z1970 37),Z2856,Z3881⟩,⟨(R u85 Z1156 85),(R (R (R Z2193 u44 44) u47 47) u59 59),(R Z3205 u122 122),(R Z4051 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1515,Z2435,Z3522⟩,⟨(R u79 Z550 79),(R u36 Z1773 36),(R u37 (R u21 Z2716 21) 37),Z3758⟩,⟨Z969,Z2019,Z2908,Z3952⟩,⟨Z1218,(R (R Z2273 u76 76) u100 100),Z3291,Z4074⟩⟩,⟨⟨Z333,Z1553,(R u57 Z2490 57),Z3610⟩,⟨(R u79 Z647 79),(R u36 Z1834 36),Z2778,Z3787⟩,⟨(R u21 Z1057 21),(R Z2059 u100 100),(R u121 Z2944 121),Z4010⟩,⟨(R u121 Z1280 121),Z2333,Z3312,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4165 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1422 92),Z2362,Z3372⟩,⟨(R u65 Z441 65),(R u92 Z1651 92),(R Z2619 u59 59),Z3658⟩,⟨(R u79 Z807 79),(R u101 Z1932 101),Z2824,Z3854⟩,⟨(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),Z4035⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1482 85),(R u111 Z2413 111),Z3454⟩,⟨Z478,Z1732,Z2675,Z3716⟩,⟨Z924,(R u101 Z1985 101),(R Z2880 u64 64),Z3885⟩,⟨(R u85 Z1168 85),Z2198,(R Z3210 u122 122),(R Z4056 u27 27)⟩⟩,⟨⟨Z247,Z1530,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3545⟩,⟨(R u79 Z556 79),Z1783,(R u101 (R u85 Z2742 85) 101),Z3762⟩,⟨Z980,(R u36 Z2028 36),(R u57 Z2923 57),(R Z3958 u60 60)⟩,⟨Z1226,(R Z2299 u47 47),Z3295,Z4082⟩⟩,⟨⟨Z372,Z1583,Z2541,Z3615⟩,⟨(R Z694 u16 16),(R (R u36 Z1843 36) u44 44),Z2793,Z3794⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),(R (R Z3099 u122 122) u123 123),(R (R Z4018 u20 20) u27 27)⟩,⟨Z1296,Z2340,Z3317,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
