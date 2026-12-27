import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 4228259887) (lf 7449862223) (lf 1007715)) (node (node (lf 918828891648401540) (lf 117659824472116) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170917) (lf 8191327264458147414166) (lf 1720444884026638398)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (lf 139101174472861) (lf 1876069) (lf 3375413)) (node (lf 125906229469349) (lf 125907840311429) (lf 1941613) (lf 3514795))) (node (node (node (lf 4630683653) (lf 1376291) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 7583965201) (lf 1728691)) (node (node (lf 936828446616682632) (lf 12214689846) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282290327) (lf 8255168603) (lf 3350935)) (node (node (lf 120409073885339) (lf 16108052592) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705591) (lf 1892455) (lf 3277119)) (node (lf 127005875314855) (lf 963883583311200390) (lf 139104127590573) (lf 3211625))) (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 97318390276241) (lf 14430150867) (lf 8523849851)) (node (node (lf 3556941843) (lf 138551351017536) (lf 3556941843) (lf 3556941843)) (lf 4228358203) (lf 69825364451415) (lf 3490073)) (node (lf 14966546583) (lf 17114325167) (lf 8781695141208057757862) (lf 3244363)) (node (lf 8560081976655523119240) (lf 745549) (lf 110620845065368920025317422) (lf 3473779))) (node (node (node (lf 73733) (lf 1597608) (lf 73733) (lf 73733)) (lf 3959873587) (lf 119311307415701) (lf 1711436586065690684)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977645) (lf 140202699579599) (lf 3211559)) (node (lf 417827) (lf 811075) (lf 136905372803301) (lf 3359063)) (node (lf 4094009381) (lf 7315496973) (lf 1974385) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 14966989007) (lf 811059)) (node (node (lf 13892722831) (lf 15772057652) (lf 13892722831) (lf 13892722831)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 1148555360443547838)) (node (node (lf 188425) (lf 126459138850916) (lf 188425) (lf 188425)) (lf 139100905906333) (lf 13134568226422340206628) (lf 3506485)) (node (lf 6641602578041397330052) (lf 1026937276495052932) (lf 68727060930637) (lf 3375461))) (node (node (node (lf 10000343173) (lf 12214255651) (lf 10000343173) (lf 10000343173)) (lf 62126769446959) (lf 132505178595473) (lf 16712130775)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 12953510057) (lf 14967070875) (lf 3514795)) (node (node (lf 6241361947) (lf 16913358972) (lf 6241361947) (lf 6241361947)) (lf 12953575611) (lf 57731273252903) (lf 3473729)) (node (lf 127005875298439) (lf 4765294601) (lf 9298240007368016167084) (lf 3211631))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 132503030833297) (lf 14430134419) (lf 8523833403)) (node (node (lf 5704491029) (lf 14362001475) (lf 5704491029) (lf 5704491029)) (lf 12685107379) (lf 14967070935) (lf 3244315)) (node (lf 104463940632718) (lf 4362592317) (lf 1908841) (lf 3457357)) (node (lf 10994736881380318609442) (lf 1679555) (lf 132507192058031) (lf 3449251))) (node (node (node (lf 92368171745412) (lf 15436415078) (lf 92368171745412) (lf 92368171745412)) (lf 12148170899) (lf 118761551593620) (lf 139105067180221)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 14967054545) (lf 3162411)) (node (lf 1466531) (lf 1859779) (lf 1117024664621465828) (lf 3490135)) (node (lf 7315234829) (lf 14027432077) (lf 13577312605488510992464) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 16040714439) (lf 2023651)) (node (node (lf 13892968591) (lf 139650057355316) (lf 13892968591) (lf 13892968591)) (lf 34638307581975) (lf 16711885013) (lf 3162371)) (node (node (lf 1270046982634954770) (lf 139653278580836) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 9298010295745849426076) (lf 130307766132963) (lf 3424567)) (node (lf 30239724199943) (lf 6912925767) (lf 110016382146554406048989228) (lf 3506533))) (node (node (node (lf 13221601413) (lf 1335363) (lf 13221601413) (lf 13221601413)) (lf 11216124826914795126800) (lf 16174948497) (lf 17114783927)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (lf 16711688373) (lf 68725718605853) (lf 3293453)) (node (node (lf 103914386186381) (lf 138554572243056) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117039) (lf 13208337187768711561254) (lf 3342661)) (node (lf 11342766245) (lf 7046995977) (lf 1957999) (lf 3408241))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (lf 132504104607889) (lf 51132995624981) (lf 17114816731)) (node (node (lf 46732801187861) (lf 15435874371) (lf 46732801187861) (lf 46732801187861)) (lf 16845889723) (lf 17114587351) (lf 3490077)) (node (lf 122058542596238) (lf 12953575613) (lf 7584161893) (lf 3178833)) (node (lf 1925293) (lf 1794243) (lf 140203773452463) (lf 3391869))) (node (node (node (lf 86321394720901) (lf 2031784) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 1540282755446358086) (lf 139105000063164)) (node (node (lf 5838659591) (lf 131955623329876) (lf 5838659591) (lf 5838659591)) (lf 106115557187741) (lf 1818832) (lf 3309867)) (node (lf 55528894341157) (lf 6778691653) (lf 893035) (lf 3277149)) (node (lf 12684992677) (lf 1062963875027648652) (lf 132507192107217) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 114908697059469) (lf 116560447045686) (lf 114908697059469) (lf 114908697059469)) (lf 1396149973036613654) (lf 6241869907) (lf 3252619)) (node (node (lf 10537361555) (lf 16644882534) (lf 10537361555) (lf 10537361555)) (lf 69823350956091) (lf 1062977070778040484) (lf 3391803)) (node (lf 10847144907794593103878) (lf 127008023109831) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783057) (lf 6107603027) (lf 16712130777)) (node (node (lf 12013756563) (lf 12885778496) (lf 12013756563) (lf 12013756563)) (lf 136352328237236) (lf 12839492372788973043788) (lf 3277077)) (node (node (lf 103364630364308) (lf 139654889193596) (lf 103364630364308) (lf 103364630364308)) (lf 17114325179) (lf 128108608413863) (lf 3457353)) (node (lf 11342749833) (lf 1477237857080344584) (lf 69826572574799) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 12080971828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 2089183) (lf 3326241)) (node (lf 532497) (lf 1597507) (lf 128108608659625) (lf 3424597)) (node (lf 3288703013) (lf 6241787981) (lf 9372026984762366017710) (lf 3506557))) (node (node (node (lf 112711552868493) (lf 105565196386356) (lf 112711552868493) (lf 112711552868493)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 12282159251) (lf 125358687682646) (lf 12282159251) (lf 12282159251)) (lf 139100906021021) (lf 6913040483) (lf 3178801)) (node (lf 10773348923200854310916) (lf 55531042021381) (lf 1941739) (lf 3277151)) (node (lf 15906218125) (lf 7449747535) (lf 8892402629997261095088) (lf 9664552976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275567132) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 7449731087) (lf 1007699)) (node (node (lf 9731956871) (lf 125356405981236) (lf 9731956871) (lf 9731956871)) (lf 12685058213) (lf 9076798002144061571222) (lf 140204578824383)) (node (node (lf 14429905047) (lf 16644751446) (lf 14429905047) (lf 14429905047)) (lf 103915996946589) (lf 55531981545509) (lf 3391797)) (node (lf 125905424130181) (lf 125908377182341) (lf 68727060930661) (lf 3195235))) (node (node (node (lf 4630814725) (lf 1376419) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 12396716465226540220432) (lf 1126035161941164210)) (node (node (lf 936845489248256140) (lf 15772074038) (lf 936845489248256140) (lf 936845489248256140)) (lf 9076653868811560468630) (lf 6376087579) (lf 3416479)) (node (node (lf 14698373275) (lf 2031723) (lf 14698373275) (lf 14698373275)) (lf 69823216672815) (lf 57731273482279) (lf 3350935)) (node (lf 127004935774343) (lf 1035941177349128326) (lf 130307497500845) (lf 3178861))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 132503030833321) (lf 14698586323) (lf 8389615707)) (node (node (lf 5704425491) (lf 139650862661696) (lf 5704425491) (lf 5704425491)) (lf 4228341787) (lf 69825364418639) (lf 3522841)) (node (lf 14966546575) (lf 9371810785588751548590) (lf 9076843046387410583718) (lf 3260747)) (node (lf 385069) (lf 745551) (lf 110621361574202983892762670) (lf 3506547))) (node (node (node (lf 139273) (lf 14228455508) (lf 139273) (lf 139273)) (lf 3691405331) (lf 118761551708356) (lf 1711436586065559612)) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (lf 35738221977629) (lf 14967038159) (lf 3227943)) (node (lf 811043) (lf 1614019) (lf 132506789388457) (lf 3408215)) (node (lf 3020201997) (lf 100344827939109294114897932) (lf 62129856946225) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 4228243471) (lf 16040730831) (lf 679987)) (node (node (lf 113811198713999) (lf 131953475846196) (lf 113811198713999) (lf 113811198713999)) (lf 1499191) (lf 14564384981) (lf 1148555359906676926)) (node (node (lf 172041) (lf 15301697636) (lf 172041) (lf 172041)) (lf 7084401006900703232156) (lf 13134550210374361710628) (lf 3522869)) (node (lf 8412490009117514285188) (lf 1630279) (lf 68727060930605) (lf 3391845))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 16174948557) (lf 16712130743)) (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 16711688375) (lf 14698569883) (lf 3547567)) (node (node (lf 6241624093) (lf 17046683755) (lf 6241624093) (lf 6241624093)) (lf 140200686117051) (lf 61029808136231) (lf 3522881)) (node (lf 6715398561535624495238) (lf 5436399625) (lf 8855504637150434525356) (lf 3285391))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 106114751733905) (lf 14698569875) (lf 17114833147)) (node (node (lf 3556941829) (lf 14362894422) (lf 3556941829) (lf 3556941829)) (lf 12685107355) (lf 17114587355) (lf 3277083)) (node (lf 122056126677134) (lf 4362592305) (lf 62129454243941) (lf 3490125)) (node (lf 1433773) (lf 1794253) (lf 140203907735759) (lf 3187075))) (node (node (node (lf 1155085) (lf 1376363) (lf 1155085) (lf 1155085)) (lf 12550856883) (lf 1761367) (lf 16980590828)) (node (node (lf 3691175955) (lf 126458065109076) (lf 3691175955) (lf 3691175955)) (lf 68723570810925) (lf 14899937488) (lf 3195179)) (node (lf 1859747) (lf 1613893) (lf 1080992019110461608) (lf 3539287)) (node (lf 11879686309) (lf 15906480325) (lf 13577312605488510992432) (lf 11275468816)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 13893165199) (lf 2023635)) (node (node (lf 927837190414786694) (lf 105565330604086) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036711974) (lf 136354006221012) (lf 3187075)) (node (node (lf 1270064574820999186) (lf 15435915366) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 9298023808193998979228) (lf 130307766132933) (lf 3473719)) (node (lf 56628540203047) (lf 5839052807) (lf 139104396091621) (lf 3539301))) (node (node (node (lf 11074183301) (lf 1597603) (lf 11074183301) (lf 11074183301)) (lf 106114751783081) (lf 1080978823360118928) (lf 16577781975)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 16711590057) (lf 68725718556749) (lf 3391763)) (node (node (lf 103914386137229) (lf 139654083887216) (lf 103914386137229) (lf 103914386137229)) (lf 17114341567) (lf 13208364209916567142438) (lf 3375433)) (node (lf 11879653543) (lf 1477237857751449668) (lf 69826572574823) (lf 3441009))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 8855301943827497320616) (lf 51132995510293) (lf 17114816699)) (node (node (lf 46732801122309) (lf 15436636262) (lf 46732801122309) (lf 46732801122309)) (lf 12550824091) (lf 1827031) (lf 3211553)) (node (lf 999903581216882830) (lf 12953575601) (lf 1621357445551800420) (lf 3342673)) (node (lf 1433763) (lf 1053962173398220994) (lf 131407143362735) (lf 3416479))) (node (node (node (lf 95117487743109) (lf 16912810108) (lf 95117487743109) (lf 95117487743109)) (lf 33538661834789) (lf 1540282755446358038) (lf 16980476092)) (node (node (lf 5838921751) (lf 16644735060) (lf 5838921751) (lf 5838921751)) (lf 139101174472891) (lf 14899937488) (lf 3326251)) (node (lf 55528894275589) (lf 5704818693) (lf 909419) (lf 3342685)) (node (lf 11611185293) (lf 1695823) (lf 132507057660081) (lf 9664225296)))) (node (node (node (node (lf 2483101701) (lf 16644276252) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 1712209) (lf 2056371)) (node (node (lf 114908697059465) (lf 117659958689846) (lf 114908697059465) (lf 114908697059465)) (lf 11437260579116744491030) (lf 8255152219) (lf 3260675)) (node (node (lf 12550643867) (lf 138553901154406) (lf 12550643867) (lf 12550643867)) (lf 35738356211759) (lf 1044961022799544484) (lf 3440955)) (node (lf 10847144912192639614982) (lf 118211393151111) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 132504104607919) (lf 5704933395) (lf 16712016089)) (node (node (lf 14161240211) (lf 15772155968) (lf 14161240211) (lf 14161240211)) (lf 136351657132200) (lf 12839352759550854397980) (lf 3375385)) (node (lf 103364630364300) (lf 12819292335) (lf 131407143297191) (lf 3490121)) (node (lf 15637749925) (lf 1477237857751449608) (lf 69826572574767) (lf 3539313))) (node (node (node (lf 1122313) (lf 12215189558) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 1531274456545656852) (lf 68727732019293)) (node (node (lf 117110136283283) (lf 16107724912) (lf 117110136283283) (lf 117110136283283)) (lf 35738222026805) (lf 140202699612375) (lf 3178789)) (node (lf 158333969596432) (lf 565315) (lf 136905372803303) (lf 3473749)) (node (lf 4094042157) (lf 6241755205) (lf 8855513644349823500462) (lf 3539325))) (node (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (lf 1387141674136125460) (lf 122610110881991) (lf 1720444884832075870)) (node (node (lf 14429642899) (lf 126458199326806) (lf 14429642899) (lf 14429642899)) (lf 139101174472885) (lf 106993846205060452603936802) (lf 3211569)) (node (lf 99517413531813) (lf 97926681115943859833552900) (lf 1958123) (lf 3293535)) (node (lf 8707709976289488437388) (lf 6375989319) (lf 1085498367919390896) (lf 16644177936))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 100949364644900102929432590) (lf 1007667)) (node (node (lf 113809185431687) (lf 126455917625396) (lf 113809185431687) (lf 113809185431687)) (lf 12685058197) (lf 9076770979996205891734) (lf 1148555360443678942)) (node (node (lf 963870385950048390) (lf 138552827412566) (lf 963870385950048390) (lf 963870385950048390)) (lf 139100905971885) (lf 59930430971941) (lf 3424565)) (node (lf 125906229502117) (lf 954875284410613892) (lf 62129722662989) (lf 3228003))) (node (node (node (lf 78582687194285503361908741) (lf 12080021539) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8781505959783715618958) (lf 16174948559) (lf 17114800375)) (node (node (lf 936845489248256136) (lf 131953610063926) (lf 936845489248256136) (lf 936845489248256136)) (lf 12282405033) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 981886983818403986) (lf 2031851) (lf 981886983818403986) (lf 981886983818403986)) (lf 11732417495893935570990) (lf 61029942616135) (lf 3375425)) (node (lf 127005875364007) (lf 5436399685) (lf 139104127393965) (lf 3244397))) (node (node (node (lf 4764917767) (lf 1335403) (lf 4764917767) (lf 4764917767)) (lf 106114751766673) (lf 14295916691) (lf 8389615675)) (node (node (lf 46732801122323) (lf 14227767363) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665754) (lf 1576312102422495310) (lf 3162395)) (node (lf 14966841499) (lf 1581121) (lf 9076870068535266164902) (lf 3293515)) (node (lf 483373) (lf 12175328519692063703106) (lf 140203907735783) (lf 3539315))) (node (node (node (lf 92918464454791) (lf 14362673238) (lf 92918464454791) (lf 92918464454791)) (lf 12282405043) (lf 118761551708308) (lf 14020088513050138345532)) (node (node (lf 810733704834072708) (lf 17046683715) (lf 810733704834072708) (lf 810733704834072708)) (lf 68723839311925) (lf 17114587351) (lf 3309863)) (node (lf 1351843) (lf 1630403) (lf 136904835899561) (lf 3424599)) (node (lf 7315234853) (lf 14027432133) (lf 62129856913457) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 11745222791) (lf 16644472884) (lf 11745222791) (lf 11745222791)) (lf 34638307680295) (lf 136903762043093) (lf 1148553160883421374)) (node (node (lf 153933104447496) (lf 16644866148) (lf 153933104447496) (lf 153933104447496)) (lf 9298023808194401697964) (lf 13134568224772871192612) (lf 3359031)) (node (lf 8412526040113556504708) (lf 5839118407) (lf 68726792429645) (lf 3424613))) (node (node (node (lf 10000375941) (lf 12885426211) (lf 10000375941) (lf 10000375941)) (lf 62126769446929) (lf 14027432081) (lf 17114783975)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711606441) (lf 1126021967331868826) (lf 3383707)) (node (node (lf 85837127663780156267462668) (lf 17047576702) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200686117047) (lf 13208364209916567371846) (lf 3547567)) (node (lf 8486285992611741450374) (lf 7047012361) (lf 9298240007368015970476) (lf 3342703))) (node (node (node (lf 13355786375) (lf 2031651) (lf 13355786375) (lf 13355786375)) (lf 132504104607913) (lf 8043744303020015894674) (lf 16980599003)) (node (node (lf 5704425477) (lf 15301640259) (lf 5704425477) (lf 5704425477)) (lf 16845873339) (lf 1827035) (lf 3293467)) (node (lf 122058542629014) (lf 4362575921) (lf 7047274597) (lf 3359055)) (node (lf 1417379) (lf 1695939) (lf 140203907735727) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 1925288) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388627) (lf 52232641470535) (lf 139105000063164)) (node (node (lf 5838659603) (lf 14227955796) (lf 5838659603) (lf 5838659603)) (lf 68723570810909) (lf 14899937488) (lf 3244331)) (node (lf 1351717) (lf 5704884293) (lf 1117024664621465768) (lf 3359067)) (node (lf 12685025453) (lf 13758931085) (lf 13577312605488242360368) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 11879702671) (lf 16040845519) (lf 2023603)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 1396149973036711958) (lf 1794139) (lf 3195139)) (node (node (lf 1270064576834273307) (lf 15772467302) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1564735) (lf 130307497435301) (lf 3506487)) (node (lf 56628540137479) (lf 56630687948871) (lf 132507057823949) (lf 3359079))) (node (node (node (lf 13221666949) (lf 14227767331) (lf 13221666949) (lf 13221666949)) (lf 97318524493969) (lf 1728595) (lf 16577781943)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (lf 16711688361) (lf 68725718556701) (lf 3490067)) (node (node (lf 846763051944411276) (lf 16913465468) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819325111) (lf 13208364209366475784230) (lf 3408201)) (node (lf 11342766217) (lf 1477224662940811272) (lf 62129856897103) (lf 3457393))) (node (node (node (lf 13355901063) (lf 17046683683) (lf 13355901063) (lf 13355901063)) (lf 8855301943827497287824) (lf 1531274456545771588) (lf 16846119099)) (node (node (lf 83418980840616371454885892) (lf 1925187) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16845856923) (lf 17114587343) (lf 3277089)) (node (lf 237585) (lf 12953559217) (lf 132506789404901) (lf 3375445)) (node (lf 1532079) (lf 1679437) (lf 140203773255855) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 17047027838) (lf 95118293082253) (lf 95118293082253)) (lf 29140480991253) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 103916399665309) (lf 1769680) (lf 3457327)) (node (lf 10773132750418740527108) (lf 6778560517) (lf 876643) (lf 3211615)) (node (lf 15906218149) (lf 5436465223) (lf 1085498367919587536) (lf 116557896908816)))) (node (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 7583965263) (lf 1859795)) (node (node (lf 114910844559503) (lf 125356540198966) (lf 114910844559503) (lf 114910844559503)) (lf 12282388647) (lf 6241869851) (lf 3293443)) (node (node (lf 14698127515) (lf 139653412798566) (lf 14698127515) (lf 14698127515)) (lf 69823350956087) (lf 1062975421309026468) (lf 3277117)) (node (lf 96218610196615) (lf 127007486173319) (lf 132507057627309) (lf 3506535))) (node (node (node (lf 2617319431) (lf 15301640227) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 6107619411) (lf 136905708339416)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136352328220840) (lf 12839492372788972978204) (lf 3408153)) (node (lf 103364630315148) (lf 140200551833775) (lf 9076870068535266394310) (lf 3162443)) (node (lf 15637815465) (lf 1477237857751433224) (lf 69826438291535) (lf 3359091))) (node (node (node (lf 1140924423) (lf 12886278208) (lf 1140924423) (lf 1140924423)) (lf 3959857203) (lf 119311307530437) (lf 68726792364093)) (node (node (lf 99516339626117) (lf 2031683) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311931) (lf 14967070935) (lf 3227941)) (node (lf 303139) (lf 581699) (lf 132506789404841) (lf 3490133)) (node (lf 3288702989) (lf 7315497029) (lf 9372026984762365821102) (lf 3359103))) (node (node (node (lf 112710479093893) (lf 13087703092) (lf 112710479093893) (lf 112710479093893)) (lf 1387137825643986964) (lf 135804250415255) (lf 1720444884832075838)) (node (node (lf 118209782145171) (lf 14362173526) (lf 118209782145171) (lf 118209782145171)) (lf 106115557073053) (lf 15504023779) (lf 3309873)) (node (lf 125905692598437) (lf 125908377247941) (lf 1925347) (lf 3318163)) (node (lf 1433647) (lf 7449731143) (lf 1085498367650955440) (lf 138548129792016))))) (node (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 14027448519) (lf 811091)) (node (node (lf 11745239183) (lf 12080472116) (lf 11745239183) (lf 11745239183)) (lf 12148056213) (lf 9076798002144061472918) (lf 1148555360443678910)) (node (node (lf 188437) (lf 139652339056726) (lf 188437) (lf 188437)) (lf 139100905971869) (lf 13134568226422340206660) (lf 3473717)) (node (lf 125906229436549) (lf 1026932878448541828) (lf 62129722662957) (lf 3342691))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 14027448465) (lf 16712130791)) (node (node (lf 936845489248239752) (lf 16644489270) (lf 936845489248239752) (lf 936845489248239752)) (lf 16711606453) (lf 14967070931) (lf 3490053)) (node (node (lf 1286173) (lf 16912449643) (lf 1286173) (lf 1286173)) (lf 11732696719620923932718) (lf 61029942616103) (lf 3408193)) (node (lf 127005338427527) (lf 7047012421) (lf 9298240007368016167116) (lf 3309933))) (node (node (node (lf 4765048839) (lf 1925283) (lf 4765048839) (lf 4765048839)) (lf 132504104607917) (lf 14698602707) (lf 8523833435)) (node (node (lf 3557007381) (lf 14228676692) (lf 3557007381) (lf 3557007381)) (lf 12819341499) (lf 1576329145188302926) (lf 3195163)) (node (lf 12819030159) (lf 35738356260913) (lf 9076870067985174806694) (lf 3342667)) (node (lf 483375) (lf 1695949) (lf 132507192058063) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 15302197348) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 117112082825364) (lf 1711436585126035516)) (node (node (lf 954862087049461892) (lf 117661971955796) (lf 954862087049461892) (lf 954862087049461892)) (lf 68723839311917) (lf 17114587343) (lf 3326247)) (node (lf 1368227) (lf 1728707) (lf 136905372803241) (lf 3473751)) (node (lf 7315365933) (lf 15906513101) (lf 62129722695729) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 91277957943850287122137102) (lf 14966972615) (lf 2056439)) (node (node (lf 13892706439) (lf 138550545711156) (lf 13892706439) (lf 13892706439)) (lf 30239992635415) (lf 16711885015) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 9298023808194401697948) (lf 13134568226422339960868) (lf 3408183)) (node (lf 1368103) (lf 6912860231) (lf 68726792429613) (lf 3457381))) (node (node (node (lf 11074117765) (lf 12886237248) (lf 11074117765) (lf 11074117765)) (lf 11215908654132681342992) (lf 132505178579089) (lf 17114783959)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 12953493673) (lf 68725718605909) (lf 3244301)) (node (node (lf 103914386186389) (lf 16644964464) (lf 103914386186389) (lf 103914386186389)) (lf 12953575599) (lf 13208364209916567371814) (lf 3227973)) (node (lf 8486322024707295297670) (lf 5436383241) (lf 9298226494919463764140) (lf 3375473))) (node (node (node (lf 11208351879) (lf 2031779) (lf 11208351879) (lf 11208351879)) (lf 132503030800529) (lf 1744981) (lf 16980598971)) (node (node (lf 5704687637) (lf 15302418532) (lf 5704687637) (lf 5704687637)) (lf 12819325083) (lf 14967038159) (lf 3326235)) (node (lf 122058542629006) (lf 1441187619047702576) (lf 7584161895) (lf 3457359)) (node (lf 1532077) (lf 1794255) (lf 140203773452495) (lf 3375485))) (node (node (node (lf 9887797121271134814221) (lf 16107503728) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 6863008549520194945170) (lf 52232641372183) (lf 16980590780)) (node (node (lf 3691175943) (lf 15772319828) (lf 3691175943) (lf 3691175943)) (lf 95509714830349899919622172) (lf 1818840) (lf 3260715)) (node (lf 29140078338053) (lf 6778626117) (lf 1117024664621449384) (lf 3178845)) (node (lf 15906250925) (lf 15906480269) (lf 13577312604388730732592) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 10469859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 16040714383) (lf 2056419)) (node (node (lf 26939175854089) (lf 13087719478) (lf 26939175854089) (lf 26939175854089)) (lf 1396146124410372118) (lf 6376104027) (lf 3227907)) (node (node (lf 1270064576834265106) (lf 131956831289446) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 35738356244535) (lf 1062977070778040516) (lf 3522871)) (node (lf 10846928735012479320070) (lf 56630687883271) (lf 132507057823917) (lf 3408231))) (node (node (node (lf 13221798021) (lf 14228414548) (lf 13221798021) (lf 13221798021)) (lf 132503030849705) (lf 5839167571) (lf 16577650871)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 105565331554472) (lf 68725718491165) (lf 3522835)) (node (node (lf 86321998758028) (lf 17047683198) (lf 86321998758028) (lf 86321998758028)) (lf 140200551866551) (lf 131407277777095) (lf 3424585)) (node (lf 11879653541) (lf 12101532530699875680264) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (lf 8855301943827363070096) (lf 1531274456545771540) (lf 9372081034554964132026)) (node (node (lf 99516339626131) (lf 1597547) (lf 99516339626131) (lf 99516339626131)) (lf 9224227824150620029082) (lf 1827023) (lf 3293473)) (node (lf 532509) (lf 106115624304816) (lf 136904835916005) (lf 3391829)) (node (lf 1053944579064430754) (lf 5436448837) (lf 9372026984762366017742) (lf 3473789))) (node (node (node (lf 112710479126669) (lf 100067638165556) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 1540282755446259734) (lf 69827243532351)) (node (node (lf 47832446984199) (lf 139652204838996) (lf 47832446984199) (lf 47832446984199)) (lf 139100906021045) (lf 1859683) (lf 3522863)) (node (lf 10773348927599370608674) (lf 55531042086981) (lf 1007723) (lf 3244383)) (node (lf 15906349229) (lf 6376005711) (lf 1085498367919587504) (lf 117657408552976)))) (node (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 12819226767) (lf 7583965261) (lf 1859763)) (node (node (lf 792713258540826760) (lf 126456051843126) (lf 792713258540826760) (lf 792713258540826760)) (lf 12819292327) (lf 6376087635) (lf 3326211)) (node (node (lf 120407060603027) (lf 16107044971) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956079) (lf 1062977070777794724) (lf 3211583)) (node (lf 127005338443943) (lf 127008023044231) (lf 139104127590605) (lf 3539303))) (node (node (node (lf 4764803079) (lf 15302156388) (lf 4764803079) (lf 4764803079)) (lf 106114751766697) (lf 5839151123) (lf 2056315)) (node (node (lf 1220629) (lf 16644571200) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 1826911) (lf 3473689)) (node (lf 10403111055) (lf 17114325175) (lf 9076870068535266394278) (lf 3195211)) (node (lf 15637749897) (lf 647245) (lf 69826438291503) (lf 3391859))) (node (node (node (lf 73735) (lf 1376323) (lf 73735) (lf 73735)) (lf 3557187603) (lf 117112149942421) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 2031811) (lf 117108525670533) (lf 117108525670533)) (lf 68723570860085) (lf 17114587355) (lf 3309861)) (node (lf 319523) (lf 680003) (lf 136904835915945) (lf 3539285)) (node (lf 7315267629) (lf 7315628109) (lf 9372022478413690945710) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (lf 1387141674136010772) (lf 9076798002144061571270) (lf 1720444884831944766)) (node (node (lf 12282159239) (lf 15772336214) (lf 12282159239) (lf 12282159239)) (lf 139101174472877) (lf 8634112179769926238370) (lf 3326257)) (node (lf 99517145063557) (lf 117111747289221) (lf 2056427) (lf 3342687)) (node (lf 3288719399) (lf 5302181903) (lf 1085497268139327664) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19fa49dc39108e1 0x10dc239493d8c82 0x197c3018454927f 0xcac19881d69283) (w 0xcc6301867e8657 0x135c0a880550831 0x1e2a4a1c213042e 0x25163d8878b8fa6)) (q (w 0x251e12d80cf04f5 0x252631784e108fd 0x1ccc4a5c7df0ec1 0x1c363ef870c929b) (w 0x5e24a7c7d30fa1 0xc34886930db6 0x185430f853e92a3 0x254e2d9867c8c2b))) (q (q (w 0x255630986190d09 0x11942c98035070d 0x110c326866b08c6 0x2566302829492af) (w 0x1aa43f187150cfe 0x256e3b287690d4a 0x257626b84cd07a5 0x11924afc60b08e5)) (q (w 0xa524b0c66b0c32 0x192c335496384b6 0x259e21b845692cb 0x1f3c4b4c7df0fb9) (w 0x1204309848692d7 0x121e4a787b08903 0x9ea4b6c5e90cbe 0x182c171896f818e)))) (q (q (q (w 0x223c4b2889092e3 0x223c2c9888292e7 0x183c33549759116 0xca419781d692ef) (w 0x25e627c852c8653 0x1d524bdc64b0cdd 0x18324bec7610fbe 0x1c9a3dec6ad0f7a)) (q (w 0x1f3439f497f8fa6 0x260e4be84589303 0x1c124c2c4d909dd 0x1edc3b349878f92) (w 0x1c3438049898f36 0x26363e987569317 0x217445f85651169 0x25fe4bf8702931f))) (q (q (w 0x1d624c8c6410cf5 0x1c2413e49938f92 0x120a4cac75d0d52 0x180c33d499789a6) (w 0x19f24cdc4711333 0x192c336499d8c82 0x267e18e867e8cdb 0x1f3436349a18c82)) (q (w 0x268e11f81d68d8f 0x81e10582070525 0x241a105c25b04f9 0x1eba4d2c6250c52) (w 0x164c33949a78fbe 0x1b4635486d09353 0x1d124d5c7d30f61 0x7241e286f10efa))))) (q (q (q (q (w 0xffc201899a935b 0x266e16c866e8807 0x1bce0e486a10de5 0x5424d7c44108c9) (w 0xc1c33749b18666 0x26d632781d69367 0x1c0a4dbc5b30d01 0x237c00b49b98fa6)) (q (w 0x166433948df909e 0x1d743c087089377 0x26564ca8458937b 0x26fe3c787b70eb5) (w 0x5a4e0c50b08b2 0x46405e49c38232 0xcde19b81d6938b 0x11624e3c7810eb9))) (q (q (w 0x160433949c9937a 0x1e563ef87949397 0x11624e6c64d0959 0x1bc40e449cf8c16) (w 0x269e4d387dc8de3 0x4740a549d18cfa 0x112c08f84ac93a7 0x112e26c89b0823f)) (q (w 0x1f52198c33108e5 0x1f243ea4987930e 0x27564c386629363 0xa4a4ebc70d0f9d) (w 0x195431149d9863a 0x277635587da93b7 0x17041e289810f51 0x1d963e487648f53)))) (q (q (q (w 0x278623889df8fc6 0x19824f1c7c90e6d 0x1a124eec71713ba 0x1f2438849e58c96) (w 0x1f1c34b47118fc6 0x27a600186ed13cf 0x145c28d81f50b59 0xbdc18281d693d7)) (q (w 0xc4f38740860b 0x1f3c33049e7878a 0x27be12d827893db 0x1d024f8c7d10cc1) (w 0x1f4c39a49f38f8e 0x47425649f58eae 0x27e62cf851893ef 0xa4a4fdc6090525))) (q (q (w 0xc240eb49fd84b6 0xb3c1a149ff85f2 0x1a7a1a1c1510296 0x9a405e469f8d42) (w 0x280630385068d43 0x1f3a501c26b0c45 0x1e043b44a059296 0x27f2504c715140f)) (q (w 0x19343114a0b863a 0x283e3208662941b 0xe82508c3711169 0xad442d4a1386ca) (w 0x219250bc893142b 0xb641ab4a19856a 0x287621b84709437 0x17dc203859d07a5)))))) (q (q (q (q (q (w 0x259a2cec3650bfa 0x7bc2fa4a1f819e 0x123431e4a218bfa 0x289615988629447) (w 0x289e2fa8a210b5d 0xa5a514c65303ad 0x96c23b8a2b9412 0x162c3304a2d81e6)) (q (w 0x160435189f0945f 0x1cee3c0873a93e3 0x1b0a518c5e30cc1 0xdc422a46c38d56) (w 0x28d606488049467 0x116c51bc9930fa9 0x146c2c0836b0cbe 0x180c22b4a398a32))) (q (q (w 0x1aa43ea875d0cc6 0x1aa638287090d4a 0xa382c2b51169 0x251a34bc6990d2e) (w 0x1d6422b469985b2 0x9ec3ea860b0d4a 0xd5a352c6a90cc6 0x16ba10cc2190422)) (q (w 0x1d662fb85fd07ce 0x276a3aec11b0299 0xdc444149db888e 0x33c17286a49477) (w 0x28fe1b8889c947b 0x116a1eec3dd0cbd 0x1aac38b4a41817e 0x290e0cf81d68e2f)))) (q (q (q (w 0x82a522c11b0275 0x1aac385420b819e 0x1c2e4f481c88d57 0x219a4f4c2ab10b9) (w 0x2162523c8b5056a 0x292e43c8a49856a 0x9ea526c5810cbd 0x293e30286a98d52)) (q (w 0x28f651e82e5019e 0x115a376c6ed0391 0x141a528c65f146e 0xacc42e4a538c02) (w 0x1d063a083c494ab 0xc0e18182f503ad 0xeca3dac7b70f69 0x27da52bc3710aa2))) (q (q (w 0x146252cc65109be 0x1f4c35e4a5b8b46 0x1e2c39a4a5d8e06 0x2986067827c94bf) (w 0x1afc39cc7b70e71 0x28d60678a348d7f 0xb5a05cc0b904dd 0x18c3f54a638236)) (q (w 0x299e2d0851894cb 0x29a628d836b08b1 0xa535c98d0d79 0x1c02348c6930d22) (w 0x28ac23a46939296 0x29be079825b14db 0x2982514c57f1451 0x22ca538c15d02c2))))) (q (q (q (q (w 0x1d8423a4a739432 0x1ab622b87550d5a 0x219253ac11d07a5 0x192c3434a778566) (w 0x29ee05f846494f3 0x146a53ec2a710b5 0x15c5094a7f8706 0x2a0e08c81389503)) (q (w 0x198a542c0750145 0x1c0c3e8827b0c0a 0x1f2c36246a38d46 0x4e403889c28d8b) (w 0x4f2381c461027a 0x924051407b80f6 0x2a1e1c184689387 0x1a3a4e2c0d91389))) (q (q (w 0xab442c4a898672 0x2a3608e81389517 0x1aa617680d10d51 0x197a547c0b10295) (w 0x11042414a918b06 0xb5416986229527 0x162c1758660952b 0xf144c08774952f)) (q (w 0x2a66165830c9303 0x24a544c6531511 0x282423a4a9b8436 0xc4a14dc29b1413) (w 0x17aa187c30f039e 0x13c2189c67b134e 0xd941d0840f080e 0x9ea207c0570743)))) (q (q (q (w 0x13643424a9d9316 0x2a86247863c953f 0x14e629c8627081e 0x29d2551c6270c79) (w 0x25740a8814d0826 0xfac28c495d86ca 0x11a2552c51b14eb 0x101c2764aa786d6)) (q (w 0x2aae51b84549553 0x1aa2556c3710cce 0x1f7c3c446a9896a 0x259c51b8662955f) (w 0x2ac617680d1096a 0x2ace2fe83e70bed 0x14b24e8c9d10bd5 0x259a55ac4750c0e))) (q (q (w 0xeea55bc0c9096a 0x21c0524ab98842 0x2af62d9867a9577 0x1f7255fc4b508ad) (w 0x269c2f647dd955e 0x1f243f14ac18cf6 0x155c27e85429587 0x1d409e4ac58c4e)) (q (w 0x2b2639a83bc958f 0x26c633089b10f19 0x133c23f4acb8a1e 0x111c264847e959b) (w 0x24fc4be8456959f 0xbc417e81d695a3 0x2b4e2e2888a85e3 0x147256ac4d90d11))))))) (q (q (q (q (q (q (w 0x284422c4ad786d6 0x2b663e987969423 0x26b256dc4110bb9 0xee256ec5bd0b7e) (w 0x13f429f4adf929a 0x2b8e3e487b295c3 0x2b9629787990bd6 0x1ab621b83910d59)) (q (w 0x14c2573c9450bd5 0x1da430487810f3a 0x2ba6300852c8ed3 0xa6e23a87690535) (w 0x1e323b4ca370cc9 0x26fc283478d8f92 0x2b0e5618798937f 0x1e6a560c6411581))) (q (q (w 0x2b643ab479b8f6e 0x10dc51d84588eaf 0x2bae26984f295b3 0x1982576c4c909dd) (w 0x16c43424aef8b06 0xdc42c18aca95e3 0x1e3e3db878e9597 0x150a39bcae30e6d)) (q (w 0x11d2571c18f0716 0x122c5494af3886a 0x2bd608d81389527 0x2bde47885b311d5) (w 0x2be6475843711f5 0x1d8257dc3911201 0xdc423a850b155e 0x150a3b0c4f90722)))) (q (q (q (w 0x12fc0a84aaf809a 0x197c24385ee95fb 0x2bfe015851a890f 0xef2580c36b0779) (w 0x1a7c0014b038842 0x121e32084868d3f 0x542582c3910a65 0xcf419b4b07810e)) (q (w 0x17b439b83ba866f 0x14ba19ec4210b66 0x26ac2f54b0989f2 0xb3431147d18fa2) (w 0x1cae396872a9357 0x29a585c4210bdd 0xbc09e4b0d8862 0xe4427c8530961f))) (q (q (w 0x1e663e487989623 0x75a3e4c4bf09dd 0x2afa589c2ff05e6 0x7541884b1581a2) (w 0x13f429e43118396 0x2b4621b8ad0962f 0x19aa58cc94d0775 0x17345144b1b8a26)) (q (w 0x1a2258ec68d0d12 0x181431f8295062a 0xf144f9872e963f 0x2c8630b851c93e7) (w 0xce43444b238cd6 0x1a32592ca2903ae 0x243a345c68b0c1e 0x7cc0c5468d86e2))))) (q (q (q (q (w 0x13c54d418b805e 0x62e0b2818a921f 0x195a137c16904dd 0x15ec2ef46578afe) (w 0x175e2bd85d68bbf 0x17622edc57b0bb5 0xd941d145d98af6 0x13fe1b484fe8747)) (q (w 0xe12226c3670899 0xd8c1c3438586c6 0xe261b18388870f 0x6ba0d5c1670355) (w 0x59c0d641af82ce 0x17762bd85dc835b 0x16aa2d3c5790b4d 0x15e42d645ab8af2))) (q (q (w 0x16a62bc85a88b5b 0x6222d7c5790b5d 0x5940c6418982ca 0x288e3148a22831b) (w 0x2b6a05cc2d30171 0x15c42c842d38af6 0x66e0af819a8b23 0x6620cbc15f032d)) (q (w 0xd6c1bd419982be 0x5d60ae817486f7 0x17022e1c5730b85 0x15d427d45c18ae6) (w 0x5e60ae817889f7 0x2c420bbc15d02ed 0x7442ce4a9b8a9a 0x16761e8895683a3)))) (q (q (q (w 0x2b2a201c4c30805 0x15cc56e49578aa2 0x250e10a89429597 0xcf2381c3630e05) (w 0x5744a8433d8a9e 0x1a7634e800292a3 0xa34ac6950005 0x1a9c01240038d36)) (q (w 0x1a6e35980ac804b 0x2b2353c6b50159 0x1ba40e440ad8d6e 0x1ad637581c88d67) (w 0x83a0e4c6ef0391 0x1bdc10746b78dea 0x1ba638c82c4841f 0xf12162c71b0589))) (q (q (w 0x1cfc1e246eb8e7a 0x1bd63a183c48ddf 0xf1237bc7450789 0x1d2c1f143c58e8e) (w 0xf8e3a483e28e33 0x101238dc74d0809 0x1db425244058e9e 0x1cf63c284fa894b)) (q (w 0x13ea39fc78709f5 0x1efc30644fb8f06 0x1d163e2860c8e87 0x18323a3c7c30c19) (w 0x1f7c38d460d8f82 0x12963ef84a48e37 0x1ba234dc7d30d35 0x1f4c3a146e98fa6)))))) (q (q (q (q (q (w 0x1ade3db86b68e87 0x10121f1c7b707c5 0x1e0436044058f6e 0x963c080248d83) (w 0x1c62353c7810d4d 0x1cb405647198f02 0x83e396820e815b 0x1baa359c7cb0d65)) (q (w 0x1f3434a46eb8f96 0x1ad63e686b48d2b 0x13ea377c7cd0ddd 0x1f1c36e44fb8f9a) (w 0x1b8e3e386e28dbb 0x1cf2396c7c70e5d 0x1eac001472f8f8e 0x7263d581c88007))) (q (q (w 0x1ac237ac7ab0de9 0x1df436646b18efa 0x1b5e3be86d68d9b 0x1a7239ec77d0ef5) (w 0x1df437b469d8efa 0x1b3e39186ce8def 0x1b62373c7230dcd 0x1c8c37f46d98e46)) (q (w 0xf361e680168dff 0x5a1b3c367002d 0x235c00b436386c6 0xd661ac80168e47) (w 0x5a1b2c365002d 0xf2400b436986d2 0xf461e880168793 0x5a3a4c861002d)))) (q (q (q (w 0x231c00b474b919e 0x1d3e45780168e9b 0x5a3b6c8e3002d 0x232c00b477b91b6) (w 0x1e0644b80168efb 0x5a3c1c8d3002d 0x203400b478590fa 0x5600a83d2802f)) (q (w 0xf4a3c3c83307a5 0x441e9400b8016 0xf4e42387868023 0x2e227fc16b09fd) (w 0x211439140b982d2 0xd6641883588e47 0x1cfa1b4c16b06d1 0x58c27d473f82c6))) (q (q (w 0x1cbe0b1872e89f7 0x1d2a3a4c8230e91 0x20dc3a6474b907e 0x1d3e417874e8e9b) (w 0x1dea3b6c8530ed9 0x20ec3be477b9096 0x1e0641587808efb 0x1e123c1c8430f05)) (q (w 0x200400b4785904e 0x16761e5859c802f 0x1c2a3b0c54d0ec1 0x237a3c3c25f04ba) (w 0x24940058011002a 0x1ede31a85428f57 0x1c5c14a47bf8342 0xc2a3e1c7e90f83))))) (q (q (q (q (w 0x19ac2ff864f0486 0x1f162b185930ce6 0x1f1e2ca842b0be9 0x16ac3e5c1f70cdd) (w 0x11a41f586190f9b 0x2c2a3e9c96108ca 0x22123efc22d0b06 0xe4c34b48018722)) (q (w 0x20362398477087e 0x20ce17282e91009 0x24fa3e6c7cd0cd5 0x10e44f3484392b6) (w 0x273c13d48478876 0x26d2430c9b9131a 0x21f6339866f03de 0x1a22352ca4f0d49))) (q (q (w 0x8e40eb48978c96 0x3ac34b4245848a 0x2ae0558112915f 0x1a12463c26714c5) (w 0x1c2a465c5b1097e 0x15cc2f5470b84c2 0x111c4fb48cf8ae2 0x235e32688d389ba)) (q (w 0x9a422480fb0179 0xa5205ec0d70232 0x238e07588db84c6 0x26d631784e5112d) (w 0x19b2527c62f112d 0x233447285070b02 0xa52336c35b06c2 0x193c3374a638c16)))) (q (q (q (w 0xe00186b895b7 0xef235cc0e108c9 0x38c2324add8e6e 0x138c26e87aa9617) (w 0x2c9e3f2867a9623 0x13e4594c5b30a59 0x4400a874e9657 0xccc1ab4b2d8016)) (q (w 0x20c03a809e965f 0x58c284883c9663 0x3bc4574b3382ba 0x23842c18506915f) (w 0x2cd61ad8361119a 0x15c42bb8661124d 0x2ce63208aee966f 0xb0419381c90e41))) (q (q (w 0x2cee3228662864f 0x2cf607d810111bd 0x2cfe10082030cf9 0x225a3a8c6eb0ea1) (w 0x8741824b41867e 0xa625a1c1670af6 0x2cea5a2c20103fe 0xc06a4b3b85ba)) (q (w 0x11602285308007 0x3561fd84010a59 0x17f2021c0430089 0x13e428340458b8a) (w 0xa2430d866e968f 0x2d2e30485069693 0x119a5a6c3df0a0d 0x16043354b4f8882)))))))) (q (q (q (q (q (q (q (w 0x2d4e529866096a3 0xa8a5aac03706c5 0x5945aa4b57834a 0x2d6608182a296ab) (w 0x141a596c8bb1659 0x19f25adc5710aea 0x10a40514b5d8c92 0x91c1ab4b5f8112)) (q (w 0x16425b0c333163a 0x14fa3d3c6f70f4e 0x1df25b1c5c9034a 0x23fc00a800b0022) (w 0x2d9e16c8a0e96cb 0x19c25b4c43908a9 0x2c442404b6b8c9e 0xcac58e4b11967a))) (q (q (w 0x2dbe1ba83b896db 0x150c29e821d03ad 0x19bc2cd86170c9e 0x17242a24b718ce6) (w 0x2dd60088b5496e7 0x1e7a5bbc00b070d 0xd0458e4b798e2e 0x1104246846496f7)) (q (w 0x2dfe18389ba96fb 0x2e06123823b03ad 0x2e0e244861d0a85 0x5e07080e3002d) (w 0x2e16392870d0529 0x6aa00bc0db002d 0x2e1e2a1853d043a 0x176a27fc57d09fd)))) (q (q (q (w 0x293c4f2857d8442 0x2e2e22483669713 0x28a40eb83390d0d 0x4f25c6c249047a) (w 0x16644b24b8f80ee 0x2e4e04380a29723 0x20c04f4b95847a 0x2e365c685fc972f)) (q (w 0x11925ccc6250c79 0x102c2ee4b9b8c26 0x2e7e0648abe973b 0x2e861b7858d0a0d) (w 0xeca5d1c3eb070d 0x25025d2c35d06b6 0x253c4c6858d06ee 0xc6c0c98292974f))) (q (q (w 0x22bc0ca82969753 0x2eae37886ed0d3a 0x2eb61fc83f50a59 0x9e05280270145) (w 0x14fa5d7c1e502e9 0x189429e85398a72 0x2ece17286609763 0x25b62d9864112d9)) (q (w 0x5340a5821f0125 0x87e3a187e08127 0xc4e2d986410625 0x27462c1864113a1) (w 0x19aa5dac4bf08e1 0x1ed42f44bb78b26 0x2b743ef4bb98ece 0x1f9c33e47df8842))))) (q (q (q (q (w 0x101c5094add940e 0xcf61c8833c9777 0x2aba5dec5810a3d 0x180c239404b8096) (w 0x16d41c7852c955f 0x2f060248748977f 0x14625e1c44308cd 0x21ba5e2c597030a)) (q (w 0x13f428c4bc78b26 0x155c27e85169793 0x3e407f87489797 0x2f3e06b8748979b) (w 0x25ea5e8c39108ed 0x16e433d4bd38602 0x3b4078869e97ab 0x2f5e3a083c5101a))) (q (q (w 0x16e41c684030e35 0x14b2201c9691296 0x2f6623b871b9312 0x17a25edc9890a61) (w 0x16cc55e89a7934e 0x2f7e312889697bb 0xcf25f0c3711381 0x122c4d7433d80c6)) (q (w 0x2f8e0318b02935f 0x2ad64a587951569 0x2ad45f2c7330775 0x2b0e561867c97cf) (w 0xdc45f4c9bf08b1 0x2806500845897d7 0x2fb627c854b0a11 0x4da5e7c0dd179d)))) (q (q (q (w 0x64c38541418282 0x1c2e14c829511c6 0x127e24b849f08ad 0x2fbe0af81610525) (w 0x188a5f8c0f308e9 0x96c13d4bf389fa 0x2fde0ab880a97eb 0xd42324bf9823a)) (q (w 0xad442f4bfb88c6 0x2fe65fc88ad17fb 0x21ec5ffc2b310bd 0x300e159887a9803) (w 0x1f3c1a78a310cf9 0x1d0c3de87270fc2 0xd841af825b05ca 0x2fc2518c31d0c82))) (q (q (w 0x3002602c35f06ba 0x26f413d4c0784b6 0x302e2e6868a9813 0x1a2c606c22302a1) (w 0x304621884f0981f 0x5425fccbf911b9 0x17143424c138122 0xe0c5bb4c158c5a)) (q (w 0x306626888e4982f 0x1a2a554c4cf1551 0x30762e58c1b89aa 0x307e00a800b06b1) (w 0x34413d4c21884a 0x30960fa81889847 0x202a613c3010ce5 0x10ac6104c298232)))))) (q (q (q (q (q (w 0x30ae28a84669843 0x1a2a609c4d71825 0x1b740bc4c2d89b2 0x2c406f8358985f) (w 0x30ce3e0876a9863 0x11a426b83e7182d 0x49461884ef09ea 0x1864337866b0596)) (q (w 0xd6446a849117f6 0xd7c31f87bc982f 0xd0456a4c3186c2 0x2a61ac6250c96) (w 0x30de27a84d707ce 0xd7c06789c9128d 0x494183887b06b6 0x13ba4e4c2d90596))) (q (q (w 0x2c3c1444c37986e 0x96c22c887b017e 0x1d8c38b898d052a 0x23240798c050ed6) (w 0x239418e8c37091e 0xd7c46a897b0ce6 0x23145fb89c906b6 0x23745fc8895182e)) (q (w 0x2e21acc8ad06b2 0xd6646e835917fe 0x33c618875508b1 0x272612d835b06be) (w 0xd6646e8bfd06b1 0x1e4a587c42709e5 0x12342414bf78d56 0x55c6144c178c52)))) (q (q (q (w 0x27264e488c49853 0x11944e44c318922 0x2726158887b1862 0x27224cbc48f132d) (w 0x2c461488ad0176 0x124423249c98cde 0x301443087629863 0x31c1ad8c31118a)) (q (w 0x23243148996986f 0xbec405887b186e 0xb6461488ad0602 0x2c405d80b71392) (w 0xd6646e889506b2 0x14b24cbcb3511b1 0x235461049c98b62 0xb5416786889843))) (q (q (w 0x236461084ec85ab 0x1cec5d24c299462 0x268261bc52d0f3a 0x13644728641043e) (w 0x96c1b0835f097e 0x30ee2af885e9873 0xad443d8c391159 0x18f261cc85f0566)) (q (w 0x1d0a61ec6270ab6 0x23245f88763180e 0xd841af835d091e 0x2a8a603c8e10c82) (w 0x30a46004c3f8aae 0x2fe46038bfd115a 0x225446e835911c2 0x11e6079847897f3))))) (q (q (q (q (w 0x23745fc8c3911c1 0x11e25fcc359112a 0x232223cc35f06ba 0x2e644724bfd89a6) (w 0x260a603c8dd17f2 0x23244628c05019e 0xd6c1af848f0922 0x17142ab89969853)) (q (w 0x1a1c2d8852d11a2 0x1e6c14a863f062a 0x1d9c38b878b0e86 0xd7c1ae876b0ec6) (w 0x2fc42a4862506c2 0x265e1af835d01e6 0x1ef4296863f15e1 0xd841af835d0f2a))) (q (q (w 0x2cd42b2885e95e3 0x15243128af10f12 0x96c4cb88c909a2 0x2364468889510f6) (w 0x301c42f855f0ace 0xd6444a887b1852 0x2ffc46e8bf911ca 0x154241435991ba)) (q (w 0x1234272899788fe 0x13ca5fcc6290882 0x295c20d848f09a2 0x2cac4728bf9118a) (w 0x1e243c887950e76 0x233446888d9166a 0x217c2b2855f0ace 0x2fe62a4835906ba)))) (q (q (q (w 0x110431484d3132d 0x16aa603c359091a 0x106c5d24c3987d6 0x300a5d2c48f09d6) (w 0xd6c1af8459019e 0x2cac60c4c038eb6 0x15241ae8c030f36 0x159c46c8565119a)) (q (w 0x1e5c3c5866c9807 0x75c092852d0612 0x1a1411083cf0b62 0x192c52782d51712) (w 0x2354418835d11ca 0xb56468862906c2 0x2cac3ce873b1749 0x233446c8c0305aa))) (q (q (w 0x234442f85650ace 0x2fe460388c51876 0xd64006835d0a92 0x19b6067845885ab) (w 0x2362527c6291541 0x12344cb4aa18a9e 0x251a5d2c6290882 0x2bc44724bf985ca)) (q (w 0xb5616a8a4e95e3 0x1462601c1010911 0xe1428d4c078b26 0x141c4a285e89833) (w 0x189c61d863c928b 0x30a66148c009877 0x19b61ad835f0cd9 0x231259ac78f1669))))))) (q (q (q (q (q (q (w 0x1d8c4c6866d0922 0xd745ff887b17e2 0xb5461d88c906be 0x19b46004bff912a) (w 0x30066028763131a 0x13aa602c2830a31 0x135c2754c3b897e 0x184c289863c9883)) (q (w 0x424b0c96108d2 0x13d425484090856 0x2a841d944a989de 0x1ce427a84a90836) (w 0x23541ae8bf10ece 0x2344614835b06be 0x15f434444a99192 0x2a86312857d8d0a))) (q (q (w 0x225416a84a906b1 0x29216ac8dd17fe 0x18644cb43599286 0x96c3a144a98c1e) (w 0x2ffe26c84f09287 0x3082614c70104f1 0x11142324c218022 0x307e0088c1e9887)) (q (w 0x3082622c59316d5 0x307a610c42511aa 0x7e42d64c1f91aa 0x312627e851a988f) (w 0x1162625c4c91399 0x19442564c4d9812 0x102c3454c4f8996 0x133460f4c518812)))) (q (q (q (w 0x118c30c866a98a7 0x315e1f283e718ab 0x96c23c80f31865 0x1364472831d17fa) (w 0x4ea23cc4bf112a 0xb9c5174bfd80ee 0x2bc65958af0945f 0x96c62cc31d0529)) (q (w 0x17b262ec0f318b7 0x16b262fc22d0842 0x159c31e4c6183ee 0x1f344704c6391ba) (w 0xf3c55088e51462 0x2cd43064c6591b2 0x1594632863f0c9a 0x96c31e85490abe))) (q (q (w 0xacc15a887b115a 0x318c46c836106be 0x217c44a88dd099a 0x1ccc3ca8af0966b) (w 0x21ec12d8063076e 0x15241ad835d0566 0x157c4688565119a 0x23643f983b78c7a)) (q (w 0x307c6108409084e 0x106c46e8895166a 0x30da466c85f09ea 0x16cc1b0835d0a9e) (w 0x234431288e515e3 0x13d420d88d18c4e 0x3082472c8dd119a 0xb5447288d9095a))))) (q (q (q (q (w 0x2334309860f09ea 0xb542048c5285ab 0x11e445642d589ea 0x237415982b510f6) (w 0x23441db447990be 0x225423c885f11b2 0x1fcc215841b11ba 0xb5627a82d5085a)) (q (w 0x22542478c011191 0x237416a8491118a 0xede172827885ab 0x29a23cc9b904f1) (w 0x1fce21784ad80ee 0x17f244aca6b0219 0xe8c23f48cd8b96 0x111c26e848291a3))) (q (q (w 0x146c612851691b3 0x2eda535c61d11cb 0x2d442834b358c96 0x300613a874296a3) (w 0x2ca61b0835d1651 0xa8a0f9c1f30311 0x224a60fc631067e 0x257c14b4c2181e6)) (q (w 0x2c00a874c984b 0x231a61bc8ef0022 0x28a418188c78672 0x8f6124823d03ae) (w 0x1204241839f1715 0x1dc09b42498c66 0x268e11989a29717 0x27fc2e482370bed)))) (q (q (q (w 0x18b429e4c538ce6 0x15043198a1298c7 0x18d45014c658a7e 0x171431685449407) (w 0xc8419189ac98cf 0x31ae248863c98d3 0x7c4636c0370311 0x19ac30b85190a2e)) (q (w 0x65a637c5931352 0x31c629685310412 0x2efa639c4fd0f7d 0x27fc5b54bbf8a9e) (w 0x34c34f4b6b83ae 0x2bc5474c75818a 0x312e2238c4a951f 0x31de30c861315a9))) (q (q (w 0x1c34079895f0529 0xb1c0eb4c799296 0x31ee337866b03ee 0x31ca3c3c78704f5) (w 0x30bc3764c738ab2 0x31f60f28666985f 0x31fe11184170bb5 0x26e41758c7d04f1)) (q (w 0x7541864c7d929e 0xacc4104c818396 0x5740b083b69907 0x1d8621b8760876f) (w 0x58c0ae83710a15 0x6945704c85907a 0x26664cc847295c3 0xa5a643c1870709)))))) (q (q (q (q (q (w 0x28ac2394c8981e6 0x322e0c28a669457 0x2fbe5f783151369 0x20e2646c62d14f1) (w 0xa5c42a80f317de 0x2fbe0b0815f13b2 0xc74647c7110cf9 0x324e1f583849923)) (q (w 0x2fc264ac4bf1579 0x57c6444c978ec6 0x16443304c9982c2 0x320e641884c9937) (w 0x2dca64ec5950709 0x101c6324b73833e 0x10445094c658a82 0x2122650c53f193f))) (q (q (w 0x159c41e8b330b06 0x2092651c5490aca 0x1efa1dbcc83076e 0xad44264ca59942) (w 0x26e41db882d1042 0x32a61568820994f 0x32244144cab909a 0x1c3c0b0815f1956)) (q (w 0xf9c28b4c89994e 0x32ae21a8464994f 0x3262656c5c51761 0x5741058c999316) (w 0x16aa657cc83104a 0x20a2658c3ef03f2 0x32a64268caf1952 0x29c66418a711049)))) (q (q (q (w 0xb6405f8c9904fd 0x18ac33784651052 0x1244635860f0c26 0x20d4641882502ba) (w 0x326664488511952 0x19c4657c61908cd 0x2fc16c858106d6 0x9f413c8b330a16)) (q (w 0x1e7c3cb86ab0f16 0x157c41e88411536 0x5740b0815f0aca 0x20d4641882502c6) (w 0x152464488511952 0x2aea54dc8211932 0x102427a4b33846a 0x2b8631a8ae09913))) (q (q (w 0x32b254dca9b1099 0x159c5274c998ab6 0x208454d88391953 0x20e42a48a22995b) (w 0x288c41c4cb39536 0x2fdc6514cb59536 0x266c23c43b7876e 0x21445f7864b0e1e)) (q (w 0xab44168829076e 0x32d40ae8161056a 0x58664188251042 0x1e2c285836b08c5) (w 0x21542d9852f0f2e 0x157c41e884102c2 0x20846598cb50aca 0x21240b1815d02be))))) (q (q (q (q (w 0x20e42468441195a 0x1594642415d9536 0x57e0ae88350a92 0x57c54d8a4f1071) (w 0x57e383878f1042 0x57c0ae8a711069 0x102c2ef415d909a 0xe120afc5f70bfe)) (q (w 0x10ac2ff4161806e 0xd8439741638b32 0x11e61b0873e876f 0x311a1b0c36109f5) (w 0x110460b44fb87de 0x1cbe3138bf28bef 0x2caa39fc55d16e5 0x12cc5d348218a96))) (q (q (w 0x20a63178b88904b 0x100a3efc5510fbd 0x157462944038986 0x9540e58256905b) (w 0x1504308854484ab 0x15062b08c6e84af 0x30aa201c41d0805 0x19bc3398b490c32)) (q (w 0x2dd22a2c0e1060e 0xdc5d14835802a 0x2d24339861908ce 0x20e607083071366) (w 0x4f241ecc0108b1 0x9f2420c6731962 0x26f413f484982e6 0x62e0c5813c909b)))) (q (q (q (w 0x19ca428c64d1365 0x252c612485587d6 0x3b423a49bd8e1a 0x2a6e1c88a71887e) (w 0x2cae13e8bf70a15 0x2d025b9c49309dd 0x3cc3564b418c62 0x198c51b8abe96eb)) (q (w 0x14ba55fc6050c16 0x80c10089fb93f6 0x2e261c8852c8403 0x18c43114ba789f2) (w 0x3b42394bef8c96 0x3b41ca89e697e7 0x279e0ae893f08e2 0x2fde3778775098d))) (q (q (w 0x2fc260bc39108e9 0x1614283494d929a 0x1222612c60706de 0xa5a615c62f088e) (w 0x1152623c0f504c6 0x253c4c684b307ba 0x31be64484ee98a7 0x320e31784d10911)) (q (w 0x17b2642c42b09e1 0x2f52644c1ff0412 0x122c2314bd58c06 0x32b61998ad49947) (w 0xc7412d8b85069d 0x191c260867a970b 0x130426189ac9963 0x1cac1a74cb382ba))))))))) (q (q (q (q (q (q (q (q (w 0x2a65bc7db196b 0x19aa65cc42d084e 0x119a65dc7cd0b42 0x5745654cbd8c3a) (w 0x1a460ae86909597 0x211a34ac15d0d29 0x57434f484782ba 0x1a5e0ae86968d3f)) (q (w 0x1bc234ec15d0d39 0x57437946f182ba 0x1bb60ae86ec8de7 0x1ad2359c15d0d65) (w 0x5740e446b582ba 0x20360ae880c8393 0xa4d6c15d1359 0x574193400382ba))) (q (q (w 0x22be0ae88ae864f 0x1c2a5d5c15d1755 0x5745eb470b82ba 0x31a60ae8c6897af) (w 0x31d23c3c15d0f0d 0x5746174c7582ba 0x1a74372819882bb 0x32fe37a8770985f)) (q (w 0x14fa660c6db02f1 0x330e27e81a10ab2 0x65e37686e3032d 0x2f82662c4c30d01) (w 0x189c48e4be189f2 0x1a7c1e24cc78c4a 0xc8c64789fc9993 0x19aa647c1930b7e)))) (q (q (q (w 0x18143544ccb8c36 0x7dc09e4ab19562 0x59c5214ccd83f2 0x1bac3b784ba9487) (w 0x9241d18480999f 0x9ec00f895099a3 0x7bc1ab4cd384f2 0x75418541ef83ee)) (q (w 0x80c2e04cd58396 0x308e1718c2299af 0xa5266cc36d1991 0x14fa66dc25b01e6) (w 0x18d46614cdd831e 0x33860268a1299bf 0x14f2671c5550a7d 0x300a672c53f00ae))) (q (q (w 0x19044a94c03873e 0x33a6361810c99cf 0x18a45d2844111a1 0x33b62c589ac99d7) (w 0x1a1a677c6091711 0xeca678c92d0c4a 0x18b43434cf38722 0x33de07989bc99eb)) (q (w 0x146267cc0350709 0x31b428b4cfb82da 0xedc3a14c6d8a32 0x33fe07487c099fb) (w 0xd0a680c2d90511 0x2fc2681c05500a2 0x123c5094d0594c6 0x328e2208ca29a0f))))) (q (q (q (q (w 0x1ad2684c44117f5 0x2e22685c6e103c2 0xc7c4a94d0d8c02 0x15ec2bf8a9e9a1f) (w 0xb409c4a9f8c4a 0x25fc1a7402d8276 0x34464cb88d092ff 0x9e2689c33f15a9)) (q (w 0x1bcc3d64d1584b2 0x34662db89ac9a2f 0x21b268dc2ad10d9 0x293c47f4d1d856a) (w 0x15fc335892891ff 0xc746784d1f8af2 0x15ee2bd857f062a 0x2fc63584911735))) (q (q (w 0x96c4a3827b11de 0xacc44482e51146 0x346c68f8d1d1176 0x1c3466d88fe91df) (w 0xacc44488ef0e02 0x228c68e88bb0af6 0x2fa22bdc86d1a36 0x23be0678371086e)) (q (w 0x9ec14a80a919a5 0x28bc577819504b6 0x1c5c32082e51416 0x1f844a787e90d56) (w 0x9fa054c31d19ce 0x159c43648ff82da 0x2e22490c57b1242 0x254a5cdc93b0c0e)))) (q (q (q (w 0x1f9457785eb068e 0x1e543cd894f0f5e 0x19042d985830f2e 0x346e067886099e3) (w 0x26b268fc2590525 0x1f0a690c5870b0a 0x26843e1c95b12be 0x19aa4adc31d01e6)) (q (w 0x28ca2bcc5790afe 0x2af22bfc65f146e 0x1e645c4495f93c2 0x2af44af87e30c0e) (w 0x24b2691c3910b66 0x33c352492d953e 0x228c0548888953f 0x157c15682b3122a))) (q (q (w 0x2484496857b11aa 0x15e44948d1d1176 0x15ee65b8aee8af3 0x21b2444c0510745) (w 0xdc422c45798af2 0x9ea451c0cf10db 0x2ebc28348bb85b2 0xdc443048d58a16)) (q (w 0x122c2764915819e 0x12bc5b4492189a6 0x1304238492986e2 0x1e8a496c391087a) (w 0x1d442114b698d66 0x9b407c89c48ea3 0xc645ae49c5888a 0x32de10486f2975f)))))) (q (q (q (q (q (w 0x2f561fa8bd508e1 0x1a7a68ec4b30cbd 0x1982692c0ed01e2 0x284a693c64505be) (w 0x190455e4d2980aa 0xb9c115834e957b 0x17b40ef85e89a57 0x34be35a86e09a5b)) (q (w 0xeca698c3d90bdd 0x2a4a699c3f707f6 0x34bc0cc4d358206 0x34d631b8d349a6f) (w 0x34e618f83190de1 0x16cc574cae912a5 0x34f621b8c529a77 0x2a1a69fc6e10331))) (q (q (w 0xc409e4a8781be 0x350e300852e9a83 0x24926a2c20d0bd9 0xfdc2f645798af2) (w 0x13645a049258802 0x1a7c1cb84749683 0x86c0d64d479a4a 0x307c19f8151009e)) (q (w 0xddc5a68454809f 0x13e26c804e835b 0x130c23883fd1321 0x1bd43b884bc8437) (w 0x352631689e4969b 0x13646084d4b8b8a 0x1bfe37f82309a9b 0x1a2a6a7c43710d9)))) (q (q (q (w 0x35462e284d9067e 0x354e34f89290789 0x354a6aac58f0cc1 0x191464d4d578726) (w 0x19143304c9b8f46 0x356e18e867c9ab3 0x116423a83a90219 0x1a7a6afc4371abb)) (q (w 0x61c3a44d618726 0x359626c8b729ac7 0xbbe17781c90e39 0x2c7238ec38d0789) (w 0x222a58ecb6105fa 0x34f41e24b619822 0x359e26084c30c82 0x35a6170817104fd))) (q (q (w 0x35526b5c4371145 0x2cd44454d5585ce 0x35b644788911106 0x33226b7c2dd1ab1) (w 0x150a6b8c373071a 0x15d43de4d738352 0xff42f44d758aee 0x191c1e243f587ea)) (q (w 0x35de2dd868087fb 0x354e34f8d5308f1 0x318a02cc08300b1 0x35e62aa85c509fa) (w 0x12f43b7838d0dd5 0x12bc3a0476f87b6 0xc041ab4d7b8966 0xb6447f8b229afb))))) (q (q (q (q (w 0x35c26bfc5931352 0x34c26b8c36d0726 0x7ca698cb4d07be 0x125c698402f805e) (w 0x9cc3de41f3924a 0x1a9e07a86a684e7 0x18b427e85c519c5 0x338e30b8516924b)) (q (w 0x34c631685d113c9 0x236a6c0c5550a2d 0x249444548db81ea 0x360e4418891110a) (w 0x222c6c0c4fd1b01 0x3616441888512ea 0x75a195c5790655 0x15e419441d78af2))) (q (q (w 0x1d662bc87588653 0xc0a4ffc57913fd 0x15e44f543038af2 0xbc62bc82f093d7) (w 0x289a4aec57912b9 0x15e419b4a278af2 0x2c4e2bc8b12866f 0x2c92182c5790609)) (q (w 0x15e40054b258af2 0x21f62bc887c8017 0x42122c5790489 0x15e400a40118af2) (w 0x2dc62bc8b70802b 0x2dda5b6c57916d9 0x15e45c04b778af2 0x2e362bc8b8c9703)))) (q (q (q (w 0x268a63dc57918f5 0x15e441649a38af2 0x8f62bc823c905b 0x32e25b5c57916d5) (w 0x15e441a4cb98af2 0x15e62bc8a42906b 0x1bc2521c00b0f09 0x31a45fb4d878636)) (q (w 0x2c00a87809b13 0x1fbc60888a49b17 0x1de60e487789b1b 0x2c00a80110f05) (w 0x36462d885fc9b1f 0x305a6c9c55d18cd 0x445214d9592fa 0x1741dd4a43802a))) (q (q (w 0x2c00a874880bb 0x36661a08c0a9b2f 0x21da6cdc34103ad 0x10c6384d9d819e) (w 0xe603880388087 0x11d26cfc2e50ccd 0x181413c403f807e 0x368e37984789b43)) (q (w 0xd3a624c5591891 0x369613c8cd303b2 0x369e16d82e10de1 0x11d26d4c2e91005) (w 0x142a6d5c0f70726 0x31fc0a84dad89f2 0x75c31683390d16 0xd046074daf964a))))))) (q (q (q (q (q (q (w 0x36c6067888a981f 0x19ac3e683e709e1 0x36d606788829b67 0x143a607cc0f1b5d) (w 0x21c04f4daf8b06 0x36e64ff897a9b6f 0x36ee11b824303ad 0x4e403a811b03ad)) (q (w 0x75a6dec9ff027a 0x27f219ac33b066a 0x7c43394dbf8332 0x370e30d8ad49b83) (w 0x3716170817104f1 0x365a6e3cd311b71 0x446c54d978022 0x8c17089509b17))) (q (q (w 0x33261bc8cc892a3 0x2bd64ff8af503ad 0x236c6e4c2050331 0x36ac34f4dcb988e) (w 0x35826e6c0c3019a 0x21b26b0c0c3019a 0xb5c0eb4dcf931a 0x33661b98cd89ba3)) (q (w 0x374e06180cd0d3d 0x336422c4dd588b2 0x37661ad8cd89baf 0x19f26edc3d90765) (w 0xb4c6614ddd8b76 0x95a661c63518e6 0x79413c4ddf8be2 0x19f42f1834e9bc3)))) (q (q (q (w 0xb943308a971a72 0x10942784de38c82 0xcd43ae81d69bcb 0x37a659f834e9bcf) (w 0x30326f5c5bb0bd5 0x1efc29f82d30676 0x37b634b8d7a981b 0x116422a80c501a6)) (q (w 0x37c623c87429bdf 0x2edc2b1859319c5 0x1ad438f832499c7 0x37d60f081789be7) (w 0x1da26fbcb8106ad 0x1da658a84b505da 0x37e607f80f911bd 0x157c650cca10a85))) (q (q (w 0x37f6169853e9bf7 0x206a6ffc7350771 0x262460b4e018192 0x2626442880112f2) (w 0x2d32701c0f10d39 0x18c3ef4e0587b6 0x31fc0a747df86e2 0xab4152888c9c0f)) (q (w 0x382e03187fa9c13 0x359c5038dcd08b1 0x10dc3878715131a 0x38362e4853e9b9b) (w 0x1eaa707c89508b1 0x231a708c427085a 0x1eba463c1d71452 0x10c427a4e13956a))))) (q (q (q (q (w 0x385e3da87669c2b 0xfdc2008bb917e1 0x2fc25dccbf707f6 0x55c40d4bdb97b6) (w 0x386e26b87aa9c33 0x379270ec3771699 0x13646d94e1f89ae 0x36545194e218c96)) (q (w 0x281c6af4d95886e 0x1c544c686c11c47 0xd8469f4e258e1e 0x2cc60328b3086c3) (w 0x2f96201838d17c9 0x34fe2c985630a31 0x542713c5a103ad 0x386445f4e298426))) (q (q (w 0x294e5298a909c57 0x38b62af85d11761 0x294a463c303118d 0x1d6c4e3878f0fb2) (w 0x305a717ca330b06 0xecc399894b01e6 0x1462718c4370722 0x14fa719c51b1926)) (q (w 0x38de33e8e358b62 0x38e6584828d19cd 0x2fc25a5cb4b0529 0xe4422c87551296) (w 0x2b5271dc43706e2 0xf1271ec295062a 0x2cfc6f54dd59baa 0x39066e983c49c7f)))) (q (q (q (w 0x1f02721cc890331 0x254a3e0c75f0c12 0x30ba722cc1713be 0x36ac33e80610b76) (w 0x1b0c4a58969021a 0x391e079875f0eaa 0x1c2a724cce90ed5 0x3cc14d8d2b032a)) (q (w 0xa643028e468e17 0x3cc18e88e3052a 0x324a723c75f0e2e 0x324e28d8519006a) (w 0xa6e1cb81950535 0x1924130821f16b9 0x392e5bc8b08843f 0x2fc2598c2411661))) (q (q (w 0xf7c5f44e4d8716 0x64c2974e4f86ee 0x1624676452f8b6e 0x256c6e682988b6f) (w 0x632676c0f3063a 0x2b7c60b4e51800a 0x359a729c8851002 0xa6c03087630d3e)) (q (w 0x10dc4428e53182e 0x256c6e688db01e6 0x1c5c4714d67863a 0x305c14d876b19b2) (w 0x14f214dc0f3086e 0x37ec509819f0bba 0x26fc22a4dcd8c4e 0x116400d8894937f)))))) (q (q (q (q (q (w 0x3956104867c912b 0x11ac5b9c44f16e5 0xc744218e57897e 0x10dc72384589cb3) (w 0xabc72c88be9cb7 0xacc70488a701e6 0x32266448c2e9cb3 0x24dc235844f1ac9)) (q (w 0xfe42f54e5d8566 0x396472e43f98bde 0x28cc4be8daa9cb3 0x1f04285497d886e) (w 0x253469947c188aa 0x10dc5fb894d871a 0x397e0ac87fa9cbb 0x3986086801d08b1))) (q (q (w 0x6fe0df81bd0149 0x2b7a51cc4fd1471 0x2fc2731cdab0726 0xf141c68adf95be) (w 0x42c21b8e631ba6 0x399622984af0966 0x3992733c03d185d 0x3964704887705aa)) (q (w 0x25340308dec9cd3 0x31e4471810d1b56 0x1d5438b86c31296 0x10dc1b88ad90ebe) (w 0xb54734888301e6 0x37b672c8e0910ee 0x1f040cc81c302e9 0x1e3c36f86e50532)))) (q (q (q (w 0x1d7c3ad869d0e2e 0xdc46ca8a3312fa 0x30c06687c1886e 0x21dc07982d512fb) (w 0x1f02734ce591c12 0x1b0c471810d00c2 0x39a422b875f0e2e 0x3cc16a84371bda)) (q (w 0x39644418e0910ee 0x19340088dcc8f83 0x10c421387cd0c2e 0x5642788dc70fda) (w 0x371e2af888f104e 0xf541ec8e31110a 0x12fc24b894d169a 0x21dc23582d5086e))) (q (q (w 0x223415a88791c12 0x114c72c80c9146a 0x1c5c2c08b4a9bdb 0x31e43b589730f12) (w 0x2d2e079893f1086 0x382443b84531bda 0x37b672c87c11106 0x2d3414a86091c9d)) (q (w 0x1d7c24b894d0e2e 0xdc456c81571696 0x37b444180f3086e 0x21e4704887705aa) (w 0x396444687c1056a 0x25f6079897c9697 0x181444889531c8d 0x304414a888b1c42))))) (q (q (q (q (w 0x1d543f6871712d2 0x115c0ac84bf0ebe 0x223c5a5897d15a2 0x3cc16a84370f82) (w 0xad443c8e0910ee 0x1f0672c8883111a 0x2ee42f48e17127d 0x26242e2888b0b06)) (q (w 0x12cc25784f10836 0x224426c80f3086e 0x38bc569497d8b62 0x16c421b83711312) (w 0x2f7c345888f12fa 0xc5418e889109b2 0x3cc16a88830f82 0xad443c8e0910ee))) (q (q (w 0x39323e0ce59111a 0x1d544becac51296 0x10dc72e84591ace 0x32246c14989911a) (w 0xebc66c84c301aa 0x1e6c3da810d00be 0x2fc43b587670d86 0x10dc4c483731ae2)) (q (w 0x3560c7850101e6 0x222c372870b1c85 0xea41d78c110d3a 0x13643f6806100be) (w 0x1ebc0ac810d08b2 0x224439286bb0eaa 0x182406a895b18f2 0x38944718299052a)))) (q (q (q (w 0x12cc07984371cca 0xe144f540d5895e 0x35342168cb90753 0x1c2e0ac87ec875f) (w 0x185c32883af875e 0x189456a84d909e2 0x35418a831d1122 0x356446844f0cb2)) (q (w 0x1ee42f481a31c69 0x13f439d888b1b9a 0x394c1de8c11084e 0x11ac0ac810b0fda) (w 0x13bc31c84f10aca 0x21e407984370cea 0x27fa4c4c88d056a 0x25ec5ef89e50442))) (q (q (w 0xf644c488910c4a 0x125c4a68b4d07be 0x223c4138437097e 0x21e43e0856501aa) (w 0xb5443b888d056a 0x39640648a351c12 0x30d44ff445388a6 0x210c448894d92f6)) (q (w 0x3cc4138a3508a6 0x1f042b280d5111e 0x21dc44682b510f2 0x114e72c8e0905aa) (w 0xa543028e451cb5 0x3894569c0f3086e 0x5643f68c111116 0x2d325a5c4bf01e6)))))))) (q (q (q (q (q (q (q (w 0x130c5a5836d02ae 0x31ea5a5c49701aa 0x2f7c4f28bb98442 0x2244644c6250c96) (w 0x223c41384bf1696 0x2c925a5c88d01aa 0x18942d084d9186a 0x2d2c421889112e6)) (q (w 0x223c079882708a6 0x21e43e0856501aa 0x382416a8877056a 0x2b52229ce59111a) (w 0x360e3128b4b8c96 0x114c18a831d1122 0x21dc16a80d5111e 0x159415a88791c12))) (q (q (w 0x35672c888d0f82 0x359c3aa818f12f9 0x223421b845519da 0x37ec01d8dd288a7) (w 0x16040d8862714a2 0x221427e8bcb0a36 0xdac1b6829b078a 0xb5421b864108a6)) (q (w 0x1f042b282b510f2 0x130426180d5111a 0x382443b80f31086 0xe12229c46b1cb2) (w 0x145c28c83e50306 0x25f62b2866b0c2e 0x2fc458cc05f1631 0x16044c48d7119b2)))) (q (q (q (w 0x30c278841b12fa 0x130c3e082d5086e 0x3cc42184bf0982 0x223c2278e0910ee) (w 0x262672c888d08a6 0x1c5c3f68ad316c1 0x12fc22d875f02b2 0x115a569c0f31086)) (q (w 0xdac14d8d851c8e 0xad443c82d5086e 0x35444687c10a02 0x3cc42184c10986) (w 0x39642298e0910ee 0xb544c48ad31312 0xad443c8e0910ee 0xa6e06a8e59111a))) (q (q (w 0x63c1c58ac51001 0x1c5c4a5829917e2 0x114e079875f0eaa 0x262644584310e15) (w 0x27ac30b84fd1541 0x1c2c550c42d084e 0x13c444889890bc2 0x114c32c845506d6)) (q (w 0x22442b2843709b2 0x36e2385c2b510f2 0x262644b89e50442 0x28d426c870b111e) (w 0x22344488625104e 0x10dc14d845308ae 0x39647048877111a 0x13c206ac0d50f82))))) (q (q (q (q (w 0x185c26c844f075e 0x192c3e085650ca2 0x2244312831515aa 0x382443b80d5063a) (w 0x396444682b510f2 0xa6e5bd8b2481ab 0x1eaa1d7c5cf1a91 0x26fa385c4cb09aa)) (q (w 0x15e470647c186e2 0x26fe30b864f03ae 0x1c5c3cd8cef0529 0x2b4e60b876b0ece) (w 0x1d843b1898d1079 0x13e41b88437182e 0x116413a850a8ec3 0x9d64c6878b0e86))) (q (q (w 0x26345038dab1bdd 0x210c38787150986 0x142e12d831d052a 0xe344d089df1439) (w 0x10dc285483d8986 0x287618f8de88a17 0x9fc6b481730f0e 0x1c9c3f0875f0d56)) (q (w 0x354a5b0c91508b2 0x141c1fa8393018a 0x1e343da847508b2 0x1f543eb894b1326) (w 0x2bbc3b081730f9e 0x2ab4259837112ae 0x355a4abc4370b06 0x271c3d8847507ea)))) (q (q (q (w 0x1e243c8878b1296 0x2fa428380c501a6 0x2ab425989570c02 0x3162c1843706e2) (w 0x4324abc2291bd5 0x2dee0788aad80be 0xdc448a8b610d7a 0x262c66d4ced886e)) (q (w 0x3524c5c31d128e 0x16c412b4d49819e 0x355e1c888209aa7 0x11644e082730ea9) (w 0x130c1ca8bd884e7 0x359e69283c49383 0x130c4a785b71765 0x348c3b1831f0632))) (q (q (w 0x35c63208c171c8a 0x336a6c2c5e31765 0xc746f4c0f31c4a 0x2ecc1b58bbc9bd7) (w 0x23fc172894f1a36 0xb943b587630d56 0x31fc34748ff819e 0x305c1db4bbd82a2)) (q (w 0x13043a18a070e82 0x1c3c38a836d0986 0x10dc14a850b1086 0x142e18e864104b6) (w 0x369639586ab1b49 0x37bc50784af19b1 0x20f46d2875f0fb6 0xc7428580f701ea)))))) (q (q (q (q (q (w 0x3d612d82e5086e 0x357a285c2710571 0x1c244a586c1138e 0x357e4a3883d8e02) (w 0x2eca6f6cccd0b59 0xdac2c08459146e 0x43251bc51b0a32 0x13f451b4def8d7a)) (q (w 0x35c413f889f02da 0xb541728437107a 0x35c651e84af0c82 0x1a5c68d80611bfd) (w 0x348c2618d7b19b2 0x12bc32082e50722 0x271c6eb4dff947a 0x9fc38087090806))) (q (q (w 0x227c27e8a3702da 0x35c407680f11bfe 0x3d46ce8a3d095e 0xb942808271086e) (w 0x35c632082d501aa 0x33c6afc0f31abd 0xab46f588a89baf 0x2c226f5c939019e)) (q (w 0xf45364ac39586 0x9ea584c3931cc6 0x1e5c35580430c12 0x37fe22c88610ebe) (w 0xa5a6d2cda50fd1 0x31a433e4e17831e 0x1f3c69e87e7152e 0x1d8c50384c30982)))) (q (q (q (w 0x305c6918391156a 0x38be32084370b66 0x2f9e2d9839117cd 0x4343798df10d79) (w 0x336a6f8c32305d6 0x31a466d4e318e2e 0x12cc25787170806 0x38d6175875f0eaa)) (q (w 0x160c0628a1114a2 0x33c45684370a02 0x13ec09e4e438c82 0x12cc25789ac9c9b) (w 0x294471a84589c9f 0x10dc2c18371018a 0x37ba062c641019e 0x70423c805b0e86))) (q (q (w 0x63c175816d0de6 0x251c10583210646 0x20f42ac8cdb052e 0x2464062890d1c4a) (w 0x237406784371c5e 0x37be06a825b0c82 0x1b6c0bc80231129 0x81419348958d66)) (q (w 0x38d666d8297064f 0x1bc25b4cb690b21 0x180438d4e538dae 0x1c6e69183911276) (w 0x1d846ca865b0a0d 0x1d8c3c584f906e2 0xe1272cc437182e 0xce43ae4e5b8856))))) (q (q (q (q (w 0x39760d985fc8ebb 0x13343d5842d1cbd 0x124c27a84ef18de 0x399619d82a29cc7) (w 0x398a734c33f114d 0x39ae2358e63889e 0x10ac27a4e6d917e 0x133426b87ab1cdf)) (q (w 0x113c235849309de 0xa540318df09ce3 0x389415f87fb128e 0x38bc4d1824b107a) (w 0x237421b8def018a 0x96c32080cf109e 0xaa445380f301aa 0x11ac2278d65126e))) (q (q (w 0x39c44978e6d126a 0x37fa6f7c2ad018b 0x130c66c8d7b0dc6 0x305c54d847101e2) (w 0x35406784370722 0xe2c5da4df1895e 0x38346fd85431a06 0x2ed6313856708d6)) (q (w 0x227c27e8a370362 0x3d444e88ff1be2 0x10dc1728a3d19da 0x33c32082d50ace) (w 0x18c67440f581aa 0x1b4c49f815b0ed6 0xbac19186b51966 0x38944a38cdb05be)))) (q (q (q (w 0x33c25984b5107a 0x13dc0c78bb491ff 0x1c5c4a587bd052e 0x115c45b875f0eaa) (w 0x308412d88ff16ea 0xb5421b80f51126 0x35406280cf0c82 0xb946af40f59bde)) (q (w 0x230c45580cf11ff 0x3d606a8def01ea 0xab40ac8d4d0fdd 0x35406780c51abe) (w 0x38d251bc0d505ca 0x3cc6eb82eb1c4a 0x33c51b889304b6 0x19d406280d5055a))) (q (q (w 0x37ac06240f581ea 0x30443fe4a3781aa 0x230451b84d902b2 0x182462640f581ea) (w 0x28de2c1837117d2 0x10dc51b8dd71149 0x28de06a82e5019e 0xd45dac11d026d)) (q (w 0x10b41c280311972 0x13c40ac87ef1542 0x35c440388ab09b2 0x229444e85651562) (w 0xb94062844f1bae 0x390a51bca3701aa 0x2b8c5f84ab181e6 0x157c38b894b052e))))))) (q (q (q (q (q (q (w 0x22dc3af875509ee 0xdc472c8a1117d2 0x3cc12d80cf086e 0x2ac446186250a02) (w 0x224c45e80c50b06 0x3546f780f5146e 0xa5c10288949563 0xb7c175820b19b6)) (q (w 0x2ac46eb883d1c4a 0x28dc449825b01e6 0x33c07a84371bde 0x181467640f581aa) (w 0x22560678437189a 0x11643af83491c61 0x33c21b83711bae 0x38941a48cda946f))) (q (q (w 0x22a40798ab19bae 0x33c07a88c1055a 0xc9a07ac0c501aa 0x157c48b432785d6) (w 0x189c6fd4be98ace 0x31415a80f499d3 0x3d61c58d52818b 0x2d3239bc7370bd1)) (q (w 0x33b622c845706da 0x9ec13e82e102f1 0x116470e84569a07 0x354e4dc898d1846) (w 0x11d2664c3771991 0x308c22c84570ede 0x1c544dc898d140e 0x96c21b82950e1e)))) (q (q (q (w 0x308e619893e8edf 0x1824302827316c1 0x97e12f8cc904e7 0xf14376858512ad) (w 0x1aac424869f0d2e 0x31343af82e105b6 0x4325b0ccc908b2 0x3c435e8763007e)) (q (w 0x30ce34e8d38807f 0x33c13d895114c1 0x107c0308d6692a3 0x1d6c39c83b30772) (w 0x3b421b8cd908b2 0x31360ab8e0494c3 0x10dc49f8dcf0ec5 0x2d82664c0d5019e))) (q (q (w 0x97e12f8d530f62 0x34943b981570979 0x10dc22c845706f2 0xd1c2f644bd819e) (w 0x1ed413d8bd5198a 0x1d6c355894b12d2 0xefc25e875f0eaa 0x3b4078825f0b72)) (q (w 0x31432c80cf1992 0x83a1a3c43701aa 0x34e41ff819b0452 0x35a423889e70de2) (w 0x1a7435587650dc2 0xde43f487e30d2a 0x181412e82730cf6 0x97c1df85b9068e))))) (q (q (q (q (w 0x33c0628659086e 0x3c407680f301aa 0x30cc33f419b9992 0x1aac4b48d691092) (w 0x33c6b5875f0eaa 0x83e32380f101da 0x66c107837104e5 0x33c21b8cc901e2)) (q (w 0xaa445f419b81aa 0x6541cb8a6c841f 0xd1e18b8d8684bf 0x18b42e8834114f1) (w 0x130418e876e877f 0x2edc30b8d3e87ff 0x1dbe119887c897b 0x187c1358e0d03ad))) (q (q (w 0x279e31a83350546 0x1934212842b1069 0x2edc25e87c519c6 0x1dac3558946897b) (w 0x96c49f8c230692 0x39ac107434981e6 0x1f1618a8a1a841f 0x4ac16081e105dd)) (q (w 0xa5c4a3820b040a 0x308c3b587170d56 0x3cc72b893f15a2 0x196410788a704b6) (w 0x39ac06a80cf018a 0xffa107c2ad0257 0x27fc5b842c181e6 0x316a41ac73f05df)))) (q (q (q (w 0x107c5a64a1b8e2e 0x1c6e2d9871a95a3 0x36325a6c2ad113d 0x28fa5b0c10d00c6) (w 0x263422c836b1afe 0x30443f74b719372 0x33641dc806317ab 0xfc5b080ed08de)) (q (w 0x22945b886bd0e6a 0x4ac21b82ad05aa 0x130c25f8d49018a 0x11625b0c0d50982) (w 0x1d8c4c6866d189a 0x30ce21b8c170d5a 0x31c430484f91a05 0x18434e86df0dca))) (q (q (w 0x1aac3ca87390772 0x11643af87550eb6 0xab416a4c4d99b2 0x3541608b6098e3) (w 0x4ac6388d490cb2 0x55c4034b61818a 0xe2c39f82ef18e3 0x20ac5b8876308e2)) (q (w 0x2d341568627114a 0xbbe1a4843717d2 0x1d8c1568b711149 0xd24177839108e2) (w 0x31406a843716c2 0xd225b0cd490256 0xd342f742c18582 0x13c42c0841b16e3)))))) (q (q (q (q (q (w 0xb643ad87b50ce6 0x10dc1b8889508b2 0x3146a48b61097e 0x1fba5f4c2d501aa) (w 0x105c0318b9d014a 0x6d40d9819f0bba 0x11bc562853d021a 0x13f42af86270716)) (q (w 0x33145308474998b 0x2634361894b007e 0x178421b875f0eaa 0x9fa662c12b05aa) (w 0xb8c0b68d25107a 0xdcc702851b078a 0x116422b836b06da 0x2fa444e84fd198a))) (q (q (w 0x83c16a889f0abe 0x130c33a8659086e 0x4ac6a48b610982 0x2ca2171c0d5018a) (w 0x3c4626866d0eae 0xb8c1c88c3301da 0x35421b84c30982 0x2d846a480c50cb2)) (q (w 0x1934185866e85c7 0x15400881d512ba 0x33a41ce82d30442 0x167c0d88ac50a7e) (w 0xdac5e5851b0b42 0x189c21b846b08b2 0x542336c4fd0abe 0x1a0426b8417062a)))) (q (q (q (w 0x14f40d185b11b9a 0x11c4074838b158a 0x1d544a58969127e 0x157c44e84fd0cda) (w 0xb5444f819b0c4e 0x11ac171871b041e 0x31406a8271086e 0x352433a83450256)) (q (w 0x3520cdcb610bc2 0x352406286590582 0x66e0cd828b05aa 0x1d8c31f878b16a1) (w 0xdc421b8c170ec2 0x18fc5a8420f89f2 0x229213ac78b04ea 0x2d3415688ab1a96))) (q (q (w 0x225c6988c7a8583 0x20ac44f864b05c7 0x10a3abccc71156 0x3c434e87970dca) (w 0x83c0b9827501da 0x10dc5f0837109f2 0x22aa107c391019e 0x9d616082ad09b2)) (q (w 0xab445584d90ead 0x30d463d8ad48583 0x22ac41586250c96 0x66c062812b055a) (w 0x4ae4ff866e818b 0x2ac20cdc99b04f5 0x3143abc0f3019e 0x34fc42540c581aa))))) (q (q (q (q (w 0x1aac34c476182ca 0x10dc239876b0cde 0x185c0b68a688d33 0x1d8c337820b131a) (w 0x305c45a898f107a 0xb6406784371c76 0xab44498c211bae 0x6624c7c0d5056a)) (q (w 0x82c19083231a16 0x1c5c3558cdb052e 0xdc45088b090ebe 0x96c06784370a02) (w 0x141c24a699bae 0x31244fc8ce91563 0x82c14b816d031e 0x20f471284fd15ab))) (q (q (w 0x22dc2af8a69116a 0x33c235844f131e 0xab4449825b1842 0x1a224c7c0d5056a) (w 0x12fc534c6851772 0x230c32586250d32 0x20bc4498c21131e 0x263e06a82b5055a)) (q (w 0x53212fc0f704bd 0xe2c5364b298652 0x2d3629f853d031e 0x225a5a8c2d91351) (w 0x225e3258687082a 0x2b125b0cc9f170d 0x2ee62ee8a13043a 0x82c22c850310cd)))) (q (q (q (w 0x281c3a386ab131a 0x24fc31f876b0ec6 0x10dc079825b0d32 0x9141ab4503819e) (w 0x2fa6194835697c3 0x34ba61ac2b110b1 0xc84191819902e2 0x1aac66d82970416)) (q (w 0x1164584875f0e2e 0x3cc067843706e2 0x33ec105419984b6 0x219c41e84fd0b26) (w 0x156c42d80f30332 0x24fa584c521019e 0x63c5624c4d9c92 0x8745ce4cc58716))) (q (q (w 0xe2c2788ac50a7a 0x43435d894b08ea 0x13f40678675086e 0xc8c1b087469993) (w 0x140431f8a07007a 0x24fc6268a2b1846 0x33c21b85030d32 0x57201ec25b01e6)) (q (w 0x184190832303c2 0x155c6648cdb0416 0x6644338e25107a 0x3cc01e84bf1bae) (w 0x2c2429080cf10b6 0x392460b403d8556 0x193c18a8be08333 0x18c3378cdb0fd6)))))))))) (q (q (q (q (q (w 0x375c0cc82d91c4a 0x21a4411885b01e6 0xaac01e80cf086e 0xd8610c8e0c807b) (w 0xf64c7803d1869 0x140e12d883d0335 0x263c067885b01e6 0x30d401e862b0c1e)) (q (w 0x1894656403d931e 0xf4584c8750c96 0xf64c7885d131e 0x21aa4c7cbeb1215) (w 0xf601e88b9056a 0x21e25f0c54f116d 0xeb45f84a5594aa 0x1d54361894b021a))) (q (q (w 0xdc422c8beb8ebe 0x10dc067885b01e6 0x85c2c982d2986b 0x5b41ab8ac50a32) (w 0xa5c1058315031e 0x20f45a682d919b6 0x3cc6eb84fd1c4a 0x21a442d886704b6)) (q (w 0x10dc42c80cf186a 0x152415582b50562 0x250a5a6c675007a 0xa5c3b1863f0a46) (w 0x389441e8c170336 0x216c067825b01e6 0xac421b8b4d10b2 0x66e01e82ab056a)))) (q (q (q (w 0x2c2252eca5d0219 0x28420cdc19b056a 0x224c61080cf17d6 0x217415982ad10f2) (w 0x2b52508c4370a02 0x11ac2278e25107a 0x308412d80cf09fa 0xacc15688791126)) (q (w 0x152450888b510ba 0x375a56ac19b007a 0xab443c889316a2 0x153c42e88bd0566) (w 0x284445a8ad5116e 0x21a20cdc03d0336 0x325a45ac627056a 0x19dc29485231286))) (q (q (w 0x1a647128cdb052e 0x216407980cf04b6 0xac415a887510b6 0x18ac312860f086e) (w 0xf60cd803d116a 0x140a0f8c1f10311 0x21741598879019e 0xf444980f30c1e)) (q (w 0x75a01ec19b0c56 0x1544497408d811a 0x1dbc1ab419b921a 0x19de2e88c8c8a07) (w 0x243234cc5d10a7d 0x37f42a1476f8a3e 0x308c18a8502916b 0x229c079825b1cae))))) (q (q (q (q (w 0x19da508c84f0552 0x19de58982ff0656 0xb641548dd7114d 0x2b5601e82fb111a) (w 0x251a584c3291bed 0x1b6c5a6c20b1bea 0x2fae4a1888696a3 0x2842610cdd71105)) (q (w 0x2234438803d15aa 0x31145c04a11807a 0x21c41578a1095ab 0x93c2ff4a11807a) (w 0x308e07481529703 0x18b40eb85790d31 0x30d62cc85fe8d33 0xf601e8a11117d))) (q (q (w 0x19cc508c59b03ad 0x19bc30b864f16c6 0x279c07f8a12988b 0x27fc0d28e1f04ae) (w 0x14640f585fe989b 0x63c07a41eb98da 0x323619c8d9a81eb 0x185c3278b6303ad)) (q (w 0xc242e48c4c992f 0xcd40a84c4d93fe 0x33660ab88029993 0x208c2358c45189a) (w 0x15341074cfb807a 0x21a42ad8cfa841f 0x217c145862b041e 0x83c51b885a841f)))) (q (w 0x219a107c859007a 0x2f22107c20f0a82 0x83c4384a378aaa 0x2b9e5738bec841f) (w 0x29c050821504a5 0x42b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,959366236432547868),(18,129659803073003585993244677),(19,936845489248256133),(22,103364630364293),(23,98967322140813),(28,59243416400319521383055493),(30,139094060081216),(31,1873545279245025287),(33,886453928013460644046087569431),(34,9408924972660920287408),(37,9076843046387410083975),(39,9408875406123427233942),(44,7305658333200229924999),(46,12101532530699875262471),(61,846771848238760069),(70,837764099563708551),(73,8191282194922742087814),(84,314474553079777614694311190581),(85,1270064574820999191),(86,130869245464505973024653331),(92,100067639189659),(94,118209647976595),(98,6235476935654773530689),(106,6235476935654773530676),(122,1044962114592628775),(143,1126021967331434643),(149,1139548156356477085),(160,1004389038701052044),(174,32040223829836485148057604),(175,76775681939149551442460846),(176,116561924366501),(177,1139543212446818480),(186,1315079681447600132),(187,1315106070263595045),(188,1315106069726666756),(196,810742502202318980),(197,8412562066711552172180),(198,1026919682631049348),(203,32038674285319895036256262),(204,3800421137433202163720),(205,136355549839465),(213,819750800968704134),(214,881516070503235683983752314957),(215,1035927981531652230),(223,1049453073729200270),(228,1806001728584532012),(232,72846562326915467196104877),(235,102266259734690),(245,596758434119231254397359390888),(247,130305081458861),(248,851279296895164548),(249,61147003104703472210774084460294307868),(256,886458763716739078921877053478),(259,1396146124410445839),(261,1387155418165714980),(263,9335137967774550909013),(266,594274090083926928477748560008),(268,106115489980583),(269,115465033918169381509677135),(271,38387453497858540018556983),(286,77077913146324988097437841),(290,869296994543485073),(292,69823657410009289765077124),(298,1080969475564830864),(299,1071984270166769830),(303,3800421137435417001991),(311,837769598330101906),(313,11601851327383811903033294147422178917572103274502),(314,76473745330351616432062518),(333,9408947495606255190178),(352,9335173990521437470774),(354,126941712344346214680379418),(361,1144046262788087982),(362,1491011),(369,77078356178969069197443234),(375,344407130973363082948488240463166065516564),(376,869298643609600157),(385,851279847053607069),(386,1139514621721690274),(391,1135012671898681500),(392,1135011022027219100),(393,314474553079800153585719427120),(403,311998672742776795077575876647),(404,106115691282594),(405,1148524020670759074),(408,115465033918152339079282710),(410,105015642783906),(411,1148522920622260386),(414,4685981958110806671377),(417,76774980764688875326193806),(419,14905446628856175190060),(420,3468379745758583644213),(428,62871780360216891752513671),(432,609139345669368582631067189423),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(445,11953940565911115702276),(450,116561924366468),(451,125358017388676),(452,125358554259588),(464,14362927238),(465,126457663250566),(468,623994323909329235074583462020),(471,1148557008704356559),(475,218259904036963),(479,140204712976559),(482,15053020595190753755202),(484,923326993851793540),(486,932334193106534532),(488,986377388634980484),(489,119860593524899),(494,14020088513049064480837),(497,128452353245149422426816524),(506,13577312604388730724423),(508,13577312604388730724400),(510,123315119627687931564097602),(511,1416266117774885343455137113370136298226106388),(513,1860056472676393039),(514,128452427041132916653998094),(519,14362927271),(549,140200685781134),(550,981902380739747986),(553,6916918238202428126605219862077492),(572,224307217989731),(576,999917878962077846),(579,314474553079800153584981114928),(591,1531276106215890964),(594,124826092304153396034289690),(596,1130525566757953671),(598,7674768869354344947848),(606,76473450452698703169134748),(637,138554573168781),(639,15436906723),(641,9334921800491338113186),(645,136352328237109),(663,108203030288100962167349295),(668,75264709141079201391853767),(672,9335174030110768922792),(674,1139536614101786781),(700,1040433780048076967),(701,309521886228262374873621823536),(702,77078245480486929828659406),(703,37783433354955438108090450),(712,13429734148748914294828),(718,1139543211574493397),(723,1135039063399366860),(724,1135039063399366828),(725,1080994217999302828),(726,1135039063399170220),(727,1135037413527748780),(731,2535581007852476998544656895000622),(736,13503521126143398363182),(737,13503584176538181550126),(747,1144046262788341966),(748,1144046262788341934),(749,1080995317645164718),(750,1144046262788145326),(751,1144045712428351662),(763,1121518367436087446),(774,1909593318791725106),(778,1071984270166614182),(811,1144052860663316666),(822,31059742332329032814676110655559155062316403957780),(827,9408979015304142626978),(837,140203706269886),(838,1135032458745126981),(840,1751936540138848260),(841,2810165),(842,1769950938648330244),(843,1787965337157812228),(844,631419546256495266526410383522),(845,126033542186047456325828627),(846,1823994134176776196),(847,1842008532686258180),(848,7748447747163028619411),(849,15385147558008749203476),(850,4612100396326377136148),(851,1062178850868946647605405974547),(852,562996686222671901),(853,3547445),(854,3800443658184345960468),(856,3318029),(857,1751958533056086060),(858,1769972931565568044),(859,128452426897000134244352014),(860,972894631594729629),(863,2695449),(864,3514649),(865,3547417),(866,3186971),(867,3219739),(870,3318043),(871,3350811),(872,3514653),(875,3318049),(876,3350817),(878,3252517),(881,3252519),(883,3350823),(884,126035017979635242799349786),(885,14352044320389790793794),(886,1783483730447679532),(887,14499618272979467206722),(888,1819512527466643500),(889,1842030525603495980),(890,14794766178158820032578),(891,14942340130748496445506),(895,15089941082393800966160),(897,537330359618613449152261136518),(898,1121521662883037248),(901,140204377366732),(902,3383607),(904,3137847),(907,3547447),(908,129661279064764051601522700),(909,38387564205356127059894354),(910,123314344715807602564980802),(913,80273342496875),(917,3547457),(918,3252549),(919,9224493560170953719986),(923,12138466567739165966416),(924,3481929),(925,3514697),(926,3318111),(927,9076883578782177681577),(928,14610298737421724516418),(929,1878068121400131634),(930,1945622115810689074),(931,1927607717301207090),(932,92368775725188),(933,1026900988382969956),(934,954843394345042004),(935,864771401797632064),(936,277330608654923736974124138512),(939,391859901187940405),(940,76171219038349435975631020),(942,1148539963320803478),(944,9335083949867857633392),(946,3449175),(948,37783433354946641343717405),(950,1134987379439861884),(951,9150648037628500541540),(956,1580821747216007212),(957,1080944183911415920),(958,963850593599782998),(960,819735405523927094),(961,1035908187637710950),(962,810728206269186100),(963,51177427936563469212387987540404125700),(965,3416421),(966,3449189),(967,3481957),(970,3383655),(972,3449191),(973,3481959),(979,2271899778577775274351287710793772),(980,2271904730338006202848682145497134),(981,136354073264332),(986,3481969),(987,8560329705973257527462),(990,1860053722890649650),(991,8560329705973257527465),(992,32644834507279763912695890),(993,115759333124481663594061846),(994,106114683756605),(995,1085498367651127501),(996,1769567),(997,139105000071341),(998,1139548160786202828),(1000,14056927951404959334448),(1001,9335133490566424862868),(1006,3137893),(1007,4612194980716322758673),(1017,8892253978219175354504),(1024,1035926876180766772),(1030,119998505593084561080893444),(1040,13208440776058035019846),(1042,1878069770868924493),(1044,77078356133924276226678990),(1046,76473450484245340299215005),(1049,810733703222796349),(1050,5132058769069541985825890868936861),(1052,1139536064345972893),(1054,1391660119317725204),(1056,9335133490564545355924),(1057,38386863152510234679238678),(1059,262468981064678267941168398340),(1060,11363649242107861958661),(1062,1535760461839237140),(1064,139102919237789),(1066,139101979844796),(1072,15384967400829514850324),(1078,1531279404348096532),(1086,1139514071697440930),(1092,126457663250575),(1098,21103644618593711767889082798290993205),(1099,1148557009710866622),(1105,1531279404348096565),(1111,1787965339640979460),(1114,628947897750361596845895303334),(1117,1387212592636117012),(1123,9408654724793481052317),(1125,1148555360442638431),(1126,9408924972659376775344),(1127,1657386792460812336),(1128,609136020754362200886062203014),(1129,137453652074653),(1130,881501563393400308432514744324),(1131,139102919516317),(1132,1108005919353659542),(1133,1396163717401862163),(1135,136349240836228),(1137,170428463505427),(1138,70126147164355531113824388),(1143,32644834507279763577151541),(1151,37782141979267693317365780),(1159,113260906021007),(1162,1878056575655444533),(1168,14430150864),(1170,1148550411634647206),(1172,1531292599561445461),(1174,1540300898462031959),(1181,1540287703718486098),(1182,1720444885033271358),(1183,1540282755446382614),(1184,114860497212369227316109380),(1185,15385134050509878386741),(1186,279807698323500494243930701892),(1187,1387155418501275701),(1188,9408812373322977894598),(1189,3383639),(1190,1148557009911824541),(1191,3416445),(1192,51177306289150289358004946477890289670),(1193,14093884496544566927422),(1194,140203706269907),(1195,111225861386506744799698991),(1196,1396183508611162134),(1197,4686035996358532931639),(1198,918843738142515350),(1199,314473646385412919117069566022),(1200,76473745600617078876430484),(1201,1396149973036736534),(1202,17114833132),(1203,1531274456680013844),(1204,3383679),(1205,3137917),(1206,314474553079800153585719410768),(1207,1387141674136125469),(1208,1387154319325175837),(1209,1062948476562669620),(1210,8744567407048492089396),(1211,16980566252),(1212,13208364209916567396422),(1213,17114833084),(1214,76473745632149423026479273),(1215,1391648023146627120),(1216,12950091770787864870978),(1217,1544781406935744532),(1218,2089176),(1219,3121461),(1220,9408979023552425771165),(1221,38386604889075008240279605),(1222,3416405),(1223,564533302859334660358582976532),(1224,1720444885033402462),(1225,3449173),(1226,25692699239112873404039188),(1227,9076798002144061571207),(1228,115465033918161135642271766),(1229,16980590653),(1230,1720444885033402430),(1231,14093884496543291547703),(1232,14093884498192558989367),(1233,869296994543542434),(1234,136905774579798),(1235,14130714927699797540944),(1236,139104396026044),(1237,9076816013242291151026),(1238,262470492037476332793191841836),(1239,14430150804),(1240,1607853794636169276),(1241,139104999612573),(1242,140204712845502),(1243,14093884491596093440062),(1244,3416373),(1245,139104395829436),(1246,15237433991081509568534),(1247,5132071149981424160061994871103650),(1248,314470019275912684101796749334),(1249,8892267487367984693388),(1250,117110270566547),(1251,3514709),(1252,13208945174268498165830),(1253,16980082797),(1254,1139532766213980314),(1255,1531270607113969684),(1256,314474553079809160784839688240),(1257,999919524336812174),(1258,1391681012522254396),(1259,3121463),(1260,11437553318590417354790),(1261,9076816018191838306482),(1262,1400688211777126460),(1263,3137879),(1264,1724930340168548422),(1265,3449161),(1266,1148557009711120606),(1267,596757225156310956348273868950),(1268,136901479956544),(1269,76171182117838041390874820),(1270,1855551774141546556),(1271,1387141674270367780),(1272,1878131345130995772),(1273,11990861078954968186946),(1274,2793801),(1275,1126021967331868829),(1276,9335097462319832735908),(1277,886458763938104537795170590758),(1278,1396149973036736550),(1279,1139514621251829917),(1280,881516070650823149021578166292),(1281,9224412492627606724791),(1282,3121495),(1283,3514711),(1284,1400667318371532822),(1285,11437553318590417379366),(1286,9335160511064878760114),(1287,1711437685778513980),(1288,9335137999111840972962),(1289,117661570228358),(1290,136902151159862),(1291,136901411995702),(1292,136903560536150),(1293,15975452360722967076886),(1294,115464222261428487545389103),(1295,1531274456680013877),(1296,1085498367650955437),(1297,136904768676053),(1298,136903426220116),(1299,76171219038349435975893196),(1300,1148555905367113890),(1301,28412966863738020437475350),(1302,3468379737511575330854),(1303,14020088513050473668653),(1304,38388006967726499579748405),(1305,1531279404817883218),(1306,98966516178965),(1307,1085497268072390820),(1308,4706091025562391652053492483923988),(1309,1026919676791791668),(1310,563000536660975669),(1311,1026920776303419446),(1312,1531305793096949828),(1313,981897982156111924),(1314,103366643654796),(1315,136904499298368),(1316,136902151143476),(1317,136901277777972),(1318,1711498158918287452),(1319,16712007895),(1320,37783433354950489835978772),(1321,7708197100478707265419444872773700),(1322,136902083084340),(1323,12101573074642400837702),(1324,140202431103133),(1325,8560320698774472466596),(1326,169876023050248),(1327,2924873),(1328,1260136400722344262900770938656172991513264134),(1329,1396161518378606614),(1330,11275468809),(1331,9335097462319832473764),(1332,9408979025753060130978),(1333,70126147096801536703266948),(1334,26297162157928486757777430),(1335,3210102802481504755750),(1336,188022327394323),(1337,136903559659584),(1338,8560320698774472663204),(1339,136903560437846),(1340,1148557009711120574),(1341,118761551708181),(1342,136901345738806),(1343,8560320698775009263749),(1344,117661570228391),(1345,103364630315155),(1346,7674638263315883761806),(1347,1031443076219117701),(1348,1148553160883421371),(1349,136901480054836),(1350,120409140994196),(1351,122055791108238),(1352,14020088513050473963612),(1353,1108007568553975958),(1354,1108009767241474203),(1355,14020088513050473570349),(1356,9298023808193998979227),(1357,188023401275411),(1358,1400652473018236948),(1359,563000536660934709),(1360,42374254149430997343372635979724128401),(1361,136904768807128),(1362,1044961022799618212),(1363,118761551200325),(1364,118761685901511),(1365,1715922041267961924),(1366,153933104447495),(1367,1540298698834763798),(1368,116561924366471),(1369,1085498367650930864),(1370,124825649627337670324174870),(1371,1531292598621872157),(1372,12101573076290661130248),(1373,936845491261546632),(1374,14093884498193834369118),(1375,37782326446705681365180436),(1376,314474553079809160784370073648),(1377,314473646274736963223181312038),(1378,1121523316177813670),(1379,846771848238760081),(1380,1873554624960036872),(1381,314470321470415540720478142508),(1382,9076770979996205965510),(1383,1108005919353659590),(1384,2515298597341651348065471387156508),(1385,272378244514514778272236494870),(1386,76473450452699253461885090),(1387,1062975421308764229),(1388,102767107193236858792738836),(1389,16980082875),(1390,1544804499364626494),(1391,31435281412782840919547912),(1392,8781695141208258961583),(1393,9076843046387409543207),(1394,279807698323500495343442067494),(1395,279807698323500495343643394084),(1396,7748766872050630666602952947974206),(1397,14497276112),(1398,14698610903),(1399,14020088513050473963580),(1400,572019281995890755),(1401,1540347076876484630),(1402,9334836222201068494996),(1403,8855473099851636269140),(1404,1035945576267300947),(1405,1080981565830127687),(1406,104463672131679),(1407,8560320698771720708229),(1408,1477288986652835848),(1409,12101573076290526912520),(1410,13208364209916567281702),(1411,999903582626168977),(1412,8892199941622663053474),(1413,972894631594729605),(1414,1085464276951466120),(1415,122060287893649),(1416,9150557956290641444996),(1417,1139516821281816738),(1418,12544348966810663952413),(1419,9076870068535266418886),(1420,1544791852162007047),(1421,1139548160316448965),(1422,631423777865780788653702004893),(1423,93701159967618915289718806),(1424,1130533264211607716),(1425,1139540463466348708),(1426,9408947485157673500834),(1427,1909596069181636702),(1428,8191223658023996309654),(1429,257522057164172478927826354196),(1430,981897982156210240),(1431,140200686092464),(1432,779215654804922503),(1433,936844941103079560),(1434,140204713058533),(1435,208924121587772),(1436,14020097521898996146236),(1437,1711436584052072507),(1438,136353871487108),(1439,1720444884831576111),(1440,17114833079),(1441,1139542110049312935),(1442,1396146124343336982),(1443,13134568226422474448964),(1444,1139514071965794452),(1445,140204713099454),(1446,93098061459272188503171076),(1447,118211795779732),(1448,117277168147375130702946308),(1449,940942028867007175288410374204),(1450,108312969494662),(1451,74357461157846294518423702),(1452,9076766462650871070886),(1453,1603340298196131908),(1454,1720444884026376251),(1455,1085481321462112396),(1456,4990064567963310287404147288637574),(1457,74357830281905344559374511),(1458,981902380337037398),(1459,1711471770773463132),(1460,277331515939669825596911108140),(1461,9335115446478148223133),(1462,77078097884006443927306402),(1463,12101532542244747280389),(1464,111225344855152482161532989),(1465,136354341765205),(1466,3800443658184346230804),(1467,1026940575633998021),(1468,2941239),(1469,153937466523655),(1470,136903627808916),(1471,1139543210634682525),(1472,8892393620597372166289),(1473,609136625549340423124380074134),(1474,38385793119740276307787798),(1475,609136625549358428175966994566),(1476,13208364209916567371863),(1477,923324245609709713),(1478,631423777865852867689424634001),(1479,923341288241266833),(1480,140204713058509),(1481,936845491261546636),(1482,1085481871150817420),(1483,792713258406576263),(1484,140204444549336),(1485,108211478923908868997890135),(1486,1144046262788169902),(1487,1531292598487629853),(1488,13134644787616005505101),(1489,130307430326404),(1490,1121518367436087431),(1491,13208364209916567396439),(1492,11437445232199360462895),(1493,421967749342159459622661963987299036446724),(1494,13208337187768711651407),(1495,1720444884026400827),(1496,9408961004756541432034),(1497,14020088513050138124341),(1498,120407060545676),(1499,139105000104165),(1500,5152348606011456168061907605504134),(1501,117661771554950),(1502,631424986976148929156377723030),(1503,1612350795918622799),(1504,756687760325156996),(1505,120410819035284),(1506,8892375604550803300525),(1507,1139541013221933168),(1508,1062977070912282788),(1509,1121526065091354820),(1510,100616589467780),(1511,815243902068105350),(1512,1540287703718486038),(1513,140204712665245),(1514,1085489568201228304),(1515,6936846556150277352341345514569732),(1516,272378244514564324466885181462),(1517,257522661627167870579594682406),(1518,314473646385435442613838397520),(1519,1148557009912316094),(1520,1035933474995642432),(1521,1477242807164370961),(1522,38387564205347330027282440),(1523,314470925970277389025893597192),(1524,869298093988085922),(1525,126037158072189611890327607),(1526,13134590746619634556964),(1527,9408979012556504359090),(1528,1540278906820018231),(1529,1540282755446358035),(1530,1387141674270367764),(1531,38085074455495893286748226),(1532,11363757346092111814709),(1533,118761551708293),(1534,923341288241315985),(1535,2089168),(1536,126035018141776923609833493),(1537,9076838537839242788999),(1538,8707908163813707849909),(1539,9335137996365948010660),(1540,1535760461839351828),(1541,1148550411030347951),(1542,345767763420896643920314722378559115280534),(1543,9408920463559774978198),(1544,16175054993),(1545,113812205592726),(1546,1148555360108077278),(1547,1540287703248683030),(1548,70126147164364328817426564),(1549,140203706147006),(1550,140203907473598),(1551,1148518522240155798),(1552,68915412996308195594436663),(1553,999903581216817175),(1554,13134590744420476936269),(1555,139104060186781),(1556,1855516035382657060),(1557,9408839397120100843670),(1558,17114710206),(1559,30830043577577798159613956),(1560,136903493566612),(1561,168797668353040672693616077272978265653268),(1562,9335137996364538552496),(1563,981901280825409620),(1564,1080994217999245484),(1565,14497218655),(1566,136905372786904),(1567,136904701681880),(1568,14497218767),(1569,118761551200403),(1570,626472017708684324440966095010),(1571,1396163716931960851),(1572,1040457421158686884),(1573,139102919516314),(1574,5132046386949029067835938287403165),(1575,140202431103130),(1576,140201759989950),(1577,15385147574503101579341),(1578,1139540462594072772),(1579,1139529467276435661),(1580,11437553318590417354774),(1581,11437553318590417379350),(1582,11437553330685716389941),(1583,13577312605488242237457),(1584,1135039063399170237),(1585,9408911461862038323398),(1586,71939646596776409890603142),(1587,9408924972660920205478),(1588,2576128490155799620174094440783916),(1589,136905708339413),(1590,71335183677961894102401192),(1591,1769679),(1592,100066027642934),(1593,1040457421293019305),(1594,15089819494550180372486),(1595,17114489022),(1596,1860038328989499447),(1597,1139548157497426082),(1598,15385147558008279416877),(1599,131957436235919),(1600,1135012671898681519),(1601,1148536116573946006),(1602,16175055053),(1603,8449563661043385147557),(1604,1148557009912316066),(1605,9335097462319832539309),(1606,140200551743650),(1607,4686022490505305563183),(1608,11474446838077608960055),(1609,8560320698774942154901),(1610,14094316844858177626215),(1611,5132071149981424160061995609325730),(1612,1148554810352263394),(1613,7870515798429769397531877688434732),(1614,8892398122548000759940),(1615,131406002446470),(1616,74357498236005668575559814),(1617,14430150852),(1618,4990047236500344315675665480597638),(1619,8560320698774741164228),(1620,136905372655785),(1621,118761551200339),(1622,140204511772865),(1623,138003005079700),(1624,1720444884026613847),(1625,2576128491667288936085707345477676),(1626,1950094376940568624),(1627,15089936610131060293671),(1628,119860794368133),(1629,1139548160786006189),(1630,124808865546388),(1631,12876304794493026664514),(1632,1747451633954234372),(1633,76775645023141753464930473),(1634,1121523316176773159),(1635,136905774579814),(1636,8191178622027722571918),(1637,16980476083),(1638,130303739011220),(1639,262471399174598936929398964252),(1640,549710667369995814319500083332),(1641,6247229765882061438279230744051718),(1642,864795044384989340),(1643,13503521126143398363185),(1644,11275567169),(1645,1396163717401862197),(1646,9076870068535266394151),(1647,1071983720276615337),(1648,117661570228361),(1649,1139543212245418153),(1650,9076870068535266394247),(1651,14093884498193834369086),(1652,75264155684703894810968198),(1653,75264118773202451481403598),(1654,56494705102120269701302147541570387988),(1655,13208364209916567281715),(1656,888879336213870784220666568769),(1657,12101532543345400348740),(1658,1148555359906750654),(1659,1860038328989442086),(1660,116561924366485),(1662,126045163959114853190877234),(1663,1950141655940522034),(1664,815249400095998013),(1666,103374594950228149008785430),(1667,1121515618052923526),(1668,118761685950597),(1670,13208422760010325221463),(1671,115457101795693092269465647),(1672,74357424408491479600349390),(1673,140204511772855),(1674,1387207095547764772),(1675,1652879341253935148),(1676,18777597050402363529304283675741339692),(1677,1878047778421571637),(1678,14020088513050138288205),(1679,1396214294936739878),(1680,2292182188181463838263381710028846),(1681,38387896287282400838008919),(1682,1842020080779714564),(1683,1711436585125765173),(1684,117661570228375),(1685,11806479219254303899693),(1686,13577312605488242360365),(1688,1148557008704356527),(1689,1477237858758156356),(1690,122060220833975),(1691,32040297616812779986280454),(1692,14905541226988472623148),(1693,945894393560867997995703517246),(1694,15385147574503235821645),(1696,887312491222302853),(1697,13208422760010325221414),(1698,111225344837124888371527727),(1699,1012738319093439253098075930628),(1702,17114734737),(1703,1531279404482338836),(1704,140203907670199),(1706,14020088513049668362285),(1707,13208440776058035019863),(1708,1711436585125773371),(1709,14093884496544365289527),(1710,846853755896435892690528419860),(1712,15089828512196003905557),(1713,8449424029661579591814),(1714,140204377293012),(1716,11363649248705133256724),(1718,6641395388265725198388),(1719,1711436585125814331),(1721,74357498236005667501957255),(1722,227056332455986),(1723,14093884491595489198127),(1724,1148550411634647238),(1725,119688268305299409180672066),(1726,1139516821348941981),(1728,1085497268072390852),(1729,140204713124030),(1730,940872213290266487855325290545),(1732,2150170653798250262905154383044652),(1733,981897982156128310),(1735,1035947774888738918),(1736,1085495067505197167),(1737,9408924972108949561510),(1738,3800484193329906098198),(1739,119860593524904),(1740,140203907596463),(1742,819754093932625941),(1743,14020088505352482988085),(1744,1387176309222187044),(1745,32040297805993102333558828),(1746,63638818702590945100217602004863827974),(1747,14905446628856040955950),(1748,756690507694350397),(1749,1540278906819895303),(1750,13134550211474074664996),(1751,107599010140684363212816420),(1752,1080962874132307989),(1753,1139548160786202846),(1754,1026919677798555669),(1755,792729751416569992),(1756,1148557004878659741),(1757,1085469776657326242),(1758,9334836216703174738065),(1759,767611684168092490135570333702),(1760,139104060022949),(1761,140204242878643),(1762,11363649248705133297709),(1763,2776757236011598632963548804206770406281453620),(1764,1324114369768120326),(1765,93702598165064096694820870),(1768,619027450555899340452879679642),(1769,1842018981268070406),(1770,56494339979131811446129349467662991366),(1771,391859900852396085),(1772,32039855016569794759639046),(1773,12101532537847171039300),(1774,14093884496544566591535),(1775,72846525433434467273851046),(1776,11363685274753373192237),(1777,67133762608537995128238390456628027445),(1778,16175055055),(1779,67102135280663800927461526),(1780,3210116308882340356116),(1782,9298240007366002319508),(1785,32038895686787773938122796),(1788,136351724003460),(1792,136349911523349),(1793,14942254549157745410052),(1795,8855513642150263242906),(1796,12282306612),(1797,16644177929),(1798,74357830281905344559308966),(1799,3136315825084940058632),(1800,136354073288849),(1801,111527465611576749402406934),(1802,16175005841),(1803,1396207697397170198),(1804,16644276289),(1805,136354408906956),(1807,1974479),(1808,140204713050340),(1809,129669839200694831606317076),(1810,1400667318572466196),(1811,9335119980315284979874),(1812,999896435800588430),(1813,16644571292),(1814,9408961000907847622825),(1817,8560320698774942154884),(1818,421971072473048146018559333621012361478166),(1819,7748489605220487460358430080843838),(1820,520010942184180885987145490672198227517491),(1822,93701159985646503375290390),(1823,945897415875457571913424764975),(1824,262470492295739762522475110406),(1826,314473646385412915268443160598),(1827,56660919466156982541667532699672698900),(1829,11474370266987869544486),(1830,9298240007364928577684),(1831,2535563671855448907461402672087084),(1832,1026919682631049351),(1833,1301598570319036460),(1834,14093884496541143916583),(1837,1085484072456200324),(1838,8892402627796626907303),(1839,16644177985),(1840,102769025226775806978719749),(1841,136353803837505),(1842,9076622340865188479126),(1843,30830043577577798159638532),(1844,140204377104438),(1845,136345281011777),(1847,16175005901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19aa129c64f1c4d 0x1bdc69c4cfb8b3e 0x342e0028b609a07 0xefe33783bf13fd) (w 0x29aa697c3e70f99 0x5a4004872f070a 0x94c3394a6b8aae 0x2532129c9ff0cde)) (q (w 0x21d401e8cd91046 0x34be697866a9a7f 0x2b145dc805512b9 0x16943394d498ba6) (w 0x39926a5c9ff03ae 0x35245704d53834a 0x32ec4ff8335034a 0x155c67d866f14d6))) (q (q (w 0x174c07f8bb894d7 0x69419d8ae10546 0x299a19dc5570c4e 0x2982533c5a11b82) (w 0x128c08a4a6181e2 0x1a7407680ad127e 0x21244ab8da70d9a 0xfc33982730b02)) (q (w 0xb6c355894b0f6a 0x1d543ad898d05b2 0xdc422c88950ebe 0xfe01e84370aa2) (w 0xadc19d861b14d5 0x49c01f886704a6 0x19d41a2846b089e 0x21bc42f882310d6)))) (q (q (q (w 0xf466c803d1a7e 0x13045308c32807f 0xe442a7871b0986 0x196421b803f10d2) (w 0x34fc437885f10d6 0x83c42c80cf007a 0x3b62e88ae0807f 0x2daa107c5b51a31)) (q (w 0x9ce31a833516ae 0x354a19dc5cf12a9 0x12ac22644a38c6a 0x280c16b80bb8176) (w 0x25fc13d42d784d6 0x30aa255c25b063a 0x122c68446cd89b6 0x25fe2a88c24912b))) (q (q (w 0x2d8a3b0c16b0ec1 0xd7c4234a038c6a 0x29862a58cf0908f 0x2e0a535c48d19d5) (w 0x98c3534b578c66 0x2afe25a8abe8d4f 0x34822dbc5710b6d 0x15cc1074b638ae2)) (q (w 0x8060c98200841f 0x348a58ec3331639 0x46e54b6b8a9e 0x1c6e2a7871a8003) (w 0x87a5c1c41d17c9 0x152c573421f8642 0x2a862188aa095cf 0x20d20f9c8cf03e5))))) (q (q (q (q (w 0x151441c48358aba 0x20e62a68ba68a8b 0x14f2353c43f0d4d 0x387c6cb48cf880e) (w 0x55c4018b7f10a2 0x109c6cb4b7f807a 0x214433984f10b3e 0x1fac66c8ba7860e)) (q (w 0x210c0ac8867097e 0x10dc72380f310da 0x21bc290831d10be 0x2dfe53e803d16fe) (w 0x19cc4338e45178d 0xc1c4d9886d0c7e 0x55c3b18803131a 0xc7421b80f317e2))) (q (q (w 0x21a41c8803d14fa 0x2dfe01f8d3f16fe 0x2ee601e87571121 0x19bc339864f1421) (w 0x147a5e3c9ff1423 0x15d43a24be5870a 0x336c1ff87170aee 0xc7421b825b0692)) (q (w 0xd26079828b05aa 0x3142a6855104e9 0x153c1604275807a 0x9d444e8b35114a) (w 0xf445588a1018a 0x15c42ba898e84eb 0xab413a42c1818a 0xeb45ad80c484eb)))) (q (q (q (w 0x1d6c4a5878f17e2 0xdc44368e0f0eaa 0x25ea1ffc0f3086e 0x24464888c2105b2) (w 0x20124c7c99b1bad 0x13f47168db902ae 0x209c6b6854f110a 0x192c32c80c5131e)) (q (w 0xf41ff89111772 0x253440b491184ea 0x2ee4488884502ae 0x9d65bf803d04ea) (w 0x211625f815917a9 0xab443b88a505de 0xf406285510a9a 0x25f411b85fe85df))) (q (q (w 0x25362188b809223 0x25f62c981590fde 0x88459984e902a1 0x2b1429f804b00aa) (w 0x189c0cf808719d2 0x94c638404b89fa 0x2a8c0ac87ef0096 0x25f4452854f113e)) (q (w 0x11ac156882b113a 0xbbe177803d018a 0xbbe17782ad1141 0x10dc2a485650581) (w 0x209c41684bc8583 0x6641d88458897b 0x222a0ccc0f3086e 0x220c32c8975097a)))))) (q (q (q (q (q (w 0x12f42f0866c897b 0x220c2298199110a 0xffc18e888701aa 0x10dc32c82ef0692) (w 0x19d401e82c1068a 0x2dfc1598b7f04ea 0x9d62ea87aa8333 0xb060d086351819)) (q (w 0xbbe307861b0545 0xf21a4c4cd1c35 0x379a0ccc1991cd6 0x14c21ffc335160e) (w 0x345c2e1445396f2 0x14c632389ac897b 0x29b2064c0c91005 0x170e0798bdb0c12))) (q (q (w 0x13f42ab85cf1761 0xc1c0c58b488bab 0xfc0cc80bf0192 0x19b621384f08317) (w 0x210c3f584bf174d 0x3cc43a831d02b2 0x66453e80c9007a 0x3220c5c18b007e)) (q (w 0xfc0c5864b1366 0x38a41a1403f8332 0x62e1a484f08193 0x21c21a1c4270f55) (w 0x30f4442403f807e 0x3542a8854d1b62 0x20ae01f8199110e 0x17242fe84e91b8d)))) (q (q (q (w 0x2f1c4168599046e 0x15442a68db1110a 0x19642358db51056 0x152401e8827146a) (w 0x33c01f888701aa 0x25d4488482b8332 0x140422786591b62 0x244651a882704a6)) (q (w 0x56461f804b0fd9 0x94c488854f110a 0x209c06a85491056 0xfc23580cf110e) (w 0xacc0cc8a35007a 0x8a4379482b807e 0x33c44649118456 0xd0a4bac82b0332))) (q (q (w 0x56427687fb07d2 0x4e409e811d0926 0x24dc18e8843097e 0x229c18380f312f6) (w 0x113c23582a51c02 0x20ac01f8199017e 0x365a01ec975007a 0x1334277403f8996)) (q (w 0x20ae18e885a8333 0x7466dd81d10d31 0x17843b085931059 0xc1456d81d68ec3) (w 0x5400583689087 0x185c33749758022 0x71416d8cd292fb 0x263e6268c44838b))))) (q (q (q (q (w 0x206a4cdc635101e 0x55c4cd8c6b131e 0x5cc3c3498f8c6a 0x218a3c3cd6904fe) (w 0x29f6438899b98d6 0x31bc62b81991b2d 0x2b6e431849109ea 0x310a599c03d10e2)) (q (w 0x25f41b04b3581b2 0x19de33b897a86c3 0x21f25a4c5c90bf9 0x259243ec3570472) (w 0x4f23e5c64b0f96 0x2825bfc07101be 0x4fe08e813f1972 0x75a5c0c08902a1))) (q (q (w 0x128c16942138426 0x25f430d853f0f7e 0x2e9e0d086350cde 0x185c27e842d0f99) (w 0xb065a082c109e2 0x27fc03b82351725 0x10b40ab881b1773 0x5643fd82c10692)) (q (w 0x101c2a342c1974e 0x16943d584f1173a 0x193417784a3066a 0x19bc4be86730c36) (w 0x2e765a0884f0c6a 0x193c1a484a31a95 0x213c3378b9d0c36 0x6fc2168348973b)))) (q (q (q (w 0x11ac4c741bf87fe 0xf415688bf109e 0x2d0442782c0931f 0x18d465242c1855a) (w 0x37c70c4ba78342 0x13f43e6837f08ce 0x37e45d386170c3a 0x11ac4c782c101fe)) (q (w 0xf415688f3117e 0x37e406f88408583 0x23cc0ab881b173a 0x107c2f4498f807a) (w 0x21c42781be973b 0x1c4033809e837f 0x8d404381bf1bf2 0x55c40d89ff0612))) (q (q (w 0x15644c781590ff6 0x213c0d082c10aba 0x31aa0dfc2ad117e 0x263e31382c18abe) (w 0xf40df88a71132 0xad445341bf9666 0x6fe59981bf0552 0x29fa599c4df1485)) (q (w 0x1efa5d3c4fd0306 0x119a5eac36906ca 0x25740a483eb025e 0x185466587bf0446) (w 0xcd4251861f0c42 0x128e0d0830913fe 0x2f1c12784311691 0x4fe038813e8c2b))))))) (q (q (q (q (q (q (w 0x16141b7841f0e31 0xf142c28b9c8e33 0x25fc3a047bf9962 0x2576239880d087a) (w 0xb8a5a4c3e5070d 0xb8e325862d09b2 0x2e7619b826b0545 0x30ba5edc25d04f5)) (q (w 0x3d44cc4c0d887e 0x308606c87849333 0xae2541c0d91505 0x189c6354c258abe) (w 0xa2c61282b91857 0x109c61b4c25837e 0x32cc27883d51867 0x19344cf8ddd097e))) (q (q (w 0xb6c0f0866f0c7e 0xb5413d827d05b2 0xf4476825b0516 0x1fa430a88f1063a) (w 0x1c3c38b880f1372 0x1fd42af8c5b02ae 0x309447988b1106e 0xf4079810d00c6)) (q (w 0x263c45842db837e 0x1c3462d8c25917e 0x3cc01e82db0d76 0xc8c60642db837e) (w 0x252c63c89bd08e6 0x3036079828b05aa 0x1564621ce21126d 0x24da626c55f0aba)))) (q (q (q (w 0x23da652c84f05c6 0x3294615883705c6 0xae2626c03d189a 0xb6c62642b98516) (w 0x16941a180a685b7 0x19bc194864d03f2 0xd0e427887d0ce6 0x21f638b87e90cfd)) (q (w 0x30bc0a7810f0d4d 0xa5c25f8329010e 0x1c04384870d181a 0xbfc58988bb03fa) (w 0x213c3fd824b0686 0x96c14582d50a42 0x18c079810d00b6 0x3cc086805f00c2))) (q (q (w 0x22ec2814343856a 0x26e43868cdb062a 0x96c1a186bd0d76 0x24da1a1c2b5109e) (w 0xad442783430cee 0x21fa0dfc1bf05b6 0xf40df888d131e 0x2b6a16dc871037f)) (q (w 0x6fe0df82db007a 0xb6e170822b0955 0xe1a1a1c04708ed 0xf9420384331972) (w 0x67c5e388068a07 0x38da353c1670342 0x22ee30786170c7e 0x17c40e08ce104ad))))) (q (q (q (q (w 0x15742788de50be6 0x3c6dd81628be7 0x119c2e38a1316ee 0x193c326853f0a86) (w 0x157430786170c32 0x2ddc205854695b7 0xc241f285030af2 0x284a281c84109e2)) (q (w 0x377c6f285f31ca2 0x119a2f9c55d09e2 0x185c30c864d0a06 0x13c44208d2f05f2) (w 0x31360088a128a07 0x330e4038cd51985 0x15645d38df90945 0x3132251c8a7109e))) (q (q (w 0xdf42a1853f0822 0x193c32684670af2 0x156427e860f0c32 0x17f407f8bba989b) (w 0xc2411b85c913ce 0x15746228835178e 0x140a41ac1a10c6a 0x37e2281cdb30c1e)) (q (w 0x213c1a4827306fe 0x19a423388a70c36 0x229a139c3090c32 0x184c31081450546) (w 0xfbc2338141026e 0x9cc33587cd07d6 0x210418482f90af2 0x206c0a0c0bf0a06)))) (q (q (q (w 0x204a0a2c0c70a02 0x19ba0a0c0c70282 0x13f45338cc3189a 0x128c33742738ab2) (w 0x156427e8a67189a 0x31c0a2814104e6 0x11ac0df80bf0cea 0xf4c41a8d8a8283)) (q (w 0xc2470f85f3099a 0x2b6c33585990cde 0x1a9c40d876108d6 0x6fc06380bf0282) (w 0x4400a83628283 0x5161c1837d07a6 0xf447981410579 0xd741af84708283))) (q (q (w 0x21042d08c4c84e7 0x21c217ccc270cde 0xd7645382a98552 0x27da0a0c88d0282) (w 0x128e326835f8886 0xbe20a0c2b90281 0xf4479846b0602 0x50405f881b10e2)) (q (w 0x2e8a15cc1bf018e 0x19bc30c84671a82 0x206c1808c271352 0xf406382b911e6) (w 0x5060a081bf017e 0x3cc4de83431819 0x50444642b99296 0x226217cc98f0283)))))) (q (q (q (q (q (w 0x50401e82f9055a 0x124461f87d285f3 0x5040df80bf0687 0x140c2ad8a7c8a07) (w 0xbe40a08627007a 0xbe617c803d10c6 0x30f22f9c7110661 0x140e0a085030922)) (q (w 0x67c02588bb1a5d 0xcc425f8dbd09e2 0x1c5c3fa8a070fd2 0xc7462d81590e2a) (w 0x157c15a8c251546 0xf441b80f308d6 0xbe40a080bf10c6 0xf40df80c7101e))) (q (q (w 0xad4431404b8a06 0x5643fa43319162 0xa2c45882b70c2a 0xc041b04615906e) (w 0x203c41b8bc70c2a 0xf4281804b0ab6 0x6fc06381410c4e 0x30f41a1404b85f2)) (q (w 0xf443f82f98922 0x12c0a081bf017e 0x520a0cca50097 0x31c40d4343823e) (w 0x50617c814086c3 0x208a281c1bf017e 0x20dc1df461599d2 0x140c47b880f0c96)))) (q (q (q (w 0x6fc063804b007a 0xefe2a885e88097 0xf4025814110fd 0x1720a0c1bf017e) (w 0x10f4239405d8842 0x8b43f541bf8982 0x1a9e04180a08a07 0x1d861f2840b0021)) (q (w 0x31bc2ce842b1b2d 0x166c584459d89ea 0x20d633786730c9e 0x2b5a420c38708c5) (w 0x110c232498f8b02 0x2b5e221846293cf 0x441b380e508cd 0x5141e980150016))) (q (q (w 0x2cc1374adb8b3e 0x31ea059c62308ce 0x2eee3258b098682 0x19ac5fd8ba308c5) (w 0x183c3098639181b 0x338c32681448c73 0x181c2294c25976e 0x150a229ca6d052e)) (q (w 0x182c2294c459c2e 0x186423144538b86 0x31362658c148b87 0x20d2508cb131421) (w 0x2fec42048358602 0x114e0798452994b 0x336a661c0af01c9 0x185c6024a9d953a))))) (q (q (q (q (w 0x164c5db89a90a82 0x186465245418ac2 0x332e69784f4980b 0x18646528c5709e9) (w 0x2e8c2e14ccb9996 0xa1407186730cde 0x1676248859c99d7 0x3012620c4251881)) (q (w 0x31aa602cd2f18ae 0x15845db8cf18c1e 0x12444b08c309a13 0x193458d8ad692c3) (w 0x19bc28985c29637 0x2b6c62a45138ce6 0xf4c1b34adb828a 0x186467d801118ab))) (q (q (w 0x2b6c2318b35150e 0x144c6784adb828a 0x21a2289c4910cde 0x22f2678c86f0a9e) (w 0x2fc0864be197c2 0xebe26a83ae9a2f 0x2b1268cc60b182d 0xbec6364d218362)) (q (w 0x2edc4d4861705fe 0x7bc2d542fb8b26 0x2dac301871a83df 0x170e2e1866e8b57) (w 0x170633d820d0b81 0xdea33dc38d12b9 0x1c6e1dd83b3003a 0x25761c5846f1889)))) (q (q (q (w 0x2dae06580c10d3d 0x4ae413812b1009 0x11b6303846d0a59 0x145a622c0910449) (w 0x16aa691c3e707ca 0x2eec63b4d3f897e 0x35062218a5898ef 0x2dba6a4c0ff0545)) (q (w 0x10fc5f94b6f80c2 0x3c41cb8ab497e7 0x2ad414885329aa7 0x3436686867c8523) (w 0x3432148c7950521 0x34362d9879512d2 0x252c55a867908ed 0x71612e81c49abf))) (q (q (w 0x14fa12ec4cd1b1d 0x11da540c53d1502 0x6a46a4467b8cf6 0x359e10b81c09a93) (w 0x18f26b5c5ab10e9 0x16744384d718c72 0x21c431c8a7c8b3b 0x16762ce856b007a)) (q (w 0x182c2368b790529 0x20ae415887488db 0x124417c8ceb0281 0x33ac3e942f98b3a) (w 0x29f617c88708b3b 0x2de645082ad10d5 0x22e26bfc48f1731 0x2d6a6c3c8871766)))))))) (q (q (q (q (q (q (q (w 0x171c58b4b5b86e2 0x362e1d18488962f 0x25a43ed8d850cf9 0x9ec25587010d56) (w 0x13b2255c64104b6 0x135c5874d85899a 0x1b61f0806c9b1b 0x2fb441c8171041d)) (q (w 0x1d8c3b3878b0f36 0x3564301864308ea 0x2e841c885830cc2 0x2b0a1f0c7cf0f12) (w 0x6aa561c3230326 0x6ae29f853d00ae 0x12d413d89870cc9 0x388a332c2ed01a2))) (q (q (w 0x2c526acc6c1138e 0x32b258ac0d11812 0x5ac3114c098c5e 0x15c1514cad82d2) (w 0xbfe17f86729b37 0xf4440459b8b36 0x18c3fa4da790fe 0xaa615582a89b63)) (q (w 0x2d1a6d9c78b168d 0xf44324db586e2 0xf461b4db990c6 0x18bc4f24dc196ca) (w 0x101c00883a293cb 0x372e2168d969b8f 0x541e983631945 0x10b465c8c370022)))) (q (q (q (w 0x2c3e2678b0e87a7 0x318a679c54f19e5 0x334a6e6c5cf0732 0x114a6e7c58b0b06) (w 0x32ca1cbc195072e 0x14f26ebc2e705ba 0x377e31384fd0aae 0x15e6bc80571249)) (q (w 0x26fa492c14508c5 0x3844d749bf8aba 0xd941b3847e935f 0x37ae15a87489bcf) (w 0x15ee18e86410af5 0x37be44d803d1131 0x146a6f8ca611aad 0xbc409e4df58aae))) (q (q (w 0x37ee15688629bef 0x37f632286430b6d 0xf862a684f907c1 0x252c55a88cb08ed) (w 0x344e3158d129197 0x37fe2d884bf1321 0x38063ce873b16dd 0x96c54e4e058086)) (q (w 0x59c0b58542953b 0x385e2af88589c1f 0x1d22472c56111c9 0x15943a44e1b8abe) (w 0x388e06287489c3b 0x3282713c42d09d9 0x32860b58167001e 0x333a6edc3db1bb5))))) (q (q (q (q (w 0x26042624e2987be 0x279626889e49303 0x38be0b581650a31 0x2eb65d6838f0765) (w 0x5ac0b285930a39 0x38de21d84569c63 0x2a921d1c4070745 0x16b4552c16b02ca)) (q (w 0xab43c04e3b8a32 0x1e0415687489c87 0x4c15987489c8b 0x11da723c00f0012) (w 0xad44114e49871a 0x5940e68e3a9ca3 0x1bec11741cd82d6 0x38740e64e3b8d6a))) (q (q (w 0x209c00b8288839b 0x395e1908b5c802f 0x250272cc3230b6d 0x2fc2732c36d0b12) (w 0x2fc23446938d26 0x2a4e2688a929cd7 0x14fc2a18b9905a5 0x74c0b581670bc2)) (q (w 0x4c70d848f0c4e 0x5ac30a800f0012 0x390a0b5c00f02ce 0x5ac3c188310152) (w 0x4c728874f1046 0x36d230ac00f0012 0xb944a387070f1e 0x3c00480130f06)))) (q (q (q (w 0x3cc46583e09c37 0x32b4220883b0722 0x386c3a682e51062 0x152c2c182ad0f02) (w 0x215c312816b0f06 0x39443a788230c2a 0xf86009800f0012 0x9ec5a3836b1cd5)) (q (w 0x1f6c3ea86ab0f1a 0x12441f0863f15de 0x1e0412d8e1b0e9a 0x5ac3c1854b055a) (w 0x1d3c41182e50b06 0x3c00480131ca2 0x4c4298e470f0a 0x29a1f0c00f0012))) (q (q (w 0x18561c283ed07ca 0xb6417282e9002d 0x5e0b2800f02d2 0x17841f081cd107d) (w 0x5a600780090026 0x15ac58d8c6f15b5 0x124431582a718d6 0x25841428512839b)) (q (w 0x13ba174c4910b3a 0x215c41d83e19a7e 0x1e0c2b28b991446 0x3c004801302d6) (w 0x73415b456b8922 0x17841748ccb0ad6 0x12440b4816b1ca2 0x73626984ee82d7)))))) (q (q (q (q (q (w 0xf43be82e9891e 0x3c0b4816b106e 0x307a0b4c0130012 0xa943a4416b8206) (w 0x3c0b488de854b 0x36ba0b4c0130012 0x122c665456b84ee 0x20c64e585068b3b)) (q (w 0x11fa41fc10307fd 0x134c46f8629091e 0x232e0b4836706ca 0x27aa4e5c4af0cc5) (w 0x12cc7324b1b9c3a 0x30c066869c983f 0x14f410e85dc995b 0x37ac596421d8a86))) (q (q (w 0x4d603a8134965b 0x2a5c17581711b41 0xda42f08b1a9b43 0x232c5b2803d06c6) (w 0x5a41e883c9079a 0x143c13b8b529637 0x26343c5894f10da 0x1c8c711427786e2)) (q (w 0xf241e688cb16ca 0x2cb42a8816907a2 0xf241e68b1b0e96 0x118a287c16907a2) (w 0x143c3a687238922 0x143e0b4836306ce 0x26b23a5c5b31711 0x6842b748cb9c7e)))) (q (q (q (w 0x237a2a3c5470a7a 0x744631450f8a1e 0x157430b86510ca6 0x11d20e8cc150b8a) (w 0x329c4f5456f8c06 0x34e46bb86f09637 0x180c30087c0965b 0x318e06086948f83)) (q (w 0xb5446d8cdb0005 0x1a4c4a340038516 0xbb458a4693886e 0x12444b087d291b7) (w 0x25861cc8b168fa7 0x2c56053840d013d 0x230a58bc5950a2d 0x18145774ca7856a))) (q (q (w 0x1e3c35587d704f2 0x2fb62c18bed0f26 0x2b3631983991599 0x9fa6bbc4fd0f6d) (w 0x17f26f5c0c705da 0x2a6409e4c6598ca 0xf5c1bd4a99826e 0x386e2b38cca87af)) (q (w 0x116416c86071061 0x20c64c6878b1a36 0x37d2568c41d15a1 0x36c2324df589fa) (w 0x182c3b44e1d888a 0x76413f47698c0a 0x14e46ef41d983b6 0x11da0edc4fd198e))))) (q (q (q (q (w 0x3cc4a58cf715c6 0x2b8e1be84688a73 0x290a663c56510b1 0x30b2711c42d084e) (w 0x1f042bf4e438b62 0x391e06a887e8f83 0x2082728c5b91c9d 0x31dc059482194c2)) (q (w 0x72c0ea89731872 0xa2c41381570256 0x192c31286750bc2 0x140429084ff111e) (w 0x2cc0a088848167 0x159463540b3911e 0x2cc441862510b2 0x4ae6638a228167))) (q (q (w 0x1234447864b1819 0x21da095c12b0882 0x2f6407984ff855a 0x221440084f90a9a) (w 0x12fc2d882f90282 0x223c3128bdf14f2 0xbe6441812b1102 0xbe444788271775)) (q (w 0x35b40598a4a85f3 0x220417c85010cea 0x225c59940b38256 0x1f2c2cf833717be) (w 0xbe4059887712e6 0x223c3128675104e 0x4ae11081d68167 0x159c414840b09e5)))) (q (q (q (w 0x35fc54582b70abe 0x369c24784d113ca 0x2ce524888f0166 0xbe6448831d09fd) (w 0x379a279c42f1869 0x926124810101f6 0x27ea072c00501c9 0x2baa27fc7170f32)) (q (w 0x21e40ac87ed1c46 0x21642478aed056a 0x301461d85aa912f 0x18e463585671116) (w 0x225c4408da70922 0x2cc448850110b2 0x8b419e4639911e 0x34241f0888a92e7))) (q (q (w 0x22444408da70922 0x18e4441888f0166 0x123c663863c8167 0x18e444180b30c52) (w 0x123c70b8aa28167 0x2cc44281411102 0x7dc09540b3911e 0x4ae16385ff0bfa)) (q (w 0x123c2488e471101 0x152c5a343e1910e 0x22324fdc5830c73 0xbc41ab4a499492) (w 0x298605d8a949497 0x1f8a53cc4e51639 0x13fe33e87e909fe 0xbc417e85c90eb1))))))) (q (q (q (q (q (q (w 0x1f0e3e1893c8eb3 0x14fa58ec11d029d 0x155c27e8ddf081e 0x2c4c56a440f8c4e) (w 0x18cc4b0423b8476 0x5142ca8d8092c3 0x40c31b848895ab 0x18402f86969667)) (q (w 0x35e402b8a12968f 0x2eee703868e80af 0x102c20389551291 0x1234220847e9293) (w 0x13245354bd98c52 0x100c6814a6b879e 0x261439988911a1a 0x2b5c440836b0766))) (q (q (w 0x21ec446849114d6 0x148424a841b110e 0x21fc2a785890b16 0x13245ec888c97bf) (w 0x2f7c1c588011102 0x22425efc52110fe 0x21642d985651732 0xecc39d87b90bd2)) (q (w 0x29ac1c388811002 0x2fec29083cb0836 0x124456b836b0886 0x21fc5ef888d0a9e) (w 0x1e544b48ae894d7 0x2cc4464ae98b66 0x2dfc4194a6b94d6 0xe2c296483385b2)))) (q (q (q (w 0x11fe21a860708fe 0x20a2296c9591ab5 0x1f41f8482989a2 0x25662aa896080fb) (w 0x2db22e0c5c10cfd 0x36cc3d8467f8c5e 0x2db606f8c2092c3 0x2e942fb80af06c9)) (q (w 0x340724ba597b2 0x2f7e04180a281cb 0x8e412282f11489 0x2916328857c8473) (w 0x29a25a7c383169d 0x2e945be4a698c96 0x1236220848d17f6 0x2d4a167c2cf0425))) (q (q (w 0x17725d2c78b129e 0x25842f54c0d8442 0xe124b0c5b30a96 0x2802610c03107da) (w 0x1e2c4c683710b06 0x34e41ef86f69403 0x19f433086630986 0x25a43ed8cb11322)) (q (w 0x30d632087010d56 0x84a61cc0cb18c5 0x432109c2c703da 0x181c02142c794ca) (w 0x1e544a5847708e2 0x30ee3038b2a8087 0xa8a150c2a10d41 0x18d40d28ae10442))))) (q (q (q (q (w 0x13f464f87b68d43 0x38ca631c449001a 0x1c27e82d70506 0x327e22484450c32) (w 0x327c14f8c630a7d 0x284a631c4fd0c6a 0x14fc151841101fa 0x188c168800d0f6e)) (q (w 0x18d427e826518c6 0x331e1438c92993f 0x2a5464f82a101b6 0xa8627e863518c6) (w 0x7dc14480db1925 0x6940eb81850a32 0xa84009826509fa 0x14642cb8c0c952b))) (q (q (w 0x188c0eb82870d06 0x2bc05a86a10546 0x1044150801304ca 0x13f454a853f0f6e) (w 0x7dc14440b58c6a 0x1a8254ac1850a32 0x2d454a81d701f2 0x99427e80130542)) (q (w 0x75c22689aa816b 0x324c2cb83cf0512 0x140c385191426 0xc1464b866e8543) (w 0x1541ce86a10bba 0x18d40d487b70a7e 0x26ae27e8c8b04ca 0x26ac3a6803d0ef9)))) (q (q (q (w 0x284c3db49ab816a 0xc140d28ae10ba6 0x140c38c930512 0x26ae13284fd1356) (w 0xa242d682f703ad 0x14646498381152a 0xd940c382a10a36 0x14f457081670352)) (q (w 0x99427e86350a7e 0xc146e84167816a 0x192c2e883370176 0x13f464589ab17de) (w 0x1462150c16704ca 0xf2c2d689eb190e 0x18d45148623089a 0xa8405a826509fa))) (q (q (w 0x2a52182c1670b8a 0x99427e81851926 0x145c2f884ea9357 0x113425383cb070a) (w 0xa8c24982d10c46 0x1edc02a82d3054e 0x99427e86350352 0x1d22570c167016a)) (q (w 0x75c05a8ae117aa 0x13aa182c9ab060a 0x17c4311800b094e 0x124c2d682cd0b8e) (w 0x324c15383810512 0xc140c3851b0a32 0x99427e863503ae 0xa864d582a102ce)))))) (q (q (q (q (q (w 0x174c3508d290f6d 0x99427e82a1034a 0xa9c427416782ce 0x2c5c008416782ce) (w 0xb443118443028a 0x14ec50980550546 0x280c5e281d704ca 0x18d40b38ca109fa)) (q (w 0x29fc1b142a18b8e 0x31cc3a442d18a36 0x150c0d482d1030e 0x328427e80b50542) (w 0xb42150c63502ce 0x14f40d48365030e 0x328405a84fd0a7e 0x1dea182c63502ce))) (q (q (w 0xb440c3853b8a1e 0x2a5422f851a8ef7 0x1a0c19b8623030a 0x15435082a305a6) (w 0x13f43bd81a90f6e 0x59c65080b504ca 0xc1415083050c6a 0xb440c08d6282cf)) (q (w 0xa92150c4fd016a 0xa8605a82a10012 0xa9631a839f1ae5 0x2c17b85c70b59) (w 0x2d541c082890a32 0xb4627e8363006a 0x276c1688d630a35 0x383c0d289ab03ae)))) (q (q (q (w 0x18d42a18c730a7a 0xa9415080b504ca 0x16b2168c4fd02ce 0x188c0d28e0d0cd2) (w 0x2c4ed844703ae 0x146464983810512 0x26ac1b281870a36 0xa8405a82650c6a)) (q (w 0xb441cc84fd054a 0x2a9460c40b582ce 0xa8405a800902ca 0x2d627e8167054a) (w 0x28320b3c1691095 0x155c4384169888e 0x2d605a82658ab2 0xa8608e84cd0295))) (q (q (w 0xa9632b83cf0bb9 0x14ea168c6351a91 0x370a17bc0d701ba 0x1a0c1514305867e) (w 0x31cc43843378c46 0x14ec0d48365958a 0x1aa40688abe88bf 0x19a60a2851681a3)) (q (w 0x17440eb84930b46 0x1a1c13582ab0a6e 0x18d419682ef0546 0x2e740eb42ef89fa) (w 0x156462480ed02fa 0x51415e832d8c6a 0x15417780b50926 0xbbe0d48011073e))))) (q (q (q (q (w 0x218c43986a91005 0x113418283368a6f 0xbbc24885571762 0x59c0d484fd0c6a) (w 0x14ec22f8055073e 0x24d4354881a85df 0x240a182c8f3111a 0xaf222fc8f3007a)) (q (w 0x219215ec0b5187e 0xbbc15e46838282 0xaf41558870857b 0xbbe0a2832c857b) (w 0x9ac28c817d0d31 0x18d4196833707d6 0x113466f855909fa 0xe7c02a82bd05de))) (q (q (w 0x14ec00881a902ce 0xfbc1f68bca84d7 0xb4c0ea8656857b 0xd3c6ee8dd685df) (w 0x281c3958d3d0fce 0xcb6320876b0ec6 0x316c6ad85e501a9 0x1f6c3e7871712d2)) (q (w 0xcde320857b15de 0x76a17fc5a505fd 0x18bc54941db8aae 0xa546e482968b4b) (w 0x32b421d886c8bcb 0x18436d86df0d22 0x33434b469180be 0x1a3a34ccd7b0186)))) (q (q (q (w 0x1a8631f86011392 0xb9c1a781df0cc1 0x24f410689908d53 0x1b6e4268458841b) (w 0x10dc0798a090531 0x1ede71881668ef7 0x1b22acc559174d 0x14840ed406d83d2)) (q (w 0x7a62698d3483b7 0xcea425c0e116d9 0x13844a4433b89aa 0x213631b8b5889c3) (w 0xf4a054ca310151 0x183c4df43d3884e 0x92631982489293 0x4aa3a5c54f0e95))) (q (q (w 0xbb4068412b8426 0x26ae0b38c0e81a3 0x20324dfc5bd1381 0x153c5f3480d84e6) (w 0x151e31a85469383 0x19ea1adc35b12a1 0x15443df427384e6 0x1efe06788308cf7)) (q (w 0x15dc2ba8beb1141 0x2546067888e9063 0x272627d8ccd1531 0x3132504c5711b0d) (w 0x1da446d4a0d8ca2 0x2a4e26684f09463 0x1bac5658dd71935 0x742375c5bf0ae6))))))))) (q (q (q (q (q (q (q (q (w 0x84429f4abf89b2 0x84631686171452 0x284c008805113a5 0x2b2e005853a93a7) (w 0x1702570c11d0232 0xff43d683c50982 0x190c24b866287fb 0x23e401e88e88b83)) (q (w 0x3407e8d8a962f 0x19045484b598c6e 0x25be176896e96db 0x4ea5cec4911309) (w 0x15845274ba780ea 0x11cc1fd8d8897ab 0x1c344a58bf119b6 0x2b745f843fb81e6))) (q (q (w 0x2602294c5290a4e 0x134c608449f893e 0x106411085d895bb 0xe6e080839b02a2) (w 0x13ba2ecc1190295 0x24642488c6f04ba 0x315c47d803d11d6 0xf447589190922)) (q (w 0x246424884f511f6 0xba447d803d11d6 0xf1c25488d084bb 0x2462468c6190c1e) (w 0xf5c1dc425d84ba 0x134c48243d78776 0x12fc2f94be798ba 0x3cc18e8715140e)))) (q (q (q (w 0x13ba2f9c88f17ce 0x2fae2688be7891e 0x18c5f186bf0219 0x10dc4c18c168d7f) (w 0x260c1d8810c9307 0x1dac36182b312a2 0xec647a8437182e 0x11b618e846d15a5)) (q (w 0x1e6c38b87e50a59 0x25e4296c31d0f3e 0x23525f7c0e90716 0x17c34888471146) (w 0x295c1dc8585083a 0x1e2c39d8db516de 0x25e43cb879d131a 0x12845b1458589f2))) (q (q (w 0x14bc6ad89b71b6a 0x1d6c3ca89690f1e 0x16cc10f886d0eaa 0x1fa2250c31d09f2) (w 0x10d46ad848519fe 0x128418e860b0c06 0x25442c2838b071e 0x16cc47089270d1a)) (q (w 0x2f62242c5010a9e 0x121447a85f717de 0x12162a785b30c52 0x128626988530919) (w 0x115c4db834d03e5 0x26343da87e9128e 0x1c4c38b81571372 0x14b414a847f0e1e))))) (q (q (q (q (w 0x7ce2d9831d04b6 0x1c043aa835b08b1 0x120421a838b15d2 0x3a407580ef0906) (w 0x23842a7848503e6 0x254418e862904b6 0x32e427641f3911e 0x120e429824911b2)) (q (w 0x4fc03882d90275 0x55c4dc881d128e 0x120c07482950e1e 0x7cc48d824900ce) (w 0x96c42984a111ea 0x223c269848f0c52 0x2fac49c831d0566 0xab445482b51182))) (q (q (w 0x5643fe41f390e6 0x2304654893103e6 0x13ba0f9c873056a 0xacc2f984838922) (w 0xab445481f3120a 0x121643982b51182 0x121447a89511c49 0x223c15a88c118ba)) (q (w 0x7cc48280f30566 0x121643982ad1152 0xc6c3a382e11b45 0x336c58f8947062e) (w 0x35642a887150e12 0x254406284d90762 0x2304493844f086e 0xacc447825b056a)))) (q (q (q (w 0x22a40f9890501e6 0x24e43128873055a 0x2e7447a44a1890a 0x121624289390942) (w 0x2e6449c85f309dd 0xad446088f50922 0x22a40f989050566 0x12144988567055a)) (q (w 0x2afc49c44a190e6 0x356448d871518ba 0x113c4a880c50762 0x3cc24289310942) (w 0x223c45481f3120a 0xad415982ad1182 0x7ce429892710e6 0x8721d8c5d11451))) (q (q (w 0x7cc49a44859426 0xf1c00283a88943 0x14b627e821d170e 0x14be328811d1775) (w 0x161632884df0d11 0x1464610817d1531 0x17ce27e89c91796 0x69c12b80510449)) (q (w 0x10ec6ec45f78aaa 0x115e22d84570872 0x1a3625784b30ea1 0x16ba3fec43915a1) (w 0x26420fcc1f907de 0x12cc2bf45af9966 0x19046ad457f8b1a 0x214e448881d8b62)))))) (q (q (q (q (q (w 0x11d41c58d9304ae 0x21e405987630fc2 0x197465a488f9492 0x182423a850d0ed6) (w 0x2d142f2838d02ea 0x1b941e281c30636 0x374c2598c2f0dbe 0x24a406180cd195a)) (q (w 0x221c51d8ad908aa 0x3cc524887910f6 0x214a0e1c0b31106 0x10c412785fd008a) (w 0x281c3f381590fda 0x21dc52488790166 0x31ac0e1887e90a7 0x19046ad87e90e2e))) (q (q (w 0x364c12b88910b62 0x214c23a8dab0716 0x148452488790166 0x223c3c5898d0c4e) (w 0x70e43b80f3031e 0x3412429c5211001 0x34da447c70d1296 0x25a414c8ddd19ce)) (q (w 0xe1a451c6410e1a 0x1540298885158a 0x388c1508a6b15ae 0x113c24884ed085a) (w 0x20c0028a4910f2 0x68c562888280a7 0x23061c588010aa2 0x35421b832d08ea)))) (q (q (q (w 0x256c25f805310fe 0x21dc079887b110e 0x5643f680b310b2 0x292443c8157100a) (w 0x256c196847491c3 0x1e12196c0f3086e 0x2cc2488b351066 0x4323c2ca4910f2)) (q (w 0x307c1d683c51ac2 0x1e1443f80d5065a 0x23844ad84c30982 0x21dc079887b110e) (w 0x5643f680b310b2 0x21e41a68157100a 0x1d5435d87cf1492 0x5f4649813c865b))) (q (q (w 0x13f47168b2500ea 0x15442a78883110a 0x136427783e10a92 0x20ce4138625173a) (w 0x228c43f84371b55 0x238419687851296 0xb9c1a688331122 0x3cc44382d905ba)) (q (w 0x1fb4059885910ee 0x21e40ab880502b2 0x34f4720432d9492 0x1dec3878e250726) (w 0x13f4674818f0532 0x11ac43d854f110a 0xcdc441864101aa 0x216444380f3065a))))) (q (q (q (q (w 0x2cc4ad84c10986 0xcde43b8a4910f2 0x23042f3888f13d9 0x3cc320833711c2) (w 0x216406a832d10ee 0x2f22196c0b3110e 0x220c442817d03ee 0x32042a8854f164a)) (q (w 0x224431284d91066 0x209c06a8549065a 0x2cc42c8659110e 0x55c40281590fda) (w 0x388a196ca4910f2 0x14c276884b13ce 0x12fc4ad40538922 0x2e744488053066f))) (q (q (w 0x1fb4402832d10fe 0x2cc43b815902ae 0x11a2029ca4910f2 0x2a2c029432d86fe) (w 0x21e45cc82f880a7 0xd362b282f99492 0x22421bfc54f07c1 0x21e44008821173a)) (q (w 0x35443f80b31492 0xdfc1a688830a96 0xd36443888500a6 0xd342af82f900a5) (w 0x290c0be8a5a85f3 0x13642ea8b250b0a 0xc7427e88911c5a 0xab42a888771106)))) (q (q (q (w 0x189c2af82f907c2 0x292443c8827069a 0x14e42c8053062a 0x224417cc7c912b5) (w 0x12441568b9910ee 0x159c52488790166 0x356a1a6c0531116 0x1dec38b85250fd2)) (q (w 0x3cc21b85290532 0x374c6ac437f863a 0x34f43f483fd0726 0x190438787150e2e) (w 0x63c56281c287c3 0x21ec1c583e10532 0x3cc21b888b0ace 0x22144ad84c3063a))) (q (q (w 0x21dc059864106fe 0x292443c888701aa 0x356c1308cb68387 0x1f9c354829507fa) (w 0x1c943e787171a7a 0x1dec3b58763140e 0xdfc0e18475111e 0x19044ad831d0986)) (q (w 0x10dc059805310f6 0x221c1a6887f01aa 0x21dc0798a4910f2 0x222c4138abe8387) (w 0xf860e1889100a6 0x1bc434b8cad1cc1 0x98414686a90dda 0x64c291874304c6))))))) (q (q (q (q (q (q (w 0x98e4a7898d032a 0xc543048e430a69 0x38f2291c299052e 0x148c13186050c7e) (w 0x1b0c3cd83e1110a 0x1d8c3b3872b0e2e 0x2cc43d8bf10ed6 0xd3443f80d5086e)) (q (w 0x3cc5248879110e 0x70c448862510ee 0x364c2748e5c8167 0x22140e88c3d0b8a) (w 0x159c413838b10a6 0x224405980531116 0x14e42c82ad0386 0x14e02988971101))) (q (q (w 0x147a059ccad0de1 0x175402b41c387ce 0x2ec05c862280af 0x74603a89c28177) (w 0x24f435484c10dd5 0x15b2131c5bd0c82 0xd3628b851d0306 0xef218dc31b0d65)) (q (w 0x3bc55643e180c2 0x5d634881748a47 0x38ea294c3cf1489 0x77e2f485ed03be) (w 0x22322b6cdd30efd 0x104c444405380a6 0x1a4626a8de48bcf 0xf72157c2af00a5)))) (q (q (q (w 0x13545b243dd87b6 0x15545e246eb8996 0x1944344477f89fa 0xc8437447858c5a) (w 0x36da324c64904c2 0xd6211cc2f10472 0x178c3d34359884e 0x19f41a78bb30802)) (q (w 0x25a439387db127a 0x1e9e38089b90d56 0x14a23f6c32f05e1 0x36429d44db89b6) (w 0x165c0af480181be 0x57e1a98329065e 0x27da3acc3550eb1 0x80435b4805899a))) (q (q (w 0xc8c10385bf0326 0x81e38b8a628403 0x23aa35bcd271359 0x346834827819e) (w 0x39c0068ce89067 0x13f464980330362 0x6aa425c4910aae 0x39c0e5800d16c2)) (q (w 0x13f431380330312 0x13f44258c930aae 0x216a425c4910aae 0x11ac42588538566) (w 0x212c247889a9097 0x14641be85ac9097 0x21662ab84fd1bea 0x21de5d9898704fd))))) (q (q (q (q (w 0x30fc248848f1bdd 0xde01b8e5a90f3 0xe1428c818718d9 0x284c1e389eb0b5a) (w 0x14fc29e81cb034e 0x5420c3c4fd0356 0x17cc40341a780aa 0xad4425805301a2)) (q (w 0x21e445485570566 0x216c61f84911132 0x16c44f089908357 0x1bbc207838d0986) (w 0x154c25984af0f42 0x14c44980c5147a 0x326415982b51156 0x10dc42d81ab0bc2))) (q (q (w 0x124424788991136 0xb5427e85010a42 0x21e44548c3f1142 0x154e4fa845a8357) (w 0x1e8613d80c119a5 0x1212425c5ad18d9 0x7d40c483c7000a 0x189c5e58df513d6)) (q (w 0x30fa0c4c55709fa 0x123c57641f5891e 0xe061c0800a890b 0x160443cc6051765) (w 0x1aac3ec851904f6 0x1b6c3af89c702da 0xb94067843708b2 0x195c14e862290f7)))) (q (q (q (w 0x212c00381cf089a 0x6241e383cf070a 0x14f405a84911a0e 0x189c2ab853f0352) (w 0x341a0d4cc3f09fa 0xa7439746238822 0x73c00382a5089a 0xf1c1e7884b0752)) (q (w 0x189c2a1821d034a 0x124405a855709fa 0x31b41f5884a800f 0x62400382d30396) (w 0x6a405a855709fa 0xf2c1354007987e 0x188c00680050752 0x155c27e8bb10baa))) (q (q (w 0x132c3c241898922 0x6a600583a8834b 0x14c42e887b10c5 0x28a42d1851706d6) (w 0x136424881670d12 0x150c14f81a50352 0x175407684910312 0x155c27e8627000e)) (q (w 0xaac0f981f5187e 0x7d443281ab016a 0x6ac05a81f50d06 0x3b64c38bb2800f) (w 0x20220c4c64110ed 0x22cc21b8a311532 0xb5a0d4c0531162 0x28d40c441cf8caa)))))) (q (q (q (q (q (w 0x62602982e5103e 0x14c0c487690cc9 0xc3c16b863f10c6 0x123c19a81a91532) (w 0x5b4017803303ae 0x23942c0859702ca 0xaac05a8bcb1bea 0x13f42ab8a031932)) (q (w 0xbe248854103e6 0xde28c803703d5 0x59624785f1081d 0x150c005829f039d) (w 0x103c1d0830f082a 0x13f43138a9909e2 0x150400280b50aae 0x16541c28cf91842))) (q (q (w 0xdc2cb81d702ca 0x155c6508a03016a 0xbc31384fd091e 0x1c61e82ab0922) (w 0x1e0d582ad0356 0xbe5bf8a830a1d 0x1f0201bc2b51125 0xda05ac5830aa2)) (q (w 0x226444d8551018a 0x22744508491091e 0xde15688a5000e 0x5966ce8a3f08b1) (w 0x2a8a0c4cb7b0f0d 0x13d201bc0370abe 0xdc42d41a9885a 0x1e3c3ec8b528357)))) (q (q (q (w 0x1bca0e7c75b138e 0x3b413d41eb85ce 0x3b6172860b0c06 0x15441b881cf10d9) (w 0x21e413d41cf8b06 0x271c35587d903eb 0x73a14ec2e50ebe 0x160c17280cf01da)) (q (w 0x15444ab8188853f 0x217c435858305ca 0xb4e5ce8874854b 0x1ed40f48865054a) (w 0x1f6c3eb86c30d56 0xa9459c82d2854b 0x10b45bb42a585ca 0x380c69c42d3884e))) (q (q (w 0x13b425f893d08e6 0x15446d7817105a6 0x252c1b5885f10d6 0x1f543c687cf12d2) (w 0xb9459c81590fd6 0x10d42218b9d10ea 0x2df4232846910ca 0xa9405f80cb0182)) (q (w 0x219c14f88630922 0x1c01b81ab13d2 0xb4e1538052854b 0x13d2152c1ab054a) (w 0x5643f58b0f1b96 0x21746dc848f090a 0x7cc0d580370552 0xf440841ab854a))))) (q (q (q (q (w 0x167443242d7901e 0xa940f981ab14fa 0x1c720d5c037000e 0x6ac43742a59ba6) (w 0x185c67a4037806e 0x1b6a0d5cc990b8a 0xb9414e80c50a0a 0x14c6ce8165056e)) (q (w 0x28fc21b889d1142 0x1c50a88531126 0x37bc0f988991136 0x189c01b855b18d6) (w 0x59601b855b149e 0x181450e8d5110e9 0x1f84355818904f6 0x24543af87270d7a))) (q (q (w 0x21ac42f88671a9e 0x7cc17280cf10ca 0x1c6fd8db910ba 0xa9c029862718d6) (w 0xab415580370ab6 0x1e01b855b149e 0x59201bc3030279 0xb946534007800e)) (q (w 0x33c6ac8709128e 0x14c01e84a101e6 0x21d448380070566 0x5942478aa282cb) (w 0x38320b2c8750abe 0xacc0294189833e 0x9a406d8288854f 0x1e2c4a78a5281b7)))) (q (q (q (w 0xb0443a42698b06 0x5960b288f70c4e 0x9ea160ce4917ad 0x1c2466d8297064e) (w 0xb9e12d80f30e2a 0x2fd2187c32d0015 0x814733432785ca 0x3dc00f869c866b)) (q (w 0x9e413d8dc5068e 0x1aac4fe8297188e 0x96c14582d50e2e 0x3de54b86b6803f) (w 0x17cc592817d1925 0x75c6b3853e8743 0x114413b45058af2 0x15442c182691402))) (q (q (w 0x31d46bd845684d3 0x26344a18479076e 0xada13bc28b05aa 0xa2c3e98c3f19d6) (w 0x11e62488c3d000e 0x2e92287c5cf1835 0x2d22bcc58306e2 0x1f543c685070c0e)) (q (w 0x160c5538ba48b3b 0x17c653a8df48bab 0xa2c3138b611761 0xdc44314607800e) (w 0x21c1a0814e8c47 0x231c18181348caf 0x4d606b81190cae 0x21ca341c00b18a9)))))))) (q (q (q (q (q (q (w 0x55c45946b79b52 0xf9427a46db9022 0x30fc0708469070e 0x336442e471d800a) (w 0x14c15982b10e3a 0x102620484ee8e3b 0x7cc003833709d9 0x21740b282b310ca)) (q (w 0x110419686830812 0x14ec58580e30886 0x11e461e8e1d0e3a 0xcde02982b30562) (w 0x30fc1e3833b1949 0x9540fd8b248677 0x174421683e907ce 0x25540088287050a))) (q (q (w 0x2d242318ad708d2 0x59c159862709d6 0x14ec19d82b1187e 0x95626c8c3d1c3a) (w 0x110c234832d16ed 0xcec12a8b0b01c6 0x38e0298c3f066e 0x2b2a12ac6b710b9)) (q (w 0x2c3c142c0150022 0x2db2143c1a915da 0x1832196c5830b3a 0xeca19bc5070f1e) (w 0x1ec439a841d07ea 0x2bb465c8aea8677 0x5643f584d30492 0x14c159885d02ce)))) (q (q (q (w 0x1c17c816487eb 0x13bc0d4803e8813 0x1f7c3f5840918de 0xfd44328db910e6) (w 0x2174431886710de 0x14c15980e30aae 0x61c68583a8807f 0x1c421940e389fa)) (q (w 0xfd60028ae1026e 0x1026437855110cd 0x14c158803f1545 0x33145f8403f987a) (w 0x1f8c38b87650532 0x3cc18e8d5b0fd2 0x81c3f44463800e 0x3cc18e8d5b08c6))) (q (q (w 0x4e436d885d000e 0x16c42e481d714c2 0xacc3bf86271942 0x331c64c81650c82) (w 0x81e02984fd0aae 0xa0c28c8c9d1be9 0x103c5b08207000a 0x189c159854103e6)) (q (w 0x13f402980070516 0x13f42f842078aae 0xbbc29644638aae 0x614140872f0762) (w 0x38c1e5844d08c6 0xacc5b0800d1942 0x1c145855709fa 0xa0c33940e38c4e))))) (q (q (q (q (w 0x3702140c9f90b3e 0x210c33785d30c9a 0xa041c28df50506 0x2d8400280e31916) (w 0x328427e80070516 0x38e15985570c4e 0xa06458803d1165 0xacc0718db9030d)) (q (w 0x14c003828b0c4e 0xfc24782070aae 0x61e247803e81c7 0x12cc1bb8aab1521) (w 0x4ac1678bfc840f 0x6ac0228a21144e 0x12fc4ad81650b8a 0x196400384311822))) (q (q (w 0x36ac152412b8ab6 0x252c4948d4f17e2 0x1af435d898d104a 0xa0e21b828b05aa) (w 0x10dc6a786991465 0x1022152c393071a 0xa64159818f18ce 0xff41a3854902ca)) (q (w 0x18242bf8d5511aa 0x35ec05a85e50c0a 0x32b434b86df0dca 0x148406680c31ba6) (w 0xdc421b80f300a6 0x1c5c1c9838d0716 0x1e3c3aa89690ebe 0xa944e387d90eb6)))) (q (q (q (w 0xb3e003828b05aa 0x21bc2c18b71039d 0x208c40187eb0256 0x4341d683ab018a) (w 0xa943ad87b5059e 0x55c21b828b05aa 0x1c079828302b2 0x2b7c0f08174818b)) (q (w 0xb542a88daf0af2 0x3341b8878b0516 0x11d43b1898d1a9e 0x21ba066c43701e6) (w 0x1faa0bac0530566 0x328415988030256 0x31406681750ab6 0x55c029862702b2))) (q (q (w 0x5b468040c5800e 0x143459b8259017e 0x1e2c4a787431a9e 0x15c41b88437131a) (w 0xefa066c5750aee 0x3044278891f0836 0x56449f87f9097e 0x15cc06687630f62)) (q (w 0x196402980c50ae2 0x29dc52a800701e6 0xf453b40c580a6 0x31602980c503e6) (w 0x38c06282a710cd 0x6ac0b240c5830e 0x3360038315063a 0x31602980c51449)))))) (q (q (q (q (q (w 0x312071c48f1165 0x14c158803f0922 0xdc42a8832c807f 0x4ae0088682818b) (w 0x19f20bac5b90b6d 0x1f643f3865f1cb2 0x395c320828b05aa 0x61e3aa8969138e)) (q (w 0x27f414b83151845 0x12c50c41ab84b6 0x1f320e7c03f04e2 0x1fdc3378d2f1772) (w 0x1efc3f081591176 0x24042a8815705ae 0x239c1b88db91076 0xc74138804b11f2))) (q (q (w 0x2d9426689d283c3 0x2f1c70f85990e7e 0x7840ab82d7105a 0x316c4ec80e9031e) (w 0x36e42af82b501c6 0x20ec12d86270922 0x1c01f82710096 0x24040c48bc683c3)) (q (w 0x25f416b87bf0aa2 0x21b416c80e312e2 0xdc448a855f056a 0x12444738db9019e) (w 0x12c47c883b0c4e 0x26344dc803f04e2 0x5920c4c1e10e1e 0x12c41d818905c6)))) (q (q (q (w 0x1baa0c4c03f04e2 0x20ec4b28a690b3e 0xb24419826e83c3 0x2edc337872f043a) (w 0x10546e0864d094e 0x13f4003828b081e 0x12c0c481e10aae 0x9be313803f04e2)) (q (w 0x33940288c0d02a5 0x2ec10e8d0700aa 0xa2c6e0864d176e 0x7842ab84fd000e) (w 0xfc138804b0312 0x6aa0a9c26f0c4e 0xa0e209841119ba 0x14f40c784170355))) (q (q (w 0x1c043868283158a 0x2ec33782d9128e 0x13f4003828b0c4e 0x9c402588e70aae) (w 0x174c20740bb807e 0x54c05d864f03ae 0x13f4533883b04de 0x9c402581890aae)) (q (w 0x1f8445d40bb807e 0xb644598861063a 0x19ac15a81b106d6 0x118c6368bcb0ce6) (w 0x7840b280bb0b3e 0x13f4003862714ce 0x12c47380cf0aae 0x12440c4803f04e2))))) (q (q (q (q (w 0x30ec4ca40bb891e 0x1c54360810c82a7 0x6ae2728a688313 0xa2c551855f056d) (w 0x2ec01f8271000e 0x9be0ab88b083c3 0x63c69b81fd1169 0x7340e742838a42)) (q (w 0x316a05dc1e10176 0x14e20e7c6411922 0x251c380870d12ba 0x21920f0c25b0d26) (w 0x239a152c8630d26 0xb0c6df42b385d2 0x1b40968117038e 0x1a5435786c90dc2))) (q (q (w 0x10e43328373115e 0x12d446d845b0c06 0x43407580ef0566 0xa2c16a852102aa) (w 0x1c0438682ed018e 0x1c244e386d10d82 0x96c05d81f312de 0x258a036c007007e)) (q (w 0x740848297066a 0x12d446d845b0876 0x31c14582d50a42 0x1c244e387010e1a) (w 0x1c01f825b12de 0x218c15a826e803b 0x2ec0f9806d003a 0x30f40b3848c803b)))) (q (q (q (w 0x157c432406d89a6 0x30fc47c41099732 0x1f6c03689011672 0x1c12d896f0d56) (w 0x7461e803f05da 0x45c0848164822f 0x2ec0f9801d00da 0x56a00ec01d0922)) (q (w 0x1b63778be30da6 0x4263ed81071435 0x9c42f981831925 0x155c27e80bb007e) (w 0x1c9c3ed86a8822f 0x12bc4dc86ab0f4e 0xa2c16a89470966 0x4b618e864105ca))) (q (q (w 0x26aa0e3c2e91431 0x39c05784d902fa 0x45c2f981651926 0x23f41388a3d025a) (w 0xfc00380bb120a 0x155c280801d1022 0x22cc47384fd10ca 0x59208bc2e9038e)) (q (w 0x45c02b840f103a 0xb944a3870112d2 0xfc00380bb120a 0xba40e388b311ce) (w 0xaf 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11438305440071300866067),(1,6287762404088583343477207077011460),(3,16711999542),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,959356339216719933),(14,136904700510237),(15,8782545832198088765692615363829798),(18,129659803073003585993244677),(19,936845489248256133),(22,103364630364293),(23,7859159738451609305201),(27,6678505070088999305356),(28,59243416400319521383055493),(30,16979255381),(31,16711999540),(33,1022627332334852472087108960310),(34,9408924972660920287408),(37,1139537711398051893),(39,9408875406123427233942),(41,1474612),(43,1121523316177928278),(44,7305658333200229924999),(46,12101573076290661130247),(54,446469242895904662719609650976408633606172),(61,846771848238760069),(62,8707800064226497896581),(70,837764099563708551),(73,8191282194922742087814),(84,38388006967746290789048373),(85,1270064574820999191),(86,130869245464505973024653331),(89,262468980437398880948345544710),(90,4612194980716792684626),(92,100067639189659),(93,16980582631),(94,118209647976595),(98,4686036006804833140821),(100,76774980764688875527520398),(102,1121528813869080639),(104,68725181423645),(106,6235476935654773530676),(109,959370086870974611),(113,1121515617112473664),(114,98966516703367),(118,4612172452821238980628),(122,1044962114592628775),(123,4237311749177297981555786200275051154778791982),(132,14056990977057173708821),(143,1126021967331434643),(149,981900731069595794),(150,2576175536713807476393939686580277),(154,77077212170041940461641873),(159,5792975780109901430917),(160,139103724535895),(162,1031444175731146949),(169,257522056684557133011378012180),(174,32040223829836485148057604),(175,628946386297930165079093272738),(176,116561924366501),(177,1139543212446818480),(178,139654688727166),(179,1966243),(180,9335160511064878801074),(181,1148536114761842854),(186,2576175538829833561149505236582446),(187,1315106070263595045),(188,1315106069726666756),(195,6916616149398299423720199720386615),(196,170975534678024),(197,16644702412),(198,1026919682631049348),(203,32038674285319895036256262),(204,1794264),(205,136355549839465),(210,140203236483262),(211,999908531435061383),(212,14497194129),(213,1148557009710932130),(214,881516070503235683983752314957),(215,1035927981531652230),(223,1540300897656692758),(225,8560320689428623818916),(226,762601289780547599211818008582),(227,16711688278),(228,1806001728584532012),(230,1769687),(231,38388006954214600514904086),(232,8892267487368790024334),(235,102266259734690),(236,1387137825576951828),(237,1121527164602982526),(239,61146779990770191806619569453269368848),(240,4990047236500343743664629419008053),(244,14430150839),(245,123617277219031559224901678),(247,8855504633850288939198),(248,851279296895164548),(249,16913473660),(250,940927521757171778295085572116),(252,138554371768461),(256,8620910540316525224013882622099503),(259,37783433377473435775156301),(261,1387155418165714980),(262,1720444885033271343),(263,279808000370424893023302664236),(264,631425288912419899384035377314),(265,105016045478050),(266,594274090083926928477748560008),(268,106115489980583),(269,115465033918169381509677135),(270,628947897750361596845895565510),(271,4685968444562810036279),(284,58337644395335180918816904),(285,9335137994714264248482),(286,77077913146324988097437841),(290,869296994543485073),(292,8523395679932774629508),(297,1139536611484385437),(298,1135012670489198653),(299,1071984270166769830),(302,16980426854),(303,3800421137435417001991),(305,285881050467906041277011710090654579922050751333408830),(306,15638257893),(308,126035128889805807785902133),(309,42374010715946587046437488984683856004),(313,7221384604042931439805398318759940),(314,9408956501705730130095),(315,4649875535349972517949877382022667729516273670),(320,1139528367697559616),(321,345767763420896643920314199892274473918470),(322,131956026753228),(323,131955892609169),(328,1022571721747150195295640870967),(333,9408947495606255190178),(334,12581242467601325924372),(335,4612194980716322758709),(336,120407060562062),(338,64685353525513138028863541),(339,16711491636),(340,1581239),(343,12953395252),(348,124826276807624029391740932),(350,1121523316177870989),(352,6936846556150277352340245331492868),(354,126941712344346214680379418),(355,1261100264304328724),(360,1040435979809603719),(361,16711606324),(362,1491011),(363,1139528367697264668),(365,38387564029689350561570836),(371,8681183309035657821827841908973588),(372,2040023),(376,869298643609600157),(379,1080963426908545158),(380,7969565465720518090807),(381,9335137996365947740328),(383,139101979812013),(385,851279847053607069),(386,9298276022417515315250),(391,8043753310768690528389),(392,1135011022027219100),(393,314474553079800153585719427120),(397,117571946960034927953240108),(403,11363757335096324431892),(404,106115691282594),(405,1148524020670759074),(408,136903425425472),(411,302090014420140066838627778610),(413,15348200035464847679556),(414,4685981958110806671377),(417,9224371949235441213587),(419,14905446628856175190060),(420,16644825292),(422,614090803742624650714901151877),(428,7637740256174667792519),(429,6247229771624791176886891294375942),(430,16644579382),(431,1126021967331893405),(432,136349911261205),(433,887298196832829572),(434,1040457421293019302),(435,950348591616016516),(436,124804368744580),(445,11953940565911115702276),(447,314473646090265010089291685943),(448,1031444175261311109),(450,116561924366468),(451,125358017388676),(452,125358554259588),(459,468430991934283783),(461,5152326320067807220812740979441799),(464,104913571692875084417561344014309606942356475902778571707116699805),(465,126457864577158),(468,623994323909329235074583462020),(471,140204712976591),(475,218259904036963),(482,15053020595190753755202),(484,923326993851793540),(486,932334193106534532),(488,986377388634980484),(489,981902930293694548),(491,812186592599971418775486529540),(494,1711436586065436741),(496,1477237857751433221),(497,128452353245149422426816524),(506,72543260843754245036605573),(508,13577312604388730724400),(509,68623545440669773249277383509623087148),(511,67102135271651103778979985),(513,1860056472676393039),(514,128452427041132916653998094),(549,140200685781134),(553,3837386685926659776550),(555,102762605791365006471888902),(559,139104865665236),(566,2576138397908276694651119149178902),(575,7261711771709979369254528056352851),(576,999917878962077846),(577,16711925973),(578,16711901399),(579,314474553079800153584981114928),(582,1121518367436087458),(591,6896281737245057883437319374520340),(592,2064508),(593,1139532766214004893),(594,124826092304153396034289690),(596,1130525566757953671),(597,2576175538828136249009048058765332),(598,7674768869354344947848),(606,311994441502579288907440308268),(621,9408947495057036632279),(624,1148536666665394383),(633,9335137996364336988305),(637,138554573168781),(639,314473646274736963220564008998),(641,756683909819277361),(642,40878466961410819600947843893285896328),(645,136352328237109),(647,140203236384958),(649,1139547610292068540),(657,153935319040007),(660,9408947495057036656859),(663,631423777828923345248166854813),(664,2576170584952838601561957374214188),(667,9298113868640062709810),(668,1022612829947960112727198457911),(669,131951194325124),(672,1139547611097505960),(674,139102516584605),(675,614090803816416130059610931383),(681,1481734860644581396),(684,1040457422299537541),(693,7220847338065807797775501864902677),(694,1580810202880581638),(695,1540298698364862486),(701,314474553079768606944965091376),(702,77078245480486929828659406),(703,4612235513112969232461),(706,140204243116222),(712,13429734148748914294828),(717,139104395731117),(722,140202162692246),(723,1135039063399366860),(724,1135039063399366828),(725,572019281996005463),(726,1135039063399170220),(727,519972560685200637016364630313066043916332),(731,309519165997544756919495245870),(736,1711436584253612092),(737,1139529467276329148),(746,8458299659200478544801664596746300),(747,1144046262788341966),(748,999885439006564494),(749,1080995317645164718),(750,1144046262788145326),(751,1144045712428351662),(755,15436669071),(763,596759038545247553771170816135),(771,631424684228144656839009960070),(778,7822306793146197016708),(785,116559507660869),(796,13134590746619634556996),(804,15385156547615750807578),(811,1148539962515472529),(820,71335183677961896652873934),(822,14899863697),(827,1148557008704118946),(829,555404300916011507175164883964768922746946),(831,77077913330993465621053602),(837,140203706269886),(838,2535578531065224425210870703341584),(840,17114734799),(841,3210116313280722427957),(842,1769950938648330244),(843,1787965337157812228),(845,126033542186047456325828627),(846,1823994134176776196),(847,1842008532686258180),(848,7261734061884462672133291944763462),(849,15385147558008749203476),(850,4612100396326377136148),(851,936828446482432135),(852,114859759342613973703311405),(853,3547445),(854,3800443658184345960468),(856,3318029),(857,1751958533056086060),(858,1769972931565568044),(860,972894631594729629),(863,4169432572404477100049),(864,3514649),(865,3547417),(866,3186971),(867,3219739),(870,1148538315932745878),(871,3350811),(875,3318049),(876,3350817),(878,3252517),(881,3252519),(883,3350823),(884,126035017979635242799349786),(885,1148540514888941654),(886,1783483730447679532),(887,14499618272979467206722),(888,1819512527466643500),(889,1842030525603495980),(890,14794766178158820032578),(891,14942340130748496445506),(895,15089941082393800966160),(897,537330359618613449152261136518),(898,1121521662883037248),(901,140204377366732),(902,3383607),(904,3137847),(907,3547447),(908,15827815377532200001548),(909,812186592599971418776158175302),(913,136903493566660),(917,3547457),(918,3252549),(923,12138466567739165966416),(924,3481929),(925,3514697),(926,3318111),(928,14610298737421724516418),(929,1878068121400131634),(930,1945622115810689074),(931,1927607717301207090),(932,92368775725188),(933,13208440776058034995287),(934,954843394345042004),(935,864771401797632064),(936,277330608654923736974124138512),(939,391859901187940405),(940,5111763977345377460464585245212829),(942,1148539963320803478),(944,1076480171736342663),(946,3449175),(950,1134987379439861884),(951,9150648037628500541540),(956,1580821747216007212),(957,3210116313280856645670),(958,963850593599782998),(959,1085494519158710445),(960,819735405523927094),(961,1035908187637710950),(962,1148544913472446654),(965,3416421),(966,3449189),(967,3481957),(970,3383655),(972,3449191),(973,3481959),(976,762601289780525077914945159174),(980,2271904730338006202848682145497134),(981,136354073264332),(986,3481969),(987,139103590449315),(990,1860053722890649650),(991,126039851215756280784781365),(993,38388006882169101574660118),(994,106114683756605),(995,1085498367651127501),(996,1769567),(997,17114833069),(998,1139548160786202828),(1000,14056927951404959334448),(1001,1139547611030266004),(1006,3137893),(1014,869299744127860893),(1017,8892253978219175354504),(1022,2515298597341651325548572963258396),(1024,1080981019094589574),(1026,137453652033693),(1030,14648255077280829849604),(1040,38388006967746293205090369),(1043,1035944469373296661),(1044,9408979020254428192974),(1045,1144014372185055295),(1048,1878101112252096594),(1050,1139543209829220509),(1052,1612349146651205719),(1054,1391660119317725204),(1055,67103315912816914985099409),(1056,8412688192243150454916),(1058,1085467572130291766),(1059,32039670540121858879045636),(1060,11363649242107861958661),(1062,968378385771675814),(1064,139102919237789),(1066,139101979844796),(1068,623997044287580282018168406180),(1072,15384967400829514850324),(1078,1531279404348096532),(1086,1400689311288639550),(1095,15237402456538739040278),(1098,14430150789),(1111,1787965339640979460),(1114,628947897750361596845895303334),(1123,9408654724793481052317),(1125,285879952189649323800356369704677015495351146732011564),(1126,9408924972659376775344),(1127,74357719601440902302277839),(1128,9261301474976778084557),(1129,137453652074653),(1131,139102919516317),(1132,1108005919353659542),(1135,136349240836228),(1137,170428463505427),(1143,32644834507279763577151541),(1151,37782141979267693317365780),(1159,113260906021007),(1160,15089945617330784911409),(1162,1878056575655444533),(1168,14430150864),(1170,8449590689239293116622),(1174,1540300898462031959),(1181,1540287703718486098),(1182,1720444885033271358),(1183,1540282755446382614),(1184,114860497212369227316109380),(1185,15385134050509878386741),(1186,279807698323500494243930701892),(1187,1387155418501275701),(1188,76473819441644812828483746),(1189,3383639),(1190,1085497268139008145),(1191,3416445),(1193,14093884496544566927422),(1196,1085494519158989007),(1197,4686035996358532931639),(1198,51512574883901990418802218112551149618),(1199,314473646385412919117069566022),(1200,38387564223370526038982704),(1201,1396149973036736534),(1202,17114833132),(1203,1531274456680013844),(1204,3383679),(1205,3137917),(1206,314474553079800153585719410768),(1207,1387177408264028189),(1209,4685981958110806810641),(1210,124809201172684),(1211,16980566252),(1213,17114833084),(1215,1603343596529541197),(1216,32040039506532928642973762),(1217,3800421139085556629524),(1218,2089176),(1219,3121461),(1220,9408979023552425771165),(1221,38386604889075008240279605),(1222,3416405),(1223,1031448570488528965),(1224,1720444885033402462),(1225,3449173),(1227,9076798002144061571207),(1228,63477573957288180182837350397078986774),(1229,1121531562716102740),(1230,1720444885033402430),(1231,14093884496543291547703),(1232,14093884498192558989367),(1233,869296994543542434),(1234,136905774579798),(1235,14130714927699797540944),(1236,139104396026044),(1237,1148549861274386582),(1238,262470492037476332793191841836),(1239,118211795656861),(1240,1607853794636169276),(1241,139104999612573),(1242,140204712845502),(1243,14093884491596093440062),(1244,3416373),(1245,139104395829436),(1246,15237433991081509568534),(1247,38387232159456451411697686),(1248,38387564200843730399445000),(1250,117110270566547),(1251,3514709),(1253,14020088513048997437500),(1254,1139532766213980314),(1255,1531270607113969684),(1256,314474553079809160784839688240),(1258,1391681012522254396),(1259,3121463),(1260,11437553318590417354790),(1261,9076816018191838306482),(1262,1400688211777126460),(1263,3137879),(1265,3449161),(1266,140204713033943),(1269,76171182117838041390874820),(1271,1387141674270367780),(1272,1878131345130995772),(1273,11990861078954968186946),(1277,13134644792563942072388),(1278,1396149973036736550),(1279,1139514621251829917),(1280,126035128889807458127224852),(1282,3121495),(1283,3514711),(1284,14020390286112150470763),(1285,11437553318590417379366),(1286,140203907670235),(1287,1711437685778513980),(1288,1139543209829318818),(1289,117661570228358),(1291,136901411995702),(1292,136903560536150),(1294,115464222261428487545389103),(1295,1531274456680013877),(1296,1085498367650955437),(1297,136904768676053),(1300,1148555905367113890),(1301,28412966863738020437475350),(1302,3468379737511575330854),(1303,14020088513050473668653),(1307,1085497268072390820),(1308,4706091025562391652053492483923988),(1310,563000536660975669),(1312,1531305793096949828),(1315,136904499298368),(1317,7121298993149788831901),(1318,1711498158918287452),(1319,16712007895),(1320,37783433354950489835978772),(1324,140202431103133),(1325,8560320698774472466596),(1326,169876023050248),(1327,2924873),(1330,11275468809),(1331,1139538264443338925),(1332,1148557009710989474),(1334,26297162157928486757777430),(1335,3210102802481504755750),(1336,188022327394323),(1337,136903559659584),(1340,77078097884002595636527261),(1341,118761551708181),(1342,1139536064345866327),(1343,8560320698775009263749),(1344,74357719601440902302318798),(1345,117110606110867),(1346,7674638263315883761806),(1347,1031443076219117701),(1348,1148553160883421371),(1350,120409140994196),(1351,122055791108238),(1352,14020088513050473963612),(1353,1794256),(1354,70126147164347284642439316),(1355,14020088513050473570349),(1356,76169410996188443938291852),(1357,188023401275411),(1358,3210012724991399206932),(1359,563000536660934709),(1360,5172638445975168381472340079837329),(1362,127558718431395),(1363,118761551200325),(1364,118761685901511),(1367,1540298698834763798),(1368,116561924366471),(1369,1085498367650930864),(1370,124825649627337670324174870),(1371,1531292598621872157),(1372,12101573076290661130248),(1373,936845491261546632),(1374,14093884498193834369118),(1376,314474553079809160784370073648),(1377,314473646274736963223181254703),(1378,1121523316177813670),(1379,846771848238760081),(1380,1873554624960036872),(1382,1040450275608510671),(1383,1108005919353659590),(1385,272378244514514778272236494870),(1386,72846304058987637320040653),(1389,76473007681314534593249460),(1390,16174997649),(1391,31435281412782840919547912),(1392,8855365009064546492550),(1393,1031443076219510932),(1394,279807698323500495343442067494),(1395,34156213174254881670037540),(1396,124826276857169123924820030),(1397,14497276112),(1398,14698610903),(1399,14020088513050473963580),(1400,572019281995890755),(1401,1540347076876484630),(1402,9334836222201068494996),(1403,8855473099851636269140),(1404,1035945576267300947),(1405,1080981565830127687),(1406,104463672131679),(1407,8560320698771720708229),(1408,1477288986652835848),(1409,12101573076290526912520),(1410,13208364209916567281702),(1411,999903582626168977),(1412,1148557009979170978),(1414,1085464276951466120),(1415,118761685901457),(1416,9150557956290641444996),(1417,1139516821281816738),(1418,932341889620869256),(1419,1139536064413335652),(1420,1544791852162007047),(1421,76171182117838041390915780),(1422,999919526551462030),(1423,93701159967618915289718806),(1424,1130533264211607716),(1425,1139540463466348708),(1426,9408947485157673500834),(1427,1909596069181636702),(1428,8191223658023996309654),(1429,257522057164172478927826354196),(1430,8195039304452853096163089016373292),(1431,140200686092464),(1432,779215654804922503),(1433,999917328870719671),(1434,118761551274131),(1435,208924121587772),(1436,14020097521898996146236),(1437,1711436584052072507),(1438,136353871487108),(1439,1720444884831576111),(1440,17114833079),(1441,1139542110049312935),(1442,1396146124343336982),(1443,218257487446025),(1444,125358352932996),(1445,140204713099454),(1446,93098061459272188503171076),(1447,1031442526463230085),(1448,117277168147375130702946308),(1450,108312969494662),(1451,70126220933327874010955926),(1452,69521425950599287018021011),(1453,1603340298196131925),(1454,1720444884026376251),(1455,1085481321462112396),(1458,981902380337037398),(1459,1711471770773463132),(1460,277331515939669825596911108140),(1461,1842008535035191302),(1462,14020097521898996146268),(1465,136354341765205),(1466,3800443658184346230804),(1468,16710983734),(1471,959370085260206213),(1472,999912929481638033),(1473,4685981958660562739208),(1474,38385793119740276307787798),(1476,13208364209916567371863),(1477,923324245609709713),(1478,631423777865852867689424634001),(1479,923341288241266833),(1480,140204713058509),(1481,936845491261546636),(1482,1085481871150817420),(1483,792713258406576263),(1484,140204444549336),(1485,108211478923908868997890135),(1486,17114800341),(1487,1531292598487629853),(1488,13134644787616005505101),(1489,130307430326404),(1490,126035128867289459990233148),(1491,846771848238809233),(1492,11437445232199360462895),(1493,421967749342159459622661963987299036446724),(1494,108210962388052657274740804),(1495,1720444884026400827),(1496,9408961004756541432034),(1497,14020088513050138124341),(1498,120407060545676),(1499,139105000104165),(1502,631424986976148929156377723030),(1503,1612350795918622799),(1504,756687760325156996),(1505,120410819035284),(1506,8892375604550803300525),(1507,1139543208554152093),(1510,100616589467780),(1511,815243902068105350),(1512,1540287703718486038),(1513,140204712665245),(1514,136905372770519),(1515,6936846556150277352341345514569732),(1517,1387141674538803220),(1518,314473646385435442613838397520),(1519,936845489248239751),(1520,1080990367291875392),(1521,1477242807164370961),(1522,71335183677954199131553924),(1523,16711925975),(1524,869298093988085922),(1526,37783101291044111051563044),(1528,1540278906820018231),(1529,188022797295635),(1530,1387141674270367764),(1531,38085074455495893286748226),(1532,11363757346092111814709),(1533,118761551708293),(1535,2089168),(1536,126035018141776923609833493),(1537,9076838537839242788999),(1538,9335133490566424862929),(1539,9335137996365948010660),(1540,140204511518913),(1541,1148550411030347951),(1542,1144046262788145343),(1544,16175054993),(1545,113812205592726),(1546,1148555360108077278),(1547,1540287703248683030),(1550,140203907473598),(1551,14021056788619625930829),(1552,14228693133),(1554,9335137994715606663337),(1555,139104060186781),(1556,1855516035382657060),(1557,136904768807125),(1558,17114710206),(1559,30830043577577798159613956),(1560,136903493566612),(1561,8043735294171023548500),(1562,51344007512730298545539453113579569196),(1563,981901280825409620),(1564,1769950940997263366),(1566,136905372786904),(1567,136904701681880),(1568,16175005903),(1569,1139547061274574974),(1570,8781582528674029494438),(1573,139102919516314),(1575,140202431103130),(1576,140201759989950),(1577,15385147574503101579341),(1580,11437553318590417354774),(1582,11437553330685716389941),(1583,13577312605488242237457),(1584,1135039063399170237),(1586,596759038582150068909053886598),(1588,2576128490155799620174094440783916),(1589,136905708339413),(1591,1769679),(1592,100066027642934),(1595,140204712812706),(1596,1860038328989499447),(1597,1139548157497426082),(1598,15385147558008279416877),(1599,131957436235919),(1601,1148536116573946006),(1602,16175055053),(1604,1148557009912316066),(1605,9335097462319832539309),(1606,140200551743650),(1607,4686022490505305563183),(1609,8560320698774942154901),(1610,14094316844858177626215),(1612,1148554810352263394),(1617,14430150852),(1620,136905372655785),(1621,118761551200339),(1622,1824004582758588422),(1623,138003005079700),(1624,1720444884026613847),(1625,2576128491667288936085707345477676),(1628,119860794368133),(1629,1139548160786006189),(1630,124808865546388),(1631,12876304794493026664514),(1632,1747451633954234372),(1633,810733704968315012),(1636,8191178622027722571918),(1637,1139542662422659285),(1639,262471399174598936929398964252),(1640,549710667369995814319500083332),(1642,864795044384989340),(1643,13503521126143398363185),(1645,1396163717401862197),(1648,117661570228361),(1649,1139543212245418153),(1650,9076870068535266394247),(1651,14093884498193834369086),(1652,75264155684703894810968198),(1654,56494705102120269701302147541570387988),(1655,13208364209916567281715),(1656,131956831748201),(1657,12101573075742046683204),(1659,1860038328989442086),(1661,139105000005837),(1662,126045163959114853190877234),(1671,115457101795693092269465647),(1672,74357424408491479600349390),(1673,140204511797431),(1674,1387207095547764772),(1675,153941627289608),(1676,1540287703248429078),(1677,1878047778421571637),(1678,14020088513050138288205),(1679,1396214294936739878),(1680,9187519006128649609381),(1681,1044961022799651021),(1682,1842020080779714564),(1683,1711436585125765173),(1685,11806479219254303899693),(1686,13577312605488242360365),(1688,1148557008704356527),(1689,1477237858758156356),(1691,32040297616812779986280454),(1693,945894393560867997995703517246),(1694,15385147574503235821645),(1695,1004372543476129879),(1696,140202431127709),(1697,13208422760010325221414),(1698,111225344837124888371527727),(1699,1012738319093439253098075930628),(1701,9334975841486903722141),(1702,17114734737),(1703,1531279404482338836),(1705,15237506058024617959431),(1706,14020088513049668362285),(1707,13208440776058035019863),(1708,1932092074602184724),(1709,14093884496544365289527),(1710,846853755896435892690528419860),(1711,1022576859681883557469633372182),(1714,140204377293012),(1716,11363649248705133256724),(1717,9371702656311170416727),(1719,1711436585125814331),(1720,9335174025162899783893),(1722,227056332455986),(1723,8560329707622524969126),(1725,119688268305299409180672066),(1726,1139516821348941981),(1729,140204713124030),(1730,14698610896),(1734,14497210513),(1735,1035947774888738918),(1736,1085495067505197167),(1738,3800484193329906098198),(1739,119860593524904),(1740,140203907596463),(1741,74356280566225577106915463),(1743,14020088505352482988085),(1744,114859316620751259287593005),(1745,32040297805993102333558828),(1746,63638818702590945100217602004863827974),(1749,1540278906819895303),(1750,13134550211474074664996),(1752,116557896908809),(1754,13134568226422474448981),(1755,792729751416569992),(1756,139102583947432),(1757,1085469776657326242),(1758,9334836216703174738065),(1760,9335034403677772824780),(1763,1035947775090065607),(1764,1324114369768120326),(1766,9408884439714182652111),(1767,51177813418727112107920468847133605894),(1769,1842018981268070406),(1770,56494339979131811446129349467662991366),(1771,21104029996757999467943174895263260718),(1773,1477237858623922246),(1774,14093884496544566591535),(1776,11363685274753373192237),(1777,67133762608537995128238390456628027445),(1778,16175055055),(1779,609133602681357510002217107588),(1780,3210116308882340356116),(1781,1387177408263913501),(1782,9298240007366002319508),(1783,1139528367697477686),(1784,38388006967746293205229633),(1785,32038895686787773938122796),(1786,1121523316177797284),(1787,7121226927858028544140),(1788,136351724003460),(1790,37783470270965980770877486),(1791,1720506464261365885),(1792,1616849447609221125),(1794,5963285946135329002508511487385605),(1796,12282306612),(1797,16644177929),(1798,74357830281905344559308966),(1800,136354073288849),(1801,111527465611576749402406934),(1802,16175005841),(1804,16644276289),(1805,76473745618638074657022121),(1807,1974479),(1808,140204713050340),(1811,122060287877265),(1812,269902968529932455462302138396),(1813,16644571292),(1814,9408961000907847622825),(1815,129757943210147),(1818,421971072473048146018559333621012361478166),(1819,1531274456545263635),(1820,520010942184180885987145490672198227517491),(1821,32038895664264827462058000),(1823,945897415875457571913424764975),(1825,17114316911),(1826,1121476580557750326),(1829,11474370266987869544486),(1830,9298240007364928577684),(1831,2535563671855448907461402672087084),(1832,172884213875458018691234231915361341915180),(1833,1301598570319036460),(1834,14093884496541143916583),(1835,1720444884026351671),(1839,16644177985),(1841,136353803837505),(1844,140204377104438),(1847,16175005901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1142d8867d02c9 0x93c21880cd0bfa 0x219448086030abe 0x15c47c829f10da) (w 0x25a44e381590fee 0x33c4a387010e12 0x22cc172800711ce 0xba4482803f038e)) (q (w 0x42425540578176 0x2e640b2831d1672 0xb9400388650abe 0x124461e8901007e) (w 0x22cc05d890500ae 0x3692066c2e9038e 0x16c4255867d0182 0xec6728641063a))) (q (q (w 0x2a1c5cc877d02ca 0x33447c84fd0aae 0x124459a8c3d1202 0x71c45982e500ae) (w 0x96c14582d50c4e 0x241400e8811000e 0x7601f80bb05d2 0x15e330898717e9)) (q (w 0xc8c2dd89a71bb9 0xb9415a88b8819b 0x190c1fd4109807e 0x71e2ab8c2a822f) (w 0x25ba137c2e50e09 0x32aa159c0c714ba 0x2fc4768d750922 0x2cdc02b81e10f9e)))) (q (q (q (w 0x2ec12d86270212 0x15c401f8007003a 0x13f42ab82c98aee 0x2772167c90b10d6) (w 0x2e1462e81cf0bc6 0xb8e32080f305ca 0x3564384826f128d 0x157c63588e9019e)) (q (w 0x1c079862710ce 0x33a2137c01d007e 0x356417342ef8076 0x189c63588b1019e) (w 0xfc003801d01e6 0xb7c1918da285cf 0x7846f4874705d6 0x148406784371ab2))) (q (q (w 0xcb632080f304b6 0x1441108afd1459 0x2b1445a838b00aa 0xec0d18ce50506) (w 0xb7c4048b350e9e 0x1c31382ed05d6 0x155c27e801d007e 0xcd6248885d0ab2)) (q (w 0xa5c28c89f10e1d 0x30a20d8c18f0362 0x216425f816d0a72 0x1440e5822102a2) (w 0x22d429f8ce900aa 0x22c419a81b1158a 0xb9c33a8641065a 0x2ec12d862710ba))))) (q (q (q (q (w 0xfc00380f308d6 0x6c62ab84fd003a 0xad40e3c1c710c5 0x1c01f8627065a) (w 0xb9e2ab84fd003a 0x39c29b82bd1bed 0x3400284910752 0xad430385d1187e)) (q (w 0x9c4173816503b6 0x2ec003803f04b6 0x13f400e816708d6 0x13641d042bd8aae) (w 0x9c43138c6b101e 0x13f40b380bb007e 0x76c2e881c70aae 0x55c17181e102ca))) (q (q (w 0x155c15e81b105ca 0x189c167826f09fa 0x742f0803f000e 0x15c08b87008363) (w 0xa2c16a80ed17ea 0x12bc17583fa822f 0x2d40f087550966 0xb54067843710da)) (q (w 0x7c3dd40b58516 0x33a420d818f0bd2 0x2c942d88b3109e2 0x59426c8bb11c5a) (w 0x564171880f0fea 0x2d445882e502ae 0x11ac0038627056a 0xfc2f08167003a)))) (q (q (q (w 0x7e0d885510b06 0x7c08481e111d9 0x7401f80070c4e 0x30c44ae8af2803f) (w 0x2fc38b894b0a72 0x2ce402b87db0f9e 0x160c079825b0c4e 0x2e640b286410362)) (q (w 0x1c01f801d0922 0x63c17782828213 0x71e00e846b0c4e 0x3384002818d0a09) (w 0x33a40e581d50ba6 0x189c45a85430a7e 0x74235803f04e2 0x2a9c5f1418d82ce))) (q (q (w 0xbc3a787f101be 0x1c4c39c818d0346 0x202459a81c7052e 0xb6417682eb05be) (w 0x2e640b282e30212 0x7c24882c9056a 0x1c079803f04b6 0x1544280801d0bc2)) (q (w 0x2d44cd401f8362 0x7401f80070c4e 0x7e00f886b0362 0x141c0678d590f21) (w 0x189c635862310c6 0xfc003801d01e6 0x13dc0d885510b06 0xe4c6ed40b5803e)))))) (q (q (q (q (q (w 0x2db41918d37135a 0x336c14b8da11a4e 0x1aac201873b0fae 0x1e443c7843d0e2e) (w 0x141c19b87930f12 0x3cc12d828b05aa 0x42632085510b06 0x1c8a0c6c2ed00ad)) (q (w 0xb8c45c810906d6 0x124415a8b9902ca 0x7401f80070a42 0x7c27b861d0362) (w 0x10b42784109816a 0x201434285cf12ea 0x203c3fa816509b2 0x22c40ab815905c6))) (q (q (w 0x7401f80070c4e 0x42415a861d0c2e 0x7c27b88ef016a 0x740d885830aa2) (w 0x18ec4c2401f807e 0x31bc2658284816b 0x7a084c1a909de 0x31c0c640b5816a)) (q (w 0x11a41f28284831b 0x218c0cc84f518de 0xae20d4c0bf019e 0xb1c35f86bb06ea) (w 0x12fc142842d0fd6 0x13bc0cc84f518de 0x6a42a885e101e6 0x148431d80b502ca)))) (q (q (q (w 0x742f08007007e 0x7cc00f855f0362 0x2ec0f9401f8176 0x156c2af886e816b) (w 0xad443741a9803e 0x378433041b1917a 0x271c6ae41c785d6 0x1d0c3a386c30ec6)) (q (w 0x23b406784370e8a 0x15d448f855b18d6 0x1c079825b0c4e 0x75600e803f003e) (w 0x20c5098d211be9 0x2942e38c2103f2 0x10c42fe85ff014e 0x2ec4318db1049e))) (q (q (w 0x189c635801d08d6 0xbac69b40bb80b6 0xa5c4a383210646 0x356438a870919b6) (w 0x1484086805f0176 0xfc00380f304b6 0x2d432081d5003a 0x89c2188d908177)) (q (w 0x5645c287f5039e 0x2ec067833105ca 0x59400380f3007e 0x189c635801d016a) (w 0x36ac26182768177 0x33c21b886d127e 0x1c344a58c5d0662 0x2ec35e86bb131a))))) (q (q (q (q (w 0x3cc01f852118d6 0x59432081d5000e 0x2ee00e8627016a 0x253c3d681c70dfd) (w 0x80c66b81591372 0x256c0e7870f0986 0x22f41728b8518ba 0x148405d886f056a)) (q (w 0x1c079803f04b6 0x59405a8641003e 0x305205dc1a9003a 0x2ec64c861709b2) (w 0xb9415a88bc8177 0x35644378709128e 0x2ec63588f1019e 0x7407986270352))) (q (q (w 0xfc05a801f000e 0x2af44b58b38800f 0x17bc1ec820e803b 0x5c4573401f8bd6) (w 0x282a01fc22b0b0e 0xc5c18d40b59c96 0x5963148ace8177 0x3a4027861b1a25)) (q (w 0x18ec550404f800e 0x353408484d909e2 0xb1c6a7836b10ce 0x1dac361803d1306) (w 0x13c23a8763131a 0x1c4348391086e 0x13c06782d2809f 0x6a62d58864809f)))) (q (q (q (w 0x20120eac4bf09a6 0x219c28e86170c3a 0x2174250829f18c2 0x8e402988631b72) (w 0x37c01a80330052 0x2b841fa813b01ba 0x109c2168cb910de 0x1c400288230862)) (q (w 0x12fc26c8d6a8067 0x1fa43cf8d3a806b 0x78621887ea83b7 0xdcc38486b316a1) (w 0x260c6ac81930c46 0x33c16f82eb14da 0x36e415284370942 0x3cc12d886b10c6))) (q (q (w 0x21ca107c8650722 0xb642c0865d0ce6 0x1e2c48a845b1b6a 0x9be067854d131a) (w 0x106c2188a650779 0xdc4137873515d6 0x123c5ea88670a9a 0x1c434844f041e)) (q (w 0xac402982ab10b6 0x39bc6208d9684df 0x9bc43184910332 0x13640ea887484df) (w 0x14c107849109de 0x11ac15582b110b6 0x9bc437800710d2 0x754174886483ab))))))) (q (q (q (q (q (q (w 0x1894265852883ab 0x162438d426f800e 0x1b7c5a642778b06 0x5cc59542838d3a) (w 0x137468842a586f2 0x94425642ab888e 0xac65a28d4484a3 0x21c215ec4e71701)) (q (w 0x32c08642c783aa 0x64c14c42c980c2 0x64c0ca80b2859f 0x2ed417e80808167) (w 0xe8a040c3cb151a 0x1d4542809f009a 0x393c5ba42e38bce 0xa542da82610166))) (q (q (w 0x114c0c98d2b15a6 0x10dc23a876b0e2e 0x2d1a173c0f30722 0x53c086810f015a) (w 0x28bc63f80b30dda 0x189426c86a10d16 0xc5418b882b051a 0x1dac3b3879b05ce)) (q (w 0x10dc22984750326 0x21a467888630722 0x1aec43880070922 0x21ac42f87250f9e) (w 0x2b6079828b10de 0xa36434800710e1 0x14a173c9af00a5 0x2d7c6cb42ef81c2)))) (q (q (q (w 0x8f45498c8500ea 0x10c426c8d99118e 0x5645cf87eb1006 0x2fc40298763131a) (w 0x75442e8823041e 0x10dc00388690722 0xa6a107c86510c6 0x256c42d423d89ca)) (q (w 0x53c109809e8537 0x23647138d968637 0x38401b432d89a6 0x4bc1098148806f) (w 0x2bc058813b01c3 0x28c05080290e92 0x188c22c412f9046 0x165414e80ed10ce))) (q (q (w 0x365c43183f10b02 0x27fc0a68873099a 0x14c05780d9042a 0x7b41098089010e) (w 0x2845e7874910ba 0x208c3538239014e 0x1a2076c133017e 0x12407040698106)) (q (w 0x4cc41180a3025e 0x2f02024c0ed00d2 0x133404d82a1151e 0x1a6213842d1b2e) (w 0x218c590829f10cd 0x3641a1887318c2 0x1d244ff805303e2 0x21740418087179e))))) (q (q (q (q (w 0x133403482390636 0x10b4213886f1b2e 0x208c09980490862 0x1dc5ca89fe8093) (w 0x387c5498c371376 0x13c2034c8370862 0x26e26988d707a6 0x124a070c42d1865)) (q (w 0x12fc2d588eb000e 0x13c4076c8e711e2 0x25ec47b806901c2 0x2144029809b060e) (w 0x3b447b409b80a6 0x1a427884d909a6 0x2bdc2a78ad281db 0x50444c88f711d6))) (q (q (w 0x3fc21a8c77062a 0x27340a788e701d2 0x38408e88d70542 0x20dc04180ed09d2) (w 0x26c138806911e2 0xa4043831a81db 0x19bc03883f513fe 0x2b8432683430a76)) (q (w 0x10b421384e901c2 0x13c40768069106e 0x5042d588ea8053 0x136426988f711ce) (w 0x26c1388029097e 0x13d2014c06911e2 0x13bc01484cd01c2 0x5ec02940298052)))) (q (q (q (w 0x26e144805280d3 0x14a070c27101cd 0x35c02940dd81ba 0x39e0bf805281af) (w 0x14a076c2710615 0xbd4029412f84ce 0x5060c080528267 0xaea0a4c18500a5)) (q (w 0x9c415b417b84e2 0x606138830c82ff 0x14a0c2c30700a5 0x9c405c41f18606) (w 0x84e13883108173 0x14a10ac6b900a5 0x2d0c02940bd817a 0xa264d9805284cf))) (q (q (w 0x335214ec54500a5 0x231c02942a184e2 0xaee6458052856f 0x2b6a025c2710095) (w 0x9c466142f584e2 0xc1e1388a988607 0x2822182c2710609 0x9c4418430b84e2)) (q (w 0xc4654a8052861b 0x14a18dcbc500a5 0x9c407242f785ee 0x36e06d805281cb) (w 0x14a138c77f00a5 0xdc0294135826a 0xde44e78848806f 0x23cc00388ea80a7)))))) (q (q (q (q (q (w 0xcd62668b648663 0x260219bce3f01ed 0x190433e893d0802 0x17fc1f2851e8687) (w 0x62414b43778b2a 0x238c72b8baa8313 0xa943df870f0fc2 0x232447e80cf06e2)) (q (w 0x2d40c984f904b6 0x124466540b5863a 0x140401f80b511ce 0x24142d9854f0bc2) (w 0x269c4db40b58152 0x13bc27a84bf0836 0x31ac4bb85810b66 0xa2c248817f0aca))) (q (q (w 0x22cc0548905063a 0x5fe47c854f1206 0x1e544e38bbf19d9 0xb644a387010e12) (w 0x180430186470cde 0xef21bcc0cf0c7e 0x6c22d84590ffa 0x82c0e2835b1756)) (q (w 0x1aac4c689e311c6 0x1f843f181950e2e 0xde44a984ff0fd2 0xb6c408825303fa) (w 0x5fc47380cf02ae 0x20ec47e80b511f2 0x16cc2a7825b1192 0x22cc0548905063a)))) (q (q (q (w 0xf447d417f9206 0x2b1c15b41c58662 0x4641e442db83e2 0x5440a687ab0106) (w 0xcfc6fc852f057a 0x26a15ec1670c62 0x2492099c12f0266 0x379a198c48b0882)) (q (w 0x225423280af132e 0x1694268862f0882 0xb740f5435b8916 0xbac0b88bec83d7) (w 0xe862658c1086f3 0x7d64dc894f03e9 0x252c4de899908ed 0xf425043ab92d2))) (q (q (w 0xefe00388be8763 0x198c5d983df0b21 0x2d7429843fb85ca 0x107420f896912a6) (w 0x25143c482290456 0x13e41b88db512c2 0x3302114c5b30a9a 0x286448140bb8176)) (q (w 0x1114221812a87fb 0x15602a8d9a8257 0x5262cb81490a3d 0x1a1a204cce305f5) (w 0x39bc6cb440f8656 0x208c24644118332 0x2a5a209c4d310e2 0x19043558c350fb6))))) (q (q (q (q (w 0x105e2418870882b 0x21c4003803510d1 0xd620b841310ca 0x21c401a854110dd) (w 0xd6209886514fa 0x75442e895b10e9 0x216c4388417097e 0xd4439841310ca)) (q (w 0x10ee20b84d90873 0x1042226c4d9082d 0x21d400e886f09ae 0x10ec16982e5089a) (w 0x2174003886910ce 0x21cc20b84bf03aa 0x7643880350922 0x158431e862b0535))) (q (q (w 0x104c43281d510ba 0x12444398417097e 0x7600e8871006a 0x18ac63585491735) (w 0x1f8c3b287990872 0x744378abd0b66 0x104c432800710d2 0xd44398417097e)) (q (w 0x105c26c887510e2 0x4041d18164803b 0x389c19684ed1b2e 0x123c3148b0f09a6) (w 0x317c43288710fd6 0x17842908cf10b56 0x2af43f287b50b66 0x123c0d4403590ba)))) (q (q (q (w 0xd6163803482cb 0x8ac13c81e50bd5 0x79c1a741a985c2 0xa1a0f3c22b0bd6) (w 0x5643f585e102ca 0xb1c42e886510e2 0xd400e88630762 0x219421b893a806b)) (q (w 0x218c3b2887117aa 0x59601a886f003a 0x16040ac81e10be9 0x15842d882d31766) (w 0x21c432089911056 0x218c43283b1127a 0x21c20f0c675003a 0x1f543f181e117aa))) (q (q (w 0xd601a886f02ca 0xd601a82c710b9 0x208c6dc862f0355 0x23446cb4165803a) (w 0x136c27584e10afa 0x13443178bd5091e 0xd443a852110e2 0x2b408487ea8357)) (q (w 0x13c42d820f02b2 0x21c41c884711296 0x21cc0d58865086e 0x21d4163885d02ca) (w 0xd600e8863006a 0x4f2084c65111a5 0xa320b2c07101ba 0x10742f44035806a)))))))) (q (q (q (q (q (q (q (w 0x12fc5f388708357 0x7fc6a141e1806a 0x2b427741ff967e 0x216c1078bf11296) (w 0xd425f8391009e 0x218c43284370762 0x75442e800710d2 0x2b600e81e110e2)) (q (w 0x1f3c62987e704c5 0x16cc3b18a070e4a 0xe442368c17111e 0x19041bf831d086e) (w 0x218c42f80f30762 0x21740038869003a 0x21d4438850103aa 0xd40f08865015a))) (q (q (w 0x1fac281833c841f 0x4ec024813684c7 0x365c1ff811d00ea 0x10b42138bcd070a) (w 0x208c13184f10066 0x75442e800710d2 0x219443880ad10ea 0xd425f801d03c2)) (q (w 0x30440ac87ea8067 0x83c42d803310de 0x21c40ea885d097e 0x264c55b4033806a) (w 0x95425a86630faa 0x21d432080331006 0xec443881d5015a 0x218c0f088651b72)))) (q (q (q (w 0x3f42444033803a 0x2ca01ac6370892 0x26a024c4571676 0x325423f40ad9482) (w 0x14a07ec5b30c06 0x1534146405381a6 0x21c2069c03310ce 0x197422d41d585d2)) (q (w 0x30c5a38d7a83c3 0x353c22a83b9175a 0x1d9c4c687390f36 0x13e421b83b10ec6) (w 0x38146a340c38722 0x130c2bf83c50dce 0x13c43a86410982 0x11c460b8a7110b6))) (q (q (w 0x34c1c880c317e2 0xec442f886b0c46 0x1c43484f9086e 0x219400e886310e2) (w 0x76019886703aa 0x5543fd40338466 0xd242788e11009f 0x12441e783c71036)) (q (w 0x135c33640c398de 0x384470589c081a7 0x20d40c5892f0836 0x24dc079804b1232) (w 0x30c5e9884f1206 0x124424583cf078e 0x2f4448140c398de 0x83e15a801c83ab))))) (q (q (q (q (w 0x98e061825588be 0x89213cc1551035 0x94c10c8233065e 0x102c0aa881b0602) (w 0x1fec42784f1081a 0x83c145817b0cda 0x243210cc263099e 0x1afa10cc219041e)) (q (w 0x1fec5ab855101d2 0x92c0de81b3125e 0x25fc49741b3849a 0x116429188471bca) (w 0x26343c586c100a6 0xfcc38787151372 0x14e1b880cf1246 0x3a4244861918f5))) (q (q (w 0x2c4c1ab831512c6 0xe640d9863300a6 0x33c1b8801d109e 0x30c22f88f3099e) (w 0xcbc62242338432 0x6cc11985d3033e 0x33c22f84cf0732 0x30c479801d06e2)) (q (w 0x3ec09241b38432 0x2c4c0488c13029e 0xf3c1ab8d7d05e6 0x7bc3394091899e) (w 0xf1c048824d06aa 0x74427845f0a02 0x18e2048c2190186 0x106c2c083bd14be)))) (q (q (q (w 0x70402d84f10ce6 0x5b4280892f0ad2 0xdc406784f91656 0xd440d989190a9a) (w 0xa4c0c7801d06a6 0x14c048831504b6 0x117c267821911e6 0x117c2678de50186)) (q (w 0x13c2029c20f0186 0x19dc10e84f508f6 0x18cc27e81671a46 0x312c05c81688123) (w 0x24644a4801c8173 0x15442a6866b125e 0x1eac4868ba305fe 0x288c576884f05ea))) (q (q (w 0x152465188950916 0x1eac0038d8e8187 0x206c608804e824b 0x1214326866f0602) (w 0x14c2a681250992 0x5a62a4824d02c6 0x720d9ca4f1219 0x5a62a481b302d2)) (q (w 0x19340b183810709 0x213c335823b0812 0x15240b48bd50b26 0x1eaa061c0530186) (w 0x18cc27e80b90122 0xa2c497854f1232 0x24606180530a92 0x5a600382b519e1)))))) (q (q (q (q (q (w 0x24bc04885511219 0x2462048c0c302d2 0x240c2a780c38096 0x5a60488169125e) (w 0x83c22f8c2505f5 0x153406141b38a92 0x6cc15a8903121a 0x74029809102d2)) (q (w 0x2e443858c0a8123 0x1c02061c84f0656 0xb6454e827b1abe 0xca441a835706c2) (w 0x28441c880c3126e 0x3cc15a884f1232 0x74126809104b6 0x30e1fe804b0b36))) (q (q (w 0x35f40b4c2790ff5 0x213c26983291822 0x5ea0d9c0c30b36 0x6ce14581b3049a) (w 0x6cc0f7cca90039 0x2d6c48540c38186 0x29f44d18be88367 0x193c2e184911206)) (q (w 0x19cc33788550b3e 0x86617f80c302ce 0x13c40868e111c15 0x16ac55a84bf0d76) (w 0xd8448c85b30722 0x332a119c04b125e 0x98e248823b85ea 0x24402980f30466)))) (q (q (q (w 0x86418083cb0186 0x25942cf8e208433 0xf2c1318219126e 0x8661fe80530186) (w 0x106c2d88e130bd1 0x8ce38584f10d16 0x12fc043843309e1 0x175c49b82250b56)) (q (w 0x3cc49783510466 0x24641c88453031e 0x12c048801d1346 0xbcc335858107fa) (w 0xa14326866f1626 0x30c0b380530432 0x2bb411d4091841e 0x30c02980910916))) (q (q (w 0x63c28881c08123 0xa5c0c180670172 0x1c340748b3d08fa 0x21c0bd870102a2) (w 0xb645898329128e 0xa2c3378cbb0cd6 0x193427788f304b6 0xba42788433048a)) (q (w 0x312c09184d30122 0x30c0b38053050a 0x30c142864d0f9a 0x309c13c405380a6) (w 0x14c21683e70ff6 0x95426982e909e2 0xabc00e40538122 0x233a029c0530123))))) (q (q (q (q (w 0x55c40740b98816 0xf40ac87f50052 0x241c4d28b4a8053 0x3862061c315063a) (w 0xa9c02988bf053a 0x35c20bdc2a708be 0x22fc10cc4911c36 0x1c5c0ed42338502)) (q (w 0x24bc621831d18ba 0x2e443858d9883b7 0x1fec25f8c108477 0x1c54503815908ee) (w 0x2f1c11d893718ba 0x15341c8881b03b6 0x12c48c80f302ae 0x76e10c884f121a))) (q (q (w 0x13ac05a84d9120d 0x35c42b38901180a 0x240c003849111f6 0x8cc0bd81db11f2) (w 0x136453441db80a6 0x240405a8907134a 0x59c22f8007038a 0x387c19a40b58052)) (q (w 0x1fdc6dd8c1109e6 0x238c5d58159057e 0xb543df870f1752 0xa9441d88fd0516) (w 0xdc40a9817109f2 0x30c067854d04b6 0x2d42b3802911ce 0x2c5c22f8007038a)))) (q (q (q (w 0x5ec029823303b6 0x16aa05ac01d0053 0x30e07985b308da 0x27f20a9c62f0479) (w 0xc8c38689691caa 0x19c03288de82f7 0xf2c21941c5803a 0x382400e41db879e)) (q (w 0x5f60be801c8433 0x72119c5a703f5 0x190c4e5423b8ac6 0x6860d0801c847b) (w 0x241a122c54d1b69 0x250212ac8f7007a 0x2d2131c98d129e 0x25343fb42798ac2))) (q (q (w 0x74014859302b2 0xa602982791166 0x226c13cc2ad0039 0x72014c0290503) (w 0xaa444d428d854e 0x20ec584429380a6 0x19f214dc64b1b06 0xab444d429d934e)) (q (w 0x241c00e829302fe 0x23ec01489010536 0x240c014c28d000e 0xa4e2ae801c82ff) (w 0x14a2073c0e70039 0xa6e317867f0f0a 0x72034c0690039 0x68c00e42a58aca))))))) (q (q (q (q (q (q (w 0x5060a0801c8347 0x720cfc19f0039 0x29ec5fa42af9346 0x91c0fd42bf9372) (w 0xb1e43e8962848f 0x1312169c54f1231 0x159c2fa42e18782 0x14ec00385df003a)) (q (w 0xf1c46f836303a6 0x74e33a83eb07ca 0x213c312856718d5 0xd8c0e98857003a) (w 0x70400e41d38a76 0x7415a88de8383 0x74e0e98386856b 0x2fc00e8057054d))) (q (q (w 0x11943c080170c82 0x184c315876d0b02 0x15846358c071c5e 0x20bc5aa83690a76) (w 0x12440e98363056a 0x31aa00bc363109e 0x215c46f85610c4a 0xd8c29d81d3002e)) (q (w 0x15845528384802f 0xd8c00b884f0a76 0x7200bc0170712 0x32a442741d38ace) (w 0x1e02153c01d0a76 0xa9c42782ad016a 0x1db400b87b7003a 0x5c39187aa854f)))) (q (q (q (w 0xf241e883cd06ce 0x7bc29d42ad854e 0x1db41e88dc10f56 0xab415383cd0792) (w 0xa9e00982a6855b 0xc2a15ac4d10dd5 0x18bc26d42f38aee 0xbee06f830e85eb)) (q (w 0x94217fc3c715a9 0x34f41d84251885e 0xc2e2248b588603 0x12f2187c5c90bed) (w 0x15c45b4432d8ae6 0xcd62df8ac2865f 0x1ea21a8c0070a8d 0x22c1ac43538ae6))) (q (q (w 0x4d600981348117 0x5d20ffc20303fd 0xb940fa41758b76 0xa6e195829a83eb) (w 0x14ba195c2e50955 0x190450e435589be 0x23e047839a86b3 0x30021b0c0cf1bd1)) (q (w 0x13e46ca82450cb6 0x14040d9801d01aa 0x1d8c3c58dad1306 0xec42a68437182e) (w 0x8fc00e40d586e2 0x8fe120801c8367 0x72120c2430039 0x93400e42438496))))) (q (q (q (q (w 0x936127801c8497 0x7211bc2370039 0x6f400e4235846a 0x19e033801c837b) (w 0x72032c0650039 0x67400e41bb8376 0x60e0c1801c833b 0x720dac1b50039)) (q (w 0x6e400e41b7836e 0x6e60a0851a803b 0x6e2127c1a10a85 0x18d412743638476) (w 0x9140f08914849f 0x1e2c4c680cf06e2 0xda617488de83c3 0x1c8c30981d30c79))) (q (q (w 0x5e46f80170a76 0x5e00b849111bd 0x1e0c1bfc3910d25 0xb941b4877d000e) (w 0x391415680170e9a 0xa3446f820f0e9e 0xc4657401791be 0x42c5808cae855b)) (q (w 0x9345864369817e 0x30ba1cdc0710713 0x11e02383910592 0x32c086801b04f9) (w 0x14ec06f83f48037 0x2c540538083085a 0x5f40e043a3813e 0x112464143c18482)))) (q (q (q (w 0x8fc03380a68793 0x38dc34e407380e6 0x83c45b43cd995a 0x1c48943cf800e) (w 0x21c0a743d19246 0x90411b81d687cb 0x16541be851e87fb 0x103612585fe8813)) (q (w 0x30bc453838b14dd 0xec0fe82d1043a 0x5c17882210ba2 0x10d4222813d1502) (w 0x119c40d86130c42 0x2fc06380cb0182 0x328c4818aa5078e 0x167c27d852111ba))) (q (q (w 0x146c0a081830a2e 0xbfc2a4837d09fa 0x29a0fec4910796 0x43402d8e0b0486) (w 0x3cc13e87090d82 0x229c0fe822184b6 0x348c65189030552 0x146c0a0816d09f6)) (q (w 0x145c2cf83cb05fe 0x12441be854909fa 0x2ecc1d6856e83fb 0x1b043ed80bf021a) (w 0x1c2435583071296 0x3cc4f78e190e02 0x1521d6c93505ca 0x24dc60684151a2a)))))) (q (q (q (q (q (w 0x284c2d8800d04d6 0x229c31a824f1502 0x7f41df82e5075a 0x5b40c18141126a) (w 0x16042cf84fb0b46 0x13f449785170a36 0x15241e583c705fe 0xdf465189031246)) (q (w 0x17fa006c49111ba 0x22fc0ac87fb049a 0x165420680558856 0x34169892f0856) (w 0x17fa006c4910a92 0x103a0fec24b0476 0x1d2c5c489370b62 0x96c1ae43ad909e))) (q (q (w 0x1e7c35580bf04fa 0x185c3088903075a 0x382c55c43bf89ee 0x5f41df440d8ff6) (w 0xf1c334851f197a 0x328c48c800d0796 0xfa40fe892f06fa 0x5a2207c49107de)) (q (w 0xefc03cc07f00f2 0xdf4651800d197a 0xfbc1f481fd125e 0x6ec28e407f8922) (w 0xfbc1be891900fe 0xd7203fc40f0922 0x2ffc49b416981e6 0x1f9427884bf157a)))) (q (q (q (w 0xeb4591879b126a 0x2c8430884f700f2 0x24bc03f816d0a3a 0x341f783e903fa) (w 0xdf465189031232 0x34fc0a640798922 0x213c5ff8329126e 0x111423380b1015e)) (q (w 0x16542d18017125e 0x29c1f8806700ca 0x328c4818243085a 0x3da03fc49106fa) (w 0xcf45c1892d03fe 0x24d45ff89370c82 0xf542c083e70b3e 0x2702057c8dd1246))) (q (q (w 0x2ad2058c91902d2 0x30b44d585b101d2 0xfc427480b1126e 0xe444278329015e) (w 0x252c21085e11232 0x24da057c9690f2a 0x184427b857d0e96 0xfc428e8b2109d2)) (q (w 0x1e5405785a302fa 0x103439a8733129e 0x24641c883c70bc2 0x7f2057ce0b0ff6) (w 0x24207bc42b0b2a 0x1e61be83f100f2 0x38441f480af0121 0x240c00683cb00f2))))) (q (q (q (q (w 0x3dc497837d1946 0x2c449b40798922 0x1fec705842117fe 0xf9c2cf84fb00fe) (w 0x240c07b892f00f2 0x124448c837d1946 0x165411d805480f3 0x386202ac0790922)) (q (w 0x1fe0ac87fb00ee 0x22fa057c219114d 0x1fe248807900fe 0xfc2058ce111cbd) (w 0x1e445f80b100fe 0x1fe1e5849106fa 0xffa0d5c5b50355 0x6ee45384bf01d2))) (q (q (w 0x1d04398841d0e35 0x18402f8b470d3e 0xb64177813c80c3 0x7f666786671b3e) (w 0x113c03083bb083a 0x7fe09388dd1246 0x248c22781ab03f9 0x7fa0fec12711ba)) (q (w 0x1ecc4a589e31536 0x7f61c881fd0f5e 0x229c02184bf07fd 0x8408680e901e6) (w 0x1d04372872d07ae 0x1840d583b90dee 0x252c4f187b51536 0x1f3c3ea87d70d86)))) (q (q (q (w 0x248c22781fd0fb6 0x861c888dd109e 0x2fc449d81bb182d 0x2e4a021c391109e) (w 0x2ecc01b8061846a 0x10f40218763129e 0x5643fd80210c86 0x13ec2d189351c32)) (q (w 0x2c403f85810b3e 0x3428083cb07aa 0x22fc4818919109e 0x328c2488055125e) (w 0x2b7a010c07906fa 0x150c398838b06f6 0xd9c01d81a30d3e 0x119c3098435088a))) (q (q (w 0x2fc08580cb0182 0xfe46674037889e 0x1f6c11586431b3e 0xb9408b80570f6a) (w 0x22fc38386ab02ae 0x96c01b822104fa 0x240c4278923089e 0x397a01bc92f11ba)) (q (w 0x13402888bf0142 0x229c12782a91426 0x5b40c18935006e 0x146c2c0859f09f6) (w 0x9943348d230372 0xdf428083d5078e 0x8427e83cb05fe 0x34248837d1946))))))))) (q (q (q (q (q (q (q (q (w 0x862698b28801b 0xe1c3de8501076d 0x1bb41f68031086a 0xb6416f813d08ca) (w 0x13f413285188063 0x13f40c18a7e806f 0x2fec181404384ca 0x25a407e87bc809b)) (q (w 0x23400b40518f2a 0x5340a881190236 0x1e616f8bda80ab 0x343a03fc1a106c9) (w 0x2ebc69286f30ade 0x281c3d787e50cf6 0xfc3ce87950f36 0x130c2d983911aae))) (q (q (w 0x1945cb403f8b56 0x5c11f8075011b 0x2672058c9c507fe 0x2d1a07ec31f0b7e) (w 0x5c428441179536 0xbac2c789b10b1e 0x6ee3178a7882e3 0x7f6004800f054d)) (q (w 0x7fe149819f1c19 0x2c0088015002d 0x301c0b181608017 0xb3430b83fd0a2e) (w 0x19640fe89a9176e 0x2262008c23b0b26 0x5645880530552 0x8420b0c5550f8d)))) (q (q (q (w 0x7f62e280451442 0x194c2e881b303ad 0x6ce344868b06ae 0x17440eb817d14b5) (w 0x1e143458653050a 0x84627e81670d12 0x8865f9804708ed 0x8ae28781a50509)) (q (w 0x11455984250015 0x171450682930496 0x17ec10985de808b 0x39bc00542a786ae) (w 0xc0e24581cc859b 0x39bc0cc84d70015 0x67c1878c648333 0x292c27e82930b92))) (q (q (w 0x1354005430f8496 0x1d411f81fa863f 0x24441e241fb82fa 0x964073809a867b) (w 0x40414a82f7002e 0x282073c0bd01d2 0x106c050c07100ce 0x31fc08085ed002e)) (q (w 0xd2c3478bbd0b62 0xbde272862f062a 0x5e60bc86dd0f49 0x52611d814902a5) (w 0x192c4c48cfb0569 0x279420584f0856b 0x5a1b2c4d11052 0x8d40a880270202))))) (q (q (q (q (w 0x2141424027810e 0x2165ef80a500ee 0x21421684270509 0x18642f38c8286cf) (w 0x18bc2688bbd02a2 0x5e60bc83fa82a3 0xeb660e85850015 0x23321dfc0890015)) (q (w 0x5041bb800b084a 0x98437443d78476 0x1b1c35a81130c8a 0xa42089c2310df6) (w 0xaba1f4c3151c86 0xccc34483570ca6 0xfb62cb8be4855f 0x7a0fdc5a103f5))) (q (q (w 0x160c5778d9f0c86 0x7e18b82e50176 0x14641b5861f0159 0x192c14440ad8a3e) (w 0xce46a5800a8177 0x9a61b882688513 0x19c328811f01c1 0x1d404f8285027a)) (q (w 0xccc108409f885a 0x47e27e82651b9a 0x84603a823f014d 0x6e42c0836b04c5) (w 0x40402c42638a32 0x1661cf81a300ca 0x89202ec39300b9 0x67c1a08087046a)))) (q (q (q (w 0xfac63042258ba2 0xc5e2cf8964850b 0x2a19cc12f13b5 0x5862e28a0d02c2) (w 0x102c646823f1509 0x15f434486850112 0x19c29d416782ce 0x8ec0e0434180ca)) (q (w 0x3c00b43ef8282 0x2d3a004c0130012 0xb8c599400f81be 0xd6e004835a8027) (w 0x2963f983bf0149 0x1fcc05284290015 0x308428f40a5849a 0x91e2cb817d048e))) (q (q (w 0x2240e884e31991 0x74600481030852 0x1c403a8c8d00a9 0x186c33840558012) (w 0xfe613c8898877f 0x7ea1fdc2791149 0x60c0e041fb8612 0x1374009883e8613)) (q (w 0x5e2009c009088e 0x10742db417986e6 0xc4e2d983131582 0x60c00e81b70c29) (w 0x15c2c085190a2e 0x1c0b386170c7e 0x32345834167854a 0x6de004875d03ae)))))) (q (q (q (q (q (w 0x103e213842d0015 0x1aac4a18451064d 0x201a208c7e90fc2 0x235c1e9441384f2) (w 0x5643fd88f31242 0xaac307835e87a7 0x248421584250f56 0x23cc245852109a6)) (q (w 0x2fec12442ab85d2 0x1104155891909a6 0x2417488f30916 0xa1e1438e5e8557) (w 0xba4479848b0556 0x56456e87fa8557 0x60c57f81c0882f 0xb8c01a83408853))) (q (q (w 0x2441f823f0422 0x2cf42ec8016806b 0x22404780a18142 0x38403981d6811f) (w 0x36f409d81190236 0x2c03b806113fe 0x2446b8e11011e 0xd9c038801680c3)) (q (w 0x2a047c341162a 0x384404780a700ee 0x134c030408f8682 0x19d422781590ff6) (w 0x29e17482ab082e 0x75a050c4d30141 0x46408d83410422 0x27fc00580770276)))) (q (q (q (w 0x384405080870112 0x397c00488d700b2 0xba420b80a7010f 0x1cc03280168143) (w 0x74441f830b0422 0x10441a140658012 0x12bc096831d09f2 0x192053c6410966)) (q (w 0x229a032c4d30862 0x11ac48c8065014e 0x24d472f88dd1246 0x19617482ab0142) (w 0xed434083f70d19 0xb9468d87350fc2 0xdac1b8876e814f 0x7dc2fc85b1014e))) (q (q (w 0x464426813b062a 0x16c00b838b04da 0x1cc03a8b57003a 0x40c41f81a10422) (w 0x25426988dd1246 0x164149824d0862 0x24d42f08e5f00ca 0x2417482ab0142)) (q (w 0x24543f08342803b 0x74453812d063a 0xb9446e892308d6 0x24d415584b3095e) (w 0x324a00ec2e90142 0x185c09b801304ca 0x47411f807502fa 0x384441f8447100a))))) (q (q (q (q (w 0x243409687fb114e 0x134c278829f02b2 0x24d4155844f1246 0xba4050801d125e) (w 0x321400540138012 0x34c4144401d8d22 0x13441b289b5075e 0xbda032c0090212)) (q (w 0x3ec03980271452 0xb4c18a8151167a 0x1fec26881091c22 0x9e004892f02b2) (w 0x6dc04782e30791 0xa541a780e9044e 0x1c343da8727004e 0x2fe438087071372))) (q (q (w 0x384401a88a704b6 0x24d417281590ff6 0x1344084801d00ca 0x9b4039826a804f) (w 0x6840b5883f049e 0x2427e82651b9a 0x5643fd8e110a16 0xa7c4868345004e)) (q (w 0x740328935125e 0x24dc15584d10212 0x2012009c2e90026 0x9e22388d90c1e) (w 0x229a01ac1a10545 0x13423240a183d2 0xba40098e18809b 0x29e11a8db68027)))) (q (q (q (w 0xeea070c5b30539 0xe3c202822f012e 0x1acc4d686f9083a 0x278c3f285b30626) (w 0x25e2a78abd0fc6 0x162c54b81d90fa1 0x3ec03c809681f7 0x16cc55e87e90d56)) (q (w 0x1904647854f0c82 0x8e011837a812f 0x1d641ab807b0651 0x19c11c407b8012) (w 0x3ee0048b7f00e2 0x300a081c2fd174d 0x32c13e411b8c66 0x382a011c37b0046))) (q (q (w 0xd72096c05b04a2 0x2aa4668416b80a6 0x119402680e50902 0x23cc245844117f6) (w 0x5ac49a881b096a 0x3960048013117e 0x6de26484cf0661 0x371a072c4d301c9)) (q (w 0x12a43198b11100a 0x328c400837d132e 0x122c220800f08ca 0x368469381c8801f) (w 0x1eec3d886ab129e 0x12ec2dc87710bd2 0x9220e8c583199e 0x2f7448c8acd05f6))))))) (q (q (q (q (q (q (w 0x122c2208495092e 0x9c6e341d98012 0x22541248b3d1622 0x3340ec81d107aa) (w 0x237449181e9114e 0x106c22781270c82 0x24d42c1848b09da 0x24bc00988bf02d6)) (q (w 0x3c486819b0012 0x9e269848b09da 0x74638387390819 0xbc43f6894707ca) (w 0x766004802d05b2 0x1aac0f4c6dd1699 0xb7c17587bb0dda 0x33c32080570bd2))) (q (q (w 0x251c70881d083ef 0x7dc2c0865d00fa 0x76408e8ae10702 0x25c4c083f3071e) (w 0x237449185b3191e 0x12bc067892f0c82 0x22fc0b589350966 0x1600c80050a02)) (q (w 0x63c0ad80630311 0xf142a188af0db2 0x33c1f983991af6 0x18cc12d84b3095e) (w 0xbac72881f680fb 0x160402b80cd05be 0x76408e83810a3e 0x99403e821d0716)))) (q (q (q (w 0x1448c863309fa 0x248c23580190306 0x24d4497864111ba 0x4c45f812702d6) (w 0x9c28088f3019e 0x179c2444005926e 0x201408e860f0296 0x278c699414b888e)) (q (w 0x17a40fb87b306e6 0x103404a81de83a3 0x25a439c87b51cae 0x19744a387010e0e) (w 0x25c4c0838f03a2 0x237449185b3191e 0x12cc25780cf0c82 0x13f41e383a8812f))) (q (q (w 0x84081809283a3 0x8741cf80170232 0x13f4132802183a2 0x2cf404b89190c66) (w 0x5ac49a846b000a 0x23cc00988bf125e 0x2449b80270a02 0xf1436c815a800b)) (q (w 0x248c0028421083a 0x12bc093892f11ba 0x24dc01388f30966 0x4c45f816b126a) (w 0x1600988bf06ba 0x76c21983810385 0x47411c813a812f 0x25c708807100ce))))) (q (q (q (q (w 0x1f427880090306 0x49c49a88dd1246 0x152449b802711e6 0x22fc0b582d309fa) (w 0x64002892f0026 0x6459e80208033 0x18cc27e82a9114e 0x22fc497816b05a6)) (q (w 0x142a480270026 0x16004893701ca 0x9a439a833b00d9 0x2374491819b06e2) (w 0x24342c188f3024e 0x23cc25984af125e 0x4c45f816b126a 0x24dc0728027000a))) (q (q (w 0xdcc1f0400589a6 0x12d41ad88f28033 0x22fc0b589351036 0xf9c1a640218026) (w 0x185c62884330702 0x9e17a8c090666 0xccc0138b3d02a1 0x134408f82f51c22)) (q (w 0xbf404f40278c5e 0x1e14366829b028e 0x90c708842705ea 0x2f8c1d987fb0716) (w 0x66c1b88a010e6a 0x23cc0678027121a 0x13c4277841b0916 0x24d400284d10042)))) (q (q (q (w 0x24bc00988bf02d6 0xe3c26240058012 0x122c00784ec8043 0x9e2dd8e50801f) (w 0x185c59e890f0851 0x20140a5815f029e 0x1eac223824b023a 0x19e004823b190a)) (q (w 0xc3c3f682470651 0x2411d830300ce 0x15340f08ac880cf 0xb459e406d86e2) (w 0xa4c08d87590126 0x19c486806d1232 0x23cc3d58447023a 0xc0c20d84251c16))) (q (q (w 0x39464284f11822 0x4c45f816b126a 0xb62698009000a 0x22fc01681bb01c9) (w 0xba400480050026 0x4e4ea8bf4800b 0xb616f82eb0dd9 0x24dc32080130141)) (q (w 0x24d417680c7000a 0x1342d2406782d6 0x122c220881b00ce 0x24d4068881a80cf) (w 0x19e03388f302d6 0x3722007c1b7001d 0x258c14b896d0076 0x1b8c457841b1002)))))) (q (q (q (q (q (w 0x2124016892108ca 0x248c12d801302f6 0x1904245844111ba 0x1c5c3e785830336) (w 0x24345b687db0d56 0x1b6002892f001e 0x248423488951691 0xaa4453806d017e)) (q (w 0x122c0b58935001e 0x1344277400f80ce 0x3e245800f126e 0x116c016837303d1) (w 0x1aec4dc898d02f6 0x190406780130d7a 0xdcc2a9801880db 0x108408680eb0506))) (q (q (w 0x148c46e87fb1c16 0xf3200cc8f3019e 0x271c378845b06e6 0x33c380870902f6) (w 0x56c36b86de80fb 0x24e12d801b169a 0x1d540ad817b1ca5 0x3ac141837308b6)) (q (w 0x33c291807d0126 0x152451c82d28127 0x243404980950032 0x148c03e820b02da) (w 0xb7c17580c500da 0x24d432080cf0026 0x248c46e88bf02d6 0x24dc1ae88f3000a)))) (q (q (q (w 0x3c0338127125e 0xb641574019917e 0x6431784d10d4a 0x1400788f3019e) (w 0x2445f816b126a 0x6600481d6801f 0x7c2033c0090651 0x24381406d8012)) (q (w 0x24e00482f080fb 0x31ea04bc0091719 0x2415b409f8012 0x31600482528143) (w 0x2bd2068c009178d 0x241ff40e58012 0x46e0048c8c81d7 0x1d6208fc0090919))) (q (q (w 0x240a9413b8012 0x52e00482da828f 0x2c20a8c0091911 0x240dd40b18012) (w 0x57e00482b482a7 0xff20d9c0090365 0x240a441b78012 0x2600481fc8293)) (q (w 0x22fc0b583030609 0x1a5c01641bb84b6 0x5ec47185231092 0x1d5438b86c30d56) (w 0x96c1b8845b0ebe 0x70e32080cf0d4a 0x243411d824700cd 0xb6446e89230386))))) (q (q (q (q (w 0xc5447980cf0d4a 0x70c0a989368387 0x33c35282d906ae 0x140dd830311e6) (w 0x3c125816b126a 0x3e45f835d117e 0xf4c00741539c32 0x21c0308e5e8377)) (q (w 0x19d4227815309a6 0x18bc0af4061801e 0x18449b408788d6 0x21e0a981bb010e) (w 0x22546518b491241 0x57c03088f282bf 0x19449b4061810e 0x23ca030c15300c2))) (q (q (w 0x122c1434065947a 0x14030893500ca 0x105c0074005801e 0x227a002c48f000a) (w 0xa9431e400f84f2 0x1600281cc80c3 0x2ea45df8dfd1b3d 0x180438787970fb6)) (q (w 0xc9c00986a30d56 0xcaa043c2e504b6 0x54e18e80a9104e 0x333a007c007001d) (w 0x1c04399896f1bb6 0x16ac55a84970986 0x246416985b30722 0x3cc12d892311ba)))) (q (q (q (w 0x31a20afc0051206 0x2a74380858b0806 0x12c425b896f031a 0x6ee12d8641018e) (w 0x177411181a71425 0x2e4540821d181a 0x237c0498a828173 0x5540d1819f1036)) (q (w 0x102c20387fb04ae 0x556132804301a6 0x5120d3c2ed0375 0x2e40aa860f100a) (w 0x99427e800509e2 0x344f5834908ba 0x5160b584fd04ca 0x195403383e50031))) (q (q (w 0x10cc402811d0206 0x19e1a4818b0f56 0x15c3e780cb0571 0xc541ab82d91672) (w 0x160c07986410f86 0x1e2c2b58ba480af 0x382c58186bf0e6a 0x1448180f30ff6)) (q (w 0x17469b41038b06 0x1f3c3808733038e 0x1f0c15c8a2b0642 0x33466784c10932) (w 0x40c21083db06ea 0x3cc12d86410ff6 0x248c0028903034e 0x160c0af852111ba)))))))) (q (q (q (q (q (w 0x144818e0b1706 0x10b42218066819b 0x15c25f84f1081e 0x5ac49a890301a6) (w 0x3341218005125e 0x14840a2890d0336 0x206c249844f02be 0x24dc0b58935034e)) (q (w 0x248c0028903125e 0x348c1a4405791ba 0x95a033c4f509de 0x76c2198761080e) (w 0x40e27e8b1b1a46 0xeac57186bb1a2d 0x40c27684bf0692 0x2cd429d80f31c16))) (q (q (w 0x183c05c4103950e 0x13346c28443100a 0x68c0818243011e 0x2cd427e82650a76) (w 0x206c2278a8702be 0x24dc0b58935034e 0x248c0028903125e 0x9c2d7410391ba)) (q (w 0x1f643f38709038e 0x12cc19183211ab2 0x40c4798361019e 0x1904497892311ba) (w 0x96c49b816b126a 0x9e002890301e6 0x1eac06c81191715 0x110c42040d9811e)))) (q (q (q (w 0x3ec6c680d90796 0x206c22780cd0486 0x24bc0b58935034e 0x237449180051206) (w 0xcda066c19b121a 0xcec3d887e10fb2 0x12cc25782691ab2 0x33447980cf06e2)) (q (w 0x9c486819b0b06 0x248c46e80f300ae 0x190449780051206 0x24dc45f816b126a) (w 0x376a013c8bf06ba 0x15e1ef83d90e6e 0x3361ca84c312bd 0x3ee66d87111339))) (q (q (w 0x125c2618cbf0971 0x23741c885ab00ae 0x16cc48183b11246 0x24d4025891905a6) (w 0x40e49b80051206 0x125c0ab8b73199d 0xe442d58057097e 0x237448c82d30b66)) (q (w 0x15e00289031246 0xd4208cc157199d 0x17a41d985b10716 0x185c05c854904ca) (w 0x384431a812b100a 0x31743fd88a701a6 0x1c5c4f187b502b2 0x1f6c3ea87d70316))))) (q (q (q (q (w 0x12dc1ec8bb31036 0x4641ea83df07b6 0x248c46e84bf092e 0x240c49b8641125e) (w 0xe8a0aac8f3000a 0xd0458e809d0132 0x24f43fd83151c22 0x27140c5896902b2)) (q (w 0x2ecc40d87cf0692 0x19041ea83df096e 0x14481895b114e 0x27600687aa8133) (w 0x35dc46f8067073a 0x68427e804304ca 0x3640de825680cf 0x1fec1c585b101a6))) (q (q (w 0x25a40ac84711322 0x243459c87cf1296 0x271449781a100ce 0x19e49b895b114e) (w 0x206a04ec09d1249 0x1254258849900ce 0x23cc0aa80990232 0x240c172892311ba)) (q (w 0x9c0818057000a 0x14731892f126e 0x182c3d04057804e 0x101423b84710082) (w 0x240c46e838d083a 0x1d945178aef000a 0x1f843f187e5129e 0x16e426184151322)))) (q (q (q (w 0x40c172864100ae 0x24bc49188dd004e 0x9e0028903126e 0x24d4020c16b117d) (w 0xe0c0c1803880af 0xd0407f8df91002 0x7ec0754039938a 0x12fc0ab881b0072)) (q (w 0x117c16980c3114e 0x24644b987fb0b56 0x14481892f0096 0x24dc49a8057121a) (w 0x20e4700803e8073 0x248c46e83910072 0x12c48c85b305a6 0x24bc0028903126a))) (w 0x1cc057126e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11438305440071300866067),(1,6287762404088583343477207077011460),(2,1761333),(3,2040039),(4,9408970013605063614672),(5,14631420108),(6,125908645748941),(7,16710942774),(8,139104396026068),(9,37783433282875301598502932),(10,139102448681024),(11,9798992004),(12,12483674284),(13,11364455386441161293829),(14,140203907596506),(15,19084645202558091937032809702182296596117043652447142964142084),(16,12913184774591148113991),(17,802278236434763903477767118898),(18,129659803073003585993244677),(19,1144050660900839477),(20,139104932773974),(22,14610384314609596538926),(23,7859159738451609305201),(24,2531844283357961477315139315605991999285280387192026677292),(25,12953460911),(26,9076838520244908998806),(27,129757876101284),(28,1144050660901093429),(30,16979255381),(32,16980574272),(33,127008962683013),(34,140203907670209),(35,5679290112050171881966531955048466),(36,284380816862834625200135811498177092768132582921789446),(37,139103723774005),(38,7969952822022347350069),(39,16644177949),(40,562187348295793554798136455917598445158450),(41,16980123703),(42,9408839363030877872269),(43,16644014144),(44,127008022601863),(46,12101573076291801980935),(48,136905708314840),(50,9150539892406591430709),(52,11611185204),(54,103915527053364),(57,114360820310149),(60,1387177408666705940),(61,41875570502413332156125875181622296709),(62,65592084914381524219076742),(63,127008962560183),(64,8080543185334462185604),(66,594277112988789783760586473607),(67,2535581006038571652195110644785172),(69,932341339865022599),(70,96766755176583),(71,74962256235143875743858833),(72,1581108),(73,106115557081245),(75,77078097884015242637869201),(77,846774597487591476),(78,9150616504735668781262),(79,139104999694510),(80,1148513574035103796),(82,1085487367500996744),(83,96216999362696),(84,38388006967746290789048373),(85,1270064574820999191),(86,6896603643066257636832965005320244),(87,16643440692),(88,67103242125832373004279940),(89,2150190459327278751542655389589525),(90,139103523487799),(92,5152341178370962201361577546531025),(93,140204712370228),(94,118208037281844),(97,38387564205356126589952055),(98,139103590269085),(100,76774980764688875527520398),(102,38387896287281850008354895),(104,139104395575453),(105,1695889),(106,463926292795531286),(107,86321663205428),(108,614090803078465290219952513169),(109,959370085729984564),(110,86321663090740),(112,314473646385435442613838282814),(113,1121515617112473664),(114,1139506374780362900),(115,6288141253337574301161791196422196),(117,8191178622027387027601),(118,7084401006900166230069),(122,1044962114592628775),(123,132506520756417),(125,38388006954226695612588085),(126,14093884498193162969135),(132,140202431144093),(137,312047864807224770123569977191680805879127891995934736),(139,14648255082228632535049),(141,17114325164),(143,136904097587413),(146,119860593524838),(149,117112150016204),(150,9150670540783029035017),(151,12550823988),(153,842263300809064500),(154,9408839363030676545588),(157,623994626140793147029368316061),(159,5792975780109901430917),(160,15369281588),(162,42208019498033827351612473857694474293),(163,140203907539116),(164,9408924971010579005492),(165,9408623190248629870644),(168,140204713124062),(169,569516495825750508602273488949),(174,32040223829836485148057604),(176,1148550411634647246),(177,1139543212446818480),(178,846763051340308532),(179,190836401132472015722502983147725123605123371857518612),(180,136352394567703),(184,37783433336941040000999469),(186,314474553079813667132507963450),(187,1315106070263595045),(188,517249969381991904215428989827118587543589),(189,15237582629110666403887),(190,15369347237),(191,16980295766),(192,9298023808194401632309),(194,139100905775156),(195,6916616149398299423720199720386615),(196,2029367048981616689160),(197,16644702412),(198,4612235516959246426141),(203,32038674285319895036256262),(204,16175063256),(205,136355549839465),(206,11745419399),(207,15503581351),(210,140203236483262),(211,21104030014092484785352907453825982493),(212,7464689339364227666481515552194605),(213,13577312604388730921039),(214,881516070503235683983752314957),(215,1035927981531652230),(216,136905304703040),(217,77078097838970447653748924),(218,1368201),(219,16174760113),(220,1044961022799544372),(223,1540300897656692758),(224,1044931881714614408),(226,136349240926345),(227,114859316620756203868667949),(228,1806001728584532012),(231,38388006954214600514904086),(233,16712081641),(234,12618689956779578343446),(243,911220587149068666456068571181),(245,15089999660526313381934),(247,16712081623),(249,16913473660),(250,15385147566805177770004),(252,138554371768461),(255,1108018014988288175),(256,8620910540316525224013882622099503),(259,37783433377473435775156301),(262,1720444885033271343),(263,2040001),(264,936843840786145416),(265,1135011021691519029),(266,972894631594532916),(268,1499188),(269,115465033918169381509677135),(271,4685968444562810036279),(272,6937277359283837889623230068875286),(274,140203236122769),(276,21103786612797840941451959652892287038),(277,1148549861878628542),(281,5111761500255376765756093939089548),(282,11879702673),(283,16174686383),(285,16175145189),(286,1711436583985127484),(287,11879686289),(288,16174686381),(289,12953460881),(290,1603340847884836949),(293,16174817457),(294,16174686353),(298,1144053407936053374),(299,1071984270166769830),(302,16980426854),(303,3800421137435417001991),(305,8458339278120316823151458489376820),(306,15638257893),(307,1139542110049198132),(311,140204444614875),(312,1085494519158644788),(313,7221384604042931439805398318759940),(314,9408956501705730130095),(315,6653432572926306143540192748372038),(316,2039991),(320,136903559659574),(322,1135039063399112893),(326,2039860),(328,1022571721747150195295640870967),(329,16175145191),(335,4612194980716322758709),(336,864795044049289269),(338,16712016101),(339,2832537684887026036148549582500617108382253109),(340,1581239),(342,1130520614391619717),(344,7464694291124163338986240199745558),(345,4611924736697375571976),(349,9335097462319832473652),(350,5172628539734697185774289047134340),(351,126038486647647107367231541),(352,6936846556150277352340245331492868),(354,126941712344346214680379418),(355,38387896201690914952224790),(356,153935184838661),(358,132505782649038),(359,11437445230550092996630),(360,1040435979809603719),(361,136354877808745),(362,1491011),(363,1139528367697264668),(368,1576312102153994317),(371,118211795460148),(375,117108525670452),(377,1711473419906539573),(380,7969565465720518090807),(383,8892371100950639321293),(384,1878068120661958733),(387,76169410960151399978074165),(388,8560320671284064223365),(390,1878101107352944693),(392,70126147164345635039248436),(395,140204712960205),(397,8892375604550803234868),(399,140202699604172),(403,11363757335096324431892),(406,38085258954455229361668140),(407,33853944789819433645621292),(410,38387896246749454301323311),(412,9076816018191838306356),(414,2292174755704676234238833057022001),(416,131951194415241),(417,7748194943147759566609713067475006),(419,14905446628856175190060),(420,16644825292),(424,72544330867513709645316279),(425,277332120254960645426268094510),(426,77078097879507244091424925),(428,115464222261430136812830767),(430,16644579382),(431,1126021967331893405),(433,1085493419445878836),(435,72543592750013743658762375),(436,12102194632964904189973),(443,8892375604549393973412),(444,4612194981816908029997),(445,11953940565911115702276),(447,3800421139085020028981),(450,116561924366468),(451,125358017388676),(452,132500883079304),(459,468430991934283783),(461,1085453831590969477),(464,140203907571857),(465,594275600650838070316472828040),(469,1022608598670229526448183894038),(470,1148553161084600510),(472,8322211925),(475,218259904036963),(479,139104060145843),(480,8892375604547246407816),(482,15053020595190753755202),(487,16710942784),(488,876646),(491,9408924971010780168244),(494,1711436586065436741),(497,128452353245149422426816524),(500,1022615545308111225603223969847),(502,596757225082654602035285229700),(503,8892362064610836152372),(506,72543260843754245036605573),(508,136903425425462),(509,136905304703030),(513,1860056472676393039),(516,8892375604549931081892),(518,12102181084233475096646),(519,14631444625),(521,136899667083292),(522,420610109544294034534921802653665629536309),(523,136355616841793),(549,140200685781134),(553,3837386685926659776550),(555,102762605791365006471888902),(559,139104865665236),(579,314474553079800153584981114928),(591,6896281737245057883437319374520340),(592,2064508),(593,1139532766214004893),(594,124826092304153396034289690),(639,314473646274736963220564008998),(647,140203236384958),(649,1139547610292068540),(668,1022612829947960112727198457911),(694,1580810202880581638),(701,314474553079768606944965091376),(712,13429734148748914294828),(724,1135039063399366828),(725,572019281996005463),(726,1135039063399170220),(731,309519165997544756919495245870),(736,1711436584253612092),(746,8458299659200478544801664596746300),(749,1080995317645164718),(804,15385156547615750807578),(811,1148539962515472529),(837,140203706269886),(841,3210116313280722427957),(842,1769950938648330244),(845,126033542186047456325828627),(846,1823994134176776196),(847,1842008532686258180),(849,15385147558008749203476),(852,114859759342613973703311405),(853,3547445),(854,3800443658184345960468),(856,3318029),(864,3514649),(865,3547417),(866,3186971),(867,3219739),(871,3350811),(878,3252517),(881,3252519),(886,1783483730447679532),(887,14499618272979467206722),(888,1819512527466643500),(890,14794766178158820032578),(891,14942340130748496445506),(901,140204377366732),(902,3383607),(907,3547447),(908,15827815377532200001548),(913,136903493566660),(917,3547457),(918,3252549),(924,3481929),(926,3318111),(928,14610298737421724516418),(929,1878068121400131634),(933,13208440776058034995287),(936,277330608654923736974124138512),(939,391859901187940405),(946,3449175),(956,1580821747216007212),(957,3210116313280856645670),(965,3416421),(966,3449189),(970,3383655),(972,3449191),(973,3481959),(981,136354073264332),(986,3481969),(993,38388006882169101574660118),(994,106114683756605),(996,1769567),(997,17114833069),(1001,1139547611030266004),(1006,3137893),(1017,8892253978219175354504),(1024,1080981019094589574),(1026,137453652033693),(1030,14648255077280829849604),(1040,38388006967746293205090369),(1052,1612349146651205719),(1054,1391660119317725204),(1058,1085467572130291766),(1072,15384967400829514850324),(1095,15237402456538739040278),(1114,628947897750361596845895303334),(1125,285879952189649323800356369704677015495351146732011564),(1131,139102919516317),(1137,170428463505427),(1151,37782141979267693317365780),(1162,1878056575655444533),(1181,1540287703718486098),(1182,1720444885033271358),(1187,1387155418501275701),(1189,3383639),(1191,3416445),(1193,14093884496544566927422),(1196,1085494519158989007),(1197,4686035996358532931639),(1201,1396149973036736534),(1203,1531274456680013844),(1204,3383679),(1206,314474553079800153585719410768),(1207,1387177408264028189),(1211,16980566252),(1217,3800421139085556629524),(1218,2089176),(1221,38386604889075008240279605),(1222,3416405),(1223,1031448570488528965),(1224,1720444885033402462),(1225,3449173),(1230,1720444885033402430),(1231,14093884496543291547703),(1232,14093884498192558989367),(1234,136905774579798),(1238,262470492037476332793191841836),(1243,14093884491596093440062),(1244,3416373),(1247,38387232159456451411697686),(1250,117110270566547),(1256,314474553079809160784839688240),(1259,3121463),(1260,11437553318590417354790),(1263,3137879),(1265,3449161),(1269,76171182117838041390874820),(1271,1387141674270367780),(1273,11990861078954968186946),(1277,13134644792563942072388),(1282,3121495),(1283,3514711),(1287,1711437685778513980),(1289,117661570228358),(1291,136901411995702),(1295,1531274456680013877),(1301,28412966863738020437475350),(1307,1085497268072390820),(1310,563000536660975669),(1315,136904499298368),(1318,1711498158918287452),(1320,37783433354950489835978772),(1324,140202431103133),(1331,1139538264443338925),(1334,26297162157928486757777430),(1337,136903559659584),(1345,117110606110867),(1346,7674638263315883761806),(1348,1148553160883421371),(1350,120409140994196),(1352,14020088513050473963612),(1355,14020088513050473570349),(1358,3210012724991399206932),(1359,563000536660934709),(1367,1540298698834763798),(1368,116561924366471),(1370,124825649627337670324174870),(1373,936845491261546632),(1374,14093884498193834369118),(1393,1031443076219510932),(1394,279807698323500495343442067494),(1396,124826276857169123924820030),(1399,14020088513050473963580),(1400,572019281995890755),(1404,1035945576267300947),(1405,1080981565830127687),(1410,13208364209916567281702),(1420,1544791852162007047),(1423,93701159967618915289718806),(1427,1909596069181636702),(1430,8195039304452853096163089016373292),(1431,140200686092464),(1434,118761551274131),(1436,14020097521898996146236),(1438,136353871487108),(1440,17114833079),(1443,218257487446025),(1459,1711471770773463132),(1461,1842008535035191302),(1462,14020097521898996146268),(1466,3800443658184346230804),(1468,16710983734),(1474,38385793119740276307787798),(1479,923341288241266833),(1480,140204713058509),(1484,140204444549336),(1486,17114800341),(1488,13134644787616005505101),(1493,421967749342159459622661963987299036446724),(1495,1720444884026400827),(1498,120407060545676),(1499,139105000104165),(1503,1612350795918622799),(1505,120410819035284),(1514,136905372770519),(1515,6936846556150277352341345514569732),(1520,1080990367291875392),(1521,1477242807164370961),(1526,37783101291044111051563044),(1528,1540278906820018231),(1529,188022797295635),(1530,1387141674270367764),(1531,38085074455495893286748226),(1532,11363757346092111814709),(1535,2089168),(1539,9335137996365948010660),(1544,16175054993),(1546,1148555360108077278),(1547,1540287703248683030),(1550,140203907473598),(1551,14021056788619625930829),(1558,17114710206),(1564,1769950940997263366),(1568,16175005903),(1575,140202431103130),(1576,140201759989950),(1580,11437553318590417354774),(1582,11437553330685716389941),(1584,1135039063399170237),(1588,2576128490155799620174094440783916),(1589,136905708339413),(1591,1769679),(1592,100066027642934),(1596,1860038328989499447),(1598,15385147558008279416877),(1599,131957436235919),(1602,16175055053),(1607,4686022490505305563183),(1609,8560320698774942154901),(1617,14430150852),(1624,1720444884026613847),(1625,2576128491667288936085707345477676),(1637,1139542662422659285),(1639,262471399174598936929398964252),(1645,1396163717401862197),(1651,14093884498193834369086),(1654,56494705102120269701302147541570387988),(1655,13208364209916567281715),(1657,12101573075742046683204),(1659,1860038328989442086),(1661,139105000005837),(1662,126045163959114853190877234),(1676,1540287703248429078),(1678,14020088513050138288205),(1679,1396214294936739878),(1686,13577312605488242360365),(1691,32040297616812779986280454),(1696,140202431127709),(1702,17114734737),(1703,1531279404482338836),(1705,15237506058024617959431),(1706,14020088513049668362285),(1708,1932092074602184724),(1709,14093884496544365289527),(1714,140204377293012),(1716,11363649248705133256724),(1719,1711436585125814331),(1740,140203907596463),(1767,51177813418727112107920468847133605894),(1769,1842018981268070406),(1770,56494339979131811446129349467662991366),(1771,21104029996757999467943174895263260718),(1773,1477237858623922246),(1777,67133762608537995128238390456628027445),(1781,1387177408263913501),(1782,9298240007366002319508),(1783,1139528367697477686),(1784,38388006967746293205229633),(1785,32038895686787773938122796),(1788,136351724003460),(1791,1720506464261365885),(1797,16644177929),(1800,136354073288849),(1802,16175005841),(1804,16644276289),(1811,122060287877265),(1812,269902968529932455462302138396),(1813,16644571292),(1818,421971072473048146018559333621012361478166),(1820,520010942184180885987145490672198227517491),(1821,32038895664264827462058000),(1823,945897415875457571913424764975),(1830,9298240007364928577684),(1831,2535563671855448907461402672087084),(1835,1720444884026351671),(1839,16644177985),(1844,140204377104438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfe33c8cdb06b9 0x32c5fa80790649 0x1c84106893d17ae 0x10841da40678dea) (w 0x8c0238b4702b6 0xc8c14b800112de 0x229c12d80f319b6 0x1b0c38b88bf0552)) (q (w 0x1f544f187db0d56 0x1b543a0872d0dc6 0x100c49188dd0dea 0x240c49789370f9e) (w 0x432000c44f000a 0x1742068b6b08de 0x240c46e809500c6 0x278c3ed86c3000a))) (q (q (w 0x6340ad40238faa 0x19c01182a9114e 0x252c3ed86ab117e 0x1bd436a83c512d2) (w 0x1f3c201892311ba 0x24dc32080270cc6 0x160c2a880051206 0x198c0008039125e)) (q (w 0x9c49b80390c82 0x22fc01f85e88003 0x24dc497841f0b12 0x572011c0051206) (w 0x27bc19080cb03c6 0xf8c0098cdb0646 0x27ac154836b114e 0x1448189230a92)))) (q (q (q (w 0x1aac38b87d70cb2 0x24dc32086630fb6 0x24bc20f858907aa 0xeaa01fc90d09fa) (w 0x99415488a701e6 0x8c023c9371206 0x1f6c38b88bf007e 0x198c3eb87b50f9e)) (q (w 0x243400289370c82 0x229c61c80128047 0x17c11782a90df6 0x121c5f183bd03ba) (w 0x15441b787191c7e 0x42c4841f0046 0x25a448c88bf11ba 0x1ed43ea89e30f9e))) (q (q (w 0x190433187d90fae 0x24bc01389370072 0x450f88f28003 0x240c33187d51326) (w 0xe43208027000a 0x16ec07d4001926e 0xb7c2618cb318d2 0x277c4c8402385d6)) (q (w 0xb242dc802d101a 0xb1c35d8c690646 0x229c0798023008e 0x240c49188dd0552) (w 0x22fc49b8641125e 0x243417580051232 0x232a01fc0010072 0x1f5c4b484030f6a))))) (q (q (q (q (w 0x15442c18a910f9e 0x240c49188dd007e 0x24dc320892f004e 0x417582df000a) (w 0xec400403f8072 0xa5c0a280311a6e 0x229c12d80f302f6 0x248c13282a913d6)) (q (w 0x190432c80051206 0x206c17582df126e 0xf5448c84fd05da 0x197c3ed87170f9e) (w 0x24bc49b86410b12 0x38ea018c039004e 0xdbc2438e3f17c6 0x1ed4018890d0336))) (q (q (w 0x1f543eb896913c6 0x162420f865f0f9e 0x24bc0138923007e 0xb7c45f89370c82) (w 0xc601c800105d6 0x5d4201818706b9 0x10dc4b38a510eaa 0xb7c01888f3019e)) (q (w 0x1448188dd0002 0xe4320892f004e 0x37aa000c8bf126e 0x1b1c34a811102de) (w 0x3c41928df30e3e 0x24f410682c301e6 0x25a425281bf17e6 0x1f6c3e786ab1296)))) (q (q (q (w 0x1304320892311ba 0xc60028903087a 0xc8c3b18cfd0059 0x96c07982c7037e) (w 0xd7421e84c10c82 0x248c0188b6d0cc6 0xe4320892f004e 0x240c0008937117e)) (q (w 0x5a455a4001800a 0x16cc32086630f9e 0x240c1c8852105a6 0x107c4b64031800a) (w 0x190464780230b6e 0xd7416f84c30982 0x23742d582d30062 0x22fc00289031246))) (q (q (w 0xe401380010a42 0x121a000c92f126e 0xda403c833d0b6e 0xd7c30b80b90a92) (w 0x206c278841b081e 0x1aac49188dd02ae 0x25a41ac87d513c6 0x1c5c62e88a70c6a)) (q (w 0x1fec3e7840300ca 0x283c3ed872b02b2 0x1448182e5125e 0x1ac1d14031926e) (w 0x121c48682270e32 0x185c05c854904ca 0x13c41a0840f06be 0x18d40ab881b138a)))))) (q (q (q (q (q (w 0x19438b8c5d114e 0x1f6c0ac87fb0fb2 0x1448182e5141e 0x24bc20f8589126e) (w 0x35a448640318062 0x1bdc596800d0196 0xf5418c84f517ae 0x13341a4893d1c22)) (q (w 0x248c46e8031097e 0x1944b4894b0d56 0x5643fd87cf0806 0xb944978a0f0fb6) (w 0xc649b80051206 0x341a8861f0069 0xe2c0a6834909ea 0x16c408780e9062a))) (q (q (w 0x6fc708893d08e2 0x130421e8cb1094a 0x19040328031092a 0x1fec3e789691296) (w 0x3174453863502b2 0xb9450787db0e2e 0xc60028903126e 0x2c1430481a9032d)) (q (w 0x16cc3a58baf1aa6 0x248c01882d31232 0x1ed43ca86ab125e 0x1f3c4b483590fae) (w 0x1f6c38b8c5d0e56 0xe41728027141e 0x144818001126e 0x1a2c2e880928003)))) (q (q (q (w 0x206c013c62d0366 0x2744868583031a 0x6943448b1f0c32 0x24bc66d83150a1e) (w 0x229c07989190c5a 0xc625f80051206 0x12fc013c333004d 0x26e44b780359036)) (q (w 0x96c48c80310e1e 0x9c40d4031914e 0x1b0415882208073 0x1c344a58cf70f6a) (w 0x2a7438087070e12 0x2ffa01dc0f317ea 0x2374063803b0836 0xfe0028903114e))) (q (q (w 0x11dc01d8b1916d5 0x12ec1c6841d0ee6 0x248c46e803f199e 0x1448188a701e6) (w 0x14641be8dec8077 0x2fc0b6881b0a36 0x1c045fa89ef12de 0x15240cd84fd0a72)) (q (w 0x1449789030076 0x113c000862d0cb2 0xfe02b88a704b6 0x1c543308a07155d) (w 0xc5463c8cdb0f9e 0xfc1ea83df0456 0x15c45f80010062 0x240c45380f31232))))) (q (q (q (q (w 0x96c71a4031800a 0xd445f403f81e6 0xc417689190002 0x6c160403580ae) (w 0x1c544dc86c1140e 0x3cc12d803f0e1e 0xf54199822a8037 0xc417580350036)) (q (w 0x240c49188dd114e 0x1445f80010cea 0x22fa00dc91900ae 0x6e00d80318552) (w 0x243401ac00d15c5 0xfe5fa8aef017e 0xedc11385510bd5 0x19740168357065a))) (q (q (w 0x8ac01f82d905be 0x336c54b8315040a 0x1aac4a787430f6a 0x1dac3b187670e2e) (w 0x96c0798a2b08e6 0x144818923114e 0xaa448c8675125e 0xf0c32184970932)) (q (w 0x402b88bf0036 0x6e00080051aca 0xc5427881a5081d 0x31c1598a9d1c16) (w 0x1448180f304b6 0x1d8c557402d8072 0xe607986a30026 0x1f544a5878d04e5)))) (q (q (q (w 0x24342c186670f9e 0xe405f80cb006a 0x248c01684bf0e16 0x15c45f8001125e) (w 0x229c079801b1232 0x23ca016c0051206 0x6c02b802d153e 0x9c26c80008037)) (q (w 0x206c48c88bf0002 0xaa402b801b05da 0x4c4109401b917e 0x4141ab840d011a) (w 0x53c0198733016e 0x31fc2ed8ab50896 0x2ffc6168c510b62 0x148402b86590666))) (q (q (w 0x3cc497854f0722 0x14481801b114e 0x9e25f88bf0002 0x19846ed849b0075) (w 0x2fd40608dcf0cce 0xc54121835705b2 0x253c39c8cdb081a 0x1d8c3b387170d56)) (q (w 0x237401381d50ed6 0xe4402b88bf0002 0x240c1cb80f304b6 0x6c2a788a7000a) (w 0x393a013c44f125e 0xb7c175865d0356 0x356434986ad0f72 0x64c01388f3019e))))))) (q (q (q (q (q (q (w 0x237445380f308a6 0x240c1c880571246 0x24bc00d854f000a 0x11841f8401b8062) (w 0x36411f83070b52 0x103c3d58077001a 0x6040f68a84801b 0x2a2420c839d005e)) (q (w 0x13b400685cf0112 0x24bc0ac87fb081e 0x350426c89190c5a 0x12c0008e19068a) (w 0x14481801b1232 0xc5c6a08274804f 0x55c05a881b018a 0x1f2c08d8c2d000a))) (q (q (w 0x17045028c16805b 0x1cd46ed402f887a 0x162461c808703ea 0xbc2638bf70eea) (w 0xe441cb82e501e6 0x1cc46ed837a805f 0x2dac63e83790772 0x27bc1a5801f0216)) (q (w 0x1ed466d82c917ea 0x1b0c355894f0e72 0x1dac3b187670e2e 0x341f9802f03aa) (w 0x5643fd840f09da 0x113c49188dd0722 0xb4c1cb80f304b6 0x24d4172892f0a42)))) (q (q (q (w 0x1448188a7068a 0x136433a8e191a82 0x6c4538027005a 0x45a0800d8002) (w 0x8b404787fa805b 0x1fa018c92f044e 0x1cc18340339426 0xaf420780df00e2)) (q (w 0x397c70c84d91a82 0x148400d802d068a 0x36000800d004e 0x33c453883d17f1) (w 0x9e00289030762 0x9c19f82d10065 0x240c1d8829f121a 0x39a40a6402d800a))) (q (q (w 0xd52019c0e901e6 0xcc013802d067e 0x296408e86130c42 0x13b43fd8e11084e) (w 0x1364497849302b2 0x28f425a881b0002 0x3447983b10036 0xa9a000c0051206)) (q (w 0x382c18a843101a6 0x6341598a9d0b02 0x190440d80c705da 0x92c12d8935126e) (w 0x3600080051206 0x26e444787c517e9 0x6e08686bd0d76 0x9e1e384250315))))) (q (q (q (q (w 0x153438b81711755 0x24343b5832109f2 0x12fc07b81d5058e 0x248c46e84f10316) (w 0x1904647825b0002 0xb606080cb000a 0x2045da82ad06bd 0xb421583490f56)) (q (w 0xe44705801b017e 0x9c00289030496 0x4b400d40338002 0xcc218818b005a) (w 0x24641c8824b001a 0x24dc49a80051206 0x10445f835d0002 0x4b41a48c10801b))) (q (q (w 0x3534027402d9c16 0x173461640338002 0xcc40d8b2f0126 0x3419980010496) (w 0x10c42ff400d917e 0xacc0c68e0b0b02 0x34da019c25b0002 0x253c0bd8079038e)) (q (w 0xe4c35e86bb1372 0xb400d8189021a 0x240c49180331036 0x1904453825b000a) (w 0x148414980010496 0x4481804b126a 0x10c03d401b800a 0x1eaa016c2930496)))) (q (q (q (w 0x9c6428c110102 0x17fc0fc813c8067 0x133417f842b0276 0x206c01680330692) (w 0x240c02580bf018e 0x4149824b000a 0x11400d8936805b 0x341548001005a)) (q (w 0x92c3e2400d917e 0x1c543848cdb128e 0x22fc00088a71ab2 0xaa40028903019e) (w 0x5a445f800d11e6 0x360028903117e 0x397a00dc1c50149 0xce25f802d9822))) (q (q (w 0x3201ac00d0002 0x128c3d540399c32 0x1e6c593403b8692 0x24345c88839126e) (w 0x17ec11d863f0b62 0x16640b1842b0cd6 0x34401382370076 0x2464000845f0072)) (q (w 0x1448189350096 0x350400e4027806a 0x3040e381128077 0x2a7410189b9129e) (w 0xc745c281cf0e1e 0xb9412d80f318ba 0x346413d403f8c82 0x1af435d89b91296)))))) (q (q (q (q (q (w 0x124c2764041821a 0x10e07580730162 0x19045078e290cc1 0x37e40e2839a808b) (w 0x7940bc404781f2 0x7d4430891504fe 0x12e17289b9129e 0x24ec10d83531321)) (q (w 0x1c9c3b187e106b2 0x13c05f804a809f 0x23cc0328437095e 0x7140a189c5026e) (w 0xf5403b87f30146 0x93402380430692 0x229c0ac87fb0862 0x240c46e864112b6))) (q (q (w 0xb9400280010bc2 0xe401a800d004e 0x24dc26c802c804f 0x340008027005b) (w 0x4a424e81148003 0x1b2c34e843f0d36 0xc22006c1c90de2 0x275c62c40278476)) (q (w 0x2ac428f40359672 0xf040be8597035e 0xddc1f640398476 0x307c11e86f68087) (w 0x1f5c3ad87e51bc6 0x2023c2e50e52 0x153c061405d841e 0x18e13c800080bf)))) (q (q (q (w 0xbb406381a70025 0x1453940138c82 0x12fc0a640658002 0x27c07685ab0596) (w 0xa84533804d1186 0x183c30886130c4a 0x2d40308513054a 0x1c1078893116e)) (q (w 0xec400a8491000a 0x13600081f300ca 0x13445280531179 0x131a026c00103e6) (w 0x11dc3bb843d0b6a 0x45c60b82910026 0x22dc45c83910082 0x252c54e80f317c2))) (q (q (w 0xbb40638bf50e02 0xb5450b8007041e 0x194000804d0362 0x339a009c00104f2) (w 0x1062d989690522 0x26b2009c1570025 0xbac0c987b90356 0x12cc257865d05be)) (q (w 0x2dd43498a6d1ab2 0xe4421b825b01e6 0x2e6440f404d8a9e 0x153c05a80c3054a) (w 0x124400388151022 0x206413c880705ae 0x2024000800503e6 0x1c02033c01300ba))))) (q (q (q (q (w 0x1ae5fa8a9d07d2 0x1a7438783470005 0x1ac05f80c10baa 0x204c1bc8bed02e6) (w 0xe5c40f862500c2 0xb9440b880b0152 0x153c1c88491089e 0x9e44038007102a)) (q (w 0x17440480051022 0xdfc40a40038002 0x2024172880f000e 0x1440880030826) (w 0x206402e80670002 0x103c5ff40038026 0xa601489048027 0xa9406282350381))) (q (q (w 0x1c8c21985150682 0x25dc63784f519f6 0x1840ce860f0c26 0x124459a8ccb018a) (w 0x7cc00187d31002 0xc5c18f40618002 0x2d412a826f02a2 0x9e42a788990186)) (q (w 0x1c12e88f1002a 0xa41d8806103e6 0x27ca00ac0050002 0x33cc2f4827707ba) (w 0x153c1c885b30c82 0x1f3c2d584c30982 0x198a030c7af0e66 0x18420f8023199e)))) (q (q (q (w 0xe4432080410f9e 0x16ac26184c10a9e 0xc9c08583ba8047 0x16d455a87010e66) (w 0x2a4079802f083a 0xdea017c54f0722 0xee43988379083e 0x42c5b5801f0776)) (q (w 0xb2419389ef0696 0x253c39c87b512c6 0x1d9c38b86c30d56 0xe5c23b876b0ec6) (w 0x153c1c882e501e6 0x8c5ce88c2803f 0x49c1e7820f1172 0xc000844f002a))) (q (q (w 0x224c032828b05aa 0x8e000820f00c6 0x23ec0548b9d120d 0x540008007000a) (w 0x31744eb80448083 0x24744ad84c10986 0x49c0038913130a 0x18e14582d505ca)) (q (w 0xb544c2892b005d 0x124403180a90516 0x2ad43e74067889e 0x7a035c57305e6) (w 0xe442a7806b00ce 0x18c079828b05aa 0x104107844f0922 0x5401180010006)))))))) (q (q (q (q (q (q (q (w 0x400282808083 0x2ebc696819680c7 0x354c3da853301fa 0x1843eb879512d2) (w 0x16cc2a78391008a 0x2de42d584c30982 0x12fc276841b15e2 0x22aa030c1270b56)) (q (w 0x3c030800104f2 0x113c01182e500c6 0x424880410006 0x3e0008b9d002a) (w 0x256c2608159007d 0x8c5ce89328047 0xfec0d8891f024e 0xc00780051202))) (q (q (w 0x22c2007c0150002 0x13201fc00f00ba 0x2fc416a8763061a 0x33c1c884370516) (w 0x41e78a170083 0x9e400a803f00ca 0x13640b3403f8002 0x1c0a98907134a)) (q (w 0xa7c47c80030002 0xfc17281590fee 0x3c47380cf002a 0x7a001c063000a) (w 0x23ac46288ed005e 0x3c00083f9000e 0x7e0018015007e 0x9e406788ff113d)))) (q (q (q (w 0x1e6c677402f800e 0x1054023854f04f6 0x19042d980cd1142 0xb5421b82e50152) (w 0x9bc00987ee808f 0x11c02088ab02b2 0x7c0178279019e 0xc00a803f0002)) (q (w 0x2bec34983fa8007 0x6c41728007122e 0x14480800f11e2 0xe0008003002a) (w 0xafc3f087c91341 0x31ac309862b1136 0xb9400181d30922 0x239c03280010052))) (q (q (w 0x2694635400f800a 0x239c00181d3001e 0x17f2007c001000a 0x10c41268c111bfe) (w 0x12c3f081590fee 0x74c06785e10c82 0x4002802900ca 0x1fda007c00f0006)) (q (w 0xc03281591a9a 0x3e0078005120e 0x22c4248819909dd 0x4e000800300ba) (w 0xb7c17581930019 0x1a4c536876306e6 0xe445ba8c171306 0x97c07980cf0762))))) (q (q (q (q (w 0x22dc456843704b6 0x224c45c8001000e 0x9e4009805d001e 0x185c603400d8002) (w 0x25dc6354013976e 0x1405a85930022 0x16000800303a6 0xb9462e82bf0e1d)) (q (w 0x56470a87fe8023 0x31ac5cc86130022 0x400181d30922 0x2a008c00d001e) (w 0xe842fe80158b96 0x13646428431049a 0x8c47b81590fea 0x7cc00888ed02ae))) (q (q (w 0xc0e985e1000a 0x160078001001a 0x31c44028c410599 0x1244635860f0c26) (w 0xc0e980051132 0x413c800d0002 0xec4172898a800b 0x12c422804e8023)) (q (w 0x28f425984af0022 0x10dc00185e10c82 0x3c1d882e5019e 0x4600282d5001a) (w 0xe8404b8c850029 0x5643f784d90862 0x443ab88ab0c4a 0x400181d3001e)))) (q (q (q (w 0x413c8005001a 0x2ba432380208003 0x16cc4b4831d1ab6 0x1611a8aba8007) (w 0x3052006c4d90075 0x58421284d50012 0x12cc25783428013 0x127a008c7e9001f)) (q (w 0x2e3c00540158802 0x419c401f951a 0x242011c0190043 0x410c40298002) (w 0x854310809a805f 0xee00082ef030a 0x38aa01fc0010519 0xfc45382e700a6))) (q (q (w 0x10600084a1005e 0x40a0823b0025 0xb4c06180ae8027 0x4009892f1232) (w 0x3941a0808a808f 0xec541807d003e 0x38641778001030a 0x6e415d81590ff6)) (q (w 0x4c02384fd04ca 0x50449a80411206 0x2ec70c401f8002 0x22fc49a801f126e) (w 0x7e01f80290002 0x99401b82850a35 0x40a0801f0cb2 0x52c1a080048077)))))) (q (q (q (q (q (w 0x426c82ef026a 0x22ca020c40f000b 0xec72640478052 0x7c32c84fd006e) (w 0xde00082ef0282 0xfba01dc091117d 0x402d8e0b049a 0x1360148e2a8097)) (q (w 0x13e000890305ce 0x313c091831b0031 0x366409587ab0c22 0x24dc3858c1d075a) (w 0x16e0008315063a 0xbbc06d8a8d0035 0xb64022401b8002 0x1f0c26184c10036))) (q (q (w 0x38640ab800d126e 0x248c14582d5089e 0x223c0ac87fb0f9e 0x13c00f80f30722) (w 0x8ec0a0840900b6 0xcc3e1401b8002 0x6c48c8009126e 0x7c11d840900b6)) (q (w 0x402780f30282 0x350470880048013 0xb4c48c80c3126e 0x56470c87fb006e) (w 0xec0278009125e 0xfc00080af0002 0x253c52680ac800b 0x22fa004c001131a)))) (q (q (q (w 0x4131401b8052 0x26c3878d1e803f 0x146498001003e 0xce000809a803f) (w 0x4ba01bc00105dd 0x40bb403b8002 0x16e0008184809f 0x2f202ec00100d9)) (q (w 0x413340618002 0x19600080a080c7 0xc42033c00105cd 0x4138406b8002) (w 0x1c600080d680db 0x592039c00101b9 0x409940778002 0x1ee00081b880f3))) (q (q (w 0x1a203ec0010281 0x41eb40698002 0x20600080e680ff 0xd8a043c0010291) (w 0x4c47a40018002 0x4c49a4089800a 0x253c354401397aa 0xd3c1a182310fc2)) (q (w 0xf1437d81eb02b2 0xc742df85bd0dde 0x1b143d1408b8c82 0x1924046c5910156) (w 0x23e4a782dd1ade 0xdcc037804f0049 0x2eac35881590dba 0x23c37880b30dda))))) (q (q (q (q (w 0x64c18e88e3051e 0x43413080b2804b 0x63c0258025052a 0x23cc491831d0a02) (w 0xe9c6ea4025800a 0x18243058535071e 0xa644ec84ff01de 0x253c3cc86a9004a)) (q (w 0x1f9c38b86c3131a 0x26743f487e10fc6 0xb5425984af0116 0x23cc09389230c82) (w 0x11ac009831d000a 0x2d9c004402597aa 0x108a004c641129e 0xdb434f875302b2))) (q (q (w 0x12c1dc83bb06e6 0x63c0ca85270a56 0x12e00288f305aa 0x1bc4197873d05c1) (w 0x115a027c6a90cbe 0x13c3ea8993020e 0xa644ec80ef04c2 0x3f44ce85bd0096)) (q (w 0x248c32085011342 0x2438788e30e6a 0x2f54002846b11e6 0xc7403e823b0026) (w 0x23cc01280090fc2 0x1403e823b0026 0x3c004402597aa 0x94392872712d2)))) (q (q (q (w 0x14479831d05aa 0x1f411d80131246 0x2f5470c8bd508d6 0xa5404682c48013) (w 0x3e13082dd1ade 0x4e26881090039 0x10c1bb802b0071 0x51c0438d990482)) (q (w 0x134411d807d000a 0x2f542908009126e 0x165401081248013 0x18cc0ff8a370032) (w 0x246427e806d12b2 0x265ea800900fa 0x22200ec073002d 0x86250817f007a))) (q (q (w 0xc04354800f1965 0x64c39287cf0e2e 0x223c3b587630eca 0xc741c88c170ef6) (w 0x55c21b80f30c82 0x9a007c95b0982 0x6dc00c802b033e 0x324c2ca8079070a)) (q (w 0x13f40368a370002 0x240c70c800f1232 0x8ec01f88f31246 0xb54002850100fa) (w 0x1fa000c0090042 0x5643fd824d0742 0x6000803f126e 0x4014803f117d))))))) (q (q (q (q (q (q (w 0x356c05f80148003 0xefc31f8033133e 0xb541ea859f0ce2 0xfc497400980b6) (w 0x229a000c001001f 0x60008015807e 0x131467681950ad9 0xc42c083f315ca)) (q (w 0x2403086710f56 0x178440d805b11ae 0x16cc491807d08d6 0x180c300863f136e) (w 0x22fc18e89530c8e 0x2464169893500a6 0xb54000800511e6 0x14c45f8157007e))) (q (q (w 0x1de2004c03f126a 0xc3da820103ce 0x1d6c39587170f2a 0x1814004875f0eaa) (w 0x11ac72b8953136e 0xb4c48c85b31246 0x14c45f831d0002 0x322001c03f126a)) (q (w 0x5c1b380098106 0x18403b80810682 0x134c029805b11ae 0x1c5c0ac87fb1c32) (w 0x22fc18e80030fd2 0x19d42f0893500a6 0x3162001c03f0002 0xb7432486cf0156)))) (q (q (q (w 0x864d683c504c2 0x6ac1d984f7131d 0x278c20e838f177e 0x1f943da87e30f32) (w 0x842578048804b 0x1ed40f38c1f004a 0x1cac38b898d129e 0x1f843f28193032a)) (q (w 0x254c27f81270fd2 0x248c16a831d1c32 0x23cc00086410b66 0xb4c001801b000a) (w 0xfc03e80011232 0x6401d80328007 0x67c0118124804b 0x148429e853f0732))) (q (q (w 0x67c01240238c66 0x85c0e0402580c6 0x299c0118025116a 0x324c319803f126a) (w 0x14641f583850056 0x178433a800500fa 0x13f4132807b0002 0x1c5c00840238006)) (q (w 0x22fc18e89d9003e 0x9640c788f31246 0x31840e5806b116a 0xfac01186590b5a) (w 0x324c014851900f6 0xc27e863304ca 0xb54002807d007e 0x11ac33a80010bc2))))) (q (q (q (q (w 0x22c410788f28007 0x22dc10789188023 0x128424982f8803f 0x6c011c90308be) (w 0xe01f8003000a 0x15410880a700c9 0x195a012c341081e 0x84459e8065027e)) (q (w 0x13441a0840f004a 0x178472f810900c2 0x24dc4818001004b 0x6026801b0006) (w 0x42358d65126d 0x601f80050006 0x5c08080090109 0x235c02d840f00ee))) (q (q (w 0xe26980610682 0x601780010029 0x2432002c0710039 0x240a004c001007e) (w 0x48409c4015807e 0x171c02e80190016 0x7e403a85f90b92 0x10c414983890fe6)) (q (w 0x6a005c001049a 0x347200cc1ef082e 0x6400a401d8b1a 0x2d4453400f801e) (w 0x66000802f002b 0x1e240228ba11bad 0xe44260888f0f9e 0x3864093895b137e)))) (q (q (q (w 0x237449184f9066a 0x190418e800f01e6 0x2a013c44f0012 0xb643fd8a83038a) (w 0x248c3e7804502b2 0x49c227893511ba 0x3d44ce400b806e 0x1c344b4888f0532)) (q (w 0xac0058e188057 0x2e4ad84c30982 0x3cc01389190526 0x11ac00c8935063a) (w 0x229c01488bf001e 0x14ac4ce4027805e 0x1c344b4888f0532 0x1bf40ac82308063))) (q (q (w 0x6b46eb86f7069e 0x1f3c3aa87891aaa 0x13e419a80310e4a 0x190418e80f30012) (w 0x256c26084c3086e 0x7e41c44033801e 0x10c412681b50bf2 0x5641c587fb04ae)) (q (w 0x16c41a982090ef6 0x256c26084c3133a 0xa4c01587cf003a 0x248c46e80331232) (w 0xbc45380f3063a 0xa445f802711e6 0x11ac00c89350c82 0xe60008009001e)))))) (q (q (q (q (q (w 0x840c88dd31a9d 0x1fa43f087170532 0x355400e83c50072 0xa4c01587cf0eaa) (w 0x130c26080331232 0x9c479815712b6 0xc7407988dd1246 0x6449a80090c82)) (q (w 0xa445f800f08d6 0x22010c02f114e 0x2c48c40278a9a 0x24d418e80f3004e) (w 0x22fc007846b0032 0x152401788a70052 0x14943bd400b8042 0x1c5c16740278a4e))) (q (q (w 0x356c10f87e91966 0x1f3c6aa801d004e 0xc7407984f90062 0x256c21b80090c82) (w 0xe4c1da4027801e 0x5640858dd30ea2 0x741e283711a9e 0xac3e787330eaa)) (q (w 0x130c26080271232 0x152400588f312b6 0x6449a86410042 0x229c45f80f3063a) (w 0x11ac004802f0052 0xfc46e8923001e 0x405a8dee8013 0x24497400b83e6)))) (q (q (q (w 0x405a4009807e 0xe943c589fa801f 0x208467380e10fc2 0x1fec0018e188033) (w 0xd142f0867502b2 0xfd2001c0090942 0x13c40028017085a 0x134c02c806101a6)) (q (w 0x5643fd82291232 0x24342c189230bc2 0x19c479831d0012 0xc4538e190002) (w 0x27ea001c02f05aa 0xfc00140058fba 0xc00789048007 0x5e0018902801f))) (q (q (w 0x1c47d854b0031 0x3c3208583002e 0xc7400188f90012 0xbc001889b0002) (w 0x3e01f80570007 0x5e0008a471219 0x12fc1b580051579 0x16004811f1946)) (q (w 0x1e544b48e3900a1 0x1400882450f12 0x7c5f085b309f2 0x224c00380e30c52) (w 0x160c32085e1117e 0xa40048003002e 0x11a002c02f001e 0x52001c0050006))))) (q (q (q (q (w 0x4001846b007e 0xc6f88008800b 0x2f0c1fa8386801f 0x34c278840f085a) (w 0x5644ad87fb097e 0xc00485e1006e 0xfc4538e190002 0x229a002c0050942)) (q (w 0x14001846b0046 0xc235800a8023 0x2402f89088017 0x560008003000e) (w 0xcf42dd855113a1 0xc7400482dd1bae 0x1304261800f07a2 0xcf200bc00312b6))) (q (q (w 0x5c2bd803504c2 0x256c10384c30982 0x3c1e888eb15f2 0xc23580f3002a) (w 0x3e32080070012 0x3c44e8df1113d 0x1c16a80030012 0x400280110016)) (q (w 0xe017803f0036 0x24ba002c0011219 0x24dc48180250026 0x102003ce190006) (w 0x24dc70c8d41001a 0x260ac87fb0006 0x229c07980d511e6 0x160178005000e)))) (q (q (w 0x8ca005c0030059 0x389c034823f00ea 0x894249806500ba 0x2c26c81590ff6) (w 0x11ac22f8919126e 0x1400481571036 0xfc0018001000e 0x3f0036)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h16 h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h110 h112 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨(R Z296 u69 69),Z4040,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1316 92),Z2218,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4129,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1542,Z2541,Z3563⟩,⟨Z924,Z1757,Z2753,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3981 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),(R u36 Z2030 36),(R u121 Z2944 121)⟩,⟨⟨(R Z401 u80 80),Z4059,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u92 Z1375 92),(R u37 Z2290 37),Z3328⟩,⟨⟨Z654,Z4155,Z654,Z654⟩,Z1566,Z2594,Z3610⟩,⟨Z971,(R Z1813 u100 100),Z2797,Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4003,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1220,(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z462 12),Z4077,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u21 Z1449 21),Z2394,Z3437⟩,⟨(R u79 Z763 79),(R u79 Z1599 79),Z2643,Z3665⟩,⟨Z1038,(R u37 Z1875 37),Z2829,Z3839⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4021 u20 20),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1248 57),Z2158,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,Z1511,Z2425,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),Z2684,Z3716⟩,⟨(R u21 Z1081 21),(R u37 Z1915 37),Z2859,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z335 79),Z4045,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1339 u122 122),Z2222,(R Z3260 u128 128)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4141,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,Z1546,(R Z2563 u58 58),Z3569⟩,⟨Z930,(R Z1762 u100 100),Z2767,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3985,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1191,Z2047,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z408 1),Z4063,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1425 92),(R u101 Z2317 101),Z3337⟩,⟨⟨(R u16 Z675 16),Z4159,(R u16 Z675 16),(R u16 Z675 16)⟩,(R u79 Z1582 79),Z2604,Z3617⟩,⟨Z982,(R u36 Z1822 36),Z2801,Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1224,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z472 12),Z4083,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u85 Z1478 85),(R u112 Z2409 112),Z3445⟩,⟨(R (R u79 Z771 79) u80 80),(R u16 Z1609 16),Z2647,Z3675⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2839,Z3861⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4027 u20 20),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1271 121),(R (R Z2169 u110 110) u122 122),Z3193⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1516,(R u112 Z2466 112),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R Z2694 u100 100),Z3722⟩,⟨(R u21 Z1086 21),(R u101 Z1935 101),(R Z2880 u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z346 79),Z4049,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1358,(R u112 Z2261 112),Z3317⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4147,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1551,Z2568,Z3575⟩,⟨Z953,(R u36 Z1773 36),Z2776,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1205 u20 20),(R u112 Z2057 112),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z437 65),Z4068,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1433 92),Z2339,Z3378⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,Z1588,(R Z2618 u59 59),Z3641⟩,⟨(R u92 Z1017 92),(R u36 Z1834 36),Z2806,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1228,Z2124,(R u121 Z3143 121)⟩,⟨⟨Z478,Z4089,Z478,Z478⟩,(R u85 Z1488 85),(R u112 Z2414 112),Z3456⟩,⟨(R (R u79 Z775 79) u80 80),(R u92 Z1633 92),(R u36 Z2659 36),Z3689⟩,⟨(R u85 Z1064 85),(R u101 Z1898 101),Z2850,Z3874⟩⟩,⟨⟨⟨Z284,(R (R Z4031 u20 20) u60 60),Z284,Z284⟩,Z1288,(R (R Z2191 u44 44) u59 59),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u12 Z521 12),Z4120,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1529,(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z3524⟩,⟨Z901,(R u36 Z1726 36),(R u37 (R u21 Z2710 21) 37),Z3746⟩,⟨(R u85 Z1107 85),(R Z1957 u110 110),Z2888,Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,(R u85 Z1166 85),Z2009,(R u121 Z2940 121)⟩,⟨⟨Z383,Z4054,Z383,Z383⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2281 37),Z3322⟩,⟨⟨(R u79 Z645 79),(R Z4151 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1557,(R Z2589 u122 122),Z3591⟩,⟨(R Z959 u20 20),Z1808,Z2793,Z3787⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,Z1216,(R u57 Z2070 57),(R u92 Z3088 92)⟩,⟨⟨(R u65 Z449 65),Z4073,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R Z1443 u76 76) 92),(R Z2350 u48 48),Z3417⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4167,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R u79 Z1595 79),Z2630,Z3656⟩,⟨(R u92 Z1029 92),(R (R u36 Z1842 36) u44 44),Z2814,Z3831⟩⟩,⟨⟨⟨Z139,(R Z4017 u20 20),Z139,Z139⟩,Z1235,(R (R Z2141 u44 44) u58 58),Z3158⟩,⟨⟨Z492,Z4095,Z492,Z492⟩,Z1500,(R u112 (R u79 Z2418 79) 112),Z3475⟩,⟨(R u16 (R u12 Z794 12) 16),Z1659,Z2677,Z3710⟩,⟨(R u21 Z1077 21),(R u37 Z1907 37),Z2854,Z3878⟩⟩,⟨⟨⟨Z289,Z4035,Z289,Z289⟩,(R (R Z1310 u28 28) u58 58),(R Z2196 u59 59),Z3231⟩,⟨⟨(R u79 Z550 79),Z4125,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1536,(R u57 Z2490 57),Z3545⟩,⟨(R Z906 u20 20),Z1732,(R u101 (R u85 Z2736 85) 101),Z3754⟩,⟨(R u85 Z1112 85),(R u37 Z1961 37),Z2908,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3943 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z331 79),Z4042,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 Z1325 92),Z2219,Z3252⟩,⟨⟨(R u79 Z557 79),(R Z4130 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1543,Z2551,Z3564⟩,⟨Z925,Z1758,Z2764,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3982 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),(R Z2035 u48 48),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z403 u80 80),Z4060,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1393,(R u37 Z2291 37),Z3331⟩,⟨⟨(R u79 Z660 79),(R Z4156 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1571,Z2598,Z3613⟩,⟨Z972,(R Z1814 u100 100),Z2798,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1221,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z463 12),Z4078,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u21 Z1461 21),Z2399,Z3439⟩,⟨(R u79 Z765 79),Z1601,Z2644,Z3666⟩,⟨(R u21 Z1044 21),(R u37 Z1879 37),Z2832,Z3840⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4023 u20 20),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 Z1251 57),(R (R Z2164 u110 110) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z505,Z4100,Z505,Z505⟩,Z1512,(R u79 Z2426 79),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),Z2686,Z3718⟩,⟨(R u21 Z1082 21),Z1931,Z2863,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z336,Z4046,Z336,Z336⟩,Z1341,(R u112 Z2250 112),(R Z3261 u128 128)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4142,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,Z1547,(R Z2565 u58 58),Z3570⟩,⟨Z932,Z1765,Z2768,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R u112 Z2051 112),(R u121 Z3029 121)⟩,⟨⟨(R u1 Z417 1),Z4064,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1427 92),(R u101 Z2320 101),Z3339⟩,⟨⟨(R u16 Z687 16),Z4160,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1583,Z2613,Z3619⟩,⟨Z983,(R u36 Z1825 36),Z2802,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1225,(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z473 12),Z4084,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u85 Z1481 85),(R u112 Z2411 112),Z3446⟩,⟨(R (R u79 Z772 79) u80 80),(R u16 Z1614 16),Z2648,Z3677⟩,⟨(R u85 Z1060 85),(R u101 Z1891 101),Z2840,Z3866⟩⟩,⟨⟨⟨Z247,(R Z4028 u20 20),Z247,Z247⟩,(R u121 Z1274 121),Z2170,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 Z515 12),Z4117,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1518,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,(R Z2696 u100 100),Z3724⟩,⟨(R u85 Z1103 85),(R u101 Z1937 101),(R Z2881 u64 64),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4050,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2273 u76 76) u100 100),Z3318⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4148,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1552,Z2579,Z3577⟩,⟨Z954,(R u36 Z1774 36),Z2790,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1213,(R Z2060 u100 100),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z440 65),Z4069,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1435 92),Z2346,Z3403⟩,⟨⟨Z714,Z4164,Z714,Z714⟩,(R u79 Z1589 79),(R Z2619 u59 59),Z3652⟩,⟨(R u92 Z1020 92),(R (R u36 Z1839 36) u44 44),Z2811,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1230,Z2135,(R u121 Z3144 121)⟩,⟨⟨Z479,Z4090,Z479,Z479⟩,(R u85 Z1490 85),(R u112 (R u79 Z2415 79) 112),Z3470⟩,⟨(R u79 Z776 79),(R u92 Z1637 92),(R (R Z2669 u20 20) u60 60),Z3696⟩,⟨(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),Z2851,Z3875⟩⟩,⟨⟨⟨Z285,(R Z4032 u20 20),Z285,Z285⟩,Z1293,(R (R Z2193 u44 44) u59 59),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 Z522 12),(R Z4121 u60 60),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1530,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3525⟩,⟨Z903,(R u36 Z1727 36),(R u37 (R u21 Z2716 21) 37),Z3749⟩,⟨(R u85 Z1108 85),Z1958,Z2901,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3958 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),Z2011,(R u121 Z2941 121)⟩,⟨⟨Z386,Z4055,Z386,Z386⟩,(R Z1367 u59 59),(R u37 Z2284 37),Z3323⟩,⟨⟨(R u79 Z647 79),Z4152,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1558,(R Z2591 u122 122),Z3593⟩,⟨(R Z960 u20 20),Z1809,Z2794,Z3789⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z1217,(R u57 Z2074 57),(R u92 Z3098 92)⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R Z1444 u76 76) 92),(R Z2351 u48 48),Z3432⟩,⟨(R (R Z721 u80 80) u110 110),(R u79 Z1596 79),Z2639,Z3658⟩,⟨(R u92 Z1030 92),(R (R u36 Z1843 36) u44 44),Z2815,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4018 u20 20),Z141,Z141⟩,(R u57 Z1239 57),(R (R Z2143 u44 44) u58 58),Z3166⟩,⟨⟨Z495,Z4096,Z495,Z495⟩,Z1501,Z2420,Z3488⟩,⟨(R (R u16 (R Z801 u15 15) 16) u48 48),(R u37 (R u1 Z1666 1) 37),Z2678,Z3712⟩,⟨(R u21 Z1078 21),(R u37 Z1910 37),Z2855,Z3879⟩⟩,⟨⟨⟨Z290,Z4036,Z290,Z290⟩,(R (R Z1311 u28 28) u58 58),Z2201,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4126,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1539,Z2511,Z3546⟩,⟨Z920,Z1737,(R u101 (R u85 Z2742 85) 101),Z3755⟩,⟨Z1128,(R u37 Z1969 37),(R Z2909 u128 128),(R Z3915 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),Z1983,(R u57 Z2925 57)⟩,⟨⟨Z333,Z4043,Z333,Z333⟩,(R u92 Z1326 92),Z2220,(R Z3258 u128 128)⟩,⟨⟨(R Z562 u76 76),Z4131,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1544,Z2554,Z3566⟩,⟨Z927,(R Z1760 u100 100),Z2765,Z3769⟩⟩,⟨⟨⟨Z61,Z3983,Z61,Z61⟩,Z1180,(R u112 Z2045 112),(R u121 Z3026 121)⟩,⟨⟨(R Z404 u80 80),Z4061,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u92 Z1422 92),Z2299,Z3333⟩,⟨⟨(R Z669 u69 69),(R Z4157 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1574 u15 15),Z2600,Z3614⟩,⟨Z980,(R u36 Z1819 36),Z2799,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1222,(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z469,Z4081,Z469,Z469⟩,Z1470,(R (R Z2404 u15 15) u48 48),Z3441⟩,⟨(R u79 Z766 79),Z1606,Z2645,Z3668⟩,⟨(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),Z2837,Z3841⟩⟩,⟨⟨⟨Z173,(R Z4024 u20 20),Z173,Z173⟩,(R u121 Z1265 121),(R (R Z2166 u110 110) u122 122),(R Z3183 u58 58)⟩,⟨⟨(R Z506 u76 76),Z4101,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1513,(R u79 Z2427 79),Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),Z2688,Z3719⟩,⟨(R u21 Z1083 21),(R u101 Z1932 101),Z2866,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z343 79),(R Z4047 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1352,Z2252,(R Z3262 u128 128)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4145 u60 60),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1548,(R Z2566 u58 58),Z3572⟩,⟨Z934,(R u36 Z1770 36),Z2770,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3987,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1202,(R u112 Z2052 112),(R u121 Z3036 121)⟩,⟨⟨Z429,Z4065,Z429,Z429⟩,(R u92 Z1429 92),(R Z2325 u110 110),Z3341⟩,⟨⟨Z696,Z4161,Z696,Z696⟩,Z1586,(R Z2615 u59 59),Z3620⟩,⟨Z985,(R u36 Z1828 36),Z2803,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4011 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1226,Z2112,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z474 12),Z4087,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1482 85),(R u112 (R u79 Z2412 79) 112),Z3447⟩,⟨(R (R u79 Z773 79) u80 80),(R u16 Z1620 16),(R u36 Z2650 36),Z3680⟩,⟨(R u85 Z1061 85),(R u101 Z1894 101),Z2841,Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4029 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1277 121),Z2181,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z516 12),Z4118,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1519,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3521⟩,⟨Z883,(R u36 Z1723 36),(R Z2698 u100 100),Z3733⟩,⟨(R u85 Z1104 85),(R u101 Z1938 101),(R Z2884 u64 64),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1158 85),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,(R (R Z1364 u28 28) u59 59),Z2276,Z3319⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4149,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1553,Z2586,Z3578⟩,⟨Z956,Z1782,Z2791,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1214,Z2064,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1438 92),Z2348,Z3408⟩,⟨⟨(R Z718 u80 80),(R Z4165 u60 60),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u79 Z1591 79),(R Z2620 u59 59),Z3653⟩,⟨(R u92 Z1023 92),(R (R u36 Z1840 36) u44 44),Z2812,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1233,(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,(R u85 Z1493 85),(R u112 Z2416 112),Z3472⟩,⟨(R u16 (R u12 Z788 12) 16),(R u92 Z1643 92),Z2674,Z3707⟩,⟨(R u85 Z1066 85),Z1905,Z2852,Z3876⟩⟩,⟨⟨⟨Z287,(R Z4033 u20 20),Z287,Z287⟩,Z1296,(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,Z1532,(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3540⟩,⟨(R Z904 u20 20),(R u36 Z1728 36),(R u37 (R u21 Z2719 21) 37),Z3752⟩,⟨(R u85 Z1109 85),(R u37 Z1959 37),(R Z2906 u128 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),(R u36 Z2017 36),(R u121 Z2942 121)⟩,⟨⟨Z389,Z4057,Z389,Z389⟩,(R u92 Z1369 92),(R u37 Z2285 37),Z3325⟩,⟨⟨(R u79 Z648 79),Z4153,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1560,(R Z2592 u122 122),Z3602⟩,⟨Z968,Z1810,Z2795,Z3791⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,(R u57 Z2076 57),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,(R u92 (R Z1446 u76 76) 92),(R Z2353 u48 48),Z3433⟩,⟨(R (R Z723 u80 80) u110 110),Z1597,Z2641,Z3661⟩,⟨(R u92 Z1033 92),(R (R u36 Z1844 36) u44 44),Z2823,Z3833⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4019 u20 20),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u57 Z1242 57),Z2145,Z3178⟩,⟨⟨Z502,(R Z4097 u60 60),Z502,Z502⟩,Z1504,(R u79 Z2421 79),Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2680,Z3713⟩,⟨(R u21 Z1079 21),(R u37 Z1911 37),Z2856,Z3880⟩⟩,⟨⟨⟨Z291,Z4037,Z291,Z291⟩,(R (R Z1312 u28 28) u58 58),Z2206,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,Z1540,(R u121 Z2516 121),Z3550⟩,⟨Z922,Z1755,(R u101 (R u85 Z2745 85) 101),Z3756⟩,⟨Z1129,(R u37 Z1970 37),(R Z2910 u128 128),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z334 79),Z4044,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1328 92),Z2221,(R Z3259 u128 128)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4132,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,Z1545,(R Z2562 u58 58),Z3568⟩,⟨Z929,(R Z1761 u100 100),Z2766,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,(R u112 Z2046 112),(R u121 Z3027 121)⟩,⟨⟨(R Z405 u80 80),(R Z4062 u60 60),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u92 Z1424 92),(R u101 Z2313 101),Z3336⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,(R Z1577 u15 15),Z2601,Z3615⟩,⟨Z981,(R u36 Z1821 36),Z2800,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1223,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z471 12),Z4082,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u85 Z1475 85),(R (R Z2406 u15 15) u48 48),Z3443⟩,⟨(R u79 Z767 79),Z1608,Z2646,Z3670⟩,⟨(R u21 Z1050 21),(R u101 Z1889 101),Z2838,Z3854⟩⟩,⟨⟨⟨Z179,(R Z4026 u20 20),Z179,Z179⟩,(R u121 Z1268 121),(R (R Z2168 u110 110) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z509 u76 76),Z4114,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1515,(R u79 Z2428 79),Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),Z2691,Z3721⟩,⟨(R u21 Z1085 21),(R u101 Z1934 101),Z2872,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1154,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z344 79),Z4048,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1355,(R u112 Z2255 112),Z3263⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,Z1549,(R Z2567 u58 58),Z3574⟩,⟨Z936,(R u36 Z1771 36),Z2771,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3988,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1203 u20 20),Z2053,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1431 92),Z2335,Z3375⟩,⟨⟨Z703,(R Z4162 u60 60),Z703,Z703⟩,(R u79 Z1587 79),(R Z2616 u59 59),Z3635⟩,⟨Z988,(R u36 Z1831 36),Z2804,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4012 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1227,Z2117,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z475 12),Z4088,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1487 85),(R u112 Z2413 112),Z3449⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1628 u28 28) u64 64),(R u36 Z2653 36),Z3684⟩,⟨(R u85 Z1062 85),(R u101 Z1895 101),Z2849,Z3873⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4030 u20 20),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1282,Z2188,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 Z520 12),Z4119,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1524,(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z3522⟩,⟨Z900,(R u36 Z1724 36),(R Z2699 u100 100),Z3742⟩,⟨(R u85 Z1106 85),(R u101 Z1941 101),(R Z2885 u64 64),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨Z359,Z4052,Z359,Z359⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2278 37),Z3321⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4150,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1554,(R Z2588 u122 122),Z3579⟩,⟨(R Z957 u20 20),Z1785,Z2792,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1215,(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R Z1441 u76 76) 92),Z2349,Z3410⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4166 u60 60),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,Z1592,Z2626,Z3654⟩,⟨(R u92 Z1026 92),(R u36 Z1841 36),Z2813,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1234,(R (R Z2140 u44 44) u58 58),Z3155⟩,⟨⟨Z491,Z4093,Z491,Z491⟩,Z1496,(R u112 (R u79 Z2417 79) 112),Z3473⟩,⟨(R u16 (R u12 Z789 12) 16),(R (R Z1656 u80 80) u128 128),Z2675,Z3708⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),Z2853,Z3877⟩⟩,⟨⟨⟨Z288,Z4034,Z288,Z288⟩,Z1305,(R (R Z2195 u44 44) u59 59),Z3227⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,Z1533,Z2488,Z3543⟩,⟨(R Z905 u20 20),Z1729,(R u37 (R u21 Z2720 21) 37),Z3753⟩,⟨(R u85 Z1111 85),(R u37 Z1960 37),(R Z2907 u128 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3960,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1169 85),(R u36 Z2023 36),(R u121 Z2943 121)⟩,⟨⟨(R Z400 u80 80),Z4058,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u92 Z1372 92),(R u37 Z2287 37),Z3327⟩,⟨⟨Z651,Z4154,Z651,Z651⟩,Z1562,(R Z2593 u122 122),Z3608⟩,⟨Z969,Z1811,Z2796,Z3792⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1219,(R u57 Z2080 57),Z3105⟩,⟨⟨Z459,(R Z4076 u60 60),Z459,Z459⟩,Z1447,Z2382,Z3436⟩,⟨(R u79 Z761 79),(R u79 Z1598 79),Z2642,Z3663⟩,⟨(R u92 Z1035 92),(R u37 Z1873 37),Z2824,Z3835⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4020 u20 20),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u57 Z1245 57),Z2152,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z503,(R Z4098 u60 60),Z503,Z503⟩,Z1507,(R u79 Z2424 79),Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),Z2682,Z3715⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),Z2858,Z3881⟩⟩,⟨⟨⟨Z293,Z4039,Z293,Z293⟩,(R (R Z1314 u28 28) u58 58),Z2217,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4128,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1541,Z2537,Z3551⟩,⟨Z923,Z1756,(R u101 (R u85 Z2746 85) 101),Z3757⟩,⟨(R u21 Z1130 21),(R u37 Z1971 37),(R Z2911 u128 128),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
