import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2732746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275165736) (lf 57349) (lf 57349)) (lf 4094009381) (lf 5436465223) (lf 139104127525053)) (node (node (lf 42333143965709) (lf 16644882534) (lf 42333143965709) (lf 42333143965709)) (lf 837768498751226002) (lf 1810525) (lf 3211559)) (node (lf 10268893321) (lf 68723570745373) (lf 61029808136231) (lf 3539287)) (node (lf 55528894308389) (lf 1859779) (lf 9372022478413690945710) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 5436448785) (lf 9445881518900173848766)) (node (lf 13892706439) (lf 170428463464486) (lf 16980353229) (lf 3178801)) (node (lf 1286173) (lf 139100905971869) (lf 128108608659625) (lf 3539301)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 1007667) (lf 139648178307096))) (node (node (node (lf 10134560903) (lf 15301640259) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 1728659) (lf 17249018049)) (node (lf 15944596496403) (lf 1116998273120764056) (lf 17114587351) (lf 3440955)) (node (lf 855771900466610318) (lf 12953575599) (lf 1941613) (lf 3506547)) (node (lf 783718705347707014) (lf 180325276237832) (lf 17114800375) (lf 11274616867))) (node (node (node (lf 1677795333) (lf 16644751446) (lf 1677795333) (lf 1677795333)) (lf 106114751766673) (lf 14967038151) (lf 3547567)) (node (lf 12147957909) (lf 1548349) (lf 1876069) (lf 3457353)) (node (lf 106113677893785) (lf 141300197728441) (lf 1957999) (lf 3539327)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 8523833435) (lf 1335403)))) (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 14966989007) (lf 1139548160517701820)) (node (node (lf 95118293082253) (lf 2031851) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 53332555702301) (lf 3408169)) (node (lf 12416393353) (lf 139101174472891) (lf 13208364209366475784230) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 11953940561512599404548) (lf 17248936169) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 123158187999296) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 14027448465) (lf 141304359002337)) (node (lf 44533509398537) (lf 170428463464486) (lf 9298167940976811278492) (lf 3375413)) (node (lf 103914386186381) (lf 9298010295745849426076) (lf 16712016101) (lf 3457383)) (node (lf 3154452519) (lf 127007486173319) (lf 1666398938913718322) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 1597547) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 1810643) (lf 3187075)) (node (lf 29139004497941) (lf 4228358203) (lf 193520556802128) (lf 3375425)) (node (lf 999903581619536014) (lf 17114325167) (lf 13429720636300764741676) (lf 3219847)) (node (lf 26940786663461) (lf 1679555) (lf 17114783959) (lf 12885426211))) (node (node (node (lf 2751602697) (lf 126458870415456) (lf 2751602697) (lf 2751602697)) (lf 12953460905) (lf 2040023) (lf 3375385)) (node (lf 12147925125) (lf 33539064504349) (lf 1603336999258325028) (lf 3195211)) (node (lf 303139) (lf 9445602264933595545760) (lf 13503516619794991923246) (lf 92368640737296)) (node (lf 1532077) (lf 100344827939109294114897932) (lf 16980598971) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 16040714439) (lf 1720444884832075838)) (node (node (lf 112710479093893) (lf 17047576702) (lf 112710479093893) (lf 112710479093893)) (lf 103916265447589) (lf 15101305051) (lf 3522857)) (node (lf 10537361555) (lf 106115557138605) (lf 9076870068535266394310) (lf 3490145)) (node (lf 99517145063557) (lf 1026932878448541828) (lf 1153052362330144976) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 15772155968) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 15101206673) (lf 17249067233)) (node (lf 7674638256168252850312) (lf 101716973658265) (lf 140202833862863) (lf 3506485)) (node (lf 8117414157133615939724) (lf 4362592303) (lf 1117020816129425576) (lf 3309933)) (node (lf 56627600613383) (lf 1035941177349128326) (lf 2023603) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 16913031292) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 1613973) (lf 3260675)) (node (lf 10182836931262867980292) (lf 12685107379) (lf 193520556802128) (lf 3506497)) (node (lf 12953329821) (lf 1441187619047702576) (lf 15906676909) (lf 3441021)) (node (lf 1333091880732491784) (lf 1794255) (lf 17249018089) (lf 14362001443))) (node (node (node (lf 92919001325703) (lf 138553498501216) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 1843353) (lf 3490073)) (node (lf 14429642899) (lf 35738221977629) (lf 130307497435301) (lf 3342667)) (node (lf 1351843) (lf 1597507) (lf 16040911023) (lf 117657408552976)) (node (lf 1925295) (lf 14832738501) (lf 9372081034554964132026) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 12080472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 8781650092566125265038) (lf 9445881521099734106334)) (node (lf 9731956871) (lf 828761849185206420) (lf 15101305037) (lf 3260715)) (node (lf 12550627475) (lf 139101174472877) (lf 9076870068535266164902) (lf 3391845)) (node (lf 125906229502117) (lf 5302181895) (lf 1153052362061512880) (lf 10201423896))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 5839151123) (lf 17249050849)) (node (lf 12013707411) (lf 136902151184553) (lf 14967070935) (lf 3424567)) (node (lf 14966595727) (lf 8523341871) (lf 1941739) (lf 3309935)) (node (lf 96218610196615) (lf 5436399625) (lf 1859795) (lf 10469859356))) (node (node (node (lf 1677795335) (lf 125358687682646) (lf 1677795335) (lf 1677795335)) (lf 11879702673) (lf 188022327492678) (lf 3416479)) (node (lf 12147925139) (lf 16845889723) (lf 1859683) (lf 3227973)) (node (lf 12953329809) (lf 175926223011888) (lf 139104127590605) (lf 3383707)) (node (lf 6789194545579406164104) (lf 1053962173398220994) (lf 2056315) (lf 15301640227))) (node (node (node (lf 92919001391241) (lf 16644866148) (lf 92919001391241) (lf 92919001391241)) (lf 483379) (lf 14967087323) (lf 3522845)) (node (lf 18790686740) (lf 68723839311901) (lf 1062975421309026468) (lf 3408215)) (node (lf 1351717) (lf 811075) (lf 140203773452495) (lf 15771762704)) (node (lf 1417261) (lf 14832738445) (lf 1711436586065690716) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 15771959336) (lf 155655) (lf 155655)) (lf 7315234853) (lf 7449747535) (lf 1153060609606910172)) (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 68725987057755) (lf 3227943)) (node (lf 12416393367) (lf 95509714816837451367415836) (lf 1612349146651181126) (lf 3178845)) (node (lf 55528088969221) (lf 1613893) (lf 16040960233) (lf 10200834072))) (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 6510223377) (lf 9408965512754617893054)) (node (lf 113811198697607) (lf 20804255794) (lf 14832738461) (lf 3211569)) (node (lf 51131384569877) (lf 139100905906333) (lf 16712016103) (lf 3359079)) (node (lf 8412526037914533249156) (lf 56630687883271) (lf 811091) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 14698602707) (lf 17248821441)) (node (lf 29138736029715) (lf 1116994424494424216) (lf 17114587343) (lf 3277117)) (node (lf 999887088542466190) (lf 140200686117039) (lf 68726792429645) (lf 3252619)) (node (lf 1035920284480454790) (lf 180325276221448) (lf 16712130791) (lf 11275624488))) (node (node (node (lf 2751537157) (lf 138552827412566) (lf 2751537157) (lf 2751537157)) (lf 12953460909) (lf 16577650887) (lf 3383707)) (node (lf 99516339626117) (lf 35738222026805) (lf 59930162274341) (lf 3490121)) (node (lf 106113677893777) (lf 106115557105825) (lf 69826438291535) (lf 83572547584016)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 8523833403) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 105565196386356) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 16040730831) (lf 1153060608667254972)) (node (node (lf 112710479126669) (lf 16912449643) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136010772) (lf 68725987057693) (lf 3424553)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 128108608413863) (lf 3375457)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 16040927409) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 15101206733) (lf 141304359002305)) (node (lf 6493974569610265067656) (lf 106115288703145) (lf 140202833862875) (lf 3391797)) (node (lf 6936696433977169445004) (lf 1564735) (lf 15638241449) (lf 3506535)) (node (lf 56628003282983) (lf 127008023044231) (lf 2056439) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 2031683) (lf 11208417415) (lf 11208417415)) (lf 11215841098488869093392) (lf 1728709) (lf 3195139)) (node (lf 29138736029701) (lf 4094124083) (lf 193520556802128) (lf 3408193)) (node (lf 999903581216882830) (lf 1144019871287689390) (lf 13429788191944845393964) (lf 3375485)) (node (lf 1333091880732508196) (lf 1794253) (lf 16577781975) (lf 12886237248))) (node (node (node (lf 2751668233) (lf 15033262176) (lf 2751668233) (lf 2751668233)) (lf 11879653521) (lf 1761433) (lf 3408153)) (node (lf 6641530511650192507012) (lf 68723570860085) (lf 1603340847750348836) (lf 3244363)) (node (lf 319523) (lf 9445602264933595480224) (lf 13503584176538449985582) (lf 105562780467216)) (node (lf 1925293) (lf 14027432133) (lf 17114816731) (lf 16912769148)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 13893165199) (lf 210015244730430)) (node (node (lf 112711552966797) (lf 16913465468) (lf 112711552966797) (lf 112711552966797)) (lf 103915996881045) (lf 16980353243) (lf 3162411)) (node (lf 12550643867) (lf 106115557138589) (lf 9076870068535266394278) (lf 3514795)) (node (lf 125906229469349) (lf 1630279) (lf 1153052362330144944) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 16644571200) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 1008921229322190992) (lf 17249067201)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 15101321423) (lf 3522869)) (node (lf 8117414155484147122316) (lf 8523358271) (lf 893035) (lf 3211631)) (node (lf 6912598055) (lf 1035945575395639430) (lf 2056419) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 14832672917) (lf 3293443)) (node (lf 99516071190675) (lf 12685107355) (lf 15101321425) (lf 3522881)) (node (lf 15100813469) (lf 175926223028284) (lf 16980484301) (lf 3506557)) (node (lf 101716705222823) (lf 1925327) (lf 17249018041) (lf 14362632278))) (node (node (node (lf 84122371432581) (lf 139653010145376) (lf 84122371432581) (lf 84122371432581)) (lf 434227) (lf 2039961) (lf 3522841)) (node (lf 14429642887) (lf 68723839311925) (lf 1062977070778040516) (lf 3391821)) (node (lf 1368227) (lf 565315) (lf 17114718415) (lf 123154966773776)) (node (lf 1532067) (lf 15906480325) (lf 2072701) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 1712209) (lf 9445881521099734106302)) (node (lf 11745239183) (lf 846776247694688404) (lf 16980386013) (lf 3309867)) (node (lf 14698111123) (lf 139101174472861) (lf 9076870067985174806694) (lf 3424613)) (node (lf 125906229436549) (lf 6912925767) (lf 1153051262549885104) (lf 15771828248))) (node (node (node (lf 2617319431) (lf 14362894422) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 12470404365078690807826) (lf 17249050817)) (node (lf 12013756563) (lf 136902151184537) (lf 17114587355) (lf 3473719)) (node (lf 14966841505) (lf 11732696719620923932718) (lf 1958123) (lf 3342703)) (node (lf 127005338443943) (lf 180325276237892) (lf 1859763) (lf 16644276252))) (node (node (node (lf 2751537159) (lf 126458199326806) (lf 2751537159) (lf 2751537159)) (lf 106114751766697) (lf 22951944274) (lf 3449251)) (node (lf 99516339658901) (lf 12550824091) (lf 6913040483) (lf 3375433)) (node (lf 15100813457) (lf 106115691389105) (lf 139104127590573) (lf 3408255)) (node (lf 8560118009301034123428) (lf 1679437) (lf 8523849851) (lf 15302156388))) (node (node (node (lf 684626317392527492) (lf 139653278580836) (lf 684626317392527492) (lf 684626317392527492)) (lf 417811) (lf 14832853147) (lf 3178789)) (node (lf 153933305774088) (lf 33538661785629) (lf 1062977070777794724) (lf 3424599)) (node (lf 29140078370853) (lf 1614019) (lf 140203773452463) (lf 16644177936)) (node (lf 3288703013) (lf 15906480269) (lf 1711436586065690684) (lf 123156577386536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644374568) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 7449731143) (lf 1153060609606910140)) (node (node (lf 95117487743109) (lf 139653412798566) (lf 95117487743109) (lf 95117487743109)) (lf 1387141674136125476) (lf 53332555816989) (lf 3309863)) (node (lf 12416393365) (lf 106115557187765) (lf 1612349146651181094) (lf 3277149)) (node (lf 55528894341157) (lf 6778626117) (lf 17248936173) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 15101206735) (lf 141304359002361)) (node (lf 13892968591) (lf 20804157478) (lf 16980353181) (lf 3309873)) (node (lf 10478164998020038606868) (lf 7084401006900703232156) (lf 15638257833) (lf 3408231)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 811059) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 14430134419) (lf 9482770506747171569856)) (node (lf 29139004465171) (lf 1116998273120665752) (lf 9371954918371161194702) (lf 3277119)) (node (lf 999903581619568790) (lf 17114341567) (lf 68726792429613) (lf 3449251)) (node (lf 1035923583015338118) (lf 12175328519692063703106) (lf 16712130775) (lf 12080021539))) (node (node (node (lf 22541666230281) (lf 139652339056726) (lf 22541666230281) (lf 22541666230281)) (lf 11879686289) (lf 9076798001593970114710) (lf 3178773)) (node (lf 10537312389) (lf 35738222026781) (lf 1603340847750594628) (lf 3539273)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 69826438291503) (lf 85771570872336)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 17114833147) (lf 2031651)))) (node (node (node (node (lf 1597573) (lf 12080144436) (lf 1597573) (lf 1597573)) (lf 11879686285) (lf 14027448463) (lf 2089087)) (node (node (lf 112711552868493) (lf 16913358972) (lf 112711552868493) (lf 112711552868493)) (lf 103916265447603) (lf 68725718491165) (lf 3457321)) (node (lf 1270064574820999186) (lf 139100906021045) (lf 127008828350631) (lf 3408225)) (node (lf 99517413531813) (lf 13758931077) (lf 17248886993) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 123709085556881) (lf 17249067257)) (node (lf 7674566190327676371080) (lf 106115288703129) (lf 15101321435) (lf 3424565)) (node (lf 8117288054694580748428) (lf 4362592315) (lf 136904835899561) (lf 3539303)) (node (lf 2751782919) (lf 1035945575865442498) (lf 2023651) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 2031811) (lf 13355901063) (lf 13355901063)) (lf 11215908654132681342992) (lf 1810629) (lf 3227907)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 23623114844) (lf 3440961)) (node (lf 10805813401) (lf 1581121) (lf 16980484325) (lf 3391869)) (node (lf 1333088032240467976) (lf 1925325) (lf 16712130793) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 15772418144) (lf 84122371432583) (lf 84122371432583)) (lf 12953460881) (lf 16711950551) (lf 3424537)) (node (lf 10268893331) (lf 68723570860061) (lf 125909316706469) (lf 3260747)) (node (lf 417827) (lf 9445602264933327044768) (lf 17114718439) (lf 9664225296)) (node (lf 1433763) (lf 14832771277) (lf 17114816699) (lf 17046683683)))) (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 16040845519) (lf 210015244632126)) (node (node (lf 918828891648401540) (lf 17047683198) (lf 918828891648401540) (lf 918828891648401540)) (lf 846777897163571364) (lf 14832853149) (lf 3195179)) (node (lf 14698127515) (lf 139101174472885) (lf 8781695141208057757862) (lf 3539297)) (node (lf 125905424130181) (lf 5839118407) (lf 1071986469257216176) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 1728595) (lf 17249050873)) (node (lf 10134659219) (lf 136901614280857) (lf 17114603743) (lf 3359031)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 909419) (lf 3244399)) (node (lf 6912532487) (lf 5436399685) (lf 2056403) (lf 125354795368476))) (node (node (node (lf 13745036271623) (lf 17047249022) (lf 13745036271623) (lf 13745036271623)) (lf 106114751783057) (lf 120960373522580) (lf 3326211)) (node (lf 99516339626131) (lf 16845873339) (lf 17248821471) (lf 3547567)) (node (lf 10805780625) (lf 1441187619047702576) (lf 16980484269) (lf 3539325)) (node (lf 101716168335497) (lf 1794243) (lf 16712016057) (lf 15033172003))) (node (node (node (lf 92918464454789) (lf 126459138850916) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 136354475983000) (lf 3244315)) (node (lf 1253401) (lf 35738221912093) (lf 1062977070778040484) (lf 3342675)) (node (lf 1466531) (lf 581699) (lf 17114718383) (lf 125353990062096)) (node (lf 1925307) (lf 13758931085) (lf 68727732019293) (lf 11274838056)))) (node (node (node (node (lf 1409359877) (lf 16644472884) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 6510223439) (lf 9445881521099733975230)) (node (lf 13892722831) (lf 846777897163456660) (lf 15101304989) (lf 3326251)) (node (lf 14698373275) (lf 103915996946589) (lf 15638257893) (lf 3457381)) (node (lf 6641602578041397330052) (lf 5839052807) (lf 1007715) (lf 16644243480))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 1761491) (lf 141304224555201)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 140202699579599) (lf 3506487)) (node (lf 12819062935) (lf 12953575611) (lf 1925347) (lf 3482023)) (node (lf 127004935774343) (lf 1477224662940811272) (lf 1728691) (lf 138548935098396))) (node (node (node (lf 22541129293829) (lf 14362173526) (lf 22541129293829) (lf 22541129293829)) (lf 97318390276241) (lf 188022327492678) (lf 3482023)) (node (lf 10537345173) (lf 16845856923) (lf 15504023779) (lf 3408201)) (node (lf 15101075617) (lf 106115691389089) (lf 130307497500845) (lf 3441023)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 8389615707) (lf 15435874339))) (node (node (node (lf 756688309476966532) (lf 15435915366) (lf 756688309476966532) (lf 756688309476966532)) (lf 12550840499) (lf 14967070875) (lf 3309861)) (node (lf 18790686728) (lf 68723570810925) (lf 1892455) (lf 3473751)) (node (lf 55528357437477) (lf 1630403) (lf 131407143362735) (lf 138548129792016)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 1711436586065559612) (lf 125355600674856))))) (node (node (node (node (node (lf 1106053) (lf 138549740404776) (lf 1106053) (lf 1106053)) (lf 90673421238059478307602444) (lf 14027448519) (lf 1153060609606779068)) (node (node (lf 112709673787525) (lf 2031723) (lf 112709673787525) (lf 112709673787525)) (lf 1387141674136125460) (lf 68725987057741) (lf 3375401)) (node (lf 12416458905) (lf 106115557187741) (lf 1612345298024710182) (lf 3342685)) (node (lf 55528894275589) (lf 6778560517) (lf 16040960177) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 123709085573265) (lf 17249067261)) (node (lf 1187857) (lf 20804255782) (lf 139103053652125) (lf 3326257)) (node (lf 88521223397525) (lf 9298023808194401632412) (lf 136904835915945) (lf 3424615)) (node (lf 1368103) (lf 118211393151111) (lf 679987) (lf 92369446043676))) (node (node (node (lf 11208351879) (lf 15436636262) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 14698569875) (lf 3162371)) (node (lf 15944596496389) (lf 1531963) (lf 1843297) (lf 3350935)) (node (lf 999903581619568782) (lf 17114325179) (lf 68726792233005) (lf 3187075)) (node (lf 1384489) (lf 1695949) (lf 17114783975) (lf 12080930868))) (node (node (node (lf 1677860873) (lf 125359358771296) (lf 1677860873) (lf 1677860873)) (lf 106114751733905) (lf 1843415) (lf 3277077)) (node (lf 12147990677) (lf 68723839311931) (lf 1603340847750594596) (lf 3162443)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 69826438094895) (lf 10939924496)) (node (lf 1433773) (lf 7315628109) (lf 16980599003) (lf 2031779)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 14966972615) (lf 210015244730478)) (node (node (lf 95118293049477) (lf 17046683755) (lf 95118293049477) (lf 95118293049477)) (lf 103915996995749) (lf 12839492372788972978204) (lf 3506473)) (node (lf 1270064576834265106) (lf 139100906021021) (lf 131407143297191) (lf 3440993)) (node (lf 125905692598437) (lf 15369543813) (lf 17248886961) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 12885778496) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 14027432081) (lf 141304358969537)) (node (lf 7674638256168252850316) (lf 136902151184565) (lf 140202833862871) (lf 3473717)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 16712016041) (lf 3178861)) (node (lf 6912548903) (lf 963883583311200390) (lf 2023635) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 1810581) (lf 3252619)) (node (lf 10182728842672787832836) (lf 12819341499) (lf 23623114832) (lf 3473729)) (node (lf 10805813393) (lf 35738356260913) (lf 15906676941) (lf 3416479)) (node (lf 1333091880732508168) (lf 1695939) (lf 16712130745) (lf 1597603))) (node (node (node (lf 92918464454791) (lf 16644833376) (lf 92918464454791) (lf 92918464454791)) (lf 7084346957107568115856) (lf 2040033) (lf 3473689)) (node (lf 10268893319) (lf 35738221977645) (lf 128108474179749) (lf 3293515)) (node (lf 811043) (lf 9445602263833815416992) (lf 16040911055) (lf 13087408144)) (node (lf 1532079) (lf 15906513101) (lf 16846119099) (lf 17046986878)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 16040714383) (lf 140204578824415)) (node (node (lf 918828892453707908) (lf 139654889193596) (lf 918828892453707908) (lf 918828892453707908)) (lf 846777897163571348) (lf 139103053766813) (lf 3244331)) (node (lf 120407060603027) (lf 106115557073053) (lf 9076843046387410583718) (lf 3375461)) (node (lf 99517413499013) (lf 6912860231) (lf 1153052362329948336) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 139650862661696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 6107619411) (lf 141304224751809)) (node (lf 10403094675) (lf 106115288604825) (lf 140202699612375) (lf 3408183)) (node (lf 12819112091) (lf 8523341883) (lf 1007723) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 4765294601) (lf 2056371) (lf 126454307012636))) (node (node (node (lf 22541666164743) (lf 123159664394326) (lf 22541666164743) (lf 22541666164743)) (lf 12953460911) (lf 1761367) (lf 3350935)) (node (lf 10537312403) (lf 12819325083) (lf 9445746397716005126304) (lf 3178821)) (node (lf 12953329817) (lf 175926223028272) (lf 15906480301) (lf 3359103)) (node (lf 101716705222821) (lf 1925339) (lf 1153058410315186360) (lf 15033720928))) (node (node (node (lf 92919001325701) (lf 15301697636) (lf 92919001325701) (lf 92919001325701)) (lf 3557187603) (lf 6241869907) (lf 3293467)) (node (lf 153933305774088) (lf 68723839311917) (lf 1044961022799544484) (lf 3359063)) (node (lf 1859747) (lf 680003) (lf 16040714415) (lf 126453501706256)) (node (lf 1053944579064430754) (lf 15906611405) (lf 68726792364093) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 6510223437) (lf 9445881521099197104318)) (node (lf 11745222791) (lf 4228276263) (lf 123709890863261) (lf 3391789)) (node (lf 981886983818403986) (lf 139100905971885) (lf 136904835916005) (lf 3506533)) (node (lf 8412526040113757855906) (lf 6912794631) (lf 1007699) (lf 138548666662936))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 1794259) (lf 17249018081)) (node (lf 1220629) (lf 864792845361676440) (lf 14967038159) (lf 3522871)) (node (lf 14966841499) (lf 140200686117051) (lf 2056427) (lf 3391859)) (node (lf 127005338427527) (lf 180324605132808) (lf 1126035161941164210) (lf 139648446742556))) (node (node (node (lf 22541666164741) (lf 15772336214) (lf 22541666164741) (lf 22541666164741)) (lf 11879686313) (lf 22951944262) (lf 3514795)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3424585)) (node (lf 88521223381137) (lf 106115557171377) (lf 9298226494919463764140) (lf 3506559)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 8389615675) (lf 15436374118))) (node (node (node (lf 24740957921293) (lf 15772467302) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 9224371956933029675162) (lf 3326245)) (node (lf 153933305774088) (lf 68723570810909) (lf 61029808365607) (lf 3490135)) (node (lf 29139809902597) (lf 1728707) (lf 140203773255855) (lf 139647641436176)) (node (lf 7315267629) (lf 1695823) (lf 1711436585126035516) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x116244cc39b08b1 0x1d14387489b8742 0xa7244fc66d113b 0x184a450c0e30322) (w 0xd0c0fb48a38bb6 0x167c309433f867e 0x1c663a78718914b 0x198c453c6f708bd)) (q (w 0x3f4455c6691153 0x22be1fa8094915b 0x1bda458c2ad052d 0x22d636d88b38eb2) (w 0x1af428385a50549 0x1bfc32e865f0e52 0x6bc32ec45f0dfa 0x1ad245cc39b116f))) (q (q (w 0x22f633488bb8eb2 0x22fe13980f90546 0x1c34460c74f0e99 0x1334462c5f91187) (w 0x23262a18487118f 0x232e1fa83f10265 0x233602b805f0009 0x79419c81a90541)) (q (w 0x193c33d86970316 0x14323864d0c92 0x16bc2da86188cf7 0x23464598668919f) (w 0x19c07e88d388b6 0x184c2d082a291ab 0x197c3ae86bd11af 0x236637d86ff0cb6)))) (q (q (q (w 0xa8a46dc5a708b5 0x179430148dd84e6 0x23863ac875691bf 0xbc4471c0c9050d) (w 0xaf43f948e58b4e 0x16ac30148e79066 0xcf41a081f691d3 0x17943158606867b)) (q (w 0x21bc0ae883291d7 0x23be3a786ca91db 0x20d2478c2bb11cd 0x20da479c62f0c4a) (w 0x23ce47988970c6e 0x1ba247ac5750475 0xadc40248f78e92 0x181a473c8e711e2))) (q (q (w 0xc5447548f18bca 0x23ee3ac870a91f3 0x23fe26788fd8eae 0xac615882b51009) (w 0x1ab2480c34903ed 0xd1430e46ad8e8a 0x18ac41949038982 0x23ce4798893112a)) (q (w 0x2416394873d0df9 0x1bda483c8bb0d51 0x242622c88fb91f6 0x1b44388c7130e21) (w 0xd561aa84cf1217 0x1e72486c8ef0d55 0x239c3c3878b0572 0x24462cf860e921f))))) (q (q (q (q (w 0xac43f882bd1039 0x244e2f286048563 0x1b2248ac3330c25 0x18a447849178eb2) (w 0x246e45d86c89233 0x1ea248ec18d03ed 0x16c414b491f81c2 0x248e12d81f69243)) (q (w 0xa82492c26906dd 0x171443249278d6a 0x38440e49298b82 0x24b62a6860a9257) (w 0xd5a497c5b70c09 0x1c2c26749319236 0x1c2437749338cc6 0x24d60f283c50d36))) (q (q (w 0x24de06c827f052d 0x164a49cc0d90031 0x181a49dc54d0aea 0xd141b6493d862a) (w 0xb84303493f82ae 0x79432b869c9283 0x250e45284588d3b 0x181a4a2c5a509d1)) (q (w 0x37448f49478642 0x133c4858356923f 0x252e10481f69293 0x624a6c74f0d55) (w 0x182a426c7e7109a 0x1d5a253c4a70aa6 0xacc2eb4757922e 0x253e2a0860a922f)))) (q (q (q (w 0x1c5c4a8c7590e45 0x25562f0861292a7 0x11fa4abc54d0b21 0x1a6c0f249598bce) (w 0x246624d89188d37 0xd4a4adc8a508b5 0x1ad4152491b9236 0x1ab43a8495d8cc6)) (q (w 0xbfc2fe828712bf 0x1d424b0c0c90916 0x257c2fe47518e8a 0x24e6074893892c7) (w 0x16524b2c48b0bf9 0xccc15049678abe 0x25ae364835292d3 0x25b6199891b0541))) (q (q (w 0xd4c477c8ef0e99 0x1aac3a7868892df 0x1a2c3a286cc92e3 0x25d623e84c492e7) (w 0x25de0a48141081e 0xa124bcc5ef0b7d 0x25ee17f848b12c6 0x1cca4bec6f708b1)) (q (w 0x23de2b483c511ee 0x1bfc4a1497f866a 0x1af432d865f0eba 0x196e19982a10d72) (w 0x1d7432fc7450df5 0x16842d3891508b2 0x1d1436f465b8cb6 0xf0437dc70f0dbf)))))) (q (q (q (q (q (w 0x196a4c0c4cf1287 0x74c2cc4983834e 0x1e8431082310382 0x260e0b985c31306) (w 0x1ae24c2c5e50c31 0xa8435cc75d0e8a 0x8b42cc49878c26 0x243c0e381c11313)) (q (w 0x260e0b985d31306 0x19324c5c0690ec5 0x263600286970e86 0x7da453c933114d) (w 0x1d143454933863e 0x26462408454931f 0x1322499c30d1265 0x1c44267499387c6))) (q (q (w 0x190432d878a932b 0x103c4c185d7034e 0x1e441be83af080e 0xe4c027850f08d2) (w 0x13224cbc50b0b86 0x230c2fe48c5918a 0xa624cdc4d11333 0x9cc142491d923a)) (q (w 0x25f6331897c933b 0x1e824cfc59d09cd 0x260c2eb89970c5a 0x1e441d78407081e) (w 0x170c1c9837d08d2 0x260e287850b009e 0x125e08a849708fd 0xd5a4cbc27d03ed)))) (q (q (q (w 0x156427a49a18666 0x269613982a09347 0xc8e187832303ed 0x184a4d3c18109d1) (w 0x195c32a49a991fa 0x195e13f80bc8cab 0x1af437fc7130dfd 0x26b60c081ca9357)) (q (w 0xd4a461c8c309a1 0x26c626689af9216 0xdaa484c9090999 0x25bc2fe49b385c2) (w 0x2436486835292df 0x155c1ec49b5850e 0xdf42cc8593080e 0x26664cc84cc936f))) (q (q (w 0x83e2cc820f0b21 0x26924dcc8fb0999 0xd4c36486630d6a 0x53c05849bb85e6) (w 0x1644107855e937b 0x175c0e989b6937f 0x70429f85eb03ee 0xeba4e0c04f02e6)) (q (w 0x270430c89c3881e 0x13c1be8231068e 0x74c0e049c188ae 0x270c31049c5845a) (w 0x115c027837d1382 0x2706287850b0b86 0x8b44e1c5ed03ed 0x103c2cc820f0c32))))) (q (q (q (q (w 0x11a442f83af080e 0x5cc2e1837d1382 0x2706287850b009e 0x25b24e3c8ef0bf5) (w 0x209c4e4c27305e6 0x70415982b91022 0x101c4c481a702e6 0x13c1be8865075e)) (q (w 0xa924c4c50b0a1e 0x9cc22f89cb9356 0x16624e7c393139b 0x8b41d789d1880e) (w 0x13c0b9837d0382 0x2756285850f13a7 0x1a3c371c7130dc5 0x202a4ebc1cf0782))) (q (q (w 0x1efa4ecc65b139a 0x19c064877f137a 0x198c33480fd01f2 0xa9420984070d6a) (w 0x27644108273075e 0xacc15c81d303aa 0xe4c1be898913aa 0x19ca0eac04f034e)) (q (w 0x11a40ea46738cc2 0xcf20eac9c11306 0x5441b7836d062e 0x170c0ea85d69307) (w 0x193400241d58a16 0x198c49349898c9e 0x8c4116836a924f 0x16641f7855e937b)))) (q (q (q (w 0x106c2cc49d58b26 0x276e03280fc93b3 0xefa4eec44312f1 0x1a7439d49df80d6) (w 0x278e2a0859493c3 0x1a42345c89d0d15 0x198435f46918cc2 0x227613f80188d7f)) (q (w 0x7da450c2971142 0x44c09849e58376 0x198633086b293cf 0x1342359c98d03c9) (w 0x1a5c0f2498d8df6 0x27a62ce84e48d2f 0x7da375c6eb0789 0xc2c0fb49eb860a))) (q (q (w 0xacc45089ed863a 0xa5c0c8889c9143 0x23bc2ff489d853a 0x16dc16a891c93df) (w 0x108c3bf42d58a7e 0x134437d83ba923b 0x18b431a889693e3 0x27d608a847e93e7)) (q (w 0x19aa4fbc5eb0976 0x1b724fcc6ab0e9e 0x1a440e649fb8e32 0x27fe0a780b293fb) (w 0xa5a500c7190d11 0x1cf43704a038422 0xa02502c66f0dc3 0x281407f40bb8176))))))) (q (q (q (q (q (q (w 0x28262d08914940f 0x1da2505c6cd06ad 0x1342506c06b00ce 0x284607f8a0f913e) (w 0x1936327864d1199 0x184a327c55b09e9 0x22f407e48cd8b42 0x192432380049427)) (q (w 0x192639e868c8c8f 0x272c22e468d8cde 0x270a50ac2731397 0x12ec31149c38a7e) (w 0x22840e04a178bd6 0x1d1433648a182e6 0x3e450cc6cd0cdb 0x186a50ec3571437))) (q (q (w 0x5cc4e24a1f8bca 0x274e23489d2938b 0x11a4510c37d075d 0x274a4e8c9d11447) (w 0x2896285850f0376 0x8ac2b4832f13c1 0xa224f0c60f0c26 0x28a607f8a2793f2)) (q (w 0x702515c06101fd 0x28be0278a2d82e6 0x143c02781d313a1 0x70428585c30bae) (w 0x27460278173144a 0x1332512c2730549 0x53c09a4a318246 0x28d623488649467)))) (q (q (q (w 0x624e8c63513a1 0x16f413f8455005a 0x634105829903c6 0x6251bc939113a) (w 0xa642df81910882 0x12a451b89971272 0xf1c1e883d31142 0x227416a8469075e)) (q (w 0x142c2e181bb0566 0x5cc02789390a1a 0x1c2c26642d586fa 0x11742d382a4913b) (w 0x17c42e986209143 0xf444e8850f0b86 0x13c1be83af081e 0x28de1c784f6932f))) (q (q (w 0x110451cc01912ce 0xa3414889970b7e 0x1434287850b0b86 0x7bc0f389d102e6) (w 0x101c1e3822d0462 0x13c0f8837d075e 0xa6413f8a38932f 0xebc20383c71272)) (q (w 0x66c4b34a3986fa 0x16fc22089678032 0xdf41d78407078e 0x8b44cb8a39051e) (w 0x14344e881e703e2 0x5cc027850b0a1e 0x1bdc450450d8b86 0x1ac07e46f78d6a))))) (q (q (q (q (w 0x17c251dc6691473 0x265c2eb850d0c5a 0x7bc4e8850b0b86 0x7c41be83af07a2) (w 0x274a286c469009e 0x265e287850b0ba6 0xa5c14e827f12cd 0x24e4287850b132e)) (q (w 0x131c4e882d502e6 0xf1c286822d03ce 0xdf423483af080e 0x3f21d7c04f03e2) (w 0x259e1ac850d9432 0x131c16a83af0381 0x7064e8804f02e6 0xb562ed833312dd))) (q (q (w 0x3fa1d7c48b1139 0x6040e649978196 0x28664e6886293a7 0x4ba51ec04f1441) (w 0x19044134a3f8222 0x11a450c89cd1392 0x27261c981a713a2 0x17f2520c089015d)) (q (w 0x1aac3a682870b42 0x11a451e46598cb2 0x17ec11e89e28d57 0x198c364874b06b2) (w 0x219450a859f0dee 0x1aac20383a50c5a 0x143c28581a70726 0x27244f982f31392)))) (q (q (q (w 0x143e0d389ce8a17 0x143c331c469104d 0x4d2285c6410a16 0x1ac456450f811e) (w 0x1bde50280fc8d57 0x3fa3a6c265015d 0x10dc48449c980d6 0x2f24f1c483139f)) (q (w 0x196c4104a058222 0x69c28588110c5a 0x28561d281c10726 0x285428586411015) (w 0xd1c311450b8382 0x207c0d38a18942b 0xe4c1d2850b03aa 0x13c51181c113a2))) (q (q (w 0x242c26841c188e6 0x1a1a285c35703ab 0x1ad635a87598eb2 0x4ba4e8c6350b31) (w 0x24341424a19822a 0xb7416d85be921b 0x290e20f84c885bb 0xd6250ac5ed1429)) (q (w 0x26ac22e4a458492 0xc444f542a98552 0x291e237887093d7 0x21ca483c907050d) (w 0x7044e08a4988de 0x18b40e08a489383 0x286c1ac49c19382 0x292e17c83589493)))))) (q (q (q (q (q (w 0x293614485a509cd 0xfbe2cc83ef0b25 0x73a527c68d01fd 0x168c2814a5180d6) (w 0x9544f54a5388ba 0xcfa52ac36d06d2 0x295e1b4836f04c2 0x2c252cc0bf01ed)) (q (w 0x1d743074a5b8136 0x145a393c7270e8a 0x1d162e1851f09ba 0x17ec38dc7510e35) (w 0xc1c18b81f68ea3 0x9f40d0829494bb 0x281c1e04a5f83d2 0x29862d18506940f))) (q (q (w 0xdb249cc37d1271 0x38414c4a6384ae 0x299e2a0860494cb 0xda41b782630679) (w 0x1ca639e872894d3 0x146a391c7590e45 0x1cf438e47598726 0x1cf607082968e3b)) (q (w 0x27ac19e822d06d9 0x98419e4a6b8622 0x8ea536c36906de 0x29ac19e82550136) (w 0x29ae536831113d6 0x29be0d383930a2d 0xb7a530ca6108b9 0x126c3054a718226)))) (q (q (q (w 0x29d61c184e894e7 0x181253bc113025d 0x8bc4a54a798a9a 0x29ee02285169297) (w 0xa5c14e827d1295 0x16cc30d4a7d86de 0x2a062dd829494ff 0x12541c5bb0531)) (q (w 0x171c28946558caa 0x2a1e03483c2950b 0x1852544c1ef064d 0x136c2824a8b8eae) (w 0x280e5018298951b 0x4d2369c6d50da5 0x136c2834a8f805e 0x27420c4a918736))) (q (q (w 0x2a564e1861a9527 0x11e02180470155 0x2a5e0ae833d06d9 0x2a660b8817514c9) (w 0x2a6e18c830903ed 0xca60f381ef0651 0x184254ec4dd0a21 0x15d44e14a9f8bb6)) (q (w 0x1872550c6210c3a 0x24045504aa38656 0x24062e3856d142a 0x2a96188826306dd) (w 0x2a9e30185b309f1 0x270c0fb83470c39 0x16dc29c86049553 0xc541b4829714fa))))) (q (q (q (q (w 0x187c2d5862094fb 0xbc10981a08c3f 0x22be01888ae8c43 0x70a310c1710c41) (w 0x5d414041c382e6 0x17c629f85f08503 0xeb22c0c53b0b01 0xdf41d843ad86fa)) (q (w 0x137e1c084de8763 0x7121c8c37b0721 0xdf41d941c582e6 0xece29c855e86fb) (w 0x6720d0c1710341 0x5c40d1419d82e2 0x6960b881a48347 0x2ea0cfc171033d))) (q (q (w 0x5c44a540bb85b6 0x152e299854a85b7 0x6da2a4c5330a91 0xddc21d41b782d6) (w 0xe261b983888877 0x15aa0c4c1690311 0x14d42b4455f8a6a 0x62e0b4818a8ad3)) (q (w 0x297a2b5c1eb136d 0x564536494b83e6 0x297e0ac8a6a936f 0x1233dc1690cf5) (w 0x192c00246538ca6 0x1632880048c97 0x792328c69303c9 0x1a640f246938d2a)))) (q (q (q (w 0x81e34f820683cb 0xf12166c6c10599 0x1ba41e246958dce 0x1a7e37683c48d33) (w 0xf12360c6ef0789 0x1bcc1f443c58de2 0x10ee37a843a87d3 0x16a2373c73f0b51)) (q (w 0x1d3c10345a98e82 0xfa63a783e8840f 0x19c2373c74f0dcd 0x1b5433c46718e26) (w 0x19463a386508cf3 0x192a34ac7470d29 0x1d24349464b8e92 0x1a663a486988d27))) (q (q (w 0x1b62341c7430d05 0x1cdc00246d58e86 0x79639b81e4800b 0x19da34fc7370d3d) (w 0x1c2432946778e12 0x1b0638486c08ca7 0x1a9a33fc6c70cfd 0xf3c00c46a78d8e)) (q (w 0xdfe1bf8018879f 0x621bdc37b0031 0xdc400c46c79092 0xe061c0801886e3) (w 0x621e4c3c90031 0x1fdc00c43d587aa 0x1ba642180188db3 0x62376c8250031)))))))) (q (q (q (q (q (q (q (w 0x215400c46ef90a2 0x1bce41d80188de3 0x6237ac8470031 0x20fc00c47098f1e) (w 0x1cde40780188e27 0x6239fc76f0031 0x5c1ec40198f5e 0x1d063e783d8802f)) (q (w 0xf62006c00d07b1 0x1f8c3a040138026 0x137e0bb84de87b3 0x1b1a05dc1750175) (w 0x1f341b846c78fc2 0xe060bb838086e3 0x1ba236cc7c30db1 0x1f2c37646e98fb6))) (q (q (w 0x1bbe3f586ee8ddb 0x1bca378c7ef0de1 0x1f7c37a46f38fa6 0x1c263c287088deb) (w 0x1cda389c7d70e25 0x1d9c39f47378f8e 0x663d280188e7f 0xdfa3a0c1811499)) (q (w 0x233c2b98013001a 0x5c42647438882 0x1d1e444800d0026 0xa8a3a4c71909cd) (w 0x181a3a7c7610d7e 0xc9c14b47678432 0x1dbe2db85ed1406 0x64c3c7c27f0531)))) (q (q (q (w 0x7fc1f289348f5f 0xf9627384e90a66 0x26223e6c39b102d 0x116c22f8439073a) (w 0x20421083e88f9f 0x2062a1848d070a 0x1ea21f4c1910531 0x182a210c2f305f2)) (q (w 0xd0c1b6448d894a 0x1f8e25286068fc3 0xa523fbc2e106b1 0x252c13e880f8066) (w 0x20ee4c683c2904b 0x1ace0d581b10d65 0x68241fc5e50c39 0xa5414b8033042a))) (q (q (w 0x210e30586070b6e 0x209613e8825052d 0x986130825503ed 0x72a423c27d14e1) (w 0x125a424c16b02d2 0x110e2f384b90886 0x2f622280f10179 0x111606a811104fe)) (q (w 0x195224bc67301f9 0x1332428c05f00ae 0x9e4151485591fa 0x73c0be81a90d3a) (w 0x9ec15148cf83a2 0x252c42888ce9297 0x233e25b874690a3 0x181a4c6c5a70545))))) (q (q (q (q (w 0x7943614a4d8bd2 0x1433343038606 0x199e24284cc800b 0x1b0e3b5814f0f55) (w 0x1a5a535c0c101f1 0xcb419884970c9a 0x1b4c1ac82f506ae 0x19cc53586911092)) (q (w 0x21260d785068c9b 0x125a428c8510789 0xfdc3034a6d80d6 0xfdc24987469557) (w 0x2ab62f289130c0e 0x2abe25f84b90e8d 0x1bb2558c0c10ca5 0x2ace0068013002e))) (q (q (w 0xa9255ac5a10541 0x4c3784ab7835a 0xdaa55cc891001a 0x139c3ec4abb868a) (w 0x1c5255ec16902de 0x238446b4a6d94da 0x235e38a870b0d7e 0x14cc29b85fb1115)) (q (w 0xcec0f286c4957f 0xc41c841e58592 0x39c09a845507ea 0x1b1629b85f88677) (w 0xbb4560c5df0bf9 0x2b0e2e4862285db 0x3c607880f31099 0x2b1611182250c21)))) (q (q (q (w 0xa72563c62b1225 0x2ad45624ac9858a 0x2aea55ac2230442 0x15a43074abb8c66) (w 0x93432886a09597 0x13ae01284ea959b 0x24ca567c6271309 0x2b460b9853b046a)) (q (w 0xf12569c5a50a0d 0x8841534ad58d4e 0x88c1504ad78446 0x1b1629986c495b3) (w 0x2b6e0b581690399 0x151456ec1fd0bfd 0x2b861738ac095bf 0x342571c1591575))) (q (q (w 0x5e45644005800a 0x8941108a8c81a3 0x2b9e00289c895cb 0x1392574c56d0b31) (w 0x1ac0e64aeb89b6 0x13ae0c184ea95db 0x123a577c41d0dd5 0x1a7c4c487050182)) (q (w 0x16dc3034af18dd6 0x14d43074af38536 0x178c3094af58a6e 0x10f422a4af7865e) (w 0x2bee26c84e695f3 0x183a57ec06b0781 0x17ea57fc4cf0806 0xd4a580c54503fa)))))) (q (q (q (q (q (w 0x27a42fd4b03865e 0x2c1620e83c093d3 0x2c02583c03506f5 0x6824cfc545133e) (w 0x53c19d4b018aaa 0x3f2584c43d0642 0x1294584405780ae 0x2b760ff8adc9613)) (q (w 0x1bba585c56d0c45 0x1a340e84b0d81d2 0x167457f4b0f81fe 0x74405f80d09623) (w 0xcac30940d181fe 0x2c1e0b88b069627 0x3d4339869101a1 0x20c455940d1838e))) (q (q (w 0x2c5639a85689567 0x2c5e18f85551225 0x2ba58cc82503ed 0x106258dc09d0852) (w 0x274214856f074a 0x12943be4b1d897e 0x189c4784b1f8eca 0x2a84131836a9643)) (q (w 0x2c8e319834502a2 0x3f2592c73b0ad1 0x15d44994b27913e 0x2ca65908627130a) (w 0x1a6a581c2e71605 0x2c5a595c23f0486 0x4c3794b2d8c4e 0x2cbe42f8017001a)))) (q (q (q (w 0x1bee26786fb0785 0x2cc636488e10c25 0x73a599ca6d09a1 0x49259ac35712e6) (w 0x19dc329810f018e 0x2b842fe8b2b0bba 0x19e4460805714d6 0xbe438a870d0ce6)) (q (w 0x6a41988b34821f 0xcb42868352824b 0xbdc34d467785ce 0x19dc595812512ce) (w 0x1ac37d841d0d82 0x1eec0738af90706 0x120424584870906 0x19de42588870fca))) (q (q (w 0x19dc33cca6d0999 0x1d8233bc83310c2 0x125e0358915092e 0x1eea535c5b30c45) (w 0x1b4c1a94b3785f2 0x1b4c3fb80d09673 0x1fde4a184d081a3 0xcbc19a82f50d35)) (q (w 0xd4a4a1c35706b2 0x123c1728b3b9662 0x24d4381832f0bc6 0x2c243dd4b3d8d2a) (w 0x296457c4b09890a 0x1bec38a83830ce6 0x14344a14b3f899e 0x1a543608703091e))))) (q (q (q (q (w 0x2bdc49a450d80d6 0x1c0e4998b188d2b 0x154c2cb83ed0c05 0x12dc25e822f0e8e) (w 0x1c0c2ba89850c36 0x17242f28627162e 0x1c0e44988890fce 0x250e33686cd06a5)) (q (w 0x2c24121823f1679 0x221c3f282490ef6 0x1c0c44a88931096 0x263c4284af7838e) (w 0x1b2436689551176 0x2bdc06883570ec2 0x120459f83df083a 0x21e442588870fca))) (q (q (w 0x2254419833300d6 0x71c07a82c50e06 0x2cac063865290a3 0x90c48a85e30606) (w 0x252c02b80ff047e 0x19cc06888e106a6 0x1c5438586d30d7e 0x22541998851099a)) (q (w 0x3d403582c50e06 0x221c3f281c70506 0x19dc41988611096 0x19de470861481a3) (w 0x1822381ca8b06ad 0x282415148518bd2 0x2a82504c8bb11c2 0xf0a545c633067e)))) (q (q (q (w 0x2a5257bc66f0dc2 0x18cc1318257067e 0xc4c0a8833a952b 0x2c661c383be9613) (w 0x6bc2748a010399 0x58c3bd4b3d89b6 0x2cfc189833b0846 0x120424587bb087a)) (q (w 0x2d0459384cc9683 0x2d0603580d110c2 0x91415282791269 0x19bc45d8649039e) (w 0x1dec24480fd0cd2 0x5440ac81a70f76 0x2942bb836b0476 0x7dc3a3821f04ae))) (q (q (w 0x15542f485e7067a 0x120430586070aa6 0x222444387e50fce 0x2d0e31d806b1096) (w 0x15bc5a2c4a10e8d 0x166c2cb85e70a62 0xcf42aa86050c16 0x1eea5a3c15906d6)) (q (w 0x2d0c1b5848502a2 0x154c3a383ff067a 0x15540fb82570bce 0x120430385e90c16) (w 0x2d0e3f388890c76 0x2d1a5a4c1af0399 0x106c211877b04da 0xc5431d8b431666))))))) (q (q (q (q (q (q (w 0x1f9c0e38b411126 0xa9a068c0d11112 0x5641b54a139426 0x15843074b3384da) (w 0x144411a81f69683 0x15542d985e90a2e 0x2b25a1c60b0c0e 0x27421484a9029e)) (q (w 0x17a43024b4787a2 0x215642a88a29697 0x34245ec8bd1295 0x15c428c4b4d88d2) (w 0x2d4634681cc969f 0x7dc49985550c09 0x2d562ed899896a7 0x144a5abc00d0721))) (q (q (w 0x18b42b686190b66 0x16cc2884b598a46 0x15b40e08b5b8c32 0x2d66316852316b2) (w 0xa845aec6bf0e59 0x16fc2b08271151a 0xd245504a8d8c32 0x2d8618e89ed16bf)) (q (w 0x25be24582f912dd 0x4924e3c9c706a5 0xccc5094125847e 0x262445e80fc96c7) (w 0x3fc5188ae6917b 0x19cc38883531296 0x1d843af86d30d7e 0x101420e898095cf)))) (q (q (q (w 0x2b9c4aa86150dd6 0xccc1c38385117a 0x24d43338302917b 0x7dc3af82c70e22) (w 0x15542b085710c2a 0x7f411e859b0b32 0x13a2181c35306ae 0x5a40b78adb1402)) (q (w 0x224400b8ab89403 0x19de33b870a9573 0x133256dc7610c29 0x18944894ae79216) (w 0x1a3634680fc96cb 0x12042664b67839e 0x2c9e59384ce96d3 0x27aa5b5c4110c45))) (q (q (w 0x26dc52f8a55046e 0x122c2664a5f82b2 0x98c12b81f696db 0x5d40b8829484c7) (w 0x2c5e58b833e96df 0x133a5b8c26306cd 0x23125b9c0ff113e 0x176430d48c58bb6)) (q (w 0x4aa5bbc99916eb 0xa8a095c29b0c42 0x16845bcc6c91176 0x27bc1ac4b7b86a6) (w 0x23be477835893df 0x28b2504c3331411 0x2df628b8511046a 0x137a505c66d1415))))) (q (q (q (q (w 0x1b241ab44df8a7a 0x73a5bfc3331412 0x203c14b4b818d16 0x2e0e5558b64901f) (w 0x183a533c2e114cd 0x183a5c2c4cd11fa 0xd1c30d4b878bb6 0x99412c89c303ee)) (q (w 0x2e2e0358b269713 0x2e245c6c7710846 0x130c25d8b2f07de 0x1f4c42f8b590ada) (w 0x26fa5c4c62d0b82 0x125459784290ae6 0x27525c7c85f0946 0xc742df861704b2))) (q (q (w 0xcec1468b6113da 0x22c09a428d829e 0x53c5b087430c2f 0x186a3a1c43f01ce) (w 0x27b409f8b918aea 0x2cbc0458135025a 0x16d421f87430986 0x53c0738b8f051a)) (q (w 0x2a32146c7d310be 0x43c32647439546 0x43e24584cd0e2a 0x43c3d8828d1719) (w 0x217441c87d110c6 0x34431685c10bae 0x1124594428d969a 0x237a224c5e50e86)))) (q (q (q (w 0x2cbc326c5530942 0xa3422484c30976 0x2e2442d84df035e 0x209c3e9885f0c5a) (w 0x2d3406885c110b2 0x16dc2de8742851b 0x2ba224cb61052e 0x53c3a1c2590136)) (q (w 0x108c14e877113da 0xfac59e86fb02f2 0x1f4c42f838307ea 0x15d41a4861a951b) (w 0x16f414b89ed1547 0x128c54684550b6a 0x112426184bb165e 0x1f4c42f85d501ce))) (q (q (w 0x148c42d81af0b82 0x2a361c18b3c8893 0x218c08784490f61 0x1ac42e88390fa2) (w 0x148c26f88270c5a 0x2d3442c828d01a2 0x2d942c1861a821f 0x2a8c5a98933068e)) (q (w 0x1f4c42f810f0bca 0x2d34146862d0b82 0x27b414b410f81a2 0x176c24b428d81ce) (w 0x2d34413810f10ca 0x1334121850c8893 0x238438889550d2a 0x107c18186c90da2)))))) (q (q (q (q (q (w 0x22f437d841b083a 0x2d8c0d781ad10b6 0x20e43e887d310be 0x1ac092886310ba) (w 0x218c31a833310b2 0x219406882830892 0x4965a68827021e 0x216c181c1af16c5)) (q (w 0x1ac06881250a46 0x2d34413810f10ca 0x18842de829a821f 0x1126229829a824b) (w 0x231427189fd0e29 0x1ec224bc83b099a 0x125c240848b1612 0x2d3408788590846))) (q (q (w 0x6bc52f877100ca 0x16bc2e1892910b6 0x2d343e9885f0bae 0x138e068810f055e) (w 0x16f40bc8a8d08a9 0xc4c0738297053a 0x1436240848b0f62 0xb844f5857516ed)) (q (w 0x162c54a458386ce 0x217c2e083450b06 0x160e32082af0fa6 0x125c2118a5f0ee1) (w 0x1f4c42f858310ca 0x1ac28681af0c82 0x125e157852310b6 0x138a286c82516e1)))) (q (q (q (w 0x43c3208859092e 0xa5224bc0d1169a 0x16c4302880f1602 0x1ad40e644e38b56) (w 0xa7413881790542 0x1ac22781af052e 0x138c2eb852310b6 0xc54421850d0656)) (q (w 0x71c320849710c6 0xabc5a687d310be 0x3f2068c0d1021e 0x2b941ab410f80b2) (w 0xe142a184e4892f 0x14361f9839089c7 0x160e19881b30541 0x194c407c1b50549))) (q (q (w 0x100428148bd8d36 0x1bb2462c4cf0806 0x157a4fec06f00ea 0xa40574a8d8e66) (w 0x80c0c44ae58162 0x27064e085129603 0x2c262e0860d0a22 0x1522594c2f30bf5)) (q (w 0x108c2674b4d8e5e 0x2d86278845496a7 0x2bc0588029012d 0x2d8e31c86028053) (w 0x2a525b8c54d0c05 0x29ea5bbc5c70ada 0x153c2cd4a7b8086 0x2e362cf845a9713))))) (q (q (q (q (w 0x23ee26688fb08b5 0x287a5c7c54109c9 0x26c0a04b938c56 0x2a9419f8368972b) (w 0x26642cf88fa972f 0x2e6e319893e9733 0x2ca461c8c30bfd 0x10fc22a4b9d8112)) (q (w 0x15440cc84f4973f 0x2e8e2e185d69743 0x170c5d2c5230bad 0x14440e08512974f) (w 0x2eae26e84f49753 0x18b45d6c5290bad 0x147c26e84f2975f 0x2ece31a8bac9763))) (q (q (w 0x23aa5dac39b08bd 0x13325dbc31b094a 0x13745d449a99352 0x175a5dcc5c30a3e) (w 0x1baa5ddc5c30a3e 0x24142814bbd8f9e 0x23a45d94bbf88be 0x170441f4bc18a9a)) (q (w 0x22cc4a88a529787 0x2f1636d83c094a7 0x23ea5e3c4db09cd 0x2f2e2418bc9886e) (w 0xbdc56ecadd06b1 0x24961558924979b 0x2c1a5e7c4dd0b7d 0x115414e829704fe)))) (q (q (q (w 0x3f403587f497a3 0x11bc41e4bd38566 0x2f5e19988d897ab 0x14bc42288490fe9) (w 0x1ca41bc83750a46 0x2f6e239878c97b3 0x187a5eec6371279 0x10c426b4bdf8aea)) (q (w 0x171c2b6861897c3 0x2f96258861e97c7 0x8540ce4be78ae6 0x2fae18d860a97d3) (w 0x21261bc83751091 0x187a5f6c31b0c0d 0x130c30f4bef896a 0x1294304461f8ae6))) (q (q (w 0x179418c860497e3 0x17945514bf38ab6 0x234646880f897eb 0x11725fbc15706d1) (w 0x1e3440680c911a2 0xddc1ba82bb055e 0x11645ec86fc91a3 0x2fee157829697f3)) (q (w 0x16525e1c6251785 0x11cc4254bfd8ae2 0x2de65bc835297ff 0xd5a600c25f07dd) (w 0x176c48a4c038492 0x301e4ef87f4980b 0xde41bb82730b51 0x3cc2324c098bb6))))))))) (q (q (q (q (q (q (q (q (w 0x30362a684f49817 0x2fe2607c55d0339 0x11725fcc37706ea 0x1e3403583bf116a) (w 0xdd415982b50fea 0x208a15ac37306ee 0x24b442048b5980a 0x1eb44d384a50636)) (q (w 0x208c15c88d10fea 0x3024151884f0666 0x1c645e9880d04e6 0x1bfc2eb86bf0ce6) (w 0x11645fc87010df2 0xddc1ba84730f1a 0x20e42e1837906e6 0x175c2938c068f5b))) (q (q (w 0x1b842e18373056a 0xdd41bb845d0dfa 0x2c2215acbdb1072 0x2f642b6861b0b66) (w 0x1bf435f82a30656 0x2034139845d0e02 0xdd43d68853056a 0xad62e1883906ee)) (q (w 0x18d432088b5109d 0xdd422c86ff0ebe 0x18b442947ad86ee 0xad441c87ad8f5a) (w 0xa4427a42b588d2 0x213e03380fc9083 0x22d61bb837508b9 0x212439586ff1131)))) (q (q (q (w 0x9ac2cc484986ee 0x106c21185610eda 0xdcc1ba83bb0a06 0x1b843948bd906f2) (w 0x21243fa88b50dfa 0xad442284691072 0x9cc14342b597aa 0x20e43d682b486e7)) (q (w 0xcf41b242b588d2 0xad615a884a86f3 0x1db60b38313025d 0x165a3d6c54d1695) (w 0x137427b4845845e 0x234631e893c9093 0x269e25585eb08fd 0x2d2e13983330545))) (q (q (w 0xa125e9c6df0d99 0x1afc56d4bd585e6 0x2f6647f861495b7 0x2f6e2d885cf052d) (w 0xa625fcc1af0cb5 0x22c0594c0788a2 0x175a608c42f1813 0x5440974c13855e)) (q (w 0x2fd63138bf4982b 0x25aa60bc5770b25 0x2fa42794c1985e2 0x18e44964be989ee) (w 0x153431386029837 0x18d42eb4c1d8bca 0x13da610c523183f 0xbcc1a94c2388a2))))) (q (q (q (q (w 0x309e46d82a4984b 0x27b4423c347108d 0x99412c81f71386 0x248e12789229853) (w 0xc8c2b882530b25 0x94c0f04c2b8c16 0x171c2884c2d8376 0x15b42e38518985f)) (q (w 0xcdc19c89349863 0x30d601a819c9867 0x13d461bc4f30422 0x24b430185b31873) (w 0x182a61dc6350a9a 0x214261ec31b0c76 0x1c22428c1f70646 0x1e6c0068013002e))) (q (q (w 0x110406c8656987f 0x47e16b811e8caf 0x22cc45d88db0545 0x86416781f69883) (w 0x50a621c6070c06 0xbfc4b2411f823e 0xbf42fe49658bb6 0x15762ae84f8988b)) (q (w 0xbf414282030bfd 0x256a623c8c1129a 0xe6c32d4c498666 0x17042e187ed0fba) (w 0x11bc3ea465b82d6 0x5a40b68bd48fab 0x312e38584c897ab 0x2a44482c90508bd)))) (q (q (q (w 0xbe44cc4c4d8736 0x250c07c4c4f8916 0x314623487d09287 0x5bc0b5839b0a0d) (w 0x5a40b58aec98a7 0xfa607483e898ab 0x139a53aca7508a9 0x244422d4c578a82)) (q (w 0x29f60708a7c9223 0x1f7262cc5bd0531 0x1bfc22f4c5b8a0e 0xe6c4828c5298bb) (w 0x170c3e889058fba 0x193a62fc5d70b8a 0x19c451c4c618332 0x31961528c638d7a))) (q (q (w 0xa9435d864915d9 0x1f040b4816d02d6 0x15b42e38a1e95db 0x1ae635c861098cf) (w 0x14bc634c62d0bad 0x188c2da846498d7 0x5b40b582a498db 0x1f44291890498df)) (q (w 0x1afc152490588d2 0xabc3208c5e98e3 0x18b448b4c5f920a 0x312403587ed0f82) (w 0x19c437f876101fa 0x31bc35e86bf0cb6 0x317c3e484730f06 0x1f9423487d1120a)))))) (q (q (q (q (q (w 0x1f4621184d08cb7 0x2752482c1bb169d 0xde25a7c6330ada 0xcfc531437982ae) (w 0x298e5cb8aa513d6 0x144c5cbc4111441 0x31ce23987e498bf 0x2f5632d8bd50f89)) (q (w 0xae429786410bad 0x1f742e18c550f82 0x1ca432487e518a6 0x5b40b582a50d76) (w 0x31cc3c18bd50f92 0x25743434bd5929a 0x2f5435b8c6e98e7 0x31d62b68b0897ab))) (q (q (w 0x1e8a4a7c2e1129d 0x2bb43c14c77894a 0x2732576c2bb0572 0x170c3ee8c798736) (w 0x196c3e2816b0bae 0x2f543f4863715da 0x181c170828495db 0x129462487ed0bca)) (q (w 0x1d8407c80c90f46 0x1afc4a686710dfe 0x5b463786b70d7a 0x1fa432d87c502d2) (w 0x11345d847ed97aa 0x11cc3f6878298df 0x11523f6caed0f92 0x12945f88aed8b6a)))) (q (q (q (w 0xbc405f87a38f46 0xa241c1854105c2 0x5b427484e7050a 0x196c3e2816f02d2) (w 0x1c3438c87150cc2 0x1fa431a87ec98f7 0x31f629487ed97aa 0x148c1da895118b5)) (q (w 0x1ac62a8a010d0e 0x31ec0b7816b099e 0x1fa43f68c7d0fb2 0x1f54239878317aa) (w 0x15041c187a2876b 0x13a405f80c905c2 0x1c641448285157a 0x2a4439687250cc2))) (q (q (w 0x14b429387d90fba 0x5bc0b4816d02d6 0x2f543f4865b0f8a 0x31dc305416b8fda) (w 0xa142a080c905c2 0x147c3ec84e70512 0x1c644a88c530fba 0x31543448687129a)) (q (w 0x1f041da87c90c6e 0x5bc0b4816d02d6 0x2f543f4865b0f8a 0x5a623987830fda) (w 0x2a6a0b5c2b717ed 0xf7c247416d8aea 0xed62cf845882df 0x133a200caff0802))))) (q (q (q (q (w 0x5a43f2465b8836 0x1a263168ba482d3 0x31423c1c52318e9 0x102c2c0416982d2) (w 0x166a3d1c5930b36 0x129a3e0c5530856 0x17c42df44a78636 0x2ee16e80bb022a)) (q (w 0x1e320b4c1690fc9 0x18ac5f945f197fe 0x1f163138c668f1b 0x129a344c5c70d11) (w 0x9b457144a78c76 0x1f562e38b588f93 0x2f3a3ecc5c31751 0x18d45e047dd8b86))) (q (q (w 0x1fa62928c2c8fcb 0x1dba3f6c5251209 0x17945c1476f8bca 0x28063198a62920b) (w 0x267a531c633162d 0xf1c5a3499f83f6 0x2b8e2e38b0a957b 0x1462585c5251855)) (q (w 0x2eba28ac5150b5a 0x189448245198b82 0x2c5e2948c3a920b 0x4c61f883f50261) (w 0x5a417582fd1599 0x5a40638ab0968f 0x2bcc2da8b609563 0xc8425286070c16)))) (q (q (q (w 0xd42864b5981ce 0x2bcc30585b508aa 0x12940738321128e 0x262e035898a928f) (w 0x2d860d7827318e1 0x2e0e0d7827318e5 0x2d8439083b709d1 0x141c5c183b7839a)) (q (w 0x2d860c084db035e 0x136c0d783b70a0d 0x1cd639a855e876f 0x26125c1c1870511) (w 0x18c45f04ba58c52 0x2ebe2b787d89753 0x182a5e0c52f183d 0xe6c4564bd587e6))) (q (q (w 0x148c416866317c3 0x1e2c29787f300d6 0x124c5594bf388e6 0x15bc4998b430942) (w 0x309c0d385150ae2 0x19a42e188bb1166 0x22b407e882d0726 0x20c43e5806b1172)) (q (w 0x18d45f98469104e 0x22ec4598c2697ef 0x1e2c5fb87f297ff 0x64c548882a97ef) (w 0x309e0f081e3034e 0x2efc1e0856113b1 0x3643d7882b09b6 0x9ac613805313fa))))))) (q (q (q (q (q (q (w 0x1b84394884f0ed6 0x117c38086fd0ce6 0x245c2e1882d0736 0x11a44138bf70566) (w 0x11cc3c5863517e6 0xe6c21c845c8f5f 0xb2416582a093b3 0x140e1cd85028597)) (q (w 0xc7c30549fd89b6 0x2d74152431f8aaa 0x9ec1524bf39522 0x130c25d874697ef) (w 0xeb61d68050984f 0x21ba615c57b0c45 0x5c39f4c2d88e6 0x1de63bc8013001a))) (q (q (w 0x135a61dc6251309 0x132224fc42b093e 0x16e422a447788ee 0x133c1ef84cc98a3) (w 0x27860b489e098a7 0xf92359c1690d65 0x5a432343e582d2 0x192e0b4864a8c8f)) (q (w 0x262232ac1690ca9 0x5a4329498982d2 0x1a6e0b4869a8ca7 0x1a5a34ec1690d39) (w 0x5a4328469782d2 0x1a4e0b486928ca3 0x1a523e7c1690f9d 0x5a449a469582d2)))) (q (q (q (w 0x2cae0b48b2a926b 0x2bc2566c1691599 0x5a40024af182d2 0x7960b481e4800b) (w 0x2ef245ec1691179 0x5a46194bbd82d2 0x30ce20d859a82d3 0x1fe262ac41d1269)) (q (w 0x11ac4304c5b88d2 0x11cc3c84c678f3a 0x31ce6338c7188d2 0x6da63acc530789) (w 0x1c1263bc6530d0a 0x5be0b7869f8d3e 0x1fe2382c6530d35 0x1df263dc8590302))) (q (q (w 0x2ce43b04c7d8846 0x62c329867c9673 0x30ee2e08c3a8317 0x31fe2e085c31109) (w 0x5c00680130e25 0x19541e24c8190da 0xd641968b2a9907 0x105461f4c8586a6)) (q (w 0x18ac5c9883f08f2 0xc5456388f907ee 0x2b1e2498c3e91f3 0x1e72643c16306d5) (w 0x23e61a288f90b82 0x159419c86b91349 0xfc45ea46b98366 0x2f560c0828887e3))))) (q (q (q (q (w 0x2e4a644c90f04e6 0xac0ed416d82da 0x86409a4c8b83c2 0x5cc4f242198436) (w 0x62a646c51513cb 0x62e14282870046 0x323e0f381ef0649 0x1d62648c0e908a9)) (q (w 0x28b428d4c93834e 0x325e0228a20992b 0x74264cc51d0a25 0x13c2884c9b8302) (w 0x14f429d8c9d8a26 0x302e1d58c0a993f 0x2cba650c1af1349 0x17444444ca388d2))) (q (q (w 0x329e237886c994b 0x32a6343895116c1 0xf341e983d71945 0x1a1a655c8891947) (w 0x6bc03281cf17fe 0x1e6e239879a995b 0x8f41368779195a 0x200c1eb83d3079a)) (q (w 0x72a1e6c8891956 0xf5e0c081af1952 0xa121e6c2690799 0x60413981d112e2) (w 0xf34291887e8ef3 0x2884236886c92e3 0x25c42888c9f0fb2 0x170c29e83d30a76)))) (q (q (q (w 0x186a1e6c3cd10fe 0xf3444449718b8e 0x13d461a84f2879b 0x32b621c86e69957) (w 0x2e4a657c38f09f1 0x10c42c84b938b8e 0x14ec3ec886d0c7e 0x117a658c53d0a72)) (q (w 0x32c44444cb397ae 0x7c41e681eb04de 0x32c429188889963 0x32d629388889963) (w 0x14ec65a87d91111 0x32d64368cb10a7a 0x288265bc98d08b9 0x149c64f851108da))) (q (q (w 0xf4c29d88890b86 0xf4e65a8cb10a7a 0x139a0c4c0230311 0xc92100c201040a) (w 0x18943018917094a 0x7d429f81eb16ca 0x7d62e083cd0a72 0xd4436488bb11b9)) (q (w 0x186c40d832b05e6 0x8f429d853f122e 0x22341e688310b82 0x24d20fac62d03ea) (w 0x7d444442058456 0xb8c177869c83eb 0x2384452889888db 0x8f45bf481b9166)))))) (q (q (q (q (q (w 0x2244446c3cd1062 0x265434741f583ea 0x1ac59a499583a2 0x10c43188590966b) (w 0x29825b2c5390a76 0x130442f4a618736 0xf4c43f81af14c2 0x252264fc9511166)) (q (w 0x186c2c8832b0836 0x21b444485c10c5a 0x9bc446889116ca 0x14ec29f81eb03ea) (w 0x20c411e853903e2 0x327c36441eb879a 0xf34418823d06ae 0x170430d86190656))) (q (q (w 0x7c6444853b0a7e 0x7c4401852f1111 0x7c60f58ca503d6 0x2fe20facad30541) (w 0x21fc418826f8736 0x200c0f8889107a6 0x7ac2978ca3079a 0x254453041eb9112)) (q (w 0x254c5b041f19166 0x2372150c181178e 0x19a407c43cd9236 0x1d7432f8bb487a7) (w 0x140a418cb870a7f 0x1d3c30a450392a2 0x22361998bd711b6 0x21fc20d839b114d)))) (q (q (q (w 0x21b442f87d90b2a 0x14e429d846f08d2 0x261a29ec1eb0a7a 0x2f5c65988db0a02) (w 0x3e2436c333111a 0x246e35888918ce2 0x14bc29e4949850e 0x13944fd83ba92a7)) (q (w 0x200e4a98802930f 0x1c3c36f8afd0f35 0x165c20d84cf1006 0xe6c0f585390a76) (w 0x14f4291887f10be 0x14f42e88469194e 0x14e6573835883d7 0x14ee46c88db0e9d))) (q (q (w 0xa1229ec333180a 0x25cc0e8470f8302 0xec23cdc3590e9f 0x30c45e48038092) (w 0x21fe019819c90bf 0x13924a9c32b12a9 0x320a4fdc4e91602 0x9d41424ad38186)) (q (w 0x2bf65a38acd15cf 0x1cba580c5630c1d 0x90c0e8472f8ca2 0x264c1e14b4782fa) (w 0x192c3514993883e 0x2d86125806100b2 0x2d9634b81ad1311 0xf601e803b1141))))) (q (q (q (q (w 0x2f1e0db86930d01 0x327e19a832f0d35 0x4d20f5c1eb1111 0x167428248898062) (w 0x32960d781f09947 0x33e3238665019d 0x1996113822b0a09 0xd444d281c90509)) (q (w 0x329e36986bf0cc2 0x17ea5d4c4b51751 0x177c2fd4cb18a8a 0x2c8c18b8aa0996b) (w 0x2c8e17b8cb09543 0x1e82658c2e71969 0x23e63c4879f11f2 0x32d600e802303a1))) (q (q (w 0x146a65cc5e10789 0x5ec33d4cbb8ae2 0x14233dc18104e6 0x13746174cbd8132) (w 0x2b9a65fc51d0ada 0x16842fc4ae785d6 0x330e60e881e9983 0x3262662c2ad0539)) (q (w 0x32662e384dd0ada 0x2e92663c5b309e5 0x13ca5d2c5c70af6 0x48c1a94cc98a3a) (w 0x332626e8cc88247 0x7da19fc1eb067d 0x7ac19e41f783d6 0x260e0f58982867b)))) (q (q (q (w 0xc8a4eac1eb13a9 0x7ac4f6432383d6 0x27ae0f589ea93db 0x26fa52ec1eb14b9) (w 0x7ac53449bf83d6 0x24060f5890094d3 0x26da16dc1eb05b5 0x7ac54b49b783d6)) (q (w 0x2a6e0f58a9a952f 0x2aa2499c1eb1265 0x7ac52a4aa983d6 0x360f5800c94ab) (w 0x98252bc1eb14ad 0x7ac009426183d6 0x5e0f580168027 0x2a525a1c1eb1685))) (q (q (w 0x7ac5454a9583d6 0x2d5e0f58b569517 0x297a146c1eb0519 0x7ac1314a5f83d6) (w 0x28060f58a0084c7 0x2dda531c1eb14c5 0x7ac6214b7783d6 0x248e0f589229887)) (q (w 0x30a2585c1eb1615 0x7ac4284c2983d6 0xde60f5837890a3 0x32325a7c1eb169d) (w 0x7ac4f24c8d83d6 0x5b60f5816c93cb 0x1a6a0f5c00d0e6d 0x5c37747378662)))))))) (q (q (q (q (q (q (q (w 0x5c00986f49997 0x5443b24ccd801a 0xcfa361c6c302b2 0x5743d94ccf8622) (w 0x4c0f54cd182a2 0x154427d41eb802e 0xd92669c52b031e 0x1b6266ac33d1246)) (q (w 0xdb236cc00d002e 0xc5449249239246 0x2f7e1a48bde924b 0xd240fb4cd79266) (w 0x28408f814899b3 0x20c01b40a181de 0x336e2d08284823f 0x332a424c5211091))) (q (q (w 0x1a6a665c00d0026 0x17f266ec2e305de 0x5c414c4cdb99b6 0xd246154cdf82ea) (w 0x335c5904c2b8b8e 0x64c4244cd78c4e 0x338604d80aa9093 0x7da02ac05501f9)) (q (w 0x7da671c25304be 0x4d409780890226 0x23e43c54ce58646 0x12ec2618ab291f3) (w 0x5c009801899cf 0x130c6404ce9801a 0x6141424ceb8976 0x4c36c4ced85de)))) (q (q (q (w 0x33be11381b68db3 0x3356097811319a9 0xcf2492c63d1249 0x5ac1b7825b84b6) (w 0x80e101828482d7 0x18e4678c42509ad 0x331e2a68cc699e7 0xdaa67acb710a56)) (q (w 0x317c28b4cf784c6 0x14bc1298c8a98bf 0x23c631288f099f3 0x193a67dc5271745) (w 0x19c3bd464f831e 0x3b4077884c99fb 0x34062b8851299ff 0x10b6213842d0e8d))) (q (q (w 0x211e0fb89c3108d 0x1d1a681c4b30e8d 0x341630585e70aa6 0x2dc2683c0431099) (w 0x14ac27a4d098c72 0x27b414e4d0b8a9a 0x189448b40db81b6 0x6340fb4d0d8b82)) (q (w 0x27b414b829d04fa 0x20b431788849a1f 0x2f742d585d69a23 0x8a43084bdd8c6e) (w 0x345628a88809a27 0x188a505ca0b01f9 0x2bdc07e457f8afe 0x2d7e5af8aa895ef))))) (q (q (q (q (w 0x1d1a68bc7490cd5 0x31aa68cc4ab0962 0x27946804c6b8b82 0x158428a4d1b83ee) (w 0x347e1d08bbe9a3b 0xd62690c39d1905 0x4ba691c4d11216 0x89c0f2413d827a)) (q (w 0x1cbc2a441e5854a 0x1cbe08a812c8a93 0xdba692c52d0bad 0x30ca693c16114ba) (w 0x5cc0ed4d298a82 0xe846414d2b82e2 0xe4c68e4d2d8746 0x34be04e80b09a3b))) (q (q (w 0x34c619683310e09 0x287a39bc32d0e6d 0x34ce2e3857b0692 0x248a69ac5791309) (w 0x5ac18c8309067a 0xcac4d9416b82ae 0x26ce21183c09247 0x34de3f683231685)) (q (w 0x342a69cc3230c0d 0x96c1b44d0b82e2 0x1f6212dc1511306 0x5fc33d4b419682) (w 0x7dc2be8c3e8cf7 0x2a1e2118a868afb 0x34ee291852910e9 0x2a523c6c78d067d)))) (q (q (q (w 0x105441f4a958b16 0x2df269ec5e50c36 0x69c3a24b7d972e 0x11e40f54b978726) (w 0xa2c4a787409a7f 0x19ee33d82888e83 0x6924a7c555067d 0x155419e4d418632)) (q (w 0x202a6a1c60506ce 0x253c4894d458f5e 0x29c41314d478f8a 0x352604f81f694e3) (w 0x23ac1fb84790e8d 0x34f42bd8a9b1226 0x164a6a5c83f1726 0x2ddc2b687c5129e))) (q (q (w 0x2e4e2bd8b92929f 0x24ee3fe893b1011 0x2a6c18c833f1725 0x353619e8cf69727) (w 0x98a6a7c9f90515 0x154c2cd4d518f5a 0x1d3e124874e9aa7 0x7da6aac5b3175d)) (q (w 0x1f642b8856f07b2 0x15542d985e70bd2 0x15bc55c4d578aa6 0x15540fb4d598ada) (w 0x35761a381f69ab7 0x357e2aa820b0b25 0x25f252dc25914b5 0x24c3a34d618726)))))) (q (q (q (q (q (w 0x358e0978135022a 0x8d611a822d0b25 0x25b41a987571199 0x30e453c48cd8666) (w 0x18d42a685ab0b5a 0x82427a4c398a52 0x69c68e4d659956 0x33661a38cd89acf)) (q (w 0x2d025d5c51d1755 0x33725a0c5b30bb2 0x87c49a4d698ca6 0x34fc3034d6b87fe) (w 0xb845e18d3d120a 0x17941ab83590656 0x1ac5b949058b82 0x35b669983229a7f))) (q (q (w 0x181a6b7c4bb1999 0xb3c1924d6d9ada 0x25062ec8940864b 0xa126b8c21109f1) (w 0x18e43e04d7382f6 0x2ea60ad8ba88f83 0x342a5eec2af17b9 0x27b44234d0b82ee)) (q (w 0x337e66f8d0e908f 0x253a0b5c2b702d5 0x148c6ab494f8c66 0x28600780a09a1f) (w 0x2a821bac3751a59 0x6041db4aa1868a 0x33560a88cd4876f 0x34da4f0caf513c1)))) (q (q (q (w 0x1c2864d2d8a4a 0x11542788bd11a6f 0xa5c2db86090b7a 0xc84073829d094a) (w 0x251e5ac894697a3 0x2a82050c3d10141 0x170c6104aa18c66 0x20fc5d28c4296b3)) (q (w 0x30861958c40974b 0x210453c4d578f8a 0x140c36d4d758a9a 0x182c2f48d5a9aef) (w 0x35e61918d5b8c0e 0x205a6bdc06701fd 0x19241db4d7d96b2 0x12b46814d7f92a2))) (q (q (w 0x36065ef8d789a07 0x335a283cb5d0a0d 0x2aac4894d83896a 0x2aae2e38d349227) (w 0x282a69ac95d0cd1 0xf64554406580ca 0x17044c285730aea 0xc344124a0b8c4a)) (q (w 0x130c1a4857e861b 0x147c2bc8b088aff 0x109c26b4aa989ba 0x54c68184d6884f) (w 0x1afc39481f49613 0x1b220fac7010dfa 0x160a6c2c3571882 0x2b6e199856515b6))))) (q (q (q (q (w 0x30de26e8c371755 0x29364998a4d03ed 0x5dc3f7856d1509 0x325c6464a8582e6) (w 0x32360f785710fd2 0x4c00b800d0701 0x361e2d98606992f 0x22943078aff12fd)) (q (w 0x1c543b08c5315ea 0x22521bbc3770b3e 0x2bd6439897f88de 0x28a257fc46f1025) (w 0x36260358a298302 0x6044a687190e81 0x181c3ad8b408e83 0x234c07c4d8b8e82))) (q (q (w 0x363648d828891a7 0x2812469c43911a5 0x22ac07c4a058882 0x363e23787fa9157) (w 0x2c5a6c8c46f0f25 0x1b626c9c54d18de 0x3e26cac4930942 0x12945f5489f913e)) (q (w 0x23ae5c988ea97d7 0x131c6cbc45708e9 0x17943b388de9b33 0x366e12b836a8ecf) (w 0x1e02200c401099d 0x101410247e38fc6 0x20c0728134840b 0x52420480b09b3b)))) (q (q (q (w 0x8540d24d9f813a 0x2d126d0c1db1916 0x8bc0fb4b458926 0x369668786069b47) (w 0xdda6d3cc430f89 0x19cc459845b086e 0x288428a4da98cd2 0x36b60188aec9b57)) (q (w 0x36be15c863719f5 0x33a624984a119d1 0xbd434d4db1894a 0xbec34d4db385ca) (w 0xe1c4a24db585d2 0xe420c3c1871706 0x12d45d243eb87d6 0x18a62f285c70c52))) (q (q (w 0x18a24a2c275050d 0x10e463b4ba58936 0x2ffc6b389109b6f 0xd1469e4d6788be) (w 0x28fe06b8a3e9b73 0x36da6ddc46f1065 0x31045ff845b0672 0x25da6dbc2b51166)) (q (w 0x2442026c04d0092 0x20cc293845f1a3a 0x23841528b4b034e 0x3e433488bb1166) (w 0x18a444a497784e6 0x1f1444a46298fce 0x7ec1ac4dbd8656 0x1f3a6dfc2ef0516))))))) (q (q (q (q (q (q (w 0x1a5c34181b70002 0x1f144474001856a 0xa9427e8dbf0002 0xcc4196832b04e6) (w 0x22ec45986d111ba 0x19ac3348671129a 0x6de4bb81c701f2 0x1f12341c4a51ad9)) (q (w 0x22ec46e8d6d8656 0x6dc41b80f90cd2 0x23846b341b792ee 0x1d8430949779166) (w 0xae467d4d678d7e 0x21e45c18db69b83 0x2ffc22f8521007e 0x19a44a688b312ee))) (q (q (w 0x71c27e80f90cd6 0xcac45f4dc384e6 0x23ac5a28d3d1b8b 0x370c47988950b8e) (w 0x6dc1a68daf0fce 0x7f400041b78be6 0xa8c153894304f2 0x19a445d8ad71166)) (q (w 0x18944828d6d01f2 0x19c44bb86d11042 0x36bc40580f90cd2 0x6dc40e88190a4e) (w 0x2722000c4fd038e 0x2d2c6de41b78ce2 0x3e433488bb11ba 0x415f8b591066)))) (q (q (q (w 0x116c21c867a91d7 0xa940d682b5066e 0x171c6a5467b84e6 0xcac33d88f3112a) (w 0x253445d88b311ba 0xd342f9866b0cd2 0x201407c87e7110e 0x36da482c8eb0002)) (q (w 0x147c01f87fd030e 0x22cc4bb8bff08be 0x19ac334894d0e32 0x351a0c3c4fd01f2) (w 0x61c4048d479726 0x1a5a0c3c6370f86 0x5ec0bf88770f9e 0xa1c14487450592))) (q (q (w 0x69c113845f0726 0x22cc5ea88dd054a 0x19ac334894d1176 0x415a81871392) (w 0x61e48288eb04e6 0x2082475c52312ed 0x310419588eb0f8a 0x20743f889c90cd2)) (q (w 0x1e82000c001030e 0x61e2ec85e5122a 0x1f8a482c0010f39 0xa1c3f1c2e105e2) (w 0x61c5a586b7129a 0x1afc5a5418784e6 0x61c6b6c7611a97 0x61e00087890f16))))) (q (q (q (q (w 0x36f635e86ff1891 0x61e4828635030d 0x5e4303844d09ed 0x2d04143828905c2) (w 0x2f543ca84dd0a3e 0x139c26c87d89b87 0x180c54d85410ae2 0x148c0c086371b16)) (q (w 0x1e142918b4116d2 0x1ac438886af0e3a 0x18dc6d787871b86 0x364c3ca4b6984e6) (w 0x24140c38daf1b17 0x11bc3c98b690002 0x448281870f12 0x19845ea8d8a96d3))) (q (q (w 0x36bc3c38b690ec2 0x24143c48273030e 0x129469c41878002 0x13342408da696d3) (w 0x1e1435887111a66 0x1e2c3f182870bca 0x18942f2878904e6 0x11bc3c981870f42)) (q (w 0x18946a38001120a 0x1e1448281870f42 0x3243dd40018002 0x179c5ab8454830f) (w 0x5c1bd47e38b6a 0xe3c1c583d90026 0x5c1bf8454920b 0xf64009800d16ae)))) (q (q (q (w 0xf041c28d2096af 0x101458a4d218786 0x2c5622f89110f9e 0x34e602c839d1159) (w 0x244422d822b1149 0x10fc4fa4b15962a 0x36f26c5c4a50bce 0x369e5a586bf0ec2)) (q (w 0x117a6dec81d1066 0x22cc5ff8db7007e 0x14340b388889b6f 0x181c2da845508ea) (w 0xc6c2528beb125a 0x115c064863b0f76 0x20746de8001017e 0xe440038a229113))) (q (q (w 0x15344e88c51080e 0x288e1298d010aa6 0x178410f875f1595 0x2bc46bc86ff0e66) (w 0x1f0c3d3845f0c96 0x34e420e87f51002 0x3242f9806b0772 0x3f424080c30196)) (q (w 0x13f426684cf18a6 0x36966d28c3c9597 0x2c5645988e11629 0x36f658a866901f9) (w 0x2c2c69681bb1445 0x35e42b885230b86 0x1f8a511c635094a 0x181c5a18599080e)))))) (q (q (q (q (q (w 0x364c253831b04ae 0x35e42b88a23057e 0x170c3d987d7094a 0x11bc291863516b2) (w 0x1f2c51187aa894f 0xc6c6d247e39b5e 0x2b2a585c635094a 0x25dc334870b0fc6)) (q (w 0x18d429184a71b4e 0x40648889017e 0x2c2c51182be894f 0x11bc40987c70fc7) (w 0x427e8d7d017e 0x2bc2511c4a71112 0x13346298667083a 0x25dc69c870b099e))) (q (q (w 0x148c51187a9018e 0x204c40688190be6 0x129c000888908de 0x18a62528628894f) (w 0x1efc3d28ba50f65 0x2224314886e9113 0x18a600080c9094e 0x18a2341c5e50d05)) (q (w 0x1f8c5ac46299b32 0x21cc3f787bf0fc7 0x18a423780c9094e 0x30ea444c001017e) (w 0x2b2e2bc8a238986 0x2a14621868319d1 0x34cc56585230f8a 0x222431285e50192)))) (q (q (q (w 0x18a63148001094e 0x130c444c4a103d5 0x2f8c5518c430976 0x17943e386270f8a) (w 0x124c4444a858b8e 0x18a454288209113 0x10dc22d44a7894e 0x33e2f880ce950b)) (q (w 0x3392565c43908b5 0x199c5774af1829e 0x1e72577cc53099e 0xe7422f4ba5894e) (w 0x69c68e845899cb 0x23844b488a50c2a 0x229619988bb1166 0x30624b4cda70f15))) (q (q (w 0x22961398333114a 0x306619c81a91349 0x1c3a68ec0cd1629 0x3474354870b1462) (w 0x243c6d78d930f2a 0x9cc3c088a50f16 0x13f45ac85230fc6 0x1e4c3c287890be2)) (q (w 0x405f8ba508de 0x310a452c4a70f42 0x26c42408607191e 0xcac3c0878b05e2) (w 0x148c3e287e3129e 0x1e4c31285e50f0a 0x2e9400080bf08de 0x62538789114a))))) (q (q (q (q (w 0x2b2253c47110dd 0x1a7459247e38132 0x17a42aa8d4c914b 0x194a4a7c6070c16) (w 0x2eaa062c0c5019a 0x3146da40cd8a9a 0x28c6139870e818b 0xdb41b782311535)) (q (w 0x1e8415d8836964b 0x323e0d0829a974b 0x171c5c98db91559 0x34d407c4b938fce) (w 0xeda68ec273035e 0xede35d86490e52 0x34b607c89f906e5 0x288247ac09b11e9))) (q (q (w 0x5cc0bb851b081e 0x3244a44d338022 0x5226bec2731a9b 0x15dc05285970812) (w 0x21e26c9cb450c02 0x1f9c11e8d5107ae 0x22cc46d82869b33 0x3e43358669129a)) (q (w 0x153428e8c369b4b 0xe542428d20986f 0x2a1c1e084cb070e 0x1dec6dcc0690846) (w 0x371e0d38da09b87 0x37262528151129d 0x102420380a11929 0x18142cb85ab0b66)))) (q (q (q (w 0xdac19e83410aaa 0x132a050c56f02ae 0x3472345c1d10d16 0x34cc5f14c958192) (w 0x171c2f28d470ada 0x2a1c6cf877a9a3b 0x179c22a8383120a 0x1c3c43c8b710b6a)) (q (w 0x6bc0f886a90db6 0x168c53a41f184e6 0x25d40a44435886a 0x370c04d8d9f0282) (w 0x22cc37087111596 0x1c3c35486af0d62 0x7c44408c3710f2 0x40c08481051b26))) (q (q (w 0x1eec19e826306da 0xc6c18c83091536 0x212c263845705c2 0x5ac4028157110e) (w 0x40e3f382730506 0x7d435d872914c1 0x6bc1b5832b1942 0x1a2a082c39b1b32)) (q (w 0x21e421180690302 0x8f41368d510ef6 0x2d1408288810142 0x40c6e4894f0902) (w 0x1f9c0ab816b100a 0x29342d58cba8143 0xc5449e831f1b0e 0x41622484f88207)))))))))) (q (q (q (q (q (w 0x24f20a0c3470c3d 0x5ae18a8b451a0a 0x2f7c5a2814103ed 0x19345968c2719ae) (w 0xab453e41418fce 0x120408141f182ae 0x2ffc38a81a70996 0x262c07e86690ce6)) (q (w 0x40e20d8429080e 0x1b8438a84391b71 0x1dec337867311aa 0xcf40358b3301fa) (w 0x165c2a6855510f2 0x7d63f388871096 0x5b618c833f02d9 0xf64224c43f0b7d))) (q (q (w 0x16fa0bac17502ee 0x35f43c3468b85a2 0xae4692493d8f4e 0x7dc1bf868a92eb) (w 0xf6400b800d0026 0x1f1430f84bb09be 0x17045fa85e51786 0xf442618a0a8d17)) (q (w 0x181c3458c4302ea 0x19342f28c1d0ece 0x1aa2345c5c117ea 0x15cc61d45038a06) (w 0x288a505cce71566 0x35f461f4a238ae6 0x33a450582f108e6 0x1a2c2498a23094a)))) (q (q (q (w 0x2e41404a0b8c9a 0x310a05cc5bf08aa 0x36da1a4c5e50692 0x31045c18227117a) (w 0x19a44a688bb17fe 0xba446980f90cd6 0x1e1c49e80c905f6 0x202440087a70ffa)) (q (w 0x2622469c2b504e6 0xcdc34b8acd00ba 0x2fdc55b8c1903fe 0xedc15089a5039a) (w 0x9cc0d78ca907ae 0x2bea02ec181056a 0x164c3ec871d0a82 0xd7c14285710d5e))) (q (q (w 0x148c5ac82e11536 0x13643a4870c839b 0x15bc21187d90996 0x124c5998c3f0ec6) (w 0x1554303833d0902 0x1e142a08d0f0aa6 0x2ebc61f43d78a46 0x181424984a10b66)) (q (w 0x148c0e683d70c16 0x1e540c0805d0f2e 0xd343c287990f42 0xedc3da405d84e6) (w 0x9cc0d78c95054a 0xf5e0648d88876f 0x345a265c8750f6e 0x2c7c3ec89db09b2))))) (q (q (q (q (w 0xcf46748b330ade 0x150468785550c0e 0x1d263d285230be6 0x182c3028d5519d1) (w 0xf5c3d281cd0e92 0x31020e6c5230302 0x253445d88b30cf6 0x19ee07c866b0cd2)) (q (w 0x21ec43b87b50192 0x1741db84cb039a 0x1f7a02ec27311a6 0x15043e187db0542) (w 0x54418d8c3d129e 0x17602e84a51616 0x6de14581b70d61 0x166c2c9840b0019))) (q (q (w 0x29e418c835f033a 0x113427984fb0b66 0x30e45d984930942 0x73658b854d0a52) (w 0x1760e6847300b9 0x9cc1508a670e1d 0x2a4439189d2839b 0x1c8e6a780fe876f)) (q (w 0x18123a4c2f10192 0x36840ed8c8b1a82 0x1f6e2528bec8f4b 0x15343f2844d09e5) (w 0xf4e5ff83d290ef 0x3e4676832d10bd 0x1afc339866111ba 0x117c456870100c2)))) (q (q (q (w 0xf0242fc39b04e6 0xbc46a646f78dee 0x179c48248d384e6 0x2dc249ecb7119ea) (w 0x15bc22689050bce 0x29862a68bb91762 0x272c15285a30a0d 0x272e033877e8a0f)) (q (w 0x19343458a23158d 0x113c0038c8e8d17 0x8c44998a4d145a 0x1e84239868a94cf) (w 0x112436c468b88e6 0x157c15183ff04e2 0x1afc50f87390656 0x1c042b082291562))) (q (q (w 0x117c5df88ab189a 0xe6c15a85e51a72 0x1ff426d84fd09be 0x34f4117893a8893) (w 0x14a453c8d951266 0x1e9c22484e1183a 0x17042f288b90f86 0x8be34589470c9a)) (q (w 0x288446f8d3708a9 0x30c405f840f1b2a 0x16e43348a6701f2 0x1e0c3e28d570b76) (w 0x115c3ff87d50a46 0x449965a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398584407),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,515044718053547161499015979150),(30,1540401502701559815),(35,6494006103054195196039),(38,76775054650753708889211015),(42,153933305749511),(43,153934379556871),(46,42540448223629558089136891046180610101),(50,2398355979150169415697),(64,15385147562957692182545),(80,5192925808548493146674847554396213),(92,619044376919515665840421159092),(93,628949711360424914528448520347),(94,968371786755506323),(98,262463237855265752723526688774),(102,139103724937380),(103,1033125766064871882756),(104,8412530502476195242009),(109,55617266207344130883035289),(120,136353871487108),(129,23386847556017698130360070280090469344148720001049),(130,584376917884796147473245946020),(135,18790686727),(143,59243416400319521383055493),(145,11806335077677747380245),(146,68916557090809215412502669),(149,4624854909797813294788254985568404),(152,7564052382712339865754),(158,66497967581805463070761108),(160,1153061709319962805),(180,314468809833471633322033012780),(181,9445872512798283014325),(182,9408979023550479835298),(183,2515281262251981717995589676318748),(186,1126035160598937763),(195,1116978473051824149),(196,10773132750418941878293),(197,51177306242105847302383458256748167174),(206,810742502202318980),(207,1026919682631073957),(208,1026915284316102788),(209,1026919682362613892),(210,1026919682631049348),(219,2213848002167801323540),(224,1121523314164293729),(225,126455112851590),(226,126455515504774),(230,762648444787428043440544718889),(234,176478126571600),(242,767560909431251639897747243052),(245,981897982156111924),(248,9445872482560035274905),(250,23386847579161717552751017835427334830234498474009),(251,102266259734690),(256,1603336999258267693),(257,11363685274753373192237),(258,2251609936497299083896645445173292),(259,126034501461787381667758092),(263,1153052362061512877),(268,8744747577974843482260),(279,5192928284428608556888597526798423),(282,1153051262549614759),(301,77378373745326615426252957),(304,869296994543485073),(305,106115355779234),(311,572013783363887145),(320,102266662445202),(326,6789217068525882196125),(336,486445391383273513),(340,3210102802481974493222),(344,101715093651496),(346,67),(357,170428396429350),(358,126941712344346214680379418),(362,572025878327337020),(365,105015844151461),(366,1108009767241474203),(374,1711436584052023325),(385,4685936901220724842504),(390,9335079424828760301736),(399,1153060607593193645),(401,1139514621251829917),(402,7084410015749225414812),(404,1135011022027219100),(413,68916889231285583149793437),(414,106115691282594),(415,1148524020670759074),(420,9445881522747256332450),(426,3579028674008131797040),(440,80273342496835),(441,169328817643540),(442,262474421489161483201370275844),(443,130568674450795167440592961),(444,58337607600936672474448025),(445,887298196832829572),(446,126458200121478),(447,950348591616016516),(448,124804368744580),(452,1459221259950268420),(456,125358017388676),(470,569517103203430547493825347719),(471,226507784724509),(472,126457663250566),(473,1135037413527748780),(474,188024743452742),(475,31133566489221897969254408),(482,15053020595190753755202),(484,923326993851793540),(486,35738289143861),(487,932334193106534532),(489,47831306149908),(490,986377388634980484),(491,3726481021160122458137),(492,119860593524899),(498,59152694578462176571797440854736879652),(500,828761849185247365),(501,125358352932996),(503,1153052362061488304),(504,1153060606586691772),(512,115465403821325875768123471),(528,810733703222796349),(531,77379554490089513927573649),(534,1117016417277452433),(538,13135072653769861390372),(541,1837518131762454546),(545,139102919516317),(546,118209647976595),(548,23386869886714391515905608366683317330575742009369),(566,15089914069593136472110),(571,1585320401255948368),(582,1153060608666992797),(587,108210667235642776568184879),(591,9445746397714998100125),(595,16644251744),(613,569521332598836507616341205017),(623,15436906723),(625,1603350193599430733),(629,13134568224769045602309),(641,1391672764910026839),(643,463918595072999462),(645,3579082725450198794288),(646,130307430326404),(647,66497856833787026402869381),(650,1071984270166769830),(652,140204444524728),(668,436899745752383536),(669,210565000257598),(670,69827377684545),(671,25703538775),(676,32947139744644019507281964),(677,1639378441399271468),(686,8449626711987856973988),(687,1648386740299874350),(692,1648378493358686254),(693,77380034150470326601253037),(702,4848067889464883355353859535077400),(703,1148555360443424943),(704,1144045712428351662),(705,1396172513696170031),(724,1927607717301207090),(760,548888),(779,66498484090639526938181777),(783,140754602811582),(784,125355601207437),(788,76473081297118850762317849),(803,1751936540138848260),(804,3481897),(805,1769950938648330244),(806,140754603188429),(807,9335097462319832473769),(808,1751958533056086060),(809,1823994134176776196),(810,1842008532686258180),(811,99516138307731),(812,15385147558008749203476),(813,23624032353),(814,56630687875110),(815,3449175),(816,3547445),(817,136902083264576),(818,1612345298024652847),(819,193520556793885),(822,3449113),(824,3514649),(825,3547417),(827,194072326029374),(828,53332488298521),(829,38387305874350410112901140),(831,3350821),(833,9445881522747994292381),(836,140204444541112),(837,1153060609538899992),(838,19931537416),(840,3547433),(841,1769972931565568044),(842,63473212927219888730776961222961381420),(843,1783483730447679532),(844,14499618272979467206722),(845,1819512527466643500),(846,1842030525603495980),(847,12876304794493026664514),(851,3350833),(853,47833453764633),(854,3449141),(857,2150190453584585897409895756611588),(858,2548009),(860,572024229797994543),(863,3547447),(864,14942340130748496445506),(865,88514981232656),(866,208915598762076),(867,80273342496875),(873,3547457),(874,3252549),(876,981897982156013608),(879,3449161),(880,3481929),(881,3514697),(883,1878068121400131634),(884,1026900988382969956),(885,14610298737421724516418),(886,864771401797632064),(887,1134987379439861884),(888,1143994578694602878),(889,963850593599782998),(890,1035908187637710950),(891,43985162936328),(893,53331683213320),(895,3514711),(897,572017630178164784),(898,262463237744553761983627837444),(900,684627416702812184),(903,11363649245956354228265),(904,3514721),(905,1008886589873487968),(908,3416421),(909,3121509),(910,3481957),(913,2213847999418284015624),(915,197370861011054),(916,3481959),(919,8117553768722064375948),(922,1783494729120989230),(923,1819512527936544812),(926,846777897163571353),(927,657604719426961424),(928,1032519373351505834276999733268),(929,936844940499099788),(930,1121523316177813670),(931,136354073264332),(932,2398315440155648008200),(934,7674624745369370738828),(935,11843102451839715647496),(936,1607853794636169276),(939,3137857),(940,9076870067985174544455),(947,1153061709319733421),(950,68010194790009567702106260),(951,77078282130749907755303060),(956,3726512548007251353608),(961,140204444541154),(966,9408979014204631015586),(967,828761848245551251),(973,2398346971950914764808),(977,77380624464302782478155950),(978,348491185633584558558015193350392169963686),(982,1153060608197230779),(983,1139547607808778304),(992,1139538264174731440),(994,140204712976574),(996,140200686092433),(998,1035926876180766772),(999,1788117074393448452),(1000,193520556802065),(1002,1148554809681100897),(1004,9187550532977523703905),(1005,1153060609606557853),(1006,9224493560170953719986),(1008,77380661164109754017374368),(1009,7674566190327542120583),(1010,1139547610292125880),(1012,1040432680737775752),(1014,1108012515215138985),(1019,436899746759098376),(1025,126457663250575),(1031,170431214927879),(1037,1860056472005304382),(1042,8412562077158187901096),(1048,572025879535607895),(1053,436899746759081992),(1055,9445881522749001416894),(1056,71335183677961894706487477),(1057,633901773084911518939671339176),(1058,9445804952206936891567),(1059,9408654724793481052317),(1060,1040457421158785193),(1062,136349240836228),(1063,18790686737),(1064,76473265944715673285705885),(1066,572025878663102526),(1071,2150190464163756829286563070722073),(1078,572024229798273089),(1083,9335174025162966974648),(1087,810742502202318997),(1092,1139532215585505332),(1094,69826371051585),(1096,28789907476),(1100,188023401275474),(1101,1540287703248683087),(1102,27649646684),(1103,23689633812),(1104,1540401502702059558),(1105,210015244755006),(1106,33551602663459632861003820),(1107,53332153073734),(1108,27716673606),(1109,47833453633556),(1110,47833453633544),(1111,108313439240333),(1112,7121289988699581522068),(1113,3383639),(1114,22951944259),(1115,56630687875113),(1116,6912925737),(1117,3383607),(1118,51509735027119074660946957828498800644),(1119,34088417435668),(1120,3416445),(1121,4612172460519632535612),(1122,13209454080476299665487),(1123,563017030879158364),(1124,563017030409396301),(1125,7564052382712138514580),(1126,69823350931494),(1127,9408956492909435797708),(1128,9335178524913699397813),(1129,35737684910105),(1130,47834258939921),(1131,23690469438),(1132,23019380798),(1133,22951944243),(1134,20804255797),(1136,3383679),(1137,11363464594523139842073),(1138,11363568183911840456729),(1139,101715093749800),(1140,1153060609405583580),(1141,1860123550804861015),(1142,136350247157824),(1143,209461327659056),(1144,1148557009912299708),(1145,141295700901952),(1146,9408695258289840373905),(1147,274854729019115366590001463342),(1148,5608377720134768689176),(1149,53332488675410),(1150,3137889),(1151,25703489616),(1152,9445881510652762488994),(1153,9445881521099733917889),(1154,125908712800453),(1155,1400652473018236948),(1156,436899747228958790),(1157,2892097),(1158,2398355985748044693540),(1159,101709120864280),(1160,1720563082667606103),(1161,9445881522749269713084),(1162,210015244730433),(1163,9445854497302006636713),(1164,140204712927420),(1165,20736843796),(1166,1143993478645817425),(1167,84122639171612),(1168,1112492474403037332),(1169,9445602257235134111805),(1170,9335065917328211648672),(1171,227053312294950),(1172,136905774579798),(1173,136349710721076),(1174,1153060608197492924),(1175,1153060608666992819),(1176,170978420703280),(1177,1139514621721690274),(1178,262470492037476332793191841836),(1179,103366442524819),(1180,896315842521899142),(1182,9445872502353862181033),(1183,9445881489759491457177),(1184,1153060607592718397),(1185,292768064666279956),(1186,1387141674538803220),(1187,140754468380829),(1188,270245118056013844),(1189,20804255763),(1190,3416373),(1191,77380587498735597725696160),(1192,3383655),(1193,210019539738715),(1194,210015244476478),(1195,9445872507302470000848),(1196,9335052421375286984858),(1197,1720563082667417662),(1198,27716370470),(1199,3121461),(1200,37783433305389451108917273),(1201,1391681012522254396),(1202,14020097521897922011165),(1203,292766964349345800),(1204,7084234341272655405080),(1205,226503757905980),(1206,571992890830897190),(1207,4612235510912603635741),(1208,9445881521099197178046),(1209,2629929),(1210,9445854497301805408425),(1211,1860114204956024919),(1212,9076816018191502762162),(1213,37783433305389451108974621),(1214,227054990278726),(1215,17047494782),(1216,53331683229704),(1217,9445602261634255175837),(1218,9445881522749001547998),(1219,3984951637365066612804),(1220,1787965337157812228),(1221,83572547723273),(1222,20804427838),(1223,3449129),(1224,115461875466333),(1225,1585447395251560456),(1226,3579028664660873478152),(1227,1261037034399662085),(1228,563017030140919868),(1229,4612235510914415722556),(1230,169328817643556),(1231,14021128846212858257453),(1232,175930383802416),(1233,9335097462319832735908),(1234,170428463489062),(1235,9408852908469007302810),(1236,572024229395660862),(1237,2810167),(1238,10920927384338698674214),(1239,194068164886588),(1240,436899745752399932),(1241,1477234008789229576),(1242,2398355985748044693524),(1243,9445602263833815302289),(1244,23019135068),(1245,562985691710398502),(1246,9445602263833211363488),(1247,77380550686333686760734924),(1248,616568497283720817802066059390),(1249,1148555905367113890),(1250,101716705206406),(1251,4612235516959917588540),(1252,153934379556884),(1253,1143993478645227529),(1254,47833453862950),(1255,436899747497435206),(1256,9335174028461703037104),(1257,10920927384338228887560),(1258,77380550686333686760472748),(1259,2951794330158475034632),(1260,188023401275411),(1261,153934379556881),(1262,9076816018191838306482),(1263,1477219165248233497),(1264,115457101795687043277791276),(1265,563003285842878534),(1266,1040433780048076967),(1267,8117414171977224265868),(1268,114861087508179586625601596),(1269,869298644079460514),(1270,851279847053607069),(1271,4612172457769041362992),(1272,436899746759098436),(1273,141303955308668),(1274,9224371956933029675165),(1275,1148538865957093533),(1276,2531609),(1277,881501563282706316697627066372),(1278,1612349146651205719),(1279,7674638254518985392264),(1280,9408708773487171616928),(1281,828761849185280148),(1282,801727055402270867),(1283,360326454774497288),(1284,27717001281),(1285,9445881522749202497589),(1286,92368640614409),(1287,154487894016080),(1288,3579082725447514095624),(1289,34087410802696),(1290,1148553160883421371),(1291,1148553160883396798),(1292,8117553784115428565140),(1293,21542150164),(1294,292768063860973588),(1295,9445881522749001547966),(1296,117661570228358),(1297,140204713124047),(1298,20804182054),(1299,1265540635704983572),(1300,30527332525343722908581896),(1301,153933305774085),(1302,95668787273862),(1303,109413085282471),(1304,1387164214594281513),(1305,8117414155483744444556),(1306,139654687866966),(1307,1044961022799282309),(1308,18790817817),(1309,27649187865),(1310,117661570228391),(1311,990895282853224595),(1312,62870636653085369849487502),(1313,193520556802125),(1314,1441187618913329169),(1315,138555176222816),(1316,292766964349345812),(1317,1441220604597764125),(1318,77380587498728999716487330),(1319,163279154610184),(1320,1333091880732508185),(1321,1860047126156468294),(1322,633883637795502616463772221585),(1323,633902376256405123706014400657),(1324,153941627314184),(1325,936844940499099784),(1326,869298643609600157),(1327,9445602261634590720145),(1328,9445872513349716844641),(1329,9408978994413287415970),(1330,828761849185206425),(1332,9445602263833815302304),(1333,9408947493957323702462),(1334,23689764889),(1335,9076843046387409543207),(1336,619028357324096065915231420573),(1337,1153060608667295932),(1339,8117414171977224265876),(1340,1153060609606852796),(1341,9076843046387410083975),(1343,9445881518900173889726),(1344,1022420481855627428),(1345,1022418282630906004),(1346,22951977047),(1348,9298023808193663434908),(1349,9408947485158948569250),(1350,1765480330611507246),(1351,66497856797758229383905413),(1352,1612345298226176038),(1353,8781650092566125265041),(1354,9408947491206262562978),(1355,77379554359465331444252834),(1356,101167217795225),(1357,1139516821281816738),(1358,9076870068535266418886),(1359,1720444885033402430),(1360,9408947485158948487325),(1361,1153061709118619823),(1362,9445602261634590810272),(1363,77380587570812985120686244),(1364,1148554809681158351),(1365,9445881522747994783951),(1366,9445881522749135503548),(1367,136354408882380),(1368,14942159953224739758086),(1370,1720545490481061935),(1371,170427658084359),(1372,1144034165945630846),(1373,1148524020469465248),(1374,76170591772475986719899784),(1375,208924121587772),(1376,1711436584052031547),(1377,9408965508355497582782),(1378,1720444884831576111),(1380,614076294861681134167680811156),(1381,22951944211),(1383,1148557009711120606),(1384,1139542110049312935),(1385,17614096554156082120614521895129235460),(1386,11252991316006586122306),(1387,20804149295),(1388,1396143375564267558),(1389,572013781887369263),(1390,114859759342597481028878381),(1391,14020088501504192159789),(1392,1711436584052072507),(1393,1148555359436914878),(1394,7674638256168252850309),(1395,1387177408666705956),(1396,9445881511203122577584),(1397,1603340847884836932),(1398,138003474841748),(1399,14611406631727425667101),(1400,76472675441733133644497041),(1401,77380587498732848476881044),(1402,17046683744),(1403,43985028718600),(1404,120960709066900),(1406,51177813401382350662789591059287801872),(1407,136901278040116),(1408,1720444884832018511),(1409,1441221708136063035),(1410,1477234009393643528),(1411,108312969494662),(1412,77380403053827703516528797),(1414,9297974246605583335548),(1415,1771072098453726330888),(1416,14094897809208564785231),(1417,210019539738746),(1418,15237582618117697716228),(1419,9335174023513095176360),(1420,1477236207812411397),(1421,932341890627543180),(1422,127008023109777),(1424,140204712886460),(1425,14020088513049668362285),(1426,633901771793477297595206615200),(1427,53331682861064),(1428,14020088513050138124341),(1429,14905446628855839596585),(1430,140204712566957),(1431,981902380337037398),(1432,176480140083262),(1433,1153027620231151761),(1434,2398355979150169522201),(1435,1116978477883990077),(1436,210560839303228),(1437,572024227247931452),(1438,3800484180132679155720),(1439,8117535719683770228744),(1440,115461677160245954446614625),(1441,5192923330552204266951964253192354),(1442,139104865722574),(1443,10920927390935567114248),(1444,1333122117302255624),(1445,170432825663541),(1446,1747456585514975276),(1447,631425590922509368908993396908),(1448,1265534037829910536),(1449,23623114769),(1450,572025878663102524),(1451,8412706209390170570900),(1452,139104932913336),(1453,633902378211985201893505482950),(1454,2941239),(1455,9445881518899099697314),(1456,1338760365869130634451910846971913),(1457,1139548160517742812),(1458,2150098843603384418182525842767876),(1459,216195324652494856),(1460,9445872513895646904477),(1461,77078245480477032680317118),(1462,193522435891229),(1463,103366442524835),(1464,1153060609606852828),(1465,436893145997934600),(1466,9445881518900173586555),(1467,1148544911525945506),(1468,35738289143858),(1469,67624327692348),(1470,609138741206458775317888958598),(1471,8523358256),(1472,1589797059492626440),(1473,11363649242107861958661),(1474,572024230268117084),(1475,210015244755054),(1476,9445777926760882086064),(1477,53331682992153),(1478,22952239191),(1479,1603411766250586180),(1480,9445881521099733713071),(1481,9445881522749135708353),(1482,7010550965915685666961),(1483,1121523316176773159),(1484,563003285909987388),(1485,1148524020201029785),(1486,62870636653085369849487496),(1487,120960977502356),(1488,1044961022799421613),(1489,1153058409375654072),(1490,9372067487464949284888),(1491,140754200355000),(1492,140202833838225),(1493,129757876101284),(1494,1153058410315161784),(1496,1121526065091354820),(1497,1139547611433050296),(1498,22952075351),(1499,140204712665245),(1500,1121527164602982497),(1501,1153058409308528824),(1502,846783026726225685025485504516),(1503,495452590436966470),(1504,1139547611432681641),(1505,1148557009912316094),(1506,226504764604424),(1507,262474118076930293647676858374),(1508,53332488708183),(1509,68725987041367),(1510,14020966716625669070893),(1511,9224480049372071608498),(1512,139100570427549),(1513,2695489),(1514,11363649242107862130708),(1515,23019380801),(1516,572017632325795902),(1517,1121532109519233172),(1518,9335174025162362724533),(1519,140754602934447),(1520,56630687506440),(1521,1153061709118496990),(1522,9445881514501254799550),(1523,1153061707440578750),(1524,70126147164355531113824388),(1525,1153060608667033757),(1527,1153061708313141438),(1528,1139548160517439645),(1529,463926292795244582),(1530,140204713099439),(1532,4685936913317299232809),(1533,9187347846801680384148),(1534,8707908164912011411631),(1535,27716673574),(1536,9445804950007712161961),(1537,1441187619047546897),(1538,210015244755009),(1539,887310293809905828),(1540,62871706577752443885592712),(1541,9076838537839242788999),(1542,1139538264443338916),(1543,71637304344289428509073540),(1544,7563957791726800871560),(1545,9445854497302006735029),(1546,8117436690524915581076),(1547,9445795942808591663279),(1548,1396185707030372393),(1549,1139536614907412668),(1550,140204712960220),(1551,1139547611433074872),(1552,27717525591),(1553,1044961022799282325),(1554,1441220604597878837),(1555,140204377366732),(1556,9408654726442077364369),(1557,1148555359436914863),(1558,15033639008),(1559,9408911461862038323398),(1560,1148545463832068262),(1561,1153051262549622865),(1562,887308094182588581),(1564,9335174033409303806120),(1565,1148557009912447198),(1567,981897982155882520),(1568,27716673598),(1569,77380587633858430155210914),(1570,14020088513049064284205),(1571,15385147558008279416877),(1572,1720563082667417665),(1573,226505905635408),(1574,56631627538470),(1575,563017030140698653),(1576,124809335308436),(1577,23623114829),(1578,2150175605558518084890695901233196),(1579,1603411766250586148),(1580,950360688592978068),(1581,136900472651816),(1582,28790415430),(1583,74357498236005668575559814),(1584,9335097462319832539309),(1585,20871192601),(1586,27490542469145),(1587,16643702808),(1588,1148554810687815864),(1589,140204444156073),(1590,631423777755100336306609701014),(1591,1121526065091354845),(1592,16710811672),(1593,704536),(1594,123323420585954960200024130),(1595,252559716987521837668862312452),(1596,56630687735846),(1597,8412679160296561352741),(1598,1134986279256858705),(1599,136905774579814),(1600,1008926177124515936),(1601,262470492037476332790507159556),(1602,14906410421716555104297),(1603,77378373754336014173970577),(1604,93094113860532469279948820),(1605,8560118009301034123397),(1606,574474001590633498625774551209),(1608,990907379897245829),(1609,9076870067985173766183),(1611,124809201172684),(1612,140203236565158),(1613,10920927384338698674184),(1614,9076870068535266394247),(1615,14905541226988472623148),(1616,1396172513494868009),(1617,1612356293946564646),(1618,227056064061481),(1619,130868618329269356206637097),(1621,71335183677961894102401192),(1622,15385134050510213890067),(1623,1062975421308764293),(1624,1711436585125814331),(1625,69824827408449),(1626,1333091880732368901),(1627,1540401502702059582),(1628,123315119627687931564097602),(1630,7305658333200229924999),(1631,140203236565190),(1632,1711436585126035507),(1633,9408870922864898834484),(1634,7121289988698641997972),(1635,1139548710005153988),(1636,129757876101316),(1637,1135026966690889852),(1638,1035947774888738918),(1639,9408708777335999340706),(1640,106113677393948),(1641,125907236135081),(1642,4462608014484834348473258184253588),(1643,9408979010358152175778),(1644,140200551743650),(1645,114859316620739711664037924),(1646,14905446628856040955950),(1647,6789217066326523355284),(1648,6494042131851214160008),(1649,102266461036706),(1650,22951944199),(1651,1148540514217754688),(1653,1148541065248735328),(1654,11363649248705133297709),(1655,10847144917140509089798),(1656,9445746397716005118112),(1657,9335065933273747808416),(1659,77378373754336014845100192),(1660,9187307307257403064453),(1661,1153058409308160169),(1662,136349105725449),(1663,136349710737540),(1664,9076843046387410395302),(1665,136354543165644),(1667,1116984526607818884),(1668,1139548160047980764),(1669,139103590228131),(1670,9408979025202364457129),(1672,9482747976646218530880),(1673,14093884496541143916583),(1674,9150657044827889516646),(1676,1148554259522642124),(1677,609136625549358421578226147490),(1678,9445881522747994718401),(1679,495452590436966479),(1680,446468079719961639672241948649216935002116),(1681,3579082725450198777904),(1682,9445854497301805334697),(1683,633883637574105654933947916441),(1684,1153049059767722065),(1685,1044936280432255139),(1686,32988905807892),(1687,7674777876553801015432),(1688,262463238002884740209226858500),(1690,18858000422),(1692,5838675975),(1693,136904834859108),(1694,9445881522749001294014),(1695,436893147071717396),(1697,633901773896446660992952565922),(1698,1139547607807819828),(1700,837764099563708551),(1701,238052790771765),(1704,77380587539267994372153506),(1705,9445872504002324308144),(1708,1076487319165960318),(1709,9445872497403912110242),(1710,1148522920018280610),(1711,9445872507302469673133),(1712,227062506512466),(1713,614084758006532751171349880980),(1714,71335183677961894102442152),(1715,170982581944382),(1716,2150098845719558045365482201071620),(1717,512560070679870683213390626860),(1718,210565000077365),(1719,9408875428115539132518),(1720,8707894651363545030829),(1721,11363464594523139973161),(1722,633901773896622323921227030709),(1723,1481744757457436759),(1724,9445872497402972487837),(1725,153933305774097),(1726,32988905840665),(1727,15681592505930850148393),(1728,77380661434346625333215389),(1729,9408979012007419617442),(1730,47833118392368),(1731,1153060608063275196),(1732,3726481021160122425364),(1733,139103120875677),(1734,238718270457454612),(1735,136900472733736),(1736,136899398991896),(1738,1139532215585407016),(1739,136354475475031),(1741,9445602264933595472032),(1742,8117414157133615865989),(1745,860289795288826018),(1746,391846156487041044),(1747,69824827367477),(1748,10367642182659047350337),(1749,71939646596769812619509894),(1750,1130524462682316933),(1751,1139547610426122409),(1752,139103053660188),(1753,14905446628856040898589),(1754,14905446626656480772125),(1755,15237582618117697503236),(1757,15101067328),(1758,38387158300404966188187652),(1759,11807303351597028188180),(1760,1153058409308233897),(1762,105006917427220),(1763,586853704731351957705168592935),(1764,9445872482560505036957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f0c3e28d3d1add 0x3f43348c210b82 0x1126326844900d6 0xa442dcc44d09f5) (w 0x30742a6852914f2 0x1e0c3ef47398bca 0x112622487df82ee 0x112239cc7390a31)) (q (w 0x8be39c868b045e 0x113c5fd85b71a85 0x2dbc186884304c6 0x21da186c315055e) (w 0x237e5d987398b5a 0x1ebc157830d0a52 0x13e443f8454861b 0x12ae2558be28f5f))) (q (q (w 0x22c243fc1af1521 0x130c5ef48b181c2 0xd34476894e9277 0x3104334494f8fce) (w 0xccc0358a6781fa 0x60c1c384e894eb 0x13a654d8d5a870f 0x187a53ec31b1b91)) (q (w 0x12846404a87868a 0x305c0fb4ab38926 0x16cc2f4864f19c6 0x1c12327c52b0a9a) (w 0x10dc641470584f2 0x2d605a80ea958f 0x2722483c90711b9 0x5a41514a27944e)))) (q (q (q (w 0x2bee0c08748959b 0x24b458b85b31081 0x14a42a68b710fca 0x2c2e06480fe9083) (w 0xdfa58fc4730f15 0xe4c65b4baf87b2 0x19a428a88bb1166 0x2f0e50980fd034e)) (q (w 0x1e925f6c31f1499 0xae41348bc10b56 0x9ac0f047a58a5e 0x305e12b8a9a97ef) (w 0x308630f893b1ab9 0x36ca61bc4c31add 0xc7c5268c85043e 0x107424084850d82))) (q (q (w 0xc7e26784cd18a6 0x1342526cdb31909 0xd5a61ec41f0912 0x320e1988c81847e) (w 0xc7c3df4a4d949a 0x3202647c88f0fde 0x85c0144c81866a 0xa4c22a4029815e)) (q (w 0x9640fb4217954e 0x325656580ce954f 0x11525b7cb6f0f8d 0x49409a4ca981c2) (w 0x1a7c24741258676 0x32ee02f89968d3f 0x100647088b30801 0xd625fec25917f9))))) (q (q (q (q (w 0x15a2674c2f50486 0x1b5a2b4c60f0456 0x36d414346478c8e 0x33d620f83c48daf) (w 0x21f2011c023019d 0x2a32067c53513fa 0x27f454886990452 0x8f42cd40cf819e)) (q (w 0xeec01083888453 0x30c32a40218782 0xee422f46998196 0x189c6c04a8d899e) (w 0x343e54680fc9a0b 0x343a32dc65b0b31 0x25dc46b88d90cd2 0xe6c4ef4d0f8666))) (q (q (w 0x345e3298db293bf 0x36ca3d7cd710f5d 0x10fc4fb4d339562 0x1cdc407865293ef) (w 0x34de0748708901f 0x117a58cc0611631 0x357c1924d418746 0x2ac451543258ae6)) (q (w 0x1a1634086850c96 0x28ae2888a3d0a25 0x7ce0f981ef17d9 0x28f60ee829103c1) (w 0x2072657c19b195d 0x11cc43c88810542 0x350e23988048543 0x351e31a863b1065)))) (q (q (q (w 0x312150c2a11a85 0x26b45ea870f0446 0x1a44330805b1942 0x1cb41db87bb0d7e) (w 0x21fc0d7827317d6 0x2014440881d1066 0x3d42f8847310f2 0x351c15085330a82)) (q (w 0x2f54062870e8543 0x19842f281cc818b 0x21fc137872d112a 0x21e44028881103a) (w 0xede1508473039b 0x220413786271129 0x369c4424d43900a 0xedc31a8d429a9b))) (q (q (w 0x32445542a18542 0x1fcc5db87a7076f 0x1e1c3f9839b00ba 0xa843fd88050ffe) (w 0x2edc2654d4f9a8e 0x9cc45c882d0f2e 0x21a402e882c8997 0x353c26588b91102)) (q (w 0x1fc202ecd470542 0x174265c8171172 0x7341a68a0a80bb 0x2b6c42f41cd80ba) (w 0x20043fe87871012 0x217e13982b50ffe 0x3534505c1af18f1 0x1740e6885f90be)))))) (q (q (q (q (q (w 0x189442f41cd8542 0xa8402e81cd1a86 0x1944350405d8996 0x11bc3ce41cd8496) (w 0x2012350c4710543 0x17445c885f88de 0x2b6c237888095b7 0x11cc3c3405d80ba)) (q (w 0x7c25dbc80515b7 0x2fe444a41f18fce 0xe6c45b880497f3 0x350e117880898f3) (w 0xc341cd87fb1966 0xe6c02e8c79116e 0x189c5fc8804916f 0x22dc6a3839b0c6a))) (q (q (w 0x2f5c4708c48916f 0x112407e88850cd2 0x112644084730f2e 0xc325fcc41d0d29) (w 0x1e5c03588690892 0x1743ff888108e6 0x22dc4408635116e 0x8be306822e80bb)) (q (w 0x11264368bd71719 0x2202197c32f1269 0x22e444048b798f2 0x17423788b6971b) (w 0x22de034899480bb 0x20740008b930141 0x2f8c3268c268143 0x369c40e49958bca)))) (q (q (q (w 0x2844198995112a 0x8f458740a180ba 0x36f40fa8183018e 0x7c43ce806b0206) (w 0x34740b588950ade 0x212c27e8457062a 0x1eec40288790fce 0x250448a40c7928e)) (q (w 0x1c2c36988e106a6 0x2d1a081c3330e2a 0x263c22c86950772 0xddc20e88b311c2) (w 0x314c36486cd0da6 0x40c18f8667099e 0x1332081cbed043e 0xccc081848111ae))) (q (q (w 0x1f9c443884b0207 0x3f20b5c9470f76 0x5ac44a41f19b52 0x13f406388330282) (w 0x174050880510f2 0x10d422d40a190de 0x92421188b6818f 0x27842f0869482d7)) (q (w 0x5e40838ac883eb 0x4940a7877b02d6 0x12940738bd10642 0x32040fa416b900a) (w 0xe540fac6d311c2 0x260438a870b070a 0x1c2a18fc4cf0df6 0xd4a0fac71503ea))))) (q (q (q (q (w 0x1b221bbcc811b66 0x327c1bb8435962a 0x107c0fa86670d82 0x60c0be831f083a) (w 0x212c4438879100a 0x199c11f8bf88307 0x7445a38c3d099e 0x1b44470898f0e22)) (q (w 0xdda11fc6c90d9a 0x7d433386c1193e 0x33a418f841d083e 0x221c4258183047e) (w 0x22520c1c80510f2 0x2f5c56541f58666 0x7d421a83770ca6 0x13f40c1806300b6))) (q (q (w 0x225440288871096 0x207402e816b0f76 0x189c6a388951b4e 0x16e43780a10c76) (w 0x1e143cc81030f01 0x7c2031c6350f2a 0xad427e806300d6 0x343c5db40638002)) (q (w 0x11cc000894700c6 0x18e31a805d0a46 0x15bc2b88ab317d9 0x1e4c03583331786) (w 0x403187d70ff6 0x18d402e852308e6 0xcac5e1406380b6 0x1e4c2b687c500d6)))) (q (q (q (w 0x28629187fb15ea 0x19cc3688715191d 0x350c03580fd0ce2 0x18c050822f0d16) (w 0x11cc0008947056a 0x18e02e805b0c6a 0x2022050c4730001 0xc3405041038666)) (q (w 0x17402d80630c6a 0x2012031c46f00b7 0x22543ce883314ea 0x17423880010282) (w 0x253a0a0c05b00c6 0x11c40008141062a 0x16c24d84c700ba 0x17602d863900c6))) (q (q (w 0x5062f183370c25 0x20ba0b2c16509ad 0x2a720b5c8191652 0x18d453041838ade) (w 0x122c17f899883e3 0x8be0d48b6483eb 0x9cc06180cb054a 0x144c5178510847f)) (q (w 0x2a5c1828262861b 0xd2a18fcaa514d2 0xc64305434b846e 0x11bc43043778aaa) (w 0x165a22cc467086b 0x29b461e44118822 0x1a2e24a89f68bc7 0x30ba34ac2ff1af9))))))) (q (q (q (q (q (q (w 0x3e237dc579074a 0x19723ebc0fd003a 0x1e6a45bc1b50746 0x1a5a3cdc24305ee) (w 0x14424a0cbcd15c2 0x253e2e184dd0a3e 0x32624cac3190679 0x35ca4f0ccbf009e)) (q (w 0x2a0c51b49f785fa 0x4641934a2f8336 0x29b628f84f694c3 0x313254bc48b1361) (w 0x9cc4834a9d834e 0x22cc4728898920f 0x3e43358669129a 0xecc2ca48e58192))) (q (q (w 0x2ace06887f8954b 0x2b260b981770a2d 0x34aa57ac52917d1 0x2d7443f4b6584d2) (w 0x11cc3f34b5d9942 0x4462f4b938f0a 0x5d25dbc17702e6 0x189c53c41758bd6)) (q (w 0x153427c4bcd8bca 0x31b227cc17702e2 0x5242e48413082e 0xec620383b0882f) (w 0x2a663e382ad1531 0x2dbe3e3831516dd 0x4400a800b1099 0x2fe623486f297d3)))) (q (q (q (w 0x117a5f4c46917d1 0x11a44264c2f872a 0x5d2636c6f318bf 0x1aba0bac3d10796) (w 0xa8a63cc6a91afe 0xbcc5bc49319262 0xb6c1b74c9f84e6 0x22e437a42db86d2)) (q (w 0x79c1a1832686df 0x1cdc1ab4ca1859e 0x321417382f71656 0x1ac07e86710da2) (w 0x245c6098809106e 0x1cdc13889309a1f 0xb9c17b82971656 0x19c43688c8505c2))) (q (q (w 0x23740024d1d81fa 0x125a695c2b51296 0x336a24bc4db0cca 0x1c5a332c94d1182) (w 0x22aa4bec39b12fa 0x14bc5fb4cdb8736 0x14c033877f17ef 0x1e8432e81a717c2)) (q (w 0x21941cd88210566 0xacc5fb4d4388d2 0x353624587be97ef 0x92a6a7cb2710e5) (w 0x230445d8ad7133e 0x3f433586690e32 0x20dc1e289670d4e 0x107c4f986411796))))) (q (q (q (q (w 0x214c4478d4f083a 0x1a9e1708873112a 0x1a9a4cfc641106d 0x22541598cfb038e) (w 0x16844cc46a790ca 0x2a326a7c48b054a 0x353c35e86ff0e22 0x1fa40d3828d0f7e)) (q (w 0x9ac353805303c2 0x219429387ef13e6 0xacc67d82e10efe 0xa3c3d08873112a) (w 0x11a4237819310f6 0x6f45fb46a7912a 0x1a9c49b86f100de 0x225415981910efe))) (q (q (w 0x108c0338b268d4f 0x350c44286a70fd3 0x1e84410846f10e6 0x3472353c89508e6) (w 0x1ac20e841f0d82 0x2a36429888f1796 0x2192593c8b91109 0x2fde40484691172)) (q (w 0x69c5a8cb5101f1 0x2f2c17683e49a87 0x122c291851709b2 0x1d1443d805b112e) (w 0x23043558393072a 0x2c3c33581a90e32 0x214c6a180f916a2 0x1efc404806b10e6)))) (q (q (q (w 0x11bc0bc80bf01ce 0x225a176c46910ca 0x1b4438a8c8f16da 0x20dc07e86710ce6) (w 0x1ac42982af0ba6 0xe543604b0f8242 0x347437b85e31796 0x27cc3208837151a)) (q (w 0x223c2918b0f1746 0x2194237887310a6 0xbb4404806b08d2 0x1e845fb888518fe) (w 0x2a361ca88ac8bc7 0x2c3e20f848709a1 0x2f2c38a8a8d0d82 0x3f46878b518ce6))) (q (q (w 0x223c2e98947112e 0x2194237887310a6 0x2d4407e4c8f88d2 0x225c32088371a3a) (w 0x148c6478b591746 0x223c17685e30f7e 0x2194237887310a6 0x2214404806b08d2)) (q (w 0xbb63d08bf718fe 0x1e8a1d2c3a50305 0x8260f38209042a 0x208423986a705d9) (w 0x13bc0d142ed912a 0x6bc51244ef806a 0x225c17986648bc7 0x12043a487bf094a)))))) (q (q (q (q (q (w 0x1a9e1398a268ccb 0x854512cbb1164d 0xcc22881a3033a 0x202423488650506) (w 0x2d462948208944f 0x8542348a2510c9 0x1dfc3698a44944b 0x1e844ef814f0dca)) (q (w 0x1f6408a8d5897ef 0xbcc5fb8885191f 0x1efc4f9883710e6 0x1e8403588370e92) (w 0x2fdc6478b5097ef 0x13b41c581350266 0x28941c1844d09de 0xa0c0ce82110426))) (q (q (w 0x11a4432846f10e6 0x20dc3a487bf144e 0x20243d0806b02f2 0x13be3a78a4489db) (w 0x1d3e04e84290159 0x34277877f029e 0x314421f84f30a9e 0xe3c3d0806b08aa)) (q (w 0x2af43bf4a258a52 0x128c365800d148a 0xbcc5128665092a 0x1ac3a487bf0be6) (w 0x129458b46658f42 0xac0178665112e 0x289c237828309da 0x5e441b87490f7e)))) (q (q (q (w 0x13b640487a100d6 0x12542518abd0019 0xbcc277877f1466 0x68c44b82110056) (w 0x13b4310805b033e 0x5e441b87490f7e 0x11a4432846f0506 0x289c40487a100d6)) (q (w 0x2cc20680aa80b7 0x4593440d82c6 0x253414582ff112e 0xa0c06480ff0cd6) (w 0x1a9a276c7a100d6 0x223c33488bb047e 0x3f417582fd10a6 0x3f2277c89700d6))) (q (q (w 0x13bc332c99d13f2 0x35645dc44ef80d6 0x1efc25284ee8e93 0x11a4432817909da) (w 0x2c9a277c8090f42 0x202422a843f0e92 0x4d23a4c46910ca 0x8441098a2582a2)) (q (w 0x1d264398749186a 0x28ce294854f09e5 0x1d263a4838b18a2 0x18840cf82111449) (w 0x5e427687bf0e92 0x219423788090506 0x13bc02d8a2708d2 0x17644bd405b912a))))) (q (q (q (q (w 0x13b6179890c833f 0x75621181d51489 0x13be0d7839b0a0d 0x16e44a847300b5) (w 0x2252283c2470e6d 0x335441b462188e6 0x1d263f782e105e6 0x2674454c8a90d51)) (q (w 0x13c447488970e92 0x63c2d7817908aa 0x1d541da85f88e93 0x289e35486611166) (w 0xb84179825b106d 0x225c2a08a27133a 0x120422684a509e6 0x16b40bc87ef0e92))) (q (q (w 0x784135877e84b7 0x2f840d3805300ce 0x1efc12d887b17e6 0x17346c680bf0192) (w 0x9cc63f81790736 0x96e3d085cf1252 0x1e840bc82731b19 0x1c4446287348b9b)) (q (w 0x1aa4358895114a6 0x194c4c48cdd133a 0x136c5f988b70366 0x267239ac39b04e6) (w 0x229a3a4ca530d52 0xbcc3324a27883a 0x1534325889700b2 0x15842af85930e66)))) (q (q (q (w 0x34d407e464b90a6 0x2af602c81b50e67 0x21ec3258cdd0e91 0xe6c513888f0e6a) (w 0x214c1398abd0ca6 0x1ca411285088c97 0xaa435d89310b46 0xaa60d985830662)) (q (w 0x1426139839b0c96 0x1643548c7712b9 0x13b4332899d0662 0x2214000889705e6) (w 0x75c43288370a12 0x175c23488730572 0x30c065852f08de 0x214c12d82730b9a))) (q (q (w 0x1e840e3828302f2 0xdb4108833c84b7 0x14260ac89b704ce 0x16c310899f04b5) (w 0x167c44c45cd912a 0x203c0ff89f31652 0x1f5c061803d18ee 0x9cc15280f901fa)) (q (w 0x19c435488b31176 0x88c33087550d62 0x2534365835306b2 0x1e84429888f133a) (w 0x96c0e38179146a 0xbb402d86210b9a 0x32c6b4403d912a 0x2af46c682a90186)))))))) (q (q (q (q (q (q (q (w 0x444282730736 0xbcc44b846910ca 0x214c44785cd007a 0x1e84141889502f2) (w 0x2d2201ec2ed0c42 0x1a344e9405b80d6 0x1254006425b80d6 0xbac11742ed8946)) (q (w 0x192e5588a4c8b9b 0x194c35180550495 0xd4c111869b0d26 0x794151405586b2) (w 0xe261ee838883cb 0x24121eec4dd14d9 0x31e4387468d8972 0x10e456346a384e6))) (q (q (w 0x31fc4e0894e8d77 0x3244da473589ba 0x18c4574474984e6 0x2ffc537845e901f) (w 0x2dec4e348539166 0x24c605088169133 0x205c3e684db177d 0x287c2b084730002)) (q (w 0x204440f86250b82 0xd224a7c81508d2 0x288c44443498f8e 0x253c40f86250692) (w 0x29e24a7ccc30693 0x34f43c68529064a 0x1f1c4a784a51112 0x207c31285e50b82)))) (q (q (q (w 0x1c4438f43258692 0xae4224880a8693 0x28422488168f1b 0x222640f83251042) (w 0x1e924a7cbb3103d 0x16b443b8815153a 0x28440b8bc10a5e 0x207c444880b0c6e)) (q (w 0x17461c894e8f4b 0x1e223d2c81f0f4a 0x1fc41cd84730d56 0x205a355c81f1262) (w 0x1e9435580a10f1a 0x2861928821103e 0x284192c4691021 0x19bc37083bc8143))) (q (q (w 0x1aae58d8580877b 0x35ea3c6c42f1aa5 0x3aa3d2c423141e 0x5641b6481f800e) (w 0x170453f87d890ef 0x24c652e836a9113 0x2a824a7c8b9102d 0x1f8469349c18982)) (q (w 0x11a440e47e182c2 0x2f0c1958888938f 0x1ac45c88170ada 0x18bc15c85d50fe2) (w 0x11bc40989c71022 0x29b640e84730f12 0x29b43448c6b0995 0x132e4e38811103a))))) (q (q (q (q (w 0x22cc245841b1895 0x158422f87a90b32 0x2044418839b1306 0x34945dd85c5102e) (w 0x28426588210f8e 0x14bc13482b90c82 0x371c2c947a9903a 0x20c41cd85610cba)) (q (w 0x11a45d18811102e 0x190426588210142 0x207429782690572 0xb845aa47a98f52) (w 0x2e9c4a74a6d8916 0x20443d487f10c82 0x27524a7c81d08d2 0x29be52e83170ae2))) (q (q (w 0x2ee229dc53b1145 0x25dc51d4a7f8ae2 0x253c2ea88b9102e 0x11a423988110f12) (w 0x1fc440e84cb1042 0x4540a344cb8f52 0x29a412b8a5c828f 0x1fc64c181510f53)) (q (w 0x1444289804f1389 0x20742658afe929f 0x95c54d8d508997 0x247e090891e938b) (w 0x33221d2c5cb0749 0x134251dc9050a9e 0x1644c4489f913e 0x27845104a9d80c2)))) (q (q (q (w 0xccc3084aa1997e 0x226e44d89348c23 0x2712010c6d50041 0x26c01446d58c76) (w 0x2b3a014c25502b2 0x9b464349c58b92 0x15cc25e89c4958f 0xe9628e83a4938b)) (q (w 0x1f8a2b4c5690c25 0x189c32647e380da 0x16362c680b28c9b 0x27d2274c63b09d1) (w 0x3c40f49f5892a 0x1cbe24a872e801f 0x2ba05ec11b0179 0x29744f340af8132))) (q (q (w 0x2be212ac25504c2 0x8dc4c2481f871e 0x26162f2861d1886 0xccc60149e78c4e) (w 0x2bfe2ed81f4959f 0x118623084630c45 0x118e38c88c113d1 0x188e40382bd0f3d)) (q (w 0x27a6167820b1b45 0x2ca63c880c90f61 0x13f40674b499022 0xf1c2038aa4819f) (w 0xa3412987ed191a 0x14bc23487d90b76 0x2daa3f6c5c30566 0x25e2552ca21081e)))))) (q (q (q (q (q (w 0x36414d4447888e 0x15760cc855c92f3 0xf725a8c90509e5 0x13744828b51181e) (w 0x36469b4b558a3e 0x1cd628f873496d7 0x31520b2c43102c9 0x314c26684cf0906)) (q (w 0x2e8e587893496f7 0x2fce1518cef0549 0xbdc1a881ff0bf5 0x228c1158b8686a3) (w 0x124424c87468457 0x2a1e3198a868923 0x1cd25fbc4b519d5 0x3845b5473589fa))) (q (q (w 0x28be0748a2e96d7 0x27d20c1c51d0305 0x342c32749f5887e 0x2c960b98b248c9f) (w 0x105a53ec63b14f9 0x5c428444178986 0x229629a88a48a13 0xc7a601c5631a3d)) (q (w 0xe54513431f8c86 0x9560b18254944f 0x1923e7c8b50f9d 0x85c30540658492) (w 0x5be1ef816e842f 0x4921efcac91685 0x1b144a0412581ce 0x5ae299816a8d8b)))) (q (q (q (w 0x12ae31885eb0955 0x16cc4e1822d0a25 0x1cec2b4422d8b8e 0x79c54445699972) (w 0x25063208c12916b 0x7ec2734a898a5e 0x72e56c81ca9593 0x3312471c2ff11c5)) (q (w 0xea40c140df81be 0x170c26e8a330026 0x2b6663c899c8307 0x2ce61998b390c21) (w 0x168414f8351045d 0xa8c153827b04f2 0xefa117c2b50666 0x9ee32383c10712))) (q (q (w 0x10021c4c5011221 0x191e33486730e2a 0x2226316856d1111 0x18762f584bb0c39) (w 0x6fc28a80490475 0x18cc57440498a3a 0x2d0e239889295d3 0x90c17b854513dd)) (q (w 0x86c1fd83b293df 0xfee2d183868437 0x2de2582c3951609 0x32da13cc2e704f2) (w 0x1842607c8bb1166 0x9945534c4b8ec2 0x1d843698ace954f 0x90c4778b22959f))))) (q (q (q (q (w 0x1d5c115424385ee 0x122c69148ef9902 0x2b3c6024b2385f2 0x31561998352959f) (w 0x2602643caa91541 0x196a4c0c41d072a 0x3614620823d0e16 0x18b42b688890656)) (q (w 0x284408853d1042 0x132c405846f1026 0x204232dc4690a46 0x202c05089c70a7a) (w 0xe5c4f849c78996 0x254406749f1883a 0x10e44be4c8d8db6 0xefc58c8a9d13f6))) (q (q (w 0x20643758c8d13be 0x204c4f884db101a 0x150c4c3443988de 0x19fc21c4543883e) (w 0x20644f88543078a 0x2844e784db101a 0x33a21cc46f1026 0x2f822a1c6fd0e52)) (q (w 0x1bac2a189d9153a 0x273c21c8385144e 0x11bc409880d1032 0x19fe69c86548873) (w 0xf1433f854313b1 0x120c4068819090e 0x28423788130872 0x150c6468b188a87)))) (q (q (q (w 0x10e42438483101a 0x289c23788130142 0x1e2423488110f9a 0x2054237881308e6) (w 0x10e64e3865b102e 0x13ec0eb8c33114d 0x187448281eb0a9e 0x146423788130c3e)) (q (w 0x24120f5c62d0a52 0xd4c2b984210d16 0x154466986c90b26 0xd1c66c8c0f19c6) (w 0x1f1c15f81eb0656 0x14a4265880b0142 0x21b20f5c62d0a32 0x7ac41084218bb6))) (q (q (w 0x202c23980a10f9a 0x10e432d88170996 0x108440841eb864a 0x170c2e28821102e) (w 0x202c05081eb0b82 0x2243a640a18996 0xc9620e84ce83d7 0xdd622f87d706e9)) (q (w 0x121c26483e10bf1 0x108631d8cf687c3 0x2a8221cc3310ca1 0x120c47b44cb950e) (w 0x171602181c48a87 0x200a050c0a11039 0x17bc16f45f98826 0x1b5441282628ca3))))))) (q (q (q (q (q (q (w 0x210a32dc269062a 0x18e44ab474d925a 0x1f1e2ed897a8f13 0x6a435f86910395) (w 0x2841568a008397 0x12c62588cf08f9b 0x1f6a401c9eb0141 0x146c298480b95da)) (q (w 0x10946798599081e 0x26f42108b2f046e 0x154c2d585e704ae 0x24b46c38bed03e6) (w 0x1f4c24d8a7311a2 0x10860508925062a 0x5f4122807f040d 0x1fe38c85450402))) (q (q (w 0x2c320bec3150141 0x14745d0420181b2 0x11a4431420789ba 0x2a04611829c848b) (w 0x297412a8ce0862b 0x20361c884548a63 0x20465eb88db16f1 0x1e52409c4951431)) (q (w 0x2e5452e481588e6 0x2972094c14f0252 0x154c1fe48178682 0x12f44674819885e) (w 0x1dbe3b780a0897b 0x260a130c26110ed 0x140422f47a98f52 0x7444fb8afc903b)))) (q (q (q (w 0x19cc348866113b6 0x1ace06186b29043 0xcf41a085510f45 0xd7c537435b86b6) (w 0x161e2c38d648f47 0x2c2a39ac56d0e69 0x3112412c8e313f2 0x26a2421c9f712be)) (q (w 0x2632436c8fb0b3e 0x9dc65648cf8d7e 0xece1fb83b284ef 0x95c1318a5d14ed) (w 0x2d0c3cf425782a2 0x37e0cb80de87ef 0x5a468c0cb15a5 0x30c0c54447888e))) (q (q (w 0x11cc3cf418b850e 0x255e237885691f7 0x37024bdc9b908bd 0x30c33f497d8c5e) (w 0x260e07c867f8196 0x30c54e8a270dd5 0x26e622b8c72931b 0x1e4a068c0d10141)) (q (w 0x11a442b49bd88e6 0x15b42d98970938f 0x19046e049718f06 0x13344648542939f) (w 0x176c5c3822b0802 0x1d4c388874b11c2 0x150e2b887ec8803 0x27ae0738cdf03ce))))) (q (q (q (q (w 0x74e28a81d307dd 0x941e1823d1a51 0x7600e8cb509d6 0x1bc2012c41b114d) (w 0x148c4a043c394f6 0x6ec68044eb8b86 0x9fc4bc49f19b0e 0x9ac4e5896692f3)) (q (w 0x69c39949cb847a 0x1cce0f181db00a6 0x444b82f31396 0x1e8441b828304e6) (w 0xb601683c293f7 0x77c0f1820b13c9 0xa7413e827f005a 0x27ec0508a830532))) (q (q (w 0x149c239803d0ba6 0xbcc4e5402d8b86 0x1560fd805483bf 0xa143eb83590186) (w 0x253433886c906e6 0xad435b86bd1176 0x9cc1798b79065a 0x1c5462989348417)) (q (w 0x259c332867303f6 0x69c0ee805301fa 0xcb40ef820b054a 0xbcc5e58b790662) (w 0x2840008273112e 0x1e84513802d122e 0x170c404852708e6 0x20dc01e888f056a)))) (q (q (q (w 0x21cc228846910ca 0x22ec0e482a4805b 0xbcc334866512ce 0x4035889701fa) (w 0x72605082730f42 0x11a4432883708e6 0x214c33443c3805a 0x259e2e1806b01fa)) (q (w 0x11a443284730f42 0x264c36049e58a46 0x16ec14d82e1190a 0x2a3444782b513ca) (w 0x19c4368866f0dc2 0x1ac07e86730e2a 0x219401e84730f42 0x19a44598a8508d2))) (q (q (w 0x11cc3d0806b01fa 0x11a4432802d0786 0x11bc41b887308a2 0x15c45dc89d4805b) (w 0x20821e1c52303ce 0x31a410c2730396 0x60441087010e42 0x148c4b349e580d6)) (q (w 0x20244f2887b09ba 0x37043d0889708a2 0x190423980a10002 0x223c2e185231282) (w 0xb651a802d069a 0x2de24b3c58509e9 0x113401649e58e6e 0x1a9c05f80c6805b)))))) (q (q (q (q (q (w 0x60441087210e02 0x10dc46a40c780d6 0x106c2148d210efe 0x128c55c8d59137e) (w 0x1b9458280c7092a 0x1efc06180cb1042 0x1741eb86a7112e 0x21cc03582730302)) (q (w 0x11bc5d280a110ca 0x148c5d3894108d2 0x170c1a68dc11012 0xf7443d888f056a) (w 0x2cd2063c03d005a 0x24d439b8b2b0352 0x2f2c57089930d82 0x2304370871513de))) (q (q (w 0x19ac3378673112e 0x71c0358a3900ba 0x289c43d888f056a 0x61438a8b7a8dcb) (w 0x14c07e86650ce6 0xcc419681a703ba 0xbcc0ef88dd054a 0x413988970416)) (q (w 0xad440489170142 0xb41ee887b111e 0x21cc23987a1007a 0x31c41b85c308de) (w 0x77e291846910ca 0x1cdc1738b2b06ad 0x121c5a386c1190a 0x225c32486d11796)))) (q (q (q (w 0x1b9402e866f0ce2 0x77c0e3806b1472 0x219443987a1144e 0xad4234846f08e6) (w 0xb41ee887b111e 0x31e0638837007a 0x72437280e71a99 0x17444b87a11012)) (q (w 0x11bc43980c7133e 0xf74234886508e6 0x26420efc03d005a 0x20dc0e486e518b2) (w 0xf7440481df0c82 0x11a4432803d005a 0x11bc43980c70ba6 0x1cca016c4730f42))) (q (q (w 0x726138827d19c6 0x1bc44e581bd03b5 0xa641f482e101b2 0x2843f781c9052a) (w 0x174401e834d13f6 0x11cc3d080c70ba6 0x267c016846910ca 0xfbc673402d818e)) (q (w 0x31e2b687d504d6 0x31a0e4cc2f1779 0x1dac01685270c5a 0x1541ac40c78fd2) (w 0x19c43648285157e 0x1af445d894d1182 0xbcc06580c30d6e 0xec01f88ac80ab))))) (q (q (q (q (w 0xcb402a82a518ee 0xad417983cd0662 0xee06580c304e6 0x149c1e6832b1111) (w 0x4ca02ac02d018e 0x128c0498135026e 0x332c26187d48127 0x1a2c4448cd90126)) (q (w 0x15417084fd0fbe 0xec3de80bf0a4e 0x13f40e3802d018e 0x3d414186290192) (w 0x2fcc01f88aa8077 0x13f444586930d02 0x3d41418629038e 0xcb41988273054a))) (q (q (w 0x3e433488bb11ba 0x1561798372807f 0x25343688dbf007e 0xec07c866b0ce2) (w 0x1b4456e403b818e 0xbdc33586711182 0x31e1968278807f 0xec05082b30d11)) (q (w 0xee016897d005a 0xd1c61f8ce307dd 0x222415e84bb0986 0x18b42b686890faa) (w 0x4ce29384fd0fbe 0xc5209bca970f01 0x190467d41df8326 0x313c4f587808417)))) (q (q (q (w 0x307c01683f70bb6 0x1384105878b0c5a 0x149c67d87850b86 0x259a105c46f0f26) (w 0x9e626e8bb90326 0x33ec293820b0f2a 0xb2105c46f0f26 0x284099864112d2)) (q (w 0x1e4423787930416 0x3012105c46919f6 0x4cc01683479ada 0x71c48782b30142) (w 0x188c0008c728267 0xaf415981c70266 0x82a099c2bd1b22 0x1842099c13308e6))) (q (q (w 0x5640a4420b91c2 0x13742c3894e857b 0x161e23789bc87bb 0x329a2bcc57917c9) (w 0x1d84602462384e6 0x2752332c2f30c46 0xc364a7830d03ce 0x19840e58ab70189)) (q (w 0x60413982b50d7e 0xad417e85cc818b 0x295c6678a548397 0x18dc60980008b9b) (w 0x297460a46e58b86 0x23044b287810176 0x11442258b870eb6 0x15c4050802d089a))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c4a08c8715ea 0x15845be80070dca 0x170c26e851f1772 0x11cc3c587850266) (w 0x325205dc58708ae 0x197c36f8c89003a 0x1d7434886610e32 0x29c200ec7610eb6)) (q (w 0xcac186836b0b76 0x2e1c5a088a30ac2 0x161c3cf81330b86 0x5443c286410f46) (w 0x2ada225c4730f16 0x112c3b0801d0d7e 0x1e7c2c387c70f02 0x2840c0827300ba))) (q (q (w 0x4cc3c380bb0f2a 0x11cc3c58641174e 0xb41a28888803b 0x11cc3c58587003a) (w 0x11cc3c584eb0a46 0x704680401d98e2 0xc6c1ef8d791b0e 0x2ee32085230b86)) (q (w 0x12041c18c510fb1 0x27b42ff84630af6 0x39c2c38b9305c2 0x1c445bd41c19182) (w 0x1004121875f1962 0xad42ed8c0511de 0x4ae09f812a8487 0x704092413f85c2)))) (q (q (q (w 0x26c41a984810d96 0xcac27080e7027e 0x4960998587003a 0x4943c082f9026d) (w 0x222415f85bb0656 0xb434487830faa 0x161c1a684fd0486 0x4cc00e87870f32)) (q (w 0x53c3b141258a46 0x4ec4444137959e 0x4ee29185870faa 0x176c09b896f0f01) (w 0x4ec01681378666 0x1e1c2c381250277 0x4963c88133003a 0x743c3813b0b0d))) (q (q (w 0x17dc4d4413b8266 0x1d8436985db06a6 0x161c00e8333180a 0x1e04073812a827f) (w 0x106c11e89e91646 0x164415f85bb0b26 0x1e0c2b687d51112 0x4fc016862d0d12)) (q (w 0x138409285410276 0x741a68b930b0e 0x30fa092c5230266 0x39c09b88131476) (w 0x1e044f6856f0f0e 0xb419985db12de 0x2e4c09984dd0f06 0x161c5dc8571003a))))) (q (q (q (q (w 0xb419986650142 0x4943ca84dd0f06 0x49600e81330f0e 0x492095c1550fc5) (w 0x195c050412588e6 0x4ee25d87d4826f 0x4fe139818109d9 0x492070c0e10141)) (q (w 0x35d43cf412588d2 0xafc28f84dd024a 0x741a681331776 0x179c2f4857c8383) (w 0x161c5dc8b930382 0x4cc5dd82bf18c2 0x4943cf801d069a 0xfc20e0c4dd0a3e))) (q (q (w 0x15644d18bb10522 0x4cc5dd82bf0382 0x4943cf801d069a 0x182200ec51f09ba) (w 0x124c21f8bcf051e 0x18d400e41c18bce 0x11cc09287950f3e 0x90e3128984803b)) (q (w 0x31ca147c4a50f61 0x4cc239879f00ba 0x7600e84e1024a 0x2eba092c2f91671) (w 0xccc4364133801a 0xf7e4bb889c8523 0x60e2b789050305 0x176c3d88125104d)))) (q (q (q (w 0x209c17c87b0824b 0x2b4106809687e3 0x2acc42b40978162 0xa9c5cb845c815b) (w 0x1d843ae86bf0cbe 0x1d82106c3330c22 0xccc308820d119e 0x25c4016420d8bb6)) (q (w 0x312a200c32b0666 0xc3435f802d0ac2 0x167426c82a30f06 0x100429185c30b4a) (w 0x148c2b68bc2861b 0x215c3fd840100d6 0x11bc00e882908d2 0x1ac2918bc28897))) (q (q (w 0x11a442b87fb0802 0x1176237801d1052 0x1c644608387045d 0x1d843ad86d30d7e) (w 0x8343088867061a 0xb42ed845d0ac2 0x20a44358ba70896 0x1fec2f9846910ae)) (q (w 0x16941c3430d88de 0x1c6446082a3045e 0x1d843ad86d30d7e 0x21ac106861110ce) (w 0x2f0a106c3330bb6 0xb4199820d0ac2 0x1fec035830d0c5a 0x7423488571052)))))) (q (q (q (q (q (w 0x301a106c46f0a46 0x21240c98d1b05a2 0x77e26e820703be 0x215c117c53d1051) (w 0x1a24016846f08d2 0x83610680a10566 0x1742a68c6f1081 0x291c5ac86350566)) (q (w 0x11a442b80a1041a 0x83605084eb08de 0x213a186c4eb0141 0xb21c3c423141e) (w 0x1fcc403853d1112 0x834225c6691472 0xb222ec01d061a 0x1174231c88912ee))) (q (q (w 0x8344a38ba70baa 0x1744231445d8142 0x2f44225820d08ba 0x28422e85d10ba6) (w 0x112e106801d061a 0x11765e885d3128d 0x2edc0f381df0a85 0x170c29382b319be)) (q (w 0x83422b845d01ce 0x19420efc44b0142 0x7dc21f827d05ba 0x2df42b8818313da) (w 0x2acc26e82071772 0x742e184690fa6 0x77c291820d0142 0x77e18686628307)))) (q (q (q (w 0x2f040f381ed0a85 0x60c05082b30b86 0x39c66f41ed841a 0x28415981ed0897) (w 0x9e410641ed8306 0x149c2e180a1122e 0x60e0c181ed04f3 0x1fb2073c0e70141)) (q (w 0x39c2dd81771406 0x2f04293820d0fb2 0x9e405082b30b86 0x5dc2b8844a82ef) (w 0x2b2a0bbc0a10566 0x34ac00286bd0dfe 0x34e4334806101f2 0x1615a8c411786))) (q (q (w 0x28400284c10159 0x60c1958121098e 0x1cd4291801d02ee 0x8343ea856d0c1a) (w 0x7b64658a32800b 0x111c099c0130265 0x53c50680fe84f3 0x28cc0f68131017e)) (q (w 0x13743ee843f04f2 0x9f40bb801d0b86 0xb5c16c82cf0142 0x11a405641318306) (w 0x1d84339813103db 0x15842b7834b0c22 0x5dc00e84c70142 0x8340ef830d0306))))) (q (q (q (q (w 0x4c6002802d0bb6 0x2840988bb903d9 0x8340bb801d098e 0x4c6050845d048a) (w 0x11743348a39100d 0xb4098853b1882 0x60c1958177000a 0x118a002c0a1003a)) (q (w 0x19a42918c410656 0x4c600e820d1472 0xb4620862d0801 0x1fcc45988e11892) (w 0x30454e4177861a 0x5dc33480f901fa 0x200400e82b50dd6 0x2f220bbc0050f4e))) (q (q (w 0x236c5f94183890a 0x3f406080590d0a 0x1afc33988b301f2 0x5dc61e87150e16) (w 0x4c43d38a270306 0x7400282b509fa 0x4944314131841a 0x158464381f1005a)) (q (w 0x740988ab31772 0x14186820d0142 0xccc4b7412588d2 0x1ec441381318bb6) (w 0x122c41a417790c6 0x133c1dc8cb30f56 0xf7c334870b01fa 0xb4234817712ee)))) (q (q (q (w 0xc3400286891782 0x284159820d003a 0x1609285270b86 0x496334812301f1) (w 0x1bac0bbca9d01f9 0x7b633b84cc83bf 0x1fe41eb8a7d0f61 0x9cc5a588271b5e)) (q (w 0x1414186290fa6 0x28a2106c01d01ea 0x1fe40358a7d1692 0x21643e982731b5e) (w 0x3d400282830c52 0xbc43a44245803a 0x18a41068858859f 0x7407a80050506))) (q (q (w 0xa0c3148956841b 0xb5e00e80f5000a 0x18d46bc89f1057d 0x3d42e1852316b2) (w 0x12940028283003a 0xb3c1a987b105c2 0x18a43e988270666 0x7407a80050506)) (q (w 0x2d2425280ba859f 0xb3c6d787f917aa 0x22ec4a686c905ae 0x1f4c139820d0d6e) (w 0x14141862910b2 0x1ec205dc01d01ea 0x18a4122882711a6 0x7407a80050506))))))) (q (q (q (q (q (q (w 0xa0c31487d30d06 0x189400e80f5000a 0x215a05dc0bb005a 0x18a405d846f03e2) (w 0x7407a80050506 0x265c4fc8b828177 0x19c407d41f180c2 0x11a405d420d8d7a)) (q (w 0x7c606581f08177 0x28a20d6c1ad04b5 0x238a02fc0cb00be 0x1a5400242459236) (w 0x2ec431825b803a 0x19043d442cf88d2 0x1e6c69842d782a2 0x60409f81ad0186))) (q (q (w 0x7c415a806b1b12 0x11dc49a413f84e6 0xc361398d8885b3 0xb3447089550219) (w 0x2b9c19b86a90d5a 0x4362ed827305d6 0x1aa41b588e11625 0x176c3bc8a31047a)) (q (w 0x274c35a8c18859b 0xb3417e81cb0d2e 0x4360c08675021a 0x32c08681ad1311) (w 0x436035830d0186 0xccc30887571849 0x321c01641ad8bb6 0x218c5dc8561035a)))) (q (q (q (w 0x11bc42b80050176 0x2d5459741ad88d2 0xd145be861d000e 0x170c554862f12fa) (w 0x147c26e80050506 0x209c23788571772 0x1d12166c469035a 0xa9419581a7009a)) (q (w 0x28e433488bb11ba 0x9cc2e187f916fa 0x147c26e801d000a 0x54423788571772) (w 0x6b441382cf0f62 0x25d2026c2cd08d2 0x6b441385c30c82 0x325a026c04d08d2))) (q (q (w 0x130c66c82bf1802 0x2224316813b068a 0x1e0c344856d0faa 0x14141801d01ea) (w 0x11a423788570fa6 0xccc5bc413b8a46 0xae408687f8835b 0x19040a882d70f46)) (q (w 0x4ec0168347104e 0x218c00282b50a46 0x1ec442e87d30176 0x13442c801d059e) (w 0x257c1b9404d88d2 0x89c5e3410d8bf6 0x3e433488bb054a 0x9cc00180c3117e))))) (q (q (q (q (w 0x1a9c0bf87ce8007 0x22cc15a8697047e 0x9cc45d82a50352 0x5fe237886a8277) (w 0x43606482ff0219 0x222401d8345057d 0xa0c07a860d0d12 0x291c026803b800a)) (q (w 0x89e05d8523003a 0x1454409856f1995 0x7241c987a307b6 0x2a1422f84dd034e) (w 0xad4459885317fe 0x7260a8888b0fd6 0x24c0448b1b1995 0x29745998813067a))) (q (q (w 0x276c3be826d0786 0x1ef40a881c90cd2 0x19ec05f80cb0192 0x19046e08ba7100e) (w 0x89c0168da7106a 0x291c3f5888b0a46 0x13405d80050b86 0x326c3ba4093803a)) (q (w 0x2ccc1b5823d07ba 0x29720e4c1c70506 0x140e487a314fe 0x175c5db806b0176) (w 0x13422b801d0b86 0x8fc4d587ce8393 0x89e06582b50d2e 0x1ee429186410391)))) (q (q (q (w 0x24c12d89c9044e 0x74026800513b6 0x20bc11389c88393 0x276c4fb86c30392) (w 0x9cc33486870d52 0x74026825b000a 0xcac29e88eb0126 0x13429d8339066e)) (q (w 0x26ac5f941c98126 0x18603080590f9e 0x69c2b083ff1b55 0x1d7c4e68b870ad2) (w 0x262437f8039073a 0x13f434e86970f9e 0xce419b8457056a 0x176c3a583e10a76))) (q (q (w 0x32c06189770e16 0xbf410185fa844f 0x89c03080fa8407 0x1a0434b866909fa) (w 0x1d2c35482030d26 0xce413985db12ee 0x20bc030c53b066e 0x200403042278a7a)) (q (w 0x7242918227139e 0x24c026801d000a 0x9cc4fb813a80c3 0x273c63187fa8277) (w 0x134049846f045e 0x7260168061003a 0xad44fb823f06e5 0x3404498422784e6)))))) (q (q (q (q (q (w 0x1de211fc4dd07ba 0xdac06181cb047a 0x219c3d18d8900be 0xa9419581a7047e) (w 0x1ecc66881c911ba 0x175c3fd806b104a 0x11bc1178641139e 0x2ec00282730506)) (q (w 0xb4030817f003a 0x115c2e18bb70126 0xec016c523009a 0xee291801d009a) (w 0x1a2401d81d317ed 0x1bfc22f83930ada 0x25c419588dd0d7a 0x1e0c2d98be3000a))) (q (q (w 0xb4291804d0c5a 0x10cc10d80468077 0xfbc2c984d30812 0x28b45bb835d0b32) (w 0x30c4118803b057e 0x1af437f845f0726 0x25c45f1832b11ba 0x1a242b6862d0b66)) (q (w 0xa0c07a8c870f06 0x1f7c22b80bb000a 0x7402684fd005a 0xacc05040058a46) (w 0xacc06c878e803b 0x9cc19989b4805b 0x11e19684388077 0x26ca026caa715c9)))) (q (q (q (w 0x21da02fc769141a 0x7e438240618c82 0xcac19f894b0546 0x17543fd805f00c2) (w 0x1afc3708b1908de 0x6cc22f87010dfa 0x1fe4626839b116e 0x1ff440087f508d2)) (q (w 0x2a5400287ff0a52 0x28202fc5c10f86 0x115c62d40618626 0x2b1c47a8a5c8127) (w 0x2374152832b034e 0x2ee136864104e6 0x2ec05082af0b99 0x19cc427876902c6))) (q (q (w 0x1f0c22f87010d7e 0x143ff839b0c82 0x17c60940bb8ff2 0x28202fc5c10c82) (w 0x2ec3d3805f076e 0x1fe400287ff0736 0x2ee1578a0080bf 0x17e049805f15b5)) (q (w 0x13d2049c2af0141 0x14a42d68cab0412 0x266a0bfc005175a 0x1e9c21181c98916) (w 0x98c13683070ed2 0x202417085db0f86 0xe6c4bd41cb80be 0x143ff8c5b03a7))))) (q (q (q (q (w 0x1e9c3fd848b045f 0x201c02e8c5a847f 0x102c6ca425b89c2 0x153436a859b0b26) (w 0x96c3fe85291082 0x96e32087c3100e 0x2ccc0da82e10315 0x1da413989cd0406)) (q (w 0x2304157884f0142 0xb5c1ad86730cc2 0x1e1c22f87010df2 0x14a462d84730736) (w 0x1ffc3e187f50ffa 0x20242ed8641000a 0x62e12d823f00be 0x275462d85611061))) (q (q (w 0x17542f980050ffe 0x138432081cb062e 0x17c40487fb0316 0x316a0e5c25b047e) (w 0xace404832b0a76 0x1b9c38a820305b1 0xe141cb894d1182 0xb1c37b866b0ce6)) (q (w 0x98c211884f15ee 0x2b1c1b58769141a 0x1f0c40087f50566 0x9cc0c584db0c82) (w 0x176c00287ff0d72 0x243c15780a102a2 0x17c40487fb069a 0xb5c0e5825b047e)))) (q (q (q (w 0x11bc12d823f0f86 0x62e35f89a480bf 0x72e0b1826d1811 0x8fe1b68c1706d1) (w 0x204c39783170129 0xec212dc3cb02a2 0x22452080ab008a 0x1cbc5ab40ab8bf2)) (q (w 0x20c57c881f071a 0x186a157c14f05da 0x2d7a159c575108a 0x1c445b642c78982) (w 0x30a44ff42cd8da2 0x112440488ad00a6 0x28400287ff0f86 0x22c3d3805f0fe6))) (q (q (w 0x106c1cd8b530ed2 0x1ffc5b684cf0f4e 0xdd2167c7f9000a 0x1c2c33988b31596) (w 0x2f2c40082cf0e2a 0x1fe400287ff07b6 0xb3e56d880708d2 0xb660028bb50ffd)) (q (w 0x19cc07c898d01f9 0xe6c4f182d90e02 0x1ffc1ed88010fea 0x88c44d42d9800a) (w 0x30941ac85a704ea 0x1b441438dbf0906 0x19c44a686591166 0x88e179866b0cd2)))))))) (q (q (q (q (q (q (q (w 0x201c16782d915b5 0x52213ac4690ff2 0x282093c14b024e 0x120c4cc427f84fe) (w 0x88c4c142cf8bba 0x1ffc23987870cfe 0xf1402f87f3000a 0x200424387f50906)) (q (w 0x1e9c34586d907fe 0x206c4b542238916 0x1fcc11188090206 0x1fe400287ff00be) (w 0x1fcc29e88088207 0x34ba111c7f900be 0x283420d814f1852 0x1f0c45688a700a6))) (q (q (w 0x88c34586d90736 0x88e05084730f0e 0x9d400287ff0206 0x122c3d384690ff2) (w 0xbcc1114103900e 0x1fcc00287ff0206 0x11a43fc827500be 0x40e403848b0f4e)) (q (w 0x8ba111c62d0c3d 0x303c36441038206 0x18ec1bb422f86a6 0xab615680a084eb) (w 0x28216cc31d0141 0x6340504197832e 0xa061418280831b 0x28214ac2950141)))) (q (q (q (w 0xa5c05042998532 0xbb618280a0852f 0x282182c3110141 0xa74050429b8536) (w 0x3ae14180ea853b 0x282071c0e30141 0x34c05040d581aa 0x36606c80a081a7)) (q (w 0x282074c0e90141 0x64405042ab8556 0x9f613e80a08323 0x282183c30b0141) (w 0x66405041938326 0x66e0cd80a08333 0xafa161c2830585 0xa0c16042bf8506))) (q (q (w 0x676141819c8583 0x6920d1c2830345 0xa4c05041a58506 0xc2e19080a08527) (w 0x282186c9170141 0x280c050431193da 0xc7649980a08627 0xca2190ca830141)) (q (w 0x111405043298506 0xd2e59680a0867f 0x28219dc33b0141 0x2b44050435b95e6) (w 0xa3614680a086bb 0x2821baca5f0141 0x298c05043779402 0xec65fd80a0870b))))) (q (q (q (q (w 0x2821dcc76d0141 0x299405043c387d2 0xf761418b1687af 0x2821f4cbdb0141) (w 0x251c05044019852 0x10ce1418c348817 0x28221cc9390141 0x335c05044459922)) (q (w 0x112e42380a0888f 0x28222ec9250141 0x2f7405044639242 0x36e06d80a088ef) (w 0x282269cd0d0141 0x360c05044eb97a2 0x148e1418c388a3f 0x18a2293c8b10141))) (q (q (w 0xa0c05c45438506 0x41608280a08173 0x2822acc2830f5d 0x28f40504217842e) (w 0x15ee65780a08ad3 0x2820f9c1f30141 0x28bc050457d97da 0xc7e18f80a08b4f)) (q (w 0x2d2000c2830001 0x331405040b58506 0x173639e80a08b87 0x2822e8cca90141) (w 0xa0c0b545d3926e 0x175654480a082d7 0x2822aec55d0141 0x2dac05045dd9742)))) (q (q (q (w 0x3e141800e8bef 0x282314cc590141 0xc54050462f9282 0x19464bc80a0862b) (w 0x28206fc0df0141 0x196c05042018402 0x196e3a680a08caf 0x282103c2070141)) (q (w 0x2b405041c18382 0xb601680a0815b 0x5fa050c0bb0141 0x324c1e040bb8506) (w 0x19c585417f839e 0x14a46638a788507 0x9cc4ae86a88cc7 0x6bc1398c648ccb))) (q (q (w 0x1fe4049800510b6 0x83415246758572 0xc6c5948286841b 0x148c5d9467785c2) (w 0x238c5ea886310b2 0x1f4c16b87b11652 0x71c139867501ea 0x216c0d786650a47)) (q (w 0xa0c3b84665800a 0xb5c1b687b102b2 0x2694195864104d2 0x19943fc86750fa6) (w 0x1aa445d86b10ce2 0x76c28487708cff 0x19fc33881a70506 0x19d432082690d62)))))) (q (q (q (q (q (w 0x142633287f90a5e 0x1c8c0d282e114f1 0x322c02981790412 0xd9a33fc1e103b6) (w 0x22ec4d2832b0cee 0x5643b882830cd2 0x218c33f81a7164a 0x9cc002850911c6)) (q (w 0x190413485c10b56 0x19943fc852f0cea 0x1fc407a8b290f62 0xa0e33a87d30c82) (w 0x16fa284c5db12c1 0xa6a2f6c5ed04fa 0x200a33bc27d060e 0xd8c11d467f8052))) (q (q (w 0xd8e0f783271942 0x11e623c83ed0e8d 0x127a340c59f189d 0x7fc564468382a6) (w 0x17ac25b861883ff 0x16c414c44b78b92 0x9cc1788b788c33 0xbc414788628d0b)) (q (w 0xaec3c8428f85e6 0x1443042bb8cea 0x2654534468790b6 0x31c211fc63b047e) (w 0x31ca344c86101ea 0x31c4430469381ea 0x287c4f485928d3b 0x3204674832e8d4f)))) (q (q (q (w 0x9fc502432f86a6 0x1ad615d8c6a8d5b 0x11bc0568c790a45 0x216c42c86b50ff2) (w 0x218400282bb0a32 0x148e41386890f22 0x19963fc866510c1 0xaec5d6846f0159)) (q (w 0xc7e0ae831e815b 0x2b633280ad10c1 0x2d4235ac28f104d 0x12a62548c970a9a) (w 0x4ce220843f0265 0x1ade2a8819909f5 0x36da0dfc1bf1a01 0x22cc5ff845f0712))) (q (q (w 0x16b4535438991c2 0x1b663198b908d87 0x1b960d381af1a29 0x1bde45988e11221) (w 0xa6a382c63117cd 0x20c58d47338332 0x128c30b47358802 0x1cf623488048c2f)) (q (w 0x36523a2cbd30781 0x189461d89850ae6 0x1fec08187c30b82 0x1ffa3a4c80510be) (w 0x1fcc3fc80050892 0x1d24404880500be 0x1704121405f8e7a 0x102420a85908487))))) (q (q (q (q (w 0x14a42a688411b2a 0x18c402863500be 0x17e402873d0ff2 0x201402f81031b1d) (w 0x18e31a884080bf 0x40e56282211945 0x17642ce8b8f0c11 0x10b467e8a068e7b)) (q (w 0xe6c68184d70836 0xf1c43085431102 0x18f424d847107a2 0xf460ae846f08ce) (w 0x2182213c4b3084d 0x109c457442d976a 0x2fac18d8219026a 0xf4405f81871016))) (q (q (w 0x18f424d846f02ba 0x17a10cc4710542 0x1466642b7856e 0x24142ac43d18e8e) (w 0x34242d985b50bce 0x126c02e854d1836 0xa1a10cc219086a 0xdac0c382e11152)) (q (w 0xe6c476833d14fa 0x131c23787e71102 0x9a4139863d069a 0x424d82750432) (w 0x119c23882a1086a 0x24c02e8420830f 0x117432d84671836 0x61c0be863d02ba)))) (q (q (q (w 0x2b5c68b41878936 0x213450e89430072 0xd6c3288445017e 0x13940bc80270706) (w 0x252c15185a509ce 0x221c30385b5056a 0x34ca10cc40b0f76 0xd4c4d08ac500b2)) (q (w 0x1b243b080f901fa 0x1af445d86bf0ce2 0x34ca02cc333056a 0x268407c810f156a) (w 0x1b4c33988e106a6 0xccc15a87210e2e 0x1eec19980590432 0x221c4198879112a))) (q (q (w 0x150430385d90816 0x61c24d8a731232 0x16631c86a108de 0x11bc3f3851f1129) (w 0x43e1a983330936 0x8663f3849b0a3d 0x11bc10c8a091129 0x164170810f0d92)) (q (w 0x2f7a02cc1871b76 0x43e31c864d1a32 0x22545a58c5d0d79 0x1eec31c8d79021e) (w 0x1e7444088e50736 0x11bc3f384710002 0x36ec02c84350936 0x369c44a4059830e))))))) (q (q (q (w 0x86603c805c821f 0x22ec4708d131349 0x39415742a18672 0x13d42d98604855f) (w 0xd6e2a685290c6a 0x71c210cc7b15b1 0x2164237885701a2 0x216c34487910a52)) (q (w 0x1acc4e94445800a 0x1a4407f8cbb08bb 0x150427387210ce6 0xb8417182ef0c16) (w 0x2bec3d884a5088a 0x34426d8c7b00d6 0x20e442e852910b2 0x215c31a800510b6))) (w 0x1a243c881c708de 0x88b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537709519003701),(1,262474118076961818845068337171),(2,2040039),(6,119860593524869),(7,702645114753835061),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,136901614182452),(16,14648192030184112226374),(17,1365185175439622160390),(18,114905475375174),(20,62871669760841434258440337),(22,1121489226954858548),(29,571992890830921748),(30,17047003262),(31,1265580220942393389),(35,1751958533525987372),(36,71939609694261269792940167),(38,62871005538427247334113413),(42,1387177409069359124),(43,153934379556871),(44,139103523578070),(45,1333122117302255641),(46,139103523110999),(47,1376296),(48,106115556941876),(49,1139547610292125864),(50,292768063391211537),(63,1032479775422553786822154231825),(64,15385147562957692182545),(73,136902151184436),(75,515044717463179285298995593348),(80,9408960980012831604788),(85,69520577224711166858862737),(86,77380329217296966684950553),(87,7674638256168252833927),(90,5756068781163868618805),(92,619044376919515665840421158965),(93,633902076091201753826792374325),(94,986406527840714899),(98,15975357804921867280413),(99,8389140539),(102,139103724937380),(103,7261414630130764430353781572075586),(104,8412152194057900466201),(105,84122639949876),(106,86321663205428),(108,10000425012),(109,55617007907890002828402740),(111,7121289984299857125428),(112,10268876852),(113,86321663090740),(115,10537312308),(116,10000310324),(117,5756068780064155664437),(120,136353871487108),(129,115465624213971494951591983),(130,584376917884796147473044504628),(134,4612235516959112011801),(135,1144050650632953909),(143,59243416400319521383055493),(145,11806335077677747380245),(146,124531165755384482742116377),(147,8191210138977971642510),(148,477902286114187410320435323021),(149,936832844864520327),(152,572025878662881309),(153,14161658060),(155,84672462872628),(157,8377397775155182643885397751701529),(158,66497967581805463070761108),(159,37782843027600088183939097),(160,25636626491),(163,8191340761509778399374),(178,9445746397716004708497),(180,314468809833471633322033012780),(181,14020390255875379257397),(182,9408979023550479835298),(183,307041169708493862060008423452),(186,140204243116195),(187,1788082988123365394),(190,139101174472756),(191,54504352029562670621589363097424175112),(193,53332421566493),(195,16980385985),(196,10773132750418941878293),(197,238048428597286),(198,95119098552372),(200,92919806599220),(201,125905424130100),(203,95118829854772),(204,125905692565556),(205,125905155432500),(206,774711505958502453),(207,75864707303714712369528861),(208,1026915284316102788),(209,1026913085091250229),(210,1026915284114505781),(214,69823350931506),(219,2213848002167801323540),(223,9076843046387410395271),(224,626472017524212379006811807796),(225,126455112851590),(226,126455515504774),(228,4612235510913610252317),(229,7674768878700193783944),(230,32038674262801896899411984),(233,56631359144023),(234,3579082717203525869585),(239,693278461854797997441164714002),(242,93696400077057084814147628),(245,7674624745370176069774),(246,572017632325894206),(248,454892702778204165),(249,1153060607593242676),(250,563017030140600349),(251,102266259734690),(255,1603336999258169389),(256,1134989028707237940),(257,114859316620756203868667949),(258,2251609936497299083896645445173292),(259,127008962355252),(260,9445877007603427811493),(261,1860056473280561217),(262,225200873767337992),(263,1153052362061512877),(267,633901773380099974109601497140),(268,9335079406134445023319),(269,138554371768461),(273,140204444344510),(275,6288309585979060468621640930238489),(276,1153051262549884977),(277,210015244754991),(278,631425288912419899384035377314),(279,391851654850789436),(282,1153051262549614759),(287,1139516820946174112),(289,9408979025201693687970),(290,4611924736697375596564),(298,66498041319243261519470732),(299,8117436684477937197204),(301,8080543185334462185604),(304,77378373754334915199254673),(305,106115355779234),(311,572013783363887145),(314,139102986444973),(315,15385134050510213914643),(316,609134811680946110720869097650),(317,812118891499541243854078394372),(318,12550823988),(319,12013690932),(320,102266595065909),(321,75264745926459507545120793),(326,6789203555527171481652),(327,8154424698183241670709),(328,572010485164728385),(329,103914923008052),(330,846777896962129972),(331,846777896961998900),(332,828760198978109492),(333,846774597487591476),(334,846777896022474804),(336,1860056473280094255),(340,3800421130839018324015),(341,106115288604724),(342,106115288473652),(343,968387180119597189),(344,101715093651496),(345,77380661420849021664755887),(346,67),(347,106115288473640),(349,1121513967912951894),(350,8191223667918795579534),(351,864792844556238901),(352,1116998273120534581),(353,1116994423688986677),(355,9445881518898629935266),(357,170428396429350),(358,176480005660701),(359,68725987041340),(362,572025878327337020),(363,1121502422436692125),(364,103915459944500),(365,77378373745327715944538272),(366,1108009767241474203),(374,106115557187636),(385,4685936901220724842504),(386,106115557072948),(387,103916399468596),(389,139100905775156),(390,9445854497302006538292),(392,851275997957562420),(393,828760199582089268),(394,8560320677882342178868),(398,1139514621251829812),(399,1013416031379800116),(400,1022418281489924148),(401,1139514621251829917),(402,23623114831),(404,1135011021691519029),(407,435582533303392589543607963695422059651101),(413,68916889231285581740482612),(414,106115691282594),(415,118208037281844),(419,69827377504309),(420,2924897),(421,140204712501300),(424,114859759342613973703311405),(426,3579028674008131797040),(429,1139547610291863716),(430,1139542110049198132),(433,42374254122180900571708623038769758350),(439,8486159873128127979561),(440,80273342496835),(441,169328817643540),(442,9445602261633315512372),(443,9408708773485896532020),(444,58337607600936672474448025),(445,887298196832829572),(446,126458200121478),(447,950348591616016516),(448,124804368744580),(450,9408978994413287260212),(451,53332488167441),(452,1860056470931177476),(456,125358017388676),(466,127008962699471),(470,569517103203430547493825347719),(471,226507784724509),(472,9187347846801478811700),(473,1135037413527888044),(474,188024743452742),(475,391851654045212697),(476,68010194789996373361197108),(478,1265555480454397960),(481,828760199313530932),(482,15053020595190753755202),(484,923326993851793540),(486,35738289143861),(487,932334193106534532),(488,119860593524838),(489,47831306149908),(490,986377388634980484),(491,828760198978150452),(492,119860593524899),(494,9335174023513095077941),(495,8560329651540653211735),(496,14021110831815758454861),(498,59152694578462176571797440854736879652),(500,1121532109518962740),(501,125358352932996),(503,1153052362061488304),(504,7896071240446439505981),(507,16912449560),(509,1603336998251470853),(512,9408636703796895031348),(517,140754468184116),(518,62569032400989367489888392),(520,9445795929614452318384),(523,9408807865323961450646),(528,4624919278748079907422085015052329),(531,9445746396615620690065),(534,188033133101159),(537,887303695867617333),(538,15101247574),(540,896305396288897076),(541,1837518131762454546),(545,139102919516317),(546,76473745618630369350262825),(547,9408979010358152020020),(548,69825901289537),(549,9408623198495906701364),(556,1843286),(558,27038962370330344123450753213583395178879027052548),(560,9408965508355027689662),(561,1112492474402766900),(566,15089914069593136472110),(571,9335174025162362724404),(572,1117015317967151310),(582,1153060608666992797),(584,136354543149262),(587,13209309965288424874031),(591,9445746397714998100125),(595,16644251744),(596,574473397496726145473567096988),(597,140203236532443),(600,9445881507354093674656),(603,1153061708313092311),(606,1148554259388358860),(613,1148544913942167745),(617,9408979025202364358708),(623,15436906723),(625,1603350193599430733),(628,1139531664957227170),(629,139100570230836),(630,4611978786491584626724),(631,56630687711273),(636,139103590449315),(641,1391672764910026839),(643,14905446628856175140881),(644,38388006895661207953580057),(645,3579082725450198794288),(646,130307430326404),(647,66497856833787026402869381),(650,1071984270166769830),(652,140204444524728),(657,140202094542912),(659,869298094122147892),(664,4462608014786254092587878518456456),(668,436899745752383536),(669,69827377684542),(670,69827377684545),(671,25703538775),(676,32947139744644019507281964),(677,1639378441399271468),(686,8449626711987856973876),(687,1648386740299874350),(692,70124671199634808634409012),(693,77380034150470326601253037),(700,9445881510652964102334),(701,1062975421308510260),(702,9445872497402972487732),(703,1148555360443424943),(704,1144045712428351662),(705,1396172513696170031),(707,16710893592),(710,77682080885699778205286536),(723,1044961019980455988),(724,1927607717301207090),(732,1062977070777999524),(737,7121289979352054923316),(738,126455515504777),(742,846777896962039860),(744,990907379897016372),(745,103366442246196),(746,1121531560098865204),(750,1044961022799355956),(753,170431214952489),(758,9408947487359112798260),(760,548888),(763,81922609283096),(764,15436669071),(776,1720444884832075841),(779,7564011834922329342097),(780,1112490274037334068),(782,1153061708849963198),(783,140754602811582),(784,17046904958),(785,15975173135897138208809),(788,950360687451996212),(791,1121531562716307508),(803,1265581320789745743),(804,3481897),(805,6490633536406537321315891968909318),(806,17114833101),(807,9445872514449094074537),(808,103365100068916),(809,1823994134176776196),(810,1842008532686258180),(811,9334921797192064974900),(812,15385147558008749203476),(814,56630687875110),(815,3449175),(816,3547445),(817,9445872513349582356668),(818,7896075750640519127065),(819,193520556793885),(822,3449113),(824,3514649),(825,3547417),(826,9187442425142901915673),(827,842263300809064500),(828,53332488298521),(829,38387305874350410112901140),(831,515044718680813022298317660212),(832,563003285305827357),(833,1153045214564819101),(834,35738289086493),(835,14362132566),(836,14362550358),(837,17114554525),(838,1031446924644434117),(840,3547433),(841,1253462),(842,68723033743385),(843,1783483730447679532),(844,15089733919008555704326),(845,1819512527466643500),(846,14362001432),(847,307041169708493860410606764060),(848,1843224),(849,463926290983329833),(851,5192928284428498133166724539195554),(853,628945781760990156851004973196),(854,707147614802567220),(858,8154424756458767228981),(859,1044961020786090036),(860,572024229797994543),(861,262469585527588075255755751428),(863,3547447),(864,14942340130748496445506),(865,1148548762098712766),(866,119697677108564913964982318),(867,80273342496875),(873,3547457),(874,1139536612759576738),(875,1000348642941646050462498267156),(876,9408965512751597732015),(879,3449161),(880,3481929),(881,3514697),(882,9150657044827888492583),(883,1878068121400131634),(884,1026900988382969956),(885,14610298737421724516418),(886,864771401797632064),(887,1134987379439861884),(888,1143994578694602878),(889,963850593599782998),(890,1035908187637710950),(891,227057674862679),(893,9408884439714182652111),(895,3514711),(897,572017630178164784),(898,140202833731774),(900,684627416702812184),(903,11363649245956354228265),(904,3514721),(905,1008886589873487968),(908,3416421),(909,3121509),(910,3481957),(913,2213847999418284015624),(915,197370861011054),(916,3481959),(919,986376289861664908),(921,8449455560357066211380),(922,631411987924174739402013057076),(923,1819512527936544812),(924,9335174033409505534136),(926,107603732989098573951705156),(927,657604719426961424),(928,1032519373351505834276999733268),(929,936844940499099788),(930,176476985540616),(931,136354073264332),(935,932333093527847048),(936,1607853794636169276),(940,9076870067985174544455),(947,1153061709319733421),(951,77078282130749906077515828),(964,9335124485567065891024),(966,9445872504002122743953),(973,4611978777144930369544),(977,42540407606811430260952449280231358621),(978,436899743067701265),(982,1153060608197230779),(992,1139538264174731440),(994,140204712976574),(996,140200686092433),(998,9408708761391134351412),(1000,193520556802065),(1003,18790686725),(1005,1153060609606557853),(1008,633902376256387104909458383001),(1010,1139547610292125880),(1012,6509764625),(1016,1153027619828285597),(1019,436899746759098376),(1025,869298643609600052),(1029,77380587498737247328641172),(1030,8412706204991989383300),(1031,9408884439714115485872),(1032,572004985794445372),(1033,986391683225854100),(1034,136904499298328),(1035,869299744127860893),(1036,9335043405928150999180),(1037,1860056472005304382),(1038,1540292102368976935),(1039,1031445275376517253),(1042,4611924736697375596552),(1048,572025879535607895),(1053,436899746759081992),(1055,9445881522749001416894),(1057,37783433282871452972195881),(1062,136349240836228),(1063,18790686737),(1064,76473265944715673285705885),(1066,572025878663102526),(1087,1612345298226176041),(1094,69826371051585),(1096,28789907476),(1100,563009331411796028),(1103,436899746758729748),(1104,1540401502702059558),(1105,210015244755006),(1106,4095636594410358423596),(1107,53332153073734),(1109,47833453633556),(1110,47833453633544),(1111,108313439240333),(1113,3383639),(1114,1135012671898640540),(1115,6912925703),(1116,6912925737),(1117,3383607),(1118,51509735027119074660946957828498800644),(1119,34088417435668),(1120,3416445),(1121,4612172460519632535612),(1122,13209454080476299665487),(1123,563017030879158364),(1124,563017030409396301),(1126,69823350931494),(1128,2150158270771006118239077379776518),(1129,35737684910105),(1130,47834258939921),(1131,23690469438),(1132,23019380798),(1134,20804255797),(1135,1139547610493526200),(1136,3383679),(1138,3800421128089433776153),(1139,101715093749800),(1140,1153060609405583580),(1142,136350247157824),(1144,1148557009912299708),(1145,141295700901952),(1147,274854729019115366590001463342),(1148,5608377720134768689176),(1149,138555176222744),(1150,3137889),(1151,25703489616),(1152,9445881510652762488994),(1153,9445881521099733917889),(1154,125908712800453),(1155,34088887427092),(1156,436899747228958790),(1157,2892097),(1158,2398355985748044693540),(1159,101709120864280),(1161,9445881522749269713084),(1162,210015244730433),(1166,1143993478645817425),(1167,86321931657268),(1169,9445602257235134111805),(1171,227053312294950),(1172,136905774579798),(1173,136349710721076),(1174,1153060608197492924),(1175,1153060608666992819),(1178,262470492037476332793191841836),(1181,140754602811567),(1182,9445872502353862181033),(1183,9445881489759491457177),(1186,1387141674538803220),(1188,270245118056013844),(1189,20804255763),(1190,3416373),(1191,74357719601440902302081201),(1192,3383655),(1193,210019539738715),(1194,210015244476478),(1196,9335052421375286984858),(1197,1720563082667417662),(1201,1391681012522254396),(1202,14020097521897922011165),(1206,571992890830897190),(1207,4612235510912603635741),(1209,2629929),(1213,53332488675398),(1215,17047494782),(1216,53332153065480),(1218,77380661434359819607441570),(1219,3984951637365066612804),(1220,1787965337157812228),(1221,83572547723273),(1223,3449129),(1225,1585447395251560456),(1228,563017030140919868),(1229,4612235510914415722556),(1230,169328817643556),(1232,175930383802416),(1235,9408852908469007302810),(1236,572024229395660862),(1237,2810167),(1238,10920927384338698674214),(1239,194068164886588),(1240,436899745752399932),(1243,9445602263833815302289),(1244,1761304),(1245,562985691710398502),(1248,9408947481310657790109),(1249,1148555905367113890),(1250,140204712845519),(1251,136904230830166),(1254,47833453862950),(1256,9335174028461703037104),(1258,77380550686333686760472748),(1259,2951794330158475034632),(1260,188023401275411),(1262,9076816018191838306482),(1263,12101528030948404568089),(1264,140203236565127),(1265,563003285842878534),(1266,14905446628855973822508),(1267,9408979023552426246306),(1273,141303955308668),(1274,137453853434013),(1275,11363757328498919055401),(1276,2531609),(1278,1612349146651205719),(1284,27717001281),(1285,56630687735849),(1288,3579082725447514095624),(1289,34087410802696),(1290,1148553160883421371),(1291,1148553160883396798),(1293,21542150164),(1296,117661570228358),(1297,140204713124047),(1298,8117436690524915531916),(1299,6510272591),(1301,74357719601440902302318798),(1302,95668787273862),(1304,1387164214594281513),(1305,1121522216464916676),(1307,1044961022799282309),(1308,18790817817),(1309,1040457422635385037),(1311,990895282853224595),(1313,193520556802125),(1314,1441187618913329169),(1315,138555176222816),(1316,292766964349345812),(1317,1441220604597764125),(1318,14906410421716554948637),(1319,163279154610184),(1320,1333091880732508185),(1321,1860047126156468294),(1324,153941627314184),(1325,936844940499099784),(1326,869298643609600157),(1328,76169411036720840517574803),(1331,47832916762632),(1334,851250156950790173),(1338,572004985794273305),(1342,139101174251677),(1346,22951977047),(1347,17114456257),(1349,9408947485158948569250),(1350,47834057613320),(1351,66497856797758229383905413),(1352,1612345298226176038),(1353,8781650092566125265041),(1354,9408947491206262562978),(1356,106113812078644),(1357,1139516821281816738),(1358,1787965337627672585),(1359,1720444885033402430),(1360,1148544913942167758),(1361,1153061709118619823),(1362,77078245480472634096861318),(1363,102266460979345),(1365,9445881522747994783951),(1366,9445881522749135503548),(1367,136354408882380),(1368,14942159953224739758086),(1370,1720545490481061935),(1373,1148524020469465248),(1374,56628204478471),(1375,208924121587772),(1376,1711436584052031547),(1377,9408965508355497582782),(1378,1720444884831576111),(1379,9445602264933595324561),(1381,22951944211),(1382,6287861445941851303056969931571244),(1386,11252991316006586122306),(1387,20804149295),(1391,14020088501504192159789),(1393,1148555359436914878),(1394,7674638256168252850309),(1395,1387177408666705956),(1396,9408884439712974512304),(1397,1603340847884836932),(1398,138003474841748),(1399,14611406631727425667101),(1400,76472675441733133644497041),(1403,43985028718600),(1404,120960709066900),(1405,30527775260712291088408584),(1407,572025878662783005),(1408,1720444884832018511),(1409,1441221708136063035),(1411,108312969494662),(1412,77380403053827703516528797),(1413,1261037034668236808),(1415,193522435891277),(1416,14094897809208564785231),(1418,15237582618117697716228),(1420,1477236207812550661),(1422,127008023109777),(1423,136902083084312),(1424,140204712886460),(1425,4612122911576070422557),(1427,1144040757645729833),(1428,7895909108658213396501),(1431,981902380337037398),(1432,176480140083262),(1433,1153027620231151761),(1435,1116978477883990077),(1437,572024227247931452),(1438,3800484180132679155720),(1439,8117535719683770228744),(1441,16912687228),(1442,139104865722574),(1443,10920927390935567114248),(1446,1747456585514975276),(1447,631425590922509368908993396908),(1448,8707908163813708087502),(1449,23623114769),(1453,633902378211985201893505482950),(1454,3800484190579449045033),(1456,1338760365869130634451910846971913),(1457,1139548160517742812),(1458,1044941228771451043),(1459,216195324652494856),(1460,9445872513895646904477),(1462,193522435891229),(1463,1139516820946182196),(1464,1153060609606852828),(1465,436893145997934600),(1466,9445881518900173586555),(1467,1148544911525945506),(1468,35738289143858),(1469,871547570499917299768749309996),(1471,8523358256),(1472,1589797059492626440),(1474,572024230268117084),(1475,210015244755054),(1476,9445777926760882086064),(1477,53331682992153),(1478,136354877595689),(1481,1335320),(1484,563003285909987388),(1485,1148524020201029785),(1486,62870636653085369849487496),(1487,120960977502356),(1489,58488567378209362966962027421277470764),(1492,140202833838225),(1493,129757876101284),(1494,1153058410315161784),(1498,22952075351),(1503,495452590436966470),(1504,1139547611432681641),(1505,71939646596699983966314504),(1506,226504764604424),(1507,262474118076930293647676858374),(1509,68725987041367),(1510,140204712960188),(1516,572017632325795902),(1519,140754602934447),(1520,56630687506440),(1521,1153061709118496990),(1524,1761443),(1525,1153060608667033757),(1527,1153061708313141438),(1528,1139548160517439645),(1530,140204713099439),(1532,1121476580557750358),(1534,8707908164912011403409),(1535,27716673574),(1537,572013784102264911),(1538,210015244755009),(1541,9076838537839242788999),(1542,1139538264443338916),(1543,227054990180414),(1544,7563957791726800871560),(1549,1139536614907412668),(1550,140204712960220),(1551,1139547611433074872),(1552,1153061706232332450),(1554,1441220604597878837),(1555,140204377366732),(1557,1148555359436914863),(1558,15033639008),(1563,1148544363783618662),(1565,1148557009912447198),(1566,193520556679197),(1567,981897982155882520),(1569,77380587633858430155210914),(1571,15385147558008279416877),(1574,56631627538470),(1576,124809335308436),(1577,23623114829),(1578,175930383802428),(1579,1603411766250586148),(1583,118207298977924),(1587,16643702808),(1588,1148554810687815864),(1590,80273342496854),(1592,16710811672),(1593,704536),(1594,123323420585954960200024130),(1597,8412679160296561352741),(1598,1134986279256858705),(1599,136905774579814),(1600,1441221704109383721),(1601,175926222905385),(1602,14906410421716555104297),(1609,9076870067985173766183),(1612,140203236565158),(1614,9076870068535266394247),(1615,68723839320117),(1618,227056064061481),(1629,1261037035473543173),(1630,7305658333200229924999),(1631,140203236565190),(1632,1711436585126035507),(1636,129757876101316),(1644,140200551743650),(1645,56630687506452),(1646,14905446628856040955950),(1649,102266461036706),(1650,22951944199),(1652,1441187617906696221),(1654,11363649248705133297709),(1658,123314344747334449559617602),(1660,9187307307257403064453),(1662,136349105725449),(1663,136349710737540),(1664,9076843046387410395302),(1665,136354543165644),(1666,9408979010358152020125),(1667,1116984526607818884),(1668,1139548160047980764),(1672,9482747976646218530880),(1676,1148554259522642124),(1685,11437260564271391096836),(1686,32988905807892),(1689,2150098845719558013830939430526982),(1692,5838675975),(1693,136904834859108),(1695,436893147071717396),(1696,188023401275399),(1698,1139547607807819828),(1699,17249050688),(1700,837764099563708551),(1701,238052790771765),(1712,227062506512466),(1713,614084758006532751171349880980),(1715,170982581944382),(1717,512560070679870683213390626860),(1723,1481744757457436759),(1724,9445872497402972487837),(1725,153933305774097),(1726,32988905840665),(1733,139103120875677),(1739,136354475475031),(1741,9445602264933595472032),(1742,8117414157133615865989),(1746,391846156487041044),(1747,69824827367477),(1750,1130524462682316933),(1752,139103053660188),(1753,14905446628856040898589),(1762,105006917427220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc348845d01fd 0x12342a084e70e42 0x1e4441c885d00d6 0x216c26d86350d12) (w 0xb8c1708181000a 0xb8e17887b105de 0xd6c33182090865 0xbbe31a8005179a)) (q (w 0x32ec33586b50e81 0xbbc42c82e30196 0x71c222879105c2 0xb8e3448635069a) (w 0xb8c34481b70f21 0xf74210885885df 0x1442d8b29094a 0xbbc1718689038e))) (q (q (w 0x15342dc806285c7 0xb8c0bc8c7b05df 0x342171c445038e 0x215c344879105de) (w 0x111417181c708de 0x1ac527805a85df 0x129432587b086b7 0x192433886cf00ae)) (q (w 0x5e402d835b0d1e 0xb8c068806305de 0x216c41c885d038e 0x215c3448791000a) (w 0xb84466405788de 0xf92171c0bf052e 0x255428282cb0ac6 0x1cac24b8c551342)))) (q (q (q (w 0x1b4435e875f0e3e 0x136c19982e31122 0xb8e22786068597 0x3f2177c5ab07d2) (w 0x1b342b4866d00a6 0xb8418e8c5504a6 0x216416581a705de 0xc340c985b11252)) (q (w 0x18d43e98839003a 0x17c002885b0a5e 0x5e4344879100ae 0xcc01a8aec8597) (w 0x181c4788209034a 0x1417086b5125a 0x17c297834d0c6a 0x2432104c2cb00ae))) (q (q (w 0x9cc47888650666 0x180c38e8c5686b7 0xd41428aed0d5e 0x21640d284db0066) (w 0x9cc31a800510b6 0xb2c104835b0422 0x193c49e403382f2 0x18d4019803596e2)) (q (w 0x2192019c05700be 0x25343658a2318aa 0x2ca4597828b034b 0xcc25284a10926) (w 0x1a240bc82cb0412 0x2ca40d282868067 0x12943448273051e 0x82624984a1165e))))) (q (q (q (q (w 0x82400e86190619 0x17c2978635089e 0x1bca104c03300ae 0x338c1e181db0372) (w 0xb40f9857d0b62 0x18d43e9801d061a 0x33e4191402d8a5e 0x2fc59481a7101a)) (q (w 0x154c170803b12da 0x16bc49488e90c0e 0x1f4c60f87e50b56 0x9cc344852f0c6a) (w 0x17c0198209005a 0x2de201dc5cf00ae 0x28c2bb823b0656 0x11041bf81330372))) (q (q (w 0x1f4c0f782530172 0xb4139800509be 0xec28685530066 0x18d4301805700be) (w 0x10fc13c40a38412 0xb4414385bf034a 0x1f4c19181f71652 0x137c01d82730d12)) (q (w 0x17c019802d000a 0x15542a9860700ae 0x69610486350c06 0x90c0d6c1ad10c9) (w 0x4cc2bb89d10812 0x28c00482810b7e 0x154c0d281ef04a6 0x1426f87d30c06)))) (q (q (q (w 0x9cc31a852f0076 0x17c0198209005a 0x17940d6400980ae 0x82401682730012) (w 0x2602b805f0066 0x337432980c3117d 0x21946bc8333043e 0xb8417888f10f62)) (q (w 0xd442c800903e2 0x8240168273157a 0x1f4c41c885d0066 0x17c002885b0c6a) (w 0x26344879100ae 0x181c2d58bc10159 0x1a243c886750c6a 0x6da016c009104e))) (q (q (w 0x2f02019c05f18f6 0xc6c59480330506 0x1f9401682e102fa 0x1e4400488270cea) (w 0x5f41d8402d8d12 0x2f042d8844f0506 0x209c34487910cea 0xca01ac02d0012)) (q (w 0x5f43008b290176 0x19d4291863505c2 0xd40168009104e 0x1e42019c6890f22) (w 0x2b201dc6890cca 0x18d4019803b05de 0x1a243c88009104e 0x2601684a5006a)))))) (q (q (q (q (q (w 0xa72016c1e300bd 0x5f414b403380c2 0xee2dd8296806b 0xa6202bc19300bd) (w 0x2b606980a384fe 0x112a05dc30501bd 0x34e52d8401173a 0x224c0308a6d0f75)) (q (w 0x8fa06fc89502fa 0x64e15681570fce 0x220428d85890a2d 0x42c29f80450086) (w 0xcac67f884d0c26 0x98c1bc83650176 0x174c293827d05b6 0x118c2e181570fce))) (q (q (w 0x176c34982ad0076 0xee44a81931126 0x55c2e181710f99 0x16dc14b403b8076) (w 0xee239803a8177 0xbb413182ad127d 0x37a0b8ca990076 0x5c42388c2d08e6)) (q (w 0x37c43741718076 0x5c401d84710c66 0x1c402f403b88e6 0xee070803a80e3) (w 0x1ba206fc1af13ad 0x1443741718d46 0xe4c0d388a08327 0x23720d2c5110a26)))) (q (q (q (w 0x99410e41ad9ace 0x44406a812e836f 0x78e2f2891281ab 0xdea0f9c46f1099) (w 0x2132104c6f317d2 0x2e4c1bd421188e6 0x824002836e8487 0x19c39f4279909a)) (q (w 0x2c1c02981dd04d6 0x17c297824302e6 0x5ce1bd87e704f2 0x1bd41218be10411) (w 0x5cc1bd87e7000a 0x82615c8b6482e7 0x5cc27c805d0de5 0x288c1ec424398be))) (q (q (w 0x5d62e0864d02ea 0x5d413cc4490de1 0x1bcc3f380050dea 0x5d637787cb17d2) (w 0x5d4426852f0411 0x826252880a82eb 0x5d637781750485 0x29f2121c3450f89)) (q (w 0x74a140c6ef02ea 0x11a422a86f30902 0x1d1c1e8837f02e6 0x5d41e483cf07aa) (w 0x74e37781870e26 0x1bcc02e82ef0ba9 0x3ac0be866308d2 0x3d43a3828103a6))))) (q (q (q (q (w 0xf241ea83cf02e6 0x74e377863b02ea 0xf3c0e98211187d 0x74e0ba83c907aa) (w 0x9e629784d304f1 0x17403185290951 0x74c376846f04f2 0x1d1c31a840b07a2)) (q (w 0x5d41e483cf07aa 0xc3c05c405d8dde 0x36c42f285c11642 0x112446986f10032) (w 0xe043a383d100ba 0xf541e7837f02e6 0x1bb437781750792 0x31b4108870903a6))) (q (q (w 0x17c15c8bc080bb 0x2e60028d1080c7 0x5aa0bac40908f1 0x18c4258416b8a6e) (w 0x9e65b7865683a7 0x72a140c3c71475 0x56c21341cb885e 0xa0e1a186d882b7)) (q (w 0xb1a024c5710091 0x2c02642858b92 0xa3e2998548809b 0x2042156c53511ed) (w 0x205c09442c78666 0x40e11281028253 0x14c2165c0610cfd 0x2c39a42d182b2)))) (q (q (q (w 0xbbe31386a685b7 0x1e8a186c1e706c5 0x14bc02f430f86c2 0x97612e805e8687) (w 0x17a12fc25f00bd 0x93c02f418d831a 0x99e133805e849f 0x17a134c26900bd)) (q (w 0x14ac02f435b8a5a 0xd8e290805e86c3 0x17a1b7c52500bd 0xaac02f42b98572) (w 0x9ae135805e8557 0x17a129c25300bd 0x1e402f425184a2 0x1de03b805e80f3))) (q (q (w 0x17a03ac07500bd 0x64402f406f80de 0x6e60dc805e8323 0x17a0ddc1bb00bd) (w 0x63c02f41bd837a 0x6560ca805e831f 0x17a0ebc1d700bd 0x76c02f401d803a)) (q (w 0x7660ec805e83b7 0x17a0f0c1e100bd 0x71c0e1405f83ba 0x7760e38a2c8387) (w 0x6720d0c1c70341 0x71c0d1419d838e 0xb160e382c48347 0xb0a03ec1c700f9))))))) (q (q (q (q (q (q (w 0x71c15f42c3838e 0xafe02b84f6838f 0x13cc27b82150339 0xde615b87e0833b) (w 0xafa118c23103b9 0x14a40ce437b86c2 0x145da86f4833b 0xae40ce817086ff)) (q (w 0x58c563836d05c2 0x228c39f832b04da 0x1bfc385875f16a6 0x7d400c837f1166) (w 0xe040b9805d0bb6 0x1bcc00286f50c82 0xae42eb401998be 0x22e40b1c6410686))) (q (q (w 0x1bd400c86f10b82 0x1bcc376884d000a 0x660f9871318be 0x230a0b8c5c118d1) (w 0x1cdc20f84870a8e 0x289c32a8653078a 0x2f2c06580c3157a 0xdc41398b791a5a)) (q (w 0xbcc10887090d8e 0x1740f987130032 0x317c37980050dea 0x8540ed4019909a) (w 0x15840d3859313aa 0x19044188c4d033b 0x1bc422486ed04d2 0x741bd81710dd2)))) (q (q (q (w 0x17cc1c081730686 0x1437a801900ba 0x213400286f51172 0x165a02ec84d17f2) (w 0x7c14441738436 0x2eaa00fc0cb01f6 0x17bc23f41f38aa2 0x1e746be87ba83eb)) (q (w 0xd842ca421185e6 0x221c002887c842b 0xdfe155836686e3 0xe0600284730f2d) (w 0xec612f825303ed 0x1721e1cd471259 0x3600b8013001a 0x4e2a7838b09f5))) (q (q (w 0x135411c82370295 0x16542cd8581016e 0x9ac5d480eb016a 0x19c46bd877b0116) (w 0x20cc179828b0d62 0x2fc215879d078e 0x190c1b0859a802f 0x2d6215854f04d2)) (q (w 0x2d2057c255015d 0x220423388611172 0x9c13d40b788de 0x276452881d10362) (w 0x1ac1cd865f131e 0x2182013c6df13be 0x3ae2378467171a 0x15c5b180171125))))) (q (q (q (q (w 0x16cc6288179032a 0xd841fe8b5109f6 0xf2c1e3842b0a9e 0x11bc24c838b08e2) (w 0xa0200bc0eb016e 0xca00bc0170796 0x18a422a403381ce 0x3ae038805c816f)) (q (w 0x3b607780ed00b9 0xd8c26e8195146d 0x65629480128297 0x1720d8c25f0059) (w 0x52408881131a92 0x1a444d64113828a 0x21fc351834f0e5a 0x25120a2c1af16ba))) (q (q (w 0x163c30d41d185d6 0x1b0c3ac42378b16 0x16742fd42398656 0x9ee1a18c1e84ab) (w 0x2a7a0b8c34302e1 0x2a72145c3350aca 0x614273433593b2 0xbf42a287510a8a)) (q (w 0xe940e08b50869f 0x153406684dd0a3a 0x101c20841c18b96 0xf2e2e489c08793) (w 0x180c18e83ed0565 0xace2f2855303c6 0x10c0fb818d0059 0xc451243cf8372)))) (q (q (q (w 0x1294104854d0a1a 0x3243df831b17d6 0x16dc1714031817e 0x5f4155829d052a) (w 0xdbc0dd8d008413 0xc6e0be860485c7 0xd842a8825f0b35 0xd8402b84fa87a3)) (q (w 0x203c107822c87ab 0x22e4441420f8ada 0xf660b3849e845b 0x321eec3cf03b5) (w 0x9a457483ef084a 0xf962b684ab06de 0xdac2cb83290b01 0x7ce0c781f28653))) (q (q (w 0xfb62ad818f09e9 0xfbe03880770031 0x32055c0ab19b1 0x161456143fd9822) (w 0x1adc2d9828519b2 0xd8426082bf07aa 0xb403b805c857f 0x36c33b825307ba)) (q (w 0xac40568361123e 0x187400640ad80ae 0x101e318870501b7 0x172204c09d0019) (w 0x2e00a800b0022 0x32008c18d0361 0x30b43c940158976 0x1bec215800c8363)))))) (q (q (q (q (q (w 0x12bc5f185b3041e 0x32107c4ab0c62 0x271431382b3096e 0x10462e38b5a8567) (w 0x171c17185b31855 0x94c0dd81e08843 0x3cc65e442786de 0xeae1d581bd00de)) (q (w 0x240420883b10ad5 0x15b42e384b5142a 0x104631884ab06de 0xa6a219c5ed03ed) (w 0x1cca071c0e3151e 0x9f44ee443f85b2 0x32644f08230888b 0x117613989f68463))) (q (q (w 0x2b0223cc03b0f29 0x15d418e448d85d6 0x125e2e48bcd0566 0x231223cc4791055) (w 0x95649a828f04aa 0x198435f82f3044d 0x1cc1fe4227865a 0xbcc31143fd85b6)) (q (w 0x127e0338b608933 0x32007c127001d 0x27144f381278926 0x62249c5c90c9a) (w 0x1bc03a812d0222 0x9ac60884a30116 0xafe1c782be8033 0x17e02b836100bd)))) (q (q (q (w 0xe9c232804b0082 0x2c1b7820e8083 0x83e11384988097 0x3426e855d0865) (w 0x105c2fc809b120a 0x10f42e484650292 0xb6c15742278016 0x2ac11342db829e)) (q (w 0x17460580f308ca 0x1724200814f05b6 0x2c345833f087a 0x89e4828af88157) (w 0x2e220afc15f1821 0x102405842db86c2 0x9ac1d3c14f1822 0x55c11f440980f2))) (q (q (w 0x3215bc00b056e 0x30441d384178852 0x1c3c147443384d6 0x53c219449993ee) (w 0x62a254c0530867 0x185438187610442 0x1dea0c5c3330ace 0x8866bd80ff0952)) (q (w 0x12a620e856317b1 0x1cb43b08b111189 0x10243bd44ab8e2a 0xfb2204c41b0846) (w 0x153430488510b66 0xfb6005832310f2 0x17244f3864d0979 0x17840d644af8016))))) (q (q (q (q (w 0x127c4c944b18666 0xd5c2c1894b19da 0x1afc33086e30e22 0x2bac390871f0da6) (w 0x33f457b44b784e6 0x15dc10a842909a7 0xfb412984430e8e 0x12dc43c83610a9a)) (q (w 0x5bc1ed83e307ce 0x220425484b10d3e 0x212c44381210be6 0x2254199846b0f3a) (w 0x26ba0b7c481095e 0x62c38384cf08da 0xccc34f848f083a 0x1d1c58e84d28317))) (q (q (w 0xf6c1f1841f0886 0x17cc0b784b10316 0x225442588870242 0x11ac3ce8481095e) (w 0x33f42118b3e82df 0x11a40b742158ef6 0xf8e50d8c5482df 0x115c63988d30f75)) (q (w 0x1e720b7c46902de 0x27e411043e788d6 0x1b9c36e43ed80aa 0x136c4c383bb0bea) (w 0x10741cb822710f2 0x1bac21d838307fe 0x32c4c4865515f2 0x1a2c1f680c3017e)))) (q (q (q (w 0x221c22b8273157a 0x1eec24184871096 0x224c24583e71102 0x10ee44a848102de) (w 0x5e40ed81a71375 0x3f2236c27309da 0x10741cc8383077a 0x24d43298aed153a)) (q (w 0xcb439b8ae30d2e 0x30c236832b0662 0x9cc1f681f1017e 0x212c443834d0582) (w 0x1a2c1b780f51126 0x7dc0fc81f310f2 0x130450a84210762 0x17241f3843b0ada))) (q (q (w 0x120c2438481112a 0x5bc449848b0f76 0x5bc44983470016 0x7c61b184f482df) (w 0x5ba0f9c3471129 0xa043a3416f88d2 0x5ec3cd42c1874a 0x1c54396875504aa)) (q (w 0x26ec1078331065a 0x21e41608881035e 0x1ac179868b027e 0x26e40f988871096) (w 0x121c24184690f76 0x1a320bdc16f0916 0x221c0c541f3897e 0x224c25788951096)))))))) (q (q (q (q (q (q (q (w 0x2bc20c5c48102f6 0x22c21780bf0e86 0x60410a8723029e 0x110c03582c110f2) (w 0x114440c420f8016 0xb840a7808b0c2e 0x85458e800d041e 0x5bc24088810886)) (q (w 0x83e3dd817b1126 0xc8c42881a3036d 0x10bc40c874303e6 0x53c157808b0aa6) (w 0x120410a84bf155e 0x5bc3dd817b1126 0x120425741a38016 0x1f20dbc17b1126))) (q (q (w 0x15dc1d38419008a 0x207c12c80a50852 0x2c2218af1044e 0x3c4708952808b) (w 0x3c402e86690132 0x2fc07280d701fe 0x60459e400f81ea 0x2be4022838310f2)) (q (w 0x34fc20f818a808b 0x85402280bf001e 0x1eec44980f50902 0x68c0db889500d6) (w 0x3e0b7817b041e 0x2bec0bc80cd10f1 0x324178806b0e46 0x2254255832e808b)))) (q (q (q (w 0x19c433984af0da2 0x212c443806b01fe 0xbc406480451102 0x12040078489090a) (w 0x26e40bd889302de 0x119c437400f88d2 0x3e234800f008b 0x32052c06f00b9)) (q (w 0x54c0e986310d06 0xe5c1cf88d081cb 0x5be0058a7c81ff 0x2dca0bdc00f1066) (w 0x2ccc49a8cfd083a 0xa1c0c282e105d2 0x221c44886b10512 0x61613980c91096))) (q (q (w 0x19ac360894d0dad 0x33f43a38b0b07fe 0x182c59985e70aa6 0x32442588870c0e) (w 0x9d419e84e9043e 0xb844a4418b8016 0x120413980c90316 0x351c24284891066)) (q (w 0x5ec3dd886f001e 0xcf20bdc4690f3a 0x1fc4187836b0a1e 0x5a20c5c00b02a2) (w 0x68e69688bf05fa 0x230445d82031599 0x3f43358669129a 0x176c0d180c3153a))))) (q (q (q (q (w 0x23fc58041b784e6 0x1a640d141d3883a 0x176c55e81d3078a 0x6dc37541a384e6) (w 0xc0bb8696836f 0x238415082030282 0x1c2c33986611182 0x107426787150e1a)) (q (w 0x9cc2ed81a3036e 0x20c03a82d08007 0x68e00581511b3a 0x44451f81290259) (w 0x35e005815101ae 0x21bc42588870005 0x224c24184871126 0x172c605400390de))) (q (q (w 0x10bc04580ae8253 0x2e2a057c00b02a2 0x212c44381b7083a 0x224c00184870906) (w 0x11a4437879d02f6 0x14c0e58cfc8007 0x122c1e587ba836f 0x2254437817b1126)) (q (w 0x11a400788330006 0x5fa001c4670016 0x26e2007c6490dc2 0xe001817b81ea) (w 0x3c404180750819 0x99c0a8809d0292 0x3c406b805c82ff 0xb6c43c40d78346)))) (q (q (q (w 0x2ccc0c28a9b0052 0x108c38a877b0cce 0x19cc19c841b083e 0x9a407c88bf113e) (w 0x1eec064834d1a8e 0x3240018dc50016 0x271455640298f76 0xa444a85c902da)) (q (w 0xa6005834d1a8e 0x32401482451125 0x1e7443782730f76 0x5b60d3820c8053) (w 0x6160058a7d0051 0x320e5c96306e5 0x28420f9c4a3092a 0x83e3bd8cfd0846))) (q (q (w 0x51c24a809901ad 0x544557817f001a 0x128c05780d6828f 0x2bc6e28146815f) (w 0x35a0a3c003041e 0xa206bc00d092a 0x51e3ce886f028e 0x2c741d580af01ad)) (q (w 0xbf434b40af8ef6 0x2af44c4899905d6 0x35e2ed82730d72 0x35c4408387015d) (w 0x225442588870006 0x32c061800b0796 0x224c437879d028e 0x224a014c029030a)))))) (q (q (q (q (q (w 0x225426084930422 0x32441982f107c6 0xa4005879d0f76 0x13346a58714815f) (w 0x129425740d78006 0x19ac3458220828f 0x13320bfc2f30cb2 0x2b8c44041858006)) (q (w 0xcc42ec88bd0982 0x309424685fd0656 0x1b4c35f88c1188e 0x30c0c287150e1a) (w 0x224c179817f0196 0xc06b8895028e 0x21bc419884b110e 0x1e7401480af04e6))) (q (q (w 0x2be2e489028053 0x21bc3ce80030cf1 0x7da001c4670052 0x2c19e40298016) (w 0x51e00589c281af 0x200a0bfc00b0621 0x2c52e41858016 0x83e00589b683ef)) (q (w 0xc72110c00b1535 0x2c54542458016 0x966005828c84ab 0xdda131c00b04c5) (w 0x2c1c242678016 0xa360058b768513 0x1002157c00b1885 0x2c42842d18016)))) (q (q (q (w 0xba6005843885b7 0x112a188c00b088d 0x2c6bc431d8016 0xcbe00584e88647) (w 0x2bc219ec00b16d1 0x2c2be43638016 0xdde0058a9486d7 0x279a1c2c00b19b1)) (q (w 0x2c36a43978016 0xe7e00589848733 0x1fc21d3c00b154d 0x2c12b43ab8016) (w 0xc3e005830e84af 0x282142c00b0509 0x2c16b40a18016 0xdd6005837485af))) (q (q (w 0x8fa18fc00b063d 0x2c177423f8016 0xb2e00582ca85df 0x9821dec00b1a09) (w 0x2c06942618016 0xf2e0058c2081a7 0x2b2089c00b0225 0x2c1bc40ad8016)) (q (w 0xec600583b086f3 0xf3a1eec00b07b9 0x2c15943cf8016 0xf9e00584108567) (w 0xafa1f6c00b092d 0x5ec001400b8016 0x5ee31983788007 0x40e0d58103039d))))) (q (q (q (q (w 0x220a001c4690005 0x18e002882d00c6 0x6ae0ed85c50059 0xc15fc4c708e9) (w 0x100667e80f686f3 0x3692206c00308e9 0x34e451383c50d32 0x7c626e81f08823)) (q (w 0xc20cc18708e9 0x9dc45e44399066 0x504101801f09fe 0x23042ed8273054a) (w 0x56c194401f970e 0x33f419584810862 0x209448381cb0a82 0x1eec06482ff021a))) (q (q (w 0x190c44988950bb6 0x1e7445c826904e6 0x56e00188611102 0x2534607892306e5) (w 0x72e07d866b0cd2 0xca61e384251611 0x136c35f834f1179 0x6b443c8701066e)) (q (w 0x212c58480b5085a 0x1ae41398643110e 0xc43088b90bb6 0x2d63ce80c30196) (w 0x96c3978dad13e9 0x2d42158d030e8e 0xe6c67e81cb017e 0x21843ce88b904d2)))) (q (q (q (w 0x190c24e83290006 0x2d40db81ca835b 0x12740d684311612 0x1e7445c826902b6) (w 0xc43088810736 0x23b432188951126 0x10e4419837910de 0x6dc6818164816b)) (q (w 0x1a543ce415b99fa 0x1d1c0db88ac835b 0x1e740d687bb0d16 0x2a1c00188610736) (w 0x6de529874a835b 0x10e444981ad0169 0x166a05ac8331102 0x43467e85410862))) (q (q (w 0x4363ce8273104a 0xa840e88203178d 0x19ac334894d1182 0x72c10680fb073a) (w 0x4343dd849d02b6 0xc3218861110e 0x9a42ed879d04e6 0x444984fd06de)) (q (w 0x1eea07dc00310c2 0x1ac16188250756 0x62a086c79d04e6 0x56e1b782690296) (w 0xf640b2825b0e8d 0x62e321849d0652 0xc3c2cd821b0269 0x340c25682810856))))))) (q (q (q (q (q (q (w 0xeac24e815b0316 0x1e7405f80c90f76 0x190c00188610002 0x22520adc36f04d2) (w 0x4340ad83e501f6 0xc43080011126 0xde443788ed0c86 0x350205ac833016a)) (q (w 0x22f432986bd0dfe 0x1d2c35482030d36 0x9cc06580c30712 0x14ec19b83390bb6) (w 0x436195853a81f7 0x238437b822b0559 0xef20adc6690c8e 0x33f20c5c64d184e))) (q (q (w 0x1eea0d6c0530866 0x22043ce80b511ca 0xc43088930002 0x340c6c587468397) (w 0x27f4393889483a3 0x17642b088790c9a 0x10ac5b1859706c2 0x94c0e885530f82)) (q (w 0x126c0e583230652 0x4440840d0c72 0x22e400188611126 0x218444980011102) (w 0x1a2c07240018006 0xd1c44a80e5893a 0x72e05a8001081a 0x74605a82110001)))) (q (q (q (w 0x218405a853d0001 0x12d40e540018006 0x7442068001112a 0x1a645428c748003) (w 0x191c1d188b30e2a 0x3f445686690ce6 0x62e252818a816b 0xd14127822106d1)) (q (w 0x72e315893f02ae 0x204bc09d012d 0xcba0e8c833056e 0x14742c98571089a) (w 0x80e1cc854d1992 0x1c8458a83fb08b5 0x28c406286a90e02 0x5bc3dd820310f2))) (q (q (w 0x221c42588b91102 0x10b2106c00310c2 0x22042f186bd0dfe 0x83444a82430423) (w 0xc4498d4703a2 0x68c67f420d9066 0x101452182ac8347 0x10b422f8a850456)) (q (w 0x22cc47086f70e22 0x122c4b2874b0ea6 0xc43088951096 0x1bac2a280208437) (w 0x17ec4518b0102d2 0x1bfc46086e10ebe 0xe6c21686f90dfa 0xc43088871096))))) (q (q (q (q (w 0x7dc54740218bb6 0x22041b78427005a 0x68c3bd84230042 0x22542408483090e) (w 0x1eec06e810b19fe 0x55c1348b9b0436 0x10b458a40218002 0x842fe874b1166)) (q (w 0x212c0858cff0036 0x176c001886102ae 0x86c3dd80dd112a 0x6e00082691736) (w 0x11540968317115d 0x860888441147e 0x108c01084811335 0x6c1f780790ef6))) (q (q (w 0x22542ed815701ba 0x9a45cd821b0f76 0x9a40bd401b8002 0x4473801a8223) (w 0x84200dc20d1066 0x6040cf412d8006 0xd142e388790c36 0x86c31984cb0ada)) (q (w 0x218413984ef1102 0xf8424c417b8006 0x1d2c354870b0bf6 0x229424388428303) (w 0x2a1422f8405055a 0xcdc0c088b30dee 0x9cc2ed853b0672 0xfcc1f585968303)))) (q (q (q (w 0x7cc3a38aed071a 0x171c30d80dd0d16 0x132c2b68345051a 0x60444a8633150e) (w 0x2204425817b0f76 0x2184000827309de 0x20cc106801b0006 0x5ee0e588928037)) (q (w 0xda41b6824f0441 0xfbc03c80208303 0x122c3dd80dd0216 0x8600081570902) (w 0x1a41cd8ca51789 0x1dec440819f8846 0x35c6cd41a3851a 0x5a20e5c275065e))) (q (q (w 0x2a14264895b083e 0x31438087150ec2 0x22e4440820310f2 0x5bc3dd88871096) (w 0xffc0018861112a 0xbec0e58481168a 0xb846a3816f0f76 0x20cc47381570036)) (q (w 0x33fc08940c58002 0x13146b187470122 0x212c195816907fe 0x14ec09a8895110e) (w 0xbf42408483090e 0xbfc3dd80dd1026 0x225426382e10002 0x2e12048c00310c2)))))) (q (q (q (q (q (w 0x14ec19c8a27114a 0x5be44a85db1172 0x5ba089c0d70225 0x224c17582fd0122) (w 0x239c0ab80c50123 0x218400d88330002 0x4f401040c58006 0x204c20484c90902)) (q (w 0x1c4417f87bb01ba 0xd9419588a30ebe 0x20cc134800102ae 0x224c062801b05c2) (w 0x242010c89503a2 0x20cc0008157047e 0x31400188610036 0x2aac09640218042))) (q (q (w 0x44738091984e 0x18344798aad03c6 0x84449801b05c2 0x314048817a818b) (w 0x23cc55681e30002 0x224c00d82e10c1a 0x68a048c0211066 0x5840888abb0f92)) (q (w 0x8404882ff0f76 0x20cc000800310c2 0x95a00dc01b05c2 0x8655d8a8703e6) (w 0x6c001810f10c1 0x2d4c4858a448123 0x3762528362818b 0xa43a382d312b1)))) (q (q (q (w 0xabc3b385af0c3e 0x19342f28b21072e 0x2ca087c62717be 0xcac30f408d811a) (w 0x43c2408b451362 0x43e313864d184e 0x43c449848b1731 0x218400d82f10122)) (q (w 0x189c41f410f8006 0x122c34089088223 0x30942838358825b 0x3394011413d85e6) (w 0x22cc02a899d1596 0x133c38a870b0cc2 0x407a868b0812 0xbcc08787bb0122))) (q (q (w 0x15600d800310c2 0x1b2c4a6845d13c9 0x55e1798273190a 0x289c36084871731) (w 0x221c4258157059e 0x62c449805505e6 0x244430810f0f76 0x25ba00dc01b0006)) (q (w 0x1b0449a87370bbe 0x6c253800080ab 0x6e1cd80de8003 0x604107831901ad) (w 0x1a5444140918572 0x11cc3d040df8f2e 0x55e2378000821f 0x20b2004c00910c5))))) (q (q (q (q (w 0x1a6467a41619172 0x22ac55e8a27114e 0x1e5a0b7c9e304e6 0x423980051416) (w 0x6dc0b5417b8d3a 0x9c366416b8a6a 0x60616b87b0804f 0x11bc42b82730a12)) (q (w 0x148c41388650576 0x62e00080030012 0x1d4041872f0865 0x241a3818a8107) (w 0x34b20d1c0030002 0x400481b785e6 0x1d1409e41cb8006 0x53c00c41d180ce))) (q (q (w 0x107400681d10ee2 0x120c07f83c507fe 0x1a2c05f885d090e 0x194c00480f51652) (w 0x72c34c80c30196 0x216c2378857157a 0x68c4328273000a 0xc41c818b0002)) (q (w 0x4f448587d081ff 0x10a42618a92827b 0x641be800d0ae6 0x1dc4219814f00de) (w 0x1a2c32980ff027a 0x2fc59480cb0186 0x215c1398abd0396 0x62c0d1886508de)))) (q (q (q (w 0x216c42e883901ea 0x40018009000a 0x71c28c88588033 0x2442e80f5027e) (w 0x21940c5834d0032 0x6600180010346 0x1eda07fc1e70355 0x18d46be813d8fb6)) (q (w 0x18c441882d0b56 0x62031c001000a 0x564048418b9156 0x18c1cd818a8123) (w 0x19c456418b8032 0xae416b41a38eca 0x1dac03380b48397 0x72c00c8829105e))) (q (q (w 0x32400082b50346 0x1ef205ac0190736 0x20aa0d1c1cb0122 0x183c4fe85d916e2) (w 0x1d7c195823b0ac2 0x236404d81a70e52 0x12944e686fd0dfe 0x20d43d5845f01ba)) (q (w 0x641cd80010346 0x32405f80b504d6 0x18e031818b016b 0x37631a86411069) (w 0x32405a813d1105 0x58c1b385ab1b8a 0xb8400282690572 0x18e00080dd00c6))))))))) (q (q (q (q (q (q (q (q (w 0x20b41cd80b51155 0x37400c800500c6 0x14c0b640638002 0xc401681db04e6) (w 0xae40b88897007a 0xc6000834304d2 0xcf205acd7d0f55 0x170405a813d97ea)) (q (w 0x1eaa05ac5e50002 0xe6c59084a5076e 0x5b417080b482db 0xc441a882d106e) (w 0x18c002801901ba 0x20745ff40318002 0xc2031c8b30dee 0x1eda018c00108de))) (q (q (w 0x400280df0396 0xd9a05ac5f301ea 0x2afa06ec2e1021a 0x17cc03180fb0e96) (w 0x6405a80dd1a5a 0x415c8269056a 0x1afc3af801e816b 0x1be437f86690d52)) (q (w 0x1ae422f80630e02 0x20b4417839b003f 0x642ed8005016a 0x2d60188001056a) (w 0x5c434a81cb0f7d 0x5ba06ec0010572 0x20bc00c80df8736 0x20a40008005105a)))) (q (q (q (w 0x2d401882b501ba 0x7e2ed801e816b 0x172052c0750149 0xe6c00f40838106) (w 0x14416882f1046 0x190400c88370002 0xc400080b50c5a 0x6200fc00108de)) (q (w 0x442018c01f1b4e 0x2c8205ac32b186e 0xf343db82e1094a 0x31fc32680b50d0a) (w 0x40028883110a 0x7c00c8cdb016b 0x2dc42d98c0c81bb 0x33b452986a881f7))) (q (q (w 0xf3439b80fb10f6 0x194c39d8cdd0abe 0xaa455e8a270d32 0xf443987bf094a) (w 0x41a18897111e 0x64472839b04e6 0x3ee06180cb003e 0xf341958a2301b5)) (q (w 0x36e00087b919ba 0x15d4129802513a1 0x2af432980db067a 0xe6c13983430552) (w 0x400f801911ca 0x1eca012c64d0bca 0x23942f28025027a 0x1df2012c01f0032))))) (q (q (q (q (w 0x22b402980670866 0x943de839b0d16 0x37406580c301f6 0xc405a88e5056a) (w 0x372012c01f0032 0xad401285c101f6 0x7c0008031016a 0x223c06f8872804b)) (q (w 0x1042061c2b5110a 0x1a2c111800d07b6 0x4002887d0f6e 0x5ac06f40db8032) (w 0x327c19580db0736 0x6415a834d1796 0x36e064801f05e6 0x14c03384330ee5))) (q (q (w 0x3243d9868b115a 0x6dc06d88690736 0x400280190186 0x7e0188025003e) (w 0x30ec1cf8573024d 0x7a012c64d0b82 0x30c4f9401f82ae 0x18fc31680050062)) (q (w 0x7e00c8001003e 0x28e40658b150cd1 0x4002887d0cf6 0x22e400c82b5003e) (w 0x21a2018c019003e 0x30dc01240c388de 0x32064c0050c9a 0x5e469d88750026)))) (q (q (q (w 0xcac5188a870c3a 0x4ec46e81e515ce 0x19a44a688bb08ba 0x20b443e801f0cd6) (w 0x2e400c8c7f110a 0x400282730062 0x2e4064822d1472 0x7c0008005110a)) (q (w 0x28ca05cc0190062 0x2e2064c00d120a 0x2e600f80191172 0x2d428c813f10e9) (w 0x4002887d110a 0x2e41a681c70062 0x6445c80f5003e 0x1aac2c94019803e))) (q (q (w 0x79c13285510112 0x400c8380803f 0x22639c8bac8063 0x640008641163d) (w 0x1d8c21188a6816b 0x2bfc47d839b0122 0x11cc3c581cb0f02 0xc4000810f016a)) (q (w 0x24600180190d3a 0x9cc14380231339 0x11cc6d387a08047 0x6434e80910002) (w 0x640bd40918006 0x1e5a048c0910006 0x243c0b840b584de 0x9451180148173)))))) (q (q (q (q (q (w 0x56000862d0c9a 0x13642b08d770775 0x13ec27a85930706 0xf440c785510836) (w 0x140a065c25f0736 0x75c2c9899d0ac2 0x4c2a784d902f2 0x32c1e5800d0192)) (q (w 0x18b400180190d3a 0x32e00081710686 0x8c1958b7504ed 0x158435f86610546) (w 0x2efc38086f9036a 0x1704316845f189a 0x6434e839b0002 0x1e5426d82730006))) (q (q (w 0x1e0434582f30196 0x2e400a879f025a 0xc34e83810736 0x24400c800108e6) (w 0x20540bc8194802b 0x1f2417086a3133a 0x67c65287630d52 0x2a1c1a2861d001a)) (q (w 0x41c085c10c5a 0x643c580030d3a 0x122c21187f68047 0x5643c0898b0ec6) (w 0x8a05cc39b0756 0x54000809108e6 0x71c28c87948047 0x6434e8001028a)))) (q (q (q (w 0x244239834d0006 0xc400a80230002 0x600080190b0e 0xc2418c80d704c1) (w 0x148c4324003841e 0x66140800c802b 0x30f433383250d81 0xc616e81f48047)) (q (w 0x15e2048c4a1024d 0x32e3188aa10462 0x39206dc09900b9 0x140430840dd896a) (w 0x204c30b800c81bf 0xac41908c0c81cb 0x3ee000805706c2 0x3074122893b0121))) (q (q (w 0x2fc2086c627179a 0x3ea087c0010616 0x2c1a07dc00101c2 0x3542d58571193a) (w 0x129418582db029a 0x320206ac001021e 0xb9438a88a50da6 0x7b426683ff05ea)) (q (w 0x44624080911362 0x1b24372859f1ac1 0x31544668b3b0ae2 0x419982e1048a) (w 0xbd41728d6a824f 0x1d1c0148489090a 0x179c2f489a91676 0x44409386090bb2))))) (q (q (q (q (w 0x33241c580d50f76 0x147426e8207019a 0x153407a85f11102 0x3ec13783710666) (w 0x225206ac4730002 0x406a8473021a 0x11c461640d58d12 0x11cc41940d581aa)) (q (w 0xec5a1846b01aa 0x422240d58002 0xdec482802901f7 0x137410383a505c6) (w 0x172086c0010b96 0xb402182010146 0xd8413485a703b6 0x28e00082ab00ae))) (q (q (w 0xa6a093c63b0411 0x4ee000860908a6 0x94c0dc806f00bd 0x40e0413d8002) (w 0x49e0008126827f 0x77a0a2c4691125 0x19b43888955187a 0x1b3436880c111c2)) (q (w 0xb841a983e30d92 0x12a4087813b0f76 0x303444085b30b76 0x15341b0810d07aa) (w 0x15c44388330666 0xfb444a8001056a 0x5144dc800108d2 0x402b81268277)))) (q (q (q (w 0x11a402281450276 0x4ee0358302824f 0xfb444a89b91066 0x49c0a2813f1102) (w 0x1192093c4690002 0x15dc2cb817501e2 0x15ec08281990052 0x2442d585b30792)) (q (w 0xf0c3d6831b125e 0x10f42a68d470732 0x514000817d069a 0x2202082c469024e) (w 0x402b8449019a 0x336449810510c2 0x49e08280d5057d 0x49c437849b1839))) (q (q (w 0x20cc44980cd112a 0x22040138358819b 0x1e242cb851d047a 0x85c48284250aee) (w 0xdac17085b50bce 0x153431c8c1b1a12 0x3543ce884b09c2 0x334419810510c2)) (q (w 0x224c093886f0936 0x35444984190002 0x146444b4027820a 0x7400288830892) (w 0x28c41a40cd8002 0x9c0828009019a 0x41411680088147 0x28e0518027000a))))))) (q (q (q (q (q (q (w 0x41ad801d11bd 0x24c137878a819b 0x1e5c31a85290112 0x2400080cd000a) (w 0x414051802701aa 0xbbc20a8090824f 0x14a45e68c1d004a 0x9631285c10a9a)) (q (w 0x9c06a81270f42 0x33401340d58146 0x29d46a241278146 0x18d429480890126) (w 0x2406a81270002 0x2260518027020a 0x140668025164d 0x9c00480a30112))) (q (q (w 0x17741934025820a 0x9e0008361015a 0x2262ed83331675 0x1e72051c001063d) (w 0x435640ad8076 0x35629e8024819b 0x5e414d41059066 0x414349412784e2)) (q (w 0x9fc05e41058f3a 0x12cc2568018817b 0x403080e48033 0x40568104827f) (w 0xa7413e8026815b 0x15c15883d70642 0xec07080250be6 0x57c20b40278002)))) (q (q (q (w 0x33402e806d01a6 0x38416883fd01da 0x34e000868b029a 0x4166078c93054d) (w 0x108c03482490035 0x34c09687ba8037 0x22541cd801b0ef6 0x516000803b1066)) (q (w 0x55e000819b146d 0x52406681070edd 0x2a940ab8cff109a 0x2a8428e840f0826) (w 0x32fc4f082310b8e 0x940a2888109ba 0x30b444a803b01c2 0x31cc238800108ae))) (q (q (w 0x9e3ce80ad004e 0x1741c78075023d 0x53c00f8029027a 0x15c073833f0cee) (w 0xa6200fc00106c2 0xca03ac27f01b2 0x1772019c0010556 0x7c67e40ad8b76)) (q (w 0x9c306810d01fa 0xd445d1401f8f76 0x1c5414589551606 0x19cc46088e10da2) (w 0x7c33586690ce2 0x74c1998887056a 0x9408688810bb6 0xd34199864512de))))) (q (q (q (q (w 0x942ed860d0be6 0xaf403d401f90de 0xf3c11980f1155e 0x169c01681ef0682) (w 0xaac13481ab03b6 0x9c07a801f1066 0x43402b83610026 0x1043a3401f8002)) (q (w 0xcfc005868b109a 0x1eec07386770762 0x4c25e85c9087a 0x106000805706c2) (w 0x21340e288b50ca1 0x2c0788465009e 0x1724086843d0be6 0x15c1b08013097a))) (q (q (w 0x40128121069a 0x33f4135805e8017 0x2c07e800100a6 0xa3a005c0270082) (w 0xd4c587832d0662 0x230436887150bfe 0x19ac3388673007e 0x10424582f90016)) (q (w 0x952005c02509c2 0x20cc155826901fe 0x22542e484bd0016 0xd84009810d003e) (w 0x119c000886f00ae 0x3d46cb400b90c2 0x106013800b003f 0x76a027c00100e9)))) (q (q (q (w 0x9a42d3802d1a0e 0x15c155804f06c2 0x204c0d6405f8002 0x19a41a980fd05c2) (w 0xccc60781530d92 0x225203ac00101ce 0xa203ac07501ba 0x16b44d3811d0bba)) (q (w 0x2f7c24881330e8e 0x18c468c8705080e 0x41958333112a 0x1d459b822e80f7) (w 0x2c012839b00eb 0x15c009807b004e 0x3fe000804106c2 0x6f414d85b10a2d))) (q (q (w 0x19443dd884d01ce 0x22641c982e105f2 0x52c2a0800100ea 0x3fc44084dd03e2) (w 0x941b0801300f6 0x104013800b00ae 0x26ac19a400b8002 0x1f5c07c86971a56)) (q (w 0x8bc33482f701fa 0xe6c06382b5181e 0x2c02f88328027 0xa40df805c8017) (w 0x89c09780fb022e 0x81c073806103e6 0xe9426e851d02ae 0x13a020c0010b96)))))) (q (q (q (q (q (w 0x327411a884d09e2 0x2e7c01485711a02 0xb040f985a701f6 0xe942e582070a3a) (w 0x191409d888109ba 0x39c01285f30c1a 0x2c1a682c508ce 0x17e000802701ea)) (q (w 0x2ac3bd824916cd 0x2c03581af0982 0x402f8895004e 0x8c42f5846080eb) (w 0x22041608cbf0ada 0x2c02f889500ea 0xa94093805a80bf 0x19a433788bb0c92))) (q (q (w 0x44a03ac001035e 0x10a40f58ae501e2 0x185c09f8aaf013a 0x1d4427877b04da) (w 0x1eec03080e702a2 0x54402040758002 0x17c41980751102 0x10601387bb0016)) (q (w 0x11c2ff8b0f1699 0x19cc01f88c10e2a 0xbe407e8a130cd6 0x6bc245806b110e) (w 0x108c352824c807f 0x73c268802303f6 0x192438a810300b6 0x19bc339895111c2)))) (q (q (q (w 0x6bc03582b50cd2 0x11e245806b01fa 0x3448285b30ab9 0x2a1c05782850c3a) (w 0x431985c9068a 0xfc4198047112a 0x104443802509c2 0x17201fc00b004e)) (q (w 0x302c23282e9017a 0xb040ab84b901e2 0x172c26e843d0a3a 0x218401f88810002) (w 0x145201fc861008a 0x10603e80430752 0x16e22b80f5057d 0x82a02fc027007e))) (q (q (w 0x3f45e186690ac2 0x13c45fe40758666 0x16c430c845504b2 0x428e80e70b5e) (w 0x144c52d81dc80f7 0x1065158c9d0082 0x15c42b7817f01c9 0x1dec218807b0082)) (q (w 0xccc162806502a6 0x127407380f5069a 0x225426e851d02ae 0x17c43784570196) (w 0x9c01f88b91102 0x32020c0010016 0x5942cc847d0ade 0x4d404a826d0862))))) (q (q (q (q (w 0x190c03081670772 0x14740ab80411066 0x22e444084dd040e 0x5c24e800b007e) (w 0x4073805f10de 0x17e2ed80748083 0x12203ac48b07bd 0x474426802904c6)) (q (w 0x12443a3847f0236 0x6426e851d02ae 0x16bc2d5820701ae 0xea437240498002) (w 0xb7c08c82a5109a 0x15041af82631982 0x135c2c885990902 0x16c402484250ade))) (q (q (w 0x190c26e81570b56 0x21bc00c831f11da 0x20cc10380d700ea 0x1043dd851d00be) (w 0x1ac01f88b91102 0x230401280270016 0x433488bb0cd6 0x4cc01887468093)) (q (w 0x15c42b780290922 0x22ec4598049034a 0x6410384dd0cd2 0x1eec28e807510de) (w 0x2c45c88810082 0x660008025007e 0x1dec21882cb1665 0x21bc3218019109e)))) (q (q (q (w 0x20cc10380d700ea 0x1043dd851d00be 0x1ac01f88b91102 0x401280270016) (w 0x147403a886f002e 0x22e444080410f76 0x5e012803f0016 0xb14174876f1549)) (q (w 0x171c4f08cbf0462 0x3d400b88950996 0xfc45c888108ae 0x4020800b004e) (w 0x169c021805c8017 0xd84134802d03b6 0x5e0008057009e 0x6600080e7087d))) (q (q (w 0x2a013cc710015 0x224432402d88d2 0x2c00e802502e2 0xd6c18a82e10002) (w 0xb40058057003a 0x2b400c40318002 0x66000800b0a52 0xf2c55185b30191)) (q (w 0x18b43458019063a 0x20ea00cc0010016 0x9941c1859b0836 0xfe00085510d6e) (w 0x10bc2a782290a71 0xe141e5861d165e 0x122c0ea8771007e 0x18b400c87b107e2)))))))) (q (q (q (q (q (q (w 0x2c012834d0a52 0x1ac09d88651252 0x216c23788570062 0x9c0058005005a) (w 0x7400b88268063 0xfe000800b08d2 0x11bc42b80470301 0x216c41380150126)) (q (w 0x9401f802d10ba 0xc4013800b000a 0x93c1ee40278002 0xf72016c2ed030a) (w 0x40bf830704a6 0x9ac48e8b228063 0x1efc45a81ab047a 0x17cc0b888730062))) (q (q (w 0x11bc18a8005004a 0x15c027805d069a 0x2c00e835b0b4e 0xb8401382c70002) (w 0x741ad8057062a 0x2d201fc0010016 0x354013404188e6 0x11cc45c87968087)) (q (w 0xfc0058005004e 0x9c45c803e808f 0x1b0452687b68093 0x1b4438a8b0f0032) (w 0x3f45e586710ce6 0xdc4434806b151a 0x2c9c2e0846f0092 0x2c00282b5004a)))) (q (q (q (w 0x9c0238043007e 0x7400b878a8033 0x22e4000800b08e6 0x2c00c8381004e) (w 0x18c1d787aa807f 0x20dc02e83150062 0x5c402785a7105a 0x9402b801d002e)) (q (w 0x14a40138019000a 0x1dda00bc0010016 0x24c32087e906ea 0x1400b88b9105a) (w 0x9c01f80190016 0x22e401340178002 0x1740168828804b 0x13c18a85a708de))) (q (q (w 0x2c02b801d06b6 0x6400b80250002 0x2c00280170186 0x2e2c20f815a8017) (w 0x25ea00bcbcb1472 0x8c52640198916 0x9e3698711004b 0x1a41248b810fa1)) (q (w 0x1b242d08926805b 0xc617c896f06a6 0x65a01fc00105b1 0x414a40438002) (w 0x1260008298808f 0x24a02bc001052d 0x4182405f8002 0x1d6000829a80c7))))) (q (q (q (q (w 0x39a03dc0010539 0x406c407d8002 0x24e00080e88113 0x9f204ac00104fd) (w 0x414940ab8002 0x2be000817c815b 0x24aa05ac0010615 0x40bf40bd8002)) (q (w 0x32600081848187 0x912065c0010625 0x419f40d58002 0x396000834a81b3) (w 0xd72073c0010675 0x406840e98002 0x3c6000825881a3 0xa2207dc00104cd))) (q (q (w 0x409b40ff8002 0x41e00083e88207 0x3512086c0010815 0x418841138002) (w 0x46e00088f8822f 0x118a08ec0010639 0x423b411f8002 0x49e00085cc8243)) (q (w 0x174a097c0010ba1 0x42fb41338002 0x4ee000862e826f 0x13aa09ec00104f1) (w 0x4070413f8002 0x28600080a081c3 0x247a0a4c00106e9 0x4030414b8002)))) (q (q (q (w 0x55e000861880c3 0xea00ec0010039 0x4158403b8002 0x57e00082aa82b7) (w 0x2ea01ac0010069 0x40c840bb8002 0x5ae000818c82cb 0x420b6c00106fd)) (q (w 0x41ee40118002 0x2de00080b682df 0xf3a0bac0010311 0x423c417b8002) (w 0x5fe00082b282fb 0x1d2000c00101c5 0x57c05140e382f2 0x5e645c88608147))) (q (q (w 0xa20c0c06100ad 0x291c44941858156 0x62e04a805c8313 0x1bc0a181150865) (w 0x1be0a780f30132 0x1afc3888ad716f5 0x7f445187610ebe 0x221c4d083531606)) (q (w 0x176c1998b310666 0x39c0a7821481e7 0x2c449843d094a 0x2ad424f80fc822b) (w 0x7f435f86731296 0x63619983531342 0x1af4448817509cd 0x152c5628ab50b3a)))))) (q (q (q (q (w 0x30f433e87311b66 0x63438a87210046 0xccc1a989a103fa 0x224409184cc8047) (w 0x1eec011875f0e22 0x3cc43c8887022a 0x2c199835305c2 0x224c05a81148047)) (q (w 0x1c440bb8aee822b 0x48c08a87ba8247 0x1b4445d866d1296 0x3cc01186c90d9a) (w 0x34415a88870666 0x8e430800b18e6 0x20ca079c4a501cd 0x2d407940238046))) (q (q (w 0x1bc04140f38016 0x21ba037c0d900fa 0x24c02e40238046 0x59402440838112) (w 0x252c09140898126 0x1b3436888bb0cda 0x1c3401241158d92 0x1dc07540258d96)) (q (w 0x2a407e40eb8216 0x1b2433484cf06ae 0x2a61998a0911ae 0x48e26788fd0281) (w 0x1840a880d706c9 0x9a431d816c82eb 0x59403d418d815e 0x4cc09b805d031f)))) (q (q (q (w 0x5ac1348174826f 0x6460b581aa82eb 0x24e02e8093031d 0xce0af81750065) (w 0x24a0bac07d0301 0x24bc02340938266 0x63406b816b0aaa 0x35e057815f0c76)) (q (w 0x1a6c0ac8ab10801 0xce42a2867306ca 0x50446387150656 0x221c4258b6d1146) (w 0xec3ce88790bb6 0x2c3a099c00b0916 0x4ca0a0c4e30692 0x2db438588e10072))) (q (w 0x266201cc15f0126 0x9a42ed803905c2 0x21bc01987bb0916 0x1e7443780d11126) (w 0x35c00580230076 0x21bc3ce80d10046 0x8e00580230076 0x3388d2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117414167029421940869),(1,1153060605781278865),(2,2040039),(4,136903559970902),(5,229),(6,14631420108),(7,8620633219990898017962821345943560),(8,1044936280230658088),(9,20771337624599242218907856589071523846),(10,117656200593472),(11,314474552673922235019875917849),(12,563003285574303773),(13,3800466176181140791313),(14,16711622696),(15,136354474942489),(16,9408708775684785545364),(17,136354475270230),(18,125732196386550512695451677),(19,1072185735226439616120154824733),(20,12483674284),(22,3579082717202250776593),(24,4612122903329531805725),(25,123159731757142),(26,1139516820946305172),(29,1581209),(30,17047003262),(31,12684992669),(32,75264118345289558313476120),(33,11611185285),(34,16644759648),(35,103366442500260),(36,101167016476820),(37,1148544913673740328),(38,7674683292164526555269),(39,12349374611),(42,170158797699029966205144363589583417737245),(43,103366442500244),(44,139103523578070),(45,136345952116761),(46,9798992004),(47,16711688377),(48,12953559197),(49,12953559213),(50,292768063391211537),(55,8191322730618393075752),(56,84121834545192),(58,103366039732372),(59,84121834528808),(60,84122371432488),(61,103366442385556),(62,1286293),(63,1032479775422553786822154231825),(64,15385147562957692182545),(65,1220742),(68,101167016222760),(70,62871706577759590912499848),(72,16980353230),(73,103366442139688),(74,1466515),(75,515045625780875495203341926532),(80,140204444229792),(81,15101075496),(82,80274080735272),(84,572010483352281105),(85,1532083),(86,12684927125),(87,16980123837),(90,16980091037),(91,990899682510405780),(92,348481215084801327390279948108701465124888),(93,138001327259796),(94,16644251797),(97,12685000861),(98,436884902009708561),(99,8389140539),(100,12953559214),(101,101167016550548),(102,86321730322579),(103,7261414630130764430353781572075586),(104,1026874047126118425),(105,140198269886609),(106,16980091054),(108,14429692051),(109,80274080784516),(110,17114603677),(111,115457101795687592563843111),(112,1253525),(113,103366039601189),(114,17114833069),(115,8412706204990915739805),(116,139104261480615),(117,55616491349509745386078248),(118,10268893316),(120,101167016558749),(121,139102315085981),(125,140200686059680),(127,140204712665279),(129,10335994003),(130,1022632173277614308812890234942),(131,136905775087764),(134,17181941917),(135,139105000063133),(136,5131996837608395100780575177646109),(137,139104932593728),(138,97020208170703069594755097),(139,140204712902876),(141,684616420914888728),(142,140199410892957),(143,135802304004244),(144,1139547610493452481),(145,69825498579003),(146,124531165755384482742116377),(147,103366442500249),(148,1040453574143393927),(149,936832844864520327),(150,4612122915424696803357),(151,120960373522585),(152,572025878662881309),(155,846777894008324120),(157,136905708339393),(158,139101174431921),(159,16980050077),(160,563005485335978061),(162,614064505547291389075485548585),(163,140204578291884),(164,140750441873553),(165,10537345173),(171,135802035404948),(173,12416393256),(175,12953526312),(176,1035933473250476073),(177,136905708019752),(178,11074052136),(180,314468809833471633322033012780),(181,11611185192),(182,9445602264933595480104),(183,70124560555203011552534568),(184,140204444155944),(185,77380550686331486395039885),(186,106115221569693),(187,1788082988123365394),(188,136353803984937),(189,70124560555203011753861160),(190,125351036977176),(191,1148557009711120599),(193,53332421566493),(194,12013912236),(195,16980385985),(196,16912449632),(197,12013584516),(198,139101174480936),(200,70126183868681498664476712),(201,15503982688),(206,5192920850440737541894245085151271),(208,1026915284114505769),(213,70126183868681498664402984),(216,15033171992),(220,96218475716648),(221,127005338427432),(222,127004801294376),(225,126455045472297),(228,4612235510913610252317),(230,32038674262801896899411984),(234,3579082717203525869585),(236,6789194543930004275240),(237,8560118009300832780328),(238,95668719894569),(240,8560118009300832550952),(249,14832746653),(255,1603336999258169389),(258,2251609936497299083896645445173292),(266,9150575970685123567641),(268,9335079406134445023319),(278,1135033558256771113),(279,391851654850789436),(283,9408965512754282086577),(284,631423777755140872549398274111),(296,97318524297256),(302,97318390079528),(308,12953460776),(309,11879456808),(311,572013783363887145),(317,1139547611432681512),(321,1148555360443310255),(322,140754602877100),(328,572010485164728385),(346,67),(354,1116998273120534569),(355,69824827367484),(358,176480005660701),(359,68725987041340),(362,572025878327337020),(390,5172638442649035714316601402818702),(417,16712015912),(426,3579028674008131797040),(439,15638257704),(440,876646),(443,1148553160547639473),(448,16710942744),(450,17114325164),(451,53332488167441),(456,125358017388676),(467,12483698833),(470,569517103203430547493825347719),(472,12483698728),(473,1135037413527888044),(474,188024743452742),(485,140754602811564),(489,47831306149908),(499,140203236532264),(504,7896071240446439505981),(507,16912449560),(516,74961444303672406843203624),(528,1148544913472086056),(531,1040432680737505320),(538,15101247574),(548,69825901289537),(556,1843286),(584,136354543149262),(595,16644251744),(625,1603350193599430733),(645,3579082725450198794288),(650,1071984270166769830),(670,69827377684545),(671,25703538775),(703,1148555360443424943),(705,1396172513696170031),(710,77682080885699778205286536),(724,1927607717301207090),(760,548888),(784,17046904958),(804,3481897),(806,17114833101),(814,56630687875110),(824,3514649),(825,3547417),(835,14362132566),(836,14362550358),(837,17114554525),(846,14362001432),(848,1843224),(861,262469585527588075255755751428),(863,3547447),(865,1148548762098712766),(866,119697677108564913964982318),(873,3547457),(880,3481929),(893,9408884439714182652111),(895,3514711),(898,140202833731774),(904,3514721),(908,3416421),(909,3121509),(926,107603732989098573951705156),(929,936844940499099788),(935,932333093527847048),(966,9445872504002122743953),(978,436899743067701265),(1000,193520556802065),(1012,6509764625),(1019,436899746759098376),(1030,8412706204991989383300),(1037,1860056472005304382),(1048,572025879535607895),(1063,18790686737),(1066,572025878663102526),(1094,69826371051585),(1105,210015244755006),(1106,4095636594410358423596),(1107,53332153073734),(1110,47833453633544),(1115,6912925703),(1116,6912925737),(1117,3383607),(1120,3416445),(1124,563017030409396301),(1130,47834258939921),(1131,23690469438),(1132,23019380798),(1136,3383679),(1162,210015244730433),(1178,262470492037476332793191841836),(1191,74357719601440902302081201),(1192,3383655),(1209,2629929),(1213,53332488675398),(1215,17047494782),(1216,53332153065480),(1225,1585447395251560456),(1232,175930383802416),(1251,136904230830166),(1256,9335174028461703037104),(1258,77380550686333686760472748),(1284,27717001281),(1290,1148553160883421371),(1291,1148553160883396798),(1296,117661570228358),(1308,18790817817),(1314,1441187618913329169),(1316,292766964349345812),(1317,1441220604597764125),(1321,1860047126156468294),(1324,153941627314184),(1325,936844940499099784),(1328,76169411036720840517574803),(1331,47832916762632),(1338,572004985794273305),(1346,22951977047),(1350,47834057613320),(1352,1612345298226176038),(1386,11252991316006586122306),(1391,14020088501504192159789),(1398,138003474841748),(1415,193522435891277),(1420,1477236207812550661),(1423,136902083084312),(1425,4612122911576070422557),(1427,1144040757645729833),(1433,1153027620231151761),(1437,572024227247931452),(1443,10920927390935567114248),(1447,631425590922509368908993396908),(1449,23623114769),(1468,35738289143858),(1469,871547570499917299768749309996),(1471,8523358256),(1474,572024230268117084),(1484,563003285909987388),(1487,120960977502356),(1492,140202833838225),(1503,495452590436966470),(1509,68725987041367),(1516,572017632325795902),(1519,140754602934447),(1520,56630687506440),(1521,1153061709118496990),(1527,1153061708313141438),(1537,572013784102264911),(1538,210015244755009),(1543,227054990180414),(1557,1148555359436914863),(1574,56631627538470),(1576,124809335308436),(1577,23623114829),(1587,16643702808),(1592,16710811672),(1593,704536),(1598,1134986279256858705),(1601,175926222905385),(1652,1441187617906696221),(1662,136349105725449),(1663,136349710737540),(1689,2150098845719558013830939430526982),(1739,136354475475031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15c138858316f5 0xb9c17b86bf0e22 0x2cec3b0875f05c2 0x217441c801d180a) (w 0xccc34380090bb6 0xcc413802300fa 0xfc424582d48073 0xcc41380090f62)) (q (w 0x8c4e380230072 0x19cc52c811e8073 0x13440e4871505c2 0x5243b8842300ce) (w 0x16c40ba87b10916 0x1a7400e864102c6 0x2442b85db0072 0x1e42004c0330046))) (q (q (w 0x215c004868901a2 0x21e2004c00b0066 0x56c3ce40238016 0xe609887ba8067) (w 0x35e00484491065 0x35401480ab024d 0x4c61b784270022 0x145445283ff1441)) (q (w 0x87c0dd8571048e 0x3540918bd906aa 0x1dec09b842305c2 0xdbc098821900e2) (w 0x115c41988810666 0x2c004803301ae 0x3c206ac3f70f3a 0xdbc2138011030a)))) (q (q (q (w 0x1e45a9877a8247 0x1d7c38880390246 0x1e744198881180a 0xe606b803301aa) (w 0x314c542840315a9 0x235c46c84cf0496 0xb1c05481fd044a 0x20cc5bf888d0666)) (q (w 0x2401c82b5110e 0x3d46cb80088073 0x3a405681da80f3 0x9ac3c689d1101a) (w 0x120420d87630c0e 0x1c2c26684cf16a6 0xccc04487971036 0x16ac2d785b108e6))) (q (q (w 0xd0c13d86350226 0x2c00e8009000a 0x220a054c03907ee 0x492056c8350892) (w 0x28243db887d022a 0x44c22482910666 0x4fc00482b5000a 0x1400480a9015a)) (q (w 0x1e5a054c039003a 0x2460284730a7e 0x2a401c8b1f000a 0xa7c35d85a8815b) (w 0x1d7c2718b191146 0x1bf437f87190dc2 0x300c22f81b50df2 0x20b426d839b189a))))) (q (q (q (q (w 0x2b429e882b105e 0x176c01c80050012 0xe600582b50152 0x682054c39b0259) (w 0x43c03a80010aaa 0x129407985b50b7a 0x38a056c00b016a 0x150409784e70b7a)) (q (w 0x167439e86090706 0x53405640b58bb2 0x2d41708b78815b 0x9438c83330b42) (w 0x1d84013875e804b 0x1eec0888025122a 0x221c199826f015a 0x2c00480bd10f2))) (q (q (w 0x17c41fb88330f3a 0x22012c0790072 0x9601288330a7a 0x22013c0cb0341) (w 0x9400280390082 0x10453a80088083 0x6bc62640418072 0x24020816080f3)) (q (w 0x9601280050072 0x81201cc03b0f39 0x2e144bd82c90602 0x60c5cc88c910aa) (w 0x365a020c5db0916 0x2b601280090076 0x1c2c5a980030ec5 0x4f41b3832b1036)))) (q (q (q (w 0xe0402f803b015e 0x79c0c8403b8c82 0x1e4134834313aa 0xec1fb88310ac2) (w 0x5f41c0805f000a 0xee0058641069a 0x2bc090844f020d 0xd203cc1630686)) (q (w 0xd602f8121089e 0xe6c0a48c7d114d 0xd0c2d880351106 0x17c002864102c6) (w 0x18dc0018776806b 0xd411688b90fd2 0xe01d805f000a 0x2201ac19d177d))) (q (q (w 0xe01280ad0006 0x21d43da839b0031 0xd462640198016 0xd6005839b09b6) (w 0xd443e80410f6d 0xd0c2d881750032 0x14320816304d2 0x5a00cc5f300be)) (q (w 0xad401d80191172 0x2401280ad0006 0x6cc69980f88007 0x197411788b70cd2) (w 0xccc00bc39b181e 0x21a4435883d0362 0x18d408687b3000a 0xc438800910de)))))) (q (q (q (q (q (w 0x20a445c80788033 0x1443488710032 0x66001800910de 0x238460780df054d) (w 0x9619980091176 0x15c0f080ab02f5 0xb8405f80530126 0xd4c07c80fd047a)) (q (w 0x20a419981b11342 0x1b2400e83430006 0x1443480250cd2 0x642ed80031052) (w 0x1443480091172 0x96001886f0006 0x2a4201ac00310dd 0xe6c4a88a53033a))) (q (q (w 0xecc22a403b8016 0x106c1c180cb0b36 0x3dc1e083bf017e 0x19c01d86690db6) (w 0x16bc2d881490ee6 0x22e40b182690686 0x17c00c85f30362 0x21a4004839b0c82)) (q (w 0xd40018867000a 0x119c001c00b004a 0xc23780228013 0x9623880028033) (w 0x10d201ac0a30005 0x1e72004c0030012 0x2c02c4025804a 0x1eec17c8b3a8077)))) (q (q (q (w 0x622020c5db0666 0x115c00184c700b2 0x14e004853d0016 0x1740658a610205) (w 0x15e04480930106 0xd602980351065 0x682029c5bd01cd 0x4d400080750426)) (q (w 0x3c2000c00b00fa 0x14e00580c300a6 0x22c1c881a1016d 0x7bc04d8743009a) (w 0x1dec218805303ce 0x54c24e807d00ca 0xec44980410016 0xc1a68333058a))) (q (q (w 0x9407a803508ae 0x16f4000403b8012 0x18424e800181ce 0x22020c00b02ce) (w 0xd4012806b14ce 0x20403f816880a7 0x19ac2d18437072a 0x2442788d5115a)) (q (w 0x1d0a00cc06b0032 0x2ccc064857102e6 0x574321843104da 0x643bd40598016) (w 0x2204029832b00b2 0x115c02081790f76 0x944258887006a 0x20cc0c388930012))))) (q (q (q (q (w 0x122004c0030076 0x33a200cc00b004e 0x22012cb4712e6 0x20ca001c00308de) (w 0x7401940098072 0x6e42bf83ac804f 0x2ac0b58029013e 0x47c03d80ef00e2)) (q (w 0xce0ad8093024e 0x24400684bb022d 0x193431380e50796 0xc44a8893006b) (w 0xb9c19683528073 0xe1c24082148077 0x53c0374041814e 0x225426080410ef6))) (q (q (w 0x14e0018c7310c2 0x7340ff871b15bd 0x292c01d80410662 0x218444384db06a6) (w 0x122c639802305f2 0xb3401c80530f76 0x11401c80530f76 0xe84096404190c2)) (q (w 0xce05d8032808b 0x5340a580cd01d5 0x1a2c20488a680a7 0x1663ce8003112a) (w 0x230437f83b50bf9 0x50406787250e56 0xb842458045059e 0xad402c80330f76)))) (q (q (q (w 0x13f422b803909b6 0xe6c0118027112a 0xc3ce80e10082 0x4a011c79d094e) (w 0x19740d988b7002e 0x19c5f040138736 0x10402d8022802f 0xcc06e886e8067)) (q (w 0x1242019c003112a 0xc44a8ba90e0a 0xcc3dd80a910de 0x1dec44380130656) (w 0xe40208023002e 0x4040294013856a 0x25402b40238246 0x1dc03880ed00ba))) (q (q (w 0x1bec006403382b6 0x1d410e85bb0aae 0x30c1d88165011e 0x108450a805d023a) (w 0x130434580d90252 0x15b41b785c700fa 0x10f444a80131102 0x1b1201cc00310c2)) (q (w 0x1b4c33988c102ee 0x30438a870d0482 0x108c3d287d11646 0xcc40e640418916) (w 0xbe41a9803b06b2 0xa40fc8041059a 0x1eec2608421142a 0x319c44382b50072))))))) (q (q (q (q (q (q (w 0x171c2b6817f1126 0x2254430804b10de 0xe600180131102 0x22043ce80270045) (w 0x6f402840238026 0x42c02b83930272 0x28540448cff025a 0x109c00880290156)) (q (w 0x171c01a88930066 0xdbc3ce80e1004e 0x4c44088950ada 0x8c3dd8039069a) (w 0x365c01c40118006 0x4600880f5098e 0x225400983e71101 0x46001801110de))) (q (q (w 0x5c400187a108e6 0x42009c011003a 0xb84524402388d2 0x2ac0248047017e) (w 0x8f4128825d0052 0x1dfc0d380a503b2 0x21941cd80170cba 0x221401e804f0046)) (q (w 0x4c008801d000a 0x4400e81710006 0x4e00188948023 0xd14142806302d9) (w 0x20cc00982690c66 0x3fc0c640178022 0x56467e8be08047 0x5ac0b78092804f)))) (q (q (q (w 0xdbc5a781e900c6 0x218401180271102 0x57c07d8269002e 0x4c00880091066) (w 0x5c441b40138016 0xc0088013003a 0x76c0dc80828023 0x58c13481570356)) (q (w 0x4c00e80050686 0x46001803d0022 0x4c008801d02e1 0xcc40d480308023) (w 0x54401040138022 0x34200bc06100fa 0x4200ec0110016 0x18843d040219906))) (q (q (w 0x1444a40238006 0x21cc01180d1164e 0x8e00580110006 0x1cc036804f00b9) (w 0x62c00c40278212 0x44084807300da 0x314411b894e8053 0x2641fa80b115da)) (q (w 0x15b42e380e10256 0xfd40594031885e 0x40c08c8455074e 0x42c018805d0882) (w 0xc621780e101da 0x1741d381190205 0xc41fc812b0166 0x171c50b800d085e))))) (q (q (q (q (w 0x232018c0ed0ada 0x50a019c265085e 0x2e7c23d810301b6 0xcc1c8800d0976) (w 0x3b40708031070a 0x10a404b40318016 0x9c018c031078e 0xe340438036804f)) (q (w 0x2142c685148067 0x2f8c1c283a703ba 0x17ac50b8a151856 0x171c510800d0976) (w 0x3600880070ada 0x130c04e8a150099 0x1cc019800d0852 0x15b42e380e1004e))) (q (q (w 0x3840148030804f 0x51c11b85148053 0x10bc52d80b303ba 0x15b42e38a21001a) (w 0x1d3c0088385000e 0xa4015802f0086 0x189c086400d804e 0x4417080c4804f)) (q (w 0x4400580008053 0xa60f980290003 0x1fdc28581a70471 0x9242118069005a) (w 0x3a015c0110b8e 0x29141c286cf0d86 0x120400082e1007e 0x15b401484c30056)))) (q (q (q (w 0x92400d88810b8e 0x21bc34e80690846 0x534239846b0ef6 0x31ca000c01101a6) (w 0x1e7400287971172 0x32000c0110002 0x754440877b02aa 0x1a7424582f9028a)) (q (w 0x11cc235886f0f76 0xc008803507ee 0x11a4054869c801b 0x1e043ce80050f2e) (w 0xfdc000800d0f26 0x24d2000c023006a 0x1c545a389930042 0x19cc32486e10da2))) (q (q (w 0xdc443a866f0ce2 0x28e454680c71796 0x44068806b1172 0x36002822d0016) (w 0x3d4068845708ea 0x2c0088027056a 0x21a445c89c6801f 0x3c00dc86f000a)) (q (w 0x3e00880230002 0x1543398715161d 0x4c0c189811472 0x21e444987bb004a) (w 0x34415a806b110e 0x344006800b0022 0x6c008800b056a 0x4011800f006a)))))) (q (q (q (w 0x7c06840018022 0x31c2005c00b0022 0x1e2c050805f0172 0x11cc1c087930236) (w 0x401180090c5a 0x42004c0030022 0x2fc1e9400d82c2 0x69c0e180070032)) (q (w 0x2f7c2db8139061a 0xd9c06485750506 0x17c1a2801706ee 0x18b400680a10276) (w 0xd400580050b82 0x52002c011003a 0x64c43484691172 0x8c004800510de))) (q (q (w 0x600880030002 0x25fc00040058d42 0x22ec08240038006 0x2fbc2d986690656) (w 0x171c2b68be301fa 0x11bc25a86311102 0x1164008806b1172 0x8003000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h16 h27 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h106 h108 h120 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R u37 Z1959 37),Z3204⟩,⟨⟨Z262,(R Z4151 u60 60),Z262,Z262⟩,(R Z1282 u91 91),Z2329,Z3500⟩,⟨(R u108 Z600 108),Z1520,Z2613,Z3724⟩,⟨Z898,(R u101 (R u65 Z1704 65) 101),Z2858,Z3918⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u36 Z2024 36),Z3262⟩,⟨(R u79 Z344 79),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u106 Z2372 106),Z3545⟩,⟨Z671,Z1545,Z2677,Z3783⟩,⟨Z932,Z1782,(R u57 Z2925 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4087,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u121 (R u106 Z2100 106) 121),(R u120 Z3308 120)⟩,⟨Z460,(R Z1443 u91 91),(R u79 Z2427 79),Z3593⟩,⟨(R u79 Z771 79),(R u79 Z1587 79),Z2753,Z3840⟩,⟨(R Z983 u91 91),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3026 121),Z3981⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4130 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1222,(R u108 Z2201 108),Z3339⟩,⟨(R u106 Z501 106),Z1500,Z2541,Z3656⟩,⟨Z815,Z1645,Z2806,Z3886⟩,⟨Z1040,(R u37 Z1908 37),(R u57 Z3117 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R Z3209 u122 122)⟩,⟨⟨Z287,(R Z4157 u60 60),Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3509⟩,⟨(R u108 Z611 108),Z1530,(R Z2620 u59 59),Z3756⟩,⟨Z904,(R Z1737 u42 42),(R u120 Z2890 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R u120 Z2047 120),Z3293⟩,⟨Z372,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2379,Z3563⟩,⟨Z705,Z1551,(R u120 Z2684 120),Z3789⟩,⟨(R u27 Z941 27),Z1810,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,(R u108 (R u106 Z2144 106) 108),Z3318⟩,⟨Z471,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3614⟩,⟨(R u79 Z775 79),(R u79 Z1599 79),(R Z2776 u56 56),Z3868⟩,⟨Z990,(R u101 Z1890 101),(R u121 Z3037 121),Z3987⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4134,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u120 Z1226 120),(R u108 (R u106 Z2252 106) 108),Z3432⟩,⟨(R u106 Z505 106),Z1506,(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1655,(R Z2829 u56 56),Z3900⟩,⟨(R u85 Z1062 85),Z1931,(R u121 Z3138 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z291,Z4161,Z291,Z291⟩,Z1325,(R u106 Z2356 106),Z3515⟩,⟨(R u79 Z645 79),Z1537,Z2641,Z3762⟩,⟨Z923,(R Z1761 u100 100),(R u120 Z2906 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u120 Z2057 120),(R u120 Z3298 120)⟩,⟨Z404,Z1434,Z2416,Z3569⟩,⟨Z721,(R u27 Z1558 27),(R Z2697 u100 100),Z3816⟩,⟨Z946,(R Z1814 u100 100),(R u121 Z2938 121),Z3951⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,Z1214,(R u108 (R u106 Z2158 106) 108),Z3323⟩,⟨(R Z484 u42 42),(R u85 Z1478 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨(R u79 Z806 79),(R (R Z1628 u28 28) u64 64),(R u120 Z2792 120),Z3876⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1895 101),(R u108 Z3095 108),Z3997⟩⟩,⟨⟨⟨Z175,Z4139,Z175,Z175⟩,Z1235,(R u108 (R u106 Z2262 106) 108),Z3437⟩,⟨(R u79 Z551 79),Z1512,Z2586,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,(R u120 Z2839 120),Z3908⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),Z3155,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),Z2009,Z3258⟩,⟨(R u79 Z331 79),(R Z1338 u122 122),(R u106 Z2366 106),Z3522⟩,⟨(R u79 Z656 79),Z1541,Z2645,Z3776⟩,⟨Z927,(R u36 Z1772 36),(R u120 Z2910 120),Z3934⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u120 Z3304 120)⟩,⟨(R u65 Z440 65),Z1438,(R u79 Z2421 79),Z3575⟩,⟨(R u79 Z759 79),(R u27 Z1571 27),(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨Z968,(R u36 Z1825 36),(R u121 Z2942 121),Z3955⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4125,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u120 Z1218 120),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3331⟩,⟨(R u106 Z495 106),(R u85 Z1488 85),Z2488,Z3635⟩,⟨(R u79 Z811 79),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2796,Z3881⟩,⟨Z1036,(R u101 (R Z1904 u69 69) 101),Z3105,Z4001⟩⟩,⟨⟨⟨Z184,(R Z4145 u60 60),Z184,Z184⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),Z3458⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z1516,(R Z2592 u122 122),Z3718⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),Z2849,Z3913⟩,⟨Z1076,(R u101 Z1940 101),(R (R Z3179 u58 58) u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R Z3205 u122 122)⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,Z1288,Z2332,Z3501⟩,⟨(R u108 Z601 108),Z1525,(R (R Z2615 u52 52) u59 59),Z3742⟩,⟨Z899,Z1712,(R u120 Z2886 120),Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4065,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u36 Z2029 36),Z3263⟩,⟨Z345,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u106 Z2373 106),Z3546⟩,⟨Z690,Z1546,(R u120 Z2678 120),Z3784⟩,⟨Z933,Z1785,(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,(R u121 Z2102 121),(R u120 Z3310 120)⟩,⟨Z462,(R Z1444 u91 91),(R u79 Z2428 79),Z3602⟩,⟨(R u79 Z772 79),Z1588,Z2770,Z3854⟩,⟨(R Z986 u91 91),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z3027 121),Z3982⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4131,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u120 Z1223 120),(R u108 Z2204 108),Z3341⟩,⟨Z502,Z1501,Z2560,Z3658⟩,⟨Z817,Z1646,Z2823,Z3895⟩,⟨Z1041,(R u37 Z1910 37),(R u57 Z3118 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R Z3210 u122 122)⟩,⟨⟨Z288,Z4158,Z288,Z288⟩,(R (R Z1314 u28 28) u58 58),Z2345,Z3510⟩,⟨Z612,Z1532,Z2630,Z3758⟩,⟨Z906,(R u106 Z1755 106),(R u120 Z2892 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u120 Z2051 120),Z3294⟩,⟨Z400,Z1431,Z2411,Z3564⟩,⟨Z718,Z1553,(R u120 Z2686 120),Z3791⟩,⟨Z943,Z1811,(R u121 Z2935 121),Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4097 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u56 56),(R u108 (R u106 Z2145 106) 108),Z3319⟩,⟨Z473,(R u21 Z1452 21),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3615⟩,⟨(R u79 Z776 79),(R Z1601 u91 91),(R Z2777 u56 56),Z3873⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1891 101),(R u121 Z3039 121),Z3988⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4135,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u120 Z1227 120),(R u108 (R u106 Z2253 106) 108),Z3433⟩,⟨Z506,Z1507,(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),Z1656,(R Z2830 u56 56),Z3903⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R u121 Z3143 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u101 Z1997 101),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z293,(R Z4165 u60 60),Z293,Z293⟩,Z1331,(R u106 Z2361 106),Z3517⟩,⟨(R u79 Z647 79),Z1538,Z2642,Z3763⟩,⟨Z924,Z1765,(R u120 Z2907 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4076 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R Z2059 u100 100),(R u120 Z3299 120)⟩,⟨Z405,Z1435,(R u79 Z2417 79),Z3570⟩,⟨Z722,(R u27 Z1560 27),(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨(R u27 Z954 27),(R Z1815 u100 100),(R u121 Z2939 121),Z3952⟩⟩,⟨⟨⟨Z141,Z4101,Z141,Z141⟩,(R u120 Z1215 120),(R u106 Z2161 106),Z3325⟩,⟨Z488,(R u85 Z1481 85),(R u108 Z2466 108),Z3619⟩,⟨(R u79 Z807 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2793 120),Z3878⟩,⟨Z1020,(R u101 Z1896 101),(R u108 Z3097 108),Z3998⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,(R u57 (R u27 Z1239 27) 57),(R u108 (R u106 Z2265 106) 108),Z3439⟩,⟨(R u79 Z556 79),Z1513,(R Z2588 u122 122),Z3672⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R u120 Z2840 120),Z3909⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),Z3158,Z4019⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,(R u85 Z1112 85),Z2011,Z3259⟩,⟨(R u79 Z334 79),(R Z1339 u122 122),(R u106 Z2367 106),Z3524⟩,⟨(R u79 Z657 79),Z1542,Z2646,Z3778⟩,⟨Z929,(R u36 Z1773 36),(R u120 Z2911 120),Z3935⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,(R Z2086 u42 42),(R u120 Z3305 120)⟩,⟨(R u65 Z449 65),Z1439,(R u79 Z2424 79),Z3577⟩,⟨(R u79 Z760 79),(R Z1577 u15 15),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨Z969,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2943 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4126,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1219,(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3333⟩,⟨Z497,(R u85 Z1490 85),(R u57 Z2490 57),Z3652⟩,⟨(R u79 Z812 79),Z1637,Z2797,Z3882⟩,⟨Z1037,Z1905,(R u57 Z3106 57),Z4002⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4147,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2311 101),Z3488⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1517,(R Z2593 u122 122),Z3719⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),Z2850,(R Z3915 u60 60)⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),(R (R Z3180 u58 58) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4031 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R Z3206 u122 122)⟩,⟨⟨Z285,Z4153,Z285,Z285⟩,(R (R Z1310 u28 28) u58 58),Z2333,Z3505⟩,⟨(R u108 Z607 108),Z1527,(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨Z901,(R u36 Z1724 36),(R u120 Z2887 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u120 Z2045 120),Z3291⟩,⟨(R u79 Z346 79),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u106 Z2374 106),Z3550⟩,⟨(R Z694 u16 16),Z1547,(R u120 Z2680 120),Z3786⟩,⟨Z934,Z1808,(R u57 Z2927 57),Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4089,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R u121 Z2106 121),Z3313⟩,⟨Z465,(R Z1445 u91 91),Z2429,Z3610⟩,⟨(R u79 Z773 79),(R u79 Z1589 79),Z2771,Z3861⟩,⟨(R Z988 u91 91),(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z3983⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,(R u120 Z1224 120),Z2222,Z3412⟩,⟨(R u106 Z503 106),Z1503,(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨Z818,Z1653,Z2824,Z3896⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z3132 121),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1105 85),(R u101 Z1988 101),Z3211⟩,⟨⟨Z289,Z4159,Z289,Z289⟩,Z1315,Z2349,Z3512⟩,⟨(R (R Z640 u5 5) u15 15),Z1533,Z2636,Z3759⟩,⟨Z920,(R u106 Z1756 106),(R u120 Z2902 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2052,(R u120 Z3295 120)⟩,⟨Z401,Z1432,(R u79 Z2412 79),Z3566⟩,⟨Z719,(R u27 Z1554 27),Z2688,Z3792⟩,⟨(R u27 Z944 27),(R Z1812 u100 100),(R u121 Z2936 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1206 u56 56),(R u108 (R u106 Z2154 106) 108),Z3321⟩,⟨Z476,Z1470,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3616⟩,⟨(R u79 Z804 79),Z1606,(R u120 Z2790 120),Z3874⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1892 101),(R u108 Z3086 108),Z3991⟩⟩,⟨⟨⟨Z172,Z4136,Z172,Z172⟩,(R u120 Z1228 120),(R u108 Z2255 108),Z3434⟩,⟨(R u79 Z539 79),Z1510,Z2577,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),Z1657,(R u120 Z2837 120),Z3904⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),(R u121 Z3144 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z296 u69 69),(R Z4166 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1336 u122 122),(R u106 Z2362 106),Z3519⟩,⟨(R u79 Z648 79),Z1539,Z2643,Z3764⟩,⟨Z925,(R u36 Z1770 36),(R u120 Z2908 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2064,(R u120 Z3301 120)⟩,⟨(R u65 Z434 65),Z1436,(R u79 Z2418 79),Z3572⟩,⟨Z723,Z1562,(R u37 (R u21 Z2716 21) 37),Z3821⟩,⟨(R u27 Z956 27),(R u36 Z1819 36),(R u121 Z2940 121),Z3953⟩⟩,⟨⟨⟨Z146,Z4102,Z146,Z146⟩,Z1216,(R (R u106 Z2168 106) u122 122),Z3327⟩,⟨Z491,(R u85 Z1482 85),(R u108 Z2467 108),Z3620⟩,⟨(R u79 Z808 79),(R (R Z1630 u16 16) u64 64),(R u120 Z2794 120),Z3879⟩,⟨Z1023,(R u101 Z1898 101),(R u108 Z3098 108),Z3999⟩⟩,⟨⟨⟨Z179,Z4141,Z179,Z179⟩,(R u57 Z1242 57),(R u108 (R Z2274 u100 100) 108),Z3445⟩,⟨Z565,Z1514,(R Z2589 u122 122),Z3706⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u120 Z2841 120),Z3910⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),Z3166,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4047 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u36 Z2016 36),Z3260⟩,⟨(R u79 Z335 79),(R Z1340 u122 122),(R u106 Z2368 106),Z3525⟩,⟨(R u79 Z660 79),Z1543,(R u120 Z2674 120),Z3780⟩,⟨Z930,(R u36 Z1774 36),(R u57 Z2923 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4085,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u121 (R u106 Z2093 106) 121),Z3306⟩,⟨Z455,Z1440,Z2425,Z3578⟩,⟨(R u79 Z762 79),(R u79 Z1582 79),(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨Z972,(R (R u36 Z1840 36) u44 44),(R u121 Z2944 121),Z3959⟩⟩,⟨⟨⟨Z153,Z4127,Z153,Z153⟩,Z1220,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3335⟩,⟨(R u106 Z498 106),(R u85 Z1493 85),(R u121 Z2516 121),Z3653⟩,⟨(R u79 Z813 79),Z1638,Z2798,Z3883⟩,⟨Z1038,(R u37 Z1906 37),(R u57 Z3111 57),Z4003⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4148,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3495⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z1518,Z2594,Z3721⟩,⟨Z896,(R u101 (R u65 Z1698 65) 101),Z2851,Z3916⟩,⟨(R u21 Z1078 21),Z1957,(R (R Z3181 u58 58) u64 64),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1102,(R u101 Z1985 101),(R Z3207 u122 122)⟩,⟨⟨Z286,(R Z4156 u60 60),Z286,Z286⟩,(R (R Z1311 u28 28) u58 58),Z2343,Z3508⟩,⟨(R u108 Z610 108),Z1529,(R (R Z2618 u52 52) u59 59),Z3749⟩,⟨Z903,(R u36 Z1728 36),(R u120 Z2889 120),Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),Z2046,(R u120 Z3292 120)⟩,⟨Z353,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2375,Z3551⟩,⟨Z698,Z1550,Z2682,Z3787⟩,⟨Z936,Z1809,(R u57 Z2928 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R u121 Z2109 121),Z3317⟩,⟨Z470,Z1447,Z2435,Z3613⟩,⟨(R u79 Z774 79),(R u79 Z1595 79),Z2773,Z3866⟩,⟨Z989,(R u101 Z1889 101),(R u121 Z3036 121),Z3984⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4133,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1225,(R u108 (R u106 Z2250 106) 108),Z3417⟩,⟨(R u106 Z504 106),Z1504,(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨Z819,Z1654,Z2826,Z3899⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z3137 121),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z290,Z4160,Z290,Z290⟩,Z1319,(R Z2354 u42 42),Z3514⟩,⟨(R (R Z644 u5 5) u15 15),Z1536,Z2639,Z3760⟩,⟨Z922,(R u106 Z1758 106),(R u120 Z2903 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u120 Z2053 120),Z3297⟩,⟨Z403,Z1433,Z2414,Z3568⟩,⟨Z720,Z1557,(R u120 Z2691 120),Z3810⟩,⟨(R u27 Z945 27),(R Z1813 u100 100),(R u121 Z2937 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R u108 (R u106 Z2156 106) 108),Z3322⟩,⟨(R Z481 u42 42),(R u85 Z1475 85),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3617⟩,⟨(R u79 Z805 79),Z1608,(R u120 Z2791 120),Z3875⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1894 101),(R u108 Z3088 108),Z3992⟩⟩,⟨⟨⟨Z173,(R Z4138 u60 60),Z173,Z173⟩,Z1229,(R u108 (R u106 Z2261 106) 108),Z3436⟩,⟨(R u79 Z543 79),Z1511,Z2583,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),Z1658,(R u120 Z2838 120),Z3905⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z3150 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R u101 Z2000 101),Z3251⟩,⟨⟨(R Z298 u69 69),Z4167,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1337 u122 122),Z2365,Z3521⟩,⟨Z651,Z1540,Z2644,Z3775⟩,⟨Z926,(R u36 Z1771 36),(R u120 Z2909 120),Z3933⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,(R u85 Z1170 85),(R u57 Z2076 57),Z3303⟩,⟨(R u65 Z437 65),Z1437,Z2420,Z3574⟩,⟨(R u79 Z753 79),(R u27 Z1566 27),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨Z959,(R u36 Z1822 36),(R u121 Z2941 121),Z3954⟩⟩,⟨⟨⟨Z149,Z4124,Z149,Z149⟩,(R u120 Z1217 120),Z2170,Z3328⟩,⟨(R u106 Z492 106),(R u85 Z1487 85),Z2485,Z3632⟩,⟨(R u79 Z809 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 Z2795 120),Z3880⟩,⟨Z1026,(R u101 Z1901 101),(R Z3100 u122 122),Z4000⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3447⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z1515,(R Z2591 u122 122),Z3716⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),(R u120 Z2842 120),Z3911⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),Z3178,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u36 Z2022 36),Z3261⟩,⟨(R u79 Z343 79),(R u27 Z1352 27),Z2370,Z3528⟩,⟨(R Z669 u69 69),Z1544,Z2675,Z3782⟩,⟨Z931,(R u36 Z1775 36),(R u57 Z2924 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R u121 (R u106 Z2096 106) 121),(R u120 Z3307 120)⟩,⟨Z459,(R Z1441 u91 91),(R u79 Z2426 79),Z3579⟩,⟨(R u79 Z766 79),Z1583,(R u101 (R u85 Z2746 85) 101),Z3835⟩,⟨Z981,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R u121 Z2945 121) u122 122),Z3960⟩⟩,⟨⟨⟨Z155,Z4128,Z155,Z155⟩,(R u120 Z1221 120),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3337⟩,⟨Z499,Z1496,Z2537,Z3654⟩,⟨Z814,Z1643,Z2804,Z3885⟩,⟨Z1039,(R u37 Z1907 37),(R u57 Z3112 57),Z4004⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,(R u121 Z1271 121),Z2325,Z3496⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1519,Z2607,Z3722⟩,⟨Z897,(R u101 (R u65 Z1703 65) 101),Z2852,Z3917⟩,⟨(R u21 Z1080 21),Z1958,(R (R Z3184 u58 58) u64 64),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
