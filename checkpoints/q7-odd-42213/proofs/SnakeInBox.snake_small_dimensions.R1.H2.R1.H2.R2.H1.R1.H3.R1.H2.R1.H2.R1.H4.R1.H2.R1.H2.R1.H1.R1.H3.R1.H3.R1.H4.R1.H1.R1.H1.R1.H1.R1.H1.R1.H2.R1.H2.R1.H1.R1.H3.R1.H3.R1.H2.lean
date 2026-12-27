import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992677) (lf 14698569875) (lf 1153060609606779068)) (node (lf 110510650499205) (lf 828761849185206420) (lf 12913288357382577635406) (lf 3326251)) (node (lf 5838675991) (lf 1459208065542299652) (lf 60480052543526) (lf 136349643374616)) (node (lf 10773132750418941878276) (lf 7315628109) (lf 7382859824) (lf 10773132750418941878276))) (node (node (lf 11074084997) (lf 11879702695) (lf 47834259308566) (lf 9445881521099734106302)) (node (lf 113811198713999) (lf 136351858360472) (lf 17114587343) (lf 3260747)) (node (lf 144128933447761928) (lf 47833655336967) (lf 136904835916005) (lf 123156577386536)) (node (lf 2751782919) (lf 7449731143) (lf 2056403) (lf 2751782919))) (node (node (lf 9597689991) (lf 3288670225) (lf 4501428942933745877018) (lf 3227907)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 123709890896033) (lf 3195245)) (node (lf 155035032051730) (lf 127008023044231) (lf 7315693645) (lf 126457259802696)) (node (lf 26391030841352) (lf 1712209) (lf 140754200477880) (lf 26391030841352))) (node (node (lf 40134925950981) (lf 12550824083) (lf 16980353243) (lf 3211553)) (node (lf 29138736029701) (lf 8523341871) (lf 59380406698052) (lf 109960827043856)) (node (lf 6509830161) (lf 1044949476249747592) (lf 7449927759) (lf 136354743648356)) (node (lf 483375) (lf 123709085573265) (lf 2072701) (lf 483375)))) (node (node (node (lf 1204357) (lf 15906218125) (lf 14832672917) (lf 69826438225983)) (node (lf 92919001391241) (lf 4228177943) (lf 123710025162959) (lf 3178821)) (node (lf 118207768879251) (lf 112713432342661) (lf 128108608643271) (lf 1474612)) (node (lf 125905692598437) (lf 14027432077) (lf 1007715) (lf 125905692598437))) (node (node (lf 13221601413) (lf 11745419407) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (lf 13892968591) (lf 4501284810151336230938) (lf 53332690051105) (lf 3178845)) (node (lf 17593863929864) (lf 12027664488512367419398) (lf 136904835915945) (lf 138549740404776)) (node (lf 6912532487) (lf 4058707078566841466894) (lf 1728691) (lf 6912532487))) (node (node (lf 11208351879) (lf 97318524493969) (lf 14832853147) (lf 3326211)) (node (lf 5570207763) (lf 139100905971885) (lf 1013431976714698912) (lf 3244399)) (node (lf 12819112087) (lf 1646665) (lf 7315497005) (lf 123159664394326)) (node (lf 101716168335497) (lf 53331750412305) (lf 8523849851) (lf 101716168335497))) (node (node (lf 40134926082057) (lf 33538661720085) (lf 16980353229) (lf 3227941)) (node (lf 10268876947) (lf 4228358193) (lf 130307766132933) (lf 126453501706256)) (node (lf 15100813457) (lf 745551) (lf 69826438291503) (lf 138553901154406)) (node (lf 1532079) (lf 123709085524113) (lf 68727664902204) (lf 1532079)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 120960373522580) (lf 69826371108926)) (node (lf 6198790635083801870468) (lf 4161060886) (lf 15101321423) (lf 3162439)) (node (lf 14429642899) (lf 15369609413) (lf 127008828350631) (lf 1867876)) (node (lf 125906229502117) (lf 14832738445) (lf 811059) (lf 125906229502117))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 1108007568553853078) (lf 141304224751841)) (node (lf 114908697059469) (lf 12819325083) (lf 53332622934048) (lf 3342685)) (node (lf 101715631349909) (lf 127007486189767) (lf 128108474212521) (lf 123157382692916)) (node (lf 127004935774343) (lf 14027448463) (lf 16712130775) (lf 127004935774343))) (node (node (lf 13356032135) (lf 1466419) (lf 1810525) (lf 3227913)) (node (lf 12013707411) (lf 138551150149804) (lf 1153045214430625952) (lf 3342703)) (node (lf 999903581619568790) (lf 43985364631560) (lf 139104127590573) (lf 138552827412566)) (node (lf 128104447385737) (lf 53331750395921) (lf 8523833403) (lf 128104447385737))) (node (node (lf 84122371432583) (lf 32988905898004) (lf 69825498701915) (lf 3227943)) (node (lf 12147957909) (lf 4161241136) (lf 1062977070778040484) (lf 1245208)) (node (lf 29140078370853) (lf 1794255) (lf 131407143362735) (lf 139654889193596)) (node (lf 4094042157) (lf 1728595) (lf 141304224768221) (lf 4094042157)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 47834326425623) (lf 141304358887647)) (node (lf 9731956871) (lf 136901614182553) (lf 17114587355) (lf 3342663)) (node (lf 18143619768341) (lf 1630279) (lf 8781695141208057757862) (lf 2080894)) (node (lf 1026915284316102788) (lf 5436465223) (lf 2023651) (lf 1026915284316102788))) (node (node (lf 4764803079) (lf 3288703017) (lf 6241869907) (lf 141304157634784)) (node (lf 7674566190327676371080) (lf 8389107771) (lf 141302345490653) (lf 3293535)) (node (lf 828750302635278484) (lf 127007083520135) (lf 1117020816129196200) (lf 139650057355316)) (node (lf 26940786663461) (lf 16040845519) (lf 2039929) (lf 26940786663461))) (node (node (lf 40133852209159) (lf 483379) (lf 1567320846287716428) (lf 3277077)) (node (lf 14161240211) (lf 516143) (lf 15504023779) (lf 83572547584016)) (node (lf 1318945) (lf 1044949476249747652) (lf 130307430383788) (lf 136354475212896)) (node (lf 8560118005452542083208) (lf 6510223377) (lf 17114816731) (lf 8560118005452542083208))) (node (node (lf 110511187370119) (lf 101716973625493) (lf 69825364451415) (lf 3195179)) (node (lf 1677910035) (lf 1613893) (lf 1892455) (lf 117657945423896)) (node (lf 55528088969221) (lf 6241787981) (lf 7449976913) (lf 55528088969221)) (node (lf 7315365933) (lf 1794259) (lf 141304224522429) (lf 7315365933))))) (node (node (node (node (lf 155655) (lf 11611185293) (lf 14832787653) (lf 1139548160517701820)) (node (lf 92919001325701) (lf 846776247694688404) (lf 123710025195735) (lf 3178813)) (node (lf 5838659603) (lf 1459221259950268420) (lf 56631426072614) (lf 138548666662936)) (node (lf 10773348923201055662084) (lf 14027432133) (lf 60480387940400) (lf 10773348923201055662084))) (node (node (lf 13221568645) (lf 12819243183) (lf 51682885550102) (lf 9445881521099733975230)) (node (lf 11745222791) (lf 4228358203) (lf 9371954918371161194702) (lf 3293515)) (node (lf 17593863946260) (lf 56629748359175) (lf 128108608659657) (lf 125355600674856)) (node (lf 6912548903) (lf 5302181903) (lf 2056371) (lf 6912548903))) (node (node (lf 10134560903) (lf 401449) (lf 14967087323) (lf 3252619)) (node (lf 1204243) (lf 68723570810925) (lf 141302345474209) (lf 3309933)) (node (lf 155037179535378) (lf 963883583378350214) (lf 7315693613) (lf 136352864600136)) (node (lf 26391030824968) (lf 53331750412361) (lf 136905708339384) (lf 26391030824968))) (node (node (lf 22541666230281) (lf 102266662445202) (lf 15101305037) (lf 3293473)) (node (lf 1243006692703223812) (lf 17114325179) (lf 59380406698020) (lf 117657408552976)) (node (lf 1297089471455625232) (lf 1044949476249731208) (lf 7449927727) (lf 138553766936676)) (node (lf 163831125229612) (lf 123709085556937) (lf 68727732019261) (lf 163831125229612)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 14765670596) (lf 69827176546398)) (node (lf 110511187435657) (lf 4161159206) (lf 140202833862871) (lf 3227973)) (node (lf 10268893319) (lf 15369576645) (lf 131407277777095) (lf 1638472)) (node (lf 99517145063557) (lf 14832738501) (lf 1007699) (lf 99517145063557))) (node (node (lf 11074183301) (lf 16040452263) (lf 999917328870719638) (lf 141304359002361)) (node (lf 927837190414786694) (lf 12819341499) (lf 53332689952801) (lf 3244381)) (node (lf 101715094462613) (lf 12027736546106405347334) (lf 128108608430249) (lf 139649252048936)) (node (lf 10847144907794660253702) (lf 14027448519) (lf 1126035161941164210) (lf 10847144907794660253702))) (node (node (lf 13355835527) (lf 97318457409704) (lf 16846151899) (lf 3350935)) (node (lf 1812127763) (lf 103916332548268) (lf 1153045214564941984) (lf 3260783)) (node (lf 14966595735) (lf 44535120453641) (lf 68726792429645) (lf 125358687682646)) (node (lf 128105521160359) (lf 53331750395977) (lf 8389615707) (lf 128105521160359))) (node (node (lf 79790579942186610048679940) (lf 32988906012708) (lf 1135030266232520908) (lf 3309861)) (node (lf 12147925139) (lf 4228358177) (lf 128108474179749) (lf 136349106503696)) (node (lf 123705863905425) (lf 181425459019852) (lf 13503584176538181550126) (lf 139653412798566)) (node (lf 12483674284) (lf 1008921229322191048) (lf 68727664771132) (lf 12483674284)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 14765555860) (lf 141304358985967)) (node (lf 7379454317793297612932) (lf 101716973658265) (lf 17114603743) (lf 3211591)) (node (lf 14429642887) (lf 13758931077) (lf 131407143297191) (lf 1884262)) (node (lf 125905692565637) (lf 15906480269) (lf 679987) (lf 125905692565637))) (node (node (lf 1105927) (lf 1450033) (lf 9076798001593970114710) (lf 141304291885304)) (node (lf 114909770817677) (lf 12550824091) (lf 436900847076114464) (lf 3211615)) (node (lf 101715094446217) (lf 113812943986823) (lf 136904835670185) (lf 126455917625396)) (node (lf 127005338427527) (lf 14966972615) (lf 17114783975) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 434227) (lf 68725987057755) (lf 3293449)) (node (lf 14161191059) (lf 1564735) (lf 1859683) (lf 3252619)) (node (lf 999903581619568782) (lf 43985364615176) (lf 130307497500845) (lf 139652339056726)) (node (lf 128105521160329) (lf 6510223433) (lf 17114833147) (lf 128105521160329))) (node (node (lf 92918464454791) (lf 103916265447603) (lf 53332690001999) (lf 3309863)) (node (lf 12147925125) (lf 4161241120) (lf 1044961022799544484) (lf 92369177608216)) (node (lf 55528357437477) (lf 14631420108) (lf 140203773255855) (lf 55528357437477)) (node (lf 7315267629) (lf 6107619411) (lf 139105067049149) (lf 7315267629)))) (node (node (node (lf 4630814725) (lf 4228243471) (lf 52232641372183) (lf 141304358887615)) (node (lf 113809185431687) (lf 101716906541208) (lf 140202699579599) (lf 3162443)) (node (lf 13745439023113) (lf 47834058006599) (lf 9076843046387410583718) (lf 98967321215016)) (node (lf 1368103) (lf 6376005711) (lf 2023635) (lf 1368103))) (node (node (lf 2617434119) (lf 3288703017) (lf 8255152219) (lf 3162371)) (node (lf 7674638247921714299016) (lf 68723570860085) (lf 141302345490641) (lf 3318163)) (node (lf 828746454143238280) (lf 127008023109831) (lf 1117020815994978472) (lf 117661166649416)) (node (lf 22542605918217) (lf 14966972559) (lf 141303956185273) (lf 22542605918217))) (node (node (lf 40134925950983) (lf 417811) (lf 1567320846489067596) (lf 3293461)) (node (lf 7748434236364146507923) (lf 1040447) (lf 15436906723) (lf 1179664)) (node (lf 2214797329) (lf 936859236700815496) (lf 138554371571884) (lf 138553498501216)) (node (lf 8560118009301034123400) (lf 101553310987325458780586000) (lf 17114816699) (lf 8560118009301034123400))) (node (node (lf 110512261111943) (lf 103915996881045) (lf 69825364418639) (lf 3244331)) (node (lf 47830433718291) (lf 55530505183301) (lf 56631493189671) (lf 123155503644696)) (node (lf 29140078338053) (lf 7315529805) (lf 7449976881) (lf 29140078338053)) (node (lf 12685025453) (lf 1728659) (lf 139104127525053) (lf 12685025453))))) (node (node (node (node (lf 141838207991812) (lf 15906218149) (lf 14832787605) (lf 1153060608667254972)) (node (lf 110511187370117) (lf 846777897163456660) (lf 140202833862875) (lf 3277117)) (node (lf 5838659591) (lf 13758963909) (lf 60480052314150) (lf 139648178307096)) (node (lf 10773348927599370608644) (lf 14832771277) (lf 7382630448) (lf 10773348927599370608644))) (node (node (lf 10000375941) (lf 16040468655) (lf 122609976631495) (lf 9445881521099197104318)) (node (lf 13892706439) (lf 4094124083) (lf 1843297) (lf 3342667)) (node (lf 13745371906056) (lf 56630687948871) (lf 128108608659625) (lf 126455112319016)) (node (lf 56627600613383) (lf 7449862223) (lf 1859795) (lf 56627600613383))) (node (node (lf 11208302727) (lf 3288670225) (lf 14832853203) (lf 3260675)) (node (lf 1543675923) (lf 11658900734477227950124) (lf 141302345375905) (lf 3342701)) (node (lf 12550627475) (lf 1035941177416278150) (lf 8389501005) (lf 138551887888456)) (node (lf 101716168335525) (lf 5436465225) (lf 140754200363192) (lf 101716168335525))) (node (node (lf 40133852274697) (lf 1482805) (lf 16980386013) (lf 3178789)) (node (lf 1243022085866012676) (lf 17114325167) (lf 55531914428452) (lf 123154966773776)) (node (lf 10805780625) (lf 647245) (lf 8523735119) (lf 139653278580836)) (node (lf 1433773) (lf 114912724066449) (lf 68726792364093) (lf 1433773)))) (node (node (node (lf 9798992004) (lf 1433647) (lf 14765670548) (lf 69827176546366)) (node (lf 110512261177481) (lf 4161159190) (lf 15101321431) (lf 3293509)) (node (lf 14429659287) (lf 13490495621) (lf 128108608413863) (lf 1753174)) (node (lf 125906229469349) (lf 15906480325) (lf 1007667) (lf 125906229469349))) (node (node (lf 13221666949) (lf 12819226767) (lf 1108007568553951382) (lf 141304359002337)) (node (lf 1187857) (lf 12685107355) (lf 53332555735073) (lf 3277149)) (node (lf 88520954929289) (lf 12027736550504854511622) (lf 136904835899593) (lf 109963242962996)) (node (lf 96218610196615) (lf 14966989007) (lf 17114800375) (lf 96218610196615))) (node (node (lf 11208417415) (lf 97318457376912) (lf 14967070875) (lf 3178761)) (node (lf 10134659219) (lf 138551150198964) (lf 9445746397716005126304) (lf 3285391)) (node (lf 855771900466610318) (lf 43985364631620) (lf 13429788191944442740780) (lf 126458199326806)) (node (lf 101716168319113) (lf 5436448841) (lf 8389615675) (lf 101716168319113))) (node (node (lf 79791760533807327459983364) (lf 32988906012692) (lf 1826911) (lf 3326245)) (node (lf 99516071190661) (lf 4228259873) (lf 130307497435301) (lf 138548129792016)) (node (lf 123156108083344) (lf 1695949) (lf 140203773452495) (lf 138555109113976)) (node (lf 1417261) (lf 941365585509941392) (lf 68726725247036) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 1761367) (lf 141304358985951)) (node (lf 112711552835717) (lf 136901614280873) (lf 140202699612375) (lf 3227975)) (node (lf 963853893275631750) (lf 15369543813) (lf 9076870068535266394310) (lf 2031736)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 67076786634802) (lf 125906229436549))) (node (node (lf 1543577607) (lf 3288719401) (lf 1794139) (lf 141304291885280)) (node (lf 114910844690577) (lf 1548349) (lf 53332622835744) (lf 3244383)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 1117020816129425576) (lf 136351522422836)) (node (lf 95668787273862) (lf 16040714439) (lf 17114783959) (lf 95668787273862))) (node (node (lf 1122313) (lf 3959857203) (lf 68725987057741) (lf 3326217)) (node (lf 12013723795) (lf 516155) (lf 6913040483) (lf 3187075)) (node (lf 999903581619536014) (lf 110514274869385) (lf 139104127393965) (lf 125359358771296)) (node (lf 6789194545579406164104) (lf 53331750363153) (lf 16980599003) (lf 6789194545579406164104))) (node (node (lf 110510650499207) (lf 101716973740181) (lf 69825498701911) (lf 3326247)) (node (lf 810731505810817156) (lf 4161142816) (lf 1062975421309026468) (lf 98966247473176)) (node (lf 29139809902597) (lf 1679437) (lf 131407076245678) (lf 29139809902597)) (node (lf 4094009381) (lf 5839151123) (lf 141304224653533) (lf 4094009381)))) (node (node (node (lf 9463472261) (lf 7449600047) (lf 51682885648454) (lf 141304358756543)) (node (lf 11745239183) (lf 136351858458792) (lf 14967038159) (lf 3195211)) (node (lf 18143619768329) (lf 56630151028807) (lf 9076870068535266164902) (lf 109962437656616)) (node (lf 3154452519) (lf 7449747535) (lf 2023603) (lf 3154452519))) (node (node (lf 4764917767) (lf 3288702993) (lf 8255168603) (lf 3187075)) (node (lf 7674638256168252850316) (lf 4094074925) (lf 141302345490593) (lf 3342687)) (node (lf 828750302635278472) (lf 118211393151111) (lf 1941613) (lf 123158724870216)) (node (lf 26391030841380) (lf 16040714383) (lf 140754200477928) (lf 26391030841380))) (node (node (lf 22541666164741) (lf 12550840499) (lf 15101305051) (lf 3195163)) (node (lf 1220629) (lf 8523341871) (lf 1876069) (lf 92368640737296)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 1957999) (lf 139653010145376)) (node (lf 8560118009301034107016) (lf 123709085573321) (lf 16846119099) (lf 8560118009301034107016))) (node (node (lf 84122371432581) (lf 846777897163571364) (lf 12913153249393756520526) (lf 3260715)) (node (lf 1677910023) (lf 42336097181701) (lf 61029808136231) (lf 125354526933016)) (node (lf 55528894341157) (lf 6241755205) (lf 7315529777) (lf 55528894341157)) (node (lf 11879686285) (lf 14698602707) (lf 1153060609606910172) (lf 11879686285))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 14161584277) (lf 2089087)) (node (lf 110512261111941) (lf 4228276263) (lf 15101321435) (lf 3350935)) (node (lf 10268893331) (lf 125907840344261) (lf 131407277777123) (lf 1376296)) (node (lf 99517413531813) (lf 15906513101) (lf 7248412720) (lf 99517413531813))) (node (node (lf 11074117765) (lf 12819226791) (lf 122609976533143) (lf 9445881518900173848766)) (node (lf 113811198697607) (lf 8254890043) (lf 53332690051153) (lf 3211601)) (node (lf 17593863946248) (lf 56630687883271) (lf 136904835915977) (lf 136350717116456)) (node (lf 6912598055) (lf 7449731087) (lf 1859763) (lf 6912598055))) (node (node (lf 13355786375) (lf 401425) (lf 16846135515) (lf 3293443)) (node (lf 1812111379) (lf 139100906021045) (lf 1153045214564942032) (lf 3211631)) (node (lf 119859250946194) (lf 1035945575865442438) (lf 8389500973) (lf 139651399532616)) (node (lf 101716705222823) (lf 6510223439) (lf 2056315) (lf 101716705222823))) (node (node (lf 40134926016521) (lf 29140480991253) (lf 139103322218701) (lf 3195173)) (node (lf 99516071190675) (lf 139650796044462) (lf 59380406452260) (lf 125353990062096)) (node (lf 15100813465) (lf 745549) (lf 8523735087) (lf 136354877866086)) (node (lf 1532077) (lf 123709085556881) (lf 68727664902236) (lf 1532077)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 14094467220) (lf 69827176415294)) (node (lf 110512261243017) (lf 3355754518) (lf 140202833862863) (lf 3342661)) (node (lf 118207768879239) (lf 125907571875973) (lf 131407143526599) (lf 1835104)) (node (lf 125905424130181) (lf 15906611405) (lf 811091) (lf 125905424130181))) (node (node (lf 13221798021) (lf 16040583343) (lf 1108003719927611542) (lf 141304358969569)) (node (lf 44532435656713) (lf 12819325107) (lf 53332622934096) (lf 3293533)) (node (lf 101715094462601) (lf 118211393167559) (lf 136904835899561) (lf 117659824472116)) (node (lf 127005338443943) (lf 16040730831) (lf 16712130791) (lf 127005338443943))) (node (node (lf 13355901063) (lf 97318323159184) (lf 9224371956933029675162) (lf 3211529)) (node (lf 10403094675) (lf 138551150198956) (lf 1153045214564843680) (lf 3309935)) (node (lf 999887088542466190) (lf 40136872591368) (lf 139104127590605) (lf 136353804124246)) (node (lf 128105521160357) (lf 6510223437) (lf 8523833435) (lf 128105521160357))) (node (node (lf 79791760605864921497911300) (lf 29140413874196) (lf 53332690034775) (lf 3211559)) (node (lf 10268876933) (lf 4094042145) (lf 1062977070778040516) (lf 139647641436176)) (node (lf 1351717) (lf 1794253) (lf 140203773452463) (lf 139654620758136)) (node (lf 3288703013) (lf 1008921229322190992) (lf 141304224768237) (lf 3288703013)))) (node (node (node (lf 2483200005) (lf 3154436111) (lf 52232641470535) (lf 141304358953199)) (node (lf 112161729912964) (lf 136901614280857) (lf 14967070935) (lf 3293511)) (node (lf 1253401) (lf 1026932878649892996) (lf 9076870068535266394278) (lf 2064508)) (node (lf 810742502202318980) (lf 1695823) (lf 2056439) (lf 810742502202318980))) (node (node (lf 2617319431) (lf 401455) (lf 6376104027) (lf 141304291852512)) (node (lf 6493974569610265067656) (lf 4094124085) (lf 53332488618016) (lf 3277151)) (node (lf 720660063086346376) (lf 118210990497927) (lf 1049465172316979368) (lf 138550545711156)) (node (lf 1384489) (lf 13893165199) (lf 16577781975) (lf 1384489))) (node (node (lf 22541666164743) (lf 3557187603) (lf 1567305453124927564) (lf 3178773)) (node (lf 12013756563) (lf 8523341883) (lf 194620404039779) (lf 3219847)) (node (lf 999903581216882830) (lf 128106595131529) (lf 138554371768524) (lf 126458870415456)) (node (lf 8560081976655523119240) (lf 5436416017) (lf 16980598971) (lf 8560081976655523119240))) (node (node (lf 92919001325703) (lf 103916265447573) (lf 69825498701903) (lf 3162411)) (node (lf 1237015) (lf 4026925088) (lf 1062977070777794724) (lf 109961363914776)) (node (lf 55528894308389) (lf 5436448837) (lf 139654017433774) (lf 55528894308389)) (node (lf 7315234853) (lf 1761491) (lf 141304224653501) (lf 7315234853)))) (node (node (node (lf 10000343173) (lf 4058562945784431820814) (lf 51682885648406) (lf 9445881521099734106334)) (node (lf 13892722831) (lf 136351858458776) (lf 17114587351) (lf 3244363)) (node (lf 18143619751945) (lf 56630687899719) (lf 9076870067985174806694) (lf 117659019165736)) (node (lf 56628003282983) (lf 6375989319) (lf 2056419) (lf 56628003282983))) (node (node (lf 4765048839) (lf 401453) (lf 6376087579) (lf 3195139)) (node (lf 7674638256168252850312) (lf 8389107765) (lf 141302345474257) (lf 3342691)) (node (lf 828750302635262088) (lf 127007486173319) (lf 8389501029) (lf 125357748158536)) (node (lf 22542538801160) (lf 8781650092566125265038) (lf 1153058410315186360) (lf 22542538801160))) (node (node (lf 40133852209157) (lf 12148170899) (lf 139103322218715) (lf 3293467)) (node (lf 29138736029715) (lf 8523341883) (lf 59930162274341) (lf 98965710602256)) (node (lf 6509830169) (lf 1044945627757707400) (lf 8523735143) (lf 126459138850916)) (node (lf 385069) (lf 114912858284177) (lf 1144052860663316666) (lf 385069))) (node (node (lf 92918464454789) (lf 846777897163571348) (lf 12913288357932669026382) (lf 3309867)) (node (lf 47830433718279) (lf 55530236715013) (lf 60480052543558) (lf 126454038577176)) (node (lf 55528894275589) (lf 7315497029) (lf 7382859856) (lf 55528894275589)) (node (lf 15906250925) (lf 14430134419) (lf 1153060609606910140) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10723b9c31f0839 0x183a3bac32508e6 0x162c30747778b92 0x1e4042800c8ef3) (w 0x16d424d84288ef7 0x140c2c8828e8efb 0x1e0618f84228eff 0x78c170819d0515)) (q (w 0x190c332867b0306 0x1431d86410c7a 0x1e1611880aa8f07 0x1e1e2ce85a70a2d) (w 0x15623c4c55f0c19 0xe34141818d030e 0x2ea3c5c5a9080e 0x26e1b980970136))) (q (q (w 0x1e362cd85a10c3d 0xa323c7c065024d 0x121c1b947918b1a 0x164c20f47938922) (w 0x17f42d0840c8f2b 0x1e66129828c8f2f 0x10b23cdc5d30bf9 0x1e7e086879d8b6a)) (q (w 0x41c3d0c10b0019 0x10ac2cd84308f47 0x10c6244832f0857 0x1e96079830d081d) (w 0x4f23d3c62b0f35 0x135427f47a982ce 0x1eb6078840c8f57 0x18023d7c6d70d39)))) (q (q (q (w 0xa5c39347b18ba6 0x59c09b47b38526 0x174c16486008f6b 0x18ac2de47b78c5a) (w 0x1eee24f879c8f73 0x14c427747bd87ee 0x1f0619a842e8f7f 0x182a3e1c48d0859)) (q (w 0x1f1e20e87c58b16 0x1cd23e4c3050815 0x1ece3d9871b0532 0x10aa3e5c5d30bfd) (w 0xb6c30747cd866e 0x1f4631687b08f9f 0x1c1a32ec6d70cb9 0x1f5638a87d38532))) (q (q (w 0x9fa3ebc0f10e11 0x85c14547d98b3a 0xc1420942178436 0x1f6e129826e8437) (w 0x1f76228853d0c05 0x1ce23efc0f10e59 0x1aec35147e181e2 0x1f8e0f1836b0cfe)) (q (w 0x9fa3f2c5b10b81 0x323f3c0eb04be 0xe9c3e347e981d6 0xcdc00643a38746) (w 0x78c3258680874f 0x1f1e1fb840c8d03 0x1e7a3f5c59109c9 0xe0c1b0479f893e))))) (q (q (q (q (w 0x11d425a47ed86be 0x16b431585be8fdf 0x1fce29e86048fe3 0x183a3fac48d0855) (w 0x19fc0f147f78b9e 0x1fe62d685c08cff 0x1fee0b38493099d 0x76a3fec55f0c21)) (q (w 0xdca3ffc52b0362 0x200e22188018716 0x32402c779083d 0x1cea403c10f0212) (w 0x9c2404c33b0662 0x3cc3f4480b82ee 0x203629f85ec8fd3 0xa0a407c25304d9))) (q (q (w 0xe1416783630042 0x34182841308d2 0x16a41fc83fb06e6 0x204e22385aa9023) (w 0xc14006837304be 0x2044207840d061a 0x6d40f281e90fd2 0xe142094811852a)) (q (w 0xdcc3bd830506c6 0x18d240ac3f907f6 0x110c23084470c52 0x103c206830506e6) (w 0x3a40064815902a 0x205640a881781de 0xbd240cc08b026d 0x207616d881b8486)))) (q (q (q (w 0xbda40fc62b0ea6 0x4bc0aa482182b2 0x5640b086e3017e 0xc4c223846a9047) (w 0x10b2412c40f081a 0x200c206482787ee 0x20a640b8803881e 0x7a422586150bbd)) (q (w 0x20ae2e485ea8c2b 0x20b61fb88290859 0xfdc0958825100d 0x98c2f885aa904b) (w 0x20b40958109081a 0x6d40f4812b87ee 0x20be16d82f48be3 0x9aa418c2db0515))) (q (q (w 0x1134251483382ee 0x11360aa814d0766 0x143402883311029 0xc2c27944a38a26) (w 0x20d62ee85aa902b 0x170a41bc58d0bd5 0xb4c14548119022 0x20ee23a841c9073)) (q (w 0x20ea41ec3d30969 0x16343e7483b87e2 0x11d4420c831107f 0x21160b084b49087) (w 0x187a423c2530515 0x1b4c32048498ba6 0x156a425c0050cf6 0x213627784f3040a)))))) (q (q (q (q (q (w 0x7aa427c5df0b55 0x5dc0de48518592 0x215629e858690a7 0x17a2428c2c710a1) (w 0x66c1474857857e 0x216e18a884c90b3 0x9aa42ec53f0b0d 0x1624271485f84a6)) (q (w 0x218e121858690c3 0x1392432c54f09dd 0xac4173486782ee 0x1922173c155029e) (w 0x97c06d46498c96 0x192e16d884681b7 0xbca434c3d3096d 0x14342de486b857e))) (q (q (w 0x57c435486d8b5e 0x8840e381b490df 0x21ce2ed81ea90e3 0x70243ac2bf05ed) (w 0x21e603488778486 0x1a443dc3d306a1 0x21fe034835090fb 0xa3a440c1010845)) (q (w 0x11d4440488384a6 0x221e2a385e8910b 0x16f2444c57b0bd1 0x90c43a488b8b5e) (w 0x223e07b8126911b 0x12da448c3d90969 0x190400248938782 0xad42f546418c86)))) (q (q (q (w 0x225629f873e8c87 0x49a44bc15f1039 0xbc0cb489980c6 0x2276034834e9137) (w 0xbd244fc37f0bcd 0x97c00648a18466 0x22960d781ea9147 0x12da425c84b03c5)) (q (w 0xf4c1a648a787aa 0x19ee33d81e29153 0x1382455c5910515 0x1a7c1b548ad8b12) (w 0x9fc0c588a28d3f 0x18ac3b248a3850a 0x90c42948af8ec6 0x24e010809290a7))) (q (q (w 0x98a458c20104fd 0x154427840d781ae 0x22d62c6860e9167 0x18ec00248b79062) (w 0x404210463b8c7a 0x22e607e81268c7b 0x188245dc0dd0245 0xb4c14848bd8ba6)) (q (w 0x23060708128917f 0x11d40cd864b0e5d 0x374228840c9187 0x231e2308372918b) (w 0x2326207840d0716 0x102c463c469118d 0x2324066800d005a 0x16bc19d83f7085a))))) (q (q (q (q (w 0x11b446188cb80a2 0x1c7c43c873a9187 0x233e0af883c919b 0x21060cd88c31081) (w 0x1d4c19a88cf0e8d 0xa3a440c3191102 0x11b446587530202 0x1ce40cd82531102)) (q (w 0x1bc443688410c56 0xa5442888a29083 0xcc44084881835e 0x1cac43c87471023) (w 0x14340cd85af1102 0x1443f4862b0a22 0x1442d7881090f3 0x2322408c5110a1a))) (q (q (w 0x12c2440c34307ee 0x233423a845102be 0x20ec20648a3836e 0x233402887e91146) (w 0xcec18c819b036e 0x1443f488111102 0x1bc4436884110f2 0xcec3f788cc9077)) (q (w 0x204438e888107a6 0x1443f4819b02be 0x220614a85c28fdf 0x210443c883b0fde) (w 0x1bc428685af10da 0x14342d788808fdf 0x21062c9828e9077 0x40418c88798842)))) (q (q (q (w 0x228e23a84229103 0x1c7c461c10110f1 0x20c439548c98632 0x111c2d5862904a2) (w 0x1034207838b06e6 0x66c19d83f71006 0x89c46485110a26 0x1bc40cd85af036a)) (q (w 0x232641d80510fd2 0xb3a465c31509e5 0x23360f481e50fde 0x49a468c5930841) (w 0x10b403480f702be 0xcec1fb88030e16 0x1443f486f10b5e 0x32401c8111192))) (q (q (w 0xfec14188c9805e 0x1fa420684130b52 0x1fbc23588cd00a2 0xd0c1b8836d094a) (w 0x200e02888111006 0x6d2408c069024d 0x200e028883b1006 0x192a41dc177037d)) (q (w 0xbe445448cd8336 0x20de41b826c9153 0xc6419d88c30e19 0x1eea469c6f10336) (w 0xe3c20547bb81ee 0xb3404a83130416 0x176c439800d06e6 0x10b431481110bb2))))))) (q (q (q (q (q (q (w 0x1eec14882d3093e 0x21c414d81af038a 0x220438683f70b86 0x66c2d7871911a6) (w 0x1fbc289850d00a2 0x25637888cd1006 0x12c23ddc475095d 0xf5442247ef88ea)) (q (w 0x211618a841287ab 0x4a2469c24305ed 0x11ac20648d580d2 0x20ee034883a91af) (w 0x236638f84750e55 0x1c2246dc2e30c51 0x9b204ac803012a 0xcec09548038b1a))) (q (q (w 0x7a439c88430e5e 0xa6439b81b50c56 0x66c2e185bd052e 0x144428680510b5e) (w 0x1f405c412b812a 0x237603388768e6f 0x170c2de82990be1 0x143402885af0676)) (q (w 0x4ac13280950a22 0x17c6421871e8257 0x14342d782990b85 0x59405f48df812a) (w 0x16f4411881e91c3 0xecc2d788430b86 0x88411383b70756 0x66c46f81b50be2)))) (q (q (q (w 0x4ac1a180950a1a 0x238437745f180a2 0x88443b805500ce 0x1d1c46f81b50e56) (w 0xeac04a819b0c56 0x16f40288343076e 0x14342d7812b0be2 0x6d411384a28257)) (q (w 0x4ac2e185bd0532 0x129428680510b5e 0x179a095c717012a 0xcec41645f18a7e) (w 0x20b6131884e903f 0x213e2a382c30bd1 0x1bbc46fc24105ed 0x1082470c2bf02ca))) (q (q (w 0xc643a9844d01ee 0x109430a85aa91c7 0x4340a6815501ae 0xdc41a1442583d2) (w 0x41c1f884a3105a 0x144212844d11c6 0x7a413284a50a22 0x2382212c2270452)) (q (w 0x6d4395842502b2 0x25402885af0532 0x170c466812b0bc2 0x1aca212c50d0b5e) (w 0x1204226c36b0f5e 0x18562ed88da8a23 0x21e23d7c08f027d 0x4c446b482d81ee))))) (q (q (q (q (w 0x20b41a1836d02aa 0x18a42d085d90946 0xa640da8229044e 0x14418c85af0336) (w 0x178404a84a50a26 0x16bc2e1812b084a 0x208c17b482d8a1a 0x89c25183430756)) (q (w 0x1c7c0da82430452 0x20b42e1829910e2 0x129428680510b5e 0x208e09582bf012a) (w 0x187425285af0945 0x208c1d98343084a 0x18a230ec09500a2 0x89c40f8829104a))) (q (q (w 0x170c1fb8299036a 0x144c28680510b5e 0x25409585e1094a 0x4ae212861d0676) (w 0x207a212c2970b85 0x25402885af021a 0x25c014840e8c3b 0x168405f80bb0262)) (q (w 0x21dc31486df00aa 0xdb41d983ab11ba 0x66c25183430e5a 0x1ce4252851300a2) (w 0x79411482271086 0x1ecc438872f036a 0x16e40cd82970532 0x4ac04a80510b5e)))) (q (q (q (w 0x41c0a340958c3a 0x2542e140bb82a6 0xb4204ac50d0b5e 0x16f2095c2cd03ce) (w 0x25628685af012a 0x702166c48d0991 0x154c0cb42d180d2 0x14361c684f08947)) (q (w 0x187638c862f0e1d 0x103a397c09510da 0x56417947b387ee 0x208e2c884e2903f) (w 0x163c27f482584de 0x2fa416c4211053 0x157c305486d813a 0x148426c851a90e3))) (q (q (w 0x122421448cd8b5e 0xff4241842891af 0x23761fb842e91b7 0x188a470c3f9028d) (w 0x135428048e38926 0x239e29685c291cb 0x15da474c16f0509 0x163c28148eb876a)) (q (w 0x23be29385c291db 0x157c478c1a30a09 0x23d6022813c91e7 0x3b409f80210501) (w 0x23e62c484fe91ef 0x134247dc0f10501 0x14f42ff48fd87c6 0x24062e4860a91ff)))))) (q (q (q (q (q (w 0x17a213dc27b09e9 0x7c09c49038a7e 0x8c2074905827a 0x24262288412920f) (w 0x242e2d785210b85 0xd4a486c0f104fd 0x2446033890f87ae 0x1812489c8ed0841)) (q (w 0x11c28d491588ca 0x2466078840e922f 0x9f248dc55f1201 0xbe41a9491d8b4e) (w 0x169e2d38280923f 0x12490c3f71231 0x120c21546498c92 0x24962e485e69247))) (q (q (w 0x1bba493c06706a5 0xc7c2824929848a 0x24b604e81549257 0x1612497c1e9059d) (w 0xce41b049318abe 0x22c645882809267 0x16023cec48b0f39 0xad447449358abe)) (q (w 0x24de261813e91d3 0x140a49cc3d70b0d 0x24f618f893b89aa 0x66249fc09f077d) (w 0xf5c36c49418616 0x250e232840c8db3 0x18324a2c46d0995 0xb8c31149478b92)))) (q (q (q (w 0x189a439c87303d6 0x662312c6250b2e 0x1e12313c0270406 0x16c42de4785877a) (w 0x35e15980d69293 0x1ffa159c5b10b85 0x16bc47747ff80f6 0xe8e23d83a291df)) (q (w 0x12323c6470009 0x1914002463f8c7e 0x191633b81e2800b 0x78a33bc67903c5) (w 0x1a6c1b541e38cfa 0x19f634e836a8cf3 0xdaa34dc6a106d5 0x1a941b5469d8d46))) (q (q (w 0x135e35f84d686d7 0x1912348c6d50d21 0x1b5433c46458daa 0x199e36b86668cf3) (w 0x18fa350c6d70d81 0x1b5c33b463f8dae 0x19f636b867c8cef 0x19a2328c6d30ca1)) (q (w 0x1b4c33846698da6 0x1a2e369868a8ce3 0x1b2a34ac6d30d29 0x1b3400246a38d9a) (w 0x78e36681e2800b 0x194a34dc6cd0d35 0x1aec32d46538d76 0x197e35d865e8cb7))))) (q (q (q (q (w 0x1a32331c6bb0cc5 0x1aec34b468d8d76 0x1a9635d86ae8d2f 0x191a357c6bb0d71) (w 0x1aec34e46478d76 0x19b6343866c8d3b 0x195233ac6870ce9 0x1c04d46558d0e)) (q (w 0x1a1e0bb88248137 0x16942f6853d09e9 0x1ae6209840f08a2 0x1aee0bb87eb04d5) (w 0x1afe1fd830d0019 0x1b06232840d0826 0x212a365c2bf0e2d 0x662366c25704aa))) (q (q (w 0x1b4e14088b10042 0xdca36ac82304d5 0x180236bc485091e 0x252e2ac8825840e) (w 0x1034209838d0b42 0x9fa4a6c4650f2e 0x168c2ed88b1059e 0x253e077800c8bb7)) (q (w 0x2546123853f1271 0xfd44a9c3210c81 0x1cca4aac41f0846 0x91c17a49578abe) (w 0x256e0c5828092b3 0x324a5c94b0bf9 0x252a4aec7ad07f6 0x174c4afc40b071a)))) (q (q (q (w 0x10424b0c4650f36 0x57c446496385f2 0x240c2c6883292cb 0x147c2ae860c92cf) (w 0x21a24b4c59f0b8e 0xf04060496b82be 0x25b6015827c8183 0x19e40bc86890601)) (q (w 0x179a4b7c4e309c2 0xd4a4b8c4e30b12 0xf3c25b497387a6 0x25de102855892eb) (w 0x25e60cf81a51095 0x16024bdc5d30c45 0x25fe29e897d8aba 0x14024c0c0f90c81))) (q (q (w 0x260e26a855f0346 0x1fda4c2c5770a3d 0xf3c1b547f788e2 0x173c2204987878e) (w 0x26262a0857e8883 0x161a4c5c1a311c9 0x7023eec4b70fba 0x187a4c6c1270512)) (q (w 0x15aa4c7c55d08da 0x1b0c2a649918d9e 0x96c14646c38d3a 0x25ea4cac0f91327) (w 0xdca4cbc5b5093e 0x15742c24999892a 0x26762c9828c9337 0x18024cfc0550385)))))))) (q (q (q (q (q (q (q (w 0x78c34245d78bae 0x1432c41e3858a 0x138c0bc8300800b 0x20bc38c465989c2) (w 0x268601783168d0b 0x10b42e3846d0c1d 0x1a160af86849347 0x78a4d2c49f0851)) (q (w 0x18a42ae858103f2 0xbdc16a82d905a6 0x9942da849f05ea 0x140a4d3c5d30bc2) (w 0x269c34249a98346 0xccc1ad468582be 0x1a16342870c934f 0x1df24d5c38f0c01))) (q (q (w 0x11a43e449ad865e 0x26c6079840c935f 0x12744d9c49706e5 0x26de2af84fe936b) (w 0x137c2c349b989aa 0xf4c1a989bb8386 0x163414549bd80d2 0x27060d0828e937f)) (q (w 0x15fa4c0c0fd1301 0x90c34249c38abe 0x1f3608987cc8d0b 0x240a4e2c53f09c1) (w 0xe9425a49c78b92 0x27264c3836b0b0a 0x25be2c485cb12dd 0x70c273805d0601)))) (q (q (q (w 0x1a0415187769397 0x87417a49cd8ad6 0x13544e58173139a 0x19f434486c70cb2) (w 0x12b425389c90cf2 0x25bc48185e708a6 0x161c2c083c7079e 0x10aa32cc53f137a)) (q (w 0x17342f5496f893a 0x27262da8628937b 0x90c38b86590e21 0x16dc21446598d0a) (w 0x25f64be86288d0b 0x272e2b1819f0a01 0x273608881130019 0x273e10882130c19))) (q (q (w 0x273a4e8c2a10509 0x26fe108820f137e 0x274e2db83350851 0x6418086490d1d) (w 0x275e115885093ab 0x2766108820f0521 0x17b24edc2110515 0xae44de49dd83e2)) (q (w 0x277e45685e6937b 0x3924f0c54b06ee 0x16dc4134005800a 0x278e01e850281cb) (w 0x2796109820f11c9 0x13fa4f3c4d509c5 0x278a4f4c39f074a 0xddc18049e38076))))) (q (q (q (q (w 0x27b624f877093d7 0x139a4f7c4d509c1 0x183a4f8c37d0702 0x13824f9c2d70ba2) (w 0x11443e349f58702 0xfdc20849f781ba 0x27ee15a82f293f3 0xbca4fec53d0bf9)) (q (w 0x22b42f449ff85ae 0x28060628004915b 0x22e20a1c65d0285 0x5c0df465d80ae) (w 0x27760f989dc9407 0x70a502c6390c45 0x102a503c17900ba 0x6ec1474a0985f2))) (q (q (w 0x2836079800c9417 0x139a507c46d0855 0xc645074a1182de 0x284e23b860e941f) (w 0x11aa50ac5d10c19 0x139250bc40f0716 0xae44ff417982f2 0x2866250837293ff)) (q (w 0x286e15c82d505e5 0xa3250ec3f70865 0x1684205483f907e 0x274e1fb89d2943f) (w 0x288607b83190855 0x1034207838b062d 0x289600480eb1447 0x1dda513c37108d5)))) (q (q (q (w 0xbe41a74a2985b6 0x139a516c40f1457 0x20042074a2f82e6 0x11c434e4801881a) (w 0xf0c25a447188ee 0x28ce2ae86109463 0x1f2a240c4370901 0x11b425a4a358c56)) (q (w 0xf461e884b6946f 0x10ca51cc5a30501 0x146a51dc0f70632 0x9fa51ec4330b4a) (w 0x44c5064a3f8b52 0x290e19783729483 0xcd44e986190a39 0x291e1fb87a4948b))) (q (q (w 0xc261f2830906c5 0x179a524c1110019 0xb0417b4a4b8b96 0xcbc24e8428949b) (w 0x294603a8360949f 0x6d241fc2db107d 0x294e28d85150456 0xfba040c0810611)) (q (w 0x103a184c3610fda 0x25b413f4a5581d6 0x295e0d181bc92db 0x28d252cc22f0ae9) (w 0xad447f49ab9356 0x296e524882691ff 0x160252ec4470bbd 0x297e27188e50372)))))) (q (q (q (q (q (w 0x2172530c3ff0019 0x1ee2531c3d30486 0x157c52f47b98b5a 0xebc2bb4a5f89aa) (w 0xa0c2e3864294cb 0xb644f282f48c87 0xbec2a584e093cb 0x29a61c6831694cf)) (q (w 0x12d2535c39f0699 0xfc19449e993d2 0xb640d3828a8653 0x29be0d4828e94db) (w 0x19fc33d86471302 0xe741cc84fe94e3 0xbda4f4c9e914e7 0x12542144a75847a))) (q (q (w 0x29e62c585ea94ef 0x181c28a872f0a2d 0xed41a2472f8b5a 0xdca285c50b14f7) (w 0x29fe2318a7d88ba 0x13c1d984270685 0x2a0608281aa884f 0x25a541c4ed0821)) (q (w 0x2a1605e80bf003a 0x2a1e04280ef027d 0x2a2624883dd099d 0x5440a7822d0155) (w 0x8b631885c08157 0x4e23fcc62f0ff1 0xe4404b4a8b81d2 0x2e405f81fd004a)))) (q (q (q (w 0xe4629f8580804b 0x2a3604280ed027d 0x1072547c4c30825 0x11942094a9188da) (w 0x2a56274894a9527 0x23dc01185a91231 0x2a5e29f88ac91ef 0x1f0a285c50b0c3d)) (q (w 0x11448b47c3821a 0x2a5e15f8a96922f 0x4fa54cc2bf1019 0x1e40064a9b80fa) (w 0x10b41d98344953b 0x16c41ff8a9f885e 0x2a8e085813c9543 0x13fa038c07102ca))) (q (q (w 0x4f2552c561063a 0x13ac0cc4aa7821e 0x10c09f4aa9805e 0xc344a04aab8272) (w 0xa0445881989283 0x23b64768772955b 0x2492557c55d0c29 0x25428b4ab18a7e)) (q (w 0x136427740958a2a 0x25042094ab38a42 0x148426c8094956b 0x15943054ab78b5e) (w 0x3ec07f86489573 0xc6c1d183a89577 0xcd41ac43a38aca 0x2af61fb840a8753))))) (q (q (q (q (w 0x2aa255fc5ad12f5 0xc2c2054ac19162 0x2b16032890e9587 0x2b1e229846f0961) (w 0xbda564c45510d1 0x16aa4eec2c113ba 0xafc4b34acb89b2 0x102c016840c959b)) (q (w 0x9fc12f88c8959f 0x57c0914ad1850a 0x2226444860c95a7 0x145256ac1670995) (w 0x2b5e2d9856d0662 0x1e7a56cc07d026d 0x123c3124adb87ee 0x2b7e2db842e95bb))) (q (q (w 0x1f02570c205032d 0xc2c20747c18b6e 0x2b96249862495c7 0x2b4a573c33506bd) (w 0xecc2174ae981ba 0x16c42164aeb885a 0x20660b2881895db 0x1f1a577c29704fd)) (q (w 0x18ac55f4af188d2 0x2bce293888a957f 0xe2e206838b081d 0x9aa50bca170819) (w 0xcec3be4af5857e 0x2be612082f495ef 0x222a57dc3f70f85 0x118c2094afd8a42)))) (q (q (q (w 0x18bc2d685bc95ff 0x2c0e0b484ce9603 0x10b2582c3f70851 0x10aa583c429009e) (w 0x2c1a19ec113067a 0x1e22584c5b107ee 0xee42bb4b0b85b6 0x2c3628d85150366)) (q (w 0x10ac1d683fd06e5 0x16c41b087ed085e 0x10ca3f6c045009a 0x1342174b0f8226) (w 0x299653283609623 0x131a589c5c91615 0x131a58ac3c108da 0x13a42de4b178922))) (q (q (w 0x2c663cb8a930b36 0x296630f8a590c45 0x192a58dc1010519 0x4040934b1d8346) (w 0x2c8623a8a28963f 0x26ba591c0dd04d9 0x1dc14e4b2587ee 0x2ca62d08600964f)) (q (w 0x73e13f81cf0505 0x2c1a595c33906bd 0x1f32596c5970b42 0xc2c20947cd891a) (w 0x1f02598c0f1165f 0x37409b4b3387ee 0x2cde104855a966b 0x13ca59cc3fb15c5))))))) (q (q (q (q (q (q (w 0x12442644b3b89b2 0x2cfe02a8136967b 0x113a5a0c2db05e1 0x18925a1c4850bb2) (w 0x1a125a2c3ad075e 0x1a1619d83f70912 0xe1c20585a10bf9 0x59c2684b478706)) (q (w 0x221e16088869693 0x94c5a5c2db0519 0x2c0a5a7c101169b 0xf5c2c24b038926) (w 0xff45834b51848e 0x2d5629485c296a7 0x1f925a3c385168d 0x90c2c24b57852e))) (q (q (w 0x11b407b883e96b3 0x294c3f6851a96b7 0x1fb629383350b62 0xaca421c1a31085) (w 0x37440742b38536 0x2d7e185835896bb 0xd6a5b0c33106c1 0x43c2158079075a)) (q (w 0x2d96086813696c7 0x1eb25b3c3450851 0x2da614982810b52 0x2af25b5c0f10f8d) (w 0xff42164b6d8616 0x13cc57084ee96df 0x3a459c4ae18b4a 0x2dc603c813c9673)))) (q (q (q (w 0x170242ac8550c05 0x11942054b738c56 0x2dde316879a96eb 0x59c09c4b7988ca) (w 0x2df623684c896f7 0x2dfe0c680e70501 0xa3a101c203032d 0xd045304b818f2a)) (q (w 0x29862db842b085a 0xb545c1c0c51095 0x2e161458a6d051e 0x9f25c3c2250aed) (w 0xdaa5c4c18d04ba 0xd325c5c381086e 0x15141e685e706fa 0x24fe1ef893e971b))) (q (q (w 0x2e3e1a8811d0969 0x2f60ff82090179 0x36e1fd80eb01b5 0x238a0ffc2b1028d) (w 0x16842cd82b18c5a 0xf741f1837291c7 0x168413d86029723 0x1e54146427b8b4a)) (q (w 0xaac0f54b938202 0x2e5630085fd040e 0x17a400b86491715 0x2e5e13585eb04da) (w 0x76013801d03a9 0x29da366c6cd04d9 0x53a53bc5b507fa 0x118c3e44b9983fe))))) (q (q (q (q (w 0x4144e081828f93 0x19fc33d86470cd2 0x9ac0fb85ec9737 0xfc2104b9d8586) (w 0xcaa5cfc105051e 0x11d44024ba18732 0x11d420f480585b6 0x2e96228882a9747)) (q (w 0x107a4adc0f312b5 0xfa41b147c58f8a 0x2ea60318128974f 0x22ca5d5c5a90501) (w 0xfdc5714bad8322 0x2ec61698996975f 0x14f45d9c2b50c05 0x12dc2c382f708a2))) (q (q (w 0x2ed612383d902c2 0x17025dbc5a10865 0x167447d4bb9852e 0xed41a14bbb8b86) (w 0x10425dfc517177b 0xce428d4bc18616 0xe1c1b14bc38362 0x2f1e1c384ee978b)) (q (w 0x261a3f9c2b50fe5 0x21b25e4c06f0caa 0x2ca44a1486d8492 0xeb42684b2988ca) (w 0x2f361bc84589797 0x250a5e7c15f05ed 0x22a44fc4bd187ee 0x2f561bf835297a7)))) (q (q (q (w 0x2bb259bc393166d 0x16b45b94aed87ee 0x2562d7809496e7 0x2dfa565c5af1595) (w 0xa5c5dd4b7f8526 0x176e2e985da9777 0x26aa550c00b1541 0x33452049ab8ba6)) (q (w 0x258631689609483 0x25a2522c5b71489 0xdb451349698b2e 0x2f5e11f8a4c944f) (w 0x28121d1c47b0745 0x7941274a058b66 0x166428e424d849a 0x97c5bf424f8a32))) (q (q (w 0x14761fd8a248a33 0x27824d5c62b1355 0xf141d149e186f2 0x219e26a88668747) (w 0x212a1c9c3930ab1 0x84415180c513c6 0xa3c0de826f04d6 0x28960d18253108e)) (q (w 0x28940de81f104d5 0x9ba512c1a304a6 0x6fc1298a250022 0x28960bb84d50346) (w 0x21225bfc17f04dd 0x68c1474bd98c5a 0x2f760d1893c97b7 0x167448c8ac111f5)))))) (q (q (q (q (q (w 0xa5c07885c10b36 0x2f7e0d18b809583 0x2f861fa80fb0841 0xa941454be3863e) (w 0x22ac2804be58546 0xc5a455c2130422 0x13fa275c02f09d6 0x2fa626a8be7863e)) (q (w 0x10741a683f112c5 0x2fb6080812497d7 0x2fbe33e86b308fd 0x13825f8c31f0841) (w 0x2fce2c782fb0a82 0xa3a5fac7e90819 0x15aa5fbc10304b6 0x7bc0c24bf98432))) (q (q (w 0x2a6e0768a9a97f7 0x2ff608480e70271 0x184e30b86130b55 0x240a30bc56f0c51) (w 0x32430c53f10c2 0x2f2c2654bff820e 0x300631588489797 0x300e10782190b09)) (q (w 0x1b0a55cc58b1571 0x30162bf858503e6 0x10aa603c15b14e9 0x1f8a604c043008e) (w 0x1394271837f0a86 0x16dc19a88da89c7 0x173c23c860a91b7 0x302e0b4814e8c17)))) (q (q (q (w 0xcaa606c7910c19 0x11ec3f14c0f8d32 0xf841b94c1188f2 0xde42584c1387ce) (w 0xc341af4c15896a 0x191c33981aa982f 0x1a6e34d86ac9833 0x18ec32646ad979a)) (q (w 0x19aa037c06f1837 0x307e0c18c1d8c8e 0x1612600c5ad1801 0x11d43084c2187a6) (w 0x16b42d7876a9847 0x309e324836a984b 0xf0e1e1831b0699 0x1bda614c17704dd))) (q (q (w 0x36447046d98db2 0x19e4354845681b3 0x9b400b8c1e91c3 0x7a41654c1f84d6) (w 0x5f41354c2b83ca 0x6c41a0851a985b 0x11bc34f4c2f8b6e 0xe1c2644c3188e6)) (q (w 0x3bc2094c33871e 0x3cc2084c35861a 0x30e62e48788986f 0x70a58dc2531635) (w 0x14428a4c3b82ee 0x1a45f64c3d8a2e 0x2c3e1a08b0e987f 0x310612981a30515))))) (q (q (q (q (w 0x310e09e80cd027d 0x239a622c1a30381 0xfdc5b348e78b62 0x1f8a623c5b11612) (w 0x68c4414c498a8e 0x4e2626c1011897 0x26e2627c0e90212 0x2b042e24c518632)) (q (w 0x314e03181c09583 0x1eba62ac31f0699 0xc641274c5781e2 0x303e3248c0e98b3) (w 0x18f262dc16f09e1 0x220262ec28f0b26 0x220628b85150336 0x226e278889b09dd))) (q (q (w 0x13d262fc0c90b29 0x40c20f4c61862a 0x3196083813898c7 0xb9a47ac04d11e9) (w 0x32633c04f0096 0x20fa067c02d019e 0x18f2634c4750202 0x2dd2635c101133a)) (q (w 0xfdc5674c6d87ee 0xaf46164c6f88ca 0x31c616c87e2985b 0xbc2639c41b0521) (w 0x18bc2de4c75857e 0x31e60af82f498ef 0x23b2402c0f71009 0x306c03648ed863e)))) (q (q (q (w 0xc9c08289129837 0x31ee0d188ec9227 0x2b9263ec6690cf5 0x56417a4ae585a6) (w 0x9f62ce827c98ff 0x70a640c1a30521 0x25e40de4c8380d2 0x23cc63988b692f3)) (q (w 0x2c42639c1a305b6 0x1a043684b1180a2 0x321e0b7826a990b 0x279a644c26905ed) (w 0x323629f8c8b82ee 0x20b2647c5c90bd1 0x324618f855f0202 0xf4c18f8b8f0845))) (q (q (w 0x324e16d8610971f 0x11d46494c958abe 0x295e1218a569927 0x240a64bc2bf10bd) (w 0xc7c4dc4c99857e 0x2b3c18b840a9937 0x24ae0d1892a993b 0x102a3ddc3d30f75)) (q (w 0xb4c63c4c9f88d6 0x150c2a087e29943 0x329615a82f09947 0xbc2653c04b0689) (w 0x37c5384ca98486 0x65a656c0e11957 0x114c2574caf8056 0x32ce12a826a9963))))))))) (q (q (q (q (q (q (q (q (w 0xc0a65ac0f7083d 0x2e0a65bc6490d1e 0xb6c1794b83802e 0x694193893a9973) (w 0xd4c1be84b69977 0x27d425b4cbd8796 0x28521e5c3cb05f6 0x2ae420e49f585ae)) (q (w 0x15e44a34ab98732 0x330603183da997f 0x1902661c2150381 0x179a662c67b0342) (w 0x261a663c5cb086e 0x332625884b508a6 0x332e2e682bb0bd1 0xbc2666c5670cf5))) (q (q (w 0x33461608ccf847e 0x334e2c281f30afd 0xd4266ac6510cf5 0xdc62e4cd78642) (w 0x19ba62ec1010072 0xde42bf4cd98cee 0x29aa66dc5450bce 0x33640d54a6b8736)) (q (w 0xb7416b867e99b3 0x157c47c878885af 0x414009864091f3 0x33765fb81bd0382) (w 0x1e2266fc023027d 0x15443b4ce18ba2 0x33960cd829099c7 0x1f8a673c5890a01)))) (q (q (q (w 0x11541e84ce988de 0x33ae16a87e287a3 0x1902676c21d0b09 0xb5433d4cef820a) (w 0x18ec32b80e299e3 0x244e0d4891299e7 0xbc442381b904d5 0x1545154cf584a6)) (q (w 0x2be60b08af89457 0xcac01c803f0381 0xe941cd858499ef 0x33ee0ad895899f3) (w 0x25ea67ec1050c91 0x10ec2ca4cff8c5a 0x34061d089008877 0x1072681c16909a1))) (q (q (w 0x17342f44d059742 0x34262e987189a0f 0x2fee0df8bfb0381 0x342e60684fd0521) (w 0x9c2686c2470b0d 0x93a687c2bd02fa 0x6140de4a339466 0x341e15c8d06830b)) (q (w 0x3446192819f0fc5 0x70a501c0111405 0x1e0a689c011002e 0x13d23c1c25302e2) (w 0x5dc3c14d158aa2 0x345e04c80528f07 0x8d40e082190b05 0x8ec11a867a8b07))))) (q (q (q (q (w 0x346e1c0854c9a33 0x25e615e82b712f1 0x179a659c2bb1965 0x17541b94d1d8b1a) (w 0x13d401382029a3f 0x2ece5d9826c8407 0x2f62690c1030841 0x264a691c5b30ade)) (q (w 0x540df49938206 0x6fe5fb86490036 0xcaa692c551032d 0x84c2b54d278346) (w 0x161a109c57f0b0e 0x34a62bf856b046a 0x19fa695c2890379 0x23a42f64d2d85b2))) (q (q (w 0x167c30f48e992e2 0x23a629f88e892e3 0x11fa697c253173d 0x7aa1b3c36506ce) (w 0x2e640aa4d3185ca 0x17b25ccc10b014a 0x16341354d33857e 0x2cee2928b3a9a6b)) (q (w 0x9ac60f81ef05e1 0xadc15e867e9a6f 0x34ee69a85ea9a73 0x185a69ec3210841) (w 0x189230bc5b305ca 0x41469e4d3f8aba 0x35060b3870e9a7b 0x139a6a1c1650db5)))) (q (q (q (w 0x63459d4d458a7e 0x351e33281829677 0x35260d680a300a5 0x18026a5c2010c09) (w 0x126450c4d4d90a2 0x353e0b586da9433 0x15ac5fc82d9108d 0x354e2b185849aa3)) (q (w 0x355616c823705e9 0x264c6abc2150355 0x3340064d5997ee 0x6b403b81d49ab7) (w 0x35762b3860c835b 0xbc26afc1f704d5 0xb5c6b0c60d0af6 0x172415f85e9109e))) (q (q (w 0x273e4e782f09ac7 0x161a6b2c5670b01 0xde41a64d6783ee 0x14a45df851a9ad3) (w 0x35ae4758516977f 0x35b6008801912e5 0x22ca3d8c62b0f61 0x58445341898312)) (q (w 0x35be0808122914f 0x13326b8c49106e5 0x124c4a585fd070e 0x7aa6b9c5d30c5a) (w 0x21445c4891d1166 0x7760ec81dd0442 0x13c4110c38d0ab5 0x17f41c38b489713)))))) (q (q (q (q (q (w 0x156451a4d759296 0x6340ee4d779356 0x17c2b38c1883bb 0x16bc5aa4d798c1a) (w 0x886103822096ab 0x61c0f54d7b89e2 0x61e13f828504ba 0x35f623983250845)) (q (w 0x158e2b181a70a01 0x3062624c5451891 0xe742c04d7f9806 0x15cc314439d8b0e) (w 0x1e3e0ad878e8ae7 0x35924e7c2dd139d 0xeac1a34d65846e 0x93a6c0c35f06c6))) (q (q (w 0x15b41a14d838aba 0x11fc32086b49b0b 0x36262cc84f29b0f 0x170a638c2d518e1) (w 0x34142574d8b8a5e 0x2efe2d78bbe9a0b 0xc9e1938325184d 0x25626c1c3191b05)) (q (w 0xaf40c14d8d82c2 0x60a6c7c26d04de 0x199c3274c7d98fa 0x36461a1851e8ccf) (w 0x22f2696c2d51a59 0x364e2d9856f05ca 0x161a448c1611121 0x5d43c14d9585de)))) (q (q (q (w 0xee41de82e68f07 0xee44bd4d978ae2 0x294a6ccc5d30c42 0x57444c4bbd977a) (w 0x9c43f9868682bb 0x226629685bc8fe7 0x13ca6cdc5670fc5 0x146a692c4ef1a4a)) (q (w 0x15bc28b4d9d809a 0x35ae6b5851a9b3f 0x16cc0f588a51b3d 0x219618388649b3f) (w 0x65a6d0c16100d9 0x66c6c14da3800e 0xb8e1718d309b07 0x2c5a698c5751179))) (q (q (w 0xf2425a4b1787ba 0x36963238d388793 0x369e2fe859f1135 0x192a6d4c37b0d85) (w 0x36ae3238d39033a 0x252a6d6c057024d 0x36646984daf870e 0xaae15582ca9a63)) (q (w 0x22ca6d7cdaf0bf9 0x1612459c5511a96 0x8dc69c4d4b8c12 0x36ce0b8826a9b63) (w 0x1e324bcc26912f1 0xcfc28d4db58ada 0x28c1188d909b6f 0x16c411640a38152))))) (q (q (q (q (w 0x315e1498c568463 0x2e6251ec5b71479 0x15b46cb4b998016 0x28e11480a29b23) (w 0x3562114c1a71155 0xe6c55c48ab8006 0x25e668989789573 0x102c1c68a950b89)) (q (w 0x165c23285fd0b36 0x2e622e2c6310b82 0x18c45794b9986e2 0x25ec6918b949ab3) (w 0x25160ac89449a47 0x1d52544c1671511 0x1846134d979086 0x6026dcc3cd184f))) (q (q (w 0x1940944c1d983a 0x117c6ba406582b6 0xec42bb4dbb8baa 0x14c6a48361049e) (w 0xd826dec3390362 0x157c6074dbf80f2 0x36e41a74dc18aca 0x32142b54db9869a)) (q (w 0x370e0ba826e990b 0x23326e2c15f0de1 0x49a6e3c3390366 0x21da6e4c06302b6) (w 0xb942b94dcb8346 0x15b439745738942 0x13326e6c4d90a42 0x1b4c09d4dcf87c2)))) (q (q (q (w 0x88e11186249ba3 0x1a026e9c7f10e8d 0x61a6eac23f046e 0x360c308418790a2) (w 0xce40064dd7916e 0x21442eb81ea9bb3 0x376e07b8b4c8baf 0x1b323f9c1770fe5)) (q (w 0x343e687827102fe 0x1a745d084390839 0x3fc20f4ba18d2e 0x377e31885bc9bbb) (w 0x1e4a6f0c7270e42 0x56426884cb168e 0x17544a5479388ca 0x17d40158ab49bc7))) (q (q (w 0x16f42778d25040a 0x266a692c30b102a 0x266e55b824307a6 0x232c6f2c02b0825) (w 0x20943cd4de7862a 0xfcc4c348258ba6 0x1bda682c4af1a0a 0xfa46814de99842)) (q (w 0x1d743a386ef08ca 0xbcc6d882f49a07 0x37ae16e8d5c9b63 0x5526f6c1750c8d) (w 0x20526f7c491013e 0x13d26f8c4d90a46 0x161a6f9c54f0622 0x15fa6fac1f703de))))))) (q (q (q (q (q (q (w 0x17c4604df7879a 0x13640c788ca9bf3 0x343e69c8d0e9bf7 0x37da220c3f30881) (w 0x37de305836b0a82 0x5fc5bf82ff0fd5 0xfcc5f9869e8fd7 0xc5a4aac41f12aa)) (q (w 0x124c6914dfd8706 0x348e2e985b30c5a 0x304422d81410881 0xf3432f86a50d3a) (w 0x14f46b285871a72 0xaf415b82ef0c06 0x345a0a0c5e1056a 0xbbc42a444180e6))) (q (q (w 0x954136445b856a 0x264c6bc8bec8cbf 0x1e4463583210522 0x316463548558202) (w 0x33940808c0d0aba 0xb6c42a4c598202 0x203a68bc1b709f2 0x94c146812305d6)) (q (w 0x11946914d658202 0x40456987311af3 0x38066b287391bff 0x14ac62c4d179a2e) (w 0x38045a7872d05b6 0xfd460c4d179a2e 0x7d41518cd89c03 0x2fb4407821518ba)))) (q (q (q (w 0x94c3ed8b1b051e 0x360c3e24e038202 0x380a3e2c8851702 0x40412987db1416) (w 0xfa45be883e9417 0x1cc42328739107f 0x48c0ac8ad31bfe 0x18c39686df0202)) (q (w 0x2fb4505871b187e 0x377a36fc4f91a2e 0xb847004a0b8b5e 0x4045c98b81083e) (w 0x9c40f782f69a2f 0x4043e24d83857a 0x2bcc39e47c588ea 0x38061e988629bff))) (q (q (w 0x108a36fc6df0de1 0x4141478e05807e 0x3826294829a9c0f 0x2a065a68a810c95) (w 0xe0c1d58c1307d9 0x1b560bb86d49c17 0xbca706c31106e5 0x1a241814e0f82be)) (q (w 0x36b607f8dac9c23 0x384e0bb81711735 0x4045c08e051a2d 0x18c457e894c9a2f) (w 0x322664481c29c0b 0xd8c20683390d7d 0x3235fc52706c2 0x8c2d283fb122e))))) (q (q (q (q (w 0x149c35f840d0826 0xa6c2e146bf8b5e 0x385e5a787089c2b 0x1c3a70cc3f91c19) (w 0x384a70dc7191af2 0x385c70d4e1384a6 0x1194597894c9c2f 0x8546d24e1b8c5a)) (q (w 0x9a40e181bd00ae 0x1c1c1218c7905ee 0x15e0af80df01c2 0xa3c16c8c5d1831) (w 0x4041298b1b024e 0x13e40af8057036e 0x385c36f80df01c2 0x1b7e2508c0080af))) (q (q (w 0x15c3844e178ada 0xab615682ca9c3b 0x387e01480230171 0x72c28a4e21862e) (w 0xfcc20f41cb8a3e 0x2a02712c4791c47 0x1bc2540c67b0ce2 0x15246664e1d9c3a)) (q (w 0x34641e685870b0a 0x5c13545498d3e 0xfd46314ccd99e6 0x108c01d887698c7) (w 0x33ca43bc32100b6 0x344c0828d19818a 0xcaa713c243169a 0x1a4420f842108e6)))) (q (q (q (w 0x306c32683f5018a 0x6f40e1803700da 0x19365da82431a26 0x134429e83c110c5) (w 0xeec26446918bfa 0xa460983730e6e 0x10341fc84130626 0x90c12386dc8053)) (q (w 0x147c1de80528777 0xc642204053867e 0xf041c1834d07da 0xbe41a48b990992) (w 0x110604c80b8877b 0x183c45a85c71765 0x121c1b9838d05b6 0x11941de846d0922))) (q (q (w 0x30ac6338984877b 0x2612307cc330c06 0x11b420e83191a92 0xfe402983730c1e) (w 0x166c2d083f10b4a 0x387423283bd0816 0x14ac6de40538362 0x3438c80530e16)) (q (w 0x3a407781330262 0x14e14e8e1d01ba 0x1ed21dec0830f69 0xfec1de800d00ee) (w 0xa740298e1d1286 0x25a40a082f480a7 0x1c641d182db1326 0x11c1dd870b101e)))))) (q (q (q (q (q (w 0x1ea447a807700f2 0x3bc006816700e2 0x2dec23280dd01d2 0x3872029ce1d00a6) (w 0x32029c0530fae 0x4dc09c8023164e 0x250c54983fb02ce 0x1e82029ce1d00a6)) (q (w 0xa720a0c0e901de 0xdcc09f83af0396 0x13241c1800d0046 0x107c210846d0632) (w 0x2a4c07b846502ce 0xfec2d283f10b36 0x38740a0894307f2 0xe0c1d783728283))) (q (q (w 0x387408581408397 0x4144e0405380a6 0x14e029870e8283 0x20ca1dec0dd0fe5) (w 0x3744b1460f9046 0x1e863f986bb0e6f 0x1ed61298ccd101d 0x1684411c31716e9)) (q (w 0x14842688d75168e 0x18c46ac80ef0262 0x38142e28ddf08ca 0x14c38788b58b5e) (w 0x66414148f59c3a 0x6662cd859d0f4a 0x258e138825713a9 0x11844c2c3f90815)))) (q (q (q (w 0x27562c7841c9383 0x16aa0aec10102b9 0xaac6bb4b2787f2 0x174c1728b9496f7) (w 0x30ce14c85c09767 0x17f45678a690815 0x322c47f883298cf 0x166c63348ff84a6)) (q (w 0x216428d4c678b2e 0xa3c2c98bf0999b 0xa5c5604d498346 0x252c1c684129583) (w 0x2afa6bac5d30f36 0x1d5a6bbc1a3117e 0x32bc2084dbd9916 0x12440ab4e2989ea))) (q (q (w 0x2fa437b40a98152 0x2ecc31241578dfe 0x16a44ad831697d3 0x1eb407882931526) (w 0x2b3c411495b88ca 0x3c46ba482388ca 0x68c4614e2b88ca 0x2d0c3d682ac9c5b)) (q (w 0xab623287d107f2 0x2d0e0d1831f1185 0x2d143c687ad0555 0x38be24784c7075e) (w 0x15c40d9833f0a3d 0x174c6d787fa9c63 0xb4c69f4e3388ca 0x38d60808c6b105a))))) (q (q (q (q (w 0x189271bc3dd098d 0x38e661582ab0aea 0x1d0a71dc0cd01e9 0xf8c2634e3d9686) (w 0x35d41de873087c7 0xef639087551582 0x1cc471fcd930bad 0x4046a487571876)) (q (w 0x1d541de86fb00d2 0xef63908243104a 0x30cc2de8e170a6d 0x1a458f4c338b5a) (w 0x208e2d088229c83 0x29a4721c5a116e9 0x9dc07989150c02 0x208a723c4651c8b))) (q (q (w 0x208e2328daf168e 0x250a724c5971bbd 0x390a58cc4651632 0x119448a860109d2) (w 0x13a623286011c92 0x20941558c2b1a61 0x108a48ac4650fa2 0x38d60808e3508da)) (q (w 0x1de2052c0a5077d 0x23b43c087730512 0x23b60af8b1e8ef3 0x103409b83fb1539) (w 0xad429e860e9c87 0x174c0bb86010f36 0x390e61a8e428c1f 0x1ce2724cc350f46)))) (q (q (q (w 0x392e3b2872b0f42 0xad417b82430e0d 0x393e4d7870a9c9b 0x22f43b286d50e71) (w 0xf4c2ae8e4f0b36 0x81c2ac88630b02 0x392a45ec2b50a7a 0x22f43cd85fd0b42)) (q (w 0xad412182f105a6 0x39245ee870a917b 0x7ac6c980f10e26 0xb1c38887190de2) (w 0x57c38388bd0592 0x1c4a45ece4d02b2 0x18942d9855d1316 0x90c17882d31b32))) (q (q (w 0x1c1c38887190942 0x22f615a88bd118e 0x1c1c4c5c2431681 0x22f615a88bd1c97) (w 0x1f3e30085c70f9d 0x1802727c4b108a2 0x12c42288e519a12 0x1f8c10e85809ca7)) (q (w 0x25fc3124e558d86 0x394c23687190f96 0x394e12182f505a6 0xf0405e4e578e0e) (w 0x231c4318559013e 0x180429e838f0db6 0x58438c85d30f96 0x2f63838e5702b2)))))))) (q (q (q (q (q (q (q (w 0x156605e84751c9d 0x4da3e7c4750f9d 0xf040458025100a 0x12bc38586f1013e) (w 0x114436d88c70f76 0x5640af81610f9e 0x22f405e84750ab2 0x15662d98712817b)) (q (w 0x27f2402cc6319e5 0xfc465a48bd8b8e 0x287e50f8600996b 0x9aa727ce3106e5) (w 0x318c1298e071bda 0xccc1b94ded9a5a 0x94c6d94e5786b6 0x1c2412182f11bda))) (q (q (w 0x157431287189bdb 0x37b423684ab16b2 0xad412182f105a6 0x19ec1e98d669bdb) (w 0x2fdc00986411836 0x68c6228913037a 0x8346c982d50e26 0xb24163871903d6)) (q (w 0xbc40af81611bda 0x90c5a08243056a 0x359e15a8e4d0e0e 0x88e12582250445) (w 0x88c43183c11509 0x1f2c250853d0aa2 0x231c36d8719013e 0x5640b08e5108d2)))) (q (q (q (w 0x359c05e87071ca6 0x4dc65a8ae28447 0xf7c04f808b004a 0x1b6c3dd86f10e16) (w 0x57c3e78451118e 0x1c1c448881d02b2 0x2f46b3822308ea 0x21c445e8934817b)) (q (w 0x14e41858e288447 0x17f46d3859f0b42 0x16e427c89350a7a 0x1b542d089fc8f77) (w 0x182c27146d58f42 0x67e2af84d5033e 0x34b205ec0bd0e1d 0x138e17b82f3047e))) (q (q (w 0x11623d0c3f10f49 0x1f2e4f8869b8d36 0x1f3e2068cb51c85 0x5dc41989630d75) (w 0x95612a88328d77 0x6fc5fb8179064d 0x135465d81a30a06 0x18417f897282f3)) (q (w 0xc9e02e8aba837f 0x381a281cc6319f9 0x318c32485030f2a 0x158419287aa8a07) (w 0x15ac28186d08f2b 0x87420e81bf063e 0x22f63e7870a90e3 0x21c435d89638fae))))) (q (q (q (q (w 0x90c22d8b5905e2 0xfcc20e841f007a 0x174c30385e10d36 0x12bc22884b502b2) (w 0x21c41c0886290e3 0x13f43264871895e 0x160442981770d0e 0x2e844c8464d8486)) (q (w 0x19340f1817313ce 0xf429e8581043a 0xa8c20e841f0c06 0x234c17a83f3056a) (w 0x178422884ad0d5a 0x1a1a326c3d30486 0x180c45e853d01ba 0x70c01b86bb056a))) (q (q (w 0x258c121885302ee 0x1e8414e46878ba6 0x7f407b8097083e 0x2fc05c8819027e) (w 0x231c045809f004a 0x1a1c23486db0e16 0xf041e983d91a86 0x2f42dc863710e2)) (q (w 0x21c41e78707094a 0x2f42dc86370e0e 0xfd432446bb894a 0xe8443b81bf083a) (w 0x11643588b590d0e 0x12d4257815908a2 0xf1c1b483650bc2 0x2f42dc86370d76)))) (q (q (q (w 0x9520dfc707094a 0x214c6018ca31a72 0x784162425590c6 0x5e4696856b05e2) (w 0x19e4341836b0d3a 0x150c12a867d0d8e 0x1a741218b5910c6 0x11bc23984750bc2)) (q (w 0x218a0bcc707037e 0x1c1c0bc81e18a82 0x214c10a8d3882f3 0x1c2c0cc897c84ab) (w 0xb140f685430e12 0xa8c16982550fae 0xf4c46982f5056a 0x19e434e86830486))) (q (q (w 0x11bc239846d0bc2 0x16e438386370ba6 0x5e425584a5017a 0x5e60bc83cf037e) (w 0x27ba0ccc3f50841 0x3ec3478c0f13d6 0x107c55d853d007a 0xfcc5038603083a)) (q (w 0x114434d864d056a 0x12c425a883d11a6 0x5e46e282430bc2 0x18dc2e986070e0e) (w 0x3ee25280bd0b72 0x6fe1e38dc50969 0x3ec0f0c3cf03c1 0x3ee0bc8707037e)))))) (q (q (q (q (q (w 0x27ac1628543145d 0x1a74345868304aa 0x11bc2398c310cf2 0x1bc450383d30546) (w 0x90c46982f5096e 0x1c1c23981790d36 0x37142f080fb08de 0x1c4438381e102f2)) (q (w 0xd34030830281f7 0x1b0a0bcc3d310f6 0xc7c694856b03be 0x19f434486c702f2) (w 0x5e61e98c050cf2 0xd720dfc52306c5 0x37c4291816f133e 0x136429c41df8616))) (q (q (w 0x14f40b784f509ee 0x249c2c381c305f2 0x7861a4824500ce 0x15442bf8aaf03d5) (w 0x174c30b85b30a7a 0xfc4504834e84ab 0xdca162c773063e 0x185e1f284f787be)) (q (w 0xd6a326c5a509e9 0xfc420e8319153a 0x11441e08c351586 0x2ce418584b1096a) (w 0x8dc0d3821e8d07 0x1ac641e870a8d0f 0x1a6c1c088630e0d 0x1c2c2f083d3096e)))) (q (q (q (w 0x1ac6358847308de 0x1b6c006829d00e1 0x1aee59c8c351662 0x94013864d081d) (w 0x27c045800d0172 0x231c36d83df1732 0x2ed46a186bb0bea 0x11b423a87190ba6)) (q (w 0x1ac41858b390d06 0x3ec25280bd0b72 0x7d466a806c804f 0x13f40e081bd0026) (w 0xc6437b81df0dfe 0xf42c0821d0202 0x180c20f841d0a7a 0x1ab415a82a307e6))) (q (q (w 0x1c1c12188d305ea 0xf641e386370ba6 0x305422883c1107a 0x16e42f084b1096a) (w 0x9c07d84a5017a 0x16040d18bf8804f 0x7d40fc86cf037a 0xf3c1518e550d3a)) (q (w 0xbd415a85d30fba 0x1c1c12188d30c6e 0x9c23a847308de 0x129405e85b90bc2) (w 0x18ea013c0fb09ba 0xd4400a83f500b6 0xc6c1e186a9083a 0x3201ec69b08b2))))) (q (q (q (q (w 0x7dc695405b80fa 0x15ac36386a11a36 0xfcc10e841f0ee6 0x116c01e82f106d2) (w 0x12bc43184510702 0x90c2f083d31842 0x16e435d870a807b 0x181c2e9803d02c2)) (q (w 0x129405e85b90c6e 0x3ec26e80270e0e 0x92c2cd857280db 0x2fc05c8ae303fa) (w 0x27c1ef808b004a 0x1b446386db0e16 0x18dc30385d3007a 0x129405e85b90e0e))) (q (q (w 0x5840ac80fb09ba 0x9c0af86f1004e 0x18a40cd88be807b 0x1c4c26c85b30a3e) (w 0xd3418c841b063e 0x218c0bc855d06fe 0x11b426e870716b2 0x1784237847308ea)) (q (w 0xf425586370ba6 0x2f42dc80fb004e 0x2fdc60d406d894a 0x1c4c4898c450346) (w 0x2e640068331001e 0x1aec2ae88c7127e 0x1b6c1218b591672 0x1b42dc87070e16)))) (q (q (q (w 0x5840af815901f6 0x9c01e84ab08da 0x9e013815f0de2 0x8440f782d51095) (w 0x9ac17b82f3002e 0x61a01ec253101e 0xa4c3d7406d8526 0x86454040bd8e12)) (q (w 0x192c16d82bd0c22 0x228207dc9f30f6a 0x26432380bf1a5a 0x3438886db02fe) (w 0x22f406e80e90fb6 0x350c385808f186a 0x381c01e82bd07b2 0x12d41e0802704a6))) (q (q (w 0x20f463184b108a2 0x224436806c807b 0x350c3e786e10e5a 0x20f401e87d707b2) (w 0x114425a83c1004e 0xc6c4aa403d8962 0x5e66b68cf280db 0x203c07d8d0908b5)) (q (w 0x11446318027036e 0x7404b40fb895e 0x22405b80bf0712 0x79404e8249035e) (w 0xa4c0c386db0e26 0xc840bc80fb0e12 0x56408b8beb063e 0xf4c257845118c6))))))) (q (q (q (q (q (q (w 0x7601e8161004e 0x3ec3238a6d1a1d 0x1c4412980330fd6 0x3bc07487d7001a) (w 0x318c1e9801d01ba 0x1e8a00ec03d022e 0x107c1f8840f061a 0x1c2c047813701ee)) (q (w 0x12b4682409d804e 0x1a646878c0314da 0xbac2818647108e 0x94c407803316fe) (w 0x3a43eb800d0e22 0x318c04e80dd01de 0x7600e803d02b2 0x174c29e86370c09))) (q (q (w 0xad4177845b0b0e 0x5e4257880f08a2 0x16e41298e0707a6 0x20f46318117094a) (w 0xa4c29281dc807b 0x1b6c38487130112 0x2fac05bc31f013b 0x1f5c1e984af08a2)) (q (w 0x9c41e8161007a 0x14c41b1403d803a 0x1c2c07dc30b011e 0x5e601384b50782) (w 0x3ec1f289c109ed 0x77638586db0616 0x74013817902c2 0x40c677401d807a)))) (q (q (q (w 0xb6416a8cd8807b 0x34b20bcc799051e 0x8fc035828d0ca6 0xd342c38d3d0836) (w 0xe045f980130b22 0x1a6c65e83cb05f6 0x11bc23985e10f96 0x6dc5da83d3096e)) (q (w 0x174c013801d022e 0x7423a87190e22 0xd3400a830283bf 0x2fe4147424986a2) (w 0x3014124841b063e 0x30c433e868b0d8e 0xf4c237847308ea 0x1b1c16a867686d3))) (q (q (w 0x106c18f856b0f32 0x161c1a68237047e 0xda41c0837d0afe 0x12dc129847308ea) (w 0x77c2f083d309ba 0x2dc1a64369803a 0x12dc2f0869b06fa 0x11bc0ef8369176a)) (q (w 0x174c013801d08e6 0x7423a83d30e32 0x9243458c30816f 0x12dc1a6837d03bf) (w 0x190401e819886d3 0xd3417f82fb1862 0x19f20ccc31f1226 0x18a4337855d1312))))) (q (q (q (q (w 0xa3410a82d30356 0x11b420d8321051e 0xd4c00984e48797 0xf2c320859105fe) (w 0xf2e33888ab0642 0xf469e80371081 0xd341a882ff00d6 0x84a17fc6510796)) (q (w 0xbfc3648c310a82 0x6dc0cc87130b66 0x11bc2398475022e 0x9c00e85d30956) (w 0x84e38880b702c2 0x33cc17fc3f51a41 0x18fa1e5c31f1226 0xbfe035864f05fe))) (q (q (w 0x116e18c841b1999 0xf2c03586671b1d 0x244c1a68351002a 0x13ba256c253063e) (w 0x116c1a682f904aa 0x1c4c26c85250b66 0x6dc1298161095a 0x12ac2368117004e)) (q (w 0x84c26e801d016e 0xd4400a82fe84ab 0xbfe18f8913069a 0x84c12a8161013a) (w 0x12ac08b8027036e 0x147a04ec01d016e 0x27438c40b78b3e 0x2d8204ec01d08ea)))) (q (q (q (w 0x1694432421387be 0x18fc33a88aa84ab 0x34bc6a886c70da2 0x13840bf858f09aa) (w 0x1a6c1be83810f96 0x1a6c1c0857f0e22 0x11d401381b70bc2 0x12dc00e846f08e6)) (q (w 0x116c5da81dc88b7 0x116e2e9809d004e 0x355434e8d3909c5 0x11bc239845b079e) (w 0x328c2c3445b803a 0xbb617682d905aa 0x3746878b7f0c8d 0x300c07b8105026e))) (q (q (w 0xbb4423828d1326 0x94c385808f0e22 0x12ac0b081dd02b2 0x11bc239802708b6) (w 0x2f20eec09d003a 0x1c2c5da87d71a86 0x7742e9809d004e 0x7600e84750e32)) (q (w 0x2762bf83810d35 0x2f607080df0c91 0x66618f819906d1 0x2f320eec01d0de1) (w 0x12d4258841f07e6 0x6661e9819885db 0xbb40cc8bb500dd 0x317460c863b0d52)))))) (q (q (q (q (q (w 0xa3c07080df05b2 0x4045698b1b024e 0x9c0db85e103ba 0x746e282530ba6) (w 0x44631800480df 0x13f42ac86288333 0x27425b42ed8aba 0x2741e98bc8813b)) (q (w 0x265421082d305da 0x2ed400283f517ee 0x664236847308de 0x2b4c0938c5d0022) (w 0x6dc2f081dd0202 0x371403785d3004e 0x1a5c339401d803a 0x7746348718804f))) (q (q (w 0x105c27f401d803a 0x14c440a406f8b1e 0x4c00a84e6813b 0x77670e86fe8333) (w 0x2ce41858dd906bd 0x13ba176cdfb011e 0xda61f583870706 0xb1c12e878b0b55)) (q (w 0xfae2e985b31b3e 0xeac1b98255135d 0x23c07d89c106be 0x63470e42558616) (w 0x1c62176cdf105da 0xc7c0808e35169a 0x2f7437e44178e4a 0x1bdc37986ff08b7)))) (q (q (q (w 0x1c94648871c8957 0x139618f889c895b 0x2b52273c01d0e1d 0x1332281c77908da) (w 0x1fec379455982d2 0x1cac2e98daf082e 0x1c7438d87231936 0x353a20bc4e708ca)) (q (w 0x131c23682c500ce 0x167e232882309a2 0x1bd464d860f0e09 0x167e232859f0dfa) (w 0x1e5415b819f0e8d 0x214c0bb86d50c1e 0x11942cf872d0e7e 0x1b5406f8978833f))) (q (q (w 0x1cb439f82430fe6 0x119420b819f1686 0x38d4379419f89ce 0xc7c64d872b1c56) (w 0x253220bc71d0e46 0x2d0c385459f81e2 0x67c20b859f0956 0xab41b9419f89ce)) (q (w 0x20942a784179c5e 0x183e2328b790fa2 0x1bcc30785030e55 0xad4410450388ca) (w 0x90c2e987d10d22 0x1a445a38d1e8c9b 0x193e2328bcb09a2 0x182c328c1ed1b51))))) (q (q (q (q (w 0xe8c3dd893516b2 0x90c32687190abe 0x140c26e84650bc2 0x182c23d86508a07) (w 0x88c3dd893516b2 0x90c32687470abe 0x11942f085030e3a 0x12b4395450389ba)) (q (w 0x140c5a1831f1c6a 0x1cb2256c4e7033e 0x140c256871d189a 0xeea256c19f09ce) (w 0x29c23680f71816 0x2fc40a38e0d126a 0x14f418a800d0ee6 0xfe439582c710a2))) (q (q (w 0x1e5c54983f107f6 0x3c43d6860f1652 0x193a053c4650de6 0x3c459482b51042) (w 0x157457245038486 0x14f415a858105e2 0x140c3828b790fa2 0x2082281c24308ca)) (q (w 0xf0436184cd03f2 0x2d64305846d06f6 0x157c1d18779126a 0x178405382430a06) (w 0x175a053c4dd08ca 0x1e2445982d3125a 0x162426980f702d2 0x2f9c416846d0dba)))) (q (q (q (w 0x1cac2af877916a2 0x2d0c18f84651c6a 0x67c256870b014e 0x29e27385b90a72) (w 0x67e39189b90e55 0x1d92256c0dd1851 0xc7c0cf860f97ba 0x31cc27380a70c5a)) (q (w 0x29c316831f033e 0x27d4688419f89ce 0x26e4280860b0ca3 0x157c52f85430a82) (w 0x1c7439f874709aa 0x139c053862d033e 0x2f9c2c48b0a833f 0x1a0e39586678abe))) (q (q (w 0xf040b58b7d0ee5 0x2f9c5ac86ef0b1e 0x16945ba468b96a2 0xd3429e82f909de) (w 0x278c613469990c6 0xb142c783f307ea 0x132423687730f02 0xf341eb86ef02d6)) (q (w 0x1a2c2b086990782 0x32da162c31f08ca 0x70c1e681a50036 0x1a4272887f05a2) (w 0x1c120d2c31f17c6 0x137412181a5058a 0xb160778ae0834b 0x18b43418c730349)))))))))) (q (q (q (q (q (w 0xbdc05781c2834b 0x1a9c0fc81f707b6 0xdec55c867d0d86 0x90c305893516b2) (w 0x1c743a380af8abe 0x18b40cf84dd034a 0x14e400e85e1014e 0x29e38984e70b72)) (q (w 0x2584715859b1229 0x33ec1ed419f8c5a 0x1a7433e82d70d4e 0x16042c285430a82) (w 0x18b45d988e2834b 0x1a9c66081c287b7 0x2ae4361867d03ee 0x182c49a858506f6))) (q (q (w 0x2e446df44e58abe 0x36ec4dc800d0632 0x119461a87e101d2 0x2c545ac4683929a) (w 0x1a0c382855f0446 0x90c06e87f30c9a 0x14d43888465129a 0x29c38384e70b72)) (q (w 0x27045c883628d07 0x219c0e182f900aa 0x1504328468b82ee 0x26e4472860b0a86) (w 0x1ce44ab8541926a 0x56472445438486 0x14f430182b505ee 0x2a4c2d082f913de)))) (q (q (q (w 0x90c23280f10f5a 0x1c142af85408ca3 0x29c34585430ca2 0x1c1c12184e70c5a) (w 0x16e429a86830e22 0x88c58a85848a83 0x5645d442238abe 0x1934111864f1a06)) (q (w 0x744a680dd0486 0x692111c4650692 0x1e5438c855f0c16 0x88c3168349003a) (w 0x90c27380a70a82 0x2bc3b241a58e0e 0x1504111862d034a 0x29c1a4801d0bc2))) (q (q (w 0x1a420d2c4e70e0e 0x287c15a82431042 0x119456185a10616 0x29c38384e7034a) (w 0x180c1008cae8447 0x1c6449a853d09ea 0x806121830b04ca 0x2bc2a0c7e10e09)) (q (w 0xd2400e85e10402 0x16942d08b2f09ba 0x292057c4651586 0x157419982018922) (w 0x153c006858106e6 0x1ce413d80f30a7a 0x90c2728b91189a 0xfec111862d015e))))) (q (q (q (w 0xc2c5618b2f1382 0x139c23281a509ba 0xd2400e85e10e0e 0x2fc2053c713014e) (w 0x106c60640af933a 0x88e169881e834b 0x2fc41f98bf317dd 0x29ba13dc2890f02)) (q (w 0x34b433d8647007a 0x9ec49e44e585aa 0x9ee16d87470f2a 0x2d344dc841b0ff9) (w 0x193638c854385b6 0x2a4c07b8a2b0275 0x150418f80af0526 0x1ff2057c7470e72))) (q (q (w 0x157c0d2c9b9034a 0x7413d80af0c9f 0x9ee0b38c56815f 0x1bba328c2db0e72) (w 0x315c0ac816b12b2 0x255c0d246838e72 0x2bc328868304f6 0x139c053819f0c9a)) (q (w 0x162420d84fe815f 0x30340d2c60d0c22 0x67c3b2855f05b6 0x38e2057c4e7015e) (w 0x2094249894b06da 0x11942e9862d0fa2 0x4f7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,234198726703366148),(14,139096341880919),(18,66800826099900788803485832),(19,2679079),(20,68010194641375386232037509),(30,218258896773124),(41,76776124715049962888233047),(43,76473081297118850762317849),(45,689131017068421254),(50,40133852299281),(54,30528845325008548577591300),(55,495452590235639891),(56,101165338599559),(64,1044947826981871749),(73,7379454324941129851014),(74,9187550532977523703905),(77,539804728798110070748749037703),(78,1031448572972048548),(81,74357461319992925010387087),(82,8781650092566125265031),(83,1139537160837210199),(84,8301967182757513871510),(85,67102983767830900373586054),(87,626467181525434675158412091416),(91,9261373541367915528358),(93,549711270910478344856752283790),(94,1842001386330562566),(96,6493974569610130817105),(103,108312298430598),(107,12081062043),(108,14161494171),(109,99516138307731),(114,127008492937366),(125,1031438677367398553),(149,16912982196),(160,47832111587335),(161,216060074876946),(171,69520614010078284644802584),(174,436896995362414609),(188,30829563980249030476349446),(194,722987208006830026910370938884),(195,9334881263145949929620),(196,9335097462319832473769),(204,59380405968901),(207,9408979014756735918233),(210,4685968447311924674583),(214,55617081744409742328144007),(223,8523427200731180466312),(229,131406270963909),(231,8597029514596345782420),(238,9334863232799689334808),(239,247617327813474940895273492550),(240,74961850181541490569060369),(241,4575067281746565644332),(255,119859586490514),(256,8781663603365007376519),(257,71335072983970160288530573),(265,8560329695528098078856),(267,3355828239),(269,120960038019220),(272,138554371514557),(273,12819111996),(276,6912614447),(278,1139547611433017528),(280,1139547610023649464),(292,11953940563712092479558),(294,11879645328),(295,1071984270166769830),(298,9335097462318154719385),(317,9408979014756735918260),(318,1112492474403037348),(341,105016045502636),(342,9408979012007352434841),(344,9408979025753060155582),(345,9187523502030487617688),(354,574473397016998188673163010197),(358,1013430876867526816),(360,328789163828887577),(363,222109872152620),(369,17114325164),(371,9371945884229978734734),(374,76473118420332918026346583),(383,31133049948873631759269904),(388,70125962606845551457730696),(403,15089828488003660734473),(404,12027664488512367419431),(414,122060220784775),(435,1576329145255452749),(436,70126147164370926223081672),(437,224306412503116),(453,14094540948),(456,68726859538480),(457,130307430121613),(462,7248404528),(465,69824827482185),(467,968384434159108228),(468,8560329699926614810820),(477,11275468849),(478,348491518001472823560417993758899702521929),(481,436896997912944708),(484,436900846203306001),(485,3800421132485534064644),(488,563003284902903825),(490,53332622778385),(493,1148557008301686995),(497,9445746397716005101769),(501,42374274402127622163647691378971213993),(523,5192928284427723288833240373493913),(530,1121531562716209305),(531,122608969900183),(533,122060220711062),(536,1013428127551529110),(541,441403896880578610),(544,7674566190327542120583),(550,192970331111500),(557,68914379992150865936195608),(568,1824027674583752780),(576,12913288357382778961998),(593,71637304344289428509073540),(597,69521647243951083753234456),(598,671091873372586025),(619,224307217989731),(625,27112472608),(626,255041944553879913374261854212),(627,139103254290519),(628,9445872513349582594236),(629,1049450876786745509),(635,981899631423725713),(641,77380587521246994631041048),(645,5192928283521803745930055792517254),(646,8560320698774472663204),(648,4649007398023202455628),(652,1031423831812808851),(654,125357748822163),(672,1143996227424518168),(673,572013784303591477),(676,119688342020209862838272041),(684,9445746397716005126289),(689,6913015855),(697,1148555360443424943),(705,486432743375577096),(719,9445872501804441706649),(723,1022418282630906004),(738,139104932864184),(747,9445872497403442348204),(749,1148555906038276244),(760,68727664844892),(773,69826371084375),(775,76775201828336747885961257),(777,9482775003198496850098),(778,1148553160883421371),(779,119860794826897),(782,141303955308640),(786,1153061708313116862),(787,125355601207437),(797,213856219611140),(798,47834259308569),(799,216055242866692),(800,218254266122244),(801,75866773703903567129059420),(802,213858904293420),(803,222652312633348),(804,224851335888900),(805,8523259942),(807,572013784303591486),(809,3318025),(810,3350793),(812,8412530502476195242009),(813,3318037),(814,22542136057863),(815,32989308690452),(817,3318049),(819,69825901289545),(820,3252517),(822,3350821),(824,3252519),(826,3350823),(827,216057927548972),(828,213861052039244),(829,217707194990636),(830,216060075294796),(831,222105241501740),(832,224854020571180),(834,127008694264015),(835,495452588020719630),(838,3318085),(842,3252551),(843,3318087),(845,558497487125069900),(846,222657145061452),(847,217709342736460),(849,3285359),(850,3318109),(855,3318111),(860,8449491581455825870908),(863,9187519001181518635156),(864,1139534414272954502),(869,16911933493),(870,18135842856281024290144260),(873,68915560935102388437680265),(875,140202833862860),(876,900803498022150168),(879,1148557009912447183),(919,9408961004756541432034),(923,120960372482069),(953,463922444504809545),(954,463924093772251215),(955,69827377741886),(956,572013783833829449),(957,110511187443849),(958,1148536116574019782),(959,56629546762262),(960,463922444504735766),(961,38385534833790349327089670),(962,131401304367238),(963,1071984270166614182),(964,69827176489022),(966,1153061708313116883),(967,40133852315665),(968,8254898198),(969,140754468741153),(970,56631627538511),(971,1153060608667254932),(972,4161183766),(973,1153061709319864540),(974,1148541614467727510),(975,140202162667673),(977,10268893316),(978,115462211281029),(979,1148557009912430812),(980,1013411081497002120),(981,60480052568134),(982,120960373399705),(984,1148557009912299708),(985,14430011540),(986,270245116311126022),(987,9408979012007419617453),(988,140204713124072),(990,17114521750),(991,8707894651363880632489),(992,1040449725517078678),(993,1108009217821393049),(994,8560329651540653170713),(995,14765711508),(996,123709152665801),(998,123709488177287),(1000,1148557008301686972),(1001,136901614051368),(1002,101715094208552),(1003,10268876852),(1004,1112492474403037332),(1005,3557064724),(1006,76473782309392211704676384),(1007,900804048113434676),(1009,3320765255823988736044),(1010,140754200223928),(1011,103366442524819),(1012,12147925126),(1014,9187519004480523280552),(1015,572010485164728352),(1016,1148557009912398008),(1018,123709488152726),(1019,69825498669118),(1020,140204444491960),(1021,1153061707440586905),(1022,69825901346878),(1023,8523301086745796616327),(1024,119860861976724),(1025,67623992074260),(1026,3468379712220525805572),(1027,118207768879236),(1028,1040445326731427912),(1029,454896551270359060),(1030,68726255484988),(1031,4026966036),(1032,328785314934104086),(1033,9076816019291618558130),(1035,10268876934),(1036,905307647808536721),(1037,4161085472),(1038,8523161632),(1039,10805035068),(1041,9445872501804441936072),(1042,1153061709319733421),(1043,135254830145686),(1044,60480052420678),(1045,69827377725500),(1046,495452589698629654),(1047,8523218976),(1048,8523235366),(1049,454896551270432809),(1050,9076816018191502762162),(1051,563000534983155732),(1052,12818202662),(1053,3726571094801937383449),(1054,53332622778400),(1055,68010194826026819043450902),(1057,572013784035156009),(1058,125908846542981),(1059,4161183782),(1060,9445881522749001547998),(1061,2140029502323630850052),(1062,9298203974172413624516),(1063,68727664451629),(1064,139100905971886),(1065,55528894308390),(1066,314467600796949028554137608212),(1067,68727664902197),(1068,11207589910),(1069,9298203974172413624453),(1070,68726255386672),(1071,4026966052),(1072,68726255222820),(1073,7248412713),(1074,9335097462319832735945),(1075,463926291520200745),(1076,53332488560672),(1077,68723637919776),(1079,563003283896442905),(1081,9445881518899099713708),(1082,68723033899040),(1084,47833453740054),(1085,53331213467656),(1086,436889300727308313),(1087,360328107062009881),(1088,74357719601440902301278233),(1089,3557081110),(1090,572010484829044761),(1091,8389607469),(1092,4686036011750017957937),(1093,140754200363239),(1094,68723033841696),(1095,83015275585544),(1096,6510329873),(1097,114905475416096),(1098,1026930674592751688),(1099,69825498259481),(1100,1153058410315161801),(1101,71335183677961894102401192),(1102,328801260268757017),(1103,563017029805252677),(1105,572010484829044758),(1106,1040433780048076967),(1107,53332488560657),(1108,108308405493830),(1109,1324114371378741267),(1110,563009333827764284),(1111,9482747975546707083364),(1112,828761849185280148),(1114,1139547610426384537),(1115,69825297104934),(1116,17593863831559),(1117,81915763957782),(1120,238708374114467845),(1121,47833453740057),(1122,14093623317),(1123,16980353230),(1124,108312969494662),(1125,1044961022799282309),(1126,1121523316177813670),(1127,53332622778393),(1128,47833453846550),(1129,4026867744),(1130,328785314934104084),(1131,9076811512392852299974),(1132,9371909852130196578344),(1133,1040455223679312073),(1134,135254360244374),(1135,32988100558865),(1136,432396697558696012),(1139,1121522215726686392),(1140,6789217052029918945372),(1141,139654017376430),(1142,53332152623112),(1143,136904701452472),(1144,60480052314153),(1145,69825901150249),(1146,9372085527155850346583),(1147,6789217058628868055173),(1148,69825901150270),(1149,828761849185206425),(1150,9445746396615486808224),(1151,77380587633794102684196905),(1152,69827377872990),(1153,68727664844860),(1154,828750302635278469),(1155,115458654150789),(1156,13154549853),(1157,136904701681848),(1158,846777897163571353),(1159,40136737955848),(1160,40136738152465),(1161,6912925703),(1163,9076843046387410083975),(1164,115461875736729),(1165,69827377815646),(1166,1022420481855627428),(1167,108307264643080),(1168,118210654806169),(1169,1013430327111630998),(1170,69827377856604),(1172,1143993478645424169),(1173,495452589698654249),(1175,138551150108844),(1176,69825901232176),(1177,8560329696077853819015),(1178,69826236964912),(1179,77681785940469776760602760),(1180,59378527240209),(1181,56631627399206),(1184,905331838540906661),(1185,139103322128532),(1186,1153045214429700129),(1187,69827377872958),(1188,140754200363223),(1189,9445872513899271258316),(1190,1153060608130424980),(1191,84122639941766),(1192,68726255329297),(1193,14647106647829904506884),(1197,626466576952074130418507784345),(1198,990891434092576900),(1199,77380587633867778487451858),(1200,1148557008503054546),(1202,563003283292364825),(1203,563005482785480745),(1204,9261305965378909757502),(1205,53332488560665),(1206,846777897163571333),(1207,118211393142934),(1208,9445881518900173889758),(1209,53331213451272),(1210,53332488593440),(1211,130307430383781),(1213,9445881522749001416894),(1215,16040960048),(1216,218254736023556),(1217,69825901404201),(1218,14765744324),(1219,224306882363473),(1221,8523317289),(1222,2324505948611653345288),(1223,9445881521099733065823),(1225,5838979091),(1226,4160954387),(1227,1153061709319692478),(1228,1148540514956067020),(1229,9187519006121870827561),(1232,1026932878649893029),(1233,75869171947291624485150782),(1234,1148553159339819206),(1235,7674777890300112208007),(1236,56631426072617),(1237,1148557009912176828),(1238,1148536116574019785),(1239,139102315454665),(1240,120960373399685),(1241,122609976590540),(1242,14967038156),(1243,69825901379654),(1245,3726602628795891785736),(1246,8389361723),(1247,8523227183),(1248,16980336836),(1249,69826236964944),(1250,68726255534148),(1251,69827377799228),(1252,9408965508355497582782),(1253,56631425884201),(1254,14429642884),(1255,69827176136751),(1256,74960337607122626161082516),(1257,127008492937417),(1258,54432134520902),(1259,1139542110049312935),(1260,3288719382),(1261,27491079413798),(1262,68725651120160),(1263,563009333827960900),(1264,68726255394893),(1266,56631627210784),(1267,59380540940324),(1268,463924644199129120),(1270,1135029716073300092),(1271,59380540940356),(1272,55531578957860),(1273,8523595835),(1274,8523726907),(1275,14429167637),(1276,120960709066900),(1277,12684083232),(1279,69827377455136),(1280,234199826416320516),(1281,22542538678277),(1282,631425591586668718407550746814),(1285,1139547610493542625),(1286,99515802730630),(1287,118207567093831),(1288,90716957876292),(1289,572024229395554366),(1290,69826370846779),(1291,1135030266031128724),(1292,17114587340),(1293,8389091360),(1294,1108007568553853078),(1295,1153060607593316540),(1296,122060219670551),(1297,1026936177184374916),(1298,56631627259945),(1299,138553499295951),(1300,8523849822),(1301,108311089848390),(1302,945837290507780104),(1304,436900846203641888),(1305,70126220825214540153864254),(1306,1148557009912430780),(1307,122602056712224),(1308,1130504673687797908),(1309,9076798001593969074199),(1310,70126220933327874010955926),(1311,950362887817699476),(1312,118209647927445),(1313,981902929958609095),(1314,77682892794679637919211686),(1315,118210990350469),(1316,118207634522244),(1317,68726725247067),(1318,68722698330144),(1319,1108003719927685321),(1320,8560226109437932347527),(1321,74357498236005667501834374),(1322,115461875736723),(1323,6912548900),(1324,77380661420849021262217422),(1325,1108007568553328772),(1326,1144052860663341242),(1328,1040453574142902404),(1329,563005485268672553),(1330,76775608134141813517041800),(1331,563005485335814217),(1332,1067478469435760772),(1333,52232104517700),(1334,6912622639),(1336,255033179362054345897000714244),(1337,56631426162767),(1338,32988368994321),(1339,140202431144134),(1340,68725651431484),(1341,1076486768202145926),(1342,123709890871500),(1343,15101305038),(1345,8744788136213368578196),(1347,905324690909896837),(1348,1153045213558153369),(1349,828750302635278483),(1350,7416419879479216906373),(1351,1157548812446998676),(1352,122601385640006),(1353,139103322013844),(1354,633901773896644844117984641221),(1355,68726255288373),(1356,68726255484981),(1357,6789217058628868120709),(1359,74357424376962982666748038),(1360,9187514494832574906515),(1361,828750302635163783),(1362,56631426146377),(1363,7932928701997742358663),(1364,1049447026616762533),(1365,828750302635262087),(1366,68915560935102388437680260),(1368,69827377799260),(1369,1121526065091354820),(1370,8117472710526579810452),(1371,1121527164602982497),(1373,1842020078028251140),(1374,14765711556),(1375,1148557009912316094),(1376,1153058405952585881),(1377,125908847050953),(1378,40136738021393),(1379,563003285842878496),(1380,563003284903239712),(1381,9224493560170953719986),(1382,68726255165481),(1383,14765670533),(1384,7268863942938726662278),(1385,53327991848980),(1387,9408884439714182586569),(1388,5903647236803349586053),(1389,17114521753),(1390,9445881514501254799550),(1391,1040449725517054102),(1392,70126147096801536703266948),(1393,125908175888532),(1395,8560329699926145007752),(1396,81920126033942),(1397,1108003719927685270),(1398,136904097587350),(1399,9187325324955051303060),(1400,139102650998932),(1401,140754200355017),(1402,68723033915428),(1403,1148544913002610895),(1404,53330475032593),(1405,135255031472281),(1406,140754200355045),(1407,123708817047700),(1408,140204444549345),(1409,1153061707440586897),(1410,135254830145734),(1411,1108007568553951367),(1412,136904097587335),(1413,8523825255),(1414,628947897455209185317934907527),(1415,9076838537839242788999),(1416,1108003719927357575),(1417,8523849831),(1419,1153045214430617801),(1420,9445872513349582594196),(1421,47832916992025),(1422,69825901010985),(1423,47830903496712),(1424,69827377766487),(1425,81917643235378),(1426,139102650998985),(1427,1126035161941237938),(1429,8560329692229227577479),(1430,138003609215111),(1431,125908846977172),(1432,1031445274437263513),(1433,127008023060630),(1434,720660063086247957),(1435,16913375373),(1436,125907571515539),(1437,1040457421158785193),(1438,1013430876397756576),(1439,720660063086346249),(1440,8523317296),(1441,463918595274252313),(1442,1153061706366836926),(1443,140754468610253),(1444,1153045214430625945),(1445,8523235350),(1446,8523259926),(1447,69824827269145),(1448,7382573073),(1449,1108007568822427783),(1450,136904701313193),(1451,1153058408234393753),(1452,7382630441),(1453,14966513791),(1454,9999712309),(1455,1044961021591625926),(1457,64987400661665223802036359),(1458,968361891083747464),(1459,609136020754357694537387278470),(1460,8117382636884496425108),(1461,120960708944025),(1462,125908847091913),(1463,1108007568822427798),(1464,7416419867933875028103),(1465,140204713124024),(1466,139103322128580),(1467,1148557009039925468),(1468,140204713017569),(1469,77078356174455571280724140),(1472,51682885287958),(1473,17531121683045630425079814),(1474,31131684727663347938410500),(1475,139654017433777),(1476,76170886956420411942076580),(1477,1837528577726980174),(1478,563017028798586950),(1479,3800466180030908145689),(1480,123709689569481),(1481,51682885484569),(1482,9445872513898734149806),(1483,2535603286540910613948541442342918),(1484,999912927468396679),(1485,2028456379463271964571826162647044),(1486,563000534513369133),(1487,47834259144711),(1489,572010484829143062),(1490,121504558719036),(1491,8560302670631463428232),(1493,950360688592978068),(1494,9335097462319832539309),(1495,125908511432852),(1496,1153061709319692351),(1498,139104998924305),(1499,9261373532570748764310),(1500,1153058410314768537),(1501,1121523862712123545),(1502,4990064567963310287404148496597126),(1503,616563963369094323334083297414),(1504,1031445275041407124),(1505,74357498236005667703169159),(1506,8744801638765309755528),(1507,8560320698774741164228),(1511,53330340872217),(1512,139103322169492),(1513,8117535747722457980998),(1514,490936345016475656),(1515,8388976672),(1516,9408979023553500029150),(1517,56628204609558),(1518,463926292795433001),(1519,463922444504473622),(1520,47833453633555),(1521,463918595274121235),(1522,4094124070),(1523,495452590436966473),(1524,9445881522748464546012),(1525,66496380738436621734060102),(1526,47830433693704),(1527,4649011904371877331020),(1528,463918595878494230),(1530,120960373399686),(1531,5838782483),(1532,13503584176538181550119),(1533,88255274414892394825711620),(1534,7932928713543084351635),(1535,84122774061188),(1536,1148557009912447198),(1537,5369094183),(1539,32988368936977),(1540,122060220211335),(1542,69826370846742),(1544,38386900045993434027507756),(1545,123709689569425),(1547,1044945627757215877),(1548,30829305680793252013326340),(1549,21761550277852453192908804),(1550,15717659148632992979664900),(1551,247606143699950350403966746630),(1552,60479649685552),(1553,572017632325853246),(1554,136905774579814),(1556,454892702778335252),(1557,12685050031),(1558,55528894382125),(1559,8560329705974398263431),(1560,1783478785128718412),(1561,633902378470289156320706232473),(1562,120959769190533),(1563,990907379897245829),(1564,69827377815614),(1565,454892702644117512),(1566,9076870068535266394247),(1567,391853302507315220),(1568,56629010014249),(1569,828750302635253896),(1570,56628070391816),(1571,9187514498681872695496),(1572,4612176960270029504558),(1573,56628405936150),(1575,968375085693083795),(1576,109409930633317),(1577,216195324652494865),(1578,463918595744276548),(1580,8560329651539981877273),(1581,1062977070778040357),(1582,47830433603591),(1583,549493033964576787),(1584,1062975421308764293),(1585,6308945939),(1586,828750302635262099),(1587,9445872512250003816648),(1588,69825498636313),(1589,47833453936665),(1590,139103322169540),(1591,139103322169477),(1592,405366852517617708),(1594,68723637919792),(1595,1148554810687815905),(1596,53330475089945),(1597,463922444504735785),(1598,30225285519868054475153412),(1599,10805035056),(1600,56629009915926),(1601,328789163828871193),(1602,38085258954455229361668140),(1603,90713736257586),(1604,1955571067137462280200),(1605,486445391383273513),(1606,563006585048571945),(1607,69827377856572),(1608,572013783363952665),(1609,69826371133527),(1610,8523669598),(1611,8389042212),(1612,68727664844853),(1613,572013784303591497),(1614,1026941675414061256),(1615,9298167939327006965956),(1616,105009870405657),(1617,4021845121114304888878),(1618,12684083248),(1619,1035941177416278159),(1620,4161241129),(1621,2089231806240791149269436493635588),(1622,255033179472752825838554259477),(1623,810742502202318997),(1624,563003286044237904),(1625,68723436593188),(1628,8523317280),(1630,436891499951816712),(1631,572025879468318782),(1633,283753167957860360),(1634,17531121683047830522052612),(1635,68726725271643),(1636,1837537373954228256),(1637,68726724976693),(1639,4161241133),(1640,8389115949),(1641,7382630445),(1643,391857152945356807),(1644,30829748429675369062522886),(1645,68727664918605),(1646,14647106634083996057623),(1647,7268845915344198598789),(1648,69825901084731),(1649,9194250278),(1650,11207688214),(1651,67627347927078),(1652,240189082819664412155060797484),(1653,3320765255824324280364),(1654,43984693362735),(1656,217707530534956),(1657,108097937136992260),(1658,34088887427113),(1659,98531217785703672605704233),(1660,6375989296),(1663,9408979023552627589310),(1664,572025878461669447),(1667,8389492795),(1668,16980598910),(1669,572013782290120726),(1670,7248412689),(1673,26391030702085),(1674,9335083949869669654692),(1675,38387158331941709458644996),(1676,108099036849946628),(1678,68726725247027),(1681,1148557008704381148),(1682,5132066198220934963634022787743912),(1683,98530332314965985013850118),(1684,110621361560689984511000617),(1686,27112497196),(1687,47834259169287),(1688,77380661434359820144066734),(1689,68726725247029),(1690,67623992074276),(1691,247606748421128088847904817158),(1692,222105442885678),(1693,563000534983155748),(1694,47834259333127),(1695,1153061707239112815),(1696,10805780576),(1697,10805780496),(1698,68726255288356),(1699,14315123785353289572356),(1700,463918595274252310),(1701,572009384847597616),(1702,9445872513898734067886),(1705,56630217932847),(1706,385056),(1707,10847144917140509089798),(1708,1139547610426384585),(1709,83023128215684),(1710,69827176153135),(1711,490925348289396781),(1712,572024230200721468),(1713,222109872660533),(1714,47832312782868),(1716,418877101442646084),(1717,76775866388575340004229286),(1719,47830903496724),(1720,123710025187532),(1721,9408979013657022922912),(1722,9445881522747793440916),(1723,77078356174452266839121942),(1724,140204712976609),(1725,76170886956420411942215844),(1726,463924093772226582),(1727,30830560059390264262836228),(1728,70126184003803232857030790),(1729,29140078297108),(1730,77077839584549018143350918),(1731,311989907624873321228211896324),(1732,1112516666678870180),(1733,1121531562514907305),(1734,6510067729),(1735,88255274419400942389723140),(1736,1076487318427402390),(1738,59378997108769),(1739,68917036431392669073858601),(1740,9445881522749001294014),(1741,38387490355315692334956588),(1742,74357498236005667501695111),(1744,653661659850286218500846436356),(1745,810742502202318983),(1746,2250741493062791380996),(1749,38385645514254790309232644),(1750,391835709717291015),(1751,9445872513899271258321),(1752,222105509994528),(1753,270245118056177705),(1754,9445881510652762808527),(1755,74357498236005668105797767),(1756,222852783818390858872406556678),(1758,69521499255630490960830505),(1760,38387490274247046858850308),(1761,238718270792957957),(1762,10201341985),(1763,9187519006128850985095),(1764,22541666271249),(1765,6912548872),(1766,1148554809681158351),(1767,77379554490089513927573649),(1768,564556275180358766081812381844),(1769,76473745614119079718666312),(1770,27448000561),(1771,8560329651540451713086),(1772,1040442028197036164),(1773,10134478901),(1774,423386199231766535),(1775,1139547611433074913),(1776,76473634933637040980099112),(1777,9445872501804106473676),(1778,120959433744517),(1779,1044961022799741061),(1780,7379382237106830442520),(1781,8523825199),(1783,8301967182756507205777),(1784,127008962584740),(1785,1139536614974398628),(1786,5369077797),(1787,123315119569138388233207881),(1788,328791912003870725),(1789,1044962122512277637),(1790,1026935627428962436),(1791,9445854489055131861064),(1792,59380138057769),(1793,3763527633344072458260),(1794,1139547610426384532),(1795,51682885386247),(1796,9187528014426543653016),(1797,8302016732800453501125),(1798,125908712800453),(1799,53330475188249),(1800,1747451636101980164),(1801,215419098215602639894023913476),(1802,9187586561771119640728),(1803,1148557009912389839),(1804,125908243038405),(1805,1148557008301531284),(1806,1139537711398584407),(1807,7674732831760427630725),(1808,564563529583925776382690467982),(1809,51683154124822),(1810,69825095983126),(1811,4685864837029617139733),(1814,463918595072925721),(1815,633902377437140872257697317017),(1816,9076838540037728886919),(1817,9445881522747793481881),(1818,9445881440274957778969),(1819,9445746397716005118153),(1821,810731505945059460),(1822,74960780054225078624526361),(1823,77380661434351573135696044),(1824,391853302507372569),(1826,5192923325111779774718509143466133),(1827,633901773084934043534945067157),(1828,990902429678772372),(1829,11275329596),(1831,74357461319995124302078087),(1835,65894131933376791251583111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99413d85430e09 0x15740ab427b8dfa 0x124c4a58be907c6 0xb6c38285d30c5a) (w 0x30720abc6fd08ca 0x27bc17881ef0036 0x1f4429e82b513ce 0x1c1220dc46516f2)) (q (w 0x55c4c9841b0c9e 0x244c05786fd04f6 0x2be27380a7036e 0x40416d8d0b18d5) (w 0x9ee00c834e82af 0x96c5f7843d0b29 0x1a2431d83f518c6 0xc7c1ba801b0602))) (q (q (w 0x38d44a589e713de 0x745bc862d0a7a 0x1e54489846509aa 0x2bc2738d090e32) (w 0x2be05781570e22 0xc061e68303069d 0x203c13580170795 0x14c412a43cb84a6)) (q (w 0xab47068a928837 0x11943e8862d1c5e 0x1bda156cb790aa2 0x37459782ad0796) (w 0x11943e882b5101e 0x1f443168416855b 0x2de42a8854f08ca 0x139c15687188797)))) (q (q (q (w 0xa2428242ad815e 0x157c0d24417905a 0x69615682db169a 0x18a400682250359) (w 0xdcc2088499062a 0x6b61728573118e 0x16a40d686670eb9 0xa040c3859d0b46)) (q (w 0xa4c39e85a71be6 0x146420d818d01e2 0x2bc0d286fb0e62 0x2eaa0c3c01d014e) (w 0x1ce44a1818d0526 0x6345b441ad8a82 0x6b4333872d0fbe 0x11940d2841b0796))) (q (q (w 0x6b605380af030e 0x15fc1e085590db1 0xb9424986250aba 0x169404e42ad8692) (w 0xab42eb409d9586 0x2de431687b70a7a 0xab637a84650e0a 0x63404e86f70cce)) (q (w 0x61c23281ad0dea 0x61e05780a7034a 0x3841f983a51b0d 0x244c31e8781105a) (w 0x2f8c18f81011aca 0x8fc4bf41a5803a 0x2de4316849317d2 0x2cbc32087470cf6))))) (q (q (q (q (w 0xb5406e80df01c2 0x2c6c6b2891314da 0x139c0d2846504a6 0xd3a0d2c187015e) (w 0x24d20d6c2fd00be 0xbf611f82bd1abe 0x6960c38b4f0349 0x2fbc35981ad0c7d)) (q (w 0x108c1f983a508fe 0x404489863d105a 0x740d6cbe3063e 0x1ce431687928823) (w 0x27406e818d1ade 0x1194208870b165e 0x2bc0d2815709ce 0x38ca04ec187014e))) (q (q (w 0x27438940a78c5a 0xbe45088282813b 0x1eb4209853d0b52 0x108a057c0f10c06) (w 0xb6c62c406d80da 0x16e4053805282af 0x139c04e8e1d003a 0x166c2958bc280a7)) (q (w 0x109c58640a78b4a 0xb4c0a9895d029a 0xbc406c80a30052 0xad416388510dde) (w 0x90c0b380af1222 0x105439587650e8e 0x16942d0859b013a 0x2a4c17c84650f5a)))) (q (q (q (w 0x18b42dc853b01e2 0xa627380530b3e 0xecc15a881f0991 0x294c1b982831c16) (w 0x3c40038313005e 0xfe42d285a90b36 0xb6c2dc853b0f5a 0x11b46eb841c8147)) (q (w 0xb6c17981590992 0xc5c3018383056a 0x27401480a314d2 0xfc42d080f11526) (w 0x139c02984650f5a 0xa0a014c5b90a76 0x2142051c60312ee 0xc1405186c11c9e))) (q (q (w 0x16941fc80290147 0x2a4c2cd85a10b52 0x119404e80f10f5a 0x1caa014c4e700a6) (w 0x348c38c40af9af2 0x140a0a9c465029b 0x61e37987050c5a 0x2bc0d2cc3f0e15)) (q (w 0x1bc2057c09d030e 0x18b438c41878052 0x3740574383929a 0x139c01480530706) (w 0x14ec04e818702ae 0xfe405140af8b72 0x166c2d085a90b4a 0x28e23289431526)))))) (q (q (q (q (q (w 0x56c36d883f0299 0x3740808d6f02b2 0x119404e86f10146 0x139c057802900a6) (w 0x340b38aaa8053 0x256c28e8a930626 0x19d445586488147 0x17c68b86091bee)) (q (w 0xe8c42a812518ba 0xab437b40af8202 0xa4c051418784ca 0x14c273818701e2) (w 0xad440f40a38052 0xc4c006827f1556 0x256c28e8a930b52 0x1bc423282930f5a))) (q (q (w 0x14c01480a305b6 0x3c437840a389ce 0xac2051c0530146 0xb4c38c85d30b66) (w 0x5646b98718830f 0x61e15a818705e6 0x2740c387d10e31 0x19da0c3c4e708ca)) (q (w 0xad43378b41047e 0x96410c81cf0356 0xa34606803f04a2 0x55c16d8c6b0522) (w 0x27427c8101030e 0x28c01481b700a6 0x1c2c057814c830f 0x61c06e84f90e22)))) (q (q (q (w 0x139c232809d0146 0x1b02051c029036e 0x75a057c943014e 0x25845c387ff04f2) (w 0x29c1b0824f07ba 0x3419c81b100f6 0x14ac05780eb01e6 0x27402980290146)) (q (w 0x2a0c301402989ce 0xa0a029c5a30b52 0x28e301807b89da 0x14e4e8805304fd) (w 0x7470e83cb11e9 0x214200ec029013a 0x3834051800d1c62 0x16a41fd83f9062a))) (q (q (w 0x1eb4549859b0b42 0x28e23284d901e2 0x274383898b02a5 0xa8402982b509ce) (w 0x7405184650b72 0x14e04e802909ce 0x1bc2053c19518c1 0xa40518707034a)) (q (w 0x7402980dd013a 0x20743a3405389ce 0x7600e84e68147 0x3470681b11b6d) (w 0x2a4c2cd83fb07f2 0x14946fd84d91286 0x55c38c40af81e2 0xfac05785250de2))))) (q (q (q (q (w 0x63459d84e709e2 0x14c2928189003a 0x14e04e802909b2 0x345c8833906b1) (w 0x119455a89c101d6 0x154400e819509ce 0xc2c29184ef05da 0xa426c80531be2)) (q (w 0x322c39a401d813a 0xa639387610ece 0x1d843938bdd0ecd 0x1dac645876480a7) (w 0x1c4c6458d96813b 0x1ce204ec707013a 0x1cc438d80af9086 0x1ee404e814d8e66))) (q (q (w 0x1d0a014c01d0052 0x27600e805380a6 0x2f743aa88430ec9 0x54c419875e82a7) (w 0x5360a682530e0e 0x1cfc38e88ff0e59 0x17fc15a814d0e82 0x2743dc85bd0b2e)) (q (w 0x1caa014c0290a7a 0x1c8439288d90ef2 0x214c3aa409d882a 0x5360d1860f1086) (w 0x54e0e180611b55 0x90c0828103101e 0x1dac0bb8b4d1c4e 0x1cc20a6c14d0ebe)))) (q (q (q (w 0x2740a68733015e 0x1cb458e8746815f 0x18ac05787410e3a 0x45c00e802900a6) (w 0x2d0c22d40298a6e 0xa4383870b0e26 0x14e23a87788053 0x2be380862b0e0a)) (q (w 0x53623288231691 0x1d840c3cc9b0edd 0x67c0a686310313 0x319c2de414d803a) (w 0x14dc0a687010c62 0x5360148465003a 0x11942528c671bc1 0x6220cfc01d1686))) (q (q (w 0x14dc0cf86310c5a 0x536014801d029a 0x18c463385371bbd 0x740a687670313) (w 0x1d0a0a6c02908ca 0x119400e814d0312 0x2f743b040298052 0x12aa0a6c01d0e4e)) (q (w 0x1ba0cfc0291582 0x11b46008bf10aba 0xc7c04e81010846 0xc7c0a6819f1c5a) (w 0x1f642fc840c80df 0x3c414b84250b36 0x2d0c05786fa833f 0x534315809d033e))))))) (q (q (q (q (q (q (w 0xa400e806f0a6e 0x11b45c0406f8e26 0x40463487471aee 0xa456086f70346) (w 0x1d0439e801d0e86 0x1bda04ec06f0e3a 0x1d1c29b819f18d2 0x1d0c39e809d0c56)) (q (w 0x1be014801d00de 0x1d9c2cf8e3d0e01 0xa4037801d0e4e 0x1714723894c813b) (w 0xa60378029013a 0x1d0c3b081870ecd 0x1bc01486310c5a 0x28dc4bd4029803a))) (q (q (w 0x7438a406f8b66 0x2be03488ec813b 0xf4c12189bb12e5 0x1bc20c3c765029b) (w 0x385c46341a5815e 0xab64128e3e839f 0x38740d2872b039e 0xdcc6508d98834b)) (q (w 0x90c156846108d2 0x69438e86f70e8e 0xa470e809d0b5e 0x30cc46341a58e1e) (w 0xa46ff83bd039f 0x58436d42ad813a 0x1be1e9806e8563 0x1cfc38e880b0e59)))) (q (q (q (w 0x2dec22082b100de 0x3bc0988133001a 0xe4c15a80dd01d2 0x20946d786011aea) (w 0x16bc2e08ac10f36 0xab42e98029013a 0x69438c809d039e 0x414081815280df)) (q (w 0x1c2c5a682531066 0x1c4438481770486 0x54e03787070267 0x2b040d2cc690de1) (w 0x1c3c04e806f02a6 0x24641c589a080df 0x3c41428aef0b52 0x16a455488fa82a7))) (q (q (w 0xb242fc87ad0826 0x61a0a9c0f102a6 0xb6c3954187834a 0x1c140348186839f) (w 0x61e0e781a50e8e 0x6966e2881b0e39 0x20f20e7cdc51035 0x6940e782ad91b2)) (q (w 0x18ac0c38dc5082a 0x6962ae8b58830f 0x54e14b8153033d 0x1c1c31581330e31) (w 0x1bc387818702a6 0x22d470e406f813a 0x18c42e28e051c8e 0xa604e806f0052))))) (q (q (q (q (w 0x5fc33b82b704d5 0x30b40d58c190cde 0x211c4c9828d020a 0x11b4308406f84a6) (w 0x54e29385148267 0x33120bfc2970e11 0x1b2c6544187833a 0x136462d419f82fe)) (q (w 0x240c29e872304d6 0x2c4c39285c910ae 0x1ca4390862f0e56 0x1b2c2dd8299033e) (w 0x10320cfc17f04a6 0x117426441cf88ba 0x123457642ed890e 0xb142054383821a))) (q (q (w 0xb6c30e42c58826 0xe6c4ea419f833e 0x2604147439394e6 0x94c06f80e1030e) (w 0x145402881b48737 0xdc41f643a38a2e 0x2b0c6d743bd86de 0xfe422f85d5077a)) (q (w 0x117c2658169098e 0x49c51d8350877b 0xfae07b81248797 0x10a42d5850909b5) (w 0x106e673860c8823 0x1842213c3ab06e5 0x48a220c4770aca 0x293222dc1270022)))) (q (q (q (w 0xae460842398472 0x122c67f44778582 0x174c31b44998b6a 0x1452255c6050c06) (w 0x139e2d784d90a42 0x16a276c08517fd 0x2aac27686e1020e 0x36ca02dc13f0272)) (q (w 0x16844d144ed8586 0x51416745038b2e 0x1426229836a828b 0x212a28cc9d905e9) (w 0x116c0938259006e 0x265428c828d0522 0x16742d484288a77 0x7861eb81e08a87))) (q (q (w 0x153634086c50a99 0x99415a87d704fd 0x15ce29084f28ab3 0x167e416898f0845) (w 0x26622ebc6590e3d 0xb6c30645ff8936 0x16b43158d308c0b 0x179e22a85e68c13)) (q (w 0x183e1f984370839 0x92230ec37d1ad1 0x11f22bec53f0afa 0xb6c4a3444d889a) (w 0x193616d8c0c8c93 0x17b21c8c2430721 0xbe426f841308a2 0x6a4191850489bf)))))) (q (q (q (q (q (w 0x193e23188fc8647 0x53216bc47105ad 0xc6c211414d80d2 0x47c48f89f888e3) (w 0xca427f465181ba 0x114c52543298a02 0x145c58088ea8a03 0x199e2d78521119a)) (q (w 0x240a341c2bf138d 0x3d44a6468b8b8e 0x1a6622e84ca8d23 0x172416d88891681) (w 0xfcc23c8ddc8d43 0x38406f84570c8e 0x16dc57d46a78d4a 0x1ac608687f48d5b))) (q (q (w 0x1132359c62b1291 0x15da35dc3cd078a 0x1b0628d85150456 0x294a351c6a30d6d) (w 0x37448446b78a4e 0x1b16296884c8d87 0x213c161817d1a69 0x1ade2d786b68d8f)) (q (w 0x2d5236ac7e9081d 0x14bc42646d9852a 0x1bd62af8be68dbb 0xf4c38dc46f095d) (w 0x12440b38b988e4b 0x1cc62448b068e5b 0x1082399c483160d 0x176459347358b16)))) (q (q (q (w 0x1e2e31683bc8e73 0xd643c9cbc71099 0x33e42b289008f37 0x1ebe077840e8f43) (w 0x1231fc0df0c7d 0x103a3dbc9931636 0xa14275c38b09d6 0x1f2e0b088de8f77)) (q (w 0x16f23e7cb191299 0x166c2d0838d152a 0x1e5e20684130f2e 0x1f660348b1f0cb1) (w 0x20423efc2b511a5 0xc6c34e47e181ee 0x1fce22a84b68fd7 0x37923fac2431841))) (q (q (w 0xc2c57047ff805e 0x125c5b7480b95c6 0x8449b87fe902b 0x90c63a481f81de) (w 0x8f611e8d2c9043 0x383241fc4730845 0x298421784430766 0x10a2420c5b707ee)) (q (w 0xee62db85150772 0x294a425c0690795 0xcec46b48539b3a 0xfdc0e748558b6e) (w 0x7e40f982f6839f 0x21b602c88b883f3 0x61a438c3fb14a9 0xddc18148778576))))) (q (q (q (q (w 0x14a4550869086ef 0xa7c14d86311292 0x120c5b7429f98de 0x15ce26c85728d23) (w 0x1eba444c4971c19 0x3ac20647af861a 0x6fc1a348a187f6 0x337a042c007010a)) (q (w 0x6fe567840f0986 0x23ea459c6cb16b9 0x341ab80d509d6 0x130c09c8aab027e) (w 0x2a3a1abc40d1232 0x22c447d8aab1552 0xd5c2d483fb001a 0x207c5d581be86af))) (q (q (w 0x42421741bf86ae 0x207e2968b5e86af 0x2bfa45cc7d70819 0x19840b148bd8622) (w 0x11b451446618cee 0x235e0bf85c2917f 0xdca46cc62f1b69 0x25c428f48df88c6)) (q (w 0x2396579802891c7 0x252a475c8c7159d 0x165c2cd89af1586 0x23ee23288ed8b7a) (w 0x2f9247ec9cd14c1 0x1c07a48ff9832 0x244612081c09213 0x31bc14f8e3b0f9d)))) (q (q (q (w 0x132a14fc2310c62 0x2e942664915891a 0x249e12c8186923f 0x161a496c24518a5) (w 0x112c2d5423b8476 0x34606680d1085a 0x111c42080d50b55 0xfdc068840d081e)) (q (w 0x24225c4d90b6e 0x29dc5a983448013 0x17c02c8640868b 0xa343378d568b57) (w 0x2640a74841851e 0x24f63c6877c8133 0x1b1249fc3af0756 0x1b16571830b0b4a))) (q (q (w 0x252e1b88483188d 0x30ba4aac3e91605 0x2b7a4abc4d90a4a 0x3bc48349598682) (w 0x256e51b842c920f 0x258e5848d5b15d9 0x24224b8c11312b1 0x33c22749098016)) (q (w 0xb6c70740cf8816 0x25de0f882f4889f 0x57c16d853b089e 0x25e62ec8a588a77) (w 0x188c5ca822f1091 0x258c3e3422f8ba6 0x1a7a4bec3f7159e 0xb6c57c497f8b56)))))))) (q (q (q (q (q (q (q (w 0xb6c2af841a9313 0x1ca414c87028837 0x146c1aa8572931f 0x136429681c9039a) (w 0x38431f41cd8b5e 0xe4e1cc839286ab 0xe66443858d09d9 0x230407080130fb5)) (q (w 0x80e10183948c7f 0xe5603181a31221 0x20d2460c4011025 0x3ac14148358802) (w 0x13c410382829223 0x232c00649918322 0x26640ca800c9333 0x267623486029333))) (q (q (w 0x1ce62b6873906e5 0x13ba4cfc1911a29 0x26862a984ef9c1a 0x383427784a30ae5) (w 0x215a251c52109b2 0x268e15f85c91ac2 0xbb24d7c085032d 0xdc43c49b982ce)) (q (w 0x9c6ab40398072 0x164c69e40278656 0x116c01f87b690f3 0x4046358d6f0522) (w 0x26ee08c82f28f6f 0x27361468d57051d 0xb0417881f30bd1 0x27462928dfa83e7)))) (q (q (q (w 0x1e2a4eac5b10849 0x5a46f7478b890a 0xf8e23183e293c7 0x13a24f5c6311631) (w 0x16bc0a944e98c62 0xff61fe873282a7 0xd5a399c6310f9d 0x123c46c435787fe)) (q (w 0x236624d893e8f9f 0x24f21dcc33b0771 0xfc013493d8936 0x199e26c8666804f) (w 0x146241fc31b107d 0x6dc0f0451985b2 0x12946a084c883c3 0x27e61608c06927f))) (q (q (w 0x17aa497c1e5125d 0x6f24fec5cb086e 0x43c00641bd93b6 0xa94151828c93b7) (w 0x104c1c7884c8547 0x2c4c3a042a589b2 0x16d42458b06940f 0x28461cf8d009413)) (q (w 0x3682517c01d0e51 0x8742824a3782be 0xc041a84505842a 0x28ee5dc87088603) (w 0x1c0a243c4870d31 0x2364267469995b6 0x132c1c284ce91b3 0x29361698b449497))))) (q (q (q (q (w 0x255220dc1a30835 0xc543d949558c5e 0x1dfe0d1877e94ab 0x297e1fc845d1585) (w 0x16942cd852114a5 0x29be1a18a5294d3 0x2f7a272ca6d09c9 0xe2539c10108ea)) (q (w 0x2fd46574035806a 0x11743d640399782 0x43c5b847ad87f2 0x4241ff879c9503) (w 0x1e7631f8da487ff 0xdca541cb330e15 0x18042ea89691012 0x18dc25b84510c3a))) (q (q (w 0x1a5c1ba832d130e 0x19bc33986750cfa 0x2f94509819b0356 0x129438b81e3054e) (w 0x31a415a86070b72 0x3f43ce81f10fee 0x265441789bf0a76 0x13e40af844f05b6)) (q (w 0x1f8c62485e6854f 0xa9c2e482b91426 0x7c416d87f7137e 0x1c4c227815f105e) (w 0x48c193812883e3 0xdac4c387f2854f 0xc9e664847308de 0xea2196c33914a1)))) (q (q (q (w 0x14044c343a98a4e 0x27841a9453b8a7e 0x234414645e785f6 0x19ce18984128c6f) (w 0x142a33ac5ff0c69 0x258c511450b8b76 0x16444d4467d87ee 0x8141c389ae8f3b)) (q (w 0x15cc559884d0f36 0x6960d28ab6840b 0x18da3cdc4731461 0x2a4431447f385a6) (w 0x18e2404c5a107e2 0xb64322482f8ba6 0x5400d81c291a3 0x8ee2a3823a802b))) (q (q (w 0xf1e1e38473095d 0x68c4798a210521 0x36542f444af85b6 0x25e2479c3cd0a8a) (w 0x96c4e6496986e2 0x261e1db8ca692f3 0x13fa0dec19d0379 0xdf444f49af873e)) (q (w 0x273607c8a70913f 0xff61fe873106e5 0x174412c82df0551 0x152632085488553) (w 0x17662d985d90c45 0xa72398c8790281 0x21e609b81390112 0x38c4c982d919e1)))))) (q (q (q (q (q (w 0x60c33586690cb6 0x381c402466b802e 0x288600e873a9427 0x2562339c4630ce5) (w 0x176c3844a31821e 0x4b609688f68bb7 0x2a8a12dc25b124d 0x39c00648f780f2)) (q (w 0x12544b44927955a 0x5760ae86e894a3 0xb8410b85690d0d 0x87e4df821e8ad3) (w 0x86a05bc0b70c51 0x1a1e078821b88c6 0x2a345fe8a810019 0x2a06088843094e3))) (q (q (w 0x32542cad10f65 0x743a6401f803e 0x2a3e00e8748951b 0x148426c8b890ae5) (w 0x2aca54ac1971523 0x37c41858279054a 0x2562152c90b0a42 0x226a54ec34110a6)) (q (w 0xdca44dc57703ca 0xe3c5594835906a 0x13646f3885b062a 0x163442b485b8a42) (w 0x2b2c0f385de8b1b 0x176624285d88bbf 0x11162ee84451595 0x24f22eec4511a65)))) (q (q (q (w 0x6fa49ec56d0676 0xb0434040f181e2 0x16362c6826c837f 0x2382551cacd0e21) (w 0xa9c1934aaf93e2 0xad429e8a34854f 0x1f863f0895a946b 0x1964384495b87a6)) (q (w 0x5360a6870a956b 0x1cea55cc7110de2 0x1f02560c8ef1c02 0x1145324ad58b4a) (w 0x136446686b70456 0x299622183728457 0xa6a488c25f1221 0x2b7e61a841301e6))) (q (q (w 0x388a570c2bf101d 0x21544004ae588de 0x57c3f04aef88ba 0x277e29f89de95f7) (w 0x323ecc15f0fb1 0x3bc4acc80712b2 0x49a57fc3f701d2 0x37c0808c19006e)) (q (w 0x2c6c16c81b701c2 0x94c080828f02be 0x2c0e0808ad309f2 0x2c0e58186d90e11) (w 0xd8258acbff0271 0x83c0374b198396 0xb6c6e282f2963f 0x2ca624f88fc964f))))) (q (q (q (q (w 0x1bc259dca990df9 0xe2c53e4b458532 0x41400b86469693 0x9ac1368c2d1a5a) (w 0x94c423828f17ee 0x2d165a28b54820b 0x4ce16d81330851 0x192c07b819b1479)) (q (w 0x391414d4a3d969a 0x119439985c515fa 0x32125aac6311ab2 0xa425afc2db05b2) (w 0x1c6212dc28d04b6 0x15b456e4b6185b6 0x59c525837295bb 0x18bc2ec8add0926))) (q (q (w 0xa43a445d985a6 0x2b3438b899715e6 0x2bf45dc87550e12 0x176416987210b5e) (w 0x265e5a286f116c2 0x259c3aa819f1215 0x18ac38b8721057e 0x3412f892696d3)) (q (w 0x1cf44a88754924f 0x2a6c038892696e3 0x23bc6a08b710dca 0x2da438482971216) (w 0x17644cb862b0e2e 0x17663788b4516c2 0x3742493c0551669 0x265e2d48a6101da)))) (q (q (q (w 0x2cd6232882309a1 0x238e2b683ab11c5 0x2ee24edc9db14c1 0x2d142d7842501e2) (w 0x1c8a078c6f10e1e 0x3c438486831042 0x1c3c45a87171216 0x3c65a286f10bb2)) (q (w 0x271c391819f15f9 0x1c5c14b8709057e 0x3c414b87091042 0x176438788b50e2e) (w 0x2e0a078cb450de2 0x9ac13682370076 0xbc46688847051a 0x32642e682bf04a6))) (q (q (w 0x2ee43848afd0e46 0x1c2441085af0c5e 0x3c438c862f1772 0x17642d788b50e2e) (w 0x3c6378870f168a 0x1f1c56780e912b1 0x12b4206419f87ee 0x2a1438444ad84a6)) (q (w 0x149c21282048bb3 0x21da102c4d90b5e 0x21de13586838586 0x3734102c30b0409) (w 0x79e0f38262916b 0x29bc21285531b45 0x37345598573109a 0x154e2d784d90a42))))))) (q (q (q (q (q (q (w 0x25664ed810914c1 0x25ba4edc61910b6 0x324b7c33b021a 0x2a741dc8e0d01a2) (w 0xfdc55e87c71bce 0x148426c8b450b5e 0x2a161218de894c3 0x14fc45684df10c1)) (q (w 0x21866e280f089bf 0x1ce254ec0db0e11 0x18d454a81e783ce 0x2d142d78bbb0b7a) (w 0x2adc29084d9094a 0x1c225b0c00b01e2 0x6460b78191192e 0x6440cbc425032d))) (q (q (w 0x17845a285af16c2 0x16bc0cb41918a42 0x13644d08521168a 0x65e1b7836d0a42) (w 0x6440cb850d0ae5 0x1bc45a285af177a 0x3c455b852109b2 0x65e48b89328323)) (q (w 0x94c15f8c871be1 0x16bc0c884250e12 0x2120c8c5210de2 0x294c5de8331061e) (w 0x148455b8191000e 0x3c45a285af09b2 0x2ef439740858de2 0xc6c5af41918b5e)))) (q (q (q (w 0x2f5c43d8d8d0572 0x5840338c210f96 0x214388430f8482 0xebc1028368810b) (w 0x1c4426c8521156e 0x3c42528b45010a 0x2b02042c6f10bc2 0x2b3429f8709052e)) (q (w 0x1bc40788b450e3e 0xc3c6a14205810a 0x241c006430f8e16 0x2aac36981070b52) (w 0x1c24187813f0272 0x2d1427c8acd09ba 0x1bc4477820501e2 0x2a6c58a4107810a))) (q (q (w 0x1c1a102c16500e2 0x1f5a083cb45020e 0x2d140838707159a 0x2c8a083c0850de2) (w 0x94c04284df057e 0x41c14b8709057e 0x28a438c40858de2 0x2144ac8b2908da)) (q (w 0xac2b98aa2820f 0x1f409b8707005a 0x41c1588159168a 0xb60788085021a) (w 0xa6c566890b0df9 0x2d14384802d0de6 0x16944d28634805b 0x16bc3f6833515e6))))) (q (q (q (q (w 0x178407884a5168a 0x2ca431a407d810a 0x43414b8b57120a 0x3c4252802d10c2) (w 0xb60ac80850bc2 0x18d43cf849f132d 0x2d1414b8b571216 0x4342f080f1094a)) (q (w 0x2b6c0424107810a 0x21465c8718810b 0xb40838709057e 0x298c0d286fc805b) (w 0x1f437b80f107a6 0xb65a2802d0de6 0x26aa03ecad50fd9 0x142a042c243194a))) (q (q (w 0x41e53b849516a6 0x24f41b98bb10109 0x1ee42e98af3020e 0x1d8c39188af16e6) (w 0x181c0168b450b5e 0x2bf43dc89da810b 0x3c40428521156e 0xc4400581e6810b)) (q (w 0x216c2a98191152a 0x16bc21287b9116a 0x2adc29084d9168a 0x22bc472419181e2) (w 0x2140c887630e96 0x216303802d168a 0x26ac12e844506e5 0x2eb44288d4d03d6)))) (q (q (q (w 0x18ac3f8856f0536 0x148455b8dcd0ba6 0x21437e870309b2 0x21601680f1168a) (w 0xdb41b7854f09dd 0xb4381852109b2 0x1bcc1858a848323 0x3c455b855d168a)) (q (w 0x371c1fc8038834b 0xdc42bb87f50dee 0x2adc2ae8b450de6 0x2bf42fa857301e2) (w 0x1c0c0d28ab30aa2 0xd745424039805a 0xebc6b58a53008a 0xe41b98571076a))) (q (q (w 0x2adc2ae8191034a 0x1bcc37e84d90a42 0x2145a280f10b5e 0x15743fa80f08073) (w 0x214c63f8d908323 0x64439f84d90a42 0xb6c5a285af0486 0x6461da80850e32)) (q (w 0x5940d2c3bb05e9 0x1c6416d8d9102b2 0x13644298039010a 0x1c8c29083b50b5e) (w 0x1d2a0c8c191168a 0x2adc3b1802912de 0x3c40168b450322 0x11a40cf41918072)))))) (q (q (q (q (q (w 0x1d8c1b980290e96 0x64401c802d168a 0x17d41c78c9e83cf 0x298470684ef07ee) (w 0x148426c80f1094a 0xa5e0f3819115fa 0x1c1b984250945 0x2d142d7829714de)) (q (w 0x148426c81910072 0x109444d419183ce 0x79e29084d90b5e 0xed41b988650c69) (w 0x136455b8afd0456 0x149c07884a5168a 0x64604281910e22 0xdbc1858d251099))) (q (q (w 0xe45a285af084a 0x1c4429084d90322 0x7a41318aca852f 0xdc42ea857707f2) (w 0xc3c6118750861f 0x1c6416d802d084a 0x2adc2ae8039010a 0xa5c537800b01e2)) (q (w 0xdc438884d90a42 0xa5e2d78b450322 0x2140f385f5033d 0x3c455b819106e2) (w 0xe414b8afd168a 0x1c4457e86350e22 0xe607884a5010a 0x8ba042c02d0e2d)))) (q (q (q (w 0x25bc1b941918c56 0x2140cf8af108c2 0xa4386419f95fe 0x21401c8b4509ba) (w 0x12742084085833e 0x1f1c23085f306e6 0xa6c13b827315e2 0xfdc2d7888b0b82)) (q (w 0xb438180290df2 0x2145a2803909ba 0x79e6e2881c833f 0x67c3158b270e31) (w 0xb438180f1056a 0x79c078419f810a 0x2140f3cb450de6 0x41c1b942738e32))) (q (q (w 0x174c31589ab127a 0x67c1398b730d66 0x21438180290df2 0x13740168b450b5e) (w 0x79c38c40858072 0x41e0428af30c56 0x231c1b983f90959 0x41c21287090072)) (q (w 0xe62d780850a4e 0xe418283e506c5 0x3c4158808b0426 0x207408380850a4e) (w 0x214579862b0e32 0xb438b8b450e0e 0x149c11584e6805b 0x12f417683728073))))) (q (q (q (q (w 0x692042c7c90976 0x1314173408b85b6 0x1140d9804906c2 0x1922024c339009a) (w 0x41e12780f18aba 0x1c6404283390092 0x2bcc6ac87171602 0x29f445040498a4e)) (q (w 0x1e943e48049001a 0x2840da40498e12 0x12e4078824f077e 0x45c00680911142) (w 0x1c5c57986d9005a 0xd8458087191ab2 0x216198852707ba 0x41a048c4c31b21))) (q (q (w 0xcc41b08085008a 0x1c5c3d2804907ba 0x149c58087191ab2 0x283435f40498e12) (w 0x169429385af032e 0xcc41b9408587f6 0x65c04286b708c6 0x1242d283f91722)) (q (w 0x149c38486d90b5e 0x18643c281548093 0x18d40b6872f0c36 0xcc41b984690102) (w 0x45c00686b7022a 0x149c57986d9005a 0xfec1fb83f90b4a 0xce448b835e8103)))) (q (q (q (w 0x149c2d284030102 0x1fcc31440818b5e 0x3dc2d788a30e32 0x1c3c01686d90bae) (w 0x111c224850f01b6 0x97c1b988c10886 0x1b54182830b001a 0xc6419883350672)) (q (w 0x21604087a50b5e 0x196438f811100f9 0x21c418586d9005a 0x57c40d87068143) (w 0x4040af845a81b7 0x57c6d640f1805a 0x20343944107805a 0x41c32341978e46))) (q (q (w 0x65c016815f09c6 0x1fbc38c862b01e2 0x191a078c02d02be 0x7b4696845b1b5a) (w 0xad438389111282 0x2bcc0af80db01e2 0x21c418580c308a2 0x28401681010db2)) (q (w 0x224c1b040a18e1e 0x15b4127804501b7 0x5b4020814e81e3 0x12dc1e0832d06c2) (w 0xe2c1b984430892 0x1f1438c80f1022e 0x41e2938451005a 0xd7c1c2807507dd))))))))) (q (q (q (q (q (q (q (q (w 0x10c06d407586b2 0x3c403a8409020e 0xb43e28719001a 0x21404087a508a2) (w 0x1c2402480a10a4e 0x1c7c5888a4481b7 0x18ac00682a50cb2 0x149c57986d9005a)) (q (w 0x2b9a078c7a50b5e 0x10c221824f1632 0x3403e89d31622 0x3c401c86590e3e) (w 0x16bc3d286d9005a 0x57c06d40398a4e 0x214040802d0072 0x1c3c38480490142))) (q (q (w 0xc3456f40398092 0xb40808ae880fb 0xfe40e585148103 0x21620684130b4a) (w 0x1c1c01680810cb1 0x1b6404282791be2 0x20629385af0b86 0x1c6430c861b02a9)) (q (w 0xb438386591926 0x93c0b6855d0db2 0xd840218041008a 0x45c040881f065a) (w 0x1c3c2938af3005a 0x170c03e88a1001a 0x376436c85af0a4e 0x12401c88a100fa)))) (q (q (q (w 0x1b642d785270b86 0x227439e40398e12 0x22142eb40418e42 0x10404a850b0e32) (w 0xbe418a83b3076a 0xfdc2098bab0686 0x3cc3ff85a10b4a 0x16bc18c800d1362)) (q (w 0x11645086d9005a 0xab42b684a10c3d 0x6d2024c71d02be 0x15b4310851f044e) (w 0x19640808ba280fb 0x271c38b40498092 0x1f438c80490eaa 0xad42dd83730f2e))) (q (q (w 0xa0c5d58a530626 0xfe41fb8a690826 0x16842d483f10b4a 0x16bc4d880f30ffe) (w 0x3402286d9005a 0x2ae438340459142 0xb43878049822e 0x206290807d8db2)) (q (w 0x12636c80490059 0x21651185a91559 0x1c8439e8c3f0e91 0x13c42f786348143) (w 0x9d413c86131596 0x16bc2e1888b081a 0x101c03d40db89b2 0x9e42b9407b8b52))))) (q (q (q (q (w 0x1ec30140f18826 0x1ce40f58635058e 0x3c420383111322 0x6cc06d85a10b52) (w 0x1f426c84e7119a 0x16bc04085c31116 0x3834078407b808a 0x18f42eb40819216)) (q (w 0x1b6401682f90082 0x2041f883410632 0x11403d833f07f2 0x37402480a08083) (w 0xfe404080410826 0xd0419f86d9005a 0x145a020c04500f6 0x1f426c852101b6))) (q (q (w 0x11403d80510082 0x9e454840418b5e 0x199c1fc81e5081a 0x266419f80511c1a) (w 0x242c07888a109b2 0x2a42022c5211416 0x103413c82750bbe 0x26c04540499216)) (q (w 0x16a420389910496 0xebc26481590092 0x139c58683711c62 0x2c0438c80450d82) (w 0x3c418889171416 0x136429089991216 0x10436c88a10b5e 0x12645f8716808b)))) (q (q (q (w 0x1c64016811716aa 0x1c1c720870c80f7 0x19f426481590e16 0x1b64016804500f6) (w 0x1c2401c80070082 0x1f60808dc880f7 0x1c2c3838c3f0e19 0x1c64514846d0cfa)) (q (w 0xb408b8b550e2e 0x37f420980dd000e 0x1b64022800700f6 0x1ee38480390082) (w 0xebc28f892f0369 0x1c2436c85af0756 0x32e40ac8b3c8103 0xdcc0408719056a))) (q (q (w 0x16941fc86730506 0x26c407987ff0b52 0x2d54450807b001a 0x10436c802d022e) (w 0x327203dc7090072 0x114020836d0f9e 0x93410588728103 0x15bc1f38389070e)) (q (w 0x1e341b9827904ee 0x37f420589850826 0x11436c85af098e 0x124c02080810c5e) (w 0x19cc1b9408b8082 0x22c4d880f307f2 0xe4020807b0102 0x1ffc5d5407b8e12)))))) (q (q (q (q (q (w 0x147a040c9b101e6 0xb6c306855d19ca 0x22e080833f0b92 0xdcc2b3837508ed) (w 0xb6c514808b0c1a 0x392c04dc70d0b92 0x2862d283f907ee 0x183423c847b1b35)) (q (w 0x1c3416d8a290572 0x26c48e8aa903da 0x25c44c585c9056a 0x1c5c38c85c30142) (w 0xb436c822d0ff2 0xc5c1b783750b5e 0x34050840b0e0e 0x1fe438b87190102))) (q (q (w 0x104022807b045a 0x1b6401685af1142 0x1eea020c0390e12 0x292022c4030812) (w 0xdcc19f808b0a0e 0x3cc4b1800d0e1a 0x1ee38b802d0b5e 0x11403d8a3f081d)) (q (w 0x12fc231845d0b76 0x18bc38c851d0972 0x1b6a022c2b508ca 0x1c2c1db80b900ca) (w 0x26c1b98a530126 0xfdc20282830c4e 0x117408b85a90b4a 0x292032c2b508c6)))) (q (q (q (w 0xdcc19f86490aba 0x1e1a03dc0f3001a 0x244045c25110b2 0xbc08081150506) (w 0x103c400870d000e 0x19403d8aef1446 0x117408b85af008a 0x12e426184bf08c6)) (q (w 0x1c5c31787190a3a 0xad401686d908ca 0x16ec0458282808b 0x2a2032cad11192) (w 0x145c0f48227028e 0x16944b685bb0746 0x16bc032840f0b52 0x147400683730db2))) (q (q (w 0x454048802d0202 0xad401681170e1a 0x14741b9804501ba 0x2bba032c45d08c6) (w 0x214c048407b87ee 0xcfc2dd85a5187a 0x1c1b980851446 0x11406e807b00ca)) (q (w 0x118c22e86d90b5e 0x18bc38c84511056 0x2972022c4650e2e 0x97c1d18acb03d2) (w 0x13642d7800d177a 0x214c6c840658a42 0x21540328c3d067e 0x216c42684031c1a))))) (q (q (q (q (w 0x130c02284d90a42 0x117436c85af0c5e 0x1c62022c46508c6 0x1c5c2ae856d0c92) (w 0x1d2c03e86e680cb 0x25a03dc3e11562 0x1f605f80b903fa 0x1c64383807b0401)) (q (w 0x19457e8717005a 0x1340a74085867e 0x7fc26088e30762 0x21436b8add014a) (w 0x114403285af067e 0x13ac2d18642810b 0x1c5c2d787cf0c3e 0x3407980651116))) (q (q (w 0x2072032cafd0a3a 0x1ec267808b82b2 0xb403287190e0e 0x124457e87170db2) (w 0x117436c8451010a 0x2bf428e846508c6 0x11741b98685008a 0x53438e404588c6)) (q (w 0x1c3a032c73d0e7e 0x1c1c01680650fb2 0x1c3a032c6d9008a 0x266c385407b808a) (w 0x1c72032c06500f6 0x1144032872112d6 0x10436c802d008a 0x32c201cc7090072)))) (q (q (q (w 0x2994300404188de 0x1162e9862b1356 0x19610782191841 0x2d344ca80fd1831) (w 0x38242e0406580ca 0xb408b85af1116 0xb203dc03904ca 0x1f84032408582be)) (q (w 0xb6c1e98df90c96 0x2a0c5ad89d280cb 0x16bc27c80650e16 0x1c6438683f7010a) (w 0x99402b807b0c56 0x15e0168039022e 0x15c03d86310e1d 0x33641068d6a80af))) (q (q (w 0x1b72032c4f90336 0xa6c26c80570616 0x45c485803904ca 0x2f14559407b805a) (w 0xa6c0e6807b060e 0xe4132802d022e 0x20d203dc90b0a4e 0x2c40a7408584c2)) (q (w 0x354095820b0166 0x184c1b0830901ae 0x7140e481c7114a 0x146c3608a530c32) (w 0x15c01c826502a6 0x2bcc29385af0b86 0x1c3a048c4010016 0xa6c049c70d1606))))))) (q (q (q (q (q (q (w 0xb401c8265022e 0xcd404bc5af0b86 0x1ec02b85570122 0xdcc2d780850a4e) (w 0xfe44098ace80f7 0x75c05a8150810b 0x1c3a048c51307de 0x110c0158091012a)) (q (w 0x103c06b8263055e 0x2141b183f90816 0x340438373061a 0x1ec19a8339022a) (w 0x170c01c82650536 0xb408b85270b5e 0x72460b800c8057 0xa6c015851b0362))) (q (q (w 0x994016811700f6 0x149c2d785c30072 0xac56b86348057 0xae293805715e6) (w 0x26cc03dc5af149d 0x16942d783350852 0x2142938096810b 0x24c016402b8056)) (q (w 0x24602b8716810b 0xc1455e83850751 0x385401580850127 0xe413281170b5e) (w 0x1c32015c527005a 0x149c5808719169e 0x21601680390056 0x24c1fb807b06e5)))) (q (q (q (w 0xae042802b11b6 0xa3a03dc0e11851 0x25f2042c25310ee 0x12341fb885514fe) (w 0x3dc4f68aec8127 0x13bc1c78abc812b 0x342258e0d06e6 0x13641fb89d10772)) (q (w 0x148415989570a42 0xb401c8265022e 0x114424f897c812f 0x1c6438880391532) (w 0x25c437809105b6 0x24601c8091005a 0x1c3404880930e1d 0x1641aa88408123))) (q (q (w 0x40412981270246 0x244581802c8127 0x19ec1cd8c3e812f 0x94c080828f033a) (w 0x28616a8b1a8137 0x26a052c6791c21 0xb412984ed0142 0x1c1a04dc0390122)) (q (w 0xb4048809b1606 0xb45a780388143 0x31dc38c40a98122 0x1c8c3aa85290152) (w 0x26e050809b0b5e 0x31da054c033177d 0x1c6438785210b5e 0xe4050809b169e))))) (q (q (q (q (w 0x271c04dc02d0122 0x192050cb010e32 0xac2d7819b0152 0xaec1478091082a) (w 0x1c3c58080a10586 0x40401c8253012e 0x3852032c02d0122 0x99401681170b5e)) (q (w 0xe2032c0650072 0x1cdc27040918bba 0x24429f82bf101e 0xe403285a509a6) (w 0x1c1a032c09b0a7e 0x61a032c0650a52 0x1ec61482bb01be 0x1944b3883b09da))) (q (q (w 0xe401682530136 0x15c38b802b0e16 0xb0c6af85e88057 0x203c1cd867a805b) (w 0x1c2a01cc25309da 0x1c2202bcb010a66 0x12438c4065852a 0x32543a3404980ae)) (q (w 0x11b402b802b0e82 0x1ec29988fa80f7 0x1c5a024c0490c62 0x1d0414c85c51626) (w 0x1ee02b87470056 0x1d1c048c02b140d 0x2d3c39d409780ae 0x25c38b846512fa)))) (q (q (q (w 0x1d1c02482950e12 0x24438b409780ae 0x15c3a380970b8a 0x24403d86f68123) (w 0x246589871280f7 0x38dc1b940978056 0x18c423283bd07c6 0x1ec02480970e2e)) (q (w 0x20aa024c0570e32 0xb544684057857e 0x3604003880a80f7 0x103c2cd877b084a) (w 0x2ce4185852d0056 0x1184067840c800f 0x2b3c00640978baa 0x286706840a8137))) (q (q (w 0x25a2054c36f1bc5 0x2c601585ad090a 0x231c059ce0d1579 0x1df41da88488173) (w 0x33b205fc5b50936 0x25b438440d593b2 0x36e2d0840e81af 0x3c602f80e10249)) (q (w 0x2d8a083c1110855 0x3743d94115865e 0x51e4fe847e8257 0xb120a6c9df0e45) (w 0x18bc5dc41518616 0x5565f1897e82a7 0xd120b6c16515b1 0x1c220cbc371092a)))))) (q (q (q (q (q (w 0x2f8c2d5419f84be 0x6ce6a582f48363 0xbdc42b81ef1a69 0xd4a0dac2bd03f2) (w 0x1c220e2c89f079a 0x9fc38441c78502 0x72e14187088393 0x3d20e6c2850e11)) (q (w 0x39c38440f584ca 0x3ae075870881cf 0x1c22076c0ed0e11 0x3cc38441d784ee) (w 0x79e149870881e7 0xb2a0c5c18b0e11 0x97438441eb84ca 0x7f6163870883f3))) (q (q (w 0x1c220c6c18d0e11 0x99414d4195832a 0x806132829c83ff 0x1c22105c2c90e11) (w 0x2484384420d9232 0x89e4588708841f 0x1c22115c8510e11 0x2574384424b8b4e)) (q (w 0x93e28e8708849b 0x1c22128c9d70e11 0x2904384425d8fd2 0x986598870884bf) (w 0x1c22131cb570e11 0x2dac3844273948e 0x9de5fa870884eb 0x1c2213ccbbb0e11)))) (q (q (q (w 0x9f4384427f986e 0xa061328c2a84fb 0xaaa141c8e90e11 0x99447a428584ca) (w 0x77613281dc8527 0x1c22053c0a70e11 0x99471d42958ab2 0xa6e4ea8708852f)) (q (w 0x1c2214ec90d0e11 0x1eec38442a59142 0xab643887088557 0xa7a157c7e70e11) (w 0x2664384429f84ca 0x80e13282028567 0x1c22162c2651211 0x1eb438442c7933e))) (q (q (w 0xb2e51c87088593 0x1c22173cbab0e11 0x99443c430794e2 0xc3e48887088613) (w 0x1c22096c12d0e11 0x81438443138d0e 0x2060408708840b 0x1c220a8c26502a1)) (q (w 0xe94226415382a6 0x9962e4860d0eee 0x1cea196c9810249 0x148c0b7871f1906) (w 0x136427784f50a4a 0x1d2c2bd874d0622 0x271c480891b0a7a 0x1e0a188c373191e))))) (q (q (q (q (w 0x3846e142df85be 0x18a44178624865f 0x1ccc38b43318b66 0xce470d876c8673) (w 0x178436287148673 0x69219fc21b0672 0x36c31182d302b2 0x133c2d683490092)) (q (w 0x2c41b9848f07ba 0x1c4a0d2c62f0436 0xbe436d814d072a 0x1240158955034a) (w 0x123c71b84510692 0x86c31780b106e6 0xce4378833f0e2a 0xacc2d28ae28093))) (q (q (w 0xd641b1804704ba 0x16d450e414d855a 0x334583800c834b 0x16d41fb8c6f1286) (w 0x6fa10dc7bd0916 0xfdc4d641bf8572 0x3be0778844855b 0xdca159c3f70f91)) (q (w 0x2b3c14b8431019e 0x33e15983f70b2e 0xdca19cc55f0c99 0xcfe19b84311246) (w 0xdcc24180cf16dd 0x2c15280cd0862 0xfdc04d400b8566 0xcfa005c00b0f9a)))) (q (q (q (w 0x30d4074800d021e 0xfdc206800b0566 0x117454083728017 0x7a04dc00b08c6) (w 0x7e204835b1812 0x103c18687cd0019 0x2e445218489003e 0x118c22e83f706e6)) (q (w 0xa2a005c09b0016 0x1a44706401f8f3a 0x26e1fb8c6d15d6 0x2362066c59d038d) (w 0x68c00f40cf8916 0xb4c69f88f0803f 0x11444a2401f803e 0xace1fd8a22854b))) (q (q (w 0x4fa19fc07b1a8d 0x1c41a1cc43129e 0xf4c2af8b58868b 0x86410e884686ab) (w 0x173429f8c7c86bb 0xda62f58b9d0bda 0xdbe11a835d0b09 0x1f21b8c5fb0ab5)) (q (w 0x4ea03ec36d07c2 0x80409f43898402 0xc21cac3890292 0xc60c984f50412) (w 0x28ba0c9c3950c51 0x82638f872b00ae 0x9ac3b48591136d 0x156c27a816f1a76)))))))) (q (q (q (q (q (q (q (w 0xbf42a64395803a 0x164449a82dd06f6 0x32a44158b5913ea 0x1d342af84ff0486) (w 0x1b2a17ec4dd072a 0x114417e870d003a 0x1c5422882090e32 0x64c597836d0632)) (q (w 0x205c00685a50062 0x148c1da83330766 0xc2c1ad83630a5a 0xfdc59c877b01f6) (w 0x72a0c9c59b0b42 0x64c0ca80a706e2 0x205c0068b2f0062 0x16942d4836d0666))) (q (q (w 0xc2c59c877b06b6 0x1c1c52b87128063 0x9841c784f502de 0xfe41b980fb0b4a) (w 0xc2c1b185230062 0xe22053cb390ef6 0xd1c027852d080a 0xd6c1b1852307ee)) (q (w 0xc4053877b0616 0x22ca0c9c0fb1672 0x64c59782030a9e 0x3ec0188373014e) (w 0xc61fc85a50616 0x2e44053c38508d5 0x1b320c9c3f90062 0x5c40ba85911396)))) (q (q (q (w 0x354a0b8c27104da 0x1c6c6244195846a 0xdd427b42038bca 0x10412287e30db6) (w 0x1dd40ca82030b0e 0x5c415d82c30e1a 0x1c4c38383c107e2 0x1b2c0b842098e1e)) (q (w 0xcc10487290ed2 0x54400680dd0a46 0xfdc0c98c35165e 0x2ce41fc80311722) (w 0xd7c1c384268067 0x169418585310f7e 0xc459c877b07f2 0xd7c432842682a3))) (q (q (w 0x7438641718b4a 0xfdc104c7150327 0x1bac122893085fb 0xbf21a3c7270ece) (w 0xc2c01981710a5a 0x2ce41fc80310ef6 0xb8c314403382a2 0x29c16383470ede)) (q (w 0x7405341718782 0x1d3420d8752858f 0x1b8a163c2c70e3e 0x74547871f15f2) (w 0x187c31482d30c72 0xd7c2918171058e 0xebc1ef83ab075a 0x1f5c1c2800706e6))))) (q (q (q (q (w 0x2e440a8803304c2 0xfe41fb877b0062 0xc2c2cd85a10b4a 0x64c51340079672) (w 0x161a018c38507de 0xf6412281950406 0x1c4c38386db078e 0x1c3c38b88370576)) (q (w 0xd6c19988c70e1a 0x395a018c4510062 0xc2c52f84631722 0x2ce400680791586) (w 0x269a019c0070f5e 0x12c012415187be 0x42c04c402586b6 0x9405384430892))) (q (q (w 0xc40a888c702ca 0x2caa012c07901ba 0x110c05340318a46 0x454215835b118e) (w 0x9403c810f066e 0x4f405a81da804b 0x2d6098814e8133 0xfbc22184490132)) (q (w 0x29c02780510096 0x3ec1af8a27070a 0x834012853104aa 0xcc03c803115c6) (w 0x2b0c3d78b39001a 0x1c2012c30b000e 0xdcc2218449016a 0xeac027804b07de)))) (q (q (q (w 0x2ce4006803315c6 0x1c56183850f5e 0xce29687148063 0x9403c803106be) (w 0x1c3d78b39001a 0xcc1b140318616 0x3403c80250062 0x1c3d7830b1672)) (q (w 0x962328a8e800f 0x190425a83d11861 0xce15f858c8063 0x32025c1010241) (w 0x13e5d7827301d6 0x158419288290839 0x6fc53a405188e6 0x1e605f80b880e3))) (q (q (w 0x53204cc5ad0321 0x7dc2c040a79722 0x2d615e823f04d6 0x15fa05cc1ef10bd) (w 0x25dc17940fb878a 0x16243498328822b 0x48650a860d0cee 0x1e620a7c02b1295)) (q (w 0x2c020a8c8470076 0x12446e741658a5a 0x82403285c482e3 0x1de424987048323) (w 0x7720cacd6f08da 0x131c0ac81951ade 0x25344118b3501ba 0xd2431885c50532)))))) (q (q (q (q (q (w 0x326c3b3419588ca 0x25820edc76f0526 0x12940ed820387b6 0x1c340ca876108ca) (w 0x54466c41918322 0xc0628178832b 0xfd45f8417984a6 0x6420edc4e50512)) (q (w 0xac0c441918326 0xd2423280290e9e 0x1802014c1930322 0x6262e98d310502) (w 0x1c1c03f80730019 0x1fe446870280e7 0x336c4fa82dd1821 0x221c2af8c391236))) (q (q (w 0x23142f541918b92 0x91616d89a28413 0x3e607c80fd0c75 0x95628b8d850a35) (w 0x7940f481eb0089 0xac3048d99157e 0x3432022c62b0b5a 0x63438341e587ae)) (q (w 0x7262d481c8831b 0x39e073819f038d 0x4ec02381c9085d 0x362c38341c9821e) (w 0x1de03b870683d3 0x42601581091541 0x203a0f5c95f0bf9 0x76438342098412)))) (q (q (q (w 0xddc20c8db883b3 0xdbc3448883078a 0x5dc709863b0d06 0xfd4129814102ea) (w 0xd3a0bbc2bb07e6 0x18400c81c50fd6 0x1f6c0de8cf30cfe 0xfcc3da82bb02ee)) (q (w 0x13b40a0858b07ea 0x172c34e417784a6 0x135c18d83cd0b2a 0x68c1a783531a8a) (w 0x9860308a030032 0x178c34e83cd1a51 0x2aba140c5c90b96 0x135c29f85f1198e))) (q (q (w 0x2fc41cf82810b2a 0x190401e8c630842 0x19fc34086d104c2 0x6f442f8cb30cf6) (w 0x94c27681410fb6 0x9861a581c0837b 0x290a140cb1f108d 0xcdc1fb8b25012e)) (q (w 0xa4e2a289c2812f 0x54414cc0171a31 0x371438742c78f32 0xbac65f892485bb) (w 0xf04266891f08a2 0x2c3a342fd82b2 0xde447043258eba 0x2c631780b08653))))) (q (q (q (q (w 0x311a199c49d0679 0x16d4528433d8056 0x4b6097812c868f 0x5c2097c5b5032d) (w 0xac502417182d2 0xa5615f8294832f 0xcc2068c0d301a1 0x16cc12a40d38056)) (q (w 0xcc62cd880884ab 0x1221b7c5c9139d 0x5d470940498b72 0xdd62a2857c86e3) (w 0x1c1a14fc00b053d 0x14cc38343778a5e 0xe262928706870f 0x1c1a1c7c5310e0d))) (q (q (w 0x22438343958a56 0x23604687068113 0x1c1a047c08f0e0d 0x62c38340838106) (w 0x74e0e987068317 0x1c1a0d7c1af0e0d 0x21c383418f831e 0x7460e88706810f)) (q (w 0x1c1a0f3c1e70e0d 0x754383406580ca 0xa860db82a083ab 0x14da1cdc1b70a71) (w 0x6dc29a43a3836e 0x7fe0db81fe8753 0x13ca0dbc1b70401 0x1f4c2e14201831a)))) (q (q (q (w 0x32467943ad8b62 0xebe15f88368193 0xfc18f80f11831 0x494009826e81e3) (w 0x15bc069426f81c2 0x1a3c18040d385ca 0x3ee2b080fa85cb 0x40431e84fb1105)) (q (w 0x7438143b18b1e 0xee603b800c8767 0x333a0c1c0170305 0xddc1d643bb857a) (w 0x14fc0158dbc875b 0xf5e1c385c2877b 0x16a415543db8fa6 0x1e214ac2b5052a))) (q (q (w 0x20e44e4407987ee 0x23c44d4855d0b22 0x200c3eb42ab8346 0xf7626f890301ba) (w 0xf7e0a58149032d 0xf8640780dd09bd 0xe2426c818f1195 0xcdc02188dc831f)) (q (w 0x1ff450788f88087 0xf9618a820e87c7 0x4dc09e81b701d9 0xfbe10c8cd887cf) (w 0xfc6257846d116d 0x73213cc18d04f1 0x9e21fcc0ed0316 0x314446e427986ee))))))) (q (q (q (q (q (w 0xfdc54f43fb8b62 0x67c0c681c68803 0x2fba127c1e7049e 0xa0469b437986f2) (w 0x544178899314da 0xa0616c825319ea 0x6600d80190fb5 0xdc20bbc1770379)) (q (w 0x6f63ed880f0576 0x107a15dc2bb0cbd 0x15fa201c421073e 0x32202c23b190a) (w 0x1dc04181d101ce 0x76e14381da83a3 0x1982143cb3f0381 0x37c36644098572))) (q (q (w 0x117c1b940038006 0x28245b3441188ce 0x103220cc5b50916 0x1bda20ec25d1692) (w 0x35c2212c6ff1256 0x11745c84427890e 0x1b5c217c4cf0996 0x20c00644318c9e)) (q (w 0x191c6d8444380ee 0x111e6ea836a888b 0x1eaa224c9950889 0xe042a687e3073e) (w 0x18a42ae857f19a6 0x11b416982d505b2 0x29ec214444b886e 0x188c31285a1165a)))) (q (q (q (w 0x360c4e6445f8b6a 0x10e621c843a88cf 0x33aa21dc2530d36 0xbc42a3821d0ac2) (w 0x91e12381e516a2 0xbfc1c98bef1009 0xda4307861d048e 0x10441174247802e)) (q (w 0x4c00887da845f 0x552008c01912e6 0x14462a8351113e 0x32aa00cc31f07a6) (w 0x2f3c40782d5047e 0x18fc6aa82531c1e 0x12a45ce405182be 0x152c6994155836a))) (q (q (w 0xe4e201847e85e3 0x94c33581551425 0x5565708c97002e 0x104619f8151183d) (w 0x11ae00883d31afd 0x8be245862d045d 0x38c163807b0cad 0x14fc0c14477802e)) (q (w 0x1a046838cb30576 0xc9c0da82370cda 0x60e15f815f179e 0x5f423bc17908ed) (w 0x19c4455864088ff 0x2b24618883c890b 0x162c6978cd8890f 0x1b1c48181051996))))) (q (q (w 0xcfc082c2bf0a7e 0x1202248c25315ea 0xe961d2856b0d46 0x16042bf82330181) (w 0x19ec01a84848183 0x355450d812708b6 0x8ce080815b13f2 0x3dc18c8bb70c45)) (w 0x3104625801f05a6 0xc64155401f8b6a 0x16d4216842b0b42 0x10ae62580f70557))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18135842856281024625795076),(2,234198726703366148),(3,15369576601),(4,1040457422702567571),(5,15101255881),(8,53331213328389),(10,37936372719621),(12,309521885859309492746494484505),(14,16979533911),(15,77380661294731180741402665),(18,1139532216121892960),(19,30830486416546752706707495),(20,1139536065151549513),(21,2040039),(22,563017027187785773),(24,2535541387121168366561799740375044),(25,68726724927508),(26,5838544903),(28,37781145733483925388730393),(30,218258896773124),(32,563003285842878544),(33,1108003719323132039),(34,1148557009912053813),(36,9408960997607634829460),(37,391830761445163016),(39,1031442525657808948),(40,463924091960074265),(41,572013784035156041),(43,69827377725493),(45,6789122479188066500624),(50,136901613223976),(54,3726665689087957188612),(55,30831335034323189283274792),(56,15089999627539622133777),(57,80274080735272),(58,574471886228703599404045074567),(59,84121834545192),(60,9445881522747860533463),(61,26105864236),(62,68009715026025071334457476),(63,9297843589432784191512),(64,120958628175924),(65,84121834528808),(66,37780887402496352330072068),(67,110510113595432),(68,84122371432488),(69,10805567529),(70,110510650499112),(71,110511187370024),(72,15436079229),(73,30830818462433781957787673),(74,9298280527662785986583),(75,1139532765945471175),(76,1148557009912316124),(77,9335160512714548895894),(78,16980574295),(80,1031445275578351822),(81,1144024261347057696),(82,3689754181594427990020),(83,70126147159864027523874868),(84,1153060608130384091),(85,67102983767830900373586054),(87,436896997510029337),(88,140204444491995),(89,1031445275578392782),(90,60476696707117),(91,631423777755140872551546732710),(92,32988906004525),(93,549711270910478344856752283790),(94,1842001386330562566),(95,9445881522746920943823),(96,5903611202507966890092),(100,373811964620619780),(102,1112490274037334068),(103,9445881507353758130336),(104,9076816018191837995155),(105,1148544913606688943),(106,43984693354518),(107,846777896961876020),(108,14161494171),(109,16845930644),(114,127008492937366),(115,828752501658509364),(117,10000425012),(118,84122639835188),(119,125908846583941),(120,14456835245865532232684363010661335058),(121,10000310324),(122,684629066775560245),(124,213856689512452),(125,59380540760137),(130,37782695453659593135472680),(131,122060220711059),(132,1121514518138265747),(138,4161118240),(144,2576138397605417973879515526840364),(149,14430011413),(150,689133765310586932),(151,1148544363515273416),(153,9076766473646993563758),(160,47832111587335),(161,216060074876946),(162,1135011021490184339),(163,105785658358789363949223996),(166,8560320688878599569460),(167,1121520016971981000),(168,4161183751),(169,9408961009154117541940),(170,37782621648668899787735064),(171,1044962115666501657),(174,69518547749554900041015321),(178,1148554809546907849),(182,689133216293068933),(184,1153045214430617745),(187,309514027251078080563043926040),(188,3763374506008939503635),(191,136901614051380),(193,4612122915423555747865),(194,722987208006830026910370938884),(195,2140020493476518051844),(196,633902378470275646622208081973),(197,90718635196456),(198,125905154768936),(199,127008962027560),(200,69827377815639),(201,16980295801),(202,252558508504482631453908467751),(203,77078319285472674971369662),(204,59380405968901),(207,12013690932),(210,1148539965200187542),(214,4649043430118823370777),(215,127005338427432),(216,14647178713120658104329),(217,572009384847474720),(218,68723033874464),(219,136351857418281),(222,37782141835142058941251602),(223,224858516987950),(226,563017028798586888),(227,828760198978109492),(228,609131486028015899737309896756),(229,846774597487591476),(230,846777896022474804),(231,123709756727444),(232,8597011484801921089576),(233,128105520898088),(234,6789194543930004275240),(235,103916265185332),(236,8560118003803140194344),(237,31133049917342937078095876),(238,9334737104521325355032),(239,247617327813474940895273492550),(240,1117018606568546321),(241,4575067281746565644332),(242,7248355345),(243,101715093651496),(244,1121531562514907176),(245,9445872513899271258322),(248,4686017986358740844569),(249,68727664525357),(252,12550823988),(254,139100906020916),(255,101715026550825),(256,8560320698773867495464),(257,1148557008503054556),(258,828746454008995892),(260,945824649412313141),(261,139100905906228),(262,115461875507252),(263,118210654576692),(265,8560329695528098078856),(267,3355828239),(269,140204712927447),(271,4685968424769251753998),(272,138554371514557),(273,12819111996),(275,828760199582089268),(276,6912614447),(277,139100905914420),(278,1139547611433017528),(279,9408979023552627531982),(280,1139547610023649464),(281,4612145433420820062225),(284,68722496970784),(285,68724845813801),(286,222105577070609),(290,8523849781),(291,6328084874122727480663926843190707968270655335707560070258694),(292,11953940563712092479558),(293,1022418281489924148),(294,990876039654703156),(295,7379386761600534216744),(296,1139542110049198132),(298,631419546256495281921452195974),(301,279247368904425476),(302,10000318516),(303,118207634645044),(304,2988701341749629755430),(305,1153058408234164276),(306,38388006891177951707627582),(311,238718269719232517),(313,118210989957172),(314,120960708714548),(315,120960373014580),(316,1121522211564716072),(317,328801257114370053),(318,1112492474402897972),(319,990907379896852532),(320,47832782774319),(321,6789068420596221313076),(322,105016045436981),(323,48362678163893033298632742),(329,572025879065657421),(330,576940511387058890802079440948),(331,684630166488514613),(332,166646381895917574),(333,1121523864993734708),(334,846777896962039860),(335,76473745596118427185119285),(336,136351858229289),(337,4094124054),(338,1153045206041075745),(339,37782510923143171079872532),(340,69823015378970),(341,9408839394916714733609),(342,140202162643145),(343,103366442246196),(344,9664471073),(345,1026930676136566916),(349,68723436593172),(354,83572884037685),(355,279252316438331413),(356,123709756219444),(357,1130504672546816052),(358,1013430876867526816),(360,328789163828887577),(363,4685909896117984157740),(366,15033630753),(367,38385719301231086422605830),(369,17114325164),(370,15052993564246603268100),(371,950360687451996212),(374,123709756670112),(376,563005484933161013),(382,77379554490038381133307937),(383,31133049948873631759269904),(384,11953940559863398596612),(387,7933005276386017091636),(388,74959304463343812181368885),(391,103365100068916),(392,4422095194197244041327918568669209),(393,1013422629590343732),(401,60480052338695),(402,1144032511308595272),(403,1837537373954170912),(404,432396697558720590),(406,1787942797303676932),(407,238718270792998917),(408,9408911450314413629510),(409,14430101639),(412,8523669526),(414,1121518367436030152),(415,3689632565710375133188),(417,828750302635163782),(418,828750302635237512),(419,1153061707776221399),(426,572013784035041321),(427,1108003719121936531),(430,7449518127),(435,1576329145255452749),(436,2535528999559530187260511503294468),(437,224306412503116),(439,69827377463343),(440,26296276637646806627688466),(442,11954053169645493993521),(443,136904835899432),(444,38084705520616069168504910),(449,136904298913945),(451,136904835670056),(452,128108608659496),(453,14094540948),(455,128108474212392),(456,68726859538473),(457,866596112205286806849086701590),(458,128108608430120),(460,68723033874473),(461,1117020816129196073),(462,7248404528),(465,1049465172316979241),(466,38085258954464577559642158),(467,968384434159108228),(468,1117020816129425449),(470,1121522215726293032),(471,68725651185684),(472,463925193283641369),(473,684615321202122776),(476,689131016531509288),(477,4161183789),(478,75263896975361173205983273),(481,436896997912944708),(483,53332488675407),(484,436900846203306001),(485,4990022472863264430258459691393032),(488,563003284902903825),(490,53332622778385),(491,1121531560635858984),(493,1121531560635605032),(494,84121028960316),(495,77078319285472674970869911),(496,68726255222837),(497,968356391780409406),(498,1031442522436575284),(499,74959304463343811375964201),(501,83014805782536),(503,33551454891329966674599942),(504,7932671965476793163814),(508,6936804518167793008680),(509,9187446905099137114213),(510,9076811512392852275335),(511,1148541614467260563),(512,9076834030390317596806),(513,47834259382294),(514,2555893127714692444202957944504361),(516,309514026291725786591868944400),(520,2028389529189993270509296863559684),(523,495452589698629695),(524,77077507516134644034158792),(525,8523669545),(526,1013425378704801844),(530,69520614010078283704901656),(531,1153045214631919776),(533,9408839394913560207401),(535,1153045214564786336),(536,1153061707440529568),(540,53882311630898),(541,4575233934175976914997),(544,69825498570814),(545,84122438541352),(546,2287634973513629089796),(547,405366852517576753),(548,2287634973514098851844),(549,5172633493304331810996967516536895),(550,3542202753600629358668),(551,69825498415129),(557,17593863946245),(559,77380661330763833568460990),(563,17114986956724561094761180560468639748),(565,252569087158806578371603087366),(568,423386199030833174),(571,30829563953225233487560725),(575,30831334881188706250850325),(576,12913288357382778961998),(578,14647174209518815985668),(579,14610384309663539208224),(584,2535553766520934125657029756649476),(588,1148557008301646014),(597,9335169523762027266236),(599,999917323299905577),(619,224307217989731),(623,81372249890876),(625,27112472608),(628,1139547610292166844),(640,68726725288027),(641,1130521714037350462),(642,56629546967087),(644,15053106167432971141196),(648,4649007398023202455628),(652,3154378774),(669,1837537374222688337),(672,1143996227424518168),(673,122060220711091),(676,2576088872447580480642132840857604),(689,6913015855),(692,69825900986415),(705,486432743375577096),(719,633902378359595112352035946518),(725,1787969185918369801),(738,139104932864184),(748,7932946729590055813172),(749,1148555906038005812),(755,563005483926495240),(760,68727664844892),(767,140202699579596),(770,8523825262),(773,69826371084375),(775,51133398310982),(778,1148553160883421371),(779,119860794826897),(782,51132458672198),(786,1153061708313116862),(795,47833453936662),(798,47834259308569),(799,29139205824517),(800,218254266122244),(802,213858904293420),(803,222652312633348),(805,8523259942),(806,8523726870),(807,1153045213423935648),(808,66498852539084404294885397),(809,3318025),(810,3350793),(813,3318037),(814,22542136057863),(817,3318049),(820,3252517),(821,30226355422014931149717525),(822,3350821),(824,3252519),(826,9482761484153076244684),(829,217707194990636),(831,222105241501740),(832,224854020571180),(837,137997098721340),(838,3318085),(842,3252551),(843,3318087),(844,1148556457873997848),(845,558497487125069900),(846,222657145061452),(847,217709342736460),(848,8523849788),(850,3318109),(851,8214690355266556165292223898001429),(854,127008694263961),(855,3318111),(856,123709488152729),(857,1148557009912398039),(860,8449491581455825870908),(861,3542202753600629383241),(865,13154099221),(869,16911933493),(875,140202833862860),(879,1148557009912447183),(890,572013784102264905),(914,436899747497435209),(918,123708950913159),(920,47833655091207),(921,139104932864148),(922,67625804152854),(953,463922444504809545),(955,69827377741886),(959,56629546786838),(960,463922444504735766),(963,1071984270166614182),(964,69827176489022),(965,140204712927451),(967,40133852315665),(968,8254898198),(969,9298203974172413665476),(970,56631627538511),(971,1153060609539670164),(972,4161183766),(973,436896997912944672),(976,69827377618992),(977,10268893316),(979,1148557009912430812),(980,1013411081497002120),(984,1148557009912299708),(985,14430011540),(987,47832916819993),(988,140204713124072),(990,17114521750),(992,1040449725517078678),(993,1108009217821393049),(995,14765711508),(996,123709152665801),(997,53330340814865),(1000,1148557008301686972),(1001,136901614051368),(1002,101715094208552),(1003,10268876852),(1005,3557064724),(1006,76473782309392211704676384),(1007,12683911200),(1009,3320765255823988736044),(1010,140754200223928),(1019,69825498669118),(1020,140204444491960),(1021,1153061707440586905),(1022,69825901346878),(1027,118207768879236),(1031,4026966036),(1032,328785314934104086),(1034,135254628819094),(1035,10268876934),(1036,905307647808536721),(1038,8523161632),(1040,68723637919785),(1042,1153061709319733421),(1043,135254830145686),(1045,69827377725500),(1046,495452589698629654),(1048,8523235366),(1049,454896551270432809),(1054,53332622778400),(1055,436896997912944662),(1057,572013784035156009),(1059,4161183782),(1061,4990022472863264430258460295430169),(1062,9298203974172413624516),(1063,68727664451629),(1066,1040455223410835663),(1067,68727664902197),(1070,68726255386672),(1071,4026966052),(1073,7248412713),(1075,463926291520200745),(1076,53332488560672),(1077,68723637919776),(1078,40134322102279),(1079,563003283896442905),(1081,9445881518899099713708),(1082,68723033899040),(1086,436889300727308313),(1087,360328107062009881),(1088,74357719601440902301278233),(1089,3557081110),(1091,8389607469),(1092,1031446924644434117),(1094,68723033841696),(1095,83015275585544),(1096,6510329873),(1098,1026930674592751688),(1099,69825498259481),(1100,1153058410315161801),(1102,328801260268757017),(1103,68727664648261),(1107,53332488560657),(1108,108308405493830),(1110,563009333827764284),(1113,16912654389),(1116,120960373170228),(1117,81915763957782),(1118,125909182554260),(1120,9076816019291618295955),(1121,47833453740057),(1123,16980353230),(1127,53332622778393),(1129,4026867744),(1130,328785314934104084),(1131,1121531562715979828),(1134,135254360244374),(1135,123709890969806),(1136,432396697558696012),(1139,1121522215726686392),(1141,139102315462789),(1142,9445872513349783879881),(1145,563017028798586913),(1147,905324690909896839),(1150,127008492937348),(1151,252558206309889687446362308612),(1152,69827377872990),(1153,68727664844860),(1154,828750302635278469),(1159,40136737955848),(1161,6912925703),(1162,1153045214430683296),(1165,69827377815646),(1170,69827377856604),(1171,720660063085305865),(1172,1143993478645424169),(1174,22542538711057),(1175,16912982191),(1179,77681785940469776760602760),(1180,59378527240209),(1181,56631627399206),(1183,1013431976714698905),(1185,139103322128532),(1187,69827377872958),(1188,140754200363223),(1190,1153060608130424980),(1192,68726255329297),(1193,14647106647829904506884),(1194,1148554809278275729),(1196,1040453574142926980),(1197,609131486839280781825302331417),(1201,1121518367435563140),(1202,563003283292364825),(1205,53332488560665),(1207,127008023109785),(1208,127008023134343),(1209,53331213451272),(1210,53332488593440),(1212,10847144904494917246982),(1213,9445881522749001416894),(1214,136904097628375),(1216,218254736023556),(1217,69825901404201),(1219,126457260597391),(1220,69825498259473),(1222,2324505948611653345288),(1223,9298280511169976664088),(1226,4160954387),(1230,1139548160517578940),(1236,56631426072617),(1239,495452590437032015),(1242,14967038156),(1244,123709756670105),(1245,279256163923714069),(1246,8389361723),(1247,8523227183),(1248,16980336836),(1249,69826236964944),(1250,68726255534148),(1252,9408965508355497582782),(1254,255033179362054345897000755204),(1257,127008492937417),(1262,68725651120160),(1263,68726255484996),(1264,68726255394893),(1265,1013423728363749521),(1266,56631627210784),(1267,59380540940324),(1268,463924644199129120),(1269,1139547610292166804),(1270,1135029716073300092),(1271,59380540940356),(1272,55531578957860),(1273,8523595835),(1274,8523726907),(1275,14429167637),(1277,12684083232),(1278,68725852823612),(1279,69827377455136),(1280,234199826416320516),(1281,22542538678277),(1284,1148541614467727495),(1288,69827377619015),(1289,3468379726514378416132),(1291,1135030266031128724),(1292,17114587340),(1293,8389091360),(1295,1153060607593316540),(1296,1139528366891671624),(1297,1026936177184374916),(1298,56631627259945),(1299,138553499295951),(1300,8523849822),(1301,108311089848390),(1302,945837290507780104),(1304,1040449725516685447),(1305,70126220825214540153864254),(1306,1148557009911390269),(1307,79792683087193140900184068),(1309,1153058410314539060),(1310,70126220933327874010636341),(1313,981902929958609095),(1316,118207634522244),(1317,1153045214564819104),(1318,1153061706366836799),(1319,1108003719927685321),(1322,125908510998661),(1323,6912548900),(1324,77380661420849021262217422),(1325,1108007568553328772),(1327,125909182669001),(1331,563005485335814217),(1333,52232104517700),(1334,6912622639),(1337,4685936918815998025753),(1340,68725651431484),(1347,905324690909896837),(1348,1153045213558153369),(1349,828750302635278483),(1350,1139537163924217958),(1351,1139533865389334624),(1353,139103322013844),(1355,68726255288373),(1356,68726255484981),(1358,84672462872628),(1361,125352714608681),(1362,56631426146377),(1363,7932928701997742358663),(1365,828750302635262087),(1368,69827377799260),(1370,8412152194057900466201),(1373,1842020078028251140),(1374,14765711556),(1378,40136738021393),(1379,563003285842878496),(1380,563003284903239712),(1382,68726255165481),(1383,14765670533),(1385,53327991848980),(1389,17114521753),(1392,8389042196),(1394,53332421566486),(1397,1108003719927685270),(1398,136904097587350),(1402,68723033915428),(1403,1148544913002610895),(1404,53330475032593),(1405,609131486839280785675740586009),(1410,135254830145734),(1411,1108007568553951367),(1412,136904097587335),(1413,8523825255),(1415,9076838537839242788999),(1417,8523849831),(1419,1153045214430617801),(1421,47832916992025),(1422,69825901010985),(1424,69827377766487),(1426,139102650998985),(1428,140203236450436),(1433,127008023060630),(1435,16913375373),(1437,8412399913480567037976),(1440,8523317296),(1441,463918595274252313),(1443,140754468610253),(1445,8523235350),(1446,8523259926),(1447,69824827269145),(1452,7382630441),(1454,9999712309),(1455,4095636594410694066220),(1458,968361891083747464),(1462,125908847091913),(1465,140204713124024),(1466,139103322128580),(1467,1148557009039925468),(1474,31131684727663347938410500),(1477,1837528577726980174),(1478,563017028798586950),(1479,3800466180030908145689),(1480,123709689569481),(1481,51682885484569),(1483,2535603286540910613948541442342918),(1485,2028456379463271964571826162647044),(1487,47834259144711),(1491,8560302670631463428232),(1495,125908511432852),(1498,139104998924305),(1511,53330340872217),(1512,139103322169492),(1513,8117535747722457980998),(1514,490936345016475656),(1516,9408979023553500029150),(1517,56628204609558),(1518,463926292795433001),(1520,47833453633555),(1521,463918595274121235),(1522,4094124070),(1525,66496380738436621734060102),(1526,47830433693704),(1527,4649011904371877331020),(1528,463918595878494230),(1531,5838782483),(1532,13503584176538181550119),(1533,88255274414892394825711620),(1537,5369094183),(1544,38386900045993434027507756),(1545,123709689569425),(1548,30829305680793252013326340),(1549,21761550277852453192908804),(1552,60479649685552),(1554,136905774579814),(1558,55528894382125),(1560,1783478785128718412),(1562,120959769190533),(1564,69827377815614),(1565,454892702644117512),(1567,391853302507315220),(1568,56629010014249),(1570,56628070391816),(1572,4612176960270029504558),(1573,56628405936150),(1575,968375085693083795),(1576,109409930633317),(1577,216195324652494865),(1578,463918595744276548),(1580,8560329651539981877273),(1582,47830433603591),(1583,549493033964576787),(1585,6308945939),(1586,828750302635262099),(1588,69825498636313),(1589,47833453936665),(1590,139103322169540),(1591,139103322169477),(1592,405366852517617708),(1596,53330475089945),(1597,463922444504735785),(1600,56629009915926),(1601,328789163828871193),(1602,38085258954455229361668140),(1604,1955571067137462280200),(1605,486445391383273513),(1606,563006585048571945),(1607,69827377856572),(1608,572013783363952665),(1611,8389042212),(1617,4021845121114304888878),(1620,4161241129),(1621,2089231806240791149269436493635588),(1622,255033179472752825838554259477),(1630,436891499951816712),(1633,283753167957860360),(1635,68726725271643),(1640,8389115949),(1641,7382630445),(1643,391857152945356807),(1644,30829748429675369062522886),(1646,14647106634083996057623),(1648,69825901084731),(1649,9194250278),(1652,240189082819664412155060797484),(1657,108097937136992260),(1659,98531217785703672605704233),(1660,6375989296),(1667,8389492795),(1673,26391030702085),(1678,68726725247027),(1683,98530332314965985013850118),(1686,27112497196),(1689,68726725247029),(1691,247606748421128088847904817158),(1692,222105442885678),(1696,10805780576),(1697,10805780496),(1700,463918595274252310),(1706,385056),(1710,69827176153135),(1713,222109872660533),(1719,47830903496724),(1725,76170886956420411942215844),(1726,463924093772226582),(1732,1112516666678870180),(1734,6510067729),(1735,88255274419400942389723140),(1740,9445881522749001294014),(1750,391835709717291015),(1751,9445872513899271258321),(1752,222105509994528),(1760,38387490274247046858850308),(1765,6912548872),(1769,76473745614119079718666312),(1773,10134478901),(1775,1139547611433074913),(1781,8523825199),(1785,1139536614974398628),(1786,5369077797),(1793,3763527633344072458260),(1798,125908712800453),(1799,53330475188249),(1804,125908243038405),(1807,7674732831760427630725),(1808,564563529583925776382690467982),(1810,69825095983126),(1814,463918595072925721),(1828,990902429678772372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b2216c85506e5 0xe845ac416d821a 0xe8603483c506a2 0x317a24ac45512e9) (w 0x1a0407185c709ae 0xb64689865b0c46 0x7c69682d305aa 0x94c1cc882115c2)) (q (w 0x7e12185b5159a 0x3e408d866517f5 0x160c20240e39406 0x218c1bf8c3081f3) (w 0x19041e98c7b18aa 0x31145fb80131836 0x90c0d1891314ae 0x5841ec803086ff))) (q (q (w 0x31141bf8bf70026 0x90c0d1891314ae 0x8541c881848027 0x19b40df8d13043a) (w 0x2f3c19382a70582 0xc61218c7902be 0xe742f68379083d 0x151c2c585cb10c6)) (q (w 0x61612182c1110e 0x51a10ec28919b9 0x344c5f6414799f2 0x1a44c6405d80ba) (w 0x33e40a3832b05d6 0x6840c38c6317c2 0x1a5c16a82430346 0x4040c28d2d0d5e)))) (q (q (q (w 0x70401a8646828f 0x614696814717ee 0x96c121805d0202 0x404121818500ba) (w 0x61668e828a828f 0xe20c3c32d0cf5 0xe616c82d5057e 0x2b9434e84730791)) (q (w 0xb64696867b043a 0x1f2c57c83d10572 0x8760b082390482 0x1f5c2fc81c90bb1) (w 0xad44ce41c984ea 0x102c06e838d101e 0x325a120c4690716 0x25c5824289858e))) (q (q (w 0xa2e2da8b250bfe 0x48c16980df0889 0x6942ae80f71392 0x18741c083190afe) (w 0xfdc1e5805f00b2 0x32f422c42a78b6a 0x36c432986a500d6 0x178437f844b02a2)) (q (w 0x10dc2e98bb50022 0x1ae1e984b7107a 0x33e4354823f00f5 0xa9c224869b08b2) (w 0x12dc21b806b10da 0x174c2f085b5107a 0x1ae16e83d30022 0x94c536846715a5))))) (q (q (q (q (w 0x1ac38742a782be 0x18fc65582a680d7 0x29b40af82bd056e 0x1d0437b82c780a2) (w 0x1aa195c2530e7a 0x1ae56d832b093e 0x78c30e84fd17c9 0x14f407d857f0d36)) (q (w 0xbd415a82370956 0x10dc22582f3022a 0x16e441e84b708a2 0x3ee1e985d30bc2) (w 0xcae2da86ff05ba 0x191c338898112f1 0x15746698d2d0cf6 0xb4c16a82d90c52))) (q (q (w 0x8dc47f867e865b 0x383c63c81150c8e 0x16402f832d132a 0x16d41e980fb0796) (w 0x3ee0af85d307ee 0xc641a5888f0349 0x1ac07d832a834b 0x1c2c56d85b90c72)) (q (w 0x2b82035c70f093e 0x2b6c37842898512 0x34b400186468697 0x157461080b505d2) (w 0x11246aa82d30c4a 0x57c41e846d04a6 0xc7426a82488007 0x34b4288868d154a)))) (q (q (q (w 0x15742bf8cd30702 0x10dc30382d30c4a 0xd9422c42e988da 0x1ad433d84810572) (w 0x4542d582370d56 0x181c4ca8e0f18f2 0xc760af883d086e 0x14fc1cf868d0491)) (q (w 0x221c2bf85111a5a 0x1da42e3855d1592 0xb4c17486230c4a 0x17c00180fb063a) (w 0x10dc23683cb00b2 0x181c4b583d3107a 0x1ac1fb85b5082a 0x1c3c385834b02be))) (q (q (w 0x374570825c80bf 0x16d45838a5901b6 0x1ae381849f07ee 0x296407b88bb01b5) (w 0xdcc18285b5104e 0x57c24f82ad068e 0xdcc182806b0e1e 0x16e41458639068e)) (q (w 0x17e56d805f055a 0x18fc40782b7054d 0x69413d406b82be 0x49c09483cb1402) (w 0x82206dc3f70b6a 0x1e6416989c90b8e 0x1c5c3de80f7057e 0x16d458283b517b2)))))) (q (q (q (q (q (w 0x3ee02f83f70832 0xc5437381691c41 0x1c5c4ef8111001a 0x11443d982f9158a) (w 0x97438583f7081a 0xeac1da8bd901f6 0x2824582836d130e 0x16d402f87bd0832)) (q (w 0x2f4a07dc34b07ee 0x17a0d2c31904ba 0x23aa02fc0fb0016 0x3ee1fb895915ee) (w 0x57c436832d0891 0x16d4385801107a6 0x3ec37885d309f2 0x826387805f13a6))) (q (q (w 0x34c43981ed08ed 0x1c0c64b82bf101e 0x9ee2dc863909f2 0x440af886d0005) (w 0x211c0a8846a8007 0x18e400142a7932a 0xcfa156c5b90007 0x6d40cbc1970d16)) (q (w 0x2b840af82d301c2 0x1d1464b886f057e 0x17c4e9827b055a 0x6d61048adb0b6a) (w 0xab643581190f31 0x7b415682d3032d 0x2b8407080d310e6 0x6d43ad8c97057e)))) (q (q (q (w 0x17c2da8adb04f6 0x65e2dc82090c72 0x220c169819b016d 0xcec21980f70f32) (w 0x2de1fb85b50ada 0x1c420dac5b5045d 0xafc59483e1031e 0xfdc42a81b50e2e)) (q (w 0xe920cbc19700be 0xf4c2c3857f046e 0x6d60af896b107a 0x44417c827f0019) (w 0x694288843314d6 0x6d422884370702 0x181c20a896b107a 0xfdc587819709f2))) (q (q (w 0x1c2c0af805f0b6a 0xd2c387805f13a6 0x282442a841c8223 0x17c0cb811107ee) (w 0x4464c0888280bf 0x1d120cbc8c1142d 0xe2dc87030006 0x69602f842b0e25)) (q (w 0xc6432883eb0865 0xd2c43e80691096 0x231c1fb85b507a6 0x1c2c0d2805f016e) (w 0x6944e98adb0006 0x259400f40038e1e 0xc2f085b90c72 0xe4410400380be))))) (q (q (q (q (w 0xe001870e803f 0xe60348c8911a9 0x22a205bc6890601 0x16d4582820f0632) (w 0x69600187170656 0xfdc2da83d31095 0x6960d2815f00be 0x90c16e87df0fb9)) (q (w 0x1c5c2e980fb07a6 0x197406d40fb80be 0x36e02f806902be 0x3ee38580fb0349) (w 0x3ec21480970e2d 0xd2a04bc3f70b6a 0x36e385800301b6 0x9dc0cf84db032d))) (q (q (w 0x10a41d3804f04ba 0x16d44e98273160e 0x25c2f080db07ee 0x1a62001c70f0006) (w 0x3dc3cc82d30932 0x2da04bc0030f7a 0x325c03d81750376 0x16d45828319159a)) (q (w 0x25c3cc88830732 0x1ee02f87bd01ee 0x1a417c812b0249 0x3dc02f807b113a) (w 0x16d458283190f7a 0x5ac70f800c80f7 0x1dfc37f86e907fe 0x1ef407b834f00ce)))) (q (q (q (w 0xbe444e83ab076e 0xdcc42a83190f66 0x974206845d0716 0x16d45828a0900f6) (w 0x1c2c02f800307ee 0xe24f80030016 0x17e1fb87d70715 0x21c1c282970819)) (q (w 0xcd4599835f06b2 0x27b2033c30507ee 0x3146c7407b8c0e 0xd7430840878c82) (w 0xeec66c409785c2 0x1e24065846a816f 0xb6c2e882b70552 0x94c5a5864b0076))) (q (q (w 0x6242aa82848077 0x2643d8862b0bfe 0x2662d8802b0f4e 0x1c44006810f07f5) (w 0xac38983ad01d2 0xdcc26d80d0818b 0x2bac5928b6d0197 0xa5c16280f50802)) (q (w 0x31438c40d187ee 0x1f1c567809901a2 0x1c5401585b107ee 0xe24278409988a2) (w 0xafc5ae87c6818b 0x16f4182867481a3 0x34206dc5b1070e 0x1ec31a40d188a2))))))) (q (q (q (q (q (q (w 0x1d14467898f0fca 0x2af423680db01a2 0x1ee252845112fa 0xb5411f80171955) (w 0xbdc536885f15c2 0x34612982bf10de 0x1ea06dc3770b7d 0xf5a03dc7150132)) (q (w 0x12744444099931e 0x1c4c433871101f7 0xac4be8abd05f2 0x1ee03d84510e2a) (w 0x1c62095c02b0e25 0x3ec3aa416b963a 0xf8a0cbc75710ce 0x32a0d2c2db1bb6))) (q (q (w 0x10045758b6d060a 0x2b3c162829701ea 0xac1fb8abd0f8e 0x3d622880cb8b62) (w 0x65e17c802b032d 0x1d5401583fb0ead 0x2b6c3ae41b5875a 0x2b3c4038197036a)) (q (w 0xe0c1fb897d157a 0x12f42218aa6832f 0x2b3c2e080e9001a 0x16c41fb897d0f8e) (w 0x65c07a41b58fa6 0x1ee38a807b08a2 0xc0a07ac1a30ed5 0x16dc58741978036)))) (q (q (q (w 0x120c24480b28413 0x1234228897c8167 0x85c601821e845f 0xf3c3f1421785c2) (w 0x2d3407e8448843f 0x12fc1b140fd85b6 0x205446380a084e7 0x231a050c3f715d6)) (q (w 0x16f205fc1eb017e 0x1ec4b5427786ee 0xac0d286fe84f7 0x9fe13d87050e2a) (w 0x2fe2e983f7017d 0x1c542d8862b04ee 0x289c19e429784fe 0x2922156c49f12fa))) (q (q (w 0x38342ff8aeb1612 0x37452a840f0716 0x1c0c2d883f7075e 0x9fc097807b058b) (w 0x9ec14b87150056 0x9ec14b87031676 0x18ac03c427b80f6 0x2bea13fc12f00f3)) (q (w 0xa5e1e985b107ee 0x1bfa050c0f70141 0x1c12170c02b163a 0xb8601582e104fe) (w 0xe8c3dc83550e09 0xa5c01586ff05c2 0x246c16b8c3885c3 0x1c1414989c30a8e))))) (q (q (q (q (w 0x1c0c1e9802b0dfe 0xb12149c29705c2 0xb84149802b025e 0x323437e4293852e) (w 0x1bfc17087030526 0x1ec13d82970056 0xe8a13dc70b0e2a 0xa4e09787b900f2)) (q (w 0x377c3ae80a11699 0x4ca050c5b106ee 0x157c1fb85b118a2 0x1d543ab875d0267) (w 0x28601580a1053e 0x4bc3158079017d 0x133a03cc02b0142 0x1e438a40a19826))) (q (q (w 0x15c38c407984f6 0xcf205fc71700af 0x1c540658a27093e 0x117c15f8222852f) (w 0x1064245862f019e 0xfdc38b802b052e 0x1c5403d8079017e 0x1d5c58e875c80f3)) (q (w 0x2cc4b140bf8056 0x250c067cc6f08ca 0x2ca05fc3f7017e 0x15a059c48911be) (w 0x9ec05f871700f6 0x170a02bc0790e2a 0x16c402b83a303fe 0x15e38a802b00f2)))) (q (q (q (w 0x15c14b802b0525 0x1f9205fc71500f2 0x15c05f862f03fe 0x12ca02bc71500f2) (w 0x2bb4236813d02b2 0x110c03d83d3021a 0x1c5402b87d30212 0xac099875680f3)) (q (w 0x1e43ae83ad0eaa 0x15c56d871500ae 0x130c584834280f3 0x16c42e081b50972) (w 0x1e408484430fa6 0x1d1a03cc0570e2a 0x2b6c0158741034a 0x1e602b871500f2))) (q (q (w 0x2fe006810f15d5 0x1c5403c816b0255 0x252202bc05715b6 0x32a03cc3870c6a) (w 0xfdc2d88a4f118e 0x15c03c871500ae 0x2345d340798e2a 0x15c00580788197)) (q (w 0xe1c3dc871680f3 0x2ebc06e8ae1021f 0x43c54c87108267 0x15c03c807b0266) (w 0x31e437f40798e2a 0x1ee16d8243163a 0x1dac087ca250ec9 0x1c5a03dc07b0267)))))) (q (q (q (q (q (w 0x1d5c3af822d159a 0x4cc03d802b163a 0x16c401581ff11ce 0x1ee38a805700f2) (w 0x312a099c1ff11cd 0x2560158769012a 0x2520b5c28b0e05 0x7fc5b98607111a)) (q (w 0xef43aa409582be 0x59438741b58016 0x6d438b4165812a 0x2560b280950516) (w 0x4cc37e8acd02d5 0x15c03c807b012a 0x16c41ed40798e2a 0x15c003807880f7))) (q (q (w 0x43e58e810e812b 0x1e404a807b0256 0x1da2095c71500ae 0xac3af8acd0516) (w 0x43424f82aa8267 0x254095807b0266 0x15e38a805700f2 0x37c05e85ab19ad)) (q (w 0x20fc6188d6f06d6 0x115408083d30952 0x7b4439407988de 0x11b423980d30fc6) (w 0x31203dc5b3094a 0x101c1ad409589b2 0x96a062c1eb1b5e 0x8f417b403d807a)))) (q (q (q (w 0x11bc34e82bf10d6 0x14c38540d388e6 0x1d5a095c7130e32 0x4ac38741339922) (w 0x1c5401580570e1a 0x18ac2d6859e82cb 0x1bc4080831f0ba6 0x15c386802b0e26)) (q (w 0x5ae38581650e2a 0x20942ae86df118d 0x11412182e31842 0x5ac2d685c10fa6) (w 0x1c2c38a81650c56 0x1f4c1a240458e1e 0x1e425b41658112 0x1c4c08083d30f02))) (q (q (w 0x15c386815f0056 0x1b6a03cc7170e2a 0x11540698d4302ca 0x4f2069c6f10e2e) (w 0x34c25a416b9a86 0xafc46983d310d2 0x249c40740d38e2e 0x90c5ed8c4501ee)) (q (w 0x34c0ac82b102ca 0xafc015871304a6 0x1c3403c87170de2 0x1c2c022871500ae) (w 0x7fc1c340458e1e 0xe1c3dc809880f3 0x1e43dc40998b5a 0x34438b407996e6))))) (q (q (q (q (w 0x1c4c634871900f2 0x5aa03cc1170056 0x11d45a6889101ee 0x26404787d30e32) (w 0x1c5437880570e1a 0x322c51a88328133 0x1c3888099021e 0x1bc401587130e2e)) (q (w 0xf6a04cc2530e2a 0x1c4c58987190b5a 0x1c55140d18056 0x266378809901a2) (w 0x11438a80790e2a 0x26203cc0570e1a 0x11438a807902be 0x1ee438c40458e1e))) (q (q (w 0x1c340148c9106ee 0x23b203cc02b0e26 0x1bc403c870b070e 0x11942e286310faa) (w 0x2d1c36b40798e2e 0x2c7426884cb0e32 0x18c401587130262 0x1e40ff87330b8a)) (q (w 0x15c38b85c508ca 0x1c4202bc0450e2a 0x16b4317827707c2 0x1c4c15f8b130e32) (w 0x11402b87150056 0xdcc526882080f3 0x3740ff88bd0ff6 0x2b8431780b10ff2)))) (q (q (q (w 0xac3898b1d0e32 0x11402b80791546 0x129c0ef40458e2a 0xa345728c7080af) (w 0x266159800c80f3 0x2c633d8cd90221 0x346129835d042d 0x84416a886d0161)) (q (w 0xbdc42f82f303de 0x355405840d38c7e 0x34c15e82b710da 0x9b2058c15f0c7e) (w 0xf34226410f9376 0x25c601843d19f2 0xadc66c8deb137e 0x192c0a883bb021e))) (q (q (w 0x1d7416d8b4b169e 0x2da058c2530162 0xec32580d102a2 0x1bec38283d305b6) (w 0x8a4610403b8162 0x34e402840b186ba 0x38406f886d0c8e 0x94c0358a6d02be)) (q (w 0x21a028c03b0e1e 0x2d2c3fb84411946 0x27d433d866905b6 0x2c4669857f0646) (w 0x1c141e980110abe 0x94c01d80510df6 0xee02c83508023 0x440af82430071)))))))) (q (q (q (q (q (q (q (w 0x330c6ae40118e1e 0x443784039846a 0x14600181928023 0x3c401d4059808a) (w 0x37c14780d508d6 0x94c1538e030202 0xf4c00180590ea2 0x1c3201dc011008a)) (q (w 0x1ae02280598006 0xee01d80110306 0x1da2043c53f0e21 0x64c38b40b1951a) (w 0x23543618868816f 0x1a44b982f902be 0xc05b403b8076 0x1cd206ac0450022))) (q (q (w 0x6c400c8487023a 0xf4c5c7835108de 0xc06a870d063e 0x46022803b0022) (w 0xf141e683f317dd 0x3c41a8863d0846 0x37c08f8883042a 0x6670181011636)) (q (w 0x21fa008c0110e1d 0x1bc201dc31b078a 0x114c39240118022 0x3c618d824881ab) (w 0x31bc3b5848d11f9 0x3f631f871701fa 0xd4c175811d0f31 0x31b406e82f9101e)))) (q (q (q (w 0x43e008871717a2 0xf0438b84650599 0x3f40ac8011021e 0x173c35d40fd8022) (w 0x25e6f580d1012e 0x2372068c0fd0e19 0x49444e80f70632 0x2f4463680dd05f2)) (q (w 0x34a07ec5b700d2 0x114448a40d3857e 0xafc31987191056 0x5642f080450b72) (w 0x2e2c48040d381a6 0xdd42bd86811422 0x27fc1b7882b0d1a 0xafc6b1885710ea))) (q (q (w 0x1d4c087c5c9109e 0x5c4188411181a6 0x115c228843513fa 0x18cc41586e30d4a) (w 0xafc0ad8d6311e6 0x34c3a985c90222 0x178402284a50b72 0x1c4a069c0d10022)) (q (w 0x73c3e38463085a 0x44646a80dd07ee 0xb7a08ec2bb030d 0x220c14680850342) (w 0xcbc08e80df0232 0x172401c884f04a6 0x34c008811100d2 0xe6386871901a2))))) (q (q (q (q (w 0x1c6401c81a50e19 0x7438b403980d6 0x216022803900d7 0xd4a068c01d0ee1) (w 0x115c30585ab0af2 0x1a34352867b032e 0x151c15f8d6306de 0x1d92069c5450a7e)) (q (w 0x5bc069876b012a 0x9c429e853f04ae 0xafc01983af04da 0x34e61f82bb094a) (w 0x2a9437a8bef0ee5 0x151430785910b26 0xafc01983af04da 0x2140698033863e))) (q (q (w 0x34e01c8011094a 0xd3a088c11b05c9 0x466052869f12a6 0x1a9c415411b838a) (w 0xafc6b1810f11e6 0x64049410f8b92 0xc6c1e283508033 0x3e2049c5e711c2)) (q (w 0x4642e683cd0a8a 0xee01d80690236 0x115c04985ab0d55 0x240c17d8d330b96) (w 0x24e15f8a970a7e 0x44252810f0e31 0x34e01c80d3010a 0x4425286070031)))) (q (q (q (w 0x135a00cc03901a6 0x27f420f85951576 0x99c01d85cb07e6 0x1a46418c3b04d2) (w 0x30fc12180df01c2 0xe406986070032 0x2e344704019810a 0x1cd44fe8a790ac2)) (q (w 0xc7c3c08bf1105a 0x2f407081108077 0xec07f80930066 0x129418f8be3057e) (w 0x6404280390022 0xce104800c8033 0x203c063843f0285 0xadc15489f30cde))) (q (q (w 0x54404b8cd90356 0x94c41882db0776 0x1c1400884a50073 0x11400c86f90006) (w 0x7b40bc8b9a8077 0x14f41c68d070ab6 0x13641c4809509e6 0x5bc00b81050dfa)) (q (w 0x94c5708c970502 0x77438182bf0dfe 0x1c1201dc0190076 0x11437c8003034a) (w 0xeca042c03b0032 0x11400c803b0322 0x91c64b4093810a 0x244c15f8ae114da)))))) (q (q (q (q (q (w 0xc7c00884a504a6 0x214022803b0766 0xc5a01dc0190126 0x31bc04d85030482) (w 0x2d2c38180f716ea 0xfdc129824505b6 0xc38286ff0b6e 0x640088349008a)) (q (w 0x5da042c0190df2 0x198c0b1409384d2 0x2b3437e81e11a5a 0x16e403f83991042) (w 0x774381803b094a 0x640228011010a 0xc58e870480ff 0x11401d807f0df2))) (q (q (w 0x1141d980858032 0x24c5cb40978032 0x16242c781bd0ee6 0x26a42828bf70ac2) (w 0x310439881a3084a 0xd2400884a504a6 0x6404b84f90076 0x4603f8085063e)) (q (w 0x663b880030ea1 0x1d7201dc0030e31 0x32b203fc7490006 0x29b44e6408584a6) (w 0xec386409384a6 0x26e00e875a812f 0x2f640781f50fb5 0x2d02063c3fd0019)))) (q (q (q (w 0x33ca05cc2bd0172 0x2f442f810302f6 0xb205ec2c31226 0xc7c12980bd0e6a) (w 0xb6c0ca864a805b 0x1d94001874a817b 0x274c59289b481a7 0x48c4fb84b081c3)) (q (w 0x2ccc4e980f708da 0x57c389870d0e16 0x384005875a81f3 0x3e4389870d0e16) (w 0x19c1b940e18022 0x19e4e9849d092e 0x28f40cd846d1465 0x38207cc2db0c96))) (q (q (w 0x19a070c04500d6 0x2bac4634067872a 0xbcc15b809281ff 0x1c6416d8b4d0172) (w 0x114001815f0c7e 0x94c163409381c2 0x41605b80448207 0x16244d740938126)) (q (w 0xb6c30281210c22 0x2e42b4855f021f 0x44070841504a6 0x4440c980448223) (w 0x46600183248223 0x1f242cd82850311 0x81c5c884c70dae 0x2ddc3e8878b0c5a))))) (q (q (q (q (w 0x288400e80250ea6 0x4440228119151e 0x38427c80110126 0x193c21340258e2e) (w 0x19c3864093885e 0x19e008870b0e26 0x38639d80030e8d 0x40c012818300cd)) (q (w 0x40e22a850880cf 0x2e7a088c30506e5 0x124460c884f0b16 0xca208dc2d904a6) (w 0x2d46fa84390ac2 0x37c08d83b1010a 0xb64441826f06d2 0x2c6c0808ae105aa))) (q (q (w 0x19c15f8253192e 0x2c3864085804a 0x443858085016b 0x9400f80670e1e) (w 0xccc083800c8023 0x231c1868a43093a 0xfdc3e3840f08c2 0x4600886f0803f)) (q (w 0x4200fcb25003d 0x9638687130d5a 0x1cf419a839501f1 0x1fc3ab870d0072) (w 0x1042012c045004a 0x2542ad81ed02f2 0x22f442f816f002e 0x178415f880f01ba)))) (q (q (q (w 0xa0201cc25309ba 0x9143b1806f0d96 0x94022801d05b6 0x30d4186827280cf) (w 0x1b2c5ae813680df 0xe54049806f0f46 0x1be0088167011e 0xc840bc84911a6d)) (q (w 0xbe41e0834d1bea 0xda422884130992 0x1d9406e80170926 0x2b84140885f0e7e) (w 0x59c12982bf07c2 0x21600880250e1e 0x110c04180e90565 0x169451640938022))) (q (q (w 0x336412a803f006e 0x220c16a82d90336 0x4dc07b810b0f32 0x3192049c0110126) (w 0x37e008844303a6 0xd441f983c50d39 0xd9c01f8037173e 0x34b40368cd90d5e)) (q (w 0x220c00782d505b2 0x4dc07b87a30f32 0x1d14616809301be 0x1bc04287710ec6) (w 0x22cc129841502ce 0x443878067003a 0x243a007c045004a 0x213402a86ed05f2))))))) (q (q (q (q (q (q (w 0x1e8c45e81370612 0xde3a288b302ce 0xdc3878039001d 0x7426c83890b72) (w 0x3c0c78007008a 0x1c4c00880250e1e 0x4408b8154801f 0x45c64b8ae108fe)) (q (w 0x9b2012c00f0022 0x4408b826b0532 0x11b40728104806f 0xadc05e82190c22) (w 0x2e44188151006e 0x94c27c879901ee 0x11201bc24505b6 0x9438b4039812e))) (q (q (w 0x11427c8039003a 0x45c5094037806e 0x9b413580170022 0x40c178406784a6) (w 0x11cc23786810d3a 0xa2403382d51a5a 0x29b40aa8c2d057e 0x941298011022e)) (q (w 0x15c26a843a804b 0xbfc1a688a706fa 0x4408b847307a6 0xf4c17f4057863e) (w 0x1d1402b83d500df 0x4408b80250162 0x96022801d006e 0x45c01683e10cd5)))) (q (q (q (w 0x325c57082bf0022 0xa32016c00f0e16 0x9b400881170532 0x2e1202bc85f04a6) (w 0xc5403e408583b6 0x103c1b98089013e 0xf0445e86ed1372 0x7dc6fa876303ca)) (q (w 0x1574198808502fa 0x5c02b82d3082e 0x59c365826d10be 0x1d144598913063e) (w 0x74129802d0ee2 0x1c3c008800f008a 0x3e0228097004a 0x4400383dd0e21))) (q (q (w 0x11405b800f057e 0x238200bcb21001f 0x1ddc1c0847b08f2 0xb6c15f8c8f1056) (w 0x15a00bc00f002e 0xb6c42381a90d96 0x3c01b80170162 0x99200bc045003a)) (q (w 0x1ddc1c084370952 0xafc1798c8f1056 0x2dc00b800f05b6 0x11401d800f808a) (w 0xdc0d28712802f 0x1c4a007c00f002e 0x350a00bc00f163a 0x4e400780111312))))) (q (q (q (q (w 0x441fb8a31102e 0x16e40db8011021a 0x1c6400b8045001e 0x5e38780450006) (w 0x1ea409c8047102d 0x43435885b9036e 0x3c008801702ce 0x963868017808a)) (q (w 0x5e0228017016d 0x2f5467b402d848a 0x6ec2108d3306f6 0x32408180790372) (w 0x1a5c2398c4b1106 0x19c14c81750d02 0x2bd416c82d51a5a 0x45c41082bf15c2))) (q (q (w 0x94c0a083990022 0x5c0168039001e 0x8c35c8710805b 0x3504555813f001a) (w 0x217c0b783710186 0x22cc56682d905aa 0x17840078821057e 0x16e40db80250022)) (q (w 0xb40228017001e 0x460038710801f 0x5e5498e191285 0xfc2012cd4300b5) (w 0xb638982db0346 0x79c12780cd017d 0xfdc00387d7031a 0x3201bc00f07ca)))) (q (q (q (w 0x16dc518833b06ae 0x105401680968073 0x9d44638039006e 0x3c1fb83e50e2e) (w 0x5fc2d881c8805b 0xb438a800f04c6 0x1cb400b402d8e2e 0x2da00bc0ef049a)) (q (w 0x7a43a14037805a 0x9e201dc00f03ce 0x6bc3c34045801e 0x18443b3855d0712) (w 0x11e23a805305b6 0x89427881d103a9 0x25ec31485f704a2 0x79c0c682e31432))) (q (q (w 0x1dbc007822b0416 0x11e007822b008e 0x11c3ac84651171 0xb2c6f9803b008a) (w 0x71c0e680cd0496 0x1f5c0c681e705ce 0x1ba201dc00f000e 0xb6c4218d8d040a)) (q (w 0x1c54015817f001e 0xee007803b0fae 0x1c540bf8b730e31 0xee007870d0076) (w 0xec3878465002d 0xb401b800f0fae 0x33840f140178e2e 0x3c16d844f03e2)))))) (q (q (q (q (q (w 0xfc2a48dc0805b 0x265414885650546 0x19345a08e2518d6 0x90c02e810105b6) (w 0x148c3c9814c806f 0xee00784d90616 0xb6c32680f707c5 0x5c378403f8abe)) (q (w 0x454114802c808b 0xb6c0af81f118f2 0x25c401f8712808f 0x11c3878bd104ba) (w 0x25c01fc00f07ee 0x2dc0228717003a 0x13c19988c6808f 0x14e385800f16da))) (q (q (w 0xfdc18a80fb0065 0x14e02987168067 0x1c5c00e8897012d 0x1c4a02bc047008a) (w 0x2f4407e825f07c6 0x16e00782db0e1e 0x11c02980450e2e 0x3d4168405d80ae)) (q (w 0x17403f824301fa 0xc029804500ae 0x2dc0238717003a 0x3c03281e8808f) (w 0x14b4021835e80a7 0x16c4185804f066e 0x57c4ad4043801e 0x15e2d88052809f)))) (q (q (q (w 0x1c5202ec0f314a9 0x9fa033c04700ae 0x1bfa03cc0430056 0x2f4203ec02b06aa) (w 0x1f437d8085819e 0x10c37b80790e0a 0x1c5c02380170e02 0x1a46e5407d80ce)) (q (w 0x11e02387148113 0x24e03c80430145 0x37407b80ff0f8d 0x24c03481291022) (w 0x24e1fb85b102be 0x2143ae82dd1039 0x1f402380790126 0x5e0338717002e))) (q (q (w 0xd440cd805503b1 0x289c03a40679186 0x103c205831904ba 0x1d63c985a51c5a) (w 0x27ac2e281d709d1 0x36241eb4079801e 0xddc032818d0616 0x31a439e407d801e)) (q (w 0x4cc303812a810b 0x114015807d010a 0x11c03c80170e1a 0x185c0ae40858e2e) (w 0xc2c296814d1382 0x3c0158a730e82 0x68c49686e48127 0x14b40a689c10c2e))))) (q (q (q (q (w 0x24c39e87570616 0x24e00780790056 0xac051cb430e25 0x1c3402280850126) (w 0x21638b8047002e 0x1941bb807d1ba5 0x314c377407d801e 0x27043dc86171252)) (q (w 0x3c185852d029a 0x1f603e81a30e16 0x1dac612862b1131 0x1f6015807d0e82) (w 0x1941bb83d300cd 0x3c18f8b43031a 0x1c5c022808500fa 0x19e02380170e1a))) (q (q (w 0x18ac5a1806501b5 0x1e4033875d0b5a 0x1c5c022808500fa 0x3c02380170e1a) (w 0x5e023802b0e26 0x13409d40459642 0x7ec006807703aa 0x8340fc82cf062a)) (q (w 0x73417381c701ce 0x5c2f087d703ce 0x1bc4023c00f031a 0x19e52f80a6809b) (w 0x1e6007830b071e 0x1ddc23684af0e25 0xe4706407d85b6 0xfdc518800d0012)))) (q (q (q (w 0x1f400783e5041e 0x26026870d002e 0xbf415c8c490b0d 0x159c12182f51682) (w 0x1ddc4a3846d08f2 0xe5c30385e10c66 0x1f5c45e82c906e6 0xb6c00b80450e1e)) (q (w 0x1bc40268009001e 0x25411084f28013 0x63400b85e10712 0x1c3854039801e) (w 0x184696803c808b 0xf0c4b9869f0d3a 0xc6c2288bea807b 0x540528473078e))) (q (q (w 0x8ec4318545007a 0x137412183d301aa 0x11c04b80450fae 0x13600780170012) (w 0x4da030c0bb13c5 0x134c07b884d1456 0xe6c0b389a90efe 0x1bba03ec4f9063e)) (q (w 0x7840b384270142 0xb2400b85e10c66 0x21600787d7117a 0x102407b819d050d) (w 0x334465482f50c6e 0x24e38781670486 0xc6404982d300c1 0x59c609809f077e))))))))) (q (q (q (q (q (q (q (w 0x78430a86db0e1e 0x21424785b30ada 0x1c2f0807d0e26 0xb243eb88bd06e6) (w 0x1343878045002e 0x3c0048047012e 0x227a004c6f10e2a 0x31544d481df0b12)) (q (w 0x1161e9831f18f6 0x2d7c2a2868d01e1 0x8ec5ac88631a5a 0xc3c019404785aa) (w 0x67c07581c6809b 0xe4026820080c3 0x2c4c38984d90712 0x1c340078017031a))) (q (q (w 0x6fc271404d812e 0xfd420183270d3a 0x49c22d8c5d000a 0x57c5698d55092a) (w 0x1f6007810115ca 0x1c3c004804d002e 0x176007805c809b 0x18dc14884fd0e81)) (q (w 0x172416d860502ae 0xc841f740858202 0x18dc0f9829104b2 0x324416d86051696) (w 0x1c4a04fc1010b92 0x11f4663853d012a 0x35740df85650d7a 0x1a8451486051872)))) (q (q (q (w 0x5c0c685c905b6 0x2862528097001e 0xce404283890e81 0x302042c101013e) (w 0x2cdc2ae830f00e6 0x25444080390a7a 0x16cc0b484d90712 0x178438c86db0e26)) (q (w 0x1c2c0d681010f1e 0x5c03c8085031a 0x13400784a50142 0x18201cc7150012) (w 0x24404b404d801e 0x178401d4061802e 0x25c412e403b802e 0x1c341fb80330f66))) (q (q (w 0x1c2c641816f009a 0xa8412180610076 0x3c00481170072 0x2f842018d268067) (w 0x1a5432083f517ee 0x8e4034867b0202 0x146450d845b1b5a 0xee00b8101024e)) (q (w 0x57c01bc037028d 0x2400b80330076 0x38c09440098072 0x57c03481a30522) (w 0x1c52019c00f05b6 0x312443140098012 0x1c1431a8a3a8073 0x17fc584403b801e))))) (q (q (q (q (w 0x3c084805f001a 0x18658586fe809b 0x42402f80c70c69 0x181c2e480611476) (w 0x17401580170bc2 0x2402185b107ee 0x1343784061801e 0x17400b85e10076)) (q (w 0x2403080430b62 0x2cc5848a5a8077 0x10c01d804d829e 0x24386805d0b62) (w 0x1c3c01987128077 0x10c01584dd0e16 0x16c4026800900ae 0xce004805d0086))) (q (q (w 0x4bc24f8963142d 0xfdc01585e10e8e 0x13c3ab40618112 0x16c41fb80610e82) (w 0x174019804d0056 0x5c2d8804300ae 0x35ec6c440338012 0xddc029827d0b32)) (q (w 0x5c2f0818d00ca 0x1c32021c00f0012 0x3202019c03b0066 0x14b4033403b8202) (w 0x13600780090616 0x1e8a027cb13002d 0x59c09c813f025a 0x2c843eb870f02fe)))) (q (q (q (w 0xac00b804f0dfe 0x13e00780330012 0x24015803b0e25 0x10c019804f05b6) (w 0x1e00386f08077 0xa5410287cb0dc1 0x1f5c0bf85ad0b86 0x13e00786f70e8e)) (q (w 0x1f5c0bf8ce30275 0x3dc378800f0346 0x5c003804f1a92 0xec02180090066) (w 0x5fc3fc8718800f 0x1c3c378800f0012 0xac389803b000e 0x6fc17b40078012))) (q (q (w 0x13403a403b8206 0x1784185852d029a 0x1c2c0078009002e 0x10c01980071686) (w 0x1e004802b0e26 0x72a004c00f038d 0x3c0e64017801e 0x10e00780ec8067)) (q (w 0x3ca026c00f03ad 0x3c0cf404f801e 0x15e007818080a7 0x1f5a02ec00f03f9) (w 0x3c46b4061801e 0x1ce007820e80cf 0x176a03ac00f044d 0x3c0024079801e)))))) (q (q (q (q (q (w 0x2160078ab4800b 0x98a044c00f01ad 0x3c54e4095801e 0x29e00782748143) (w 0x1502058c00f0505 0x3c14d40b3801e 0x2ee007829c8173 0x97205ec00f055d)) (q (w 0x3c18340bf801e 0x30e007812c8183 0xb22063c00f0625 0x3c51d40c9801e) (w 0x33e0078152819b 0x20206bc00f02fd 0x3c0324081801e 0x36e00781e680cb))) (q (q (w 0x74206fc00f0315 0x3c1fc40e3801e 0xc6007803081cb 0x33a007c00f00bd) (w 0x2a2c006405f8b5a 0x33e47b8a870f46 0x1bc2073c0650461 0x1f0438940e981b6)) (q (w 0x3ae385810d07ee 0x167415889fb002d 0xc5c575802f02da 0x3c086801f118e) (w 0xfdc03080a700e6 0x2200fc00705b6 0x3aa004c04f01be 0x1bc400f87171626)))) (q (q (q (w 0x8c0ac8b64803f 0xd241e98317096e 0x1cc0078451003e 0x1c3788061014e) (w 0x157c11f810e801f 0xb6c0f88d5518f2 0x7e003815f010a 0x8dc0168b1303e1)) (q (w 0xf4c41e81b3047e 0x3c042815f003e 0x1c3c3868715000e 0x13c06f8032801f) (w 0x1f9200fc0bd001a 0x181c31a870d00ca 0x1c3884023801e 0x231c199801e805b))) (q (q (w 0x44c1fd402f8bf2 0x1f92027c7c7017e 0x1c4a017c065005e 0x1c34015802f009e) (w 0x8e011802d001e 0x1c37e89830dfd 0xe8c04580c0805f 0xac01780b901ae)) (q (w 0x2140078023000e 0x8a027c0070046 0x13c3ab87551306 0x1c34003800f0056) (w 0x3a011cb21001f 0x8e0118717013a 0x1ff2027c5a91445 0x1c4c16d800f08ea))))) (q (q (q (q (w 0x3e38780230056 0x20c3d140238016 0x59c039c139027e 0x1bf4030800f01b6) (w 0x24141dc408b800e 0x59c0868c4f027a 0x2c1d140bd81b6 0x18449b80a68183)) (q (w 0x18403940df81c6 0x514050407382ce 0x7c05f800d00ea 0x30c04c40098012) (w 0x4fc55580cf0272 0x7e003806102ce 0x7a03ac0db00e5 0xa439d401f81ae))) (q (q (w 0xcd43584099800e 0x36c20d87130e1a 0x1bc40078167019e 0x5c02e80d88143) (w 0xf9c05585a90042 0xd043e1804302da 0x1c4c4b785b711fa 0x2f408686b10836)) (q (w 0x1bc4007848d02ce 0x1c5c00780a10132 0x20ac15282f2802f 0x1c32010c00f0eee) (w 0x256438940238046 0x10e15a80db01ca 0x2b43af896f07d9 0x292c43184090a7e)))) (q (q (q (w 0xbd40ac82fd099e 0xb0423680430486 0x251c01087770ace 0x3c16d84a51626) (w 0x181c2f08633000e 0x1bc401180170e1a 0x8620d8712802f 0x2e405083a301bd)) (q (w 0x1c3401580d7012a 0x8e003800f002e 0xbc0738c390e2d 0xac01186ff05b6) (w 0x5e00780170e1a 0x222011c717007e 0xcd424688fd0a86 0x16c385402f801e))) (q (q (w 0x32a415a8713005e 0x129416d841b0e2e 0x45c01182a1001e 0x331a00bc715002e) (w 0x6fc35e847d010e 0x251c2b385650d42 0x3c25282db0eee 0x377a00bc007002e)) (q (w 0xac38b80e70182 0x8e003800f0b62 0xb4007822f1561 0x5e38680170046) (w 0x8e322866500ad 0x20c2017c06b002d 0x8c2c8800119b2 0x304444f89f109c2))))))) (q (q (q (q (q (q (w 0x1ddc15c82c10ace 0x14fc4928c8f128e 0xbc58985c9002e 0xe5439f400185b6) (w 0x1d7c0458c59013e 0xbc58980170002 0xe2000c00705b6 0x32a417a82b905fa)) (q (w 0x1e842b3846d08f2 0x412189470eee 0x18cc00b800f05b6 0x181c2dc802f0bc2) (w 0x19400bc7150003 0xbc2e28016805f 0x24438b400f801e 0x3e00780170056))) (q (q (w 0x287c1828b1706e5 0x3c0158020802f 0x1c12000c0010e2a 0x2f42007c6f90006) (w 0x3a010c7530166 0x404b400f8002 0x2ec072804e805f 0xba01cc00701b6)) (q (w 0x80a01fc71500d6 0xbc38a404388ca 0x40c03887e2809f 0x2774674405788a6) (w 0x27a41e880570962 0x58426a8a1b13ca 0x9202dc06f00af 0x1bc406d806100ae)))) (q (q (q (w 0x1d4378402580b6 0x13c01f80250e1e 0x1cc3874025805a 0x172c4f088e080af) (w 0xb044438df50bda 0x6c29f8d070046 0x27144f387950ac6 0x9403e84d50a7e)) (q (w 0x6e027802d007e 0xf7a011c0010e31 0x4ec6a0801d094a 0x1840478079027e) (w 0x6c07487130de2 0x22012c023005e 0x1dc3d1800d00a6 0x11c2004c0db0106))) (q (q (w 0x8dc22380f700f6 0x350c42e8455026a 0xf4c06a80b11a0e 0x2431c853f12a2) (w 0x1294389870b0e22 0xbc00e87170036 0x8c03080db004a 0x1bc406d8057000e)) (q (w 0x2fdc20180268013 0xd400283f517c2 0x2b4c093845b0f6e 0x442006c10102be) (w 0x84c0b480cb05da 0x8cc36d808d07d2 0xe54006870f016e 0x6c1a480030e26))))) (q (q (q (q (w 0x960048023005e 0x19ec1e9856b19a5 0x116c16a84850d92 0x21b43cd87b70a32) (w 0x4080815f001a 0x1ad46638392801b 0x14242806d07ea 0x4044368d6f08b6)) (q (w 0x2fba002c0010a7e 0xe745c983cd198e 0x417782eb0b0e 0x172c20188e0804f) (w 0x240c2f682fb0b16 0x14fc0028027115a 0x3405b870b0e22 0x9401180030036))) (q (q (w 0x1c004802f0202 0x18409d40058e2a 0x18a451385748013 0x52c03c892f0102) (w 0x4fc03087a30292 0x1841eb803916e6 0x1943fc85ad0056 0x19400480050046)) (q (w 0x38c2e14009800a 0x19401185ad0012 0xea004c6f1000a 0x2dcc38b400d888e) (w 0x6e00280650046 0x8c2d683d70e15 0xab2012c00500ca 0x6c25283490bc2)))) (q (q (q (w 0x1c3401280050046 0x286c006896a804f 0x299c46181a702be 0x2b1c41f84d5063e) (w 0x57c00d80250202 0xac01687130012 0x1c3a004c027000a 0x19401180090ff2)) (q (w 0x5bc0194005800a 0x14fc26f89e7056a 0x229c0b686ee8013 0xfdc0538a2308a2) (w 0x3600380010692 0x1c00280af0109 0x145a180848037 0xe8c2de4025800e))) (q (q (w 0x1c01585ad0c5e 0x1f40684027800a 0x2d7c3c84033810a 0xe442f880f70582) (w 0x1b6c388881909be 0x392422889bd078e 0x1c00280611a86 0x1c5c009821d0de2)) (q (w 0xe6002870f003a 0x70401a8199146d 0x1b3c2b58bf91aaa 0xf3c29d869d0caa) (w 0x21741c88501073a 0x4c01c873f112a 0x16400e87170486 0x1c00080050e1e)))))) (q (q (q (q (q (w 0x2401640138046 0x35c31587170e26 0x1c5401585ad019a 0x8c00986f100c2) (w 0x64c01887168013 0x140038003010a 0x1fc01b809a8027 0x4e00080050026)) (q (w 0x366446380c50f2d 0x15438b85d30c56 0xbd40e0831905a6 0x57c12181a31186) (w 0x1400385ad010a 0xc638a802b0e26 0x12da01ac0130e29 0xb6401d8239043e))) (q (q (w 0x286c1218d7d05ea 0x214080815f158e 0xac3898007000a 0x8c0098031006a) (w 0x2a22009c70b0012 0x31c00e83730c66 0x1d1c38287530192 0x2425281190b72)) (q (w 0x24ec00840318002 0x311402a83610632 0x13e41d482430346 0x140648b910b72) (w 0x2438586f1000e 0x2534030800e8023 0x3e003862d003a 0x24fc0ce84510309)))) (q (q (q (w 0xb0415c8b5f190a 0xb41ee853f0722 0x2e441b98397091e 0x400280c9018e) (w 0x2400787170de2 0x3e38580310022 0x4382801f0edd 0x1bc402f87148023)) (q (w 0x26004800f0022 0x1c00280010065 0x46009870e801f 0x1c5a005c00b016d) (w 0x4003876f0086 0x13400b400b8016 0x171431887330152 0x1c005871708ca))) (q (q (w 0x86c00e80988017 0x1d1c01387450e86 0x2e00880010016 0x142528037005d) (w 0x4400580090e2a 0x18c4aa86da8027 0x3740ac80050096 0x8c31780490862)) (q (w 0x2408b8013016a 0xdc07040138022 0x4c3a380270e86 0x2400884a50016) (w 0x64a004c0050002 0x1c14059876f001a 0x2e000870f0012 0x400380d30ec1))))) (q (q (q (q (w 0x1c0456d874e801b 0x27438b80510023 0x8a005c7170016 0x2c01583a30f72) (w 0x1c00483490e2e 0x3c3b7400b800a 0x3e01a80010eba 0x43ae80250ed5)) (q (w 0x1d24359875a8027 0x5e0028007010a 0x4c00b80a30009 0x2c007802b0746) (w 0x1c00280090692 0x90c42e800c8017 0x3e002870f07a6 0x542f283c70149))) (q (q (w 0x1514023803d1952 0x8ec42e8587008a 0x241e982430082 0x1c3c005800f000a) (w 0x19c378400b8012 0xac1d180230b5a 0x1400483490016 0x6c387400b800e)) (q (w 0x82005c0090016 0x1c014400f8002 0x105410d800e8027 0x1daa007c7170026) (w 0x1ecc35682f913de 0x3438280b30ea6 0x16400840158002 0x3c006853f002a)))) (q (q (q (w 0x982008c0090016 0x2d7c6428093033a 0x129403084df0582 0x161c1c88d071272) (w 0x2f74121853f073a 0x3c3788001000a 0x2c0048011005a 0xc0148018801f)) (q (w 0x1d3a001c001000e 0x8c001876d0436 0x105400987168007 0x32141c840038006) (w 0x68c0ce8d070742 0x90c0e181c102e6 0x14000853f00d2 0xda000c003001a))) (q (w 0xc0008005094a 0x60058009001e 0x241a480270045 0x10016) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h32 h44 h52 h56 h58 h59 h64 h78 h79 h96 h106 h108 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1107 85),(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨Z180,(R Z1338 u122 122),(R Z2408 u15 15),Z3525⟩,⟨(R u27 Z522 27),(R (R Z1734 u33 33) u42 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3937⟩,⟨(R Z904 u17 17),(R u37 Z1913 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3259⟩,⟨Z336,(R (R Z1445 u91 91) u96 96),(R u79 Z2428 79),Z3666⟩,⟨(R (R Z586 u28 28) u140 140),Z1774,Z2675,Z4025⟩,⟨(R u27 Z944 27),(R u37 Z1970 37),(R u121 Z2940 121),(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1199 32),(R Z2299 u173 173),Z3321⟩,⟨Z405,(R u32 Z1515 32),Z2476,Z3811⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1811,(R u56 Z2765 56),Z4107⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2011,(R (R Z3101 u108 108) u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,(R u121 Z1280 121),(R u106 Z2361 106),Z3470⟩,⟨Z473,(R u27 Z1571 27),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3906⟩,⟨(R u32 Z797 32),(R Z1869 u108 108),(R u56 Z2812 56),Z4145⟩,⟨(R u21 Z1050 21),Z2046,Z3158,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),(R u106 Z2161 106),Z3231⟩,⟨Z184,(R u27 Z1358 27),Z2413,Z3632⟩,⟨Z542,Z1751,Z2623,(R (R Z3944 u14 14) u78 78)⟩,⟨Z922,(R u101 Z1935 101),(R u57 Z2923 57),Z922⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),(R Z2217 u108 108),Z3263⟩,⟨(R u79 Z346 79),(R Z1470 u157 157),Z2439,Z3742⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1787 u33 33),Z2682,Z4032⟩,⟨(R u27 Z956 27),(R Z1983 u167 167),(R u121 Z2944 121),(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R u101 Z2311 101),Z3327⟩,⟨(R u1 Z415 1),Z1544,(R Z2483 u108 108),Z3821⟩,⟨(R u79 Z756 79),Z1818,(R u56 Z2769 56),Z4124⟩,⟨Z1023,Z2020,(R u57 Z3106 57),Z1023⟩⟩,⟨⟨Z161,Z1305,(R u106 Z2372 106),Z3491⟩,⟨(R u106 Z489 106),(R u32 Z1608 32),Z2579,Z3911⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),Z2824,Z4152⟩,⟨(R u85 Z1066 85),Z2055,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),(R (R u106 Z2168 106) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z188,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3642⟩,⟨(R u79 Z551 79),(R u106 Z1755 106),Z2636,(R (R Z3953 u14 14) u78 78)⟩,⟨Z927,(R u101 Z1940 101),(R u57 Z2927 57),Z927⟩⟩,⟨⟨Z87,(R u85 Z1171 85),(R Z2221 u108 108),Z3302⟩,⟨Z383,(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩,⟨Z603,Z1797,Z2689,Z4041⟩,⟨Z972,(R u101 Z1988 101),(R u121 Z3028 121),Z972⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2329,Z3353⟩,⟨(R u65 Z440 65),(R (R Z1552 u78 78) u96 96),(R Z2487 u108 108),Z3825⟩,⟨(R u79 Z773 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2797,Z4131⟩,⟨Z1031,Z2026,(R u57 Z3118 57),Z1031⟩⟩,⟨⟨Z172,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3501⟩,⟨(R u106 Z501 106),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2589 u122 122),(R (R Z3918 u14 14) u78 78)⟩,⟨Z894,(R u101 Z1895 101),Z2851,Z4167⟩,⟨(R u21 Z1078 21),Z2064,Z3187,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1142 21),Z2185,Z3245⟩,⟨(R u79 Z331 79),Z1440,(R u79 Z2424 79),Z3651⟩,⟨Z566,Z1765,Z2643,(R (R Z3960 u14 14) u78 78)⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),(R u121 Z2936 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1193 32),(R u37 Z2281 37),(R (R Z3316 u96 96) u120 120)⟩,⟨Z401,(R u32 Z1504 32),Z2464,Z3755⟩,⟨(R Z614 u108 108),Z1801,(R Z2698 u120 120),Z4049⟩,⟨Z990,(R u101 Z1998 101),Z3052,Z990⟩⟩,⟨⟨Z150,(R u57 (R u27 Z1248 27) 57),(R (R Z2354 u14 14) u42 42),Z3417⟩,⟨(R u65 Z450 65),(R u32 (R u27 Z1558 27) 32),(R u121 Z2516 121),Z3895⟩,⟨Z777,(R Z1865 u108 108),(R (R Z2802 u117 117) u120 120),Z4138⟩,⟨Z1039,(R u56 Z2031 56),(R u121 Z3143 121),Z1039⟩⟩,⟨⟨Z176,Z1328,Z2394,Z3519⟩,⟨(R u27 Z515 27),Z1712,Z2594,Z3930⟩,⟨Z899,(R u37 Z1907 37),(R u56 Z2862 56),Z899⟩,⟨(R u21 Z1085 21),(R u121 (R u106 Z2096 106) 121),Z3200,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1108 85),(R u106 Z2148 106),(R Z3209 u122 122)⟩,⟨Z181,(R Z1339 u122 122),Z2409,Z3598⟩,⟨(R u27 Z528 27),(R (R Z1737 u33 33) u42 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3938⟩,⟨(R Z906 u17 17),(R u101 Z1932 101),(R (R u56 (R Z2882 u52 52) 56) u184 184),(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3260⟩,⟨(R u79 Z343 79),(R u21 Z1449 21),Z2429,Z3668⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1775,Z2676,Z4026⟩,⟨(R u27 Z945 27),(R u37 Z1971 37),(R u121 Z2941 121),(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u32 Z1200 32) 56),(R u101 Z2304 101),Z3322⟩,⟨Z406,Z1518,Z2477,Z3816⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1813 u97 97),(R u56 Z2766 56),Z4111⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2016,(R (R Z3102 u108 108) u122 122),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,(R (R Z1282 u81 81) u91 91),(R u106 Z2366 106),Z3473⟩,⟨(R (R Z481 u14 14) u42 42),(R u79 Z1595 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3908⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1870 u108 108),(R u56 Z2813 56),Z4146⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2048,Z3167,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z185,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2414,Z3635⟩,⟨(R u79 Z543 79),(R u106 Z1752 106),Z2626,(R (R Z3949 u14 14) u78 78)⟩,⟨Z923,(R u101 Z1936 101),(R u57 Z2924 57),Z923⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),(R Z2218 u108 108),Z3291⟩,⟨(R Z349 u69 69),(R u85 Z1475 85),Z2444,Z3745⟩,⟨Z594,(R Z1788 u33 33),Z2683,Z4033⟩,⟨(R Z959 u17 17),(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1230 u96 96) u120 120),(R u101 Z2316 101),Z3328⟩,⟨(R u1 Z417 1),(R (R Z1547 u78 78) u96 96),(R Z2484 u108 108),Z3822⟩,⟨(R u79 Z757 79),Z1825,Z2770,Z4125⟩,⟨Z1024,Z2022,(R u57 Z3111 57),Z1024⟩⟩,⟨⟨Z162,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2379 u78 78),Z3495⟩,⟨(R u106 Z495 106),(R u32 Z1609 32),Z2583,Z3915⟩,⟨Z821,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2832 u53 53),Z4153⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2058 u120 120),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1133 21),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3239⟩,⟨Z191,Z1434,(R u79 Z2418 79),Z3644⟩,⟨(R u79 Z556 79),(R u106 Z1756 106),Z2639,(R (R Z3954 u14 14) u78 78)⟩,⟨Z928,(R u101 Z1941 101),(R u57 Z2928 57),Z928⟩⟩,⟨⟨Z88,Z1182,Z2222,(R (R Z3312 u96 96) u120 120)⟩,⟨Z394,(R u85 Z1490 85),(R (R Z2459 u64 64) u176 176),Z3752⟩,⟨Z605,Z1798,Z2693,Z4043⟩,⟨Z981,(R u101 Z1995 101),(R u121 Z3036 121),Z981⟩⟩,⟨⟨Z139,(R u57 (R u27 Z1239 27) 57),Z2332,Z3357⟩,⟨(R u65 Z441 65),Z1553,Z2488,Z3854⟩,⟨(R u79 Z774 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2798,Z4132⟩,⟨Z1035,(R u56 Z2028 56),(R u121 Z3132 121),Z1035⟩⟩,⟨⟨Z173,Z1315,Z2387,Z3505⟩,⟨(R u106 Z505 106),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2591 u122 122),Z3922⟩,⟨Z896,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2852,Z896⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),Z3194,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1143 21),Z2188,Z3246⟩,⟨Z333,(R (R Z1441 u91 91) u96 96),Z2425,Z3661⟩,⟨Z567,Z1770,Z2644,Z4017⟩,⟨Z936,(R u37 Z1960 37),(R u121 Z2937 121),Z936⟩⟩,⟨⟨(R u1 Z102 1),(R u56 Z1195 56),(R u37 Z2284 37),Z3317⟩,⟨Z402,Z1507,Z2469,Z3756⟩,⟨(R Z615 u108 108),Z1808,(R Z2699 u120 120),Z4104⟩,⟨Z992,(R u101 Z1999 101),Z3096,Z992⟩⟩,⟨⟨Z151,(R u57 (R u27 Z1251 27) 57),(R (R Z2355 u14 14) u42 42),Z3418⟩,⟨Z455,(R u32 (R u27 Z1560 27) 32),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3896 u14 14) u78 78)⟩,⟨(R u32 Z794 32),(R Z1866 u108 108),(R (R Z2803 u117 117) u120 120),Z4139⟩,⟨Z1040,Z2033,(R u121 Z3144 121),Z1040⟩⟩,⟨⟨Z177,Z1331,Z2399,Z3521⟩,⟨Z516,Z1724,Z2610,Z3931⟩,⟨Z900,(R u37 Z1908 37),(R u56 Z2863 56),Z900⟩,⟨(R u85 Z1104 85),(R u121 (R u106 Z2100 106) 121),Z3204,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1109 85),(R u106 Z2150 106),(R Z3210 u122 122)⟩,⟨Z182,(R Z1340 u122 122),Z2411,Z3602⟩,⟨(R u27 Z532 27),(R u106 Z1749 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3939⟩,⟨(R Z908 u17 17),(R u101 Z1933 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1159 85),Z2207,Z3261⟩,⟨(R u79 Z344 79),(R u21 Z1452 21),Z2435,Z3670⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1782,Z2677,Z4027⟩,⟨Z946,(R u37 Z1972 37),(R u121 Z2942 121),Z946⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1201 56),(R u101 Z2307 101),Z3323⟩,⟨(R u1 Z408 1),(R Z1525 u14 14),Z2481,Z3817⟩,⟨(R u79 Z656 79),(R Z1814 u97 97),(R u56 Z2767 56),Z4112⟩,⟨Z1017,(R u56 Z2017 56),(R (R Z3104 u108 108) u122 122),Z1017⟩⟩,⟨⟨Z159,Z1288,(R u106 Z2367 106),Z3488⟩,⟨(R (R Z484 u14 14) u42 42),(R u79 Z1599 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3909⟩,⟨(R u79 Z808 79),(R u37 Z1873 37),(R u56 Z2814 56),Z4147⟩,⟨(R u85 Z1060 85),Z2050,Z3178,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1129,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z186,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3639⟩,⟨(R u79 Z545 79),(R u106 Z1753 106),Z2630,(R (R Z3951 u14 14) u78 78)⟩,⟨Z924,(R u101 Z1937 101),(R u57 Z2925 57),Z924⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),(R Z2219 u108 108),Z3293⟩,⟨Z353,(R u85 Z1481 85),Z2450,Z3746⟩,⟨Z596,(R Z1791 u33 33),Z2687,Z4038⟩,⟨Z968,(R u101 Z1986 101),(R u121 Z3026 121),Z968⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1233 u96 96) u120 120),(R u101 Z2317 101),Z3351⟩,⟨(R u65 Z434 65),(R (R Z1549 u78 78) u96 96),Z2485,Z3823⟩,⟨(R u79 Z771 79),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2778 u53 53),Z4126⟩,⟨Z1029,(R u56 Z2023 56),(R u57 Z3112 57),Z1029⟩⟩,⟨⟨Z163,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3496⟩,⟨Z499,(R u32 Z1614 32),Z2586,Z3916⟩,⟨(R (R Z829 u78 78) u96 96),(R u101 Z1889 101),Z2849,Z4165⟩,⟨Z1076,(R Z2060 u120 120),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1140 21),Z2170,Z3240⟩,⟨Z292,Z1435,Z2420,Z3645⟩,⟨(R Z562 u91 91),(R u106 Z1758 106),Z2641,(R (R Z3958 u14 14) u78 78)⟩,⟨Z929,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z929⟩⟩,⟨⟨(R u1 Z90 1),(R u56 Z1189 56),Z2276,(R (R Z3314 u96 96) u120 120)⟩,⟨Z399,Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨Z612,Z1799,(R Z2695 u120 120),Z4047⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1996 101),(R u121 Z3037 121),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨Z141,(R u57 Z1242 57),Z2343,Z3359⟩,⟨(R u65 Z446 65),(R u32 (R u27 Z1554 27) 32),(R u57 Z2490 57),Z3866⟩,⟨(R u79 Z775 79),Z1848,Z2799,Z4133⟩,⟨Z1036,Z2029,(R u121 Z3137 121),Z1036⟩⟩,⟨⟨Z174,Z1317,Z2388,Z3506⟩,⟨(R Z506 u78 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2592 u122 122),Z3923⟩,⟨Z897,Z1905,(R (R Z2855 u117 117) u120 120),Z897⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),Z3198,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u79 Z334 79),(R (R Z1442 u91 91) u96 96),(R u79 Z2426 79),Z3663⟩,⟨Z570,Z1771,Z2645,Z4022⟩,⟨(R u27 Z941 27),(R u37 Z1961 37),(R u121 Z2938 121),(R u27 Z941 27)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1196 32),(R u37 Z2290 37),Z3318⟩,⟨Z403,(R u32 Z1511 32),Z2471,Z3757⟩,⟨(R Z616 u108 108),Z1809,Z2753,Z4105⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R (R Z3099 u108 108) u122 122),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,(R u121 Z1268 121),(R u106 Z2356 106),Z3443⟩,⟨Z459,(R u32 Z1562 32),Z2541,Z3900⟩,⟨Z795,Z1867,Z2806,Z4140⟩,⟨Z1041,Z2042,(R u121 Z3150 121),Z1041⟩⟩,⟨⟨Z178,(R Z1336 u122 122),(R Z2404 u15 15),Z3522⟩,⟨(R u27 Z520 27),Z1725,Z2613,Z3932⟩,⟨Z901,(R u37 Z1910 37),(R u56 Z2875 56),Z901⟩,⟨(R u85 Z1105 85),(R u121 Z2102 121),(R Z3205 u122 122),(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),(R u106 Z2152 106),Z3211⟩,⟨Z183,(R u27 Z1352 27),(R u79 Z2412 79),Z3613⟩,⟨(R u79 Z539 79),Z1750,Z2621,(R (R Z3943 u14 14) u78 78)⟩,⟨Z920,(R u101 Z1934 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z920⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),Z2214,Z3262⟩,⟨Z345,(R u21 Z1456 21),Z2437,Z3690⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1785,Z2681,Z4031⟩,⟨(R u27 Z954 27),(R u37 Z1974 37),(R u121 Z2943 121),(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z118 65),(R u56 (R u32 Z1202 32) 56),(R u101 Z2310 101),Z3325⟩,⟨(R u1 Z411 1),Z1533,(R Z2482 u108 108),Z3820⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1817 u97 97),(R u56 Z2768 56),Z4113⟩,⟨Z1020,(R u56 Z2019 56),Z3105,Z1020⟩⟩,⟨⟨Z160,Z1296,Z2369,Z3489⟩,⟨Z488,(R (R Z1601 u91 91) u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3910⟩,⟨(R u79 Z810 79),(R u37 Z1875 37),(R u56 Z2815 56),Z4151⟩,⟨(R u85 Z1062 85),Z2052,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z187,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2416,Z3641⟩,⟨Z547,Z1754,Z2632,(R (R Z3952 u14 14) u78 78)⟩,⟨Z925,(R u101 Z1939 101),(R u57 Z2926 57),Z925⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R Z2220 u108 108),Z3296⟩,⟨Z371,(R u85 Z1484 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3747⟩,⟨Z599,Z1796,Z2688,Z4040⟩,⟨Z969,(R u101 Z1987 101),(R u121 Z3027 121),Z969⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1234 u96 96) u120 120),Z2325,Z3352⟩,⟨(R u65 Z437 65),(R (R Z1550 u78 78) u96 96),(R Z2486 u108 108),Z3824⟩,⟨(R u79 Z772 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2796,Z4130⟩,⟨Z1030,(R u56 Z2025 56),(R u57 Z3117 57),Z1030⟩⟩,⟨⟨Z164,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3500⟩,⟨(R u106 Z500 106),(R u32 Z1620 32),(R Z2588 u122 122),Z3917⟩,⟨Z883,(R u101 Z1891 101),Z2850,Z4166⟩,⟨(R u21 Z1077 21),(R Z2061 u120 120),Z3186,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1141 21),Z2181,Z3242⟩,⟨(R (R Z298 u69 69) u78 78),Z1436,(R u79 Z2421 79),Z3649⟩,⟨Z565,(R Z1761 u97 97),Z2642,(R (R Z3959 u14 14) u78 78)⟩,⟨(R Z930 u81 81),Z1958,(R u121 Z2935 121),(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u56 (R u32 Z1191 32) 56),(R u37 Z2278 37),(R (R Z3315 u96 96) u120 120)⟩,⟨Z400,(R u32 Z1501 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨(R Z613 u108 108),Z1800,(R Z2696 u120 120),Z4048⟩,⟨Z989,(R u101 Z1997 101),(R u121 Z3039 121),Z989⟩⟩,⟨⟨Z149,(R u57 Z1245 57),(R (R Z2351 u14 14) u42 42),Z3412⟩,⟨(R u65 Z449 65),(R u32 Z1557 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3868⟩,⟨(R u79 Z776 79),Z1860,(R (R Z2800 u117 117) u120 120),Z4134⟩,⟨Z1038,(R u56 Z2030 56),(R u121 Z3138 121),Z1038⟩⟩,⟨⟨Z175,Z1326,Z2390,Z3517⟩,⟨Z512,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2593 u122 122),Z3928⟩,⟨Z898,(R u37 Z1906 37),(R (R Z2856 u117 117) u120 120),Z898⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2093 106) 121),Z3199,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u79 Z335 79),(R (R Z1443 u91 91) u96 96),(R u79 Z2427 79),Z3665⟩,⟨Z576,Z1773,Z2646,Z4024⟩,⟨Z943,(R u37 Z1969 37),(R u121 Z2939 121),Z943⟩⟩,⟨⟨(R u1 Z104 1),(R u56 (R u32 Z1197 32) 56),(R u37 Z2291 37),Z3319⟩,⟨Z404,(R u32 Z1513 32),Z2475,Z3774⟩,⟨(R Z617 u108 108),Z1810,(R u56 Z2764 56),Z4106⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2009,(R Z3100 u122 122),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z156,(R u121 Z1271 121),Z2358,Z3447⟩,⟨Z462,(R u27 Z1566 27),Z2560,Z3901⟩,⟨(R u32 Z796 32),(R Z1868 u108 108),(R u56 Z2811 56),Z4141⟩,⟨(R u21 Z1044 21),Z2044,(R Z3155 u117 117),(R u21 Z1044 21)⟩⟩,⟨⟨Z179,(R Z1337 u122 122),(R Z2406 u15 15),Z3524⟩,⟨Z521,Z1728,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3933⟩,⟨Z903,(R u37 Z1911 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z903⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),(R Z3206 u122 122),(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
