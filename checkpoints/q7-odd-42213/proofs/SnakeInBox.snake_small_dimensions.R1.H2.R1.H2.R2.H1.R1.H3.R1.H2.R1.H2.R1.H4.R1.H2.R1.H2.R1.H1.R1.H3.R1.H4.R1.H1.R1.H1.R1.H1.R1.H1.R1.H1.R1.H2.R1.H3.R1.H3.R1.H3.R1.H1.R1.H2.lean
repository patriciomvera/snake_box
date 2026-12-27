import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416572945) (lf 14698602707) (lf 68727664902204)) (node (lf 112161729912964) (lf 8254890043) (lf 53332555767885) (lf 3195163)) (node (lf 155037179789339) (lf 46734143692805) (lf 1062977070778040516) (lf 3342673)) (node (lf 468400752277372964) (lf 647245) (lf 16980484269) (lf 139649252048936))) (node (node (lf 2508919334607006007301) (lf 3959840787) (lf 990910679573217476) (lf 17114816735)) (node (lf 3422724115) (lf 68723839311925) (lf 53332690001999) (lf 3162411)) (node (lf 123158188531856) (lf 954875284611965060) (lf 127008828350631) (lf 3228003)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 140203773452463) (lf 139650862661696))) (node (node (lf 4765048839) (lf 103915996995749) (lf 999917878962176150) (lf 2040001)) (node (lf 5704425491) (lf 69823350956079) (lf 17114587351) (lf 3178813)) (node (lf 125906229469349) (lf 113812943986823) (lf 57731139051561) (lf 3252619)) (node (lf 3984766962290204639244) (lf 4058707078566841466894) (lf 679987) (lf 125358687682646))) (node (node (lf 1140924421) (lf 101167016493206) (lf 6241869907) (lf 3293449)) (node (lf 14429642899) (lf 2089151) (lf 15504023779) (lf 3342661)) (node (lf 11745435815) (lf 44535120437257) (lf 136904835899593) (lf 1638472)) (node (lf 7449468967) (lf 114912858284177) (lf 8523833435) (lf 138555109113976)))) (node (node (node (lf 1106053) (lf 11879702697) (lf 1744981) (lf 16980599005)) (node (lf 13892968591) (lf 12819341499) (lf 12839366271999406669900) (lf 3178789)) (node (lf 999887088542466190) (lf 11953868503918762827780) (lf 1062977070777794724) (lf 3195229)) (node (lf 97318121824421) (lf 1695949) (lf 1957999) (lf 125356405981236))) (node (node (lf 11074117765) (lf 12148170899) (lf 990910679573102740) (lf 2089213)) (node (lf 5570224147) (lf 11658900736126696767532) (lf 69825364418639) (lf 3309867)) (node (lf 29139809902597) (lf 47834058006599) (lf 1044962122311188646) (lf 3211625)) (node (lf 163831125229612) (lf 13758931085) (lf 1958097) (lf 125357748158536))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 123709622509781) (lf 3162371)) (node (lf 5704687637) (lf 1432213955031851054) (lf 53332690051153) (lf 3309885)) (node (lf 810742502202318980) (lf 127008023109831) (lf 136904835916005) (lf 1179664)) (node (lf 12684992677) (lf 13893165199) (lf 2056371) (lf 139652339056726))) (node (node (lf 4899086345) (lf 12416622761) (lf 6376087579) (lf 3178773)) (node (lf 1761431) (lf 35738356162593) (lf 59930162520133) (lf 3342663)) (node (lf 127004935774343) (lf 468418346611163144) (lf 16712016041) (lf 1867876)) (node (lf 12819243183) (lf 14027399313) (lf 16980599003) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 11879686313) (lf 50583239802900) (lf 69827243663423)) (node (lf 2951695233922430500872) (lf 12550824091) (lf 139103053766869) (lf 3309861)) (node (lf 4362346513) (lf 125907840344261) (lf 61029808365607) (lf 3342685)) (node (lf 128105521160359) (lf 1679437) (lf 1648378493358686254) (lf 109964048269376))) (node (node (lf 13221798021) (lf 29140480991253) (lf 52232641372183) (lf 2089185)) (node (lf 12013707411) (lf 106115557138605) (lf 15101321435) (lf 3260721)) (node (lf 55528894275589) (lf 56629748359175) (lf 66527500755045) (lf 3309933)) (node (lf 12483674284) (lf 6376005711) (lf 1941681) (lf 117661971955796))) (node (node (lf 13355901063) (lf 12416606375) (lf 136903762043081) (lf 3252619)) (node (lf 117110136283269) (lf 1581247) (lf 53332622934048) (lf 3309887)) (node (lf 1026919682631049348) (lf 1035941177416278150) (lf 15638257865) (lf 123154966773776)) (node (lf 15906349229) (lf 53331750412361) (lf 137454121795762) (lf 138553498501216))) (node (node (lf 110512261111943) (lf 16711622825) (lf 14832853147) (lf 3293461)) (node (lf 2214780937) (lf 35738289143840) (lf 57731139018789) (lf 3260747)) (node (lf 1035923583082487942) (lf 119311039013063) (lf 68726792429645) (lf 2080894)) (node (lf 16040583343) (lf 6107603027) (lf 16846119099) (lf 16040583343)))) (node (node (node (lf 4630618117) (lf 12953460881) (lf 119311307530389) (lf 69827176546366)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 1135030266232520908) (lf 3227943)) (node (lf 1297089473536073744) (lf 125907571875973) (lf 495453140528414758) (lf 3318163)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 16040911023) (lf 125357211287616))) (node (node (lf 4764803079) (lf 29140413874196) (lf 51682885550102) (lf 2072801)) (node (lf 14161240211) (lf 1135012671898730668) (lf 140202699612375) (lf 3195187)) (node (lf 99517413531813) (lf 12027736546106405347334) (lf 66527500754985) (lf 3244399)) (node (lf 7315267629) (lf 5302181903) (lf 1007699) (lf 136353669906516))) (node (node (lf 1140924423) (lf 12013854871) (lf 1117015867454570708) (lf 3326211)) (node (lf 5838659603) (lf 17114325179) (lf 8302034753247350751392) (lf 3195205)) (node (lf 56627600613383) (lf 57729259987013) (lf 128108608430249) (lf 139647641436176)) (node (lf 4228259887) (lf 53331750363153) (lf 2056315) (lf 139653278580836))) (node (node (lf 900812293645844612) (lf 1116998273120764072) (lf 1810525) (lf 3277079)) (node (lf 2147663880) (lf 1613893) (lf 468429893160960036) (lf 3211601)) (node (lf 26940786663433) (lf 8560226109437932765320) (lf 1639378441399271468) (lf 117659019165736)) (node (lf 26941189333009) (lf 12470404365078758055954) (lf 68727732019261) (lf 26941189333009))))) (node (node (node (node (lf 155653) (lf 11215841098488869093392) (lf 14430134419) (lf 68727664771132)) (node (lf 9731956871) (lf 4228341811) (lf 68725987057749) (lf 3326235)) (node (lf 14698373275) (lf 55530236715013) (lf 1062977070778040484) (lf 3162451)) (node (lf 468396903785332744) (lf 745549) (lf 139104127590605) (lf 105565196386356))) (node (node (lf 10000343173) (lf 1378133375302656018) (lf 990910679573217428) (lf 17114816703)) (node (lf 5570207763) (lf 68723839311917) (lf 69825498701911) (lf 3195179)) (node (lf 1351717) (lf 1026932878649892996) (lf 131407143297191) (lf 3309923)) (node (lf 385069) (lf 14832771277) (lf 131407143362735) (lf 116561655005256))) (node (node (lf 9597689991) (lf 103916265447589) (lf 972895731106496662) (lf 16711950529)) (node (lf 46732801122323) (lf 1432179870104240174) (lf 17114587343) (lf 3195197)) (node (lf 125905424130181) (lf 127008023060679) (lf 66527500509225) (lf 3187075)) (node (lf 11879686309) (lf 14027448519) (lf 67076786634802) (lf 126458199326806))) (node (node (lf 2751537157) (lf 104465954029718) (lf 8255152219) (lf 3326217)) (node (lf 14429642899) (lf 1581121) (lf 15436906723) (lf 3211591)) (node (lf 127005338443943) (lf 57729796874249) (lf 136904835899561) (lf 1736788)) (node (lf 7449600047) (lf 14027432137) (lf 8523833403) (lf 139654620758136)))) (node (node (node (lf 1204357) (lf 106114751783057) (lf 51132995624981) (lf 1139548160517701820)) (node (lf 44533509398541) (lf 16845873339) (lf 12839492374438441861196) (lf 3195173)) (node (lf 999903581619536014) (lf 11953940561512800755716) (lf 1892455) (lf 3244381)) (node (lf 101716168335525) (lf 1794253) (lf 69826438291535) (lf 126455917625396))) (node (node (lf 13221601413) (lf 1532083) (lf 1761367) (lf 17114833121)) (node (lf 3025491222364862709779) (lf 11658900734477227950124) (lf 12913153249393756520526) (lf 3326251)) (node (lf 55528894308389) (lf 56630151028807) (lf 1071984270166769830) (lf 3178861)) (node (lf 1433773) (lf 8707854109071898083468) (lf 1958065) (lf 126457259802696))) (node (node (lf 11208351879) (lf 828761849185206420) (lf 119311441764553) (lf 3187075)) (node (lf 46732801122309) (lf 1432213954964701230) (lf 53332690051105) (lf 3326269)) (node (lf 1026919682631073957) (lf 118211393151111) (lf 128108608659657) (lf 105562780467216)) (node (lf 11611185293) (lf 16040714383) (lf 1859795) (lf 125359358771296))) (node (node (lf 4899282953) (lf 16711622837) (lf 4501428942933745877018) (lf 3195157)) (node (lf 14429642887) (lf 35738221944865) (lf 59930162520101) (lf 3162443)) (node (lf 11745419399) (lf 468418346611146760) (lf 15638012073) (lf 1884262)) (node (lf 12819226791) (lf 15101206673) (lf 16980598971) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 106114751766673) (lf 46734747664404) (lf 69827243532351)) (node (lf 7674566190327676371080) (lf 16845856923) (lf 123709890928845) (lf 3326245)) (node (lf 6509830161) (lf 112713432342661) (lf 56631493189671) (lf 3162463)) (node (lf 101716705222821) (lf 5436448837) (lf 1648386740299874350) (lf 116561118134336))) (node (node (lf 1105927) (lf 33538661720085) (lf 51682885648454) (lf 2089153)) (node (lf 14161191059) (lf 139101174472885) (lf 15101321431) (lf 3309873)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 57731273498697) (lf 3342701)) (node (lf 1417261) (lf 7449747535) (lf 1712305) (lf 123159530176596))) (node (node (lf 13356032135) (lf 12819308711) (lf 123709622493385) (lf 3260675)) (node (lf 98966046916740) (lf 17114341567) (lf 53332622835744) (lf 3326271)) (node (lf 1368103) (lf 1035945575865442438) (lf 15638257833) (lf 125353990062096)) (node (lf 8707709976289488437388) (lf 53331750412305) (lf 2039929) (lf 139653010145376))) (node (node (lf 110512261111941) (lf 106115288703145) (lf 16846151899) (lf 3326229)) (node (lf 2214764553) (lf 35738289045536) (lf 59930162274341) (lf 3293515)) (node (lf 1384489) (lf 119310502125705) (lf 68726792429613) (lf 98967321215016)) (node (lf 8781505959783715618958) (lf 5704933395) (lf 1144052860663316666) (lf 8781505959783715618958)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 121510599237781) (lf 69827176415294)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 1826911) (lf 3260711)) (node (lf 12953329809) (lf 125908377247941) (lf 468430992672604198) (lf 3342687)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 17114718415) (lf 126456722931776))) (node (node (lf 1543626759) (lf 32988905898004) (lf 119311441748167) (lf 2072769)) (node (lf 7748434236364146507923) (lf 1135012671898681516) (lf 14967070935) (lf 3227955)) (node (lf 95119098552453) (lf 12027736550504854511622) (lf 57731273269289) (lf 3285391)) (node (lf 4094009381) (lf 7449862223) (lf 1007667) (lf 138552693194836))) (node (node (lf 2751537159) (lf 12819161239) (lf 1117015867454570696) (lf 3350935)) (node (lf 5838659591) (lf 17114325179) (lf 1859683) (lf 3227973)) (node (lf 1324083581899038726) (lf 40136939708425) (lf 16712016101) (lf 1376296)) (node (lf 7449485359) (lf 12396576851988690042896) (lf 8523849851) (lf 136354877866086))) (node (node (lf 1207006484530044932) (lf 1531963) (lf 53332555817045) (lf 3293463)) (node (lf 2147647496) (lf 46734412161093) (lf 486445941139210276) (lf 3244369)) (node (lf 26940786647049) (lf 8560262138234951729288) (lf 16980484325) (lf 123156577386536)) (node (lf 35737416605737) (lf 14430150867) (lf 68727731888189) (lf 35737416605737))))) (node (node (node (node (lf 155655) (lf 11215908654132681342992) (lf 14698569875) (lf 563017030879117372)) (node (lf 11745239183) (lf 3959840795) (lf 68725987057741) (lf 3211553)) (node (lf 119859250946194) (lf 55531042086981) (lf 1044961022799544484) (lf 3277139)) (node (lf 468400752277372936) (lf 745551) (lf 139104127590573) (lf 109963242962996))) (node (node (lf 11074084997) (lf 1482931) (lf 972894631594852500) (lf 17114718399)) (node (lf 1812127763) (lf 68723570810925) (lf 69825498701903) (lf 3244331)) (node (lf 29140078370853) (lf 1026937276964839556) (lf 1071984270166999238) (lf 3342691)) (node (lf 483373) (lf 14832738501) (lf 1144045712428351662) (lf 117661166649416))) (node (node (lf 10134560903) (lf 101716973625493) (lf 999917878962077846) (lf 1843393)) (node (lf 3556941829) (lf 11732696719620923932718) (lf 9371954918371161194702) (lf 3244349)) (node (lf 125906229502117) (lf 118210990497927) (lf 13282128667113555558440) (lf 3219847)) (node (lf 12685025453) (lf 14966972615) (lf 2056419) (lf 136353804124246))) (node (node (lf 4899020805) (lf 104465551376534) (lf 6376087635) (lf 3178765)) (node (lf 1237127) (lf 35738356260913) (lf 1876069) (lf 3227975)) (node (lf 11342766215) (lf 468418346611163204) (lf 128108474212521) (lf 1753174)) (node (lf 4058562945784431820814) (lf 15101206729) (lf 13946306041455445753914) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 106114751766697) (lf 51132995510293) (lf 2089087)) (node (lf 44533509529617) (lf 12819325083) (lf 12839492372788973043788) (lf 3227941)) (node (lf 999903581216882830) (lf 11953940565911115702276) (lf 61029942616135) (lf 3277149)) (node (lf 92919941079177) (lf 1794255) (lf 69826438291503) (lf 138550545711156))) (node (node (lf 11074183301) (lf 1466515) (lf 52232641470535) (lf 17114833089)) (node (lf 10134659219) (lf 106115557187765) (lf 12913288357932669026382) (lf 3178801)) (node (lf 55528088969221) (lf 56630687899719) (lf 1071983720075411622) (lf 3195245)) (node (lf 1532077) (lf 1695823) (lf 1941737) (lf 138551887888456))) (node (node (lf 13355835527) (lf 846776247694688404) (lf 136903762043093) (lf 3195139)) (node (lf 10182981059645083369476) (lf 12953575611) (lf 53332689952801) (lf 3211583)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 128108608659625) (lf 116557896908816)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 1859763) (lf 126458870415456))) (node (node (lf 79791760605864921497911300) (lf 12953526441) (lf 14967087323) (lf 3227925)) (node (lf 2214780949) (lf 292768064666468384) (lf 55531981545509) (lf 3195211)) (node (lf 15503581351) (lf 119310502125765) (lf 136904835670185) (lf 2031736)) (node (lf 11745419407) (lf 1728595) (lf 17114816731) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 12953460905) (lf 50583239688212) (lf 69826438225983)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 139103322218709) (lf 3162407)) (node (lf 6510092321) (lf 125908377215173) (lf 61029808136231) (lf 3211615)) (node (lf 101716168319113) (lf 6241787981) (lf 17114718439) (lf 117660629778496))) (node (node (lf 1543577607) (lf 32988906012708) (lf 51682885648406) (lf 17114603713)) (node (lf 12013723795) (lf 139100905971885) (lf 15101321423) (lf 3326257)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 57731273498665) (lf 3162479)) (node (lf 3288703013) (lf 6375989319) (lf 1071986469257216176) (lf 125358553464916))) (node (node (lf 7305658333200028598407) (lf 12416508055) (lf 136903762026697) (lf 3293443)) (node (lf 116558232961156) (lf 12953575599) (lf 53332488618016) (lf 3350935)) (node (lf 25841275035655) (lf 1646665) (lf 136904835915977) (lf 126453501706256)) (node (lf 1433647) (lf 53331750395977) (lf 16711884985) (lf 126459138850916))) (node (node (lf 110512261177481) (lf 136902151184565) (lf 14698569883) (lf 3162391)) (node (lf 2147663892) (lf 35738154827808) (lf 486445941139456068) (lf 3342667)) (node (lf 26940786663461) (lf 8560262142083443769540) (lf 1639378441399468108) (lf 105564391079976)) (node (lf 1450033) (lf 6107619411) (lf 2072701) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 3959857203) (lf 119311307415701) (lf 69826371108926)) (node (lf 1204243) (lf 68723570860085) (lf 53332690034775) (lf 3309863)) (node (lf 15100813457) (lf 125907840311429) (lf 495453140528185382) (lf 3162467)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 17114718383) (lf 136352327729216))) (node (node (lf 2617434119) (lf 103916265447603) (lf 119311441649815) (lf 16980385985)) (node (lf 1220629) (lf 1564735) (lf 17114587355) (lf 3277107)) (node (lf 125905692598437) (lf 118211393167559) (lf 66527500738633) (lf 3309935)) (node (lf 7315234853) (lf 6375989263) (lf 811091) (lf 139652204838996))) (node (node (lf 4899020807) (lf 104465954128038) (lf 1117015867454554312) (lf 3178761)) (node (lf 1252047976952643590) (lf 1564847) (lf 6913040483) (lf 3260741)) (node (lf 1324114368224616454) (lf 57729796874311) (lf 15638241481) (lf 1474612)) (node (lf 4228243495) (lf 12396644407632502292496) (lf 8389615707) (lf 138553901154406))) (node (node (lf 112711552868493) (lf 4228358203) (lf 68725987057755) (lf 3326231)) (node (lf 155035032051730) (lf 55530505183301) (lf 130307497681061) (lf 3260753)) (node (lf 57727649128485) (lf 8560262142083443769480) (lf 15906676941) (lf 125355600674856)) (node (lf 26941055115281) (lf 14698586323) (lf 68726792364093) (lf 26941055115281))))) (node (node (node (node (lf 141838207991812) (lf 106114751783081) (lf 981902380739747986) (lf 68726725247036)) (node (lf 13892722831) (lf 4501284810151336230938) (lf 68725718556749) (lf 3326241)) (node (lf 10805764239) (lf 55531042021381) (lf 1062975421309026468) (lf 3178845)) (node (lf 468400752277356552) (lf 181425459019852) (lf 1135037413527748780) (lf 123157382692916))) (node (node (lf 13221568645) (lf 12550840499) (lf 990909030104334484) (lf 1148555359906676926)) (node (lf 3422740499) (lf 11658630518499585720364) (lf 69825364451415) (lf 3260715)) (node (lf 55528357437477) (lf 1630279) (lf 1071984270166999206) (lf 3178857)) (node (lf 483375) (lf 15906480325) (lf 1958125) (lf 123158724870216))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 999917328870719638) (lf 1144052860462039232)) (node (lf 5704425477) (lf 1432213955031851066) (lf 1843297) (lf 3277117)) (node (lf 125906229436549) (lf 127007083520135) (lf 15638257893) (lf 3342715)) (node (lf 11879686285) (lf 16040714439) (lf 2056403) (lf 138552827412566))) (node (node (lf 2751602697) (lf 12953526453) (lf 8255168603) (lf 3260685)) (node (lf 14429642887) (lf 35738356260897) (lf 57731139264581) (lf 3293511)) (node (lf 15503532199) (lf 468414498119122952) (lf 16712016073) (lf 1835104)) (node (lf 11879702695) (lf 123709085524113) (lf 17114833147) (lf 11879702695)))) (node (node (node (lf 9798992004) (lf 97318390276241) (lf 50583239802948) (lf 69827243663455)) (node (lf 2951623176328392572936) (lf 16845889723) (lf 123709890978005) (lf 3260709)) (node (lf 1318945) (lf 117111747322053) (lf 61029808365639) (lf 3293533)) (node (lf 128104984289447) (lf 14631420108) (lf 61029808201775) (lf 139650057355316))) (node (node (lf 13221666949) (lf 1482805) (lf 47834326425623) (lf 2089209)) (node (lf 10403094675) (lf 139100906021045) (lf 12913288357382577635406) (lf 3211569)) (node (lf 55528894341157) (lf 47833655336967) (lf 1908841) (lf 3244397)) (node (lf 1532079) (lf 5436465223) (lf 1941713) (lf 139651399532616))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 123709622509769) (lf 3227907)) (node (lf 117110136283283) (lf 12953575599) (lf 53332622934096) (lf 3277119)) (node (lf 1026919682362613892) (lf 963883583378350214) (lf 16712016103) (lf 117657408552976)) (node (lf 12684992653) (lf 1712209) (lf 1728691) (lf 136354475212896))) (node (node (lf 110510650499207) (lf 16711688377) (lf 16846135515) (lf 3277077)) (node (lf 1543675913) (lf 35738289143856) (lf 59930430971973) (lf 3244363)) (node (lf 15503515783) (lf 110514274869385) (lf 1941613) (lf 2064508)) (node (lf 16040452263) (lf 5839167571) (lf 17114816699) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 11879653521) (lf 121510599237843) (lf 69827176546398)) (node (lf 7674638256168252850316) (lf 1548349) (lf 139103053717709) (lf 3211559)) (node (lf 53330676293649) (lf 117111478853765) (lf 495453140528414790) (lf 3293535)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 16040911055) (lf 123158187999296))) (node (node (lf 2617319431) (lf 32988906012692) (lf 47834259308566) (lf 2072825)) (node (lf 14161207443) (lf 1135012671898730676) (lf 17114603743) (lf 3162419)) (node (lf 10773348927599370608644) (lf 12027664488512367419398) (lf 66527500755017) (lf 3211631)) (node (lf 4094042157) (lf 7449731143) (lf 1007715) (lf 126458065109076))) (node (node (lf 1122313) (lf 12819259559) (lf 1008925627905638600) (lf 3318163)) (node (lf 1237015) (lf 1564859) (lf 15101304993) (lf 3178821)) (node (lf 56628003282983) (lf 44535120453701) (lf 136904835915945) (lf 138548129792016)) (node (lf 3288719399) (lf 53331750395921) (lf 136904768684216) (lf 138553766936676))) (node (node (lf 756683911430455428) (lf 136901614280873) (lf 9224371956933029675162) (lf 3227927)) (node (lf 1476558856) (lf 7121298999747529801888) (lf 486445941139456036) (lf 3178833)) (node (lf 22542605918217) (lf 7969930299079227113608) (lf 1639370194458083372) (lf 109962437656616)) (node (lf 35737416622121) (lf 5839151123) (lf 68727732019293) (lf 35737416622121)))) (node (node (node (lf 4630814725) (lf 3557187603) (lf 121510330671253) (lf 17114816751)) (node (lf 1543675923) (lf 35738221977645) (lf 69825498701915) (lf 3326247)) (node (lf 15101075617) (lf 125908377182341) (lf 128108608413863) (lf 3195235)) (node (lf 8560118009301034123400) (lf 6241755149) (lf 140203773452495) (lf 138551351017536))) (node (node (lf 4764917767) (lf 101716973740197) (lf 999917878962176198) (lf 2040033)) (node (lf 3556941843) (lf 69823350956091) (lf 14967038159) (lf 3309875)) (node (lf 99517145063557) (lf 127007486189767) (lf 66527500738601) (lf 3342703)) (node (lf 7315365933) (lf 7449731087) (lf 811059) (lf 123159664394326))) (node (node (lf 40134925950983) (lf 104465954128022) (lf 6376104027) (lf 3211529)) (node (lf 1237139) (lf 17114325167) (lf 194620404039779) (lf 3293509)) (node (lf 1324114368627269638) (lf 44535120453641) (lf 15638241449) (lf 1572928)) (node (lf 3154436111) (lf 14027448521) (lf 8389615675) (lf 139653412798566))) (node (node (lf 112159850864772) (lf 4094124083) (lf 68725718605909) (lf 3162395)) (node (lf 155037179535378) (lf 55531042054213) (lf 130307497435301) (lf 3293521)) (node (lf 216195324652584968) (lf 8560262142083443753096) (lf 15906676909) (lf 138549740404776)) (node (lf 35737416605713) (lf 14295916691) (lf 68727664902236) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca3f3c32d0865 0x3d23f4c3330942 0x89412f47eb8192 0x1fbe2ed861a8fdb) (w 0x103a3f8c3ef0869 0x186a3f9c5ff0b72 0x32411b47f58b72 0x1fe619684388fef)) (q (w 0x10d23fdc5cd0a4d 0x171c21147fd8b82 0x20061f784108fff 0x200e06883170849) (w 0x1e7a34dc73b0d35 0x6c208fc7d1023e 0x145a166c2cd05aa 0x1d1437642d589ba))) (q (q (w 0x201e1708262900b 0x97a404c5bd09f1 0x15943cc480b85c2 0x1e82406c7750f22) (w 0xd0c221480f9016 0x204e2dc86169023 0xc3c21048158866 0x2066112880a902f)) (q (w 0x1a0240dc3450889 0x207638a86818e8a 0x10a240fc1390361 0x195c33d4821861e) (w 0x1aa438c86f28caf 0x6c233dc1a9070e 0x8a412448238b3a 0x33c0074825819e)))) (q (q (q (w 0xee41df8814904f 0xefe1a2800e8773 0x1aaa40ac2bd04bd 0x98a355c1a90cb6) (w 0x13e2414c2d102ca 0x1d0433b482b8b7e 0x19f632d867c8cef 0x110a416c1c30361)) (q (w 0x5841314345868a 0xb6616c81b0905f 0x186a418c3ef0825 0x170420948338bc2) (w 0x1aa635481a8906b 0x11b441bc3a5071d 0x15ac10a819e9073 0xd2419f87a49077))) (q (q (w 0x20fe095823a907b 0x1742420c0d1104d 0x161c2da484388de 0x211e23c8602908b) (w 0x20e621288390845 0xa84424c5db0c05 0x213618a85049097 0x8ea427c5f10ba1)) (q (w 0x16ec3014851817a 0x215613585d690a7 0x170411b485788aa 0x216e251843290b3) (w 0x1cda42ec0ad001d 0x164442fc387100a 0x193a431c2c110c3 0x1c35288658e82))))) (q (q (q (q (w 0xabc15a81b090cf 0x1c43286ee90d3 0x15bc3004865870e 0x97c14785f290d7) (w 0x189a436c22d0ba2 0x207c125486f8b92 0x21ce3a086ee90e3 0x92a43ac5b709ed)) (q (w 0xbfc2074877844a 0x21ee11381b090f3 0x13e22c1c5830a01 0x196c32c487d8256) (w 0x196e11480ba8cb3 0xe1c33287430dd5 0x2f420a487f80f6 0x220e2b785fe9103))) (q (q (w 0x221620785bd09e9 0x92416b81c90361 0x221e11287ed0496 0x602444c22b0ba1) (w 0x8ac0d8488b8256 0x223e2f485d0911b 0x13e2448c2a10c05 0x1342449c12b0a82)) (q (w 0xbfc3c84895822a 0x15f428048978f32 0x226e06484109133 0xbd244ec5ef0361) (w 0x12ec220489f8542 0x228e06b80f89143 0x1352452c5410305 0x176c2ff48a7879e)))) (q (q (q (w 0x22ae2dc84109153 0x193e328864f000d 0x1052328c5c10821 0xbfc3b048ad85fe) (w 0x19463288238915f 0x3ea458c2d104bd 0x15041b348b3822a 0xbfc1b348b580d6)) (q (w 0x22e60358541116f 0xc8245dc06701f1 0x140c2da80310742 0x213e200884e917b) (w 0x15fc2be81b1071e 0x22fc45e8500917f 0x22f6204816d04a2 0x70c460c0310291))) (q (q (w 0x16c4281850104d6 0xbfc3c448bd917a 0x1e2445a88c38f0a 0x224419387730f0a) (w 0x1aac39f48c58906 0x232606b80f4918f 0x147c45e826b1189 0xd0c2ed85210a46)) (q (w 0x17fa45ec1670692 0x1ac3b048c58736 0x16d2466c75b1197 0x7d444188a7914e) (w 0x176c241811505e6 0x2346446825e919f 0x220c28048d382da 0xbe424185210a3e)))))) (q (q (q (q (q (w 0x1fb421e85d691ab 0x233c15e88d51186 0x176c291851f1122 0x22fa467c4830686) (w 0x15fc0b688d304ae 0xc841c5886c84af 0x14042818031001e 0x10f421d825784ae)) (q (w 0x148428f80530bae 0x17d420483490686 0x120c453486d8c1a 0x1fb414781b0914f) (w 0x70c0a582250ba2 0x22fe11282468297 0x61246ac4830829 0x1dcc2a088d780d6))) (q (q (w 0x235406487850f12 0x23560fa81c5117e 0x234c115828f0ba1 0x235446cc16d0362) (w 0x10f421d88a70296 0x1484291851f02a6 0x5b40b381150686 0x229e114800e8297)) (q (w 0x233c28f814b0bad 0x176c45e888310da 0x219c0d4414b8906 0x21b6135887690cf) (w 0x324441c5bb046d 0x6a2448c8910542 0x16e42ff46a58d4a 0x16ec2ff48bd8822)))) (q (q (q (w 0x23562db84f4919f 0xe1a46dc06b06cd 0xab40d846ef8dde 0x237e320875e91bb) (w 0x4fc453414b8296 0x1dc2453c24f0492 0xa2c43848e18c5e 0x16e430148718b92)) (q (w 0x2382472c40f11c7 0x18dc3f2414b8296 0x15ec28148e78c5e 0x23ae41a823891d3) (w 0x8e2476c1c90491 0x3243ae48ef8192 0x23ce08a84d291e3 0x1fb247ac21b0499))) (q (q (w 0x161428148f784d6 0x23ee08a875e91f3 0x103a47ec5bb0c35 0x192400348ff8902) (w 0x32407d46498c96 0x1ac135878d0c97 0x95c45c87d69203 0x24042eb843d0876)) (q (w 0xc9c08a81670efe 0x1024290851f00a6 0x1eb4473860d0692 0x19043cf42578686) (w 0x52e0a5863704ae 0x200212bc4a30c35 0x35c21c443b8192 0x239e17086269173))))) (q (q (q (q (w 0x240606b82bd11ed 0xc9c481c85b11c1 0x12f4313490587de 0x1d92484c5ed120f) (w 0xa520a5c14b120a 0xfbc21b49058456 0x9be13787949217 0x78c2c882bf118d)) (q (w 0x2292463c6170c36 0x24043fa48a58256 0x2406251885b0872 0x215a486c05701f1) (w 0x11542eb48578a3e 0x109c013800e921f 0x92c0d085cf0452 0x21044538139038a))) (q (q (w 0x4fc1ff800e9223 0x21ec420824b0ba2 0xe241c684991222 0x21c42268455069e) (w 0x58c13b88a70bae 0x14c42085210a3e 0xfb442d878084ef 0xa2c14485d10c4e)) (q (w 0x21b412481c90362 0x14842918327044a 0x1de41a783c502da 0x210428f85d7089a) (w 0x131c13b885700a6 0x17ca438c26b0c6e 0xe3431b887b8c5e 0x1412453c053069e)))) (q (q (q (w 0x3c4228911863e 0x229c2e883ff1227 0x148c28f823d0486 0x6bc0d586370a42) (w 0xd3c1e1838903ce 0x244a11ec05310ae 0x210412588a78452 0x244e1a783c30712)) (q (w 0x3c422c1471089 0xe242e883ff122b 0x244c120834f0786 0x6ac0f38857047a) (w 0x147c29185210c6e 0x6bc31b887b00a6 0x14c42b834f071a 0x175c13a82b8847b))) (q (q (w 0x18dc28f823d089a 0x3e211ec1af0356 0x9d403580d711f6 0x20e42eb87610882) (w 0x147c1a4844d07f6 0x215c43880531082 0x93c11489148483 0x8fc45342758492)) (q (w 0x109427f85b4847f 0x2114007814d07fe 0x9d42ea823f049a 0x210429085230a3e) (w 0x6ac263863704ee 0xf0c1c4823d03ce 0x14c42b8241069e 0x8fe17a8794847b))))))) (q (q (q (q (q (q (w 0x3e2120c2f50f41 0x2404120427580d6 0x161c2da81f5047e 0x17441ff800f028e) (w 0xa2c14488fb0c4e 0xf0c1e281b1055a 0x115414b834f0712 0x175c12481c9089a)) (q (w 0x8f4135822510da 0x147c02983271082 0x8f631b85210a46 0x1d8a11fc4a309a1) (w 0x8f611e814b8296 0x21aa120c0c501f5 0x126c22042778542 0x13fe4298236855b))) (q (q (w 0x216a2c3c7430cfd 0x18dc3b7467f8b82 0x215e03580fa908b 0x110441c80bd0eb6) (w 0xfec3b085d704aa 0x147c1a18349089a 0x237c08a81670296 0x188423984c49073)) (q (w 0x211c21044c5878a 0x18862ec85c7061e 0x2f418a883f0ed1 0xe3c23784230842) (w 0xd3c3ad84550c42 0x18862e382a100a6 0x3c438c0af0219 0x21ee0298423005e)))) (q (q (q (w 0x1082453c2a1108d 0x95412988a710f6 0x188c2f9487b8bae 0x171c46c825f035a) (w 0x7d42da46238b92 0x17544648622914f 0x171c08a852110f6 0xe3426384c50bb2)) (q (w 0x211441c86210792 0x18dc0a5816711be 0x233407c44c58a3e 0x108a43dc0d7022a) (w 0x21ec31185d5108e 0xe3419f84c5017a 0x14842e385d90c42 0xa840b3814b0c6e))) (q (q (w 0x131641c88df108a 0xbd40fa886b0b69 0x1dc42ed81150542 0x211428f85230786) (w 0x188e03588a48c43 0x1742310c62f0c41 0x216a423c3ff045a 0x18843ae486b87ea)) (q (w 0x189a310c8df047a 0x59c3ba42db85b6 0x188441c834e90f7 0x8f43ae462180a6) (w 0x17441f68902847b 0x148419384c50eca 0x11542eb82510686 0x8f40a5851f0c42))))) (q (q (q (q (w 0x8f605781088297 0x1102262c4830c05 0xa442e8451f87f6 0x201438a42918526) (w 0x14862578293870e 0x237216dc5ef05b5 0x72415c46218562 0xadc0d682ba900b)) (q (w 0xaee064823a856f 0x10a241cc4b309b1 0x18fc3e948c985f2 0x13da466c62f0296) (w 0x175a46ec2390b7e 0x159c2eb4901889a 0x10dc2de85169207 0x245627085289227))) (q (q (w 0x100c22149178a92 0x2024209491981c6 0x1d1436c491b85fe 0x203a48ec6f90db3) (w 0x534123491f81ae 0x9820a6c1ad044e 0x19ea490c05100a6 0x146a491c58b0b1a)) (q (w 0x138429349258b7a 0x24a62aa85d6924f 0x24ae2c483270a59 0x2012496c5490bad) (w 0x201612582490512 0x972042c08503e5 0xc9c28d41f382da 0x24c6169825c925f)))) (q (q (q (w 0x149228fc4490a3d 0x14e43d549338b12 0xcb421b49358a86 0x20b60f4882c926f) (w 0x1a49cc5cd0495 0x151c29446598cb2 0x5bc130493b89c2 0xb6616f82d8927b)) (q (w 0x92a49fc1af0571 0x7bc12e4941828e 0x1fb40f582609287 0x17ac0d881eb844a) (w 0x251e26e8518928b 0x1e7a476c8ed0495 0xa2c2e849498c72 0x253626e851a9297))) (q (q (w 0x7ac443494f865a 0xb4e16987ec910f 0x242a043c0870799 0x2406a4951865a) (w 0x13c12e4953801a 0x255e24a842292ab 0x25662be83110a01 0x1492499c3271265)) (q (w 0xb44131495b89c2 0x257e2ed861892bb 0xc2c1c388730db5 0x25862e2850690e7) (w 0x20a2169c26705a5 0x14cc4a7482981ca 0xee625483b8929f 0x1a32ac655000d)))))) (q (q (q (q (q (w 0x194c003464d8c9a 0x194e35081a8800f 0x6a2350c6a30351 0x1aec11141a98d4e) (w 0x1a9e35e82228d47 0x88a35cc6b90445 0x1adc11146bb8d7e 0x1ade37583868447)) (q (w 0xe1a35ec6ed070d 0x1bcc1c346bf8de2 0xe1e37a83868dd7 0xfe2376c70507f1) (w 0x1c8426f43f98e06 0x1bce39284de8de3 0x137a37ac71f09bd 0x1c7426f47038e46))) (q (q (w 0x17963a385e489bf 0x1a5233ac7430ce9 0x1d0c38946958e86 0x1c4e3a187348e0b) (w 0x88a329c7430ca5 0x1d0c35b42238e86 0xfe63a183f88d6f 0x19aa26fc74309bd)) (q (w 0x1d14345466b8e8a 0x1b0e3a286c28d17 0x1cb2384c7450e11 0x1d14326471d8e8a) (w 0x1a863a286a08c9b 0x1af235cc7450d71 0x1d1437a46bd8e8a 0x19b63a0866c8deb)))) (q (q (q (w 0x1a62346c7410d19 0x1d0436d46998e82 0x1b963a086e48db7 0x1bc2351c7410d45) (w 0x1cec34746f18e82 0x1b7639d86dc8d1f 0x1ac2333c73b0ccd 0x1cec37e46b18e76)) (q (w 0x1e39d80068dfb 0x1afa0d4c73b0351 0x1c6433046bf8e76 0x19c638c86708cc3) (w 0x1b9a36fc7190dbd 0x1c6437f46e78e32 0x1c3e38c870e8dff 0x195238bc7190e2d))) (q (q (w 0x1c6437546558e32 0x1b4e36a86d28dd7 0x1a0a349c6d50d25 0x1b5434f46838daa) (w 0x198e36a86628d3f 0x1b2a339c6d50ce5 0x1b5434346cb8daa 0x1ad636a86b48d0f)) (q (w 0x98a36ac26d1051 0x16fc11c471991a6 0x1c8609588dc8e3f 0x8d2391c12b09f5) (w 0x1dba392c12b1056 0x14fc3d4472d8542 0x87443347358a86 0x8dc094873b843e))))) (q (q (q (q (w 0xc541bf47418476 0x14a23a1c3e50aba 0xae4124474582ce 0xae62e485ef11da) (w 0x17be0a082290495 0x19ea3a3c2d904bd 0x13e40dc88298736 0xcb43c548d389ee)) (q (w 0xcbc32748dd8f0a 0x10d421c83f712c7 0x259e09f824a92cb 0x14f43ec4969844a) (w 0x594007496b8f5e 0x1e1429e878892db 0x1f5c29e87ac92df 0x16542a987fa92e3))) (q (q (w 0x16540b3852692e7 0x91a4bac55f09c2 0x5341138977805a 0x25e636b8308829b) (w 0x25ee27b85b70bfd 0x25f61f983f110c9 0x16f4127812309f1 0x25fe20a840f017a)) (q (w 0x219a4c0c835046d 0x6024c1c15702b2 0x9224c2c12302a6 0x6c20a6c227029a) (w 0x20ca105c2130416 0x18442e14213893e 0x29605280fe8c23 0x19e2419c61509a5)))) (q (q (q (w 0x262606e8987800e 0x61406380c1007a 0x22c24c5c0fb01f2 0x89413388b181d2) (w 0x263e27485c2931b 0x13424c8c0bd0825 0xb224c9c47b093e 0x170a163c2c7034e)) (q (w 0x99c45f42c989da 0x2f4091824c932b 0x6a43634997844a 0x19ba4cdc2ab1333) (w 0xea4040499d800e 0x13dc0968308933f 0x6fc4cd49a189ea 0x205e24b88169347))) (q (q (w 0xdaa4d2c4bb071d 0x1dc24d3c06b05fe 0xb0a4d4c8fb0c5a 0xbda4d5c6d30bc6) (w 0x99c12f49ad84ce 0x26c64c688fa935f 0x824d6c2d11359 0x4b403180c7060e)) (q (w 0x1d841a1876a8043 0x26d6075800e9367 0x135240dc0e71035 0x1b0415349b78906) (w 0xa044ddc6531373 0xd0c16a87dc937b 0x26f42ff49bf864e 0x112c21149bd8c0e)))))))) (q (q (q (q (q (q (q (w 0x180c2ee85209383 0x9f430c49c39092 0x271637585210d52 0xc221a2c0e70689) (w 0x271e0c384fb00c6 0x26d24e4c5df0c05 0x76c30c40e181c2 0x76c30e49b583b2)) (q (w 0x18ec47d49cb83b2 0x60c01e8648939b 0x31c06084f301f2 0xf6c208840f00ce) (w 0x1cc435b86ff07e2 0xe5c1d885790e56 0x1dba4e7c4d509a2 0xd540dc89cf139a))) (q (q (w 0x274e05e80fa93a3 0x9324eac6bd0df1 0xf40c149d7844a 0xf6a4ecc05b01f2) (w 0x8043af49db93aa 0x1dc24efc9db13bb 0x277c4c989e18c52 0x135426883b1131a)) (q (w 0x221418283551362 0x1aba4e8c76f13a2 0xe5c10285790e3a 0x13344e589df8372) (w 0x26a417f89a7110a 0x26a608981150ec2 0x4544d4898d0f3d 0x1adc39585789353)))) (q (q (q (w 0x27960dc839713c7 0x27944e783f110f1 0x135426883b10372 0x273c4578884939f) (w 0x60a4d4c9d11352 0x6e44f149cf80c6 0x13742c8861693a3 0x6940da88d30b6e)) (q (w 0x1af43578737040a 0x81432986ac93cf 0x27ae1a1843e93d3 0x1b824f6c1b90af1) (w 0x27be00e83090cb2 0x27c611282670491 0x27ce1fd844b0881 0x16640b682dd0109))) (q (q (w 0x27cc3a687b70362 0x35c4eb82b5055e 0x5ec07d80f9017a 0x13d427d84dd0246) (w 0x7d44ed8393072e 0x35c4f9408586aa 0x19c10080f90f26 0xec424d849f010a)) (q (w 0x1d3631487bc810b 0x27d624d80e913e6 0x27d24fbc01d01f5 0x13544d4898d010a) (w 0x23d2042c9b109a2 0xe3a47ac5c30246 0x17443d585e90692 0x13d422384db09ba))))) (q (q (q (q (w 0x3a41c88393044a 0x1e8c4ed89e507f6 0x37433e838693eb 0x754102467d93b2) (w 0x27e635b81b10d5a 0x19ea4fdc16d10d1 0x27e40fb82f1057e 0x275c14b82b5055e)) (q (w 0x27c33e8123036a 0xf5407d80f9017a 0xec424d89f500d6 0xf643c849f5893e) (w 0x18a43d749f98402 0xfc27988b493fb 0x1cac33a80dd13b2 0x3ec04f81b90af2))) (q (q (w 0x1e824ffc06b01f2 0xc0c4c34a018c52 0x27c4ec84fb01ba 0x261e03580f901f6) (w 0x280e14186a30d49 0x22d24fdc9fb0fbd 0x280c4c4803f0592 0x4b44eb829705e2)) (q (w 0x119423389870246 0x28040fb81fb0a42 0x3e405e809f13fe 0x27f403583d501f6) (w 0x27e44fa83b1045e 0x13444d48085131a 0x1862042c9b109aa 0xafc2f189f58b22)))) (q (q (q (w 0x19ec0ba851b0e6e 0xf544c384ed0d7a 0x27cc19387ad116a 0x27941fd80e9088e) (w 0x26343cf81fb03ee 0x1eec1d8849b093e 0x27cc40180e093cb 0x170a4fcc3fb0896)) (q (w 0x275c14b82f11406 0x119c4c3812309da 0xc9c45a852108ca 0x2f404f80d7088e) (w 0xf5407d80f913fe 0x8bc4fc87ad00d6 0x7ec0fb83fb0762 0x126c3f286330f3e))) (q (q (w 0x134404287bb13ca 0x2164d489b109aa 0x15c410286b5070d 0x12942ff89b5036e) (w 0x26a62ed8849093e 0x19ea4f2c27f0b85 0x6dc4da89a90536 0x127c26a83b11092)) (q (w 0x26a62ed85ff0ae2 0x2714275851b0b21 0x3744ec803d007e 0x19c07d80f90182) (w 0x21240db89b51352 0x1bac39e86bf0cf2 0x176c2ff8571093e 0x3324e2c4d50762)))))) (q (q (q (q (q (w 0x19e44fcc0dd0002 0x27c35b86bf0cd2 0x26a403380fb01f2 0x127c26a83b1045e) (w 0x27142ed85ff0ae2 0x164426e85c28cf3 0xfc443c83da9353 0x1bfc2ff84af0ae2)) (q (w 0x1ab435985df0e0a 0x27161d8820513d2 0x15cc4fec1b70c0d 0xbfc37e83da93ff) (w 0xfc4153840f0d8e 0x13541d885211386 0x15c41828884940b 0x27140d38a04940f))) (q (q (w 0x271650384d513fe 0x1aa417f86ff07b5 0x270c1f8829b081e 0x2722502c3b10a42) (w 0x281426a4a098536 0x281c4ff89c503ee 0x13cc4ec8988938b 0x14844de83f1081e)) (q (w 0x3ec07c80210182 0x19c100808b03f2 0xec44ff8a07138a 0x27c4fc402189aa) (w 0xf6c03580fb01f2 0x1bfc2ff85710117 0x1acc2ef866b0cea 0x8144f486af0d5a)))) (q (q (q (w 0x19d626a83b113fe 0xf6c37c86b90b85 0x13ac4c4803f116a 0x60c04f812d09e6) (w 0x26f611780fb01f2 0xf6c37c86c3054d 0x11942ff89bd00d6 0x8bc29089c30bba)) (q (w 0x17fa361c4d50762 0x26f62b8839311aa 0x19d40d381d70d85 0x13544de89ff045e) (w 0x1b7c35946759362 0x195c37f808a8d87 0x26f41d886a90ce2 0xf6a045ca0909aa))) (q (q (w 0x7dc0454671923a 0x26c44ff822f0cea 0x19d627585c28117 0x1eba48ec99d0199) (w 0x27cc3b0499d93e6 0x35c24d89c58ec6 0x22c03383d901f2 0x26c426a86790042)) (q (w 0x1e82010c085045e 0x26c426840858982 0xfc28d40218042 0x76c0eb89468117) (w 0x18c06380fa8cf3 0x281626e84f693ff 0x104420a830512f9 0x99c310824e9417))))) (q (q (q (q (w 0x283e1dd8516941b 0x18c4fb4a11876a 0x3e404f865893ef 0x284e0bd812d01f6) (w 0x27c250ac2b30edd 0x26743de4a178566 0x22e01e808a933b 0x1f9250cc3930611)) (q (w 0x137427a4a1b8982 0x57c0358182943b 0x192450989ce943f 0x9324e7c72b0e66) (w 0x894506879f10d2 0x99c15988be941b 0x3ec05e8a0c9427 0xe141c183da941b))) (q (q (w 0x1af424080cc9443 0x27c10286af0cd6 0x283407c80fb03aa 0x48c0da817b025a) (w 0xe744f14a23845e 0x289646984f7034a 0x289e1cc839d09f5 0x1c34514c0c10919)) (q (w 0x28ae37786bf0c9e 0x694516c2c30c31 0x1cf44da82050b22 0x1bac2db86cf0d6a) (w 0x281427b86bf070e 0x132c5118a2713a2 0x21fa511c4a508be 0x262401d808f073e)))) (q (q (q (w 0x19f21cfc09f025a 0x3ec04f839f144e 0x288c03381fd01f2 0x132c264845f094a) (w 0x118405183f883fb 0x3a413240a38816 0x280c1d989a8873f 0x1c4c051861b0c2e)) (q (w 0x3ec35685e3013e 0x5ec10289e901f2 0x102e4e5822f036a 0x1b6434f8a1f1431) (w 0x279c39b873f08f6 0x27dc30b83b30b22 0x281427b84fb0b6e 0x272c4ef840b13b2))) (q (q (w 0x2702205c4d3072a 0x99c4ee467d87f6 0x3e406b8a0d03d6 0x16dc51246ad80ce) (w 0x99415e82130c36 0x1ab4091818302a6 0x19c1e980f901ae 0x272c4d884d30816)) (q (w 0x7f6010822503fa 0x102e4d0840d09e9 0x332356c39d13a1 0x19ec0d484810cde) (w 0x275c14b82f1057e 0x3e407d80bd013e 0x8bc091817b025a 0x117c0fd81f7022a))))))) (q (q (q (q (q (q (w 0x1cdc4fa4713894a 0x16dc33d86bd057e 0x1c4c51384f7140a 0x8422f84a50d5a) (w 0x1c4e0fe81fb03ee 0x27b443fc6ab0e65 0x26a623d80cc9343 0xecc20585b70c2d)) (q (w 0x1b844d4867b07a2 0x26840d486ab0cde 0x275c14b82f1057e 0x3e407d80bd013e) (w 0x8bc091817b025a 0x134c1ca81fb03ee 0xafc109440b822a 0x231a4e0c9a10d5a))) (q (q (w 0x270427b8a050b6e 0x16dc4d084f69383 0xecc30e8617057e 0x134c20583951382) (w 0x7dc08a80210e26 0x186a0fec1fd03f6 0x1e82205c2bf0bc6 0x12ba389c6290c76)) (q (w 0x120406686690e0a 0x270604f845f0702 0x1f924eec45f0a41 0x277e389879f0c66) (w 0x279e1338a15049d 0x12324fac39d09e9 0x103418486db0e16 0x1eb433e87ba8e17)))) (q (q (q (w 0x287e0fe89de941b 0x16542a883e90b69 0x1f943ab87dd0f5a 0x7d42b789e11447) (w 0x28be1a18524944b 0x136c518c5950aa2 0x13d43f287dd0f5a 0x2672519c40d13c2)) (q (w 0x28945198a0d0c52 0x22a4cec0bd08f2 0xda44ce8a0d89ba 0x13244ee83b51312) (w 0x8040fe80210936 0x3ec04f80d7025a 0x287c08a817b01f2 0x19ac4d486bc8993))) (q (q (w 0x27ea335c3db0df2 0xaf411282650c52 0x26a64eb829705e2 0x1eec4fdc3fb084d) (w 0x22d417c840d1352 0x11e44c4803f141a 0x48c04f80bd01ae 0x5ec07c80fb025a)) (q (w 0x804117866b022a 0x3e407d809f025a 0x2672512c11502f6 0x262450689a91436) (w 0xf4404f80bd01ae 0x8426484d3144a 0x4b4091820103fa 0x4540bd80f901f6))))) (q (q (q (q (w 0x270426944c9943e 0x3e407d84c9072a 0x84117817b025a 0x132650f811503fa) (w 0x13ea4ceca2713b9 0x1b6438e830913da 0x19ac1ed80c10df2 0x3d4513899d09a6)) (q (w 0x19ae07c806300d6 0x1cc44e7870f1451 0xe1438584fb13da 0x1ac03181790cd6) (w 0x289c4ec80f901ea 0x286423d86bc8cd7 0x1b6438e89ed09f6 0x1b6651383db0df2))) (q (q (w 0x27b4385ca0502bd 0x196432687330d2e 0x26a60c180fb013e 0x1b664ce86d909a5) (w 0x15441a183e906f1 0x1d663d787df0eb2 0x104c4cec2f90c52 0x27b4398870f091a)) (q (w 0x27044ce84fa9383 0x136c27b499d944e 0x15441a1856f0a4a 0x1f743d68a230b2a) (w 0x26760fa899d0fca 0x26724e0c29705e1 0x26764c480a9129a 0x26724e7c385076a)))) (q (q (q (w 0xe144e784d3075e 0x1ac0bc80ef0db2 0x289c4ec89a900ae 0x45410081f70cd6) (w 0x1a540af4179845e 0x13e44f684dd0e56 0x18c4fb818309f6 0x13244ec8a2702f2)) (q (w 0x7dc08a81fd0042 0x1ac1b44179943e 0x1a7432b80dc83fb 0x132627c84dd02be) (w 0x129426983b30c2d 0x15cc0db86008cd7 0x267615f82f08db3 0x23e04783d30d6d))) (q (q (w 0x180233ac5f70ce9 0x8944d748d591aa 0xc2433a88d49353 0x26bc1e88368935f) (w 0x69c35b8223054e 0x1b1403d808f040a 0xfe436e86670d62 0x19bc336803f0076)) (q (w 0x27c066891d0cd2 0x8bc4d880f901f6 0x6d4241847d090a 0x19d201dc12d02f6) (w 0xa6c17888d50506 0x120c24283090ca6 0xda41e886b6811f 0xfc1fc86dd011e)))))) (q (q (q (q (q (w 0x33448e86690cde 0x7dc07c80fb013e 0x5ec096803b022a 0x11f4242822f036a) (w 0x27c48e403b8906 0xfe6018800e811f 0x131c4e284c10c8d 0x120c333c2e30bea)) (q (w 0x13240c1466981ae 0x1326001806313ee 0x132404788570cd1 0x4544ec8483045e) (w 0x120c07486668993 0x45426480f900d6 0x840bc803b03ee 0xee4c6875e8043))) (q (q (w 0x5e62b988750db1 0x863b480210075 0x1042264c01b0305 0x27f2333c0c10152) (w 0x19ac16546698372 0x19ec35086cd0cdf 0xbd4179827d0d63 0x23562ca86268db3)) (q (w 0x26be3b884c11389 0xb040ee818500d6 0x1b6617980d70db2 0x1ac416080e9135d) (w 0x9f436c80f900d6 0x17ec17a82a305e6 0x1ac617a848508fa 0x6fc0c089d90e15)))) (q (q (q (w 0x1b3c350869b024e 0x9f44cd46d98d9a 0x1b82385c2f305ea 0x28144e3815f0d3e) (w 0x60451389d9130e 0xbd43858127037e 0x4b403181868e17 0x117c51084d2930f)) (q (w 0xe5425784d2935f 0x1c3c4d7848d0702 0x1b1c36487050dfa 0x20424d7c2ab0d82) (w 0x26ba4e3c3fb0896 0x7740c2806b00ce 0x9f411781a30582 0x1ac438582f505e6))) (q (q (w 0x19bc35e46b1845e 0x16dc4ec815f0d2e 0x6fc0c08a0509ee 0x9f436c899b024e) (w 0x8bc23d84810906 0xfa42a883788cdf 0x1eb43ab87dd137e 0x104c17c87590c52)) (q (w 0x19c32480c107e6 0x1b0402b806b00b6 0x774155898b128e 0x19bc0d181e30582) (w 0xbd4179827d045e 0x843588483130e 0x3ec01e808e8cdf 0x612358c18501f2))))) (q (q (q (q (w 0x19bc01d46d982a6 0x19be2ca852a8077 0x1c2e07d8997030d 0x186a01dc9b10075) (w 0x206c0074759857a 0xfec4018423019e 0x126c3b087630896 0x1ac240dc03b09a2)) (q (w 0x8bc40d806b130e 0x126c222481b8042 0x30432786fa9317 0x16c0338a0b07b6) (w 0x1c2c14b89c28df7 0xe4c1cb8884932f 0xa5c17a875e910b 0x22144ff86fb0e16))) (q (q (w 0x26be26a84d10762 0x134406b83271315 0xbfc22e80f906ce 0x131c4d7835500d6) (w 0x262e204803b0042 0x13cc2ff49af9036 0x25f4377840f08ce 0x614333803d0c9e)) (q (w 0x27fc37d80f9030e 0x2f44f346678762 0x1bec0c380fb0246 0x134444283b10cce) (w 0xec01089ff09aa 0x25f2333c9af1036 0x3e40c2840f007a 0x31c1b5888507a2)))) (q (q (q (w 0x199c03582ff01f6 0x199e01d80211036 0x199a37dc7390b21 0x3a44e246679362) (w 0x206e01d84d10936 0x26f426883b1132d 0x1ac40d499789aa 0x206e01d8021132e)) (q (w 0x19c650c83930ce1 0x60427d81dd1345 0xb044cd499784fa 0x1c1437e8a21095e) (w 0x49c15586c10d8e 0x12be13e83b1132e 0x12ba382c69902bd 0xa5c38580670ce2))) (q (q (w 0x261c11782f505e6 0x12be26a84d10762 0x200c19e80e10889 0x125c248844b071e) (w 0x1e4c3c8879f07f6 0x84268849b095e 0xee40d803b0cce 0x8bc01d806b0d61)) (q (w 0x1862010c021130e 0x2634010403b8bc6 0x10941d284988043 0x26344c58020895f) (w 0x1fca010c7691362 0x15da333c393072e 0x1642338c6eb0e62 0xa8c43346b18e7e))))))))) (q (q (q (q (q (q (q (q (w 0x8429f87688e17 0x206e2ee86028043 0x262e1b3803f1311 0x1aa24cbc29b1339) (w 0xbca4cec1f703f6 0x5b429349a38582 0x843b249af8b32 0x1b3c16540218eda)) (q (w 0x270e1ea84d4937f 0x189a4e2c06b06d5 0xfec22349cf8b8a 0x1adc383848c93b3) (w 0x27de205867a93bb 0xd9a4fec3f1081d 0x137427c4a0b8606 0x287e39e85909437))) (q (q (w 0x27aa511c3970bfd 0x185a4f5c44b07f6 0x41c04a4a258b12 0x165c1c7409b8136) (w 0x10941d28322820f 0xc8e00580cf0846 0x221a514c38d0931 0x14aa519c0e913a6)) (q (w 0xbe41b34a358b32 0x269e2a089a6946f 0x84465826b1465 0x108c41b84249197) (w 0x129424f86ea906f 0x129424f86ee9467 0x28ee1e884d29473 0x20f62cb883d0a55)))) (q (q (q (w 0x108a4e1c4811385 0x134251ec3fb089a 0x3a44054a3f8906 0x290e1e386269483) (w 0x111a1ebc3d709a9 0x14a2522c0d7064e 0x2392523c4470b96 0x232a4bfc97f052e)) (q (w 0xcf41c748cb9362 0x29261fd88029363 0x292e19e84bf087d 0x29361be802706e9) (w 0x82192c32506e9 0x33c2124a4f84d6 0x25de4bb824894a3 0x232c2288a4f1205))) (q (q (w 0x100c00740218042 0x240e2ed86169197 0x1d92527c2251481 0x228c44340218042) (w 0xed42694a5393a6 0x3e252ac3d106ca 0xa8c17a4a5780ba 0x296e277840e94b3)) (q (w 0x283a52ec67905e5 0x15c427a4a5f8656 0x8240d84a6185fa 0x16d416d8a638422) (w 0xd9402e833a94cb 0x29a6195836494cf 0x134a533ca6706d5 0x16545324a119422))))) (q (q (q (q (w 0x29ae36f873094cb 0x74536c5770616 0x27f2537c411037e 0xc143f94a7189de) (w 0xebc28b47f38ae2 0x28465088a738766 0x251a532c55314c9 0x1cdc2c94a758b26)) (q (w 0x7fe0ff82f494ef 0x29e618380c70829 0x16dc31385890a31 0x149a53dc6030bb2) (w 0x23363068525119a 0x98a53ec2a10c01 0xf141a94a7f81ae 0x2a0e24d861a9503))) (q (q (w 0xd42542c49b0865 0x110c543c441078a 0x192436b830a9513 0x16162c2860a9517) (w 0x54c492c9250fcd 0x1fe415e80d704c6 0xcb429b87ef151b 0x15fc0a28502951f)) (q (w 0x14940a585269523 0x2a5627085029527 0x250a54bc3ef0fcd 0x394007494383e2) (w 0x110a54dc0df1533 0x54c4a74a9d87f6 0x245e0b78916953f 0x2556112895511ed)))) (q (q (q (w 0x1962550c04f02e1 0x2594551c0d901b6 0xf02552c6ef070e 0xd0c1ba43b98772) (w 0xfec21043c188a2 0x158422885d6954f 0x24a622889288ac3 0x82e08d820b05ed)) (q (w 0x2aa622983150841 0x1342555c0eb1539 0xbd2556c47d093a 0x1042557c2a30cd2) (w 0x104a558c45f08ca 0x13842e84ab38192 0x2ade2ed85c2956b 0x2ae6210802f0845))) (q (q (w 0x149255dc11501e9 0x150c1b34abd867e 0x2b060e68148957f 0x2932561c3150849) (w 0xc92562c34307ca 0xc542844325949a 0x2b2603480fa958f 0x2b2e22083c50885)) (q (w 0x108a566c44d0881 0x162428b44af895e 0x10fc0288440959f 0x39c1a5844495a3) (w 0xfec2268ad095a7 0x23362ca88cc95ab 0x205e1fd844b102d 0x108a1a5c34b088d)))))) (q (q (q (q (q (w 0x3ea56bc47508e2 0xc542144ad980ce 0x2b761ff8ac295b7 0x14aa56fc4e10a09) (w 0xa8411a4ae18686 0x2b96241889095c7 0xf7c2ae831506e9 0x48c284433d867a)) (q (w 0x2a9e18a8aa695cf 0x1402450c4011141 0x2b042804ae98b96 0x1422560c5cb0a0a) (w 0x86c1324aeb8afe 0x7842c94aed8b86 0x125624a842095df 0x982578c16704c1))) (q (q (w 0x11e43054af38b9a 0x2bde1d085b495eb 0x140a0e5c1cb0291 0x25cc1324af98afe) (w 0x2bee170826492e7 0x21da57ec2690491 0x2bea57fc2690282 0x145c0a9858910de)) (q (w 0xa84178486f8a36 0x11041a688ca9603 0x8240cf48cb888a 0x117c1c34b0382c6) (w 0x7840ad4b05873a 0x1d12583c5170a36 0xf840434b0989c2 0xf8607884d2810f)))) (q (q (q (w 0x2c2e06180cb0cb1 0x8f2472c48311c9 0x16140d8423d815a 0x161616e82d710d2) (w 0x2c12146c28d0209 0x8dc300801b0cb2 0x8da586c2350c06 0xa94301473b8e76)) (q (w 0x2c262a68b08961f 0xa9411a81bd0c0d 0x2c4e1d783389623 0x259a58ac2d104b9) (w 0x112c524496781a2 0x4fc011819c9493 0x2c6616e8262962f 0x24ea493c16d124d))) (q (q (w 0x3a42234b1b8686 0x2c7e57a840e963b 0x1cf2409c8130869 0x19ac2c883db0dfe) (w 0x134c26883950c2e 0x28c2590c4a3022a 0x51447c4b2389c2 0xfec2258ac291f3)) (q (w 0x2c9e1cd8364964b 0xc82594c6bf0dd9 0x171c2234b2b874e 0x171c2204b2d8c4e) (w 0x176c2518616965f 0x2cce24188009663 0x25fa59ac5770c01 0x28d24bfc2ff0a7a))))) (q (q (q (q (w 0xf1c1a7416382c6 0x3b421c4a358a4e 0x2ce618a8426966f 0x175a59dca350e89) (w 0x120c2084b3d84e2 0x2d0614b8850967f 0x170a464c0bd1191 0xe542464b438bc2)) (q (w 0x22562518894891b 0x19ac1d785b910b5 0x2d1e08a82f4968b 0x13fa466c54f1199) (w 0x11244ab4b498906 0x9ac4aa495787f6 0x2b361fd8acc92ab 0x1d0a553c44b154d))) (q (q (w 0x9a44b4474388a6 0x2536298894c92d3 0x28325a5c531128d 0x154c5814a0d8a62) (w 0xcf6225833c9607 0xae20b1c55302c5 0x14c450242b98bce 0x1fce24387f2969b)) (q (w 0x28a20bcc1b502f1 0xffc1914a298712 0x281e2438a068647 0x26f2442c3951109) (w 0x121c33349bd872a 0x11ec24083868ccf 0x21f626e887c969f 0x60a5a8c1310471)))) (q (q (q (w 0x1cc25a9c15900b6 0x36421b4b558dfe 0x2d661968b5787ee 0x13745adc32d0a2d) (w 0x3e404f89ee96bb 0x36421a4b5f81f6 0x2d8e199886496c3 0x2d963f8843301b2)) (q (w 0x2d9e35e87150959 0x109c1b6c36d0845 0x11fc2074b699082 0x19645458b6b870e) (w 0x121c462840e96db 0x180c00e870a96df 0x4da385c411081e 0x128c3fc4b71836a))) (q (q (w 0x187e30f85d096e7 0x13e427a81bd0af1 0xb44136826296eb 0x1256224849496ef) (w 0x2de613681671261 0x1bb25bdc0c90e41 0x89457e46ed88ca 0x2df6151860295fb)) (q (w 0xc8a0ffc11103fd 0x185a2f7c0cf0bde 0xce25bfc5e1094e 0x12a433d4b818dd2) (w 0x8743fb4b83894e 0x2e162e584268fef 0x2e1e269839509a1 0x1c322b1c5631679))))))) (q (q (q (q (q (q (w 0x2e2e2468b898d7e 0x1ce22b6c56d1679 0xedc19785910c9e 0x149a5c6c7e710b6) (w 0x2e3e27081670a9a 0x21f427b839b0af1 0x16d25c8c12b09ba 0x19720e1c1cd0386)) (q (w 0x56a0e6c06d0c92 0x110232ec6a50d32 0x8e25c9c40301c6 0x940cc4b958256) (w 0x3243b14b97833e 0x1adc38384889733 0x12a419484329737 0x26fe0d489be973b))) (q (q (w 0x1bba5cfc269117d 0x16425d0c4a1093a 0x5844464ba383b6 0x189a3a3c2630e8e) (w 0xbec4324ba585b2 0x2ea61348966974f 0x224e11c85bf1125 0x149a5d5c049069d)) (q (w 0x1b9419c4bad8a8e 0x44c26a4baf8dde 0x974550825e9763 0x2e0632c8b809543) (w 0x22e25d9c6ab0d61 0x140245cc265064e 0xbca460c5031182 0xfec24a4bb5822a)))) (q (q (q (w 0x2ede1fa8432892b 0x2ee60dd81bf09ed 0x2eee14c829f0d55 0x260a5dec7f50fcd) (w 0x1525dfc21d043e 0x156037808301ca 0x994131822504f1 0x2496196892480df)) (q (w 0x1a925e0c1bb05e9 0x11fc2ff4bc38d1a 0x1ac0c34bc58bba 0x29fe15e8a7e978f) (w 0x6260c781890a11 0x1a720c7c5db0c01 0x248a5e4cb070caa 0x4ac11a4bcb88fa))) (q (q (w 0x1f9c2de8b5a979b 0x2f4625184ce979f 0x26025e9c3ef081d 0x1341a84bd58192) (w 0x32417f841297af 0x25fe241897e97b3 0x2192547c4a3151d 0x87411a4bdb817e)) (q (w 0x2f7e2c5861697bb 0x3141844be1894a 0x26025f1c8ef0472 0x219a5f2c0c905fe) (w 0x11fc4fe4be782f2 0x10ca5f5c2ff17d3 0x2fb619683f5094e 0x61a5f7c21f1311))))) (q (q (q (q (w 0xf725f8c12703f6 0x10c458349d593aa 0x3da5f9c4dd141a 0x13e25fac0d90182) (w 0x25325fbc12d060e 0x2fee0ac8bf9866a 0x13525fec4a9070d 0x2ffe1ea836b0732)) (q (w 0x19402e864d0d5d 0xafc01d4c018406 0x30160f086aa9807 0x61241cc44f1071) (w 0x117c2ff4c0783ba 0x3b44004c098bba 0xa743004c0b8fe2 0x1441a74c0d8bbe))) (q (q (w 0x304617c8830981f 0x1aa2580c1151601 0x2dba609c2c1057e 0xedc1c34c1587de) (w 0x30662db8518982f 0xe1a1ebc48507ad 0x78c28c4c1b893a 0xbfc4494c1d83ba)) (q (w 0xf3c1bb48938256 0x21e417f880886ef 0x13602681089013 0x307e02d80db01ed) (w 0x308601c80410309 0x7c0c34c238672 0x1fc41da8436984b 0x9f40dd86a8984f)))) (q (q (q (w 0x6140c3865503ba 0x3bc06d82f305ea 0x2f0409b4c2981da 0x2f060c2818101e6) (w 0x2a8c32c8335086d 0xc2c22f89fc9857 0x242a616c6e1070e 0x56419a8185006a)) (q (w 0xa0c13f82ee985f 0x2c1427a4c318d76 0x119c3778305081e 0x30a43f88437076a) (w 0x170c06080c707de 0x30ac32a864f1862 0x30bc06080c707de 0x17e45a64b0589ba))) (q (q (w 0x30c415581330b86 0x9f45dc86910d92 0x283417982f50caa 0x11aa2fcc4dd01da) (w 0x27d42074285850a 0x2bec3b849f5860a 0x30ce31487d0985f 0xedc2c94c358fa6)) (q (w 0x2d340ba8947129a 0x19e4399873f13da 0xe1c253840a986f 0x5d44a3858b0d52) (w 0x1ccc61b89ed169a 0x7dc0fd8c2b0caa 0x30406389ed97f6 0x30de1f784dd13ea)))))) (q (q (q (q (q (w 0x2d940ba83bb128d 0x103423f84f90dde 0x7ec1f786a91412 0x193c32a84dd03ee) (w 0x30dc0bac0c1018e 0xfbc26e8bfb13ea 0xbc40768c26986f 0x170c23f82830dde)) (q (w 0x1aa42ef8a090536 0x31c1f786550c9e 0xc2c5b54c278182 0x118c2e14b6b8dc2) (w 0x1c44618848b1873 0x122a61dcc2b0caa 0x2ac41da8b899712 0x30ec06c87f1086e))) (q (q (w 0xc1c2088399045e 0x2fec26e83ef0826 0x2d941998a0e9877 0x283e1f78c2b070e) (w 0x5dc33d85731699 0x49c491417782ae 0x8840bb89470302 0x2d9c26e85db0b86)) (q (w 0x2fd43f88437076a 0xfbc23f8a0f01b2 0xe6461d8bfb09ba 0xfbc20983070822) (w 0x251e1db890282ef 0x1b261dc4a90866 0x27445a64c3d8222 0x10dc0bd8ab1076a)))) (q (q (q (w 0x27b406c8bf50fe2 0x104c18384110732 0x8842e14c3f87de 0xed45a688d30bee) (w 0x2fd43f8843702f6 0x30fc23f8a0f01b2 0x10441cc84dd17f6 0x7dc1f78413060e)) (q (w 0x5de0bb876a8443 0x5de0bb82210ed5 0x2a8c55887110915 0x104c1cc84370866) (w 0x1162469c3ef0822 0x30fe1bd837907ca 0x174c61f832711a5 0x104c17c842b0812))) (q (q (w 0x122a620c55107de 0x234c6118c43870a 0x3dc55186e90e22 0x104c1cc8c4100ae) (w 0x310628583ef0822 0x170c0ee85fb05dd 0x195434b8c3102be 0x61c06d84ed0c9a)) (q (w 0xfbc5fa80f7030a 0x7740c04c45860e 0xa8c2e184ed0d52 0xbd4618827d0bf6) (w 0x364078865505e6 0x16c61f8327086e 0x15446208c4500ae 0x104421584090ba6))))) (q (q (q (q (w 0x104c18382ff05f2 0x17ee117850b07de 0x310624583850671 0x36c55186e90e22) (w 0xc9c61f805701ee 0x174c4698c458856 0x10441cc82f90812 0xfbc209830705fe)) (q (w 0x1802623c5510a16 0x57c2ef818309e6 0x193432a86970d52 0x3dc07d80db05d6) (w 0x7dc0fd830717ea 0x13a414185c29893 0x177c14d860105e2 0x36407886550d52))) (q (q (w 0x16c61f8327086e 0x15446238c4900ae 0xbe421584090ba6 0x142c1f78413060e) (w 0x5dc2fd81f703f6 0xfbc457841282ef 0x1374590417782ee 0x68c5dc82cb0b6e)) (q (w 0x2ed417a827d0556 0x2c4c21944e9822a 0x8845d084d30bf7 0x120c17f839909d2) (w 0x193c07d80670822 0x19343668aa30dd2 0x36c06c86550d92 0x104c183811501ea)))) (q (q (q (w 0xed435b422187de 0x8bc110817689d3 0x8bc58281778eb6 0x10da110c177186e) (w 0x22be55186591842 0x69c0ee82ab05d9 0x3bc5f8818502be 0xed461142ab81da)) (q (w 0x30a41f787f1086e 0x31c1f788af0dd2 0xaac3f84b218182 0x1b1434b847f08be) (w 0xca4327864d070e 0x21e444288b5065e 0x22bc59089a705fe 0x304063822f07de))) (q (q (w 0x278431887e48557 0x1a9420586c5986a 0x30865d1803a9643 0x1b143528c130952) (w 0x193c32a873f1642 0x7ec06080c70cb2 0x30843524b2183ee 0x16dc30c4c218e72)) (q (w 0x1cfc1c38ba313ea 0x16fc4fa86bc986b 0x178c2c882870e6e 0x1a0c35580ff0076) (w 0x1b142538683986a 0x3e41da82e905d6 0x36c02d87f1086e 0x7ec06083ef1642)))))))) (q (q (q (q (q (q (q (w 0x1802362c2ab03ee 0x60c2db84eb0536 0x1a5c0af8c270d4a 0x3bc06d864f0c9a) (w 0x7dc0fd80c1018e 0x309e23f881a9643 0xbac613868316cd 0x2e0402d80f905d2)) (q (w 0x2c843f88437076a 0x31c1f786c5140e 0xaac0fb81fb0182 0x196438083dc8d07) (w 0x221445a832f0652 0x31c34189a705fe 0xaae15582010182 0xcbc442845f1455))) (q (q (w 0x31c1f789a710f2 0x8841554683876a 0x5d44f6422182ee 0x13745fd8b0513ea) (w 0x5d606080c707de 0x13441d7847b0ddd 0xfbc2698433170e 0x2d3c44284d48557)) (q (w 0x193c15584a11742 0xaae08a80db1546 0x128402d806b1701 0xaac3f8843701f2) (w 0x8840ba811507de 0x5dc06080c7045e 0xe1c5f5833882eb 0x18020bbc6590dd2)))) (q (q (q (w 0x5d43ad42218ae6 0x1a0c442817682eb 0x31c1da8b81134e 0x7d436c46838182) (w 0x28544d682d104c6 0x1d7a362c79f04ce 0x1b1436cc7670c7a 0x1e82362c0fb021e)) (q (w 0x8644d648798c36 0x47c3cf8757142a 0x11fc36280670db2 0x35c0ba841108f6) (w 0x1d7a10cc3ef0fe2 0x23d427c42b38566 0x1b1605e840d08c6 0xa162dd82850d75))) (q (q (w 0x1b663b882d30ebd 0x1b1414285c30bc2 0x1fc406b822f0566 0xa142e146c587de) (w 0x1b143b7847f0bba 0x27d432a8a0f0432 0x8bc1f784dd17ee 0x1fc406d80d902ea)) (q (w 0xa1616889a88433 0x272c60346c59402 0x134c2f182c301e2 0x122c36286170c3a) (w 0x1e82078c5f501ae 0x1aea362c7970c56 0x5d407848858506 0x2a8c38884110732))))) (q (q (q (q (w 0xebc1c2864d0d9a 0xbfc1838b81076e 0x1fc406c80db0826 0x3c61f784330432) (w 0x1b62142c2850f3d 0x3c414288f59206 0xbfc1838b81076e 0xfbc21981750826)) (q (w 0x1fc406d80d901ae 0x75c0af40f18432 0x275a4d6c183030e 0x48c05e81750566) (w 0x31c3268697135a 0x86407880ef01b2 0x23d24e5c7f101b6 0xa145038177076e))) (q (q (w 0x86407880c71396 0x10cc06b80d901b6 0x3c60ba83ef0fe2 0x132c1c386870231) (w 0x10dc07a8067076a 0x2ac450780d917ea 0x2fec07881750822 0xfbc26e89f517ee)) (q (w 0xacc4f886c482ef 0xace613879e8433 0x1b1613389310ee1 0xacc362815314e9) (w 0x1aec13f81a70432 0x129c39b85c30436 0x19541c2849d08ce 0x2f40608a0f0c9a)))) (q (q (q (w 0x2fec5fb89f502ee 0x5d411783ef09ba 0x13a4383417781e2 0xe64558848b11a6) (w 0x8661f784110826 0x3d4159caa3169d 0xfbc20884cb0942 0x196402d80f689d3)) (q (w 0x1419c48d39546 0x2a8c46986e3086e 0x1b62371c3870d7a 0x12a447ac43701ae) (w 0xc1c37183ef076a 0x104c558839905fe 0x60a371c3ef0822 0x36c02d84370082))) (q (q (w 0x1a5c07789ac9397 0x272c341864d086e 0x1a0e06080c707de 0x170c13f82231371) (w 0x103c27984ed0c0a 0x1802302c45f08ce 0xec442827d0cea 0x176c4da86a90b22)) (q (w 0x5d43af49b9824e 0x1cdc4dc848a93af 0x1af437588af0e0e 0x129c25483870d6e) (w 0x1a0c06080c707de 0x103c27988a89373 0x281c34183ef1372 0x2d9c1da88f49373)))))) (q (q (q (q (q (w 0x181450389b911eb 0x49c05e812313ce 0x8bc37180c10d06 0x177c15349b987de) (w 0x13cc36586070bfe 0x120c250840f070e 0x279c50386051372 0x1a0c091812713ae)) (q (w 0x5dc37180bd0182 0x5d411783ef01e2 0x1c1c24540f18eb6 0x17d45bf8b8882eb) (w 0x185c4d5861c82ef 0x2bec3d08177169e 0x60c0a981570a2a 0xccc5458017003e))) (q (q (w 0x36c06c80d7065a 0x104420983990866 0x1aea0bbc7f107de 0x26b42e18137034a) (w 0x2a9434b869108c6 0x1954379806b0652 0x3645518a8b0c9a 0x18161cc843301b6)) (q (w 0x60c2a581530a51 0xc0400b801f0f22 0xc9c3cd84e10c0a 0x1a0e3cc83ef0866) (w 0x104c341822502ed 0x8bc3f883ef0822 0x182c2ec861682ef 0x5dc481879e8dc7)))) (q (q (q (w 0x54c28a8afb0f42 0x2a2c00b801f0306 0x8bc1128683065a 0x1fc406d80d901ae) (w 0x104420983990866 0x894617417787de 0x1454174861d0d07 0x27fc0c1818702a6)) (q (w 0xcb45458017003e 0x1a640fd86a49357 0x60c4d6818703ae 0x102c3028017003e) (w 0x1b9c62049b981b6 0x45434b869d0e12 0x5c00f89ff135a 0x17d44d586050602))) (q (q (w 0x35c1f78433045e 0x26ae1cc80db01b2 0x1cac4ebc5df1669 0x279e23f86b70cf6) (w 0x1f944f6c22515f5 0xba430e89e71403 0x54c0ab851503f6 0x27fc0c1818705d6)) (q (w 0xccc5458017003e 0x1802507c399065a 0xe142458a158bbe 0x1b9c2bb83390d42) (w 0x1a740fd87090e3a 0x45417581d70d2e 0x27fc0c189ad030e 0x18141808017003e))))) (q (q (q (q (w 0xe640bb89ab141e 0x10cc11784110826 0x36c06c80d707de 0x68c0af41778fe2) (w 0x26b45b88137030a 0x102c4ce8c289357 0x283e06c80db0caa 0x68c0dd82cb05d9)) (q (w 0x68e5b88137034a 0x68c0c181530d05 0x1b34348875f141e 0x3b4077864d0caa) (w 0x3c41178177018e 0x1fc406d80d901ae 0x18141968a8a82ef 0xe6421980db01b2))) (q (q (w 0x54c133895c8597 0x5c00f82ed8306 0x8bc20884130596 0x18161f787f101ae) (w 0x103c1cd88a90db1 0x285c3b78b6d090e 0x1a444d5832d0666 0x3bc32686550d2e)) (q (w 0xb8c30280bd018e 0x35c06c80db02ee 0x8bc1f787f10866 0xec41c3417781e2) (w 0x3645518a8b03fa 0x12a435b46058862 0x17d424587070d06 0x14442e1495d8996)))) (q (q (q (w 0x5d253ac27f0076 0xa1a0bac6b713ce 0x1cac2c38653014a 0x16fc2db86010aee) (w 0xeec25485171402 0xbac0fd82e902ea 0x10c406b895d0ebe 0x60c0eb81530996)) (q (w 0x27fc00b801f030e 0x2ac460f83990c0a 0xfbc20880f10826 0x27b43d040a582ee) (w 0x1af4254868282eb 0x35c05289ad0d2e 0x5c00f818302a6 0x307c20883990c0a))) (q (q (w 0x104c07881771562 0x5c00f82ed07de 0x2ac407880d70c0a 0x104c1cc8c1f02ee) (w 0x21ca052c3ef0822 0x3dc1da806b00c6 0x2ac41cc80a5086e 0x3c41f784110826)) (q (w 0xa6c4eb40a582ee 0x5d4614899d03f6 0xeec254851d02a6 0x35c5d08c2d0916) (w 0x1c1c398864f0cb2 0x195434889ab0c92 0x31c060864d0d2e 0xd9c22f822f01b6))))))) (q (q (q (q (q (q (w 0xbb621880ef081a 0xafc2f18a7505e1 0x30a45b8899d0306 0x12042c3c4ad0ebe) (w 0x5dc22f82ed0702 0x26ac1f7871501da 0x193434b86550d22 0x29406380ef0182)) (q (w 0xbb611780f101b6 0x68c0c3820107b9 0xe1425381fd0ebe 0x10c43028ba11516) (w 0x1a4437c86cd0c9e 0x8bc06d864d0caa 0x1c5407685868347 0x1a5c32a86911356))) (q (q (w 0x8bc06d80ef0c9a 0xe041c1839309aa 0xfbc176840f0346 0x304063817701e2) (w 0x68e05280ef01da 0x117c1c384a90db1 0x129c36c42ed85c6 0xfbc176840f0c0a)) (q (w 0xbb617180db01ae 0x103a2c3ca170edd 0x161c24388a90736 0xe0c1c083ef095a) (w 0x103c1c984d48d07 0xbb41c08683169e 0x193432c87150346 0x2f40bb80f107de)))) (q (q (q (w 0x3b406d80c1018e 0x2dc44e541a3814a 0xbb634988af0cb2 0x60c2f185150c31) (w 0x1a445b8899d05d2 0x6ec30982ee8d07 0x30c428981370b86 0x1a443418185030e)) (q (w 0x1a0e1da86551702 0x2dc4174868d1841 0x272c61181b503ee 0xed407c8683066a) (w 0x1a0e17686e9086e 0xec178850f13c9 0x7ec4ce8c130bc6 0x184c28985c28db3))) (q (q (w 0x1b641798bc11862 0x3cc32a8b810d22 0x1d7c341c68300b6 0xe544e2871b095a) (w 0x31c06082ed070e 0x10dc1da822f01e2 0x5dc22f83ef0346 0xed45a780a5081a)) (q (w 0x68c1768177086e 0x3c405280c70182 0x26aa36cc3ef045e 0x193432a86970d22) (w 0x1c56035832d065e 0x22be2568383185a 0x129c1c382fb0d05 0x3041768437076a))))) (q (q (q (q (w 0xed445783ef018e 0x304176871b086e 0x5dc3af83ef018e 0x8bc07880a50346) (w 0x1a0e1f786d9081e 0xa9c0dd81b7030d 0x2dc461142a78bbe 0x192434783351396)) (q (w 0xbb437486c10d8e 0x1ac1c9830a8d1f 0x1d7c08a80f909aa 0x68c17686e10d06) (w 0x3c405280c70182 0xfbc36c840f045e 0xe1c24385868d07 0x117c1f7822f05da))) (q (q (w 0x2f41f78437076a 0x161a360c0c70182 0xe0c1cd84ad1152 0x1b8421b83b50616) (w 0x103c11782ed0e36 0x2f4360871507de 0x8bc06380c1086e 0x2dc40c246c187de)) (q (w 0x3cc15346c78306 0x161c26a85ff0c0e 0xc2c34783930736 0xbb43708437017a) (w 0xe1a153c2e3045e 0x2d3c20782a705f6 0xbb434186c1093a 0x3040d18437076a)))) (q (q (q (w 0xfbc0bb80a5018e 0x2963ad80f1045e 0x3c600b835b1515 0xed400b835b10e5) (w 0x3ea0bbc43701ee 0x13a426581a3802e 0xa9e1f784130822 0xe643f88ab102ed)) (q (w 0xbb61f784110826 0x8ec10e8bb90551 0x222a274c7830256 0x1aec5bf85878a2a) (w 0x2e42341c40b133a 0x1a3e095823b053e 0x1a3c360c80b0f1d 0x170c10d84e90d06))) (q (q (w 0xe142318b8109ba 0x13a632a86c90916 0x4ac341c5fd0475 0x18ac3c7468f96f6) (w 0x13a2364c78d0f0e 0x36c208839901ae 0x10cc46987330e22 0x104c17f87f101b2)) (q (w 0x1a3c3ae44e987de 0xfbc20884e90d1f 0x1dc4609861a89d3 0x1d9c245862b08c6) (w 0xe1a36cc75f0ede 0x26b409286d908fe 0x3c4545832d0652 0x1c4434b84e90596)))))) (q (q (q (w 0x364469864d0caa 0xe6421987f101b6 0x13a61f784110826 0x6dc36cc9990551) (w 0x1e0c477823b043a 0x26e428a861c8e2b 0xba4175823b0d92 0x10443f887150866)) (q (w 0x1c560eb83ef0826 0x201c2dd82bd10f1 0x21e63c188ef04c6 0x8ec3c786310f0d) (w 0x21e417482eb0fde 0x60c0c381530e2a 0xc1c00b801f13fe 0x35c1f7841309d2))) (w 0x18c43c744e98fe2 0x31c3c18787141e 0x1fc413c84e90192 0x274c5d3014a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,1026920227353051177),(29,69826370846779),(38,8191250673024153862279),(42,905332387893878919),(55,9150449856153273024662),(66,1004420927289540672),(67,8781650092015966797969),(69,468430992672219143),(71,3099287204209620992004),(77,7674638251220450508936),(81,1751951388109856789),(82,6678478025947689443413),(112,14429642884),(120,30225949715258441121996806),(131,131407143452876),(143,1134995625105686592),(165,1121523314164293729),(166,8412562077158187901096),(177,127006881996969),(186,7084364967106554347584),(187,2028476196176672308781893372002324),(188,563007134804353069),(196,8707894634869595381927),(199,69827377856572),(209,37935298805765),(212,220455974060076),(225,1071984268623061157),(229,810740302977540228),(230,21762140573662811898560516),(245,101167217893526),(249,1040435979876712623),(254,468418346611163177),(255,35738154803217),(261,7121298999747664085137),(265,69825498669118),(268,37480242610805455710224388),(272,563017030409093165),(273,1751932144374407186),(286,999887088206897294),(287,572010485164728352),(288,29139205685253),(299,572024229395619902),(311,1121513967375269952),(314,40134926139414),(315,1067421839351357493),(322,1135006621967024192),(326,119859586490514),(328,124258908332187),(329,192970331111500),(339,436901396496424980),(341,2109620691987370612871330703491076),(342,972895731106103391),(345,29319882611912369523318788),(347,138551351550132),(348,9408969986663807099028),(349,46733271146532),(355,174830805057599),(356,4501460462632102674469),(357,141574081895834498136901388285279197126660),(358,12953575596),(361,140200686035094),(362,495453140528439366),(364,17114325164),(365,140203706269883),(374,450407797197291540),(401,8412688192242479177875),(402,574473094970082798742581878982),(414,1031442526463713481),(418,972895731106521223),(421,8191322758109539254407),(438,66498779337646440900501652),(443,7969898772232433369169),(451,224306412503116),(463,118210252128422),(476,38387453479846891496267846),(479,968384434159108228),(480,75264192600710592740270276),(491,563003284902903825),(496,436900846270341129),(508,108312969494662),(517,69825297129531),(541,50583374045237),(582,12839492372788973043793),(586,1139534415213011140),(599,76170591758970140204089492),(610,563017030140862524),(612,3837107435808439205893),(623,213861857525859),(628,3894638628328164007677349587492905),(639,563000534983155732),(655,1013431976379195542),(656,4649007398023202455628),(688,1121522215726686392),(689,136904567357609),(694,136903694819497),(705,9335097462319832735940),(706,9335178527112722636981),(707,274854124593148583168899940393),(754,15053110685878018850874),(759,65289853472986468395065491),(764,11053765911278395249510693336923613654268611018756),(765,807167736690847856388574085126),(770,141574081916109480100095985492644016996356),(776,4685972948162437439538),(783,1148549311787319474),(784,106115557138606),(785,454903698095939622),(804,213856219611140),(805,46732801212424),(806,216055242866692),(807,218254266122244),(808,414377898519330836),(809,213858904293420),(810,222652312633348),(811,3318039),(812,224851335888900),(813,7748447747163028619411),(814,2140029502325107515398),(816,3318025),(817,3350793),(819,68725181653069),(820,68725651152941),(821,572024229395554336),(822,3252501),(823,1148545463832068262),(824,4021840617514677665836),(825,3350805),(826,37782953708079925550268453),(827,3252503),(828,468430992873758767),(829,3320765255823988736044),(830,990910129817329812),(831,572010484829044787),(832,3219739),(833,4612176961917619044372),(835,3350817),(837,3219749),(838,3252517),(839,445696196911977538152340725780),(841,3350821),(842,3186983),(844,3252519),(845,3285287),(847,3350823),(848,216057927548972),(849,1787960941393371154),(850,217707194990636),(851,1801471740275482642),(852,222105241501740),(853,224854020571180),(854,4575283473772683313201),(856,1837529677708247086),(858,3350833),(859,213861052039244),(860,1769946542883889170),(861,1819486138784964626),(862,216060075294796),(863,220458121805900),(864,6789212564924643917876),(865,2662705),(866,869294245831557246),(867,722988418703555085364703068164),(868,810717210481524788),(869,3350845),(873,3350847),(874,12953395335),(876,4575080794195117850668),(877,3252549),(878,3285317),(879,3318085),(881,76473265944723366846775390),(882,3252551),(883,3318087),(885,222657145061452),(886,14757823148216879308818),(887,217709342736460),(888,218259904036963),(889,224307217989731),(890,216060880781411),(893,1783486482179801134),(894,3285329),(895,3318097),(897,222108194734179),(898,1787985130246430726),(900,3219805),(901,20771662115917615945649282286008549382),(903,3318109),(905,16979574848),(907,3318111),(908,1040435979876663446),(910,3219821),(911,54429382639636),(912,3984965149811403989012),(913,3984965149812410720297),(914,3837377668281373466665),(918,138542827675701),(922,1026930674324283433),(925,18135842856281024290144260),(928,18135842856281025699545094),(929,1031448024021803144),(930,1044962122311188649),(931,9408695262687685582998),(934,139102449025108),(940,105011884277854),(1011,463922444504809545),(1012,463924093772251215),(1013,46732801212438),(1014,104465954152598),(1015,69827377741886),(1016,51682885672982),(1017,68726255427661),(1018,69825297276990),(1019,46733271195701),(1020,463922444504735766),(1021,1071984270166614182),(1022,51682885394454),(1023,1130524467246309524),(1024,50583374045204),(1025,7969952822025367494789),(1026,76169411045734638519992468),(1027,140200081932438),(1028,3837377681477190885412),(1029,140200082030742),(1030,8597047484457519939624),(1031,7084378484502506225728),(1032,8523368657784919367830),(1033,572017632124526614),(1034,101167016362047),(1035,1139528917520589001),(1036,140200082055318),(1037,68725651497020),(1038,2875675),(1039,837769048171552933),(1040,8117540287063462060180),(1041,140203773083820),(1042,959370087072440467),(1043,959366236432547972),(1044,32946549349750620708782124),(1045,468429891147554852),(1046,105015844151461),(1047,855785096015585430),(1048,47834460618772),(1049,4685972947612547407904),(1050,46733808001044),(1051,8043753310768959438996),(1052,8302025743298780012704),(1053,7416460413525734768776),(1054,8560329695525748785224),(1055,454896551270359060),(1056,117110136283270),(1057,1017935026519163058),(1058,2039932),(1059,137454121820307),(1060,69827377725500),(1061,572025878327337013),(1062,8560320698775009566884),(1063,1017933926738911410),(1064,81917643235364),(1065,68725651243059),(1066,136904768684213),(1067,40134926139412),(1068,45633759518740),(1069,572010484829143110),(1070,83023128215684),(1071,201766424133708),(1072,4095636601008770613294),(1073,314470321433522053673241813055),(1074,3320765255821304053764),(1075,2140029502323630850052),(1076,139100905971886),(1077,572010485097619526),(1078,136901345706132),(1079,631416522428970897253002395718),(1080,8191210135129613820046),(1081,30226466255621554296102916),(1082,554002134774620196),(1083,101167217803412),(1085,1040437078246555688),(1086,3837386693623106936873),(1087,200664764760108),(1088,81919790981188),(1089,67623992074260),(1090,1819488887564034066),(1091,101167217688724),(1092,137454121795771),(1093,3837377660034230853670),(1094,12013912236),(1095,1139534965237235890),(1096,563000536660975669),(1097,3726625148993387438100),(1098,572010485164728385),(1099,8412616123095850721344),(1100,1044961022799618244),(1101,50583239802933),(1102,140204578291884),(1103,562985691106377760),(1104,120411020517526),(1105,10133700616),(1106,3726571094801937383432),(1107,1071986469257216049),(1108,69827377856604),(1109,67626139820052),(1110,454914145604149268),(1112,118210453504178),(1113,53330676187144),(1114,454903699237011497),(1115,3837377677628094857224),(1116,7342659923133277651031),(1117,22542136033297),(1118,563009333223923732),(1119,103366442524836),(1120,71335183677961894102401192),(1121,8412616116498780954676),(1122,563017029805252677),(1123,38387896237737305700835372),(1124,990910679572062229),(1125,8523395679932774531204),(1126,140204444541154),(1127,68726725247027),(1128,855785095948501142),(1130,1148555359436914878),(1131,468414496642506790),(1132,69823804956923239918264470),(1133,468414498119122985),(1134,8486403092793753395252),(1135,2039872),(1136,2039934),(1137,68725651431484),(1138,563003285440069692),(1139,140204511707358),(1140,1139538264443338916),(1141,382843355278901268),(1142,828761849185280148),(1143,46732801359908),(1144,12080291861),(1145,53332622835777),(1146,3671428128168577220060632792531008),(1147,136901949825174),(1148,9335097462319832539309),(1149,12885696545),(1150,69825297104947),(1151,436895898602676292),(1152,1121523864994226360),(1153,69827377872990),(1154,1126004373065261210),(1155,1148555359906652350),(1156,140203706245310),(1157,47834460635158),(1158,9194176534),(1159,1121523864859910328),(1160,8560320698775009263749),(1161,4058752127208035762198),(1162,1044962122512515238),(1163,1121523316177813639),(1164,118761685827731),(1165,3837377677628094578708),(1166,3099287203109908037636),(1167,7084378484500895105047),(1168,109413756452999),(1169,38387490413869084560539692),(1170,3837386689776091471910),(1171,1071984270167023791),(1172,1121523315238314168),(1173,1040455769877504071),(1174,1121523316177961144),(1175,896273507364388902),(1176,1148524020201046182),(1177,1044962122310475847),(1178,1035937873579024425),(1179,463918595878494230),(1180,1022418282630906004),(1181,127008962560166),(1182,1040432680938946695),(1183,1135012671898640556),(1184,8449437547608159715461),(1185,131403989008559),(1186,9335183005970720981142),(1187,572025878461669447),(1188,123707944042560),(1189,1017928977191755954),(1190,544992186539229222),(1191,463926292795432998),(1192,463918596079820822),(1193,14228299911),(1194,136901949825159),(1195,1139534415213011092),(1196,1044961022799618249),(1197,1071984270167023814),(1199,69827377872958),(1200,1130533264211607716),(1201,14647106647829904506884),(1202,14647138180724011745284),(1203,7859141737249454235781),(1204,99517144924293),(1205,9371972920119112179817),(1206,92919940923524),(1207,8412616116501197168692),(1208,9298185943824139755625),(1209,9408879913570741305494),(1210,140203236565161),(1211,846777897163571333),(1212,14315051745353585434628),(1213,4612172464368527310884),(1214,3136320334185749331972),(1215,455616642962588512647180361801),(1216,382843355748802580),(1217,31131979875570177766735876),(1218,752191854459879465),(1219,468429889805295621),(1220,387322213545590788),(1221,257517522770011703888121495556),(1222,14429986997),(1223,4501496501875354673202),(1224,81919321194564),(1225,572010485097603104),(1226,106115490029732),(1227,572025876515348512),(1229,4575067281746565644332),(1230,1819489987478298665),(1231,108313439215748),(1232,37480722140567033904218156),(1233,571992890025566240),(1234,122609976590540),(1235,454910296977907753),(1236,106115624247446),(1238,88859885123832280323784710),(1239,127558852821167),(1240,981902929958609095),(1241,118210855485512),(1242,69827176046639),(1243,563003285440167968),(1245,2361457992901419450412),(1246,563007134804615245),(1247,567488191557648428),(1248,103908211408928),(1249,436895898267099168),(1251,1040449725718405270),(1252,68725651243067),(1253,3837314625581896466439),(1254,16979337249),(1255,1148548762098712766),(1256,4575283472122610548785),(1257,9999482888),(1258,3542180230654153293840),(1260,999917329072046230),(1261,3320778767723590647824),(1262,4575211414528975290444),(1263,8456732736),(1264,2072702),(1265,4575283472122610548780),(1268,2361444477154332344336),(1269,1040453574143418569),(1271,25390246441303524251942918),(1272,106115490029716),(1273,999917329072070806),(1274,3837377684775725842509),(1275,314465183056012789434441646124),(1276,688378080897443153892555792402),(1277,990910129817288852),(1278,50583642480708),(1279,46731995906053),(1281,2324523968508660645906),(1282,486445941273698340),(1283,563007134804648013),(1284,68725651284027),(1285,3837377671030823256069),(1286,544992186538844167),(1288,3837386691975785865248),(1289,139101174407332),(1290,68726724984891),(1292,11953868506667541897220),(1293,468430992873914404),(1294,486445941273698372),(1295,1819515279198765102),(1296,1513259508011958288),(1297,563017029805285453),(1298,131400163344478),(1299,468429892825489444),(1300,138553499295951),(1301,307037240588845604124800106500),(1302,96114288681857373589422126),(1303,8781695141208057897161),(1304,1148544913740849353),(1305,1824027674583752780),(1306,574474002033391393989526339718),(1307,887266306096152584),(1308,1783495277937418316),(1309,436900846203641888),(1310,1121517267924459668),(1311,563003286044188704),(1312,140202162454706),(1313,9408965499558397796542),(1314,999917328869679127),(1315,70126220933327874010955926),(1316,968391031363379333),(1317,972895731106570441),(1318,8560262142083443769477),(1319,140202162454709),(1320,7969952822025031950483),(1321,101167216721928),(1322,3837359659931050475552),(1323,40134322077703),(1324,562985690770808864),(1325,4021863141561068068946),(1326,31435871794158843363450912),(1327,3837386691975651647561),(1328,4612154448320548937801),(1329,12483698857),(1330,9408902454112423641257),(1331,807168341448901064183173947460),(1332,3837386682078973206596),(1333,2990405),(1334,32946918275626545650696196),(1335,2211030262614319319231187575676989),(1336,4021863141561068118101),(1337,468430992672694351),(1339,1765480330611507246),(1340,55531511914501),(1341,5172564151737207253092909745405990),(1342,563017030878896181),(1343,101166210342935),(1344,1035950524204638342),(1345,122604070322238),(1346,122601385640006),(1347,569517707998579934010404946054),(1348,69521204589670402100478086),(1349,30225949719762040749342724),(1350,455593370328782586904215863359),(1351,455600322464023716252833472585),(1352,1044961022799421613),(1353,9187550532977523703905),(1354,1062977070912282788),(1355,463922444504834121),(1356,10134634628),(1357,1237124),(1358,972895731307823254),(1359,752157769398411337),(1360,8486358059002610696360),(1361,224855966539780),(1362,28413077566733106960474116),(1363,1031445275377049801),(1364,8449622216635707965641),(1365,972895731307823239),(1366,563003285842878496),(1367,563000535318634528),(1368,52232909922324),(1369,46734747664437),(1370,1126026915805282482),(1371,572025878730129458),(1372,990910679573217413),(1373,53330676203540),(1374,8781695141208057831625),(1375,4464440867097980248072),(1376,70126147096801536703266948),(1377,8449581680390569533588),(1378,70126220946839223790018693),(1379,8707908163812835532964),(1380,40134322061329),(1381,972895731106570390),(1382,1121518367436087446),(1383,1076417492459208774),(1384,999917878962176135),(1385,999917878962151559),(1386,1121518367436087431),(1387,986407079945396372),(1388,22542136016913),(1389,8449599696438547783828),(1390,8449581680389965119635),(1391,1044962122512498852),(1392,8781695141207319584934),(1393,562985691106394148),(1394,563003285440045109),(1395,1062977070777794597),(1396,1062977070777917636),(1397,1044961020786090148),(1398,7010510428019333283922),(1399,1648386740299874343),(1400,1040432680939102358),(1401,124806919143574),(1402,1139548160517439581),(1403,8781713156154913759408),(1404,1044961022799356068),(1405,140199679279254),(1406,103366241099924),(1407,125906229469332),(1408,563003284097843253),(1409,1040432680737775752),(1411,88859885128367218314510342),(1412,127008962560169),(1413,1842018980395655174),(1414,2535603286540910613948541442342918),(1415,563017029805056045),(1416,563000534513369133),(1417,12027736547755672788998),(1418,106115221569702),(1419,70124486754712069675851909),(1420,101166815166614),(1421,1040457422434017446),(1422,122060220809414),(1423,76473782525615021933346884),(1425,1148544913942175945),(1426,1031442526463664276),(1427,4021858626415561875526),(1428,27204004159657838140555282),(1429,1067469673342738564),(1430,77077802650529023699435670),(1431,1130525566757953686),(1432,572025879535558743),(1433,563003285574426644),(1434,110016861820443817507520556),(1435,423386198426525717),(1436,8449599694789079015572),(1437,574474002033391393987513073798),(1438,136904768684201),(1439,563003285440184340),(1440,103913848479780),(1441,572011034853392434),(1442,4685909891720273322016),(1443,53330676514864),(1444,4612122914324513988628),(1445,544996034964398118),(1446,544994935452770340),(1447,1837521980522930254),(1448,454892702778163205),(1449,468430988847120391),(1450,2990417),(1451,5839044627),(1452,56630687899667),(1453,4058752127208774099017),(1454,4058752127208975425609),(1455,25390246441303524990058502),(1456,51682885648403),(1457,255042852133805447216663412740),(1458,2089320949107548762807283214237700),(1459,4649011904371877331020),(1460,66498779337646440900370566),(1461,8275532633525984684235518795907076),(1462,20771215885574268217015515326938398724),(1463,563017029335531597),(1464,10773348927599706152964),(1465,4685936918815998287894),(1466,110016824845891428028088388),(1467,106114214838422),(1468,1148544911525953705),(1469,3984965149813551570985),(1470,563017029805154349),(1471,69826371084375),(1472,30830486416546749686530052),(1473,38386900045993434027507756),(1474,1022438075987951764),(1475,53332622811168),(1476,4575224926977527496780),(1477,37480131907821365780660300),(1478,21103746020740325405992516473046843396),(1479,130857387729065),(1481,122060287959187),(1482,454892702778335252),(1483,8560118009301034123397),(1484,14227513365),(1485,3542193746401240399948),(1486,572004986935435337),(1487,103366241099940),(1488,1783478785128718412),(1489,1648378493358686257),(1490,1148555359906676908),(1491,222854899623056136557652131844),(1492,959366238378991749),(1493,963883583378350217),(1494,1071983720276967590),(1495,30830929165428868883472390),(1496,53332488618001),(1497,4095636594410358423596),(1498,53330676531248),(1499,51683154124870),(1501,1842007985816510510),(1502,4685936917166730846270),(1503,31131795439656287464644612),(1505,161082346160172),(1506,68726725238869),(1507,468414496642506788),(1508,257522661627091286292695138308),(1509,2576175538225075449395465706487852),(1510,454896551270432809),(1511,4058752127208505663561),(1512,572010485164728400),(1513,50583374045252),(1514,46733808074805),(1515,1035941177416278159),(1516,454910297112125493),(1517,27203708975707365268570116),(1518,32989308690468),(1519,572024229798330447),(1520,572024229798355023),(1521,97925795618181276882059300),(1522,454910296508039221),(1523,2535558722512147150374194114510852),(1524,68725584339012),(1525,563005484866117705),(1526,572013783632502857),(1527,3173078699497383575556),(1528,3837377666631099293704),(1529,5963328036398969960842355181682711),(1532,4464575992130506637319),(1533,4464575992130506661895),(1534,15053115173532513001548),(1535,3837359658831538552840),(1536,180754056774254434498985984009),(1537,69826370871355),(1538,1842033274382549031),(1540,68726725271643),(1541,423388948346871841),(1542,68726724976693),(1543,963883583378350231),(1544,108307734503444),(1545,1819524072808636460),(1546,563017029469773901),(1547,1837529676902924359),(1548,554003234286264358),(1549,15052980065543490486348),(1550,468430992672546863),(1551,47831507435527),(1554,3837233542096905895941),(1555,68725584339004),(1557,15089900570890291265540),(1559,97867676172414),(1560,14905261974123822055442),(1561,140202765942880),(1564,441403896880578610),(1565,572025877991931983),(1566,653654103805690740181764718596),(1567,614088385079247602024996962440),(1569,12839492374438441771084),(1570,1520409198916588647792612920250738176353406503723299143684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac11d81bf0af1 0x2a8c399875d16f6 0x104420983990fe2 0x77c048457987de) (w 0x87435481f9030a 0x1ec08c84630b86 0x1c0c4d681250916 0x2a2c07d832d06ae)) (q (w 0xb8c2bc82cb01e2 0x1a1455187110caa 0x1924332864d0d2e 0x1fc406d843301b2) (w 0xfbc20884130732 0x2a2c1948aa480f7 0xe6403d847f0d1e 0x36c06c84110826))) (q (q (w 0x23c41f784330fe2 0x77e168826480f7 0x54c3ae88ef0436 0x18c209801f0306) (w 0x35c274807b018e 0x1ee05283ef0fe2 0xb2e60f860502ed 0x8641f7868f0821)) (q (w 0xb2a1abc0a500f6 0x104420983991562 0xb2e03d835707de 0xe1a1abc6550d75) (w 0x129c25485db182a 0x29447882ca89d3 0x15e6052875c8597 0x77c13c8b83123d)))) (q (q (q (w 0x86c10e82eb036e 0x75c2bc88ef0476 0x35c0c1818702a6 0x104c07b8399003e) (w 0x31c03189ff0822 0x2941f7807b0596 0xf844d6407b8ba6 0x2d3c34b8b65075e)) (q (w 0xc1c0958aa30c9a 0x10cc3f880db01b2 0x1044240847b0826 0xe1a0efc3ef0192) (w 0x3645518a8b0652 0x75c36c42cb81b6 0x60c0c3821d036e 0xb2c00f88ef0476))) (q (q (w 0x77c07880fb022a 0x104c23d84810906 0x36c3ae80c90822 0xfbc3f8843301b2) (w 0xb2e08a84d483bf 0x2940ef88f1054d 0x324153407b80f6 0xa7c097823a814b)) (q (w 0x18742318c16825f 0x2a8c32a8c130c36 0xe640648307025e 0x1d6a0efc0db01b2) (w 0xe461e43e180f6 0x2a8c21b80f701ea 0x2adc10c45798cc6 0x196419c821f09ba))))) (q (q (q (q (w 0x1b9421b80f70072 0x12a41c386ef1546 0xc1c55884110732 0xfbc064841305fe) (w 0x198e36982c28c0b 0x170a110c2a30441 0x118c5bf83390a1e 0x4dc0c04665870a)) (q (w 0x1a3e14d8a148d0b 0x1c56180832910c9 0x170a382c7050d49 0x5c61248798502) (w 0x234e0b78528915f 0x1d662ec875904bd 0x61a264c0130991 0x19ba48fc0130036))) (q (q (w 0x1a5c4d6495d8aa2 0x26ae2f083869333 0x2e224dcc1b9030d 0x186c30e85e1076e) (w 0x22141db86ea938b 0x275e2dd88fd0c2e 0x27962f1827d0c35 0x256a4f3c3af09a5)) (q (w 0xc2a4f6c5470b2a 0x1c3435b86dd0652 0x1b761cc848b0e0e 0xcb4386c6eb0e05) (w 0x11fc3774a018652 0x15742844a0f890e 0xa745ee4a178af6 0x2ade1c08c4294eb)))) (q (q (q (w 0x104420983991515 0x118c14085e4960b 0x225c4ae879a8bcb 0xcbc38a4b218f42) (w 0x18ec3cb471585f6 0xa601481ca96f7 0x14720e5c4a717f9 0xe6c2bb4b9182ae)) (q (w 0x2eb25e0c6071773 0x181a5d6c4e10b2a 0x18e43e94bdd8466 0x1b7c3484bf58c52) (w 0x14025fec30b17ef 0x151c2804c078b8a 0x18cc3e94c1789c2 0x308e07282629843))) (q (q (w 0x257a610cc210f2d 0x263a612c1e103ba 0x250c5d245f78bee 0x263e2dd86009287) (w 0xe1a03dc17300f5 0x103c06083051856 0x30a61f78a790822 0x2de2616c6330f35)) (q (w 0x46c3a44b79844a 0x21ec590411b8ebe 0x10dc1938c2d16f2 0x30a418283871546) (w 0x1ec1f78a79081e 0xf8424e84a109ca 0x59c61487de9643 0x2c843d082250d8a)))))) (q (q (q (q (q (w 0x1b1624e84a107c2 0x2d9c1da83bb05a9 0x2c861f7840f060a 0x8945bcc2e104b9) (w 0x103c18288f4986b 0x69c0ad48f587de 0xcd432a83570d3a 0x30de26e82d50a32)) (q (w 0x69c0f08bf906ad 0x30ac39f8c370b26 0x170c53c84110142 0x69e26e807b07de) (w 0x9a461a4a79845e 0x3084616863510f6 0x23d41c2846714f2 0x19143d048f580f6))) (q (q (w 0x1b141f088f50fa6 0xfbc47884108d8b 0x226c3c146c58d8a 0x29e644d878e91eb) (w 0x2be25fcc6330ee1 0x2baa610c55f027a 0xda2575c55f027a 0x2f457f4c2d806a)) (q (w 0xfbc47a807b0eea 0x10443628bf90f32 0xb843a346c587de 0xe041c184ac8e8f) (w 0x1e2c0608c2a8703 0x22c58348f587de 0x30de2798134986b 0x10da61ec2a10c0d)))) (q (q (q (w 0x2a8c07c86590072 0x31061f781150182 0x7424e84a1070e 0x8d2621c3ef081e) (w 0xe4c1654c478b76 0x20041f7840f1886 0xf82621c6c50597 0x153456f4c4984d2)) (q (w 0xa6414f86a895bf 0x3136064878c9897 0xc2c590880b0fbd 0x3bc57886e106d2) (w 0xec421b80d71546 0x746218b67076a 0x89440083ef081e 0x18c43e54b219892))) (q (q (w 0x2bfc59083050fb2 0x200405e8c4307c2 0x922590c3ef081e 0x2f46248603052e) (w 0x2c8423382251002 0x313e06487869643 0x1e2c170816712e5 0xeec21b82d501ae)) (q (w 0xc140648b67076a 0xf84400840f1886 0x25ce1f78b2114f2 0x3bc06d83691515) (w 0x2d9c1da83b1086e 0x103c00e8c430182 0x31464b9880107de 0x23d41c0c71b0701))))) (q (q (q (q (w 0xe02629c3271612 0x1e2462984371546 0x25cc628839b187a 0xfbc207801d1886) (w 0xf8459086c51002 0xf94532878a8703 0x126c27288c3034e 0xfbc53c83e1081e)) (q (w 0x15bc1c28c43189e 0xe0423380c91812 0x2daa0d3cb211002 0x2c2447a878b126e) (w 0x1e241f783270862 0x23d639985769187 0x69c46184371546 0x119c6048b7d0192))) (q (q (w 0xf841c083850706 0x20041f7840f003a 0x180a0d3cb210d8a 0x119e2798381988e) (w 0x25320d3c1a70edd 0x1d22461c2d515de 0x15ec28449738222 0xb2c5fa4a658abe)) (q (w 0x250a0d3c1a70d8a 0xa7c33d42cb8bce 0x1b160638c408bcf 0x21a24a1c62d0ebd) (w 0x89457e88ed0596 0xb2c05e82a68597 0x120c24d83e10ede 0x67a153cc49034e)))) (q (q (q (w 0x2b7a165c2170ad6 0xa9c3b348ed8282 0x2d9c1da890a94f3 0x121c22f880b01ae) (w 0xa9c6248225034e 0xa9c315876e854f 0x16407c42a794f2 0xa9e153875c8c57)) (q (w 0x29e60d384830ecd 0x29e461980a5054d 0x1c6c5858412814b 0x117c5b384ad0732) (w 0x29431a875e895b 0x6f434481348c6b 0x7c300864909e6 0x2f5411b823b0b76))) (q (q (w 0x1ec06480db01b2 0x18d4150890b0e37 0xa9c22f8b67076a 0x69c24380a5098e) (w 0x2440db82a88c6b 0x1b2c3438119043a 0x1c4407d82390476 0x2adc00b801f0032)) (q (w 0x12b420983b1077a 0xfbc06482190002 0x29426382a7034e 0x194c0ae81e48123) (w 0xbac173829f0d2a 0xeec383821d0a2e 0x1c7c11d83b5077a 0x2e2424580fb0472))))))) (q (q (q (q (q (q (w 0xe6400b801f0002 0x32420980910432 0x117c03d83ef0c6a 0x29426382a7034e) (w 0x2960a08b9e8123 0x57616e82d70361 0x1dc20d3c4dd160d 0x302c26840918122)) (q (w 0x8664a1876e83cb 0x104a153c1e50906 0xfbc3628aa30346 0x134c1d78b4e8347) (w 0x1fc421981150346 0x2441f781e5054e 0x134c02b837683cb 0x2d943cd42a781f6))) (q (q (w 0xfbc4068559060e 0x1a5c0d342a98f22 0x13b42f285c2834f 0x130c1c743778cb2) (w 0x2d441bb43bd897a 0xdde2098239046e 0x2443f880d71031 0x2db42db8c14895b)) (q (w 0xd541998b4b0a32 0x23743c585890022 0x5940b38627001e 0x12dc40382e102a6) (w 0x1b0421985c9045a 0x35c06d80d90d92 0xfbc25687870fe2 0x12b61f081e50122)))) (q (q (q (w 0x12b62568c490eb9 0xbdc3278a0f023d 0xccc14b801f0c5a 0x86c3e682370472) (w 0x1d1c4058167041a 0x1dec3cb826d16ee 0xfbc209889b00f6 0xa8438d411f85c2)) (q (w 0xcb400f8b04896f 0x86c3e6823906ee 0x104c403880b02ce 0x86c1bb45e587de) (w 0x6442b282650f96 0x3ec08887508323 0x6441bd805700ea 0x1f2a0c8c41305f2))) (q (q (w 0xbfc1bbc7cd1612 0x17940c887a7065a 0xc9c170811f096e 0x36c06c84130866) (w 0x313c44d87f101ae 0xfbc215840908b2 0x12b411780910ba6 0x18c40f2807b0ef6)) (q (w 0x154c3a240918ee2 0x2d3a08fcaf10b9a 0x64608a84d10346 0x1d120d1c22515e1) (w 0x7962ac8af10b9a 0x2e1c55183af070d 0x3b406384d31326 0x128c3f884ad8946))))) (q (q (q (q (w 0x12de1f7809110b6 0x1fc406b863b0509 0x12dc59984a30ebe 0x1d12142c75d0122) (w 0x2a8c27444b78ab2 0x1d9a316c4370bcb 0xa163af82850c8a 0x98a31ac5cd04b9)) (q (w 0x21a40b082dd1536 0x308a362c96915fa 0x143c38146c982ca 0x285414185f70b86) (w 0xa0e2ed861713ca 0x170a2fbca63033d 0x4c1b346cb9402 0x2e9a38dc3010826))) (q (q (w 0xc1c2bc471f8602 0x15e603d83ef081a 0x1d1e06080c70cb1 0x20042bcc57902ed) (w 0x30541f784e9094e 0x1daa406c0910bb6 0xbb225bc761096e 0x68c3b5481985fe)) (q (w 0xcc00780df11bb 0x3041f787471856 0x137425b494392d2 0x250c1c389f509b6) (w 0x129c1f78769018e 0x312419380910952 0x15e41c344b795fe 0x129c20988010732)))) (q (q (q (w 0x15e61f780910952 0x6ec4a1c1b505e9 0x289c1b5813301e6 0x103c1c38689072a) (w 0x1c543b487470c92 0x12dc06080c7065e 0x12a4253807b07de 0xa141f0809115fe)) (q (w 0x104c40c85788267 0xa141f784370266 0x12de1cc8b888267 0x4cc04880c70bc9) (w 0xc1c57f87688af3 0xfbc2bc84130bca 0x15e61f081330122 0x170c178827f0d71))) (q (q (w 0x137434b86150c1e 0x1da43b58bf305aa 0x10c403d83ef01da 0x12dc209460f81b2) (w 0x68c2bc860f1002 0x4cc06b8c4915fe 0x128c1f0828507de 0x4ce04884a9094e)) (q (w 0x10dc406835b01ed 0x1da21adc3ef0826 0x2c1c3d54579860e 0x1424283856509b6) (w 0x29414b86010ade 0x312457885790282 0x36c551871f044a 0xd6c06b843101b2)))))) (q (q (q (q (q (w 0xe1c17c807b0bb6 0x20041cc86eb0d3a 0x2f420984a9094e 0x128c5c4809107de) (w 0x12a425388010732 0x2441f780bd0826 0x4ce1f082850266 0x1f543ee88690149)) (q (w 0x141e0f1859086b7 0xfbc2ed847f0d95 0xe1c0638aa28af3 0x103c2ed8c1508fe) (w 0x2443f883ef0826 0x35c62488dc8c1f 0xfbc21987f1065a 0x183a30ac13307c2))) (q (q (w 0xfbc2198903076e 0x1ab427a460f8122 0xccc2fc84dd0cca 0x1dac1ab87690dd2) (w 0x2bfc0d180c70e8e 0xfc06b840b00f6 0x27c05e840f0866 0x31243f883ef0826)) (q (w 0x183c048861507c2 0x1c2a2fcc2850266 0x275a307c09f081a 0x2ebc28785c3014e) (w 0xedc307880108fe 0x1fbc4818c150582 0x10cc01f840b0bb6 0x24414287f107de)))) (q (q (q (w 0x13745a18c288c1f 0x2bfc46e87690666 0x312405e80d707de 0x1fc41f78433081a) (w 0x27c00e83570122 0x10cc01f840b07c2 0x24414287f107de 0x20ba34ec1330bf2)) (q (w 0x1f543ee835b0b0a 0x15d40e0435b8346 0x170c1118a030e56 0xba42f08b7f0a1e) (w 0x27145c482c105ce 0x641ad833301f6 0xfbc00b8307003e 0x1d641cc84790816))) (q (q (w 0x19942454019844a 0x19641ab86e90e22 0xfbc219803f0816 0x10cc00c83e08383) (w 0xe640e080d707de 0x1854307869d1002 0x24414281330fe2 0x1fc406c8c490bf2)) (q (w 0xaac58240198266 0x5c45941c187de 0x1a7400c80d90382 0x10cc01f86150bf2) (w 0xa1409987f107de 0x4ce575815c8033 0x279a00cc0190eb9 0xfbc2198191022a))))) (q (q (q (q (w 0x641f78ab28323 0xdcc11585f68383 0x15ac0b381e515e2 0xa160de82348447) (w 0xaae30c8ba305dd 0x170c10d8af10ed5 0x19144a4435b8e06 0x15d64da82ee8917)) (q (w 0xbfc38a821f0af1 0x305425383010c5a 0x622bcc3ef0bb6 0x5dc04884a30c0a) (w 0x176c60a83ef01ae 0x5de048840d094e 0x8ec0de801f186d 0xd6a2c2c2a10c02))) (q (q (w 0x10c45f185bf160e 0xc2c1768001003e 0xfbc25181770c0a 0x1adc36b869f0dd6) (w 0x103425384a9182a 0x7042bc85db09d2 0x226c03d80910032 0x9920bbc3ef0032)) (q (w 0x2c1c3cd81670266 0x7c5f1821b0b7e 0x10c42f280db0e36 0x1814176879901ae) (w 0x6403d83ef0b0a 0x1a7c34982f90946 0x305435b86d709d2 0x24425384a90bb6)))) (q (q (q (w 0x3240bb826d0382 0x128c25b41338032 0x70404884a9094e 0xfbc00c889b0266) (w 0x193c507413387c2 0x104c20780c30196 0xa0c2c282c282ef 0x1af4375868d0d9a)) (q (w 0x3054206847f141e 0xedc0bb81e30bb6 0xfbc219803f1206 0x30c065886682ef) (w 0x21242088b0f13ca 0x240c01f81e302ee 0x176c3f787f10866 0x64048807b07de))) (q (q (w 0x1ac45bf41778266 0x271436e82c11546 0xcb417f83010732 0xfbc2198091173a) (w 0x8ea141c1330fe2 0x2c1407d801f05ce 0xfbc0ef80d901e2 0x271401f8399081a)) (q (w 0xa0c26381df8732 0x10cc26380190122 0xa0e09987f107de 0x1d7c176c63b0edd) (w 0x7040bb828306b7 0xddc23d8aa48507 0x10cc5ce8327065a 0xe6418082ff07de)))))))) (q (q (q (q (q (q (q (w 0x10cc0c881de86ef 0x1f420c8c7f107de 0x18ec3ee41df96f6 0x1d43a544e98f36) (w 0xaa41538c3f0226 0xbe42e9842b0812 0xfbc219803f064e 0x307416142a78fe2)) (q (w 0x23bc2df821d11fa 0x2d3c3698b65003e 0x35c0f284e90666 0x77c23d8761007e) (w 0x1fc41f78433064e 0x2441bb81770322 0x4cc0e083990506 0x1d84153826d0032))) (q (q (w 0x11641cc840d00f6 0x11ec20485d30856 0x7041bb819103be 0x4cc0bb82830032) (w 0xf8400c843b0122 0x1ee0dd81348033 0x14a2048c39506c9 0x10ca099c557146a)) (q (w 0x5de1f787f1095a 0x78c0c8c1bf1375 0x77e241823e8383 0x79612488691009) (w 0x88c141cbab033d 0x7c41e381b10422 0x155c3fd87450bae 0x98411585cd04c6)))) (q (q (q (w 0x1d603a82ca8447 0x140a153c5990a4d 0x193c5d042a99656 0x140c0178b2a8597) (w 0xdcc0b143778a0a 0x89c40f43959606 0x1d22113c249049e 0x14402643e18226)) (q (w 0xccc2548432809b 0x15f41888508881b 0x12b611884f88877 0x1fec1e38a630505) (w 0x59c578811f0456 0xa0e1608574823f 0x14aa274c2f91321 0x59c11145758b12))) (q (q (w 0x4ce0b381328447 0x146a2bcc01f1301 0x11fc33d4585806e 0x13b42094599890e) (w 0x179643f857689db 0x9922fbc5fb099d 0x44407a45f985ba 0x4ce07281328bf7)) (q (w 0x59c3a28373033d 0x183e19a8b628c0b 0x104a2bac3270ae9 0x185611c8b05003e) (w 0xc316c48110e5 0x185630a84130822 0x8dc11c829f0269 0x18b6000862c8ccb))))) (q (q (q (q (w 0x104234ecbc30269 0xaca25bc413096e 0xfbc2098411060e 0x3ec0308aa28567) (w 0x18412046ad81ea 0xa9e15381b08d63 0x57413285cd0456 0x9f40dd86d88d73)) (q (w 0x1b4e1ec83688d97 0x2a4a111c2710445 0x44c56c46dd944a 0x1c5608988ba8e17) (w 0x1c6e25484a70e3d 0x104a0f7c1ef04c5 0x51c282474b89e2 0x2c2c37443198632))) (q (q (w 0x17de1f784110bee 0x1da43f8c53f0eb5 0x2036166825c9003 0x1ae240cc21f1609) (w 0x18ec3af481f81ae 0x160e188858290ff 0x281244dc5971579 0x87c11c48b38a6a)) (q (w 0x237631b876c9177 0x186c30b82bf1245 0x25264d781b091fb 0x2a522f5c5c50bd6) (w 0xbe44c049698a8e 0x17142ec86dc9323 0x1c660ae87188dbb 0x104a4ddc3d309a5)))) (q (q (q (w 0x185630a84110c5a 0x215a316c05b01f1 0x168449349c5822a 0x275e09282348b43) (w 0xa5405c8475080d 0x61205cc22b1112 0xac4cf447580be 0x279e1128ba8933f)) (q (w 0x10ea0d1c2690345 0x14d443e443b8aba 0x226e2a8889a90fb 0x18124d0c1b91341) (w 0x17243ac46058ab2 0x47e2a9811e8eb3 0x3c24fac53316b9 0x9a436240f18072))) (q (q (w 0x245e49089168d8b 0x992500c1111591 0xf1c6074a058b92 0x47e5c78b09023e) (w 0x11e417c8c070c15 0x130c2cf8086942b 0x289e0948238944b 0xde2486c90d06f1)) (q (w 0x5840cf4a3580ae 0x2bf4157886914c6 0x2a56434822694f3 0x1042559c7350eed) (w 0x14bc1f78831142a 0x6250ac8dd0032 0x14e43b548019002 0x1df256cc75b157b)))))) (q (q (q (q (q (w 0x2ace39a8ab30a7a 0x220a400c80111b9 0x1874064888385ce 0xebc1db84d30c2e) (w 0x2b7e1f784a310b6 0x17dc240847b175d 0x2b7c1f78435007e 0x17de1f784a310b6)) (q (w 0x216c37183b7118d 0x176443f83ef0946 0x160c1c746e38c16 0xe3a2c1c4e11136) (w 0x15ec58f4aef9136 0x16ec06486149607 0x2b7c2868b7f0c2e 0x641f784a310b6))) (q (q (w 0x21a42f58b028c2b 0x15ec28082f911f2 0x1e9a47cc4e1135e 0x17a43bd85830a86) (w 0x6cc0e48b030dc6 0x103c23c89690a16 0x15ec270850105f2 0xfbc00c852f1002)) (q (w 0x23020e4c8dd13c2 0x15ec27081c911f2 0x237400c852f1002 0x173412f41c987de) (w 0x1b8e29c875a8b07 0x237400c81c915b1 0xc9c48541c98c72 0x1f6429887de8ef7)))) (q (q (q (w 0x1e24298878a9003 0x10cc55181ca8f13 0xe641838c451216 0x324418841105f2) (w 0x14bc2e983ef0812 0x17dc3d380190a7a 0x72e00c853d0a16 0x162413282bd0c39)) (q (w 0x35c294852b0b9a 0x128c42d8435064e 0x14bc1f7878711f3 0x1f2a56cc1670032) (w 0x59c56c81cb11f2 0x17d400c852f07de 0x237443f89e10392 0x17dc3e641cb8c72))) (q (q (w 0x72c3c4853d0a62 0x237443f89e10032 0x1f2c29b86148bef 0x1e242fb80190faa) (w 0x21fc4f080190396 0x29920e5c63911ba 0xa5c17c823b0246 0x7241f78a150826)) (q (w 0x143421945f78af6 0x72c06485f68a1b 0xfbc47c41cb8eba 0x59c46e80190a5e) (w 0x17ec3a845f78392 0x1f2c29e87a700ea 0x21fc4f080190bee 0x35c0b3826911ba))))) (q (q (q (q (w 0x1d60e581c90346 0x2f454a877b02c5 0x9a40d180d700ea 0xaca03ac1cb0392) (w 0x216c26980f1075e 0x134406c848101f6 0xfbc08a883101ea 0x14c43b442b38946)) (q (w 0x6403a85f78ed6 0x2b40f5407591ba 0x2bfc434802f01aa 0x5045328269014a) (w 0x72c0e4840900ea 0x14f429887aa80eb 0x1ea429b87d481ab 0x18e403a40d581aa))) (q (q (w 0x185c335886280eb 0x2fc446341c98fea 0x17ee06c80f48397 0x4bc11d81310e75) (w 0x2c4c2308432825f 0x10d230ac6e70dd6 0x1854230875181b6 0x304c178477b8dd6)) (q (w 0x57e01b815e8f13 0x218e2488497071d 0x1560b7834700a9 0xc7c488802d0851) (w 0x1d662518758942b 0xf441af886b1549 0x22543a6486b80ca 0x189a3a6c0750f26)))) (q (q (q (w 0x1dc424d82e10b3e 0x1d7c1c7889509a2 0x18243a684970922 0xa644ce449788f2) (w 0x1b041788bb50caa 0xaf42e48759101e 0x1e3c32a87888b3f 0x1b0631482370f06)) (q (w 0x17242c0860b052e 0x1d360d9825f0436 0x1b044ef85bb04ad 0x1604305829705e2) (w 0x6cc3a682bd0b3e 0x307c2fa84970e32 0x35c06c80fb00c6 0x23742e9827901ea))) (q (q (w 0x95e4e6863b0eb6 0x1d9a24bc1f71345 0x95e12b85818c72 0x21322cfc0750ec5) (w 0x6c22a5c4e10a96 0x59c59d41e983d2 0x19ac16085e68d83 0x16e41fa87f5046e)) (q (w 0x23e42058b870b82 0x22543b845e78946 0x1d9a3a6c4790ece 0x268427b4759822a) (w 0x4542f387708f13 0x179e314876702ce 0x23e42dc83f50391 0x1e3c08a84a3170e))))))) (q (q (q (q (q (q (w 0x142c31485e70f0e 0x22e20e4c25702ce 0xaf42c4852b0ff6 0x23e42dc87f50c2e) (w 0x59c38985e78946 0x18e412b81c90f2e 0x2d44181882a8393 0x154c0e447138262)) (q (w 0x13e20e4c63b04ae 0x1a040804257802e 0x59c2a985e68203 0x203e10e82368f0f) (w 0x162415e86350a59 0x10e440987f5064e 0x250c11d452d886a 0x15544874635853e))) (q (q (w 0x22e62298ada9057 0xbc247cc31b071d 0xedc37d4943822a 0x1bee21c881312ca) (w 0x204c1db80391701 0x2fc06280ef0872 0xb045c649658946 0x2a941fa8b7f0426)) (q (w 0x134c5c38a6587a2 0x128c3af88fb0ec2 0x2ed256cc0bf018a 0x19540d9899d1826) (w 0x3e406b80db0e32 0x1d6c3af88fb0816 0x2b641aa89650946 0x1e1c05f80c50a16)))) (q (q (q (w 0x25962518a648e33 0x16043c382790e31 0x19344cc41c98392 0x2666079836a8e33) (w 0x722532c6d70619 0xe4c1b341c98c76 0x18b606d862c95b3 0x1d7252bc0db14ad)) (q (w 0x78c3fa41c98392 0x1bee37d8813086a 0x134a0e4c6370391 0x2fc2518bff12ca) (w 0xafc4ce4813818a 0x278256dc2f505e2 0xfd421a41c98392 0x10ca581c4a715bf))) (q (q (w 0x24ae3fa861d1256 0x4ac39288c90475 0x15745748ac29193 0x27ba574c57b062a) (w 0x1082582c23b043e 0x10ca589c49107fa 0x15040c34b1f8b7a 0x2a7c12e4b218256)) (q (w 0x2cae0eb89e8953f 0x1c8a369c0690da5 0x1b24007472385f2 0xfd443246c982ba) (w 0x2cee05680d290cb 0x231a5a1c49b0871 0x2d3e1fa85e10fce 0x4bc4d082311699))))) (q (q (q (q (w 0x18c5f849a185ea 0xd5e501835716bb 0x99246dc32d11b5 0xf6a5b1c2bd1536) (w 0x2d1437f86eb169e 0xbc42698b871826 0x128c17a81fb0402 0x6a60d486ce969f)) (q (w 0x2d9610d80d704bd 0x1f9c358c6b11441 0x312c46386ff0caa 0xb042f08115053e) (w 0xfd421a80d90426 0x2f3458287249443 0x18c5514b058256 0x2db6031824096d7))) (q (q (w 0x4b44c389d109f5 0x44c4ed8aa50606 0x13ee4ee84d1099e 0x72a4e8cb4509a5) (w 0x18520e5c7e706be 0x2d3c62582e50b0e 0x134c26882c10a7e 0x1d42fa84fa8b0f)) (q (w 0x1dc227dc75b0a7e 0x72e219853f0396 0x170c26e877b143d 0x2dfc24b858706ae) (w 0x72c3b8840b0426 0x14fc268846301b2 0xfd42198435007e 0x21fc31484fb11e6)))) (q (q (q (w 0x72e43f81150eb6 0x18a42698b450ee1 0x72e43f81150396 0x21fc0e58115170d) (w 0xd5e25187708397 0x27420e5c6290396 0x7ec46344fb8946 0x215c4b287e7123e)) (q (w 0x36408a84d309f6 0x1da22c3c4a3086a 0x141c30b41cb8396 0x16f461a84388a0f) (w 0x243230ac7e7065a 0x26b2479c3270862 0x2a8c0918a1100c6 0xc5450b85bd01b6))) (q (q (w 0x1a543d784330872 0x1c444e883d1075e 0x17d424689dd0e0e 0x1a565c384d300ea) (w 0x1d845c385870ee1 0x134434a83f508c6 0x2e1402b89d28b0f 0xc542ae850106f2)) (q (w 0xfd421983270b0e 0x11e4314857b0d2a 0x1d6c26983cf09a2 0x27822c3c87f0396) (w 0x4542c386958946 0xd745db458790fe 0x13442698b871716 0x13843b5435d89f6)))))) (q (q (q (q (q (w 0x14bc3b083150a02 0x161c3ad85430a72 0xe1a0e5c1cb0af6 0x1c24246458787aa) (w 0x1f9c30a83f50d2e 0x1a645f086ee8e0f 0x1f9c30a85b907ea 0x1af40f08a768e13)) (q (w 0xc32486c9f5129e 0x253e1b48365002e 0x259606280bf0cb1 0x26b62b2831506f1) (w 0x3e41fb80c50399 0x10e419a843501ea 0x5cc384877093c3 0x31451547098396))) (q (q (w 0x134421a80f507ea 0x1bf435849f5970e 0xb0c36686cf0c9a 0x36c06c85c3043a) (w 0x10d421981e30a1e 0xfd4231821316fe 0x1c243b889d11716 0x1d426984d1170e)) (q (w 0x1e0a358c6290bea 0x1e6a358c6b10c76 0x1ac635881c90c76 0x10e41e9803913e9) (w 0xf4e26989e101f2 0x16f41fa8a111715 0xe41fb891c8dfb 0x3d421a84390026)))) (q (q (q (w 0x15ec2da470981f2 0x7d44d087a90abe 0x162428782f50b86 0x84c5bf8a210582) (w 0x36c1e787af0816 0xf4c5c58463085e 0xccc2698b8702e6 0x118e26885f500ea)) (q (w 0x95e120813104ad 0x1b843998a1916e9 0x95e26e82570cb2 0x2bca120c2410ca9) (w 0x14242808195031a 0x1da42bd8315135a 0x35c1e784630ad6 0x36419380db04ae))) (q (q (w 0x72c0b9870707a6 0x1d426884d3170e 0x17d437e84330bea 0x13442698b8700ea) (w 0x95e35886290eba 0x134c435881301f5 0xb042c843d3970e 0x1cf45c5821316fe)) (q (w 0x1f7c27d83d30ef6 0x2e1c12b878b0c52 0x17d435884d309a2 0x95e34a81c900ea) (w 0x250c15e882f10d1 0x67a1e9c269052e 0x15c2d685b112da 0x4e44a280fb0c16))))) (q (q (q (q (w 0x2bf445f80bd019e 0x35c13489e707a6 0x21fc268870908f2 0x95c11781cb00ea) (w 0x1b1436a882688c7 0x16b631487a113ce 0x22fc06781390d91 0x279c54d83d315fa)) (q (w 0x118c25185ad04d2 0x95e4e682570396 0xf4e3cd85310f31 0x118e3cc853d0f21) (w 0x2dfa2d6c53d0ed1 0x2772286c3f50a1a 0x95a34ac4d1170e 0x14dc3d746b18bee))) (q (q (w 0x128c1ae46c58fbe 0x2e2c28687aa86bb 0x13442698b8706ba 0x1b1408a84a309f6) (w 0x95c03a85f50c52 0x62c132435d90fe 0x182a0c5c5cd0b06 0x1b162e28b851682)) (q (w 0x18a43ae84c70e9a 0xc5450b85010246 0x21fc12b852f06ba 0x6621aec6b10af6) (w 0xabc4348a6302c2 0xd741348141014a 0x95c29781cb0d62 0x68a1aec1c9055f)))) (q (q (q (w 0x116c2f786b19532 0x10922f7c9e704d2 0x2a541ca816306de 0x1ac41ff80cf14f2) (w 0xd742f789e704d2 0x14bc26385d30856 0x58e0e582af04ae 0x1d9a0e5c1230d89)) (q (w 0xdd20b1c63902c6 0x992024c37f0092 0x54c497425781ca 0xd7605f85fa855f) (w 0xd9a1b7c0651415 0xcd421c4395803a 0xfdc5b045ef81b6 0xcb45ac8bc88bf7))) (q (q (w 0x1b160ca837e8d63 0x1db212bc16f04ad 0x8bc0e446c982c6 0x1bf606889408393) (w 0x2622383c0c91389 0x14e428b47098152 0x1dee2cb895a8e9b 0x117228fc0e90a3d)) (q (w 0x1e2e222844707f6 0x70a409c0c910ad 0x6ac1c483e30b4a 0x12c424784d8904f) (w 0x29cc1d88b1e8963 0x21ae2b48b3c89b3 0x165c21e8921069d 0x2486293852904c2))))))))) (q (q (q (q (q (q (q (q (w 0x14ce17f85331439 0x24be3c981630f29 0x250607c8a4506d1 0x2fba417c26d105d) (w 0x3ec11b803500ca 0xd407d495b81ea 0x2686029826492db 0x1ac45281d7030d)) (q (w 0x172c21f49d18256 0x240c2ba843293c3 0x3e400980f48aeb 0x282e0fd8a5893eb) (w 0xa6c5c14a19822a 0xf5c1c34a1f8546 0x2abc50486a49443 0x275e15289d69457))) (q (q (w 0x171c2ec8a830881 0x296623e8386948b 0x104401a801712f9 0x298e07a80fb082a) (w 0x3e401b80390a35 0x643ca4a0d941a 0x29e6062823894ef 0x2a0e5cb821102b9)) (q (w 0x48c2dd82770a11 0x9de150823b046e 0x2a5603a81630f65 0x89e1398621044d) (w 0x49c45981b90301 0x9ce2bd8968824f 0x2bce1fa845f0865 0x2e6a048c3990121)))) (q (q (q (w 0xa4c2554afd873a 0x10a423c86068527 0x29a258fc2f909e6 0xed433d4a6994e6) (w 0xf241e58b2c9683 0xfcc20843cb8216 0xd425a2c0c3165b 0xa5c47143c38786)) (q (w 0x224a471c0bd0822 0xaf458048938192 0x2d860748afa969f 0x19541fa84a70ea1) (w 0x31406480bf0912 0xf9c41c47518e1e 0x304063865487cf 0x11e442084269073))) (q (q (w 0xfd4604843296eb 0xb4c027893096ef 0x1932027c22504ce 0x307452e42d3817e) (w 0x214c5e6464d89ba 0x19402e86b090a7 0xf5424284d48d63 0x1dee1a4877a94bb)) (q (w 0x236a5bdc3151581 0x2dec56148db8a76 0x2df6250843896f7 0x110c23683c511f1) (w 0x3e2465c3fb1196 0x25025c0c05d007a 0x6e417a4b8980d6 0x9b441d4b8b837e))))) (q (q (q (q (w 0x2e3660d84d09077 0x80a528c3ff14a1 0x195435780db0c56 0xbc40ec86a90d42) (w 0x150c5e34b9f85ea 0x13441d883da974f 0xe4c1864ba989aa 0x9dc27887d89757)) (q (w 0x20c429782f90476 0xa8406487e30032 0x2ede25d88f889e3 0x170c09683f710c9) (w 0x6d411d412d89f2 0x2c400744f9836e 0x199c26a4865805a 0x26c42214bc38906))) (q (q (w 0xfec40b89f30976 0x2406949b181d2 0x2aae1a68aaa9793 0x24ce48189330865) (w 0x2c422084730ba1 0x2d42e840b1815a 0x108c212846f1196 0x2d627083fb0162)) (q (w 0x23e4211c57d182d 0x17432748cb871e 0xe8c24c4be380ca 0x2fbe08a89b68747) (w 0x140a5f8c57f182d 0x744394985930a 0x103c208839317e7 0x103c5f9841097eb)))) (q (q (q (w 0xbee17d88fe97e7 0x186a3bdc5470ef5 0xedc1b245078a0e 0xede25283d10c2e) (w 0x23fe25283d1099d 0x9f42ff81c11205 0x7062ed87ef1092 0x301e063897d081d)) (q (w 0x302e11680e304c1 0x26b603883411359 0x176c0d289e51669 0x2b5442e8acc966b) (w 0x2b362af85b490bb 0x70256acc1d0c31 0x2f220e0c4d1022a 0x6dc1794bc9801a))) (q (q (w 0x2ae442e8a3c981f 0x2e9242ec3fb089a 0x3844e348239046 0x28344334c1b862e) (w 0xc8233cc4dd0cf2 0xb4a015c02b0752 0xebc26c42d3818a 0xa240e281e88753)) (q (w 0x155c58b886c83d3 0x136609f816704d2 0x13cc5dc8a6b1755 0x2bc2433c01f037a) (w 0x5c184486d81d2 0x10cc2de8c348613 0xf145214a6b8872 0xd1c4694a43869e)))))) (q (q (q (q (q (w 0x210e2028842868f 0x89412482550cb5 0x249c0f882648cb7 0x25641a741f182da) (w 0x14a41e38959871e 0x1014201800d09c2 0xa24129824895e3 0x2bbc1904249844a)) (q (w 0x90c2828503074e 0x2c27080b90fda 0x2dc20183ff0b8e 0x2bc4293400b880a) (w 0x1384059800b0492 0xf1c07189588017 0x34294852704ca 0x2c2e8828f0be2))) (q (q (w 0x2bba05bc4e1044a 0xddc2828503074e 0x33c05687ed048a 0x17c414780b70cb6) (w 0x2c2e882910516 0x6c2005c22509c2 0x2c270816d1522 0x6c41228af8816f)) (q (w 0x89405681f104c2 0x2e627080b70016 0x51428181d10499 0x2dc05c82a703a3) (w 0x2e11284e10016 0x9340d884071295 0xd3c1bb857f071a 0x240a383190a06)))) (q (q (q (w 0x1e042a187ae816f 0xd1c18c800e8173 0x128c0bb82b28487 0x5bc05b800e82ef) (w 0x13842938525124e 0x3a05bc00b044a 0x14140178377068e 0x894270814503a2)) (q (w 0x169c280402f8016 0x1744203838b0642 0x14a40288265051e 0x894270834702de) (w 0x2c00780b70016 0x140a0e8c02f0362 0x13840e881470b4e 0xc641a741d1816e))) (q (q (w 0x7c42948051001e 0x13840e8816d0b46 0x2de05b800b044a 0xff447c8899071d) (w 0x144132828f0ba2 0x6c41128523069e 0x2dc27089af1522 0x51c00741d18b2e)) (q (w 0x3a124c16f03e3 0x5bc12482899222 0x2c0e885290493 0xa220e8c0b709c2) (w 0x149a144c00f028e 0x2dc00584e10492 0x2dc12181d0816f 0xa2205bc00b09c2))))) (q (q (q (q (w 0x2afa0e8c4e10016 0xd34469424380d6 0x3c18e81068493 0x41c0f88504820f) (w 0x5b401781b1109e 0x2c11285290a4a 0x138405b824903a2 0xe3c4278948820f)) (q (w 0x3c0a38505063a 0x7440058225005e 0x41c1a484e10492 0x1004447400b816e) (w 0x2e2a3800a805f 0x2de0a282b50499 0xb3431081451329 0x746075893c820f))) (q (q (w 0x7c63dc80750f89 0x1092144c0290755 0x2182145c3fd1792 0x18640ed83bb08be) (w 0x29f41ce82ef0c36 0xa3e15088490bb6 0x8c54985cb0849 0xdec1f485a900ee)) (q (w 0x1de22a855106ea 0x19ea148c31517e1 0xbc430381d9072e 0xa9e5578a0905ea) (w 0x217a0c8c27d0321 0x212430082ab073a 0x176c301845f0bb6 0xace4af87ef0776)))) (q (q (q (w 0x189a177cc070829 0xc762ec85b7159e 0xecc2bb830306c9 0xe5c59343038dd6) (w 0x193a048c0911152 0x19ec18183b3185a 0x10e421983f507ee 0x1a945c187331206)) (q (w 0x240a181c6a90d56 0x147a1a3c7ef03c6 0xb3c417434f8966 0x47608e83e686ef) (w 0x22da083c2cf020d 0x130c1e542cf8a7a 0x49e29a8126874f 0x22ea1d5c32916f9))) (q (q (w 0x1ac35843cb817e 0x10162988a0c87cf 0x242a203c5310cf1 0x10441cc80f701e2) (w 0x9da212c83107de 0x14bc064851f9822 0x14bc28f45258032 0x207c485451f8032)) (q (w 0x642978b09064e 0x6622d1c13d02ce 0x13c43d0821504da 0x25d40b3878f0fca) (w 0x6429785d300ea 0x2bb22d1c5a30016 0x257c48582bd01ae 0x1ae22f8c3ef0bb6))))))) (q (q (q (q (q (q (w 0x242c17c80d715d6 0x59c00c852f1062 0x3134303cb09064e 0x2e3c19385890be2) (w 0x2c2d18b0902ce 0x5cc2a287290dea 0x13941aa801900ea 0x313425b45a38a16)) (q (w 0x3054386465b898e 0x12a45bf85db0be2 0x196c33cc3ef0866 0x1d42198b7f0952) (w 0x2c28584e507de 0x149c2c48915064e 0x196e00c852f09c2 0xa262be82890875))) (q (q (w 0x257a358c0750edd 0x242c5d180d7102a 0x170c5d7817f0436 0x400f80170a8a) (w 0x21cc39386f10e6e 0x6435b86ef0d7a 0x5fe2ed8c1507de 0x1a9c6188ba31805)) (q (w 0x170c05080c90f06 0x5fc37887371062 0x1afc37786bd0dd6 0x129c254864504f2) (w 0x1ac42ed8c151266 0x174c005865b02a6 0xd5400c852f07de 0x168c270850b09ca)))) (q (q (q (w 0x1516188842282ff 0x2842d1c8731061 0x9fc155465b8006 0x170c32d86a7110a) (w 0x1af437586f10e6e 0x27f213fc6ef0d7e 0x11fc6138bc514de 0x1e82155c3ef0706)) (q (w 0x18c43b844f189e2 0x1dd20bfc17f0d4f 0x142235fc79b0a72 0x13a60a08aff09d2) (w 0x13a414b856f031d 0x129c28644e9814a 0x2f457f8c4c8a1b 0x1bd420684b68deb))) (q (q (w 0x131c31887e50a1a 0x1f7429c877f07de 0x103603a801902fe 0x14bc27485250eb9) (w 0x641f7840d0d4e 0x149413f44b78ebe 0x176c60a84e50556 0x1afc37183ef1876)) (q (w 0x1a9c0bf8019096e 0x5fe322840d06aa 0x9fe0bf85f70031 0x20c407b82f91469) (w 0x242c19380190a5e 0x12de5518386881b 0x11fc5e28a710555 0x15cc60942ab8032))))) (q (q (q (q (w 0x13a62ed828f14fa 0x14365f98a5b1151 0x14963eb853f0efd 0x63c53e829b0d75) (w 0xaec61846bb8bb6 0x17f42bb81b9037a 0x1cac2e1865b0d76 0x283c35b86eb0de2)) (q (w 0x176c60a850d0f32 0x641f782ab1876 0x284053840c8a1b 0x1fc4286440d9862) (w 0xd5400c80750a4a 0x191413f850b02fe 0x242c19387448a4b 0x139c41880c7096e))) (q (q (w 0x1fcc61d85c309b6 0x176c00c852f07de 0x10345d1895e896f 0x1bac39b84e91826) (w 0x30ec1aa82ab0d7a 0x176c11087f307de 0xd54155850b096e 0x1d1c1838830881b)) (q (w 0x1d7a25bc0db1546 0x191413f83e5081a 0x103603a876f0a4a 0x1914206850d0fad) (w 0x142c0bf835500ea 0x1daa0bfc6a704fe 0x170a13fc7610a6e 0x504154440d8e1a)))) (q (q (q (w 0x17c2154c4e111da 0x2c245c783270b12 0x13a637a860689cf 0x1f9408f826d09e1) (w 0x13a208fc0750856 0x2e3c19385890cf2 0x139428580751612 0x18c40b485d3023e)) (q (w 0x1c0c273411f82fe 0x15d45ce84a70dd6 0x1e343c285db182a 0x5a4154811f0f1e) (w 0x14bc1f780750812 0x142c0bf86310032 0x1e4208fc4e50012 0x1dfa154c7750a86))) (q (q (w 0x1e12273c7ad0a86 0x2c3b944e98016 0x95a278c4e90a86 0x86c28f82a905a2) (w 0x142c208847f081a 0x30ec2ed8c1509ca 0x13c41f7807509ce 0x129c1c342a98032)) (q (w 0x2c2c286c73f0a0e 0x305461d84f10552 0xcc28583ef0bb6 0x1d40bf811f09ce) (w 0x6408f80b90032 0x25ba05cc63102fe 0x1e640d182bd051e 0x142c32280e504ae)))))) (q (q (q (q (q (w 0x14f4206821b1566 0x30ec2ed8c150a16 0x14bc1f78575094e 0x2acc0b4807512e2) (w 0x5fc00c863112d6 0x12dc485411f8172 0x47c3d48baf070e 0x30542ba8c3b094e)) (q (w 0x25c44b581690bb6 0x1d401980b91566 0x5fc00c852f07de 0x1d82019c50b0c62) (w 0x29c38f40b982fe 0xd6423f890b081a 0x30541f788310822 0x1d1c08fc0190a7a))) (q (q (w 0xfbc61d80b90a1a 0x1d44b885db182a 0x18c4285801912d6 0x36c485416982fe) (w 0x5a605c8169065e 0x109419780c909d1 0x5fc00280db1216 0x47a002c16909ca)) (q (w 0x47e1f78c3b0bb6 0x47c06486c109e1 0x1384285852f0856 0x140b480330032) (w 0x1e02002c0b902fe 0x2e42a180050d82 0x5fc00c852f0856 0x5a427080330c62)))) (q (q (q (w 0x2e64d5850c800b 0x5fc21586c109cd 0x64297816909c2 0x9fc03a80050066) (w 0x24fa002c01902fe 0x117c30140338356 0x1d43da411f8bba 0x20320bfc7c102d3)) (q (w 0x58c3db42a984ce 0xed44a3432f80ea 0xecc1d8890286b3 0x8ac61081b08767) (w 0x58c3b7440d8b9a 0x147225bc763084b 0xd9a273c1dd03c6 0xc92278c3691756))) (q (q (w 0x2a5a192c375074a 0x123c55443a58e36 0x169c313448f87fa 0x147e08987568a1b) (w 0x14960b386051241 0x6122bac1430341 0x2a345de45f180b6 0x982302c32d0946)) (q (w 0x14c450e4607844a 0x3d45b580fa8cb7 0x1aee25183468cf3 0xda235fcc050e7d) (w 0x1ce435e8be315b2 0x25e22c9c5930e6e 0x15541e046c18d6e 0x19e437083088783))))) (q (q (q (q (w 0xc2631689ef16be 0xbf617e89bd06d5 0x21322aac5990bfd 0x1b8e2e58ac1004a) (w 0x3a378c48317a5 0xaf454f46f5972e 0x295c32c47038fde 0x1c6e2508a3a8e1b)) (q (w 0x1ccc1c385771789 0x1ca65c5818e8e4f 0x176c45481910c05 0x7f62a181fc8323) (w 0x1d1e4248afd031d 0x614266808d07b9 0xcec01f804101f2 0x1cf437286f70a0e))) (q (q (w 0xebc37586ef0d6e 0x1ac4d38beb116a 0x14fc3f985db05fe 0xfb454286268677) (w 0x148c31343af8b8e 0xac0e94523888e 0x1cf62bf8acc8057 0x1dce07484c113e5)) (q (w 0x1472153c2a709a9 0xbcc28ec1d703b6 0x288c267477589ce 0x103412f4783890a) (w 0x1cc2ba478586ee 0x1e362be85b48aeb 0x104a3c7c9e1145d 0xf245eb47c592fa)))) (q (q (q (w 0x2036310875c8fe3 0x24721ccc3991189 0x178428344c98992 0xd0c227878e902b) (w 0x5a60b181688f1f 0x1e6240fc1151381 0x1d72417c75d0016 0xbe443e42b98572)) (q (w 0x213e0648b489063 0x217e03a8b330edd 0x2ee420a48738192 0x167e2cf8764910b) (w 0x29b2447c29d1391 0x1c8c214439b8736 0x2082391c4790bfa 0xd041ba48218926))) (q (q (w 0x226622589b08683 0x22d61c38ba11375 0x1d7245bc4bf1639 0x143b148bb84ce) (w 0x32432848c58eca 0x23b617c8ae691a7 0x114131490b8ade 0x114c4104915808e)) (q (w 0xe641f886709043 0x4ac2088921882a 0x22f43018651037e 0x26343ae41bf8bb6) (w 0x249e36682c28ca3 0x63c499c1bd0475 0x2d542bb493f854a 0x1d924a3c39707b6)))))))) (q (q (q (q (q (q (q (w 0x1d740e084a3131a 0x2f438587489293 0x99c0a689f10416 0x8144c3414d85a2) (w 0xc2436086b30226 0x17bc5f0812d0dd6 0x15cc3b58a0309ba 0xa5c310860103e6)) (q (w 0x1fbc2fd86bb029a 0x1d943ad87690a7e 0x176c112826705c6 0x252423e8483090a) (w 0x4b63ae898d05a2 0x3c11380df06ed 0x1b543b189671082 0xb0a0a6c22504ce))) (q (q (w 0x1bac3688731166a 0x1dac3f786bb17c2 0x4b4272800b0eca 0x11f424285db05c6) (w 0x2524241814d131a 0x128c3b2412d8eba 0x1dbc3ae898d025a 0x5362418762825b)) (q (w 0x1d9a0f9c4791671 0x18ec5fc8645025a 0x82e09588d2825b 0x1efa113c32f0f85) (w 0x5a43e04267952a 0xb0e2428bca82d3 0x1fbc184c6a1124d 0xdde0608a8a865f)))) (q (q (q (w 0x2b6a310c0c517b5 0x1954359c4971896 0x1b4605e89c48d83 0x9c42d5840d0a49) (w 0x10362708549135e 0x2c3ae821b15c5 0x2d3c12f45258246 0x149448b800f01be)) (q (w 0x175428085030062 0x15242708a930b4e 0x14963b7800b0eba 0x2ad422084730be5) (w 0x3841fc822d0806 0x1dc459887650492 0x140c4608031035a 0x14942b185a70a02))) (q (q (w 0x162400588cd0ede 0x11ce2a484e11526 0x11ca099c1330445 0x100c55a44738c6e) (w 0x138412483f9045a 0x2cc43ca44038a92 0xe2c2f984030a4b 0x23040188321035a)) (q (w 0x16242d385010a06 0x23343d085491526 0x18dc3cf800b09c2 0x10342b140318c82) (w 0x16242268524835b 0x18dc3cf85491526 0xc8627088cd0f42 0x9bc12480b507f1))))) (q (q (q (q (w 0x1404281831f1662 0x1e7c190892d0b4e 0x162401886371196 0x6b446687a10b2e) (w 0x11cc2a484e11526 0x95422140318c82 0x2c6c1a18401016b 0xe3c29284510ac2)) (q (w 0xc431b85450f3e 0x233432085970f42 0x15242708a930b12 0xa8415d403188e6) (w 0x9be2dd8a7c835b 0xc415dc63f0ecd 0x1d1421e81328063 0x9c412e82630b9a))) (q (q (w 0x4ce2ab8b3d02ce 0xc8606280bf0e19 0x25ec39080bd0e45 0xa8c35544038256) (w 0x9be1378236881b 0x10f6464847910a5 0xf441c383210cf1 0x13442698b8708fa)) (q (w 0x2f8c1d586ee8643 0x1d72221c0bf01de 0xb4461144738042 0x4cc5418a9a8a4b) (w 0x1526138875a8267 0x4ba2abc2a10879 0x158615082f10582 0x2fc32a8c131601)))) (q (q (q (w 0x45452b8561018a 0x2ccc3ca45618442 0x2d22b1cae50192 0x1c6205ac2bb0296) (w 0x1ac2a088a51702 0x175607d80bf018a 0xc0a2f9c12b00d6 0x2eca181c8c70652)) (q (w 0x2cc41108a750cd6 0x176c08a84970256 0x90435943298eba 0x295c07c89c5013e) (w 0x906035875d022a 0xd262cb83490a55 0x2a4c12485ab0de9 0x9c460582bb0a9e))) (q (q (w 0x3c18983c08b57 0x92444d838f0b52 0x153c2e584011526 0x11441a189190576) (w 0x175c05a852a8627 0xd140078a4d0b52 0x11441a189190626 0x153c0b785e68627)) (q (w 0xd16572847282df 0x237c3ad82bb0062 0x13640e8800e8783 0x9c40b38c0b044a) (w 0x21b42e685aa83a3 0x744572875c8803 0x1d941e088df0576 0x2284428883683a3)))))) (q (q (q (q (q (w 0x20f4150812b01d2 0x9c405a875d0eee 0xfec480844d04d6 0xc43d487a50f46) (w 0x2d60e888df0a9e 0x1ac08a812b0ba9 0x2b2c36888368783 0x11341fd80e91142)) (q (w 0x843ae83c10f6a 0x237c0e880310a16 0x8605a875b0576 0x1f043bc83c108e5) (w 0xaec018850b0042 0x88a010c0b511be 0x59c138854f0266 0x8413881670802))) (q (q (w 0xaec3c38021908a 0x176c2b0877c816b 0x237c0188241016a 0xaec010822f108a) (w 0x2d419487768267 0x142c11781330f52 0x8446f82bb0062 0x24f442040b5908a)) (q (w 0x231a099c225110e 0x88409980d70756 0x176c251850b0ed2 0x9ac2eb876108ae) (w 0x10ac42280b50eba 0x131c2a780310042 0x1d92010c8df0576 0x1d8c2418115047e)))) (q (q (q (w 0x9ac494882b0ede 0x8446f86370576 0x19543168b9e816b 0x4ba099c0c5017e) (w 0x4cc07d80f5006a 0x2c0416082bf1826 0x1ec43da81150442 0xa8426282a10bb6)) (q (w 0xc4189876f0bb6 0x237c31b82bb0a9e 0x4ce05a875d0042 0xd0c5558c1b00ed) (w 0x243c13884550576 0x8409987650a9e 0x5be15d816f03a3 0xaec0e8854f0bcd))) (q (q (w 0xa540e981b08447 0x1fe05782b700fe 0xe3c03f8ad70175 0xf7c1f485b30b5e) (w 0x2b5c257407f87fe 0x3c1ff84c70176 0x5bc1388077062e 0x18dc487825504a2)) (q (w 0x153c15d82230296 0x274c010813308aa 0x1b7403f837d00ae 0xc5c187814f001e) (w 0x94c12a825100ee 0x5bc111816d0296 0x190431b8031022a 0x9c422a80b511be))))) (q (q (q (q (w 0x842a78133121e 0x860e882bb0946 0x1dc2018c0e11021 0x1f4a010c62f0042) (w 0x127456f407790e6 0xfec226842080ff 0x2ee14b88e4816b 0x29f2099c33f1449)) (q (w 0x117c4ee414b90ea 0x71c040414f89a6 0xa4a040c0990126 0x1d43ca40938776) (w 0x17a455a40998f26 0x1adc532416d87fa 0xa94142860082df 0xc44362843a838f))) (q (q (w 0x1341a941d187c6 0x74e25084ce809b 0x2fca111cb750eb9 0xfbc60a85ff09de) (w 0x94e4bb875c8483 0x95603280c501ed 0x1052138c55115c1 0x13b4477428589e6)) (q (w 0xa5606485bf0b7a 0x13fa189c7291825 0x23dc3ae43178542 0xeae1618b308653) (w 0x3e2114c2290eb9 0x13421e0c0f50886 0x2d645f1440188fa 0x406080865e8887)))) (q (q (q (w 0xbd453e81b5188d 0x1d7222bc29f1716 0x91c3ae41398272 0x92e125875c848f) (w 0x1d7222fc7ed0eb9 0xac43ae426b84d6 0x936126875c8563 0x34a127c24f0eb9)) (q (w 0x33c3ae40d3845e 0x346068875c819f 0x1d72122c2450eb9 0x9a43ae413f827e) (w 0x896112875c84d3 0x1d720a0c1410eb9 0x51c3ae4145828a 0x9e61178278828f))) (q (q (w 0x5420a4c22f0291 0x8bc15b4151845e 0xad615a875c856f 0x1d7226cc8bf0eb9) (w 0x20143ae44ed910e 0x14ae434875c89df 0x1d720f5c1eb0eb9 0x26a43ae454f9272)) (q (w 0x16a6509875c8ac3 0x1d72191c3230eb9 0x21043ae45ab9006 0x17a64aa875c8bab) (w 0x2b02362ca4f0eb9 0x29243ae46d1845e 0x1bd657f875c8dbb 0x1d72386c8770eb9))))))) (q (q (q (q (q (w 0x279c3ae472196d2 0x1ca64bf875c8e47 0x1d723a2c9450eb9 0x8bc478417582ea) (w 0x68e0d1875c8eef 0x1d720f2c1e50eb9 0xc643ae40a5814a 0x1df6529875c8633)) (q (w 0x1d723c3c22f1675 0x20943ae47ed94a2 0xa611780289007 0x1d72027c04f0eb9) (w 0x41c3ae400b8016 0xa261178288820f 0xa2a05bc0b70eb9 0x8bc5e4428b845e))) (q (q (w 0x1bf637e875c900b 0x1d72154c2a90eb9 0x8bc37146078c0e 0x1d7642a875c8dc7) (w 0x2d42117c22f16f5 0x23aa183c307106a 0x1eda408c017002a 0x1fba412c7b90042)) (q (w 0x24e2ed86190126 0x20ae1d9835906d1 0x15e606585790475 0x8ea41bcab10525) (w 0x314513483d824a 0x209403a87c29083 0x14162a7850490a3 0x2bf2206c29b0819)))) (q (q (q (w 0x153e424818f023e 0x3b43278b870ddd 0x18f44974855818a 0x1f1a434c42b152a) (w 0x21b63dd87d1069e 0x1e5a434c8690edd 0x122e16082ed0916 0x1e6243ac00b08e5)) (q (w 0x843ce853d1196 0x221e462876c90ef 0x1402452c1251371 0xc46188857d0aba) (w 0x14ec45fcb530ca9 0x3ec06280bf0d66 0xe742bb48c180d6 0xa843018a7d0aef))) (q (q (w 0x265c35587331193 0x4544608125092e 0x19ac33d48c18bb6 0x233614988fc9197) (w 0x142246fc05b030d 0x98a477c5650282 0x4ac2bb48f182ba 0x15de0d28a75181a)) (q (w 0x13247bc97d17b1 0x1d22026c4d5021e 0xfa43b3890f9762 0xc541ba83cf07ca) (w 0x2ad21bac4790aba 0xff42378ac310ca 0xd4c2a585450932 0xdd421581631452))))) (q (q (w 0x209c0a443e5898e 0x2284458849904da 0x14242e6802d0f0e 0x1834454856f0a02) (w 0x9dc3af84c708f2 0x1dbc2ae8b25017a 0x2fe418a833d10c6 0x218c3b782770ebe)) (w 0x2f419e855d062a 0x865964a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123703179010133),(3,220453289377796),(5,15504023604),(12,66527433515093),(16,2040039),(20,92370050850869),(21,584371778990724007074964283556),(23,1139534965237276850),(24,8523368657784919367812),(25,138551351550127),(29,69826370846779),(36,8560262142083443753095),(38,4665503918902459210591946941366352),(39,140200685658164),(42,127007083077767),(55,9150449856153273024662),(58,16979255381),(59,9371954865036054929461),(61,10773348932546904498180),(63,53332421566486),(64,62871669612198455084646532),(66,1004420927289540672),(67,8781650092015966797969),(69,468430992672219143),(71,3099287204209620992004),(72,4686036001855420047430),(73,38388006891177951707627582),(76,1139528367697559616),(77,7674638251220450508936),(81,1751951388109856789),(82,125906699231284),(88,68312389455026564260602003),(90,1121517267924459716),(91,9335083923479846879284),(92,15053115177380602298444),(93,851249055560015940),(103,117107988783156),(104,117107988668468),(105,81923415244853),(106,1035953272043544681),(112,14429642884),(120,3689691127350883926025),(128,145691330953243),(131,125907034955828),(141,10805051408),(142,1013430876867469457),(143,68725852823612),(147,463926289976598566),(150,106110992842804),(151,30527775292244086690578438),(153,1148544912465666193),(156,95119098552372),(159,92919806599220),(160,125905424130100),(162,125905692565556),(163,125905155432500),(164,774711505958502453),(165,37782916828106973918961700),(166,116556621946973),(167,307038449625372706996845379616),(168,1026915284114505781),(174,1564844),(175,1324114368627269641),(177,139102516093015),(180,1139536064412590180),(182,9335092958719735668914),(183,30226466282644251840389124),(186,7084297404314439647284),(187,572010484829167681),(188,563007134804353069),(191,1139536064413335652),(196,8707894634869595381927),(197,1022421580360491158),(199,69827377856572),(200,38388006873149258003284014),(209,127004935634996),(211,118478567708927282362253318),(212,175375997321260),(214,562996687028002852),(223,314474552304933305401481699348),(224,4686035998008270356532),(225,1071984268623061157),(227,563017027187785773),(228,139103723774005),(229,626468994877572400713565511733),(230,21762140573662811898560516),(232,70126147119324484051869865),(233,436899747228942415),(239,4686035998007800537120),(242,58035486826498557083811892),(244,12819341489),(245,101166815035444),(247,1076464776895651990),(248,1139547059529613432),(249,8449568167941815566429),(254,544979540276461609),(255,35738154803217),(261,454914145603985449),(265,69825498669118),(268,17113776192),(272,563017030409134125),(273,7859258839083149664308),(274,1466420),(275,1139537163924217958),(276,12013690932),(279,4706086069875033720002935811768373),(286,999887088206897294),(287,572010485164728352),(288,20771662148106172882500494251151392837),(289,544975691784421417),(290,101715899752500),(291,846777896962129972),(292,1044962122311327879),(293,828760198978109492),(294,846774597487591476),(295,846777896022474804),(297,846777896961876020),(298,40135731363845),(299,127006345150599),(307,1139533865389334624),(308,12416524340),(309,16711622708),(311,4612172442925298786324),(312,1071983719337238694),(313,139103724937380),(314,40134926139414),(315,70126147029208501911461908),(316,1116998273120665653),(319,126457259958377),(321,572024227247915055),(322,4021845122214286106644),(324,567043036587551853609265463349),(325,8080646798915438436405),(326,119859586490514),(327,4686036000755103023157),(328,1040457422299799725),(329,3542202753600629358668),(330,55531981676597),(339,309514329667076999896604573728),(340,869292596161462324),(341,4612231004015917965384),(342,972895731106103391),(343,896308142047813730),(344,106115557072948),(345,4686036000755103023164),(346,139100905906228),(347,138551351550005),(348,9408969986663806828596),(349,2039904),(353,314474553005990655443782287404),(355,174830805057599),(356,4501460462632102674469),(357,29319956398883712532529156),(358,12953575596),(359,4464566976134219612168),(361,216057591799814),(362,495453140528439366),(364,17114325164),(365,140203706269883),(374,1581180),(375,3394583758416938303494),(381,436895898602676297),(382,4612154448319139618824),(385,95044101807840116536703393396551173586330705983815724),(387,454910295165534213),(388,288265014660677676),(392,125909249663177),(393,122106193817057960648998944),(395,563000535318700052),(396,8560320698774203703348),(398,77077212210552893074104390),(400,309514329740850462642976137248),(401,8412688192242478899252),(402,574473095154568256077478568134),(404,136901949571124),(407,38388006882156456922431532),(413,2576175541247353122954442047037481),(414,1031442526463713481),(416,70125667467950870096281735),(418,68913383840948738905874473),(419,69827377741871),(420,1044962121573064870),(421,8191322758109539254407),(423,15101255893),(427,139644487065687),(428,69827377619015),(429,1015872),(430,47832312840211),(438,66498779337646440900501652),(439,468429891483254789),(442,8449604200038175154374),(443,247613700334972262161370365956),(448,563000534983155748),(451,224306412503116),(458,3837251568588701106181),(460,68727664648261),(461,4021840607618468773892),(463,118210252128422),(465,1135030266232520913),(466,314467903028457981456219783174),(467,9408807865323961450646),(468,468430991934496847),(469,314474552710815726467239329836),(471,9408911450314413629510),(473,69827377635407),(475,38387896246746154290192452),(476,38387453479846891496267846),(478,17114587340),(479,968384434159108228),(480,240187571662380885019734573078),(481,1035942826683719814),(485,3557064723),(489,8486529200182671515712),(491,563003284902903825),(496,9664471073),(498,4645219034023450142628002162024535),(499,3837386691975114727433),(508,108312969494662),(512,563003286044237856),(513,4381527874628413211676686955225129),(514,4464575992131244785671),(515,2454426608217461897916756739112964),(517,69825297129531),(518,1842040971433844782),(529,127008962617540),(530,117106310848599),(541,125907840344228),(542,534854476883333206077973372969),(545,1787985682753986569),(555,562985691106353184),(559,104465953898548),(561,8412616123098266935360),(563,37782953708079374922121269),(569,1026874047126208553),(570,3837251556495415623687),(581,572025328839942191),(582,12839492372788973043793),(583,1031448024424554697),(586,1139534415213011140),(587,571992889958408224),(598,31435797993673398306627605),(599,76170591758970140204089492),(600,8302021240249244057760),(603,68177841807444),(610,563017030140862524),(612,257516917532217056534332588038),(620,103366442385460),(623,213861857525859),(627,468430990793498671),(628,1040457421426327604),(630,101165137297460),(631,76169411045734638318420020),(632,802216581217963555740656402436),(636,29140346839060),(637,572010484829118496),(639,563000534983155732),(642,70126147029240944149037108),(643,13503588686185123004494),(646,1148555359839568062),(654,468430990793383983),(655,1134986279256858657),(656,4649007398023202455628),(657,5172633488774476053746941877870742),(658,106115221471367),(661,139100905914420),(662,69822255232231323395088406),(665,486445391383535689),(674,127008962617545),(676,16711622696),(677,1040457422299799716),(679,38388006891180700352495676),(682,309521886043722883689045409836),(683,534854476883333206078308917289),(688,106115623993396),(689,7896071223402130219061),(694,136903694819497),(698,70126147051758943091368069),(699,13429792686745225437225),(700,46733271146501),(704,2072672),(705,124807321944214),(706,3837386691973973352455),(707,15052980062794308763721),(713,2555858464184223903072915336577042),(716,37782363340203724858834988),(719,16980295892),(720,1148545463832322223),(721,2028463815869511285277479353352196),(724,139101174267956),(725,7969952822025367101492),(726,125352446599241),(746,117107988676660),(754,4021840609816753848364),(755,8560329672983143260247),(756,136901949448244),(757,1139548710005170348),(759,56631157776391),(760,468400752277372935),(761,3763590694734844469280),(763,126459139006569),(764,97868280283286),(765,6308945939),(770,55615273643698656868229193),(771,101166211055668),(775,31133160660864922755940356),(776,4685972948162437439538),(778,88859885128365020432375848),(783,1148549311787319474),(784,3320765255823652986886),(785,454903698095939622),(789,17593662578695),(790,47831507533831),(794,292763115857379348),(804,213856219611140),(805,46732801212424),(806,3837386693622905561120),(807,218254266122244),(808,14429986868),(809,213858904293420),(810,222652312633348),(811,3318039),(812,224851335888900),(813,544994935452770372),(814,2140029502325107515398),(816,3318025),(817,1842007436194955310),(818,722987208486467894123423760388),(819,68725181653069),(820,68725651152941),(821,572024229395554336),(822,3252501),(823,1148545463832068262),(824,4021840617514677665836),(825,3350805),(826,37782953708079925550268453),(827,3252503),(828,1842020079102066708),(829,3320765255823988736044),(830,990910129817329812),(831,572010484829044787),(832,3219739),(833,4612176961917619044372),(834,5922721126019523290836145675747332),(835,3350817),(837,3219749),(838,3252517),(839,68726725025851),(841,3350821),(842,37480279499791652702765088),(844,3252519),(845,3285287),(846,30225285519868054475153412),(847,3350823),(848,216057927548972),(849,1787960941393371154),(850,217707194990636),(851,1843326),(852,222105241501740),(853,224854020571180),(854,1842020078497988625),(856,8322211925),(857,14905541204447678767136),(858,3350833),(859,213861052039244),(860,1044962118687047830),(861,572025878663061551),(862,216060075294796),(863,1652882090032988199),(864,314456416978594864539795243012),(865,2662705),(866,140202162454580),(867,722988418703555085364703068164),(868,139104865656919),(869,4575080795294830805029),(872,70126147096801535897665589),(873,468427692459999249),(874,12953395335),(876,4575080794195117850668),(877,3252549),(878,968391031362986036),(879,3318085),(881,4706086068968265568331063597539381),(882,3252551),(883,3318087),(885,222657145061452),(886,14757823148216879308818),(887,217709342736460),(888,563003285574426692),(889,224307217989731),(890,125905423990836),(893,38387158331941711673212932),(894,8449568153646620778548),(895,3318097),(897,3732404112113899876093355274985545),(898,3763397025106856566790),(899,3579051196404516429865),(900,387355199229968388),(901,53329065574417),(902,101166076821556),(903,3318109),(905,3837377671029682503685),(906,53329065590801),(907,3318111),(908,257522357292554423749882986500),(909,436896997912944672),(910,3219821),(911,27203967239142594794635270),(912,66498779337646440899985460),(913,117109330845748),(914,3837377668281373466665),(915,123315045737117300424278060),(916,455599717853449881056681992244),(918,138542827675701),(922,1026930674324283433),(925,18135842856281024290144260),(926,8781681617761436278953),(928,18135842856281025699545094),(929,1031448024021803144),(930,9335183005970116821044),(931,38388006891177951573426236),(933,3874271165776117669908),(934,4464607518428148318249),(936,1002769818758124531896023425045),(940,15032918049),(942,136904768684084),(953,140202162692297),(954,3837386676580475330592),(955,5704687637),(957,127008962699471),(958,101158559678472),(961,563017030140936269),(962,8449478084953011200150),(963,83023128199221),(964,2515276312909971341079932716826660),(965,74961665957369358910537878),(966,8781695140107338227888),(967,71939646596775861007605961),(994,25692551701197325070286852),(1011,463922444504809545),(1012,463924093772251215),(1013,46732801212438),(1014,972894630654926900),(1015,69827377741886),(1016,126457260597391),(1017,68726255427661),(1018,69825297276990),(1019,46733271195701),(1020,463922444504735766),(1021,1071984270166614182),(1022,51682885394454),(1023,1130524467246309524),(1024,9371981942711529709673),(1025,959370087072161844),(1026,10000326709),(1027,140200081932438),(1028,3837377681477190885412),(1029,140200082030742),(1030,106115557081140),(1031,32989308690452),(1032,382835106726879237),(1033,382846104058011680),(1034,13503588675189469831246),(1035,1139528917520589001),(1036,2028451434957481429006789376000004),(1037,68725651497020),(1038,2875675),(1039,103910358917182),(1040,1013427027905683604),(1041,1148555358832640172),(1042,116556286443604),(1043,76775349870719781553152165),(1044,32946549349750620708782124),(1045,4686036001855554265096),(1046,105015844151461),(1047,1040437073750261812),(1048,887265758219247657),(1049,4685972947612547407904),(1050,46733808001044),(1051,29017724939481407440912404),(1052,222656809050118),(1053,905329639316308104),(1054,270245117720600596),(1055,454896551270359060),(1056,29140413915141),(1057,1017935026518900883),(1058,2039932),(1059,137454121820307),(1060,69827377725500),(1061,572025878327337013),(1062,8560320698775009566884),(1063,563003285440004149),(1064,9335088446873300566118),(1065,4612140932571314167849),(1066,1967626491485306554722645574828038),(1067,40134926139412),(1068,45633759518740),(1069,572010484829143110),(1070,1121518367771648213),(1071,53332153114644),(1072,4095636601008770613294),(1073,139103053717710),(1074,4665521252178998397212907386183733),(1075,490938544308133925),(1076,4575337518617277923392),(1077,16711876777),(1078,1134975282261442644),(1079,631416522428970897253002395718),(1080,8191210135129613820046),(1081,53332153114677),(1082,1040384846008320041),(1083,571994192466255506777087483968),(1084,441397847553171506),(1085,1040437078246555688),(1086,463926291520200745),(1087,2072640),(1088,81919790981188),(1089,4538191810746502094868),(1090,110016271425549869557055508),(1091,136354543091924),(1092,137454121795771),(1093,3837377660034230853670),(1094,12013912236),(1095,68725651234869),(1096,563000536660975669),(1097,454910296507981865),(1098,572010485164728385),(1099,8412616123095850721344),(1100,139102651064521),(1101,127008761307337),(1102,140204578291884),(1103,562985691106377760),(1105,10133700616),(1106,4021858611570007154696),(1107,1071986469257216049),(1108,69827377856604),(1109,67626139820052),(1110,454914145604149268),(1111,468412297619251205),(1112,118210453504178),(1113,486445391383175204),(1114,1010278759292085874705953980433),(1115,118211594543302),(1116,8449622216635707891860),(1117,12953526324),(1118,563009333223923732),(1119,122407576622641839549333508),(1120,2576175535807113129690769245249577),(1121,906210194384796718875747663942),(1122,123709421158521),(1123,38387896237737305700835372),(1124,110016861820443816769265708),(1125,2576168106353119658521862110281760),(1126,21103969142101850619400032097747345452),(1127,68726725247027),(1128,855785095948501142),(1129,50583239565348),(1130,1148555359436914878),(1131,468414496642506790),(1132,69823804956923239918264470),(1133,463918595274473513),(1134,2072696),(1135,468400752277356551),(1136,2039934),(1137,851262251578654805),(1138,563003285440069692),(1139,140204511707358),(1140,1139538264443338916),(1141,382843355278901268),(1142,1062977070776754213),(1143,8707894637619649519668),(1144,101166613840022),(1145,574467049787510283661124100128),(1146,1837528578062385196),(1147,250089580487348015605687042052),(1148,1031444175731146949),(1149,12885696545),(1150,314473646016437503046470606892),(1151,572010485164662857),(1152,1121523864994226360),(1153,69827377872990),(1154,1126004373065261210),(1155,1148555359906652350),(1156,140203706245310),(1157,1044961014946766885),(1158,311992023466418580665611681865),(1159,79171347513424),(1160,8560320698775009263749),(1161,4058752127208035762198),(1162,104465953792135),(1164,118761685827731),(1165,3837377677628094578708),(1166,3099287203109908037636),(1167,468400752277233669),(1168,20771662158012111122200733704765407252),(1169,38387490413869084560539692),(1170,3837386689776091471910),(1173,69823804758733514997424190),(1175,9335016377178527531072),(1176,1148524020201046182),(1177,490925348289355796),(1178,1035937873579024425),(1179,463918595878494230),(1181,127008962560166),(1183,572025875709927444),(1184,549710364953614057677974142984),(1185,53330676531260),(1187,32946918298147842523758608),(1190,544992186539229222),(1191,802216581217963559589350285382),(1192,463918596079820822),(1193,14228299911),(1195,1139534415213011092),(1197,3173168776439746789396),(1198,1148544912062988454),(1199,69827377872958),(1200,1130533264211607716),(1201,14647106647829904506884),(1202,224853684822022),(1204,129757876101284),(1206,17593729712135),(1209,9664208929),(1210,140203236565161),(1213,4612172464368527310884),(1216,382843355748802580),(1217,31131979875570177766735876),(1218,584377824689863829335480598569),(1219,468429889805295621),(1220,387322213545590788),(1221,257517522770011703888121495556),(1223,68726724984883),(1224,887255859863134228),(1225,572010485097603104),(1227,572025876515348512),(1228,3837283095438514462741),(1229,4575067281746565644332),(1230,1819489987478298665),(1231,13221855373),(1232,896320791397974151),(1233,571992890025566240),(1234,122609976590540),(1235,454910296977907753),(1238,69218862422775455957721223),(1239,127558852821167),(1241,118210855485512),(1242,69827176046639),(1243,563003285440167968),(1246,563007134804615245),(1247,567488191557648428),(1249,436895898267099168),(1250,436889300391763988),(1251,1040449725718405270),(1253,3837314625581896466439),(1254,16979337249),(1255,1148548762098712766),(1256,3837377671029682724905),(1258,3542180230654153293840),(1259,562979093835259945),(1260,999917329072046230),(1261,3320778767723590647824),(1263,8456732736),(1265,4575283472122610548780),(1266,69825297096763),(1268,2361444477154332344336),(1269,1040453574143418569),(1270,140203236565190),(1273,999917329072070806),(1274,2147663877),(1275,314465183056012789434441646124),(1276,688378080897443153892555792402),(1277,990910129817288852),(1279,46731995906053),(1280,40136536653841),(1281,2324523968508660645906),(1282,138001461330070),(1283,563007134804648013),(1284,68725651284027),(1285,562985690569449504),(1288,3837386691975785865248),(1290,70126147164368727669645445),(1291,1139536613296603300),(1292,563003284097703977),(1293,468430992873914404),(1295,314474552415622775944287592494),(1296,123315045723609250320875537),(1300,138553499295951),(1301,14610384306913283522592),(1302,96114288681857373589422126),(1304,1148544913740849353),(1305,1824027674583752780),(1307,887266306096152584),(1308,1783495277937418316),(1310,1121517267924459668),(1311,563003286044188704),(1312,140202162454706),(1313,77078245336349749439611014),(1314,9261238420729274294334),(1315,70126220933327874010955926),(1317,972895731106570441),(1322,3837359659931050475552),(1323,47833655017479),(1324,15053106167432971141196),(1326,563003284903239712),(1327,3837386691975651647561),(1328,4612154448320548937801),(1329,3394583758416938008596),(1331,807168341448901064183173947460),(1332,3837386691974577856580),(1333,88859885128365020432351272),(1337,468430992672694351),(1338,68723436593188),(1339,7896071221203576725568),(1340,29140413874181),(1341,5172564151737207253092909745405990),(1342,563017030878896181),(1343,101166210342935),(1344,1035950524204638342),(1347,569517707998579934010404946054),(1348,69521204589670402100478086),(1351,455600322464023716252833472585),(1356,10134634628),(1357,1237124),(1358,972895731307823254),(1360,8486358059002610696360),(1361,224855966539780),(1362,28413077566733106960474116),(1363,1031445275377049801),(1366,563003285842878496),(1367,563000535318634528),(1368,52232909922324),(1370,1126026915805282482),(1371,1567320846489067599),(1372,990910679573217413),(1373,53330676203540),(1374,126451958226985),(1377,8449581680390569533588),(1378,70126220946839223790018693),(1379,8707908163812835532964),(1380,40134322061329),(1381,972895731106570390),(1384,999917878962176135),(1385,999917878962151559),(1386,38387896273771601955930159),(1390,8449581680389965119635),(1394,563003285440045109),(1396,9335083944373252595860),(1397,125907236135081),(1399,1040455773367926985),(1401,51133398310982),(1402,1139548160517439581),(1403,8781713156154913759408),(1405,140199679279254),(1408,563003284097843253),(1409,69825095983126),(1410,2109620688057955812204622354128902),(1411,88859885128367218314510342),(1412,127008962560169),(1414,2535603286540910613948541442342918),(1415,563017029805056045),(1416,563000534513369133),(1417,1139531116745236676),(1418,106115221569702),(1420,101166815166614),(1422,122060220809414),(1423,534854477731978009061391564837),(1424,3726571094802407170056),(1425,1148544913942175945),(1426,1031442526463664276),(1428,27204004159657838140555282),(1429,2361444477154198085648),(1430,50583239294995),(1431,1130525566757953686),(1432,572025879535558743),(1435,423386198426525717),(1436,8449599694789079015572),(1439,563003285440184340),(1440,28715308972093318854197292),(1441,122601385541654),(1442,50583239565331),(1443,53330676514864),(1445,544996034964398118),(1446,544994935452770340),(1449,468430988847120391),(1451,5839044627),(1452,56630687899667),(1453,4058752127208774099017),(1454,3837377666631099293701),(1456,140202162405542),(1457,97867676024895),(1458,104465953087511),(1459,4649011904371877331020),(1462,29139809861637),(1463,563017029335531597),(1464,10773348927599706152964),(1465,4685936918815998287894),(1467,563009333156831302),(1468,140200082030758),(1471,69826371084375),(1473,38386900045993434027507756),(1474,1022438075987951764),(1475,53332622811168),(1476,549710364953614057677974216736),(1477,59927746158624),(1478,123314012683421475182051360),(1480,4058752127206894723113),(1481,122060287959187),(1482,454892702778335252),(1484,14227513365),(1485,3542193746401240399948),(1486,572004986935435337),(1490,1148555359906676908),(1491,544975690307805220),(1492,101553347930352102320373776),(1493,11953940565911451246596),(1494,140203236565158),(1495,30830929165428868883472390),(1497,4095636594410358423596),(1498,53330676531248),(1499,8449613206687674122437),(1500,1639370194458026028),(1501,1842007985816510510),(1502,4685936917166730846270),(1503,31131795439656287464644612),(1504,110016861721360227189096492),(1505,563003285440143392),(1506,68726725238869),(1507,468414496642506788),(1510,454896551270432809),(1511,4058752127208505663561),(1512,572010485164728400),(1514,46733808074805),(1518,4612172457768235868181),(1519,572024229798330447),(1520,572024229798355023),(1521,218257957208073),(1522,454910296508039221),(1523,2535558722512147150374194114510852),(1524,68725584339012),(1525,563005484866117705),(1526,572013783632502857),(1527,563003285440168001),(1530,247615816471723975772302065736),(1531,2662693),(1533,4464575992130506661895),(1534,10810242428942808555524),(1535,3837359658831538552840),(1536,180754056774254434498985984009),(1537,69826370871355),(1540,68726725271643),(1542,68726724976693),(1543,292768064733552672),(1545,1819524072808636460),(1547,129757876101316),(1548,554003234286264358),(1550,468430992672546863),(1551,47831507435527),(1554,69827377356839),(1555,68725584339004),(1557,15089900570890291265540),(1559,97867676172414),(1564,441403896880578610),(1565,572025877991931983),(1566,563009333223759925),(1573,1819489987679658030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5440b8b13071d 0xd0c432433d867a 0xf961ba83e50eca 0x135c08448658ece) (w 0x22862708aee89af 0x2b7405780ad09ad 0xd4c1e48a81001e 0x219424784931142)) (q (w 0x1b8c56140af86ea 0x2bc18a80730046 0x2be2ae88650e86 0xf94057834f0ecd) (w 0xf962d78508815f 0xc54011802d06fe 0x1102249cb250aba 0xfec59284930f0e))) (q (q (w 0x209c0e881488927 0x10ec2ae862f0bae 0x10ec1bf80250eda 0x124c23684990746) (w 0xc541a78343067a 0x74605783750aba 0xcf61c4854506a5 0x28a2057c0af0ed9)) (q (w 0x841a9863f0c6e 0x2be1ba81d1015e 0x1c418887430931 0x2b0c574822f0b96) (w 0x2bc00488050516 0x34a057c55d062a 0x10a42e583ff142a 0x157418a80af0842)))) (q (q (q (w 0x3c1ef89ac815f 0xc541ff838f0da2 0xf7c1a041d18aba 0x1fb4007422f871e) (w 0x122145c315015e 0x16aa117c22f07c6 0xa2a1a0c3190b96 0x2bc1a08315045e)) (q (w 0x1343b3422f8aba 0x11e4247838d079e 0x2b44270804908e2 0x1fb42ae8341001e) (w 0xc54057842108da 0x422026c22f07fa 0x11402180fb021e 0x2f4026837b00ae))) (q (q (w 0x1084238846d1586 0xd04117800f07fa 0xc542ae80af0fda 0x10c2d785008087) (w 0x1fb41a0800f0092 0x10e2ae8315015e 0x1d22024c3e907c1 0x2f43ad80fb00ce)) (q (w 0x12423c83fd1672 0xe3c1e783e9121e 0x2c22024c3df07c6 0x136024804306e2) (w 0x2f43aa893f0585 0x11e42698b850226 0x1d945e884a31662 0x15742d7850114ea))))) (q (q (q (q (w 0xc541f483cf0896 0x5040918043009a 0x2f40f9404d8092 0xc5415082770702) (w 0x2be319875e80cf 0x504091855d00ce 0x13602687710092 0xf920f9c3570ec9)) (q (w 0x13618a855d009a 0x147c0b181130e9d 0x23bc0e58500845f 0x157418a857b142e) (w 0xf3c26a84790ede 0xfa4026822f0092 0xe3a024c0430896 0x1243b3404d87fa))) (q (q (w 0x114c1f183df009a 0x114c3b340498086 0xf145d241cb8086 0x241a117c59b06f2) (w 0x114132428b8b4e 0x6c21a0c379008e 0x130c1e682db0112 0x1444d040898b36)) (q (w 0x15fc0a2850880a3 0xef416c850c85b7 0xff40e843578f02 0x208c15b890483a3) (w 0x17b423684710c66 0x2a6c3c242b785b2 0x1574166826d0aea 0xdc610a831515d6)))) (q (q (q (w 0x112c1bac1630ec9 0x64c12e437b8086 0x16416541898312 0x27d426883b113b6) (w 0x1fc1e584d501f2 0xe3c1c8876511f6 0x62c2da80d70b36 0x191c16c82b70312)) (q (w 0x140428485cd0246 0x114c225855d06aa 0xc5457584790092 0x11541b881cb06f6) (w 0x11bc24c40598086 0x8d4396875e8313 0x62427e85d10436 0x1642be84170246))) (q (q (w 0x10c229837b06e2 0x8bc1b980888313 0x64e2e282b7071e 0x64c47d81f309a1) (w 0x62442684790896 0xdc41bd80590afa 0x10c2ae831515d6 0x2e9202cc1cb0092)) (q (w 0xadc1c7859b0986 0x11e445487710b8a 0x14242b7857f0ede 0xc5421d8a17109a) (w 0x114c51441898aba 0x96446c41938086 0x13842f38ab504a2 0xe3c1a9846f0eca)))))) (q (q (q (q (q (w 0x105c0e587710326 0xc540128379067a 0x10c22580490aba 0x1640c481490012) (w 0x1dfc38a87568327 0x16c406b809b0bfe 0x1764280825f0ade 0x189c4e782790b92)) (q (w 0xe3c1e383c50c66 0xcf40c982d9056e 0x524004802506f2 0x124225855d062a) (w 0x10c22a84790396 0xa602c81890052 0x18cc31282791541 0x26c51485a48137))) (q (q (w 0x15fc0e185010b9a 0xc5401481ab0522 0x115402484530aba 0xdd402c81890086) (w 0x229a014c0430896 0x54c28c81810b12 0x14e454d815d00de 0x48c0a3877909b6)) (q (w 0x285c0b182270a02 0x4b437a86470af6 0x115422583550016 0x10c20d804908a6) (w 0xc542ae802905b6 0x126c479831c80b3 0x1dac3ad84d10a72 0x1be23c85ff11f6)))) (q (q (q (w 0xec41cb849d0ce1 0x45426a84d1155e 0x1dbc037875f08f2 0xb6c16c84e50eca) (w 0x112c00583150aba 0xd54096841b0dea 0x16431481cb0052 0x1d7a014c0430092)) (q (w 0x37c43840598daa 0xd4c0078a810792 0x166170897500b2 0x2a041e4811b0479) (w 0x1441c7870b001e 0x17142e6828b06ae 0x5242a5884d0a12 0x157418a827700b2))) (q (q (w 0x10c05e81cb0896 0x1dba02cc2e10c1a 0x16602c806f8c52 0x12f423b81031045) (w 0x2241c741038bda 0x1064081804900b2 0x2a6202cc0290086 0x10ec144818b015a)) (q (w 0x12418a80590622 0x273a02cc2e10052 0xde41c78a810b36 0x8c2a5843b109a) (w 0x40c02c8009005a 0x124225855d062a 0xb8402184190052 0x173404d81c28047))))) (q (q (q (q (w 0xa442bf85010a12 0x157418a81ab15d6 0x8c024804308aa 0x16602883408047) (w 0xc9c044c67f0471 0x634478409b8eca 0x2b404d8379032a 0x10c22580bd0092)) (q (w 0x72c01187710246 0xc54280857f0292 0x3c2ae884d005a 0x26e2ae884d005a) (w 0x1f1c033883b0f29 0x1c41bc83270112 0x15fc0a4809b02ca 0x48c01687710af6))) (q (q (w 0x157418a884d0a02 0x106405e81cb0092 0x19e021844b0046 0x226021844b0ec9) (w 0x35c0e1818b0291 0x186c3fe8589057a 0x16ec04484a30c2e 0x2f4024855d0472)) (q (w 0x1dc4016812300ce 0xeaa016c1cb0046 0x1dc43b588a9127e 0x57402c4089981a) (w 0x2243b24059801e 0x285c284856f0ede 0x8c03384e1005a 0x112c2ae8315017a)))) (q (q (q (w 0x1aaa011c1cb0086 0xa941c382c31722 0x63c29c847d090a 0x1f0c3bc8c0d1152) (w 0x2e943b8885b0f8e 0xde41938a81078e 0xeb444d8009004a 0x50c2b7857b0afe)) (q (w 0x171c1f6804d03a2 0x2ce442685010622 0x157418a8023170a 0x72c02480430896) (w 0xffc02c40238052 0x1245c28b390632 0xc542ae82db0052 0x162012c023044a))) (q (q (w 0x89401280cf01a2 0xc54024802305b6 0x11543b640238aba 0x9ba011c0430046) (w 0x18b44b240258542 0x11f435e40298cf2 0x10e18982f0805b 0x2e2024c5db0605)) (q (w 0xe432c40598cc6 0x6e44cb88ca80cf 0xa0c17a848508fa 0xa844248a7d022a) (w 0x127c20040898bb6 0x2b614c880e8137 0x2e633d85991035 0x40e064868311a5))))))) (q (q (q (q (q (q (w 0x140c17c812311d5 0xbc20a3c0c90a02 0x75c60c4149981e 0x16344af4189936a) (w 0x63660986a90317 0x30f409a869311e9 0x13142dc838105f6 0xc5c06582a109ca)) (q (w 0x6562dd8b108327 0x64e15084c50326 0x6e620a839314c5 0x23920e1c8810499) (w 0x120c1508c3d08ce 0x7ce065830683a3 0x11d2117c5fd0829 0x104167423d8a86))) (q (q (w 0x2db43604037806e 0x275436d894e84a3 0x12a41dc42598dde 0x304a137c3b30b16) (w 0x5ac2fc42778442 0x15443c7416b81d6 0xa2e34785548513 0x19a052c0a50eb5)) (q (w 0x4e1b583650026 0x1dba033c4831179 0x1d43e44291829a 0x18c07d40758f7a) (w 0xb3e5a98250856f 0xbee06e800300d9 0x10c20689b51345 0xf5c04d86eb070e)))) (q (q (q (w 0x1d6a021c5db022e 0x8543ad41178342 0x5060a0875a8343 0x134210ac5ad0ec1) (w 0x1ac2181c9c30a42 0x14e400c43078de2 0xc4e2b4875a8623 0x52a0cec19d0eb5)) (q (w 0x9f401d414b8256 0xafc0fd86aa8077 0x125c5dd82f105ea 0xc561dd8bb284fb) (w 0x89412980331541 0x45431887668633 0x25c41684d8863b 0x42425a838f00fa))) (q (q (w 0x574072800d051a 0x982006c08305ae 0x341c58081008e 0x20c0728009044a) (w 0x7140e780968013 0x25cc04183eb0012 0x117c0ae8759021e 0x1c8c007400981ca)) (q (w 0x117c07480df118a 0x37c18c800e801b 0xb8c2fa800d08be 0x60417482b2808f) (w 0x94c12582970246 0x14fc462800f0baa 0x1da407480df02a6 0x142c005845f04ba))))) (q (q (q (q (w 0x894006875b008e 0xc743b880090eb2 0x1d940b188c4801b 0x11c074845e808f) (w 0x363ac800d0ede 0x113c29f891b0ec1 0x5145c9875b0ed2 0x2f400781230272)) (q (w 0x14ac0f2825309b2 0xa243b0407d844a 0x142c00587690676 0x206215875b02e2) (w 0x15ac1498beb0ec1 0x15bc3b485b50fe6 0xfac2c6828b0e7a 0x2040d1820f0ed6))) (q (q (w 0x257c3f785890776 0x1d8c03e876f0bb6 0x10ac259834f0c0e 0x6cc16e82bd05c6) (w 0x1754277407d82ba 0x1f2023c8c5008e 0x1dc4006804701d2 0xc74171822512e6)) (q (w 0x260048759022a 0x24006c63f0ed9 0x6f42f240098eb2 0x1d8417482bf178e) (w 0x11e4243811d0126 0x63c4248c270506 0x11e21585db12e6 0xa2c2f283830955)))) (q (q (q (w 0x1fbc38b858d0b16 0xa8c173818d0c32 0x10ac2ed80470536 0x30435140478a72) (w 0xfc455886a50b86 0x18643f780930b1a 0x1f62ed829b05ce 0x233408e8a5f0ec1)) (q (w 0x2124613847911fa 0x13743f9822100fa 0x176c4b98539008e 0x154419240478856) (w 0x1d844d9811d089e 0x1dac00587690676 0xd3c3b183eb008e 0x454134875b0856))) (q (q (w 0xc743b889730eb2 0x11e004826b0eda 0x12d419f8597010d 0x17542588821071e) (w 0x1561f5805508a6 0x102c02482e7031d 0x235a024c7ef068e 0xbac50f861903c2)) (q (w 0x124254854f05ce 0x1543b0806b05fa 0x23144b98115021e 0x1d6c29f8759000a) (w 0x2c3b4822104d2 0x1db402387650ed6 0x1dc42ed800904d6 0xe6432d4049863a)))))) (q (q (q (q (q (w 0x287c2a740558ae2 0x18643f7858d0b16 0x17ec327407d8bb6 0xafc5c186a5130e) (w 0x15403e82c105d2 0x14e42ed8bfb0442 0xb9c57988488103 0x244137807d04b2)) (q (w 0x1da40e58761065a 0x1402485390102 0x1d6c0238765118a 0x4443ac811504d2) (w 0x9ac3b6831d0ee2 0x18e43b740098012 0x263ac8009008f 0x1002024c9610c15))) (q (q (w 0x1134435407d823e 0x26c4fb40818eb6 0x11542b640838cd6 0x218c21340878eb6) (w 0x15ac3ad4097817a 0x4262ea87628137 0x214208ec4bf15a5 0x1ac425b418d844e)) (q (w 0x7160ef86b08347 0xaa20e5c54113a1 0x2cc05841cf844a 0x2ce15586b08163) (w 0x230a0c4c1db0311 0x176c14141df8a62 0x83e199826e83cb 0x204212cc53d05f9)))) (q (q (q (w 0x1374202426f818e 0xa26201843c8507 0x1d6a106c20d0eb5 0x4ec3ad42118422) (w 0x4e609c875a8277 0x1d6a103c2070eb5 0x15343ad428b8abe 0xaa62b2875a851b)) (q (w 0x1d6a155c5530eb5 0x9b43ad42d78ab2 0x85e10b875a84db 0x1d6a104c2090eb5) (w 0x4fc3ad407180e2 0x9a6134875a827f 0x1d6a0b0c1610eb5 0x4f43ad416782ce))) (q (q (w 0x50e0a1875a827b 0x1d6a039c0730eb5 0x6643ad416582ca 0x65e0cb875a8333) (w 0x1d6a0cfc19f0eb5 0x5cc0b8419b8336 0x1e60b9807882e3 0x1ac20b9c17304f1)) (q (w 0x41c2b042418482 0xa94452818e820f 0xb760b3852884f3 0x22b217ec58d15a9) (w 0x120c40488e50466 0x8bc5ea42ff85fe 0x8be064810309e6 0x2c8453a803d17cd))))) (q (q (q (q (w 0x1ac09586230396 0x59c13682628633 0x17f427b431d85a2 0xc9611c823b0b7e) (w 0x61c0c181791655 0x2c142e089ca82f3 0x24fc184433b846a 0xcfe22a843c867b)) (q (w 0x193c4ce85771455 0x1ccc3a080bf0caa 0xa84014862d16da 0x80c24288b48683) (w 0x193c32c86af1456 0x4bc06280bf05a6 0x76408a82a100fa 0x47c153407d9602))) (q (q (w 0x28aa153c4d50762 0xd4e141864d0c9e 0x77c1fa8c2b0e7d 0xd5e5ac832d121a) (w 0xd960b382ab0335 0x4f40cd4217842e 0x170440c436b8422 0x97409d82cc86e3)) (q (w 0x3a166c26d033a 0x160c131884702ca 0x2cb432a43738a92 0x84408b437b9072) (w 0x84410481b086ff 0x59c13689308413 0xe2e37084f08713 0x10ac0e481630319)))) (q (q (q (w 0xaf42e6892a831b 0x14b406b826304c2 0x6c09a438d82ce 0xa7410e8a75046e) (w 0x98a1d1c68b0d42 0x1c621d5c16501d6 0x3dc10f8bbf007a 0x1ac0958b950e26)) (q (w 0xfc07b43ad8c46 0x14fc2ab40398072 0xee65438a9c807f 0x13840a1c1431221) (w 0x8ac16643c5851a 0x83410381510362 0xb5c0b3819f033a 0x81e1fd83b882a3))) (q (q (w 0xdfa106c1610361 0xe4c4ea42cd8626 0xee60a0870c85af 0x67e0b382ab033d) (w 0x203a1e4c53f1115 0xed421a43cd853a 0xb040c543b5886e 0x240c60e8b408317)) (q (w 0x1374491861905aa 0x128c2f743df8bb6 0x20340b081ce87c3 0x4ec0cd41cf8562) (w 0xac61a8878a8337 0x14221f1c63d0f25 0x25321f2c28b0282 0x29a417780370662)))))))) (q (q (q (q (q (q (q (w 0x225c3cc84dd140e 0xd5a01bc7910a6e 0x29841b783690752 0x137429b832d07ce) (w 0xb5435f81de85df 0x210455241df929a 0xb563f385c107ea 0xdbe09e857f12d1)) (q (w 0x13621f3c13d0a05 0x14415843eb8272 0x239c22285cf078e 0xac626082e10882) (w 0x9a40b280eb0c0d 0x9a415a83ea81d7 0x1e940c987c0856b 0x64e00c848303a2))) (q (q (w 0x1ec20e8ca770f25 0x1a3439741938326 0xbe405d43c7826a 0xa2c0a08505049e) (w 0x130459782b08177 0x1dba158c5d301d2 0x174c22e82b10326 0x1b120c9c6290032)) (q (w 0xd4c1cd42b184d2 0x2fa45e280c1018e 0x2945f587c086a7 0xec41538303052e) (w 0x45451f8bef0906 0x64c15887a50ede 0x9fc30680190c52 0xa9e2308c388327)))) (q (q (q (w 0x10520c9c1930ec5 0x32446980671216 0x238c05d43038906 0x2ee2418269014a) (w 0x120c01b828b0606 0x1e4c3cd86290f3e 0xb1201bc7670326 0xf1c46441938352)) (q (w 0xb160f0865c8353 0xde3198631006d 0x1ba1e3cbfd0cc9 0x8bc3cc43eb95ca) (w 0x86424188bd0606 0x1d9c04d83eb0192 0x7c1e34303806e 0xf1e20884130902))) (q (q (w 0x13cc1858bf70269 0x8ec4c08487037a 0xa8444880250af2 0x18c418143f18192) (w 0xf342f280248607 0x177c0d48a7487fb 0xf5c1fe80c5137e 0x7641d186af0406)) (q (w 0x45422b8b4705e2 0xc0c3b143a38542 0x99c1f887d08607 0xa0c19b8b0684cf) (w 0xc0c158433789ba 0x6e41a985208563 0x28fc1d88667155e 0xdfe09c837e86a7))))) (q (q (q (q (w 0x2fba1f8c0171435 0x454037848306a6 0xac40e887c30f7e 0x6401b83550c1a) (w 0xbe42e681c286a7 0x221a0e1c5090a06 0xd4e2e983530562 0x3ec0fa8057022d)) (q (w 0xee414b80bd05ea 0xffe1348141014a 0x14bc18185f70012 0x2ec1e9440386a6) (w 0x100c04c87970f3e 0x221c15883530606 0x65a04cc5d30562 0xffa05dc25b03d2))) (q (q (w 0xdf20cbc0090136 0x4fc19381170b66 0x3e4007851b00ae 0x35c07280df02a6) (w 0x1164170880b04ba 0x137413482250ba6 0x26c00487b50a62 0x1edc1588631032e)) (q (w 0xdc18180990f26 0x8dc5b280f4806f 0xde31980368133 0x1e443cc82ff0f3d) (w 0x3963a583c681bf 0x65e01b81671759 0x16540b387fb16c1 0xac601b825b8556)))) (q (q (q (w 0x640cb853d0f95 0xac41f587a70f7e 0x1bc5728266832f 0x65e158819706aa) (w 0x65c3cb88730f29 0x19a0cbc6310562 0x18cc0cb42678192 0x1c4039800e832f)) (q (w 0x9a40b38b7880e3 0xdc0cb82ff844a 0x273c06d8b42832f 0xbc422b82bd00fa) (w 0x4543dd889f0542 0x149c0e487b5064e 0x59c3c98bad0cde 0xaac2ca87b30c66))) (q (q (w 0x65c15887b1006e 0xde01b82ff0c62 0x6ac16f81ef1749 0x65e0ac823c80fb) (w 0x6ae11c88ed0829 0x5c20f7c08b1311 0x177c262423d83da 0x173c29142b1853a)) (q (w 0x290407485c9100e 0xc0e095839a85bf 0xc2a025c04b0479 0x87c2098b950902) (w 0xc06183f3168a 0x32c45788ea8187 0xc2c20940cb8252 0x1e9c59187ca847b)))))) (q (q (q (q (q (w 0xd4e1f587668617 0x1c9c0ee86930d09 0xa8c5e183b1137e 0x27fc4db8a3f09ca) (w 0x28241a28b47022a 0xdc30680190906 0xec655e803686fb 0xc1c42f8bc306ed)) (q (w 0xec443a89ff0c5a 0x241be85430a7e 0xd4e1a9803700de 0x14fc3e6800b0f95) (w 0xd4c3b343778a72 0x49460e819286a7 0xdf630183810b6e 0x6042de8233167d))) (q (q (w 0xa940c98983183a 0x2d1406582b106fa 0x2c8c3c841938906 0x1e6c1bec6330f32) (w 0x14e42a1853f025a 0x61c0ee815e8763 0x22120afc12b1116 0x213c13380c9054a)) (q (w 0x1c74241819302be 0xb1c367869b0d9a 0x1bc01b860d06a6 0x14fc1be876a82bf) (w 0x57c0c3c5390a86 0x4da0afc353006e 0x61453d81bb00c6 0x1e6c27281530302)))) (q (q (q (w 0x21443a847302ea 0xdc306863301d2 0x57c1d881938856 0x183416386cd0d16) (w 0x120c1a982bd006e 0x20bc3cd415f80de 0x150c29f8873025a 0x57c3b280190a72)) (q (w 0x57e3b38353006e 0x2392163c6290fb9 0x19a1a9c4831782 0x10521bec483110a) (w 0x19a1d8c8af123e 0x1792033c483050a 0xa163018601090e 0x1d9a0afc63102bd))) (q (q (w 0x146a0afc15f176a 0x16e42de839901e2 0x29ec1198411082a 0x260c1e48181030a) (w 0x120c5a280cb0562 0x54c2f8837a8197 0x3a40c981750d22 0xdc30680cb0762)) (q (w 0x15bc4c240cb8906 0x37c2ff8547175a 0x21d424185f5006e 0x23544e785d91462) (w 0x1e5c065879b0b2a 0x57c10c8019006e 0x1d9417084c10c66 0xa941c040cb8032))))) (q (q (q (q (w 0xdc09282190906 0x6040dd8a7a81bf 0x2143cd817502a6 0x1834319887501d2) (w 0x86406f8483006e 0x57c00c87650ece 0x21631882e10196 0x4b2065c187006d)) (q (w 0x14e43e6879b10e6 0x32c3b280370a86 0x23542ec824081bf 0xc9c219849b0942) (w 0x1e64241830713da 0xfbc35886330f2e 0x14fc2a180b305c2 0x37c0658765006e))) (q (q (w 0x18c4042815f0167 0x32e4098036810b 0x13545d483d10e4d 0x1cac1a982eb1786) (w 0x1aa432986ab0dfe 0x1d9c0afc4831412 0x80427281f703f6 0x5d60378085006e)) (q (w 0x194c39580c906f9 0x120c44780850cd2 0x8cc0788182830f 0x16f459f8b6f081e) (w 0x2d1428c8c190a3a 0x1dac0ed81d70906 0xdc0428187109e 0x5d60ba80ae81e3)))) (q (q (q (w 0x16fc10e83050f11 0x61e0958bcd0e4a 0x30c32a8b53058d 0x4ac0f981150196) (w 0x61c5dd86e11896 0x1da4042803703ee 0x6401b876708e6 0x641a240c382ea)) (q (w 0x5d401b80c30ece 0xdc10580f08187 0x6401b84730906 0x5d406182190ece) (w 0x18a40af87dc8187 0x1f3410081f703f6 0x30c29c853f01be 0x57a061c085006e))) (q (q (w 0x120c334820103ee 0x17b4211838e8197 0xe3c1e7878c81bf 0x3c624d84b9099e) (w 0x37c1c7857f15ed 0x168446a85ed113a 0x120c2a3877b01e2 0x2140fa80c30b2a)) (q (w 0x64037876505c2 0x120c105876881bf 0x11cc06f803700de 0x1d9c00c803701be) (w 0x37c29f80ca81bf 0x2cc0378037010a 0x6b4358406f81be 0xc2c3cb87bf06ee))))))) (q (q (q (q (q (q (w 0x14fc0be806f0c66 0xdc06180df0a86 0x1d7a01bc631010a 0xdc3b1406f8c8a) (w 0x282c0fb8340806f 0xcea042c115168e 0x39c1a540b38256 0xd7c45189d88187)) (q (w 0x1a460040cb864e 0x23c065839480d3 0x102407c80fb1282 0xd9a06fc03707f6) (w 0x53c26a40e797c6 0x8a442184ae81e3 0x138c1df85d50e42 0x8c36e8ad1087e))) (q (q (w 0x18a41fd844b029f 0xdc01185f682bf 0x50c070417584fe 0x58441189cf140a) (w 0x50e14581af0b3a 0x162430f84db0a2d 0x22740d886270456 0xdc1fd82d90286)) (q (w 0x6943388c0c8287 0x50c2bf83e682fb 0x136c26e87d70516 0xb8431487dd10de) (w 0xfec0748b1d064e 0x21bc3b54143806e 0x303400d81a909d6 0x26fc53a83cd0bbe)))) (q (q (q (w 0xbd417881d908ae 0x43c170860d0542 0x46c36987608037 0x1fc408583270036) (w 0xb8401b83fb163a 0x1dcc3b3814301d2 0x5d400dc25b006e 0xaf45808766821f)) (q (w 0x149c3b78463139e 0x18cc4f58167175a 0x6c297810f0b2a 0x38200dc0370c52) (w 0x1754276824b027e 0x6c0758269044a 0x6e01b834f006e 0x1724029807d02e1))) (q (q (w 0x3a458e8a41100e 0x6c2e9817307f6 0xb8416f4053806e 0x174c00d817300a6) (w 0x2dc45a940538c66 0x1b843248693032e 0x90c00e830d0dae 0xf5407c80cb013e)) (q (w 0x13943ee88571712 0x11cc03588750012 0x10ac2a186290f3e 0x6c01b83fb0812) (w 0x1f431487ac80fb 0x57a03ec63300a6 0x14c01b807d13d6 0x33433986e080fb))))) (q (q (q (q (w 0x27c065800109e2 0x215c5c4827501be 0x112c4f5814e8197 0x2406540cd87f6) (w 0x150c01b83fb0812 0x10ac23984e500d6 0x46c1d340cb8036 0xc9c02883510da6)) (q (w 0xfec074844705c2 0x10ac43a8543044a 0x33401b801b0196 0x14c01b807d0bea) (w 0x1f42fa80cd0ec2 0x6e3b38053006e 0x6e00d834f006d 0x6a029c8f913f5))) (q (q (w 0xa843af401b8982 0x2f8c03d83ca80fb 0x129451c88f70d1a 0x1f1203dc05d04de) (w 0x32e26983d106c2 0x256a066c2d10755 0x3ec4e1842b00f6 0x270c3b880cb0192)) (q (w 0x2e6407d806500ba 0x1ee3b087630036 0x32e30b88830c39 0x98c2e781671511) (w 0xb4445880cd01d2 0x174c47d845d04da 0x1b6203dc07b098e 0x16dc3a6403b8076)))) (q (q (q (w 0x3365f0858b0656 0x17e02f81590305 0x1ec148870710fd 0x43e383807a81bf) (w 0x43c3bb81bf06b5 0x1ec3b880df11fe 0x179206fc7610036 0x8e2087c9d7179a)) (q (w 0xcf20a1c2370d96 0xc341db414f879a 0x1cc409486710dbe 0xa742bb8a75179a) (w 0x176c0d2821d181a 0x8320afc47d090a 0x97c13181b30456 0x61e04580dc82eb))) (q (q (w 0x64e252858b0c39 0x2c61c784e30161 0x81c5658817154e 0xfec3c3880501a6) (w 0x6fe2a48900835b 0x2040ebc62f0f79 0x23f20edc76d0906 0x8ac0b081b10366)) (q (w 0x2c0415e825f04c6 0x5d460941f38bb6 0x28cc1788175857a 0xa842a480e903e6) (w 0x209408a847d090a 0x120c3b681db0102 0x76e31787e48103 0x15fc09e802b0a11)))))) (q (q (q (q (q (w 0x15c166402b8422 0x3c0d880fb0276 0x98c116822b02c2 0x45415e83ab04be) (w 0x57446841f38a92 0xac29987d68417 0x278c33d81d50416 0x64c0568297053e)) (q (w 0x152407481f305e2 0x45401087dd0626 0x12043dd80c90f5a 0xc4c0df87bb08f6) (w 0x21c148419383b6 0x23743b680810326 0x1ea429a843c8103 0x2f447c89c50f56))) (q (q (w 0x113451e84bf0976 0x84150885d016a 0x64c24181d68327 0x2fc16741bf88f2) (w 0x6fc460812b01f6 0x20943d1853b00d6 0x204241876d0326 0x26920c9c11508f2)) (q (w 0x217405a830f1496 0x64c148845107f6 0x64e23c876d0bea 0x51a0dfc4bf176d) (w 0x75627085470af6 0x76e3b680210ed5 0x7ce3dd88310169 0x113451e8ab90359)))) (q (q (q (w 0x81a0d6c02107f6 0x2ae401188050f0e 0x1f5c1fd844d147a 0x83601086370f76) (w 0x7cc23c81ad0ec5 0x64c0408479041a 0xa42040c1db0eda 0x1db404084090c6e)) (q (w 0x64e18081a88103 0x2b2c553830f0161 0x20143c380d3040e 0x2d42268a3d1572) (w 0xaea058c02107f6 0x2b22040c76d0102 0xa443d940b58226 0x2c631b84790162))) (q (q (w 0x19043cb84830f3d 0x20604086370162 0x1882058c2a51079 0x1db2069c32b0662) (w 0x7c18640818102 0x2020d4c30d14f2 0x1cc0cd4081801a 0xa7415286a480e7)) (q (w 0x6b64f481848337 0x17fc2e088410735 0x22ac0648411082a 0x12c13241f38192) (w 0x12e3f88b1d0b9e 0x612103c0e90216 0x1d8a0abc1570312 0x1db2106c7691126))))) (q (q (q (q (w 0x9063af82198c82 0x2374040884b0edd 0x1f72040c7710482 0x20212dc7b715ca) (w 0x1eca040c76d0c5e 0x46401442659122 0x1fbc1a3830884ff 0x1c40a842bb894e)) (q (w 0x5461c4822d04da 0x13840b3828d0a4d 0xb1e089862a851b 0x2cc4551858b070d) (w 0x1442e28a42859b 0xb8433785270ff6 0x259442b42df82ce 0x134c5f683d5070e))) (q (q (w 0x45438d84a314ae 0x8ec0de81928603 0xa84012898117ca 0x6f609583fc8327) (w 0x104a182c1670d71 0x192c07a8aa3002e 0x121c1c383ef0192 0x7fc60940179122)) (q (w 0x183c21c41ff85e2 0x172c1b68b84860f 0x16540b3895d0a4e 0x594292430b8136) (w 0x11f4447433b801e 0x2ab40148586867b 0x1dc3de402989a6 0x96e12d87cc80ef)))) (q (q (q (w 0x121426585fb0c1d 0xd165ee897a8683 0x64a1a5c0810ec9 0xc1a1a8c0c90bb6) (w 0x64a183c0c5017e 0x21143b641938192 0x1724008837286a7 0x460ba825f0caa)) (q (w 0xaf41e080d701b2 0x2c042008a57090a 0x843e684a3047e 0x9c08b41758a92) (w 0x109c10481b10276 0x173c115816106e6 0x35c12f82630b92 0xaf404c80bd16e6))) (q (q (w 0xc4c11f8b0108f2 0xd4c0ba82a10a92 0xd2c3b682410c7e 0x9e3b6863f0ece) (w 0x90401381930ec5 0x96a013c3530bb6 0x26601087ab010e 0x121420083071575)) (q (w 0x4209dc4a3047e 0x4ec06b80d901b6 0x18fc01380990a92 0x2c0415e876d0c6e) (w 0x1d8c1a5824106a6 0x46120835315ca 0x99423f820f002d 0x443d380870f66))))))))) (q (q (q (q (q (q (q (q (w 0x18dc12080270132 0xd4c1a5876d0c7e 0x1db431f82410eb2 0x463b6862f0ee2) (w 0xa7415283091779 0xf2c1674017846e 0x2660958535004f 0xa4076858d002d)) (q (w 0x19fc2518b310b16 0x1e7c251832d0872 0xd2c00888dd0432 0x190c3b3401783b6) (w 0x5e3af876d002e 0xa606c80db04a1 0x12a43a3417584ea 0x7943a04193894e))) (q (q (w 0x3b442c87e68413 0x5d40c984390542 0x102446e876f0542 0x76c00b8301065a) (w 0xb3200bc34b0022 0x8fc2008b6d090a 0x128c08a87ad0276 0x454014813a82eb)) (q (w 0x8c04c87d68053 0x4401488dd02ea 0xd2c08a801703b6 0x18fc3d340298482) (w 0x1f2a09dc0230133 0x26209dc13b0c7e 0x14d412082a1067e 0x76c00b813b0022)))) (q (q (q (w 0x1db401488dd0ede 0x1e4c2b186b0802f 0x19041a580170102 0xd7412840298eda) (w 0xa4040c1150c5a 0x1e5a014c34b0022 0xa43b686410c7e 0x5e00b87628053)) (q (w 0x236c60f80d90749 0x5c06481db12a2 0x2f7a04cc0110696 0x4a411d413b8952) (w 0x121c2d141758542 0x32415084ff08fe 0x4ec41f81750d62 0x1ac406482a10bb6))) (q (q (w 0xa40ed80110132 0xe2a008c34b002e 0x78428d40179546 0x18bc00887708053) (w 0x10427840118eda 0x2660488a328083 0xda209dc0e90639 0x60a0bac33100ba)) (q (w 0x8cc36f86550082 0x150c44786030d52 0x4c37440418022 0x89c3ee401394ce) (w 0x76e1ba876e8327 0x18b419080bf0595 0x7865b6885714ba 0xe00180dd04a9))))) (q (q (q (q (w 0x2a7210cc63d0f29 0x3dc12180d7064e 0x255c24a80bd05f2 0x1cea113c06b0892) (w 0x8ae07d805d00ca 0x8ea11fc3e30f75 0x1f1a120c7f70d3a 0xc09a42198432)) (q (w 0x8644ab823e8007 0x1bbc4b183668433 0x263c11b423f82de 0x5e077801684ab) (w 0x3be14a822f09e9 0xc243f7831512bd 0x8c40aa8b0c845f 0x12a45d381850466))) (q (q (w 0x442a18347136a 0x5562ed80bf00d6 0x15dc1ce87510e61 0x1041178231981a) (w 0x176c05f80c500d6 0x2e0c37d404182aa 0x4ac18c825914ea 0x150c0aa82790082)) (q (w 0x2fc062806b0022 0x19ec273895e8083 0x2fb4048893f1246 0xf341968537041e) (w 0x2c441ef41558022 0x2e6c11f85c1111e 0xe1c06284431856 0x2fb404881550dde)))) (q (q (q (w 0x2d641968537041e 0x1ec3d840918022 0x1d7a119c0110f66 0x844182423f8276) (w 0x26241e5812306ca 0x15c02e806501ae 0x96e15580fb01ea 0x2052132c98b01f1)) (q (w 0x2f8c39c86ef1472 0x295400983d504ca 0x31405f809705f2 0x8fc3b3811504b6) (w 0xaac0b3834907f6 0x1d9a009c76f0ed6 0x441aa801300f6 0x1dc2009c0470eca))) (q (q (w 0x96e00880978036 0x96c3e386290f91 0xfe460b40138026 0x15ec139822d0492) (w 0x21dc231816d09c2 0x1d4a0b6c52f06aa 0x3c09183c5042e 0xd344c4809d0796)) (q (w 0x35c269849b088e 0x15c02e806506c6 0x14f408a80fb01ea 0x2760088a0107f6) (w 0x14c4d7888d005d 0x59c1a484e106de 0x1d9c04e80bd042a 0x1dbc1a4816d10c6)))))) (q (q (q (q (q (w 0x14bc1aa81670276 0xbe009876b0022 0x165c0d8804d1111 0xc6c14689af0bd6) (w 0x13842bd836f182e 0x14bc01787c70f82 0x4c3b580110a7a 0x1f440ea87ca805f)) (q (w 0x1f1c0ea87c0809b 0xbc119804d00f6 0x1dac008853d06aa 0x1dba009c0470026) (w 0x44009802f831a 0x1362ca82de8027 0x90c0a983271275 0x305c09182f90306))) (q (q (w 0x1ac2a1857b04e6 0x1da44e685f280a7 0x4c3b3801100a6 0x14c106407b8ed6) (w 0x1ec3b28011044e 0x4e3b780130ed6 0x4a03dc1db0021 0x19d2009c011005e)) (q (w 0x15cc0c7409d9652 0x28e4283416d854a 0x8fc3b2418d8e72 0x83604481d58ed6) (w 0x1f343df813b0c8d 0x18342fa85d3041a 0x8ba106c0110026 0x9e409581cb14ea)))) (q (q (q (w 0x72e008854300d6 0x176c4da8c250309 0x223c158815e842b 0x85413c8089045e) (w 0x57e008854300d6 0x3034091856f12d1 0x72c11787cb14ea 0x150c035821504f2)) (q (w 0x85e0af87cd0022 0x97c1ce821b021d 0x29f40b98849057a 0xb8c150828f057e) (w 0x176c2e980e9042e 0x442a1806b042a 0x8340af87bf0026 0x4ec3b541738026))) (q (q (w 0x15c51b85088277 0x8361b5813d0afe 0x8343cc889701dd 0x264428440ef86aa) (w 0xac09e857f052e 0x291c19380ef08c6 0x441aa80e9060a 0x1e4c06482ab10f6)) (q (w 0x4ec3cd834f0966 0xae0b980130eca 0xd44077c34f0ec5 0x4bc01c83668277) (w 0x87c2798be30a7a 0x8dc11d86a50bca 0x29f41ce81e5127e 0x4415088490bb6))))) (q (q (q (q (w 0xf1454d83048073 0x231a097c2ab06de 0x1c442448385023e 0x4bc3e082210d56) (w 0x1ec43e1828f057e 0x7941ce83510276 0xac1508a7d1092 0x5cc26380130bb6)) (q (w 0x137c05185c28057 0xf3444785770e56 0x176c0e5822f043a 0x150c035821504f2) (w 0x28e01580130022 0x179459082e90be5 0xa3c424839d057e 0x85405182a114fa))) (q (q (w 0xac2a1806b04f2 0xae00880130bb6 0x28e49f83cd045d 0x1d9c3b584a30719) (w 0xaac2f3411f84da 0x47c3cd879710f6 0x28a08fc06f0056 0x1ac10a80190082)) (q (w 0x85c26380110a86 0x1060158013023e 0x2a6a08fc3cd0071 0x88435c87cb078a) (w 0x304c15581670366 0x2243a887cd0f66 0xa84424839d051e 0x47c097c5db14fa)))) (q (q (q (w 0x2e743a3413b86a2 0x71c07685c11606 0xe43a88c1308ae 0x21241ce828f057e) (w 0xe62ed8a7d0542 0x4ee1a8813b098e 0x150c0af80190071 0x4401580410276)) (q (w 0x25c3b2402b8026 0x1dc2020c0110073 0x1d94008801b0056 0x1efc00d87d28277) (w 0x1dac155804c827b 0x1dc409d842b06aa 0x2bc3b8404d8056 0x7820b9c02b02bf))) (q (q (w 0x1a9c3b341b3822a 0x1340b981b3038f 0x4e009802b0276 0xf542b881750005) (w 0x1fbc1618a331152 0xc2432b868d12be 0xf3429b86a90d4a 0x3da001c011127e)) (q (w 0x1a9432b8be3030e 0x8e42df82fd0d52 0xae00885370796 0x8dc14b826d05ed) (w 0xbf44af85bf057a 0x46c01580030b1a 0x2d40d085db0a6e 0xd6c009893f079a))))))) (q (q (q (q (q (q (w 0xcc404c40038022 0x1aa418486550fde 0xe644cc402b8a6e 0x34a026c3d514ba) (w 0x257c48184e7093e 0x14dc2ed804d0b1a 0x2740be40998022 0x29d4606888f08fa)) (q (w 0x5bc073409d843a 0x2c3c23e80d30dde 0x3140648be102da 0x14dc2ed804d017e) (w 0x26404e802b0022 0x2fc06280c917c2 0x4429b85db009a 0x4c1ad80030057))) (q (q (w 0x1043af86450ece 0x2d2c3088bb48007 0x1abc332820309ba 0x1a94350865d0d1a) (w 0xb045da404d8022 0x2a402640998312 0x8ac4c48299043e 0x17431a80f51402)) (q (w 0x26408a80fb00ca 0x1d9a026c0110a6e 0x11c3b340d381de 0x1360098003009a) (w 0x99420386df0619 0x1a415f8c1317fe 0x3140648b471286 0x14dc04c8115017e)))) (q (q (q (w 0xa0c27840e78022 0x1b7c32a8be30662 0xa64625811b8d4a 0x2fc06280c901ce) (w 0x4429b8099022a 0x14641af883281cf 0xb4c34b815b160e 0x4ee008853700ba)) (q (w 0x16fc09d81ef01f1 0x5245a381b5046a 0x2fc06280e7053e 0x4429b8099022a) (w 0x4ee19884f081cf 0x101c0adc6df0caa 0x122c15f8c1300d2 0x1a629b82f105ea))) (q (q (w 0x46e29b811b0d51 0x46c0c4848b05e5 0x5be14c80110a6e 0x34e06480d30ec9) (w 0x4c001804d01ce 0x47c04480d2809b 0x4401c8003009a 0x17040ee81428007)) (q (w 0x128c42d8925177a 0x4419681550a6e 0x14dc00c815510d2 0x162c42a404d8022) (w 0x128c1f08bcf0ff2 0x445f68b590a6e 0x244434801081a7 0x14dc00c804d01a6))))) (q (q (q (q (w 0x5540d1404d8022 0x5bc03440e78022 0x5c49b40698022 0x6d411a8b4d0b82) (w 0x1a414f8b8b05ea 0x34c04880c516b2 0x4419685370032 0xda425482d680d3)) (q (w 0x3b407987f906ce 0x39c06980690222 0xcb429b8bed009a 0x174278404d8022) (w 0x1a2434886490dbe 0x24dc01e82c480bb 0x16fc2e08b5b0a36 0xcb429b81350472))) (q (q (w 0xb1428d403d8022 0x8e415285bf16b6 0x1941b3801f0476 0xf3419685370002) (w 0x24cc12a40018022 0x17401e801f854a 0xcb41e682ef0002 0x445ac85370032)) (q (w 0x602680110346 0xfd41dd80290b25 0x1fe449b89130b7a 0x445ac832d0a6e) (w 0x5c16981a68053 0x4062802901b6 0x14dc00c832d009a 0x600980030022)))) (q (q (q (w 0x8740c484f90db1 0x4a44208bc70476 0x4442b81150a6e 0x1b6428788788007) (w 0x8dc092803d8076 0x262410f83cb0152 0x1ac0ab80f70006 0x4442b81150a6e)) (q (w 0x14544af40038662 0x2c44f48309030a 0x1ac0ab8003079a 0x215c08a80b50a6e) (w 0x279411b40038022 0x65c04589e90b7e 0x1b62026c0110a6e 0x136026874113ca))) (q (q (w 0x17609284f9178d 0x133402683cd065d 0x2d408a800303fa 0x55c02e80f710ae) (w 0xe008853700d6 0xf2026c5e10955 0x1b6410e88410e12 0x174198874101ee)) (q (w 0x4429b806b02ae 0x32c0268618807b 0xbac38b88d70a2a 0x1d0401e8c4b05ce) (w 0x17442b83310656 0x4429b806b02ae 0x16fc045403d8006 0x612026c741046e)))))) (q (q (q (q (q (w 0x1a1c2888119011a 0x2eac23286e10b86 0x279442088370526 0x1b642c5821d0502) (w 0xc1d688570076 0x3dc02e8157009a 0x7f41c9853700d6 0xee008803d0486)) (q (w 0x13c41ee8ab71689 0x1c3c0cb88af0c9e 0xbac35286df0dfe 0xec50080ad1896) (w 0xf40fe82430726 0x13400183ad10ae 0x1ac07b805d02ae 0x302201dc0110a6e))) (q (q (w 0x162c25583830bca 0xc2430d86190e2e 0xa8414e85db0d52 0xeb4001804d0076) (w 0x17403580f702ae 0x4401c80110a6e 0x812001c0010026 0x65c14181a90d86)) (q (w 0x3c44c4826507b2 0x9d408d8bff043a 0x33429b806b02ae 0x260c0d6403b8022) (w 0x185c37685c2807b 0x8140c285150a26 0xcc416980070d5e 0xf42f1821d0192)))) (q (q (q (w 0x1ac06280bf02ae 0x65a003c0110a6e 0x1b8432486b5040a 0x27945e684f10dae) (w 0x87400381fd099a 0xac01d8113007a 0x55c05f80c50192 0x1e008853700d6)) (q (w 0x260c354862302b5 0x32403580110a6e 0x1d9a015c0bf018a 0x32405e886d0432) (w 0x1b7c09d4007800e 0x15dc39587310c92 0x1c14e888f179a 0x314064802b043a))) (q (q (w 0x14dc0358157017e 0x145451640078022 0x1b8436685bb09e2 0x6dc4b282d3046a) (w 0x2f1c5a981831166 0x1c0d28125114a 0x1ac0ab80c50192 0x3fa003c0110a6e)) (q (w 0x162c23484ab103a 0x178c6018943050e 0xa6410e840b057e 0x4940fd8bc68077) (w 0x55c003803b0056 0x2fc03580110a6e 0x4c00180110072 0x2440d140038002))))) (q (q (q (q (w 0xe4c16a80190946 0x14dc0fe83a911b6 0x9fa003c011065a 0xf342f2868703f2) (w 0x2ee44338733178e 0x4400c89df16ee 0x68a015c05d0726 0x2d9c579802b062e)) (q (w 0x215c02e84cd075a 0xea446d839305aa 0x1c196853703fa 0xd5c00b402b8022) (w 0x1c014802b018a 0x640fe83a90726 0x4001832d11b6 0x600880130a6e))) (q (q (w 0xf22001c249001d 0x176c00889b5184a 0x4e4b680f4800f 0xbea014c5bf0959) (w 0xae07a80fb0026 0xee3ec801b0f81 0x134405e84790cf9 0x27ac06b849b01ea)) (q (w 0x2d8c30e403d938e 0x84403985890936 0xc141388a470b9a 0xaac0b382dd01d2) (w 0x1dac3b287610686 0x392026c0410002 0x262410f83cb0152 0x1fac07d803504de)))) (q (q (q (w 0x1763b181150192 0xbe008802f0099 0x1e8a026c15d073d 0x43b0406581be) (w 0x1d9c08a803c80d3 0x8f4246403d869e 0x184c2698b8709a2 0x1bcc5da85c30bc2)) (q (w 0xf2c0548b9502f6 0x3ec01a8251043e 0x1b7c13e8b6d01ea 0x2e6408a86b30e1e) (w 0xbc43f803d0002 0x96c2c0876b00d2 0x7243b2402f8ede 0x1dbc008802f0326))) (q (q (w 0x6ac14b8af4805f 0x51c2e280c9046e 0xf601187c0806b 0xcda032c0650021) (w 0x1994034c4dd1422 0xac06e8061043e 0x195c373868d0d32 0x4c35486a50cc2)) (q (w 0x2b431a80f501f6 0x1d82015c1150022 0x7fa039c0011132 0x2e64015408b9896) (w 0x21fc039842b0132 0x1cc02e8001005e 0x1dc4000887f0856 0x1b202ec0110036)))))))) (q (q (q (q (q (q (w 0x195432f80f90116 0x1f0414182d31312 0xac06280bf0046 0x58c3d281150132) (w 0x14c401e402b8022 0x440b187a50056 0xbc43f80010b3e 0xdc03a402b80ba)) (q (w 0x174015807b00eb 0x14e4013402b8022 0xdc401a40278022 0x1da42ae857b0026) (w 0x19400087631732 0x4013812b00e6 0x21fc017811516da 0x32441a40138056))) (q (q (w 0x15ec3d882f9006a 0x5a40118a170aba 0x9c3d281230256 0x4c00881150102) (w 0xac43f802f0002 0x96c0ed80748027 0x4e2c080130022 0x1dba013c0370ee1)) (q (w 0x2cdc27d40138026 0x162015c4a306b2 0x53c0158861067a 0x1aec59887ef0f06) (w 0x4c2ed81d50946 0x1eba017c0130112 0x54201ac7a50036 0xbc02040598046)))) (q (q (q (w 0x1dc402c875e80bb 0x4017876b0ec2 0x19601b87bc80b3 0xbc02e887300b2) (w 0xe841de40598022 0x23542ca82ab0b6a 0x116c3d784290ffe 0x1dc2039c56f0f56)) (q (w 0x11e4039876b0616 0x30341e680bd111e 0x174c263842b057a 0x115c58081d9137e) (w 0xa845a381f5022a 0x21cc032800100b2 0x4c008802f00ba 0x1661548ac6805f))) (q (q (w 0x137413182af1539 0x112c168826d0a62 0x1d943af876901d2 0xbc3b080230022) (w 0x19c490405d8002 0x53459f82670206 0x2f845cc893f0ec6 0xbc02e80130bb6)) (q (w 0x27202ec0110072 0xec29884dd1422 0x1214091856f00b2 0x223c53a8c0d017e) (w 0xee0088065079a 0x1a5c1d1853100d1 0xec35486a10dce 0x115c0ec8089006a))))) (q (q (q (q (w 0x4545728b01168e 0x4c000805d0542 0x212201ac011005e 0x193c1c3819b08fa) (w 0x1e0c0a780c512ca 0x128c04485fb0fde 0x176c1f08be10d76 0x1662428a588077)) (q (w 0x177423585fb01f9 0x10e202ec49d07ea 0x19e03f84cb0682 0x1a625083a909a5) (w 0x8e421885bf160d 0x1bdc1ed801509a6 0x1adc34f86ad1546 0x3ec242847d00b2))) (q (q (w 0x1ce03480f501b6 0x544a388cf0471 0x28840e6401580c2 0x10c40ef80151546) (w 0x1cc26884d5093a 0x3ec1e6803b00d2 0x4407a80d901b6 0x1860118768802b)) (q (w 0x1d629880738ec2 0x21cc01d8065002a 0x4c419240158022 0x1ee02c865900e6) (w 0x1a5c28b858f0d41 0xccc3f48a6b0b7a 0x132c2f785fb00f6 0xf34439803b00ca)))) (q (q (q (w 0x1ee008801f002a 0x2aa045c13107e1 0x734036821f0202 0x10c421680f70116) (w 0x1be2036c335093a 0x276c1ed805d0d02 0x77c03684cf137a 0x4400f83cd0076)) (q (w 0x1b653981d280bb 0x1ec03984dd00ba 0x44c439803b00ca 0x1d4008801f002a) (w 0x44439803b00ca 0x259455182c6802b 0x1645c6405d818a 0x3e202ec3d700ba))) (q (q (w 0x30ac55185bd0b0a 0x11f402c860f12ca 0x1a405f80c5090a 0x276c4de807280eb) (w 0x1d426884d5093a 0xec032806900ba 0x17600a801110e6 0x21cc01d807300c9)) (q (w 0x176008805d0a62 0x77c1a285710c1d 0x223c05f80c500e6 0x65458740758022) (w 0x1374036807480f7 0x19c03d80730a62 0x31402e80ed00fe 0x21cc01d8065002a)))))) (q (q (q (w 0xd400080130022 0x1bc3b34015805e 0x1e4a01ac015005f 0x36c19c405d8c8a) (w 0x129c1fa8b030866 0x1d4413b4067870a 0x176c45c8769051e 0x21240c7839d08f2)) (q (w 0x1d8c036c0bd0542 0x1ce3b08011000a 0x1ba438880670911 0x1cc056801f0d56) (w 0x63c1ce81e5000a 0x1ce00882a11092 0x231a03ac0c9025d 0x8dc5c185c11876))) (q (w 0xa3c15f8075003e 0x63c1ce81e50bb6 0x71c03982a11092 0x40098015006a) (w 0xe7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,598069),(1,8560329705974398075012),(2,123703179010133),(3,4686036000204541780009),(4,4362502177),(5,15504023604),(6,1843320),(8,983093),(9,1015861),(10,6509994024),(11,2109618213084866758569318961815556),(12,66527433515093),(13,17114521721),(15,68723033874452),(16,2040039),(17,15369674953),(18,563009331411722260),(19,14228111481),(20,3837377668280903688213),(21,4686035998007800487957),(22,14499703845221684592716),(23,786496),(24,8523368657784919367812),(25,138551351550127),(26,4295401512),(27,17114497145),(28,8456708182),(29,4686036001307006525493),(30,963887431735345238),(31,534854476883409767271974215721),(32,8456421429),(33,4686035998007196393489),(35,1843324),(36,76473265985273360310304932),(37,569519521387264314457046769705),(38,118209446772902),(39,140200685658164),(40,109414159106183),(41,9335092958713157853225),(42,4612235524109293625421),(44,1837537373954220110),(46,123709285892160),(47,3837386678228132069383),(48,14295834724),(50,116556689252436),(51,12027849149292504342600),(52,3837386691425358962720),(54,306289525001311195388812883496389044510741),(55,1843264),(56,110510717607976),(57,56080931921960),(59,9371954912317672185909),(60,900795251014271017),(62,105561505374261),(63,53332421566486),(64,4685909891719199367209),(65,21104030036372685446239567487525290016),(66,37782510923156367098683433),(67,136903493492776),(68,572025878662881333),(71,3099287204209620992004),(73,38388006891177951707627582),(75,14429438073),(77,15638011944),(81,38388006918185253605851156),(82,125906698272808),(86,35738087759892),(87,2089024),(89,2109620688964945342841769637093417),(91,9335083923479846879284),(92,309510702373046261654355296300),(93,57733181584610906826932264),(97,999917328870793351),(102,38387859348754407243718697),(103,117107988783156),(104,117107988668468),(106,1035953272043544681),(112,14429642884),(117,118206560108584),(119,15101255764),(131,125907034619956),(132,81922609545268),(135,2535571094356827459098052686889001),(139,8560118009300698333224),(142,118761685901447),(147,463926289976598566),(150,106110992842804),(153,1148544912465666193),(156,95118829191208),(158,1008875593884500054),(159,90718635196456),(160,125905154768936),(162,125905692565556),(164,35738289020960),(165,37782916828106973918961705),(167,38388006747047918009958420),(174,1564844),(175,1032256),(176,11745419304),(177,139102516093015),(178,11208286248),(179,15503515688),(181,118209446797447),(182,572025878931218477),(184,1035923583015108649),(187,572010484829167681),(188,2535558722512368551832727704436744),(191,1139536064413335652),(197,572025879065534511),(198,119688342164338246664437836),(199,69827377856572),(200,38388006873149258003284014),(204,8560118009300832780328),(205,1783494176009527342),(206,8560118003803140194344),(207,1040432680804614184),(209,8322490455),(220,3394583760066339667988),(222,2535489386989430311594503245701140),(223,1031446924644491461),(224,4686035998008270356532),(225,584377824689692690899568074804),(226,572010484829167648),(227,1032288),(231,106115556081704),(232,7896161332229927927872),(235,136903425769556),(237,117662039375993),(242,572025876515356719),(244,12819341489),(245,101166815035444),(248,1139547059529613432),(249,309515236361419189571008430121),(259,69521425950593788385951785),(260,2576175524320841905651567187623942),(261,101166748106902),(263,572025879065714767),(265,69825498669118),(272,563017030409134125),(273,7859258839083149664308),(274,1466420),(276,12013690932),(279,38388006918185253941395500),(280,2576175533691234645904442595287061),(286,802215371738732613350342164484),(288,2028451428307688413322483612155908),(289,544975691784421417),(290,101715899752500),(291,846777896962129972),(293,828760198978109492),(294,846774597487591476),(295,846777896022474804),(297,846777896961876020),(299,127006345150599),(300,4612231009512804917256),(308,12415565864),(309,16711622708),(310,12953526312),(321,544992186538917895),(322,309521885748574968614087933996),(324,534854476883351222128501760041),(325,15638241320),(328,138552692973661),(339,53882311630898),(342,972895731106103391),(345,4686036000755103023164),(346,139099831173160),(347,22542136016901),(348,9408969986663806828596),(349,38388006868658302826790956),(356,4501460462632102674469),(364,17114325164),(365,1044961020786090036),(374,1581180),(383,140203235115048),(385,269892691774855360397330128900),(388,288265014660677676),(392,544992185599828009),(394,4095636603756207259692),(395,563000535318700052),(401,8412688192242478899252),(404,136901949571124),(413,869295892951236648),(423,15101255893),(443,8264686338307594289193),(445,1824008432324231172),(447,8560118007649551155240),(451,224306412503116),(454,8523224494210546327592),(463,118210252128422),(471,9408911450314413629510),(473,69827377635407),(474,47834259382294),(476,1031425479670136872),(481,1035942826683719814),(485,3557064723),(486,68723436593172),(495,2576175536109455283082613892792364),(498,1062975419294580776),(510,309515235771033296773925142548),(517,69825297129531),(518,1842040971433844782),(530,117106310848599),(542,534854476883333206077973372969),(555,562985691106353184),(559,104465953898548),(569,1026874047126208553),(587,571992889958408224),(612,257516917532217056534332588038),(620,103366442385460),(628,1040457421426327604),(630,101165137297460),(637,572010484829118496),(661,139100905914420),(676,16711622696),(700,46733271146501),(704,2072672),(724,139101174267956),(746,117107988676660),(754,4021840609816753848364),(756,136901949448244),(759,56631157776391),(765,6308945939),(770,55615273643698656868229193),(771,101166211055668),(778,88859885128365020432375848),(790,47831507533831),(806,3837386693622905561120),(807,218254266122244),(808,14429986868),(810,222652312633348),(812,224851335888900),(821,572024229395554336),(822,3252501),(824,4021840617514677665836),(826,37782953708079925550268453),(827,3252503),(828,1842020079102066708),(829,3320765255823988736044),(838,3252517),(839,68726725025851),(841,3350821),(842,37480279499791652702765088),(847,3350823),(849,1787960941393371154),(850,217707194990636),(852,222105241501740),(853,224854020571180),(856,8322211925),(857,14905541204447678767136),(861,572025878663061551),(867,722988418703555085364703068164),(868,139104865656919),(877,3252549),(879,3318085),(882,3252551),(885,222657145061452),(894,8449568153646620778548),(897,3732404112113899876093355274985545),(898,3763397025106856566790),(901,53329065574417),(906,53329065590801),(909,436896997912944672),(911,27203967239142594794635270),(916,455599717853449881056681992244),(922,1026930674324283433),(925,18135842856281024290144260),(930,9335183005970116821044),(931,38388006891177951573426236),(936,1002769818758124531896023425045),(942,136904768684084),(954,3837386676580475330592),(958,101158559678472),(961,563017030140936269),(1015,69827377741886),(1016,126457260597391),(1017,68726255427661),(1018,69825297276990),(1024,9371981942711529709673),(1025,959370087072161844),(1039,103910358917182),(1044,32946549349750620708782124),(1045,4686036001855554265096),(1052,222656809050118),(1058,2039932),(1059,137454121820307),(1060,69827377725500),(1065,4612140932571314167849),(1067,40134926139412),(1072,4095636601008770613294),(1073,139103053717710),(1086,463926291520200745),(1098,572010485164728385),(1108,69827377856604),(1113,486445391383175204),(1115,118211594543302),(1116,8449622216635707891860),(1117,12953526324),(1119,122407576622641839549333508),(1131,468414496642506790),(1133,463918595274473513),(1135,468400752277356551),(1136,2039934),(1140,1139538264443338916),(1149,12885696545),(1153,69827377872990),(1156,140203706245310),(1162,104465953792135),(1164,118761685827731),(1166,3099287203109908037636),(1167,468400752277233669),(1175,9335016377178527531072),(1178,1035937873579024425),(1193,14228299911),(1199,69827377872958),(1216,382843355748802580),(1225,572010485097603104),(1227,572025876515348512),(1229,4575067281746565644332),(1230,1819489987478298665),(1231,13221855373),(1235,454910296977907753),(1241,118210855485512),(1246,563007134804615245),(1247,567488191557648428),(1249,436895898267099168),(1261,3320778767723590647824),(1273,999917329072070806),(1274,2147663877),(1276,688378080897443153892555792402),(1277,990910129817288852),(1279,46731995906053),(1281,2324523968508660645906),(1284,68725651284027),(1285,562985690569449504),(1292,563003284097703977),(1314,9261238420729274294334),(1326,563003284903239712),(1338,68723436593188),(1342,563017030878896181),(1343,101166210342935),(1351,455600322464023716252833472585),(1357,1237124),(1366,563003285842878496),(1374,126451958226985),(1378,70126220946839223790018693),(1384,999917878962176135),(1402,1139548160517439581),(1405,140199679279254),(1409,69825095983126),(1418,106115221569702),(1420,101166815166614),(1422,122060220809414),(1423,534854477731978009061391564837),(1432,572025879535558743),(1449,468430988847120391),(1451,5839044627),(1454,3837377666631099293701),(1471,69826371084375),(1473,38386900045993434027507756),(1475,53332622811168),(1481,122060287959187),(1492,101553347930352102320373776),(1495,30830929165428868883472390),(1497,4095636594410358423596),(1498,53330676531248),(1520,572024229798355023),(1525,563005484866117705),(1530,247615816471723975772302065736),(1533,4464575992130506661895),(1537,69826370871355),(1545,1819524072808636460),(1551,47831507435527),(1559,97867676172414),(1565,572025877991931983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x13742988029054d 0x10a417c87690e8e 0x4415084531172 0x304a014c0bd08f2) (w 0x2c0c3f780ed08ae 0x83c3a38751094e 0xa84424818f073a 0x1cea03ac011000a)) (q (w 0x4c433d84a70bde 0x2b400f823b0bca 0x63c1ce820f0316 0x1d9a03dc2a11092) (w 0x1cc0e3807b00ea 0x1ce0098035002a 0x1d63b1834f0ec9 0x543b380730192))) (q (q (w 0x13cc0f2824080f7 0x7c01289810476 0x1cc03a82a10af2 0x1d9c009803500f6) (w 0x440398039002a 0x4401f803c802b 0x1e52012c453069e 0x4c00a80250c8a)) (q (w 0xd3c3d24025869e 0x6f2012c001004a 0x121c00f823b03ca 0x1d8c15080c9062e) (w 0xc0c4c0403580ba 0x7c11d818f0af2 0x191403e403d8192 0x9401a803d0026)))) (q (q (q (w 0x960008013002a 0x193a01ac0890ecd 0x5e40cd806300b6 0x14fc003843d0796) (w 0x1d9c38587690256 0xd401187650896 0x8ba01ec011079a 0x5b453a86a9117e)) (q (w 0x1f04095853f000e 0x29d418440738022 0x126c09580070fde 0x1d607489f30ed2) (w 0x1cc03a816d0ed1 0x2fc06280350046 0x84c4144035807a 0xc245f0887d1166))) (q (q (w 0x1c0b68a75045e 0x7ca01ec5db0256 0x1d8c0648483003e 0xd43b38089007a) (w 0x940098001002a 0xf7a012c0010ec2 0x29d411782bb0ae2 0xfc003816d0512)) (q (w 0xd6008812b0a7e 0x1e6201ec2a10411 0xff2039c0230c8a 0x83c0144075803e) (w 0x7941ce807500da 0x1cc150884914fa 0x1426385db006a 0xf2014c4530022))))) (q (q (q (q (w 0x1d1a00fcc1f003e 0x3b42e08b031876 0x8c401ac6b3021e 0x7941ce801f0ea2) (w 0x174150884914fa 0x4400284c70bb6 0x1d4401a40298052 0x29f40f28231073a)) (q (w 0xd62ed82a11092 0x5401280290ec1 0x28a014c0010026 0x7c3b386bb0076) (w 0x1a945fd864e803f 0x1c0b68a75045e 0x1ecc01187cb0256 0x3140648011006a))) (q (q (w 0x1b940334007817e 0xac3c1818d10c2 0x1aec59884a30076 0x7c003802b8bb6) (w 0x1fbc015814e800f 0x1e9c35d84a30102 0x40128029000e 0x104003c0150026)) (q (w 0x114c01f806e803f 0x184008800500ca 0x96008800500ca 0x52c429839d0165) (w 0x401287608053 0x1c00f80150026 0x4429f8028804b 0x2143e540298542)))) (q (q (q (w 0x401480230542 0x9400f80150026 0x1c0af40138812 0xdc03b40138026) (w 0x4c3b040118022 0x7c01280110002 0x14dc3024001800e 0x3e400e8016800f)) (q (w 0x1ac46d8857065a 0x22ec37e80e08023 0x107c1264013820e 0x7aa00ac0010c16) (w 0x14ac000826901c2 0x17142e6831f002a 0x15ec14588e907ca 0x563b780010282))) (q (q (w 0x5841788a7f01e9 0xa5c29580bd0012 0x9a405283b9125e 0x10240a080150b52) (w 0x48200ac0010ede 0x5c40f3899f012a 0x12c02883c300f2 0xc7c0df8b1d040e)) (q (w 0x1340ae80e907f6 0x211a00bc001044a 0x6bc26d81050c12 0x1fc40b8851b021a) (w 0x22dc25f80c3064e 0x5c4fd849110c6 0x2dc0ae804d02a6 0x3a449a822507f6)))))) (q (q (q (q (q (w 0x6fc56840178002 0x34400783fb083a 0x47200ec001019e 0x34400788630836) (w 0x1d1200fc001019e 0x1243058145048a 0x5ac295801d003e 0x5c06780d1001e)) (q (w 0x1eac2bd863b01d2 0x8c2748639044a 0x76000876f002a 0x14c2638355002d) (w 0x215c05e82e30ede 0x1dac00a801d022a 0x1dbc00a801d00a6 0x215c05e8016803f))) (q (q (w 0x131c1aa879b11f6 0x5431d801f00a6 0x1dbc2c0876f003a 0xb6a00ac76d03b6) (w 0x18dc00a4017883a 0x33c12540158ede 0x19c200ec0010452 0x4264401f872e)) (q (w 0x218429b8614804b 0x1aec02c847d0d3e 0x2cc43c184d10e36 0x2452014c5db0946) (w 0x9a40cc819d03d2 0x3c145800102ca 0x89413486fd003a 0xae0008141014a)))) (q (q (q (w 0x27c336867713f1 0x125c4cb80f90d4a 0x1ac00488571416 0x8c3b040358002) (w 0xf601a80388077 0x8943b280130ebd 0x102401d803d0002 0x1daa009c02b002a)) (q (w 0x4600080090022 0x22ec31980070ee1 0x44000876b0ebe 0x2c01580130076) (w 0xbc00084e50812 0x1394009803b0022 0x4015800b0812 0x4401189348023))) (q (q (w 0x1db4000800b0056 0xbc450c8c128023 0x16343758387081a 0x2cc45f08aad14ba) (w 0x572009c5db022a 0x2a6c19484ed002e 0x89437e855b0eba 0x46000801104d6)) (q (w 0x207c0008af50385 0x562bd88e90b8a 0x7a00bc82b10c1 0x19ac26884d5093e) (w 0x8e25281b8803f 0x92a015c001048d 0x422f402f8002 0xf600088ba8077))))) (q (q (q (q (w 0x93a01fc0010499 0x406740418002 0x12e00080d08093 0x4da028c0010449) (w 0x40a240538002 0x18600084d880bb 0x14aa033c00109d9 0x40f5406d8002)) (q (w 0x1d6000865080e7 0x1a8a03bc0010571 0x419140798002 0x1f60008a0280f7) (w 0x2472040c0011335 0x404740858002 0x22e00084728113 0x94a046c0010bd1))) (q (q (w 0x4394408f8002 0x25600086c68123 0x88a04cc0010ef9 0x4401409d8002) (w 0x13e000804e8147 0x2a054c0010381 0x4303400b8002 0x2b600081908157)) (q (w 0x4b2058c0010eb9 0x42ea40b38002 0x2de0008108816b 0x50205fc00104d5) (w 0x409f40c38002 0x260008008818b 0x4e2064c00104d1 0x405240cb8002)))) (q (q (q (w 0x33e00083b8814b 0xdfa068c0010569 0x407540d38002 0x37600081ce81b7) (w 0xbfa06fc00106ed 0xa8c18a40018002 0xacc3f7895f0536 0x19640ac809481c3)) (q (w 0x31e06380c10d26 0x3961f682ad0fe9 0x45a032c0650f71 0x7d407d80570516) (w 0x29414b80c305ea 0x2406480cf017a 0x29406e875e8187 0x443b140a58186))) (q (q (w 0x7e00f88a88187 0x3344e180c7070d 0x191a063c06b10ae 0x482066c60d05c6) (w 0x7b42da810b07d2 0x102c0d885890936 0x3a4171827b1806 0x2040ae8051009a)) (q (w 0x52400a81f500ba 0x30c24b8bb505e2 0x15742bd80a50012 0x12041f9823c802b) (w 0x1b7c41c837b0caa 0x1a3402d8094809b 0x7ec4ce86a5009a 0x17606180a509ca))))))) (q (q (q (q (q (q (w 0x16c0dd804d1825 0x17417a81850302 0xaf415f839f02a6 0x27fc24b805109ca) (w 0x29429c80090186 0x561aa8015009b 0xfc38f812300bd 0x129405e80c117ea)) (q (w 0x13542688411081e 0x291414b860b08f2 0x14427282f101ca 0x29400489930a72) (w 0x1394063405d8186 0x17202fc0a50a72 0x117402f804d0af6 0x240088993002a))) (q (q (w 0x1d9c06680e90186 0x563b6800b0ed6 0x9e00a8011004d 0x9c3f086290fc5) (w 0x7a00ac047002a 0x8f200fc5db0906 0xdec42b83f3090e 0x29427288390caa)) (q (w 0x237c17280e0804f 0x1b6c354802716a6 0x27fc352868d00a6 0x282c2ed84e5050a) (w 0x240618497132e 0x2940058abd014a 0x563b68015012e 0x1cc0b8801112a5)))) (q (q (q (w 0x2c07480670156 0x5600a80bf014a 0x2c3ef83110fc5 0x9e0088065014a) (w 0x37a00ac0150ec9 0x139400c8a0b003e 0x30c35880a50012 0x5dc3e7401f802a)) (q (w 0x7e00a80c3003e 0x30c00f80050ed9 0xdc3b6401f802a 0x4400f8027009b) (w 0x7143b3401f802a 0x30c00f80090c7e 0x238400f4015802a 0xcc0b84015802a))) (q (q (w 0x1e7429c81d0803f 0x543af40338f36 0x14c03a876480a7 0x2c008803280bb) (w 0x1742158015014a 0x191400387b2802b 0x9c00a803d0166 0x2c00887b7006e)) (q (w 0x150c059400780ba 0x17405280070032 0x712003c76d002a 0x1904029400b91f6) (w 0x23c0074007800e 0x2d403340118146 0x3a404580c901b6 0xa5c05b8040802b))))) (q (q (q (q (w 0x82c15e82f10196 0x32406d807304be 0x2402880e90116 0x3140174027800e) (w 0x1b4008402f8096 0x574131816102ca 0xce064805101a2 0x19a013c0270ec9)) (q (w 0xbc007804901c6 0x12602880c901b6 0x1e52013c0270ecd 0x9c3c98797002a) (w 0x1fcc0494015800e 0x8c26a402797d6 0x10414880bd09a2 0xbc406580d1052e))) (q (q (w 0x3a412f82bd02ba 0x144204808b0192 0x560038009002a 0xfcc05382c90825) (w 0x16c41c864f01ea 0x1d9a011c1850302 0x563b2875f002a 0x3c02580c50081)) (q (w 0x5603a80148083 0x1d92020c0a30081 0x1c3b44015802a 0x9840b280b48097) (w 0x58458c405380ce 0xcc0f8405b8192 0xbc54d80150856 0x10ac0f880c900a2)))) (q (q (q (w 0x540d187e1002a 0x10c23e89da8067 0x19ac44a84d30052 0x5425181150f06) (w 0x1db4019875f0bb6 0x1daa019c8450053 0x14402587610e06 0x152401084a3010e)) (q (w 0xa60198029002a 0x5408a81c50ec5 0xcc00587928067 0xa601480150017) (w 0x10cc28a812700f9 0xfd41098b7f054e 0x1a52019c4dd0946 0x193a021c1150d62))) (q (q (w 0xcc0c68bb316ba 0x10c019c5e116fe 0x102c27d8895170e 0x14fc24b862d0bf6) (w 0x45425187e10fae 0x10e00a86c9000e 0x10c3ce81630f3d 0x1a52021c029002a)) (q (w 0x125c27d8b870066 0x45431685fb112a 0x1ee43c9853f0816 0x1ac4021876f02fe) (w 0x5401484a30856 0x282c0414033800e 0x128c2ed87830d76 0xa43af8115002a)))))) (q (q (q (q (q (w 0x159c05840338066 0x1ac04c404388aa 0x18dc08a87ad017e 0x1d7c01980290086) (w 0x1d84009876a80bb 0x8401480150086 0x2c3af805d0066 0x4e176800b802a)) (q (w 0x1db4014c3550165 0x144017833a8067 0x116c03d800b04da 0x54005842b0066) (w 0x1ac00b4033800e 0x1cd43b0803d151e 0x1e0c056847d0052 0x128c59886bb0fde))) (q (q (w 0x4c01985db05c6 0x1db400380150016 0x1f540b38b14802f 0xce003803d00a2) (w 0xcc048838d0f6d 0xce01e8a8f0946 0x2a439b82590059 0x20ac3da81e30b22)) (q (w 0x1ac3f780191206 0x2cc54780330e6a 0x1c2518029007a 0x5400b80130eda) (w 0x1d9c00586410016 0xed403583388017 0x3641fb8b5701f2 0x9415b40138c5a)))) (q (q (q (w 0x2a6c0288052802b 0xaf40134017805e 0xa6023800a804f 0x16c03880d30415) (w 0x32425980e91726 0xb6005844f0136 0x1d82019c0490ec5 0x324074803b004e)) (q (w 0x2c263802d0066 0x2a013c0290096 0x11fc1bd402d81de 0xce3f9828307be) (w 0xc448c85cb0005 0x113c2a88ac50686 0x111401989b28007 0x27fc35484b301d2))) (q (q (w 0xb40048997092e 0x8840058355089e 0xd43d1402d8bb6 0x1d82018c00b069e) (w 0xb9405c83b3134e 0xaf41cf81530046 0x1aa4352803301c2 0x244cb849713fe)) (q (w 0xb401887f300a2 0x176c0258221004e 0xc3b540238052 0x12c01185310016) (w 0x59c07480aa8007 0x14fc00180d50192 0x1d7c003804b0046 0xe3b2800b0c8a))))) (q (q (q (q (w 0xbcc02b81f5033d 0x98406b800901f2 0x3240b3825d057a 0x34005402380a2) (w 0x360d180038006 0xfd42fd80790b85 0x83c33d8b830d4a 0x137402a818b004f)) (q (w 0xc4cb85db0442 0x24011876b0096 0x1bc0054029801a 0xa63b68029005b) (w 0x12c26e8055004d 0x193a013c0030bb6 0x1c143748013002a 0x9c31686ab0d4a))) (q (q (w 0x140048497132e 0x14fc2ed82210016 0xa400680030096 0x2c31f876d005a) (w 0x97400f80108007 0x2fc0288021011a 0x2e06e8040800b 0x360078077108d)) (q (w 0x4602880c9002d 0x1dc2006c0b50019 0x6401c40138006 0x19401b8801002b) (w 0x1c001850b0022 0x32c05d80608023 0x98412e804505b2 0x144017800d02ca)))) (q (q (q (w 0x443b6400d8192 0x1f7c00680368023 0x8c003800309c6 0x2ea00bc2e30022) (w 0x74015800f008a 0x1f6a007c0c900a2 0x4400b87e30002 0x18bc00940018006)) (q (w 0x3a000c0010023 0x97413082d90196 0x324028802f02ce 0x34027800a801f) (w 0x194064800f09c6 0x2e00180070026 0xdc00086330f39 0x2e00580130812))) (q (q (w 0x4005862f0f41 0x190400540018006 0x247c04440018002 0x438587150402) (w 0x10c43ba86a88017 0x18c2688a090caa 0x9433c80fb00b2 0x282c316853900d2)) (q (w 0x404580d9022a 0x26f426a400d800e 0x1aac33d8059001f 0x137432685c30bbe) (w 0x5e000853f1416 0x5c5d78485001d 0x22a007c0010a7e 0x5e0038001084a)))))))) (q (q (q (q (w 0xde404e8327075d 0xe3c1c8830f1752 0x4cc38080571212 0x3ec2ca855104ae) (w 0x34012876b0cf2 0x35c06c8c2f02a6 0xfa400982e100a2 0x1da429f800b0e92)) (q (w 0x404581150c5a 0x3a005c0070006 0xfdc0508b57076a 0x3d403f89f5010a) (w 0x18b400b87690016 0x4003808b022a 0x2e3b380b30ebe 0x2c009862f0ed9))) (q (q (w 0x18c4009400b8ec2 0x192005c00b001b 0x2e001800b03ae 0x27c045862d0049) (w 0x1cd442b806b01f2 0x3e003800106aa 0x2824121842f0ce9 0x4f43e88b1f0d1e)) (q (w 0x26fc03e800f0f96 0x48c01f829705e2 0x235c0c181fb03ee 0x27c3148afb02a6) (w 0x215c05e80f901ae 0x174c00d873508b6 0x2c035801306aa 0xc000800900a2)))) (q (q (w 0x143b64009800e 0x4170862905c6 0x4c05780130012 0x1024002c00d0ec6) (w 0x1f6429f80148013 0x1c00080050006 0x2402680030fc6 0x22)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1199,(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z298 u69 69) u78 78),(R u21 Z1456 21),Z2340,Z3443⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1727,(R Z2588 u122 122),Z3696⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1873 37),(R u120 Z2794 120),Z4033⟩⟩,⟨⟨(R Z61 u130 130),(R u57 Z1254 57),(R Z2164 u122 122),(R u128 Z3240 128)⟩,⟨(R u1 Z414 1),Z1513,Z2387,Z3517⟩,⟨(R (R Z829 u76 76) u78 78),(R Z1760 u97 97),Z2636,Z3769⟩,⟨Z1041,(R u101 Z1932 101),Z2850,Z4078⟩⟩,⟨⟨(R u1 Z104 1),Z1319,(R Z2219 u123 123),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u12 Z463 12),Z1562,(R u79 Z2427 79),Z3598⟩,⟨Z924,Z1798,Z2663,Z3854⟩,⟨(R Z1102 u150 150),(R Z1983 u167 167),(R u57 Z2928 57),Z4125⟩⟩,⟨⟨(R u12 Z152 12),(R (R u91 Z1391 91) u123 123),(R u37 Z2281 37),Z3357⟩,⟨(R u79 Z551 79),(R u91 (R u79 Z1598 79) 91),(R u121 Z2516 121),Z3641⟩,⟨(R u91 Z967 91),Z1831,Z2687,(R (R Z3949 u14 14) u78 78)⟩,⟨(R u21 Z1142 21),Z2044,(R u57 Z3117 57),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1215 120),Z2117,(R u128 Z3187 128)⟩,⟨(R u79 Z346 79),(R u85 Z1475 85),(R Z2351 u14 14),Z3488⟩,⟨(R u79 Z772 79),(R Z1734 u33 33),(R Z2593 u122 122),Z3743⟩,⟨Z1016,(R u101 Z1889 101),Z2806,Z4042⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R Z2169 u122 122),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u1 Z421 1),(R Z1524 u14 14),Z2399,Z3524⟩,⟨Z897,Z1770,(R Z2644 u123 123),Z3794⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1938 101),(R u128 (R u120 Z2893 120) 128),Z4106⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),Z2250,Z3317⟩,⟨(R u12 Z475 12),(R (R Z1578 u15 15) u27 27),Z2437,Z3603⟩,⟨(R Z930 u81 81),Z1808,Z2675,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),(R u121 Z2941 121),Z4132⟩⟩,⟨⟨(R u12 Z159 12),(R u91 Z1422 91),(R u37 Z2291 37),Z3412⟩,⟨(R u91 (R u79 Z557 79) 91),Z1614,Z2547,Z3651⟩,⟨Z972,(R (R Z1843 u44 44) u164 164),(R u120 Z2691 120),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1157 85),(R u120 Z2056 120),(R u121 Z3137 121),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1221 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226⟩,⟨(R Z376 u136 136),(R u85 Z1490 85),Z2361,Z3495⟩,⟨(R u12 Z794 12),Z1750,Z2607,Z3749⟩,⟨Z1024,Z1905,(R (R Z2829 u53 53) u56 56),Z4067⟩⟩,⟨⟨(R u65 Z71 65),Z1296,Z2188,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u65 Z440 65),Z1537,(R u79 Z2412 79),Z3548⟩,⟨Z903,Z1775,Z2649,Z3816⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1960 37),(R u128 (R u120 Z2900 120) 128),Z4114⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1369 91),Z2257,Z3322⟩,⟨Z505,(R u91 (R u79 Z1585 79) 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩,⟨(R Z934 u81 81),(R Z1814 u97 97),(R u120 Z2679 120),Z3909⟩,⟨(R u85 Z1111 85),Z2016,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4139⟩⟩,⟨⟨Z177,(R u91 Z1429 91),(R u101 Z2311 101),Z3418⟩,⟨(R u12 Z570 12),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2557,Z3666⟩,⟨(R Z985 u81 81),Z1849,Z2770,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1170 85),(R u57 Z2070 57),(R u121 Z3150 121),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z1228 120),Z2147,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z404,Z1501,(R Z2379 u78 78),Z3501⟩,⟨(R (R Z801 u14 14) u15 15),Z1754,(R (R Z2616 u59 59) u179 179),Z3756⟩,⟨Z1037,(R u37 Z1910 37),(R u120 Z2839 120),Z4071⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u65 Z450 65),(R Z1550 u78 78),Z2420,Z3555⟩,⟨Z920,(R Z1788 u33 33),Z2656,Z3821⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),(R u57 Z2924 57),Z4121⟩⟩,⟨⟨(R u12 Z146 12),(R u91 Z1381 91),(R Z2272 u76 76),Z3327⟩,⟨(R u12 Z516 12),(R u91 Z1592 91),Z2483,Z3633⟩,⟨Z946,Z1821,Z2683,Z3917⟩,⟨(R u21 Z1131 21),Z2029,Z3105,Z4147⟩⟩,⟨⟨(R Z191 u76 76),(R Z1446 u76 76),Z2329,Z3427⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1712,(R (R Z2565 u58 58) u178 178),Z3690⟩,⟨Z995,Z1867,(R (R Z2777 u53 53) u56 56),Z4024⟩,⟨Z1188,(R Z2086 u33 33),Z3167,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1205 u56 56),(R u121 Z2106 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R u21 Z1458 21),Z2341,Z3449⟩,⟨(R u79 Z660 79),Z1728,(R Z2589 u122 122),Z3697⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1875 37),Z2796,Z4035⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1256 u17 17) u27 27),(R Z2166 u122 122),(R u128 Z3241 128)⟩,⟨(R u1 Z415 1),Z1515,Z2388,Z3519⟩,⟨Z883,(R Z1761 u97 97),Z2639,Z3773⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),Z2851,Z4103⟩⟩,⟨⟨(R u65 Z115 65),Z1325,(R Z2220 u123 123),(R u128 Z3309 128)⟩,⟨Z469,(R (R Z1574 u15 15) u27 27),(R u79 Z2428 79),Z3599⟩,⟨Z925,Z1799,Z2667,Z3866⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4126⟩⟩,⟨⟨(R u12 Z155 12),(R (R u91 Z1392 91) u123 123),(R u37 Z2284 37),Z3359⟩,⟨(R u91 Z554 91),Z1606,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3644⟩,⟨Z969,Z1837,Z2688,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u21 Z1144 21),(R u120 Z2049 120),(R u57 Z3118 57),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1216,Z2124,(R Z3209 u122 122)⟩,⟨Z369,(R u85 Z1482 85),(R Z2353 u14 14),Z3489⟩,⟨(R u79 Z775 79),(R Z1735 u33 33),Z2594,Z3745⟩,⟨Z1017,(R u101 Z1891 101),Z2823,Z4043⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1274 91) 121),Z2170,(R u128 Z3293 128)⟩,⟨(R Z429 u137 137),(R Z1525 u14 14),(R Z2404 u15 15),Z3525⟩,⟨Z898,Z1771,(R Z2645 u123 123),Z3810⟩,⟨(R u85 Z1060 85),Z1957,(R u128 (R u120 Z2894 120) 128),Z4107⟩⟩,⟨⟨(R u65 Z126 65),(R Z1338 u122 122),Z2251,Z3318⟩,⟨Z479,(R (R Z1579 u15 15) u27 27),Z2439,Z3604⟩,⟨(R Z931 u81 81),Z1809,Z2676,Z3903⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),(R u121 Z2942 121),Z4133⟩⟩,⟨⟨(R u12 Z161 12),(R u91 Z1424 91),(R Z2299 u173 173),Z3413⟩,⟨(R u91 Z558 91),Z1620,Z2548,Z3661⟩,⟨(R u91 Z979 91),(R (R Z1844 u44 44) u164 164),(R u120 Z2692 120),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1166 85),(R u120 Z2057 120),(R u121 Z3138 121),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3227⟩,⟨Z401,(R u85 Z1493 85),Z2366,Z3496⟩,⟨(R u12 Z795 12),Z1751,Z2610,Z3750⟩,⟨Z1026,(R u37 Z1906 37),(R (R Z2830 u53 53) u56 56),Z4068⟩⟩,⟨⟨Z88,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u65 Z441 65),Z1539,(R u79 Z2415 79),Z3550⟩,⟨(R Z904 u17 17),Z1782,Z2650,Z3817⟩,⟨Z1076,(R u37 Z1961 37),(R u128 (R u120 Z2905 120) 128),Z4115⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1372 91),Z2260,Z3323⟩,⟨(R (R Z506 u76 76) u78 78),(R u91 Z1586 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩,⟨Z936,(R Z1817 u97 97),(R u120 Z2680 120),Z3910⟩,⟨Z1128,Z2020,Z3052,Z4140⟩⟩,⟨⟨Z183,Z1431,(R u101 Z2316 101),Z3420⟩,⟨(R u12 Z576 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2560,Z3668⟩,⟨Z989,Z1853,Z2771,Z4017⟩,⟨Z1180,(R u57 Z2074 57),(R Z3155 u117 117),Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,Z2156,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z405,Z1504,Z2382,Z3503⟩,⟨(R u79 Z811 79),Z1755,(R (R Z2618 u59 59) u179 179),Z3757⟩,⟨Z1038,(R u37 Z1911 37),(R u120 Z2840 120),Z4072⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2198,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z455,(R Z1552 u78 78),(R u79 Z2421 79),Z3557⟩,⟨Z921,(R Z1791 u33 33),Z2657,Z3823⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R u57 Z2925 57),Z4122⟩⟩,⟨⟨(R u12 Z149 12),(R u91 Z1384 91),(R Z2274 u76 76),Z3328⟩,⟨(R u12 Z521 12),(R u79 Z1595 79),Z2488,Z3635⟩,⟨(R (R Z957 u17 17) u27 27),Z1822,(R u120 Z2684 120),(R (R Z3943 u14 14) u78 78)⟩,⟨(R u21 Z1133 21),(R Z2034 u56 56),(R u57 Z3106 57),Z4151⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1447,Z2330,Z3428⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1723,(R (R Z2567 u58 58) u178 178),Z3691⟩,⟨Z1001,Z1868,(R u120 Z2790 120),Z4025⟩,⟨Z1193,(R u121 Z2093 121),Z3168,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1206 u56 56),(R u121 Z2109 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z334 79),(R u21 Z1464 21),Z2343,Z3470⟩,⟨(R (R Z669 u69 69) u78 78),Z1729,(R Z2591 u122 122),Z3703⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1879 37),Z2797,Z4038⟩⟩,⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1265 91) 121),(R Z2167 u122 122),(R u128 Z3246 128)⟩,⟨(R u1 Z417 1),Z1518,Z2390,Z3521⟩,⟨Z894,(R Z1763 u97 97),(R Z2641 u123 123),Z3774⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R Z2858 u117 117),Z4104⟩⟩,⟨⟨(R u65 Z116 65),Z1328,(R Z2221 u123 123),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u12 Z473 12),(R Z1575 u27 27),Z2429,Z3601⟩,⟨Z927,Z1800,(R Z2670 u56 56),Z3868⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),(R u121 Z2939 121),Z4130⟩⟩,⟨⟨(R u12 Z156 12),(R (R u91 Z1393 91) u123 123),(R u37 Z2287 37),Z3372⟩,⟨(R u91 (R u79 Z555 79) 91),Z1608,Z2541,Z3645⟩,⟨(R u91 Z970 91),(R (R Z1839 u44 44) u164 164),Z2689,(R (R Z3951 u14 14) u78 78)⟩,⟨(R Z1154 u151 151),(R u120 Z2054 120),(R Z3129 u53 53),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1219,Z2135,Z3211⟩,⟨Z373,(R u85 Z1487 85),(R Z2354 u14 14),Z3491⟩,⟨(R u79 Z776 79),(R Z1737 u33 33),Z2600,Z3746⟩,⟨Z1018,(R u101 Z1895 101),Z2824,Z4048⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1277 91) 121),Z2181,(R u128 Z3294 128)⟩,⟨(R u65 Z434 65),Z1527,(R Z2406 u15 15),Z3545⟩,⟨Z899,Z1773,(R Z2646 u123 123),Z3811⟩,⟨(R u85 Z1062 85),Z1958,(R u128 (R u120 Z2896 120) 128),Z4112⟩⟩,⟨⟨(R u65 Z127 65),(R Z1339 u122 122),Z2252,Z3319⟩,⟨(R Z484 u14 14),(R u79 Z1582 79),Z2444,Z3608⟩,⟨(R Z932 u81 81),Z1811,Z2677,Z3907⟩,⟨(R u85 Z1109 85),Z2009,(R u121 Z2943 121),Z4134⟩⟩,⟨⟨Z164,(R u91 Z1425 91),(R u101 Z2304 101),Z3415⟩,⟨(R u12 Z566 12),(R (R Z1627 u28 28) u160 160),Z2551,Z3663⟩,⟨(R u91 Z980 91),Z1846,Z2693,(R (R Z3958 u14 14) u78 78)⟩,⟨(R u85 Z1167 85),Z2064,(R u121 Z3143 121),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1226 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3231⟩,⟨Z402,Z1496,Z2367,Z3498⟩,⟨(R u12 Z796 12),Z1752,Z2613,Z3752⟩,⟨Z1029,(R u37 Z1907 37),(R u120 Z2837 120),Z4069⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3300 128)⟩,⟨(R u65 Z446 65),Z1544,(R u79 Z2417 79),Z3551⟩,⟨(R Z906 u17 17),Z1785,Z2651,Z3818⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R u120 Z2908 120),Z4116⟩⟩,⟨⟨Z139,(R u91 Z1375 91),Z2263,Z3325⟩,⟨(R (R Z507 u76 76) u78 78),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z942,Z1818,Z2681,Z3911⟩,⟨Z1129,Z2022,(R u128 Z3097 128),Z4141⟩⟩,⟨⟨Z186,Z1433,(R u101 Z2320 101),Z3422⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3670⟩,⟨Z990,Z1865,(R (R Z2774 u53 53) u56 56),Z4019⟩,⟨Z1182,(R u57 Z2076 57),Z3158,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1242 57),Z2158,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z406,Z1507,Z2383,Z3505⟩,⟨(R u79 Z812 79),Z1757,(R (R Z2619 u59 59) u179 179),Z3765⟩,⟨Z1039,(R u37 Z1913 37),(R u120 Z2841 120),Z4076⟩⟩,⟨⟨(R u1 Z102 1),Z1315,Z2205,(R u128 Z3306 128)⟩,⟨Z459,Z1553,(R u79 Z2424 79),Z3559⟩,⟨Z922,Z1796,Z2661,Z3824⟩,⟨(R u21 Z1083 21),(R u37 Z1973 37),(R u57 Z2926 57),Z4123⟩⟩,⟨⟨(R u12 Z150 12),(R (R u91 Z1389 91) u123 123),(R Z2275 u76 76),Z3351⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 (R u79 Z1596 79) 91),(R u57 Z2490 57),Z3637⟩,⟨(R (R Z960 u17 17) u27 27),Z1824,(R u120 Z2685 120),(R (R Z3944 u14 14) u78 78)⟩,⟨(R u21 Z1140 21),(R Z2035 u56 56),(R u57 Z3111 57),Z4152⟩⟩,⟨⟨Z289,(R u21 Z1449 21),Z2332,Z3430⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1724,Z2574,Z3692⟩,⟨Z1002,Z1869,(R u120 Z2791 120),Z4026⟩,⟨Z1194,(R u121 Z2096 121),Z3178,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1213,(R Z2112 u97 97),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R Z1470 u157 157),Z2346,Z3475⟩,⟨(R u79 Z755 79),Z1732,(R Z2592 u122 122),Z3742⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117),Z4041⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R Z2168 u122 122),(R Z3263 u123 123)⟩,⟨(R u1 Z420 1),(R Z1521 u14 14),Z2394,Z3522⟩,⟨Z896,Z1765,(R Z2642 u123 123),Z3793⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),(R u128 (R u120 Z2887 120) 128),Z4105⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),(R Z2222 u123 123),(R u128 Z3313 128)⟩,⟨(R u12 Z474 12),(R (R Z1576 u15 15) u27 27),Z2435,Z3602⟩,⟨Z929,Z1801,(R u120 Z2674 120),Z3872⟩,⟨(R u85 Z1105 85),(R u101 Z1996 101),(R u121 Z2940 121),Z4131⟩⟩,⟨⟨(R u12 Z158 12),(R u91 Z1421 91),(R u37 Z2290 37),Z3376⟩,⟨(R u79 Z556 79),Z1609,Z2544,Z3649⟩,⟨(R u91 Z971 91),(R (R Z1842 u44 44) u164 164),(R u120 Z2690 120),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1156 85),Z2055,(R u121 Z3132 121),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨(R Z375 u136 136),(R u85 Z1488 85),Z2356,Z3493⟩,⟨Z777,Z1749,Z2606,Z3747⟩,⟨Z1022,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2825,Z4049⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2185,(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u65 Z437 65),Z1533,(R Z2408 u15 15),Z3546⟩,⟨Z901,Z1774,Z2647,Z3813⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),(R u128 (R u120 Z2899 120) 128),Z4113⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),Z2254,Z3321⟩,⟨Z495,(R u91 Z1584 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩,⟨(R Z933 u81 81),(R Z1813 u97 97),(R u120 Z2678 120),Z3908⟩,⟨(R u85 Z1110 85),Z2011,(R u121 Z2944 121),Z4138⟩⟩,⟨⟨Z174,(R u91 Z1427 91),(R u101 Z2310 101),Z3417⟩,⟨(R u12 Z567 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2553,Z3665⟩,⟨(R u91 Z982 91),Z1848,Z2753,(R (R Z3959 u14 14) u78 78)⟩,⟨(R u85 Z1168 85),(R u57 Z2067 57),(R u121 Z3144 121),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1227 120),Z2144,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z403,Z1500,Z2372,Z3500⟩,⟨Z797,Z1753,(R (R Z2615 u59 59) u179 179),Z3755⟩,⟨Z1036,(R u37 Z1908 37),(R u120 Z2838 120),Z4070⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u65 Z447 65),(R Z1549 u78 78),(R u79 Z2418 79),Z3553⟩,⟨(R Z908 u17 17),(R Z1787 u33 33),Z2655,Z3820⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨Z141,(R u91 Z1378 91),(R Z2271 u76 76),Z3326⟩,⟨Z512,(R u91 (R u79 Z1591 79) 91),(R u128 Z2477 128),Z3632⟩,⟨Z943,Z1819,Z2682,Z3916⟩,⟨(R u21 Z1130 21),Z2026,(R (R Z3102 u122 122) u123 123),Z4146⟩⟩,⟨⟨(R Z188 u76 76),Z1435,Z2325,Z3425⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1653,(R (R Z2563 u58 58) u178 178),Z3689⟩,⟨Z992,Z1866,(R (R Z2776 u53 53) u56 56),Z4022⟩,⟨Z1187,(R u57 Z2080 57),Z3166,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1245 57),Z2161,(R u128 Z3239 128)⟩,⟨(R u1 Z408 1),Z1511,Z2385,Z3506⟩,⟨(R u79 Z813 79),Z1758,Z2630,Z3767⟩,⟨Z1040,(R u37 Z1914 37),Z2849,Z4077⟩⟩,⟨⟨(R u1 Z103 1),Z1316,(R Z2217 u123 123),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u12 Z462 12),Z1557,(R u79 Z2426 79),Z3560⟩,⟨Z923,Z1797,Z2662,Z3825⟩,⟨(R u21 Z1085 21),(R u37 Z1974 37),(R u57 Z2927 57),Z4124⟩⟩,⟨⟨Z151,(R (R u91 Z1390 91) u123 123),(R u37 Z2278 37),Z3352⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1597 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3639⟩,⟨(R (R Z962 u17 17) u27 27),Z1825,(R u120 Z2686 120),(R (R Z3946 u14 14) u78 78)⟩,⟨(R u21 Z1141 21),(R u120 Z2043 120),(R u57 Z3112 57),Z4153⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u21 Z1452 21),Z2335,Z3441⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1726,Z2586,Z3694⟩,⟨(R (R Z1010 u28 28) u148 148),Z1870,(R u120 Z2792 120),Z4032⟩,⟨Z1196,(R u121 Z2100 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
