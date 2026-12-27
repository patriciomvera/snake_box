import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2687361 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362591318) (lf 155655) (lf 155655)) (lf 11879686309) (lf 1744981) (lf 2056315)) (node (node (lf 11611021453) (lf 15301640259) (lf 11611021453) (lf 11611021453)) (lf 1387141674136125476) (lf 1745101) (lf 3490073)) (node (lf 5838659591) (lf 565315) (lf 9076870068535266164902) (lf 3457353)) (node (lf 55528088969221) (lf 12249124497688531337228) (lf 1974385) (lf 3457393))) (node (node (node (lf 2483200005) (lf 14228414548) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 122610110881991) (lf 208915598770236)) (node (node (lf 792713258540826760) (lf 14227955796) (lf 792713258540826760) (lf 792713258540826760)) (lf 1482905) (lf 123710025162911) (lf 3227943)) (node (lf 1261025489527685140) (lf 97926681115943859833552900) (lf 1925227) (lf 3490133)) (node (lf 2751782919) (lf 5302181903) (lf 9445818464107209818288) (lf 3441021))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 62125695672361) (lf 136903762026649) (lf 141303956250849)) (node (node (lf 14161240211) (lf 15772418144) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 6913040483) (lf 3309873)) (node (lf 1220749) (lf 98531217821735768159698950) (lf 68726792429645) (lf 3440993)) (node (lf 1333088032240467976) (lf 6510223439) (lf 2023651) (lf 13087408144))) (node (node (node (lf 22541666164743) (lf 116560312827956) (lf 22541666164743) (lf 22541666164743)) (lf 132503030800529) (lf 14967070875) (lf 3482023)) (node (node (lf 117110136283283) (lf 16108052592) (lf 117110136283283) (lf 117110136283283)) (lf 16980091061) (lf 9003074083391570215076) (lf 3522875)) (node (lf 53328528744465) (lf 876623) (lf 9298226494919463764140) (lf 3424615)) (node (lf 1532077) (lf 132505178579089) (lf 16980549813) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 1294443) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 1531270608053633044) (lf 1007707)) (node (node (lf 1171471) (lf 1925187) (lf 1171471) (lf 1171471)) (lf 12148170917) (lf 1826911) (lf 3293467)) (node (lf 87421443301511) (lf 1614019) (lf 128108608659625) (lf 3195211)) (node (lf 88255274414894044026257412) (lf 1679557) (lf 62129722499121) (lf 3359091))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 8191327264458147414166) (lf 8255299647)) (node (node (lf 936845489248239752) (lf 138552693194836) (lf 936845489248239752) (lf 936845489248239752)) (lf 2039977) (lf 1008928926708973774) (lf 3424553)) (node (lf 14563877015) (lf 954875284410613892) (lf 1007723) (lf 3424599)) (node (lf 6912532487) (lf 14027448519) (lf 1007699) (lf 3359103))) (node (node (node (lf 10134560903) (lf 116559507521576) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 1117012018962530456) (lf 1157563659344281824)) (node (node (lf 46730922074131) (lf 126459138850916) (lf 46730922074131) (lf 46730922074131)) (lf 68723570810925) (lf 1876069) (lf 3424565)) (node (lf 87421577519247) (lf 127008023044231) (lf 110016824881924623630434348) (lf 3539297)) (node (lf 11879653543) (lf 7583965261) (lf 2056403) (lf 125353990062096))) (node (node (node (lf 1677795333) (lf 126455917625396) (lf 1677795333) (lf 1677795333)) (lf 3959857203) (lf 16980386011) (lf 3490065)) (node (node (lf 117110136316053) (lf 16913358972) (lf 117110136316053) (lf 117110136316053)) (lf 516143) (lf 1612349146651181126) (lf 3326269)) (node (lf 319523) (lf 1794253) (lf 62129856897071) (lf 3178861)) (node (lf 1925295) (lf 1080978823360118928) (lf 16712130791) (lf 126454038577176)))) (node (node (node (node (lf 1597575) (lf 16912728188) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 9002984002601856041108) (lf 16846119099)) (node (node (lf 96217938911367) (lf 2031683) (lf 96217938911367) (lf 96217938911367)) (lf 3422871575) (lf 6510338135) (lf 3244321)) (node (lf 118208171532423) (lf 1613893) (lf 136905372803301) (lf 3342667)) (node (lf 125905692565637) (lf 1679501) (lf 1657386792661942320) (lf 3539315))) (node (node (node (lf 11074183301) (lf 15436374118) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 9076798001593970114710) (lf 210014909087806)) (node (node (lf 5570207763) (lf 14362173526) (lf 5570207763) (lf 5570207763)) (lf 1531963) (lf 1585320401457250336) (lf 3162411)) (node (lf 155035032051730) (lf 5839118407) (lf 2056427) (lf 3359067)) (node (lf 127005338427527) (lf 14966972615) (lf 679987) (lf 3473791))) (node (node (node (lf 11208351879) (lf 126455112319016) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 6376087635) (lf 3227907)) (node (node (lf 46732801155093) (lf 16644866148) (lf 46732801155093) (lf 46732801155093)) (lf 12685107381) (lf 1603340847750594628) (lf 3359031)) (node (lf 105014031999119) (lf 4765294601) (lf 132507057823917) (lf 3375461)) (node (lf 128104447385737) (lf 7583965201) (lf 1728691) (lf 138548129792016))) (node (node (node (lf 2751602697) (lf 16644472884) (lf 2751602697) (lf 2751602697)) (lf 12550840499) (lf 2072795) (lf 3227925)) (node (lf 7822230218758660702340) (lf 1564861) (lf 131407277777095) (lf 3162439)) (node (lf 1368227) (lf 1925327) (lf 7449927727) (lf 3162479)) (node (lf 1417261) (lf 5704933395) (lf 16712130777) (lf 16644243480)))) (node (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 1540282755446358038) (lf 1711436586065690684)) (node (node (lf 927837191354310790) (lf 117661971955796) (lf 927837191354310790) (lf 927837191354310790)) (lf 170427658059798) (lf 12913153249393756520526) (lf 3178789)) (node (lf 18143619768341) (lf 6778691653) (lf 1080992019110461608) (lf 3375445)) (node (lf 8412526037914533249156) (lf 6376005711) (lf 141303419314385) (lf 3219847))) (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 136904298930391) (lf 141304224751857)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 94905178124558541550665754) (lf 15101321433) (lf 3326251)) (node (lf 12550660251) (lf 5839052807) (lf 62129722662957) (lf 3211615)) (node (lf 26940786663461) (lf 14966972559) (lf 2007267) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 16644374568) (lf 13356032135) (lf 13356032135)) (lf 16174686381) (lf 2056411) (lf 3326211)) (node (node (lf 10182981059645083369476) (lf 131956831289446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16980091061) (lf 9003074085041039229124) (lf 3506487)) (node (lf 999903581552459926) (lf 1477224662940811272) (lf 139104127590573) (lf 3506533)) (node (lf 483375) (lf 123709085573265) (lf 16712114389) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 1482805) (lf 16980385997) (lf 3375385)) (node (lf 1677910023) (lf 1548465) (lf 9076870068535266394310) (lf 3342663)) (node (lf 29140078370853) (lf 1679437) (lf 132507191861423) (lf 3342703)) (node (lf 7315267629) (lf 14295916691) (lf 17249018089) (lf 12080889908))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033679968) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 186922681647172) (lf 1024123)) (node (node (lf 13758505101) (lf 15302418532) (lf 13758505101) (lf 13758505101)) (lf 1387141674136125460) (lf 2072789) (lf 3522841)) (node (lf 10256777027746147745798) (lf 581699) (lf 9076870067985174806694) (lf 3490121)) (node (lf 55528894341157) (lf 14027432133) (lf 62129856946257) (lf 3482023))) (node (node (node (lf 4630683653) (lf 14362001443) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 119311441649815) (lf 16980599021)) (node (node (lf 936828446616682632) (lf 15772319828) (lf 936828446616682632) (lf 936828446616682632)) (lf 2039989) (lf 123710025097375) (lf 3309863)) (node (lf 1261021641035644936) (lf 125908377247941) (lf 893035) (lf 3539285)) (node (lf 6912548903) (lf 7449862223) (lf 9445818464106941382832) (lf 3473789))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 136904298930329) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 3326257)) (node (lf 1548437) (lf 127008023109831) (lf 68726792429613) (lf 3473761)) (node (lf 1333091880732508168) (lf 7583965263) (lf 2023635) (lf 116557896908816))) (node (node (node (lf 1677795335) (lf 117659824472116) (lf 1677795335) (lf 1677795335)) (lf 16174686353) (lf 14698569883) (lf 3514795)) (node (node (lf 10268876933) (lf 2031723) (lf 10268876933) (lf 10268876933)) (lf 16980091053) (lf 9003074085041038983332) (lf 3178813)) (node (lf 158331889188880) (lf 12175328519692063703106) (lf 1957999) (lf 3457383)) (node (lf 1925293) (lf 132506252353681) (lf 16443547861) (lf 117657945423896)))) (node (node (node (node (lf 1597573) (lf 1925278) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 186922681532436) (lf 1007675)) (node (node (lf 87420906365063) (lf 1597547) (lf 87420906365063) (lf 87420906365063)) (lf 12148056213) (lf 53332690034775) (lf 3326235)) (node (lf 118208171548823) (lf 1630403) (lf 136905372803303) (lf 3244363)) (node (lf 125905692598437) (lf 15906480325) (lf 1657386792662171728) (lf 3391859))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 9076798002144061571222) (lf 8255168575)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 2039961) (lf 1843297) (lf 3457321)) (node (lf 14563877001) (lf 1026932878448541828) (lf 1941739) (lf 3473751)) (node (lf 88859811084653856798556166) (lf 14966989007) (lf 1007667) (lf 3383707))) (node (node (node (lf 11208302727) (lf 117659019165736) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 1117015867454570648) (lf 3162371)) (node (node (lf 46732801122323) (lf 15301697636) (lf 46732801122323) (lf 46732801122323)) (lf 1423171021246464044) (lf 59930162520133) (lf 3473717)) (node (lf 105014032031895) (lf 963883583311200390) (lf 110016824868412175078228012) (lf 3228003)) (node (lf 11342766217) (lf 62128917192781) (lf 2056371) (lf 126453501706256))) (node (node (node (lf 2751537157) (lf 12080472116) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 1843419) (lf 3522833)) (node (node (lf 12147925125) (lf 16644964464) (lf 12147925125) (lf 12147925125)) (lf 12819325087) (lf 1612349146651181094) (lf 3350935)) (node (lf 417827) (lf 1925325) (lf 7584211023) (lf 3244397)) (node (lf 1532067) (lf 1728595) (lf 16712130775) (lf 10201423896)))) (node (node (node (node (lf 1335443) (lf 11274616867) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 1761367) (lf 1135045110511911098)) (node (node (lf 113810124955783) (lf 2031811) (lf 113810124955783) (lf 113810124955783)) (lf 4228177943) (lf 6510338127) (lf 3277089)) (node (lf 711652314142883974) (lf 5704884293) (lf 132506789388457) (lf 3490125)) (node (lf 125906229436549) (lf 15906480269) (lf 1657386792527724592) (lf 3252619))) (node (node (node (lf 13221666949) (lf 1335403) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 123709622509781) (lf 210014908956734)) (node (node (lf 1812127763) (lf 15772336214) (lf 1812127763) (lf 1812127763)) (lf 4228358203) (lf 193520556818464) (lf 3195179)) (node (lf 155037179535378) (lf 6912860231) (lf 1941613) (lf 3391835)) (node (lf 783718705347707014) (lf 16040714439) (lf 1666398938913718322) (lf 3506559))) (node (node (node (lf 13355835527) (lf 11275165736) (lf 13355835527) (lf 13355835527)) (lf 11879686313) (lf 6376087579) (lf 3252619)) (node (node (lf 46732801122309) (lf 138553766936676) (lf 46732801122309) (lf 46732801122309)) (lf 1548475) (lf 1603340847750594596) (lf 3408183)) (node (lf 122606218043535) (lf 5436383241) (lf 139104396091565) (lf 3391845)) (node (lf 15637749897) (lf 62128917192721) (lf 9224480056518695862450) (lf 10604445720))) (node (node (node (lf 2751668233) (lf 138550545711156) (lf 2751668233) (lf 2751668233)) (lf 12148170899) (lf 15101239501) (lf 3277077)) (node (lf 1237015) (lf 1564849) (lf 128108608413863) (lf 3211591)) (node (lf 1466531) (lf 1794243) (lf 110620845065368920025317422) (lf 3244399)) (node (lf 3288703013) (lf 6107619411) (lf 17249018101) (lf 138548666662936)))) (node (node (node (node (lf 1409359877) (lf 1335363) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 1540278906820018198) (lf 208915598884924)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 170428463366166) (lf 123710025195735) (lf 3227941)) (node (lf 13745439023113) (lf 5704818693) (lf 1117020816129425576) (lf 3391829)) (node (lf 1368103) (lf 7449747535) (lf 9445818464107210014928) (lf 3375485))) (node (node (node (lf 1543577607) (lf 2031651) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 123709622509721) (lf 17249050873)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 12819341499) (lf 15101272273) (lf 3457327)) (node (lf 14698143899) (lf 6912794631) (lf 68727060930637) (lf 3318163)) (node (lf 22542605918217) (lf 16040714383) (lf 2007251) (lf 92368640737296))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 1794203) (lf 3350935)) (node (node (lf 10268876947) (lf 16644882534) (lf 10268876947) (lf 10268876947)) (lf 1548461) (lf 9003074085041039229092) (lf 3522871)) (node (lf 999903581552459918) (lf 180324605132808) (lf 130307497500845) (lf 3539301)) (node (lf 10994736881380318609442) (lf 132505178595473) (lf 16712114357) (lf 98966247473176))) (node (node (node (lf 756683911430455428) (lf 14362894422) (lf 756683911430455428) (lf 756683911430455428)) (lf 33538661834773) (lf 1843405) (lf 3408153)) (node (lf 47830433718279) (lf 2105521) (lf 9076870068535266394278) (lf 3375433)) (node (lf 55528357437477) (lf 5436448837) (lf 131407143362735) (lf 3375473)) (node (lf 4094009381) (lf 14698602707) (lf 17249018073) (lf 1294403))))) (node (node (node (node (node (lf 1106053) (lf 15302115428) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 186922681647124) (lf 8389615707)) (node (node (lf 11610988677) (lf 15435874371) (lf 11610988677) (lf 11610988677)) (lf 1387137825643986964) (lf 2072781) (lf 3244315)) (node (lf 87421443301523) (lf 680003) (lf 132506789404901) (lf 3539273)) (node (lf 55528894275589) (lf 1712333) (lf 62129856946225) (lf 3506545))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (lf 91277957943850287122137102) (lf 118211661586583) (lf 17249050861)) (node (node (lf 936845489248256140) (lf 131955623329876) (lf 936845489248256140) (lf 936845489248256140)) (lf 16711590041) (lf 122610245099679) (lf 3375401)) (node (lf 1261025489527685128) (lf 125907840311429) (lf 909419) (lf 3359063)) (node (lf 56627600613383) (lf 7449731087) (lf 9445818463007429755056) (lf 3506557))) (node (node (node (lf 4765048839) (lf 11274838056) (lf 4765048839) (lf 4765048839)) (lf 11215841098488869093392) (lf 1117015867454570708) (lf 17249018081)) (node (node (lf 1220629) (lf 16644833376) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 15504023779) (lf 3375413)) (node (lf 1548429) (lf 118211393151111) (lf 68726792233005) (lf 3490145)) (node (lf 1333091880732491784) (lf 62128917192783) (lf 2023603) (lf 117657408552976))) (node (node (node (lf 2751537159) (lf 123157382692916) (lf 2751537159) (lf 2751537159)) (lf 1466419) (lf 16846119067) (lf 3547567)) (node (node (lf 14295441557) (lf 2031851) (lf 14295441557) (lf 14295441557)) (lf 1564735) (lf 1892455) (lf 3244349)) (node (lf 158336117121040) (lf 1695949) (lf 7584211047) (lf 3506535)) (node (lf 1433763) (lf 1080987069898670284) (lf 16443547829) (lf 123155503644696)))) (node (node (node (node (lf 1204359) (lf 16107421808) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 119311307530437) (lf 16980599003)) (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (lf 9002857884217955877012) (lf 6510338139) (lf 3178785)) (node (lf 118207768879239) (lf 1728707) (lf 132506789404841) (lf 3260747)) (node (lf 125906229469349) (lf 13758931085) (lf 1657386792662171696) (lf 3424627))) (node (node (node (lf 11074117765) (lf 15302156388) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 9076770979996205891734) (lf 7449862207)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 16711491737) (lf 53332689952801) (lf 3506473)) (node (lf 972861642219094152) (lf 1026937276495052932) (lf 1958123) (lf 3490135)) (node (lf 127005338443943) (lf 16040730831) (lf 811091) (lf 3408255))) (node (node (node (lf 13355786375) (lf 123156577386536) (lf 13355786375) (lf 13355786375)) (lf 11879702673) (lf 1117015867454554264) (lf 3187075)) (node (node (lf 29138736029701) (lf 15772450916) (lf 29138736029701) (lf 29138736029701)) (lf 1423205656064114732) (lf 59930162520101) (lf 3506485)) (node (lf 105014032031887) (lf 1035941177349128326) (lf 139104396091621) (lf 3309923)) (node (lf 15637749927) (lf 7584096337) (lf 1859795) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 15772057652) (lf 22541666230281) (lf 22541666230281)) (lf 483379) (lf 16980336853) (lf 3358995)) (node (node (lf 14295408773) (lf 138554572243056) (lf 14295408773) (lf 14295408773)) (lf 12819226783) (lf 1612345298024710182) (lf 3547567)) (node (lf 811043) (lf 1695939) (lf 7584210991) (lf 3309933)) (node (lf 1925307) (lf 5839167571) (lf 16577781975) (lf 15771828248)))) (node (node (node (node (lf 1597587) (lf 11275624488) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 52232641372183) (lf 2072701)) (node (node (lf 113811198828687) (lf 16912449603) (lf 113811198828687) (lf 113811198828687)) (lf 170428463464486) (lf 6376087639) (lf 3293473)) (node (lf 963853893275631750) (lf 6778626117) (lf 136904835899561) (lf 3359055)) (node (lf 6641602578041397330052) (lf 1695823) (lf 132507192107185) (lf 3449251))) (node (node (node (lf 13221798021) (lf 1925283) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 136903762043093) (lf 210014103650366)) (node (node (lf 82814444134824463330082835) (lf 131955757547606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094124083) (lf 1585320401457250336) (lf 3244331)) (node (lf 155037179789339) (lf 5302181895) (lf 68727060930661) (lf 3440987)) (node (lf 1035923583015338118) (lf 13893165199) (lf 2023669) (lf 3539327))) (node (node (node (lf 11208417415) (lf 15771959336) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 12765696389844703002650) (lf 3260675)) (node (node (lf 10182836929063844724740) (lf 15435915366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16980091067) (lf 1603336999258325028) (lf 3424567)) (node (lf 855771350710796430) (lf 180325276237892) (lf 132507057627309) (lf 3424613)) (node (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 16980582645) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 14227767363) (lf 84122371432583) (lf 84122371432583)) (lf 12550824083) (lf 16980386005) (lf 3211543)) (node (lf 1677910035) (lf 2105535) (lf 127008828350631) (lf 3227975)) (node (lf 1859747) (lf 1925339) (lf 132507192058063) (lf 3285391)) (node (lf 4094042157) (lf 5839151123) (lf 16712114409) (lf 1335454)))) (node (node (node (node (lf 2483101701) (lf 1597603) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 1540282755446259734) (lf 1711436586065690684)) (node (node (lf 44533509529617) (lf 125358553464916) (lf 44533509529617) (lf 44533509529617)) (lf 1396149972701069334) (lf 123710025195679) (lf 3309861)) (node (lf 18143619768329) (lf 6778560517) (lf 1117024664621465768) (lf 3424597)) (node (lf 3154452519) (lf 6375989319) (lf 9445818464107210014896) (lf 3391869))) (node (node (node (lf 2617319431) (lf 2031779) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 136903762043033) (lf 17249050865)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 12819325107) (lf 1153045214564909264) (lf 3178801)) (node (lf 1269909) (lf 56630687948871) (lf 68727060930605) (lf 3375457)) (node (lf 10920688686960707141640) (lf 8781650092566125265038) (lf 2007219) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 11879653521) (lf 14967070931) (lf 3416479)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 2072765) (lf 8707908163813707907236) (lf 3391803)) (node (lf 999903581552427150) (lf 180325276237832) (lf 8855504637150434525356) (lf 3359079)) (node (lf 1433773) (lf 132506252353741) (lf 16980549861) (lf 10201096216))) (node (node (node (lf 756688309476966532) (lf 15033172035) (lf 756688309476966532) (lf 756688309476966532)) (lf 29140480991253) (lf 2072801) (lf 3424537)) (node (lf 5838675991) (lf 140750240579760) (lf 8781695141208057757862) (lf 3408201)) (node (lf 29139809902597) (lf 7315529805) (lf 1080995317913600174) (lf 3408241)) (node (lf 7315234853) (lf 14430134419) (lf 16712016089) (lf 1597598))))) (node (node (node (node (node (lf 1204357) (lf 15436333158) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 1531270608053633044) (lf 8389615675)) (node (node (lf 13758472325) (lf 15436636262) (lf 13758472325) (lf 13758472325)) (lf 1387141674136010772) (lf 1135030266031145164) (lf 3277083)) (node (lf 118207768879251) (lf 811075) (lf 136904835916005) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 62129856716849) (lf 3539313))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 9076798002144061571270) (lf 9445872513900345131196)) (node (node (lf 936845489248256136) (lf 16644735060) (lf 936845489248256136) (lf 936845489248256136)) (lf 1384601) (lf 122609976598687) (lf 3408169)) (node (lf 1261025489527668744) (lf 125908377182341) (lf 876643) (lf 3408215)) (node (lf 6912598055) (lf 100949364644900102929432590) (lf 1007715) (lf 3539325))) (node (node (node (lf 9597689991) (lf 13087604776) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126800) (lf 1008925627905638552) (lf 17248952545)) (node (node (lf 29138736029715) (lf 138553498501216) (lf 29138736029715) (lf 29138736029715)) (lf 68723570860085) (lf 8634112179769926238370) (lf 3391797)) (node (lf 103364428988556) (lf 127007486173319) (lf 110016382146554406048989228) (lf 3514795)) (node (lf 11342766245) (lf 6510223437) (lf 2056419) (lf 123154966773776))) (node (node (node (lf 22541666164741) (lf 125356405981236) (lf 22541666164741) (lf 22541666164741)) (lf 434227) (lf 15101288661) (lf 3383707)) (node (node (lf 117108257235077) (lf 16912449643) (lf 117108257235077) (lf 117108257235077)) (lf 516155) (lf 61029808365607) (lf 3309885)) (node (lf 303139) (lf 1679555) (lf 62129856897103) (lf 3539303)) (node (lf 1532079) (lf 1008921229322190992) (lf 16443416757) (lf 125354526933016)))) (node (node (node (node (lf 1335431) (lf 2031774) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 14564368581) (lf 16980598971)) (node (node (lf 113810124972175) (lf 16107724912) (lf 113810124972175) (lf 113810124972175)) (lf 4228276247) (lf 53332690001999) (lf 3211553)) (node (lf 118208171532435) (lf 1859779) (lf 136904835915945) (lf 3293515)) (node (lf 125906229502117) (lf 1941709) (lf 13577312605488510795824) (lf 3506547))) (node (node (node (lf 13221601413) (lf 15435874339) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 9076798002144061472918) (lf 210014909087838)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (lf 136351522816152) (lf 193520556818512) (lf 3522857)) (node (lf 1269787) (lf 1630279) (lf 1925347) (lf 3539287)) (node (lf 127004935774343) (lf 14027448463) (lf 811059) (lf 3441023))) (node (node (node (lf 10134610055) (lf 125355600674856) (lf 10134610055) (lf 10134610055)) (lf 16174686383) (lf 1794139) (lf 3195139)) (node (node (lf 46730922074117) (lf 131956697071716) (lf 46730922074117) (lf 46730922074117)) (lf 1423205656064065580) (lf 59930162274341) (lf 3522869)) (node (lf 122606218076303) (lf 5436399685) (lf 132507057823949) (lf 3342691)) (node (lf 11342749833) (lf 6510223377) (lf 1859763) (lf 16644177936))) (node (node (node (lf 1677860873) (lf 131953475846196) (lf 1677860873) (lf 1677860873)) (lf 417811) (lf 1794261) (lf 3178773)) (node (node (lf 14295670933) (lf 16913465468) (lf 14295670933) (lf 14295670933)) (lf 105015844126878) (lf 1612349146650951718) (lf 3227973)) (node (lf 1351843) (lf 1794255) (lf 7449927759) (lf 3342701)) (node (lf 1053944579064430754) (lf 6107603027) (lf 16712130793) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 12080021539) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 1540282755446358086) (lf 208915598884972)) (node (node (lf 927837190414786694) (lf 16913031292) (lf 927837190414786694) (lf 927837190414786694)) (lf 170428463464470) (lf 6376054863) (lf 3326241)) (node (lf 1253401) (lf 5167947781) (lf 136905372803241) (lf 3178833)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 141303419347153) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 16107044899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 119311441764505) (lf 1720442135247568958)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 8254890043) (lf 193520556703776) (lf 3309867)) (node (lf 10671579283) (lf 6912925767) (lf 62129722662989) (lf 3490139)) (node (lf 1384489) (lf 16040845519) (lf 2056437) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 131952670539816) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 1827035) (lf 3293443)) (node (node (lf 10182981044251920580612) (lf 15772467302) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1548469) (lf 1603340847750348836) (lf 3473719)) (node (lf 999886538786652302) (lf 1477224662940811272) (lf 139104127590605) (lf 3457381)) (node (lf 876589) (lf 132506252353743) (lf 16712114405) (lf 10939990040))) (node (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (lf 837768498751226002) (lf 1843413) (lf 3277079)) (node (lf 47830433718291) (lf 17248542897) (lf 131407143297191) (lf 3293511)) (node (lf 1351717) (lf 1053962173398220994) (lf 132507192058031) (lf 3309935)) (node (lf 3288702989) (lf 14430150867) (lf 16712114393) (lf 11275583528)))) (node (node (node (node (lf 4630585349) (lf 14227767331) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 119311441748167) (lf 1711436586065690684)) (node (node (lf 82209907429036952849072136) (lf 126458065109076) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482921) (lf 123710025162959) (lf 3211559)) (node (lf 18143619751945) (lf 55531042086981) (lf 1117024664621449384) (lf 3473749)) (node (lf 56628003282983) (lf 7449731143) (lf 8892402629997261095088) (lf 3416479))) (node (node (node (lf 4764803079) (lf 16912449571) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 136904298930389) (lf 17249050849)) (node (node (lf 12013756563) (lf 15033262176) (lf 12013756563) (lf 12013756563)) (lf 12550824091) (lf 1859683) (lf 3211569)) (node (lf 1269901) (lf 56630687883271) (lf 62129722466349) (lf 3408225)) (node (lf 1333091880732508196) (lf 1712209) (lf 2056439) (lf 9664225296))) (node (node (node (lf 1140924423) (lf 13087703092) (lf 1140924423) (lf 1140924423)) (lf 16174686377) (lf 16846151899) (lf 3449251)) (node (node (lf 14295408787) (lf 16107044971) (lf 14295408787) (lf 14295408787)) (lf 12685058221) (lf 9003056068993060733092) (lf 3440955)) (node (lf 8191210140077751713934) (lf 180325276221448) (lf 9298240007368015970476) (lf 3408231)) (node (lf 1417379) (lf 123709085556881) (lf 16980549845) (lf 13087473688))) (node (node (node (lf 9731940485) (lf 15033983072) (lf 9731940485) (lf 9731940485)) (lf 33538661720085) (lf 16980287693) (lf 3473689)) (node (lf 5838659603) (lf 1597507) (lf 9076843046387410583718) (lf 3424585)) (node (lf 55528894308389) (lf 7315497029) (lf 1076488969238724782) (lf 3441009)) (node (lf 7315365933) (lf 8043744303020015894674) (lf 9445854497302812360920) (lf 14228373588))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d02478c337082d 0x23d633e88f38f2a 0x180c31948f78966 0x23ee1f6841891f3) (w 0x81e1038209028d 0x23f630b85a90805 0x197c33087a10e3e 0xc6426b87550eae)) (q (w 0x16a431948ff8a6a 0x240e3cf87529203 0x241613380d10505 0x1bec483c7ab0e49) (w 0xa62485c41d1213 0x1d8c36c84ed0b5e 0x1cac39686610cc6 0x198619b81a3083a))) (q (q (w 0x19e4486c7ab0da1 0x484488c297121f 0x2456068891384ce 0x1cfc48bc79f0f39) (w 0x12cc48dc6171233 0x1840338002923b 0x13742dc84e2923f 0xba40ce829489bb)) (q (w 0x1a6435a818703b6 0x192c328864d0ca6 0x3f409044e38006 0x248e2b286309243) (w 0xa5a492c9070cf1 0x1b64493c6330b56 0x1cb432f86630f5e 0x12741bb49298e52)))) (q (q (q (w 0x16c420c492b8946 0x24be1338296925b 0x1ea2498c3ed0809 0x24d63cd89338f56) (w 0x24de09b80dd028d 0x24e60828109002d 0x10a621485c3085d 0x185c217c9170ef9)) (q (w 0x169c31b45c38b16 0x22a42a6889c8c6f 0x1784477493b914a 0x1914463493d8bb6) (w 0xbb40f7493f8c76 0x1304274494185d6 0x25163d587189287 0x18dc27449478e4a))) (q (q (w 0x25263cc87088c6f 0xa9e15582a710b1 0x1ea44a5c7ab0e79 0x101a4a7c4b5129b) (w 0x1e242d94951928e 0x17642ff49538cce 0x255e3ca86c892ab 0x1caa4acc73d0969)) (q (w 0x13524adc7630f06 0x1e7c38d495d8b5a 0x13624b0c73f12bf 0x252c39249638a9a) (w 0x25963a387449297 0x259e32e86c70509 0xa9c3ec82a90fe1 0x25ae301862e92d3))))) (q (q (q (q (w 0x1c724b6c01b0509 0x1b34142496f8f2a 0x18ba4b8c7210cc6 0x25d620b89738b52) (w 0x12da4bbc7970dc5 0x25e638d865d0e7e 0x40a4bdc6030c61 0x94c0f746758cea)) (q (w 0x88410e829484a7 0x8863688294843b 0x1dea4bec2670509 0x1754439497f8f56) (w 0x177c45349818bb6 0x1cec38749838baa 0x26160ed83630d6e 0x261e2f085d510e1))) (q (q (w 0xe861d083a512e9 0xe960ed865b0d71 0x18d235cc5af09a9 0x12041bb49758aca) (w 0x1e7c363498988de 0x20f444980169317 0x1c843a386cc9127 0x25c64b88406931b)) (q (w 0x1d5c4c7c7830e3d 0x264e26a84071323 0x102a4cac5350fcd 0x1d1c390497992f2) (w 0x26662508428932f 0x1d444cdc7ab0eb9 0x267e3048632933b 0x76a4d0c5b1080d)))) (q (q (q (w 0x25fc3d446b78d6e 0x13a24d1c59112ff 0x13042b286670eba 0x1fd43fe8016934b) (w 0x42c08681070feb 0x21ec49c8800820f 0x9da086c107104a 0xaa415181b303ce)) (q (w 0x255c3d047fd82e2 0x269e3ca87a09273 0xa1c4d4c9390c35 0x14d426d87e69357) (w 0x1e7c35349ad8a66 0x118425449af8d8e 0x5740aa83b108c3 0x26ce24884169363))) (q (q (w 0xa0a4dac6670e4a 0x5743e949b78b62 0x16140bb81be9373 0x1ecc30b862f135a) (w 0x1e7c331879d0d5a 0x1244257873f0e8a 0x1d1630183430fc6 0x1d124d6c30b1311)) (q (w 0x190c3f987ef079a 0x17fc27a819b0c76 0x17644d684f30bd2 0x29c3db47458fda) (w 0x1d163a289689377 0x1ebc4dec7950e51 0x1e5437f49bf882e 0xd744e1c7411383)))))) (q (q (q (q (q (w 0x1b524e3c4b5138b 0xa5436ac7af0f2a 0x26ea4e5c6331393 0x1bec1ae805d00e2) (w 0xa6407989b89377 0xf344dd86670da2 0x89c13385a30fde 0xa8c0d987db045a)) (q (w 0x5c42fd8969036e 0x1e4c32849bb8336 0x273e00186b5139b 0x1f9a4cac4d91329) (w 0x82c2af49d189b2 0x1aa24e9c4d909be 0x275e3bf89d58f2a 0xd8c00189cd0e15))) (q (q (w 0x276632187ee939b 0xed41d483b11375 0x1d1421a830b0696 0x13cc197805909ee) (w 0x246e48d84ae8e8b 0x12dc4ddc9190c35 0x277619389d293b7 0x134a4efc2670501)) (q (w 0xb1430c49e18b4e 0x27964da871893c7 0x175c3f383190806 0x14cc4e849e787da) (w 0x100c30b83110632 0x1c9433387190f36 0xfb42488603082e 0x1c6c3cf86fc93a3)))) (q (q (q (w 0x279c4e887f293d3 0x13cc31d832f0fc2 0x8824e8c74509ea 0x16bc14a42218cce) (w 0x27ae133829493cf 0xb5616a82e303dd 0x1bea4f6c17f09a9 0x196c32c49ef921a)) (q (w 0x100c2d684d08cb3 0x196e32e871b0ea6 0x1ff42e984650c25 0x56c0ae80bb084a) (w 0x2594257442580b2 0x10943e949f18f66 0x17a40f3822f045a 0x18ec3f187ed09ea))) (q (q (w 0xc4426c49d193a2 0x5c44e881b293e7 0x27624e8c2a900b2 0x1f6c3f3817f11fe) (w 0x1f644e885db0bae 0x1f8431d87f30552 0x14cc4ca49d18e8a 0x1cb63a3872c932b)) (q (w 0x2ec08a49d98db2 0x27de0bf81be93eb 0x1f9c3ec817f11fd 0x175c3f982a90fb6) (w 0x1d143f085d50bb6 0x185a47fc6430fde 0xc444ca89f98c06 0x13cc19787f306aa))))) (q (q (q (q (w 0x1cfc32e879d09ea 0x12bc3a0865f0dfe 0x122432187ef079a 0x23fe31d88ff13a2) (w 0x17fa4cac60d0ba5 0x12ac2f489d1888e 0x1d1420988ff09e6 0x9ec26585b293f7)) (q (w 0x186c30b84050806 0x175c3f987e70c06 0x1e6c38c89fb0baa 0x19743c587250cce) (w 0xcbc24884170e4e 0x132e3a287e107da 0x132c4fdc2a30fb5 0x27f60bf84d68997))) (q (q (w 0x6cc117822d1371 0x108c02c81710552 0x132c3f185ff0842 0x132e47f84f30bd2) (w 0x25a248cc919096d 0x1d5420185ad13da 0xc643d0865f0e3a 0x176c3ed85d70fce)) (q (w 0x1d163a287e10996 0x1674113825f0365 0x185c29985350fde 0x13cc02c874502e2) (w 0x1f9c30188ff09ee 0x132c2ea87f30bae 0x1d1616282fc8997 0x12ca47fc3cd096d)))) (q (q (q (w 0x8142cd49ff9376 0x10d42ff4a018b46 0x28042b04a038bb2 0x7240d94a058b36) (w 0xaa40d941c9844e 0x218a504c171140f 0x136c15188ad02fe 0x198c35681c102ee)) (q (w 0x1cc1e6835d0e06 0x168c42588b50abe 0x28240ee8227035a 0x22cc1a583650752) (w 0x1640cd832f0616 0x13cc30a84f509ee 0x282e07e841c9413 0xd7437d86670e4a))) (q (q (w 0x283619783cd00e6 0x1074507c9d90531 0x1244508c0fd04ce 0x283250ac32f1427) (w 0x283650a88430922 0x168c50aca1310dd 0x89c506834b0752 0xcbc18582a30366)) (q (w 0x282402c819b02e2 0x1c0a504c4f309ee 0x28663568a178e8e 0xaa45044a1b86ba) (w 0x1a0e33286829413 0x8bc11684250ffd 0x228c15481b303ce 0x17fc5048a030842))))))) (q (q (q (q (q (q (w 0x13cc02c81710bd2 0x2292504c61509ea 0x186429985350b3a 0xa04364865f0f42) (w 0x89c13382fd058a 0x180c0b881b3045a 0x167250ec84902fe 0x287250fc23b0a66)) (q (w 0x175c430889d0552 0x16450485db0bb2 0x176e26584f709e6 0x164a504c07306b9) (w 0x286c0e04a1d879a 0x288618c840a9437 0x14cc29a859d10dd 0x289618c84029447))) (q (q (w 0x102c513c96f0f41 0x14cc1888a298c2e 0x1012515c4db09be 0x1e84390861b0b52) (w 0x1b24366865f0cc6 0x194c32880028d93 0x28be2eb8a2a945b 0x16c432f871d0809)) (q (w 0x1b2430d82830f42 0x28ce2eb84d89463 0x28d620589e906ad 0x5dc0bf8a2f1159) (w 0xfb44f28404946f 0xa142d8840493cb 0xbf251cc6c70e36 0x49a51dc22d044e)))) (q (q (q (w 0x28ec0d948f791ee 0x1640b88a31058a 0x176c26580d10552 0x11940614a3d8c06) (w 0x64c2e980170c26 0x7a40f382890516 0x11940af87f88513 0x1c3fe85d30c26)) (q (w 0x8bc1168289032a 0x6cc0ee81e703d2 0xa262eb861502e2 0x1582145c9e906b5) (w 0x28fe2ce85a3070e 0x210a520c2a310cd 0xa8c5114a438546 0x70c2d6823b09a2))) (q (q (w 0x1c6c3a986ad0806 0x1bf4381865d0cc6 0xc64521807306b6 0x136a3a9c19b1482) (w 0x180c30b85330512 0xefc2d14a238f3a 0xc441c583570abe 0x7a411384db09be)) (q (w 0xc2c0d9828903ba 0x185402c8171065e 0xd5e09c81588513 0x197437e80730511) (w 0x107c21084231446 0x12ac20085ff088e 0xaa451e832f0ea6 0x13dc27a85db0996))))) (q (q (q (q (w 0xc2c2f4805909e6 0x175c1548a3d1486 0x13dc279832f0ea6 0x28f426585db0552) (w 0x176e25584468513 0xd6a3a9c06d0249 0xc644334a2380e6 0x29061bf8616947b)) (q (w 0x1aba354c8f30d51 0x23ce0e186af8cca 0x21ba36dc6650db5 0x291643385350c86) (w 0xd72523c2e50c61 0x292e0398a49879a 0x1b3a526c0d112f9 0x1c8c52686658cca))) (q (q (w 0xc1418385b2949f 0x941e68a3494a3 0xc00e8185119e 0x1ad4329865114a2) (w 0x3d4291816703b6 0x185c52682e901f2 0x1e8436682950532 0x197c33186d10f12)) (q (w 0x1c6438e87210cce 0x28c416382c904ce 0x76a38ec0d10c06 0x1bf41aa4789939e) (w 0x21bc3ce83cd0cba 0x291451e86430c2e 0x102c321871c939f 0x180c4e780d10336)))) (q (q (q (w 0x132c19782890632 0x12243a084ae8e3b 0x273e37f84250cbe 0x8bc039835d100a) (w 0x6cc42783cd03ce 0x190c17a82a9119e 0x17a4197871d119a 0x185427a805902e2)) (q (w 0x1c7614484cb0be6 0xd4519838f13a5 0x6cc0ee81e9032a 0x17cc30a81710c86) (w 0x180c0688a2f038e 0xd744e787f8945f 0xf3403981e7045e 0xaa443788430366))) (q (q (w 0x28bc436864305ea 0x17a419785f30e3a 0x13d4279805902e2 0x1c7614486150996) (w 0x28e24e7c9c3096d 0xc4426f4a2f81a2 0x1c6c517840b02ee 0x1b241414a3981a2)) (q (w 0xf341aa46c98b56 0x1ad635a81da94a3 0x294e30b8a270809 0x1e6c20285a90c2d) (w 0x169c2684a558e32 0x1c2e385836294af 0x186a38ec2a30e39 0x1c6c3ce84030b52)))))) (q (q (q (q (q (w 0x1e0c3c0479d8cba 0xd5252cc7430f03 0x7242d14a5b8632 0x1ff42e94a5d82e2) (w 0x1b1c3cf867a8ffb 0x298648186fc94bf 0x1b1c38d89a10509 0x298e093867b0cba)) (q (w 0x1f2532c9030d4d 0x3441424a678052 0x29ae3c1870094d3 0x2fc13b4a6d8cfe) (w 0x29be0408210817f 0x29c632e871b0815 0x29ce039806f0f75 0x6cc51dc2dd1475))) (q (q (w 0xaa402c81710c76 0x49c47a84b694eb 0x28e63cf8a3894ef 0x138a53cc63b0bfd) (w 0x257c33d4a7b82fa 0x1934325800294fb 0x193603981c08c97 0x34418c817f14c5)) (q (w 0x1cc2eb898111a6 0x28fc0ee8a0694c7 0x5c40b087d104c6 0x216a503c64311d2) (w 0x281c5318a7f8552 0x10944084a078bae 0x6cc0f3822f045a 0x281c2ff84210552)))) (q (q (q (w 0x13cc02c81710bd2 0x190c47484f509ee 0x5fc53d442591da 0x3d407c81fb140f) (w 0xa644828a4d05ce 0x197436886c7052a 0x99c37d86fd0cce 0x216c43980731492)) (q (w 0x66c19782a90546 0x109444a883f11ce 0x26040bf88d2884b 0x29d421246c78bae) (w 0x1012212c4cb0e3a 0x1c6e33d865d0e36 0x106c38ec9070d89 0x20fe1f680fd149a))) (q (q (w 0x19fc355c7830d55 0x20fe197883e94c7 0x3f449089250835 0x28e4393492187da) (w 0x3f40bf841b11a6 0xcbc41f82a910b6 0x22e41f684f509e6 0x132c1518873084a)) (q (w 0x28e64da873c907f 0x99c53aca0f0835 0xfb441f898101fa 0x132c0cd832f1172) (w 0x3444f2483f884a 0x29ee3328a6893cb 0x2a062028a7d0241 0x15cc16589770ee1))))) (q (q (q (q (w 0x148c111839b0b06 0x23e431781ff0566 0x1ebc257861b0c2e 0x199c32f873d0f36) (w 0x12444d987250e52 0xfb4272832f0c06 0x59c0b58a688cbf 0xcbc4f2865e8e4b)) (q (w 0x197436982988cbf 0x28dc4d88a2f01e6 0x6cc425822f045a 0x34402c819b02e2) (w 0x200415482670c06 0x197c27a84f30956 0x218a27ac4cb084a 0x20fc32f84f50546))) (q (q (w 0x49227ac4cb084a 0x247c001865d81f2 0x13d2328c6530ca2 0x4ec1bb46538c76) (w 0x19f63ca867c8cbf 0x27420e4c1710391 0x109427a85d50ca6 0x13cc25585e90802)) (q (w 0x13d6185834a884b 0x49c329ca5f0509 0x168c1d4834a8e53 0xcbc50a47718616) (w 0x22d241fc4130ee2 0x281a3b8c83f0ee2 0x3d407c82e70482 0xa6414a81c30382)))) (q (q (q (w 0x199c33186d10d5a 0x1cc52486fb0e06 0x212c431866384ce 0x20fe43c88231162) (w 0x20fa48fc2670531 0xcbc21a8771141a 0x286a3b8c5d50bfe 0x16741df893b02fe)) (q (w 0x1cc33188a514ba 0x21d4450884910c2 0xa8c0e48771103e 0x66c2f4832f0552) (w 0x132c27b84f300b2 0x13de31d8615084a 0x106a3b8c32709bd 0x1cc092493b8b62))) (q (q (w 0x2746066812692ef 0x198a4f2c6431149 0x228443a881f065e 0x281e0bf81c08cc7) (w 0x132c0cd866313c9 0x22a414482a310c2 0xa62331c42509ee 0x2122333c6670da2)) (q (w 0x109433189e58552 0x6cc0f48988884b 0x1640b8830b0552 0x2626244842a8cc7) (w 0x198e21283430cc5 0x20fa506ca131171 0x284c32188b50552 0x66c26586630546)))))))) (q (q (q (q (q (q (q (w 0x1740534663865e 0x284e04080a4907f 0x252e20e894b0969 0x29250aca6d0249) (w 0x1cc5034a1b84b6 0x28de248884a945f 0x1fe40ad89f502b9 0x124420e892905ca)) (q (w 0xcbc331886301fa 0xec415184cb00b2 0x28324fac343076a 0x27d414488730336) (w 0x13dc265832f0686 0x280c1a542898546 0x21b44d6434b8616 0xa241a582a30cc6))) (q (q (w 0x17a402c84f3084a 0xd2e301861c8513 0x1bea144c2ab0511 0x1d6426b44258f56) (w 0x1eac35244cb8e8e 0x18e42d144f38da2 0xa7636d829c89ef 0x174a30ec5350c2d)) (q (w 0x1862160c2c1057e 0x1ce2331c53d0592 0x1872368c3631292 0xb6c0f747398f4a) (w 0xed432f42d385a6 0xc2c495815d02b2 0x24ae1c584da8cbf 0x275c0e1494989be)))) (q (q (q (w 0x27d61fb8410935b 0x134a506c5330421 0x1d541428a5d8b5e 0x1e8437687950d9e) (w 0x1e6c30b46cf8f4e 0xe1c2ce4a6d8a6a 0x298c0934a838b46 0x2a1e03981c3150b)) (q (w 0x70a544c343088d 0x16b42744a8b80e6 0xf441ae4a8d8836 0x2a462b2862e951f) (w 0x1eba4d1c9a30c5d 0x131427f4a938f2a 0xd7a54ac5e90a0e 0x269c3aa4a9793d2))) (q (q (w 0x2a6624f8426934f 0x2a6e1fd849b084d 0x185a54ec3fd0859 0x251c2024a9f8b4e) (w 0x1d1c3b24aa191f6 0x2a962b284ee9547 0x15f2381caa30e05 0x29841ad4aa38766)) (q (w 0x15bc2b8898494c3 0x2aa62d684ec954f 0x1dfa555c90906b5 0x12544c24aad8f2a) (w 0xdf429e82e705d2 0x1634318862f0732 0x1e543bd87af0b22 0x13bc3ae87610f56))))) (q (q (q (q (w 0x2abe2b286030346 0xcdc49889470835 0x1e543aa494787da 0x26464c884d08eab) (w 0x1ea2549ca930ec1 0x180c4d147a9928a 0x1d8e3c18762928b 0x12f24d1c4a10979)) (q (w 0x1862558c3d7093e 0xcbc2814ab38a6a 0x2ade1a984d6956b 0x1d5a265c4cb0e41) (w 0x2ab437f47218f06 0xf441af85930dff 0xcbc27f475780e2 0xcbc2764aad8336))) (q (q (w 0x2aee09c82c29573 0x8b611680550365 0x227a55ec54d0c4d 0x22d255fc8a50aca) (w 0x13427f4ac1866e 0x3a607484109587 0x2b1630b842f0b25 0xa563c3d106bd)) (q (w 0x180c56246598cb2 0x1c044c78402958b 0x263e038835e8e03 0x29a564c75f09d5) (w 0x1bfc1ae4acb8116 0x2b361e885650b22 0x13b2567c4c109d5 0x189a568c3370982)))) (q (q (q (w 0x1fba569c5330c02 0xef256ac7b70486 0x90c4764ad7811e 0x90c4524ad98fa2) (w 0x10941ad4adb8f86 0x1e543b044258eba 0x1d8626284f88ebb 0x1042550c3ed1541)) (q (w 0x132c2014add8056 0x2b7e2e384e08997 0x2b860168209032d 0x2b82116c1710459) (w 0x5cc13b4ae182de 0x184e298861284ef 0xd322bfc52d0afd 0xc3c263434d8616))) (q (q (w 0xffe18683fe898f 0xcaa194c3090651 0xc24196432b8612 0x6ce0b881b2865b) (w 0x15f20dac1710369 0x14ac2ae457d8a5a 0x157e295855e8abb 0x65a2b0c52b0ac1)) (q (w 0x5bc0ca419782de 0x6660b78198832b 0x1b1a501c5eb1405 0xafc05f46c78baa) (w 0xafe2968aa2817f 0x15222a5c5230a95 0x148c2a345498a46 0x6ae0b481aa8a8f)))))) (q (q (q (q (q (w 0xd02190c3010641 0x14942b943418606 0x130e29384c28ae7 0x6220c3c167030d) (w 0x178c3b8418982ce 0x3a62f380e88ee3 0x27721d0c4970741 0x90c3ab49dd8bc6)) (q (w 0x2a8e2928aa68eaf 0xa271c16709c5 0x193c00146578cae 0xe32a80028c9f) (w 0x76a05ac66d0169 0x1acc0ed46558d62 0x89635d822483b7 0xae2336c6dd0571))) (q (q (w 0x1b8415c46b18dbe 0x1ace38383628573 0xd8a35dc70906c5 0x1c3c1b146dd8e1a) (w 0xd8e38883628dbf 0xe9a1c0c7130701 0x1cc422a43a78e2a 0x1c1e39984548dc3)) (q (w 0x1152384c73708a9 0x1d2c26144558e6a 0x1c3e3a784c28e1b 0x16ca261c74d0985) (w 0x1e342d947118f16 0x1c563c885b28e27 0x2d22d9c78f0b65 0x1eac1d340b58f56)))) (q (q (q (w 0x1b863d586e0874f 0x1c1a336c79f0cd9 0x1e7c38847078f3e 0x8963c182248e23) (w 0x19a2389c7950e25 0x1d1c34046698e8e 0xe063a383808d03 0x19aa384c7470e11)) (q (w 0x1bb415c466b8dda 0x1bb63cb86f08573 0x1aca32ac7970ca9 0x1e6432746b38f2e) (w 0x76e3cc81da8c9f 0x19c235dc7990d75 0x1e4c34d46718f26 0x1a863c986a08d37))) (q (q (w 0x1bd2377c7930ddd 0x1e4c38646f18f26 0xe3ba80028deb 0x1a2236ec7750db9) (w 0x1cec34a46898e76 0x1bde39d86f68d2b 0x1b7a32bc73b0cad 0x1bac34546df8e76)) (q (w 0x1ba637586e88d17 0x1b0a34bc6eb0d2d 0xdb400b46c38dd6 0xc36186801686db) (w 0x5a184c309002d 0xbfc00b46eb9116 0xc2e185801685ff 0x5a187c30f002d))))) (q (q (q (q (w 0xdcc00b436786ce 0x1c36423801686e7 0x5a398c883002d 0x225c00b473390ee) (w 0x1cde44780168e6b 0x5a39dc87b002d 0x1f7c00b4747910e 0x1d3643f80168e97)) (q (w 0x5a3a7c85f002d 0x541bb40178f82 0x1dd640e8376802b 0xdda005c00b06ed) (w 0x20d43ba40118022 0x131e0ba84c686ef 0x1baa05fc173017d 0x206c17f46eb9066))) (q (q (w 0xc3e0ba830e85ff 0x130a387c16d0e1d 0x5b437a44c382da 0x1c3640a870c8deb) (w 0x1cca398c82d0e61 0x210439a47339042 0x1cde41c87368e6b 0x1d1a39dc8250e75)) (q (w 0x1f5c3a547479062 0x1d36414874c8e97 0x5a3a7c8190e9d 0x1ae414040178f72) (w 0x1ae64c5890302fe 0x2c00880151125 0x2974140477591ca 0x1e9c3d086650eaa)))) (q (q (q (w 0x1e0e0bf85350c32 0x1ed43c5c6db052d 0x7e41bf89848f1b 0x1e3e26984d50a46) (w 0x10741fa83391459 0x159443447918832 0x24a447d479390de 0x1b2c39084d28f2b)) (q (w 0x5fc3c182810b4e 0x1e0e3c185ab0a6a 0xa5a3cbc5630c61 0xcbc525479984ca) (w 0x1eae3c08a1c8f3f 0x240c48b8a9f09a5 0xfc41f789cc8f73 0x1f7e1e6835e8f83))) (q (q (w 0x29f4205481d8632 0xd7a42fc127108f 0x12242184877939e 0x172428184af045a) (w 0x14cc2b186270b8e 0xa0a116c5930b22 0x21ee4c5895f1342 0x1e22364c6c91461)) (q (w 0x7ba43fc19f034a 0x28b2441c257049a 0x68c275488781ea 0x267a445c4c10aca) (w 0xf2c1b1488f891a 0x18243704897878a 0x1c42370c4ad112e 0x164c2c884cd0c52))))))) (q (q (q (q (q (q (w 0x195c05780b10dc2 0xa5c17383a50d6e 0x6840ce828d04ca 0x70c0bb817b0302) (w 0x31408f8119038a 0x70c14981228163 0x1b8631684ae899b 0x2ce14b80b30265)) (q (w 0x225c4cfc6090c5d 0x162a4d0c4ad0b0e 0x123431686df0a6e 0x1adc4d084af0926) (w 0x1e3a4d0c2e7074a 0x9b40dc86330926 0xa5c14d85ab0b5e 0x8fc08c89a1111e))) (q (q (w 0x12344cf478f8482 0xe924cfc587112e 0x161c44b86310c16 0x68c56749a1911e) (w 0x28761388aba939f 0x28c617e88830c1e 0x2a7e09282930385 0x134c25f851f09f5)) (q (w 0x16140db819b0372 0x18c2553c5810ac6 0x2a9a569c58b15a6 0x18b425a4aa78bda) (w 0x1f042024ae38b22 0x2b9e1e283cb15cb 0x2b9a370c6e10b21 0x2ba60338061023e)))) (q (q (q (w 0x6040d080c90f11 0x7140e184cd02f6 0x14dc2b58ae4899b 0x19c57485930b22) (w 0xb0a574c11f00c2 0x7bc09b82730c1a 0x23c04688930eea 0x1fc04180810116)) (q (w 0x239441e80a9014e 0x2bac1df86e095d7 0x174574895f0e7e 0xb9c17482e5099a) (w 0x203c44888e31076 0x101a575c1610f9e 0x28b42c983f1099e 0x6040d086b515ce))) (q (q (w 0x2ba40e281c302f6 0x19e44af890d0162 0xba42f08aeb0cf6 0x2244471883b05ce) (w 0x133434187868163 0x20ec17382e90162 0x30a058c89111c6 0x4dc13983fd021e)) (q (w 0xf3437044cd81ba 0x1ab44ea89650efe 0xbec46880730162 0x239444187ce8163) (w 0x1a0c54f46e1907a 0x1e1c5714a9f8d5e 0x1cc54f4ae38e92 0x2c4571c3cd15c6))))) (q (q (q (q (w 0x46414b40b1914e 0x18cc48085ab080a 0x1e641464ae7895a 0x27323ccc0c50232) (w 0x152a4e6c1810a6e 0x102a574c6df0eda 0xfbc2024aeb86fe 0x182c15c813315db)) (q (w 0x1b9c35b8687059e 0x3d414886570006 0x6840ce87990246 0x70c0bb817b0302) (w 0x178430a8279038a 0x2732148c6830db6 0x164c2c880f50ad6 0x24cc3c08123111e))) (q (q (w 0x68438c871f0f32 0x7140e1829102ee 0x178436d868300e6 0xae644888e31076) (w 0x133c0d087c10805 0x1a1e0e281c30302 0x19c030811f15c9 0x164429b856b0d0e)) (q (w 0xae439187870b26 0x2244471883b079a 0x2cc336468791a2 0xe94167860b04da) (w 0x15b41b1868b0dd2 0x164429c85370ad6 0x1dfc4478ae70b26 0x27544af890d1266)))) (q (q (q (w 0x234434386a70d4a 0x9e441d88e31122 0x3e432c40b38c2a 0x49c09280cf0192) (w 0x3d40648120859f 0x19c03086588cdb 0xb3e33682cf0d0f 0xb3c336c897096d)) (q (w 0x223c4a684b28d17 0x15ac1b146e9891a 0x1e042c985910a6e 0xb3c34588970e86) (w 0x9b407a82968f33 0x6840ce83a50cb2 0x7140e1818102f6 0x2b961378296939b))) (q (q (w 0x1a1c4e64ae781ea 0x19b4355868795ce 0x19fc33e890d0e82 0x19f637487990cf2) (w 0x20ec471889111a2 0x2c645380b10166 0xa42059c48d0965 0x238c41d86af00e6)) (q (w 0x1e7c11642919122 0x2b4c2b288db0bda 0x1d2438282e5036e 0xa441e687b50f0e) (w 0x203c51882e50bc2 0x20f447281610f9e 0x1a1c4478896845b 0x1b6c35789330572)))))) (q (q (q (q (q (w 0xb9411687230e32 0x58440787cf1462 0x2394471883b107a 0x2344571822d9122) (w 0x238c41d822d0cfa 0x1012116c8d11122 0x1cf44af89331202 0x22da148c4b30e7e)) (q (w 0x2c645380b1045a 0x19ca116c0b30cd9 0x68c27642b98006 0x19ce03981c48cdb) (w 0x19f636d86af0d0d 0x1ba625384a50ee9 0x2c617084830161 0xd7a3ccc5ab0529))) (q (q (w 0xa623cfc0730632 0x14cc2c549cd8342 0x2b8e04080a095a7 0x12da40ec0731039) (w 0x3e44434aef8796 0x268417383a4910f 0x1e3c205499f933e 0x240c49987430efe)) (q (w 0x29ac4e086db12be 0x1e7c38286fd0df6 0x238c41d83cd0632 0x236a3c7c8d11122) (w 0xa544458631154e 0x240c486899b1266 0x19e4305826d05ce 0x8b434583a50cf6)))) (q (q (q (w 0x20ec120823f0166 0x8b6468889111c6 0x24cc4e0899f0f3d 0x8fc116873d0e82) (w 0x2244471883b0482 0x1ba2116c78f11a2 0x494079843108fe 0x249a345c3f700e6)) (q (w 0x1d2439e86db1266 0x249e24188a68f1f 0x2c605888b7045a 0x220444a853509a1) (w 0xb2a116c301060e 0xadc32a899f8dc6 0x268631086170a52 0x185a553c2e505f9))) (q (q (w 0x129c2144af18a52 0x2bd6303861a95e7 0x26843d089c11039 0x234429a883b04f2) (w 0x2c44778241047e 0x2bde2378774903b 0x2b9c06c80f90245 0x18b433786f30682)) (q (w 0x1b6c35986bb1116 0x1e6c4cd87a70d06 0xc7418a848d0746 0x162c0398a4b06be) (w 0x207444888e3095e 0x1e8c3c087a11382 0x20ec4d087a512ca 0x234429a8241047e))))) (q (q (q (q (w 0xf3413c80b111de 0x268629a89f8903b 0x1eac3d149f991a2 0x2074477853513f2) (w 0x1dd2058c0b111a2 0x44444947ab8902 0x864318481d821e 0xc0420149f9842e)) (q (w 0x18043cb4af9860a 0x1acc3b4854895f7 0x2bf629181f906fa 0x85c10a879913f1) (w 0x91c32a86bc8f33 0x2c0601184d695ff 0x2bee3138afb0b41 0x152238bc6b30e2d))) (q (q (w 0xc04511454983f2 0x149c2694b038606 0x2c1e2d784ec960b 0x2c2610b82150535) (w 0xa52585c1810381 0x148c5784b0d842e 0x5a40b381c095e3 0x150418f865a961f)) (q (w 0x36615c80d89623 0x2b3a021c04309d9 0x49a15cc219042a 0x1f02589c067019e) (w 0x2be4202840b063e 0x10e0208042962b 0x2c0258bc4c109a1 0x14943174b018302)))) (q (q (q (w 0x1cc5874b198a52 0x2c7630586329637 0x1862582c5231609 0x186258fc54303ea) (w 0xf041ae4a5794ae 0x36605680d89643 0x2c7a591c3cf06bd 0x18432e49e193c2)) (q (w 0x2c9601081c08cbb 0x2c00a80110e61 0x60403381c4964f 0x2cae0dd82989653) (w 0x10a2596c6810241 0xdf432d4b2f8912 0xcbc5974b3186f6 0x133c30b4b2f81e6))) (q (q (w 0x1dce3b985729667 0x134259ac4930c65 0x18c259bc5230a4e 0x4fc0524b398c16) (w 0x129c1ed81571677 0x2cf6088808b0022 0x2cfe04783db0149 0xef25a0c563148d)) (q (w 0x23c1ed85750686 0x120c3e843bd894e 0x1b7c3b685469687 0x2d1e3bc8572968b) (w 0x2d2604085530421 0x4439d4b4b9282 0x2d3645980150016 0x51a5a7c9c306bd))))))))) (q (q (q (q (q (q (q (q (w 0x2c2c5164b5181d6 0x12da585c2930d6a 0x69427649c5938a 0xcbc145840296a7) (w 0xc64215842907d6 0x18ca145c8a7089a 0xfbc2014b558f6a 0x1c2c573865096af)) (q (w 0xc7418a86db0d06 0x1cc25b88770e92 0x121423887748ca3 0x2074374842896b3) (w 0x19fc535835e96b7 0x7e40f989e096bb 0x2d7e48b890313c3 0xb9c1748363074a))) (q (q (w 0x12dc32883150e7e 0x91a5b0c07310ee 0x1b6c5af89330f32 0x1e6638286fd0df6) (w 0x2d7c4868b09048d 0x2c26092867b0cf2 0x68c26a8a650381 0xd6c1a08b638982)) (q (w 0x3e45168181063a 0x1b0c3cc8b0901ea 0xf1c38583630de2 0x1b0e0398b61079e) (w 0x12dc3288a9f0e91 0xba41d2479980e6 0x185c343854305ce 0x19fc48b890d0d56)))) (q (q (q (w 0x1a1e301867b0cf2 0x64449846f1679 0x229c06c84cd0902 0x19740938125059e) (w 0x1f3c1b182630d0e 0x1b0c3cc83cf078e 0x9e4249848d101e 0x224447288e31076)) (q (w 0x234405888eb116e 0xb9c58542cf80e6 0x23e407a85430446 0x197409286170c5e) (w 0x1a0c35789171266 0x12cc3a4873f0e7a 0x238c41d8603059e 0xb3e03988d11122))) (q (q (w 0x273c378865d0681 0x18b438586831336 0x194418a87490e7a 0x1cc4e28877096e) (w 0x238c41d848d0926 0x1132328c8d11122 0x13c43ba842708fe 0x1724306851b0aea)) (q (w 0x189c2d285a10b7e 0xefc17e89410aa6 0x12ac08b823b0ca2 0x22dc472883d036e) (w 0x23bc31e82d9127a 0x122405888eb059e 0x20ec3cc44f1901e 0x124c468889111c6))))) (q (q (q (q (w 0x1ed457d4651891a 0xb944a0867d0aa6 0x1f3c1b1826305fa 0x19441df83cf078e) (w 0x124c246880f09e2 0x2394471883b107a 0xb6449e88d11122 0x23ac16788ef0c7a)) (q (w 0x68c0e044f18162 0x17b414688db02ee 0x229c407868b0b8a 0xd743cf80c5065e) (w 0x1a0c35789c1024e 0x1cc25887490e82 0x15d424287748ca3 0x16942d0860d0a36))) (q (q (w 0xbf44a085530c4e 0xf3c3e78263101e 0x18f42788651077e 0xb3c477893d05b2) (w 0x2344472883d036e 0xb3e05888eb116e 0xbf2278c9a709a1 0xba435b460d84c6)) (q (w 0x19f62b1862e8ca3 0x292343c48115ed 0xf6c1b6868b80fe 0x12042378b3d011e) (w 0x1334472883d0d0e 0xe14052468784c6 0x51c22d8149090e 0xa2c40e80eb00fe)))) (q (q (q (w 0xb5c46884ab0c2a 0xa2c5ac88ee8517 0x1a1c13185ed077a 0x10a44cd8ab88d87) (w 0x3ac205881d0e32 0x16d42e2828d018a 0x12ac22682d70516 0x234426088a70632)) (q (w 0x18f45a582fc8517 0x2d8c0bb828b11de 0x20f436188db0346 0xc6413182d711ca) (w 0xa2e4688687114e 0x22c0a78b5100f9 0x20c1f080a50152 0x45c039828b0dd2))) (q (q (w 0x1f3c13182d7036e 0x23ac1678161101e 0xcaa058c0b1116e 0x384145c4110712) (w 0xf6c05140e1800e 0x183c31342cf811e 0x1a1e188835a8657 0x1d9a361c95d0805)) (q (w 0x123436f46f18db6 0x123438547998926 0x88435248778926 0x2c3c53284d48443) (w 0x49249ec16702da 0xea41f249a794c6 0x96412781ee94c7 0x2ae63798340953f)))))) (q (q (q (q (q (w 0x2bde09388f50969 0x2bee21885cd09fd 0x12ba058c2a30161 0x14d432d4b09969e) (w 0x14d4301891a9617 0x240c2684b0f879a 0xa3457081469697 0x2d3e302861695c3)) (q (w 0xdda5a8c13b028d 0xc3c1858173132a 0x13e411881b2932b 0xb841464b6189fe) (w 0x2d9e4b0840a96cb 0x184a263c52f098d 0xff41864b6988b2 0x12cc4a6862e96d7))) (q (q (w 0x2dbe04680a496db 0x253447c4b7184a2 0x2dd61d6857c96e7 0x2c8a5bbc6f90681) (w 0x15042684b2380de 0x2be443a4b79862a 0x2df6197842696f7 0x195c44381a90531)) (q (w 0x13a25bfc6b70d6a 0xd525c0c39b072e 0x12d25c1c3030602 0x170a5c2c161079e) (w 0x25a5c3c5650c06 0x25e0ac81570466 0x16425c4c5d90821 0xcdc5664b8b8f02)))) (q (q (q (w 0x2e36026834c959b 0x1062561c04b1585 0x10625c7c73d120e 0x2e3c2594b918b52) (w 0x10ac1d8834c971f 0x17ac1fe842d1727 0x159c19984e8972b 0x164452c84b6972f)) (q (w 0x246648c862094b3 0x23c25ccca37095d 0xc642654aa99552 0x13e414484fa8997) (w 0x2e7626284da9737 0x2e7e28384c51465 0xfdc2164ba18a66 0x14cc1df85a09747))) (q (q (w 0x2e9e19b841c974b 0x17a428384c51735 0x2eae2b5862e9753 0x1e4407b80fb0cb1) (w 0xe9a5d6c70b06c6 0x241c2b583310742 0x256c27443a19266 0x2ebe4ad84ec874f)) (q (w 0x2b1a4bfc97f0b15 0x266c5464bb180de 0x1bec1ae4a8d920e 0x2ed654986309767) (w 0x10125dbc4c109a5 0x3f420d4bb988a2 0x175c26285d29777 0x2efe1338282977b))))) (q (q (q (q (w 0x2c0a596cb2d0d99 0x1d8c2764bc194d6 0x211c0904bc38dae 0x2be638f8af8908f) (w 0x2eea5e2c5631751 0xa0a5e3c3050606 0xc0c528498d931a 0x2540ae4a518602)) (q (w 0x5400582fe9793 0x1bea5e6c3d71797 0x17b421649b5936a 0x2f461058194979f) (w 0x2f4e18383030cd9 0x2f225e6c3dd1799 0x1e2c3974bc98946 0x2f561ec84bc8f17))) (q (q (w 0x10b25ebc6650eb5 0x10aa5ecc42b0762 0xa0a5edc5eb086a 0x2f7e4a98bdd8d8a) (w 0x7125f0c5e90bfd 0xaac4484be38d4e 0x2f9e154884497cb 0x2eec3958a6b1606)) (q (w 0x2c0e3ee83050606 0x2f325f4c2a310b9 0x285c5c14bcd9112 0x13a45f6c76517d7) (w 0x1d9450b8a2297df 0x2fce133871097e3 0x2eec393895f16f5 0x17a428585fe96f7)))) (q (q (q (w 0x2f862838be097eb 0xc1c18282670b65 0x19941424bf78c06 0x109c02b842a97f3) (w 0x4441a2842897f7 0xfdc21a8bfa97fb 0x2fdc42e4bff8bd6 0x6c41db857c97ef)) (q (w 0x10c2600c4ff09f2 0x19042ff4c038222 0x2112602c5eb0872 0xaa444687dd1496) (w 0x301e18186430556 0x18ec1518bf71129 0xd6c4848bba97ef 0xc1406884069213))) (q (q (w 0x1c841164c098602 0x303603781249817 0x12ba1a2c3450861 0x445e64c0f877e) (w 0x2f2e0088bca979b 0x2f32195c54d0655 0x1fea5e6c3d71112 0x22245e54c118946)) (q (w 0x304e107855e9797 0x2af23fdc49d0ff5 0x26342034abd8bba 0x142c5e98884931b) (w 0x1fec6088bca982b 0x157a3fdc47b097a 0x19143fd4c11841a 0x2a5411647fb9122))))))) (q (q (q (q (q (q (w 0x70c5e9819b110a 0x1bec35789031336 0x1c41ac87050dfa 0xea444687bf0486) (w 0xc0c5e58bcd07b2 0x11ac30a83bf0602 0x2202116c8910ff6 0x66c4428a95144a)) (q (w 0x257c4cd81c317a6 0x1c1437e86fb0d5e 0x1efc121807106b2 0x2f341ec83a9111a) (w 0x11d423488751796 0xefc18083050606 0x224411688950ff6 0x21141548890845b))) (q (q (w 0x269437d422d845a 0xc1c1818bee86b3 0x8b23dfc8850aca 0x2dea116c7fb070a) (w 0x10e443c8303060a 0x8b421f84430fba 0x294443e422d9122 0x2c23fdca6b045a)) (q (w 0x21f415287dd178e 0x1fee3fd872b045a 0x221444acbed17a5 0x21f41e687fb0a0e) (w 0xf3444a47fb845a 0x1d6244ac22d10fa 0x141c44089ed17d6 0x1fec42e8895110a)))) (q (q (q (w 0x21f41e683070602 0xd645c147fb845a 0x8b443e83cd0606 0x143c44285151102) (w 0x2e0a1acc7fb108a 0xc1418183cd136a 0x2fa23fdc22d10fa 0x292c37e895f1812)) (q (w 0x21f421e87dd0606 0x17fc43a8be7045a 0x1fec43c85eb1406 0x175c605435986b2) (w 0x21d457c83590baa 0x163a1acc3590bb2 0x285c603458f8f02 0xd64116887d17ee))) (q (q (w 0xd664a78634845b 0xf843fdc0830151 0x22561558b02910b 0x26966048bc10e3d) (w 0x2fa23cbc7971751 0x21e45018875134a 0x190c15587dd112a 0x305244ac22d111a)) (q (w 0xc0c0398895084a 0x1f74116888d0602 0x190c501422d8556 0x8b61168be6884b) (w 0x109a28dc1b70a35 0x8b44484895869a 0x26961fd842a845b 0x6524b1c5dd12c5))))) (q (q (q (q (w 0x24b414c42098412 0x2c00a8732936b 0x2daa528c8a30022 0x17b4214842b0692) (w 0x8ae115857c95f3 0xd6a124c24904a5 0x94e56883370376 0x2c0e17382e91309)) (q (w 0x24724aac43f12a9 0xd40ca4b6b8c06 0x32c069865896f7 0x4400a874a9707) (w 0xa5a5e0c7ed0016 0x241c48680fd125a 0x34424188a4978f 0x2f36164861a9797))) (q (q (w 0x189a2adc55b09c1 0x2f4e2dc85c705ba 0x1a6c08089cd030d 0x2f9e35b86b50cae) (w 0xb2414081fd0c41 0xd7a310c9171316 0xf344e24be99432 0x3a622080e897d7)) (q (w 0x10625f6c31909a9 0x1b4093497392e6 0x283e507841897df 0x16425fbc2a31075) (w 0x30265458c0793ae 0xca2605c6d50c61 0x266c2754c158716 0x30662448a90982f)))) (q (q (q (w 0x18ba60dc6ab1635 0x13d260ec6030922 0x308627d8c1f8766 0x162a611c2ab1075) (w 0xaa44094c258ac6 0x20ec614cb1b184f 0x3f414c86d70d56 0x308c3ea816b02d2)) (q (w 0x30ae24884ae9847 0x1b2a616c2ab0fa9 0x1c946164c1b9836 0x2e7a392cbf7102e) (w 0x18243884c2f881e 0x30ce58d87d49863 0x70426a835109d9 0x1b2c4cd86ab0e42))) (q (q (w 0x5b40b381690d8a 0x1b2c3558c2882d3 0xaac3ea8167149a 0x2e220b6cbf7102e) (w 0x24f41428311018a 0x20ac417807302d2 0xaac288850b0faa 0x207c1fb84351406)) (q (w 0x190c154881302da 0x2fdc40b816702d6 0x2c6a0b4cc231046 0x209c1e6807317d2) (w 0x314208831108ee 0x17641fb8169106e 0xa146118823086a 0x2fdc40b816702d6)))))) (q (q (q (q (q (w 0x59e6168c271836 0x1b2c35582ab1865 0x207a0b4c2a91026 0x59e0b481670e4a) (w 0x16742d283ad0afd 0x5ae01a832882d3 0x5b626d84d9090a 0x1c9655e85c70bba)) (q (w 0x1f5633282c50501 0x2fc09d86130ba5 0x59c41d48138582 0x1f765f287dc82cf) (w 0x1bd2261c3070985 0xc1c38746f5860e 0x1c3e1c98c12860f 0x2e6a40bc3f717b5))) (q (q (w 0x1774195481f8bd2 0x208e2f48bbc8657 0x2bf2070c5e701c1 0x345ca48278b12) (w 0x20be2918ae89057 0x14021d0c4970741 0x38227ec4fd0b82 0xf0c1d040e187f2)) (q (w 0x140616e8a308743 0x27b241bc0b71539 0xb2457f483b8982 0x1e2249ec167058e) (w 0x85c15980ad0086 0xa640df82850502 0x1b6c357866513d6 0x1e260b381a304ce)))) (q (q (q (w 0x1e240df81f50501 0x68c13386af0cca 0x88c11081be8f13 0x8864e781a30572) (w 0x8c02180ad0cad 0x243414284d50532 0x1a9c352898b1206 0x5fc260822d04ce)) (q (w 0x1e22021c1670346 0x8b4133866512da 0x1d6c1a884d4815b 0x10c0e080ad815a) (w 0x13040d184ed0d6e 0x14940bf82670442 0x2b23c4c167139e 0x13b40e089cf0a4a))) (q (q (w 0x1bd2056c4c10346 0x88c15986b51546 0x185c47c862f03fe 0x1c4438387b315e2) (w 0x23ec393872d122e 0x8b413780ff015e 0x1ad2057c16707da 0x18bc0ff82230566)) (q (w 0x1ecc578861711f2 0x106c393872d122e 0x19c432583390202 0x19c60b3822d0cde) (w 0x23e40ff82b30ca1 0x245c3d98af10c2e 0x19460b387270e5a 0x2c6430b81ff0d69))))) (q (q (q (q (w 0x1c444a987ad0f36 0x59c14782b305d2 0x1c4413d80d492db 0xc1c4b686330f5a) (w 0x19643288417066e 0x40407e8a2d0cae 0x3560b38671045a 0x15ac36f813108a9)) (q (w 0xba432a87690a8e 0x23e431781ff0566 0x1ecc3448af10c2e 0x1cb44de8651122e) (w 0x2bc06a88fb0e4e 0xc6c18c83ed045a 0x254a057c1670626 0xa3c32c80d5860e))) (q (q (w 0x23e419c833701fe 0x241c49984170832 0x101213dc167045a 0x1e6c38c861b015e) (w 0xfb418c831b04f6 0xc1c29a8572815f 0x7fc2d983a50ef2 0xcdc14782b305d2)) (q (w 0x2c6430b861b0662 0x105c20c88f90c5e 0x265c48389330f4a 0xfb405784030e32) (w 0x61414240af82ce 0x115654b840284f7 0x1c92328c3ed0632 0x1982338c6390a9a)))) (q (q (q (w 0x94c26a472581fa 0x243448389b484a7 0x27b61c4816a92db 0x2f5c26a4a3189b6) (w 0x249447d4a9d850a 0x3f44a349258242 0xacc15a8294928f 0x279e4f384ea95d3)) (q (w 0x246257ec219042e 0x13a248cc3cd0a6a 0x3f40914b1b866e 0x2c9e4668b26972b) (w 0x1cfa5cdc0f70831 0x2ef629a88ff0f72 0x13425edc3370835 0x2f962d683150a6e))) (q (q (w 0x2fa656886f10531 0x2fde07f826f0531 0x245c4af8a410805 0x306e0f981889827) (w 0x1f361e683cf0f99 0x1642228c451095d 0x2eaa611c215043e 0x7e44174bab8b52)) (q (w 0x40a613c58b0b22 0x40e14b82950082 0x59c24a84971309 0xf7c1ec800a9853) (w 0x2abe0b38aae985b 0x21fa551c1671545 0x59c325487f82ce 0xe0b380028c97)))))))) (q (q (q (q (q (q (q (w 0x1f02327c1670c9d 0x59c32c47c182ce 0x28b60b38a2c8cb3 0x1ada32bc1670cad) (w 0x59c1d246b782ce 0x1ad60b386b4874b 0x76a32ac1670ca9 0x59c3c841db82ce)) (q (w 0x2c560b38b148f23 0x2bfa4c2c1671309 0x59c06c4aff82ce 0x221e0b3888681b3) (w 0x2eb25bfc16716fd 0x59c5814bad82ce 0x2e0e0b38b829607 0x16920b3c16717cd))) (q (q (w 0x38c4494be7877e 0x1a8c0d54c3381b6 0x5fc42546a38cae 0x15fc2cf4c35915a) (w 0x30e61e688ea986f 0x30ee0c386570d39 0x249261ec3cd0b21 0x443a6492581fa)) (q (w 0x30fe46080150016 0x2f02620c65906c5 0x13aa621c48508e2 0x31164cd82990b5e) (w 0x15c41748c0b13d5 0x5fc1424c0b834e 0x25a4624c267188f 0x31362a089849897)))) (q (q (q (w 0x30ea530ca6109a1 0x30ee14082830042 0x816106820505f9 0xcdc19c8b83060d) (w 0x6bc1a484fe841b 0xc4c62041af8bda 0x171c2e782c2989f 0x2ad60cd8ab48587)) (q (w 0x314613380fd052d 0x14ac29885dd0c4d 0x5ae0b584da98a7 0x14b45048ab51515) (w 0x66c27d4ab58a5e 0x315e0bf81c498ab 0x316627d805909f1 0x300a62dc52f0a5a))) (q (q (w 0x13d42814c038692 0x180c24880ae98bb 0x31862ea862698bf 0x18c2631c1a313d5) (w 0x180c4914aa39546 0x14ac2988c609247 0x136c1518b7a98c3 0x78c2eb85111466)) (q (w 0x48a632c52f0a56 0x31944724c6781a2 0x31a613b85d298cb 0x2252635c6830245) (w 0x31b62f58bff07ee 0x314e47482dd18a5 0xf2c637c53d1309 0x1634173839d091a))))) (q (q (q (q (w 0x318c277862f0b22 0x24344cd89330f0e 0x302c54586a50d5e 0x2f04151886d0346) (w 0xdc41b5823b0556 0x2154444852106ea 0x2384301856511ca 0x18ba638c8cd18ca)) (q (w 0x24cc14c84ef165e 0x2a2c352890d1336 0x2f0443681a304ce 0xdac21c82ab0546) (w 0x31ce2b2837506e2 0x99c14c84f31515 0x2f0443680fd0346 0xdc41b582ab0546))) (q (q (w 0x230463988b306ea 0x215411d860318e2 0x233463288e111ca 0x314e46682fb18a6) (w 0x1ada632c1a30385 0x10c11081ff058e 0x240c4cd828109a6 0x6fc35386a51316)) (q (w 0x68c13388e902fe 0xbe41518c6110da 0x1304290823b05f6 0x1e22021c85518a6) (w 0x318c14082e703fe 0x266c486898b04ce 0x1a9c48184d30d4a 0x3182110c4c102fe)))) (q (q (q (w 0x10c4724c538c76 0x31c616e8c528087 0x31ce36586ab0ce5 0x239263ac221037d) (w 0x1a9a021c0430552 0x5fc29a81c50f72 0xa8c629886d11d2 0x2ad2629c23b05f2)) (q (w 0x1e1c3bf86af1382 0x314c4704ab58b26 0xdd42838b270a16 0x2154039837106d6) (w 0x314e02188d70a1e 0x99c0e289af0501 0x316c0e44c7782fe 0x14bc2968c5309f6))) (q (q (w 0x10e02188d70bd2 0x2392629c0fd12d9 0xdc41ba8bc10086 0xcc194404386d6) (w 0x10c15588e486d7 0x136c5bd84d88087 0x14bc29581e306eb 0x2dee1fa871083c7)) (q (w 0x106263cc6f50e21 0x1540d94c7b81fe 0x31fe21c84f498fb 0x32060fd81ff09a5) (w 0x31d60d1817f18e9 0x2252641ca2d10ed 0x196437c489597f6 0x20ee18c883a990b)))))) (q (q (q (q (q (w 0x2aa233ac64f0ce9 0x1a6c35a4aa9866e 0x32260d18294990f 0x266c583cb070529) (w 0x2e340964c8b8db6 0x266c5544b8d885a 0x15a44c24aa9920e 0x78e2eb81e2991b)) (q (w 0x17a427d8c5b0365 0x23a416e8c6098b7 0x2edc4ce8788991f 0x14b462d499d82fe) (w 0x267262dc52f03d2 0x14d43c182c9058e 0x235c0f188cd133b 0xaa4436885518b6))) (q (q (w 0x238464781e38546 0x14ac29680430b3a 0x190c0f188e08a57 0x78e295863b11d2) (w 0xf3429a84911235 0x16b458d452b8c06 0x1ebc4de875d11e2 0x30aa296c491183a)) (q (w 0x14d455a4c5b879a 0x16040db84c90a32 0x323e0a280a4956b 0x1e36494892d0f19) (w 0x24b630b8a271449 0x2c6a4dfc9bf1521 0x26fc3d785ad0eba 0x26fe19b85651522)))) (q (q (q (w 0x5fc3dcc5350f71 0x2c6e0bf8280944f 0x21b40d18221140d 0x235c46680730546) (w 0x145c285851110aa 0x23863f681e311c2 0x162c0d0839f0681 0x1bf43be8a0706ba)) (q (w 0x1adc51386f70d4e 0x14ac16382c9047e 0x23a43c18535156a 0x148403983cd18e2) (w 0x23843f681e30bde 0xa8c43682a910aa 0x1d9c3ea8c608def 0x17e44ce888b11d2))) (q (q (w 0x21540bf826703c6 0x1f56151886d0552 0x2676301890d14d9 0x128432b801915f1) (w 0x67407988b30d6e 0xa5c5738c510342 0xb94177899d13d6 0xb1416382c905fa)) (q (w 0x230463888e90f06 0x20d43ea88d70dee 0x222429081ed03d2 0x78c2fe85f90086) (w 0xaa442a88e10fda 0x7a6151886d04ce 0xbbe63186d51245 0x148613b80bd1055))))) (q (q (q (q (w 0x228c06882c50d91 0xbf429085d307ee 0x14b445982ef05ca 0x7b42988c7111d2) (w 0x17d42fc80430a5e 0x21b43f685ef0bfa 0x235c47085650546 0x78c0f488cd0a0e)) (q (w 0x13ba0f6c2a910aa 0xcdc14c85218de2 0x344364452f81fa 0x128463688a30a63) (w 0xbf4162852f1166 0x23a417782e51016 0x68c0f688c118e2 0x233428388d70aca))) (q (q (w 0x21b442a826703d2 0x10c1b882a30552 0x1fb40f185fd0bf2 0x14c1a6404391c2) (w 0x10e155804283c7 0x1ad20f4c319080d 0xb1414141ed910e 0x124450542ef85fa)) (q (w 0x14be07a812086e3 0x2bfc2fcc2690501 0x15bc31746f7927a 0xcbc50447d58926) (w 0x34418c887a8fdb 0xfcc24a84169017 0x19543b44835866e 0xf5638b83d490ab)))) (q (q (q (w 0x59238bc0c90245 0x1a5c0b2486d8d2a 0xe74504487b86c6 0x19360d1864c9113) (w 0x12ba451c07306bd 0x68451648b3879a 0x182c4c248c18d6a 0x10e02188e4919b)) (q (w 0x235e07b80fb0cb1 0x238630382c70c31 0xf144c248e5930a 0x23a62b686b4878b) (w 0x162a49ec6031521 0x1a7a4cec59103f2 0xe741aa4a0b83b6 0x282c0d543998732))) (q (q (w 0x29b61f68c12944f 0x2a4455ac5a709d5 0x1b8c1664c618aca 0x68c5544c718caa) (w 0x86c11184ea9553 0x40c00186769923 0x40e01583288007 0xb3437182e90ca9)) (q (w 0x324e0ff85928cef 0x2576512831912b9 0x61a64ac5d10861 0x34c5164c978632) (w 0x326e4af81e89933 0x71264ec60912a5 0x1840914c9f80da 0x328e2c588de9943))))))) (q (q (q (q (q (q (w 0x306e0e08c1b0385 0x329620d83510245 0x101a653c13902a9 0x32a61f68ca5994a) (w 0x3102655c2dd05f9 0x254a656c31b0662 0x6c59242b7856e 0x6c01081c4964b)) (q (w 0x14a429389528043 0x32c63048362995f 0x32ce31a8633073e 0x135c35c81ff0599) (w 0x83464e46b99206 0xfb418c8313195a 0xb9c58e420d8196 0x99c0bc84e2963b))) (q (q (w 0x22c02d4c9d82fe 0x182c159863280b7 0xb340fa81be996b 0x1b7c2614cb78526) (w 0x90411f86b49973 0x17e616385f89977 0x32b24bec17d12f9 0x822656c3130672)) (q (w 0x18b42774209805a 0x35265ec1a318c6 0xa6414b81a30c56 0x18ae0d184ee81ab) (w 0x2b9265fc50509b1 0x15640ca4ae581fe 0x32fe2628cbe9983 0x25020f7c04303dd)))) (q (q (q (w 0x10c4ee49418086 0x28fe0218a3e93bb 0x274a16ac04305a9 0x10c16949d38086) (w 0x197e021865e85a7 0x2a502c0431409 0x10c280400b8086 0x220e02188828a03)) (q (w 0x52008c0430021 0x10c59e40158086 0x2a7e0218a9e967b 0x30b2124c0430491) (w 0x1a6c65d40438086 0x330e1368952985b 0x106a15bc26d056d 0x151a662c1010672))) (q (q (w 0x181c6614cc783fe 0x3326005874e9987 0x267a665c95f1449 0xc6459b499f8caa) (w 0x333600a8734966f 0x54664c0111991 0x17e02f835c999f 0x334600580150e19)) (q (w 0xc1a669c5ab0501 0x446664cd5874a 0x3444324ccd8016 0x3444374cd78fca) (w 0x3443f34cd98fde 0x14d426b4cdb90ce 0x337e09c81ee99bb 0x3342670c5bd1575))))) (q (q (q (q (w 0x15a42c84cd18022 0x339610d81aa99c7 0x12ca572cbf715ca 0x313a5fbc4910232) (w 0x33c32c4c4f8636 0x15b43184ce78192 0x30c61838c3099d3 0x16320fec1fd0501)) (q (w 0xc1c3884ceb8ada 0x33be0fd818699db 0xc6462786591861 0xb9c35a4c318636) (w 0x33ce54f82fc99e3 0x143c610cc2109fd 0x33de15f84fa99eb 0x23ea67cc0230fbd))) (q (q (w 0x2fde396896517ee 0x13ba67dc1ff133d 0x33f62b289231526 0x1cb43b187b318c1) (w 0x2f144344cff8e56 0x1f3a5e2ca910c5e 0x4244494d0180de 0x15dc27d4d03820a)) (q (w 0x341e23587749a0b 0x342625e847b07ae 0x2eea685c25d0f9d 0x128c3ba4baf975e) (w 0x343e3968ca89a1b 0x1b4c36c895f0d02 0xe841988bb29a23 0x1cc408288049a27)))) (q (q (q (w 0x34562b184fa820b 0x345e512896118b5 0x2eea51cca3918b5 0x34663f288bd066e) (w 0x1cba675c9f919d5 0xcc60a4c6b98d6 0x2a8a019c4df09b6 0x14ec6374aa39606)) (q (w 0x11ac23d8014982b 0x26464c8840298df 0x26444cb85a70e71 0x18c239cc5350806) (w 0x4ec3ba4d1b843e 0x347e04280369a3b 0x2aae66283391555 0x274a5aecb5d0249))) (q (q (w 0xaa44384d218652 0x18da14fc29f1a47 0x1cac39687630f66 0xcf424b856f082e) (w 0x18de23d8d06867b 0x3322683c3191321 0x48a664c46b18de 0x158c27e4d2580c6)) (q (w 0x3f46888c509a4f 0x1a044cb8ca89a53 0x32a636286cd120e 0x19ec0914d2b920a) (w 0x34be37e8a5a9a5b 0x29d2567cbb5159d 0x2aae19c8aab007a 0x18c25dac19b0531)))))) (q (q (q (q (q (w 0x29b43d986631606 0x1cb424b84950f36 0x26fc19b8a8d0e4e 0x180c1f6856517b6) (w 0x34c60db82a694db 0x48c1d28ced0cf5 0x294a676c2e90592 0x180c06883ed0a6a)) (q (w 0x1743888d2c9a67 0x5dc1d281d5060e 0xb9c174819b0592 0x314414c8905149a) (w 0x23446888ca90a12 0xfb453688db1a66 0x99c301889101a2 0xaa44624d2d853e))) (q (q (w 0x3f417d8d2c9a6b 0x19143f8864711d6 0x23ba698cd311a6a 0x25a2698cd31127e) (w 0x6dc2488aa101a2 0x1ce618c87389a6b 0x34d269bc1b712d1 0x34c414f8d3701fa)) (q (w 0x215642a85469a63 0x2e8269ac6950d6d 0x34e62c58ba18622 0xcdc47885a7074d) (w 0x159424883a7937e 0x5841e984b69a77 0x10144b084ae87a7 0x3424251863692c3)))) (q (q (q (w 0x1126224880f1a13 0x34f620081170826 0x185c25785631749 0x1e943018491183a) (w 0x24cc4af873f132e 0xfb406884050e32 0xa7c12f8d3d118a 0x2e9669b88ef1a62)) (q (w 0x241414b806f19d9 0x32a468882b10f9e 0x34cc536824904ba 0x20f444883ed1a5a) (w 0xa7c133860301a2 0x23ac69b88ef01fa 0x11ec5e04249974a 0x3f40688d2a94db))) (q (q (w 0x9261548248974b 0x33d25f3c53317cd 0xcbc6934ced8bd2 0x29ac01e835c99eb) (w 0x331419c872b14ea 0x1e2e3c588fa807b 0x23120c3cc87030d 0x924643c63f0922)) (q (w 0x347668e81589a4f 0x19da53dca7b0e45 0x24a45268cb503f6 0x1cb433287b3174a) (w 0x3f430a88fb0e5e 0x92414f8d371a4e 0x6a419f8a748cef 0x32d63328904867f))))) (q (q (q (q (w 0x23123a2c2e50e89 0x7ec6384d2788fa 0x922696c2b31a57 0x342c17e4d319a4e) (w 0x24943c5816105ca 0x99c07e82dd0922 0x19dc69b80d11a62 0xd72124c249053e)) (q (w 0xafc5d44677879e 0x1154106873c9a17 0x83602e8c5b1472 0xc1a1d3c565074d) (w 0xc6c18c8a398cb2 0x2a825efc98d17be 0x19f440f4d3181a2 0x34ce4cd80ac8cfb))) (q (q (w 0xcfa64ec17d1939 0x32f420b433f8202 0x32f648689071336 0x34de0bf831912e1) (w 0x18244838cad1365 0xa0c4c68bdf0d8a 0x265c202460987da 0x32724c6c3ed0d9a)) (q (w 0x1c8c38c86db056e 0x19641838405056f 0x18244c6828502fa 0x99c69b80ff0202) (w 0x34ac142460987da 0xba439786650506 0x18243c588fb05ce 0xada304c49104ce)))) (q (q (q (w 0xa0c142817d1472 0xade13387230cca 0x142c3f38d170fdd 0x12ac22385ff0a0e) (w 0x17a41f684130802 0x263423e8cd6931b 0xaac3f482790baa 0x68419c8a74931b)) (q (w 0xade15b840497bf 0x182469ec47d0fc9 0x25a43ee8615131a 0xb40a3498d8556) (w 0x327465b8280805b 0x1abc3328c6305ce 0x346265bc2670db6 0x32dc39789b308fa))) (q (q (w 0x1854069864b0dc6 0x3fc19f84e50fba 0xcdc0d1826714ea 0x32f438c840507da) (w 0x25a4155898d066e 0x1b8c35c498d87da 0x23ec32582e70e4e 0x99c1f68bdf0f16)) (q (w 0xc640bf80cb01a6 0x1b8e1f68d168d73 0x263a3c5c071158d 0x1abc6994ac7879e) (w 0x5fc269875b0ea2 0x1c45244cb78982 0x29ac3b182529a2f 0x1304393872b1206)))))))))) (q (q (q (w 0x21944338a3d1366 0x94e19b83ed1086 0x1b8c434850b10dd 0x94e432886704a6) (w 0x26364c682ab13f5 0x30f24d9cc1f16c1 0x18ec4c649fb8f02 0x1d4e0b08752931b)) (q (w 0x94c60fc0fd1a61 0x111c2ff82a30a0e 0xaa42ea84130802 0x12ac31d898d022e) (w 0x124460f42538922 0x2fbe0b08bee9a33 0x2632698c94105f9 0x1c944214d339a32))) (q (q (w 0x34cc24882a310d2 0x94e4c682a904a6 0x34dc69fc5af1325 0x350e0688d289a83) (w 0x99c06883ed1a6d 0x19e41d280d49a6f 0x1cc526812302f2 0x34dc6888ca901ab)) (w 0x99c6a182e705d2 0x307c06883ed01fa 0x183f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759922768338561930628631150596),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,1333091880732368901),(22,846767449990922373),(25,73753035317191154599231637),(30,3210102807978727096327),(33,1013429776952729733),(45,59847953106111429574983815),(47,1477224662940393479),(75,67102983763327300746215558),(86,108209781791927237704228900),(87,563017029939552341),(88,8412530502476195242009),(89,193520556793888),(90,124824616366432827151122451),(95,12081062043),(106,1900524953319466232329521866919287628651335735724164169748),(108,25389877416324768745963524),(112,1026939476591943827),(116,9187437930889862357145),(129,116561924366473),(130,8412404431376664789092),(131,118207768879236),(134,84122774044758),(179,3456759802112935745219127364654724322785640452),(180,77380144848956866029813934),(181,604186074354943536047022768325),(182,76473561164710336339394772),(195,262473513614020486333089488900),(196,10773348927599370608644),(202,810742502202318980),(203,1026915284316102788),(204,1026919682362613892),(213,10847144907794660253702),(215,8560329705974398263431),(217,95668787273862),(218,126455515504774),(228,11879637126),(237,1769972931565568044),(241,126457663250575),(244,1531279404348096532),(246,262463237744553761984097738756),(247,102266259734690),(254,11363685274753373192237),(258,140753394712749),(259,95118830026900),(260,98967322140813),(262,12515367906045415446033458871950290148455774068742),(270,170427658133519),(272,1337625720956297257),(274,128452426897000134244352014),(277,131957436039345),(278,67),(292,1116985623434682453),(297,76473745677117791616557141),(315,102266662445202),(317,11363649242107861958661),(324,1121523314164293729),(325,73752887684684622807072900),(328,3579091735398031032340),(334,1950092726867640342),(335,1384500),(339,1253416),(347,144296673259875601143110425163495599390726),(348,1612345298225864751),(351,131957435981998),(352,9076897086833086128283),(353,1022421581635739802),(359,8892262976071775912072),(361,12685000866),(362,139100905914530),(375,93096733699072875523620884),(383,80273342496835),(387,224307217989731),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(400,11953940565911115702276),(404,116561924366468),(405,9445872508951535780027),(406,125358554259588),(414,463918595878543422),(415,463918595878305799),(416,12027736550504854511622),(418,74357129229057803783684231),(421,208915598770236),(422,126457663250566),(427,999903583431549078),(428,4058720597062372016160),(433,15053020595190753755202),(435,923326993851793540),(437,116561924366485),(438,932334193106534532),(440,1540284404713701401),(441,986377388634980484),(442,604186074354943536044875022504),(443,119860593524899),(448,15827792847988184350732),(460,180326282944580),(464,227056735150159),(466,1842030525603495980),(467,508963389050642514),(478,8892371093253319286929),(482,18777495616067495222851165422361100332),(489,1585329197751148561),(490,2271892347914856037619194541916176),(511,981902380739747986),(530,1121528813937418453),(532,999917878962077846),(535,3121521),(548,77380403125888046736244888),(552,1585320401255948368),(554,382851053672497160),(560,1008928926440472731),(609,222108194734179),(611,15436906723),(613,486444290798141476),(614,118209647992979),(622,1062977070777794724),(625,421967749281312230811522458248172875595780),(632,1715930838434857028),(633,2548009),(634,117661570228358),(635,76473745654672370307825840),(638,1071984270166769830),(640,77380587363621010089959569),(653,1117020816129425449),(656,1400679964164538406),(661,563012082607071319),(662,563010433473847383),(663,1261025489527668755),(664,562996686692458521),(675,13429734148748914294828),(676,13429788193594314162225),(677,13429788191944442740780),(685,73752924623204367514050724),(686,1080994217999302828),(687,1135039063399170220),(688,1135037413527748780),(697,13503521126143398363182),(702,131957436039342),(703,131407076245678),(711,15680241429891399680048),(729,1927607717301207090),(737,4612235519711716933712),(749,977398781111894113),(764,1387177408666705956),(772,20605184122653270782533489761118920724),(774,1153054008510218385),(777,138555311210682),(782,1711436586065731685),(784,1878069767647412269),(789,1612349146650951721),(795,16644841678),(805,1751936540138848260),(806,1333122117302255641),(807,1769950938648330244),(808,454911396825137160),(809,1265540635704983572),(810,1751958533056086060),(811,1823994134176776196),(812,1842008532686258180),(813,1878060425020088388),(814,1261030437799796743),(815,8301953676907440758934),(816,463922444504473622),(817,14020088513050473570349),(818,3547445),(819,227052506890262),(820,3514641),(821,3547409),(822,1612345298024710185),(824,76473745654669071571648700),(825,1333091880732491801),(826,25994340200031293565616132),(827,1477234008789229576),(830,945861454206631246657212915806),(832,3514649),(833,3547417),(835,180333127974920),(836,3318043),(837,936845489248256133),(842,3318049),(843,3350817),(845,3252517),(848,3252519),(849,252559716987521837668862312452),(852,2892073),(853,3481897),(855,3547433),(856,126941712344346214680379418),(857,14352044320389790793794),(858,1783483730447679532),(859,1819512527466643500),(860,20605082690795189507193697218150449173),(861,14499618272979467206722),(865,13135613059885548732452),(867,1121531005711491109),(868,562996686692458516),(871,14056905428455328612372),(872,12950091770787864870978),(874,3137847),(877,3547447),(878,14794766178158820032578),(879,14942340130748496445506),(880,136351925542928),(881,508962289740341333),(884,1117015317564457119),(885,80273342496875),(886,3187015),(887,3252549),(888,2941239),(890,218259904036963),(891,51177813416250324855320107964411707408),(895,3023177),(896,180875367694404),(897,2941257),(899,15385134048311459332122),(900,15827855906080488570906),(901,14610298737421724516418),(902,756685010740740136),(903,138554573168781),(904,1878068121400131634),(905,1896082519909613618),(906,1945622115810689074),(907,10330559500991047294984),(909,154487088627732),(910,2810165),(912,3481957),(914,463922444504473625),(916,16020111946448387969286152),(918,3514711),(920,1026900988382969956),(921,954843394345042004),(922,1134987379439861884),(923,1080944183911415920),(924,563012082606973010),(925,963850593599782998),(930,140749300031549),(931,1035908187637710950),(933,684627416702812184),(934,1008886589873487968),(935,810728206269186100),(937,10330613552982870114321),(938,3449189),(939,508966136084504593),(942,3449191),(944,9076870068535266418886),(945,3481959),(952,8560320698775009263749),(953,14610325770565971460142),(954,136354073264332),(960,3481969),(961,4612194980714644938793),(964,108202661339683947062591529),(965,1477242804748230673),(966,1724930340168384534),(967,194070111043606),(968,119998505593084561080893444),(969,1080990366486618164),(970,423386199433396246),(971,115461603292203209733185598),(972,14942340134597927993410),(974,1878069769795043388),(975,12101519022650443505689),(980,3137877),(981,136354073321678),(988,1878069771674361892),(991,126451421151299),(992,262468981064678267941168398340),(998,131951059804241),(1002,1720442134777831503),(1006,548888),(1007,1477242806694608904),(1014,1477290084553531417),(1018,86871217586308),(1021,936861434247258248),(1022,5071218969410422660700352806011014),(1029,15385039467769401614361),(1033,623996137740766995190251774107),(1035,1121518367436087446),(1038,1117010915759415428),(1039,9187550532977523703905),(1041,9224493560170953719986),(1043,37480722203630075017445425),(1045,9187514495383337353363),(1047,307042076661112988414421516332),(1050,188023401308247),(1051,9076770979995400183955),(1053,13134545706773861802025),(1055,936845489248256009),(1059,3136252754899148914708),(1066,277331515939669825596911108140),(1071,3136252754899148898312),(1078,222657547345936),(1083,14610298741271156064322),(1085,262472305868936625203332784144),(1087,2150190453584585897409895756611588),(1089,102266460979345),(1090,1085480221950484616),(1091,1787965337627713540),(1092,12101491998303833104409),(1093,1612350795918647337),(1095,210013231210558),(1097,136349240836228),(1098,74357424408491479600349390),(1099,123314603042287727034376258),(1105,1477224662806372377),(1113,193521630584926),(1120,2150098843603384418182525842767876),(1126,304565289519188591122839879724),(1131,15089828501747556081668),(1136,1711436585125765173),(1138,517249969098023311461261407400700556984364),(1140,14610330274165867102252),(1144,1540287703718486098),(1145,1950085029682266120),(1146,2892057),(1147,3579091706258489769992),(1148,210015110283326),(1149,1540282755446382614),(1150,14021056788619290386500),(1151,193521630584864),(1152,210013029818430),(1153,3416421),(1154,1387155418501259289),(1155,3383639),(1156,3210102802482376941576),(1157,1481735960290443286),(1158,3383607),(1159,2547993),(1160,154485544861718),(1161,2287634973514098982932),(1162,3136225744846726570006),(1163,3416445),(1164,4612194980717128024096),(1165,4612235516962065334352),(1166,4612235516962065334304),(1167,170427859386390),(1168,3210116313278843133972),(1169,1720443784716410942),(1170,3468379745756368805908),(1171,16980574292),(1172,188572552904726),(1173,73753035317191154129739940),(1174,4612235516962333696082),(1175,170428463489046),(1176,186922815889428),(1177,3383679),(1178,3137917),(1179,846776246419480716),(1180,3121461),(1181,1540278906014556182),(1182,1720443784716410974),(1183,141303955292256),(1184,105014904504479),(1185,1612349146651205702),(1186,4612194985664729186352),(1187,463918596079427604),(1188,9003056068993060806820),(1189,29319919505397767626555414),(1190,3137889),(1191,1724931989905735712),(1192,1544781406935744532),(1193,1860053722890649650),(1194,9445854497302006997205),(1195,3449141),(1196,1855536379099480096),(1197,2941271),(1198,1603468391099310116),(1199,3416405),(1200,3579091735399373602836),(1201,9335137996365948010692),(1202,3514721),(1203,1878030185027371028),(1204,327704),(1205,210015110414430),(1206,1860038328989302806),(1207,3449173),(1208,25692699239112873404039188),(1209,14094852763866106617878),(1210,1720437186975481918),(1211,1261030437799796758),(1212,3579051200253008281620),(1213,210015110414398),(1214,1387137825039876101),(1215,1724940787072729168),(1216,136905640345652),(1217,16980549716),(1218,262470492037476332793191841836),(1219,16980549684),(1220,9076770979996205498463),(1221,3416373),(1222,9335173955884203810840),(1223,1477224662806372369),(1224,3984951637365402255428),(1225,30528992889958886600376340),(1226,42041825443638678169279933591151755396),(1227,3514709),(1228,8302007728899599098006),(1229,3383655),(1230,1657386792661942317),(1231,3910984495093021786156),(1232,208915598811237),(1233,9445746394417134698655),(1234,9076798003793396162710),(1235,1337586683192983560),(1236,169882936098876),(1237,4612235490570833002516),(1238,1661854653530554376),(1239,2531625),(1240,67707742001203571594543246),(1241,609138741206458775317888958598),(1242,12618969113984703447062),(1243,1387154318989631508),(1244,8191210136229192515608),(1245,194072191909948),(1246,3449175),(1247,549501283859152983),(1248,3449161),(1249,2892105),(1250,436893149017931784),(1251,3579091732649788833800),(1252,210560637878310),(1253,549490835746865190),(1254,1396143375027191815),(1255,1612349146651205673),(1256,10330415389651463372805),(1257,623995533130310267332200071364),(1258,3449129),(1259,3023145),(1260,2810167),(1261,4612235510913610252320),(1262,623994323909329235074650570885),(1263,169328817643556),(1264,14021128846212858257453),(1265,1711471770639220844),(1266,136903425425448),(1267,13209264933140576059430),(1268,2793801),(1269,170428463489062),(1270,14228693157),(1271,2695479),(1272,210562987049040),(1273,9003074085041039228997),(1274,9002984003701568995476),(1275,10920927384338698674214),(1276,210014908588079),(1277,1914091971422199856),(1278,13134568224770857803817),(1279,4612235510914549776416),(1280,9445818464106941382829),(1281,1153058409375523029),(1282,633901471333153050184327495884),(1283,10920927384338228887560),(1284,1477224662940590105),(1285,1328620168083259436),(1286,6936768500367971418221),(1287,3468379744108309430294),(1288,3468379737511440990233),(1289,936845491127328910),(1290,1481701871268839432),(1291,3514697),(1292,2695465),(1293,8892267487367984693388),(1294,9224227824150620053663),(1295,9445818464106940571697),(1296,186923755413524),(1297,1477219165248233497),(1298,186923755413586),(1299,262474118076930293647676858374),(1300,4612235516961259814932),(1301,4949482416688577839808586030161940),(1302,1787965337157812228),(1303,10920927384338228887577),(1304,73753182904656193365115077),(1305,9187541525778134745284),(1306,3136306818988283953160),(1307,963862685744357416),(1308,30831298194880434066735108),(1309,140754468331687),(1310,1026919676791791668),(1311,633901471333153050184327233708),(1312,1711436586065436741),(1313,136900472373288),(1314,77682671415708311308050484),(1315,210019539697774),(1316,1477242806694625288),(1317,12101573072442370629657),(1318,1387155418031357977),(1319,1535774205734584345),(1320,981901280825409620),(1321,4612235516961259929620),(1322,1855551773201834004),(1323,114861087508179586625601596),(1324,4169459609949052469280),(1325,1477236208819634246),(1326,1603340847750209572),(1327,2531609),(1328,3984951637364395507720),(1329,1080987069898653895),(1330,2924841),(1331,756695457309204614),(1332,11363577184513824161817),(1333,3481929),(1334,1013429776751460376),(1335,8707709976289488437393),(1336,229253879201812),(1337,92368640614409),(1338,3210102802481169088534),(1339,3579028655863706583048),(1340,9335174032860555051224),(1341,12581062293378654568473),(1342,2793753),(1343,138555176222760),(1344,3136315805293932101652),(1345,9445818464106941358256),(1346,1337586683192967176),(1347,1771072099553707761684),(1348,69823731201487537983512728),(1349,1333091880732508185),(1350,15237506057473788264470),(1351,1477242804882251784),(1352,1720442135448969310),(1353,3137895),(1354,1121523316177813670),(1355,187472101801992),(1356,74357239914028594649227462),(1357,9076811514592278274246),(1358,30528992813381748808515604),(1359,132503634845858),(1360,423386199433068564),(1361,63473111515175799924069459497432072236),(1362,1612350795918393382),(1363,140750106263615),(1364,1860043277261791273),(1365,3210102801381657329671),(1366,9076843046387409543207),(1367,2535581006945671939854045827956777),(1368,9445818456959042117839),(1369,14020088513050473963580),(1370,1612356293946564646),(1371,13134568224771730079753),(1372,14462706768234515324934),(1373,9224227824150620029087),(1374,9445872513900143747260),(1375,1080990368634101844),(1376,1080981565830127687),(1377,9076843046387410083975),(1378,563012083076694064),(1379,1477234008655208465),(1380,1873557925038669862),(1381,7674638255618496987271),(1382,4169428079251954999304),(1383,4501501006575768682534),(1384,1612345298226176038),(1385,1657454962584436816),(1386,8855121781692070961176),(1387,71939277558301698171330705),(1388,9298239956233342033961),(1389,8855391997672062066729),(1390,73752444949314401467441285),(1391,9261364533069014925476),(1392,604183654879774629128886763668),(1393,792728651904958600),(1394,93702598165064095688187910),(1395,170428463259667),(1396,170428396429350),(1397,1531283802394566676),(1398,186923084324884),(1399,1585329197751574560),(1400,25502392427),(1401,7969961827575153287318),(1402,208915598377019),(1403,29319919473846178935898120),(1404,69823657410009289765077124),(1405,609136625549340423124380074134),(1406,13209264929288661360678),(1407,33853833920188962826453008),(1408,13134568224769045602309),(1409,32039854985043497655459884),(1410,195720251220004),(1411,13209264929290070769702),(1412,436900846270709768),(1413,15385147569556373020740),(1414,1396143375564267558),(1415,563012082607071326),(1416,1878069770868924493),(1417,10330559509787811454981),(1418,841831266974903526344485814276),(1419,1603340847884836932),(1420,25636462686),(1421,11363649245956354228265),(1422,25636356155),(1423,14020088513049668231213),(1424,1477234009393643528),(1425,1477234008655077393),(1426,1333088032240345093),(1427,1026940575633997924),(1428,10920927381589449711621),(1429,11437206528223762104329),(1430,1391629878721429524),(1431,972895723387936791),(1432,1878056575655616589),(1433,14020088513049668395045),(1434,1720442134375030846),(1435,195720251220053),(1436,210014103388219),(1437,936845489919369358),(1438,596752993325741072578184880263),(1439,8892262985418564313228),(1440,210022761488506),(1441,117107653050384),(1442,2271899778577775274351287710793772),(1443,15053047628335000698926),(1444,76473450268042321884119185),(1445,1878060425020194884),(1446,981902380337037398),(1447,208915598770267),(1448,986391683158671500),(1449,13208332681418425835527),(1450,237502699651134),(1451,186923084324932),(1452,16980574414),(1453,74961370777932934717628548),(1454,2951785314162053398536),(1455,1878069770868629549),(1456,74357498236005667501834374),(1457,3800484180132679155720),(1458,9335151479123860553876),(1459,194069507112980),(1460,16913490106),(1461,563009333559541792),(1462,549499634189058080),(1463,7674638264415529607308),(1464,8892267488468435869836),(1465,194072191680574),(1466,131957436063918),(1467,15053002578593220976646),(1468,1603350193599430733),(1469,15385134050510213890067),(1470,9076798002144061571143),(1471,421967749342159459622477478531062644752388),(1472,1612345298024800335),(1473,15089819494550180372486),(1474,1585320401456799761),(1475,563012083076882512),(1476,9187451443338951557268),(1477,1914091971422060592),(1478,4990042280206309504228329669181588),(1479,3579091736498884837398),(1480,1540298698834763798),(1481,609136020532996765652402487430),(1482,1261055726097432584),(1483,1612350795918622799),(1484,12987471690577268572200),(1485,12617996332616565071891),(1486,9003074085041173471396),(1487,1121526065091354820),(1488,1121523316177084485),(1489,9076770979996407218326),(1490,391859900852379673),(1491,1540287703718486038),(1492,1121527164602982497),(1493,1720437186371412047),(1494,56826646987983072070380302455355416580),(1495,31133455808773400576704537),(1496,1477242804748099601),(1497,226504764604424),(1498,170435509895190),(1499,1603340847884836900),(1500,1531276106215890964),(1501,1540278906820018201),(1502,4612194980717127827488),(1503,169328817643540),(1504,981897982155882520),(1505,1400676115538296870),(1506,7748497031952146771630088902131764),(1507,1860038328989499417),(1508,8301967182757513912470),(1509,9335133426783810166805),(1510,1711436586065240109),(1511,8523368657784919343254),(1512,1067452079008948356),(1513,140754468831459),(1514,9445746397715736682641),(1515,2924853),(1516,9076770979996205965462),(1517,1540287703248683030),(1518,1855516035382657044),(1519,3210102791485448699911),(1520,9445854496202428293336),(1521,1873523836016951304),(1522,1603343596529541197),(1523,9445818460804647592017),(1524,3800484190578643615766),(1525,508960088904695816),(1526,1603336999258464292),(1527,10330613552982870097937),(1528,1616830753696718873),(1529,1878068121400131637),(1530,9445854496203099398360),(1531,129660873245405478073344021),(1532,1950087779065298964),(1533,9076798002144061571207),(1534,8191327264457945768071),(1535,1121518367436087431),(1536,609139043437913678975786860679),(1537,74357461301979076927676551),(1538,9187577559523157352663),(1539,1337631219118637104),(1540,34156213048123851507286041),(1541,67077121941551),(1542,1261025489527685137),(1543,193528073035870),(1544,1135039063399170237),(1545,15385147574503101579341),(1546,2535581007852476998544656895000622),(1547,1860047126156558374),(1548,1720497661390233703),(1549,732948758531360015135107252228),(1550,1720443784515035223),(1551,3911101603526807461913),(1552,74357498236005668575559814),(1553,1657386790648406055),(1554,1657456062096048208),(1555,61147003104704680988997221355635703874),(1556,262472003526792244406432153644),(1557,193520556761168),(1558,10810300992229699100713),(1559,9187541525228378857685),(1560,567608602364085761357231023489148872966150),(1561,136349710721158),(1562,8412679160296561352741),(1563,596758434119235748101247860910),(1564,136355548766289),(1565,51177306242105847302383458256748167174),(1566,1657386792662081584),(1567,1008926177124515936),(1568,262470492037476332790507159556),(1569,139102046584856),(1570,15238406781248626540566),(1571,11363649242107862130708),(1572,1387164214124421140),(1573,1387164214124281876),(1574,20771398479259925572409333558976823340),(1575,262470492295739758674184388614),(1576,1396163717401845785),(1577,1860038328989302809),(1578,9076870068535266394151),(1579,10920927384338698674184),(1580,9076870068535266394247),(1581,193521630584919),(1582,609138438938087858917432672390),(1583,68725987008597),(1584,14094924823110016024614),(1585,1396172513494868009),(1586,1333122117772058632),(1587,10330559516384411435016),(1588,619044377583625474091058102418),(1589,1544748417559986184),(1590,75264118773202451481403598),(1591,15101182099),(1592,4575269945379467411500),(1593,1391638675888308249),(1594,463926290513526825),(1595,3726512548007251353608),(1596,126045163959114853190877234),(1597,1540282755446358035),(1598,95668787273879),(1599,9187491977934352736390),(1600,1603336999258267693),(1601,262472608284849956897687650308),(1602,1472713363241877508),(1603,1157564209098907735),(1604,1396172513494843433),(1605,15976740411108122673190),(1606,18777597050402363529304283675741339692),(1607,936852638154236046),(1608,1612345298024652847),(1609,13577312588992682000429),(1610,9076798001593164652694),(1611,88254721089133026606358532),(1612,119989023840511190087385094),(1613,1878056575655624724),(1614,6287809440369762416709180925820934),(1615,10920688686960572833809),(1616,10330361342607443001351),(1617,13577884562641187070032),(1618,6937425968303602832920809016836116),(1619,855786744209129614),(1620,11400479697451006214164),(1621,140754468454576),(1622,262470492369558261266127536146),(1623,227056332455986),(1624,15053097165180512075842),(1625,1010274528383776625181474701374),(1626,1950105371922571289),(1627,486445391383273513),(1628,262474119626695511910847709250),(1629,14610330271413866733609),(1630,124825391296347898712072233),(1631,9003096605238333579460),(1632,76473302878739515617616004),(1633,1860055372158091323),(1634,188022327492615),(1635,13429734148748914294845),(1636,1013423179547705396),(1637,229254953082962),(1638,1135026966690889852),(1639,981897982156111924),(1640,981897982156013608),(1641,1387176309222187044),(1642,32040297805993102333558828),(1643,8264952076524132671509),(1644,8855247886883912065045),(1645,8412526029114077519893),(1646,13134644792563807584292),(1647,783720904035393691),(1648,9224475523229704216735),(1649,13577312601638340788271),(1650,10847144917140509089798),(1651,15089819494548301324294),(1652,1720442135448633391),(1653,14094969864054763257903),(1654,75264155684703894810968198),(1655,10773348932546904498180),(1656,1783483730783223852),(1657,9445818437715709345954),(1658,1044962118283944007),(1659,609139043437913678974176051366),(1660,12101573072439082024965),(1661,4021867623168180912174),(1662,4612194981814827728934),(1663,1544796801508032550),(1664,136349105725449),(1665,1116980129031184516),(1666,74357830281905344559308966),(1667,486444291670581330),(1668,9445849990953130721439),(1669,75264487748623468070289505),(1670,9150598493086273863839),(1671,1062255322732092060519150829588),(1672,11474266673745844420628),(1673,508954592018030600),(1674,9076843046387410321519),(1675,12101573072442370629649),(1676,436896998315434009),(1677,1720442132025958439),(1678,74961592098329422049042582),(1679,7231902889799566033029),(1680,5111771407403501709985383521550468),(1681,12080980020),(1682,1261021641035644935),(1683,16980574304),(1684,3210116308882205909012),(1685,4575269945379467411493),(1686,4575269946479180365861),(1687,1873552976028237894),(1688,9445579739237803376799),(1689,76473745046608895311257653),(1690,1301598570319036460),(1692,911199133069738041490151178309),(1693,508963389251969106),(1694,139098422247448),(1695,30528513261094473547677716),(1696,250089580634885928402423152660),(1697,391859900986597401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687361,get4 s2687361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba40d581831415 0x314414c8a4d05ce 0x2aac39186db0cca 0x3441f68319080e) (w 0x48a0d5c26701fa 0x1cbc52686830376 0x99c47d8ca9141e 0x6ee06883ed01fa)) (q (w 0x352505cc6b11f5 0x344465482e705d2 0xfb407e82671a86 0x257c49840d581a2) (w 0x3440918aab8cf6 0xba40fd818698d7 0x3144526806905ce 0x6ac6888ca918d6))) (q (q (w 0x34460f80fd174a 0xc646a0418789ca 0x3540dd41ab82fe 0x214206ac3ed0356) (w 0x34460f8947928e 0xc046274187830e 0x11f41518864974b 0x1e2a0c3c187189f)) (q (w 0x61a3c5c71f14d6 0x61e4c682a904a6 0xa8c248872510d1 0x34cc0c3898d0bd2) (w 0x94e1548d331486 0x3444a38c1f1319 0x61c2f4898d0552 0x61c1298c4e830f)))) (q (q (q (w 0x94e2b1881e830f 0x1c9624883ed171d 0x251e15580fd0fd5 0x1b4c0918b2b1499) (w 0x32bc38886790d8a 0x14a4154885304ce 0x1fac1f680d10a4e 0x251c151886b0556)) (q (w 0x32741424187830e 0x48a4c6c665128f 0x2aec54f4a4394be 0x27f25c7c2fd1657) (w 0x1abc39081c50a92 0x1944391871f078e 0x2e0c02e876f144a 0x1ae40798101025a))) (q (q (w 0x10042558491088a 0x31418c817f0826 0xfb412488590356 0x15264a0880e8357) (w 0x160423e81ab1189 0xa8443887dd0c2a 0x23aa0d5c1870fe2 0x61c0d58d270dc6)) (q (w 0x1ae604881ee8357 0x17742a6850502d9 0x18a461e416d898a 0xc1c65d878117e6) (w 0x28b417387270e56 0xf43ca84191706 0x34c248826707da 0x4b201ec3cd0196))))) (q (q (q (q (w 0xf40798101041a 0x3140b688eb079a 0xfb42008609088a 0x216446d87dd0c2a) (w 0x21c413384130492 0x6ac46887f10542 0x61c69384ab030e 0x5b629989f2807b)) (q (w 0x177426c8cc109bd 0x83602a84fe8357 0x1be2222c5630b39 0x1cfc25746099706) (w 0x61c471803c8c53 0x1aac3b180ac807b 0x3182371c17f0dae 0x24cc63046f98f6a))) (q (q (w 0x34ec69349f39336 0x4bc3834c4f87da 0xd8c3698207092a 0xc4c19e89eb09c2) (w 0x25040628b830622 0xbf4498840305ca 0x2af454f85c70c02 0x313c475854d0656)) (q (w 0x1d4441d88d10bba 0x99c65e833f0e32 0xcdc1f6880f0346 0x1522097c83d11c6) (w 0x92442c433d907a 0x238c01e87dd025e 0xa84438412f830e 0xb740c387f1025e)))) (q (q (q (w 0x23ac69d88c4825f 0xfb4097863d0c7e 0x13fa01ec03d030e 0x1a0c5f7412f99ee) (w 0x61c4718248867f 0x12443ca424990b2 0x58428087ce8a93 0x3f441e8725101e)) (q (w 0x1c961758a1c8e0f 0x241250ec5dd11a1 0x1a64627ca4d19de 0x34447180d498c3) (w 0x92401e818710e2 0xb942a440d5830e 0x35469380fd0e0e 0x2a7a06ac03d030e))) (q (q (w 0x1cf425742498656 0x3f447d89070657 0x321c47588c5079a 0x61c06a863d0c7e) (w 0x3cc0af403d807a 0x13145188b9e81ab 0x140ca415f8a22 0xdd410084da830f)) (q (w 0x18fe0cd8cf48a93 0x19c2265c17f0995 0x14145ce46718a22 0x171c300867c8e0f) (w 0x18603081248b8f 0x6aa33ec0051365 0x4d2518c0050652 0x194524413588a6)))))) (q (q (q (q (q (w 0x31ae18881aa88a7 0x323250cca190fbd 0x5e414045678ace 0x30423183fe990f) (w 0x118e03a88928183 0x31725efc10117bd 0x24604a8091046e 0x1f0204ac5d717c1)) (q (w 0x10d463647c1860a 0x2bee2f68afa97c3 0x305262ec3031959 0x14942b34c158a46) (w 0x24611780908acf 0x2bf2057c603015d 0x4572422f834e 0x2bf61e18d1295cb))) (q (q (w 0x32ca056c17f0159 0xc046184c6d8606 0x31b658c8c6c9863 0x31025cac0731729) (w 0x101a620c3c900d6 0x1aac0564c319862 0x12746864c8d9336 0x32b60ff858c9953)) (q (w 0x322e3918c8b0e31 0x31061aa8c4106b5 0x562659c6670cf1 0x5f41424cbd8276) (w 0x2ebc2d78a749983 0x68c55245af81fa 0x28640e24aa5866e 0x2ebe03b812c9433)))) (q (q (q (w 0x1cac36d8763160d 0x1e0436b4b078e5e 0x33d631c8bf499df 0x1ca267bc3830651) (w 0x3436039872982fe 0x9ac07b8b2d0509 0x1534617844681ef 0x25540af4b2d99ea)) (q (w 0x17a431c854d165a 0xcbc343415f8a0e 0x2cb647a81208d0f 0x2bda617c2631955) (w 0x1cca57bc073079a 0x4c004800f0906 0x344e1f989849957 0x4ec0a480430145))) (q (q (w 0x526047815c8087 0x23c0ae83ab014d 0x34ce11481ee9a4f 0x13f269bc3c90b15) (w 0x1fc0214d3b89ea 0xc541e483808087 0x2f9438543818a6e 0x350620c879107e6)) (q (w 0x350e48384910742 0x25b431fc63f12e5 0xf645284d4586e2 0x15c02989b09a8f) (w 0x241c4998d4480a7 0x2d526a2c49101fa 0x337c0ad4b558db6 0x337e1d683ab0472))))) (q (q (q (q (w 0x249a6a4c77b1849 0x35361548d4b807a 0xb9c20c83f5128d 0xa640d0822d0922) (w 0x3534157494784ce 0x354623a88489a9f 0xbba6a9c03d172a 0x2a5427d83b30456)) (q (w 0x2274262850702be 0x104c6a88475188e 0x18ec2f4803d1306 0xb9433d898b1a9e) (w 0x243414c819b18a2 0x99c07e8d4d0cf2 0x21220afcd4d1aa6 0x31aa177c03d0906))) (q (q (w 0xecc27a835b000a 0x141c54a84fb065e 0x260e2f488bb098a 0x260c2488b19128d) (w 0x311c62882990336 0x2434483893314d6 0x19ec33c867f1316 0x104c1778b9500e6)) (q (w 0x353c1338d4d01fa 0x11d4430415f82be 0xc746a142ef807a 0x3514285886f0fbe) (w 0x219c43580fd045a 0x10740cd832f152a 0xbbc432849112da 0x19fc481890714d6)))) (q (q (q (w 0x2e54039867b0cf2 0x35340af88711086 0x98c2d1415f81fa 0xf424187e085df) (w 0xc220afc15f1307 0xc8c1bb8011002a 0xc1420b4c6b864e 0xe7c3b944178606)) (q (w 0x1dce20e89730f22 0x182335c66b0e91 0x88c480406181f6 0x3ee3b989730832) (w 0x59e0bf817902cd 0x3ee483893301f5 0xf43b9c47d1135 0x240c6a14d4d8906))) (q (q (w 0x227462d873f0e7a 0x22842098447012a 0xf431d84ab114a 0xbcc50989409a87) (w 0x352c6a18d4c9a9f 0x120c11680fd019a 0x176c3b9415f82be 0x104c241815f19ea)) (q (w 0x57e6a585d5007a 0xf42edc48310c1 0xf40af85da9a87 0x8b4133816682bf) (w 0xbc01580a282cf 0x17e1e8805e8bb7 0x12546a5c3f30831 0x192c33780d69a9b))))))) (q (q (q (q (q (q (w 0x14fc47440d78fba 0x32ec1e485930b22 0xfd463d453f8e16 0x23a639e8c5a8cdf) (w 0x27aa4c1c15f1305 0x28a63dc2e9033a 0x18b43374d518116 0x273608089cc9aa7)) (q (w 0x1c1a5a3c3a5168d 0x99c58d4d558bba 0x1e264cd87889aaf 0x16826acccb30241) (w 0x297c5df4d5b8756 0x11840ae4d5d8242 0x11860468d2702aa 0x24344838947178d))) (q (q (w 0x251e33d86791316 0x2f0a50aca1506b9 0x2f0e53a82990b5a 0x2e525dacbb509fd) (w 0x251e07e8491128e 0x16be2d785b11785 0x2b425e3c31113f9 0xc7426a4ad18346)) (q (w 0x3f42d741818302 0x13522d7c1a309ab 0x2e5226ac1a3066e 0x2c0c14b46538ca6) (w 0xf5c25184bc9abf 0x358e06281229ac3 0x15f40d583650651 0x13e45b08231000a)))) (q (q (q (w 0x131428385e9152a 0x35960e38a948357 0x1572128c25103dd 0x19bc06b4d67840a) (w 0x26fc2d483a681af 0x26fe11d8aa6874f 0x1f7a4f9c1a313e5 0x235a6b4c06b063a)) (q (w 0x88c2b948d780ce 0x131428e45738c5e 0x14cc0bb84e109ba 0x263c2c981c50622) (w 0x58a4c7c24300e2 0x1a426b5c6b30d1a 0xcc46a04d6d945a 0x148c2928ca29a83))) (q (q (w 0xcbc20a8bb49947 0x3340638658976b 0xe1c1c184d89adf 0x3146234d7187ca) (w 0x35d61ee8bc09ae7 0x327a5cdc3f51735 0x350420e4c9f8486 0x64c19384e09a83)) (q (w 0x1f6c26a88429aef 0x35ee24883a69af3 0x2c2a35ec6550d79 0x116c2434b0b8632) (w 0x51c1c284bb08b7 0xf346514d7d8152 0x16c44c94ca391be 0x35fe0bf8319153a))))) (q (q (q (q (w 0x1d826c0c0f30245 0x16ec21347618aea 0x36164818b049b07 0x10126c3c3eb0861) (w 0x34409049b7936e 0x1e5e3cb88689b13 0x151a460c19d1181 0x129c1a6437f86fe)) (q (w 0xa626c5c42b085a 0x31c06688c1110e 0x69c5674d8d84ce 0x16dc6704acf85d2) (w 0x13e402c81b299c3 0x171455d4d8f89f6 0x265c6874d918b7e 0xc6c4b84d0f8d02))) (q (q (w 0x5d42e94d9382fa 0x1bc3e14d9582e6 0x366601e88209b2f 0x7126cdc4751041) (w 0x5fc0398a07042a 0x2c5e18c8b169b3b 0x1fd26cfc3b30b41 0xf45284da18942)) (q (w 0x17342814da3969a 0xd326d2c5ed084e 0x2f526d3c3a90022 0x16d46c14bd5893e) (w 0x124c2b586349b07 0x49c00f840a9b53 0x257c3a48683019e 0x141c27c4dab8e7e)))) (q (q (q (w 0x21c26d6c5e9098a 0xb246434daf8556 0xec00f87c0990f 0x484093840b080a) (w 0x17142e88426803f 0xc2c18684269b63 0x263e1e8898e9b67 0x36d61d2876f0a95)) (q (w 0x30526dbc50709bd 0x210a6dcc6070c0a 0x36ee4308a3d1146 0x36f66bf85ad03d1) (w 0x28ca6dfc64117e9 0x14442eb84df17a2 0x3706235837697a3 0x2a526e1c5151059))) (q (q (w 0x342e0f281711a16 0x371663186f115a1 0x37026aac54d1aa9 0x3c6104dc188f6) (w 0x1262610c17502e2 0xccc1aa44998da2 0xfec1bb46d19702 0x17742a684e086ef)) (q (w 0xa5c0c17502de 0xe13380cb01a6 0x13ba64cc0cb1931 0x10126e3c1a90676) (w 0x32444c24dc987e2 0x20cc40d85ad07de 0x2df62448b7c9923 0x20526e5c3a90699)))))) (q (q (q (q (q (w 0x370e31589431b86 0x1f5c6e6c2ab1125 0x3c00980091b9f 0x5d40b789489ba3) (w 0x374e26d855f1293 0x140c1a183771329 0x20c439d85ed06ef 0x4c2b185650922)) (q (w 0x5d40b8800f0012 0x4c1bb49958baa 0x5d40b8800f0012 0x4c004889286ef) (w 0x35ec3a34dd5801e 0x3766198841c9baf 0x5c42f48c250a05 0x224c612c3cd02ea))) (q (q (w 0x1df438588310a6e 0xfcc19783370662 0x106420e87911206 0x3c00480131a82) (w 0x366229bc8331036 0xed441f4d998906 0xcbc27a83a91492 0x8ec1218c25002e)) (q (w 0x366442085350b26 0x240098ced0e1a 0xf340ba8171001e 0x1cac3c08a6b0826) (w 0xaa440a483f907a 0x20fc3a38ad119db 0x1d8c00780090026 0x309241fc83d0e56)))) (q (q (q (w 0x134441e89030efa 0x20c424188410a6a 0x1ccc1978337063a 0x23ec20e85370b5a) (w 0x24009883f0832 0x16bc6764537801e 0x342c3a38dd1066e 0x3c00480130b02)) (q (w 0x374a29bc537105a 0x77e0ba816f03be 0x2400985371125 0x2c2c3144537801e) (w 0x2b4615587d6907f 0x4c449853701fa 0x91229bc00f0012 0xa8c40c46bd8d7a))) (q (q (w 0x27cc3a34c25907a 0x4c525832f152a 0x33b40b8800f0012 0x12bc39e87411382) (w 0x20f4568883d079a 0x20fe1e6883e9b33 0xc640688b67095d 0x366439883cd1042)) (q (w 0x309400780090026 0x1874241884096cf 0x1804257873f122e 0x2d9c1fb85d91b2a) (w 0x1cec41e85eb079a 0x4c6cc87310a6e 0x365229bc00f0012 0x14dc5684b6796d2))))) (q (q (q (q (w 0x17ac5b34537907a 0x4c248873b07ee 0x17640f5800f0012 0x2400988930a6e) (w 0xdbc3094b67801e 0x7ac2f58be11b2a 0x342c4494c2587ee 0x3c00980090b02)) (q (w 0x370c3818a4a9a17 0x109c28a832f0e1a 0x17ac21a863b1406 0x1d1c6e88565107a) (w 0x124439d83f71a16 0x122400780090026 0x1462685cb670a6e 0x366631d8a030552))) (q (q (w 0x224a6e1c2e71671 0x342c248873b1b32 0x4c2c0853716ce 0xdda685c00f0012) (w 0x10d421382bf08fe 0xfdc68585ed107a 0x2d9c2ef84910e76 0x3c00480130b02)) (q (w 0x79629b848903ca 0x257c1bbc0d11b79 0x1e7c05886fd0e9e 0x3c00480130e62) (w 0x2084155874b19da 0x124400780130012 0x224c0f28537079a 0x177e00780090026)))) (q (q (q (w 0x224c568807319d9 0x2d9e00780090026 0x1d3a676c2e91829 0x14ec47e4d0b925e) (w 0x3d409148fd8626 0x371c1af8ba519ce 0x1dfc341899b1382 0x26542c587870ef6)) (q (w 0x5bc27085330aae 0xf34419881b02ea 0x175c5b381e51042 0x124c24685df15a2) (w 0xca26ccc5371baa 0x36f600481e50712 0xd8c4e0831306bd 0x206c2c58d990efe))) (q (q (w 0x79441083cd1066 0x14cc249848d16ce 0x14dc2708557132a 0x36f426f85070e8e) (w 0x37540ba85d702de 0x3c00480130bbe 0x21042998b868a6f 0x3c00480130e8e)) (q (w 0x7d45748c90932b 0x266c5cb82951516 0x16b436d86af0f3a 0x1c1437e86fb0b62) (w 0xca43ef845506f2 0x68c4ca84e10622 0x1454283870d0e8e 0x2b4429b884103be)))))))) (q (q (q (q (q (q (q (w 0x177c5b38dd50bae 0x4c2c081e51042 0x5d40b7800f0012 0x2d9440c4175879a) (w 0x5bc0b980c501a2 0x5bc2f0881882df 0x297413d416f81a2 0x5ce0c2898b1206)) (q (w 0x7963628c8d0d95 0xdda29bc71d1775 0x20a21bbc17f149e 0xddc399817508ee) (w 0xaac3a582a90e1a 0x2439882a30e9e 0x184a2efc00f0026 0x36540f58c250936))) (q (q (w 0x366c0f5c5eb07ee 0xaa438684d50e76 0x10fc04a87471ba2 0x5d441486450802) (w 0x3c00485df0bae 0x372c4d145e18026 0x1c7621584270226 0x3d44cac22f16fd)) (q (w 0x11f44144a4f8566 0x321c5274a5d82ea 0x318c14c8a8b120a 0x1b6c35786651336) (w 0x20cc40d87230e32 0x101413381a31ba2 0x45c38e83eb1b26 0x77c28a870d1082)))) (q (q (q (w 0x10e42f5858114ba 0xa8c3a780d104ce 0x175c0ba88290c8a 0x37442f088210bbe) (w 0x3c00480130e8e 0x240ba88291b42 0x20922f0c013001e 0x145438685e109aa)) (q (w 0x1d1c6e88a5d03be 0x242c085df0bae 0x31fa0efc013001e 0x2a5404a8c210686) (w 0x177c0ef85e90a0e 0x20a40b8800f0c8a 0x68c545417182ea 0x240b8889282eb))) (q (q (w 0x109a0b8c00f0026 0x26620efc5eb0872 0x13422efc43b0216 0x43421845e1869e) (w 0x436209830d0616 0x224a38ec43d1125 0xc2c216881b8bd6 0x1c740838171061a)) (q (w 0x3240678656820f 0x26660d08c1a8e3b 0x15f2527c5071125 0x8c627f84f90462) (w 0x297625081df0a3d 0x10d45c4898b1ae5 0xddc50387330d4e 0x224c133870d00e6))))) (q (q (q (q (w 0x297461f80b10e9e 0xdcc0d6870d0fea 0x104c18683670612 0x293c39881070e96) (w 0xc2c1b6881b0462 0x66c2c0830f02e2 0x8c40e681b2835b 0x5c4185836d1036)) (q (w 0x6b60d68581061e 0x184a0e6c4351711 0x1ccc2ec85d30906 0x224c287870d06ee) (w 0xc341b9827904ee 0x293c39881070e96 0x140c2be81e70462 0xc3c40d830b035a))) (q (q (w 0x6b62c0817106da 0x6b43a782a31125 0xdb41518774835b 0x1fd60b8836706e6) (w 0x122415489f30e19 0xdb43ba81ad0e8e 0x293e0b8836706e6 0xa640d182a90e19)) (q (w 0x2434527843101e6 0x1d1c40d830d0616 0xdcc1b68775035a 0x1d3c133817106ce) (w 0xaa43ba4a4f8fea 0x5c41b3837306da 0x1b6c3b186f894bb 0x29a439946f98dae)))) (q (q (q (w 0x3d42168c9d086a 0x1bac14c80f301f2 0x319a568c26705fe 0x10d43998b6580e6) (w 0xc2c2188db301e6 0x122437c4b67861a 0x1c340d18ad116ce 0x293c33c86c514ba)) (q (w 0x1d2c186830b05ce 0x6b43a3881b020e 0xdb43ba87f50e9e 0x41e0b8836706e6) (w 0x128421682ab0225 0xc3418581df0872 0x1ff20d6c5eb02e2 0x1cd430085030baa))) (q (q (w 0x23e431987470ac6 0xc2c18789750c6a 0x342a0efc171061a 0x77c3da86db0546) (w 0xc34185842d01e6 0x77e0b885eb020e 0x25d44808da91861 0x1cfc39e895f1266)) (q (w 0x24bc57380f9095e 0x99c1e686eb0db6 0x141c593463581a2 0x24043a381e90462) (w 0x18d439187b512ea 0x1ccc151874f01a2 0x77c21e84350e96 0x41c185830f0b02)))))) (q (q (q (q (q (w 0xdb40d68c3f0bd6 0x77e0b8837306ce 0x48c1f880631749 0x257c34084050816) (w 0x34449786d30db2 0x18d4151874e8c6b 0x3cc21a874b0e66 0x124c2188db3021a)) (q (w 0x30fc0ef8489091a 0xc2c37585eb035a 0xd9c1b9836d061a 0x41e449810702e2) (w 0x334a086c64905f9 0x6b633182c90306 0x8c20efc0ef1711 0x9e414f47f58a1e))) (q (q (w 0x206e26a870c8ffb 0x19ec39889171341 0x17a45b08b950a0e 0x1cd4062881b0e8e) (w 0xc3c21f84751712 0x1d2c3fe870d0616 0x2d34184830d01d2 0xdcc1b3836d020e)) (q (w 0x17f40ef40e982e2 0x1ff4185830f16c2 0x17a40b88309061a 0x2d340748c3f1bae) (w 0xdcc1b3836d020e 0x2e7c59340e982e2 0x7a20efc5330a6a 0x11d61f68b9514fa)))) (q (q (q (w 0x24b2152c2a51781 0x2d84283873107da 0x1ff4185830f0bd2 0xc246d1873503be) (w 0x41c5a680e90e66 0x5c41b9836706da 0x206c2d389909037 0x2d8428387310632)) (q (w 0xc2418785e903be 0x2d341f687fd0616 0xdcc0838da30e6a 0x1ccc0b8836d06ce) (w 0x16bc15240e981d2 0x1d1c3fe870d066e 0xd9c0838b4d01d2 0x3a60b8837306da))) (q (q (w 0x3fc5d287011881 0x2d32152c3ed0202 0xdb41b98107092a 0x2d32380c17106ce) (w 0xdb41b98107092e 0xa923fec17106ce 0xcdc17f86eb0e02 0xd9c0838b4d0ffa)) (q (w 0xe9c0b8837306da 0xd9c1b68107169a 0x1c32152c17106e6 0x3f45e082a5055a) (w 0xd9c1b68107169a 0x34ba152c17106e6 0x295a156c3cd1616 0x245c0f484d704fe))))) (q (q (q (q (w 0xbfe18c895f1206 0x344375c2ab1781 0x1c044cb81e88e03 0x1c0618c89fd0eb2) (w 0x1c043fac7f50e19 0x1d3c185830f0b02 0x77c2f483ed01d2 0xf439a82a50e8e)) (q (w 0xdb41b38107169a 0x1c060b883730612 0x2c9c2eb850713a5 0x160415287470e02) (w 0x2d3401e8309061e 0xdcc1b3836d020e 0x2d9437542a582e2 0x2f6c39786830dd7))) (q (q (w 0x141c28a87470e1a 0xc3c2c085d713a6 0x3a43a783ed0612 0xdb40838b4d007a) (w 0xa940b8837306ce 0x19ec15286ea8a2b 0x1454398853505fe 0x2d341f6803d0e6a)) (q (w 0xdcc1b3836d020e 0x1fd4074874f02e2 0x1c9c5ed87470bd2 0x1454398853505fe) (w 0xf41f68735054a 0x2d34185830f0b02 0xdcc1b3836d020e 0x3a6074874f02e2)))) (q (q (q (w 0xa9607484770e65 0x1cd430181df1235 0x35ec24887470906 0x2d3407487330612) (w 0xa9461f83cd020e 0x5c41b9836706da 0x41e675898481d3 0x2fea074c0e91125)) (q (w 0x16a420d41df8936 0x16a42d38d06854b 0x106e2e6881e85ff 0x1f0217fc2ff0c2d) (w 0xd7c1ad8b310676 0x31c32745158632 0xfb429b89048dd7 0x190c28585a28a6f))) (q (q (w 0x31c0bf80f68e03 0x257c48186c281ef 0x1fd61e384b68d87 0x5a23fec3430ec1) (w 0x8060ee82010416 0x174a40dc1a3123d 0x99c329491f96d2 0x2a41d780a08ca7)) (q (w 0x14442a784d892eb 0x293e25289a49323 0x29760d183371785 0x252e24783c11295) (w 0x18c0d48cb30249 0x2b461fb81cc94fb 0xfdc01a80310399 0x119c2398da6839b))))))) (q (q (q (q (q (q (w 0xec46354b0b897a 0xfdc57c842d08ae 0xedc2134b318bda 0x2da62f684f916cf) (w 0x30961d983b70851 0x281a106c20d16c1 0x2a4d3c073134e 0x2a62618c48108de)) (q (w 0x2a7254cc5ed0686 0x2ec0a34c418982 0xb1c46040bb816e 0xdee1bd832098cf) (w 0x2692620c17f1881 0x13146db4c7f8936 0x12946354c8d8bae 0x99c0f28b1a9923))) (q (q (w 0x1184113805a83cb 0x304202dc08b1362 0x175450e42d985b2 0x12d447a897688c3) (w 0x314c556841c943b 0x2b12556c0fd120e 0xf646674c11877e 0x16b44964cd387be)) (q (w 0x18743d0875509a2 0x11ec6674d078c06 0x34be32888609a17 0x2d2a6b9c4a10ff1) (w 0x162c2e1877d0b4e 0x11c46674b4b8a6a 0x33fc37c89b49b2b 0x350c43949b58346)))) (q (q (q (w 0x2a0c1ed8cce99ff 0xf845b84d438b46 0x350c2bc8ccf0106 0x4440878db28af3) (w 0xfac4c44d4395f2 0x1f7c03283409313 0x70a52dc3cd14b6 0x8ec0cd84d114ca)) (q (w 0x168c27e8533097e 0x166e285859b103e 0x29962ba84851b29 0x1bf42cd83bf1b75) (w 0x14cc530865b065e 0x28f440f84bf17a6 0x19c4532886110ce 0x1cc16e84830a16))) (q (q (w 0x21cc31d82ab0fb6 0x219a2cdc2a91086 0x16c414c4a618cb6 0x11545108a658232) (w 0x2f4c281819b11fe 0xf342f58a610a66 0x1c1436d8ba910ce 0x29ac3a186fd12be)) (q (w 0xaac3ed80730fbe 0x33fc43188730c76 0x166c43782a91086 0x11c42428ccf0686) (w 0x33fc431848310c2 0x120c4308a3d10e6 0x2992530c8731752 0x1b0c22a8a210372))))) (q (q (q (q (w 0x1e143a18c3d11fe 0x285c53586db12be 0x36ec51e87050dfa 0x1cc433848310c2) (w 0x210c43982ab0fb6 0x166c43783cd0552 0x2b4a532ca610ac6 0x77450b83750f0a)) (q (w 0x6ac19782bf1492 0x299426285071406 0x21bc1e68a610ac6 0xaac3ed80730b36) (w 0xaa442189810c76 0x6ae4398cff10c6 0x27cc60d869b10ed 0xc4c435885d0346))) (q (q (w 0x1abc4e088a30636 0x162c3c3877b0efe 0x1cc26488690a66 0xaa442182ab0fb6) (w 0xf340d5879310c2 0x21cc16e867110de 0xbf411d8c648b37 0x1b6c3ae89e694c3)) (q (w 0x1ed43d781a313cf 0x30f2532c2e50c62 0x298411d86af0f0e 0x189c3008a6505fa) (w 0x19c443787930b36 0x1cc16e81ab10d2 0x21cc31d82ab0fb6 0x120c15488431302)))) (q (q (q (w 0x260453c459b90e6 0x21cc67f88630bd6 0x166c15481ab0a32 0x1bec4cd888a94c3) (w 0x10f443087db0f3e 0x21bc1e68a61086a 0x33fc43182a91086 0x166c43381ab10d2)) (q (w 0x196c50f81c29117 0x196e38286fd0d5e 0xefc177c2ef0f79 0x28f44218dbb158e) (w 0x273c2b1865b10c2 0x218451e80730346 0x209a32dc8671086 0x2d5c58b8dbb0782))) (q (q (w 0x257c4818a170386 0x1d9c3af87650d5e 0x21742fe81a30cb6 0x222c31c81ab10d2) (w 0x10d44308a3d10e6 0x1f6c039859b10ce 0x210c67f8863087a 0x1214667465b8552)) (q (w 0x1d962388429094e 0x209e2608bf109d9 0x1b040798753048d 0x1fe415c871d0eca) (w 0x257c4cd81c30816 0x1bf437d86830d5e 0x5ec2c0885d0e0a 0xcec197807316c6)))))) (q (q (q (q (q (w 0x1fe215cc1a3104e 0x1d9640c85531282 0x16842e48b67199d 0xbf43b2862708e2) (w 0x2b1c1df87bd04c6 0x209c19782b91b76 0x1f6c43081a3147a 0xb746d78483090a)) (q (w 0x219c44586390cb6 0x210c0d588690b36 0x33fc43185eb0552 0x21ca0d5c98110e6) (w 0x6ae0d5886508fa 0xae62358bd51a15 0x166e558847b1991 0x21a43c981a31811))) (q (q (w 0xfac22a8a3d012a 0xfa443083a9084e 0x35cc25e847b08ee 0xae43de83d10486) (w 0x36bc3ed80730bd6 0xefc25e42b990de 0xaa415c884287d3 0x119c69742b98c8a)) (q (w 0xae232dc4bd19a6 0x21ba15cc5810872 0x10e432282b90b36 0x218c6d78d788573) (w 0x166e15488690572 0x78a3b2c9e305f9 0x17844a141e3876a 0x1e6c3d0899b0eaa)))) (q (q (q (w 0x24cc5e245e18982 0x20fc25788670e7a 0x222e1e681ab0c06 0x24cc30e8bc510cd) (w 0x250e39f873d122e 0x26060d5860318b6 0x13ba50fc06906bd 0x298652587038e06)) (q (w 0x250e0d586031285 0xbf24ddc9bb095d 0x9b44604a6585a6 0x28360bb8a0c94f3) (w 0x197407c81a11965 0x26044374ad38b62 0x21c42488643162f 0x2d9c5fa8b1696cf))) (q (q (w 0xaa442184d510d2 0x21c415587db0922 0x186c2a1899e962f 0xb9c17487a50c2e) (w 0x2184550879517ee 0x2c5c2eb85d910ce 0x180c435849101fa 0x21c415587db0356)) (q (w 0xb9c174899e8f2b 0xa6c53c8296933f 0x267c47c87b50db6 0x217430b861b0a86) (w 0x28fa58bc60310d6 0x207c3c982631402 0x12bc3de8563077e 0x24cc4b2875312d6))))) (q (q (q (q (w 0x1e9c3cd87a50d06 0x210c0d58615162e 0x21c415587db0552 0x267c3194a0190ce) (w 0x27fc39e85431266 0x4645b3c4b316d6 0x218406480cf1402 0x175c2ec85f510ce)) (q (w 0x180c43585b90be6 0x21c415587db0356 0x28063018b668be7 0x100c384831f1605) (w 0xa6434485b10262 0x4c617488c10d6e 0x8ec120870110dd 0x150c5db8869038a))) (q (q (w 0xefc1cd813102f6 0x18cc58e84af0ac6 0x25bc3aa896512d6 0x1e9436d86af1266) (w 0x2c5c3d3879b0f42 0x2174500811f0232 0xaa4421860310d6 0x1f6c06780c90356)) (q (w 0x17fa08fc8710556 0x21ba098c6430a22 0x47c43381311116 0x21c43ca88630bd6) (w 0xf34584411f8be6 0x17ac098886f00e6 0x6aa18fcad10622 0x54c2ed439b961e)))) (q (q (q (w 0xcbc3de8d8b084e 0x209c1df83cf0ff2 0x1cc00281a31612 0x190c5fa828b10d2) (w 0xc7c433839b10de 0x21841fb8ad10622 0x210c06285f3023e 0x17ac15587db0552)) (q (w 0x47e438879510c6 0x54c087868b0e9d 0x54e21684270222 0x254c091828f0c65) (w 0x1c8c38c86831266 0xfac1fb88610812 0x209c3fc832f02a6 0x17ac30181a30982))) (q (q (w 0x6ac08f879510c6 0x1f6c154884300e6 0x29520a9c8710556 0x2184299896b1266) (w 0x1c042ec85a50ac6 0x190c0d58bf50a16 0x2ccc326431f90e2 0x1d9c3af86af122e)) (q (w 0x13040a9834f09da 0x98c18f88690346 0x180c1df83cf0f7a 0x47c15587db1086) (w 0x54e43882a90356 0x48c0e082930c65 0x133c34186af1266 0x2c2448d87490e7a))))))))) (q (q (q (q (q (q (q (q (w 0x180c0398153095e 0xaac3ed82a91086 0x47e43881ab023e 0x21c408f839b10dd) (w 0x21bc4a188b2823f 0x47c43385d70262 0x21c43ca88630bd6 0x21bc5228bf4823f)) (q (w 0x6ac264861d0c2e 0x25dc256835c82a7 0x1e9c3d086831382 0x323218fc07302a6) (w 0xcbc18f8867064e 0x205c0e6842701e6 0x12242f585d907ee 0x7742998374839b))) (q (q (w 0xecc2be83cd0b86 0x2ea44378b610ac6 0x140988507098a 0x17ac3fc84891a86) (w 0x1e54431811f1032 0x21c40d586030552 0xcbc51e8a22863f 0x109c1f58a248737)) (q (w 0x1e844b789c10736 0x218418f886702a6 0x1fe42448d43039a 0x218c08f88190bd6) (w 0x180c15488430f2a 0x21c415587db0356 0x5ec4cf863082a7 0x1bec361879d1266)))) (q (q (q (w 0xe6c51e85630dfa 0x17d46c18867103e 0x21840a985b90bae 0x20644358d43039a) (w 0x12242f581ab0c06 0x1e54431811f0ff2 0xaa442182ab0fb6 0x150c581415390e2)) (q (w 0x245c588829b0c2e 0x13b43b3875f0db6 0x218419780f30982 0x17646c1842b10ce) (w 0x21ac42e85bb0bae 0x68c2f581ab0c06 0x15045748aa2839b 0x1ec430b861b0a86))) (q (q (w 0x1d7c3b186db122e 0x1b4a18fc6030ece 0x3cc430829b1996 0x109c21483eb07ee) (w 0x273c276862d065e 0x21ac42e84c1063e 0x21a40d185eb0356 0x1224246849302a6)) (q (w 0x210c3ca8863023e 0x1eba18fc8710552 0xe6e31887b513ce 0x2c0c3c082410b19) (w 0x2e1c30b83cb0f46 0xe6c17382e9182a 0x219c098886f0f26 0x21a40d181cd063e))))) (q (q (q (q (w 0x1224246849302a6 0x1e5443185eb023e 0x21ac42e82a91086 0x47e43881ab0c06) (w 0x28fa0a9c1810f81 0x60616982db0aee 0x2ea20e6c78d11f1 0xb4c0c0831f8aee)) (q (w 0x98c0e682e505fa 0x351433c87530f7a 0x17f407e84d510d2 0x110443187db0922) (w 0x6ac30a8819086a 0x210c4388643023e 0x7fc4cf44099a46 0xb1430687bc8883))) (q (q (w 0x245c4b2861b170a 0x190c30187ad0f66 0x2daa267c8710356 0x18343de81610882) (w 0x18cc321886b058a 0x180c15587db099e 0xbba220c8710356 0x11044dd83bf079e)) (q (w 0x180c267896b0ac6 0x47c2fe86430356 0xbbe43882ab0fb6 0x21dc4bb8b13110d) (w 0x56a220c3c7095a 0x15e404684cf8276 0x2064131860d05a6 0x13b40b087bc89db)))) (q (q (q (w 0x3d45d28b228a87 0x1a0c4e089770cba 0xf3c25b87490e82 0x15e427687bc8af3) (w 0x123424987f90a86 0x190c43582ef0912 0x1024430811f0bfa 0x210c43882ab0fb6)) (q (w 0x14cc22242ef9a46 0x245c49986170c62 0x1116301867b0cf2 0x4ec6a783e1199d) (w 0x25040408b3f029a 0x28aa0a6c2f31032 0x2bec6dd85cd0402 0x1c7c1978a6b0862))) (q (q (w 0x22c2058a350366 0x3d407c8157174a 0x51c062812301e6 0x17c43018081029a) (w 0x1cc25584470bee 0x124c246848905e2 0x20643fc894105da 0xb9417984450882)) (q (w 0x6ac32185fd05de 0x218443882ab0fb6 0x47c69188430812 0x15e20a6c85d10d6) (w 0x124c0a687bd02c2 0x348c421886b091a 0x102443082ab0fb6 0x2f9c257414d90e2)))))) (q (q (q (q (q (w 0x1ecc48b89650c2e 0xbcc0a688f90f5a 0x180c2fe82ef05ca 0x21c40d58643023e) (w 0x80612782d2829b 0x1e5a177c2c50c19 0x10260d586031246 0x228c18d89991749)) (q (w 0x1b6c35789c115ce 0x1a6c20487b50f5e 0x14ec29e88771606 0x217430e861710ce) (w 0x1cc1e6860310d6 0x222c249848d0356 0x18b460a85c28883 0x36ec20482e705d2))) (q (q (w 0x1e6c3d089331382 0x222c24684930882 0x6ac301885d0802 0x164a204c843079a) (w 0x12444c044418482 0x1024430843510c6 0x21c415482ab0fb6 0x47e0a6886f023e)) (q (w 0x53624880fd0399 0x6aa204c5ad09e1 0x722222c871015e 0x16627c84fb00b2) (w 0x2194222847710c1 0x7c453c41c9823e 0xb944a082970536 0x13b62ba8cce888b)))) (q (q (q (w 0x21c408f82b910c9 0xfb429a892c8573 0x150e060881289e3 0x83404882bf1b1d) (w 0x55a2bcc15902b6 0x15f415f83bb041a 0x15e62bc82ed1b1e 0xb042e984650c25)) (q (w 0x15e406080bf0583 0x219c2eb8507098a 0x180c30a840109e2 0x218c0e487f90912) (w 0x21bc15481ab0572 0x47c432859b0bd2 0x90c562446590e2 0x219c32d85350f7a))) (q (q (w 0x218421f809507d2 0x1f6c0d5807308ca 0x218c0e484891b5e 0x21bc15488430572) (w 0x47c432859b0c8a 0x13b450243e990e2 0x19441df847b08d6 0x18543ed807310ce)) (q (w 0xae44318daf0356 0xfa4285895510c2 0x21c42cd85e90c8a 0x210a232c11f10ca) (w 0x119643884650552 0x832276caab1729 0x11145dd8159065e 0x1c8c38c86db120e))))) (q (q (q (q (w 0x45432f44f181fa 0x81c0038b611282 0x2e946468bd10072 0x33c27884030622) (w 0x142c27680c50192 0x17a415484c507da 0xaa4421854308f6 0x218423285d7098a)) (q (w 0x1fe41f4850b12aa 0x7242448495092e 0x1f6c2f482b910c6 0x21946d786450b36) (w 0x21c40d58615023e 0x47e40c886b10ba 0x72612782d50491 0x30a103c139028d))) (q (q (w 0x117c2e940c384ea 0x2de05b80b90856 0x116459880bd0ba5 0x178c1fb80b70822) (w 0x1ff205bc4c50bda 0x2cb425b40b98bda 0x9266d38428817b 0x93e03480631459)) (q (w 0x16c41f888c10531 0x10d41fb84268573 0xfa624382d58bd6 0xe141f28a6306de) (w 0xdbc1d483e888b3 0x126c5f043e9870a 0x18f40e4445f86de 0x109c19784e88393)))) (q (q (q (w 0x100a232c3eb0b5a 0x141405c449b8626 0x13a62b986328173 0xd02276c0751aa1) (w 0x13c61aa835f007e 0x15ce24983c1095d 0x6be2628509035d 0x15e606787c10805)) (q (w 0x2b722c6c349179d 0x12244e340e781ce 0x166e216842b065e 0x2622edc1611819) (w 0x1c40b140998466 0x240c48b8a568467 0x17ce11a857c8be3 0x17d6017838d0651))) (q (q (w 0x34ca2fbc0cd0dd5 0x329a101c2bb0406 0x345215dc88305d6 0x29cc09146338336) (w 0x196e2d68a9c8ca3 0x20e232ec0e90e6d 0x1abc339417182e2 0x17940c7855a8cbf)) (q (w 0x1f8401e87e28ab7 0x212401e884a8dd7 0x229c01e88b68e03 0xe4c1c68b9e8e13) (w 0x1cde1598cfa871b 0x153465f89ed1aa9 0x1e362d88cc48e9f 0x1e4e14b8ce50531))))))) (q (q (q (q (q (q (w 0x25aa2bcc5790815 0x56a3cac8f90446 0x2e040b847978272 0x1f6e2ea8cf48f7b) (w 0x1d823fcc5e51aed 0xfec0ef47618a0a 0x4c62eb813083bf 0x36d23fec5d71321)) (q (w 0xd0c5b448198a46 0x20e62f68d42904f 0x1cda1f4c3ab07d1 0x14945a347378a46) (w 0x2176198894a9087 0x1e42361c3190d85 0x17640f54791882e 0x21865ec8b8c83d7))) (q (q (w 0x364a1d7c3af19bd 0x3e453e486581a6 0x105e20b8d4090cf 0xae2001c7dd0005) (w 0x6dc4c742b9860a 0xe761ce8b02860b 0x167c27d82271b1d 0x21a6005865c844f)) (q (w 0x1c42435c13b026e 0x2ba437ccaf1972 0x12542744871892a 0x222e658877906c6) (w 0x49c09280f919cd 0x1964673852e925b 0x14be496806900c6 0xa5a0dfcb0d037d)))) (q (q (q (w 0x2af215ac2b50566 0x177431e854d15be 0x441a387608cb3 0x1ff62f484c50ffa) (w 0x64c0c68cf7044d 0x32fc38384c50bda 0x30120c6c5e50a0a 0xe7420c42278a22)) (q (w 0x24344838bbb18a2 0x33c091439d81fa 0xe144d1492d80ce 0x206640c858a9287) (w 0xd6a24ccbb90931 0x23721bdc35d06f6 0x89c04a8ad902ea 0x10e40bf86c711a6))) (q (q (w 0xfb44a88bda82eb 0x2ab45da8bba8d8f 0x158c502494b920e 0x68c2b2839a92a3) (w 0x2a2c279829a9303 0x268c4a18248931f 0x3cc63f88110942 0x117c2398ccc8493)) (q (w 0x2d940ba88a917aa 0x1b6435586810c9a 0x99c12482990dae 0x17ac21c82a310e6) (w 0xaac3f984d51172 0x68c27284ab127e 0x1d8c056417594fe 0x92611082990dae))))) (q (q (q (q (w 0x22a20d5c2a30355 0x6ac469837708ee 0x2374255893f012a 0xaac3f98a7f02ea) (w 0x141c262894a88bf 0x2d944698d110cf2 0x17a4133837701a2 0x22a40d583ed01fa)) (q (w 0x117c21c843f1172 0x1fcc53f817511ba 0x34fc4b841758556 0x117e225828a8357) (w 0x252e0ab8457090d 0x26c24c8c17511dd 0x24411a84f500ae 0x348211ac2bf0766))) (q (q (w 0x8c45b08365000a 0xaac3f94231898a 0x264424888c69333 0x1fcc15588ee9323) (w 0x216c43989910376 0x26d20ddc8ef0546 0x23ba439c0fd0922 0x24920ddc1bb0552)) (q (w 0x24866888921176a 0x2e92492c5b11911 0x102c20283ef07e2 0x26c60f981c29323) (w 0xddc43182a3116d 0x16b45bc815290c7 0x26d66738b7682a7 0x49a47bc07311ed)))) (q (q (q (w 0x158246bc12111ae 0x1e52107c20f0726 0xcc459043938922 0x241c49d82968ac3) (w 0x1a1c646493b921a 0x19cc0cd8177152a 0x1cc4e089d50386 0x94612d82508d0f)) (q (w 0x327a113c5d7044d 0x1b4428a46a98d52 0x30405f85d28a2b 0x306343877e817f) (w 0x1c1a297c52f06c5 0x20450d45d38bc6 0x1b46436869c8d0f 0x13ba436c0e3175d))) (q (q (w 0x185a10ac2150432 0x33ca1bec4af06fa 0xc4c45149bb8c7a 0x14f422049c7878e) (w 0x279e1978d8693ab 0x1a2a4f6c0f91a49 0x7e435e4a018476 0x6fa35ec58b0b22)) (q (w 0x6fe0ce86db0d5e 0x281623484791699 0x14fa50dc8631131 0x1e344e64a23945a) (w 0x240c48384168f1b 0x4160848104946b 0x4dc0f7805b0e61 0x41441681550272)))))) (q (q (q (q (q (w 0x20b44a0405b8102 0x12742518b268213 0x129c2528b26893b 0x21cc28188c88947) (w 0x974467884f0366 0x21cc4674a3d84c6 0x140c15788c90c86 0x1f9c42781b315c2)) (q (w 0x2914154845e948b 0xfe413a8a3d05fa 0x79c45688bb0e62 0x213a0f3c7e70586) (w 0x97446488cf10e6 0x154053850304c6 0x4143f381e70092 0x33846c882c302aa))) (q (q (w 0x79e45688bb0272 0x2f341e58d13141d 0x190c08f88cf04ce 0xb9c25788d10546) (w 0x314c0e6879b0e7a 0x41446987e70c06 0x4dc0aa848301e6 0x8e40cd804b0e62)) (q (w 0x220c10982fd014e 0x22ec45681e703de 0x128c1db83ab0762 0x22044658489093a) (w 0x2c9c047839500fe 0x2504041814508de 0x29a0a2c82d0102 0x1cc40248055075e)))) (q (q (q (w 0x574441813703cf 0x25040a2879702b6 0x20b42378b27011e 0x50403f80830102) (w 0x336c15188d0828b 0x22b408b80fd1542 0x227424480830946 0x1d43984145828a)) (q (w 0x12740aa805b026e 0x1f9c08280830946 0x30a02dc07f028a 0x7bc398845d01b6) (w 0x234045814f164e 0x20c040882d011e 0x1fc0a287e7020a 0x30c4a0805a8187))) (q (q (w 0x2c9a02dc081105a 0x4ec09b888303ce 0x20c0ad879702ba 0x2044a0805b00fe) (w 0x9d455d405b905a 0x7bc16987310c22 0x23c046808b164e 0x204416894100b6)) (q (w 0x293202dc07f0106 0x24344c58a55141a 0x29044c240c38da6 0x18c459a840b043e) (w 0x199449989970f4e 0x51630186c50d9a 0x84401285331451 0x514526817709c6))))) (q (q (q (q (w 0x30c14b89eb01f2 0x180c13386c9058e 0x50c46988bb04ae 0x2204465847118de) (w 0x31417280ab00b6 0x37408f80db0fce 0x7c422780df113a 0x2ae0478b270212)) (q (w 0x25940a1c5731321 0x293407c86cd132e 0x8440618177125e 0xbac1698883071e) (w 0x16c41688cb1282 0x234a061c11f05ca 0x31bc45d80c3090a 0x37444e87e70156))) (q (q (w 0x23c06280df01b6 0xb4c0a340ab811a 0x16c416808d0156 0xeac59340ab826e) (w 0x51622b80a5070a 0x79e41681470406 0x128c4a5803d1159 0x80e44e8157093a)) (q (w 0x29446982290185 0x11ec1c284851176 0x55c0f380c50406 0x3743f3889d00b6) (w 0x55c0f380df01b6 0x2ae09b805b0156 0x2ec061c2ed05a5 0x2ae02d882d0156)))) (q (q (q (w 0x234126814502b5 0x4dc02d882d05a6 0xaa403e41458156 0x2c0a0f3c0a911a2) (w 0x12ba101c9011756 0x1b6c4b28c7b078a 0xfbc10187b50f66 0x1b2416488811196)) (q (w 0x257c39f88b2843f 0x233c427821f080a 0x220c131825d0562 0x121445d88d303ce) (w 0x22746378379070a 0x36c244808f164e 0x115c08f80c501be 0x24dc0a3815902aa))) (q (q (w 0x4dc05581450176 0x2ae02d882d001a 0x1014050807519b5 0x44439f895f0576) (w 0x12ac1e684a9095e 0x1224045805b105a 0x2ee1b4836504f2 0x1cc405d847b1175)) (q (w 0x160c31440bb8156 0x36e2028a5312be 0x336c27683ab07c9 0x22ec4568c1d01b6) (w 0x160405d849d0946 0x1224055873100b6 0x55206dc60304f2 0x94412d81390212)))))))) (q (q (q (q (q (q (w 0x20b408280750142 0x2ac398808b00b6 0x42660780a4820b 0x10144af82630e7e) (w 0x22c02d810519b6 0x9e424480ab0e62 0xf8c13180a4820b 0x233c08288bb028b)) (q (w 0x1cc4045805b01b6 0x16c0a240db8156 0x41605587310116 0x41445d82630211) (w 0x2ac398808b00b6 0x316c45641058912 0x2ec24e84a31176 0x1ecc4b28105119e))) (q (q (w 0x121425140bb81b6 0x2ec469803d115a 0xe1415d80a48177 0xfb445684a30222) (w 0x22c02d882d0176 0x1e5a02dc0ab0e62 0x2ae44182571282 0x47a05dc26f14f1)) (q (w 0x6ec45440db85ae 0xe4c39b41059172 0x1ecc0e686170c36 0x12445508bf70f4a) (w 0x5160368afe8213 0x3b607680df0cb9 0x1bda0f3c1a30491 0x19943a981c5190e)))) (q (q (q (w 0x51210fc6830d5e 0x148c0fc8c7b15d2 0x88437181e50382 0x68c0bf8cb718ea) (w 0x16f42db8b8e828b 0x8a6367861683f3 0x2504176855102d1 0xbe40c0416985e6)) (q (w 0x9262ca85488303 0x212a126c2dd0ce1 0x2f3212bc8491406 0x31da13acc871272) (w 0x16c44b342c38476 0x3446c48a810cf6 0x79e13381e685f3 0x15c40d3822f0449))) (q (q (w 0x2efa112c2e9043a 0x86c695422f858e 0xad614c8297056a 0x5521b4c27f0809) (w 0x2dea1d5c1590772 0x115c25e426b84d6 0xec6321857c875f 0x323426d83230abd)) (q (w 0x65428384c50bae 0x15f41dd8a128773 0x16321e2c1dd16ea 0x6521e5c349041a) (w 0xa8c4c143f983ba 0x117602c85a288af 0xca426d819306e9 0x13d41b289d30abe))))) (q (q (q (q (w 0x13ec27c81dd0362 0x57222fc4c51b1e 0x27a4205405780ae 0xec42d2857c893b) (w 0x77419483650706 0x28cc2a48375006a 0x34e43ef43838bae 0x131440f8563079a)) (q (w 0x175c3a744a98a0e 0xc9c1c78b9e89c7 0x13b628384c513ba 0x152614180c71875) (w 0x12a22c1c3ad07c9 0x1ec44e084a98f02 0xc9400545bd8f5e 0x18460ba88c6864b))) (q (q (w 0x1f7a314c00b1a41 0xc7406681730dfa 0xfac213417380d2 0x20fc39c832f0912) (w 0x4442c642ad855a 0x16364bf8c1c863b 0x22b437583771131 0x1c844ae46cf8e02)) (q (w 0x1b8e36689970d96 0x10c2375c0651431 0x285237bc343094e 0x166c0798a1d16fa) (w 0xc64204459b80e6 0x102629a82ff0e72 0x6aa058c0b1023d 0x11020d5cd7f0b5a)))) (q (q (q (w 0x23c50945398a72 0x11ac005425b84b6 0xddc3a5473788f6 0x24de1bb87f69103) (w 0xebc536494b900a 0xd7c0328152875f 0x54e18c8a6b0e42 0x19ca4aec2a3023d)) (q (w 0x37c185496795fe 0xc640bf81aa93a7 0x11c42428a508357 0xd7c11d8be693bb) (w 0x6c0108b010046 0x15d41a184fc8037 0x116e22d81468043 0x27a61948bd11a41))) (q (q (w 0xe340a34a0d800a 0x330c64386b6871b 0x1d6c3a88665037e 0x28660bf826717da) (w 0x15f45b083651461 0x352a514c4c5057e 0x2ea451f448b8916 0x28c628581dd0aee)) (q (w 0x87e13381bf043d 0x337251ec64317e9 0x29160bf8c4717ae 0x17a440f8aad1a91) (w 0x1df451a877a94af 0x29b66ec8bac946b 0x239253ccc310515 0xaac3f148e58cc6)))))) (q (q (q (q (q (w 0x11ac23d862894fb 0xa5402080028c53 0x2e72001c267052e 0x14cc29a87e70bae) (w 0x2a0611b815c8083 0x27dc0328c991975 0x321c2fc88c1140e 0x34c3ad86af0cca)) (q (w 0x14d452284d70196 0x5fc18c8267045a 0x2ac46ba83ae89af 0x1f9c23584d70fde) (w 0x19141518095023e 0xaac3f587d90fca 0x10e43f2475b8552 0x1f923adc75b087a))) (q (q (w 0x135c08f4a458556 0xaac15189690fd6 0x441ee83ae9543 0xbb46c789b30aea) (w 0x6043e9846b03f2 0x1fbc2858a3d0b72 0x18542f482ab0fae 0x2a8426482a90c8a)) (q (w 0x11721d7ca450eb6 0x11ec25d8bc10aea 0x195c50c84bf08d6 0x6ac4328bdf0196) (w 0x142c151811f04ce 0x1fac322822d0bd2 0x1f8c1f682a90fb2 0x135c4ae43dd8886)))) (q (q (q (w 0xf743ec87eb0fde 0x29143ad83af0886 0xd9431443af8552 0x117c4d980051a42) (w 0x1f9c2eb84c50a0e 0x100430a85e90886 0x2e0c4c843dd8552 0x8b44af8bf3060e)) (q (w 0xd7420a88f88887 0x286615587e68c53 0x2a86262824900b1 0x13142f484bb08b9) (w 0x27a222ec0950a0e 0x1416980f1071a 0x11744d98577001a 0x100430a87d30a86))) (q (q (w 0x13142eb82a90c8a 0x17a42838c210556 0x286404a83dd0546 0x1d6c5228645075e) (w 0x3c615587ee801b 0x291415584770fc1 0xaac69e400d801a 0xd2a006c00d0c22)) (q (w 0xe3648b879d1742 0x8b414b80bb0535 0x363c0ee8a3e8177 0xb2463343af80b2) (w 0x1b0c37e43dd845a 0x42c5794543958e 0xe8c0a987a28eb7 0x20fc39c8b4b05fe))))) (q (q (q (q (w 0x54e1e685350632 0xa8c4c1852b0fe5 0x342ec8a3d0fde 0x1544dc42ff8556) (w 0x15f409783b70776 0xee44d982f503ba 0x141c5d484ed012a 0x260c17f87e7098a)) (q (w 0xaa42f48a3d0546 0x176400684130556 0x1f4c2c18aca80ab 0x8ec56a8b9f0646) (w 0x12442c689450a66 0x26cc56185630956 0x141c26284131752 0x1f641e685810bd2))) (q (q (w 0xbd600682a90556 0x1fbc151840f17a1 0x1422b87f305ea 0x13142838ba91366) (w 0x104c15582a90bd2 0x35a17ac055001a 0x26f44e08c4b0036 0x1ebc35786651206)) (q (w 0x2caa00dc7b50f5a 0xb941d782fd0b9e 0x30742e388f90ac6 0x12443f982a90bd2) (w 0x1f5c3218181001a 0x1b6c4e640d78556 0x1f4c06b87b50036 0x99c241800d0922)))) (w 0x1f6417a87e7023e 0xaac3f086430552 0x37 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93694924242954495826526229),(5,119860593524869),(6,136904700592152),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,616566985905080838984580104216),(15,6896712543703238274698767224741908),(16,8892375605649576943782),(22,846767449990922373),(25,73753035317191154599231637),(30,16979255381),(32,5050894465309011651427300757315608),(33,68007944116079295816859781),(41,8265105224756295360647),(42,9187518998982829989912),(43,8191250689517163757703),(44,9076870068535266394289),(45,564568061395294630890575667253),(47,1477242804882251783),(48,10330568516987066195975),(72,74357461319992923332534415),(74,1153058409308528856),(75,67102983763327300746215558),(76,927846537203146886),(85,8191151594932198842510),(86,13209201878897367883817),(87,68725785682005),(88,8412152194057900466201),(89,193520556793888),(90,124824616366432827151122451),(91,4685803661178187157829537433280644),(92,1085494519158989007),(93,93695662009124756369096708),(94,3579028655863706599444),(95,619044377583625476291826188443),(96,111532594378455659948875801),(97,105016045355167),(106,8191210140077751648279),(108,25389877416324768745963524),(109,1548340),(112,1026939476591943827),(115,73752444949314401802985605),(116,80273342496881),(118,131955690741894),(120,136905304703000),(123,30528586917451534510006291),(125,1022572326136232493918474911748),(129,116561924366473),(130,138552828133500),(131,4259943248836475756883808318666123194986348588),(132,309521885637903525114577887254),(134,76171477301769266567545008),(143,1474612),(151,74357793388417197140197542),(152,1121531563320582360),(154,155037515333659),(161,106398016389492382388879366),(162,4132534598801453031449),(164,8191286718314182787217),(166,563003285574238233),(169,37783101304554912416964649),(175,9335092931777203462169),(179,51509734987502575367690101888523583492),(180,633898146455071686178555314335),(181,604186074354943536047022768325),(182,9003056068993060020293),(183,1139500321626857493),(184,1966243),(185,34156139355750087683940357),(186,138555177050236),(192,633901471333126028036807303330),(195,810742502202318983),(196,10773348927599370608644),(198,596759038729724023150615363765),(202,810742502202318980),(203,1026915284316102788),(204,1026919682362613892),(213,454910295165706260),(214,114859316620751259287593005),(215,1040457422433755271),(217,95668787273862),(218,126455515504774),(221,138546787311701),(223,1950086129596571684),(228,1139543212245262498),(230,563001636306796566),(237,1769972931565568044),(239,9076811514592278274183),(241,15436669071),(242,463926290983329833),(243,463926290513469462),(244,1531279404348096532),(245,76171514150221969146683555),(246,262463237744553761984097738756),(247,102266259734690),(252,77380292445404361280209055),(254,11363685274753373192237),(256,132503836172450),(257,7748160275083819210933109015461932),(258,140753394712749),(259,846779544954372236),(260,98967322140813),(262,74357498236005667501834391),(263,138554371768461),(266,1612345296145489967),(270,170427658133519),(271,589389830966391906244801195351458489483272),(272,1337625720956297257),(274,15681344921750932439087),(275,1121528813736173783),(276,37783433354955435490443284),(277,131957436039345),(278,67),(279,1387177408666705940),(280,41875671944174631588166372947366822056),(281,1297059234885861385),(282,4990067045959009042495797848498335),(292,4949504702631821179408496675135656),(294,1139547611097506004),(295,1787965337627672585),(296,1085469776657268881),(297,9187523510829667180641),(299,77380439978812452836638760),(301,8892267506061561553041),(309,15385134050510213914643),(314,4612235486722341052457),(315,102266662445202),(317,11363649242107861958661),(324,1121523314164293729),(325,73752887684684622807072900),(328,3579091735398031032340),(334,1950092726867640342),(335,1384500),(338,1540298698364862486),(339,1253416),(342,609131789255329249003517517909),(346,93696326290079139970195478),(347,144296673259875601143110425163495599390726),(348,6287809446113082419602002656018436),(349,6530877072654057218190),(351,131957435981998),(352,76171403532808471092543643),(353,6530602298644451631112),(359,8892262976071775912072),(361,12685000866),(362,1121518367436087494),(364,1080994216388567221),(375,1153054008509866045),(378,9187519006129655570456),(380,3136185203104231399446),(386,61151141169391593562327507002926112785),(387,224307217989731),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(398,8523368657784919023751),(399,9187564043226515365985),(400,11953940565911115702276),(402,1031444175261311109),(404,116561924366468),(405,226505905651792),(406,125358554259588),(414,16644563116),(415,15975317239537992892433),(416,12027736550504854511622),(418,74357129229057803783684231),(421,208915598770236),(422,126457663250566),(427,999903583431549078),(428,4058720597062372016160),(433,15053020595190753755202),(435,923326993851793540),(436,12544168821174892404773),(437,116561924366485),(438,932334193106534532),(440,1540284404713701401),(441,986377388634980484),(442,604186074354943536044875022504),(443,454910295165706265),(445,99143871148965503038455812),(446,114860939934234693262360653),(447,13429734148748914237484),(448,1932106369327538188),(449,41377069449078603983226172223876563109),(454,126039704213831215213092924),(457,1720443783642538031),(460,180326282944580),(461,549499634591449126),(462,68623545440669773249277383509488795673),(464,227056735150159),(466,1842030525603495980),(467,62129319952471),(469,932349587141902486),(471,42540407641476774044602678502632472744),(472,1157562009472581806),(476,41875732781497202035038913498015137924),(478,8892371093253319286929),(482,1080995314021015697),(485,4990047236500344324700459672862855),(489,1585329197751148561),(490,2271892347914856037619194541916176),(494,309517048606306346713332465668),(500,9298280532616561696975),(508,810744151469760644),(511,981902380739747986),(516,68727060865109),(523,7221384604042931439805398318759940),(525,9187550532977523581025),(530,1121528813937418453),(532,999917878962077846),(535,3121521),(544,13577312604387119833129),(545,69288483996734505005535121699787677702),(546,51511459178040418984873391831166107652),(548,77380403125888046736244888),(552,1585320401255948368),(553,12101573072442370629639),(554,382851053672497160),(556,76171514195257416134353105),(557,76170591731941943691870348),(558,77380440019383342121918689),(559,343045504566678583783684559111466365124776),(560,16980549732),(561,9150274191577006022788),(562,886439425257565840973453123667),(570,3726634162788906508308),(581,1540284404982276118),(588,56494339993990114379708428226505752596),(589,186922681647181),(590,180875367579668),(593,8412719718539650654308),(596,1052348174497300639379526262792),(609,222108194734179),(611,15436906723),(613,3984951630218375110697),(614,118209647992979),(615,999919526551478414),(618,56630687637529),(619,37783101304554911611396137),(622,1062977070777794724),(625,9335174030110903541972),(628,115465919339359775612452942),(630,76171514195261264894795909),(632,99143944944950097314693188),(633,2548009),(634,117661570228358),(635,76473745654672370307825840),(638,1071984270166769830),(640,77380587363621010089959569),(650,4650192712743563726535591764084349611781718020),(653,1117020816129425449),(656,1400679964164538406),(661,563012082607071319),(662,563010433473847383),(663,5679337159514763458467752835285017),(664,562996686692458521),(667,3210116313280722411545),(668,13577312600538829135913),(671,8032745361071041046989189721571369),(673,30528955996463040787939345),(675,13429734148748914294828),(676,51177306242105847302383458256748224518),(677,13429788191944442740780),(685,8449626711987857039533),(686,1080994217999302828),(687,1135039063399170220),(688,1477234009930588168),(691,279808000370424893023302664236),(697,23623114831),(700,841831266384576189692098322438),(702,131957436039342),(703,131407076245678),(705,1080995317242536140),(711,15680241429891399680048),(717,4990007617582793082260203461935129),(727,463918595072925721),(729,1927607717301207090),(734,115763834747106866422882312),(737,4612235519711716933712),(745,8892393620049025999012),(749,1261061223655587857),(751,1013428126947205273),(752,14056914439506230026321),(760,15385147566807593812028),(761,131957436039359),(762,14228693133),(763,14499438108649850052614),(764,1387177408666705956),(772,12064553466461813907462),(774,1153054008510218385),(776,138555176222816),(777,138555311210682),(782,1711436586065731685),(784,1878069767647412269),(788,945885326543316805194851999752),(789,1612349146650951721),(793,9076843046387409870887),(794,262470492295739754825021333526),(795,16644841678),(799,7748727289708029658852625431715862),(805,1751936540138848260),(806,1333122117302255641),(807,1769950938648330244),(808,10330933365181262250004),(809,3209972182148117110804),(810,1751958533056086060),(811,1823994134176776196),(812,9335137994714465665188),(813,30528439411059537521967124),(814,131951194325124),(815,1950085029682249753),(816,463922444504473622),(817,14020088513050473570349),(818,3547445),(819,227052506890262),(820,3514641),(821,2892049),(822,1612345298024710185),(823,188022797295635),(824,9335174030110769184956),(825,1333091880732491801),(826,25994340200031293565616132),(827,1477234008789229576),(830,609138741206458775317888958597),(832,3514649),(833,3547417),(835,1085481871016599694),(836,3318043),(837,936845489248256133),(842,3318049),(843,3350817),(845,3252517),(848,3252519),(849,252559716987521837668862312452),(852,13023910245339240800273),(853,3481897),(855,3547433),(856,126941712344346214680379418),(857,14352044320389790793794),(858,1783483730447679532),(859,1819512527466643500),(860,6862963503626974257287),(861,14499618272979467206722),(862,7464206541842064321420503518871568),(865,229254953082916),(867,3800421139085556629524),(868,562996686692458516),(871,626466576546281771999783731253),(872,161084896190480),(874,3137847),(877,3547447),(878,14794766178158820032578),(879,14942340130748496445506),(880,136351925542928),(881,169881325183012),(884,1117015317564457119),(885,34155733378734739530481671),(886,3187015),(887,3252549),(888,2941239),(890,218259904036963),(891,74357461270451130555687062),(892,1400681613432176678),(895,3023177),(896,1139528367697362984),(897,1481744757457207334),(899,9003096605238333579428),(900,139104865665236),(901,14610298737421724516418),(902,756685010740740136),(903,138554573168781),(904,1878068121400131634),(905,1896082519909613618),(906,1945622115810689074),(907,10330559500991047294984),(909,154487088627732),(910,14942245541958624911366),(912,3481957),(914,1126003273486475423),(916,250079908047615781915729231880),(918,3514711),(920,1026900988382969956),(921,954843394345042004),(922,1134987379439861884),(923,15101182085),(924,563012082606973010),(925,963850593599782998),(930,140749300031549),(931,1035908187637710950),(933,684627416702812184),(934,1008886589873487968),(935,9335151512112766689492),(937,10330613552982870114321),(938,3449189),(939,508966136084504593),(941,7969961827575153287321),(942,3449191),(944,9076883578784258318534),(945,3481959),(946,114857398452136205500760172),(952,8560320698775009263749),(953,139102448779348),(954,136354073264332),(960,3481969),(961,4612194980714644938793),(964,124825391359385098214801449),(965,1535789599904047121),(966,1540401502701821959),(967,194070111043606),(968,14648255077280829849604),(969,93702598165043754723098630),(970,210015110283311),(971,999903583431549070),(972,14942340134597927993410),(974,1878069769795043388),(975,12101519022650443505689),(980,3137877),(981,136354073321678),(988,1878069771674361892),(990,139103590449315),(991,126451421151299),(992,32039670540121858879045636),(998,131951059804241),(1002,1720442134777831503),(1005,1139547611097522392),(1006,548888),(1007,1477242806694608904),(1014,1477290084553531417),(1018,193520556679200),(1020,8707894651364685815941),(1021,936861434247258248),(1022,75264524642111616764641415),(1029,15385039467769401614361),(1033,623996137740766995190251774107),(1035,1121518367436087446),(1036,61147003104704680988952183158996320300),(1037,1396172512890789910),(1038,1117010915759415428),(1039,9187550532977523703905),(1041,9224493560170953719986),(1043,70126220951342823417462991),(1045,9187514495383337353363),(1047,307042076661112988414421516332),(1050,188023401308247),(1051,9076770979995400183955),(1052,69823657410009289765150852),(1053,13134545706773861802025),(1057,33854018585804027250196524),(1059,3136252754899148914708),(1066,277331515939669825596911108140),(1070,436896997912608790),(1071,3136252754899148898312),(1072,609136020532996765649315479700),(1073,7895661374394757095449),(1074,3136315816840482070533),(1075,463898251557543943),(1076,8855419053362740609158),(1077,8855365009064680710278),(1078,972861642219069573),(1079,567659611894114294978831787170373013356594),(1080,68725584355413),(1081,4169428084752130580505),(1083,14610298741271156064322),(1085,262472305868936625203332784144),(1087,2150190453584585897409895756611588),(1088,376377902679493479970225168425),(1089,102266460979345),(1090,1085480221950484616),(1091,1787965337627713540),(1092,12101491998303833104409),(1093,8276168938333729681868740755030082),(1095,210013231210558),(1097,136349240836228),(1098,74357424408491479600349390),(1099,123314603042287727034376258),(1105,1477224662806372377),(1113,193521630584926),(1120,262463237744544753136515039236),(1126,304565289519188591122839879724),(1131,1012719580152844817852717539348),(1136,1711436585125765173),(1138,4237311749177297981555786200275051154778791982),(1140,226506979418199),(1144,1540287703718486098),(1145,1950085029682266120),(1146,2892057),(1147,3579091711206761898004),(1148,210015110283326),(1149,1540282755446382614),(1150,14021056788619625930829),(1151,193521630584864),(1152,210013029818430),(1153,3416421),(1154,1387155418501259289),(1155,3383639),(1156,3210102802482376941576),(1157,1481735960290443286),(1158,3383607),(1159,2547993),(1160,154485544861718),(1161,2287634973514098982932),(1162,3136225744846726570006),(1163,3416445),(1164,4612194980717128024096),(1165,4612235516962065334352),(1166,4612235516962065334304),(1167,76171403532808471092609202),(1168,334876401347877404246840432241967907389460),(1169,1720443784716410942),(1170,1396172514904227881),(1171,16980574292),(1172,188572552904726),(1173,73753035317191154129739940),(1174,10330559509787341668357),(1175,170428463489046),(1176,186922815889428),(1177,3383679),(1178,3137917),(1179,6198817633038575771673),(1180,3121461),(1181,1860034479557951510),(1182,1720443784716410974),(1183,141303955292256),(1184,105014904504479),(1185,9445746394417134674079),(1186,4612194985664729186352),(1187,32040113279980280173764628),(1188,1099005867796832419),(1189,8412471989216077062169),(1190,3137889),(1191,1724931989905735712),(1192,633901471333126026386197807215),(1193,1860053722890649650),(1194,9445854497302006997205),(1195,3449141),(1196,1855536379099480096),(1197,2941271),(1198,2039860),(1199,3416405),(1200,3579091735399373602836),(1201,9335137996365948010692),(1202,3514721),(1203,49183707736378315734712009431451901968),(1204,327704),(1205,210015110414430),(1206,1860038328989302806),(1207,3449173),(1208,25692699239112873404039188),(1209,14094852763866106617878),(1210,932341889620869256),(1211,1261030437799796758),(1212,3579051200253008281620),(1213,210015110414398),(1214,1387137825039876101),(1215,1724940787072729168),(1216,549501283858890793),(1217,1139537711398584407),(1218,262470492037476332793191841836),(1219,16980549684),(1220,9076770979992178516051),(1221,3416373),(1222,589420569242000927812282542216562671239174),(1223,2287612460464636895254),(1224,12544263398417475207174),(1225,30528992889958886600376340),(1226,3992255358286323701794516048296098571097358340),(1227,3514709),(1228,138555176222744),(1229,3383655),(1230,1657386792661942317),(1231,477416199211614252),(1232,208915598811237),(1233,9445746394417134698655),(1234,9076798003793396162710),(1235,30527332484809677464608790),(1236,169882936098876),(1237,4612235490570833002516),(1238,1661854653530554376),(1239,2531625),(1240,10920675176161825038344),(1241,609138741206458775317888958598),(1242,2069018730951779147328130038013958),(1243,12545173125540996358164),(1245,9335137973273452036258),(1247,140750105337905),(1248,3449161),(1249,2892105),(1250,436893149017931784),(1251,12101501008251732697113),(1252,210560637878310),(1253,549490835746865190),(1254,1396163716596441095),(1255,1612349146651205673),(1256,10330415389651463372805),(1257,7859209280796557885572),(1258,13577366650331427348521),(1259,3023145),(1260,2810167),(1261,4612235510913610252320),(1262,139102449680468),(1263,169328817643556),(1264,14021128846212858257453),(1265,1711471770639220844),(1266,136903425425448),(1267,9076798001589942640711),(1268,343046003027157193366203791310776329109636),(1269,170428463489062),(1270,153933305774087),(1271,2695479),(1272,210562987049040),(1273,1860048775423967273),(1274,9002984003701568995476),(1275,10920927384338698674214),(1276,210014908588079),(1277,1914091971422199856),(1278,13134568224770857803817),(1279,4612235510914549776416),(1280,936828446616625201),(1281,1153058409375523029),(1282,1139534415145844822),(1283,10920927384338228887560),(1284,1477224662940590105),(1285,28412966877232324765974536),(1286,343046003027157193366203791310776329109639),(1287,3468379744108309430294),(1288,3468379737511440990233),(1289,936845491127328910),(1290,2951794321361308139528),(1291,3514697),(1292,136904499298328),(1293,7896161282199799537689),(1294,29319919473851127208026134),(1295,1477224662806241285),(1296,186923755413524),(1297,500914421603220150925429335736497897259012),(1298,186923755413586),(1299,262474118076930293647676858374),(1300,344406633953230221529427173158216067825832),(1301,4949482416688577839808586030161940),(1302,1787965337157812228),(1303,10920927384338228887577),(1304,633901471628314465609316687969),(1305,9187541525778134745284),(1306,913633905058179415021413646340),(1307,963862685744357416),(1308,30831298194880434066735108),(1309,140754468331687),(1310,1121530463808970968),(1311,633901471333153050184327233708),(1312,1711436586065436741),(1313,1391626030229389320),(1315,210019539697774),(1316,1477242806694625288),(1317,12101573072442370629657),(1318,1387155418031357977),(1319,9076784491345179041942),(1320,981901280825409620),(1321,4612235516961259929620),(1322,1855551773201834004),(1323,338959789750928673667267516956900908990489),(1324,4169459609949052469280),(1325,446504633733264354895377291546293881569321),(1326,463918593730748438),(1327,2531609),(1328,279807698139001511263187812377),(1329,1080987069898653895),(1330,1153025970024071330),(1331,756695457309204614),(1332,11363577184513824161817),(1333,3481929),(1334,56826646987983072070371289755791048708),(1335,8707709976289488437393),(1336,229253879201812),(1337,92368640614409),(1338,3210102802481169088534),(1339,3579028655863706583048),(1340,73752887684684622807548052),(1341,12581062293378654568473),(1342,136903559659544),(1343,138555176222760),(1344,8818543570815791915158),(1345,9445818464106941358256),(1346,1337586683192967176),(1347,1771072099553707761684),(1348,69823731201487537983512728),(1349,1333091880732508185),(1350,15237506057473788264470),(1351,1477242804882251784),(1352,1720442135448969310),(1353,3137895),(1354,1121523316177813670),(1355,187472101801992),(1356,8523409190731657134287),(1357,9076811514592278274246),(1358,30528992813381748808515604),(1359,132503634845858),(1360,4990076950083823151354203681988776),(1362,1612350795918532649),(1363,140750106263615),(1364,1860043277261791273),(1366,1022612829947960112727198457881),(1367,2535581006945671939854045827956777),(1368,9445818456959042117839),(1369,14020088513050473963580),(1370,1612356293946564646),(1371,13134568224771730079753),(1372,14462706768234515324934),(1374,9445872513900143747260),(1375,1080990368634101844),(1376,1080981565830127687),(1378,563012083076694064),(1379,1477234008655208465),(1380,1873557925038669862),(1382,4169428079251954999304),(1383,549499634591768623),(1384,1121514519011033236),(1385,373821311207809031),(1386,8855121781692070961176),(1387,71939277558301698171330705),(1389,8855391997672062066729),(1391,9261364533069014925476),(1393,792728651904958600),(1394,11438305440071300743187),(1395,170428463259667),(1396,170428396429350),(1397,1531283802394566676),(1398,186923084324884),(1399,1585329197751574560),(1400,25502392427),(1402,208915598377019),(1403,34155733495824480947347476),(1404,69823657410009289765077124),(1406,62128246087688),(1407,33853833920188962826453008),(1409,32039854985043497655459884),(1410,195720251220004),(1411,1544791301735039014),(1412,436900846270709768),(1413,77379738971042150021243079),(1416,1878069770868924493),(1418,841831266974903526344485814276),(1420,25636462686),(1421,11363649245956354228265),(1422,25636356155),(1423,14020088513049668231213),(1426,1333088032240345093),(1427,1026940575633997924),(1428,10920927381589449711621),(1431,972895723387936791),(1434,1720442134375030846),(1435,195720251220053),(1436,210014103388219),(1437,936845489919369358),(1438,596752993325741072578184880263),(1439,8892262985418564313228),(1440,210022761488506),(1441,117107653050384),(1442,2271899778577775274351287710793772),(1444,76473450268042321884119185),(1446,981902380337037398),(1447,208915598770267),(1448,986391683158671500),(1449,13208332681418425835527),(1450,170982246170686),(1451,186923084324932),(1452,16980574414),(1453,74961370777932934717628548),(1454,2951785314162053398536),(1455,1878069770868629549),(1456,74357498236005667501834374),(1457,3800484180132679155720),(1458,10330559516385485201430),(1461,563009333559541792),(1462,549499634189058080),(1463,7674638264415529607308),(1464,8892267488468435869836),(1465,194072191680574),(1470,9076770979996205047879),(1471,421967749342159459622477478531062644752388),(1474,1585320401456799761),(1475,563012083076882512),(1476,9187451443338951557268),(1477,1914091971422060592),(1480,1540298698834763798),(1481,609136020532996765652402487430),(1482,1261055727171215380),(1483,1612350795918622799),(1484,12987471690577268572200),(1485,1540282755445891091),(1487,1121526065091354820),(1489,9076770979996407218326),(1490,32039855016569794759639046),(1491,1540287703718486038),(1492,1121527164602982497),(1494,56826646987983072070380302455355416580),(1495,7969682573058819367045),(1496,1477242804748099601),(1497,226504764604424),(1498,6288156113757567189795192640692274),(1502,4612194980717127827488),(1503,169328817643540),(1505,3800421130838011592726),(1507,13134969048988199067689),(1508,8301967182757513912470),(1509,9335133426783810166805),(1512,616566985794377865346520776836),(1513,140754468831459),(1514,9445746394417134690449),(1516,9076770979996205965462),(1518,1855516035382657044),(1519,391858250913751047),(1521,1873523836016951304),(1522,1603343596529541197),(1524,3800484190578643615766),(1525,508960088904695816),(1527,10330613552982870097937),(1532,1950087779065298964),(1533,9076798002144061571207),(1534,8191327264457945768071),(1535,1121518367436087431),(1536,609139043437913678975786860679),(1537,74357461301979076927676551),(1539,1337631219118637104),(1541,67077121941551),(1544,941321049181356080),(1545,15385147574503101579341),(1546,309519165997544756919495245870),(1547,1860047126156558374),(1548,1720497661390233703),(1549,732948758531360015135107252228),(1550,1720443784515035223),(1551,3911101603526807461913),(1552,1108013067185864867),(1553,1657386790648406055),(1554,1076479072627450006),(1555,61147003104704680988997221355635703874),(1556,262472003526792244406432153644),(1557,193520556761168),(1558,10810300992229699100713),(1559,1153060609002553489),(1560,14295875717),(1561,136349710721158),(1562,8412679160296561352741),(1563,596758434119235748101247860910),(1564,136355548766289),(1566,1657386792662081584),(1567,1008926177124515936),(1568,31133566403653505653219348),(1569,139102046584856),(1570,15238406781248626540566),(1571,11363649242107862130708),(1572,1387164214124421140),(1574,20771398479259925572409333558976823340),(1575,762659319474357767117593583620),(1576,1396163717401845785),(1577,1860038328989302809),(1578,9076870068535266394151),(1579,10920927384338698674184),(1580,9076870068535266394247),(1581,193521630584919),(1582,32039855025580842439712786),(1583,68725987008597),(1584,960734561463297069618152284164),(1585,1396172513494868009),(1588,619044377583625474091058102418),(1589,1031444175731146949),(1590,15054263590886797008958),(1591,15101182099),(1592,4575269945379467411500),(1593,1391638675888308249),(1594,463926290513526825),(1595,3726512548007251353608),(1596,126045163959114853190877234),(1597,170427859460137),(1598,95668787273879),(1600,1603336999258267693),(1601,262472608284849956897687650308),(1602,1472713363241877508),(1603,11363757328498919055401),(1605,1535784102480298022),(1606,1121523316177797284),(1607,936852638154236046),(1608,69219231389185426411004063),(1609,13577312588992682000429),(1610,9076798001593164652694),(1611,88254721089133026606358532),(1612,14647097636781151133702),(1613,1878056575655624724),(1614,6287809440369762416709180925820934),(1615,10920981420936351916049),(1616,10330361342607443001351),(1617,202326246514785),(1618,6937425968303602832920809016836116),(1620,1117016417612955807),(1621,16979877972),(1622,13577312605485356417069),(1623,227056332455986),(1626,1950105371922571289),(1627,486445391383273513),(1629,14610330271413866733609),(1630,999919526551478422),(1631,9003096605238333579460),(1632,11363433067675876753413),(1634,188022327492615),(1635,13429734148748914294845),(1638,1135026966690889852),(1640,981897982156013608),(1642,32040297805993102333558828),(1643,8264952076524132671509),(1644,8855247886883912065045),(1649,13577312601638340788271),(1651,15089819494548301324294),(1652,1720442135448633391),(1653,14094969864054763257903),(1654,309519165997544756919495286842),(1655,3023159),(1656,1783483730783223852),(1660,12101573072439082024965),(1662,4612194981814827728934),(1664,136349105725449),(1665,1116980129031184516),(1666,74357830281905344559308966),(1667,4612194984565687361604),(1668,9445849990953130721439),(1670,30527332525343723378384916),(1671,15827698275141298602004),(1672,11474266673745844420628),(1675,12101573072442370629649),(1676,436896998315434009),(1677,1720442132025958439),(1678,74961592098329422049042582),(1679,7231902889799566033029),(1680,5111771407403501709985383521550468),(1682,1261021641035644935),(1683,62568921720526025079791752),(1684,3210116308882205909012),(1685,4575269945379467411493),(1686,4575269946479180365861),(1688,9445579739237803376799),(1690,1301598570319036460),(1691,1657386792662171725),(1693,71939646596769812619509894),(1698,15238055566997742870553),(1699,68010121088617062100770900),(1702,188022595969046),(1703,7674705811263114584206),(1705,1540292101295038483),(1707,1387164214594281513),(1708,1844845561750659186708),(1709,77380144857966263838302384),(1710,2213847997219260776468),(1711,6287809447624055307756440553619478),(1712,9445818456959042052255),(1713,1261089810957910024),(1714,9187519006128649609381),(1715,9445813959957289730238),(1716,12101573074643205824517),(1717,262470492037476332791513939984),(1718,1301576577401798660),(1719,15089733919008555704326),(1720,604187283280763150677002821838),(1725,62129319977047),(1726,5111704550177276009935982604419208),(1728,1261090910469521416),(1730,229255355867172),(1734,65969227100266819955268136196873854997),(1735,74357719601440902301991080),(1739,954842291477094409),(1742,10920927384338631565337),(1743,77380144848943670346965168),(1745,9335034403677772824780),(1746,71939609662750368669941926),(1747,1035947775090065607),(1748,1720437186572705854),(1749,1589817399853654021),(1750,1121527164602982598),(1752,999917878962077875),(1756,37783470270965980770877486),(1759,9187577559523090243800),(1760,15101182115),(1761,25636487227),(1762,3800484190579449045033),(1763,196819964190727),(1764,186922681139219),(1765,126457864577158),(1766,84122438516868),(1767,734167012603887640),(1768,1335320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c2c584bf04a5 0x1b4c36b89030f02 0x6c29587ee81af 0x1f9c24187f3001a) (w 0x17f415587e105ea 0xa8c15587e100aa 0xf462f87f28037 0x6e155800d0036)) (q (w 0x3143aa8bc715a1 0x180c4d082290f42 0xa8c08f817f0a6a 0x1f8c3f581530fc2) (w 0x1f643f7800d0036 0xb5202ac2a90556 0x1fca0a9c343094e 0x94e15582298906))) (q (q (w 0xe54032860914b5 0x1b0c37e8c430fbe 0x1f64116817f0356 0x94c3f0895d0632) (w 0x3427280550fe6 0xaac3f7801b0552 0x17a42bd8a2880ab 0xa8c62182538a0e)) (q (w 0x1f8c154863b1406 0x1f9c5d485070036 0xbd600682ab00aa 0x15f217fc1dd0771) (w 0xe0c0ee83f7104e 0x170c299804106ea 0xf3400d87e30c06 0x141c26285d70552)))) (q (q (q (w 0x1543f38ba90ac6 0xbd43f9800d0fde 0x17cc54040418556 0x108c21082bf0fa6) (w 0xaa42f482311512 0x2ea428385d70956 0x1543f382f5001a 0x6c3f18041086a)) (q (w 0x27da020c2a30556 0xf7463d8ac715fe 0x17e436986a70dfa 0x1b8c13a86c31aae) (w 0xc640bf82670c06 0x1560d580d30196 0xafe06580d307b9 0x15cc17ac1a11321))) (q (q (w 0xe344b289eb057e 0x1eb43d986db12be 0xbf417286310f6a 0x9242b1857705a6) (w 0x1f9c2eb84c51752 0x1fac3f980550c06 0xaa42c087d70fb2 0x190c50187e1001a)) (q (w 0xa8c08f801b0fc6 0xdd615580410a16 0x1edc13183db09ed 0x1bf46218ac70aea) (w 0x1f9c0bf83190d86 0x1f841ba85d50e9e 0xa8c321811f1406 0x6c3f180410a16))))) (q (q (q (q (w 0xaac15487d9001a 0x6e4958c8c801b 0xc2a020c3191091 0x2921bac73718de) (w 0x8ae115857d046e 0x1ff21c6c0fd1001 0x21a21d1c57518d6 0x122416a43bb8022)) (q (w 0x134e44380ba88af 0x11ec637846b0775 0x163650d88ac89ef 0x341a1ddc0150775) (w 0x19f469045c78a6a 0xd6222fc4c508be 0x83461246098ad6 0x131400d467d8686))) (q (q (w 0x8d427d401b8a0e 0x5ec33944fb89fe 0x1102371c24102f7 0x1582220c6e313ae) (w 0x123e24783311216 0x12ca0bdcb1f02f5 0x1cfc1278b3710ee 0x257c07a83c70e42)) (q (w 0x211c42f89790e3e 0x1b8e18c822d1442 0x18c239bc56b1829 0x1e943d9861719da) (w 0x370c3ebc603045a 0x1f8e38c8933132e 0xa6440082e501a9 0x111a06ac26713d6)))) (q (q (q (w 0x3408b84ab0906 0x1b3e15486ce8ffb 0x57c3fe88ab087e 0x2574006811704f2) (w 0x20fe0688a208ffb 0xed41d98c5501a9 0x13140b58b9e81ab 0x71c129416b8a0e)) (q (w 0x243406a8a9509f2 0x17a40bb8a4d0d8a 0x57c44c8507098a 0x3408b895d04f2) (w 0xaf41d5880081ab 0xffc08a882304ee 0x32341948007000a 0x5ac31180bf01aa))) (q (q (w 0x11e43a78a050972 0x17542f4844708d2 0x45c4ae827902be 0x2fe3fe84c5001a) (w 0x2a540e381870365 0x2d342ac83b30af6 0x11b423f8b9f191a 0x10fc4558ba9081e)) (q (w 0x257413c815f017e 0x2fe3fe800d022e 0xeea06ac95f1321 0x138a08ac471090a) (w 0x4540b5c0bf086a 0x13e41548252830f 0x3408b84391512 0x5ac28384c50bd2)))))) (q (q (q (q (q (w 0x61c4ae8279086a 0xe541a0416b817e 0x17dc379811517d6 0x227403988a50e52) (w 0xf142ae8bd2830f 0x23c27e84ff0156 0x4542428a89094e 0x1ffc3e185fd0367)) (q (w 0x66c0d0818702c2 0x99c11685e909ca 0x45c4ae827902be 0x10e444d816b001a) (w 0x18ec05f84351042 0x2ba429c8c70838f 0x24343c38d5718f6 0x1a9c35286af1316))) (q (q (w 0x212403981c7140e 0x185445283cd0552 0x10e444d800d12ba 0x10d4450816b113a) (w 0x15d402c41c7817e 0x11c417e8a51097e 0x31c417284851902 0x31ec4f582c515d2)) (q (w 0x262c481890d1aae 0x1cc50386a70d4a 0x95a02cc8a10c2a 0x5ac44e80590552) (w 0x45c13c815f0bd2 0x71c2858639001a 0x1664ae80bf086a 0x1640cd802113b9)))) (q (q (q (w 0x2fc21a81c70a16 0x28ec63e843080b3 0x15d420d81c78946 0x11c45938a890042) (w 0x45c2f48805090a 0x2fc21a8439001a 0xaa431c850b02d6 0x1eec0b0885e8043)) (q (w 0x121466883bd14e6 0xddc18c893708e2 0x16406880bf0042 0x86154895d001a) (w 0x94e45d83771099 0x344ae82a90042 0x1640b580bf0872 0x274452f827a8043))) (q (q (w 0x34437142bd80d2 0xfc464d86d28767 0x1a844438a2d0f26 0x196c4b843b5845a) (w 0xed433d8d2487ff 0x34ac35a880b110e 0x99c11682e705d2 0xd7a1dac18301a2)) (q (w 0x3e4031892f13de 0x36a45f287c08837 0x257c48187b503d2 0x308a23cc6d30db6) (w 0x474351835f0dfe 0x11e4573829713d6 0xf3411683b50836 0x99c06883ff0766))))) (q (q (q (q (w 0x213c02083ff030a 0x344133885310ae 0x34424e88a28767 0x71c0d943b5879a) (w 0x207c1dd85cd1512 0xbf44a083c5090a 0x10e408b85e91106 0xb7431d82a902e2)) (q (w 0x2fc23884350042 0x6ce006816b100a 0xbac31384851acd 0xb742fe81b30c1e) (w 0x18ec2ea81610f92 0x5ac1bb88050042 0x6ce006895d00b2 0x221c14282b51209))) (q (q (w 0x19e443b898b121a 0x6cc0938af70cf6 0x233c1da831b0626 0xecc03983771196) (w 0xaa40688267045a 0x10d40b580590042 0x344ae8615017e 0xddc42b402189ca)) (q (w 0x48a0e3c8cf0367 0x213215ac6d90d02 0x22ec1bb841b8552 0x344ae80590042) (w 0x860b580bf0872 0x269a02cc0cd0579 0x61a05fc0f90342 0x57c133822d09ca)))) (q (q (q (w 0x3408b895d04f2 0x2fc26480210fb6 0x5ae006895d13ca 0x243462381190531) (w 0x281c35386a51316 0x1c2a0c3c07304ce 0x35a44518a2d062a 0x24cc535888f1b52)) (q (w 0xa4c62386c50d96 0x99c11680f50232 0x311a15ec187079a 0x160c34544799486) (w 0x23c41c8da50156 0x27742428343094e 0x21240c3819b02e2 0x5843ff87c30552))) (q (q (w 0x57c44c84ab02d6 0x3408b895d04f2 0x5ae24180210fb6 0x11b6236847f0775) (w 0x200a0b5c16b0ee5 0x120c0b5447f863a 0x128e31d809482d7 0x840b58483113a)) (q (w 0x128e01084a282d7 0x257413c815f0d9d 0x5ac200800d022e 0x2d92271c4a302bf) (w 0x221c27cc299121e 0x99c11686b51182 0x19cc4d78a4c89ff 0x1c2a29cc24102f2))))))) (q (q (q (q (q (q (w 0xa4c443888f1b52 0x1aac34081c116ca 0x1b1436586cd1266 0x1576039822d149a) (w 0x13fc44388771639 0x24cc3408c7b16ca 0x8b436286cd121a 0x1e040dc85928af7)) (q (w 0x182c17387b11396 0x21dc166854b163a 0x2d9444386e50ed6 0xddc1e68267045a) (w 0xc6c189855d0a72 0x2df410141b9876a 0xda452583eb07de 0x19fc4af893314d6))) (q (q (w 0x8b40dc867b0cf2 0xc6c189855d0a72 0x3d45b241b9876a 0x2414366857b0d02) (w 0xc6c18985390372 0xecc1bb88cb076a 0x25742f484e50552 0x100401087db0c2a)) (q (w 0x138c251800d02d6 0x233c15481b28373 0x1f6c006895d0372 0x6ce251816b0042) (w 0x3cc0dcc71b0ca1 0x127c5ea83eb0852 0xeec101ca990686 0x252a1b4c46901a2)))) (q (q (q (w 0x57c12983691286 0x2574154863b012a 0x5ac01087db001a 0x2ed455640218366) (w 0x14dc48286c5121a 0x14dc425415f84ce 0x19c23c416b9092 0x15ac5814067819a)) (q (w 0x176421a8a3c8367 0x2f640a9811286d3 0x17a400380051862 0xfdc21a800d022e) (w 0x1cd418e8810800f 0x1764010828b01be 0x54e00383f7086a 0x209c2be82a905fd))) (q (q (w 0x13142838ba906d2 0x10d41fb800702a6 0x54e010895d04f2 0x27a41d883f90035) (w 0x175c010895d04f2 0xaa41b4c507098a 0x2ea428384c5104e 0x19f41b443b3812a)) (q (w 0xecc1fe830d035e 0x131401088410bd2 0x6be04a8ba90a0e 0x292c3e8833f0e09) (w 0x23b46b882370d16 0x28f41d882fb065e 0x17a442d867d16c2 0x175c00680210956))))) (q (q (q (q (w 0x2545d48507098a 0x3440d782a9000a 0x257400680211152 0x234c1bb8a7e835f) (w 0x22a400681af046f 0x22a20d7c95d0042 0x25740068021046e 0x204c0ac423782a6)) (q (w 0x107c21184210be6 0xbee26282311512 0x3408b85e90552 0x175c010895d04f2) (w 0x12ac2c088110a0e 0x2ea40a981af0042 0xe0c38341af846e 0x204417e89410aa2))) (q (q (w 0x15dc15482d30492 0x9e40d788ed0c86 0x840a9884112ba 0x2ea428384c50bae) (w 0x35c41154153846e 0x12341748c4c835f 0x15cc4b586310c2e 0x207c115c5630c06)) (q (w 0x8b41154237845a 0x2c0c443892e8457 0x16cc2a083ef0e16 0x8b430185730c2e) (w 0x1e944af873f0db6 0x60c133827b132e 0x28843918665149a 0x120400a424981a2)))) (q (q (q (w 0x1cc23c40b7816e 0xec21b4c7f7067f 0x254276867d05fe 0x17a426285071752) (w 0x28f4010895d04f2 0xbfe2ec84350552 0x197418e83691009 0xfdc5d1883701e6)) (q (w 0xd244e94369818a 0x99c2f4828b06d2 0xaa41fb800d12ba 0x176421a8a3d02e2) (w 0xcfa0b8c00705fe 0x6841ee82bd018e 0x2ef217fc187057b 0x21243c182ff02fe))) (q (q (w 0x99c2f482ad1142 0x340b8815312ba 0x17e40f642ff8032 0x1ed433281bf043e) (w 0xb944a0863103e2 0xebc0fc86030ac6 0x28f432185b90302 0x228445287ff0a16)) (q (w 0x17a4039837702fe 0x25740108267045a 0x6fe00c8009001a 0xebc30189331681) (w 0x6042dc871903f2 0x142c51e86431442 0x21243fb885701a2 0x257400685e9037e)))))) (q (q (q (q (q (w 0x54c17f80090042 0xb1c15c41bf82e2 0x24344828c87080a 0x19ec33c898b12be) (w 0x87e068826716ca 0x10ac24482e91395 0x99c2f485a907d6 0x9d435a42b992ba)) (q (w 0x14c416383dd0572 0x344ae82670b52 0x3d407c8887056e 0x213c068821f01e6) (w 0x640df889d1196 0x25740a9822d09ca 0x23da0dfc00d02e2 0x122402d87c902c2))) (q (q (w 0x20b40798af9100a 0x16e4ae800d01a2 0x87c33d831b14e1 0x213c068805b16ca) (w 0x54c4ae889d1196 0x122448d405b801a 0xf343ff88390c06 0x25741bb88210a6a)) (q (w 0xe4410842b7801a 0x544a082f3071e 0x1ffc0878a4f03f2 0xebc33e83cb0e66) (w 0x190c2dc85bb0302 0xadc452850b147a 0x342f483771042 0x257413c81990042)))) (q (q (q (w 0x54c0b881bf00b6 0x60c163822a8333 0x16e45268905075e 0x1994499873f0f4a) (w 0x265c2858a3d0c86 0x215c391871912be 0x214c06882ad0816 0x16c0cc88490082)) (q (w 0x844ae85e9037e 0xaa4006817102a6 0x208402a882c80b7 0xf4a02ac833102a) (w 0x26120cccbef11ea 0x31ec2b981bf88a2 0x24343a4840511fa 0x19e4341895f122e))) (q (q (w 0x8ae1e6822d0cf6 0x1c7c5d28a6b0fbd 0x15cc2578991091a 0x1b6c4c642b7879a) (w 0x3d407c82b70e92 0x213c039822b16ca 0x8b40e384091196 0xb1c16480d104ce)) (q (w 0x221c19f422b8a62 0xb1c63d86b51b1a 0x1e0c0b980d70882 0x229429a817f079a) (w 0x8ac450889d1092 0x344ae8267045a 0x210c163861a81af 0x1e9c59a863102f6))))) (q (q (q (q (w 0x67414989330d56 0x61c36286cb0cca 0x99c19f8d0d188e 0x223c099417b8c06) (w 0x1b144ab86b11266 0x99c16385f905ce 0x278442141338c06 0xb9463d8b350c62)) (q (w 0x243449987210f4e 0x1b14365866505fa 0x180c63b8d570476 0x281c2798c7a8457) (w 0x8ac16483dd0d6a 0x4ce0bf86850266 0x28b40d08187017d 0x5ec06380cd0266))) (q (q (w 0x227442480bf80e6 0x8da099c22d1142 0x24cc39f87a5097e 0x1c644af89970492) (w 0x3441bb8a2110a6 0x3429882c70592 0x29ec205417b92ba 0x8ae068831b02fa)) (q (w 0x272c4af84931321 0x230463d82e90da6 0x87c07a80f909fe 0x5ec465884f0456) (w 0x34429882c9058e 0x160402a81810266 0xaa42fd85fd01ae 0x99c11684e50c06)))) (q (q (q (w 0x5c44ae81530042 0x136a02ac05b001a 0x175c4ae82790706 0x183202dc507098a) (w 0x15dc2a882d31282 0xd0c0d740d78c86 0x17a406b82310e1e 0x141c26285d70042)) (q (w 0x3042c540d780b6 0x30600688a515b6 0x15dc2a882d31a61 0x3043218aa10267) (w 0x14cc06b87c3079e 0x257413c85e900b6 0x158c28385d70956 0x1ffc41081b71752))) (q (q (w 0x1e9a060c05502e2 0x28ac30b817717f2 0x99c02d86030a66 0x2ea428384c50bae) (w 0x5ee4ae800d01a2 0x5c40a981b70182 0xaa40bd40c180aa 0x279402a817102a6)) (q (w 0x2c9a02ac0c102e2 0x250c4d184290752 0x30607988050942 0x54e5ea83eb0371) (w 0x250c40241719532 0xddc0608171164e 0x11ac006895d01a2 0x24da060c4390c8a)))))))) (q (q (q (q (q (q (q (w 0x33420b8c84f1286 0x11ac06081710406 0x10e4006895d01a2 0x257400682530c8a) (w 0x34451540c18552 0x13142eb895d001a 0x8ec05441718a0e 0x1aac64f86730f8e)) (q (w 0x82453382850d96 0xd0c6b8817102ee 0x8c446186030692 0x9e408b85e90c86) (w 0x1004010861104ce 0x175c006895d01a2 0x5c64268507098a 0x25c17680d71b1d))) (q (q (w 0x141c26285e902b2 0x219451c8714812f 0xbec2ca813281af 0x3408b85e900b6) (w 0x175c010895d04f2 0x25a099c0950a0e 0x36b462c83430842 0x35c1f588130266)) (q (w 0x3d407c88030c06 0x19943408b6501e6 0x8b42f484e50d9a 0x84308826704f2) (w 0x13142eb84c90802 0x25442688290a0e 0x257400682a902e2 0x2d4440140978182)))) (q (q (q (w 0x145b08343187e 0x323400d85f513d2 0x24140bb82c50066 0x9e42f48097149a) (w 0x257400684010042 0x30428384c50bae 0x191404a40978552 0x30404b80958872)) (q (w 0x209c05b874c812f 0xfdc00382a90796 0x254414889b086a 0x25c2f484c50a0e) (w 0x37c23f874c812b 0x10d41fb80070516 0x25404b889b0bb2 0x12f456d8c10800f))) (q (q (w 0x14d427b849f17aa 0x21243228dbf114a 0x1ffa05bc4390552 0x16ec54c8a511286) (w 0x11ac23b889d016e 0x25400386450872 0x1540108611012e 0x156154884a800f)) (q (w 0x1c00684770b1a 0x8423d845e812b 0x141c2eb8477000e 0x25e2f480950552) (w 0x16c4d9854f1419 0xaa404b805b88ba 0x2542eb84c50a0e 0x9e42f4864508ee))))) (q (q (q (q (w 0x256003802112ba 0x2a5204bc0071001 0xa64172819b00a6 0x25dc33c890d125e) (w 0x99c2f4884b1366 0x141c262800d12ba 0x1c04a88ab1752 0x5742de8a4680a7)) (q (w 0x158c3b083b7116a 0x1cc01088b90c06 0x14c079800d1096 0xaa44d980510512) (w 0x22ac5d48507012e 0x17a42628007012a 0x111c23783a280a7 0x14c2be80b78262))) (q (q (w 0x26cc00681170362 0x22ac5d485070552 0x17a42628007012a 0x14c05b84fa80a7) (w 0x17a404b82a91366 0x141c262800d022e 0x1c04a88ab1752 0x26cc08b80b680a7)) (q (w 0x2ea4283800d0552 0x131400380951156 0x2ac1e240978bd2 0x8d41188c010772) (w 0x26cc002808b012e 0x58440087c50552 0x257413c800d0bd2 0x13142eb88250042)))) (q (q (q (w 0x2544558ba90a0e 0x212a029c053000e 0x190c0c082a9017e 0x8b427285810a16) (w 0x209401088b912ba 0x3404a88ab1162 0x25e0038053115a 0x22b44ae818700a9)) (q (w 0x156003800d00a6 0xaa442582bd0f05 0x5cc458826700aa 0x22b401088b90a6a) (w 0x257404b88b500a6 0x1c00680951156 0x22b461a8bbc80ab 0x246413f8bbc816f))) (q (q (w 0x186449c8bbe817f 0x15b44bf8ce88183 0x221c6ac40d785d2 0xb2416386b5144e) (w 0x99c11680bf0182 0x14d430180d702e6 0x11433340bf879a 0x18c0928a150cf2)) (q (w 0x6dc05f80c181f2 0x99c2728055016e 0x22c401088b912ba 0x25445583cd001a) (w 0x14c4568097116a 0x86435b4007800e 0x6b4470858b0b26 0x1b5c4c589170f02)))))) (q (q (q (q (q (w 0x19ea029c5350da6 0xb2416388c11b0a 0x1e0c4d380f7024a 0x3f4116807302fe) (w 0x214a02ac26700b2 0xd4c2f840958552 0x1a7c3c986d300a6 0x48403185f70cae)) (q (w 0x16429a822d024a 0x18141ce409784ce 0x6b455983150b52 0x19e44c589170be2) (w 0x2de29a822d0cf6 0x2dc09080c7012d 0x289a04bc05501fa 0x19e448682990436))) (q (q (w 0x406389130242 0xf0c472400184ce 0x331406082a517ca 0x86c5a786a30672) (w 0x24344838c510532 0x19ec33c8903122e 0x16429a80fd045a 0x2ada05bc05504ce)) (q (w 0x1e4c36980531206 0x9fc2fb86570d3e 0x2dc092812100c6 0x25c16482c70002) (w 0x139402c8055012a 0x1c07e8267045a 0x14e29a895d001a 0x17a402ac64512a9)))) (q (q (q (w 0x77409740978a0e 0x9e401080050772 0x104c28389b312ba 0x2de2f484c5000e) (w 0x143c6a2849112b1 0x23fa05fc007001a 0x66c14c86d912ca 0x213c4248ba9016e)) (q (w 0x99c1e68d19017e 0x14c2c080fd12ba 0x248205fc00d000e 0x141c04b884901a2) (w 0x17a4427884d098a 0x1c07e895d04ce 0x14c05f82a9001a 0xfd409a80b4817f))) (q (q (w 0x194c0be81670f22 0x1ad435b8d8d0d12 0xa640ce8907045a 0x2d613380fd121a) (w 0x22fc1f680971141 0x99c4658ca3195e 0x2bd2060c00712ba 0x37e05a80d7858e)) (q (w 0x245c3c08c870182 0x19ec33c867f1316 0x14c05f8073024a 0x3400380fd04ce) (w 0x37a029c95d0b02 0x19e44c58917190e 0x314205fc2670cf6 0x186a060c90d05ce))))) (q (q (q (q (w 0xb1c30380c10f36 0x28b419c837a8183 0x1bec0e18cbb0dde 0x8b405a88c10d4a) (w 0x31cc64340df80e6 0x37a07bc24102f2 0x2e540668b65018e 0x3f407b80bf0182)) (q (w 0xf342e140bf84ce 0x3440bb86528183 0x25c22f88a10036 0x175c28380c1117e) (w 0x148c29485251196 0x342f481b7017e 0x160400384130042 0x1244195401b92ba))) (q (q (w 0x141c05fc3cd1a8a 0x213a060c00d000e 0x6c06080df8552 0x37e00d80de8183) (w 0xb2416382e919a9 0x343c0af8d290b66 0x99c27280d107da 0x2132098c60301fa)) (q (w 0x4c41548849012e 0x34003895d0bd2 0x30406f8507098a 0x1ce200dc01b012a) (w 0x154424409587da 0x6c00385e9012a 0x28dc52b40958552 0xaa404a884d079a)))) (q (q (q (w 0x14d40038413001a 0x14ac00340958036 0x343c3ac40978036 0x10442484d101a2) (w 0x17a404b884d00aa 0x2574006800701fa 0x25425f801b0a6a 0x171c42440958552)) (q (w 0x143c00d84770082 0x14ac4264097812a 0x1c04a850f012e 0x1e8c57840958036) (w 0x31c4608b050e42 0x3dc033833f058e 0x2540bf8783030e 0x3f4133822d0036))) (q (q (w 0x14c4ae800d000e 0x1b5c53584a88037 0x1cc05b819b0532 0x3f44ae8267036e) (w 0x104c082800d0b02 0x6c3088ba9000e 0x8400d8a7f0042 0x32ec159892880a7)) (q (w 0x1d4462b8d57082e 0x14fa04ac6a50d8a 0x241c499848b163a 0x61c0d08a2d012a) (w 0x8b42488a1d146a 0x123c03383cd11ce 0x216c19f80c700e6 0x234c00380fd0552))))))) (q (q (q (q (q (q (w 0x8400d861100a6 0x6e006895d04ce 0x13f423785751999 0x66c536832f06f2) (w 0x241c629848b06e2 0x41447380fd045a 0x3332029c4910826 0x25042408081167e)) (q (w 0x28c4169860d08de 0x19e43a987d104c6 0x251c066881100a6 0x142c32182a910b6) (w 0x2104473810511da 0x104c010895d0c22 0x6c006800701fa 0x2a8462b87c880a7))) (q (q (w 0x183417e81f90476 0xb4a04ac1b704f2 0x257404a8181063e 0x17a461080730042) (w 0x2560038413001a 0x1ad46c689d90f21 0x25e06680fd045a 0x237c28586430129)) (q (w 0x1d4c00d8b95012e 0x3400380fd12ba 0x19e435286c5190e 0x256029895d04ce) (w 0x141c467806701f5 0x139404a8d450a16 0x6c07e8267045a 0xba417382e50922)))) (q (q (q (w 0x14c4ae8007029a 0x143c42b4095801a 0x215a05bc01b0a16 0x27643c940c18552) (w 0x3f403480630f22 0x158c1ca8d3a81bf 0x3074445819b01ef 0xe419c87b31422)) (q (w 0x1ad43c88a2d0e5a 0x104c11684e5074a 0x53417482e701fa 0x1244301879b06fa) (w 0x3340638d450e7a 0xb240fe86188263 0x4c406f81228267 0x19e424880fd09ca))) (q (q (w 0x4cc0ed869f0d6a 0x180c6a2879b0d8a 0x53417382e904ce 0x2dc154885301bf) (w 0x1c006895d012a 0x329204ac0530036 0x16cc3418727132e 0x3441f687150e22)) (q (w 0x142c32089551142 0x17a429388df117e 0x257400d80fd04ce 0x323205bc00d000e) (w 0x83c04584f51aca 0x2a405385750bea 0x9841f185a30b4a 0x8400688491b2e))))) (q (q (q (q (w 0x19044aa80070826 0x289a098c05d0bd2 0x241417382e90592 0x1b643668c510532) (w 0x48c03181311a1e 0x3f413384e5172a 0x2dc006800712ba 0x4d60298603012a)) (q (w 0x3406880730261 0x111417e413192ba 0x31dc362823b121a 0x8b444e81811aae) (w 0x175c262805a82bf 0x104c010895d04f2 0x17a43208955000e 0x57c1ee818680b7))) (q (q (w 0xaa4424805b113a 0x31c0668131024a 0x844ae813501a2 0x25405b800d01fa) (w 0x104c61080530c06 0x17a43208955000e 0x99c64380b480b7 0x331424b8442816b)) (q (w 0x3441f681e911f6 0x314417380b513ca 0x262c4af890d120e 0x255402d867b0cf2) (w 0x3f44ae84e50c82 0x180c04a80b7001a 0x16e00385e900a6 0x340038c1f0835)))) (q (q (q (w 0x14c30180b712ba 0x56c04882d28263 0x10344a0881305fa 0x131455085d30aa2) (w 0x355c0bb88bb191a 0x8413382790502 0x176451e8c2112ba 0x1c20985e90c86)) (q (w 0x24604a82a9109a 0xbb461f85751b1d 0x8ec26282fd0902 0x11bc0c381bd1176) (w 0x1cc162827f07ba 0x4d606680c7109a 0x8345b0805102a9 0xcbc4098941152a))) (q (q (w 0x131420e840d0aa2 0x22ec2448c8d0ba6 0xa046ab809102ee 0x1cb40918125026a) (w 0x1b644c586ab0d02 0x8413c86d30dae 0x190c20985e91842 0x4c444d85d9147a)) (q (w 0x3f4154884d00e6 0x180c05b805b04ce 0x344ae800700a6 0x34145324051812a) (w 0xb0a048c4c51542 0x19c17e80c707ba 0x24445d8181067e 0x314414c82e50336)))))) (q (q (q (q (q (w 0xaa4426807300a2 0x4c444d85d90c86 0x2574133827900b6 0x2dc00680fd0042) (w 0x30840298603012a 0x8600384130bd2 0x17a460f80551149 0x2dc003800d12ba)) (q (w 0x6c46180530c06 0x25400d80210182 0x71c23b88a48043 0x142c28785071186) (w 0x6c006895d0042 0x25543ff4021812a 0x14601085e90c82 0x14460f82a90fed))) (q (q (w 0x3400384ab016e 0x84029860312ba 0x4cc04b894680a3 0xba43cd86c501be) (w 0x5346a2880905ce 0x200c30182670922 0x6c003800d12ba 0x2034028802100a6)) (q (w 0x2032003c0210036 0x6c01080070a16 0xff4087842a800f 0x6e2f58a9a801b) (w 0x19da010c2510d15 0x50a028c7bb14e6 0x257c4cd89651b8e 0x162c3be877b0f0a)))) (q (q (q (w 0x214c42b8565079a 0x1954630405390a2 0x69c020831b0d9a 0xb2453a86c71a1e) (w 0xfb40dd80d1058e 0x214c424870102d6 0x212c19b80fd04ce 0x89430586b480ab)) (q (w 0x221c36d899b12a6 0x61439187190e3e 0x1044c981e90306 0x99c42988450982) (w 0x7a202dc84901a2 0x257c4cd8a6b0a2a 0x130433d86790cfe 0xccc1e387c080cf))) (q (q (w 0x2882048c35b06be 0x3e404886fd12be 0x214c033812300b6 0x13041338a9d030a) (w 0x16e42480d10082 0x802033c0d114e1 0x120c42d4091902a 0x18345a48940812b)) (q (w 0x29cc3fb817704c6 0x99c02d80d107fe 0x214440a82a3023e 0x1f644248041000e) (w 0x25432182ab05ba 0x3342020c85b109a 0x16741c283ad08e2 0x14442a681c90b4a))))) (q (q (q (q (w 0x205442d8041109e 0x58453b40418c86 0x18343dd8a73079e 0x1b243fb82c502d2) (w 0x25a4151811f01a2 0x21343218007102a 0x152202dc5110082 0x4cc30681a9058a)) (q (w 0x47c3dd82671422 0x199448b82a30bb6 0x1cbc39381690d06 0x1f641b887f701fa) (w 0x95c1558491066e 0x2114427851100b6 0x190c0038851102a 0x16e020884d0c06))) (q (q (w 0x28fc12b85630a59 0x25630a800710a2 0x8e4535808d00a1 0xdc42b1819b0e56) (w 0xcdc29680fd17d2 0xf3c0b089da80a3 0x30c438640978f76 0x5542538111021e)) (q (w 0x204c04b808d02b6 0x17bc028884b07ee 0xbc416d82d3012a 0x190c40a82c50122) (w 0x131c42886030c2a 0x1004003805b0992 0x47c3fb82670bb2 0x10442689690546)))) (q (q (q (w 0x43c13b891e80a3 0x53442585eb07ee 0x176430a82e505d6 0x4cc0df40918fee) (w 0x262c48b87110e92 0x19ec34183150666 0x176c5ae82b1142a 0x29cc54f83cf02c2)) (q (w 0x24430682fd0f76 0x2054429884501e6 0x132426384c10c86 0x2144605826700b6) (w 0xa8c08f8603000e 0x144020884d12d2 0x27c3358b848123 0xf3c0b080890912))) (q (q (w 0x1eec539815502b2 0x2a7c13182f30272 0x31a2044c8150476 0x205c252882b0c26) (w 0x212c2f583f7086a 0xbf417282eb029a 0x1fdc02880910112 0x185432189690546)) (q (w 0x13242638041109a 0x1462ec800700b6 0x25a41518249023d 0x16c26080511092) (w 0x2144429884d0082 0x29cc1af4041800e 0x1fdc4d183bf07c6 0x213c18c80670dfa))))))))) (q (q (q (q (q (q (q (q (w 0x100402a8439044e 0x104321800710a2 0x146151811f12d2 0x119c2398d6119a1) (w 0x144424843f0fee 0x152020c0410c86 0x25a4151811f08ee 0x14600388510826)) (q (w 0x10e40038b0b05a9 0x3344079815280ab 0x34400d8429084e 0x17ac322843912d2) (w 0x372a02dc2a3023e 0x212402d8da703be 0x268c250894300aa 0x14442585eb0872))) (q (q (w 0x1463fb8645000e 0x264202ac9f11279 0x854165833b01a2 0x30f41e9824503b2) (w 0x1d743c089650c36 0x1ec43d9895f122e 0x180c2b287ad0f5e 0x1542498b870a7a)) (q (w 0x2c0c491405b879a 0x1e6436086e700b6 0x14ec02a8493091a 0x21243ec8b870a7a) (w 0xf344258435087a 0x214442988451af6 0x215c028884d000e 0x1b9c166405b8082)))) (q (q (q (w 0x27ea033c6310566 0x102c638871f13f2 0x34403386df0626 0x14a033c6310566) (w 0x214c422806703fe 0x2134548848d0faa 0x1c428856500a2 0x19e068804110ae)) (q (w 0x8ec61e8cb50f0d 0x14442682dd05fa 0x19c02088570c76 0x159431882e510b6) (w 0x10442b800710a2 0x212402d895d00cf 0x212c21e87d9086a 0x2144028884d1af6))) (q (q (w 0x2260208857000e 0x13ac0fd8c2318e1 0x266c3c082850506 0x1c8c38c871f0cca) (w 0xa8c08f80d1080a 0x16ac2d385a90c16 0x16c2b288530112 0x1f6421a8849079a)) (q (w 0x21346bd884b087a 0x215c003885100a2 0x47415b40898082 0x18d45738dc701a2) (w 0xa8c17e811f05ca 0x12dc2b9848d05ba 0x259461e823b095e 0x1ecc36d875d0f02))))) (q (q (q (q (w 0x2243da87af0f62 0x10d421e88490fb2 0x214c6bd83cd1096 0x213400388510aca) (w 0x18ec020885700a2 0x313a02dc05b10b6 0x163a044c6570d3a 0x185c1f787a3112e)) (q (w 0x257c576409194a6 0x24f402a87ad112e 0x914048853b0f32 0xe9435b81db0d7e) (w 0x21142b286031816 0x344003885110a6 0x215c29882c70592 0x246028884d0082))) (q (q (w 0x257204ac2d70e49 0x14442681610122 0x2594577409192d2 0x124c24689850fae) (w 0x15943018b6d1816 0x47c29882c9058e 0x211404889690546 0x2134003885110a6)) (q (w 0x246020885700a2 0x25e0ad80ab1675 0x15205bcc8f05f9 0x2dc0558489079a) (w 0x214440a87bb011e 0x21340208857000e 0x11bc2408cd100a2 0x1f6205bc0911092)))) (q (q (q (w 0x14442681610556 0x28da05bc0b70183 0xefc02a848908b2 0x213442b800710a2) (w 0x23c66840df8c2a 0x476240846f1426 0x2dc17589411106 0x3043dd87f701be)) (q (w 0x21240208051102a 0xfa45cc40b78122 0x3043dd811d077e 0x2594240846f19a2) (w 0x250417b89230f66 0x1c428881505ca 0x215c028884d0c2a 0x2dc04888490082))) (q (q (w 0x21446bd884a816f 0x25a06fc857000e 0x23c06f83e9094e 0x11bc0608cd10f76) (w 0x213402088150902 0x244424861500a2 0x29ca04bc7f7016e 0x1f640748a591402)) (q (w 0x42c08783cd138a 0x2fec3fb832f03c6 0x205c16a85eb07ee 0x33442448a3707d2) (w 0x1854240846f16da 0x1c4288565109a 0x24442480970c06 0x10442b805100b6)))))) (q (q (q (q (q (w 0x10400385188123 0x175402d85eb0bfe 0x25e048885b0c76 0x257c3ae8dc71321) (w 0x180403387ad0f5e 0x14c16e85330c4e 0x212406885d510a6 0x1c42885650906)) (q (w 0x104028884d10ae 0x1f6431d82a3023e 0xe54048885b0556 0x12bc2468c2680a7) (w 0xf343a0877f0ae6 0x16b45cb899080cf 0x25bc3ae84051b8e 0x214c422837900ce))) (q (q (w 0x120c42480d10992 0x215c00388510aca 0x104028884d012e 0xaac3ec82a3023e) (w 0x3342033c09110b6 0x2252029c06700a6 0x14c1b783fb094a 0x16c00385eb0fee)) (q (w 0x1c6bd885080a7 0x144426804110ae 0x1fea020c0531096 0x334091405184c6) (w 0x2c0c47c405380d2 0x2840268dca80b7 0x1360f180811426 0x47a033c0ef023d)))) (q (q (q (w 0x16dc56f409184e6 0x2de150811e812f 0xd7a060c3df1a8d 0x47a06fca410792) (w 0xb4408f40e985be 0x476146811e81df 0x47a075c0eb023d 0x179c08f40dd81ba)) (q (w 0x4d62f2811e8263 0x47a0a1c271023d 0x64c08f4153831e 0x5ae13c82ae82bf) (w 0x47a0b8c2790329 0x133408f417385c2 0x606280811e82f7 0x335a070c0e1023d))) (q (q (w 0x9e466c418384f2 0x63e3fc811e830b 0x260a0c9c27917a1 0xb6408f419584f2) (w 0x6a62ad811e834f 0x47a0c6c18d023d 0x1c44f4095812a 0x54404c411f914e)) (q (w 0x6b607c8ca08133 0x1adc1ae83350cad 0xd2c3038db90b12 0x5e414341af8c36) (w 0x2d146ce89848363 0x6fe482895c8373 0x71e23784810775 0x99c14c8c7b03d9))))) (q (q (q (q (w 0x7a62d684ea83bb 0xaa4425897d12b9 0x7f657481dc83db 0x1d8c0f4c1e90809) (w 0x7f436986d712be 0x30d432c88b50aca 0x29340fd81ed02ee 0x120c44c81bf01a2)) (q (w 0x68c4ae88791162 0x1c45782a91096 0x120c44c41ed85ba 0x8064ae80d103fb) (w 0xc44241840b1131 0x806369895f0402 0x7f64ae8a4d03f9 0x80e36586ab0c99))) (q (q (w 0xaa442581fd83fa 0x3272104c007115e 0x3e4104820d85ce 0x8044f5829901ea) (w 0x257413388791162 0x22bc154884b0346 0x262c0f64201800e 0x7f20f6c2010da6)) (q (w 0xb9c07a80f9193a 0x22c40f689eb0532 0x68c4ae826710f2 0x1c45782a91096) (w 0xaa4101884a83db 0x3e41068007115e 0x24344f5829901ea 0x99c43c88b10d8a)))) (q (q (q (w 0xaa442581a312ba 0x33c20fec007115e 0x212c64388b1042e 0x7b445c81fd0552) (w 0x1d92100c95d04ce 0x154427589410b4e 0x168c2d285630a66 0x190c0d18825077e)) (q (w 0x1c45782a91096 0x22d428881ed1172 0x1b5c3b186d3122e 0xb14303861e8407) (w 0x250410c82fd0d6a 0x137425f855109d6 0xd7c188837f09be 0x245c53587630406))) (q (q (w 0x80463186d30dae 0x5dc0be88870ed6 0x68c43c88251162 0x1c4578643190e) (w 0xe34154884b00e6 0x99c0f688b903fa 0x14442eb84c912ba 0x2652100c23b116a)) (q (w 0x1a94066890d1336 0x8042fc864d050a 0x7f464388791162 0x25740f688b904ce) (w 0x1c45782a91096 0xf3c04f420181ea 0x2dfc45587c5043a 0x33408c89550c1a))))))) (q (q (q (q (q (q (w 0xa041428899058a 0x21e445885f9149a 0x22e413381fd190e 0x3d445a864303da) (w 0x27ac17286ad0cd2 0x1cc0e186a5121a 0x22bc154884b0346 0x27ac106895d000e)) (q (w 0x8040e186a5121a 0x25740d188791162 0x212c0398007115e 0x144407c80f50552) (w 0x3345bf409f916a 0x31ec10682e7050a 0x3d40d1826713d6 0x14cc4f1420181f2))) (q (q (w 0x5dc11d84db05fa 0x245c355864d0386 0x180c10086d30dae 0x144404f85c102d2) (w 0x21e441288b10bae 0x22d43218c870346 0x212c0398007115e 0x22e40fe838d0552)) (q (w 0x27e4ae826703da 0x28bc2fc87890d49 0x321c0d188ad186a 0xbf2104c84b04ce) (w 0x200410982d302d2 0x255445585db15fe 0x190c64388251162 0x70c11d88b50a22)))) (q (q (q (w 0x226403986d70d56 0xa6436c868116ca 0x82404f81a304ce 0x22bc0f688b903fa) (w 0xaa4425895d000e 0x187c13f8122841f 0x170426d86030a66 0x245c45a85110bae)) (q (w 0x1aac32681770da6 0x1b6434080730dae 0x27c0d182670532 0x7b445c81fd0412) (w 0x212c4ae8007115e 0xcec50442138552 0x200435f82030c9e 0x48c2ed80c7048e))) (q (q (w 0x255410788ab03b2 0x5f411d88990426 0x1a0432681c316ca 0x1b5c36c86ab14d6) (w 0x824288809f0532 0x21e445a864300e6 0x321c00388af0346 0x7b445c826703fa)) (q (w 0x27e4ae82a91096 0x70c13f823f035d 0x245c3558a6b0c9a 0x21e445886d30dae) (w 0x22bc1338c870346 0x31c0668073000e 0x2a2c2b48c06835f 0xa620ecccbb0d6a))))) (q (q (q (q (w 0x6bc0914203856a 0x99c14c86d90d02 0x1cc00388af0346 0x27c0f688b903fa) (w 0x826154884b12ba 0xb1c0be888703b1 0x321c0d18bbf050a 0x802107c3cd04ce)) (q (w 0x11dc455820f035e 0x1c45788791162 0x27c154884b190e 0x7b445c81fd0412) (w 0x7620d7c95d04ce 0x32ec543816507a2 0x68c443820f0d22 0xb1c0688267190e))) (q (q (w 0x99c27c8a4d02fa 0x6bc44c81bf0346 0x1c45788791162 0x22e40fe82a91096) (w 0x27e04f895d03da 0x7720d7c0cd1981 0x5f40bc89eb05ce 0x2434355864d037f)) (q (w 0x22ba0ecc6c50d96 0x47208fc11f007a 0x1cf2077c14301de 0x18fc20e41dd93e6) (w 0x7b6499890712da 0xe242e5836b0239 0xb7431e8abd0cb2 0xf40dd41fd826a)))) (q (q (q (w 0x8060bf86c28377 0x7843e786e115c5 0x257c51088d083c3 0x262c4af89b68413) (w 0x27e04f8a7c841f 0x1d8c55a4213916e 0x68c63186d70736 0x85e11f8ce2842b)) (q (w 0x18646b80611add 0x24cc483849112e5 0x8760a9811c8437 0xa020c04110b1) (w 0x77c1a6400381a2 0x6e2f584390036 0x77e18983c706a9 0x6a10fc2650239))) (q (q (w 0x116a00dc00706de 0x3212115c5f50712 0x13c41f8803f01a6 0x126c0ef840b0fbe) (w 0x264201fc3cd0626 0x257c00f42319932 0x3064232401f8d06 0x25211ac5650b52)) (q (w 0x25c31342378c1e 0x25044c3855902a6 0x72417e82dd0f7a 0x2e9c45b409785ba) (w 0xaa426a80408473 0x9260df8a4c848f 0xddc128c2a90081 0x2419487bc84a7)))))) (q (q (q (q (q (w 0x9c6241870884af 0xca2139c29f0081 0x25e0fe809702be 0x27aa0fec3370c55) (w 0xba448689331a36 0x9e662f81ba84ef 0x192a140c02713e9 0x1932144c0f501f2)) (q (w 0x228a146c073150a 0x25fc318429f9382 0xa8e378866c8543 0x18aa152c3190a85) (w 0xabe2b2893d1526 0x2b2158c17f0549 0x20ec11087511336 0xace0f28730815b))) (q (q (w 0x30fa15ac0eb0239 0x84215bc4a7094a 0x14d45c342b984b2 0x14ec5c342bd879a) (w 0xb2e5aa892e8587 0x2d8a166c51312c5 0x99c0f38c410236 0x79e39880b102fe)) (q (w 0x1c11381eb0659 0x7ae184865d1126 0x135441880071125 0xb4639d83090082) (w 0x224a0f5c47d03d5 0xb4216bc65d0a22 0xaa444941eb83d6 0xc246e881eb05a3)))) (q (q (q (w 0x175c4a4832883d7 0x197428b842485b3 0xb7c0f3804085bf 0x1d1c0f5874d0622) (w 0x1cec41e832d000e 0x79e1848dcf0612 0x1d1a0f5cdcf0611 0x7ac0f3800709aa)) (q (w 0xc2441e82511126 0x79c16c830883cf 0x1354212873a83d7 0x197428882a90082) (w 0xc240038dd10e8e 0x197428881eb03ce 0x31411541e783ce 0x7ae3ce840b058a))) (q (q (w 0x1cd20f3c1e71125 0x6ac05842a99956 0xb44020416f82de 0x37343a5816f05a3) (w 0x1ef439882a90376 0x1cd423e874d03ce 0xaa6241873482df 0x1d2a0c9c2cd0325)) (q (w 0x64c39882ab04a6 0x79c187865d0eea 0x1cd41b982a90e66 0x64e0b7836d06ce) (w 0x5ba04cc04f0131 0x129c5fe416f8026 0xade25082b684a7 0x142166cdc106e9))))) (q (q (q (q (w 0xb8c5a4405187c2 0x86004802085b3 0x6ea16fc52310a9 0x15c456740af815e) (w 0xb8e18189b485c3 0x1cda175c5231689 0x5f40b342f78ada 0xbee3ee867482cf)) (q (w 0x10217fc5170081 0x974020425584aa 0x97e12f804084bb 0x102181c5130081) (w 0x143402043098a12 0x9861308040863f 0x102125c24b0081 0x74c020407980f2))) (q (q (w 0x62e0c5804083a7 0x1020e5c1cb0081 0x73c02041d183a2 0x1060ea8040839f) (w 0x5c20cbc1b7032d 0x6dc28f4171836e 0xca60db851c83ab 0x1ea195c1b70a31)) (q (w 0x6dc03e407b836e 0x5ae0db816a80fb 0x204bc257012d 0x2c6402d400181ea) (w 0x6de2c0830480b7 0x9ca12bc193016d 0xaa4399803d0162 0x64c12b874b0e6a)))) (q (q (q (w 0xf423e874c807b 0x25c089403d8e6a 0x2af422685bf085a 0x18f416e80b708fa) (w 0xdcc6d1830d0616 0x5bc1b382a906da 0x79c2a684d90a22 0x64c39a8987061e)) (q (w 0x257201ec03d0cba 0x137c10582d102e2 0xc3c44985d71466 0x5c204bc2d703ce) (w 0x175c51984df0416 0x5be6e688808227 0x25e0b780970e61 0x20fa089c5110225))) (q (q (w 0x25c128416f92be 0xbfc21240979126 0x5c632e80970e66 0x5fc0d181870519) (w 0x3140b881130e62 0x19740038ad10e8e 0x37343a5830f03ce 0x224c04bc0970e66)) (q (w 0x37341b8874a82e3 0x61e0038747066e 0xb1412881130565 0x23e400b82e50c1a) (w 0x1cb439e87b3170a 0xf42488187120e 0x37343a5830f03ce 0x1c3a3865d0c86)))))))) (q (q (q (q (w 0x1d3444981710e76 0xddc398401788ee 0x1ccc44982510226 0xc3c0f3865d002e) (w 0x224c4ae8dcd0e96 0xcdc02986a2802f 0x74142403d808a 0x47200ec0cd0246)) (q (w 0x372432b40538262 0x2340ad41138e3a 0x1c15587e88263 0x120c3dc88ee82b7) (w 0x315c35382a5114e 0x5c60bf80710486 0x54008800b002d 0x153c19184dc8017))) (q (q (w 0x1f3c6808a8e8023 0x61e1258b6e802b 0x11e05480470149 0x2e8a013c02700f9) (w 0xcbc15741939726 0x2ffc0888489085a 0x27d20f3c3f70bd6 0x8d44a9420b864e)) (q (w 0x115a11ac99b1266 0x120415b424b865e 0xcbc29042579006 0xace25381488553) (w 0x7040ff807115fd 0x79463a8cb70442 0x572110c1a302fe 0x356a15bc42903c6)))) (q (q (w 0xa8c63142d1876e 0x64e1fb81928547 0x5a140c02b0501 0x57409b81390d72) (w 0xaac46242d782b2 0xc161d48d9e85ff 0xc0c2a882550b49 0xc2e26a88dc84ab)) (q (w 0x2a0fec1fd0fd1 0x2ac4005430d88e6 0xc3e219894308ce 0x10cc55884670619) (w 0x11ac23d800a861b 0x3239562 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2150187975286471219978800287916051),(1,11437368682001281228821),(3,2040039),(5,14631420108),(6,9076798002144061153427),(8,8892375604549931081892),(10,12102181084233474818073),(11,9798992004),(13,136904298946775),(14,93097618525725993520513029),(15,8783315832413607818321183954378772),(16,8892267494514810273925),(19,684629066171596841),(22,846767449990922373),(25,73753035317191154599231637),(30,381130707746119746003516050035947564351506),(31,462838519652468346161255846163085055770677),(32,8560081975006121230376),(33,68007944116079295816859781),(35,936845489248239751),(38,1035937327514755217),(40,132504909652104),(41,7859159749997756579892),(42,4612194981816639930448),(43,8191250689517163757703),(44,3726481021159518445573),(45,945823972414286739894553821228),(47,1477242804882251783),(48,1012719580152844824450391343129),(51,14295408692),(60,79723788017704),(61,648593671881523241),(62,684622468900487209),(68,51177306289149382183912284203566284804),(72,12013690932),(74,137451504132148),(75,9187446902900583858229),(76,113262516691087),(79,16711860310),(85,8191151594932198842510),(86,463926292661051433),(87,6308946005),(88,8412152194057900466201),(89,193520556793888),(90,8377397775155182643885397751701529),(91,1253428),(92,1085494519158989007),(93,93695662009124756369096708),(94,3579028655863706599444),(95,8560329643844071776281),(96,8302016734450324480084),(97,105016045355167),(106,15385061985768746156038),(107,208915598368821),(108,25389877416324768745963524),(109,1548340),(110,10000425012),(111,114860054490519156277485576),(112,1026939476591665204),(115,73752444949314401802985605),(116,12684992564),(117,10000310324),(118,131955690741894),(119,1098981124422664244),(120,136905304703000),(123,70126220897272134661693519),(125,1022572326136232493918474911748),(129,116561924366473),(130,138552828133500),(131,4259943248836475756883808318666123194986348588),(132,309521885637903525114577887254),(134,76171477301769266567545008),(137,122416283404793580322078724),(138,16980508878),(142,9002857882567748780084),(143,1139537163924963430),(151,74357793388417197140197542),(152,8191210148874180313233),(153,114859316620756203868667949),(154,16443547700),(161,12550823988),(162,4132534598801453031449),(164,8191286718314182787217),(166,563003285574238233),(169,125905692565556),(173,16710942744),(175,125905155432500),(179,6287809446716622969688733140688914),(180,633898146455071686178555314335),(181,136349642825769),(182,9003056068993060020293),(183,1878056575655387161),(184,74957570235184559425921041),(185,16980090932),(186,138555177050236),(189,118208171499572),(192,77380587363610564528054324),(193,8264825944947502260245),(194,8855121764102300934165),(195,7674633752018869649448),(196,10773348927599370608644),(197,125905692565544),(198,596759038729724023150615363636),(199,8707894651364685422644),(201,74357424381469331945603206),(202,1139537709519003701),(203,1026915284114505769),(204,4169401032363879858193),(211,1080994216388567092),(212,8449626711987856973876),(213,454910295165706260),(214,1261030437329993735),(215,11363433067675876794373),(216,11363464594522804396052),(217,279808000481105357465560014892),(218,126455515504774),(219,7464738912279247261020251908022289),(220,27039029280733547775747421557626470067417999810585),(221,8322211925),(223,767554863326364489163036991513),(227,16107872462),(228,1139543212245262498),(229,11208302632),(230,563001636306796566),(231,11074084904),(232,128104178720808),(233,15637487656),(234,1117024664621449257),(236,765078984612911343460172480537),(237,1769972931565568044),(238,1589832797781737513),(239,1477234009796354118),(240,1116987824874258448),(241,15436669071),(242,463926290983329833),(243,41376602901658493364223234684073336873),(244,108211405136932023195451412),(245,8458606680120052357311026363539524),(246,15238055566997541543958),(247,102266259734690),(252,77380292445404361280209055),(254,108207347042390839868596248),(256,1878056575655387177),(257,1844845557902167146504),(258,140753394712749),(259,846779544954372236),(260,1878137399356858388),(261,73752924578173869939130501),(262,6287809440369946884149918021337094),(263,1878047777884643348),(265,1753174),(266,495452588020768809),(267,13577312601638340780073),(269,1860047125753815062),(270,73752924452052736723288116),(271,9002857874870092857395),(272,277330609134629143886459945001),(274,15681344921750932439087),(275,1121528813736173783),(276,117108189921304),(277,9298167936027599536276),(278,67),(279,1387177408666705940),(280,983027153798351774229889196038),(281,1297059234885861385),(282,8377244298097395200828419550756914),(283,139100771573812),(284,12618689956779578343446),(291,136896110583833),(292,6288309580235888089219904729038873),(293,1121514519010205767),(294,1139547611097506004),(295,1787965337627672585),(296,2039848),(297,972895730904850567),(298,9445818459157528158248),(299,1008928926507638880),(301,8892267506061561553041),(302,11879456808),(303,16174686248),(304,132503030603816),(309,15385134050510213914643),(312,16980574422),(313,426024),(314,4612235486722341052457),(315,227057338851375),(316,6510272597),(317,11363649242107861958661),(320,9002984003701568512133),(324,1751936540608749572),(325,73752887684684622807072900),(326,3800213946562246811668),(328,3579091735398031032340),(334,1950092726867640342),(335,1896059428151828505),(336,4501514521223411400766),(337,3800470670434718097449),(338,3726679198785180303377),(339,1253416),(340,1400728892902006822),(342,609131789255329249003517517909),(343,4612194981816438407209),(344,3726679198785985650705),(345,7933032301282249064593),(346,9002857882567748657204),(347,69521425955105634350522518),(348,8892393596405767504012),(349,6530877072654057218190),(350,563012082741321825),(351,309517049491786097645614063637),(352,76171403532808471092543643),(353,563012082741149773),(357,549490835746889750),(358,123708884181126),(359,8892262976071775912072),(360,9445818463006825767088),(361,12685000866),(362,1121518367436087494),(363,67102393526068135846920324),(364,9335137965575863828625),(367,33853944789819433645621292),(368,67077122334767),(369,252565763055637102942576877574),(373,277331515718263861816842534956),(375,1153054008509866045),(378,102762605759835958306725908),(379,37783101327077308130410554),(380,3136185203104231399446),(381,3172948079714691497988),(383,15033639008),(385,132506789388328),(386,9445818463005751959728),(387,224307217989731),(388,128108608659496),(389,9298194909239468957721),(390,1153054010859249877),(391,9445818456958974992543),(398,8523368657784919023751),(399,132506789404712),(400,11953940565911115702276),(401,1153054010859258071),(402,1031444175261311109),(404,1117024664621465641),(405,1080992019110461481),(414,16644563116),(416,12027736550504854511622),(418,74357129229057803783684231),(422,126457663250566),(427,999903583431549078),(428,4058720597062372016160),(433,15053020595190753755202),(437,116561924366485),(438,932334193106534532),(443,454910295165706265),(445,99143871148965503038455812),(446,114860939934234693262360653),(447,13429734148748914237484),(448,1932106369327538188),(457,1720443783642538031),(460,180326282944580),(461,549499634591449126),(464,227056735150159),(466,1842030525603495980),(467,62129319952471),(469,932349587141902486),(477,131956026753228),(478,8892371093253319286929),(490,2271892347914856037619194541916176),(494,309517048606306346713332465668),(516,68727060865109),(532,999917878962077846),(535,3121521),(545,69288483996734505005535121699787677702),(548,77380403125888046736244888),(553,12101573072442370629639),(554,382851053672497160),(560,16980549732),(561,9150274191577006022788),(566,139104328786126),(570,3726634162788906508308),(588,56494339993990114379708428226505752596),(589,186922681647181),(590,180875367579668),(609,222108194734179),(613,3984951630218375110697),(615,999919526551478414),(617,8052884167513039563330267912544260),(618,56630687637529),(619,37783101304554911611396137),(622,1062977070777794724),(628,115465919339359775612452942),(632,99143944944950097314693188),(633,2548009),(635,16107970766),(638,1071984270166769830),(639,17613995092583510229474120496486432772),(653,1117020816129425449),(663,5679337159514763458467752835285017),(664,562996686692458521),(671,8032745361071041046989189721571369),(675,13429734148748914294828),(687,1135039063399170220),(688,1477234009930588168),(691,279808000370424893023302664236),(697,23623114831),(700,841831266384576189692098322438),(703,131407076245678),(717,4990007617582793082260203461935129),(727,463918595072925721),(737,4612235519711716933712),(749,1261061223655587857),(751,1013428126947205273),(752,14056914439506230026321),(762,14228693133),(763,14499438108649850052614),(764,1387177408666705956),(772,34155733495845924578508832),(774,1153054008510218385),(776,138555176222816),(782,1711436586065731685),(784,1878069767647412269),(788,945885326543316805194851999752),(793,9076843046387409870887),(795,16644841678),(806,1333122117302255641),(807,1769950938648330244),(810,1751958533056086060),(811,1823994134176776196),(814,131951194325124),(815,1950085029682249753),(816,463922444504473622),(817,14020088513050473570349),(818,3547445),(823,188022797295635),(824,9335174030110769184956),(825,1333091880732491801),(832,3514649),(833,3547417),(835,1085481871016599694),(837,936845489248256133),(842,3318049),(843,3350817),(845,3252517),(848,3252519),(852,13023910245339240800273),(853,3481897),(855,3547433),(857,14352044320389790793794),(858,1783483730447679532),(859,1819512527466643500),(861,14499618272979467206722),(862,7464206541842064321420503518871568),(868,562996686692458516),(872,161084896190480),(874,3137847),(877,3547447),(878,14794766178158820032578),(879,14942340130748496445506),(880,136351925542928),(884,1117015317564457119),(885,34155733378734739530481671),(886,3187015),(887,3252549),(890,218259904036963),(891,74357461270451130555687062),(892,1400681613432176678),(897,1481744757457207334),(899,9003096605238333579428),(900,139104865665236),(901,14610298737421724516418),(903,138554573168781),(904,1878068121400131634),(905,1896082519909613618),(907,10330559500991047294984),(909,154487088627732),(918,3514711),(930,140749300031549),(934,1008886589873487968),(937,10330613552982870114321),(938,3449189),(939,508966136084504593),(941,7969961827575153287321),(952,8560320698775009263749),(954,136354073264332),(960,3481969),(965,1535789599904047121),(966,1540401502701821959),(967,194070111043606),(968,14648255077280829849604),(970,210015110283311),(971,999903583431549070),(972,14942340134597927993410),(975,12101519022650443505689),(980,3137877),(981,136354073321678),(991,126451421151299),(992,32039670540121858879045636),(998,131951059804241),(1002,1720442134777831503),(1006,548888),(1009,12581242470353125195854),(1014,1477290084553531417),(1018,193520556679200),(1035,1121518367436087446),(1036,61147003104704680988952183158996320300),(1037,1396172512890789910),(1038,1117010915759415428),(1047,307042076661112988414421516332),(1050,188023401308247),(1052,69823657410009289765150852),(1057,33854018585804027250196524),(1059,3136252754899148914708),(1070,436896997912608790),(1071,3136252754899148898312),(1072,609136020532996765649315479700),(1073,7895661374394757095449),(1074,3136315816840482070533),(1075,463898251557543943),(1077,8855365009064680710278),(1078,972861642219069573),(1079,567659611894114294978831787170373013356594),(1080,68725584355413),(1081,4169428084752130580505),(1083,14610298741271156064322),(1085,262472305868936625203332784144),(1087,2150190453584585897409895756611588),(1090,1085480221950484616),(1091,1787965337627713540),(1092,12101491998303833104409),(1095,210013231210558),(1097,136349240836228),(1105,1477224662806372377),(1113,193521630584926),(1120,262463237744544753136515039236),(1126,304565289519188591122839879724),(1140,226506979418199),(1144,1540287703718486098),(1145,1950085029682266120),(1146,2892057),(1147,3579091711206761898004),(1148,210015110283326),(1150,14021056788619625930829),(1151,193521630584864),(1152,210013029818430),(1154,1387155418501259289),(1155,3383639),(1156,3210102802482376941576),(1158,3383607),(1160,154485544861718),(1161,2287634973514098982932),(1162,3136225744846726570006),(1163,3416445),(1165,4612235516962065334352),(1166,4612235516962065334304),(1169,1720443784716410942),(1170,1396172514904227881),(1171,16980574292),(1174,10330559509787341668357),(1176,186922815889428),(1177,3383679),(1178,3137917),(1181,1860034479557951510),(1183,141303955292256),(1184,105014904504479),(1186,4612194985664729186352),(1187,32040113279980280173764628),(1190,3137889),(1191,1724931989905735712),(1192,633901471333126026386197807215),(1193,1860053722890649650),(1197,2941271),(1198,2039860),(1199,3416405),(1200,3579091735399373602836),(1202,3514721),(1203,49183707736378315734712009431451901968),(1205,210015110414430),(1206,1860038328989302806),(1207,3449173),(1210,932341889620869256),(1211,1261030437799796758),(1212,3579051200253008281620),(1213,210015110414398),(1216,549501283858890793),(1218,262470492037476332793191841836),(1220,9076770979992178516051),(1221,3416373),(1223,2287612460464636895254),(1224,12544263398417475207174),(1227,3514709),(1228,138555176222744),(1229,3383655),(1230,1657386792661942317),(1231,477416199211614252),(1232,208915598811237),(1233,9445746394417134698655),(1234,9076798003793396162710),(1236,169882936098876),(1237,4612235490570833002516),(1238,1661854653530554376),(1240,10920675176161825038344),(1245,9335137973273452036258),(1247,140750105337905),(1248,3449161),(1249,2892105),(1251,12101501008251732697113),(1252,210560637878310),(1253,549490835746865190),(1254,1396163716596441095),(1255,1612349146651205673),(1256,10330415389651463372805),(1258,13577366650331427348521),(1261,4612235510913610252320),(1263,169328817643556),(1267,9076798001589942640711),(1269,170428463489062),(1270,153933305774087),(1278,13134568224770857803817),(1279,4612235510914549776416),(1281,1153058409375523029),(1284,1477224662940590105),(1285,28412966877232324765974536),(1287,3468379744108309430294),(1288,3468379737511440990233),(1289,936845491127328910),(1291,3514697),(1292,136904499298328),(1295,1477224662806241285),(1296,186923755413524),(1297,500914421603220150925429335736497897259012),(1298,186923755413586),(1299,262474118076930293647676858374),(1302,1787965337157812228),(1303,10920927384338228887577),(1305,9187541525778134745284),(1316,1477242806694625288),(1317,12101573072442370629657),(1318,1387155418031357977),(1319,9076784491345179041942),(1321,4612235516961259929620),(1322,1855551773201834004),(1324,4169459609949052469280),(1326,463918593730748438),(1328,279807698139001511263187812377),(1329,1080987069898653895),(1330,1153025970024071330),(1332,11363577184513824161817),(1333,3481929),(1334,56826646987983072070371289755791048708),(1335,8707709976289488437393),(1339,3579028655863706583048),(1340,73752887684684622807548052),(1345,9445818464106941358256),(1349,1333091880732508185),(1350,15237506057473788264470),(1355,187472101801992),(1359,132503634845858),(1362,1612350795918532649),(1363,140750106263615),(1364,1860043277261791273),(1367,2535581006945671939854045827956777),(1372,14462706768234515324934),(1374,9445872513900143747260),(1375,1080990368634101844),(1376,1080981565830127687),(1378,563012083076694064),(1379,1477234008655208465),(1380,1873557925038669862),(1382,4169428079251954999304),(1384,1121514519011033236),(1385,373821311207809031),(1386,8855121781692070961176),(1387,71939277558301698171330705),(1389,8855391997672062066729),(1394,11438305440071300743187),(1395,170428463259667),(1397,1531283802394566676),(1400,25502392427),(1404,69823657410009289765077124),(1406,62128246087688),(1407,33853833920188962826453008),(1409,32039854985043497655459884),(1411,1544791301735039014),(1412,436900846270709768),(1416,1878069770868924493),(1418,841831266974903526344485814276),(1421,11363649245956354228265),(1422,25636356155),(1426,1333088032240345093),(1428,10920927381589449711621),(1431,972895723387936791),(1434,1720442134375030846),(1436,210014103388219),(1438,596752993325741072578184880263),(1439,8892262985418564313228),(1441,117107653050384),(1448,986391683158671500),(1449,13208332681418425835527),(1451,186923084324932),(1452,16980574414),(1453,74961370777932934717628548),(1454,2951785314162053398536),(1455,1878069770868629549),(1458,10330559516385485201430),(1461,563009333559541792),(1462,549499634189058080),(1464,8892267488468435869836),(1465,194072191680574),(1471,421967749342159459622477478531062644752388),(1474,1585320401456799761),(1475,563012083076882512),(1476,9187451443338951557268),(1477,1914091971422060592),(1480,1540298698834763798),(1485,1540282755445891091),(1489,9076770979996407218326),(1490,32039855016569794759639046),(1494,56826646987983072070380302455355416580),(1495,7969682573058819367045),(1496,1477242804748099601),(1497,226504764604424),(1503,169328817643540),(1505,3800421130838011592726),(1508,8301967182757513912470),(1509,9335133426783810166805),(1513,140754468831459),(1516,9076770979996205965462),(1518,1855516035382657044),(1519,391858250913751047),(1521,1873523836016951304),(1533,9076798002144061571207),(1535,1121518367436087431),(1537,74357461301979076927676551),(1541,67077121941551),(1545,15385147574503101579341),(1546,309519165997544756919495245870),(1547,1860047126156558374),(1549,732948758531360015135107252228),(1551,3911101603526807461913),(1555,61147003104704680988997221355635703874),(1556,262472003526792244406432153644),(1557,193520556761168),(1558,10810300992229699100713),(1559,1153060609002553489),(1561,136349710721158),(1563,596758434119235748101247860910),(1564,136355548766289),(1566,1657386792662081584),(1570,15238406781248626540566),(1572,1387164214124421140),(1575,762659319474357767117593583620),(1576,1396163717401845785),(1579,10920927384338698674184),(1581,193521630584919),(1582,32039855025580842439712786),(1584,960734561463297069618152284164),(1585,1396172513494868009),(1590,15054263590886797008958),(1592,4575269945379467411500),(1594,463926290513526825),(1596,126045163959114853190877234),(1597,170427859460137),(1601,262472608284849956897687650308),(1603,11363757328498919055401),(1605,1535784102480298022),(1608,69219231389185426411004063),(1609,13577312588992682000429),(1610,9076798001593164652694),(1611,88254721089133026606358532),(1612,14647097636781151133702),(1614,6287809440369762416709180925820934),(1620,1117016417612955807),(1622,13577312605485356417069),(1627,486445391383273513),(1629,14610330271413866733609),(1630,999919526551478422),(1631,9003096605238333579460),(1635,13429734148748914294845),(1651,15089819494548301324294),(1652,1720442135448633391),(1653,14094969864054763257903),(1655,3023159),(1660,12101573072439082024965),(1662,4612194981814827728934),(1664,136349105725449),(1665,1116980129031184516),(1668,9445849990953130721439),(1670,30527332525343723378384916),(1671,15827698275141298602004),(1672,11474266673745844420628),(1675,12101573072442370629649),(1676,436896998315434009),(1678,74961592098329422049042582),(1679,7231902889799566033029),(1683,62568921720526025079791752),(1686,4575269946479180365861),(1690,1301598570319036460),(1691,1657386792662171725),(1702,188022595969046),(1703,7674705811263114584206),(1705,1540292101295038483),(1710,2213847997219260776468),(1711,6287809447624055307756440553619478),(1713,1261089810957910024),(1717,262470492037476332791513939984),(1718,1301576577401798660),(1719,15089733919008555704326),(1725,62129319977047),(1726,5111704550177276009935982604419208),(1728,1261090910469521416),(1742,10920927384338631565337),(1747,1035947775090065607),(1749,1589817399853654021),(1752,999917878962077875),(1761,25636487227),(1762,3800484190579449045033),(1765,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687361 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7aa193c1f51925 0x2a0f5c95f0622 0xe1c1f2432d811e 0x20405489750422) (w 0xbfe17f87e4866b 0x114a02fc33900bd 0x159c40c433f8676 0x2a2c07a83dc8697)) (q (w 0x221c65d435396ca 0xd4e1168b6506a6 0xd9e32e844d17f5 0x3a609a80e90439) (w 0x5cc0a9855914dd 0x46c34c8c1a82e7 0x13da10ecb250512 0x46c17d4369811e))) (q (q (w 0x1945d2403b8076 0xbee1338c868237 0x35f21b7c2df0c2d 0x53c0a343718102) (w 0xd160888344829f 0x4c004800f002d 0x78c02b834c8013 0x4e2f1820a801f)) (q (w 0x15e442832d014d 0x2a053c63d185d 0x984442805707b6 0x73c16c89408417) (w 0x97423880a70416 0x17d426e40a78012 0x82e2a8818b0572 0x12bc01f848d1ad5)))) (q (q (q (w 0xf342728573096e 0xd5408d835c807f 0x1940d281c08237 0x8f4466886e80cb) (w 0x7040e1817904fa 0xd44346804502c6 0x100c20286b3174a 0xcbc21883eb0936)) (q (w 0x15cc4af84b70236 0xf3c24684890402 0x42c15981148237 0x2c09c83aa847b) (w 0xb7423884851376 0x2c6c16f42618012 0x8fc61e427d990e 0x34b414242d98ada))) (q (q (w 0x124c304432d8506 0xd2e4ce834a869b 0x203a10cc2191085 0x16444343518216) (w 0xdce2538c9086ab 0xdd61ec83df0015 0x1c1bb80ad0fd1 0x7660d181d88707)) (q (w 0x5be093816f0cf5 0x76410a82e90659 0x372c051438584ce 0x159415040a383c6) (w 0xe1e37c881a8543 0xe3646c8145119d 0x1d2417486650659 0xd6613384b506b2))))) (q (q (q (q (w 0x1e041128dc30695 0x1b2c486899b1266 0x6c2112c5650d8a 0x1bc35e41b18592) (w 0xe4618284308697 0xc821cec2ed05f9 0x6cc47c4025804a 0x245c499866312d6)) (q (w 0x6ce301873f0e7a 0x357448982c91605 0x24340998d5e8747 0x19ec33c898b122e) (w 0xe8c063824f024a 0x99c3018059110e 0xf044a787d480b3 0x16602c870a8747))) (q (q (w 0x300a1d4c8870249 0x33414243af8bda 0xf9a012c321004a 0x84400883ad0102) (w 0x15440c582550b3a 0x46181825f05b6 0x95602e80511a01 0x16216dc69b189d)) (q (w 0xc6c50f405982ca 0x10ec32383228643 0x1fc03c89748647 0x23c0ae881d075b) (w 0x2c5463043b184ba 0x3e4144866512be 0x1d2439f8dab0926 0x34425b8359017a)))) (q (q (q (w 0x298c2268b5a8513 0x25040f08a1300f2 0x1f3c12e808f0762 0xf34253828902c2) (w 0x22444718565101e 0x120c453861511d6 0x2d6446d87f1118a 0x7a1acc009090a)) (q (w 0x1d2439f856b0626 0x34447f828912f2 0x24cc1968900803f 0x1d2439e82770cca) (w 0x99c4b084af0b52 0x1f3c12e83ac8513 0x7c41c8b5902c2 0xf341448489089a))) (q (q (w 0x23ac44888e3101e 0x229c06888c50c2a 0x241ac87f10906 0x248c49a80d6803f) (w 0x12342498b03130a 0xb0c5c380550a7a 0x302c44888e31872 0xd6646d860311d6)) (q (w 0x1ad412789d10751 0xb2434182770002 0x276c3a4873d058e 0x630183cd11fe) (w 0x250440e807903c1 0xd0c04783b10862 0x1f3c24081c70dd2 0xea600483f70bda)))))) (q (q (q (q (q (w 0x238c1d481610001 0x1fc440788eb1122 0x238c00043a989ca 0x72c19a40019122) (w 0xc24262818b025e 0x2504475840911a2 0x1f3c12e82fd073a 0x14c4162800102c2)) (q (w 0x13942f683a9114e 0x23bc324880f06b2 0x1fc446288eb003e 0x113421440018012) (w 0x244c2a980f3060a 0x1f3c172894102c2 0x29c17e877501a2 0x120c23886e9114e))) (q (q (w 0xb7412f88c50fe2 0x2400084850c7a 0x26a45df401f901e 0x99c1aa8912814f) (w 0x72e237800a825f 0x20459f825d8902 0x234409781610f9e 0x97c46288910022)) (q (w 0x221c6d587f48023 0x1ad414889150f32 0x29c16382c90d6e 0x2640f042918c06) (w 0x1ba45ad842900f2 0x26600487cf1282 0x26402881d31505 0x1340408b3f0afe)))) (q (q (q (w 0x113414881610f9e 0xb944a08011114e 0x97c44882fd073a 0x302c16486b5058a) (w 0x180c05382c711b6 0x23bc3f888c50002 0x4600488e3003e 0x1f3c68083cf14ed)) (q (w 0x1ba41d881ca866b 0x62c20784dc86ab 0x234421483030aa2 0x244c097804d01e6) (w 0x1ba41aa82e51282 0x97c44883350902 0x2cfc0e5412f8012 0x12041aa89410102))) (q (q (w 0x4bc0c5c1610f9e 0x211a097c00904be 0x3cc00c82f9192e 0xec4007842916b6) (w 0xdfc48e41cb8dd2 0x9543cc885f02de 0xcd417281cb06f2 0x1adc2c088910522)) (q (w 0x229c32a87690d36 0x302c16486b5025e 0x180c05382c711b6 0x1664020416f91c6) (w 0x51c0da80a90062 0x44403f8079011a 0x10a45ad84cf0276 0x1ba41d8800f0016))))) (q (q (q (q (w 0xe3c61b400f84be 0x20c1f081d3030e 0x97c007836500a2 0x30dc0e88210801f) (w 0x26402883e10aaa 0x25040268081167e 0x5843e7800f05da 0x44097844d02de)) (q (w 0xb2435a82c504be 0x29c16388db1816 0x1fc446280010c06 0x24471801f11de) (w 0x2a41df80bc801f 0x269403f807901e6 0x17b4374800b1072 0x9dc1b740118012))) (q (q (w 0x19ec33c8319122e 0xde412a812710be 0x1604453844d0022 0x29c16482c704be) (w 0x23bc19a83bd0c06 0x43f888c5003e 0xcd41de825d001e 0x3c46280010fe2)) (q (w 0x137410486d28023 0xbf40cd85970532 0xdac01881510082 0x51c07980a10152) (w 0x4ec4d2807f00f2 0x97c374800b1072 0x974453831f0bda 0x2882018c009077a)))) (q (q (q (w 0x158c468862f0f52 0x73c1c7859f09ba 0x1e441c84890712 0x113401883e100a2) (w 0x1f3c1de825d114e 0x99c12f801102c2 0x231430180a7058a 0xc7c3f8801f11de)) (q (w 0x3e0048001001e 0x4616382c90d69 0x27fc4ed83c710ed 0x302c4338a2d0022) (w 0x42018c60304ce 0x9dc2ed8041910e 0x12dc3a4873d0d06 0x13630183cf13b6))) (q (q (w 0x1343e783bd04b9 0x2244471803111b6 0x33406388a70316 0x23143f8800f01a2) (w 0x7c477800104be 0x60b5880f0012 0x2d945258b2f095d 0xf3433d86fd0e7e)) (q (w 0x185c3fa81b8801f 0x1aac3a481b1045e 0x19fc341898b122e 0x49c24684930cf6) (w 0x7e301807311ee 0x35c026caff0385 0x1b4c36b89170d56 0x9d40d1881b1816))))))) (q (q (q (q (q (q (w 0xbaa03cc60304ce 0x102c30b83ef0626 0x2664af8917080a 0xa409c82b903dd) (w 0x2dc4013807d028e 0xf84041854f008e 0x9e004826300a2 0xf3c516804506b9)) (q (w 0x28bc5af8aff0d6a 0x29ac2fc8d9d18ae 0x19ec33f898b0d56 0x109a014c17f00e6) (w 0x16fc2e4830505a2 0x15340e48abd16b2 0x305a022c00905ba 0x11dc00040478b5a))) (q (q (w 0x4418d82da80a3 0x262c4af82770816 0x344053867b0cf2 0x127419040a18c06) (w 0x3d404480a98636 0x1f3c68083d10246 0x229c06889ed1122 0x102c18d8112817b)) (q (w 0x1b3413b89970d6e 0x313a088c0d10d8a 0x34400e81210da2 0x9dc69a411384ce) (w 0x102c093871902ca 0x3d4044831b00d2 0x3444f681110226 0x1a404d80bc80d3)))) (q (q (q (w 0x2844f681110956 0x29c16382c90812 0x11f4477860301a2 0x1fc447188910002) (w 0x3543694069914e 0x14403488ea8113 0x10141f884fe80d3 0x262c4af8277035e)) (q (w 0x99c068867b0cf2 0x327427983528143 0x3d40888a4d035e 0x99c0508b6513da) (w 0x34436482c9058e 0x224447180a18c06 0x14445387f111d6 0x146000847d11de))) (q (q (w 0x1a205ec2c5041d 0x240f7405180a2 0x356004894080d3 0x602088c00905a5) (w 0x241b641138012 0x4be0048a9e8243 0x353a09dc00915f1 0x2441c41518012)) (q (w 0x60600482ba82df 0x5a20c3c0090391 0x2405541698012 0x62e00481f88157) (w 0xb5a061c0090185 0x2453241b18012 0x9ec51680108013 0x199413b8ae713da))))) (q (q (q (q (w 0x1c8c38c86db0d06 0x1b2413383190816 0xcf20dac60301a2 0x6d446883030416) (w 0x1b24162889111c6 0xbf417288a701a2 0x229c06886c9058a 0x191c23e88ef061a)) (q (w 0x1fc4028825f0002 0x26b461e400182d6 0x11b2028c5650346 0x12ba0b5c3f717b2) (w 0x33bc16c41b583ba 0xd4400041b998f6 0x265c575858a8393 0x1234366877d044a))) (q (q (w 0x15941448283041e 0xa9c00041cb84ce 0x1c41218050839f 0x8f4088810c83a3) (w 0x7443e786e1011a 0x12240ae81590272 0xf3410a81b505ca 0x23140e480010aca)) (q (w 0x203c46d81cf11d6 0x1f544a68572821b 0x16fc2e483908393 0x153455e86e90eea) (w 0xb742428471030e 0x19411841878c7a 0x1aac30d827f0022 0x1b5c4af89170132)))) (q (q (q (w 0x11c37d40658da6 0x1e641898ac708aa 0x11e1e780710c5a 0x11c584837f1235) (w 0x11e3018071079e 0x349c0e9c6e91a39 0x11c3e78263110a 0xb9c35b86550ed2)) (q (w 0x302c0328c6305ca 0x23bc30182750392 0x99c05688d1030e 0x238c448812b0346) (w 0x42c21b88a70b02 0x203c0e788db0002 0x369c0a8814883bb 0x1d6c129807b03c6))) (q (q (w 0x16d43ba86e901ce 0x4b4430846f0902 0x3941fb880f0216 0x2dac1bc854680f7) (w 0x58c15b84890dd2 0x19543478769008e 0xb9417381db0d6e 0x302c0e4806518c6)) (q (w 0x61c477860304ea 0x45c47188910216 0x2b446881a30b02 0x236c133807b114e) (w 0x203c00081dd039e 0xada03dc8c5021a 0xb94407810b0942 0xc8c4758565042a)))))) (q (q (q (q (q (w 0x73c000807b0876 0xbd44f5407b91b6 0x1cfc36d895f0006 0xf341a684b70e92) (w 0x1bb418984f081cb 0x58c347868d0d76 0x1eb40db8573111e 0x1a9c37e873f0efa)) (q (w 0xd0c3ba40e7879a 0xfac27084310aae 0x101424481770622 0x238c14482850816) (w 0x421b88a70bda 0x1ec262861504ce 0x6dc01f410d8bba 0x1aac535878112ca))) (q (q (w 0xfe00186d70db2 0x39c4c5895f021a 0x139408b88910bba 0x229c07283cd00f6) (w 0x104c4718001086e 0x6ac3698002821b 0x104c08688d10402 0x4360008437114e)) (q (w 0x1dfc35789c10235 0x18b461e87870ef6 0x46e12183cd095e 0x1abc4e08781036d) (w 0x46c3a487410e86 0x46e065823d0f9e 0x238c448898b065a 0x1ec2f684e5022e)))) (q (q (q (w 0x99c0008437114e 0x43417286150372 0x7762ee88eb08e2 0x6dc0f1c23d0f9d) (w 0x77435386fd0efa 0x43417280010bba 0x78a0eec8eb08e2 0xb940ee88d102e2)) (q (w 0x44758471021a 0x5c65b988b2821b 0x245c06b88fd1309 0x77c4c241dd92be) (w 0x1b2421882c7065e 0x1bf407380030b76 0x124c24681dd0da6 0x104c07281710912))) (q (q (w 0x99c30182750372 0x1e640d988b282e3 0x245c38888fd07de 0x6ce301826712be) (w 0x22cc27883130f31 0x6cc37e873f0ae6 0x1adc1d286f3060e 0x23440b882e703b6)) (q (w 0x23bc301840904ea 0x104c13381b9021a 0x139408b88e31122 0x23ac1e6807b0bda) (w 0x23140008437114e 0x436000880f0216 0x73a0b8c2c71829 0x2f640e3410d821a))))) (q (q (q (q (w 0x203c1fb85ed0216 0x77e000810d00f6 0xfc14489890809 0x257c10088d108c2) (w 0x45c47188910826 0x42c1e6807b0bda 0x39a01fc0010c2a 0xc0d588d108c2)) (q (w 0x104c072803f0da6 0x139408b88e31122 0x46a01fc00100f6 0x80419688d108c2) (w 0x45c47188911316 0x99c03d85ed09ca 0x40dc86150216 0xfe475803f05ca))) (q (q (w 0x122421483430229 0x1ec01f873f095e 0x408588eb079a 0xe9418381b2807f) (w 0x188406b81b90d6e 0x13944718891122e 0x1ec2f682ad04ce 0xcbc68b87ce81cb)) (q (w 0x5bc21480e3175e 0x1bf439f88b30912 0x1ec01f88ef01ca 0x203c000810b11d6) (w 0x43446281df114e 0xa943e7403f839e 0x1dd446883bd02fe 0x1ec2428471030e)))) (q (q (q (w 0x25ea072c0010216 0x1aac3da81bd0432 0x272c36b86db0926 0x5dc14282bf0006) (w 0x35c30b853309ba 0x262c48b81eb0c36 0xe301826704ea 0x1eb44f5863312f5)) (q (w 0x141426280030da6 0x74a001c58109ca 0x1e6448d40e78216 0x1adc073837905be) (w 0xc17282e905ce 0xf3c15888d10172 0x238c448841300e2 0x1604462807b0bda))) (q (q (w 0x9d44538001007e 0x23bc30181cf04ce 0x2046198b508007 0xfec06180d5075e) (w 0x39e374877501ce 0x98c073812b1109 0xc3e7410d877a 0x229c072810d0007)) (q (w 0x231403d8001086e 0x229a086c03f039e 0x1eaa072c48301ca 0x17b452783f717b2) (w 0x30cc088814e8237 0x20c03a8b71014a 0x39c09d888507c2 0x42c1de826310da)))))))) (q (q (q (q (q (q (q (w 0x434072811b0006 0xfc0e788c500f6 0xe40780010216 0x203c2ef83430c6d) (w 0x6000800300f6 0x26fc10a400384a2 0x227c31d82dd00a2 0x1c55f8073000e)) (q (w 0x67c4d6403f914a 0x228a03ac217047e 0x1e8433289c1004a 0x305406b82690f4e) (w 0x123443b86ef00ea 0x1541618b870392 0xfc4548603057a 0x22844528073079a))) (q (q (w 0x1c3f0889f10ea 0x7641968214804b 0x40c519403f84ce 0x15640408bd312ea) (w 0x23c05582fd01aa 0x17f408a8485094e 0x201c3e5863b05ba 0x1ee21a80071192)) (q (w 0x162c189848d105d 0x228c2b984af133a 0xf3437e873f0efa 0x2d9414984ea8107) (w 0x1dec15086831336 0x309c0bc882f0f0e 0x16b41f78a690392 0x101418985b10b52)))) (q (q (q (w 0x20c4c5895f0816 0x1efc30a807b0aca 0x6640038377079a 0x1ee21a802501a2) (w 0x1c46a80a111b9 0x1594473803e8107 0xf34068808300ea 0x12340b8403f80e6)) (q (w 0x1545c386c90392 0x20c03a803f0c06 0x94068807300f6 0x1c1e687bf086a) (w 0x1b2c3c0899c80f7 0x6e4173832d18e2 0xf3413381cb042a 0x18543f581ab0aca))) (q (q (w 0x1efc01280070fd2 0x32ea06bc007079a 0xbf464c82e51672 0x8ec49989c1067e) (w 0x12dc52c873d0e82 0x3962b287eb079a 0xbf408a808f0155 0x1f4c3db82e50912)) (q (w 0xf340e88215036a 0x1fa431d82dd0aca 0x2962055c07b000e 0x261411f80750466) (w 0x1a3c1e686c9058e 0x15943f587bf0d76 0x123430181c90586 0xf3402a8b870a7a))))) (q (q (q (q (w 0x69438140e78fd2 0x39c64c833b067e 0x15602a82c310ee 0x1fa42b280ab0fe6) (w 0xf343df807b0fd6 0x1ee21a8025000e 0x2260df80f90111 0xa2452682030926)) (q (w 0x1cc13381d90346 0x5440ae40ab8c2a 0x80c253808f01e6 0x203413381a3022a) (w 0x1cc05583bf0f9a 0x1c46c888d11be 0xfc419d8c828157 0x1d242028a090962))) (q (q (w 0x19fc341895f14d6 0x217c09383130cf6 0x80a073c0a900e6 0x68c52683950112) (w 0x22608a826703b2 0x10144c885ad16a5 0x19e41e0895f1336 0x49c073834f0cf6)) (q (w 0x294a073c07310be 0xcec24687c105d6 0x228c50484af0626 0x40e30181c90152) (w 0xfbc11182df14a5 0x12b402d88f912d6 0x1cfc3d68103078e 0xb1c16480990dfa)))) (q (q (q (w 0x23b430185310392 0x6141bb80e70156 0x1fbc46c888d11be 0x1c21a802500f6) (w 0x1ee54b840a80b7 0x34445f887d0709 0x10d444d88bd0aca 0x230c00387e50c2a)) (q (w 0x922055c05b0872 0x40e33286db0346 0x230c05580a1118d 0x1f9443e88bf1136) (w 0xc21c843500b6 0xaf43e4405b8002 0x292c12584ae8157 0x19fc3418a6b0e92))) (q (q (w 0x24440d6410b879a 0x1c2c1968991110e 0x12344c5895f0626 0x3c054807b0926) (w 0x227c0dc82670512 0x8b41e6807311aa 0xcbc2b28a60821b 0x68c10180f30852)) (q (w 0x6d208ac07304ce 0xf3408681150912 0x940688615000e 0x3cc0b5410d8906) (w 0x17ac13381a30406 0x2f2c00388d900e6 0x46e07c8990822b 0x1c46c80730111)))))) (q (q (q (q (q (w 0x229406888df111a 0x12ba044c10d022a 0xcbc2448a4b1386 0xf342f58ba3102e) (w 0x43c40d8806821b 0x122436d8bff012e 0xc444518b090e0a 0x48c06280131712)) (q (w 0x1c085810d01e6 0x25e1fb83cd00e6 0x1cc0858d810219 0x159c1998a608217) (w 0x2bc411781dd10fe 0x5e41f883ef122e 0x257c20285b1050a 0x1d401f80d11316))) (q (q (w 0x1ec18083130106 0x9400780d10152 0x3e1e6808900e6 0x28c5a180ab0f95) (w 0x14584848905aa 0xa2c188802b005e 0x166c06281611712 0xfdc2ec80970216)) (q (w 0x1c2f583cd001e 0x6bc020400f80e6 0x7645df8c0b00f2 0x584301807304ce) (w 0x2364015c01f004b 0xfe46f888d000e 0x71c5ff800d0241 0x4c5c4880d06e6)))) (q (q (q (w 0xfdc2f5803f018a 0x1c1c6403f91da 0x94073403f807e 0x23b401f88a501a2) (w 0x3c46c888d11be 0x206a007c0070112 0x129c07982d50552 0x68c3e9846d02d6)) (q (w 0x1fa43f785650bd6 0xe1a012c00f000e 0x1adc0c9879901e6 0x8543e982e703ce) (w 0x1f742f581a30372 0x1fa416185650fd6 0x2e1c29e83cd000e 0x1fbc1e680070fd2))) (q (q (w 0x9600780250fe6 0xc4c11d81790dd5 0xd8c17e81db0c9e 0xb94173868f0d2e) (w 0x8540b18493091a 0x3940e881b9036a 0x32c069863b05ba 0x1fac3ee856501ae)) (q (w 0x1fbc1e680070fd2 0xfe00780250fc2 0x1fac3ee856500a9 0xfc3f983cd0fd2) (w 0x3c3f780250fc2 0x16c00080070006 0x26842f08b86801f 0x4a012c5650a6a))))) (q (q (q (q (w 0x2ffc006874d01da 0x11dc2f582571006 0x36000800f00b6 0x230c45d8025127d) (w 0x17fc3228007117a 0x16c2f5800d0656 0x17640038003001e 0x1d9c0f4400d8002)) (q (w 0x4e08181a30e46 0x230c44d85650306 0x1c43e88bf117a 0xc006847d004b) (w 0x227a01fc001001e 0x10611688d50142 0x2b6c02acb8b0dad 0x221c1df80c11036))) (q (q (w 0x76435a89a3035e 0xb9c13388a10ffe 0x295203ac565042a 0x4c2918527046a) (w 0x302c13a807501a2 0x8b42b2860304ce 0x17ac00386450082 0x3d427f40418036)) (q (w 0x15c417d822f035e 0x68c00981d90406 0x1d6068807304ce 0x236444688df114a) (w 0x9401f86110082 0x1c001800f00b6 0x206a006c00d0002 0xdd40798ad500aa)))) (q (q (q (w 0x12844d182b7077e 0x191410a82e50fa6 0x1fbc2b287e50036 0x16c00680070fd2) (w 0xaac0008003001e 0x4c44e400d8002 0x259a007c22d1196 0x58416382770d56)) (q (w 0x34344d586c50d96 0x180c13a817f1892 0x1d4c3e5401b84ce 0xa0401780f3059e) (w 0xa2c568802917b2 0x31406680c714f2 0x120c46e88070036 0x1c46a815b1192))) (q (q (w 0x8b428885810bd6 0x6e2ec843507ee 0x512012c48311a5 0x3401282290b02) (w 0x8b401540258006 0x58416787c88053 0x2b440188281005e 0x3140638a790516)) (q (w 0x76440281af0052 0x99c2c087e71196 0x176421a83f7045a 0xb1c17082208057) (w 0x32dc29181e50c06 0x160400d80250056 0xc00680010a22 0x23241bb889e8037))))))) (q (q (q (q (q (q (w 0x46a012c00702b6 0x3c10187230ade 0x227403980d10206 0x8b413387e71196) (w 0x2b43f0400f8346 0x3e012800f028a 0x14442c080030036 0x1f8200dc00d0002)) (q (w 0x18343e5402b8706 0x7c3648161058a 0x3440b4824d11ba 0x1c46a889f100e) (w 0x7e11686430b02 0x1ffc454816904c1 0xbe3218a03000e 0x40c2b787231321))) (q (q (w 0x80c07c822d0026 0x4e0d1826700e6 0x13ac33880bd0ebd 0x4c292852711ce) (w 0x1cc10180f3005e 0x280c00f81a304ce 0x2284014402f8c86 0x149c04c8ac88053)) (q (w 0x180c1b081d70a4a 0xa40d1822d0026 0x7c2c084c9005e 0x1e2014c6431406) (w 0x22a401881610232 0x33406388a1049a 0x1cc00f802901a2 0x190c1168a030b02)))) (q (q (q (w 0x1dbc02387b6803f 0xb1c35b83a50c1a 0xa63f58581058a 0xec35780470099) (w 0x32c06987a70ede 0x1b2430d86b7074a 0x318c40d802905ce 0x302c0e4816900ca)) (q (w 0x1fcc30187d304ea 0x1fa43f081a3049a 0x104c264801f0fd6 0x190c5018581000e) (w 0x1604007822d04ce 0xc00d86431406 0x22ea007c001001a 0x190c186401b828a))) (q (q (w 0x22f400d87e4803f 0x7e2c08007003e 0x5d446580751139 0x6c0a2822d08fa) (w 0x7c00dc581004a 0xac3f340258a22 0x7e288801f004a 0x22fc44d81830025)) (q (w 0x6c0038227117a 0x1f9a009c6431406 0x1f943f082270706 0x3c00f8a030026) (w 0xc00680010c86 0xa8c2d389ca8007 0x41558002801b 0x236c6bd88c48003))))) (q (q (q (q (w 0x445b819508fa 0x314436a897a8007 0x23ac00188ee801f 0x4e3168c508007) (w 0x5b200dc001116e 0x6dc5d8858b0612 0x27043d386af07a2 0x13143d187810f42)) (q (w 0x960b28060803f 0x74127803d06f5 0x3f4174829915ca 0x25ec00f802504ce) (w 0x23ac45b88910036 0x1a0c36d800111b6 0x1e6c49987a70cca 0x1bbc35087a11382))) (q (q (w 0x3345df401b91a2 0x199400d801f975a 0x1c2c1b189070f4e 0x238c44886dd0d26) (w 0x22dc475879b0742 0x100446885e30002 0x35bc20a81228037 0x26c037805f002a)) (q (w 0x1a0c00088b71122 0x1643d089c10f4e 0x241c3d38665003e 0xd8c3d2896518b6) (w 0x238c44886dd0d26 0x180c30d879b0742 0x23ac00088b70fe2 0x316c3f8801b0006)))) (q (q (q (w 0x180c30d87a512ca 0x445b88eb0006 0x14ec009858a802b 0x445b88eb0792) (w 0xc2407e81ec8027 0x2c7435b401b916e 0x228c19c83170cae 0x2e6c00d8a0913aa)) (q (w 0x238c4488ceb0026 0x24cc48387a70db6 0x1e043d089c10f36 0x22dc301861b0f46) (w 0x23ac1e4853b0002 0x17dc053401391a2 0x7dc03182450d7e 0x2b144fe8bb106be))) (q (q (w 0x4c18a838119d6 0x224400a853b0792 0x1e6c49987f111b6 0x1e043d087551382) (w 0x180c30d87a50f46 0x24c2009c8eb0006 0x25bc00988a701a2 0x445b861b0f42)) (q (w 0x4e00186030fe2 0x3f4174819d131d 0x11dc4624015847e 0x445b8491003f) (w 0xf0c1a58afc8053 0x185c58182e905ee 0x1e6c3bd80fd0596 0x22dc47188910036)))))) (q (q (q (q (q (w 0x6e000860311d6 0x1a0c1e883cd0049 0x8fc34987b5128a 0x1b741b1856d0f2a) (w 0x6c0398afd130a 0x22dc47188910052 0x234400088db11d6 0x2c0c2b6800e8037)) (q (w 0xb2416384971852 0xb24163801a801f 0x6e00980030fe2 0x24cc1d08781020d) (w 0x14d430e879b0f46 0x22dc47188910036 0xb1c000860311d6 0x6e00180130592))) (q (q (w 0x1e944b28c5b003d 0x23ac301853b0c2e 0x6c0018001116e 0xbdc1d087e28037) (w 0xfb44988a530e32 0xb1c00d88a701a2 0x22dc3f888910026 0xc30188eb0002)) (q (w 0x241c07e8d4c8027 0x6e00088b70f36 0xba43938c790021 0x99c07e82cb1a9a) (w 0x186c1f984950c06 0x1fc4471801b1342 0x4c001860311d6 0x2a32008c001116e)))) (q (q (q (w 0x180c30d879b01fa 0x445b83370aca 0x30541e48b868027 0x12543018c0b001e) (w 0xe9c00982c7092e 0x445b88e31122 0x23ac00180110fe2 0x1cb400e8a6c8007)) (q (w 0x1b4c36c898b0d02 0x139c1358b7e801f 0xa6458e8133003a 0x25ac48b860304ce) (w 0x1a0c33287b30726 0x1cbc393872d0db6 0x238c44884910472 0x236c24188ef0fe2))) (q (q (w 0x4600f8001116e 0x4e2ed88f51709 0xa6450783f3001d 0xdf44f68133144e) (w 0x1e6c33c86c50e7a 0x13944a3831f03da 0xba4248860304ce 0x3da007c14d05ce)) (q (w 0x13a44b5819b063e 0x1b6c3d98a11139a 0x1cbc39680390672 0xe943c88a2d0ef2) (w 0x1e6c36281330d6a 0x3c06680c701f6 0x12440a682e905ce 0x99c27285810c06))))) (q (q (q (q (w 0x1fc400188e31122 0x445b819511de 0x1d12007c01f0022 0x3144482864704be) (w 0x1b6436688c5183e 0xc4718d0f1a32 0x445b87f101a2 0x22dc07e800f114e)) (q (w 0x3532001c7f10002 0xa9c001400f920e 0x19bc58e88c08023 0x2f74483893312da) (w 0x1244133817902fa 0x1b344b28c5a8037 0x33e200dc01b050e 0x1e0429f879100d6))) (q (q (w 0x8344ef86cb14d6 0xa5c6a6866f163a 0x23a448689071266 0x124413383310672) (w 0x238c00088b70036 0x241c474401b9122 0x22dc248801b083a 0x6e00888eb0002)) (q (w 0x2f0a00ec00104e1 0x23ba012c2670346 0x2e4430d401d803a 0x1cfc39e8917120e) (w 0x10bc4ea40299166 0x1244014402b8cc6 0x18641be827c8053 0xbe3cd86c50e7a)))) (q (q (q (w 0x10741cf82751085 0xb9c01789070436 0x99c30181cd05d2 0x297424885810063) (w 0x6c00088b704ce 0x2c2200dc01d0022 0x3201dc4110622 0x3613383370346)) (q (w 0x1c419b8aa91765 0xb9c017403d879e 0x99c554800d1816 0x3272006c6030922) (w 0x199449989df163a 0x186c3d3879b0db6 0x238c44884910c06 0x445b810101fe))) (q (q (w 0x6e00e801b0022 0x1e04173832718e1 0x316c24887430f1e 0x445b801b11c6) (w 0xa9c47581b9079a 0x3c17b401d8006 0x251462d891b0e7a 0x192417282fd0476)) (q (w 0x185430182c7039a 0x6c1628891003a 0x445b84ab0922 0x31b2007c8eb079a) (w 0x70452483170526 0x59c32b806b1612 0x2c7419383a50d6e 0x1abc49989c10f02))))))))) (q (q (q (q (q (q (q (q (w 0x1cf43a087430db6 0xf342488c5b0e92 0x3c08080ff0372 0x6c471889111d6) (w 0xc1538001116e 0x22dc13c8926801f 0x1584274401d8002 0x1cf43a089331382)) (q (w 0x198403883cf1856 0x210c5b6402f8922 0x1a54017816310ba 0xba41d286b70ef2) (w 0x12444718661039a 0x2534274402f8c06 0x12441e7803d1856 0xe4c36a8c7a807f))) (q (q (w 0x11e06a81b08083 0x23c09f80d502a9 0x1f3c1318b3f0102 0x1de412e8395007e) (w 0xbc0798041074a 0x23bc30182c70592 0x229c0078581003a 0x238c1538279101e)) (q (w 0x22dc00d8003022e 0x6740b3400f8002 0x1c412181c50386 0x7603b84628037) (w 0x2ba017c08b0301 0xfe00088b70912 0x13dc09e809302ad 0x203c0018c33007e)))) (q (q (q (w 0x2f8a01fc00f118a 0x2bf456681770886 0x21c0388243006e 0x234192886b0f9e) (w 0x57409c80691792 0x180c0238cbd02b2 0x99c1f68bdf101e 0x135c4688001116e)) (q (w 0x231423e88ef11c6 0xde00888eb001e 0x10600784b91189 0x524201878b0f9d) (w 0x64468f8311064a 0x56401b81371126 0x22dc1f6880f197a 0x238c26b88d10002))) (q (q (w 0x104008847d11de 0x3c4628003025a 0x18a405d403791d6 0x110c36986fd0f5a) (w 0x90c1e88afd159a 0x2f7c26b860300e2 0x13613383ed10ca 0x7c402683710f9d)) (q (w 0xb9417880d505e6 0xc471812d006e 0x231423e88ef101e 0x22dc4758011001e) (w 0xde453803f0002 0xb9c2c88d530035 0x1b4c35387270efa 0x2b340158443009a))))) (q (q (q (q (w 0x135c301824307a2 0x2bf413383ed17be 0x32a41b481568037 0x1f3c00e813708f6) (w 0xc471805d0036 0x44407800f118a 0x7600088b711d6 0x78400dc0710035)) (q (w 0x1402384f70126 0x7409680370082 0x238c23b88a7007e 0x11f4477880f0006) (w 0x23ac008800f118a 0x7a002c001116e 0x4c4088401d801e 0x11ec0a38ca90186))) (q (q (w 0x38c03b807f0086 0x74453801b0f9e 0x22dc471880f1a06 0x23bc00180010022) (w 0x23ac00788c508fa 0xbcc1ab4005800a 0x132c468401b825e 0x16842d185330a0a)) (q (w 0x22dc1f680110aea 0x20d45d2402b8002 0xfb46458b070806 0x2f240044037866e) (w 0x297407f803705ca 0x6c01588db0346 0x18dc25c84bb072a 0x191c1f68bdf11c6)))) (q (q (q (w 0x99c00788c50022 0x34240948001116e 0x14001880f0c8e 0x74453800f118a) (w 0x1607e815a8007 0x1f82004c2ab0fd5 0x944001400f8556 0x1c24188dc8023)) (q (w 0x135404f401d8006 0x7400180110002 0xac6bd82fe8057 0x4001809f003a) (w 0x1c439811e803b 0x74454889b001e 0xc04f81bb0022 0x91c078401d8002))) (q (q (w 0x1c00e802b91b2 0x760008003013e 0xc00e847d02e9 0x404f8002803b) (w 0xa60028028807f 0x1d2439e86650169 0x235401482c718b6 0x35ec001801d000e)) (q (w 0x22f2014c011007e 0x4455800709aa 0xa600180110052 0x2b0400385af11b1) (w 0x22d4001800711b2 0xa600880290002 0x84c0038d7b0fd1 0xc000802905fe)))))) (q (q (q (q (q (w 0xc07880030556 0x34da014c4770052 0xb9c5818c150ef6 0x125424b899b0482) (w 0x302c5528aaf19fa 0x68c3018565055e 0xaac3e94041866e 0x243ee80408087)) (q (w 0xaa020c21302b6 0x135444f402b800e 0x22640078011000e 0xa4007c0030002) (w 0x1c46a8c1e8053 0x13426a8010809b 0xc0148011007e 0xc00080410053))) (q (q (w 0x3c200ec011003a 0x76001801d0052 0x19e2014c4930745 0x251c4bb80cd01f6) (w 0xc00388d5000a 0x8b4008801d0b02 0x4426a803f0922 0x120c08f4041807e)) (q (w 0x98c3a2404d89aa 0x1f2c321814d0062 0x5842488581000a 0x74020804d0616) (w 0xc003803f0002 0xfc00884d50022 0x307c23b889e800b 0xfc00288d5117a)))) (q (q (q (w 0x13540088003000e 0x2bfa002c03f0022 0x31d40ff82e705d2 0x79401e8cb71b8a) (w 0x56c004801d0b02 0x1410984910006 0x5a461740318002 0xfe2888643000e)) (q (w 0x2664006816905dd 0x144401e87b7007e 0x1c32180311432 0x12440ad801d0b02) (w 0x400282130006 0xc02180030556 0xbfa006c011000a 0x3c006800508ee))) (q (q (w 0x23c44ad81fc801b 0x1ada007c4970ade 0xdc17382e904ea 0x6ec0038603001e) (w 0x3fc32b81a30012 0xc0ad8337004a 0x99c5ef87dd10ca 0x14109800d07da)) (q (w 0xc15580110002 0xe0fa8cac8003 0x70a002cd6d02c9 0x405b4009813a) (w 0x3e0008272801b 0x120c000895d11dd 0x762f686f68023 0x2572012c48311dd))))) (q (q (q (q (w 0x5dc02940318002 0x2dc3f8403784ca 0x57c3b8403d8002 0x2e412e403f8002) (w 0x98c2408b3c8083 0x285c00b8ac70f9e 0x36435680190046 0x23141168401043a)) (q (w 0x11bc0bd81a308ee 0x2c0a011c00101f2 0x1fd414a81f30166 0x1aac3a482650386) (w 0x19fc3418053121a 0xa3409381770cf2 0x68c039822d0052 0x352014c0010c06))) (q (q (w 0x23c1ed82b30d0e 0xa40b087cf04ba 0x19c47180f30046 0x11dc462880f01b6) (w 0xdc32640238002 0x19fc48686ab0532 0xa600081a30cf2 0x1a1c345881d008d)) (q (w 0x974374808f07b6 0x176c3e782630902 0x19c40780230052 0x406d8477118a) (w 0x8c02088da8047 0xf400780110992 0x8ec553839a8047 0x180c02885650c92)))) (q (q (q (w 0x68c06d80730c2a 0x3c00880298002 0x23ac01e8477118a 0x52c10240378046) (w 0x63c387855f028e 0x974240801d103a 0xfdc30a8649101e 0x11dc011801100ce)) (q (w 0xdc46d84c501b6 0x13f200ec8b70002 0x8e03e804b068e 0x1f3c13183db00ad) (w 0x3f4248880f0026 0x15d401f8023006f 0x135446d84c50a0a 0x1204237800b001e))) (q (q (w 0x2e01e8117003a 0x172417e80950dc1 0x4c01d82e501b6 0x4d4248814d0c92) (w 0x19c07e80730c2a 0x45c20984ab0896 0x2c47583cd101e 0x3c00e803d0022)) (q (w 0x44ae801f0002 0x464868c448017 0x14ba00ec001046d 0x331c30d401f8166) (w 0x19ec48b80238c2e 0x180c07e81088077 0x1db401d403f8002 0x12cc3fa8799003e))))))) (q (q (q (q (q (q (w 0x193200fc5730c06 0x13a458181a31362 0x1e6c357893311f2 0x1db43bb80230f4e) (w 0xee03986030dbe 0xf1c01d844f090d 0x12ac00584c9095e 0x46414e403b8ae6)) (q (w 0x115403d87050b62 0x1061898073138e 0x32fc383803502dd 0x10201ac001026a) (w 0x267c01a88db0346 0x185c30d85330a8a 0x180c00588a711c6 0xa7c3d040358002))) (q (q (w 0x2c4538313006a 0x1066738990806b 0x358c14c815f043d 0xe407c81a1002e) (w 0x1b6c341896f0082 0x1db401187a70f42 0x12b401a879906c6 0x9c374803b091a)) (q (w 0x15cc00f81610f9e 0x22dc0bd844d00e6 0x1324301880f007e 0x238c08b84ab026a) (w 0x23bc47580db001e 0x7e000800b114e 0x634609892511b5 0x25ec59a856305d6)))) (q (q (q (w 0x14cc0ff899f111e 0xfc30b861b116e 0x23ac47184c90c06 0x1b6c00588a711de) (w 0x24cc39f89170e92 0xf4007801f0e7a 0x11200fc001045a 0x2c384863d089a)) (q (w 0xf408b84ab003e 0xad41b3401f91d6 0x4d42e085cf0b9a 0x8e000817b0016) (w 0x5c40e802f05f9 0x36c0a9815f01aa 0x1382013c00102f6 0x409a80230c4a))) (q (q (w 0x8c24286e88047 0x5c1298b588047 0x44c011802f82be 0x1b84188817301aa) (w 0x45c0cc807b0f9e 0x5ec00e8073114e 0x160425582dd101e 0xd600083cd0016)) (q (w 0x12242428a631b61 0xc442fa8b09014a 0x1a4089808d0046 0x1f3c370817301aa) (w 0x17142e8859b02c2 0x2c2268135023a 0xb7403984ab022e 0x3140178001003a))))) (q (q (q (q (w 0x45c226817b006a 0x22dc25588ef101e 0x2c2c088a70376 0xf40078001079a) (w 0x134c43b401d803e 0x246c48682410c5a 0x14cc52a8ac50b86 0x236c01384c509c2)) (q (w 0x4d430180290c92 0x238c30a85810956 0x6643e780a9101e 0x1cc03d83130622) (w 0x400588a7079a 0x6a406a4023801e 0xbf45a884870456 0x5c3e786e100fe))) (q (q (w 0x17442cd831d02c2 0x113409a80ef023a 0x36c25581170016 0x42f684c502f6) (w 0x12243548b84805f 0x57c013816f0f9e 0x192446d802f02ee 0x45c22685810052)) (q (w 0x203c30a83cd0956 0x8c06280010016 0x9e445b4023801e 0x7400588a70046) (w 0x2574116803d003e 0x406d401d8002 0x8e000811c803f 0x4d2013c0010121)))) (q (q (q (w 0x40a140298002 0xd60008188805f 0x57a01dc00102a5 0x40bd40418002) (w 0x11600080e08087 0x306a023c0010161 0x44cf404b8002 0x14600081a6809b)) (q (w 0x3aa029c00101b9 0x407740558002 0x600080e880af 0x16600680310fe1) (w 0x16e00e80311189 0x202ac055002d 0xec2a882b90282 0x99400d82fd01aa))) (q (q (w 0x7c14d829501e6 0x1dd2000c4a10c8e 0x17042e6846b068a 0x17d404284e1002e) (w 0xbf406a85510572 0x19340e181770476 0x68c039800b0052 0x11ec021801f044e)) (q (w 0x8a02ec4a10c8e 0x3cc40e8d630082 0xbf4097801b005e 0x2434340800105ca) (w 0x7c02e86a50d5a 0x89c03986470052 0x3c40784a10346 0x602d822700b2)))))) (q (q (q (q (q (w 0x89c46d80b90c6d 0x1122000c05b0002 0xc40058647022e 0x602c805b0002) (w 0x17042e280330045 0x23aa02ec00b0052 0x6000805f8062 0x23ba030c2650045)) (q (w 0x1c5a031c47d0c22 0x74031406581ea 0xd0c166406780b6 0xc445340698692) (w 0x1be01888da80d7 0xee01d80410361 0x144011805d1929 0x137c26d80330716))) (q (q (w 0x3cc25f832f0076 0x266c00884eb09de 0x42c0800b0052 0x33c20540118346) (w 0x1a6c01a80338636 0x193454582411976 0x1fc400886a50e32 0x203c194800d0942)) (q (w 0x1ac2c084c911c6 0xb942b281a30016 0x180c037898105ce 0x4007805b00ce) (w 0x1a428140118062 0x17b4262819b0ac6 0x5dc00f8060806b 0x19cc26180c50e26)))) (q (q (q (w 0x161c32b84990f82 0xd6c1ae831b0626 0x1e84357896f1382 0x8b401484c90f4e) (w 0x1cc4718001003a 0x25ea01dc00d0fe2 0x44033805b006a 0xd402d40519266)) (q (w 0xf0c444405d8022 0x257c53588fd0932 0x1cc091867b0cfe 0x1a629e861680c3) (w 0x18406780c91182 0x4940db800480df 0x27043c08065125a 0x1e843d186830d5e))) (q (q (w 0x174317806f0f4e 0x68402882e70526 0x104c00e822d0052 0x238c00080670c06) (w 0x1fc4039800b00d6 0x3c0088007001a 0x161c19040059266 0x1c7c3578a6b1516)) (q (w 0x14618d84070e46 0x17632b80690d6d 0xea028c0cf00a1 0x193c02e86f30682) (w 0x3e42d8826d00a2 0x33a414d82950ad6 0x8b4573897b11f2 0x4301800f0826))))) (q (q (q (q (w 0x1fc447184e500ce 0x1ac0088007001a 0x14499890d0016 0xb0401380168077) (w 0xfac0ac80279806 0x1c00c8051103a 0x3e402e40518bda 0x1c6c091406981ea)) (q (w 0x10400b406f80e6 0x31400f80430046 0x9bc02e803900de 0x1a414c82650b62) (w 0x238c000822d0052 0x12a01cc00d0fe2 0x1abc5458041985a 0x132402880390f4e))) (q (q (w 0x19c30186150052 0x1ac47184c50002 0x343f880730016 0x1c40784a1001e) (w 0x14486805b0022 0xec17482e705ca 0x1c8c65d88f28087 0x1464a984070dea)) (q (w 0xa3c02883eb004d 0x33c40e806102b2 0xa426480190636 0x139430a8413045a) (w 0x1ac47185ed098a 0x343f880730016 0x203c250801d001e 0x1402d8011000e)))) (q (q (q (w 0x18bc01d82e705ca 0x19c30189330086 0x2c03580390002 0x44003880f001e) (w 0xba41738005121a 0x6603386030076 0xc841cc83c90931 0x1a6c025831b019e)) (q (w 0x25bc4e08a8b1976 0x643d387a10d5e 0xec17380430c5e 0x8b42648933000a) (w 0x19c3018413003a 0x2c03588e30002 0x1c00687f100e6 0x172002c00f0022))) (q (q (w 0x660ce81a10066 0x33c1ad89e7080d 0xf0c3f640278636 0x1c441f587c10862) (w 0x3cc01386570986 0x1ed43d686db052e 0xb9c039860312f6 0x68401a801904da)) (q (w 0x17b4272822d0992 0x1c6440784a111c6 0x1bec06f867900ca 0x1ac30180050f36) (w 0x1cc033800b00b6 0x44003800d0fe2 0x185a00cc00f0002 0x102013c6030b0a)))))))) (q (q (w 0xce54580730066 0x9b417389c91b85 0x6454580270066 0x143cd86a50e32) (w 0x1c471800d0fe2 0x3c033806b0022 0x16000800b0992 0x3f40648d1115cd)) (q (w 0x4600288b6800f 0x23f409281b710f5 0x1a9437d87190ef6 0x8b4014879b0cf2) (w 0x660398001003a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1876080),(1,1657386792661786669),(2,1876183),(3,391859900986368019),(4,89463499208690977533468680),(5,1876181),(6,153),(7,40),(8,16644874326),(9,436900842579345425),(10,508954589803126809),(11,9798992004),(12,560826551398557236465610259788860909363222),(13,1085489567866544278),(15,189),(16,8892267494514810273925),(17,1098981675118133396),(18,16644743292),(21,136905304703063),(22,846767449990922373),(23,1532083),(24,249),(27,614091105309893133791272820761),(30,2031640),(31,563003285574426649),(34,125358822826131),(35,1026874047126118425),(38,58278344630316),(41,1220755),(42,10000416902),(43,134152969289876),(44,24),(45,1876192),(47,1966192),(49,15100510304),(50,1261054626585796616),(53,1736788),(61,382849953355169800),(93,93695662009124756369096708),(95,8560329643844071776281),(106,12819202207),(130,138552828133500),(151,16174760113),(197,9445836480151899570335),(203,1026915284114505769),(221,8322211925),(230,563001636306796566),(234,1117024664621449257),(259,846779544954372236),(278,67),(301,8892267506061561553041),(302,1745102),(369,252565763055637102942576877574),(379,37783101327077308130410554),(391,9445818456958974992543),(442,123709689569425),(469,932349587141902486),(477,131956026753228),(490,2271892347914856037619194541916176),(516,68727060865109),(570,3726634162788906508308),(653,1117020816129425449),(700,841831266384576189692098322438),(774,1153054008510218385),(795,16644841678),(807,1769950938648330244),(815,1950085029682249753),(833,3547417),(853,3481897),(855,3547433),(939,508966136084504593),(960,3481969),(966,1540401502701821959),(971,999903583431549070),(975,12101519022650443505689),(1038,1117010915759415428),(1071,3136252754899148898312),(1073,7895661374394757095449),(1080,68725584355413),(1081,4169428084752130580505),(1155,3383639),(1156,3210102802482376941576),(1158,3383607),(1174,10330559509787341668357),(1177,3383679),(1181,1860034479557951510),(1192,633901471333126026386197807215),(1199,3416405),(1213,210015110414398),(1255,1612349146651205673),(1270,153933305774087),(1285,28412966877232324765974536),(1297,500914421603220150925429335736497897259012),(1298,186923755413586),(1333,3481929),(1372,14462706768234515324934),(1385,373821311207809031),(1387,71939277558301698171330705),(1406,62128246087688),(1416,1878069770868924493),(1428,10920927381589449711621),(1439,8892262985418564313228),(1451,186923084324932),(1454,2951785314162053398536),(1546,309519165997544756919495245870),(1582,32039855025580842439712786),(1702,188022595969046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687361 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x11ac1dd837515ad 0xbdc3ab87cf08f6 0xcbc62e826d0ac6 0x24cc49d829712f6) (w 0x122424a8019121a 0x16041168007039a 0x238c0398afd01fa 0x11f44538105101e)) (q (w 0x4007803d0022 0x1e002800b00b6 0xc0fd865f0f0d 0x288a001c04d0482) (w 0x1a0c3c08065125a 0xc30c87a70f46 0x10646a6862d182a 0x5448689070f1a))) (q (q (w 0x1cc57e860301fa 0x62001c2e707da 0x238c003800310e2 0x11f40828afd114e) (w 0xf4039801101fa 0x1402d822d0016 0x60188001001e 0x3a001c05300a9)) (q (w 0x343f888c5008e 0x82002c0310002 0xc00b807f040e 0x12409f83aa800f) (w 0x2cfc01b83db000e 0x1f3c131825d011e 0x11bc22580450026 0x23ac172880f003e)))) (q (q (q (w 0x104c01e80fd039a 0x94002800d0922 0x6ec45340078002 0x229a005c007000a) (w 0x1c005803d007e 0x2fa003c031000a 0x160443988db03aa 0x343f8800f000e)) (q (w 0x160188001000a 0x2312003c02d032d 0x11dc002c031000a 0x401888d08017) (w 0x142558062801b 0xc64039885e8023 0x257c58885788027 0x273c28d8950802b))) (q (q (w 0x1d7c1ad82e309ca 0xe541eb80150dfa 0x238c30a80f90c6e 0x191c23d831900e6) (w 0x2b4c00a40178002 0x29ac1ad8397144a 0x2d7433d867f12be 0x6618c8073024a)) (q (w 0x238c00c80170025 0x193c0d18ab88027 0x5e1168b290386 0x5c04e825b0f9d) (w 0x3cc00d82fd01aa 0x48c03289ed06b6 0x1c7c34186af14d6 0x1cc205807b0e46))))) (q (q (q (q (w 0x5e1ca801f0632 0x4e402b802d1039 0xbf40c5812f0036 0x241ea4019803e) (w 0x29ac5ab81a10f3e 0x257c58880150d56 0x7c405d86d30dae 0x46400c82e501aa)) (q (w 0xf5c00b80c5019e 0x8b42558637072a 0x4c18c807311c6 0x1284323830f114e) (w 0x34002800f101e 0x26018801100b2 0x11dc44c8863001d 0x1402c8009001a))) (q (q (w 0x1c011400980be 0x13c3cb40018002 0xc50584890036 0xbc09c8001018a) (w 0x1f3c097825900da 0x191c0c5860d05fa 0x543694001803e 0x242405d83310672)) (q (w 0x11d40398319019e 0x417280d503e2 0x3f4471800f001a 0x14407847d11de) (w 0x2400588a707da 0x23ac000c031007a 0x401580088007 0x102403540018006)))) (w 0x4400680010016 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h110 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687361 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3971 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),Z2117,Z3105⟩,⟨⟨(R u78 Z287 78),Z4087,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1310 u28 28) u58 58),(R u110 (R u78 Z2373 78) 110),Z3437⟩,⟨(R u27 Z532 27),(R u37 (R u1 Z1666 1) 37),Z2645,Z3656⟩,⟨Z899,(R Z1931 u46 46),Z2859,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3996,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),Z2201,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4118,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 (R u92 Z1432 92) 96),Z2415,Z3501⟩,⟨(R (R Z588 u28 28) u44 44),Z1737,Z2700,Z3713⟩,⟨(R u27 Z944 27),(R u37 Z1971 37),Z2909,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1195,Z2265,Z3307⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),(R u57 Z2490 57),Z3550⟩,⟨(R u110 (R u78 Z715 78) 110),Z1791,Z2770,Z3760⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2016 36),(R u121 Z2936 121),Z3905⟩⟩,⟨⟨⟨Z149,Z4039,Z149,Z149⟩,Z1227,(R u101 Z2317 101),Z3335⟩,⟨⟨Z495,Z4155,Z495,Z495⟩,(R u78 Z1545 78),Z2592,Z3596⟩,⟨Z795,(R u37 Z1880 37),Z2804,Z3787⟩,⟨(R u85 Z1062 85),Z2053,(R u121 Z2979 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3975 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R (R Z2142 u46 46) u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,(R u92 Z1316 92),Z2382,Z3447⟩,⟨Z543,(R u101 (R u65 Z1692 65) 101),Z2677,Z3663⟩,⟨Z908,(R u110 (R u101 Z1936 101) 110),Z2875,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2218,(R u63 Z3226 63)⟩,⟨⟨(R Z405 u80 80),Z4122,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 (R u92 Z1438 92) 96),(R Z2429 u127 127),Z3510⟩,⟨(R u92 Z601 92),(R Z1760 u100 100),(R u37 (R u21 Z2720 21) 37),Z3719⟩,⟨(R u27 Z956 27),(R u101 Z1985 101),(R u57 Z2924 57),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1213 96),(R Z2273 u100 100),(R Z3311 u127 127)⟩,⟨⟨Z463,Z4141,Z463,Z463⟩,Z1518,Z2541,Z3566⟩,⟨Z761,Z1811,Z2777,Z3764⟩,⟨(R u92 Z1020 92),(R u36 Z2023 36),(R u121 Z2940 121),Z3910⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4043,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u57 Z1242 57),(R u110 Z2358 110),Z3397⟩,⟨⟨Z501,Z4159,Z501,Z501⟩,(R u63 (R u27 Z1571 27) 63),(R (R Z2615 u52 52) u59 59),Z3604⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2813,Z3810⟩,⟨(R u85 Z1068 85),(R Z2060 u100 100),(R u121 Z3027 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3979 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,Z2167,(R u121 Z3150 121)⟩,⟨⟨Z343,(R Z4097 u60 60),Z343,Z343⟩,(R u27 Z1355 27),(R u63 Z2388 63),Z3471⟩,⟨Z556,Z1712,Z2684,Z3670⟩,⟨Z928,(R u110 (R u101 Z1940 101) 110),(R (R Z2884 u52 52) u64 64),Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),Z2222,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4127,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1447,(R (R Z2457 u44 44) u46 46),Z3517⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z3733⟩,⟨Z981,(R u101 Z1995 101),(R u57 Z2928 57),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,(R u37 Z2287 37),Z3321⟩,⟨⟨Z475,(R Z4145 u60 60),Z475,Z475⟩,(R u96 Z1527 96),(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨Z767,(R u36 Z1822 36),Z2792,Z3775⟩,⟨Z1031,(R u36 Z2030 36),(R u121 Z2944 121),Z3916⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4047 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u121 Z1268 121),(R u110 (R u78 Z2365 78) 110),Z3415⟩,⟨Z509,(R u96 (R u92 Z1633 92) 96),Z2626,Z3642⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u63 Z2824 63),Z3818⟩,⟨Z1076,(R u57 Z2074 57),(R u92 Z3088 92),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4114,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2404 u15 15),Z3488⟩,⟨Z566,(R u36 Z1726 36),(R Z2696 u100 100),Z3707⟩,⟨Z933,(R u37 Z1960 37),Z2902,Z3868⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,Z1180,Z2255,Z3301⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1470,(R u110 Z2462 110),Z3525⟩,⟨(R u78 Z647 78),(R u36 Z1774 36),Z2766,Z3752⟩,⟨Z990,(R u101 Z1999 101),(R u121 Z2932 121),Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4031 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1223 96),(R u110 (R u101 Z2310 101) 110),Z3327⟩,⟨⟨(R Z484 u14 14),Z4150,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u96 Z1539 96),Z2588,Z3578⟩,⟨(R Z773 u80 80),(R (R u36 Z1841 36) u52 52),Z2797,Z3782⟩,⟨(R u21 Z1050 21),Z2046,(R u121 Z2975 121),Z3922⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,Z1288,(R u110 Z2369 110),Z3432⟩,⟨(R u27 Z520 27),(R u96 (R u92 Z1643 92) 96),Z2641,Z3651⟩,⟨Z894,Z1905,Z2842,Z3825⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),(R u92 Z3096 92),(R Z3964 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3972 u15 15),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u78 Z288 78),Z4088,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1311 u28 28) u58 58),(R u110 (R u78 Z2374 78) 110),Z3439⟩,⟨(R Z534 u15 15),(R u37 (R u1 Z1672 1) 37),Z2646,Z3658⟩,⟨Z901,(R u101 Z1932 101),Z2862,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),Z2205,(R u110 Z3192 110)⟩,⟨⟨(R Z401 u80 80),Z4119,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 (R u92 Z1433 92) 96),Z2417,Z3505⟩,⟨(R (R Z589 u28 28) u44 44),Z1755,(R u37 (R u21 Z2710 21) 37),Z3715⟩,⟨(R u27 Z945 27),(R u37 Z1972 37),Z2910,Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2268,(R u96 Z3308 96)⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,Z1496,Z2511,Z3551⟩,⟨(R u110 (R u78 Z716 78) 110),Z1808,Z2771,Z3761⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2017 36),(R u121 Z2937 121),Z3907⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4040,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u96 Z1228 96),(R u101 Z2320 101),Z3337⟩,⟨⟨(R u78 Z496 78),(R Z4156 u60 60),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u78 Z1546 78),Z2593,Z3598⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 (R Z1888 u5 5) 37),Z2806,Z3789⟩,⟨(R u85 Z1064 85),Z2057,(R u121 Z2980 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z331,Z4093,Z331,Z331⟩,(R u92 Z1328 92),Z2383,Z3449⟩,⟨Z545,(R u101 (R u65 Z1698 65) 101),Z2678,Z3665⟩,⟨Z922,(R u101 Z1937 101),(R (R Z2880 u52 52) u64 64),Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2219,(R u63 Z3227 63)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R u96 (R u92 Z1439 92) 96),Z2435,Z3512⟩,⟨(R u92 Z611 92),(R Z1761 u100 100),(R u101 (R u85 Z2736 85) 101),Z3721⟩,⟨Z959,(R u101 Z1986 101),(R u57 Z2925 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R Z2274 u100 100),Z3317⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,(R (R Z1521 u14 14) u32 32),Z2547,Z3568⟩,⟨Z762,(R Z1813 u100 100),Z2778,Z3769⟩,⟨(R u92 Z1023 92),Z2025,(R u121 Z2941 121),Z3911⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4044,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u57 Z1245 57),(R u110 (R u78 Z2359 78) 110),Z3399⟩,⟨⟨(R u78 Z502 78),(R Z4162 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u96 Z1582 96),(R (R Z2616 u52 52) u59 59),Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),(R u63 Z2814 63),Z3813⟩,⟨(R u85 Z1069 85),Z2064,(R u121 Z3028 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2170,(R Z3155 u127 127)⟩,⟨⟨Z344,(R Z4098 u60 60),Z344,Z344⟩,(R u27 Z1358 27),(R u63 Z2390 63),Z3472⟩,⟨(R Z559 u91 91),(R u36 Z1723 36),Z2686,Z3677⟩,⟨Z929,(R u101 Z1941 101),(R (R Z2885 u52 52) u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4007,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),Z2250,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1449 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3519⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1771 36),Z2753,Z3735⟩,⟨(R Z983 u91 91),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1219 96),(R u37 Z2291 37),Z3322⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,(R u96 (R u78 Z1529 78) 96),(R (R Z2563 u52 52) u58 58),Z3574⟩,⟨Z768,(R u36 Z1831 36),Z2794,Z3776⟩,⟨(R u92 Z1035 92),Z2031,(R u121 Z2945 121),(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4048,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u121 Z1271 121),(R u110 Z2366 110),Z3417⟩,⟨Z512,(R u96 (R u92 Z1637 92) 96),Z2630,Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),Z2829,Z3821⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),(R u92 Z3091 92),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z353,Z4115,Z353,Z353⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2409,Z3491⟩,⟨Z567,(R u36 Z1727 36),(R Z2697 u100 100),Z3708⟩,⟨Z936,(R u37 Z1961 37),Z2906,Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4011 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,Z2256,(R u96 Z3303 96)⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1475 85),(R u110 Z2472 110),Z3540⟩,⟨(R u78 Z648 78),(R u36 Z1775 36),Z2767,Z3756⟩,⟨Z992,(R u101 Z2000 101),(R u121 Z2933 121),Z3900⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,Z1224,(R u110 (R u101 Z2311 101) 110),Z3328⟩,⟨⟨(R u78 Z486 78),(R Z4151 u60 60),(R u78 Z486 78),(R u78 Z486 78)⟩,(R u96 (R u78 Z1540 78) 96),Z2589,Z3579⟩,⟨(R Z774 u80 80),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2798,Z3783⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2047,(R u121 Z2976 121),Z3923⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4084,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1294,(R u110 (R u78 Z2370 78) 110),Z3433⟩,⟨Z521,(R u96 (R u92 Z1650 92) 96),Z2642,Z3652⟩,⟨Z896,(R u37 Z1906 37),Z2851,Z3826⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),(R u92 Z3097 92),(R Z3967 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3973 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z290 78),Z4089,(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R Z1312 u28 28) u58 58),(R u110 (R u78 Z2375 78) 110),Z3445⟩,⟨Z539,(R u37 (R u1 Z1677 1) 37),Z2674,Z3660⟩,⟨Z903,(R u110 (R u101 Z1933 101) 110),Z2863,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1154,Z2211,(R u110 Z3198 110)⟩,⟨⟨(R Z403 u80 80),Z4120,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u92 Z1436 92),Z2421,Z3508⟩,⟨(R (R Z590 u28 28) u44 44),Z1757,(R u37 (R u21 Z2716 21) 37),Z3716⟩,⟨Z946,(R u37 Z1974 37),Z2911,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u32 32),(R Z2270 u100 100),(R u96 Z3309 96)⟩,⟨⟨Z459,(R Z4138 u60 60),Z459,Z459⟩,Z1500,(R u121 Z2516 121),Z3563⟩,⟨(R u110 (R u78 Z717 78) 110),Z1809,Z2773,Z3762⟩,⟨(R (R Z1015 u28 28) u52 52),Z2019,(R u121 Z2938 121),Z3908⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4041,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1235,(R u101 Z2322 101),Z3339⟩,⟨⟨(R u78 Z498 78),(R Z4157 u60 60),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1553,Z2594,Z3601⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1889 101),(R u63 Z2811 63),Z3791⟩,⟨(R u85 Z1065 85),(R Z2058 u100 100),(R u121 Z2981 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3977 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),Z2145,(R u121 Z3137 121)⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1339,(R u63 Z2385 63),Z3469⟩,⟨Z547,(R u101 (R u65 Z1703 65) 101),Z2680,Z3666⟩,⟨Z924,(R u101 Z1938 101),(R (R Z2881 u52 52) u64 64),Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),Z2220,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1440 92),Z2444,Z3514⟩,⟨(R Z613 u80 80),(R Z1762 u100 100),(R u101 (R u85 Z2742 85) 101),Z3722⟩,⟨Z969,(R u101 Z1987 101),(R u57 Z2926 57),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1216 96),(R Z2275 u100 100),Z3318⟩,⟨⟨Z473,Z4143,Z473,Z473⟩,(R (R Z1524 u14 14) u32 32),Z2548,Z3569⟩,⟨Z764,(R Z1814 u100 100),Z2790,Z3773⟩,⟨(R u92 Z1024 92),(R u36 Z2028 36),(R u121 Z2942 121),Z3914⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,(R u57 (R u27 Z1248 27) 57),(R u110 Z2361 110),Z3401⟩,⟨⟨(R u78 Z503 78),Z4163,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u96 Z1587 96),(R (R Z2618 u52 52) u59 59),Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u63 Z2815 63),Z3816⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),(R u121 Z3039 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),Z2188,Z3158⟩,⟨⟨Z346,Z4099,Z346,Z346⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u63 Z2394 63),Z3473⟩,⟨(R Z562 u91 91),(R u36 Z1724 36),Z2688,Z3680⟩,⟨Z930,Z1958,Z2889,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2252,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z429,Z4129,Z429,Z429⟩,(R u21 Z1452 21),(R (R Z2460 u44 44) u64 64),Z3521⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1772 36),Z2764,Z3737⟩,⟨(R Z988 u91 91),(R u101 Z1997 101),(R u121 Z2930 121),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,(R Z2299 u46 46),Z3323⟩,⟨⟨(R Z480 u14 14),Z4148,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u78 Z1536 78),(R (R Z2565 u52 52) u58 58),Z3575⟩,⟨(R Z771 u80 80),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2795,Z3778⟩,⟨Z1038,Z2035,(R u121 Z2973 121),Z3920⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,(R u121 Z1280 121),(R u110 Z2367 110),Z3424⟩,⟨(R u27 Z515 27),(R u96 (R u92 Z1639 92) 96),Z2636,Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),Z2838,Z3823⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),(R u92 Z3093 92),(R Z3962 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),(R (R Z2195 u44 44) u59 59),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z373,Z4116,Z373,Z373⟩,(R (R u27 Z1367 27) u59 59),Z2412,Z3495⟩,⟨Z570,(R u36 Z1728 36),(R Z2698 u100 100),Z3710⟩,⟨(R u27 Z941 27),(R u37 Z1969 37),Z2907,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,Z2259,(R u96 Z3305 96)⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1484 85),(R Z2486 u80 80),Z3545⟩,⟨(R u110 (R u78 Z704 78) 110),Z1782,Z2768,Z3758⟩,⟨(R Z1010 u28 28),Z2009,(R u121 Z2934 121),Z3901⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u96 Z1225 96),(R u101 Z2313 101),Z3331⟩,⟨⟨(R u78 Z491 78),Z4152,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u96 (R u78 Z1542 78) 96),Z2590,Z3591⟩,⟨(R Z775 u80 80),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2802,Z3784⟩,⟨(R u85 Z1060 85),Z2051,(R u121 Z2977 121),Z3926⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4085,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1296,(R u110 (R u78 Z2371 78) 110),Z3434⟩,⟨(R u27 Z522 27),(R u96 (R Z1656 u80 80) 96),Z2643,Z3653⟩,⟨Z897,(R u37 Z1908 37),(R Z2856 u127 127),Z3827⟩,⟨(R u21 Z1083 21),(R u121 Z2106 121),(R u92 Z3098 92),(R Z3968 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨(R u78 Z291 78),Z4090,(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R Z1314 u28 28) u58 58),(R u110 Z2376 110),Z3446⟩,⟨Z542,(R u37 (R u1 Z1678 1) 37),Z2675,Z3661⟩,⟨Z906,(R u101 Z1934 101),Z2869,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z2217,Z3206⟩,⟨⟨(R Z404 u80 80),(R Z4121 u60 60),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 (R u92 Z1437 92) 96),Z2426,Z3509⟩,⟨(R (R Z591 u28 28) u44 44),Z1758,(R u37 (R u21 Z2719 21) 37),Z3718⟩,⟨(R u27 Z954 27),Z1983,(R u57 Z2923 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4021,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1206 u32 32),(R Z2271 u100 100),(R u96 Z3310 96)⟩,⟨⟨Z462,Z4139,Z462,Z462⟩,Z1507,Z2537,Z3564⟩,⟨(R (R u78 Z718 78) u80 80),Z1810,Z2776,Z3763⟩,⟨(R u92 Z1017 92),(R u36 Z2022 36),(R u121 Z2939 121),Z3909⟩⟩,⟨⟨⟨Z155,Z4042,Z155,Z155⟩,(R u57 (R u27 Z1239 27) 57),(R u110 Z2356 110),Z3341⟩,⟨⟨Z500,Z4158,Z500,Z500⟩,(R u63 (R u27 Z1566 27) 63),Z2607,Z3603⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2812,Z3792⟩,⟨(R u85 Z1066 85),(R Z2059 u100 100),(R u121 Z2982 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u15 15) u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u110 Z2154 110),(R u121 Z3138 121)⟩,⟨⟨Z335,Z4096,Z335,Z335⟩,(R u27 Z1353 27),Z2387,Z3470⟩,⟨Z551,(R u101 (R u65 Z1704 65) 101),Z2682,Z3668⟩,⟨Z927,(R u110 (R u101 Z1939 101) 110),(R Z2883 u64 64),Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),Z2221,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4126,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 (R Z1444 u91 91) 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3515⟩,⟨Z618,Z1765,(R u101 (R u85 Z2745 85) 101),Z3724⟩,⟨Z972,(R u101 Z1988 101),(R u57 Z2927 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1217 96),Z2276,Z3319⟩,⟨⟨Z474,Z4144,Z474,Z474⟩,(R (R Z1526 u14 14) u32 32),Z2560,Z3570⟩,⟨Z765,(R u36 Z1819 36),Z2791,Z3774⟩,⟨(R u92 Z1029 92),(R u36 Z2029 36),(R u121 Z2943 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4046,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u57 (R u27 Z1251 27) 57),(R u110 (R u78 Z2362 78) 110),Z3412⟩,⟨⟨(R u78 Z504 78),(R Z4165 u60 60),(R u78 Z504 78),(R u78 Z504 78)⟩,(R (R Z1605 u91 91) u127 127),(R (R Z2619 u52 52) u59 59),Z3635⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R u63 Z2823 63),Z3817⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),(R u92 Z3087 92),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4100,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u63 Z2399 63),Z3475⟩,⟨Z565,(R u36 Z1725 36),Z2691,Z3689⟩,⟨Z932,(R u37 Z1959 37),Z2899,Z3866⟩⟩,⟨⟨⟨Z87,Z4009,Z87,Z87⟩,(R u85 Z1171 85),Z2253,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4130 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1456 21),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3524⟩,⟨(R u78 Z645 78),(R u36 Z1773 36),Z2765,Z3739⟩,⟨Z989,(R u101 Z1998 101),(R u121 Z2931 121),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1222 96),(R u110 (R u101 Z2304 101) 110),Z3325⟩,⟨⟨(R Z481 u14 14),Z4149,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u96 (R u78 Z1538 78) 96),(R (R Z2567 u52 52) u58 58),Z3577⟩,⟨(R Z772 u80 80),(R (R u36 Z1840 36) u44 44),Z2796,Z3780⟩,⟨(R u21 Z1048 21),Z2045,(R u121 Z2974 121),Z3921⟩⟩,⟨⟨⟨Z178,Z4082,Z178,Z178⟩,(R Z1282 u91 91),(R u110 (R u78 Z2368 78) 110),Z3427⟩,⟨Z516,(R u96 Z1641 96),Z2639,Z3649⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z2839,Z3824⟩,⟨(R u21 Z1079 21),(R u121 Z2093 121),(R u92 Z3094 92),(R Z3963 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2198,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z378,Z4117,Z378,Z378⟩,(R u96 (R u92 Z1431 92) 96),Z2413,Z3500⟩,⟨Z576,Z1729,(R Z2699 u100 100),Z3712⟩,⟨Z943,(R u37 Z1970 37),Z2908,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4013,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,Z2261,(R u96 Z3306 96)⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1490 85),Z2488,Z3546⟩,⟨(R u110 (R u78 Z706 78) 110),Z1785,Z2769,Z3759⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,(R u121 Z2935 121),Z3904⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4037,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u96 Z1226 96),(R u101 Z2316 101),Z3333⟩,⟨⟨(R u78 Z492 78),Z4154,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u78 Z1543 78),Z2591,Z3593⟩,⟨Z776,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2803,Z3786⟩,⟨(R u85 Z1061 85),Z2052,(R u121 Z2978 121),Z3927⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4086,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1305,(R u110 Z2372 110),Z3436⟩,⟨(R u27 Z528 27),Z1659,Z2644,Z3654⟩,⟨Z898,(R u37 Z1911 37),(R Z2858 u127 127),Z3828⟩,⟨(R u21 Z1085 21),Z2112,Z3099,(R Z3970 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
