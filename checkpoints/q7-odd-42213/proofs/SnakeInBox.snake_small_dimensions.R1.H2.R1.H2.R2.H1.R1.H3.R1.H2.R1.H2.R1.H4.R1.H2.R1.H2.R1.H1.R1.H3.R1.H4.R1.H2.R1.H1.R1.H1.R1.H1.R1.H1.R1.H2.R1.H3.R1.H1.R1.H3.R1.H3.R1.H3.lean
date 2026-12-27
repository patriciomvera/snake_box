import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2690538 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719399) (lf 123709085556881) (lf 3227941)) (node (lf 11342520453) (lf 103915996881045) (lf 139103322218709) (lf 9663963152)) (node (lf 86871553228934) (lf 35738356260913) (lf 16175145189) (lf 125355600674856)) (node (lf 1368103) (lf 1695949) (lf 9445818463007429755056) (lf 15033262176))) (node (node (lf 1597587) (lf 62125695688745) (lf 121510599237781) (lf 3326257)) (node (lf 1187857) (lf 4228358203) (lf 6376087639) (lf 98966650126366)) (node (lf 4093861909) (lf 9445602264933595545776) (lf 68727060930637) (lf 131953475846196)) (node (lf 26391030841352) (lf 7315497029) (lf 68727664902236) (lf 16913358972))) (node (node (lf 11074183301) (lf 97318524493969) (lf 1794139) (lf 3211591)) (node (lf 5570224147) (lf 4362575917) (lf 6510313552) (lf 12080930868)) (node (lf 123708011454623) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 1597526)) (node (lf 483373) (lf 7449731143) (lf 8188182590) (lf 483373))) (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 6241869909) (lf 3211615)) (node (lf 3556941829) (lf 1135011022429913260) (lf 59380406698020) (lf 1335398)) (node (lf 55528088969221) (lf 113263053914246) (lf 62129856946225) (lf 123159530176596)) (node (lf 3288703013) (lf 62127843434513) (lf 3260675) (lf 3288703013)))) (node (node (node (lf 286727) (lf 7449468967) (lf 132506252353681) (lf 3227943)) (node (lf 1140957189) (lf 103366241058964) (lf 1135030266232520908) (lf 13087408144)) (node (lf 1476558856) (lf 4362567728) (lf 131957033566376) (lf 131952670539816)) (node (lf 10847144907794593103878) (lf 1695939) (lf 811091) (lf 15301656676))) (node (node (lf 1409359877) (lf 26941055115281) (lf 118761551593620) (lf 3326269)) (node (lf 360314359609655304) (lf 12685107355) (lf 6376054815) (lf 116558836432926)) (node (lf 50581561573388) (lf 9445602263833815416992) (lf 110016382146554406048989228) (lf 116561118134336)) (node (lf 128104984289447) (lf 14832771277) (lf 563017030879117372) (lf 128104984289447))) (node (node (lf 1105927) (lf 132503030849681) (lf 6241869851) (lf 3162443)) (node (lf 84672462880915) (lf 68723570810925) (lf 9445746397716005191888) (lf 1597475)) (node (lf 1335331) (lf 15369674949) (lf 62129856897071) (lf 15302418532)) (node (lf 10994736881380318609442) (lf 4058707078566841466894) (lf 141304224686273) (lf 10994736881380318609442))) (node (node (lf 7305658333200028598407) (lf 3959840787) (lf 6510321749) (lf 3178861)) (node (lf 98966046916740) (lf 4362592287) (lf 130307497435301) (lf 1925283)) (node (lf 88255274378863047984037892) (lf 14564237449) (lf 62129789829168) (lf 15772319828)) (node (lf 7315234853) (lf 62128917192721) (lf 3178761) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 16040468655) (lf 6107619411) (lf 3162411)) (node (lf 87420906365063) (lf 1368215) (lf 6510338139) (lf 125353990062096)) (node (lf 6107160603) (lf 141300197744817) (lf 876643) (lf 13087703092)) (node (lf 783718705347707014) (lf 1925339) (lf 1024123) (lf 138553766936676))) (node (node (lf 2483200005) (lf 62125695672337) (lf 47834326425623) (lf 3326271)) (node (lf 7674566190327676371080) (lf 4362575931) (lf 123710025097375) (lf 10604036126)) (node (lf 7010483411371519295630) (lf 680003) (lf 132507057823949) (lf 12885737536)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 140754468831420) (lf 6789194545579406164104))) (node (node (lf 2617368583) (lf 132504104607917) (lf 14967087323) (lf 3293515)) (node (lf 5704425491) (lf 106115557187765) (lf 9445746397715736690848) (lf 14228414548)) (node (lf 811043) (lf 125908377182341) (lf 7449927727) (lf 1925187)) (node (lf 1925293) (lf 14966972615) (lf 141304157569216) (lf 1925293))) (node (node (lf 1140924421) (lf 29140480991253) (lf 68725718556749) (lf 3211631)) (node (lf 5838659603) (lf 12953575611) (lf 129757741613220) (lf 16912769148)) (node (lf 99517145063557) (lf 1044949476048404616) (lf 141303419347121) (lf 15301640278)) (node (lf 15906250925) (lf 16174948559) (lf 3326221) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 50583239802948) (lf 3309867)) (node (lf 113811198697607) (lf 12953526441) (lf 53332690001951) (lf 138548129792016)) (node (lf 102265185853586) (lf 141300197728433) (lf 1941613) (lf 125356405981236)) (node (lf 26940786663433) (lf 6241787981) (lf 1007675) (lf 16912449638))) (node (node (lf 10000343173) (lf 62126769446929) (lf 47834259308566) (lf 3227973)) (node (lf 7674638256168252833928) (lf 8389107771) (lf 53332690051153) (lf 138549069316126)) (node (lf 8191210140627843072142) (lf 1613893) (lf 139104127590573) (lf 138551351017536)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 8255299647) (lf 8560118009301034123400))) (node (node (lf 10134560903) (lf 132503030800529) (lf 53332555817045) (lf 3244369)) (node (lf 696341) (lf 139101174472885) (lf 1876069) (lf 15033720928)) (node (lf 29140078370853) (lf 56630687883271) (lf 131957436268718) (lf 16107724912)) (node (lf 1532067) (lf 16040714383) (lf 3187075) (lf 1532067))) (node (node (lf 9731907719) (lf 29140413874196) (lf 123709890978005) (lf 3252619)) (node (lf 47830836371475) (lf 106115691307167) (lf 60480052543558) (lf 13087604776)) (node (lf 125906229436549) (lf 630851) (lf 9445818464107210014896) (lf 16107044950)) (node (lf 12684992653) (lf 132505178595473) (lf 3277083) (lf 12684992653))))) (node (node (node (node (lf 155653) (lf 4228259887) (lf 16175079633) (lf 3309861)) (node (lf 11342585993) (lf 103366442524836) (lf 139103322218701) (lf 10939924496)) (node (lf 1543675913) (lf 35738289143856) (lf 132506789388457) (lf 11275124776)) (node (lf 56628003282983) (lf 1679555) (lf 1007715) (lf 15772418144))) (node (node (lf 873787397950718084) (lf 62126769446959) (lf 121510330671253) (lf 3227955)) (node (lf 26939175837705) (lf 4094124083) (lf 52232909938719) (lf 105563719991326)) (node (lf 32987093827596) (lf 9445602264933595545760) (lf 68727060930605) (lf 138550545711156)) (node (lf 26391030824968) (lf 7315628109) (lf 68727664902204) (lf 138554572243056))) (node (node (lf 13221666949) (lf 132503030849705) (lf 6376104027) (lf 3227975)) (node (lf 10134659219) (lf 68723839311917) (lf 141302345490649) (lf 12885426211)) (node (lf 123708011454609) (lf 14295867589) (lf 1957999) (lf 15033172035)) (node (lf 385059) (lf 5302181903) (lf 8188051518) (lf 385059))) (node (node (lf 11208417415) (lf 8855301943827497320592) (lf 8389369947) (lf 3318163)) (node (lf 5704687637) (lf 1564735) (lf 55531914428452) (lf 876579)) (node (lf 55528894341157) (lf 15637995657) (lf 62129856716849) (lf 125358553464916)) (node (lf 4094042157) (lf 62128917192781) (lf 3293443) (lf 4094042157)))) (node (node (node (lf 548871) (lf 7449600047) (lf 5839167571) (lf 3260711)) (node (lf 5167521805) (lf 846777897163456660) (lf 1135028616763703500) (lf 116557896908816)) (node (lf 180232) (lf 106115691421873) (lf 1925227) (lf 138549740404776)) (node (lf 11745435815) (lf 1794255) (lf 811059) (lf 15301697636))) (node (node (lf 2483101701) (lf 62125695672361) (lf 120960574849172) (lf 3211583)) (node (lf 97316511015049) (lf 104466222637210) (lf 6375989279) (lf 10603905054)) (node (lf 1302559) (lf 1597507) (lf 110016824881924623630434348) (lf 12885606464)) (node (lf 97318121808009) (lf 15906513101) (lf 68726725247036) (lf 97318121808009))) (node (node (lf 1543577607) (lf 106114751766697) (lf 6376087635) (lf 3195211)) (node (lf 1220629) (lf 8389107765) (lf 8302034753247350751392) (lf 1335363)) (node (lf 303139) (lf 14295801989) (lf 7584211023) (lf 835651)) (node (lf 1433773) (lf 14966989007) (lf 141304224555201) (lf 1433773))) (node (node (lf 1122313) (lf 11289668610479358230546) (lf 68725987057741) (lf 3195245)) (node (lf 116558232961156) (lf 4228341791) (lf 129757943210180) (lf 16107044899)) (node (lf 88255274414894044026257412) (lf 14564335753) (lf 62129789599792) (lf 131955623329876)) (node (lf 7315365933) (lf 12396644407632502292496) (lf 3211529) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 5839151123) (lf 3195179)) (node (lf 96217938927759) (lf 104465954029718) (lf 53332690034719) (lf 9664512016)) (node (lf 6107127827) (lf 106115557171377) (lf 1007723) (lf 116560312827956)) (node (lf 1384489) (lf 1053962173398220994) (lf 8389615707) (lf 876646))) (node (node (lf 4630683653) (lf 35737416572945) (lf 52232641372183) (lf 3350935)) (node (lf 7674638247921714299016) (lf 68723839311931) (lf 123160269373646) (lf 10604077086)) (node (lf 8191075032088930599054) (lf 811075) (lf 132507057823917) (lf 12885778496)) (node (lf 8560118009301034123428) (lf 14832738445) (lf 140754468700348) (lf 8560118009301034123428))) (node (node (lf 2617434119) (lf 132503030833297) (lf 14967070875) (lf 3342667)) (node (lf 3556941843) (lf 139101174472891) (lf 9445746396616225063072) (lf 704547)) (node (lf 1351843) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 1597547)) (node (lf 1433763) (lf 16040714439) (lf 141304157438144) (lf 1433763))) (node (node (lf 2751537157) (lf 33538661720085) (lf 6241820749) (lf 3244399)) (node (lf 2080563207) (lf 106115691405471) (lf 1062977070777794724) (lf 98967321215016)) (node (lf 125906229469349) (lf 1044953874094915720) (lf 132507057660081) (lf 835670)) (node (lf 12684992677) (lf 14027448465) (lf 3162391) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 8781505959783715618958) (lf 50583239802900) (lf 3326251)) (node (lf 927828394321764486) (lf 106115288703145) (lf 6510338127) (lf 10603487262)) (node (lf 119857371898002) (lf 106115288670369) (lf 68727060930661) (lf 12080431156)) (node (lf 26940786647049) (lf 7315529805) (lf 2072701) (lf 16107044971))) (node (node (lf 11074084997) (lf 91882494582086001678942224) (lf 51682885550102) (lf 3293509)) (node (lf 1204243) (lf 35738221977645) (lf 53332622934096) (lf 11274616867)) (node (lf 8191210140077751713934) (lf 55531042086981) (lf 139104127393965) (lf 14227767363)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 8255168575) (lf 8560118009301034107016))) (node (node (lf 11208302727) (lf 132504104607889) (lf 68725987057755) (lf 3260753)) (node (lf 3556941829) (lf 139101174472877) (lf 59930162520133) (lf 15301640227)) (node (lf 55528357437477) (lf 12027664488512300269574) (lf 131407344681134) (lf 16912449603)) (node (lf 1925307) (lf 8781650092566125265038) (lf 3195139) (lf 1925307))) (node (node (lf 11342520455) (lf 32988905898004) (lf 139103322218715) (lf 3187075)) (node (lf 10256777031044682629126) (lf 12819325087) (lf 60480052543526) (lf 116559507521576)) (node (lf 6641602578041397330052) (lf 745551) (lf 8892402629997261095088) (lf 16912449622)) (node (lf 15906349229) (lf 15101206733) (lf 3293467) (lf 15906349229))))) (node (node (node (node (lf 286725) (lf 7449485359) (lf 15101206673) (lf 3326245)) (node (lf 756683911430455428) (lf 103366442524820) (lf 139103053717709) (lf 92368640737296)) (node (lf 1476558856) (lf 4362584124) (lf 15638241449) (lf 11275165736)) (node (lf 56627600613383) (lf 1794253) (lf 1007699) (lf 131956428636256))) (node (node (lf 1089541) (lf 62125695688721) (lf 120960776315076) (lf 3277107)) (node (lf 44533509398537) (lf 8254890043) (lf 6376087583) (lf 10603749406)) (node (lf 50579279872012) (lf 9445602264933595480224) (lf 68726792429645) (lf 12885450816)) (node (lf 97318121824421) (lf 6241755149) (lf 68727664771132) (lf 97318121824421))) (node (node (lf 13221798021) (lf 106114751783057) (lf 6241869907) (lf 3293511)) (node (lf 10403094675) (lf 8389140541) (lf 123709890961569) (lf 12886237248)) (node (lf 105563922088080) (lf 15369609413) (lf 7584211047) (lf 15033983072)) (node (lf 876591) (lf 7449862223) (lf 7382745150) (lf 876591))) (node (node (lf 13355901063) (lf 3959857203) (lf 53332555767885) (lf 3309923)) (node (lf 117110136283283) (lf 4362592315) (lf 59380406452260) (lf 1925155)) (node (lf 55528894275589) (lf 14564335813) (lf 62129722499121) (lf 14227914836)) (node (lf 7315267629) (lf 53331750395921) (lf 3326211) (lf 7315267629)))) (node (node (node (lf 548883) (lf 11879702695) (lf 6107603027) (lf 3309863)) (node (lf 9887797121270329483268) (lf 12819161239) (lf 1826911) (lf 9664380944)) (node (lf 163848) (lf 106115691421857) (lf 893035) (lf 105565196386356)) (node (lf 11342766215) (lf 1925327) (lf 679987) (lf 15772450916))) (node (node (lf 4630585349) (lf 35737416605713) (lf 990910679573102740) (lf 3277119)) (node (lf 97317584773257) (lf 1548349) (lf 105784551419033653416149022) (lf 123155906297886)) (node (lf 52231030431767) (lf 565315) (lf 110016824868412175078228012) (lf 123158187999296)) (node (lf 128104984289445) (lf 14832738501) (lf 139104127525053) (lf 128104984289445))) (node (node (lf 2617319431) (lf 132503030833321) (lf 6376087579) (lf 3244363)) (node (lf 172051) (lf 8389107757) (lf 9445746397716005191840) (lf 1597603)) (node (lf 319523) (lf 15369543813) (lf 7584210991) (lf 1597542)) (node (lf 1417379) (lf 16040730831) (lf 141303419248833) (lf 1417379))) (node (node (lf 1140924423) (lf 1482805) (lf 6510321741) (lf 3309933)) (node (lf 1237015) (lf 4228243487) (lf 129757943210148) (lf 16107462768)) (node (lf 99517413531813) (lf 1044953874766020804) (lf 62129655382064) (lf 138552693194836)) (node (lf 11879686309) (lf 12396716465226540220432) (lf 3326217) (lf 11879686309)))) (node (node (node (lf 1335429) (lf 16040452263) (lf 1744981) (lf 3244331)) (node (lf 113810124972175) (lf 12953526453) (lf 53332690001999) (lf 15771762704)) (node (lf 10404369013426501148690) (lf 106115557171361) (lf 1941739) (lf 12080300084)) (node (lf 26940786663461) (lf 1679437) (lf 8389615675) (lf 1925222))) (node (node (lf 4630814725) (lf 62126769446953) (lf 51682885648454) (lf 3178821)) (node (lf 7674638256168252850316) (lf 4094124085) (lf 122610177917086) (lf 15771877406)) (node (lf 8191210140627843104918) (lf 1614019) (lf 139104396091565) (lf 15772155968)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 139104060407996) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 106114751733905) (lf 122060556427418) (lf 3178833)) (node (lf 172037) (lf 139100906021045) (lf 6913040483) (lf 1335382)) (node (lf 1368227) (lf 1630279) (lf 132507191861423) (lf 1925315)) (node (lf 1532079) (lf 16040845519) (lf 141303352131776) (lf 1532079))) (node (node (lf 2751602697) (lf 32988906012708) (lf 8389369941) (lf 3285391)) (node (lf 5838725143) (lf 12953575599) (lf 61029808365639) (lf 105564391079976)) (node (lf 125905424130181) (lf 1044953874766020744) (lf 141303419314353) (lf 876630)) (node (lf 11611185293) (lf 132506252353743) (lf 3277079) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 1450033) (lf 46734747664404) (lf 3178801)) (node (lf 927837190414786694) (lf 105565532881064) (lf 53332689936415) (lf 10940039198)) (node (lf 119859250970779) (lf 141300197695665) (lf 62129722662989) (lf 12080472116)) (node (lf 26391030841380) (lf 5436448781) (lf 68727732019293) (lf 16108052592))) (node (node (lf 10000375941) (lf 91882494649641645491191824) (lf 15101272277) (lf 3342661)) (node (lf 1543675923) (lf 4362575925) (lf 6510329948) (lf 11275624488)) (node (lf 106113677910161) (lf 55531042021381) (lf 8855504637150434525356) (lf 14228676692)) (node (lf 385069) (lf 7449747535) (lf 7449862207) (lf 385069))) (node (node (lf 13355786375) (lf 7084346957107568115856) (lf 6510321755) (lf 3293521)) (node (lf 5704425477) (lf 139100905971885) (lf 59930162274341) (lf 15302156388)) (node (lf 29139809902597) (lf 12027736546106338197510) (lf 1974385) (lf 16913031292)) (node (lf 1053944579064430754) (lf 1712209) (lf 3227907) (lf 1053944579064430754))) (node (node (lf 92918464454789) (lf 103916265447573) (lf 139103053766869) (lf 3219847)) (node (lf 10671546515) (lf 12819226783) (lf 56631426072614) (lf 11274993704)) (node (lf 8412490009117514285188) (lf 745539) (lf 9445818464107209818288) (lf 125359358771296)) (node (lf 15906218125) (lf 16174948557) (lf 3178789) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 4228243495) (lf 16174948497) (lf 3211559)) (node (lf 1155085) (lf 101167217803412) (lf 1008927827197329612) (lf 98965710602256)) (node (lf 180244) (lf 4362584112) (lf 16175145129) (lf 15771959336)) (node (lf 10846892702916925472774) (lf 1925325) (lf 1007667) (lf 138553498501216))) (node (node (lf 872488965) (lf 35737416605737) (lf 120960776315028) (lf 3309875)) (node (lf 360314359609671688) (lf 4228341811) (lf 6376054863) (lf 13087522846)) (node (lf 50581561622548) (lf 9445602264933327044768) (lf 68726792429613) (lf 13087801408)) (node (lf 97318121824393) (lf 3984911095072614285324) (lf 563017030879117372) (lf 97318121824393))) (node (node (lf 7231862348606289805445) (lf 132504104607919) (lf 8255152219) (lf 3342663)) (node (lf 10403111059) (lf 4094074925) (lf 123709890896033) (lf 548899)) (node (lf 123156108132496) (lf 13758931077) (lf 62129856897103) (lf 15301640259)) (node (lf 876603) (lf 7449731087) (lf 141304224686305) (lf 876603))) (node (node (lf 13356032135) (lf 3557187603) (lf 68725987057749) (lf 3342691)) (node (lf 117110136283269) (lf 4362592303) (lf 130307766132901) (lf 1335403)) (node (lf 88253503491431971867082756) (lf 15638143173) (lf 62129789829200) (lf 14227955796)) (node (lf 4094009381) (lf 62127843418129) (lf 3350935) (lf 4094009381)))) (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 5704933395) (lf 3326247)) (node (lf 112161729912964) (lf 1564823) (lf 53332690034775) (lf 123154966773776)) (node (lf 3959676955) (lf 106115691323553) (lf 909419) (lf 12080144436)) (node (lf 11745419399) (lf 1794243) (lf 67076786634802) (lf 131956697071716))) (node (node (lf 1409392645) (lf 62126769446957) (lf 52232641470535) (lf 3309887)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 123710025195679) (lf 125354929586206)) (node (lf 88521357615255) (lf 581699) (lf 139104396091621) (lf 125357211287616)) (node (lf 128105521225897) (lf 15906480325) (lf 140754468831452) (lf 128105521225897))) (node (node (lf 4764803079) (lf 106114751766673) (lf 4501428942933745877018) (lf 3260747)) (node (lf 3556941843) (lf 95509714830349899919687724) (lf 9445746397716005126304) (lf 14227767331)) (node (lf 417827) (lf 125908377247941) (lf 7449927759) (lf 876611)) (node (lf 1532077) (lf 14027448463) (lf 141304157569248) (lf 1532077))) (node (node (lf 2751537159) (lf 33538661834789) (lf 8389402717) (lf 3342701)) (node (lf 2080563219) (lf 11732417495893935505438) (lf 127558718357668) (lf 16912449571)) (node (lf 95119098552453) (lf 972891882010476680) (lf 132507057856689) (lf 15033172054)) (node (lf 11879686285) (lf 15101206735) (lf 3195149) (lf 11879686285)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 51132995510293) (lf 3260715)) (node (lf 113811198713999) (lf 12416622761) (lf 6510338135) (lf 131951059927056)) (node (lf 102815008776339) (lf 106115557105825) (lf 1958123) (lf 123157382692916)) (node (lf 22542605918217) (lf 5436448837) (lf 1007707) (lf 16107044966))) (node (node (lf 9463472261) (lf 62125695639569) (lf 51682885648406) (lf 3195205)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 1843297) (lf 131951999451166)) (node (lf 8191210140627843104910) (lf 1630403) (lf 139104127590605) (lf 131954281152576)) (node (lf 8560118005452542083208) (lf 1695823) (lf 1153060608667254972) (lf 8560118005452542083208))) (node (node (lf 4765048839) (lf 132504104607913) (lf 1810525) (lf 3211601)) (node (lf 434197) (lf 106115557138605) (lf 106993846205060452603936802) (lf 15033172003)) (node (lf 1351717) (lf 56630687948871) (lf 131957436268750) (lf 16107044931)) (node (lf 1925295) (lf 14966972559) (lf 3162371) (lf 1925295))) (node (node (lf 9740061023700435124228) (lf 32988906012692) (lf 8389369933) (lf 3342703)) (node (lf 5838659591) (lf 12953575583) (lf 61029808136231) (lf 11274838056)) (node (lf 125906229502117) (lf 1044953874766004360) (lf 9445818464107210014928) (lf 1925206)) (node (lf 15906218149) (lf 123709085573265) (lf 3326231) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 50583239688212) (lf 3211569)) (node (lf 927837191354310790) (lf 1531963) (lf 6510338079) (lf 92369580261406)) (node (lf 119859250946194) (lf 7121298999747529801888) (lf 62129722662957) (lf 15772057652)) (node (lf 22542538801160) (lf 6241755205) (lf 68726792364093) (lf 16912449643))) (node (node (lf 11074117765) (lf 106114751783081) (lf 15034163412) (lf 3162439)) (node (lf 1812127763) (lf 68723839311925) (lf 6510329936) (lf 12080021539)) (node (lf 123705863954577) (lf 11953868503918561476612) (lf 9298240007368015970476) (lf 704579)) (node (lf 368675) (lf 6375989319) (lf 8188182622) (lf 368675))) (node (node (lf 10134610055) (lf 8855301943827497320616) (lf 68725718605909) (lf 3342673)) (node (lf 5704687637) (lf 1135012671898730668) (lf 59380406698052) (lf 835619)) (node (lf 55528894308389) (lf 13893165191) (lf 62129856946257) (lf 14227783764)) (node (lf 1417261) (lf 62128917192783) (lf 3252619) (lf 1417261))) (node (node (lf 9731907717) (lf 101716973625493) (lf 123709890928845) (lf 86871082516496)) (node (lf 10671546503) (lf 1581121) (lf 60480052314150) (lf 123156577386536)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 15033221216)) (node (lf 1433647) (lf 132506252353741) (lf 3195173) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da3d2c5910b85 0x16142e147a78816 0x1eae24c843a8f53 0x17023d6c0df04ed) (w 0x12bc1c947af8a8a 0x163421b47b18962 0x1ed6205841a8f67 0x10a23dbc5910b49)) (q (w 0x9da3dcc0e70696 0x3d43d547bb81ae 0x182e33a860a8f57 0x1dac3b6852f0ec5) (w 0x1ce40a086b88f7b 0xbe40ee47bf8f0e 0x135427c42f985e6 0x1f0e33e864a8f83))) (q (q (w 0x1f1637a85050e5d 0x16fa3e3c52f09d5 0x16142df47c98b22 0x10923e6c4350f97) (w 0x102c20e47cf8686 0x1f4e2c885c08fa3 0x5b40b9878d03b9 0x92c0ee47d582a6)) (q (w 0x1f5e12b83288497 0x1f6622b85190b69 0x19423edc5870b7d 0x7241bf86190cc6) (w 0x1f7e07282848fbb 0xf0e1e183c70f99 0x16ca1e3c2570641 0xab42d947cd85b2)))) (q (q (q (w 0x49409184570fc3 0x7242f3861a8fc7 0xbdc0c682928c37 0x1f9e2c584e28fcb) (w 0x17123f4c497097d 0x179c2fb47eb8a8a 0x1fb60f681dc8bef 0x6da3f7c18b0525)) (q (w 0x16da3f8c15302aa 0x165c2e147f38a32 0x1fde29785768feb 0x7223fcc5870b85) (w 0xf4c2ad46198c32 0xebe1d785768ff7 0x1ff629a824d0b01 0x1a9e34e86a70045))) (q (q (w 0x1ffe28382570371 0x11bc400c2cb0b49 0x20160af827a9007 0xdda403c21d0611) (w 0x168a404c3dd00d6 0x114c259480b8b22 0x20361a484ee88a7 0x19c2407c4970869)) (q (w 0x154c408c37f0f86 0x20560ab819c9027 0x177240bc2e9060d 0x3c30a88198cf2) (w 0x13bc0fb853e9037 0xb740ee453f89d6 0x207e22b842a903b 0x193240ec2d51039))))) (q (q (q (q (w 0x20661bf800f1032 0x1382410c6790c99 0xab42d148238b06 0x209e23484c0904b) (w 0x1792414c15f09c5 0x162426f45e58bce 0x125c25e45e78832 0x20b60af819c9057)) (q (w 0x1072417c5910b41 0x38c20d48318b12 0x139241ac4691067 0x7c42bb483782be) (w 0x20e62bb85410afe 0x12f241dc5230b45 0xfa425f483d88de 0x177c2ee800e907f))) (q (q (w 0x9e42c6841a8bbb 0x21062c888008bbf 0x1aaa421c0750215 0x19da422c497093e) (w 0x3b408348478c36 0x212e1d085a09093 0xc12426c21d060d 0x206c0e4484f858a)) (q (w 0x214606c810c9037 0x722429c0df0bbd 0x16142d046158c2a 0x160c26f48558836) (w 0x1936326837e90af 0x169242cc2d103b9 0x1ac086485b8b0a 0x7ce0f9828490bb)))) (q (q (q (w 0x12f242fc0df04f1 0x175c007486188d2 0x11a420f45d78bb2 0x218e06f810c8bb3) (w 0x41a432c4690835 0x11a43da486781b2 0xc7a435c0d910d3 0x32c083486d827a)) (q (w 0xc22438c0ed10df 0x21d62d98873855a 0x82c2a982e5108d 0x432423c5bf0b86) (w 0x11bc415487781ae 0x21ee23785a090f3 0x169243ec0db0219 0x1634407487f8b0e))) (q (q (w 0x200e2c888029103 0x1bf2441c2350611 0x16442d34885892e 0x4ce06281328b4f) (w 0x1682443c49f1079 0xb242d148898a36 0x1f0c330488b8a46 0x8cc18447c386fe)) (q (w 0x216616b8858911b 0x10b2447c54d0b7d 0x14642b448918672 0x225616283089127) (w 0x225e25482e90b85 0x9e444cc58b09c1 0x227623a87b49137 0x162427c489f81c6)))))) (q (q (q (q (q (w 0x2162451c4391143 0x22961938323048a 0x16c2453c0d91139 0x11d420d41f183e2) (w 0x22ae04980b69153 0x1f72456c5450b7d 0x402087c10f0222 0x1682009c0130022)) (q (w 0x22c626f88af8b06 0x22ce16c87a110b1 0x13ea45ac0f50d51 0x19f431b48b789aa) (w 0xa0a45cc6570c6f 0x1f7245dc1cf02fa 0x1eda45ec54f0aa2 0x151427d48bf88ea))) (q (q (w 0x230e2a284f89183 0x13e2462c5450ad1 0xfec26948c78b06 0x16a2465c4831193) (w 0x1ec435045a98a4e 0xbe23d8c7110e3e 0x2336191832904a2 0x22fa2d4c2cd0b51)) (q (w 0x146c2d148cf8596 0x1dec25486b891a3 0xbe4106832691a7 0xbe246ac2d710b2) (w 0x235e1918329049e 0x91446cc0930435 0xb5c42c88d505f2 0x9440ee48d591ae)))) (q (q (q (w 0xc8c19482f105ea 0x237617881dc91b7 0xa2a46fc33909c5 0x16c2470c0390076) (w 0x15143b248e38a5e 0x12a43d248e58ed6 0x1fb610787ec91cf 0x15fa474c4a90f4d)) (q (w 0x3a475c5010806 0x91c42c45e58bca 0xc9c17a885891db 0x5e414348ef8652) (w 0x7ce0f9828691e3 0x23ce0c082e30525 0x23d611a82330d2d 0x13f247bc2c5117d))) (q (q (w 0x164444b48f989aa 0x23f615688be91f7 0x5f21edc09507b5 0x23fe14384290692) (w 0x24063c782370d21 0x240e0a082f9064d 0x772482c481084d 0xa4a483c2db05a6)) (q (w 0xb143cc490985ee 0xdfc41086389217 0x23b446d48218682 0x94419448db91de) (w 0xb6414248ed85ae 0xfc0fa817c91df 0x145c2ad41f582a6 0x155e28b85568ab7))))) (q (q (q (q (w 0x15621b0c33706c1 0xcd41a945598a2e 0x6460aa819086a7 0x150229ec5150a79) (w 0x54c0be45418a2a 0x5ee0a9817a82fb 0x1fea0bfc15302fd 0x54c3f647fb8a2e)) (q (w 0x14b6286852c8fdb 0x14a2295c50d0a55 0x5340c345298a1a 0x6260a68188830f) (w 0xd02135c14f04d5 0xcbc1ad4341865a 0xd76197835c86b7 0xcfa0b3c14b02cd))) (q (q (w 0x143c2a9433f865a 0x135e28884d68aa7 0x5aa0b4c14b02d1 0x3fc3f2416b8296) (w 0x7c616e81f08fcb 0x235a45dc1d91175 0x129c1e148d7827a 0x22f628788bc8787)) (q (w 0x3a46ac13d11a9 0x176c00745e38bc6 0x3e2f0800e8bb7 0x7222f0c6110391) (w 0x185c0e446118c26 0x184e311826a8393 0x9aa30bc62504d5 0x19241bf426b8c4e)))) (q (q (q (w 0x1896325837e8c47 0xdfa313c64f06fd 0x194c1bf46498ca2 0x192e33384d686ff) (w 0x17ca26bc66509ad 0x19ec31f45f38cf6 0x178633d85e08c7f 0x17ba311c67b0c45)) (q (w 0x19f42ff45ef8cfa 0x193e33e866a8bff 0x18422edc67d0bb5 0x19f431246118cfa) (w 0x180633c86008c4b 0x18e2304c6790c11 0x19e432146398cf2 0x184e33c86128c87))) (q (q (w 0x3a328c6750cb5 0x19d40e4400f8cea 0x189e33a86268393 0x18ea2fdc6630bf5) (w 0x198c322463b8cc6 0x194e331865c8c8b 0x19222f1c6630bc5 0x18cc31846498cc6)) (q (w 0x181631986048c63 0x17b2307c6330c1d 0x18cc31445ed8c66 0x17c631985f08c53) (w 0x8a310c6330c41 0xe2401146338eaa 0xcd619a80228713 0x8a32dc6c90045))))))) (q (q (q (q (q (q (w 0xcac011465d8ea6 0xcde19b80228657 0x8a1c1c3830045 0x1be4011438f871e) (w 0x19963a480228cc7 0x8a333c73d0045 0x1d74011466b8e4e 0x19e63ac80228ceb)) (q (w 0x8a33dc7410045 0x1d14011467d8e9a 0x1be638880228d93 0xe4a011c6890045) (w 0x1b341c940218042 0x5e00b83928d13 0x1a2200ec01d0725 0x1ba431943938dd2))) (q (q (w 0x196e0a4865a8c67 0xcaa32ec6e70cb9 0xa643f2432b8d96 0x192e0a8864a8d13) (w 0x198a26bc15109ad 0x1b7433246638d7a 0x199e36886668ccb 0x19d2335c6c50cd5)) (q (w 0x1bb433c46758de2 0x19ee36a867a8cf3 0x1b2233ec6e10cf9 0x1b0437c46c98db2) (w 0x8e34180228d9b 0x9d2341c15f1135 0x206a374c15f0fce 0x57437cc26704ca)))) (q (q (q (w 0xdda388c27b04ee 0x1c9e20185010692 0x9d239ec2bd0611 0x7ec2d947419132) (w 0xba418247458a7a 0x7941d087dc8e93 0x1d3627084e30a1a 0x1d4e39085450e35)) (q (w 0xa1a3aac239060d 0x1d142d7475982e2 0x8dc03a81a28e8b 0x1f960af82748ebb) (w 0xc8c122824f11b9 0xbd419347e78652 0x1f9c48382451133 0x226e22b84bc8fcf))) (q (q (w 0x1f92486c3390855 0xa0a487c8d10b0e 0x22ee45d89118082 0xc8c0f8820f03ba) (w 0xcfa477c8ef0652 0x188c0b089138c6a 0x245e27084df122b 0x2062457c8af09c1)) (q (w 0x130248cc40f081a 0x7dc29e491b87c6 0x247e0378918923b 0x16cc14183b11239) (w 0x61440d43b18b62 0xb64477481b8306 0x247617f85d491df 0x77245dc8bb0509))))) (q (q (q (q (w 0xc7a127c24f048a 0x208c2e0492185c6 0x1714175861a9247 0x11741ef856306fe) (w 0x127c25e84bf08da 0x1fd624887f4924b 0x249e1ef83e306fd 0x432494c51d0acd)) (q (w 0x1f642b6492b81aa 0x124c25e47d98982 0x143428785688927 0x5340a5819c925b) (w 0xcb406c841c925f 0x1abc09e86909263 0x3ec00785f48d23 0x247a49ac0531267))) (q (q (w 0x364086841b00e6 0x19b4296491f88d2 0x34408349378c92 0xf7c1f1891e9273) (w 0x136e26d858e923f 0x24ee0c088490525 0x24b439f891f0fb1 0x12f248fc75f125e)) (q (w 0x24fe22c893d8922 0x1fca4a0c4570b65 0x250e260856d08ae 0x41a4a2c4590925) (w 0xa0a4a3c0d101de 0x55c1444949852a 0x119448d494b8196 0x24f622e893c929b)))) (q (q (q (w 0x35449a494f924e 0x43408581a1019a 0x13840b0833e926b 0x254e2c1895189be) (w 0x186a4aac0cd0249 0x48c15082cf05ce 0xb3e2f88629011a 0x6f417782c10611)) (q (w 0x41c05f82cf0382 0x1cc03785e5019a 0x706318892f126a 0xf74210842306ed) (w 0x1ac3ec85b50a12 0x1040be81a303ee 0x64c141828502ae 0x249a167c91f0aba))) (q (q (w 0xf8c1f4893d0382 0x12dc2ea88171286 0x24b42cd855d04da 0xa5439583070e7e) (w 0x12143e741c1859e 0x108624f84be859f 0x230a314c0cd0bc5 0x84335491f89aa)) (q (w 0x1caa49ac017003a 0x70416c82ad0612 0x250e2cc82ee8383 0xa5418f49578c62) (w 0x25624adc2f712b3 0x12fc2b185c505c6 0xbac2e14959843a 0x1bc079810a92bb)))))) (q (q (q (q (q (w 0x54427086da92bf 0x127c4ac49618296 0x1cac10e895b0d56 0x55c1414959846a) (w 0xccc3a384e3052a 0x25640e04963865a 0x4f449286aa92b3 0x1cfc3ba872b0d1a)) (q (w 0x8d411b89590da6 0x24960e0822b0442 0x8d449282d90e55 0x127c43041c18382) (w 0x2566233882e924b 0x1d6c4b2c51b09bd 0x259e19683330e8e 0x143428985a30f3d))) (q (q (w 0x25ae2c888d092d3 0x164c152861b124d 0xa962d585a10982 0x21ec2c18593122d) (w 0x146c2b683df07c6 0x25b628985a0922f 0x159426042a5854a 0xcfa152c46f054a)) (q (w 0x25be0d184e500e6 0x169248bc92d122d 0x25ce15c89718b2a 0xa924bac523105d) (w 0xa9636982210456 0x146c1528959122d 0x7044b387710ef6 0xa9628d882e8383)))) (q (q (q (w 0x245e2a4818309f5 0x256610182050b81 0x25de198832d0831 0x25e610182050b89) (w 0x67a4bdc0cb0219 0x25f6037810b00a6 0x187a428c07510a1 0xe6c11e852b0c9e)) (q (w 0x19a4295497f83ca 0x7941cd89818c46 0x14344c049838a1a 0x18724c2c1e51303) (w 0x195230ec23d0bc2 0x261e1f686558c46 0x25424c4c79b0eae 0x195c31b86250666))) (q (q (w 0x794295498b87da 0xcfc2f2863c931b 0xa124c7c32d0066 0x264e0658991852a) (w 0x26344c5851112a1 0xfb432b86370c9e 0x193e17e88d88c6f 0x185246cc51109c1)) (q (w 0x17024c5c2a70c26 0x18841bf49958aa6 0x78c2868525047a 0x124424d85a112b2) (w 0x163a11ec5910f6e 0x1d3c199861d0546 0x25640f183310d8e 0x8f62c887b7047a))))) (q (q (q (q (w 0x261c151c50d12d9 0x149424884c10776 0x163a310c5910b42 0x3419986150c26) (w 0x188415983310d8e 0x16444ac82a3047a 0x1f7211ec7b703c6 0x17d407d80090572)) (q (w 0x1c922fac0bd0c4e 0x43408585f512c6 0x9b411e80750466 0x127c26083bb0546) (w 0x78c15689590922 0x16442d085250f6e 0x78c2d5423d8382 0x149419d85e68beb))) (q (q (w 0x258e15989708c43 0x17bc2ed808d12a9 0x1cc03783ed0cae 0x14941cb88b08bdf) (w 0x22e645c83ec9163 0x22da4aac05509f9 0x4324b6c2050402 0x13824b8c07301ba)) (q (w 0xcec48c499789aa 0x26664bb841b083e 0xefc4cdc3c509f1 0x267e16c8990933b) (w 0x25524d0c04102f9 0xcc271495580a6 0xe5c19f49a382c2 0x269e26a84de934b)))) (q (q (q (w 0x26a614a82d90505 0x26ae1cf83a309c9 0x26b632680cd0bb9 0x1d6c3ab85c90e49) (w 0x254420b84de935f 0x26c61d1898492a3 0x189417286711329 0x265c2c185110fba)) (q (w 0x19ba4cac9ab09c2 0x26ce286898d0c36 0x26d6289850f0b7d 0xef44a885830b7d) (w 0x186c31e845d0fba 0xab418282e51366 0x66c08680cb0512 0x89c10f81570296))) (q (q (w 0x26de4da84bf0732 0x26cc4d882e50fe9 0x265c2c188469363 0x26c64da89b109c2) (w 0xb942c189b309c1 0x26c41de85c50b7e 0x13544a849b18732 0xb942cc85c10aa6)) (q (w 0x19343ee86710c72 0x16642e146718c4a 0x26dc4d8495185ca 0xe8c26f49b1897e) (w 0x255626a8954936f 0x16fa4dcc5190b5d 0x26ee24d84bf077a 0x168a46cc50d11b1)))))))) (q (q (q (q (q (q (q (w 0xc124dec52703c6 0x215c2d149bf85ca 0x2706022833490af 0x26f629388231379) (w 0x5f24e1c0e50cc9 0x252c08649c58a6a 0x106a4e3c06f12fa 0x12f2060c0d10182)) (q (w 0x7433249c9893e 0x17d24e5c0170042 0x254c4dd45f583ca 0x117423686490a56) (w 0x178430c86350cd2 0xc1c18482a1125e 0x624307863c92a7 0x26ac4be899712de))) (q (q (w 0x254c0ad81eb033a 0x1cc0d149538612 0xb9c183496f82c2 0x26ae073867492fb) (w 0x22ce16c86f11165 0x252e086894b0345 0x24d24e0c1531381 0xe6c2f349358e6a)) (q (w 0x19641f645e7872e 0x103c03780750bba 0x179c06c841b021a 0x25dc26084bd0776) (w 0x25de0e0892f12e2 0x22e64d283971171 0x185426a86090311 0x67446c84e3040e)))) (q (q (q (w 0x197a4d2c307125e 0xe7404683ed0be2 0x3c1bc83ec811b 0x113408a85f90ca2) (w 0x41c0468125017e 0x26940ab82890196 0x1bc03a88b90582 0xc1c15682a11296)) (q (w 0xeec4b7892f0612 0x1702046c4c1097a 0x19b429441258b32 0x19dc2a943798c92) (w 0x17c615989be873b 0x194610f82270c31 0xc1c16182e70fb9 0x17c432883090cbf))) (q (q (w 0x11ac22d89bb0c92 0x87c4d848b98b22 0x19c4086494b844e 0x87c4c289950336) (w 0x252c221849b044e 0xb9c4a946719172 0x22e42368671060e 0x1cac3ba873f0da6)) (q (w 0x8f432f4671882a 0x1b4c3db89631162 0x13041dd87750e7e 0x197e3b884bd0922) (w 0xe5c26f84d50ee5 0x23411989830c6e 0xeec248849f0cbe 0x105433884bd0982))))) (q (q (q (q (w 0x1dc4395873f0382 0x8cc1dd8986811b 0x25dc25e84c10bce 0x2343af893f08d2) (w 0x1cac3ba873f0382 0x7433d408d8ee2 0x18de3bb8021002e 0x41c05f80750bdd)) (q (w 0x271c06585dd021a 0xab439f86d31322 0x22c4293864d12de 0x1edc2d08491047a) (w 0x26ec23784bd0982 0x2343ba873f0b22 0xc8211ec7710382 0x25022f7c29505ea))) (q (q (w 0xc8232fc5c905b2 0x2682338c29505ee 0x267c4d4867103e2 0x12f424f86ab05b2) (w 0x8f43bd85c90cbe 0x7043bc8193011a 0x70629285a0811b 0x1ee407281f311fd)) (q (w 0x197e4a887dc847b 0xc92458c40d0831 0x23fe12d88b9827a 0x12224a0c64706b5) (w 0x11b44c3494b8716 0x14d42d8495388ba 0x251c4b885dc92ef 0x1244324495f92be)))) (q (q (q (w 0x124432649838936 0x85c42c49958936 0x4f446b88d5114a 0x22961f284c0842f) (w 0x2356128824703b9 0x16fa46bc1530505 0x7433c49a1932a 0xdda4d2c79d0042)) (q (w 0xb0c18449b1868e 0xba424f85c4937f 0x27360728428938f 0x1eba488c9110509) (w 0x6542b449cf8b22 0x16924e8c4e1116e 0xedc31b49d3855a 0x24444e2828293ab))) (q (q (w 0x15144e849c58b62 0xa5c38049d189aa 0x27664b6830693af 0xd6a4cec99d097d) (w 0xee427c49db80ae 0x26764ce89dd877a 0x12fa4efc22d0611 0x7a40b3449d893a)) (q (w 0x278e25b85d293c3 0x279619e80dd083d 0x168a4f3c54309f5 0x126425e49e9857e) (w 0x27b6334852893d7 0x23a4f7c34902f9 0xde05a80b7006e 0x13424f8c0ed0525)))))) (q (q (q (q (q (w 0x1f224f9c4b107de 0xecc04749f58a8a 0x2c405b81ef007a 0xece1e88360807b) (w 0x16ba4fbc48d0869 0x146427949f98a5e 0x27f6298858093f7 0xec24ffc0670525)) (q (w 0x221425e49c5938a 0x27be1a589ee9403 0xd02501c3dd06e1 0x5f2502c5d70c6a) (w 0x10b2503c28703e6 0x152c2df4a0993de 0xf0e1e183c89417 0xc7a080c05f0201))) (q (q (w 0x2ba1e4c13d049e 0x47c09d40af807e 0x10f41a484248277 0xa1c21e8a08941b) (w 0x23a607a88e89413 0x283e149820d0321 0x1f9a508c4030b01 0x123c25e47e78286)) (q (w 0x17d41844a1388b6 0x112c20d45f58586 0x37c20e444b8886 0x237250ac32d0662) (w 0x1f5a2f7c3210bde 0x16442c747d78536 0x1094021842691bb 0x286606b8106942f)))) (q (q (q (w 0x23722ecc0d90bb1 0x1eda50dc3330662 0x1f4250ec2ad08de 0xcb426f4a1f81c6) (w 0x10242674a218666 0xcbc4074a238b8e 0xcb44144a258662 0xd242144a278666)) (q (w 0x28ae1a484f29453 0x230a516c52f09d9 0x3a2461c333065e 0x13aa517c0110032) (w 0x3a45144a318692 0x28d607484289467 0x132a51bc2570b01 0x172c3e64a398962))) (q (q (w 0x20ee161883a9477 0x15e251ec2350ad5 0xf742674a3f879a 0x12042124a41891a) (w 0x291606c87d09487 0x28943a1843d0e76 0xaaa523c73f065a 0xa5c1424a49822e)) (q (w 0xa5c0b982869497 0x293e4618756949b 0x199a528c07f06dd 0x1da400e80170042) (w 0x29560b9828294a7 0xd82125c23f0495 0xdb41bb83d300ba 0x10c211835294af))))) (q (q (q (q (w 0xe8c221837e8087 0x116022817a94b3 0x13e427e8209030d 0xf6e1f983da94b7) (w 0x4ca52ec0e50191 0xfec00e41338186 0x5c4d24a5f87de 0xe40d849a58f3a)) (q (w 0x1be413b4a618082 0x298e07a84368df3 0x11fc3e74a658816 0x9d40f485aa94cf) (w 0xee41ae4a698592 0xba43d4843694d7 0xb8c4274a6d8952 0x29c646086de94df))) (q (q (w 0x5440a685010dd6 0x29d622b87b694e7 0x102c3694a778856 0x16440a8814f0b1e) (w 0x188c208835a94f3 0x1b7c27d84fd0a9e 0x149419f86350c7e 0x163c36d896109c6)) (q (w 0x140a7814d14e6 0x1b1c0a8814b0012 0x1653c85910dc6 0x29c2004c0e70eb1) (w 0x141c3758151029a 0x194c4ce83ec8c7f 0x12fc295866d0dbe 0x24bc0df8151046a)))) (q (q (q (w 0x52c0a6819f00ea 0x15744bf84be837f 0x115c2da41c38386 0x1bac2b284bb12ff) (w 0x6fc36182d90386 0x125c03a85190742 0x24bc0cf84e309c2 0x1aec53986db011a)) (q (w 0x5440a5814d0c7e 0x17ba0dfc0050dde 0x1b940a4816d035a 0x1b5c2e582d9052a) (w 0x1437789a9037e 0x53403a819e835b 0x172c3f386810296 0x1aec0e1c6e50292))) (q (q (w 0x143778295035a 0x15f20d6c1bf0dae 0x138428c86df13ce 0x52c0a68a730db6) (w 0x8cc340840902a2 0x1bbc2e3892f043a 0x1b0c0df86d7000a 0x8d44974005835a)) (q (w 0x6b436180050dd6 0x1431f86ba800b 0x5c401c81b6800b 0x95c46086ea835b) (w 0x6e434d8a6d0d86 0x6b432d805901fe 0x53407680c30522 0x1b7c14b800502a2))))))) (q (q (q (q (q (q (w 0x1fa436b41bf8da6 0x95c2bd83dd0806 0x14642a185450dd6 0x5440a6896109f6) (w 0x1b4c00281730bdf 0xbd43f7463f8dbe 0x52431f828310b2 0x18fe0df82970dca)) (q (w 0x43410e806b0375 0x1b0c06580050612 0xa5c14182ad0c7e 0x1a6c07a81088fd3) (w 0xa4c0dc82fd00d6 0x29b2460c18b0486 0x31432d49e781ea 0xbec14982ab031a))) (q (q (w 0x23040ee89e70d36 0x1b6c45b85450dd6 0x104140816d02e6 0x6fc31f86c30fd2) (w 0x53406586d30dbe 0xa5c00286e50292 0x1bbc20588dc837f 0x237c215463f8d9e)) (q (w 0x115c23a86cf0fd3 0x52440e86ef0f6e 0xab40a8814b0dca 0x3f407f865a9183) (w 0x23040c582fd0526 0xa5c142828702e2 0x23060df8a4d0db6 0x230446fc9e70d35)))) (q (q (q (w 0x17bc36f48c18da6 0x293446086c30da6 0x10aa0dfc005037e 0x1b3c3db845713de) (w 0x17be4cf86ef117e 0xa141568287037e 0x150c32786809183 0x24bc27d821d0466)) (q (w 0x230436189e70d36 0x6fc35d8151029a 0x1a6e36f86d30396 0x15ec1b884e903e9) (w 0x1bac34084070166 0x8d4119806b06aa 0x534497819f09fa 0x2ce35d81510296))) (q (q (w 0x1405985ef0d85 0x84c10682ad037e 0xa1c14281cb042a 0x402059c69b0dbe) (w 0x150c340821b0c9e 0x24bc27d8075043a 0x3b414780c30212 0x2cc0658151029a)) (q (w 0x4060df86bb0dbe 0xbd417e88df0d85 0x40636981010526 0x1a041b884070dd5) (w 0x1d419c83550a8a 0x107427e84fb00d6 0x52c0a6840b033e 0x39432d41f582a2))))) (q (q (q (q (w 0x63c0fa86cf01ce 0x32c36f86d30202 0x6fc35d80050166 0x40628c84e08167) (w 0x1b6c29783490c7d 0x15ec1b88519132e 0x150c3758681080e 0x8d4119806b06aa)) (q (w 0x67c27e84fb043a 0x52c0a7814d125e 0x1aec00281f582a2 0xa5436186d3037e) (w 0x10da059c6df0166 0x7d436f45ef8f96 0x138c36d41f58d86 0x10f41bb83390692))) (q (q (w 0x5440a5840b0d9e 0x193e4bf84bc8c7f 0x1b5c2e98497103a 0x160405986e50292) (w 0x67c03a8681080e 0x1bac10e814b029a 0x1aec361892f046a 0x1bba32dc005037e)) (q (w 0x18fc2e3869b91ba 0x1bac20385810cb6 0x5440a786c3046a 0x1ac497821d000a) (w 0x5340cf80750d02 0x196e0df86bb0296 0x101431f81c30d35 0x254a0e1c151029e)))) (q (q (q (w 0x267425f84bd115a 0x1b8c36381510dbe 0x52c0a6819f00ea 0x1bba0a8c1bf0d76) (w 0x125c0a885910c9e 0xa5442c81c30dae 0x1437281490cb6 0x1d4340806b0166)) (q (w 0x1aec0a5814d033e 0x280c25f463f837e 0x203c4a4835509d2 0x125c0a8858512c2) (w 0xa5442c81c30dae 0x2cc00286e50292 0x67c03a868100d6 0x6fc35d814b029a))) (q (q (w 0x140fa863f0a32 0x1636981bf0d76 0x16c2059c0750219 0x13b20a4c4830a7a) (w 0xaaa0a6c1730a0a 0x125c2df4151818a 0x11bc26041bf8b22 0xa6c1688a548387)) (q (w 0x13a6035897a83eb 0x10aa31fc0d704f1 0x18fc35f464f8692 0x160a5814f000a) (w 0x13aa0a5c16f0375 0xab43f9414f8756 0x18fe065889082df 0x134a120c2411155)))))) (q (q (q (q (q (w 0x10f4269465b8796 0x161440746818806 0x9ea34dc9bb0772 0xf342ad46bb857a) (w 0x135a1e6c5790b02 0xccc32544d78666 0x10e1d680428c97 0x1d621d6c43d0e4d)) (q (w 0x143452c46bf852e 0x1b1e21e89048d87 0x188211ec01f0479 0xa5446d462188e2) (w 0x1b4e28689368d9f 0x1f9a0e0c3990381 0x7844de46d78b96 0x1b7e1c0894a8db7))) (q (q (w 0x179a371c1f31411 0x5b44d445e78732 0x1164232837e8dcb 0x119626a882888b3) (w 0x18a600280d50c51 0x67a375c16504f1 0x2812377c18500de 0x115c20d4727800a)) (q (w 0x194c33647cb8b5e 0x1f9e20284d28ca7 0x1fce20980f10871 0x1942414c78d1395) (w 0xab4184830505ca 0x43406586290512 0xb742db4891800a 0x10f426448c18a6a)))) (q (q (q (w 0x1340c348db8806 0x42c05e898e91bb 0x10da46fc005021a 0xd5c40c492f81e2) (w 0x143d3843501e2 0xdfc22f84189033 0x24de00285e50e4e 0x208e28d882311a1)) (q (w 0x7400b80210045 0x196c266494b8d2a 0xbdc14c82928cb7 0x804104856a92c3) (w 0x25fe2c28a0a92f7 0x1f724dec0df0d05 0x138c27083a10a3e 0xd2c52849cb800a))) (q (q (w 0x165c25085be9407 0x3d425485ee940b 0x3d425184369413 0x2946323835c9417) (w 0x1425084a70fb9 0x296607a810a94ab 0x29b625f83990979 0x43a423c005108d)) (q (w 0x1445e410f800a 0x1c460028710917b 0x1d3240dc0051035 0x142eb474d800a) (w 0x3e002800e8baf 0x24622edc0050bb5 0x142f24919800a 0x177600285dc8bcb))))) (q (q (q (q (w 0x18622f1c0050bc5 0x1430d4619800a 0x185600286148c37 0x18422f0c0050bc1) (w 0x140e44611800a 0x266600289988393 0x197a499c0051265 0x143ee465f800a)) (q (w 0x262e002898a8fbb 0x1872328c0050ca1 0x144af461d800a 0x26b600289ac92bf) (w 0x26ca4c7c005131d 0x1437c49b3800a 0x1be62f18618800b 0x29c63b8815f0df9))) (q (q (w 0x119427083a10a55 0x15ea539c15f09aa 0x17a253cc1f703da 0x180a2f4c0770bae) (w 0x61a53dc1690bc6 0x1b2253ec6150c12 0x1e0c0108017003a 0x2a062f2837e94ff)) (q (w 0x6ca541c15f04f1 0x29ea542c1b90076 0x29ee13a82770062 0x152c2df83bb0acd) (w 0x2a2607a8106950f 0x1932545c2970505 0x154a546c495091e 0xaf43d64a8f840a)))) (q (q (q (w 0x10b401c836e8f5b 0xa5c0044a918696 0x2a56073842a9527 0x15da531c4a914c5) (w 0x2a5e28a85170806 0x1e8254cc5150b61 0x145422b84670b6e 0x1a5412d879c9537)) (q (w 0x2a7e0768a18953b 0x2a86326864306b9 0x1302419c40b1065 0x1d454e4aa387d2) (w 0xc2c1888a98953b 0x1ad447386368617 0xe341c882e305ee 0xc2e18587a1070e))) (q (q (w 0x29fa188c5151461 0xe441c3838d104e 0xf7454b83110ed2 0x140428a85170aee) (w 0x119c4c9841e904f 0xce402283490ed2 0x29fc3d084eb09da 0x17342e485750632)) (q (w 0xe3428a81d1104e 0x2502413c3870722 0x13ec27e85e50a8e 0x1bc20e8589081e) (w 0x1c7a4a0c7510fa2 0x250406580e30516 0x1e7438383490ed2 0x55c01584f10672))))))))) (q (q (q (q (q (q (q (q (w 0x1c1c28a819d0342 0x195632a83ea9283 0x281424b84a70736 0x151446285ef0ad6) (w 0x3b44c9c7510a16 0x60405087770526 0xc2c10e89410f3a 0x209c0eb81d104c2)) (q (w 0x250618e83190f1a 0x127c191813d0d69 0x16443db85bf055a 0x2a5e3b484670a8a) (w 0x2a5c3d084870b5d 0x14541c88387096e 0x38c3da8636890f 0xb642d7871f08ae))) (q (q (w 0x14541c8838d070e 0x2a961568a74952f 0x16fa553c7a10646 0x15142c8856b1482) (w 0xc8c54b87a1154e 0x1da424387830286 0x10640198820890f 0x142c20587b5140a)) (q (w 0x115c31b85450ea2 0xf7424683bb099e 0x23142b585bf0a42 0xe341c385450b22) (w 0x29063b4879d0722 0x68427f806f06b5 0x26543ee86430306 0x148c15083df0922)))) (q (q (q (w 0x6fc2b585bf0a42 0x16444e788c50f6e 0x2a5e3a8850b0a8a 0x1e845208a7f1536) (w 0x121c18d83131532 0xe341c3821d0ed2 0x744130830b0722 0x1e34413879d03ae)) (q (w 0x13c2243c9410e0e 0x2a6e28a8a418692 0x161c1f185dd1341 0x9d42b5818501a6) (w 0x9453f819d04f6 0xab438f817b0902 0x74454c82d90b5e 0x142c1c8838d070e))) (q (q (w 0x55c38387510a2a 0x12e454b49a18a8a 0x16442a285bf0ad6 0x2a5e21e84d08973) (w 0x16fc2b5848d07ba 0x1e842c8879d0286 0x2aa425c8a7e9553 0x2a6c2a289a10f42)) (q (w 0xe341c3821d090e 0x75c0e882610722 0x1c1c3c688270f3a 0x148c3ee44879282) (w 0x209e067898e8973 0xe1c1c683910c6d 0x268614a871e9283 0x75c3d088b31531))))) (q (q (q (q (w 0x68c28d8a9c9553 0x1c1c243821d132e 0x1da421e8782953b 0x32c3db889d08de) (w 0x55c1418287055a 0x2aac4d487a09557 0x24440be4aab82ae 0x1e8445989a9155b)) (q (w 0x75c0e88aab153a 0x2aae243894109b2 0x115c23a8a170ed1 0x244415688b30f6e) (w 0x1a043b44a1783ae 0x11bc23a879d0f06 0x16443db88d108ae 0x1e841568319062e))) (q (q (w 0x285c0be89a90506 0x121c26c81d11556 0x96c4c9879c942f 0x1c1c10e80750d2a) (w 0x60414980ed1282 0xc2c10e819d0346 0x1c7c383848702be 0x2a643d04941942e)) (q (w 0x1c1c0af8a9d142f 0x121c4a08313063a 0xa64189c9411342 0x35c3ed8276863b) (w 0x16c415688b30e3e 0x121e3d0851503ae 0x16d453f84571545 0x145424383190b96)))) (q (q (q (w 0xe441c682551296 0x1e743d08545070e 0x15aa18cc31304ae 0x8742e58a7f07d2) (w 0xe441c682551296 0x95c3ce8545070e 0x15c2ee44878626 0xf8427d84f90c9a)) (q (w 0x99c0458089089a 0x4a4093856b0b16 0x115c38f80d704ee 0x16c42d782ad1166) (w 0x1d4428a850b03ae 0x87418c84870f42 0xe441c682551296 0x1e743d08545070e))) (q (q (w 0x133a18cc31304ae 0x282435a8141154e 0xf741f487830eee 0x1514456856b091a) (w 0x1e7418e85910b36 0xe3412a894b04ae 0xc2c18983870722 0x41a185c319043a)) (q (w 0xd413d412d825a 0x1ed43e8859f1042 0x1894330812d095a 0x1da438f80df0896) (w 0x1e342828311029a 0x15ac28d852107c2 0x12dc45685c1118a 0x1d4428a850b0b9e)))))) (q (q (q (q (q (w 0x1e742c8859b0a8a 0x95c4a583190616 0xe1c10e831304aa 0x134a096c391071a) (w 0x35c13d414d8286 0x2c2189c15f0617 0x1d40d04319811e 0xf862f28a50863b)) (q (w 0x115c240882f0f41 0x117c2338654889b 0x1e52243c7510a16 0x114275412d825a) (w 0x14540e8804589da 0x1f6e209858e8cc3 0x1cd24a0c4570981 0x1da2403c12d100e))) (q (q (w 0xb1450b494b8836 0x1cd410e8309055a 0x125c3bb49a1825a 0x294628a85ae942f) (w 0x75c3c687d509d9 0x264a3eac51503b6 0x17142c184f90866 0x9643ce85450f5e)) (q (w 0x2a763ca821d0d2a 0x2136096884d0e69 0x264e3ca821d1325 0xa4a553c4571055) (w 0x1c7c14b828510e2 0xb8c40382ad057a 0x201e0968735109a 0x13820b3c03102cd)))) (q (q (q (w 0x206a426c1e703d6 0x262a438c26504ce 0x3442cf830305ce 0x1f440f4858f0832) (w 0x135426f84e30816 0xd2c3c6876908ca 0xd841b88339069a 0x142c1c6801100fe)) (q (w 0x4b439a87950b22 0x1da2555c777043a 0xd4a557c43d148a 0xd4e28a838709da) (w 0x1e3423288910e3d 0x6140ab83530622 0xdd403581a10346 0x1d442858339155e))) (q (q (w 0x4b439a8795043a 0x130c537813886a7 0xd4c1b8836d0156 0xe341b0863301fa) (w 0x1ddc44b86b5027e 0x2aac09687350b22 0x1e4048831886a7 0x1ad409f8aab06a6)) (q (w 0x1e842c88777112e 0x1e0c20485770b8e 0x97428a83870a2e 0x1c1c0eb81d104be) (w 0xd4e0968735100e 0x203c47c84131035 0x1a2261c7510a16 0x1a603c809101fe))))) (q (q (q (q (w 0x177445b85510c29 0xd6431980bb1036 0x584261835500d2 0x1e3426a84e302b6) (w 0x1d4428583110696 0x25440eb81d104ba 0x1c1c40b86b5092e 0x1cd41a988070f2a)) (q (w 0x1e619c821d025a 0xd4c03c886b0ed1 0x20ac099881e80f3 0x2b403f843f0c66) (w 0xdc4034836d0156 0x74412f825d080e 0xe441c684b303ae 0x201c40b86b5096e))) (q (q (w 0x874096873506a6 0x4ea034c77700f2 0x2443d4807985c6 0xd84032880f0032) (w 0x205c35a806906aa 0x76c3bb84b3092e 0x97410e8391071a 0x1cd440381d703a2)) (q (w 0x1a61a984b7025a 0x1a4055c5751341 0x4ce17189f0815b 0x2840d78a9d1326) (w 0x2b43ce826304be 0x4b403481d703a2 0x69c0c840698eee 0x69427640a180b6)))) (q (q (q (w 0x2b603485150352 0xdd209dc13f0631 0x97420380a10156 0x64403381d104be) (w 0x2ae096806903ae 0x205c35a8079060d 0x76c055843d0966 0x1cd410e8391071a)) (q (w 0x1840318019025a 0x660eb80690322 0x1c7a03cc61b0ced 0xc2415682bd1516) (w 0x1cd4055c1a5043a 0x660348019025a 0x4b439a80ab00d1 0x279c09d86b48157))) (q (q (w 0x97c20487350eee 0x184096825d0142 0x64400881d1070e 0x28603481d70156) (w 0x7440d4850104bd 0x4ee034812d03ae 0x13b2050c0a10f05 0x14543ea8707102a)) (q (w 0x13640348181043a 0x64405686608323 0x15243ee40ad8276 0x11642de84bc8277) (w 0xc1c10582a10c36 0x1c1c0ce815b0612 0x8743a8850b0156 0x22dc1e080190ed2))))))) (q (q (q (q (q (q (w 0x4b439a80a111f2 0x6043ca80ad0f1a 0x37c402401980d2 0x2861ee84c080d3) (w 0x13ea055c2cb121d 0x164443d40ad832a 0x64617189ce825b 0x1f720d2c2a10fb9)) (q (w 0x209a0d3c51f0a3a 0xab43dd41a981be 0xf7450b84be835f 0x145428b857d04bb) (w 0x1e7412fc7830032 0x145428b857d0806 0x70a131c79d0032 0x642bd831187ba))) (q (q (w 0x17343c185150a2e 0x1e7439a85c90f42 0x138c4f084de8633 0xe46132827486a7) (w 0x12ce24d854f0b7d 0x217c13c80db067d 0x1526039887c8987 0x18e426182670bba)) (q (w 0x12f2261c15f0ea2 0x2654326857588b6 0x265c37785250986 0x1d44285815f08ca) (w 0xa0a261c5910966 0x1c7c50e8295155a 0x1e3438387950986 0x1e8418c85010a0e)))) (q (q (q (w 0x98c2e685c90f06 0xc663ce81d10e6a 0x130e2cd82ff13c5 0x19a2330c45f1161) (w 0x178c32847a98bc2 0x56c11381a28fab 0x25542198a5a900f 0x100c2e9481589aa)) (q (w 0x145428b85070af6 0x207e2cd82ff0032 0x178c40d86510341 0x2f44d187510a16) (w 0x42c086880712aa 0xafc034480789aa 0x10f4501808e80d3 0x106a1c3c38703a2))) (q (q (w 0x1ecc40c810308be 0x40e20587510a16 0x9ac413c0f11271 0x40c25084a70c92) (w 0x188420580690b1e 0x2441b083870ed2 0x1ad409f80b9016e 0x1d434a877713ce)) (q (w 0x201c035807300de 0x1d44285838d0be2 0x13542c887070032 0x34408440698f2a) (w 0xcf4271409181e2 0xd6447c410382c2 0x129c3264161830a 0xe36253837e870f))))) (q (q (q (q (w 0x14043c680690f05 0x130c3c184030af6 0x6428a8517103e 0x1a613183190f3a) (w 0x12fc403807512a5 0x142c24b882b12a2 0x1e3426a899d0ea2 0x642bd87950a02)) (q (w 0x1ddc3ce85150a2e 0x171c3c183190e0e 0x98e3ce80690f42 0x14401783a51359) (w 0x29c05481a1021a 0x110c24d823300ea 0x101c26084bf0d2a 0x1d44285826307ba))) (q (q (w 0x171c3c183190e0e 0xbe3ce80690f42 0x145c01784030af9 0x97c3ce80190a2a) (w 0x15ea017c79d005e 0x145428b850704ba 0x1e842e387830032 0x141c2bc40518f3a)) (q (w 0x1e74034802f00a2 0xbe00c85150a2e 0x15b2028c2e50249 0x10d2034c51d0bce) (w 0x24ca053c3b912fe 0x4343da804b0182 0x1da44b880d910ce 0x14542da84570902)))) (q (q (q (w 0xc1c15682e90ea2 0x1c1c11a87830612 0x22543d040a9805e 0xbc38382350152) (w 0x115c240894a8153 0x6bc2c680d70b5e 0x172c554871f1532 0x121a12ec5150b36)) (q (w 0x1f740f381a300ea 0xe643a8850b08be 0x97445f87a083cf 0x117c23881a484bf) (w 0x152c2b085a10b46 0x1d4428587a50b7e 0x36422541a58b22 0x142c15082638fba))) (q (q (w 0x11c42d043198ea2 0xc6445f43a58a42 0xa5414086e28633 0x106a243c71f12b6) (w 0x1f74206844f0242 0x148c12f859f0542 0x15343d287510a16 0x1e842c885bf0a96)) (q (w 0x79a090c02f04ba 0x16842d1856d0542 0x148409041e7805e 0x16fc2a6854b03ce) (w 0x9743d085910f4a 0x97c3c14121805e 0x167c4b9826283cf 0x15ac291854d03ce)))))) (q (q (q (q (q (w 0x1e843a8850b0ada 0x1cd4090802f04ba 0x1d41f5425f8f06 0x1d442858262881b) (w 0x1c7c067841a84c7 0x5044ad8919126e 0xbb40d086b500de 0x167c1508263040e)) (q (w 0x157c3e981e7055a 0x1d44285851b0a46 0x1cd412e87a10032 0x16820f3c02f0f06) (w 0x97c0f3826388ea 0x25c412e87a10b22 0x79e3c187350242 0x97e1dd854b0ad5))) (q (q (w 0x48412f83a503cd 0x1cd412e87a10b22 0x1e52090c02f0f06 0xe962c881e7915a) (w 0xbc39a825d0f42 0x145e2a287948987 0x35c0b545e7805e 0x103408681a30062)) (q (w 0x1b0c31286050cae 0xc63a8850b0886 0x1294302c62b05dd 0x142c310c7dd0c22) (w 0x55c54d46e38ea2 0xa843718207033a 0x1f4c2b580310f6e 0x148c290878d0bce)))) (q (q (q (w 0x1cd412e87a10a36 0x484261825f0ed2 0xbc38387830152 0xae416687dc8063) (w 0x15b4221854d0732 0xc42d085a30ad2 0x1d4428584c304be 0x1cd412e87a10b22)) (q (w 0xc601787830152 0xc64090c4a70eed 0x6942b085210fa6 0x9743d0822b0442) (w 0x1644131802f0e6a 0x1e0c39a825d0f42 0x55c13a8486834b 0xa9c17586b51536))) (q (q (w 0x1edc22b84430fba 0x88400c87510a16 0x8dc34a81430456 0x1e3429081a50ed2) (w 0x15842df87d30a36 0x9743d085910062 0x1c1c3c180a90e6a 0x1cc2f14263805e)) (q (w 0xa843104319821a 0x8843a8850b04c6 0x16442df85210456 0x1e8401885610fa6) (w 0x1e0c054873504ba 0x16fc0908707005e 0x9743d085910ac2 0xc401787830e6a))))) (q (q (q (q (w 0x118c2d041218152 0x1cd412e87a10b22 0x98c23b864884c7 0x142c3d282a10c32) (w 0x2a1c11582210ea2 0x1e842c885a30b42 0x1c1c017873504ba 0x10f420284ca84bb)) (q (w 0x484226825d091a 0x1a540a181a50ed2 0x2a439a8031046e 0xc63c1802f0e0e) (w 0x1f62054c2070341 0xe8c260412187c6 0x9764628794834b 0x9ec44781590c35))) (q (q (w 0x35c2c38265124e 0x22cc38f81af127a 0x29442da85d5055a 0x75c25e84bf08ae) (w 0x15743a885150a16 0x285c3d0802f096e 0xba0d7c7070062 0x6bc50b859103ce)) (q (w 0x110c2d040318062 0x116c49341af8b26 0x17920ebc4bd097e 0x168a131c0f101ee) (w 0x79a226c595056e 0x9720f3c02f0b2e 0x145c2b5425d8736 0x9743ee4487805e)))) (q (q (q (w 0xc2424380a70582 0xbc3a8850b03ce 0x171212ec2e505ce 0x97401784878a2e) (w 0x130e2408a5084bb 0x1da420580df0f95 0x172c554871f0986 0x145412e85178e6a)) (q (w 0x9763bb87a10f06 0x160c07b8a7d09f5 0x1e542a288ad0bde 0x64c017850b12a2) (w 0xbc11782230062 0x145e3d085150a2e 0x1dda2f3c1e30fb9 0xe943c1825d0a2e))) (q (q (w 0x249c25f425d805e 0x3dc10381870c1e 0x15142c185ef09f6 0x142c0f38795115a) (w 0x97401881930ea2 0xbc2438777005e 0x97614c832683cf 0x3c407b802d0bc9)) (q (w 0xe961bf8107021a 0x1d4428584a70942 0x1ed406c839f03ce 0x159a243c0d90fa2) (w 0x8bc52a83990746 0x16f417382e50612 0x79c01787510a16 0x16d415683050a2f)))))))) (q (q (q (q (q (q (q (w 0x172c39a84810a2a 0x1e8424387690986 0x2fc08a460f8f06 0x1b1c0658127020e) (w 0xc2411786190bf6 0xbc28582e705ca 0xab40f384a90942 0x1cd424085150b6a)) (q (w 0x183c18284c30b96 0x16d42e582ad0e6a 0x121c3b484810986 0x1ddc3c187a10a2a) (w 0x49e50b81e6817f 0x101426740bf817e 0x121e24387768987 0x3dc01685dd070d))) (q (q (w 0x55c411438781e2 0x293414382ad0f1a 0x2fc01882971496 0xb8c182402f805e) (w 0x3b4162818d0526 0x32c07281070c66 0xc414b802f1526 0x277c03b450b817e)) (q (w 0x1c7c28587688a2b 0x3d434486b48a17 0x32c07281070c66 0x1cd4018802f1526) (w 0x1c7c24387690a16 0xb8418f402f8eee 0xe642b342e185ee 0x1eda1ccc5210b42)))) (q (q (q (w 0xafc18280bf0a2e 0x121e01780bf0eee 0x12a435a814105c1 0x74424387350532) (w 0x79c018801903b6 0x2fc3bb87830b36 0x66093802f04da 0xbe17382e50c31)) (q (w 0x1c42018c2f704b9 0xdfa05fc27b02b2 0x60427f41278782 0x76e204857c83a3) (w 0x22b40f3c58309f5 0xef43ee425d8a8a 0x121e4a784be85c3 0x13ea285c46b1149))) (q (q (w 0x6d228bc2070416 0xf042b5460f82fe 0x1904535835d0c43 0x10d407880f70bb6) (w 0x422319c40b0f4e 0x1ad6037869581ee 0xd7402780570341 0x190423086248dc7)) (q (w 0x24b420584350dc6 0x98c37184388e0f 0x1b8e312837f0c82 0x10d438383b90c41) (w 0x97c37146218816 0xb0401746e38896 0xcbc31947078612 0xcb4371840b086a))))) (q (q (q (q (w 0x102c20d841d073e 0x178c01746e3925a 0x17941ac84388e3f 0x26dc20c473584c6) (w 0x185c2c744198676 0x71e28981c70c2f 0x18641bf84a112a1 0x65445b850f0a9e)) (q (w 0x178c337898d132e 0x58410f82270e6a 0x20641ab899a8ea3 0x3c0e3837f0ed3) (w 0x118408380f104c6 0xcb413684d502c2 0x107419e841b073e 0xf043e447778816))) (q (q (w 0x1e3625384350f07 0x21c4a881150fc5 0x4fc51180b9091a 0x171c00786930bf2) (w 0x1e6407880f700ea 0x22a42308107021a 0x1ddc3bf86b10806 0x106c19684571512)) (q (w 0x21e205841d067a 0x20642ed86071029 0x1184083895501e2 0xcb404387050e06) (w 0x107419e841b073e 0x26144cb40878816 0x10e40cd844b077e 0x1d4407880910f4e)))) (q (q (q (w 0xcf420d839f065a 0x19322fcc40b083a 0x3c2ee81c70ed2 0x9a42c7400f8816) (w 0xefc4cb874d0b3a 0x2443d384390336 0x17e422f800f01e2 0xe7c19684d502c2)) (q (w 0x102c20e833d0836 0x21cc2db4091843e 0x1ac2e380870ade 0x1424454810d0f32) (w 0x102c20d845709b2 0x288a043c7770efe 0x1a4c1aa813f13ee 0x1e64035807506e2))) (q (q (w 0x115c20188a9021a 0x102c20d841d0672 0x1e5a134ca890d62 0x1dfc04382690dc6) (w 0x102c20e833d0eee 0x3dc4a887d4810f 0x1e4c24687a701e2 0x288c44e879884d3)) (q (w 0x1dfc358813f04d2 0x8cc04887970d26 0x2a241368087046a 0xcf420d832d08ae) (w 0x10fa043c40b083a 0x2461b983710806 0x1e0a134c707060d 0x2174048443f877e)))))) (q (q (q (q (q (w 0x21e43480868123 0x41c07880f7001d 0x10741cf832d08c2 0x15be26a840b0836) (w 0x102c20e833d04da 0x71a043c0870e06 0x36404341c78a22 0x17e629385a2810f)) (q (w 0x163c13582a70ff1 0x3c4136841b088e 0x36420584d50f4e 0x40c20c85e3001e) (w 0x3c4136840b09aa 0x9aa371c7a701ee 0x171c39b426b854e 0x25e440e86330b66))) (q (q (w 0x1cb42e282ef03fe 0x1dfa319c0190d8a 0x16fc2cc86331476 0x115c07a808708d2) (w 0xf042ed862b0836 0x3dc20e833d07c2 0x10d437187a701e2 0x1f243cc46338816)) (q (w 0xcf41f083c10c66 0x3c42058435083a 0x18ce37187a701ee 0x67c0d182010311) (w 0x18ce06c86328dc7 0x267c4d4804101d5 0x1c1e07881068083 0x18cc136844b001e)))) (q (q (q (w 0x135420c810302c2 0x128400747518816 0x40c20c875101a2 0x9b420584d502c2) (w 0x98c22c47518c66 0x102c20d8495020e 0x179403781088ed3 0x1c1ae477784c6)) (q (w 0x98c3bb86410872 0x129c3cac37f0c4a 0xe7c22587330f3b 0x1e86205841b083a) (w 0x1e7446c81571351 0x106c1cf844b0f42 0x1e86205841d067a 0x1e7a3e5c2e30fa5))) (q (q (w 0xcf43d0879d113a 0x106c20e844b073e 0x15c0cf479d8816 0x3dc03784390f43) (w 0x21c06c879c8fa3 0x102c49886330ea2 0x1bfc51d870a8c67 0x98c007845908be)) (q (w 0x106c20e8457067a 0x1c1437b826d0816 0x1c0c26a80f701e2 0x13541ab841901b2) (w 0x102c3d384350e06 0x3e31980870dea 0x1c2a20cc5cb0b65 0x1da437f8a3b113a))))) (q (q (q (q (w 0x106c20e8457067a 0x1bd438286f70816 0x36400780870c66 0x21e0788726801f) (w 0x168a22cc32f01ee 0x172c35645958b2a 0xb6414a895b0652 0x1ae414a89088c67)) (q (w 0x1da619687268ea3 0x3c4b8879d81e2 0x106c20e839f0d6a 0x159c3cd47d58816) (w 0x3643ea81068fb3 0x1f8e4cf87908fab 0x434403c02d0e4d 0x1e9c07880f7102b))) (q (q (w 0x10741cf86f7001e 0x207e3ea840b0836 0x4241df802d1041 0xb408648218872) (w 0x20841c3810c9047 0x1bdc007881f0896 0x106c20e839f0e0a 0x2082007c7d50816)) (q (w 0x10741cf87a70896 0x3a1c3c40b0836 0x167c13d400f81b2 0xdfa3eac9bd02be) (w 0x1e0e3ea871d0f06 0x143428989e90e65 0x207e40c87308fab 0x1c6a434c65104d1)))) (q (q (q (w 0x3dc38e84611032 0xe7c21a832f0f4e 0x21ae205841d0836 0x118411088190c41) (w 0x7ac132852b0c32 0x57c42f827b0a1a 0x98c337886b137a 0x10d419780f10bc6)) (q (w 0x10741cf87a701ee 0x3c440a840b0836 0x1e9c07b8435065e 0x102c20d841d073e) (w 0xe7c19787828c43 0xe7c310872708be 0x3dc078841b083a 0x10d419787a704c6))) (q (q (w 0x1f72310c0d90816 0xcbc3e489b50782 0x3c4b886208e4f 0x129c2b787948c43) (w 0xe7c196844b0e3a 0x15be205841d0836 0x143413387770719 0x112c4de815f10be)) (q (w 0x106c20e839f065a 0x20822b7c56f0816 0xcb435a871d0f3a 0xcb435a80868eef) (w 0x102c20d841d073e 0x1444133858e810f 0x4241c388070a26 0x1ad42b78777010e))))))) (q (q (q (q (q (q (w 0x10741cf832d0896 0x3c310840b0836 0x9ea043c97101b2 0x49a2b7c2bb02c6) (w 0xbc2e185c5088e 0x15bc13181278bc6 0x3c41cf80df067a 0x1bd440a844781ee)) (q (w 0x10741cf87050dee 0x10d437980df0836 0x1e9c07b80f10816 0x106a310c087001e) (w 0x21c37980df08c2 0x1c0a3bbc00f0816 0xe7c38287771032 0x107419e80f70836))) (q (q (w 0x1e9c20586f301be 0x1dde04386f7001e 0x1c9a22cc39f08b1 0xb243e487a50416) (w 0xab420c870b08be 0xd442f827b04ca 0x10d4310877708b2 0x10741cf84570f4e)) (q (w 0x102c37980df0836 0x106604386ff001e 0x129c1bf8263020d 0xcf4225841b073e) (w 0x1bdc20580df083a 0x21c00786f30e0a 0xb443e44598832 0xe1c1c686f704c6)))) (q (q (q (w 0x1bdc20c844b08b2 0x106c20e839f0e0a 0x102c04386f301be 0x102c41a4387801e) (w 0x21c00786f3070e 0xe1e16185f8801f 0x16021c6c195116d 0xfaa20cc52f0a02)) (q (w 0x172c194444b846e 0x8d4496445985b2 0x49e2f281268bf3 0x18861ab81830fb9) (w 0x1c9e12e88f30fd5 0x1dde1dc83c10acd 0x17123c1c59912b9 0xf0432447958a9a))) (q (q (w 0x161c3fc85bf04d6 0xa842e1426b936a 0x1404279479d8b32 0xadc1c848198a5e) (w 0x112e22585668723 0x1e82410c5870b41 0x172439647a1809e 0xb1c13d48358b8e)) (q (w 0x26a438b485f82b2 0x68a435c7870e5a 0x640ee487383d2 0xbe600c82f883bb) (w 0x216229fc0190a7d 0x6441c48598032 0x21ee00c88cc9073 0x1fb2367c0190d9d))))) (q (q (q (q (w 0x6448147ed8032 0x224600c8906911f 0x5a40ec0191039 0x6447740178032) (w 0x93e00c824e912f 0x8200ec0190039 0x6410b40218032 0x227600c88d4842f)) (q (w 0x1b5a1e4c0190791 0x6412546d78032 0x6600c8a5e8497 0x1b3a452c1e902d5) (w 0x87418f48a98b9a 0x22fe00b86cc9163 0x1f4a466c0ff0525 0x136a104c209040e))) (q (q (w 0x8433a44db8b3a 0xfbc00c80170b3b 0x64c04348d587f6 0x23be12b8030810f) (w 0x22fa479c18b10b1 0x92a45fc021003a 0x84331490385a6 0x7d40a44907802e)) (q (w 0x1f5c0f8824b0b66 0x92a0a4c2d908b2 0xca6194832305e2 0xb4c448824b1131) (w 0xa5c00744598652 0x5c00e859c8faf 0xabc15d86188b3b 0x242607e86649133)))) (q (q (q (w 0xa1a487c0df0e2d 0x1354271491982a6 0x24de2838a109263 0x24e600f80150d4d) (w 0x252e12c85070371 0x42a272c51b09c9 0x9340ee494f80da 0x3d450c49538486)) (q (w 0x1ce4344867492bb 0x2a2a4bfc70b0d72 0xbec0ee498582e6 0x240c018498d85fa) (w 0x1f5c14c870c8063 0x1f1419e881e8faf 0x29343be481f8816 0x20742d949038e2e))) (q (q (w 0x266e2c9844e9327 0x268620185070afd 0x268e15d816304e9 0x772483c01d120d) (w 0xee41bf42f185e2 0x12fc49f8a6d04c6 0x1e9c197849701ba 0x2194205880f092e)) (q (w 0x172c0a448658816 0x24fe4cf87868293 0x1d4407e875912fd 0xb6445986b90316) (w 0x7723acc087050a 0xbe44b082ab0316 0x141c52b89a0936f 0x131402189bd84ae)))))) (q (q (q (w 0x172c51d83b1098e 0x30c06289b70d5a 0x10543728041130a 0x1063df82d911ae) (w 0x5c436481510495 0x1a2417b863305b2 0x1b64356878710d6 0x2ec48880ea82a3)) (q (w 0x98c082806d0bca 0x1074034833d06fe 0x256c10e82550d32 0x1d6c35c87910f46) (w 0x102c20a81491152 0x261425384a10952 0x54c4d486f080d3 0x2984061897e898b))) (q (q (w 0x22cc125818b0ea2 0x13140a4806905a2 0x1d64020808702a2 0x219425488a701b2) (w 0x3f43354069801e 0x62c17e829301fe 0x1b1435f8a4b103a 0xcf439a837e898f)) (q (w 0x1cc426a84e30676 0x1cbc0ab80eb0176 0x10544c28a8b1222 0x1c9425384a10816) (w 0xe6b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,959367887847760005),(7,11275001941),(9,10604437637),(11,119860593524869),(12,123709689569415),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(23,1819512527936544812),(24,633901771793499811744717209759),(27,62871669684270893737582734),(30,66800826099900788803485832),(32,262728563178402157517794717489005679083550),(33,125359158239381),(34,8707908163810620702888),(40,7382507579),(52,3914960670147033886958378017095732),(60,1652879341253935148),(67,5839167529),(70,1026920227353051177),(72,8892375595203075538964),(80,14026547292),(83,508958440778506319),(84,283753167957860360),(85,563012082606710825),(86,4058747620857078947877),(87,53198824209243672341971077),(89,2751627281),(95,262463237818372264576912883718),(96,50583239319571),(128,130298906689572),(129,454917444138770437),(135,262466865186185465618499887131),(144,9334899240155895930928),(146,7382483003),(147,144295343889880662756422741648470806937604),(150,8389492833),(153,101166210342935),(157,18777597050402363529304283675741339692),(164,626465669077027716290502213792),(165,70124486732196270763475077),(166,77379554481080115716956305),(167,1044961021658767556),(168,304925072058093784715378730689829049630750),(176,463926292795170823),(179,10773132750418941878293),(180,10773348923201055662084),(181,10773348927599370608644),(183,1153060607592603709),(189,810742502202318980),(190,1026915284316102788),(191,1026919682631049348),(195,1324083581899038726),(196,1324114368627269638),(200,105011749986407),(210,59929893929037),(211,2292182188181463838263381710028846),(212,342311508388257798),(214,70124486754712069675851909),(215,68726725271643),(223,68726859505751),(224,563017030409265229),(225,8389402704),(227,1801498680323637266),(228,1806001728584532012),(232,91816603738182),(235,123315045795675641727402050),(237,77380144857966263972266129),(238,102266259734690),(243,67627347927078),(248,1153060604975915181),(249,101167217877140),(250,1031430430090764457),(260,8388993063),(267,77378373727310567179542673),(286,7969952807730374049939),(288,62870599741582824055120008),(293,869296994543542434),(295,869296994543485073),(302,62129319952422),(303,62128782958640),(305,1842020080779714564),(308,222108462882864),(309,232759931020817711902235189266),(337,8389484636),(338,68727060865116),(359,139102718173389),(368,2251609936497483573855380341899308),(376,869299743121309858),(380,869299742987010207),(389,4026966052),(392,14026776673),(393,55529364168745),(396,14942159959821473955846),(398,26391030841361),(404,77378373745326615426252960),(405,80273342496835),(410,887298196832829572),(411,896305396087570564),(415,1459212463857246212),(416,1459221259950268420),(425,88255311515560969450618884),(429,1468220762757849094),(430,1468229558850871302),(432,13826056326),(444,2271899778577775274351287710793772),(447,15053020595190753755202),(449,923326993851793540),(451,563017030409134125),(452,932334193106534532),(454,4058747622506346389541),(455,986377388634980484),(456,68723436593188),(457,119860593524899),(460,563017031214809165),(462,15053047628335000698926),(466,262470492369526738817515012116),(470,1085493419378909320),(471,77380144857964063808397509),(472,77380587588826831726772405),(473,14966907014),(481,4058707082415199346758),(483,77380144655278989490192553),(484,477902286077402023408285507729),(486,9445818463007429492910),(493,8781650092015765151889),(496,30830486412040401280090116),(518,101553310987325458780332041),(524,9445872508951535943856),(528,6510215199),(543,8389255239),(547,1182076985218674515633792512832347478539280407),(549,6815169434525284726899077483470889),(550,68726724976693),(553,123160269275291),(556,77380587377133458709299360),(562,463926291520200745),(579,15053052129185513586754),(585,53332488708127),(590,53331683303455),(601,67077122302031),(604,20771479616327491572077834781940203566),(609,9445746397716004733073),(610,106115020120188),(611,626455695106960984876415877184),(619,222108194734179),(621,37782953708079925550424114),(626,563012082606833700),(628,1220745),(645,68725986926609),(650,653651988001061495690041016324),(651,56631426015279),(660,13429734148748914294828),(661,13429788193594314162220),(662,13429788191944442740780),(670,1080994217999302828),(671,9298240004618901356740),(672,1135037413527748780),(676,3557105669),(681,13503521126143398363182),(683,16108085454),(684,16108085422),(685,16040706222),(695,454899300049461268),(698,68725987065947),(714,68726724984891),(718,1135026966690889852),(723,68726725247036),(724,563017030409355309),(747,1751936540138848260),(748,6510256196),(749,1769950938648330244),(750,1787965337157812228),(751,414377898519330836),(752,1751958533056086060),(753,1823994134176776196),(754,1842008532686258180),(755,2150158270771006118243477641109550),(756,19948751844240868136501252),(758,3350793),(759,60479448473622),(760,8389140539),(761,3186967),(762,68725651284013),(763,3350807),(764,62129588150313),(765,3318043),(767,3219749),(768,3252517),(770,14462535618802949144606),(772,3252519),(773,3285287),(775,4706083583113257583045430704406660),(776,1769972931565568044),(777,1787960941393371154),(778,1783483730447679532),(779,120897083408414749952999442),(780,1819512527466643500),(781,1842030525603495980),(782,277330607695589446404865884176),(784,144296839210555928168030771995941166981159),(785,14352044320389790793794),(786,14499618272979467206722),(787,14794766178158820032578),(788,222655533981702),(792,3350847),(793,76471679349086047502598174),(795,119860593524822),(796,3252549),(797,3318085),(799,990910679572062229),(801,3252551),(802,3318087),(804,14942340130748496445506),(805,224307217989731),(806,14610298737421724516418),(807,125908847075476),(808,14905446628855839596585),(809,2990417),(810,262472305868950137102397882384),(813,9445746396616225054880),(814,80273342496875),(815,2150168177918171692144604718940204),(816,68725584339012),(817,756685010740740136),(818,1026900988382969956),(819,954843394345042004),(821,864771401797632064),(824,9445602263833614090399),(826,1134987379439861884),(828,1080944183911415920),(829,80273342496854),(830,80273342496870),(832,9445818456959310536864),(833,486444288650321940),(836,106114214781063),(840,8412584580857035210768),(842,47830098051079),(845,53332153081935),(851,711649014467035166),(858,47831507435527),(861,35737684967444),(863,99517144924293),(865,15053034108739421585474),(867,139103322153108),(868,1008886589873487968),(870,810728206269186100),(871,9445818439364506828960),(873,307042076661112988414421516332),(875,9335065917328412917905),(877,68726255132717),(879,138553499295951),(881,10847144905045612494854),(882,1139516820744937641),(884,454900949786730537),(885,454892702778163205),(887,56627600588807),(892,262463237744553761983627837444),(899,5838635027),(904,2150098844208105591415721020260358),(911,262463238002884740209226858500),(915,828744802392399966),(922,261368098385593237911627089525163514568768),(926,4362510384),(928,486444289120182308),(930,9445872508401713119436),(932,4362567711),(934,2048766033420227578026672261546020),(936,76169447894176891979923486),(937,131953475838004),(938,62126769553425),(940,32071357809863544139143469225896050718),(942,62125158727697),(948,3689691126247949647876),(955,62129655373895),(961,6308716575),(966,68725315878991),(970,62128715710511),(974,6308732987),(976,39035414544391),(978,8389378110),(979,51682885672982),(980,1643872141999194156),(981,53332152991775),(982,46733606690866),(983,67077793439806),(984,8302039248048467902494),(985,51682885394454),(986,50583374045204),(987,8389361724),(988,118761551470725),(989,4026966066),(990,8744711522236567945300),(991,9297884160865784561694),(992,60480052568134),(993,12950091770787864870978),(994,1049444273005002792),(995,1139543212447015108),(996,8389509214),(997,12818817134),(998,1153060607593291957),(999,120960776315085),(1000,391858250309730311),(1001,8389509182),(1002,105561505751093),(1003,6826056463444020297780),(1004,1080924390957080656),(1005,549493036447842323),(1006,262470492037476332793191841836),(1007,959370087072440467),(1008,140754468700221),(1009,8412584591855373484132),(1010,454896551270432809),(1011,9445746396616224669841),(1012,8117526740523471880228),(1013,62129319952446),(1014,105015844151461),(1015,855785096015585430),(1016,1044936279962443912),(1017,5839044627),(1018,6510305342),(1019,77380587593335931865440464),(1020,6308741171),(1021,16040648878),(1022,77380587593332631719485609),(1023,8892199939422498898056),(1024,68727664771125),(1025,8389402677),(1026,454896551270359060),(1027,30225949706249592599814150),(1028,1044953873959755785),(1029,8389492796),(1030,127558718496932),(1031,53332153090118),(1032,13540387581146570522690),(1033,2271904730338006202848682145497134),(1034,30225949706249592734105606),(1035,4362469407),(1036,1139543212245418148),(1037,2150190453584585897409895756611588),(1038,1139514621721690274),(1039,21285258609465676515223420663326376018293452767238),(1040,68726725247027),(1041,4630675461),(1042,103912238432364),(1043,5839167507),(1044,1026940575633997924),(1045,6510313559),(1046,454892702644117542),(1047,8389492828),(1048,54431530385428),(1049,50583374045237),(1050,1157564208629153856),(1051,486444289657053225),(1052,633901471333153050184327495884),(1053,563017031214440493),(1054,8389402718),(1055,62128917299217),(1056,8389361717),(1057,2751643665),(1058,10603995231),(1059,302091223419751159162976346156),(1060,1237012),(1061,563017029805252677),(1062,55531914371117),(1063,8389140542),(1064,5704589329),(1065,50583239565348),(1066,563009333223923732),(1067,563009333827764284),(1068,869298644079460514),(1069,68725651431484),(1070,1122324),(1071,29140078370836),(1072,6510329941),(1073,5704687624),(1074,58280626544725),(1075,696342),(1076,1819512527936503849),(1077,8264880003536931782708),(1078,58337681405931764137058449),(1079,1220630),(1080,2150190453584401461496005454520324),(1081,490918750682685448),(1082,1153060607592243248),(1083,434184),(1084,8389402711),(1085,633898145016036472503902929055),(1086,3556835333),(1087,68725651243059),(1088,53332152991795),(1089,62126769537065),(1090,92365487071272),(1091,8389402655),(1092,563017031214735452),(1093,563017031214342189),(1094,35738154770449),(1095,633893309312739995191319216287),(1096,1139516821281816738),(1097,130299712094256),(1098,8389140528),(1099,5192923325110599020957758645354656),(1100,14905446628856040955950),(1101,14831853662),(1102,1085473625552068770),(1103,68725315903541),(1104,60480052420678),(1105,495452589698629654),(1106,10773389486384832880644),(1107,8389320789),(1108,8892344059559182352544),(1109,62870636662092569238446216),(1110,67077793439838),(1111,563009333827960868),(1112,7121298999747529670705),(1113,869298644079460476),(1114,954849988260298775),(1115,60480052568102),(1116,77378373754336014173986961),(1117,8412562077158187901096),(1118,33551491928950896100589612),(1119,981897982156111924),(1120,9445872508950931742893),(1121,7584145475),(1122,62129655570480),(1123,67627347927110),(1124,9445746396616225038496),(1125,9445872500154570481824),(1126,855785095411523719),(1127,8389304373),(1128,563017031214735420),(1129,138549069316191),(1130,1135030815786934396),(1132,7181475876),(1133,9445818456959444811989),(1134,1324083581899038729),(1135,378344154771554310),(1136,846777897163235461),(1137,1153060609002873020),(1138,131955623321684),(1139,68725315715103),(1140,5839167519),(1141,9445818464106740195504),(1142,77380144655275690485457056),(1143,9445818439363701506207),(1144,1031425481885515909),(1145,7121294492298605027490),(1146,1080943079768596521),(1147,8389304385),(1148,56631627399206),(1149,68725315739679),(1150,12684599381),(1151,77380144655278989489987729),(1152,8855464055267173736489),(1153,8264902534729476866100),(1154,1139534415280119956),(1155,981897982156013608),(1156,8412431452974429012068),(1157,138545310736445),(1158,120960574455877),(1159,1008905279020638229),(1160,103366442524805),(1161,1747442840008957956),(1162,17614319690374701526303005923556532261),(1163,508963389318750249),(1164,101167217795220),(1165,62128917282893),(1166,141303352131649),(1167,62129320009798),(1168,7121289990348714803263),(1169,495455339417157668),(1170,6510256159),(1171,123314603042287727034376258),(1172,508967237811044429),(1173,65541),(1174,7584178224),(1175,51682885648403),(1176,56631627382820),(1177,25994340227052891329839108),(1178,981897982156210240),(1179,9445818463006959730857),(1180,89620801962014),(1181,104465952989204),(1182,794715),(1183,8265010639265697071200),(1184,14831853648),(1185,11732683208822041722910),(1186,53332421550111),(1187,5704507411),(1188,106115490029732),(1189,8892159398779313856648),(1190,62128917225549),(1191,1476534279),(1192,6308765755),(1193,1085469776657326242),(1194,56631627014151),(1195,15089990630237180117022),(1196,8187682863),(1197,7121289988699447361695),(1198,5838905375),(1199,1787975785739788319),(1200,869287647956426902),(1201,68725651284027),(1202,563012082607079492),(1203,138553766846531),(1204,16912310332),(1205,68727060865084),(1206,56631627227183),(1207,55528558764037),(1208,5704589317),(1209,8389361723),(1210,68727060791341),(1211,1153060609002537133),(1212,6308634671),(1213,62127776063527),(1214,4362469423),(1216,307042983687519092713074475052),(1217,14942340134597927993410),(1218,125906699329705),(1219,277330608654923736974124138512),(1220,72539681652918763341316112),(1221,32038858743756181790359570),(1222,105014904504479),(1223,3099395315889445421062),(1224,106115490029716),(1225,9445872497403442348194),(1226,14610298741271156064322),(1227,59380540940324),(1228,262473817100029646078455365636),(1229,4612109407376003186714),(1230,56631426293839),(1231,139101174407316),(1232,9445818464106471358633),(1233,454899300049502253),(1234,1080983771162443888),(1235,59380540940356),(1236,139101174407332),(1237,76170185763930494244798588),(1238,262470492037476332790708486148),(1239,1157493281471881280),(1240,8560262142083711697029),(1241,307042983687456031321362907180),(1242,876638),(1244,140754468700269),(1245,8188076111),(1246,633898146196754207207302111401),(1247,68723839205421),(1248,108312969494662),(1249,68916630846242718391238756),(1250,77380587534761645697310888),(1251,60479649619999),(1252,6510313503),(1253,18777495625973433720823837405930176548),(1254,972894630655205523),(1255,68727060881470),(1256,508966138433806377),(1257,103912238432348),(1258,119860458340431),(1259,1026922432013565992),(1260,463926291318947887),(1261,1468220762757849127),(1262,56631426162767),(1263,35738154803217),(1266,55531511914501),(1267,5839003679),(1268,563017030878896181),(1269,53332488675359),(1270,14315177864286972772396),(1271,959375034069352613),(1273,9445746394416597434527),(1274,68727060881502),(1276,1153060609002873052),(1277,1044961020786016365),(1278,77380144830940816776732848),(1279,896320791800627335),(1280,92365487046696),(1281,7969952820925654245509),(1282,7382720599),(1283,8412544059460069523588),(1284,7382687775),(1285,50033618206751),(1286,125909182677205),(1287,7010591507659120361606),(1288,9445818463007429894320),(1289,68725987041367),(1290,5704802357),(1292,434198),(1293,8389156914),(1295,47834460618805),(1296,7248584771),(1298,6510272579),(1299,55529833930793),(1300,125908578640020),(1301,1062977070777933988),(1302,1139543212447015076),(1303,12080816263),(1304,129757943210197),(1305,8449581680388555817092),(1306,7969952814327376527492),(1307,77380144848956864553558185),(1308,68010194893607205894095007),(1309,1139534415548391605),(1310,508967236401635369),(1311,77380144848956864620781744),(1312,129757741752484),(1313,1139534415280120004),(1314,5839167556),(1315,1777731),(1316,855787295844065427),(1317,103366241099924),(1319,16106971203),(1321,981901280825409620),(1322,262472003526792244406432153644),(1323,1076487868787589316),(1324,5838725128),(1325,10847149439983603220486),(1326,959366236768223379),(1328,6789194545579406041221),(1329,5839142943),(1330,51682885672991),(1331,123709555384525),(1332,563000534513369133),(1333,1468229559052197894),(1334,6510329933),(1336,1026913079789002789),(1337,901257829432699492432431382569),(1338,14832083004),(1339,959374482702573628),(1340,8892402627796626940069),(1341,2028404386586195586886435954900998),(1342,32038674249289998237229062),(1343,1008926177124515936),(1344,262470492037476332790507159556),(1345,454892702778335252),(1346,8560118009301034123397),(1347,67077793480783),(1348,5838725140),(1349,103366241099940),(1350,119687567288493311217205314),(1351,13503521126143398363185),(1352,8117540287063663362181),(1353,117110136447109),(1354,990909029164687493),(1355,9445746397715535364256),(1359,1237045),(1360,262474119257666047147430658054),(1361,62128917282833),(1362,14832607357),(1363,14831853655),(1366,68915708522567426532245669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690538,get4 s2690538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1430688dd116d 0x1ed42398649020a 0x6b412187370a8a 0x3b406180eb14c2) (w 0x62c17e82930e62 0x105439a881d03fe 0x1b1425384a1010e 0x12a43518725098e)) (q (w 0x11ce0c688cc835b 0x36403481ad0e71 0xca2034c8a7001e 0xc62e581410062) (w 0x1c5c38687230d42 0x219400780690d82 0x3c3eb88a70952 0x163c27a84d680d3))) (q (q (w 0x1e742ca82a709b6 0x2a820d6c5910b7e 0x3e4135858f09ea 0x18bc105805505de) (w 0x16fc1e0832d0c92 0x19240d6840b086a 0x10d42df832d0782 0x1e9c238845f083a)) (q (w 0x102c2c887a50f6a 0x25840c0825c81f3 0x1ae43d380ed0f32 0x131445481490f46) (w 0x21943ac804102a2 0x36407c800f0536 0x1060348a6500d2 0x62c06282ab03b9)))) (q (q (q (w 0x263423982930cd6 0x1b14545891102da 0x26343f74149898e 0x5460a482dd103a) (w 0x6b636287a701da 0x1ce40d68a650d45 0x1043eb80d901f2 0x1a82020c069001e)) (q (w 0x3e4391803111d2 0x1c5c38687d701b2 0x219403480410d82 0x6343ff4041801e) (w 0x3e617a82f080d3 0x6b607e80ff0d91 0x1074196839f0749 0x128420580d90f6a))) (q (q (w 0x15342e0426b894e 0x2a2c0b6898c85e3 0xe9617e87ee8653 0x83e40e820f0361) (w 0x432194c81d0651 0x49c2f582c10a2a 0x10d402a832f0bb6 0x1ed41cf88230816)) (q (w 0x10413587a701b2 0x1e9c0788a45010e 0x12c445f404184d6 0x287c0204127895e) (w 0x1704547830288bf 0x17342e3873889af 0xc0e4ac830289b7 0x15a227ac89f0081))))) (q (q (q (q (w 0x3c440a45158a9a 0xe7c20b832d088e 0x10d4020844780aa 0x165613587a70816) (w 0x105439b881f0121 0x10d41aa832d0672 0x136c47747358816 0x12dc3d186b90f7e)) (q (w 0x5544b0893889b7 0x141c04847598036 0x136c3ac80310d6e 0x105439a829901ea) (w 0x1541aa80ed0672 0x255a048c40b086a 0x22b41bf84db840e 0x3d43f5835704ba))) (q (q (w 0x117c1cf832d0e62 0x9ac20584350f4e 0x18ac07a82ee8e6b 0x25e40f285990c22) (w 0x1ddc2b585bf0b8a 0x1c9c55083b90782 0x118404887350532 0x3b421a80550b2a)) (q (w 0x9ac043840b0f4e 0xe7c20b832d09ea 0x5fc0d9409188be 0x5a413c4417950a) (w 0xbee17d87ec88c3 0x1e9c20584470869 0x95c2e48320888f 0x1fbc39388910f0a)))) (q (q (q (w 0xa6435682f70efe 0x1b643c3872d01ea 0x117c223846901da 0x13d404880410f4e) (w 0x1824326409184d6 0x244419426b830e 0x22c2007c00f0082 0x2274192404185c6)) (q (w 0x111e27d87928123 0x7140e3860b030e 0x1e4a0e2c5110a1e 0x71407b843906b2) (w 0x3c043840b104e 0x143c0c08446810f 0x13e43c941c58a22 0x37c28781070866))) (q (q (w 0x16fc00780870a22 0x3e007850f0a26 0xdc2043c281041d 0x20c4a541c786c2) (w 0xa062aa857c841f 0x231a205c5c713f1 0x256428a44478a8a 0x13d61ab843a88bf)) (q (w 0x1b1225cc5210971 0xd1427944c5898a 0x120c45f43458a62 0xb9c181451188f6) (w 0x13d625384f48607 0x19d2298c26306fd 0xa4a2cac0fd01fe 0xab449041918322)))))) (q (q (q (q (q (w 0x1d663d485288e6b 0x134a3bbc2390611 0x58c3ee43ff87fe 0x54c0aa81b28f4f) (w 0xd641ab8a808f53 0x1f162ae85d48f6b 0x1e523ebc0f7020d 0x1faa3cac619005e)) (q (w 0x1c413147ed85d2 0x20561bf8107021a 0xc8240fc02b04f5 0x95c29a882381f2) (w 0xd6445148278532 0x8bc53e483381ee 0x16dc28c883690cb 0x10dc0768726913f))) (q (q (w 0x231e465853c9163 0x5be13d816f0d05 0xbe246bc3df1359 0xbe62d883210a6a) (w 0x13ba29ac1410d3d 0xc821a6c34d02f2 0x92c0dc48dd847e 0x32c4cf47f18fe2)) (q (w 0xc614c803091d3 0x22b2372c6e501f1 0x100c20c49218b06 0x252e07b80be9273) (w 0x255e3c288e30ef9 0x105e14c818b082d 0x2fa4bfc45713f1 0x92445549b783fe)))) (q (q (q (w 0x278625780169157 0x15e610a820d0af1 0x170c2df82e51179 0x27c6257890693c7) (w 0xfbc4fbc4b10991 0x28761ef86d2942f 0x42a4d2c4af1349 0x232c0934a1f80de)) (q (w 0x3c42f14127899a 0x27cc28881269447 0x16bc1d58744824f 0x1d1650287dc8a23) (w 0x4ea522c2231131 0x56413a413b8a8e 0xd16280834484eb 0x26ca49cc5c71271))) (q (q (w 0x104450549b383ca 0xf8619783e09417 0x1162403c32f100d 0xcbc55044598532) (w 0x131e4cf84c6949b 0x69a25cc50d0971 0xcbc3da41a78a1a 0x209e2e488268f6b)) (q (w 0x52209dc50f0275 0x9f40434149852e 0x9f61978620810f 0x211a053c3bb014d) (w 0x23644e54621936a 0x201e0278806908f 0x1322263c297098d 0x20724e5c4af08f6))))) (q (q (q (q (w 0x15542bf4a5182aa 0x12a43f64a5f87e2 0x299652b85768fdb 0x15a2537c5010f8d) (w 0x1ac1b84a8183d6 0x88c30d4a8f8216 0x20741424a99845e 0x2a764e588289537)) (q (w 0x2a8623d84af0999 0x5ba51cc3ef1471 0x99c13c416f82be 0x9ec0b280049553) (w 0x111421a4aab8ade 0x29ae322864914d6 0x29ac22280f7086d 0x622222c3df0c92))) (q (q (w 0xfdc2654189809a 0xc240cd827a94d7 0xab44db8890955f 0x2ac634d84be936f) (w 0x2aaa559c3c107c1 0x29141834ab5857a 0x1b8a522c02f060a 0x10f43f346e382ba)) (q (w 0x12c404a81388fcf 0x11ec2418a52956f 0x4e41e580b69573 0x1d433f43cb812a) (w 0x43408380f50d3e 0x2a140fb817e8cff 0xaf41824abb8366 0x95c4138580957b)))) (q (q (q (w 0x2b06117802e957f 0x138c27083a114a9 0x162c13787f905e2 0x9ec13c82650b0e) (w 0xac4160861884df 0xc1456083089587 0x10442cb844e9583 0xb1c30c444f8942)) (q (w 0x58c0024597856a 0xb42714ac584f6 0x2b040de8898958f 0x99413b4a45948a) (w 0x2b2e2408a0c9593 0xaec13d81e10611 0x1d060af87408577 0xe4c00e80210669))) (q (q (w 0x29121a7c351069e 0x125c53689b5088a 0xd4624b84bd097e 0x111619783310869) (w 0x10ec2f7806f1565 0x3dc50f4a458216 0xf042088986943f 0x10ec42184370bde)) (q (w 0xac43ca45ef892e 0x19423cacac10582 0x82c4494ab385ca 0x29b402788d69127) (w 0x1eac505810b097e 0x27aa46bc0f50932 0x104421b4acd88ae 0x8e43424acf8942))))))) (q (q (q (q (q (q (w 0xab43744ad1846a 0x1ba4065890c95a7 0x18fc13d490d82de 0x186c1ce463f8dd2) (w 0x9ec133898e873b 0x2b5e23e842495ab 0x269a56cc95d0d61 0x265a56dc5190672)) (q (w 0x162421a4add82be 0x41c06b894a95bf 0x20c0dc494b81ae 0x1fa2570c18b028e) (w 0x114c09c47e98b12 0xf2e04983cb0262 0xc821b2c3650afd 0xa0a229c2570536))) (q (q (w 0xbe2571c29b02da 0xbe616c82570536 0x2b960f888e302f9 0x10ac213850706c9) (w 0x19c44888ae486cb 0xb6417c82951352 0x5c074842a85f3 0x2b9629b834f0042)) (q (w 0x1bfc3be8add0efd 0x20da573c71715bb 0x1f844864ae98672 0x175c01688de95d7) (w 0x2604334844f0226 0x119453981610742 0xb1c3a1877f15ce 0x1bfc3be815f0616)))) (q (q (q (w 0x120448641138e2e 0x252a163c4810fc2 0xab43f0c89103fe 0x24363a386dd0f16) (w 0x1bfc3c087431295 0x22440ff82ad0e2e 0xa02539c8e30db2 0xa061698891113a)) (q (w 0xb644d482951559 0x2b9e0658a88955b 0x1b6417c899f0d5a 0x157416c895695db) (w 0xfe4347495789b2 0xfe610e82330afa 0x21be21e886f1209 0x183a577c8910b65))) (q (q (w 0xda41b382150696 0x72c213842b06ca 0x85636c8aef04ae 0xa6407c88490fdd) (w 0x32c36c8aef0396 0x29fa10ac7cd042a 0x27e41b2c47d090a 0x95c283841686cf)) (q (w 0x141c3d443698396 0xa0a23ec2570532 0x183e0a982d90536 0x21264e5895d0d45) (w 0x1e3c578c0d702dd 0x2bcc51d872095e7 0x1ada579c4810e12 0x1bb4390895d0062))))) (q (q (q (q (w 0x2bde06180e895eb 0x2be621e83fb0991 0x290a4fbc3f513ed 0xfd41404a43869e) (w 0x2bee19c83528503 0xcc32887d10bc5 0x9ec2c6826504ce 0x57c46c87e50dd2)) (q (w 0x2bfe4d18a7c95fb 0x1cf2580c9550b1a 0x41a39ec2bd15fa 0x2b3434f4afd81aa) (w 0x1bd455682f91182 0x1302566c6bd0de6 0x87c1834b0388da 0x2c1e5368a4c960b))) (q (q (w 0x21a649e864910d1 0x21a2584c0d504c5 0x29b4585c4bf0d36 0x2c3e5618308961b) (w 0xdfc4c380710bc9 0x43438387d71623 0x12fc536893d01ae 0x13544ce87d7892e)) (q (w 0x1c1437b855d0e06 0x9b45664b138de6 0x115c44f4acd9626 0x3c53684bd131e) (w 0x227c4c78ad2913f 0x1fa421b87d1017a 0x12f422b816f0196 0x125c0af800f14da)))) (q (q (q (w 0x227e58480b2817b 0x2b4e4ce898706fe 0x17bc38d84d5127a 0x29b44da8a250aba) (w 0x115c3e68497097e 0x2b3405e8497097a 0x1cc426a8ad2817b 0x29b425f893d0bde)) (q (w 0x125c4da8a250aba 0x2ca05ec0bd159a 0xc943488acd81ae 0xbd448685ef01ea) (w 0x12f422b8aef048e 0x1e2c2ae8a6d097e 0x1c0424b87470dba 0x2a2435746918e5e))) (q (q (w 0x166c3f182f90196 0x1cbc34887190dba 0xedc08940bd817a 0x9b4575845706ca) (w 0x1bfc2ae800f0b36 0x1c5a089c0bd0efa 0x2f4396811315da 0x265c4ce87a6817b)) (q (w 0xb9c4d9870309aa 0xaf449e83050612 0x25444da8a250b36 0x44e24b8a6d0aba) (w 0x2aac4d98271132d 0x1cf408942718612 0xb044ef4113944a 0x1a6c4c387dd05f3)))))) (q (q (q (q (q (w 0x115c4c981ff0d23 0x24f425f84bd14da 0x28942ae86bd0de6 0x1cf624b8951136a) (w 0x25444da8a251619 0x2f4089873d092e 0xc2411989868227 0x29b434d82bd127a)) (q (w 0x1d1c3c5855d097e 0x1a4239ec4970e02 0x254425f8a6d127a 0x264c0ff8691892e) (w 0x15743a386dd0f16 0x125c44d873d0e32 0xc62089c0bd0226 0x2c3a18cc6290e0e))) (q (q (w 0x3dc522473d8ca2 0x1c00081610f4f 0x1cf64a8873d0632 0xb942de838d0e99) (w 0xe3626a8309060a 0x265c219819711f1 0x18a428c8107021a 0xe341568ac30b6e)) (q (w 0x1cf425084a702c2 0x26ce1a58a948fc7 0x264c0ff87e30efd 0x1e043a18aeb0e2e) (w 0x2f43be86ff0db2 0xb9c5824a458226 0x18a42198106952b 0x1d32569c1610f82)))) (q (q (q (w 0x16f408683070336 0xac45618ad30c52 0x1dfc26a8161071a 0xedc54a873d0942) (w 0x1e043a18a4506ca 0x44c05e877d0dfe 0x2d40fc8036817b 0x125c44d89f88227)) (q (w 0x255c539419b817a 0x7720fcc19b017a 0xfe418442498492 0x27e405e438d8aaa) (w 0x1d0c54a894a87f3 0x1bfc38b82ad0f02 0xe3440e474d8e5a 0xab41fc83650e9a))) (q (q (w 0x1bfc36c80bd0a5e 0x238c0cd81f90e5a 0x4f405a40bd817a 0x257434f80b58126) (w 0xb4c4488685049e 0x1c2437a86f3107e 0x1cba0cdc4970d7a 0x7e61568741121a)) (q (w 0x265c0d181890339 0x1e0c30d815b0456 0x2d4350415b936a 0x19241bf860d02b6) (w 0x1a1c0ff824f127a 0x1b0441f82d31122 0x7e439087190e1a 0x146425f869b0336))))) (q (q (q (q (w 0x14f41da83ab072a 0x125c4da8a2503f6 0x274439840b58b5e 0x1bd439787370a32) (w 0x2f405a85af05b2 0x93c04b8036816b 0x56e22b8a00806f 0xb6c16980371121)) (q (w 0x2d655380b4806f 0x22140c4c89b0b65 0x2a9c05a85b28337 0x62624b8188816b) (w 0x2b042b18a050c91 0x21a438441f98612 0x12fc536869b03f2 0x125c4a889b5144a))) (q (q (w 0x93e05e80b5055a 0x29b43ca893d0c91 0x2894586819a871b 0x93c24b8951136a) (w 0x32c32740b5816a 0x44c29b85ae8337 0x1a7c049c093027a 0xf74342824512ba)) (q (w 0x224424b84bf107e 0xb64379815b0d7a 0x1f820adc7090dea 0x289415689b50dda) (w 0x250c456424f892e 0x26d44a543958fd6 0xab40ff8497144a 0x97426d88ac8757)))) (q (q (q (w 0x24f4370837f0fd6 0x257412783ab1122 0x26d425f8a6d0d36 0x2822127c497144a) (w 0x24c35043ab8ea6 0xf7434382450756 0x12f425f883f08ae 0x93c39086c11122)) (q (w 0x2d416c815b092e 0x16144584093817a 0xa7439880b5915a 0x35446b415b84da) (w 0xe5439842459512 0x249c0ff8631048a 0x56c386893d103a 0x1b143928497097e))) (q (q (w 0x2f404987370e66 0x56e4748a888127 0x93e25f869b0fad 0x21a2049c0930311) (w 0x29b44a8879b0eae 0x1c2424b84bf0d36 0x18b20c4c093017a 0xf7c1c6429d8392)) (q (w 0x125c4da8a25097e 0x2312049c0930312 0x66c13b41899372 0xc2c0ca84fb0b16) (w 0x1df43bf85450312 0xab416c87170626 0x24c37f80bd0f0a 0x3840c285e48337)))))))) (q (q (q (q (q (q (q (w 0x56442f819d01a6 0x15ac1cd837f0da6 0x34e2a288c5140a 0x1ab409e83f30225) (w 0x8dc347895d012e 0xedc3bf80d3043a 0xc4c0cd848506ca 0x166c16c88910e2e)) (q (w 0x1bfc36c87810e86 0xab405e80930f0a 0x1cb444186fe81c3 0x2f43c282ad01c2) (w 0x44e2d980e18126 0x99c019881b0efd 0x1ba413d851f04ca 0x1e043a187410fca))) (q (q (w 0x211a019c15f105a 0x151426a8183140a 0x20b401982b50efe 0xce0af83b70e86) (w 0x14742b082650e89 0x8ac11087410fca 0x35c177826e82b3 0xad4308862b12ba)) (q (w 0xcc110822b02b2 0xedc3c0874302be 0x2a2433886ac8067 0x24fc55680cb03e2) (w 0xd9401987170b36 0x1e1437f877d0226 0x24c39680e1017a 0x1ab417b88b88067)))) (q (q (q (w 0x87411b868f12ba 0xd941db877f01a6 0x1e043a1859b0226 0x2f404987850dfe) (w 0x24ea089c4d901c2 0x5dc065819d01f2 0x21ac49f829502ae 0x1cb438b86d90b36)) (q (w 0xa540bb882282b3 0x1c5c0ac821d10d6 0x1b642cd80330226 0x24c39680e10dfe) (w 0x1c00087a68067 0x231456185bd0632 0xc1c54a83090ad2 0x8d43c087430a32))) (q (q (w 0x1e1401980e10b62 0x1e04986ff017a 0xe540c3860b0c59 0x1fac5048359040e) (w 0xce2a2891f116e 0x1a441738979060d 0x1c1437b855d110a 0x2b0c44985b48127)) (q (w 0x2f61848307055a 0x35408680270245 0xab40908648804f 0x2c0a05ec309017a) (w 0x227c4c340e187c6 0x12fc34d837f0bde 0x44e24b893d14da 0x15742e489af0e66))))) (q (q (q (q (w 0x48625b80070b36 0x57c3f28ad50dd1 0x616039826282b3 0x24f4083810d124e) (w 0x7c606b819b897e 0x26b2089c79b0225 0x98c083810b00de 0xc66039892a84df)) (q (w 0xd5c3e0426f84de 0x254458543ab8a8e 0xfe62fc879a87e7 0x2ac21f9c49707e5) (w 0x89c1844485892e 0x81c1ca42c18582 0x1c0c1cac25d0fd6 0x24f4313862d048a))) (q (q (w 0x221438286f71562 0x1c37a85c90e12 0x9164428a6d096e 0x82c2a941218242) (w 0x15452644db8b7e 0xdfa29ec435086e 0xf7c4da826f84de 0x12f425f811308ba)) (q (w 0x9140908497088a 0x44c24b8a6c8227 0x123c22e84bc8227 0x26d41f980928243) (w 0x262413188428127 0x1e5a122c79b06fe 0xee421a8589133a 0x4843848319048a)))) (q (q (q (w 0x24c2228a6d097e 0x24e0898a6d088a 0x9161aa8433151d 0x1c3e284970125) (w 0x24e08982ff096e 0x1712089c5451409 0x172451b43f385da 0xf744a089f88ac3)) (q (w 0x14bc28185c90ac2 0x143428787d88ac7 0x17e6217858e8bdf 0x1792120c2411121) (w 0x26b2305c0db019e 0x29b421d83b908ba 0x2c0a313c4bf097a 0x1dc3138a8d07ca))) (q (q (w 0x3342ee85db0bd6 0x1ff420b40298052 0x172412b850715de 0x10bc27c43e58ac6) (w 0x26d412745638b12 0x2814312424f888a 0x17ae1ca85450c56 0x29b44ae824f07be)) (q (w 0x93e22289b5097e 0x12f41ee845707c9 0x189e3608093097e 0xa6431380b50e41) (w 0x93e049824f0e1a 0x24c39886e107c9 0x12f422b84bf07ba 0x90418f43e5849e)))))) (q (q (q (q (q (w 0x257435882f7027a 0x20fc34982550106 0x12fc1ee83e50f2e 0x1c6c39886e10532) (w 0xa2041c093049e 0x42c083843b009e 0x5945634029888a 0x25e4134424190fa)) (q (w 0x111409086910c92 0x622127c48514da 0x7e43f585d50602 0x26d4242824f0aba) (w 0x12fc22282ff096e 0x20c25e845714da 0x12141a887d684d3 0x111413487930e36))) (q (q (w 0x114a041c4970106 0x9a616c86e50b92 0x3b407a81510d45 0x5462cd84c5052e) (w 0x1ed403580d50209 0x104c283843b0372 0x254c0c58105886e 0x54414b82d5103a)) (q (w 0xd462cd84c504d2 0x4142d985710b69 0x292c072866b031a 0x9a449e815106a2) (w 0x166c2628a93052e 0x115c53680930106 0x4042da4105897a 0x26140ab878f09aa)))) (q (q (q (w 0x41439b82d91352 0x20c04984bd08ae 0x18c450483948203 0x4060808545090e) (w 0x24c04182970169 0x1b9c39982690f36 0x40604180930202 0x404082c9b5049d)) (q (w 0x1fbc528829282a3 0xa5c156830505c6 0x281418080bc849f 0x12142a281f90fd6) (w 0x12f4536845702a2 0x2f608089b5097e 0x11ca080c5051019 0x125c05e4151931a))) (q (q (w 0x7e60b989a8817b 0x2c1a05eca250179 0x2ac407a843b1416 0x19f402486890d62) (w 0x1e4c398899f01ca 0x24c04180bd1526 0x3b412785b2817b 0x15742ea89b50052)) (q (w 0xbfc25e8457020a 0x20c0c984b7017a 0x1ffa014c4970126 0xd2440c40838af2) (w 0x2f623989088127 0x62c0c689c31535 0x1782082ca93052e 0x5a42fe85d70e9e))))) (q (q (q (q (w 0x80c132826701ee 0x9dc08382bb04f6 0xaf406b8309060a 0xc0640f810c849f) (w 0x93e15e80d7049e 0xd4639782c70e19 0xc1418486291565 0x1c1c2f143e5821a)) (q (w 0xb9432884538c52 0x24a262c3050612 0x584377877d02ae 0x114c56140938052) (w 0x24c18c8a95098a 0x1dfc00386ff106a 0x24e01487430f02 0x1bd21a8c5c706a1))) (q (q (w 0xb1c35045358a6a 0x14d41a881410d5e 0x171c340886f01ea 0x2992163c0930902) (w 0xd4629783490a02 0x27dc4e582cf1269 0x2ab443780f50d46 0xd4424082c71182)) (q (w 0x24c2e3843d0806 0xb3e21e82ce858f 0x1a7c4fb89cb120d 0x1aba2b8c5c713ce) (w 0x2a544f386b10fc6 0x272c39e88288af3 0x11144da857913ee 0xb1c1678571152a)))) (q (q (q (w 0x100c46d848d06a2 0x24c24085c7087a 0x1664115829c8127 0x22b40c483950306) (w 0x247c380429d84ba 0x7ac18442c78e12 0x28f41cd80a70da6 0x151411a8a05118a)) (q (w 0xe563148ac286a3 0x282424685350999 0x1c2438080330a8a 0x1bfc37a85cb0902) (w 0x285c34f45718052 0x2b5c2a28a091486 0x1bd42e585710692 0x1bfc21e84810e12))) (q (q (w 0x1d541f545718052 0x1924312802f0cae 0x15a42b5851f0a3a 0x28e41a189f08af3) (w 0x101409f836d0996 0x281434f857915a2 0xb1c2a287ed06aa 0x1bdc28487010756)) (q (w 0x10f424087090e0a 0x24c2b880290dfe 0xa437f8481141a 0x49415385f8858f) (w 0x147413e85eb0b32 0x247c45b8a050a3e 0x13542a28a0913a2 0x1df448e827d8756))))))) (q (q (q (q (q (q (w 0xb1c3a187810f0a 0xa9e00380930052 0x7a432b840d0345 0xe6c05386d30c4a) (w 0x151450288c50ad6 0x160c0568278881b 0x18ac17785c10b0e 0x1ad405f82b50c22)) (q (w 0x1e043a180ad81ae 0x1c5a2b8c0291412 0x1a3c09e85710c66 0x87411582370442) (w 0x151450486ad081a 0x1e043a1859b0e5a 0x1c48e84d90052 0x24c15380290f0a))) (q (q (w 0x50c3f34007858e 0xa9e57987368457 0x28243508141024d 0xa72093c70d0ea6) (w 0x66428681090866 0x247c45b818913a2 0x120416385451412 0xa9c21e89050196)) (q (w 0x1f9a0c4c093000e 0x103435789010282 0x1e2c39785451412 0x166c15381890e8e) (w 0x1c24082c70052 0x9f439741898126 0x172c39287330e6e 0x1c16380930312)))) (q (q (q (w 0xddc02e836c8313 0x2b0c2de8ad28333 0x131454a873d060e 0x5843ab83f912de) (w 0x123439e41618f1e 0x87c202813f0996 0x279c35b816111ea 0x10f424087570f1e)) (q (w 0x24c163818907f2 0x28142bc4161800e 0xa41d588c30a8a 0x58411a809307f2) (w 0xd4210fc2c70312 0x6240b0821f0e8e 0x1c56582c70b36 0x58651d871a800f))) (q (q (w 0x172c48280cb02de 0x1e2421e84810e06 0x62601480070efe 0x41c54a8a231585) (w 0x1b1c06586b5098a 0x624398823512de 0x1e4c3a587030f12 0x1c3bf80930f2e)) (q (w 0x1dfc2408a0d0052 0x2afa003c029000e 0x141c1f885810b5a 0x1cb412b821506ca) (w 0xa441a80070db2 0x11f420b8aee8127 0x1f3400382570902 0x1c28384030ffa))))) (q (q (q (q (w 0x24c2408029106a 0x24d450b86a28313 0x10f4437884901ea 0x20d424082cf0806) (w 0x2b6c52b42158052 0x264c12189a10b02 0x10f420182150e1a 0x624362872f0a0e)) (q (w 0xa441a80930902 0x99c2ed4093800e 0x16ec0c3858f0c0e 0x286438b41898a2e) (w 0x1ab44b081ad1526 0x22dc50484330302 0x1e142a28033123e 0x1c0c980290efa))) (q (q (w 0x10cc48f42158126 0x9b457a81070066 0x12043e6421f8326 0x32c10f427d8b96) (w 0x20a210fc43d120a 0x50450b8aa11196 0x1e3c2a28a090d5e 0x10f413e8127043e)) (q (w 0x1c10a84810b96 0x147413541278126 0x52210ac56712f6 0x1ec23980ff010e) (w 0x131c14b80e50cd6 0xf745488a190e1a 0x604351843d042a 0x2814219835506b2)))) (q (q (q (w 0xcc48f88b71412 0x1cbc24083ab0a8a 0x1b1439287330e6e 0xa404981270e5a) (w 0x2312019c0070326 0xd6453e81a7045e 0x247c1d588b7140a 0x21e17382e50a8a)) (q (w 0x16fc1ac858715fd 0xb9c17288b70f82 0x10ec58084348127 0x36c2b7412789ee) (w 0x158c1ac818914fa 0x13542de88b70f82 0x2a6a0a4c2e705ca 0x6b436487ef01ca))) (q (q (w 0x1b6414b8a9308e6 0xd6406b8ab4842b 0x524049812709fa 0xb9417382150e2e) (w 0x1e043a1819305c6 0xa44f386ad09aa 0x9ae17e8328843f 0x1c5a10ac6d9042a)) (q (w 0x1ab410f8215157a 0x87e014877d13ce 0x1ecc20989a30e3d 0xe84138427d886e) (w 0x22640b184e3132e 0x10c42f1858f005e 0x13f41ac827d01e2 0x26d404985b9024e)))))) (q (q (q (q (q (w 0x90417382e509aa 0x236c24684450127 0x166c55e84d50aba 0x264a093c4810b8e) (w 0x1a7414b81638fde 0xe4c0b1427181da 0x9c450b84af052e 0xb3c46d80ed0f62)) (q (w 0x171c240843d10de 0x8744d0416385c6 0x12342e283070a86 0x64c093816311b6) (w 0x1c10f85c70902 0x2a72093c03313ce 0x10f41678403142e 0x49c35785c70902))) (q (q (w 0xcc003821f13ce 0x3dc1ac843a824f 0x87e209892e82c7 0x13543cd81490125) (w 0x59421781888127 0x22dc46c89b506b2 0x24c2a28087123e 0x166c0c98abd09aa)) (q (w 0x3943634093949e 0xa5c54984730cf2 0x5263c287210d6e 0xa4c23980fd0cb9) (w 0x71435982971526 0xb8c0a480870e3a 0x293c4f381930052 0x5b40a88678810f)))) (q (q (q (w 0xab45258a8b01ca 0x1adc14b8a93060a 0x21920a4c6ed0e42 0xd64289857912da) (w 0x1ebc50288b7024a 0x5242a283ab123e 0x64c0148093010e 0x93a043ca4f13ce)) (q (w 0x1c04380938326 0xa4a0a4c1270066 0x2a4c082826b017a 0x1abc0a4871913ae) (w 0x49c4f380870dba 0xce00381930066 0x95c2b08a3f06cd 0x1cb4281852f106a))) (q (q (w 0x10cc0e88960810f 0x141427540bd81da 0x159c1ee8244820b 0x2f445181050a32) (w 0x282435683490a0a 0x1cb414c8545016a 0x21e01480870f0a 0x24e04384d90125)) (q (w 0x1c5c4f382150d59 0x2b2c01480870126 0x2b62019c0070066 0x1c0b086e10062) (w 0xcc014877f0902 0xb9c07b8aaa810f 0x2af406b82bd1432 0x1e243c9874b0127))))) (q (q (q (q (w 0x2f601980870e62 0x3940b681510cf9 0xe9440e8a9b1516 0x1b840768a93052e) (w 0x1ac405e871b10de 0x1c043873113ce 0x283401480330efe 0xa4019877f0902)) (q (w 0xf9407b810a800f 0xce30786c48053 0x23c2043c15f11b1 0x21c3c540bd81ce) (w 0x41628c89e8810f 0x49e25784790995 0x1e420a4c4b114d5 0x5463c3876d075a))) (q (q (w 0x5864ee83bb15bd 0x22720c4c5cd11dd 0x23b443d888f05a2 0x31c1548118838b) (w 0x283428840c7825e 0x21d208cc47b0806 0x1a2c201876b0472 0x11ec00780070e52)) (q (w 0x8563bb877883a3 0x744201872b0d1a 0x50415684c9027e 0x91623d85b3099a) (w 0xbfc26484050289 0x9ae122847b099a 0x8942f185970009 0x4342b6804b00e2)))) (q (q (q (w 0x1d437e42719432 0x1154063810d0fde 0x16cc448830d062a 0x133436a872b01b2) (w 0x1a34135800f08f6 0x3c23d84c9080a 0x1ca4003872a818f 0x1c4c4ae875e84d7)) (q (w 0x1aa426681450f9a 0x31c2028119048a 0x1792063c47b0992 0x4661bf80ef01e6) (w 0x1d7a0a2c2990fdd 0x1bea063c0c7087a 0x744345803100ea 0x1aa436884cf0986))) (q (q (w 0x11ec06b810d12ba 0x91606380070e26 0x24c15e8aaf049d 0x43412281410e52) (w 0x1c4c06b895d0d52 0x31c00387670e76 0x1fbc0978454848b 0x1bec097c297131a)) (q (w 0x1b4440e82dd00ea 0x4fc345847b0b66 0xa437d427d800e 0xb74156827d025e) (w 0x1b4440e873b0ece 0xa623d85b3000e 0xa426784c303a1 0x9ac00389e70d52))))))))) (q (q (q (q (q (q (q (q (w 0x31c23d82451476 0x31e059868c8053 0x4fc261412f8dfa 0x916007871483a3) (w 0x139c0bf427d8e26 0xda20bfc1b90362 0x26c10d85570816 0x1fbc009817f00f6)) (q (w 0xc3418b88910316 0xe2c2d985af05b6 0x5042e5847b0f9a 0x2b3437e409b8286) (w 0x1aa20bfc7150d1a 0x3c003827d12ba 0x5042e587cd053b 0x11ec3e6809b02fe))) (q (q (w 0x199a04dc1430b96 0xa9e003817f801e 0x7c00a801b0daa 0x4ba04dc09b058f) (w 0xc542d9412f81b2 0x26e2e5847b0136 0x43403789b70b65 0x1c5406b873f0daa)) (q (w 0x172c23d86fd0f9a 0x1b542e584590eea 0x12bc14e409b8136 0x1f3404d800f0052) (w 0x20b204dc5cb08f6 0xc9410e896f10e2 0x217c3b282f7055a 0x35c14e827b04f2)))) (q (q (q (w 0x1d9c39d826d02be 0x225a18ac0070df6 0x1c4a194c459052a 0xb6c4634367800e) (w 0x16cc2d7843d0d02 0x1d8a1b4c5cb0902 0xca41b38369062a 0xa0218ac5cb08b2)) (q (w 0xa062e588e30a5e 0x217c06982210159 0x2b647280d712ba 0x2ae41db82810ed6) (w 0x1cec18a84d90b36 0x172c22c86fb0ece 0x34e3b282ff06ce 0x14dc52983b70159))) (q (q (w 0x34c4fc85af0ed6 0xbfc2cd83670eca 0x1cec18a84d90136 0x172c22c86fb0ece) (w 0x5dc07c8322815b 0x34e4d4829505b2 0x16bc572843d0cb5 0xc5406980ad0902)) (q (w 0x1b42056c5cb0136 0x9a41d840d3800e 0x1aa2140c2d9052a 0x34c056814102b6) (w 0x28641b3415b800e 0x50435480f502b6 0x2b600380d3015a 0x2b451d84810ebd))))) (q (q (q (q (w 0x56e0c0819e81a7 0x1c5218ac0ad0ebd 0x8ac346432990ee 0x120437e832900ea) (w 0x2b406983150b96 0x224454f87ee81a7 0xc5614c822b861a 0x172c194c4810b65)) (q (w 0x116414c87150456 0x2b406986d50b96 0x1b9446e89928457 0x172c36a822b05b2) (w 0x12040698299015a 0x2242056c0ad0ebe 0x34e14c830d0fde 0xc3c12583170555))) (q (q (w 0xaae0f385c08457 0x3e20fcc1f90501 0x6042db82930a76 0xf0431b88b70906) (w 0x135452d835b076e 0x176c30686410ee6 0x26c2e580bb0bc6 0x1cfc36a82990326)) (q (w 0x1dcc05288c48177 0x1464413877904e2 0x2864077873f0daa 0x120c4ea8998814b) (w 0x77c05285b708ae 0x46c115832101f2 0x1c403680ed0176 0x1dd404d810d1432)))) (q (q (q (w 0x1a3422c80310d56 0x1b5406c82990dae 0x15a2036c00f0b96 0x151428c80a50462) (w 0x1de408687730b62 0x1dd4036877111c6 0x1b5c34680310d56 0x7e438a80d90532)) (q (w 0x2b400785cb0daa 0x11640fc8715062a 0x2b400785cb0daa 0x37c4cf87148063) (w 0x31a036c00f0196 0x1bf436a82950dae 0x2b4007806d0062 0x2ee12d8418814b))) (q (q (w 0x1cfc36a89b70b61 0x31e2e586fd0e2a 0x15b420f839707d5 0xc942d9821d08ae) (w 0x1aac4af8659006e 0x3e431b83b7156e 0x31c28c85390a6e 0x26c25b80bb0ef2)) (q (w 0x12c076873f0eea 0x101436a8143020e 0x29408680750d1a 0x3c01886fd00da) (w 0x177a01bc5cb015a 0xdc538806d08ae 0x3c05287150062 0xdc3b8816f015a)))))) (q (q (q (q (q (w 0x1b401886fd0b96 0x2b400780a50e2a 0xde17682f08063 0x1b631b800f14a5) (w 0x26e24d854b0b89 0x41c086804b1331 0x50c05b40a593ca 0x2ee1698a48815b)) (q (w 0x13f2063c2c904e9 0x2554085804d009e 0x3be007872a809b 0x14b2014c4af0051) (w 0x24a208dc61b0cde 0x12343e4416f87c6 0x6260a0818883bf 0x55c2c3810509e5))) (q (q (w 0x41615f827b04ee 0x7e600780070ec1 0x8ae14d88590509 0x9c638a800704f9) (w 0x12b213ac2570f51 0x115c2d342818f86 0xd9e1df87dc862b 0x20321b4c40f0835)) (q (w 0x23221cbc1530a02 0x276c27c43a588fe 0x18f419f43b189f6 0xa5c0c8867c87cb) (w 0x55400d8015003e 0xfae24689f48323 0x1b72205c4790999 0x14640a988d11482)))) (q (q (q (w 0x1bc4156840d8b46 0xb1c3788591058e 0x8d40c886bc8833 0xb14083830901da) (w 0x10640a982890196 0xb1c378800f0cce 0x64600d801f002a 0x10640c889490d89)) (q (w 0x540a9800f0cce 0x5433d801b003e 0x10320c8c01b003e 0x3c33386f10b22) (w 0x6c00f8015054e 0x10660a48392881b 0x64436682cb0819 0x7c00a82a70de2))) (q (q (w 0x7c00a867b0036 0x3742f141918036 0x190c1d840dd81a2 0x28ca217c64d081b) (w 0x18dc0078667087a 0x6441c783830712 0x111620280228863 0x9b421880ab0cc9)) (q (w 0x10c615386748157 0xe0c1c486370156 0x106a055c191071e 0x146c341445588ce) (w 0x185448b867c88e7 0x36c06787d10bba 0x29a413c85830b0a 0x197422b88210b42))))) (q (q (q (q (w 0xa9c33a844d0656 0xe3c1c183890c6e 0x1f444c744ad8322 0x13841cf80cf0b12) (w 0x19942728473115e 0xa9c33a84ad0c9e 0xe3c31b800f0cce 0x12b60c883830712)) (q (w 0x130e41484890c9d 0x199c05582a702be 0xe0c1c48637001e 0x130a263c191071e) (w 0x2ac26384ad0a36 0x3c33382a70cea 0xe0c1c4838f0c6e 0x2ae13680e90322))) (q (q (w 0x41c02680f10bd1 0x1f72256c4d5021a 0x89411884c3892a 0x142c2b684bf08b6) (w 0x130a118c3e91546 0x12fc102846b08b6 0x130e2b3856d0982 0x237c2f480cf0959)) (q (w 0x13544d3804d0482 0x113411883e30cfa 0x18dc15386750a36 0xe241c7865d0656) (w 0x8c605581910706 0x8c42b686db0985 0x146c226832b0cba 0xe2431b82a70cea)))) (q (q (q (w 0x29fc0c8838f0706 0xe0c1c4838f087a 0x3a2118c4150322 0xcd451a40e984da) (w 0x14fa226c19104da 0x20a415384ad8a0a 0xcd42ae844d0462 0xe0c1c4838f0c6e)) (q (w 0x2ae05586630322 0x2ac118c17f0c6d 0x6441c48383071e 0x8c61c782308157) (w 0x169c0ab82ad1515 0x1994226c51b115e 0x11bc2ae853f0987 0x3c333843d14fe))) (q (q (w 0x19d419a80ab0d9a 0xe241c78637054e 0x130a263c1910706 0x29fc23784c70a0a) (w 0x3c3338675087a 0xe0c1c48637054e 0x2ac3668191071e 0x113425688288987)) (q (w 0x199c261842508ae 0x15741538675001e 0xe241c78637066a 0x2ac36681910706) (w 0x1d4222836e8157 0x32c244810d00d6 0xcdc19a838f0852 0x3c33386630706))))))) (q (q (q (q (q (q (w 0xe3c21e8488854f 0xa9c2cd81910706 0x3c333859b0156 0xe3c1c183890c6e) (w 0x123c29842a78322 0x12f4070810707be 0x29fc06583190982 0x19741538a0d0c9e)) (q (w 0x199c05586630656 0xe241c78637001e 0x1992055c1910706 0x29fa055c0ab054a) (w 0x199c212846f087a 0xcd40558457001e 0xe0c1c4838f0c6e 0xe3c31b84310322))) (q (q (w 0x2ae0c883830712 0xae4166845f0fb9 0xa96468847708c6 0x53e1b6814f0a7d) (w 0xa9e12f854b0f91 0x186c25c82cd0b45 0x1734204814c8863 0x8a443985a2829b)) (q (w 0x2a1c1524229859a 0xa9628d8591105e 0x102626a851713b1 0x2672222c87f0fc9) (w 0x11ac260444d89aa 0x12b60a089f288bf 0xffa261c541126d 0x79418443ff88fe)))) (q (q (q (w 0xb2c13d44c783d6 0x3d442144e581ae 0x193c156831489cf 0x13de30d86c2862b) (w 0x187c07b894f0475 0x80c30c86110bc6 0x106a288c309060a 0x394213451392fe)) (q (w 0x78c0f0827a8a3b 0x10041fb88be8a5b 0x27e10c809e8803 0x97210cc235102d) (w 0x344499425d892e 0x14c611a889481a3 0x50434384e70d41 0x146c4e844e78286))) (q (q (w 0x14e621e87128a6f 0x15ac20082370d0d 0x134426683dd08f2 0x1d4c4fa848d0a72) (w 0x1c6c00787130e42 0x2a5a200c2710e46 0x9c439187c9091a 0x15dc2a1800f0e26)) (q (w 0x20bc22b86808a73 0x100420185390a32 0x1bcc007871309ce 0xc92200c2710e46) (w 0x150c3e982e3104a 0x16442c0857f0a32 0x100412b82710e46 0x1f4c39145398806))))) (q (q (q (q (w 0xf3c04e453b84e2 0x1a8409b813500be 0xaa43e4848d0952 0xc8c11f82550496) (w 0x133a04ec6c1064e 0xab40ef813794ea 0xb8c14c8323013a 0x1c8c29c87530a76)) (q (w 0x2d204ec40104e2 0x12a438d87210532 0xaa62a187c883bf 0x12a40ef82571342) (w 0x100404e81410d42 0x53a04ec2710e46 0x61c27f83550692 0x132c1ee856b12b2))) (q (q (w 0x27d424687530b22 0x10f439087230e36 0x23443db871908ae 0x1934304800f0e26) (w 0x281438e89f5094e 0x1c8438d83990e1e 0x9c439185910ea6 0x146c5188718829f)) (q (w 0xc7c10e85690a32 0x504419814f055a 0x27d417184a90d42 0x1c6c0c982990b82) (w 0x1c8413887230b22 0x173400787130ea6 0x1464275414f813a 0x61c22588c4830f)))) (q (q (q (w 0x195c00787130692 0x28144fa84a70c4a 0x164438d83990e3a 0x1c6438782710e46) (w 0x1d4c0a786f30a6e 0x1c8c04e85cd0e42 0x27625b871b04e2 0xa0417682eb0861)) (q (w 0x156a0a7c59106fe 0x265a0c3c577048e 0x77e28f88c503c2 0x160211bc2370639) (w 0xff44fe4187830e 0x4b628c812c863b 0x40204fc3d9013d 0x115c050410182ea))) (q (q (w 0xc8e26087168143 0x4ec27c88070219 0x103c2d088890a42 0x106c20f85850b12) (w 0x1c4c06c897312ea 0xfbc45f844108f2 0x1c3c39080a10e2e 0x9c439183a908ae)) (q (w 0x100c19140a18e36 0x28622b83dd0142 0x11a4430849b0149 0xc8e26d85c28277) (w 0x28626880a10999 0x76e12d85cd03b5 0x17021d4c47f117d 0xb0c17743cf8a2e)))))) (q (q (q (q (q (w 0x1f24105879d0fba 0x192431785910b86 0x1006138872287b3 0xc1a1ffc5cd07fd) (w 0x11e41d4441b83c6 0x25b402686f88753 0x164333444b89aa 0x58201cc0c30072)) (q (w 0x35c38a41618772 0x1e741058078899f 0x128450287a50646 0xb419f40798b22) (w 0x147e0a887a289b7 0x1db429bc00f0ef5 0x1cea29dc43d0a73 0x1ca229fc75b000e))) (q (q (w 0x279c35c4557858a 0x159e00787608ac7 0xe5e0c883970dd9 0x1bb22b6c0ab0cf1) (w 0x11d4417456f8322 0x5dc4a445718a32 0x1f2a2bcc0f910b2 0xd3c27545858a86)) (q (w 0x11e423f8906869f 0x8ce11988948b2f 0x16ac101839b0fb9 0x17d44b18309060a) (w 0xc6450f85dc8b57 0x135c1d188108b5b 0x110c2c887b70b46 0x1e941e285910b4a)))) (q (q (q (w 0x140427644d78fa6 0x64437681530a5e 0x1e9410587c882a7 0xd9624083648323) (w 0x51213ac2750add 0xb5c571414585ea 0x16be23f8af889db 0x299a134c60f04d1)) (q (w 0xbcc05d45b3887a 0xbce280831c8177 0x238a18ec2f50af1 0x172457745798b92) (w 0x46e286811a8b73 0x105a1cec50f0739 0x17340e244178396 0x16ee0678aa8838b))) (q (q (w 0x16aa1ecc9b507b1 0xa640d945ab8546 0xb43b445bf84ae 0x170e16189de805b) (w 0x15b21d7c3af1071 0x164421845cb802e 0x110c2d2443186fe 0x3c3b144438b26)) (q (w 0x13822f4c7710bab 0x3bc39441e183c2 0x17ae16587ba81df 0x17e600780070ec9) (w 0xef61de83bb0f91 0x183638580070df5 0x183e103820b09fd 0x2832205c4af0815))))) (q (q (q (q (w 0x92c0d9462788f2 0x7d614d817303ea 0x1db44f584570fd1 0x1ae4061800f086e) (w 0x55c2ca86750f22 0x1ec0d98a8503ea 0x1dec24b85070ffe 0xa4c07682570de2)) (q (w 0x18b62e687870532 0x18b4317ca190e45 0x18b614c829301da 0x16543c3853b1405) (w 0x1db424b835507ba 0x2d4451856b0d72 0x1dec2a28817001e 0x87412c87a30f32))) (q (q (w 0x1e4212cc7390526 0x6c439181750126 0x1654530807d0d7e 0x1e7c3bd89e70d72) (w 0x96439c82930eb6 0x1f406186748127 0x1f60d8828700b2 0x234c05a820f0f45)) (q (w 0xa4c03e81710b2a 0x18bc3bd879904aa 0x1f614980ed0126 0x6ea049c0810295) (w 0x22cc4a4414b82ea 0x9660c7821a82eb 0x61608381850219 0x117a113c227137d)))) (q (q (q (w 0x123c1bf845f924e 0x15020ebc1d7092a 0x113a0fec1fd076a 0x16a429288bd021e) (w 0x164441787c90322 0x12343d88973076e 0x2841ff84570752 0x9f4273843d0d02)) (q (w 0x1c3c38e85cd0e2a 0x141c37982710e46 0x213440540a18e36 0x125c0c8410f8a4e) (w 0x135445e83ce84fb 0xf3e2378722876b 0x244a11cc2391129 0x1c7415243ff8c46))) (q (q (w 0x18f426d444f8e1e 0x287c4c788df030a 0x10062278400891f 0x26c2124c2530491) (w 0x131c40542538102 0x17340a08680889f 0x16a6162880a8a77 0x1312317c84f0e19)) (q (w 0x1c62318c319143e 0x257c3264633854a 0x79452a89e28c7b 0x18bc44a82e505ce) (w 0x164417f870f0e3a 0x1edc405846308ee 0x1c8c38a871b058a 0x16ac260462f84e2)))))))) (q (q (q (q (q (q (w 0x1ed22d5c46f058a 0xe6c2d0464395fa 0x27aa2d0c46b0976 0x1946138872308de) (w 0x1eac07a821f0c85 0x194438a46438932 0x2462e480908ca3 0xf621e7c271079d)) (q (w 0x16442d085a51426 0x1c8c328870f077a 0xf3c24b84bb04e2 0x2040a542718e2a) (w 0x28428087188297 0x1c5c317870d013a 0x10ea050c71504e2 0xe641ff43cf81ea))) (q (q (w 0xd42c88753140a 0x1c744b289970756 0x1c6c26a87150e1e 0x1c3401887230a36) (w 0x1c4c50687190c5e 0x1c841388717048a 0x141431943d98142 0x1c8c387871d013a)) (q (w 0x1c84317870d0062 0x9c438b87150142 0x1c5c1d483d8813b 0xea6122871304e2) (w 0x1c8c38d83eb0995 0x1c84317870d0062 0x914389843d0142 0x9c438b83a907de)))) (q (q (q (w 0x67401588a4848b 0x17f44ac82070342 0x148c4b986230fba 0x28144e7882f0732) (w 0x91422b85910ea6 0x274379840109ce 0x1c8438a83a9076e 0x1c5c01887230142)) (q (w 0x1c6c387871d04e2 0x1dba04ec62f0e1a 0x171c3fb40a190c2 0x12fc0f182e08343) (w 0x25e43fa878314da 0xba41838749138e 0x9c642c809c848b 0x18da170c4031379))) (q (q (w 0x2721d4c47b0906 0xe7c42543d985b2 0x8ac3ef89aa873f 0xfae14d86f110b2) (w 0xc9c0a385b30985 0x141c12b862d03ea 0x3e4149859500fa 0x2a4c14d86f109da)) (q (w 0x1f405a87a280fb 0x3e4149859511a6 0xa6c3788a9309da 0xfaa03ec0070f32) (w 0x1c03e818b031a 0x1514407851e80fb 0xc9e27e84ff0b12 0x10f431388d506dd))))) (q (q (q (q (w 0x121c0b0898687d7 0x98c25f893d14da 0x41c086807500e6 0x27bc1f58787092e) (w 0x1c2c3ad879f02ee 0x19c4c880cb02ea 0x244433a879900b6 0xa5437888590fbe)) (q (w 0x4f4059869884c7 0x2a240f686b912b6 0x5d4385826302fa 0x216448889910196) (w 0x1d420bac2950de2 0x2a24131c6b90b2a 0x264448880cb02ea 0x5d614a86f110b2))) (q (q (w 0x1bbc49883a1131d 0x2722200c791132e 0x1ac0a8864f08ae 0x105405a810b0f46) (w 0x2f413184a909b2 0x33414381570802 0xa4c07681070196 0x2ba0a8c295082a)) (q (w 0x2a9c3c340af827a 0xc9c1aa83eb0856 0x1ac4f7840109b2 0x3341438157033e) (w 0x5440c084150196 0x72c17a82950f32 0xf2a131c1750e16 0x1a6411e813d087a)))) (q (q (q (w 0x19d42ca870b00ea 0xc9e03582f5052a 0x1d419380af0d31 0x1c2c0ab815b00d6) (w 0x2be1068213031e 0xa1a0adc0e51355 0xa540c7815b015e 0x2bc54486b8815f)) (q (w 0xbd43cc815104c6 0x2be3bd870b02ea 0x138c27083a1091d 0x5d600385d482a3) (w 0x8363ee822306f1 0x14f2109c4471159 0x1a2a111c4970f1a 0x57c27242639086))) (q (q (w 0xf341b58082864f 0x1daa041c2570b02 0xf2e0038379801e 0x115c2cf8ae90859) (w 0x10061af836c87d7 0x10ae1e588790f45 0x2b820fac8f303e9 0x111e14a8859062e)) (q (w 0xee4027864307c1 0x10ec10f84bf14da 0xf86509810b15fa 0x10ae3bc842b0f09) (w 0xde21e5c3cb0f45 0xf5c09840098012 0xe8c4f64379826a 0x217c405815f0bae)))))) (q (q (q (q (q (w 0xb2c27286b50f6e 0x142221dc09d01ae 0x1fcc21d8295017a 0x1fc501837706aa) (w 0xc43d18757080a 0x10f41a580250326 0x2721bbc00f0ed6 0x27223dc8770f72)) (q (w 0x1d423d4483852a 0x1dac21e83770d2e 0x57421d4377801e 0x5762f584e504ce) (w 0x11ee04e87a30eae 0x11ea247c2670fb5 0x22ec08f447b8062 0x4e40988859095e))) (q (q (w 0x3fc1498061031e 0x2a2435b82f70282 0x15bc26c8a070196 0x47e2b682950326) (w 0x4c6033805b06dd 0xa4c02c806506dd 0xd2400c80658262 0x47c3c7831d0c4e)) (q (w 0x15bc14a823d0ada 0x3c3b5843d0326 0x663bc837708f6 0xb8c17b88e70d6d) (w 0x2a9418f411f8f46 0x45c062824b084e 0x269409a41178ade 0x10f40a0811706f2)))) (q (q (q (w 0x286404e41178b66 0x4d2125ca5d026b 0x3d412580c50456 0x6342b681170d6e) (w 0x1e8c2b781450526 0x47c007876b0532 0x2bea062c0310ef2 0x2bf431489cd0c06)) (q (w 0x2574544809d009a 0x28a43cb878f09aa 0x1dac21e87570186 0x3140768779001e) (w 0x180c1a941178e12 0x1e5c06a862909aa 0x1e3c19c895d1512 0x10f43ab8a290852))) (q (q (w 0x2b9c024800f0ed6 0x1263bc81170ada 0x1adc07f80fd0ad9 0x12638480c50092) (w 0x9941da878d0fb9 0x43c23184770b1a 0x164426a87b704ee 0x40406b82cb0f1e)) (q (w 0x3c004876b013a 0xc43d187570f36 0x263bc87970532 0x122062c95d0139) (w 0x10ac00c87090012 0x94c04985408013 0x95c2838a110296 0x100c2e680310532))))) (q (q (q (w 0x126165880a8033 0x40624682a90af9 0x22d208bc0d70139 0x55c272411f801e) (w 0x1d8c1658804826b 0x9b408b800f0df6 0x94e467875e8497 0x94c12581350689)) (q (w 0x141c04081c6826b 0x71e1a383810022 0xc429c8403026a 0x47c13186fa826b) (w 0x4bc3af411f801e 0x98e0a1811f025f 0x4d404e88a90282 0x4d620181c7002a))) (q (q (w 0x16bc23f853b0969 0xe041c28135038f 0xd8454841358b9a 0x44201801708f2) (w 0xc6c5074347887a 0x20bc35c430f861e 0x1dea18dc10701ea 0x11c065831b105e)) (q (w 0x14640fe854103ee 0x15fc2be88eb06c6 0x50422b8013061e 0xecc1e984d111b6) (w 0xc400884030b9a 0x10f41a583470032 0x27 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,16980287575),(4,16107708528),(7,712789),(9,72846082625993461246468229),(11,119860593524869),(12,8892344072204371435653),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,4026744837),(20,9445872500154771431508),(22,3689691126247949672454),(23,1819512527936544812),(24,16980385985),(25,1139510222869782592),(27,67077792981023),(28,954846144130785364),(30,66800826099900788803485832),(32,7121289990347640266801),(33,125359158239381),(34,8707908163810620702888),(36,8389492789),(38,56631627628551),(40,7382507579),(50,7969930296329911074951),(52,8892199939422498652295),(54,119860996194508),(60,2535578531065556493629093774336044),(62,7859182269645496221783),(65,633898146602654639370551099561),(67,125351506649129),(70,1026920227353051177),(72,626470504780333200254396809376),(73,8560118009301302583429),(77,62128917176382),(78,1474612),(79,131402243891334),(80,123151611248725),(82,3911164657772029132820),(83,62128246104143),(84,283753167957860360),(85,80273342496881),(86,68009752068149049088393352),(87,9298118385985264091260),(89,2751627281),(90,828724460756123735),(93,1139516821147476115),(94,1031441425005715589),(95,262463237818372264576912883718),(96,50583239319571),(98,12080308255),(99,562979093835259945),(104,212951378865857556516886855684),(105,76471679385110996365615254),(110,1824004582758588422),(112,7584096333),(116,81923415244853),(119,14228652096),(124,106115691282594),(128,77380144848951916751093885),(129,454917444138770437),(130,70126147029208501911461908),(135,68726255534125),(137,62129319927895),(139,1474581),(140,262470492037476332791379714052),(141,37480722248663321169739820),(143,954855490583658583),(144,6510305367),(146,7382483003),(147,68010158000121807321170079),(150,15905824865),(151,116559508013142),(152,972891881876021383),(153,101166210342935),(154,1085491219013312645),(155,77379554490082913703403580),(157,477437092348731412),(162,106114617516182),(164,68010194893606652984156305),(165,8560320675682782093445),(166,8892344074404938391697),(167,170159960956082824858320945074964460486719),(168,250093509828339181425199972370),(169,16980418723),(172,30528476340580330452099078),(173,9298118379386046562428),(174,54406274073127731700604969),(176,56630687965263),(177,56631157776391),(179,10773132750418941878293),(180,10773348923201055662084),(181,10773348927599370608644),(183,508967237811183693),(186,139103522553943),(189,810742502202318980),(190,1026915284316102788),(191,954843394345042007),(194,1842020080779862036),(195,77380144848956864553664705),(196,1085491218207809695),(200,8389378095),(204,1044953874766004359),(205,279806488991807466298142957588),(208,76473450493253093336817872),(210,59929893929037),(211,279807395833728110513388732462),(212,342311508388257798),(214,1008893737839919200),(215,68726725271643),(223,68726859505751),(224,563017030409265229),(225,8389402704),(226,596755108134178589692453453983),(227,633898146196763217156007108801),(228,1806001728584532012),(232,9445746397716004724881),(235,123315045795675641727344706),(237,8892402629996791210129),(238,102266259734690),(239,62129320009773),(240,486444291670286381),(243,67627347927078),(248,279806488991807466298143055913),(249,101167217877140),(250,70126147015732895187017890),(252,139103254085719),(254,138554371768461),(260,8388993063),(262,148380726276937133354443399985792811409452),(263,1085468676608802961),(265,62129319952454),(266,1080911193931481105),(267,77378373727310567179542673),(268,62126769381407),(271,6308945939),(273,309517050119137546082376630348),(275,68723839180841),(276,4612235482323690332168),(277,7121258459653295325332),(280,64080669416957108819116164),(281,68723839148049),(283,62125158744081),(284,68727060570129),(286,7969952807730374049939),(288,55531914305541),(290,3911146644471756103711),(292,1085469776657268881),(293,8412670153099924135989),(295,450407795855368232),(297,116556621856821),(300,8781505959783715422343),(302,508963389251969062),(303,62128782958640),(305,8301989702404448460958),(308,1139543209829376169),(309,139101106503744),(311,32039855025576994484535337),(312,869298643609600052),(314,1044941228771451043),(318,68725987008559),(320,2150173131189928875084353894891550),(334,139100301803607),(337,8389484636),(338,563012082942648386),(339,68727060684848),(340,16040042590),(341,60480052248614),(349,35737685041172),(352,4362444841),(355,2072739),(359,139103322153165),(368,77380144799408471754154153),(376,67077793103919),(377,1153054011127603376),(380,4362444817),(381,105015240073375),(384,32988905766917),(385,67074571862063),(389,4026966052),(392,14026776673),(393,55529364168745),(394,8449568156393386516588),(396,335877),(398,1031430430359199906),(401,13503566162689428013134),(403,68726255165481),(404,1153060607929000124),(405,80273342496835),(410,887298196832829572),(411,896305396087570564),(415,1459212463857246212),(416,1459221259950268420),(418,132506520756388),(419,8892344070555976695941),(422,127558718234757),(423,8707908163813171175630),(424,307043285697658108429258465321),(425,88255311515560969450618884),(429,1468220762757849094),(430,1468229558850871302),(432,13826056326),(434,1139532216055480416),(435,2150170653798176453410861072367660),(436,50583239294995),(447,15053020595190753755202),(449,923326993851793540),(451,563017030409134125),(452,932334193106534532),(454,34156065550757746746867777),(455,986377388634980484),(456,68723436593188),(457,119860593524899),(458,32038969482772916761436166),(459,15369674915),(460,563017031214809165),(462,33854018585804027250196524),(463,68727664648261),(466,9445746394417000456352),(468,1139534415615606870),(469,508963389520404559),(470,1085493419378909320),(471,633901471333153050184327495877),(472,12027772588649064611918),(478,8389271631),(481,4058707082415199346758),(483,77380144655278989490192553),(484,477902286077402023408285507729),(485,131949717749847),(486,9445818463007429492910),(487,51682885550111),(492,139101174472756),(493,8781650092015765151889),(496,37782843009601634874679318),(498,1837514832556367876),(501,4381527881580363850244113905917993),(505,60479448145951),(508,131948576514089),(511,262470492258846274375257702404),(512,8560262142083846406279),(516,56631627358255),(517,77379554476576516424859807),(518,14647210247115820941390),(523,70126110122239799630094505),(524,4564086920333338493970164621762705),(525,35738289152045),(528,6510215199),(535,2231327530823468069538875275051074),(536,2535581006945192283979031268245550),(541,445696197207062378090550411268),(543,8389255239),(545,68725852823612),(546,4612140932571314167849),(547,4706073683522431869629089155653790),(549,2150190464162982029997873553358852),(550,56631627620431),(551,68723839303725),(553,1824005682270093316),(554,563003285440184340),(556,9445872482559229968544),(559,1010196855158174857030609248322),(560,722987208043732522256977526788),(562,463926291520200745),(569,4612194980714175078420),(574,132504104542371),(577,12953526324),(578,6510272591),(579,15053052129185513586754),(583,549493036447866899),(585,53332488708127),(590,53331683303455),(598,9445746394416597704863),(601,67077122302031),(604,309519165997544756919495245870),(610,262469584900340221156704436228),(611,7315398701),(615,12080300053),(619,309518863655463425418335862844),(621,1459212463857246217),(626,8389042212),(628,1220745),(634,56630687948822),(635,2211045118801780238390740591689772),(645,68725986926609),(648,152464114416257645017047235912217982550020),(649,77380587593330974196908052),(650,62129655119919),(651,56631426015279),(654,990910679572979859),(660,13429734148748914294828),(661,13429788193594314162220),(662,29140346839060),(664,68727060570153),(666,8301791526421677801502),(667,16912449621),(668,16913170556),(669,8892344074404737065119),(671,68175560081475),(672,1135037413527748780),(676,3557105669),(681,13503521126143398363182),(683,954868682508107837),(684,16108085422),(685,16040706222),(688,76473450484245892672528553),(689,1134993975838171201),(691,123159530176599),(694,131951194325124),(696,15905824853),(698,68725987065947),(700,1139543212245393596),(706,16040583293),(715,8302030245798761267240),(718,1135026966690889852),(720,563017030140936269),(723,68726725247036),(724,8389492801),(725,4612122917074501124161),(726,1787976885251416082),(732,9335137989766461898914),(733,3557064723),(735,8892375584755768672420),(737,68723839180817),(741,8855419053362740609158),(748,6510256196),(749,1769950938648330244),(750,1787965337157812228),(751,414377898519330836),(752,1751958533056086060),(753,1823994134176776196),(754,1842008532686258180),(755,2150158270771006118243477641109550),(756,15302557796),(757,8389042226),(758,3350793),(759,16107003984),(760,8389140539),(761,3186967),(762,68725651284013),(763,3350807),(764,16979378263),(765,3318043),(767,3219749),(768,3252517),(770,14462535618802949144606),(772,3252519),(773,1842008535035191302),(774,756672912958324776),(775,56629546967087),(776,1769972931565568044),(777,1787960941393371154),(778,1783483730447679532),(779,120897083408414749952999442),(780,1819512527466643500),(781,1842030525603495980),(782,277330607695589446404865884176),(784,36876370028337545041420332),(785,14352044320389790793794),(786,14499618272979467206722),(787,125909182669013),(788,222655533981702),(792,3911101593082252460073),(795,119860593524822),(796,3252549),(797,3318085),(798,262470492295739762522475274271),(799,544758907138594382882588139556),(802,3318087),(804,14942340130748496445506),(805,224307217989731),(806,14610298737421724516418),(807,125908847075476),(809,2990417),(810,262472305868950137102397882384),(814,80273342496875),(815,2150168177918171692144604718940204),(816,68725584339012),(818,1026900988382969956),(819,954843394345042004),(821,864771401797632064),(826,1134987379439861884),(829,80273342496854),(830,80273342496870),(831,756691608481226772),(832,9445818456959310536864),(833,486444288650321940),(842,47830098051079),(851,711649014467035166),(858,47831507435527),(861,35737684967444),(867,139103322153108),(868,1008886589873487968),(871,9445818439364506828960),(873,307042076661112988414421516332),(879,138553499295951),(881,88859811116179601865359365),(884,454900949786730537),(885,454892702778163205),(887,56627600588807),(899,5838635027),(904,2150098844208105591415721020260358),(915,828744802392399966),(922,7121271971551084273725),(932,4362567711),(940,277331515939669825596911108140),(942,62125158727697),(961,6308716575),(966,68725315878991),(976,39035414544391),(978,8389378110),(982,46733606690866),(985,51682885394454),(986,262474421489161483201370275844),(987,8389361724),(990,8744711522236567945300),(991,9297884160865784561694),(992,60480052568134),(995,1139543212447015108),(996,8389509214),(999,120960776315085),(1001,8389509182),(1002,105561505751093),(1006,262470492037476332793191841836),(1007,959370087072440467),(1011,9445746396616023343249),(1013,62129319952446),(1016,70124818818631641123307656),(1017,5839044627),(1018,6510305342),(1020,6308741171),(1021,16040648878),(1023,8892199939422498898056),(1024,68727664771125),(1025,8389402677),(1028,1044953873959755785),(1029,8389492796),(1030,127558718496932),(1033,2271904730338006202848682145497134),(1034,262470492369526738817313308689),(1035,4362469407),(1036,1139543212245418148),(1038,1139514621721690274),(1045,6510313559),(1046,454892702644117542),(1047,8389492828),(1048,54431530385428),(1049,60480052453383),(1051,486444289657053225),(1052,633901471333153050184327495884),(1053,563017031214440493),(1054,8389402718),(1056,8389361717),(1057,2751643665),(1058,10603995231),(1062,55531914371117),(1063,8389140542),(1064,5704589329),(1065,50583239565348),(1066,563009333223923732),(1067,563009333827764284),(1068,869298644079460514),(1069,68725651431484),(1070,1122324),(1071,29140078370836),(1073,5704687624),(1075,696342),(1078,58337681405931764137058449),(1083,434184),(1084,8389402711),(1088,53332152991795),(1089,62126769537065),(1090,92365487071272),(1091,8389402655),(1093,563017031214342189),(1094,35738154770449),(1096,1139516821281816738),(1098,8389140528),(1102,1085473625552068770),(1104,60480052420678),(1107,8389320789),(1108,8892344059559182352544),(1109,72845455265533977341075592),(1110,67077793439838),(1111,563009333827960868),(1115,60480052568102),(1118,33551491928950896100589612),(1121,7584145475),(1122,62129655570480),(1126,855785095411523719),(1127,8389304373),(1132,7181475876),(1133,9445818456959444811989),(1135,378344154771554310),(1136,846777897163235461),(1137,1153060609002873020),(1139,68725315715103),(1141,9445818464106740195504),(1147,8389304385),(1148,56631627399206),(1149,68725315739679),(1150,12684599381),(1151,77380144655278989489987729),(1153,8264902534729476866100),(1155,981897982156013608),(1157,138545310736445),(1159,1008905279020638229),(1160,103366442524805),(1162,17614319690374701526303005923556532261),(1164,101167217795220),(1165,62128917282893),(1168,62129319993438),(1169,495455339417157668),(1170,6510256159),(1171,123314603042287727034376258),(1174,7584178224),(1176,56631627382820),(1177,25994340227052891329839108),(1179,9445818463006959730857),(1180,1139543212245655728),(1182,794715),(1186,53332421550111),(1187,5704507411),(1188,106115490029732),(1190,62128917225549),(1192,6308765755),(1196,8187682863),(1197,7121289988699447361695),(1198,5838905375),(1199,1787975785739788319),(1201,68725651284027),(1202,563012082607079492),(1203,138553766846531),(1204,16912310332),(1205,68727060865084),(1207,55528558764037),(1208,5704589317),(1209,8389361723),(1210,68727060791341),(1211,1153060609002537133),(1213,62127776063527),(1214,4362469423),(1216,307042983687519092713074475052),(1217,14942340134597927993410),(1218,125906699329705),(1219,277330608654923736974124138512),(1221,32038858743756181790359570),(1222,105014904504479),(1223,3099395315889445421062),(1224,106115490029716),(1225,9445872497403442348194),(1226,14610298741271156064322),(1227,59380540940324),(1229,4612109407376003186714),(1230,56631426293839),(1231,139101174407316),(1232,9445818464106471358633),(1235,59380540940356),(1236,139101174407332),(1238,262470492037476332790708486148),(1241,120960574726277),(1242,876638),(1245,8188076111),(1248,108312969494662),(1250,77380587534761645697310888),(1252,6510313503),(1254,972894630655205523),(1255,68727060881470),(1256,508966138433806377),(1257,103912238432348),(1264,8302039249149591019653),(1265,302088502893881115386365616172),(1267,5839003679),(1268,563017030878896181),(1269,53332488675359),(1273,9445746394416597434527),(1274,68727060881502),(1275,77380144799410672119701663),(1276,1153060609002873052),(1277,1044961020786016365),(1279,896320791800627335),(1282,7382720599),(1283,8412544059460069523588),(1284,7382687775),(1285,6107619359),(1286,125909182677205),(1288,9445818463007429894320),(1290,5704802357),(1292,434198),(1293,8389156914),(1294,20605326116852563957543899932555493420),(1295,5838807047),(1296,7248584771),(1298,6510272579),(1299,55529833930793),(1300,125908578640020),(1301,1062977070777933988),(1302,1139543212447015076),(1303,12080816263),(1308,8302025743848468381855),(1310,508967236401635369),(1315,1777731),(1319,16106971203),(1322,262472003526792244406432153644),(1323,1076487868787589316),(1324,5838725128),(1325,10847149439983603220486),(1327,9445818460806728515759),(1329,5839142943),(1334,6510329933),(1335,139104396026052),(1336,1026913079789002789),(1339,959374482702573628),(1340,8892402627796626940069),(1341,2028404386586195586886435954900998),(1342,32038674249289998237229062),(1344,508967235126427693),(1345,454892702778335252),(1346,8560118009301034123397),(1347,67077793480783),(1348,5838725140),(1349,103366241099940),(1352,8117540287063663362181),(1354,4362461225),(1356,15089945617330784911409),(1361,62128917282833),(1373,586853704731351957705168593062),(1377,1819512527936528430),(1378,2150185501824502583400235148558340),(1380,32989308690452),(1383,6107619350),(1390,8412724196294311804981),(1395,9999933471),(1400,9445872497398072647721),(1403,98966181159044),(1416,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c04e829511c1 0x1ae4023c7b7055a 0x1dea0fbc06b14b2 0x12b401881f7008e) (w 0x4c548836f08ae 0x173421e834b068e 0x27cc4f040138806 0x134a023c14109a2)) (q (w 0x173413184d108a2 0x29c442941f78806 0x122c269430f8ebe 0x6402381f704c6) (w 0x6601884030b9a 0x27c0ed88eb03f9 0x96c03f80b9016e 0x4420185cd0286))) (q (q (w 0x26842a18a08808f 0x3c08f86a904ae 0x218c04e407f8b9a 0x98c37e86cf00ea) (w 0x150204fc75f0b9a 0x141c49b80930296 0x1734018829904ae 0x1fc04f868c8127)) (q (w 0x11e0188015008e 0x2742f582670875 0x274129800f0df6 0x24c02381410d9e) (w 0x4c29c8019148e 0xc400a8025026a 0x1b52009c0090b9a 0x1bea00cc6d1001e)))) (q (q (q (w 0x94c007873b02ba 0x2740c480310a72 0x642e681410d9e 0x1d7c54486a8804b) (w 0x11e04e8117119e 0x95c3af8571126d 0x22a40a1826300fe 0x14e400c85cd008e)) (q (w 0x9601280478062 0x115c17b89d311fd 0x29640a187e70d4e 0xdbc170806b010a) (w 0x842c88335066e 0xc41c9801d0b3a 0x1fe21e84030b9a 0x210434e86cf0139))) (q (q (w 0x1ae2049c5cd14b2 0x1ac04980af018a 0x100c018836f05c2 0x17343408457087a) (w 0x1e44232809c8127 0x27e057870b0f32 0x27414a89191151 0x108c283809f1082)) (q (w 0x24c19c8349075e 0x27cc22b83d507a2 0x1734018868109a2 0x281a049c43d0806) (w 0x32c08b809f852a 0x2e628385010cfe 0xeb402d80590525 0x7cc04f838901f2))))) (q (q (q (q (w 0x10f414a823d1232 0x27406b867e80b7 0x32c33f405b80b6 0x16e0a0814300b6) (w 0x474190828d0191 0x73c0fd83891576 0x10c2a0807b0456 0xf4c46d834906ea)) (q (w 0x24dc52f83d514ae 0xa6412b82751342 0x173401880b900b6 0x50403f843d0806) (w 0x9403f80930286 0x15040e5855a8087 0xc412b89a1126e 0x72c2a0405b8b9a))) (q (q (w 0xc441c855b030e 0x189c1c584030b9a 0x70404583a680ff 0x22f423b839f0a4a) (w 0x53405c807e8117 0x10f402184790a76 0x22c3b94043804a 0x1e9417582290f92)) (q (w 0x1aac34686fd00ea 0x1dc402d8591091a 0x189c46d853b029a 0x17341c5844108f2) (w 0xc43bd873f087a 0x11dc231891480b7 0x1fe4178997134e 0x87414985850af9)))) (q (q (q (w 0x1d41b781a300b2 0x19ec346835f0262 0xa54454823d0286 0xce426e84e5013a) (w 0x1dec21e84030b9a 0x146437e86d50062 0x155404c82588117 0x19ec1868859062e)) (q (w 0xa54454823d0506 0x1194498809d02ae 0x24e37e86d5087a 0x1b3c22b88010139) (w 0x164436a85cd0d02 0x20e204cc0310ef6 0xd7c1e98085075a 0x24c3b940858806))) (q (q (w 0xdb419c83490ee2 0x100c2e68031010a 0x115c4174085887a 0x24dc1ea851911b6) (w 0x173404282571342 0x2640a180310ef6 0x24c045807e810b 0x140437e87710ee6)) (q (w 0x1dd420a80850a0e 0xedc018877b0e7e 0x94021805b0c6e 0x1d92012c0130012) (w 0x71a021c773001e 0x16e1c283810b9a 0x47c37e88430d19 0x21612d80ac80ff)))))) (q (q (q (q (q (w 0x21403f82990ffd 0x3fc031805f00b2 0x94a02cc0ed0806 0x3f402340638496) (w 0x6402d80590706 0x156c4d0405980b6 0xe042e68257028a 0x4dc28c810080b7)) (q (w 0x173419282ad1016 0x1fe01885390806 0x9440bd834500c5 0x504367809d00fe) (w 0x6402d804705ee 0x1642e680310a72 0x941c08385038e 0x4e00485cd0026))) (q (q (w 0x11dc231810f0fb9 0xf1a00cc4f505d6 0x7a413d40258532 0x2612023c2c91016) (w 0x10344ca405983ea 0x70416682b9117a 0x1dc426a84c10f6e 0x125c2c8873f0ee6)) (q (w 0x11f402c849b0922 0x16624b87750a0e 0xe6c1f686530a51 0x32c41784c10166) (w 0x136415682cd1322 0x164442808d0b4a 0x2425e84970936 0xf8202cc591013a)))) (q (q (q (w 0xbb43ee405b81ea 0x1ec034406385d6 0x166237805880d3 0x1dec29c807d015d) (w 0x16604e805900fb 0x1fe3d287350f6d 0x32c0d68a890d59 0x1dbc14a82851222)) (q (w 0x17c154821a810b 0x1edc22b864e80bf 0x643d2408b940e 0x240c22384d500fe) (w 0x1b24061808b0a0e 0x6b435684a900be 0x3b43c08743052a 0x7fc168889d0efe))) (q (q (w 0x229c3b086d910b2 0x29da00cc2ad013a 0x1d8400c834b01ce 0x1dbc04282ad114e) (w 0x6604e828f0522 0x26cc04580e50d91 0x3c2d2876108ae 0x514149876f031e)) (q (w 0xab416b885901f2 0x17e2c886d9052a 0x1d410e886d0d1d 0xa4c0c0819f033a) (w 0x1bfc54486ad05ee 0x1dbc3ef86c900d2 0xa0c0ab82850196 0x17c3b78567052a))))) (q (q (q (q (w 0x1e1c00c805f1222 0xa54009800900b2 0x15e44e24019813a 0x642e4826905b2) (w 0x66004809d052a 0x1662e4897701f1 0x57c136890f0bbd 0x27ac354405f8ec2)) (q (w 0x1aba034c30f001e 0x177c4e4869f02be 0x164004407f81be 0x11344d68a8280b3) (w 0x9043fa87f914da 0x127c33e84d50dde 0x11f435e86dd02be 0x1b9c0a9869d0db2))) (q (q (w 0x7c00a801b0d96 0x162042c2f705c6 0x2417a80851122 0x16e202cc0190026) (w 0x1dca042c00908ae 0x2724355408b8bf2 0x1a60428069000e 0x1a4042c1f90edd)) (q (w 0x16401280190026 0x1a600485790b92 0x265c05983a10351 0x29c434684650dde) (w 0x542049c6fd0ee2 0x14fc26a815f0b76 0x24c00781750c1a 0x422049c59b0116)))) (q (q (q (w 0x136c00180db01f6 0x19b42f9863b067e 0x564426852b0cd2 0x119437789970742) (w 0x24a04cc4d502be 0x9400c806911fe 0x242bc85c900b2 0x27e035887680d3)) (q (w 0x1bf43b884cf0d05 0x26435840ad84da 0x1fc4e4869f0d5e 0x115c2cd8add00ff) (w 0x64009826d053a 0x1df41b2805e8133 0x15f42aa807f0dfe 0x4f414e80990a32))) (q (q (w 0x166c1368013080e 0x16401282470032 0x24c22b80090b92 0x1a40ea80910032) (w 0x15e42e48059004a 0x125c056405f8012 0x17c2db8519097a 0x172402c80250af2)) (q (w 0xffa034c0190012 0x11b422e8035133a 0x265c26a89a708d2 0x1c1437b87030e02) (w 0x2bc40ba80ac806b 0x9400c8069006a 0x16dc28c857900b2 0x2b7400485c900be))))))) (q (q (q (q (q (q (w 0x16400c80250026 0x17c2db85190af2 0x2fa012c0090b92 0x35c50c810d0096) (w 0xd63a3878b0e02 0x35c02682411589 0x1c1437b870309aa 0x7fc15680350626)) (q (w 0x5d43b840359122 0x6401a802480b3 0x14042978044806b 0xb6c00c826d006a) (w 0x8c201ac009004a 0x51c57b8a2901fa 0x1ec29782f30106 0x297c20b820f150a))) (q (q (w 0x1164069818b0fe2 0x91c01a82990a0e 0x4c012889105a6 0x242e4801904da) (w 0xe8426d4025858e 0x181201ac9971262 0x33c53d40458c22 0x233c3b0405f84ee)) (q (w 0x1fe007876e80d3 0x22bc34180cb07d5 0xb0c30d408382be 0x24e0af863e8123) (w 0x24e04984570889 0x2332046c08d0139 0xf041ce409985ee 0x2be0728288815b)))) (q (q (q (w 0x258c28d85210419 0x4e205cc22f0b4e 0x1fc3b040bf827a 0x316162870a8187) (w 0xb1439540c98dea 0x2c40f7808e81a7 0x742e5408f816e 0x152c25c40df8042)) (q (w 0x37e1fd80de8203 0x100c34282390e11 0x244404e4117880a 0x47e2ae8012823b) (w 0x1bfa09ac0250e15 0x157400c811f1006 0x1bf208fc55d026a 0x221441e4135801e))) (q (q (w 0x25945068700826f 0x1624417839f08ae 0x1e0c21b84b90862 0x3d4505854d0a96) (w 0x1c1437b8a090952 0x1bfc2c8811f0e12 0xf6c1304139826e 0x25242ac835503da)) (q (w 0x2740ff860f12b6 0xab415082cb05de 0x283422b85970b4a 0x189431582a50e02) (w 0x123425384a10732 0x1c0c45689cf0a8a 0x1bdc09c869f0a6a 0x47c38482ff0e0a))))) (q (q (q (q (w 0x1bf409b86ff0b22 0x47c30686fc823f 0xce42ec411f882a 0x4d609a86fa826f) (w 0xba09cc49f0489 0x3c306413d889e 0x16e24c805a828b 0x15aa0a3c0c90f6d)) (q (w 0x17a0a6c54d12b2 0x222c15b826512d6 0x1c3b3405f8b22 0x7a446241518f3e) (w 0x57606b82ba82a7 0x5d60da827f0371 0x2720b6c16d0139 0xa1c04e41878506))) (q (q (w 0x63e145809c8313 0x272072c0e50139 0x9fc04e40e781ce 0x68e14d809c833f) (w 0x2720b8c1710139 0xb5404e41a9852e 0x5ce0b9809c836b 0x2720bbc1770139)) (q (w 0x9b40bd417982f2 0x70616e809c82f7 0x2720e3c81d0139 0x26a404e41cf933e) (w 0x76e4a4809c83ab 0x2720f7c9910139 0x85c04e41f392b6 0x7de545809c83eb)))) (q (q (q (w 0x2720fdc9850139 0xd3404e41fd9152 0xce019809c83ff 0x272107c9930139) (w 0x147404e41c5838a 0x86e4e6809c842f 0x272114c7df0139 0x9b4517422b863a)) (q (w 0x2f605e809c845f 0x27203ec07d0139 0x56c04e40af815e 0x2760ba809c82b7) (w 0xc429c88fd0ebd 0x1dc428d801282eb 0x21540a1812f03f6 0x1d7c467847501b2))) (q (q (w 0x4be0ba80310a72 0x18e25584a500c5 0x17043d283c50501 0x3f433d41758b22) (w 0x1484016423181fe 0x20bc20f810d0096 0x36443382a50182 0x14e439f877508ea)) (q (w 0x7f2016c75f0062 0x4bc0168779119e 0x1b543af80310a72 0xa844ac85e6805b) (w 0x202c5438569035e 0x16441cc87c90fa6 0x1294255814e825f 0x37e1f780de829f)))))) (q (q (q (q (q (w 0x197a048c2b30121 0x33438341af94da 0x28c34a85dc83fb 0x112408a40898112) (w 0x17ec04481230252 0x9dc30c861504ce 0x35c16288950b86 0x2600487368113)) (q (w 0x1932051c1e503c1 0x48e06d85dd14da 0x7e4094c03104d5 0x1dec094876e83c3) (w 0x1b4c45b87988253 0x15a42b580a70736 0x4a40f0853f140a 0x78439c87870026))) (q (q (w 0xc43b740a78252 0x3bc0538537001e 0x81c10580a7082a 0x29e0de82e70406) (w 0x1f72094c2bd0e55 0x5cc27941bd9376 0xfdc04741e18a0a 0x5040e2408f8702)) (q (w 0x1224297834e838b 0x906401877a847b 0x14041a4809f06e5 0x1304404810c813f) (w 0x115c280834901ae 0x91e2408084848b 0x91c04f86df06c1 0x13a4514409f848a)))) (q (q (q (w 0x27e04f83ad048b 0x109404f822f1451 0xfc4200409f8692 0x100c11e422f803a) (w 0xe0c1c4836d084a 0x86c2808397066e 0x66211ec349013e 0xd2411e822f07fa)) (q (w 0x8be280809f03fe 0x130434780b30dfd 0x28a4065862707ba 0xe3c0cc840708ae) (w 0x86c1cb850103fe 0x8bc1a4809f084a 0x7842b9809c847b 0x66402e8067047a))) (q (q (w 0x86c1cb81ff071e 0x140404f822f1452 0x9141b9405d8692 0x1761a4850100ba) (w 0x19e28083490f8d 0x12fc03384970ef5 0x1b2204ec31107ba 0x95c3ff814b031a)) (q (w 0x27e28081050e5a 0x41404f82990e59 0xdac280834901ae 0x10f404e80850f0e) (w 0x6a40dd409f80ba 0x27c0b981e10ae6 0x1741b585010692 0x52e00c872c813f))))) (q (q (q (q (w 0x101c347855d0466 0x27437f80850f0e 0x1d443b805d087a 0x274203868f0dfe) (w 0x6ea0ccc05d087a 0x95c27281570532 0xd2406b81050e5a 0x41602e843d0a02)) (q (w 0x39405785190629 0xd24082817303c2 0x27c1b580850f0e 0x17421e809d0332) (w 0x55c4fd85a2813b 0xb2c2f584e50b0e 0x2143c385010692 0x13ca04fc05d087a))) (q (q (w 0x52a057c53302ee 0x13ac28c85a3058a 0x27c280855d0692 0x10f404287870b22) (w 0x1584094409f80ba 0x6fc12041058ef6 0x20bc28c857b0a86 0x20ac3bd412984ae)) (q (w 0x27428081290297 0x1582094c457013e 0x27428081290a5e 0x55c082830a8253) (w 0x166c2978819000e 0x41604e85010692 0x6ac12187fb06e1 0x13cc2e985810aee)))) (q (q (q (w 0xd2404e843d0a02 0x4a602e8129020a 0x5de22b882f0295 0x4a428c809f020a) (w 0x13cc28c8176820b 0x27c28083491032 0x17421e86de8253 0xd2401d837106c2)) (q (w 0x5ec008809d0a02 0x156a008c1050252 0x72c53c803b8dbe 0x27421e85010022) (w 0x1aea008c12900ba 0x44012826b01ae 0x4a40ab855d082a 0x15dc108803a8023))) (q (q (w 0x115c41785190b02 0x1f1c2e984570296 0x27421e855d0032 0x1404008805d013e) (w 0x220413c40118692 0xdc201dc24106aa 0x32c04e803b10ba 0x13ac04f852f02ae)) (q (w 0xee280880d0692 0x12145368b11097d 0x125c10f893d021a 0x4401d864e80bb) (w 0x46008864e8077 0x1ac0cf89ff06e1 0x263407f810d09de 0x1404057809d072e)))))))) (q (q (q (q (q (q (q (w 0xec00880cb0692 0x1dec0ad87390ac6 0x4401d855d0032 0x140409684ea8023) (w 0x19c008809f0692 0x8ac24182928023 0x61450f860a8077 0x228421a406783ae)) (q (w 0x27624a854706ae 0x1bdc4f181e51129 0x16442d2880b0746 0x3fe4278144815f) (w 0x9c2d28449015d 0x5142c8859b018a 0x1c041c3802f0bc6 0x1c2410f81350022))) (q (q (w 0x1bdc38285450b7a 0x3fc1ac81450b22 0x202c26384f681ff 0x1bdc38280c50b4a) (w 0xb9417385910b36 0x5143e484a7018b 0xb0c53e84fc820b 0x10d42c48411015e)) (q (w 0x4142de80ff02c6 0x51438282e705ca 0xc12057c145109e 0x164c05c40ff827a) (w 0x1bd406488950b4a 0x2e638586f70e0a 0x254265885d0079 0x2b9c34f813f0962)))) (q (q (q (w 0xf606583f70dfa 0x62444a84830de9 0x2dc047803f043a 0x144201fc3f70162) (w 0x1bd406480b90bea 0x23e4b986f70e0a 0x115c047827103dd 0xfc1eb80970996)) (q (w 0xfe1fb83b70d7a 0xfc0a189e70de9 0x296406a80cd00d6 0xf40038a8912ba) (w 0x51a01ec6fd028a 0x4fc0a48457023e 0x514003803d0d3e 0x314310403d8dfa))) (q (q (w 0x170c0a28591015e 0x47c37a8239109e 0x1a1437e8145076e 0x454013403d807a) (w 0x17ec11685f10a22 0x1a140fe80ff0612 0x1c142208127027e 0x1a7c2ae81450dee)) (q (w 0x1bf400380c90e92 0x241a013c11f0dea 0xf42cb80270f9e 0x27d438140278806) (w 0x1c2e884c9091a 0xf401387090b2e 0x45c37e8145023e 0x1bf40a2811f0dea))))) (q (q (q (q (w 0x21e40a24027887a 0x6f2013c0270dfe 0x11ac22d81e50be2 0x1edc4f483030612) (w 0x15d201ec591057e 0xeec41e403f8922 0x16942c984c10b56 0x9c37e408f88de)) (q (w 0x15e02b8a7c804f 0x79a04ac2af1591 0x25e2a2814d12f6 0x144a057c41b0609) (w 0x2c607187ad0b1a 0x2de4ac820103cd 0x1bf4013800f0df5 0x2e62f283e4804f))) (q (q (w 0xe6402882e714a9 0x20ec2a289cf13ea 0x129c1e140c58b22 0x9a064c3bd0a9e) (w 0x220c3bc40cd83f6 0x3ec001807681ab 0x2c42aa81c681c7 0xfd4184821d0afa)) (q (w 0xc439586d50752 0x27e415685c70a5e 0x12dc04f85c70ebe 0x27c2e388e2813f) (w 0x2444ac897c813f 0xfc324837f01fe 0x9a048c5910a16 0x126435440b182e6)))) (q (q (q (w 0x6dc01340ff8ec2 0x4561e2839c820b 0x46a08bc0a705e1 0x80c002411f8736) (w 0xc24025830502ba 0x35c15e810d020e 0x1a34007868a8253 0x4d6007867a825b)) (q (w 0x4f6292839f134d 0x50e20185010341 0x10620a2c0ab0025 0x2234011813f024e) (w 0x1a7401387b708ae 0x1b1433d82c511f6 0x15b42018335028a 0x7da0a3c343087a))) (q (q (w 0x17c401182df0112 0x2704195865d027e 0x166c33d81d9039a 0xcd434e81450d8a) (w 0x49c51c83928047 0x115c1818023087a 0x51c4f387b70d3a 0x15b4201867b0b22)) (q (w 0xcd40a286c5058a 0x1c37840238686 0x5fc19a867b0046 0x119404640238cf6) (w 0x8c09b86c88113 0x4a436241278cce 0xcac32e856d04ae 0x141c1e64145866a)))))) (q (q (q (q (q (w 0x14640e9856d028a 0x19f44988165134e 0x5163328339066a 0x19a424889510bc1) (w 0x6920a3c52b1302 0x10244ce81470736 0x5142e486c5028f 0xcac32e80ab0ada)) (q (w 0x269c49881e909aa 0xcd437883390cfa 0x51601186c90cca 0x9c0a281470065) (w 0x269c498808903d2 0x1974055867d09aa 0x1b2433283390656 0xce19a86f10046))) (q (q (w 0x18940a2c4430ae9 0xb14184823b0c3e 0x27042df41478812 0xcd42b6850702aa) (w 0x267404881468293 0x9c29281490d8a 0x24c404489a703d2 0x2ac019867d09aa)) (q (w 0xcd419c832b0cba 0xce33280230d92 0x1624111878d00f1 0x20dc27181eb0a4a) (w 0x640af84650dd2 0x197405580070cea 0x8c36486650672 0x197a03cc1270066)))) (q (q (q (w 0x164424b89bb007e 0xc140f282030a4a 0xfe162830910ae 0xcac32e80070cea) (w 0x49c01986650672 0x1e436280230d92 0x5240134079866a 0xfc362407980f2)) (q (w 0x1974003867500f2 0x199419a83390656 0xcc01186c9024e 0xcd41cb81268047) (w 0x4d433340238046 0xfe16386748067 0x1b433d80070ce9 0xfc1c48383071e))) (q (q (w 0x1b62838026807f 0x54203cc00f0a7d 0x100c06f4089801e 0x37e21e83a48123) (w 0x204a093c50d0eb1 0xcb41ff41478a1e 0x2de10280b68293 0xc0a080c54d0201)) (q (w 0xd5c064414b8b22 0x5460f2820c8193 0x24a026c4d50099 0x93401340838106) (w 0x5760b6802682ab 0x9a0b6c23f004d 0x95c013417384aa 0x5ee281802682ef))))) (q (q (q (q (w 0x9a0bfc505004d 0x68c01341858532 0x67e12180268333 0x9a03dc07b004d) (w 0x6a4013417182e2 0x62e0c580268343 0x9a040c081004d 0x6cc013418d831a)) (q (w 0x6960d880268347 0x5f2013c1b9004d 0x36409d417d8326 0x64e22d84928277) (w 0x19aa0d4c803007d 0x210401f41ab831a 0x8c074842d08ae 0x11c0224023887a))) (q (q (w 0x8c0d486c881d3 0x5241a940238066 0x59c015810c8067 0xd446f41678046) (w 0xcc00081671262 0x192431186030c6a 0x4d4011865d0656 0x164409e84d5021e)) (q (w 0x19ec01f867d0192 0x1e9410f898a8003 0x2814250858f0aa2 0x164408780010822) (w 0x19f426a80230cba 0x185a000c67b007e 0x192452a8411043e 0x164426a80c9027a)))) (q (q (q (w 0xe1c33e81c90c32 0x643358a950be2 0x8c055865d0656 0xfc2c880010cf6) (w 0x16b432640018cca 0x4d400886668047 0x9e2000c56d0002 0xce06d81090056)) (q (w 0x35c15e83010251 0x2ae3ad879f007f 0x4a606e83690bc5 0x77209ac1990641) (w 0x20ba0aac155033e 0x146c041416788ee 0xe643ba814e8333 0x16442a289cf13ea))) (q (q (w 0x2e64b780b8829f 0x13e02780550211 0x62202ac2bf0125 0xadc56440938162) (w 0x10e41df8436833f 0xb9c2a887d28353 0x1f2428b83668363 0x135445e85c10f82)) (q (w 0x125c0b141b38b22 0x6e60188728836f 0x8400e80170001 0x7620584b1002f) (w 0x134426684790121 0x5740c34021887a 0xdfa0aec1a10382 0xd0433041bb9532))))))) (q (q (q (q (q (q (w 0x7061ef849c837b 0x726233885b08a9 0x25340e089450c79 0x179422f864c8397) (w 0x41c03780cf0bba 0x64c0e085490216 0x736235891a80df 0x7040c9811900dd)) (q (w 0x220a037c1cd0a92 0xd0420e41198586 0x7064af86148327 0x23a0a8c1510b45) (w 0x6c000408f858a 0x48a00ac01f002a 0x43408580cf01e6 0x22f41f987dc8037))) (q (q (w 0x33e112856a803f 0x3ce15b82c90c29 0x71a085c01504e1 0x541e441c7802a) (w 0x3e600a80f8839b 0x83a0e9c0151319 0x5411541d7802a 0x77600a824883b3)) (q (w 0x7120f0c01503e9 0x5401d41c5802a 0x5600a81548077 0xd720aac1850169) (w 0x129c3e441e58f42 0x10cc08441e98a96 0x1e940c880448213 0x178a0f5c4a11416)))) (q (q (q (w 0x4444cd407180e2 0x125c0f841118946 0x20403d800083df 0x5e4fb801680f7) (w 0x2a02040c14b0e21 0x2a417841e383c6 0x22c3cc40a98442 0x7d639f803e8117)) (q (w 0xa02018c0310e55 0x1143e4895904be 0x148423181750202 0x35c0248841033e) (w 0x285439d40498b22 0x14b40a9827a82eb 0x6e60dc876c82a7 0x7de27c805709f5))) (q (q (w 0x54a018c0310ef5 0x17720a9c54503c6 0x1120fdc6090dc6 0x67c4e780470c1e) (w 0x1e9408a87d283fb 0x45c0fb4115808a 0x45e2a285870b16 0x116c1de820b028d)) (q (w 0x10842d087c90f4a 0x51e2c8849f1392 0x7fe16485271015 0x452100c175007d) (w 0x1dfa102c047033e 0x6fc3c0420b84fa 0x28943a141bf8a1e 0x1e4c02d877e841b))))) (q (q (q (q (w 0x7e60fc8786841f 0x16444ac82091059 0x84624f83f28413 0x9da07dc0fb0065) (w 0x121a111c265056a 0x88c30d86191306 0x432112c0d701c2 0x35c50c822b8096)) (q (w 0x8ae1158106845b 0x1d82117c0310edd 0xfa406742338372 0x17b43758076819f) (w 0x26c178837f0b0e 0x17b42fb80e280ef 0x1dc101856b124e 0x286449e810d045a))) (q (q (w 0x15340b780cf0422 0xe00180fa80ef 0x1ca204dc0250e55 0x2a0c36940cf804a) (w 0x15ac49983df04ce 0x8842a685150422 0x384116893d0a92 0x38e3ba8a19044a)) (q (w 0xfa07dc775007d 0x2a540e0416f8e86 0x80e012872e8383 0x2dc03b8a1d0a29) (w 0x24f40a98225012e 0x1cfc04d80d701c2 0x33a03bc08b0eea 0x1c135849702aa)))) (q (q (q (w 0x1de0458077001e 0x25e06b885f01c5 0x1c04580771186 0x2dc132861c8137) (w 0x2e442680b31506 0x265c1d08159131e 0x119426a86ef0b76 0x441018a2702be)) (q (w 0x1dd420a809b0012 0x26e003808b00ee 0x5d40f78175012d 0x2de0448774812f) (w 0x2dc07780970049 0x7d2012c0770136 0x2dc0128201000e 0x1de03c873e804b))) (q (q (w 0x8bc00780070371 0x29c1554085810a 0x1c204bc5510306 0x41c086822b01e2) (w 0x2dc01f808480e3 0x27c3bc4025804a 0x9603b80248137 0x166428b815300ad)) (q (w 0x1fac10989210246 0x97404e8113115a 0x6dc3cf875b0012 0x17202bc497043e) (w 0x1d6c02b855d01ae 0x943bd81b70f3e 0x1e7c3ad803f0116 0x7c402e4057804a)))))) (q (q (q (q (q (w 0x6dc02b849701ae 0x943cf875b0ef6 0xf9c40a40578116 0x8740b9856b0d32) (w 0x45c13b82ad063e 0x44c05a8153094e 0x61400982f70a8a 0x88c3c3879f0eb6)) (q (w 0x1efc4ae86b901ae 0x17639c877b12ba 0x10f401080df0039 0x1d6c01f805c803b) (w 0x65c08440218f3e 0x160c0f3827909f2 0x1142e085c50b0e 0x282406b885f0446))) (q (q (w 0x1e7c39c80130a8a 0x1e1c3bd8021012e 0x9402b808b0156 0x3a2012c8030043) (w 0x5fc5154057833e 0xdfc079814480bb 0x15c06d860b0bba 0x16c10f87a50b42)) (q (w 0x6fc13e8497007a 0x16440db8a250966 0x58425f403d896e 0x1ecc019405b892a) (w 0x25e0a0801c80ef 0x1394133802b1265 0x41c086804b0bd6 0x1caa015c0210e96)))) (q (q (q (w 0x2763b7804b8026 0x5a2015c0d70055 0x9e42ff85f70006 0xd6c2c586410c8e) (w 0x15c21f804f0a2e 0x146c4e7804703fa 0x2744618545025e 0x94010802b01ae)) (q (w 0x1d9402e87888007 0x202c4b5851902ae 0xae00782cb09ca 0x81410580130e61) (w 0xc01080d70056 0x162c01984608057 0x186c0fe85170866 0xdfc02f86010c16))) (q (q (w 0xe64419851b0c9a 0x27d44458a4f025e 0x15744e781130a8a 0x2102019c0c90b22) (w 0x443be81b308ee 0x2400787430ec2 0x11c0cf81eb0066 0x1c940d9872e809f)) (q (w 0x17600480110026 0x1cba02fc0130e51 0x44009805d027a 0x7ac027800f00be) (w 0x242c88047033e 0xc01580d70066 0x17ba001c0250042 0x115c24684cb07ba))))) (q (q (q (q (w 0x742e682a3136a 0x1dd40078767087a 0x1ccc3c086b30282 0xe01280210006) (w 0x222c52780631159 0x15742a289cf0732 0x1dcc04e802b8b22 0x1dd400180250042)) (q (w 0xd72001c00312ba 0x1044567843501ee 0x93a012c37b0942 0xfa019c2bf12d6) (w 0xc17f87d50e96 0x58c002404f8042 0x296a002c37d0942 0x143ee87b50016))) (q (q (w 0x162c13381650c0e 0x9dc13d8611024e 0xbfc3ea8095008e 0x202c1d180c90362) (w 0xcc06b82bf0f6e 0x160108003009e 0xc002873f01f5 0x1dc400880d48007)) (q (w 0x1621e82bf00aa 0x173400480470091 0x35c3558141003a 0x1cac3ba873f096e) (w 0x2e0108003000a 0x1dd4025802b0ee5 0x2c0108003000a 0x2e016872a800b)))) (q (q (q (w 0x1600282530041 0x763ba880302dd 0x4440183270ef9 0x122016c01d0012) (w 0xb440187750e86 0xb606b801d008e 0xce5138465028d 0x1d1c4c380750035)) (q (w 0x127c00480110066 0x11ac2a4845b0292 0x10841de84151392 0xac3a5806e8037) (w 0xb43ba876f0036 0xc4018069003a 0x6ca002c0050042 0xe4408a81eb0a4a))) (q (q (w 0x15410481ff0106 0xafc040401b82be 0xb6009872e803b 0x6c01f80090022) (w 0x1cc0fd401b887a 0x273c325848f0bc6 0x15c30c861b0c2a 0x222c35a801d033e)) (q (w 0xe6432a40338b22 0x15340a684a700ea 0x7ac01981910152 0x222c35a819f003a) (w 0x66406b80338b22 0x6e21e84b70036 0x443ab88c30e95 0x6c024ca270e8e))))))))) (q (q (q (q (q (q (q (w 0x115c50680868037 0x202a00dc01b0546 0xc8c08081e504e6 0x178c33b83590d6a) (w 0x186430d843f0c8a 0xbb44da83cf018e 0x1dc3d9841305d6 0x239c2548a0b1412)) (q (w 0x12400d80f514c6 0x11c00e401b8b22 0xfc02f401d8d6a 0xfe007876702ea) (w 0xce06b84730065 0x3c3b38175096e 0x844ae801b007e 0x45200dc0050006))) (q (q (w 0x82434185250366 0x159a01fc19f008e 0x812024c77d0022 0xfc024827d007a) (w 0x67c00e81eb0012 0x257406b81bf008e 0x740df8032803b 0x740df8067041a)) (q (w 0xac1074033841a 0x8340df801d0066 0xc01080050036 0x41417d80268007) (w 0x63409940058526 0x32c0ad8305020e 0x6840668093055a 0xd443d1401b8006)))) (q (q (q (w 0x1dec045801b0022 0x1ce200dc75b09b2 0x6e001801b00fa 0x2c41a4817f09dd) (w 0x4cc083401d8006 0x32c010c18b060a 0x24c13582ad038e 0x2c40ea81a1019a)) (q (w 0xae001801b082a 0x23141f181e30235 0x14451e8a951106 0x2112019c545046a) (w 0x1c9c030848d017e 0x1a3408380ed0076 0x32c072875d0002 0x120c0ec815702f2))) (q (q (w 0xcc13581d5039e 0x1de420a84d90116 0x6c003802b0022 0x91c506402b8006) (w 0x6c003802b0ede 0xc0da88e28037 0x104423181108057 0xf629081668067)) (q (w 0xfe23b84c7024d 0x1edc4058477024d 0x4098803a808f 0x2f410d80910462) (w 0x120c1a486270d56 0x14c43b9872b029e 0xc3bc873f0036 0x6c29887788093))))) (q (q (q (q (w 0x6740ab84f08097 0x15943e98045040e 0x221c41785190abe 0x11bc4ba89730eea) (w 0x70c00e83490036 0x7402580090036 0x10f402440458022 0x7400880450ede)) (q (w 0xb1418c84c4808b 0x441fc8a1f0eae 0x6c00e85310036 0x12e43c801a8093) (w 0xec3478181046d 0x2f435681ad03c2 0x173c2a284831412 0x742cd877f0e5a))) (q (q (w 0x12400880090036 0x12e00180450096 0xcc01b82eb0861 0xce01e859111ce) (w 0xde398811304dd 0x120c05e80650001 0xc1a4821b03b2 0x1c9401e8036809f)) (q (w 0x189c048804f0e66 0x240f4801d087a 0x11400d80490022 0x14c06840118096) (w 0x8dc059884312e2 0x7600181868037 0x120a01bc0030311 0xc0c740458006)))) (q (q (q (w 0x12e00180e48093 0x5aa027c00301cd 0xc0bc40538006 0x15e00183d880ab) (w 0x71a030c0030215 0xc30940638006 0x19e00181ce80cb 0x76a034c00303a9)) (q (w 0xc4c5406f8006 0x1d600181f280e7 0x47203bc0030119 0xc0eb40818006) (w 0x21e00182168107 0x762046c0030451 0xc03e40918006 0x66001801880fb))) (q (q (w 0x71204ac00303c1 0xc01d409d8006 0x27e00180b08077 0x682053c00302e1) (w 0xc06640a98006 0x24e00180928157 0x572058c0030269 0x5ec51640038006)) (q (w 0x443b5876d0167 0x2cc29c40b9813e 0x4405c800f0ef2 0x17c40a840b3813e) (w 0xc2423b84630192 0x1d9c26c85910f6e 0x443b2875f0e76 0x23dc05980ab055a)))))) (q (q (q (q (q (w 0x23f405540b98166 0x1840c581a2817b 0x1dac394817b02ee 0x2ac054809f0022) (w 0x2ce05980bd0172 0xab4010c02100c5 0x2a404980cb0156 0x1cec3b380c48173)) (q (w 0x2e43b687650ebe 0x14e205cc0110166 0x2ac15680110042 0x8605480930196) (w 0x2ac15681c900fd 0x8405480930196 0x12340e8407f8172 0x1a343e484570d56))) (q (q (w 0x8542a287b70e92 0x4400780430ba2 0x2cc2ae80ab055a 0x842cd80b905fe) (w 0x1a4077402180fe 0x1fe010809f0022 0x62c0d280390075 0x44394806102da)) (q (w 0x2a404980ab013e 0x2f429c40218042 0x86010801100fe 0x15ac46281e3023d) (w 0x13644418a9500a2 0xe62a28021046a 0xee1138557008d 0x11e197833309f9)))) (q (q (q (w 0x4a420784710325 0x1fe26c80dd0bc6 0x443af813714dd 0x1de429c809b0186) (w 0x1bbc03f40938022 0x1864300863900a6 0x24c11385f10c2a 0x1d7c26c8a9512e2)) (q (w 0x1dcc39f87750022 0x4840d740538042 0x18c203fc497090a 0x20ac22b85b5055a) (w 0x84008873b0ece 0x18641ca80708127 0xb040288309025a 0xac2a1821d03ba))) (q (q (w 0x1d842e381431272 0x1d9c29c87bd0126 0x2a5426c873b0ed6 0x840298011143e) (w 0xac2f8803a8057 0xbfc00884d9152a 0x3c029402b8042 0x25c40de402b8056)) (q (w 0xa9c31d85210972 0xacc173802f025e 0xc1c2a280390232 0x1dd439f87730612) (w 0x8d400884d90ebe 0xe201dc0210056 0x1cec3b2802b018a 0x3c01d80110ece))))) (q (q (q (q (w 0x443af402b8076 0x1a8c492872c8073 0x1dba01dc0190056 0xec39f86ab0396) (w 0xee01c87750042 0x2a029c2eb0249 0xee01d802b0022 0x3fc02280b50031)) (q (w 0xac00887650e52 0x4a049c03b001e 0x3c35484a9016a 0x3bc00880450086) (w 0xac008803b0126 0x24e015872a8077 0x1540e680bb01d5 0x173c034805700ce))) (q (q (w 0x157400d868d012a 0x11439f800b0032 0x8400880930122 0xec01c812b0056) (w 0xac00880ee8017 0x9ba01cc0190037 0x129c11985910732 0x151405a8113092e)) (q (w 0x1d9c39d87650072 0x8400d80450056 0x2c007800b0022 0x4603d80268017) (w 0x6e04680810001 0x86025804f0001 0x9e02780a7006d 0x62c0c680630035)))) (q (q (q (w 0x2a400181d30526 0x6c047877a8037 0x9c09c86ab0462 0x1d7c39f80770152) (w 0x1cac3b7800b0eea 0xba405781c08037 0x191c1ad88f88057 0x13427185e5032a)) (q (w 0x14c2a9833b09aa 0x12ac25286730c9a 0x205c4a3895f0056 0xde54a89710432) (w 0x1dc43ba813b0edd 0x2c200dc00b0036 0xe602b81770b92 0x402780a70091))) (q (q (w 0xa9400c403b811a 0xcf441881028093 0x1dc439f80488097 0x10ba024c00b0eea) (w 0x27241ef83e308ba 0x1aac26a85450842 0xe404c87730ef2 0xc01d80f9031a)) (q (w 0x1cfc024877b00ae 0x1dc0c287710eea 0x12429c404f8016 0x12600d876f009e) (w 0x2ec55181cd0d19 0x2840758469108a 0x20407c80390ef2 0x12402b80670006))))))) (q (q (q (q (q (q (w 0x1dc0c2804f0ebe 0x6e005801b0ede 0xa4a01cc1ed02f9 0x126054818b05fa) (w 0x48403f82f9130d 0x16c2048a6d097e 0x1c39c8791009f 0x14e0058079092e)) (q (w 0x156054818d1199 0x14c2f4804f0e51 0x2c03c800f092e 0x13e00d80b70116) (w 0x13c029c8790035 0x8e5368022809f 0x13a02bc0070e71 0x1643c8404f8032))) (q (q (w 0x2d404540598016 0x13c24b805b8152 0x44c01240638036 0x12142ed80230c82) (w 0x1d6c50f896f043e 0x125c11a89b500b2 0x13c02b8063000e 0x12141c640238036)) (q (w 0x8c39487670e76 0x13c00d8497001e 0x1c03e402380a6 0x1e02980230036) (w 0x19c065819b00b5 0x1cec3b38539092e 0x8c027801b001e 0x1e00d8879000e)))) (q (q (q (w 0x8e00381f90035 0x118c3ee80c90efd 0xb143db814b08ee 0x16441c387810e86) (w 0x1cb401185f10efa 0x6e005801b000e 0x104c3f981a906b9 0x6a012ca1f01e2)) (q (w 0x1d0c15240198032 0x1df401180190f02 0xaa003c00b000e 0xfc405401992a2) (w 0x1642f882c50f6e 0xb402c82c50296 0x16c200dc00b000e 0x8e28c80070b8e))) (q (q (w 0x137a00cc0370031 0xcb4199875b0046 0x663a482ad0032 0x14642a181571245) (w 0xab4508857f003a 0xba440b8749043a 0x1b400384030b8e 0x8436340238152)) (q (w 0x22dc1e080a48043 0x20c3b988f908ae 0x3b400280490302 0x364086810700d6) (w 0x74c02a80210ebe 0x1b405480230d56 0x1c2e387750006 0x1d7c15683288007))))) (q (q (q (q (w 0x171c3ba80190e92 0x5a002c77b000e 0xa424082cf087a 0x20a00bc5c70ebe) (w 0x4fc06088ab08ae 0x8ac346893300d6 0x21440258107021a 0x14355801701b2)) (q (w 0x1dec2e3873f0006 0xe00d80070806 0x11dc23181b30ee5 0x17c41c380d30f6e) (w 0x16443ba873f0036 0x1c009872b0006 0x55c01a40038ef2 0xe5400e863b021a))) (q (q (w 0x8ea002c2ad1586 0x186430f862900e2 0xc2417280a30c22 0x5e00d8003060a) (w 0x13426a800f000a 0x1600d80030812 0xc04480790116 0x87c032858e8033)) (q (w 0x1f7452a86150822 0x135409e81b10192 0x1acc2f886b10043 0x16441c389e70d4a) (w 0x11a011c01b0006 0xb144b4801714fa 0x166c26a81b1009a 0x6c2f88591070e)))) (q (q (q (w 0x10f40438000802f 0x135c22b82e300aa 0x242c3c9874b0f6e 0x166c0038027002e) (w 0x10a00bc0190046 0x1d9c39d85f10042 0x642c88387002e 0x5e00d8003001e)) (q (w 0x6e4042807d00ad 0x7a00cc00f096e 0x7e2548a0b0f06 0x1c00f80130d45) (w 0x298c352401f8006 0x282435940218662 0x43c00f40238a1e 0x164426a813d0192))) (q (q (w 0xc00d80230042 0x1e0c0c880ac803f 0xc2548a09079e 0x842c4810e8043) (w 0xc00f86b114c6 0x8600b801f8036 0x115c04381ab0021 0x9c14f8973002a)) (q (w 0x7ac02e401180da 0xc003843d0022 0x135409e810f0e66 0x8404e85910036) (w 0x5c3988017000e 0x17c0038021013a 0x3c05480170032 0x112a008c003000e)))))) (q (q (q (q (q (w 0xc6415883950e0e 0x22418280af060e 0xba00aca1f00f2 0x54160831908a6) (w 0x2a5450f80790112 0x178a00ac0030036 0x13145618645004a 0x1e404480150632)) (q (w 0x560018a95143e 0x131400680731435 0xb14427831912d2 0xe1c54a8a1f0b36) (w 0xc00d800d8b22 0x440068014802f 0x1a006c0030036 0x5600680030032))) (q (q (w 0x59a010c5cd012d 0x8439940258a4a 0x324012826e8043 0x7aa012c01b0006) (w 0x43c012846312e6 0x1cc4001801b09aa 0x1c00980210e4a 0x3400a805f003e)) (q (w 0x440018007001e 0x2a40028796801b 0xf2c3cd8757002e 0x34004800d0006) (w 0x77c02881f68007 0xc2a284d50812 0x1dd43b88773000b 0x19141d840098016)))) (q (q (q (w 0x15ac0ef83b9005e 0x1dd42a284d509f2 0x2411a8771060e 0x263b9800b0006) (w 0x260048031000d 0x1dc43ba873f0549 0x2600580090006 0x44c02881a713a1)) (q (w 0x1e420480050756 0xc2a280590112 0x2400380190012 0x118c0dd40058116) (w 0xb1444a803d0f6e 0x1d1c3c585f103d2 0x2c00280090006 0x3428d85a8801b))) (q (q (w 0x102006c0050006 0x24b42e081850282 0x1c28787330046 0x2400285910006) (w 0x4640582ad054a 0x403080fd0091 0x1abc17b80550076 0x1d8c01381e90066)) (q (w 0xc3a3878b0e5e 0x340028009001e 0x42000c00b0152 0xc000851b1442) (w 0x1d2000c00d000a 0x114040801d0072 0x118c137400f8016 0x50400782ad0f6e))))) (q (q (w 0x7a401e80330d5e 0x34003878b0e5e 0x142cd800912ce 0x600580030002) (w 0x42cd89670549 0x1e0058003000a 0x1ccc46c815700dd 0x44b582ad000e)) (w 0x28003001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690538 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1130 21),Z2052,Z3491⟩,⟨(R u100 Z183 100),Z1331,Z2367,Z3898⟩,⟨(R (R Z560 u76 76) u107 107),Z1608,(R u100 Z2685 100),Z4026⟩,⟨Z936,(R u101 Z1889 101),Z2911,Z4135⟩⟩,⟨⟨(R u65 Z32 65),Z1189,Z2156,Z3551⟩,⟨Z353,(R u21 Z1449 21),(R u63 Z2394 63),Z3964⟩,⟨(R u14 Z677 14),Z1654,Z2767,Z4046⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4159⟩⟩,⟨⟨(R u65 Z69 65),Z1214,Z2276,Z3644⟩,⟨(R u1 Z421 1),(R u14 Z1514 14),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3984⟩,⟨Z813,(R Z1735 u36 36),Z2804,(R Z4084 u107 107)⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1231,(R u14 Z2336 14),Z3752⟩,⟨(R u14 Z476 14),(R Z1551 u78 78),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4004 u115 115)⟩,⟨Z899,(R (R Z1817 u107 107) u115 115),Z2863,Z4115⟩,⟨(R u21 Z1077 21),Z2021,Z3323,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1142 21),Z2057,Z3501⟩,⟨(R u14 Z258 14),(R (R Z1339 u89 89) u122 122),(R Z2379 u78 78),Z3905⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2695 u115 115) u124 124),Z4030⟩,⟨(R Z962 u27 27),(R u101 Z1894 101),(R u57 Z2926 57),(R Z4141 u115 115)⟩⟩,⟨⟨(R u1 Z37 1),Z1194,(R (R Z2167 u105 105) u122 122),Z3604⟩,⟨(R (R Z379 u16 16) u136 136),(R u85 Z1481 85),(R u63 Z2401 63),Z3970⟩,⟨(R (R (R u14 Z697 14) u16 16) u142 142),Z1658,Z2776,Z4068⟩,⟨Z1022,(R u101 Z1933 101),(R (R Z3183 u58 58) u190 190),Z1022⟩⟩,⟨⟨Z88,Z1218,(R u37 Z2285 37),Z3661⟩,⟨(R (R Z455 u89 89) u105 105),Z1518,Z2482,Z3990⟩,⟨Z830,(R u100 Z1752 100),Z2813,Z4088⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1983 u167 167),Z3305,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z139,(R u57 Z1254 57),(R u14 Z2342 14),Z3810⟩,⟨(R (R Z506 u76 76) u78 78),(R u63 Z1563 63),Z2586,Z4008⟩,⟨Z906,(R u100 Z1859 100),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4119⟩,⟨(R u21 Z1083 21),Z2031,Z3351,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),(R u57 Z2076 57),Z3517⟩,⟨Z331,(R u123 (R u91 Z1387 91) 123),(R u63 Z2385 63),Z3910⟩,⟨(R u14 Z622 14),Z1641,(R u37 (R u21 Z2719 21) 37),Z4037⟩,⟨(R Z985 u115 115),(R u101 Z1901 101),(R u63 (R u57 Z3106 57) 63),Z4146⟩⟩,⟨⟨(R u1 Z43 1),Z1198,Z2185,Z3612⟩,⟨Z401,(R u14 Z1503 14),Z2417,(R Z3974 u115 115)⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2791,(R Z4072 u115 115)⟩,⟨Z1036,(R u101 Z1939 101),(R (R Z3206 u122 122) u125 125),Z1036⟩⟩,⟨⟨(R u1 Z100 1),Z1223,(R u101 Z2304 101),Z3668⟩,⟨(R u12 Z463 12),Z1527,Z2486,Z3996⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,(R u63 Z2824 63),Z4092⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),(R (R Z3312 u124 124) u127 127),(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z152 12),Z1296,Z2346,Z3820⟩,⟨(R u12 Z516 12),(R u91 Z1580 91),(R (R Z2592 u113 113) u122 122),Z4014⟩,⟨Z923,(R u100 Z1867 100),Z2900,(R Z4125 u107 107)⟩,⟨(R u85 Z1106 85),(R u100 Z2043 100),Z3380,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3524⟩,⟨Z345,(R u91 Z1425 91),Z2389,Z3916⟩,⟨(R (R Z665 u69 69) u78 78),Z1647,Z2753,Z4042⟩,⟨Z995,(R u37 Z1907 37),(R u63 (R u57 Z3118 57) 63),(R Z4152 u115 115)⟩⟩,⟨⟨(R u65 Z63 65),Z1202,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3635⟩,⟨Z405,(R u14 Z1510 14),Z2437,Z3979⟩,⟨Z775,Z1712,Z2797,Z4077⟩,⟨Z1040,(R u37 Z1959 37),(R u63 Z3226 63),Z1040⟩⟩,⟨⟨(R u65 Z116 65),Z1227,Z2330,Z3691⟩,⟨(R u14 (R u12 Z472 12) 14),Z1539,Z2541,Z4000⟩,⟨Z894,Z1785,(R (R Z2854 u115 115) u127 127),Z4096⟩,⟨(R u85 Z1069 85),(R u101 Z2000 101),Z3318,(R u85 Z1069 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2356,Z3854⟩,⟨Z525,Z1587,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4021⟩,⟨Z929,(R u37 Z1874 37),Z2907,(R Z4129 u107 107)⟩,⟨(R u85 Z1110 85),Z2047,Z3446,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1131 21),(R u100 Z2054 100),Z3495⟩,⟨(R u100 Z186 100),(R (R Z1336 u89 89) u122 122),Z2369,Z3899⟩,⟨(R u12 Z567 12),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2686,(R Z4027 u115 115)⟩,⟨Z943,(R u101 Z1890 101),(R u57 Z2923 57),Z4136⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1191,Z2161,Z3557⟩,⟨Z365,(R u21 Z1452 21),Z2395,Z3966⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1655,Z2768,Z4048⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4163⟩⟩,⟨⟨(R u65 Z70 65),Z1215,(R u37 Z2278 37),Z3645⟩,⟨(R u65 Z434 65),Z1515,Z2467,Z3987⟩,⟨Z823,(R u100 Z1749 100),Z2806,Z4085⟩,⟨(R u21 Z1049 21),(R u37 Z1971 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1232,(R u14 Z2339 14),Z3756⟩,⟨(R u14 Z478 14),Z1553,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4005⟩,⟨Z901,(R u100 Z1854 100),Z2869,Z4116⟩,⟨(R u21 Z1078 21),Z2025,Z3325,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1144 21),(R u57 Z2067 57),Z3503⟩,⟨(R u14 Z262 14),(R Z1340 u122 122),(R Z2380 u78 78),Z3907⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1634,Z2700,Z4032⟩,⟨(R u91 Z967 91),(R u101 Z1895 101),(R u57 Z2927 57),Z4142⟩⟩,⟨⟨(R u1 Z38 1),Z1195,(R (R Z2168 u105 105) u122 122),Z3608⟩,⟨Z385,(R (R Z1496 u89 89) u125 125),(R u63 Z2402 63),(R Z3971 u107 107)⟩,⟨Z724,Z1659,Z2777,(R Z4069 u107 107)⟩,⟨Z1027,(R u101 Z1934 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1027⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R u37 Z2287 37),Z3663⟩,⟨Z459,(R u14 Z1519 14),Z2483,Z3991⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1753 100),(R u63 Z2814 63),(R Z4089 u115 115)⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),Z3306,(R u85 Z1060 85)⟩⟩,⟨⟨Z141,(R Z1256 u27 27),Z2343,Z3811⟩,⟨(R (R Z507 u76 76) u78 78),(R u63 Z1569 63),(R (R Z2588 u113 113) u122 122),Z4009⟩,⟨Z908,(R u100 Z1862 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4120⟩,⟨(R u21 Z1085 21),(R Z2033 u36 36),Z3352,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),(R u57 Z2080 57),Z3519⟩,⟨Z334,(R u91 (R Z1388 u89 89) 91),Z2386,(R Z3911 u115 115)⟩,⟨(R u14 Z625 14),Z1643,(R u37 (R u21 Z2720 21) 37),Z4039⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),(R Z4148 u115 115)⟩⟩,⟨⟨(R u1 Z44 1),Z1199,Z2188,Z3613⟩,⟨Z402,Z1504,(R (R Z2429 u107 107) u127 127),Z3975⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),Z2792,Z4073⟩,⟨Z1037,(R u101 Z1940 101),(R (R Z3207 u122 122) u125 125),Z1037⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R u101 Z2317 101),Z3670⟩,⟨(R u14 Z465 14),Z1530,Z2487,(R Z3997 u107 107)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1763,Z2829,Z4093⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),(R (R Z3313 u124 124) u127 127),(R u85 Z1065 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1305,(R u14 Z2347 14),Z3821⟩,⟨(R u12 Z517 12),Z1582,(R Z2593 u122 122),Z4017⟩,⟨Z924,(R u100 Z1868 100),Z2901,(R (R Z4126 u107 107) u115 115)⟩,⟨(R u85 Z1107 85),(R u100 Z2044 100),Z3422,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1180,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3525⟩,⟨(R Z348 u69 69),Z1431,(R u63 Z2390 63),Z3961⟩,⟨(R (R Z666 u69 69) u78 78),Z1649,Z2764,(R Z4043 u115 115)⟩,⟨Z1001,(R u37 Z1908 37),Z3158,Z4154⟩⟩,⟨⟨(R u65 Z64 65),Z1205,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3639⟩,⟨Z406,Z1511,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3981⟩,⟨Z776,Z1729,Z2799,Z4081⟩,⟨Z1041,(R u37 Z1960 37),(R u63 Z3227 63),Z1041⟩⟩,⟨⟨(R u65 Z117 65),Z1228,Z2332,Z3692⟩,⟨(R u12 Z473 12),Z1541,Z2547,Z4001⟩,⟨Z896,(R Z1787 u36 36),(R (R Z2858 u115 115) u127 127),Z4099⟩,⟨(R u85 Z1073 85),Z2009,Z3319,(R u85 Z1073 85)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2358,Z3866⟩,⟨(R Z538 u27 27),(R u91 Z1591 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4023⟩,⟨Z930,(R u37 Z1879 37),Z2908,(R Z4131 u107 107)⟩,⟨(R u85 Z1111 85),(R u100 Z2048 100),Z3447,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1133 21),(R u100 Z2055 100),Z3496⟩,⟨(R Z188 u76 76),(R (R Z1337 u89 89) u122 122),Z2372,Z3900⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u100 Z2689 100),Z4028⟩,⟨Z946,(R u101 Z1891 101),(R u57 Z2924 57),Z4137⟩⟩,⟨⟨Z35,Z1192,(R (R Z2164 u105 105) u122 122),Z3559⟩,⟨Z372,(R u21 Z1456 21),(R u63 Z2398 63),Z3967⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1656,Z2770,Z4065⟩,⟨Z1016,(R u37 Z1914 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1016⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R u37 Z2281 37),Z3649⟩,⟨(R u65 Z437 65),(R u14 Z1516 14),Z2474,Z3988⟩,⟨(R (R Z824 u76 76) u78 78),(R u100 Z1750 100),(R u63 Z2811 63),Z4086⟩,⟨(R u21 Z1052 21),(R u37 Z1972 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2340,Z3773⟩,⟨Z495,(R u63 Z1557 63),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4006⟩,⟨Z903,(R u100 Z1855 100),Z2875,(R Z4117 u115 115)⟩,⟨(R u21 Z1080 21),Z2026,Z3327,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1156 85),(R u57 Z2070 57),Z3505⟩,⟨(R Z270 u5 5),(R u91 Z1384 91),Z2382,(R Z3908 u107 107)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1635,(R u37 (R u21 Z2710 21) 37),Z4035⟩,⟨(R u91 Z970 91),(R u101 Z1896 101),(R u57 Z2928 57),Z4143⟩⟩,⟨⟨(R u1 Z39 1),Z1196,(R Z2169 u122 122),Z3610⟩,⟨Z396,Z1500,Z2404,Z3972⟩,⟨Z743,(R u37 (R u1 Z1666 1) 37),Z2778,Z4070⟩,⟨Z1028,(R u101 Z1936 101),Z3204,Z1028⟩⟩,⟨⟨(R u1 Z91 1),Z1221,(R u37 Z2291 37),Z3665⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1520 14),Z2484,Z3992⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1754 100),(R u63 Z2815 63),(R Z4090 u115 115)⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),Z3310,(R u85 Z1061 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1288,(R u14 Z2344 14),Z3816⟩,⟨Z512,(R u63 Z1573 63),(R (R Z2589 u113 113) u122 122),Z4010⟩,⟨Z920,(R u100 Z1865 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4122⟩,⟨(R u85 Z1103 85),(R Z2034 u36 36),Z3359,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1168 85),Z2117,Z3521⟩,⟨Z335,(R u91 Z1421 91),Z2387,Z3913⟩,⟨(R Z644 u5 5),Z1644,(R u101 (R u85 Z2736 85) 101),(R Z4040 u107 107)⟩,⟨Z990,Z1905,(R u57 Z3112 57),(R Z4149 u115 115)⟩⟩,⟨⟨(R u1 Z45 1),Z1200,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3632⟩,⟨Z403,(R u14 Z1506 14),(R (R Z2434 u107 107) u127 127),Z3976⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),Z2794,Z4074⟩,⟨Z1038,(R u101 Z1941 101),(R (R Z3209 u122 122) u125 125),Z1038⟩⟩,⟨⟨(R u1 Z103 1),Z1225,(R (R Z2325 u105 105) u125 125),Z3689⟩,⟨(R u14 (R u12 Z470 12) 14),Z1533,(R u57 Z2490 57),(R Z3998 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2842,Z4094⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R (R Z3315 u124 124) u127 127),(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2348 14),Z3823⟩,⟨(R u12 Z519 12),(R u91 Z1584 91),Z2606,Z4019⟩,⟨Z925,(R u100 Z1869 100),Z2903,(R Z4127 u107 107)⟩,⟨(R u85 Z1108 85),Z2045,Z3427,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545⟩,⟨(R Z349 u69 69),(R (R Z1446 u76 76) u124 124),Z2391,Z3962⟩,⟨(R (R Z668 u69 69) u78 78),Z1650,Z2765,Z4044⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1909 37),Z3166,Z4155⟩⟩,⟨⟨(R u65 Z66 65),Z1206,(R u100 Z2260 100),Z3641⟩,⟨(R u1 Z408 1),(R u14 Z1512 14),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3982⟩,⟨Z811,Z1732,Z2802,Z4082⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),(R u63 Z3231 63),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1229,(R u14 Z2333 14),Z3694⟩,⟨(R u12 Z474 12),Z1544,Z2560,Z4002⟩,⟨Z897,(R Z1788 u36 36),Z2859,Z4100⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,Z3321,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z179,Z1326,Z2361,Z3868⟩,⟨(R u91 Z550 91),(R u91 Z1596 91),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4024 u107 107)⟩,⟨Z932,(R u37 Z1882 37),Z2909,Z4133⟩,⟨(R u85 Z1112 85),(R u100 Z2049 100),Z3488,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),(R u100 Z2056 100),Z3500⟩,⟨Z247,(R (R Z1338 u89 89) u122 122),(R Z2377 u78 78),Z3901⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u100 Z2692 100),Z4029⟩,⟨(R Z957 u27 27),(R u101 Z1892 101),(R u57 Z2925 57),Z4139⟩⟩,⟨⟨(R u1 Z36 1),Z1193,(R (R Z2166 u105 105) u122 122),Z3560⟩,⟨(R (R Z378 u16 16) u136 136),(R u21 Z1458 21),(R u63 Z2399 63),Z3968⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),Z1657,Z2771,Z4066⟩,⟨Z1021,(R Z1931 u166 166),(R (R Z3182 u64 64) u190 190),Z1021⟩⟩,⟨⟨Z87,Z1217,(R u37 Z2284 37),Z3651⟩,⟨(R u65 Z443 65),(R u14 Z1517 14),Z2476,Z3989⟩,⟨(R (R Z825 u76 76) u78 78),(R u100 Z1751 100),Z2812,Z4087⟩,⟨(R u21 Z1057 21),(R u37 Z1974 37),Z3304,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2341,Z3774⟩,⟨Z505,(R u63 Z1562 63),Z2580,Z4007⟩,⟨Z904,(R u100 Z1858 100),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4118⟩,⟨(R u21 Z1081 21),Z2027,Z3328,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),(R u57 Z2074 57),Z3506⟩,⟨(R (R Z298 u69 69) u78 78),(R u123 (R u91 Z1386 91) 123),Z2383,Z3909⟩,⟨(R u14 Z621 14),Z1640,(R u37 (R u21 Z2716 21) 37),Z4036⟩,⟨(R u91 Z979 91),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4144⟩⟩,⟨⟨(R u1 Z40 1),Z1197,Z2181,Z3611⟩,⟨Z400,Z1501,Z2412,Z3973⟩,⟨Z751,(R u37 (R u1 Z1672 1) 37),Z2790,Z4071⟩,⟨Z1033,(R u101 Z1937 101),(R (R Z3205 u122 122) u125 125),Z1033⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R Z2299 u173 173),Z3666⟩,⟨(R u12 Z462 12),Z1522,Z2485,Z3995⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,(R u63 Z2823 63),Z4091⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R (R Z3311 u124 124) u127 127),(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1293,(R u14 Z2345 14),Z3817⟩,⟨(R u12 Z513 12),(R Z1574 u27 27),(R (R Z2591 u113 113) u122 122),Z4013⟩,⟨Z921,(R u100 Z1866 100),Z2898,(R Z4124 u107 107)⟩,⟨(R u85 Z1105 85),(R u100 Z2042 100),Z3373,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),Z2135,Z3522⟩,⟨Z336,(R u91 Z1422 91),(R u63 Z2388 63),Z3914⟩,⟨Z656,Z1646,(R u101 (R u85 Z2742 85) 101),Z4041⟩,⟨Z992,(R u37 Z1906 37),(R u63 (R u57 Z3117 57) 63),(R Z4150 u115 115)⟩⟩,⟨⟨(R u65 Z62 65),Z1201,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3633⟩,⟨Z404,Z1507,Z2435,Z3977⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),Z2796,Z4075⟩,⟨Z1039,Z1958,(R Z3210 u122 122),Z1039⟩⟩,⟨⟨(R u1 Z104 1),Z1226,Z2329,Z3690⟩,⟨(R u14 (R u12 Z471 12) 14),Z1537,Z2511,Z3999⟩,⟨Z883,Z1782,(R (R Z2853 u115 115) u127 127),Z4095⟩,⟨(R u85 Z1068 85),(R u101 Z1999 101),Z3317,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2349 14),Z3825⟩,⟨(R u12 Z521 12),(R u91 Z1585 91),Z2613,Z4020⟩,⟨Z927,(R u100 Z1870 100),Z2906,(R Z4128 u107 107)⟩,⟨(R u85 Z1109 85),Z2046,Z3430,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3546⟩,⟨(R Z352 u69 69),Z1447,(R u63 Z2392 63),Z3963⟩,⟨(R (R Z669 u69 69) u78 78),Z1653,Z2766,Z4045⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z3178,Z4158⟩⟩,⟨⟨(R u65 Z67 65),Z1213,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3642⟩,⟨(R u1 Z417 1),Z1513,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3983⟩,⟨Z812,(R Z1734 u36 36),Z2803,(R Z4083 u107 107)⟩,⟨(R u21 Z1045 21),(R u37 Z1969 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1230,Z2335,Z3696⟩,⟨(R u12 Z475 12),(R Z1550 u78 78),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4003 u115 115)⟩,⟨Z898,(R u100 Z1798 100),Z2862,(R Z4114 u107 107)⟩,⟨Z1076,Z2019,Z3322,Z1076⟩⟩,⟨⟨(R u100 Z180 100),Z1328,Z2366,Z3897⟩,⟨(R u91 Z555 91),Z1606,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4025⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2910,(R Z4134 u115 115)⟩,⟨Z1129,Z2051,Z3489,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
