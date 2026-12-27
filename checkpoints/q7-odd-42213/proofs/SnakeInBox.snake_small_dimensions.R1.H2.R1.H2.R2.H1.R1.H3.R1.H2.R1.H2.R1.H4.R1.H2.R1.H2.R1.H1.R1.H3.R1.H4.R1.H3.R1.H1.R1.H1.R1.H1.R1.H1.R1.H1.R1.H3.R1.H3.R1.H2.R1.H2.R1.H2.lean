import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (lf 1368103) (lf 5839151123) (lf 3449251)) (node (lf 84122371432581) (lf 3288719401) (lf 14832853149) (lf 3547567)) (node (lf 83418980732527781374738436) (lf 4094009373) (lf 125909249589412) (lf 9663922192)) (node (lf 120409073885339) (lf 13289160840) (lf 2056403) (lf 1597475))) (node (node (node (lf 872488965) (lf 15301697636) (lf 872488965) (lf 872488965)) (lf 26940786663433) (lf 120960574963908) (lf 3277079)) (node (lf 9961593105863934074886) (lf 3557187603) (lf 69825498701911) (lf 3539285)) (node (lf 117108525670533) (lf 21475328048) (lf 8121016421) (lf 92369177608216)) (node (lf 88521223397525) (lf 1679437) (lf 140754200477880) (lf 16644333688))) (node (node (lf 7231862348606289805445) (lf 1925293) (lf 1108007568553853078) (lf 3490079)) (node (lf 7674638256168252833928) (lf 101716973625493) (lf 140202699612375) (lf 3309923)) (node (lf 5838659603) (lf 15369609413) (lf 1941613) (lf 92369446043676)) (node (lf 88521223381137) (lf 5436465223) (lf 15906611389) (lf 13087703092))) (node (node (lf 13355835527) (lf 15906218125) (lf 1810525) (lf 3424565)) (node (lf 15944596496403) (lf 136351858458776) (lf 1153045214564942032) (lf 3449251)) (node (lf 153933305790472) (lf 13893165191) (lf 1144045712696787118) (lf 12080021534)) (node (lf 29140078370853) (lf 6510223437) (lf 17249067257) (lf 15301640259)))) (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 14698602707) (lf 3178761)) (node (lf 11342520453) (lf 3288702993) (lf 15101305037) (lf 3342661)) (node (lf 99516071190675) (lf 12685107357) (lf 7449927719) (lf 98965710602256)) (node (lf 119859250954395) (lf 630851) (lf 1728691) (lf 14228414548))) (node (node (node (lf 4630618117) (lf 15435915366) (lf 4630618117) (lf 4630618117)) (lf 101716168335497) (lf 120960574849172) (lf 3424537)) (node (lf 44531361898505) (lf 12148170899) (lf 69825498701855) (lf 3490135)) (node (lf 7822230218758660702340) (lf 680003) (lf 8121016361) (lf 116558433779736)) (node (lf 121508719763613) (lf 6241755205) (lf 2056315) (lf 11274838056))) (node (node (lf 2617319431) (lf 1532067) (lf 6241869851) (lf 3211559)) (node (lf 82814444134824463330082835) (lf 846776247694688404) (lf 1144037465621446862) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 15369543813) (lf 1067481769849749676) (lf 116558702215196)) (node (lf 88521156264080) (lf 7449731143) (lf 137454792966332) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 7449485359) (lf 53332555767837) (lf 3408183)) (node (lf 46731190509587) (lf 4094124059) (lf 1153045214564843680) (lf 3187075)) (node (lf 101715631349911) (lf 127008023109831) (lf 7315529777) (lf 14362001438)) (node (lf 55528894275589) (lf 14027448465) (lf 141304291852512) (lf 876611)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1744981) (lf 3293455)) (node (lf 11342651529) (lf 401425) (lf 121510330736797) (lf 3162443)) (node (lf 117110136283283) (lf 12684992669) (lf 127008828350631) (lf 117657408552976)) (node (lf 51129237069845) (lf 12175328519692063703106) (lf 16712130775) (lf 15033720928))) (node (node (node (lf 10000343173) (lf 16643981419) (lf 10000343173) (lf 10000343173)) (lf 828755251310133384) (lf 1540278906820018198) (lf 3162395)) (node (lf 10035389090457605750792) (lf 33538661834773) (lf 52232641437727) (lf 3293533)) (node (lf 47830433718291) (lf 1728707) (lf 991273) (lf 126454038577176)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 13946306040904549089338) (lf 123156577386536))) (node (node (lf 4764917767) (lf 4094042157) (lf 16846135515) (lf 3195179)) (node (lf 14161191059) (lf 170427658059798) (lf 1585320401457348688) (lf 3539313)) (node (lf 117657945956498) (lf 125908377182341) (lf 8523735087) (lf 126454307012636)) (node (lf 319523) (lf 14027448463) (lf 1720444884832075870) (lf 136351522422836))) (node (node (lf 22541666164741) (lf 11879702695) (lf 12839366271999406604316) (lf 3277117)) (node (lf 46731190542357) (lf 12819325107) (lf 15504023779) (lf 3416479)) (node (lf 828746454143238280) (lf 8486466157489704943750) (lf 1007667) (lf 1925150)) (node (lf 99517145063557) (lf 123709085556881) (lf 3227907) (lf 17046683715)))) (node (node (node (node (lf 1335443) (lf 15772418144) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 12544200348022960848916) (lf 3178773)) (node (lf 112710479126669) (lf 97318457409680) (lf 53332690034775) (lf 3342667)) (node (lf 99516071190661) (lf 21475328048) (lf 1108012517094375590) (lf 85772107743256)) (node (lf 51131384569877) (lf 1695939) (lf 2039929) (lf 15436374118))) (node (node (node (lf 13221601413) (lf 139654620758136) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 1108007568553951430) (lf 3391773)) (node (lf 7674566190327676371080) (lf 1387141674136010772) (lf 140202833862875) (lf 3440993)) (node (lf 1677910023) (lf 46734412128261) (lf 1941739) (lf 139648178307096)) (node (lf 1288046537603203086) (lf 15906611405) (lf 17249034461) (lf 15771959336))) (node (node (lf 11208302727) (lf 12684992677) (lf 14967070875) (lf 3326251)) (node (lf 12013756563) (lf 136901614280857) (lf 193520556802128) (lf 3252619)) (node (lf 1253401) (lf 56630687883271) (lf 131407143362735) (lf 139648446742556)) (node (lf 1368227) (lf 16040714383) (lf 141304358887647) (lf 14362001475))) (node (node (lf 9731907719) (lf 16040452263) (lf 15101305051) (lf 3440961)) (node (lf 29139004465157) (lf 4094124085) (lf 13134568224772871192612) (lf 3441023)) (node (lf 10404369013426501156891) (lf 14027366537) (lf 2023651) (lf 11275624488)) (node (lf 6641602578041397330052) (lf 5839167571) (lf 3318163) (lf 125358553464916))))) (node (node (node (node (node (lf 548869) (lf 139652204838996) (lf 548869) (lf 548869)) (lf 3154452519) (lf 14430150867) (lf 3514795)) (node (lf 9731907717) (lf 3288719377) (lf 123709890928845) (lf 3178821)) (node (lf 83418980840614172431630340) (lf 11658617006051033448476) (lf 129757741613220) (lf 9663963152)) (node (lf 120409073868947) (lf 13960265864) (lf 2056371) (lf 1335363))) (node (node (node (lf 1409359877) (lf 15772450916) (lf 1409359877) (lf 1409359877)) (lf 3288670247) (lf 120960574963860) (lf 3293463)) (node (lf 113809185431687) (lf 483379) (lf 53332690001951) (lf 3359063)) (node (lf 117110136348821) (lf 1597507) (lf 6913040425) (lf 98966247473176)) (node (lf 88521223397517) (lf 5436448837) (lf 140754200477880) (lf 17046683683))) (node (node (lf 1105927) (lf 1433763) (lf 9076798001593970114710) (lf 3522847)) (node (lf 1204243) (lf 846777897163571364) (lf 140202699579599) (lf 3342691)) (node (lf 2080563207) (lf 13758931077) (lf 15906676941) (lf 98966515908636)) (node (lf 123705863938201) (lf 6376005711) (lf 140754267504860) (lf 116560312827956))) (node (node (lf 11208417415) (lf 1433647) (lf 53332555817045) (lf 3506485)) (node (lf 29138736029715) (lf 136351858360472) (lf 1013431976714698912) (lf 3473785)) (node (lf 153933305774088) (lf 15503909063) (lf 909361) (lf 548894)) (node (lf 29139809902597) (lf 53331750395921) (lf 17249067233) (lf 15302418532)))) (node (node (node (node (lf 1106053) (lf 14362173526) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 14430134419) (lf 3293449)) (node (lf 92919001391241) (lf 401453) (lf 123709890863261) (lf 3211591)) (node (lf 117108257235091) (lf 103915996946589) (lf 6912794663) (lf 9664225296)) (node (lf 981886983818403986) (lf 745549) (lf 1126035161941164210) (lf 14362001443))) (node (node (node (lf 2483200005) (lf 15772467302) (lf 2483200005) (lf 2483200005)) (lf 101716168319113) (lf 1761367) (lf 3473689)) (node (lf 44533509398543) (lf 12550824083) (lf 69825364451415) (lf 3539287)) (node (lf 1237015) (lf 811075) (lf 991333) (lf 117657945423896)) (node (lf 6936696433977169445004) (lf 7315628109) (lf 8523833435) (lf 13087604776))) (node (node (lf 4764803079) (lf 1925307) (lf 6376087635) (lf 3227943)) (node (lf 10134659219) (lf 846777897163456660) (lf 1843297) (lf 3375473)) (node (lf 118207768879251) (lf 125908377247941) (lf 1957999) (lf 117658213859356)) (node (lf 123156108116112) (lf 14027448519) (lf 140753327849660) (lf 126455917625396))) (node (node (lf 1122313) (lf 3154436111) (lf 53332555702301) (lf 3424567)) (node (lf 46732801122323) (lf 8254890043) (lf 1153045214430625952) (lf 3219847)) (node (lf 101715094462601) (lf 118211393151111) (lf 663601) (lf 15033171998)) (node (lf 88255274378863047984037892) (lf 123709085573265) (lf 3162371) (lf 1925187)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 1531274456545771588) (lf 3457297)) (node (lf 9887797121270329483268) (lf 97318524493969) (lf 14832803997) (lf 3244363)) (node (lf 86321931657349) (lf 851282596235411612) (lf 1108016365720846534) (lf 123154966773776)) (node (lf 51131384569883) (lf 1695949) (lf 17114783975) (lf 15301640227))) (node (node (node (lf 11074084997) (lf 16644923512) (lf 11074084997) (lf 11074084997)) (lf 828759099802173576) (lf 1540282755446259734) (lf 3244315)) (node (lf 10035389090457605734408) (lf 1387141674136125476) (lf 69825364418591) (lf 3318163)) (node (lf 17044108140551) (lf 1859779) (lf 909419) (lf 10201423896)) (node (lf 8117414155484147122316) (lf 14832738501) (lf 2089211) (lf 125355600674856))) (node (node (lf 4765048839) (lf 4094009381) (lf 14832853147) (lf 3244331)) (node (lf 10403111059) (lf 20804059158) (lf 193520556818524) (lf 3359091)) (node (lf 963853893275631750) (lf 8412670172895966150788) (lf 69826438291503) (lf 10469859356)) (node (lf 417827) (lf 14966972615) (lf 210015244730478) (lf 139650057355316))) (node (node (lf 22541666230281) (lf 11879702671) (lf 12839352759550854397980) (lf 3350935)) (node (lf 29138736029701) (lf 12550824091) (lf 8634112179769926238370) (lf 3359103)) (node (lf 828750302635278472) (lf 14027382981) (lf 679987) (lf 16643981342)) (node (lf 125906229469349) (lf 15101206673) (lf 3252619) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1531274456545656852) (lf 3277077)) (node (lf 112710479093893) (lf 1466419) (lf 69825498701915) (lf 3375445)) (node (lf 117108257235077) (lf 2621500) (lf 1108016365720617126) (lf 10200793112)) (node (lf 51131384569869) (lf 1794255) (lf 3080313) (lf 1925155))) (node (node (lf 11074183301) (lf 1433773) (lf 999917328870719638) (lf 3440925)) (node (lf 7674638247921714299016) (lf 101716973740197) (lf 123710025162959) (lf 3490145)) (node (lf 47830433718279) (lf 55531042021381) (lf 1958123) (lf 10469228572)) (node (lf 1288081172555055126) (lf 15906480269) (lf 17248919773) (lf 136350717116456))) (node (node (lf 13355786375) (lf 11611185293) (lf 14698569883) (lf 3457327)) (node (lf 14161240211) (lf 136901614182553) (lf 123710025212065) (lf 3375481)) (node (lf 1261021641035644936) (lf 12027736546106338197510) (lf 1144045712696983758) (lf 286750)) (node (lf 1466531) (lf 8781650092566125265038) (lf 9445881521099734106334) (lf 14362894422))) (node (node (lf 92919001325703) (lf 16040583343) (lf 123709890977949) (lf 3473729)) (node (lf 46731190509573) (lf 4094124061) (lf 130307497435301) (lf 3506559)) (node (lf 10404369013426366930962) (lf 13960265924) (lf 2023635) (lf 12080021539)) (node (lf 8412490009117514285188) (lf 6107603027) (lf 3326211) (lf 126458065109076))))) (node (node (node (node (node (lf 548871) (lf 123159664394326) (lf 548871) (lf 548871)) (lf 2751782919) (lf 14698586323) (lf 3547567)) (node (lf 92919001325701) (lf 401455) (lf 15101305045) (lf 3227973)) (node (lf 83418980840616371454885892) (lf 103916399665309) (lf 1892455) (lf 10939924496)) (node (lf 102265051635858) (lf 13960249480) (lf 1859795) (lf 1597603))) (node (node (node (lf 2483101701) (lf 136354743648356) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 117112082825364) (lf 3375385)) (node (lf 113261375774854) (lf 417811) (lf 69825498701903) (lf 3408215)) (node (lf 117110136283269) (lf 565315) (lf 991335) (lf 10201096216)) (node (lf 103914654638235) (lf 6241787981) (lf 16712122552) (lf 17046986878))) (node (node (lf 1006706695) (lf 1532079) (lf 1794139) (lf 3178789)) (node (lf 1543675923) (lf 846777897163571348) (lf 1144037465621479638) (lf 3391845)) (node (lf 5838725143) (lf 15369674949) (lf 15906676909) (lf 10469531676)) (node (lf 123705863938193) (lf 7449747535) (lf 140754267504828) (lf 117659824472116))) (node (node (lf 13355901063) (lf 3288719399) (lf 53332555816989) (lf 3522869)) (node (lf 46730922074131) (lf 1531963) (lf 1153045214564941984) (lf 3506553)) (node (lf 88520954929301) (lf 14430036103) (lf 7449747505) (lf 1597470)) (node (lf 55528894308389) (lf 6510223377) (lf 141304358969569) (lf 15435874371)))) (node (node (node (node (lf 1204357) (lf 15772336214) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 14698569875) (lf 3293453)) (node (lf 10268844169) (lf 3288670225) (lf 15101304989) (lf 3227975)) (node (lf 99516339626131) (lf 12685058221) (lf 61029808136231) (lf 13087408144)) (node (lf 119859250946194) (lf 647235) (lf 17114800375) (lf 14362632278))) (node (node (node (lf 4630814725) (lf 136354877866086) (lf 4630814725) (lf 4630814725)) (lf 828759099802173604) (lf 1540282755446358086) (lf 3490073)) (node (lf 44533509398537) (lf 837768498751226002) (lf 52232909938719) (lf 3178845)) (node (lf 17044108140563) (lf 1614019) (lf 827433) (lf 123155503644696)) (node (lf 8117288054694580748428) (lf 14027432133) (lf 8523833403) (lf 116559507521576))) (node (node (lf 1543626759) (lf 1053944579064430754) (lf 6376087579) (lf 3309863)) (node (lf 10403094675) (lf 20804157478) (lf 53332690051153) (lf 3457393)) (node (lf 118207768879239) (lf 117111747289221) (lf 8523735143) (lf 123155772080156)) (node (lf 1335331) (lf 14966989007) (lf 2089087) (lf 12080472116))) (node (node (lf 13745036271623) (lf 7449468967) (lf 51132995575837) (lf 3506487)) (node (lf 15944596496389) (lf 12819341499) (lf 6913040483) (lf 3277179)) (node (lf 720660063086346376) (lf 127007486173319) (lf 1657385143260282928) (lf 15301640222)) (node (lf 99517413531813) (lf 15101206733) (lf 3187075) (lf 16643981379)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 1531274456545771540) (lf 3522833)) (node (lf 86321394720901) (lf 97318390276241) (lf 14832738461) (lf 3260747)) (node (lf 99516339658901) (lf 12819316910) (lf 1108016365720846502) (lf 126453501706256)) (node (lf 33537050976269) (lf 1679555) (lf 17114783959) (lf 15302156388))) (node (node (node (lf 13221568645) (lf 17046683755) (lf 13221568645) (lf 13221568645)) (lf 828759099802157192) (lf 12617996332616565440534) (lf 3293467)) (node (lf 114910844690577) (lf 1387141674136125460) (lf 69825364353055) (lf 3375457)) (node (lf 2080579607) (lf 1613893) (lf 876643) (lf 15771828248)) (node (lf 8117414157133615890572) (lf 15906480325) (lf 2056411) (lf 126455112319016))) (node (node (lf 9597689991) (lf 11879686309) (lf 14967070931) (lf 3260715)) (node (lf 12013723795) (lf 101716973658265) (lf 1585320401457348688) (lf 3391859)) (node (lf 117657945956486) (lf 1630279) (lf 140203773452495) (lf 15771861020)) (node (lf 811043) (lf 16040714439) (lf 210015244730462) (lf 14227767363))) (node (node (lf 9740061023700435124228) (lf 16040468655) (lf 12839366271999003951132) (lf 3375425)) (node (lf 46730922074117) (lf 16845856923) (lf 1876069) (lf 3383707)) (node (lf 828750302635262088) (lf 13356277897) (lf 1666398938913718322) (lf 17046683678)) (node (lf 125905424130181) (lf 1008921229322190992) (lf 3260675) (lf 117661971955796)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 121510330785989) (lf 3293461)) (node (lf 918828892453707908) (lf 434227) (lf 53332690034719) (lf 3391829)) (node (lf 117110136316053) (lf 21475328048) (lf 9076870067985174806694) (lf 10200834072)) (node (lf 10478164980977407000588) (lf 1794243) (lf 141303956299961) (lf 1925283))) (node (node (lf 13221666949) (lf 1417379) (lf 1108007568553951382) (lf 3522845)) (node (lf 7674638256168252850316) (lf 99517816152213) (lf 140202833862871) (lf 3514795)) (node (lf 5838675991) (lf 11953940561512599404548) (lf 1925347) (lf 10469269532)) (node (lf 1288081172555055118) (lf 8707854109071898083468) (lf 17248919741) (lf 139649252048936))) (node (node (lf 10134610055) (lf 15906218149) (lf 16846119067) (lf 3375413)) (node (lf 7748434236364146507923) (lf 101716906541208) (lf 141302345490593) (lf 3408249)) (node (lf 153933305790484) (lf 14430101703) (lf 1144045712696983726) (lf 1335326)) (node (lf 1859747) (lf 1712209) (lf 9445881521099734106302) (lf 15033172035))) (node (node (lf 10268778631) (lf 16040452239) (lf 14832853205) (lf 3506497)) (node (lf 46732801187861) (lf 4094074925) (lf 129757741859012) (lf 3539327)) (node (lf 10404369013426501148690) (lf 114362498449544) (lf 2023603) (lf 12080930868)) (node (lf 8412526037914533249156) (lf 5704933395) (lf 3350935) (lf 14227955796))))) (node (node (node (node (node (lf 548883) (lf 125358687682646) (lf 548883) (lf 548883)) (lf 6912548903) (lf 14295916691) (lf 3383707)) (node (lf 10268778629) (lf 3288703017) (lf 123709890928797) (lf 3260741)) (node (lf 86321931657363) (lf 12685107381) (lf 7449927751) (lf 92368640737296)) (node (lf 119857237680274) (lf 647245) (lf 1859763) (lf 14227767331))) (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 101716168335525) (lf 990909030104334484) (lf 3408153)) (node (lf 26939175854089) (lf 12550840499) (lf 53332689936415) (lf 3424599)) (node (lf 6641530511650192507012) (lf 581699) (lf 843817) (lf 13087473688)) (node (lf 103914654638229) (lf 5436448781) (lf 17181909176) (lf 98967321215016))) (node (node (lf 1543577607) (lf 1925295) (lf 6376104027) (lf 3309861)) (node (lf 1812111379) (lf 828761849185206420) (lf 1144037465621479630) (lf 3539303)) (node (lf 5838659591) (lf 14295801989) (lf 15906480301) (lf 13087506460)) (node (lf 123705863905425) (lf 6375989319) (lf 140754267373756) (lf 123157382692916))) (node (node (lf 13356032135) (lf 3288719375) (lf 53332555767885) (lf 3359031)) (node (lf 29139004465171) (lf 4094124083) (lf 9445746397716005126304) (lf 3539321)) (node (lf 101715094462613) (lf 15503777927) (lf 892977) (lf 14227767326)) (node (lf 55528894341157) (lf 15101206735) (lf 17249018081) (lf 15436636262)))) (node (node (node (node (lf 1335429) (lf 136353804124246) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 8043744303020015894674) (lf 3211535)) (node (lf 11342585993) (lf 401449) (lf 14832804045) (lf 3342663)) (node (lf 117108525670547) (lf 12685058205) (lf 13208364209366475784230) (lf 116557896908816)) (node (lf 1286173) (lf 745539) (lf 16712130791) (lf 15033172003))) (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (lf 792726454291169416) (lf 1540282755446358038) (lf 3522841)) (node (lf 10035389090457605750796) (lf 1482805) (lf 69825364418639) (lf 3277149)) (node (lf 1677910035) (lf 1630403) (lf 8120999977) (lf 125354526933016)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 8255135803) (lf 117659019165736))) (node (node (lf 2617434119) (lf 3288703013) (lf 14967087323) (lf 3162411)) (node (lf 12013707411) (lf 20804157462) (lf 1585320401457348688) (lf 3482023)) (node (lf 83573018345606) (lf 125907840311429) (lf 8523735119) (lf 125354795368476)) (node (lf 303139) (lf 16040730831) (lf 69827243663455) (lf 15772057652))) (node (node (lf 22541666164743) (lf 11142328842871013425166) (lf 12839366271999406669852) (lf 3522871)) (node (lf 29139004497941) (lf 12685107355) (lf 106993846205060452603936802) (lf 3342715)) (node (lf 828750302635278484) (lf 127008023044231) (lf 1007699) (lf 15435874334)) (node (lf 125905692598437) (lf 14027432081) (lf 3195139) (lf 16644595832)))) (node (node (node (node (lf 1597575) (lf 15033262176) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 1531270608053633044) (lf 3391763)) (node (lf 95118293082253) (lf 97318457409704) (lf 1826911) (lf 3293515)) (node (lf 117108525703317) (lf 21475328048) (lf 1071983720075411622) (lf 136349106503696)) (node (lf 51129237020685) (lf 1794253) (lf 16577781975) (lf 15435874339))) (node (node (node (lf 11074117765) (lf 17047576702) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 135804653068439) (lf 3326235)) (node (lf 6493974569610265067656) (lf 1387137825643986964) (lf 123710025195735) (lf 3408225)) (node (lf 47830836387863) (lf 55531042086981) (lf 1007723) (lf 136349643374616)) (node (lf 52228882882575) (lf 13758931085) (lf 2056379) (lf 11275165736))) (node (node (lf 10134560903) (lf 15906250925) (lf 16846151899) (lf 3309867)) (node (lf 14161207443) (lf 136901614280873) (lf 193520556818512) (lf 3539315)) (node (lf 117657878806662) (lf 56630687948871) (lf 140203773452463) (lf 136349911810076)) (node (lf 1351843) (lf 16040845519) (lf 210015244632158) (lf 14228676692))) (node (node (lf 84122371432583) (lf 11745419407) (lf 123709890978005) (lf 3408193)) (node (lf 46732801155093) (lf 1548349) (lf 6778560549) (lf 3408255)) (node (lf 1269787) (lf 14027382921) (lf 2056439) (lf 11274616867)) (node (lf 125906229436549) (lf 1728595) (lf 3293443) (lf 123159530176596)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 121510330671253) (lf 3211543)) (node (lf 1171471) (lf 3959857203) (lf 53332690001999) (lf 3490133)) (node (lf 99516339626117) (lf 2621488) (lf 843877) (lf 10939990040)) (node (lf 10478164998020038606868) (lf 1053962173398220994) (lf 17181909238) (lf 16643981347))) (node (node (lf 13221798021) (lf 1532077) (lf 1108003719927611542) (lf 3359007)) (node (lf 7674638256168252850312) (lf 103916265447589) (lf 140202833862863) (lf 3539297)) (node (lf 2080563219) (lf 14295867589) (lf 2056427) (lf 10940022812)) (node (lf 1288081172555022350) (lf 1695823) (lf 17248788669) (lf 12080144436))) (node (node (lf 11208351879) (lf 15906349229) (lf 9224371956933029675162) (lf 3391797)) (node (lf 1220629) (lf 136351858458792) (lf 141302345474257) (lf 3424633)) (node (lf 1261021641035644936) (lf 15503843527) (lf 1076488969238724782) (lf 11274616862)) (node (lf 1351717) (lf 6510223439) (lf 9445881521099733975230) (lf 15033983072))) (node (node (lf 11342520455) (lf 1450033) (lf 121510733455517) (lf 3522881)) (node (lf 46732801122309) (lf 4094074909) (lf 129757741858980) (lf 83572547584016)) (node (lf 120407060603027) (lf 114362498449544) (lf 2056419) (lf 548899)) (node (lf 8412526040113556504708) (lf 6107619411) (lf 3416479) (lf 15772319828))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ae22d8c5370b61 0xb2a35cc6290dc2 0x10ba41dc11f03e2 0x15bc2ea483d87f2) (w 0x1f4043801c907f 0x1b1637886c49083 0x189430386a30865 0x211625184329087)) (q (w 0xa74423c0f70569 0x165426184389093 0x213637a86a29097 0x1894427c6f50ccd) (w 0xa740ae82cf10a3 0x2242ac0f710a7 0xb3242bc06f00e2 0x194c0f582390406))) (q (q (w 0x17c42f685f30c8a 0x145242cc0090bd6 0x57242dc57d0b0e 0x15342e9485d827a) (w 0x27405180ba90bf 0x16042ed40a3873e 0x3340c248618af6 0xbbc0c641a18342)) (q (w 0x21960d681b510c7 0xb3a433c84d0c49 0x19b4434c5d50ae2 0x1aa430086030df2) (w 0xa343dd486b8d4e 0x1de03b807b0e2e 0x72436c573085d 0x1084211803d021e)))) (q (q (q (w 0x21c62c0842290df 0xa7416748738b86 0x170a43bc14510eb 0x165421e48798b66) (w 0x21f637a86f290f7 0x10ba43fc1450861 0xfe40a284b310d6 0x10ec2bd84409103)) (q (w 0x110625d835d0877 0x494441c3470849 0x211609b8844910b 0x1692443c5e110f1) (w 0x1bc431c488985ae 0x1bcc37a86da8c73 0x474211488b8b36 0x223e16c85a6911b))) (q (q (w 0x169a448c88d1002 0x22562f3889385b6 0x225e3e887c70f4e 0x226635186f50d35) (w 0x18ee33086e10c75 0x171a44dc6f10ced 0x1bd435a489d8b66 0x135c450c6f3113f)) (q (w 0x181c36985749147 0xb5416c87ba8da7 0x229e2f285a6914b 0x163c454c5e10b3d) (w 0x198637086609157 0x1a2456c2d70b4d 0x213c32e48af86ca 0x22ce378869c9163))))) (q (q (q (q (w 0x227c35148b58d6e 0x22de1b18518913f 0x19f445cc6bd0d75 0x22f644d865e9177) (w 0x22e426a48bf862e 0xd8c21f48c18df6 0x23162b785d09187 0x1f42463c33f0841)) (q (w 0x232645287a705b6 0x932465c5b30b89 0x75c0f681f31046 0x233e1b2843a919b) (w 0x2272468c6f50ce9 0x213c33a48d38bc6 0x235e18f82cd11ab 0xc5c33c86610571))) (q (q (w 0x1d5c16d87408cc3 0x113422484d091b3 0x13462be82c4889b 0xb3230fc61f0291) (w 0xcfc21448db84d6 0x237e14e82b691bb 0x23862c685911021 0x238e3e8811d1001)) (q (w 0xc7a2fcc5f90c45 0x474401462391aa 0x180c37248e58fa6 0x1a5a35dc6bb0b36) (w 0x8e41c886570d66 0x23a615482c491cf 0x44400e48eb8222 0x23be1b2801c91db)))) (q (q (q (w 0x196611c85fd0cb1 0x1b72478c5910b49 0x166c479c65f0de2 0x100c21148f591be) (w 0x23e641f842c91ef 0x108a47dc30f0b8d 0x12441cf48fd8926 0x22ec18f48ff88fe)) (q (w 0xe0a481c4d71203 0x197a482c381075a 0x1fbc00e49078de2 0x1af433147ef8f42) (w 0xadc34fc69f1213 0x10a2485c29d082e 0x14ac397490d821e 0x244646886f2921f))) (q (q (w 0x244e2c685e10b41 0x23ba48ac2d70b41 0x13742e348ef865e 0x245e0e1876a89bb) (w 0x24660eb81d90461 0x1b7e33c86e10dbd 0x166c20b88b30db9 0x233a48ec3f91237)) (q (w 0x70c0b6491f896e 0x248e2d585d49243 0x105a492c5b508bd 0x195c11c49278ae6) (w 0x24a624684ea8caf 0x23ea495c2130465 0x5fc22f492d891a 0x20fc217492f881a)))))) (q (q (q (q (q (w 0x1d743b2801c9263 0x24ce46a831a8ecb 0x23b2437c8ff10dd 0xa3c33048ed824a) (w 0x23fe33b831a8cc3 0xad449ac65f0bfe 0xbfc49cc29d126f 0x1f1449ec0ef1277)) (q (w 0xcfc2478428927f 0x162a4a0c405073e 0x741cf82a908a2 0x10942118347067e) (w 0x24fc476c8ed1282 0x24fe2c7880d03b2 0x124419f81210851 0x1014203839f003a))) (q (q (w 0xebc214486f90de 0xe7c420833f070a 0xe7a420c405080e 0x1094211833f08fa) (w 0x72420c32f1082 0xcbc420811b0216 0x22f645e82b49083 0xc824a0c08d02d9)) (q (w 0xa3c46b4943851e 0xe124a3c29d128b 0x1f0a4a4c3dd00d6 0xb324a5c72905b2) (w 0xa44190494d9266 0x25460898174929f 0x254e2c585b90845 0x19c0ec835f1081)))) (q (q (q (w 0x22f645e83209083 0x23b24aac3450a01 0x1aa447c48ed83b2 0x19b430086030df2) (w 0x180625082cd0cd6 0x1be4353c6e10d4d 0x15cc2ea842d11f3 0x180625086010ae2)) (q (w 0x19aa4abc5b30bb5 0x1c6a335c6f90dc2 0x1b642f84959828a 0x2576186824c92b7) (w 0x25724afc461084d 0x256c3494307860e 0xaca4adc3910012 0x1b64349495d853a))) (q (q (w 0x258e250842c92c3 0x13f24b2c4a90e35 0xbdc18e49678a86 0x25ae2a184fe92d3) (w 0x25b615585b70b15 0x9324b7c29d0599 0x2924b8c3090622 0x17f42fd427784ee)) (q (w 0x17f615480dc8bf7 0x19b44b9c6bd0d51 0x25de35a84d292eb 0x74474c10d11d1) (w 0xd5430049799076 0x8042f0873912f7 0x25da4bec3630e56 0x162a4bfc6a30c0e))))) (q (q (q (q (w 0x3f420a49818b6a 0x163c2cf498388d2 0xada4bec97d130b 0x22ec18d498783be) (w 0xfe4216498989a6 0x181c333896e9317 0x263e1b187c4931b 0xb424c8c28f063d)) (q (w 0xa74219897592ea 0x128c3ba4993827a 0x18be302862e932b 0x1d0a4cbc3e509ad) (w 0x17c4004474381e2 0x1d824cdc5f31333 0x25fc4b1499d8952 0x26443d7497f8942))) (q (q (w 0x1cc0b0499f8c02 0x268e13f831e9343 0xc7a337c6050cdd 0x84412649a58cee) (w 0x26a607b88de934f 0x1402302c6050cc9 0x8e2332c1df066a 0x1a4c1c849ab8ca6)) (q (w 0xc2c182824c935b 0x1b3636786cc8617 0xc524d7c5e1104d 0x102c4b649b1847e) (w 0x26d6254875e9367 0x21524dbc0f7056d 0x3dc3a149b9826a 0x26ee06c82ac8e87)))) (q (q (q (w 0xb344dec5710ba9 0x270617b894c937f 0xb224e1c0950369 0x19e418f49c58536) (w 0x27262a284fe938f 0x58a4e5c13505a5 0x273607b896f10a2 0x224e7c8b30c4d)) (q (w 0x25e22f5c5ed0bd6 0x11a420a497985ae 0x180c33682d293a3 0x213432e46038d52) (w 0x2174433843093a7 0x275e1fc89d5827a 0x134a4ecc0f706aa 0x273c0ae49db88d2))) (q (q (w 0x74c4db49dd882a 0x10342c549df839e 0x278e2c7888893c3 0x5740b1812f10ad) (w 0x279619a841290af 0x26624f3c13902c1 0x194c4d485f3004a 0xa1430382390cba)) (q (w 0x4bc09c82f905fa 0x21544a688d70cce 0x194e14e82cd139a 0x19e4314c6e10c51) (w 0xc7c4ccc15d0dc3 0x1e2c4058652939b 0x194e10089d90fb2 0xd543e286010fa5))))))) (q (q (q (q (q (q (w 0x37c0ae49d98402 0x27ae4bd877493d3 0x27ac42281370c05 0x25f42f0820106aa) (w 0xc7c2b284d88c07 0x1a742ff86770d6e 0xb342b884150ba6 0x180c2f088110402)) (q (w 0x25f4078846906c6 0xb322ffc6f30cce 0x199c10085ff0ae6 0x17c442b80748bff) (w 0x1a4c2f685f30c12 0xf841f283910d22 0x11c01384a50936 0x58c20d84d309b2))) (q (q (w 0x189434d86b502ba 0x11a407885ff0c0e 0x202c3c587d912fa 0xd8c30185e11022) (w 0x199c4e587688bdb 0x25e44cf86750c0e 0x20442f6874b061e 0x178432989d90c06)) (q (w 0x8040ec8355065e 0x17b64be836300ce 0x1da22f8c5b30bb9 0x258a2f9c13d026a) (w 0x226c34e45ff87f2 0x163c2f6859e8c07 0xc8446886a28bdb 0xa74168460792c6)))) (q (q (q (w 0x18041b187f48ca7 0x1784401820106aa 0xe7a2f6c5ed130a 0x11f4333c2ad0496) (w 0x254c21183b301aa 0x199c2c54693884a 0x10842dc848f08fa 0x1a4c065801d007a)) (q (w 0xcbc1b48403087a 0x144403381d90b1e 0x199e49f874a8b73 0x135a349c6011019) (w 0x25ec333469d8aca 0xd8c1af869310de 0x8040ec8355065e 0x25f42f6851100ce))) (q (q (w 0x264c1b188108ccf 0x2042349c20106aa 0x1a4c24b85b9132a 0x199c2f087d30bda) (w 0x23b22dcc97d130a 0x19c2c7832f06be 0x17b42dc85118a22 0x199c12382168ccf)) (q (w 0x199e03381d90436 0x199c44487b90a21 0x14462c785ed0b72 0x10c22dcc3510a01) (w 0x1b840b045ed8ae6 0x3cc0b146678642 0x1a8e24b843c8d27 0xad2318c6e90c61))))) (q (q (q (q (w 0x1b860ae862d1212 0x1bce219889f09ad 0x1ef242bc3510851 0x1362437c7af0942) (w 0x18044c7489b9176 0x80416c85e10fa6 0x163c2d2851106aa 0x188a468c58f0b3e)) (q (w 0x18043d748ed851e 0x1aa44ca898a9213 0xd544b7866d0d7a 0x251a354c8031022) (w 0xd5448488d10402 0x85c12388410d52 0xb6c2f0806703b2 0xd8c2c7859f0b4a))) (q (q (w 0x1446100851111a2 0xaca354c2db0b49 0x19a44b74841926a 0x5d2484c6f111a3) (w 0x251e16d893f8122 0x1d9a4a9c58f0b49 0xb642d24979828a 0x25f6296882692f7)) (q (w 0xb4a4c5c8b10569 0x5724c7c31f11aa 0x197a428c2d310a2 0x179c40e465f9212) (w 0x1ef2484c9850a22 0x179c4c249938a5a 0x275a4cfc81d132b 0x266419049d981e2)))) (q (q (q (w 0x27ae29688129333 0x24264c285e11211 0x17142c182550585 0x13c428c425584ae) (w 0x12ec21c42578b1e 0x102425b843893db 0x27c6205843e93df 0x226641e88990829)) (q (w 0x13aa4f9c3d50ac1 0x13924fac48907da 0x25424fbc4b708f6 0x4541654951810e) (w 0x27ee42686da93f3 0x27f601880330595 0x14624ffc54d0ff5 0x4742124a0180b6))) (q (q (w 0x28162c382c29407 0xb1a503c5930a31 0x100c5014a098b0e 0x17ee2fd80089417) (w 0x10ea506c4b70875 0x165c28c4a0f897a 0x24442eb4a1189e2 0xc762a6831d1427)) (q (w 0x21ea50ac3670705 0xa3c18e487b897a 0x19fe340867e863b 0x54250bc8f9085d) (w 0x108a0a8c1550026 0xf2c1c24155890a 0x286e293882c9433 0x226250ec4f10a25)))))) (q (q (q (q (q (w 0x1a04321489987f2 0x166c36f831e8c87 0xe444b08684943f 0x19fc18f4685867a) (w 0x2886154815692c3 0xab202fc05f04ed 0x14ec2ad427783b6 0xdc61978370855b)) (q (w 0x15722adc53b0abd 0xccc279455d8a76 0x103e198840e89e7 0x85a1a9c32d06a5) (w 0x76410c421783b2 0x157e29d85608433 0x7ea2a4c5390a91 0x75c0fc41fb83ae))) (q (q (w 0x7f60eb81fc83f3 0x167a0ffc1d703fd 0xbcc4dd45618b22 0x27ce29d89f29377) (w 0xcf2106c1d10419 0xc9c1ad433d864a 0x13be29a84ee86b7 0x24aa0f5c1cf03d5)) (q (w 0x514169492b80fe 0x95618682549447 0x2162051c0170145 0x17dc004430d839e) (w 0x17be2f780088bef 0x322004c5f50011 0x193c11c40c98c2e 0x185e32882388beb)))) (q (q (q (w 0x9ba11cc6550471 0x1a441c8426f8cb6 0x194634a83908c9f 0xe4232ac6970721) (w 0x1b0c27743918d32 0x13be36084ee8cb7 0x15d2348c6d50ae9 0x1bb42d845758dae)) (q (w 0x16c637785b08d2b 0x32231fc6f50c7d 0x1bc434840c98de2 0x184e36786128d23) (w 0x18b2137c6cf04dd 0x1af4320462d8d7a 0x18f6340863c8c83 0x17d230ac6810c29))) (q (q (w 0x1ba432745f58dd2 0x17be37585ee8c9f 0x192a30bc6eb0c2d 0x1b64346464b8db2) (w 0x1a1e36486868d03 0x8e2004c6c90011 0x1b2432842398d92 0x182e359860a8ca3)) (q (w 0x1842306c6b30c19 0x1acc30e46118d66 0x18d635986348c3b 0x17da346c6b30d61) (w 0x1acc32a45f78d66 0x18de33986368cab 0x721ccc3990039 0xcb400e43318662))))) (q (q (q (q (w 0x19ce3c0801c865b 0x72191c3230039 0xccc00e432f865e 0xe561ca801c8667) (w 0x721cec39d0039 0x1f8c00e46978f56 0x1ac63eb801c8d33 0x72359c7f30039)) (q (w 0x1f9c00e46bd8fb6 0x1b0e393801c8d83 0x72364c7df0039 0x1c3400e46cf8f82) (w 0x763a3801c8dab 0xe7a00dc01b073d 0x441cf46d78f0a 0x5e00b839e8023))) (q (q (w 0x13ca1cfc79d0dad 0x76c4dd44f383ba 0x7360e686728daf 0xcca191c7830645) (w 0x75432d433383ba 0x13be0ea84ee8cb7 0x1a62339c7790d2d 0x1e2435846978f2a)) (q (w 0x1ac63d286b28d33 0x1b02359c78d0d79 0x1c7c36146bd8f32 0x1b0e3c886c88d83) (w 0x1b52364c77d0d9d 0x1cfc00e46cf8e0a 0x28e00580a2803b 0x1b5643b88d5062d)))) (q (q (q (w 0x10a420383470661 0xe1236cc4850846 0x6c3f746e9868a 0x1bae4198011002e) (w 0xb3a376c145059d 0x1bc637e86ef8cde 0x1bd62a4825f0b8d 0x10a4382c3b50b02)) (q (w 0x1c3624288730846 0xb1a393c8f30569 0x1f2a39fc1f30552 0x14ac3e447478a9a) (w 0x1e1629588268f03 0x170a3cec52b0ff1 0x101c19646f58dea 0x10841da86f48f57))) (q (q (w 0x1f0624288790b66 0x21da36ac2ff0da9 0x20f23ebc29d1316 0x1b7c2cd47db90d6) (w 0x1f7e17f831a8dbf 0xb0a3f1c5ad0ba9 0xfec4ad47e78076 0x273c20d47f387fa)) (q (w 0xad2479c16310b3 0x256e48388b3124e 0x266a4c5c5b30bbd 0x126c49149bb825e) (w 0xf7c1f083909247 0x289e2c0843e944b 0x134a076c0ed02c5 0x16a42e34a29893a)))))))) (q (q (q (q (q (q (q (w 0x28ae26785d508c2 0x126c49188a109a5 0xa941674a2d88c6 0x2092518c12f145f) (w 0x134a519c5310a5a 0x262a51ac4630936 0x118c5144a378b2a 0x394096815c9453)) (q (w 0x28ee1dc85489473 0x22cc43e883f0829 0x28f626986b70d6a 0xb3a51fc4c10dd5) (w 0x213c20a8a418ae6 0x57431386251166 0x12a43b94a43826a 0xc0c11c8670948b))) (q (q (w 0x186e004861a8607 0xc8a338c4a90bad 0xdf2523c111024a 0x48c2114a4986c2) (w 0x29361dc85c69497 0x231a527c35d1095 0x12a44814a51891e 0x294e2b882cc9207)) (q (w 0x20dc00880170d61 0x295e1f084d894ab 0x2966037813302c1 0x257a4ddc1391375) (w 0xd8c3a8495f81be 0x297609a82ce94b7 0x21a252fc6430375 0x1ad4337886990fa)))) (q (q (q (w 0xa8c3484a618d7e 0x299613485d294c7 0x299e19483250825 0x2992134c2690bad) (w 0x10e2529c26514a6 0xc1a532c59706c6 0x29a60ec853b04f2 0x412535c26505a5)) (q (w 0x3d40b141058c36 0xcdc3f9461b80e2 0x29b653384150836 0x6fa537c62f0dcd) (w 0x3842394a718142 0x19444cd86af01ca 0x160c2e340e1935a 0x14cc2e845838592))) (q (q (w 0xd8c2894a738a6e 0x29de17b831a94eb 0xcb2525c4031495 0x1bc4f34a79807e) (w 0x6c00b869693cf 0x100c4614a7b8022 0x29fe316815c94fb 0x10ea53cc1d714f1)) (q (w 0x174a540c12b092e 0x6c1974a838b5a 0xa041438656950b 0x4400b86b2850f) (w 0x1752543c80d0036 0xc6a544c67510fa 0x1bf42ea4a8b8cfe 0x2a3e1fd8412951b))))) (q (q (q (q (w 0x2a4631486790635 0x175a1d3c3a70339 0x284c18f4a9390fa 0x125424086ea952b) (w 0x21a64278868952f 0x2a6e18f8a998cea 0x279a54ec40314c9 0xd8c1c14a9f8c5e)) (q (w 0x2a8e1e184d29543 0x296451c861b1335 0x129424d865494b3 0x129424d89ac954b) (w 0x11a40788a3c8937 0x20dc00d8a54954f 0x2a4e54986b494ab 0x175a4dfc87d137d))) (q (q (w 0x152c2eb4aa98dfa 0x19b4316815a9557 0x232e2f088ca955b 0x1362557c0f11485) (w 0xb0a1f1c46707c6 0x2aba558c1db03ae 0x1ae426b4aaf88d2 0x146255ac1631567)) (q (w 0x2a1255bc4430b0a 0x1db2542c35d06ca 0x14b44d74ab98a5a 0xa3c54d4abb8b9a) (w 0x4d455fc4a9157b 0x28cc55c8abb12fa 0x19d442782ce9573 0x2a742ec851a9577)))) (q (q (q (w 0x14b440f4ac186c6 0x2b16088832e9587 0xe12563c4031109 0x10ea1a1c3ef0686) (w 0x1e41c14ac986c6 0x2b361f483829597 0x2b3e48283530701 0x14642898279042d)) (q (w 0x271e31489c695a3 0xfd21a1c0830685 0xe0a569c383120a 0x13ca569cad3079a) (w 0xd41bd44f38a7a 0xd4c1bd4ad58706 0x2b66088842495af 0x134c45ac8b50829))) (q (q (w 0x1f9e3f382c495b7 0x255c56ec27b0ab5 0x29344654a37946e 0x2b7e02b837c949b) (w 0x28cc2c88ab90b3d 0x2b8620583309573 0x174626988a10ba1 0x2a52450c35306f9)) (q (w 0x14b44034ae38952 0xf3c2af4ae59572 0x2ba6141831e95cf 0x134a575c49d0ebd) (w 0x299c3ea4aed8d76 0x2a8e55184d895df 0xb320dfc135037d 0x9fc1194af18412)))))) (q (q (q (q (q (w 0x129c26b4af38402 0x2bde260843895eb 0x299c45986dd0b35 0xcec07a841a94cf) (w 0x2426484851495f3 0x2bee2c685cd0a26 0xb120fdc34503f5 0xf9c2744afd822a)) (q (w 0x2bfe34886f689d3 0x5d22d1c5e70b45 0x1372580c0870232 0x121421444db89b6) (w 0x2c0e37d85d689bb 0x10ba500c0591401 0x1eca582c4d3113e 0x1f41984b078a56))) (q (q (w 0x2c2e2518b049613 0x12a4586c54d0bad 0x2c460a2883c961f 0x2c4e0b7805702e9) (w 0x14020fdc34703f5 0xf741bf4b159412 0x17ac341833c962f 0x144c28885148d07)) (q (w 0x2c0e4b98b029633 0x128c26b4b1b8a9a 0x2c7e27884fc963b 0x10a2590c403087d) (w 0x44433941fb83f6 0x13c458c4b23824a 0x100c2104b258b1e 0x2ca62c6898a964f)))) (q (q (q (w 0x6ea595c3450841 0x2b7c2204b2d8326 0x107c241801707ce 0x105256fc36508ee) (w 0xb32225c4470896 0x10c2597c1d103a6 0x18d40bd4b31827a 0x29c14481b90cae)) (q (w 0x7140b0870b063e 0x166a053c7450efe 0xc9c598828993f6 0x14ac3f04b338652) (w 0xca407b891a966b 0x213c36d4b37864a 0xb3c59dc59b1673 0x162a59fc29d167b))) (q (q (w 0x149c3d44b4189e2 0x53c5a2c2db1687 0x2d2614e82b4968f 0x1f9421e80d3168d) (w 0x116c2c8843906c6 0xf42114b4788b2 0x21640ae4b4b8842 0x104a42cc0f108d2)) (q (w 0x2d1c4784b4d9166 0xbdc42487be968f 0xb141548a78969f 0x1bb43b14b518596) (w 0x3bc0ae4b53853a 0x2d5e4b086aa96ab 0xca419382911662 0x12cc435843496b3))))) (q (q (q (q (w 0x1d8c2f287f116b7 0x2d6438583f309c2 0x114c22c8329064e 0x11a420d4b59827a) (w 0x3341914b5d81e2 0x116c5a5842316bf 0x12844354b6188a6 0x4f42f087f116c7)) (q (w 0x2d9619383291662 0x2d942e388fb169d 0x2d843ea8b5d0e8a 0x1aac35286051166) (w 0xc9c5ac87dd1662 0x114c22e83250652 0x2d4c3df4b4f8fb2 0x1aac33785a105b2))) (q (q (w 0x10c40a287628b43 0xca419385a116a7 0xca41938b528b43 0x2d3c2d0872496a7) (w 0x6ea2d0cb470fb2 0x1aac3218763028a 0x17843f889630942 0xc9c2d085e70fba)) (q (w 0x2d1c3ec81770652 0xca41938b308b43 0x2d6625089da969f 0x10d452fca5f0d55) (w 0x1d8c0a284b316c3 0x1fc40bb8329064e 0x2d1c3ec85a10b1a 0x2d1e34f82b48b43)))) (q (q (q (w 0x2c2a5afc11b16bd 0x1b6c2cd4b0b828a 0x49a5b4c6d316cf 0x108c21080cd007a) (w 0x1f625b5c45308b6 0xd1c2144b6d9666 0x4d43b14b6f8242 0x2974151830296e3)) (q (w 0x6d40e08725166e 0xa4417b870b012a 0xc7c18d8251050a 0x1d140bf87630646) (w 0x2bbc20b846901be 0x1b7433f866f1166 0xca43ea859b0dce 0x114c19287e90efe))) (q (q (w 0xc8c0908b6a96e7 0x108c0668a4716be 0x2dae229845b16e6 0xa7415a82ff0e89) (w 0x291c19187bf0242 0x1a525b9c0df019a 0x2dcc2114b758472 0x2dce2cd86e70c0a)) (q (w 0xb2409a81190e49 0x7d405087bf0372 0x1d8c191860f05fe 0x6040c186170e8a) (w 0x1dfc1c682e505e6 0x60e0bb80050fd2 0x33406c81f30591 0x63c17f81850f7e))))))) (q (q (q (q (q (q (w 0xfcc27181c50e8a 0xa443d481830e16 0xc6c128828f050a 0x14ac3f08a77143e) (w 0x166c373867f0c86 0x2dac3ee845308b2 0x21fa0c1c5a10fda 0x2d4a2d0c329064e)) (q (w 0x21fe2cd86db109a 0xa242184b6b8fb2 0x15541af851296ef 0x2dee2788b798b26) (w 0xcc429588570fc1 0x215e3c18b73080e 0x187404981030339 0x1dfc143828d0c1a))) (q (q (w 0xe2400380030fd2 0xa9c154818a8127 0x24c3d482d5058a 0x1d1417f82fb0f7e) (w 0x94442b84610926 0x18f418d831f05ee 0x5640bb86e70cfe 0xb2a049cb5f0822)) (q (w 0x67616a810383e6 0x1684251814514bd 0xbec3a242878ec6 0x2ec05f86170346) (w 0x1c2c050808b0c1e 0x22e426b83dd0156 0x1dfc1c6859b0dca 0x94413f80050fd2)))) (q (q (q (w 0x6f4133809f0636 0x19fc18f81770c86 0xa8c11182cc8157 0xa34050860f0c2e) (w 0x94413380ab0f52 0x190c18d831f037a 0x1dfc1c6867f0cde 0x2860bb80050fd2)) (q (w 0x284055c6e70b35 0x1ea40ce87e08347 0x2dd2111c28f0a56 0x25bc17c869104ca) (w 0x37c11187bf053a 0x94404987d5082e 0x19bc459831b05ee 0x287c37386dd0cfe))) (q (q (w 0x1d8c0d184a90b36 0xc943f4877f0652 0x24e3ee838f0656 0xcac19482eb14c5) (w 0x24e0c180928347 0x4404dc09b10c9 0x88e3f58323030e 0x246a133c1c3030d)) (q (w 0xf9c271438981be 0x44c111438d8976 0x88e1c68323030e 0x13c4306c59714e9) (w 0x152c3f087e50c1f 0xa3454a852f0a52 0x138c3d4870b092e 0xfb43f88091011a))))) (q (q (q (q (w 0x34c00d887b02da 0xe3411180cd01b6 0x14943f242238fd6 0x136c21e861d8b2e) (w 0x36c06982ef05ea 0x88c0e182670312 0xca41938b5a8447 0xc9c5b04267828a)) (q (w 0x66418d463d8652 0x88c5a987d890af 0x88e14481830126 0xc8a144ca670fa9) (w 0x1b72432c01b0022 0x299a43dc59b169a 0x298e3ea8a5f88c2 0x1092533c34906f9))) (q (q (w 0x12143ea4a75868a 0x24e049822314be 0x10fa111c0fd0569 0x9740fc4a5f8b2e) (w 0x2d6e0488170969b 0xe02461c5971185 0x124c2e44b5f86c6 0x2b5e56a8ad696eb)) (q (w 0x19bc5beca5d0ec5 0x16cc4964b7f8dce 0xb8c0f98b349703 0xc3c5c1c2c50592) (w 0x2e1606c80cd0b32 0x2e0a377c6ef0d55 0x3342cc818905de 0x13c44aa4b8381b2)))) (q (q (q (w 0x60c5c28b82970f 0x2dfc2cd4b838126 0x1c945c187bf053a 0x100c5b64b7f8126) (w 0xc8c2428b4b16db 0xb240f882e29707 0xa9c0c64b85858a 0x3c43a2830f170a)) (q (w 0x1b74459841701be 0xca459b859b0f7e 0x1c943ea8599064a 0x24c39281831706) (w 0x14025c1cb7f0646 0x7dc1a482c90b0e 0x105c06f852b0fc2 0x2d743a2830f0652))) (q (q (w 0xc942cd86dd1166 0x2e263928b370f7e 0x68c5c5c2510605 0x2e3e18d8a53171b) (w 0xad25c2ca471709 0x3bc3934b918c0a 0x1efc14e859b05fe 0x62c17982ef170a)) (q (w 0x1c942cc8183031e 0x2e0c3ee8b890faa 0x62e0498b7f0646 0x1d142498b6d16e5) (w 0x1f745c487d50316 0x1c945bf83231706 0x218c2e340938126 0x16cc0c384930317)))))) (q (q (q (q (q (w 0x2d8c4b147278bc2 0x2db61948327027a 0x100c5a58493030d 0x1fc41918b6d0fb2) (w 0x16040c547278e4e 0xc8c2f384851696 0x23dc14387d88317 0x1c940c3811b0926)) (q (w 0x5dc0c587dd0e4e 0x7dc572418b8646 0x1c9416487a916da 0x1f9c16c811f05ae) (w 0x2b403a4287861e 0x3dc4d488f3043e 0x195c310860b0292 0xbf452984a90472))) (q (q (w 0xb3c2d684d309b2 0x1adc18d831f12de 0x19bc302887d0da6 0x1a8434d88b30cfe) (w 0xca4193897f0826 0x1400187e90efe 0xa741958325000e 0xe0c382870f7e)) (q (w 0x1784002c58d0b3d 0x182e16c87e6850f 0xc393c2870fe1 0x150436284f88007) (w 0x2d945a785cb0d4a 0x1ea439287e115ca 0xb5c16c81df03ee 0xc3c3f3811f0592)))) (q (q (q (w 0x1ea23f3c32b064a 0x80410f827f045e 0x58c035896f063e 0x77c33f866f0c5e) (w 0x3dc20b890b0d42 0x5b210fc3250652 0xbe08981b5005e 0x1d8c1f282911205)) (q (w 0xc8c01781c10e16 0x17843f8821f0e4a 0x6ea017c0930fda 0x1d8c33684a90c82) (w 0x5dc017812b059e 0x1fb42f087f1053a 0x16dc0c6402f8126 0x60c01788f38b8e))) (q (q (w 0x11843f387bf10c6 0x1f5419181870006 0x60c04987ed0316 0x179c24688f28007) (w 0xc3ee818710c6 0xe04987ed0306 0x632017c5e71259 0xe0c1800305e6)) (q (w 0x62e21e83d3087d 0x134a179c5910879 0x6a3f3c13514c2 0x34c06d87eb0316) (w 0x178426348638b22 0xe4c2e388f38bce 0x34c06d8591087a 0xee446584c696cb))))) (q (q (q (q (w 0x36c21e8b650912 0x218c1c9859101a6 0x218e4bf87f08773 0x1c9a5b2c2d90589) (w 0x1184194832712fe 0xad431d819e8e4f 0x1efc14e82ff01fa 0x1f544ec872516ca)) (q (w 0x1f7424684850e8a 0x5dc19384610e4e 0x1d8a06cc0cd01b2 0x67e2f087f104ce) (w 0xee43ec80d90b8e 0xee62f3859e81b3 0x10f421f83d3098d 0x1fc43b182670fb2))) (q (q (w 0x99e06980db0772 0x99a31dc29d14b9 0x36606c85770b66 0x1682133c5e11651) (w 0xa74376866d12e6 0x1d8c0c4830f0f7e 0x23cc2cf418985de 0x164421e843f07a6)) (q (w 0x6243ec80d301b6 0x22cc5ae40d981b2 0x36400141898cee 0xe04987ed0306) (w 0x24e21183b30849 0xc7a06ccabb0635 0x81c4b74183851a 0x1c9e1b189048b43)))) (q (q (q (w 0xb6c3f0852d0f51 0x16342f2859e91e7 0x18f6259863c8bcb 0x1f624b0c28f12c1) (w 0x10f2594c59f0b22 0x6325b9c43900ca 0xed42a44b7f88b2 0xdae1b5843a9707)) (q (w 0x169416d821f0e49 0x100c5b9421f8b22 0xb5c5a14b858b22 0x233a5c9c7bf1713) (w 0x19043364b95829a 0x4d452e81bb172f 0xd1403f83809733 0x87c3f087d506ca))) (q (q (w 0x16442d282dd0a3e 0x16925cdc1590f7e 0x2e265cd85911712 0x2e243928b450b49) (w 0x157a5a2c5910006 0x1464289821507ae 0x24141e680169713 0x14b43d4807f0706)) (q (w 0x11645c484f10fc2 0x2e261b785910fd6 0x2e6e2c8858516e5 0x2e6c5c485d90b3d) (w 0xdbc2c885190a36 0x10ec2ec8ae69713 0x13c41c185130b3e 0x84c3d4852d0fc2))))))))) (q (q (q (q (q (q (q (q (w 0x2e24031821500b2 0x5a5c4c36f0b22 0x10fc21d83cd0812 0x18c2c88383120a) (w 0x2e243f24b9b80b2 0x10fa5a2c003168a 0x5145b04b8980c6 0xca419384970ec6)) (q (w 0x2c944794b6182ee 0x175c09e854b0e4a 0x16944b986fb10d6 0xc9c4b184a10b1e) (w 0x14b43f048f38652 0x2e7e5738382973b 0x1fc447985e70fb9 0x2d143ec88ab0b3e))) (q (q (w 0x3dc20b48f38b1e 0x167a5d0c3250652 0x2e960aa8ba38af6 0x16342ed8add0bbd) (w 0x2b7431e87f095bb 0xfb41f3801708ba 0x5dc3f58b6109c2 0x1f643b181450fba)) (q (w 0x114c246818688bb 0x179c3ee801308ba 0x23cc5a280030fba 0x18f61a284fc88bb) (w 0x1ea456ec2070c01 0x1fc45b6872505b6 0xc9c2d3859f0b1a 0x23cc3f28b450fb2)))) (q (q (q (w 0x12845864b6188ba 0x17843f8896311f2 0x11745b08329064e 0x2d143ec88f30fca) (w 0xa7417f82b488bb 0x21fe43f87ec91e7 0x12a43b148f988ba 0x134c00b8a4f0fe2)) (q (w 0x24c211846108a6 0x2e2a5a2c4030fd6 0xa8c18f831b04d6 0x1dfc4e58a5d0372) (w 0x190c337867f0fd2 0xc6c5358b8c8373 0x19fc3f4877f063e 0x6e43b1426b8cde))) (q (q (w 0x2d143ea88591742 0x1b7437288b31172 0xc0bb83250b36 0x57406f88f90fb2) (w 0x1c9422e87ed0c5e 0x2ae22e87ed0156 0x2cf20dcc40314a1 0x2dc40554b3d8ae2)) (q (w 0x45c47e40ab8e4a 0x2da25b0c403168b 0x2da61958329053a 0x10ec24b80a10ec5) (w 0x5342cd86e706ca 0xc47c87d90156 0x2552050c45d0fda 0xd9c1c040ab8af2))))) (q (q (q (q (w 0x13c41098a0696db 0x11640c34a0786ce 0x2e2e2a18b3496e3 0x2dca0c3c013030d) (w 0x4c5b8861d8c3a 0xc7a0c3c18708b6 0x21f43f4877f171e 0x1b7436d867f0cde)) (q (w 0x2e3659b859b0dce 0x2e343ea84030c39 0x1f643ee85e30fe2 0x16045b9461d831e) (w 0x6942e34b8d8aee 0x2e3430e848d09ca 0x23e43ec81870e4a 0x11743f680a10fba))) (q (q (w 0x1bec2ea41878006 0x6ec5cc86410ae2 0x12f43b187f1026a 0x5dc3928187092e) (w 0x23e43ec80a10fba 0x6ec5cb82ce830f 0xbd45c585c88c3b 0x63400b848d05de)) (q (w 0x1fac22c84bb16e2 0x61c0a688cf0026 0x1fb400188f90fb2 0xe05087dd08ba) (w 0x2842050c29d0d21 0x1ea20c3c36f0426 0xbd616a818d8a62 0xdf222ec3ed09c5)))) (q (q (q (w 0x166a320c3ed0682 0xd1421448cf8dca 0x29a5b8c11d11f3 0x4d418d8ae90346) (w 0x1d140e287630e16 0x190c459841701e2 0x1b9c36e867f0c5e 0xc9400387e90652)) (q (w 0x102c06e4007871e 0x29e0a581090552 0x376220891f002d 0x21920d1c4070845) (w 0x1b7c1904865802e 0x21963f588648dbf 0x3721b5c14d06d5 0x1f40a683650c82))) (q (q (w 0x19063f58b6b01bb 0x117a48fc3e70709 0x7dc280857f08f2 0x29c20484b70646) (w 0x190448f88650006 0x2dae0f9818c814f 0x29c1b884f10a02 0x29e320891f0702)) (q (w 0x29e05383ed0709 0xaa45b582f5058d 0x29c1a483230212 0x101c53a40a78c82) (w 0x29c048818c85eb 0xc6c17b81ae814f 0x22cc20b80f10e8a 0x1b9c36e80070cfe)))))) (q (q (q (q (q (w 0xc19283290b36 0x1402003c41114c6 0x1c392464189e2 0xc941948389014e) (w 0x100c56f8420800f 0x247c4ea87d8923f 0x1fac19380df148e 0x1f541a284dd0652)) (q (w 0x1e0538725000e 0x2cd2053c4b71249 0xca41c44007800e 0x105a1c4c7d5064a) (w 0x253c385491f968e 0x12dc25d8864948f 0x138c24b842d0fb2 0xca41938a4707e6))) (q (q (w 0x298c04c8a4694c7 0x70c0d681af05ee 0x105c23080fd0e8a 0x19fc459884d15de) (w 0x1b9c36e86db0e4a 0xc94194859b166e 0xe243ea87bf0006 0x3f448d4389800e)) (q (w 0x298a48dc3250652 0x6bc0d682f7076e 0x121c00181170852 0x1b6c42686e70cfe) (w 0x1c921c4c3890b36 0x19bc14e838916fa 0x1c3df859b0dce 0x1c2c1488a1e8713)))) (q (q (q (w 0x1d121c4c389038a 0x1b9c33f83890fbe 0x1e00387bf0b36 0xec421085810b85) (w 0xbfc49b4389875a 0x291e2f38560876f 0x1efc531c13d10e9 0x1ea416d82d70e4a)) (q (w 0x1f942a6850f040e 0x16442c787f10fb2 0x143e19583270b1a 0x2b7e00389850fd9) (w 0x1c92577c51f0fc1 0x25cc3d482db169e 0x169c287866d0a4e 0x1f942cf85910fb2))) (q (q (w 0x143e00387ed15be 0xb6c392813d059d 0x143c363866f1686 0x16443ec85a7053a) (w 0x1f9400387ed0b3e 0x1fb42d38b9315be 0x179c56f87e5000e 0xc8a003c0070fda)) (q (w 0x2c0c5a743238216 0x153400387dd0942 0x163c3f2858d0fe2 0x224c392450f8b3e) (w 0x149c3f2450f8a1e 0x143c3d4859f0b1e 0x1b342b6450f9652 0x67e0cf850e8d8f))))) (q (q (q (q (w 0x13c412b8b9b15a1 0x1fac16b87a91572 0xd8c2c880070fba 0x19bc5544ab98fb2) (w 0xb3c26b85651553 0x125c0958a611536 0x1f542018a9d1186 0x1efc16e829d043e)) (q (w 0x1c3ee81591572 0x169428785e10fe2 0x2ae60cf87d90b22 0x146256fc40b1185) (w 0xd8c2c88ad11736 0x2c0c2788b9c9607 0x2ae439286a90f52 0x67c3ec85910fd6))) (q (q (w 0x29842b584d69573 0x10fc24b812b152a 0x1c3ee854d0872 0x1efc10f87d50806) (w 0x1ea42c885a505ae 0x1fc455c87e50a4e 0x67c3ec850f0bc2 0x10841a28aee8a1f)) (q (w 0x143c1ae886508fa 0x87c3ea81b90806 0x1ea42d282d70f7e 0x164455c87e50a4e) (w 0x175a0cfc19f0fb2 0x8ac1c0421f9146 0x228e2788b028a1f 0x30255cc11711ed)))) (q (q (q (w 0x252426c4aef8132 0x108406f846102c6 0x1d8c09a826a9293 0xc943ea8b3716ba) (w 0x166c36e88b30dce 0x67c3f680070fba 0x100c4a4842484d7 0x18bc45c826b068a)) (q (w 0x166c3ec86e70dca 0x1fb400387dd1666 0x67c3f68b35033e 0x67c29587ec84d7) (w 0xe6403e83808ec7 0xd1453a811b0216 0x1e0c1ae87630fc2 0x1e0e201826b0e4a))) (q (q (w 0x140a4a4c34506f5 0x1e0c4324b2983be 0x29d23c1c48f08fa 0xd840198b338646) (w 0x140c1bd83850b0a 0xe0a59ac34509fa 0x1f41914b3786be 0x16141c08a750066)) (q (w 0x2cd427e85030796 0x21845994323868a 0xf341e7807d010e 0x2cce1a2837b0702) (w 0x24404381f912a9 0x176c1c28a030af2 0xf4c1ea83cb10c2 0x15141a285b31666))))))) (q (q (q (q (q (q (w 0xc8c2dd88630646 0xca419387630fc2 0x21943c187d908c2 0x1c3ee848f08fa) (w 0xdf2191c26b0e4a 0x10ec03e85db879a 0x67c43f4783829a 0x219625184d290c7)) (q (w 0x1184191887b0fa9 0x67c3f683250652 0x104423482888647 0x67c3f680070fba) (w 0x21ee08e88f68513 0x2c9a3b1c7630fc1 0x19fc53b47e1868a 0x1fb443fc59b0dce))) (q (q (w 0x2ba411c4a03833e 0xbf438585cd0d2a 0xc6c0e085e905f2 0x1dfc50181af0b8e) (w 0x16a4001838f0fd2 0x19fc48d874516d2 0x22cc20b80df0dce 0x1f54192859b0dba)) (q (w 0x1c13587250fc2 0x1f643b1819f0fda 0xe194832310c6 0xc3c08a819d0319) (w 0xc3df82890e8a 0x9ac39287e10faa 0x1f643b1819f0fda 0x10f2001c32310c6)))) (q (q (q (w 0x2d3427e40078812 0x6762c2818d8a02 0xbd20cfc0df130d 0x1f40b942398216) (w 0xa3c2a68a9484d7 0x13c40fa85008513 0xe3e04883848647 0x21e234ac4850841)) (q (w 0xf40b8470b8bc6 0xe5c2634725806a 0x7cc08482c68ec7 0x1fa604881728eff) (w 0xd4a12dc25b03f1 0x218e1bd8ad5076a 0x1a6243cc86d05a1 0x1ffc00b80110036))) (q (q (w 0x10f41b78ae09237 0x157a4c3c5970876 0xa9c1614a0384ea 0xfe45bb4ae183e6) (w 0x2cd62c985129667 0x7e253ec59714f9 0x13f412c8b43807e 0x3fc2fd425989fe)) (q (w 0x6c3604b4781d6 0x2d3639a8011002e 0x17f620381110bf9 0x29e23c8409014d) (w 0x2d3e1f383ed002d 0x213c09e886d059d 0xbb41264b69909a 0x97e2e385c304be))))) (q (q (q (q (w 0x2bda5b5c66f0d41 0x231a57bc5950812 0x14c21848c78906 0x1b6c337884d05a2) (w 0xd6a5bbc1470dce 0x128449843c18782 0x213c4e5875a96fb 0x2e3e376875a9717)) (q (w 0x2e4e33689731079 0x1dda5cdc877028a 0x74c0e882db128a 0xa444808996928b) (w 0x74433782cc9203 0x2343814b9d83a6 0x5c45ce86bf132e 0x1dda5cec4a1128a))) (q (q (w 0xa4414787030116 0x2e7606f8b9c9743 0x1e2a4a2c94511e1 0x1e8a4a2c945173a) (w 0x1e3a4a2c9450bc2 0x288a4a2c9450bce 0x12a454d4b9d8c46 0x179c3d1878f174f)) (q (w 0x2e84095875b0bc2 0x1e8c55f878e9743 0xb6c3bb85e10bce 0x7041488702957f) (w 0xc7c18d82ff0e7a 0x744169884f0cea 0x1d6c55f8ba102ea 0x27045b247038256)))) (q (q (q (w 0x16940e981d10afa 0x2514381877b05b2 0x32c0e6470381be 0x2706548815c928b) (w 0x29be2cd8a6f02c5 0x18b44674a9180d6 0xd8c50848cf82ba 0x2316462842e9423)) (q (w 0xb32039c07302c5 0x179c2d34abf9676 0x5c00d81cc96cb 0x2afc3cf41cd8022) (w 0x2afe0e981d10bce 0x1e5a5d0cb3b165d 0x1ddc2cf858f0a4e 0x2afc5d4c5a705ae))) (q (q (w 0x29d255fcba10f3e 0x16144aa4bab8806 0x2e865d0879e975b 0xf7426b4ba99752) (w 0x2ec62cd879e975f 0x2cbe18f88d5165d 0xb5c25088f10f15 0x149c2a687770bae)) (q (w 0x1e5a55fcabf0f1e 0x19bc37e8abf13c6 0x2afe0e881d3059a 0x2afc3bb828f165d) (w 0xb3442786db1762 0x2afe3d181d303a2 0x2ea455f85e11741 0x2cbe33585d2957f)))))) (q (q (q (q (q (w 0x2c5a5d4c8a30f2d 0x11fc0e64b1780d6 0x109a0e6c79b0922 0xd9c28c4bb1868a) (w 0xec41c24bb38426 0x279623089e4976b 0x9861dd82610a91 0x1dec42781d112dd)) (q (w 0x1a2c1ad43bb957e 0x295e2338a56976f 0x7442d4869111a1 0x2afc3bd81d503a6) (w 0xd541ee837a8d23 0x18042508a2b066a 0x1234230878f0826 0x3f417b873d0b8e))) (q (q (w 0x22e437e82b70566 0x19b433789071166 0x16343d1896f0cd2 0x73c0e981d10b3e) (w 0x2afc3bd86911742 0x1c0c38e460187f2 0x73c0e989df056e 0x197c348cabf0ef6)) (q (w 0x180455f877b03a2 0x12342e346019742 0x37c32f82b88e07 0x15ec2e3842305ee) (w 0x179c242859f0aee 0x2afc3bd81cf03a2 0x1cf232fc6010f0e 0xbdc17f85c70926)))) (q (q (q (w 0xb3433489070566 0x73c0e981d10aee 0x18043c38abf0ef6 0x19bc4b746018b3e) (w 0x2afc3bd81d10d7e 0x135c2b588d691a3 0x12840e981d111a2 0x1e3c30085e10f46)) (q (w 0x124c2e346018cbe 0x1e3e048816c8cbf 0x1e7c59d81d3171d 0xf3427541d38c02) (w 0x11ce1d284728c03 0xe023cfcb8b0cb9 0x2ea43c947a386aa 0x2512468c52d0a4e))) (q (q (w 0xe0421f803100ae 0xae24a2c1d30f16 0x73439e82ff0f3e 0x1f8406f894506ba) (w 0x73c0e88a75068a 0x100c2c88abf0ef6 0x10920e6c1d30f16 0x1e2c2018591128a)) (q (w 0x159c18f473d83a6 0x213c362867509f2 0xcd43ad89cb0cd2 0x147c3cb83630e7a) (w 0x73c0e881cd0f26 0x7360e9878b03aa 0x169416d88d10eed 0x16443cd81cd0e3a))))) (q (q (q (q (w 0x19720e6c1d30f16 0x1a443c341cf8776 0x16442cf81cf039a 0x2b7a0e6c1d30f16) (w 0x100c0aa41cf8296 0x7360e68ba083a3 0x196a0e9c32b09dd 0x100c17941d58656)) (q (w 0xcae2c78b1885e7 0x2d021c4c3af0711 0xb543bf43bb8b1e 0x13e62d98a4c89df) (w 0x28da2b3c5e30f81 0x165c560465b8b2a 0x13141cd84c88d23 0x145c2bc851a898b))) (q (q (w 0x13be15484ee8993 0x2b3a27cc5e109f1 0x1c5a28bc381007a 0x1fba28dc7bb011e) (w 0x27c2362c7bb00fe 0x119c1c8471d8196 0x21c447d473d88c6 0xada3adc4930246)) (q (w 0x734341477783d2 0x1dee2f189568d07 0xbdc20a869f0571 0x1dfe2e185c508c2) (w 0x1e1e2da848111f5 0x21e23c5c3b50b95 0x13aa3c9c84f109a 0x219c41e479787e6)))) (q (q (q (w 0xb9c166479b82ba 0x1f064118a7a8f3f 0x10ba433c2d515f9 0x52c35848718262) (w 0x4945624879829a 0x1654204844291a3 0x50415282d0928b 0x52c084816e93bf)) (q (w 0x12a4251881093e3 0x1da425087749457 0x12cc4984a2b9456 0x1392526c145146f) (w 0x2aec18c46018c02 0x13c0a44a7b853a 0x10ea55dc2cf059a 0x10ea55fc06300ce))) (q (q (w 0x27ba560c05700b6 0x10ba4f7c59706c6 0x174a562c137095a 0x1a3c1ad4adf967a) (w 0x211e14f884695fb 0x2c661f883eb0021 0x2cf637a85450b85 0x582213c585084d)) (q (w 0xe942694b41826e 0x7342f54b8b89ae 0x260e680088bd7 0x1fca2f7c1cd0bdd) (w 0x7342fd47f3839a 0x266e0e6899a8bf7 0x195a2fbc1cd0bed 0x73432c4657839a)))))))) (q (q (q (q (q (q (q (w 0x26ae0e689aa8cb3 0x185a2fac1cd0be9 0x7345364617839a 0x239e0e688e694db) (w 0x2962181c1cd0605 0x7340704a59839a 0x4160e6810481c3 0x2d1a4ddc1cd1375)) (q (w 0x43c33941cd839a 0x41c08987ee968f 0x12a44de8936971f 0x17dc326820c9743) (w 0x11cc32886ae8c9b 0x6f402685fa9753 0x3e40c880e70376 0x6ec02681bc8323))) (q (q (w 0x11cc07581cd02f6 0x193c31b86ad0322 0x135c5c583c50722 0x19d431f853309a6) (w 0x131a026c67d1172 0x2e1c4044191889e 0x17dc32b41bd900e 0x18de23088f688e7)) (q (w 0x2e8418d80030099 0x175c49185d50b5a 0x3dc49b404d8952 0x193e04882348c7f) (w 0x1360268a8b0df9 0x1ab603a85eb0c11 0x2a2e15b877703ca 0x191e0f585f70c8d)))) (q (q (q (w 0x26dc5458225004a 0x12842eb422581ee 0x16342c7882e9517 0x2ee609e879a9743) (w 0x6c00880170d85 0x17ec1c84bbb9032 0x27f415486c0977b 0xecc3c549fd8586)) (q (w 0x2efe0f282b68f17 0xc45e0c3af06f9 0x2f0e19f80931696 0x13244d3c1d9134d) (w 0x2afc56088ae978b 0xac32348af829a 0x1e6a5e3c2b3056a 0x9141894bc9826e))) (q (q (w 0xdbc28c4bcb8476 0x26b25e6c5970426 0x88a5e7c49f0932 0x46c214422385fe) (w 0xc41be4bd1868e 0x18f25e9c3470852 0x144a5eac53d0a72 0xd6a5ebc51500ce)) (q (w 0x1dc2340c9ad0d02 0x32c0ba4b119622 0x81c4e5417382e6 0x14e429f85c497b3) (w 0x2f761aa84c897b7 0x2bf25efc13d0865 0x2dd43aa4afd8bf6 0xb442b98b3097c3))))) (q (q (q (q (w 0x13fc5a184fc97c7 0x14f429c82411687 0x12840a28a9a97cb 0xf4066832e97cf) (w 0x128409e8a9a97d3 0x2fae17b86de9537 0x5b40898107065d 0xf0c5de4bed8382)) (q (w 0x208c46684fe97df 0x14f429c824b048e 0x1b6c33789be919b 0x290459849bf8dce) (w 0x2134373866f027a 0x100c34a4a418db6 0xbdc17f8be097e3 0x17225f0c5390a7e))) (q (q (w 0x1ffc1fc84fd13ca 0x14e429f82f717c2 0x1941b849e58a7a 0xbe417e865897e7) (w 0x2fde046838297eb 0x2f965f285231045 0xb0a30fc5ef0c3d 0x19c5c44bf98afa)) (q (w 0x1dc602687709713 0x2fee29e853909fd 0x91c2c683150bb9 0x91e29f853b0496) (w 0x1234415832b1031 0x1ee43e783130b42 0x14ec12082db05b2 0x2032120c53d0496)))) (q (q (q (w 0x175c250824b8ac2 0x14f4195882b0a9a 0x21741254bfd8a76 0x12343ff875501e2) (w 0x1cd45fe8819090a 0x213c43e86290482 0xbdc18d86750cf2 0x14fc29c85c317b6)) (q (w 0x298a120c247106e 0x9042d342479266 0x1f3c08e82c48483 0x19fc18d82f717c2) (w 0x16942be85d70dfa 0x14ec195882b0a9a 0x23c440684a10a7a 0x179c40c85e1106e))) (q (q (w 0x1a9c588424b8482 0x15343ff85d70df2 0x14f429d832b1056 0x20dc478880d0942) (w 0x9042f388190bc2 0x2f943dc424b8496 0x20ac12582db05b2 0x9042f388190656)) (q (w 0x175a125c53d0a76 0x4f45b1886d0de2 0x24ce2a687558942 0x14f429d832b1056) (w 0x92c39a85e1106e 0x2c4612085e71032 0x2f6e58888f11019 0x2b925f2c5270f71)))))) (q (q (q (q (q (w 0xb5c15d87b917f6 0x92c39a85e71032 0x2c4440684030b16 0x2f6c2ce853d0a7e) (w 0x2f843b842bb8482 0xaec3e785e1106e 0xaee12085e71032 0xcac41582d717c9)) (q (w 0x14f429d85e71032 0x8923b8c24117b6 0x181418f81630522 0x1054350867f0c5e) (w 0x28f424b843d07ee 0xbdc17e85c908c2 0x24dc095812f0272 0x1f3c07b829d10aa))) (q (q (w 0x1fac29c853f0ee2 0x2f6c2ce85e1106e 0x92c39a82bb0ffe 0x203412085e71032) (w 0x8044b742419622 0x14f429d85150497 0x14e643686f08577 0xaca29dc67f12d1)) (q (w 0x12845ef453d83ca 0x1bc646687b88a7f 0x289239ac3f309c5 0x289426b47718cb2) (w 0x206619a891c8f73 0x4f4025804917c5 0x139e1f984e6906f 0x233610686170c91)))) (q (q (q (w 0x1bc24b4c20105a5 0x904419852b0a62 0x90429888328de3 0x9042928832947b) (w 0x2f1c12782b29623 0x27940a08bdb8632 0x19bc30288b3059e 0x1b9c36e8b770cfe)) (q (w 0x2f543ff83f90b36 0xa743f5852b1046 0x90441986f10f9e 0x2cec15d47eb947a) (w 0x20ac3f5880d0b2e 0x1f3c12088331622 0xf1447342418de2 0x51443686ec8577))) (q (q (w 0x2431043c58946 0x15cc4c140099576 0x188630288b30446 0x266a378c1ff045d) (w 0x178c4c547cf81fe 0x194435784708fd7 0xf061e0842c8ca3 0x1be09d806f02c1)) (q (w 0x57c1e380270d09 0x9c0b1415f8862 0x20f4225815e885b 0xfe420a84170752) (w 0x112e07b876082bf 0x1ffe17e81e70571 0x1ce438c85e31701 0x1322406c7230e5a))))) (q (q (q (q (w 0xbac36948239556 0x14dc29a86d285d7 0xf242d583909057 0x175a1e4c5d70baa) (w 0x78418648338aa2 0xcf20f0c1e5053a 0xea423886af0d0e 0x74e0e986d2861b)) (q (w 0x11c64d585af0da5 0x105420b83a90d05 0xde01b825a8b5f 0x74e2e7854d03a5) (w 0x28ba12dc57f09f9 0xa3c50f45cf8282 0x936120824c8d0f 0x25c2051c2410145))) (q (q (w 0x90418546af8482 0xc1e12083068617 0x5a008c2410021 0x90400d40178482) (w 0x1b4e1208a848037 0x97a06ec24101b9 0x904581425f8482 0x228e12088a292e3)) (q (w 0x2c624f2c241169d 0x9045e24a2f8482 0x90612089a6947b 0x1b22175c2a305d5) (w 0xf9c52a49a78022 0x5c35e4a8587da 0x2dda55dc0110036 0x2c460e68b03853a)))) (q (q (q (w 0x269a58ac1f31629 0xb1a4d3c01b002e 0x19ca58cc1db03ae 0x1c6a59dc0110036) (w 0xfe4588444b8896 0x10604a80409623 0x195a5a7c24f0631 0x1f1a5bbc2f905fa)) (q (w 0x1c8a5c0c72d01ee 0x1d0e3a1871901fa 0x172404b80990a91 0x245c39d4097836a) (w 0x1cec0e08700922f 0x2f560f98640978b 0x2f7e2f186af1139 0x135a5f0c13702b9))) (q (q (w 0x171a58bc163162e 0xec41bf4be3860e 0x43408f86c097cb 0xb42d74bfb8e32) (w 0xbf40f382b297fb 0x2cee00b8b3a97ff 0x191e01682fd0c8d 0x287a600c4690eb1)) (q (w 0x18bc42e4c03850a 0x9b41064c058dce 0x3026259876a980f 0x302e07280f50bf5) (w 0x175a606c25303d5 0x174a603c96f180e 0x27cc28a4c0f90fa 0x1d5c07887369823))))))) (q (q (q (q (q (q (w 0x305625187729827 0x305e3ac80f10e71 0x306638d80f10e75 0x306e3a680f10e59) (w 0xfe45ac84691169 0x22762f0889c916b 0x17da381c5e70e05 0x7bc4e44c1d803e)) (q (w 0xa4428d8232983f 0x1baa610c21b04fe 0x2172611c3eb07e2 0x273e1fc8417139e) (w 0x1942612cb0b0ee5 0x304c4ee4c27866e 0x1ec3f74c298e6e 0x12845b1883c9857))) (q (q (w 0xc3c60989c0985b 0x1382617c73705ee 0x1dca618c81b0bc6 0xc3c4fc4c33828a) (w 0x30d62a2824c93f3 0x8c24e4c9c90499 0x2d6c1638a2100c6 0x145a61bc0910856)) (q (w 0x28144e44c3986ce 0x8d4138830715c2 0x7cc04889c98462 0x2b86251876c940b) (w 0x86261dc3530709 0xb1c138851700ce 0x15f4048864f0462 0x30ea327c6a90b1e)))) (q (q (q (w 0x30ee56783930796 0x232a61ec67f0da1 0x1452465c4f90a92 0x31062e98c3f8a96) (w 0x310e3a888b51029 0x2722622c5bd09fd 0x27024e4c1f31232 0x2bf2623c0df05ee)) (q (w 0x19a41674c4980a6 0x29fe09e8a7e9897 0x8b2626c0f1139d 0xcac1838a6904ea) (w 0x2282504ca090596 0x9d45018ae70726 0x84c49583670992 0x178448a48a180fe))) (q (q (w 0x7b412649158b1a 0x29a616282cb054e 0x22043b5430b8616 0xf7c1ab86f2989f) (w 0xd5459846f3893e 0x314e09e8c2c98a3 0x20ec47488a10d85 0x11a44c44c55861e)) (q (w 0xbdc5fd872d0942 0x1ce436089fd0e7e 0x311c161498983e6 0x1b0c09e82a90e7e) (w 0x4343ac49fd83e6 0x2fee09e8c2d0d62 0x4f45858c2d0ee9 0x2c2e1fc8bfb08d2))))) (q (q (q (q (w 0x1dca5fdc8810ec1 0x1243564c479102 0x316602982d298af 0x314262dc285063d) (w 0x4dc3b94c51909a 0x15542c9877a98bb 0x1bd41d88c3098bf 0x2772618c5b30b86)) (q (w 0x7a448549dd88d2 0x318e62e873698c3 0xe041c283cb06e1 0x31962a584c886e3) (w 0x1402633c2db12a5 0xf1c6244c698af2 0xfe4218883d05a2 0x31ae07e88b49893))) (q (q (w 0xa744c1869f0445 0x86613882188d3f 0x2f22138c2350462 0x128c5cd49838946) (w 0x31be2a788e698db 0x1362638c54f15f9 0xf042674c7387ca 0x133e25c86ea8783)) (q (w 0x31d60eb81d90459 0x31de1ac83571779 0x20e263cc35518c9 0x31b43b94c47988e) (w 0x16bc016841698f7 0x31f648388b3056e 0x2e4e2518b930dd9 0x2e4a63fc291063d)))) (q (q (q (w 0x18c43224b93828a 0xbe40f5846302f2 0x40a080c905fa 0x31f415a82b7082a) (w 0x1a7c14e89071166 0x309c20a40c987f2 0x241c4598223082e 0x1054016830c82f3)) (q (w 0x22cc11182b7082e 0xfe41678669120e 0xcec630430d853a 0x1a7e377883c8c63) (w 0xf04276820908e1 0x213435b82cd17fe 0x1a6c459866f0c0a 0x301a1e0c29d0d42))) (q (q (w 0x21f42ff85d70a1a 0x13b64b78471909a 0x17bc4b7864908e1 0x1a8434d81e90cde) (w 0x51c1fc84171216 0x1052238cc2d0282 0x191c4db43c18782 0x2a52286c0f7056a)) (q (w 0x5e462546478aa2 0xa741fc84af0956 0x12340e184e482f3 0x11e424486ea895f) (w 0x242e4fa881a8ddf 0x255a257c4af0ead 0x12ac18649f58aaa 0x2f7e2468bde861b)))))) (q (q (q (q (q (w 0xae25e4c4b31791 0x241c459895b17fa 0x170a5fec3210cee 0x96e2a1834104b6) (w 0x2152603c0f71771 0x5e41864c27827a 0x2c9437b8aaa82f3 0xc36001872f18fa)) (q (w 0x1902555cb930ee9 0x1c6a625c1df066a 0x752630c29d1726 0xf041c84c818bf6) (w 0x266c19b868b0e7a 0x18c423885ef0bf6 0x5040a384a107f2 0x143c63443c1985a))) (q (q (w 0x1a2e251876e8a1f 0x2e043a1871f17bd 0x320e16d871a97bf 0x19c2642c29d1555) (w 0x285e2508145142e 0x782643c9130eb1 0x25d421741e183c6 0x19bc17581e092eb)) (q (w 0x78c64086a10d36 0x1a8430282b5056e 0xd7c28c41e3853a 0x320633785a085d7) (w 0x262a638c05118e1 0x17762d985dd07ae 0x38234fc4b30d3d 0x51434f498b87be)))) (q (q (q (w 0x51c10289748d3f 0x322614e869e92eb 0x322e1ef855111cd 0x32361a481f70a01) (w 0x1fba647c0630a31 0x14c45834c919142 0x324e2988740960f 0x1de264ac5310f79)) (q (w 0x14ac4094c978a62 0x246604889189933 0x1e9a64dc5570a29 0x14c43da4c9d8a62) (w 0xc8e1a48322993f 0x1322608cc110a31 0x27ec41e4ca186be 0x10b24fdc13d0b36))) (q (q (w 0x247437386830c5e 0x3034424442d8b36 0x13dc48e46839352 0x30142cd4c0d91ea) (w 0x328e292881e980b 0x312e48e8c4b11e9 0x164c12682411935 0x259e1a089669937)) (q (w 0x258a61cc07f1871 0x1343b943c98792 0x213443e83c8994b 0x18c415b85fb0cba) (w 0x1f6c0a0829d07f2 0x3dc56d43c98942 0x329e29188148c63 0x1d42654c5770b3d))))) (q (q (q (q (w 0x26f2655c8150e06 0x320435049119222 0x7e24dec3f9082a 0x12042e44cad8016) (w 0x80463c4caf8b6a 0x260e4c1875e98f3 0x32c614e8b930ebd 0x1db2659cc890ebd)) (q (w 0x12344694cb598da 0x32e6644876a996f 0x32ee1fc84a115b5 0x207a65ec5271029) (w 0x1bf45864cbf8a4e 0x186c2d74cc19902 0x1bf437b862f1166 0x330e293882e8c37))) (q (q (w 0x32fa2adc55b0be1 0x331e4c28cc58a5a 0x2614664c51f0f69 0x32d2663ccc70f66) (w 0x17dc5bb4cb58a5a 0x179c65a89ea9997 0x15446374cb5998e 0xe1c27b83c898df)) (q (w 0x32d465887b0870f 0x1dfa1e4ccc70bce 0x96c2a183b31652 0xc944ad867684b7) (w 0x30d2190cbfd0642 0x149c5d044f78b6e 0xc82594c59f0eff 0xfe44cc813b0262)))) (q (q (q (w 0x1784642881c9333 0x2ca659485e717fb 0x30d62a184950b85 0x2ca4642c2870f79) (w 0x16a430d85d49653 0xa3c4cc82f70b8e 0x1e6c230813b0262 0xc25083f90c62)) (q (w 0x18c6026871a8c37 0x152c2a68b250e61 0xc8402886068f37 0x149c398405187f2) (w 0x171c2308cba8c0f 0x144616499985ee 0x5b2028c28f1332 0x21c01d812b178a))) (q (q (w 0x31a40c6883d132e 0x198c19a884d1172 0x13415a891f0cba 0x15e402882a11332) (w 0x2614303859f0aee 0x128427a83f90c36 0x32437b405198d6 0x2e4c6168147161a)) (q (w 0x1444c287b5053a 0x14600184a109ea 0x171c65584611379 0xa862bb82f705fe) (w 0x51c0a0828f0641 0x2614150828f14f6 0x14427a83f90b3e 0x2ca465983c91652)))))))))) (q (q (q (q (q (w 0x175c64086fc80a3 0x1c02150c79b0e62 0xa845e2816d011a 0x2e4c61689010256) (w 0x3f406f82b1130a 0xd6a150c4a101ee 0x16844b185d70a9e 0x1a3c427884d10fa)) (q (w 0x25d418c81cd0cea 0xfe414782a1053a 0x25ba0e6c4a10006 0x80c2eb82a18cd6) (w 0x32c2190cb770aa2 0x19ac58641cd839a 0x2054494875086b7 0x21c0c683791982))) (q (q (w 0x1f6c48b812b02da 0xb742bc89851912 0x32aa1bcc59f0b4e 0xaca30dc2f70a4e) (w 0x74c4838a8303c2 0x17dc427887d1056 0xc640a386750cee 0xde414e861b14f6)) (q (w 0x167c4c28577051e 0x3f406f84f507f2 0x73400180eb01fe 0x2ca41e480511966) (w 0x736571871a80a3 0x153c32c873d0829 0xbf417c820303c6 0xc644b78a730bae)))) (q (q (q (w 0x31f433b86690dee 0x30b44ba8cc10282 0x13d41fc828f053a 0x74e65880030942) (w 0x16bc19a801f0319 0x20540f184f1082e 0x1f6c4ba8cc10282 0x1ec427a83f9053a)) (q (w 0x74c60488170fba 0x17dc19041d38bce 0x128400180eb01fe 0x78e250897483c3) (w 0x14dc29a8aff14e5 0xfe415881e303c2 0x2c3463841e18942 0x21f44b1883d0bae))) (q (q (w 0x78418c8675109a 0xc07580ff07f2 0x74c658828f0942 0x2ca402885e71972) (w 0xa3c54d40518792 0x786571876083a7 0x26140f1c5270f95 0x1f4a158c0510f4e)) (q (w 0x14415885e117f6 0xac61d886f480a3 0x172a190c1c309d5 0xde635785c709ee) (w 0xc4a1e4c5dd0ab5 0xac42e144f785da 0x156e14e82228563 0x1d822d7c28516ed))))) (q (q (q (w 0x2da431245dd878a 0x171c17b87d68c37 0x31ec3e8468f8b66 0x2641de47db80a2) (w 0x150c1a0849507de 0x1bac23c868e877b 0x2094278825b16f2 0x16cc3dd83f90a5a)) (q (w 0x1f6c3b9881b0bc6 0x96e02887d11072 0x286a347c4cf09c9 0x96e02887bb04b6) (w 0x1394300890b099d 0x133e2f181c3091a 0x1cdc3ab87db1036 0x20e412d80f701fa))) (w 0x12dc0510fa2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,17181958393),(3,1108007568822427798),(4,6287759922767895750000867054501892),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,1126036811141259421),(27,98967322140813),(32,59243416400319521383055493),(38,572010483016966175),(40,1121495274536755285),(47,13825794191),(55,1261055727171215367),(57,1261030437329993745),(59,9150274186628532469809),(73,117112082899092),(75,619038936531822328446136254609),(77,544759511306622050728527675525),(80,1878068121400131637),(81,4422080338314117699579800034803847),(83,123709756727450),(85,135805055705252),(100,567607605341681827318476705816530823315462),(108,4026941462),(110,1031448024155627655),(112,17614157431096058850378155918396276740),(118,1261023840260128773),(129,8449455563656138137748),(130,207993875794555023565875363844),(168,14362542231),(170,123709354033300),(175,465562775817001839479646700767038520082452),(185,828750302635253896),(188,21103644606216729300538046795347050516),(193,21475172369),(195,1040457422433755271),(196,11843246591219194896409),(197,1108003719927685270),(198,8449626707038980866180),(200,1144037465621504206),(206,8449559153044570308740),(207,1387199404939059250),(208,102265387180181),(209,120960574455955),(220,14430150861),(222,7896165820435117408342),(223,1288081172555046926),(230,5608382216040029224984),(231,127008022667411),(232,123709488275604),(233,572010484828807193),(234,224307217989731),(240,6641399884167764148272),(241,126455917215785),(245,10773348923201055662084),(252,810742502202318980),(253,8117526753722108256404),(254,1026919682362613892),(255,1026919682631049348),(262,10847144907794660253702),(267,95668787273862),(268,126455716831366),(271,572017632325910608),(273,1387155418031472669),(274,3434430467545675139617442544597636995849723910),(284,125908376821907),(288,1040433780048076967),(291,47832782774297),(293,20805115957),(294,102266259734690),(298,1153022671824756909),(299,1121523316177813670),(300,8707894651363075195048),(301,6641584540550123151445),(303,9445858986605231325346),(304,15906668685),(307,140204444467390),(308,1720444882952527919),(309,828750302635278471),(311,15680227885003563122702),(312,8486331029157569429638),(315,102266662445202),(323,2089209),(324,69825901346857),(336,25703129126),(342,139654017630414),(344,1153058958862942417),(349,2251609936497483573855380341899308),(373,1108012517094449318),(377,1121518367436087446),(378,125908376780947),(385,32038784983802034472189980),(387,103915996954786),(389,55617266207346879662104724),(390,1526538427309757491567605407339991221203785065811379634182),(398,572013783833608233),(400,9445746396615687774361),(401,127008962322565),(405,1121527164602957921),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(414,1459221259950268420),(417,13758505093),(425,1026937276964839556),(429,170982581788766),(437,999917328669024391),(440,1035945575193837702),(444,9445764411011915595933),(451,1416241616613740103339403112807736055013998598),(452,140751784255693),(454,1013430876867518624),(455,114362364010649),(456,15053020595190753755202),(458,923326993851793540),(460,932334193106534532),(462,986377388634980484),(463,119860593524899),(467,85837127758382136922685460),(475,29140413816852),(476,16712122593),(477,9224493560170953719986),(478,125907839983761),(480,172881056715544446208423227038663325319188),(482,1540401503373287455),(484,9445881518899636715694),(497,1585320400853245969),(519,981902380739747986),(531,1022438075987951764),(534,20106601892634477058237805738774904838),(541,122060220711062),(544,123709488226454),(549,810731501514899477),(550,1585320401255923739),(558,1013431976714674336),(568,172880225866910014581160223145815976509460),(569,262463237744553761983627837444),(589,119688342092277903713206338),(599,77380403053828799336480796),(610,139653010940118),(612,130857387475110),(615,77078171598889407914901600),(616,1112492474403037332),(621,1126023616867565729),(622,123709353918612),(627,9445746397716004733073),(628,1153045214564835488),(630,562197983701569896695058970631698469158918),(631,1031423831812808851),(633,15436906723),(635,860291444757594268),(636,140204444328124),(646,419244493120719170420333786172812253347846),(647,9113723005591992344745),(648,1121523314164293729),(651,1026937276561793160),(653,1116968032187777040),(668,1725066680080195606),(669,29059686448),(670,11363649245956354228265),(671,12618144956902162350105),(676,130307430383788),(685,169330495365149),(686,139654017630382),(687,139654017433774),(688,17181909207),(691,1148543264406282450),(698,1945622115810689074),(705,9445723861023552995476),(720,170431214952489),(721,136905708282040),(727,1819512527668027441),(728,1837537925454839866),(732,1031448573777313925),(743,20804460563),(744,4686022494356415168604),(749,1004416529646256264),(750,12618969161264374931508),(754,17114800353),(757,1751936540138848260),(758,1540278906014556182),(759,1769950938648330244),(760,1153061708850118846),(761,14361501719),(762,1751958533056086060),(763,1823994134176776196),(764,3318039),(765,1842008532686258180),(766,959366236768223379),(767,12618144956902162473030),(768,1153045214430617760),(769,2793793),(770,3547445),(771,126454038077464),(773,9187325324955051303045),(774,130857387704535),(775,130857387729111),(776,3318031),(777,3481873),(778,3547409),(779,1769972931565568044),(781,154487692648473),(782,423365854844108822),(783,212945635140021792123253735428),(784,15976758422209103831069),(785,2547760),(788,3449113),(790,3514649),(791,3547417),(792,5608382208890720657432),(794,3318043),(795,118211795386461),(796,3416349),(797,170427859329049),(798,129757741859029),(799,382838957232504857),(800,127008962543780),(801,3547423),(803,69825296990255),(805,3252519),(806,252559716987521837668862312452),(807,616563056158085659864153227417),(808,262472305979671133941301526556),(809,170427859386390),(810,14942340130748496445506),(811,1819512527466643500),(812,1842030525603495980),(813,9445881510103007027406),(815,1153058957856047261),(816,270245117452124180),(818,125909248548901),(819,270242367599198216),(821,3137847),(823,3547447),(824,1720444884026662943),(825,756685010740740136),(831,3547457),(832,262474119257666047147430658054),(833,762659319474357767117593583620),(834,262473514794756239832709087236),(835,991273),(837,1035883995898568791),(838,3318109),(839,5192928282916566014316054423273592),(840,9482774998799712166054),(841,1261037034399662085),(842,123709354033348),(843,1026900988382969956),(844,954843394345042004),(846,1585328098240086065),(847,572004987136524319),(849,1108003719927218271),(851,3449175),(852,136905707823257),(854,19948751844240868136501252),(855,103915527094429),(856,1143994578694602878),(857,963850593599782998),(860,2892057),(861,2891897),(862,1035908187637710950),(864,684627416702812184),(865,1008886589873487968),(866,9150242661430939549736),(867,1914090322020401200),(868,810728206269186100),(870,3481969),(871,657604719426961424),(873,8043748802220791185540),(874,391842307860848669),(875,12081062043),(876,1013427025019568262),(879,8120664112),(880,2213848007114865426452),(884,125908377272456),(885,1117012568181407864),(886,170430141186079),(887,1117016417478754424),(888,564555066070044689668406050948),(889,463924093772226582),(890,1153058958862942412),(897,1126036811141316765),(898,9445800444210068480197),(901,140203572076764),(902,1153046864033652884),(910,1108003719121903763),(914,887310291930628229),(915,127008023093384),(922,1013431976714305681),(926,123314344747336099095494722),(927,8449437547607555735699),(929,810733705034899477),(931,1035926878865449012),(938,572017632325853209),(941,140751784026269),(945,1144037465621381325),(946,80273342496798),(952,262472608100405034161413668908),(955,11363649242107861958661),(957,1148553160883445982),(959,136905774579753),(960,125356406153268),(961,7933032305682778628231),(962,139653278580857),(963,140752186679453),(965,140751247286460),(967,761196308224721044),(969,1860038328989302806),(971,1153045214430232721),(973,75264081564413394898657304),(974,125358553636948),(975,170428396429350),(977,13154451527),(981,7859263343234412232836),(988,123323420585954960468557890),(992,1026940575633997924),(999,119989023840511190087385094),(1003,391846156487090196),(1007,21475270685),(1008,125908847091925),(1009,210015244501051),(1011,4685909895569301823513),(1012,828755250907390102),(1013,1148553160011006142),(1015,1116972980930379896),(1017,262468981064678267941168398340),(1023,1387164214124453908),(1030,5608377704740800397336),(1036,887275652884635668),(1041,14094352912690812280926),(1045,227056332455986),(1049,210015244501039),(1051,12618969110132251762695),(1053,6936804533563372576901),(1055,210015244501075),(1056,32988906012708),(1057,1265563178176659478),(1058,12618009843414641926169),(1059,11363577188362718978073),(1060,1387155418501259289),(1061,1148536116574019782),(1062,3383639),(1063,3383607),(1064,20892398829588),(1065,29138736037908),(1066,46732801155094),(1067,175928101806101),(1068,3579051193653321211926),(1069,130857387319462),(1070,153937466564628),(1071,210015244730471),(1072,1153061708313116883),(1073,1067478470241157318),(1074,1585320401323089951),(1075,6936791021115223023769),(1076,227057674731542),(1077,188574767759382),(1078,1540282755446104086),(1079,9371909852130196578344),(1080,12617996332616565071891),(1081,1153051261744619668),(1082,20804182038),(1083,170430141210655),(1084,9371914347487110922366),(1085,990910129817165977),(1086,3383679),(1087,1548409),(1088,69824827531295),(1089,117112082432133),(1090,117112082702469),(1091,140204444582108),(1092,136905707921577),(1093,3137657),(1094,990909030104211609),(1095,140754199945369),(1096,77379369968584137202663508),(1097,140754199847065),(1098,136904298537113),(1099,6641516983255566811176),(1100,3468402264857574031380),(1101,176478126571600),(1102,140204444451004),(1103,2892119),(1104,628943363835726086382564728964),(1105,1121523316177952936),(1106,833265447134494760),(1107,140204444491960),(1108,17114800374),(1109,17114800359),(1110,140754199945385),(1111,999917325045055623),(1112,2548021),(1113,3416405),(1114,4685909891720541347860),(1115,1108012517094514854),(1116,3514721),(1117,2892097),(1118,270245118056202260),(1119,20737130544),(1120,1724931989905834064),(1121,127008023134358),(1122,115465033918161135642271766),(1123,123709354033357),(1124,833250051756556328),(1125,1148554809479495852),(1126,262474118076930293647676858374),(1127,66522131382292),(1128,7859209291242790887558),(1129,140202833838268),(1130,2629943),(1131,3355836454),(1132,6825997952935096811548),(1133,170427658133519),(1134,120960574922900),(1135,169328347742228),(1136,136905774579798),(1137,9150274193224595308596),(1138,9371635122109512581172),(1139,262470492037476332793191841836),(1140,846777897163399315),(1141,959370087072440467),(1142,2547753),(1143,968383332164452484),(1144,16711868600),(1145,169328347684884),(1146,66524010545172),(1147,120960709206164),(1148,125908847075476),(1149,1153058958325751965),(1150,117112082505876),(1151,3407932),(1152,6510329873),(1153,572010484359102495),(1154,13758939272),(1155,3416373),(1156,75264709141078651300274302),(1157,9445849971157558558816),(1158,990909029164490899),(1159,125354527105048),(1160,176480139853875),(1161,17114800312),(1162,140204444131497),(1163,725163659088871452),(1164,101166412488857),(1165,981901280825409620),(1166,544983389372448788),(1168,8301741982433502462088),(1169,210015244525659),(1170,999920078253867162),(1171,1531270607113969684),(1173,1040432680804884615),(1174,1153058958661296285),(1175,9224371956933029240979),(1176,14094852773211955453974),(1177,572013784035155993),(1178,2531388),(1179,32988906012692),(1180,4026966036),(1181,3557007380),(1182,3557007385),(1183,828755250907390100),(1184,720660063086346385),(1185,21475328041),(1186,9408839397120100843670),(1187,1121489226686472340),(1188,125908377272518),(1189,9187433413538822389784),(1190,4026941478),(1191,21475328017),(1192,828750302903738501),(1193,16711999672),(1194,125909249728676),(1195,1153061708850118878),(1196,83568722378775),(1197,15384967400829514850324),(1198,169328817643556),(1199,959382182504931349),(1200,3547177),(1201,12618144956902162448454),(1202,684616968859017240),(1203,15369781453),(1204,20805115926),(1205,125909249663140),(1206,1108009767241474195),(1207,20804182054),(1208,1121523315976626344),(1209,3514711),(1211,226505905651804),(1212,116554071703575),(1213,136905707921561),(1214,139653278580777),(1215,4685909894469455069254),(1216,1108009767845642418),(1217,50778463484024624500645908),(1218,17181909223),(1219,8523395679379461947524),(1220,23203892232876892259431726825840609050078246248472),(1221,144295842350413747443658559635017183576068),(1222,27716395046),(1223,3221536790),(1224,2621481),(1225,139649252048997),(1226,16711999713),(1227,193520556818449),(1229,1787965337157812228),(1230,810717758425391156),(1231,1144051210052943968),(1232,1261030437330010129),(1233,2621617),(1234,3407920),(1235,981897982156111924),(1236,1387155418031357977),(1237,1783483730447679532),(1238,14610298737421724516418),(1239,1157562008733728868),(1240,12819218605),(1241,1108009767577018515),(1242,756674562896945192),(1243,11363577184513824161817),(1244,46732801204249),(1245,1787965337627713540),(1247,207266465431590),(1248,32987026735124),(1249,66497856775238581375606917),(1250,846776246755033139),(1251,2302000),(1252,1031425481885687944),(1253,170426852696089),(1254,26389956968468),(1255,391859901389021204),(1256,12544222866021097381908),(1257,2810165),(1258,391858252255797268),(1259,391859901523238932),(1260,391859901523271705),(1261,1585320401457291293),(1262,29319587441458402151284756),(1263,170430141087763),(1264,9224480046622621188243),(1265,136904701288617),(1266,123709689569415),(1267,153934379556871),(1268,153941627314198),(1269,125359358738473),(1270,9076811512392852299974),(1271,127008694296791),(1272,7932928713543084351635),(1273,139654017376430),(1274,9445881518899704086735),(1275,9445746396066401747101),(1276,828761848245624985),(1277,544987237797503001),(1278,38053695094711079422006996255952789529),(1279,1035944471051493460),(1280,1108012517093875847),(1281,139654017433777),(1282,8449437547607555850393),(1283,1148544913941799047),(1284,5050891975224681966076001711718497),(1285,968391031027835033),(1286,1013430327111630998),(1287,1148541614467629206),(1288,127008962699430),(1289,176480139984990),(1290,127007552766087),(1291,4685968444013389955103),(1292,113812809744520),(1293,136354877866025),(1294,1108016365720871110),(1295,991280),(1296,963869838073323654),(1297,170430141087775),(1298,15053020599039849799746),(1299,1130538760830238870),(1300,1585320401255964703),(1301,139652338819167),(1302,69825498669141),(1303,1013429776952729733),(1304,20803952659),(1305,16644866089),(1306,1585336894333083733),(1307,14094852773211485233174),(1308,1261054626988498963),(1309,130307430523052),(1310,8781690619463803961513),(1311,77078171589914098054824056),(1312,207263780880409),(1313,414377897042845716),(1314,1116962534630105183),(1315,16711950551),(1316,936862535100989575),(1317,990910129817165981),(1318,1720563082667417631),(1319,140202162667727),(1320,14295908557),(1321,1720545490481061935),(1322,1144034165945630846),(1323,193520556744781),(1324,119996218156275477900419097),(1325,968383331761438748),(1326,170427658002457),(1327,1040449725517054102),(1328,194072325898262),(1329,170430141210649),(1330,127008492937426),(1331,1031438677165801605),(1332,56826302738953897734586516),(1333,170427591024662),(1334,6896281739058667973788143892611076),(1335,66522131365896),(1336,5801437662678226506799270456328198),(1338,125908377288852),(1339,2621629),(1340,108312969494662),(1342,127008023158934),(1343,235851082833940),(1344,118210788319255),(1345,210015244632123),(1346,1144038015041675390),(1347,981902380337037398),(1348,176480140083294),(1349,1720444884026662999),(1350,237503035424862),(1351,1531274456948449348),(1352,75324666880020),(1353,194072326029406),(1354,69826371108912),(1355,1117014217448464504),(1356,176480139853846),(1357,572010484828864537),(1358,127008492937429),(1359,238047019081735),(1360,127008023117960),(1361,193520556802127),(1362,122408425186410819356295234),(1363,4685909895568832045081),(1364,170982581846110),(1365,9371513496329654018098),(1366,1400633229484130312),(1367,436895895179730969),(1368,103366442524835),(1369,154487894032464),(1370,3579091732646768836616),(1371,74357461301979076122427542),(1372,990910129816969369),(1373,1035947774888738918),(1374,69825296932886),(1375,122060220457095),(1376,122060220211335),(1377,126459138850857),(1378,12617982821817683009561),(1379,118211795656837),(1380,127008492937366),(1381,114362498031751),(1382,113812742217864),(1383,1026937276561686660),(1384,9076838540037124849798),(1385,1008928925366222984),(1386,13960265861),(1387,1026937277233332422),(1388,959382182505652371),(1389,3579091739247865643028),(1390,4685936918815998263337),(1391,1720444884764966934),(1392,1026875697132200023),(1393,572017632325533727),(1394,1026874047126118425),(1395,139654017458350),(1396,21475221521),(1397,756658070088278056),(1398,66526963810396),(1399,62871706577752443885592712),(1400,170431214927919),(1401,828755249295925287),(1402,1585320400517718047),(1403,140202431144134),(1404,12544240884268098854917),(1405,1148554810150936802),(1406,30830486412040401280090116),(1407,1724945734069534770),(1408,828761847977156741),(1409,1697904893777846279),(1410,3579091739247999860758),(1411,15302197369),(1412,7785255666367503343748),(1413,5152180218659176697927289193275417),(1414,210015244574814),(1415,1720444883556900895),(1416,123626574292487311370657813),(1417,828750302635262087),(1418,8449491592453157101716),(1419,871594419770074149619782328340),(1420,101167217795220),(1421,188574767833182),(1422,1585320400987488287),(1423,129757876101316),(1424,1108003720128938134),(1425,7859128219301800099880),(1426,1121527164602982497),(1427,120960709206212),(1429,125908847075538),(1430,86441664509200145917911062),(1431,170982581944430),(1432,1540278906820018201),(1433,544983389372465174),(1434,1148548762367180998),(1435,127007553347720),(1436,3088695),(1437,981897982156013608),(1438,1153058958325940397),(1439,8120606742),(1440,1261055726500126728),(1441,8707894651362471149736),(1442,117112082505881),(1443,64381498707634834069553192),(1444,169328817643540),(1445,120960574963845),(1446,981897982155882520),(1447,175925887344677),(1448,7268863942938726662278),(1449,22951944259),(1450,1261037034668236822),(1451,2809904),(1452,12987079838376353505309),(1453,828755250437603476),(1454,12544222866020157857817),(1455,127008023019656),(1456,118211795460249),(1457,1544804497686716438),(1458,16711950520),(1459,3375225),(1460,227055460081689),(1461,2793783),(1462,127006747459719),(1463,120960574529669),(1464,1031445275242569881),(1465,1108007568553951367),(1466,1126029663510429853),(1467,1819512527668027438),(1468,140203236540623),(1469,140203236565199),(1470,14094852773212156780566),(1471,122608030015634),(1472,8264952076524132671509),(1473,130307430326444),(1474,1121518367436087431),(1475,127008962683044),(1476,1108003719927357575),(1477,193520556818509),(1478,138003609215111),(1479,9150292209824074612856),(1480,1950091627557437460),(1481,436896998315409439),(1482,122060220342407),(1483,2547999),(1484,423365854844108825),(1485,423386199433322527),(1486,47831977345055),(1487,1144045710280605832),(1488,136905774579814),(1489,17181909203),(1490,1153058408905744532),(1491,572010482211479574),(1492,2150165702038314504837535380291612),(1493,125908511531156),(1494,125908377297060),(1495,193528073035870),(1496,1031445275242807444),(1497,1108012517094137991),(1498,130305886814344),(1499,1765467134257324038),(1500,423386199433093140),(1501,1008926177124515936),(1502,262470492037476332790507159556),(1503,11363649242107862130708),(1504,995408230879887496),(1505,959382183109771397),(1506,725163654659670032),(1507,51177306242105847302383458256748167174),(1508,4685864854621132103700),(1509,103915929854108),(1510,1040455773166313607),(1511,119687567288493311217205314),(1512,120960574496901),(1513,990909029970133125),(1514,1040457421158785193),(1515,1108016365720846471),(1516,1396172512085401625),(1517,53175367061162516977590561641689399302),(1518,130857387212871),(1519,631403828117578136087961993237),(1520,1261055726500126740),(1521,9445858986604560236706),(1522,1067465824917815432),(1523,572010484828864543),(1524,7342691439533838475398),(1525,12684566576),(1526,492749102924242514252317917318),(1527,2150170653798360943369593620054020),(1528,123709488275652),(1529,1035945575865442455),(1530,1842030525804879918),(1531,114362498097297),(1532,1112492474403037348),(1533,810717757754220596),(1534,77682671397664223434285109),(1535,1387164214124494893),(1536,9371648620262064889941),(1537,991279),(1538,66526292156436),(1539,423386199433322521),(1541,15089819494548301324294),(1542,4464566977234536407060),(1543,227057674961006),(1544,9372054001961546399910),(1545,9150287705672744869909),(1546,1116958684795887703),(1547,9371648634557662142485),(1548,702645110458007573),(1549,8264843990133075779605),(1550,1824030971037630470),(1551,125909249401001),(1552,9150413815811247374385),(1553,9150598490336890331256),(1554,9150125545847710736466),(1555,47834460495897),(1556,614065413200864267834007109654),(1557,74959636504734939191738488),(1558,572010484829167638),(1559,74960374500601974533824534),(1560,633902378285727136693772812384),(1561,136347495620631),(1562,1153058958929928349),(1563,55617266184826132142129239),(1564,8523422699328428482695),(1565,1026937277165666436),(1566,3023169),(1567,1108012517094113391),(1568,115461492611737121161470074),(1569,569520123673129509918369030164),(1570,1157551013483749540),(1571,1144050652847726677),(1572,56830784619348350871507127334152060932),(1573,69823915236513983186247700),(1574,391859901389053977),(1575,1008876141962518613),(1576,1860096053350121497),(1577,572010484829167641),(1578,42207674667357888082843879668163256416),(1579,19948751938817560292696068),(1580,170429067214855),(1581,2621487),(1582,1116958684124225559),(1583,1148544913673797839),(1584,5608247095406019125272),(1585,1116976278525370391),(1586,127006881923183),(1587,136904701190297),(1588,135805055565988),(1589,4685909891720541544477),(1590,436896998315434015),(1591,314470321581096005162735452204),(1593,193520556802065),(1594,101166882300067),(1595,2150190460839210870385628521054212),(1596,127001042673703),(1598,69288037731723697135179020372218626054),(1599,2621457),(1601,1121498023382466584),(1602,136900472979496),(1603,1121497472755023900),(1604,572004987136548895),(1605,21103746043024152918170034886351994924),(1606,125909249466501),(1607,9076838540037124710535),(1608,42208019475749999322772976451391094904),(1609,92369446707228),(1610,139649252049017),(1611,11275624569),(1612,125359358943328),(1613,77077544414110445611589794),(1614,98967321780276),(1615,126455112474726),(1616,130857387548838),(1617,126459139006564),(1618,9150157083689821372469),(1619,1035951066376306729),(1620,17181925625),(1622,810742502202318983),(1623,129757070459037),(1627,140202833576093),(1630,126458870366249),(1631,126459138834473),(1633,139653412798505),(1634,15436906537),(1636,126455112310824),(1637,262463237855265752722788368388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24da3edc1131385 0x20f618c87dd9222 0x1f4412d8c890ee5 0x149c3dd425b80a2) (w 0x247e36a87729223 0x36e06d845b081d 0x2512207c29d1179 0x16442d1445b8982)) (q (w 0x22f60e387348b47 0x1fca3f4c2db0fd1 0xffc56243298652 0x24a62cb8ab68fe7) (w 0x28124a2c32715f9 0x2c64185497585aa 0x26665588a688617 0x1a02342c3250d09))) (q (q (w 0xc9c63b4681864e 0x26f616b8a08864f 0x23a24e1cb531891 0x16242114a05861e) (w 0xc3c0918493058a 0x29a616b8b649413 0x25f2539c2d912a5 0xce44e7497d9156)) (q (w 0x10c4ef8681128a 0x213c12b8ad10402 0x127c24c862506aa 0x1ce45dc885d13ae) (w 0x20d44ca8a73103a 0x25f4278858f0a0a 0x260c39043399156 0xce44ca8a730f62)))) (q (q (q (w 0x148c413433980a2 0xc3c08a84d092fb 0x277e29387bc9307 0x4f44284a7b905e) (w 0xce41438a7a9563 0x2ade2f3876a8673 0x12ac4278c590d01 0x2ee41e383370c4a)) (q (w 0x4f44ec8c4d10ba 0x2f244ca876a8957 0x19b2562c13d185a 0x1dbc10382d314fe) (w 0x29fe5628bc9027a 0x30b2562c3a90d01 0x2654539872d12b2 0x2ca6250828895fb))) (q (q (w 0x29fc57e888f0c0d 0x1daa5a9c0510672 0x179c440876f1652 0xce453f8afd16a6) (w 0x22043af4a7f80a2 0xce619c8a7f15fb 0x20ba53fc8810e35 0x14c3404b538a3e)) (q (w 0x127c4eb87cd1562 0x295c6138bb90932 0x14140ae862f0d7e 0x26e43b547cd827a) (w 0x1f4a624c7c71813 0x1f346244c4d984e 0x1c8c630872c8f9b 0xce416d87cd1893))))) (q (q (q (q (w 0x1f2c2858ab08f9b 0x1f3462489d7184e 0x1ce23e6c33905b6 0x2ac62c789130d52) (w 0x1ce2624c5e51899 0x1f342f38c49000a 0x2072002c33905b6 0x1f4c14e8b651556)) (q (w 0x17fa002c0051226 0x17fe1aa86f90d4e 0x19bc29b85350ae9 0xa746038a6302f2) (w 0x4f4616800307f2 0x11c20bccbc90ec2 0x128400183c1070e 0x1cc21c3cc2d028e))) (q (q (w 0xc344b789630a16 0xe1c06486690d4a 0xc10d83f90e66 0x51c250829d0d3e) (w 0x2f12186cc2d0282 0x4ac18687e91202 0x1a7c2508c2d18d6 0x1a7c641430d853a)) (q (w 0x2adc2d34387853a 0xa7434f830d070e 0xc3619c800502f2 0x265c0958bc50fd1) (w 0x1a9c45c842f16b2 0x175c50b86f90df6 0x225c4a984a10e8e 0x5e4186872305b6)))) (q (q (q (w 0xce410d83f9000a 0x281441d86b0800b 0x10c4ee8c87061e 0x2d9440e88350d02) (w 0x2c2c163417985ae 0x7cc14d807f0112 0x142c41382d11392 0x1afc52b81790a3e)) (q (w 0x18bc1e38499109e 0x5744eb8bb90c4a 0x2d9440e83f9027a 0xce4002891505ae) (w 0x25d428f89ae82f3 0x2ac439c882f111e 0xb5c48a87a502f2 0x1d320bcc339000a))) (q (q (w 0x147c40a84ab18aa 0x30b440b84111026 0x2244fe430d827a 0x2d9418689c900fe) (w 0x4f461682d7122a 0x1fc0448988861b 0xf0645086c0870f 0x1c641878a051076)) (q (w 0x1cbc28f88b50e62 0x17fc58644718822 0x260c0f88c43159e 0x254c35480910c9e) (w 0xb5c48a841108e2 0xe1a238c4a10996 0x245423889c90122 0x204a1c3c4cb05ae)))))) (q (q (q (q (q (w 0x1cb440a89750a3e 0x254c2d385e70f22 0xb5c0bc830d070e 0x1c6a002c339000a) (w 0x12cc58641799912 0xce643b866b061b 0x8ca1c3c2ff081d 0x309c39b424b8496)) (q (w 0x20e2238c0050fa2 0x143b987d11912 0x1f44636881a8957 0x15d6002850b8ee6) (w 0x2e6c17f8497095d 0x12ac2ba85e30fae 0x143e884710ee6 0x153c2a6894488e3))) (q (q (w 0x12be0028c468957 0x15d61f683e70021 0xc3c41d88e91921 0x1a060028c328bff) (w 0xa3c1fc8b57085d 0x1a0400287bb182a 0xc5c59688988d4b 0x1aac33f86430ee6)) (q (w 0x1eec14783f9085e 0x16cc49687570d02 0x12bc352881b0bc6 0x30a2353c00508e2) (w 0x2f6410289cf158a 0x2764312884f1446 0x20c41fc873717c2 0x164c4fa46f98eae)))) (q (q (q (w 0x80c30b8bb68df7 0xbec1808205040e 0x213418b8a230862 0x1a8434d867f0cde) (w 0x2cc309867a8c2f 0x1c5c0148027062e 0x22f434282f707ba 0x118423688d309c2)) (q (w 0x125c2968415082e 0x12c430b84ad0df2 0x24b43ab87730d4e 0x1a9440d85e30b66) (w 0xa3c3408471095e 0xfe400288310f76 0x1dcc14d8b928053 0x11a43ab830f10ce))) (q (q (w 0x11c45dc87371132 0x30540148681000a 0x308418b44ad800a 0x6ec10088990326) (w 0x1cdc45287731446 0x19bc317864302ba 0xfe421786ab0cfe 0x1d5c01486810436)) (q (w 0x206c2f185b3125a 0x1423884af095a 0x118461788d28327 0x24b434083f91852) (w 0x206c2f184710b66 0x185e00284ad095e 0x122441686fb0dd5 0x2094618851f08f2))))) (q (q (q (q (w 0x206c2f187a112ea 0x12b40c984970c2e 0x12bc23880050052 0xa6300868e800b) (w 0xa437784bf09d1 0xa640d85e31216 0x234c3778c5f1435 0xc6a0c9c5b309b6)) (q (w 0x85412b44718fba 0x29fc39c421586ce 0x118c35a87b8895b 0xfe42178b05109a) (w 0x1aac54f8c0a895f 0x4f41fc842f095e 0x2cc444f8a5689b7 0xfe460589450722))) (q (q (w 0x1892274c0e501ea 0x10c4f38ad118a2 0x20bc5d084f109d2 0x136c24c849f07f2) (w 0x149c00187bd106a 0x30b43de852d104e 0x2072256c4ad027a 0x1425684db989e)) (q (w 0x13a65398a7a895b 0x2b7414785071529 0x2bf425088810ede 0xe02274ca7309d2) (w 0x13a426d45078692 0x12b662384ad00a2 0x226c63f44db850e 0x2d5c43644e987ca)))) (q (q (q (w 0x185e5c984a3028a 0x136c3dd828f0ee6 0x13c42aa8afa89b7 0x136c143881a8d03) (w 0x32a401744ad895a 0x220460c402f8bce 0x12b4002802f182e 0x12b42f3888f00a2)) (q (w 0xbe25685e500a2 0x6b2028c0fd0ea1 0x12c44a241ad88b2 0x10bc2188205040e) (w 0x19d4427884d1446 0xa40c982f7062e 0x3a43b981450996 0x16cc496875701f6))) (q (q (w 0x96c256800507f2 0x3a601787bb051e 0x1dcc07488811071 0x178c62340e9805e) (w 0xbe01784ad01d2 0x3a618f8b690ce9 0x2cc416980531289 0x173c1fc80f5027a)) (q (w 0x154c5548af080a7 0x1d4054844c8327 0x17ac319860902f6 0x6fc0dd80491336) (w 0x19bc3218b411446 0xa8c35586250d6a 0xfe45c9842f16d2 0x128c3a1818f0436))))))) (q (q (q (q (q (q (w 0x4dc07280f51702 0x3dc01787bf0896 0x2e6c3914075800a 0x145c0844b0946) (w 0x2fec624407580ea 0x2a603a800501ee 0x179439c8c890895 0x2a400280750e46)) (q (w 0x1d45fe889280eb 0x30b448b40a9805e 0x251c07e80a91912 0xb6c04881710256) (w 0x1d400280df005e 0x128458d842e8153 0x2a43e387cb0fa6 0x254c2f081710256))) (q (q (w 0x37c1fc88930122 0xbc03a82db000a 0x14d457f85d28153 0x2a20bdc5370a66) (w 0x1d60178075112a 0x7cc4508b53104d 0x281441d82cb0d62 0x37c2088c17061e)) (q (w 0x1d448a82d7000a 0x12ac2eb40a9805e 0x2c144bf887d028e 0x3ec5ac84690d6a) (w 0xfe40618a050e32 0xf0207dcc530942 0x26f40f880fb03e6 0x2c642088c530e62)))) (q (q (q (w 0x245400280df05ae 0x315207dc02f00ea 0x306c40a830f0206 0x1406f841101f6) (w 0x1d448a80a905ae 0x314c39740fb805e 0x1fc19641039026 0x2c5439f89c90692)) (q (w 0x96c28f810284b7 0xb5c58c80a901f6 0xbc03a800501be 0x30ec5f98ace8153) (w 0x25d40b8864f03e2 0xb5c58c8a730122 0x37c01784110856 0x2a60548075000a))) (q (q (w 0x2a42f388ad00e9 0x3c43a84075805e 0x1d428540a98e62 0xa2c142865881f7) (w 0x185c25782a30207 0x4f43b984a31726 0x1fb410d88a50e6e 0xc5e03a8831005e)) (q (w 0x8442ab885b0589 0x96c185830f0bfe 0xc1c4cc430b8f42 0x1d5c2348c248783) (w 0x209428f882d0616 0x104407d831704b6 0x1e8400280df07f2 0x3ee03a881b005e))))) (q (q (q (q (w 0x70c2658029188d 0x1cdc07d80fd0eae 0xa603a800501ee 0x1f42185c2451935) (w 0x311a014c0750052 0x2294609830f196e 0x1d4017821b000a 0x1dca18bc02901f6)) (q (w 0xb1441c829b0d3e 0x1406f830f196e 0xc5c01480fb00ea 0x1aac29d82c48897) (w 0xd5403284311442 0x7c438b8acf0522 0x25d461b81c70256 0x304c49f8b5b0122))) (q (q (w 0x3ec01483170896 0x37c1fc84110856 0x1d43d0802f000a 0xa629887b0800b) (w 0x1d7a017c1310859 0x31e42eb40758a62 0x21342508963137e 0xae207dc6db10fa)) (q (w 0x3f417f891d0cca 0xc5e2cd86e70c0a 0x19bc28c82011445 0x166c59986e706aa) (w 0x164c03a842d828a 0x149464f84f1192a 0x220403a444b960e 0x12ae1b3832e889b)))) (q (q (q (w 0x14226844b0009 0x113607b815c8897 0x332a256c0fb0f8d 0x2c0c5ed44af81fe) (w 0x1b9c302867f053a 0x20dc4a244b18b36 0x4f45988161093e 0xfe407280f513f6)) (q (w 0x2134373862f0cde 0x1cc226dc59b0db6 0x328a285c72f0a42 0x301448745358a56) (w 0xf1c029453b800a 0x2134029c9fb1662 0x166c37386db0cde 0x14141fc890f0a76))) (q (q (w 0x3221e3c0050a6a 0x2e4c60686dd1606 0x32614e83f90b36 0x1db229dc52b0e9d) (w 0x18260a285ff8a56 0x247459983350f45 0x141e380910c12 0x14ac3ca46178896)) (q (w 0x1db429580048c67 0x1e0414e8c991726 0x4ac3c7464f800a 0x213437689c3122e) (w 0x132c37386db0cde 0xa74327859b0ccb 0x1e0407e80eb01fe 0x1429a85050896)))))) (q (q (q (q (q (w 0x193e30b80df078e 0x28f41aa86091665 0x914108823304ea 0x193c16a83c10476) (w 0x24430b80df0c66 0x112c0028535078e 0x57c09d802e878f 0x1b9c31788290e62)) (q (w 0xea419286db109a 0x166c36e88b3082a 0x1f2a017c91d07f2 0x149440a415f8a4a) (w 0xf1c62580048753 0x1b9c33785dd0c13 0x142cd86db109a 0x8dc17c8bc68bbb))) (q (q (w 0x118c19e8a8e846f 0x8dc19ec5b10716 0x2c4434481d50142 0x3fc07d829d1606) (w 0x112c10d83f901d6 0x181400183c709ea 0x166c36e88b30dce 0x16c62ee8505000a)) (q (w 0x1b2415589e10035 0xc8c4b38b79140e 0x1f4c2d985931936 0x166c1fc877d095a) (w 0xf1c22584f1183e 0x1bb43b544ad800a 0x16c430bc29d0bbb 0x166c373866f095a)))) (q (q (q (w 0x2ddc25844ad800a 0x13d414e83f915e2 0x32407580ff0bee 0xcf425084ec8963) (w 0x192425881d50142 0x2c4411b85ef0d12 0x13d406480eb01fe 0x22cc37386050cde)) (q (w 0xa744158b030dba 0xea41fc859b0db6 0x1400184ad02be 0x2861e3844b0436) (w 0x182407b81790e71 0x5e614e86648193 0x14142cd80a10192 0xf1c27883170896))) (q (q (w 0x182407f80eb01be 0xc2c5ef40c9800a 0x3fc06481790e3e 0x182406f80f701d6) (w 0x166c05084cb062e 0x112c2788c1f0a0a 0x1d82064c005078e 0x2fec3e98593085a)) (q (w 0x141e384f10192 0x19bc2e78c7c8193 0xa7458186dd0dce 0x21d20bcc3f90b36) (w 0x199439841d58256 0x3dc07580ff0a4a 0xa74111817901be 0x1b9c30280c902be))))) (q (q (q (q (w 0xf1c27a844b0b36 0x28600280030142 0x284002881917a9 0xba064c44b078e) (w 0x14040ee852512ea 0x14064891d066a 0xf1c05081f309ea 0x3ec60b402f8896)) (q (w 0x17a42c1830f1836 0x104c23081f30b32 0xcd41fc86dd1166 0xf1c06f859b17aa) (w 0xbc002844b0142 0x1b0c4978c1a81f7 0x27ec26d84971776 0xc8c5038b790e36))) (q (q (w 0x11840f9896b0a0a 0x3ec2c9842d0b66 0xfe436e88b30826 0x13c42cd8bd5066a) (w 0xbc22580a1078e 0x246412d40fb800a 0x37c07d817985aa 0xf1c050844b005e)) (q (w 0x205426d873081f7 0x37c07d81790a4a 0xf1c0508005005e 0xfe402940fb8896) (w 0x19bc36d884d0a0a 0x14064859b0dce 0x20320bcca7f00a7 0x5e426582af10ae)))) (q (q (q (w 0x19fc459841300a6 0xfe42cd86e70dba 0x2f5419a80fb000a 0x112c1e380a10192) (w 0x21403d832c80a7 0x13bc16a89c91632 0x2f5406480df00a6 0x14e05083c70896)) (q (w 0x3d418789c51385 0x1cc405480e5027a 0x1b9c33781f30a4a 0x37c2cd86db109a) (w 0x112c1e380a1005e 0x25d2002c00500a6 0x14017c2d51232 0x1605083c70896))) (q (q (w 0x195a029c2ff1949 0x28617c82fd0c8e 0x282054c84302b9 0x26543fb40a18b5e) (w 0x16ec01d81fa8193 0x167c27e818d04ba 0x137207dc34512aa 0xd144aa818d0076)) (q (w 0x123c59d417989e2 0x101c47e423788fa 0x1ae40ae425b821e 0xc2e251813709ae) (w 0x1c6218bc03b0851 0x16bc18f433d8cbe 0x122448d43a98636 0x9740ff43c788f2)))))))) (q (q (q (q (q (q (q (w 0x10b62248a2487f3 0x112623e848f0dd5 0x16042da8a510dd5 0x12b611d86f08897) (w 0x13c4258c1f50b71 0x1214246874889b7 0xbec180865689db 0x16be09e8b3e8b07)) (q (w 0x166c2a58bdd1481 0x25a409e887d15be 0xe122d8c13d109e 0x16c45b3460987e6) (w 0x1e4c63c88c48b63 0x2d3c15c453f8a7e 0x213c531464785fa 0x14fa327c85d0c4a))) (q (q (w 0x128409e884d10fa 0x197e3378a8c8a7f 0x189429f82870fa5 0x163c1dc87c702ba) (w 0x301409e864f0fa2 0x1a26376871a8ccb 0xa74373868f8cde 0x103a34fc7370b36)) (q (w 0x1c8a352c2fd0516 0x1a9e332869f8d3e 0xd543bb89d312c5 0x80413684c90c9a) (w 0x21d44b785cf028e 0x152c14e80030a0a 0xbdc17f833c8b9f 0x51c0a085f6867b)))) (q (q (q (w 0x241c4b9877716fa 0x1cbc2e786690cda 0x15443cd86a50cae 0x175441f85d70b5a) (w 0x128414e87330006 0x1a3c37e45ad8436 0x16b6396829d0b5a 0x1c841478be70e35)) (q (w 0x265439687230b5a 0x1a222d6c6650d4e 0xcf415a865d109e 0x17842d98723053a) (w 0x16b439c80050e52 0x310219ec6650d4e 0x16b62bb857f0b52 0x173e24288f90e19))) (q (q (w 0x23f4214870510e5 0xa4436f46658926 0x5c00d832c8d13 0xd461a8834b073e) (w 0x1afa347c04b1289 0x269a30ac0b30c2a 0x28dc3b946a7880a 0x19bc37e866d12e6)) (q (w 0x1bc62d7813d10ea 0x1bc637885b10fa1 0xcba37cc4a112ed 0xcfc2038405073e) (w 0x108c1af8367068e 0xcc237dc383070a 0x101c28c8a0103b2 0x10a401a83750b0a))))) (q (q (q (q (w 0x1bee2c786fb0846 0x25cc37e8a4d0ed5 0x4f443a866d0cde 0x2a6a382c6f1132a) (w 0x1c3625087550d3a 0x21d45b1866b1261 0x4f4382873f8942 0x14fc35a870c8e0b)) (q (w 0x1c1437889950f8e 0x1d342f185ce8de3 0x23e433247058eb2 0x1b7a332c5e30926) (w 0x1ab41488ae916ee 0x166c373867f0bee 0x1c36497801a8dbf 0x1e123c9c3f711f9))) (q (q (w 0x124c332883911f2 0xa7452e876a8ccb 0x206c2cd86e70cde 0x1bc407787050cca) (w 0x139a332c33d01be 0x10cc3878497038a 0x1b7a036c04b00da 0x4dc5a0806d0d0e)) (q (w 0x1b9c31787fd0faa 0x20042cd86db109a 0x1fdc2f184ed0ece 0x1433288030e92) (w 0x38c07980ef0de2 0x12c36f406d867a 0x324a219cb41108a 0x18bc21944e781de)))) (q (q (q (w 0x166c36d884d0dce 0x3cc273821b0e76 0x1d5c3a2875301c6 0x127c347443381de) (w 0x5843c9842f0862 0x2134373862f0a0a 0x37c09e859b0db6 0x1b421980e301e6)) (q (w 0x12c4224431867a 0xa3c4b981610d5a 0x2da4074866d0c4a 0x1dcc2518a5d1202) (w 0x10c43f6813d053a 0x1b419e80e301e6 0x2e2c025898a8863 0x1fcc432816109ae))) (q (q (w 0x4dc251804b908a 0x18bc42688b90ece 0x166c37386db0dca 0x10c43ea87fd1002) (w 0x1b419e80f3000a 0x1dd409b804a80db 0x10ac41a87f11456 0x12e31689731172)) (q (w 0x1dd4025866d0dd9 0x3cc378881d053a 0x22ac19e806d132a 0x2de4353404b80da) (w 0x1e042788bb112ce 0x143e1833d01be 0x12c3e886f10fa6 0x269c5bd878080db)))))) (q (q (q (q (q (w 0x1f0c036847d091e 0x1f4437887d3000a 0x22ac3e9406d8096 0x1b6025806d0de2) (w 0x51c14782850c99 0x19fc43a831912de 0xffc21741478cde 0x294c10e820c867b)) (q (w 0x40417f8a1f0566 0x17ac2f786190c92 0x1b6c43e86050006 0x1b9c337896f053a) (w 0x1864080421d8b36 0x1a7a080c0030bd6 0x256439f43ff80da 0xffc4ca872d0e46))) (q (q (w 0x25ba218c06d0e72 0x22ac21842038406 0xa4438343ff87fe 0xf640344431851e) (w 0x1cea1b6c36d0a3a 0x213443e8a4d11e6 0x166c37386050db6 0x10cc47987588867)) (q (w 0x10ce2cd86e70c0a 0x1dca273c29d1721 0x139c35586fd149a 0x20e446c84e785fe) (w 0xffc06f81170866 0x1d9228ec2df0436 0xcfc00b45ef90ee 0x17bc109807b06da)))) (q (q (q (w 0x166c373866f17a2 0x16142bd84dd090a 0xffc0aa8405080e 0x236414886d486db) (w 0x71c0e187170ee6 0x5b40428c2a838f 0x554203836d038e 0xffc16f821b0a3a)) (q (w 0x20e42738756838f 0xdb606f81170866 0x10c07c80e70439 0x21dc3b2873b0eea) (w 0x166c21986e70cde 0x8760ac8505000a 0x1fbc3ab8077123d 0x101c39281c3043a))) (q (q (w 0x55426e816f02e2 0x1de1ff81c706da 0x5140e3c86916cd 0x1f4c3b0821d8966) (w 0x1de03b836d8fa2 0xa74273c2ff01b1 0x45c21987570a3b 0x55a219c12b01be)) (q (w 0x10cc0aa84070856 0xf3c00b415787fe 0x19464743ad875a 0x5542bd858502ae) (w 0xdb403b83ff0866 0x2d2407c814680ef 0x21d40a0860505fe 0xac0a340f98cde))))) (q (q (q (q (w 0x181414e8b490566 0x50633788750282 0x50417b85ad0b8d 0x80407c874d0926) (w 0xc282896f0bd2 0x1b6c43e881d0cde 0x1f1c40d859b0dce 0x213c30b407780ee)) (q (w 0x1ec4147831f0cea 0x1dc4ca87c718ce 0x8743b3407787fe 0x1403b88011006) (w 0x50645f853c81f3 0x1dc3fb899501f1 0x42c2114077800a 0x51e202842081f3))) (q (q (w 0x3bc370415788fa 0xf1210ec29d027a 0x162a1b6c84f109a 0x76c0ee839f080a) (w 0xa940638b9883b7 0xa9632e8bbe818f 0x10821e2c23b1361 0x19bc2ee44338b02)) (q (w 0x19bc30b453d8dce 0xf9c27045ad8dce 0x17be06581268bbb 0xee230cc3ed09c1) (w 0xe7c19846498aee 0x121432485c68ccb 0x186e30d8be08c93 0x15ec347ca510de9)))) (q (q (q (w 0x317a34fc4850aee 0x160c18d46a7897e 0x1b5623584d88d57 0xa063558281063d) (w 0x51443585391261 0x1aae35a88648a73 0x2341c246df86da 0x118421985c68dc3)) (q (w 0x166c37288b909a6 0x8da219c4a1068a 0x327c2e384f116f2 0x14c464a85250b66) (w 0x21fc219887f160e 0xe02219c029160e 0xdb43af46f186c2 0x1b561f086d48e0b))) (q (q (w 0x632038c07101d9 0x3b61a28b7117a2 0x2cea383c1170851 0x134a392c3ef07d2) (w 0x67239dc49908ca 0x11845e88b2b16e2 0xd1437288b909a6 0x2ec23b2cb070b36)) (q (w 0xcc215ec58b057a 0xaf42038405002e 0x13f45bc8c8d0b76 0x164c5c383ff12ce) (w 0x327c1a285b309e2 0x16643b285250bd2 0x325c58384cb0866 0x18f6278863c857b))))))) (q (q (q (q (q (q (w 0x1d615e84a300e9 0x135c26984651449 0xc6c62d8582857b 0xd141c744658caa) (w 0x1d961f48b36871f 0x1e4e32a8b770635 0x2d523cac6d508c9 0x1cec3ca479b827a)) (q (w 0x1e8e1a2837e8e77 0xe023dcc3ff0e61 0x24411c83450956 0x14843b644ab89b6) (w 0x12641d087928f7f 0xf2c26b8abb093e 0xe040ab867f1172 0x300c37386e507ba))) (q (q (w 0x166c048838f068a 0x1d43e588290a6a 0x101c07c47938006 0xe0c1c28367065a) (w 0xe3c319809117a2 0x135c26983dd08c2 0x166c37288b900ea 0x2e1c0eb84aa81f3)) (q (w 0x3e425185ff071f 0x14943dc879300ea 0x14942d787ca81f3 0x1b607c815900da) (w 0x84411982930395 0x24449f8a090782 0x3a207cc11d05aa 0x2da435a84d70ad6)))) (q (q (q (w 0x3e4487852b15c2 0x1d426585350c66 0x3e6292873081d3 0x1ad40ae895f09a5) (w 0x1a2c09e8b690c4a 0x16144ba80f90a4a 0x7cc1a2895503ba 0x7cc5c3807501d2)) (q (w 0x1b6036807501d2 0xcc203ac5250ea1 0x7744aa40e98022 0x19fc3ef423383ae) (w 0xffa1e0c59b0dce 0xe3e5c3838f03e6 0x327a255c8e50e71 0x100443846338a4a))) (q (q (w 0x1a2e0e287348803 0xe123c9cbad1655 0x7d435e807f13ca 0x2cac3c98157080e) (w 0x20542428535068a 0x1f3603686330a4a 0x2eca3eac06d1931 0x17223ebc5850af6)) (q (w 0xb5458c47dd876a 0x1f5c1a386d90d82 0x1fa60aa84dd080e 0x280c49582c1045d) (w 0xe0c26483e70ace 0xd9c109807f0fae 0x47408881250d82 0xbac0ed47e98fd2))))) (q (q (q (q (w 0x1f5c19f86d903b2 0x13742bd85810b0a 0xedc29d41db82aa 0x37c08b8781053a) (w 0x1f341ff8b0703b6 0x37c60242eb8faa 0xbac58387e903b6 0x166a0edc7cd0faa)) (q (w 0x16f412c42eb8b5a 0x316062810084b3 0x10ca080c275045d 0xffc0bc80ed0b76) (w 0xe3c278834509fa 0xa2076c1db0f9a 0x76c3e6838f00da 0x27941b3837a8053))) (q (q (w 0x2cac0ab81110662 0x7dc014848503f6 0x13f41c7854501da 0x13c45c3834503ae) (w 0x2102014c7cd03b6 0x17dc140406d85fe 0x13442df842281db 0x47416c897b0af6)) (q (w 0x50617f814082f3 0x76e17f804d0ebd 0x14e20fdc54b1529 0x12f421c42818966) (w 0xede25384d4871f 0x85a0a0c28f0281 0x10ce28a851300ce 0x61229cc5e30cb5)))) (q (q (q (w 0x171c06982ef034a 0x16d459582b081a7 0x200429dc40508f2 0xc7c61e856c8b03) (w 0x1c44404854d0522 0x26142cf859111c2 0x16b62e1854107ba 0x1bd22e1c52b100d)) (q (w 0x1a2232dc5b5072e 0x11e42da85c705ee 0x92612481848db3 0x68418982bf02e1) (w 0xac459e82ef0a02 0x15e41b983770b8e 0x29c069843d0876 0x13842da83970812))) (q (q (w 0x34e23c84e50386 0x13841f985250e29 0xfcc36c871113de 0x686002847909c2) (w 0x72215fc3f30b59 0x203c05385c7034a 0x13942da83f3057e 0x684002847909c2)) (q (w 0xafc069880e814f 0x68400284e10b6a 0xc4a053c479014e 0x171c1f981c91122) (w 0x16d423c8397167a 0x25d429887ac81a7 0x34c3c481c90626 0x139422f82ef034a)))))) (q (q (q (q (q (w 0xac405383f30a76 0x171c2708397167a 0x1c3a069c5b508f2 0x167c2c082f70d12) (w 0x16d42e380d30af6 0x11e427083f30a76 0x6412440a7814e 0x1f0c00287c481a7)) (q (w 0xa400286988343 0x9261ae8438834b 0x922158c4bb0bb9 0x2b5419842498976) (w 0x2a1c002891a857f 0xdce2c284388627 0x1dea1bbc50118d2 0xcb45f8453b8b2a))) (q (q (w 0x246c00b801b073e 0x29a2c0c3f1145e 0x16541c745ad896e 0x1a262bb8a26871f) (w 0x131a34cc00b029d 0x1b6621d843f08aa 0x1bd6252854f0bad 0x3d40b180270835)) (q (w 0x1adc45986bf0c5e 0x15541b48b348ef7 0x584011815c8f9b 0x6fc5cb8a228047) (w 0x2ef2022c0450092 0x12f43f547d58092 0x11c53647d78b2a 0x1fa657c815d02c6)))) (q (q (q (w 0x172c2e485b30bd1 0x140401a822e8fd7 0x163c50e47f383ea 0x11c0138328901b) (w 0x5740b1841b082a 0x166c59c8a6a808f 0x1242394329943e 0xb4c01181610546)) (q (w 0x28c43178329059e 0x1262cd86e70cde 0x10e2151c88b14a5 0x132194c57d0b12) (w 0xa43fb447385fe 0x77428c457d800a 0x1e342cb836303b2 0x1f1401481a08f1b))) (q (q (w 0x9c404582989033 0x75c00a823d045a 0x1de416d824303b2 0x1e8438f85050a4e) (w 0x26142f08c10845b 0x163c12181dd03b2 0x8b63d0822d0f32 0x1e32138c4bd0a75)) (q (w 0x540078019034a 0x122c22e453b8f32 0x3ac07f800888bb 0x149429d4009853a) (w 0xb7a116c22d01ff 0x1f3a29dc16f0f1e 0x149435e40eb81d6 0x3c07f87ee8e3f))))) (q (q (q (q (w 0xa6207fc0150032 0xa661188c75011e 0x1e2400285610d65 0x19ca3e7c9550f1f) (w 0x16943d282d703a6 0x5400c800f050e 0x8f414c41d381fe 0x76612181d903ae)) (q (w 0x1f3a11ec3ff0f19 0x75c00a800f0032 0x74c3c641d783ba 0x56407f858f047a) (w 0x147c11e879883a7 0x8b40ac82330d2e 0x5407f81d905ae 0x1d720eec019001e))) (q (q (w 0x1b240ee87891372 0x3c00c81d905ae 0x76607f822d002a 0x19cc29381d30f31) (w 0x54007801903b2 0x121c21441d3845a 0x1e2c0d384ea83b3 0x75c34f83b883bb)) (q (w 0x1e3c0e987910bce 0x179c00a8019001e 0x3e07f81d30f22 0x292a00ac597116d) (w 0xfcc1bd40ff890e 0x75e2f0856083a7 0xcbc196808f0701 0x1b3c1478673001e)))) (q (q (q (w 0xb3a11ecc7f063e 0x162c14d843f0256 0x3c198832f0666 0x19d442785b30b2a) (w 0x74c367423d847a 0x21a433a831f0522 0x1ac4007832f065a 0x10fc09584c7047a)) (q (w 0xe6411e8331065e 0x74e24b800f073a 0x16442cb871f0fdd 0x10e20e9c1d3047b) (w 0x3c198832f047a 0x9e42af41d383a6 0xc4a11ec5190a26 0xe541cc824383a6))) (q (q (w 0x1f0214cc00f073a 0x7414e8141031a 0xccc14c84210926 0x86c1578331065a) (w 0x3c1ce83950732 0x4c609886ac803b 0x3c198832d0841 0xe0404783f48533)) (q (w 0xcbc196869f86f6 0x19cc00783950732 0x2441c046cf803a 0x10943678487024e) (w 0xabc198832f065a 0x3c14c801d0ce6 0xe641ce81d30626 0x1a7a00ec00f072a))))))))) (q (q (q (q (q (q (q (q (w 0xe64197832d14d2 0x74364800f072a 0x740d287ee803b 0xe641ce81d3150e) (w 0x2b4200ec00f072a 0x1bac35e81a58b1e 0x7433985310a4e 0xe64197839d0666)) (q (w 0x2dca00ec00f072a 0x12dc5b941d38976 0xe562f180a68533 0x1f7234fc8330cad) (w 0x1092367c57f0766 0x214359471f8236 0x3f449346b380f6 0x88e45989070446))) (q (q (w 0x6c3aec0110039 0x25f23c4c3ed13ca 0xd7c53d478b94ea 0x1e3e23b848314aa) (w 0x108a3c8c35f15ad 0x5e444747cf9746 0x1f762bd85a482f3 0x5e63e981791005)) (q (w 0x209c16b895316a5 0x19f435f873a9057 0x1bcc0ae862d0c5e 0x1f4c0f9882a8e77) (w 0x3b4082482b9072 0x189406389e70046 0x128c5b4861b0cea 0x3b609a87f1106a)))) (q (q (q (w 0x3b44088bab15c9 0x1ef40bc87391006 0x3b63ba87d30582 0x20e42938953105d) (w 0x20e441580ed0f7a 0x15ec3c58ba081db 0x1e3c1bd41798f7a 0x209c47c834509be)) (q (w 0xb040bc859f0a5a 0x1dfc2d241798f7a 0x3b440e87bd02f2 0x200c41c87d31056) (w 0x23e401f81fc81db 0x67459541798852 0x5e401d81fd068a 0x19dc4a187bc82f3))) (q (q (w 0xbfc0ef82b9120e 0x124c39c875901de 0xc5e01f831689bf 0x5e20cec3450339) (w 0x2da26fc2af09be 0x29d205bc0c107a2 0x18f4417419d833a 0x7f40fc825d13be)) (q (w 0x1f7c3ac41fd855e 0x1bb442786750926 0x109420188110eea 0x7f408d803f062e) (w 0x1d6208dc4df053a 0x23845a2814509ce 0x1dd4354829d0af6 0x10920fec11b1072))))) (q (q (q (q (w 0xfe201803f0076 0x3cc31286ad1681 0xdb4480804301c6 0xc5c12d86b10c36) (w 0x124c10d87f10946 0x38e2f3881d0e72 0x1f8418bc51f104d 0xf5c11d855e87a3)) (q (w 0xdbc12b84c903fe 0x2e145c483d1105e 0x100c01f825b0d62 0xabc071881111c2) (w 0x32a42e3403f8926 0x1584408824705ee 0x20e42498739007e 0xfe3ba81fd0236))) (q (q (w 0x77c17f89350571 0x1ce401f875901de 0xfe40180ed03fa 0x53a071c5db0875) (w 0x11041be80cb00ae 0x11dc3698a55150a 0x3b620187a5118e 0x57208dc59b007d)) (q (w 0x12aa0fecb171502 0x2eac06f81df11be 0x37c46f41ff9006 0x1ac41b281fc848f) (w 0x207412387d30222 0x22e40ff815901da 0x1b9c372862f0c0a 0x1f841a281df0236)))) (q (q (q (w 0x200c5d5803b01be 0x113c1e9835081db 0x165c2018987087e 0x144c1eb84388237) (w 0xf5c21d41fd8b2e 0x323c56841ff87aa 0x165c1b489ec848f 0x9f613e855e87a3)) (q (w 0x3b60768785007d 0x200a1e9c40715b1 0xfc07688110052 0x3b625b8006807f) (w 0x108a255c3470e3d 0x161428044df88fe 0x762273c34514ea 0x44421141d9822e))) (q (q (w 0x188435b45db880e 0x242440646218d7e 0x1eaa31ec4f11742 0x2c4c0ba8423006a) (w 0x7660e1848703b2 0x1f12376c14b087d 0xfd238fc36307fe 0xd74008477f879a)) (q (w 0x26cc12046d38da6 0x165c60f88b70d92 0x57c2788323179a 0xafa0afc781193a) (w 0x7f41e7806301ae 0x13c412b823d03fe 0x35e1b18591164a 0x8f41c983cf0f21)))))) (q (q (q (q (q (w 0x15ac18f42bf8a26 0x21a4530867509ae 0x10e446184970256 0xd8c06b82bf0b0a) (w 0x1f4c3e885910efa 0x87c2b58a9481af 0x35c3a3899d0647 0xa1c2f387d30f8e)) (q (w 0x57c3e885910b3e 0xebc4d340d78342 0x1f4a0d0c44f079a 0x1a44264829103f6) (w 0x158404782290e12 0x1e9a0fdc36311e2 0x26143e588930a4e 0xe5c245809a8ac3))) (q (q (w 0xe5e2f385608137 0x1b22245c11302d9 0x1b222b0c14d0296 0x1614203824700ca) (w 0x1afc33f8c7e80cb 0xf741f484d50e12 0x11f44d3835f0706 0x194049842308c2)) (q (w 0x319c2c785a502d6 0x1d842b087c50946 0x220c032c3970f8e 0x2f441d783848ac3) (w 0xcac1ea89a7069a 0x15842c28405048e 0xe5c3e385a502d6 0x1960328c670b1e)))) (q (q (q (w 0x1d821a6ca6109a9 0x2da4355456197ce 0x1aae0958ba68d23 0x29f206bc41101ad) (w 0x26543e287c70d56 0x1f0c14387d307fe 0x1d840f186ab81ae 0x7820f1c7a7051e)) (q (w 0x1f1c3a381e1851e 0x1e9c14387d3072e 0x15843e346c983c6 0xa3c14387d3072e) (w 0x29f40b38064872f 0x78c36483970f8a 0x1963d380d70f86 0x1f1c3a381e10f4d))) (q (q (w 0x1f4c0328b6512a6 0x9741174065850e 0xe7465782130a92 0x23dc26380cb0bde) (w 0xe040d083cd068e 0x1aac0fd838304fe 0x1f2c38f8a9d14fa 0x6e43be84f50a3e)) (q (w 0x21a433a831b05ee 0x1f4c3b081350952 0x1f1c3548723050e 0x1f0c03285910772) (w 0x1b4c1c041a181ae 0x23c3e4834502ae 0x19d463f87090342 0x1d8409a84a910d2))))) (q (q (q (q (w 0xee435487c70e46 0x1f4c3be85910372 0x35c03287c3050e 0x19414087c480cb) (w 0x1963b082870fa6 0x1a8a06bc00b024d 0xf9455941a187ee 0x115c2c541e19342)) (q (w 0x33e06580cf087a 0x114408d80d50b15 0x100c0678423084a 0x7f206ac4f10b2e) (w 0x100c21c411b86d2 0x57e0af881883c7 0xf3c1e588611095 0x78e2c881e283f7))) (q (q (w 0x1960af80650fa1 0x71a0afc3e509a9 0x15bc2e941c7826a 0xd14369837a83fb) (w 0x1b4c21d43978372 0x13c413c8518873b 0xab42af859706c6 0x114653c8380855b)) (q (w 0x2c2222bc4bd0a71 0x12a40e344c7810e 0x14e61c98762838f 0x297a2b0ca8311cd) (w 0xd1448646a386de 0x1b2608b89208d57 0xcba384c5970879 0x78c5c282f30196)))) (q (q (q (w 0x35e00980d685e7 0x1c7e2108be908bd 0x255a024c2510091 0x16cc2ef825f04f6) (w 0x2d2c17988f684bf 0x70404e42f38806 0x26a04ec0bb017e 0x26e0e1800d0226)) (q (w 0x190205fc4f1183d 0x8a4115851906ea 0x11421bac58f09e2 0x53a228c1cf06c6) (w 0x10e450785df8816 0x23d2391c595097a 0x1a4e34980f3004a 0x4b609681331335))) (q (q (w 0x1d1e0e284870f2d 0xe2e23a838b08dd 0x11be28085b90659 0x7223ac62f13d1) (w 0x2602237c46f03ee 0x12cc54a45b98812 0x43408f801c8967 0x1ca4002872a821b)) (q (w 0x1eb400287ae823f 0x2004002880e8ec3 0x108423f80d68ec7 0xe0206bc405084a) (w 0x97a3bec32f065a 0x12141e347818bc6 0x1e2e2c8897a878f 0xe5231ec5050c79))))))) (q (q (q (q (q (q (w 0x7043ed43958972 0x186624186188f1f 0x19223c8c5e71749 0x102414c46498bce) (w 0x1bb620586ec8533 0x16020fdc4c303f5 0xe945d4458187d6 0x1a4625186908f2f)) (q (w 0xafa192c3250a19 0xc00442bf8b1e 0x2e413980a48013 0x1efc3b740a58182) (w 0x14362c8888884e7 0x1fe23c0c4bd0f01 0x4e460547a7800a 0x14023d5c16302c2))) (q (q (w 0x53436147bf8692 0xb9c16747c38296 0x12f42f184e485cf 0x68e08781a28f8b) (w 0x2aea3e3ca591359 0xa43fd43f187e2 0x27dc2c047c9800a 0x16060e2848d09d6)) (q (w 0x1fec5f883510a69 0x1cd23e8c7c91012 0x20243e88735896e 0x1f4624681c50f92) (w 0x14404848d0e69 0xfac1f84735838a 0x20b41de853487e3 0x13ac25d8abb0bce)))) (q (q (q (w 0x123439a83f109c6 0xfc60028809038a 0x1f441f584bb09c5 0x12342c085e7105a) (w 0x1d1a1f5c3f1038a 0x2024014882d0bce 0xfae1f887fb07d6 0x55417b80df08e1)) (q (w 0xe5422a85c7105e 0x139455d84970b6a 0x1d6c3e5848d0c02 0x1fec3e4882d0bce) (w 0x19220aac809000a 0xe240aa8791034e 0x1fec3e4882d0bce 0x1c0a0aac809000a))) (q (q (w 0x55427581a71952 0x1f24416848d0bce 0x1fec41687911012 0x55640480050f92) (w 0x12ec55d838903b9 0x1e645f882f311ee 0x5542f385ad091a 0x125c544831e834f)) (q (w 0x179c1d884e10522 0xac61588aba83bb 0x234c2d4882f03ba 0x20ba0eec7030b96) (w 0x125c25e80f708e2 0x123419084e10e62 0x1f2c17b81550bce 0x69e0d387fb061e))))) (q (q (q (q (w 0x12340d383ed0561 0x7740aa85e70b5a 0x1c5424685e70b5a 0x20b20aac15507d6) (w 0x1c541488155143e 0x1abc5ba415587d6 0x7761148382834f 0x54a158c403118d)) (q (w 0xf4018838106c6 0xf60658c390252 0x122a094c2f701b1 0x11743694087810e) (w 0x101423b8b2a82a7 0xd045f284fc8643 0x17ec5e782bc8713 0x223215ec1051336))) (q (q (w 0x72a1f5c40508ee 0x53413543f1816a 0x115609a876e84d7 0x2b2a1b0c3610705) (w 0x17b4167445d86ce 0x140a23bc84f109a 0x2345f6448b8762 0x160621d84eb86ca)) (q (w 0x5e621081791759 0x36e06d86d70b15 0x18322c5c2011421 0xdce2cb836306e6) (w 0x1b4a22dc14f08b5 0x94415d45ed873e 0x248c3f18b8b09ae 0x22e418d867104d2)))) (q (q (q (w 0x1b6c372867f10fa 0x2a1a134ca1f0dce 0x18061d882bb8796 0x192623c8489150d) (w 0x12e625c84bf150d 0x5a25fc51f100d 0x1e9a0e9c29903a6 0x21b406c42998052)) (q (w 0x1f0239acb630942 0x130c51f4747879a 0x1e460a686a28eb7 0x6323d3c1211105) (w 0xd1453a89550076 0x1f064dd849a831b 0x1f2e2cf85911011 0x154c1048a5304dd))) (q (q (w 0x1304003426f91b6 0x120c46e45538b2a 0x9ae135801c8907 0x2fba3e8cb0113e2) (w 0xfec01383a30272 0x57426c816307fa 0x3c44e88b5d13b6 0x22cc373862f08d2)) (q (w 0x166c37288b90dba 0xff61e184d887f7 0xf6a3e9caa30fd1 0x200a1edc35d0976) (w 0x1d223edc811000a 0x1fea3f4c74b000a 0x20223f8c809000a 0x15f440247c98f92)))))) (q (q (q (q (q (w 0x206614c88068afb 0x157e2af823b1685 0xeea415c2f9108d 0x179c2d64833881a) (w 0xd3e1a78010906f 0x20ee1ff85e71009 0xea241fc0051009 0x68c00e4843954a)) (q (w 0xd1c00e484796de 0x73c0a6816b0702 0x2b4a42dca7d06c6 0x161421c843f02d6) (w 0x21862c7897106c6 0x1c82433c2af05b9 0x124c47b486d8a5a 0x21ce1b182be90e3))) (q (q (w 0x230a43fc04d0ed1 0x319c39c48818b0a 0x9e402c8b9e9107 0x22262788257034a) (w 0x1dd2445c0051021 0x218c2e448919372 0xbdc44bc46107ba 0x1afc42484d309ae)) (q (w 0x1134313862f120e 0x230c21c812b092e 0x163c439857f0b0a 0x278c03283630822) (w 0x220e4cf88831116 0x6d244ccae50f79 0x29543ac82f70902 0xf3401c806d1082)))) (q (q (q (w 0x2b545af829d03ca 0x5a40b580650a72 0x1ce416c887902ce 0x10e44ca881d1132) (w 0x254c4b885851186 0x163c41388830f7a 0x5a644583630856 0x28441ba8211173d)) (q (w 0x5a431e85a51146 0x5a62c7888b06c6 0x84c1178a030991 0x113c47b871d0efa) (w 0xe0c1a383cd14aa 0x163c3d28b5f0e4e 0x5a44018a9d007e 0x113c52a463d86c6))) (q (q (w 0x1c741eb84230126 0x22411486b10992 0x100c1b1863d00fe 0x200c2c785a5153a) (w 0xffc408422982d2 0x163c4f186a90452 0xfc5c388271326 0xb220b4c1691006)) (q (w 0xb72114c2a90222 0x18f65e88429024a 0xcf20a0c29d0281 0xbdc333433d8932) (w 0xeb41c14667827a 0xe043d2c4c90d63 0xd9c03f82131083 0x48400e4879908e))))) (q (q (q (q (w 0x187a441c87104b6 0x1b449b802b01ce 0x187e4a680d9009e 0xb3c2a5866b0ce1) (w 0xdbc09584c90e36 0x1c6444186a31712 0x75c0b4863105fe 0x163c1ff872b0806)) (q (w 0xb5c032829d0e52 0xee439641d785b6 0x254c2c782db03ae 0x1044633811e83af) (w 0x2bcc4b7463183ae 0x1afc33f866f063e 0x13c004488b89b2 0x21d44b782b70013))) (q (q (w 0x226614e866f0c0a 0x18c244dc2fd18dd 0x19ac43a450d8a1a 0x10fc24b812b0bae) (w 0x22862a5889f8872 0x84400a8a3d0b0a 0xd8c35783090622 0x6cc22c8b4c802b)) (q (w 0x98401e83cd0762 0x1724461843910c6 0x54439857f0b0a 0x194208858f06c6) (w 0x1c6414381690a1a 0x8b423081d708d2 0xea200ac4f50c62 0x8044b7884f0cea)))) (q (q (q (w 0xefc1b4865504ae 0x543978b25055a 0xc2338463050e 0x1434032863103ae) (w 0x265439640158e66 0xb3200ac015007b 0x2614e82cf0012 0x13042dc82f104cd)) (q (w 0x221c1d98b1e84cf 0x326c1338b4d0a86 0x13c4318858f0d02 0xaac1dd4267817e) (w 0x50c25742ab8b6e 0x226443a82b3056e 0xa74001866f0c0a 0x1bf40fe841285e3))) (q (q (w 0x98c2a582f10d42 0xaac120824d0a2a 0xcd453c80c30816 0x150c4b58b1f03be) (w 0x1434032842b0b1e 0x13c400a873303ae 0x5a405f8631030e 0x1cb20fec22d04ce)) (q (w 0x1bf441b85d712ca 0x15642a582f1169a 0x904126851504c6 0x1b04061840b0556) (w 0x75c2c781df03ea 0x13c439980650856 0x5a405f8631030e 0x2842178c22d04ce)))))))) (q (q (q (q (q (q (w 0x2fc20582ab0482 0x93408085148557 0x2c9439641018482 0x1abc2e987030a96) (w 0x1bf420987190ade 0x19a433788b30446 0x16dc608820112de 0x1b0401a8101048a)) (q (w 0xbc432083350556 0x2fc133816903fa 0x18c42c784f1030e 0x143403281d7045a) (w 0x22842644035802a 0x24a2080c58f06c6 0x21d44b7812b0402 0x10fc006869883fb))) (q (q (w 0x21cc0478585159e 0xa1c27486ff06c6 0x75c208858f006a 0x18c44ca872d002a) (w 0x20fc3fb400d98ce 0x10cc4f98888802b 0x19201ac4f10b1e 0x185c03241d792f6)) (q (w 0x1bf2111c58f12f6 0x88a120c7b112c2 0x23b43d842238c46 0x19414d860a84cf) (w 0x4ac3e18875059e 0x2efc48389a485e3 0x25ec032829d051e 0x444c343098b1e)))) (q (q (q (w 0x2d0c24b8543000e 0xda42a5823b0bae 0x13c412b85151822 0x1fdc07583091026) (w 0x26ac100820516c2 0xbf44b782030e9a 0x25ec03282ff05f2 0x88c402826705e2)) (q (w 0xc2c782f70482 0x1ec41478169102e 0x2eec2a18b1e840b 0xda40038987069e) (w 0x19412c81fd05e2 0x13c42c7878b0b3e 0x80461f85d68447 0x163c4bd80768483))) (q (q (w 0x125c120896e84cf 0x20143c5822300ca 0x5a42c784f104ce 0xc6433a887d109e) (w 0x27ac3d88205051e 0x8b400682870f62 0x6c121403d807a 0x12242428011002e)) (q (w 0xf64ca803c840b 0x254c430808d16bd 0x88e01e84cb001a 0x1c9c2c2816b087d) (w 0x5ae2c7897106c6 0x2852120c40509bd 0x4ac4b442439402 0x25c2133c43f0992))))) (q (q (q (q (w 0xc2609582f19102 0x732188c78b00c9 0x340b48721051e 0x1cbc01e8b250a96) (w 0x25ec2af41cd850e 0xc4a1a7c4f10b1e 0x22241ea896701f6 0x163c2788b251146)) (q (w 0x1db207dc03d001a 0xf40b483b397ce 0x25ec07d87b3051e 0x3414381cd0b1e) (w 0x2fdc3a384388777 0xd8c0b588610b0a 0x254c1dd880712e2 0x342c7897b01f6))) (q (q (w 0x734143803d0996 0x19d4184886881f7 0x5a43b684a9063e 0x1ecc147803d050e) (w 0xecc4034309801a 0x343d9828f0612 0xc2601e828702d2 0x24920c6c4050319)) (q (w 0x16d406d84cb098a 0x26141cd834f0b76 0x3ec278897b031a 0x340e682870b1e) (w 0xece01e8309164a 0xdc0d9806d0fd1 0xcc43df803b03be 0x36c2dd83b3081a)))) (q (q (q (w 0x6342da834f04b2 0x25ec1b38065053a 0x8b42c789851112 0xe6c0e68287001a) (w 0xc2459284f101f6 0x3418488a3007a 0x36e2f0825e806f 0x21b207dc4930e95)) (q (w 0x1eba0c6c037001a 0x14b401b41cd8a5a 0x5c1e7832a84b3 0x211c2c2833f0df6) (w 0x2d1438381170482 0x9060c6803d0926 0x21f42fb87e30d3d 0x79c0738675009e))) (q (q (w 0xc6c4a680d903d2 0x1b617f806d08e2 0x9643db82410e82 0x17840b4800d0006) (w 0x25ec032829d130a 0x128401b858f031a 0x26142f08169007a 0x39c42d81cc81cf)) (q (w 0x169401b800d031a 0x22c443a40e78b1e 0x5b417b812b0566 0xa740e0808d012e) (w 0x1d8204bc4810b6a 0xf426588610a5a 0x169416e80e7006e 0x636157800d0b1e)))))) (q (q (q (q (q (w 0x2a2c1d087fd18dd 0xc0e68313000a 0x4456741cd9246 0xbe40e6836302d6) (w 0x241c37e8bff12ba 0x4ac43a86690cde 0x13d401e809702da 0x5a401b829d01ce)) (q (w 0x7040468765050e 0x163c2d282dd031a 0x2fb204bc2af001a 0x2340b3851706ce) (w 0x10e424081ac82db 0x16145678b3b0072 0x25c41b1816b0446 0x5b404b81e50ec2))) (q (q (w 0xdc27a822d0382 0x634046876501ce 0x342c785a505ba 0x76c3a04039855e) (w 0xa1c0b4800d007a 0xe601b852d0072 0xe40328a7310d9 0x5a2006c00d006e)) (q (w 0xbc40958287157a 0x25c42c28439092e 0xde2c7836313c6 0x2984269889709ad) (w 0x179c18780370f62 0x228c1438169130a 0x125c178812b0afe 0x278c4b885850872)))) (q (q (q (w 0x1d0201bc58f06c6 0x2af43d887ad154e 0x4ac21c8497006e 0x25c41b182f10b0a) (w 0x179c2c789e3001a 0xde1438169130a 0x2a6c01cca610d39 0xf6250813d0eaa)) (q (w 0xaa44194097801a 0x1564189801d0b6a 0x323401a8967042a 0xa1c4f184f1164a) (w 0x26142f38037002a 0xd404b8ae4806b 0x5a401b8761002a 0x278c00685e7050e))) (q (q (w 0x22244064035930a 0x25e2ba8ad4806f 0x39e1478201131d 0x3a201ac03500c9) (w 0x3a61f683e713ca 0x6941af848f0021 0x10142c289e30662 0xe020b5c00f080e)) (q (w 0x19920b6c3671402 0x5b40b540118022 0x5ae2c78585083a 0x636212800f11a1) (w 0x5420d6c00f065d 0x114c2fe800d02b2 0x63419f81ad0036 0x22141af836306ce))))) (q (q (q (w 0xd144f5415182d6 0xf4c4f187b1031b 0x4f41788804839b 0x159433841db8256) (w 0x80437e84d5131e 0x5a4264866f14c2 0x6c52783d704ce 0x4ac24b844f0ebe)) (q (w 0x2b943d782f1153a 0x11842c789e3001a 0x7961e98345067e 0x5a20f3c53f0df1) (w 0x79e0f381e98bc2 0x261400681cd03ca 0x7360a8816b08c2 0x11844c281e70019))) (q (w 0x13243588b5e83cb 0x2a745c48057089e 0x2b943d7867305e2 0x278c00688ab006e) (w 0x5ac0f2858f110a 0xd44ca81cd02a2 0x3780ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,712789),(3,1108007568822427798),(4,93694924242949546480697365),(6,16711999512),(7,163),(8,8043730788922128744582),(10,123159665344608),(11,119860593524871),(13,119860593524883),(14,9798992004),(17,153933305790469),(20,14295179351),(23,125906229469337),(26,136904701542452),(27,1121523315640115252),(28,4685972947613486817302),(30,69825498636313),(31,139649050722388),(32,59243416400319521383055493),(34,3468379716069084962823),(35,6896712543703496560642099014475796),(36,36573917050357272759443478),(37,8523206493555462152217),(38,572010483016966175),(40,8486204891529061244949),(41,9150157083689821315101),(47,13825794191),(50,1474612),(54,314468810239372055039250415645),(55,1261055727171215367),(56,1261030437598470149),(57,1261030437329993745),(58,126454307168284),(59,1144041311025496151),(67,720662262310944901),(73,117112082899092),(75,123709689479301),(77,1013422626637553797),(78,4219246330294658315468693994274948),(80,14905541226990418763829),(81,4422080338314117699579800034803847),(82,62871743399174749788635270),(83,140752589668571),(84,3468379737509561810964),(85,135805055705252),(91,7637744768020833730696),(95,127008962355369),(98,25388475337674377253666820),(99,423355409080950803),(100,1121523315036127316),(103,74357276821027540949966995),(105,10940022939),(106,571997517233660919837176782980),(107,8080633278769633886343),(108,4026941462),(109,9408961009153916764322),(110,1031448024155627655),(112,17614157431096058850378155918396276740),(113,7933032305682778603656),(115,11207516182),(116,8302016733900568805522),(117,14647097636781151133702),(118,1108009218089869462),(124,126454038732824),(125,995413179687944220),(127,1013428127954018461),(128,75264155635162099684991029),(129,224857241894961),(130,207993875794555023565875363844),(134,99516339626118),(141,1040455773166649551),(143,117661972496408),(148,12683984918),(150,14647012049144898576388),(152,1764733055693061634021262897496068),(160,55528894308381),(163,120960977641668),(168,9187519001731609977013),(169,557140121105158535093331165341),(170,126458937974886),(171,14698586308),(175,1585320401457348625),(180,139654688727166),(181,9187519001731610075317),(182,1108012517094359175),(185,828750302635253896),(188,8449599694788139319464),(189,69826169684018),(193,21475172369),(195,1040457422433755271),(196,11843246591219194896409),(197,1108003719927685270),(198,1008923427740581929),(200,1144037465621504206),(201,572013783833526319),(206,8449568151446926557316),(207,1387199404939059250),(208,1108003715900235859),(209,120960574529683),(210,9187519004479382159494),(211,9224435003476501872797),(214,109411205955716),(220,14430150861),(222,7896165820435117408342),(223,1288081172555046926),(227,572023679639347225),(230,75264155675700546799837331),(231,127008022667411),(232,123709488275604),(233,9076811512392852275335),(234,20804984885),(235,136905707692084),(236,68009936495049693761577108),(237,75264155675671401888686103),(238,936857586560737447),(240,3579091711206292111377),(241,1121518367436087494),(244,141303956168830),(245,10773348923201055662084),(252,810742502202318980),(253,1153061706769506511),(254,11438021779274065297461),(255,131406069620886),(257,170427859460137),(258,123709890969806),(262,10847144907794660253702),(267,95668787273862),(268,126455716831366),(270,391846156487073817),(271,572017632325910608),(274,3434430467545675139617442544597636995849723910),(276,959370086870974611),(278,1335320),(281,15369674915),(283,995412629463040040),(284,125908376821907),(286,9372054001961546662086),(289,1108012517094457479),(291,9076838540037124849815),(292,1108009217821393103),(293,11437810084799723929653),(294,102266259734690),(298,1153022671824756909),(299,1121523316177813670),(301,14295474323),(303,9445881518899100090530),(304,15906668685),(308,933445177480538992481072070687),(309,7932928701997742440580),(311,128462463042712374295805999),(312,140203706294487),(313,126459139006494),(315,102266662445202),(318,139654017433743),(320,8523538463),(323,2089209),(324,69825901346857),(332,125352446558295),(336,25703129126),(337,1396185711593791535),(338,15200572009439448866836),(341,9187519006129790460051),(342,1144045712361316558),(344,123709488275661),(349,8043744301370278731862),(350,3925075450783618377343316166826187305271738372),(351,76775977064534533367038150),(371,170428396429334),(373,1008872843427635253),(376,1121523315238043798),(377,9187478468785342161058),(378,125908376780947),(385,32038784983802034472189980),(387,103915996954786),(389,3579060207449779937300),(390,1720444883556818975),(392,136903627317300),(393,981902380739707084),(395,139653278580839),(398,572013783833608233),(400,125909182669013),(401,69826371133534),(402,51177306289150288878322039418528088070),(403,262474421489161483201370275844),(404,122060220711091),(406,887298196832829572),(408,950348591616016516),(409,124804368744580),(412,572013783363788831),(414,1540284404982276118),(417,13758505093),(422,4685909895569302224918),(424,1031444175731146949),(425,1026937276964839556),(429,170982581788766),(432,114363101937799),(437,999917328669024391),(438,227055661408287),(440,1035945575193837702),(441,130857387671767),(442,9187519006127777194121),(443,8449608703087040037028),(444,9445764411011915595933),(451,29140279599124),(452,1031448573240721544),(453,1567305453124878364),(454,1013430876867518624),(455,1148541614467727558),(456,15053020595190753755202),(458,17114603739),(459,8449590688689537286306),(460,932334193106534532),(462,8191336271656999207062),(463,119860593524899),(467,85837127758382136922685460),(468,222122824515637),(470,1076480171736342663),(475,12986944727638283509791),(476,16712122593),(478,125907839983761),(480,8120606749),(482,1564845),(483,123709890871380),(484,9445881518899636715694),(488,1040455223410835663),(489,117111143178387),(493,8781663607213365256334),(497,1585320400853245969),(501,1013430326977274009),(504,1008921227375681692),(508,1067478468093321348),(509,36573917189982056488345625),(510,1585320401524457551),(511,127005673848919),(512,1540282755445891091),(519,32988905996308),(531,1022438075987951764),(534,123314344747336098826960923),(536,11275468849),(541,122060220711062),(544,123709488226454),(548,1117014217918627960),(549,1130539860207714424),(550,1261054628464893974),(552,8523364126693675565190),(554,126450682503191),(555,1148544363917926606),(557,77077101642719676408676486),(558,127007552839815),(562,96717976684280812919078941),(567,69219342060625074274320518),(568,572008833749524500),(569,572010482547023901),(570,238054266839062),(571,227054990180374),(577,123709353992340),(581,1031439227391869092),(589,119688342092277903713206338),(597,117112082473093),(598,564555066070058200467288162436),(600,1031448573777354885),(601,572017631654445087),(604,9408852910117939150934),(607,125358687707222),(611,950348592085876873),(612,130857387475110),(615,77078171598889407914901600),(616,1112492474403037332),(621,1040457422299537541),(622,123709353918612),(627,125908376912020),(628,6510313489),(629,64987105338097116107686033),(630,123709889871900),(631,1031423831812808851),(633,15436906723),(635,860291444757594268),(636,140204444328124),(643,125907370049669),(645,1035953268822319128),(647,9113723005591992344745),(648,1121523314164293729),(651,1026937276561793160),(653,1116968032187777040),(654,3557007382),(666,15436906617),(668,139653010940109),(669,9150395796464063398036),(670,1697980211264151602),(671,15238051006223510855705),(676,130307430383788),(681,140202431144086),(685,169330495365149),(686,139654017630382),(688,63473212937128245191069332404762427436),(691,1148543264406282450),(702,123159664599136),(704,67103315818233075869073553),(705,1819512527667970077),(709,127008962699303),(720,170431214952489),(721,136904298913976),(726,140752589643991),(727,66526292385817),(728,1040401341031833625),(732,1108009767845683378),(737,125358687854678),(743,140752589594772),(744,4686022494356415168604),(749,120960574726291),(750,1153045214564942031),(751,968389928563171462),(754,17114800353),(757,1751936540138848260),(758,981902930092851399),(759,6641530511650326749316),(760,1153061708850118846),(761,14361501719),(762,1751958533056086060),(763,1823994134176776196),(764,3318039),(765,1842008532686258180),(767,15301812254),(768,8744738593318865789014),(769,2793793),(770,3547445),(771,126454038077464),(772,123708212650120),(774,130857387704535),(775,130857387729111),(776,3318031),(777,3481873),(778,13023761630398553096200),(780,1153045214564884685),(781,423386195809214484),(782,423365854844108822),(783,212945636246957055779233046552),(784,1589824000480419869),(785,2547760),(788,3449113),(790,3514649),(791,3547417),(793,15436415097),(794,3318043),(795,118211795386461),(796,3416349),(797,170427859329049),(798,8117526766917388664965),(799,382838957232504857),(800,127008962543780),(801,3547423),(803,1441321209106374676),(804,1013431426556215382),(805,3252519),(806,252559716987521837668862312452),(807,47832312782868),(808,262472305979671133941301526556),(809,170427859386390),(810,14942340130748496445506),(811,1819512527466643500),(812,1842030525603495980),(813,140752790978779),(815,170982581944414),(816,270245117452124180),(819,851228161550262280),(821,3137847),(823,3547447),(824,1720444884026662943),(825,756685010740740136),(831,3547457),(833,762659319474357767117593583620),(834,32040223973969267557703684),(835,991273),(836,138003139313814),(837,1013431976714281105),(838,3318109),(839,9445858991005224313042),(840,436899747228540953),(841,1261074419674193925),(842,123709354033348),(843,1026900988382969956),(849,1040449725516660871),(850,3557138452),(851,140203236532431),(852,136905707823257),(853,1031445275242373267),(854,19948751844240868136501252),(855,103915527094429),(857,7895967656007152246870),(860,2892057),(861,2891897),(862,1035908187637710950),(865,1008886589873487968),(866,9150242661430939549736),(867,1914090322020401200),(868,8301994186211859808392),(870,3481969),(871,124808328683708),(873,981902929958592674),(874,193520556679197),(875,12081062043),(876,76775866352537745550262422),(879,53332488675359),(880,114362363879569),(884,125908377272456),(885,1117012568181407864),(886,1108003719121936531),(887,1117016417478754424),(888,113812607926407),(889,463924093772226582),(890,210015244525647),(893,9187519001181854236820),(897,1126036811141316765),(898,1860079011591020584),(900,1040453574143393942),(901,140203572076764),(902,75566055071188231870718099),(910,1108003719121903763),(911,41542878107970445532528149560772698246),(913,9408852905718818472070),(914,981899629007347752),(922,572010484828962838),(925,2150190462954831009652140807471124),(926,123314344747336099095494722),(927,572010484828905494),(929,810733705034899477),(938,572017632325853209),(941,9408956492909435781240),(942,981897982155833478),(944,117661972627496),(945,136353804877944),(946,127007485730952),(952,262472608100405034161413668908),(955,11363649242107861958661),(957,1589821251701121029),(958,729663413110751364),(959,1008928926104912016),(960,9408947486810028302498),(961,7933032305682778628231),(962,139653278580857),(963,140752186679453),(964,123709689569486),(966,15503482966),(967,8117414155484079988869),(968,1040449725516685447),(969,125908847075492),(970,871606505633623526136498110493),(971,262471399174598938578800623644),(973,1261055727976554521),(974,125358553636948),(975,170428396429350),(977,1031441426616467592),(978,69823509754982011459666055),(979,117112082505861),(981,15090697706923750531080),(988,810731502656217112),(991,125909249327237),(992,2576128492272046993798199070875652),(993,8265109703064537825376),(994,1148541614803312800),(995,46525130010744942251767831227258888217),(996,126458199482470),(997,1153058409240379478),(998,1148544913740849359),(999,1153058408570200212),(1000,968375087102427289),(1001,58492928527080002236423596970835386388),(1002,2150158270771006118231380328521732),(1003,140202833797310),(1005,139652339761278),(1006,16711835832),(1007,21475270685),(1008,125908847091925),(1009,210015244501051),(1011,4685909895569301823513),(1012,117661972529180),(1013,1117022464994148540),(1015,1116972980930379896),(1016,126458200227942),(1017,8449626696043126374533),(1023,1387164214124453908),(1036,125358687854692),(1041,14094352912690812280926),(1045,1387155418434150425),(1053,77682671429237805579173984),(1054,4685896366076104933396),(1056,8523377655635371950215),(1057,792320012448562785433919438901),(1058,12618009843414641926169),(1059,120960574529670),(1060,1387155418501259289),(1061,1148536116574019782),(1062,3383639),(1063,3383607),(1064,20892398829588),(1065,29138736037908),(1066,46732801155094),(1067,175928101806101),(1068,3579051193653321211926),(1070,153937466564628),(1071,210015244730471),(1074,1585320401323089951),(1075,101716101103669),(1076,227057674731542),(1077,188574767759382),(1079,9371909852130196578344),(1080,118211795460244),(1081,76775977064534533367062740),(1082,20804182038),(1083,170430141210655),(1084,8523386673832897355933),(1085,990910129817165977),(1086,3383679),(1087,7895778474032449945653),(1088,127008828481686),(1089,118211795460230),(1090,117112082702469),(1091,140204444582108),(1093,55616823314312737675935797),(1094,990909030104211609),(1095,140754199945369),(1096,1143983580289343513),(1097,140754199847065),(1098,136904298537113),(1101,2576140874392338474293129025896501),(1102,140204444451004),(1103,74356870952116171274305589),(1107,140204444491960),(1108,17114800374),(1109,17114800359),(1110,140754199945385),(1111,999917325045055623),(1113,3416405),(1116,3514721),(1117,2892097),(1118,1013431976714248337),(1120,1724931989905834064),(1123,123709354033357),(1124,833250051756556328),(1125,1148554809479495852),(1126,262474118076930293647676858374),(1127,66522131382292),(1128,7859209291242790887558),(1129,140202833838268),(1130,2629943),(1131,3355836454),(1136,136905774579798),(1137,9150274193224595308596),(1139,262470492037476332793191841836),(1141,959370087072440467),(1143,968383332164452484),(1144,16711868600),(1146,66524010545172),(1147,120960709206164),(1149,1153058958325751965),(1151,3407932),(1152,6510329873),(1153,572010484359102495),(1154,13758939272),(1155,3416373),(1159,125354527105048),(1160,136350717116519),(1161,17114800312),(1169,210015244525659),(1170,999920078253867162),(1177,572013784035155993),(1179,32988906012692),(1180,4026966036),(1181,3557007380),(1182,3557007385),(1184,720660063086346385),(1185,21475328041),(1188,125908377272518),(1189,9187433413538822389784),(1190,4026941478),(1191,21475328017),(1192,828750302903738501),(1193,16711999672),(1194,125909249728676),(1195,1153061708850118878),(1197,15384967400829514850324),(1198,169328817643556),(1203,15369781453),(1206,1108009767241474195),(1207,20804182054),(1209,3514711),(1212,116554071703575),(1218,17181909223),(1219,8523395679379461947524),(1222,27716395046),(1223,3221536790),(1224,2621481),(1226,16711999713),(1227,193520556818449),(1233,2621617),(1236,1387155418031357977),(1237,1783483730447679532),(1238,14610298737421724516418),(1242,756674562896945192),(1243,11363577184513824161817),(1244,46732801204249),(1245,1787965337627713540),(1248,32987026735124),(1251,2302000),(1252,1031425481885687944),(1253,170426852696089),(1254,26389956968468),(1258,391858252255797268),(1261,1585320401457291293),(1265,136904701288617),(1266,123709689569415),(1271,127008694296791),(1276,828761848245624985),(1279,1035944471051493460),(1281,139654017433777),(1282,101167217746067),(1284,117110337872029),(1285,968391031027835033),(1286,1013430327111630998),(1287,1148541614467629206),(1288,127008962699430),(1289,176480139984990),(1292,113812809744520),(1293,136354877866025),(1295,991280),(1298,15053020599039849799746),(1300,1585320401255964703),(1301,139652338819167),(1302,69825498669141),(1304,20803952659),(1305,16644866089),(1306,1585336894333083733),(1307,14094852773211485233174),(1308,1261054626988498963),(1309,130307430523052),(1313,414377897042845716),(1314,1116962534630105183),(1315,16711950551),(1316,936862535100989575),(1317,990910129817165981),(1319,140202162667727),(1320,14295908557),(1321,1720545490481061935),(1323,193520556744781),(1325,968383331761438748),(1326,170427658002457),(1328,194072325898262),(1329,170430141210649),(1330,127008492937426),(1331,1031438677165801605),(1332,136904298635433),(1333,170427591024662),(1335,66522131365896),(1336,5801437662678226506799270456328198),(1338,125908377288852),(1339,2621629),(1340,108312969494662),(1342,127008023158934),(1345,210015244632123),(1347,981902380337037398),(1349,1720444884026662999),(1352,75324666880020),(1353,194072326029406),(1354,69826371108912),(1355,1117014217448464504),(1356,176480139853846),(1357,572010484828864537),(1358,127008492937429),(1360,127008023117960),(1362,122408425186410819356295234),(1363,4685909895568832045081),(1366,1400633229484130312),(1367,436895895179730969),(1370,3579091732646768836616),(1372,990910129816969369),(1373,1035947774888738918),(1375,122060220457095),(1376,122060220211335),(1377,126459138850857),(1379,118211795656837),(1380,127008492937366),(1382,113812742217864),(1383,1026937276561686660),(1384,9076838540037124849798),(1386,13960265861),(1389,3579091739247865643028),(1393,572017632325533727),(1394,1026874047126118425),(1395,139654017458350),(1396,21475221521),(1397,756658070088278056),(1398,66526963810396),(1399,62871706577752443885592712),(1400,170431214927919),(1402,1585320400517718047),(1403,140202431144134),(1411,15302197369),(1414,210015244574814),(1415,1720444883556900895),(1422,1585320400987488287),(1424,1108003720128938134),(1425,7859128219301800099880),(1426,1121527164602982497),(1427,120960709206212),(1428,572013784035156009),(1429,125908847075538),(1430,86441664509200145917911062),(1431,170982581944430),(1435,127007553347720),(1437,981897982156013608),(1439,8120606742),(1442,117112082505881),(1443,64381498707634834069553192),(1444,169328817643540),(1445,120960574963845),(1446,981897982155882520),(1448,7268863942938726662278),(1449,139653412798565),(1454,12544222866020157857817),(1455,127008023019656),(1456,118211795460249),(1458,16711950520),(1461,2793783),(1462,127006747459719),(1463,120960574529669),(1467,1819512527668027438),(1468,140203236540623),(1471,122608030015634),(1473,130307430326444),(1475,127008962683044),(1476,1108003719927357575),(1478,138003609215111),(1479,9150292209824074612856),(1482,122060220342407),(1486,47831977345055),(1488,136905774579814),(1493,125908511531156),(1495,193528073035870),(1496,1031445275242807444),(1498,130305886814344),(1503,11363649242107862130708),(1504,995408230879887496),(1505,959382183109771397),(1509,103915929854108),(1512,120960574496901),(1513,990909029970133125),(1515,1108016365720846471),(1516,1396172512085401625),(1520,1261055726500126740),(1521,9445858986604560236706),(1522,1067465824917815432),(1525,12684566576),(1530,1842030525804879918),(1531,114362498097297),(1532,1112492474403037348),(1535,1387164214124494893),(1536,9371648620262064889941),(1540,1008859098793811993),(1541,15089819494548301324294),(1543,227057674961006),(1544,9372054001961546399910),(1545,9150287705672744869909),(1546,1116958684795887703),(1550,1824030971037630470),(1553,9150598490336890331256),(1562,1153058958929928349),(1570,1157551013483749540),(1577,572010484829167641),(1579,19948751938817560292696068),(1582,1116958684124225559),(1585,1116976278525370391),(1586,127006881923183),(1588,135805055565988),(1593,193520556802065),(1599,2621457),(1602,136900472979496),(1605,21103746043024152918170034886351994924),(1606,125909249466501),(1612,125359358943328),(1616,130857387548838),(1619,1035951066376306729),(1622,810742502202318983),(1623,129757070459037),(1630,126458870366249),(1631,126459138834473),(1633,139653412798505),(1634,15436906537),(1636,126455112310824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2014100813d131d 0xf3c54e828f0992 0x341d78017079a 0x12cc3b541e58f62) (w 0x152c2aa81e782d2 0xa3417884c9100a 0x1c4c02b8059002e 0xdec22e8383067e)) (q (w 0x1b0c23e87b103ca 0x22140a881cd006e 0xd403289e302d6 0x6340a34037932a) (w 0x320a8c9e30f62 0x15c3d2416b83b6 0x100c1788b89164e 0x18c420418d8b1e))) (q (q (w 0xa3c0f3406380ae 0x108419f80170aaa 0x146426485850a96 0x63440287b10b1e) (w 0x1ec4073815113c6 0x2212073c9e302d6 0x39c0d286c30b0a 0x18f2073c5db13c6)) (q (w 0xd9c0734151868e 0x16940a885db0d86 0x7a2073c9e30b1e 0x5740b5c6250a7e) (w 0x636006813d01be 0x161420283ad0a25 0x2b920e6c4230852 0x21720c6c00d031a)))) (q (q (q (w 0x2cb20b5c00d02d6 0x135418d86fd0c86 0x152c53086750bae 0x1d7c264816910d2) (w 0x2e24455812b092e 0x1ebc20182f1153a 0x2e1c0c6874102d6 0x73406f82c10246)) (q (w 0x16944c289e307ba 0x5ac3d7418d8b1e 0x2b943aa81e882d7 0x152c4f1800d02d6) (w 0x16406f82f10992 0x25241c186fb00ae 0x39c4c289e3031a 0x16419981a480b3))) (q (q (w 0x163c2d281510bb6 0xd9c0d6405993c6 0xdc2ed815100b2 0x163c2d28035132a) (w 0x1daa01ac06513c6 0x5c3ae40378502 0x153c10f40598036 0x54609a816081cf)) (q (w 0x15cc2b78b2f059d 0x4600b801082c3 0xa2c14285650ac1 0x295c26c831f0dea) (w 0x1adc33b8003146a 0x2a4c269416b8dee 0x1fa42408058831b 0x18fc17b82ff09f2))))) (q (q (q (q (w 0xa74006858f04be 0x6962f0800f006a 0x13e42e3844f00b1 0x134a0d6c5b30bc2) (w 0x1abc3f484690c42 0x15540d28497035a 0x69600780350aae 0x18fc17b83c51195)) (q (w 0x163c0d28b250be2 0x17840068035053a 0x6b61128162834b 0x1da20e6c4690fa5) (w 0xa0c4d541db8c76 0x4bc09c89bb0d5a 0x57418f82f902c6 0x26dc5df877704a6))) (q (q (w 0x241c31686751092 0xc334866d109e 0x12c40380f7053a 0x340ac8035055e) (w 0x22e439e87d283cb 0x19f425288b30c52 0xc7c54a86770cf2 0x19342fd826504da)) (q (w 0x21d41668a310272 0xc2828bbf0eee 0x12c40380f7053a 0x340ac8035055e) (w 0x294c11088cc83cf 0xbe418f816305fa 0x7a614e82cd0636 0x85a0edc66f03b5)))) (q (q (q (w 0x156412b8227195a 0x85601a82af07aa 0x886240849500b1 0x2332111cb6b082d) (w 0xe446b422585f2 0x10fc10084970256 0x1614080889f0872 0xd8c14382bf02d2)) (q (w 0x1fd427a829d0b1e 0x56401a82af0096 0xdbc6324039801a 0x125c19685d71712) (w 0x100c1798b271696 0x9060b4800f0b1e 0x84c11783f9195d 0x2dbc423808f10f2))) (q (q (w 0xa443d787110926 0x9fc37e8241051e 0xb3446b82f70cde 0x12c14e85e1129a) (w 0x340ac8035055e 0x2614249825b09ea 0x99e17c893684b3 0x132457382750959)) (q (w 0x7403f83670706 0x8044a98b6f05ba 0xabc006815904b2 0x1784249825b006a) (w 0xe601c84f5130a 0x96623e848f00b1 0x235a141c93d0e95 0x227c08082010ac6)))))) (q (q (q (q (q (w 0x163c282893d14b6 0x5a41418403053a 0x12c01c89850bc2 0x3401a8159055e) (w 0x40449e87488203 0xe601a800d0072 0x19bc31d40c98192 0x9043b581018dfa)) (q (w 0x24f43a6825b0926 0x26142f385e11076 0x340ac80390192 0xd4201cc035055e) (w 0x136c59386c301aa 0x46c16e8259030e 0x204c20184f112a6 0x5644c285e71076))) (q (q (w 0x3c01a82af001a 0x3449e80348193 0x1a8c095885281ab 0x1d3c438888301be) (w 0x12c403840301aa 0x340ac8035055e 0x55c5af8a8681ab 0xd144b38375042a)) (q (w 0xd4157804b170e 0x254c278800d02b2 0x254c59282dd017e 0x340ac80c901aa) (w 0x1fd2064c035055e 0xd4157804b055a 0x2c94143800d02b2 0x3243fc89950fee)))) (q (q (q (w 0x77412b40d58072 0x2c9406a8369079e 0x254c4ca87f705ba 0xe406487f50ff2) (w 0x56401a82af0096 0xcd41114039801a 0x4ac320820105a2 0x7fc10a825707ee)) (q (w 0x3dc14e83690236 0xb7405f84f10072 0x5644a98035055e 0xaac00e40bf801a) (w 0x8f42888a030fe6 0x163c1438b25017e 0xabc16e818709e2 0x340ac8953006a))) (q (q (w 0x23341318c10817f 0x6b2064c5050402 0x19b414889070c5a 0x3244b788d70cd2) (w 0x215417c812f0272 0x2fc40586a50c7e 0x254c14382dd0436 0xa74001858f09e2)) (q (w 0x3dc0ac82af0096 0x2fe0068039006a 0x21f4316867703d1 0x79c32e8663120e) (w 0x141442a81e50272 0x2fc405803901ee 0x56401a82af0096 0x10440d28169001a))))) (q (q (q (q (w 0x220443940c98072 0x4ac06480bf0822 0x344c285e110aa 0x302205fc039006a) (w 0xe400689850bce 0x162006c0bf006a 0x1ae4639403595ee 0xb5c032403980e6)) (q (w 0x3260068b52817f 0x15342eb81db0df9 0x125c408872b1012 0x46e595868e81ab) (w 0xd6c5314169890a 0x1fec3948803030f 0x164406a800502d2 0x167c03285770af6))) (q (q (w 0x342f388ad1126 0x31fa06ac4970bca 0x17745a641a591aa 0x121405388930c32) (w 0x47a0d6c0d50bce 0x179c449859f0b22 0x29a403241ad835a 0x29e2f380a683b7)) (q (w 0x4a20eec4870345 0x24f43f487030be6 0x167c2bb8591053a 0x4a60ed81ad0bce) (w 0x2cac1c2840701d1 0x1d3a074c3450642 0x177402c41ad8a3e 0x179c24280a70c32)))) (q (q (q (w 0xd8206ac0d50252 0x1f2a094c05913ca 0x76e00687fb000a 0x15340c98771043d) (w 0x7962498b6e8327 0x16d423e871f0845 0x87c216818c83cf 0xc6c0dd82e90cb2)) (q (w 0xa14145867f0c86 0x12a45878ae30dfa 0x1edc3d4875f0a9a 0x1ed42f387b10256) (w 0x6ee2f087bd001a 0x196a0f4c88f00c9 0x40433841ff88fa 0x8562b785d08203))) (q (q (w 0x130c42583d512ad 0xd743c142238b2a 0x9062548268847b 0x19ca090c121168d) (w 0x100c0498bc30e3a 0x108402b8bc084af 0x2cec590833f04ae 0x2bdc2018a4f0b2a)) (q (w 0x98e28f87b284af 0x19207fc0ff00c9 0x45403241238246 0x9a61548064822b) (w 0x166446487dd1119 0xa43fe428380ca 0xaa629287fa851b 0x29f2155c5b1000a))))))) (q (q (q (q (q (q (w 0x7b403242bf829a 0x9de157827683db 0x192168c2d900c9 0xb1c03242c38586) (w 0xb161628064858f 0x19208ec11d00c9 0xb2c03242c98592 0x49e15781268597)) (q (w 0x192084c10900c9 0x46403241118222 0x49609280648233 0x192160c2c100c9) (w 0x7c403242d585aa 0xa9e153806483e3 0x19216bc30500c9 0x7dc03241f383e6))) (q (q (w 0xb6615782e083ef 0x7e216ec2af05bd 0xc3c03241f9855e 0xb86446806485bf) (w 0x1b5a174c8fb00c9 0x282c03242f1855e 0x95612a8064860b 0x192183c30700c9)) (q (w 0x292c03243099646 0xcae5a88064861f 0x192197cac700c9 0x13bc032433390f6) (w 0xd3e3c38064868f 0x1921adc8d100c9 0xabc5e5436197f2 0xdbe157874286d3)))) (q (q (q (w 0x1921bac4d100c9 0x27e4032402f805e 0xeee4e480648767 0x1921dfca0900c9) (w 0x323403243ed940a 0x12e157804a87f3 0x1da206c2af09ed 0xabc3dc4077855e)) (q (w 0x10765f180648827 0x17ba1ffc2af07fd 0xabc29d442d855e 0x11662ed80648867) (w 0x1921e9c3d300c9 0x11bc032445d91d6 0x35e15780d688df 0x192086c10d00c9))) (q (q (w 0xabc0bc43eb87d6 0x11f63e8806482f3 0x672032c22900c9 0x15cc4db419d855e) (w 0x960138025082e 0x8a6400800d0ff5 0x102157c4f10f7d 0x124402c40418226)) (q (w 0x67c53a441788fe 0x286412c419f92aa 0x2554210850f0456 0x11fe2bd8579068a) (w 0x826104828511ad 0x241c45983250835 0x4bc2e3846102d6 0x18fc42982f70272))))) (q (q (q (q (w 0x15dc23f87f501ee 0xa74405859f0b4e 0x295a0b5c21b100e 0x1294552873d0ef6) (w 0xbe45fa85f70326 0x4bc09c86a516ee 0x215451680f70c7e 0x3540b588048327)) (q (w 0xc9629387ae82d7 0x1cc20b5c51f02d6 0x1bbc3c0447f8a3e 0x121e13885950aaa) (w 0x12f43918ac10251 0x115c1ea83930b5a 0x121c1eac2710bc6 0x178c2e7800f0ec6))) (q (q (w 0xf9c3c444578bca 0xa9c16b82c8890f 0x11bc2c28a7485af 0xdec1c2805b06b6) (w 0x16145bc405b87a6 0xd6e1b185970872 0xe0c28d8a6102bd 0xf3409a846115ca)) (q (w 0x1dcc29c81910da6 0x173422784970f42 0x57e4078bab0996 0x2f620c8c1b9101d) (w 0x56c4168625109e 0xe64362805714fa 0xf4e03581350f42 0xf4c0888aad0c75)))) (q (q (q (w 0xdf409a806b0062 0x1bac3698773079a 0x1e8406f841f0322 0x1d6a0c8c44f101e) (w 0x6440af88390126 0x293a049c80f0806 0x14843f7415f8806 0x20b43f0853486fb)) (q (w 0x27bc25b879905e6 0x1af4560838287a7 0xd745e984230196 0x11041f384bb07a2) (w 0xf4c02c441f8806 0xf4e20188c7083e 0x6a20fc51f1049 0x110421d80190e3e))) (q (q (w 0x15dc5a5842d024e 0x10fa00cc2b10806 0x74c0a780ed0bda 0x12dc22f40ed8492) (w 0xcb422080d3073e 0x34e0768577029e 0xd942208a0d002d 0xbbc5c185c8802f)) (q (w 0x7220a7c185047e 0x157411d82750146 0x164243838d07b6 0x15c02e814f08be) (w 0x10840698017086e 0x3b42bb85951696 0xf4c28287e10806 0x64003405d8562)))))) (q (q (q (q (q (w 0x32c220801b096e 0x174158801308b2 0xcb40a680168033 0x2f44085822d0842) (w 0x6e158840302b2 0x176282850b0e6d 0x18ea051c5050a69 0x28c3b98717034a)) (q (w 0x5c02e84370d16 0x6407f85910562 0x5e3f083d30036 0x164400b837d0d2d) (w 0x43c5b783d30fc2 0x43c076801b0032 0xac4201801b0032 0x5e24284030846))) (q (q (w 0x6623c84890da5 0x183a00dc2ab0fe9 0xe9c26c405d855a 0x239c31a846b02fa) (w 0x28c425484a50b06 0x18e4427886914d6 0xc0417d86270c4a 0x1f6440589c102ba)) (q (w 0x1bf449186bf01be 0x37c4e6874b08ea 0x29ac17383028147 0x27341288625109e) (w 0x202c06f89c102ba 0x21fc40840d3831e 0x35440280ed850e 0xec12e81f881ff)))) (q (q (q (w 0x15ec63484fd084a 0xbfc07d403b8af2 0x1ebc0ef866081f7 0xd142dd8502829f) (w 0x167c06f814f0fea 0xd140bc80fb0076 0xcc1b8403b8fea 0xec0ce84e70016)) (q (w 0xee3fa8345001a 0x16142cf85bb09f9 0xd1453a84290af6 0x16ec21040fb8fea) (w 0x15e42bd84fd029f 0x1fd41a285a50b4e 0x16140a7859e82fb 0x53e4aa8c690a06))) (q (q (w 0xd1407d817d0582 0xd140a740fb8fea 0xebc15d414f8fea 0xdc41c2838101ae) (w 0x169400686a90456 0x53c3fa83450076 0xe0430084fc8077 0x10841158585070a)) (q (w 0x53c01d8179028e 0x3ec3fa83450b4a 0x35e0f985028077 0x3ee00683251011) (w 0x203c44a8147901e 0x3428f8808829f 0x147c017880682f3 0xbe407800d1012))))) (q (q (q (q (w 0x92a0bec1f3097d 0x2b8c37e827f0cde 0x23842a687690ce2 0x3440486a90122) (w 0x53c402880f05b6 0xb12017c147005e 0x166a0a3c2df022a 0x9a4162414f8482)) (q (w 0x67650f802e830b 0x6961a386b30775 0x6943d7828f0339 0x8cc26386e8833b) (w 0xf2c00841a58472 0xd1427e83810762 0x8cc26384050b0a 0x29220d2c1a50472))) (q (q (w 0xf2c12c41c987d2 0x1f41c081a51656 0x6942558239003a 0x7403e8385068a) (w 0x69425583450472 0xd94560838080fb 0x101c2028010834b 0xe6403f8a488023)) (q (w 0x8ae432877283a7 0x722087c10f05e9 0x124c21041c980f2 0x1b12116c3450b0a) (w 0x9740fc821b021e 0x8b44aa84fd0066 0x124c214410f868a 0x43e1a2810f0246)))) (q (q (q (w 0xbfc4a1894f0a35 0x3bc0b1862d0cfa 0x1cdc087875700d6 0x199c032422d80fa) (w 0x2240f982910d8a 0x1f439b87bb0a36 0x65c639423980d6 0x184c45c80730166)) (q (w 0x19e433d867d0c52 0x31ca039c3e5051e 0xf940cc81950c2a 0x66c30980b2832b) (w 0x6540b180390c56 0xa3c1f28073129e 0x1ce36a82bc8073 0x2ce10d82e308b9))) (q (q (w 0x1c40b1806f00e5 0x19e433e86291172 0x30c05982f71286 0x1c5c04180790fde) (w 0x1fb420882390072 0x43c3ab806b1062 0xe6116807d0e6e 0x64421d835d0891)) (q (w 0x1f439b80cb101e 0xe44078bab0fc2 0x740498ac080df 0x2eac3f0803100de) (w 0x1f439b8039101e 0xc4093805a8073 0x43c03e83450466 0xe440d8321090e)))))))) (q (q (q (q (q (q (q (w 0xe440d834509ba 0xc420386948063 0xc601c881b068a 0x2eac19781110039) (w 0x1be243805a8073 0x1c61a282330642 0x108406f83f713a9 0x1afc3ca40738852)) (q (w 0xd1403940798cfa 0x1f439b87e1101e 0xc41a2838106aa 0x13c45bc825880e7) (w 0x149c54d882d1072 0x1c440d828f00e6 0x263a038c07d0e6e 0x644103843b0256))) (q (q (w 0xe41b28b6d105a 0xa3c038880f1756 0xc403e8737068a 0x1eea039c07300e3) (w 0x1ce01880730776 0x19409286f10fdd 0x161c2e084490592 0xd140f980d712aa)) (q (w 0x1c43dd40658062 0x4f439d406580ca 0x20b439b88310fda 0x48c1608757170e) (w 0x203c03e807301be 0x1eea038c0650fc2 0xf3c00840739436 0xd9c5eb837f0712)))) (q (q (q (w 0x15ec1a2823308de 0x7cc4aa4083880e 0x2ec4213808300e6 0x194018834500e2) (w 0x1c4074881a80e3 0x196018823300ca 0x206c19084870709 0xe02038c031068a)) (q (w 0x1f4631407386ba 0x1afc5d787a28107 0x8c054862f06aa 0x19407980310106) (w 0x3054038807d0e6e 0x10b4071408380e2 0x1f84224849306ba 0x7c041880f1756))) (q (q (w 0x194018807d068a 0x1f840398448803f 0x8aa018c031068a 0x3bc0ae862f0d7e) (w 0x203c23084930eae 0x1cdc03280710062 0x12c40e9407380fa 0x16448883450466)) (q (w 0x135c38b83dd077a 0x12c4168071132e 0x1cdc0328031101e 0x109c22286b500fa) (w 0x2c7437980df0f2e 0x4dc2518be110ca 0x63c24986ab0ee6 0x20c43f683450822))))) (q (q (q (q (w 0x203c025882d00e2 0x19435a86250062 0x4c2041c07d0e6e 0x58c4a1894f0276) (w 0x1d5c07782ff02ba 0x7c03287ed0106 0xc4407807d0e6e 0xc2a041c6250cea)) (q (w 0xfdc1f08bb101be 0x2114200842f064e 0x1cc19e87730946 0x20b4038801f1062) (w 0x2134018880f0096 0x1f439b80650106 0x1cdc018880f18ba 0xd64538401f80fa))) (q (q (w 0x1bf421a864306ae 0x1534186886b02c2 0x195c3088c85028a 0xbec1808291050a) (w 0x1d7c251831b063e 0x1eec00687b50f6e 0xa43d740318052 0x1c1436d404b802e)) (q (w 0x1c602587b10b36 0x1ea43db814f0ebd 0x1b4c26081e680e7 0x29443bc825706ca) (w 0x1c43d780838806 0x1ea43db814e80e3 0x1c43de804b0f62 0x11cc3a0404b8ebe)))) (q (q (q (w 0x2c32038c1210612 0x29d43d940939182 0x20c3de80710a3e 0x343da80170f62) (w 0x1d7c02587bb0806 0xd140e4823680e3 0x2b8c3d984310fc2 0x1ec43de854d0a3e)) (q (w 0x343da80170106 0x12c3dd80710ebe 0x20e24384e080e3 0x12c3dd85e7014e) (w 0x2a60a2851c814f 0x2192053c485014d 0x1ebc3af80311176 0x163412f846100e2))) (q (q (w 0x29c3d885e10ef2 0xc2059c04b0f76 0x1ed458686fd0cfe 0x21bc3de87af001a) (w 0x2cc05387b100e2 0x1d7a018c04b0f76 0x1f3c2f087bd0672 0x343da81170506)) (q (w 0x1ebc01887410926 0x2ce02587bb00e2 0x1c82061c58d01b5 0x343da80b31266) (w 0x30c3de80710f5e 0x1ec401887410926 0x1de402587bb014e 0x61c03787b08063)))))) (q (q (q (q (q (w 0x55c39087bd1266 0x1de41a2807d050e 0x1c43d7800d0f6a 0x12c3dd8031092e) (w 0x1eec00687b504c6 0x3466440318096 0x1534191404b8f76 0x1eec2c883b90f62)) (q (w 0x1eb400287af0a4a 0x150c59d406f8062 0x1d8444384c30982 0x1de429287bb0186) (w 0x1be03787bd0062 0x1d82038c24f12b9 0x60449240a78062 0x151459d824d0812))) (q (q (w 0x17a43f58b790bb2 0xde42788967001a 0x183c13c87790d5e 0x1bc3da80a71422) (w 0x1eb43d889db0e82 0x90c56840b38062 0x165c27889ef090e 0x4c56840cb86c6)) (q (w 0x122c1fa40138b2e 0xe0439283cf0066 0x90a06bc34915aa 0x35c339816d075a) (w 0x183c2cb84f10026 0x2ca009c0cb06c6 0x32c00687bb0d76 0x1be03787b5014e)))) (q (q (q (w 0x125c20482470885 0x4c1b1859709e2 0x3dc004401380de 0x4e00986328013) (w 0x2ce2c881bb0879 0x167c03784970b0a 0x35e00987bb0b22 0x167c03784970165)) (q (w 0x2ce00987bb0b22 0x1d7c09484a90f61 0x125c0d28ac10682 0x141c019837681b7) (w 0xcc5da40e38692 0x13f407185010da6 0x102406d83310692 0x1de406b80b30816))) (q (q (w 0x30a019c06f092e 0x1ef403784970ef2 0x1d8401980130f76 0x7dc16440138062) (w 0x25bc02788748067 0x1be0c4831a809f 0x2ce20d83a3008d 0x4c23089b50319)) (q (w 0x1eec00687b50a9a 0x2bac3ca407380e6 0xf0c2cd86e70cfe 0x1d0435d89db09b2) (w 0x4c23087a90f6e 0x19ca06bc0310f5a 0x1bb4194836b0066 0xb7c2ca86d31676))))) (q (q (q (q (w 0x1de43b08481092a 0x125c08a80130062 0x134c06b80730f7a 0x1b9445c801308c2) (w 0x2b462b40338b36 0x1d7c0a889cb063e 0xf0c05980e501ea 0x1edc019872109a6)) (q (w 0x19fc00984610f52 0x22cc373862f0cde 0x166c37288b90dba 0x118426c80310f5a) (w 0x166c37288b90026 0x10ec24a86d28067 0x4c3bc81d50aa6 0x19bc06b80730f7a))) (q (q (w 0x29c019859b0dce 0x1b9445c84d3092e 0x4e00984610b36 0x1ef400982870f75) (w 0x143d6401380e6 0x32c31940318062 0x4c3d880310f5e 0xc452387ae8067)) (q (w 0x1eea009c0130f62 0x12a009c0130066 0x4e00987b3160e 0x12f42f183950105) (w 0xce23c82048063 0x12e29381db1465 0x1ce375800d1575 0x2332041c4b70dd5)))) (q (q (q (w 0xf1c46940a7809e 0xda42e340ad8d4e 0x171a065c5b30792 0x17aa06bc5c51476) (w 0x1914167812f0272 0x1b9c33786050d06 0xd8c1c740db8b36 0x36e14e80da81c7)) (q (w 0x39638780050e21 0x28a079c0bf0b4d 0xcec3e040a381a6 0x2b6a069c9c1066e) (w 0x18a4023410f842a 0x210c33b86791166 0x3ea023c0f7021e 0x5f416540f381e6))) (q (q (w 0x2fc00688090146 0xa1c2f388051022 0x1664017872b01f6 0xbc39585f301e6) (w 0x5f440440a38b32 0x15e42d2410f801a 0x202428f880709fe 0x16f408780bf001a)) (q (w 0x28e07d80f30146 0x3ce05180ff01f5 0x3b617b80ed0145 0x3ec07680d51009) (w 0x340b5880881db 0x3fe2cc802f0e56 0x2fd452b873d008d 0x22e40cf80f30fea))))))) (q (q (q (q (q (q (w 0x202c33b867d120e 0xa74104854d0fb2 0xbc39580d5100a 0x15e400688090b32) (w 0xa1c40880a30af6 0x13ec210404781f6 0x118423385c90fea 0x1c4404782351116)) (q (w 0x31fc421827f0ad6 0xc8c2528047063e 0x3b42a687d91016 0x354402851f100e) (w 0x3ec14388110146 0x15ec2bb800d1012 0x8240c940478b4a 0xec25f40ed853a))) (q (q (w 0x20143ec880b01da 0x1664017872b01aa 0x11c2ce800d1012 0xa1c40880a301fe) (w 0x8d4009403b81f6 0x28e1da8be4808f 0x4a06ac5870589 0x9a416340f383e6)) (q (w 0x1e343be40fb8212 0x43e084818481ff 0x1fba090c8ef087d 0x2092091c14b029a) (w 0x1ec0094129803e 0x4c608b81d880f7 0x3fa09bc2310025 0x1b4a07fc42b039e)))) (q (q (q (w 0xd9420181b903ce 0x112422585c68277 0xae01580c482d7 0x162062c65f10e9) (w 0xa320bec4c10986 0x12f425c4181800a 0x626261835a830b 0x33a020c0810081)) (q (w 0x8cc1cb408181a2 0x34611980e8819f 0x4a012c0f50049 0x6362d380e985b6) (w 0x4a0c8c2950025 0xa4c009419383da 0x22e0458012832b 0x4a047c08f0025))) (q (q (w 0x21400940918122 0x1fe03f8012810b 0x4a0cbc1f10025 0x8440094199841e) (w 0x67e10980128337 0x4a0d2c1ef0025 0x22400941bb83ea 0x72611380128113)) (q (w 0x4a0e9c2d50025 0x8bc00940bf817e 0x75610d82168027 0xa5a0ecc21b03f1) (w 0x86c43341db8436 0x7b610d82dc83cf 0xc6a0e6c0f10399 0x4d40f7c31f0092))))) (q (q (q (q (w 0x7ce243837a83e3 0x13f4280825d03b1 0x7d607485a483b3 0xc440ec81f78b22) (w 0x816048838083f3 0x20a2103c9c70f55 0x1f9a107c831001a 0x1e841ce42118952)) (q (w 0x7aa109c39b0726 0x17d40a486450002 0x2ddc17c82fd0bf2 0xb3c10582b5056e) (w 0x19bc14e82cd0012 0x1d6c2c040018c0a 0x1c5c0958839077a 0x21f463f82cf161e))) (q (q (w 0x1b44365867f0cde 0xada0a4c29d0f42 0x4c4d581df01d6 0xa2c17c82010416) (w 0xc6c578896f04fe 0x19fc3378605063e 0xd2402041eb853a 0x1d6c2c081230376)) (q (w 0x1bf45878839077a 0x20c43d0809103d6 0x188c2d040418fda 0x14244c64215851e) (w 0xa4463f856d0cea 0x854020871707ca 0xf7c1db40418292 0x20e25d80828293)))) (q (q (q (w 0x15606080550179 0x7205ec0290e51 0xab41e7824315aa 0xd8c2cb860f09e2) (w 0x85e0068ca68183 0x226044807f0039 0x86e21f89050816 0x1322113c27f0025)) (q (w 0x72a115c367033e 0x8b60b8816f0116 0x4640b285890241 0x43e08782cb0586) (w 0x15e1b280571641 0x302090c0bf0b49 0x8be40a8165839e 0x8c608c81970595))) (q (q (w 0x1694119c527017d 0x8040ef8012846b 0x25bc2d089b704fe 0x19fc3378605063e) (w 0x16140ec4237853a 0x8e601b881c83b3 0x4da11dc08502e9 0x8e210cc0470432)) (q (w 0x149c07485a50b1a 0x1fda11cc00d102a 0x206a121c11d000a 0x166a123c23905d6) (w 0x74c163829b0a7a 0x90c11c881b01e6 0x206c2988813048e 0x8e440d852b0472)))))) (q (q (q (q (q (w 0xd140ec84208473 0xf1417680d683b3 0x299c00e4243862a 0x90c20588af098e) (w 0x88c0fd827b0b66 0x12f4138803307b2 0x1f5c00780310032 0x15140d284fe8033)) (q (w 0x7ee11c8804834b 0x7c2081c1030721 0x8e63b582238006 0x1c020cec1d30339) (w 0x88c3b74243838a 0x88c3b442479052 0x25440b9826a8497 0x88405187ea82e7))) (q (q (w 0xbdc21d84c300b2 0x44c5a4855311de 0x166406f8167020e 0x4ac59f40a3801e) (w 0x5cc05185990866 0x28e2cd86e70c0a 0x7042928c7f0e29 0x1d433f80910146)) (q (w 0x166c37386050ab6 0x28e1ef8af480eb 0x295c05186550751 0x28a400186e70cfe) (w 0x26aa089c6e51172 0x4cc09686ad15d2 0x20ac00180251472 0x287a096c0f70c8e)))) (q (q (q (w 0x77c035804704fe 0x3e407b89a914de 0x1b9c302859905b2 0x6203ac0750b36) (w 0xf5403a80198bc6 0x1da203ac2a900ea 0x1fc2089c80b0226 0x1d9a03ac0750a4a)) (q (w 0x166c373866f10ee 0xe0c23d81528267 0xfcc047868b038a 0x8041134153801e) (w 0x43c13f8bea82e7 0x2440e9847d008e 0x14d4079800f0b2a 0x19fc123407580ea))) (q (q (w 0x3e4292859b0dce 0x1ac023407580ea 0x14943e4410f84fe 0x86203ac075044f) (w 0x892033c13700ce 0x99418d804f04a2 0x44a112c96f063e 0x7ec3964113800a)) (q (w 0xd64b38034848f 0x244102834901fd 0x3fe508819f06c6 0x6ee00e81bb055d) (w 0x164126840912da 0x67c2788967034a 0xd2102ca110336 0xd61b184f116f2))))) (q (q (q (q (w 0x2bdc0c4890500b1 0x243c127c3630122 0x14ac06d4035806a 0x29bc30288b3004a) (w 0x3dc2cd86e70dba 0xd603a8003006a 0xd42cd81130af9 0x102c0318330806b)) (q (w 0xd8c0718a0f012e 0x259c189406393de 0x18c2788b79072a 0x170c0078075006a) (w 0x14007807500c6 0x155c5eb4035806a 0xa9c0c9801d049a 0xfb41d9823101aa))) (q (q (w 0x164c16f8115028e 0x2de410240d583a6 0xb0a06dc59309e2 0x93c03a40e3854e) (w 0x51e111876c8227 0x1b9c33f88210e5e 0xff423242058b36 0x295c001846913b6)) (q (w 0x36c295820484af 0x36e089800f00ea 0x1d2c12b8a290ed1 0x1b9c33f880b01aa) (w 0x3562cd86e51172 0x19fc06a824b0e55 0x14405859b0dce 0x36c01a8075001e)))) (q (q (q (w 0x51a01ac0db0afa 0x18a06ac6e70cfe 0xd403a8063801e 0x6142a185c28227) (w 0x1a9c324870b04be 0x1d42c9800f0bc6 0xd60898035000a 0xd406d81330fe9)) (q (w 0xc7c2b58b1c8227 0x1d9c1b686750d6a 0xd406d87f70fea 0x19d41aa84768267) (w 0x66c18d81450992 0x107417b87670aae 0x16cc3538033015a 0x44c03a800f0bc6))) (q (q (w 0xd406d87f50266 0x13c44b340338a62 0x28c51487c6806b 0x155c0ea407594ae) (w 0x183c50884f102da 0x10e2056c5950682 0x16540dc817d0276 0xcc06dc00f0806)) (q (w 0x19fc40b82388227 0x4ee4dd86528267 0x1d320a3c1330dcd 0x200a0b6c2ff16c2) (w 0x14cc2e941859802 0x11cc3b341d58a6e 0x294c18f42058e92 0x92e14f82668473))))))))) (q (q (q (q (q (q (q (q (w 0x1132073c4a501cd 0x18bc30288b3025a 0x2ad435f86b70cfe 0x40a096c0f709ae) (w 0x226c10f8a9507be 0x9210fc24b08e2 0x19dc4dd89071166 0x40c1d489cd040e)) (q (w 0x118c39e8655135a 0x9607b824b08ce 0xf7c3b984a70259 0x3ac49b4207804a) (w 0x25bc578820b17ea 0x26b41d48675109e 0x119c231873d0caa 0xb434240eb853a))) (q (q (w 0x94252821e805b 0x9607b846708c6 0x2210fc1f50e65 0x13418d800991aa) (w 0x976448873884af 0x256c15c87ff0059 0x239c5fa88ff120e 0x92c23384630e7a)) (q (w 0xb45fa8256805b 0x95c49c402d8e7a 0x7ac35f80a28497 0x129c09687370122) (w 0x1fb441880eb07be 0x81c39b40eb8ee6 0x20c4075882d049e 0x289407340eb8fda)))) (q (q (q (w 0x119c2318bf511ce 0x1b1a073c2f905fa 0xc7c54a867b099a 0x150407382850aa2) (w 0x118412582f70b96 0x20e42f487ed1062 0x39e265842b01d6 0xb433a884f15e1)) (q (w 0x119c19184a51086 0x1bfa016c54d053a 0x87c01640eb811e 0x5ec09581a0805b) (w 0xb407688550646 0xa742c8842b0a9a 0x20a40128730805b 0x1694074800d005a))) (q (q (w 0x1694074825d0b22 0x39c2c88003050e 0x200406d8838805b 0x125c06240e7805a) (w 0x16a43448b8d0256 0x211c0d1868f11de 0x3c201801f03ca 0x39c2e680c58bd2)) (q (w 0xb426584611002 0x1b4c566805881cf 0x4043b3412d801e 0x5ea0d0c72902f7) (w 0x7dc401872913fe 0x69a0bdc00d050e 0x9dc11f82450a92 0xf3402c85b50b72))))) (q (q (q (q (w 0x1f841b284f30706 0x220c0d180570372 0x342c8817b05e6 0x3c230802d01ce) (w 0x14e0298838805b 0x15e416851f0251 0x100c08587910039 0x39c2168a7c81cf)) (q (w 0x100c5a5842300ae 0x11843ab84691002 0x151c20640e7805a 0x22742f0817d0196) (w 0x164400688870186 0x9438c40cb801e 0x11a43a2875303ee 0x9623080cb030a))) (q (q (w 0x118406582050309 0x9601680e7004a 0x1f8402c84f30101 0x10b4093818b0372) (w 0x2d2c0fb80818806 0x1644012840311ee 0x118401680e7001a 0xb609a80d8804b)) (q (w 0x39e3b380cb853a 0x4ac14e88690549 0x23dc53e882501be 0x125c06d8839003e) (w 0x2a74416802508c2 0x148c412410b905a 0x42e012810b003e 0x102449282f10b71)))) (q (q (q (w 0x13c401a87cd00b2 0x17a42ec81278b2e 0x183c508827906f2 0x11a43ab84cb1466) (w 0x940858801105a 0x94293800f08c2 0x3043ad81268217 0x73c2968825006a)) (q (w 0x7044a04127905a 0x178461a817c8253 0x30e00785b30186 0x5ee00687e11585) (w 0x12e2f080c30095 0x2b8c17e82f91915 0x20bc3b7804d1206 0xa3c3f288290096))) (q (q (w 0x119c231846102f6 0x8a400684690ea2 0x42c012846102f6 0x12c29380248097) (w 0x1784061868e804b 0x202025c4030b66 0x3420188f71696 0x55440a40818b22)) (q (w 0x42e00685270187 0x32a0bdc0171025 0x207440b872d0142 0x125c2c883b90ed6) (w 0x12e00782f30096 0x164402583b90fed 0x2ae42d187f68097 0x1a34085804b01d2)))))) (q (q (q (q (q (w 0x63c01284610716 0x32e604872c8097 0x7d20c2c3ab0ca1 0x12c2c880cb0216) (w 0x12e2c883b9004a 0x23c2065c00d1979 0x291c3fb410b83ce 0x24ec3a640818102)) (q (w 0x11840408a4706de 0x2072040c04b004a 0x204c1a5817d063a 0x5b400688150a46) (w 0xbcc59381f7092e 0x8a20b6c00f0fee 0xd4440f417d8a4e 0x2c9c29684bb096e))) (q (q (w 0x3429387fb05e6 0x168a0d1c00f02da 0x5b60b681a301d2 0x1d44028828f070d) (w 0x5b40fb800d0a4e 0x94230804b0102 0x19d4427863a8097 0xa3c39b8773063e)) (q (w 0x2bba0b6c04b0103 0xa4428d8717038a 0x20c54a848704fe 0x15b20d1c497096e) (w 0x1b3432883a50756 0x2a5433d8447096a 0x1a2c38b8291063e 0x20c440d84610346)))) (q (q (q (w 0x1b3a0d3c18f0fda 0x1834041819b0d5e 0x27bc1b984c903e6 0x152c2a6882d06c6) (w 0x9440d8773034e 0x5b6007816d0096 0x20e20d3c56f10bd 0x9440d816d0062)) (q (w 0x4a2018c04b08c2 0x20e424b883d01be 0x12f4041809b0246 0xa3c01880251036) (w 0x76c02a41298096 0x2dfc5c7823f048a 0xbdc0d881b5019a 0x118401881c30252))) (q (q (w 0x20c04c84b71846 0x15602580251036 0x2e4052806117ed 0x308c04c80550116) (w 0x20c25b84bb0386 0x12c01880251036 0x17542d5865080ab 0x2a5433a854f10fa)) (q (w 0x15438b8291063e 0x12f404188390742 0x63c3f68831092e 0x15602580251036) (w 0x15b422384b50309 0x20b2030c54d161a 0x21d409580611592 0x19ec427887d0d9a))))) (q (q (q (q (w 0x1c5c148831f0cea 0x63c3f688310d16 0x15427183dd0ee6 0x9440d81c308c2) (w 0x20e202ac04b0062 0xc40e180550f8a 0x94025881b08c2 0x15649e87368063)) (q (w 0x37c07e81d11001 0xc43ab80619276 0x96012804b1036 0x1d2018c9b90edd) (w 0x31441c404b9172 0x1dca03ac49301b6 0x1d440080f71486 0x1cdc01280550eae))) (q (q (w 0x1d6108877280ab 0xc1a045c00f0499 0x3c3694099801e 0x2e60078986814b) (w 0x16a062c00f09d5 0x3c098405b801e 0x3e00788ee819b 0x22cc43e81a70829)) (q (w 0x43a094c6270c4a 0x26dc0ad831f03be 0x213c483862d0cea 0x18ec09a86690cda) (w 0x1cdc07b82d9053a 0x15400b88010ee6 0x3f449c40558102 0x20617f80571002)))) (q (q (q (w 0x1d5a087c4c30425 0x93c02940818102 0x156c400405380aa 0x209433b807d120e) (w 0x14c17f81411286 0x1d5c02a881b0102 0x24a029c75700c2 0x10420f40618952)) (q (w 0x1dcc0308ae30ad2 0x1540128b611002 0x206c41c854d00a6 0xe4401085fa8083) (w 0x6dc24e80b1015e 0x52426a820b027e 0x184c45c896f059e 0x19d433d867d109e))) (q (q (w 0xa741488c7f07ca 0x1c5c062821a8043 0x154c37583a10042 0x20c43f68025021e) (w 0x8602a80530b2a 0x2543c780b7152d 0x31fc13f87170382 0x213c17b8675063e)) (q (w 0x4ac09182cf01b2 0x24414e87730042 0x206c293805500a6 0x2e52010c82d0082) (w 0x70c2198b8f0346 0x153402a80530042 0x31fc38b4041905a 0x213c0418675117a))))))) (q (q (q (q (q (q (w 0x4ac09182cf0136 0xa7441c848d0082 0x6402a80530042 0x6650d80550042) (w 0x2b3a010c4a90699 0x2d840a1813f183a 0x291402680210142 0x14c41887ed004a)) (q (w 0xd8c02a838307ba 0x27bc24340418032 0x20e43b980411036 0x24407f824f0706) (w 0x10600c836300aa 0x6402a81651465 0x88409340818082 0x2040c480410a0a))) (q (q (w 0x6602a80530032 0x1fda020c8911005 0x1441c340539812 0x5c3fd81550ea2) (w 0x78a00bc28f001a 0x96406780a5079a 0x29441a287e102ae 0xf7401040518806)) (q (w 0x2c841c1876f0256 0x220c12d800f00fe 0x164400684030f4e 0x8401887fa8043) (w 0x1cc4417893d0ea2 0x860128019001a 0x14439781010ed9 0x1bf2018c54d0a3e)))) (q (q (q (w 0x3b403581d5046e 0xc07b812902c6 0xf9407581ea80ab 0x1c6c58780610dfa) (w 0xc0d080550e66 0x6401280310a9a 0xc5c02880408063 0x6401080310e72)) (q (w 0x147c028817a8043 0x84396881500a6 0x1822010c019001a 0xee40104031811e) (w 0x6414380190b22 0x1060068cc48043 0x8600c810b0041 0x4b2029c0c5087d))) (q (q (w 0xd0c3c781ab08a6 0x5340b3801d012a 0x16440e080530296 0xd041a181f880a7) (w 0x14c2c28409025a 0xc62029c08d11e2 0x26026840f0012 0xe8421d80070149)) (q (w 0x135409588e7092e 0x80c43a89230dea 0x19f4427887d1172 0x1c540c183e50cea) (w 0xbe417f875100a6 0x205400482f705fa 0x20bc3fd828f002e 0xc006842b1052))))) (q (q (q (q (w 0x149c2c8807d03ee 0x16442cf85e103ee 0x1e01280190042 0x3440f852d03ed) (w 0x8400381f70a4e 0xffc02b40078032 0x2002004c007101e 0x203c0048017800a)) (q (w 0xa740364009800e 0x1fac13081b28033 0x45c17b81770926 0x5143ab80d90c3a) (w 0x243b984a30152 0xa74003880f0996 0x1c4078017003e 0x1d5c0548772803f))) (q (q (w 0x22010c007101e 0x9600f881b099e 0x1bf40128a371071 0x21dc336866f12e6) (w 0x2004364812b0ee6 0x7c40d8009101e 0x15546504025800e 0x2440028024809b)) (q (w 0x24003880f0042 0x1d8c0f680cc804b 0x7c40d8009000e 0xea004c021004a) (w 0x1e200fc009000e 0xc3cd862d0c5e 0x1f418b4021906a 0x20bc40180210e72)))) (q (q (q (w 0x1424c849f0942 0x3bc3274021801a 0x15dc2bd811a804b 0x6440f40538b3e) (w 0x1fc4209882f00fa 0x3400180071052 0x284c18d40198012 0xbfc05487750a9a)) (q (w 0x840128019003e 0x2200cc01f0012 0x1d6200cc019050e 0x343a88933050e) (w 0x1d2403e81ac803f 0x1c64003874b000a 0x7c004800d0ea2 0x64003874b0012))) (q (q (w 0x91c01288048033 0x6600c874d000e 0x47a00fc02f0e55 0x15dc2bd8169043a) (w 0x1c01d818d0772 0x8617f80090bce 0x962f3848500a5 0x8401285270fe1)) (q (w 0x2400c800d000e 0x13b42f380528043 0x1c3f4874b000a 0x6601080190012) (w 0xa1c09e873f105d 0x1f745a24021801a 0x84398805581d2 0xc5a010c00d102a)))))) (q (q (q (q (q (w 0x24cc002803f0f26 0x16201fc493050e 0xce43b5406187d2 0xec143803f103a) (w 0xec0108009000e 0xfe0048019000e 0xa74167866b1515 0xce438d406b8a9a)) (q (w 0x8414380550e72 0xfc00480190076 0x7645614021800e 0x149c249800d03ca) (w 0x8601080090032 0xfe44e82f701cd 0xfc23086df0ecd 0x343f889330fb6))) (q (q (w 0x1c004803b000a 0xec00280210fee 0x1f6a01fc0070012 0x343f8806b1226) (w 0x2407480070076 0xec002811f12f2 0xfc10a8009000e 0x3401087f10fee)) (q (w 0x1c004803b000a 0x139463f82428043 0xce442784970cea 0x14a01fca63030e) (w 0x84029c5e7091a 0x1f6a02ac0090032 0x30c2468287007e 0x179c00c800d0996)))) (q (q (q (w 0x2401d80550042 0x179c0c6403f800e 0xfc029811f0a4e 0x1c01084cb0186) (w 0x1e00c8009001a 0xc4d588cd0275 0x660a7871a8013 0x14dc29985d31069)) (q (w 0x3dc0e888028043 0xf04003403f81be 0x1560a7876880a7 0x1ae41781131011) (w 0x1b6c29b8533181d 0x1da4089877480db 0x2014089881c80f3 0x202c08988348103))) (q (q (w 0x1c089803e8107 0xbf40388318807f 0x236061875080e3 0x20443ac88711005) (w 0x24e053896e811f 0x2564f784871541 0x19fc03cc22300f1 0x44c403409b8dce)) (q (w 0x9043b740a1904e 0x134c06f8636814b 0x2a611c8092814f 0xc02980a50119) (w 0x572052c0070b36 0x2a740958497014e 0x125c41140a794fa 0x19bc4b781fd0402))))) (q (q (q (q (w 0x2be36d887d0dce 0x166c05280b186c6 0x1b6c43e8021000e 0x8600381130b36) (w 0x22e4373862f014d 0x2ba435640a58dca 0x4e4097800902c6 0x113434980f71056)) (q (w 0x19bc31786051006 0x166c37380a50cfe 0x44c041806b0006 0x2a82004c021000e) (w 0xfc4f784871522 0x840358009103a 0x152004c0070226 0x1c004880b0006))) (q (q (w 0x22406885c28043 0x2a201fc48d03ba 0xfc3fa882b1016 0x19fc337860510fa) (w 0x14c37386db0e96 0x8440280070b36 0x26c2cd40218012 0x2401080071016)) (q (w 0x242d780068013 0x23d41298b488013 0x1d4201fc0070043 0x3dc07787fb10e2) (w 0x1814010405381be 0x1c029859b0dce 0x3bc057808e8043 0x181401f80df01ee)))) (q (q (q (w 0x44c215859b0dce 0x240108363000e 0x25740ef81bc8043 0x3dc3fa82fd17fe) (w 0x166c3738605007e 0x843e483ff0012 0x166a004c007053a 0xfbc03040218162)) (q (w 0x14e2988006807f 0x60440540098012 0x23e292800680c3 0x2204dc0330fb5) (w 0xcc4014009811e 0xf4402e890e811f 0x121c55080890816 0x1cac003811313de))) (q (q (w 0x2400380f90012 0x8041508670814b 0x243c3078a110a96 0x1ce438d80a50e5a) (w 0x24003872b0226 0x296004800701f2 0x294053c0050179 0x922004c0070012)) (q (w 0x165c02e80c10816 0x1c298800880bb 0x25604880948013 0x14ac0048c99100e) (w 0x2a0c04940a5800e 0x213c43e82850ac6 0xbfc32e86a5081e 0xe0a054c55b01fa)))))))) (q (q (q (q (q (q (w 0x1a2057c35f07ce 0x741b3822b04fa 0x4ac0438433020e 0x16644b788750402) (w 0x1a60048091000e 0x4c1f9805f0139 0x77c13f80e5055e 0x2444ae8319129e)) (q (w 0x1f427881a5006a 0x5fc0d7405f8012 0x13ec0094087820e 0x67c1158b6d1406) (w 0xbdc65780870376 0x213c483867500be 0x2bc02c80690cd2 0x2a43a581c3091a))) (q (q (w 0xcc3fa87db006a 0x202c0fd807d0122 0xd60528009000e 0x29401a80ff0011) (w 0x20a4054808c806b 0x2403e87fb00d6 0xd4003852b103e 0x17e0148006806b)) (q (w 0x1a62e680770069 0x1c0028029011d 0x1dba034c03500d2 0x166c373866f10ee) (w 0x1a601a800700d2 0x1b9c33f866f0449 0x17c041806b8b36 0xad202fc0070a0a)))) (q (q (q (w 0x240ac82b30056 0x28ac20187088057 0x24c13685d7092e 0x13c0ea802b05f2) (w 0x21f43ef8071059a 0x4ac33f866f0c0a 0x166c59f86e70db6 0xa74208850500d2)) (q (w 0xae02f85cd000e 0xc17f84730c3d 0x13e14e800902b2 0x89202fc9a30025) (w 0x1b9c33f866f00c2 0x18600385050b36 0xac019883500d5 0x182015c0070a0a))) (q (q (w 0x8601580070042 0x1d3a015c007044e 0x24201807d168a 0x1b42cd40618056) (w 0x1a60038003029e 0x21f413781d50001 0x1b9c36d86e30cde 0x148403087670b36)) (q (w 0xa74003800902b2 0xac215804f00d2 0x601080690ede 0x10ac00385250069) (w 0x20ba000c0010056 0x44c01080010a4a 0x602980070056 0xf5c11e860f06a5))))) (q (q (q (q (w 0xafc05c86d90a72 0xd8c2cb800b029a 0x2a6c0248734800f 0x1fc1c04009827a) (w 0x41a2803906ca 0x13d429281bc8017 0x4014800b01e6 0x4090400b8a62)) (q (w 0x400580648043 0x82015c0510017 0x2ac2d240218b1a 0xd600080f3017e) (w 0xd40068b290e61 0x94123807d0076 0x1ce201cc02b0016 0x2c03e8039050e))) (q (q (w 0x12601a800a8073 0xfc09e81e10e29 0x24cc1a2805b02ae 0x32f4000800d0942) (w 0xe40248025001a 0x96005802b0076 0x22a2015c5270069 0x34015882f1742)) (q (w 0x1caa005c00b004a 0x166a012c001033a 0x21410c402b828e 0x6439c4035803a) (w 0xe639b87330066 0x4001800b03a6 0x13e05a877e8093 0x66404c80e30115)))) (q (q (q (w 0x1ec023813704aa 0x66c04c40518002 0xd40428231026e 0x407d8051003a) (w 0xe0c482804e80a3 0x11c09b8067157e 0x3fc048847d006a 0x132c00080f301f6)) (q (w 0x2c01c80250092 0x12629880398006 0x2b41b18af700e5 0x286a027c82d0312) (w 0x13a029c5cd02ca 0x14c027c8390a4e 0x12440787370072 0x74c07980508073))) (q (q (w 0x132c2f485310002 0xe4053800b0066 0x5e01c800b002e 0xcc40187fd0011) (w 0x1d9a004c003000a 0x2c0198803038e 0x12641a80788073 0x126c325854d0419)) (q (w 0xc0c3f18a830f3e 0x14e000825108ce 0x12940598c0b1449 0x4e40298aed09b2) (w 0x7bc18d83fb0546 0x19fc0ea831f146a 0x22cc373862f0cde 0x22e436d887d0dba)))))) (q (q (q (q (w 0x124029c59b0dca 0x166c373867f0066 0x24298800b0072 0x2600580170006) (w 0x295c5ae860308c9 0x4e4356877b004e 0x11a40ae8163025e 0x1afc52b8464804f)) (q (w 0x9c316862f0cfa 0x80428d8012804f 0x2734428827f0522 0x28c0704039826a) (w 0x19b400e88b90086 0x161c1348a5d07f2 0x37c07a82c90536 0x119c16f87730072))) (q (q (w 0x20c4005880108c6 0x1dca021c00101e6 0x407980398072 0x6540cc801280b7) (w 0x22438b801d0116 0x9a427483f9034a 0xb5c16f82c90b0e 0x16c06f800101e6)) (q (w 0x2400180170086 0x10c60980388087 0x200400b815901e6 0xe600080090016) (w 0x149c4c7858b1059 0x1dcc147880f026a 0xe40058801000a 0x12a004c009002e)))) (q (q (q (w 0x31141b040178c5a 0x15e4250828901e6 0x244c0eb803b0fb6 0x400581e90622) (w 0x1ca42cc800b0452 0xe6000800b1296 0x22021c9131005 0x8d439840398072)) (q (w 0x42c8800d0622 0x166401c8005003e 0x2c0be40398012 0x23c405f85990097) (w 0x8cc478405b8002 0x19f44c840618002 0x184107876f002e 0x3447880bf00b6))) (w 0xbc0010b32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,67),(2,712789),(3,9371986444118106775687),(4,16644874337),(5,1876181),(6,2040039),(7,118210855846020),(8,117112150016204),(9,792724804889280552),(10,123159665344608),(11,9187509991226034634777),(12,45943867163344466403147800),(13,7896161296495799861273),(14,9798992004),(15,117655797940248),(16,17114800168),(17,153933305790469),(18,1031441968183705624),(19,144295842289554138325247277876589346586640),(20,14295179351),(21,123153423269913),(22,32988704530457),(23,117658012811350),(24,123708212650024),(25,17114497145),(26,69520023768334763987877928),(27,123153825923159),(28,15368724504),(29,16711860310),(30,69825498636313),(31,14631444625),(32,16711974953),(33,1121512867796861012),(34,3468379716069084962823),(35,828759099466383400),(36,11807060190756818567193),(37,125902135132201),(38,140203236384934),(39,9150616503080562130985),(40,1153022670683709480),(41,38387859321726211537043481),(42,64682217367371218611257410),(43,136354878627960),(44,14631420108),(46,1144041314314887383),(47,1441243151230631976),(49,140203236532439),(55,3579051193655401619481),(58,9150157083689821634585),(63,9195020328),(64,1008875593884500054),(69,12483674284),(70,126450683084828),(71,116556689252436),(72,10268778536),(74,1040455223410368552),(75,123709689479301),(77,117661972283513),(80,1026889992394014806),(81,193520556695583),(83,83571004596248),(89,6896712543703496560643748416135188),(92,1040453574142902404),(95,136901613223976),(99,423355409080950803),(100,139654687866981),(101,136904230830121),(105,172881056715544448626274825735525498036244),(106,13909871918819610230809),(107,1153058958862680236),(109,17114521813),(110,1031448024155627655),(121,125905154768936),(124,126454038732824),(125,828752501658509364),(129,32039854985043497655418929),(130,207993875794555023565875363844),(132,84122639949876),(134,86321663098932),(136,117107988783156),(138,86321931657268),(140,84122639835188),(142,117108257234996),(143,117661972496408),(146,117107988668468),(153,1950181792074694681),(155,828753601908244520),(167,4686017988557764313119),(168,153933708468232),(169,8302034750494611742760),(175,140202162692303),(176,69826371018774),(181,9445849975558692634744),(185,738665108968112167),(188,136903559782486),(197,1108003719927685270),(200,97318390079528),(201,95118829191208),(202,97318524297256),(203,90718635196456),(207,127004801294376),(223,1288081172555046926),(227,572023679639347225),(228,101716034101288),(230,7140250064340820585500926894383129),(233,101715093651496),(234,25636626539),(244,140754199715892),(248,11806461201007570575385),(251,136903627317288),(255,140752790970581),(260,6912622639),(267,1121519459296346153),(272,14832746653),(276,116556286443604),(277,130857386958888),(278,67706635002884023475404840),(279,76775239163239235867951200),(285,6789122479188067000360),(295,1148544913002143784),(304,15906668685),(313,126459139006494),(320,8523538463),(332,125352446558295),(354,846777896961998900),(356,846774597487591476),(357,846777896022474804),(360,136901614051380),(367,12684861492),(368,990909030103982132),(372,1153058958325555252),(385,32038784983802034472189980),(386,968391031027605556),(391,990910129816969268),(392,136903627317300),(405,7268863942936511954996),(407,118211795263540),(409,990910129816936500),(423,140752186482740),(438,227055661408287),(442,1112492474402766900),(479,117110337675316),(490,1148544363917926552),(497,1585320400853245969),(501,1013430326977044532),(504,1008921227375681692),(523,121510330744989),(548,1117014217918627960),(552,8523364126693675565190),(554,126450682503191),(555,1148541610239361144),(557,77077101642719676408676486),(574,968375085693083700),(575,126454038568984),(577,123709353992340),(579,15101280465),(612,130857387475110),(651,1026937276561793160),(653,1116968032187777040),(691,1148543264406282450),(705,1819512527667970077),(737,125358687854678),(751,968389928563171462),(754,17114800353),(763,1823994134176776196),(767,15301812254),(771,126454038077464),(774,130857387704535),(781,423386195809214484),(788,3449113),(801,3547423),(823,3547447),(831,3547457),(835,991273),(840,436899747228540953),(880,114362363879569),(902,75566055071188231870718099),(945,136353804877944),(946,127007485730952),(957,1589821251701121029),(962,139653278580857),(974,125358553636948),(993,8265109703064537825376),(1002,2150158270771006118231380328521732),(1005,139652339761278),(1016,126458200227942),(1036,125358687854692),(1063,3383607),(1067,175928101806101),(1068,3579051193653321211926),(1071,210015244730471),(1076,227057674731542),(1086,3383679),(1107,140204444491960),(1113,3416405),(1116,3514721),(1127,66522131382292),(1137,9150274193224595308596),(1139,262470492037476332793191841836),(1144,16711868600),(1152,6510329873),(1154,13758939272),(1161,17114800312),(1177,572013784035155993),(1253,170426852696089),(1271,127008694296791),(1300,1585320401255964703),(1302,69825498669141),(1304,20803952659),(1305,16644866089),(1308,1261054626988498963),(1314,1116962534630105183),(1315,16711950551),(1321,1720545490481061935),(1323,193520556744781),(1326,170427658002457),(1330,127008492937426),(1339,2621629),(1340,108312969494662),(1345,210015244632123),(1356,176480139853846),(1363,4685909895568832045081),(1367,436895895179730969),(1376,122060220211335),(1383,1026937276561686660),(1394,1026874047126118425),(1414,210015244574814),(1435,127007553347720),(1458,16711950520),(1486,47831977345055),(1545,9150287705672744869909),(1577,572010484829167641),(1599,2621457),(1612,125359358943328),(1630,126458870366249),(1631,126459138834473),(1633,139653412798505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c3fa89330085 0x2fc0018039002e 0xea021c0010012 0x2c3ed405b98a6) (w 0x2fc021805b1226 0xc0048039002e 0x1401d40438002 0x1fc4293804280b7)) (q (w 0x34001800b002e 0xb12004c0390012 0x416440178002 0x10e00082ca8073) (w 0x442030c0010211 0x408c40658002 0x1a6000812480cf 0xb82035c00105bd))) (q (q (w 0x4471406d8002 0x1ce00082e880e3 0xc0a03bc0010609 0x408240798002) (w 0x1f6000830e80f7 0xcba041c0010655 0x419940858002 0x226000834e810f)) (q (w 0x7a2049c00106e9 0x418840998002 0x296000847c813b 0xfaa054c001077d) (w 0x416840ab8002 0x2be0008114815b 0x432058c0010239 0x405f40b58002)))) (q (q (q (w 0x2f600080f2816f 0x65a05fc00103a5 0x40c940c18002 0x600080fa8187) (w 0x2fc00080dd0069 0x14a440d4001817a 0x2dc4784035813a 0x7dc2f48050818b)) (q (w 0x3362e680bd017e 0x17340048035045d 0xac004872d019a 0x31440d402b8012) (w 0x206a01ac0090056 0xd4004802b0196 0xac00480148057 0x407c40158016))) (q (q (w 0x31439b402b802a 0x17400a80010056 0x233a015c0150b9a 0x2343fd80f108aa) (w 0xac004800b0a4a 0xcd46098418806b 0xc40a9807908da 0xc7c38b828b0206)) (q (w 0x213c459867518fe 0x297401682090cd2 0x15c42d58497096a 0x564541885f161a) (w 0x153409a81611062 0x272c28d8172805b 0x19fc3378c7f063e 0x20b43b9802d0dfa))))) (q (q (q (q (w 0xc00580351002 0xac00a80c5017a 0xae00a85cd00ba 0x291c416402d8d0e) (w 0xb400a802b0a4e 0xae00a85cd00ba 0x1d9c13f82011739 0x2fc0488047026e)) (q (w 0x2c3fa80bd023e 0x1da200dc00b0036 0x166c373867f03e2 0x6c002880b004a) (w 0x2d9200dc02b0006 0xb60058801016e 0xb4018c05b0ec5 0xac00a800b0036))) (q (q (w 0x12a00dc531002b 0x6c00580150062 0x23c40040158056 0x1ce402e80008037) (w 0xae012800b0066 0x2016c0811035 0xac41c873700c6 0x6004802d004a)) (q (w 0x166c373867f0091 0x9600a800b0066 0x20e4031815907a9 0x240168025002a) (w 0x2042000c0150002 0x4012c80f0066 0x6c00280150016 0x2072000c00b002a)))) (q (q (q (w 0x5400080090042 0x31445387da8057 0x2c00080b70056 0x13c2988001802a) (w 0x540128001002a 0x1400d40258016 0x2e0058015004a 0x2c00680091979)) (q (w 0x5466140098002 0x1794000800b001a 0x1362000c00b0012 0x189434d86b50166) (w 0x2e04d80308013 0x7200ac7330031 0x8b200cc06500d2 0x6a4049401b817e))) (q (q (w 0x8ea012c16f0316 0x52c041801d0352 0x100c20b8025029a 0x2fc03b80870162) (w 0x52c042801c804b 0x2c4012801b029a 0x560018014803b 0x400a8a330039)) (q (w 0x71c00085fe802b 0x29e40284015802a 0x9400d814d0296 0x2c42e685e9017e) (w 0x4519873700ee 0x15c3b2816a8037 0x31fc38b8ae50a36 0x21a433a831b05ee)))))) (q (q (q (q (q (w 0x43b981350952 0x17342f480150036 0x2004000879c802b 0x42e14015802a) (w 0x326200ac015101e 0x5600a881b0002 0x10a00dc0551009 0x2fc228851714ee)) (q (w 0x14bc048800706c6 0x438d876d04e6 0x1b9c33f84110b9a 0x1b6c43e81d5029e) (w 0x1e00180150b36 0x184033800f0a2d 0x3e000809102e2 0xb4c060820100bd))) (q (q (w 0x244007812b0f86 0x204c208852f017e 0x1b9c337867f0e5a 0x5400380010b36) (w 0x35c2db808a800f 0x3e0008191032a 0x40018ae500a5 0x1c2cd86e70266)) (q (w 0x2a6463f4007802a 0x5c438b812b003b 0x11a012c0af0382 0xe0c01280c107e2) (w 0x2941b18a45159e 0x147c05f8091105a 0x206c41284111466 0x1c00a80010e6e)))) (q (q (q (w 0x1dcc04f81be804b 0x3c01f86430176 0x175438b851b0dfa 0x2914044806b1202) (w 0x172c03982610b52 0x1d4000846100d6 0x3e2e6881b0bd2 0x239c2fb877b07c5)) (q (w 0xae23482fb0b06 0xc655380d300dd 0x239c09c833710b1 0xae18082fb0056) (w 0x22cc31488b90399 0xd633b86790cfa 0xc7c529802b004d 0x21f45188031006a))) (q (q (w 0x2a9c2528009109e 0x3c3ab8c1308d2 0x940ac8ae5145a 0x1c41888251036) (w 0x1e0008003002a 0x1f64407880b0035 0x260628007800e 0x26004803b000d)) (q (w 0x340048ae50c0d 0x1c0568001000e 0x3e00385910b4a 0x204c0048217000d) (w 0x1caa007c001001e 0x3c017880515ca 0x400385990012 0x414c8824800f))))) (q (q (q (q (w 0x3e05387368013 0x16fc0364015817e 0x169404c857b0126 0x1b8419f80588037) (w 0x20b40e5803f0eca 0x2404881750a3e 0x17a40ff800f0162 0xa400a80a90b9a)) (q (w 0x1a007c001000e 0x14b40074015807a 0x2600380150012 0x14004879d1001) (w 0x2092004c001000e 0x6a007c0011032 0x439780ad0162 0x2c405b801a804b))) (q (q (w 0x94006851f0e62 0x9200dc0150012 0x5400d80090a5a 0x1fe428f8228802b) (w 0x1664003842b00b6 0x2600080150012 0x1e0048037000d 0x177a004c0d50b35)) (q (w 0x5653280b91582 0x209200dc52b0e6d 0x9628f80010a4a 0x201c3978095103d) (w 0x25441640278002 0x1c013852b003e 0x9400380270036 0x7a00dc0011466)))) (q (q (q (w 0x7e00d8599013a 0x3400f847f0e5d 0x2200dc0010036 0x6c29580011042) (w 0x146c24b801c8013 0x1dcc1c18135002a 0xd8c4f78487012e 0x564003851f105a)) (q (w 0x400488250036 0x314004c0011466 0x14b40008cbe802b 0x26004800d002a) (w 0x24403852b101d 0x2440381790002 0x14ac00740098002 0x3e2cc80090856))) (q (q (w 0x3c412800d197d 0x2fc39b400d8002 0xa040044015816e 0x1a004c00f0ee6) (w 0x1e00480b716ca 0x1e003852d0019 0x1b4214833f0021 0x2620880710892)) (q (w 0xdb430d867510ad 0x1ea006c4a30d22 0x186c31280c70046 0x4f4251800d06da) (w 0x3e20b807c801b 0x6e00080070f09 0x4003852b0141 0x7e0148032803b))))))) (q (q (q (q (w 0x9e02c8487166d 0x6e00d801f0039 0x203c012824f1059 0x1c00d87371072) (w 0x203c0af800e803b 0x3e003801b1072 0x2d400b81c90071 0x183411584c90b0e)) (q (w 0x67c22d401786c6 0x151c009870d00b2 0x1e4172808b0186 0x94413f82850a36) (w 0x20c418d831f18fe 0xd8c00e818f02b2 0x1cc2ec85c90aae 0x20e42d985550442))) (q (q (w 0x20b4407806b002e 0x4e003801b004a 0x28a40518a570fa9 0x272c0a88a390046) (w 0x19f442786291172 0x4d400986750cf2 0x8a441880030ee6 0x74007801b004a)) (q (w 0x3c031802c801f 0x203c012882d1072 0x1dca007c0070036 0x18c114802d155e) (w 0x20e4012882d01b6 0x6c0078757101e 0x22007c007003a 0x5d405481cb0eca)))) (q (q (q (w 0x132c012882d0122 0x6c39b80b1002a 0x2e00582288013 0x6c21580250012) (w 0x542004c007001e 0x341b68625008a 0x2420887730946 0xe00d8003001e)) (q (w 0x9400180050451 0x9a001c01b001e 0x2ac05880910906 0x206c012882d0e6e) (w 0x159a002c01b0006 0x1fc02689050022 0x115c00c819f06ce 0x206c012882d1072))) (q (w 0x6c00281590006 0x9400580070002 0x1c00d800f0856 0x1c41380c90007) (w 0xe00180210002 0x400180411465 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h64 h79 h100 h108 h120 h122 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4121,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u57 Z2080 57),Z3333⟩,⟨Z178,(R u32 Z1187 32),(R u126 Z2365 126),Z3620⟩,⟨Z481,(R u32 Z1514 32),(R (R Z2591 u116 116) u122 122),(R Z3897 u79 79)⟩,⟨Z654,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2940 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,Z995,(R (R Z2164 u108 108) u122 122),Z3427⟩,⟨(R Z323 u5 5),(R u57 Z1245 57),Z2388,Z3715⟩,⟨Z503,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u52 Z2649 52),Z3922⟩,⟨Z698,Z1905,(R (R Z3100 u116 116) u122 122),Z4012⟩⟩,⟨⟨Z87,(R u85 Z1064 85),(R Z2221 u108 108),Z3465⟩,⟨Z405,Z1328,Z2420,Z3773⟩,⟨(R u27 Z528 27),(R u100 Z1750 100),Z2753,Z3943⟩,⟨Z814,(R u37 Z1959 37),(R u126 Z3204 126),Z4037⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),Z2329,Z3566⟩,⟨Z460,(R (R Z1443 u91 91) u96 96),(R Z2482 u108 108),Z3861⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u100 Z1798 100),(R Z2856 u120 120),(R Z3964 u79 79)⟩,⟨Z894,(R u56 Z2025 56),(R u126 Z3291 126),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R u121 Z2102 121),Z3351⟩,⟨(R u100 Z183 100),(R u32 Z1196 32),(R u126 Z2369 126),Z3641⟩,⟨Z488,(R u126 Z1536 126),(R u52 Z2601 52),Z3901⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1874 37),(R u121 Z2944 121),Z3996⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4148,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1023,(R (R Z2169 u108 108) u122 122),Z3434⟩,⟨Z360,(R u121 Z1271 121),Z2392,Z3722⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),(R u52 Z2656 52),Z3929⟩,⟨Z713,(R u37 Z1910 37),Z3105,Z4020⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1069 85),(R u37 Z2285 37),Z3500⟩,⟨Z429,(R Z1339 u122 122),(R Z2433 u79 79),Z3823⟩,⟨Z534,(R u100 Z1754 100),(R Z2802 u120 120),Z3950⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1970 37),(R u126 (R Z3209 u122 122) 126),Z4042⟩⟩,⟨⟨Z139,(R u21 Z1133 21),Z2342,Z3574⟩,⟨Z466,(R u21 Z1455 21),(R Z2486 u108 108),Z3866⟩,⟨Z597,Z1808,(R u56 Z2875 56),(R Z3971 u79 79)⟩,⟨Z903,(R u100 Z2044 100),(R (R Z3315 u96 96) u120 120),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z2117,Z3388⟩,⟨(R u100 Z187 100),(R u56 (R u32 Z1202 32) 56),Z2373,Z3661⟩,⟨Z495,(R u126 Z1546 126),Z2636,Z3908⟩,⟨Z678,(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4156,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1039 u116 116),(R (R Z2194 u44 44) u59 59),Z3441⟩,⟨(R Z378 u16 16),Z1294,Z2400,Z3747⟩,⟨Z516,(R u101 (R u65 Z1703 65) 101),(R u56 (R u52 Z2665 52) 56),Z3933⟩,⟨Z721,(R u101 Z1934 101),(R Z3129 u62 62),Z4025⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1078 21),(R u101 Z2310 101),Z3519⟩,⟨(R u65 Z441 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2457 u16 16) u44 44),Z3832⟩,⟨(R (R Z561 u79 79) u91 91),Z1758,(R u56 Z2815 56),Z3954⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1988 101),(R (R Z3232 u59 59) u64 64),Z4047⟩⟩,⟨⟨Z155,(R u85 Z1156 85),(R Z2353 u62 62),Z3602⟩,⟨Z472,(R u85 Z1484 85),(R u121 Z2516 121),Z3875⟩,⟨(R Z615 u108 108),Z1817,(R u57 Z2925 57),(R Z3976 u79 79)⟩,⟨Z923,Z2052,Z3321,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z988 u91 91),(R Z2142 u58 58),Z3412⟩,⟨Z288,(R (R Z1232 u96 96) u120 120),Z2383,Z3670⟩,⟨Z499,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2644 u116 116),Z3918⟩,⟨Z690,(R u101 Z1894 101),Z3052,Z4004⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4166,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2217 u108 108),Z3452⟩,⟨Z401,(R (R Z1314 u28 28) u58 58),Z2411,Z3760⟩,⟨(R u27 Z520 27),Z1730,(R u101 (R u85 Z2736 85) 101),Z3939⟩,⟨(R (R Z745 u16 16) u31 31),(R u101 Z1939 101),(R u126 Z3187 126),Z4029⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1107 85),(R u101 Z2317 101),Z3525⟩,⟨(R u65 Z449 65),Z1436,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3854⟩,⟨Z565,Z1785,Z2851,Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),Z3245,Z4083⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1168 85),(R u126 Z2358 126),Z3616⟩,⟨Z476,(R u32 Z1501 32),(R Z2566 u58 58),Z3883⟩,⟨(R Z642 u5 5),(R u100 Z1857 100),(R u121 Z2936 121),Z3982⟩,⟨Z930,(R u57 Z2067 57),Z3326,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4123,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z941 27),(R u121 Z2093 121),Z3337⟩,⟨(R u100 Z180 100),(R u32 Z1190 32),Z2366,Z3632⟩,⟨Z483,(R Z1525 u62 62),(R (R Z2593 u116 116) u122 122),Z3898⟩,⟨Z663,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4143,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u52 Z996 52),(R (R Z2166 u108 108) u122 122),Z3428⟩,⟨Z333,(R u57 (R u27 Z1248 27) 57),Z2389,Z3716⟩,⟨Z504,Z1659,(R u52 Z2651 52),Z3923⟩,⟨Z699,(R u37 Z1906 37),(R (R Z3101 u108 108) u122 122),Z4015⟩⟩,⟨⟨Z88,(R u85 Z1065 85),Z2222,Z3467⟩,⟨Z406,(R Z1336 u122 122),Z2425,Z3774⟩,⟨(R u27 Z529 27),(R u100 Z1751 100),(R u126 Z2796 126),Z3944⟩,⟨Z816,(R u37 Z1960 37),(R u126 (R Z3205 u122 122) 126),Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1129,Z2330,Z3569⟩,⟨Z462,(R (R Z1445 u91 91) u96 96),(R Z2483 u108 108),Z3862⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u100 Z1799 100),(R u56 (R u52 Z2866 52) 56),(R Z3967 u79 79)⟩,⟨Z897,Z2026,(R u126 Z3293 126),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R u121 Z2106 121),Z3357⟩,⟨Z184,(R u56 (R u32 Z1197 32) 56),Z2370,Z3644⟩,⟨Z489,Z1543,(R u52 Z2604 52),Z3904⟩,⟨(R Z669 u69 69),(R u37 Z1875 37),(R (R u121 Z2945 121) u122 122),Z3997⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1029,Z2170,Z3436⟩,⟨Z363,(R u121 Z1280 121),Z2394,Z3724⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),(R u56 (R u52 Z2658 52) 56),Z3930⟩,⟨Z718,(R u37 Z1913 37),(R u57 Z3117 57),Z4021⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1073 85),(R u37 Z2287 37),Z3501⟩,⟨(R u65 Z434 65),(R Z1340 u122 122),Z2435,Z3826⟩,⟨Z542,Z1755,Z2806,Z3951⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1985 101),(R u126 (R Z3210 u122 122) 126),Z4043⟩⟩,⟨⟨Z141,(R u21 Z1141 21),Z2344,Z3575⟩,⟨Z469,(R u21 Z1456 21),(R Z2487 u108 108),Z3868⟩,⟨Z599,Z1809,(R u56 (R u52 Z2878 52) 56),(R Z3972 u79 79)⟩,⟨Z906,Z2046,Z3317,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R (R Z2138 u44 44) u58 58),Z3395⟩,⟨(R Z270 u5 5),Z1214,(R u126 Z2374 126),Z3665⟩,⟨Z496,(R Z1547 u96 96),(R Z2641 u116 116),Z3909⟩,⟨Z681,(R u101 Z1889 101),(R u121 Z3036 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4157,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1040 u116 116),(R (R Z2195 u44 44) u59 59),Z3445⟩,⟨(R Z379 u16 16),(R (R Z1310 u28 28) u58 58),Z2401,Z3756⟩,⟨Z517,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3934⟩,⟨Z722,(R u101 Z1936 101),(R u126 (R u121 Z3132 121) 126),Z4026⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1081 21),(R u101 Z2311 101),Z3521⟩,⟨(R u65 Z443 65),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3833⟩,⟨(R Z562 u91 91),Z1763,Z2824,Z3955⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4049⟩⟩,⟨⟨Z158,(R u85 Z1158 85),(R Z2354 u62 62),Z3613⟩,⟨Z473,(R u85 Z1490 85),Z2537,Z3880⟩,⟨(R Z616 u108 108),(R u100 Z1845 100),(R u57 Z2928 57),(R Z3978 u79 79)⟩,⟨Z924,(R u100 Z2055 100),Z3322,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R (R Z2143 u44 44) u58 58),Z3417⟩,⟨Z291,Z1235,Z2385,Z3707⟩,⟨Z500,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2645 u116 116),(R Z3919 u79 79)⟩,⟨Z691,(R u101 Z1895 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4006⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1060 85),(R Z2218 u108 108),Z3454⟩,⟨Z402,Z1316,Z2413,Z3762⟩,⟨Z521,Z1732,(R u101 (R u85 Z2742 85) 101),(R Z3940 u79 79)⟩,⟨(R (R Z747 u16 16) u31 31),(R u101 Z1941 101),(R u126 Z3198 126),Z4031⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1108 85),(R u101 Z2320 101),Z3540⟩,⟨(R u65 Z450 65),Z1440,Z2465,Z3858⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1788 u36 36),(R Z2853 u120 120),(R Z3961 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2009,Z3258,Z4084⟩⟩,⟨⟨Z175,(R u85 Z1170 85),Z2359,Z3617⟩,⟨Z477,(R u32 Z1503 32),Z2586,Z3885⟩,⟨(R Z643 u5 5),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2937 121),Z3983⟩,⟨Z932,(R u57 Z2070 57),Z3327,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4124,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u27 Z944 27),(R u121 Z2096 121),Z3339⟩,⟨Z181,(R u56 (R u32 Z1191 32) 56),(R u126 Z2367 126),Z3635⟩,⟨Z484,Z1532,Z2594,Z3899⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2942 121),Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4145,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R (R Z2167 u108 108) u122 122),Z3432⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 (R u27 Z1251 27) 57),Z2390,Z3718⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),(R u56 (R u52 Z2652 52) 56),Z3926⟩,⟨Z700,(R u37 Z1907 37),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4016⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1066 85),Z2276,Z3488⟩,⟨(R u1 Z408 1),(R Z1337 u122 122),(R Z2431 u79 79),Z3776⟩,⟨(R u27 Z531 27),(R u100 Z1752 100),(R u126 Z2797 126),Z3947⟩,⟨Z818,(R u37 Z1961 37),(R u126 (R Z3206 u122 122) 126),Z4040⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),Z2333,Z3570⟩,⟨Z463,Z1447,(R Z2484 u108 108),Z3863⟩,⟨Z592,(R u100 Z1800 100),(R u56 Z2869 56),(R Z3968 u79 79)⟩,⟨Z898,(R u56 Z2031 56),Z3296,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u121 Z2109 121),Z3378⟩,⟨(R u100 Z185 100),(R u32 Z1199 32),(R u126 Z2371 126),Z3645⟩,⟨Z491,(R u126 Z1544 126),Z2613,Z3905⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1878 37),(R u121 Z3026 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4151,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u116 116),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨Z372,(R Z1282 u91 91),Z2395,Z3742⟩,⟨Z513,(R u101 (R u65 Z1692 65) 101),(R u56 (R u52 Z2660 52) 56),Z3931⟩,⟨Z719,(R u101 Z1932 101),(R u57 Z3118 57),Z4023⟩⟩,⟨⟨(R u1 Z99 1),(R u85 (R Z1075 u69 69) 85),(R u37 Z2291 37),Z3505⟩,⟨(R u65 Z437 65),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2437,Z3829⟩,⟨Z547,Z1756,(R u56 Z2811 56),Z3952⟩,⟨Z830,(R u101 Z1986 101),Z3211,Z4044⟩⟩,⟨⟨Z146,(R u21 Z1142 21),Z2347,Z3578⟩,⟨Z470,(R u85 Z1475 85),(R u57 Z2490 57),Z3870⟩,⟨(R Z613 u108 108),Z1810,(R (R u56 Z2883 56) u64 64),(R Z3973 u79 79)⟩,⟨Z920,(R u100 Z2048 100),Z3318,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,(R (R Z2140 u44 44) u58 58),Z3399⟩,⟨Z284,Z1220,(R u126 Z2375 126),Z3666⟩,⟨Z497,(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2642 u116 116),Z3911⟩,⟨Z688,(R u101 Z1890 101),(R u121 Z3037 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1041 u116 116),(R Z2196 u59 59),Z3447⟩,⟨Z399,(R (R Z1311 u28 28) u58 58),Z2402,Z3758⟩,⟨(R u27 Z518 27),Z1712,(R u37 (R u21 Z2719 21) 37),Z3935⟩,⟨Z723,(R u101 Z1937 101),(R u126 (R u121 Z3137 121) 126),Z4027⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1103 85),(R u101 Z2313 101),Z3522⟩,⟨(R u65 Z446 65),Z1434,(R (R Z2459 u16 16) u64 64),Z3835⟩,⟨(R (R Z563 u79 79) u91 91),Z1765,Z2849,Z3956⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4081⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1159 85),(R Z2355 u62 62),Z3614⟩,⟨Z474,(R u85 Z1493 85),Z2541,Z3881⟩,⟨(R Z617 u108 108),(R u100 Z1848 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3980 u79 79)⟩,⟨Z925,(R Z2061 u120 120),Z3323,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,Z2148,Z3418⟩,⟨(R Z298 u69 69),(R u57 (R u27 Z1239 27) 57),Z2386,Z3708⟩,⟨Z501,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2646,Z3920⟩,⟨(R Z693 u16 16),(R u101 Z1898 101),Z3085,Z4008⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1061 85),(R Z2219 u108 108),Z3458⟩,⟨Z403,Z1322,Z2414,Z3763⟩,⟨(R u27 Z522 27),(R Z1735 u36 36),(R u101 (R u85 Z2745 85) 101),Z3941⟩,⟨(R (R Z748 u16 16) u31 31),Z1957,(R u126 Z3199 126),Z4033⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1109 85),(R u101 Z2322 101),Z3563⟩,⟨Z455,(R (R Z1441 u91 91) u96 96),Z2471,Z3859⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u100 Z1796 100),(R Z2854 u120 120),(R Z3962 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2011,Z3259,Z4085⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1171 85),(R u126 Z2361 126),Z3618⟩,⟨Z478,(R u32 Z1511 32),(R (R Z2588 u116 116) u122 122),Z3886⟩,⟨(R Z644 u5 5),(R (R u100 Z1866 100) u108 108),(R u121 Z2938 121),Z3984⟩,⟨Z933,(R u57 Z2074 57),Z3328,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4125,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z945 27),(R u121 Z2100 121),Z3341⟩,⟨(R u100 Z182 100),(R u32 Z1193 32),Z2368,Z3637⟩,⟨Z486,(R u126 Z1533 126),(R u52 Z2600 52),Z3900⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1873 37),(R u121 Z2943 121),Z3995⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1017,(R Z2168 u122 122),Z3433⟩,⟨Z359,(R u121 Z1268 121),Z2391,Z3719⟩,⟨Z506,(R u37 (R u1 Z1672 1) 37),(R u56 (R u52 Z2654 52) 56),Z3927⟩,⟨Z709,(R u37 Z1909 37),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4017⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1068 85),(R u37 Z2278 37),Z3495⟩,⟨(R u1 Z411 1),(R Z1338 u122 122),(R Z2432 u79 79),Z3792⟩,⟨(R u27 Z532 27),(R u100 Z1753 100),(R u126 Z2799 126),Z3948⟩,⟨Z821,(R u37 Z1969 37),(R u126 (R Z3207 u122 122) 126),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1132 21),Z2340,Z3572⟩,⟨Z465,(R u21 Z1452 21),Z2485,Z3864⟩,⟨Z594,(R u100 Z1801 100),(R u56 (R u52 Z2872 52) 56),(R Z3970 u79 79)⟩,⟨Z901,(R u100 Z2042 100),(R u126 Z3302 126),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,Z2112,Z3384⟩,⟨(R u100 Z186 100),(R u56 (R u32 Z1200 32) 56),(R u126 Z2372 126),Z3651⟩,⟨Z492,(R u126 Z1545 126),(R Z2620 u59 59),Z3907⟩,⟨Z671,(R u37 Z1882 37),(R u121 Z3027 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1038 u116 116),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨(R Z377 u16 16),Z1288,Z2399,Z3746⟩,⟨(R u27 Z515 27),(R u101 (R u65 Z1698 65) 101),(R u52 Z2662 52),Z3932⟩,⟨Z720,(R u101 Z1933 101),(R u57 Z3124 57),Z4024⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1077 21),(R u101 Z2304 101),Z3517⟩,⟨(R u65 Z440 65),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R Z2456 u44 44) u64 64),Z3830⟩,⟨(R (R Z559 u79 79) u91 91),Z1757,(R u56 Z2814 56),Z3953⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1987 101),Z3225,Z4045⟩⟩,⟨⟨Z149,(R Z1154 u31 31),(R Z2352 u62 62),Z3579⟩,⟨Z471,(R u85 Z1481 85),Z2511,Z3872⟩,⟨(R Z614 u108 108),Z1811,(R u57 Z2924 57),(R Z3974 u79 79)⟩,⟨Z922,(R u100 Z2050 100),Z3319,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u91 91),(R (R Z2141 u44 44) u58 58),Z3403⟩,⟨Z287,(R (R Z1230 u96 96) u120 120),Z2382,Z3668⟩,⟨Z498,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z2643 u116 116),Z3915⟩,⟨Z689,(R u101 Z1891 101),(R u121 Z3039 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),Z2215,Z3449⟩,⟨Z400,(R (R Z1312 u28 28) u58 58),Z2409,Z3759⟩,⟨Z519,Z1729,(R u37 (R u21 Z2720 21) 37),Z3937⟩,⟨Z742,(R u101 Z1938 101),(R u126 (R u121 Z3138 121) 126),Z4028⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1106 85),(R u101 Z2316 101),Z3524⟩,⟨(R u65 Z447 65),Z1435,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3841⟩,⟨(R (R Z564 u79 79) u91 91),Z1782,Z2850,Z3958⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4082⟩⟩,⟨⟨Z172,(R u85 Z1167 85),Z2356,Z3615⟩,⟨Z475,Z1500,(R u52 Z2557 52),Z3882⟩,⟨Z618,(R u100 Z1851 100),(R u121 Z2935 121),Z3981⟩,⟨Z929,Z2064,Z3325,Z4115⟩⟩⟩,⟨⟨⟨⟨Z35,Z4141,Z35,Z35⟩,Z992,Z2161,Z3424⟩,⟨Z300,(R u57 Z1242 57),Z2387,Z3713⟩,⟨Z502,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u56 (R u52 Z2648 52) 56),Z3921⟩,⟨(R Z694 u16 16),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3099 u108 108) u116 116) u122 122),Z4011⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1062 85),(R Z2220 u108 108),Z3460⟩,⟨Z404,Z1325,Z2416,Z3764⟩,⟨(R u27 Z524 27),(R u100 Z1749 100),(R u101 (R u85 Z2746 85) 101),Z3942⟩,⟨(R (R Z749 u16 16) u31 31),Z1958,(R u126 Z3200 126),Z4036⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),Z2325,Z3564⟩,⟨Z459,(R (R Z1442 u91 91) u96 96),Z2475,Z3860⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1797 100),(R Z2855 u120 120),(R Z3963 u79 79)⟩,⟨Z883,(R u56 Z2019 56),Z3260,Z4086⟩⟩,⟨⟨(R u100 Z177 100),Z1182,Z2362,Z3619⟩,⟨Z479,(R u32 Z1512 32),(R (R Z2589 u116 116) u122 122),Z3895⟩,⟨Z651,(R (R u100 Z1867 100) u116 116),(R u121 Z2939 121),Z3989⟩,⟨Z934,(R u57 Z2076 57),Z3331,Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
