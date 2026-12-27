import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 116557896908816) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 1477224662940811272) (lf 9298226494919463764140)) (node (node (lf 112709673787525) (lf 16644374568) (lf 112709673787525) (lf 112709673787525)) (lf 11611185293) (lf 132506252353681) (lf 2056411)) (node (node (lf 47832446984211) (lf 15033262176) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 8389402709) (lf 3293473)) (node (lf 14966841495) (lf 4228309039) (lf 1044961022799544484) (lf 3539287))) (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 1925339) (lf 1974385)) (node (node (lf 11745222791) (lf 13087719478) (lf 11745222791) (lf 11745222791)) (lf 16040468655) (lf 1744981) (lf 17248936127)) (node (node (lf 14429642887) (lf 16107044971) (lf 14429642887) (lf 14429642887)) (lf 1396149973036711974) (lf 15101321435) (lf 3244331)) (node (lf 1319057) (lf 175926021586976) (lf 1044962122311188646) (lf 3391845))) (node (node (node (lf 1543577607) (lf 1335363) (lf 1543577607) (lf 1543577607)) (lf 128104447385737) (lf 7449747535) (lf 141303419314353)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 12617996332616565440534) (lf 141304224751841)) (node (lf 118757994430600) (lf 12685107379) (lf 6510338129) (lf 3375425)) (node (lf 29140078370853) (lf 6778560517) (lf 1117024664621465768) (lf 3285391))) (node (node (node (lf 1122313) (lf 2031651) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 6510223439) (lf 1859763)) (node (node (lf 12147925139) (lf 126458065109076) (lf 12147925139) (lf 12147925139)) (lf 1466419) (lf 16711950553) (lf 3383707)) (node (lf 103914654638229) (lf 8389107741) (lf 8634112179769926238370) (lf 3162443)) (node (lf 125906229502117) (lf 6912794631) (lf 68726792429645) (lf 3342715)))) (node (node (node (node (lf 1335429) (lf 126453501706256) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 647245) (lf 13503521126143666798638)) (node (node (lf 95118293049477) (lf 13087703092) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 1080987069898653840) (lf 8389615725)) (node (node (lf 12282159251) (lf 138553498501216) (lf 12282159251) (lf 12282159251)) (lf 11363464594523139899412) (lf 8389402653) (lf 3211559)) (node (lf 999903581619568790) (lf 1564859) (lf 61029808365607) (lf 3244383))) (node (node (node (lf 9463472261) (lf 10469859356) (lf 9463472261) (lf 9463472261)) (lf 1333091880732508196) (lf 630853) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 125356540198966) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 117112149942421) (lf 140754267521246)) (node (node (lf 10805764233) (lf 16912449643) (lf 10805764233) (lf 10805764233)) (lf 11437260579116744491030) (lf 15101321431) (lf 3391797)) (node (lf 123705863938193) (lf 581699) (lf 136904835916005) (lf 3539301))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 999917878962176150) (lf 3162371)) (node (lf 12550643867) (lf 12550824091) (lf 141302345490649) (lf 3506497)) (node (lf 55528088969221) (lf 125908377247941) (lf 876643) (lf 3408241))) (node (node (node (lf 2751602697) (lf 98967321215016) (lf 2751602697) (lf 2751602697)) (lf 1053944579064430754) (lf 7583965261) (lf 140754200363224)) (node (node (lf 117110136283283) (lf 16644735060) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 1007707) (lf 3490065)) (node (lf 846764701413228684) (lf 103916399665309) (lf 59930162274341) (lf 3293515)) (node (lf 8412526040113757855906) (lf 127008023109831) (lf 139104396091621) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 1695949) (lf 132507192058031)) (node (node (lf 918828891648401540) (lf 125356405981236) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 5839151123) (lf 140754468946156)) (node (node (lf 1761431) (lf 131956697071716) (lf 1761431) (lf 1761431)) (lf 103366241173668) (lf 8389238813) (lf 3375401)) (node (lf 1318945) (lf 1564847) (lf 1612349146650951718) (lf 3408225))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (lf 1333091880732491784) (lf 14027432077) (lf 132507192107241)) (node (node (lf 114910844559501) (lf 131953610063926) (lf 114910844559501) (lf 114910844559501)) (lf 1450033) (lf 117112082825364) (lf 137454927200446)) (node (node (lf 14563942549) (lf 16913465468) (lf 14563942549) (lf 14563942549)) (lf 104465887019174) (lf 14967070935) (lf 3522869)) (node (lf 319523) (lf 1630403) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 11208302727) (lf 15301640227) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 14966972615) (lf 811091)) (node (node (lf 29139004465171) (lf 16107724912) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 136903762043093) (lf 3252619)) (node (lf 14698111123) (lf 4094124061) (lf 1153045214564909216) (lf 3227973)) (node (lf 88255274414894044026257412) (lf 954875284410613892) (lf 1925347) (lf 3506545))) (node (node (node (lf 11342520455) (lf 116559507521576) (lf 11342520455) (lf 11342520455)) (lf 7315267629) (lf 7583965201) (lf 140754200363224)) (node (node (lf 12147925125) (lf 126458199326806) (lf 12147925125) (lf 12147925125)) (lf 12148170899) (lf 1126021967331868826) (lf 3227925)) (node (lf 14966841505) (lf 139100905971885) (lf 1603340847750348836) (lf 3424597)) (node (lf 30239724216359) (lf 1035945575865442498) (lf 139104396091565) (lf 85771570872336)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 1695939) (lf 16040911023)) (node (node (lf 9731956871) (lf 131953475846196) (lf 9731956871) (lf 9731956871)) (lf 4228243471) (lf 14698602707) (lf 140754468831420)) (node (node (lf 12282159251) (lf 15772467302) (lf 12282159251) (lf 12282159251)) (lf 103366241058964) (lf 53332690034775) (lf 3506473)) (node (lf 1297089471455658000) (lf 1441185969645944864) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 13221666949) (lf 12080930868) (lf 13221666949) (lf 13221666949)) (lf 97318121824393) (lf 1062963875027648652) (lf 141303419363561)) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 1540282755446358086) (lf 17249018097)) (node (lf 972865490509791368) (lf 855784546461073558) (lf 14967038159) (lf 3506487)) (node (lf 1368227) (lf 5704884293) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 11208417415) (lf 1335403) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 14966972559) (lf 2056419)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 1080961229026328744) (lf 16711885015) (lf 3416479)) (node (lf 85835946946058649289785356) (lf 4094074909) (lf 1859683) (lf 3424585)) (node (lf 99517145063557) (lf 5839118407) (lf 62129722662989) (lf 3252619))) (node (node (node (lf 11342585993) (lf 126455112319016) (lf 11342585993) (lf 11342585993)) (lf 12685025453) (lf 132505178595473) (lf 13946297033705294348346)) (node (node (lf 117108525670533) (lf 16644751446) (lf 117108525670533) (lf 117108525670533)) (lf 6863008549520194945170) (lf 8389353557) (lf 3293467)) (node (lf 14966546575) (lf 1135011022429913260) (lf 128108474179749) (lf 3359063)) (node (lf 56627600613383) (lf 4765294601) (lf 130307497500845) (lf 98965710602256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 180324605132808) (lf 1957999)) (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 1080987069898670284) (lf 2056379)) (node (node (lf 47832446984199) (lf 15772418144) (lf 47832446984199) (lf 47832446984199)) (lf 1387141674136125476) (lf 6510256157) (lf 3227941)) (node (lf 14966841487) (lf 1432179320012849198) (lf 1062975421309026468) (lf 3277149))) (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 1053962173398220994) (lf 62129856946257)) (node (node (lf 13892706439) (lf 116560447045686) (lf 13892706439) (lf 13892706439)) (lf 12819226791) (lf 5704818709) (lf 17248805055)) (node (node (lf 14429905047) (lf 16108052592) (lf 14429905047) (lf 14429905047)) (lf 1396149973036711958) (lf 15101321435) (lf 3309867)) (node (lf 1843361) (lf 175925887369248) (lf 1071984270166769830) (lf 3424613))) (node (node (node (lf 2617319431) (lf 1597603) (lf 2617319431) (lf 2617319431)) (lf 128104984289417) (lf 6375989319) (lf 9445818464107210014928)) (node (node (lf 82814444134824463330082835) (lf 15301640259) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7583703081) (lf 119311441649815) (lf 141304224686305)) (node (lf 1269787) (lf 12685107355) (lf 6510338081) (lf 3408193)) (node (lf 55528357437477) (lf 55531042086981) (lf 1117024664621449384) (lf 3309935))) (node (node (node (lf 1140924423) (lf 2031779) (lf 1140924423) (lf 1140924423)) (lf 1925295) (lf 7583965263) (lf 1728691)) (node (node (lf 14295408787) (lf 14227955796) (lf 14295408787) (lf 14295408787)) (lf 3691421747) (lf 1117015867454570708) (lf 3211529)) (node (lf 6936696433977169445004) (lf 33538661785629) (lf 1876069) (lf 3195211)) (node (lf 125905692565637) (lf 56630687948871) (lf 68726792429613) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 15771762704) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 745549) (lf 13503516619794991923246)) (node (node (lf 112710479093893) (lf 116560312827956) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488437388) (lf 1728595) (lf 8389500989)) (node (node (lf 14429642899) (lf 126459138850916) (lf 14429642899) (lf 14429642899)) (lf 1387141674136010772) (lf 8389304397) (lf 3227943)) (node (lf 999903581619568782) (lf 12819292335) (lf 1612349146651181126) (lf 3318163))) (node (node (node (lf 10000343173) (lf 15771861020) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 893005) (lf 13577312605488510795824)) (node (node (lf 82209907429036952849072136) (lf 126456051843126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040583343) (lf 118761551708356) (lf 140754267521214)) (node (node (lf 14563942551) (lf 16913358972) (lf 14563942551) (lf 14563942551)) (lf 105015642841255) (lf 15101321423) (lf 3424565)) (node (lf 15100813457) (lf 680003) (lf 128108608659625) (lf 3359079))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (lf 1044928033423917192) (lf 14966989007) (lf 1007715)) (node (node (lf 14161240211) (lf 1925187) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 972895731106496662) (lf 3187075)) (node (lf 14698127515) (lf 9224227824150620029082) (lf 141302345441489) (lf 3522881)) (node (lf 55528894341157) (lf 117111747289221) (lf 1007723) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 100066832859176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417261) (lf 62128917192781) (lf 17181909224)) (node (node (lf 10537312389) (lf 138552693194836) (lf 10537312389) (lf 10537312389)) (lf 3691405331) (lf 8255168603) (lf 3522833)) (node (lf 846764701413179532) (lf 139100906021045) (lf 1603340847750594628) (lf 3342667)) (node (lf 8412490009117514285188) (lf 118211393151111) (lf 132507057823949) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 1679555) (lf 16175194319)) (node (node (lf 918828892453707908) (lf 126455917625396) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 14430150867) (lf 1153060609606910140)) (node (node (lf 12282159239) (lf 16644866148) (lf 12282159239) (lf 12282159239)) (lf 103366241173652) (lf 12839492374438240419868) (lf 3408169)) (node (lf 2214830097) (lf 4228358193) (lf 131407277777095) (lf 3440993))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 15906480325) (lf 141303419363565)) (node (node (lf 6493974569610265067656) (lf 16644489270) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719401) (lf 118761551593620) (lf 17249050873)) (node (lf 14563844233) (lf 104465887019158) (lf 14967070935) (lf 3359031)) (node (lf 417827) (lf 1728707) (lf 136905372803301) (lf 3506535))) (node (node (node (lf 13355786375) (lf 15302156388) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 16040714439) (lf 811059)) (node (node (lf 46732801122323) (lf 2031683) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833297) (lf 14564384981) (lf 3293443)) (node (lf 981886983818403986) (lf 8389107771) (lf 1153045214564843680) (lf 3342663)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 2056427) (lf 3539313))) (node (node (node (lf 9731907717) (lf 117659019165736) (lf 9731907717) (lf 9731907717)) (lf 7315234853) (lf 62128917192721) (lf 2056315)) (node (node (lf 14295408773) (lf 14362173526) (lf 14295408773) (lf 14295408773)) (lf 12550856883) (lf 6510305365) (lf 3293461)) (node (lf 10403111055) (lf 139100905971869) (lf 128108474425541) (lf 3473749)) (node (lf 56628003282983) (lf 963883583311200390) (lf 132507057627309) (lf 9663963152)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 8486322024707362447522) (lf 1794255) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 16644472884) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 14430134419) (lf 17249034479)) (node (node (lf 14429642899) (lf 131956831289446) (lf 14429642899) (lf 14429642899)) (lf 1499191) (lf 53332690001999) (lf 3522857)) (node (lf 1319069) (lf 175926021685296) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 13221798021) (lf 12214255651) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 1695823) (lf 141303419363505)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695672361) (lf 1540282755446358038) (lf 17249018081)) (node (lf 118757994446996) (lf 4228358203) (lf 1827031) (lf 3522871)) (node (lf 1466531) (lf 6778626117) (lf 1117024664621465828) (lf 3309933))) (node (node (node (lf 13355901063) (lf 1925283) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 16040714383) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 117661971955796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1080961229026328720) (lf 136904298930389) (lf 3482023)) (node (lf 88521223397525) (lf 8389107765) (lf 6913040483) (lf 3457353)) (node (lf 125906229469349) (lf 6912860231) (lf 62129722662957) (lf 3449251))) (node (node (node (lf 756683911430455428) (lf 11275165736) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686285) (lf 132506252353741) (lf 2072827)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 6107602973) (lf 3391773)) (node (lf 14966841499) (lf 1135011022429847708) (lf 130307497435301) (lf 3408215)) (node (lf 56628540203047) (lf 5436399625) (lf 139104127393965) (lf 100065222246416))))) (node (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 180325276237832) (lf 62129856897103)) (node (node (lf 112710479126669) (lf 100067638165556) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 1080978823360118928) (lf 16846119099)) (node (node (lf 1252030384766599174) (lf 131956428636256) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1387141674136125460) (lf 8389402701) (lf 3309861)) (node (lf 855771900466610318) (lf 12819325111) (lf 1062977070777794724) (lf 3342685))) (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 1679437) (lf 1657386792662171728)) (node (node (lf 13892968591) (lf 117659958689846) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 1531270608053633044) (lf 16846282975)) (node (node (lf 118209782145159) (lf 2031723) (lf 118209782145159) (lf 118209782145159)) (lf 1396146124410372118) (lf 123710025162959) (lf 3326251)) (node (lf 10805813393) (lf 1597507) (lf 1071983720075411622) (lf 3457381))) (node (node (node (lf 4764803079) (lf 14227767331) (lf 4764803079) (lf 4764803079)) (lf 792726454291169416) (lf 7449731143) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 15302418532) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 122609976533143) (lf 141303956250849)) (node (lf 1270064576834265106) (lf 16845873339) (lf 6510223393) (lf 3440961)) (node (lf 29139809902597) (lf 55531042021381) (lf 893035) (lf 3342703))) (node (node (node (lf 2751537159) (lf 16912449571) (lf 2751537159) (lf 2751537159)) (lf 1532067) (lf 62128917192783) (lf 137454121795762)) (node (node (lf 99516339626131) (lf 15772319828) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 1794139) (lf 3293455)) (node (lf 720662262378037388) (lf 68723570810925) (lf 59930162520101) (lf 3244363)) (node (lf 125906229436549) (lf 56630687883271) (lf 110016824881924623630434348) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 745551) (lf 16175194343)) (node (node (lf 112711552835717) (lf 117659824472116) (lf 112711552835717) (lf 112711552835717)) (lf 1433647) (lf 5839167571) (lf 1711436586065690684)) (node (node (lf 1237127) (lf 15301697636) (lf 1237127) (lf 1237127)) (lf 103915996995733) (lf 5704884253) (lf 3309863)) (node (lf 999903581619536014) (lf 12819292335) (lf 1612349146651181094) (lf 3342687))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (lf 1333088032240467976) (lf 14027432133) (lf 1657386792661942320)) (node (node (lf 82209907429036952849055752) (lf 12214689846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452239) (lf 118761551708308) (lf 140754267390142)) (node (node (lf 14563860617) (lf 16644964464) (lf 14563860617) (lf 14563860617)) (lf 100617327796375) (lf 15101321423) (lf 3473717)) (node (lf 1335331) (lf 811075) (lf 136905372803303) (lf 3408231))) (node (node (node (lf 9597689991) (lf 15033172003) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957384) (lf 16040730831) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 1925315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 999917878962077846) (lf 3195139)) (node (lf 120407060603027) (lf 1548349) (lf 1153045214564909264) (lf 3547567)) (node (lf 55528894275589) (lf 125907840311429) (lf 1941739) (lf 3457393))) (node (node (node (lf 9731907719) (lf 11274838056) (lf 9731907719) (lf 9731907719)) (lf 3288703013) (lf 7584096337) (lf 17181909208)) (node (node (lf 12147990677) (lf 123159664394326) (lf 12147990677) (lf 12147990677)) (lf 12282405043) (lf 14967070931) (lf 3490067)) (node (lf 12819112087) (lf 139100906021021) (lf 1603340847750594596) (lf 3375445)) (node (lf 8412526040113556504708) (lf 127007486173319) (lf 132507057823917) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 10940022812) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 1794253) (lf 16175194287)) (node (node (lf 1171471) (lf 12080472116) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 14698586323) (lf 140754468946108)) (node (node (lf 14429642887) (lf 138553766936676) (lf 14429642887) (lf 14429642887)) (lf 99517749035156) (lf 12839492371139302883356) (lf 3424553)) (node (lf 6509830173) (lf 4228358177) (lf 131407277777063) (lf 3473761))) (node (node (node (lf 13221601413) (lf 11275624488) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 13758931085) (lf 132507192107217)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 1761367) (lf 17249050865)) (node (lf 14563942537) (lf 100617260679318) (lf 1827035) (lf 3408183)) (node (lf 811043) (lf 1859779) (lf 132506789388457) (lf 3539303))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 13893165199) (lf 679987)) (node (node (lf 29139004465157) (lf 2031811) (lf 29139004465157) (lf 29139004465157)) (lf 132503030800529) (lf 136904298930391) (lf 3326211)) (node (lf 1286173) (lf 68723570860085) (lf 9445746397715736690848) (lf 3375433)) (node (lf 95119098552453) (lf 1026937276495052932) (lf 1941613) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 132506252353743) (lf 8389615707)) (node (node (lf 14295670933) (lf 15772336214) (lf 14295670933) (lf 14295670933)) (lf 12282388627) (lf 8389402715) (lf 3326229)) (node (lf 12819062935) (lf 139100905906333) (lf 130307766132933) (lf 3490133)) (node (lf 30239321546759) (lf 1035941177349128326) (lf 139104127590605) (lf 10939924496)))) (node (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 1925327) (lf 16040714415)) (node (node (lf 11745239183) (lf 138550545711156) (lf 11745239183) (lf 11745239183)) (lf 11879702695) (lf 14698569875) (lf 17249034431)) (node (node (lf 118209782145171) (lf 16644882534) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 1576312652513886286) (lf 3162411)) (node (lf 10805813393) (lf 175926021685280) (lf 1071984270166999238) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 12215148598) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402121) (lf 5436465223) (lf 141303419347177)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702993) (lf 1540278906820018198) (lf 17248952545)) (node (lf 118757323341960) (lf 8254890043) (lf 1827023) (lf 3211583)) (node (lf 1859747) (lf 6778691653) (lf 1080992019110461608) (lf 3211631))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 10182981046450943836164) (lf 123159530176596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1080961229026295952) (lf 15101272277) (lf 3514795)) (node (lf 86322065875085) (lf 4094009373) (lf 106993846205060452603936802) (lf 3490121)) (node (lf 125905424130181) (lf 6912925767) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 15771959336) (lf 86321394720901) (lf 86321394720901)) (lf 15906250925) (lf 123709085556881) (lf 16980599003)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 29140480991253) (lf 8389353501) (lf 3211553)) (node (lf 12819030159) (lf 1564735) (lf 1062977070778040516) (lf 3473751)) (node (lf 56628540137479) (lf 180325276237892) (lf 8855504637150434525356) (lf 9664225296))))) (node (node (node (node (node (lf 1204357) (lf 125353990062096) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 180325276221448) (lf 62129856897071)) (node (node (lf 112711552868493) (lf 12080144436) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 1080987069898670224) (lf 2072701)) (node (node (lf 1237139) (lf 16644833376) (lf 1237139) (lf 1237139)) (lf 1387137825643986964) (lf 6510190621) (lf 3326245)) (node (lf 999887088542466190) (lf 12819325111) (lf 1892455) (lf 3211615))) (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 10920688686960707141640) (lf 663629) (lf 1657386792662171696)) (node (node (lf 927837190414786694) (lf 123157516910646) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 119311307530389) (lf 16846282943)) (node (node (lf 14563860629) (lf 2031851) (lf 14563860629) (lf 14563860629)) (lf 1396149973036613654) (lf 15101321431) (lf 3375413)) (node (lf 15100813469) (lf 565315) (lf 132506789404901) (lf 3506533))) (node (node (node (lf 2617434119) (lf 14228414548) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957412) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 7583703057) (lf 999917878962176198) (lf 1157563659344281824)) (node (lf 10537361555) (lf 12819325083) (lf 1585320401457250336) (lf 3473729)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 909419) (lf 3375473))) (node (node (node (lf 2751537157) (lf 16912769148) (lf 2751537157) (lf 2751537157)) (lf 1925307) (lf 6510223437) (lf 141303956185305)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 778331) (lf 3457297)) (node (lf 846764701413228692) (lf 68723570810909) (lf 55531981545509) (lf 3260747)) (node (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 110016824868412175078228012) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 16644177936) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 12175328519692063703106) (lf 132507192058063)) (node (node (lf 112711552966797) (lf 123157382692916) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 6107619411) (lf 141304224653501)) (node (node (lf 1499287) (lf 15772450916) (lf 1499287) (lf 1499287)) (lf 103915996881045) (lf 8389304349) (lf 3326247)) (node (lf 999903581216882830) (lf 1564855) (lf 1612345298024710182) (lf 3375457))) (node (node (node (lf 13221568645) (lf 16644276252) (lf 13221568645) (lf 13221568645)) (lf 1333091880732508168) (lf 15906513101) (lf 1657386792527724592)) (node (node (lf 79724190736521) (lf 15772074038) (lf 79724190736521) (lf 79724190736521)) (lf 8781505959783715618958) (lf 972894631594852500) (lf 140753462083774)) (node (node (lf 10805747849) (lf 138554572243056) (lf 10805747849) (lf 10805747849)) (lf 105015642742935) (lf 1843423) (lf 3506485)) (node (lf 303139) (lf 1614019) (lf 132506789404841) (lf 3424615))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 1044931881915941000) (lf 14027448463) (lf 1007667)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 999917328870719638) (lf 3227907)) (node (lf 12550627475) (lf 4094124085) (lf 1013431976446263456) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 1958123) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 13087604776) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 6510223377) (lf 16712007896)) (node (node (lf 14295474325) (lf 125358687682646) (lf 14295474325) (lf 14295474325)) (lf 12550840499) (lf 14698569883) (lf 3178773)) (node (lf 14966595735) (lf 103915996946589) (lf 1603336999258325028) (lf 3391829)) (node (lf 1368103) (lf 127008023044231) (lf 139104396091597) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298439) (lf 1925325) (lf 16040911055)) (node (node (lf 1216014783430647814) (lf 15772057652) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449468967) (lf 14295916691) (lf 139105000063164)) (node (node (lf 14429905047) (lf 15435915366) (lf 14429905047) (lf 14429905047)) (lf 846776247694688404) (lf 1826911) (lf 3457321)) (node (lf 6509830161) (lf 4228259873) (lf 128108608413863) (lf 3490145))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 15906480269) (lf 132507192107185)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703087) (lf 52232641372183) (lf 17249050849)) (node (lf 87970997764232) (lf 104465886920854) (lf 14967038159) (lf 3473719)) (node (lf 1351843) (lf 1613893) (lf 136904835899561) (lf 3178861))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 16040845519) (lf 1666398938913718322)) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (lf 797232803100295312) (lf 15101272279) (lf 3350935)) (node (lf 1946329101) (lf 4094074925) (lf 1153045214162190496) (lf 3408201)) (node (lf 125905692598437) (lf 1630279) (lf 68727060930661) (lf 3391859))) (node (node (node (lf 11342520453) (lf 125355600674856) (lf 11342520453) (lf 11342520453)) (lf 11879686309) (lf 123709085573265) (lf 8389615675)) (node (node (lf 99516339626117) (lf 131955757547606) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 6510305309) (lf 3211543)) (node (lf 14966546583) (lf 851282596235411612) (lf 130307766132901) (lf 3539285)) (node (lf 56628540153895) (lf 1035945575395639430) (lf 139104127590573) (lf 92368640737296)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 1794243) (lf 8855513644349823500462)) (node (node (lf 13892722831) (lf 12214362166) (lf 13892722831) (lf 13892722831)) (lf 12819243183) (lf 8043744303020015894674) (lf 17248936159)) (node (node (lf 12282159239) (lf 138553901154406) (lf 12282159239) (lf 12282159239)) (lf 34638307581975) (lf 1576312102422495310) (lf 3195179)) (node (lf 15100813469) (lf 1441185969645944864) (lf 1071984270166999206) (lf 3375461))) (node (node (node (lf 1105927) (lf 1597475) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 6376005711) (lf 132507057856721)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 7583703085) (lf 1540282755446259734) (lf 141304224751857)) (node (lf 118757994446984) (lf 12819341499) (lf 1843297) (lf 3350935)) (node (lf 1351717) (lf 5704818693) (lf 1117020816129425576) (lf 3244399))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433763) (lf 1712209) (lf 1859795)) (node (node (lf 10537312403) (lf 125358553464916) (lf 10537312403) (lf 10537312403)) (lf 1080961228892078224) (lf 16711885013) (lf 3547567)) (node (lf 103914386186381) (lf 8389107757) (lf 15504023779) (lf 3539273)) (node (lf 99517413499013) (lf 5839052807) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 95117487743109) (lf 131952670539816) (lf 95117487743109) (lf 95117487743109)) (lf 12684992677) (lf 132505178579089) (lf 16980598971)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 6510256205) (lf 3244321)) (node (lf 14966513807) (lf 4228341815) (lf 1062977070778040484) (lf 3490135)) (node (lf 88858040197222780681601030) (lf 1477224662940811272) (lf 9298240007368015970476) (lf 13087408144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12e233cc5cb0cf1 0x146c25c493387ba 0xd3434b493587c6 0x24e63ed8792926f) (w 0x3dc0ef836f0631 0x24ee176833283bf 0x24f607b81d90631 0x1e8249fc48d0975)) (q (w 0x25063e487a18fce 0x1d544a1c7ef0ef1 0x163c3298324928b 0x1b6c36e87b10e72) (w 0x7dc25f877d0efe 0x1fbc39946db87ba 0x25263f387e4928f 0x167a4a5c2ad014d))) (q (q (w 0xe41e9494d8cc2 0x1a4425584ad0bd2 0x12b24a7c4950cfa 0x254e34889518cb6) (w 0x13224aac67b0d21 0x3c400b49578222 0x3940b1495981c2 0x43400b495b828e)) (q (w 0x25243e4495d820e 0xbd4179815292bf 0x258e359895492c3 0x4fa4b2c89b113a) (w 0x156c2c549678346 0x1bee3f386fa92d3 0x1db24b5c0f50959 0x1d0a4b6c7790fde)))) (q (q (q (w 0x17a44aa496f8fce 0x25ce3ef876292e3 0x1e3a4bac67b0d29 0x25b425249778fde) (w 0x1b843ea865692f3 0x25ee1c882688fab 0x1caa4bec6b30cd1 0x1f3c3be472b8fb6)) (q (w 0xe3c19b497f8f62 0x260e1c783329303 0x1de24c2c7e70edd 0x1e643cb497792ee) (w 0x151c4c3c7490f2f 0x1ca24c5c39f1313 0x1ca4183498d92de 0x1f6c3b846d98db2))) (q (q (w 0x263e33d86928ee3 0x74c0ed890f04d1 0x1adc4ba4991836e 0x41637b81049327) (w 0x61237bc9470e81 0x3d440f49958336 0x66c09b49979032 0x266e0cd81869333)) (q (w 0xc024cec5d50d2d 0x1fbc3e3430185c6 0x3d4451499f8f56 0x3d447449a1910a) (w 0x197434949a39136 0x269e07a813c934b 0x239a4d4c9410c5d 0x151a4d5c89901ea))))) (q (q (q (q (w 0x1e2c3b449ad8f1e 0x26be12a840f0e46 0x26c62e7861504d1 0xc4a4d9c20b0669) (w 0x26de07489b585e2 0x1c924dcc34d0d29 0x12b2392c2550dae 0x82c19b49bb8926)) (q (w 0x26fe329856e937b 0x9a24e0c3730d29 0x14ec4ab49c38cfe 0x27160cd813892af) (w 0x265c07680ef1115 0x271e1768312932f 0x27262a389870741 0x1ca24e5c27704d1))) (q (q (w 0x235400b49cd8fce 0x17bc34c48d590c6 0x1dd43cc872e939f 0x274e252830713a3) (w 0x1f3c3b949d585c6 0x15bc25289d78f4a 0x276e1b9831293b3 0x9a24eec205066d)) (q (w 0x26341d149df870e 0x278e33184b093c3 0x12923bac7990ee9 0x1acc33549e593a2) (w 0x6dc0dc824a93cf 0x27ae29484cc93d3 0x1e7c4f6c7ef0f55 0x27c6331833493df)))) (q (q (q (w 0x12924f9c67d09e1 0x1c8c12a49f58caa 0x68c29785548e47 0x12740a684f093ef) (w 0x27e60768140893b 0x44442588bd12b9 0x22e4423895c93f7 0x6ec19a883c93fb)) (q (w 0xbb44ed49ff8372 0x280637b839c93b7 0xc2a501c7db0fd1 0x28160e382c313c2) (w 0x502503c98d0609 0x1ac2504c19100c2 0x282e29d89570cb6 0x283607580df002d))) (q (q (w 0x1c4a3f2c96f0fc9 0x8a4394c7290fce 0x25be0e382c30606 0x283e40082c70745) (w 0x502508c0cf0279 0x1f6c3a24a1381d6 0x281c1d14a158e2a 0x28661db83fc942f)) (q (w 0x1d6250dc3610745 0x287e3c98a1d8fb6 0x1aa2510c547080a 0x1f643674a238cf6) (w 0x17fa512c0030e42 0x289e2be85810506 0x17fc13e8283049d 0x28ae1b882689453)))))) (q (q (q (q (q (w 0x1f2c516c7db0e29 0x28ae1b58a2a945f 0xcca518c65d0d61 0x28ce17a86650d3a) (w 0xc0a51ac3cf144d 0x1f643b24a3785c6 0x28ee325856c9473 0x1d5a51ec2ed0629)) (q (w 0x13c251fc76f0fce 0x17d42bf4a418296 0x291617183209487 0x291e1b6837504d1) (w 0x1b52524c1c70add 0x19442b546d58dae 0xe1413f82688daf 0xbb449d83150626))) (q (q (w 0x292e0728016870b 0x1dfa526c2f30cc9 0x293e39c877f8f32 0x1b8637087790971) (w 0x5c4dac0e51369 0x71c1144a51927a 0x2956179826894a7 0x12e252bc35b0609)) (q (w 0x26341ce4a59891a 0x108a52ec30514b7 0x191c32284490be6 0x9f432145f38762) (w 0xe3c3554a5f8c8e 0x190c52f860094c3 0x298e22883f28c03 0x1a32532c68304d1)))) (q (q (q (w 0x1f961ad83a30fca 0x1c64533c2c3045d 0x11b4202875d0dba 0x293e52783248dbb) (w 0xd6c534c5df0d19 0x29b63cc875c94d7 0x8bc2028a6f8e32 0x29ce29984c894e3)) (q (w 0x1f9616185d70fc9 0x1b44367c6cf0005 0x29d60a481888da3 0x224253bc03b03cd) (w 0xef44544a79877a 0x84c52a833294f7 0xec1ea4a7d8372 0x2a06176831094ff))) (q (q (w 0x1c52541c46f0ff1 0x1b7c38d47159272 0x1cee36f873a8e37 0x9a249cc2f1002d) (w 0x11b42024a858412 0x1cc636f8730950f 0xff2512ca2504a9 0x1c8412a4a8988da)) (q (w 0xc841be86b08e43 0x2a36325856a9517 0x9a2547c765081d 0x24e21b4c36f06d2) (w 0x24e618c831303b2 0x1e543e6c7cf0f99 0x2a4e1de83fc9523 0x2a5635986b9125d))))) (q (q (q (q (w 0x2a5e34085351481 0xf4254cc5f90afd 0x1e843ab4a9b8076 0x2a7e1618a52953b) (w 0x2a861de8a6d07f9 0x1f4a551c7a10e25 0x1b7e3a5862f0dbe 0xc4a552c0370625)) (q (w 0x1f3c3ad4aa784fe 0x32606482f88eb7 0x2ca51fca3f0949 0x1f40b54aa982f2) (w 0xd2e0a4834a9557 0x1292556c5f70afd 0x1b240014aaf876e 0x1d0c1d146c98d96))) (q (q (w 0x2ac628188308d97 0x2a0418980371495 0x1c5a525c2ed06d2 0x293c25e4ab38f9e) (w 0x2ade1c786b0956b 0x5c06380c51465 0xbb45408313006e 0x29962e98a649467)) (q (w 0x2ae634085350d61 0x292e0dc82131495 0xfca55dc67b0d55 0x11241f94abd8762) (w 0xc9255fc3b10c8e 0x1602560c4bd0caa 0x1de45604ac3879e 0x28c41894ac18e66)))) (q (q (q (w 0x8241b48a50958b 0xd6c3464a518372 0x2b260e3822c958f 0x59a500ca011489) (w 0xd6c5004acb828e 0x12fc4bb85469403 0x2b3e1e784b2959b 0x2b4624b82f50cc9)) (q (w 0x39c569c1470199 0x2b5e1c486b095ab 0x165c56cc4df0cdd 0x2ec042848295b7) (w 0x227256ec1a50166 0x69405d4adf8d66 0x1a41bd881115c3 0xa8c36e8ac500c2))) (q (q (w 0x220c12b8261053a 0x6e44ac81ef0432 0x2b8c5288ab095c7 0x166c02e83b107ae) (w 0x127a571ca9511d6 0xd1449d86650212 0xc4c13f8269067e 0x2b8c1768213147a)) (q (w 0x115456f89590d66 0x107420d84510892 0x6e433784d907e6 0x16642cb805d0762) (w 0x2b6e2cb866b15b6 0x1d5256fc46d1599 0x13643374ae38fde 0x2a52573c59715cb))))))) (q (q (q (q (q (q (w 0x1d5c1fe8ae988da 0x1c6454f8a9495d7 0xef41fe875d0f32 0x1f6403286ce8e33) (w 0x103c54a87650dba 0x13cc27f80d301b2 0x2bac3f3876f094a 0x43c09b46cf891a)) (q (w 0x235c43286ce8ecb 0x1a0c33246cf9252 0x79c1798007093e 0x15f42c085ed04d2) (w 0x245436783b7144e 0xf5c0dc81ef0e32 0x2b6c17d85990762 0x220c47d85970426))) (q (q (w 0x1cc05a46cf841a 0x1b3a575c0350e33 0x10ec20d841115d2 0x2b9c02e83b107e6) (w 0x2ba624f86648d9f 0x1b3a576c0690db9 0x1acc47546cf8d66 0x1b3e2cb866b0d9e)) (q (w 0x1b3c20e8ae507e5 0x165c02e83b115b2 0x2bbe3f787108d9f 0x1e405d47338e66) (w 0x2bce35f864695e3 0x59a57ac59713cd 0x165c3374af78296 0x51c34e8ae895f3)))) (q (q (q (w 0x266c0c681490192 0x114422a8ab501fe 0x23ac1f9848d0836 0x6e40f78af909be) (w 0xbec02e83b107ae 0x1b3c45a859905c6 0x2bd457388fb15b6 0x2b6447546cf8336)) (q (w 0x2bd436788310a06 0x1b3e2cb866b0b2e 0x4ea56dc19b0275 0x296c1814ae98322) (w 0x114426c83f294b7 0x2be624984c895eb 0x13161d884c514c5 0x3fc57dc061026d))) (q (q (w 0x103c4b9878695fb 0x1f438c451f8a3e 0xde61a1837892e7 0x1a0c10c83870d61) (w 0x2b5a57fc1b904c2 0x1dc00b4ad78d06 0x29a580c137028e 0x51c0c34b03854a)) (q (w 0x11544b9801712ba 0x1b3a4aec4510892 0xec44ae4b058a02 0x2c1e07f84bc92bb) (w 0x2c02584c2c10745 0x11541f94a0d941a 0x2002580c05d0762 0x6540cb881f12ba))))) (q (q (q (q (w 0x142440f4b0b8322 0x283a587c19b161b 0x54c3f7895d0e82 0x62c07f81071582) (w 0x28041be8b0f031a 0x239c1f9841b1616 0xf5c0dc81ef15b2 0x2b5c1ad805d0762)) (q (w 0x1ae42cd85971602 0x260a4aec6cf160a 0x228c087838f1462 0x25742cd859715b2) (w 0x2b6446d495d960a 0x2576582859712ba 0x1c5c34687cf0fd5 0xd6c4b78a9f0c9e))) (q (q (w 0x298c4ae47178bae 0x165c572805d0762 0x266c0cd8a0c92bb 0x2b64582888a941b) (w 0xdea4aec95d0b2e 0x28cc57f8a0f84fe 0x6e4525820d147a 0x166c2cc805d0762)) (q (w 0x20040308ae09467 0x1ae44738aed0dba 0xa74104837b10e2 0x292e0f7825704c2) (w 0x115452583691619 0xf5c36786870892 0x2b9c1d883f3083a 0x2b640dc895d00ba)))) (q (q (q (w 0xa8c5624a4b8b2e 0x24e418982ed0432 0x140452549398372 0x2b9c1f984511272) (w 0x166c4ae81b912b2 0x1b3e36783b100ba 0x19aa49cc2d515e1 0x1b3e367895d8b2e)) (q (w 0x19a2525c10f0665 0x2a6c2bf4a6389be 0xe8437b83269537 0x2b0629786a88def) (w 0x15fa570c4330afd 0x29de2ff8a2714ee 0x100a573c4e10cdd 0x12ca576c22f14de))) (q (q (w 0x192c2b58af1876e 0x2c16224854e9603 0x25643378af51465 0x165c02e83b10372) (w 0x257435d89030d66 0x28bc1174a338d9e 0x201423880690c5e 0x15fc2ea827d016e)) (q (w 0xbc01a82690076 0x11545138aff07a2 0xfcc20884510892 0x1c5c47e866f09b2) (w 0x84c56c8a33111e 0x1741d881b903de 0x240c2cd85990b2e 0xb0c11086b31212)))))) (q (q (q (q (q (w 0x1aec36786b9120a 0x17fc54d40b792ba 0x137c1f98411144e 0xfca517c3b109b2) (w 0x28bc53b84111416 0x7bc447871711fa 0x240c02e83b10372 0x1c5e48282211212)) (q (w 0x1fb4505c71b0451 0x19cc18a868d037e 0x2b14358834d0cba 0xfcc47e84510bae) (w 0x256433784d9145e 0x86412b82a30e2e 0xec40dc81ef016e 0x166c2cc859700ba))) (q (q (w 0x88435989091206 0x1b3c35c89050586 0x208a05bc95d0d76 0x3fc50685998a1e) (w 0x6e40f782e3156a 0x29442cc459b891a 0x2b6446e859b111e 0x2424481859707ae)) (q (w 0x21d410688a70d66 0xfcc22a8451016e 0x1b3c4ae86bb11da 0x165c572805d0762) (w 0xfce3f7879e816f 0x162a2cdc6530ad9 0x1fbe25e87178ca2 0x19b24acc09d0175)))) (q (q (q (w 0x157c2d0495d89b6 0x20c0b54a0d8b52 0x28ce30c8268945f 0x15c43468a030f45) (w 0x294629284c69407 0x29de1768aa51501 0x2a6e08e849b0995 0x1ab2552c7990f65)) (q (w 0xedc2c14ac58a5e 0x2bfe4bf84bc95eb 0x2a943ae4b0b8b22 0x7ac188475d8b1e) (w 0x1eb2552c25b05de 0x17419a4b0f8fce 0x6fc18c4b1180b6 0x2c5654e84029627))) (q (q (w 0x163a58bc28102d5 0x25142014b198ca2 0x2c763ed87ca9637 0x8723d7c7af0c4e) (w 0x198c4f883330546 0x1ebe3d7858c963f 0xc52590c051027d 0x2c8e0788141005a)) (q (w 0x189a592c9ef0ad9 0x1f6c3d14b279282 0x1f6e4eb856a8f47 0x12e2594c5d50d25) (w 0x1f3c3d84b2b8efa 0x1dbe587876e8f63 0x2c3e2468a790949 0x27fa596c4750aa9))))) (q (q (q (q (w 0x2bbc3d54b2f822e 0x2cc62eb868c95df 0x180c599c3d70b49 0x175c5014b3583de) (w 0x165c19a4a03877a 0x2ce608b8b378996 0x2cee0f780ff0669 0x4ea3d2c7cf0f49)) (q (w 0x12b259ec13f0056 0x16a43374b3f81e6 0x1b142d686709683 0xc4c19f8a0e9687) (w 0x3b418c4a0f862a 0x1d6658e8758968b 0x1a423884070c5e 0x2d1e04e82ae963b))) (q (q (w 0x33c34a865d0625 0x2ca42b84b49894a 0xc6418981bf0cba 0x2d3610983309697) (w 0x15ba5a7cb190979 0xb418c4b51876e 0x33c589402b8056 0x2d4e0a481669627)) (q (w 0xa8c19780590431 0x2d562f48692865f 0x12f42b783f30ef1 0xfce2ad83dd077a) (w 0x20ba3bcc29f1395 0x14c2d049cb8a1e 0x2d6607a84ae96af 0x16945adc6590d55)))) (q (q (q (w 0x2d7e330831096bb 0xc525b0c471080d 0x10bc2ab4b638cc2 0x1b5636a800296cb) (w 0xcd25b3c069080d 0xe344ef4b69842e 0x2dae130837a93bf 0xcc25b6c1e50629)) (q (w 0x19ec1c686ab054e 0x24ec151833496df 0x156c2c64b7185da 0x2a9e553831496e7) (w 0x1d2a5bac5270991 0xa940c6474b8e9a 0x18ba5bbc38b066e 0x277c49d4b7988e2))) (q (q (w 0x2df6019816a96f7 0x2dfe1ee855b0b1d 0xe125c0c27705b1 0x2dbc515438596e2) (w 0xb144974b7185da 0x1540594b839022 0x2b8c2014b8580a2 0x1eae5bf83bd0f56)) (q (w 0x2472571c31b165d 0x157c2ce4b2f8b4a 0x2e2630185a4970f 0x15fa5c5c02f095d) (w 0x43c09d4b8d84fa 0x1ab430a8a64971f 0x28e43a84b918d5e 0x43c4c14a39881e)))))))) (q (q (q (q (q (q (q (w 0x2e425cac2ed1727 0x25ee3068ad712f6 0x1ab25cbc6590b05 0x2e6653282690712) (w 0x7aa5cdc3bd1229 0x252a5cec0330502 0x154581494b88b6 0xcbe0dc832e9607)) (q (w 0x86a5cec1b71739 0x6ec17c421b8372 0x187e2e7861e85f3 0xfd21f8c3b107e1) (w 0xed42b043f58762 0x127e1d9849e8ac3 0xf4a1e8c3af07a1 0xebc1ea43d3875e))) (q (q (w 0x8660dc821887ab 0x87210fc1b9043d 0xec41fb421d8372 0x17f62e685fc87ef) (w 0x7aa2ffc5cd0bfd 0x6dc0f341eb836e 0x7b60db81ec83cf 0x29fa0f4c1b703d1)) (q (w 0xd240644a7f875e 0xd260db87788193 0x17922f3c5c50bcd 0x6c40ff45e58b8a) (w 0x80e0d8820283ff 0xf1a100c1b10401 0xea41f343c7874e 0x18262e3860887cf)))) (q (q (q (w 0x1572305c5c70c15 0x6bc0e7455d8b92 0x7460d781d0839f 0x17ca3bcc1a512e5) (w 0x173451445f384ba 0x28a61328aa492e7 0x2c724a7c41f129d 0x1b4c0014aa5858a)) (q (w 0xe36680028da7 0x952061c6ed0185 0x1c7c12a46cd8e3a 0x1bb63b0840e84ab) (w 0x103a38ec763081d 0x1da4207471f8ece 0x103e3b5840e8ec3 0x195a2aec79d0ab9))) (q (q (w 0x1f8433c46578fae 0x195e3f386568cf3 0x1ba2373c7cf0dcd 0x1e6406146e98f32) (w 0x1bae3a686ea8187 0x1bb2366c7dd0d99 0x1f7c00146ed8fba 0x9563ef82548007)) (q (w 0x1bc238ec7df0e39 0x1f6438146f18fb2 0x1c2e3ec870a8e07 0x1c7a3a6c7d90ea1) (w 0x1e2c372471f8f82 0x1bce3c586f28dcb 0x1c0237cc78b0df1 0x1e2c36947018f16))))) (q (q (q (q (w 0x1d463c587608da7 0x1c3a383c73f0e0d 0x1cfc37a470f8e7e 0x1cfe46680168deb) (w 0x5a20cc419002d 0xebc00b43b38766 0x1d8641f8016875f 0x5a1d2c3a5002d)) (q (w 0xed400b43b18762 0x104e2098016876b 0x5a20fc41f002d 0x231400b476390de) (w 0x1da645c80168ecf 0x5a3b5c8d9002d 0x22f400b478b91a2 0x1e7645080168f33))) (q (q (w 0x5a3e0c8c9002d 0x222400b47cf9182 0x5e3ff80168faf 0x108a00ac0150845) (w 0x2c21147d99086 0x4600884228017 0x1cfa211c85b0fb1 0x6f42b0473f90b6)) (q (w 0x3260dd80c88ac3 0xe920d6c1ad0ec1 0x6f41da43a59082 0x15760da855c876b) (w 0x1d9a3b0c8350ec5 0x211c3b4476390a6 0x1da6433876a8ecf 0x1e623b5c85f0f15)))) (q (q (q (w 0x20f43ce478b9096 0x1e7642b87c08f33 0x1f5a3e0c84f0f9d 0x1fd400b47cf9072) (w 0x1f5e53e8336802f 0x15c23ecc415129d 0x26fc18147dd838e 0xd6c41847df838e)) (q (w 0xb9451247e186b2 0xc140e287e785ce 0xb40f547f58616 0x1f7a3ffc315154e) (w 0x23523efc9cd0f42 0x249c0058011002a 0x1d0c3d0856c907b 0x175c3f283a30c96))) (q (q (w 0x4241d747e5838e 0x42446a483f8226 0x166c18148438226 0x1fb43f487310f46) (w 0x166e0e385d70d1a 0xc8a3d1c20d0b41 0x17b41bd486f8e76 0xc6418a857f05de)) (q (w 0x22262da81db16c6 0x17ae2f5847b0c85 0x2286290852b0021 0x17f445cc2870d29) (w 0x12cc219865b117b 0xb6a460c953095a 0x9dc0f648c5853e 0x2a9c1bd831284ef)))))) (q (q (q (q (q (w 0xcca464c65d0d06 0x175c5bc48cd93be 0xf7444948d1858e 0x16bc306864491b3) (w 0x12441ef86d0929f 0xc524dfc4bb097e 0x2c761768a7d83b2 0x2de61ad83611031)) (q (w 0x153245ec8bd0d21 0xeba5cfc52b08ea 0x12cc4b58ba1892e 0x12ac21988bc9747) (w 0x2e9e4aa867b174b 0x92c19883870691 0x18342d7894d049a 0x2c045984349841a))) (q (q (w 0x175c3e487a11292 0x1e942b6438791a2 0x166c181864b0e5a 0xc0a580c5d7038e) (w 0xd6c3f249e193c2 0x193c58047e58586 0xaa4059459b8b36 0xdc1884b01853e)) (q (w 0x18ba514ca2905de 0xe8c3a387cd08da 0x5aa5d4c2c30bae 0x101a5d5c319173a) (w 0x27d41824bad88da 0x270a4fac9cd130a 0x270e34c869504fa 0x28925d7c4d10cd9)))) (q (q (q (w 0x1ab25d8c1f303f2 0x180c3134bb38cf6 0xbbc5148312976b 0x1194235840e9453) (w 0x2dce0fb8b7288d7 0xd2a5dbc99d0c5d 0x145c3544bb985de 0xb0c1d14bbb8c06)) (q (w 0x17142e38626977b 0x6c40d78228977f 0x14cc24c8a409783 0x46c0664bc38cfa) (w 0x3940a382f10936 0x1d443dd85e6978b 0x2f261758322978f 0x20f22b3c5670cad))) (q (q (w 0x1f345db4bcb8a62 0x6325e6c3a10e8e 0x10d40494bcf8132 0x10cc01d83d297a3) (w 0x2f560fb858e97a7 0x12b23acc759080d 0x14e45e54bd781fa 0x8c42b4862e9797)) (q (w 0x2f6e3a583a297b3 0x2ca5eec1f50649 0x21425efc0990106 0x2f860d781b50ada) (w 0x15aa5f1c0cf0961 0x230c46b8be58bae 0x21925f3c3a7075a 0xd41e94be98a02))))) (q (q (q (q (w 0x3ec0b584b1086a 0x46c09088d497d7 0x1bb43db85e497db 0xe2c5a347b78b8a) (w 0x2fbe35a8a22968f 0x15b25f8c38f1765 0xa9c5154bf38b92 0x163a5fac1b90b9e)) (q (w 0xa441904bf78ca6 0x6c40d7822c97f3 0x126024858e97f7 0x2ff622184470b15) (w 0x191a024c0470091 0x156c2b54bff8c1a 0xc5c32e86949803 0x10ae215856a9807))) (q (q (w 0x2fca602c5d50d21 0x2a343464bf38b8a 0x301e01d83ae951b 0x2c00a80110ec5) (w 0x1ac430686c69813 0x6dc6034c0b8d5a 0x17142e4856a980f 0x303e3098a22981b)) (q (w 0xdc4608c5f1131d 0x27c23c80b89827 0x305e35a8974982b 0x306615982b90e45) (w 0x1e2a60dc6b51825 0x23d400a800b0022 0x151c50f8406983b 0xe8450a822e943f)))) (q (q (q (w 0x19643584c1f8702 0x308e577822e9843 0x12b2612c2710ad9 0xaac5cc40e981d2) (w 0x309e6098bb31446 0x30a65408a7703d5 0x9a451585f10d25 0x1aa432c859e9857)) (q (w 0x30b62d686b90c1a 0x30be35486590b39 0x16b4616860d0d9e 0x1cec3da4c2d8d72) (w 0x30ce1c88b909863 0xe661178a150731 0x6d45fd8aa30add 0x13442564a15835e))) (q (q (w 0x1e846064bfb8926 0x7dc611858e986b 0x1acc4c74c238ab6 0x30e62eb862e986f) (w 0x287a61dc4530d61 0x174c3544c3d88de 0x197418a4c3f8b9e 0x310e28088b49883)) (q (w 0xc8a622c6730d55 0x862623c741128e 0x31262d0859d054e 0x187a2b0c5d10ac1) (w 0x270440d4c4b8556 0xd345944c4d8a06 0x313e24d83b29653 0x299413483890d55))))))) (q (q (q (q (q (q (w 0x1802628c2d3059a 0x2140b546018c26 0x31562f7895498a7 0x185462bc3910d55) (w 0x30a65b88c2898b3 0x316e07d83690625 0x2a0262ec0990165 0x2dc461486930506)) (q (w 0x191a540c6b30cf6 0x1ae43344c2998a2 0xeec2f0856a98a3 0x318621983d298bf) (w 0x318e1d483a707f9 0x31961c081fb0641 0x162a633c1fd0649 0x1822634c441087a))) (q (q (w 0xa405c4c6b8f7a 0x8141984c6d8176 0x31c629884c698df 0x167405bc0b70b3d) (w 0x31d622983f498e7 0x16c26245938b26 0x31de26c866c898b 0xc4a63cc46f0a8d)) (q (w 0xaa40534c7b81da 0x148c63ec189030e 0x187c3554c7f8836 0x320e360866c9903) (w 0x19b2642c9491661 0x4343b04c878d76 0x127c3324c89820e 0x323628b84b89917)))) (q (q (q (w 0x1a42641c4e11905 0x15d445e4c8f8bd2 0x32463e6862c8aeb 0x1d66238875911a1) (w 0x2d5a649c05307e9 0x13846434b5780a2 0x325e1ee8a20992b 0x326619a80510279)) (q (w 0xcda4bbc9770975 0x132c264805d02e2 0x45c2644c9b8926 0x327e0398140993b) (w 0x19ba650c9431265 0x1afc3364ca38b5a 0x45c4f884ca994b 0x32a6239862e994f))) (q (q (w 0x132c264845107e9 0x43409f4cab8936 0x162a656c06d0342 0x4f2657c60507b6) (w 0x15e40f54cb180e6 0x13c0a045798076 0x2eec2c54cb38276 0x2d7265ac3dd1266)) (q (w 0x44409d4b5d898a 0x32e655381ea996f 0x20c05e4cbb862a 0x32fe2fb8696997b) (w 0x24ca660c99f0b21 0x16b43354b199632 0x1674367859e9987 0x331e2af857e998b))))) (q (q (q (q (w 0x1ae4664c5b30cd5 0x3ac03981369997 0x16a42af857c999b 0x27414e80b2999f) (w 0x124c2654cd18432 0x335610b8a0c99a7 0x12fa66bc6bf1991 0x16410e4cd987ba)) (q (w 0x16a42af8cc499b7 0x337e2d4866a99bb 0x2f92670c2730f6d 0xef44ec4be58ab6) (w 0x27b43f74ce38ab6 0xa8435747ef9286 0x1f6e3ed84a499cb 0x334a673c9430979))) (q (q (w 0x9e40594ce9824a 0x1b5e36b84a499d7 0x592676c55b0ad9 0x19920bbc16f02ee) (w 0xb8c1824cef8abe 0x33ce1ad859a99e3 0x301a509c0771425 0x12c418c831305e2)) (q (w 0x231c5ea886c99eb 0x11b446785ad0b72 0xeb41d383a907fa 0x154267bc7b10eb6) (w 0x27441824cf98346 0x33f630a86ae99f7 0x33fe35782ad0319 0x25aa680c0f10749)))) (q (q (q (w 0xea45444d0389ba 0x341e5368d05874e 0x1b0c684c4810aa5 0x3436052818c9a17) (w 0x1aa2687c1db0631 0x134c4ab4d118c1a 0xb340594d138926 0x2c162928b049a2b)) (q (w 0x345e1d583a90979 0xff268cc0610805 0x1aba68dc55308be 0x347e3098d1d8a56) (w 0xc12690c44f0319 0xe9c5244d2381ae 0xa0c0f34d25875a 0x34a630b85a49a4f))) (q (q (w 0x34ae1d683a917a9 0x3432696c57b0961 0x14bc3574d0d8a5a 0x184c29e86ae9a5f) (w 0x21be43787809a63 0x1ea2699c19b0281 0x19ec62c4a0b9416 0x19ec1c88ac49a6b)) (q (w 0x1cc43d44d378d82 0x132422884ca9a73 0x34f626884c89a77 0x34fe3ea87270609) (w 0x6846a0c079026d 0x35163598bb29a87 0x351e259802f0281 0x352639687a50add)))))) (q (q (q (q (q (w 0xe726a5c5371a79 0x353e1ad8d4d988e 0x233a6a8c6030b15 0xb041d04d5397ce) (w 0x355e2d486689aab 0x3566263805b0991 0x13646adc6b30cd9 0x124c2688d589abb)) (q (w 0x35862f4857e9abf 0x290e52183d10b01 0x2f9a6b1c1a70aa1 0x2caa6b2c77b0f42) (w 0x2cae1d583a919ee 0x29226b3c4e1117d 0x21b44618d05153a 0x16b42d885a9119e))) (q (q (w 0x31ca6b4c3ad074e 0x2a745f34d6b8cb2 0x35b61d383a907fa 0x19c26b7c50111ad) (w 0x359c6434d718b66 0x312c3564d67917e 0x341c3d94c4b8d52 0x3bc2564d079a56)) (q (w 0x35d624984d31ae7 0x35626bbc4ef0959 0xb8c32b4d798cb6 0x35f624b84ac9af7) (w 0x17fa6bfc0cf0271 0x157c2c04d818512 0x3fc03081389b07 0x33ee67d84a49b0b)))) (q (q (q (w 0x361e225844d0d5d 0x10bc255865b0d21 0xd6452e4d89885a 0x29a61af8a689b17) (w 0x231a6c6c19f0a9d 0x36462d68d8f9a56 0x18b26c9cc8711a5 0x17fa6cac2c708e2)) (q (w 0x12646ac4d97850e 0x366607183a49ab3 0x19ba6cdc5b9119d 0x29b46314d9d8b62) (w 0x364a6d0c7b31b3f 0x22fa6c9c8d309c2 0x368e3ad8d931a0a 0x288c30c8a2b12e9))) (q (q (w 0x2cac3d0851717ce 0x136463188bb0eae 0x232c42085bd0cda 0x22fc2368621113e) (w 0x34aa595c2211b26 0x2cac2d488c71b42 0x364c45f846d113e 0x364c68388be9657)) (q (w 0x367c3d34d07913e 0x231c2d488c31492 0xe9c59588871a0e 0x364c45f846d075a) (w 0x180c29d8a229657 0x1e844f68be70b16 0xea463187570eaa 0x364c45f846d075a))))) (q (q (q (q (w 0x21b42d888c70b6e 0x19ec65a4d079656 0x1d543d089ed17ce 0x341c45d8c630eae) (w 0x21b42d885b7118e 0x368c3be846d1656 0x364c45f83ad0756 0xb0c3164b2b8cd6)) (q (w 0x34ae1ad83029a0f 0x35ba6cfc75b07f9 0x364c45f8b2b0d66 0x16a46c7886c9b43) (w 0x1e844f68be70b6e 0x363e63187570eaa 0x363c6d08ad9116d 0x1acc6c988bf08da))) (q (q (w 0x1df2595c89f1656 0x16c45724d8f9b3e 0x36660798d989b3f 0x233c6d0c6b90cd9) (w 0x3bc5fd4da39656 0x369e35c866a9b4b 0x318a6d4cb2b119e 0x1ecc4998a6d0a82)) (q (w 0x33dc6c888c70efa 0x22fc1d58da90b5a 0x22ec59588cf1b26 0x227e44f8da309b2) (w 0x21b467bc5b90cd5 0x2cac46786b9113e 0x11fc04280bc913f 0x34d635a8d349657)))) (q (q (q (w 0xe72613c6b5184d 0x44409c4d91832a 0x368e1fa84c69b27 0x36a60cd85091039) (w 0x26ea6d5c0ff0649 0x234a6d6c0f509a6 0x1264539489f913e 0x36be0b8813e94e7)) (q (w 0x15f26d8c2f50669 0x349e32f85811a4e 0x234a6d9c20d0495 0x44c64c4db58cde) (w 0x32640878b1e9933 0x227c42084af0cc6 0x1d2c161839e9b6f 0x235c3da819106ce))) (q (q (w 0xdf4359858f027e 0x27c419981ef00a2 0x44c1d683a90cc6 0x326c09f4367913e) (w 0xe7e0898ce900a6 0x221c40e83670955 0x3cc07a80ef074a 0x21b43368db701c6)) (q (w 0x321c45f4367918e 0x326e3b9875b1a0a 0x33c45f81a70275 0x143c2528501103a) (w 0x43c1d383ab1936 0x227c33686b311ae 0x17435183369937 0x132c264845107ea))))))))) (q (q (q (q (q (q (q (q (w 0x1332674c89f022e 0x198c58883330d46 0x22da58fcce9163e 0x2d0446783671936) (w 0x234c6da85b30b6e 0x33a61be839a86cf 0x1f5a6dac10f113d 0x227c465884113be)) (q (w 0x145c22f85529b6f 0x36dc14185809b73 0x36d446985a9199e 0x33c09b4db78abe) (w 0x17a435a86909b77 0x19ec55b4dbd8cf6 0x335c6b74dbf8c06 0x26040f7858e9b83))) (q (q (w 0x233c682875513da 0x137c45f88b71b82 0x36dc46388d309c2 0xeb41d483671b6a) (w 0x17544b14367913e 0x1d5c6b687a10ad6 0xeb41d38d0508da 0xe3c1984d6d9186)) (q (w 0x234c1b38d6c9b6b 0x3fc0f789809b6f 0x370e26f866c9b83 0x19ec6e2cc050ad5) (w 0x370c45b850111ae 0x1e7c1d683a70d72 0x372617e86569b8f 0x27b425e8dc10b1d)))) (q (q (q (w 0xeac1d48dc71286 0x19aa6e0c89f075a 0x16b46d34dc78d7e 0x234c6e088c71b97) (w 0xd9c4618db7119e 0x1a5c523881c9b6f 0x15ac28188d70baa 0x232c42087a10a02)) (q (w 0x373645b83ad074e 0xfd26e7c5031039 0x11442cb8dd180ba 0x198c33784c90996) (w 0x227c08b83370666 0x32946b74dd389b2 0x373a6b7cd690b7a 0x32ac1d2813d01d6))) (q (q (w 0x35a46b7820b047a 0x136444f81170cde 0x36dc45d836711a6 0x32ac6808a3c9ad3) (w 0x45c106820b046e 0x133211bc4d9113e 0x87458880511b5e 0xa8c19584d9022e)) (q (w 0x34146e687569a03 0x16b459c88cf0cb6 0x35a444382371a02 0x227c19582a30cde) (w 0x234c45b8dd309b2 0x36dc45d83671186 0xd9e351866c846f 0x374c11b89f10992))))) (q (q (q (q (w 0x234c26c889f022e 0x366211bcdb71176 0x227c24984af073e 0x36dc45d88d309b2) (w 0x21b211bcd67046e 0x230c6928be71b36 0x69c68c8140873f 0x8c259cc3a70752)) (q (w 0x1adc4aa4d018582 0x8de11b88d29a33 0xc526b3c20d0669 0x68c09d4d6981ea) (w 0xbc01c813c9adf 0x2de467483369b37 0x3d46cc80ef00a2 0x36a444f813b027e))) (q (q (w 0xb0c631875f0e96 0x16dc45f886d08da 0x234c26f8ad9192a 0x318e26f88d296f3) (w 0x85c1d28d991af9 0xea40f7858f118e 0x27b44c0889f075a 0x318c6cd8be70f3e)) (q (w 0x2de43438237113e 0x184508830a874b 0x1ea43ab84030e62 0x137c56c839f0fbe) (w 0xe9c1d481c711a6 0x2b621cfc5630d0e 0x2de64698a118b72 0xe94467839f10da)))) (q (q (q (w 0xec5bc81ea873f 0xbb407a8d69154e 0x8dc44f839f110e 0xe7e2b183a5119e) (w 0xd844438997138d 0xd34250889f06b6 0x16cc56c439f873e 0x233c1cf88c311a6)) (q (w 0x137c6ad439f874a 0x234c1cf88d7074b 0x1acc6b284bc873f 0xeac1d48a11119e) (w 0xf3c08b88bb01fe 0x8dc420839f107e 0x271e469889f1b86 0x100c0d080690ff9))) (q (q (w 0x21b469287a714da 0x28f40a08887138e 0xbc46188d309be 0x20fc6038d99079e) (w 0xea41cf81130212 0x8dc44f83a71082 0x16cc64d88ce873f 0x8dc6cd83d50cde)) (q (w 0x231a3fec39f116e 0x371c46185ad1b82 0x341446b88cf19ae 0x1ff427088bf0a02) (w 0x22dc5368d1701fe 0xd2443649c7873e 0x221c6e08d25118e 0xbc01c8a3d119e)))))) (q (q (q (q (q (w 0x230c1ea8a7f1ada 0xe7c11b889f1196 0x16a465a88c68693 0x235c359867b0cd6) (w 0xeb41d583490a02 0x1ecc3d3839f116e 0x2d0c6a94349938e 0x2c1c3fe48879682)) (q (w 0xea41a488bf09c2 0x138444343498756 0x16b46e348879906 0x341446b88cf1197) (w 0x22dc44388bf0a02 0x1d6c3bd87a1073e 0x370446148878efa 0x341446b88cf19ae))) (q (q (w 0x230e1cf88b70a02 0x20fc40e80391671 0x138446b87fd0a1e 0x231c46188bf1906) (w 0xd243be875b110e 0x22dc11b889f1082 0x16dc58f4349873e 0xf545a0866f0cda)) (q (w 0x22ec08b84d91b36 0xe7c11b88410692 0x38418a4237913e 0x64409f434983b6) (w 0x8de11b88d2873f 0x303a1eac1a7026d 0x1c2c10147fd8a56 0x230e1ad839c910f)))) (q (q (q (w 0x1af420884750c01 0x2c00a87668c03 0x2ee2463c8e50022 0x29941b489c78712) (w 0x284616982cd04d2 0x29fe07080f10ecd 0x133426483ef189d 0x2c7e0428164960f)) (q (w 0xc941bf80c11449 0xc4259cc32118ca 0x9325a1c1db05de 0x100a5bcc2090596) (w 0x2ee65bf83dd044a 0x19a25f3c60d0b45 0xec0f34c0f89b6 0x326e2af87a298c7))) (q (q (w 0x32d606980d90da9 0x2b12682c34702a5 0x2aea68bc65b0d6e 0xcfc1344d2593be) (w 0x1a5434882871aa7 0x1f9e3f383049acb 0x271224cc49918e1 0x34140c34c71821a)) (q (w 0x35b60788aa69a0b 0x13326ccc4e30275 0x326a6d4c11709ae 0x2f740e74c9b8b56) (w 0x1c8436987030206 0x116c30f4daf8e46 0x2bbc5e04db7855a 0x21741ee82c30b1e))))) (q (q (q (q (w 0x6c42d485b310aa 0x68409b4aef836a 0xc9425280ff019e 0x1e9c3f9873b0eea) (w 0x15bc03080690f52 0x2bbc42883bd142a 0x6d40d781b30362 0x2124422866b091a)) (q (w 0x15ba50ac4d909be 0x1acc5f44dc1877a 0x6bc0d98d2a9b9b 0x32b459e8c4e9a57) (w 0x313e26c811112ae 0xb0c3f980791065 0x66c4094dcf858e 0x33c09d88650a12))) (q (q (w 0x137c28088449ba7 0x374e35988651ba6 0x374c42684e11add 0x2acc1134d6f819e) (w 0xc9403b87371066 0x43c083883b035a 0x3fc0d781b30362 0x21720d6c04f00c2)) (q (w 0x6b60d68dcf0d72 0x89e26f8dcd1089 0x1fcc40982c71435 0x5040c881a10336) (w 0x1acc42e8865044e 0xc944a387410d72 0x502113c1b30362 0x89c42684e10346)))) (q (q (q (w 0x6b407f810f1076 0xfca0d6c0cf1ade 0x25fc25f4227891a 0x2f021f9c3dd16fe) (w 0x204e38d87f38586 0x6c42d883f310a9 0x286e57f858e87e7 0x6d40d883dd0b1d)) (q (w 0x35be26f8b5895ff 0x29f26e6c1170995 0x6bc6e04a7d81fa 0x374e4288dcf836a) (w 0x12ea5a8cb510961 0x2bfc42a4dd58a2e 0x37663608c769baf 0x21826edc6630629))) (q (q (w 0x13844304ddd990e 0xdf41944ddd9bba 0x2dfc3da8d450e76 0x16c41f988550a2e) (w 0xca60d981b10cd6 0x211403084df134d 0x1ecc5368a93080a 0x2dfc1ee846d01fe)) (q (w 0x214442a885d0652 0x6c42db85b10b72 0x31dc4248ddd109a 0xca63358b951076) (w 0xca44198a150cd9 0x2122194cb951076 0x183455d43f398ee 0xca619488609077))))))) (q (q (q (q (q (q (w 0x21824d3c7f310b9 0x20ca194c3290d66 0x11b431647f38fe6 0x344c5f48844942b) (w 0x16e46d34be98652 0x377e21983d09bbb 0x3786358865b099d 0x321a6f1c6b918ed)) (q (w 0x2fa44264de589aa 0x204c3d44be99bca 0x6d40d785d70ada 0x2112409c32910ca) (w 0x1e846e786b91b86 0x16b442a8aff0f5a 0x2bbc428881310ba 0x2bfa409cbe91092))) (q (q (w 0x214442a85d7164a 0x16e42db85b110ba 0x6d40d788131066 0x2fa4424832910ca) (w 0x140456c8844836b 0x219464a884d036a 0x25ca0dac8610652 0xca62bf85810866)) (q (w 0x167c409c4531579 0x20dc4e68d2a964b 0x175c42e4be9836a 0x16dc2dc885117c2) (w 0x6d469588369bcf 0x1dc0ea824e9a57 0x20cc54f88509bd3 0x2bfc42a85a90b62)))) (q (q (q (w 0x6d441b81b115b2 0x21845f487ad0e26 0x16b456c4deb908a 0x1eb46f5885d1bae) (w 0x375e422886117d2 0x373a6f5c60d18e5 0x21545bf8dcf93de 0x6c42d985ad10a2)) (q (w 0x2136280884c8363 0x21846eb866d09c2 0x218435d884c9bdb 0x17f2426cded1bae) (w 0xc0a6ebc4370512 0x373c57f4ded8726 0x16c42db885510a2 0x19ac43048518cd6))) (q (q (w 0x17545778be09b9f 0x1e84181834d0d26 0x19ec5e08713139a 0x373c0d8885d0586) (w 0x6bc0d988511066 0x219443081b5106e 0x6b418341b1909a 0x6d441b81af0366)) (q (w 0x218435981b090a3 0x21120d8c84d10ca 0x12c2577c1b114c6 0x33c5784be18cb6) (w 0x21943598aee9b9f 0x1cc43da4aef909a 0x16c442a8aff060e 0x6d441b81af0366))))) (q (q (q (q (w 0x1b64389485595de 0x215441982c31782 0x3294336885d035a 0x20dc0d781b309be) (w 0x21940d88845036a 0xb244ac41ad909a 0x6c62258556835f 0xd2a0d6c1ad10c1)) (q (w 0x16b46f541b385e6 0xd2e0d683f2836b 0x2acc4d383f38d72 0x357442446d98e5a) (w 0x34ac4324837835a 0x379c3f9484d906e 0x1c4c426872d0f4a 0x21941f9885d17d2))) (q (q (w 0x374a1f9cad9106e 0xfce1f988450b6e 0xfcc0d68ae51091 0x1cb43d286d91066) (w 0x19220d6c34b10a2 0x15521a5c5ef08f6 0x21821f9c1ab0902 0xeb42ae41ad835a)) (q (w 0x157621b8d80875b 0x20ea36cc4931a79 0x3d453f47f38d6a 0x20de35e8b9e9067) (w 0x2de241dc4931a95 0x19ec46448458b5e 0x21360068caa9093 0x2e9a300c41d0c01)))) (q (q (q (w 0x3d45d148518d6e 0x21762e28bc690ab 0xb7a430c6b312e9 0x121a16ec2dd04ae) (w 0xd2216fc4890822 0x125c074434985e2 0x13cc27f840e81d3 0x12262ad8a48890f)) (q (w 0x1a64601865b1a59 0x219607d83730d2a 0x1a6432d8bd30961 0x3ec1b989c11806) (w 0x269e6e484a49193 0x1a6453fcdd702d5 0x3040248a2495df 0xc1c18182910676))) (q (q (w 0x1cc452283250452 0x7dc171873b0e36 0x9bc181433b835a 0x1c6c398833b0452) (w 0xc1a137c1f705c6 0xb8c398826f0036 0x15ba137c31b113e 0x171c13787a907f2)) (q (w 0x7dc2c7822d16e6 0x1adc511426f8ab6 0xfe635e8d088677 0x2dfa512c5b91b8d) (w 0x32d4243476f8ede 0xc1a57fc1ad094a 0xf742c54b799a92 0x30225cfc55b0b17)))))) (q (q (q (q (q (w 0x35945c84ba3921e 0x14845118615050e 0x264c34885ef1746 0x19ec429890f0ffa) (w 0x149c26b83f28ffb 0x2e9e02181fe9723 0x22745e0cb951169 0x1c4105824a978f)) (q (w 0x1c743c3851c97a7 0x2fa61ee84bc8f0f 0x19441dd85d90ad5 0x2dfc61883249807) (w 0x63c0cd81529813 0xbac1924cab831a 0xa5c3054d098202 0x1b2437780da9a57))) (q (q (w 0x10fc20240db835a 0x327a696c3d914b2 0x38409d4c9f81e2 0x32e46b44d3d8216) (w 0xfc402f4cb981ea 0x352e30c85a29a93 0x20326c0c69b0cc9 0x1ac26e9c46d08de)) (q (w 0x81c1224de78c32 0x37be51d8b309bd7 0x37c608681070f81 0x28ce2d285cf1465) (w 0x288a0d8c1b10aa1 0x40c06d4df38d66 0x11ec2a94df58202 0xa3c14b862c9bef)))) (q (q (q (w 0x311e623839a9bf3 0x59c15482851aa5 0xa160c4899b02ca 0xaa602c805d0999) (w 0x354e02780530999 0x1a426fdc6b717e1 0x197c2584dfd8bee 0x380635f86689bff)) (q (w 0x2ec23fac1ad0fe9 0x6b43644bb1835a 0xe0d680028d93 0x1b4236ac1ad0da9) (w 0x6b436946d1835a 0x1c8e0d687228da7 0x1c82392c1ad0e49 0x6b43664721835a))) (q (q (w 0x9560d682548d9b 0x26ba4dfc1ad137d 0x6b460c49af835a 0x2ce60d68b389833) (w 0x32d23f3c1ad0fcd 0x6b46d74cb5835a 0x36be2db866e835b 0x380e26f84d311f1)) (q (w 0x932702c0df11a9 0x242a703c0710416 0x236a704c5b10b6e 0x1afc4734e0b89b2) (w 0x137c4734e0d91d6 0x37c07588d49c1f 0x1b4c38682009c23 0x385638f87829c27))))) (q (q (q (q (w 0x124369870d03fd 0xf842c741ff8182 0x382e7018e0a9c2f 0x91270cc94d0669) (w 0x7bc1224e1b80f2 0x387e23788109c3b 0x1c12710ccb5081d 0x4fa711c1cf0da6)) (q (w 0x1f02712c1a500f2 0x240c00a800b0022 0x38a636a840e9c4f 0xe8c715c37f1831) (w 0xf641fe4e2d873a 0x71c1834e2f88c2 0x93401682469c63 0x38d632e86909c67))) (q (q (w 0xa26144828702d5 0x168c542c1b91509 0x38e658a856a9c6f 0x38ee06584ef02a5) (w 0x38f608a8d530271 0x133257cc11715f1 0x388a71fcb0707ea 0x388e18183050046)) (q (w 0x4120f1c1e30b09 0x9841bb41058006 0x14645474e4184ae 0x81452a4e438a36) (w 0x2db252ac3370666 0x277c3584e4581e2 0x348e1ac8d229c8f 0x2cca724c3b91c51)))) (q (q (q (w 0x14c55e4b3383de 0x39362d3859e9c97 0x1672727c1c70461 0x17442e7859f00ba) (w 0x4fc06281409ca3 0x39560fb8a449ca7 0x368e6af84931b45 0xcca72bc5df135d)) (q (w 0x15b266dc33119b6 0x25fc4994a0b9416 0x23942468b7f1cb3 0xf741fe4e5b9b86) (w 0x397e2eb86269cbb 0x39862e685d30d21 0x15f2731c0691c9d 0x195a631c57f18c6))) (q (q (w 0x3ac09b4e658922 0x39a608084ba9ccf 0x3402d80571955 0x16402a8caa9cd7) (w 0x38c09d4e6d801a 0x39c602c82189cdf 0x190a590c0591641 0x331448186c50902)) (q (w 0x249c2e885cd0b9e 0x98c12e82d905ae 0x13ec2868a8e85af 0x1aaa06dc6d101b6) (w 0x16b449344fb99d2 0x98c12e82d905ae 0x190e2d8892685af 0x173c3218cc5124d)))))))) (q (q (q (q (q (q (q (w 0x190e48182d70ba2 0x98c48789910afd 0x99e2e885cd04ce 0x167433784d51579) (w 0x173c49385b11ca2 0x190c16b85d1083a 0x190e4f884c885af 0x26ba4c8c10f066d)) (q (w 0x14044724e518702 0x279c4958ad91ce7 0x1aec5604e75924e 0x173c2e98e751206) (w 0xe6a73bc9271ceb 0x39844954e79931a 0x1dc0ec824a9cc3 0xc54076837a9cf7))) (q (q (w 0xef42444e7d8622 0x2c661ee8b189cff 0x2d3e1f28103169d 0x398647285011cc1) (w 0x29862e785d314c1 0x7dc29d8e5b11e9 0xb5c48c8a61115e 0xb6473b85b3121e)) (q (w 0x145c131825d0442 0x249c2e785d30d52 0x1de406f873e94c3 0x17c0ca882b026e) (w 0x313c0c0818307e2 0x90c16b885b0322 0x173c2e986a90d56 0x120c12e826305b6)))) (q (q (q (w 0x249c29f84170b72 0x107473b8a6110fa 0x60e2eb892a8303 0xd343e68c370c5e) (w 0x6042a3898b0f2a 0x248c1be851708da 0x16e448786ab0d52 0x298443e89270b6e)) (q (w 0xac42e685cf0ba6 0x60c48741819cee 0x1cfa0c1c5b70d66 0x29867298cad1426) (w 0x394e06f81071a85 0x5740c286a31335 0x26408680b5026e 0x350c0b9816482bb))) (q (q (w 0x1cfc3bc807d01d6 0x20ac2418e5302ba 0x107420b8191032a 0x199c4934e5b8a7e) (w 0x69416c824314c2 0x39dc0c0864105b6 0x24aa121c25d04c6 0x60449386b30a12)) (q (w 0x249a0c0c2431056 0x90e0c089030d76 0xc82530c38f1589 0x90c5604bf797ee) (w 0x173c2e981811206 0x90e08884cc8303 0x2b062658c930271 0x412649c94317d1))))) (q (q (q (q (w 0x45c10f4e7781a6 0x872740c13f1642 0x2c6211cc0510472 0x15fa741c94313da) (w 0x17442e6823b0466 0x1c943e24e858302 0x3a1e30389ae8f8b 0x135441585031205)) (q (w 0x239439f849f01ee 0x28f433284a7018e 0x174c10f866f05da 0xb5c2e8842104c6) (w 0x60411d89270466 0x8ec5738926818f 0x120c05a44a78302 0x105c07681310126))) (q (q (w 0xb5c0c08239083a 0x1ae412e826305b6 0x154002866b0cde 0x60411d84a7018e) (w 0x2f6c3da4093924e 0x4dc47a819116fe 0xc641a6866f09b2 0x99c06380590126)) (q (w 0x8e40f789190562 0x8ec493826305ae 0x248a049c1810466 0x1ecc16a8a6d1512) (w 0xef41ee8b7f1016 0x3a14481890f032e 0x7bc16b891909c2 0x60411d8ad911ca)))) (q (q (q (w 0x8ec47a866f124e 0x3a02063c9270302 0x8e40c880c709b2 0x604493826305ae) (w 0x60411d8ae4818f 0xbfc1d14239924e 0x1e84252856f04cf 0x1ed43d6874b130a)) (q (w 0x243c1de8b7f0ab6 0x8e447a848d1d0a 0xac456c88e5018e 0x249c0f782d71232) (w 0x24c44b81810476 0x39fc5518a528127 0x246415885b3121e 0x249c0c081ef05ae))) (q (q (w 0x98c12e82d910fa 0x1ae416c40c78126 0x249c131809304ba 0x249c063866b0473) (w 0x199463b849e818f 0x86c2e885d305da 0x3449380c7112e 0x6041318093043a)) (q (w 0x8ee250842105ae 0x127c11d864115c9 0x31c44b82ed0cca 0x174421085d30942) (w 0x874006825d05b2 0x60413180930436 0x370a049c92705ae 0x249c04988e50472)))))) (q (q (q (q (q (w 0x31e07a83128127 0x14244728da51055 0x19442c541818a02 0x370c730421b9266) (w 0x8ee64a89028473 0x267c2c542398472 0x202c03c8e5a84bb 0x2a741fe42d7832e)) (q (w 0x20aa210c56b05ff 0x239428484b301de 0xf7421083b7077a 0x243c491846d0ab6) (w 0x1cfe33a89ae894f 0x1e842b583b70955 0x368c28b85470f22 0x24642ad841d0926))) (q (q (w 0x11b44958e731206 0x129c47a82d71206 0x356c0c189031256 0x243c2d889190d76) (w 0x199c2dc89230b6e 0x60e73a887d0472 0x1dfc19086551265 0x2dfc3da87b30e76)) (q (w 0x145c1c788af03ee 0x174c35586a906fa 0x16cc48781830b9e 0x248c2d6891911ea) (w 0x4ea11ccc771cea 0x129e08782d781de 0x8e649186b90471 0x1c6c43ec1bf0461)))) (q (q (q (w 0x151c1db879b0b06 0x17462e885cd143e 0x37cc1be85171391 0x2eaa481c6b31576) (w 0x20ac4cb89238336 0x225c1a683610a02 0x240c49587e51752 0x60c16182210b9e)) (q (w 0x1f962b1823908da 0x17342e986b30d21 0x50403983d29207 0x239426f80ef0966) (w 0x240c49584170a02 0x65c0ca880b1056 0x1f963f285630322 0xdf428b834d1315))) (q (q (w 0x1acc55d8df3131e 0x60c16185cd0b9e 0x27e22e6c23908da 0x225c4158667034a) (w 0xd6c1b086ab1016 0xe8c1be806100d2 0x173c2e989c90ba2 0x243c0c182c31cea)) (q (w 0x1d2c2e6892b0fca 0x8e423685470f36 0x3bc50c84b28ba3 0x23d4472882b07ba) (w 0x28740c085010a12 0x199c1be83a10e8a 0x174428b8c3f0d62 0x173c2e985cd1256))))) (q (q (q (q (w 0x8e423681830586 0x1f9448785a91232 0x137c1cf41819cea 0x140407f806111ca) (w 0xf740fb86db0dba 0x246442d8c4f11ea 0x39d43f2890f0b52 0x202c481892b0306)) (q (w 0x8e40c08191032e 0x199c590821c8b9b 0xe3c08786ab1302 0x39d413185cf0ba6) (w 0x4fa131c1830442 0x1ac405d866702fa 0x1b7428b8061187e 0x24c2e785d30b9a))) (q (q (w 0x8e431084170906 0x23d41ee841d0a7e 0x216c0cb880b189e 0x64413188af03ee) (w 0x16a448c81830302 0x24e73a87e5121e 0x6062ed85d9135d 0x2c1a049c0930475)) (q (w 0x60e0d18111167a 0xfd211cc1c70605 0xef4252423b80ae 0x105e172830284c7) (w 0x163a20ec2e90641 0x1b4c60c45cd9762 0xbd408c8ad48b9f 0xf142b74119892e)))) (q (q (q (w 0x7d436845d18392 0xb0c31745d38e42 0x1f96161839a8bb7 0x202e2a384f508d5) (w 0x20ae33b83550d19 0x189242dc3bb0841 0xff2138c62d04e2 0xadc39148978776)) (q (w 0x147e223851e915f 0x12ca472c37d0739 0x24c49348f5805e 0x240e0368c708127) (w 0x399a487c0ed1b31 0x7dc741491980ee 0x24ae08186d0924f 0x29124c5c37f0e41))) (q (q (w 0x2d3a111c39b0446 0x150c1d149c983fa 0xe0427f89ae93f3 0x2a26079813c9433) (w 0x912551c1f50da5 0x355256ac1ef037e 0x3643684b21832e 0x111c21f862c969f)) (q (w 0x313e2978dfa987f 0x10aa6aac1030da9 0x1e0c28943c38786 0x1034289442b8e3e) (w 0x144e2468262881b 0x1aba1fcc52f07f1 0x1834297838f0d7a 0x1b5427c840e8e3f))))))) (q (q (q (q (q (q (w 0x98a6d1c3df0f07 0xa3c1014dfb930a 0x8b2147c22d0462 0x19dc3464e5b8096) (w 0x399e31289209cc3 0x1b52739c2c70c5d 0x121273ac40f07be 0xa541cd4e819b0e)) (q (w 0x17142e58ac69d0b 0x18641c88aba8b97 0xcd40dc8b7a9d13 0x1f02745c09305da) (w 0x35b4553821701c2 0x23fc1768e8b066a 0x276e07689da9d17 0x38a2746c3531cc1))) (q (q (w 0x1c82747c3bf07b2 0x1b542434887910e 0x6c01182309d23 0xfe60d183f89d27) (w 0x1892147c709051d 0xc2a74ac43d088a 0x39da74bc1c106ae 0x41273bc23701b2)) (q (w 0x26402f4105846e 0x169c3068b869d33 0xaec15a8720970f 0x142c27c8a8e856b) (w 0xd561aa84168577 0x412206c4090819 0xcf433c41058182 0xa6404b441789d2)))) (q (q (q (w 0x13a618f839a8533 0x19e61dc83df1d1d 0x3a6e0c6845b0d61 0x8b272dc0451cb5) (w 0x396c25e80470082 0x33a61a68ce89cb7 0xd8e0e083630615 0x12f2061c1010185)) (q (w 0x18347264e9d8202 0x1942014e4d8abe 0x7dc2c84e9f87be 0x3a8e1a68bb69d43) (w 0x15f219dc6190675 0x4045e44ea58b4e 0x10fe21f83fc9793 0x9a2752c55f1d49))) (q (q (w 0x24c51a42698126 0x1f5e04987d6946b 0x291a1c2c0930709 0x24c1b44a478126) (w 0x289e0498a2686d3 0x277a4bdc09312f5 0x24c51549df8126 0x2e660498b989457)) (q (w 0x2dea5b8c09316e1 0x24c4664b7b8126 0x2e049800a919b 0x424e1c0931385) (w 0x24c00a40118126 0x228604988a0802b 0x30aa613c093184d 0x24c62d4c2b8126))))) (q (q (q (q (w 0x30a60498c2898b7 0x3592540c0931501 0x24c6924d658126 0x28460498a109a4b) (w 0x2952142c0930509 0x24c7234a558126 0x38de0498e369c8f 0x1f52049c0931509)) (q (w 0x41c3b44a8585d2 0x2a1633b8a849d4f 0x1f3a33cc2370cf1 0xe043914ea98016) (w 0x3ab61de8c0c9d57 0x1a5c21b82890bf9 0x19ec1b9816b182e 0xb343088b468bfb))) (q (q (w 0x14343c34b478426 0x3abe00a87688a1b 0x2c00a80110f39 0x3b40cd85fc9d63) (w 0x10fe221843e9d67 0x3aa24b6c96d17d1 0xc52754c0150022 0x161275ac1bb036e)) (q (w 0x3ade2da81d70bda 0x43c75cc38f14a9 0x260c32e86ac9d77 0x1e1a75ec10f071e) (w 0x13ae32584eb17fa 0x102e204840b0a39 0x3afe00580150ec1 0x33f2760cc591731)))) (q (q (q (w 0x3b0e5158cfd8722 0x3b0633d8c1b1d81 0x632762c39104d1 0x3b1e08680a31a0a) (w 0x197417789b10d61 0x3b2603e803c9363 0x360a765c64f0605 0x447574d838b56)) (q (w 0x9b41cd4eaf8016 0x1c8a766c3031c46 0x28aa767c34f06ae 0xf7c25e4ed18c2a) (w 0x156c2b74ed38206 0x28ac1c88bb29dab 0x3b6675a8d0f1daf 0x33fa76dcdb70319))) (q (q (w 0x17dc3494cff8722 0x68c67f8a2b1732 0x1aba76ec6b70cf6 0x3b0c5aa4edf8722) (w 0x379e1c88de69d87 0x2e62770c391148d 0x68c4114ee399fe 0x6843f84ee58336)) (q (w 0x291c34c4ee78336 0x3bae52389749dd3 0x15c2776c19b102d 0x76c6c14eef8bae) (w 0x291c16480b29b07 0x1f40b2816b02e6 0x3bce04e80b29de3 0x236277ac6b71dd5)))))) (q (q (q (q (q (w 0x359277bc3d71936 0x1adc33d86ad071a 0x26f608989bc9df3 0x3bee06f80eb0f81) (w 0x3bf616582d104d1 0x20c77fc14904d1 0x3c06523816b02ce 0x3c0e30f841b1955)) (q (w 0x32d42524f059b6e 0x1e1c28e84290f1a 0x66c4874f0789ce 0x81c050805e921f) (w 0x83429e8c809e13 0x260c4c08ebd0cba 0x51c1424c81871e 0x3c3651586949e17))) (q (q (w 0x389a760c52f1d81 0x3b02787c5350a7a 0x72c1814ec18d6e 0x33fc77a4f1186ae) (w 0x3c5617a8d669e27 0x3c4a19dc33b1de9 0x2912789c6b70a5e 0x3c5e3058d2b0702)) (q (w 0x804391837f1489 0x3afe0088ebe9e33 0x1e7a78dc09d0169 0x2d4c1344ca19942) (w 0xa541004b53948e 0x3c7e6848bc91e3b 0x4da790c08b0015 0x3c2a791c071021a)))) (q (q (q (w 0xefc7244f0b820e 0x3c2a1d3c3a71c93 0xa7c1224f258026 0x156c1e14f279456) (w 0x3bdc53c43c38f42 0x35c77281369def 0x11d42a94f29819e 0x9a2796c6c31e57)) (q (w 0xaea797c9df14ea 0x3cc606980d90da2 0x2c6c25c4f33894a 0xa0c1344f3587ba) (w 0x6dc51e88389e6f 0x3cee08783849e73 0x2a9c1b489df18dd 0x2dfa637c2ed0626))) (q (q (w 0x168279ecbe912fe 0x2272592c5b1164a 0x2c2a79fc89b1906 0x3fc0f7889311b2) (w 0x2b9c4c183310b62 0x1ab4357865d0c06 0x31bc44d86bb071e 0x25fc5f44c6f9e72)) (q (w 0x3d062db8ae692ff 0x18b2637c48d18dd 0x252c7814a919522 0x83432e82f50d62) (w 0x277412d8d430d72 0x43c75e89910666 0x226c1c78ebb137a 0x33c79c8517172a))))) (q (q (q (q (w 0x24545cd856e93bb 0x288477b8a1e9d77 0x4dc3fc8061032e 0x2dea77bc19b1a86) (w 0x14bc6374b7b9086 0x2a0c77b4c6f819e 0x223c067810f1a86 0x27764ee8b9518de)) (q (w 0x2a0e40c850f1e7d 0x20645418503111d 0x3c9a4eecb9513ba 0x36dc0c54a83861e) (w 0x3bde044816298df 0x2c3a781c10f1301 0x2272793c8910ede 0x19ac44786b30a02))) (q (q (w 0x226c79385b71e82 0x3c0c0f7820d1126 0x19aa4eecb9513ba 0x257c5984f038b62) (w 0xb2c407892d11a2 0x3cf448e4f398592 0x3ce412281ef0412 0x24f403b834d06d2)) (q (w 0x41c08688d503b2 0x235279cc0ff10c6 0x167a79fc107021a 0x2c542b74f438c22) (w 0x3d0c48e855b07ba 0xda40df8241046a 0x33432f8313062a 0x235449682f1028e)))) (q (q (q (w 0x203c03080770eb2 0x3b47918d43026e 0x1d660cf83bd10c6 0x39ec12282cb0b75) (w 0x379c48e8f3d03de 0x76449e807706d2 0x218c79c8f3f0ce6 0x20f258ac0ff0ac6)) (q (w 0x2c5273dc47708fa 0x203a58ac48d0a5e 0x271a79cc8d100f2 0x1d624e3c26914ca) (w 0x14044834759962a 0x29623acc759162b 0x1d644e54f4389d6 0x20f451589ce8eb3))) (q (q (w 0x24e42968523013a 0x218c68586c30902 0x24e6296883c8903 0x24741138ad51e79) (w 0x2116165848d108a 0x24743088abf1c6d 0xc540df8241044e 0x1c446a82f101c2)) (q (w 0xdac165884500ee 0x211643184b51456 0x20f455fc52d1e59 0x1a5434c867d0bde) (w 0x68c3618c13108a 0x1a442178552908b 0x19ec35b852f117a 0x241c0d1884515ab)))))))))) (q (q (q (q (q (w 0x2b52422c9310ac6 0x2352240c1a30902 0x384078830f1bd6 0x54463f4c13826e) (w 0x20f4120834a98ff 0xbc40708c7f062a 0x304c03b807111aa 0x68c4318a2b0596)) (q (w 0x20f21a5c9310d86 0x1a5434c867d0bde 0x24c43618abf0696 0x68c2408ad50346) (w 0x24c42b1884501fe 0x24f479f434b920e 0x20f2240c373121e 0x140c41745ef8a6a))) (q (q (w 0x12d42508481108b 0x1d64498834b0a7e 0xa9c15082448697 0xe4446a86b100ee) (w 0xda432e852f1e46 0x69c0768319062a 0x244c0ed88630692 0x1206483850f105e)) (q (w 0x3c8c09b807711a9 0xd2c28084808eb3 0x243e0378bde8903 0x38d249ec3731689) (w 0x14ac290883d0bea 0x1adc0ed83151db2 0x9145418ce4968b 0x28ac2fa82071142)))) (q (q (q (w 0x19ec0ed89930d22 0x3c446a80710d6e 0xd244988863168a 0x17dc13448a19226) (w 0x76c49e88449507 0x24c448988a1120e 0x2ab655682689143 0xd2e1a584811141)) (q (w 0x28ac5a18b5f1559 0x1206125824f053a 0xc62450c1011c91 0x41c3cc4aad9dae) (w 0x2d1664a834a9687 0x277445a8501114d 0x18646394b5f968a 0x3d0c3ea4bdf8b62))) (q (q (w 0x15ac3cf894313da 0x2f7c47f855b07ba 0x377448285d70a16 0x1404609c3bd091a) (w 0x3ad418c836916c6 0x227c076831505c2 0x23fa63fc34b13ba 0x1f54134855b17be)) (q (w 0xc4c170866105de 0x241475a8a03069a 0xb241264ce59bba 0x20142d8820900f2) (w 0xda460988d10ac2 0x24140768eb50ac6 0x304c1344d0b9bba 0x342c189866105de))))) (q (q (q (q (w 0x1e843e48ce50c9e 0x37744828eef0f3e 0xef40768eb5091a 0xda44e34c138a02) (w 0x6fc0e98c12938f 0xd2c4ee889f18fe 0x14042cc4c13968a 0x103c4e486d498ff)) (q (w 0x304c63f4ce5926a 0x1c43b44c13968a 0x8c6fa4d0b80ee 0x12942b78be91bd7) (w 0x1d544c287a11286 0x156c1ee83fd0eae 0x2f7c1b44e35891a 0xbfa71bc31916c6))) (q (q (w 0x15646a58ebb07ae 0x74c4e38bdf0412 0x247c2d88e37037e 0x3774497846d1c6a) (w 0x219c44f815501da 0x2ac448485631736 0x2d145af8c131212 0x1d8a17fc34b13ba)) (q (w 0x10cc2ff4b45820e 0x332c5afc5810afe 0x1404609c8fd0b6e 0x3b418c8b6306de) (w 0x3aee28088fc9c6f 0xd2c64a8e3703b6 0x377c2bf4e3785fe 0x38dc64a8c7e9daf)))) (q (q (q (w 0xda418c4e378696 0x140c4844ed981da 0x3b644188f411e5b 0x342c127824b053a) (w 0x24542db81db0692 0xd2c17f8e3710ce 0x38de3688e4285ff 0x229a7a0c503104d)) (q (w 0x1e7a7a1c81b0a06 0x312c2b585170dc2 0x22f434884110baa 0x156c1ee86e18d66) (w 0x197424688ff077a 0x12343704f45862a 0xef47a0855b07ba 0x2ab675a8aac8dc3))) (q (q (w 0x16c4370c6e11e89 0x320c32e893d0b72 0x1c45924f45862a 0x371c37082090496) (w 0x28ac32e8c831e8a 0x3ad418c8b63062a 0x23fa370c93d096a 0x145c6f94dc79e82)) (q (w 0x3d165cf8a590c06 0x250c4f68dc707ba 0x12341de84a50eda 0x16c44f34f47819e) (w 0x320c49e8f471e93 0x146445046e18dc2 0x24cc49a8be907fa 0x3d1e2468ed307ba)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(21,103366240837765),(36,1612345298024325127),(73,1040433780048076967),(91,9187550532977523704007),(97,1062178850868946647605405974547),(99,117110606307506),(100,100067639189659),(109,2150145891370244266486866758385668),(116,118761551470739),(130,243207025671061508),(140,117110270566547),(174,77681158476436849422303367),(187,1004389038701052044),(192,2292182188181463838263381710028846),(193,8523409194030259167394),(214,28317776298909169624835092882556359134184931999748),(215,7674633757517434462344),(216,1153045214162182304),(217,9224227824150620070045),(218,136905372786914),(231,10773348923201055662084),(232,10773348927599370608644),(239,99517413433477),(241,8707908163811694452869),(243,810742502202318980),(244,1026919682631073957),(245,1026915284316102788),(246,1026919682631049348),(255,487301465229069176036661291519012751187972),(256,10847144907794660253702),(257,10847144912193109417990),(268,819750800968704134),(269,13209409048328652177495),(270,1035923583082487942),(271,1035927981531652230),(273,792375319181330021054232731685),(275,3800484190580992409622),(283,67),(284,11363649245956354228265),(285,126457663250575),(289,122060287959238),(298,1769972931565568044),(302,1661888742552256599),(305,1531279404348096532),(307,11806154924345126027285),(308,102266259734690),(311,886454532439467932373360123940),(312,1657386792661942317),(315,1026919682966593668),(322,67101360454354063468970132),(324,1067448230181314708),(327,970634455073768626038872539142),(332,1216014784571498502),(340,999917878961823879),(346,14610330271413866733609),(349,14610384314611207356482),(363,972894628239089814),(366,131953274978448),(367,131956429430928),(380,837769598330101906),(383,76169005118242937845227572),(384,11363464595622852853780),(404,623994323909329235071697453192),(407,105014636109975),(413,9335092956520913322141),(420,125906229469331),(421,1116992224732307541),(426,1387177408666705956),(433,11363433064927097757716),(435,136904164704447),(436,851279847053607069),(444,1135011022027194523),(450,824258248483979412),(451,534854477731978015660608815121),(460,18740564029510922006691848),(463,118757323243553),(466,16980582613),(467,32039855016569794759639046),(470,224307217989731),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(481,1878057676241018957),(483,11953940565911115702276),(488,116561924366468),(489,125358017388676),(490,1013396237888684168),(499,12027736550504854511622),(504,126458200178887),(505,9445818456959444779153),(506,126457663250566),(507,126458200121478),(508,16175079569),(517,192420978090061),(518,1567320846488952860),(519,15053020595190753755202),(521,923326993851793540),(523,224308694573117),(524,932334193106534532),(526,1396149973305188390),(527,986377388634980484),(528,3984951637365066612804),(529,119860593524899),(533,307041169819174324852864073756),(543,180326282944580),(565,123314603042287727034376258),(576,626467786025364097802358243464),(579,15053020599039514230850),(580,13134545706772720951337),(588,120411020517574),(590,1126021967331434643),(591,981902380739747986),(595,972894629782618269),(610,14966907031),(628,11806186453391546572823),(629,886402246508459093845873360962),(637,11807069266133645754416),(646,262472306053458114084564647965),(649,1531279404482338836),(655,33551602631941034418470978),(686,138554573168781),(688,15436906723),(691,126035018155287723565793317),(698,633901773896658357116762423493),(700,1049447026616762533),(709,1612349146651181143),(713,131407277514886),(716,1008892086827352149),(717,4612194980714644938793),(741,208915598762037),(742,487301963791058876397327476192998517260292),(743,262463237744567271133242507268),(744,13134536697925339521029),(745,17613609726801645310645872814238875652),(749,1657386792527724585),(754,13429788193594314162220),(755,13429788191944442740780),(757,77380144857964065217847501),(759,136354408808652),(761,633898146676441616215547707565),(766,9335079421528614609044),(767,1135039063399170220),(768,9298244508218461790415),(772,1648379043718479918),(773,1648378493358686254),(783,1080995317645164718),(801,8191327264456335212694),(811,1878068121400131634),(828,32039855025580842439712786),(868,1751936540138848260),(869,228702445502496),(870,1751958533056086060),(871,1121523314164293729),(872,1787965337157812228),(873,1823994134176776196),(874,1842008532686258180),(875,107606942218116409841975316),(876,1121518367436087446),(877,3800452665381587591190),(878,4169401048307872350216),(879,1445717610041311280),(880,5132066192778886937222603912962133),(882,3318031),(883,3481873),(884,3514641),(885,3547409),(886,14352044320389790793794),(888,3252501),(889,3318037),(890,3350805),(891,2287643989510319243286),(892,3318043),(893,3416349),(896,3318049),(897,3252517),(899,3350821),(901,3252519),(903,3350823),(906,2892073),(907,1612349146651058246),(908,7674566190327676371077),(909,3547433),(910,14499618272979467206722),(911,132506655137975),(912,1783483730447679532),(913,1819512527466643500),(914,1842030525603495980),(916,2531625),(917,3449141),(920,3547445),(921,2548009),(925,3547447),(927,2535605765745535260714062871642156),(933,3547457),(934,3252549),(936,14942340130748496445506),(940,9150346256867960979602),(941,3481929),(942,1481740908830965798),(944,756685010740740136),(945,1026900988382969956),(946,100616052572296),(947,954843394345042004),(948,1134987379439861884),(949,1080944183911415920),(951,1535784104560877606),(952,3449173),(954,3514709),(956,936835043887792261),(959,3514711),(961,2535563669437339004807910449528836),(963,32040076422541273222185026),(965,963850593599782998),(971,3514721),(972,819735405523927094),(974,1035908187637710950),(976,3416421),(977,8560329705973257527465),(978,3481957),(981,31133566489239492101455880),(983,34156213174254881468710950),(984,3481959),(987,307042983687519092713074475052),(992,1008886589873487968),(994,1652879341253935148),(998,3481969),(999,810728206269186100),(1002,1860053722890649650),(1003,1040435979809554582),(1004,9445872508950864920789),(1005,32644723813297375276466196),(1006,13134568224770857803817),(1007,15385039458423552778281),(1008,138548934582325),(1010,1441214007326769193),(1011,51177427936563469212387987540404125700),(1015,15237506057473788264470),(1017,139104396042430),(1018,51177427936563469212387987541813526534),(1022,9445872508951468974180),(1023,8412530547011919970441),(1029,8276094665860639745236720700375072),(1033,131406002446470),(1045,1711436585125765173),(1049,99515802632276),(1051,132506252411087),(1053,1121514519011123350),(1054,136354073264332),(1055,887309742778802308),(1057,136351724003460),(1058,136349911621717),(1060,138000857268372),(1062,1035946675980648595),(1064,76473413554725100480798930),(1066,7969952806079831261316),(1069,3984951637365066670150),(1070,307042076661112988414421516332),(1072,16980582588),(1074,9445872502353392214173),(1079,1544768760739938326),(1086,1333156202632519688),(1091,262474118076966323544475885574),(1092,76171218997788997823201428),(1099,1477236208484065350),(1103,1491011),(1104,17614096576441723353639437664293937158),(1111,14905478176593219559468),(1116,1153060609606918317),(1118,9445872513900076630220),(1120,77380587588826833606058132),(1121,1441220604396478496),(1122,1080968925809049744),(1123,981901280825409620),(1124,9445872501803636400285),(1125,139104932995303),(1126,824256599887724694),(1128,1657393389933207569),(1130,136349240836228),(1132,1035926876180766772),(1138,175934678728736),(1146,972894627433619589),(1153,972863841108107399),(1159,53199119397689495685046407),(1164,761196308493156485),(1169,8412562073858579079316),(1171,15237474527328594223145),(1173,119989097627488584571437060),(1177,1540287703718486098),(1178,12618036870511105556559),(1179,139105000063037),(1180,1117016417613070540),(1181,104465887043734),(1182,139100368961693),(1183,1540282755446382614),(1184,3023205),(1185,3383639),(1186,2810185),(1187,3383607),(1188,3416445),(1189,131401304367238),(1190,1071984270166614182),(1191,9445818463007362384041),(1192,138003206545556),(1193,9445872506201884500116),(1194,17181941996),(1195,14497276114),(1196,7674638264415596716168),(1197,6936791011218812985484),(1198,140754200305877),(1199,3121521),(1200,981885336094474395),(1201,16980582636),(1202,129754452688948),(1203,123709554868360),(1204,1612349146651205702),(1205,118761551708341),(1206,1535784103621312534),(1207,34155880916661281571020838),(1208,140754468872421),(1209,76171182140357687318487176),(1210,17181941948),(1211,1589822351347433494),(1212,1544781406935744532),(1213,9445818460257979302050),(1214,139104932921560),(1215,1616848896913981462),(1216,12282282134),(1217,12282380438),(1218,3416405),(1219,2892097),(1220,1445708813008764960),(1221,14610298722576773791788),(1222,2629941),(1223,140754468831420),(1224,12752183462),(1225,16980385980),(1226,855770251199168654),(1227,81919253839900),(1228,86321730322568),(1229,999885439275024526),(1230,139104999669869),(1231,3023207),(1232,819737051435286580),(1233,136349441753140),(1234,1153060608666992819),(1235,8458606640825314068308624958464037),(1236,1607847196626649136),(1237,1080945831702069300),(1238,1855536379099480096),(1239,262470492037476332793191841836),(1240,72845971841933581833568418),(1241,824256599686299783),(1242,103366241001619),(1243,117110606307475),(1244,140754468945981),(1245,118761685950612),(1246,104465886945415),(1247,119998505593084561080893444),(1248,1153060609606459549),(1249,9445872479810987868322),(1250,972863841242349704),(1251,815247201609728157),(1252,13209409044479287418887),(1253,136349911851093),(1254,3416373),(1255,1153060609002676412),(1256,2793781),(1257,25692699239112873404039188),(1258,25692699239113973116993556),(1259,2924885),(1260,30528992889958886600376340),(1261,139100503318685),(1262,824251646380515380),(1263,105015642783906),(1264,2213848007116409045024),(1265,117111143162004),(1266,1391659019605147668),(1267,16980582632),(1268,127554691555464),(1269,1013428677844189334),(1270,3383655),(1271,2941285),(1272,116010759012502),(1273,1139532766213980314),(1274,15384967400829514850324),(1275,140752589619408),(1276,1441205213448339504),(1277,10134519894),(1278,116558367064148),(1279,10939973686),(1280,4611965271844411719712),(1281,37783433377473435774976036),(1282,34155880916661280966967316),(1283,1445688469291941908),(1284,118757188182025),(1285,32644723813277031559643172),(1286,1121523316177813670),(1287,9298019300196190748820),(1288,8892145892378209919121),(1289,972870438983278725),(1290,1657386792662081584),(1291,2213848007116409012244),(1292,17614238560736589151031174496499720236),(1293,31133455808773400576704534),(1294,3449161),(1295,3579091732649654616072),(1296,3579091732649788833800),(1297,140754468847838),(1298,139104932995241),(1299,76171182117838041390874820),(1300,1026924081684324520),(1301,1139514621721690274),(1302,3449129),(1303,6936754982421794029713),(1304,130856783429811),(1305,69823804902881143901438114),(1306,623994323909329235074650570885),(1307,1387141674270367780),(1308,11990861078954968186946),(1309,1603349094557589540),(1310,100617461989524),(1311,1481731012152557588),(1312,1126021967331868829),(1313,76473118411324070242320516),(1314,1396149973036736550),(1315,1139514621251829917),(1316,13134536697924198768681),(1317,12752183474),(1318,1126024165750956215),(1319,1544764912113598486),(1320,8302007728900404797638),(1321,10920927384338698674214),(1322,7010587001310781128854),(1323,1387177408264028180),(1324,1540282755446382662),(1325,2287666510258040504352),(1326,2287666510258040471572),(1327,9445818464106941382829),(1328,140754267414711),(1329,140754200363221),(1330,138000387637410),(1331,1333127614860410888),(1332,1711436586065731629),(1333,14020088513050473570349),(1334,3514697),(1335,2695465),(1336,2951794330158475034632),(1337,120411020517526),(1338,8191210155471317213334),(1339,103366375415941),(1340,1026919676791791668),(1341,1026920776303419446),(1342,959366238378991749),(1343,72544293960492768682025108),(1344,76473745596095335159365794),(1345,9335119980315284979874),(1346,15237573608719084118071),(1347,1477242806694625288),(1348,972894627567829125),(1349,93700975464149376611794982),(1350,114861087508179586625601596),(1351,14610298737421724516418),(1352,1589832798251384880),(1353,1477236208819634246),(1354,141303955292272),(1355,14698561693),(1356,8560320698774472466596),(1357,972895730301067411),(1358,2924873),(1359,10920981453922841731110),(1360,1932099771184054342),(1361,122406174453919455710953476),(1362,508966136084504593),(1363,99517749108884),(1364,67404108418090684514402440),(1365,6936696433976766767237),(1366,9445872498502953894036),(1367,1531332180906229780),(1368,1134992876326625365),(1369,3481897),(1370,26297162157928486757777430),(1371,137454927200439),(1372,15973703870),(1373,140754468847806),(1374,117661570228358),(1375,1139543211977072800),(1376,569517707998579937306322583700),(1377,8560320698775009263749),(1378,140754267414718),(1379,1711436586065690677),(1380,10920927384338228887560),(1381,846764701413179539),(1382,29319919505397767626555414),(1383,1031443076219043973),(1384,1126024165952250003),(1385,7748434238013413949587),(1386,1139542662422732960),(1387,15973728443),(1388,16712007893),(1389,118757793120404),(1390,594278926303732229409510375560),(1391,34155733495849772264980502),(1392,8560320698774472663204),(1393,14429905059),(1394,16712007895),(1395,16712007905),(1396,118757323341857),(1397,7674732831760427630725),(1398,2582850441485029261320),(1399,633901773527669405504108732564),(1400,118761551200325),(1401,76473745654672370307825840),(1402,1062975421308764229),(1403,986391683225854100),(1404,999917878962200759),(1405,87970997764105),(1406,87970862522377),(1407,56494339996462971996124668918069895174),(1408,7047444454062500708488),(1409,113260906021007),(1410,8302007728900203405472),(1411,69823657410009289765077124),(1412,1441184868859117585),(1413,33249260460539738727956502),(1414,954848891298914388),(1415,102767107193236858792738836),(1416,109413689344135),(1417,103366240018453),(1418,136354475253845),(1419,6936754985170774499476),(1420,13209409044479757443110),(1421,188570942341128),(1422,824258248953725061),(1423,7563885732483294199953),(1424,1441205211233591313),(1425,972877037261029509),(1426,75264155684703894810968198),(1427,1607847196761096240),(1428,1153060609605869629),(1429,72845344589573134576918664),(1430,77380144799411771631329440),(1431,9150657041529354633318),(1432,14020088513050473963580),(1433,1071983720074371111),(1434,1040455766186188839),(1435,576949881743031782161245421718),(1436,421967749342159458715783104809592705564676),(1437,100617259638807),(1438,118757994446981),(1439,118761551708293),(1440,136904701681880),(1441,819738154302996534),(1442,1026903737162039396),(1443,1085494516071653521),(1444,841876607301413200737071677508),(1445,881490688558545369538071666756),(1446,1040435979809603759),(1447,119989023840511190087385094),(1448,107602257204514689204895780),(1449,76470978332271153312407700),(1450,9445872513900143747260),(1451,1044962122310688903),(1452,972894631594852533),(1453,140753462124734),(1454,77380034145969475148890263),(1455,76171182117838041390612644),(1456,1477242804748034056),(1457,124806717800596),(1458,9445800442560532553888),(1459,1477224662806372369),(1460,1040432131183132807),(1461,1135011021691650204),(1462,1031423832416747653),(1463,1153060605110141103),(1464,9445872480361146392738),(1465,13208364209366676987945),(1466,1013428677844287638),(1467,999899734335553686),(1468,30528992813381748808515604),(1469,9150409318809092767876),(1470,6936718953624775065733),(1471,1612345298226176038),(1472,1080961229026295973),(1473,9298239956233342033961),(1474,6494006103054195196039),(1475,132506655170758),(1476,1040455772025438319),(1477,7969952822021810364549),(1478,8560320698772593418404),(1479,118759538032788),(1480,1153054010859249809),(1481,1499314),(1482,1499317),(1483,1130533264211607716),(1484,1153043562075881634),(1485,1135032458745126981),(1486,125355601207437),(1487,1612349146651205719),(1488,7859263343234412232836),(1489,1026940575633997924),(1490,5192923331761425261497769799622866),(1491,10846928735012546469897),(1492,37783101282034712773468192),(1493,68915708509049480019157140),(1494,1477242806694608904),(1495,140754200223957),(1496,2150190453584585897409895756611588),(1497,140754468716734),(1498,1657456062096048176),(1499,111230510583050449625677872),(1500,886464203846024866999950450725),(1501,140754266480735),(1502,1441214007192395808),(1503,202317723689008),(1504,138550612820022),(1505,139102919516317),(1506,118209647976595),(1507,138546787041332),(1508,1396163717401862163),(1509,136354408882380),(1510,626473224678613055879686520864),(1511,8191210140627239051399),(1512,887303695062114436),(1513,1044935730206638215),(1514,13208332681418425950249),(1515,972894631594729605),(1516,7464659628802952667877398832029704),(1517,238048294338592),(1518,11437229051169969717255),(1519,1121523315976298665),(1520,138003005079700),(1521,117112082825237),(1522,13134644792563942072388),(1523,1085495069048881318),(1524,1540287703248683030),(1525,68916630976868551216070813),(1526,136353871487108),(1527,139104396099806),(1528,140754468716727),(1529,195720251220004),(1530,1139542110049312935),(1531,108210298300744259745538086),(1532,11437229051170506792998),(1533,136903627808916),(1534,1612345298024915023),(1535,9445818460808339390640),(1536,1603340847884836932),(1537,1603343596529541197),(1538,140754468946029),(1539,108312969494662),(1540,31133566489222998084861974),(1541,76171551124778208997392574),(1542,195720251220036),(1543,1153058409375604949),(1544,1153060609002537133),(1545,5111783782572358790495232984907872),(1546,8892262985418631422092),(1547,16980517052),(1548,1819512527466668073),(1549,139104395632813),(1550,981902380337037398),(1551,16624501118823952294346760),(1552,130857119236286),(1553,31133566412661804285370376),(1554,13134536697922923634724),(1555,1139543211775533218),(1556,77380144857964063808045201),(1557,633901773896662832675353378978),(1558,1121528813870366817),(1559,9445804950009457393862),(1560,2941239),(1561,9445818455307022860450),(1562,229255355867204),(1563,139104932954300),(1564,13577366650332836921392),(1565,1126021966526472382),(1566,3579091726050168807432),(1567,1657386791655301168),(1568,138000857333908),(1569,1135007168165748790),(1570,140753461821563),(1571,2287666511357552230422),(1572,70126220951332925597876358),(1573,9445858997602965242062),(1574,633901773896397117542921576502),(1575,16980385975),(1576,136905372795096),(1577,7564011834922329342097),(1578,140754468872397),(1579,140754267521199),(1580,140754267545775),(1581,7859128224801036189853),(1582,6493974569610130817159),(1583,1603350193599430733),(1584,130307430326404),(1585,71335183677961894102401192),(1586,1396172513025081391),(1587,11437445226701466550279),(1588,1612345298024800335),(1589,1765472634030112814),(1590,7674638256168252850309),(1591,72544367756494956485935258),(1592,972863841108033671),(1593,1121527164670107874),(1594,131407076188294),(1595,17181909207),(1596,1585320401456857105),(1597,103366241173661),(1598,67102983767830900373586054),(1599,123155772317781),(1600,9445813930266851614870),(1601,16980582625),(1602,15385147574504980783164),(1603,16711950552),(1604,92369111253032),(1605,75566202636138020875944082),(1606,1540353673946349638),(1607,1153060609606951141),(1608,1914091971422060592),(1609,1860043276791988246),(1610,2040033),(1611,31133418946813199999303688),(1612,972878136772558983),(1613,1040457421293019305),(1614,999917878962176183),(1615,972877036052947077),(1616,1607841698129043538),(1617,136905372786904),(1618,139104932995288),(1619,972895730301067430),(1620,13577312604388260708369),(1621,67103426624814250410000526),(1622,14496702599),(1623,1612350795918622799),(1624,972859992817410181),(1625,118757994430599),(1626,15089819494550180372486),(1627,118761685516436),(1628,8412674663849934520452),(1629,8412530547011919970436),(1630,62870636653085369849487496),(1631,1139548160047677613),(1632,1661888742552027174),(1633,140754200436967),(1634,9187550532977523703905),(1635,1062977070912282788),(1636,140754200436965),(1637,16712081637),(1638,720662262109577349),(1639,1121526065091354820),(1640,450660955346235410771977764998),(1641,972895731307823254),(1642,9187519006128649724039),(1643,139104932995301),(1644,1540287703718486038),(1645,8486358058452854882472),(1646,1121527164602982497),(1647,140754200355045),(1648,307042983687519092713074475045),(1649,3800484189481279455252),(1650,32704912707004740883904877098631510030087232831492),(1651,1860034480363323414),(1652,175934679785520),(1653,57128128270896396512624776),(1654,1603340847884836900),(1655,1126026915805282482),(1656,1387141674270367764),(1657,563012082606710825),(1658,7859258834688257720454),(1659,140754200436905),(1660,140752589668568),(1661,25692699239116721896177684),(1662,140753663410351),(1663,1153043562142892182),(1664,1333088032106094600),(1665,123709354033333),(1666,549711270947254737214635131022),(1667,1657386792661942313),(1668,1396163716931960851),(1669,1135000024628928636),(1670,8301967182757513920662),(1671,1031427680908943508),(1672,1153058959735447774),(1673,1761493),(1674,72844237712862870622011528),(1675,139103322136766),(1676,16980476129),(1677,99141362954797304303370308),(1678,1153052361591742654),(1679,1153054010859184318),(1680,8191295734861366821014),(1681,1387155418031472669),(1682,9445872507299181199522),(1683,70126147096801536703266948),(1684,1040455772629680294),(1685,1648378493358686247),(1686,12619050174929571536904),(1687,140753462108350),(1688,140753663287486),(1689,118757793104008),(1690,16980517039),(1691,139104932864175),(1692,2924853),(1693,972895731106570390),(1694,972895729160028307),(1695,36875853429412795251048468),(1696,761196308023378065),(1697,92918800089233),(1698,139104932839614),(1699,972894628239016069),(1700,569517103203430547493825347719),(1701,1044962120431952038),(1702,2287666511357552099350),(1703,37781219506949421613187094),(1704,1612420065151172678),(1705,999917878961578119),(1706,123615875086332472095555588),(1707,1153058409308528856),(1708,999919528296767623),(1709,16980582616),(1710,16980582615),(1711,1121518367436087431),(1712,9335137996365948010660),(1713,1153045214564909213),(1714,9445872513896787853474),(1715,1040432131183288470),(1716,117110136520868),(1717,1130540411641463015),(1718,99517749108869),(1719,1121513419298078901),(1720,1153058409979617496),(1721,118761551708317),(1722,14430150813),(1723,986407079945396372),(1724,1130525566757953671),(1725,15385134050509878386741),(1726,118761551200403),(1727,972865490509692949),(1728,1157556511042060466),(1729,1040457421158785193),(1730,972865490374549513),(1731,140751515803838),(1732,9445872495206566863053),(1733,2287634983410173452308),(1734,1013431976446263453),(1735,188571613446212),(1736,1441205211233746973),(1737,972895727750643848),(1738,202317723713553),(1739,1135039063399170237),(1740,74961665921338909939384468),(1741,118760477474949),(1742,136904701575337),(1743,136904701567145),(1744,16712081624),(1745,20771337584984556978544290535389151236),(1746,136903627808925),(1747,16712081640),(1748,1013431976379072695),(1749,1396198901304148006),(1750,14430150837),(1751,136904567357609),(1752,100616455241875),(1753,8560329682331811217544),(1754,12282380454),(1755,131957436235919),(1756,1153045210403168337),(1757,87970997665813),(1758,16980517093),(1759,139103120580719),(1760,1603336999258464292),(1761,17181909205),(1762,107603843818215887296282692),(1763,1035951070067343445),(1764,126035018141776923609833493),(1765,16712081639),(1766,972895731106496695),(1767,118761550553109),(1768,126457663250599),(1769,131951059804241),(1770,1540353673946349590),(1771,131957302001805),(1772,139104932864215),(1773,116010624778388),(1774,16712081577),(1775,130306356584580),(1776,8781650096413811916950),(1777,16712081623),(1778,16711950551),(1779,137454457438383),(1780,1044931882184417413),(1781,215421516141055864845348560917),(1782,11363478105322022117412),(1783,940942028867029695485570416676),(1784,123155436830816),(1785,139104932970718),(1786,215421516141055859897210675204),(1787,9445818456959444689056),(1788,1657386790648406055),(1789,1878056575655624724),(1790,1153060609606852781),(1791,124808865546388),(1792,1139547611097530584),(1793,14564368470),(1794,1116979029250982020),(1795,1044935730676441223),(1796,1121524411662123108),(1797,136903760986196),(1798,9482747966750479745108),(1799,1121528263174127700),(1800,136349979156614),(1801,252559716987521837668862312452),(1802,12876304794493026664514),(1803,1612345298024448007),(1804,8781695141205171814550),(1805,792726454291169425),(1806,792726454156722215),(1807,1134986279256858705),(1808,2150158272886700134584118252052486),(1809,51177306242105847302383458256748167174),(1810,972870438781894801),(1811,1008926177124515936),(1812,262470492037476332790507159556),(1813,14905446627756126642217),(1814,122113314174699270299787296),(1815,1477234009930588228),(1816,11363649242107862130708),(1817,1044931881915957381),(1818,17115859184528020143457646131664027676),(1819,2150175607069896720337864199553028),(1820,3984951637364395507720),(1821,116010960257179),(1822,8191327264454791561351),(1823,549710667369995814319500083332),(1824,103915929854108),(1825,119687567288493311217205314),(1826,125906229543045),(1827,9224444015624163000482),(1828,262470492295739758674184388614),(1829,117661570228361),(1830,132506655170726),(1831,10920927384338698674184),(1832,2150158270771006118244577152786476),(1833,92919269843089),(1834,11437445230550093045801),(1835,20771479616327491572077834781940203566),(1836,1616848897383784530),(1837,103374078441400680801665031),(1838,1477237308465479748),(1839,13577366650333441073200),(1840,1711436585125773371),(1841,10920927384338698674193),(1842,15385134050510213890067),(1843,13577884562641187070032),(1844,12617996332616565317651),(1845,8191336262859966857351),(1846,8191336257911895941255),(1847,972894628239032467),(1848,819750800968704151),(1849,1657386792527724561),(1850,2150158273491163044394182490865668),(1851,3136189716049103593478),(1852,169878707732528),(1853,1117016417277452433),(1854,9297996782198054027428),(1855,13134545706773861802025),(1856,9445813944562516213904),(1857,1860043277261791270),(1858,1441184869329002535),(1859,18777597050402363529304283675741339692),(1860,140754468790447),(1861,8264965603269557403744),(1862,208915598770235),(1863,17614096576441723279861470218716069894),(1864,262472607915924082622751358980),(1865,1333091880732368901),(1866,1657386792527716423),(1867,1387137825308483604),(1868,7305658333200229924999),(1869,9224371949784257527958),(1870,12617964804669589348371),(1871,1477228511097069575),(1872,13208364209364596613161),(1873,111230510583009215724888112),(1874,1085497268072390852),(1875,1134990128218931324),(1876,981897982156111924),(1877,14905446627756328017964),(1878,195720251220053),(1879,1135026966690889852),(1880,1035947774888738918),(1881,139103523217565),(1882,12148039828),(1883,1085493417432424617),(1884,824253301151514774),(1885,1026943868732211285),(1886,17181687991),(1887,981897982156013608),(1888,1139543211976859810),(1889,633901773896662856317604896930),(1890,105015844110498),(1891,67103426701361150826791047),(1892,59243416400319521383055493),(1893,1387176309222187044),(1894,435612606965043339685143058709363996901382),(1895,1819512527668027438),(1896,9335138000211553984674),(1897,1540278906819895303),(1898,1603338098971279396),(1899,70126147164364328347664516),(1900,815247201072857245),(1901,72544367756494956485935254),(1902,76473007712843028371882134),(1903,140753462083759),(1904,1139515721770090653),(1905,9445732859425439613078),(1906,10805313564),(1907,10804756496),(1908,9445872506199065510045),(1909,1153060604506030237),(1910,92369781587996),(1911,13134644792563807584292),(1912,42040263495061917167090103663262236805),(1913,6494042131851214160008),(1914,1139534412461129885),(1915,56825896815999337094086789),(1916,1139534415682527394),(1917,1008892638194090080),(1918,1085469776657326242),(1919,783720904035377307),(1920,76470978287234057325674641),(1921,140754200354985),(1922,4868370109736605151514842136494226),(1923,56494339993990114342801429279533342726),(1924,7305698876042572267655),(1925,8191084039838142464147),(1926,9445872513896116764834),(1927,123160269258848),(1928,1387164214124494893),(1929,9335065900284372033686),(1930,1040432130579153043),(1931,110628149976019908373700661),(1932,549947818492364120038445774129317762367494),(1933,7674633752568625463432),(1934,10847144917140509089798),(1935,767611684168205080125381959686),(1936,981897979001675909),(1937,92919471177863),(1938,999887088743776403),(1939,564555063376437202751345442836),(1940,5534635764444450693141),(1941,9445818456959444705440),(1942,1135030259721871389),(1943,549700692219197857197966205078),(1944,309517049491862665986910101510),(1945,56494725384528362084999568864028565510),(1946,3800452665383399751688),(1947,1067455377946484898),(1948,111230325750790105972220005),(1949,100617461973140),(1950,3800484190580791099414),(1951,16644235396),(1952,1035913683048079445),(1953,1008906382558797878),(1954,7261949465567914244981442413764678),(1955,56831149712629573061952711707117240375),(1956,139104932913321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2094641850311f9 0x1d2c3e94f4b927a 0x1b863708f4a9e9b 0xf742b78a9d1525) (w 0x1c41264a9d8ab6 0x19842cf8b250542 0xdcc4e38c7b0412 0x2a7445585b11e86)) (q (w 0x29ec45388b108da 0x29ee5128c83096a 0x275e5a589d71691 0x12346e383730d66) (w 0x6c06d4a9d877a 0x29b452c8403087e 0x40c3cf87a71286 0x338c113856f0202))) (q (q (w 0xef4246855b07ba 0x277444f8a9d01b7 0x320c0df82ff0696 0x6dc0df81d314f6) (w 0x27741a582ff0dc2 0x29ee1a582ff1e92 0x1b8453d830f10c1 0x2182187c34b05fe)) (q (w 0x140c41286e186e6 0xd2c1878c8311fa 0x27a4240430f85fe 0xed4521448183b6) (w 0xd24240807700e2 0x128418785b703b6 0x108217fc2ff0696 0x275a187c46d0bae)))) (q (q (q (w 0x16e4700434986e6 0x15fc01c8dde8697 0x74c13443b58b02 0xda4189831905de) (w 0x243e167890e8903 0x275e4a189ed19c9 0x146c23283e31599 0x290e2ee8e5693d3)) (q (w 0x223a53dc1070f9d 0x227454ecc950a02 0xe825a4c2ff1136 0x325444d4b4b9e9a) (w 0x38bc2434c7b85fe 0x11b42818e3499cb 0x377478188991126 0x221444f8a790d66))) (q (q (w 0x223c44d8b4913ba 0x277617f889118f6 0x279a63dc19b027d 0x2d2444d89dd0b6e) (w 0x52c41e42ff85fe 0x18bc220862693bb 0x2d2615b83a08883 0x2c6a6e3c61d0d61)) (q (w 0x289a58dced307be 0x30cc5cc4ddf87a2 0x38d62db866a9867 0x24e272bc1a315a9) (w 0xbbc13449398a42 0xd2607683489e87 0x24122f7c53d0bdd 0x34d45234f4b992a))))) (q (q (q (q (w 0x1dec4c289a69e9f 0xef42468be9044e 0xbf42b749a78ab6 0x26143d08657094a) (w 0x15be0e689d485fb 0xaec20786d1196a 0x1e0a7a8c4f90a16 0x129474a83df01a6)) (q (w 0x250c3b887cd097a 0x7343f187e90fd6 0x142c1de8a031662 0x368a3c1c48d0bae) (w 0x250c3e484bd1d2a 0x34c06c879f0f42 0x1e0c32587db0ad6 0x175c24683bd0a16))) (q (q (w 0x234c501c35b0f07 0x33c6a04da385fe 0xef446884a5101e 0x1fa43b8848d034e) (w 0x1dc607f87eb0f9a 0x33c3e48f39026d 0xef42b587db0f42 0x192c2eb848d034e)) (q (w 0x368c07f8771158e 0x175c17f850f105e 0xf645504771925a 0x15ac7a887a708c6) (w 0x1fa62eb848d077a 0x24c448986bd0ee1 0x3506083876a9543 0x2a826d1c10d1d4d)))) (q (q (q (w 0x3c2c3ac4aa18d76 0x36dc5184ea790c6 0x26440c68333041a 0xe3c297810f0346) (w 0x3ccc0218b0a9323 0xff420184630c46 0x26141ee8ac70946 0x1df43ad877b1292)) (q (w 0x2642518c48d17d2 0x32bc72449918d7a 0x3ce630b8abc9617 0x3d4e0c68db70d61) (w 0x2e360eb8b8d0491 0x3c2a7aac14711a9 0x218c09d87590a92 0x32bc7994549833e))) (q (q (w 0x192c0fe89850f62 0x28c455a877b0efa 0xb8c24683dd17d2 0x2ad41ec8e748eb3) (w 0x24742d5824b03de 0x142c27c84a30eb2 0x34c17188d3091a 0x1ec45854caf85fe)) (q (w 0x1df4325867503fa 0x2fa45188759156a 0x34c171848d07ba 0x24fc1ec87868eb3) (w 0x13e43938943097a 0x28c624683050a16 0x3cfc03b81dd195d 0xd6c4698a3101b2)))))) (q (q (q (q (q (w 0x2c2e07f82ff05c6 0x1aa2a4c0cf0a91 0x34b422386e31b2a 0x3a3c724800314b2) (w 0x1f343ba84a5077e 0x404657c9430eb6 0x1c9c396872f0206 0xc14518850b09f2)) (q (w 0x1af44968b0b0a92 0x143c417853f091a 0xbfc469835b05c6 0x1b443c445498442) (w 0x24fc76983d90a3a 0x3ce228ec48d097a 0xdf42cf85a11cd6 0x1cec192832303de))) (q (q (w 0x14740a4814b0f02 0x16ac25a84f9050a 0x34c06c891d0abe 0x218c5188759019e) (w 0xd6c171850f105e 0x30fa28ec2ff11a6 0x1f447118a59057e 0x1d5453687311286)) (q (w 0x118c1ec83fd0ebe 0x88465a84a3081e 0x1cba3c4c2ff05c6 0xc14393872d195e) (w 0x123428584f90f12 0xbfc171835b0442 0x1cae39587ca995f 0x24c44c885491165)))) (q (q (q (w 0x83459245499542 0x152635d85489323 0x24c2550c10d1685 0x241258ac549162a) (w 0x1404501c8fd1406 0x2c542a480ff0d72 0x1a325a1c23705fe 0x252432b83030aca)) (q (w 0x11c42104565939a 0x38942ad83dd100a 0x195e2d8866711fe 0x359c19b86a11299) (w 0x1dd47994d67841a 0x108402087a708c6 0x156c1ee8e390ad6 0xef432b8d6711fe))) (q (q (w 0x175c11b82ff091a 0x208c3c186b9120a 0xd6c47e89050a1e 0x140435c823705fe) (w 0xf643ab8a928083 0x192c7a8856508c6 0xd6c24687e9077a 0x280c080810305c6)) (q (w 0xbfc45388fd120a 0x1042808565846e 0x2c542a48b430d72 0x195e2d88d668083) (w 0x129425e80491ced 0x1d544c2894313da 0x11b41ee8a930eae 0x1262ad848d077a))))) (q (q (q (q (w 0x2a540878657123e 0x152448482ff0636 0x1e0e58a8041122a 0x1841ec81971441) (w 0x4dc2438e1f1022 0xbfc0678cb51a86 0x10c55a47e991ae 0x24fa501c3df1636)) (q (w 0x121c7218e2f128a 0x34c06c8cb50da2 0xdfc728494589fe 0x1cec3ad83231c5e) (w 0x27543bb87730396 0x13fc2798945094a 0x123417183bd1406 0x3fc17f88d7128b))) (q (q (w 0x389645a89151687 0xbfc06c8e370fd1 0x33923f4c4ff11ae 0x734672c75b0daa) (w 0x1fa425289d50ee6 0x251408081030336 0x22d4281883111ae 0x39461de848d05fe)) (q (w 0x152448487831c4a 0x24ca020c041122a 0x1e0e24683bd12f2 0x25ca712c19b1231) (w 0xebc4b9c43300ee 0x198417a85810afe 0x3ae40eb898317a6 0x43c2db8ccb13fe)))) (q (q (q (w 0x39d618d8b150082 0x15fc609827d049d 0x23fc3e0855f03ba 0x28c43ac810d020e) (w 0xd6c2db866f025a 0xbfc2b180ff05c6 0x10458a86b9120a 0x39d42a488a7113e)) (q (w 0x250c7698cae8eb3 0x18423884050eaa 0x350c09b80bf100a 0x24642468efb0f82) (w 0x304e28788231dca 0x3ca45188101195d 0xd6c171803f00e2 0xf7c6574a3185fe))) (q (q (w 0x28c43e08c13017e 0x1ae44828ee51232 0x1d6428788230ac6 0x10458a8549114e) (w 0x87a3acce75113e 0x93c1258a31853a 0x301c2098a269827 0xca40ee810d020e)) (q (w 0x14043ac43298abe 0x51c24f8cee8eb3 0x66c0c480c90296 0x337434f869b0d42) (w 0x3a3e0f78324980f 0x7bc12581dd1b45 0x3c2e07f83dd156a 0x4b47858329123d))))))) (q (q (q (q (q (q (w 0x16dc24686b90cde 0x2c6a194c2e310ce 0x128c09b87e900c2 0x20c40cd80cf01a6) (w 0x1fa624682ff0a06 0xd5c1ca89e9135d 0x1cc4191830506fe 0x2ad43c081fb0e76)) (q (w 0x7ee1ee82e317d2 0x27a64a1875b1e8d 0x319258dc7270e5a 0x3d1c4d7875f0e76) (w 0x6b2785c48d126a 0x261463284a5077e 0x3c2c3c0877b0e76 0xc1c0808357069e))) (q (q (w 0x13cc3f481fb060a 0xbfc171848d09fe 0x7ee46b846d1636 0x1fa63b689e90ee5) (w 0xbec25a84a1180d 0x10419485031062 0x242473a88b5162a 0x27a63ac82ff0a92)) (q (w 0x27a448f81fb1529 0x39d445a83290ac6 0x1043ac85491212 0x26ba020c2ff162a) (w 0x15aa0fdc50b09f2 0x156c1de89a70d12 0x12345f4877b0f42 0x15262978ebc8653)))) (q (q (q (w 0x16722b5c9070082 0x18343008659157a 0xca448e85af1a22 0x180649884b50ac6) (w 0x304c12782d112f5 0x180448985b503ba 0x14bc79f810d00ee 0x244a300c0ff10c6)) (q (w 0x180449687711616 0x241c498804105fe 0x29d2300c56b1166 0x33c75347598712) (w 0x3adc48983bd19f6 0x1234250891907a2 0x9a448381a71bee 0x69c2978cff0eb2))) (q (q (w 0x32ba4f4c863120e 0x244c28e81010206 0x143c41781a70ee2 0x24b448388d30a5e) (w 0xb8c1ad804113d2 0x15ac459850f105e 0x147630082ff1262 0x15ae75c82571901)) (q (w 0x147649885010a39 0x155a1c5c38b0671 0x148441e460188f6 0x264608f89908ee3) (w 0x27a60208cf70a39 0x147253ac3bd19f5 0x14bc6b14b0b992a 0x301e0a58164962b))))) (q (q (q (q (w 0x15aa640c50111fd 0xbfc19480ff13fe 0x1047818c810636 0x3af24ffc9e90a3a) (w 0x27fc75d4c818a2e 0x2c2c020851d1c6a 0xbf44f684ea93ff 0x3cd43ab87550816)) (q (w 0x3ca43c680610806 0x3fc0818cfb196a 0xca41ee82e30ab6 0x123445388ff077a) (w 0x140417f835b113e 0x158c6e585648653 0xca628e83290a02 0x1404205ce3511f9))) (q (q (w 0x2c2c020851d0652 0x124497432993fe 0x3c0c48a891f13d2 0x242417f831b1c6a) (w 0xca4020851d1616 0x24245a18e508093 0xca402488b51616 0x12471a89148093)) (q (w 0x106194851d0082 0x1262dc85b11235 0x30f2194c44d1895 0x28fc5d644eb832e) (w 0x36640388e048a3b 0x66c5098f3f027e 0x15962718503105e 0x241a3c6c0430809)))) (q (q (q (w 0x12d425086b70aca 0x150c1d045658082 0xc8c4a3874113d3 0xdfc50c49ff85c6) (w 0xb8c4e68f1113fe 0x1ac40c08bb493ff 0xc8c1be837f0702 0x14644ff87350f92)) (q (w 0x19ec46985170a36 0x284e17f82e30082 0x28fe0cb82c70741 0x203a585c6df0735) (w 0x13ae030807909d6 0x123457f81031289 0x1fa478c4b43877a 0x12dc3848a13056e))) (q (q (w 0x3b4c54980030da6 0x1cc44a1875b1e22 0x1ddc3b687730e76 0x884246851b1686) (w 0x34c23682e311a6 0x25125a1c2ff01b2 0x2d0c275813901fe 0x20bc0cd88d3019e)) (q (w 0x2d0e1de82ff0a06 0x12dc50983930645 0x3a42509c2ff05c6 0x284c49f8bb58202) (w 0x1d6c7698e2f1526 0x1dcc0e6873b1286 0x33ec4ea87770eda 0x12341de8b43094a)))))) (q (q (q (q (q (w 0x11b417f82e311a6 0x2ad43ad878c9427 0x1e3676983df0efa 0xe5427f84f30f11) (w 0x1cec3c783230a8e 0x24fc3c687811286 0x34c23682e3091a 0xe542a34b4385fe)) (q (w 0x1cc43c78323060a 0x24fc3c089430e76 0xf142b7439585c6 0x15be65a86d5078b) (w 0xd3c39d8a190645 0x129467d877706ae 0xb241344a1985c6 0x21bc49f4c3d859e))) (q (q (w 0x65c4c48a3e995f 0x65c1d14a3f88e6 0x381615b862e99ef 0x123449f8dfb0ef5) (w 0x381670287229bf7 0x3a9a728c7831239 0x39d60d38517021e 0xbfc246840d1e0d)) (q (w 0x24744b680410d0e 0x234c020848d0676 0x20bc483851710c6 0xb8c3c68cb50f0a) (w 0x154c22f8e751166 0x33c06b882f034e 0x159446982ff091a 0x241a206c9070a2e)))) (q (q (q (w 0x2eca3c2c5650a92 0x1ddc39d832306fa 0xb8c24683bd094a 0x20bc1ac8a748f1b) (w 0x1e143c688b292db 0x159402082ff081a 0x69c789440d8a2e 0x3fc43180d7105e)) (q (w 0x1dcc3ad8d1a8f1b 0x68c1de8907094a 0x241c20684b70f1a 0x159402082ff091a) (w 0x234c4a2440d8a2e 0x15940208bf11166 0x2ad24a2c2ff0a2e 0x121a53ac1fd07ca))) (q (q (w 0x40c080856f11a6 0x146c5f888b3128a 0xbfc2468517081a 0x10362b288d30082) (w 0x32bc36881cb1315 0x24741718a03044e 0x3bd419d88b3051a 0x234c24683bd1df2)) (q (w 0x364069840d10c6 0xbfc06b882f0082 0x2af42d2456f920e 0x241c297856e928b) (w 0x3c4a2b7c40d1bf6 0x280e0d380ff10c6 0x241c020878d05fd 0x313c483478d8ade))))) (q (q (q (q (w 0xb8c501896c989f 0xbfc24687851166 0x1e342b789070082 0x12840878d988adf) (w 0x20ba3c2c53f096a 0x33c3c2478d8336 0xbfc06b878c8f0b 0x32d424347858f0a)) (q (w 0x25b61638ca88f1b 0x2bba3c2c7851bf5 0x1aac3f98619148e 0x3643698a75123a) (w 0x234c24680cf01a6 0x280e171867b10c6 0xc1c25284170acd 0x1c8c3928a03060a))) (q (q (w 0x1cc44c2819b1e22 0x1dec1be837f0702 0x24fc657882f0f02 0x1e1445982e30a06) (w 0x10434382ff091a 0x15bc20685630aca 0xef42758138882f 0x13ae29f84a109c6)) (q (w 0x13aa2b3c37f1d55 0x66c25a80cf01fe 0x13ae17f80d7105e 0x17c4168894f1ca1) (w 0x1044598eb90ad6 0x17ba3c2c56510c6 0x24741a68d11139e 0x12341de878319f6)))) (q (q (q (w 0x1594020892d0cf6 0x284a4a7c2ff05c6 0x14fc25a84a109c6 0x13ac07f8785129e) (w 0x1036206856f082e 0x3a0220bc10f1165 0x3bd477885f50722 0x3ac2a989710d22)) (q (w 0x1432275c0770cf6 0x250c25e84e70886 0x139e4178d230e4e 0x234c2468f3f09d6) (w 0xb8c28b890710c6 0x241c48981a3082e 0x2ecc12b8d64882f 0x145c431867b1d72))) (q (q (w 0x143602085651166 0x68c67f8ef509cd 0x123420b850d05c6 0x159443188d305fe) (w 0x145c4838041081a 0x3b8c33d8dfc882f 0x145c20b80ff0346 0x1034489856510c6)) (q (w 0x22ca20bc9070082 0x13ac41744e7989e 0x348c0d1852f1e7e 0x3fc49f87810e62) (w 0x5aa275c2e310c6 0xa1c771450d869a 0x19ec29789930d22 0x105c27384eb0346)))))))) (q (q (q (q (q (q (q (w 0x244c2b2886305fe 0x105e4838041081a 0x1a5452383910d59 0x263a273c67b10c6) (w 0x17d42f744eb8bee 0x139e33d84e70d22 0x1042b7c503105e 0x105c20689130aca)) (q (w 0x105e5ed87d2881b 0x10322b2c01d0615 0x33923c2c0410d66 0x275428e8773003a) (w 0x404081848d094a 0x10aa28ec46d072a 0x10ae3aa83fd08d2 0x37122aac4e10aa9))) (q (q (w 0x269c3bd86730f42 0x156c1de848d17d2 0xbf43398dc4929f 0x181c0ff42fd8f42) (w 0xbf43d68b7f12d2 0x12341de855b129e 0x25a20ffc0d907ba 0x1d5c3d68a930c46)) (q (w 0xef42ad87db05fa 0x1f6e64a88fc8c47 0x15aa4d3cc95114d 0x3c0c42b89d5821e) (w 0x3c0c4554a03944a 0x217c2b54a039406 0x8844a781ff01fe 0x289442989d48ad7)))) (q (q (q (w 0x32043c1494f9c6a 0x280c512894f0ad6 0x22a40ff86228ad7 0x15ac6ee8e351162) (w 0xf74110848d046e 0x10420682ff1406 0x291c34a41ff8f0a 0x325478188fe8ad7)) (q (w 0x1dec3d68f448c47 0x12342ad83bd05fa 0x3254205478387ba 0x2182205c6230f06) (w 0x38943ce4623948e 0x10dc0b28177028e 0x66c7918691117a 0x209c31183911a8a))) (q (q (w 0x19ec6ee8f0310ae 0x38244f346238ac6 0x253e06786238c46 0x146401f8bb51431) (w 0x37c28e879d0a36 0x209c1e283bd01d6 0x279c78180491c12 0x140c4a7889f0c46)) (q (w 0x7fc18d840b091a 0xbfc020840d0f0a 0x38d44298eea8093 0x13cc0818788878b) (w 0xd3428b8b4309fe 0xf141c888611a8a 0x244418d889f01a6 0x38d428188251bba))))) (q (q (q (q (w 0x7fc20580490f06 0x1e1420682ff0082 0xf144dc8304878b 0x38d4488846d1636) (w 0x227c17187831bba 0x1e140ff840b0636 0x19ec206804905fe 0x51c64540418082)) (q (w 0xef417e40498192 0x141e841ff8ab6 0xf164f6826e85fb 0x29d2205ca4f0975) (w 0x320c43a46238206 0x71c1de89d28f0b 0x23fc66f88fc8f13 0x1c5638a8230929f))) (q (q (w 0x1a644dcc5d50fb9 0xf7c55a4a038946 0x15c55e4a1383ea 0x293e0348b609433) (w 0x242a53ac46f16cd 0xf12549c5ad0b66 0x15b43d4879f0e36 0x2a1a1e2c55b038e)) (q (w 0x115c5d94a8780d2 0xc1222bc67b0d56 0x269258dc2e31636 0x269618c83130aee) (w 0x180c28b8e591d41 0xf7433d86ab1766 0x204e4098c489687 0x27625b0c7cd1429)))) (q (q (q (w 0xef43c48bb58ca6 0xa9c19b4789838e 0x322e1b187f497b7 0xe4451584eb1731) (w 0xa9c30f44eb9766 0x277655f89dc9953 0x102a55fc0a104d1 0x167a205c10303ea)) (q (w 0x24e13480930c32 0x9a2657c5f104d1 0x3a242f88ce58712 0x191268dcc370fe6) (w 0x25626e2c5f104f2 0x23c41e4959859a 0x37ee0b3816b0296 0x34920d9c1b304d1))) (q (q (w 0x37f652383750c2a 0x2fc2704c7a519d9 0x18c46924e518bde 0x39d633e86969cb3) (w 0x17322f8c5f11cb1 0x173632982e705ca 0x1afc34a4e81860a 0x13b424f4ea78cf6)) (q (w 0x4c0dd86651d57 0x1afc31885f11be6 0x158433d86910cf6 0x12d435f866b0b5a) (w 0x31642b54eb78942 0x214c33d8503104a 0x3aee35f848d0f12 0x22b2762c3891d89)))))) (q (q (q (q (q (w 0x3a7c1818aff05c6 0x1d5c39887751c5e 0x15c43ef87a90f4e 0x227c24681c7077a) (w 0x214c7a788249df3 0x38bc74f8e909e0f 0x3be43ef85c50eae 0x34c06c889f077a)) (q (w 0x35c1a68f071d23 0x1e2275dcea71d76 0x1082748c48d1d22 0x2f9c22f85d507ae) (w 0xa7c1518af30c8a 0x15646e2833f04d2 0x16b40da860d0fe6 0x37ac79e46458d7e))) (q (q (w 0x7dc06d85031e4e 0x225444f848d1126 0x3a9c3228891110a 0x3aec41c889114f2) (w 0x191447f40db9d6e 0xef435f884f0f06 0x22562708c508c8b 0x155c55d819111c9)) (q (w 0x19ec348863f0c62 0x1afc322889509c2 0x3a9c1a687df0e86 0x1ff2318c0db077a) (w 0x36c31888fd0d7e 0x18fe641888e8c63 0x19162d684e10cd1 0x335c06d86310c7d)))) (q (q (q (w 0x20d435f8d1a81b7 0x140c40b88351e9e 0x18c635f878310f2 0x68c22f85170aa9) (w 0x1d5c3bd83fd0972 0x191443c83dd03fe 0x12341de863110ea 0x21da2aac8690d7e)) (q (w 0x36e06d855519ae 0x1dd47178e9f15fd 0x15561de848d14da 0xd342468a030f11) (w 0x1e9c52486530606 0x234c2aa872f077a 0x155635a81c7124a 0x218c318ce89148d))) (q (q (w 0x12343c480d7105e 0x273c4ee81668c7f 0x69c36180cf0c7e 0x35c4178555120e) (w 0xff231fc48d0f12 0x250c53684b91b72 0xf7473f879f0f4e 0x1b0c0d3863f123a)) (q (w 0x35c4178555120e 0x155624683bd0f12 0x22042aa856f1225 0x1ad406d89071136) (w 0x15544b889128adf 0x226c440856f0d86 0x169c66340db81b6 0x349430c8a468aab))))) (q (q (q (q (w 0x71c45488530adf 0xdd4182830b05c6 0x18c434a463f869a 0x5ec0b881648c8b) (w 0x22c20bdcabb1be6 0x15be1ba885f0ade 0x155a3c1cd371de9 0x187c55d47fd833e)) (q (w 0x1a445b288bc91cb 0x27765938cec92e3 0x2912501c10f027d 0xe040f88a9f0e66) (w 0x1d0c274893e8e67 0x25bc39389cd1286 0x102c3698ecf0606 0xb8c0e382c3091a))) (q (q (w 0x1c4c54f44e98e66 0x32d408181f513fe 0x13a428d8519090e 0xb0c11b80d301b2) (w 0x1c4c3bd8e5a93ff 0x2a0e33f8a8294f3 0x16a429e8ca91575 0x19ac5f8838f1302)) (q (w 0x277c0d94af3821e 0x1a420d9c6970bee 0x14d475f4aff8bea 0x2d962d489e6964f) (w 0xefc34a834d1d01 0x26143d88e97094a 0x1e043bd877d0e62 0x2d9448d83dd1266)))) (q (q (q (w 0x244449088cf0cf6 0x1a52467c48d0f12 0x18fe3e987310c7e 0x19ec31f8c050c5d) (w 0xb0c2468789104a 0x204a31fc46d0a06 0x337c31f4bf1800a 0x30162de89e68c7f)) (q (w 0x1a54455834d19e1 0x250c499867b15e6 0x12343e987c70e62 0x21743988e969953) (w 0x181427f84f30f02 0x12343c486871266 0x3b8455d4cc7846e 0x331c4138857186e))) (q (q (w 0x18bc31685d50c06 0x140c31f8c051952 0x18fe467846d0586 0xd342b7831b1d21) (w 0x15be5b2891112ea 0x233e5a1837d1ca9 0x24444678af31161 0x1e043bd873b03fe)) (q (w 0x20b42b7891b1266 0x1e322b7c0d7091a 0x1f2474f8e2f177e 0x25d41a687df0eae) (w 0x233e1618237077a 0x151c0c8863115dd 0x33a455d4aef90a6 0x30162ea8603186e))))))) (q (q (q (q (q (q (w 0x1d2c3e6862f0c5a 0x2094577879b0f2a 0x11b406b80cf119e 0x19aa467ccdf0586) (w 0x363a577c8cf0b7a 0x32a61ee89330946 0x3ac2674c46d091a 0x351422b8d1b8a6a)) (q (w 0x2bfc4ba8a470722 0x33a441388570cf6 0x35c2b788cf15de 0xdd44ba456f8c7e) (w 0xe442818b99105a 0x18fe28b885f1a8a 0x341c3e9874b13d1 0x37cc6a2860306fa))) (q (q (w 0x2ad445084a4919f 0xb8c0fb87e90c46 0x233a3f4c3dd091a 0x18fc161846d0a2e) (w 0x20d4322456f8ade 0x18fe28188170cf6 0x1814322c2e5135d 0x1894182828d057e)) (q (w 0x17541a68a470c5e 0x1a4434a87310f9a 0x13fc27987810efa 0x18fc43c893319d2) (w 0x21b441a887b091a 0x11b428188170cf6 0x35141558d648c7f 0x18fc450c5171be6)))) (q (q (q (w 0x15bc41a887f0cf6 0x18fe2708d568adf 0x233e24687891222 0x25c24f4c42f1179) (w 0x20b427081a71aae 0x241433d88cf01ae 0x34dc6b248cf8ade 0x19ec47e8853158a)) (q (w 0x349a4b8c48d0f12 0x6ec0048cef07a2 0x19ec57f856b0b52 0x16a42af8c730c32) (w 0x25c666f89708ad7 0x213c577c63112e9 0x10bc27087fc9a4f 0x19ec6938691117a))) (q (q (w 0x24fc7728d848ffb 0x1f7c389877b0462 0x71c1de8975069a 0x1ff4412882309c2) (w 0x208a693c0d7019e 0x349c6ab856b09c2 0x15bc250897101ae 0x35922b5c8cf0586)) (q (w 0x20546b248cf90a6 0x233c3c480d70ffa 0x186466f867b091a 0x15ac28b8df31a8a) (w 0x2a0c34c456b8ade 0x24123feca470d2a 0x8ba3c1c85f0f06 0xd343fa806503f2))))) (q (q (q (q (w 0x3a5c3fe8695051a 0x1fd63c0871b0e62 0x1fd43fec8a10971 0x213c48088ff07ba) (w 0x1e2433d88fd117e 0x138458a47f5891a 0x1e0c16187f51143 0x348c1df85cc8f07)) (q (w 0x1cc44fa87b11d2e 0xd643c0877b0efa 0x23fc1ee87fd0b9b 0x22fc42789011046) (w 0x23923fac67b091a 0x320c3fa47fd88ae 0x233e19f83768feb 0x229a3c1c7830fe9))) (q (q (w 0x1fd61be8e5515e6 0x18a42318e490855 0x164434881f90baa 0x2aec713860309ca) (w 0x23f457f87f508ae 0x1cec0ff87b10f9a 0x1e043bd877d1286 0x240433d8687091a)) (q (w 0x7fe1ee89050586 0x37cc625861d1dd5 0x23fc0ff89330a2e 0x35c33d848d109e) (w 0x1e0c450823701a6 0x27dc1948df283ff 0x208c194c4e10a5e 0x19ec3c180d703fe)))) (q (q (q (w 0x1e120ffc56f0ad6 0x1a420ffc1ff0ade 0x17542ed442b93d2 0xe2e109838a8ad7) (w 0x17245df825d122d 0x331c317425d8b8e 0x24cc3be87cd142a 0x15be23682c3091a)) (q (w 0x13cc74f8e2f1c41 0x1f2c50e84a309fe 0x9a41798a4a8f07 0x25042ed47f593be) (w 0x7fe35981fe9143 0x1f346838c050bb5 0xb0c3bb87730e96 0x158c58747778d66))) (q (q (w 0x1f342b5896491cb 0x236423684b90efa 0x1f1c4f68ea08ad7 0x180c1c78d07110a) (w 0x15ac28b8df31a8a 0x11b4343889311b2 0x1ddc5b28b0e8ad7 0x2216246856b08da)) (q (w 0x223c359867b0651 0x1fe40d58ad49283 0x23943b9875b149e 0x223c44c8563077a) (w 0x1fe431f88908ff3 0x2264442888f1282 0x36c0ff86b310d2 0x291c30c817a8ff3)))))) (q (q (q (q (q (w 0x1a5445e8819086e 0x1a1c5b2850312ca 0x15ac359867b1072 0x26020bdc48d1132) (w 0xe3c0878abb0b2a 0x20e62b18e568ad7 0x224419486b30c7d 0x33c0bd888f1072)) (q (w 0x21a433d86b30ff2 0x2eb20bdc0db03fe 0x6c74981ff94de 0x18fe3028e868653) (w 0xe3c0878edb156d 0x20e653f86968ff3 0x180c4ee48858cf6 0x23964aa8abb0baa))) (q (q (w 0x65c4a0c9890745 0x25c60e0830292cb 0x379a4eec0eb1555 0x1a5c2fa81b30bde) (w 0x203a0d9c67b10c6 0x3b3c0368381147e 0x4ec09f86d31c22 0xe541df80ff0202)) (q (w 0x2494246851d0816 0x14fc271846d11a6 0x66c17184b50942 0x38424f4c359105e) (w 0x5243ac8167021a 0x379c34b85f704d2 0x22cc0cd89e90a2e 0x36c49688630366)))) (q (q (q (w 0x123444087891226 0xd64417834d0cf6 0x241a4f4c17b1136 0xd344f489f59326) (w 0x79c57a49e982f6 0x2af4170800519f6 0x1a3c26284510672 0x84c3588abb0b4a)) (q (w 0xdd452389df0c32 0x19ec43184b50366 0x20bc3c489130abe 0x123444d88810a06) (w 0x34b478b4a8382f6 0x4fc00180610f7a 0xe541df80ff0202 0x11b4246851d0816))) (q (q (w 0x1d0c50a89f905c6 0x251c4a1875b0f9a 0x1c9c39689cd0336 0x2a0c45982e3060a) (w 0x14fc28184e3105e 0x234c49284b50942 0x24b444082c31136 0x27a42c3817b01b6)) (q (w 0x147635b84e6872b 0x359435684570ee1 0x264c3488e410bea 0x147435b867b10c6) (w 0x1e244898395120e 0x5ec246889b1102 0x22cc0cd87f8872b 0x146c28c87e90a3b))))) (q (q (q (q (w 0x2494236856f0a2e 0x247433d892d11a6 0xd344fa8359105e 0x20bc28b851c8ee3) (w 0x11b4281856f1636 0x19ec49688d3124a 0x139c489451d923a 0x139e35b848d0f12)) (q (w 0x1a440d185f71dc5 0x2fa449980ff0a2e 0x1adc273882f0b9a 0xf743b8851d120e) (w 0x249433d8395123a 0x244c06d886311a6 0x123444d88810f12 0x13bc24f439582f6))) (q (q (w 0x39e418240cb8196 0x158c0cd888489cf 0x13be06b882f019e 0x13a448385170675) (w 0x218c469892513fe 0x35c41780d301b2 0x3cfc014816289d3 0x39d409d81410092)) (q (w 0x1e0c2ed85d50336 0x264c48384e308da 0x128427489130abe 0x22044698925096a) (w 0x20bc06780db125a 0x19ec44d839501ae 0x2352024c17b1166 0x40c509451d80da)))) (q (q (q (w 0x253426283388adf 0x18641098d4b0d62 0x13bc1ba8a4713be 0x20bc43185c31226) (w 0xb72277c67b01ae 0x15c09c82af034a 0x131455e8e4b09c6 0x2aec51984510d6e)) (q (w 0x277c30c82130d62 0x19ec1ba836d148e 0x1284277855f0366 0x20bc0678863096a) (w 0xa40bb41b381ae 0x379c09d81411e7e 0x12d425084e30336 0xa64318a470cf6))) (q (q (w 0x14ac2908aff1079 0x244c01486b70676 0x2204431804909d2 0x35c41780cf125a) (w 0xe540d988b30cf6 0xa60bd80db1136 0x285428b8603156d 0x234c4928ce90f06)) (q (w 0x19ec49682c3189e 0x3c4c6cc4049923a 0x7dc55a80ff0336 0xf7402488b305c6) (w 0x12d42508029123a 0x220443180db091a 0xe5406b882f019e 0x2512014c17b1136))))))))) (q (q (q (q (q (q (q (q (w 0x12605280a1055a 0x2be206dc03517a1 0xbb472241b389a6 0xb760878aa0855b) (w 0x30a19dc6bd1721 0x3ad424040c385d6 0x120635a8dfc86db 0xe12274c63d0be1)) (q (w 0x14a40c143859d6a 0x13be0068ec68307 0x6022e6c5c51485 0x171c31f41818b8a) (w 0x12615280488be3 0x3c7a142c19b0509 0x71c13740018002 0x5760ce815c84df))) (q (q (w 0x3bc231ec52f1db9 0xdcc4da463f8012 0x33d40028c608ee3 0x1a5c33184b10af6) (w 0x3ec18c83130cba 0x1b044ae478386e6 0x1fa643288c88f13 0x243a061c4910185)) (q (w 0x135c0c14865833a 0x22160dd89b08307 0x3c92277c41b09dd 0x1b40ae48c981be) (w 0x18fe0ce863e82bb 0x25d2487ce891455 0x232c42f8e891456 0x140c41248cb8d66)))) (q (q (q (w 0x1234236877704c6 0x213c48788608eef 0x232c64a86e10eee 0x205a370cb650d66) (w 0xd243c287778a06 0xd26359848d077a 0x1b841a48b6510ed 0xe3c66d434982f6)) (q (w 0x1b8617686b316de 0x30aa3c2c34902f6 0x313445343898712 0x232e359867b192a) (w 0x31645158a291855 0x25d41b98f40921f 0x25163598c9511fe 0x1dbe246876f04c5))) (q (q (w 0x140c40a83911455 0x12345a1897506e6 0x13aa40ac9450d66 0x1ec4750495d8a5e) (w 0x2aec3be89b18c06 0x28ac28b83911266 0x3254427897509d6 0xf743b788150fb6)) (q (w 0x1234465894503ee 0xdcc3bb47db8d66 0x1f6c64a887512ea 0x5ec1a487850d66) (w 0x11a40338e2882f7 0x1a6433f8cae8693 0x10234cca470d2a 0x98c3b987a5181a))))) (q (q (q (q (w 0x1023bbc48d077a 0x1ddc0bd4785921a 0x279c2db87848eef 0x1cb20bdc17b0eee) (w 0x2acc13747779c12 0x197419c478593da 0x205667e86988fb7 0x5ec492840d0729)) (q (w 0x232e492840c872b 0x100a4a2cc310b1d 0x34921a4c3fd0692 0x1ad44318c171da2) (w 0xe243f949759836 0xe2635a867b1d12 0x2dfc4f4cdbd1225 0x7dc499877d0f62))) (q (q (w 0x218c2468389123a 0x5ec1ca89751166 0x1dbc76189128713 0x145c688891d03ee) (w 0x1ad433d88630712 0xe5449689751166 0x232c440438982f6 0x3cda1c4c17b0712)) (q (w 0x2dc4188898f1452 0x276c422476f96de 0x313c1ca817b1197 0x1f14305497582f6) (w 0xdfc1c083d90f8b 0x296450a85db04ea 0x1f341d183a11266 0x1e3c3ca874b1286)))) (q (q (q (w 0xb0c24685470f36 0x17bc4cd49db88da 0x256c0a38085015e 0x4e4036807311aa) (w 0x20bc407837301da 0x2be0c88195032e 0x1d2c3e88ea30745 0xe9c1a4875f14da)) (q (w 0x276c25b851b0a32 0x14fc23684e3015e 0x234c49284a1096a 0x40407f82c30cf6) (w 0x18f456a40af8206 0x22cc05789070346 0x5ec43180ff12ea 0xd261c48621072a))) (q (q (w 0x5ec45988cb0729 0x18f60bd88b3189e 0x20bc2ed83731339 0x276c3be81950f9a) (w 0x11b4492848d0976 0x256e1c087249197 0x1f1c4bacc931239 0x17544e3862f1bce)) (q (w 0x3b40cd86970512 0x266e33d886306e6 0x145c236848d108a 0xb0c33d83951196) (w 0x5ec44083490712 0x257472b43498c7a 0x241c31ec6b710c6 0x18841ca817b0692)))))) (q (q (q (q (q (w 0x5ec492840d0712 0xd260a5818882f7 0x38721c4c2ed0edd 0x25dc2a343958562) (w 0x257608783848edf 0x1ccc54f8aa31d9d 0x18542118b9892ef 0x27d63598a230c26)) (q (w 0x28a24edc19513b5 0x34d4615436b86d6 0x1acc0678eb50cf6 0xa0c18c49f986d6) (w 0x3ad45158269131e 0x263e2de8e890507 0x1acc335836b13f2 0x1acc27549f9819e))) (q (q (w 0x209c4ed891a89d7 0x1acc2468b43122e 0x13ac28b8c4d0722 0x16a41b98a2b16e2) (w 0x3ad44fc8ccb134a 0x19ec0bd80cf0cd6 0x16f24edc6b30052 0xdac1418d351d12)) (q (w 0x13ac28b8ce88507 0x332c2d4887f10f2 0x276c41a866b0506 0xa40bd80cf0d66) (w 0x7fe0ff82308507 0x218c4e385ef1dbd 0x14f41c88dc693b7 0x2114759802893f3)))) (q (q (q (w 0x34d451549ff8506 0x218c33d86b516aa 0xab45538b7a9427 0x4e2514c86305da) (w 0x145c4cd4a4380e6 0x123423680af1196 0x284c49682c30cf6 0x5ec0678a291166)) (q (w 0x27fc01482831102 0x243a057c283108a 0xa0e42786b30cf6 0xa0c335836b131d) (w 0x241c359817b019e 0x1b82141c029015e 0x31ca370c6b319be 0x232e2af85a90c2e))) (q (q (w 0xe443be89b10d55 0xf7427585171266 0x19ac4a789a51456 0xa0c2b186e1114e) (w 0x5ec067848d0052 0x1acc43a884f0cf6 0x3254057c0af120e 0xa0e06b882682f7)) (q (w 0x5ec4318ec1015d 0x11ec49c44eb8052 0x68c370c5570aa2 0x1cec3d88bf6921f) (w 0x2ba4c7c7810efa 0x13ac014817b0c7a 0x2be1798c3c8053 0x11b41ee83bd0841))))) (q (q (q (q (w 0x24044908917121a 0x16e402085c50b92 0xa44f385b10b6e 0xef461a87ac82f7) (w 0x171c48b890d173e 0x1b0471a8f030082 0x1c920bdc02902f6 0xa2275c2bf056e)) (q (w 0xa60bd8925081a 0x24a0bdc6610665 0x277c198866105e6 0x43453d4093841a) (w 0x172624b8ad2881b 0x95438480430405 0x10e1a78357052a 0x35f231eca910a8d))) (q (q (w 0xdc25946c181ce 0x19ec45c89548e4b 0x266e1a78c189173 0x3e40b549a58da6) (w 0x27c0c649b180fa 0x17d41e4858293ff 0xa7e14f82689427 0x36ca31fc0750c7d)) (q (w 0xd743914a7b83aa 0x300c5474a8386a2 0x123e25d89bf091e 0x2b2a548c42d07a5) (w 0x9b41d14aa181ce 0x176a551c3570616 0x541d74aab88da 0xf3c1e484230022)))) (q (q (q (w 0xea41d584b895a7 0xeae02d83368753 0x1d9a147c003051d 0x59c0b5807d028e) (w 0x19f424a8a4095ab 0x71c0e081ac8cfb 0x16c432b866a835b 0x99e13382308caf)) (q (w 0x6b2579c49515a5 0x6b618d889f05c6 0x9a257ac481139d 0x1c6c1334af98bf6) (w 0x14f46f942678e96 0x1b2437780dc961f 0x124473446c9846e 0x2c6e0ce8f008ddf))) (q (q (w 0x1b2408284910975 0x960128328820b 0x2502194c507135d 0x1fda4a0c46d0586) (w 0x3c525a1c2c3058e 0x3cc3e04b6f8212 0x1a41174b7b81c6 0x2efe04c80b49723)) (q (w 0x3b925e8c10317b9 0xebc2554bdd86b2 0x2c00a84230766 0x6c43ec847b0022) (w 0x1b0e36184dd0aae 0x373c1854bf78346 0xf4c2554c038fbe 0x8c4394830a87a7))))))) (q (q (q (q (q (q (w 0x4fc09d8061019e 0x301673c82388e53 0x33b2606c2e30471 0x1a4c3d685d50f42) (w 0x30d6071876a8d27 0x1f5a44bc467112d 0x19445a8412b8256 0x3a0c39347d78916)) (q (w 0x31542f78c2696a3 0x12543324c2790c6 0x312e0dd81bd0846 0x9a41d983410cc9) (w 0x108c00a800b0022 0x1fcc69885350ac2 0x313669a867b1a8a 0x312c20d853d13e9))) (q (q (w 0x22e434a8c4d1aca 0x34d462a867b1b7a 0x2c3e3098b0e93eb 0x312e33d83911ac9) (w 0x8e2626c7310471 0xf1617183c51652 0x25121a5c4df0695 0x251655a83250ca2)) (q (w 0x215a55ace8f0b41 0xc2a594c1bd036a 0x14846884c4f9a72 0x324e0fb8b7e98c3) (w 0x243a657c53d19f9 0x2cec5bf490f89ba 0xf744a189ed097e 0xfde1fb845c9677)))) (q (q (q (w 0x86a1e9cb3f07a5 0x3d4460421b8c06 0x1a44024cc789ba 0x130632684c099b7) (w 0x10ac6c4865b07a5 0x108e21183b287a7 0x5844678e410ff9 0x1ed20b0c9931172)) (q (w 0x7bc5a84993989a 0x43c17089810472 0x30c472a4b519726 0x3136301837d1d42) (w 0x12fa674c0570319 0x32bc6724cf58a2e 0x14f468d4caf9a62 0x33ee767830299cb))) (q (q (w 0xe8268dca831c59 0x346c159c3810566 0x34060348d009a37 0x9a2691c3430309) (w 0x175455542cd859a 0x349e37786c89a4b 0x12c2696c27905b1 0x3d479d4d3581ea)) (q (w 0xe7415f85669a6f 0x84474c4d458746 0x17f607d85fc9aaf 0x8e228ace150a29) (w 0x1b409b4d8585ca 0xea43778d549b1f 0x18141f189689aab 0x6047678d849b33))))) (q (q (q (q (w 0x36162ed8a9f1bf2 0x17026d9c4610a8d 0x6fc2c185850abe 0x18bc11883b70baa) (w 0xb16162806916ce 0x1b225b3c0f31869 0xe045a44c358046 0x1d44541cd451506)) (q (w 0x123e1ec848e9693 0x6dc0dc8e1b002d 0x36e60098009001e 0x245a495c1011255) (w 0x399a6e2c5c7173e 0x31aa2e2c5c50b8e 0x2e7c5bf871d052e 0x7c1e34c6b9b8a))) (q (q (w 0x390a6e2c40507fa 0x3a726e3cdc50e9a 0x1ac37180030922 0xf5c25b8ab49b9f) (w 0x101400f8dce956b 0x8dc1ee89c907fa 0x1d447678d44803f 0x373e2838b489393)) (q (w 0x15f240ac6b51029 0x37ae241842f085a 0x155a6fecdff0af9 0x2304663842b02c2) (w 0x345a0b0c67b0d6e 0x2a5a68bc6b71896 0x47c19c4a97892a 0x1b4c4958c66823f)))) (q (q (q (w 0xce61bf85670e42 0x12fa633c92b137d 0x85c08f448f891e 0x30606086c8823f) (w 0xc5a704c53d0d61 0xf3c2c1457b8af6 0x137c4be4e1583ca 0xd640ca8a5a9c37)) (q (w 0x1cc433d83c49c3b 0x247444d8c930f6a 0x388653189131102 0x1ad438d8a9f1259) (w 0x226c64981f70f6a 0x1acc4898881123a 0x31547284e219c42 0xb0c62588e49c53))) (q (q (w 0x71c4318e29125a 0x23964598881123a 0x3612450c8a119d9 0x1d444e68a2d0f9a) (w 0x14643a187450e8e 0x11b44a083a30a36 0x1b46ab4d858586 0x1cc01e4d57821e)) (q (w 0x57c6ab88d50796 0x27e40f4818507e2 0x291c1ba809d0722 0x158433d8ad110c6) (w 0x17bc41c810f01de 0x20bc40780ef0ff2 0x36140c88195032e 0x22842ea85d9126e)))))) (q (q (q (q (q (w 0x19ec35a892d08da 0x71c4928237096a 0x226c4898881123a 0x244c44d88b311ca) (w 0x57e7108e1b120e 0x16fc2de86bf13e9 0xf4c4fb415f82be 0x13740b041e989ba)) (q (w 0x309c0b0c15f17ee 0x1b4a1f8cdc307a7 0x1d2c39d8d1b1a12 0x308c3da806700ca) (w 0xe2445981f71926 0x234c1ee82c3032a 0x22044898863124a 0x241c3f4882f125a))) (q (q (w 0x1ad40b083f11b86 0xff42b485da8713 0x1c6c53687c70452 0x324c3da87b313da) (w 0xfc616183dd03ee 0x24b42368b951166 0x58448389131102 0xe242de8ad90712)) (q (w 0xe246e1891c8713 0x1afc2de8ad88ad3 0xe261c4891d0ad2 0x5841c483d3198d) (w 0xe2435b83890f12 0x1a438a854682c3 0x344462a85ee8713 0x20ba1e9c1610cf6)))) (q (q (q (w 0x15a6431819515de 0x16fe30185170c79 0x312c33d86ab1766 0x11b416188630ad2) (w 0x241c0b083d3125a 0xd344ce43d39102 0x1d2c3e683a30bb6 0x19ec161879b0f2a)) (q (w 0x373c5ca88b28ad3 0x28ac5db87d30e96 0x145c28d85191bce 0x234c0ca85690a8e) (w 0xb0c2368863124a 0x66c2fe45698cf6 0x17f42b4882e8bfb 0x15a64968881120e))) (q (q (w 0x6541ac85071b09 0x12ea2fec92511a6 0x145c4a187a50fae 0x379c393872d063e) (w 0x291c602830312de 0x71c0cd8839069a 0xb8c077867b0586 0x24b448988631166)) (q (w 0x84c4a6838a8e2b 0x43c41c8a470c32 0x1c54077867b0336 0x15a444d85fd105e) (w 0x241c0b0892d0b86 0x586440891310c6 0xe221c5cb471635 0xe260cb82c108de))))) (q (q (q (q (w 0x5861e986b502c1 0x11b41618bd91759 0xf4e3e6875b1566 0x15a60ca81970fe1) (w 0x8e22fecdc302c1 0x6541ac83a3131a 0x58435985fc8e2b 0x17f6773814082c3)) (q (w 0x294c1fe8b351429 0x11b438987570f92 0x1b2e3ef86ca8faf 0x50409d80731a81) (w 0x1fa60d08cad16ce 0x582450c78902c1 0x228448741e983d2 0x58435b81e902c2))) (q (q (w 0x9541a7830282c3 0x8047098709039a 0x2f2419181031e22 0xb8c39d8731148a) (w 0x806229861e83d3 0x114e490846d0b89 0x253419b86a10cd5 0x2de432a89d88b8b)) (q (w 0xcda472c1c7077a 0x2dc4430490f9ba2 0x26366ae8924929b 0x238a4cecde51249) (w 0x14ec49481b30a02 0x22b44c6899d1202 0x27bc5f941b391e6 0x25a62e381c712d2)))) (q (q (q (w 0x1b222e9c1f10ba5 0x1b4454782bb09fa 0x6b418144fd846e 0x2636171873b0e62) (w 0x26762968d210a9d 0x23aa38ac2c30e29 0x259c46e8d5b0a12 0x43c501819b103e)) (q (w 0xcd411e866e93b3 0x1dc038876705ea 0x31424ecc10f13b2 0x13405349f58b72) (w 0x4b40c4899508b2 0x167402e821888b3 0xefc4e94ad18b3e 0x3d343154aef838a))) (q (q (w 0x2d1e4e88262966b 0x2d9e44580291119 0x934122857703d9 0x2dc63d08c008aef) (w 0x1f6a5ecc3bd1801 0xc40484bf39606 0x211a018c16902ce 0x1692602c84b0052)) (q (w 0x311a611c4c70cbe 0x19ec34b4c278ace 0x157c2d4859c988f 0x12346508bd89897) (w 0x2e1c02e8e4c9943 0x25c61b2897080bb 0x412663c6630959 0xecc26341059a4e)))))))) (q (q (q (q (q (q (w 0x117c2a64d218762 0x164c263454d9616 0x1ab4357865b0cd2 0x149c35d854d06fa) (w 0x228a2a6c4d50bae 0xb122c9c8a50052 0x37b452942c588e2 0x71c3da871b0e62)) (q (w 0xb840f7888b16fe 0xdf452583371276 0xd34349493b821e 0x19740f78a5b16fe) (w 0x43c525833705c2 0x1a1c706838f038e 0x1a4c540888a8d27 0x237c11088471276))) (q (q (w 0x1384362866c8d27 0xd844cb83129277 0x239a540c2fb069a 0x356c6e588eb19e6) (w 0x2d0446f8b951116 0x35062d485809a4f 0x23aa1cfc061073d 0xdc1da4d5799e6)) (q (w 0x85c679876711be 0x222c4f385c511d6 0x2e4c17a8661172a 0x195c4388dcb11ce) (w 0xcac2ca86aa9b0b 0x361433389810cba 0x2e4c32b88711a4e 0x222c6ad8d569a4f)))) (q (q (q (w 0x239c5a088df172a 0x355e2d888710b5a 0x19ba693c10f1a4d 0x29ec3b34d579aae) (w 0x2dbc0498113025a 0x355c42385b10cae 0xbd403987668127 0x43c525815d026e)) (q (w 0x6540cb881f1002 0x1f4c3a583a30322 0x37ac30186a11a0e 0x237c2af88cb19ba) (w 0x19ac679835b0586 0x11b46938b951116 0x279c475809310e2 0x239c6ab84e111ba))) (q (q (w 0x15ac4754a7b9b96 0x199c46f887119e6 0x355c0498a7b0b52 0x2e544458dcb11ce) (w 0x12042748c368127 0x1a4c0ca881f13ce 0x24c4708cd7108e 0x237465288711c16)) (q (w 0x23ac51286211906 0x222c1ad8b5089d3 0x15ae04988e1172a 0x237a349c6b91901) (w 0x1a4c274856b1996 0xb446f4876689d3 0x26f41998a5505ea 0x15ae2dc810f108e))))) (q (q (q (q (w 0x3bf47038e330ecd 0x211c17a82f30656 0xa040d080bc8657 0x11bc4008079049e) (w 0x75c46f4a5588be 0x1e3c0308b3b049e 0x23841ee85471442 0xcac52a86930126)) (q (w 0x13a443885b90ad6 0x207c72988008d27 0x3ae252ac195032e 0x24643b34a7b908e) (w 0x6440ca8a55103e 0x246416886929233 0xcac19a820b14f6 0x21c408785b90ad6))) (q (q (w 0xcae49d88dd09d2 0xcae1958de311b5 0x2852274c35b0735 0x684400456b9982) (w 0x1b740308069027e 0x23744ab88db07ba 0x260464a866303de 0x23844ec88711726)) (q (w 0x1a4e19588e70126 0x3a0c475872714ad 0x1aac28b80cf0d66 0x20040d086b1026e) (w 0x15ac03080690c06 0x24661ee82c30dba 0x1d9c4758e251619 0x21c44ea820b0d66)))) (q (q (q (w 0xb8432e82f51232 0x211c0f78b93071e 0x23847058b951116 0x237419588e70126) (w 0x24e4c0869309c2 0x24a195c3dd15bd 0x2eec25f4093821e 0x98a349c9430fde)) (q (w 0x301248cc8e50ca2 0x39f249dc7891bb2 0x9940db81bb04b2 0x1d8c4c98b7284cb) (w 0x304c03c82da9327 0x6dc0078259048e 0x33da16dc25f0372 0x15343e9884f0e96))) (q (q (w 0xd6c00782c71b2a 0x6444fd813e93ab 0x189c3e9874b0746 0x5c6dc80790562) (w 0x136425a85d713aa 0xd6c009800f0012 0x5c6d78852802f 0x6c59c401789b2)) (q (w 0xf841178971060a 0x15ac39d871b0e62 0x1e7450a81f70fa6 0x214c64a8b41109e) (w 0x5c3b08cf30586 0x1e6417188591082 0x4c007800915c6 0x13646ad886706b6)))))) (q (q (q (q (q (w 0x2ca44c98760802f 0x5c3b589f51996 0x24571879905c6 0x219c1ad8013001e) (w 0x370200bc4d91ab6 0x8e4423801b9a72 0x1d8c6e1855b038e 0x332c35c8b290ec2)) (q (w 0x3c004801313ea 0xe8c4fd839e8ed7 0x27345598743045e 0x27ec09e439f8e5a) (w 0x2ba24c9c00900c2 0x2acc3a383a313f6 0xc140678993045e 0x2d043ce81f7073e))) (q (q (w 0x4c67982c310a6 0xd6c171800f0012 0x344c5ec8846873f 0x11b431787c90f42) (w 0xd6c007854d109e 0xb1c6dc454d8bae 0x16dc429479d8562 0x1e742c3854d05b6)) (q (w 0x217c25a839f106a 0xb8c433835b0ed6 0x9943e78ae30f32 0x2400984d91ab6) (w 0x16c42cf454d801e 0xe7c41a854d10ae 0x5c301876b10be 0x219c3e782e306b6)))) (q (q (q (w 0x2b8c6ad82650f32 0x136425a81bd0372 0x5e009800f0012 0x33cc42985a916bd) (w 0x6f40db82590d0e 0x30c4649425990be 0xa4419439f9caa 0x3c0dd831504ca)) (q (w 0x99600b884b036e 0x24ec3b3834b02bd 0x3c00480130052 0x31ac5fe893282bf) (w 0x142c27c877b0f5a 0x123402087610fbe 0xd6c6e18847077a 0x2164420815f10ce))) (q (q (w 0x4c004800f0f9e 0x156c2c385630c42 0x99400b884b0d72 0x167c3078abc82bf) (w 0x57c42b85ad0b42 0x218c00b81bd0372 0x2b641e8415f801e 0x15fc21980090697)) (q (w 0x6f40db85b30b02 0x57e431815f10a6 0x37cc0dbc5171631 0x164430184e910ce) (w 0x1ec43bf874107ba 0x395439b8739128e 0x9943e780171096 0x4c16181f710c6))))) (q (w 0x57c42f800f0012 0x1dae35987fc8a9b 0x714390892b1289 0x1c44393822912e2) (w 0x7dc17188591082 0x20ce1ee837f0702 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,16711868579),(13,1391667816772050980),(15,7261949488229886841417075192561680),(18,4169401036213244305413),(20,16979255381),(21,103366240837765),(24,61662153550824910076723344),(32,92915846799445),(33,262474118261465293877613486089),(36,1040455773099253903),(46,132506655170695),(73,136903426236500),(87,6752314572629116993681),(91,9187550532977523704007),(96,3099179117818564100100),(97,15827698258648691277843),(99,117110606307506),(100,100067639189659),(101,117661972979867),(109,108313439338637),(116,118761551470739),(130,846779399838072838405339791364),(140,117110270566547),(143,1040435979809603719),(149,8523373147638839214241),(174,1157539463980785799),(175,1974435),(176,1139536064345866327),(187,1004389038701052044),(189,124807321936022),(192,279807395833728110513388732462),(193,127008694263970),(214,421967749017621098016838501415330152333316),(215,7674633757517434462344),(216,1153045214162182304),(217,7181353014),(218,136905372786914),(219,13209409110451059089446),(231,10773348923201055662084),(232,10773348927599370608644),(239,99517413433477),(241,8707908163811694452869),(243,810742502202318980),(244,589386673847065438610858651662851745628200),(245,1026915284316102788),(246,1026919682631049348),(253,309517049491862665987245850668),(255,34155733378734739530481672),(256,1080995317645107374),(257,10847144912193109417990),(268,819750800968704134),(269,13209409119247152169047),(270,1035923583082487942),(271,1035927981531652230),(273,792375319181330021054232731685),(275,3800484190580992409622),(283,67),(284,11363649245956354228265),(285,126457663250575),(289,122060287959238),(298,1769972931565568044),(300,75264487748587179219525673),(302,1035890043883544624),(305,1531279404348096532),(306,16711590051),(307,130868175544350745624223752),(308,102266259734690),(311,108209781791927237838544937),(312,1657386792661942317),(315,1026919682966593668),(321,8486204891529061244949),(322,8191084038188673712276),(324,1067448230181314708),(327,49183504813245866964854251157456994308),(332,1216014784571498502),(335,860289795288826018),(340,999917878961823879),(342,125906363785349),(345,1441182120482775072),(346,14610330271413866733609),(349,14610384314611207356482),(354,61151141169391593414703981282243977233),(358,8892168410377017901201),(363,972894628239089814),(365,8855482116950187122851),(366,10134519862),(367,131956429430928),(380,837769598330101906),(382,116561924366471),(383,761166616981053492),(384,11363464595622852853780),(391,37783101282035265012547652),(404,2150175605558407359385858518384669),(405,34155954870293305093259286),(407,105014636109975),(412,3456759802611396243639982158753626492445540356),(413,132506252402833),(420,8191340761509778399382),(421,1121523864255897732),(426,1387177408666705956),(433,11363433064927097757716),(435,136904164704447),(436,851279847053607069),(437,1139536062601142440),(438,815247201408360596),(444,1135011022027194523),(450,100617461874836),(451,534854477731978015660608815121),(452,436900843653201937),(453,626470506182254210363333705873),(458,761198506106298407),(460,18740564029510922006691848),(463,31133566489226846711226409),(466,16980582613),(467,32039855016569794759639046),(468,188022797295683),(469,896320791733649543),(470,224307217989731),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,8560320698774942154901),(481,1878057676241018957),(482,6247616059698610531864942471454761),(483,11953940565911115702276),(488,116561924366468),(489,15680241424942858838024),(490,1013396237888684168),(499,12027736550504854511622),(504,34155954888303854842470441),(505,9445818456959444779153),(506,126457663250566),(507,589328980125787105439928926342),(508,16175079569),(517,28412966863738020437499911),(518,98966181019700),(519,15053020595190753755202),(521,923326993851793540),(523,202863922249760),(524,932334193106534532),(526,1396149973305188390),(527,986377388634980484),(528,3984951637365066612804),(529,65894242622850078675615876),(533,9445872513900076630225),(543,180326282944580),(544,1657386792527716400),(553,202326246514785),(555,140754468593854),(556,537323407446474334105320423561),(565,123314603042287727034376258),(576,9335137972723360481437),(579,15053020599039514230850),(580,13134545706772720951337),(583,59157582676319694354885823030234365956),(588,120411020517574),(590,1126021967331434643),(591,981902380739747986),(595,972894629782618269),(608,12618126940854385426454),(610,14966907031),(627,2287666510258040602644),(628,1441220604396478512),(629,1842034377115516977),(631,999912927468421255),(637,11807069266133645754416),(638,309517049233599217014361079812),(646,720662261975318589),(649,1531279404482338836),(650,307041169597786374370585231388),(654,1116972981668618372),(655,33551602631941034418470978),(676,17181712567),(678,734143368271421481),(682,1085497268072390820),(686,138554573168781),(688,15436906723),(690,11363464594521126412293),(691,1819512527802261548),(692,85771571437601),(693,34156213151733582917926950),(695,3210102794234831904775),(698,633901773896658357116762423493),(699,586837986777181534616590286980),(700,1049447026616762533),(701,71637304308265030409142420),(709,1612349146651181143),(713,1139528367697477686),(716,1008892086827352149),(717,4612194980714644938793),(735,72241545478791057224630304),(738,75264192600692998607782038),(740,7859114702455671259283),(741,208915598762037),(742,309519165997544756919495245870),(743,262463237744567271133242507268),(744,13134536697925339521029),(745,2150098843603716459575852614696964),(749,1657386792527724585),(754,13429788193594314162220),(755,13429788191944442740780),(757,77380144857964065217847501),(759,16644825292),(760,279808000370424893023302664236),(761,633898146676441616215547707565),(766,972858892499517456),(767,1135039063399170220),(768,9445818456959042035872),(772,1648379043718479918),(773,1648378493358686254),(783,1080995317645164718),(785,3800421137435417001991),(792,9445872503451293073565),(798,34156213124710336557350944),(799,76470793797270373686976645),(801,8191327264456335212694),(802,2150158270771006118239079124811820),(811,1121523313090568342),(828,32039855025580842439712786),(830,1139532766214004893),(841,124831036734132739109339158),(844,9445872508947844579485),(864,118761551274131),(865,1139543211977121952),(868,3099179116718851145732),(869,30527885972708529082277920),(870,1751958533056086060),(871,1121523314164293729),(872,1787965337157812228),(873,1823994134176776196),(874,1842008532686258180),(875,107606942218116409841975316),(876,1121518367436087446),(877,3800452665381587591190),(878,4169401048307872350216),(879,1445717610041311280),(880,9445849990953130721440),(882,3318031),(883,3481873),(884,3514641),(885,3547409),(886,14352044320389790793794),(887,1540282755446136851),(888,3252501),(889,3318037),(890,3350805),(891,2287643989510319243286),(892,3318043),(893,3416349),(896,3318049),(897,3252517),(899,3350821),(901,3252519),(903,3350823),(906,34155881083294467783729181),(907,1612349146651058246),(908,7674566190327676371077),(909,3547433),(910,14499618272979467206722),(911,132506655137975),(912,1783483730447679532),(913,1819512527466643500),(914,972894630655074437),(916,534838459538362331154197323812),(917,3023157),(920,3547445),(921,4169419054460850004009),(925,3547447),(927,2535605765745535260714062871642156),(933,3547457),(934,3252549),(936,14942340130748496445506),(940,999901932352151702),(941,3481929),(942,1481740908830965798),(944,756685010740740136),(945,1026900988382969956),(946,100616052572296),(947,954843394345042004),(948,1134987379439861884),(949,9335174029561080299694),(951,29319919505398867809271830),(952,139100368904339),(954,3514709),(955,1391671665398423588),(956,936835043887792261),(959,3514711),(961,139102516584605),(962,128463605808585524549951529),(963,32040076422541273222185026),(964,139104932864213),(965,963850593599782998),(966,262472607915924082625100292102),(971,3514721),(972,819735405523927094),(974,92919672217649),(976,3416421),(977,8560329705973257527465),(978,3481957),(981,31133566489239492101455880),(983,34156213174254881468710950),(984,3481959),(987,307042983687519092713074475052),(992,1008886589873487968),(994,33551602663459632861003820),(998,3481969),(999,810728206269186100),(1002,1860053722890649650),(1003,69124541577017122564941085918351458345),(1004,9445872508950864920789),(1005,1130507972356915350),(1006,13134568224770857803817),(1007,15385039458423552778281),(1008,138548934582325),(1010,1441214007326769193),(1011,51177427936563469212387987540404125700),(1012,1080982672120094832),(1015,15237506057473788264470),(1017,139104396042430),(1018,100616992293026),(1020,9224453027224081588384),(1022,9445872508401847091374),(1023,8412530547011919970441),(1029,8276094665860639745236720700375072),(1033,591805464999363113123472277638),(1034,1139543211775377565),(1045,1711436585125765173),(1049,68458548125204705548042538274540355625),(1051,132506252411087),(1052,626473226597592412882832957588),(1053,1121514519011123350),(1054,136354073264332),(1055,887309742778802308),(1057,136351724003460),(1058,136349911621717),(1060,138000857268372),(1062,1035946675980648595),(1064,76473413554725100480798930),(1066,7969952806079831261316),(1069,3984951637365066670150),(1070,307042076661112988414421516332),(1072,16980582588),(1074,779215654804922503),(1079,1544768760739938326),(1086,1333156202632519688),(1090,8892330547111032938668),(1091,262474118076966323544475885574),(1092,76171218997788997823201428),(1098,136905372795105),(1099,1477236209624916038),(1103,1491011),(1104,9335174022962869502039),(1111,14905478176593219559468),(1116,17181941933),(1118,9445872513900076630220),(1120,77380587588826833606058132),(1121,1441220604396478496),(1122,1080968925809049744),(1123,981901280825409620),(1124,122056529387667),(1125,136904701681871),(1126,824256599887724694),(1127,860291444757594268),(1128,1657393389933207569),(1130,136349240836228),(1132,1035926876180766772),(1138,3726683702385613021204),(1146,972894627433619589),(1153,972863841108107399),(1159,8486430124843791212694),(1164,12544240880417660805140),(1169,8412562073858579079316),(1171,15237474527328594223145),(1173,14647106643980540108804),(1177,1540287703718486098),(1178,12618036870511105556559),(1179,139105000063037),(1180,136354543165644),(1182,139100368961693),(1183,1540282755446382614),(1184,4169401061503286976544),(1185,3383639),(1186,31133049903827740552118294),(1187,3383607),(1188,3416445),(1189,131401304367238),(1190,9445872513346495226018),(1191,9445854485198653915232),(1192,138003206545556),(1193,9445872506201884500116),(1194,17181941996),(1195,14497276114),(1196,8892267488468502978696),(1197,15089914068493423534124),(1198,12282405012),(1199,3121521),(1200,981885336094474395),(1201,16980582636),(1202,3579091732649117876241),(1203,123709554868360),(1204,3948067158065498464297),(1205,118761551708341),(1206,1657386792527863825),(1207,34155880916661281571020838),(1208,11363757328498919055401),(1209,76171182140357686848725125),(1210,15238127624041353854998),(1211,402913099930017104501879787373371544715268),(1212,1544781406935744532),(1213,9445818460257979302050),(1214,139104932921560),(1215,1616848896913981462),(1216,12282282134),(1217,12282380438),(1218,3416405),(1219,2892097),(1220,1445708813008764960),(1221,14610298722576773791788),(1222,589386673542727774707744133008072867201028),(1223,12654930343813439741990),(1224,75264155684703895750516887),(1226,855770251199168654),(1227,81919253839900),(1228,86321730322568),(1229,14905446626656480796713),(1230,8302007724501015724182),(1231,3023207),(1232,819737051435286580),(1233,136349441753140),(1234,2150098844510337059828526384988164),(1235,136901412257846),(1236,1607847196626649136),(1237,1080945831702069300),(1238,1855536379099480096),(1239,262470492037476332793191841836),(1240,7859159740101682143365),(1241,824256599686299783),(1242,103366241001619),(1243,117110606307475),(1244,13135149189122788597801),(1245,118761685950612),(1246,104465886945415),(1247,119998505593084561080893444),(1248,1153060609606459549),(1249,9445872479810987868322),(1250,972863841242349704),(1251,815247201609728157),(1252,435580207154399965940830382027568541188128),(1253,136349911851093),(1254,3416373),(1255,1153060609002676412),(1256,2793781),(1257,25692699239112873404039188),(1259,4605248180335926218953484603356482119204487172),(1261,77380403112365700767121565),(1262,846764701413154949),(1263,105015642783906),(1264,2213848007116409045024),(1265,117111143162004),(1266,1391659019605147668),(1267,16980582632),(1268,139104865886308),(1269,1013428677844189334),(1270,3383655),(1271,2941285),(1272,116010759012502),(1273,1139532766213980314),(1274,136905372663977),(1275,140752589619408),(1276,16778911919),(1277,10134519894),(1278,116558367064148),(1279,8191286718314249896081),(1280,4611965271844411719712),(1281,118759538032776),(1282,34155880916661280966967316),(1283,1445688469291941908),(1284,118757188182025),(1285,32644723813277031559643172),(1286,1121523316177813670),(1287,9298019300196190748820),(1288,8892145892378209919121),(1289,9335083949870810767524),(1290,1657386792662081584),(1291,2213848007116409012244),(1292,117661570228367),(1293,31133455808773400576704534),(1294,3449161),(1295,3579091732649654616072),(1296,3579091732649788833800),(1297,140754468847838),(1298,139104932995241),(1299,76171182117838041390874820),(1300,1117018613951668372),(1301,1139514621721690274),(1302,3449129),(1303,6936754982421794029713),(1304,1035927981732978822),(1305,69823804902881143901438114),(1306,623994323909329235074650570885),(1307,1387141674270367780),(1308,11990861078954968186946),(1309,1603349094557589540),(1310,100617461989524),(1311,508960090515554321),(1312,1126021967331868829),(1313,7969714098256210960517),(1314,1396149973036736550),(1315,1139514621251829917),(1316,13134536697924198768681),(1317,12752183474),(1318,1126024165750956215),(1319,1477242804748230673),(1320,8302007728900404797638),(1321,10920927384338698674214),(1323,1387177408264028180),(1324,1540282755446382662),(1325,2287666510258040504352),(1326,2287666510258040471572),(1327,9445818464106941382829),(1328,140754267414711),(1329,140754200363221),(1330,138000387637410),(1331,1333127614860410888),(1332,1711436586065731629),(1333,14020088513050473570349),(1334,3514697),(1335,2695465),(1336,2951794330158475034632),(1337,120411020517526),(1338,1477234008655208465),(1339,103366375415941),(1340,15348082927576656674823),(1342,959366238378991749),(1343,72544293960492768682025108),(1344,815249397478228029),(1345,122113314206249756458745885),(1346,15237573608719084118071),(1347,12101573072442370629649),(1348,972894627567829125),(1349,93700975464149376611794982),(1350,114861087508179586625601596),(1351,14610298737421724516418),(1352,125358352932996),(1353,1121528814003601508),(1354,141303955292272),(1355,14698586269),(1356,8560320698774472466596),(1357,972895730301067411),(1358,1121495271651057716),(1359,10920981453922841731110),(1360,959370085461631123),(1361,11807303344999421444116),(1362,508966136084504593),(1363,99517749108884),(1364,67404108418090684514402440),(1365,1657386792527863849),(1366,9445872498502953894036),(1367,1531332180906229780),(1368,1134992876326625365),(1369,3481897),(1370,6288121451134050686827150770102322),(1371,137454927200439),(1372,15973703870),(1373,140754468847806),(1374,117661570228358),(1375,837764099563708551),(1376,569517707998579937306322583700),(1377,8560320698775009263749),(1378,140754267414718),(1379,1711436586065690677),(1380,10920927384338228887560),(1381,846764701413179539),(1382,29319919505397767626555414),(1383,1031443076219043973),(1384,71939646596776408078729384),(1385,1031444175731146949),(1386,524943402074188374230585884756),(1387,15973728443),(1388,16712007893),(1389,118757793120404),(1390,594278926303732229409510375560),(1392,8560320698774472663204),(1394,16712007895),(1395,16712007905),(1397,7674732831760427630725),(1398,2582850441485029261320),(1399,25692699171557229121929221),(1400,118761551200325),(1401,1031441426817859781),(1402,77380587593317786634698909),(1403,986391683225854100),(1404,9335119967121145446562),(1405,87970997764105),(1406,87970862522377),(1407,1153060609606852813),(1408,7047444454062500708488),(1409,113260906021007),(1410,8302007728900203405472),(1411,69823657410009289765077124),(1412,1441184868859117585),(1413,4169450593402741030960),(1414,954848891298914388),(1415,139104932995279),(1416,109413689344135),(1417,103366240018453),(1418,140752589619357),(1419,6936754985170774499476),(1421,9334836216703174738065),(1422,824258248953725061),(1423,7563885732483294199953),(1424,1441205211233591313),(1425,972877037261029509),(1426,75264155684703894810968198),(1427,1004415980292866088),(1429,72845344589573134576918664),(1430,77380144799411771631329440),(1431,9150657041529354633318),(1432,14020088513050473963580),(1433,1071983720074371111),(1434,11843318662559812943920),(1435,576949881743031782161245421718),(1436,421967749342159458715783104809592705564676),(1438,118757994446981),(1439,118761551708293),(1440,136904701681880),(1441,92368641335345),(1442,1026903737162039396),(1443,1391667815899611156),(1444,53171412006152339592386521243599503389),(1445,202864056467488),(1446,1040435979809603759),(1447,119989023840511190087385094),(1449,76470978332271153312407700),(1450,9445872513900143747260),(1451,1044962122310688903),(1452,972894631594852533),(1453,140753462124734),(1454,77380034145969475148890263),(1456,1914091971422199856),(1457,124806717800596),(1458,139104932913381),(1459,1139528367697461300),(1460,1040432131183132807),(1461,1135011021691650204),(1462,1031423832416747653),(1464,1878060425154437188),(1466,1013428677844287638),(1467,999899734335553686),(1468,30528992813381748808515604),(1469,1008923424519667808),(1470,6936718953624775065733),(1471,1612345298226176038),(1472,1080961229026295973),(1473,9298239956233342033961),(1474,6494006103054195196039),(1475,132506655170758),(1476,1040455772025438319),(1477,7969952822021810364549),(1478,70126147164342885991891080),(1479,118759538032788),(1480,1333091880732508177),(1481,1499314),(1482,1499317),(1483,1130533264211607716),(1484,1153043562075881634),(1485,1135032458745126981),(1486,125355601207437),(1487,1612349146651205719),(1488,7859263343234412232836),(1489,1026940575633997924),(1490,5192923331761425261497769799622866),(1491,10846928735012546469897),(1492,37783101282034712773468192),(1493,68915708509049480019157140),(1494,1477242806694608904),(1495,140754200223957),(1496,2150190453584585897409895756611588),(1497,140754468716734),(1498,30528513261094473547677716),(1499,111230510583050449625677872),(1500,886464203846024866999950450725),(1502,1441214007192395808),(1503,7674566190327542120583),(1504,138550612820022),(1505,139102919516317),(1506,118209647976595),(1507,138546787041332),(1508,1396163717401862163),(1509,136354408882380),(1510,626473224678613055879686520864),(1511,8191210140627239051399),(1512,11437373169107428777991),(1513,1044935730206638215),(1514,13208332681418425950249),(1515,972894631594729605),(1516,1603340847884836949),(1517,1076464776828543126),(1518,88517128986677),(1519,1121523315976298665),(1520,138003005079700),(1521,117112082825237),(1522,13134644792563942072388),(1523,1085495069048881318),(1524,1540287703248683030),(1525,68916630976868551216070813),(1526,136353871487108),(1527,139104396099806),(1528,591805464999363113123472277637),(1529,75867696095160893629923471),(1530,1139542110049312935),(1531,139104395993301),(1532,11437229051170506792998),(1533,136903627808916),(1535,9445818460808339390640),(1536,1603340847884836932),(1537,8458527441076799388097268620271652),(1539,986376289861664908),(1540,31133566489222998084861974),(1541,76171551124778208997392574),(1542,11363649245956488470569),(1543,1153058409375604949),(1544,1153060609002537133),(1546,8892262985418631422092),(1547,16980517052),(1548,1819512527466668073),(1549,139104395632813),(1550,981902380337037398),(1551,16624501118823952294346760),(1552,130857119236286),(1553,71939609662750368669941926),(1554,13134536697922923634724),(1555,1000287590490664064107285938198),(1556,77380144857964063808045201),(1557,633901773896662832675353378978),(1558,1121528813870366817),(1559,9445804950009457393862),(1561,1153054010657570978),(1562,3099219652963989602310),(1563,139104932954300),(1564,13577366650332836921392),(1565,1126021966526472382),(1566,837766848812695697),(1567,1657386791655301168),(1568,138000857333908),(1569,1135007168165748790),(1570,140753461821563),(1571,16980476092),(1572,70126220951332925597876358),(1573,1121527164602982598),(1574,72240364842119498454966313),(1575,1607818055877165076),(1576,136905372795096),(1577,7564011834922329342097),(1578,140754468872397),(1579,140754267521199),(1580,140754267545775),(1581,7859128224801036189853),(1582,6493974569610130817159),(1583,1603350193599430733),(1584,9445858998152788189403),(1585,71335183677961894102401192),(1586,1396172513025081391),(1587,119998505593084561081163780),(1588,1612345298024800335),(1589,59487618042913527563070806783777407042),(1590,7674638256168252850309),(1591,72544367756494956485935258),(1592,972863841108033671),(1593,1121527164670107874),(1594,131407076188294),(1595,17181909207),(1596,1585320401456857105),(1597,118757793120392),(1598,67102983767830900373586054),(1599,123155772317781),(1602,15385147574504980783164),(1603,16711950552),(1604,92369111253032),(1605,51177427936563469212387985891740778502),(1606,1540353673946349638),(1607,1153060609606951141),(1608,1914091971422060592),(1609,13208332683068834242601),(1610,2040033),(1611,31133418946813199999303688),(1612,972878136772558983),(1613,1040457421293019305),(1614,999917878962176183),(1615,972877036052947077),(1616,3984960646214528458837),(1617,136905372786904),(1619,972895730301067430),(1620,31133308234822460973383701),(1621,67103426624814250410000526),(1622,14496702599),(1623,1153054009650938018),(1624,972859992817410181),(1625,118757994430599),(1626,15089819494550180372486),(1627,118761685516436),(1628,8412674663849934520452),(1629,8412530547011919970436),(1630,62870636653085369849487496),(1631,1139548160047677613),(1633,140754200436967),(1634,9187550532977523703905),(1635,118761551454356),(1636,140754200436965),(1637,16712081637),(1638,720662262109577349),(1639,1121526065091354820),(1640,450660955346235410771977764998),(1641,972895731307823254),(1642,9187519006128649724039),(1643,139104932995301),(1644,1540287703718486038),(1645,1008885487810977801),(1646,1121527164602982497),(1647,140754200355045),(1648,307042983687519092713074475045),(1649,3800484189481279455252),(1650,126458804142182),(1651,1860034480363323414),(1652,8191250689517230932103),(1653,57128128270896396512624776),(1654,1603340847884836900),(1655,1126026915805282482),(1656,1387141674270367764),(1657,563012082606710825),(1658,1540353673946251286),(1660,140752589668568),(1661,122112871452837652644347940),(1662,140753663410351),(1663,1153043562142892182),(1664,162730472669201),(1665,123709354033333),(1666,549711270947254737214635131022),(1667,1657386792661942313),(1668,1396163716931960851),(1669,1135000024628928636),(1670,8301967182757513920662),(1671,1031427680908943508),(1672,1153058959735447774),(1673,1761493),(1674,72844237712862870622011528),(1675,139103322136738),(1676,16980476129),(1677,122113314174696520581120029),(1678,1153052361591742654),(1679,1153054010859184318),(1680,67103352950414751847989380),(1681,7010614031154278482062),(1682,1657454962584330281),(1684,1040455772629680294),(1685,1648378493358686247),(1686,1080967826297438376),(1687,140753462108350),(1688,140753663287486),(1689,118757793104008),(1690,117112082825397),(1691,117110270763170),(1692,2924853),(1693,972895731106570390),(1694,972895729160028307),(1695,36875853429412795251048468),(1696,9187519006130528878756),(1697,92918800089233),(1698,122113314206249756794478624),(1699,972894628239016069),(1700,569517103203430547493825347719),(1701,1044962120431952038),(1702,2287666511357552099350),(1703,37781219506949421613187094),(1704,1612420065151172678),(1705,999917878961578119),(1706,123625283051928447866822660),(1708,999919528296767623),(1709,16980582616),(1710,16980582615),(1711,1121518367436087431),(1712,9335137996365948010660),(1713,1153045214564909213),(1714,9445872513896787853474),(1715,9482671416006134800534),(1716,117110136520868),(1717,1130540411641463015),(1718,99517749108869),(1719,1121513419298078901),(1720,1153058409979617496),(1721,118761551708317),(1722,14430150813),(1723,986407079945396372),(1724,1130525566757953671),(1725,15385134050509878386741),(1726,118761551200403),(1727,972865490509692949),(1728,1157556511042060466),(1729,1040457421158785193),(1731,140751515803838),(1732,9445872495206566863053),(1733,2287634983410173452308),(1734,1013431976446263453),(1735,720658413684662407),(1736,1441205211233746973),(1737,972895727750643848),(1738,202317723713553),(1739,1135039063399170237),(1740,13208377720165559361615),(1741,118760477474949),(1742,136904701575337),(1743,136904701567145),(1744,16712081624),(1745,138548599619708),(1746,136903627808925),(1747,16712081640),(1748,1013431976379072695),(1749,1396198901304148006),(1750,14430150837),(1751,136904567357609),(1752,100616455241875),(1753,1585320401457242144),(1754,12282380454),(1755,131957436235919),(1757,87970997665813),(1758,16980517093),(1759,139103120580719),(1760,1603336999258464292),(1761,17181909205),(1762,99143871148965503710101574),(1763,446468079699696563647250194224706793029698),(1764,126035018141776923609833493),(1765,16712081639),(1766,972895731106496695),(1767,53171412006154455655301711812939218973),(1768,126457663250599),(1769,131951059804241),(1770,1540353673946349590),(1771,131957302001805),(1772,139104932864215),(1773,116010624778388),(1774,16712081577),(1775,623994323909329235074583462020),(1776,8781650096413811916950),(1777,16712081623),(1778,16711950551),(1779,137454457438383),(1781,72544109497576526230200526),(1783,940942028867029695485570416676),(1784,123155436830816),(1785,139104932970718),(1786,215421516141055859897210675204),(1787,9445818456959444689056),(1788,1657386790648406055),(1789,74961001721437225607209108),(1790,8707908163812835491988),(1791,124808865546388),(1792,1139547611097530584),(1793,14564368470),(1794,1000366777087442415700165476396),(1795,1044935730676441223),(1796,137454927077566),(1797,136903760986196),(1799,1121528263174127700),(1800,136349979156614),(1802,8707894651364685815941),(1803,1612345298024448007),(1804,8781695141205171814550),(1805,139104932921557),(1806,3578947602616963858461),(1807,1134986279256858705),(1809,51177306242105847302383458256748167174),(1810,92919269867653),(1811,1008926177124515936),(1812,1153060609472733367),(1813,14905446627756126642217),(1814,122113314174699270299787296),(1815,1477234009930588228),(1816,11363649242107862130708),(1819,2150175607069896720337864199553028),(1820,3984951637364395507720),(1821,116010960257179),(1822,8191327264454791561351),(1823,549710667369995814319500083332),(1824,103915929854108),(1825,119687567288493311217205314),(1827,9224444015624163000482),(1829,117661570228361),(1830,132506655170726),(1831,10920927384338698674184),(1834,11437445230550093045801),(1836,633901773564603450788729421986),(1838,1477237308465479748),(1839,13577366650333441073200),(1840,1711436585125773371),(1841,10920927384338698674193),(1842,15385134050510213890067),(1845,8191336262859966857351),(1846,8191336257911895941255),(1847,972894628239032467),(1848,819750800968704151),(1849,1657386792527724561),(1851,3136189716049103593478),(1853,1117016417277452433),(1855,13134545706773861802025),(1857,1860043277261791270),(1858,1441184869329002535),(1860,140754468790447),(1861,8264965603269557403744),(1862,208915598770235),(1865,1333091880732368901),(1866,1657386792527716423),(1867,1387137825308483604),(1868,7305658333200229924999),(1869,9224371949784257527958),(1871,1477228511097069575),(1872,13208364209364596613161),(1874,1085497268072390852),(1876,981897982156111924),(1877,1004420378876600466),(1878,195720251220053),(1879,1135026966690889852),(1881,139103523217565),(1884,824253301151514774),(1886,17181687991),(1887,981897982156013608),(1890,12819202210),(1892,59243416400319521383055493),(1893,1387176309222187044),(1894,435612606965043339685143058709363996901382),(1895,1819512527668027438),(1897,1540278906819895303),(1898,1603338098971279396),(1899,70126147164364328347664516),(1900,815247201072857245),(1905,9445732859425439613078),(1906,10805313564),(1907,10804756496),(1908,9445872506199065510045),(1910,92369781587996),(1911,13134644792563807584292),(1913,6494042131851214160008),(1915,56825896815999337094086789),(1917,1008892638194090080),(1919,783720904035377307),(1921,140754200354985),(1922,4868370109736605151514842136494226),(1924,7305698876042572267655),(1926,9445872513896116764834),(1927,123160269258848),(1928,1387164214124494893),(1931,110628149976019908373700661),(1933,7674633752568625463432),(1934,10847144917140509089798),(1936,981897979001675909),(1937,92919471177863),(1940,5534635764444450693141),(1941,9445818456959444705440),(1942,1135030259721871389),(1943,549700692219197857197966205078),(1944,309517049491862665986910101510),(1951,16644235396),(1953,815249950523097250),(1956,139104932913321),(1957,136905304703072),(1958,3023169),(1961,75566719199019676841803926),(1962,1116979029653635204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164430181b70d5d 0x6de1ee894313da 0x1464033850513ad 0x194442789330dba) (w 0x6dc684858f0d76 0x20cc4a3894313da 0xdf43b5886707ba 0x97c0fb82c30a9a)) (q (w 0x57c42f88591082 0x1f3c00b884b0b0e 0x24009886304ca 0x193464241b7801e) (w 0x11b431784bd0f92 0x1aec697454d8bae 0xc7c301854d109e 0x250c4f68b7f173e))) (q (q (w 0x17c22a6c37d07ba 0x3c4462f86270cea 0x1c9c3cf87c70d1a 0xd6c2eb854d0fc6) (w 0xdf41bf876b10ce 0x161c42f884104be 0x1cfa12fc55b05c6 0x3194788868d1cc2)) (q (w 0x27344a4846908c6 0x1d043a18b0b128e 0x21041ad84e90bae 0x1d9a2a6c2e310b2) (w 0x219c01486b31b86 0x16dc3b1825f0a9a 0x6dc41a879d05b6 0x1f3c00b884b0636)))) (q (q (q (w 0x161c0af885f04ca 0x218c004800f0026 0x6dc5c98798836f 0x4c004800f0376) (w 0x6e40078b24836f 0x16a44be41b9837a 0xa43b384df1142 0x6e43b0825910ce)) (q (w 0x1f3c0af81b710ae 0x218c00b884b04ca 0x3e00780090026 0xff200bc5e90aa9) (w 0x2d520afcc6907b6 0x29fa0dbc67b0d6a 0x6e660b86970bea 0x63422a845b1bc1))) (q (q (w 0x6f60698b4e8377 0x133463e8455030d 0x97e22483f484b3 0x1cb2132cb4b1429) (w 0x397a16dc7270f0a 0x116e1618b3112be 0x153626b811113d5 0xec426584d911a9)) (q (w 0x12d44fd800f0766 0x1a3629d84ce8c4f 0x1cfe6a2835f0acd 0x12ba3c2c2e31a9d) (w 0x20c0b1479d89a2 0xd940e58eca8f9f 0x3254713483394d6 0x24ac3c384ba9083))))) (q (q (q (q (w 0x142c280848d0576 0x10fc52c484789f2 0x3bbc0e4884707b2 0x1dcc4a1875b0f4a) (w 0x1e1a0e4c3bd0eda 0x9fc58b484789f2 0x210242bc2890b06 0x3c20f84130832)) (q (w 0xa428087689083 0x104c20c8627183a 0x104e420800f083e 0x12aa20cc5b115b1) (w 0x104c3b383b309be 0x12ca1d7c00f075e 0xebc46a441389ba 0x14b40d184ee875f))) (q (q (w 0x189e35b8cf8883f 0x1d9e07080f10f15 0x210608481130f15 0x1e2a1eac0ed07a9) (w 0x2c2242cc07100ee 0x15d4334485f832e 0x12cc4a9865b0866 0x176442d4575895a)) (q (w 0x19bc120813c8bb3 0x137c256466989b2 0x18ce3198cce90b7 0x282a450c2c31429) (w 0x2a5249dc1f70ab6 0x16a44264953977a 0x1c9601d872492fb 0x113e05e844f0165)))) (q (q (q (w 0x296a4c9c2c30451 0xf744a249d586b6 0xb0c27449d783ee 0xaf615e856693b3) (w 0x27ae28d84611599 0xc0c505c64f1661 0x1ea43d287310fd6 0x1e7252ac5d719da)) (q (w 0xfa4528479d8926 0x29ee2ad8b7894a3 0x592304c4470c11 0x66c4644a7f828e) (w 0x5941bc816a9193 0x8946d5813886f3 0x64c1d14adf80c2 0x1b146b84ae386c2))) (q (q (w 0x29ee0e38a7a95d3 0x2b4a584c55f1a81 0x282c18445338a66 0x1ea43d287310fd6) (w 0x8e2184c5d719da 0x3b223f5c2e305b6 0x3bc2094a0b879e 0x2c5e26f813a8827)) (q (w 0x2de2af80b71895 0x242258cc5291c7d 0x137c594cd5b190e 0x12b40178ba09677) (w 0x69c2098cb30282 0x15e62bc84b29697 0x132a5a7c6bd17fd 0x265c2564b518216)))))) (q (q (q (q (q (w 0x12ca5aac4a10a12 0x1bf40cc4b5f8792 0x6ac0a0425584aa 0x100650e84008dfb) (w 0x1d525b7cabd1891 0x16941eb83fd19ce 0x3aa430b8e09065e 0x125444683b70796)) (q (w 0x12cc32d848b0cbe 0x226423684ad17f6 0x36742068ad90b5a 0x137c07f8c95111e) (w 0x2dce0d08140865f 0x2d9a5bcc3a51139 0x2d9e44e8b791aba 0x2b625bcc2ab04d1))) (q (q (w 0x1afc63b4ba18b52 0x48408d8d209777 0x3254447411b960e 0x191c1438b7897fb) (w 0x1602323c33f0c92 0x19260ee857f12e6 0x33124b9c92b1c85 0xba42e94b7996b6)) (q (w 0x2ffe236862485d3 0x332602c14902c5 0x35641fa40cd85ee 0x17455e42f78932) (w 0x31bc3584499970e 0x134424984c69827 0x30c63a68dc4983b 0xcb6331832d099d)))) (q (q (q (w 0x2fba625c08b0871 0x33825f7c6130a6e 0x1e846e08bd90786 0xefc01184a48787) (w 0x1b45df41d183a2 0x101c02283e698d3 0xfbc2654c6f87fa 0xbd408e833498fb)) (q (w 0x2e2e0798b8a9903 0x1f2247ac0f311e9 0x2dc646885d716e2 0x271640c89971389) (w 0x357c36c80c50761 0x48463e40c5983a 0x2e604c80b88243 0x288a36cc6b518a9))) (q (q (w 0x19ec3568d650556 0x2cfc0628bfa8557 0x153a062c49309a2 0x1ad41554a238352) (w 0x320e218854e983b 0x12b21a3c347053d 0x25245464c859c06 0x18943e48c878f42)) (q (w 0x10d41e84ca58bae 0x175c36b4cc1806a 0x1b5e3d08985077a 0xa7e19f8279053d) (w 0x92a635c58718d5 0x18411288710b62 0x30ea112c1bf03de 0xf2228cabd08a2))))) (q (q (q (q (w 0xf342c14c3b81ee 0x299c47b4ce183ca 0x44c5b44a6790e6 0xeba673c2ed0227) (w 0xe12673cce7055a 0x339a676cce70212 0xeba673cced01c2 0x21ca676c0e501ee)) (q (w 0x242267bc8710052 0x348649788831142 0x2c42693cad30af9 0x16c10b85a90b8a) (w 0x23a401488f88b8b 0x350610b89809623 0xfb610b83ed1a51 0x353e21b8435199d))) (q (q (w 0x355e07180f311a9 0x22242cf820906d1 0x157c0ed83b51a1e 0x16a405b48898b5e) (w 0x343e0868d8e816f 0x35661918f1d0649 0x19cc3258d510d61 0x357e1e083fc9aa3)) (q (w 0x3c3a6b2c1490315 0x45c4204d718a5e 0x148629086269083 0x3042313c1a513b9) (w 0x126c5a849dd8d6a 0x2536359894c96a3 0x282a0ddc53d0375 0xa7c3234a0b81f2)))) (q (q (q (w 0x30460078ee28c8f 0x216a0dcc67b0371 0xf644f5485b81ea 0x26fe1d489be93d7) (w 0x2b0256ac19d15a9 0x3645774ac19a76 0xea61d4848e95df 0xb12247c1951b9d)) (q (w 0xa241bc42c58442 0x1a046304d858aba 0xa742cf4c618d7a 0xeba6c7c65914ca) (w 0x52c0a38dab8016 0x360c0ed8ed69b73 0x18dc1274dcf8abe 0x373c444857f005e))) (q (q (w 0xbe2af8d8303b6 0x1e6231bc25716d5 0xec61d883b31b9a 0x1e66477802911bd) (w 0xde40b5827f0079 0x2fe41144889885a 0x2fe60d2816a96d7 0x25f657284d912f9)) (q (w 0x2cf409f80531631 0x4442a684d70346 0x360e52386969633 0xa5614a829b0b21) (w 0x160448a87e112dd 0x4dc0758039006e 0x18344a58073125e 0x87455b87690b2a))))))) (q (q (q (q (q (q (w 0x154170865d05ea 0x26044c18b7703de 0x43c1c7818d02f6 0x66c55840399106) (w 0x24c435d80391212 0x66c1a440399d7a 0x148c2a8417b8a6a 0x12344bc8be88537)) (q (w 0x165649480408aa3 0x7dc1ee898f1265 0x19744c1494b891a 0x25e638d8e4e92df) (w 0x28ca5bbcbb513a5 0x1d2c1114a3388a2 0x66c57d42238e76 0x2ed60fb83dd0dba))) (q (q (w 0x377a6e6cc951261 0xbf46244de1800a 0xc6c2508a5907ae 0x37a62af89310b52) (w 0x129465a846b0c49 0x1dec3be89850f9a 0x10cc75784e51bd2 0x15fc30183b70baa)) (q (w 0x16a466e855f1612 0x6fc0e389151196 0x102c49888d71252 0x242444182e3091a) (w 0x9d4314446b9b9a 0xad411485d308da 0x33746bd8603067a 0x235c4948915075a)))) (q (q (q (w 0x34c3688977123e 0xc0c1838cb501b2 0x1df438d87310f9a 0x235c49487810ef6) (w 0xb8c246840b1262 0x11ac6e689091106 0x24a44bb4275923e 0x3554243433d91ae)) (q (w 0x296449f8aef07b2 0x123446b892904ea 0xb8c4418dcd1212 0x52c660816284eb) (w 0x10940cd8eaf144e 0x32d406b840f1062 0xc0c183834d019e 0xeb625088d71252))) (q (q (w 0x2ad427f89730979 0x123439389471286 0xf440028b6e88d7 0x2c242bf86298866) (w 0x2bbc23583ad037e 0x232c2d4855f0ade 0x128425a88d71252 0xb8c18d8883091a)) (q (w 0x242428c851b1262 0x2f443c643ad9b9a 0x34c19e8711128e 0x24a411c8e3101b2) (w 0x242428d82e311ae 0x9d41d689151b9a 0xcf64418621123e 0x29e4235c78d1231))))) (q (q (q (q (w 0xcf439789cd0eea 0x146c1d68915038e 0x235c494891f04ea 0x220c6e68909091a) (w 0x390a13ac621113a 0x1c44741833d89fe 0x2bbc08086d11326 0x7dc46b892913ae)) (q (w 0xb8c13a86231106 0x12346e68909113a 0x159c19e894a875b 0x275c080892b0da6) (w 0x188c44188d71252 0x12346e6890905c6 0xcf644181c50382 0x9d644e8275075a))) (q (q (w 0x227219ccc650671 0x3644d2433d867a 0x2acc18183070452 0x24a439a8737139a) (w 0x188c44181f711ae 0xcf4246889d05c6 0x24a41ab8566875b 0x2acc71582288f1b)) (q (w 0x1b4c3c68a370e5a 0x1e3646b892901b2 0xefc1dc8e371d05 0x1e344e983070e4e) (w 0x235c49483ad1caa 0xb8c311888303ee 0x12346e68909113a 0x4044eb433d867a)))) (q (q (q (w 0x22741718883067a 0xeb61eb8be6867b 0x250c68484bd03de 0x34c1838727128e) (w 0x16b4171848d0202 0x145c61643b99262 0x24fe4988dcd1212 0x250c279867914b1)) (q (w 0x24a44e983070e4e 0xb8c6e68909091a 0xc1e48f83b9127e 0x16b44a183ad14b1) (w 0x33ea1d6c93f1262 0xb8c49483ad0e4e 0xc1c06c86d303de 0xee446b81f503e2))) (q (q (w 0x8a21d6c89d123e 0x273455983031336 0x1b4c19087350e6e 0x235c49480d90f1a) (w 0xee41d6830705c6 0x24fc171848d0816 0x9d4497833d123e 0x18a2183c883113a)) (q (w 0x157c2aa8b090c1e 0x6fc0e3891519ba 0xcf448f85ad060e 0x12d444e8275125e) (w 0x24c46e689090942 0x24c213ac31b1106 0x30a2183c91f1b96 0x35b465d433d8c1a)))))) (q (q (q (q (q (w 0x1aa4357865d1d8a 0x18641b48baa875b 0x5dc09b43b990ce 0x204432e80850ffe) (w 0x250476281970d56 0x3abc5d5834d06de 0xeb428b85350a7a 0x20c4076819b0772)) (q (w 0x9d44338cdf0a06 0x220c4978931123e 0xeb66e68909060e 0x1ffc5ce8cd11a95) (w 0x19845b184510773 0x102e30c8c730cb2 0x199c09d8c9f1b45 0x102e4088d0f0816))) (q (q (w 0x65c239898910bd 0xdbc1b48ec50816 0x3b40cd8bab069a 0xc6c49884b510ce) (w 0xc1c497891f04ea 0x140c41883ad1106 0x3242205cdcd1212 0x254c14687470c16)) (q (w 0xa36161834d06d2 0x1f0c14680ed1245 0x146c2a085430ea2 0x140c27f88310816) (w 0x219c46b892909e6 0xc1c49782751262 0x373448483ad1106 0x271c0f08ed8851b)))) (q (q (q (w 0x219c30c8ab1060f 0x9d448f828d19ba 0xa366e689091262 0xeb6340814b1825) (w 0x102e14686db1105 0x24a42b381c31849 0x8a40e185668aab 0x220c0fb89290aaa)) (q (w 0x1c4414689150ab6 0x3b455845558f3e 0x1b4c2aa894a8c1f 0x1e7c2e888d70202) (w 0x2454146855b1106 0x40c50d440b8816 0x3a0c20543e587ca 0x7dc48a855b07ca))) (q (q (w 0x102e246828d1106 0x332c4978bb51561 0x183c4988dcd1212 0xa346e6890901fe) (w 0x1b6c20582751106 0x4fa205c28d1106 0x20440d08c9f1b46 0x2a5436e806100d2)) (q (w 0xb845b645558cda 0x3fc0938da313ae 0x18a430781368c53 0x1a448a88110342) (w 0x11b436e83f100c2 0xa340fb83dd0aaa 0x2424498888304ea 0xf0c3d642759b9a))))) (q (q (q (q (w 0x332c48a855b16fe 0x7dc46b8275125e 0x146c4988883051a 0x3734484840b0a32) (w 0x3fc0df822684eb 0x20c40768385147a 0x330c48a891f0a06 0x2d9c6e689091992)) (q (w 0x2a544988275116a 0x2de2113c9310c42 0x1ab2146c6b90c1a 0x19aa1e1c6810a6a) (w 0x71436a43f1952a 0x18841f889308817 0x27b449a8c6a87e3 0x1e7c27984ff1286))) (q (q (w 0x16cc48f89151cfe 0x188411383f10b5a 0x3734484848d11ae 0x1d7a113c8831262) (w 0xfc674f806512f2 0x1e943eb85591b81 0xef40e38773130a 0x22d428b80388c53)) (q (w 0x2e4c45a46db84ea 0x9d45e0478d84ea 0x294c6fc8ece8faf 0x29b438d87df0fa2) (w 0x1b4c717875f0eae 0xef431483f108d6 0xe21f8c46d0586 0x245466f8cdd0d3e)))) (q (q (q (w 0x235c49483f10073 0x24bc6e689091106 0x24c413a88b5044e 0x1f5c44e80d301b2) (w 0xfc4654891e87e3 0x12343eb889d0db6 0x24bc6e6890908da 0xd3c2f843f1844e)) (q (w 0x1f3474b83051a42 0x1df427984ff0e62 0x227436d89330f02 0x235c3c682e105da) (w 0x89c4978883091a 0x9d445a8dcd1212 0x18a4289446b87e2 0x242444182c30072))) (q (q (w 0x22d4113892f1b9a 0x247c1f8893104ea 0x165413a8bc708d6 0x29f4331896a8073) (w 0x3a4685813d1b46 0x89e01c88eb09be 0x9d6283874b1691 0x2c8a113c2271261)) (q (w 0x368c1f8cb8b0cc6 0x1da2235c13b0282 0x1da22cac07300da 0x32e236dc1150216) (w 0x1e365a0885b0cc6 0x24223ebc4951a05 0x3d4235485b9b9a 0x3abc1eb8d2888d7)))))))) (q (q (q (q (q (q (q (w 0x122c32f8495097a 0x2ac3728298913b 0x1d2c3758b211a36 0x2b342a383df0f36) (w 0xa6603489eb0582 0x180c68382750fa5 0x146454a88490d62 0x24a470f89eb0532)) (q (w 0x370c408883111ae 0x3fc0d0819110b6 0x43c45a816d02de 0x44447d82271106) (w 0x24c4235819b01ea 0x2e2c0168dda82df 0xf742aa427581ea 0x9d43c6891f03ee))) (q (q (w 0x5bc42d813d1262 0x5be07a82271106 0x219c0b78d371169 0x5bc4dd88fa82df) (w 0x137c498416f81ea 0x684687416f82de 0xa660ec86da844f 0x23ec26c8ddb12ad)) (q (w 0x24c40b788eb0072 0x23ec14c866888d7 0x24c40b788eb0072 0x3254796429988d6) (w 0x3b4418816f11d6 0x1da214cc9310532 0x126c5ba402d805a 0x4ea235c4d70216)))) (q (q (q (w 0x136464a89090c1e 0x23ac01c88fb1262 0xe447d811102de 0x376a2aac16f11d6) (w 0x13246a9849b005a 0x376c5c1887c805b 0xf5c2d9871b0996 0x151c5108b9b0f36)) (q (w 0xa644418e1f143e 0x2b9464a89090322 0x4bc016851700c2 0x23ec26c85550252) (w 0xb60b788eb0072 0x1cc178897d1975 0x4a4097802d0b2a 0x5bc475803911f6))) (q (q (w 0xb649885550532 0x242426c860f0279 0x23ac01c88fb192a 0x24c4016811102de) (w 0x5bc475803911f6 0x4be0d08810805b 0x146c28c8505081d 0xb1c571416f9016)) (q (w 0x1556689888a8533 0x2eb2307cb671135 0x12cc1db89c500c2 0x28744cb832f09be) (w 0x1424236862f0f96 0x222c161860f0bae 0xcbe44d889317fa 0xcbc334ca9d0c1d))))) (q (q (q (q (w 0x2aac447432f9136 0x183c2eb889b192a 0x16f456c888a8db7 0x18841108563077a) (w 0x1e84600889b0b0e 0x175c19786db0f92 0x7cc2c6432f8c1e 0x14042aa458d8c0e)) (q (w 0x11a44d48c5e8aab 0xf2c259460f8bae 0xb3616982cc8db7 0x3254447855516cd) (w 0x10d621a80b48aab 0x370a375c5b318a1 0x265c69947698d72 0x142433480611032))) (q (q (w 0x202e64a888f16ce 0x194c32a897f17a9 0x2d5c624486793ae 0x66c58b487d9c96) (w 0x156c5788e389247 0x21a46ce889311b2 0x1ae444c832f0bae 0x202c44589971b86)) (q (w 0x14045b38555111a 0x224464a888f16ce 0x2fa42458b8a865f 0x50409d80ff081a) (w 0x10143aa89430336 0x223c40c880b08da 0x2d0446c8893192a 0x222c2aa888d065e)))) (q (q (q (w 0x2262206c669132e 0x1424197840d1996 0xcbe64a888f16ce 0x222a206c8cb0931) (w 0xcbe19784df0cd2 0x32e06580c90cc9 0x126632b84c31935 0xf6623083d91441)) (q (w 0x36a22aac9ed18d5 0x1e1a292c3e90a4a 0x3234358466988c6 0x2932405c65b0916) (w 0x1b1a40cc26914ca 0x180c50a48698cf6 0x22360758a429117 0x1702447c19718f1))) (q (q (w 0x17062be858303ba 0x226a448c3810b99 0x115411d432f865e 0x120c22584ee8477) (w 0x1b405d80b30862 0xfc442a44558132 0x1cec38d8b6a9127 0x14ac795489983e2)) (q (w 0x236634086ac9137 0xea63d089430751 0x381a49ac50311d5 0x262a13bcbd304ee) (w 0x1bcc06e8bc90702 0x8c0e787050e06 0x66c07781408de7 0x24fc26f8912927f)))))) (q (q (q (q (q (w 0x252e0868b44927f 0x6340a5853d1745 0x2144a5819d132a 0x25ae4298ec492a7) (w 0x187415780b108b9 0x1176036893e8163 0x3324a9c07d12a5 0x9a43b184ed01be)) (q (w 0x27404c81791746 0x2140418853013e 0x254a066c07d1296 0x33604180cd12d6) (w 0x9a43b186850939 0x27c04e80991746 0x1f4042808310a6 0x1640584179819a))) (q (q (w 0x9a45d1876300b6 0x35940c6814b028e 0x67442981790316 0x33403e80850106) (w 0x28da02dc08312d6 0x592058c7310446 0x51c02d819d01be 0x5e663e83ae819b)) (q (w 0xfc2111c849065d 0xba2094c12d0252 0xbb46b442e985d6 0x127608383ae87e3) (w 0x13b665d80e1075d 0x1a1647d803911d5 0x39e07c80e7075d 0x290207cc60d016d)))) (q (q (q (w 0xb9c73245238a46 0x49408e83ae8ec7 0x1440278336823b 0x496615832e809f) (w 0x229a424c5011619 0x13642c9485389c2 0x2d024a9cb411742 0x794631485390a6)) (q (w 0x289c2ff83d10afe 0x95c10a8abd0822 0x157c568859f0b3a 0x16762d48dce842b) (w 0x2d022cfcb350745 0x137c451496b89b2 0x254c45a8b410a02 0x1364342485390a6))) (q (q (w 0x33524a9c66f15b2 0x33521d5c2170756 0x1a8419945c58b8a 0x157c662810919be) (w 0x17141d782f50b52 0x195e4c886568b8b 0x127a2ffc5ff18c5 0x333c2fc881909be)) (q (w 0x2af42d08213079a 0x157c2d480050822 0x1c4b58415001e 0x24a003cb410b8a) (w 0x1c51a89530a02 0x171407c85a90abe 0x36bc24c8656800f 0x2d9400342138abe))))) (q (q (q (q (w 0x14d41a4400790a6 0x12661e6800a8693 0x24222e2c64f158d 0x2c6ef4819992a) (w 0x17e40958d8492a7 0x1a846738ccf144e 0x337c2d4855f18e6 0xebc17a83328257)) (q (w 0x20124b9c00f107e 0xa1c2ea8bf9154a 0xf3401d85ff0afe 0x4ac1db8cc112e6) (w 0x208c35083ab1df6 0x21d4482850f18e6 0x138456c809319be 0x339c2d4855f1032))) (q (q (w 0x4ae42980071682 0x2b64049802911d9 0x25ac5a0812b09c2 0x1e42980070b52) (w 0x1a095c19f06f1 0x1e429821301f2 0x19843d184c30cad 0x8346b386a10662)) (q (w 0x84e2d8866b0cde 0x834109810f1c31 0x8246a542138b62 0x228c02088a4850f) (w 0x16c44568ad909b2 0x1d7a109cd9d0426 0x1a40cb8a7504ce 0xeae679832e84cf)))) (q (q (q (w 0x130e01485010071 0x3c0c145ff934e 0x22d20c1c5ff114a 0x60c45385011aba) (w 0xec20c1c5ff114a 0xec624984ad01c6 0xec46cd80f30f39 0x44424984df18fa)) (q (w 0x60c45183b1801e 0x195e67989a08bff 0xcbc3c687251ad1 0x195c256866319e6) (w 0x17fc4528161116a 0x21ac00388a909be 0x60c45188b10426 0x21045b483ae8307))) (q (q (w 0x17fe17680f101c2 0x20822e2c5c50609 0x300a32bc81f0052 0x25723cec1c7139a) (w 0xbb408984ed01e2 0x214e1c68b4c8f47 0x22b6014816111cd 0x1fa24aecb930305)) (q (w 0x1d0c42f880d09be 0x21fc1ad8303139a 0x25ae0e387e9925e 0xb84456887f1222) (w 0x25de28088e692e7 0x22b4497895d12e6 0x32543d1832f120a 0x22b600382130306))))))) (q (q (q (q (q (q (w 0x20320bcc11d02f1 0x2ddc1c480cf1962 0x85c24583b30a2e 0x2a6c65384cb099a) (w 0x45c1de81c7001e 0x20340d2882c92bb 0xdf459e83891c3a 0xcdc1d782e10a2e)) (q (w 0xfbc19a8c810c86 0x45c572895d0b2e 0x239a2cbc1c709b2 0x241448885970762) (w 0x32543d1832f10fe 0x23dc00382130306 0xbd459b4597915a 0x8c208ec11d02f2))) (q (q (w 0x2ef41d08a9f0086 0xb0c0e387430e26 0xfa429c84ce8087 0x25762ea8c36915b) (w 0xcdc33186cf0995 0x25ce08b84d91496 0x25e65a886cf1901 0x5e41d7821713e1)) (q (w 0x45c2ff838482f3 0x190c36784cc842f 0x25ca2ffc11709b2 0x5e459e85ff02e2) (w 0x60c26c811712f2 0x5e424d811c82e3 0x10c5048e4e823b 0x2082021c2c30e26)))) (q (q (q (w 0x2ef41ac81798336 0x28b4731449b8322 0x126c0d087451006 0xb0c0e3810f0e52) (w 0x1e841db89b88937 0x196c02184b30d2e 0xd644108d7301de 0x6cc705849b069a)) (q (w 0x23ea021c09302c2 0x69440841b399e6 0x126e03080690282 0x12bc2ffc6631725) (w 0x3bc24d81ff076e 0x2e4a24dc4df0586 0x126c418871505c2 0x161c02181c719e6))) (q (q (w 0x165c003821302e2 0x12b2021c1830126 0xeba24dc4df0bfe 0x504659810900e6) (w 0x137c0d28b170bff 0x3bc24d464381de 0x58448a8509104a 0x5c4049804311de)) (q (w 0x10e00382130306 0x245224dc5ff0275 0x17fe47780290a02 0x35c41081a50ec9) (w 0x1a448c8803019e 0xb0c0ff862900c2 0x14041de86850052 0x10c25085ff038e))))) (q (q (q (q (w 0x1c0c1859702e2 0x23943288b768087 0x21cc0b08cf68bff 0x65c20b88d08c53) (w 0x205c32187f71686 0x220c0c1850906b6 0x21dc2cb81710c52 0x105e10980070086)) (q (w 0x105c328c50110e1 0x1c02186291106 0xcba021c1710426 0x84c00380430f46) (w 0x25246f740438306 0x1ac20b8c5d70f42 0x176c30183fb19ea 0x1dec3e4822b1cbe))) (q (q (w 0x6fc0f781710e26 0x277c5328a3d0662 0x29dc6b680f1069a 0x44c74584ed01fe) (w 0x23f42eb800f0b0e 0x21d416182ed10a6 0x58446e411391da 0x23b408989090052)) (q (w 0x44c25a82168227 0x21d447e83ab0227 0x6445ee86ca842f 0x2b9408e82c3167a) (w 0x23b41de84d9022e 0x23f410b89090052 0x476089832f10ea 0x23b40b08cf31031)))) (q (q (q (w 0x44c19788750762 0x165c08e88dd11fa 0x325400382130306 0x18345ad40078086) (w 0x71c2ff4043836a 0x330c0034113877a 0x47435c8006823b 0x4761618e5e800f)) (q (w 0x1c8a0c1c2e314ad 0x1cc444c8a8512e2 0xb8c6e087a90f3e 0x6946c94213838e) (w 0x8ae1718714842f 0x4e4446806d0765 0xde404f8cea8757 0x38c469c8eee8763))) (q (q (w 0x159c6a643fb838e 0x124c26884aa882f 0x17fe6b586b08b2f 0xea63e483a90f8d) (w 0x17fa314c6db0015 0x2ffa2ffc6170a7a 0x102367c8df0bae 0x4ea36dcdcb1242)) (q (w 0x19242ce4729893a 0x239a2cec5b10abe 0x1b6c6e5876595b2 0xb1c4b246db8b62) (w 0x8c63387208f47 0xc0c1c0837f057e 0x250c1ce83a3060a 0x1e6c3c7874b0e62)))))) (q (q (q (q (q (w 0xb8c18d889f0a8e 0x7a4379485388da 0x227c15f8397056e 0x12fa379c73b0636) (w 0x24aa1efc10307be 0x27546a68a5d0046 0xd6c171831b113e 0x390c3a88567097f)) (q (w 0x227c15f85050a86 0x226628c851b0636 0x1c3c37a800101b9 0x1d442078d45032a) (w 0x227c28d85190a0a 0x8c39d874b0636 0xb8c39883050606 0x14ec08d470f86b6))) (q (q (w 0xc141ef810491cb 0x1f1c398870f1286 0x329436783c10fa6 0x246601186d2820b) (w 0xc1478885670206 0x29141928d090606 0xc6c44f873b0e62 0xf04633492185c6)) (q (w 0xa4c15f88990e42 0x1b3c317882b151a 0x1e043d487d30fda 0x227c46f85d71242) (w 0x11b4471835b0636 0x6240d08b028527 0x1a6c4fe80cb031e 0x1924465869f0d42)))) (q (q (q (w 0x7bc149855f19ba 0x1d9426c82fb0636 0x237470586871b96 0x2b640038f030d76) (w 0x32c0c746cf8b62 0x1a8434d89fd00ae 0x19245068b250d3e 0x1c18d855f19ba)) (q (w 0x136435d88dd1b96 0x33a202bc5b115b2 0x2c9434f86a1021a 0x13642d88c730b42) (w 0xd6c17181048197 0x237c284846d11c6 0x1bcc1d4862e820b 0xc0c1828853063e))) (q (q (w 0x227c398870f03d2 0x11b41ad82e30636 0x15b20f4c5090bae 0x1d7c3d48405044a) (w 0xf5c18783c103d2 0x41430182970b46 0x207c0cd80cb0ab2 0x237c14985d70a12)) (q (w 0x382c23686cf00ae 0x1c17d82210b0e 0x1a1c6e5876511c6 0x2b6478186bb11ba) (w 0x93202bcd9d0b62 0x101431780610562 0x6fc0b887570f92 0x19845b183d71502))))) (q (q (q (q (w 0xdb45ef8209050e 0x175c2848997103e 0xcbc57388dd08da 0x382c46f86db0b62) (w 0x1672065c0571b3a 0x1a1c00780cb005e 0x2b6402b832f0b62 0x3d24475402f8b62)) (q (w 0x2b9a017c02f0832 0x240402040578b62 0x106017805711da 0x1060208501005d) (w 0x12840208f490d09 0xad2017cd9f005e 0x2b245298065037a 0x1cc44b883550ba6))) (q (q (w 0x34c06c87a90e36 0x227c2eb83fb0ae2 0x71c1de82e30636 0x180c339845a8083) (w 0x1f1202bc6af0d5a 0xba419340cb8702 0x41618d889f0646 0x23420f4c6171a39)) (q (w 0xc12112c2991e9a 0x1f4c398898d01a6 0x353c5df88051b2a 0x21f45b786031bd6) (w 0x16a410a88cb12a6 0x3b9467988fd0abe 0xb8c577850f06b6 0x123400389010636)))) (q (q (q (w 0x23b446e80291032 0x12ea143c875120a 0x1c4c3bd8e931bea 0xd3402b8c870a2e) (w 0x3b9413180ed1756 0x175c28781c91046 0xcbc66f894f077a 0x10c48282c3050e)) (q (w 0x2374014848d1032 0x19b426c84df11da 0xc6c44f85870786 0xe0443a890106fa) (w 0xbc64a800706fe 0x19841dc8b628087 0x2eac5b78abd06d2 0x3b9440280ed1a1e))) (q (q (w 0x175c2878aa51046 0x15e43a88fd077a 0x7267358e6d1419 0x105424f8d8105de) (w 0x1a7c00680051bbe 0x15c2af821516de 0x1acc40c80070636 0x23742ff86b9120a)) (q (w 0x4342af881280af 0x14d41a488fd0d62 0x166c4118ee50d02 0xcbc287835b050e) (w 0x199c26f88dd00ae 0x21d41be831b09b2 0x2064003837f0702 0x10c35c89050d66))))))))) (q (q (q (q (q (q (q (q (w 0x856017800f192a 0xd6c2cd8b4111f9 0x2414359881910ea 0xbc427642878d72) (w 0x89440242938f82 0x28ca15acee50342 0x77c32e866105de 0xa4c08887ff03de)) (q (w 0x32cc09d8141045e 0x208c3e980ed0e36 0xb0c034822511a2 0xba647e8875120a) (w 0xa4e64f8cad0525 0xad4174c2e9100a 0xa1c1978b4111fa 0x1ae440c8905042a))) (q (q (w 0xdf464a80430d66 0x1f02021c00f005e 0x3b40ef89b51966 0x8945858823069a) (w 0x3b14149880508e2 0xcbc2eb82c305d2 0x21d448288fd19e6 0x328c6ad88191682)) (q (w 0x356c47e8819056a 0x85665189051682 0x15fc5b784331bc1 0x16a420688cb1612) (w 0xc0c47e81bf0abe 0xa443a831b0472 0x1c17188dd11da 0x156410988fc8473)))) (q (q (q (w 0x276448281b501f2 0x251c3a18bc90da6 0x15bc11c8727139a 0xc6c44f82e315de) (w 0x123400388751202 0x237447680291032 0x175c1de8c8681f3 0x2dc35080568427)) (q (w 0x84c47e894f0b52 0x372c48287e50e86 0x21d42c380f9065e 0x23b446e80291032) (w 0x8c403385d280af 0x251c5168bc90642 0xc6c44f87410e8a 0x6643458aa4816f))) (q (q (w 0x174c39183bf0e02 0x227c5e4832103e2 0xd4c1af83610636 0x1a40f8825481f3) (w 0x1cdc55982310452 0x2dc1d0836101f2 0xb84161835f06a6 0xc641898905037e)) (q (w 0xcbc41180ed1b96 0x15c1a6835b06c2 0x23b446e80291032 0x3c10a84d909be) (w 0xbc43a89010086 0x1846bf4043800e 0x10e64a804280af 0x12b205bc0d70225))))) (q (q (q (q (w 0x2bc464340f9892a 0xd7c4ad42158bae 0x227c5d483a102de 0xcf20b7c2c30636) (w 0x68463442398d72 0xa1e4098cdc84ab 0x8e600785ad0471 0x5aa066c0cd075d)) (q (w 0x1de405e809d1a5a 0x68406680eb00e6 0x1424412429384aa 0xa1a149c293056b) (w 0x1c18d855f0b52 0x8e41498043005e 0x8e612a8043005e 0x9ec16c863b19bd))) (q (q (w 0x2d5c04c80bb0542 0x157c2d48cdd1026 0x10c01780070636 0x16c15a427b8342) (w 0x16e021823904f6 0x8e62d4834b1611 0x2b641e886331bbd 0x16a42af868719be)) (q (w 0x360213dc04319ba 0x2b6424f86191e86 0x3c01781e719be 0x10c66e85a90abe) (w 0x1a940e44287882a 0x349c24f8cef0d4e 0x96c2fc81e105f2 0x157c003831b050e)))) (q (q (q (w 0x340218cdd0b52 0x2c220e4c4150822 0x204c13d81c915c2 0x157c01780070636) (w 0x7260218cdd0b52 0x157c2d48cdd17e2 0x10c01780070636 0x1d2c3a8873e84f7)) (q (w 0x1f4c27a85050a36 0x227c50a82650c7a 0x137c6a342878636 0x66c075850111be) (w 0x10c13d8509104a 0xad6189832e8527 0x14c0288b89050d 0x4e432f83af1222))) (q (q (w 0x3bc25686c11946 0x243428088df09be 0x10c0038509104a 0x11bc28488250336) (w 0xb040cb82931296 0x16c13d8877100e 0x237a028c043005e 0x328c26f805b8a02)) (q (w 0x14fc05482df0086 0x1cc06640a98086 0x209402d845d127e 0x2a440380430a12) (w 0x14d4616405b80a2 0x15fc01d81c88153 0x16a42af8635199e 0x11346f5804319ba)))))) (q (q (q (q (q (w 0x16c2af85a919ba 0x146021853f00a2 0x186428483071041 0x1444778cdd001e) (w 0x37ac21a405b8086 0x185c04c8b090472 0x28dc0c88803037e 0x1d2c3988bbd10be)) (q (w 0x28540028b570fa6 0x1c29f831b1026 0x337430185a90abe 0xcbc1ad804311de) (w 0x21cc47b82c300b6 0x157c0da802f00a2 0xa32028c05111de 0x16e2d6804306fa))) (q (q (w 0x8540a0836102f1 0x1e3407a87c904ea 0x11b446d8e0b0bb6 0x33cc2eb832f0a02) (w 0xbc4398dcb11ee 0x2d52066c0510086 0x207c5d48a810cc6 0x66c0c8832f105a)) (q (w 0x65c5d441798a12 0x327c4738801069a 0x198c1d78b8b0056 0x4ec65987ff020e) (w 0x158c19781790282 0x71c3f488e68057 0x1c01582e319e6 0x1443438043005e)))) (q (q (q (w 0x32b464f87288057 0x140401541798342 0x1404400402b8086 0xd3433384fa836b) (w 0x31045b1831918e6 0x8e628080428393 0x9ee0b8834d15a9 0x6fc0e486191db1)) (q (w 0x1f4c3e4874b04f6 0x11b428485db103e 0x3c0da82270472 0x175c16184df0086) (w 0x6d60288cf3065e 0x1e5c4718e8d02dd 0x1f44280874b1292 0x65c4b687d30f92))) (q (q (w 0x14402185d7036a 0x25dc26f8007019a 0xae021802b09be 0x32cc08388f50ec1) (w 0x3bb426f81410276 0xac280850910e2 0x205a015c043005e 0x5be284887101de)) (q (w 0x14244cb41b58a02 0x6d60da8cf30a02 0x26ac47382e312d5 0xac0da887f0986) (w 0x1a1c021802f000e 0x2b1a015c0cd00a2 0x159c19140519476 0xae6e5802a819b))))) (q (q (q (q (w 0x14f4614847f118d 0x65c00788010152 0x10c61686b90b5a 0x3c47240a98c1a) (w 0x21220dac02b09b2 0x344c0218b3d0336 0x6d4015811109b2 0xac6ae89148057)) (q (w 0x1a120dac4d91682 0x16a45a084df13ce 0x58446f41c98056 0x72448a88ef0052) (w 0x6d6015802f036a 0x72626c84df0f31 0x33c077811311d5 0x146c28c89c88473))) (q (q (w 0x65c1c487470776 0x18440883d303fe 0xc6c44f81390756 0x1ccc16181c71252) (w 0xb8c38a88310336 0xdf4437889c84f7 0x14f44fc86b11ce2 0x368c31484110c2e)) (q (w 0x196c24b827b01fe 0x12b417188830636 0x3c34288fb01f2 0x24bc38a88310472) (w 0xb419782e31946 0xbc01581b51106 0x26ea13dc043000e 0x24bc38a88310472)))) (q (q (q (w 0xb419782e31946 0xbc01581b51106 0xa1e13d8043000e 0x99c03082171021) (w 0x23ac1de811303fe 0x20c411c827b050e 0x328c49782c30e2a 0xb419782e3038e)) (q (w 0x1c01780431106 0xaaa10bc1b50056 0x25742ed42398d66 0x356c10b427b8fa6) (w 0xa1e3188860842f 0x3c1978e891e19 0x137c34286b30cf6 0xa4e015821709b2))) (q (q (w 0x8ac143c2870cad 0x6d4003800f0086 0x1a14359802f19ee 0x85c26f802b09b2) (w 0x2774762422b8526 0xa340548a5b069a 0x8ac70785ad00b6 0xa414982e3038e)) (q (w 0x6d4003800f0086 0x137c342802f19ee 0x1e015821709b2 0x1acc00780b7050d) (w 0xac26f868519ee 0x1c0da8e0b005e 0x195a017c21709b2 0xcbc281886106e6))))))) (q (q (q (q (q (q (w 0x1a140038e0b005e 0x10c10b84d909be 0xe440c540078056 0xda43e7402b813a) (w 0x3940a3802b138e 0x58c04189c6805f 0x2c21140438056 0x198c254857a80b7)) (q (w 0x3f43928dda8153 0x446d540b797ae 0x3a541fe40e5802a 0x58e3e4875708c6) (w 0x36e40b2807d0909 0xd34589418b800a 0x1e8410986d71dde 0x4402d41b5877a))) (q (q (w 0x1e943f680508023 0xd6c181872d0e62 0x20cc4158e0480a3 0x1cdc4e689490f9a) (w 0x264a02dc5d70e6a 0x43c666421783ee 0x9f40f1422b833a 0x175c2ee8dc483c7)) (q (w 0xc141a68860850f 0xa4e29e8b26851b 0x27fa16cc53d1d35 0x2a843b042e98a7a) (w 0x3ec19743079362 0xc4e29d8c3281f7 0x354c09f85091dd9 0x444266800707ea)))) (q (q (q (w 0x220c26c84110a76 0x2a9c2bc866e864f 0x137c19eccc71ad2 0x146c6d9434b865e) (w 0x1b04638876086a7 0x142440b80ef0c52 0xd7e26f84150822 0x146c2aa436d80c2)) (q (w 0x11bc2018a1f0eaa 0x1fdc27a855b061e 0xf2403683dd10ee 0x1b042598761076e) (w 0xd7c40b80ef0c52 0x1044436836d0a12 0x1c43c8415084a 0xeaa1afc87309be))) (q (q (w 0x18a425686c11912 0x65c40b87f701de 0x137c1af8191032a 0x10542088883106a) (w 0x3b41974327864e 0x220c193865081db 0xd7e2808882864f 0x6320b7c88302de)) (q (w 0x2b020adc18f02b6 0xd7c438418f8756 0x106c29882f686bf 0x3afc088883a85ef) (w 0x1344193800705ee 0xbc4197435f86be 0x32cc449814085e3 0xcbc41a819109be))))) (q (q (q (q (w 0x19dc2ad876286db 0xc0c13689af039e 0x1bd438380dd05ce 0x3264435426d881e) (w 0x640118761146e 0x21e443d886d04da 0xc12136c35b000e 0xe8c1488aa30c8a)) (q (w 0xc9c1494291873a 0xa4414a826c8527 0x1cc44f6839d0746 0x1d7c3ab87550e96) (w 0x1b0433183b707fa 0x142440b84ad0966 0x21e41ee850110e2 0x141443684f5000e))) (q (q (w 0x21fc23684df10f6 0x21aa136c50110e2 0x1abc1be838f097e 0x2a3c13686b90c26) (w 0x21b454b8ebf0876 0x21c428284f510f6 0x21cc28488170a02 0xd7c14983270696)) (q (w 0x220c280887102de 0x9b41ad834a84db 0x220c280887102de 0x23d401a83b084db) (w 0x3e43b083071d7e 0x137c46489030966 0x65c1b687f705f6 0x21c440b826d0322)))) (q (q (q (w 0xa4c19385010a12 0xcba01ac88302de 0x74c197416f86de 0x9b617d82f883a7) (w 0xcba149c311065d 0x77c19742f9862a 0x3d607a832e83bf 0xcba183c317065d)) (q (w 0x3dc19743118632 0x386070832e81ef 0xcba078c0f1065d 0x76419740fd81fa) (w 0xbb6176832e83b3 0xcba18ac2fb06ed 0xbbc197430d861a 0x76e0ed832e85df))) (q (q (w 0xcba0f0c1e1065d 0xbec0f341e583ca 0x7b617d81ec83cf 0xcba18bc373065d) (w 0xe14197431986e2 0xd2e1b4832e864f 0xcba064c2fb0191 0x2d64197435f972a)) (q (w 0xdb6507832e86d3 0xcba1b7ca2b065d 0x2d8c197437196da 0xdde5e2832e86e7) (w 0xcba1c2c855065d 0x2fac19743899836 0x3a6074832e8753 0xcba1d8cbf5065d)))))) (q (q (q (q (q (w 0x270419743b998b6 0xfd6681832e87a3 0xcba1fdcdad065d 0x2844197440d94fa) (w 0x108e69e832e8833 0xcba21acc9f065d 0xbec72042ad855a 0x1176442832e88b7)) (q (w 0xcba24fc9c7065d 0x3b6419744a99d66 0x1346556832e897f 0xcba276c93d065d) (w 0x1dc419744fb8f06 0x15c6514832e8aab 0xcba2bcc9db065d 0xbec467436b86d6))) (q (q (w 0x166e70a832e8af7 0xcba2ceca81065d 0x3c3419745a3929a 0x15de17d85768b53) (w 0xcba1eac3d5065d 0xbec1bc40c7818e 0x16b669a832e86f3 0xcba2d8cd6f065d)) (q (w 0x30ec19745ff936e 0x18a6670832e8c27 0xcba318c2fb1111 0xbec6c2463399da) (w 0x18ee3eb832e8c6b 0xcba016c02d065d 0x376c197463d9882 0x192658e832e8c8b)))) (q (q (q (w 0xcba13ac275065d 0x1d9c19743f187e2 0x4a6094832e8ca3 0x9da095c2fb0255) (w 0x5e4197427785f6 0xbe017832e82f3 0xcba021c043065d 0x2dc19740a98152)) (q (w 0x6d60da832e816f 0x4da17dc33d065d 0x1c470432f9082 0x2ccc202433d91d2) (w 0x3ac7644673845e 0x1ac443486ae8d17 0xcf401488f08d37 0x1a963a182988d3f))) (q (q (w 0x1a9e34182ef0cc9 0x1b3e1a58a2f093d 0x90a36bc4dd1695 0xac1a542438a76) (w 0x72c52a40438086 0x185c34d436586ca 0x1bce0798ace8db7 0x17164e689490b89)) (q (w 0x1aa237ac19f1bed 0xe2380c6810a62 0x1b1463b40398052 0x1c3e08884ce8e0f) (w 0x1c8e17183591a99 0x23e2392cd5b11f5 0x3b41934729992a 0x1cfe2808e0a8e67))))) (q (q (q (q (w 0x1d86394850111d9 0xedc0bc8b711005 0x23dc00388f10b62 0x27ea2d8c8ef01ea) (w 0x4f42d88663081a 0x2b6407485b710b2 0x1d8446d8e0b01ea 0xc92206c8f91bba)) (q (w 0x64407f83a3072a 0x50409e87430e6a 0x14244104325842a 0x21622d8c0ef072b) (w 0x6fc2d883251afa 0x16dc47b88ef14aa 0x236c7058ad913ea 0x23b447c800711e2))) (q (q (w 0x10341ad82e30e52 0xc9639488ed0a02 0x3c6a206ca2511f1 0x1e8c0cd880300f2) (w 0xd345238dd70a2e 0x258c15585b70856 0x279c33d86b310c2 0x23dc47c884b08da)) (q (w 0x23b42818821081a 0x103619288fb0e52 0x16c6163819704c9 0x1034705872511f1) (w 0x23e2192c8f9064a 0x1f24468440d93ea 0x3bc1c388028ec3 0x236c28488210c86)))) (q (q (q (w 0xd6c20688f70a02 0x36bc477872911da 0x1c9447c8325114a 0x2bc122440d91f2) (w 0x37c3c5820b066a 0x1e44258841065e 0x7b2057c22b034a 0x30f470385b710ca)) (q (w 0x1e2c105833505e6 0x8ac420832f01be 0x20840d2884b015e 0x103470580790a06) (w 0x1ca44768325114a 0xa7c2bb40af91f2 0x22f434886950bf6 0x82c51282770cce))) (q (q (w 0x231470341ed937a 0x19840f685b7171a 0x82c4de83350cba 0x212c09980df0f16) (w 0xcba099ca251082 0x140447d81330336 0x2bc39488ed1c16 0x23e419288a5081a)) (q (w 0x8145238aca83db 0x216409a82f5066a 0x140447d813303da 0x382c39488ed1096) (w 0x210405788f9081a 0x3892057c325114a 0xc9445280af021e 0x4ce28088fa815f)))))))) (q (q (q (q (q (q (w 0x382c05785031041 0x23e439488ed081a 0x194442089b2815f 0xc9a0f6c2ed01e2) (w 0x2bc0f686491082 0xe52057c325114a 0x7b639488ed0336 0x8ae3a28a2d1721)) (q (w 0x356c47c85031c15 0x66c410872911da 0x7b647c81ed11f6 0x120461b89dd1cb1) (w 0x23bc08980d71042 0x279c359884b19ae 0x1acc1c78aba84ef 0x2604153876a853f))) (q (q (w 0xa7c003810f071e 0x23e46ad8e0b04ee 0xa3213bc0af10e6 0x299c0e0801d1672) (w 0x1cec38d87310452 0x15ac50a83e10fa6 0x1ca447688bb11e6 0xb8c00388f103ee)) (q (w 0xb0c47c8277114a 0x76057887311ee 0x11b41a6895d0c5d 0x251c3e687410fca) (w 0x2aec1be8e550e6e 0x23dc161801d0c06 0x1ca4476800711e2 0x9dc45280af10e6)))) (q (q (q (w 0xf1200ec8f90d66 0x7466b88ef05b6 0x1c478867b0d66 0x2294057887311f2) (w 0x140446d401d84ee 0x1ae439488ed1b86 0x23bc0d988f711f2 0x2bc00e88fb10e6)) (q (w 0x9de47c8ccb0367 0x23ec394873f11d9 0x85a146c8f9003a 0x1cd43898a6715be) (w 0x23b400e8132853f 0x7b414f41338e52 0x23c4057887303ee 0xa7e47b88f9000e))) (q (q (w 0x2b7c59c83e10db9 0xa9e161802503ee 0x299c03089fb0271 0xf3c15387371566) (w 0x33c451b89710966 0x2084077829f139a 0xa3409988db0a12 0x23b40f688bb11e6)) (q (w 0x7447d835b0e52 0x1c47881f70366 0x9dc47b82e311f2 0x129a099c0af10e6) (w 0x23b428088db1c16 0x23e447d81ed0e52 0x4cc45285091042 0x1ca4476801d11f6))))) (q (q (q (q (w 0x19ec62c8124803b 0x23ec35f8cd706d6 0x23e400e80af1096 0x382c17d412591ee) (w 0x1424280899711b6 0x23e4057872911da 0x49600e81250267 0x168a099c01d0265)) (q (w 0x23ec47c801d1096 0x140c47641b38266 0x1c6c13d41ed8e52 0xc5c27681bf042e) (w 0x23b4092846d003a 0x21cc09988fb0e52 0x229447c800711e2 0xbea092c0af0366))) (q (q (w 0x7b446d8e0b01ea 0x23e400e81251042 0xbc42e4401d815e 0x49617882b4815f) (w 0x1ac2099c0ed0281 0x277c19b41b38542 0x194c2c687e683db 0xc2c18281c1038a)) (q (w 0x9ee27b832884ef 0x4624b84950021 0x250c4f687170971 0xa3628d860507c6) (w 0x27340ac80210615 0xd444040218df6 0xa7e35e8d1e82b3 0xc1a153c0110959)))) (q (q (q (w 0x1f460a42db83c2 0x1cc31842fb8832 0x32544404325810a 0x21d46ad8034864f) (w 0x220426f8881064e 0xca62708ae8806b 0xcbe35b85270555 0x3a621b5c4630c49)) (q (w 0xa8c2d24395822a 0xf8e287803887c3 0x562206c23b0319 0x56619388750d0e) (w 0x21cc4418d5d1101 0xd443881590072 0x56626c8e00806b 0x1b8c21f888f00d5))) (q (q (w 0x34c0de8003151e 0x2eb427f83fd008a 0x23e2022c46d09e6 0x3ab4486406b99b2) (w 0x218c68b8850864f 0x10fe3c484dd17ee 0x10fe21f8c951621 0xce418f849117d1)) (q (w 0xaaa253c31b113e 0x1adc68c85f51272 0x163635b88c10aef 0x241c40784dd1959) (w 0x23542e4c1950326 0x3cc077882f01c6 0x10fa312c4b51622 0x362a318c8630aee)))))) (q (q (q (q (q (w 0xd64503464985c6 0x36f4496465185c6 0x146c28c848f0cc3 0x199e46989250ca2) (w 0x199c035831f1d05 0x1ae32484b51286 0x141c1a984f7135d 0x1ac393878f1546)) (q (w 0x19241c0837f0ca2 0x151a035c92511a6 0x1e3c1a9848f0a32 0x1152247c46d0e82) (w 0xb1c40784558342 0x179a324c92d0562 0x1f0c78b859f04e6 0xd4c27b87510f76))) (q (q (w 0x27343cb83010a0e 0x19241d187430e92 0x24b4236848f128e 0x158c035891d00ba) (w 0x33c49288d30d0e 0x3cc07188d506b2 0x3bc41780291346 0x18c448386251622)) (q (w 0x1394635406b896a 0x1fcc36c883d123a 0x192431086b51a62 0x1d0c28383530746) (w 0x1cbc4e689ed0f2e 0x2974182837d0e4e 0x18c4483806b1226 0x33c46982e30c4a)))) (q (q (q (w 0xd6407980e311aa 0x12d458880ef105e 0x1982035c0291346 0x26f401a81610586) (w 0x2c441ce83a306fa 0x3ae40b04273896a 0x1ad46de83019172 0x139625a8b1110c6)) (q (w 0x145c324888b156d 0x1394496846d0a8e 0x1d243e687970cf6 0x38c46a80ef0e8e) (w 0x3cc03588b31086 0x9cc48384b51622 0x20bc1ac80e311aa 0x22cc01489a301de))) (q (q (w 0x12d458880f300d6 0x1adc2bb830084e7 0x22cc421886304e6 0x12d458880f300d6) (w 0x38c41788d50b92 0x12d458880f301de 0x1374361858c80d7 0x1ac25a8b1110c6)) (q (w 0x1bcc31f816084e7 0x1b0448183ab11aa 0x12d45888863095a 0x442248f088603) (w 0x3cfc25884970766 0x2cc03e80851522 0x58403c82c9035e 0x2c444318b1b013a))))) (q (q (q (w 0x333446a41af896a 0x2741c88185028e 0x61611388631636 0x6544178197101e) (w 0x1ac0c88273120e 0xece46488d48757 0x2cc580865b0365 0xf3c03e84b102ee)) (q (w 0x6bc1d58f3f025a 0x203c58d809d0602 0x241c0ca8197105e 0x2c44431819104e6) (w 0x24720d9c06b096a 0x12c44eb865b1bce 0xc5c1e7803505c6 0x189c0d7863f02ee))) (w 0x2c444318b1b00fa 0x3cfc07f806b096a 0x6be0d0810f1166 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1769950938648330244),(3,2040039),(5,119860593524869),(7,163),(8,117112150016204),(10,119860593524883),(11,1139543212379906212),(13,1391667816772050980),(14,1753174),(15,7261949488229886841417075192561680),(16,1032460128606800371649442119685),(18,4169401036213244305413),(20,16979255381),(21,999895335282360465),(22,16912449588),(23,67101360454354062999167028),(24,61662153550824910076723344),(26,1376296),(28,8322211925),(32,309519165886913835920691470377),(33,549694344842068487937669079092),(34,3925377624184285560240333949387320180082909188),(36,1040455773099253903),(39,104465886683271),(40,4612172462716038299684),(43,972865490508750857),(45,1000349550337257283003001471029),(46,132506655170695),(53,139104865132631),(73,136903426236500),(84,71637304380335269904613428),(87,7859020123015071555636),(88,15975159623998408925225),(91,118761551077428),(92,7674638256168252833927),(96,3099179117818564100100),(97,15827698258648691277843),(98,1121518367436087458),(99,117110606282804),(100,100067571884085),(101,274854729019061315146927759404),(102,122112945239815046994165782),(109,108313439338637),(112,10000425012),(114,14631420108),(115,117108525670534),(116,118761551192116),(118,10537312308),(120,10000310324),(122,14295408692),(123,86321663090740),(124,120411020501140),(125,117108525670452),(126,117107988668468),(130,767554863178799545422083964932),(137,454910295165706260),(140,117110270566547),(141,8523395679932774629508),(142,13577366650333441073193),(143,1040435979809603719),(144,1040450275608510599),(146,103364026327092),(148,959349742952816692),(149,76170628445260264808480821),(151,138549270642704),(153,972865490979455028),(172,1139547611097530583),(173,8191210138977971642510),(174,1157539463980785799),(175,13209345994085242626116),(176,1139536064345866327),(177,1873559574641500228),(183,103915459944500),(184,15385147569556372815908),(187,1004389038701052044),(188,118757189099572),(189,120409275211926),(192,279807395833728110513388732462),(193,1387177408398270484),(194,76473708396348117347369105),(197,594274392832034776989744398469),(199,38219686411653904398869187479395778705),(214,421967749017621098016838501415330152333316),(215,9335169480326418407511),(216,1153045214162182304),(217,139104864624673),(218,15385147569556373020724),(219,139104396026044),(220,9334975842585475784852),(221,968387732090126486),(222,14647097636781151133702),(228,1139547610224992356),(231,10773348923201055662084),(232,841887481988622120654861598757),(233,95119098552372),(236,92919806599220),(237,125905424130100),(239,95118292983860),(240,125905692565556),(241,8560320682279919001733),(242,125905155432500),(243,774711505958502453),(244,1153048513301045438),(245,1026915284316102788),(246,824253300950188182),(253,309517049491862665987245850668),(255,34155733378734739530481672),(256,1080995317645107374),(257,10847144912193109417990),(265,15385147569556373020732),(266,1032507282617245916113484423228),(267,10920981455022487576612),(268,819750800968704134),(269,13209409119247152169047),(270,1035923583082487942),(271,1035927981531652230),(273,137999179481140),(274,563012082606514193),(275,9933299847),(277,1445681871416770577),(283,67),(284,139104932839586),(285,15436669071),(289,14497276102),(298,114358941220999),(300,549710667369788644338594611334),(302,1035890043883544624),(303,126457864577158),(305,1531279404348096532),(306,4169459609947844509728),(307,29318960121565953266982929),(308,102266259734690),(310,837769598262722613),(311,108209781791927237838544937),(312,1657386792661942317),(313,1139547060267384919),(314,972894626695389236),(315,487335527000796358573901588477979243216902),(317,262472607657615617999122038813),(321,8486204891529061244949),(322,8191084038188673712276),(323,812186593374793230411278975046),(324,1067448230181314708),(326,15237519568273341603919),(327,49183504813245866964854251157456994308),(328,435612607086797223265232412327411653541908),(329,103366039732276),(330,1612345296145604655),(332,1441220607818833937),(333,1153045214363582624),(335,132506252337342),(339,972894631326482580),(340,999917878961823879),(341,140754468716706),(342,125906363392052),(345,1441182120482775072),(346,103366039601204),(349,14610384314611207356482),(350,14905446627756126642193),(354,7464738912279247243005853398540305),(358,1085469776657268881),(363,972894628239089814),(364,1126013719048093846),(365,8449455560357066211380),(366,10134519862),(367,131956429430928),(372,932349587208978577),(374,12282388532),(375,12550823988),(376,12013690932),(379,126458535805143),(380,97867541938228),(381,596749666824184091704837578804),(382,116561924366471),(383,761166616981053492),(387,846774597487591476),(388,309519165776233357734404456468),(390,103915862532148),(391,37783101282035265012547652),(392,103365100077108),(393,1153054010187808930),(394,851282595698409525),(395,139100905775156),(396,139100905906228),(402,5111684741019994156289462507708469),(403,195728371441749),(404,136905372770529),(405,34155954870293305093259286),(406,8191322751510859112615),(407,139103322169506),(412,421967749342211455522458759613479662010372),(413,132506252402833),(414,14227914836),(419,860284847150874779),(420,986392782737481878),(421,851275997957562420),(425,1585320400987480096),(426,1387177408666705956),(431,1499188),(433,11363433064927097757716),(434,4612194981816908029997),(435,136904164704447),(436,972894631594852404),(437,1657386792662171727),(438,9298019298545446846516),(439,1139514621251829812),(440,1031422181135917108),(441,124805576818740),(443,118208037281844),(444,76168673036345256067563573),(450,7969952795632591732788),(451,534854477731978015660608815121),(452,139104395567156),(453,626470506182254210363333705873),(458,7932991755690523558023),(460,18740564029510922006691848),(463,31133566489226846711226409),(466,16980582613),(467,32039855016569794759639046),(468,68916630976868549806759988),(470,72544035679071183427600541),(471,9798992004),(472,1139542110049198132),(473,1117014763915755652),(474,8560320698774942154901),(476,7859114711802325475380),(481,17181663422),(482,6247616059698610531864942471454761),(483,11953940565911115702276),(488,1153060609606262836),(489,15680241424942858838024),(490,1013396237888585780),(492,3579091736498683510792),(495,1540282755446136839),(496,8781690634857772212399),(497,5839167517),(498,31133455808773399570071559),(499,12027736550504854511622),(502,1040455772629557383),(504,117110270623796),(505,9445818456959444779153),(506,123709354033204),(507,589328980125787105439928926342),(508,16175079569),(509,14430150708),(512,1896059428286267400),(517,123615100264526885496700934),(518,8486502182437828952214),(519,15053020595190753755202),(521,123709353918621),(523,1000287590490664064107017404438),(524,8892127869733027586100),(526,1396149973305188390),(527,123708950937735),(528,3984951637365066612804),(529,972895727750635572),(533,9445872513900076630225),(538,972865490174124084),(543,139103523578070),(544,1657386792527716400),(551,7637744768020833730696),(552,1126017567943016582),(553,202326246514785),(554,8855446058464609181831),(555,140754468593854),(556,537323407446474334105320423561),(557,103915594154037),(558,8892330547110898663476),(565,15101255827),(576,9335137972723360481437),(579,15053020599039514230850),(580,13134545706772720951337),(583,8356632563193479990595822670839837),(588,1031444175261311109),(589,972878135564599441),(590,10134536324),(591,783720904035377204),(595,465557787682870943439602452862224835076100),(596,139103523020852),(607,783716505988866100),(608,12618126940854385426454),(609,6510272597),(610,14966907031),(616,9445872498501812912180),(627,2287666510258040602644),(628,1441220604396478512),(629,1842034377115516977),(630,139099228053556),(631,999912927468421255),(637,139102516387892),(638,309517049233599217014361079812),(646,720662261975318589),(649,1531279404482338836),(650,307041169597786374370585231388),(654,1116972981668618372),(655,33551602631941034418470978),(656,139103322202328),(657,1126023616599310493),(658,1040455223410811063),(665,8449613206687674122437),(676,17181712567),(678,15101255878),(680,3800421139085556629524),(682,139098758209588),(686,138554573168781),(688,15436906723),(690,11363464594521126412293),(691,1819512527802261548),(692,85771571437601),(693,34156213151733582917926950),(695,3210102794234831904775),(696,1117018613951397940),(698,77380587629365827322159252),(700,77380403112365700163018804),(701,860291444220592181),(709,1612349146651181143),(713,1139528367697477686),(714,1134987380178100348),(715,136903627808964),(716,1008892086827352149),(717,8707894651364685422644),(718,801709458786328628),(721,1139547607204642868),(724,9445872513895646904372),(726,117112082825268),(728,508967237542461457),(735,72241545478791057224630304),(736,614090803742624650714901151877),(738,15385147566804842225684),(741,208915598762037),(742,309519165997544756919495245870),(743,262463237744567271133242507268),(744,13134536697925339521029),(745,2150098843603716459575852614696964),(748,4169419078102162186310),(749,1657386792527724585),(754,13429788193594314162220),(757,77380144857964065217847501),(759,16644825292),(760,279808000370424893023302664236),(761,633898146676441616215547707565),(766,972858892499517456),(767,117110606028852),(768,9445818456959042035872),(772,1648379043718619182),(773,1648378493358686254),(775,4612194980717195272240),(777,59243416400315122732539956),(783,1080995317645164718),(785,3800421137435417001991),(787,103364630290565),(788,8707894651364148551732),(793,86321663098932),(794,76171182140318101745598517),(795,138551150108828),(797,123709756710964),(798,137999716352052),(801,1121513417485820049),(802,116009483796532),(803,77380144830929270763659426),(811,1139528367697264668),(820,279806488954918483400625586242),(825,6653363282440614524867427883622408),(828,32039855025580842439712786),(830,1139532766214004893),(834,138552828133500),(837,7231862353554427674757),(838,118211594469526),(841,124831036734132739109339158),(844,9445872508947844579485),(845,9150666055327424430270),(847,1139537163924963430),(850,1873566172046401553),(851,124258908332084),(864,118761551274131),(868,3099179116718851145732),(869,30527885972708529082277920),(870,1751958533056086060),(871,52594250618978512969801780),(872,1787965337157812228),(873,1823994134176776196),(874,1842008532686258180),(875,1013427025019642004),(876,16980517069),(877,74962256293717063541317822),(878,4169401048307872350216),(879,1445717610041311280),(880,9445849990953130721440),(882,3318031),(883,3481873),(884,3514641),(885,136905372770520),(886,14352044320389790793794),(887,1540282755446136851),(888,3252501),(889,125908578640005),(890,9445818456959444689053),(891,2287643989510319243286),(892,3318043),(894,1013428673347461256),(896,140753462059223),(897,3252517),(899,136905372737751),(901,3252519),(903,122060220809414),(906,34155881083294467783729181),(908,7674566190327676371077),(909,3547433),(910,14499618272979467206722),(911,132506655137975),(912,1783483730447679532),(913,2287643992258695634966),(917,3023157),(920,3547445),(921,100615851262004),(925,3547447),(933,3547457),(934,3252549),(936,14942340130748496445506),(940,999901932352151702),(941,3481929),(942,1481740908830965798),(944,1873566172046991377),(945,15385134050510213914643),(948,16712081621),(949,9335174029561080299694),(951,29319919505398867809271830),(954,3514709),(955,1391671665398423588),(959,3514711),(962,4611965271844411670550),(963,32040076422541273222185026),(971,3514721),(972,1139536064413335652),(974,126038486647587183983501353),(976,3416421),(977,4169401061504629309457),(978,3481957),(981,31133566489239492101455880),(983,34156213174254881468710950),(984,3481959),(987,307042983687519092713074475052),(992,1008886589873487968),(994,33551602663459632861003820),(998,3481969),(1002,1860053722890649650),(1004,9445872508950864920789),(1005,1130507972356915350),(1006,13134568224770857803817),(1007,15385039458423552778281),(1008,138548934582325),(1010,1441214007326769193),(1011,51177427936563469212387987540404125700),(1013,3800484175735572308009),(1015,15237506057473788264470),(1018,100616992293026),(1020,9224453027224081588384),(1022,9445872508401847091374),(1029,12618644919139875610694),(1034,1139543211775377565),(1036,138555176222816),(1051,132506252411087),(1052,626473226597592412882832957588),(1054,136354073264332),(1055,887309742778802308),(1058,136349911621717),(1059,309517049897767607249224171586),(1060,116558702551137),(1062,1035946675980648595),(1067,69219341984059482428383380),(1069,16912449632),(1070,307042076661112988414421516332),(1071,1441205211099373585),(1072,16980582588),(1075,3800421130838347161622),(1091,262474118076966323544475885574),(1093,1657456062095958064),(1094,7969714102104635875461),(1095,193520556818449),(1096,2535581007851886648684505389809719),(1098,136905372795105),(1099,1477236209624916038),(1101,1153054010859184288),(1103,1491011),(1104,1657386792662081577),(1110,1040449725517127830),(1111,14905478176593219559468),(1121,1441220604396478496),(1124,14899454099),(1126,824256599887724694),(1128,1657393389933207569),(1130,136349240836228),(1132,140752388317374),(1153,972863841108107399),(1159,8486430124843791212694),(1164,14942159957622517809158),(1169,1121513415740932244),(1171,15237474527328594223145),(1173,14647106643980540108804),(1177,1540287703718486098),(1178,1135023662652203037),(1179,139105000063037),(1180,136354543165644),(1181,32644797613767974040444964),(1184,4169401061503286976544),(1185,3383639),(1186,31133049903827740552118294),(1187,3383607),(1188,3416445),(1192,138003206545556),(1194,17181941996),(1195,14497276114),(1196,8892267488468502978696),(1199,3121521),(1200,981885336094474395),(1201,16980582636),(1203,123709554868360),(1204,3948067158065498464297),(1207,16845824150),(1208,11363757328498919055401),(1210,15238127624041353854998),(1211,1080980467190988897),(1213,9445818460257979302050),(1216,12282282134),(1217,12282380438),(1218,3416405),(1219,2892097),(1222,589386673542727774707744133008072867201028),(1223,12654930343813439741990),(1227,81919253839900),(1228,86321730322568),(1230,8302007724501015724182),(1231,3023207),(1233,136349441753140),(1238,1855536379099480096),(1239,262470492037476332793191841836),(1247,14648255077280829849604),(1249,9445872479810987868322),(1252,435580207154399965940830382027568541188128),(1253,136349911851093),(1254,3416373),(1255,1153060609002676412),(1256,2793781),(1258,4611965270744698748960),(1259,3800421122591674408982),(1260,11806479219254102499369),(1263,105015642783906),(1264,2213848007116409045024),(1265,117111143162004),(1266,1391659019605147668),(1267,16980582632),(1268,139104865886308),(1269,436896997912608790),(1270,3383655),(1271,2941285),(1273,1139532766213980314),(1275,140752589619408),(1276,16778911919),(1278,116558367064148),(1279,8191286718314249896081),(1280,4611965271844411719712),(1281,118759538032776),(1282,34155880916661280966967316),(1283,1445688469291941908),(1285,69218862224589580804358277),(1289,9335083949870810767524),(1290,1657386792662081584),(1291,2213848007116409012244),(1292,117661570228367),(1294,3449161),(1296,3579091732649788833800),(1297,8302034751047790207121),(1302,3449129),(1304,1035927981732978822),(1307,1387141674270367780),(1308,11990861078954968186946),(1311,508960090515554321),(1314,1396149973036736550),(1315,1139514621251829917),(1316,13134536697924198768681),(1319,1477242804748230673),(1320,8523409190731657134287),(1321,10920927384338698674214),(1324,1540282755446382662),(1326,2287666510258040471572),(1327,9445818464106941382829),(1328,140754267414711),(1329,140754200363221),(1330,138000387637410),(1332,1711436586065731629),(1333,14020088513050473570349),(1334,3514697),(1335,2695465),(1336,2951794330158475034632),(1337,120411020517526),(1341,31133566403653505653219348),(1343,720662261975376012),(1345,122113314206249756458745885),(1346,15237573608719084118071),(1347,12101573072442370629649),(1348,972894627567829125),(1349,93700975464149376611794982),(1351,14610298737421724516418),(1352,125358352932996),(1353,1121528814003601508),(1354,141303955292272),(1355,14698586269),(1356,8560320698774472466596),(1359,10920981453922841731110),(1362,508966136084504593),(1364,67404108418090684514402440),(1367,1531332180906229780),(1369,3481897),(1371,137454927200439),(1372,15973703870),(1373,140754468847806),(1374,117661570228358),(1375,837764099563708551),(1377,8560320698775009263749),(1378,140754267414718),(1379,1711436586065690677),(1380,10920927384338228887560),(1382,29319919505397767626555414),(1385,1031444175731146949),(1387,15973728443),(1388,16712007893),(1389,118757793120404),(1390,594278926303732229409510375560),(1394,16712007895),(1395,16712007905),(1396,1121528813736173784),(1397,7674732831760427630725),(1398,2582850441485029261320),(1399,3136315816840482070533),(1401,1031441426817859781),(1402,77380587593317786634698909),(1403,986391683225854100),(1404,9335119967121145446562),(1405,87970997764105),(1406,87970862522377),(1407,1153060609606852813),(1409,113260906021007),(1410,8302007728900203405472),(1411,69823657410009289765077124),(1413,4169450593402741030960),(1414,954848891298914388),(1415,139104932995279),(1416,139104865665236),(1418,140752589619357),(1420,123709488218274),(1421,9334836216703174738065),(1423,7563885732483294199953),(1424,1441205211233591313),(1428,136903694188640),(1429,72845344589573134576918664),(1430,77380144799411771631329440),(1431,9150657041529354633318),(1432,14020088513050473963580),(1436,421967749342159458715783104809592705564676),(1437,136903492862048),(1438,118757994446981),(1439,118761551708293),(1443,1391667815899611156),(1444,53171412006152339592386521243599503389),(1447,8892375605650248040624),(1449,76470978332271153312407700),(1454,77380034145969475148890263),(1455,1031443076219510932),(1456,1914091971422199856),(1464,4612194981816908152849),(1465,118757189099656),(1467,30528513261094473681895444),(1469,1008923424519667808),(1470,6936718953624775065733),(1471,1612345298226176038),(1472,1080961229026295973),(1474,6494006103054195196039),(1475,132506655170758),(1479,118759538032788),(1481,1499314),(1483,1130533264211607716),(1484,1153043562075881634),(1485,1135032458745126981),(1487,1612349146651205719),(1490,5192923331761425261497769799622866),(1491,10846928735012546469897),(1495,140754200223957),(1496,2150190453584585897409895756611588),(1497,140754468716734),(1499,111230510583050449625677872),(1500,886464203846024866999950450725),(1501,139104932995287),(1502,1441214007192395808),(1505,139102919516317),(1508,1396163717401862163),(1509,136354408882380),(1510,626473224678613055879686520864),(1511,8191210140627239051399),(1512,11437373169107428777991),(1514,13208332681418425950249),(1516,1603340847884836949),(1517,1076464776828543126),(1520,138003005079700),(1521,117112082825237),(1522,13134644792563942072388),(1524,1540287703248683030),(1526,136353871487108),(1527,139104395911375),(1529,75867696095160893629923471),(1533,136903627808916),(1538,6936818032816577216652),(1539,986376289861664908),(1540,31133566489222998084861974),(1541,76171551124778208997392574),(1542,11363649245956488470569),(1543,1153058409375604949),(1544,1153043561941565590),(1546,8892262985418631422092),(1547,16980517052),(1548,1819512527466668073),(1550,139104395968674),(1551,16624501118823952294346760),(1552,130857119236286),(1553,71939609662750368669941926),(1555,1000287590490664064107285938198),(1559,9445804950009457393862),(1560,119997989111270446650196038),(1562,3099219652963989602310),(1564,13577366650332836921392),(1566,837766848812695697),(1567,1657386791655301168),(1569,1135007168165748790),(1570,140753461821563),(1571,16980476092),(1573,8707800064226497896581),(1574,72240364842119498454966313),(1575,1607818055877165076),(1576,136905372795096),(1577,7564011834922329342097),(1578,140754468872397),(1579,140754267521199),(1582,6493974569610130817159),(1584,132506655138011),(1586,1396172513025081391),(1589,7261379967809664439706084396597314),(1590,7674638256168252850309),(1591,99143944944950097314693188),(1594,131407076188294),(1597,118757793120392),(1599,123155772317781),(1600,118209782268051),(1601,8302034751047588905101),(1602,117112082432086),(1603,15385147566807593812028),(1605,51177427936563469212387985891740778502),(1607,1153060609606951141),(1609,13208332683068834242601),(1610,2040033),(1611,31133418946813199999303688),(1612,972878136772558983),(1614,999917878962176183),(1616,3984960646214528458837),(1618,37783101322569309785456700),(1621,67103426624814250410000526),(1622,14496702599),(1623,1153054009650938018),(1624,972859992817410181),(1625,118757994430599),(1626,15089819494550180372486),(1627,118761685516436),(1630,62870636653085369849487496),(1631,1139548160047677613),(1632,14228693133),(1635,118761551454356),(1637,16712081637),(1638,720662262109577349),(1641,972895731307823254),(1643,139104932995301),(1645,1008885487810977801),(1649,3800484189481279455252),(1650,126458804142182),(1655,1126026915805282482),(1656,1387141674270367764),(1657,563012082606710825),(1660,140752589668568),(1662,140753663410351),(1663,1153043562142892182),(1664,162730472669201),(1666,549711270947254737214635131022),(1667,1657386792661942313),(1668,1396163716931960851),(1670,8301967182757513920662),(1672,1153058959735447774),(1673,1761493),(1674,72844237712862870622011528),(1681,7010614031154278482062),(1682,1657454962584330281),(1685,1648378493358686247),(1687,140753462108350),(1693,972895731106570390),(1695,36875853429412795251048468),(1696,127005875159175),(1697,92918800089233),(1698,122113314206249756794478624),(1699,972894628239016069),(1700,569517103203430547493825347719),(1702,2287666511357552099350),(1704,13208868660355175080006),(1707,136353737252998),(1708,767611684168060962188527058950),(1709,16980582616),(1710,16980582615),(1711,1477236208484007941),(1712,9335137996365948010660),(1713,1153045214564909213),(1714,8191210155471317213326),(1720,14966947936),(1721,118761551708317),(1722,14430150813),(1723,986407079945396372),(1724,1130525566757953671),(1726,118761551200403),(1729,9335178530957926088861),(1731,140751515803838),(1732,9445872495206566863053),(1734,1013431976446263453),(1735,75868876875959185482023074),(1736,1441205211233746973),(1737,972895727750643848),(1739,1135039063399170237),(1740,13208377720165559361615),(1744,16712081624),(1746,136903627808925),(1747,16712081640),(1752,100616455241875),(1754,12282380454),(1755,131957436235919),(1756,927853683961716870),(1757,87970997665813),(1758,16980517093),(1759,139103120580719),(1760,1603336999258464292),(1761,17181909205),(1762,99143871148965503710101574),(1763,446468079699696563647250194224706793029698),(1764,126035018141776923609833493),(1768,126457663250599),(1769,131951059804241),(1770,1540353673946349590),(1771,131957302001805),(1772,139104932864215),(1777,16712081623),(1778,16711950551),(1779,137454457438383),(1784,123155436830816),(1785,139104932970718),(1786,215421516141055859897210675204),(1788,1657386790648406055),(1789,74961001721437225607209108),(1790,8707908163812835491988),(1791,124808865546388),(1793,14564368470),(1797,136903760986196),(1799,1121528263174127700),(1800,136349979156614),(1803,1612345298024448007),(1805,139104932921557),(1809,51177306242105847302383458256748167174),(1812,1153060609472733367),(1814,122113314174699270299787296),(1815,1477234009930588228),(1821,116010960257179),(1822,8191327264454791561351),(1825,119687567288493311217205314),(1827,9224444015624163000482),(1830,132506655170726),(1838,1477237308465479748),(1847,972894628239032467),(1849,1657386792527724561),(1851,3136189716049103593478),(1853,1117016417277452433),(1855,13134545706773861802025),(1857,1860043277261791270),(1858,1441184869329002535),(1862,208915598770235),(1867,1387137825308483604),(1872,13208364209364596613161),(1874,1085497268072390852),(1877,1004420378876600466),(1886,17181687991),(1890,12819202210),(1894,435612606965043339685143058709363996901382),(1895,1819512527668027438),(1897,1540278906819895303),(1898,1603338098971279396),(1906,10805313564),(1907,10804756496),(1908,9445872506199065510045),(1913,6494042131851214160008),(1915,56825896815999337094086789),(1917,1008892638194090080),(1919,783720904035377307),(1922,4868370109736605151514842136494226),(1928,1387164214124494893),(1931,110628149976019908373700661),(1936,981897979001675909),(1937,92919471177863),(1940,5534635764444450693141),(1943,549700692219197857197966205078),(1944,309517049491862665986910101510),(1951,16644235396),(1957,136905304703072),(1961,75566719199019676841803926),(1962,1116979029653635204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c5758d150905 0x54c258841b082a 0xc0613082571c76 0x2cba1d5c1a10055) (w 0x2cc19582a1053a 0xf2c040892d1bfe 0x145c26285ef0db2 0x1ac58883010756)) (q (w 0x12d408380ff0366 0x9cc4838f3f00e6 0xc0604e81af0342 0x20406d80110961) (w 0x19046fe408180fe 0x58464783cf0bd2 0xb3616682d50cfe 0x11fc005801113e5))) (q (q (w 0x2f460a817302fe 0x11e463643ab8166 0xb341d58081013e 0x14f436d8974859b) (w 0x1914391848f06fa 0xcc04084b10916 0x2494469807f01b6 0x43c4598f3f01fe)) (q (w 0x206496882f120e 0x2e0406dcad71879 0x36c0b043ab90c6 0x218c1d5803d079e) (w 0x112c22684b51622 0x68404f87190166 0x5fc4f940db80e6 0x2c241871902e6)))) (q (q (q (w 0x2e0d084b10796 0x8fc11985a10c3d 0x2d820b9cb810756 0x2d242b38747057e) (w 0xc5456b87230c06 0x10bc34b836f04fe 0x24b44318173017a 0x12d458883cb007a)) (q (w 0x249446984250ea2 0x241c4f5882f09ee 0x5cc28b876e82e7 0x196c245865f0022) (w 0x20406d8abd0016 0xc04166892d08da 0x1cc1398907035e 0x1ac58888630342))) (q (q (w 0x43479f80ff0366 0x2e08788b3096a 0x19ec3fe845b0d29 0x20603c816080d7) (w 0xd403a806f11a9 0x36e15882c30166 0x2e088800b11f1 0x58620d84150909)) (q (w 0x71413b8bb11c2d 0xc2c32982e505ce 0x177427e4173860a 0x5fe4a48763158e) (w 0xcf20d7cc431145 0x161c00389310a02 0x212449a88308367 0x1c422833c8467))))) (q (q (q (q (w 0x2bfc072423f8b0e 0x1acc33d84570786 0x9de2388e7284e7 0x194166c04b0805) (w 0xc060d089fe85cf 0xd2127c24f0069 0x198c15a41db83b6 0x38417882f8856b)) (q (w 0x4960708124862b 0x4f402982b50995 0x14c12142b5822a 0xeae60b802c80a7) (w 0xeaa15ac2b50039 0x241c26988e90a02 0xeae00e82b509ae 0x241c20ac50111d1))) (q (q (w 0x2e145c083068837 0x133c02f80830cc6 0x6341f589f91d8a 0x350c0368099107a) (w 0x20bc40781b91786 0x3c0c88195032e 0x2f3202fc67b022a 0xd40c682c306fa)) (q (w 0x147a1f5cd430132 0x16c451f84f309fe 0x341c37487d08893 0x1ac404a86030156) (w 0x1a4224837d031a 0x3c8c163846d006a 0x249411b83eb101e 0x19ec496846d022a)))) (q (q (q (w 0xeac20d802d00be 0x241c26988e90a76 0x17e00e82b509ae 0x23a402f819b1089) (w 0xad426b890709a6 0x32f424f405f803a 0x2f3a08ac9590832 0x23a215ac8d51e7e)) (q (w 0x1c401a43ab8126 0xfae0fb8a7080e3 0x1364003810b1099 0x106e5d286908217) (w 0x2e3c501804f16f5 0x2092225c4df114e 0x1b5a226c81b0fd6 0x92c01a445781de))) (q (q (w 0x116e04c8f548497 0xf2060c0230181 0x14dc072447f885a 0x2e5c34b448f8a62) (w 0x133e0d28ccc898b 0x1daa272c1110d19 0x694446451f800e 0x14de35e889a8a63)) (q (w 0x46a2bbc0730d15 0x171c3e2411b801e 0x167e0038c0a8b1b 0xf922cec35b0b39) (w 0x146c1ec41fd83fa 0x32e2e380ca87b3 0x1a6a009c013005d 0xd6c2e2402f800e)))))) (q (q (q (q (q (w 0x8606a802087cb 0xeb209ac13508b1 0x11cc3d143ad8a6a 0x10e0ce804288b3) (w 0x1b3a004c00905f5 0x7140d642fb833a 0x11ce1718c26835b 0x3722133c2c104cd)) (q (w 0xbfc2ad8bd90d12 0x1ec43ad8bb9006a 0x15442b183270efa 0x2fa43bd87a11daa) (w 0xbfe1de8039091a 0xd2193c5b90069 0xb4401a42cf859e 0x7560ea803485a3))) (q (q (w 0xd20e9c1d30069 0x16d401a45518b6e 0x16ae2d580348b63 0xd22d7c5af0069) (w 0xb2c01a42d585aa 0xb2616480348597 0xd203cc0790069 0x1d401a407780ee)) (q (w 0x1be037803480eb 0xd20ecc1d90069 0x81401a423d847a 0x81e1038034840b) (w 0xd2104c2090069 0x83401a420f841e 0x75e0eb8034841b 0xd20eec1dd0069)))) (q (q (q (w 0x8d401a42418482 0x82e1058034846b 0xd2123c2470069 0x93401a4245848a) (w 0xd61248034849b 0x87210cc2210431 0x8840f5421d8442 0x79e11081e683d7)) (q (w 0x16f2124c2210b85 0x88403d45b58442 0x88631082c480f7 0x156c5bf89ef1b81) (w 0x16de5f1830a858b 0x160c2ea8be307c9 0x8622dbc5b7037e 0x1942e742198546))) (q (q (w 0x16e617680c68547 0x31422dec3271129 0xc9c6d345c3864e 0xb440eb80348b8b) (w 0xb3c03a80bc8b8f 0x82c1d745c980fe 0xe4430c802e8b9f 0x5d40b78ef68bcf)) (q (w 0x5b607b816d1d8a 0x77c31e89f9093d 0xb2c134417581ee 0xb0c0ff41df85a2) (w 0xef428687de83ff 0x1d4c13783e68a1b 0x10f46408cb51166 0x101c20181ef0096))))) (q (q (q (q (w 0x1c4c3ab87ad045a 0x1432025c1c7077a 0x10ec0a68015010a 0xd341ab87b702ce) (w 0x140427987dd09fe 0xebc02587a10fbe 0x184039806d03fe 0x7426b8907046e)) (q (w 0x69406781c7077a 0x23a408980d7105e 0xe2c49640159c06 0x2fb409b404b90c6) (w 0x99c40781a50c4e 0xef448387df069a 0x44c06b882f019e 0x19414b8886829b))) (q (q (w 0x7fc54f8a150be2 0x1f2438981c70586 0x294a0b3c357069e 0x12a137cac90546) (w 0x33c1de84f302ce 0x340440780d7105e 0x22cc1ad8931038e 0x9bc5d8891d0ba6)) (q (w 0x34c1a783570e26 0x12e08980d9124a 0x12c204846718dd 0x1d5c1de8cb50ea6) (w 0xd5c389826f1762 0x36449280d3069e 0xd3c13782e70226 0x36406983bd124a)))) (q (q (q (w 0x12e3ab87130226 0x1c4c03282cd0459 0x22842f241678eae 0x1f741f38409088a) (w 0x1cb428087a51cfe 0xef412982e50606 0x18447744297838e 0x16942d082490c72)) (q (w 0x29243ee85590baa 0x1cb428087a51262 0xa8e1de856310c6 0xa8c6068e850405) (w 0x35c41783db123a 0xf5c00187090e86 0x9bc0f786d31832 0x1ee465a8753052e))) (q (q (w 0xef40e38167037a 0x36438987c90096 0x8dc492811301a6 0x59c0898cb5090e) (w 0x8dc49283bd038e 0xff423084868007 0x1d5c0b38cb50006 0x71c1de8925046e)) (q (w 0x99c40740038226 0x44c001814d002a 0x241c70188e9077a 0x311a00ac01d09ae) (w 0x12e483892d1a4a 0x63432d823b0e1d 0x66c088853b1ea6 0x80e5038d4481af))))))) (q (q (q (q (q (q (w 0x1c411e8db1075d 0x1ad457a423d80ee 0xa5e302836a84df 0xa8e21b80330b05) (w 0xeba166c03303cd 0x8c0e742e780e2 0x334c69d890e839f 0x43424e436b8926)) (q (w 0x37441b383368717 0x1c08b8c9d0996 0xaa410e43679a76 0xccc2a8838d0d46) (w 0x45c3368ae5066a 0x66c59e42a9800e 0x44463d8053075e 0x2b92029c9070216))) (q (q (w 0xdfc0d643db8aa2 0x41c1e783ae835b 0x66c659813b0966 0x1ea204c0ef07cf) (w 0x5e4659814104ea 0x167213ac0ef0336 0x34427e4437998e 0x118c0fc843d81aa)) (q (w 0x18b42c8851102e6 0x1ac46a8860314d6 0x25244e6874113da 0xf743a387cd0e86) (w 0x7e421e830482e7 0x1644329846908c6 0x1d044f6858b0c5a 0x1d1c3e68743139a)))) (q (q (q (w 0x13040bf443d87ba 0xcdc64580ff01aa 0xd640f781f90b12 0x1d0c4e687411286) (w 0x13f20bfc6050c0e 0x19c18280d10a22 0x163c117865300ca 0x145c21e860502fe)) (q (w 0xb0c1ac83dd02e6 0x1d0c4e6874113da 0xdaa032c745145a 0x644225417f822e) (w 0xccc1e7883e86d7 0x196432d865d0b6e 0x2ef43a18065139a 0x22fc0bf88ed06d6))) (q (q (w 0x1c47f8901109e 0x241467988fd06b2 0x229c5948dc30d72 0x125c64c83ae80cb) (w 0xe3c032436b8cc6 0x1964838823114e 0x4ec09e81a100f5 0x5ca03dc3af020e)) (q (w 0x6445de8a0106fa 0x12b432d801109de 0xb0c0fb835900f6 0x31940d6821680f7) (w 0x251c55983211a12 0x7dc17187270e5a 0x35c41e7807a82e7 0x33c406784b30792))))) (q (q (q (q (w 0x241468988ed02e6 0xd6448088bf0b66 0x1c47f80651046 0x8ac14c4065920e) (w 0x7dc0bc880500f7 0x6b648282c301ea 0xdb431b821d0661 0x229c17685b91932)) (q (w 0x23fc3598b29035a 0x208c003866d1b42 0x79401e41ad81ea 0x194c545422b8546) (w 0x27b47508bd50c06 0x19ba151c1f7128e 0x1f2413b43318aa2 0x3d40bc8215100a))) (q (q (w 0x2dca13bc9050bae 0x1f24468880500f2 0xac4122436d842a 0x2a22222c1bf087b) (w 0x774561444b80ee 0x1332230c5ab0abe 0x3c41b8440d881a 0x3c40ec831086e3)) (q (w 0x3d41b584ac88cf 0x121e3958d0688d3 0x2372156c2ad08d1 0xcd456c81ef0f56) (w 0x1f0408482f5047a 0xf74030807100ee 0x92a084c00711fe 0x2f940f78905064e)))) (q (q (q (w 0x1dcc4f687a516fe 0x338c13181bf0eda 0xef407f813d019e 0x23fc01c82ff091a) (w 0xcc447e8109000e 0x2dec1058980847b 0xcc447e8109027a 0x426087823d11ba)) (q (w 0x9da105c35b06d9 0x1284594820b086e 0x4345bd420b8c42 0x170c482420b8416) (w 0x125c1d7420b8416 0x112c09e84ad00e2 0x2dfc0e684a6847b 0x250c4f6830906ca))) (q (q (w 0x1c9c52e8905128e 0x23f40c1835b064e 0x24041988b2915b2 0x229c171800711fe) (w 0x82c11e41098212 0x33c11ec33111fa 0x1c45bd41098212 0x2b62131c13b027e)) (q (w 0x82c47e82778aa2 0x644084420b84c6 0x3d411e41098416 0x1c477d41098212) (w 0x502105c13b027e 0x4346f88efb00ee 0x143c4118ee50416 0x42608488dd0072)))))) (q (q (q (q (q (w 0x82e1278a310495 0x43c0868df103ba 0x4b417f88fd0aa2 0x237400388ff01fe) (w 0x9a211ec10909be 0x277c1798337040a 0xb441274263919a 0x173a198c3270613)) (q (w 0xdb64c1898105ea 0x213c13684bf0b31 0x3412d825711ba 0x96e4f28182801b) (w 0xa4c2c28f29076e 0x1544127827904fa 0x2dfc4f78be4886f 0x3421b88fd077a))) (q (q (w 0x87c0388331120a 0xe400388ff03de 0x42426f88dd091a 0x364538257047a) (w 0x10de19382d1048d 0x2964234cc3f108d 0x29b44a187d10a16 0xb1c23884050eaa)) (q (w 0x22fc0308079100a 0x1c47f83dd1202 0x42426f88dd0072 0x20141de8b70893b) (w 0x9142a882cf11fa 0x10dc482849d0496 0x1c47f836d001a 0x42426f88dd0072)))) (q (q (q (w 0x8143fa400d847a 0x296428b815a886f 0x1c9c77d894300aa 0x208c7728183026e) (w 0x129e01c850f1e52 0xbe414981311a45 0x81c02a826905de 0x130418a87c08983)) (q (w 0x1714482849d094e 0x213c21b88a71d8a 0x237400388ff07ba 0x3411e810909be) (w 0x32840b18846894f 0xef42eb81b50c1e 0xac448288fd0ab6 0x92c12283270aa2))) (q (q (w 0x22fc18a83af00e2 0xe400388ff1202 0x129c08484df11ba 0x60c5a388fc8983) (w 0x132e1258f290aa2 0x91c1658ec50269 0x51c24e8905064e 0x132c03880790f82)) (q (w 0xe4427850f1046 0x42426f88dd091a 0x1304253800d047a 0x4d40f688a6826b) (w 0x8f4427800d094e 0xbfc73b8ce2801b 0x75c1d788fd007e 0xcd44ef82ed05ea))))) (q (q (q (q (w 0x23fc42788a7066e 0x4d60df848d000e 0x23f4181855b0035 0x74c0eb835b05c6) (w 0x2afc1d7401b837e 0x6240c681470292 0x145c0f6cec50293 0x3b94393894314b2)) (q (w 0xb8c28783031046 0x23fc1ee884f06b6 0x1e1a123c039000e 0xff40af8303884e) (w 0x1f545368a590cea 0x1e9c18e894313da 0xef46e082c50f3e 0x76c47e855b05fe))) (q (q (w 0x240445f801b048e 0x123400388ff07ba 0x42426f88dd0072 0x6e00681bf047a) (w 0x91e7948ce311f9 0x8d421b81d303ae 0x6fc00d88a7026a 0x1c47f884f001a)) (q (w 0x42426f88dd091a 0x774123400d847a 0x1c47f81bf03b2 0x42426f88dd091a) (w 0x6e0068077047a 0x11c42ac875d1cb9 0x78c402857f076e 0x93c0f782cf04fa)))) (q (q (q (w 0x24141ee85510496 0x4d600388ff0662 0x108428584f90cd1 0x240445f85d71942) (w 0xef42ad803907ba 0x8d621b824a83c7 0x8d211ec3270662 0x78c47e8551026a)) (q (w 0x23fc427823d120a 0x42426f88dd000e 0x4d600d800d00ee 0x154448281e311f9) (w 0x6c09a820b064e 0x2374006800500ee 0x1c47f810909be 0x1ed438d8a52801b))) (q (q (w 0xe7c64987eb0726 0x1ae42da401b83ee 0x1c084cdc315b2 0x57e0af84fc826b) (w 0x1e840b389ed14da 0x34c285879f0f4e 0xe473f83bd01b2 0x71c09a88dd0226)) (q (w 0x156c2b1800d1202 0x208a0f1c00711fe 0xbfc28780ff0e66 0x168c09a890911ba) (w 0x3400388ff109e 0x37d209ac1e30ac6 0xbfc28985d10a1e 0x1e844c2855b0072)))))))) (q (q (q (q (q (q (q (w 0x237211acc930f5a 0x4d445382350212 0x23fc45f856303c6 0x6b2084c00d000e) (w 0x4d626f800d04ea 0x2b64594840900c9 0x42447e84df001a 0x28dc0aa80c0835b)) (q (w 0x12841ad818300ca 0x275c0818b3b15b2 0x241409a82e302e6 0x23fc48084df0dd6) (w 0x3408488fd000e 0x3a8422382ba80cb 0x1cdc4c787b114b2 0x60c4b88b390ace))) (q (q (w 0x4d601c82e303ee 0x319452c86091d41 0x5cc4a3894313da 0x1b4c09a82e30e4e) (w 0x15bc49581010f7e 0x22fc1718aef13ae 0x1c47f83dd1202 0x192c5344135891a)) (q (w 0x1ec410b858f03a2 0x1cdc4c289491566 0xaea0f1c1f70e6a 0x2a3a11acea10c0a) (w 0x1f1c28584f9052e 0xce42ef823513da 0x1b4c38281e30642 0x12340fb83dd1256)))) (q (q (q (w 0x78e4eb81010072 0x8d61df806715d9 0x252410b8a6903a1 0x1eb4382871b130a) (w 0xbac5ea86d30f6a 0x12340f1864f0ca6 0x7dc16182350072 0x194c31141d187ba)) (q (w 0x332c48281d103fa 0x19446e848d026a 0x23fc0068901117e 0x19608488fd000e) (w 0x4d6032835f114d 0x874182804f1b75 0x644199833705c2 0x1cc44ec8bbd06fa))) (q (q (w 0x11a2027c35b0e96 0x1e043e989330a16 0x123401c8901117e 0x8bc77d8afa83a3) (w 0xe3419b81ef0422 0x64438d82c3009e 0x43c1ad874b177a 0x4d4287882303a2)) (q (w 0x1c47f88dd0072 0x229c66589050586 0x3408488fd00ca 0x137c0d682ac801b) (w 0x23f403288a7001a 0x774125400d8212 0x1960068906809f 0x42625e84430975))))) (q (q (q (q (w 0x17741aa840b081d 0xc541d741358b9a 0x6b603880770482 0xae460c85670839) (w 0x78e0378c5c83a3 0x17aa0fec03b03cd 0x297c6c742118b4e 0x2a6211ac60d169e)) (q (w 0x39430c826903ae 0x1ab446c86af0d06 0x39211ec55f001e 0x14b4072424188ea) (w 0x1dc1d742478536 0x194476427580e2 0x9f6275840e80cb 0x12fa022c4a30089))) (q (q (w 0x31d426342b983a6 0x1ab4357865b1af2 0xbae59580e4858b 0xc4e4e783750625) (w 0x6ee0dd834901c9 0x14bc3fc810f12dd 0x21404d80e4863b 0x39204dc0b90176)) (q (w 0x26c05cc47d08ee 0xc760d1831c8137 0x149c35e84d71ac5 0xa7c1e180e48663) (w 0x27c072429f8d7a 0x149c35e82aa8727 0xae615c849e873f 0x6840bd82e901c9)))) (q (q (q (w 0xc260e983088787 0xf42099c1a70265 0x7bc21e43d18cf6 0xa2c217848287fb) (w 0xa2e04180bd089e 0x9d2204c275027d 0xc42083c141020e 0x16041da84331b2e)) (q (w 0x157c2d581db0afe 0x315438080e4876b 0x2f2205cbef0d6a 0x10760ce8083059e) (w 0x16bc16582090499 0xb2e1068db4849b 0xfbc107806f0729 0x1c2c00086d0841f))) (q (q (w 0x8f62d5823c872b 0x25ec61781df0be5 0x16bc306852f15ae 0xaba1f7c6bd18c2) (w 0x8241c8809d0592 0x2f6c72342af8c32 0xcb21c6c257071a 0xcdc19986b10402)) (q (w 0xcb632e8201871a 0x133432d83d70545 0xa9410e44278992 0xa960d28c52843b) (w 0x3d4a21bcaf90d2d 0x2ef43f2819106fa 0x3dc5be8306887b 0x1a0452880e481ef)))))) (q (q (q (q (q (w 0x5bc16d44438cb6 0xf4635b83d085b7 0xb6a234c1111961 0x379a23bc6a90cba) (w 0x52c021417782ee 0x15410e40438a6a 0x43c0c687f90fb6 0x110418184ba80ab)) (q (w 0x177c32686750bb6 0xeba10ec2c314d2 0xe3c45a430380da 0x393402e821888fb) (w 0x129e1718970893b 0xdba25dc147075d 0x6de0db840b0c2a 0xf0a1cfc00f073d))) (q (q (w 0x86c55d43c3821e 0xbaa10dc9ed1286 0x2c2004c00900e6 0x84407240b186b6) (w 0x84630686bd18c2 0xe5c175c88b0d5d 0x1d41d7439786fa 0x134c0bf406f80de)) (q (w 0x5fe76787e680eb 0x48c007832d0665 0xa9607782a48247 0x2caa196c0f3075d) (w 0xe4c05d440b834a 0xb541c9c19d0816 0x11e407244bd80f2 0xb54595839308f3)))) (q (q (q (w 0x215c16684c485ab 0x1a5c0b586591982 0x8042fd8bca859b 0xcdc106851f188e) (w 0x3c13182570cf6 0x45c1318375071e 0x8344c04201801e 0xe4e5238436866f)) (q (w 0x804459853b0471 0x14ec0914201801e 0x8040d988b508fa 0xc6c091c5010942) (w 0x136408584088403 0x2c6a21bc19b0222 0x36c0f1809d1c22 0xd1a06dc00f0562))) (q (q (w 0x83c0f180d7059e 0xd343138169075e 0x83e007853b1192 0x14ec46480db09ce) (w 0x1f404181ec868f 0x1e5c02241ed801e 0x3643a28749143a 0x36c10783470736)) (q (w 0x14ec08888c903da 0x12d4224880f1dce 0x10dc49282e302aa 0x116100889f0246) (w 0x379c3ac83930375 0x14ec0cd811101ae 0x3c33d804506fa 0x11421b892c808b))))) (q (q (q (q (w 0x36e0ce82d4808b 0x20f2091c32702b1 0x1ad45f78bc30626 0x11600780450246) (w 0x117c23784bd101d 0x307436c8bca82b3 0x35d44744201801e 0xba022c045041f)) (q (w 0x357402242d58c2e 0xc4e25a8e02808b 0x19941a0807504d9 0x106c2b08c470d46) (w 0x20f456981210866 0x29cc2648d3b075e 0x2cfc33d8bed01c6 0xc4c24984ab095a))) (q (q (w 0xeba03ac8e90402 0x48624980e30242 0x114417850300e9 0x9b6773813e80eb) (w 0x123c03585fb0af5 0x258c11c88610d66 0x48c035c00f000e 0x1aa022c04500ea)) (q (w 0x344c474406b9776 0x14246ba882e80eb 0x24c4091c50111d2 0x32944894313808a) (w 0x16ac2bf4327876e 0x83e107882e8683 0xd1e007853b0189 0x8ca1c9c5510cd5)))) (q (q (q (w 0x1141898347086e 0x71c6278488808b 0xd1e07788268627 0x14ca20dc0ef1049) (w 0xc4c20d84338a72 0x2fec1db80cf068e 0x1c1ad80c50b2e 0x1f94473441b801e)) (q (w 0x237c1be87410dd6 0x8ec3f5818d084e 0x66c0888243000e 0xcf41d581af0a76) (w 0x83c705841b0466 0x1a1c280850906b6 0x2172107c045096a 0xd8c3178d070c0a))) (q (q (w 0x1d0c3a389cd0f9a 0xd64161846d177a 0x8044964363832a 0xedc18988d306c6) (w 0x24c46ba882f06b2 0x48428384f7123a 0x2cfc41784ab019e 0x124c6ba8e03190a)) (q (w 0x83c02284b511d2 0x7fc030814c8243 0x14fc25a81c70006 0x89c26783ae8007) (w 0x6940428165028e 0x186c1f0414d8222 0x20f44648cab07d2 0x98404e814d1796))))))) (q (q (q (q (q (q (w 0x157c5e181111636 0x203c0018913001e 0x24c406784a304ce 0x484281882f041e) (w 0x12a001c92d008a 0x151c1a687950f9a 0x24b4236853f1282 0x291c65f82688097)) (q (w 0x3c33d85e70eb2 0x66c088853b029b 0x14fc00181131226 0x20bc1078931008a) (w 0xe48e81210a06 0x33c25a80150275 0x79a00ac1110336 0x3a94166803b06ea))) (q (q (w 0x5448980170bd2 0x33c25089310336 0x140c417820f008a 0x44c4f440158242) (w 0x4841078931008a 0x24740018015002f 0x561c880d68007 0x128c133880f1636)) (q (w 0x20bc1078931019e 0xc02285870a06 0x32fa01dc00f0242 0x35c00a8ec5148e) (w 0x44c489800f0cf6 0x20bc10789310076 0x1142c381210a06 0x2c7c5e540038006)))) (q (q (q (w 0x133c1d788c9028e 0x203c0d28111044e 0x140c417804504ce 0xee09084a3019e) (w 0xe01d80170005 0x65436584331215 0x2fec1db834706b2 0xb0c00380c50b2e)) (q (w 0x4440c74017801e 0x13640858809034a 0x209c06784a304ce 0xee00780070a06) (w 0x8e43598aff091d 0x242c06bc00f0cf6 0x5c19e803b0226 0x246c107891f008a))) (q (q (w 0x2eba00bc003000e 0x7f42be41218d7e 0x17a464786591ac2 0xec089890b1526) (w 0x140c413869904ae 0x5c35f8121067a 0x1c1078045123e 0x228a00bc00f0006)) (q (w 0x3574475403b8126 0xc10780cf17f6 0x35746d288ea8243 0x6545028362831f) (w 0x20c43f0850709ee 0x79e0c788d7125e 0x7f600385b515b1 0x4840c7806b03cd))))) (q (q (q (q (w 0x5c001820f008a 0x6942ca8d928243 0x33c08582671022 0x3574251818f89b2) (w 0x7fe035823283cf 0x44c0f3c4a103ce 0xaa433183668403 0x341a08bc4d9022e)) (q (w 0xd3c1d085f10a8a 0x3d4c21e8e9706fa 0x196c3a087270f8e 0x255c0cd8111084e) (w 0x136408b81af0a76 0x128400388d7122a 0xb0c0f384ff09e6 0xc2a08bcd5d0402))) (q (q (w 0xd3448881c70eee 0x258c43080d70baa 0x7fc0f38117125e 0x83c02281210942) (w 0x23aa06bc0170006 0xc06b8da51776 0x10cc2cb4117841e 0x1ac4758915018a)) (q (w 0x33c18940c5801e 0x1f842cb8bfb076e 0x45c0628bbb11d6 0x5c001820f008a) (w 0x19545bb40c581ae 0x1baa08bc1c714f6 0x63c08b412189b2 0x2eec09089151736)))) (q (q (q (w 0x35c06284a103fe 0x1141078003002e 0xebc01b828a8007 0x5a40f1814700de) (w 0xdd412b819d1636 0x5e0078083059e 0xde00184d900a5 0x1162a68b051631)) (q (w 0xdc00781a709aa 0x379468988dc806f 0x143c035881880a7 0xdc0298de51046) (w 0x1f41d740378006 0x1bc0d4844f0136 0x2f404280e480a7 0x1bc0d48e7b00a6))) (q (q (w 0x1af437a80e480a7 0x112035c19f0a6e 0x241c00781a709ae 0xcba022c003006e) (w 0x143c03a406f801e 0x114417806f1262 0xe0018037120e 0xde11d825f0169)) (q (w 0x24ba022c2c91de5 0x1404470409b92ee 0x9c1e340c5923e 0x2acc3ad867281af) (w 0x5a603b8bec822f 0xc60078eff0061 0x9a20c7cc151079 0x3c532419d801e)))))) (q (q (q (q (q (w 0x79e0078a46833f 0xdba0ffc00f0695 0x3c5cc4201801e 0x97e00789c2841f) (w 0x2c1a133c00f0771 0x3c20c4269801e 0xa1600782848517 0x12fa154c00f093d)) (q (w 0x3c79742cd801e 0xc4e0078b528617 0x2c6a197c00f0901 0x3c2d4434b801e) (w 0xd8e0078646869f 0x30721b3c00f1d89 0x3c155436f801e 0xdd60078d8e8557))) (q (q (w 0xe121d0c00f1b05 0x3c22b4385801e 0xbee00782fa8757 0x205211cc00f0471) (w 0x3c08a43b9801e 0xf1e0078cae822b 0x9ba0a4c00f0291 0x3c15c426f801e)) (q (w 0x77e00781de8573 0x5d211ac00f0469 0x3c0b64175801e 0x98e007826282db) (w 0xe321f0c00f07dd 0x3c021438d801e 0x3e00781b68087 0x23a20a9cab902a5)))) (q (q (q (w 0x37c13a41b78a1e 0x235206fc13f0276 0x67209fc227099e 0xfbe02281e7180a) (w 0x113c24183250765 0x384416781ed083a 0x1ac410c8c22864b 0x135c292861707d2)) (q (w 0x1f3413842198a4e 0xece2fb836684e3 0x44429481a30819 0x215c019837887d3) (w 0xebc31a83cf0b06 0x35c20340e781ce 0x1f2c38d8a1d0462 0x2d7a06bc62d0fa6))) (q (q (w 0x17e421c423189ba 0x9ac107408f811e 0x145c28d85e7135e 0x157c1a0420f8a7e) (w 0xa3423289ac8683 0x39c1f6883c880f 0x203a073c55f0462 0x24b415882c700a6)) (q (w 0xfb636f83a280a7 0xee2206c6b51c51 0x305a1dcc6d90bde 0x1bd414f432f865e) (w 0x251214fc6bd071e 0x12220cc2e303ee 0x28e220dcde70cb2 0x18bc31682870c0a))))) (q (q (q (q (w 0x11546ab8136850f 0x9d409b441d80f2 0x17d42fb8090884f 0x8b40608cf08123) (w 0x10143af871b0e62 0x10ce08183dd03ee 0xad646486270569 0x6340c4853108b5)) (q (w 0x10e632e82d8886f 0x109a196c0e30659 0x3bc087819b0232 0x1a42378c96887b) (w 0x223c4c3885e8893 0x116e039851c88af 0xde41698b2b031d 0x11220c7c0ef180e))) (q (q (w 0xb1c50b42d3832e 0x22cc1718359032a 0x2b403186d08893 0x1b9c28381571c86) (w 0xe8c06880d50e8e 0xdbc49682c70892 0xc47c892511a6 0x11bc28b8359032a)) (q (w 0x2b6284893080c7 0xb3c1b3406380c6 0x68404c8455031a 0x1c8c788856681a3) (w 0x1d443a1892b139a 0xb8c0ca8b491c86 0x141c0abc51b0a32 0x234c48e84611226)))) (q (q (q (w 0x22cc1f188e9124a 0x64496800311f2 0x11560d08f528893 0x113c01e83cb0905) (w 0xb3c2e4807f03aa 0x1fc1b3845480ff 0x1e40d084490b0e 0x2c068832d0cf6)) (q (w 0x55428b8063101e 0x23e41f188e90a7e 0x21c05e44498006 0x20f45698a91059e) (w 0x53c0a884b1033a 0xc040c68189013a 0x21e24b80790342 0xedc06a856507fd))) (q (q (w 0x141c72184b10da2 0x1d0c3a289cd143a 0x35341ce8103096e 0x2fc24b808706fa) (w 0x344196844911aa 0x2494469892d08da 0xd640ca81550a7e 0x203c005851705c6)) (q (w 0x22cc1f188e900c6 0x145c1b7800311f2 0x13dc0a24063815a 0x1be41bf86d30042) (w 0x35146c886ef07be 0x1e443c7874b1286 0x65423685470f36 0x17bc1b7402186b2))))))))) (q (q (q (q (q (q (q (q (w 0x2fe05680878db2 0x18c01080d1925a 0x23e4459892511a6 0x85c78b40638006) (w 0x1c7442e87bd0382 0x28b43e68a150a0e 0x1d1c28483ed128e 0x1c5416187410e8a)) (q (w 0xd640ca846d177a 0xdbc056414585c6 0x146c0a280ad925a 0x249446985170a32) (w 0x18c00188f91166 0x3464a080d0829f 0xd640ca8063029e 0xb4431c824e80c7))) (q (q (w 0x98c75e8ab71e0a 0xccc17a82f30cba 0x2604102820d071e 0xf2c01e414f821e) (w 0x130c04688e901e6 0x1dc0ea814f0bde 0x236087836d04c6 0x1f344988dbf1429)) (q (w 0x2ef416187470a12 0x18c04680ad032a 0x2b600188f906b2 0x234056851701a1) (w 0x65400188f900c6 0x1ad45d9406386b2 0x20f400582e8815b 0x1d441638425101e)))) (q (q (q (w 0x24944698d450746 0xb5448e40d18336 0x1094214883d1cba 0x234c3a28a1d0a2a) (w 0x24b4236853f124a 0x53e28d85190a2e 0x1184052861d07ed 0x20f416f8313000a)) (q (w 0x6e415a82890122 0xd3449b816b1072 0x66c29f814f01a2 0xa4343851b0a32) (w 0x23e449685170cfa 0xc58880ef0cf6 0xe82052c063105e 0x2941b383910512))) (q (q (w 0x66c588867b01de 0x296031882f0006 0xe043a085051391 0x63407f8d4d0fde) (w 0x234c48e8db707ba 0x22cc0cd82e3124a 0x145c031882f125a 0xc47c851b0a32)) (q (w 0xc9a068c60306b6 0x3bc41e84b10792 0x196c0d9814f952e 0x180c068859f0c2e) (w 0x11b4031882f0d5e 0x14fc3638517125a 0x302068c93106b6 0x1e1452e80470a02))))) (q (q (q (q (w 0x3441be8a0113aa 0x18c052893106b6 0xfba023c8b305c6 0x2c00b80ef03da) (w 0x29603c819b1622 0x1fc03e80450339 0x66c6b2818d1e7e 0xeba03fc0ef00f2)) (q (w 0x167c4648be10796 0x26404f8db7107a 0x1abc54b80ef00fe 0x5f4192407f8d8e) (w 0x20c16781e30166 0x150c023408386ce 0x1b4c00c8090808f 0x24dc2b3816b1072))) (q (q (w 0x116451f834d06ae 0x66c49288d3101e 0x23e41ef86ef125a 0xc58880ef0cf6) (w 0xfba048c063105e 0x5c059c5ef010a 0x3bc0488079014a 0x22cc0cd853f1622)) (q (w 0x11c031882f0006 0x28dc48c8d448123 0x244498835b0306 0x1cc44a186ef07be) (w 0x151c3cd878f0e96 0xc47c892511a6 0x11c459892d08da 0x5c07780b2808f)))) (q (q (q (w 0x1e40cd8b11014a 0x24c403f8414802f 0x11c0cb880f002e 0xc29f8063105e) (w 0x5c03c819b0106 0x20bc0238197101e 0x1fe001853f00c6 0x5941bc82791551)) (q (w 0x2140cd80ef054a 0x1fc2f784150107 0x203c03c80171262 0x14fc0018047032e) (w 0x23e40468063105e 0x10a455240178006 0x24dc1c085d51392 0x2494469885f1642))) (q (q (w 0x146c28c867b125a 0xc47c80170096 0xf4c1108912808f 0x1d1c50e8a2d0f9a) (w 0x5c03480470e8a 0x2c09f4047925a 0x145c4648047101e 0x20bc58880ef0096)) (q (w 0xc00b88b300c6 0x203c0058184808f 0x3bc0cd8047032e 0x18c41780031622) (w 0x5340f38838808f 0x66c08787f90bce 0x3bc33d853f0a2e 0xcd421689e280ff)))))) (q (q (q (q (q (w 0x2b74042829d016a 0xb6404e845b0786 0x2c1a58119071e 0x12c0c88197101e) (w 0x19ec077804700fe 0x20bc29f80031622 0x412023c01700c6 0x2a3c1be89471256)) (q (w 0x1d042ee85df038a 0x278428c851b01a2 0x234c4a08bbd07da 0xb0c23688f9124a) (w 0x24c41ad892d002e 0x22cc1718003008e 0x1bbc01286d280ff 0x2f4425381830ace))) (q (q (w 0x1cec39880b11286 0xb8c16187d30f8e 0x60c0608a36804b 0xf7c4a389cd0646) (w 0x27643c087410e86 0x236171835b0162 0x17bc1e48be10d55 0x180c046837d072e)) (q (w 0x3bc2a18025142a 0x20bc49288d30942 0x14fc36382c300c6 0x11c4988cf31226) (w 0x23e449680171166 0x24c420a807f0006 0xe3c175407f808e 0x2ef428b87470f9a)))) (q (q (q (w 0x138a048c2c31282 0x10dc301865b029e 0x29617486af0d5a 0x105408c845b0105) (w 0xe3c08783c3014a 0x2440c88197101e 0x24c4363835b00fe 0x24b42368017008e)) (q (w 0x18c417853f0006 0x230c15e83a2802f 0x2fa4000404786b6 0x8c49580dd0922) (w 0x250c4e68183146e 0x11c3a08743128e 0x390c3a886f10e16 0x628d851906b6))) (q (q (w 0x30d2011c07901b5 0x28dc023c6ef07be 0x1e3c39889430306 0x203c00085470f36) (w 0x2a5c0ac85050046 0x20bc49288d30942 0x23e41ad801700c6 0x105a03fc4150006)) (q (w 0x129c0c18a370182 0x1d0c4a389cd17a2 0xd6c1718e2d0e82 0x24628287508107) (w 0x20c46985190a36 0xee4498807f0942 0x18c459882f002e 0x296492800311f2))))) (q (q (q (q (w 0x3fc0428a7f027d 0x66c21d89eb107a 0x13d4407809101de 0x2a5c04180a508ae) (w 0xd6c49288d30942 0x5c1dc893100fe 0xc47c8063105e 0xee449884151166)) (q (w 0x1fe00b8063105e 0x24607788c9027d 0x644039807d031d 0x5c1dc8197101e) (w 0x17ba039c063105e 0x23540488147163e 0x3bc11380731e7e 0x203c0c88063105e))) (q (q (w 0x1f603f8073832e 0x1f403fc4c311d1 0x10f403ec00311f2 0x2aa048c063105e) (w 0x1d1c0c686e7012a 0xb0422b885f0a2e 0x63a04ac06908de 0x203c1e1845b010a)) (q (w 0xe3c0878119012a 0xcbc498835b0336 0x18c417801700fa 0xc47c807f0122) (w 0x24c420a8073010b 0x203c1c783c304de 0x5c03e8085032e 0x80a00bc063105e)))) (q (q (q (w 0xb8c0ab875101aa 0x18e28d851906b2 0x1ce656832d0281 0x6c46c48e7b0909) (w 0x14bc67c407d8aae 0x23e41f188e909ba 0x21600b89070006 0x75c0f785730069)) (q (w 0xd9c5228665059e 0x63425580c906fa 0x264340849509e2 0x1d0c14c880f0172) (w 0x60c39389cd128e 0x22cc09c80cf065a 0x14bc2a786b71262 0x13743798f3f0346))) (q (q (w 0x170201ac017120e 0xf4257855d0cbe 0x3cfc23083cf03ba 0x3a34457403d8272) (w 0x30c3f6862f0da6 0xfc39787310f92 0x33c196818307ca 0x12542788143095a)) (q (w 0x153c22f80b90d02 0x72c26e852f0346 0xb8c2eb8051039a 0x234c4898225101e) (w 0xf8c474892d124a 0x21435b893111f2 0x241c4598003105e 0x39bc13a4091802e))))))) (q (q (q (q (q (q (w 0x68c37980351e7e 0xd600b890709ba 0x29609d80771e7d 0x23a404280350121) (w 0x23e4417892d07c6 0xe1c48940358006 0x39ec1ad803d101e 0x23242a7893104ea)) (q (w 0x2a5c58a852f0d6e 0x241c26e81a7125a 0xf601a80ef002e 0x7ec390892b0211) (w 0xe4246838106fe 0x29141fe84e88123 0x1d0c25283bf0122 0x75c4a389430eea))) (q (q (w 0x1c9c39789cd04d6 0x33c09381831822 0x388a058c039091a 0x250c4e68bc91da6) (w 0x13a43a08743128e 0x187a059c35b05c6 0xdf46978d87047a 0x9ac0a580530166)) (q (w 0x123467f8c11050a 0x234c29785531192 0x22cc00188f90072 0xd40d3803d11d2) (w 0x3062b18017120e 0xc1476980d31d99 0x251c4e6877f0e82 0xb8c19187350e72)))) (q (q (q (w 0x30e01c835b091a 0x361c0c5843108fd 0x3cfc0ee80c306fa 0x158c05880c101fe) (w 0x232413a81a70aa6 0x5c48388d30a5e 0x22cc00188f9124a 0x2c601a803d11d2)) (q (w 0x3b4c15d81cd0729 0x1dec0b180511cba 0x84c2eb87350eae 0x117c0588913077a) (w 0x69c49682e30aa6 0x234c297848d006a 0xd6c4928017120e 0x22cc00188f90072))) (q (q (w 0x13a2058c03d11d2 0x27344078743058e 0x33c708818302ba 0x30600b89070a96) (w 0x343462580051b71 0xd9c0ce8cc10292 0x14c059826b0256 0x30431a82850296)) (q (w 0x24b406180ff0eb2 0x152c2468b11034e 0x234c29780b11192 0x23e401c8017120e) (w 0xf447488b30006 0x2abc0474053806a 0x28c397883d0eea 0x56c0c1814902f6))))) (q (q (q (q (w 0x33c0758e11024e 0x23e401c848d034e 0x5c483852f0006 0x67413581fa8147) (w 0xe041be843b1a1a 0x23c0a440b386fe 0x6f412d40c19896 0x2354135803f0e42)) (q (w 0xedc660849906f2 0x5ec059883d0182 0x14bc464848d0eb2 0x28c31a837f0702) (w 0x152c2b1805306fa 0x23e401c892511a6 0x2c40d388b311d2 0x2c4401a8017120e))) (q (q (w 0x26fa059c003007a 0x13e415d89430f0e 0xe40c187270a16 0xb8c3118f308183) (w 0x2472061c039091a 0x10ec06080c30682 0x23e4492801711a6 0xf447488b30006)) (q (w 0x1c9c4a181088193 0xe424681830182 0x3460ee83408183 0x118c30282710e41) (w 0x2fa406181bd0efa 0x304068891d0c46 0x2cc07f8f3f0032 0xe041bf80a30c6a)))) (q (q (q (w 0xb8c2b1805306fa 0x123458881a7125a 0x241c46980b10a96 0xc47c8925002e) (w 0xd401e88e91166 0x6f449580c080a7 0x14415d8ed3039a 0x84c2eb877b02c6)) (q (w 0xb8c00b8913077a 0xe41ad848d125a 0x234c492800311f2 0x13a42ef85668147) (w 0x66422382c70c56 0x19e437f82030972 0x40449586d3074e 0x1d0c25283bf0182))) (q (q (w 0x13e44a187cd0eea 0x1c9c396872f139a 0x33c7088183007e 0x12340aa82e3002e) (w 0xc47c803906b6 0x11fa058c8d3124a 0x774064818b1906 0x4e407f8f3f0032)) (q (w 0x9d422f80b10c6a 0x69c49688c90a9e 0x241c2978b11006a 0x23a40518053002e) (w 0xd64598003007a 0x68c26e86bd0dc1 0x5c4838035007b 0x87c17e858480a7)))))) (q (q (q (q (q (w 0x16c42e381d70bda 0x60c4e885128147 0x52c14240b38072 0x33c061c52f00d6) (w 0x67405189130166 0x33f41f08ee50eb2 0xd435e852f0dea 0x143c4178017120e)) (q (w 0x14c47480391166 0x13a051c00311f2 0xbfc10f89130b62 0x28c07f8f3f021a) (w 0x14bc67e83e1123a 0x23e400b89070d7a 0xd402988e90006 0xd44648274806b))) (q (q (w 0xe4297850f105e 0x5c483805311d2 0xc7201ac00311f2 0x5c483810f066e) (w 0x1af42a4404f806a 0x13c01a8017120e 0x2734352880e806b 0x33c071818308b6)) (q (w 0x68c4b389310276 0x137449680850d6e 0x13e4598017120e 0x13c41781a705ad) (w 0x13e00b890709ba 0x304231892b0575 0x249446980cf0162 0x143c417848d15de)))) (q (q (q (w 0x22cc1718017006a 0x14e00188f90072 0x2762042c3dd07d5 0x7a408b837d0e8e) (w 0x160a051c2c30c2e 0x18d413f8485085a 0x30440518dfb0aa6 0x24742af852f1622)) (q (w 0x1844078471010a 0x20bc0d38053026e 0x5c48382c30a1e 0x249445980411226) (w 0x23e402788e90072 0x28e01a892d0006 0x1cb43f284a70121 0x185c08b87470efa))) (q (q (w 0xb0c171848d15de 0x29a048c03906b6 0x1d1a026c04d0836 0xdf435089d9022e) (w 0x28c048804d031a 0x11c4042891d0abe 0x10448988d3101e 0x184492852f0586)) (q (w 0x69c4968053026e 0x22cc01a850f105e 0x23e402788e90072 0x10600b89070006) (w 0x4dc02088c908b5 0x20bc0d3852f00a6 0x13c47480390a1e 0x5c483800311f2))))) (q (q (q (q (w 0x3cc6a34041925a 0x137402081a31e7e 0x872027c017120e 0x26343c087d30fda) (w 0x1b4c239825304a2 0xd6c2b780c101a6 0x23a4246803915de 0x10407f82c3009e)) (q (w 0x23e449288d3125a 0xb8c0018017006a 0xf448340419166 0x2472027c041002e) (w 0x117c03482c1010a 0x1ac2a9880f18c2 0x69c29786bd07f2 0xe4287882f00a7))) (q (q (w 0x22cc020804f11d2 0x241c01a800311f2 0x5844b04041802e 0x39ea027c099023e) (w 0x13c19680a71aee 0x63426e854f133a 0x106c08781a30312 0x14bc1c78055031a)) (q (w 0xd400181a3021e 0x23a40208017120e 0x1adc290807c809f 0x24e407387f880d7) (w 0x244c5af86c101f2 0x1ac4a8893119e6 0x137402781a701de 0xd400b890711d2)))) (q (q (q (w 0x2fca027c92d0082 0x1ae1c78a6103d2 0x1f60878d411c21 0xedc1178a6f149d) (w 0x1a43ed885703de 0xedc50e8a4e8123 0x20f4683808f0f96 0x24455b82d90c06)) (q (w 0x203c03584710a96 0xd24297818d0586 0x2f2035c55f071e 0x116c0f682b504f2) (w 0x51c1a4806b1cf6 0xe3c0d3852f0312 0x154496807d021e 0x1ae0d3838f0a5e))) (q (q (w 0xb8430184870609 0x4e419a85a5019e 0x6340268a191606 0x11c44ce810f071e) (w 0xc2c0358437101e 0x1540c6855f0836 0x69c087852f071e 0x20bc679891306b6)) (q (w 0x10400b890707c6 0x23e40278039125a 0xa9a026c0350006 0x7cc3f380cf0462) (w 0x8bc0e081c503f2 0x28b441b89131a02 0x1d1426e89cd0f3a 0xf8c1d188e90e86)))))))) (q (q (q (q (q (w 0xc47c892511a6 0xd640268017120e 0x64c01a82c100d2 0xfca01ac91d105e) (w 0x1af426e86011272 0xd440781b70356 0x24c44178017120e 0x1c7c020804d081a)) (q (w 0x5c483804d0082 0xd4297829e806b 0x5c4838041009a 0x846e188e2802f) (w 0xa435982390a2e 0x5c001801d046e 0xd46e18592806b 0xd600b80030d66))) (q (q (w 0xa401a8e0f1ab5 0xd600b8003003a 0x195a020cdc30125 0xa402080351b86) (w 0x5c001801d0d66 0x7201ac00300ca 0x142448f404d8006 0x156c2ec404f800e)) (q (w 0x11b4494891500c6 0x84342827707ba 0x13c00185091252 0x146c0a24021802e) (w 0xb0c4a0825d0a32 0x5c00383590042 0x1e426f80728043 0x227c0ca802080c7)))) (q (q (q (w 0x24ba010c035009a 0xd4010806b8a12 0x8428488b48043 0x112c1b64021806a) (w 0x1ce00b84df021e 0x287402a8a87025d 0x2ef428b874508fa 0xf7400380731282)) (q (w 0x140c01d804f06b2 0x8418d8035009a 0x860ca8509002e 0xbd4358838d1e09) (w 0xe3c087865d05e6 0x1aa026c5171726 0x1fc2010c0350042 0x14040008ee700c6))) (q (q (w 0x207441882330a0a 0x18413640019052 0xcac510845901fe 0x11b4119800109be) (w 0xd6c003882707ba 0xe0409a40019062 0x280408081030a36 0x275c4a0817307da)) (q (w 0x13d400082c303ee 0x209c2368829103a 0xb8c418835b000e 0x3fc02b8cf08003) (w 0xb0c4eb8173010a 0x15a442484df00c6 0x209c17180010322 0xd6c2368829000e))))) (q (q (q (q (w 0x1c02640019062 0x1c2c1618ba6809b 0x1f3454782871bf2 0x1e4c3ca8e83143a) (w 0x101c51085470f1e 0x13e1ee846d09ea 0x15a424d8cad0659 0x140426f804f0322)) (q (w 0x206c02682330a0a 0x20c440e88290002 0x84410882d104e 0xd400b80070006) (w 0x5a000c00300ca 0x60008021992a 0xd616481e704bd 0x287418f8a3f003d))) (q (q (w 0x1e4c4a189ed1d06 0x37a00fc46d0f1e 0x137c026c19b020e 0x5c00080ef009f) (w 0x15e0cd8b8e80ab 0x15d2031c0ff1245 0x1c1a384df0d66 0x1ae0008155002e)) (q (w 0x1b243698e9702fd 0x5cc2b580670c0e 0x7dc08180850202 0x11b41ee82370586) (w 0x1f1c1be821a80e7 0x145c2ea862f1616 0x218411c8963069a 0x74035846d0d66)))) (q (q (q (w 0x19402a82c3002e 0x15c45a406b8006 0xf7426f80ef0832 0x3bc0318007123e) (w 0x74000805500d6 0x15b202ac003002e 0x1754030862f088a 0x1e7c3e38955080a)) (q (w 0x302434981ef0eaa 0x7241ee846d0ab6 0x19ec3598d5b0726 0xb8c47580070d3e) (w 0xc00e80390076 0xd405e4063802e 0x223c400842b00f2 0xf044958e43003e))) (q (w 0x375c2ad84210776 0xe4c4aa87990baa 0xf74236867b0d66 0x1a7c00080630336) (w 0xec45b88e3000e 0xc00e803911d6 0x1f802e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107405365),(1,1761333),(3,2040039),(4,596752991886696865998935466036),(5,139104865149073),(6,136904230830167),(7,1139543212245573684),(8,117112150016204),(9,8191075030988949168180),(10,1080990368835952797),(11,2031669),(13,3800484190578979282985),(14,1753174),(15,72543371154873486043160616),(16,1843253),(17,1085487367500996648),(18,502277545054914069203341806468994808848425),(20,16979255381),(21,999895335282360465),(22,16912449588),(23,8855509139100526166206),(24,61662153559838706602582160),(27,69520577152638178315796614),(28,8322211925),(29,136903425425462),(30,136355616923861),(32,140754199961684),(33,986374639990218804),(34,6457081081462711713832),(35,846779399838072853249820688405),(36,1040455773099253903),(37,76473708756603098429202464),(38,118757793103912),(39,1121513415740915752),(40,4612172462716038299684),(41,74962293160146770495725609),(42,8855446078803426549813),(43,118759538008212),(45,1000349550337257283003001471029),(46,132506655170695),(47,9150431818662804111412),(50,15034138720),(55,16980386007),(56,9195020328),(57,153825244208536711461740592792292328439831),(58,16644759636),(59,9195003944),(60,9731907624),(61,37783101043313144720760849),(63,136353669718103),(64,9335079439119793856599),(65,67128549350808293604823217916252258332),(66,31133049948863736691630088),(67,16980574449),(70,20771479579183547774440259022089429020),(73,136903426236500),(74,470465577495689193893476433937),(77,1135039061720694881),(82,9150557926050313084968),(84,71637304380335269904613428),(86,139104395968702),(87,7859020123015071555636),(91,118761551077428),(92,123709689569425),(95,136355615875101),(97,1085491215791734932),(98,1135033564162474081),(99,117110606282804),(101,33551454981412405790564396),(102,122112945239815046994165782),(107,53836026013951340379049452325981986824),(112,10000425012),(114,14631420108),(116,118761551192116),(118,10537312308),(120,10000310324),(122,14295408692),(123,6936777500419930759220),(124,120411020501140),(125,117108525670452),(126,117107988668468),(131,972865490576900136),(133,16711868563),(137,454910295165706260),(138,72845455197978332723478580),(139,1052320973002253923653435858952),(141,1040453574210543748),(142,13577366650333441073193),(144,136905372770519),(145,136353871274081),(146,12617670708),(148,959349742952816692),(153,1013428673951367220),(169,8781505965279998599314),(172,74962293128621573775433768),(175,3992279861773719438201524689056181483573657604),(179,1873534831133229063),(180,1117010915222429736),(182,860273850625073204),(183,103915459944500),(184,15385147569556372815908),(185,765081100343942785382335553577),(186,932335293356351540),(187,75566386909892633819250828),(188,118757189099572),(192,279807395833728110513388732462),(206,12483674284),(207,16845750444),(214,128102298976296),(215,1135023666544517174),(217,138553968984161),(218,15385147569556373020724),(219,136353669947421),(220,9334975842585475784852),(221,7933018790483434119318),(231,10773348923201055662101),(232,122112945239815046927032358),(233,95118829191208),(236,90718635196456),(237,125905154768936),(239,132503634845736),(240,125905692565556),(242,125905155432500),(245,1026915284114505769),(246,8191075030989150494861),(253,309517049491862665987245850668),(254,1121528263913152553),(255,103915527053364),(256,139100905914420),(259,96218475716648),(260,127005338427432),(261,70126183859667699789512744),(263,2854822094867772416938012616069901038981169198),(264,1085494519159070926),(266,1032507282617245916113484423228),(268,75566387135104504782962729),(273,137999179481140),(274,563012082606514193),(277,567044849865560249573038923828),(280,1031448024021835924),(282,77380513806356338425209040),(283,67),(285,15436669071),(287,127007821365345),(288,1085491219885859020),(289,14497276102),(290,792724804889280552),(291,9445746398265492471968),(292,1117024664621449257),(293,1044926384022028328),(294,1085494515534463016),(295,1044931881580167208),(298,114358941220999),(300,549710667369788644338594611334),(306,4169459609947844509728),(307,959364588843016244),(308,8523395679932774531204),(313,139104932896958),(314,9799016488),(315,136904567332904),(317,262472607657615617999122038813),(318,279806488733480985624857493553),(321,8486204891529061244949),(323,33618195150983287096980117517763501712317815996464),(325,1085464827512627252),(326,15237519568273341603919),(327,49183504813245866964854251157456994308),(328,435612607086797223265232412327411653541908),(329,103366039732276),(330,1612345296145604655),(331,1657386792527913039),(332,1441220607818833937),(333,1153045214363582624),(337,124830815247103063887372329),(340,95669055627316),(341,17181941982),(342,1031443076219330612),(343,127005338247208),(345,1441182120482775072),(348,95668048134184),(354,9445768915713873600702),(357,127005875388456),(358,95668518756404),(361,3800466180030907883537),(365,8449410521610939695156),(366,10134519862),(371,80273543823400),(372,932349587208978577),(374,12282388532),(375,12550823988),(376,12013690932),(379,126458535805143),(380,97867541938228),(381,783712656758546484),(383,463926292795531286),(385,80274080735364),(387,846774597487591476),(388,8892375573758436868136),(390,103915862532148),(391,37783101282035265012547652),(392,103365100077108),(394,11007057972),(395,139100905775156),(396,139100905906228),(404,136905372770529),(405,34155954870293305093259286),(408,132506252402845),(412,421967749342211455522458759613479662010372),(413,132506252402833),(414,14227914836),(419,1035945022283628572),(423,1153060609606402100),(425,1585320400987480096),(426,1387177408666705956),(431,1499188),(433,9445818460806795747517),(434,4612194981816908029997),(435,1564844),(436,972894631594852404),(437,7969952822573915078788),(439,16980517086),(440,125906027847732),(441,124805576818740),(442,9261337509272361509036),(443,118208037281844),(450,972894626494054452),(451,534854477731978015660608815121),(452,139104395567156),(453,1237124),(457,140754200338472),(460,18740564029510922006691848),(463,139104395993303),(466,16980582613),(468,68916630976868549806759988),(469,15101239453),(470,8855473103704155226269),(471,9798992004),(472,1139542110049198132),(473,139104127590591),(474,76171182113334440822734888),(482,6247616059698610531864942471454761),(483,140753663287468),(488,139103321694260),(490,1013396237888585780),(492,436896997912608776),(493,136904567349288),(496,132506655137832),(497,5839167517),(499,1031443076219117716),(500,1035951623850614974),(502,4169450593402606714912),(504,117110270623796),(505,9445818456959444779153),(506,123709354033204),(509,14430150708),(512,1896059428286267400),(516,972865490509774888),(517,8892253978219175354504),(519,15053020595190753755202),(521,123709353918621),(522,136353669947489),(525,1040453574075998351),(526,41210936202298787854639184025476014120),(527,123708950937735),(528,3984951637365066612804),(529,972895727750635572),(531,720658413684670504),(537,140210792229801303155970818400089809281032),(538,972865490174124084),(540,932349588484128918),(543,139103523578070),(544,1657386792527716400),(545,9261305980225672896716),(550,564555669794773925729354981404),(552,1126017567943016582),(553,202326246514785),(555,436900844928311313),(556,508960090515537937),(557,136349240926345),(558,8892330547110898663476),(563,103363018915880),(564,972895726945312901),(565,15101255827),(571,633897239649990451178790617140),(572,1085487370991141009),(588,1031444175261311109),(590,8892371100948827127849),(596,139103523020852),(605,86322065752196),(609,6510272597),(616,9445872498501812912180),(626,14430126278),(630,139099228053556),(637,139102516387892),(657,1126023616599310493),(664,972863841242325125),(676,17181712567),(680,136904835899432),(682,139098758209588),(686,138554573168781),(688,15436906723),(693,34156213151733582917926950),(696,1117018613951397940),(698,77380587629365827322159252),(699,882795697455374469),(700,77380403112365700163018804),(710,4095636594410358423596),(713,1139528367697477686),(717,8707894651364685422644),(718,97864924168253),(726,117112082825268),(727,132506789404712),(728,132506789388328),(730,1080992019110461481),(734,136905372737576),(735,72241545478791057224630304),(738,16712081448),(741,208915598762037),(749,1657386792527724585),(755,1080990919196131503),(759,16644825292),(766,972858892499517456),(767,117110606028852),(768,9445818456959042035872),(773,1648378493358686254),(775,4612194980717195272240),(777,59243416400315122732539956),(788,8707894651364148551732),(793,86321663098932),(797,123709756710964),(798,137999716352052),(801,1121513417485820049),(802,116009483796532),(811,1139528367697264668),(834,138552828133500),(847,1139537163924963430),(851,124258908332084),(864,118761551274131),(870,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(876,16980517069),(878,4169401048307872350216),(882,3318031),(883,3481873),(885,136905372770520),(886,14352044320389790793794),(887,1540282755446136851),(889,125908578640005),(891,2287643989510319243286),(894,1013428673347461256),(897,3252517),(899,136905372737751),(908,7674566190327676371077),(909,3547433),(910,14499618272979467206722),(920,3547445),(925,3547447),(933,3547457),(934,3252549),(936,14942340130748496445506),(941,3481929),(944,1873566172046991377),(948,16712081621),(959,3514711),(971,3514721),(972,1139536064413335652),(974,126038486647587183983501353),(983,34156213174254881468710950),(998,3481969),(1004,9445872508950864920789),(1007,15385039458423552778281),(1029,12618644919139875610694),(1054,136354073264332),(1058,136349911621717),(1060,116558702551137),(1069,16912449632),(1071,1441205211099373585),(1072,16980582588),(1075,3800421130838347161622),(1096,2535581007851886648684505389809719),(1099,1477236209624916038),(1103,1491011),(1110,1040449725517127830),(1124,14899454099),(1128,1657393389933207569),(1130,136349240836228),(1153,972863841108107399),(1171,15237474527328594223145),(1173,14647106643980540108804),(1177,1540287703718486098),(1180,136354543165644),(1181,32644797613767974040444964),(1184,4169401061503286976544),(1185,3383639),(1187,3383607),(1188,3416445),(1192,138003206545556),(1194,17181941996),(1195,14497276114),(1199,3121521),(1204,3948067158065498464297),(1227,81919253839900),(1228,86321730322568),(1231,3023207),(1233,136349441753140),(1253,136349911851093),(1259,3800421122591674408982),(1267,16980582632),(1269,436896997912608790),(1270,3383655),(1275,140752589619408),(1276,16778911919),(1278,116558367064148),(1285,69218862224589580804358277),(1289,9335083949870810767524),(1294,3449161),(1297,8302034751047790207121),(1307,1387141674270367780),(1329,140754200363221),(1334,3514697),(1345,122113314206249756458745885),(1346,15237573608719084118071),(1351,14610298737421724516418),(1353,1121528814003601508),(1354,141303955292272),(1355,14698586269),(1362,508966136084504593),(1373,140754468847806),(1377,8560320698775009263749),(1378,140754267414718),(1382,29319919505397767626555414),(1385,1031444175731146949),(1387,15973728443),(1388,16712007893),(1389,118757793120404),(1394,16712007895),(1395,16712007905),(1396,1121528813736173784),(1401,1031441426817859781),(1403,986391683225854100),(1406,87970862522377),(1413,4169450593402741030960),(1414,954848891298914388),(1415,139104932995279),(1418,140752589619357),(1424,1441205211233591313),(1430,77380144799411771631329440),(1432,14020088513050473963580),(1444,53171412006152339592386521243599503389),(1454,77380034145969475148890263),(1455,1031443076219510932),(1475,132506655170758),(1487,1612349146651205719),(1497,140754468716734),(1499,111230510583050449625677872),(1501,139104932995287),(1502,1441214007192395808),(1505,139102919516317),(1512,11437373169107428777991),(1520,138003005079700),(1526,136353871487108),(1543,1153058409375604949),(1544,1153043561941565590),(1551,16624501118823952294346760),(1552,130857119236286),(1560,119997989111270446650196038),(1562,3099219652963989602310),(1564,13577366650332836921392),(1570,140753461821563),(1571,16980476092),(1574,72240364842119498454966313),(1577,7564011834922329342097),(1579,140754267521199),(1589,7261379967809664439706084396597314),(1599,123155772317781),(1603,15385147566807593812028),(1609,13208332683068834242601),(1610,2040033),(1622,14496702599),(1624,972859992817410181),(1625,118757994430599),(1627,118761685516436),(1631,1139548160047677613),(1635,118761551454356),(1637,16712081637),(1643,139104932995301),(1645,1008885487810977801),(1650,126458804142182),(1655,1126026915805282482),(1657,563012082606710825),(1663,1153043562142892182),(1666,549711270947254737214635131022),(1667,1657386792661942313),(1672,1153058959735447774),(1673,1761493),(1685,1648378493358686247),(1695,36875853429412795251048468),(1698,122113314206249756794478624),(1700,569517103203430547493825347719),(1708,767611684168060962188527058950),(1709,16980582616),(1710,16980582615),(1711,1477236208484007941),(1721,118761551708317),(1726,118761551200403),(1734,1013431976446263453),(1740,13208377720165559361615),(1744,16712081624),(1758,16980517093),(1762,99143871148965503710101574),(1763,446468079699696563647250194224706793029698),(1769,131951059804241),(1770,1540353673946349590),(1772,139104932864215),(1777,16712081623),(1778,16711950551),(1779,137454457438383),(1785,139104932970718),(1789,74961001721437225607209108),(1797,136903760986196),(1799,1121528263174127700),(1805,139104932921557),(1815,1477234009930588228),(1821,116010960257179),(1822,8191327264454791561351),(1825,119687567288493311217205314),(1838,1477237308465479748),(1853,1117016417277452433),(1862,208915598770235),(1877,1004420378876600466),(1936,981897979001675909),(1951,16644235396),(1957,136905304703072),(1961,75566719199019676841803926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf143cc83b304e5 0x5cc33d86b312aa 0x2374471803b003e 0x1c02a88eb0d3e) (w 0xc00b801d0072 0xdac37985b4803f 0xd607780070cde 0x383c0778a950ae9)) (q (w 0x400f892f11ce 0xc00b801d0072 0x114a00fc017192a 0xa5a02ac5cb12be) (w 0x13a031cd99133e 0x13e0aa8007068e 0xd52035c4df002d 0xa541c182bf039e))) (q (q (w 0xe741d18d450522 0x1d543a5873113da 0xd6c1ee8dc50ebe 0x1d3438e873d0ea2) (w 0x14642828e430e06 0x8dc2a1846d0a36 0x33c2458d3e80fb 0x12cc255867705ca)) (q (w 0xc3c1f683b704fa 0x175c2ad83dd08da 0x1f42a1835b0a0a 0x146c28c82370942) (w 0x5c027806b00aa 0x4001801d00ca 0x11c182404f803e 0x1d543988943146e)))) (q (q (q (w 0x17f2023c2e30ebe 0x55422c80ef04ea 0x7c000835b0d82 0x1ac027800300ca) (w 0xb8c03989d6809f 0x390c50e8c3080e7 0x11b45de85050e8a 0x33cc1ad83dd0a86)) (q (w 0x1f1c14686ec811f 0x11b46e282870e9e 0x1d44041409187ba 0x15c45585430a0a) (w 0x1c11b81550a32 0x176c1bf88908133 0x190c4558025011a 0x26422b84f51012))) (q (q (w 0x11b45af80e50876 0x1c1a3890b01f2 0xd6c11b84a102aa 0x240c3fd402599e6) (w 0x12b43798035075e 0x7f404782d30d82 0x3bc11b815500e6 0x740358055004a)) (q (w 0x1940278017003e 0x9600084a10006 0x3bc2508e0f0099 0xd601280170002) (w 0x27c29884bb030d 0x10cc29e8dd31206 0x4e45af806101ca 0x6c07f89110336))))) (q (q (q (q (w 0x12840aa82e313ae 0x22c2026c0ef06b6 0x246c01a804d00ae 0x19400f801d000e) (w 0x383c07780f90006 0x42508017004a 0x941d58000804b 0x5c00380c4804b)) (q (w 0xd600f80250d0e 0xd52026c00300ca 0x1b340df828d0e4e 0xafc3a7824f0dda) (w 0x2446e282b1056e 0x13d4202850500c2 0x1544451807d008e 0x8dc1ad88df0126))) (q (q (w 0x154280846d07ba 0x940008155002e 0xc00e8065003e 0xd940664047809a) (w 0x1d44171892b00b6 0xf041dd88a3151e 0x18c21084f50126 0x5c1ee846d0a02)) (q (w 0x1542ad85d7004a 0x8dc0268047003e 0x11e001801d00ca 0x40aa80730075) (w 0x7c00b8055004a 0x1404001801d006a 0xc0328047003e 0x1a1c04d89048003)))) (q (q (q (w 0x840008025003e 0x91c59680e48003 0x136c00fc6010536 0xc1461a8a368043) (w 0x15046e3402585c6 0x1d6c2828927006b 0x142401287270e5a 0x42e28016808f)) (q (w 0x1b6467282aa809b 0x435c8007123e 0x150c041404f802e 0x146428d85090ea2) (w 0xc00e8917046e 0x71c17180510bc2 0x13402088ab009e 0x1c4708a631526))) (q (q (w 0x15600b80010d72 0x33202bcd7d075d 0x6465886d301fe 0x209c1a3890300ae) (w 0x202402a86ef0a12 0x1cd43bd885f17a2 0x1443ce85e30e86 0xb8c0e3804f06b6)) (q (w 0x10453188ab1526 0x1c48b88e109be 0x1ae4001801d046e 0x6602680170002) (w 0x1b643ec8b0f01c9 0x141401a404f8d72 0xd6c02340358eb6 0x404081804f122a)))))) (q (q (q (q (q (w 0x22a448682e313ae 0xc00e83dd046e 0x137c37586b90082 0x400b804d0032) (w 0x146428d8c6a808f 0x206c2458d7280a3 0x225c02885091266 0x1e743ab877b0f5a)) (q (w 0x8dc000862106b6 0x6c00b84df07ba 0x22d2028c003003a 0x11c00d8051009e) (w 0xc00e84df0082 0x13400b80010d72 0x313405640418032 0x11e00b80011be6))) (q (q (w 0x142401280350e59 0x145c023868506b6 0x6c47183dd046e 0x1344eb81030202) (w 0x10401d801905c6 0xd6001801d002e 0x1a141ad85090049 0xd449387271b7a)) (q (w 0x275c46f81010206 0x10401d82e30036 0x400b804d0032 0x8200cc003003a) (w 0x5c00086c50346 0x86001801900ca 0xec00d86eb11bd 0xc00e800711c2)))) (q (q (q (w 0x400b85bd09c2 0xc00c80650042 0x5c66580008033 0x7426180188043) (w 0x1bac48540258006 0xd60008017000e 0xd40108b150899 0xc6c1ad80010d8a)) (q (w 0x138400e80390a1e 0x19400b8019009a 0xa0a010c003004a 0x84089801b162a) (w 0x5c362800709c2 0x94032804d0002 0x6e001801d0032 0x1c4c0a08061051d))) (q (q (w 0xa0c3ef8167034e 0x71c06780d301b2 0x19c45498113077a 0x43628237000e) (w 0x6401c835b009a 0x5c270801b003a 0x86001802500ca 0x1b1437585491151)) (q (w 0x5c270801b0002 0x6001802500ca 0x142c3ab87ad02bd 0x34c06c87df02ce) (w 0xef40e3855b12d2 0x841ee80010226 0x6401c804d06b6 0x902000c003003a))))) (q (q (q (q (w 0x8d4688400388f6 0x1af410884750a56 0x390c25b8896802f 0x6e54b80228033) (w 0x1af426e81a3003d 0x12cc57984ac803f 0x2bdc62980e48043 0x418b86968047)) (q (w 0x9418b80a8804b 0x91201ac41f0002 0xec4150857f035a 0x17bc5d986b10d1e) (w 0x80418c81db06ce 0x18f450982770002 0x3d40ed831106e6 0x137c15640418002))) (q (q (w 0x17bc0f640478002 0xc5c629816b0016 0x2e00081a101ea 0xfb41ae835104f5) (w 0x166c79f404d832a 0xd9c04e8c21031a 0x145c62383190402 0x20bc0ca81a10096)) (q (w 0x1342ea80010016 0x181c407800b105e 0x15ac03486030c0a 0x8dc1ee81f7010a) (w 0x10423682c3124a 0x15c44598dbd125a 0xc2027c00101ea 0x2c41e85f713f2)))) (q (q (q (w 0x9418b819b0372 0x433d80f5152e 0x1a9c30b80108017 0x17d41b3819d005e) (w 0x179c1008c47197e 0x19ec29f804b0a2e 0x20bc0ca80010abe 0x104027891d0016)) (q (w 0x2e1d2801d1b7a 0x254437980350709 0x137401084b3095a 0x407a800b00ca) (w 0x2e000802d1a26 0x198c4fc82db0551 0x91402c813c8023 0xf3c13c83af00e2))) (q (q (w 0xc541b482ef06f6 0xc4432282f90756 0x2c34380f509ba 0x2ba010c00103b6) (w 0x79450540258002 0x2b4c2d6402f8002 0x191454b82cd13f2 0xc600080f50c7a)) (q (w 0xc401ac509105d 0x76c689802100ca 0x11e2010c0010016 0xebc03681150816) (w 0xa2c004838b004a 0x454b819b01ea 0x2f8430c8c568013 0x2a5c0118ad303fe))))))) (q (q (q (q (q (q (w 0xbc467740418002 0x61c1d7869d1c76 0x27c07a8cb105d2 0x12e000861715ae) (w 0x13e00083fb0039 0x14603482c10109 0x2401a405588de 0x2b0a02cc055101e)) (q (w 0x88a02dc00103ca 0x16c79f88d5004a 0x17424e85a708a2 0x16448e855f170e) (w 0x19407a831b0016 0x4da02cc001096a 0x203c030802f1e7e 0x66c07a8055010a))) (q (q (w 0x1942368509105e 0x24b4161800b096a 0x307c305402f8002 0x1d343e180d71a56) (w 0x141427a8a8f0ea2 0x227c034819707b2 0x16e23682c30636 0x14f430b84770af1)) (q (w 0x16c40780410822 0x20bc0cd802f123a 0x164363892d0a12 0x1a1c250856300ca) (w 0x12d449280f50016 0x2544008402f8002 0x426e80f507ea 0x106161807a8023)))) (q (q (q (w 0x7dc0208179101d 0xf449684dd0016 0x8c441e8011105e 0x166000863b01ea) (w 0x25c69586e50f85 0x1b9c3e680ab1a0e 0x1043a381f503e2 0xa6423880690326)) (q (w 0x157438c40418586 0x27dc0258f3f0b36 0x1044078e7b013e 0x107c02c891d0abe) (w 0x24b421d8011105e 0xf40d18939107a 0xbc26e863b0462 0x1a1c07a8021009e))) (q (q (w 0x3752008c0010016 0x3d42b840218916 0x4600080111166 0x1bac008402f84ee) (w 0x40bc880c807b 0x12e1ee88668083 0x4f402080610db9 0x1541ee81f701ea)) (q (w 0x13c02580ff0002 0x42017c03d005e 0x12d40178065192a 0xf9c413402f809e) (w 0x3d464a800d0a12 0x44003800b005e 0x4426f8001009e 0xb740f28030805f))))) (q (q (q (q (w 0x2c284881b15b6 0xbc00884df01ea 0x4a416e400b8002 0x1940d1813b0282) (w 0x12d407a84df0016 0x4008802f009e 0x8b401384028017 0x9e3aa871100ce)) (q (w 0x2e00580470021 0x461d780770415 0x400584150059 0x76c2768844805f) (w 0xbc000800b11d2 0xbc000800e8063 0x784166400f91f2 0x4440cd8c1119fe))) (q (q (w 0x20bc00088f90a76 0x14fc01686c70a12 0x116c01b402f8002 0x198c40784e5115a) (w 0xd9c1838b210112 0x3940dd81e506fa 0x66c02f81b9075e 0x3b418b8bc306ee)) (q (w 0x211400088f90222 0x20ba01bc00b11d2 0x45db8503062e 0x19ec01b87470f9a) (w 0x24b4161846d005e 0x2c018800f11d2 0x3c005807e801f 0xbe01c801c801f)))) (q (q (q (w 0xb40058cd711cd 0x357401640318002 0xc401bc039003a 0x3a018c001001e) (w 0x10d41d7403d9996 0x407681a51966 0x1a1c01e809a8083 0xd3a018c00b0062)) (q (w 0x15ac3018abb0722 0xe4c1ee81f70586 0x3574359867b003a 0xb4000800b067a) (w 0xae4586403d8002 0x1c4127824b053a 0x76c2a883150022 0x3c018803d000e))) (q (q (w 0x32da023c0010016 0x2bf4042405989b2 0x66c02c801d0096 0xb0c284881f132e) (w 0x2c19e846d008e 0x40078031007a 0xc401b800e8063 0xc601885010002)) (q (w 0x72007cd5d001d 0x3c0d740378986 0x6ba007c0310016 0xc4005800f0b26) (w 0x237419488e8801f 0xc6007800b11ce 0xa4a01ec00102dd 0x417c40478002)))))) (q (q (q (q (q (w 0x16e000830680b3 0x3ea02ec0010621 0x407040618002 0x1b600080f080d7) (w 0xbb2039c00101f9 0x4186407b8002 0x1fe00082ee80fb 0x792041c00103c1)) (q (w 0x418b40898002 0x23e00089a2811b 0xd7a048c00103fd 0x410040938002) (w 0x2660008372812f 0x88a04dc00106ed 0x41c4409d8002 0x29e00083a88147))) (q (q (w 0x99a054c00101d1 0x421140ab8002 0x2be000845c815b 0x12a2058c0010551) (w 0x416640b38002 0x30600084d0817b 0x1552062c00109d9 0x427d40c98002)) (q (w 0x33e00083d4819b 0x17fa063c001018d 0x430940d18002 0x356000862881a7) (w 0xb206bc00101e9 0x431e402d8002 0x36e000864481b3 0x4a206ec00107e1)))) (q (q (q (w 0x431d40df8002 0x38e00080ec81c3 0x4a05bc001016d 0x431940138002) (w 0x3a600081b481cf 0x76a075c00105f5 0x409240ed8002 0x3c600081d881df)) (q (w 0x74a02fc00100bd 0x418a40f38002 0x3e600081ac81eb 0x4ca07dc00108cd) (w 0x415c40fd8002 0x4260008308820b 0x5d2087c0010455 0x40b641138002))) (q (q (w 0x4660008370822b 0xb6a08fc0010769 0x407b41258002 0x10e000804281ef) (w 0x241a000c00107a1 0xe400e8bbb073e 0x49e016800f0062 0x241447b8dd91259)) (q (w 0xe4016800f024e 0xf6c48341278062 0x1af4562412980ca 0x11c19f83450252) (w 0x1c412781df00fe 0x161c00780f50022 0x241a008c5b101da 0x11e00780650242))))) (q (q (q (q (w 0x38c09c85310605 0x1a41b083988243 0x20bc1be82c10326 0x149c19882c5101e) (w 0x1c1c26b86bd0676 0x30a094c1f70b0e 0x30e071804b01fe 0xfcc22f8051101d)) (q (w 0x2ba435e852f13ee 0x14427089ca80a3 0x11c094801d0186 0x4601881270022) (w 0x24b2018c55115cd 0x4600780111e96 0x3c47f8007120d 0x169c00b40478022))) (q (q (w 0x11c1948011123a 0x11e005811e802f 0x5c48d80071259 0xca445940118022) (w 0x3c00888a71162 0x5e03f819c8023 0x69c07e81690275 0x3412028c4d701c6)) (q (w 0xfa408881a30476 0x135c29382f70486 0x1bc02380c388d6 0x241c008862100a2) (w 0x43a028c8f9001e 0x3941c583cd00ee 0xe444fc85231ea6 0x26406d80d90a5e)))) (q (q (q (w 0x3b407181a7017a 0x18844e58029008e 0x14448380390022 0xa6005800f11d2) (w 0x3c1ed803100c9 0x1b423440298052 0x198c048805a8063 0xebc0448957002a)) (q (w 0x149c07181a71c7a 0x30c26b858708d6 0x3c48386210b0e 0x10424240158022) (w 0x11ac22182190a9e 0x149c26b811b000a 0x10bc6c64039834e 0x46c2af803901aa))) (q (q (w 0x38ea01cc52709ae 0x198c12c805b0686 0x255c08881a308d2 0x1403680890072) (w 0x149c00a891d0236 0x241c008862109ae 0x1647c8029001e 0x5603484710109)) (q (w 0x27c04484990aed 0x116c12a80b5075e 0x10c00980b903da 0x3fc2978015101e) (w 0x69c07182c30096 0x49421c8dfa8027 0x63402480b10122 0x2f200ac52f0abe)))))))) (q (q (q (q (q (q (q (w 0xe2c04480d91bce 0x20c05e403981c6 0xe400a83670722 0x69c009891d0a5e) (w 0x12d4008802901c6 0x4e002800f120e 0x23a400983e3105d 0xaa002c00b000a)) (q (w 0x2e130861902a6 0xebc1178cad19b5 0xb0c15181190e22 0x255c1eb865b0cc6) (w 0x7dc08584d90486 0x44002800711fe 0x3794007853b0052 0x32540324011800a))) (q (q (w 0x160088005001e 0x144538c951165 0x4da002c093001e 0x38c0cd80f105ce) (w 0x3e08880c50136 0x162008c0750039 0x172009c07301e2 0x35c00ac3af01e2)) (q (w 0x39c00a402981a2 0x1c2da8ae4802b 0xe600289128057 0x93408480170155) (w 0x41c09d40178b5e 0x4440568408808f 0x9a2024c4d70346 0x35c023405197da)))) (q (q (q (w 0x15a023c1a309ba 0x504659813b01be 0x16626e80d70346 0x3dc02d828103d5) (w 0x198c002806102d6 0x2940a0405b814e 0x1d666380c680e7 0x28410389f91a91)) (q (w 0x1c403f80f3033a 0xa4063805d021a 0x93c0198f3e80ff 0x684040841d008a) (w 0x16415882c7101e 0xce0028087019a 0x180c1db880b0961 0x27b450e8b9f1cba))) (q (q (w 0x11b43a087451286 0xe4401983a307ba 0x16ec03f834d012e 0x20bc0ca8087125a) (w 0x164066809d120e 0x128402784b5011e 0x1401680390b0e 0x32402f80148067)) (q (w 0x241a00ac0e3011a 0xbc024800f108a 0x3e016803311d2 0xf1c072853506dd) (w 0xce36c86b50146 0x11647c8123001d 0x114024c049120d 0x11c483404591f2))))) (q (q (q (q (w 0x3cfc078820a808f 0x94213404f821a 0x2ba012c19b01c6 0x203c0cb8acd0a2e) (w 0xe4412b801b02b2 0x4c2dd8a97020a 0x3fc0968f3f009e 0x38c0cd8073004a)) (q (w 0x66c03984e3000a 0xf742c384b50a7e 0xeba009c0e3008a 0x1dc038852f1192) (w 0x23a417f80ff019e 0xe400989070756 0x14240234013808a 0x6dc0078013105e))) (q (q (w 0x24c0078013105e 0x15c0968024801f 0x35c00b807700e2 0x8245ae85e68027) (w 0x41401283910c32 0xabc07540178d8e 0x9668988f88037 0x3c48e80150365)) (q (w 0x3c48e8025047e 0x247200ac8f90092 0x20ba009c00f0026 0x5a009c013017e) (w 0x14fc007891d019a 0x287471740178026 0x1b4c1a983c10f26 0x40c0ca8a831692)))) (q (q (q (w 0x11627b85070202 0x103c25b8d5f0da9 0x28743cb83530a8e 0x13dc02287450e92) (w 0x40c0ca846d0a0e 0x249448980458202 0xb846ac4047800a 0x25c01480c7007e)) (q (w 0x1e5c2a385171bce 0x1d043a4870d128e 0x13dc0ca8b490ea2 0x3c48e804713d6) (w 0x22cc283819508da 0x1424498889f124a 0x5c41780d7013a 0x4e009892d002a))) (q (q (w 0x3c00984c30679 0xd8c03a4013802a 0x183435e80030d56 0x38426e80d70b5e) (w 0x5e03c86fc8007 0x10fc40783871261 0x24b403a834d002e 0x35c26e809d0006)) (q (w 0x3c48e89130756 0x4c4838015096a 0xf8448e4003800a 0x4e0098907001e) (w 0x2344071801b101d 0x3a428787c9105e 0x12d4017892d123a 0xcf44898013002a)))))) (q (q (q (q (q (w 0xe002800f0006 0xc03d82cb1239 0x38c4cc4003801e 0x4e26f813c801f) (w 0x344c071884911b9 0x382c6ae813d005a 0x560018c95003a 0x1162009c0d70025)) (q (w 0x174060834d0a2e 0x1ab42df86aa802f 0xb1c00b80f306ce 0x11b409b81a11002) (w 0x1a14359867b032a 0x239c007881f0a12 0x12d464a800d0b8a 0x33fa00bc0030026))) (q (q (w 0x1f404b86651d56 0x5c035813110c2 0x1a1433d8d5b0d66 0x4c007881f0a12) (w 0x158400a84b5001a 0x140018c95000e 0x137c05b838a801f 0x44400e40158006)) (q (w 0x540094017801e 0x38c63f40138006 0x325400e8d5d005a 0x7426c813d0006) (w 0x3200ac00f0006 0x325400780150986 0x145c195400d8006 0x195c35980c1032a)))) (q (q (q (w 0x3c82007c4b5011a 0x4540cd83ad0226 0x14241db881f01a6 0x3c4007802d061e) (w 0xf744fe806d01f6 0x239c46e88df0ab6 0x1714003801711c2 0x3fc0098003192a)) (q (w 0x32007c005001a 0xdc032400d8222 0x3254007800d0027 0x5c43b0400d8006) (w 0x1447388df1002 0xb41a681bf0a02 0x279c07780f500ca 0x3e41d78ae515b2))) (q (q (w 0x3403b807100f2 0xe00185c5192a 0x366b980211445 0x8a007c2b30005) (w 0xd9c04a40158122 0xc0cb834d007a 0xc002805a802f 0x66c79f80170037)) (q (w 0x5c5f081768043 0x6c1e5808b0122 0x5e54b806101ca 0xd9c3a38c21022d) (w 0x6c1a6803d10be 0x183401080170a7a 0x11bc1608055123a 0x241c459801d00d2))))) (q (q (q (q (w 0x66c3b48d13101e 0x241a004c0030012 0xcc0168769006a 0xc82004c0930012) (w 0x8a432a81c30672 0x1b4c00c81d11266 0x29b43bf80271256 0x1ecc4f6873b0e36)) (q (w 0xf7408081030f6a 0x3684705804b1926 0x237c45b88e311d2 0x14001833d03ee) (w 0x2447488dd0076 0x185c30c80148013 0x239c0fe892c802b 0x2600180050012))) (q (q (w 0x7c00bcc9511d1 0x16d460740198012 0xc00280070d76 0x64473892d003b) (w 0x60402640098012 0xc022804a8033 0x1bdc0f8858c803f 0x8600182c304ca)) (q (w 0x13dc01083810031 0xd441ae804513d6 0xc00f846d0586 0x1f3404b8bb68033) (w 0x2ef428b87470bce 0x7c48e80191282 0x19ec23686210586 0x20bc0ca8003124a)))) (q (q (q (w 0x944598039019a 0xb444f8009120e 0x1c2da8e1a8033 0x24310802d0032) (w 0x660498003000a 0x151c0078505041d 0x7e1a6801a801f 0x2c2c598837d1889)) (q (w 0x65c4078015003e 0x3a34649891d001e 0x1d2c4a489ed0f2e 0x1f243e387d10336) (w 0x175c61c84f50fa6 0x244c459882f01ae 0xb0c0128509124a 0x1a1c31086c7046e))) (q (q (w 0x24483846d0032 0x1f22007c0050006 0x30e40df859d02e2 0x3c03d891301ba) (w 0x64161890708da 0x7f400180050012 0x1400180090c42 0x13d40318a8e801f)) (q (w 0x175c30780671256 0x382c47580850096 0x238c161866f13ce 0x237c19e855b116e) (w 0x1c2da88dd08da 0x24310800f11d2 0x23a401d80050006 0x1421f4007801e))))))) (q (q (q (q (w 0x32007c02d1a26 0x1dec73d812101fe 0xd345528c87101e 0x104c0d3801b076e) (w 0x137405480e10bae 0x67c358400d8006 0x180c135852f0016 0xdf41bf80cb123a)) (q (w 0xe6c649811d0882 0x6ac3a187ad0f92 0x8941b0880f042a 0x1374054800d105e) (w 0xe42eb88b301ae 0x24161800f0022 0x24c00188e9000e 0x188400e80168017))) (q (q (w 0x1e00580070012 0x140c01680b3105d 0x241c00380050a02 0x2403789308013) (w 0x24ec0e181fa8017 0x7dc3d786070c0a 0x1c00185d70ab6 0x3a3454287e2801b)) (q (w 0xb0c246855b001a 0x3600380030bae 0x24c2007c3310011 0x3c4e54011873e) (w 0x3e00380090022 0x4623584d70081 0x234423884010f95 0x90c40783d700d2)))) (q (q (q (w 0x244c1de84d70022 0x14fc000885b125a 0x2400380050006 0xc40284001801e) (w 0x89440784d70186 0x2429389130016 0x4417800f125a 0x14c47c4001800a)) (q (w 0xc00488b30002 0x106c1ba80ba8017 0x2e412b86191bce 0x232402180eb08b6) (w 0x3448e80e30a5e 0x203c0d4892511a6 0xef401785d7154a 0xc00388f91226))) (q (q (w 0x2c124892d000a 0xc00080091166 0xbc4e58093000a 0x378c000c0070002) (w 0x2401580008013 0x1c00980050006 0xc64a80008007 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h28 h32 h36 h44 h46 h52 h58 h59 h64 h76 h79 h92 h100 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,(R (R u36 Z1841 36) u52 52),Z2804⟩,⟨⟨Z286,(R Z4031 u60 60),Z286,Z286⟩,(R u85 Z1108 85),Z2057,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,(R Z1309 u28 28),(R u46 Z2341 46),Z3473⟩,⟨(R u79 Z769 79),(R u32 Z1558 32),(R Z2591 u122 122),Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3951,(R u1 Z41 1),(R u1 Z41 1)⟩,Z989,(R u101 Z1901 101),Z2859⟩,⟨⟨(R u79 Z343 79),Z4052,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1159 85),Z2117,(R u127 Z3246 127)⟩,⟨⟨(R u79 Z556 79),Z4154,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1363 u28 28) u59 59),(R u127 Z2411 127),Z3521⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2644 u123 123),Z3776⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3991,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1031,(R u37 Z1961 37),Z2903⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1199 32),(R Z2196 u59 59),Z3302⟩,⟨(R (R u76 Z617 76) u92 92),(R u85 Z1478 85),(R u46 Z2437 46),Z3614⟩,⟨Z894,(R u36 Z1728 36),(R Z2698 u100 100),Z3823⟩⟩,⟨⟨⟨Z141,(R Z4011 u60 60),Z141,Z141⟩,(R u85 Z1066 85),(R u36 Z2016 36),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z488 76),Z4117,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1235,(R u76 Z2268 76),Z3341⟩,⟨Z709,(R u32 Z1516 32),Z2537,Z3661⟩,⟨Z927,(R u36 Z1775 36),Z2770,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u37 Z1873 37),(R Z2830 u63 63)⟩,⟨⟨Z290,Z4037,Z290,Z290⟩,(R u85 Z1112 85),(R Z2063 u100 100),(R u46 Z3166 46)⟩,⟨⟨(R u76 Z541 76),Z4139,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1313 u58 58),(R u46 Z2345 46),Z3500⟩,⟨(R u79 Z773 79),(R u127 (R u79 Z1595 79) 127),Z2607,Z3753⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1011 u28 28) u52 52),(R u46 (R u37 Z1910 37) 46),(R Z2882 u52 52)⟩,⟨⟨Z353,Z4057,Z353,Z353⟩,(R u85 Z1169 85),Z2152,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u76 Z596 76),Z4158,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1367 u59 59),(R u79 Z2415 79),Z3564⟩,⟨Z818,(R u37 (R u1 Z1672 1) 37),Z2675,Z3783⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u101 Z1985 101),Z2911⟩,⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R Z2219 u123 123),Z3317⟩,⟨(R u79 Z647 79),(R u85 Z1490 85),Z2467,Z3618⟩,⟨Z899,Z1755,(R u37 (R u21 Z2719 21) 37),Z3827⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4017,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2023 36),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z495,(R Z4121 u60 60),Z495,Z495⟩,(R u57 Z1248 57),(R u46 (R u37 Z2284 37) 46),Z3397⟩,⟨(R Z721 u110 110),Z1532,Z2560,Z3668⟩,⟨Z931,Z1808,Z2790,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3916,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,(R u101 Z1889 101),Z2839⟩,⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4144,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R (R Z1336 u92 92) u122 122),(R u46 Z2349 46),Z3508⟩,⟨Z777,(R u127 (R u79 Z1599 79) 127),(R (R Z2619 u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3959,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1935 101),Z2886⟩,⟨⟨Z395,Z4061,Z395,Z395⟩,Z1182,(R (R Z2168 u110 110) u122 122),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u76 Z604 76),(R Z4165 u60 60),(R u76 Z604 76),(R u76 Z604 76)⟩,(R (R Z1389 u92 92) u123 123),(R u127 Z2420 127),Z3570⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2682,Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨Z465,Z4096,Z465,Z465⟩,Z1221,Z2252,Z3322⟩,⟨(R u79 Z657 79),(R u32 Z1503 32),(R Z2484 u110 110),Z3635⟩,⟨Z908,(R Z1760 u100 100),(R u101 (R u85 Z2745 85) 101),Z3831⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4023,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1080 21),(R u36 Z2030 36),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u76 Z499 76),Z4126,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1271 121),(R Z2325 u110 110),Z3415⟩,⟨(R u79 Z760 79),Z1544,(R (R Z2567 u52 52) u58 58),Z3710⟩,⟨Z941,(R Z1812 u100 100),Z2794,Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,Z983,(R u101 Z1894 101),(R u127 Z2850 127)⟩,⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1143 21),(R u121 Z2102 121),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u79 Z550 79),Z4149,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1340 u92 92) u122 122),Z2383,Z3514⟩,⟨(R (R Z799 u12 12) u15 15),(R u32 (R Z1627 u28 28) 32),Z2636,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1021,(R Z1957 u110 110),Z2890⟩,⟨⟨Z403,Z4082,Z403,Z403⟩,(R u32 Z1193 32),(R (R Z2191 u44 44) u59 59),(R u127 Z3295 127)⟩,⟨(R u76 Z613 76),(R Z1393 u123 123),(R u79 Z2426 79),Z3578⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1723 36),Z2691,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1061 85),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R Z1230 u96 96),(R u76 Z2259 76),Z3331⟩,⟨Z692,(R u32 Z1512 32),Z2488,Z3654⟩,⟨Z923,(R u36 Z1770 36),Z2765,Z3854⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4027,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1104 85),Z2047,(R Z3129 u63 63)⟩,⟨⟨Z503,(R Z4130 u60 60),Z503,Z503⟩,Z1282,(R u46 Z2335 46),Z3447⟩,⟨(R u79 Z765 79),(R Z1548 u96 96),Z2583,Z3716⟩,⟨Z946,(R u36 Z1822 36),Z2798,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2806⟩,⟨⟨Z287,Z4032,Z287,Z287⟩,(R u85 Z1109 85),(R Z2058 u100 100),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z532,Z4136,Z532,Z532⟩,(R (R Z1310 u28 28) u58 58),(R u46 Z2342 46),Z3491⟩,⟨(R u79 Z770 79),(R (R Z1579 u15 15) u63 63),(R Z2592 u122 122),Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3952,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u101 (R Z1904 u69 69) 101),Z2862⟩,⟨⟨(R u79 Z344 79),Z4054,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1166 85),(R u46 Z2135 46),(R u127 Z3247 127)⟩,⟨⟨(R u79 Z557 79),Z4155,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1364 u28 28) u59 59),(R u79 Z2412 79),Z3524⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2645 u123 123),Z3778⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1034,(R u37 Z1969 37),Z2906⟩,⟨⟨Z429,Z4087,Z429,Z429⟩,(R u32 Z1200 32),Z2205,Z3304⟩,⟨Z618,(R u85 Z1481 85),(R u46 Z2439 46),Z3615⟩,⟨Z896,Z1729,(R Z2699 u100 100),Z3824⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4012 u60 60),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1068 85),(R u36 Z2017 36),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z489 76),Z4118,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u57 Z1239 57),(R Z2270 u100 100),Z3352⟩,⟨Z718,Z1517,Z2541,Z3663⟩,⟨Z928,Z1782,Z2771,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u37 Z1875 37),(R Z2832 u63 63)⟩,⟨⟨Z291,Z4039,Z291,Z291⟩,Z1128,Z2064,(R u46 Z3178 46)⟩,⟨⟨(R u76 Z542 76),Z4141,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1314 u28 28) u58 58),(R u46 Z2346 46),Z3501⟩,⟨(R u79 Z774 79),(R u79 Z1596 79),(R (R Z2615 u52 52) u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3956,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1012 u52 52),(R u46 (R u37 Z1913 37) 46),(R Z2883 u64 64)⟩,⟨⟨Z378,Z4058,Z378,Z378⟩,(R u85 Z1170 85),(R (R Z2164 u110 110) u122 122),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u76 Z598 76),Z4159,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1378,(R u127 Z2416 127),Z3566⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1677 1) 37),Z2677,Z3784⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u92 92),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R Z2220 u123 123),Z3318⟩,⟨(R u79 Z648 79),Z1496,Z2478,Z3619⟩,⟨Z901,Z1756,(R u37 (R u21 Z2720 21) 37),Z3828⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4018,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1076,Z2025,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z496 76),Z4122,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u57 Z1251 57),(R u37 Z2290 37),Z3399⟩,⟨(R Z723 u110 110),Z1533,(R (R Z2562 u52 52) u58 58),Z3670⟩,⟨Z932,Z1809,Z2791,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,(R u101 Z1890 101),(R u127 Z2840 127)⟩,⟨⟨(R Z298 u69 69),Z4043,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R Z3206 u122 122)⟩,⟨⟨(R u76 Z546 76),(R Z4145 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,(R (R Z1337 u92 92) u122 122),(R u46 Z2353 46),Z3509⟩,⟨(R u32 Z791 32),(R u32 Z1608 32),Z2626,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u101 Z1937 101),Z2887⟩,⟨⟨Z400,(R Z4062 u60 60),Z400,Z400⟩,(R u32 Z1187 32),(R (R Z2169 u110 110) u122 122),(R u127 Z3291 127)⟩,⟨(R u76 Z606 76),(R (R Z1390 u92 92) u123 123),(R u79 Z2421 79),Z3572⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2684,Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨Z469,(R Z4097 u60 60),Z469,Z469⟩,Z1224,(R u76 Z2253 76),Z3325⟩,⟨(R Z669 u69 69),(R u32 Z1504 32),(R Z2485 u110 110),Z3651⟩,⟨Z920,(R Z1761 u100 100),(R u101 (R u85 Z2746 85) 101),Z3832⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4024,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1083 21),Z2031,Z3105⟩,⟨⟨(R u76 Z500 76),Z4127,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u121 Z1274 121),(R u46 Z2330 46),Z3418⟩,⟨(R u79 Z761 79),Z1545,Z2570,Z3712⟩,⟨Z943,(R Z1813 u100 100),Z2795,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,Z984,(R u101 Z1895 101),Z2851⟩,⟨⟨Z333,(R Z4047 u60 60),Z333,Z333⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u127 Z3239 127)⟩,⟨⟨(R u79 Z551 79),Z4150,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1341,Z2387,Z3515⟩,⟨(R u79 (R u76 Z804 76) 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2639,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3985,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,Z1958,Z2894⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,Z1195,(R (R Z2193 u44 44) u59 59),(R u127 Z3296 127)⟩,⟨(R (R u76 Z614 76) u92 92),(R u21 Z1449 21),(R u127 (R u79 Z2427 79) 127),Z3579⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),(R Z2694 u100 100),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨(R Z480 u12 12),Z4114,(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1232 u96 96),Z2261,Z3335⟩,⟨Z698,(R u32 Z1513 32),(R u57 Z2490 57),Z3656⟩,⟨Z924,(R u36 Z1771 36),Z2766,Z3861⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4028,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1105 85),Z2051,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,Z1288,(R u46 Z2336 46),Z3452⟩,⟨(R u79 Z766 79),(R Z1550 u96 96),Z2586,Z3718⟩,⟨Z954,(R u36 Z1825 36),Z2799,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2812⟩,⟨⟨Z288,Z4034,Z288,Z288⟩,(R u85 Z1110 85),(R Z2060 u100 100),(R u121 Z3150 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4137,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2343 46),Z3495⟩,⟨(R u79 Z771 79),(R u79 Z1591 79),(R Z2593 u122 122),Z3749⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3953,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,Z1905,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4055,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),(R (R Z2141 u44 44) u58 58),(R u127 Z3251 127)⟩,⟨⟨Z558,(R Z4156 u60 60),Z558,Z558⟩,(R (R Z1365 u28 28) u59 59),Z2413,Z3525⟩,⟨(R u76 Z814 76),Z1659,(R Z2646 u123 123),Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3995,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1036 u92 92),(R u37 Z1970 37),Z2907⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,Z2214,Z3307⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1482 85),(R u46 Z2450 46),Z3616⟩,⟨Z897,Z1732,(R u37 (R u21 Z2710 21) 37),Z3825⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4013,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1069 85),Z2019,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z491,Z4119,Z491,Z491⟩,(R u57 Z1242 57),Z2276,Z3388⟩,⟨(R Z719 u110 110),Z1518,Z2548,Z3665⟩,⟨Z929,Z1785,Z2777,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u37 Z1879 37),(R u127 Z2837 127)⟩,⟨⟨Z292,Z4040,Z292,Z292⟩,Z1129,(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4142,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1320,(R u46 Z2347 46),Z3505⟩,⟨(R u79 Z775 79),(R u127 Z1597 127),(R (R Z2616 u52 52) u59 59),Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3957,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z379,Z4059,Z379,Z379⟩,(R u85 Z1171 85),(R (R Z2166 u110 110) u122 122),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u76 Z600 76),(R Z4162 u60 60),(R u76 Z600 76),(R u76 Z600 76)⟩,Z1381,(R u79 Z2417 79),Z3568⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),Z2678,Z3786⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3999,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1040 u92 92),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,Z1218,(R Z2221 u123 123),Z3319⟩,⟨Z651,Z1500,(R Z2482 u110 110),Z3620⟩,⟨Z903,Z1757,(R u101 (R u85 Z2736 85) 101),Z3829⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4020,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1077 21),(R u36 Z2028 36),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z497 76),Z4124,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1265 121),(R u101 Z2313 101),Z3408⟩,⟨(R u79 Z756 79),Z1536,(R (R Z2563 u52 52) u58 58),Z3707⟩,⟨Z934,Z1810,Z2792,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R u101 Z1891 101),(R u127 Z2841 127)⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u76 Z547 76),Z4146,(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z1338 u92 92) u122 122),(R u46 Z2354 46),Z3510⟩,⟨(R u32 Z793 32),(R u32 Z1609 32),Z2627,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u101 Z1938 101),Z2888⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,Z1189,Z2170,(R u127 Z3292 127)⟩,⟨(R u76 Z609 76),(R (R Z1391 u92 92) u123 123),(R u127 (R u79 Z2424 79) 127),Z3574⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2686,Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨Z476,(R Z4098 u60 60),Z476,Z476⟩,Z1227,Z2255,Z3327⟩,⟨Z671,Z1507,Z2486,Z3652⟩,⟨Z921,(R Z1762 u100 100),Z2753,Z3833⟩⟩,⟨⟨⟨Z179,Z4025,Z179,Z179⟩,(R u21 Z1085 21),Z2045,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z501 76),Z4128,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u121 Z1277 121),(R u46 Z2332 46),Z3420⟩,⟨(R u79 Z762 79),Z1546,Z2579,Z3713⟩,⟨Z944,(R Z1814 u100 100),Z2796,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,(R u101 Z1896 101),(R u127 Z2852 127)⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1156 85),(R u121 Z2109 121),(R u127 Z3241 127)⟩,⟨⟨Z554,(R Z4151 u60 60),Z554,Z554⟩,Z1355,(R (R Z2406 u15 15) u63 63),Z3517⟩,⟨(R u79 Z805 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2641 u123 123),Z3774⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,Z1025,(R u37 Z1959 37),Z2896⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,(R u32 Z1196 32),(R (R Z2194 u44 44) u59 59),(R u127 Z3298 127)⟩,⟨(R (R u76 Z615 76) u92 92),(R u21 Z1456 21),(R u127 (R u79 Z2428 79) 127),Z3608⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1726 36),(R Z2696 u100 100),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),Z2009,(R u121 Z2941 121)⟩,⟨⟨(R Z481 u12 12),Z4115,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1233 u96 96),(R u76 Z2262 76),Z3337⟩,⟨Z702,(R u32 Z1514 32),Z2511,Z3658⟩,⟨Z925,(R u36 Z1773 36),Z2767,Z3866⟩⟩,⟨⟨⟨Z284,Z4029,Z284,Z284⟩,(R u85 Z1106 85),Z2052,(R u121 Z3137 121)⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,Z1296,(R u46 Z2339 46),Z3470⟩,⟨(R u79 Z767 79),Z1553,(R Z2588 u122 122),Z3721⟩,⟨Z956,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2802,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2813⟩,⟨⟨Z289,Z4036,Z289,Z289⟩,(R u85 Z1111 85),(R Z2062 u100 100),Z3158⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4138 u60 60),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R Z1312 u28 28) u58 58),(R u46 Z2344 46),Z3496⟩,⟨(R u79 Z772 79),(R u127 Z1592 127),Z2594,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3954,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1010 u28 28),(R u46 (R u37 Z1907 37) 46),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4056,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2147,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z595 76),(R Z4157 u60 60),(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R Z1366 u28 28) u59 59),(R u127 Z2414 127),Z3563⟩,⟨(R u76 Z816 76),(R u37 (R u1 Z1666 1) 37),Z2674,Z3782⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u92 92),(R u37 Z1972 37),Z2910⟩,⟨⟨(R u65 Z441 65),Z4089,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1202 32),(R Z2217 u123 123),(R Z3316 u96 96)⟩,⟨(R u79 Z645 79),(R u85 Z1487 85),(R (R Z2460 u44 44) u64 64),Z3617⟩,⟨Z898,Z1737,(R u37 (R u21 Z2716 21) 37),Z3826⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4014,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1073 85),(R u36 Z2022 36),Z3095⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,(R u57 Z1245 57),(R u46 (R u37 Z2278 37) 46),Z3395⟩,⟨(R Z720 u110 110),Z1519,Z2551,Z3666⟩,⟨Z930,Z1791,Z2778,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3915 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨⟨Z293,Z4041,Z293,Z293⟩,(R u21 Z1130 21),(R u57 Z2076 57),Z3199⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4143,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1331,(R u46 Z2348 46),Z3506⟩,⟨(R u79 Z776 79),(R u127 (R u79 Z1598 79) 127),(R (R Z2618 u52 52) u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3958 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z380,Z4060,Z380,Z380⟩,Z1180,(R Z2167 u122 122),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u76 Z602 76),Z4163,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1384,(R u127 (R u79 Z2418 79) 127),Z3569⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2680,Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u92 92),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,Z1220,(R Z2222 u123 123),Z3321⟩,⟨(R u79 Z656 79),(R u32 Z1501 32),(R Z2483 u110 110),Z3632⟩,⟨Z906,Z1758,(R u101 (R u85 Z2742 85) 101),Z3830⟩⟩,⟨⟨⟨Z173,Z4021,Z173,Z173⟩,(R u21 Z1078 21),(R u36 Z2029 36),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z498 76),Z4125,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3412⟩,⟨(R u79 Z757 79),Z1543,(R (R Z2565 u52 52) u58 58),Z3708⟩,⟨Z936,Z1811,Z2793,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R u101 Z1892 101),(R u127 Z2849 127)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4045,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u76 Z548 76),Z4148,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1339 u122 122),Z2382,Z3512⟩,⟨(R u32 Z797 32),(R u32 Z1614 32),Z2630,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,(R u101 Z1941 101),Z2889⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,(R u32 Z1191 32),Z2188,(R u127 Z3293 127)⟩,⟨(R (R u76 Z612 76) u92 92),(R (R Z1392 u92 92) u123 123),(R u127 Z2425 127),Z3577⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2688,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R Z1229 u96 96),(R u76 Z2256 76),Z3328⟩,⟨(R u46 Z689 46),(R u32 Z1511 32),(R Z2487 u110 110),Z3653⟩,⟨Z922,Z1765,Z2764,Z3835⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4026,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1103 85),Z2046,(R u57 Z3112 57)⟩,⟨⟨Z502,Z4129,Z502,Z502⟩,(R u121 Z1280 121),(R u46 Z2333 46),Z3424⟩,⟨(R u79 Z763 79),(R Z1547 u96 96),Z2580,Z3715⟩,⟨Z945,(R Z1815 u100 100),Z2797,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z988,(R u101 Z1898 101),Z2855⟩,⟨⟨(R u79 Z335 79),Z4051,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1157 85),Z2112,(R u127 Z3245 127)⟩,⟨⟨(R u79 Z555 79),Z4152,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1358,(R (R Z2408 u15 15) u63 63),Z3519⟩,⟨(R u79 Z807 79),(R (R u32 Z1630 32) u64 64),(R Z2642 u123 123),Z3775⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,Z1028,(R u37 Z1960 37),Z2897⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,(R u32 Z1197 32),(R (R Z2195 u44 44) u59 59),Z3301⟩,⟨(R (R u76 Z616 76) u92 92),(R u85 Z1475 85),Z2435,Z3613⟩,⟨Z883,(R u36 Z1727 36),(R Z2697 u100 100),Z3821⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,(R u85 Z1065 85),Z2011,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z486 76),Z4116,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1234 u96 96),(R u76 Z2265 76),Z3339⟩,⟨Z705,(R u32 Z1515 32),(R u121 Z2516 121),Z3660⟩,⟨Z926,(R u36 Z1774 36),Z2768,Z3868⟩⟩,⟨⟨⟨Z285,Z4030,Z285,Z285⟩,(R u85 Z1107 85),Z2053,(R u121 Z3138 121)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,Z1305,(R u46 Z2340 46),Z3471⟩,⟨(R u79 Z768 79),(R u32 Z1554 32),(R Z2589 u122 122),Z3722⟩,⟨Z957,(R (R u36 Z1840 36) u44 44),Z2803,Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
