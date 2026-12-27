import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136354743648356) (lf 155655) (lf 155655)) (lf 12819243183) (lf 136354476007636) (lf 1153061708313116862)) (node (lf 11745239183) (lf 12550824091) (lf 123710025195735) (lf 3244331)) (node (lf 18790645768) (lf 47834057990151) (lf 131407277777095) (lf 3211615)) (node (lf 810742502202318980) (lf 663631) (lf 1666398938913718322) (lf 3539327))) (node (node (lf 10000375941) (lf 401453) (lf 68725987057755) (lf 3260675)) (node (lf 1204243) (lf 68723570810925) (lf 1843297) (lf 3350935)) (node (lf 121508719730843) (lf 180324605132808) (lf 136355080077480) (lf 3424613)) (node (lf 1333091880732508196) (lf 6107619411) (lf 140754200363224) (lf 125354795368476))) (node (node (lf 11208417415) (lf 33538661834789) (lf 105181121531399715726917660) (lf 3227927)) (node (lf 46731190509587) (lf 1432213954964701230) (lf 8302034753247350751392) (lf 3408201)) (node (lf 12819062927) (lf 100344827939109294114897932) (lf 138554371571884) (lf 3342703)) (node (lf 385069) (lf 119311307530437) (lf 1144052860663316666) (lf 116560312827956))) (node (node (lf 79174032212100) (lf 828761849185206420) (lf 139103053717661) (lf 3227941)) (node (lf 117108525670533) (lf 6778560517) (lf 1603340847750348836) (lf 3473749)) (node (lf 55528894308389) (lf 6375989319) (lf 7449976913) (lf 3539321)) (node (lf 11879686285) (lf 1540282755446259734) (lf 1139548160517701820) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 6376087635) (lf 141304358969569)) (node (lf 927837190414786694) (lf 4094124085) (lf 140202833862871) (lf 3522863)) (node (lf 10537361555) (lf 118211393151111) (lf 1071984270166999238) (lf 3408225)) (node (lf 56628003282983) (lf 6510223437) (lf 1859795) (lf 116557896908816))) (node (node (lf 13221666949) (lf 97318524493969) (lf 68725718605853) (lf 3350935)) (node (lf 3422740499) (lf 139100906021045) (lf 193520556818512) (lf 3473729)) (node (lf 103914386137229) (lf 181425459019852) (lf 7315693613) (lf 3359079)) (node (lf 101716168335525) (lf 14698586323) (lf 2056315) (lf 139648446742556))) (node (node (lf 1122313) (lf 1387141674136125460) (lf 123709890977949) (lf 3408153)) (node (lf 5704491029) (lf 4228358193) (lf 9445746396616225063072) (lf 3539273)) (node (lf 999903581619568782) (lf 14027432077) (lf 7449927727) (lf 3457393)) (node (lf 1532077) (lf 121510599237781) (lf 1711436586065690684) (lf 136351522422836))) (node (node (lf 86321394720901) (lf 12416614568) (lf 9298154428528259072156) (lf 3227943)) (node (lf 954862087049461892) (lf 125908377247941) (lf 130307497435301) (lf 3408215)) (node (lf 10773132750418941878276) (lf 7449731087) (lf 202317522370640) (lf 3391869)) (node (lf 15906349229) (lf 999917878962176198) (lf 69827243663423) (lf 139652204838996)))) (node (node (node (node (lf 2483101701) (lf 139654889193596) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 14967087323) (lf 141304291852512)) (node (lf 97317584773263) (lf 68723570860061) (lf 140202699612375) (lf 3424565)) (node (lf 1286173) (lf 117661570228358) (lf 1071983720075411622) (lf 3514795)) (node (lf 1324114368627269638) (lf 6510223377) (lf 2039929) (lf 136349106503696))) (node (node (lf 2617319431) (lf 3959857203) (lf 68725987057741) (lf 3514795)) (node (lf 10403111059) (lf 139100905971869) (lf 123709890961617) (lf 3178821)) (node (lf 8117414157133615939732) (lf 14631420108) (lf 68726792429645) (lf 3506535)) (node (lf 101716168319113) (lf 14698569875) (lf 8523833435) (lf 117659019165736))) (node (node (lf 2751537157) (lf 103916265447603) (lf 123709890928845) (lf 3522841)) (node (lf 46731190509573) (lf 175926021685296) (lf 15504023779) (lf 3260747)) (node (lf 15100813469) (lf 15906611405) (lf 69826438291503) (lf 3391859)) (node (lf 4094042157) (lf 972894631594852500) (lf 141304224768237) (lf 1753174))) (node (node (lf 112711552868493) (lf 4228341811) (lf 53332690001999) (lf 3375401)) (node (lf 1252047976952643590) (lf 125358017388676) (lf 1062975421309026468) (lf 3539287)) (node (lf 125905692598437) (lf 16040730831) (lf 202317522141232) (lf 3506557)) (node (lf 3288719399) (lf 999917328870719638) (lf 1720444884831944766) (lf 136353804124246)))) (node (node (node (lf 4630814725) (lf 401455) (lf 16846119067) (lf 3195139)) (node (lf 7674638247921714299016) (lf 4094009373) (lf 14967038159) (lf 3211583)) (node (lf 10478164998020038606868) (lf 5436399625) (lf 136904835899561) (lf 3309923)) (node (lf 95668787273862) (lf 1728595) (lf 3080313) (lf 1277980))) (node (node (lf 4765048839) (lf 12148170899) (lf 51132995575837) (lf 3244301)) (node (lf 1220629) (lf 1135011022429847708) (lf 141302345474209) (lf 3211591)) (node (lf 10805797015) (lf 7315529805) (lf 139104127590573) (lf 3342701)) (node (lf 8560081976655523119240) (lf 1531274456545771540) (lf 16980598971) (lf 136350717116456))) (node (node (lf 2751602697) (lf 103916265447573) (lf 123709890863261) (lf 3391773)) (node (lf 99516339626131) (lf 5704884293) (lf 59930162274341) (lf 3359055)) (node (lf 1351717) (lf 1695823) (lf 131407143362735) (lf 3424633)) (node (lf 7315234853) (lf 52232641372183) (lf 141304224522429) (lf 2031736))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 69825364418639) (lf 3506473)) (node (lf 1543675913) (lf 6912925767) (lf 1612349146651181126) (lf 3244381)) (node (lf 99517413499013) (lf 16040845519) (lf 1007667) (lf 3408255)) (node (lf 7449468967) (lf 136904298930389) (lf 141304358887647) (lf 136354475212896))))) (node (node (node (node (node (lf 141838207991812) (lf 138553766936676) (lf 141838207991812) (lf 141838207991812)) (lf 16040468655) (lf 6376104027) (lf 1148555359906676926)) (node (lf 13892722831) (lf 16845856923) (lf 140202833862875) (lf 3260715)) (node (lf 50029725442067) (lf 56630687883271) (lf 128108608413863) (lf 3277151)) (node (lf 1026915284316102788) (lf 6510223439) (lf 2056419) (lf 92368640737296))) (node (node (lf 11074117765) (lf 401449) (lf 53332555816989) (lf 3293443)) (node (lf 1543675923) (lf 68723570810909) (lf 53332690051153) (lf 3375425)) (node (lf 88521223348365) (lf 180325276237832) (lf 1941613) (lf 3457381)) (node (lf 1333088032240467976) (lf 5839151123) (lf 140754200363192) (lf 126454307012636))) (node (node (lf 13355901063) (lf 29140480991253) (lf 105181121517887267174711324) (lf 3277079)) (node (lf 46732801122323) (lf 17114325179) (lf 9445746397716005191840) (lf 3424585)) (node (lf 855771900466610318) (lf 14027432133) (lf 1957999) (lf 3375473)) (node (lf 483373) (lf 119311307530389) (lf 2072701) (lf 117659824472116))) (node (node (lf 92368171745412) (lf 846776247694688404) (lf 139103053652125) (lf 3309861)) (node (lf 117110136348821) (lf 55531042086981) (lf 130307766132933) (lf 3490133)) (node (lf 55528088969221) (lf 7449731143) (lf 7449976881) (lf 3187075)) (node (lf 15906250925) (lf 119311441748167) (lf 1153060608667254972) (lf 126458065109076)))) (node (node (node (node (lf 9798992004) (lf 139653412798566) (lf 9798992004) (lf 9798992004)) (lf 16040583343) (lf 8255168603) (lf 141304224751841)) (node (lf 1187857) (lf 4094124061) (lf 15101321431) (lf 3309875)) (node (lf 12550643867) (lf 127007486173319) (lf 1071984270166999206) (lf 3440993)) (node (lf 56627600613383) (lf 794705) (lf 1859763) (lf 117657408552976))) (node (node (lf 13221798021) (lf 97318390276241) (lf 53332555767885) (lf 3416479)) (node (lf 10134659219) (lf 139100906021021) (lf 193520556802128) (lf 3506497)) (node (lf 121506572181645) (lf 1695949) (lf 8389501005) (lf 3408231)) (node (lf 101716168335497) (lf 14295916691) (lf 8523849851) (lf 98967321215016))) (node (node (lf 2751537159) (lf 1387137825643986964) (lf 139103053766869) (lf 3424537)) (node (lf 3556941829) (lf 175926021685296) (lf 1859683) (lf 3162443)) (node (lf 999903581619536014) (lf 14832738501) (lf 8523735119) (lf 3482023)) (node (lf 1532079) (lf 119311307415701) (lf 1711436586065559612) (lf 138550545711156))) (node (node (lf 95117487743109) (lf 16644513960) (lf 1826911) (lf 3260711)) (node (lf 1237015) (lf 125907840311429) (lf 1062977070778040516) (lf 3424599)) (node (lf 10773348923201055662084) (lf 100949364644900102929432590) (lf 202317522370608) (lf 3416479)) (node (lf 15906218125) (lf 999917878962176150) (lf 69826438225983) (lf 123159664394326)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 16846135515) (lf 141304157634784)) (node (lf 114910844559503) (lf 4094074925) (lf 14967070935) (lf 3473717)) (node (lf 33537050976269) (lf 126457663250566) (lf 136904835916005) (lf 3539297)) (node (lf 127005338443943) (lf 123709085573265) (lf 3080313) (lf 138548129792016))) (node (node (lf 4764803079) (lf 3557187603) (lf 53332555702301) (lf 3547567)) (node (lf 12013723795) (lf 139100905906333) (lf 141302345474265) (lf 3227973)) (node (lf 8117414157133615939724) (lf 1679437) (lf 68726792429613) (lf 3539303)) (node (lf 128105521160329) (lf 1744981) (lf 8523833403) (lf 123156577386536))) (node (node (lf 73733) (lf 101716973740197) (lf 139103322218709) (lf 3162395)) (node (lf 46732801187861) (lf 21475344432) (lf 1876069) (lf 3293515)) (node (lf 15100813457) (lf 14832738445) (lf 13503584176538181550126) (lf 3252619)) (node (lf 7315267629) (lf 990909030104334484) (lf 141304224768189) (lf 1835104))) (node (node (lf 95118293049477) (lf 4228341787) (lf 69825498701911) (lf 3408169)) (node (lf 14429642899) (lf 1630279) (lf 1062977070777794724) (lf 3359067)) (node (lf 99517145063557) (lf 14966972615) (lf 202317387923504) (lf 3539325)) (node (lf 4228259887) (lf 123709622509781) (lf 1720444884026638398) (lf 139652339056726)))) (node (node (node (lf 10000343173) (lf 3288703017) (lf 9224371956933029675162) (lf 3219847)) (node (lf 7674638256168252850316) (lf 8389107757) (lf 17114587351) (lf 3244351)) (node (lf 10478164998020038557708) (lf 5436383241) (lf 136355080093924) (lf 3342691)) (node (lf 1384489) (lf 5839167571) (lf 3080313) (lf 116558702215196))) (node (node (lf 11208302727) (lf 12550824083) (lf 68725718556701) (lf 3293453)) (node (lf 1946329107) (lf 1564735) (lf 141302345441489) (lf 3227975)) (node (lf 12819112087) (lf 6241755205) (lf 130307497500845) (lf 3211631)) (node (lf 8560118005452542083208) (lf 1531270608053633044) (lf 17114816731) (lf 138549740404776))) (node (node (lf 335881) (lf 101716973625493) (lf 139103322218653) (lf 3490077)) (node (lf 117108525670547) (lf 6778626117) (lf 1603340847750594628) (lf 3375445)) (node (lf 29140078370853) (lf 5436465223) (lf 140203773255855) (lf 3449251)) (node (lf 7315365933) (lf 1540282755446358086) (lf 1153060609606910172) (lf 2064508))) (node (node (lf 9731956871) (lf 16845873339) (lf 12913153249393756520526) (lf 3522857)) (node (lf 18790662164) (lf 5839052807) (lf 1612349146651181094) (lf 3277149)) (node (lf 125906229502117) (lf 16040714383) (lf 811091) (lf 3441023)) (node (lf 7449600047) (lf 123159866687700) (lf 1153061709118554334) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 139653278580836) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 6241869907) (lf 141304359002361)) (node (lf 11745222791) (lf 9224227824150620029082) (lf 15101321435) (lf 3309867)) (node (lf 1270046982634954770) (lf 12027736550504854511622) (lf 127008828350631) (lf 3318163)) (node (lf 1368103) (lf 6510223437) (lf 2056403) (lf 98965710602256))) (node (node (lf 13221601413) (lf 3288670225) (lf 68725718605909) (lf 3318163)) (node (lf 3422724115) (lf 68723570745373) (lf 1585320401457348688) (lf 3408193)) (node (lf 103914654638229) (lf 180325276221448) (lf 8389501029) (lf 3506533)) (node (lf 1333091880732508168) (lf 6107586579) (lf 140754200232120) (lf 136349911810076))) (node (node (lf 13356032135) (lf 33538661720085) (lf 123709890978005) (lf 3293463)) (node (lf 1946329093) (lf 17114325167) (lf 9445746397716005126304) (lf 3457353)) (node (lf 999887088542466190) (lf 14832771277) (lf 8523735143) (lf 3408241)) (node (lf 163831125229612) (lf 117112149942421) (lf 68726792364093) (lf 123157382692916))) (node (node (lf 1155085) (lf 846777897163456660) (lf 8265136760400524181660) (lf 3326245)) (node (lf 117110136283269) (lf 55531042021381) (lf 130307766132901) (lf 3539285)) (node (lf 55528894341157) (lf 5302181903) (lf 7449747505) (lf 3219847)) (node (lf 11611185293) (lf 122610110881991) (lf 2089087) (lf 136353669906516)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 16040452239) (lf 6376087579) (lf 141304291885304)) (node (lf 44533509398537) (lf 8389107771) (lf 15101321423) (lf 3375413)) (node (lf 14698127515) (lf 127008023044231) (lf 1044962122311188646) (lf 3473761)) (node (lf 1324083581899038726) (lf 6510223377) (lf 1728691) (lf 123154966773776))) (node (node (lf 1105927) (lf 97318457409704) (lf 68725987057749) (lf 3449251)) (node (lf 10403094675) (lf 103915996946589) (lf 141302345490649) (lf 3522881)) (node (lf 6936696433977169445004) (lf 1794253) (lf 8389500973) (lf 3424615)) (node (lf 128105521160359) (lf 14698602707) (lf 8389615707) (lf 1376296))) (node (node (lf 73735) (lf 11363464594523139899412) (lf 121510733455517) (lf 3473689)) (node (lf 5704425477) (lf 175926021685296) (lf 6913040483) (lf 3195211)) (node (lf 999903581216882830) (lf 15906480325) (lf 8523735087) (lf 3539313)) (node (lf 12483674284) (lf 990910679573217476) (lf 14020088513050138345532) (lf 139650057355316))) (node (node (lf 95118293082253) (lf 4228358203) (lf 53332690034775) (lf 3309863)) (node (lf 5838659603) (lf 125908377182341) (lf 1062977070778040484) (lf 3473751)) (node (lf 10773348927599370608644) (lf 14027448519) (lf 1657385143260282928) (lf 3441021)) (node (lf 8707709976289488437388) (lf 972895731106496662) (lf 1720444884832075870) (lf 125358687682646)))) (node (node (node (lf 2483200005) (lf 3288719401) (lf 16846151899) (lf 3162371)) (node (lf 6493974569610265067656) (lf 4094074909) (lf 17114587355) (lf 3506485)) (node (lf 51131384569877) (lf 5436399685) (lf 128108608659625) (lf 3162467)) (node (lf 127004935774343) (lf 123709085556881) (lf 3080313) (lf 92369446043676))) (node (node (lf 2617434119) (lf 1378133375302656018) (lf 68725987057693) (lf 3383707)) (node (lf 12013756563) (lf 851282596235411612) (lf 123709890961569) (lf 3293509)) (node (lf 8117414155484147122316) (lf 5436448837) (lf 13429788191944442740780) (lf 3260781)) (node (lf 6789194545579406164104) (lf 51132995510293) (lf 17114833147) (lf 125355600674856))) (node (node (lf 2751537157) (lf 101716973740181) (lf 123709890928797) (lf 3244315)) (node (lf 46732801122309) (lf 21475328048) (lf 59930162520133) (lf 3342667)) (node (lf 123705863938193) (lf 15906480269) (lf 140203773452495) (lf 3375481)) (node (lf 4094009381) (lf 990910679573102740) (lf 141304224653533) (lf 1867876))) (node (node (lf 112710479093893) (lf 12819341499) (lf 69825498701903) (lf 3424553)) (node (lf 14429642887) (lf 5839118407) (lf 1892455) (lf 3391835)) (node (lf 125906229469349) (lf 16040714439) (lf 1007715) (lf 3359103)) (node (lf 7449485359) (lf 136903762043093) (lf 141304358985967) (lf 125359358771296)))) (node (node (node (lf 11074084997) (lf 3288703017) (lf 1810525) (lf 3227907)) (node (lf 7674638256168252850312) (lf 8389107741) (lf 17114587343) (lf 3277119)) (node (lf 88521223397525) (lf 180325276237892) (lf 128108541542568) (lf 3375461)) (node (lf 26940786663461) (lf 6107603027) (lf 141303956185273) (lf 117658213859356))) (node (node (lf 13355786375) (lf 102266662445202) (lf 68725718491165) (lf 3277077)) (node (lf 3556941843) (lf 8523341883) (lf 141302345441441) (lf 3293511)) (node (lf 10403111055) (lf 7315497029) (lf 139104127393965) (lf 3260783)) (node (lf 8560118009301034123400) (lf 12544200348022960848916) (lf 17114816699) (lf 139649252048936))) (node (node (lf 92918464454791) (lf 846777897163571364) (lf 139103053717709) (lf 3522845)) (node (lf 117110136283283) (lf 6778691653) (lf 1603340847750594596) (lf 3391829)) (node (lf 55528357437477) (lf 6376005711) (lf 131407076245678) (lf 3473785)) (node (lf 11879686309) (lf 1540282755446358038) (lf 1153060609606910140) (lf 2080894))) (node (node (lf 96216999387271) (lf 12819325107) (lf 12913288357932669026382) (lf 3162411)) (node (lf 153933104447496) (lf 6912794631) (lf 1612345298024710182) (lf 3293533)) (node (lf 125905692565637) (lf 1712209) (lf 811059) (lf 3473791)) (node (lf 91277957943850287122137102) (lf 136354006221012) (lf 1153061709118554302) (lf 139653010145376))))) (node (node (node (node (node (lf 1204357) (lf 136354877866086) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 8255152219) (lf 141304359002337)) (node (lf 13892706439) (lf 1548349) (lf 123710025162959) (lf 3326251)) (node (lf 1270064576834265106) (lf 127008023109831) (lf 131407143297191) (lf 3375457)) (node (lf 25841275035655) (lf 663629) (lf 2056371) (lf 1179664))) (node (node (lf 11074183301) (lf 401425) (lf 51133398294557) (lf 3326211)) (node (lf 1812127763) (lf 103916399665309) (lf 193520556818524) (lf 3440961)) (node (lf 121508719763613) (lf 647245) (lf 7315693645) (lf 3539301)) (node (lf 1333091880732491784) (lf 14430150867) (lf 136904768684216) (lf 138548935098396))) (node (node (lf 7305658333200028598407) (lf 1387141674136125476) (lf 139103322218715) (lf 3375385)) (node (lf 3557007381) (lf 139650796044462) (lf 9445746397715736690848) (lf 3490121)) (node (lf 999903581619568790) (lf 15906513101) (lf 7449927759) (lf 3441009)) (node (lf 1433773) (lf 121510599237829) (lf 1711436586065690716) (lf 125356405981236))) (node (node (lf 9887797121270329483268) (lf 136901614280873) (lf 9298167940976811278492) (lf 3211559)) (node (lf 810733704834072708) (lf 11953940565911115702276) (lf 128108474179749) (lf 3359063)) (node (lf 55528894275589) (lf 7449862223) (lf 7315529777) (lf 3375485)) (node (lf 15906218149) (lf 119311441649815) (lf 69827243663455) (lf 138552693194836)))) (node (node (node (node (lf 1409359877) (lf 139654620758136) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715618958) (lf 104576584825608357357961242) (lf 141304291885280)) (node (lf 88520417992841) (lf 68723570860085) (lf 17114603743) (lf 3391797)) (node (lf 120407060603027) (lf 126458200178887) (lf 1071984270166769830) (lf 3490145)) (node (lf 1324114368224616454) (lf 663569) (lf 137454121795762) (lf 125353990062096))) (node (node (lf 1543577607) (lf 1466419) (lf 53332555767837) (lf 3482023)) (node (lf 12013707411) (lf 139100905971885) (lf 141302345490641) (lf 3547567)) (node (lf 8117288054694580748428) (lf 1794255) (lf 7315497005) (lf 3457383)) (node (lf 101716705222821) (lf 14430134419) (lf 8389615675) (lf 116559507521576))) (node (node (lf 2751537159) (lf 1387141674136010772) (lf 139103053766813) (lf 3490073)) (node (lf 5704687637) (lf 21475344444) (lf 194620404039779) (lf 3244363)) (node (lf 10805813393) (lf 13758931085) (lf 7449731119) (lf 3359091)) (node (lf 3288703013) (lf 990910679573217428) (lf 1711436585126035516) (lf 1736788))) (node (node (lf 112710479126669) (lf 8254890043) (lf 69825498701915) (lf 3326247)) (node (lf 5838659591) (lf 116561924366468) (lf 1044961022799544484) (lf 3490135)) (node (lf 99517413531813) (lf 14966989007) (lf 1657385143260282928) (lf 3473789)) (node (lf 1433647) (lf 999917878962077846) (lf 1720444884832075838) (lf 126458199326806)))) (node (node (node (lf 4630683653) (lf 3288719377) (lf 14967070875) (lf 3187075)) (node (lf 7674566190327676371080) (lf 8389107765) (lf 140202699579599) (lf 3522869)) (node (lf 10478020865789331144716) (lf 4765294601) (lf 136904835915945) (lf 3228003)) (node (lf 127005338427527) (lf 123159329751244) (lf 3080313) (lf 98966515908636))) (node (node (lf 4764917767) (lf 12550840499) (lf 68725718556749) (lf 3178765)) (node (lf 7748434236364146507923) (lf 1135011022429913260) (lf 141302345474257) (lf 3342661)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 139104127590605) (lf 3309933)) (node (lf 8560118009301034123428) (lf 1531274456545771588) (lf 16980599003) (lf 126455112319016))) (node (node (lf 139273) (lf 103916265447589) (lf 139103322218701) (lf 3277083)) (node (lf 83418980840616371454885892) (lf 1613893) (lf 59930162520101) (lf 3490125)) (node (lf 123156108116112) (lf 8707854109071898083468) (lf 140203773452463) (lf 3408249)) (node (lf 3020201997) (lf 1761367) (lf 141304224653501) (lf 1884262))) (node (node (lf 112711552966797) (lf 12685107379) (lf 69825364451415) (lf 3457321)) (node (lf 117657878806662) (lf 6912860231) (lf 61029808136231) (lf 3178845)) (node (lf 125905424130181) (lf 13893165199) (lf 1007699) (lf 3383707)) (node (lf 4228243495) (lf 136904298930391) (lf 141304358985951) (lf 126458870415456)))) (node (node (node (lf 13221568645) (lf 3288702993) (lf 53332555817045) (lf 3252619)) (node (lf 7674638256168252833928) (lf 33538661785629) (lf 9371954918371161194702) (lf 3326271)) (node (lf 86322065875085) (lf 1477224662940811272) (lf 136355080093864) (lf 3391845)) (node (lf 22542605918217) (lf 5704933395) (lf 141303956054201) (lf 123155772080156))) (node (node (lf 13355835527) (lf 1482805) (lf 105180088500219139439820828) (lf 3211543)) (node (lf 5704425491) (lf 8523341871) (lf 9445746397716005191888) (lf 3375433)) (node (lf 12819062935) (lf 7315628109) (lf 130307430383788) (lf 3285391)) (node (lf 8560118009301034107016) (lf 1531274456545656852) (lf 16846119099) (lf 1474612))) (node (node (lf 92918464454789) (lf 846777897163571348) (lf 121510330736797) (lf 3178789)) (node (lf 99516339626117) (lf 5704818693) (lf 1603336999258325028) (lf 3424597)) (node (lf 29139809902597) (lf 7449747535) (lf 139654017433774) (lf 3506553)) (node (lf 12685025453) (lf 1540278906820018198) (lf 1153060609606779068) (lf 123159530176596))) (node (node (lf 113809185431687) (lf 12819325083) (lf 12913288357382577635406) (lf 3195179)) (node (lf 18790662152) (lf 56630687948871) (lf 1612349146650951718) (lf 3342685)) (node (lf 125906229436549) (lf 6510223439) (lf 679987) (lf 3506559)) (node (lf 11879702695) (lf 136354476007638) (lf 1153061709118423230) (lf 126459138850916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf6a409c2f907b5 0x1c2a40ac2ff08e2 0x99240bc64b0eb6 0x206606f8179055a) (w 0x206e06f817304c9 0xf7240ec5ab0be1 0x15dc1db481f8736 0x1db437088218b8e)) (q (w 0x1c84391862d0c5e 0x208e29282dd09c2 0x1c7a412c5770be1 0x20a63a288278ed6) (w 0x191c31a86e707c1 0x33c124482b81fe 0x20be24b83e8905b 0x1da2418c7770dcd))) (q (q (w 0x20d638488338ed6 0x20e625388378b8e 0x17ba41dc58b0a15 0x5bc29f483d8a8a) (w 0xf141a6826302ea 0x16142fd43c58b1a 0x21064188646907f 0x1214198484387ba)) (q (w 0x36c0054845891a 0xf341e78029108f 0x212e2c283ce9093 0x16d42ed484d8bb6) (w 0x21461cd83b8909f 0x1d9c429c7770ee9 0x215e419874490ab 0x92242cc5690b8e)))) (q (q (q (w 0x15fc14a885b818e 0x19ae39f866a90bb 0x1f3442fc605109d 0x13e2430c7c90f96) (w 0x1ddc3aa4863899a 0x1b6a432c5970eea 0x1a92433c6e70eee 0x1d9436648698ed6)) (q (w 0x1cd639f873490d7 0x1c1a436c5b50bbd 0x12a43ba886f8eee 0x18d43a7858090e3) (w 0x21ce30285a08e9f 0x1bb243ac75b0d21 0x137a43bc72f0e96 0x1dac36e48798af6))) (q (q (w 0x165a43ec70910f7 0x1b9a43fc62d0eb2 0x1c44387486f90de 0x12a4441c6ab1103) (w 0x221e434868e910b 0xfaa444c75b0dbd 0x15dc2f6488b8916 0x1772447c3db111b)) (q (w 0x65402348918b6a 0x22563bb86a29127 0x1d9a44bc60710d9 0x5bc0e648998eee) (w 0x107429185e09137 0x227e3bb8742913b 0x189432248a18e52 0x165c318875e8c4b))))) (q (q (q (q (w 0x1c1c25446458e1e 0x1c1436948a38c6a 0x22960e283290d0a 0x374453c23904bd) (w 0x22ae06e800a9153 0xda61b28369111d 0x1a1e0e286290d0d 0x223e347876b0ead)) (q (w 0x177a456c3a7079d 0xaec16948af8562 0x19063a986409163 0xcc2459c461079d) (w 0x1a3a45ac44d08be 0x1c4434a48b78ed6 0xeec12588b98dc6 0x1c8c3a586e09177))) (q (q (w 0x22fe26f83bb117b 0x1dd2460c87d0955 0x221c16a4895912a 0x231646083be9187) (w 0x168a463c7110dc5 0x99c2d148c98c0a 0x233629185e29197 0x233e353875b0eb1)) (q (w 0x234e16988d18b2a 0xeec46ac87b0ead 0x1ddc39448d78b2e 0x236e2db841a91b3) (w 0xeea46ec44f0661 0x1a140e248df8afe 0x227e44f87748d0b 0x6540de48e18bde)))) (q (q (q (w 0x239622d88ae91c7 0x43e1d8810f0835 0x46a1d8c8d50b25 0x21d43b6411b886a) (w 0xa8c2e5824911cf 0x2122474c0c7086a 0x1d6c3b648eb916a 0x23be07288aa91db)) (q (w 0x58411188c3049d 0x23c644382489187 0x1fb2479c22305a9 0x17dc2e048f589da) (w 0x1f822fbc1cb082a 0x21a43b448f789da 0x19ca47cc2cf10d3 0xd342a048fb8ed6))) (q (q (w 0xdcc20b849e91fb 0x163a0a1c14b0286 0x15fc12444178b7e 0xca4435873a893f) (w 0xc441d388ea8b7f 0x1d6c37548eb808a 0xf6c47fc77b0dd7 0x240e3ad86c29203)) (q (w 0x12a419189058e16 0x24262da85fa920f 0x1a04485c7530c39 0x79c2a0490d8006) (w 0x6fa487c4eb09de 0x24462a081e303ce 0x19d2489c2af0399 0x24563a386758eb6)))))) (q (q (q (q (q (w 0x244a48bc41d07a5 0x242c36749198552 0x1292485c3290006 0x20d42e54837906e) (w 0x98248ec4ab1237 0xbb4487491f9136 0x248e3a986ce9243 0xf6a492c57509b9)) (q (w 0x1dac360492788e6 0x9f40a649298dba 0x113c20d492b8502 0x8dc0e6492d821a) (w 0x24c629b84ec925f 0x8ec499c5b90b1d 0x5c400581cd126b 0x14dc27584ed05d6))) (q (q (w 0x24e60a7814a926f 0xaae15582b30399 0xd5a159c46311b9 0x734005853d0052) (w 0x43408580ad0662 0xacc15581370266 0x2c2db810e86af 0xd5c03780690662)) (q (w 0x9c0f643578566 0x16e405681cd0016 0x24c2f081370266 0xd5c1cb83470692) (w 0xacc10380890556 0x51413f82c68127 0x18a431340ad8296 0x13bc0f188fc84ff)))) (q (q (q (w 0x99c0ba84ed037e 0x8f42dd858e86af 0x1c2a081c90c1e 0xcc448783ad05de) (w 0x15ec26d462786ae 0x1b7438f83b70c53 0xb5c27548dd8c56 0x24f638484a69277)) (q (w 0x1bba49fc8310ecd 0x36445346ef8e22 0x250640d800b114f 0x129a4a1c1610341) (w 0x251637386350e0e 0x10b41cd894787b6 0x252e2d585c69293 0xee24a6c5b70b1d))) (q (q (w 0x7324a7c42f01a6 0x16dc2dc83310a7a 0xacc15585e30bbe 0x254e1fd85a092a3) (w 0x12aa4aac38b0951 0x255e2e38835906a 0xf6a4acc5250fa9 0xf941fd495b8736)) (q (w 0xecc28184a10b42 0xa5c47c85ca92bb 0x92444382ce91f3 0x257e1c584aa910f) (w 0x1da431589618e12 0x10b447c87be92c7 0x8142d1819904ce 0x17ec30085a90576))))) (q (q (q (q (w 0x141c281804512ba 0x246e48d84a691f3 0x16824aec3e50bf5 0x16824b2c60107ca) (w 0x149447b496787ea 0x16a43b485c90a46 0x126c35285fb0c56 0x259c3e08297059e)) (q (w 0x8140cc82670352 0x1142d189650576 0x148c29288f491ef 0x1a9431587690b92) (w 0x6a43e18297059e 0xaec102819904ce 0xdcc2fd86010b52 0x11447b85a30622))) (q (q (w 0x148c27689588f87 0x1a9431587690b92 0x23d63df8297059e 0x8140cc82670352) (w 0x17ec30085a90576 0xf5c022831106e6 0x141c28285a30f86 0x88c16947c38a06)) (q (w 0x18041b9831091ef 0x25ae2de81cc92d3 0x17223e1c8f90f85 0xa5c16a88f990d2) (w 0x19e411181a492db 0xe2c19186c70c62 0x1ec44b8c05b12df 0x18b438584a892e7)))) (q (q (q (w 0x16c48349758d86 0x11cc3d682f30716 0x17242b084a892ef 0x1dd43b4870f0bda) (w 0x1aac31a862b0c62 0x25e62d586a30d4a 0xa5c4bdc52d0b91 0x25fe4bb87d092fb)) (q (w 0x19e44c0c7110d8d 0x26164b887bc9307 0x25fe0c282f312fe 0x1da42f685630b91) (w 0x1c2431a862b0eea 0x25e425482d50e0e 0x16ac3df82970716 0x25fc13387dd08e6))) (q (q (w 0x18cc32849798fa2 0x25ba4bfc1010ca3 0x261e02d818505e6 0x140c4bc89670f9d) (w 0x88c292896c92f3 0x25e63e189789313 0x3fa4c5c05b0645 0x25e42d1498d81d6)) (q (w 0xb741df49798a06 0x264616e83b6931f 0x1db24c9c0c90f2d 0x171c1df89959112) (w 0x13b4277852305ae 0x172c2bb83b8932f 0x18b4318876d0dc6 0x263a371c6910d2a))))))) (q (q (q (q (q (q (w 0x172c3ea8771118e 0x1f742d58297132e 0x10b428285a30352 0x140c46587bf019e) (w 0x187c30e8002932f 0x18b436f83b89333 0x172c124876d0afe 0x192408046df8dc6)) (q (w 0x23ee47d86dc9337 0x171a4cec2970dbd 0x106405b499f8a4a 0x5fc2c7800b0b82) (w 0x9a40e5825304b6 0x94e2d185c30332 0x40220cc9710f69 0x16c4cd49a180b6))) (q (q (w 0x10660c284189337 0x16ac1c5852512ad 0x136a4d1c7bd12af 0xedc2bd89a58a4a) (w 0x269e31586dd0e3e 0x268c02d83210d82 0x1066216841905ba 0x71c27688fd09dd)) (q (w 0x170c022819904a6 0x268e085814684a7 0xfec1f183e704a5 0xecc28284a10b42) (w 0x1f0c4bc89970832 0x2522129c2f30a06 0xeb420b441988e6 0x1f0e02d8320882f)))) (q (q (q (w 0x26723e3c2dd0f8d 0x3ac07d4949819e 0x265e16e87d492f3 0x1efa4cec33d0b8d) (w 0x24e43c349a9819e 0x18b4361831c9273 0x26b625589ab8e16 0x19ea4d7c0b9077d)) (q (w 0x241418f467b8c66 0x8e400549b18956 0x26d612f881b1367 0x183a4dbc1930399) (w 0xe2c19149b98942 0x1a5a4dec05b1377 0x24340e246338c66 0x26fe29185c6921b))) (q (q (w 0x7c4e0c34d05dd 0xd5c27684ef1387 0x72c0cc49c582ea 0x8e4196858f0b82) (w 0xac00582ef075e 0xcb602284eb09da 0x26c22e0c9050955 0x25c43c1838b00ae)) (q (w 0x73410381ff0132 0xd3c2c7832d0b7a 0x18c1d782390686 0x5d40bd800b05de) (w 0x13ac27682d70056 0x18e022818505e6 0x163c2d489630b8d 0x5fc00583af0472))))) (q (q (q (q (w 0x1502196c523008a 0x13bc1a68199038e 0x11403189c5065a 0x1b8c12440638b86) (w 0xa5c0678579065b 0x8ec2c747839292 0x10b43c149498b7a 0x18c4e2c7bf1363)) (q (w 0x10b41d985050a06 0x271e1c5831c80c7 0x2312340c6810389 0x2726216838b132e) (w 0x171c4e5c9950771 0x273e2ba84da939b 0x27224e8c6cf0651 0xa9c0e649c980c6))) (q (q (w 0x99c4da82a7855a 0x97c0b989b2936b 0x21a42e749d384ca 0x275e153879893ab) (w 0x9ee2c3827b123d 0x64c13389d713a5 0x15dc2e5491f808a 0x1d263a5874893af)) (q (w 0x12ac2b989d98e1a 0x17062e089ba93b7 0x277e02d89dd8716 0x27861c582dd1359) (w 0x247c21689df0f6a 0x247e06480b905e6 0x247c3e3838b1359 0x10b403189b11392)))) (q (q (q (w 0xb7418e406385e6 0x200c30288048f8f 0x25742d0491f93c2 0x2784401495d8b6a) (w 0x20124e4c2f312ba 0xbcc48f89c913c2 0x27262c38262923f 0x1f344efc2b1115e)) (q (w 0x68c05c80cf02b2 0x18c432686790202 0xc8436286c70c5e 0x25440c987bd00b6) (w 0x204440287a905ba 0x10bc20e818505e6 0x1254086841a8d8f 0x25743ed49e38b76))) (q (q (w 0xc1c28385030d8e 0x1f3413389d28d8f 0x1f724f2c0b9019e 0x1b1c3ed89e78c0a) (w 0x1b1e2838503123e 0xcc40e6853b09d9 0x6642dd85bd0352 0x25941f282050bf6)) (q (w 0x247e02285a10b46 0x13b4277834d0c4d 0x189a4f4c1a90356 0x13bc1a682ef003e) (w 0x25240e6462789da 0x189c0bb81710016 0x64c4f485a707c6 0x204448f89710f76)))))) (q (q (q (q (q (w 0x1140c284a105e6 0xc1c28285070a06 0x7341d789348c4f 0x1eee0bb81710016) (w 0x4d43d4842f1189 0xa4012858f0502 0x73419882ef075a 0x14e429b82d713ca)) (q (w 0x13bc2eb85d50ba2 0x1ef40c987bb09da 0xbcc302838b12e2 0x14142818045030a) (w 0xecc3638627060e 0x10bc1c588c4923f 0x1ea406782d7126b 0x6a44a887cd09de))) (q (q (w 0x25262d181931196 0x1ef24f2c2f312e1 0x247c4ae8949130e 0x141c28186c70c4e) (w 0x189e18383b30a0a 0x250a363c8270d81 0x237c125491f8446 0x25264f287ac9287)) (q (w 0x1eb24aec1850352 0x6144a449e592e2 0x8e449981cc9293 0x26a41dd493382de) (w 0x1b7438f84df0af6 0x1f543e386c10c56 0x24cc38fc38b132e 0x114179800b0f76)))) (q (q (q (w 0x1eee0c981590a0a 0x1eec0b981770e3d 0x25742d383e31292 0x1c7e28182f302b2) (w 0x163a3ddc0cf0495 0x2782499c25d0ba6 0x25763cc87d5085e 0x274c40d802909de)) (q (w 0x2c02282f31226 0x1144998239046e 0x24e04980ac9227 0x1934499c74b0d89) (w 0x24e0a7809293d3 0x23e048808f037d 0x10bc16b84ef0f41 0xe2c3e384ab063e))) (q (q (w 0x1b14325862d0e16 0x264a048c64d0c5e 0x244080462f819e 0x9f40a340918c5e) (w 0x7342dc858f0502 0x24402481bf0456 0x12840448093011e 0x23e17980450bca)) (q (w 0x2462dc892b0b1d 0x7b2049c0b50479 0xcc43c3822b00e2 0x163c2e885d30b6e) (w 0xb1c0e6814d0126 0x244c2f2808f0122 0x163c14081cc80e3 0x17542e885390836))))) (q (q (q (q (w 0x23e49b84ed0662 0x140c282819300e1 0x2464f4810080e3 0x1f5402b80cf0f8e) (w 0x1c41c8808f0f7e 0xf941f383e31226 0x141402282f30b4e 0x1c62818193060e)) (q (w 0x33c3e389e901f5 0x23c3df87d50716 0x23e17983eb01d6 0xeea05ac2d71189) (w 0x265c3e381ed9252 0xcc406789310faa 0xe641d687bf0716 0x140c02282f3011e))) (q (q (w 0x23e0c983070a0a 0x1f541c589750f8d 0xcc2163c46b05e6 0xb1c49883e38926) (w 0x1c4133859f011e 0x140c38f83070a0a 0x2d2038c0630c4e 0x25743cc84ef085e)) (q (w 0x232c4a8838b0c5e 0x140c179819300e2 0x1c638f83070a0a 0x2522047c10b0509) (w 0x2444dd407180e2 0x205c255409180b6 0x14e427640b58202 0xb1e2bc85f0850b)))) (q (q (q (w 0xa1f3c87b0c91 0x25022e9c6170c2a 0x1c43ed461584ce 0x19cc0d0406380c6) (w 0x1c636e862b0446 0x1934313c74b0ced 0x1b74315899a8d8b 0x1c7e31987ba8dbb)) (q (w 0x5d41db80710f59 0x13ac27682d702b2 0x1c6216852312b2 0x814301846b128d) (w 0x16a43cc86150332 0x173c2e38287053a 0x1143df807112c6 0x10b428285070a06))) (q (q (w 0x1f7417981850736 0x1e861f380fa80e3 0x106403849138772 0x24f2038c9b105e6) (w 0x1f4220cc62b08d6 0x1c603187db00e2 0x12a2495c9b50331 0x1c1c08083bb0636)) (q (w 0x1b9c31a86470db6 0xe6c4f38473124e 0xcc249bc0cf05e6 0x1d6c325493d821a) (w 0x3ec4a8c6a71283 0x24de49b87d092bb 0x2740a180491319 0xdf41c88787029e)))))))) (q (q (q (q (q (q (q (w 0x18d432387070952 0xbcc23989270dce 0x8140ff89850942 0xac430a8199040e) (w 0x1140c282f30f32 0x1c430289370f7e 0x249a0ffc39b00c6 0x1f7430ac473128a)) (q (w 0xbcc1cd81ff085e 0x18c3e880710c0a 0x7fe2da85fc80e3 0x18c281807112a5) (w 0x1e62031c4a10766 0xc1c4b94071885e 0x25c43d7493785e6 0xbcc49b831112ce))) (q (q (w 0x140c0318045030a 0xbcc4bb8984926f 0x64c0ff8937030a 0x255249bc507040a) (w 0x14c08049458e0e 0x6624b9c0cb12e3 0xc7a4bac045126e 0xf4c3c382d700ae)) (q (w 0x118408ec11d029e 0xaec3cc80ad029a 0x209442e839901d6 0x1a3c36183db07c2) (w 0x18ac31686e70eea 0x1c1c384870b0c6a 0x11cc3df838b0952 0xddc1b989090fba)))) (q (q (q (w 0x128417983fb0622 0x1144ba826707ae 0x140c2d185a10a0e 0x18c3e7431f926e) (w 0x24dc1fa87d0926f 0xc7e28185a1063e 0xcc24bac4730fa1 0xf3c1a589778896)) (q (w 0x11744bb498587a2 0x2c01483cd12ef 0xe9c1f589850156 0x2616022830707ea) (w 0xfaa4bac46b12ea 0x1184424498d874e 0xe2c4d584a89327 0xb542b284a89337))) (q (q (w 0x1a3c31586a50e12 0x249c2bb885d0bda 0x159614a86e70eea 0x19c07880a7022d) (w 0x186c19986370c7e 0x19f433f83310c2e 0xafc11081c50926 0x440178057057a)) (q (w 0x3ec08082cf05aa 0x1a3c32586ab049e 0x18ac31686310cb2 0x12a4384870b0e1e) (w 0x261414a80c70716 0x1e643e887bf060e 0xe9c3e8461792ea 0x11430b84611092))))) (q (q (q (q (w 0x1e641cc89928c37 0x18d43738565124e 0x1efc1c584a90e0e 0x25d402282f30c36) (w 0x4740a6461b926e 0x209407582bb0286 0x1b0c49383e10732 0x18d431686e70eea)) (q (w 0xe2c25487070e16 0x118425082f30fa2 0xe2c4518564823b 0x4743cc86170f7e) (w 0xfd4188837706e6 0x11417989750c36 0x279c49b831f0c0a 0x24644e9411d863e))) (q (q (w 0x23bc4a4819304ce 0x4760228937023a 0x8e41e9801f0015 0x77c13081bf0b1a) (w 0x50e47789d302de 0x163c0b983ab0015 0x50c49788ef04c2 0xcac197892b08ce)) (q (w 0x169c13d83f50622 0x140c0c9826713a6 0x50e02288ef0a0a 0x1eb20dfc0450331) (w 0x50e08e84a10286 0x3fa0efc2ed09dd 0xac005427b80b6 0x50e4c38142863f)))) (q (q (q (w 0xb542b2c95101fd 0x18c0a187ce8c2f 0x50e14b85c880c7 0x68a30dc0cb0201) (w 0x424098465982c2 0x1dd602283108cff 0x209608e85e51371 0xb5415d82271271)) (q (w 0x3ac31886ab059e 0x212625483e10e1e 0x2484113895912d9 0x4240a7800b0f0e) (w 0x180c0a6814b0b52 0x25cc001414d8fb6 0xca4367861f0c3a 0x192c38784ab0862))) (q (q (w 0x1a9c355862d0c62 0x3bc0a682bb059e 0x1f6c14b80eb01da 0x8ac04f461d8716) (w 0x15c3c3814f00da 0x18b432580ff0092 0xb0c16781cd0d4e 0x89c30b461f8576)) (q (w 0x5240a7878700ae 0x187c0a680f70162 0xbcc424846d0c3a 0xe2c3e887db052e) (w 0x3de036809a8163 0x180c3c3896b029e 0xb5415d8211044e 0x1b9c31a86a3059e)))))) (q (q (q (q (q (w 0x2c63ed82970162 0x1da412485790b95 0x1c240a6c62b0d1e 0x1e6406384350956) (w 0xe2c4f281930162 0xddc1b6830706e6 0x614179832b06b2 0x14142838503008a)) (q (w 0xb3a058c7db052e 0x180c31582bb0d4a 0x23a412485a90d1e 0x1e1a30bc0c7052e) (w 0x8441be80650132 0x12ac08d8049011a 0x1c2432d810105aa 0x18ac31886490d4a))) (q (q (w 0x19621a87690ee2 0x92430b84190d1d 0x23621a80c7052e 0x41c31b87630ca5) (w 0x8841c4840d00ce 0x93c08d81190022 0x40416a84ab094e 0x1c24348865b0116)) (q (w 0x81c04486490d4a 0x194315862d0c62 0x172c3b4876d0ee2 0x2342bc82330462) (w 0x19614b80c7086a 0x1e643ba83f511d5 0x1f6c3ee80b100ca 0x24dc08e8507008a)))) (q (q (q (w 0x21bc2544065904a 0x27a407f408987c2 0x23617683d48117 0x1ef2058c2d7138d) (w 0x1efa08dc7b108e6 0x1f6a031c06300ca 0x18e08e806304a6 0x2e4032c97f0e25)) (q (w 0x220c255411d894e 0x94e1c58088840f 0x4c2206c7770ce1 0x23044a74419821a) (w 0xcb230bc39b085e 0x163a196c2a301a6 0x1292141c2830502 0x21ac380461d90de))) (q (q (w 0x18ae23f861f8652 0x1e1a15bc279056d 0x227c2b5462d844e 0x25944b446318bda) (w 0x8160228199040a 0xdcc30082bb11e9 0x16a42da87db0622 0x123c2fd4045808a)) (q (w 0x81446581a9008a 0x1f4c28385030a0a 0xfdc3e9404580c6 0x140c02285a1040b) (w 0x1f7428185a300c6 0x1d2c3268100808b 0x24f2281c1a50cee 0x21140a5814706ee))))) (q (q (q (q (w 0x141624584c0828f 0x692283c2d707a9 0x257416a4635922a 0x1f7430487d28c6f) (w 0xf42022c063008a 0xa7416a464b874e 0xcb621d832c8ca7 0x1b7a32dc7770e39)) (q (w 0x137233bc2a30876 0x1c84125868f8afa 0x1db4357875b0d2e 0x26542e546918ee6) (w 0xa8c069843b10a2 0x1b3e1fa85a68d2f 0xfea281c05b0a05 0x16c0d246df860e))) (q (q (w 0x1da6470856a8e1f 0xf7c3bac57b09f1 0x209606487988f63 0x13c2422c3f90b49) (w 0xe3c19148498b16 0x227e040809c90d7 0xee2451c5450bd9 0x134428648c18876)) (q (w 0x1b409b48e18a26 0x23ae494832491d3 0xfa247ac8ed0e41 0x12041f44915890e) (w 0x21e41dd4921875a 0x123c2ff492985ba 0x24be16b84f09257 0x13ec2e488990e51)))) (q (q (q (w 0x172a44cc4cd0a4a 0x16ac21d89379396 0x12fa49ec0c91273 0xdd42af494988d2) (w 0x2596363832092bb 0x25a62b588a109f1 0x15c24bac75b0e8d 0x151444c497f8e86)) (q (w 0x219c1ef48998b56 0x26161cd82f910a2 0x13fa4c3c8290ad5 0x15d427c49938a86) (w 0xef44ca85cc9357 0x1c821dec2e30a62 0xc642b845cd8eb6 0x26d645e84da8e43))) (q (q (w 0x1cba4dcc5230bb9 0x1164264472f8e96 0x120422484c29397 0x1036206872893a7) (w 0x1442394c5250b91 0x6142a189e585e6 0x1c8e3a5872293d7 0x169a3a5c41d07a9)) (q (w 0x25d436149ed8a26 0x27be19285730d87 0x97a4f8c059071e 0x107405c85df0b0e) (w 0x13824f9c3b70776 0x97c0ac85871372 0x23b43ac49b984ca 0x27d62c985cb11db))))))) (q (q (q (q (q (q (w 0x20c43aa49f78b56 0xbe42c983e113f3 0x164c4fc83dc93f7 0x219440e49fd8736) (w 0x26361f9898c93ff 0x23562c988d50771 0x1b9a500c5450fc5 0xb741ef84df0cb6)) (q (w 0x143232dc4cd05f2 0x2140a546e7807a 0x280e2c5825c810b 0xc92502c2d70649) (w 0x162c1304a07871e 0x9fe13f80029413 0xc92505c48907dd 0xbe427f4a0d80b2))) (q (q (w 0x28460bf8260941f 0xc8a509c8950be5 0xe3c2a285710d86 0x285e26684fa942b) (w 0x1d621d8c3b11181 0x7b4190475992ea 0x25d62a2856a9183 0xb44356c6af0d59)) (q (w 0x15ca50dc7811433 0x133427e4a1d871e 0x16a42f04a1f85f2 0x7760ee822c9443) (w 0x24f2116c5ab0b95 0x1d6c396493d8736 0x1d6e22983ce8e5b 0x17ba511c4e30bb5)))) (q (q (q (w 0xa743cc4a258b56 0x248c3594a278fb6 0x160c27849238652 0x73416185fe9453) (w 0xb744014a2b92d6 0x8c0f28182945b 0x24e14080928047 0x19da0c1c60b1089)) (q (w 0x5440a341e581a6 0xa0621b83bc828f 0x27c21b4c47906d1 0x188c00143bd844a) (w 0x186630c80028c47 0x712001c6210005 0x1a0c0e246218cfa 0x7f634481fc838b))) (q (q (w 0xca211ac68b0469 0x1b3419446778d96 0x1a0e36883288cfb 0xca2344c6d30651) (w 0x1b5c1a043298daa 0xdae36c836a8683 0x103a345c6f3081d 0x1c5c267440f8dea)) (q (w 0x1b3638d84ce8d97 0x133a368c719099d 0x1d442c044cf8e2a 0xdae3bb836a8b03) (w 0x103a345c7770d15 0x1dac2c0440f8ed6 0x193e388864e8b03 0x19721a0c7110681))))) (q (q (q (q (w 0x1abc0fe465d8d5e 0x18863b1862083fb 0x133a33bc7630ced 0x1d9430c44cf8ec6) (w 0x19f63b2867c8c33 0x19a2330c7530cc1 0x1d4c35946698ea6 0x1ace3a986ba8d5f)) (q (w 0x1cf235dc7530d95 0x1cfc00146cb8e7e 0x71639f81c48007 0x18ea341c73f0d05) (w 0x1c1435a463b8e0a 0x1af638286bc8d6b 0x188a369c7050df9 0x1c1434446238e0a))) (q (q (w 0x1a7e350869e8d13 0x19ba332c6a10cc9 0x14641ab466f8d42 0x1a8646882d486af) (w 0x1b5611982311219 0x1b5e127824902be 0x15d4352882709b9 0x584292898905aa)) (q (w 0x1bce0f485de8db3 0xd342c286f58a7e 0x114c42683cf07aa 0x165444782488dfb) (w 0x165c46782ce8e0b 0x1c5614a86a08e23 0x1c5e11385251439 0xe8c38cc2fb1331)))) (q (q (q (w 0x201238dc3dd07c2 0x89c469473d85ba 0x1d460b982608e7f 0x1b6237ac6f50bb5) (w 0xfb236cc223052e 0xdf404f475381d6 0x1d9614382d48ec7 0x15ca3b5c49b1211)) (q (w 0xb5435487490716 0x4da3bbc2230a4a 0x171a422c2650046 0x209c41984dd0aea) (w 0xe7c1ce890a911f 0x234606483be919f 0x23124c4c38b0649 0x173a4f8c42f0192))) (q (q (w 0xf9c1df496392c6 0x79c29f4a1d8202 0x21ec46f824883cf 0xfd42d248df916e) (w 0x6240c5890c945f 0x28ce2da85fe9463 0x28d629185430ad5 0x28de1c183890651)) (q (w 0x40251cc5870bc1 0x190c0784a3b818a 0x22742b946438006 0x28f61c5889d8956) (w 0x12a2047c237011d 0x24b251fc5710bd6 0x24b62db8493075a 0x2da520c6510e99)))))) (q (q (q (q (q (w 0x42411c83af01e6 0x3241dc40b781b2 0x1c4c3a68a3e9487 0x2fc01a8642947f) (w 0x40407f81a5019a 0x14d2522c67b0ca2 0x1d7239bc6890e6e 0x129a523c59b0c4e)) (q (w 0x292e20f8a4988de 0x2332526c49b1465 0x293e2558573083a 0x28f2528c4910661) (w 0x1d243af88810b6a 0x293a51ec59b0eba 0x22043ae87490716 0x28f4308859b0ebe))) (q (q (w 0x16e42ef4a3d8942 0x294e041809a949f 0x18f252ac07b0295 0x108c52440038006) (w 0xd3401582f08c7b 0x295e07183ce9493 0xd442ef4a5988c2 0x2976361832494b7)) (q (w 0x1f621f1c49907c5 0x2ec3114a3d947a 0x13342a284f894bf 0x69c26c857294c3) (w 0x16c1c5832514c7 0x28f414386a094cb 0x1d24532880094cf 0x1a9c35486751206)))) (q (q (q (w 0x28f41438a6705aa 0x16c16e8324947b 0x2244291856894cf 0x295607a8a5494d3) (w 0x15a2535c3890955 0x2e448b4a6d86ce 0xc9408084ab05ae 0x28f248bc05b0716)) (q (w 0x10b42554a3d8446 0x29c62d5872894df 0x16b41378687146d 0x9be2e785c70956) (w 0x223e292842d111d 0xca42b883670951 0x7ec1374a73946e 0x14940ae856b05a6))) (q (q (w 0x1f542168833111e 0x1d7c44086ad0fb6 0x1d743a487610eae 0x1084539488f8b36) (w 0xe240fd868704de 0x15cc2b5828d0536 0x1f8429282d505a6 0x1ab4111888f0fce)) (q (w 0x1d7c44088330ec2 0x166c3ab875d0e92 0x94178426f947a 0x38c09b83d3069e) (w 0x1d7c4c08a648fc3 0x1d743a487610cf6 0x16bc2e5488f8b36 0x9bc1d3891694cb))))) (q (q (q (q (w 0x22044c087610ca2 0x223a137c59b0ebe 0x9be13787ed0446 0x2a447c38b13b5) (w 0x223a48bc0f301ea 0x9bc40688010a4a 0x27ba447c223147a 0xf4c16b805b0716)) (q (w 0x1f943d283a701c6 0x223c20e842d086a 0x1fc440685250446 0x9be51e826f1002) (w 0x223e0f981f50bdd 0x9924f7c0b90201 0x82448c4a3d84d6 0x29d60e885ce94e7))) (q (q (w 0x29de29882e311b9 0x171a53cc28d14c9 0x14c419a8a7b939e 0xe00180d694fb) (w 0x13f206bc1591479 0x7c450b4a7f806e 0x3340804a8183ea 0x1c8c3ae4a8380a2)) (q (w 0x29fe01a8a7e950b 0x136a543c6510ec1 0xcfc2704a89899a 0x2ec2214a8b8676) (w 0x1a0c4cc86fb017e 0x161c2ef4a8d93a2 0x16cc2f84a8f84c6 0xcfc26d4a91857a)))) (q (q (q (w 0x2a56543859a9527 0xf4a54bc4cd14fd 0x148c2ed4a99874e 0x14cc0e885c89537) (w 0x2a7e15e82ce953b 0x1f724e7c9cf0b91 0x28c0014aa18936 0x2a962e284e09547)) (q (w 0x2a7629989251539 0x17fa53ac1d314e9 0x1440d34aa78c26 0x193c07d4aa982c6) (w 0x40436281a69557 0x2abe4c0875e955b 0x69a558c59b064a 0x38c1e94a47948e))) (q (q (w 0xce446e4ab3874e 0x16cc2f74ab5866a 0xf441a58466956f 0xcd419c88209573) (w 0xc1435989d09577 0x2afe40b80fe957b 0x1a1254fc28d153d 0x28f2560c2130436)) (q (w 0xc9251ec0e30562 0xb02482c4a9120a 0xe9c1f8469d8d3a 0x19444f78a989587) (w 0x12a4482871305ae 0x2b161ce83b693df 0x2b1e4a086a7059d 0xb4a564c9510201))))))))) (q (q (q (q (q (q (q (q (w 0x16e42f04a139426 0x2b3620681a49597 0x136a567c2e10641 0xd2c1784ad191ea) (w 0x25a569c3cf07a2 0xb5c1904ad5829e 0x21e643c83b695af 0xf341e8841d0239)) (q (w 0xf441a58330823b 0x23e41674ad9879e 0x11d4237868891f3 0x11d423789d095b7) (w 0x11fe201847e95bb 0x4761d383f50239 0xf3a56fc49b0fd1 0x1d4a570c3a707ea))) (q (q (w 0x1814448475385e6 0x193449989bc95c7 0xfac17980eb01fe 0x2b961d383f507d2) (w 0x694362c6c501fd 0x2b9657287ce95cf 0x1f545338a450d91 0x2b94522c2230716)) (q (w 0x2412572c26f00b6 0x1f3c1c5811d05ae 0x11ac02d8a4500b6 0x28ca08ec26f15ca) (w 0x14942b9426f8c0a 0x2b9621a84a6948b 0xc12574c58704c1 0xbcc1f84aeb8d72)))) (q (q (q (w 0x205c2544aed81d6 0x10b43ed4aef8202 0x269e21689a695e3 0x171a579c82709b5) (w 0x275416a4af58b5a 0x2bde14d852d13ab 0x66257cc86905a9 0x2bee28685090412)) (q (w 0xf4257ec87d077d 0x21f41dc4aff81ba 0x82c2ae4b01894e 0x2c1651989091607) (w 0x129a52dca5b15c5 0x6742b54b079102 0x2c263a484dd142e 0x17b2585c3af0015))) (q (q (w 0x1bc09b4b0d8b56 0x47608e87d0961f 0x97a588c0810135 0x98a589c0e3054e) (w 0x12a258ac0230b1a 0x2c5e1bf831d06c2 0x129a58cc04d01fd 0x19142554b1b8c8a)) (q (w 0x2c7654082d28c8b 0x14c616d853109b5 0xbc258fc2f307d1 0x1341824b21869a) (w 0x18aa591c325063a 0x1240dc4b25962e 0xd7c1ad84f8964f 0x87e10f82d49653))))) (q (q (q (q (w 0x5a2595c49107d1 0x15dc4fa4b2d83b2 0x1424022850a965f 0xdd418940458bca) (w 0x1d7a280c5011663 0x16ac42c4b339102 0x16ac31848598a8a 0x182c2d246318a8a)) (q (w 0x2cde30485a4966b 0x841a9812b00f1 0x8604b809d03c2 0x4ae29285ab0ed1) (w 0xf520f0c39b11a9 0x1d242b4435388a6 0xe3c52e87168ed3 0x2ce629289ce94bb))) (q (q (w 0x2852280c5010bf5 0xb741904a1585f2 0xee01d86e69677 0x2ce2373c2f9120d) (w 0x2b442e74b39852e 0xf7259ec2970a4a 0x12a2437c4a710de 0x2cce1c585931666)) (q (w 0x15ca59fc8311025 0xe444ed4b418722 0xdcc1894b43844e 0xbdc27c4b4587d6) (w 0x15142f94b478a8e 0x15c44ec84aa9693 0x20d641a85ce9697 0x142a5a6c5390bc1)))) (q (q (q (w 0x13aa031c50900c6 0xfb25a7c51309a2 0x3640054b51874e 0x234616e88d096a7) (w 0x2d5628984d100c5 0x17b25abc5130b45 0x3bc13f4b598a96 0xca438d8b5b81da)) (q (w 0xda41b54b5d93a2 0x214c418854b05ea 0xdae43b84f886d3 0x26923b4c5230ed1) (w 0xcac23249a5899a 0x2d8616b83cc96bf 0x2d8e26682dd117d 0x22b250ac0571429))) (q (q (w 0x15c5034b6587e6 0x20c446c87b096cf 0x2da635f83228f63 0xeea5b5c4530bc5) (w 0x15c4354b6d936a 0x284606f8a1090d7 0x13725b7c6290775 0x37c5a94b71899a)) (q (w 0x10c4295896296a7 0xa6c53a82d492c7 0x16ac43285ee94eb 0x100c20483b890cb) (w 0x27e64fc85968813 0x235a542ca850b25 0x13442c748d7819e 0x2aae555869496e7)))))) (q (q (q (q (q (w 0x2dd61e68029079d 0x99412f8239063d 0x10bc1df431f87a6 0x22e41244b778192) (w 0x2126424826296f3 0xc824fcc9f907bd 0x9225bdc597155e 0x13a41e94b7d81a6)) (q (w 0x2e0623085e096ff 0x182c2da82c51255 0x2e1630588e49707 0x3ea5c3c393098d) (w 0xdcc1f64b899082 0xfd41f54b8b87d6 0x21f643e8b76971b 0x2dde1e7834b07a1))) (q (q (w 0x137a55ccab9079d 0x1682349c6930e46 0x1ab41694b8f8a26 0x2e4e22883d49723) (w 0x2b325cac6090b41 0x54c2634acd80b6 0xfa402183ea972f 0x3d418483ee9733)) (q (w 0xe9c1fa8b989737 0x2e7e0ca850c973b 0x15a25d0c0f507e1 0x602414c4db1052) (w 0x5442614ba38a76 0xd4c27185a0974b 0x15c07f4353909a 0x17ec58185fe909b)))) (q (q (q (w 0x2e9e18483f09607 0xf3a5d4c5851731 0x123c2624bab88aa 0x2ebe1d583ce975b) (w 0x13ba5d8c1eb0a81 0x2de41dd4bb389a2 0x216e151885a96f3 0xf345dac5850bb5)) (q (w 0x25ea5dbc343068e 0x123c5cb497b8536 0x89c1c78570972f 0x2eee0f485409773) (w 0x169a5dec3ad1731 0x88c2b84bbf8a2e 0x2f0e14b85ce9783 0x2f1637689330639))) (q (q (w 0xbbc2eb802904c9 0x1b3c27784ed1262 0x17ca5e3c26702ea 0xf9c07e4bc990e2) (w 0x2f2e23584a887cf 0x13125e6c31307d1 0x2f3e20e846b06fa 0x2a6a2d2c6050b49)) (q (w 0x160254dc4db083a 0x114c1e64bd18486 0x114c303884e97a7 0x2f5e334819097ab) (w 0xb3a5ecc3cb09dd 0xb0c0474bdb852e 0xfac1868b0a811f 0x1ec4494b0b87de))))) (q (q (q (q (w 0x80c2af4893861a 0x5d411b825c97bb 0x27e61cd89f897bf 0x287c17c819f0641) (w 0xcfc2018328833f 0x2f8e1fc85a097c3 0x6325f2c02b0301 0x2f9e27c84fd03f2)) (q (w 0xe1c2e3833b0639 0xaac5654be98a56 0x35413f4acb839a 0xa5c29a4beb8186) (w 0x181c4954bed82c2 0x9d40e64bef8b0a 0x2fc62ef85db03d2 0x95605782550479))) (q (q (w 0x2caa36ac6d50491 0xdec2ae4b2b875a 0xb7426f4bf3841a 0x2a5654a80fa97eb) (w 0x3ea32dc39b0cb5 0x48c04c4ac7958e 0x149426e4123813a 0x1d46072875097ef)) (q (w 0x4025fcc29d0e21 0xf725fdc597150e 0x1634130488d911a 0x2ff60bf82ee84c3) (w 0x9aa0bdc17b0509 0xa1c2f0426b8336 0x15cc350841d0a46 0xe4611383910956)))) (q (q (q (w 0x15c2449c05d1125 0xfdc59b4bff8716 0x300e23588a29803 0x1c3a602c6090b45) (w 0x11cc2f64c078446 0xc42605c5ab1813 0x303e2858c0d86ea 0x30461aa81eb0a7d)) (q (w 0x2f8a609c42b14d5 0x11cc4aa4c158c16 0xdbe1b784c8982f 0x110a60cc5b10b01) (w 0xcdc2b94c1b866e 0xfcc3ad4c1d867e 0xd545d84c1f874e 0x2e361d38b8c9763))) (q (q (w 0x224a1a2c345176d 0x10dc53b489381ea 0x296e2da8a5a976f 0x2a725f6c1d517d9) (w 0x88457b4a9d839e 0xda623c836895ef 0x296a5e3c519178d 0xcdc55a4a5b8c0a)) (q (w 0x29f619b8a7c956b 0xda255dc4371575 0x10ac19443698702 0x31452f4c21883e) (w 0x2a3c2c28b7e94bf 0xac423085df0bc6 0x29241e94b7f81c6 0x22bc54785e30b0a))))))) (q (q (q (q (q (q (w 0x292623080e30562 0x4da5e8cbd10775 0x237c3ab4c119822 0x59c1254c238b32) (w 0x309e3038908984b 0x4da45cc8b9049d 0x22ba614c02302a2 0x137a615c5b7089e)) (q (w 0x23644998723033e 0xe6c4c886db0dc2 0xd342f1419f899a 0xeec5f58c20985b) (w 0x3b41ef4beb9322 0x92a617c2f90746 0xff426146938d26 0x3ec420881e9863))) (q (q (w 0xac27382f09083 0xe2c292883489cf 0x30d617c84f89867 0xc40c64c37899a) (w 0x30ee07683dc9873 0xf6c07682ff1215 0x1c0423e4c3d903e 0xbe41ef47018cfa)) (q (w 0xb6c29384da987f 0x26741db4c418af6 0x2676419887b086e 0x11a621c1cf02d9) (w 0x155c287430f861e 0x311e2fa858e988b 0x1ca2624c5570c05 0xdbc2614925924a)))) (q (q (q (w 0x312e302890886df 0xfc2626c45b0bc1 0x7e42b84c4f8912 0x15dc5ac4c5183e2) (w 0x314e1f98bd296b3 0x2c2a438c8711145 0x3156003848b01e6 0x315e2d884770bd9)) (q (w 0x316623b84791149 0x20b250cca190ee5 0xe4c198482d8462 0x176a62ec39518b7) (w 0xf4a62fc6f50a72 0xcdc2534c618b12 0xdfc4524c638952 0x319e34186fa98cb))) (q (q (w 0xbf427e4c1b9836 0x5ac311866298d3 0x1a04334818c98d7 0x1f7462587da98db) (w 0x31c623c85f298df 0x2c02639c3f71669 0xc7263ac46d083e 0x30b263bc37f05ea)) (q (w 0x740db434b8696 0x31c3cd401d837a 0x15e41964c2d819e 0x7a409b432d8d2e) (w 0x259426d469783d6 0x19dc37b843e92cb 0x92400a8c6a98f3 0xd742b44c7b848e))))) (q (q (q (q (w 0x1d54429854b0bda 0xf6a63ec75d0e92 0xad263fc47905ea 0x1b52640c1c70396) (w 0x93c0778011039e 0x1a72641c0fb0202 0xc3428641c5838a 0x11b44e8469d832a)) (q (w 0xa545be4c8588e2 0x321e16c890a96fb 0x2792644c0e507a5 0xf418849e5830a) (w 0x32360b081a69917 0x20f25d0c30d1741 0x5644974c8f8b56 0x324e32880fc9923))) (q (q (w 0x32565ce83a71799 0x13fa64bc52d1149 0x15f461a4acd959a 0x21de43b88129933) (w 0xc720cfc2dd033d 0x16c5024c9b85f2 0x327601482ee940b 0x13aa64fc5250ad5)) (q (w 0x6625f2c4ed17ca 0xfdc1884ca18082 0x314e1d38c529947 0x329622983a716e9) (w 0x329e41e85751869 0x2ffa441c88312a9 0x1aa43a48ca98a8a 0xa6c4524cab85a6)))) (q (q (q (w 0x32be3308680995b 0x32c62d684250b8d 0x30da659c2970d41 0x1d3265ac7c70ac2) (w 0x32de5ff8b919722 0x69a65cc39b1321 0x20c461f4cbb80b6 0x1d0265ec59b0eaa)) (q (w 0x15244524cbf8d0e 0x330e12282d49983 0x30d2662c5ab0b91 0x21c4383857511b2) (w 0x11cc2a2838b0952 0x258643d8960998f 0xb744af89a70e11 0x188c3364cc9885a))) (q (q (w 0x11ac4aa4ccb97ce 0x23642e68b0892ab 0x13343b3876d0ede 0x15ac164883c9613) (w 0x20cc3a1877d0e52 0x149439588d90e5e 0x237a666c5ab0a8a 0x1b1c18e4ccf819e)) (q (w 0x149c45246c789b6 0x2b2416a4cd18a52 0x334e4ca89909593 0x24044514cd58b8e) (w 0x335e6668a609203 0x1dec2bd872d1869 0xbe42a288a31202 0x336e0b0824699b3)))))) (q (q (q (q (q (w 0x323a032c06512bd 0xfc1894a1b9436 0x13340b08bf699bb 0x337e16e83ba97ef) (w 0x2abe2cb8aaf0645 0x2cb626f8b2d09b5 0x91a670c0bd1215 0x5c5514ce38462)) (q (w 0x9fc35b82e69547 0x33c16e88de99cb 0x122c1f984c099cf 0x243654e890c99d3) (w 0x2b12674c45519d1 0x33ae16e8ac5884a 0x13f2676c2330c85 0x86c0d34cef9462))) (q (q (w 0x2fc07e4cf182ba 0x2a4c2554cf381da 0x308a549c38505b6 0xaf455b4c23819e) (w 0xd6c5ac83da99eb 0x33e6028862299ef 0x69267dc05b0649 0x88c2b94cfd83ee)) (q (w 0x16b420185c699ff 0x12a42108a369a03 0xa3c2e44d03894e 0xce429a4d058b5e) (w 0x34260e888a49a0f 0x15a2685c5ab1145 0x2c62686c57103a6 0x8644524b1981de)))) (q (q (q (w 0x15a41b3862a9a1f 0x344e15d82ce9a23 0x14ac2e383370ad1 0x1d743a487571066) (w 0x345e29285689a2b 0x346615f82bd0d09 0x23268dc39b1339 0x16bc394408d81c2)) (q (w 0x347e2ba84fa9a3b 0x3192690c5451146 0x10c45354c658842 0x7dc0fd84fa94d7) (w 0x349616f83be9a47 0x253a693c1db0ae5 0x18cc43d8b7d0afe 0x12c07780fc929f))) (q (q (w 0x34ae01c81a49a53 0x34b61b3835d0ae1 0x1a12697c6071465 0x188c0fb826d03aa) (w 0x234c35081a5034e 0x15ca698c0f901de 0x285a55dcabb0a56 0x274461e819d06ce)) (q (w 0x29e41da842509be 0x84c10d839b0d0a 0x3344cc8623099a 0x34ce46c8831017e) (w 0xb3a4efc45b13bd 0x16bc146874f04e2 0x3341cd86230d0a 0x101c3a74271817e))))) (q (q (q (q (w 0x34d61b18b0c880f 0x34de34186fb0881 0x2d6c20486ff0881 0x1d5441883df07b6) (w 0xe6c1dc83bb0676 0x34aa69cc75710f6 0x2d6c13f83df0096 0x135c14685c89a57)) (q (w 0x9c434081a30aea 0x266430c86670322 0x2fc06680f901de 0x27d269dc2130436) (w 0x34fe2128d3d8b5a 0x2a326a0c2231a61 0x264417d8ab50806 0x1d5c43d839b14ce))) (q (q (w 0xd84066875f1302 0x34ec6984ab587be 0x1d8433d86ad0eaa 0x1d5c05f80cd1066) (w 0x12c07f4d3b8b32 0x351629985c89a87 0x6426a3c87b19bd 0x35260d181a703e2)) (q (w 0x34e437b83610ced 0xeec19d84090882 0x1d5c43d839b0772 0x2a545ad8c208813) (w 0x21ec1cd83b908e2 0x68a69cc5990eae 0x3bc02583df0072 0x35362d785c89a97)))) (q (q (q (w 0x5b40d281c10321 0x199c3318d491886 0xbe417d86190c46 0x33405f83df00b6) (w 0x1d8433d87551062 0x6926a7c39b0b32 0x69a6a8c1a31886 0xc5c0804d5383aa)) (q (w 0x1d8432883db1aab 0xe6c1dd87551062 0x355e2cc875710f6 0xc5e1ef831701f9) (w 0x34e46acc0130201 0xe6c1dd87610ca2 0x34e62cc875710f6 0xe6c6adc3170775))) (q (q (w 0x357e11385729abb 0x19ec6ab80cd1a81 0x16644fe80ed0ec2 0x1d8432889a09aaf) (w 0x19ec6a04d618b32 0x2ad405f85990ec2 0x16643aa88310736 0x34ec6998d30956b)) (q (w 0x1d8433d875501de 0x2edc05f8833104e 0x8d2698c5990eae 0x1d3c6a582358c46) (w 0xedc53c84d509b2 0xe6c201840b1a02 0x88c695440b9062 0xf7c1b0840b0652)))))))) (q (q (q (q (q (q (q (w 0xe6c55a8bb71a62 0x20cc43d87610cf6 0x16643aa88310eae 0x30c2205c0cf017e) (w 0x346c19444d582a2 0x2ad623b84790b56 0x19ec0678d411a9d 0x102c05f85990ec2)) (q (w 0x19445418d611aae 0x93a205c5990ec2 0x1eb25dbc29302ca 0x33c66f4c318816) (w 0x3512698c39b1a57 0xb140ff4d338536 0x67450b4d3b8aae 0x350633286cc833b))) (q (q (w 0x35320d0c16d0341 0xbd44854d45851a 0x2f5c3404d4f85be 0x109c21c890a97af) (w 0x540d34d5781a2 0x181c4724d63801e 0x35962da87d30f32 0x359e1ad83630ad1)) (q (w 0x35a60ad8293049d 0x17c41b185b10651 0x1ec0234d6b8be6 0x16cc13685f0808f) (w 0x6940fc856c9adb 0x1b443a7456d842a 0x87410a86809adf 0x35ce19f85349ae3)))) (q (q (q (w 0x35d621b842513a1 0x642671c28f19c5 0xbec6a741918cde 0x307469b4d7785b2) (w 0x1d3a60ecd2d0806 0xa7c12742418482 0x100c220429f82b6 0x13c1904a8b9516)) (q (w 0x15146b74d7985f6 0x19c08b45e78bce 0x3060608d569adf 0x6026bdc557184d) (w 0xd7418e4d7d8a72 0x15cc0fa85529aff 0x7640b64d818ad2 0x1d5c43d8cb882db))) (q (q (w 0x30606083ba9973 0x1f3446ac0cf11a9 0x1c041ae8a6c9b07 0x35fa536c5251a02) (w 0xe2c3224d7f86c2 0x361e19e85689b0b 0x2f9a6c4c2c50399 0x2f0c3ed4a7f94fe)) (q (w 0xcc1ef4d8b8f7e 0x2d6c07f827f1b1b 0x91a6c7c39b017e 0xcd41944d918af2) (w 0x1d8432886451b1e 0xedc00b87551062 0xe6c2c9875710f6 0x364e238846d03c2))))) (q (q (q (q (w 0xd741ef80f90645 0x1d54418870106c2 0xe6c2c9875f1302 0x21226cac1e11b26) (w 0xa1c65c87d502ea 0x36546808d3f0a46 0xb5c41981e10172 0x164c3ab887b076e)) (q (w 0xedc16c8c310736 0xe6c2c9875710f6 0x212628a8bb283c3 0x1f5a0f0c1e10fb5) (w 0xd9c27984f90a2a 0x136438087d506c2 0x15e42ba824702b2 0xa5c29185cb1a7e))) (q (q (w 0x102c3d687bf1b16 0x20cc3b086331b26 0xedc16b875511b2 0x7842c9875710f6) (w 0xcf46c54cb98736 0x21ec1db88331972 0xe6c0f085930eae 0xa241498684867b)) (q (w 0xcf406787ca9973 0x164c3ab887b0772 0x1f120f0c39b03c2 0x36442e5433d819e) (w 0x364c6b281e08f97 0x1d5c43d83b90192 0x34fe3ee839b0b32 0x13526c5c2fb07bd)))) (q (q (q (w 0xf5c1d9845b0c0e 0xcf4317846b0b22 0x21ec1dc8d831b26 0xe6c69f85990eae) (w 0xb1462441e183c2 0x3126155886c8c5f 0x194469fc0cd1b1d 0x164c3aa88310ec2)) (q (w 0x34e40f084711842 0x1e1c03783309b07 0x1d7c4c08d7e9b1f 0x10dc20187010b32) (w 0xcc26c9c1e1076a 0x21203ac00b00ea 0xcc403b81cd058a 0x42c084810d00ea))) (q (q (w 0x34b203ac131026e 0x52c0408787044e 0xc3a03bc46b058a 0x14540d981ad00f6) (w 0x13cc3c384f11406 0x1f54291822702ea 0x2c53685691a5a 0xa9c03a80d901be)) (q (w 0x11ac3e9815100ee 0xb5c1b3835d06b2 0x1d243cc8d930776 0x1d74075887b1066) (w 0xd842cc89f90eae 0x10741cd83d70e02 0x78421b8c310806 0x10ec3ed40758fb6)))))) (q (q (q (q (q (w 0x1da203ac1e100ea 0x176c3ae835d06ce 0x10e430385990e02 0x16d42018d650fa6) (w 0x360c0f0841d00ea 0x1de29284e080eb 0x1b1a042c1751091 0x2520d6c2f9099a)) (q (w 0x181c624430f8102 0x1d603a87be8ed3 0x21260f0842d0fa5 0x29b603a80cf1a71) (w 0x10261dd8d590811 0x19443ab887b0736 0x320a624c5990ec2 0x194414a87150432))) (q (q (w 0x31242cc87610c66 0x1d411f8a6d067a 0x42c0e648499092 0xaac09b813100da) (w 0x76432f816a94db 0x642e485d309b2 0x308c382824f0af2 0x102c06780ef01da)) (q (w 0x27e4319883309b3 0x164c14b87610eae 0x1d4201870106c2 0x78421b88490942) (w 0x194443d840893f3 0x33c2cc87610eae 0x128403a839b13f2 0x85c38a44099092)))) (q (q (q (w 0x45c0eb86d500ce 0x266431c8655020e 0xa54416824f0032 0xd841ef80ef01da) (w 0x21ec41883bb0e02 0x1d5c3aa86330cba 0x100c1cd85990ec2 0x1d406988490942)) (q (w 0x19e0f084090872 0x1f7203ac4cd17cd 0x35641dd406780ce 0x34e1cd8d3f16b6) (w 0x34c254835b1841 0x21ec418888107b6 0x1d5c3aa875f0ca2 0x2c6c2c989fd0ec2))) (q (q (w 0x7fa0f0c0670736 0x24642ef42178aae 0xb4654082d08813 0x1b44296821904e1) (w 0xd8c68b85690ae2 0x188c61e832906b6 0x1d8435680cd16b6 0xf6c01b875d0e92)) (q (w 0xe6c2c987551062 0x1f5a138c9fd01da 0x24640098d7b187a 0x177c24783bb0202) (w 0x181c21c84270192 0x10743ed85b51aca 0x18e61cd83db006e 0x9c2207c5ad081d))))) (q (q (q (q (w 0x1d743a482191576 0x1d843568a750d02 0x266432a8105081e 0x20c41ed8037019a) (w 0x3244198a790eaa 0x27f4076887b0772 0x4161cd85990eae 0x10941388d4f0775)) (q (w 0x1d5c43d8105086e 0x1d5441883db006e 0x27f4076839b0b32 0x18e45218d64820b) (w 0x4143e9839b0fb6 0x21ec3b0865113fa 0x16643aa88310eae 0x4160f080670f7e))) (q (q (w 0x302138c37d1759 0x109c1cd82f51aee 0x18cc14b84d88183 0x16643ab88330ec2) (w 0x7860f087d2881f 0x1e6226cc0cf0209 0x181c2c883d709aa 0xecc3ed80c1091e)) (q (w 0x20c41ed840f006e 0xe6c1dc841d0eaa 0x3b42cc875710f6 0x4140f084d913fa) (w 0x10bc3d4406780ce 0x416172890a8183 0x34e25380d31841 0x1f720f0c5490ae1)))) (q (q (q (w 0x2cfc38e406780ce 0x135610c88d2881f 0x318c5ad835b0651 0x11cc06684a91496) (w 0x18e616f8c8689b3 0x195603384730fa5 0x1b4605f80cd04fd 0x1d8432882fb1ab6)) (q (w 0x20c41ef8ab510f6 0x164c3ab839b0eaa 0x316c3c3471580ce 0xcdc086832500ae) (w 0xedc26081310666 0x54422d82b10652 0x209405f86d11aee 0x26043ab887b0736))) (q (q (w 0x11e423b846b0ebe 0xf5c1fe82fb00ce 0x1f6c6ae83b30b22 0x1d5c43d87610ca2) (w 0x164c3aa883107be 0x195632a87150736 0x1b4438ac6390775 0x1d5c43d839b156a)) (q (w 0x19c23c84770b26 0x3072424c0ef01da 0x242e5458169039e 0x98c2b4822f0bcd) (w 0xcdc48587d502ea 0x197c31c83b7067e 0x174c31186ff0652 0x33406486d10562))))))) (q (q (q (q (q (q (w 0x212438a87db104a 0x102c1cd80ed01de 0x1d543ab882710f6 0x30c42c9875d0e92) (w 0x19c23c847708e6 0xcdc18e45e78caa 0x1d8432883168cab 0xe6c1dd87551062)) (q (w 0xc5e2c9875710f6 0x212607680ef0c71 0xeec23c8477062e 0x1d5c43d839b0172) (w 0xc5e2f380670b26 0xc822f3c54d0bdd 0x20c417d83df005e 0x242e3af89810eaa))) (q (q (w 0x109419480cd16b5 0xeec1db85ab1a36 0x164c3ab887b0736 0x363a4fcc06713fa) (w 0x434260848d140e 0xc94098813706fa 0x1f6c07c81510562 0x1d7c4c087d30f32)) (q (w 0xecc2c883d707fa 0xedc20e83bb0172 0x27e41cd875710f6 0xeec1db80a31aae) (w 0x1d7c44080d3006e 0x1d84328875710f6 0xe6c63f83db13fa 0x19c2c987551062)))) (q (q (q (w 0x8d43668c1881a7 0xb7c16e8d7716b6 0x1d5c17c80d301da 0xf6c01b88531522) (w 0x164c3aa88310736 0x34e033831713fa 0x1efa098c1751765 0xe6c46b40d381a6)) (q (w 0x158c166423581a6 0x17244be8d190bde 0x45a18bc5ab052e 0x8c40b5810703ae) (w 0x19745be824f0466 0xa542c987610c66 0x195c1da80d30816 0xcec19486650d06))) (q (q (w 0xb7c033847908ee 0xb32083cd3705ba 0xcec0834117911e 0x19c239847908ee) (w 0x1ab418b80d2820f 0x1d5442988330ec2 0x164c3ab8d1b0d12 0x19c23b84790b56)) (q (w 0x75e2a6856a80cf 0x235403381070469 0x3552033c0d30736 0xf6c3b08651076a) (w 0xe6c2c987551062 0x2352033c23500ce 0x19e06980670736 0x924069c1d502d5))))) (q (q (q (q (w 0x303c28641078496 0x257428542358a2e 0xc82205c5170a1a 0x146460246578d82) (w 0x235628c85a68d07 0xf6a46bc9d90ae1 0x1bbc440881f09b2 0xcec69b44d98736)) (q (w 0xb7402b8a5c93f3 0x1ce039812c93fb 0x168a436c60510d9 0x5c41424a438a2e) (w 0x215e42b8728850b 0x8b252ec0570f21 0x2a0614e843b19a6 0x23a1f3c3e70775))) (q (q (w 0xcc2047c1cd12d6 0xb8c69b496b891a 0x176c1a384c49517 0x16d4303848f0dea) (w 0x25864b089909523 0x30fa55ac4950661 0xbd45b44abb8dd2 0x15144d54b1b86d2)) (q (w 0x2da629c81cc967f 0x1f62100c2010295 0x155c0224bb380ce 0xb143014c0f8a2e) (w 0x23e153808e9833 0x231c391877114f5 0x26464c885250dc2 0x321260ec9c109d9)))) (q (q (q (w 0x10bc4b04c239332 0x30c6356874c92c3 0x22f64dc88bd13e5 0x14fe52d853f15c5) (w 0xbe43ed8cd70fad 0x6da4dcc7d50fae 0x2a0dbc1930452 0x206c06c840b032a)) (q (w 0x6dc15382651406 0x27f454087870f32 0xe6c28b85e50fb6 0x6de3ea8bb31372) (w 0x231c61f80f90775 0x259438e87251062 0x1f5c26682f909b6 0x1f74602851712b2))) (q (q (w 0x102e1cd87db132e 0x6de5d981b70faa 0x25643eb838b0359 0x6b63ed89970fa6) (w 0x26e61c585250d8d 0x169c28b81ad0fa9 0xf5c1d981b707f6 0x3bc6c541b79766)) (q (w 0x231c19483bb0da2 0x1c74392883106d2 0x208c2708437084a 0xe6c3ed840b12b2) (w 0x223c0eb440b85ba 0x5642058bb289c3 0x23fc41e41b7836e 0x324c378440b987e)))))) (q (q (q (q (q (w 0x6de0db87d49047 0x2ecc2d385170359 0xecc1eb81b707f6 0xac445e41ad8faa) (w 0x32d20dbc0b9104a 0x1b6c37088d91266 0xbe40db8b6d0776 0x182c52187d7099a)) (q (w 0x1f5a0dbc2dd0736 0x16943ee8cc7177e 0xecc0db83fb0fa6 0x6b60d68bb307ae) (w 0x1f520dbc1cf0ad5 0x270c27641ad835a 0x1464268813106ae 0x7a447e413182ea))) (q (q (w 0x99427784ed06af 0x22f60ba85191412 0x13bc27680291381 0xeec617863891fb) (w 0x2c43d86ef005a 0x284406c872b0e62 0x1e6461a847908ee 0x16ac49c854519b2)) (q (w 0x2e41cd87db0fba 0x132c50182870fae 0x1a0c45e88fd0b16 0xecc09881750a32) (w 0x169c46583fb0c16 0xf5c1d981ad0a32 0x28400541319766 0x6b630288ca8143)))) (q (q (q (w 0x226a377c2bf1039 0x226e12f8265046e 0x14ac64b48bd854e 0x2c06c879891ff) (w 0x112422c83309383 0x4c609887be9387 0xc440c9855f0a11 0x26d41db49f3846a)) (q (w 0x284654d83b6936b 0xe6c4c8c2dd1321 0x2a6e2ad86029503 0x19c09882670fb1) (w 0x3126177890e8263 0x2c0a62dc9330645 0xe4c487858309a2 0x2e9263fc609072a))) (q (q (w 0x4c43df4c8388b6 0x2ad624e8ab48263 0x2f424dac2dd1369 0x30fc32d86e910f6) (w 0x196e26682dd0736 0x16041dd824309bd 0x45a26fc87b104e 0x59c36a8117857e)) (q (w 0x1b94319824f176e 0x339c1dd86a50ef2 0x207c6b3870097a3 0x1dbc418874907be) (w 0x15aa643c39b0ece 0x2d6c10c83290a9e 0x1d240b381650daa 0x1dcc3b786910c66))))) (q (q (q (q (w 0x8640eb469181de 0x229418083da83af 0x8c40eb86d518b2 0x13407e43018492) (w 0x339c5e8864901de 0x4c2649c39b05ba 0x1a446434c97819e 0x2edc21282e50602)) (q (w 0x325c4e682810776 0x18cc41888890e92 0x1dcc3b3876d0ede 0x149414b839b0e52) (w 0x1cf45b642818262 0xa042ba85ab019e 0x1824250839b0a4a 0xbcc1ed42818262))) (q (q (w 0x231c51683ba8603 0x2042348c2490d2a 0x182409880cf1926 0x1cf42bc86908e7b) (w 0xa0409880cf0736 0x150c28746919766 0x273617c8a608e7b 0xe6c51687a10775)) (q (w 0x90436d47a1819e 0x1a02120c3bb117e 0x309426b899903ae 0x15f431987490496) (w 0x3b407786e50dc2 0x28b43d083bb0482 0xa0406788110736 0xa241498bb30c12)))) (q (q (q (w 0x1c8226bc1310d22 0x3f41ef82190a9a 0x20c41b48749114a 0x1b6c37085270ca2) (w 0x28b41dd8b6d0dca 0x15d409880cf0736 0xca2390c8110b62 0x149c1b487a196b6)) (q (w 0x1a4c5b686db02ce 0x33c1cd8a2d0776 0x15e42ba85b10e42 0x1a44149828909ae) (w 0x2ecc14086091022 0x23fc0a142818262 0xafc15e84791066 0x30fc2058cd90dd2))) (q (q (w 0xa043ea440b8b56 0x52c5f986028503 0x1a4643a874689af 0x20c432788c71ab9) (w 0x1502390c68d0d2a 0x13bc276834d0d2e 0x26540a1487591fa 0x13b416b85230776)) (q (w 0x5642688c8789de 0x1c84205824f0fae 0x10942d582970736 0x14c32b440b8f06) (w 0x35d431c8999199e 0xa5c17c8cd908f2 0x195e3c184250b56 0x1a541b488c70e29)))))))))) (q (q (q (q (w 0x321c0ac824f0d1a 0x3bc32b87d709a2 0x1e0c212840b01da 0xa5c11f839b1352) (w 0x237a205c5ab0262 0x146420546578032 0x2ecc30482810fba 0x1b043e342818fb6)) (q (w 0x26c414087d2990f 0x2292140c7db0262 0x2ec409b4c938a96 0x10dc21288a4996b) (w 0xe2c30e881299a7 0x204c2ba836a8c3b 0x268a1b5ccd905f2 0x89c56449a38586))) (q (q (w 0xe543c88ce780ae 0x130c1b784850662 0x1e940a883fd0992 0x1fe43c1841d0876) (w 0xa5c14083d70766 0x4c403380cf101a 0x19c40681311362 0x34e624183309a2f)) (q (w 0x2de269fc72b1869 0x149416e8b6d0afa 0x2e926a7c0cf0736 0xa5c6a74ba5891e) (w 0x4340974d4f8262 0xbbc0128c5d0052 0x339c3c38c7f072a 0x1f742478151098a)))) (w 0xcb4205841d0f32 0xecc3ea85190f06 0xa5c0678d170502 0xa063ed8d4f0262)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389360799403214108672004),(14,8560118009301034123397),(16,66800826099900788803485832),(17,125355601207437),(29,1044962122310688903),(34,9408961004756541432034),(35,7305658333200229924999),(49,9187550532977523703905),(50,53332488126472),(51,8120885333),(56,85768417288277),(57,56825896815999337094086789),(58,108209708004950944006864902),(59,1603350193599184932),(66,1040457421158785193),(68,3579091736498750930966),(69,22078996488),(70,8449599696438547423365),(71,1148517422460141725),(72,53331011903508),(73,12081062043),(80,8993669139),(86,9371945884229978734734),(88,180333128196166),(90,436899746758688776),(91,118209647976595),(96,9371648620262064889941),(105,10773348932546904498180),(107,9150431836806961070117),(123,62870636653085369849487502),(130,250091091902885959773685170182),(131,762659319474213650280250245124),(135,9224371956933029240979),(139,14094753694022032130095),(141,9371909852130196578344),(142,1026920227353051177),(145,62870636581021727692275848),(149,4686036005155565453360),(152,92914571714612),(161,1711436586065690677),(163,8301953676907440742550),(166,15385147558008749203476),(182,10773389486384832880644),(189,9335097462319832539309),(193,1139547610023633080),(200,1842028325774876678),(206,108202919603131817482592293),(207,3800484193329906098217),(208,6004316229888901275515296751599620),(214,9408979025202364457129),(219,1657385143259996197),(223,109413085282471),(226,567488191557648428),(235,202318663221295),(238,97318457376933),(239,8560320698775009263749),(240,1657381293090275375),(242,563017029335293981),(243,130307430383781),(246,1481731012152557588),(254,130870278536229392593764366),(255,1153061709319880894),(256,8191151602079091572878),(258,136903762042976),(259,176478126571600),(267,9445881522747994521775),(271,175925887344657),(278,1711437685778513980),(282,75264155684703894810968198),(288,2474704065155258334920596617863188),(297,436900846740488214),(298,102266997989525),(304,950360688592978068),(309,16644513833),(311,1148557009912316094),(312,9445881507354093289553),(317,18790817814),(319,224851335888900),(320,1135030812497600597),(321,124258908332187),(322,9335097462319832473769),(335,11363433064927097757716),(339,103915996954781),(341,139100905914525),(345,139103053660317),(347,1135011022027194523),(355,1720444882952634419),(360,108210667235642776366841903),(384,1540340480276619346),(391,6494042131851214160008),(395,122115602805093649527840821),(399,544758000333941088814342766726),(404,224306412503116),(406,562997787881807901),(414,1008905279020638229),(416,129661279064764051601522700),(418,9445872495206566863053),(421,1153060606586691772),(425,5192923331458787924176897320853652),(427,138554371514557),(436,227057674674255),(437,4685968447312394641490),(439,9445746396616225054880),(456,111234163051921928396480529),(472,4612231000717047078932),(478,59378191638545),(482,71636714075510014758789289),(497,14967038156),(499,3136315825084940058632),(515,15237452008780970213426),(516,9445872513898734067886),(518,2941225),(519,1607841698129043538),(523,1017933926738911410),(524,8117553784115428565140),(575,12913288357382778961998),(591,1387154318989631508),(615,213861857525859),(618,8120680495),(619,77078245408419437501218966),(620,129661980063564547953958933),(623,1032478868728189097843257540661),(624,14094969866804146307119),(627,128106796458149),(640,77380661420841873899577478),(641,26391030841364),(642,8302025743849005645984),(643,990910679572709445),(664,1603350193599430733),(671,9408979025202096079020),(690,21542125576),(694,111232096363470263503101960),(704,1878068121400131634),(722,1148557009912266936),(735,201766424133708),(736,436899746759098376),(742,3449189),(745,213856219611140),(755,1720444884831682607),(763,1157563659545469103),(778,4685909894469455069254),(779,3579060210201847570461),(780,216055242866692),(781,153935184723973),(782,3800466180031243804754),(783,192970331111500),(784,213858904293420),(785,222652312633348),(786,3318039),(787,3481897),(788,1603340847750471748),(789,4649007398023202455628),(790,1179697),(791,1148555359436914863),(792,4686036004056188305456),(793,3547445),(794,1661854653530554376),(795,32988570238996),(796,3320796782121629925382),(797,3318029),(798,1585336894333083677),(800,3252503),(801,387322213545590788),(802,66526963794000),(805,972895731307806868),(807,3514649),(808,3547417),(809,175930249445405),(810,1477231810236170308),(811,126033652911562739270451205),(812,10920927384338228887560),(813,36876037982436770821087254),(814,3547421),(816,3252517),(818,3350821),(820,3252519),(821,3285287),(823,3350823),(826,3449129),(827,213861052039244),(829,3547433),(830,216060075294796),(831,8117414157133615890579),(832,217707194990636),(833,9408960999808268959913),(834,222105241501740),(835,224854020571180),(836,222657145061452),(837,124826092304153396034289690),(839,1603340847750209572),(840,3023157),(841,30528992813381748808515604),(843,8744747577974843482260),(846,8560329705974398263431),(847,3350847),(848,8120664112),(854,3547457),(855,3252549),(857,3252551),(858,3318085),(861,218259904036963),(862,3318087),(865,3023177),(866,19931512840),(867,3984951637365066612804),(869,3285359),(870,224307217989731),(871,1121523864994226360),(872,224855832305670),(873,3318109),(874,762589200042650530362150666244),(875,762589200042650530363560067078),(876,68726255165481),(878,22884458516),(879,8523404687681584226503),(881,11400650838089163833364),(883,3800466180030908203016),(885,3449175),(887,1720444885033271343),(889,9445872513899875238061),(890,9445872513899271258316),(894,77380587534781988810170516),(896,4649011904371877331020),(898,544968543817842708),(903,162730942472230),(904,8120680508),(906,841826430681315746670199324678),(907,202318528946193),(908,1787976885586771972),(909,14648255077280829849604),(911,1950105371452784676),(912,1391660119317725204),(913,3481957),(916,1711436586065633340),(918,3449191),(919,3481959),(922,3285357),(923,37480722248671019093557292),(926,1044962120431878255),(927,8120680465),(932,3481969),(933,972894630654935133),(935,1860053722890649650),(936,7859141737249454235781),(937,972895731105456151),(940,3088753),(941,9335065929974743187604),(945,6493974569610130817105),(946,21476384816),(948,9408979012007419560093),(949,1153061709319880919),(954,1612349146651058246),(955,563005485268566057),(961,68725651447861),(976,3320805789321354469380),(984,15237506057473788264470),(989,1387155418031472676),(993,180324605132841),(995,1477236208819634246),(997,114859316620739711664037924),(1008,564567156693471044646867304605),(1033,1540287703718486098),(1034,12618036870511105556559),(1035,2892057),(1036,828761848849604741),(1037,6936804533563372576901),(1038,1720444885033271358),(1039,1540282755446382614),(1040,114860497212369227316109380),(1041,188567720722440),(1042,10469679125),(1043,3416421),(1044,4058770140507771895876),(1045,423386198426435592),(1046,1387155418501308469),(1047,9408812373322977894598),(1048,3383639),(1049,3416445),(1050,4612172460519632535612),(1051,37783433354953239219109968),(1052,4612235516962065334364),(1053,1071984270166614182),(1054,1720444884832018494),(1055,1153061708313116883),(1056,423386199433068564),(1057,1265563178176757782),(1058,4624934140076169162931527503552660),(1059,959353042293014660),(1060,3320805793169779761175),(1061,1130524467246309524),(1062,18790662161),(1063,1153061709319864540),(1064,1531274456680013844),(1065,3383679),(1066,3137917),(1067,1661896990164557884),(1068,4686036004056188289104),(1069,1387177408264028189),(1070,169330361147421),(1071,1148557009912430812),(1072,71334740735372763992096820),(1073,1612349146651205702),(1074,572025880273862718),(1075,2810197),(1076,3121473),(1077,22012280849),(1078,1148557009912299708),(1079,3579091739247999860758),(1080,4686022490508124471376),(1081,1148557009912398040),(1082,5111741693517791455449574748192925),(1083,1616848897383784530),(1084,107606942186586264648056868),(1085,3416405),(1086,1589824000480542749),(1087,3448953),(1088,3514721),(1089,21542740062),(1090,176478126587984),(1091,279256165802983444),(1092,3449173),(1093,1013428677844287638),(1094,115465033918161135642271766),(1095,1720444884831576111),(1096,1153061709319864508),(1097,1040449722765156487),(1098,3137857),(1099,1148557008301686972),(1100,4686036001307274739750),(1101,6936804533563708219540),(1102,911230263721344474257608540208),(1103,7674638264415596716168),(1104,3023207),(1105,1720444884832018526),(1106,3320765255823988736044),(1107,846777897163399315),(1108,959370087072440467),(1109,959366236432547972),(1110,990910679707459732),(1111,9445872513898734067869),(1112,21476401200),(1113,9335025395928627650708),(1114,121510330744989),(1115,3416373),(1116,1535760461839237140),(1117,25692699239112873404039188),(1118,6789217066326523355284),(1119,30528992889958886600376340),(1120,3136315826187538694152),(1121,454896551270359060),(1122,3579082728199984545812),(1123,3514709),(1124,1148557009912398008),(1125,1153058409375244457),(1126,1153060607593250925),(1127,3136320334185749331972),(1128,1531279404817883165),(1129,8120680496),(1130,1121522215793655977),(1131,194071184932912),(1132,3383655),(1133,9335052421375286984858),(1134,15385071001765033975876),(1135,15384967400829514850324),(1136,1121523316177813670),(1137,70126220762169645747732615),(1138,9445872513899069612189),(1139,3121461),(1140,66497856833787026402869393),(1141,187472101801992),(1142,3121529),(1143,117110136283270),(1144,1445688469291941908),(1145,21475328041),(1146,3121509),(1147,21475344425),(1148,563017030878871612),(1149,2793769),(1150,8560320698774942154901),(1151,4612176960270029504558),(1152,38387896242240905932324934),(1153,3449161),(1154,436900846270709768),(1155,436900846270726152),(1156,1153061709319880926),(1157,1697904893777969159),(1158,63145550647117941295935112918241165316),(1159,9298203974172413624516),(1160,76171071437359852419358856),(1161,414377900465373204),(1162,8302007728900404797638),(1163,14429642884),(1164,139100905971886),(1165,4612235510914550038588),(1166,4612235510914415722556),(1167,1333121018595975206),(1168,1013430327178879174),(1169,178676679950412),(1170,114861087508179586625536036),(1171,12618144956902162448454),(1172,13135613059885548470292),(1173,1153061709118447806),(1174,139102919516317),(1175,1062975421308764229),(1176,9335097462319832735908),(1177,3481929),(1178,436895897662758932),(1179,37783433282889047305846804),(1180,38388006841633956014825492),(1181,1062977070778040389),(1182,4686035992510107975709),(1183,3121495),(1184,3449113),(1185,102770058244436240212721684),(1186,27649646686),(1187,3579091739247999860806),(1188,42540407589477549259031706479166587036),(1189,1711437685778645084),(1190,1139534965237235890),(1191,15976758422209103831069),(1192,2629913),(1193,9445854489604888641748),(1194,23624147041),(1195,572025878931578972),(1196,15301845101),(1197,1540282755446382662),(1198,139654017376430),(1199,23623114844),(1200,454916894383292445),(1201,68725986926652),(1202,3984951637364395507720),(1203,1153058409375523029),(1204,4058770141607283441712),(1205,123710025187532),(1206,563017030878797872),(1207,436887649513685000),(1208,18790645765),(1209,18790916101),(1210,1657394489109307440),(1211,139103053717710),(1212,18791718932),(1213,208915598884909),(1214,1711436586065240109),(1215,226506777952304),(1216,3514697),(1217,2695465),(1218,3800443658184345960468),(1219,196270208417840),(1220,180326417072136),(1221,180325276237865),(1222,1013431976379195542),(1223,1531279404817883156),(1224,563005484933226578),(1225,1612420065150943270),(1226,3121493),(1227,15301517381),(1228,218254266122244),(1229,53332622753860),(1230,15385147574503101579341),(1231,1711436586065633372),(1232,18790817812),(1233,9408839379524223475862),(1234,1603350193733673028),(1235,15385147562959034818628),(1236,12080291861),(1237,1612356293946564678),(1238,436899746759098436),(1239,1531305793096949828),(1240,68725986992181),(1241,99517815898244),(1242,3984951637365872042066),(1243,1040433780048076967),(1244,4612140935872332218436),(1245,180326417088520),(1246,180326417088553),(1247,1711498158918287452),(1248,815233455163998236),(1249,123709890871453),(1250,98964435902549),(1251,180326417088580),(1252,1130506872711053460),(1253,77379554463061318959366301),(1254,1612358492500041815),(1255,114861087508179586625601596),(1256,217709342736460),(1257,77379554476576516559077533),(1258,563009333223718960),(1259,1711436584052219964),(1260,3023201),(1261,486442092244631600),(1262,53332488536072),(1263,77380587521246997182128276),(1264,454916894853079110),(1265,1148538865957093533),(1266,1071983720074371111),(1267,141304224751742),(1268,2695449),(1269,1040455766186188839),(1270,1121523316177961144),(1271,66498853138076352968785928),(1272,436895898468384797),(1273,5152348603593309358401224892031110),(1274,563017031751532604),(1275,572025880273715260),(1276,37480242601799905253564444),(1277,544992186069606422),(1278,68726255427601),(1279,572025880273731646),(1280,1035944471051493460),(1281,1022420481855627428),(1282,180333128056873),(1283,180324470497288),(1284,1022418282630906004),(1285,9408852906269715513494),(1286,1477224662806372369),(1287,1612349146651090982),(1288,59157542465595771808195836590479261764),(1289,572017632124321840),(1290,572013783363747857),(1291,1612349146651205670),(1292,209461126332464),(1293,4686036001304657494064),(1294,414377899525832712),(1295,1612345298226176038),(1296,1139540462862303355),(1297,77380587633865579531305157),(1298,1720444885033402430),(1299,16912711741),(1300,1130533264211607716),(1301,1153061707238981804),(1302,1135032458745126981),(1303,1153058408234655928),(1304,31131979875570177766735876),(1305,1153061709319749822),(1306,202326180470832),(1307,224306882363473),(1308,1139540462862303411),(1309,153933574111237),(1310,76473708635052092945629341),(1311,15938558890169411821616),(1312,3023129),(1313,1153058409308160169),(1314,1657393389127729200),(1315,544961945942654984),(1316,9445872501803636400285),(1317,1585336894333083733),(1318,1153061709319692478),(1319,1153060607593251003),(1320,1148540514956067020),(1321,7674777876553801015436),(1322,8191322747111268819079),(1323,8117540287063797440669),(1324,9335025395928627847325),(1325,1148557009912176828),(1326,136349106503689),(1327,222653050953734),(1328,1612358492500041798),(1329,911213333151293993680575471624),(1330,1711436584052031547),(1331,1477236208819634217),(1332,111230621286068629181153360),(1333,193522435891277),(1334,76472675441732034132869265),(1335,1585335794821406800),(1336,1711437685778587708),(1337,1139542110049312935),(1338,1711543788650594349),(1339,15385147562958699274317),(1340,208915598639163),(1341,114861087508179586625798212),(1342,14021128846212858519629),(1343,108209708004949294739423255),(1344,563005484933242965),(1345,153937332477957),(1346,2924665),(1347,3088665),(1348,1603340847884836932),(1349,2515268883758393949904499894689820),(1350,307037240588845604124800106500),(1351,77380587498732848476881044),(1352,9408979013657022922912),(1353,13135667103081949831245),(1354,8120352788),(1355,1612345298225651719),(1356,990910129817288852),(1357,9408965499558397722799),(1358,14021128846212858257453),(1359,175930384293947),(1360,14967038078),(1361,25389988096791959916683270),(1362,107599010086635118155767844),(1363,77078319285482020820205758),(1364,1333121018260430853),(1365,20736819220),(1366,216195324518236168),(1367,66525822763016),(1368,66525822746632),(1369,8117535783463230546077),(1370,17114587340),(1371,1720444884026376251),(1372,623989487689483388551901184148),(1373,1873554075674099734),(1374,30830929201458765682499590),(1375,23689609224),(1376,222105241526313),(1377,999917329072046230),(1378,1531292598890307652),(1379,34088887173140),(1380,32988570222600),(1381,9335115471767049961629),(1382,4058747605463849050150),(1383,1477236207812411397),(1384,1715930838434857028),(1385,8412688192243149996164),(1386,7674552679528794259592),(1387,180333127974920),(1388,8043753310768959438996),(1389,1824027674583752780),(1390,1783495277937418316),(1391,1004420928631717972),(1392,1121517267924459668),(1393,1148557009912430780),(1394,1585335794821480477),(1395,216195324652470280),(1396,1130504673687797908),(1397,14462706768234515324934),(1398,999917328869679127),(1399,436900846270316552),(1400,138544975421525),(1401,1878060425020194884),(1402,1711436585126035547),(1403,8389361709),(1404,25568968752),(1405,8560329705973257404550),(1406,1589821251701473300),(1407,7969952822025031950483),(1408,3579091739247865643028),(1409,9445881521098660233422),(1410,9445881522747927675086),(1411,235851754487900),(1412,14056914439506230026281),(1413,8523395679932774531204),(1414,1720444885033402462),(1415,66498484090639526938181777),(1416,7674638264415596716172),(1417,7859141737249454276765),(1418,68916557090809215412502669),(1419,1585447395251576900),(1420,18791194631),(1421,572004986801217544),(1422,13209309965288424849455),(1423,999917878962176071),(1424,130307430326404),(1425,99143944944950097314693188),(1426,7140220307235901612792333329858628),(1427,8560081976655523119113),(1428,1612345298024800335),(1429,1148538315999994054),(1430,881501563282706316697627066372),(1431,563016480049487932),(1432,131407076188294),(1433,8120967262),(1434,1139547610023657656),(1435,1148554809278398648),(1436,14021128846212858413109),(1437,1477236208819552264),(1438,4612140935871996657717),(1439,1612358493842235462),(1440,1657384043010195473),(1441,59380138213393),(1442,69521204589670402033369222),(1443,196819494387791),(1444,1720444883556876350),(1445,495449291499372592),(1446,9335178527112722612397),(1447,1121526065091354820),(1448,972895731307823254),(1449,99516339626118),(1450,1121527164602982497),(1451,1153058409308528824),(1452,1720444882952806479),(1453,224855966539780),(1454,103366625970308452287348740),(1455,8265136760400524206236),(1456,990910679573217349),(1457,3800484189481279455252),(1458,1013430876867567764),(1459,22012264465),(1460,1139541013222080686),(1461,9445872506202488479932),(1462,32644723813297375276466196),(1463,107606942218116409841975316),(1464,1603340847884836900),(1465,1126026915805282482),(1466,990910679573217413),(1467,972894631594926228),(1468,25692699239116721896177684),(1469,66525151657992),(1470,1387155418031472669),(1471,9445872502353392214173),(1472,9335178530960543547549),(1473,1148557009912340655),(1474,9335178538108174377117),(1475,77379554490087314904318097),(1476,23018520596),(1477,972895731106570390),(1478,1121518367436087446),(1479,1153058409308528856),(1480,24763678768),(1481,8302007727800557535380),(1482,1148554809748234456),(1483,9445881507353825247377),(1484,999917878962176135),(1485,999917878962151559),(1486,1121518367436087431),(1487,8560329705973257412743),(1488,1040453574143393927),(1489,71637304344289428509073540),(1490,9445881507354093748381),(1491,8191322758109539254407),(1492,1130525566757953671),(1493,8302007727800892760212),(1494,9445881507354093682848),(1495,990910679572709523),(1496,16913375373),(1497,16643711061),(1498,1153060608667254995),(1499,1387164214124453908),(1500,24696963089),(1501,138554371571901),(1502,999919528296767623),(1503,1121523315305283753),(1504,202317522141225),(1505,1711436585126035509),(1506,188571613446212),(1507,636377653938286083874718392489),(1508,4685968444013859700798),(1509,193529012559952),(1510,69521425955105635693084806),(1511,9445746363622755115089),(1512,21103969137146765621025590898126389254),(1513,9335065929974743187652),(1514,1148557009039925461),(1515,3763397025106856566790),(1516,70126147164367078200475797),(1517,175930249560117),(1518,139654017433777),(1519,8449455565305607004329),(1520,1837528577726980174),(1521,1153058409375604949),(1522,71335183677961894102401192),(1523,108209708004949294739423238),(1524,14021002745424701399110),(1525,6896269358449091032442938132439046),(1526,110016271317446433922424869),(1527,1148557008301613246),(1528,9445872513898734149806),(1529,16040902799),(1530,1603336999258464292),(1531,13134644787066249322537),(1532,68727597416477),(1533,8120336392),(1534,8449563661043385147557),(1535,202317522280496),(1536,1148554809278390456),(1537,1720497661725851751),(1538,1148554809748234424),(1539,19864559654),(1540,14093884496544365551703),(1541,14093884498193632993367),(1542,131406002446470),(1543,9408961000907847622825),(1544,71637267518359673010102420),(1545,193520556744781),(1546,1139547610493493461),(1547,193522570109015),(1548,1148555359906676911),(1549,307037240588872628475169177628),(1550,70126147164364328347664516),(1551,1139534415213011092),(1552,1837521980522930254),(1553,29319956398883712532529156),(1554,11363649242107861958661),(1555,1148557009174143198),(1556,564568668108900889777277214868),(1557,1153060607526084765),(1558,116558701961237),(1559,188023401275411),(1560,3023169),(1561,563005485268828220),(1562,1612349146651181143),(1563,1612349146651205719),(1564,1324083581899038729),(1565,1540282755446358035),(1566,56826586140754261115400559110198968324),(1567,1540287703248683030),(1568,195719848419405),(1569,10773348927599706152964),(1570,9408884439712303276198),(1571,9482775003198496850098),(1572,76170886956420412948971652),(1573,1148557009912447198),(1574,9335178530961348853917),(1575,9408852905719624155286),(1576,202315508604967),(1577,1139534415213011140),(1578,1040455223477985427),(1579,1720444884026613847),(1580,38386900045993434027507756),(1581,233651590184968),(1582,123709689569425),(1583,9445872513898734256301),(1584,1022438075987951764),(1585,193520556818509),(1586,309514329703929954547395837996),(1587,191870819483724),(1588,1612345298024448007),(1589,30224768984008543076139012),(1590,2140029502325107515398),(1591,1121527163998158972),(1592,14093884489945752133694),(1593,1139547610023649464),(1594,3579078225700204462100),(1595,1477234009930588228),(1596,29017651170518961356374044),(1597,6247229764068414440926157362839558),(1598,1697926886695206991),(1600,103915929854108),(1601,9445872500154973225117),(1602,1783478785128718412),(1603,1873552976028237894),(1604,8117526774614708363397),(1605,117661570228361),(1606,10920927384338698674184),(1607,1720444885033345086),(1608,1062975421307985957),(1609,38387490355314591615270956),(1610,75264118773202451481403598),(1611,92914571714581),(1612,1612349146651090995),(1613,1477237308465479748),(1614,116561924366485),(1615,1657393389731881008),(1616,95668787273879),(1617,9187491977934352736390),(1618,9335065929974877429893),(1619,115465624213971494951903294),(1620,1657394488773713968),(1621,572013784034951216),(1622,37782252628212985899728942),(1623,161082346160172),(1624,1711436585126027349),(1625,68727597342768),(1626,76171071383307859187179668),(1627,60479649595440),(1628,222105442885678),(1629,162730942472228),(1630,544992185599803414),(1631,201764276387884),(1632,33551491928951996283306028),(1633,1441181021038223381),(1634,1711437685778645052),(1635,69825901371479),(1636,68726255525973),(1637,886396201584064465941450244100),(1638,1616862093603823717),(1639,1878047778421571637),(1640,4021845121114304888878),(1641,37782363340203724858834988),(1642,37783433354955438108090450),(1643,572025879065829446),(1644,572024229798330455),(1645,11363649245956354228265),(1646,126457663250575),(1647,1531279404348096532),(1648,27203708975707365268570116),(1649,1387177408666705956),(1650,30226244885681618611650564),(1651,4026695697),(1652,8302003224201131196573),(1653,1531292599561445461),(1654,3173078699497383575556),(1655,7261357683376656186071449692422148),(1656,1333121018059104264),(1657,1261055730123956232),(1658,210015244632123),(1659,115465033918152339079438415),(1660,1823980390281453574),(1661,180325276221481),(1662,10920756244804012417032),(1663,202317387923497),(1664,1711436585126060123),(1665,1837662170403053662),(1666,1711436585125765173),(1667,13429788191944442781740),(1668,27203708975711765798461486),(1669,1720444885033345118),(1670,202317522141229),(1671,3320765255823988760620),(1672,911161954062282354514417287244),(1673,21476401212),(1674,1697925787183595597),(1676,222109872152620),(1677,15385147574503235821645),(1678,1711436584656011323),(1679,1612356293946564646),(1680,14094924830806597419046),(1681,1612345298024652847),(1682,1531274456545263621),(1683,1657368647431487533),(1684,1261055727171174407),(1685,1531279404348096565),(1686,202316515500080),(1687,1148557008301703358),(1688,1531279404482338869),(1689,1711436586065633325),(1690,14093884498192559104071),(1691,37480242601799905253621788),(1692,1148541615004565708),(1693,1153061709319823535),(1694,563016480049553468),(1695,1873557925038669911),(1696,161085299392611),(1697,153934379532295),(1698,208915598770235),(1699,1878056575655624724),(1700,89471357796387604540751878),(1701,103374078441400680801665031),(1702,1711436585125773371),(1704,732948758531360015135107252228),(1705,10920747237604623458312),(1711,202317387923473),(1712,8120508436),(1713,1333091880732368901),(1714,1148557005347880988),(1715,202317387915335),(1716,1387137825308483604),(1717,123324527485173324740878398),(1718,1720444882952626235),(1719,47193029724323313617874886896212115460),(1720,217707195015209),(1721,13429788191944442880044),(1724,1477228511097069575),(1725,9408979015306290380975),(1726,76473302878739515617616004),(1727,180326282944580),(1728,111234678988720772987093070),(1730,8120967260),(1731,1657385141381210181),(1732,140200551858348),(1734,12617964804666367746055),(1736,1387176309222187044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4a205cccd1399 0xa040988c7f9362 0x19a464242818fb6 0x1cf6179873c9a2f) (w 0x31dc3e382fb17d5 0xee416c8d3697d7 0x2a2c1dc4d378776 0x22dc43d8b7d0776)) (q (w 0x41617181049517 0x3ea6a7c0810399 0x9045e84d5587b2 0x414120c57d0af2) (w 0x149c0eb4bd18466 0x9fc4cc83290d02 0xa4c1448633184a 0x4141dd8b790dca))) (q (q (w 0x1ba46c680fc820b 0x34625bcc0ef0c92 0x14c3d04d578c46 0x24cc18e8321070e) (w 0xe6c31c83bb0dc2 0x356e1ec8d5981da 0x1ba2611cc131845 0x33c1cd881f1a8e)) (q (w 0x1d140824d478262 0xb52082cbd11516 0x34643528a8b8442 0xa545be8887116e) (w 0x2d6c31186ff0882 0xe6c1dd83b905ca 0x1bfe07780ed019e 0x33dc63882c90ae1)))) (q (q (q (w 0x20c442987490492 0x1b9436d86e10c66 0x4142a583270dfe 0x33c6a380ed01de) (w 0xe6c09882810b86 0x63c10c81fc8dff 0x30f43428d1906ca 0x1bac3338bb707b6)) (q (w 0x1dec30c86230c66 0x9042f682e50f02 0x152c37f85790462 0x66c1cd8105064e) (w 0x4c406782810b86 0x63e6a380ef01da 0x2edc6128d570be1 0x1b9436d863310a6))) (q (q (w 0x3bc07680cf1a62 0xb7412041fd8b62 0x351c077818f03fa 0x63e09880cf0736) (w 0x1da20fec2271681 0xb142ff424188b6 0xc9e2da85df0556 0x2ad21b2c5391121)) (q (w 0x16d419385db0a6e 0x1bfe008824e864f 0xa045d9860b0fa5 0x11cc4f382808ed3) (w 0x1c525a0cbb30ed2 0x1c24383887b06d2 0xe6c63a838b0952 0x1c5642080ed01de))))) (q (q (q (q (w 0x4c43b48b41019e 0x2ecc14086050fba 0xdae2a2836a8ed3 0x21061cd8b89187d) (w 0x2f9c2be84cd020d 0x14c31186630cda 0x18cc46c89330642 0xeec37286db0dc2)) (q (w 0x210407680ef0c72 0x3b407d4b4185f2 0x21ec3288b79020a 0xe6c16e83bb0dca) (w 0x325c23b84790b86 0xf7a082c1310502 0x20c45bc8d551ab2 0x1b9436d887b0ca2))) (q (q (w 0x1c841274b898736 0xca414a815916b6 0xb6416f89f909de 0x2e241dd83b905ae) (w 0x145c08287d509a2 0x11e42e1839b0fae 0xa045d98c9708ee 0x11e423b8b410262)) (q (w 0x325c098819b0736 0x16dc15a85de820b 0x10c19881cb028e 0x8d4185895d0416) (w 0x14dc0d488e10a16 0x10745a784ef0a72 0xf5c1dd83b905ae 0x134452185170736)))) (q (q (q (w 0x1e1c0a9814a828f 0x2ee4246837b0576 0x6542a189f30be6 0x3ac17988e10a12) (w 0x214c3a4881f07b6 0x51c36d86e11062 0x63c28b87d509a2 0x4141b587d30fae)) (q (w 0x4c411f839b07ae 0x17943b48bb30502 0x11cc38a4105992e 0x41664b8105028f) (w 0xaf415f822118d9 0x21ec4138a10831f 0x30fc32d86e90b52 0x17ce26682dd0736))) (q (q (w 0x209c26f85a91421 0x158443144df90f6 0x137c360872b0f8e 0x196e16e84cd16da) (w 0x111e22384570661 0x28cc2aa8d7b17e2 0x1f4c63787d70b6a 0x11ac22bc5c30fba)) (q (w 0x1cac3368a7e8e2b 0x137c07680ef0c46 0xb7426685f302ce 0xbe4067839b16c6) (w 0x132c46f8d3e8be7 0x13cc276829505ae 0x90429c81710f32 0x31bc2a18b831456)))))) (q (q (q (q (q (w 0x1f4c3ea85190fba 0x11ac38a82f90cb6 0x41406785c30736 0x4c41408bb30ed2) (w 0x115e24784568cb7 0x24aa38ac7dd0fa6 0x1f4c2da8b8317e2 0x21ec1dc841d0fba)) (q (w 0x1c5417c83db0dd2 0x4c41cd80cf0cb6 0x4143b482811766 0x168428b87d6820b) (w 0x12841eb83b307f6 0x1f5428c85a08cb7 0x128432d83fb0be6 0x66c1eb83b3020a))) (q (q (w 0x1da41408bb30262 0xa0615585de820b 0x30dc23585431895 0x137c374872b12b6) (w 0xbe41cd84cd05ba 0x15a44ec84a88be7 0x133416e84de8cb7 0x58416e88ba89bf)) (q (w 0xde41bd80ac8e2b 0xde451947218ab2 0x2bea3b4c5b50bfa 0x1d245ff48bb981a) (w 0x1c542be88be92b7 0x69c3348d708e2b 0xb7438a49d99a92 0x208c61f471582c2)))) (q (q (q (w 0xa7e14f86d69047 0x28aa4f9c633049d 0x28cc162891906ca 0x8e01189c886cb) (w 0x292c02583831519 0x3fc43784a91826 0x1bc432880cd0736 0x11cc40f88310e0e)) (q (w 0x21be2ac81cc903f 0x27262758d7d09dd 0x142a020c0410a19 0x1c2425249f98aae) (w 0x23644298d209423 0x7344db89f89487 0x292e22785de93f3 0xb1a5a0c2c70495))) (q (q (w 0x61439e42c7912a 0x8cc1188cee8e7b 0xb0c6c448958afa 0x1ba449387bc96c7) (w 0xe6c17c84df0be6 0x177c69d82aa89bf 0x2db65c182408be7 0x2dc22aec55d03fd)) (q (w 0x23ec1dd4987930e 0x352a172c2e51552 0x324a47dc6730dd2 0x2a0c6114b898a9a) (w 0x3bc07686510e12 0xee448986e510f6 0x16e45b44bd18736 0x14dc23185da96d3))))) (q (q (q (q (w 0x304e19c8736981b 0x1f5a611cbc10ad6 0x30f62a1854516aa 0xb543118d531a31) (w 0x19e407780f905a6 0x2fc066881f0d56 0x11cc11185c309b2 0x19e602d8aee89b3)) (q (w 0xed45e2481f8716 0xe6c30e82f91026 0x33c40f4bc58716 0x20141fd8b8e98e3) (w 0x2e445e04c938942 0x312c13785430576 0xecc38a8c931723 0x88c235839b07ae))) (q (q (w 0x242649c0cf0716 0x2e444058c9785f2 0x33c111838b08d6 0x17ca5c8cc711926) (w 0x17ce2da84a5083a 0xe2c1cd82dd17d5 0x1c2c481870910f6 0xcc41558a4a97d7)) (q (w 0x2d5460685550aae 0x16d42f98beb0f6a 0x17ce1c586170f2a 0x8842a382311149) (w 0x15cc2b4824903de 0x1d2429182870556 0x1bb42ed85df0c66 0x1074215841f0de2)))) (q (q (q (w 0x1edc30e8813178a 0x1e542da839b0be6 0x1eda2f9c38b0c2e 0xcc43da855509be) (w 0x296c571844f0a72 0x82c51582ab17e2 0x17cc2358c4b04de 0xe2c2da86170f2a)) (q (w 0x1bd226fcb910f7a 0x9a42d14539868e 0x1f5230bc5130be7 0x254a30ec39b0e2a) (w 0x1bd628983d70766 0x33c30bc6170c39 0x177c5b485e28c3b 0x22dc14f47958556))) (q (q (w 0x40407781890c92 0x88c02d88230a06 0x2db43e94953852a 0x2df416f889495c7) (w 0x18cc46f872f1ad2 0xa5437886e90dda 0xcbc2328bf0912b 0x9bc581820b0656)) (q (w 0x22541ed846b1896 0xecc3cf87f705f2 0x1572232c5b50736 0x219c428455d8ed2) (w 0x2fc417c841d07b6 0x15742da839b0fae 0xb2a3cfc4651706 0xa5402d810112a2))))))) (q (q (q (q (q (q (w 0x3b451842cb8f46 0x924125828902be 0x35a461a84ff0afa 0x1b9436d863311b2) (w 0x219e17c8851130a 0x317c13ac2750569 0xb2a15ac5b5112e 0xcac15a841d10ce)) (q (w 0x9bc58185430576 0x88c3cf846b1896 0x33c2da8ae308ca 0x1eb426f861d0fba) (w 0xb2e29c85da856b 0x1fd2232c473103d 0x35a461144df8dea 0x1b9437086330e92))) (q (q (w 0x254c69b45398446 0xdac23c84770a72 0x119426f87f70a8a 0xe6c38a82b50b86) (w 0x14e617789c889bf 0x88c30ec05b1591 0x1c3a3cfc2950deb 0xbcc33d88e1030a)) (q (w 0x16c1dd88c10dca 0x11dc0778d5890cf 0xe6c1b587d6912b 0x2de46ad80fc92a3) (w 0x34dc372887b0ca2 0x254423c84770736 0x44425085c300b6 0x1e8c14a861c92a3)))) (q (q (q (w 0x210442488c092a7 0x11dc17c839b00b6 0x254c420c36b08f2 0x185c4a8839b0446) (w 0x15c215ac2b509be 0x33c15a44df8bd6 0x238440542b58f5a 0x140c17982f9030a)) (q (w 0x1c5440282230122 0x181430587fd0736 0x5645564617819e 0x16c43382d709de) (w 0x1fd426885130446 0x185c23287150c16 0x21043fb47158736 0x182c1cd84650e2a))) (q (q (w 0x152c4bf44658c2e 0x119230bc38106d2 0x2722232c2b5019e 0x86465c471585ae) (w 0x18140a387bc9083 0x119415a860b0f66 0x26220a3c7bf019e 0xad60078d631306)) (q (w 0x2d6c1c38d191ad5 0x33c4679862307b2 0xb941f38a670f86 0x35e4111839b00b6) (w 0x19ec429893305ba 0x1b9436d86e10ca2 0xf9e22d879485cb 0xb52232c5471981))))) (q (q (q (q (w 0xb1c4434849910a 0x181c22d8326858f 0x219e0a387d8864f 0x3292442c15b0d09) (w 0x54467448c187e6 0x254e1fa8c9492a3 0x31d2390c5550e41 0xe0458d497f8742)) (q (w 0x229e15888a69307 0x13a418f80051641 0x161c2f0858d07a6 0x38c132846104be) (w 0x2dfc524431f8562 0x27265e88b00930b 0x2722524c05b1559 0x177c20e87d30736))) (q (q (w 0x24624e4c6050b6a 0x35ec5f84ae39a76 0x2b8c4e44b019466 0x181422b49c98c0a) (w 0x1f7427a89c90942 0x2c1a22bc1470f5a 0x27261b286ab08d6 0x2fc43ea841d033d)) (q (w 0x123c5c1892b06ca 0x18142da8c970fa6 0x123c1b2419f8fae 0x1eb40cf87dc86cb) (w 0x337a0cfc14708ae 0x1872172c39b05ca 0xdb42844457850e 0xcc42468559098a)))) (q (q (q (w 0xf9c0a885e30a6e 0x13441588c2b08b6 0x1d2451a850a87cf 0x564326818509da) (w 0x134452481010a06 0x24ae111805b0a26 0xbe41b588951045 0xb943ea892b0fae)) (q (w 0xb9602d839b1306 0x15c2180c3010a11 0xb943d648239826 0x15c080419f833e) (w 0x2ecc082819e85cb 0x22560ed856a833f 0x2d024c1ccbf0aa5 0x57c1254a35916e))) (q (q (w 0x1a944298a349493 0xb1c1674a358d46 0x2b8e2d888a4858f 0x1f4c3ee84d90f59) (w 0x53c52944d9833e 0x276c5a1837d0f0e 0x78c0f583310446 0x296c29f841d0a46)) (q (w 0xac461588af1122 0x7ae41286050b6a 0x1da415d89c905a5 0x303461583310446) (w 0x18142da88af083a 0x7ac433819f104a 0x1eb426c8867033e 0xb1454d41eb8fb2)))))) (q (q (q (q (q (w 0x7ac3e944d9893a 0x144c2aa804483d7 0x30a4547486789a2 0x2094305845b0562) (w 0x67c05c81eb028e 0x15141f387d69123 0x69c33d874d0ad6 0x1f743d6805b0446)) (q (w 0x178c0ac852309ca 0x182c22d82b1151e 0x13121f3c0b9104a 0xf9c0cf44e58726) (w 0xf9e448814703d6 0xf9c2da8b851049 0x51e0f5819f028e 0x31320f5c54d1425))) (q (q (w 0x116c60881370046 0x80405640238562 0x51e0a387d88403 0x51a1f3cd1f1079) (w 0x4c60cf80cf0262 0x51e11082190d0d 0x4c20cfc9191135 0x293c0e6413180ce)) (q (w 0xa2463d48919232 0x210c07d41c38386 0x272651a82d29087 0x8cc0768aab0495) (w 0x2b0468c89c8946b 0x27260b082890526 0x2ab44e4804b19f1 0x58451a82231186)))) (q (q (q (w 0x7ac34248c388e6 0x3b442141eb9a32 0xa4c0f548438746 0x59c36a41eb8512) (w 0x7aa4e4cbb7049e 0x58455641eb9082 0x1eca527c22300b6 0x1ebe3dc87af182a)) (q (w 0x1eb43ea8a4f0f7d 0x294e1798ad6949f 0x1302495c92b149d 0x24ac3ec4a4f8726) (w 0x235c254492b8f5a 0x36c1d588b291af 0x205e40b80fa9537 0x1bcc4274aab8952))) (q (q (w 0x35843d646f38b6a 0x2764118824a95af 0xb3c42082d293b3 0x24aa583cd191083) (w 0xafc2f3492b95ae 0x2d060af8d489637 0x2766319867b13b1 0x2d0e03480e1026d)) (q (w 0x43409e8c5d012d 0xe2c2398aaa827b 0x2c1c0f58a8a9557 0x1c4c02986ad0c46) (w 0x7ae1c584a915de 0x15541984a8b88e6 0x177c55a844b18de 0x1f742da85c314b6))))) (q (q (q (q (w 0x8644e4816a96d3 0x188c16a86630442 0x2bbc38980530d5a 0x2db6127838b0952) (w 0x28cc2aa897717e1 0x1f742da85c318de 0x2db4348856896f3 0x148c0ff85430716)) (q (w 0x2ad422e85db17e2 0x34ec1438b7908d6 0x2a2c3ee8b690b6a 0x1efc0cd80ed01de) (w 0x2de2348c1310f9e 0x1c4c60b495592aa 0x1f7469d89549517 0x3ec32887131516))) (q (q (w 0x1a4609887cf0d22 0x11cc42180ef03d5 0x18143ee8aab0fba 0x1f643df87d30d22) (w 0xe1c2b441eb9256 0x210e62d864c8d23 0x1f643e785171829 0x7ae495813103d6)) (q (w 0xb540808211164d 0x25561108d189257 0x77a545c4731665 0x1e6a555c4d102ee) (w 0x4f2593c45308b6 0x1a1209ec06902a2 0xb525b4c28b0532 0xd024aac2cf12aa)))) (q (q (q (w 0xd0629382db070e 0x315c19485270d21 0xe8462089d08d23 0x2c0238dc3dd0e36) (w 0x2c062da8607091e 0x2c1c4aa81c11971 0x14c583c6230383 0x3bc07686ad0202)) (q (w 0x19442298b010fba 0x1f3c54a85970ec2 0xca25b6c7bf0262 0x11c45ad831d0676) (w 0x2ccc029840307b2 0x3ec080895f0716 0x1d843288b6d0fa6 0x165c3af88811302))) (q (q (w 0x8c412441eb83d6 0x19fe06d867e96db 0xa4c12781cf05a9 0xc84002871496f3) (w 0x142c17983750622 0x1fd4268851311c2 0x2df61c58cfe8e2b 0xcc25bfc4610501)) (q (w 0xdd41984b8386da 0x26dc174850d0a16 0x16142dc85b707a6 0x69a2dcc51509a2) (w 0xba41984b859986 0x32c0258b069723 0x3bc5834bb3817a 0x188a5e2c0bd0196)))))))) (q (q (q (q (q (q (q (w 0x32c0e080ff009a 0x1ab45e28651017a 0x2f460f585970ec2 0x1a9441888270e35) (w 0xbec4154beb8d46 0x2f443ec482b809a 0x1ac635882e697a3 0x16c4c483ff0a0d)) (q (w 0x2f465e887be8a0f 0x20aa606c0ef1a85 0x30543e9482b81de 0xbec5834c138a2e) (w 0xd8c3ea8b0797d6 0x11cc1f0888d187a 0x2fae42988311826 0x220e5e284731105))) (q (q (w 0x2f40658beb0fa6 0x304a5f5c517182a 0x7ac5f58707182e 0x2fae09887cf17a2) (w 0x182c1fc8b8f0df9 0x1b1636281a69827 0x193c31386ab1709 0x16c60bc0ff0c9a)) (q (w 0x58438a4c238446 0x1ecc38781a7030a 0x2f1435389030cea 0x2f440f583d701f2) (w 0x1ecc61187b30446 0x2f440f580b91826 0x2c1c3da471597d6 0x88c60b4b0788e6)))) (q (q (q (w 0x9ec32786ab1766 0xd8c05e80cb160e 0x11cc1f08853111a 0x22342a18b551062) (w 0x220c429883108e6 0x220c23989449107 0x1c545f58bd103d6 0x220e09887ce8e2b)) (q (w 0x292c19847158e2a 0xb3c15e8ac0928b 0x1c543df4a4b85aa 0x1f4c2308b008e2b) (w 0x31c38a87990fba 0x114c5804ac183d6 0x181c5938ba49603 0x1fa43cd87df07fa))) (q (q (w 0x1c5409883d71582 0x2dfa560c1eb018e 0xcc2583c5b51a76 0x2f846c0410f821e) (w 0xf744af873b8e76 0x242c07c861904fe 0xe6416b898918ee 0xe2c1ff88b307aa)) (q (w 0x2f406580b907ae 0x1d5441884610942 0x1d243af88811302 0x1cea593c5970eba) (w 0xe64485861904fe 0x11c41ea83cf05ae 0xe2c4af8b3307fe 0x1d7c44084a107ae))))) (q (q (q (q (w 0x1e6239dc75d0e92 0xb14107490b818e 0x155c0c982290102 0x1f62536c14f14da) (w 0x2b0448584f5164e 0x4c43e781eb0e2a 0x1ab433d8b849583 0x26f41ec84a8964f)) (q (w 0x308c59386c90e26 0x2e1602d838b0446 0x312a5d9c7150fb9 0x242a5e2c555093a) (w 0x7ac5d98605160e 0x296c4a2490b9582 0x16d469d8bc50556 0x242c3f4879b0c0a))) (q (q (w 0x7ac06387150262 0x1cec2c9490b9582 0x31405d80b909ea 0x1f3458087c503d6) (w 0x1f2409887c10e2a 0x10746c2473b9216 0x1f3458087c50e76 0x1f2409887c10e2a)) (q (w 0x29b43c2473b9216 0x1d2428383910f56 0x1d7c3ae89811102 0x2c043e285b50b26) (w 0x1cec3cb87c908c2 0x1f040f580b907ae 0x242c38a87cd0262 0x1e162a1865a8e77)))) (q (q (q (w 0x148c51581ff08d6 0x170c43086f317e2 0x25dc1c587cd0b6a 0x18142c88bc51a76) (w 0x1cec60987c50f9a 0x4c438a890b0f82 0x25a0f5c1eb0172 0x1c561788025003e)) (q (w 0x13c1f0803512dd 0x5c15a404f85f6 0xe2c1118848802f 0xbee3478cda856b) (w 0x24ba39dc2f117a5 0xea41e647978a46 0xea42c747ab8896 0x1f1629b83308f83))) (q (q (w 0x21262da82c517e1 0x402430c57f124d 0x22c19148439086 0x242e2c283cc8117) (w 0x1cea497c8490c01 0x144239dc45316ea 0x25162ac81970616 0x2242515c0ab01cd)) (q (w 0x161439d48919a76 0x2b062c28bd294db 0x2c065b585df1642 0x2c1e229825901ca) (w 0x114c165834514d9 0xfe422983528597 0x16dc51187aa86a7 0x177c2718ac08f57)))))) (q (q (q (q (q (w 0x2f4a271c45316d6 0x114c5c887c5176a 0xfe42718c149447 0xe1421984aa89c7) (w 0x84e10982d2870b 0x358407f80c516b5 0xbea560c32900b6 0x177c42782870a46)) (q (w 0x2dc217dc5b502c2 0xafc109484f833a 0x2c8617c87c28427 0x209c4ba8545109d) (w 0x1d243aa88d90eae 0x148c5be484f8eba 0x33642bb836a96d7 0x242e48585de86d7))) (q (q (w 0x7125bec2230d41 0x2c5409b4bb383f6 0x319c2214b158fc2 0x1541708988976b) (w 0x11846088b8080ab 0x2f4e0288b5a97a3 0x186a51dc0511475 0xbfc431461b80a2)) (q (w 0x2d6c13d4beb8a8e 0x165c3b086510652 0x1d843288a3b06fe 0x165c3af888118c6) (w 0x220425384a90846 0x2b0213dc5970ebe 0x11c42cb87610ca2 0x1eb41c2827b08da)))) (q (q (q (w 0x9ee2cb875f1102 0x1f32560c37f0951 0x1f360ac8161147a 0x1d7c4408bb512bd) (w 0x11b413d859708e2 0x9ee2e181311666 0xe2467f833f0955 0x1d74440874904f6)) (q (w 0x9ee3d6859b0ebe 0x13c427984d10a3d 0x69c16b852302b2 0x89402c8a0d0ae6) (w 0x28362198a8c80b3 0x12a42538423146d 0x30462a28c56947b 0xc8c18e801305cd))) (q (q (w 0x2a4c68b8c38982f 0x287c26685490646 0x308e1c582f9186e 0xcec60b86af1909) (w 0x1d7c4c08645063a 0xa5438846458b26 0x32c05e827e9853 0x29641e283d49857)) (q (w 0x191261bc0e308c2 0x22041c582f91846 0x1d7c41388d91302 0x2ccc2cd87570eaa) (w 0x1916098827b0336 0x16fa611c1eb0fae 0x15a43cc8553070a 0x8642f08523186e))))) (q (q (q (q (w 0x36141ff889d083a 0x12842c883d70716 0x2464236847104f6 0x1f742da846b0c5e) (w 0x1d243af88811846 0x19143eb859b0eba 0x13aa13dcb3308e6 0x16fe1cb83470686)) (q (w 0xaa411b83c50b1d 0x31aa1e2c5b513f2 0x2de4127823301de 0xa54063824901f6) (w 0x1d8431986510d5a 0x1bfc08046458b2e 0x194414a80c70c8a 0x19162cb87610c66))) (q (q (w 0x1efa37fc27b0fa5 0x9fc35b82e702c2 0x6940d3818b0032 0x2c844c583350446) (w 0x4c417c805b185e 0x1d5441887610cf6 0x1eb42ca875f1302 0x28c41458b7c9847)) (q (w 0x1f5450f8cf105c2 0x16c6178b210f32 0x236441887610cf6 0x166c3af89810eaa) (w 0x308c4c287ad143f 0x62c0af8ce496fb 0x88c38781a70f7e 0x16c590898b066a)))) (q (q (q (w 0x4c417c8c2f0f5a 0x20c43b0867b09a6 0x166c3af89810eaa 0x2d6c35b4c2396fa) (w 0x1e6451d80ff05ce 0x16c590898b066a 0x1d7c32889810f5a 0x4c417c859b0ec2)) (q (w 0x2df4611898509a6 0x1ed453087bc9477 0x287c3e681a68f6b 0x19ec2c8880500b6) (w 0x23643da82230ec2 0x181c17c859b0eaa 0x32ea3e6c6ff1476 0x315c19c873703b2))) (q (q (w 0x27341b489751782 0x1ed411187cd0a8a 0x19ec46c88530e92 0x166c3b087550eba) (w 0x28ec30385c305f2 0xce433e47378dfe 0x88433389750ae2 0xaf415f8c6d031a)) (q (w 0x315c2ba8035107a 0x151461a87b109fe 0x236417c87bd06d2 0x6467247b590a6) (w 0x1c3c0d383870316 0x16c59087cd9316 0x1ed411182f9185e 0x19ec41889810e92))))))) (q (q (q (q (q (q (w 0x1d843aa875f0eba 0x134c30381310b36 0x1f5c37f8a3b0e6e 0x181c4248bee8e6f) (w 0x287e1d489e28f6b 0x30ea51dc053159d 0x30bc6654acf8746 0x54c3164b7d85f2)) (q (w 0x225c1438a910d42 0x18b637f87dd08a6 0x166c3aa88d91399 0x3bc18187b09523) (w 0x18b454887d497df 0x19f429789748c5b 0x63463686670442 0xda43d884ff006a))) (q (q (w 0x151462b88d905f2 0x1d6415f82bd10a6 0x214c653452f8b26 0x14be297854511b2) (w 0x24bc4f1855b0661 0x1e6412087b5091e 0x114c5ea85370c0e 0x70a120c4d30c8a)) (q (w 0x19ac61c41c38462 0x11f41c387030646 0x15ec1d084fd0e02 0x11f617c89fb187e) (w 0x66c37f82410fb9 0x1d52120c62d0e6e 0x66c120859b0a5e 0x151c23e42418e6e)))) (q (q (q (w 0x236441887b10a92 0x297c4b8447d85f2 0x156e333866d0c32 0x63410c81f705a5) (w 0x18b632886ad0ab6 0x24ba335cd650fb9 0x18b4303848f1326 0x11f4077866b0fba)) (q (w 0x9ec17c8c2f0f7e 0x1d8437f84530336 0x26043aa88d91062 0x904297859b0ebe) (w 0x1cdc0cd859b0eaa 0x3bc4e442418fae 0x454089834084f7 0x266423b895513a2))) (q (q (w 0x2ec026871b0c46 0x3e07d80ff001e 0x5445e885850fc1 0xaf414587108177) (w 0xd060f582408227 0x98a23ec5e50c21 0x69a0f3c5e103ce 0x88c02d876501ae)) (q (w 0x1ab41a085910f5a 0x35e2cd87610cf6 0x14be52f89710c45 0x2b5a011c1550045) (w 0x2ea06bc0d70172 0x181c10b40bb88a6 0x1c4210bc9190fba 0x85e14382170576))))) (q (q (q (q (w 0x85e10b88970fb9 0x3bc316c0ed0a5d 0x1e641b4800f12aa 0xac4335c8310faa) (w 0x1ab43af8755050e 0x1d5c41387610ca2 0x346426a471b8b36 0x3bc076852f16d2)) (q (w 0x19ac3cc8299001e 0x1c6c3ea83690176 0x1bfc2298241042e 0x1944356875f0682) (w 0x20c43ab88270ec2 0x2da2007c59b0eaa 0xb405dc0fb0c5a 0xafc00587990cd6))) (q (q (w 0x864297868489ab 0xb4c07780ed0532 0x1ab407d81130e22 0x44e2cd87610ca2) (w 0x38c10b84d50f32 0x3c05c80dd01ca 0x1d7c3568651104e 0x166c3b087570eaa)) (q (w 0xd0437f84530482 0x85e17483d2801f 0x13562f084e904c5 0xec41d82030371) (w 0x297a0dcc9b7039a 0x194449589551632 0x1f742c987610d5a 0xaa415889b70f32)))) (q (q (q (w 0x134428a8285050e 0x6e400542a982ea 0x13520dcc239046e 0xf1422985b90552) (w 0x2140dc86ff09da 0x2aac142834102ea 0x3c26880d70a2a 0x2ec49541b98482)) (q (w 0x1d8415f86ad0ca2 0x1e643ee85930226 0x38c005802d032a 0xf140dc80b901ba) (w 0x13b404282851556 0xd0428a84d102ea 0x3e120800f01ae 0x1edc08d836b0f79))) (q (q (w 0x1f7205dc3d70f66 0x23645be40d7998e 0x3c3ec41139062 0x6e65c280908237) (w 0x147408d82691191 0x90617c81b88473 0x1ffc4058b851185 0x69a05dc0bb0482)) (q (w 0x16c11189cd081a 0x1ecc3fe824182c2 0x8e405d87f70fea 0x12843d740bb8f7e) (w 0xbec530880e8473 0x19c445b882711b2 0x58411181a70ce6 0xbe4229800f1002)))))) (q (q (q (q (q (w 0x4c411c8be300b6 0x9044074239801e 0x182c30388010f72 0x2ec007851d0472) (w 0x90628e8c148473 0x2ec0078239100e 0x8e412087c88473 0x283205dc00f0176)) (q (w 0x170400b847108da 0xe2c048818b120e 0x1f4c3cc822312de 0x170c4c287ad00b6) (w 0x1f4a11cc2f90176 0x8e408d860501ae 0x2c1c37e40d78fae 0x2ec08d83f90306))) (q (q (w 0xa1c51040bb81ae 0x1a2468c82cd0bde 0xe1c1c085230a52 0x1df45e0856b18ae) (w 0x236439786ad0e86 0x88c2a289cd0e66 0x20043dc8807101e 0x114c05d860b0c0e)) (q (w 0x1a2a05dc00f01ae 0x33441d181030846 0x15467f89990bd2 0x1d2434082d3009e) (w 0xa2c35688311206 0x1c2c386854d0532 0x235c15a87130e0e 0x185c239838b0952)))) (q (q (q (w 0x11ac46b404f8446 0x16d42fe8a330a86 0xb4c20e820680ab 0x35e02a82bb1092) (w 0x1e94081c98503d5 0x88c06b880f009e 0x2ec007838b1002 0x35e00787b90ff2)) (q (w 0x1d044bb83590aa5 0x148c0fd86870bc2 0x2f0414382990516 0x1d2416982d519fe) (w 0x88c389870d0d5a 0x1c3a103c80f0b6a 0xb4c16a8b6903ee 0x22743a686ad0cf6))) (q (q (w 0x11b4344862f1232 0x12a41c2846b08e2 0x88c1c584f5040e 0x81e007880f0b6a) (w 0x33fc3a389030a0d 0x38c1588b810a46 0x1fe41c583d708c2 0x1e9211cc5b5001e)) (q (w 0x1fe44078239040e 0x7ac23e800f0f72 0x7aa06bc0d70176 0x298c4c44207847e) (w 0x24cc313838b0446 0x1aa445842398e92 0xe2c111823900aa 0x15602d87d50fba))))) (q (q (q (q (w 0x2242120cbc512ed 0x1543de82410de6 0x1f4c05d80d703d6 0x1f54027879880ab) (w 0x40c02a87ad009f 0x1f7202ac7d30176 0xd340f3404f809e 0xf542c2858d1702)) (q (w 0xc7c158859f14b2 0x1eb2081c46101c6 0x2ec0f58103009e 0x35c02a87d30c0a) (w 0x304c58381ea809f 0x2ec30583f90306 0x269a027c11b009e 0x15fc45f405585ba))) (q (q (w 0x2ee0b082dd0d26 0x165206bc3f71729 0x2c9c080411b91da 0xfcc1f441e78ca2) (w 0x127c1dc4241874e 0xaa611189688533 0xf3a17dc5230285 0x12345274341888a)) (q (w 0x11f621a8c32878b 0x6fe28581bf0a11 0x15ba24fc6071609 0x2bb419144d59862) (w 0x1d7c328898101fe 0x14c67645078ec2 0x2a545fd8705005e 0x16e611382d48adf)))) (q (q (q (w 0x69a2f4c02f0201 0x58402d865903e2 0x18b64138a888c4f 0x7600e80610379) (w 0x18a2030c2dd1511 0x209c2f183bb0a46 0x121c5c3465990f6 0x1a2e02d8abe8cd7)) (q (w 0x1422349c44d143d 0x3162379c555060e 0x34ba37fc29b051a 0x16d430847118912) (w 0x18238dc5e30bc2 0x1372207c39b081e 0x1dec413872d033a 0x342c2a286310ef2))) (q (q (w 0x77a0cec525099a 0xae2318c17f1412 0xca2090c12104f2 0x4c46742798842) (w 0x4041df83b9005e 0xcc27e42b981f6 0x13f654b80ff0062 0xfa2396c0e316c9)) (q (w 0x2a144e747338b1a 0x1f4239bc87f0eda 0xe3c02c47419106 0x1a1c39c853480b3) (w 0x1d6628984ee8a6b 0x1d962d785ad11fd 0x94a166c2970599 0x88c50d425385f2))))))))) (q (q (q (q (q (q (q (q (w 0x1cc44c08a3a8f5f 0x1ed600f89108f67 0x5642bc82fb09e5 0xbee14b824f0492) (w 0x22dc418885d187d 0x31c07d86490c8e 0x2ec2bd8cde8f6f 0xe8420183da8f73)) (q (w 0x195619d86548f7b 0x1f262928567182d 0x11ea3f0c33f18f1 0x1224613447b8c3e) (w 0x2ca417b831c8c3f 0x21261cf83b89077 0xc4a42ec46b163d 0x2a4c315488386da))) (q (q (w 0x22764408bca9123 0xe2c21680551421 0x230e57e84a4917f 0x20823dcc0cf0f71) (w 0x2bd2476c2d90a56 0x1a3c61249118842 0x59e0b388b7104e 0x2572347c4891319)) (q (w 0x144c470850b172a 0x16ac42b856a9257 0x2c0242bc5250a8a 0xb2c07384c9024a) (w 0x130a497c4530dfa 0x2cbc1d84969888a 0xed42e743b18876 0x1cb622a872c92e3)))) (q (q (q (w 0x136a497c3f3125d 0xfdc1f448cd919a 0x264e21285ca931b 0x22524d3c60512cd) (w 0x14ac2e348958442 0x278e18a84da9393 0x2292476c43711d9 0x3343114a11968e)) (q (w 0x8242af4a1b817e 0xf4250fc50d0a12 0x12244c64a2187ea 0x1b2e3658702931b) (w 0x1d2a381c06d0259 0x18245d2474b8172 0x293e1fc8b369467 0x1561c58055190d))) (q (q (w 0x2966382857913e9 0x30d252fc2a3018e 0x13844524a618a8a 0x10f42148291054a) (w 0xe8468083da8523 0xe2c23684a489c3 0x2a162438b9894c7 0xf7a544c4811731)) (q (w 0x2a8c08043df8aee 0x16ec3e04a9181fe 0x152c1c08bc08f83 0x23fc15285c89527) (w 0x15d44da42a58d0e 0xa4439449b58aee 0x14942d5894b18fa 0x1d5442987571066))))) (q (q (q (q (w 0x171a148c75d0e92 0xcc55e49b5936a 0xe2c3e389891ace 0x2a5e16e842b083e) (w 0xb42551c0bd0c31 0x1d8435684cd1a46 0x2c72168c75511b2 0x23ca55ec4cd1a46)) (q (w 0xa742e78abf90d2 0x2ddc27383d095af 0x18cc41987ca89cf 0x24da3e5c7130e12) (w 0x1b8c12685790afe 0x1b8e0f982c0849b 0x1bf61fc83530df9 0x21e643d882710f1))) (q (q (w 0x44a49bc43d1149 0x238a089c053009a 0x10c425548e380ba 0x2bd6235881e95db) (w 0x2223e5c7cb12bd 0x1ca257ec47106fe 0x9c5104b018af2 0x2e42510c3a70056)) (q (w 0x2c2c1f6841106e6 0xde41f44373874e 0xde41f744118a12 0xd407f437986ea) (w 0x10457d4b07809a 0x245618389148083 0xd02445c3a71115 0x74c3504341874e)))) (q (q (q (w 0xeac57f41db83b6 0x4bc15b813695ff 0xade19a82e6825f 0xeec143857b1199) (w 0x233643d8827199e 0x2e423acc4d10eb1 0x11341e744938926 0x1c4c4a787089633)) (q (w 0x7440e7824e929f 0x169459b87fa963b 0xcac1978466963f 0x2ca621a84aa88cf) (w 0x2e4a345c68b0951 0x15ec66a4b6585d2 0x267c3b685cd09b6 0x22043924b7d8b56))) (q (q (w 0x2e16079800a9703 0x22a48bc9171615 0x2e341f480eb05e6 0x241a585c3a707ea) (w 0x2c2c235868b0ea6 0xfd41d3805b0716 0x39e00280e68ea7 0x1bf449780db1455)) (q (w 0xfdc30588c11116 0x24be1138a149117 0x2ab250ac48b0985 0x2b5a0b1c163019a) (w 0x1b0c67f4b0b8876 0x25d40e78b708d87 0x278c4314b718a52 0x1d9c3b688d90b9a)))))) (q (q (q (q (q (w 0xd343da49e3899a 0x1ed60bb84ed09de 0x15a25c3c0530649 0x8742b94b938716) (w 0xfac20a858e843b 0x163a20ac0ab015e 0xf4420983730166 0x13441d38415079e)) (q (w 0xdce40b84aa8167 0xc4a209c0930835 0x252a20acb2b177a 0x1344cc48178236) (w 0xbdc31c4b2b80a6 0x20fc4174ba585fa 0x2c0a41fc37106da 0x2a4467d4bbd971e))) (q (q (w 0x2292548c05b181a 0xbcc27c4815902a 0x2f161cc857b07d2 0xc7224fc489093d) (w 0x11d41bf85ed06c6 0xc341f645ed919e 0xbcc23589069797 0x1d125e8c3ed07d6)) (q (w 0x1c5c292862d8c5a 0x2e34055800a97ab 0x3d45e54c13973a 0x267e2d5899e9847) (w 0x2c340fd8d6d1959 0x39a2f8c5ab0be2 0x1ec04d40e78012 0x30c62dd8b02984b)))) (q (q (q (w 0x17fc5f8820b1211 0x304c5704bf18b6a 0x30de1d383f516ea 0x2e9a61cc1550981) (w 0x2cac4e84ba781ea 0x209c41989ce9877 0x14942b487451897 0x82e105855e989b)) (q (w 0x18b62a2862d0ad5 0x316e26885150509 0x317e012834f05dd 0x21ec16e852516dd) (w 0xe044524b6f904e 0x1c3c67d856b03f2 0xcfc3444c678446 0x17242e584791a32))) (q (q (w 0x1dcc62b8b0d0bde 0x16ac346863310a6 0x2a8e0658aa298d7 0xf841ed857b14fd) (w 0x23f21edc8d91062 0x2ff42764a7f84b6 0x2dee02d8b7a97fb 0x23ca4a6c3ad1299)) (q (w 0x1f0419845658aca 0xe4c04c47c18aaa 0x2e4427543938106 0x31bc5d1875898df) (w 0x2e8e28984d11722 0xd561aa834f169d 0x2292638c4510661 0xb3c2e781f30672))))) (q (q (q (q (w 0x29d653a8a7905aa 0x16f62c185bd13f1 0x9940bf89b304bd 0x129c63284a89367) (w 0xe7c66f44a798c6 0x197c33185d31436 0xeea2e9c04d00a6 0x145455548b99172)) (q (w 0xd4e30583529557 0x18c2271c60b09c5 0xeb4544463181ca 0x1bf630586fc9513) (w 0x20fa1a0c3f30681 0x112c3d5483f892e 0x104618384108f57 0x2bf2495c4d11255))) (q (q (w 0xb7443c4afd85ea 0x28d605e8a3490f3 0x2c5260dc3371835 0x16c0894b1581c6) (w 0x14602881628227 0x1620b1c0cf1199 0x1a5c09740598336 0xa6c10f412f9762)) (q (w 0x2140ba8c1c843f 0x10fc4a5469789a2 0xca42d588ff054a 0x172a152c6770dee) (w 0x137237bc5ad0806 0xfe451948cd839e 0x12245cc4c1d88aa 0x36e06d8bae98c7)))) (q (q (q (w 0x1f6c3ee8cd70fa9 0x4c400787e2975f 0x31d629a856898cb 0x2f3263bcb2b0d01) (w 0x31ee2c2832b1752 0x2722643c3611a69 0xd7458649c98676 0x7ec27f435f86be)) (q (w 0xadc1904c9383ee 0x12144b442b78646 0x131e41f84c692d3 0x9a2533c6c314cd) (w 0x7b45904c9582fe 0x15f438f41ed8736 0x5843dc80bb0dca 0x209c49440bb819e))) (q (q (w 0x32ec339871f90f6 0x434224841a8f73 0xcac0028c48821b 0x24a62688a1f15f6) (w 0x17fa422c41d1089 0x9fa24ac5bb092a 0xa1c4224c4982be 0xe741cf8638908b)) (q (w 0x245a31cc3bf0772 0x1dc46584c978916 0x337c35c88c70cfa 0xd427b88cf060a) (w 0x2aa43e183870702 0x15cc387856b01fa 0x192433986c10e8a 0xb745b785250446))))))) (q (q (q (q (q (q (w 0x3534633467d80b6 0x260416e852511da 0x1c8c3b788270e8a 0x1c8e39288c719d6) (w 0x2f4e07d8bd30201 0x86c14d853313a9 0xca451b8aec8a67 0x2756681847108da)) (q (w 0x2c32377c4730ddd 0x26744298d3318b2 0x1d0c15f82bd1066 0x16ac64f812b0e8a) (w 0x28646a6412b8736 0xeda4cec28d057a 0x1c8c463828d19a6 0x233c26584db0e4a))) (q (q (w 0xe42a181f90a22 0x1f0c64f818505e6 0x1d14554870f19e2 0x88c29286730d82) (w 0x61c573451180b6 0xb4c14681c4830f 0x15240c484fa8ce7 0x2a405280fc8e47)) (q (w 0xb6c53e8ab0814b 0x238452987588153 0x69465d818502b2 0x61602d89030cea) (w 0x1402463c995133d 0x2fc51845018b3a 0x86c57c8d329433 0xa7423e421b8536)))) (q (q (q (w 0x2f040c2874688fb 0x88c1c58b550a86 0xdfc17a890694a7 0xdfc17b89ac94fb) (w 0x11b41d0894686ff 0x44e0898706928f 0x2cac41584a30115 0x21324d6cb5b04fe)) (q (w 0x2cb2543c593150e 0x337c02985d30af6 0x29d42554ae78202 0x7c40fa84fe94eb) (w 0x1d5446c8c9311a6 0xce42e348d38b36 0x291a19cc431094a 0x872252c0130032))) (q (q (w 0x115461c421d8a5a 0x2be61978c3095db 0x3372596c8cf0775 0x2a14198437786ee) (w 0x2f641324a859512 0x1a4c62e4b559406 0x113420c495192a2 0x2d8c24e81488833)) (q (w 0xe9c1f9873a889b 0x1cee24b8a50893b 0x2be2451cb3f1145 0x10b41dc4a518922) (w 0x211e0708846967f 0x3312086c4850219 0x19c3f4411b8236 0x19c3cd44858fe6))))) (q (q (q (q (w 0x12945184bd98f3a 0x30c663287ee894b 0x145c3ac83cb11f9 0x22e261cc9ed09a2) (w 0xb5c1e587cf0736 0x328a45cc2970172 0x1a0c50f80e90012 0x1f3c126842d0fa6)) (q (w 0x27b426885170172 0x53c099424d8f7e 0xa0c21a82770f32 0x27e43e58787188e) (w 0x1f4c3078ce700c6 0xd4412683f90786 0x2d3c4878bb10656 0x2e43ed82971172))) (q (q (w 0x27b43e884d10a2e 0x5c4013815916ae 0x7ac61c81750f7e 0x4ce3e88c3902ea) (w 0x2cac0f9869b0581 0x4045ed82d51a8a 0x193c35287731816 0x1a5445b863310a6)) (q (w 0xa5c51a824f0d1a 0x56412d85430f7e 0x2d3c3ac80630a46 0xfe41e587d10fa6) (w 0x144c26880b912ce 0x2411a424d8b3e 0x23f401381a901d2 0x8d6126851309a2)))) (q (q (q (w 0x71c00488bb037d 0x1344013818101d2 0x134411a88fd0a26 0xf5c53f824d0a26) (w 0x26126851309a2 0x23f43e9825b1389 0x1f3c00487d107ee 0x2628984d1049a)) (q (w 0x23f40f2812f0f31 0x12dc1888c370f9e 0xe4c04f8a1f095e 0x1ab42dc878702a6) (w 0x50c0ca81ab0ee6 0x1f7430785ab1256 0x148c5d881c7171e 0xa5c0b884ed03c6))) (q (q (w 0x144c26882850fb6 0x9e4f682670f7e 0xe2c1e7841d1069 0x1f3c1d48b7304aa) (w 0x17d43e983311362 0x9c5ca8867008a 0x1f6c291834d052e 0x5c4142875909da)) (q (w 0x2e3c28984d10392 0x9e4f682670f7e 0x1d6427682e90a81 0x1e1a074c51309a2) (w 0x339c073803f0246 0xf5461b80b90622 0x13a42a0834706a2 0x1f6c4d887cf052e)))))) (q (q (q (q (q (w 0x107420d41238f7e 0x31bc1d482830f96 0x6c40d788e10246 0x1f3c07481590352) (w 0x1f4c3ed89b1052e 0x16f44fc80450bf2 0x13445ca887310ce 0x99c3df8b8f0a26)) (q (w 0x1f42091c02713da 0x1dcc61b897b18d6 0x93c5b986330bee 0xea41e780b904aa) (w 0x72c2a18159088a 0x1344289850b12ba 0x2e3c30781a911c2 0x27b413387bf052e))) (q (q (w 0x48c3ee87db0b56 0x50c473824e8303 0x31bc5b285230172 0xa5c2d581810662) (w 0x1efc5c787db0c1e 0x56409187dd04ce 0x6a428588e106ea 0x606268851313da)) (q (w 0x2c05987c518dd 0x6040f587d10d3a 0x6a4470850b06ea 0x27b4133851309a2) (w 0x2bc2c741819556 0x1a741d38ae10016 0x17442ea81eb0fa2 0x2aac0c084ed01d2)))) (q (q (q (w 0x99c5c7851309a2 0xde2057c02713da 0x24c4a683310272 0x27c43cc8135026e) (w 0xbbc01480250716 0x175c2ea87d300c6 0xd342a0860b0e82 0x13443ac84ed05ae)) (q (w 0x1f3c0138b8f0a26 0x964f68267015e 0x92c46d889d0d29 0xcc42c7822f0126) (w 0x1efc29b85d10baa 0x32e456d8aee804f 0x2643c38ce700ae 0x13ac1778c5f0666))) (q (q (w 0x16fc1d7838b004e 0x1d043e9869d0016 0x26a43ee8b8f0c16 0x99c3df80af0f9e) (w 0x6bc0d8817702b2 0x257410681ef06ea 0x6a4285812311c2 0x134428989ed004a)) (q (w 0x31ac64b87d08053 0x93c319877312f6 0x1f6c30782970b56 0x6a428585430052) (w 0x26a4012815902ee 0x48c3ee80af0f9e 0x1efc5c7851309a2 0x27b2012c9ed04ce))))) (q (q (q (q (w 0x4da014c02504d2 0x1d6412d80af84ae 0x2ec42a08351069a 0x54462f81368247) (w 0x4e422c82ee8273 0x13b4015825b04ae 0x27b428984d109d6 0x157c65087208057)) (q (w 0x48c0e381bf1256 0x144c26881510056 0x2e3c30489ed004a 0x1e6441289388057) (w 0x18243ee802b144e 0x1f3c1cd87db171e 0x1f4a015c7d10052 0x1eb4015812394a6))) (q (q (w 0x104056402b804a 0xc2c4a28087091a 0xf3c00583a90662 0x11545b2808d01b6) (w 0x194c3cc815101c6 0x1f4c0c286090d4e 0x2e3c28984d114a6 0xac01287ad0446)) (q (w 0x2f2a014c0290fb6 0x2e8a015c30d0082 0x2cc1988b9115fe 0xe9c01584110016) (w 0xae2688513004a 0x13440158a2103bd 0x664495402b8a26 0x150452981c70fa6)))) (q (q (q (w 0x13b43ac834d0f5a 0x14012851309a2 0x21e01289ed192a 0x65c046cc550015) (w 0x18c0df850b0fa6 0x94014851309a2 0x17e448b40ad810e 0xa40568087171e)) (q (w 0x183c186808c815b 0x2e3c28980ad1252 0x9401480870056 0xa430581228053) (w 0x965c780250f5a 0x99c014ca530f59 0x2c01d80988057 0x1e40ab8bdf03ba))) (q (q (w 0x1c840e68b551152 0x29cc195837106f6 0xbcc2868a1f0412 0x30240758577124e) (w 0x1c1c4188853111a 0x18c43ee84730952 0x128401588c9063e 0x5ec1c580630a86)) (q (w 0x941fa87d103d6 0x2532015c4d10a26 0x257419881cb047a 0x1c0028afb0dbe) (w 0x163a084d10a72 0x14dc2af81c717c9 0x1626880050656 0x1e643ac82d713e1)))))))) (q (q (q (q (q (q (w 0x156428687950352 0x144c2688063060e 0x1e5ab87410f9e 0x26dc46d83e511c1) (w 0x25341d682770126 0x177c2ed85370662 0xee62d802509a2 0x2641438ce70f0d)) (q (w 0x24c429b81b10bc6 0x2f74198820d06aa 0xec2da85b70abe 0x18c25080070b7e) (w 0x2d5c3e789a909a2 0x1d0428985f30716 0xd6419840078056 0x1e6415c844f08c6))) (q (q (w 0x253c16c865110f6 0x257c46287130e12 0x26a41c58007083a 0x1e01587cf0f7e) (w 0x10742ea893b1189 0x9c11d886e8077 0x5dc00583af0b1e 0x2d3c3ac85d102b2)) (q (w 0x316c1c587cf1352 0x1c30280050d3a 0x134401284a100c6 0x9e01587410a26) (w 0x7c0dd810b136d 0x13a41778c9d026a 0x317c62d85370bae 0x16fc0a7809a80f3)))) (q (q (q (w 0x1564101820d003a 0x1e6403c8acb0326 0x9c16b8c5f13e2 0xe2c62d869d0076) (w 0x1c2cf8605000a 0x134403184a11352 0xac3a087cf0a26 0x2f1c0144005804a)) (q (w 0x14015874109a2 0x1c4658028800f 0x1d02002c513000a 0x143e983f907ee) (w 0x5fc5f24005804a 0x243c2a082ef09da 0x71c0cb83110656 0x13440df850b0a12))) (q (q (w 0x55462f80ae800f 0x148c3c384eb09da 0x194c2b58bb90f32 0x88c0c286a70e8e) (w 0x1c2a187ad09a2 0x144c3e983f907ee 0x1f6c0128b570012 0x23ec4ec401d800a)) (q (w 0x5641dd86e510f6 0xe6c27584ed05ae 0x2d5c00e8268804f 0x281c04f8786803b) (w 0x24cc16b81e3003e 0x1b84487854105de 0x9c4288bb106a2 0x16c3e787bf1352))))) (q (q (q (q (w 0x2ff42754027883a 0x15ac3cc852308b2 0x61435387470ca6 0x12d425880270446) (w 0x1f6c26884f5003a 0x1c2a187ad0fa2 0x943e983f907ee 0x52a00ec513000a)) (q (w 0x82c651820d0086 0x12f4494837512ba 0x1c00e8609095a 0xfe41fb80050a26) (w 0x1f4408280250fa6 0x1f4c1fc83f70f9e 0x232c4e24007804a 0x1c00287db0a26))) (q (q (w 0x9e2898696803b 0x1efc00389b10fb5 0x13442cf87b5004e 0x143e7801d0a26) (w 0x14307401d804a 0xb52013c0070942 0x85c087402989aa 0x1e1c471800b0756)) (q (w 0x1e640148211044e 0x2aac41a841d086a 0xf042098c468057 0x148c2758c6f078e) (w 0x1f6c3df82970056 0xfd40998543000a 0x18c2fa85f910ce 0x9c1c5851309a2)))) (q (q (q (w 0x9400e80070b3e 0x13b40f480e88057 0x303c01581751136 0x13442cf8133004e) (w 0x741fa80050a26 0x32c6704027804a 0x1e1c0a7812e8057 0x107421a82270f32)) (q (w 0xa5c1c588350052 0xee29187db0f7e 0x18cc3758861048d 0x10e60587810ef6) (w 0x27e43e0827d0929 0xdd419880430fba 0x5c40d488e105e6 0x13ac27682e902b2))) (q (q (w 0x243df82970076 0x1f440138b571196 0x1f6c012801d07ea 0x1c0318543000a) (w 0x1a002c51309a2 0x1600287ad14a6 0x292a003c2891059 0xe5a004c2131972)) (q (w 0xbac198401d86e2 0x9e2bc8142804b 0x22f40e385bd0c5d 0x2243cc846b01c6) (w 0x1f541fd838b08fa 0x145c1798267000a 0xee3e887d30fb6 0x10e1fa80550f9d)))))) (q (q (q (q (q (w 0x1f4c3ed82f30076 0x232c30780050faa 0x64c622403b8a2e 0x21e58983fa80f3) (w 0x206c4e0858b173d 0x44415388bd010e 0x11f43cc408780f2 0x143ea83d7010e)) (q (w 0x145c13387d30fb6 0xfd466487ce810f 0x143ea80870fa2 0x183c043c7db0fa6) (w 0xee28b88cb0076 0x25f468286ef0d09 0x1c24383883310a6 0x16ac57e84a90d12))) (q (q (w 0x2a044c38b08e6 0x222046cb430cfe 0xe2c41b84210862 0x1efc00287d50a4a) (w 0x11cc3ed85ab0076 0x263a044c7dd0fa6 0x1f3c4d4842d118e 0x1f7404487d107ea)) (q (w 0x1f6c3e980050faa 0x26544da40898076 0x26614b8c328127 0x2b63df80050faa) (w 0x2be31b86e3158d 0x32c05e87191359 0x19244198d448167 0x1a7c05980fb015e)))) (q (q (q (w 0xa5c57e89d10652 0x10c43e783f50fa2 0x1794056842d0842 0x149401d87bf0112) (w 0x1f4c3ed80050faa 0x59c36089888077 0x22602982e10196 0x2f6c16a8d450dc5)) (q (w 0x1c4c38486ad1066 0x18645ad869913aa 0x1f4407680ef0112 0x14944d887cf07ea) (w 0x1f42044c7bf052e 0x3182056c7cf020a 0x26e455a82d708be 0xb142de84cb0c06))) (q (q (w 0x22f40e38c0f0aae 0xbcc02183fb01c6 0x1e640448267010e 0x143ea851708fa) (w 0x179401d87db0fa6 0x1a1c4ea87d08077 0x1f3c15f822107ea 0x26c45ed896d153e)) (q (w 0x1dc444087730d5a 0x232c2d587bf0286 0x145c01d87dd0c1e 0x1f543ed85250fa6) (w 0x22ac0cf403b800a 0x162c021c1930ea2 0x84447185090a1e 0x15a42b987870a86))))) (q (q (q (w 0x33d4343408783fa 0x14a410c85630d22 0x162c0ca80428113 0x235c2a185090a1e) (w 0xf5c3a080870112 0x1d24383836910a6 0xe2c23984a90e1a 0x251c6208c3a8087)) (q (w 0x1c24413861513ba 0x1c1c4188acf06d2 0x21e239838b0952 0x108c1948b5b07c1) (w 0x28ec18e808705b6 0xda4481804305e6 0x12a4383870b1062 0x40c3ee879908e6))) (q (q (w 0x1d0413388cb035a 0x1f5428b83d703d6 0x2a021c38b000a 0x99c45382b11036) (w 0x22656d81c0810f 0x21c3df816313ce 0x24cc356870d0952 0x107421586c90d82)) (q (w 0xbcc18689e10f8e 0x1f5416e89f10f32 0x179a057c38b000a 0x337c65c8d190aee) (w 0x22dc43d8ccf176e 0x2b6c35186a510a6 0xe2c462842b0112 0xb385ba))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,25389360799403214108672004),(2,16711999717),(3,169330495414325),(4,1819630179841384489),(7,139102516093015),(11,436875554885640197),(14,131406673617100),(16,66800826099900788803485832),(17,626466576951970530033281433745),(18,1031444175261311109),(19,1711436585125716019),(20,495455338007855152),(21,3320765255823652986886),(29,9298280536465456439465),(32,8560329705973257404567),(33,9335174024609183572055),(34,9408961004756541432034),(35,7305658333200229924999),(39,1139536064345866327),(40,454910294830161925),(42,563005485268770886),(44,111233277801860082050605073),(48,1603340847884836949),(49,9187550532977523703905),(50,53332488126472),(51,8120885333),(56,85768417288277),(57,56825896815999337094086789),(58,108209708004950944006864902),(59,1603350193599184932),(60,9408884439712303276201),(66,1040457421158785193),(67,9335173997121393369222),(68,11806488217659478999093),(69,43985162911752),(70,66498779238544706290983046),(71,1148517422460141725),(72,53331011903508),(73,12581242467603742163029),(76,563005485268828213),(80,8993669139),(82,153935050596360),(84,114861087508186733451255816),(86,14363033769),(87,626472924034037575151528976469),(88,180333128196166),(89,38387121451968761988292628),(90,436899746758688776),(91,118209647976595),(93,55531041890345),(96,9371648620262064889941),(105,10773348932546904498180),(107,1148554809748234455),(109,990910679572783251),(115,98966516703367),(123,62870636653085369849487502),(129,77682819084262887344480413),(130,11342110805),(131,762659319474213650280250245124),(134,1126023616599310493),(137,1589827299887996937),(139,14094753694022032130095),(141,572025880273846332),(142,1026920227353051177),(144,1135028614817218715),(149,38388006954234393871949872),(151,76171071383303461140668564),(152,16979255381),(158,68007870329103000978653317),(161,1711436586065690677),(163,27448000561),(166,15385147558008749203476),(177,1032519373351505834279147438133),(182,10773389486384832880644),(193,1139547610023633080),(195,1771099122800068198407),(199,4685756748439470006278),(200,1842028325774876678),(206,4686036001307275018281),(208,6004316229888901275515296751599620),(219,1657385143259996197),(220,436896997308801065),(224,222122824687669),(225,93090977724882706120196102),(226,567488191557648428),(235,202318663221295),(237,8121065517),(240,1657381293090275375),(243,1950087778931122184),(246,3800421139085556785172),(255,1153061709319880894),(256,9371945885879246176398),(258,136903762042976),(259,139103723774005),(269,563017030408970281),(270,1657393387718156329),(271,175930249420817),(278,1711437685778513980),(284,1914085373479559176),(288,1013431976379195590),(297,463924094242054166),(304,950360688592978068),(309,16644513833),(311,1148557009912316094),(312,9445881507354093289553),(314,860291444757594268),(316,15053106167432971141196),(317,762601592786743232667771396116),(319,224851335888900),(320,9445872513898734010525),(321,124258908332187),(328,1697926886896476189),(332,102770058275970783923052564),(335,762589200042650528713487319046),(338,63140905975317195086882775011676340270),(339,103915996954781),(340,4058770141607283441705),(341,139100905914525),(345,139103053660317),(346,53332622671913),(347,99143871148965503038455812),(348,102769025258302657396310036),(355,4685896367176086364180),(357,77380587534781988810170577),(358,1441220604396478512),(360,1697913691145994287),(370,18790645777),(381,940927525705320017646215143444),(384,846822926517796884433173405778),(391,6494042131851214160008),(395,122115602805093649527840821),(403,1148557008570163357),(404,224306412503116),(406,562997787881807901),(412,114860939934234693262360653),(414,1008905279020638229),(416,1013430327111753876),(418,9445872495206566863053),(421,1153060606586691772),(425,9335174023513430990996),(427,138554371514557),(431,1720444885033164879),(434,9445881522747860590773),(436,227057674674255),(437,69825901346903),(439,9445746396616225054880),(441,436899746758705172),(443,15436669071),(444,1076479072627450006),(447,463924094107770948),(450,193520556679197),(456,111234163051921928396480529),(472,4612231000715570683924),(478,59378191638545),(482,8302025743848468381841),(493,124832438024648248009474088),(495,1540298698364862486),(497,14967038156),(499,115465624213971494951698470),(515,15237452008780970213426),(516,9445872513898734067886),(517,572025879065829463),(518,2941225),(519,3984960646214528458837),(522,77077507502626044578029774),(523,1017933926738911410),(524,8080633274370245238932),(547,139103322218702),(550,9408771817283475685518),(555,103907070386196),(562,4095641104608263618604),(563,1135030266232430748),(573,3542202753600629358668),(574,68726255525917),(575,12913288357382778961998),(578,1144031967324389497),(585,8449613206687674122437),(590,9335079445721561866444),(591,9408979014756534509774),(594,2454426598546055336496124318244882),(595,106390084249006639556182060),(611,633902377437149884406499500192),(615,213861857525859),(619,77078245408419437501218966),(620,140204511453359),(623,13577375647635077586992),(624,114860570999345522087223366),(625,9335174023513430991036),(626,77379554490089513927573649),(627,8597155632980245651604),(638,13209129821303330324487),(640,631424987086797864001653383302),(641,26391030841364),(642,8302025743849005645984),(643,13909844948905871671304),(648,8438054361199903230157965350174761),(663,1824111782659244038),(664,1603350193599430733),(665,563005484932898857),(666,37480722248663321169739820),(671,9408979025202096079020),(685,1328715823648489478),(686,9445881522747927412910),(690,32988100476936),(694,111232096363470263503101960),(695,544982837938790420),(704,1878068121400131634),(722,1148557009912266936),(732,21475328017),(736,436899746759098376),(742,3449189),(745,1531384958538129417),(755,1720444884831682607),(756,153933171556359),(758,520005957579189260075760678861432808325124),(760,945824578020912700774846922813),(779,69824827482160),(780,216055242866692),(781,153935184994309),(782,32988570394644),(783,1148557009174143191),(784,213858904293420),(785,222652312633348),(786,3318039),(787,1333121018596024361),(788,1603340847750471748),(789,4649007398023202455628),(790,4685959440113609506864),(791,1148555359436914863),(793,3547445),(794,1661854653530554376),(796,12544200348022692020230),(797,3318029),(798,1585336894333083677),(800,3252503),(801,387322213545590788),(802,4464562473632761446429),(805,972895731307806868),(807,3514649),(808,3547417),(809,175930249445405),(810,180326148710470),(811,126033652911562739270451205),(812,8458398706495536186236740628414484),(813,495455339148984400),(814,3547421),(816,3252517),(818,3350821),(820,3252519),(821,77379554463065167384281233),(823,3350823),(825,96718714711660400531062828),(826,3449129),(827,213861052039244),(828,436900846270488596),(829,3547433),(830,4612140929274456907796),(832,217707194990636),(834,222105241501740),(835,224854020571180),(836,222657145061452),(837,436900846270488598),(839,1148541614467752086),(840,1010274538050019157286694084686),(841,140202431127709),(846,8560329705974398263431),(848,8120664112),(854,3547457),(855,3252549),(856,14315123807345938309124),(857,3252551),(858,3318085),(861,218259904036963),(862,3318087),(865,180876911181865),(866,216195324518252552),(867,3984951637365066612804),(869,3006815),(870,224307217989731),(871,1121523864994226360),(872,224855832305670),(873,3318109),(874,762589200042650530362150666244),(875,762589200042650530363560067078),(876,68726255165481),(878,22884458516),(883,3800466180030908203016),(885,3449175),(889,9408884439714182652111),(890,4026867732),(891,1711436584253612092),(894,1139547610023633044),(895,38388006886672702141603886),(896,4649011904371877331020),(897,56825896815999337094086801),(898,544968543817842708),(903,162730942472230),(904,1148557008301646014),(906,68916446482411162749247630),(907,202318528946193),(908,1787976885586771972),(909,9335169523762027266236),(911,1878056575655247892),(913,1612345298024521769),(916,1711436586065633340),(918,1013428127954018461),(919,3481959),(921,999917878962077875),(922,3285357),(923,4612231013362706186300),(925,140202699579596),(926,1044962114592628775),(927,8120680465),(928,16980295892),(932,3481969),(933,972894630654484501),(935,1860053722890649650),(937,1121514519010222121),(941,9335065929974743187604),(945,6493974569610130817105),(946,563017580701925422),(948,1153061709319626942),(949,1153061709319880919),(954,1612349146651058246),(955,563005485268566057),(961,68725651447861),(962,1076419691079778384),(971,1031448570488528965),(975,29139809837076),(976,3320805789321354469380),(981,77380587557302186171629781),(983,4686036001304657494057),(984,15237506057473788264470),(985,197369115754501),(987,463918593931976726),(988,3726625135248686743572),(989,1387155418031472676),(990,1540282205959020614),(993,180324605132841),(994,1139541013222342862),(996,812186593374775202268337193009),(998,446499648925451108525249122385554298781704),(1008,32946770778245046251143196),(1033,1540287703718486098),(1034,56826586148181901351099326660969087020),(1035,572025880273846364),(1036,828761848849604741),(1038,1720444885033271358),(1039,53332622516244),(1040,114860497212369227316109380),(1041,7464233776523039370340580437917740),(1042,10469679125),(1043,3416421),(1044,4058770140507771895876),(1045,6308945927),(1047,9408812373322977894598),(1048,3383639),(1049,3416445),(1052,4612235516962065334364),(1053,13209345994085242626116),(1054,1720444884832018494),(1055,9445881502405955821775),(1056,222122824155189),(1057,43985162895368),(1058,4624845006277130040834134710657085),(1059,117108525670534),(1060,1531274456545263635),(1061,1130524467246309524),(1062,18790662161),(1063,13909417048110218911785),(1065,3383679),(1066,3137917),(1067,4686036001307274739760),(1068,4686036004056188289104),(1069,1387177408264028189),(1070,972895731105652807),(1071,1148557009912430812),(1073,1612349146651205702),(1074,572025880273862718),(1076,3121473),(1077,22012280849),(1078,1148557009912299708),(1080,4686022490508124471376),(1081,1148557009912398040),(1082,5111741693517791455449574748192925),(1083,1616848897383784530),(1084,1878056576125411364),(1085,3416405),(1086,1589824000480542749),(1087,3448953),(1088,3514721),(1089,126457864577158),(1090,14905230449475850674213),(1091,279256165802983444),(1092,3449173),(1093,76473745596118427185619124),(1095,1720444884831576111),(1096,59157785532600660625068482119938523214),(1097,1040449722765156487),(1098,202317521985581),(1099,1148557008301686972),(1100,4686036001307274739750),(1103,7674638264415596716168),(1104,3023207),(1105,14094924830806597419078),(1106,3320765255823988736044),(1107,1139511872942481555),(1108,959370087072440467),(1110,990910679707459732),(1111,9445872513898734067869),(1112,21476401200),(1113,9335025395928627650708),(1114,121510330744989),(1115,3416373),(1119,563005485268844629),(1120,1139534415213011077),(1121,29319919527918515213860884),(1122,3579082728199984545812),(1124,1148557009912398008),(1126,13134568224772871036973),(1127,3136320334185749331972),(1128,1531279404817883165),(1129,66527366266927),(1130,1121522215793655977),(1131,495449291633590320),(1132,3383655),(1134,15385071001765033975876),(1135,15384967400829514850324),(1138,9445872513899069612189),(1140,66497856833787026402869393),(1141,187472101801992),(1142,1711554783766814797),(1143,117110136283270),(1144,1445688469291941908),(1145,21475328041),(1146,3121509),(1147,21475344425),(1148,563017030878871612),(1150,8560320698774942154901),(1151,4612176960270029504558),(1152,38387896242240905932324934),(1153,3449161),(1154,436900846270709768),(1155,436900846270726152),(1156,1153061709319880926),(1157,77380587498748243787415740),(1158,63145550647117941295935112918241165316),(1160,1711436585126076507),(1161,414377900465373204),(1162,8523409190731657134287),(1163,1040453574210543748),(1164,139100905971886),(1165,4612235510914550038588),(1166,4612235510914415722556),(1167,1333121018595975206),(1168,1013430327178879174),(1169,178676679950412),(1170,114861087508179586625536036),(1174,139102919516317),(1175,69825901289489),(1177,3481929),(1178,436895897662758932),(1179,309513120667416354780671737885),(1182,4686035992510107975709),(1183,3121495),(1184,3449113),(1185,102770058244436240212721684),(1187,436899747497435206),(1188,42540407589477549259031706479166587036),(1189,1711437685778645084),(1192,9408852905719825146001),(1193,9187514498681872752846),(1194,222122824687676),(1195,572025878931578972),(1196,15301845101),(1197,233653603672112),(1199,23623114844),(1200,454916894383292445),(1201,68725986926652),(1202,3984951637364395507720),(1204,9445746396066469290144),(1205,123710025187532),(1206,563017030878797872),(1207,436887649513685000),(1208,114852565035843692616187925),(1209,18790916101),(1210,1657394489109307440),(1211,139103053717710),(1212,18791718932),(1213,208915598884909),(1214,1711436586065240109),(1215,436899197473169428),(1216,3514697),(1217,38085258954455229361668140),(1218,1153060607123431581),(1219,4058770141607484588068),(1220,180326417072136),(1221,180325276237865),(1222,9408960997608574828742),(1223,1531279404817883156),(1224,563005484933226578),(1225,14020088513048997437500),(1227,15301517381),(1228,218254266122244),(1229,53332622753860),(1230,572025879401029680),(1231,1711437685778587740),(1232,18790817812),(1233,9408839379524223475862),(1234,1603350193733673028),(1235,9408979025202364735701),(1236,12080291861),(1237,1612356293946564678),(1239,1531305793096949828),(1241,8449455563656137965702),(1242,14020088505353087189077),(1244,4612140935872332218436),(1245,180326417088520),(1246,180326417088553),(1247,1711498158918287452),(1249,123709890871453),(1251,180326417088580),(1252,1711436586065436741),(1253,77379554463061318959366301),(1254,1612358492500041815),(1255,114861087508179586625601596),(1256,217709342736460),(1257,77379554476576516559077533),(1258,1837662170403053655),(1259,1711436584052219964),(1261,486442092244631600),(1262,53332488536072),(1263,77380587521246997182128276),(1264,454916894853079110),(1265,14056914439506230026321),(1266,1071983720074371111),(1268,2695449),(1269,1040455766186188839),(1271,66498853138076352968785928),(1272,436895898468384797),(1273,1950091627557322772),(1274,563017031751532604),(1275,572025880273715260),(1277,544992186069606422),(1278,68726255427601),(1279,572025880273731646),(1280,1035944471051493460),(1281,1022420481855627428),(1282,180333128056873),(1284,1022418282630906004),(1285,9408852906269715513494),(1286,2515258979331274567612900883611652),(1287,1612349146651090982),(1288,886396201584154557727891636268),(1289,572017632124321840),(1290,9445746396616225120416),(1291,1612349146651205670),(1292,255041339906475640975700172804),(1293,222656809050118),(1294,414377899525832712),(1296,1121514519010779269),(1297,633901773121827541580049457358),(1298,1720444885033402430),(1299,16912711741),(1300,1130533264211607716),(1301,810733704968315012),(1302,1135032458745126981),(1303,1153058408234655928),(1304,31131979875570177766735876),(1305,9408960997608910422173),(1307,224306882363473),(1308,1139540462862303411),(1310,1837662168523980829),(1311,15938558890169411821616),(1312,3023129),(1313,1860056472005361702),(1314,1657393389127729200),(1315,544961945942654984),(1316,11363433067675876753413),(1318,1153061709319692478),(1319,1148554809278374072),(1320,1153061707776221399),(1322,8191322747111268819079),(1323,8117540287063797440669),(1324,4612231004563861577748),(1325,1148557009912176828),(1326,136349106503689),(1327,563016480049242141),(1328,1612358492500017239),(1329,1585320401323122775),(1330,1711436584052031547),(1331,486444290798125097),(1332,111230621286068629181153360),(1333,193522435891277),(1334,76473819383094722090934476),(1335,1585335794821406800),(1336,1711437685778587708),(1337,1139542110049312935),(1338,7708187255893969360901993266790460),(1339,15385147562958699274317),(1340,208915598639163),(1341,114861087508179586625798212),(1342,436900846740561928),(1344,563005484933242965),(1345,153937332477957),(1346,8302007728900404772999),(1347,8120352785),(1348,1013430327178879111),(1349,69827109331031),(1350,307037240588845604124800106500),(1351,77380587498732848476881044),(1352,812173293788694299554171133980),(1353,202318662983721),(1354,8120352788),(1355,7464738855454346645775841684537429),(1356,990910129817288852),(1357,1139529467276009619),(1358,14021128846212858257453),(1359,175930384293947),(1360,14967038078),(1361,216057591799814),(1362,107599010086635118155767844),(1363,77078319285482020820205758),(1364,1333121018260430853),(1366,216195324518236168),(1367,66525822763016),(1368,66525822746632),(1369,8117535783463230546077),(1371,1720444884026376251),(1372,623989487689483388551901184148),(1373,1873554075674099734),(1374,1612464595372122159),(1375,25568968745),(1376,193520556818511),(1377,999917329072046230),(1378,1531292598890307652),(1379,34088887173140),(1380,32988570222600),(1382,4058747605463849050150),(1383,188022797295635),(1384,1715930838434857028),(1385,8412688192243149996164),(1386,7674552679528794259592),(1387,563009333223563293),(1388,8043753310768959438996),(1389,1824027674583752780),(1390,1783495277937418316),(1391,1004420928631717972),(1392,1121517267924459668),(1393,38387933023129165116063788),(1394,1585335794821480477),(1395,7221379702755242727682439632977940),(1396,1130504673687797908),(1397,14462706768234515324934),(1398,68010268680586249578455185),(1399,436900846270316552),(1400,138544975421525),(1401,1878060425020194884),(1402,122602056392724),(1403,8389361709),(1404,1153061707776245979),(1406,53332153065494),(1408,1711436584656011315),(1409,9445881521098660233422),(1410,9445881522747927675086),(1411,18790801415),(1412,14056914439506230026281),(1413,563009332753801245),(1414,1720444885033402462),(1415,66498484090639526938181777),(1416,7674638264415596716172),(1418,564567156693371961605902041245),(1419,1585447395251576900),(1420,8080646798916378140820),(1421,210015244730415),(1422,1387137825576951828),(1423,9408960992658691424352),(1424,1477237308465381417),(1425,99143944944950097314693188),(1426,7140220307235901612792333329858628),(1427,15975119085003753037832),(1428,1585335794821365789),(1429,26642366473),(1430,841824919265759784256474759172),(1431,563016480049487932),(1432,131407076188294),(1433,8120967262),(1434,1139547610023657656),(1435,1148554809278398648),(1436,14021128846212858413109),(1437,1477236208819552264),(1438,4612140935871996657717),(1439,12544348973407935283220),(1440,732949363068061302342146899973),(1442,69521204589670402033369222),(1443,196819494387791),(1444,1720444883556876350),(1445,495449291499372592),(1446,9335178527112722612397),(1448,972895731307823254),(1449,99516339626118),(1450,574473397238435683150463410340),(1452,1720444882952806479),(1453,224855966539780),(1454,103366625970308452287348740),(1455,8265136760400524206236),(1456,990910679573217349),(1457,17114325164),(1459,22012264465),(1460,222105442828317),(1461,202326045106217),(1462,1387141674538803220),(1463,1878069770868924436),(1464,13578406989543475290157),(1466,990910679573217413),(1467,972894631594926228),(1468,1441321209106374676),(1469,66525151658025),(1470,38388006945227194952753220),(1471,9445872513898264248477),(1472,2924897),(1473,119860794851527),(1474,118207634522244),(1475,180325276221445),(1476,4685972943763988234284),(1477,972895731106570390),(1478,1121518367436087446),(1480,1031444175731146949),(1481,202317522370657),(1482,1148554809748234456),(1483,9445881507353825247377),(1484,999917878962176135),(1485,999917878962151559),(1486,1121518367436087431),(1488,1040453574143393927),(1490,3800434649884640452626),(1491,999917328870793351),(1492,1130525566757953671),(1493,8302007727800892760212),(1494,9445881507354093682848),(1495,1144052859118870598),(1497,567514580172357676),(1498,37480131907821365579317276),(1500,24696963089),(1501,138554371571901),(1502,633902378359608692429211500750),(1503,1121523315305283753),(1504,202317522141225),(1505,1711436585126035509),(1506,108207052182773762571952211),(1508,4685968444013859700798),(1509,8523368657784918950023),(1510,69521425955105635693084806),(1511,9445746363622755115089),(1512,65289927304980062171430920),(1513,1842126185061228564),(1514,563006585048694801),(1515,3763397025106856566790),(1516,963886878959804444),(1517,175930249560117),(1520,1837528577726980174),(1521,1153058409375604949),(1523,108209708004949294739423238),(1524,14021002745424701399110),(1525,1612345298226176079),(1526,110016271317446433922424869),(1527,1860047126156468231),(1528,1153061709319749852),(1529,16040902799),(1530,1603336999258464292),(1531,13134644787066249322537),(1532,68727597416477),(1533,8120336392),(1535,202317522280496),(1536,1148554809278390456),(1537,1720497661725851751),(1538,1148554809748234424),(1539,19864559654),(1542,153937466695687),(1544,1720444883556851799),(1545,9187478466036428349572),(1546,1139547610493493461),(1547,99143871148965503710101574),(1548,1148555359906676911),(1549,37480131907821365780660252),(1550,1148554809278374045),(1551,1139534415213011092),(1552,1837521980522930254),(1553,1040450275608510599),(1554,7674638256168252833927),(1555,1148557009174143198),(1556,66524614664221),(1557,224853684822022),(1558,116558701961237),(1559,188023401275411),(1560,1139537163924217958),(1561,563005485268828220),(1562,1612349146651181143),(1563,1121518367771648213),(1566,1121522209820368993),(1567,1540287703248683030),(1569,10773348927599706152964),(1572,15089675365617135403014),(1573,15385147566807593812028),(1574,4612181469917105127484),(1575,9408852905719624155286),(1576,202315508604967),(1577,1139534415213011140),(1579,1720444884026613847),(1580,38386900045993434027507756),(1582,123709689569425),(1583,14228693133),(1585,9408852906269715611783),(1588,1612345298024448007),(1589,93394205601235258371964972),(1590,2140029502325107515398),(1591,71335183677961896652873934),(1592,1013431426824708302),(1593,1139547610023649464),(1594,7464233776522707238867563194990636),(1595,261234070107865097),(1596,29017651170518961356374044),(1597,9261301474976778084557),(1598,1697926886695206991),(1599,123153691615285),(1600,103915929854108),(1601,9445872500154973225117),(1602,1783478785128718412),(1603,1720444885033148487),(1604,8117526774614708363397),(1605,117661570228361),(1606,10920927384338698674184),(1607,1720444885033345086),(1608,1062975421307985957),(1612,1612349146651090995),(1613,1477237308465479748),(1615,1657393389731881008),(1620,1657394488773713968),(1621,572013784034951216),(1623,161082346160172),(1624,1711436585126027349),(1625,68727597342768),(1626,76171071383307859187179668),(1627,60479649595440),(1629,162730942472228),(1630,544992185599803414),(1634,1711437685778645052),(1635,69825901371479),(1636,68726255525973),(1638,1616862093603823717),(1640,4021845121114304888878),(1641,37782363340203724858834988),(1643,572025879065829446),(1647,1531279404348096532),(1649,1387177408666705956),(1651,4026695697),(1656,1333121018059104264),(1658,210015244632123),(1661,180325276221481),(1662,10920756244804012417032),(1663,202317387923497),(1664,1711436585126060123),(1666,1711436585125765173),(1667,13429788191944442781740),(1668,27203708975711765798461486),(1669,1720444885033345118),(1670,202317522141229),(1671,3320765255823988760620),(1672,911161954062282354514417287244),(1673,21476401212),(1674,1697925787183595597),(1676,222109872152620),(1677,15385147574503235821645),(1678,1711436584656011323),(1679,1612356293946564646),(1681,1612345298024652847),(1682,1531274456545263621),(1683,1657368647431487533),(1684,1261055727171174407),(1685,1531279404348096565),(1686,202316515500080),(1692,1148541615004565708),(1694,563016480049553468),(1696,161085299392611),(1698,208915598770235),(1700,89471357796387604540751878),(1702,1711436585125773371),(1703,102266125295759),(1704,732948758531360015135107252228),(1711,202317387923473),(1712,8120508436),(1713,1333091880732368901),(1719,47193029724323313617874886896212115460),(1720,217707195015209),(1721,13429788191944442880044),(1727,180326282944580),(1730,8120967260),(1731,1657385141381210181),(1736,1387176309222187044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70466f839f0c45 0x13402986ad10f6 0x12a448287130e12 0x2ce16e838b0166) (w 0x18142da80790501 0x231420e80b30fba 0x1e6428b87bf1352 0x143ea82dd13e2)) (q (w 0x148c54b40798716 0x10744c087450bc2 0x2fd44628725104e 0x280c12f81590172) (w 0x1a742c1858b0996 0x1e413382b1010e 0xb744f88799015e 0x10c3e883f50f9e))) (q (q (w 0x13d43e9803b0716 0xee00287d50a2e 0xec1fc83f70159 0x99c05780788077) (w 0xe641f44079977e 0x22fc4c882f308d6 0x1e43ed842d00aa 0x143ea81050fa2)) (q (w 0x2bca02ac7d30076 0x11416b87090996 0x11ac2fc83cd0952 0x1162d08c37074e) (w 0x1e1c645803f15a9 0x65467385430a1e 0x2e4626832b0686 0xb5c178834f0016)))) (q (q (q (w 0xe2c1e68b75079e 0x1f5423e879901b6 0x1e613d80fa807f 0xf5432886330172) (w 0xa416b874d0432 0x18c2a18c4d0ad2 0x1143e8803f0b12 0x149414b8099083a)) (q (w 0x1efc2d087db0c1e 0x1f3c01d8bbf04ce 0x143ea851700aa 0x188a014c7d30716) (w 0x1e1c0e088930142 0x15c02680530d5a 0xb5c25489050e26 0x30dc1e68b7508d6))) (q (q (w 0xe2c5df82670f7e 0xfe1d387dd0fa6 0x31c022c65112f1 0xcc43cc87131716) (w 0x1174230844b12be 0x1f441d3803f083a 0x145c01488730086 0x2efc13387bf0fa6)) (q (w 0xa601d80550f9e 0x2e406388b30f31 0x150c2f58300807f 0x214c41883690d22) (w 0x26a44cb83ba8087 0x1f441d387cf00ab 0x86411086870086 0xe644b688f9153e))))) (q (q (q (q (w 0x1db444487670b12 0x1dcc356876f0e92 0x14942d582970286 0x1f743ed87bf0faa) (w 0x16845ca82670c16 0xec0028517177e 0x18a402a40438052 0x1e6202ac7d5132e)) (q (w 0x92442d80b91756 0x21e48a833080c7 0x1e422884450fa2 0x137416b8243079a) (w 0x1f3c031857d09b6 0x17343a481d700aa 0x1dbc32886331112 0xa5c0a187730eda))) (q (q (w 0x1f743ed85ab0a4a 0x1efc2d08b950c16 0xa40218bbf04ce 0x1428b87d50076) (w 0xb5c5688a708053 0x2c541ea87dd050e 0x1e640a880e31466 0x1f5429286ad0ca6)) (q (w 0x187201dc7ad0446 0xf5405c80e3144e 0xec39384db05ae 0x88c3ea85250b86) (w 0x2b5c3cc403b8f5a 0x1eb401d841d08aa 0x2a4201dc7d50a4a 0x33fc32687471206)))) (q (q (q (w 0x4741c5847d0472 0x10e11f805b0a4a 0x10c3e983f90075 0xecc3d687d504d2) (w 0x1f0c4f5856a80ab 0x19ec48187490e1e 0x1ca43b9876d0ede 0x1e1c0aa8b15050e)) (q (w 0x11541ea82d7077a 0x1f5429287ad01c6 0x1ca4434865280c7 0x18e0318a270f32) (w 0x88c02187d307f2 0xecc3d680050faa 0xd2400e40798b86 0x132c03c8268803b))) (q (q (w 0x1401480550aea 0x314c12c834a80ab 0x1f4c30586fd093a 0x13c13487d1023a) (w 0x1f6c00280290f5a 0xe54264405580aa 0x20940ac89de80f3 0x19ec1728cbb0172)) (q (w 0x1f6c364860b0ca2 0x2ec3df89fd16ce 0x115c54740998446 0x8c4128a1d083a) (w 0x1f5405d87bf00b6 0x1962056c7ad0446 0x40450e8649083a 0x1ee2057c0b904b2)))))) (q (q (q (q (q (w 0x8c056882502b2 0x88c3df805b015e 0x1eb405d80990f0e 0xe544e540238faa) (w 0x55433589d30662 0x8c3ed867d104a 0x2643c387d107ee 0x2ec3df811d0fa6)) (q (w 0x8e3ea87ad132e 0x5541ca84590a09 0xfbc2c48040815b 0x1061838487122a) (w 0x1b0a056c0ad0661 0xbcc26087c306fa 0x2b422489210902 0x19f441281550082))) (q (q (w 0x182c2ce87db0a4a 0xfdc04c87870046 0x2ec3df811d0fa6 0x1f5401487ad132e) (w 0x1f4402a87cf000a 0x244c4bf87a08047 0x4c43ed842d0736 0x16b423688388083)) (q (w 0x1b4402581868133 0x26451b88a516b6 0xa341c483830082 0x14cc3bb805113b6) (w 0x1f6c21685250446 0x8fc13440418262 0x153410d88a48097 0x16ac095899d0a96)))) (q (q (q (w 0x109421b85250446 0x1f52028c1310fb6 0x4c43ed80051502 0x5541388a66815b) (w 0x1f7430489fd0f0e 0x1e64056841d00a2 0x149402087d31616 0x1f3c01181310fb6)) (q (w 0x1eb400287d500aa 0x2e442240238052 0x2dbc46e8155139e 0x14443cc88271066) (w 0x1efc16e85251616 0xe1c3d687d50176 0x1e1c1c587d30702 0x31cc3a04041871e))) (q (q (w 0xe2c3e980410fb6 0x1f4a020c3b3000a 0x1d040988c73023a 0x149453340518766) (w 0x1efc02080510fb6 0x1eb400287d50176 0x1efa020c0230052 0x1eb43ea86d90086)) (q (w 0x13e02787db0087 0x308c00540518f9e 0xa402187d280ab 0x402021c041000a) (w 0x8e43df864d007e 0xe9c02187db023a 0x143ea80510fa2 0x1f3c01487ad00b6))))) (q (q (q (q (w 0x1f4201fc7d30082 0x1f4c01f83f5009e 0x1043e780050052 0xec2658062807f) (w 0xfe459b87dd0b56 0x1eb436c87bf0446 0xfc0c187db0052 0x1f5401180410f9e)) (q (w 0xa6c3434005800a 0x9e01382488047 0x149421d809311a1 0xa8c06386f48053) (w 0xfe1ec85648077 0x2b82020cbd313a9 0x2e457a404388c2 0x22a027cae1186e))) (q (q (w 0x2f44075868b10ba 0x18e1c5805180b6 0x2492049c11d0f7d 0x2b629288271066) (w 0x1682057c223193d 0x20cc53d40b38c16 0xf3205dc525104e 0x2a06dc3a707ea)) (q (w 0x3a60218a9b01c2 0x2baa082c2931711 0x23d44cf410b8c32 0x149416e8c4a821f) (w 0x114c16584c8823b 0x4ae1d48b188247 0x522099c60517e1 0x1c0a09ac081058a)))) (q (q (q (w 0x42409a808f054e 0x1b404740d981b2 0x194a084c135025a 0x55403c412d8446) (w 0x4e62928b7c80f3 0x2b744e8854b1791 0x55e2d8847a8293 0x24220b3c36708f5)) (q (w 0x4e20bbc555092e 0x7e465b413985ba 0xcec591417b83e2 0x61614488868303) (w 0x1ac20c3c0eb1795 0xdbc69c41978cee 0x252203cc0790986 0x2c0c2fd832b06e2))) (q (q (w 0x99c3df419995f2 0x6a642a8a70833f 0x25c412441ab9a16 0x6b645b88331896) (w 0x15ac2b9833708c9 0x237c16b82fa835f 0x6ee2668b3c8363 0x14944198b010359)) (q (w 0xebc07983ea835b 0x71e3058c82837f 0x63a0e4c5b90f0d 0x5944c3418f8606) (w 0x15c20b2c2210a52 0x2e441e641cb9a1e 0x142418af883af 0x14942958c1683bb))))))) (q (q (q (q (q (q (w 0x25dc5c880da83bf 0x20bc1ba890883c7 0x32c07e41e5892e 0x6dc26e41e980a6) (w 0xf444141b78a52 0xddc03680f7012a 0x2c60588a98807b 0xf6a0f5c0cf0571)) (q (w 0x1cb43df41ef85f2 0x38e07187be83f3 0x2b020fec421128d 0x7cc40a420388e2) (w 0x2f6c16a857f0462 0x1aac1248b790842 0x193c45b814d1062 0x82614b86490c8e))) (q (q (w 0x192410484310299 0xcbc24884148417 0x8261048100841b 0x84e2d684211235) (w 0x85e2a6888f0ae1 0x1d8435684df05a5 0x25d210dc75d0e92 0x31c5bc422783b2)) (q (w 0x50c0e78d90845f 0x73e14981db05aa 0x8d64e483870649 0x1efa11dc2ad0f7d) (w 0x5bc3df417982f2 0x8f612e87be82df 0x1efa123c8190f7d 0x98c3df424d84be)))) (q (q (q (w 0x95e13287be84ab 0x1efa06fc0df0f7d 0x9643df40dd81ba 0x39607287be84b3) (w 0x1efa0b9c1730f7d 0x8dc3df425184a2 0x5d60ba87be846f 0x1efa0bfc17f0f7d)) (q (w 0xabc3df425b8562 0x97e45787be84bb 0x1efa131c2a70f7d 0x280c3df42659232) (w 0x9a650487be84cf 0x1efa05bc0b70f7d 0x29cc3df42719566 0x9ee47287be84ef))) (q (q (w 0x1efa13ecb530f7d 0x23bc3df4281930a 0xa9e64487be850b 0xcf2156c23f1901) (w 0x2143df42af847e 0x23e04787be810b 0x1efa158c3650f7d 0x8fc13a42c1914e)) (q (w 0xb2e20487be84eb 0x1efa178c23f1455 0x22a43df41038206 0xc0611f888a85f7) (w 0x1efa073c23f01cd 0x8fc09743039366 0x8fe57487be825f 0x1efa130c2610f7d))))) (q (q (q (q (w 0x3643df430b96aa 0x42608487be81b3 0x250a188ca570f7d 0x1f8a18fc0130022) (w 0x2072199c7e5000a 0x59e2d585ef02ce 0xcde1af8c870645 0x1d5c06a8657049d)) (q (w 0x16206ac7610c66 0x26043b0867b0b22 0x164c3ae87490ebe 0x6944f28322867b) (w 0xd1e0ad824e8687 0x2221a4c0cb1491 0x223c684434f8d5a 0x31f42b58d0104da))) (q (q (w 0x1d243ab88330236 0x214c58688650eba 0x16ac2ca8d150eaa 0xccc09887ee86a3) (w 0x334c53b88a486ab 0xd9629288331962 0xdee13188e9011d 0x75e1f983a703ad)) (q (w 0x2a1c4c26909dd 0x23043ad80ab1732 0xfcc3478489074e 0x8e14680228157) (w 0x426084813504c5 0x14942968caf02d9 0x22dc419802682db 0x1f6c08789a48727)))) (q (q (q (w 0x2332087c7dd0faa 0x4c43ed439583a6 0xe5e24484c68263 0xa6645b887b0531) (w 0xb744138aa510f1 0xeae56d84a68753 0x2b8a1d7c2231951 0xe1c429883d156e)) (q (w 0x1c7410c82210702 0xb74030862d1052 0x323a030c545099a 0x233c69541a98352) (w 0x15f439186d4877b 0x93c124815b02be 0x78610a81e082b7 0x17c21e1c2970299))) (q (q (w 0x62414f43398672 0x1dcc27f86330316 0x16ac0a685cb0e56 0x26aa0a6c2a30a8a) (w 0xa7e2e785cb0ac2 0x5e611d817904a9 0x35fa1e3c45f161d 0x7940f143db85ae)) (q (w 0x7961c58bc883c7 0x18cc635877312f9 0xe463643e18b56 0x125c24887c487cb) (w 0x22946698d3c87d7 0xb9606782e487f7 0x20cc14b80cf0361 0x16ec1d6810c8363)))))) (q (q (q (q (q (w 0x331429683fa875b 0x1a406f813687f7 0x10461c085688813 0x1d843ab86330361) (w 0x248454483128363 0x347a209c3f70627 0x23642a2821718a2 0x1d743a4875510a6)) (q (w 0x12fc63d8b82882b 0x347a20dc58507d2 0x4c20f8c88f03e2 0x29045dc432d865a) (w 0x1419784128897 0x113e6918a108827 0xae222bc3770295 0x95219ac3bf066a))) (q (q (w 0x300c5e24459935e 0x72a22ec5450aee 0x2cea0e5c4750946 0x4ca192c32506b6) (w 0x18145288b0516be 0x324573435b800a 0x119624684e488c7 0xc601880391675)) (q (w 0x242c2ef834b14d9 0xab42ef434b88a6 0x22156c5b50aba 0x3162004c61b0c46) (w 0x342c68a8cf5057e 0x1d544298545191e 0x16ac3ab883312f6 0x236442983e68907)))) (q (q (q (w 0x6c32543e78a8a 0x6b614b81ac8037 0x31a2246c5ad1325 0x8cc0af815b1462) (w 0x924127857d0462 0x57e57887ce82b7 0x2082038c0710f9d 0x1f42248c87b1066)) (q (w 0x19c224ac7cf00ce 0xdc32143e787ce 0x129e4818cfa893b 0x40427b895b0c99) (w 0x88c02d80910a06 0x217c291865a895b 0x9bc4bb854308d6 0xe3c6af426f8bfa))) (q (q (w 0x1d843568a74895f 0x1d7c44087571066 0x131e0ba87ac896b 0x1eb226ac5870499) (w 0x331c3eb44db91aa 0x137e1368ab689bb 0x1b52272ca270391 0x18cc167822f03e6)) (q (w 0x1a843b0802f0d5a 0xa542cb8bfb152a 0x3241d844e9818e 0x25f42278c8e8193) (w 0x20cc46c88531a0a 0x10c421087450e86 0x149426688590ad2 0x113e2a2838b0b56))))) (q (q (q (q (w 0x1e2209bc27d026d 0x13de3c5879100ce 0x2f62282cbb3015d 0x3242285c79d001e) (w 0x3c3a0450d8996 0x1d24688450f8fa2 0x164c59985230eba 0xe2c250825b0e36)) (q (w 0x31d2288c7d900ce 0x2c5c1b3821905ba 0x22431582891a5a 0xe2c2548b790ade) (w 0x260431986ad00ce 0x1d84067875d0e92 0x144e2c9875f1102 0x15dc02680530bd9))) (q (q (w 0x1d5c43d83bb1312 0x1d7c4c0875510a6 0x10b428945178b26 0x3542289c41f0856) (w 0x16c4de8d490072 0xb7c0428c430f5a 0x2c8c16b899705ba 0x1f5c332866f0d66)) (q (w 0x152c2a28c2113a2 0x19c1c58b930ae6 0x147a042c41f0856 0x13ac0ba817f00aa) (w 0x160c16b89971452 0x21202ac5e10b0a 0x19c3e880550a46 0x2a3202ac41d0fb2)))) (q (q (q (w 0x145c0268053162e 0x144405b80551312 0x22043a4851304b6 0x1d7c3ae867b1302) (w 0x107c0af85930ec2 0x1074038842d0856 0x1f4425084011b0a 0x1563e787d900ce)) (q (w 0x84a042c6c11641 0xb740b141758dee 0x77630481dc82ff 0xd52109c4991735) (w 0x144a943559862 0xf160a983c48803 0x4c2232c15308c9 0x145814511927a))) (q (q (w 0x145e68d81308a27 0x2a9a081c1030501 0x181c1584533800a 0x2360a7808c8563) (w 0x1e229bc47114f9 0x7d40f8407982aa 0x7d614b839283e3 0x45a04cc4210131)) (q (w 0x7dc0bd41178b56 0x4260a7810882f7 0x1f221bdc14f06f5 0x74c68743938a56) (w 0x336066831e83a7 0x1eb218fc4cd09f9 0x5bc3d6422b8456 0x13f628c87ac82df)))))))) (q (q (q (q (q (q (q (w 0x1eb228ac5150f59 0x17c3d642298452 0x17602e87ac80bf 0x1eb20b9c1730f59) (w 0x64c3d641b38366 0x6560ca87ac8327 0x1eb20b8c1710f59 0x6d43d6419f833e)) (q (w 0x6f60de87ac836b 0x147a28cc19b0a41 0x66c28e451f8336 0x12e0cd804a8a3b) (w 0x13ba0cdc2970415 0xe34557420b898e 0x338c01a890c8a43 0x58448f8627191a))) (q (q (w 0xa5c52c416180b6 0x20cc37b84b48a73 0x2204255835d0eae 0x17c04f435d8ebe) (w 0x27ca035c06b0456 0x13a45fd87610022 0x4606382950b2e 0x5e62c380df02f1)) (q (w 0x2d8c09f823b00e5 0x23a039c0df0276 0x37c123823f09b2 0x286c424862281bf) (w 0x12a423a8c20827f 0x85c452423b8956 0x16ac21884750946 0x1fe45b5871a842f)))) (q (q (q (w 0x1dfc39888a2848f 0x13a635b82b6896b 0x1bac33a8c2f0f99 0x240c590805b05f2) (w 0x10462a384108a83 0x274435b8381182d 0x14c0268b2b04fe 0x15561148b1084ff)) (q (w 0xd522acc26107a5 0x81e1eb8207001e 0xcc21aac01502d5 0x8cc1254445888a) (w 0xdc07e424b817a 0x126c5c640338066 0x3860708c128abb 0x2c17681bb0fe9))) (q (q (w 0x38432582d701e6 0x126c5cc8c37083a 0x15741d380050fee 0x1e3409381348377) (w 0x2f5412a808f0242 0x2884301858702f2 0x1fdc2698ad300e6 0x192c16b85c30aba)) (q (w 0x20bc1ba849701c6 0x6ec188845f0662 0x1ce002820d074e 0x1cc3fa82ed1709) (w 0xc24071864b0aba 0xc4422f8331105e 0x1fe4002820d0376 0xba41ea4073874e))))) (q (q (q (q (w 0xe9c0f1408f88be 0x49e5a28b508243 0x35342d6815d035d 0x149439480ad15ae) (w 0x1d2435288330446 0x4d614e88f30d52 0x1d3a0aec2ed0c95 0x6be46c885308ba)) (q (w 0x49a0ddc45707dd 0x7c00d4127874e 0x88c1f381a48037 0xc26411897483c7) (w 0xca21f3c28f16d9 0x23fc2958ce31892 0x8744c1856888af 0xafc2a88a24843b))) (q (q (w 0x405e86d488bb 0x1f544cb81628003 0x111e2238bf082c7 0x318c5e6417782ee) (w 0xbac514445f8912 0x11120bec53b02fa 0xa141e782eb96ee 0xe841a48b5c888b)) (q (w 0x25aa1a4c8130afe 0x7404a453b92d2 0x2fcc2b88211013a 0x1543e9401d8a86) (w 0x188c42040558b22 0x51e0a38328812b 0x146a0e8c1d11a4d 0x6d60da81bd098e)))) (q (q (q (w 0xfa20dec22b16c5 0x18042c28ba91662 0x101420343e98bfe 0x116c1938162880b) (w 0x1c4415d8c290f32 0x1d5c02a87db0c0e 0x116c03c41638b36 0x4428540798c0e)) (q (w 0x1f6c17284f700f2 0x1542c8816307fa 0x1e62cd87610ca2 0xe0410c854f0ae1) (w 0x5ac32f86770c42 0x1c0fa824f03b2 0x21ec08e88ed019e 0x3544198297091a))) (q (q (w 0x1d843198079052e 0x166c3ab875d0e92 0x1f6c689871080f3 0x3562cd87610d5a) (w 0x209429183350ad1 0xd642a185dd083a 0x127c30f889704f6 0x19443ed86070b6a)) (q (w 0x354143875d0e92 0x166c3b0875710f6 0x35603c8055092a 0x274037807f0661) (w 0x1fe62e806f984a 0x52c2c28377189d 0x73208ec48909ae 0x309404e806d00fa)))))) (q (q (q (q (q (w 0xcbc52883130976 0x4f203ec05d00fe 0x2c03fc10900be 0x27605b848901ea) (w 0x1f209ec57b168d 0x3d44d1811d037a 0x122413e81c902aa 0x52e2cd87610d5a)) (q (w 0x3dc1bd84b11415 0xb140a0822b007a 0x42404e811d16c6 0x1ab424481c902aa) (w 0xf62cd814b0ec2 0x9f40a880f50239 0x27604e811c81ef 0x4262248c5d00d5))) (q (q (w 0xf6064803d0f31 0x15ec18a85c5076d 0x348c46985710ad6 0x21ec16481c50a92) (w 0x1d243aa88d90eae 0xa3414d859b0eba 0x54407b809c8193 0x4dc084800a813b)) (q (w 0x8ac03e40f780da 0x2745b182c301ee 0x1e1c3cc8151016e 0x17943eb80c90e7e) (w 0x15401e829d050e 0x1f3c24a80d500f2 0x1e6451383b0807b 0xb5c2c5845880fb)))) (q (q (q (w 0x1f204ec4f309da 0x275c59f407d904a 0x326216887b1066 0x53c036822b013d) (w 0x148c16b849080db 0x35628787da813f 0x3de2448607088d 0x134428a86f30fb6)) (q (w 0x5da084c03d00aa 0x11a08ec4890c0e 0xc340ca805d01ea 0x25c0358d4e808f) (w 0x1fc034805f1346 0x3174023827d0016 0x1e4c0aa83ad01b2 0x26042318b670f4e))) (q (q (w 0x1d7c328887b104e 0x200c2c987610eae 0x4742448109145a 0x11e01e807900aa) (w 0xbbc01283ad00f9 0x13b427786f3069a 0x4742688515098e 0x11c01e807900aa)) (q (w 0x174c1928676807b 0x260400a81690cbe 0xa6c1d4887b16de 0x166c39b87570ebe) (w 0x1db465889b5086e 0x265c4ac87d510fe 0x12540238079007a 0x1e6401487d4802b))))) (q (q (q (q (w 0xf9c29283548053 0x19943438d4519c6 0x1a844ea81cf0432 0x20cc3b086330d5a) (w 0x165c3af88810eae 0x3214599403d852e 0x1b2c23f404794d6 0x1d8a034c3670aa6)) (q (w 0x1e62b585690422 0xb140408229041d 0x1f3a03ec5570326 0x30c4244015802a) (w 0x181c1cb849e80ff 0x2b143cb8cb08103 0x23f204bc83310f6 0x20946b040c384ce))) (q (q (w 0x47613e83028213 0x1cf209bc237082d 0x1c3c4c585710a32 0x1644112838f067a) (w 0x1d7c4c087610cf6 0x5062ca875d0e92 0x186431f83d701e1 0x3fc08080a3006a)) (q (w 0x2a0c33d8c0700b6 0x542cd87610ca2 0x349200ac0670fa2 0xd8c5e0414b9ac6) (w 0x58e02d83810646 0x3de30f837901ed 0x2eca00ac0150f9d 0x15b410e41778512)))) (q (q (q (w 0x7dc05781a08327 0x19940118d6303f6 0x1a844ea80410536 0x1944356822305a6) (w 0x1d7c44087610cf6 0x8e2cd875d0e92 0x1d84356829b11e5 0x6561478a648083)) (q (w 0x2a5415d80bd0129 0x2b0c2a180eb0c06 0x195419f82f30ad2 0x1d7c4c087610d5a) (w 0x14c026875d0e92 0x165c00a83a70a0e 0x76c39a8d72812b 0x2d1c20886fb099a))) (q (q (w 0x100c04a8bb50886 0x36140088b3308d6 0xecc3e987d70716 0x23642da85c3002a) (w 0x165c3ae87490eaa 0x132c128858e812b 0x18ac13b8b47036a 0x844291833f0e36)) (q (w 0x16442a18bff0ad2 0x686201841d0716 0x148c26684111121 0x9745a6871b0faa) (w 0x1240d0860316c6 0x236444087490a0e 0x1074201846b104e 0x1d5c3aa875f0eba))))))) (q (q (q (q (q (q (w 0xe2c2c98d851666 0x17942c887d30fae 0x542da83a707ae 0x16443098095812a) (w 0x17402f800a8343 0x53c00e860080bb 0x761c58bdb0576 0x7413882d71649)) (q (w 0x1f6c53584350f32 0xf5c2f280950f0e 0x26043b086ad0342 0x1d743a4875f1102) (w 0x1246c28403083a 0x2ccc235850700ae 0x166c1c58015074e 0x10d41ae401d8fa6))) (q (q (w 0x1d7c440829d15ca 0x107452f87988093 0xa5c0e483c515da 0x1f6c2cd87610d5a) (w 0x9041b68375184e 0x741f983a708be 0x54c38a405f802a 0x3cc00582ed0f1e)) (q (w 0xb5c5b387db0176 0xfcc1e7841d0c96 0x1d7c4c08757074e 0x309c02f82850b36) (w 0xcac1bb836d06ea 0xfcc22f8c630482 0x541d3801d0d1e 0x15e02b8520803b)))) (q (q (q (w 0x17e17982850161 0x25600a83a71741 0x18bc3c382ab0119 0x220400a85b50722) (w 0x166c3ae87490ebe 0x443cc408d812a 0x254230808c812b 0x2363e9801d002a)) (q (w 0x71400087290385 0x86402680530b52 0x1a840e785070a66 0xe2c5ed82970576) (w 0x1ab41d385e50fb6 0x7400a87610c66 0x2342cd87571066 0x254404a40018fa6))) (q (q (w 0x1a3c0758a870f0e 0x1a2000c001002a 0xe2c2b985690432 0x2a034c95f1666) (w 0x35fc07982d7054e 0xcfc02f862b07e2 0x2ccc034841d0806 0x13d42f283d712be)) (q (w 0x1d7c44089810002 0x1d743a483a71742 0x1f4c00a801d0b36 0x318c48a844480bf) (w 0x402f83a707e6 0x3582000c015003a 0x190a00ec05b164e 0x1c3c6b180a3160e))))) (q (q (q (q (w 0x19441118d6101fe 0x16c2cd87610cf6 0x624d83d70002 0x22202fc0c10fd1) (w 0x92a034cb93067e 0xef43308b2b01a6 0x134066847515ba 0x25618d8b2c811b)) (q (w 0x28e4cc80a3020d 0x4ca058c2310309 0x10743ec87dd1542 0x79205dc42d0fb6) (w 0x12d2060c4750a96 0x11d417b823b1102 0xe2c11081470d0e 0x28fc1a788d6819b))) (q (q (w 0xaf41c58545019a 0xe0c0a340cd857e 0xb1c0828bc91426 0x51c65540d38162) (w 0x2c43ec80050fae 0x143eb40b18182 0x334079c7d90183 0x107c05d80cf0162)) (q (w 0x18cc5bc40b18856 0x25042f440bb8d5a 0x2b1c11986a701e2 0x402082c887059e) (w 0x22dc43d8941011a 0x22408286a50d4e 0x107c0a480d30c82 0x236067838b0856)))) (q (q (q (w 0x1e4452e838d13dd 0xc1455186b881a7 0x1fa456f8132820b 0x2c605887ce820f) (w 0x1c2c1798903138d 0xe2c07a84a907da 0x30dc06d82d708d6 0x2d420a4c3f5074e)) (q (w 0x12a41798713008a 0xfd4022c38b1336 0x3a20c2c2d708d6 0x1f6405883f50292) (w 0x51c56440b1883a 0x274411982311656 0x18ec0538d6e81d3 0x2ec0e080fb0a5e))) (q (q (w 0x14c35686510cba 0x12a45778713009a 0xe2c14a80c719ce 0x3a607488f08177) (w 0x1cec156853d04e9 0x217c099886d0c0a 0x3340464149800a 0x107c217842b0f46)) (q (w 0x52402f800507ae 0x34340e5408d883a 0x1aa4429874919ea 0xe2c05d80890d46) (w 0x28043cd84230866 0x10740a4805f011a 0x17e3ec80050162 0x2dd417880e7024d)))))) (q (q (q (q (q (w 0x2361d383f515c2 0x2c43ec800500be 0x1454276405f883a 0x30dc23580448163) (w 0x2e406d82d707ea 0x1f640af841d15c2 0x2f422b404580be 0x15cc696803718a2)) (q (w 0x1d244dd870f0202 0x22dc48186751282 0xad435286a70d52 0x88c1c5856511e6) (w 0x108402fc05b052e 0x126424940bb808a 0x39e5938712819b 0xe2c02d881f0952))) (q (q (w 0x2e440f41278446 0xa1c069814f078e 0x11ac3d283e3056a 0x1b22069c41d008a) (w 0x2a6416b8cfb03ce 0x16c42382230716 0x107440380d31742 0x34e3d283a7008a)) (q (w 0x2c9c54c86c91409 0x128c11184ad0172 0x11402d841d024e 0x31c3cf40d381a6) (w 0x91a069c04501a6 0x1d2435588f3050e 0x12844d0864d0c9e 0x203406987e5019e)))) (q (q (q (w 0x34e20e80450176 0x3082093c0cf0959 0xd840bd80390322 0x88c04885030cf2) (w 0x13c19980cf0716 0x13e0698045083a 0x1c3c05e8b070011 0x1d3435686510cf6)) (q (w 0x2b841118107075e 0x2e457087e70172 0x34c05d8045083a 0x140464009809e) (w 0x11400484ac811b 0x13c0228127009e 0x11606687f48013 0x1f4a027c51d0165))) (q (q (w 0x36c06680918602 0x2420e87cf186e 0x1ff40d580448177 0xa5c00287f700e6) (w 0x122c23583f50fb6 0x3002022cc3701b6 0x106c28940cd8096 0x77424484bf107e)) (q (w 0x1143e740d38c12 0x116004841d0176 0x110205dc44b05c9 0x243e940db880a) (w 0x317405d8786824f 0x122c26085450826 0x143eb815107ee 0xfdc51987dc8177))))) (q (q (q (q (w 0xfdc00280d28293 0x49c05d814881a7 0x1f3a022c41d008a 0x12c63940bb811a) (w 0x1e62093c7d30fb6 0x49e09381498876 0x1cac0e0883b0d11 0x13340bf86a50d82)) (q (w 0x10e43eb87d5132e 0x1f7420e8799084e 0x1f6c30580b309fa 0x1f4c06983f7000a) (w 0x2ec0a48127083a 0x1f640228009083a 0x2c1748a848013 0xb944f48b66808b))) (q (q (w 0x1ae03581cc8177 0x12d2093c229061d 0xd1a0a4ca4307ca 0xfac099414f8542) (w 0xbf4015417b90be 0x64173402b85ee 0x14a40f9814882ff 0x2f2438388810b66)) (q (w 0x12a4438865b11ae 0x121c0eb41498a8a 0xb7c5c341918902 0xe7c1ce8ba48343) (w 0x9cc0538c768357 0xb541b9810103e6 0x31c167822f0232 0x18cc32e80a7852a)))) (q (q (q (w 0xae40448b588233 0x194443d88530772 0x1c4c38487070d5a 0xe2c46284ab05b2) (w 0x1f641fa87ce836b 0x6d606781b4837b 0x285c67a8c510d0d 0x236442987490652)) (q (w 0x1b6c370847508de 0x15141c5898f1186 0x6d40de41c385ba 0x2af41f241bd8012) (w 0x15144318a1702ca 0x1ab431988d9000e 0x1e1df86e50db6 0x5963ec81bd0409))) (q (q (w 0xb641dc813d03d5 0x2314328887b11b2 0xe2c38987090e0e 0x1ff43f4895f019e) (w 0x1400481651016 0x4f63ec83f707ea 0x18d20b2c7830ff5 0x6f60f082150312)) (q (w 0x6960c481f10349 0xee20e5c8eb077d 0x191c43d88d90eea 0x287408083150c92) (w 0xee40d5898a839f 0x1924326887b1266 0x2b320d5c05b0396 0xefc31c83150316))))))))) (q (q (q (q (q (q (q (q (w 0x5ac3dd41cb8702 0x4fc0e8857f0cc6 0x21ec14c87490772 0x1c24386804d0c66) (w 0x2d416e82df0e26 0x2d61c588c512be 0xfd4004813f8f9e 0xa1c53441d18fb2)) (q (w 0xaec48482cf0a86 0x1ab43a48769092e 0x41c389870d0566 0xe2c2f2860512be) (w 0x2d1c0e982d4820f 0x258c48e81750aea 0x23640ca82971786 0x1c2438386ad1066))) (q (q (w 0x143f1895f0e26 0x74e3f3838b019e 0x74461680cf020e 0x4f43ec83f50012) (w 0x39a083c7d9040a 0x1f8c4af84ad0446 0x73c0d540e780b6 0x296c39d89090a86)) (q (w 0x4043248299050e 0x6ae067805b0c0a 0x16c07380cf00c9 0x22c40ff4065800a) (w 0x2d2c38985430d5a 0xfd403240e78956 0x1fdc0d58164839f 0x4f408381cf0fbe)))) (q (q (q (w 0x1400483f507ee 0x255c3ff41078fb2 0x4f6002880b1012 0x5963ee844f0fa9) (w 0x2e407081850799 0x1e8c1d388b308c2 0xe2c32886ad014e 0x257c38986330cba)) (q (w 0x13f42d040a7800a 0x29c307813d01c3 0x1440581b50fc6 0x2d844e340a78942) (w 0x2d445c582f312ee 0xdcc38580eb1206 0x4f61d3838b12be 0x10e3cc80430f9d))) (q (q (w 0x4f6004813d0f9d 0x4f405c80c70085 0x2d2021c7d9020e 0x10e0048043019e) (w 0x183c07081650fb5 0x1f6400480a70086 0x1f6a053c4a1020e 0x2d64af87090786)) (q (w 0xb5c4e382f3105d 0x2d405c83d115b2 0xe9c4af870b1206 0x74a05ac005041a) (w 0x2405a813f019e 0x10c05381070fb2 0x29e30281208087 0xe2c03283a700a1))))) (q (q (q (q (w 0x41c3ec80090086 0x13f405987d28087 0x1a032c09100a3 0x1f743ea8997019e) (w 0x19402880c10f9e 0x1f6408380430012 0x2c141b8806c800f 0x1dac5b1878d06b6)) (q (w 0xb7405d849b149a 0x181400287df0fea 0x1c4409d80f680a3 0x3840d980510102) (w 0x1c30288730b4a 0x41c3ec800500ca 0x840ae40078086 0x12e425b83770036))) (q (q (w 0x9045ce800b0392 0x122c0df86ad186e 0x16ac14b85cb0ee6 0x14070860f0fba) (w 0x15144f188588037 0x2eba010c525133e 0x342c235824105e6 0x1f74116876710a6)) (q (w 0x6c14b87d70fa6 0x100200dc7db000a 0x1cc04684670936 0x23e2028c7d90fb6) (w 0xa5c4ac82bb0b52 0x26341f484fd0a02 0x12245ca860918c6 0x1f6c00280511802)))) (q (q (q (w 0x10c003801b074e 0x6e3ec8009020e 0x1963ed87830f9d 0x1e00d80070012) (w 0xe5a00dc7830fbd 0x644609406d82a2 0x1d6c039c8c108a6 0x642040c3a70fa6)) (q (w 0x532046c48718e2 0x1f743cc87d7018e 0x30dc120845505e6 0x1f6c3e98413011a) (w 0x10c08380090102 0x20600387d9000a 0x20428e804b0b4d 0x1f640028007020e))) (q (q (w 0x2f040d787428103 0x72c2bf85770af6 0x151411186dd0772 0x1fdc3ef82af0ffa) (w 0x12c59a4091800a 0x1c04080910fb2 0x1f6400481070086 0x196040800900ca)) (q (w 0x147405381ab0fbd 0x143fb820d10e6 0x1c03280510103 0x1f640218009020e) (w 0x2404087db0036 0x1c02181070fb2 0x1c03280cd00ca 0x31fc3ed40078fb2)))))) (q (q (q (q (q (w 0x4345c840098f9e 0xcfc19d88288037 0x2402021cbb51836 0x702028c2ff08f2) (w 0x19634480c701d2 0x26043a18d871935 0x2061c3873111b2 0x88c5e085410e8d)) (q (w 0x29e26880b08123 0x28f433681ef0e0d 0x2cac5ad8623190a 0x3bc076884300a6) (w 0xe2c06387b70866 0x3ea058c2f90372 0xca40268c2b0336 0xbe40fe8afd0116))) (q (q (w 0x2cac61582088167 0x7f42388c850652 0x24fc61f40b585f2 0x24da05dc3a10dee) (w 0x11e41168117045e 0x214c419829708ee 0xf9c32786ab0c8e 0x33632488b7018e)) (q (w 0x16ac11687e10b91 0x23b4246868881d3 0x1dbc370877d062e 0x46207bc2970d52) (w 0x41e38986ad0ca2 0x257a086c00509b9 0x2f9a058c0b1020e 0x204048857d0ab6)))) (q (q (q (w 0x216c07680ef070e 0x19406683e119ae 0x11dc17c85450f6e 0xdac151851108f2) (w 0xe2c05887d680cb 0x1c3ec87d1000a 0x2ca2040c7d30f32 0x2c621a85c10226)) (q (w 0x18240ee8c5d172d 0x41e23c88fe819b 0x14ea089c0070fa1 0x114c26184c9068a) (w 0x1e1c3a0815307f2 0x1c063829519ce 0x2043ed87d90c16 0x19406687dc8233))) (q (q (w 0x339c3e7878707f2 0x1f640638295065a 0x1408981190fae 0xc22032c0810fb2) (w 0x20611185451822 0x3a2032c0650f31 0x2eb2066c6171822 0x25cc311411998ba)) (q (w 0x194441881c1159e 0x12a438987070d5a 0x4861c584731056 0xaec09dc78503fd) (w 0x12a438986ad059e 0x217c143846b0a46 0x202c302886d0266 0x1184002838b0242))))) (q (q (q (q (w 0x4f600287f71012 0x4f609e8cc70fa5 0x11ac29182c50275 0x1814099885f16fe) (w 0x11841c587dd0b6a 0x1f643e88065027a 0x4ce3ed87d3000e 0x326c1d180130c31)) (q (w 0x7bc48188130cce 0xbc383870b1062 0xe2c17c89070952 0x4cc3a087e68027) (w 0x4ce00387d10262 0x3841a581250245 0x38637e83f90c16 0x1eac092836f1445))) (q (q (w 0xfe4305845b09c6 0x1bf40028c150a3a 0x19409987db01c2 0x1f4409887cf0fb2) (w 0x1d043ed40e1800e 0x77c4e489228247 0x15142d58c9b0ad2 0xdac23c847705f2)) (q (w 0x4963a186bf0ece 0x2d2009c01304a5 0x258c05980ed01de 0x3cc07082970716) (w 0x4c07940b38226 0x1042009c1130166 0x1f4a059cbeb1142 0x1dcc0ba40138026)))) (q (q (q (w 0x88c256805f164e 0x1fbc070805b052e 0x17e00387d9000a 0xa5c0dc803f0569) (w 0x4c02f80e100b6 0xe1c2958cfe807f 0x1bdc69680cd0e02 0x15043b687470ef6)) (q (w 0x44414b82230db2 0x17e00287f70766 0x14ac31988310691 0x33fc36486bf0a8e) (w 0x1d1c17c898b0122 0x2d636c82230a82 0x69c590850d1869 0x1bb433d89330e5e))) (q (q (w 0x204c29185610de2 0x16c2d683a10286 0x15dc43b40cd8446 0x33463c85cb053e) (w 0x1db405a8381070e 0x88c36c85410fea 0x44417c805f052e 0x1fac00287f70766)) (q (w 0x384009803f000e 0x31b2003c7d900ca 0x13fc22e8cf51a1a 0x23644298bef0e92) (w 0xbe407481250ede 0xdac23c84770a8a 0x54423584c106fa 0x1f74250811106d6))))))) (q (q (q (q (q (q (w 0x115414b81130182 0x1c1fc80650766 0x1c60e80e10fb2 0x242009c7d900ca) (w 0xdac23584c106fa 0x2cdc3ee403f8a8a 0xecc0a8803f0096 0x3cc36c83f908aa)) (q (w 0x1c03280e10226 0x22003c7d90026 0x2607080070b86 0x3262003c0070f9d) (w 0xf8407b82490e5e 0xa5c2d5854500a2 0x4643c340138736 0x339c30481dd02a2))) (q (q (w 0x33c14b80130fba 0x1c0608783083a 0x38400480650fb2 0x2f3c36340078226) (w 0x133416e840f1322 0x2617c839b0a4a 0x342c608810712e9 0x1d9c3b788530e92)) (q (w 0x12e01c82b68027 0x194402680330645 0xce3af89810ec2 0x22423a86bd0301) (w 0x36140908b330382 0x26043b086ad0716 0x1f7400385970ebe 0x36140348b3280a3)))) (q (q (q (w 0x1d243b086ad0a8a 0x1f7400385930eba 0x412028c7d300a2 0x88c00e4037806e) (w 0xd436b401d8ec2 0x12c0d1405f8e1e 0x1a1412286b50c46 0x1d8433d819513ea)) (q (w 0x1d7c4c087571066 0x179a025c0070b32 0xfea032c21519fa 0x33c1f38163052e) (w 0x8d43ae87490c66 0x1d7c4c087571066 0x214c02d85ab00ca 0x16643b0867b0eaa))) (q (q (w 0x42874069800e 0x22602887db000e 0x24600380010fa1 0x15e42683d900ad) (w 0x144044803d0121 0x1d2c4af403d800e 0x544c482d71ac2 0x1644028800107fe)) (q (w 0x1d7c440898100b6 0x1f4c003803d0b32 0xbd41c0898a807b 0x2262108a6280a3) (w 0x3fc05e804d0215 0x1d8432881e9152a 0x1f6a05ac0070b26 0x2a54060c0b9183e))))) (q (q (q (q (w 0xfcc0038b5101d6 0x2d401b8100819b 0x164c3b086510632 0x28201bc381000e) (w 0x14c3eb8643061a 0x2e408080fb009a 0x1d843288c1f1182 0x3343ed80070b26)) (q (w 0xe1c04a40a1807a 0x1b4c06d40958702 0x5ac32f8663099e 0x1fc1dd8cdf0676) (w 0x190c119824b073e 0x18cc3aa81a10066 0x26043ab887b0ec2 0x33c00385930ebe))) (q (q (w 0x13402980948067 0x2a540808b790066 0x18cc32886ad019e 0x164c3ab887b0ec2) (w 0x12843e780070022 0x743e880a1007a 0x15ba008c0070b26 0x7600380c70546)) (q (w 0x1e640a884551429 0x164430683f3003a 0x2c32019c5c3000e 0x158c3438c8717c2) (w 0x45c4fb86b50726 0xc5c0a18cb3153e 0x214c3b086ad052e 0x25f43af89810eaa)))) (q (q (q (w 0x164c3ab88330b56 0x1fcc1d9807f800e 0x35042c040338066 0x8cc125839f02d6) (w 0x40402680530c86 0x194406781ad152a 0x16ac4be87610c66 0x1c2c987571066)) (q (w 0x6c204ac01100fe 0x1fa40d688050a2a 0x4401980951016 0x1c2c98757007a) (w 0x114404387a28067 0xe9c1a088ad08aa 0x1fc3f4408787e6 0x2e406780c7010e))) (q (q (w 0x1012043c0071ac2 0xe421f81a30486 0x1aec4cc86d3056e 0x1d5434086850d5e) (w 0x1d7c4c087610cf6 0x2f402d80070b26 0x20cc11a897d0096 0x1d7c4c0805b0eae)) (q (w 0xe605e80070b26 0xcc00880870079 0x2dec01b8cfa810f 0x56429184f105ae) (w 0xe42688ce31a0a 0x33c05e81610fda 0x194430d8d6101fe 0x209c3b086330cf6)))))) (q (q (q (q (q (w 0x1d7c4c087571066 0x1fbc02d80070b26 0x88c14b805e806f 0x18cc33d865101fa) (w 0x16c00385930ec2 0x19401d80368073 0x16ac33d875510a6 0x1c2c9876100b6)) (q (w 0x128401980870fe6 0x28a008c011007a 0x2cac0c68233142e 0x137c34086610cd2) (w 0x3ec2b7804d00a6 0x1d8431986510202 0x164c3aa885311b2 0x304019c545000e))) (q (q (w 0x2254060856e806f 0x164c3ae8749006e 0x2d2201bc545000e 0x2c6c1c0838702ae) (w 0x1d544298415057e 0x15bc44a80328077 0xec01b87cf019e 0x164c3ae87490942)) (q (w 0x93a019c545000e 0x1f4201bcb1d044e 0xce008803d0066 0x13627c83e509f5) (w 0x1fa201bc895006d 0x17e05c80cf183e 0x15ba019c0330fb9 0xc8a043c007052e)))) (q (q (q (w 0xac1af809584fe 0x342c3af898108f6 0x16ac68a875510a6 0x15141a885250b26) (w 0xae05e80cf000e 0x28604380cf00fd 0x28e1f983a71755 0x21c05c80cf0fd2)) (q (w 0x763f9801d0f52 0x31c3f480a30f51 0x72043c0b9019e 0x7601e80330142) (w 0xce17e818b09fd 0x2fb201bc545006d 0x88c5e08975070e 0x189439c80f10496))) (q (q (w 0x1b5c26f86850d0e 0x18cc32880fd006e 0x1d743a488530ec2 0x23642a2803300b6) (w 0x12842c9803b0eaa 0x221465d40a1800e 0x2f4311822319ea 0x128401d80a10196)) (q (w 0xcc42987610cf6 0x164c3aa88d90a8a 0x17c6b04033800e 0xf401987f31022) (w 0xce00e80070022 0x2f401584030095 0x19403480390196 0x19ec68585ab12fa))))) (q (q (q (q (w 0x1d5442988330ec2 0x1d5c4138bf700b6 0x56a015c0070b26 0x53c3aa88d9052e) (w 0x1c2c987610c66 0xcc01587f3010e 0x4401e84a1003a 0x81c3ed40118122)) (q (w 0x266200ec0070022 0x2042015c6691682 0xf5c2428033801e 0x137c0408c6c8073) (w 0x15f42ba87051636 0x298401b8a0f17de 0xe42a289cd06d2 0x23643b08633003a))) (q (q (w 0x1d743a4875510a6 0xde00380110b26 0x315c59585611561 0x1b4c340817f087e) (w 0x1ab418b81170d6a 0x19c3aa88530ec2 0x164c3ab8833052e 0x14ac292852d000e)) (q (w 0x202c05388048097 0x8cc0ac86450096 0x92412785230a4a 0x128414b81f50a72) (w 0x1d8431983e70eae 0xb32025c0070b26 0x1a046b8870f03ee 0x34a407e80ed0056)))) (q (q (q (w 0x1ab4025805b029e 0x18cc1f3867b0ca2 0xae00385930ec2 0x2d1c53087011025) (w 0x14ac3de857d0afe 0xa5c0fa85390492 0x236441886330eae 0x164c3aa876105f2)) (q (w 0x128401b802b000e 0x13a2015c011007a 0x1ec4615803781f2 0xbe42a289cd17de) (w 0x1d5446c8039003a 0x19c2c9875f1302 0xac06580070022 0x274438c8320803b))) (q (q (w 0x19c11a802b832e 0x19c03f4039800e 0xe04191404b800e 0x19c0548c7905ea) (w 0xe1c295819280bf 0x19ec01c802b0b5e 0x1d243ab88330ec2 0x14402d80670eba)) (q (w 0x1c2c9875f1302 0x17c59586f88057 0xb6c5e185ad087e 0x209c59c85250e52) (w 0x1d7c4c087571066 0xa5c00380670b26 0x7402587dc8073 0x3c3ed401d8022)))))))) (q (q (q (q (q (q (w 0x1c008801d002a 0x1cfc14981768097 0x1d8435685b91772 0x1c2c9875d0e92) (w 0x1f5c05387d480bf 0x148c292815900d3 0x18cc14b81f5049e 0x1c2c987570ec2)) (q (w 0x17c3c3407f8096 0xa0c0e6405f8bca 0x2bb41e08083089a 0x31742758c6f02e2) (w 0x1a4c268851500d2 0x1f54097848f00fa 0x1e6401c845502aa 0x1c00a800f0fae))) (q (q (w 0x31c05e805f0942 0x7401e807f0172 0x1a02fc04b0022 0x2d6c366407f9ac2) (w 0xe8437b83dd0b02 0x914121802b0b5a 0x1d8433d8cbb191a 0x1d5441887571066)) (q (w 0x32c02d80070b26 0x17c03f8223017a 0x12c008801d0bca 0x15f45a38c788057) (w 0x14e4124852b0f7a 0x1d84319875703ea 0x236417c80671062 0xa5c00385930eaa)))) (q (q (q (w 0x151c5f48c7880bf 0x1ec41ef80bb165e 0x19c41889fb197a 0x191203fc00705f2) (w 0x18cc06380270a4a 0x164c3ab88330ec2 0x32c01b4027800e 0x3bc01c805f1856)) (q (w 0x20cc14b802700fe 0x19c3af89810eae 0x1d5417c8831185e 0xf425080070b26) (w 0x9e015804b0022 0x159c0ca84a5141d 0x13843de897d0ac2 0xe1c1a487010b5a))) (q (q (w 0x9c59080511316 0x12c01582f9185e 0x2604008801d0bca 0x18cc419883111b2) (w 0x1d843ab87550ebe 0x1c01e84a10b26 0x15ac1c08146800f 0xec02640118ad2)) (q (w 0x1f4400087dc803b 0x3fc24e8320804f 0x1fac00087fc8057 0x2b6c5608688806f) (w 0x2fea01cc3850c7a 0x1d8432880fb005e 0x8a444f402f8b36 0x12e00a87e8807b))))) (q (q (q (q (w 0xcda028c43104f1 0x1d7c4c0875510a6 0x10641e3833080bf 0x206003813680ff) (w 0x2552041c3d701a9 0x1e6410c803916d2 0x184425482810436 0x1d8435684a10716)) (q (w 0xe6003875f1102 0xfcc62980dd0089 0xe43e98c1f1182 0x9c00083a70b22) (w 0x1f6c0038593001e 0x67c26d400f81aa 0x21e1fa8045800e 0x1f62048c0e502b9))) (q (q (w 0x307a050c00f010e 0x3c3ec407380e6 0x1d4c03987d2801f 0x1ce05087db001e) (w 0x11b406280351419 0x12b44b789dd0116 0x14dc1c582f90dce 0x964271403580b6)) (q (w 0x28600383530306 0x1f4400284dd0fa5 0x1f6c00780a100e6 0x13f446487dc8147) (w 0x1e62054c007033e 0x18141408035806a 0x1f6c05180a90fba 0x1c00780730fa2)))) (q (q (q (w 0x3c3ed80a10fa6 0x3e00780050fae 0x1454053835709dd 0x1c263800f0b86) (w 0xdec02e803c80e7 0x123c071845501b2 0x24201ec00702a6 0x317401e4091800e)) (q (w 0x29c0398cb4807b 0x131c00785c309a2 0xf2039c00701c6 0x10f44a5403d8d26) (w 0x108410b40a18a56 0x16ac4af8b3312f6 0x1d8435687d3153e 0x1d5442987571066))) (q (q (w 0x1d743a4875f1102 0x28e00780270b2e 0xdea024c0490f31 0x15c425878709b2) (w 0x19446c28b33083a 0x23c09583310ec2 0x165c54587dd01c6 0xffc02480070fa6)) (q (w 0x3c05183d70b2e 0x54c26140498fa6 0x289c4fb841d0916 0x17942e184e50c1a) (w 0x7e42cb87610d5a 0x3c02487d107e6 0x1f5a02bc007004e 0x165c0a8848300e6)))))) (q (q (q (q (w 0x1e1a047c455001e 0x260417c886b007a 0x1e1a01ec5970ebe 0x1cc2918155095e) (w 0x1f7401e87d700d2 0x131c2698455011e 0x1c2cb875d0e92 0x27dc21482a480e7)) (q (w 0x194c5138219153e 0x2843b086ad0b86 0x1e642cb87571066 0x165c3aa83b306d2) (w 0x159c04a408f801e 0x29e46a28be90852 0xbe461781c50b5e 0x1d5441887571066))) (q (q (w 0x8845fc875f1302 0x1d8435686530432 0x35140e240958b2e 0x86404a80690a46) (w 0xecc3298bf90442 0x1d5c41987610d5a 0x1cc04787990b2e 0x3c26384a109a6)) (q (w 0x15e0248057000e 0x8fc130801b0ab1 0x183465d846502b2 0x15c2e1822304d6) (w 0x3c2cb87610cf6 0x1c024845501c6 0x15c02c87870bca 0x1d8433d875f1302)))) (q (q (w 0x6e2cb875d0e92 0x8fc2ac84d91721 0x32ec349837b02b2 0x19ec02b822304d6) (w 0x115407185970ec2 0x6c3ee80070092 0x19ec02b80590f0e 0x1d243af89810ec2)) (w 0xdc5970eba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114521721),(1,25389360799403214108672004),(2,2040039),(3,53),(4,633893308094989133811534192725),(7,15369674876),(8,13577299093588909064250),(9,943348697942382470971085160494),(10,17114497145),(11,436875554885640197),(13,1117018615964737657),(14,513205294845724975493942130182828169986088),(16,572025879065829468),(17,4612231007314452578345),(18,1031444175261311109),(19,8456708182),(20,125354795573333),(21,99142247772427822232043524),(23,8120336391),(24,1477236208819298311),(25,9371905325442637176919),(26,5755942653982533148713),(27,1008875593884500054),(28,113950630584215303630086241),(29,13909417045360969957423),(30,631417429971917370158763139112),(31,37389000046402020982918626354343346217),(32,207266330812457),(33,2515291168190442842222019706732572),(34,136904567357480),(35,14611406642174396997719),(37,116556689252436),(38,886398317388842342966651879464),(39,76473745605127276378914857),(40,1837537373954220110),(42,15034122361),(43,1117018615964442664),(46,80274080735272),(47,1697926886896295944),(48,4685959440113609646142),(49,972895731105669161),(50,115463336817712948278796296),(51,8120885333),(53,62871005592470442862485544),(54,77380661308242536896782493),(55,539804727765020336780639010951),(56,116558702321757),(58,108209708004950944006864902),(59,1603350193599184932),(60,111227079015748392039858284),(62,1148544910317723688),(63,64382900799802073301549201),(64,124259512541371),(65,8322490455),(66,1873554075673985065),(67,1121522215726784552),(68,1585335794821455959),(69,43985162911752),(70,8449622218285310992597),(72,1031443076353794181),(73,1026874047126208553),(75,126038966321514534566322261),(76,563009333559517271),(78,6896603643066257636832965005320244),(79,15385652018895737552981),(82,153935050596360),(85,1148557008301646037),(86,1878069770868719652),(87,1657393389731881001),(88,309516143277198880871081885725),(89,486445391383552079),(91,118208037281844),(97,574473397053855650222317936692),(100,15385147560759206051860),(105,1148554809278431447),(106,14362312825),(107,1148554809748234455),(110,117107988783156),(111,77076658781231627568717876),(113,117108525670452),(114,117107988668468),(115,77380661434277897265872944),(129,9335174022962869411892),(132,85770027835433),(134,136897721278551),(135,9372081021901788119108),(141,572025880273846332),(142,8449455563654527238196),(145,14363033724),(147,6457081081462711713832),(150,175930249388061),(152,8322211925),(154,563006585048473629),(156,572025878931538005),(160,127001713516561),(163,405366852517576753),(164,38387195256960555451809832),(165,102769615554113014088409093),(175,138552692973661),(179,945824578020921707974638534718),(182,37782953514402599168942084),(183,95118829191208),(185,90718635196456),(188,1130498624762978356),(189,9408979025202163450071),(190,1130529414310109317),(193,1139547610023633080),(195,8523368657784918827031),(199,314467903028394925562536460327),(204,42540468503563585258953211233466744988),(206,4686036001307275018281),(207,136901613223976),(210,945894399795930544750801002504),(212,4686036001307274756156),(219,13578406980197492211757),(221,69521425955105634350530710),(222,463914745238724616),(223,122060287959187),(225,2576121065840810960175516510158868),(226,567488191557648428),(227,9335174021314206433437),(228,21476016188),(238,140204444491995),(241,4685936899571457507336),(246,3800421139085556785172),(252,1013428127953821748),(256,9371945885879246176398),(257,193520556761167),(261,8560320698773867495464),(262,1148544363515281623),(265,118761685901447),(269,1697926884883038256),(271,175930249420817),(282,14021002745424701399048),(283,12550823988),(284,1914085373479559176),(286,846777896962129972),(287,1130504672546816052),(294,846777896961998900),(298,846774597487591476),(299,846777896022474804),(300,103916265185332),(301,139100905775156),(303,9445872513898733871156),(304,950360687451996212),(305,103915527053364),(306,139100905914420),(308,1022418281489924148),(309,16644513833),(311,42540468506039466038446194590860714064),(318,86321663098932),(328,1697926886896476189),(340,4058770141607283441705),(344,1148557008570163252),(345,139103053660317),(352,1139511871331786804),(357,9445872513898734010420),(360,1697913691145994287),(373,68010231787098102293971092),(381,959370087072161844),(389,574473397238435683150463270964),(392,8117540287063797243956),(399,1612442605139566599),(404,224306412503116),(412,520014602124716410714799112222355755745341),(417,6653363282440614524867427883622408),(421,77380587534781988810170556),(424,572025880273862764),(429,631425893781122042577962041500),(434,1032479775422495258170081263660),(437,69825901346903),(445,77077138351537698848776244),(447,463924094107770948),(452,70126147029240944149037108),(458,1603336999258169389),(469,8215247437654590325086018628599852),(471,1657394488773713961),(493,180333128179791),(500,77380661330763833635692734),(509,63140905975324750688760903008573145134),(516,66497856775238581174181940),(517,572025879065829463),(518,2941225),(521,136904298946775),(558,1720444885033345071),(561,7221379702755242727682439632977949),(562,1153045214430617745),(574,68726255525917),(582,1711436583985127484),(586,14363033721),(595,231452566913065),(598,56631358726164),(599,24696946705),(611,125905154768936),(618,1130506872912248884),(620,140204511453359),(627,8597155632980245651604),(638,136904835899432),(641,26391030841364),(642,911161954689498659773019947049),(648,572004987136606237),(649,9445881521099935301838),(650,128108608659496),(651,1878068120661958733),(654,128108541542441),(655,136355080093737),(664,1603350193599430733),(666,37480722248663321169739820),(667,53332153065480),(671,9408979025202096079020),(672,127243242994126701935853609),(682,7674633752568625463336),(684,66498779274586697919266868),(704,1878068121400131634),(722,1148557009912266936),(736,436899746759098376),(742,3449189),(779,69824827482160),(784,213858904293420),(785,222652312633348),(790,4685959440113609506864),(801,387322213545590788),(808,3547417),(809,175930249445405),(820,3252519),(825,96718714711660400531062828),(829,3547433),(834,222105241501740),(835,224854020571180),(836,222657145061452),(854,3547457),(866,216195324518252552),(871,1121523864994226360),(872,224855832305670),(890,4026867732),(894,1139547610023633044),(895,38388006886672702141603886),(903,162730942472230),(907,202318528946193),(911,1878056575655247892),(913,1612345298024521769),(921,999917878962077875),(923,4612231013362706186300),(925,140202699579596),(928,16980295892),(932,3481969),(946,563017580701925422),(983,4686036001304657494057),(985,197369115754501),(1035,572025880273846364),(1042,10469679125),(1043,3416421),(1044,4058770140507771895876),(1048,3383639),(1049,3416445),(1054,1720444884832018494),(1060,1531274456545263635),(1063,13909417048110218911785),(1065,3383679),(1067,4686036001307274739760),(1074,572025880273862718),(1077,22012280849),(1082,5111741693517791455449574748192925),(1085,3416405),(1086,1589824000480542749),(1088,3514721),(1100,4686036001307274739750),(1106,3320765255823988736044),(1114,121510330744989),(1127,3136320334185749331972),(1132,3383655),(1134,15385071001765033975876),(1142,1711554783766814797),(1145,21475328041),(1146,3121509),(1147,21475344425),(1148,563017030878871612),(1151,4612176960270029504558),(1160,1711436585126076507),(1162,8523409190731657134287),(1163,1040453574210543748),(1174,139102919516317),(1175,69825901289489),(1178,436895897662758932),(1196,15301845101),(1199,23623114844),(1200,454916894383292445),(1202,3984951637364395507720),(1210,1657394489109307440),(1213,208915598884909),(1216,3514697),(1219,4058770141607484588068),(1227,15301517381),(1228,218254266122244),(1235,9408979025202364735701),(1244,4612140935872332218436),(1247,1711498158918287452),(1249,123709890871453),(1252,1711436586065436741),(1264,454916894853079110),(1272,436895898468384797),(1278,68726255427601),(1279,572025880273731646),(1287,1612349146651090982),(1292,255041339906475640975700172804),(1293,222656809050118),(1299,16912711741),(1303,1153058408234655928),(1304,31131979875570177766735876),(1308,1139540462862303411),(1314,1657393389127729200),(1315,544961945942654984),(1319,1148554809278374072),(1322,8191322747111268819079),(1325,1148557009912176828),(1333,193522435891277),(1335,1585335794821406800),(1336,1711437685778587708),(1340,208915598639163),(1345,153937332477957),(1353,202318662983721),(1358,14021128846212858257453),(1359,175930384293947),(1364,1333121018260430853),(1366,216195324518236168),(1372,623989487689483388551901184148),(1373,1873554075674099734),(1375,25568968745),(1385,8412688192243149996164),(1388,8043753310768959438996),(1403,8389361709),(1412,14056914439506230026281),(1423,9408960992658691424352),(1433,8120967262),(1443,196819494387791),(1445,495449291499372592),(1453,224855966539780),(1457,17114325164),(1459,22012264465),(1464,13578406989543475290157),(1466,990910679573217413),(1472,2924897),(1486,1121518367436087431),(1488,1040453574143393927),(1491,999917328870793351),(1492,1130525566757953671),(1500,24696963089),(1501,138554371571901),(1502,633902378359608692429211500750),(1504,202317522141225),(1515,3763397025106856566790),(1521,1153058409375604949),(1532,68727597416477),(1533,8120336392),(1536,1148554809278390456),(1538,1148554809748234424),(1542,153937466695687),(1548,1148555359906676911),(1550,1148554809278374045),(1551,1139534415213011092),(1559,188023401275411),(1561,563005485268828220),(1563,1121518367771648213),(1566,1121522209820368993),(1567,1540287703248683030),(1580,38386900045993434027507756),(1582,123709689569425),(1583,14228693133),(1593,1139547610023649464),(1598,1697926886695206991),(1607,1720444885033345086),(1629,162730942472228),(1636,68726255525973),(1638,1616862093603823717),(1640,4021845121114304888878),(1641,37782363340203724858834988),(1643,572025879065829446),(1656,1333121018059104264),(1658,210015244632123),(1664,1711436585126060123),(1667,13429788191944442781740),(1669,1720444885033345118),(1670,202317522141229),(1674,1697925787183595597),(1676,222109872152620),(1678,1711436584656011323),(1698,208915598770235),(1712,8120508436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15c00d812d0f31 0x3c2cb87610d5a 0x6fc005401b8fb2 0x126209808d173a) (w 0xfd41d380630fa5 0xfd404380910092 0xba45dd40498036 0x11400d405789da)) (q (w 0xe24134805680b3 0x15e003800f0b86 0x2c2024c0490fa1 0xe2c3cc820b0996) (w 0xbe402b80e30796 0xc2c1fc87d70fa6 0x131c0cf84fd00b2 0x6c0028049001e))) (q (q (w 0x11541884057800e 0x2d6c0284059800e 0x14dc2e080170116 0x16c17c84ad0716) (w 0x12400780518446 0x6c00287d700ae 0x54401f87dc80c7 0x4b43cc8455183a)) (q (w 0x1f4c1fc85410d4e 0x15c3eb822300c6 0x1400783b309a6 0x152007c0490036) (w 0x27200dc00f0942 0x1c43d8833137e 0x13bc04f84ec807f 0x6e00d87d88093)))) (q (q (q (w 0x1c00780c304ad 0x5ec20e80e680af 0x2e413440638c0a 0x12ac38480490192) (w 0x13f402b40498716 0x15e00384c7033e 0x126c1098ba90a25 0x1ce09887d080d3)) (q (w 0x712043c49b06b5 0x1ab441982d314f2 0x2d2c38987090a92 0x10b457b822314de) (w 0x257c16b887c8117 0x175c3cc807109e6 0x168c02b87cf04b6 0x13f40cf800f098e))) (q (q (w 0x122038c0070036 0xa1c03887db02be 0x131c0cf84fd00ae 0x1c00787cf0036) (w 0x1d1c1da84a68093 0x1f3c61e83af1696 0x12b4111838b001e 0x6c00287d70092)) (q (w 0x1f6c031807280e3 0x6c1c5800f0f9e 0x1c43ee80490446 0xe2c02480710116) (w 0x1400787cf0fae 0x1c11e401b8036 0x18e003824c8093 0x95a038c00704a9))))) (q (q (q (q (w 0x1c071408b800e 0x23e00380dc811b 0x392048c00704b1 0x1c0b44095800e) (w 0x27e0038236813b 0x97a050c00704b5 0x1c13140a3800e 0x2a60038264814f)) (q (w 0x2da058c00704d1 0x1c00140b5800e 0x24e00380928007 0xb0205bc0070561) (w 0x1c16540bb800e 0x30600381f8817b 0xbea061c0070205 0x1c11f40c5800e))) (q (q (w 0x3260038260818f 0x1022065c00704f9 0x1c1bd40cd800e 0x366003816c819f) (w 0x67a06dc0070415 0x1c26340dd800e 0x38e00384d481c3 0x5ba072c00702e5)) (q (w 0x1c23140e7800e 0x3c6003855881d3 0x5e206fc00701bd 0x1c08e40f3800e) (w 0x1e003802281ef 0x10942468287007d 0xfdc02240239066 0x145c4e48084807f)))) (q (q (q (w 0x21606e8c72808b 0x18a07cc07b0401 0x514100809b023e 0x2e8403d80f50b1a) (w 0x122c49680f718ba 0x15842b1834280f7 0x27fc0b385431a02 0x214c3b0867b10ca)) (q (w 0x1d7c4c082350eaa 0x16543ab88330b56 0x12e02587e48137 0x21d2081c0370ff1) (w 0x4a40584105801e 0xf6c34440b18aaa 0x134265809709e2 0xd444bd85231a32))) (q (q (w 0x323c22e8d0b1a2a 0x1d5c41980e10b56 0x33d43af898111b2 0x16643aa88530a8a) (w 0x1ba04bc00f0f9e 0x33400580f501f2 0x24b4050845b18ba 0x54c24580b500ba)) (q (w 0x44686853480bb 0xeec21c84270636 0x14c321839f1092 0x209407d802f17f6) (w 0x1f6c01d805d0f32 0x33d45dc8787012e 0x1d8432884d30a8a 0x1d54429875710f6)))))) (q (q (q (q (q (w 0x1f3c2cc875d0e92 0xf5c013800f002a 0x6c3e9803f0fb2 0xdf4040806a8023) (w 0xbcc183831d004a 0x49c03c85430a12 0xbbc3c3801f02a6 0xd3416b8c5f095e)) (q (w 0x145427680db0a46 0x38400887d709a2 0x1d743a4875f1302 0xfc3ec800f0b32) (w 0x8a008c01b0fa6 0x76445285350b62 0x291c4ba838702b2 0x88c67a8a931782))) (q (q (w 0x164428f854509a6 0x1d743a4875709ea 0x1d5446c8853034a 0x165c3b0867b00b6) (w 0x7e008800f0f9e 0x1ce45e08d0712e9 0xa2c32686870e92 0x2ab4080818903aa)) (q (w 0x1e6441285030dea 0x151402d87db038e 0x36436240238446 0x96111805b12ea) (w 0x3f4387897b1431 0x1d14328867b1066 0x2c00680250e9a 0xaec0dd80eb01ea)))) (q (q (q (w 0x16c67a8c8f08ba 0x16ac111854509ea 0x52c53c80d8801b 0x6241be84c1083a) (w 0x1c3c0d38bc112ea 0x19ec43d88330e92 0x343c087790efa 0x88c2a2848b00b6)) (q (w 0x209451386f4801b 0x170c0068151004b 0x1f641fb81bf0046 0x1f3c00884d3003e) (w 0x6c3e9848b001e 0x5f40798468801b 0x1b40cc401f801e 0x2d8c005801f177a))) (q (q (w 0x34c0df83e900d2 0x1f641fb84130c12 0x343ee8027016e 0x1f4c00784f50916) (w 0x1ea006c3d70036 0x54c13581090142 0x4400a81410f0e 0x343eb80050fb2)) (q (w 0x6c3e9800f0f9e 0x3dc14383fa803f 0x17c08482bd04d6 0x1d5c419887b11da) (w 0x1d8433d85ab00ca 0x29542cb875510a6 0x7c3ed809b0576 0xf5c013805b09a2))))) (q (q (q (q (w 0x5043c381530916 0x1f5c00287d90022 0x1f4c00787cf001a 0x2c43c3400d8036) (w 0x1e6449780a7020a 0x12cc3ee84bb0a22 0x30142d18287097a 0x13f406e80570b4e)) (q (w 0x1f443a087d301c2 0x1f6400287d70f9e 0x6c007800d092a 0x62428b8c588023) (w 0x78c3bc829b051a 0x7e2d5883d0f5e 0x4c2e480450dfd 0x7c15f82bd11fe))) (q (q (w 0x16ac1b5861708ee 0x19ca009c05b0446 0x1b2435681c9043e 0x1e1c1c7886b037a) (w 0xaa200fc05b0446 0x15d43b285fb0a86 0xb7c0f640238b52 0x30bc0778a1b0c46)) (q (w 0x171a017c39b187e 0x20cc65d814b01b2 0x1bc4374867b10f6 0x88c3428023005e) (w 0xbe146829b05f2 0x1524387840d141d 0x172a01dc2230312 0xd64011802f157e)))) (q (q (q (w 0x544262841d1386 0x9401d848f05f2 0x18240ee801f18ba 0x1d0417c80130fba) (w 0x1f6400287d700e6 0x6c3e98011092a 0x3c3e7800d0fa2 0x29ac1d58684801b)) (q (w 0x254005400f953e 0x3c3ed4011811e 0x220411082190072 0x1d843af821b0d5a) (w 0x17942c9838b1666 0x3e3e987cf0fb2 0x1f6400783b300a9 0x4e072808a801f))) (q (q (w 0x254009401b8016 0x32c00d400b8016 0x2e062800a8027 0x6e171852711b9) (w 0x7e2988b8114d5 0x43a011c00d0fa9 0x57c3e787d7132e 0x37400285e5145e)) (q (w 0xe2c0a44025801a 0x183c01287d0805f 0x18b2012c00f0bca 0xaf42128437028e) (w 0x18409c82dd05ee 0x149466b8a2f0fbe 0x1fac3fb87db0c1e 0x142f280250fea))))))) (q (q (q (q (q (q (w 0x96006800f01ba 0x2e7461b85d90015 0x1f5a005c0dd145e 0x2c2358005005e) (w 0x94011800f0fa2 0x56438f87788017 0x38c024883d0172 0xbe2f08a390b52)) (q (w 0xe62a284cd0085 0xe40308523005d 0x34640e185c3083a 0x14a419486890da2) (w 0x20a423784750a4e 0x15141c582dd0292 0x44401184cd0f9e 0x28405d8013005a))) (q (q (w 0x2c007802501ba 0x3e00780050fae 0x1f3c16e89f10f31 0x3c00580230716) (w 0x2e00680930fa6 0x1ccc07a80cb00e1 0x107461b400f87de 0x2e00587d2804b)) (q (w 0x22a016c0d50fb1 0xf5c016402f81ce 0xce201dc00b0073 0x214c4408a711222) (w 0x1d543af8c7d1066 0x16ac239859b0eae 0x2c01187d90a4a 0x1f4c005810d0076)))) (q (q (q (w 0xb7405f802a8017 0xae541805b1ac2 0x245400882eb16e9 0xe9c2458ba1122e) (w 0x1ecc03a403b87e6 0xd2a01fc6691332 0x33d400e40438122 0x209c2a284cd16e2)) (q (w 0x1d743a488d90eae 0x12842ca875510a6 0x61c07d401d8016 0xe9c1f980b90022) (w 0x1e1a008c00b183e 0x3a43cc8b6700ba 0x1f5c00887cf132e 0x209c4c087db003a))) (q (q (w 0x1d5c3af865110f6 0x179401185950ec2 0x1602008c00d0016 0x33441d285b1014a) (w 0x1d5c266884f1462 0x1f3a00ec7610ca2 0x1f5c5eb803b0062 0x23dc15f82bd003a)) (q (w 0x16c549870f19e2 0x19ec4c087491552 0x1d843af875d0d5a 0x4411187d50b2a) (w 0x463ec800d0016 0xa6c06083650f9d 0x1d5c3cc854d051a 0xa441a8811b18fa))))) (q (q (q (q (w 0x2c3ea89590b2a 0x1f64008800d0b56 0x1f6c02780848023 0x3400583f7000a) (w 0x842458024803b 0x2c06080050f46 0x13340db804c804b 0x23642e687490a8a)) (q (w 0x1d9c3b6876f0fae 0x23e453882bf057a 0x8c2928025053a 0x4400e85ab000a) (w 0xaf41108cd2804b 0x843168b47057e 0x265c2668ccd00c2 0x8c29287d70f9e))) (q (q (w 0x4400e8005004a 0x5640074021801a 0x261c3cc82f3050e 0x4d466b88570916) (w 0x8c29287d70a8a 0xfdc00280210446 0x1f44008801d0016 0x188432f809c801f)) (q (w 0x20c00740118032 0x1e1c232807e8033 0x1d2404681510e2e 0x1d7420e8287144e) (w 0x12542ca88170236 0xf5c00587d512b2 0x642e1860d001e 0x6600685e50b22)))) (q (q (q (w 0x7600c80dd0fb1 0x74010c1830fb1 0x1f62012c0190016 0x23d453840318032) (w 0x18c0ac828700ee 0xf542c680c905ae 0xfe422a808d00b2 0x63c0d4403b8016)) (q (w 0x1f5c44c885719ae 0xc4002803b144e 0x3c01287db003a 0x182c021401d8046) (w 0x2c13583f90dfa 0x2c00c8021001a 0x272437f400b803a 0x67442b8b090e46))) (q (q (w 0x15142668ccd0c5a 0x14942d580050fae 0x88c00587db0046 0x643ec801d001e) (w 0x3c1eb81228017 0x1f5420587d68033 0xc400c8005001e 0x233a005c00d0016)) (q (w 0x34417e87090036 0x24d44f0837f0956 0xe2c16e842f12c2 0x660058026801f) (w 0x1f6200dc7d90072 0xfc023401d8032 0x194418f82f9185e 0x1d5446c88310ec2)))))) (q (q (q (q (q (w 0x862ca875f1102 0x843e9803d0fb9 0x34740e240218016 0x194c5fc82d1072a) (w 0x20cc0108799144e 0x1d843ab86ad104e 0x1334033804b0b2a 0x74011801b0b86)) (q (w 0x1f7200dc7d90016 0x1f4067401d8016 0xe2c0a38a448043 0x96044820314d6) (w 0x943e984550041 0x256438b8d450f0e 0x1d5c4198799011a 0x1d743a4875f1102))) (q (q (w 0x1f5400a80190b2e 0x4016801b0fae 0x1cda00cc00d003a 0x25640568d450022) (w 0xa745fc8a9d03e6 0x1f5401680190ca6 0x1d5c35688271066 0x7400085970ec2)) (q (w 0x14fa008c7d9001a 0x6600680dd005e 0x16d416284d904dd 0xf2400c401b8c0a) (w 0x6600d80a9017a 0x2b4c55c80df15b1 0x136445a401b89ce 0x27c0e683d30043)))) (q (q (q (w 0x22c03180e70b1a 0x3c2012c0dd01c6 0x6a010c0c70042 0xfd410686cf074e) (w 0x6200dc00d000a 0x1f6c2da85a50c0a 0x4406e801d0716 0x2c7c1fc87d28033)) (q (w 0x4406e801d0032 0xe6455d40198f9e 0x10740ac83d3015a 0xa1c0538c330042) (w 0xb5c1708b5b004a 0x26405989b90652 0x23400d87d105f2 0x11f42668799003e))) (q (q (w 0x12843ea87d712b2 0x4406e801d000a 0x6600680190b86 0x7400c8a4f0fa5) (w 0x663e7801101ba 0x1cec024858d174d 0x296c00982b301ce 0x28405d80a30a7e)) (q (w 0x4430285b501ba 0x6e0438013801a 0x1f6c00780130f31 0x1cc00e87d50fae) (w 0x3400c8011000a 0x3c66487d4801f 0x1ff2007c00d0032 0x1cc3ed80850036))))) (q (q (q (q (w 0x3c00c83b30022 0x55400440138016 0x300430487870fa2 0x1f5c3e9802913fa) (w 0x3c00987d50fba 0x4406e80050032 0x2f8a004c00b001a 0x3400286090a3a)) (q (w 0x1c013400f8012 0x2400087d301aa 0x1c01940118016 0x34004800b0126) (w 0x3404980368027 0x1fd200cc00b0012 0x1d2400380410a0a 0x88c169826d0eba))) (q (q (w 0x166c3b086ad11e6 0x3400580090032 0x1ff4009880e800f 0x443ec40138016) (w 0x269c3fd40118026 0x2400680930fd6 0x1f4c01a87d68027 0x7400987db0186)) (q (w 0x2400880050a3a 0x24c0814011801a 0x4e004800d0016 0x3b400b81150005) (w 0x303407f810112be 0x1aa4326870d11e6 0x2402d82230472 0x3400987f91002)))) (q (q (q (w 0x1f5a001c011000e 0x34004809300a2 0x4400180050fa6 0x406a40038f9e) (w 0x203405587f08003 0x601c801d0002 0x1e1c0638c19019d 0x23422a848f0a86)) (q (w 0x1f543cc80af0e2e 0x5643568749025a 0x164c52387610eba 0x34004805b0446) (w 0x9ac000801d0fb2 0x2c004804b0006 0x2c00787dc8003 0x600180010f9e))) (q (q (w 0x260401540038766 0x166c3b0875f0ca2 0x24402880f00ce 0x1e006800b0002) (w 0xc00380150fb1 0x3404987d28007 0x1472003c3d70012 0x7400380d7000a)) (q (w 0x1e00680090006 0x16c4b2400b8fa2 0x13344cb895905f2 0x2c00380730046) (w 0x1f5c000800d0012 0x3000a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4145,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),(R (R Z2275 u76 76) u100 100),(R Z3262 u123 123)⟩,⟨(R u79 Z334 79),(R u85 Z1490 85),Z2409,Z3521⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1783,Z2626,Z3752⟩,⟨(R Z930 u81 81),(R u56 (R u36 Z2017 36) 56),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3886⟩⟩,⟨⟨(R u65 Z66 65),(R u56 (R u32 Z1197 32) 56),Z2332,Z3323⟩,⟨Z406,Z1518,Z2435,Z3613⟩,⟨Z707,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2699 u100 100) u120 120),Z3778⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2076 57),(R (R Z3099 u122 122) u123 123),Z3953⟩⟩,⟨⟨(R u65 Z128 65),Z1293,Z2353,Z3425⟩,⟨Z466,(R (R Z1579 u15 15) u27 27),Z2483,Z3653⟩,⟨(R u79 Z764 79),Z1931,(R (R Z2803 u117 117) u120 120),Z3825⟩,⟨(R u21 Z1044 21),Z2145,(R Z3155 u117 117),Z4039⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1338 u122 122),Z2374,Z3491⟩,⟨Z503,(R u36 Z1728 36),(R (R Z2567 u52 52) u58 58),Z3712⟩,⟨Z898,(R u37 Z1969 37),(R u56 Z2862 56),Z3864⟩,⟨(R u85 Z1105 85),(R (R Z2195 u44 44) u59 59),(R Z3209 u122 122),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R u37 Z2287 37),Z3296⟩,⟨(R Z349 u69 69),(R u32 Z1501 32),Z2414,Z3543⟩,⟨(R u79 Z645 79),Z1809,(R Z2641 u123 123),Z3759⟩,⟨Z943,(R u56 Z2025 56),(R u121 Z2942 121),Z3907⟩⟩,⟨⟨(R u65 Z70 65),Z1214,Z2339,Z3328⟩,⟨(R u1 Z420 1),Z1533,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3617⟩,⟨Z714,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2766 56),Z3784⟩,⟨Z1017,(R u121 Z2096 121),Z3105,Z3960⟩⟩,⟨⟨Z141,(R (R Z1311 u28 28) u58 58),Z2359,Z3433⟩,⟨(R u12 Z472 12),(R u32 Z1608 32),Z2487,Z3660⟩,⟨(R u79 Z774 79),(R u101 Z1935 101),(R u56 Z2813 56),Z3829⟩,⟨(R u85 Z1062 85),Z2156,(R (R Z3180 u58 58) u64 64),Z4047⟩⟩,⟨⟨Z284,(R (R (R Z1441 u76 76) u91 91) u96 96),Z2380,Z3501⟩,⟨(R Z509 u76 76),Z1755,Z2586,Z3718⟩,⟨(R Z904 u17 17),(R u37 Z1974 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3874⟩,⟨(R u85 Z1111 85),(R Z2217 u123 123),Z3226,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4167,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,(R u101 Z2304 101),(R (R Z3315 u96 96) u120 120)⟩,⟨Z387,Z1510,Z2420,Z3566⟩,⟨Z671,(R (R Z1813 u97 97) u100 100),(R Z2646 u123 123),Z3763⟩,⟨(R (R Z962 u17 17) u27 27),(R u56 Z2031 56),Z3052,Z3915⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2343,Z3337⟩,⟨(R u65 Z443 65),Z1545,Z2472,Z3632⟩,⟨Z720,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2770,Z3791⟩,⟨Z1029,(R u121 Z2109 121),(R u57 Z3117 57),Z4024⟩⟩,⟨⟨(R u12 Z155 12),Z1315,Z2366,Z3439⟩,⟨Z477,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u121 Z2516 121),Z3666⟩,⟨(R u79 Z807 79),(R u101 Z1939 101),Z2824,Z3835⟩,⟨(R u21 Z1078 21),(R Z2167 u122 122),Z3186,(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨Z289,(R u21 Z1458 21),Z2387,Z3508⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1761 u97 97) u100 100),(R Z2592 u122 122),Z3724⟩,⟨Z922,(R u101 Z1987 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3878⟩,⟨(R u21 Z1130 21),(R Z2222 u123 123),(R (R Z3234 u59 59) u64 64),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 (R u32 Z1191 32) 56),(R u101 Z2322 101),Z3319⟩,⟨Z402,(R u32 Z1514 32),(R u79 Z2426 79),Z3608⟩,⟨(R Z694 u16 16),(R u36 Z1825 36),Z2688,Z3773⟩,⟨(R (R Z983 u81 81) u91 91),Z2064,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2347,Z3375⟩,⟨Z459,(R Z1550 u96 96),Z2477,Z3644⟩,⟨(R u79 Z751 79),(R u37 Z1908 37),Z2797,Z3817⟩,⟨Z1038,(R (R Z2140 u44 44) u58 58),(R u121 Z3138 121),Z4031⟩⟩,⟨⟨(R u36 Z160 36),Z1326,Z2370,Z3452⟩,⟨Z491,(R u36 Z1723 36),Z2560,Z3680⟩,⟨Z883,Z1958,Z2851,Z3860⟩,⟨(R u21 Z1083 21),Z2188,Z3200,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),Z2399,Z3514⟩,⟨(R u12 Z567 12),(R u36 Z1773 36),(R (R Z2615 u52 52) u59 59),Z3745⟩,⟨Z926,(R u101 Z1998 101),(R u57 Z2925 57),Z3882⟩,⟨(R u21 Z1142 21),Z2261,Z3245,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4146,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1159 85),(R u37 Z2278 37),(R Z3263 u123 123)⟩,⟨(R u79 Z335 79),(R u85 Z1493 85),Z2411,Z3522⟩,⟨Z625,Z1785,Z2630,Z3754⟩,⟨(R Z932 u81 81),(R u56 Z2019 56),(R u121 Z2939 121),Z3900⟩⟩,⟨⟨(R u65 Z67 65),(R u56 (R u32 Z1200 32) 56),Z2333,Z3325⟩,⟨(R u1 Z408 1),Z1519,Z2437,Z3614⟩,⟨Z708,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2753,Z3780⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2080 57),(R (R Z3100 u122 122) u123 123),Z3954⟩⟩,⟨⟨(R u65 Z129 65),Z1296,Z2354,Z3427⟩,⟨Z469,(R u79 Z1595 79),Z2484,Z3654⟩,⟨(R u79 Z771 79),(R u101 Z1932 101),Z2806,Z3826⟩,⟨(R u21 Z1046 21),Z2147,Z3158,Z4040⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1339 u122 122),Z2375,Z3495⟩,⟨Z504,Z1729,Z2579,Z3713⟩,⟨Z899,(R u37 Z1970 37),(R u56 Z2863 56),Z3866⟩,⟨(R u85 Z1106 85),Z2198,(R Z3210 u122 122),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4153,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1170 85),(R u37 Z2290 37),Z3302⟩,⟨Z353,(R u32 Z1503 32),(R u79 Z2415 79),Z3560⟩,⟨(R u79 Z647 79),Z1810,(R Z2642 u123 123),Z3760⟩,⟨Z946,(R u56 (R u36 Z2028 36) 56),(R u121 Z2943 121),Z3908⟩⟩,⟨⟨(R u65 Z71 65),Z1220,Z2340,Z3331⟩,⟨(R u65 Z434 65),Z1536,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨Z715,(R u101 Z1889 101),(R u56 Z2767 56),Z3786⟩,⟨Z1023,(R u121 Z2100 121),(R u57 Z3106 57),Z4017⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1312 u28 28) u58 58),Z2361,Z3434⟩,⟨(R u12 Z473 12),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2488,Z3661⟩,⟨(R u79 Z775 79),(R u101 Z1936 101),(R u56 Z2814 56),Z3830⟩,⟨(R u85 Z1066 85),Z2158,(R (R Z3181 u58 58) u64 64),Z4048⟩⟩,⟨⟨Z285,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2382,Z3503⟩,⟨Z512,Z1757,(R Z2588 u122 122),Z3719⟩,⟨(R Z906 u17 17),Z1983,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3875⟩,⟨(R u85 Z1112 85),(R Z2219 u123 123),Z3231,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1187 32),(R u101 Z2310 101),(R (R Z3316 u96 96) u120 120)⟩,⟨Z389,(R u32 Z1511 32),(R u79 Z2421 79),Z3568⟩,⟨Z688,(R (R Z1814 u97 97) u100 100),Z2675,Z3764⟩,⟨Z969,Z2046,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3916⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2344,Z3339⟩,⟨(R u65 Z446 65),Z1546,Z2473,Z3635⟩,⟨Z721,Z1905,Z2771,Z3792⟩,⟨Z1035,Z2117,(R u57 Z3118 57),Z4025⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1316,Z2367,Z3441⟩,⟨Z478,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2541,Z3668⟩,⟨(R u79 Z812 79),(R u101 Z1940 101),(R Z2832 u53 53),Z3854⟩,⟨(R u21 Z1080 21),(R Z2168 u122 122),Z3188,(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨Z290,(R u21 Z1461 21),Z2388,Z3509⟩,⟨(R u79 Z551 79),Z1765,(R Z2593 u122 122),Z3733⟩,⟨Z923,(R u101 Z1995 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3879⟩,⟨(R u21 Z1131 21),Z2250,(R (R Z3236 u59 59) u64 64),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1193 32),Z2325,Z3320⟩,⟨Z403,(R u32 Z1515 32),(R u79 Z2427 79),Z3609⟩,⟨(R Z697 u16 16),(R u36 Z1831 36),(R (R Z2694 u100 100) u120 120),Z3774⟩,⟨Z989,(R u57 Z2067 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3950⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),Z2348,Z3378⟩,⟨(R u12 Z460 12),Z1553,Z2478,Z3645⟩,⟨(R u79 Z756 79),(R u37 Z1910 37),Z2798,Z3820⟩,⟨Z1039,(R (R Z2141 u44 44) u58 58),(R u121 Z3143 121),Z4032⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1328,Z2371,Z3456⟩,⟨Z492,(R u36 Z1724 36),(R (R Z2562 u52 52) u58 58),Z3707⟩,⟨Z894,(R u37 Z1959 37),Z2852,Z3861⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1482 85),(R Z2404 u15 15),Z3515⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u36 Z1774 36),(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨Z927,(R u101 Z2000 101),(R u57 Z2926 57),Z3883⟩,⟨(R u21 Z1144 21),(R (R Z2271 u76 76) u100 100),(R Z3258 u123 123),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u37 Z2281 37),Z3291⟩,⟨(R u79 Z343 79),Z1496,(R u79 Z2412 79),Z3524⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1791 u33 33),Z2636,Z3756⟩,⟨Z936,(R u36 Z2022 36),(R u121 Z2940 121),Z3901⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1201 56),Z2335,Z3326⟩,⟨(R u1 Z414 1),Z1520,(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨Z709,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2764 56),Z3782⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2083 57),(R (R Z3101 u122 122) u123 123),Z3958⟩⟩,⟨⟨(R u65 Z130 65),Z1305,Z2356,Z3428⟩,⟨(R u12 Z470 12),(R u79 Z1599 79),Z2485,Z3656⟩,⟨(R u79 Z772 79),(R u101 Z1933 101),(R u56 Z2811 56),Z3827⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2152,Z3178,Z4041⟩⟩,⟨⟨Z247,(R Z1340 u122 122),Z2377,Z3496⟩,⟨Z505,Z1732,Z2580,Z3715⟩,⟨Z901,(R u37 Z1971 37),(R u56 Z2869 56),Z3868⟩,⟨(R u85 Z1108 85),Z2201,Z3211,Z4121⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,(R u85 Z1171 85),(R u37 Z2291 37),(R (R Z3312 u96 96) u120 120)⟩,⟨Z372,(R u32 Z1504 32),(R u79 Z2417 79),Z3563⟩,⟨(R u79 Z648 79),Z1811,(R Z2644 u123 123),Z3761⟩,⟨(R (R Z957 u17 17) u27 27),(R u36 Z2029 36),(R u121 Z2944 121),Z3909⟩⟩,⟨⟨Z88,(R (R Z1230 u96 96) u120 120),Z2341,Z3333⟩,⟨(R u65 Z437 65),Z1543,Z2467,Z3619⟩,⟨Z718,(R u101 Z1891 101),(R u56 Z2768 56),Z3787⟩,⟨Z1024,(R u121 Z2102 121),(R u57 Z3111 57),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1313 u58 58),Z2362,Z3436⟩,⟨(R u12 Z474 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2490 57),Z3663⟩,⟨(R u79 Z776 79),(R u101 Z1937 101),(R u56 Z2815 56),Z3832⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2164 u122 122),(R Z3183 u58 58),Z4049⟩⟩,⟨⟨Z287,(R u21 Z1449 21),Z2383,Z3505⟩,⟨(R u12 Z516 12),Z1758,(R Z2589 u122 122),Z3721⟩,⟨(R Z908 u17 17),(R u101 Z1985 101),(R u56 (R Z2882 u52 52) 56),Z3876⟩,⟨Z1128,(R Z2220 u123 123),(R (R Z3232 u59 59) u64 64),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1189 56),(R u101 Z2316 101),Z3317⟩,⟨Z400,(R u32 Z1512 32),(R u79 Z2424 79),Z3569⟩,⟨Z690,(R u36 Z1819 36),Z2677,Z3765⟩,⟨Z972,Z2052,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3943⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1256 u17 17) u27 27),Z2345,Z3341⟩,⟨(R u65 Z449 65),(R Z1547 u96 96),Z2474,Z3639⟩,⟨Z722,(R u37 Z1906 37),(R Z2778 u53 53),Z3814⟩,⟨Z1036,Z2135,(R u121 Z3132 121),Z4026⟩⟩,⟨⟨(R u36 Z157 36),Z1317,Z2368,Z3445⟩,⟨Z479,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2547,Z3670⟩,⟨Z818,(R u101 Z1941 101),Z2849,Z3858⟩,⟨(R u21 Z1081 21),(R Z2169 u122 122),Z3198,(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨Z291,(R u85 Z1475 85),Z2390,Z3510⟩,⟨(R u79 Z556 79),(R u36 Z1770 36),Z2594,Z3735⟩,⟨Z924,(R u101 Z1996 101),(R u57 Z2923 57),Z3880⟩,⟨(R u21 Z1133 21),Z2252,Z3239,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z1195 56),Z2329,Z3321⟩,⟨Z404,(R u32 Z1516 32),(R u79 Z2428 79),Z3610⟩,⟨Z698,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2696 u100 100) u120 120),Z3775⟩,⟨Z990,(R u57 Z2070 57),Z3096,Z3951⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1282 u81 81) u91 91),Z2349,Z3417⟩,⟨(R u12 Z462 12),(R u32 Z1557 32),Z2480,Z3649⟩,⟨(R u79 Z761 79),(R u37 Z1911 37),Z2799,Z3822⟩,⟨Z1040,(R Z2142 u58 58),(R u121 Z3144 121),Z4033⟩⟩,⟨⟨Z173,(R Z1336 u122 122),Z2372,Z3458⟩,⟨Z495,(R u36 Z1726 36),(R (R Z2563 u52 52) u58 58),Z3708⟩,⟨Z896,(R u37 Z1960 37),(R (R Z2855 u117 117) u120 120),Z3862⟩,⟨(R u85 Z1103 85),(R (R Z2193 u44 44) u59 59),(R Z3206 u122 122),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨Z332,(R u85 Z1484 85),(R Z2406 u15 15),Z3517⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1775 36),(R (R Z2618 u52 52) u59 59),Z3747⟩,⟨Z928,Z2011,(R u57 Z2927 57),Z3884⟩,⟨Z1154,(R (R Z2273 u76 76) u100 100),(R Z3259 u123 123),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),(R u37 Z2284 37),Z3293⟩,⟨(R u79 Z344 79),Z1500,Z2413,Z3525⟩,⟨(R (R Z644 u5 5) u15 15),Z1808,Z2639,Z3758⟩,⟨Z942,(R u56 (R u36 Z2023 36) 56),(R u121 Z2941 121),(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u56 (R u32 Z1202 32) 56),Z2336,Z3327⟩,⟨(R u1 Z417 1),Z1532,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3616⟩,⟨Z713,(R u37 Z1873 37),(R u56 Z2765 56),Z3783⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2093 121),(R (R Z3102 u122 122) u123 123),Z3959⟩⟩,⟨⟨Z139,(R (R Z1310 u28 28) u58 58),Z2358,Z3432⟩,⟨(R u12 Z471 12),(R (R Z1601 u91 91) u96 96),Z2486,Z3658⟩,⟨(R u79 Z773 79),(R u101 Z1934 101),(R u56 Z2812 56),Z3828⟩,⟨(R u85 Z1060 85),Z2154,(R (R Z3179 u58 58) u64 64),Z4042⟩⟩,⟨⟨(R Z270 u5 5),Z1435,Z2379,Z3500⟩,⟨(R Z506 u76 76),(R Z1737 u33 33),Z2583,Z3716⟩,⟨Z903,(R u37 Z1972 37),(R u56 Z2875 56),Z3873⟩,⟨(R u85 Z1109 85),Z2205,Z3225,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1180,Z2299,(R (R Z3314 u96 96) u120 120)⟩,⟨Z384,Z1507,(R u79 Z2418 79),Z3564⟩,⟨Z651,(R (R Z1812 u97 97) u100 100),(R Z2645 u123 123),Z3762⟩,⟨(R (R Z960 u17 17) u27 27),(R u56 (R u36 Z2030 36) 56),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3910⟩⟩,⟨⟨(R u1 Z90 1),Z1235,Z2342,Z3335⟩,⟨(R u65 Z440 65),Z1544,Z2469,Z3620⟩,⟨Z719,(R u101 Z1895 101),(R u56 Z2769 56),Z3789⟩,⟨Z1026,(R u121 Z2106 121),(R u57 Z3112 57),Z4023⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1314 u28 28) u58 58),Z2365,Z3437⟩,⟨(R u12 Z475 12),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3665⟩,⟨(R u79 Z805 79),(R u101 Z1938 101),(R u56 Z2816 56),Z3833⟩,⟨(R u21 Z1077 21),(R Z2166 u122 122),(R (R Z3184 u58 58) u64 64),(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨Z288,(R u21 Z1456 21),Z2385,Z3506⟩,⟨(R u12 Z521 12),(R (R Z1760 u97 97) u100 100),(R Z2591 u122 122),Z3722⟩,⟨Z920,(R u101 Z1986 101),(R (R u56 Z2883 56) u64 64),Z3877⟩,⟨Z1129,(R Z2221 u123 123),(R (R Z3233 u59 59) u64 64),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1190 32),(R u101 Z2317 101),Z3318⟩,⟨Z401,(R u32 Z1513 32),Z2425,Z3570⟩,⟨(R Z692 u16 16),(R u36 Z1822 36),Z2682,Z3769⟩,⟨Z981,(R (R Z2058 u100 100) u120 120),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3944⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2346,Z3372⟩,⟨Z455,(R Z1548 u96 96),Z2475,Z3641⟩,⟨Z723,(R u37 Z1907 37),Z2796,Z3816⟩,⟨Z1037,(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121),Z4027⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1325,Z2369,Z3446⟩,⟨Z484,Z1712,Z2548,Z3677⟩,⟨(R (R Z829 u76 76) u96 96),Z1957,Z2850,Z3859⟩,⟨(R u21 Z1082 21),Z2170,Z3199,(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨Z293,(R u85 Z1478 85),Z2394,Z3512⟩,⟨(R (R Z562 u76 76) u91 91),(R u36 Z1771 36),Z2613,Z3742⟩,⟨Z925,(R u101 Z1997 101),(R u57 Z2924 57),Z3881⟩,⟨(R u21 Z1140 21),Z2255,Z3240,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1196 32),Z2330,Z3322⟩,⟨Z405,Z1517,Z2429,Z3612⟩,⟨Z702,(R (R u36 Z1840 36) u44 44),(R (R Z2698 u100 100) u120 120),Z3776⟩,⟨Z992,(R u57 Z2074 57),Z3097,Z3952⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2351,Z3424⟩,⟨(R u12 Z463 12),(R u32 Z1562 32),Z2482,Z3652⟩,⟨(R u79 Z762 79),(R u37 Z1913 37),(R (R Z2802 u117 117) u120 120),Z3823⟩,⟨Z1041,(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨Z179,(R Z1337 u122 122),Z2373,Z3488⟩,⟨Z502,(R u36 Z1727 36),(R (R Z2565 u52 52) u58 58),Z3710⟩,⟨Z897,(R u37 Z1961 37),(R (R Z2856 u117 117) u120 120),Z3863⟩,⟨(R u85 Z1104 85),(R (R Z2194 u44 44) u59 59),(R Z3207 u122 122),Z4115⟩⟩,⟨⟨Z333,(R u85 Z1487 85),(R Z2408 u15 15),Z3519⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1782,(R (R Z2619 u52 52) u59 59),Z3749⟩,⟨Z929,(R u36 Z2016 36),(R u57 Z2928 57),Z3885⟩,⟨(R u85 Z1156 85),(R (R Z2274 u76 76) u100 100),(R Z3260 u123 123),Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
