import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123155503644696) (lf 286725) (lf 286725)) (lf 11611185285) (lf 56630687883271) (lf 2056419)) (node (node (lf 92918464454789) (lf 12214501430) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 7584096337) (lf 9482761497348356702400)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 53332555767885) (lf 3506485)) (node (lf 990879889287708812) (lf 12953559221) (lf 1958123) (lf 3457383))) (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 12175328519692063703106) (lf 16980599003)) (node (node (lf 113809185431687) (lf 131954281152576) (lf 113809185431687) (lf 113809185431687)) (lf 7449468943) (lf 5704933395) (lf 3211529)) (node (lf 100615582834823) (lf 1387141674136010772) (lf 1843297) (lf 3522881)) (node (lf 104463940632718) (lf 106115691372719) (lf 15906480301) (lf 3457393))) (node (node (node (lf 2617319431) (lf 2031779) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 14027432133) (lf 141304224653501)) (node (node (lf 1204243) (lf 2031683) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 1540278906820018198) (lf 3473689)) (node (lf 1261025489527685140) (lf 104465887019158) (lf 1153045214162190496) (lf 3440975)) (node (lf 12953329809) (lf 1441187619047702576) (lf 16040911023) (lf 3391869))) (node (node (node (lf 22541666164743) (lf 100067638165556) (lf 22541666164743) (lf 22541666164743)) (lf 876591) (lf 7449862223) (lf 17249050865)) (node (node (lf 46732801122323) (lf 131955757547606) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 136354006220952) (lf 3424553)) (node (lf 972865490711117960) (lf 16845856923) (lf 127008828350631) (lf 3211615)) (node (lf 1368227) (lf 1630403) (lf 132507192107185) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 963883583311200390) (lf 1859763)) (node (node (lf 756688309476966532) (lf 12214689846) (lf 756688309476966532) (lf 756688309476966532)) (lf 12684992653) (lf 132506252353743) (lf 3227907)) (node (node (lf 47830433718279) (lf 16913465468) (lf 47830433718279) (lf 47830433718279)) (lf 12550856883) (lf 12839366271999406669900) (lf 3424567)) (node (lf 990895282853150860) (lf 12685058221) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 9463472261) (lf 14362001443) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 1925325) (lf 16846119099)) (node (node (lf 13892706439) (lf 1597524) (lf 13892706439) (lf 13892706439)) (lf 16040468655) (lf 14430134419) (lf 3490065)) (node (lf 14429642899) (lf 846776247694688404) (lf 53332555735073) (lf 3375433)) (node (lf 53330676293657) (lf 1581247) (lf 62129856897103) (lf 3359091))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929608) (lf 14832738501) (lf 1139548160517701820)) (node (node (lf 10134659219) (lf 14362001492) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 119311441649815) (lf 3211553)) (node (lf 84122774184073) (lf 1531963) (lf 15839543492) (lf 3473749)) (node (lf 12953329817) (lf 869299194305052832) (lf 1974385) (lf 3506557))) (node (node (node (lf 22541666164741) (lf 12080283700) (lf 22541666164741) (lf 22541666164741)) (lf 1925293) (lf 14027448463) (lf 17249018081)) (node (node (lf 46732801122309) (lf 15033262176) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 6376087635) (lf 3162411)) (node (lf 1532059) (lf 68723839311931) (lf 127008761233574) (lf 3408225)) (node (lf 29140078370853) (lf 5704884293) (lf 1153054011731837104) (lf 16644177936)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 5436399625) (lf 2097401)) (node (node (lf 13758505101) (lf 12885450816) (lf 13758505101) (lf 13758505101)) (lf 1433647) (lf 123709085556881) (lf 3326211)) (node (lf 10256632912558071889926) (lf 1482805) (lf 15101305037) (lf 3211583)) (node (lf 12819062935) (lf 9298023808194401697964) (lf 16980517101) (lf 3211631))) (node (node (node (lf 11074117765) (lf 15435874339) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 1794243) (lf 1711436586065690716)) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (lf 12819226767) (lf 12544200348022960848916) (lf 3178773)) (node (lf 14429905047) (lf 34638307581975) (lf 1585320401323032608) (lf 3490121)) (node (lf 1297089473536073744) (lf 12819292335) (lf 13503516619794991923246) (lf 3539315))) (node (node (node (lf 10134610055) (lf 11274977320) (lf 10134610055) (lf 10134610055)) (lf 96768366002340) (lf 14832738445) (lf 17248936127)) (node (node (lf 10403111059) (lf 1925204) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 118761685827734) (lf 3227941)) (node (lf 119307817394325) (lf 8254906427) (lf 15839297700) (lf 3408215)) (node (lf 15101075617) (lf 1153027620231053472) (lf 62129722499121) (lf 9663963152))) (node (node (node (lf 1677860873) (lf 12080472116) (lf 1677860873) (lf 1677860873)) (lf 3288703013) (lf 1071971074416623758) (lf 17248821441)) (node (node (lf 10268876947) (lf 138553498501216) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320592) (lf 16846135515) (lf 3309867)) (node (lf 10403094669) (lf 68723839311917) (lf 7047274537) (lf 3514795)) (node (lf 99517413531813) (lf 112163408068740) (lf 1153054011597390000) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 12215148598) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 1477224662940811272) (lf 8389615707)) (node (node (lf 918828891648401540) (lf 123158187999296) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154436111) (lf 1080978823360118928) (lf 3482023)) (node (lf 118207768879251) (lf 1387141674136125476) (lf 53332690034775) (lf 3408193)) (node (lf 87971266216078) (lf 1432179870104240174) (lf 139104396091565) (lf 3342703))) (node (node (node (lf 13221798021) (lf 1335403) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 6241787981) (lf 1711436585126035516)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 1761367) (lf 3277079)) (node (lf 18143619768341) (lf 1396149973036613654) (lf 1153045214430691536) (lf 3244363)) (node (lf 1843361) (lf 1581121) (lf 16175194319) (lf 3195259))) (node (node (node (lf 13355901063) (lf 11275165736) (lf 13355901063) (lf 13355901063)) (lf 96768365985928) (lf 6376005711) (lf 17181917374)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 136903762043033) (lf 3309863)) (node (lf 7969714099905612644488) (lf 12819325107) (lf 13208364209916567371814) (lf 3539287)) (node (lf 319523) (lf 581699) (lf 13577312605488510795824) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 138550545711156) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 62128917192783) (lf 141303956250849)) (node (node (lf 12147957909) (lf 138553901154406) (lf 12147957909) (lf 12147957909)) (lf 3691421747) (lf 1810525) (lf 3375413)) (node (lf 14832328845) (lf 12685107381) (lf 909419) (lf 3309923)) (node (lf 12148088997) (lf 6912925767) (lf 811091) (lf 10201096216))))) (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 12148056197) (lf 127008023109831) (lf 2056403)) (node (node (lf 92919001325701) (lf 117659958689846) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 6510223377) (lf 3162371)) (node (node (lf 30238247673875) (lf 16913358972) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 68725987057749) (lf 3522869)) (node (lf 990895282853200020) (lf 12953559213) (lf 1925347) (lf 3506535))) (node (node (node (lf 2483200005) (lf 1335363) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 1695949) (lf 16980598971)) (node (node (lf 11745239183) (lf 16644571200) (lf 11745239183) (lf 11745239183)) (lf 11879702695) (lf 6107619411) (lf 3227913)) (node (lf 118207768879239) (lf 103366241173668) (lf 53332690051153) (lf 3547567)) (node (lf 1318945) (lf 12953575607) (lf 139104127393965) (lf 3482023))) (node (node (node (lf 4764803079) (lf 16912449571) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929636) (lf 14832771277) (lf 1153060609606910172)) (node (node (lf 1543675923) (lf 2031811) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 1540282755446259734) (lf 3490073)) (node (lf 1261021641035644936) (lf 100617260679318) (lf 1859683) (lf 3375445)) (node (lf 15100813457) (lf 1441187619047702560) (lf 131407143362735) (lf 3416479))) (node (node (node (lf 1677795335) (lf 105565196386356) (lf 1677795335) (lf 1677795335)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 17249050849)) (node (node (lf 29138736029701) (lf 16644751446) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607917) (lf 136354476007576) (lf 3457321)) (node (lf 1269787) (lf 9224227824150620029082) (lf 131407143297191) (lf 3244383)) (node (lf 1466531) (lf 1728707) (lf 141303419363537) (lf 126453501706256)))) (node (node (node (node (lf 1204357) (lf 16644243480) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 1035941177349128326) (lf 1728691)) (node (node (lf 9731940485) (lf 131953610063926) (lf 9731940485) (lf 9731940485)) (lf 15906349229) (lf 123709085573265) (lf 3252619)) (node (lf 47832447000599) (lf 12282388627) (lf 12839492374438441861196) (lf 3473719)) (node (lf 10805797015) (lf 139100905971885) (lf 68727060930605) (lf 3244397))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 100617059360903) (lf 1695939) (lf 2072701)) (node (node (lf 13892968591) (lf 14362001475) (lf 13892968591) (lf 13892968591)) (lf 12819226791) (lf 981902380672499858) (lf 3522833)) (node (lf 118209782145171) (lf 103366241058964) (lf 1585320401457348688) (lf 3408201)) (node (lf 53330676293649) (lf 12819325111) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 10134560903) (lf 105564391079976) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 15906480325) (lf 1153060608667254972)) (node (node (lf 10403094675) (lf 15033172052) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 118761685926086) (lf 3244321)) (node (lf 119307280507029) (lf 4228358203) (lf 15839543460) (lf 3490133)) (node (lf 15100813465) (lf 1153027620231151792) (lf 62129856946257) (lf 3539325))) (node (node (node (lf 1677795333) (lf 117659824472116) (lf 1677795333) (lf 1677795333)) (lf 1532079) (lf 16040714439) (lf 17249018049)) (node (node (lf 10182836929063844724740) (lf 15772418144) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 132503030800529) (lf 8255168603) (lf 3195179)) (node (lf 1794203) (lf 68723570860085) (lf 1071983720075411622) (lf 3440993)) (node (lf 29139809902597) (lf 5704818693) (lf 1085498367919390896) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 30239724199943) (lf 5436383241) (lf 17181909208)) (node (node (lf 11610988677) (lf 13087801408) (lf 11610988677) (lf 11610988677)) (lf 3288719399) (lf 132505178579089) (lf 3350935)) (node (lf 10256777027746147745798) (lf 33538661834789) (lf 16980386013) (lf 3277119)) (node (lf 12819062927) (lf 1564735) (lf 16175177933) (lf 3244399))) (node (node (node (lf 13221601413) (lf 15436374118) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 1711436586065690684)) (node (node (lf 97316511015053) (lf 15435874371) (lf 97316511015053) (lf 97316511015053)) (lf 16040583343) (lf 1531274456545771540) (lf 3227925)) (node (lf 118209782145159) (lf 1396149973036711974) (lf 123709890961617) (lf 3539273)) (node (lf 1319065) (lf 12819292335) (lf 16175194343) (lf 3252619))) (node (node (node (lf 11208351879) (lf 117659019165736) (lf 11208351879) (lf 11208351879)) (lf 792726454291169416) (lf 15906480269) (lf 16846282943)) (node (node (lf 14161207443) (lf 16107044948) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 118211594469526) (lf 3309861)) (node (lf 119307280490633) (lf 12819341499) (lf 1892455) (lf 3424599)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 13577312605488510992464) (lf 92368640737296))) (node (node (node (lf 2751602697) (lf 15772057652) (lf 2751602697) (lf 2751602697)) (lf 4094042157) (lf 1712209) (lf 141304224751857)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497287824) (lf 14832853147) (lf 3326251)) (node (lf 12684845205) (lf 68723570810925) (lf 7584161833) (lf 3539297)) (node (lf 95119098552453) (lf 1630279) (lf 1007715) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 12885426211) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 1477237857080344584) (lf 8389615675)) (node (node (lf 1171471) (lf 126456722931776) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 1728595) (lf 3514795)) (node (lf 10268893319) (lf 1387141674136125460) (lf 53332690001999) (lf 3440961)) (node (lf 104464343318678) (lf 1432179320012849198) (lf 132507057627309) (lf 3375473))) (node (node (node (lf 7231862348606289805445) (lf 16107044899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 7315529805) (lf 141304224768237)) (node (node (lf 7674638256168252850316) (lf 1597547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 52232641372183) (lf 3375385)) (node (lf 13745439023113) (lf 11437260579116744491030) (lf 1013430876934635680) (lf 3260747)) (node (lf 10805780625) (lf 35738356260913) (lf 16175194287) (lf 3219847))) (node (node (node (lf 13356032135) (lf 131952670539816) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 7449747535) (lf 17181819070)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 136904298930329) (lf 3326247)) (node (lf 972865490711134356) (lf 12819325083) (lf 13208337187768711561254) (lf 3178845)) (node (lf 417827) (lf 680003) (lf 13577312605488242360368) (lf 9664225296))) (node (node (node (lf 92918464454791) (lf 105565330604086) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 6510223437) (lf 141303956250817)) (node (node (lf 99516071190661) (lf 16107044971) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 53332555817045) (lf 3391797)) (node (lf 14832607387) (lf 139100906021045) (lf 876643) (lf 3342691)) (node (lf 11342749829) (lf 5839052807) (lf 811059) (lf 13087473688))))) (node (node (node (node (node (lf 286739) (lf 10201423896) (lf 286739) (lf 286739)) (lf 6641602578041397330052) (lf 118211393151111) (lf 2056371)) (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 7583965201) (lf 3187075)) (node (node (lf 47830433718291) (lf 16644964464) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 68725987057741) (lf 3359031)) (node (lf 990895282853200012) (lf 139101174472877) (lf 2056427) (lf 3539303))) (node (node (node (lf 4630683653) (lf 688163) (lf 4630683653) (lf 4630683653)) (lf 100616656707719) (lf 1679555) (lf 2056411)) (node (node (lf 13892722831) (lf 138551351017536) (lf 13892722831) (lf 13892722831)) (lf 12819243183) (lf 5839151123) (lf 3244303)) (node (lf 118209782161559) (lf 103366241173652) (lf 53332690051105) (lf 3178821)) (node (lf 35736342700049) (lf 12953575607) (lf 9298240007368015970476) (lf 3506545))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 89464347790445215167578120) (lf 15906513101) (lf 1153060609606910140)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 62126769446957) (lf 119311441748167) (lf 3522841)) (node (lf 1261025489527685128) (lf 104465886920854) (lf 13060772241828601151522) (lf 3391829)) (node (lf 15101075617) (lf 1441187619047604256) (lf 16040714415) (lf 3441021))) (node (node (node (lf 2751537159) (lf 12080144436) (lf 2751537159) (lf 2751537159)) (lf 1433773) (lf 14027448519) (lf 17249050817)) (node (node (lf 46730922074117) (lf 138552827412566) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833297) (lf 1794139) (lf 3506473)) (node (lf 155037179789339) (lf 1548349) (lf 130857387704518) (lf 3318163)) (node (lf 1859747) (lf 1859779) (lf 141303419347121) (lf 9664552976)))) (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 30239321546759) (lf 5436399685) (lf 137454121795762)) (node (node (lf 95117487743109) (lf 16644489270) (lf 95117487743109) (lf 95117487743109)) (lf 15906218125) (lf 132505178595473) (lf 3260675)) (node (lf 47832446984211) (lf 12550824083) (lf 15101305051) (lf 3506487)) (node (lf 10805764239) (lf 16980091061) (lf 13429734148749316948012) (lf 3309933))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 1794255) (lf 68727732019261)) (node (node (lf 927837190414786694) (lf 14362894422) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 51132995510293) (lf 3358995)) (node (lf 12282159239) (lf 1499191) (lf 1585320401457348640) (lf 3424585)) (node (lf 1297071879269580816) (lf 12819325111) (lf 62129856700463) (lf 3424627))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 13758931085) (lf 17249034479)) (node (node (lf 12013707411) (lf 15435874388) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 118761685926038) (lf 3326241)) (node (lf 119307817394327) (lf 4094124083) (lf 15168209060) (lf 3539285)) (node (lf 12953329809) (lf 1153027620231151776) (lf 62129722695761) (lf 3383707))) (node (node (node (lf 2751537157) (lf 123157382692916) (lf 2751537157) (lf 2751537157)) (lf 1053944579064430754) (lf 13893165199) (lf 17248952545)) (node (node (lf 10182981044251920580612) (lf 131956428636256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8855301943827497320616) (lf 6376087579) (lf 3244331)) (node (lf 12550627475) (lf 35738221977645) (lf 7584161895) (lf 3473761)) (node (lf 10773096719422698307588) (lf 11953868503918561476612) (lf 9445818464107209818288) (lf 10200834072)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 7046995977) (lf 2040024)) (node (node (lf 13758472325) (lf 12885590080) (lf 13758472325) (lf 13758472325)) (lf 4228259887) (lf 132506252353681) (lf 3416479)) (node (lf 10268893331) (lf 29140480991253) (lf 16980353229) (lf 3350935)) (node (lf 12819030159) (lf 35738356244535) (lf 16175177901) (lf 3285391))) (node (node (node (lf 11074183301) (lf 876579) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 1679437) (lf 1711436586065559612)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 1531270608053633044) (lf 3277077)) (node (lf 7896026202252887867526) (lf 1396149973036711958) (lf 141302345474265) (lf 3162443)) (node (lf 1319057) (lf 1564855) (lf 132507192058063) (lf 3449251))) (node (node (node (lf 13355835527) (lf 123156577386536) (lf 13355835527) (lf 13355835527)) (lf 92919873962120) (lf 8707854109071898083468) (lf 17181917422)) (node (node (lf 12013756563) (lf 2031700) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 136904298930391) (lf 3211559)) (node (lf 119307817394313) (lf 12685107355) (lf 61029808136231) (lf 3473751)) (node (lf 1335331) (lf 1597507) (lf 13577312605488510992432) (lf 98965710602256))) (node (node (node (lf 2751668233) (lf 131953475846196) (lf 2751668233) (lf 2751668233)) (lf 7315267629) (lf 6510223439) (lf 141304224751841)) (node (node (lf 12147925139) (lf 131956831289446) (lf 12147925139) (lf 12147925139)) (lf 8855301943827363070096) (lf 14698569883) (lf 3178801)) (node (lf 14832328853) (lf 106115557187765) (lf 1621357445551800360) (lf 3195235)) (node (lf 11611218085) (lf 5839118407) (lf 1007699) (lf 100065759117336)))) (node (node (node (node (lf 1409359877) (lf 12886237248) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 1477237857751449608) (lf 13946297033705294348346)) (node (node (lf 1216014783430647814) (lf 12885778496) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4228243471) (lf 5839167571) (lf 3547567)) (node (lf 12282175639) (lf 1387137825643986964) (lf 1576312652513886286) (lf 3473729)) (node (lf 104464343318670) (lf 106115691405495) (lf 16980484301) (lf 3408241))) (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 6241755205) (lf 139105067180221)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 1540282755446358086) (lf 3408153)) (node (lf 18143619768329) (lf 100617327796375) (lf 1153045214430691488) (lf 3293515)) (node (lf 12953329817) (lf 35738356260897) (lf 132507191861423) (lf 3309947))) (node (node (node (lf 7305658333200028598407) (lf 16644374568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483373) (lf 6375989319) (lf 16779165886)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 136354476007638) (lf 3375401)) (node (lf 972861642219094152) (lf 16845889723) (lf 13208364209916567142438) (lf 3244381)) (node (lf 811043) (lf 811075) (lf 13577312604388730732592) (lf 9664364560))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 7583965261) (lf 141303956119745)) (node (node (lf 12147925125) (lf 2031723) (lf 12147925125) (lf 12147925125)) (lf 3557187603) (lf 68725987057755) (lf 3424565)) (node (lf 14832607381) (lf 16980091067) (lf 1007723) (lf 3359079)) (node (lf 99517413499013) (lf 6912794631) (lf 679987) (lf 10201235480))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771828248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 127008023044231) (lf 1859795)) (node (node (lf 756683911430455428) (lf 126456051843126) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 62128917192721) (lf 3195139)) (node (node (lf 30238247673863) (lf 138554572243056) (lf 30238247673863) (lf 30238247673863)) (lf 12148170899) (lf 68725718556749) (lf 3408183)) (node (lf 990895282450497676) (lf 16980123837) (lf 1941613) (lf 3342697))) (node (node (node (lf 4630814725) (lf 1335380) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 1794253) (lf 2056379)) (node (node (lf 11745222791) (lf 688195) (lf 11745222791) (lf 11745222791)) (lf 11879702671) (lf 14698602707) (lf 3457297)) (node (lf 12282159251) (lf 99517749035156) (lf 53332689952801) (lf 3227973)) (node (lf 53328528744465) (lf 12953575599) (lf 1957999) (lf 3539313))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 14027432077) (lf 1153060609606779068)) (node (node (lf 82814444134824463330082835) (lf 16913031292) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416572945) (lf 119311441748119) (lf 3293467)) (node (lf 1261025489527668744) (lf 855784546461073558) (lf 1892579) (lf 3424597)) (node (lf 10805780625) (lf 1441187618913386528) (lf 8855513644349823500462) (lf 3473789))) (node (node (node (lf 13745036271621) (lf 13087703092) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 16040730831) (lf 17249018097)) (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 6376104027) (lf 3522857)) (node (lf 1269907) (lf 35738222026805) (lf 130857387704486) (lf 3375457)) (node (lf 1351717) (lf 1613893) (lf 1153054011731837136) (lf 131951059927056)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 4765294601) (lf 17181909208)) (node (node (lf 11611021453) (lf 138550679928886) (lf 11611021453) (lf 11611021453)) (lf 8707709976289488437388) (lf 132506252353741) (lf 3293443)) (node (lf 47832446984199) (lf 6863008549520194945170) (lf 16980353243) (lf 3522871)) (node (lf 10403111055) (lf 16980091053) (lf 13429788191944845393964) (lf 3342701))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 1925327) (lf 68726792364093)) (node (node (lf 82209907429036952849072136) (lf 15033172035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452263) (lf 1531274456545771588) (lf 3522835)) (node (lf 14429642887) (lf 34638307680295) (lf 1585320401457250336) (lf 3457353)) (node (lf 1297089471455625232) (lf 1564859) (lf 13503521126143666798638) (lf 3506547))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 15906611405) (lf 17249034431)) (node (node (lf 14161191059) (lf 876628) (lf 14161191059) (lf 14161191059)) (lf 91882494582086001678942224) (lf 972895731106496662) (lf 3178789)) (node (lf 119307280507017) (lf 8254890043) (lf 129757540286628) (lf 3359063)) (node (lf 15100813457) (lf 9445602264933595480224) (lf 62129722695729) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 126455917625396) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 16040714383) (lf 17248952513)) (node (node (lf 10182981059645083369476) (lf 16644833376) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 8855234388183685070992) (lf 14832853203) (lf 3260715)) (node (lf 10805797013) (lf 68723839311925) (lf 62129454243881) (lf 3490145)) (node (lf 10773132750418740527108) (lf 13758931077) (lf 1153054011731607728) (lf 10939990040)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 1477237857751449668) (lf 2056315)) (node (node (lf 13758734477) (lf 117660629778496) (lf 13758734477) (lf 13758734477)) (lf 4228243495) (lf 1080987069898670284) (lf 3449251)) (node (lf 100615582834835) (lf 33538661720085) (lf 1135030266232520908) (lf 3375425)) (node (lf 855771900466610318) (lf 35738356211759) (lf 139104396091597) (lf 3309935))) (node (node (node (lf 13221666949) (lf 1925155) (lf 13221666949) (lf 13221666949)) (lf 8486322024707295297670) (lf 5436448837) (lf 14020088513050138345532)) (node (node (lf 7674566190327676371080) (lf 876611) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 3211543)) (node (lf 1253401) (lf 1396146124410372118) (lf 141302345441489) (lf 3195211)) (node (lf 1581217) (lf 1564847) (lf 132507192058031) (lf 3187075))) (node (node (node (lf 11208417415) (lf 126455112319016) (lf 11208417415) (lf 11208417415)) (lf 96768366002312) (lf 1695823) (lf 140754267521214)) (node (node (lf 14161240211) (lf 16912449620) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 123709622509721) (lf 3227943)) (node (lf 720660063086346376) (lf 16845873339) (lf 13208364209916567371846) (lf 3490135)) (node (lf 303139) (lf 565315) (lf 111225344864161882050265136) (lf 100065222246416))) (node (node (node (lf 79790579942186610048679940) (lf 16644472884) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 7583965263) (lf 141304224686305)) (node (node (lf 10268876933) (lf 16644882534) (lf 10268876933) (lf 10268876933)) (lf 1466419) (lf 1126020867820241050) (lf 3244337)) (node (lf 12684845197) (lf 12953559227) (lf 893035) (lf 3228003)) (node (lf 99517145063557) (lf 6912860231) (lf 1007667) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 1477237857751433224) (lf 2072827)) (node (node (lf 9731956871) (lf 15772155968) (lf 9731956871) (lf 9731956871)) (lf 7449600047) (lf 6107603027) (lf 3383707)) (node (lf 14429659287) (lf 11363464594523139899412) (lf 1576312102422495310) (lf 3506497)) (node (lf 104464343285902) (lf 12953575611) (lf 16980484269) (lf 3441009))) (node (node (node (lf 1543577607) (lf 2031651) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 7315497029) (lf 141304224653533)) (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 1540282755446358038) (lf 3424537)) (node (lf 10330320810210796666888) (lf 104465887019174) (lf 1153045214430625952) (lf 3342667)) (node (lf 15100813465) (lf 35738356162593) (lf 16040911055) (lf 3375485))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (lf 483375) (lf 7449731143) (lf 17249050873)) (node (node (lf 46730922074131) (lf 15772336214) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 123159866687640) (lf 3408169)) (node (lf 972865490711134344) (lf 12550824091) (lf 13208364209366475784230) (lf 3277149)) (node (lf 1351843) (lf 1614019) (lf 141303419363565) (lf 117657408552976))) (node (node (node (lf 84122371432581) (lf 13087719478) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 62128917192781) (lf 141303419248833)) (node (node (lf 810731505810817156) (lf 2031851) (lf 810731505810817156) (lf 810731505810817156)) (lf 3959873587) (lf 68725718605909) (lf 3473717)) (node (lf 846764701211852940) (lf 106115557138605) (lf 1941739) (lf 3408231)) (node (lf 12148121765) (lf 56630687948871) (lf 1666398938913718322) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12f230ec57d0c39 0x146c25e490b87f2 0x1ed43b5490d87fe 0xcaa488c6bf121f) (w 0x7f607e81fd0712 0xcaa489c3030681 0x12fa48ac0fd03ee 0xa140bf4917893a)) (q (w 0x17d425749198506 0xe9c136491b8c62 0x164238491d873e 0x11c615282a9033e) (w 0xbe448fc0e70635 0x248e3e6874e9243 0x249e26189258e52 0x1aec494c7cd0e09))) (q (q (w 0xbe40a083351257 0x1f0c3e0492d81ce 0x61a498c769125f 0x2b2499c44d0892) (w 0x18242b34935856a 0x24e60858140926f 0x190a49dc6030ca9 0x248c35d493d8b22)) (q (w 0x25062fe84be927f 0x12ca4a1c61f0c85 0x47c2664945893a 0x3cc07d8018928f) (w 0x59c07a817e9293 0x45408d80189297 0x253e497879c929b 0x250a4a8c5d30c62)))) (q (q (q (w 0x21dc43c89438cbe 0x25560de815e92a7 0x1d0a4abc1f904a9 0x1c624acc74f0f9a) (w 0x197c452495b8f86 0x1eec39b495d8cd6 0x258630f864692bf 0x12d24b1c7cd0ecd)) (q (w 0x1ea42ff496592b2 0x161c2eb47a98d3e 0x25a61db826c92cf 0x1bf24b5c65f0c1d) (w 0x1994451496d8f6a 0x1d524b7c95d1212 0xd124b8c7810f46 0xed41a04973876a))) (q (q (w 0x25de3e1874492eb 0x258c3a749798ed2 0x1dba4bdc4bd12c7 0x25fe38f897d8ee2) (w 0x256c37d49818a5e 0x1a5437d831c9307 0x261e3da8746930b 0x1912258c49d0961)) (q (w 0x198c4b049898c3e 0x26360d9815e9317 0x4424c7c7cd0f7d 0x24a438b41118d6e) (w 0x264e0d981969323 0xcca4cac2db04d9 0x66214cc29d0532 0xbe418e429d8366))))) (q (q (q (q (w 0x13e42c38648932f 0x1df43e6879a9333 0x1bc43b2873c9337 0x9b24cec2630842) (w 0xd0a4cfc5810b76 0xc1c19249a1844a 0x6f41d483d09347 0x98c34986f2934b)) (q (w 0x269e11283448de7 0x191a4d4c3a9033d 0xe4c1e249ab871a 0x26be0d98158935b) (w 0x9b24d8c0f910d1 0x1f0c37d49b384fa 0x21044618018936b 0x14542cb864a9187))) (q (q (w 0x26e63b88700936f 0x26f618e89bb8e96 0x270617c89bf896a 0x14c24e1c7a30e91) (w 0xe3419249c592f2 0x272610f8344938f 0xf1a4e5c3ad04d9 0x271425b49cd9306)) (q (w 0x273e3b8874a938b 0x18424e8c9bb0969 0x78412a49d38cbe 0x1f343be49d583be) (w 0x2766305834293af 0x98a4edc5fd0969 0x6fc2a046f18de2 0x277e28989aa93bb)))) (q (q (q (w 0x25324d4c1c51351 0x278608f882b115a 0x278e45488271299 0x7840f183431031) (w 0x271e18189c693cb 0x15324f3c9910785 0x1f124f4c037006a 0x27b631a89eb92da)) (q (w 0x152a4f7c9830635 0x27ce0f389f18b0e 0x125c22084450a91 0x90c4f985dc93eb) (w 0x3dc078801893e7 0x27e6335889493ef 0x1b7a4adc95b0f81 0xf1a4fdc6fb0f86))) (q (q (w 0x5824fec7dd059a 0x1ed438d49ff81ee 0x112c2d24a018dc2 0x18a6314860c9407) (w 0xc6a4f6c9ed0631 0xe4c32e4a058bfa 0x15cc4f94a078666 0x1e424f9c4810592)) (q (w 0x27ca504c42112be 0x1a5c34c86e10f42 0x27ce38d871d0d33 0x1cb23a9c7b50ea5) (w 0x28363b58a0b8f6a 0x28462978a0f883a 0x1c22509c61f0ca9 0x1cb420e47098f6a)))))) (q (q (q (q (q (w 0x1f3c3b580730d2e 0x285e3d98688942b 0x152250cc0070dda 0x28762c38a1b87ce) (w 0x1cd4342872507d9 0xa1c2d24a1f8842 0x962510c5490a9a 0x288e2d28281050e)) (q (w 0x9b20b6c16d030d 0x1ed43704a258716 0x2892514c79f144f 0x285c39c4a2586f6) (w 0x197250bc421000e 0x193c1a04a2b8c0a 0x1a543e08634945b 0x28c64988634945f))) (q (q (w 0x1c1419b4a338a62 0xbe418c4a358d3e 0x28e63d98738946f 0x152251dc303064d) (w 0x28743184a3d8b0e 0x1f0c3954a3f895e 0x290e20b8a418e8a 0x12e4522c4df0c29)) (q (w 0x12ba524c521148f 0x152a525c53112f2 0x5ac27b4a4d8502 0x5ac28784f6949f) (w 0x105c50e85dc94a3 0x152a529c5730592 0xbe41994a558b3a 0xdf41c7826c94af)))) (q (q (q (w 0x1a46349869094b3 0x280a349c30701b1 0x9642a682810bca 0x18322f2c1f90a96) (w 0x1314501c30d0c4e 0x7ec30a8a5b8032 0x1684225826d0a9a 0x16c0f083e11446)) (q (w 0x185452d826c94bb 0x152c52dc1f503f6 0x7841f0866714ba 0x18c252fc80700b6) (w 0x1f0425785f513e2 0x106439586950e8a 0xfcc52f805f049a 0x27c63fe880d0a06))) (q (q (w 0x27c41f38a5b0a99 0x201c02d81e107c2 0x1204333880893e3 0x1ffc2b0822313e2) (w 0xeac141826c93e3 0xc0c4898327064a 0x296e07a80188757 0x1fcc181832501fa)) (q (w 0x183252fc36506de 0xac0c44a618612 0x2d405d80190886 0x1fcc3e780911296) (w 0xd941b781a30356 0x1db2531c3c1078a 0x107234cc76b0d32 0x2d434a805f0e56))))) (q (q (q (q (w 0x1f3c31a80910f82 0x14c40d181ab077a 0x18942198a630d32 0xb244f9865d0c2e) (w 0x203440383f307c2 0x1a6640485730902 0x27ce0cf84c90c29 0x68c0e08a150a61)) (q (w 0xa8c34c87f713e6 0x7841f982ad0556 0x15842b1805b040e 0x203428187ff0806) (w 0x20242b984810ffa 0x197c4f887f10cce 0xe8c1a046999492 0x1cac3ce8a5293e7))) (q (q (w 0x161c50d84ae942b 0x18d431c85f51437 0x1a54529c7450f82 0x19ac3fb8a5f142a) (w 0x202424086990466 0x7841f983e10cce 0x2034281856100b6 0x197c4f887f10ffa)) (q (w 0x1dc43ab46999492 0x268a4f8c70d0eaf 0xc2413649a381ea 0x297e310860c942b) (w 0x153251eca3d0c61 0x79c18e4a6387ce 0x299634a86fb0a9a 0x14c2533c4810a5d)))) (q (q (q (w 0x1a643084a699262 0x29ae3df86348d33 0x29b6296897f0785 0x295a4bdc97b0a59) (w 0xf842044a6f8726 0x1a5c3e2863094e3 0x12f2539c4b30e8e 0x260c1e14a75893a)) (q (w 0x12042984a778636 0x11942cd843294f3 0x166e1f085ef0bd2 0x14b253dc4b909bd) (w 0xa042f34a7d9462 0x189c13645e78bde 0xf1c4ad863294ff 0x27c419b4a8186de))) (q (q (w 0x2a162c586329507 0x1b94543c7710e61 0x2a2e124841d1513 0x2a3616485730902) (w 0x51c362c69d0d89 0xf441c1891c951f 0x1f12548c1b707a6 0x18c425b8a93930e)) (q (w 0x152c2a6858707ce 0x18d42fa84b2952b 0x1a5c34d87c50e96 0x1a34dc6fd0e02) (w 0x1a2e34586898d12 0x17f434b87470965 0x1a6c31a831b0f8a 0x12dc52084188dfb))))))) (q (q (q (q (q (q (w 0x161c0f385508e8f 0xc742fe84b28e97 0x14c254bc6fb0e8a 0xf9c48d4a99834e) (w 0x2a760b4819a9537 0x51254fc3650c69 0x129c3144aa180de 0x39c1b786fc8c53)) (q (w 0x2a9621f86309547 0x1cd434287890b19 0xd452d4aa78842 0x8b450a834094b7) (w 0x36c25b4aa983c2 0x2ab618183229557 0x14c4370c90f0dc1 0xc241ae860c921f))) (q (q (w 0x8b40f0826d1552 0x1b9e34e86e6955f 0x1a743874ab18492 0x14c450684188e1f) (w 0x245418380189567 0x88c1364ab5864a 0x12042b9841c956f 0x61255dc0751573)) (q (w 0x39c4cb4abd82d2 0x17f409d8336932f 0x1a743814abf8832 0x286650c82628e07) (w 0x18c2560c72b082d 0x7fc5564ac38b0e 0xbc22583f0958b 0x7e42f2854b0a9a)))) (q (q (q (w 0x2b265068530958f 0x1d424081a71565 0x2b2e42588a10fb2 0xb1c241890f0481) (w 0x6a403a8a8d0fce 0x12040388ab2921f 0x6a4487885b0fa6 0xab415180b91596)) (q (w 0x189c335866704da 0x10a4220844d0c1a 0xfc404484a9060e 0x79c0fc81ff0032) (w 0x15242a583e70072 0x81c0f083f307c2 0x120442d4ab380b6 0x243e0d4890f0a62))) (q (q (w 0x1f6454cc4811531 0xa8c05c890f1142 0x9b42298445055a 0x19ac33386270b4a) (w 0x1da42bf820703c2 0x185c31887c10d2a 0x22425483070c1a 0x79c0ff82030032)) (q (w 0x16c0f083f307c2 0x1692487c5870c56 0x28ec11982650cce 0x153422583f1006e) (w 0x2acc2bf8ac7121e 0x18ac02d81e107c2 0x2a5e0738a96921f 0x1d44318a8d10e9))))) (q (q (q (q (w 0x12dc0f38a629567 0x298e0738745152e 0x51c55c81a91141 0x298c34a86bd0e56) (w 0x140c03a8ab301ce 0x17dc34d831a94c7 0x2a8c1b780e7152f 0x2ace42588471547)) (q (w 0x140c335866714c6 0x1d1c02f8a5c94c7 0xfcc2a5854d07ce 0x9b42548a0294bb) (w 0x2b2e0fd81f50032 0xf84450848114ba 0x199c44f805b03c2 0x140c31580e71546))) (q (q (w 0xf9c2fa8a3c94bb 0x1f043a289c50966 0x140c29887690d2a 0x641b2816c947b) (w 0x113c229863904da 0x28842c3828703f6 0x5b631585490a9a 0x5b41f38abf095d)) (q (w 0x1f043968a3d01b6 0x1a5434b87050e8a 0x1d9c3b4876b0d3e 0x199c43a84810a62) (w 0x21cc43188610352 0x16c0f083e114ba 0xfcc1038a630a06 0x298c11382230cd6)))) (q (q (q (w 0x158410383f3121e 0x1a5e30885030d32 0x98a34fc481082d 0x1ce421046ed8dda) (w 0xdd61ba826c921f 0x28f61c4837904d9 0x256c31c4a5d913e 0x2afe2fa863494c7)) (q (w 0x1a543a287c1095e 0x1e863d187a0959b 0x14c42ee8acf8eda 0x1814155865c95a3) (w 0x199c4834ad38466 0x18141944ad58cbe 0x18945274ad79356 0x2b6603a8a8c949f))) (q (q (w 0x288a56dc5a10a95 0x153422583f1005e 0x280c1364add8a96 0x2b740fd81f50032) (w 0x88c262c615098a 0x2b543338ad910be 0xf84481861112ba 0x16c10381e107e6)) (q (w 0x1af2481c65f0ac2 0xfc2501c6fb0f86 0x240c3084adf8072 0x1d144ed831c9207) (w 0x1e9a570c6950df6 0x1a7639085dd0d3a 0x222571c0350649 0xa0c1924ae5805a)))))) (q (q (q (q (q (w 0x2ba6073831c95cf 0x1cba575c6730c21 0x2bbe3608aed8f46 0xa3a06ac0d5061d) (w 0x2bbc0a34af1811e 0x2bd652084b495e7 0x192257bc08b0311 0x1c6c1e24af98b3e)) (q (w 0x1d45798ab895f7 0x2bf6488853095e7 0x167c2a54aff828e 0x2c0e1f384b49603) (w 0x24ae19c892b0289 0x12ba582c9770d79 0x1a0c0034b078a02 0x59c0cd46838d0a))) (q (q (w 0x1a6434b89028d0b 0x2ab452d83248d2f 0x1be2481c303147a 0x1e8c3714a5b9246) (w 0x1302584c6c10dc7 0x12740858939127e 0x9b41b28abc9617 0x79c14380910642)) (q (w 0x2c362a685491442 0x1a5c587c5211489 0x2c4654184c08d2f 0xc0c4ba4b1385f2) (w 0x29fe2c28a7e962b 0x28fe3a287c1147d 0x502481c22d1205 0x2ba258bc4b3160a)))) (q (q (q (w 0x240a58cc1d703b6 0xf9c257490383c2 0x2c7608381449637 0x1c6c35fc7b50d7d) (w 0xd8a590c141163f 0x187c32b4b238612 0x2c9e501831c964b 0x2982594c2f9066d)) (q (w 0xcda595c26d0c76 0x1c143a784c10bfa 0x2cbe03a8144965b 0xf1c598cb1f0289) (w 0x2cd633388d29667 0x2cde02d83e11205 0x1972540c2c91501 0x2b644fc4b39876a))) (q (q (w 0x1a641038b3507e6 0x131234cc6970c22 0x234402d81e107c2 0x279c52b44c58cce) (w 0x214411184c493cf 0x184452488c90d32 0x13164e986970ac2 0x102234bc1670305)) (q (w 0x23c05d469988da 0xc6c2fb863495b3 0x1a5634a86fb0f82 0xc6a37dc36f13cd) (w 0xcda3e0c6c31372 0x258c29749b98202 0x51259ac4c313cf 0x18145164aef95de))))) (q (q (q (q (w 0x2cee03a8146945b 0x36259ec101033d 0x19ac4314b3f82ce 0x2d0e1d7865c9683) (w 0x125a5a2ca8f0ee5 0x2d1e05a80bd0122 0x21e24bfc97f0a61 0x6ec05e4b498cbe)) (q (w 0x17c03987eb1697 0x8cc42f82a3151a 0x257456381e1040e 0x158402d83e107e6) (w 0x12aa5a6cad5098a 0xd5c489860d022e 0xc94141826d06a6 0x2d34181822d1476))) (q (q (w 0x11b45a489490cbe 0x1024217842d08ca 0xf840f0861509b2 0x1844262856100b6) (w 0xd8428b81829693 0xd86290862306ae 0x13145a6c4d90c29 0x105c2408ad4969f)) (q (w 0x1943444b518e56 0x2b5439c8a8d0f66 0x384074842112ba 0x12bc25a84fb0a02) (w 0x12745a887c30e8a 0x1a242b98ad48d13 0x1a2648088c51086 0x1834557814d06c1)))) (q (q (q (w 0xc2400580350956 0x15342ca826d040a 0x1a241f38a210a92 0xf841f981e1040e) (w 0x8b45a483110ac2 0x217c47284c50c2a 0x1fc05b4361844e 0x1ce61f880330d13)) (q (w 0x115c216842306c1 0x2d3c02d83e10812 0x2c042558b2a86c3 0xfc401c800b0a96) (w 0x2cae255860c955f 0x9b410283090016 0x15242a6863b0b3e 0x2d460398a8c8c77))) (q (q (w 0xd8431dcaaf0c75 0x108c116831103c2 0x16c1f08409085a 0x2d241138561169e) (w 0xd8431d88d686c3 0x2d3c2048423085a 0xc4402d83e103c2 0x15845a48227045a)) (q (w 0x2d3420443618c22 0x16c1f08361085e 0x1f3436e4361898a 0x193c595463b8e0a) (w 0x67c0b480d502ce 0x11b45888101053a 0x235c204849d085a 0xf841f981e1040e)))))))) (q (q (q (q (q (q (q (w 0x131417c831100b6 0x2d241b0888f0ac2 0x6cc4e98b4f11ca 0x56a1b0c611098a) (w 0x6cc0ad464f81b6 0x2abe02f841c8e0b 0xc7a595c0db0965 0x6cc0cf4b498d36)) (q (w 0x2d564b1852a96a7 0x4045abc05f02ad 0x404589887a96b3 0x10844af876096b7) (w 0x140c53c451f8a3e 0x2d76045868892bf 0x119423687391441 0x6ac3ef84090846))) (q (q (w 0x1f0c3b4895f0346 0x238444b836f14a6 0x18ac02d83e111be 0xd541c847398a06) (w 0x6240c0827f11bf 0xeb432e495f8176 0x78413586270466 0x23c2d28548875b)) (q (w 0x27dc5ae83f112be 0x199c188862b03c2 0x2d0a4afc1a30cd6 0x20c00c4a538c4e) (w 0x2d7e0ab81671687 0xbe458881010332 0xaac1da82330fae 0x16c4fb83f3040e)))) (q (q (q (w 0x1f5a5b0c1e107c2 0x67c080811d1626 0x11b428b895f16c2 0x10bc211842d08ca) (w 0xf841f982070812 0x1274315852100b6 0x68c333866b0e72 0xab4056495f8356)) (q (w 0x25340b381989627 0x11942368b5d0032 0x13125b1c40916c3 0x257e1b0856112be) (w 0x6ec5b0c3e116c1 0x16c1f081e10812 0x18e25b3c4c516cb 0x1f0c3e487451436))) (q (q (w 0x14c43b787690ee2 0x2da628184811437 0x1dbc3b8871f078d 0x15845b44b6b8a62) (w 0x286a5b4c36106de 0x15845b487e70906 0x286e1b0836f0a06 0x286a5b4c2c7078d)) (q (w 0x1ce424e895f16ce 0x13141b086670cd6 0xf9c0b6495f8ac2 0x27dc3e48745095e) (w 0x1dbc3b487710f86 0x227c24e85030a62 0xaac1da82330902 0x158402d83e103c2))))) (q (q (q (q (w 0x5b64508361098a 0x28fc3e1876914f1 0x15840b6865d0c2e 0x12741b085030ac6) (w 0x2d6c0cf416d9142 0x1dbe10382ab045a 0x28fc3e187510981 0x19740cf86170202)) (q (w 0x27c4260489f893a 0x27dc5af433b8676 0xcec080819913e3 0xed443d823305f2) (w 0x11b43b7889f0726 0x81c0b681a30812 0x16c1f083f303c2 0x1ce424e85030ac6))) (q (q (w 0x257c2b084c506c2 0x29d20b6c6670cd6 0x14ac3b387cd0e9e 0x1ce60b689f88677) (w 0x1a6602d83e10d31 0x68c0d58b610fb9 0x2d8438b89fc8edf 0x67c0808b2d0f9a)) (q (w 0x1dbc37d83930366 0x78410388d30812 0xdbc02d83e107e6 0x5b433384c50d32) (w 0x25d239cc3610e72 0x220408e83b51456 0x2d2a3b7c4c50ac6 0x1ce43b7489f80be)))) (q (q (q (w 0x2d340b688c902da 0x227c3ea416d898a 0x10242328b51151a 0x28fa39cc3e107e6) (w 0x1da43e1865d0c2e 0x140c24381ab0a62 0x1ce4423476f893a 0x81c15182ad0446)) (q (w 0x1314333887500b6 0x1f5239cc16d169e 0x7840d181ab16c6 0x1f5244fc05b07c2) (w 0x21ac4348b650ede 0xa740d989f08edf 0x1d3c260895f8202 0x121c29887670f9a))) (q (q (w 0x96414280b48e9f 0x1f540dd82dd010a 0x9b411986990e9e 0x227c3b78a53076a) (w 0x78433388750e72 0x158402d83e107e6 0xd8428188730ac6 0x21ac2628869093a)) (q (w 0x5b45a0816d169e 0xd861bf837482db 0x25341bac203064d 0x6cc32e819f0c0a) (w 0x294c0f0826d0556 0x9641838b428d33 0xa0c13f8233064e 0x7844a4869904ca)))))) (q (q (q (q (q (w 0x2ad456983248d33 0x25242b18b370d32 0x1024236842f03c2 0x2d3c1f084c502da) (w 0x152a0b6c61100b6 0x108c2d28a2115be 0x264419c442f8812 0x112c2a544c5878a)) (q (w 0x1ce626d86148d33 0x9243a7ca890835 0x21ce232853a8edf 0x177444fca290491) (w 0x2e43f0848500e6 0xe42a585870502 0xfc4017803304da 0x11942368a21075a))) (q (q (w 0x136420485730846 0x784103822d0c2a 0x158c2b0805b07c2 0xb2411c865f11d6) (w 0x19ac44c866711da 0xeb6308866902da 0x18541f084d9085d 0x7841d6823304ca)) (q (w 0x197c475856100b6 0x19a40b686670472 0x28b432e43ad8c22 0xed408086110ac6) (w 0x5b407388ca885f 0x253659083c69293 0xc6c58685fd1605 0x1dc43e187010e8a)))) (q (q (q (w 0x50a3a2c6c30d7a 0x2a8c27c874500ea 0x68c0d287e11196 0x7841b78949129a) (w 0x197c47888eb0ac2 0x226433388ed0592 0x19a41d688010cd6 0x10bc116816d0c22)) (q (w 0x10bc481886c885f 0x19a4475805b07c2 0x2e2217c16d0c22 0x15342a48ae508a6) (w 0x11cc24287e11442 0x1cc420d841d07ce 0x15cc12486e50ee2 0x23ac2b083f300ea))) (q (q (w 0xa8c1d688010592 0x22642178233055a 0x199c476865f0cd6 0x16c0f08239040e) (w 0xeb60b686110cd2 0x81c17c895f1621 0x21b2217c49d03c2 0xfcc465842f158e)) (q (w 0x221432f88eb0ac2 0x11b41d68855044e 0x184433488d90812 0x291402d83e102da) (w 0x2b72204c6110cd2 0x197c47586671596 0x16c1f081e10cd2 0xeb442a82230ac2))))) (q (q (q (q (w 0x5b430886690812 0x102608e8340875b 0x51a217ca930c69 0x1d42b982491612) (w 0x1d1603a82488ac3 0x2b1413649038ae6 0x17e42ab436186c2 0x24724afc4c11293)) (q (w 0x27c61e683d305c2 0x6724fbc4850839 0x10bc25949fd8156 0x286e05180bc885f) (w 0x15a2516c6790c21 0x23c0c44a3f8a8e 0x2b1e2e0826c956b 0x2ab2565ca41083d))) (q (q (w 0xcaa569c30315c6 0x12ca56ec3d304fa 0x1e0a56fc91712b2 0xe0c13647838ee2) (w 0x263c3be4ae386ee 0x263e4b884c08efb 0x1e0c3984b0d8aba 0xd823c1c55b0e63)) (q (w 0xd8619f839d0742 0x2c8602c805b0685 0x156a596c2850311 0x249420d4b378bf2) (w 0x2d062a38566924b 0x8d25a1c7b50f3d 0x182c4ec83410556 0x25144ac84c09697)))) (q (q (q (w 0xc9a4acc49d07f2 0x2d3e07d8161005a 0x15aa3c0c7a30f01 0x2d6e2d38b5187e6) (w 0x2d7e0af802b02b5 0x1cb25b0c0f90655 0x107c2ee872d9686 0x18425a1c073090a)) (q (w 0xfcc2b44b638cfa 0x2cdc2604b65840e 0x2db60b4836296cf 0xcaa5b7c3a5067d) (w 0x19125b8c02b005a 0x127446d4b738b22 0xfe44704b75919a 0x26ce15289b296ef))) (q (q (w 0x195a5bcc04f0ad1 0x18241914b7b8c02 0x2dfe242841e96fb 0x195a5c0c609064d) (w 0x1a440034b838552 0x2e16140854e8d23 0x1cbe39789c3095d 0x67a4e1c073083d)) (q (w 0xecc4e54b878146 0x2e2e157833e9713 0xc0c48982ab0685 0x2b9e5738326971b) (w 0x18325c7c5a70cb9 0x1c8c3904b9186ae 0xd14156819e8e43 0x2e244894b938762))))))) (q (q (q (q (q (q (w 0x2e5e13e82ec972b 0x2c321d5cb8d0755 0x14c05a4b9987f2 0x15c19f4b9b809a) (w 0x2e7e1548a7e973b 0x2b7a5d0c5470ac9 0xe8c1a24adf893a 0x19642dd8a7e9747)) (q (w 0xe4c32c4ba58cb6 0x2e9e2fb8617066a 0x28e62108a390e4d 0xc0c5d4c11d12e9) (w 0x25a64b48ba49757 0x19625d6c5b314a6 0x2ebe53f826d075e 0x2c4a49ac46f1269))) (q (q (w 0x78c1874b1380a6 0x171e2c085c6861f 0x12aa205c3e10815 0xf7c1f844ab87c6) (w 0x8ce0f0823287e3 0x8d211bc1e1046d 0x15fc2d2423583c2 0x8160ef82048b4b)) (q (w 0x26ca06ac35f01a9 0x15dc2c7435f83be 0x16362bb858c8b1f 0x87210cc1d90431) (w 0x76410d421d83b2 0xfb61eb83ec8437 0x16c22d7c5790b5d 0x15ec2a245b18af2)))) (q (q (q (w 0x7b60eb81ec8a8b 0x29720f7c1d703dd 0x71c5ae49b3903a 0x9a6134859a94bb) (w 0x27c22cdc57f1445 0xb2c5a14a238382 0x11c615384709687 0x1a347c68f000d)) (q (w 0x1a3400346878d0e 0x1a3635680c6800f 0x98a063c6af018d 0x1bac13146ad8dd2) (w 0x98e37782628d5f 0x1082374c7350841 0x1cec21046eb8e6e 0x1cd639e84208ddf))) (q (q (w 0x118a210c73f0841 0x1ddc2a244638e82 0x1cee3bd85448e6f 0x151239ec7750a89) (w 0x1eac2ff45458ef2 0x1d063d685fe8e7f 0x17fa3bac7b10bfd 0x1ee430e45ff8f5e)) (q (w 0x18763de861c8eef 0x1cfa346c7cd0d19 0x1e8c353473f8f86 0x1d063da87408d4f) (w 0x1b0a354c7710d51 0x1c8c35546c38ee2 0x31e39180c68d57 0x1ba2356c7b70d59))))) (q (q (q (q (w 0x1eec34346e98f6e 0x1abe3dd86ae8d0f 0x1cf2375c7bb0dd5 0x1eec3bb47238f76) (w 0x1a8e3d986a28e7b 0x1b42359c7b30d65 0x1ecc36b46d18f66 0x1c9e3d987268daf)) (q (w 0x1a39bc7b30e6d 0x1e5413140078f2a 0x1bbe3ca86ee84c7 0x1a3a363c7650d8d) (w 0x1d9439a468f8eca 0x1b6e38a86da8e6b 0x62366c7150d99 0xf8c00c442b8856))) (q (q (w 0xf7e1ef801887c7 0x6238ac8210031 0xf5400c47659176 0xf861f0801887ab) (w 0x621f2c3e50031 0x10c400c4425884a 0x1dc642780188863 0x623bbc8a90031)) (q (w 0x231c00c47799126 0x1e5645f80188ef7 0x623d1c8ad0031 0x22d400c47ab90fe) (w 0x1ebe3fd80188f5b 0x623d8c8b10031 0x5c219401990ce 0x3e0078432802f)))) (q (q (q (w 0x352009c0130865 0x75438a40d583c6 0x1c5641c87648867 0xf921eac82307a9) (w 0x77439d43e583ca 0x15160ee85448e77 0x1cda391c1dd0e45 0x20443b8473783ba)) (q (w 0x1dc641387768ecb 0x1dea3bbc81d0ef1 0x20f43ca4779908a 0x1e5641587a28ef7) (w 0x1eb23d1c8190f55 0x1fbc3d747ab9066 0x1ebe41787b08f5b 0xd1200cc8150031))) (q (q (w 0x15cc5a147b19552 0xbf417d8a188f67 0x4c00b88c28f6b 0xf7a3dbc8ff001e) (w 0x230a3dcc121022e 0x15a23ddc121022e 0x1c3c19a47bd844e 0xbc615282f08f87)) (q (w 0x1f360fc8307064d 0x21ba3fdcb890681 0xfec345482187f2 0x20ce25f84c3094a) (w 0x7de18181f7064d 0x196432d827f173d 0x20f61d483d1079a 0xc621d3c3a707a1)))))) (q (q (q (q (q (w 0x6a453c484f939a 0x128424f8a1690cf 0x224e240841e90ff 0x22a60a38b05096d) (w 0xc6a456cac9083d 0x22c64da897713b6 0x286237eca970df9 0x196245ac20b0422)) (q (w 0xb5c13648bb8c3e 0x40c34548bf85c2 0x11e423f8420918f 0x14c44cc85dc91ff) (w 0x276e1828b6c939b 0x285e0a283310491 0x175254bc2c9078d 0x90a554c5770af2))) (q (q (w 0x2942564c1d903ae 0x1e9a528c621094e 0x4a406c4b438d8a 0x59c1838b5d8952) (w 0x1b1450b4b9f81ea 0x1e342c74a178dce 0xc0419a4bb18e6a 0x12ba5dac1031767)) (q (w 0x25f44e64bb789f6 0xf1438e871f0f42 0x2eee04f819e9773 0x2ef633283a91175) (w 0x1f6235ac0070d69 0x83c2ad4bbf836a 0x2f0e22786469783 0xcda5e2c08b017d)))) (q (q (q (w 0x161c2e94bc7841a 0xea41e74bc99312 0x11fe23f85309797 0x14c2463c107118d) (w 0x18cc4804bcd8a06 0xf225e7c5770afa 0x98c3894bd1874a 0x18c25e9c34b0732)) (q (w 0x186c31a4bd58afa 0x4a409788c297af 0xf6c1eb84ae97b3 0x2f762fe833297b7) (w 0x2f2a5efc1b71795 0x1ab437a4bcb8cde 0x2f8618183248deb 0x22ea5f1c6611425))) (q (q (w 0x17ec2ad4be5876a 0x2f562bb8bd497cf 0x2f5a5f4c2730c71 0x1ad40774beb86d2) (w 0x1ad6023855a81df 0x2fb603480e5028d 0x2fbe22e84610aad 0x1bda35ac0450d69)) (q (w 0x16cc32d46f78d16 0x2fce1b283c297e3 0x10725fac0750839 0x30c0774bf788ea) (w 0x2fe601c83de81df 0x91a030c0611639 0x3142594b1d8046 0x9d45f440c581be))))) (q (q (q (q (w 0x19742d9868097d3 0x1b8c1244bfb8cb2 0x51c584824a97fb 0x2fe60ef8bf897ff) (w 0x300608083f309a1 0xe2e1c585991311 0x1666052848d0175 0x10ee21b843b1235)) (q (w 0x6dc5d282e3079d 0x1bc2171c66f0752 0x107a15dc2bb0582 0x1c4c1cd42c1941a) (w 0xf145008248941b 0x283e50785309403 0x51a601c49f095d 0x143c3db4c05963e))) (q (q (w 0x188c3244c078a2a 0x1b04576841e9813 0x30361d4865a9817 0x2ea607c6210f6d) (w 0x110c05d4c118116 0x305631186449827 0x22ec50982b3175d 0x12a4269438b8716)) (q (w 0x30661f3841a982f 0x16cc32a86010acd 0x18042b24c1b8cce 0x16cc0b68c1d8caa) (w 0x1e1260dc6671836 0xedc5d24c1f8e1e 0x308e1c48a3d1843 0x25d25dbc49f176d)))) (q (q (q (w 0x197c4c44c258262 0x9245848144984f 0x30a6235865c9613 0xc9a615c5030a59) (w 0xfcc2694c2d8c0a 0x24442974c2f8202 0x181c2b44c31828e 0x140c4474c3389a6)) (q (w 0xb06160852a986b 0x30de38b89290669 0xdc42c58a63078d 0x30e6182832894c7) (w 0x15a42b282af0465 0x2bee35f8afa9877 0x280261ec6e10491 0x25e42594c3f841e))) (q (q (w 0xacc2e34c418a5a 0x311645d8a131887 0xf8a5e1cbc3184d 0xc0c6124c478952) (w 0x9b41d786569893 0x312e17282d914fe 0x195a626c0910311 0x2d2627c5bb076e)) (q (w 0x312c2f74c51813e 0x5e60bc80b68bdf 0x11d420b845d0a5d 0x314e1f984ca9897) (w 0xcca37ac6f5059d 0xcda62ac397042a 0x1a3c4638c57842e 0x1dda62cc6f10dda))))))))) (q (q (q (q (q (q (q (q (w 0x2f405f809f0116 0xf641eb841698b7 0x317e10f833e98bb 0x17cc32e85a70ab1) (w 0x15941d6856698c3 0x318e1b78632875b 0x9b432d82a9079d 0x16163138585123a)) (q (w 0x14aa632c4d90c25 0x19a43094c678902 0x24741bf8adc98d3 0x46c3b2437f8ce2) (w 0x12ac3064add822a 0x31b6092815a98d7 0x184a5bcc04d16f1 0x17d425f4c6f8cd6))) (q (q (w 0x14b44b184be98e3 0x31d62cf864498e7 0x133a63bc07f02c1 0x2b42267c12513b2) (w 0x1cd263cc2cd090e 0x12a42664c7b8b52 0x6ec08d815e98fb 0xfdc2ab4c7f80f2)) (q (w 0x2b3c2984c818b52 0x12c0b04acf8bb6 0x47c0ad4c8382b6 0x321e5c0854c990b) (w 0x1972534ca690c71 0x23c05f4c89926a 0x32364cd855c9917 0x242a644c6051911)))) (q (q (q (w 0x7fc2a54b37966e 0x5b42b34c8f8b2a 0xedc32c4c918aca 0x32562a3854a9927) (w 0x55a64bc6670c21 0x152264cc0f700fe 0xf9c2c38c9b8a8e 0x2e2e1598b8a993b)) (q (w 0x327e093812d0ec9 0x28fa650c0f50ec9 0x2e744894ca38462 0x15c11a4b9d8606) (w 0xddc45f8a90994b 0x32a62a38c90994f 0x288a655c9710ab5 0xaa45714a23994e))) (q (q (w 0x6dc1d483cd0cb6 0x3f41ba4ca79522 0x70445f83c8995b 0x32c63358658995f) (w 0x257e49189d712bd 0x2b12659c7290839 0x3f46504cb58712 0x14642518c729943)) (q (w 0x24c431c4cb789fa 0x1414498c58914f2 0x2fa65f483c69973 0x13a42594cbb86e2) (w 0x76c19944e989ce 0x42c2604cbd83b2 0x33062a3860c997f 0x27fa661c2f90635))))) (q (q (q (q (w 0x140c5ed4cc58106 0x331e1c3864697b7 0x14f2664c1a90281 0x169c6544ccb8cd2) (w 0xf6c1ec8cbe999b 0x33464dd831a999f 0x67a669c5bb0cb5 0x14fa66ac65b056a)) (q (w 0x2ac0cf4cd7892a 0x336e0fc832a99b3 0x29aa66ec5b30ca9 0xf642604a6b8f52) (w 0x187c49e4cdf87b6 0x338e2dc865a99c3 0x22b2672c469033d 0x6f40ad4ce78906))) (q (q (w 0x331e3328cc699d3 0x167c30f83850c89 0x33ae36881ec870b 0x1d624efc61f13bd) (w 0x167432447c38f86 0x29642cf8c2699db 0x208c0b48c9304da 0x33be30f865f1172)) (q (w 0x6ac0c4808b0fb5 0x187c6274cf18346 0x33d626c8c8499e7 0x262a677ccef1181) (w 0x6f41e6498b8a26 0x33e60d1818899ef 0x33ee0dd808502ad 0xea67ec65f1175)))) (q (q (q (w 0x19ac3084cff8406 0x199c53c88bc9a03 0x340c0d488909a07 0x34163088d038cd6) (w 0x2f6c3fc89770ed2 0x341e28184cd09b2 0x22f4459856d0aad 0x196c2d385b90b7e)) (q (w 0x13643fc81911a06 0x275c28183dd07b2 0x2f6c4bb87690e86 0x231445788c11a0e) (w 0x196a684c8a719de 0x251c3fc8d030322 0x25dc3b488c10a06 0x33bc46288af17b6))) (q (q (w 0x3424265846b114e 0x231445388af1a0e 0x340a683c8c119de 0x2f6c32c89770ed2) (w 0x140c46087f90322 0x22bc67788c5114e 0x342e61b83c29a13 0x47c6844d0d86de)) (q (w 0x3172684cd070c06 0x12042b6874915da 0x22cc33388bd17b6 0x343e23584031276) (w 0x22f443383a91121 0x340c49d86590b72 0x2f6c3fc89770ed2 0x140c68784d109b2)))))) (q (q (q (q (q (w 0x23046838d090c06 0x33bc46288a7115e 0xe446784d039156 0x113c2d080350406) (w 0x19ac2a4854d1122 0xfbc266860f0c0e 0x136468287f899e3 0x14c44bb876919e2)) (q (w 0x25dc3b485030902 0x9b2678c8c517b6 0x15443008201189e 0x208c1f785930a92) (w 0x25a2683c6671172 0x22f24b4c8b91046 0x22bc0b48cf11a0e 0x59c1ea800f114e))) (q (q (w 0x22fc1e74cf19172 0x22443ed866b0706 0x120429881a9034e 0x22e44118d07117a) (w 0x185c54f85849a0f 0x6a4448866b1962 0x231441184810a62 0x22f433389688b0b)) (q (w 0x3c0b48d070b0a 0x62c0c883d50ff2 0x22e467880d1023e 0x25dc3b488ab0a06) (w 0x22bc5ed89cf0f92 0xf12068c8a7118a 0x340c068418b858e 0x34667788c102d6)))) (q (q (q (w 0x15b41eacc971179 0x25a62558cc08b0b 0x179432680cb01aa 0x151c654861102ae) (w 0x106442681a300be 0x22f424085730a62 0x22e42c288b31836 0x12e4281816b07ae)) (q (w 0x25dc3b4874915da 0x23041ec8cdf0202 0x1d0c4918ccf0ff2 0x33bc46288af17b6) (w 0x32e43e80d1114e 0x22cc068c5a70aad 0x1f6c3338c1b0bde 0x11cc2408483117a))) (q (q (w 0x275c57680cb18ba 0x229c5ed87430e92 0x22e441183d9115e 0x33bc46288c107ba) (w 0x17be17c873e8197 0x18422ffc7570bfd 0x2304065873f8cd2 0x1f6e0e185408197)) (q (w 0x21f626580590999 0x1a7a54fc5110a79 0x134234fc3d707b2 0x31760978c1b880a) (w 0x3412667c36f1241 0x2f6c4bb87690a06 0x185426a88a7115e 0x2312677cb4d0ff2))))) (q (q (q (q (w 0x340e6778cf193a6 0x134a682c9b707e1 0x19e43074d07825e 0x16442a5467989aa) (w 0x343e2d082049a13 0xeb2688c1b90a79 0x13d42554d138c02 0x32a43268cc109eb)) (q (w 0xc4406a86110022 0x255a681c0cb1a06 0x15cc02f884d0452 0xf5c1ec84170832) (w 0x34565ed88a692af 0x255c3958d1792ee 0x197c45e88c50902 0x184468188650cce))) (q (q (w 0x19a445740cb8196 0x22ba065c6110196 0x72c0b049578e7e 0x346603881449a07) (w 0x310e32a8c430cb1 0x25dc32f8d151189 0x15b424084170e56 0x199c45e83d707b2)) (q (w 0x32c45989570c22 0xe4c04d819e8197 0x345620284d292af 0x55a68dc60310f9) (w 0x32c4604d1d8236 0x30562c88c148197 0x306a68fc2a50bd9 0xa342d24c1b8246)))) (q (q (q (w 0x348e2a3854c9a43 0x196a668ccd10969 0xdc45424d2588ce 0x14440dc853a950b) (w 0xb3424285da9a4f 0x34ae0dc85409a53 0x13da696c28b0b49 0x6e466544f78a1a)) (q (w 0x34be505871a9997 0x176a698c73f1181 0xdbc18c4d338592 0x66c3288ca89a6b) (w 0x14c42b681a31166 0x25dc5768769082e 0xf642818bdb0e92 0x197c46280cb07ae))) (q (q (w 0x34c445784810c22 0x32e66f8101114e 0x23140658d170ea1 0x184469888af0cbe) (w 0x32c67788aa8197 0x337e07c815a8197 0xfc432080370655 0x7e42a6854b14aa)) (q (w 0x32c32f88c48c83 0x2fa065c3d50c22 0x2dca677c4930122 0x17a268bc61f071a) (w 0x33ca698c5f108ce 0x207c37a4cf38cc2 0x19841c546f5916e 0x16f62de85e88717))))))) (q (q (q (q (q (q (w 0x132a45bc1b30335 0x32c4604d378816 0x34e625384cc8197 0x230269dc22704a9) (w 0x72c0ad4d3d8c2a 0x350608e80ca9a7f 0x22e44118b890f61 0xa1c2a64d438196)) (q (w 0x151c6a08c9b1a86 0x351606d81569a87 0x187c2c886610c85 0x19742ef85489a8f) (w 0x25d430286090cb2 0x156a6a4c0cb076a 0x1ca44eb8973040e 0x16146a488bd0d3e))) (q (q (w 0x22cc46084db115e 0xf6469e8d411a86 0xd0a6a0c0cb07ba 0x13c2674d43844e) (w 0x2f6c67844cf809a 0x22f434f872b12ee 0x22ba34fc8a7192e 0x213234fc69f0e72)) (q (w 0x177c45e85731a76 0x32c01780390a96 0xacc1364bdb8a8e 0x7d41a183450612) (w 0x32c45c8823044e 0x21342b983d49173 0xfc4225854b1172 0x151c3088bdb0f72)))) (q (q (q (w 0x22bc2c288b31952 0x208c34f8d3d09b6 0xc9a1eacd410196 0x23022c2c1f901e6) (w 0xa1410243d587aa 0x208e0fc8a3a8d3f 0x24e2459c36f0785 0x250419b48b981ce)) (q (w 0x3c00b87709283 0x276a468c8d10026 0x29fc51e89db875e 0x2f6e17282d904da) (w 0x13442668407188d 0x3c407b8770988f 0xe540618a1899e3 0x28661998c55066e))) (q (q (w 0x34f60fc83050645 0x8124cac2d11329 0xa6c10c4d418072 0x1ef210cc5570ab6) (w 0x15b46404d498a8e 0x19c40e2883c9903 0x9b452c8c08907b 0x38407486909813)) (q (w 0xedc32f86589a97 0x140c5664d4d8c3e 0x4c00b87ac9a9f 0x9b23d6c807001e) (w 0x4741a2480786a6 0x1ed63da831a9aa3 0x134a6a9c11b135d 0x355e0568d558806))))) (q (q (q (q (w 0x13426acc4dd02b5 0x153a6adc12509ae 0x2f1c0f64d5d8b42 0x1bb434786d1021e) (w 0x9e431c4d5f8de2 0xad423785c69ac3 0xdcc6b083189ac7 0xe426b0c92f136a)) (q (w 0x3aa135c26504d6 0x146c37486b11a6a 0x12bc295861907d2 0x140c24087750966) (w 0x19ac421883b1036 0x25dc4be865f0cce 0x1c1c386870f136a 0x75c002800103b6))) (q (q (w 0x127441a881f03ba 0x75c0ed8d348003 0x1f44042880e800b 0x1c121c8c2cd0592) (w 0x2143e8470581b6 0x904298880f0356 0x1bfc38086e312fa 0x207e02f81d703b2)) (q (w 0x1f404187cd0865 0x20c466685da906b 0x15cc37383f90f4e 0x20d44078241151a) (w 0x140c40f80051026 0x136441488250902 0x76402f83910e0a 0x36c335881b03ae)))) (q (q (q (w 0x197c42186671076 0x203c2b98ac88e0b 0x141b2881319b6 0x1c843738703078e) (w 0x120428185310ee6 0x206c0ab88250346 0x71c0ab40058cd6 0x1c1400282cd0fa2)) (q (w 0x199c32f883b1086 0x1606d866b1036 0x1441684db1a7d 0x1b8c120400581b6) (w 0xcdc041870b101e 0x47408a88170866 0x4040eb81db03b2 0x20ea120c04b00be))) (q (q (w 0x206c12083910cce 0x441242418cd6 0x76c0ec8337026e 0x20b426d8d028003) (w 0x47c40b88290002 0x141208101023a 0x208c407400181b6 0xc940648432800b)) (q (w 0xb242b0424195a6 0x1c160ff89ca8723 0x32409680fd0865 0x263e4c7855a903f) (w 0x9b4069835714c1 0x80c2a3822d0866 0xe4c4188b9d067e 0x1c7c12383c30ae2)))))) (q (q (q (q (q (w 0x51436086c30dc6 0x20dc0ea81d900ea 0x20b40d48ae703ae 0xc0c19283650e7e) (w 0x14080881f1476 0x12045074005903e 0x141c0881a8867 0xd8418180570482)) (q (w 0x206c181883703aa 0xf9c2a84005800a 0x20dc0ea8a3c8483 0x1c121b0c005171a) (w 0xd84191883703aa 0x144898b8d0606 0x7641fc855a800b 0x2eac3f641d583ba))) (q (q (w 0x4cc4d04005800a 0x16002883e86c3 0x51a382c22d1681 0x133c0af481f80de) (w 0x272e1648ac8899f 0xfc2569c60b064d 0x42c19b4b418406 0x2a0e54184be999b)) (q (w 0x14c2681c1ff1601 0x275c0ea4d358346 0x3596308883e9a7f 0x359e6b2865f107d) (w 0xb245648a290bb5 0x1b8c4814a298902 0x35a624085da9593 0x35ae64b8a291075)))) (q (q (q (w 0x20c46b6c5871929 0x275c3d085590ba6 0x120443387670eda 0x7640fc88250a06) (w 0x35be6b3884303ba 0x35bc6b8cc971075 0x35ac4078b4d0fda 0x35be22583f09ad7)) (q (w 0x152c2a68d73805e 0x20c40fc85470bca 0x20ec2b9856d101e 0x359c41b86110cce) (w 0x134a6b5cd6b1aeb 0xfcc6bbc65d0c06 0x20c41c981010ab6 0x275c6548cbd066e))) (q (q (w 0x219c3b987670e1e 0x136441287ed0a06 0x7740ed81d90c2a 0x359c4218005102e) (w 0x35c46b585a71aea 0x32f626a8c6883bb 0x77665e81dd1059 0x7746b5cd011035)) (q (w 0x36c1f38c8683bb 0x3332643c4b3095e 0x17920ecc1db03b2 0x6ac2a387d1010a) (w 0x12040ea85311062 0x19ac40d81d90fda 0x1c3c4eb87690c22 0x321c3a6874312ee))))) (q (q (q (q (w 0x205c41b8503093a 0x210c0ee8829000a 0x7e439f882d1ace 0x18445c085e483ab) (w 0x33240a280db00be 0x7640d4870d0d86 0x20b40fc8d67106e 0x774414810b0e7e)) (q (w 0x2092002c005102e 0x28a440d41d583aa 0x20b40ea880f1a02 0x34fc36e41d98e7e) (w 0x203c680881b1396 0x7560ee882903aa 0x169c0ea8ca91061 0x75639f882d03b2))) (q (q (w 0x17943f681531069 0x184400285470c2a 0x15cc2b6880f1062 0x206c0ea8d67106e) (w 0x19ec30840059a02 0x160028d7083ab 0x25120ecc1b302ad 0x1441f41dd8a06)) (q (w 0x19ee2418530800b 0x152c2a6844b0b35 0x203e2358a708fa3 0x1f40ab48178ace) (w 0x169c2e948318242 0x20de51a86dc906b 0x2d224e5c5b30759 0x1440981d703b6)))) (q (q (q (w 0x2d26680883e9453 0x20b428180011451 0x14409836f09b6 0x35944128b491036) (w 0x206e41f8615107e 0x12cc281873f1059 0x39c24e8701139e 0x204c58c80051026)) (q (w 0x209440d87ed000a 0x19dc49e481b907e 0x28a6280847e927b 0x1fb25a4c66116e5) (w 0x76c58c831d0002 0x6002881303ae 0x75e40d8d671085 0x2db20edc9d31085))) (q (q (w 0xf9c64d481b8612 0x1458c88129087 0x204e3358c64800b 0x76a58cc5030df9) (w 0x20b43f688670a06 0x20a430a84d509b2 0x209464b883b03ae 0x76e6b5870112fa)) (q (w 0x60ed80011049 0x160ed80051049 0x40eb8c651051 0x190a000c0050fda) (w 0xe41f840058a2a 0x152c2a4851503af 0x76e5b986010c96 0x1fe2000c001107d)))))))) (q (q (q (q (q (q (q (w 0xf742a243d587aa 0x1cde1ee87368a8b 0x1c8a39dc3dd0e75 0x114c69043dd87ba) (w 0xe1633283848e47 0x2f0a3f6c6611a2d 0x15dc5d847f98c3e 0x20a61628a62904b)) (q (w 0xbd2416c1b518b5 0x1612179c2f304ca 0x197c3fc42f5860e 0x10ee283843a8b0b) (w 0x1fe627d85010841 0x284a41dcacb095d 0x19b466b483f8cc6 0x2db617285f094c7))) (q (q (w 0xcda4ddc9bb0641 0x143c4d54bb1841e 0x16440ed49ab8c42 0x2f0e3398d1683b7) (w 0x192a339c67303b5 0x248c4a04c5b8896 0x11240eb49419252 0x3336270853c990f)) (q (w 0x245a66bc3b50cb1 0x256249fc141127e 0x1bd437b4d178216 0x155a167c001059e) (w 0x42c0a1455787f2 0x1bde30f860c8deb 0x348603e822504a9 0x1d8637587610a39)))) (q (q (q (w 0x134a69fc3f90981 0xc0419b4d65894e 0x12ba6b5c10d1acf 0x24bc4bb8507154a) (w 0x35c614d85b0954b 0x434186b101d5 0x29d422c841c9aeb 0x9c40f74d7987ea)) (q (w 0x35f636781ee9af7 0x183263bc0fb18ed 0x170432e4d7f8c9a 0x46c08a87ae9b03) (w 0x16062c08ac69b07 0x197c5094ac78ad6 0x14ac4b189169b0b 0x43c6ba49638a06))) (q (q (w 0x14fa6c3c10b021a 0x176a6c4c48f0a22 0x1962149c2930536 0x9d44124d8b8752) (w 0x18d26c6c5d30bb6 0xedc4fe4d8f86e2 0x30de61b83c093fb 0x60c1588289100d)) (q (w 0xa260cd829d0302 0xcd419980450225 0x12c02784d08563 0x247e17d891e900f) (w 0x3646248848b001d 0x22d26c9c66317c9 0x434148b58002 0x1e00080068d07))))) (q (q (q (q (w 0x21fa343c0010d0d 0x4348487f8002 0x1a2e000868a8d23 0x1bc2347c0010d1d) (w 0x437946f18002 0x1bb600086ec8de7 0x1aba356c0010d59 0x413146af8002)) (q (w 0x20ce000883284c7 0xaea4cec0011339 0x407742bb8002 0x2f4e0008bd281df) (w 0x3162463c001118d 0x450c4c598002 0x1ed600087b49433 0x357a6a5c0011a95))) (q (q (w 0x3c446140018002 0x1f411282569abf 0x232426c87fc9b2b 0x3c407b88c29b2f) (w 0x1a3c36c821a9b33 0x366e34786f08db3 0x29da6cec3fd0ab5 0x89c2b34d9f81ce)) (q (w 0x120c3f54da18a8e 0x36966a584209b47 0x188c1a1821f04d9 0x1a3c3694da78c0a) (w 0x13ec6204da983da 0x42c49f4dab8a32 0x3c00987ae9b5b 0x1082475c8eb002e)))) (q (q (q (w 0xfd420b4daf8d22 0x17ec2ac4db188ea 0x1c3c6d9c9d7066e 0x316e2248c5a9b6b) (w 0x36de146828b0311 0x56255bc1e1156d 0xd026dcc123100e 0x14226ddc60b024a)) (q (w 0x13426dec6e90eb6 0x36a26dfcc470816 0x370618c831b0046 0x1cea6e1c2010aa1) (w 0x37161fc83fb1a96 0x2832088c6870221 0x101c2b44a0d84c6 0x30c6ba4dc78452))) (q (q (w 0x146c28c890e9b93 0xd0410f8a149b97 0x3ec1ba4a15868a 0x373e5c4865c9b9b) (w 0x374622784450a75 0x5826e9c3e91b5d 0x37561f8802f006e 0x2d426ebc3f10a9d)) (q (w 0x42c19a4b51840e 0x75c2a54dd985f2 0x15fc214854903af 0x13c53844298b06) (w 0x160e39b890e8aff 0x15aa39bc4071a0d 0x4941a14d0794e2 0x37761078a569bb7)))))) (q (q (q (q (q (w 0x50a6efc3f10aa1 0x162c4ce4de181ce 0x37962fd85569bc7 0x329619f8ca50681) (w 0x25026f3c3f9082d 0x1bc12449418216 0x5e60bc853e9bd3 0x32fa6f5c03707e1)) (q (w 0x15226f6c3370bfa 0x55a6a0c54b1a82 0x43425f4def81ee 0x16402a8b529be3) (w 0x15c0298b529be7 0x37de07c81569beb 0x55a6fcc9d90999 0x260c1e04dfb823e))) (q (q (w 0x37f62818aa29307 0x28060d480751401 0x2d9a59bc3f9166d 0xf125b3c401021e) (w 0x45467d4dff8352 0x5c414e4e0181e2 0x27c08d80b702ae 0x186427f86309c07)) (q (w 0x2f9e5f383329c0b 0x1342703c70f13ae 0x1d41254e09823e 0x248c4eb8b369c17) (w 0x38363798798966f 0xf1a707c5ab1339 0x248c69f4317862e 0x384e07388b09c23)))) (q (q (q (w 0x311a602cc05078d 0x6fc70ac11f16be 0x38665a28a789c2f 0x316270dc0550815) (w 0x40c0a04c5981ba 0x387e17d83189c3b 0x300a710c02501dd 0x1ab43c44c0389fe)) (q (w 0x389606f81429c47 0x1a2a713c075083d 0xf02714c6ed041a 0x13f447f4e2b8592) (w 0x1a42296c52d0a5e 0x18ca716c1050212 0x29c2717c61b06d6 0xb141e04e3180b2))) (q (q (w 0x23fc2974e3386e2 0x176c13a85d29c6b 0x38e60d488b29c6f 0x142e377875f0a15) (w 0x14c2377c3a307a1 0x118428f475f8a02 0x10c0208dec9c77 0x117420b4ded8216)) (q (w 0xbdc1ba4e3d88b2 0x354e03c8d529c7f 0x3562720c3970001 0x17cc2ac4e4381f2) (w 0x391e1078b369c8b 0x1a2a6f7c0831bdd 0x33ac3764e49821e 0x2d9e10b8b6699d7))))) (q (q (q (q (w 0xc62725c525078d 0x1c0c1e08a570476 0x1ae211dc7210e1e 0xfc2003c2b1000e) (w 0xc2c59f42b1805e 0x2cfe1f584b68d73 0x62a726c27b0bb9 0x3a4345418b8356)) (q (w 0x118422c85da9c9f 0x3946087869088b3 0x196a729c6631175 0x174c47d4e558cda) (w 0x396616482489caf 0x92230ec61d0f51 0x50a123c2471af6 0x127425a84c1081e))) (q (q (w 0x396e69284989af7 0x15dc2be8c631139 0xb8c1c18ba49cbb 0x277e33189de85c7) (w 0x2e962e083b71649 0x36ba4e3c0f9138d 0x331a72fc3eb07ea 0x8c42b44cc78c3e)) (q (w 0xe840f0826c9cc3 0x10a41a08343073a 0xe8600e8b1c873b 0x2c7600e80230495) (w 0x1ea2531c1cf14c5 0xc82731c57d0af6 0x92a732c1e906da 0xf540884e6784ea)))) (q (q (q (w 0x37261ea8dc88223 0x175a734c09f00b9 0xa6e15e82490536 0x160a735c5b31741) (w 0x18722c1c3f507f2 0x160e1fa85830e6a 0x187616182bd0dd9 0x39b628384ff121d)) (q (w 0x44270fc36b1c3d 0x15542e940c38186 0x108436d821c8223 0x90a10ec3f507f2) (w 0xd443d446db8c3a 0x14c11a43518666 0x18142dd85b3068e 0x397a737c6590cb6))) (q (q (w 0x1972738c3e907f6 0x67a739c19f08de 0x39be08e83b51cde 0x1a7a73ac43f0bb9) (w 0x39d4210469f8062 0x18144f94e7591fe 0xcfa73bc11d1b16 0x130273cc1e303c2)) (q (w 0x16cc2b34e7b821a 0xe9432c4e7d8a8e 0xfec032841a9cff 0x3a0e107855c9d03) (w 0x1de24e6c3651399 0x170441f4e858242 0x2ece0868bb29d0f 0x10a40e9837f0799))))))) (q (q (q (q (q (q (w 0x3a262cf820486ff 0x2472745c2c90bb9 0x10a4136491d8852 0x1ec621487b084db) (w 0x2a421d5c4290755 0x10a42f24a918852 0x29662148a588bcb 0x288251ec4291479)) (q (w 0x10a45714a218852 0x2eb62148bac95c7 0x2e221afc42906bd 0x10a45124b898852) (w 0x2ebe2148bae944b 0x1fea5cac4291729 0x10a400747fb8852 0x27c621489f0801f))) (q (q (w 0x4a45fc429117d 0x10a400b40138852 0xe2e214838a802f 0x32ba611c4291845) (w 0x10a45114caf8852 0x329e2148ca69447 0x2f6a4cac4291329 0x10a46044bdb8852)) (q (w 0x36462148d909813 0x2852144c4290511 0x10a46e74a158852 0x2ade2148ab69b9f) (w 0x1ea2214c4291b4d 0xbfc1a84da785fe 0x35d61ea8d7486a3 0x1cf43d44e8d804a)))) (q (q (q (w 0x2f5448043dd87ba 0x1ea613c81ee8e7b 0x1de2747c27b0b19 0x186c6d34e91822a) (w 0x3a4e00780189b4f 0x1e8a74ac3970de1 0x1de274bc00f002e 0x6dc5df4e99802e)) (q (w 0x265453f881a977f 0xea45e882d105b6 0x4c7494bd1836e 0xb6c48e4e93802e) (w 0x3a761e68e9b87a6 0x3a7e0fa85950a95 0x1542750cd611b81 0x2852751c1f50b2a))) (q (q (w 0x3a9608e8a15876a 0xed44ba86050cb1 0x32240cf4ea7823a 0x4741da897519f6) (w 0x26541e448319062 0x3c00b87649913 0x24744ca83d09d53 0x36c1c68cda87a3)) (q (w 0x313e6278bae9d57 0x2894669c3b719a5 0x3abe1db826c9d5b 0x1972758c59f1311) (w 0x267e3028305133e 0xea759c6b50431 0x6cc4184eb58116 0x3ade1b786389063))))) (q (q (q (q (w 0x3a6275cc5f70631 0xf0274cc00f0026 0x3aee18c8dc104e2 0x3af61b3836d0de1) (w 0x3afe40080e710d9 0x177275cceb90c69 0xfec2604ec1877e 0x78c0ef83269d87)) (q (w 0x3b1e6b1819e9d8b 0xedc66a4ec98cb6 0x31d663a8bae99ab 0x187c0df8cd5144a) (w 0x3ab45b94ecb8cc6 0x3b361db8d809d5b 0x16c2767c5a70cb5 0x10342ee85d3057e))) (q (q (w 0x2eba768c4c11a7e 0x43c7614ed399aa 0x3b5652c89609d87 0x348a76bc1f91559) (w 0x2e2462f4ed983f2 0x3b6e080897498bf 0x3a741bb838307a1 0xb4c05a43838ce2)) (q (w 0x6040c4818f14b2 0x137466243d18116 0x3b7e05180b49dbb 0x269a770c6631da9) (w 0x3dc3d749a78242 0xb7c1364ee381e2 0x5a41364ee585aa 0x29640c48183011e)))) (q (q (q (w 0x2d4e6b18b529dcf 0x7b21c1c1b90705 0x5a46444ee98d9e 0x390e0d98e429913) (w 0x264a556c1f11559 0x59c1444eeb8146 0x3a16742888e9ddb 0x1922777ccd51dc1)) (q (w 0x93a778c59f071e 0x144c7774ef38096 0x350e1858d429ddf 0x3bba743ce871dc1) (w 0xe5c52b4ef58cc6 0x3a1a77bc5b11ae2 0x4c7544e878a26 0x3a5e0098e969d53))) (q (q (w 0x9e013836d1b51 0x86a6d4c5ab0bb5 0x35ac5d98ef9852e 0x674028819a9df7) (w 0x3bfe1b1826c9dfb 0x3bb268ec07d1a39 0x43469f4eed822a 0x33de74d8cf69e03)) (q (w 0x1a426e9c3eb1ba5 0x3bb274dc0df01ca 0x36c0ec4f03802a 0x3c16244853e83b3) (w 0x2a741364f078cee 0x2b8c6444f099712 0x3c2e3458e6c9913 0x12d425780e101d2)))))) (q (q (q (q (q (w 0x3c3e143826c9e1b 0x3562788c27703d9 0x28ec40a4f138366 0x317c51e4a3b83be) (w 0x230a62fc32515ce 0x15a278ac12d024e 0xc0c62f4817902e 0x25c64b88d3e98bf)) (q (w 0x208c78bc73f10ed 0x1544391803a9047 0x21dc4188a469e33 0x208e51d8c5f1046) (w 0x1eec5ca483181b6 0x2e2451e8aac9477 0x28f410f833f0762 0x39e2556ced70606))) (q (q (w 0x672556caad076a 0x197c4b04c5f9ac6 0x1cfc0a584de92c3 0x197c5f24e798c2a) (w 0x21dc25c8e789daf 0x137a411c823155a 0x208c4b94e798e7e 0x17cc2a18a949e37)) (q (w 0x12cc3a189d70ab6 0x21b432f88790a06 0x208439f81f50c22 0x28544378877093a) (w 0x208c78d8207044e 0x208e55688151062 0x4d2418c1f51601 0x46c4614aad8096)))) (q (q (q (w 0x16dc2b34f1b822a 0x3c7e28687b69e3b 0x150429e8d890912 0x122c24887b69e43) (w 0x9b453f89da9e47 0x19ee0d5867a93b7 0x276a655ccab197d 0x6dc1e482db05a2)) (q (w 0x3952792c3810752 0xb5412882af0556 0x230a72ac841147a 0x3d412c8251009a) (w 0x34f419589151dca 0x39560fc88411caa 0x20c15782a9049d 0x34741db88c30cba))) (q (q (w 0xcac1938a3d0c0a 0x210417a81cb01f2 0x2ab41274f2783f2 0x358c15782a9033e) (w 0xc9c3028ecd0cba 0x1f361db81f90f9a 0x3f40b98efd1185 0x6e41db87cd01ea)) (q (w 0x1f3625c8841147a 0x1d5c6bd4aad91de 0x1c344bb86c31dfb 0x154c10d4f298e0e) (w 0x1bb422b86d70b8e 0x3cae4ed826f133a 0x29c1548ef3033d 0x81c0dc865d1e56))))) (q (q (q (q (w 0xcdc1c98395072e 0x230c01e8f29066a 0x36c07a82f70c0a 0x2ab41958323122a) (w 0x13fc72a8f271016 0x223406582390a0e 0x245647781f91082 0x116430c85890ec1)) (q (w 0xefc1de86350c72 0x273c19a87a10f92 0x12cc58b8f290e92 0xc8c06d82f715be) (w 0x395448287cd0656 0x127448a8f271016 0x23bc0fc888d0196 0x55c04188c28f9b))) (q (q (w 0xbd407c89159a3a 0x404085880b037e 0x1f3644688ef0f9a 0x6cc556cedd1e35) (w 0x395629084b91c86 0xedc4cf86810cb1 0xc9c51e83890c0a 0x6a458b80db0656)) (q (w 0x210424e8e551016 0x14841dc862b03f2 0x390c4054e558a06 0x148472a81010216) (w 0x208c25c888d0f9a 0x228c4208f248f9b 0x3ca419a47cd8f9a 0xcd417b83229c87)))) (q (q (q (w 0x277c4844e55871a 0x2d861c68b609dbb 0x2e3c6c64ef383f2 0x117429187a10726) (w 0x36b428086c11caa 0x2c5c6648f291616 0xcac48280db1b56 0x6a430f838d0fda)) (q (w 0x39564058909093a 0x3954792cbbd1145 0x32c76e88ef1de6 0x395648481f9111a) (w 0x202a76ecb0104d9 0x242472a810b1de6 0x1f36411888d0f9a 0x289469e8b7d1db9))) (q (q (w 0x34f612a82590546 0x1e8a72ac10d1ba5 0x17041d647a3822a 0x20c03e87789dbb) (w 0x152c22585a49e4f 0x3cb664b854d1e57 0x3cb2560cd4f1581 0x3e41958b810712)) (q (w 0x3cc60d58a0e9e5f 0x3cbe3e681f91e5d 0xcaa799cd6f0a95 0x372a79ac0f9147a) (w 0x146472a4f378d16 0x242c4868d3f082e 0x3ce624e8ec307f2 0x34f279dc7210f4d)))))))))) (q (q (q (q (q (q (w 0x3cba69ec1f913aa 0x35cc2a54ef39de6 0x151c76c86110bca 0xdc6b74d7383f2) (w 0x18526b7c54d0a96 0x3bcc3e684b91cf2 0x3bce57d89388f9b 0x2cd2797cded0289)) (q (w 0x2cd628d847907fe 0x226a79ec503162d 0x59c0ce4f3f8cd6 0x378e2c48de29e83) (w 0x5a7a1c1150031 0x378a7a2c50d0a22 0x169c6b485d3057e 0x2fac43785191952))) (q (q (w 0x1f246d88f390a56 0x248c57687a10ed2 0x1d0c3a48977139e 0x140c43b849d095e) (w 0xc03b4f478902 0x107429881ab01d6 0x2bb43b386a30d66 0x25643aa89231b96)) (q (w 0x140c24e8d3f12c6 0x1a2c6e5833a81d7 0x2084075810d021e 0x33e2075c50310de) (w 0x18e429880db06ca 0x25dc497897d128a 0x113c2e9879d0f4a 0x169c51085870e46)))) (q (q (q (w 0x3ac65485471936 0x3d1c1f383e907d6 0x21d4335848110c6 0x21b42818c970c22) (w 0x32c11c87f30e72 0x21dc43c882310c2 0x1f3478b40eb8f9a 0x12e40758137148a)) (q (w 0xf12075c7cd10ee 0x274c43b433b9e76 0x218a075c7cd01d6 0x5ac3db46a3870e) (w 0x177422d85d48d67 0x1f3657d814488b7 0x1972411c2bf0789 0x293c3db8afb8b8a))) (q (q (w 0xfec4924cf98c16 0x302c0a249259d86 0x3c5e1f88a209817 0x3b827a3caed0839) (w 0x34427a4c5130566 0x30845d74f4b8a26 0x3c7e2888f1e9843 0x31ba7a6c30504d9)) (q (w 0x379419a4f4f89be 0x1d643aa870f0f02 0x18c0a14de59a7e 0x3a4608d8e909ea3) (w 0x1fa27a9ce2d0841 0x358c5154f55834a 0x35440cf8341044e 0x28ae1da811d037e))))) (q (q (q (q (w 0x172c78680411619 0x12b420b841b08ee 0xfe41b78c630c6a 0x2bb43a8892f12ee) (w 0x172e24e8d3f0eaa 0x374a515c66d1455 0x17ec17e8b0d9902 0x1e040a1831b00c6)) (q (w 0x1d5436287031c26 0x23dc69f87590ea2 0x354607388c1093a 0x1647abc5bf14e1) (w 0x35447accd491b42 0x19727adc4b90202 0x6e47aec19f1ac6 0x354476d8605076a))) (q (q (w 0x19441a24d51920a 0x35446d0c2271b42 0x354633689051eb6 0x354276dc4590ec1) (w 0x28ac4058aa309fe 0x28ae075890906de 0x94e0fa8a4d04a5 0x3bb26a8c1671185)) (q (w 0x21040ad89150a6a 0x320478649158372 0x17cc10b89770f02 0x172c58887510eaa) (w 0xbe424e83f91a7e 0xfd41fd8dae9ddb 0x13fc12a82071622 0xbe4460849d0a0e)))) (q (q (q (w 0x2c327adc0eb01c2 0x17cc30c82170f02 0x172c7768b110eaa 0xbe424e83f91a7e) (w 0x26d475045cb81c2 0xfec776c707161b 0x9541038b11066e 0x8e424e80e11eb6)) (q (w 0x3ac17c836f1182 0x245c1fa87609eb7 0x13fc37c89230982 0x127437e831b0a0e) (w 0x20c0fd8f5a9ebf 0x39c074880b1e36 0xbe41b788c11ebe 0x202a7adc10101d6))) (q (q (w 0x245606d80e7122a 0x11843508d2900ed 0x374c3438a751af2 0x273c25a83eb1cbe) (w 0x397e4918aed0f42 0x1c04085810f021a 0x141c27f86f90dfe 0x245437e831b1ebe)) (q (w 0x127433689051eb6 0x23041b782f90a42 0x1d8a48ac23901d6 0x3b0c1fa851d0d16) (w 0x147624e84c1122e 0xcd418c8beb1c81 0x1c3c381892f1ac2 0xbe41b787590ea2)))))) (q (q (w 0x37142758a6a8ec7 0x1d8c26089170a3a 0x1c843818eba94d7 0x15a46f98f569b8b) (w 0xcd410383930ace 0x14743ac870f066e 0x151c53584b909fe 0x172c07080e911ee)) (w 0xdbc17c849d1ebe 0x28ec0eb1182 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456759799952514301659015063176339587286056964),(2,1153060609606910157),(3,51509329287318229683920247373133037572),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(19,1399649690384446239676136643772422),(48,10330424401798990340103),(97,1992356458997481521156),(98,12544200348019135275027),(99,130869245464505973024653331),(101,1491011),(104,13208945174268498165830),(106,100067639189659),(117,6235476935654773530676),(119,25389877416324768745963524),(136,911158025053409146512668680231),(182,1121523314164293729),(188,633893309866034219464864678024),(197,11806353092076256960529),(234,16712081601),(235,129757540352197),(236,84122706968597),(237,140754468872380),(238,12544348973408069525524),(246,1315075283132653572),(247,1315079681447600132),(251,824258248953725061),(254,12148121733),(258,810742502202318980),(268,7261830578286269596025549368918022),(269,10847144907794660253702),(270,17614096576439003012277370320161398790),(281,819750800968704134),(282,1035923583082487942),(283,1035927981531652230),(285,1072075721353374567144484126761),(288,15839035461),(291,732948758678933967724783665156),(297,1017908634884292744),(305,1806001728584532012),(308,77380144857956366622785709),(309,1135012671898681519),(310,102266259734690),(324,66496897544545099547066516),(329,13577312602188096593959),(332,1396146124410445839),(333,7464659628803211030386869069488136),(334,84672664223886),(344,13691822217),(349,14905446628855839596585),(352,31435650401719606072344584),(359,18610368442077862137924355328336510980),(369,1153054008711561378),(376,8855301951524280041616),(377,1080969475564830864),(378,99517144965267),(391,837769598330101906),(395,96716463884617087231197205),(413,1661864000788758560),(424,124833028297934009629335590),(431,105015844151461),(432,968374537145360519),(442,99517748904069),(447,633893309312758012337936605332),(449,123708011520162),(450,16980123821),(453,139104395632802),(456,34154552665511334017966100),(462,869295345343234198),(464,10920940888539839766533),(467,1153027619291521184),(469,824258248483979412),(470,136905171460322),(488,42041297915283468525867320578510225541),(490,548888),(494,1022657253986753191308578734130),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(502,1459212463857246212),(504,13691822212),(516,104465887019161),(517,126457663250566),(528,15053020595190753755202),(530,923326993851793540),(532,76473819180403598646591638),(533,932334193106534532),(535,37783433282889047305846804),(536,986377388634980484),(537,34155991763780351859884040),(541,14021056788617746849869),(556,13577312602189103489072),(557,13577312604388730724400),(561,126941269766614630185615374),(568,7674777877104563585159),(575,12987016787981905797152),(597,119861130453138),(600,12544200349122673803284),(610,19647332212727234408218646),(615,65289927183388373549236359),(628,1531276106215890964),(634,117661905412242),(635,1126023616599310490),(645,307041169819187842248950251586),(654,22655159999871851105035813561976542551503209422870),(655,32040039506532928642973762),(662,8276094665860639745236720700375072),(674,27112816739),(683,13208364209916567371863),(688,34153925476212827893211156),(703,117661570228361),(704,1076487317018214562),(705,562167075337483281328835478833487598272562),(706,139104932700348),(710,1639371844329504812),(711,1639378441399271468),(716,8892262985418631422092),(717,9298240007366002417800),(722,1135039063399170220),(727,1648379043718479918),(728,1648378493358686254),(734,9445818463005751771311),(739,1080995317645164718),(741,11419241678048401656400513373563588393555286212629),(754,9482761485249768923272),(755,1153054011731607725),(759,15385134050509878386741),(767,1544801748974714930),(782,14610330271413866733609),(788,1017933926738911410),(797,2548009),(800,1157564207623217321),(807,972865490711134229),(825,139104932995260),(828,136905372737751),(829,1585320401322909713),(833,1751936540138848260),(834,104464343285907),(835,1769950938648330244),(836,62870046267194771252543621),(837,1787965337157812228),(838,124824616366432827151122451),(839,1823994134176776196),(840,1842008532686258180),(841,7748447747163028619411),(842,15385147558008749203476),(843,990895282853150867),(844,124258572869796),(845,11400650838089163833364),(846,11843318661460032880688),(847,98967322140813),(849,1139514621653680180),(851,3481873),(852,3514641),(853,3547409),(854,1751958533056086060),(855,1769972931565568044),(857,136353267941531),(858,13208337187768711176199),(860,945856537129287827),(863,3449113),(865,3514649),(866,3547417),(867,3318043),(870,3350817),(872,3252517),(875,3252519),(876,252559716987521837668862312452),(877,8032567097705384015269002236706852),(880,2892073),(881,3481897),(883,3547433),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,1153027619761291424),(888,1819512527466643500),(889,1842030525603495980),(890,10330568524683177787400),(891,139103389237426),(893,37781330218940160975093792),(894,4612100396326377136148),(897,3547445),(898,130857387352239),(900,3449143),(903,3547447),(906,80273342496875),(912,3547457),(913,138554573168781),(915,3252549),(918,3023177),(919,1481734860644696132),(920,2941257),(922,14942340130748496445506),(923,127008023134343),(924,16711950489),(925,27381252195),(926,208924121587804),(927,2040033),(928,1896082519909613618),(930,10920940892388331929625),(931,27808430157955459302195208),(933,13154230309),(935,1337626268631859208),(937,3449175),(939,3514711),(943,12986944723789992796192),(944,32040076422541273222185026),(945,3824747960345599479260295150721622492326281220),(946,756685010740740136),(951,31434654160421843571621896),(952,80273342496852),(954,1945622115810689074),(955,864771401797632064),(956,1134987379439861884),(957,1080944183911415920),(958,3121511),(960,3481959),(961,12138426031493557567526),(970,963850593599782998),(976,3481969),(977,6715303976595386040374),(980,1315111018065862660),(981,1035908187637710950),(982,981897982155882520),(983,1008886589873487968),(984,1040435979809554582),(985,508966136084504593),(986,51177427936563469212387987540404125700),(987,136354073264332),(988,7268841412844082880644),(989,1116993323170717828),(990,1040455772025577641),(992,1265544484197122068),(993,1544768760739938326),(998,19647332181193240051105800),(1000,9298240001316339613832),(1005,1153045214162190481),(1014,16980517045),(1020,123314344747336099095494722),(1021,824256599887724694),(1027,118761685328007),(1031,131406002446470),(1033,136903627645081),(1035,1040455773099180166),(1037,1126004373065261239),(1039,10330361346455935025169),(1040,1035926876180766772),(1041,11806425149670294937632),(1042,37480722203628425615786028),(1044,4612194975767178092576),(1046,62871226962398830050476096),(1048,139103388934313),(1049,119998505593084561080893444),(1050,13577880060690827116624),(1051,1337599329254555670),(1053,31435465893740974772355080),(1054,15101075618),(1055,16980492513),(1057,15839584325),(1063,19647258416744840498020384),(1075,12987016787981905698841),(1081,8302025743848468701344),(1086,118761685926023),(1087,262468981064678267941168398340),(1097,12101573076292473487368),(1103,13614165527149926465544),(1108,27808430103891370167140360),(1110,31435650392705808942235656),(1112,15384967400829514850324),(1113,11806479192865823432736),(1114,2150190453584585897409895756611588),(1115,104463940657302),(1116,84628017489329076144701465),(1117,17181941950),(1119,869296994543485073),(1121,136349240836228),(1123,14647012062339038109700),(1128,119860593524820),(1135,9298023808193998979227),(1141,1008926177124515936),(1151,123314603042287727034376258),(1153,10920981424784978264089),(1157,1540287703718486098),(1158,12618036870511105556559),(1159,14610298737421724516418),(1160,2892057),(1161,104465887043734),(1162,349851483826554695170156459502757697036343),(1163,1540282755446382614),(1164,779213455983067284),(1165,114860497212369227316109380),(1166,106115691282594),(1167,11363577188362718978073),(1168,11363577188362450542617),(1169,3383639),(1170,31435281412781740535119879),(1171,1481735960290443286),(1172,3383607),(1173,18740379517029239962648584),(1174,25691961310803128658108438),(1175,3416445),(1176,37783101264017566625923104),(1177,923346238124015764),(1178,131401304367238),(1179,130857387319462),(1180,10330568524683647590420),(1181,17181819091),(1182,1139548160853287132),(1183,28412966877236173258014740),(1184,15237433991081509568537),(1185,139104932954332),(1186,1531274456680013844),(1187,118761685926041),(1188,13208364209916567248966),(1189,846776246486589580),(1190,19647258394216945212899348),(1191,3121521),(1192,309521886228302930912586989648),(1193,1062970470419103796),(1194,972883632652992648),(1195,87970997067791),(1196,3800443658184345960468),(1197,3121473),(1198,141303955292224),(1199,124825649627337670324174870),(1200,139104932823228),(1201,37782510954693660796125206),(1202,1544781406935744532),(1203,111229919670204060412805168),(1204,9224412488229828575378),(1205,16980582616),(1206,3449141),(1207,17247993920),(1208,1616848896913981462),(1209,12282282134),(1210,12282380438),(1211,3416405),(1212,2892117),(1213,29319919527919614859722784),(1214,3514721),(1215,1445708812874547232),(1216,1445708813008764960),(1217,1391648023146627120),(1218,1878030185027371028),(1219,3449173),(1220,140754468831420),(1221,16980385980),(1222,118757524684936),(1223,257522661627167870579594543126),(1224,2629943),(1225,855768601864618126),(1226,869296994543542434),(1227,11363577185613537116185),(1228,1139548157295566941),(1229,3023207),(1230,262470492037476332793191841836),(1231,8892186426975020482722),(1232,824256599686299783),(1233,12617949331),(1234,140750441808025),(1235,855784545856987271),(1236,123708011364494),(1237,140754468692149),(1238,1441256888481480736),(1239,972861642219094152),(1240,84122639433780),(1241,864795044452089920),(1242,3416373),(1243,1153060609002676412),(1244,1396198901304148006),(1245,1535760461839237140),(1246,1535756613347213332),(1247,25692699239112873404039188),(1248,25692699239113973116993556),(1249,12101532530699741241361),(1250,29319845709414273399390228),(1251,139100503318681),(1252,855784546259771542),(1253,136905372786914),(1254,500954135271504588416002260820073466167328),(1255,3514709),(1256,1391659019605147668),(1257,2072825),(1258,11342733448),(1259,3383655),(1260,116010759012502),(1261,846776247426318498),(1262,1153045214162190489),(1263,16980385973),(1264,84122774044758),(1265,84122774044756),(1266,10939973686),(1267,1544788004810915872),(1268,15167824005),(1269,3121461),(1270,37783433282875301464260644),(1271,1445688469291941908),(1272,9445602263832338890897),(1273,106115154460822),(1274,1080988170416955598),(1275,12101573076290661130248),(1276,141303954964544),(1277,2531625),(1278,113811198836890),(1279,972865490711019653),(1280,257520847020840731086673985561),(1281,2531609),(1282,1387154318989631508),(1283,11438107356452339728422),(1284,13540387581146570522690),(1285,3449161),(1286,3910993502292410744876),(1287,31435650392705809076453384),(1288,31435650401713008331194376),(1289,17181941998),(1290,824253301151514774),(1291,8782540868951955669640180626825224),(1292,3456759802610970310560007358970267057571020804),(1293,7674638264415596716168),(1294,15167496261),(1295,262470492258846274375257702404),(1296,1135039062660972740),(1297,140750441693329),(1298,1139514621721690274),(1299,3449129),(1300,12987016787981436035104),(1301,349852148907186675328229976929818993401921),(1302,16712081633),(1303,1878069772278267964),(1304,1589839396126556220),(1305,37783433305410893599178784),(1306,1860016886029533206),(1307,1387141674270367780),(1308,11990861078954968186946),(1309,74960153139684087954612356),(1310,103915996954786),(1311,15503769766),(1312,2793801),(1313,1535784652907266116),(1314,136904231796888),(1315,136904231288919),(1316,136899399000151),(1317,29319845709415373716619296),(1318,124256693624996),(1319,14765744338),(1320,16980336855),(1321,1949883),(1322,139103389196452),(1323,1396149973036736550),(1324,139100905914530),(1325,2810165),(1326,936832844864536709),(1327,1139534965237235890),(1328,1126024165750956215),(1329,132506252443793),(1330,15385602478745248481300),(1331,1585329197751713824),(1332,37782916796576829731733536),(1334,29319919527907518889558048),(1335,1396220891536728102),(1336,117661570228358),(1337,37783433354950489835978772),(1338,1540282755446382662),(1339,19647332235247982129446932),(1340,1585329197751697440),(1341,123159866179671),(1342,37783433305411993916112928),(1343,138000387637410),(1344,309521886228293900070409281568),(1345,28412966863738020437475350),(1346,14020088513050473668653),(1347,3514697),(1348,2695465),(1349,31435023104310517017395208),(1350,34155733387751284634075144),(1351,1950076232515354632),(1352,140750441808034),(1353,3121493),(1354,68310359903299754909147156),(1355,11806425149670160670752),(1356,12987016787981905371153),(1357,114860497536637747409420373),(1358,104466155307158),(1359,1153045214162165920),(1360,10330361346455935041553),(1361,4612100396326712680473),(1362,15385147574503101579341),(1363,277331515939624790701357154348),(1364,1657386792460812336),(1365,1531305793096949828),(1366,74961665921315270439411863),(1367,1477256001304002630),(1368,15975348768584749072392),(1369,475423382946137693177195593753),(1370,8117414164280642797713),(1371,1040433780048076967),(1372,12101573072442370629640),(1373,12101573072442370629657),(1374,990895284665188492),(1375,1711436584052219964),(1376,309516445471706249336466210876),(1377,1711498158918287452),(1378,103366375415981),(1379,69823804902881143901438114),(1380,15680241395802042581017),(1381,1535784652907249672),(1382,15385147558010427047996),(1383,279807698175895011507852148768),(1384,279807093712985204193264795680),(1385,116010624778388),(1386,141303955292272),(1387,77380587498732848476881044),(1388,7674638263316085088398),(1389,124258572673188),(1390,756688860172288040),(1391,3468402264857574031380),(1392,15384967400829044949012),(1393,106115557081250),(1394,756695457309204614),(1395,99517749108884),(1396,11363577184513824161817),(1397,16980582641),(1398,3481929),(1399,1481701871268839432),(1400,8707709976289488437393),(1401,34155733387738089890455572),(1402,1481731012152557588),(1403,8117414157133011886213),(1404,1139548159443697837),(1405,137452846563503),(1406,1265564827779727392),(1407,29319845686869884097691656),(1408,139103388934308),(1409,1531332180906229780),(1410,2793753),(1411,12544222866021097775172),(1412,257506036793998641153001570312),(1413,26297272838392927807021076),(1414,69288544809290113052295555502217248774),(1415,136903560200289),(1416,26297162157928486757777430),(1417,113260906021007),(1418,12282405014),(1419,27808430166941764950343700),(1420,4612122914324513988628),(1421,1531332181376016466),(1422,10920940892388331790341),(1423,2629913),(1424,109413689344135),(1425,9224227824150620070042),(1426,140754468847806),(1427,1265540635704983572),(1428,1396146124611698710),(1429,1531305793096949842),(1430,8117414164280978440340),(1431,1261030437799796758),(1432,1445673074249875464),(1433,19647258394216945212899336),(1434,34155954870289456265691158),(1435,15237479035876493942822),(1436,16779165879),(1437,1261030437799796756),(1438,104464343220247),(1439,1531274456545263621),(1440,112163407962277),(1441,3023129),(1442,1589788262325714952),(1443,594278926303732231058777817224),(1444,139105000104124),(1445,69521019978091384634785926),(1446,16711868569),(1447,7969808689242353901701),(1448,1071983720074371111),(1449,8855513642148115456150),(1450,1544788004811014224),(1451,720660063086346249),(1452,720660062951104521),(1453,1040455769877504071),(1454,968371786755506323),(1455,972865490711134341),(1456,139100368961689),(1457,16711950529),(1458,127008760193063),(1459,108211478896886720403791879),(1460,11806208974137992675345),(1461,29319845686888028388589600),(1462,9445818463005818855569),(1463,106115154460838),(1464,103366240837765),(1465,1153060609606951100),(1466,126458199326803),(1467,1080981565830127687),(1468,127008760733831),(1469,140753462124734),(1470,124807187701924),(1471,12101573076290526912520),(1472,124806717800596),(1473,1153058956312453295),(1474,1017921279804940452),(1475,855780147206471825),(1476,105015642783906),(1477,131403921899695),(1478,100617462079638),(1479,16778772591),(1480,1017928977191755954),(1481,100617059303574),(1482,824258249155166358),(1483,8855301943827497287845),(1484,33249297426088229769363478),(1485,6494006103054195196039),(1486,104465887043719),(1487,14429888659),(1488,15973802182),(1489,106115154362518),(1490,140754468790447),(1491,1396256630228049942),(1492,12282380441),(1493,12282405017),(1494,1153054011261550754),(1495,140749166706850),(1496,11437445226701466705942),(1497,1396163717401862163),(1498,1396149973036507155),(1499,1531277205727518788),(1500,344407297512230815017006220990160308666400),(1501,855771900198133895),(1502,2072769),(1503,10805051408),(1504,108202698242201285109932073),(1505,139104932995253),(1506,7674638256168252801157),(1507,11437229051169969717255),(1508,911201249501394458749705191504),(1509,1085473625686278304),(1510,12987070831176964505632),(1511,208924121587772),(1512,869298094457823394),(1513,3910998008641286946860),(1514,208915598762076),(1515,1711436584052031547),(1516,136353871487108),(1517,1085467027878199441),(1518,1396161518378606630),(1519,140750441906352),(1520,103366375415956),(1521,16980517102),(1522,17181941943),(1523,886458763716739087169086742566),(1524,940931148534558564588571697184),(1525,1711436584052072507),(1526,10330559509787811454981),(1527,13208337187768711766095),(1528,140753663484094),(1529,1441255788969967648),(1530,12101532530699875459097),(1531,12101532540046328512520),(1532,108312969494662),(1533,76171551124778208997146814),(1534,15680200863405396246536),(1535,257506036793989633953746812936),(1536,118761684787223),(1537,1531292598890307652),(1538,19647258394216945212882952),(1539,139104865722574),(1540,9335115471767049961634),(1541,31435023095294520595759112),(1542,17181819073),(1543,1139548711078707404),(1544,7674638256168252850309),(1545,66800715491499987898056844),(1546,1153060609002537147),(1547,118210788769939),(1548,1477288986652753928),(1549,972895730904801415),(1550,140753462157510),(1551,2941239),(1552,140753663000738),(1553,1153054008443052194),(1554,14429905074),(1555,139104932954300),(1556,137452846637246),(1557,12987070831177568526368),(1558,138000857333908),(1559,118211593429015),(1560,29319919473846178935898120),(1561,1040449724711485590),(1562,9297978721614351212598),(1563,19647332235249081641205782),(1564,846779546430898324),(1565,8523413684433464918150),(1566,13023869716791220813832),(1567,2109625634075198725154377962881032),(1568,29319919527918515347783700),(1569,1153058959668330702),(1570,1153060608935772366),(1571,8523368657781697724548),(1572,14429905077),(1573,106397573658627413702639648),(1574,8117490733720645304465),(1575,1153058959734964386),(1576,6493974569610130817159),(1577,118761685925959),(1578,11437445232199360462895),(1579,11437445226701466550279),(1580,28317776302989068642130713966038496449290116964356),(1581,1153060606586691772),(1582,118761685901447),(1583,8855513642148115513498),(1584,108208085083297722057678886),(1585,14020088513050138124341),(1586,140754200223897),(1587,1585329197751713884),(1588,16711950552),(1589,9224389970231691722898),(1590,7969961814378463568020),(1591,16711876801),(1592,1540298698834763798),(1593,29319919527919614859411478),(1594,9445872513896586526882),(1595,7969808679346279424133),(1596,279807093712985204192258031633),(1597,1002765588071216758497387053122),(1598,118761685434515),(1599,118757524643975),(1600,1612350795918622799),(1601,972865490711117959),(1602,972895727750684820),(1603,14832672933),(1604,58337681342873122077147291),(1605,7674638263316085088392),(1606,13614192579538177277990),(1607,132506319233197),(1608,1121527164602957921),(1609,17181917359),(1610,15839584420),(1611,2040049),(1612,720660063086321797),(1613,15839584452),(1614,15503040581),(1615,824251100920053800),(1616,815243901531111464),(1617,127006882062471),(1618,8486358058452854882472),(1619,17181450402),(1620,136905171460193),(1621,2109625644049759195788039638269977),(1622,12148162693),(1623,7121298999747663904913),(1624,137455665160382),(1625,1855540226450571272),(1626,12282405037),(1627,4612122917624860639254),(1628,4612194978516762591264),(1629,114859759342597481028755488),(1630,16711950551),(1631,12617964804669589348377),(1632,137454457340082),(1633,1387141674270367764),(1634,972870438983245957),(1635,16980345025),(1636,10330613566177009647636),(1637,136904298954968),(1638,77380403053827703918821528),(1639,93091900179186579986096153),(1640,25692699239116721896177684),(1641,17181843631),(1642,140749233717398),(1643,17181917367),(1644,932349588215693462),(1645,103366241099924),(1646,140754267545831),(1647,972877036053012630),(1648,140754468872412),(1649,140753663287486),(1650,941366134325903510),(1651,31435650392699209456427016),(1652,972883632652992660),(1653,32038674249289998237212676),(1654,1139548159443837116),(1655,8892253978219376681096),(1656,84122639843412),(1657,16980517039),(1658,1121514515453911188),(1659,77378373745318368619266201),(1660,75567014301878964316430511),(1661,761192459732680849),(1662,16980582590),(1663,7231938909799955103877),(1664,2040001),(1665,139103388999853),(1666,9445872508949388296324),(1667,71939609680763667063554182),(1668,139104396001444),(1669,19647332235249081641074710),(1670,309504657153557798708773650454),(1671,8744680027829260558468),(1672,140752589652184),(1673,138005421342951),(1674,968389382498336903),(1675,31133234447846164322787348),(1676,1261025489527685137),(1677,138003206561927),(1678,761196308224704647),(1679,77380144857966262831538351),(1680,824251651548455047),(1681,15503753380),(1682,140751515803838),(1683,123709555343565),(1684,13577312605488242237457),(1685,140752589619408),(1686,1135039063399170237),(1687,2695489),(1688,1153054011597381808),(1689,111225344864159681416273961),(1690,1585355586030764112),(1691,8486475169637500305542),(1692,120411020517526),(1693,1040432130579267720),(1694,139100369002632),(1695,1540287703248683030),(1696,1062973768954380456),(1697,1040432130579153043),(1698,720660063086247957),(1699,16980517084),(1700,127006882062505),(1701,15089819494550180372486),(1702,16980582575),(1703,15385147560759206117436),(1704,136349844816004),(1705,972861642084851847),(1706,1040449725517127830),(1707,571993285661066193087746924678),(1708,74961665921310322167300244),(1709,1013428126947401881),(1710,1017926228882333860),(1711,1116976830227726468),(1712,15385147558008279416877),(1713,131957436235919),(1714,120410953269398),(1715,1396146123604934675),(1716,13577312605488242499632),(1717,1396163716931960851),(1718,15503491181),(1719,15167946901),(1720,1648378493358686247),(1721,1135044010798653609),(1722,1918569481602930360324),(1723,1071974922103275670),(1724,103375259109585343610478600),(1725,846853755896435892686703214612),(1726,1747425245675167748),(1727,1157556511042060466),(1728,137454457176239),(1729,1008890439305035872),(1730,16980582638),(1731,26296571794562482562048004),(1732,1153054010859167904),(1733,17181917377),(1734,61147003104704681136571173945312116802),(1735,14020088513049064382509),(1736,1013429776952729733),(1737,16980385975),(1738,824255500174696583),(1739,1121515609998917656),(1740,136349710721158),(1741,262463237744553761983627837444),(1742,13208337187768711299079),(1743,210469454010749894714980565017),(1744,1157552110109532310),(1745,1134986279256858705),(1746,2150158272886700134584118252052486),(1747,15237573608719084118071),(1748,111225344837137533896097839),(1749,29319808824936074953621524),(1750,28412966877248818111520788),(1751,262470492037476332790507159556),(1752,12101532540046865457220),(1753,1022632168259496368033604354070),(1754,1072180899670766655730818007062),(1755,1067474069577007252),(1756,7969961801733610045575),(1757,968389931113570457),(1758,262472305979671137239970709570),(1759,65289927286972264288927876),(1760,6247145584145743035067464222392326),(1761,129755526832261),(1762,71945804071843358302318007261224648710),(1763,1040455773166313607),(1764,1918569482702643314692),(1765,119687567288493311217205314),(1766,99517748945029),(1767,1126030761008660642),(1768,1067476821242126496),(1769,262470492295739758674184388614),(1770,972889682919817369),(1771,1062973770564927620),(1772,11437373172956055117849),(1773,968374537145335961),(1774,11437445230550093045801),(1775,129756063629444),(1776,10330559516384411435016),(1777,2535581007852476998544656895000622),(1778,272378244514514778272236494870),(1779,12101532543345400348740),(1780,89464347790445215167488017),(1781,13691822229),(1782,103374594950219900188172295),(1783,761196308224721029),(1784,12617996332616565317651),(1785,109414158901383),(1786,104464813072519),(1787,815239503753166984),(1788,972895729294295190),(1789,968361891083747464),(1790,4612122914324849532953),(1791,11806353092076257017881),(1792,92919001407633),(1793,7674566194725924176007),(1794,1711436585126027349),(1795,1072180899449401205105204060198),(1796,118761685827737),(1797,10920940892388331913241),(1798,1652879341253935148),(1799,18777597050402363529304283675741339692),(1800,1860043276791988246),(1801,15384967400829514850329),(1802,8523368657781697806489),(1803,8523409190731656741017),(1804,34155733486812333420478472),(1805,126457663250575),(1806,10330424396850718212115),(1807,1387177408666705956),(1808,25389988159855548839403526),(1809,1643872141999194156),(1810,10330559500991047294984),(1811,12101532530699741241369),(1812,17613609726801645310645872814238875652),(1813,11806425149670295044137),(1814,15089828501747556081668),(1815,1711436585125765173),(1816,117661570228375),(1817,11806479219254303899693),(1818,8276094662233603991441755060322336),(1819,13577312605488242360365),(1820,96718677692073663508422681),(1821,33551602631941034418470978),(1822,1477237858758156356),(1823,99515735515187),(1825,215427258796966969311368495124),(1826,13208422760010325221414),(1827,124825428261900238379737129),(1828,119989097627488584571437060),(1829,96717644665413729882964016),(1830,111225344837124888237309997),(1831,119989023840511190087385094),(1832,123615875086332472095555588),(1833,16980385982),(1834,17614096576441723353639437664293937158),(1835,111230030337156604477898832),(1836,89464680084053315413131272),(1837,9445813944562516213904),(1838,1711473419906539573),(1839,1445901995625405338161179900511881008495384199947216576752735500779526),(1840,1040455772025577607),(1841,227056332455986),(1842,11363487112520941248532),(1843,89464532510089730620424200),(1844,7305658333200229924999),(1845,16175128774),(1846,119688268305299409180672066),(1847,9445818433866076258457),(1848,262470492369558261266127536146),(1849,1126013719048093846),(1850,555401969594952438438998576675246869856304),(1851,140750441865369),(1852,136903762034840),(1853,12617964804669589348371),(1854,16175128742),(1855,140754267152567),(1856,12101532534548031938567),(1857,108202919607636518030991401),(1858,76167972019532010070442038),(1859,139103724904610),(1860,9335119953376042066052),(1861,111225344855152482161532969),(1862,2545884882548090355718),(1863,1639371844329504829),(1864,1134991228871409788),(1865,981897982156111924),(1866,122105418783589787358388268),(1867,981897982156128310),(1868,1135026966690889852),(1869,15089819494548301324294),(1870,9445602263832808669344),(1871,132506319167657),(1872,567642165837492077691192826380495274262534),(1873,132504305901737),(1874,824253301151514777),(1875,17181368473),(1876,981897982156013608),(1877,139100369002517),(1878,9445872513900143354018),(1879,105015844110498),(1880,140754468438189),(1881,7261830578286269596025549368918039),(1882,7231862348606625349765),(1883,14020088505352482988085),(1884,114859316620739711664037924),(1885,435612606275438937280907693534607654928390),(1886,14905446628856040955950),(1887,8264952076524132671509),(1888,911158025053409133867278262305),(1889,1540278906819895303),(1890,12148039828),(1891,8855513642148115513494),(1892,9445813956106448535702),(1893,9335065910729866682518),(1894,16779108527),(1895,17181425775),(1896,4103835346741595911469932515043163109386100758),(1897,1153016073479782550),(1898,1153060607593136290),(1899,16980582583),(1900,127006747828393),(1901,61146779980866066734346383049406038064),(1902,136904701657263),(1903,6494042131851214160008),(1904,1139534415548235938),(1905,1008890439170834528),(1906,1085469776657326242),(1907,76472675441733133845823633),(1908,1747420847360221188),(1909,7010550962617083674769),(1910,51676273865139977736320111953502683142),(1911,9445872500150946234518),(1912,139104999932077),(1913,215421214167868895066453123092),(1914,1139534411655807126),(1915,906265804603555089398026919989),(1916,10847144917140509089798),(1917,767611684168205080125381959686),(1918,1062255322732092060519150829588),(1919,619027450555899340452879679642),(1920,12618036865013211652115),(1921,990879889220599955),(1922,9445818456959310487712),(1923,9335137992517053178016),(1924,6752292051881731293334),(1925,2535563671855448907461399987404804),(1926,56494725384528362084999568864028565510),(1927,1067455377946484898),(1928,1315084628981489668),(1929,9150593984534481649812),(1930,136351724003460),(1931,1135039062660972676),(1932,76171181955672715442585733),(1933,136349710737540),(1934,1085494518957334694),(1935,136354543149262),(1936,9445849990953130721440),(1937,1117016417277452433),(1938,16980574272),(1939,9297920205609078169724),(1940,11474266673745844420628),(1941,9298240001318218727588),(1942,1135044010463035556),(1943,6937351691901245574968838457573383),(1944,257520848017045987956520787976),(1945,124258035728516),(1946,815247201072857241),(1947,2150175607069896720337864199553028),(1948,465560778445863940217352858378621157916727),(1949,3023169),(1950,309514329408786528776199782420),(1951,1157562008867749952),(1952,104464343261326),(1953,6641517000300547833908),(1954,123709890871443),(1955,1914087021606387720),(1956,1139542112465313954),(1957,140754468741336),(1958,815249950523097250),(1959,1121519466880442520),(1960,1261021641035644935),(1961,2150158273491163044391430960373764),(1962,1116971876787429401),(1964,1040449173949063319),(1965,337588190989935279305077857529625617899575),(1966,9224453027221933916310),(1967,170158797678740131076508203299919070674964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x370453a82c508b1 0x2a1c38189230f4a 0xfd420b87330e52 0x352c256842108ee) (w 0x29ae07582f90472 0x1be437f8e5f0e01 0x141c27f8a6b0636 0xbe41b78239093a)) (q (w 0x1e7441a4a6b81d6 0x162423e85470aca 0x39c421088f7159a 0x23041f983f507f2) (w 0x39064b6879e906b 0x1d643a887031d41 0x245648a888c9cbf 0x248c36189cf1af5))) (q (q (w 0x24846bdc6f90e02 0x242451589149d43 0x28ae1138816922b 0x3a8210cc6d70431) (w 0x2452750c0e70216 0x46c3d149158cd2 0x39ac1fc88f68f47 0x3a43b184c107e6)) (q (w 0x47444686fd01c2 0xdbc460849d0202 0x3d5e6fe880b0a06 0x1bf406d84b91e25) (w 0xdbc281880b1eae 0x242434088ef1bfa 0x3d5e48a83b901d6 0x283a7b0c0db0df9)))) (q (q (q (w 0x6ac63c4f6380be 0x6ac1668b6a98f3 0xfd40d58a1096d7 0x1fe46d187eb00be) (w 0x36c6a58cfb02ae 0x3a479b88c501d6 0x284628088c501d6 0x185425c811d09bd)) (q (w 0x3d960d98dee9b47 0xf7c22580830b35 0x1824185854d0a96 0x7d44ba8f679a42) (w 0x368c64b89e5142a 0x137c19689151eae 0x24547ab86150972 0x3cb414082589b47))) (q (q (w 0x1ebc2a381fb0a96 0x172c08d811511ce 0xdbc30a814f1ebe 0x3cb6075810105f2) (w 0x3afc4008d7b0635 0x40433388ed1e5a 0x32c1b78f570622 0x368c48a888505f2)) (q (w 0x29ac5864f2d81d6 0x1cac39489231d86 0x1f8402f8485083a 0x1ebc67d81570182) (w 0x37bc09b849d1dc6 0xbe411c836f0366 0x4345354f6981d6 0x1f40ec86fd1ebe))))) (q (q (q (q (w 0xdbc09b82f9007a 0x9342a64f5f81d6 0x20ec2a3881707ce 0x17c53588e7090a) (w 0x3041fd83f90fc2 0x1ebc7b48cfb02ae 0x6cc6f78f5f1dc6 0x12e409b866711da)) (q (w 0x42c6bd424d893a 0x93475f88010636 0xc4444282f91e5a 0x3ac1b78f57122a) (w 0x8da126cda30196 0x96412a8f2d8546 0x1eac2e589589ebf 0x3d7c0fd87a30ef6))) (q (q (w 0x32c075811b022a 0x109451047a38202 0x7ec08d811517f2 0x1e8c3d5c5470fa2) (w 0x199c30a814f13aa 0x9342818da31eae 0xcdc2c481108f47 0x1c1c3ce88ff0842)) (q (w 0x8e42008b0d1a96 0x3ac07082f90a06 0x3b0c77683368223 0x4444018a3f040e) (w 0x245c1f9851b0a32 0x38407487630982 0xbe433386fd1012 0x8e424e87a30fea)))) (q (q (q (w 0x368c065836f1eae 0x3ac1268dfd0a06 0x2abc0ab47a38202 0x25643aa80db15da) (w 0x2abe1fc849d1a7e 0x33ec01f8f310fad 0x862776c0db0186 0x18d46e5803f0be6)) (q (w 0x2bb43e484bd083a 0x1d244e7892313ae 0x2abc77689450e86 0x32c11c849d0366) (w 0xfa41f58dfd0a06 0x3ac1b783f91582 0x5ac0b389688433 0x19440d9819b01aa))) (q (q (w 0x221c4b4cca90c9a 0x12e444584810432 0x86607586670622 0x23d43f1848116d5) (w 0x6ac7b181569583 0x2dae3f381b30906 0x2c3472f872b1e71 0x2dac24085cb021e)) (q (w 0x38417c823907f2 0xdbc37e80db19f6 0x33ec560850301d6 0x3ac1b786fd01b6) (w 0x81c19b45cb8a06 0x2c3451f87071583 0x1d8c2608ec307e6 0x372a5b5c2f906de)))))) (q (q (q (q (q (w 0x1e7429585d30b12 0x43c586868b0ed2 0x172a5b5c48116d6 0x12e4333821912d2) (w 0x86606580eb0622 0x130448b85190221 0x3a4070849d0ec6 0x3ac281836f0dfa)) (q (w 0x3712088c9630a36 0x3adc2ee87cb077e 0x14c42958dcb0b12 0x2c3434587690f3a) (w 0xbe411c8111021e 0xdbc37e80e901c2 0x44624080eb0a06 0x169c17c836f16d5))) (q (q (w 0x202408888031952 0x1bf407080e90cce 0x37f43d182190fea 0x368c065824d0a06) (w 0x3ac11c849d06de 0x7ec74841119eae 0xfe4588820704aa 0x1eac47c42198202)) (q (w 0x199c30a814f0432 0x86617c8845093a 0x55c508805f1249 0x6cc06d80e1095a) (w 0x2672126c49d01d6 0xe541b683bd166a 0x1c3c38183350636 0x34fc5888759042a)))) (q (q (q (w 0x3ce22e5c3f905f2 0x1bfc3d1c92315da 0x1c3c62a47ab8df2 0x243479c899d0e66) (w 0xfac0004925893a 0x1c3c4bb8c55096a 0xd9c49287590ea2 0xc6c18e810d06da)) (q (w 0x140427d824d0b96 0x1eac07582f9093a 0x1faa126c8c50902 0x55c67d805f1e62) (w 0x1d0c3d18748924b 0x93459589248f47 0x1e8c1fc849d0366 0x25a2126c8c50902))) (q (q (w 0x3d5c10c83110972 0x24544788da3111e 0x2b52492c11101d6 0x86449288f9049a) (w 0x24544788da3111e 0x8660758f570222 0x1aec1ca85010b05 0x2c2c6d5892d162e)) (q (w 0x39c0d4810b1172 0x223c17c8219101a 0x44447888c51b46 0x44648a80eb093a) (w 0x1f4210cc6711145 0x19ac44c424d8a8e 0x86608882188fa3 0x245628384ff1339))))) (q (q (q (q (w 0x23ba10cc6690431 0x86608882190fa2 0x1f464ac8d4911ed 0x2496420836517a1) (w 0x248c26083f30fa1 0x202c07384b30e86 0x2424281849d023a 0x331478d47d18202)) (q (w 0x12e426e81bd12c7 0x228c4058a118a42 0x2f4a595c2190222 0x2dae19b8b35852e) (w 0x1d341b9870f1bb2 0x2cac07384b30dfa 0x12743e8888d05f2 0x86408089090a06))) (q (q (w 0x25523e8c11101d6 0x20c29084b909ba 0xc2c1d289a71186 0x1f4410c880b13e6) (w 0x57a4aac1111146 0x39c426e883b00be 0x148424e84b90902 0x13040b180c71182)) (q (w 0x1d0c28c89230336 0x36c2598adf0e9a 0x12e41d481bd1ab2 0xbe42818521093a) (w 0x25544468b2b81d6 0x2424451866f120a 0x202c08887d10432 0x2f4649286fc92ab)))) (q (q (q (w 0x228c0de8d5901b6 0x140c25c85211016 0x374c20d4da39212 0x146c28c84bb00be) (w 0x120426e852b02be 0x43c46085210972 0x1da46d1888d021a 0x12cc3a4897715da)) (q (w 0x12e40de8d5901b6 0x24242818521093a 0x202c337890512aa 0x228c07582190fa2) (w 0x318447b49558222 0x81c11386050c6a 0x24244b98975124a 0xa4c5e949258752))) (q (q (w 0x248419b852706e6 0x223417c8dd91172 0x1c3c3e88adf124a 0x275c3a687030d8a) (w 0x1f243a487a10e86 0x127407384b3139e 0x19bc48289090a06 0x228c075821912aa)) (q (w 0x2f4444645278222 0x140c07385270216 0x3ac10c89551212 0x1632293c1111146) (w 0x9347af47d19c46 0x4543bb808303f6 0x9363fb811d0236 0x181432e85a71731))))))) (q (q (q (q (q (q (w 0x25cc4ba8f3f040e 0x226a45ccda1076a 0x120c557892592d2 0x36c67d81b30fb2) (w 0x140c07583110972 0x12e44ac892492ab 0x22e44aa85030622 0x3d9a45cc0eb093a)) (q (w 0x269c185877703e6 0x285433383b512ea 0x2d544854955903a 0x290c78649698902) (w 0x146c28c84bb1ba6 0x25a44924a43893a 0x127425c84811486 0x228428188910622))) (q (q (w 0x21ec087810d0cce 0x1fdc12688b912aa 0x199c452821901d6 0x149a088c1110a4e) (w 0x44410c81371492 0x86664e85d28223 0x446293866b0221 0x3a8a126c0f71e35)) (q (w 0x444753452787e2 0x3d6c48448b99016 0x249645c888d1146 0x149a4aac3af1539) (w 0x23bc0e58d891bde 0x72c66a895504da 0x118a293c84111de 0xa6423b84590b5a)))) (q (q (q (w 0x1bc44878835057e 0x1a3c34583e90c32 0x352c257863517d6 0x1e744e787cb01d2) (w 0x1c0c4b6869b0e0e 0x37045358b0d0e02 0x241428e810d021e 0x2554136826f0a4e)) (q (w 0x2304088823919aa 0x72c17c836f1082 0x242445188b9111a 0x202c477849d01d6) (w 0x20d44824299924a 0xfcc28c86911cd6 0x130448b8ec311ee 0x1bf407087631a7e))) (q (q (w 0x47478d888d0036 0xdbc460849d0202 0x3c4a231c50301d6 0x12e423186fd01b6) (w 0x148440580eb06de 0x242445182990a06 0x1c41668c048533 0x4dc6664463834a)) (q (w 0x12e455184f90372 0x223228ec8ef01d6 0x44428e4527876a 0x37f445182991212) (w 0x242407588a30532 0x14764208a908533 0xddc67b45ad85d2 0x210428e8377932a))))) (q (q (q (q (w 0x44414c880b03a6 0x202c08e8da283a7 0x25e4295451d8772 0x43c52187638966) (w 0x33a459580db021a 0x140c46080eb093a 0x14744468a110902 0x12e40e988ef09ba)) (q (w 0xa642d689051016 0x74e07581111212 0xdde4d281bd06ed 0x12e427081c51e41) (w 0xd94490451d826e 0x1bbc5e585ad911a 0x1d3438181b705d2 0x140c24e80e70966))) (q (q (w 0x444075851d11de 0x14760e982991212 0x34943db86251b15 0x71429e85410886) (w 0x12e4270853d8752 0x74c09b82990222 0x1bbc2d683ce906b 0x1fa41d482e70382)) (q (w 0x25dc38187691532 0x23bc28184b30e9a 0x39c28e8905106a 0x3ac24e829903a6) (w 0x28aa0e9c9090222 0x4443084299825a 0xdcc59a411183a6 0x72457183d283a7)))) (q (q (q (w 0x147636b8dca879f 0x16b620083ff1b5d 0x357a377caf51125 0x3c6c0af8d5900fa) (w 0x107241ac1b3198a 0x137441a40418082 0x202c08884b90cc6 0x6ac16683c4906b)) (q (w 0x2c4457680409173 0x10676183fb0eaa 0xcdc36a83970435 0xd9c38783dd066a) (w 0x33443a687430f46 0x4443158239096a 0x127407582f90082 0x1e843ab8ed08437))) (q (q (w 0x1524385870d0b0e 0x1b5c3cb85471df6 0x172c6e5873511ee 0x86c1f383e91ba6) (w 0x230411c849d0082 0x146c24080eb05f2 0xef429740418a32 0x1c0c3b383350636)) (q (w 0x245c3ac89230e1e 0xb4c136421b85f2 0x1f0c48b43dd85ba 0x6ac4c088b88b97) (w 0x18ac4b74797890e 0x1ace359819a8f87 0x39c18d802715d1 0x11f40358f52804f)))))) (q (q (q (q (q (w 0x1d2457684170836 0x41424e8dd3096a 0x25b633188ee924b 0x28a479b49798222) (w 0x2ce4020888c9423 0x148c3d08d8d0b4e 0x50458b86c10a02 0x39c460862b093a)) (q (w 0x6a428c851b01d6 0x241430f87c3106a 0x10608889790cc2 0x10408484bb1249) (w 0x146c28c8661120a 0x39c460811112f2 0x2c8a020c0eb106a 0xb6c4ca8c890852))) (q (q (w 0xe8c0db83c91392 0x39c0d4893e8853 0x299a291c62b12de 0x279a3e1c9770ed2) (w 0x103c71684bd11fe 0x39c425e440f8042 0x103c0a386bb1246 0x12d408288c1093a)) (q (w 0x36ac33089050f86 0x148c24e80e70352 0x228c1c38428881f 0x404085888d081e) (w 0x20d402089790a46 0x106420811101d6 0x103e10b84011621 0x10a61ca83971b35)))) (q (q (q (w 0x396a291c3951d29 0x3b841e8859d076e 0x3dc29f8ce10c86 0x3c6c041861f0a26) (w 0x24f42478c0e87a3 0x364c477448f9e0e 0x21040df83d08f87 0x17c43118ee487a3)) (q (w 0x21042c8848f127a 0x20d61b28188891f 0x21041e881bf1ddd 0x23bc088880b0082) (w 0x191c6498a5887a3 0x24f630f8841124b 0x6cc25c85211559 0x9b21e8c3d11016))) (q (q (w 0x33544aa8a591d62 0x210408881b307a2 0x16f21e8c80b0082 0x16f61be8a591dca) (w 0x16f460a8ee51a61 0x13847a545bd8b22 0x25e625c8137127f 0x1040888be51119)) (q (w 0x24fe25c893e932b 0x24824bcc97911dd 0x172c1de87590e06 0xbe40738dad122e) (w 0xdb449043bd8216 0xe541cb89b50de6 0x24b458b86bd0ff2 0x172e0d48cc90a36))))) (q (q (q (q (w 0x265408583bd12f2 0x1044608111093a 0x10607583d101ce 0x197c1e8c1111e4a) (w 0x7d469041118222 0x45408d8776932b 0x36c43fc852a9393 0x7c57687690d22)) (q (w 0x2704377874912ee 0x434087849d096a 0x142a377c4810436 0x18441e8450b88fa) (w 0x44430847f98222 0x3540b38c6a8223 0x187c52c8c7481ab 0x12742e547ef8fde))) (q (q (w 0xef4073832d0196 0x71474e43bd8216 0x172e00483f0838b 0x12ca207c10f081d) (w 0xfec58849bd937a 0x15453849e7841a 0x290e0398b7e9457 0x2ae2524c4831385)) (q (w 0x24a41a84a6780e6 0xbe43d5831a86a3 0x203e4078c3a8f57 0x1842535c7a11ad1) (w 0x2ab63158a9d92ba 0x50a550c1a71541 0x1d644cb86c5047a 0xbe448b8d7b1506)))) (q (q (q (w 0x2abe073849d0216 0x2b7e1f98207147d 0xd1257ac3d71ba5 0x28945624b0d855e) (w 0x28947588bae958b 0x12ba591c8bb076e 0x15b444d48439086 0x2cd65e188629657)) (q (w 0x2a0a5aac0a704d9 0x15325bfc10f041a 0x159a5ccc5491d12 0x3c444904bc38b82) (w 0x2f463678bcb932e 0x2412602c56d11ed 0x2adc5e14c0f8ada 0x2ab47924ab784da))) (q (q (w 0x191e2878646955b 0x1eda50dc2d91435 0x60c0c4816b012e 0x206e40d826c9787) (w 0x305607381a91881 0x31866a0827d0a95 0x1886310850f0c91 0x3aba4c9c1671325)) (q (w 0xe468243af875e 0x35042a4854b0506 0x56a635c5910a8e 0x4040d9893d02fa) (w 0x3a841078b111016 0xd945f2888d05f2 0x31ac47b83f903b6 0x137443b885d093a)))))))) (q (q (q (q (q (q (q (w 0x5f633084b915d6 0x5f433b851319c1 0x76e146817e82fb 0x2fc05b82a705d9) (w 0x31ae08e815e851b 0x284263ac7190781 0x414362876917da 0x2c5c3a689770212)) (q (w 0x206a082c49d0966 0x426324859f1712 0x33f2002c59d0009 0x1d4618481b8726) (w 0x244074a118352 0x20943818e6497db 0x16a428084fb0eb2 0x127431589691216))) (q (q (w 0x2ab42408a1107aa 0x2bce0d48af29913 0x103c5888e550969 0x127417c820f0f46) (w 0xbec4ce47a387f2 0x32762c38e8a9927 0x296413685a30c95 0x33361f88b98998b)) (q (w 0x17720b2c4ed02c9 0x1d543d08d691912 0xb242b9849d1216 0x3692276c481155a) (w 0x140427d8e811b62 0x19455c4c89895a 0x146c28c8dd31ce2 0x25f464484af0a56)))) (q (q (q (w 0x1e7c3d289771416 0x12042b9849d0f3a 0x8045804c8981c2 0x9b4184840899a3) (w 0xafc75e4ce19712 0x2c74544889299d3 0x144c76a4cf7803a 0x34c62e087049a0b)) (q (w 0x6a424e81051829 0x1edc2df8b38820b 0x305630f850f0a2a 0x2ce26afc5a91c1d) (w 0x36361da811d1d8e 0x6ac4c0c981078d 0x368e0f483189b27 0x1aea57bc0f715ed))) (q (q (w 0x36ac28083130b06 0x2bcc0828bff028e 0xb2431580750352 0x2ab41b3849d0ae6) (w 0x21047668108820b 0x153a189cc150c3e 0x16fc0f38a130c7e 0x145460389bd1baa)) (q (w 0x60a2c1c54709f2 0x9b40b48955049a 0x3b342c186490b3e 0xc4c44682f90366) (w 0x148426e81051016 0x210446088fd0972 0x127442e817d120a 0x274c43b83650c3e))))) (q (q (q (q (w 0x26f64c588ee8b07 0x160e4e983650b06 0x2bcc50884bb1299 0x369624082c90352) (w 0x29646c0cb891b01 0x187c4208313071e 0x3bda6d5c9d30627 0x1a1c02f87911af2)) (q (w 0xfac080810d02be 0x12743778b7f0436 0x392c17c84810ae6 0x273c38c8d69128a) (w 0x24a44918aed0f42 0x1bfc38089b50366 0x223417c831b0df2 0x13746d2880b1b56))) (q (q (w 0x230447e84b90a42 0x15cc55682c910ee 0x274c0be890510ba 0x24f210dc5830aa6) (w 0x160e47786630a26 0x363210dc9d30436 0x1e8c377c88d0366 0x13b4405851b0a32)) (q (w 0x230447e8481020a 0x23dc30f89050ae6 0x202a082c365137a 0x12046d287ab0dde) (w 0x15cc55688c111fa 0x160c47b861f120a 0x21740be821b020a 0x375a082c9d310ee)))) (q (q (q (w 0x86e04b82850126 0xd8c06bc0d709e9 0x9221b1c30914c2 0x260c18d44ed80ca) (w 0x3c6c014817e89eb 0x18840ad816101aa 0x322474585870366 0x262c47784dd0902)) (q (w 0x230447e84b90a8e 0x5f4482885d0ae6 0x414073880b01b6 0x2ab44e9861f10ee) (w 0x160e0328a8c8053 0x279a310c0791185 0x187c76646ef821e 0xc4c014884114b2))) (q (q (w 0x169c59c402993a6 0x230447e8c891ad2 0x2ab416487c30ae6 0x3562189c61f120a) (w 0x2c4408081b31dea 0xc4c44682f9041e 0x12e401488f707f2 0x2174420817d093a)) (q (w 0x414073880b01b6 0x341a014c9d310ee 0x2ae05580a7056a 0x362a0bec3031b99) (w 0xf6c43f42b58ce2 0x1e8e51e89da8627 0xeaa3d5c5731485 0xf6473843ab9d8a)))))) (q (q (q (q (q (w 0xdfe338837e90ff 0x16b249ec5771bc5 0x19c429e45ad87b2 0x260e2bc8d5e8a7b) (w 0xa22055c2ad0155 0xea417142898366 0xe0018efa85c7 0x8724c5c1b51c05)) (q (w 0x181467c421d87f6 0x276e1eb8e74937b 0x385a4f3c38d1345 0x78c4cf4a4389ae) (w 0x32260788f02933f 0x262a171c66f05c5 0xf6410e498b80f2 0x26f61db89bc843b))) (q (q (w 0x276a084ca590211 0x1d437a49db9552 0x2aa632f8b228deb 0x11f623e806d1b5d) (w 0x33e62b9857111e9 0x1804311883104d9 0x1c40a341098212 0x5ac06a4623834a)) (q (w 0x341e302834681ab 0x21046988c150211 0x24143308be48213 0x10408488f70ada) (w 0x274c08288fd155a 0xef44b689788213 0xef655689d311fa 0x202c1de81091119)))) (q (q (q (w 0x19221dec9d310ee 0x301c0c1496d8c02 0x294c78d85bf01ee 0x35455b837d12aa) (w 0x6cc42085471062 0x16f4603437d8c3e 0x16f64208d470cc2 0x12e41be88f7181e)) (q (w 0x2ab40828041077a 0x4164e9810911fa 0x3c22084c677091d 0xac21becb89170e) (w 0xac676c8d3d14aa 0xef63a68e070e85 0x106a247cc1f0ab5 0x11f62b9841708fa))) (q (q (w 0x15b447b85470561 0x13e46a342b183f2 0x187c4208eac8cef 0x274c08289050cc2) (w 0x25e62b782428e87 0x1e8c76688f7041e 0x28a44ce826f04ee 0xe541cb86e30ee6)) (q (w 0x3bcc4a686c10d8a 0x230447e81a91992 0x23ba4a6c2c91082 0x28d435d49df93be) (w 0x2e345628b949453 0x4144e98a359082 0x38342d84ac58202 0x9ec1ca839707ea))))) (q (q (q (q (w 0x242c53a8d691d16 0x248c3d083c7078a 0x1dcc3b3876d0e42 0xb242b9849d0a5e) (w 0x2c414e4b878902 0x1fc461894b02ce 0xe3407c815900f2 0x2c60d181ab0fd2)) (q (w 0x1e943b689cd078d 0x1ccc5438aed0e42 0x146c28c8af508fa 0x13740588b870976) (w 0x23f425c85210902 0xb242b9861f1182 0x43c0868101155a 0x23ba4a5c10b1016))) (q (q (w 0x42c405894b1d96 0x21040808ac5111a 0x27363a1810513a6 0x1e8410e88250535) (w 0x1b041f482770dc6 0x146c28c8c0b17fe 0x1d40a08af30ac2 0x15cc0d48a111b4a)) (q (w 0x1eea10ec4810592 0x8744058a3502fa 0x2ab446088fd0c56 0x22344e68743020a) (w 0x217444687c313a6 0x14644a6421d93a6 0x9de2408a110a36 0x3a2c295838d1331)))) (q (q (q (w 0x1d5449187a10ece 0x2ab42b9849d097e 0xe5c379429b8902 0x12c44ed827b072a) (w 0x25dc3d083c7078a 0x1dcc3b4876d0e42 0x23da258c53115a2 0x1774766879b1c22)) (q (w 0x19246db85870f46 0x21041c680f90366 0x127427c87bb8c3e 0x119c32e47c38902) (w 0x5fc0528191016e 0x1eec03f808b180e 0x1fa478d838d01f2 0x12c40d181ab0162))) (q (q (w 0xa6c28d85190f86 0x120426e82771016 0x23f424e84b90a42 0xb242b9861f020a) (w 0x21744e68743155a 0x4144ef821d13a6 0xdec61c40b193a6 0x151c5808d6f156e)) (q (w 0x1042b688f703f2 0x210447e87430162 0x1060828aad13a6 0x2c42058c16b0335) (w 0x4160858cab0bf6 0x248c27d87671c69 0x87624e84bf18e6 0x1d6474d86c500c1))))))) (q (q (q (q (q (q (w 0x42c24e84bf043a 0x1bc0d287cc843b 0xd8c6c0826c80df 0x2a3213bcb890a8e) (w 0xd0c103807507f2 0xc0c13b88f71e2a 0xe34420861f0972 0x9de55687ed120a)) (q (w 0x171421a8c071379 0xedc74d865d0842 0x230c182803d04da 0x268c192851b0a32) (w 0x241413b888d043a 0xcac3f681ff0406 0x36c40581a9071a 0xa4556861f0082))) (q (q (w 0x217442088c111fa 0x25fc45c421d93a6 0x2bea13bc1ab090e 0x2b9c51d429b876e) (w 0xd8e420830302fa 0x644258c07f02b1 0x5fc32e83f105e6 0x86c2df854f051e)) (q (w 0x301c28a863f03fe 0x2c8c76687bb0f46 0x13742b984811296 0x187c24e84b90366) (w 0x1fb448282c91082 0x36c10e8363111a 0xee44e9885d0082 0x151c014838d155a)))) (q (q (q (w 0x1b41808d748437 0x252c5468b1100ca 0x2ab4020849d07f2 0x86c47b820f0622) (w 0x8741b1888d026e 0x1fb4482804101b6 0x86e4e9802910ba 0x8762a385bf0759)) (q (w 0x23bc4178aa90051 0x6e429f421b8436 0x274c49f821a85e7 0x1c3c3c08be686c7) (w 0x1eda31fc7590eaa 0x167404c82f30916 0x2b5c32581890406 0x34141c689ab04ca))) (q (q (w 0x6fc01488410a26 0x274c10d804101b6 0xa610d866306c6 0x3cba04cc7a10e15) (w 0x86e49489230d7e 0xf721b1c7170e36 0xcfc12b864b8612 0x1eee75580408e87)) (q (w 0x36c0d989631ab1 0x39c40584b909ba 0x274c2de80288f87 0x1043e188768b7b) (w 0x241415889d30052 0x23f401483d10b7a 0x72c08442b193a6 0x202c01482b10a26))))) (q (q (q (q (w 0x1064e9804101ce 0x24142b68e8711ed 0xf4442088770082 0xac44e988fd0052) (w 0x1043dd80288083 0x10622083f08053 0x2ada084c6090681 0x2e2419f86090612)) (q (w 0x46c7a142b1844e 0x2bcc56f856087a3 0x30622dec2c90352 0x24440a047bb87e6) (w 0x1f3603a8b448f87 0x78e0f181e10685 0x1fb61e18ce90789 0x5ac0c78d91016d))) (q (q (w 0x22e6052819e904b 0x1b02152c2a504d9 0x188c03884851e8e 0xf941f087bc927f) (w 0x252e0f98d3a8f7b 0x209604581b91049 0xf1a4a6c2fb0635 0x9c61b6832104e2)) (q (w 0x12f24b1c91114f1 0xd121ecc3d907b6 0x59c3b8499980b2 0x60e0c181890116) (w 0x1842000c1e90001 0x26f67ac89ab9b42 0x346218bc3170495 0x191c46849cd834a)))) (q (q (q (w 0x23462b98e268c8f 0xcb406582f90001 0x276e2d1826c8003 0xc5a4efc02911a9) (w 0x361218bc7210dce 0x16143234a118b7e 0x209c5d28a1114b2 0x277c014865f0c3e)) (q (w 0x1a0c35880ec8b0b 0x12946f840ed87aa 0x1ac60da8ee68c8f 0x3b406184a5097d) (w 0x15cc0128cf68187 0x1204164898093bf 0xb2416687d29303 0x28d608b8d429423))) (q (q (w 0x2f1a51dc09f016d 0x8c0764aad821e 0x5045018cc2958b 0x1f063e081409407) (w 0x2a820a6c14d0f61 0x1c43f447b18216 0x2b5e577841c9543 0x2c4419b85f9091d)) (q (w 0x2b065608568891f 0x41608285fd091d 0x338a577c1011a0d 0xbfc6cd4b238752) (w 0x4160858104968b 0x3b3a5c3c20f07f2 0x1cc3f04b8d8726 0x2c9e59386f4974b)))))) (q (q (q (q (q (w 0x33e442d856d10ad 0x2cae59588a0978f 0x65a5c3c571170d 0xb64136419786aa) (w 0xd561c686a285b3 0xbb2351c64701d9 0x120c3f342ed84fe 0xcfe118833e97cb)) (q (w 0xf1c1e182c50a45 0x303e03c815697cf 0x30561ec86471ca1 0x177412583e70e95) (w 0x270e16580731386 0x392260cc3b51091 0x15e472b4c39821a 0x841f64cab8aee))) (q (q (w 0x372a674c41d082e 0x39ea67bcce90e4e 0x1dc3508687094a 0xfcc25d8ac09a0b) (w 0x10740108d049a33 0xf541fc8b67082e 0x1cd475e8be696cf 0x34f601181ec9a0b)) (q (w 0x1bb43478c3918ad 0x2b9262bc3950a46 0x2b9605f80bb0092 0x171a6a1c44b0c91) (w 0xabc2b18d5f88d6 0x196c3018d0709a6 0x13cc28b42af8cb2 0x5fc221853309e7)))) (q (q (q (w 0x32aa6bcc0bf0312 0x1842655c8fb0902 0x24de49b83450ca2 0x199c4808a8111f5) (w 0x2a062be85770cbe 0x2e7409583750e29 0x20e45738b89172a 0x2a0238ac8dd0606)) (q (w 0x233a41cc8e90352 0x2d344024a8181ce 0x36c38a88711502 0x227238ac88911ba) (w 0x183c6378c691072 0x227241ccb4d100a 0x23ec2de8a819a02 0x135447485471396))) (q (q (w 0x21645a688051072 0x22722dec8891356 0x19ac48088cf1bfa 0x23a441cc61113a6) (w 0x16f40928805197a 0x131c48945bd9112 0x184465486511afe 0x32f447485470c2a)) (q (w 0x1c542de88710606 0x23cc47e88dd1112 0x15b424089508b7b 0x199c48088fb0a06) (w 0x15e42be85770cbe 0x20e462488708e2b 0x222447e8cbd11d2 0xe3c613483991ba))))) (q (q (q (q (w 0x20e641c8804972b 0x23f4637c4d912d5 0x362e65e88fc9b03 0x140c2af877d0e79) (w 0x37e446783f3040e 0x4942bd857909a2 0x157e6c588e91202 0x36042af84d911f9)) (q (w 0x237444485bd1072 0x16f62da8ba08abf 0x12ca39ec49b09a5 0x39c0a0477d940a) (w 0x28161048e289073 0x1c3c38180010631 0x339429d4ba185f2 0x36062b98d6899cb))) (q (q (w 0x14ba6c5c43f0b19 0x231c19b4d918356 0xbe406e80e3140a 0x36860a7819a9b37) (w 0x159c2b2805b0465 0x1b0c4e78efc9b4b 0x7ac1f589be9b57 0x31163318c44937f)) (q (w 0xd1a6d7cf3b0bb1 0x1c43ee4db180b6 0x152c1428d409b9b 0x374e5898d06850b) (w 0x375626586070ad5 0x378e23280130815 0x12da6f7c11f02bd 0x1b1407281470042)))) (q (q (q (w 0x37c63b489770ee6 0x15926f3c56d1bcd 0x5026fcc5bf0806 0x41200ec145003a) (w 0x1a42701c2170802 0x24a435f8bb5003a 0x1bb2703c7170e36 0x30da706ccbb17d6)) (q (w 0x187c3244c378a46 0x39ac02d8e7c9c1f 0x368e1b98da280b7 0x1082061c6a30185) (w 0x182c26546a389fa 0xf841f184ca9c23 0x220c01488809c2f 0x270e24289c29c47))) (q (q (w 0x163e379878f0b1d 0xc4408e89b10755 0xd0c1188cf09c53 0x8c44f4877099e3) (w 0x33c41858609126e 0x33c40a5861499e3 0x53c4a5877099e3 0x26ac51a82b10242)) (q (w 0x1dc24a5c615104e 0x262c0ab830b00fe 0x6ac3ee811d0812 0x1e9c39083c70346) (w 0x27d42d386511a66 0xb242a3821d1952 0x21a430889f906de 0x15cc2408cf11c52))))))))) (q (q (q (q (q (q (q (q (w 0x274c46b894b10a2 0x234c30a84db1196 0x186449e494b992e 0xdbc1e04cf18c36) (w 0x15bc6468d809c53 0xb245c7cb8f191b 0x293412c4e2d87f2 0x8943b8808303e6)) (q (w 0xc2c71688511d4a 0x2ea41da86050c12 0x23346cb8827040e 0x325c46981371296) (w 0x25cc30a84db1196 0x27cc3028cb09297 0x4744a58895074a 0x29364c185d29297))) (q (q (w 0x166a658c1a516d1 0x20c3de4e2d805e 0x28d411382551a42 0x7840f285688f7b) (w 0x112c00683f0946b 0x34860ef854d0a96 0x164464a41e583ca 0x349e2488d269c6b)) (q (w 0x33b25a4c61f1691 0x3a40034ced8a2a 0x35da003c2f901c2 0x35de0cf846d08de) (w 0x12ca724c0e11c9d 0x11942054e4b8942 0xcee19d8d689c9f 0x246a728c1a71389)))) (q (q (q (w 0x2ffa72ac3e90b12 0x32fa72bc1a90592 0x4c41a14a5b94b6 0xb340d283c69cb7) (w 0x207e0d2881e9cbf 0x3822738c13106f9 0x13fc31a4e7589ae 0x2f9c1b885229cf7)) (q (w 0x10ac4e987b69d03 0x10ae0f28431084a 0x2882218c2f91a19 0xf7c2e4842507ca) (w 0x2d121f2c42b03ca 0x745da833500c6 0x7635f8709028a 0x1a3a212c5071ca9))) (q (q (w 0x3782384c0df01ca 0x28c5714b4580ea 0xf341af83d29a1b 0x3786281852a87a7) (w 0x8d272ac08f02fd 0x1cbc23e4b939726 0x1274087810d15ea 0x153c1418b2c88fb)) (q (w 0x9f45c2472f9b6e 0x5147108146965b 0x38862b98904970b 0x12742578a411bcd) (w 0x3a262518da69d0f 0x350e30084491a85 0x3a5607980fb0f29 0x3a7608b81210f29))))) (q (q (q (q (w 0x3a8603f80790f29 0x3a9603e80830f29 0x2482755c0dd0d0d 0x2a5a52dc49d14b6) (w 0x10ba4adc63912b6 0x1a6c18f85f70bfa 0x10be0d58b68863f 0x1a6e4da892f1d71)) (q (w 0x191a5b4c5f30c69 0x326a001c0030a3a 0x1414298451d8bbe 0x16f2757c47b1d5b) (w 0x83c59445bd8806 0x2c9e17c8b269653 0x3ac605f84690169 0x10ba4bcc2c912f1))) (q (q (w 0x123a762c48312fe 0x38a2763c20f07f2 0x7d448e4ecb8592 0xc241364ed18792) (w 0x11ac268439d873a 0x18c02281449dab 0x3b9620184ca9dc3 0x28122d7c4610b5d)) (q (w 0x6cc6444ee786d6 0x60446f81889913 0x8f44dc815891bf 0x10dc1f6423d80be) (w 0x142e23b850a886f 0x8124dcc5470759 0x2d942614eed9232 0x250608589231282)))) (q (q (q (w 0x2d96248848b1d25 0x3612777c0eb10d1 0x29642878e930b8a 0x20544a98c27000a) (w 0x1643c865f0c3e 0x33f46c282b3175d 0x21e432f88150b3e 0x2bf43114005800a)) (q (w 0x4a470b49538906 0x2e1257ecc47025e 0x51c3a284ad1dc2 0x1fcc03a81a91c4e) (w 0xb24240857310ca 0x1e9c37386c5108e 0x386a5c2c79f1416 0x3bbc435446d88da))) (q (q (w 0x38b270bc87109aa 0x7ec2a5854d0896 0x38b661c8dca9c37 0x15c455d87310ab9) (w 0x3bce09888609ddf 0x205443b866b194d 0x28c6518852a9deb 0x1efa5bdcb7b1921)) (q (w 0x28126dac7cb1b6a 0xe9c1e74ef785fe 0x1f3453c43a78392 0x1f361658de8879f) (w 0x6726f4c56d10dd 0xb0c2ee4efb82d6 0x2c144a24efd8ae6 0xfac1234b058dea)))))) (q (q (q (q (q (w 0x3c1e2c98c9a9e07 0x3c3603580630d15 0x34361e48d0d0339 0x3c46735805b14e1) (w 0x17f42508a05066d 0x317e62f865c9e27 0x3c561fe83f715e9 0x119c232893b0995)) (q (w 0x21b42998c689277 0x184443b4f2190ee 0x21dc33384969e5f 0x3c8429084431e5e) (w 0x3cc621685169e5f 0x1431584431e5e 0x3c86790852110ee 0x3cbe2218f31092d))) (q (q (w 0x134a79bc72719d1 0x394a19ec60b067a 0x1152729c83f1e92 0x16e45f14095812a) (w 0xfac01184b49e73 0xfa458341ef83de 0x3cee03c8a3a960f 0x2f12738c1b51ce1)) (q (w 0x151c6e34bc58102 0x39418984ae9b8f 0xc2c09583429e7f 0x107421b841a9e87) (w 0x2ee04f80ba886f 0xb5c45f8ae31579 0x3d1e3128c42957b 0x24925f8c66f17e1)))) (q (q (q (w 0x4bc68a49258c3e 0x111c228853a9a2b 0xd6e1ad82a488a3 0xfc2418c5471061) (w 0x3aaa7a4c033089a 0x9fc1524eab81c6 0x30a453842a586a6 0x1c1415983469853)) (q (w 0xd4c1924f4b845a 0x34c4894f578606 0x244a069c0cf1eae 0xd5c1ae8be10192) (w 0xc0c2a380d30c1a 0xa2c07a832881a7 0x8b413681ff0a96 0x34c00a83030a8e))) (q (q (w 0xc0c064834286af 0xa2c194435786ae 0x3d2a1aec1ff0a96 0xd5c1ae826d024e) (w 0xc0c2a3801501a6 0x9b42558b9081a7 0x35bc2ca842d0652 0x24101854b14e2)) (q (w 0x16941bd826c86af 0x35bc1f7835d0652 0x80c1ab854d0a96 0x1c140f0823107c2) (w 0xc0c2a385670aca 0x289477f41e181a6 0x187c2e08b8901ae 0xc0c2a38d030dee))))) (q (q (q (q (w 0x2d042a540d783c2 0x12ac21385a51442 0xc0c2a38a7f0c1a 0x7842d980d701a6) (w 0x7fc6b7835c81af 0x230a1abc3030a8e 0x35a1aec5df0c22 0x38c42b440d786ae)) (q (w 0x35c11685c31e96 0x7940f083030a8e 0x7861f2877a81af 0x16922e1c4071cc1) (w 0x152c007837b0b6a 0xdc5fc83ef0652 0x1dea01bc54707be 0x152410183e506ba))) (q (q (w 0x9b431480370a9a 0x159451a822d06ae 0x170c06983030ad2 0x169201bc54701ae) (w 0x18341168f1d0c7a 0x3c31484a704da 0x152c6b783ef0652 0xd5c1f082030a9a)) (q (w 0x151c2e180d30606 0x348406b80370806 0x129c52f40378a8e 0x80c1f7854e81a7) (w 0xd5e5988a9681af 0xd764298e5911c1 0x7821bdc1ff1ab9 0x1ffa1efc0f501fa)))) (q (q (q (w 0x214a1f0c7fd0052 0xd1a31ec8510052 0x23b21a3c60d0ca6 0x25ca306c8551a66) (w 0x2c8237bc23100b2 0x1c1602c8231126e 0x28523bdce2110b9 0xa44714937932a)) (q (w 0x8c44b9499591aa 0x1bde37b81e0944b 0x1136229844d1935 0x38d251ac1bd0791) (w 0x297e2c88c9b190e 0x336c2b382231479 0x2c862a381f91ade 0xf92598c11b181d))) (q (q (w 0xcac1018325060e 0xcd477c83369683 0x2f8679f84b69723 0x303e70682bf1b51) (w 0x185c2f980d10cb9 0x26ee4dd84b481a3 0x2c8a643c1690339 0x49474e4b238cde)) (q (w 0x2bde0e38af69a07 0x3312690c1c31171 0x15dc2c74cc58a2a 0x133e09084ce8b1f) (w 0xdf26aec1e51da5 0x187c676437d836a 0x2af60e68abc99db 0x1d0a1ecc3d91065))))))) (q (q (q (q (q (q (w 0xb1c037474393aa 0x60e0da818280df 0x254a419c5711d8d 0x3a44df4953834e) (w 0x27560d58ec4937f 0x3832013c3d7004d 0xf540034e0d97aa 0xf6e1ed8f12800f)) (q (w 0x20743de81f50561 0x203407388788563 0x3adc3a5869a8f7b 0xdbc49783e7095a) (w 0x1c8c6db88de8e97 0xbce28682f29c43 0x17ac2b382a31b49 0x19b43128cdc9c63))) (q (q (w 0x29fc151856699bb 0x3c0f04e358c02 0x39860b581671cb3 0x151c76c81f91e65) (w 0xbc2f082589d3b 0x7e474e8b210a96 0x18d22f0c5471db2 0x3a6a273c61909ce)) (q (w 0x2c860a38145020e 0x38723afc47b0ebd 0x1ac03186911d36 0x148c5364b219642) (w 0x1a3c1b782f91ac2 0x25dc25780251b0e 0x31cc3b4810f021a 0x140c24e8c2b1882)))) (q (q (q (w 0x624141803a94db 0x3106221844111be 0x22644008ebf0721 0x35e40d181cd038e) (w 0xcd21c8c8cb10aa 0x239a1a5c34d0696 0x38c21a6c8d9170e 0x151c10181f90082)) (q (w 0x1d82020cc9b192a 0x248c65f84bf08ba 0x17043d14d878216 0x1a407281429c3b) (w 0x57c0278dbe80d3 0x39d426b81bf16be 0x163c2e94e31823e 0x3b1678686ec8b1f))) (q (q (w 0x180c2118d1b1a6d 0xa5c14f855c9a37 0x1fc4f48156853f 0xc2c59c8779126a) (w 0x25cc4ba80530c0a 0x4741da819f0212 0x6cc05841098366 0x59c79381568abb)) (q (w 0x9f412b49e98336 0x9b40298f2704aa 0x27a407b8779014e 0x5a4422819f02ce) (w 0x24ec2a040a78336 0x150649d8d2a84fb 0x259624e89651a7d 0x248c4a08d19197d))))) (q (q (q (q (w 0x34ae0f3899693d3 0x15c41fc863f1215 0x326a69bc49d041e 0x3b4e2248ec7889e) (w 0x18ee481863b0671 0x3ca435d854713d1 0x42c17c80e7168a 0x18144ba49e9893a)) (q (w 0x3bfe3348cd69df3 0x109c2554f138c0a 0x13de0b584f69e4f 0x2422204c30b0811) (w 0x3a1449b4f338e7e 0x24de19688450ef2 0x32a42d98573120d 0x242442f8f3311e2))) (q (q (w 0x3a142b888f89d0b 0x172c61d4e8590be 0x151c1968a7507e6 0x352c47f85d29e7f) (w 0x1d544bb87a1096a 0x3a642728f3f0ea2 0x169c1f385870896 0x32a42a38d230a96)) (q (w 0x231448081e7043a 0x12745bf8e851212 0x3ccc478885f05f2 0x120413d85d69e7f) (w 0xd3c30e8243140a 0x1cec65485ef0b4e 0x1a2c47c88c51202 0xc746a580e901c2)))) (q (q (q (w 0x1b9c38187a10632 0x23143ac87510eaa 0x12745bf8e851212 0x3ccc478885f05f2) (w 0x1b6a13dc8f91e7e 0x1be437f83510dc6 0xd3c0ec831c869f 0x13460a8c390e76)) (q (w 0x28fc61d8207137e 0x245c1f981010a8e 0x203479f827b14ea 0x12744628901155e) (w 0xbe41968e8510be 0x3d240bf427b91f2 0x6cc74c8a2102d6 0x36c6a58421086a))) (q (q (w 0x240418c831d06ca 0x38b4260434f918a 0x248c4e78d19160e 0x127437c87011252) (w 0x175e5388c3a86a3 0x152c22583f10012 0xd441a781e71a46 0x27a437789bf101a)) (q (w 0x2314480821d0a8e 0xcb442f849d0972 0x146428d890905f2 0x23e413d8f3311e2) (w 0x372a13dc5c910f2 0x25dc59b834f960e 0xd4624e86df0dba 0xb24452896f1349)))))) (q (q (q (q (q (w 0xd4412185ef8572 0x26fc406810d0d16 0x23144808b871066 0x103c42f820f1d0a) (w 0x23c443c82f904f6 0x288a36dc49d1e66 0x34da48bc8450cd6 0x229429183bd069e)) (q (w 0x92403987eb122e 0x30e434783510bde 0x20cc1fc880d021a 0x24244628901170e) (w 0x103c42f820f1d0a 0x127479988f105f2 0x1b6c42f81eb03d2 0x315a13dc87904f6))) (q (q (w 0x325c484434f98aa 0x9ec1dec90706a3 0x1e8c0ff8f3484f7 0x32a442285c10bdf) (w 0x23c4484827b11f2 0x3ccc25c8a451e66 0x5ac62f46db9212 0x2e1c42f48798c4a)) (q (w 0x43c4c749178db6 0x3a440af44018802 0x1cc3f581bb18ee 0x184c56a8a8d00be) (w 0x3a4471f88328c27 0x6ec6fb81010296 0x2a3402f80730fd6 0x245c40683f90c26)))) (q (q (q (w 0x217c13d86db041e 0x9ee79988f11212 0x242413d8c97120d 0x22944b78ca684f7) (w 0x242213dc84504f6 0x184e484895d0c22 0x2dea36dc4491935 0x196248bc6670b66)) (q (w 0x7ac348498f8c4a 0x9ec084888e934b 0x24247998a468213 0x442084c10904f7) (w 0x44608489091202 0x237a4f4c3b912dd 0x326c2a58f4903ea 0x223a522c5471c42))) (q (q (w 0x35bc49b81e71382 0x292a49bc0db01e2 0xc4449b8a4509f2 0x24de2a38e1b101a) (w 0x113c46f814b014d 0x288464d844d0b42 0x19440d9893707ce 0x23e465485470c2a)) (q (w 0x23c4188849d0ada 0x18444f48f330b92 0x203408889090212 0xef479988f10902) (w 0x21144ae8376814f 0x4461dc81091212 0x386c3bc89f51315 0x23e4700821d0a8e))))) (q (q (q (q (w 0x1fe40d5856d0fd6 0x24044838111114a 0x23c44848109101a 0x29e05383511e66) (w 0x3ca45858d191b59 0xd461dc8a9c8223 0x29e053813704f5 0x9ee2a38e1b1d39)) (q (w 0x3ac483856d11f2 0x42405380051202 0x4264848c971212 0xdde03f80790ef1) (w 0x2bd21dec1bb1661 0x12dc259849f0942 0x270608c8c7c926f 0x136466f49e989ae))) (q (q (w 0x235c08488e51212 0x235c08488e5023e 0x39f447c4a4b8366 0x142a54ec207041e) (w 0x23fc7564aaf893e 0x14b428d85190842 0x24bc55386308a5b 0x155e4c1855691ff)) (q (w 0x1562585c1a91799 0x2b425bdc5ab0416 0xb240d48e8b170a 0x2dfe24087f30472) (w 0x2fda5c2c50310d1 0x18bc1ab4bf787ea 0x12040d48b7f159e 0x26e433485a710da)))) (q (q (q (w 0x21d42b982c90c22 0x218c0028137192e 0x2e1c43780751dea 0x342a5bfc8610216) (w 0x14b260ac36905fe 0x84c62bc97d1c0e 0xafc6ff84c50e3e 0x1c7a109c1a90216)) (q (w 0x1daa62bc10b18ae 0x38cc379852d003a 0x84c08581a9182a 0x1477a886310c2) (w 0x315a00ec87110ca 0x7438b871b0436 0x1443288710352 0x21840858ef510c6))) (q (q (w 0x86e0858362803b 0x7600e873f10d9 0x79c51f87bb1a45 0x289c1248e0b040e) (w 0x32921b1c0751416 0x1444749821d0b8a 0x189432d8b650a7e 0x1f5477f83b50c0a)) (q (w 0x1c6c1e281a3034a 0xb2411c87390fe6 0x1eee3348ef510c6 0x34fc77f83b515dd) (w 0xd8c124886f040e 0x1d43dd8753144e 0x21a424e801d0ae6 0x218c16487390fe6)))))))) (q (q (q (q (q (q (w 0x26f46f447539dea 0x21a43a9884701d6 0x1ce43f98871003a 0x15b470b401d8972) (w 0x2b6a3a9c86f18d2 0x2ebc4c78e9303ea 0x151c76e8669043a 0x741c988150ea6)) (q (w 0xa140e78ae48ea7 0x1f54239854b18c2 0x175469485db0b0e 0xa1642385730592) (w 0x1e7c14285a71371 0x218c164854706c6 0x1ce43f985731dea 0x196a142c753108e))) (q (q (w 0x1eee00e83930cd2 0x3c4c572cb8b1949 0x2dfc00e83930f76 0x1d4c42387f3050a) (w 0x1c24259401d8e72 0x7464b8874850b 0xb6617282d8803b 0x7600e8cbd10d5)) (q (w 0x208a3a9c7090de1 0x3c343478e0d1d02 0x33240a280df00c6 0x1da439086c5125e) (w 0x123ddca790ee6 0x208e00e886d170a 0x20ca577c4231e61 0x146457a847d0602)))) (q (q (q (w 0x20844b48e870a36 0x140c432887110de 0x21b4240849d000a 0x25c45e0447d803a) (w 0x25c641985fb0bfa 0x15fe2bf8b791875 0x2d96281849d095d 0x28be3b485f5145d)) (q (w 0x208423e820f0b05 0x21ac00e886d10de 0x218c30a886909b2 0x30a461d447d9dea) (w 0x2b3c0d587d51316 0x27d42d386510c9a 0x11f410e85471952 0x21d424082c90ae6))) (q (q (w 0x218c19686110cce 0x21b400285031dea 0x185426c8869003a 0x326400c447d8472) (w 0x1f544c5811d0812 0x194456781a30356 0x151c65489f50b4e 0x3bd44318611043a)) (q (w 0x120400288690a06 0x6600e886d10ea 0x25cc3028207171d 0x20845d4811d076a) (w 0xb242b9801910de 0x11f44308c9710ea 0x744368ef510c6 0x6630a84d910d6))))) (q (q (q (q (w 0x218414cc2991355 0x2c4c02a856888fb 0x66c0d081bb126a 0x11f419683d101aa) (w 0x32a470d86510c9a 0x15b4437821d0a8e 0x1844075866710ea 0x21ac4348019108e)) (q (w 0x21b4315887109b2 0x6630a8005003a 0x169c69983630f3d 0x15cc16484811952) (w 0x137a1e8c84701d7 0x1d7a23ec615003a 0x21b22c1caa50ed2 0x3bd4431801d07a2))) (q (q (w 0x13246a443d18fe6 0xe5c6ff48219356 0x1eec46386ed057e 0x1dcc39088291be2) (w 0x29e43b4892f17d6 0x208443087bb8352 0x21a44e5887507a2 0x2194438847d1046)) (q (w 0x21b43f98615000a 0x151c77a8863003a 0x10444e243d18032 0x10461fe8e9b1152) (w 0x11f628c84a312f5 0x24d600e8019148d 0x3c842208a4f1d25 0x181c2f485f10b72)))) (q (q (q (w 0x165474f8ea305be 0x199c40a8cd3175e 0x21c443087bb10ea 0x21b400c87f310ca) (w 0x208c77a8863003a 0xf92430c00510d2 0x7d40fd8a150256 0x166c304855106c2)) (q (w 0x19721b0cc971442 0x1d0c10f85c714fe 0x16842a8459b9712 0xd84211859b03ea) (w 0x282c3ea841707ce 0x283c3b5805f00e2 0x21d4240856d14f2 0x18ac40a8861192e))) (q (q (w 0x643f981a9000a 0x3bd4431801d10da 0x21ac41183d110de 0x16545b64361926a) (w 0x20543338cd3175e 0x120424188750faa 0x1d42b88a0f08e6 0x1fcc0d48361108e)) (q (w 0x218c00e886d0032 0x208c1e8886f1dea 0x381465d858c86c3 0x1e3c21087210f92) (w 0x2f84208874d139e 0xff40d4847b081a 0x1634702441187ee 0x134a2cdc78f0842)))))) (q (q (q (q (q (w 0x17f424d8c551de6 0x1c24378859b160e 0x24dc5f58cbb1d36 0x1c843878977125e) (w 0x104458587730ed2 0xfdc1fe83f30352 0x74436882310d2 0x21940028ef510c6)) (q (w 0x1a2c607441190e2 0x1e8449b80e501be 0x1db43908977125e 0x15b453c87730ed2) (w 0xff41fb84110902 0x21ac411886906c2 0x6a41e8886f126a 0x219443880190fe6))) (q (q (w 0x218c002801d10da 0x100c6ad40059dea 0x9b453f8a608033 0xabe09882ae803b) (w 0xd8626985630cb9 0x36021e8c61f0d01 0x3d2414744118b4e 0x12c607b84b08ac7)) (q (w 0x17e419b8c2f0ab5 0x1ab22cdc5fd0936 0x2fac4ce4743872e 0x1fce2c58efc8fab) (w 0xa40acb231e21 0x30e434884a51a7e 0x1cf61f9873c8007 0x35da2d1c5a31c1d)))) (q (q (q (w 0x107a411c11f0752 0x41c7a8441f80d6 0x18cc13985d4908f 0x10b62168f4690c3) (w 0x1bb2431c11f02b1 0x2ed4786813b0696 0x1600288768697 0x21960bf8169195d)) (q (w 0x323a434c6e7048d 0x2af476f486b8a8e 0xafc553486d95c6 0x2474643486f933a) (w 0x3bda170c8bf05c2 0x42446b48718602 0x12ca43bc8e510eb 0x39c58c49358a06))) (q (q (w 0x1af42fe89849357 0x261607388391e7a 0x291e099812b03c1 0x2986026804b0689) (w 0x35ba552ca4b1019 0x1cfc4424aa78a8e 0x220418f8503157b 0x223c1b7800501b6)) (q (w 0x140f38d0110f6 0x2a9e7118aa703f2 0x256c22781a311bd 0x35042c387230b4a) (w 0x76a58cc00506de 0x76e48c854b0516 0x1bf406d8b190366 0xdbc44080d50a06))))) (q (q (q (q (w 0x21ec445888f000a 0x3ac44549199092 0x80c6a04b1990f6 0x28842d283f10a96) (w 0x9941178a710846 0x151c6d285670aca 0x1da469a8a4496db 0xf9c1f88d4f0892)) (q (w 0x29125bfce9d0a06 0x161c2278a690346 0xdbc5bf8c9b1442 0x2a9c74e8481000a) (w 0x2af44478503169a 0x222c2a389d31c36 0x2a9e43d8881192e 0x2a9c5c2cdfd0fe9))) (q (q (w 0x1455e888f10f6 0x151c64b8e1b1d3a 0x184433589d31102 0x2e3e6d783c6954f) (w 0x1fd2520ca41096d 0x2af430a84d91632 0x2e1258ccaa71092 0x21ec58c88811232)) (q (w 0x325c308866b0c9a 0x2af464889d3111e 0x24660028aa70a8e 0x36c1bc81691265) (w 0x3a5c78383e71152 0x323c13683050c52 0x6a458c85b50b6e 0x220403a8d0110f6)))) (q (q (q (w 0x185440c84d90fea 0x21242a38abd1922 0x137a2dac919154e 0x170429088190bde) (w 0x151c64889190b6a 0x224a2dac615157a 0x169c24085730432 0x220210cc5471922)) (q (w 0x274c44785b50a06 0x136443b45b5957a 0x266465145b78c2a 0x252c3fe42318462) (w 0x12041648b8e8c53 0x217a40cc85111a6 0x1d2c566491981d6 0x360437e879d0e97))) (q (q (w 0x1ff428182c906de 0x1c163828ca29267 0x45c30886510681 0x266618585471922) (w 0x148438281e109be 0x2032382c615192e 0x16946a04aa78b6e 0xd1c0b684d29633)) (q (w 0x291c0f0830b0952 0x151c64887050b86 0x131c1a0416d992e 0x34c400e8b890c16) (w 0x37f446943478a8e 0x7941a344c7920e 0xfbc64d85a10c2a 0x70582da)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,37364062767750901858131376535997798576900618108932),(2,1474612),(3,6287759928510736227634058669236230),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,8523409190181364228249),(14,8338874177855457427618),(19,51177002013390943920313896783812116486),(20,16979255381),(27,15503646901),(32,8892402629997193773237),(45,16175128711),(48,10330424401798990340103),(52,10330559509787341668357),(55,2398355975300804952081),(74,8707854109071898083461),(76,3023159),(83,1134975281657454645),(85,1040455773099253903),(88,120409275236502),(93,7674638256168252833927),(97,846779399838072836206316535812),(98,12544200348019135275027),(99,130869245464505973024653331),(101,1491011),(104,13208724508332184625222),(105,1139534965237276850),(106,9224389968030521000091),(107,1062973770632175749),(117,75264155175732808507531289),(118,3099161102320341663748),(119,25389877416324768745963524),(130,31435871731111196889497625),(132,138546787311701),(136,38386042418287129646303265330078859284),(166,69823472825457370843062425),(178,155037515333659),(182,1121523313090265185),(188,633893309866034219464864678024),(190,100617461899397),(193,8117414150535740702804),(197,11806353092076256960529),(203,7010614031154278482062),(226,9445746381770938720418),(233,37782842860965802996572199),(234,16712081601),(235,129757540352197),(236,84122706968597),(237,1017908634280214676),(238,12544348973408069525524),(240,131951194325124),(241,12282257558),(242,163),(246,1315075283132653572),(247,102769467948633578021421093),(251,824258248953725061),(254,12148121733),(258,810742502202318980),(265,170159960956085298319662338306328173600793),(268,911223010018767224268277489672),(269,11843201538727830822919),(270,16711999695),(280,127006345191559),(281,819750800968704134),(282,1035923583082487942),(283,1035927981531652230),(285,1072075721353374567144484126761),(286,51511966233326938280240015013868511241),(288,15839035461),(291,732948758678933967724783665156),(294,136349710737557),(297,1017908634884292744),(305,1806001728584532012),(308,77380144857956366622785709),(309,1135012671898681519),(310,102266259734690),(312,96725429056282854917668884),(315,4169401060404111065105),(317,1135039062996328617),(318,9445746394417134690464),(322,1002834193910409026763430764550),(324,8117297060244500955284),(326,4868293345967529398097962876371080),(329,13577312602188096593959),(332,9187519004480456024233),(333,16778911919),(334,84672664223886),(335,13208337187766832455727),(338,105016045478050),(343,1153053460432142519),(344,8523260553798924574784),(346,16779059393),(349,14905446628855839596585),(352,31435650401719606072344584),(359,18610368442077862137924355328336510980),(364,1085469776657268881),(368,7121240438657111957646),(369,16174817442),(374,8855301950424768430248),(376,8855301951524280041616),(377,140752589643984),(378,99517144965267),(391,837769598330101906),(393,32039670540121858879045636),(395,8782540869556344792471200375939080),(399,37782326446705681499455508),(413,279807698175894996663237214240),(414,968382783818195111),(415,1040435979809603719),(419,8523373161382734561442),(421,421967748591700401673930221954524130746377),(422,69521499733009299931471897),(423,3456759802611396243640586916833859183545827332),(424,16711688316),(426,139100905013300),(427,279794096136858633875023380488),(429,860284847150874779),(430,6004187518583481351833409825325064),(431,105015844151461),(432,75566387090065758589608086),(433,15533198898755191250969),(442,99517748904069),(443,9297848144166682435708),(445,1017926228882399405),(446,824253300681654417),(447,68009198643311589585002644),(449,123708011520162),(450,16980123821),(453,139104395632802),(456,188589250697791827050864265268632258307645452655001638),(462,7121267466852751392918),(464,10920940888539839766533),(467,1153027619291414681),(469,100617461874836),(470,136905171460322),(471,12819202210),(478,84122572824711),(487,34155733486817281692606484),(488,9482756993748729331904),(489,9445602263833949544608),(490,548888),(492,14648255077280829849604),(493,51509734982558371181429147004546760708),(494,837766848812695697),(495,131953543258246),(496,139102583455768),(497,950348591616016516),(498,80273342496881),(502,1459212463857246212),(504,13691822212),(512,257522661627167870578587910151),(516,104465886814355),(517,126457663250566),(519,3800421137435417001991),(520,13577880060690088460329),(527,12101532530699741110277),(528,15053020595190753755202),(530,14021056788619625930829),(532,2150098845719631841347876782391300),(533,139098019905668),(534,140753596367067),(535,11806353092076122742801),(536,37781330218940160975044630),(537,34155991763780351859884040),(539,99143871166979901547937796),(541,14021056788617746849869),(550,15503827085),(552,1013428677172789389),(556,13577312602189103489072),(557,13577312604388730724400),(561,4169256927621164466193),(566,15436669071),(568,7674777877104563585159),(574,3579082731498989207584),(575,12987016787981905797152),(583,257522661221262924919569956886),(597,119861130453138),(600,7969714099905612619909),(610,19647332212727234408218646),(611,76171181577333507533217817),(615,7969961814378463568007),(627,1711436584253612092),(628,1531276106215890964),(630,10920940892388331929607),(633,1135030266232406171),(634,19647332235247982129578004),(635,137454054760658),(645,307043285808320561773151920194),(654,1157557611426275524),(655,32040039506532928642973762),(657,14905446628856175190060),(659,16644562998),(662,8276094665860639745236720230613024),(670,136354543108289),(672,1153045214162247887),(674,27112816739),(683,487303126885849985666127102890797844348972),(686,120409275179158),(687,7181353014),(688,34153925476212827893211156),(689,8707750515283405938852),(703,69823804974949733726748809),(704,1076487317018214562),(705,37783433305407045442838560),(706,16980435031),(710,1639371844329504812),(711,61147003104704681136526135748672733228),(716,8892262985418631422092),(717,886458767811920793275585716262),(721,1139531665762648237),(722,1135039063399170220),(726,262474421489161483201370275844),(727,1648379043718619182),(728,1648378493358686254),(730,136904701296694),(731,138555176460412),(734,132506655056079),(737,1040455773166428295),(739,1080995317645164718),(741,13691822215),(747,69823804974949733726748806),(752,1085494515937386658),(754,9482761485249768923272),(755,1153054011731607725),(759,99517480583321),(767,1544801748974714930),(774,7464521013068716198425680304275521),(777,16912449600),(782,14610330271413866733609),(784,9150274191577006022788),(785,1261043631469527057),(788,136901479268376),(797,279793189258058012312113192982),(798,139102583586856),(799,103669226418631032005124134),(800,1157564207623217321),(803,1540282755446136851),(805,6752314572629116993681),(807,972865490711134229),(825,139104932995260),(827,16980516957),(828,136905372737751),(829,1585320401322909713),(833,1751936540138848260),(834,104464343285907),(835,1769950938648330244),(836,62870046267194771252543621),(837,1787965337157812228),(838,124824616366432827151122451),(839,1823994134176776196),(840,1842008532686258180),(841,7748447747163028619411),(842,15385147558008749203476),(843,990895282853150867),(844,124258572869796),(845,15385147558008749203492),(846,11843318661460032880688),(847,98967322140813),(849,1010196854899879905402200621122),(851,3481873),(852,3514641),(853,3547409),(854,1751958533056086060),(855,1769972931565568044),(856,9335043388883439091857),(857,9150512914246113951894),(858,13208337187768711176199),(860,945856537129287827),(863,3449113),(865,3514649),(866,3547417),(867,3318043),(870,3350817),(872,3252517),(875,3252519),(876,252559716987521837668862312452),(877,129757876035789),(880,2892073),(881,3481897),(883,3547433),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,3210102794234831904775),(888,1819512527466643500),(889,1842030525603495980),(890,10330568524684251570196),(891,8855477596308196442244),(893,37781330218940160975093792),(894,4612100396326377136148),(897,3547445),(898,9187518998432538091617),(900,14942245541958624911366),(903,3547447),(906,9482747909024709877845),(912,3547457),(913,138554573168781),(915,3252549),(918,3023177),(919,8338919220998489505940),(920,2941257),(922,14942340130748496445506),(923,127008023134343),(924,16711950489),(925,27381252195),(926,118207566995527),(927,2040033),(928,1896082519909613618),(929,117571946960034927953240108),(930,10920940892388331929625),(931,27808430157955459302195208),(933,1032479775090453857696618029077),(935,1337626268631859208),(937,2150145887743171632728846970822662),(939,3514711),(943,1585320400853245984),(944,32040076422541273222185026),(945,29319919527918515348176916),(946,756685010740740136),(951,31434654160421843571621896),(952,80273342496852),(954,1945622115810689074),(955,864771401797632064),(956,1134987379439861884),(957,136355549347945),(958,102770058275970783923052564),(960,3481959),(961,12138426031493557567526),(970,963850593599782998),(971,4169401061503622692881),(976,3481969),(977,99517480665250),(980,1315111018065862660),(981,1477242804748230673),(982,981897982155882520),(983,1008886589873487968),(984,84628386433217748785111057),(985,508966136084504593),(986,51177427936563469212387987540404125700),(987,136354073264332),(988,7268841412844082880644),(989,20771479608897131327089916211506896921),(990,9297969744653746610197),(992,18135842874288826065534996),(993,1589788262325731348),(998,89464680084040121072164881),(1000,33853944816841031409844268),(1002,517249969057423829932858075905109684240428),(1005,1153045214162190481),(1014,1000352269977598010409617891360),(1015,1153060604505948184),(1017,13577366650331427348521),(1020,761166618121920597),(1021,824256599887724694),(1027,118761685328007),(1031,72241841135667322746634374),(1033,136903627645081),(1034,132506655047873),(1035,1040455773099180166),(1036,4868194285979045762537277687824416),(1037,16980582463),(1039,10330469437794794242065),(1040,9187518999532720808105),(1041,968387732291453081),(1042,8301732974134400450693),(1044,4612194975767178092576),(1046,62871226962398830050476096),(1048,139103724478633),(1049,3800421122591674408982),(1050,990879888884990013),(1051,1337599329254555670),(1052,10330559516384881221654),(1053,31435465893740974772355080),(1054,15101075618),(1055,16980492513),(1057,12544848946634322255954),(1059,1261038133911388167),(1063,19647258416744840498020384),(1072,7708226811039982178460666365280301),(1073,7969961801733610045576),(1074,477902286077293923822149443724),(1075,12987016787981905698841),(1076,1072144329443128163047143702532),(1077,132506654777517),(1078,544751954929962657785800917128),(1079,18112881600840249774432616872984059948),(1080,262463237633895815541051154436),(1081,8302025743848468701344),(1082,16912449623),(1083,16913186940),(1084,1080990369104511136),(1086,118761685926023),(1087,32039855025580842439712786),(1097,12101573076292473487368),(1103,13614165527149926465544),(1108,27808430103891370167140360),(1110,31435650392705808942235656),(1112,15384967400829514850324),(1113,11806479192865823432736),(1114,2150190453584585897409895756611588),(1115,104463940657302),(1116,932349587208978577),(1117,17181941950),(1119,869296994543485073),(1121,136349240836228),(1123,14647012062339038109700),(1128,12101573063096387575833),(1135,623988277804270929959900577932),(1141,1008926177124515936),(1151,567611759686290798621655510148736522666028),(1153,10920981424784978264089),(1157,1540287703718486098),(1158,12618036870511105556559),(1159,14610298737421724516418),(1160,2892057),(1161,104465887043734),(1162,2535563671855448907461402672087084),(1163,1121528813870104673),(1164,5111783784081449813473691047567385),(1165,114860497212369227316109380),(1166,106115691282594),(1167,11363577188362718978073),(1168,11363577188362450542617),(1169,3383639),(1170,140754468700322),(1171,1481735960290443286),(1172,3383607),(1173,18740379517029239962648584),(1174,25691961310803128658108438),(1175,3416445),(1176,37783101264017566625923104),(1177,3083235778921088374203098803281944),(1178,12544348973407935283220),(1179,102762605791365006471888902),(1180,10330568524683647590420),(1181,1153040266292764879),(1182,309519165997544756919495245870),(1183,34155991642168315493908497),(1184,124830114288837714772418585),(1185,139104932954332),(1186,1531274456680013844),(1187,118761685926041),(1188,13208364209916567248966),(1189,136901479833684),(1190,1387141674538803220),(1191,3121521),(1192,309521886228302930912586989648),(1193,3579082717201176887313),(1194,12550668438),(1195,87970997067791),(1196,3800443658184345960468),(1197,309519165960660268824102510624),(1198,141303955292224),(1199,124825649627337670324174870),(1200,139104932823228),(1201,1265573624208392224),(1202,3800421139085556629524),(1203,111229919670204060412805168),(1204,34155954870293305429254226),(1205,16980582616),(1206,1139540463332327612),(1207,17247993920),(1208,31435871731111196889522198),(1209,12282282134),(1210,12282380438),(1211,3416405),(1212,89464680079549715785760804),(1213,29319919527919614859722784),(1214,3514721),(1215,1445708812874547232),(1216,34155733495837676966060064),(1217,279808000370424893023302664236),(1218,309514329408655926586499080214),(1219,3449173),(1220,140754468831420),(1221,114359478132871),(1222,118757524684936),(1223,17181663422),(1224,2629943),(1225,855768051907453070),(1226,16980574422),(1227,11363577185613537116185),(1228,9187518980836862091361),(1229,3023207),(1230,262470492037476332793191841836),(1231,1085471975949099180),(1232,824256599686299783),(1233,12617949331),(1234,123615100264526885496700934),(1235,855784545856987271),(1236,123708011364494),(1237,4612122914324513988633),(1238,1441256888481480736),(1239,972861642219094152),(1240,84122639433780),(1241,864795044452089920),(1242,3416373),(1243,1153060609002676412),(1244,16712057063),(1245,25692699239116721896062996),(1246,1121523315171057833),(1247,3136315816840482070533),(1248,118761685459091),(1249,111233277801785856627122193),(1250,29319845709414273399390228),(1251,139100503318681),(1252,864775251229179968),(1253,136905372786914),(1254,1261043631469543441),(1255,3514709),(1256,1391659019605147668),(1257,2072825),(1258,3579082717203525869585),(1259,3383655),(1260,116010759012502),(1261,9335119967121145446562),(1262,1153045214162190489),(1263,4169401036213244305413),(1264,84122774044758),(1265,84122774044756),(1266,10939973686),(1267,16980025491),(1268,123709487784083),(1269,3121461),(1270,37783433282875301464260644),(1271,1445688469291941908),(1272,9445602263832338890897),(1273,106115154460822),(1274,1080988170416955598),(1275,12101573076290661130248),(1276,141303954964544),(1277,2531625),(1278,113811198836890),(1279,972865490711019653),(1280,257520847020840731086673985561),(1281,18135916674775919785852948),(1282,2150098843603716459575852614696964),(1283,11438107356452339728422),(1284,13540387581146570522690),(1285,3449161),(1286,3910993502292410744876),(1287,31435650392705809076453384),(1288,756683909819277361),(1289,17181941998),(1290,824253301151514774),(1291,8782540868951955669640180626825224),(1292,3456759802610970310560007358970267057571020804),(1293,8892267488468502978696),(1294,15167496261),(1295,262470492258846274375257702404),(1296,1135039062660972740),(1297,140750441693329),(1298,127005875159175),(1299,3449129),(1300,1265541735216627734),(1301,117661570228367),(1302,16712081633),(1303,1589839394113216572),(1304,37783433305411993916276796),(1305,37783433305410893599178784),(1306,869299194305052825),(1307,1387141674270367780),(1308,11990861078954968186946),(1309,7674566190327542120583),(1310,103915996954786),(1311,15503769766),(1312,1481734860644581396),(1313,1040455223410442393),(1314,5111761501162661444294021790040212),(1316,12101532540045590077457),(1317,138550613057660),(1318,500914421643819640010504582637496452988972),(1319,14765744338),(1320,16980336855),(1321,1949883),(1322,139103389196452),(1323,1396149973036736550),(1324,139100905914530),(1325,26297272838395678129823769),(1326,936832844864536709),(1327,139104396042461),(1328,104465886683271),(1329,132506252443793),(1330,15385602478745248481300),(1331,12101573072442370629649),(1332,37782916796576829731733536),(1333,15680241429891131383856),(1334,20771337609746078179427951923587112992),(1335,1396220891536728102),(1336,117661570228358),(1337,37783433354950489835978772),(1338,1540282755446382662),(1339,19647332235247982129446932),(1340,1585329197751697440),(1341,123159866179671),(1342,37783433305411993916112928),(1343,138000387637410),(1344,16710983744),(1345,28412966863738020437475350),(1346,14020088513050473668653),(1347,3514697),(1348,2695465),(1349,31435023104310517017395208),(1350,34155733387751284634075144),(1351,1950076232515354632),(1352,140750441808034),(1353,3121493),(1354,68310359903299754909147156),(1355,11806425149670160670752),(1356,12987016787981905371153),(1357,114860497536637747409420373),(1358,9298244448833222549543),(1359,1153045214162165920),(1360,136349105725449),(1361,4612100396326712680473),(1362,138550612819992),(1363,138555176222744),(1364,139104932503714),(1365,1531305793096949828),(1366,11437373169107428777991),(1367,2515298597341762042042911885500482),(1368,15975348768584749072392),(1369,475423382946137693177195593753),(1370,8117414164280642797713),(1371,8523413677835724071074),(1372,12101573072442370629640),(1373,12101573072442370629657),(1374,136901412257846),(1375,1711436584052219964),(1376,93700274433818185980854294),(1377,1711498158918287452),(1378,3099219650764966346758),(1379,69823804902881143901438114),(1380,15680241395802042581017),(1381,1535784652907249672),(1382,15385147558010427047996),(1383,279807698175895011507852148768),(1384,279807093712985204193264795680),(1385,116010624778388),(1386,141303955292272),(1387,31435023104301719850500104),(1388,7674638263316085088398),(1389,124258572673188),(1390,756688860172288040),(1391,15502729255),(1392,15384967400829044949012),(1393,106115557081250),(1394,8818579599613347905704),(1395,99517749108884),(1396,11363577184513824161817),(1397,16980582641),(1398,3481929),(1399,138553499295951),(1400,8707709976289488437393),(1401,34155733387751284633968660),(1402,32039855016569794759639046),(1403,990895282383364229),(1404,1139548159443697837),(1405,137452846563503),(1406,1040450275608117380),(1407,29319845686869884097691656),(1408,139103388934308),(1409,1531332180906229780),(1410,27808503967441504128147476),(1411,1531277205324841037),(1412,257506036793998641153001570312),(1413,106390084249001693230407705),(1414,1076464776828543126),(1415,136903560200289),(1416,26297162157928486757777430),(1417,113260906021007),(1418,12282405014),(1419,27808430166941764950343700),(1420,76171182090802696644034728),(1421,1531332181376016466),(1422,10920940892388331790341),(1423,2629913),(1424,123622995615119366364069913),(1425,16174932161),(1426,140754468847806),(1427,26296165957179615255666708),(1428,11437445226701668032534),(1429,1080990367291875392),(1430,124257968726189),(1431,1261030437799796758),(1432,720660062952104071),(1433,19647258394216945212899336),(1434,9335174030108284944436),(1435,15237479035876493942822),(1436,16779165879),(1437,1261030437799796756),(1438,104464343220247),(1439,1531274456545263621),(1440,846776245681176689),(1441,3023129),(1442,10330559516385485201430),(1443,594278926303732231058777817224),(1444,16980517052),(1445,69521019978091384634785926),(1446,16711868569),(1447,7969808689242353901701),(1448,1071983720074371111),(1449,8855513642148115456150),(1450,837764099563708551),(1451,720660063086346249),(1452,720660062951104521),(1453,1040455769877504071),(1454,968371786755506323),(1455,972865490711134341),(1456,139100368961689),(1457,16711950529),(1458,12544348973408069525572),(1459,487341180580491557492088282609732657807376),(1460,1711436584522055740),(1461,6287809439765484010379097906970646),(1462,76171182144860737861238952),(1463,106115154460838),(1464,103366240837765),(1465,1153060609606951100),(1466,126458199326803),(1467,1080981565830127687),(1468,127008760733831),(1469,108203030288100962167283753),(1470,124807187701924),(1471,23021327191839187805469476564527577989587262898236),(1472,124806717800596),(1473,1153058956312453295),(1474,450656118093146690296769593397),(1475,463918594066292761),(1476,105015642783906),(1477,131403921899695),(1478,17180778559),(1479,279807698323392388059114111008),(1480,767611684168060962188527058950),(1481,69519986892868712599306374),(1482,139104932954285),(1483,8855301943827497287845),(1484,9335070422577039343748),(1485,6494006103054195196039),(1486,104465887043719),(1487,14429888659),(1488,589386673542727774707744133008072867201028),(1489,106115154362518),(1490,1008885487810977801),(1491,1396256630228049942),(1492,12282380441),(1493,12282405017),(1494,1153054011261550754),(1495,140749166706850),(1496,11437445226701466705942),(1497,1396163717401862163),(1498,1396149973036507155),(1499,1531277205727518788),(1500,344407297512230815017006220990160308666400),(1501,855771900198133895),(1502,2072769),(1503,10805051408),(1504,108202698242201285109932073),(1505,74961518311344329976971412),(1506,7674638261117061832837),(1507,131956831748201),(1508,911201249501394458749705191504),(1509,762659318920820336917485920260),(1510,12987070831176964505632),(1511,208924121587772),(1512,960734560909759639418044620804),(1513,3910998008641286946860),(1514,208915598762076),(1515,1711436584052031547),(1516,136353871487108),(1517,1085467027878199441),(1518,1396161518378606630),(1519,140750441906352),(1521,16980517102),(1522,1080943082923106385),(1523,1000352269977598010409483690016),(1524,940931148534558564588571697184),(1525,1711436584052072507),(1526,72241841135667322746634373),(1527,13208337187768711766095),(1528,132506654875838),(1529,1441255788969967648),(1530,12101532530699875459097),(1531,12101532540046865457160),(1532,108312969494662),(1533,76171551124778208997146814),(1534,15680200863405396246536),(1535,257506036793989633953746812936),(1536,118761684787223),(1537,1531292598890307652),(1538,136354877808745),(1539,139104865722574),(1540,9335115471767049961634),(1541,31435023095294520595759112),(1542,17181819073),(1544,7674638256168252850309),(1545,66800715491499987898056844),(1546,37781330218942360132517910),(1547,118210788769939),(1548,105014635184168),(1549,972895730904801415),(1550,140753462157510),(1551,2941239),(1552,140753663000738),(1553,1153054008443052194),(1554,14429905074),(1555,139104932954300),(1556,1126017567943016582),(1557,12987070831177568526368),(1558,138000857333908),(1560,29319919473846178935898120),(1561,1040449724711485590),(1562,9297978721614351212598),(1563,8194355942810861777645007886712854),(1564,14647106643980540108804),(1566,13023869716791220813832),(1567,2109625634075198725154377962881032),(1568,41874921398445464383484466132451131525),(1569,1153058959668330702),(1570,1139542662556950734),(1571,8523368657781697724548),(1572,14429905077),(1573,106397573658627413702639648),(1574,8117490733720645304465),(1575,1153058959734964386),(1576,6493974569610130817159),(1577,118761685925959),(1578,11437445232199360462895),(1579,3579439764325121099514802445084853701166964742),(1580,28317776302989068642130713966038496449290116964356),(1581,1153060606586691772),(1582,118761685901447),(1584,1062973768954421416),(1585,14020088513050138124341),(1586,140754200223897),(1587,1585329197751713884),(1588,16711950552),(1589,972878135564640392),(1590,7969961814378463568020),(1591,139104932782233),(1592,1540298698834763798),(1593,29319919527919614859411478),(1594,1873533183275270192),(1595,7969808679346279424133),(1596,34156139369260889183625233),(1597,1002765588071216758497387053122),(1599,118757524643975),(1600,1612350795918622799),(1601,972865490711117959),(1602,972895727750684820),(1603,104466155307150),(1604,14765203603),(1605,7674638263316085088392),(1606,279807698139001511263657599014),(1607,132506319233197),(1608,1121527164602957921),(1609,2150158270771006118239079124811820),(1610,15839584420),(1611,2040049),(1612,720660063086321797),(1613,15839584452),(1614,111229919670200760267186217),(1615,824251100920053800),(1616,815243901531111464),(1619,17181450402),(1620,136905171460193),(1621,1657456611449176161),(1622,12148162693),(1623,7121298999747663904913),(1624,11806208974137992618001),(1625,1855540226450571272),(1626,12282405037),(1627,4612122917624860639254),(1628,4612194978516762591264),(1629,114859759342597481028755488),(1630,16711950551),(1631,12617964804669589348377),(1632,137454457340082),(1633,1387141674270367764),(1634,9445872489157440684194),(1635,16980345025),(1636,10330613566177009647636),(1637,136904298954968),(1638,9335070426975085854852),(1639,93091900179186579986096153),(1640,139103388934277),(1641,17181843631),(1642,140749233717398),(1643,17181917367),(1644,932349588215693462),(1645,103366241099924),(1646,132506655138011),(1648,824254400864469145),(1649,140753663287486),(1650,68010194893606654997430422),(1651,31435650392699209456427016),(1652,99143871166979902219583558),(1653,32038674249289998237212676),(1654,16980222140),(1655,8892253978219376681096),(1656,37783470270965980770877486),(1657,16980517039),(1658,1121514515453911188),(1659,446468079780826202061856875920495798173762),(1660,131956831232041),(1661,761192459732680849),(1662,16980582590),(1663,7231938909799955103877),(1664,2040001),(1665,824242854582845526),(1666,3568273057008844520987282489614878585668354080),(1667,1130507972356915350),(1668,139104396001444),(1669,19647332235249081641074710),(1670,58337681351876472906924177),(1671,8744680027829260558468),(1672,140752589652184),(1673,138005421342951),(1674,118211594543239),(1675,31133234447846164322787348),(1676,767592648161374726387134816306),(1677,1130529964804464845),(1678,761196308224704647),(1679,77380144857966262831538351),(1680,1013423728363749521),(1681,15503753380),(1682,140751515803838),(1683,123709555318929),(1684,13577312605488242237457),(1685,11363937490076535529497),(1686,1135039063399170237),(1687,2695489),(1688,15503646895),(1689,111225344864159681416273961),(1692,120411020517526),(1693,1040432130579267720),(1694,1315075283132653589),(1695,1540287703248683030),(1697,1139535514053419196),(1698,720660063086247957),(1699,16980517084),(1701,15089819494550180372486),(1702,16980582575),(1703,15385147560759206117436),(1704,136349844816004),(1705,972861642084851847),(1706,1040449725517127830),(1707,571993285661066193087746924678),(1708,74961665921310322167300244),(1710,140749032390806),(1711,1080995317645107374),(1712,15385147558008279416877),(1713,131957436235919),(1714,120410953269398),(1715,1396146123604934675),(1716,13577312605488242499632),(1717,1396163716931960851),(1718,15503491181),(1719,15167946901),(1720,1648378493358686247),(1721,1135044010798653609),(1722,1918569481602930360324),(1723,968387732090126486),(1724,5111704542923278298332844489015432),(1725,11400479697451006214164),(1726,1747425245675167748),(1727,1157556511042060466),(1728,13577312605487772336169),(1729,1008890439305035872),(1730,16980582638),(1731,68623545455525960599561125613449699353),(1732,1153054010859167904),(1733,1639371844329447468),(1734,9224453027221464154265),(1735,14020088513049064382509),(1736,12986944728737795022865),(1737,29319919473864323226796049),(1738,824255500174696583),(1739,1121515609998917656),(1740,136349710721158),(1741,540419908405385789073630399235132445892629),(1742,13208337187768711299079),(1743,210469454010749894714980565017),(1744,8006742699890412036233),(1745,11363757328498919055401),(1747,15237573608719084118071),(1748,111225344837137533896097839),(1749,15827698275141298602004),(1752,7342659925882862485639),(1753,1022632168259496368033604354070),(1754,115154243070420634778779670),(1755,1067474069577007252),(1756,7969961801733610045575),(1757,968389931113570457),(1758,262472305979671137239970709570),(1759,65289927286972264288927876),(1760,6247145584145743035067464222392326),(1761,129755526832261),(1762,71945804071843358302318007261224648710),(1763,127008022798471),(1764,1918569482702643314692),(1765,119687567288493311217205314),(1766,79170474549257),(1767,1126030761008660642),(1768,1067476821242126496),(1769,75867696095160893629923471),(1770,8781690629361354981542),(1771,1062973770564927620),(1772,11437373172956055117849),(1773,968374537145335961),(1774,11437445230550093045801),(1775,129756063629444),(1776,12987070831177568526416),(1777,1035947775090065607),(1778,272378244514514778272236494870),(1779,12101573075742046683204),(1781,13691822229),(1782,103374594950219900188172295),(1783,972895727750684808),(1784,13023815693936053395461),(1785,109414158901383),(1786,104464813072519),(1788,127008761372879),(1789,968361891083747464),(1790,4612122914324849532953),(1791,11806353092076257017881),(1793,3837386685925652897799),(1794,1711436585126027349),(1796,118761685827737),(1797,10920940892388331913241),(1799,139104060407996),(1800,118761685827763),(1801,15384967400829514850329),(1802,8523368657781697806489),(1804,34155733486812333420478472),(1805,1135039062660685957),(1806,1076487316682670242),(1807,1387177408666705956),(1808,623994324093756124721187127444),(1809,139102583701558),(1810,10330559500991047294984),(1811,12101532530699741241369),(1812,11806479192865823432752),(1813,11806425149670295044137),(1814,2150175607069896720337866682720260),(1815,1711436585125765173),(1816,1013428127484100761),(1817,11806479219254303899693),(1818,9261337508718981775522),(1819,13577312605488242360365),(1820,96718677692073663508422681),(1821,33551602631941034418470978),(1822,1477237858758156356),(1824,3023157),(1825,215427258796966969311368495124),(1826,13208422760010325221414),(1827,124825428261900238379737129),(1828,14647097636781151133702),(1829,1531274456545263635),(1830,111225344837124888237309997),(1831,126457864577158),(1832,240188176051521727687334985745),(1833,16980385954),(1834,6936754982421592703121),(1835,2292169806059659504054935750869000),(1836,8855419053362740609158),(1837,118209782366374),(1838,1711473419906539573),(1839,11806425149670160539665),(1840,1080977173958058118),(1841,227056332455986),(1842,11363487112520941248532),(1843,89464532510089730620424200),(1844,7305658333200229924999),(1845,16175128774),(1846,119688268305299409180672066),(1847,9445818433866076258457),(1848,968374536742650001),(1849,1126013719048093846),(1850,123709488152729),(1851,140750441865369),(1852,136903762034840),(1853,14020088513048997437500),(1854,16175128742),(1855,140754267152567),(1856,8194885799283518799185743884771360),(1857,108202919607636518030991401),(1859,34155954847771458531885124),(1860,124826203002631686776643639),(1861,111225344855152482161532969),(1862,2545884882548090355718),(1863,1639371844329504829),(1866,7896021699202881994838),(1869,15089819494548301324294),(1870,127005741097092),(1872,7895895594564756512854),(1874,7895967656007152246870),(1875,17181368473),(1876,981897982156013608),(1877,14499438108649850052614),(1879,1585335794821341216),(1880,7637744768020833730696),(1881,7261830578286269596025549368918039),(1882,7231862348606625349765),(1883,14020088505352482988085),(1884,114859316620739711664037924),(1885,435612606275438937280907693534607654928390),(1886,14905446628856040955950),(1887,8264952076524132671509),(1888,911158025053409133867278262305),(1889,1540278906819895303),(1890,262463237744553761984097697801),(1891,127008425746628),(1892,9445813956106448535702),(1893,96718677764131257546350633),(1894,16779108527),(1895,17181425775),(1896,58337607564904026695024800),(1897,15503958221),(1898,1076479072627450006),(1899,16980582583),(1900,127006747828393),(1901,61146779980866066734346383049406038064),(1902,136904701657263),(1903,6494042131851214160008),(1904,1261029338288168967),(1905,1008890439170834528),(1906,1040450275608510671),(1907,170158797070203461017491916287379673071620),(1908,1747420847360221188),(1909,7010550962617083674769),(1910,54407860731848989053452420),(1911,279807698139001511263187812377),(1912,139104999932077),(1916,16845824150),(1917,120409275236494),(1919,137455665422519),(1920,12618036865013211652115),(1921,6004316231099044674818780978003976),(1922,9445818456959310487712),(1924,6752292051881731293334),(1925,2535563671855448907461399987404804),(1926,1787965337627672585),(1927,1067455377946484898),(1928,132506655047886),(1930,32040334654437557770166290),(1931,1135039062660972676),(1932,76171181955672715442585733),(1933,136349710737540),(1934,1085494518957334694),(1935,136354543149262),(1937,1117016417277452433),(1938,16980574272),(1939,117661905821842),(1940,11474266673745844420628),(1941,9298240001318218727588),(1942,1035927981732978822),(1943,1135039062526894289),(1946,815247201072857241),(1947,119997989129284845159678022),(1948,16980517071),(1949,7674566194725924208775),(1950,309514329408786528776199782420),(1952,104464343261326),(1953,118209782268051),(1954,123709890871443),(1956,1613965),(1958,815249950523097250),(1959,1121519466880442520),(1961,2150158273491163044391430960373764),(1962,1116971876787429401),(1966,9224453027221933916310),(1967,8486322021958314688646),(1968,5497692734502107316277),(1970,92919001432197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x326c2d084ab0039 0x29c42b4822d07de 0x7942a380090846 0x5b40058705084e) (w 0x25cc2538360845b 0x18940dd818d09be 0x27d400783b5017e 0x151c648852108de)) (q (w 0x108e2338496831b 0x3244211818d0171 0x202205cc5210a8e 0x24cc3f8418d898e) (w 0x37f440c4423954e 0x108c0d4891906de 0x161c64885a7031a 0x2fe40178d3b0a96))) (q (q (w 0x325c2a3822d1442 0x140b680090016 0x28446c04423806e 0x12bc24e88e110a6) (w 0x3adc3ce87c5130e 0x252c1b785031a9e 0x2e421184d90b6e 0x34ec2c385a50502)) (q (w 0x2fe401780330a96 0x141168a2107ce 0x151c64885a7006e 0x240058615192e) (w 0x208414c416d82da 0x309a116c5470c2a 0xd1c580859f0506 0xa660f2854712d6)))) (q (q (q (w 0x5b62da89d302d9 0x2fe418584a91981 0x772211c5470b86 0x86442544c781ce) (w 0x26f442580751142 0x131c3a48aed0f42 0x142c288a5112a 0x1f6210cc4b9006e)) (q (w 0x161c14087b30172 0xf9c017803307de 0x22841008d230a96 0x1ddc158884b0c2a) (w 0x184432882311332 0x8643fb85471922 0x2c64793801c8067 0xa44cc8d310066))) (q (q (w 0x8643fb894b0562 0x79401b85470972 0x127c22e851e803b 0xf9c41d82c10e8e) (w 0x168445285490a06 0x151c21a83470532 0x39c44e889103ca 0x15cc2408037000a)) (q (w 0x8b442580751142 0x7444b8b4d0fee 0x20ec2fa8a948067 0x3c5c28183e70402) (w 0x120444a88a51442 0x334466640b99142 0x228442585730172 0x7942a38033068e))))) (q (q (q (q (w 0xdc002889501ce 0x1fdc116884b00ea 0x7600e8897169a 0xce2a5864d0845) (w 0x16d464b801d0c29 0x185200ecd0102da 0x326c6918287068e 0xfbc00740b983ca)) (q (w 0x15cc3a7890282db 0x226440082c900ea 0x185426a885511da 0x159c2b2820707e6) (w 0xf9c6808b4d0a8e 0x142c30642198172 0x12d425b836f093e 0x22bc39589771162))) (q (q (w 0x23b442a857301ce 0x12dc1b78aae8533 0x1b7c4bb88b1096a 0xfcc2b482071206) (w 0x1e7c14c88d10836 0x39c03a857306c6 0x226440088cb0592 0x1354457885511da)) (q (w 0x151c01942998a8e 0x34e447540338c1e 0x3b54019844b18d2 0x4c410c85a70532) (w 0x2d342af80b907ce 0x340401b80050972 0x318a019c5b5003a 0x152c18d85870bee)))) (q (q (q (w 0x273c0f387030f92 0x127425a89bb0e9a 0x236205cc36f01ce 0x23c210cc5850cea) (w 0x2e446542998e7e 0xdc002854707ce 0x2e614c8d011132 0x15cc1b1879f0ba9)) (q (w 0x169c05c8c9b0b0e 0x226447688550592 0x151c1d688011a02 0xac60078f168173) (w 0x16d400e873f0171 0xd7456f841a8173 0x1d470986df0e56 0xb0647088530ae6))) (q (q (w 0x16846988a7f1dfd 0xb041f38c9b1442 0x1ffc46c836f1192 0x142a380b9112e) (w 0xcc0f28d01006e 0x2e600e82990b6a 0x1684227814d1c41 0x194401b8c9b1442)) (q (w 0x5363088547075a 0x1ee40f0830b0681 0x1ecc3f0434783ca 0xa0414585870722) (w 0xe40178b190a96 0xf9c7a4834707de 0x29c42b48207029a 0xeb432882311dc6)))))) (q (q (q (q (q (w 0x184442a88ed043a 0xdc2a380b909b6 0x7401986151a02 0xa446c40398b6a) (w 0x53626d894b0173 0x37ac28981b90311 0x3d24160836518b6 0xc82118c8c907ce)) (q (w 0x68c4da8513106a 0xd41258bff0dbe 0x348c5cc81e70d3e 0x39c03a85730462) (w 0x1ffc46c82c91192 0x86444b88e110a6 0x185401c814d0b0a 0xdc00285470066))) (q (q (w 0x762da801d1a02 0x72019c1b911bd 0x762da822d192e 0x6ac52483170e65) (w 0xdc4379403780e6 0x53651e83248073 0x2b5a10cc587184d 0x1d4266810118a6)) (q (w 0x53606d814c845b 0x8c60f383e71a45 0x361a160c43b1339 0x2c1435d850709fe) (w 0x127419680cb168a 0x39c08580290212 0xa40ee8108868f 0x108e279817e8723)))) (q (q (q (w 0x51c1cb81031d89 0x1c8436283c51992 0x2e3c3d3836706da 0x120419680cb0bb2) (w 0x34ac691444f8352 0x27143b983e70e06 0x190401785e4898f 0x151c3088e9d1db2)) (q (w 0xaee15d8dfe89b7 0x137a279cd130cb9 0x185409b84b90a42 0xcdc0e9831a8a17) (w 0x42c38687011bb2 0x16fc27941d385f2 0x157e1b78cc289e7 0x14b437983970425))) (q (q (w 0x16160d4832d0196 0x1b0c497871f17d1 0x16122dac3710d7a 0x86c62b897d072a) (w 0x6a419680cb0e3e 0x16de1ca8c148437 0x32c109834b0785 0x1b140a2821b065a)) (q (w 0x16dc2c287730e1e 0x3c5a109c10b0352 0x151c5228e1b1da6 0xdbc37e81b301b6) (w 0x86e450862b0622 0x202410d827b0009 0x18ac28186110cce 0x325c469421b9a02))))) (q (q (q (q (w 0xb346c9421b8436 0x43c1fd84c28697 0x2fac2c4886e8987 0x28c22e1c2c50c72) (w 0x1a3a306c4fd0c32 0x6ec58946418046 0x278c06a81a10336 0x386c10e86510c9a)) (q (w 0xc4419685471952 0x232c3158c9709b2 0x1ff400e86110cd2 0x15406a81a08ceb) (w 0x205c328864d13c6 0x151c6548e1b147e 0x232c64b801d065a 0xc4433a84d90cd2))) (q (q (w 0x18543fe86110c56 0x7942f0827a80ab 0x15602a80050c56 0x15602a89d311ad) (w 0x202233acd011129 0x23b234fc739145a 0x1a7e34f8705992e 0x66c08d811507c9)) (q (w 0x194432680d50366 0x151c70d89b904f6 0x1844400801d065a 0x1d1e34f85c90c56) (w 0x35ba3a7c1b91489 0x1ee65228baf03ea 0x79437e84f90372 0x141b780550c56)))) (q (q (q (w 0x206633485471dba 0x1d3c28685110561 0x151c10e881901b6 0x1d1c2e4862b1a02) (w 0x1724315827b0d3e 0x1ce43fb42b18d3e 0xac668087470562 0xa41f0873911b1)) (q (w 0xac602a82b10532 0x140c1b7874b0df9 0xe5c28d893c8d3f 0x1c643b48e290a56) (w 0x18642e785cd0d3e 0x18d45f586390ff2 0x140c19680cb17aa 0x39246e545cd86de))) (q (q (w 0xc6411884ae8b9f 0x1f2c3e28703130e 0xbe41b7821b0b9a 0x15424e801d0a06) (w 0x143158d728463 0x22da2e6c2b10462 0x193413d80d51392 0x32a43088e1b0ca2)) (q (w 0xcb42e68c970a8e 0xac43158d01003a 0xf1c16688e081ab 0x19ec3b98721192e) (w 0x386a2e6c36f0356 0x193631585c90a8e 0x3c5c5228b7f1d8d 0x36c315864d0a8e))))))) (q (q (q (q (q (q (w 0x225c002836f0dfa 0x71c47084810a06 0x142e687df192e 0x9ea2e6c8970a06) (w 0x3542e685e10c56 0xac468081e500aa 0x1e022800681ab 0x3542e6c9d310ed)) (q (w 0x86c2e4827a81ab 0x35415883e1101a 0x86c11880048437 0x20343ff8d010fee) (w 0x35615880d507c2 0x203410dc65f1249 0x13e40f280550a06 0x9ee65e80d48463))) (q (q (w 0xcca118c2311002 0x1e17c8335000e 0x1bf43e582b18e1e 0x136c002823106de) (w 0x7402a80d50972 0xac43a6884287c3 0x3adc31a85870bea 0x8c41b786fd07c2)) (q (w 0x35425c84db000a 0x210a1f0c01d00aa 0x3adc31a85870bea 0x17861b7874d0f96) (w 0x112c2d2826f19d5 0x79c2a38d230a96 0x245c2f087030632 0xf841c98397072a)))) (q (q (q (w 0x1bf4074827b1002 0xbe411c862b06de 0x7426d800500aa 0x33f202ac231100a) (w 0x250a069c0d306b2 0x34c3d6859d0db6 0x151c06a821d156e 0x15440681e51062)) (q (w 0x1fda02ac0d5169a 0x2d3402a80d39a02 0x48c0f0405581aa 0x2e605c88ca81ab) (w 0xce2118c73f1001 0xcb4065833510e2 0xc662df865a84f7 0xd666f98df5147d))) (q (q (w 0x7419685470bae 0x18444dc865109e6 0x154118861509b2 0x8ee17c823a8463) (w 0x3b9a06ac0d5188d 0xf8619680cb06e6 0x35606a8119188d 0xa3405f85a118c1)) (q (w 0x348c2f78d0e851b 0x1cc41d83e71936 0x1704425857303ca 0xcb42eb80091e2e) (w 0x151c00e821d1952 0xa43098503093a 0x120426c8897112a 0x15430a88a10462))))) (q (q (q (q (w 0xa360e3828c89e7 0xc1413681ff15b5 0x35fc27987d9051a 0x109c22684ab0c22) (w 0x15fc00880091e2e 0x8742eb89f50b82 0x225401485471952 0xcb430a84d9112e)) (q (w 0x8c42908055003a 0x34c6808c9703ca 0x8fc4b3854a851b 0x1e8418e889303ce) (w 0x1d343a4870315da 0x8fe2b98481096e 0x3cea226cb0f0461 0x147478b44f38376))) (q (q (w 0x151c315861107e2 0x35fa28ec2311952 0x184425585c11e9a 0x151c0f28055040a) (w 0x15fe21382311952 0x12ac660865306b1 0x15fc13381ff061e 0x8c4654801d065a)) (q (w 0x348a1acc4270022 0x14741ac84278d32 0x15400e832d101e 0x8c46548547089a) (w 0xcb42a38ca917da 0xd661188055003a 0x10a2226c3250009 0x32c387823b155a)))) (q (q (q (w 0x2bf2214c2f9065a 0x12ae1ac84d903ca 0x564017802d1a45 0x136408f84ab01ee) (w 0x24ca016c1a306b2 0xb43f88ca90b4e 0xa341188055000a 0x35b454d8d22805b)) (q (w 0x36043ce892f12ee 0xa341648ca90b4e 0x1ff428180550fe2 0x4bc61944ab8462) (w 0x90c1f28207080e 0x15cc25581e70406 0x169c6c087a70dce 0xa3411882c91952))) (q (q (w 0x2e7c02a87f106b2 0xb6016824386b2 0x79401684d91c29 0x2bf2016c1a306b2) (w 0x1f9c26c811f0962 0x68c0d5802d1012 0xd6414681e50462 0xd665a68358805b)) (q (w 0x90e1ac82431011 0x1c7465487a10821 0x90c002836f152e 0xd643f888090592) (w 0xa341188055005a 0x2d342e6802d992e 0x1544e9880c80ab 0xedc0ce402d805a)))))) (q (q (q (q (q (w 0x28f472a40558146 0x3d40b380550f46 0x5fc04787a281eb 0x4c72c423180aa) (w 0x14447a2850d0487 0x90e00b8242851b 0x151c5b68bed1e2d 0xf9628187ba86b3)) (q (w 0x39840c0808b0931 0x151c21344ab8012 0x22540148896884f 0xb409b8e788a3b) (w 0x7fc70e457f8c2a 0x1e7c2ea85870a96 0x23b42b982c906c6 0x21544178547000a))) (q (q (w 0x26e44e585a7005a 0x135400284db0a8e 0x15fc26a88990c2a 0x37c78543638c2a) (w 0x226426a889689b7 0xd8e68083628aff 0x17362988a7917c9 0x1854016813714f5)) (q (w 0x249c5fb45d78a42 0xf922f0c51b07ea 0xb21f2c32d0196 0x35bc19540eb81d6) (w 0x170451e87a303fe 0xd8c00285471952 0xd242c0436383ca 0x151c0eb8c9a8693)))) (q (q (q (w 0x16064bb893683af 0x17be28785150485 0x1f6407384811ca1 0x50a309c8951142) (w 0x2322326c70d0d86 0x34644a046539bfa 0x296c49086f91252 0x296c429469985f2)) (q (w 0xc346bf46db90a2 0x9b465485470e8f 0x2fe40fa84a9175e 0x3b746e38c9b0a96) (w 0x168478b474b8a8e 0x6d44aa8bc504da 0x113c15c82cd0fd6 0x2114080874b0b0e))) (q (q (w 0x27d448c8edd01ce 0xb400e8363043a 0x235c65485a7120e 0x229464b85471202) (w 0x113e29089d306a2 0x109c7a48e61030d 0xd9427c8d6f1a46 0x265c490886703ce)) (q (w 0x1af436289b50ee6 0x371c10e844f0282 0x6a464b89071232 0x39c2a38351114a) (w 0xb400e836311ae 0x20b4309418793a6 0xf9c005802f0502 0x288478b81d70b4a))))) (q (q (q (q (w 0x151c4e98363005a 0x68c09489548017 0x7d44c281e104da 0x2c21381e703f6) (w 0x170440e85031b8e 0x151c10e89f51952 0xd8c0168dfd0a42 0xf9c53286bc83af)) (q (w 0xd46073823f168a 0x212a227c7c31799 0x7417c835103ae 0x32a42d385470a06) (w 0xd8c0168dfd0b92 0x7d44aa8ab683af 0x27d440e800b084e 0x151c65481a30b7e))) (q (q (w 0x3c3c64d400b8a42 0x8fc1f389551a46 0x68c005884b0b82 0xd8c073801d05f2) (w 0x169c2a3881d005a 0x2f32005c5c91952 0x75c080800b098e 0x140c073801d0902)) (q (w 0x2e1b1802d1bfa 0x151c00589cb1141 0x61c1b1802d1bfa 0x2ada0ebc8950017) (w 0x3c5c2d08d7f061a 0x9b211fc5470bbe 0x8fc2a581f50e8e 0x209c6e387710952)))) (q (q (q (w 0x8fe4e985470b82 0xb3427c81830fb9 0x34b42408b8f14d2 0x272c2c385a711a6) (w 0x7ec6b784270a96 0xd8c1b781a913a6 0x60e0168ca90a8e 0x371c0c1823f0c21)) (q (w 0x32a40c381d70016 0x3ac4e5818c8307 0x4dc2a3818310a2 0x2c4e9802d06c6) (w 0xdac1ed400b83ae 0x24a44908da3126a 0x1af435d89b512ee 0x3ae07382f9168a))) (q (q (w 0x2a0c1c9111531 0x7ec6b7400b9a02 0x274c1b18311148a 0xcc43a241878a8e) (w 0x3b2c1648b450ae6 0x1c0436186ff0dc6 0xdbc49089b50e32 0x7d46bf8bae83af)) (q (w 0x7846b780cf019a 0x21546e38a45030e 0x1f8427c81b503ae 0x232c07384630dfa) (w 0x272c1d688ed0b82 0x151c016801d0622 0x340444c836f105e 0x32f44e9829906c6)))))))) (q (q (q (q (q (q (q (w 0x75c470400b8016 0xd8c016801d1396 0x3364e9800b11ca 0x32433481f51ab9) (w 0x61c5228d6f01fe 0xc4409b8aa309f2 0x1b0c31187df039e 0x23941b789210e02)) (q (w 0xd8c073801d13a6 0x151c0668853005a 0x2c5b188971192 0x194c47240c9945a) (w 0x2364016836313a6 0x3d3a066c00b0192 0x225c064802d026e 0x330a005c00b019a))) (q (q (w 0x512064c63313d6 0x19f40e240cd9e1a 0xd8c1b2836f113a 0xcdc77086d8819f) (w 0x1f2c06e870f0d8a 0x21640678bcf0192 0x154c2be826111d2 0x274c17c832d0196)) (q (w 0x2c1b1801d0216 0x175c00540ff805a 0x4460738110830f 0xd8c17c854710a2) (w 0x74016800b0216 0x42c17c8110838b 0xd241b986ae8223 0x50435e89b51986)))) (q (q (q (w 0x2e4412986d51d56 0x205c2b3803d16f2 0x376419b8207052e 0xbe419680cb0aa6) (w 0x2c08584b906c6 0x75e2a3801d005a 0xb9c0e68ed104b1 0xdbc1b287e11132)) (q (w 0x2d8c44a423f86c6 0x7941b1836f047e 0x109c2d2854a847f 0x370451b826f03ce) (w 0x1c403180dd047e 0x1b0c0a2814100be 0x75c383870d136a 0xbe419680cb0222))) (q (q (w 0x79400e810b13a6 0x714016800b0b92 0x1c62a38363030e 0x3fc06780e30191) (w 0x742bb857d11d2 0x714038802d06c6 0x1a32038c1e5030e 0x41ec84a502ca)) (q (w 0x366c3638b2703d6 0xcb406586ed0de2 0x24a419b82091246 0x233a064c2f90216) (w 0xd8c17c8e63093a 0x142207fc01d0016 0x1d742a2852d1d12 0x374345868f0d22))))) (q (q (q (q (w 0x280c0f586350b12 0x387c30d891f1c5e 0x2ab407f80c906d6 0x24bc49487731b46) (w 0x1af435d86c5136a 0x154c0388075028a 0x42c17c832d0196 0xd8c00e802d0016)) (q (w 0x224c1fa8dbc80e3 0x369c1f684370946 0x1a3c34185450e4a 0x7ac31a858901ba) (w 0x186c48f8e2f1986 0x2ab4064836b1c3e 0x24bc4948aed1b46 0x1af435d86c1136a))) (q (q (w 0x1d417c832d0196 0x10fc1f640ff8ae6 0x2bb43d087ab0bba 0x44616584850ae6) (w 0x38bc31a85890a11 0xdac0d881110f8e 0x16244a841118c36 0x17842d8890f0a0a)) (q (w 0x369c25181110902 0x1e443ae85450e4a 0x1a2c34786830d92 0x376455683951d56) (w 0xbe419680cb1252 0x42c5a2857300ea 0x3fc37a80e301ba 0x224a088c61b04be)))) (q (q (q (w 0x5962f084fd143e 0x1a3c25f85450bfd 0x14241fd84a309ce 0x18d4392875b086e) (w 0x2fd42e882488363 0x6c434183fb041a 0x38bc31a858902ca 0x4443df86dd0e52)) (q (w 0xcb4065836b0c36 0x2d142b9807505f2 0x1bd407180dd0216 0xfec21b411181fe) (w 0x92430e87270d16 0x32450286dd0e52 0x15cc03a832d0196 0x368c4fd8e0a8193))) (q (q (w 0x5962b982c303d2 0x38c5a280dd0191 0x59407f81110dea 0x2c9a064c2f90216) (w 0x233c21380e703ce 0x154c11c80c906b2 0x274c016801d065a 0xd8c2e4800b0972)) (q (w 0x1a6446740c980e2 0x74005802d019e 0x142c47440cf86c6 0xb442c8547019e) (w 0x74a067c1e50016 0x2254071c0e71b56 0x74016800b0216 0xa343dc40ff86c6)))))) (q (q (q (q (q (w 0x274c1b183110cd2 0x232c10e854703ca 0x1a644dc85c110a2 0x151c68080ff06de) (w 0x7406480cf030e 0x1c40d185c906c6 0x2a038c02d0016 0x274c03880c990ea)) (q (w 0x3264e980c880e3 0x24841b783831141 0xd1c6d5885b0e02 0x23ec47688d301ce) (w 0x2c0858187192e 0x324038801d005a 0x260a005c1e506c6 0x762ea85dd0872))) (q (q (w 0xb625481290999 0x1c6094812f0eed 0x1d0a064c20f12f1 0x181457240cf872a) (w 0x19a41da8eff0cb6 0xec411a40ff8016 0x1d9418583410686 0x47464c4111993e)) (q (w 0x31245594165836a 0x1fc4428850309be 0xa046e1418790aa 0x7161c080048363) (w 0xfac38086ad17a1 0x2c444b28dab042a 0x29c073836b06e6 0x214431e86db093a)))) (q (q (q (w 0xfe408582f910b2 0x204465340a790a6 0x75e005842c83a7 0x74a10ec58919d1) (w 0x1b4c5e541d38cd6 0x3d840b0423f8d1e 0x11e428d852a84bf 0xea4094868484c3)) (q (w 0x74c42e4297836e 0x85410b87528587 0x2d40278e4e861b 0xcc6236808f15b2) (w 0xbfc18689151a2d 0x38cc6f283350b52 0x1d643878105042a 0x42c1fc849d0982))) (q (q (w 0x58c0638f0c868f 0xc34376819d0286 0x34432d8a851ac6 0xe4c1ca832f0cd2) (w 0x1d540e78781068e 0x1f4c26082150eb2 0xfe44e6849d020a 0x2c42b8bc710a2)) (q (w 0x1c5c3df86bb10ba 0x42c42d8859109a 0x58e005885c818f 0x161439a85051051) (w 0x1b1438f87731d02 0xcbe1ca81a90d86 0x23c1a4c5991d51 0x1e8c5ed82f31b12))))) (q (q (q (q (w 0x1f4c24a81cf19a6 0x143ac86c5139a 0x2044053810b197e 0x215c1fc81d31096) (w 0x214c428849d0016 0x16ec68f8656814f 0xf940c3884885e7 0x212c42c84d90fe2)) (q (w 0x214442d852103a6 0xf946248848830f 0x140c559884b10b2 0x217c64b885b03a6) (w 0x6cc5af435190a2 0x26321b1c76506b3 0x12a408f8363100e 0x217c64b8187128e))) (q (q (w 0x2c521a8c3510fe2 0x21221b1c8490202 0xe06080810b0756 0x21221c1c4fd08f9) (w 0x9e46e0840f12e6 0x24bc34d8639062a 0x38424e884d136a 0x215c281836f0dfa)) (q (w 0x9e60e9884b0016 0x372c0cd8c391831 0x9e43a8890b1a7e 0x59c0bf826b046a) (w 0x10d442c884d0eca 0x1f4c04881a3093a 0x1bf407483110356 0x2c42b850306de)))) (q (q (q (w 0xd44429885f10a2 0x2b7459881d31096 0x212c0d587d30346 0x68c64c426b83a6) (w 0x74c42581ab0fa6 0x5fc64b82ec84f3 0x2fc1538279031e 0x9ac03f8c410d12)) (q (w 0x1f4c04881a30622 0x63e0e9884b0356 0x28c05b844119fd 0x204403f81fd0f46) (w 0x3d43b2426b8122 0x9ae1de881104d6 0x6ac3e9818f000a 0x63e0e9884b0346))) (q (q (w 0xbe413cc40f1c91 0x47463988491b96 0x127442c884d0202 0x29b420785ce854f) (w 0x25ca176c49d05f2 0x3924424803d1726 0x1bf40d982ed054e 0x215c42c884d06de)) (q (w 0x140c0e9884b0016 0x103c1f58002854f 0x17dc3878d4f1246 0x28cc3b987690ece) (w 0x10846e584830cf6 0x1274281897b0a36 0x9aa001c3f90706 0x212400187d30376))))))) (q (q (q (q (q (q (w 0x372c15380051756 0x212c21a8859109a 0x215c1fc897b03a6 0x63c42f85030016) (w 0xd444298851093a 0x1c344be867a8007 0xbdc1358c550fa6 0xda419281b3133a)) (q (w 0x2124001836506e2 0x372c15380051756 0xfe41c1897b0a36 0x212c42c884d031e) (w 0x2c42b843503a6 0x214442f8503093a 0x332001c35110a6 0x372c26087590d8a))) (q (q (w 0x31cc07280df0b5a 0x2acc1c08b17196e 0x213400187f10352 0x10d40e9884b10b2) (w 0x140c24e800b10ae 0xd44429885110be 0x50449c83628007 0x1d3436281a91566)) (q (w 0x140c0e9884b0722 0x3e400240cd90a6 0x9ae1b786fc831f 0x1fc407cc0f9000a) (w 0x140c00180db019a 0x212c42f835110a2 0x140c07c400383a6 0x36c0e9884b10be)))) (q (q (q (w 0x4bc65040f990a2 0x13442028ca085db 0x141768d391d52 0x1fc4001885f1bfa) (w 0x21440e9884b01f2 0xc56489800485db 0x5be0d0816f033d 0x68606d80cd10a1)) (q (w 0x6640b581710691 0x2f6c65081b5013e 0x1f4c0808ab31022 0x212c428850312a6) (w 0x3e43f880db03a6 0xbb40c3885f0006 0x217c07c87f10342 0x1af42da88fe82e3))) (q (q (w 0x5042fa849f08ea 0x17240b88f3d089e 0x36c42c884d030e 0x140c0e9884b0352) (w 0x1fc40d082ed10a2 0x27120b8c85f01f2 0x140c0b883e908f6 0x3e43f881a910a2)) (q (w 0x74c425885f01b6 0x5c6183800481f3 0x1fc40b38add0d25 0x324c18d41878352) (w 0xf0c1e3829504e2 0x186427e8a7c8343 0x217c2818850852b 0xc1e1de876485db))))) (q (q (q (q (w 0x6ac3e981a90fe2 0x33fa192c1d31096 0x216c46f8e8707ce 0x2d4239848d04fe) (w 0x1fc0458af714ba 0x21445778c89064a 0x14840058857014a 0xbb407c835110a6)) (q (w 0x1fc40d587d30346 0xc960e9884b0352 0xd260ce82a50169 0xd4c4c7866710f1) (w 0xd4e005881104da 0x19744c785e310f1 0x103c62a82ce86c7 0xed41e088490b86))) (q (q (w 0x18d42fb83630726 0x1d443e4890d17d6 0x2b344e787190e0e 0xec05f83e716ca) (w 0xd4c137828304fe 0x28f4002826b01c2 0x13c41b283490146 0x1fc045818102fe)) (q (w 0x204442c884d0036 0x74c425800b10ae 0x12740b584e50fa6 0xa2c6eb418190a6) (w 0x18241d7808f02fe 0x1d940c380d91dda 0x664144809f09de 0x21440c08add0aba)))) (q (q (q (w 0x6ac3e981a31022 0x3aa40b581a90fe2 0x217c19281d31096 0xbb41a880f90006) (w 0x606333860e82ff 0x2c1c69f80251c59 0x25dc4918b6503ba 0x9624e87690ece)) (q (w 0x1462783890461 0x372c42d82a70cce 0x19ec3af84810fa6 0x204442c884d0a62) (w 0xfe424e897b0366 0x74c425800b10ae 0xed408e855c830f 0x18940c380251092))) (q (q (w 0x216442683f912f6 0x12740b5800b10ae 0x37b20c3c85310a2 0x514384870f1246) (w 0xcbc29187730ece 0x42c41482130b0a 0x7740c0885a83bb 0x21440668a6d0a36)) (q (w 0x2164426810b0b6e 0x1fc427281d31096 0x19720c0c853030e 0x5341d88b8b0c4a) (w 0x20440668ab30606 0x212442887f103a6 0x61c26f81870302 0x17b2066c5211d52)))))) (q (q (q (q (q (w 0x11cc3e9800517b6 0x372c298867b054e 0x36dc5368583004a 0x19541d788490c2e) (w 0x16e43338ce31cde 0x212c4088859109a 0x1274005885703a6 0x94298414d8366)) (q (w 0x2eac4248a6d0902 0x74c4258859109a 0x243a012c00b10ae 0x24c41538dcb052a) (w 0x216c012800506de 0x212c42c884d029a 0x2bbc587845703a6 0x5fc06688530a42))) (q (q (w 0xc07c835105da 0x3982001c85110be 0x66c0cf8d27013e 0xe2400240259a42) (w 0x3e60f88004819b 0x120a6c311061d 0xc9c002417f8646 0x61e0fe80048303)) (q (w 0x120eec3290009 0x3f400241f18656 0x3ce079800481fb 0x1207dc0fb0009) (w 0xc1400241fd8606 0xa9e1bc80048427 0x120fcc1f90009 0x80c00241ff83fe)))) (q (q (q (w 0x81618882048407 0x2aca167c38d0009 0xeac00242ed8622 0xc162f280048607) (w 0x12187c9b30009 0x2dc40024323947a 0xc9e5d58004864b 0x12194cae70009)) (q (w 0xdd4002432b969e 0xd265be8004865f 0x121a8cb810009 0xe2c0024353973e) (w 0xdd6611800486c7 0x121bccb9d0009 0x336c0024381996a 0xe2e65680048713))) (q (q (w 0x1217ac2f50009 0x31dc002438d97b6 0x5f60be80048757 0x121d6c9c70009) (w 0xc4475f437f86fe 0xfb64cf800487b7 0x121fac7a30009 0x3cd400244279346)) (q (w 0x11e65b08004886f 0x1223ecaa90009 0xc4446f44a393ce 0x131e18887bc894b) (w 0x1206bc0d70009 0x323c002437b86f6 0x13be1888c4089cb 0x121efc3df0009))))) (q (q (q (q (w 0xc4471044f19682 0x10602080048a13 0x12285ca4b0009 0x2b4c002452d985a) (w 0x7de0fb80048a8b 0x122b3caa50009 0xc44019457d9d2a 0xc4643580048067)) (q (w 0x1207ac0f50009 0x17f457440058462 0x8400f8231896a 0x866818156803f) (w 0x23322c1c493017d 0xf822c2c8d50016 0x2d4420e43e183d6 0x3dc75a45ad8492))) (q (q (w 0x17c422085508b87 0x193419b45cf8b26 0x175e4158ca68ba3 0xf4632e83d10cb5) (w 0x177e1918ab507e9 0x178610982a703b9 0x15322f1c1b91e81 0xda401c45e586a2)) (q (w 0x1402a83228073 0x2bc4ab83c4800b 0x2814276868e8bdb 0x17fe0dc8d8889db) (w 0x275c19985fb1781 0x42601481088c1f 0x13da309c00b1145 0x25dc3be44a7894e)))) (q (q (q (w 0x7a4733461b936a 0x188e08f84d28c3b 0x193646d800b11c5 0x238a329c18f0605) (w 0x65c13646578e72 0x88413f82a502a2 0x15c029834906a2 0x3d7c182825904aa)) (q (w 0xbd40fc86151d4a 0x18ac196800b1056 0x3b020a8c8e30c22 0x1f2c3e382b10f42) (w 0x9ac1b7863914d2 0x33c77442f58a06 0x1c0c1588a37060b 0x320428f467d81d2))) (q (q (w 0x14ac31a84e70be6 0x19f43b987850f96 0x9ac17a85890b16 0x22ac46e84810ada) (w 0x2c46d8239026e 0x2324281815106de 0x54632b88d911c6 0x225c0a88c9711c1)) (q (w 0xa6c52c415191c6 0x187c32186450bde 0x23944e988e28c87 0x6ac19d415182a2) (w 0x18544714645859a 0xd0c325824e8cfb 0x840788795044a 0x71c042882b1a06))))))))) (q (q (q (q (q (q (q (q (w 0xf746ca464b82ca 0x1e5411283430612 0x7ec681802101e2 0x2140e3882b0c96) (w 0x36521eec1511106 0xd0c304825305e2 0x3c43ca8225134e 0x94e5758d0302a6)) (q (w 0x239412981b30041 0x236409b8d970a06 0x220c33e83dd0cae 0x1a5a010c8e302a2) (w 0xc2c1a1821f14b2 0x94c0108ea502aa 0x20ac27c850311ca 0x19f46cb865711b2))) (q (q (w 0x340c1ee813711c6 0x2b32010c1511106 0x19ec2c387690482 0x120c0d5836f14d2) (w 0x161c5ca8a148483 0x2bac470856d18f2 0x238c00588db1056 0x23641ee87df112e)) (q (w 0x5444418d030cae 0x7d412042538042 0x8412988e5142a 0x544441882b1a06) (w 0x4dc471867d1b2e 0x23641ee87df112e 0x4747b240218cae 0x860a888830042)))) (q (q (q (w 0x3ec2be8d031341 0x340c181424183fa 0x220c010824103ee 0x3404471402182a2) (w 0x1ae43ca40218042 0x2c4158b311696 0x59408e81b30042 0x3b5c471415191c6)) (q (w 0xe4c0808f5c83ef 0x1e9c3878a57066e 0x6cc32b88d91b02 0xbe400588db041e) (w 0x238c30f81f71106 0x8442988e10592 0xd9410c85dc8483 0x1e8438b8e2b0902))) (q (q (w 0xe4c6ee870b1252 0xb2412085a7164a 0x236400588db11c2 0x220c01088530cae) (w 0x7de471865f03ee 0x90659282a50bd1 0x164412085bb14b1 0x197c30f882b16e6)) (q (w 0x238a0fbc8e303ee 0x1941ae4241992e 0x237438386df1432 0x94e429820f1156) (w 0x260c6c0899b1c89 0x2fac31a82f18c32 0x162c2c48253125e 0x9ac24080e905ea))))) (q (q (q (q (w 0x4dc4558d970a06 0x23941b7865711b2 0x2c46d820f03ee 0x238416482f911c6) (w 0x94e01088530482 0x2fac31a843f05e1 0x24bc6a78d611d6e 0xdbc00588db1156)) (q (w 0x322178c5030592 0x1c1c36f835d047a 0x140c13580db05e2 0x23640fb88e50366) (w 0x84429820f0cae 0xbe4471800b11b6 0x2324129824111c2 0x236428188c8847b))) (q (q (w 0xbc647282538cae 0x232413580db02a1 0x220c17889d50fbe 0x7dc472836f047a) (w 0x84429865711b2 0x238c00588db0ae2 0x220a0a8c02110a6 0x214c17b81fd1762)) (q (w 0x8f612088e083ef 0xcdc1b28991085d 0xbdc27887df0202 0xcac07d83ab16be) (w 0x8f40a881b30012 0x214c107865711b2 0x84471800b11b6 0x27840c7815a8483)))) (q (q (q (w 0x220c0a881b30482 0x1a3c0608ea08483 0x277c3ef85ab0de2 0x2fac33d8d690fe6) (w 0x24bc4be87a7126e 0x1b9c1fe83f712ee 0xd7454686df0dca 0x172445588dd00be)) (q (w 0x8f424082c90ade 0x83c129865711b2 0x220c00588db10a6 0x238c1208d970042) (w 0xf9c75a42f1826e 0x1c1c4ea8acd0fbe 0x80c27881f706ca 0x4044f08009065e))) (q (q (w 0x365c0c782f102ae 0x2c46d81370482 0x8442988e30366 0x94c32b88d9047a) (w 0x5440be81f782a2 0x5f4681865282fb 0xeb20bec15103ee 0x7de0be88e502a2)) (q (w 0x906167818f0899 0x1b9c3d382191d15 0xb3c23c81e70192 0x8f4240856f02a2) (w 0x5f4472865711b2 0x238c00588db10a6 0x8601081f71106 0x19ac01085d7112d)))))) (q (q (q (q (q (w 0x864718021112e 0x54613187130731 0x5820bec1710899 0xaa432e41f7831e) (w 0x17ec5bd87b4847b 0xc8418d81e903d6 0x98e15e8da884a7 0x1542178c0591b61)) (q (w 0x12f217ac59503fe 0xffc49189d71292 0x338a181c51b0b52 0x120c6c8432b8cda) (w 0xe34045859886bb 0x64464c83068733 0x13ba0c8c1670366 0x212a183c09100fe))) (q (q (w 0x86c00143ad8586 0x3aa21eec81110ba 0x14e449d8c431a36 0xffe33c84d5085a) (w 0x129a217c73910b9 0x12046f0443f8c4a 0x383c1c7837c894f 0x13be23b85d2871f)) (q (w 0x152c1f381e70461 0x55a118c0e70a92 0x1a2bec0790246 0x346c6f1400781ce) (w 0x132e30184cb0a72 0x21722ebc1b91ba1 0x19a41ff45e98006 0x21741ee885502c6)))) (q (q (q (w 0x29c07f884882c7 0x10bc3f8800b178e 0x18f400188550cd2 0x32fc49180c687bb) (w 0x1fc407f8849014e 0x42433483f9085e 0x215c4288853093a 0x21540e9884b0016)) (q (w 0x58c31e885d0006 0x2a7c13e8ea88007 0x13540058669085a 0x12a409584d2814f) (w 0x3fe26a8c5c818f 0x1634291856d068d 0x2bd430c8e051b1e 0x25dc49784af07d2))) (q (q (w 0x1d643a8878d0e42 0x345c65f80df0e12 0x2e22095c3f9093a 0x4ac42483790702) (w 0x216401e80ff10a6 0x3aa422b884d1022 0x217c17685110a1a 0x1fc400184f90a26)) (q (w 0x2c42b88510772 0x7f41c5811081ff 0x13e4289885f05da 0x2c1dc87f10006) (w 0x380a07fc85101fe 0x3fc424812b07ba 0x115c426885910a6 0x215c288850d1d52))))) (q (q (q (q (w 0x144c42f885d0016 0x10bc3f8800309f2 0x6e405340ff90a2 0xeb442e80ff0cf2) (w 0x3d242248422814f 0x215431585e881ff 0x5d40c84111814e 0x29408f819f053a)) (q (w 0x219c3e981a30fe2 0x212c27c867b0a62 0x862095c4810586 0x169c15985d314b2) (w 0x2c67e8d85178e 0x4ac3b687a110ba 0x3aa479c885b0902 0xc408850f0a2a))) (q (q (w 0x214c42f80a710aa 0xe42881110212 0x19ca053ce49126d 0x2aac0ee4111859e) (w 0x58e1798a588257 0x1da0c8c0db03b9 0x243c3508e3d06ba 0x10c0708e490d0e)) (q (w 0x2edc4498501082e 0x13b437840438902 0xe5c1ca832d0196 0x86664488c283a7) (w 0xc040807b1185 0xae416480b504fb 0x20341b78a968567 0x39ea161c7f71012)))) (q (q (q (w 0x22d46ce42ed8c32 0xbec17e81eb04a6 0x15c418d83210bf6 0xbce1b787f684a7) (w 0xbee08181070d05 0x1e1a17ecc351101 0x140c2c243219a96 0xd1e2a9800b1212)) (q (w 0x2f421aec18d1141 0x113c3b982fb0e06 0x39c19680cb0a62 0xeb607f818886f3) (w 0xf764bb892f1235 0x2c5a1ffc16d1e31 0x7e400144238bfa 0x155453586c083f3))) (q (q (w 0x1d45798561028e 0x10b60d482c90ade 0xa217c0e70f81 0x80c0f8425984b2) (w 0x3cc0be444981f6 0x3cc0b8818082fb 0x6060ff81f081e7 0x2f02227c1bd1bf5)) (q (w 0x48c46144af983e 0x275c64044ed8232 0x29a42f9876719e2 0x134a287ca330a62) (w 0x182c0e48157009e 0x230c276818f089a 0x84409844902fa 0x13c704417d838a))))))) (q (q (q (q (q (q (w 0x158609189af009f 0x822c6cb490a15 0x1cc2f645618ac2 0xe2400181b3058e) (w 0x19ec3b987210d56 0xef43f481ab0906 0x48c451858d0a06 0x158426b88ef11aa)) (q (w 0xf122c6c17d0042 0x1dec1648d69171a 0x1c841c487a10006 0x120429887730eda) (w 0x110c28b4389920a 0x23c2ef816b1476 0x1e46ae8cd5000a 0xe240d181ab0fd2))) (q (q (w 0x79431585030d02 0x23bc46a81231146 0x2e6c5cb81dc8713 0x134c02e808f0c16) (w 0x67c202829b075e 0x33ec03c809f0f6e 0x6ac3f48ced14a2 0x48c45181e50346)) (q (w 0xe4c5dc405d8c3e 0xc3bd819f0592 0x38ea202ccfb013e 0x9dc3cb84fb0a02) (w 0x1aa43d245d38c8a 0x26c2d380af1a66 0x174c1c9819f0cba 0x1204001877b00e6)))) (q (q (q (w 0x10143f48d1d059a 0x23f4451813707aa 0x187c48284810246 0x16341c4850b00ba) (w 0x158426b88ef11aa 0x1760d9817d0042 0xfd204dcb650211 0x48e50d838d1916)) (q (w 0xe264618f1b1775 0x5f425c8f1b1ab1 0xf4c3358449037a 0x84c0f881df06fe) (w 0x2e0c1e5417d889a 0x5f20efc91d04da 0x1d320bec1c5037a 0x1f4001437f9562))) (q (q (w 0x5f60c7817c80fb 0x18d21e5c20f1515 0x13644e043d38f8e 0x112657588d2880b) (w 0x77212ac2550005 0x27c6a8450b81fa 0x1636220803a8ac3 0x17a63e781a90fc1)) (q (w 0x17b60d281ab1001 0xa5231ec1c71931 0xd940c8429589ce 0x140c4bb8d4f096e) (w 0x75e33481d68323 0x208a273c5ed0bd1 0x71c25845e9837a 0x17b63368f048963))))) (q (q (q (q (w 0x170a322c1270d71 0x2c62145c380fe 0x194e61581088c97 0x3520f1c1e30739) (w 0x15dc3e840d583ca 0x98e2b78262873b 0x391a32bc00b17f5 0x85c20046738ae2)) (q (w 0xb860db82e08803 0xf4200ac01501e9 0x5546d040f58016 0xf460e0886c82ab) (w 0x121a5c4870695 0x341cc4005836a 0xe660da85de801b 0x2243c1e50c85))) (q (q (w 0x704686400183d6 0x9d613a886e8383 0x7a2efc1b510c9 0xbe461b401f81ca) (w 0xde16380368c87 0xa16dc2db0005 0xb7c00142dd85ba 0x7ce0f9800285bf)) (q (w 0xa07cc0f90005 0xb9c00142d185a2 0xba6174800285cf 0xa175c2eb0005) (w 0xb4c00142d585aa 0x216042800285a7 0xa041c0830005 0x1ec00140818102)))) (q (q (q (w 0x87e10f800280f7 0xa110c2210005 0x8a400142238446 0x89e11380028453) (w 0xa0fac1f50005 0x89400141fb83f6 0x9461288002844b 0xa127c24f0005)) (q (w 0x8e4119400384ae 0x8d611c82348467 0xbba102c2390409 0x8e404342578472) (w 0x22611c8088810f 0x153211cc42b0ef1 0x199c0f042ef83f2 0x812215c8c30c22))) (q (q (w 0x8162a4854d050e 0xe9a2a4c2270ad1 0xdbc3bb866f05d2 0x8ca11cc1e10472) (w 0x87c57142ab8556 0xe8c4f283450792 0x93a1d1c32d0262 0x2fa2b4c2df03ea)) (q (w 0x23604682dd0102 0x25ca33ec2250855 0x18141b04683844e 0x1a266dd8ba313e6) (w 0x160a346c4e309a1 0x170407a458385d6 0xa6c1fa40f5876e 0x1a4607e81870a5a)))))) (q (q (q (q (q (w 0x1a4e3848e4b0d1d 0x1a5e47e800b11e5 0x267421e84391c4d 0x226a21ec8c111fa) (w 0x1aa600586999a02 0x1aae16f82d504d9 0x241470784811939 0x11b431146af91de)) (q (w 0x47c7ae819f0c06 0x140c75b46b98366 0x1b264f78be68d8f 0x273c38187c91d71) (w 0x89c5b746d58e9a 0x1fa455089f68db3 0x1bd604f82348db7 0x20f2277c5a909dd))) (q (q (w 0x153a389c8a31082 0x222018c4530062 0x2984215402b8056 0x3c4215445398d6) (w 0x133e6368b5f099e 0x167452a81f51811 0x46c08a842a8b3b 0x13c1ac842a8e87)) (q (w 0x23bc202811f131a 0x192c76a8654809f 0xb2461f4359823e 0x23a3c56d00ea) (w 0x35ac62a80c9072a 0x1bfc49486e30666 0x1d2e10782f90df2 0xc601882030075)))) (q (q (q (w 0x275c3e58b691781 0x281a3a7c6f90e06 0x3a0c5e085a70bf6 0x1d4e107892913ae) (w 0x37723adc2b9049d 0xc2435544af895e 0xcba3aecddb0006 0x1b7412440fb81f6)) (q (w 0x1d967208d32865f 0x56c0af807d1dc5 0x3b8c04181608ee3 0x6cc3b8811b1b06) (w 0x96479682548ee3 0x360c3bcc1fb0eef 0x2c0a7811d0236 0x87c136477b8ee2))) (q (q (w 0x1fec5c48309068a 0x1df616f82588613 0x25d44b9830b0cf9 0xbbc2258f168cfb) (w 0x99c304814d0a96 0x4603e877d0022 0xf9c0a6c9d10abd 0xa040bf855103b2)) (q (w 0x1f4008825904fe 0x340444c800b046e 0x127408484b90172 0x2214132877b1196) (w 0x2e616f82508023 0x300c274836f1d19 0x3b0c22c876105da 0x248c3d2842514ea))))) (q (q (q (q (w 0x1ca45438977125e 0xb34242841d0e56 0x2143d787e10182 0x23a4457805f00fa) (w 0x15b424e83f9026e 0x340444c800b11ce 0x954060c8cb0212 0x221400880b911da)) (q (w 0x3382008c77b0cfa 0x14c0b740b9843e 0x3040d981571dc6 0x22141d78c9711da) (w 0x443bd882f0172 0x59c1d781548183 0x20bc12a807d0f5e 0x4606080110ee2))) (q (q (w 0x59c0b48b550855 0xebc060c19b033e 0x76641781b302ab 0x76210fc4390ec1) (w 0x46008877b03ea 0x1e0c6f341d983f6 0x152c1f384850a86 0xb7414081b10fc2)) (q (w 0xfe412a8259040e 0x239c3be88ed0ada 0x2e412a41b18016 0x44041882f0362) (w 0x20c0ec877703b2 0x4600580110012 0x11842c38e6d0c6d 0x150c53a8e830a96)))) (q (q (q (w 0x18fc49787810be6 0x79c383870b095e 0x368c51b8a190a46 0xdbc17c820f0abe) (w 0x16bc74140b98212 0x248c4eb8c5514ea 0xbe437c874b1252 0x4343c9868f0172)) (q (w 0x26fc41986ef1872 0x15c447488af05f2 0x127400588e707f2 0x7bc2f98a848173) (w 0x1b8c3c080c90ab6 0x1c1c3858977125e 0x9220d8c20f0ae2 0x1b9c0d180db16ae))) (q (q (w 0x39b43e5895b14e6 0x3a0c2f985a9150a 0x162c164820f0ab6 0x13bc48741d986e2) (w 0x24bc3cd84251c0a 0x7643bf89d712ee 0x6c4199834f0b16 0x15c461c868f0da6)) (q (w 0x42424e820f07f2 0x6c6419810d0202 0x7661f5806d0edd 0x24bc0648a8503dd) (w 0x1dfc36986e712ee 0xc045e0868f0f0a 0x12740d885f70bf6 0x83c16481d90212)))))))) (q (q (q (q (q (q (w 0x103a0d8c57107f2 0x23b40d884010bf6 0x232c24e80b9192e 0x340444c88e9115e) (w 0x2c47380110ae2 0x48408b842a8173 0x2e419388848243 0xc6c5308d448363)) (q (w 0xd041a282f7046a 0x3b2c54b83930346 0x7661b787210e06 0x242c21282ed1db5) (w 0x1d343ac87a70f96 0x4242b888e9115e 0x3b8c5ab41ef893a 0xd14103822b0492))) (q (q (w 0x1b9c16481d90766 0xdbc3908a970346 0x8ae068863483b3 0xdbc0f7811d03b1) (w 0x15c446581090362 0x23b4164800b11ce 0x226405c8885192e 0x952008c0111a02)) (q (w 0x4447740b983f6 0x6c604281568023 0x25320ecc30b13e5 0x117425f41ef86d6) (w 0x269421042678982 0xbbe49e85891c3e 0x28fa0ecc11703b1 0x1ec6284327844e)))) (q (q (q (w 0x1006205868c869f 0x13413680f904b1 0xea45f840f98442 0x88e1118f1c8817) (w 0x3c00980170855 0x165416f85f0801f 0x10e624489dc802f 0x2b6a244c1f90aa1)) (q (w 0x90c2e0826d03ea 0x19644c7865b0c4e 0x3622257c54703ca 0x3e412841d183a2) (w 0x130605186f481f3 0x156e2cf81f50a95 0x1f42d7c0830855 0xa0414382588c4f))) (q (q (w 0xa1e0fc84788503 0x100231bc3b51eb9 0x1344305846b05e2 0xbc61da84cd1672) (w 0xaba008c01111b1 0x12b402142af876a 0x9ce1398e4c8087 0x2da200c3930d71)) (q (w 0x10ac239808b0102 0x169c6b1812f0bb6 0xe4c1df865d1eba 0x33bc007446b8346) (w 0x35dc058800e8c7f 0xd9406d83ac8d1b 0xf9c7a48d4f096e 0x96237ac50312ee))))) (q (q (q (q (w 0x178416a80f90b5e 0x7e4079818f086e 0x16be0f28e5285ab 0x1dbe6c6811d1df1) (w 0x20fc28984670a7d 0x10aa289c663188a 0xb4c0cf8c11025e 0x90a331c1c30146)) (q (w 0x2ec05e80910142 0x124424582428143 0x11b426940a18142 0x1dc67ae819f0c06) (w 0x3a0dfc1bf0edd 0x1dee336832b131e 0x1ae23bfc0a5001d 0xb441fa47838752))) (q (q (w 0xea40db83c905b6 0x79441e4787838a 0x1e462ca8dde8f1b 0xd3c1e880810855) (w 0xf240e0817b02ee 0x29320bbc1cd05ce 0x5ee27e85050c5e 0x90a0e0c1c913fd)) (q (w 0x1a041574243887e 0x157445c800e855f 0x63c0ae41bb8376 0x13fc317801c82bb) (w 0x116c16085dc803b 0x182409542c19c0a 0x4ae2a8854b07ce 0xbb448785890c71)))) (q (q (q (w 0x72c0fb42e79cda 0x24bc55f893483ef 0x8aa176c50312ee 0x1d6a115c92f13ae) (w 0x111424b43d1840e 0x23c05f8eb1051e 0x460088800888b 0x351a3adc62702bd)) (q (w 0x2e14442479394be 0x1b6430485488f2b 0x1e5c02c88168f2f 0x182411383a5068a) (w 0x34b40f846d98db2 0x152c2a68d6f0896 0x9b23cbc54703f2 0x7e41118d6f0bc2))) (q (q (w 0x1e8e0f285470622 0x16c2109c21302fd 0xb7405f45b19412 0xf723d6c1b5011e) (w 0x3b321eec58707ce 0x39a23d7c2230c02 0x101c114807b025e 0x1eee222826c8f73)) (q (w 0x2eb460e86ab04d1 0x19b466e85b314a6 0xecc5868dce84d3 0x357c19e43b384ca) (w 0xecc1a283410cba 0xece4c1858e867b 0x2c4a19ec6050679 0x35dc0cf8d070982)))))) (q (q (q (q (w 0x1d4a260c1310c6e 0x1334268860307e6 0x13061da84c089a3 0x67c6fa82ad0469) (w 0xab66c6811d1a0e 0x1a2231bc1c71899 0xabe1578125074a 0x1922344c27317a5)) (q (w 0x182c1b047bd93b6 0x3094098860512e6 0x68c1c98f5c86c3 0xbc23e1ca971c56) (w 0x37246b342f18262 0x138c43e47d19aea 0x3b9400747d383c2 0x35ba3efc6030c4a))) (q (q (w 0xc8c1cc87f18692 0xf7c27847f983ca 0x10b42568e2689e3 0x13c23fdc48110ce) (w 0x2c7459f480f838a 0x1fca0e9c1d31023 0x10ec2d8481388ee 0xb24745845b0baa)) (q (w 0x107422f8d328877 0x11fa22fc07508ee 0x1fc222447f8a0a 0x22fc136842b0402) (w 0x28c4aa829715c6 0x47c1d4819f013e 0x1b3c1234201837a 0x4ee1d082fb0276)))) (q (q (q (w 0x121d0cb5f08a5 0x19c473b444582d6 0x18e410f84be88a7 0x17d430c8e8b08b6) (w 0xb241b88a850b16 0x116e052828c843f 0x12fe43d817d0fe9 0x18e2067c0cf1af9)) (q (w 0x140c4978d4f1b16 0x1cc0d685308b63 0x141c1ce41ad8826 0x1dea1cec6350c66) (w 0xed444744138bfe 0x18e60328af48bab 0xaaa3bdc4750b01 0x368a40cce7d00b6))) (q (w 0xdbc63a481d85f2 0xdac5eb48218d3e 0x1c240818cc89047 0x209e19680cb0d1e) (w 0x164c00786250cad 0x16cc2de88190082 0x83 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,96768164429864),(2,729667811962658868),(3,93694924242954495960981525),(5,2040039),(6,8892262976621531668532),(7,14631420108),(8,123159664394264),(9,119860593524871),(10,87970796412980),(11,1153054009718054952),(12,8523409190181364228249),(14,4103507276490550193378779082299520044358828076),(15,102770058244427991996243973),(16,14362550358),(18,72543851184592903635910801),(19,51177002013390943920313896783812116486),(20,16979255381),(21,684629066171596841),(22,14497276051),(24,68311872856083669240029236),(25,623989789994617159568826925109),(27,257520847131534709076592336913),(28,15089999660526313381934),(32,5111763977042887692596550635520041),(33,17678402926233532644006181446561602996601467803454842679238660),(39,1008925078216450144),(42,96218006110353),(45,16175128711),(46,74960337481010839531733044),(48,10330424401798990340103),(52,10330559509787341668357),(55,2398355975300804952081),(56,968379483135443008),(61,79723788034088),(62,84121834545192),(64,79723788017704),(65,84121834528808),(66,84122371432488),(67,648593671881523241),(68,684622468900487209),(70,7674624745369370665000),(74,8707854109071898083461),(76,3023159),(77,1531277205459083332),(80,594279228977908992485100683399),(83,8052958443916356020440079561826310),(85,1040455773099253903),(88,120409275236502),(92,91268593000488),(93,7674638256168252833927),(96,7010537456216717836420),(97,846779399838072836206316535812),(98,12544200348019135275027),(99,118210789040275),(100,89464680079549716725309476),(101,1491011),(102,12684992564),(103,262462935697606835859867607044),(104,13208724508332184625222),(105,136899398729752),(106,8855477605656192819332),(107,1062973770631782452),(113,2535563670042060114983016477171734),(117,20771337609743356915598069355876892676),(118,3099161102320341663748),(119,25389877416324768745963524),(121,90170222338100),(122,1080990919195885743),(124,56221544604673610776739880),(125,97866803617844),(126,10000310324),(127,76170591772470492047605908),(130,31435871731111196889497625),(132,8322211925),(136,139104932995124),(144,100615582834820),(145,72845455206987181245661236),(149,102767402377213166832230452),(157,49183545378065376905500901325257498645),(166,309510702520584188195590545428),(168,3910998008641085620268),(170,774708207088222340),(174,972861642218995764),(177,633901773896662860164956135586),(178,100615582785669),(182,119860593467525),(183,104463672189070),(184,12013690932),(187,7121298985451328249896),(188,633893309866034219464864678024),(189,4103507276490550193379988303330092996650025004),(190,12953264180),(191,103366039732276),(192,103365704056884),(193,10367579129515149041681),(195,11610923060),(197,11806353092076256960529),(198,76171181757485741112827957),(199,10268876852),(200,1032495796014075059726317027380),(203,7010614031154278482062),(208,3568538477255042852988783921808678113652244500),(214,7140121263267862005615655804665865),(216,5903647236803349585960),(221,918838787857105041),(223,1080990369507106969),(224,972883632652877957),(226,12953559092),(232,1153054010859167937),(233,31060210447868074948668515386345249033307017256978),(234,16712081601),(235,136905305628891),(236,106115154256019),(237,1017908634280214676),(238,846774597487591476),(239,77380476696671216616177826),(240,131951194325124),(241,869295345074798742),(242,163),(246,1315075283132653572),(247,1387177408666705940),(248,103365100077108),(249,95118829854760),(250,11611185192),(251,1013428673682931764),(252,11073388584),(253,11074052136),(254,12282388532),(255,11611185204),(256,72543814286602805991121041),(257,11074052148),(258,1017921276784058409),(265,103366643712052),(268,1117013664135692420),(269,139104932823202),(270,6653432572926306143540192748372038),(271,284383376910356671442520265639241393632099575961821206),(272,96218475716648),(273,1085494518957334568),(274,100616522227752),(275,127005875298344),(276,127004801294376),(277,8458787400623784877037375919276092),(278,534855084482189494377037168665),(280,102770058924566647511883801),(281,819750800901324841),(282,1035923583015108649),(283,1035927981531652230),(284,401138819528116293078366986280),(285,130868618329269356340879401),(286,137451705606319),(287,51177002005960281370007534318399832068),(288,139100167544884),(289,1080987620057137356),(291,732948758678933967724783665156),(294,136349710737557),(295,792724804889280552),(296,96768164659240),(297,487335527000796358573901588477979444715540),(298,91270472073256),(299,8855234388183684874281),(300,96768030212136),(303,4381396661447762810908725589016629),(304,12987016787981905879119),(305,13577312601638340780073),(307,1540278906820091926),(308,1085494518890119208),(309,4612100396326712680468),(310,102266259734690),(312,96725429056282854917668884),(313,13577312602188096708653),(314,2211045117290069552543044051877937),(315,4169401060404111065105),(316,65965028594442885849791366539604541461),(317,767554863178799545422083964932),(318,1116972981668618280),(320,130303738839080),(322,1002834193910409026763430764550),(323,139098488995880),(324,8117297060244500955284),(326,131956496638158),(329,13577312602188096593959),(330,14020088499305101885472),(331,14429986963),(332,138555176222816),(333,16778911919),(334,84672664223886),(335,13208337187766832455727),(338,105016045478050),(339,12685107252),(341,860287595594170409),(342,72544035534936202129121321),(343,623996742056125375612229968025),(344,1072082069062486778537545236501),(345,5030433766649328198130347169816625),(346,16779059393),(349,8194885793540530675556662273974297),(352,284383376888055926244030212271090913694069323976785964),(353,6490995067490967778500007690502168),(359,16980090932),(360,106114751782952),(361,97318524297256),(362,1085456580906221608),(364,1085469776657268881),(365,106114751766568),(366,97318390079528),(367,132503030833192),(368,869292045734387854),(369,16174817442),(371,8032775075259019681438149892390972),(372,132504104607784),(373,132503030603816),(374,15385147560759206051860),(375,28135300469020532069232304747031250388287192449030),(376,619044981530017443443004334232),(377,7084234340171398946840),(378,132504305901620),(381,14351864157159685283844),(382,1135007168165814326),(385,124825760307802113252712527),(386,262462935697606831461552660484),(387,41874921398445463645583177987012993077),(388,824253300681654312),(390,17614360242809067532637432951517421589),(391,864795043981426740),(392,132506654711860),(393,32039670540121858879045636),(394,104465886789684),(395,8782540869556344792471200375939080),(396,140752992198846),(399,37782326446705681499455508),(400,13318932063474063417350),(401,103915527094324),(402,103363288014900),(403,127006882062376),(404,97868145918004),(405,132506252337342),(407,15200585517488947904520),(408,8486398587000874860689),(413,279807698175894996663237214240),(414,594280740024566109370760577174),(415,1040435979809603719),(419,138553968042077),(420,124807187562548),(421,4169401061503622676497),(422,69521499733009299931471897),(423,6493974569610130808872),(424,124805576818740),(425,14429610036),(426,139100905013300),(427,279794096136858633875023380488),(428,77380476948901385064865945),(429,860284847150874779),(430,76171181937651717447098421),(431,105015844151461),(432,127008022970551),(433,139104395477044),(442,1153054008442896436),(443,9297848144166682435708),(444,170157302216110281359824228879834150019076),(445,1017926228882333748),(446,824253300681654417),(447,12581147859022191575048),(448,12282339380),(449,4612122917624860950560),(450,16980123821),(452,74960411299515081279283332),(453,11946467380),(454,1085464827848171572),(455,76473265944720620416843921),(456,1531277205459083284),(460,8117351107837740326964),(462,7707625171273826057926338605858860),(464,65289004846184688071655570),(465,7932969247040316112936),(467,1153027619291414681),(469,7969714099905276977204),(470,76170591664379151309242508),(471,12819202210),(473,4103505915361082509624018350013977353362194476),(478,84122572824711),(485,257522660963008507887502041096),(487,34155733486817281692606484),(488,738665108968112167),(489,1909594969669861436),(490,548888),(492,14648255077280829849604),(493,8264825944947502260245),(494,15385652018895737552981),(495,131951395651636),(496,2535563662182935433296210846588946),(497,950348591616016516),(498,309519165886895821522853093401),(502,1085471975814823988),(504,13691822212),(506,95669055668276),(511,623994323392716784130130509957),(512,1080990368835772479),(514,136903627317395),(516,104465886814355),(517,16175128769),(519,3800421137435417001991),(520,13577880060690088460329),(521,140753663434942),(527,12101532530699741110277),(528,15053020595190753755202),(529,27808430027330176501858324),(530,14021056788619625930829),(531,12617670708),(532,589386673542740154712599896617036934168580),(533,9798992004),(534,34155954870277359087591444),(535,25691887514817985297719318),(536,37781330218940160975044630),(537,34155991763780351859884040),(539,783716505988833332),(540,9445818456959042052249),(541,2329668623466954147791095498924781903802114586816700334121),(542,446491673577741479286797202429719183958041),(543,15101288663),(546,986377388769288244),(548,139104931938388),(550,103366039601204),(551,968380033025605768),(552,1013428677172789389),(553,123708011634841),(556,13577312602189103489072),(557,1080987620459290767),(559,911223005000680860372758241305),(561,4169256927621164466193),(565,33617325578469875356636771477755063874750354096161),(566,15436669071),(568,7674777877104563585159),(572,139099228020788),(574,139104932347956),(575,12987070839973862809632),(579,140754468864236),(580,129755525840936),(583,257522661221262924919569956886),(593,16979746868),(594,623988277804234894565006475317),(595,12987070839973862948949),(597,594277717488728213050944028805),(599,9445813956657278337064),(600,972861642219069573),(607,819690320177823768),(608,8855473101504662208553),(609,1540282755446136839),(610,19647332212727234408218646),(611,9297843628468399939605),(613,633901168695811223512527077591),(615,7969961814378463568022),(616,1022603762376758845862840819753),(621,20771337599839837449923792546117500932),(626,132506319167540),(627,1008889889078911009),(628,1531276106215890964),(630,1117010915356762244),(631,13577312604388730921039),(632,1080967273655443508),(633,936832844864520327),(634,19647332235247982129578004),(635,137454054760658),(644,623994324093756124719844851765),(645,846774597487468596),(647,20771479601469491091355116563639681056),(649,1139542662556950688),(654,139102583783488),(655,32040039506532928642973762),(657,14905446628856175190060),(659,16644562998),(662,137999716352052),(670,136354543108289),(672,1153045214162247887),(674,116009483796532),(676,1040455772025577512),(683,487303126885849985666127102890797844348972),(685,139103388934184),(686,120409275179158),(687,11363757335096324431892),(688,1116977929470992516),(689,8707750515283405938852),(691,138546787024920),(692,1085462629093277736),(702,7932820611758059298951),(703,9187455935386055524416),(704,126034427818946618084982790),(705,72845344517507293060857896),(706,835668),(710,63173937978606307440132229),(711,61147003104704681136526135748672733228),(716,8892262985418631422092),(717,886458767811920793275585716262),(718,76472897009851241659121704),(721,1139531665762648237),(722,1135039063399170220),(726,54504352009753514187822073206347735048),(727,2072801),(728,1032552009625782555438439956524),(730,10367633169960086642720),(731,4611978784842451255318),(737,882795697186939013),(739,1080995317645164718),(741,13691822215),(742,12987588770973440770080),(743,1153054009516753060),(744,16624574865259053319356424),(745,18777495633400771577538788006216318993),(746,138551283908662),(747,130307229155533),(751,58337681405919667629990028),(752,102815344263220),(753,123707810013326),(754,107763146588212),(755,1153054011731607725),(756,118211393101977),(758,1085491220020060320),(759,139104328851662),(767,140753663434957),(774,4612122919274396909628),(775,8377402720568368475406257415856166),(777,15503720512),(781,15384998935372755279892),(782,89464532510094128935411720),(784,9150274191577006022788),(785,118211594469529),(787,84122438541352),(788,136901479268376),(795,8117490733720175542417),(796,262470492295739758672506667017),(797,279793189258058012312113192982),(798,84122707042437),(799,72845824340035836140724360),(800,14942159957622517809158),(801,8194355942810861777646657154154518),(802,115461003051155),(803,1540282755446136851),(805,1153058960272392398),(806,14362132566),(807,972865490711134229),(809,12986944728738264948768),(811,9298285040065083605182),(817,557138005115926724832186736680),(825,15237474527328594223145),(826,16710795328),(827,16980516957),(828,136905372737751),(829,1585320401322909713),(830,100615381352488),(833,127005875159080),(834,104464343285907),(835,1769950938648330244),(836,7464206540633064714832879181865006),(837,1787965337157812228),(838,968386082822684822),(839,1823994134176776196),(840,932335293691895860),(841,1002834193910409017964586123268),(842,15385147558008749203476),(843,876646),(844,136904633532480),(845,15385147558008749203492),(846,11843318661460032880688),(847,15385147560759206092853),(849,1010196854899879905402200621122),(851,3481873),(852,16710942784),(853,1085469776657268776),(854,1751958533056086060),(855,61149619869826657326050117828892696617),(856,9335043388883439091857),(857,9150512914246113951894),(858,13208337187768711176199),(860,1080990368836075673),(863,3449113),(865,3514649),(866,3547417),(867,114852565035850290759737397),(868,67128305961886399807326534551321444372),(870,3350817),(872,3252517),(874,12581242458804897357860),(875,3252519),(876,1040449174620266536),(877,99141067442040627991724057),(880,2892073),(881,3481897),(883,3547433),(884,14352044320389790793794),(885,14499618272979467206722),(886,1783483730447679532),(887,3210102794234831904775),(888,1819512527466643500),(889,1842030525603495980),(890,1032518163355671513021666828373),(891,8855477596308196442244),(893,37781330218940160975093792),(894,4612100396326377136148),(897,3547445),(898,136904230961248),(900,14942245541958624911366),(903,3547447),(905,16644841536),(906,9482747909024709877845),(912,3547457),(913,138554573168781),(915,3252549),(918,3023177),(919,8338919220998489505940),(920,2941257),(922,14942340130748496445506),(923,127008023134343),(924,16711950489),(925,27381252195),(926,118207566995527),(927,2040033),(928,1896082519909613618),(929,10268893316),(930,10920940892388331929625),(931,279805581116707001826910928921),(933,6267544374017579297857590547357737),(935,6267574083974059259697620790468649),(937,124830814715678307857653801),(939,3514711),(941,7969714099905612628008),(942,596752085450613596406068346920),(943,1585320400853245984),(944,32040076422541273222185026),(945,29319919527918515348176916),(946,93393689024843901089357865),(951,1080990366688346265),(952,8855473101505131970710),(954,1945622115810689074),(955,8486322019207656554536),(956,8486322003814359539752),(957,1032474032877309665139050577926),(958,1085462628959060008),(959,119860458823823),(960,3481959),(961,1080990368836100249),(963,106113744142376),(966,1843393),(968,1085479671993499780),(969,16980517095),(970,554652149333016023876988485685),(971,1135039062995271720),(976,3481969),(977,132506653720616),(980,1315111018065862660),(981,1477242804748230673),(982,936843839980765224),(983,132506654728232),(984,84628386433217748785111057),(985,508966136084504593),(986,51177427936563469212387987540404125700),(987,136354073264332),(988,1040449721154461736),(989,326708294441536474949565399557275728879752),(990,626473225859619067144766341282),(992,18135842874288826065534996),(993,6490990115732212580554297724862505),(998,89464680084040121072164881),(1000,767539449005588005235791544324),(1001,614090803299835228501134426244),(1002,517249969057423829932858075905109684240428),(1005,1153045214162190481),(1007,1130530514560278732),(1014,1000352269977598010409617891360),(1015,1153060604505948184),(1016,103365100085300),(1017,13577366650331427348521),(1020,990887586540167220),(1021,58492684724692180905938662918130573337),(1027,118761685328007),(1031,1080970022434512948),(1032,841888691062047214720103292933),(1033,13577366650331360239657),(1034,132506655047873),(1035,1040455773099180166),(1036,1085494516608581673),(1037,16980582463),(1038,11363757329598632009769),(1039,10330469437794794242065),(1040,37782510914149167978160176),(1041,1711436584052023349),(1042,8301732974134400450693),(1043,8215069165220513699564082417418244),(1044,4612194975767178092576),(1049,3800421122591674408982),(1051,1337599329254555670),(1052,10330559516384881221654),(1053,31435465893740974772355080),(1059,1261038133911388167),(1063,19647258416744840498020384),(1072,7708226811039982178460666365280301),(1073,7969961801733610045576),(1075,12987016787981905698841),(1076,1072144329443128163047143702532),(1080,262463237633895815541051154436),(1081,8302025743848468701344),(1084,1080990369104511136),(1087,32039855025580842439712786),(1103,13614165527149926465544),(1108,27808430103891370167140360),(1110,31435650392705808942235656),(1113,11806479192865823432736),(1117,17181941950),(1121,136349240836228),(1123,14647012062339038109700),(1153,10920981424784978264089),(1157,1540287703718486098),(1158,12618036870511105556559),(1159,14610298737421724516418),(1162,2535563671855448907461402672087084),(1166,106115691282594),(1168,11363577188362450542617),(1169,3383639),(1172,3383607),(1173,18740379517029239962648584),(1174,25691961310803128658108438),(1175,3416445),(1179,102762605791365006471888902),(1181,1153040266292764879),(1182,309519165997544756919495245870),(1183,34155991642168315493908497),(1186,1531274456680013844),(1187,118761685926041),(1189,136901479833684),(1191,3121521),(1192,309521886228302930912586989648),(1193,3579082717201176887313),(1194,12550668438),(1196,3800443658184345960468),(1198,141303955292224),(1199,124825649627337670324174870),(1200,139104932823228),(1201,1265573624208392224),(1204,34155954870293305429254226),(1206,1139540463332327612),(1207,17247993920),(1208,31435871731111196889522198),(1209,12282282134),(1211,3416405),(1213,29319919527919614859722784),(1214,3514721),(1215,1445708812874547232),(1216,34155733495837676966060064),(1217,279808000370424893023302664236),(1220,140754468831420),(1221,114359478132871),(1225,855768051907453070),(1226,16980574422),(1229,3023207),(1230,262470492037476332793191841836),(1236,123708011364494),(1237,4612122914324513988633),(1238,1441256888481480736),(1240,84122639433780),(1242,3416373),(1243,1153060609002676412),(1247,3136315816840482070533),(1249,111233277801785856627122193),(1250,29319845709414273399390228),(1254,1261043631469543441),(1255,3514709),(1257,2072825),(1258,3579082717203525869585),(1259,3383655),(1260,116010759012502),(1263,4169401036213244305413),(1268,123709487784083),(1270,37783433282875301464260644),(1272,9445602263832338890897),(1273,106115154460822),(1276,141303954964544),(1278,113811198836890),(1280,257520847020840731086673985561),(1281,18135916674775919785852948),(1282,2150098843603716459575852614696964),(1285,3449161),(1286,3910993502292410744876),(1287,31435650392705809076453384),(1289,17181941998),(1291,8782540868951955669640180626825224),(1292,3456759802610970310560007358970267057571020804),(1294,15167496261),(1297,140750441693329),(1298,127005875159175),(1299,3449129),(1300,1265541735216627734),(1301,117661570228367),(1303,1589839394113216572),(1305,37783433305410893599178784),(1306,869299194305052825),(1307,1387141674270367780),(1308,11990861078954968186946),(1311,15503769766),(1312,1481734860644581396),(1313,1040455223410442393),(1319,14765744338),(1320,16980336855),(1322,139103389196452),(1323,1396149973036736550),(1324,139100905914530),(1327,139104396042461),(1329,132506252443793),(1331,12101573072442370629649),(1335,1396220891536728102),(1336,117661570228358),(1339,19647332235247982129446932),(1340,1585329197751697440),(1343,138000387637410),(1344,16710983744),(1345,28412966863738020437475350),(1346,14020088513050473668653),(1347,3514697),(1348,2695465),(1350,34155733387751284634075144),(1351,1950076232515354632),(1352,140750441808034),(1353,3121493),(1355,11806425149670160670752),(1356,12987016787981905371153),(1358,9298244448833222549543),(1360,136349105725449),(1361,4612100396326712680473),(1366,11437373169107428777991),(1372,12101573072442370629640),(1373,12101573072442370629657),(1374,136901412257846),(1376,93700274433818185980854294),(1377,1711498158918287452),(1378,3099219650764966346758),(1379,69823804902881143901438114),(1380,15680241395802042581017),(1381,1535784652907249672),(1383,279807698175895011507852148768),(1384,279807093712985204193264795680),(1386,141303955292272),(1387,31435023104301719850500104),(1388,7674638263316085088398),(1392,15384967400829044949012),(1393,106115557081250),(1396,11363577184513824161817),(1397,16980582641),(1398,3481929),(1400,8707709976289488437393),(1402,32039855016569794759639046),(1403,990895282383364229),(1404,1139548159443697837),(1405,137452846563503),(1407,29319845686869884097691656),(1409,1531332180906229780),(1410,27808503967441504128147476),(1412,257506036793998641153001570312),(1413,106390084249001693230407705),(1416,26297162157928486757777430),(1417,113260906021007),(1421,1531332181376016466),(1423,2629913),(1424,123622995615119366364069913),(1425,16174932161),(1426,140754468847806),(1428,11437445226701668032534),(1429,1080990367291875392),(1430,124257968726189),(1431,1261030437799796758),(1433,19647258394216945212899336),(1434,9335174030108284944436),(1435,15237479035876493942822),(1436,16779165879),(1437,1261030437799796756),(1438,104464343220247),(1441,3023129),(1442,10330559516385485201430),(1443,594278926303732231058777817224),(1444,16980517052),(1446,16711868569),(1449,8855513642148115456150),(1452,720660062951104521),(1453,1040455769877504071),(1454,968371786755506323),(1455,972865490711134341),(1457,16711950529),(1459,487341180580491557492088282609732657807376),(1461,6287809439765484010379097906970646),(1463,106115154460838),(1466,126458199326803),(1467,1080981565830127687),(1475,463918594066292761),(1476,105015642783906),(1477,131403921899695),(1488,589386673542727774707744133008072867201028),(1490,1008885487810977801),(1491,1396256630228049942),(1492,12282380441),(1495,140749166706850),(1497,1396163717401862163),(1498,1396149973036507155),(1502,2072769),(1503,10805051408),(1504,108202698242201285109932073),(1505,74961518311344329976971412),(1508,911201249501394458749705191504),(1516,136353871487108),(1518,1396161518378606630),(1519,140750441906352),(1521,16980517102),(1523,1000352269977598010409483690016),(1525,1711436584052072507),(1527,13208337187768711766095),(1529,1441255788969967648),(1530,12101532530699875459097),(1531,12101532540046865457160),(1534,15680200863405396246536),(1536,118761684787223),(1537,1531292598890307652),(1538,136354877808745),(1539,139104865722574),(1541,31435023095294520595759112),(1542,17181819073),(1544,7674638256168252850309),(1545,66800715491499987898056844),(1547,118210788769939),(1549,972895730904801415),(1552,140753663000738),(1556,1126017567943016582),(1557,12987070831177568526368),(1560,29319919473846178935898120),(1564,14647106643980540108804),(1566,13023869716791220813832),(1569,1153058959668330702),(1573,106397573658627413702639648),(1578,11437445232199360462895),(1580,28317776302989068642130713966038496449290116964356),(1586,140754200223897),(1587,1585329197751713884),(1591,139104932782233),(1592,1540298698834763798),(1597,1002765588071216758497387053122),(1599,118757524643975),(1600,1612350795918622799),(1601,972865490711117959),(1602,972895727750684820),(1603,104466155307150),(1604,14765203603),(1606,279807698139001511263657599014),(1610,15839584420),(1611,2040049),(1619,17181450402),(1621,1657456611449176161),(1623,7121298999747663904913),(1624,11806208974137992618001),(1625,1855540226450571272),(1628,4612194978516762591264),(1629,114859759342597481028755488),(1630,16711950551),(1634,9445872489157440684194),(1635,16980345025),(1637,136904298954968),(1639,93091900179186579986096153),(1641,17181843631),(1642,140749233717398),(1643,17181917367),(1644,932349588215693462),(1646,132506655138011),(1650,68010194893606654997430422),(1651,31435650392699209456427016),(1652,99143871166979902219583558),(1654,16980222140),(1655,8892253978219376681096),(1657,16980517039),(1658,1121514515453911188),(1659,446468079780826202061856875920495798173762),(1660,131956831232041),(1662,16980582590),(1664,2040001),(1666,3568273057008844520987282489614878585668354080),(1667,1130507972356915350),(1668,139104396001444),(1669,19647332235249081641074710),(1672,140752589652184),(1674,118211594543239),(1680,1013423728363749521),(1682,140751515803838),(1683,123709555318929),(1684,13577312605488242237457),(1687,2695489),(1689,111225344864159681416273961),(1694,1315075283132653589),(1695,1540287703248683030),(1697,1139535514053419196),(1699,16980517084),(1701,15089819494550180372486),(1702,16980582575),(1703,15385147560759206117436),(1705,972861642084851847),(1706,1040449725517127830),(1707,571993285661066193087746924678),(1708,74961665921310322167300244),(1710,140749032390806),(1712,15385147558008279416877),(1713,131957436235919),(1714,120410953269398),(1716,13577312605488242499632),(1719,15167946901),(1720,1648378493358686247),(1723,968387732090126486),(1724,5111704542923278298332844489015432),(1725,11400479697451006214164),(1728,13577312605487772336169),(1739,1121515609998917656),(1740,136349710721158),(1743,210469454010749894714980565017),(1745,11363757328498919055401),(1747,15237573608719084118071),(1753,1022632168259496368033604354070),(1754,115154243070420634778779670),(1756,7969961801733610045575),(1759,65289927286972264288927876),(1760,6247145584145743035067464222392326),(1762,71945804071843358302318007261224648710),(1765,119687567288493311217205314),(1766,79170474549257),(1769,75867696095160893629923471),(1770,8781690629361354981542),(1774,11437445230550093045801),(1778,272378244514514778272236494870),(1781,13691822229),(1783,972895727750684808),(1784,13023815693936053395461),(1788,127008761372879),(1790,4612122914324849532953),(1793,3837386685925652897799),(1796,118761685827737),(1800,118761685827763),(1804,34155733486812333420478472),(1807,1387177408666705956),(1809,139102583701558),(1810,10330559500991047294984),(1812,11806479192865823432752),(1813,11806425149670295044137),(1816,1013428127484100761),(1817,11806479219254303899693),(1818,9261337508718981775522),(1819,13577312605488242360365),(1820,96718677692073663508422681),(1825,215427258796966969311368495124),(1828,14647097636781151133702),(1831,126457864577158),(1835,2292169806059659504054935750869000),(1837,118209782366374),(1838,1711473419906539573),(1839,11806425149670160539665),(1840,1080977173958058118),(1842,11363487112520941248532),(1845,16175128774),(1846,119688268305299409180672066),(1848,968374536742650001),(1849,1126013719048093846),(1850,123709488152729),(1854,16175128742),(1855,140754267152567),(1859,34155954847771458531885124),(1861,111225344855152482161532969),(1863,1639371844329504829),(1869,15089819494548301324294),(1875,17181368473),(1879,1585335794821341216),(1880,7637744768020833730696),(1881,7261830578286269596025549368918039),(1883,14020088505352482988085),(1885,435612606275438937280907693534607654928390),(1886,14905446628856040955950),(1889,1540278906819895303),(1892,9445813956106448535702),(1893,96718677764131257546350633),(1894,16779108527),(1895,17181425775),(1903,6494042131851214160008),(1909,7010550962617083674769),(1911,279807698139001511263187812377),(1912,139104999932077),(1917,120409275236494),(1920,12618036865013211652115),(1921,6004316231099044674818780978003976),(1924,6752292051881731293334),(1926,1787965337627672585),(1928,132506655047886),(1930,32040334654437557770166290),(1932,76171181955672715442585733),(1933,136349710737540),(1935,136354543149262),(1937,1117016417277452433),(1938,16980574272),(1940,11474266673745844420628),(1941,9298240001318218727588),(1943,1135039062526894289),(1947,119997989129284845159678022),(1948,16980517071),(1953,118209782268051),(1956,1613965),(1961,2150158273491163044391430960373764),(1962,1116971876787429401),(1966,9224453027221933916310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa2c9c36f13d9 0x27c0b380bf00fe 0x66c04b849305b2 0x6ec4aa819f06fa) (w 0x6ea1bec1b5023a 0x1fc31f45bd823a 0xed4209400d801a 0xdbc11d44138cda)) (q (w 0x11ac0948f5c8477 0x2b62415c1a30726 0x29423383af05ba 0x79462186590caa) (w 0x1ec04081e088cf 0x78675e87b480f7 0xd0232ac1e50f0d 0x4c419ec1e5067a))) (q (q (w 0x160e04885828f0f 0xb8a3dac4590a3d 0xed41b0482d83ca 0x1fcc0bd825286c3) (w 0x189a0bdc1ef0902 0x7be113875d1e86 0x2f2129c12502ad 0x2f60da8cef0efe)) (q (w 0x33bc05e848d001d 0x59c31340bd85d6 0x4c40f142eb8336 0x34220f1c2db05a2) (w 0x36c570448d92da 0x145452a863703ce 0x81610283e707e2 0x18de0f2859f1ce1)))) (q (q (q (w 0x18e620b86390839 0x794092821b1015 0x1d7477883088ebb 0x1a0a3aec1e50c3e) (w 0x86c27182f10262 0x1d7409b81e50c3e 0x1ef2178c4f90a42 0x86c446475d94b2)) (q (w 0xbc60f284f905e2 0xd1c44785d50f0d 0xcb4178c50305e2 0x29dc1b289608bab) (w 0x148a3bfc1a905f2 0x1b14381882704e2 0x1dcc031806b0e42 0x6a4073852f1862))) (q (q (w 0x39c40d877e84e3 0x1b1441387ec8eff 0x1dcc031806b0e42 0x39c240852f1862) (w 0x28c3dd47bd8352 0x10ac03d82b3006a 0x6141a7816702d2 0xcec04882b90312)) (q (w 0x147c22b84610f6e 0x1fa452881b50f7a 0x12e453b83650ba6 0x6a407382f90a42) (w 0x32c178877f11fa 0x13e427d85010baa 0x6c6df403583ca 0x1bb43e08101118e))))) (q (q (q (q (w 0xae416283bb069e 0x7941ca839705f2 0x3af4035882682d3 0x1b141e38847028e) (w 0x5a46b487a70e42 0x1edc3f48091036a 0x294422b8461127e 0xe5c138851f08ba)) (q (w 0x1dfc47e84e3006a 0x12e409b80e70352 0x140427d852109f2 0xbc424085d50196) (w 0x1ae0f2821a806b 0x47c26c84050eb5 0x13e403541698366 0x28c6cc86b08437))) (q (q (w 0x79415c82b3069e 0x1ae416e835a84e3 0x61411c87b9069e 0x794644836515ee) (w 0x322413884f5030b 0x22c04781548473 0x25f4021415583ca 0x1c6c38f89771416)) (q (w 0x8e41e080e90e32 0x32240aa8271030a 0x174c3f481b3023e 0x23f417c84f90972) (w 0x32c178821b1016 0x1a32021c0350baa 0x1ae476689550eba 0x10c1c981b3023e)))) (q (q (q (w 0xd410d880b0c3e 0x37ba01ac1e509f2 0x1ac48240438366 0x231a01ac4f9006a) (w 0x25dc0a38839003e 0x1e9c3ce86c50e06 0xdb41dd86ed0bb6 0xe541cb81a901ce)) (q (w 0x1e8471b858e803f 0xe5c00f89210dfe 0x214021401f872a 0x13e46a380348087) (w 0x6160f281ee806b 0x1eda0f7c6050c91 0x187c5288ecd0b3a 0x13e40f285471bf2))) (q (q (w 0x19dc4828035180a 0x10a01ac8d50436 0x6a43ee87fd1b2e 0xd2021c4b90356) (w 0x15b440140358436 0x9c628188d48473 0xd6e01a82b39212 0x13d600583b50f0d)) (q (w 0xe54162802318b1 0xf1c62a8a370abe 0x1c8438787031c72 0x2872011c2f906de) (w 0x2fbc62584ef0a86 0x1e143d3852f0a3e 0x229c46787330ee6 0x1ff2277c56d0902)))))) (q (q (q (q (q (w 0x1c8401183c30802 0x12e427a82fd09de 0x13f4282836f0016 0x10c45388cf0b0a) (w 0xd41ad850311a6 0x1b2463d801e8047 0xbe42b684811b3e 0x3c34547404381ce)) (q (w 0x40c1d986ed0f4e 0x7c19d892d057e 0x10c1b683671306 0x120448088c501ce) (w 0x5a4406401f8ada 0x6a400f82f08087 0x241c00588f90086 0x8c46b850109f6))) (q (q (w 0xd6c64b803506b6 0x7d42b18550803f 0xbba011c2df0b2a 0x1164023829301ba) (w 0x2ae43a281470bba 0x282c51386bf0f42 0x1c6438d871d136a 0x12041ab8a971302)) (q (w 0x1d41b785730592 0x325c0c640358352 0x140c46788a7006a 0x235427e81370c56) (w 0x185201ac01f0a06 0x140c46a80351b2e 0xc5c3b940358972 0x151c2c882308087)))) (q (q (q (w 0x2a5c1b286ae808f 0x1c7c02389050ae6 0x1b0c4da89770f42 0x148459d86bd0d82) (w 0x235447b80e70352 0x13e400f80351212 0x10b46a38904808f 0x242400f80e709f2)) (q (w 0x11e02388d5006a 0x3761de863d0855 0x255452c8af904d9 0x5a60f2861f01ea) (w 0xee427c81b3023e 0x202c01a89090a42 0x2422118c8f7008e 0x8c4149c0350cee))) (q (q (w 0xb7e1db86b88463 0xb7c1d78a5915f1 0xbbe0f2861f0d72 0x202c01a890909f2) (w 0xa4c1188553008e 0x8c626c84ce808f 0x2c01a821b11f1 0x1ac46b4293808e)) (q (w 0xbc6023803509f2 0x218a19dc42d1019 0xdc3f581c706ee 0x15bc26c80db080a) (w 0xde25684c7120e 0xda092c1250461 0x6cc09240378436 0x260c2948d32824b))))) (q (q (q (q (w 0x39941c98367078a 0x1be43cd8f5d0f86 0x47c26886030e2e 0x49417e89470366) (w 0x2c462833b09b2 0xb2401b850109f6 0xde27c806b0ade 0x13e401b806b120d)) (q (w 0x11c01a801f05e2 0x2b54308401f8526 0xd4023801f0b92 0xd633c88ca803f) (w 0x14e449d84cb0c95 0x232c26a866903ae 0x7c27c80350016 0x207c58f8cb0806b))) (q (q (w 0x10ac0808c16806f 0x93c02f80810286 0x2004005833103ea 0xf6c2af87010d86) (w 0x1bfa023c34f046e 0x22142af820f1592 0xb24400800b11ce 0x2c0da84c08103)) (q (w 0xdc3f080810b92 0xa6440083db06de 0xebc051816e806f 0x6d44aa84a504da) (w 0x2c023408183ca 0xb7413281b5110a 0xa641dc81550102 0x1de42154047836a)))) (q (q (q (w 0x11c094812f00f6 0x1c6472f87e10016 0x13d4442855f136a 0xdbc40083db0b92) (w 0x13e438280370532 0xd600f80350436 0x7c01a84d9009d 0x122c248800e806b)) (q (w 0x11e26a8cca806f 0xd601a804f89f2 0x49673a88731c61 0x1ea118c03511a9) (w 0xb743d68331018e 0x10aa063c1e51ce2 0x73c75880a10116 0x244007408b80f6))) (q (q (w 0x73c791808b017e 0x17fc007408b80f6 0x73e0dc85ed0cda 0x2ca4124813d152d) (w 0x26d449486e30e32 0x333c1b786f90dfe 0x15bc4468909041e 0x6e447b84c10a26)) (q (w 0x10ea09ec9050592 0x15cc22f843d0c3a 0x154c46088fd00ea 0x1e8457686e309fe) (w 0x1f2c38089cf0dfe 0x3b2c1cb83950e06 0x242466789b50e32 0xd8444689050b5e))))))) (q (q (q (q (q (q (w 0x13e421f81cf027a 0x7c477880b0462 0x29fc235413d806a 0x4a4501808d0cc6) (w 0xe4c3b8810117b2 0x3c8c063888d180a 0x118c3f481b9087e 0x16bc484836f120a)) (q (w 0xcc460b412983ca 0xae40aa80810116 0x4a419a83c10202 0x26d449487a10e32) (w 0xbe466786f90dfe 0x1fa479180c7111a 0x202c07383b908c6 0x24241b789050372))) (q (q (w 0x31e21f81cf0b5e 0x1524185808d0ded 0x151c1138e5b1ce2 0x1324560408d83ca) (w 0x66a094c5470202 0x9440b3820714de 0x20416e81f50116 0x333c37c89290252)) (q (w 0x244046888d05f2 0x3c8c6fc853b001e 0x31c23187e90a8e 0x6e41b780e70772) (w 0x73c2d78909120a 0x13e409e880b087e 0x7c01a88ef0462 0x72c26b81248103)))) (q (q (q (w 0x2142c1408d83ca 0x13e404680808123 0x7e00f803511de 0xd644c85031149) (w 0x393c05b4081912a 0xb4c76f40c788da 0x241c28188d2824b 0x23e428188cc8253)) (q (w 0x8c627c8cc6827b 0x18145c5823516dd 0xcf473f865b0266 0x4ce1d2866b0016) (w 0x3b22127cd630cb5 0x174408083a9036e 0xbc60f28ca68527 0x7c10d8d010101))) (q (q (w 0x7c11888a28437 0x6dc1d142318436 0x23bc11882b28663 0x206447b421b8436) (w 0xace1f5841e8463 0xcee3718aed0b59 0x13c10d801f0e25 0xe7c1e6401f8436)) (q (w 0xe9c30f82db03be 0x724484838712de 0x13b2027c1e51146 0x79452141df8106) (w 0x22340f183308437 0x29e46f8837883c7 0x7c48288d50902 0xa5c0bb43319016))))) (q (q (q (q (w 0xcc40d387e90752 0x23bc5de89091016 0x127c78a417783ca 0x5dc0f143318942) (w 0x2a842418afe82ef 0xb8c0bb41e38fd2 0xdcc376417783ca 0x17f4013433d86d6)) (q (w 0x12cc0a3803f018a 0x235407389c51072 0x1da4362870312ee 0x7c24088670ee6) (w 0x23bc45189050352 0x58a013c80b02ee 0x1edc2cb89b70926 0x198479c861f14a2))) (q (q (w 0x39c6fe81e31212 0x228c0d4801f11aa 0x5dc01381e511de 0x300455d40279016) (w 0x58e35e872b168a 0x40409880eb1119 0x12dc24d83eb099a 0x138c0b189770966)) (q (w 0x23bc01388fd003e 0x242440588d501ce 0x3ae48288a3177a 0x1d443385730085) (w 0x3ac16481a9079e 0x202c4778027120a 0x79417180eb803e 0xb8c45141319146)))) (q (q (q (w 0xd945a4416383ca 0x39c59d86bd0c36 0x7c6fe89090352 0x202c07588d50262) (w 0xaca013c02711de 0x9a075c3eb1482 0x9b2098c8a30f1a 0x79448e417783ca)) (q (w 0x9b60f28a9083c7 0xc8a171c1e514b1 0x794571432383ca 0xd6e0f28b8886af) (w 0x27c21b0c1e5175d 0x7941f1436783ca 0xdd60f2837486db 0x288a1bbc1e5195d))) (q (q (w 0x7941c6437983ca 0xe360f28ac6870f 0xfd2144c1e50511 0x79421b439f83ca) (w 0xe9e0f28f088747 0x33121d9c1e508f9 0x79435843cf83ca 0xebe0f283ae87c7)) (q (w 0x38d2152c1e50549 0x79416c43f583ca 0x10060f285de85b3 0x3082170c1e505c1) (w 0x794002441f83ca 0xe660f28398800b 0x48a1c7c1e5071d 0x794060412383ca)))))) (q (q (q (q (q (w 0xb560f282d48183 0x3e221bc1e50d55 0x79434840f983ca 0xc260f283088877) (w 0x802134c1e504d1 0x794222420183ca 0xd8e0f28362887b 0x9a0f2c1e506f9)) (q (w 0x2a8c46a40278b5e 0x4c400f80271212 0x35943db40279016 0x2d405f846d0886) (w 0x134c236829c8263 0xdf608f84a902ce 0x189a1e6c1e30799 0x3c60af815b01e2))) (q (q (w 0x46427686270381 0x1e0c45140f181e2 0x64c1444119804e 0xd3c09880b51b32) (w 0x1fa40aa82dd1d62 0xebc1be862704ee 0x6cc35c811f0726 0x4644828027003e)) (q (w 0x181c68a413191de 0x1c1c4618205180e 0x377431e82e305de 0x208444687e91212) (w 0xe4c1da837d04ee 0x7c35c811f05be 0x235448282c911ee 0x23bc08c8131004e)))) (q (q (q (w 0x9c0e480f08233 0xfdc18b858081e3 0x283c3b9876907fa 0x120c16381ab0cf6) (w 0x1eda098c57100e6 0x19845288cf3079e 0xc1434d41c19e72 0x1dcc3b482b11ac2)) (q (w 0x9ac07482f906de 0x35941a780c6840b 0x255421b80bd02aa 0x36c129888c8563) (w 0x19ec3b482ed040a 0x24241b782b10fd2 0x25541be86270382 0x7c25c81b3023e))) (q (q (w 0x23540b1813711fa 0x18f44614253804e 0x36c3f482b1877a 0x704484826b0262) (w 0x6cc08f895506fa 0x235447b88fd003e 0x94e0b18253004e 0xbbe34d81e90b61)) (q (w 0x24240ac80db04d5 0xb446a81c10c4e 0x7c0d9811f12aa 0x94c08c402d804e) (w 0x3c4451411991de 0x306c6cc8c8481e3 0x135c0e5808d1e3e 0x28d2046c119004e))))) (q (q (q (q (w 0x3dc0b980c105b6 0xa5c0cd8627089e 0x46601381c90752 0x5ce2038229147d) (w 0xeb208cc1191145 0x3c642e08f4906ae 0x13242a381fb0aca 0x4640a5814f09da)) (q (w 0x3c40e4804f0c56 0x13e04680271146 0x5dc2f785a30025 0x3d44aa80a905c6) (w 0x3662009c4071aca 0x6cc013411982e6 0x2d423485ee8383 0x5541f187ad05ba))) (q (q (w 0x2f0a129c95502ee 0xa5e3468d770a2a 0x9dc3f4808504a5 0xb8c0bb82970726) (w 0x9c00f80f512aa 0xee448288ef011a 0x704013808d0232 0x110c10c4119809e)) (q (w 0x1eb47588497060e 0x8666cc82dd02aa 0xb3413b8305109d 0x94e17c836f0356) (w 0x94c3f480850431 0x2234137826b01d2 0x7c07a82af06c2 0xee434081c111fa)))) (q (q (q (w 0x4644848173009e 0x23bc482802711aa 0x13e013811f011a 0x54c6cc82290005) (w 0x88c6ab81988007 0x12a40b38b5d0c12 0x55c313807d010a 0x228c17480030392)) (q (w 0x47c013808d01e2 0x81433d4003804e 0x15d401f832081e3 0x1cac19c84170832) (w 0x81c1f386f50e0e 0x11cc73e855107e6 0x1eb46b2828b0506 0xe4c04280bd1af2))) (q (q (w 0x1fa404881550376 0x242413580db01e2 0x1ebc5f1843702ee 0x12e40d985b312aa) (w 0x4dc47e88c1003e 0x23bc00185c90aa6 0x2340278185111a 0xc016802711aa)) (q (w 0xe013811f009e 0xcca016c7a11385 0x147c50284590132 0x12cc27481eb0942) (w 0x2ff2027c2f9063a 0x3a4070870b140a 0x281461e4091800e 0x13c0f584a1094e)))))))) (q (q (q (q (q (q (q (w 0x15cc048831d0966 0xbe46b08977136a 0x3602027c92f1046 0x2a1c3d38a6716b6) (w 0x24616586e50dce 0x1cac3ce84110b59 0x54204cc5730902 0x264497804f1046)) (q (w 0x924125820903d2 0x2c4c03982cb0122 0x10d42a382010fd2 0x15740cf87b7111a) (w 0x17a41d48909055e 0x7c25c811f177a 0x23bc04688fd1182 0x228c0e489050ae6))) (q (q (w 0x13e001802711aa 0x4c0ab81750331 0x100c2b58233009a 0x5a407a85ef0b7e) (w 0x2342a383b9065a 0x4e013811f0366 0x2b3c3b685a70675 0x120403981ab0cf6)) (q (w 0x16f2048c2c90ae6 0x18dc1c78515076a 0x2443f48013111a 0x23447789050a8e) (w 0x4e013811f003e 0xe4c20e8d2f1d95 0x59c311819b07e6 0x55c158805f0952)))) (q (q (q (w 0x47c0d985730902 0x242413580db004e 0x2443f488d50026 0x23447789050a8e) (w 0x4e001804f003e 0x1e4c046404f905a 0x206434240998026 0x6cc046832d0562)) (q (w 0x79205ec027023e 0x2f444680f1876a 0x9ac4ea80db0fd2 0x264484836f11aa) (w 0x9c00f804f1146 0xe009800311de 0x9c001821b0119 0x19741558dd48007))) (q (q (w 0x135c00c85bf0806 0x6dc16d83cc8027 0x82c44f401984da 0x38da013c263057a) (w 0x2b2c25b404f8f42 0x12cc1988bf4811b 0x1af4360897715da 0x18e204cc075011a)) (q (w 0x127c1fe86b50e62 0x12cc06289370bf2 0x27e40e68366817b 0x1a541b2836f112a) (w 0x29e457f87691b9a 0x6a433a40c58902 0x274c46b80c50233 0x7b457440c591a6))))) (q (q (q (q (w 0x1a4c13985fd0da6 0x25dc30d87a10966 0x1db403184150e06 0xf5c1f587730ed2) (w 0x12044e28a7915fe 0x2ef423387d880c7 0x2c0d181a70352 0xeba0a8c65f0c3e)) (q (w 0x22ec24381538b3e 0x5ce00181698cbe 0x1c40bac3af0181 0x25420c2c1fb03ea) (w 0x127c2a889830b0e 0x12cc1f383e90bea 0x2dac5da41bb896e 0x1c0c423823f0206))) (q (q (w 0x6ec3a6870f0d8a 0xdcc43d82f9030a 0x26ac27a80eb06d6 0x227444d88a51656) (w 0x68c0d48d011122 0xc062800b00c6 0x18e2408173003e 0x5cc0318d0106b9)) (q (w 0xd945e440638006 0xe4c50983c30b4e 0x1db439087a11176 0x2ef444a88670ee6) (w 0x23342b6865f02a2 0x31646984810016 0x17cc6408275078d 0x3adc65c8a33052a)))) (q (q (q (w 0x208c680889506de 0x1d9c390892f13ae 0x233453c87730ed2 0x39c46788a70016) (w 0x31446b81190902 0x7c03180e711a6 0x274c00140638006 0x340417982ec818b)) (q (w 0x31440685310ed2 0x20242408003003e 0x1fdc23384e68233 0x2c30f865f177a) (w 0x9ac3fb41518346 0x4640a8880d1a02 0x1fda08cc003003e 0x14c43b48d010d3e))) (q (q (w 0xc00f80c5101a 0x164a062c8090902 0x185c2c58173860a 0x1c1df882b0bba) (w 0xbe434f87070f3a 0x1fdc27384f50f2a 0x3140a8880d1a02 0x15b4240811901d2)) (q (w 0x201440188091b2e 0x2c00f84b900c6 0x15fa003c00309aa 0x5a44788d011546) (w 0x12e400388011196 0x1e00184d5003e 0x10e21682c90085 0x226c47a81a91c31)))))) (q (q (q (q (q (w 0x3166a687ee80c7 0x169c39089ad1649 0x4662988acf0ee6 0x222c04c840d1781) (w 0x12cc2fc896311f6 0x1af435d897713ae 0x54603a81471152 0x335432d8d770b8d)) (q (w 0x6a402141858752 0x1d4466889510ce 0x1304463887a8087 0x2644d58b45067a) (w 0x224444e88a50346 0x10b40758aff004e 0x1d402180e700c6 0xb0a021c35d0902))) (q (q (w 0x24bc173406392fe 0xfdc36f8e490377 0xdbc546824907fa 0x358438341c18592) (w 0x1adc08986431652 0x70403286870d1e 0x13043ca82f9041e 0x38407480630346)) (q (w 0x20341b782c904d6 0x20144018d970fee 0xd74240804307aa 0x135425c81691a02) (w 0xa4a021c00b19f2 0x4cc44282f9041e 0x18e00588e70cd6 0x15fc0b48aa311e1)))) (q (q (q (w 0x232c03a83db00c6 0x135400380431002 0x1e001801f0972 0x1e00386150005) (w 0xa00fc94b1101 0xd62003c007169a 0x10e26c861f0cbe 0x1a031c9770d25)) (q (w 0x2422001c003192e 0x23ba003c003132a 0x14f447741138f1a 0x228c27083470267) (w 0x23dc003862b0006 0x42c07188d4839b 0xc47188fd111a 0x2aea071c0071016))) (q (q (w 0x14f447784a70976 0x2bb43b486d9168a 0x1d343a489770d8a 0x235427080e7128a) (w 0x228c48288e301c6 0x23dc003880b0006 0x146c7a940e3839a 0x3ac4ac83e90a32)) (q (w 0x12042818e870ec6 0x39c099849d0ada 0x1c07188d509c2 0xc47188fd1182) (w 0x38e45189051016 0x25e04b85a108a9 0x238c46a8dfd0211 0x38c40580030267))))) (q (q (q (q (w 0xb3404587e8839b 0xf1a045c9050572 0x35ec66741e58d3a 0x238c08480e7111a) (w 0x2d0c69941e98006 0x29c41938573168a 0xed459c833f0b4e 0x66a100c00303d2)) (q (w 0x816080810b0a4e 0x7a410083b510f1 0x293c0b5860b040a 0x11cc791848b0c4a) (w 0x1384231853b0fd2 0x13e41b780e7120a 0x38c4058aa30372 0xc47188d50212))) (q (q (w 0x20b4071c1cd11de 0x74435940e79146 0x4cc47741cd8cfe 0x4ce001880b01ce) (w 0xbe4085842f11a9 0x202c00188e3111a 0x746073800706de 0x125433684e10fb5)) (q (w 0x7a47aa81d083d3 0x38c40580030826 0x2422071c13301ce 0x83c24740e79e4a) (w 0xb441ab413385f2 0x1a1200cc26d0032 0x4560718627022a 0x74676686010155)))) (q (q (q (w 0x4540af824d02c1 0x38c0de852109ba 0x45645180030752 0x176c10e85a91471) (w 0x31c431a41e98bba 0x1da43b3892f1246 0x2a4c04d420198ce 0x2232102caf505ce)) (q (w 0xab41fc81338266 0x38c00188e311ee 0x97a105c9050ae6 0x18ac46a84dd068e) (w 0x38c0de83a90416 0x5ba10dc5210006 0x5260a48d990092 0xbe437e86ef1a95))) (q (q (w 0x5240ad811d111a 0x127441d83e90842 0x17c46a84dd068e 0x146428d820b0436) (w 0x238c31588fd1182 0x15cc24085210006 0xea407181bd120a 0x52645180e7022a)) (q (w 0x238c0a482710401 0x39e07389050006 0x526419881511ed 0xfe42b88ea70265) (w 0x238c20588f70cde 0x45407380e30006 0x2bd474340e79146 0x14ac51789688267))))))) (q (q (q (q (q (q (w 0x1fc1b642018902 0xe146ae407980f2 0x19cc659421b8cca 0x120c03983f90ae2) (w 0x1f2413082e6843b 0x26c6a789cf0ed2 0x6f410d409b8a06 0x39c08088a301c6)) (q (w 0x193c37e421b9212 0x6f413888d509ba 0x39c08088a301c6 0x39e10d80030a42) (w 0x2cda0dec4dd0741 0x78c060421b8ae2 0x29c104837e83c7 0x20ec1f48dcb133a))) (q (q (w 0x15cc24080730596 0x1274377851b0a32 0x2bdc1c4422385f2 0x12c42b042299912) (w 0x92a11fc19f0336 0x1ccc373824907c2 0x15cc03982cb14ce 0x9241048000849b)) (q (w 0x15cc03982cb0496 0xf9c59682568003 0x18bc4ce87b30522 0x241447e88c10a0a) (w 0x2352125c5470fd2 0x23043f4824b0446 0x24141b9836b11fa 0xd941e4851b0a32)))) (q (q (q (w 0x1c0e483a90416 0x238c07188a301ce 0x1002105c1150006 0x255402880b31b32) (w 0xea41e4837705c2 0x12ec12640b38392 0x241447e820b021a 0x238c05987e9022a)) (q (w 0x39c1b280070006 0x39ca105c0e31146 0x67c58982238c0a 0x223408e834513e6) (w 0xd941d480b30416 0x38c45180e70392 0x92e27e824a8417 0x1b9c49186470001))) (q (q (w 0x63b987670e1e 0x92c2ee872d17ed 0x23dc0008c670c5e 0x23f43f48073043a) (w 0x39c003837306d6 0x15cc240800311c6 0xae41058905022a 0xd941d483c90166)) (q (w 0x38c45180e70392 0x148408e81bc8003 0x22341d281d90392 0x38c45180030002) (w 0x1882000c8a3105a 0x26d46e0400780fe 0x2ce43be8b528167 0xed41a086050612))))) (q (q (q (q (w 0x7cc08e8973044e 0x47433e83090106 0x456001899481cf 0x1c5c3b3847f1a09) (w 0x404685895f072e 0x30146b183f9033e 0xbe447e88c111ee 0x38c482888d0366)) (q (w 0xc471851b0a32 0x6f62d3800106de 0x195c30b83471465 0x2414240865b037a) (w 0xdbc1dc85210d02 0x2ca0dec0011212 0x9bc38c8045021a 0xebc45986fb0862))) (q (q (w 0x24241b781bd0726 0x223417c88c1022a 0x2ce00188e30002 0x26c3a88ec31c91) (w 0x7ec2e183e70dea 0x1274135823f1e36 0x23f446088d509ba 0x2654484836f0366)) (q (w 0x38c29088e3120a 0x8620e4c0010006 0xb741a780b5032a 0x724047c3af011e) (w 0x14943f48085132a 0xee429080b30356 0xc000888d0366 0x19045f340b381c6)))) (q (q (q (w 0x24241b7855f146e 0x248c32384c3022a 0x1dcc3b387210e06 0x238c47e88c10a5e) (w 0x223448284810006 0x722059c0b30002 0x1fa44ca890904e2 0x444680b30356)) (q (w 0x6cc1dc808f0006 0x6ac3f48995010a 0x38c29080010166 0x21607180e70006) (w 0xe4c4948c3904f5 0x16242c581eb121e 0x146428d81bd0e2e 0x260454b81e5109e))) (q (q (w 0x120447188fd1182 0x241404285730592 0x408a890906de 0x23e44682f90006) (w 0x148c32389df0d1d 0x248c556881d0abe 0x1e6c38787030476 0x2ce17c82c90f4e)) (q (w 0x35640b0807f1e35 0x1fe281826b01b6 0x6ac3f488d509ba 0xc07181b3011e) (w 0x45448480010a42 0xed47678d80811f 0xb2454b871d0f42 0x47426e823e82c3)))))) (q (q (q (q (q (w 0x68c0d587e9076a 0x1a041b7808f02c2 0x241404281151212 0xc00083b901c6) (w 0x130c56240858a42 0x1a7c000408f8c8e 0x39246e58652822b 0x1d443b48ec31d5e)) (q (w 0x1274281826b022a 0x238c47e88c111aa 0x265448480010006 0x42208ac88d0006) (w 0x1fa446a84dd00fe 0x38c08a81a30356 0x148400188e30002 0x1fc07380e280ff))) (q (q (w 0x275407887e881cf 0x424281836f01ce 0x238c00080e311aa 0x603f80850006) (w 0x23ba00cc6710031 0x99a03fc0010e26 0xe5448a86ed1872 0x216084849d072e)) (q (w 0x21452b83d11c51 0x273c38c84b507d6 0x9bc0fa89291246 0x357437c8701136a) (w 0x36c0a5855f04d6 0x3702073c109093a 0x248c4da8bb31d86 0x38a438b87191252)))) (q (q (q (w 0x171a078c36f05f2 0xe4c32d8d25095e 0x9bc0b5808b01e2 0x127466a8d5d0512) (w 0x424460853f1912 0x223403f800311c6 0x447781cb11aa 0x38475d411581c6)) (q (w 0x1d5c38b831b1d86 0x1c1c3868929136a 0xdbc24e82f9066a 0x111c2c641618212) (w 0x5841c98d250956 0x4540808f1b03f6 0x189c0e5853f01ce 0x447788c11912))) (q (q (w 0x1fc00188e311fa 0x39e07188d5111a 0x30e46e287cb05cd 0xdbc17c8161021e) (w 0x9bc32141158212 0x5dc080808b0d1e 0x321c0cf85e3081e 0xc642e2846f11ee)) (q (w 0x3a408a83930cb6 0x143437e845701c2 0xbe407384f9051a 0x38c24e81cb120a) (w 0x23f400088ef1182 0xc471810906de 0x39e46a888d00fe 0x1fa438c82cd1c51))))) (q (q (q (q (w 0x36642af898b136a 0x23bc29b80e301b6 0x2473041958002 0x3d240608cd9012a) (w 0x9bc01983af02ee 0xa240b5808b01e2 0x4044aa81950a12 0x72c1dc890502c2)) (q (w 0x322429b849d132a 0x230407180e70a6a 0x238c084800111de 0x2354446807f0006) (w 0x273c58180968067 0x157405487010f6e 0x52c0b7855f0182 0x72c06d80f71b32))) (q (q (w 0x238c084849d01c6 0x3c600088ef0006 0xec48a86d51635 0x7ec049826f060a) (w 0x336421581770036 0xe4c1b784570152 0x30201dc395072e 0x53204ac095012e)) (q (w 0x9bc01e86ed1c92 0x3d240b684a51186 0xec3db809507ce 0x12744aa855d033e) (w 0xe541cb8c890c4e 0xcc1c980f10a12 0x42447e88c10a6e 0x72c44688d511c6)))) (q (q (q (w 0x23bc073853501c6 0xee400189950002 0x1d841ec403b80fe 0x141c27f8e6d1246) (w 0x4242af826b0df2 0x39240dd8750812b 0x127417c840f1a7e 0x325447b40a98212)) (q (w 0x241422b80950152 0xdbc47e80011182 0x1fc00188e30212 0x99a07bc8d5111a) (w 0x157c04a86f91246 0x325204ac109093a 0x13c376414b83f6 0x39243aa84770b52))) (q (q (w 0x30142078d3f0152 0x6c04a814b11ee 0x142401d81011e36 0xe4c1cb839501e2) (w 0xee448282f90066 0x14dc24e89950396 0x23bc46080e70a6a 0x4241b788fd0002)) (q (w 0x223403f800311c6 0x148a019c0e311aa 0xb342ec8e290b16 0x1b2425e81af08c2) (w 0x1a3c57a887f0d96 0xfac04a810d1872 0x1e844e78719096a 0x1c044da84ff1246))))))))) (q (q (q (q (q (q (q (q (w 0x9ac01e86f90dfe 0x406d8d990abe 0x4241b7849d05f2 0xc47180e3026e) (w 0x163201dc8c111fa 0x7ec07b84ab08a2 0x5640808f1b0036 0x189c239803b0a12)) (q (w 0xee44828c890a76 0x23bc07189950396 0x1fc46a80330002 0x562027c88d0006) (w 0x185c0b940e785d6 0x16fc2d2865d04de 0x2a40fd88f701ee 0xe4c07381011e36))) (q (q (w 0x36c07080e9022a 0xa3428886fd08ae 0xdbc019804f09f2 0x230446a89950212) (w 0x223417c88e311fa 0x72c001807f120a 0xce071800111de 0x165411b85cb0aa1)) (q (w 0x25540bb856903ea 0x17fc66982690366 0x23bc01980e30cda 0x8dc05c404f8002) (w 0x9a40278f1b0236 0x23bc071866d19a6 0x5da027c0330002 0x32244aa8533002e)))) (q (q (q (w 0x6cc0278627029e 0x23bc071866d19a6 0x3c7a00bc0330002 0x5c027cd110872) (w 0x447780e30cda 0x1a0c0df40178066 0x5c00088ef023a 0x15a41ad403381c6)) (q (w 0x55c6cc8225068a 0x38c00b80330366 0xce0718017023a 0x181c1a081db06b5) (w 0x6cc0b38d9901b2 0x189c08b830b00fa 0x5e07180170066 0x2f0a019c5cf0f21))) (q (q (w 0x4089407f851a 0x11dc61c8e6c8153 0x36c01d826b012a 0x12744df88fd1182) (w 0x223417c8001002e 0xee00188e30212 0x3b2a05cc3f90795 0xc6419d83930e3a)) (q (w 0x36616485730b7e 0xa0c24c84410a9d 0xa3403f853f0a12 0x151c4ca8d5d01b2) (w 0x1fa424280b911ee 0x72c01d815700be 0x2a445182c901c6 0x223400088ef0ae6))))) (q (q (q (q (w 0xc47188d50212 0x21206cc017120a 0x38ac17380a7103a 0x1f1c3a487550dfe) (w 0x115c2df833b0e3a 0x12744df86ef0ae6 0x4241b782c905f2 0x1240e880ac810b)) (q (w 0x3b2c19d871c8093 0x1240cf83930ca2 0x23dc2a380d9010a 0x23043f484850172) (w 0x17c47e82c90ae6 0x2a4451803b02ae 0x223400b81cb120a 0xc47188d50212))) (q (q (w 0x216071800111de 0x59c644845b0331 0xec0ab8085000e 0x23540e580a91146) (w 0x241400088ef01c6 0x1e9c3e5821e8077 0x97412d8ba10eb2 0x254070868f0c86)) (q (w 0x4244df836f0dde 0x228c16488d5093a 0x15cc01d81010152 0x238c47e88c1120a) (w 0xbe40018001002e 0x2c8c0e6403b911a 0x52401d40858752 0xc471888d05f2)))) (q (q (q (w 0x4040424095802e 0x23bc0e5803b012a 0x2e2042c0e30002 0xb1c47b80958ae2) (w 0x1fa466e847300e6 0x19b453181cf0a7e 0x5c4198230814f 0xc471888d05f2)) (q (w 0x25542f381768153 0x19b4027853319a6 0x228c0538f1f0b72 0x5c07181cb010a) (w 0x23bc00188e3111a 0x2a2027c03b0002 0x3c7c195804f0202 0x72c04288a3014e))) (q (q (w 0xc471888d0076 0x4477801701c6 0x335c18c8dd28077 0x28946cc404f876a) (w 0x2a243d54085823a 0x1cbc10383e70492 0x29e03985731a0e 0x1e7c1f38a0b0f55)) (q (w 0x169c3db8d33012e 0x14dc0538b391ce6 0x15cc3f4804f090a 0xed4058819f0592) (w 0x9fc05f404f8a8e 0x3c8c00381550452 0x2c422988a3009e 0xed40e5819b02ce)))))) (q (q (q (q (q (w 0xc62027c085023a 0x2414027828d0a6a 0x13e0e583b5055a 0xbdc2d387650635) (w 0x5641a1856b01b6 0x67c0248a2b1626 0xf4a024c11d076a 0x16fc27c86170676)) (q (w 0x12140248ce51ce6 0x13c11f87e900e6 0x67c2a381d1074e 0x15cc08e83b5055a) (w 0x228c1b782c90396 0xec00088ef08a6 0x2354084890501c6 0x5e00b800311c6))) (q (q (w 0xea024c92f0739 0x447780170826 0x275c5058b668003 0x2d4c59c40179246) (w 0x2ea41da811d0c0a 0x843ff403b8016 0x26a41d4824e8043 0x3404450404f8202)) (q (w 0x25e4e988e4810b 0x3b43478e6503c1 0x1d2c646806d0b56 0x83c0878095021a) (w 0x12041fc83d50592 0x4240b488d680db 0x29e0018001012e 0x24bc3d082950f69)))) (q (q (q (w 0xb3472f87190e3a 0x253c65540a98352 0x208c4ce40ad9cba 0x1c3c4978d6118aa) (w 0x1c9c67487330e56 0xfe428d85191b96 0x5c3e240b185f2 0x2c42c48eb70f7e)) (q (w 0x387a00bc48107aa 0xa7c1cd82c51a7a 0xf0c1e38be70342 0x1ca4390870313ae) (w 0xdbc1fc8ce90e66 0x1c9c37587110e6a 0x146465c8dcb0da2 0x2c6240836f0a36))) (q (q (w 0x248c51b808f0635 0xbe439987290e06 0x2e630a8000811f 0x1b617c806d1065) (w 0x1c6c6e58a0b1e6d 0x2fe2408a971972 0x366395822b0e51 0x1624745894f1d6d)) (q (w 0x2fc29280d919ee 0x2fe1b783f90902 0x1c943cd83030dd1 0xfe42408ce903d2) (w 0x8444ef80c281b3 0x275c10d87a502f6 0x1ca454387031246 0x80428280d90e66))))) (q (q (q (q (w 0xf541da80bf0c1a 0x1fd4164836f0902 0xc010880500da 0x29c000800b19f2) (w 0x4dc26f80b8817f 0x9e44ac40b98006 0x30e24e82f91872 0x6cc061876f10f5)) (q (w 0xfac6e580d31a02 0x1274743896907d2 0x2a0435484810a06 0xf5400880210cea) (w 0x400580030172 0xed415640e3814e 0x392428c820481cf 0x1da47618c6704c2))) (q (q (w 0x9ac34f80e10ea2 0xec44340ed86de 0x23345ba880301da 0x400588f3027a) (w 0xf5405380e30c56 0xc05c80210022 0x6ac29280168077 0x5e2b683d50162)) (q (w 0x79c18186f91c3d 0x1c9412c86e90d5a 0x33a415c82bf058a 0x1074282805f01b2) (w 0x5c04782010c1a 0xf541b786291102 0x5e24083f90ada 0x7b43e4858b0d8d)))) (q (q (q (w 0xdbc1c8831f139e 0x17cc2ab408f8a06 0x1b1c31a88230b16 0x1d443aa892f0f02) (w 0x3a1c1f4856d06de 0x12744b485190902 0x17cc75940b18a06 0x1ca449789d70c6a)) (q (w 0x34fc01f841d0e56 0x30c0478d4b0162 0x372c21086d10dae 0xfa41f585190a36) (w 0x12742818e8712d2 0xfe424080ad002e 0xf541b783b90ada 0x4405380e30002))) (q (q (w 0xec00180b90042 0x1dcc3f98428802f 0xfa46e584a70166 0xbe43778e490136) (w 0x3a4070848106de 0xec411a89d88077 0xef421584090c8a 0xec4438165023a)) (q (w 0x9ac4ea80db0fc6 0x4f44668b751006 0x841ea836f0c56 0x2c67c80ad0006) (w 0xee05383b90002 0x2b405f806d003d 0xee4000800b19f2 0xc010803b014e))))))) (q (q (q (q (q (q (w 0xfc02281c0803f 0x34fc07085190266 0x2c41358969121a 0x120400f849d0a06) (w 0x2b4001802107aa 0xee4000800b19f2 0x4400b803b014e 0x5e00180e30172)) (q (w 0x7e00b80850001 0x2bd403b847b0831 0x243433d85191b96 0x1cac3a887691216) (w 0xee34386a1093a 0x1e3c01d8d610b61 0xbe42078d4b1c92 0x3846fe836f093a))) (q (q (w 0x6cc0d8403b81d2 0x34fc33d81010fce 0xfe24e87510ed2 0x7ec0fa81210611) (w 0x1b1c1f385870aa2 0x222c01f892f1a9e 0x2ddc13580db0076 0x23ec45e800b11ea)) (q (w 0xc47088d30252 0x7c0c6800106de 0x5c053862b11da 0x1e2c17787068077) (w 0x1d3c0618da31432 0x127417c840f041e 0xfe13580e906de 0x71c01f80e71115)))) (q (q (q (w 0x2ddc67c81310fce 0x22f4000800b11ea 0x2384469812911f6 0x18ac476818d0006) (w 0x7c01d8017014e 0x464b80010e7e 0xe3388c0c8003 0xa1a00bc5050d45)) (q (w 0xd4c215401f8002 0x22ec0a989888077 0x11600082d4807f 0x5a036c3490a95) (w 0x161c31986310072 0x185c1fa82910bd6 0x115c2328c290466 0x39f402d88190b66))) (q (q (w 0xc440658f111cd6 0xb1c04a40178002 0x183a02dc48300e6 0x186454240779252) (w 0x78a047c90f0dda 0x11cc456409b97b2 0xbd417283e70be2 0x25c2053c0010b2a)) (q (w 0x24a46d940ad87f2 0x10ac04187768163 0x116022880a8167 0x1f412a82210745) (w 0x2fe00080b98166 0x1e5c00082df0745 0x11400f800103f2 0x19ea00fc80b0042))))) (q (q (q (q (w 0x11603982c7187a 0x55400385990c7d 0xb6408f8353087a 0x40c785e1038e) (w 0x80c2be803a8187 0x1fa40c780c3038e 0x446a8503008a 0x10447b820f0ae2)) (q (w 0xee444685210ace 0x15f201dc001003e 0x15c402287e9038e 0x13e452f88f7041e) (w 0x128c10181ef0856 0x63c23c82cf0482 0x223401d80010b22 0xee40588e3003e))) (q (q (w 0x357466a81ff0745 0x4471811f0366 0x202c1dc85210d02 0x355400380c68083) (w 0x24c30587e90c46 0xe4c1d781dd0316 0x10ac007868d0406 0xd4c0d9805d19da)) (q (w 0x47c0c782cf14a2 0xac202ec00111c6 0x1fa40c78353023e 0x282c51387a11386) (w 0x10402e871b0e3a 0x202c47189050ae6 0x7e000801f0076 0xee405817d1145)))) (q (q (q (w 0x57200fc001003e 0x1e8c059807d0236 0x14840fc80f309ba 0x400f84b91016) (w 0x139430483288083 0xebc775405d8002 0x5c40b38329073e 0x354c006842b1e36)) (q (w 0x6cc0c78387087a 0x24bc00b400d8002 0x16c33d88f70ed2 0x23f444681090a06) (w 0x1fa200bc4b911aa 0x10426e8017001a 0x7c25c880b0a42 0x9fc140806c801b))) (q (q (w 0x5e00081f904b2 0x7e40798797017d 0x10600084b9132a 0x1464032810d15e9) (w 0x2540568e870a36 0x424281849d12d2 0xdea02dc4810ae6 0xe7c1cc851701fe)) (q (w 0x1b6000843d0646 0x151c04887e901ea 0x63c0d9805b11ee 0x3448280410592) (w 0x202c4ca81090a06 0xee446a88fd111a 0x400f84b90a42 0x37aa006c0010076)))))) (q (q (q (q (q (w 0x10aa00fc1dd1a86 0x40e28427064a 0xba41288259009a 0x123201dc00103f2) (w 0x140c4848591059e 0x40fc88d509f2 0x24bc561812a8083 0x48a026c00112ee)) (q (w 0x9f2048c001036a 0x1fa404881b5002a 0x235458584730cf6 0x24e00089050082) (w 0xe7c1d785bb0cb9 0xd9402680230c2e 0x32ec590878f0b62 0x1da439086c5125e))) (q (q (w 0x7e40d480930ee6 0x446a89050082 0x1224304801e8047 0x24242c882cf1a12) (w 0x7e401d88a30046 0x242200fc001120a 0x2354281802386c6 0x148c15d403b8002)) (q (w 0x1844138beb1976 0x37c439086c5125e 0x1060d487730ed2 0x6d402581550175) (w 0x61c0c983ec809b 0x10ac0028c110716 0x6d400a804d0056 0x19ec3f483870122)))) (q (q (q (w 0x23540208b0b08e6 0x7c09b803b11fa 0x3444689050196 0x448280230002) (w 0x18c47478634800b 0x140b1401f925e 0x108c5144005920a 0x142c3e940238282)) (q (w 0x41a986090c0e 0xe7c57d800e8057 0x430f8a51075e 0xb3c0158a550ab6) (w 0x2354084890911c6 0x152a01dc00103f2 0x26a026c54d07ba 0x60c3d84061836e))) (q (q (w 0x142e4803a8123 0xee290800d026e 0x11340f380db1cad 0xb3c116860b02fe) (w 0x2424240852109c6 0x1d446a810911c6 0x4dc01d80050ae6 0x400688a30352)) (q (w 0xec5de89088077 0x228c00086548077 0x24e46a88fd07ca 0x18204dc02b0a99) (w 0x26c030c1ff0406 0x4dc290808d07ce 0x15cc03a84810b92 0x228c2818093038a))))) (q (q (q (q (w 0x446a88fd07ca 0x2aec026872a811b 0xac0ee8e1107e6 0x148409b84e30b92) (w 0x36c03080010a06 0x228c0e28093011a 0x446a88fd07ca 0x169460981888057)) (q (w 0x27f45a340618e46 0x80c215808902ce 0xadc11780610a9e 0x99416b80a30b82) (w 0xea41f3854700da 0x20ec47b80db0fd2 0x12745c38b050122 0x7140db802b11c6))) (q (q (w 0x12042e481370a42 0x23f41f288a30c56 0x140c049857300ea 0x1401d800111aa) (w 0x159a002c00d111a 0x2022006c0010892 0x842b38aeb18de 0x4002800d0212)) (q (w 0xc8c051829c801b 0x63c06e842702ce 0x325c002402b8002 0x7fc2ca8af08077) (w 0x18620f838706ea 0x1b60fc80f30171 0xec002800b1012 0x40401540898002)))) (q (q (q (w 0x15c402287e7015a 0xeac215402b841e 0x40c781c71906 0x8420284d9011b) (w 0x15c402287e70056 0x23d40948089041e 0xec04288091116 0x14005800d0c56)) (q (w 0x408888d6801b 0x415382128057 0x3f401785e48077 0x10dc07c82590856) (w 0x40fc83530076 0xee3f881f0805f 0xac084802f012d 0x280415c828e8057))) (q (q (w 0x180432c839306ea 0x165417a84e51e92 0x2a742b8841f03fe 0x2c56a836311f2) (w 0x2292015c0010056 0x40ea802b166a 0xac088888e8057 0xae0008005001a)) (q (w 0xbe30a802f09bd 0x393a022c1370a42 0xcc2f884d30012 0x280449582b90202) (w 0x180430386590726 0x107c0ff859509ca 0x1d410788c90cce 0x16140228b870ae2)))))))) (q (q (q (q (w 0xce00081a90016 0xe4c38c8bf303b9 0x22a432c819101b6 0x13941f386010c12) (w 0x199c20f81ff05ea 0xcc281804500ea 0xba019c0010352 0x1162908005026e)) (q (w 0x40d380610fb1 0x22a406d805c80c3 0x18420f82f507ce 0x20402280750cce) (w 0xac3158033112a 0x1484002800d03aa 0xbc00240338002 0x339c3eb402f8a42))) (q (q (w 0x107c17a80a707ce 0xbc03a85710cce 0x221c17e887b0352 0xac31581d50066) (w 0x3409b80050016 0xecc483402b8002 0x1dec35e402f8002 0x8f2019c14715fe)) (q (w 0x7c42968323054a 0x95402f803301b6 0x23ec103821704a2 0x41c01940458002) (w 0x33479540238046 0x36c0f883510bca 0xb4c1cf40338002 0x1f9c02f8259002e)))) (q (q (q (w 0x11401989530046 0x2c47a88fb03f2 0x6a446985030c56 0x34015888b005e) (w 0x122011c001000a 0x1af42da83970776 0x2cbc2db892b1612 0xce03a81a90a06)) (q (w 0xbec36f8789003d 0x147c27580330276 0x2c2c615875f08ea 0x2e1c0a8804101ca) (w 0x6a40118cf9041e 0x140c00588f511f6 0x14006888b005e 0x401588d30196))) (w 0x36002802b010a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,15973753025),(2,16644489313),(3,1116976830026489993),(5,2040039),(6,12214730849),(7,14631420108),(8,123159664394264),(9,619039843410776103183306506281),(10,87970796412980),(11,11610947624),(12,15101075496),(14,4103507276490550193378779082299520044358828076),(16,14362001432),(18,72543851184592903635910801),(19,34155991790795351010910216),(20,16979255381),(22,128460470731294322366685201),(24,68311872856083669240029236),(26,9298167925025503092800),(27,123709689569425),(28,15089999660526313381934),(29,12617809972),(31,17181941948),(33,1139547611030282393),(35,136904298954967),(38,15385602461157894619221),(39,9445813956108797616151),(42,96218006110353),(45,2292174759634386173811219428147241),(49,1032564399897826882286254080004),(52,10330559509787341668357),(53,16980582620),(54,1035927980121423912),(55,2398355975300804952081),(56,968379483135443008),(59,1022569908321378652671854321702),(60,950343643813781641),(61,1080944184649654312),(62,84121834545192),(63,614090803336688172158688690324),(64,1135030264285339712),(65,84121834528808),(67,648593671881523241),(69,614090803336742192257224286248),(70,118757524652177),(71,539070410068147316574697862115849522331694),(74,31133049948863736691630088),(76,46691283544885818518609094795350712340),(80,594279228977908992485100683399),(84,11419241678048401534725863094882526228499304488977),(85,1040455773099253903),(86,3837386685925653028886),(88,124825649627337668176429078),(89,69519949981358469149671464),(94,3791270980755833673169322900994067433796067348),(96,855778497939030148),(98,1153060609539112984),(100,89464680079549716725309476),(101,1491011),(102,12684992564),(103,262462935697606835859867607044),(104,13208724508332184625222),(105,136899398729752),(106,8855477605656192819332),(107,1062973770631782452),(117,31435465893739871569346565),(119,25389877416324768745963524),(121,90170222338100),(125,97866803617844),(126,10000310324),(130,31435871731111196889497625),(132,8322211925),(140,42540427594552916334427732519489503264),(146,6457081081462711713832),(153,153825244208524332968152919287792186572806),(170,87970997739661),(182,119860593467525),(186,94568738635908),(187,12483674284),(188,633893309866034219464864678024),(190,12953264180),(191,103366039732276),(192,103365704056884),(194,77380107928437772514492566),(195,11610923060),(199,10268876852),(203,7010614031154278482062),(214,7140121263267862005615655804665865),(226,12953559092),(233,31060210447868074948668515386345249033307017256978),(235,136905305628891),(238,846774597487591476),(239,9150553418602596343848),(242,279807093712908628154850344992),(248,103365100077108),(251,1013428673682931764),(252,11073388584),(254,12282388532),(255,11611185204),(257,11074052148),(273,932349588484128918),(284,1035911484763086872),(289,1080987620057137356),(291,732948758678933967724783665156),(298,91270472073256),(300,96768030212136),(317,767554863178799545422083964932),(322,1002834193910409026763430764550),(326,131956496638158),(332,138555176222816),(333,16778911919),(338,12819341489),(345,12101532533449325486085),(346,16779059393),(352,284383376888055926244030212271090913694069323976785964),(359,16980090932),(361,97318524297256),(367,1080990368835952793),(371,8032775075259019681438149892390972),(374,15385147560759206051860),(376,2097345),(381,14351864157159685283844),(382,1135007168165814326),(390,17614360242809067532637432951517421589),(391,864795043981426740),(393,32039670540121858879045636),(394,104465886789684),(401,12685000756),(404,97868145918004),(407,15200585517488947904520),(420,124807187562548),(421,4169401061503622676497),(422,69521499733009299931471897),(424,124805576818740),(425,14429610036),(426,139100905013300),(429,12819292332),(431,105015844151461),(442,140753663139892),(444,17181450385),(448,12282339380),(449,4612122917624860950560),(453,11946467380),(454,8523413684433733386406),(463,11678351412),(465,95668518723636),(471,1564844),(478,84122572824711),(495,131951395651636),(498,309519165886895821522853093401),(504,13691822212),(511,623994323392716784130130509957),(514,136903627317395),(527,17181843628),(528,15053020595190753755202),(530,14021056788619625930829),(533,9798992004),(534,34155954870277359087591444),(537,34155991763780351859884040),(541,113810460418100),(542,120406456541236),(543,15101288663),(550,103366039601204),(559,911223005000680860372758241305),(561,4169256927621164466193),(568,7674777877104563585159),(607,819690320177823768),(610,19647332212727234408218646),(621,20771337599839837449923792546117500932),(627,1008889889078911009),(632,1080967273655443508),(633,936832844864520327),(635,137454054760658),(647,20771479601469491091355116563639681056),(654,139102583783488),(657,14905446628856175190060),(662,137999716352052),(670,136354543108289),(672,1153045214162247887),(674,116009483796532),(691,138546787024920),(706,835668),(717,886458767811920793275585716262),(722,1135039063399170220),(727,2072801),(731,4611978784842451255318),(737,882795697186939013),(742,12987588770973440770080),(747,130307229155533),(753,123707810013326),(767,140753663434957),(777,15503720512),(797,279793189258058012312113192982),(806,14362132566),(826,16710795328),(836,7464206540633064714832879181865006),(837,1787965337157812228),(839,1823994134176776196),(841,1002834193910409017964586123268),(843,876646),(844,136904633532480),(851,3481873),(852,16710942784),(863,3449113),(865,3514649),(870,3350817),(877,99141067442040627991724057),(880,2892073),(881,3481897),(883,3547433),(888,1819512527466643500),(889,1842030525603495980),(900,14942245541958624911366),(903,3547447),(906,9482747909024709877845),(912,3547457),(923,127008023134343),(924,16711950489),(925,27381252195),(926,118207566995527),(927,2040033),(928,1896082519909613618),(929,10268893316),(930,10920940892388331929625),(931,279805581116707001826910928921),(937,124830814715678307857653801),(952,8855473101505131970710),(954,1945622115810689074),(971,1135039062995271720),(976,3481969),(980,1315111018065862660),(982,936843839980765224),(998,89464680084040121072164881),(1000,767539449005588005235791544324),(1002,517249969057423829932858075905109684240428),(1007,1130530514560278732),(1020,990887586540167220),(1021,58492684724692180905938662918130573337),(1027,118761685328007),(1031,1080970022434512948),(1032,841888691062047214720103292933),(1033,13577366650331360239657),(1035,1040455773099180166),(1042,8301732974134400450693),(1044,4612194975767178092576),(1051,1337599329254555670),(1072,7708226811039982178460666365280301),(1076,1072144329443128163047143702532),(1080,262463237633895815541051154436),(1110,31435650392705808942235656),(1123,14647012062339038109700),(1153,10920981424784978264089),(1162,2535563671855448907461402672087084),(1169,3383639),(1172,3383607),(1175,3416445),(1179,102762605791365006471888902),(1182,309519165997544756919495245870),(1187,118761685926041),(1194,12550668438),(1198,141303955292224),(1204,34155954870293305429254226),(1207,17247993920),(1211,3416405),(1213,29319919527919614859722784),(1214,3514721),(1225,855768051907453070),(1229,3023207),(1240,84122639433780),(1254,1261043631469543441),(1257,2072825),(1259,3383655),(1263,4169401036213244305413),(1268,123709487784083),(1282,2150098843603716459575852614696964),(1285,3449161),(1286,3910993502292410744876),(1291,8782540868951955669640180626825224),(1305,37783433305410893599178784),(1331,12101573072442370629649),(1340,1585329197751697440),(1344,16710983744),(1345,28412966863738020437475350),(1346,14020088513050473668653),(1347,3514697),(1350,34155733387751284634075144),(1355,11806425149670160670752),(1356,12987016787981905371153),(1360,136349105725449),(1372,12101573072442370629640),(1374,136901412257846),(1383,279807698175895011507852148768),(1384,279807093712985204193264795680),(1387,31435023104301719850500104),(1398,3481929),(1410,27808503967441504128147476),(1412,257506036793998641153001570312),(1413,106390084249001693230407705),(1416,26297162157928486757777430),(1429,1080990367291875392),(1430,124257968726189),(1433,19647258394216945212899336),(1438,104464343220247),(1446,16711868569),(1452,720660062951104521),(1455,972865490711134341),(1457,16711950529),(1466,126458199326803),(1475,463918594066292761),(1490,1008885487810977801),(1491,1396256630228049942),(1498,1396149973036507155),(1502,2072769),(1503,10805051408),(1504,108202698242201285109932073),(1516,136353871487108),(1518,1396161518378606630),(1519,140750441906352),(1525,1711436584052072507),(1537,1531292598890307652),(1538,136354877808745),(1541,31435023095294520595759112),(1564,14647106643980540108804),(1586,140754200223897),(1599,118757524643975),(1603,104466155307150),(1611,2040049),(1621,1657456611449176161),(1630,16711950551),(1658,1121514515453911188),(1660,131956831232041),(1662,16980582590),(1664,2040001),(1680,1013423728363749521),(1683,123709555318929),(1684,13577312605488242237457),(1695,1540287703248683030),(1713,131957436235919),(1719,15167946901),(1720,1648378493358686247),(1747,15237573608719084118071),(1754,115154243070420634778779670),(1756,7969961801733610045575),(1765,119687567288493311217205314),(1778,272378244514514778272236494870),(1788,127008761372879),(1793,3837386685925652897799),(1796,118761685827737),(1809,139102583701558),(1810,10330559500991047294984),(1813,11806425149670295044137),(1817,11806479219254303899693),(1825,215427258796966969311368495124),(1839,11806425149670160539665),(1846,119688268305299409180672066),(1859,34155954847771458531885124),(1869,15089819494548301324294),(1894,16779108527),(1911,279807698139001511263187812377),(1917,120409275236494),(1920,12618036865013211652115),(1921,6004316231099044674818780978003976),(1940,11474266673745844420628),(1943,1135039062526894289),(1966,9224453027221933916310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613087 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x143fe800b00d9 0x2d6404a401f8002 0x6cc67a8021015a 0x15b400f82c91362) (w 0x16143fe86750902 0x7e0008005001a 0xb3c011c0010075 0x42b3802b83f2)) (q (w 0x1ac27c8118805f 0xb2424080338cbe 0x2c2b3802f19f2 0x400685c9000a) (w 0xbb406d8350805f 0x12042988769009a 0x7e401183650077 0x1060008503001a))) (q (q (w 0x1284064873b0e81 0x74c06786f30602 0x20445f5862d072e 0x25dc4978a97078a) (w 0x1dac2bb87210dce 0x14c456887730ed2 0x140c41482c90902 0xbc0208cf90002)) (q (w 0x342e480050016 0x10c002402f803e 0x8a021c00d0b92 0x312011c00103f2) (w 0x42401080430cbe 0x400f80050ace 0x15c0cb81768087 0x95415282a300a6)))) (q (q (q (w 0x2cc03e8259002e 0x2c0fc802301e6 0x5e00080050346 0x2d7c03c8807010d) (w 0x101408f894702be 0x5b2022c1a309b2 0x10f410185c30876 0x264a024c001031e)) (q (w 0x28c024842b0e86 0x13c40668323075e 0x40c785c9077a 0x1f9402d87e28093) (w 0xb2402280210092 0x34002800b002e 0x11600f802f0356 0xb4c1a9807b04b1))) (q (q (w 0x8c30a832309be 0x1f42029c00103f2 0x25dc494893713be 0xfdc1fe86df0dba) (w 0xb242818a8d0492 0x1fe202ec001041e 0x2dc1db835f1e5e 0x25540aa819f016a)) (q (w 0x186000812f013e 0x10f4101843b07fd 0xd4c03083df0856 0x8402e805f0002) (w 0x139c02982c900b6 0x11440288030472 0xbc0d180430c56 0x1724002800b0a42))))) (q (q (q (q (w 0x342017c01f001a 0xa943b38a3313ae 0xfe404082590a62 0x14741b2807d0212) (w 0x8c07980b30042 0x2cac35481f9169a 0x120400f800b02fa 0xbc00285210b92)) (q (w 0x1f62021c001001a 0x3ec533842b18fe 0x251c704860b07e6 0x204298876b1416) (w 0x319426c84050cbe 0x4290848102fa 0x4cc4918f00808b 0x14c428d80650ece))) (q (q (w 0x2044bd83830866 0x1474084849d07f2 0x2a0402180450042 0x2c0be8b2b0d52) (w 0x14842e48481003e 0x4006802f000a 0x68c0c78cf48087 0x6b455c40458002)) (q (w 0x1d544918aed0ece 0x372c3668c391a7e 0x14641f583e90842 0x2044b48e870a36) (w 0x8428e849d07f2 0x12040218017008a 0x3429080cb02fa 0xbc3548a81003e)))) (q (q (q (w 0x22b200bc001000a 0x14c43b986e71e06 0x5c069401f8002 0x1200bc005005e) (w 0xbe00b87f5169a 0x24bc2d5858b0fa9 0xb243b48acf15a2 0x222406580410a62)) (q (w 0x25a428c851b0ada 0x3a1c1f484bf093a 0x2c4438e2305fa 0x1401780210212) (w 0x5c440800d0902 0x1243eb402f8002 0x12fc3fa802f0356 0x5e000800d002e))) (q (q (w 0xbe54c86e10f99 0x1061a585050151 0x1c7c020897d0b99 0x172402987dd1cbe) (w 0x12e401183650352 0x148409b861509be 0x15b44e988d7119e 0x1400b800d0196)) (q (w 0x161c1a8854a8083 0xb3423181e501b6 0x12042b680530fd6 0xb3c1b281a9026e) (w 0x7e429085c90046 0x3438a83e50002 0x1040028611002e 0x2c2408380ee8083)))))) (q (q (q (q (q (w 0x33e4216807513be 0x83c16485c90016 0x1fea021c0010352 0x1d450b87330ee6) (w 0x10c16481a90e8e 0x2c065804119f2 0x5c00685c9000a 0xf944e988f88083)) (q (w 0x10400588cd0d2e 0x1060068017000a 0x24bc1e28beb1419 0x1dcc3b485ab0e42) (w 0x15bc1648b0b159e 0x10e0d485031052 0xea015c0010055 0xd94015888f05fa))) (q (q (w 0x340d481f90046 0x402080171102 0x6a4019888e8057 0x2c443856d0902) (w 0xac1648017000a 0xac0218041001a 0x220444488870902 0x34002800b0082)) (q (w 0x71444d402b802e 0xee240850e8067 0xec0d380530fb1 0x14840e283230522) (w 0x8c1b281370b92 0x19d44b785030002 0x2c01180330c22 0x32c002800d0056)))) (q (q (q (w 0xd4a019c001002e 0x266c2ac403b8002 0xd2020c57b1956 0xfa01ac4f900d6) (w 0x44ae88a506aa 0x1d343678868807f 0x2640a180bd05f6 0x403a820f01d6)) (q (w 0xff403186d28087 0x29e4219801f0ed2 0xce200fc0750902 0x24a43d382e70d12) (w 0x4e436e86e71b6a 0x1b4c00f868b048e 0x10c38480e501be 0x83c77783f707fa))) (q (q (w 0x42408075004e 0xe2c03880c0804f 0x432e86050652 0xebc1878180808b) (w 0x10c06d8045076e 0x2efc01385a70b52 0x225c01a803f005e 0x148444e8481170e)) (q (w 0x17240058cf90cea 0xbc2017c001041e 0xfe281803592ba 0xbdc09c8837048d) (w 0x1c24226801f0da6 0x1d410780db01ca 0x16a4021401f8002 0x102013c481004e))))) (q (q (q (q (w 0xd400f80270af2 0x714407803d007e 0x2c67c8675005e 0x1a64000820f0b92) (w 0x1400580cb0066 0x7e0158017001a 0x91434986d30f51 0xfac2aa86e712ee)) (q (w 0x2b4456787730ed2 0xb2c54c8433115a 0xde401e87d7034e 0x221c2b780cb101e) (w 0xcc03a84810cd6 0x2c00b8bbd05fa 0x1724015887b000a 0x400f8881001a))) (q (q (w 0x3600080cc800b 0x61a00bc00102fd 0x40ee401f8002 0xae00081f0804f) (w 0x7fa017c00103f9 0x410140338002 0xf60008314806b 0xca201fc0010645)) (q (w 0x41a440418002 0x11600083508087 0x712024c00106e9 0x41c0405b8002) (w 0x186000838a80bb 0xe8a031c001073d 0x406b40658002 0x1b6000852c80d7)))) (q (q (q (w 0x63a038c0010a89 0x400a40798002 0x1f600083de802b 0x7e2040c00101f9) (w 0x40be40858002 0x22600081f6810f 0x3ea018c0010061 0x43cb40918002)) (q (w 0x6000843c8127 0x23ba03bc20f00ed 0x25e00288ed192e 0x7c1f880430a9d) (w 0x1242ff80330b2a 0x10e04b866d083e 0x238a024cb871191 0x184c44d4099970e))) (q (q (w 0x1f430587368137 0xa3203ec02b002e 0x27e33484d50a82 0x25c021873f1209) (w 0x25e59e80b08087 0x2182051c30d126d 0x2422053c915127a 0x40c71240a98532)) (q (w 0x39b42c586308167 0x2d6347868b0de2 0x12dc6018477014d 0x29e1f580e50566) (w 0x29c50288130169 0x29e104820d0ae6 0x39420d873d0969 0x3ca45da40b987d6))))))) (q (q (q (q (q (q (w 0x4fa05dc10b01be 0x1bc4186868f00ce 0xcd45da85f7150a 0x85c494892f0d7e) (w 0x1c5c38c871b042a 0x16dc16683c5098a 0x77c0ad4067834a 0x135c03c81cb0112)) (q (w 0x238c00288ef1016 0x1eb409280628113 0x6e403d803702aa 0xa84352809c817b) (w 0x2bc69488c707ee 0x1a9c3d080b90db6 0x1c6c38e89771416 0x69424283c50e32))) (q (q (w 0x41c05e8aa10fd2 0xec21f808b0202 0x209402a409d8b92 0x2f43d68bd900c6) (w 0x6e401d807b006e 0x2740334055887e 0x301447b80550fd2 0xa12033c5c911fa)) (q (w 0x1e84291801d0626 0xfa41fb83fd12ee 0x6c35e86c106e2 0x5145998c0b15ae) (w 0xe543b8810117b2 0x69424280670726 0x22c02a8aa10fd2 0x23dc01d81b9087e)))) (q (q (q (w 0xee47e85c9180a 0x15346fc844b0485 0x32c01d85470a96 0x235404280430b92) (w 0x16bc054808911c6 0x228a01dc00511de 0x14477803b0032 0xfbc04180308033)) (q (w 0x13dc7ae800f0e86 0x1c403683b70536 0x1e40e58065008a 0x17240148093010a) (w 0x235400c88ef0086 0x24540514031800a 0x38cc19a85a905fe 0x85470181091bca))) (q (q (w 0x1c3c39083f9020a 0x34fc3a889770eb2 0x18a01dc10b093a 0x28400787ad08e2) (w 0x4d40288efb006e 0x349c01d8393004a 0x2bb436d801500f6 0xfe469f87550372)) (q (w 0x17240658c0511ee 0x42c47e849d0972 0x136c026400f9016 0x1c1c794845d07f6) (w 0x81c19b8a831622 0x6c020881705ee 0x112c1f885a50012 0x151c2a58d6f0a9a))))) (q (q (q (q (w 0x10c2e480cb001e 0xa4084849d010a 0x12e427088fd11de 0x2354018880b0216) (w 0x228a007c019000a 0xc4270800f0a7a 0x1400c84b911de 0x32f45a68800801f)) (q (w 0x6439f80108033 0x1142a54019800a 0x118c0f280db0b0e 0x139c3f082cd090a) (w 0x14c00281370086 0x1724011856d06ca 0x239c09b80850086 0x6468088990016))) (q (q (w 0x3c39f8005001e 0x182c01f8026801f 0x10ac01a894705be 0x27a403c81cb1b72) (w 0x23bc2e484d70aa6 0x126200cc043000a 0x4c146853b011a 0x35400489e90fbe)) (q (w 0x1aa009c1cb09ae 0x3542a380130bae 0x172400c88f709ae 0x3c00288ef0086) (w 0x252009c80b11c6 0x170a00cc073090a 0x10ac052803502da 0x55400384f3016e)))) (q (q (q (w 0x1fa40008015006e 0xb2405681010032 0x1e42b980871146 0x18b416040018396) (w 0x1dd44bb892f0f42 0x1cec383870b0e1e 0xda401c827b10e2 0x82416483c11c66)) (q (w 0x1b8c576802c800f 0xd40ba401b8ae6 0x88c03f40238066 0x2ac031803f0082) (w 0x192013c547033e 0x1d0c01a806d1d9a 0xcc032402980f2 0xa401383af076e))) (q (q (w 0x1e40e5800111ee 0x12e402185c9001e 0x4c00288ef1016 0xda400e84b28003) (w 0x38ac19c8e330272 0x24a436f89770e8e 0x1e9c371871d0dba 0x15cc16487450dce)) (q (w 0xbdc0304013841e 0x1dc40808bd9066e 0x275c2cd80130726 0xb243a286dd1252) (w 0x446a80cb1146 0x6e42d780a90ae6 0x1402185c911de 0x7600788f7041e)))))) (q (q (q (q (q (w 0x2f6403180810081 0x6145ef82a90c0a 0x19c400182b500b6 0x172447781b9003a) (w 0x182001c0050086 0xedc76680c10c0a 0x1f200ec03f001a 0x18a00ec01d0046)) (q (w 0x18400f86051d9a 0x6e4001801d17b2 0x1402185c911de 0x3c04c88f68007) (w 0x1b0200ec0030002 0xe3200dc9cd0036 0x321c1f880a1165a 0x16402b804b1df6))) (q (q (w 0x9409a80510012 0x542a380430b92 0x390a004cd270372 0x5c01582f701b6) (w 0xe4c1d78033001a 0x138400d87e90012 0x42c00781371146 0x7446a800111c6)) (q (w 0x1402188ef0006 0x24270853c8013 0x409b88ef0006 0x31fc5d24001800a) (w 0x24436e842b0492 0x180c30582c90ea6 0x38244a3889907e6 0x83c043840509b2)))) (q (q (q (w 0x400588e70ade 0xe002800f0086 0x1a2c1cb8395011d 0x109405c845f0026) (w 0x40408389d311e2 0x24bc4bb88e90196 0x1b9c3d38a870dbe 0x1b744eb89290b36)) (q (w 0x1d1437286c30166 0x2c473820f0ade 0x10c44c82c90002 0xc40088cb00ea) (w 0x2d2004c00f000a 0x33f45e088f107fa 0xe542d485f70bf6 0xcdc0348393072e))) (q (q (w 0x2cc004863b0162 0x24bc49489d70d86 0x1d1436f86dd0dca 0x23a446580cb00ea) (w 0x2c473856f041e 0xb2400188010002 0x3c02180051132 0x27a001c0011a02)) (q (w 0xc02180470b92 0x1dc19740038002 0x348405b839300be 0x83c1468155014a) (w 0x70c01b853f0386 0x1fdc16480190f9e 0xfe40568101009e 0x75c39c88030472))))) (q (q (q (q (w 0x1400880210cd2 0x2c00780430b92 0xd32004c0030002 0xc000800b000a) (w 0x4a006c00f0012 0x240c36e892917ba 0x25a008c2c9041e 0xe4c32d85a71ac6)) (q (w 0x240c36e81b90022 0x33e4065820f0092 0x16bc14c82c90b92 0x2c00180090cd2) (w 0x140068043001e 0x2e9c05340118002 0x25dc4978a0b0f42 0x1c746b88da71252))) (q (q (w 0x1cec38b87190e36 0x39474d80070f32 0x13e41468b0508ae 0x1bc3f180370a7e) (w 0x42c47985c90176 0x285c3d34007841a 0x1d416481a51a52 0x1f8c01b81788027)) (q (w 0x67c09a804b0026 0x169c6b185e3033a 0x4dc2e483930cb6 0x1c31d40138372) (w 0x2dd408581b90026 0xa64008864d119a 0x1406582c90b5e 0x33e40eb80090006)))) (q (q (w 0x2c007800d0cd2 0x1e02185c90002 0x2d8c44b8b870135 0xc004800d000e) (w 0x2232000c00f0002 0x60008005157a 0xf4000805d06b5 0x18421540038002)) (w 0xbc001812d024e 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h106 h111 h114 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u114 Z928 114),Z1785,(R u121 Z2939 121)⟩,⟨⟨Z179,(R Z4054 u106 106),Z179,Z179⟩,(R u85 Z1106 85),(R u36 Z2028 36),Z3316⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u57 Z1251 57),Z2340,Z3569⟩,⟨(R u78 Z719 78),(R u78 Z1538 78),(R u101 (R u85 Z2742 85) 101),Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨⟨Z333,Z4075,Z333,Z333⟩,(R u21 Z1145 21),(R u57 Z2074 57),Z3352⟩,⟨Z546,(R (R Z1314 u28 28) u58 58),Z2435,Z3619⟩,⟨(R (R u79 Z776 79) u111 111),Z1584,(R u114 Z2798 114),Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),(R u101 Z1932 101),Z3199⟩,⟨⟨Z406,(R Z4097 u60 60),Z406,Z406⟩,Z1193,(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1390 u92 92) u123 123),(R Z2486 u111 111),Z3683⟩,⟨(R u79 Z811 79),(R (R Z1628 u28 28) u64 64),(R u127 Z2850 127),Z3874⟩⟩,⟨⟨⟨Z149,Z4034,Z149,Z149⟩,(R u21 Z1052 21),(R u37 Z1972 37),(R u127 Z3292 127)⟩,⟨⟨Z469,Z4129,Z469,Z469⟩,Z1222,(R (R Z2273 u100 100) u106 106),Z3510⟩,⟨(R Z617 u92 92),(R u85 Z1493 85),Z2636,Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2889,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R Z1813 u100 100),(R u121 Z2943 121)⟩,⟨⟨(R Z191 u100 100),Z4059,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1110 85),Z2045,Z3321⟩,⟨⟨Z521,(R Z4165 u60 60),Z521,Z521⟩,(R u121 Z1274 121),(R Z2351 u14 14),Z3575⟩,⟨(R u78 Z723 78),(R u78 Z1543 78),Z2767,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,(R u101 Z1892 101),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z344 79),(R Z4082 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z3397⟩,⟨(R u79 Z551 79),(R Z1339 u122 122),Z2450,Z3652⟩,⟨Z796,(R u127 (R u79 Z1589 79) 127),Z2812,Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1014 u28 28),(R u101 Z1936 101),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z434 65),(R Z4114 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,Z2205,Z3470⟩,⟨Z593,Z1447,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3712⟩,⟨(R u78 Z815 78),(R Z1653 u92 92),Z2859,Z3878⟩⟩,⟨⟨⟨Z155,(R Z4039 u106 106),Z155,Z155⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R u127 Z3296 127)⟩,⟨⟨Z479,Z4135,Z479,Z479⟩,Z1226,(R u37 Z2287 37),Z3517⟩,⟨(R u79 (R u78 Z647 78) 79),Z1504,(R (R Z2644 u116 116) u123 123),Z3759⟩,⟨Z894,(R u36 Z1723 36),(R Z2907 u116 116),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u36 Z1825 36),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u78 Z288 78),Z4065,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1129,Z2052,Z3327⟩,⟨(R Z533 u15 15),Z1288,(R u78 Z2370 78),Z3608⟩,⟨(R u79 Z762 79),Z1548,(R u114 Z2790 114),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R u101 Z1898 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z380,Z4086,Z380,Z380⟩,(R u85 Z1169 85),(R Z2139 u44 44),Z3412⟩,⟨(R u79 Z557 79),Z1358,(R (R Z2461 u44 44) u64 64),Z3658⟩,⟨(R (R Z801 u14 14) u15 15),(R u79 Z1596 79),(R Z2832 u63 63),Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4023 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1940 101),(R u127 Z3246 127)⟩,⟨⟨(R u65 Z443 65),(R Z4119 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z604,(R u21 Z1462 21),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3718⟩,⟨(R u78 Z819 78),(R Z1657 u92 92),Z2875,Z3898⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4044,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1077 21),(R Z2009 u111 111),(R u127 Z3300 127)⟩,⟨⟨(R u78 Z486 78),Z4139,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1232,(R u101 Z2310 101),Z3524⟩,⟨(R u78 Z702 78),Z1515,(R u36 Z2657 36),Z3763⟩,⟨Z920,(R (R Z1760 u100 100) u106 106),(R Z2911 u116 116),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z957,(R (R u36 Z1840 36) u44 44),(R u57 Z3111 57)⟩,⟨⟨(R Z296 u69 69),Z4070,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1141 21),(R Z2060 u100 100),Z3335⟩,⟨Z542,(R (R Z1310 u28 28) u58 58),Z2383,Z3615⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z1577 u15 15) u63 63),Z2794,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u37 Z1907 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,Z1182,Z2170,Z3427⟩,⟨Z566,(R (R Z1366 u28 28) u59 59),(R Z2482 u111 111),Z3665⟩,⟨(R u79 (R u78 Z807 78) 79),Z1606,(R u127 Z2840 127),Z3867⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1960 37),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,Z1218,Z2259,Z3505⟩,⟨Z613,(R u85 Z1484 85),(R Z2616 u59 59),Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2883 u64 64),Z3903⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,(R u21 Z1083 21),Z2019,Z3307⟩,⟨⟨(R u78 Z497 78),Z4152,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u57 Z1239 57),Z2329,Z3563⟩,⟨(R u78 Z706 78),(R u78 Z1532 78),(R u37 (R u21 Z2716 21) 37),Z3773⟩,⟨(R u114 Z924 114),(R u36 Z1773 36),(R u57 Z2926 57),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3933,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u114 Z929 114),Z1808,(R u121 Z2940 121)⟩,⟨⟨Z181,Z4055,Z181,Z181⟩,(R u85 Z1107 85),(R u36 Z2029 36),Z3317⟩,⟨⟨Z515,Z4159,Z515,Z515⟩,(R u121 Z1265 121),Z2341,Z3570⟩,⟨(R u78 Z720 78),(R u78 Z1540 78),(R u101 (R u85 Z2745 85) 101),Z3791⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z334 79),(R Z4076 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z3353⟩,⟨Z547,(R (R Z1336 u92 92) u122 122),Z2437,Z3620⟩,⟨Z777,(R u79 Z1585 79),Z2799,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4013,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1011 u28 28),(R u101 Z1933 101),(R Z3205 u122 122)⟩,⟨⟨(R u1 Z408 1),(R Z4098 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1195,(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1391 u92 92) u123 123),Z2488,Z3707⟩,⟨(R u79 Z812 79),(R (R Z1629 u28 28) u64 64),Z2851,Z3875⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4035,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 (R Z1059 u5 5) 21),Z1983,(R u127 Z3293 127)⟩,⟨⟨Z473,(R Z4130 u60 60),Z473,Z473⟩,Z1223,(R (R Z2275 u100 100) u106 106),Z3512⟩,⟨Z618,Z1496,Z2639,Z3753⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),Z2893,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3937 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R Z1814 u100 100),(R u121 Z2944 121)⟩,⟨⟨(R u78 Z284 78),Z4061,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1111 85),Z2046,Z3322⟩,⟨Z522,(R u121 Z1277 121),(R Z2353 u14 14),Z3577⟩,⟨(R u79 Z751 79),Z1544,Z2768,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,(R u101 Z1894 101),Z3158⟩,⟨⟨(R u79 Z346 79),Z4083,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1166 85),(R Z2112 u106 106),Z3399⟩,⟨Z554,(R (R Z1340 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨Z797,(R u79 Z1591 79),Z2813,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4019,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),(R u101 Z1937 101),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z437 65),(R Z4115 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,(R (R Z2217 u111 111) u123 123),Z3471⟩,⟨Z595,(R u21 Z1449 21),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3713⟩,⟨(R u78 Z816 78),(R Z1654 u92 92),Z2862,Z3879⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4040,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1066 85),(R u101 Z1996 101),(R u127 Z3297 127)⟩,⟨⟨(R Z480 u14 14),Z4136,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1227,(R u37 Z2290 37),Z3519⟩,⟨(R u79 (R u78 Z648 78) 79),Z1507,(R Z2646 u123 123),Z3760⟩,⟨Z897,(R u36 Z1727 36),(R Z2908 u116 116),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,Z953,(R u36 Z1831 36),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u78 Z290 78),Z4066,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1130 21),Z2053,Z3328⟩,⟨(R Z534 u15 15),Z1293,(R u78 Z2371 78),Z3610⟩,⟨(R u79 Z764 79),Z1553,(R u114 Z2791 114),Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,Z983,(R u101 (R Z1904 u69 69) 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z382,Z4089,Z382,Z382⟩,(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),Z3415⟩,⟨Z558,(R (R Z1363 u28 28) u59 59),Z2472,Z3660⟩,⟨(R u79 (R u78 Z804 78) 79),(R u127 Z1597 127),(R u127 Z2837 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1038 u116 116),(R u101 Z1941 101),(R u127 Z3252 127)⟩,⟨⟨(R u65 Z447 65),(R Z4120 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨Z606,(R u85 Z1475 85),Z2594,Z3719⟩,⟨Z822,(R Z1658 u92 92),(R Z2880 u64 64),Z3900⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4045,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1078 21),Z2011,Z3301⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,Z1233,(R u101 Z2311 101),Z3525⟩,⟨(R u78 Z703 78),Z1518,(R u36 Z2666 36),Z3764⟩,⟨Z921,Z1765,(R u57 Z2923 57),Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,Z3987,Z35,Z35⟩,Z959,(R (R u36 Z1842 36) u44 44),(R u57 Z3112 57)⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,(R u21 Z1142 21),Z2064,Z3337⟩,⟨(R u79 Z543 79),(R (R Z1311 u28 28) u58 58),Z2387,Z3616⟩,⟨(R (R u79 Z773 79) u111 111),(R (R Z1579 u15 15) u63 63),Z2795,Z3826⟩⟩,⟨⟨⟨Z87,Z4009,Z87,Z87⟩,Z990,(R u37 Z1908 37),Z3186⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,Z1187,Z2188,Z3432⟩,⟨Z567,(R Z1367 u59 59),(R Z2483 u111 111),Z3666⟩,⟨(R u79 Z808 79),Z1608,(R u127 Z2841 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,Z1219,Z2268,Z3506⟩,⟨(R Z614 u92 92),(R u85 Z1487 85),(R Z2618 u59 59),Z3742⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),(R Z2884 u64 64),Z3904⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,(R u21 Z1085 21),(R u36 Z2022 36),Z3308⟩,⟨⟨Z499,Z4154,Z499,Z499⟩,(R u57 Z1242 57),Z2330,Z3564⟩,⟨(R u78 Z707 78),Z1533,(R u37 (R u21 Z2719 21) 37),Z3774⟩,⟨(R u114 Z925 114),(R u36 Z1774 36),(R u57 Z2927 57),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3934,(R u1 Z15 1),(R u1 Z15 1)⟩,Z930,Z1809,(R u121 Z2941 121)⟩,⟨⟨Z184,Z4056,Z184,Z184⟩,(R u85 Z1108 85),(R u36 Z2030 36),Z3318⟩,⟨⟨Z516,(R Z4162 u60 60),Z516,Z516⟩,(R u121 Z1268 121),Z2343,Z3572⟩,⟨(R u78 Z721 78),Z1541,(R u101 (R u85 Z2746 85) 101),Z3792⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3995 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R u101 Z1890 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u79 Z335 79),Z4077,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3385⟩,⟨Z548,(R (R Z1337 u92 92) u122 122),Z2439,Z3632⟩,⟨Z794,(R u127 Z1586 127),Z2803,Z3831⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1012,(R u101 Z1934 101),(R Z3206 u122 122)⟩,⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1197,Z2198,Z3439⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1392 u92 92) u123 123),(R Z2511 u50 50),Z3708⟩,⟨(R u79 Z813 79),(R (R Z1631 u28 28) u64 64),(R u127 Z2852 127),Z3876⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4036,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u127 Z3294 127)⟩,⟨⟨Z474,Z4131,Z474,Z474⟩,Z1224,Z2276,Z3514⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1500,(R (R Z2641 u116 116) u123 123),Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),Z2900,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u36 Z1819 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z285,(R Z4062 u60 60),Z285,Z285⟩,(R u85 Z1112 85),Z2047,Z3323⟩,⟨Z528,(R u121 Z1280 121),(R u78 Z2359 78),Z3578⟩,⟨(R u79 Z755 79),(R u78 Z1545 78),(R Z2776 u50 50),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u101 Z1895 101),Z3167⟩,⟨⟨(R Z349 u69 69),Z4084,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),Z2135,Z3401⟩,⟨(R u79 Z555 79),Z1341,(R (R Z2458 u44 44) u64 64),Z3654⟩,⟨(R (R Z798 u14 14) u15 15),(R u127 Z1592 127),Z2816,Z3837⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,(R u101 Z1938 101),(R u127 Z3239 127)⟩,⟨⟨(R u65 Z440 65),(R Z4117 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,(R (R Z2219 u111 111) u123 123),Z3475⟩,⟨Z598,(R u21 Z1452 21),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3715⟩,⟨(R u78 Z817 78),(R Z1655 u92 92),Z2871,Z3881⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4041,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R u127 Z3298 127)⟩,⟨⟨(R Z481 u14 14),Z4137,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1230,(R u37 Z2291 37),Z3521⟩,⟨(R u78 Z650 78),Z1511,(R u36 Z2653 36),Z3761⟩,⟨(R Z906 u50 50),(R Z1737 u50 50),Z2909,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R u36 Z1834 36),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u78 Z291 78),(R Z4068 u106 106),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1131 21),Z2057,Z3331⟩,⟨(R u79 Z539 79),Z1296,(R u78 Z2375 78),Z3613⟩,⟨(R u79 Z767 79),Z1554,(R u114 Z2792 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4005,(R u65 Z69 65),(R u65 Z69 65)⟩,Z985,Z1905,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),Z3417⟩,⟨Z562,(R (R Z1364 u28 28) u59 59),Z2473,Z3661⟩,⟨(R u79 (R u78 Z805 78) 79),(R u127 (R u79 Z1598 79) 127),Z2838,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1039 u92 92) u116 116),Z1957,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4121 u60 60) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,Z2255,Z3500⟩,⟨Z609,(R u85 Z1481 85),Z2613,Z3721⟩,⟨Z830,Z1659,(R Z2881 u64 64),Z3901⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4046,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1080 21),(R u36 Z2016 36),Z3302⟩,⟨⟨(R u78 Z491 78),Z4150,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1234,(R u101 Z2320 101),Z3545⟩,⟨(R u78 Z704 78),Z1527,(R (R Z2669 u50 50) u60 60),Z3767⟩,⟨(R u114 Z922 114),(R u36 Z1770 36),(R u57 Z2924 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,(R (R u36 Z1843 36) u44 44),(R Z3129 u63 63)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4073,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1143 21),(R u57 Z2067 57),Z3339⟩,⟨(R u79 Z544 79),(R (R Z1312 u28 28) u58 58),(R (R Z2406 u15 15) u63 63),Z3617⟩,⟨(R (R u79 Z774 79) u111 111),Z1580,(R u114 Z2796 114),Z3827⟩⟩,⟨⟨⟨Z88,Z4010,Z88,Z88⟩,Z992,(R u37 Z1910 37),Z3193⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,Z1189,(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨Z570,Z1381,(R Z2484 u111 111),Z3668⟩,⟨(R u79 Z809 79),Z1609,Z2842,Z3871⟩⟩,⟨⟨⟨Z139,(R Z4031 u60 60),Z139,Z139⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,Z1220,(R (R Z2270 u100 100) u106 106),Z3508⟩,⟨(R Z615 u92 92),(R u85 Z1488 85),(R Z2619 u59 59),Z3745⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),(R Z2885 u64 64),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,(R u85 Z1103 85),(R u36 Z2023 36),Z3309⟩,⟨⟨(R u78 Z502 78),(R Z4156 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u57 Z1245 57),Z2332,Z3566⟩,⟨(R u78 Z716 78),(R u78 Z1536 78),(R u37 (R u21 Z2720 21) 37),Z3784⟩,⟨Z926,(R u36 Z1775 36),(R u57 Z2928 57),(R Z3929 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,Z1811,(R u121 Z2942 121)⟩,⟨⟨(R Z190 u100 100),Z4058,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1109 85),Z2031,Z3319⟩,⟨⟨Z520,Z4163,Z520,Z520⟩,(R u121 Z1271 121),Z2346,Z3574⟩,⟨(R u78 Z722 78),(R u78 Z1542 78),Z2753,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z971,(R u101 Z1891 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u79 Z343 79),(R Z4081 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1158 85),(R u121 Z2102 121),Z3395⟩,⟨(R u79 Z550 79),(R (R Z1338 u92 92) u122 122),Z2444,Z3635⟩,⟨Z795,(R u127 Z1588 127),Z2806,Z3832⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),(R u101 Z1935 101),(R Z3207 u122 122)⟩,⟨⟨Z429,Z4100,Z429,Z429⟩,Z1199,Z2200,Z3447⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1393 u123 123),(R u121 (R u114 Z2516 114) 121),Z3710⟩,⟨(R u78 Z814 78),(R (R Z1632 u28 28) u64 64),Z2855,Z3877⟩⟩,⟨⟨⟨Z152,Z4037,Z152,Z152⟩,(R u85 Z1062 85),(R u101 Z1987 101),(R u127 Z3295 127)⟩,⟨⟨Z475,Z4134,Z475,Z475⟩,Z1225,(R u37 Z2278 37),Z3515⟩,⟨(R u79 (R u78 Z645 78) 79),Z1501,(R (R Z2642 u116 116) u123 123),Z3758⟩,⟨Z883,Z1712,(R Z2906 u116 116),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u36 Z1822 36),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u78 Z287 78),Z4063,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1128,Z2051,Z3325⟩,⟨Z532,Z1282,(R u78 Z2365 78),Z3579⟩,⟨(R u79 Z761 79),(R u78 Z1546 78),(R Z2778 u50 50),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R u101 Z1896 101),Z3178⟩,⟨⟨Z378,Z4085,Z378,Z378⟩,(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),Z3410⟩,⟨(R u79 Z556 79),Z1352,(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨(R (R Z799 u14 14) u15 15),(R u127 (R u79 Z1595 79) 127),(R Z2830 u63 63),Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R u101 Z1939 101),(R u127 Z3241 127)⟩,⟨⟨(R u65 Z441 65),(R Z4118 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1205,(R Z2220 u123 123),Z3488⟩,⟨Z600,(R u21 Z1456 21),(R (R u114 Z2592 114) u122 122),Z3716⟩,⟨(R u78 Z818 78),Z1656,Z2872,Z3895⟩⟩,⟨⟨⟨Z158,Z4043,Z158,Z158⟩,Z1076,(R u101 Z2000 101),(R u127 Z3299 127)⟩,⟨⟨(R Z484 u14 14),(R Z4138 u60 60),(R Z484 u14 14),(R Z484 u14 14)⟩,Z1231,(R u101 Z2307 101),Z3522⟩,⟨(R u78 Z698 78),Z1513,Z2654,Z3762⟩,⟨(R Z908 u50 50),(R u114 Z1757 114),(R Z2910 u116 116),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,(R (R u36 Z1839 36) u44 44),Z3105⟩,⟨⟨(R u78 Z293 78),Z4069,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1140 21),(R Z2058 u100 100),Z3333⟩,⟨Z541,Z1305,(R Z2376 u106 106),Z3614⟩,⟨(R u79 Z771 79),Z1558,Z2793,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,Z988,(R u37 Z1906 37),(R Z3183 u58 58)⟩,⟨⟨Z401,Z4091,Z401,Z401⟩,Z1180,(R (R Z2143 u44 44) u58 58),Z3424⟩,⟨Z565,(R (R Z1365 u28 28) u59 59),Z2478,Z3663⟩,⟨(R u79 (R u78 Z806 78) 79),(R u127 (R u79 Z1599 79) 127),Z2839,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1040 u92 92) u116 116),Z1958,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u65 Z450 65),(R Z4122 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2256,Z3501⟩,⟨(R Z612 u92 92),(R u85 Z1482 85),(R Z2615 u59 59),Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2882,Z3902⟩⟩,⟨⟨⟨Z162,(R Z4047 u60 60),Z162,Z162⟩,(R u21 Z1081 21),(R u36 Z2017 36),Z3304⟩,⟨⟨(R u78 Z496 78),(R Z4151 u60 60),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1235,(R Z2325 u111 111),Z3547⟩,⟨(R u78 Z705 78),(R u78 Z1529 78),(R u37 (R u21 Z2710 21) 37),Z3769⟩,⟨Z923,(R u36 Z1771 36),(R u57 Z2925 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,(R (R u36 Z1844 36) u44 44),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u79 Z331 79),Z4074,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1144 21),(R u57 Z2070 57),Z3341⟩,⟨(R u79 Z545 79),(R Z1313 u58 58),(R (R Z2408 u15 15) u63 63),Z3618⟩,⟨(R (R u79 Z775 79) u111 111),(R u127 Z1583 127),(R u114 Z2797 114),Z3828⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4011 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,(R u37 Z1911 37),Z3198⟩,⟨⟨Z405,Z4096,Z405,Z405⟩,Z1191,(R (R Z2193 u44 44) u59 59),Z3434⟩,⟨(R Z586 u28 28),(R (R Z1389 u92 92) u123 123),(R Z2485 u111 111),Z3670⟩,⟨(R u79 Z810 79),Z1614,(R u127 Z2849 127),Z3873⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R u127 Z3291 127)⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,Z1221,(R (R Z2271 u100 100) u106 106),Z3509⟩,⟨(R Z616 u92 92),(R u85 Z1490 85),(R Z2620 u59 59),Z3746⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2887,Z3908⟩⟩,⟨⟨⟨Z178,Z4052,Z178,Z178⟩,(R u85 Z1104 85),Z2025,Z3310⟩,⟨⟨(R Z509 u106 106),(R Z4157 u60 60),(R Z509 u106 106),(R Z509 u106 106)⟩,(R u57 Z1248 57),Z2335,Z3568⟩,⟨(R u78 Z718 78),Z1537,(R u101 (R u85 Z2736 85) 101),Z3786⟩,⟨(R u114 Z927 114),Z1782,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
