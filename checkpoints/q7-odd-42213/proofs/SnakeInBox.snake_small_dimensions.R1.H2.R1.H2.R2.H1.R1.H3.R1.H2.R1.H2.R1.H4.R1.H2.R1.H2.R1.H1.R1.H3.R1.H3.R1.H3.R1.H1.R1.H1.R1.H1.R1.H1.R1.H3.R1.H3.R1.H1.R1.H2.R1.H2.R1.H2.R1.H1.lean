import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2652809 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 99517749035156) (lf 2023639) (lf 141838207991812)) (node (lf 46732801122323) (lf 12819292335) (lf 3195179) (lf 46732801122323)) (node (lf 972865490711134344) (lf 12322848423588720590862) (lf 3359079) (lf 972865490711134344)) (node (lf 385069) (lf 12839492372788570325020) (lf 385069) (lf 385069))) (node (node (lf 13221798021) (lf 12819341499) (lf 68727732019293) (lf 13221798021)) (node (lf 117110136283283) (lf 1153027620096835744) (lf 3473719) (lf 117110136283283)) (node (lf 999887088542466190) (lf 14295916691) (lf 3252619) (lf 999887088542466190)) (node (lf 1433647) (lf 1876069) (lf 1433647) (lf 1433647))) (node (node (lf 1677795333) (lf 68723570810909) (lf 210014908956734) (lf 1677795333)) (node (lf 47830433718291) (lf 712775) (lf 3195211) (lf 47830433718291)) (node (lf 1351717) (lf 1761367) (lf 83572547584016) (lf 1351717)) (node (lf 4362477585) (lf 1908965) (lf 4362477585) (lf 4362477585))) (node (node (lf 26939175854089) (lf 139100905906333) (lf 3178761) (lf 26939175854089)) (node (lf 12282159251) (lf 1695949) (lf 3473751) (lf 12282159251)) (node (lf 1324087980348203014) (lf 14564368537) (lf 1277980) (lf 1324087980348203014)) (node (lf 12148170899) (lf 1007699) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 9798992004) (lf 30239992635415) (lf 17181884648) (lf 9798992004)) (node (lf 46730922074117) (lf 1441187619047702576) (lf 3457327) (lf 46730922074117)) (node (lf 14698127515) (lf 13893165199) (lf 3506535) (lf 14698127515)) (node (lf 12483674284) (lf 139103053717661) (lf 12483674284) (lf 12483674284))) (node (node (lf 2617434119) (lf 1548349) (lf 1711436586065690684) (lf 2617434119)) (node (lf 99516071190661) (lf 5704818693) (lf 3408193) (lf 99516071190661)) (node (lf 18143888220177) (lf 51132995624981) (lf 3375485) (lf 18143888220177)) (node (lf 3154436111) (lf 1603336999258325028) (lf 3154436111) (lf 3154436111))) (node (node (lf 9731907719) (lf 103916399665309) (lf 3162371) (lf 9731907719)) (node (lf 47832446984211) (lf 5839052807) (lf 3342667) (lf 47832446984211)) (node (lf 12148121765) (lf 1540282755446358038) (lf 98966247473176) (lf 12148121765)) (node (lf 106114751783057) (lf 7315693613) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7674638256168252833928) (lf 4362592315) (lf 3408153) (lf 7674638256168252833928)) (node (lf 14429642887) (lf 6241755205) (lf 3277149) (lf 14429642887)) (node (lf 100067236438150) (lf 9224371956933029675162) (lf 125356540198966) (lf 100067236438150)) (node (lf 1482805) (lf 679987) (lf 1482805) (lf 1482805)))) (node (node (node (lf 2483101701) (lf 1396146124410372118) (lf 2056315) (lf 2483101701)) (node (lf 46732801122309) (lf 1441187618913386528) (lf 3391797) (lf 46732801122309)) (node (lf 8117288054694580748428) (lf 663569) (lf 3408241) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 6376087639) (lf 7315267629) (lf 7315267629))) (node (node (lf 11208302727) (lf 68723570860061) (lf 141304224653501) (lf 11208302727)) (node (lf 117108525670533) (lf 11953940565911115702276) (lf 3547567) (lf 117108525670533)) (node (lf 10805813401) (lf 12544200348022960848916) (lf 3539325) (lf 10805813401)) (node (lf 12819243183) (lf 1062977070778040484) (lf 12819243183) (lf 12819243183))) (node (node (lf 10268844169) (lf 106115557138589) (lf 3252619) (lf 10268844169)) (node (lf 100615582834835) (lf 180325276237892) (lf 3391829) (lf 100615582834835)) (node (lf 15369281669) (lf 8191327264458147414166) (lf 1245208) (lf 15369281669)) (node (lf 12953460881) (lf 139104127590605) (lf 12953460881) (lf 12953460881))) (node (node (lf 10403094675) (lf 4228341815) (lf 3522841) (lf 10403094675)) (node (lf 10330320810210796666888) (lf 14027432077) (lf 3318163) (lf 10330320810210796666888)) (node (lf 11879620745) (lf 68725718605853) (lf 125357211287616) (lf 11879620745)) (node (lf 11363464594523139899412) (lf 2023635) (lf 11363464594523139899412) (lf 11363464594523139899412)))) (node (node (node (lf 10000343173) (lf 1107989974220161190) (lf 1007675) (lf 10000343173)) (node (lf 99516071190675) (lf 869299194305052832) (lf 3522869) (lf 99516071190675)) (node (lf 12819112087) (lf 6107603027) (lf 3506545) (lf 12819112087)) (node (lf 12684992677) (lf 14967038159) (lf 12684992677) (lf 12684992677))) (node (node (lf 13356032135) (lf 35738221912093) (lf 1139548160517701820) (lf 13356032135)) (node (lf 7822122132367603810436) (lf 125358017388676) (lf 3424585) (lf 7822122132367603810436)) (node (lf 12953329817) (lf 990910679573217428) (lf 3441023) (lf 12953329817)) (node (lf 1450033) (lf 24025776166) (lf 1450033) (lf 1450033))) (node (node (lf 9731956871) (lf 139101174472861) (lf 3449251) (lf 9731956871)) (node (lf 14429659287) (lf 180325276221448) (lf 3539285) (lf 14429659287)) (node (lf 125906229436549) (lf 9076798001593970114710) (lf 100066027552796) (lf 125906229436549)) (node (lf 3557187603) (lf 24696946736) (lf 3557187603) (lf 3557187603))) (node (node (lf 1220629) (lf 106115691372719) (lf 3227941) (lf 1220629)) (node (lf 119307280507017) (lf 5436465223) (lf 3424613) (lf 119307280507017)) (node (lf 1044931881714614408) (lf 68725718491165) (lf 1753174) (lf 1044931881714614408)) (node (lf 11363464594523139899412) (lf 1859795) (lf 11363464594523139899412) (lf 11363464594523139899412))))) (node (node (node (node (lf 1106053) (lf 103366241058964) (lf 2023607) (lf 1106053)) (node (lf 15944596496389) (lf 1581121) (lf 3244331) (lf 15944596496389)) (node (lf 972865490711117960) (lf 14027448519) (lf 3408231) (lf 972865490711117960)) (node (lf 163831125229612) (lf 121510733455517) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 1105927) (lf 16845873339) (lf 68727732019261) (lf 1105927)) (node (lf 86321931657349) (lf 1613893) (lf 3506487) (lf 86321931657349)) (node (lf 999903581619568790) (lf 14698602707) (lf 3449251) (lf 999903581619568790)) (node (lf 3288719399) (lf 59930162520101) (lf 3288719399) (lf 3288719399))) (node (node (lf 1677860873) (lf 106115557187765) (lf 25636356158) (lf 1677860873)) (node (lf 30238247673863) (lf 5839052807) (lf 3244363) (lf 30238247673863)) (node (lf 55528894341157) (lf 52232641470535) (lf 100065222246416) (lf 55528894341157)) (node (lf 11215908654132681342992) (lf 1941613) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 26940249612297) (lf 9298023808194401632412) (lf 3178773) (lf 26940249612297)) (node (lf 14429642899) (lf 1794255) (lf 3490135) (lf 14429642899)) (node (lf 12282355879) (lf 119311374647448) (lf 100067638165556) (lf 12282355879)) (node (lf 12550856883) (lf 1007667) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 1089541) (lf 34638307581975) (lf 17181884632) (lf 1089541)) (node (lf 46732801155093) (lf 1441187619047702560) (lf 3178801) (lf 46732801155093)) (node (lf 12550627475) (lf 663631) (lf 3539303) (lf 12550627475)) (node (lf 1417261) (lf 139103053652125) (lf 1417261) (lf 1417261))) (node (node (lf 4764917767) (lf 35738222026805) (lf 1711436586065559612) (lf 4764917767)) (node (lf 117108257235077) (lf 6778560517) (lf 3440961) (lf 117108257235077)) (node (lf 35736342732825) (lf 1531274456545771588) (lf 3391869) (lf 35736342732825)) (node (lf 4228243471) (lf 1603340847750348836) (lf 4228243471) (lf 4228243471))) (node (node (lf 10268778631) (lf 139100906021045) (lf 3187075) (lf 10268778631)) (node (lf 47832446984199) (lf 13826056326) (lf 3359055) (lf 47832446984199)) (node (lf 15369347237) (lf 1540278906820018198) (lf 100065759117336) (lf 15369347237)) (node (lf 12953460909) (lf 8389501005) (lf 12953460909) (lf 12953460909))) (node (node (lf 1204243) (lf 35738356211759) (lf 3424537) (lf 1204243)) (node (lf 14429905047) (lf 7315497029) (lf 3293533) (lf 14429905047)) (node (lf 11208532105) (lf 1810525) (lf 116561118134336) (lf 11208532105)) (node (lf 33538661834789) (lf 1666398938913718322) (lf 33538661834789) (lf 33538661834789)))) (node (node (node (lf 4630585349) (lf 100617327796375) (lf 1024123) (lf 4630585349)) (node (lf 83417800140907063963435012) (lf 106115557105825) (lf 3424565) (lf 83417800140907063963435012)) (node (lf 8117414157133615939732) (lf 14027440332) (lf 3441009) (lf 8117414157133615939732)) (node (lf 4094009381) (lf 6376054863) (lf 4094009381) (lf 4094009381))) (node (node (lf 13355835527) (lf 35738221977645) (lf 141304224522429) (lf 13355835527)) (node (lf 117110136348821) (lf 125908377247941) (lf 3227973) (lf 117110136348821)) (node (lf 10805813393) (lf 1531274456545656852) (lf 3359103) (lf 10805813393)) (node (lf 12819226791) (lf 1044961022799544484) (lf 12819226791) (lf 12819226791))) (node (node (lf 86321394720901) (lf 139101174472885) (lf 3293443) (lf 86321394720901)) (node (lf 118207768879251) (lf 1477224662940811272) (lf 3424597) (lf 118207768879251)) (node (lf 99517413499013) (lf 9076798002144061571222) (lf 125354526933016) (lf 99517413499013)) (node (lf 1466419) (lf 139104127590573) (lf 1466419) (lf 1466419))) (node (node (lf 14161191059) (lf 4228309039) (lf 3440925) (lf 14161191059)) (node (lf 1261025489527685140) (lf 14832738501) (lf 3514795) (lf 1261025489527685140)) (node (lf 15637717129) (lf 68725718556749) (lf 117661971955796) (lf 15637717129)) (node (lf 1387141674136125476) (lf 2023603) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 13221568645) (lf 1107989974220161174) (lf 16980599003) (lf 13221568645)) (node (lf 117108257235091) (lf 1153027620231151792) (lf 3359031) (lf 117108257235091)) (node (lf 14966841505) (lf 5704933395) (lf 3539313) (lf 14966841505)) (node (lf 12684992653) (lf 1859683) (lf 12684992653) (lf 12684992653))) (node (node (lf 7305658333200028598407) (lf 68723839311917) (lf 1153060608667254972) (lf 7305658333200028598407)) (node (lf 7822230218758660702340) (lf 1630279) (lf 3457353) (lf 7822230218758660702340)) (node (lf 12953329809) (lf 972894631594852500) (lf 3473791) (lf 12953329809)) (node (lf 4362477615) (lf 196819158614054) (lf 4362477615) (lf 4362477615))) (node (node (lf 11745239183) (lf 103915996946589) (lf 3514795) (lf 11745239183)) (node (lf 100615582834823) (lf 647245) (lf 3359063) (lf 100615582834823)) (node (lf 1368103) (lf 14564384981) (lf 105563585773596) (lf 1368103)) (node (lf 3691405331) (lf 24696717360) (lf 3691405331) (lf 3691405331))) (node (node (lf 15944596496403) (lf 12953575607) (lf 3309861) (lf 15944596496403)) (node (lf 720660063086346376) (lf 6376005711) (lf 3457381) (lf 720660063086346376)) (node (lf 127554490237064) (lf 12839352759550854397980) (lf 1867876) (lf 127554490237064)) (node (lf 1387141674136010772) (lf 1859763) (lf 1387141674136010772) (lf 1387141674136010772))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 16577650871) (lf 1204357)) (node (lf 29139004497941) (lf 35738356260913) (lf 3309867) (lf 29139004497941)) (node (lf 10537361555) (lf 14027448463) (lf 3424615) (lf 10537361555)) (node (lf 1433773) (lf 139103053766813) (lf 1433773) (lf 1433773))) (node (node (lf 1543577607) (lf 12819325083) (lf 68726792364093) (lf 1543577607)) (node (lf 99516339658901) (lf 5704884293) (lf 3522871) (lf 99516339658901)) (node (lf 999903581619536014) (lf 14430134419) (lf 3187075) (lf 999903581619536014)) (node (lf 4228259887) (lf 1603340847750594628) (lf 4228259887) (lf 4228259887))) (node (node (lf 9739988966106397196292) (lf 106115557187741) (lf 17249050817) (lf 9739988966106397196292)) (node (lf 47830433718279) (lf 581639) (lf 3260747) (lf 47830433718279)) (node (lf 55528894275589) (lf 52232641372183) (lf 1179664) (lf 55528894275589)) (node (lf 12953460911) (lf 8389501029) (lf 12953460911) (lf 12953460911))) (node (node (lf 6493974569610265067656) (lf 1564735) (lf 3211543) (lf 6493974569610265067656)) (node (lf 118209782145171) (lf 14631420108) (lf 3539287) (lf 118209782145171)) (node (lf 11745419399) (lf 6376104027) (lf 1474612) (lf 11745419399)) (node (lf 12282388627) (lf 811091) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 872488965) (lf 1396149973036711974) (lf 16510681304) (lf 872488965)) (node (lf 46731190509573) (lf 11806208975238779502624) (lf 3211569) (lf 46731190509573)) (node (lf 1286173) (lf 663629) (lf 3285391) (lf 1286173)) (node (lf 3288703013) (lf 995415378645057692) (lf 3288703013) (lf 3288703013))) (node (node (lf 4765048839) (lf 35738222026781) (lf 1711436585126035516) (lf 4765048839)) (node (lf 117110136316053) (lf 55531042086981) (lf 3506497) (lf 117110136316053)) (node (lf 35736342700049) (lf 1531274456545771540) (lf 3416479) (lf 35736342700049)) (node (lf 11142112670088899641358) (lf 130307497435301) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 9731907717) (lf 139100906021021) (lf 3195139) (lf 9731907717)) (node (lf 10256632912558071889926) (lf 5436399685) (lf 3457359) (lf 10256632912558071889926)) (node (lf 12148056197) (lf 122610110881943) (lf 105563317338136) (lf 12148056197)) (node (lf 11879686289) (lf 8389500973) (lf 11879686289) (lf 11879686289))) (node (node (lf 1543675923) (lf 4362592311) (lf 3473689) (lf 1543675923)) (node (lf 118209782145159) (lf 7315628109) (lf 3342685) (lf 118209782145159)) (node (lf 15637815463) (lf 68725718605909) (lf 117660629778496) (lf 15637815463)) (node (lf 29140480991253) (lf 2056439) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 2483200005) (lf 105015642742935) (lf 8389615675) (lf 2483200005)) (node (lf 83418980732527781374738436) (lf 141300197728433) (lf 3473717) (lf 83418980732527781374738436)) (node (lf 8117414157133615939724) (lf 1728595) (lf 3457393) (lf 8117414157133615939724)) (node (lf 12685025453) (lf 1576312102422495310) (lf 12685025453) (lf 12685025453))) (node (node (lf 11208417415) (lf 35738221977629) (lf 1153060609606910140) (lf 11208417415)) (node (lf 117110136283269) (lf 125908377182341) (lf 3375433) (lf 117110136283269)) (node (lf 12953329821) (lf 119311307415701) (lf 3383707) (lf 12953329821)) (node (lf 11745419407) (lf 1062977070777794724) (lf 11745419407) (lf 11745419407))) (node (node (lf 95118293082253) (lf 106115557073053) (lf 3326211) (lf 95118293082253)) (node (lf 10268893319) (lf 180324605132808) (lf 3473749) (lf 10268893319)) (node (lf 125906229502117) (lf 9076770979996205891734) (lf 138548666662936) (lf 125906229502117)) (node (lf 3691421747) (lf 138554371571884) (lf 3691421747) (lf 3691421747))) (node (node (lf 14161207443) (lf 106115691405495) (lf 3244321) (lf 14161207443)) (node (lf 1261021641035644936) (lf 15906480325) (lf 3375461) (lf 1261021641035644936)) (node (lf 96768164659336) (lf 51132995575837) (lf 1736788) (lf 96768164659336)) (node (lf 1387141674136125460) (lf 2056419) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 11074183301) (lf 1107986125593821334) (lf 16980598971) (lf 11074183301)) (node (lf 99516339626131) (lf 1153027620231151776) (lf 3408183) (lf 99516339626131)) (node (lf 14966841499) (lf 5839151123) (lf 3359091) (lf 14966841499)) (node (lf 15906349229) (lf 827491) (lf 15906349229) (lf 15906349229))) (node (node (lf 1122313) (lf 68723839311901) (lf 25636585566) (lf 1122313)) (node (lf 1237015) (lf 5839118407) (lf 3490121) (lf 1237015)) (node (lf 106113677893777) (lf 990909030104334484) (lf 3506559) (lf 106113677893777)) (node (lf 3288719377) (lf 24025546790) (lf 3288719377) (lf 3288719377))) (node (node (lf 13892722831) (lf 139100905971885) (lf 3547567) (lf 13892722831)) (node (lf 118207768879239) (lf 745549) (lf 3408215) (lf 118207768879239)) (node (lf 3691372583) (lf 119311441764505) (lf 116558702215196) (lf 3691372583)) (node (lf 12282405043) (lf 202317387923504) (lf 12282405043) (lf 12282405043))) (node (node (lf 46730922074131) (lf 12953575599) (lf 3227943) (lf 46730922074131)) (node (lf 972865490711134356) (lf 6375989319) (lf 3506533) (lf 972865490711134356)) (node (lf 127555161342088) (lf 12839492372788973043740) (lf 2064508) (lf 127555161342088)) (node (lf 103366241173668) (lf 1728691) (lf 103366241173668) (lf 103366241173668))))) (node (node (node (node (lf 1204359) (lf 34638307680295) (lf 17248887001) (lf 1204359)) (node (lf 46731190542357) (lf 35738356260897) (lf 3326251) (lf 46731190542357)) (node (lf 12550643867) (lf 14966972615) (lf 3457383) (lf 12550643867)) (node (lf 1532079) (lf 121510330736797) (lf 1532079) (lf 1532079))) (node (node (lf 2617319431) (lf 9224227824150620029082) (lf 1711436586065690716) (lf 2617319431)) (node (lf 117108525703317) (lf 6778691653) (lf 3375425) (lf 117108525703317)) (node (lf 1318945) (lf 1744981) (lf 3219847) (lf 1318945)) (node (lf 4228243495) (lf 1603340847750594596) (lf 4228243495) (lf 4228243495))) (node (node (lf 84122371432583) (lf 139101174472891) (lf 17249042624) (lf 84122371432583)) (node (lf 47832447000599) (lf 5839118407) (lf 3293515) (lf 47832447000599)) (node (lf 1315106069726666756) (lf 1540282755446358086) (lf 85772107743256) (lf 1315106069726666756)) (node (lf 11879702673) (lf 7315693645) (lf 11879702673) (lf 11879702673))) (node (node (lf 7674638256168252850312) (lf 35738356244535) (lf 3375385) (lf 7674638256168252850312)) (node (lf 12282159239) (lf 6241787981) (lf 3178845) (lf 12282159239)) (node (lf 12282290311) (lf 6376087635) (lf 1490998) (lf 12282290311)) (node (lf 12550824083) (lf 811059) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 1409359877) (lf 1396149973036711958) (lf 17181769944) (lf 1409359877)) (node (lf 46732801187861) (lf 1441187619047604256) (lf 3375413) (lf 46732801187861)) (node (lf 85837127663781805736230924) (lf 5436448785) (lf 3375473) (lf 85837127663781805736230924)) (node (lf 4094042157) (lf 1826911) (lf 4094042157) (lf 4094042157))) (node (node (lf 10134560903) (lf 68723570860085) (lf 141304224653533) (lf 10134560903)) (node (lf 99516339626117) (lf 55531042021381) (lf 3522881) (lf 99516339626117)) (node (lf 1297054836503805968) (lf 1531270608053633044) (lf 3441021) (lf 1297054836503805968)) (node (lf 11879702695) (lf 1062977070778040516) (lf 11879702695) (lf 11879702695))) (node (node (lf 10268778629) (lf 106115557138605) (lf 3227907) (lf 10268778629)) (node (lf 10268893331) (lf 4765294601) (lf 3375445) (lf 10268893331)) (node (lf 15369412773) (lf 9076798002144061571270) (lf 116558433779736) (lf 15369412773)) (node (lf 106114751766673) (lf 68726792429613) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10134659219) (lf 4362592303) (lf 3490073) (lf 10134659219)) (node (lf 1253401) (lf 15906513101) (lf 3211615) (lf 1253401)) (node (lf 15637733513) (lf 51133398294557) (lf 1572928) (lf 15637733513)) (node (lf 33538661720085) (lf 2023651) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 4630814725) (lf 855784546461073558) (lf 1007707) (lf 4630814725)) (node (lf 86321931657363) (lf 141300197728417) (lf 3506485) (lf 86321931657363)) (node (lf 8117414157133615890572) (lf 5839167571) (lf 3482023) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 14967070935) (lf 15906250925) (lf 15906250925))) (node (node (lf 13355901063) (lf 68723839311925) (lf 1153060609606779068) (lf 13355901063)) (node (lf 6641530511650192507012) (lf 116561924366468) (lf 3408201) (lf 6641530511650192507012)) (node (lf 10805780625) (lf 990910679573217476) (lf 3408255) (lf 10805780625)) (node (lf 12819226767) (lf 24025776198) (lf 12819226767) (lf 12819226767))) (node (node (lf 112710479126669) (lf 139101174472877) (lf 3350935) (lf 112710479126669)) (node (lf 12282175639) (lf 180325276237832) (lf 3490133) (lf 12282175639)) (node (lf 125905692565637) (lf 9076798002144061472918) (lf 98966515908636) (lf 125905692565637)) (node (lf 3959857203) (lf 24696946768) (lf 3959857203) (lf 3959857203))) (node (node (lf 7748434236364146507923) (lf 12953575611) (lf 3178789) (lf 7748434236364146507923)) (node (lf 1261025489527668744) (lf 1695823) (lf 3391845) (lf 1261025489527668744)) (node (lf 127555161342116) (lf 68725718556701) (lf 138552693194836) (lf 127555161342116)) (node (lf 1387137825643986964) (lf 2056371) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 13221666949) (lf 1107989974220062870) (lf 2072701) (lf 13221666949)) (node (lf 117108525670547) (lf 1153027620231053472) (lf 3424567) (lf 117108525670547)) (node (lf 855771900466610318) (lf 14430150867) (lf 3391859) (lf 855771900466610318)) (node (lf 8707709976289488437388) (lf 1868003) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 1677795335) (lf 68723570810925) (lf 25636585534) (lf 1677795335)) (node (lf 30238247673875) (lf 647239) (lf 3162443) (lf 30238247673875)) (node (lf 864779649611399312) (lf 990910679573102740) (lf 3539327) (lf 864779649611399312)) (node (lf 4362477613) (lf 196819158614054) (lf 4362477613) (lf 4362477613))) (node (node (lf 11745222791) (lf 139100905971869) (lf 3383707) (lf 11745222791)) (node (lf 118209782161559) (lf 181425459019852) (lf 3424599) (lf 118209782161559)) (node (lf 3691307015) (lf 14564384921) (lf 117658213859356) (lf 3691307015)) (node (lf 12550840499) (lf 1007715) (lf 12550840499) (lf 12550840499))) (node (node (lf 46731190509587) (lf 12819325111) (lf 3162411) (lf 46731190509587)) (node (lf 972861642219094152) (lf 5302181903) (lf 3539301) (lf 972861642219094152)) (node (lf 127555161325704) (lf 12839492372788972978204) (lf 127555161325704) (lf 127555161325704)) (node (lf 103366241173652) (lf 1126035161941164210) (lf 103366241173652) (lf 103366241173652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a2bfc2c1068d 0x80a10bc21707e6 0x54e057815304b6 0xd2210fc1dd0435) (w 0x14b427b4581862e 0x7d22c1c51109ef 0x161e0ea85858116 0x12d42c4c53509b5)) (q (w 0x126e29a849a8b17 0x754079820f08ce 0x14b4295458d8116 0x112c23b81468b1f) (w 0x3ca23bc0010892 0x16242334591818e 0x16561f1820e8b27 0x116c29c84a30882))) (q (q (w 0x165e26f84e308b2 0xcb22ccc3e90691 0x14d4299459b862e 0x222cfc5290b3b) (w 0xd5a2d0c0cf01aa 0x14421a8c35107e2 0xd5e1eb84270b1e 0x8d42d1c08503e9)) (q (w 0x11142b745a587d2 0x6222d4c57d0b4f 0x40213ec27704fa 0xe741db45ab8272) (w 0x136c29a84ce8b5b 0x124c29184728b5f 0xfaa0f8c1f1021e 0x12a228ec45f0a3a)))) (q (q (q (w 0x149c26045b18a5a 0x16ce29184928983 0x13822dac5ab0add 0x123a2dbc5070a2e) (w 0xf941d445b98936 0x16f629684d08b77 0x10f22d8c5b10921 0x148c26945bf8826)) (q (w 0x43c19884730b83 0x116c24b81f6821f 0xf8421e433189ae 0x10fa2e1c34708e7) (w 0x9b422045c58826 0x129a2e4c4130b8f 0x119406645cb8a6a 0x83424d84a6819b))) (q (q (w 0x5240c44465851e 0x173e0e581888b9b 0x6a60d581a90419 0x7da0d5c1310241) (w 0x14d428745d183aa 0x14422eac5010ba7 0x13c426345d78a5a 0x17660c182df090a)) (q (w 0x102a2edc1670439 0x7840ff45dd8806 0x170a2f0c0a10bbf 0x94c21b42ff85fe) (w 0x60c22b84868bc7 0x179620e8188890f 0x12422f3c3890671 0x13cc24b44918a5a))))) (q (q (q (q (w 0xcc419745e989ae 0x13522f5c1d50663 0xcbc2f6c4fb0a2e 0x41403b45ef8752) (w 0x17ce0b182168be3 0x135a2e5c5cb0a65 0x9ec10d45f589e6 0x17e629a85008bef)) (q (w 0xff410e45fb89ea 0xfa419745fd87e2 0x121624281828bff 0x10da299c5d30a65) (w 0x16cc29745d387da 0x1806291852e8b67 0x192301c5b30855 0x129c145460580a6))) (q (q (w 0x182617a83d48c0f 0x137a305c3e903e9 0x183e29c860d8a46 0x148c25c4611868e) (w 0x14e4291849e8c27 0x1856290844e893f 0x62230bc0010906 0x130a125c24b04ba)) (q (w 0x97616f80010c2a 0x130a2e6c5cd0401 0x77410046158a42 0x134429684b68c33) (w 0x4241c283688c37 0xda61f3820c8213 0x62230ec1d50419 0x1152126c24d04c2)))) (q (q (q (w 0x65c304445588ae 0x53c1d8817f0766 0x187e1f283a488af 0x7fc13f81990311) (w 0x18860ee821f0402 0x137c22c85390879 0x138e27984e289bf 0x2742ef46238946)) (q (w 0x18960f181888bbf 0x10aa313c26d0c39 0xa9c2b846298826 0x15a61e285688c57) (w 0xa2a316c317068d 0x842317c1f50b62 0xf3421446238c46 0x18ce0dc82908c63))) (q (q (w 0x11c231ac4f30979 0x95413e447188ba 0x18de09a82a1053e 0xcaa31cc2a70665) (w 0x21c2ab463b854e 0x18f62e0852e8aaf 0xf0c15184270666 0xcb231fc3b10766)) (q (w 0x135c320c42b07c2 0x125c22c845b0a5e 0x113c000445b8926 0x134c196444f88a2) (w 0x7d429783e908b2 0x48a228c45b0856 0x8dc2284459820e 0xbac21344518116)))))) (q (q (q (q (q (w 0x134e03c83328927 0x129226bc1dd03f9 0xa0c22344a588ba 0x191608381148c87) (w 0x12622e8c08b0ba1 0x185c0c1445d88ba 0x5560aa84d68933 0x22c1f1845b03e9)) (q (w 0x60a228c451046e 0x18f4196445b8906 0xe9230bc4270907 0x130c16f464787be) (w 0x192612181888987 0x92612d82490311 0x88e1fb82230b99 0xb4212dc5170a29))) (q (q (w 0x13dc25b4515854e 0x192e00e81fe8b9b 0x7da0ccc19903fd 0x9b4232464d8116) (w 0x12ee28b84ba88cb 0x171a2abc08b0aad 0xf4c1d8464f87c6 0x194e1f184408ca3)) (q (w 0x232ac5bd08d1 0x123a224c44b0892 0x164c1a5444b8b12 0x164618b80c70b22) (w 0x3ca2c9c6230695 0xd2a311c32d0caa 0xcb4267845f09b6 0x11ae291846a88bf)))) (q (q (q (w 0x195e07986558956 0x3da32cc3e30879 0xad41d9465b8082 0x197e1f4834a8cbb) (w 0x17c2330c35b0819 0xf8c0fa45f1813e 0x19961b0840c8cc7 0x1032333c5350969)) (q (w 0xbc4189466986be 0x402178c06700ca 0x1c4090466b826e 0x19b61e2842680e3) (w 0x10a2337c31f06a5 0x13ba338c3cd047e 0xa32260c2df0982 0x93c324428d8382))) (q (q (w 0x10f429983d889df 0x16e62dc81f48c93 0xa9c216863d0655 0x195e32b8290885b) (w 0x86a339c53509e9 0x18f4215467581ae 0x90404783770b36 0x19de1f283b68b37)) (q (w 0xddc19646798696 0x10f429983da8cf7 0x19fe29185388cfb 0x13e2340c61b05b1) (w 0xeac300c4290c02 0x77432584d68d07 0xa9c2dd832e8c97 0x16042d7832c8b77))))) (q (q (q (q (w 0x1a1e27985088d0b 0x1a2612282550311 0x120e1bb84830855 0x16dc1a5468b8826) (w 0x1a1c25e468d877a 0x21c34544bd8776 0x1a2e29685028d0f 0xb52347c1410405)) (q (w 0x162c16a45cd8b9a 0x144e29185128b17 0xc5c22fc2c108bd 0x1a4e2c183d88d23) (w 0x13e234ac3df076d 0x17b41d244f98a46 0x19fe33f85048bdb 0x141a33ec4130cf9))) (q (q (w 0x1a2c26845078a2e 0x10a2345c3bb09a3 0xf143414697878a 0x145c27d4683854e) (w 0x40400c80fc89f7 0x1a6e05282028d33 0x9f225cc5130971 0x144e14e82a1039e)) (q (w 0x44a347c0790d1d 0x19cc26d469d820e 0xb04153834b0752 0xfec0fe44db873a) (w 0x1a7e1fd82008ce7 0xee222ac4550001 0x16c09246a18a06 0x1a961bb842a8d47)))) (q (q (q (w 0x8020c3c18704c5 0x6cc10e426382b2 0x624353c1dd043e 0xb5a1f6c3ed083a) (w 0xc441ed86a98972 0x1ab61ce83b88d57 0x85a0ccc1990401 0xf62357c15b04ca)) (q (w 0x12ba295c52b0bae 0x99410c44af8962 0x85c0da81248963 0xe741dd41b58502) (w 0x104421a45d78582 0x18863538620886b 0x1a1a346c2c10d19 0x199c16a46b1862e))) (q (q (w 0x14062eb82a70a02 0x199e00380030171 0x110a01ac0350431 0xb041de86b38cfe) (w 0x141629185048d6b 0x622291c3110a81 0x19ea2a0c257048e 0xc5c34246b7811e)) (q (w 0x40c00d833a8d0b 0x85a35cc3f10156 0xaec1aa46bb84f6 0xb7c30a84b28d7b) (w 0x1afe201821e8c2b 0x1982360c4030811 0x100c33a46618802 0x144e09d85128ceb))))))) (q (q (q (q (q (q (w 0x217fc39305fd 0x1134000445388a6 0x113623f81828003 0x6b20c1c4810305) (w 0x12fc16f41ad8912 0x120626282de88ff 0xb7a244c4c705bd 0x132c18042df8992)) (q (w 0xc062668300897f 0x12fa1f5c51f07d5 0x14b41f544bf8a6a 0x6b628b81ac87d7) (w 0x11ba180c5170601 0x1494226446f89e6 0x11fe292847e889b 0x60a000c5270001))) (q (q (w 0x148423c41838a4e 0x11f6290847c88f3 0x1202259c5210965 0x13c427544818a1a) (w 0x114e2788452898b 0x115a244c4f10911 0x34400444578782 0x75c24c40db81b6)) (q (w 0x1294107449983b2 0x802264c53f098f 0x6dc03244cb83c2 0x740fe44cd8362) (w 0xc6c18c825c89d7 0x13ce043833289e3 0xf9410181410751 0x13dc199832b00f2)))) (q (q (q (w 0x17fc0fa450d8b7a 0x179228bc4910b7a 0x147e21d8437032e 0x1486200835b0815) (w 0x73e0e781c90311 0x10e2292c0bf089d 0xc8c084452787ee 0x146a084c41b072e)) (q (w 0x38c03b432388e2 0x27408281e1064a 0x76e0ed820e8837 0x3ac2fb451b817e) (w 0x1ee03d84528a5b 0x149229ac3e30419 0x104c34b45258186 0x17fe0d2843e8bcb))) (q (q (w 0x6960d281a30a6a 0xeea29ac647084d 0x68c356402b8056 0xa6014802a8347) (w 0x10a2015c39d0749 0x10a2361c3cf031e 0x8400446478c8e 0xaec1c783508043)) (q (w 0x1b1e20c843e8d8b 0xa2a364c3190655 0x3da235c46b0956 0x107421c44ab8caa) (w 0x1674327820e8cab 0xaac16a464f8936 0xd4615d83508557 0xce419d82f30571))))) (q (q (q (q (w 0x1600280a105e7 0x834365c4a50a15 0x1b3e2de832e8d9b 0x1b4618f835b0671) (w 0x80a369c53f0885 0x126c10746d584a2 0x9b432746d7894e 0x13ae27581fe8c9f)) (q (w 0x19236cc59d087d 0x68c14746db80b2 0xae617a82b88dbb 0x836135815d0419) (w 0x149436fc15f0421 0x1b86242845b08a6 0x862371c2f9076d 0x8dc21446e582c6))) (q (q (w 0x10041af840a8dcf 0x1bae05e82168dd3 0x19221abc41306ad 0x96c1eb46498826) (w 0x1bbe29e84428ddb 0x102a355c2c10d55 0x16242c0440b888a 0xd4c18382ca8de3)) (q (w 0x100419283550de7 0x4dc06a81008deb 0xafc1db4047808e 0x3f401781028def) (w 0x95612a82988df3 0x1bbe2bf84e30ddd 0x1afa37dc31f06a9 0xd60ee8403006a)))) (q (q (q (w 0x18da279c2a709e5 0x1482122c245039e 0xbfc25f46fd888a 0xbfe2ce8589057a) (w 0xeea25fc5b7076d 0x14cc1eb45b78b6e 0x91612285128a67 0x1bfe1ce82a70bdd)) (q (w 0x19e2380c0430d55 0x119a33cc5890bf2 0x12d416b46f18de2 0x19fc21f47038cf2) (w 0x1c1e2f6832e8e0b 0x98a384c3170d19 0x187c197470b815e 0x1c361ce83a68c3f))) (q (q (w 0x7d2387c0c70695 0x7c19c471183aa 0x7840104339866e 0x3ca010c20303fe) (w 0x8419e4713810a 0x1bbe13686ee8043 0x80a38ac5e903e9 0xf416a4717829e)) (q (w 0x1c6e04781f48e33 0x139238ec1390205 0x133c19744c7898e 0x1c8622e84fe8e3f) (w 0xd52391c1390539 0xd4a183c353060e 0x3ea392c40106b6 0xa2a393c13700a2)))))) (q (q (q (q (q (w 0x19fc1db46d78dae 0xd3c01b83528e53 0x1cae200831f06b6 0xf5a334c4010cd1) (w 0x5f22c1c3a50b06 0x29c2f3417d8096 0xa2a396c31f06ba 0x35407d472f8256)) (q (w 0x78419280768e63 0xa7a03bc0d30132 0xcba192c1770366 0x8ec31847158e2a) (w 0x754136820e8477 0x70418883da8c63 0xf560ce83d48e67 0x872369c4a50da5))) (q (q (w 0x100c206473583ca 0x7b60f683ea8e6f 0x199239cc0ad0401 0x1014337473b8806) (w 0x53c04c82008cdf 0x42e08582268e7b 0xeca113c14f0c31 0x77c0fe4335866a)) (q (w 0x7142e7473f829e 0x9c413985d88b9f 0x62412686548e83 0x20404884548cab) (w 0x1c603780708e87 0x85a3a2c2210311 0x640ba474781ae 0x12640fa4749803a)))) (q (q (q (w 0x136e18b84da8933 0x3ca3a5c0a904c5 0x6543a4446b88d6 0x1d3613c86e48e93) (w 0x176a3a7c2a70751 0x11cc1a445db81da 0x11ce2fc83b88693 0x10fa3a8c6b30771)) (q (w 0xbd415b4753893e 0xbd6136843e856f 0x1ce23aac4130a39 0x3da39cc66507e6) (w 0x13c08147578252 0x1d6e33f843c8eb3 0x176a392c31f0e49 0x1c37a45db880a))) (q (q (w 0xc960e283248deb 0x1cf217fc39305fd 0xc84002473d83c2 0xbfe18582fe800b) (w 0xcba03dc08300f5 0x5140fb408383da 0x1a06340832a8ebb 0xb0418e80c10695)) (q (w 0x7dc39083a8863b 0x1bc637880f28ebf 0x1a4206dc0a901b5 0xda41dc4761818e) (w 0x1d8e025800886d3 0xe743b2c2c1076d 0x304163825c8ecf 0xd2a1a3c581068e))))) (q (q (q (q (w 0xf1c1d247698582 0xdcc249832a8ed7 0x24a3b6c58f0b7a 0x3f2049c44908c6) (w 0x1c723b7c0d30132 0x1dc61b080ad009e 0x223b9c16502e9 0x5cc38e4775819e)) (q (w 0x1dc40be80088eef 0xa4c0b8810282fb 0x53c002817c82e3 0x16056836102e2) (w 0x12c2e787730311 0x93c12181e10012 0x1dc405682030402 0x2b40b5871c82e3))) (q (q (w 0x1be20bec17106c2 0x7fc0f080090272 0x93e1b08771015a 0x5f412787770009) (w 0x16056836102e2 0x44c0db819b0e89 0x44609181ab0222 0x5c620b83910879)) (q (w 0x5f61c883930bb1 0xcf20cdc1d70b09 0xf0439b41ab87f2 0x14fc257828a836f) (w 0xa4e1ce8750849f 0x116c0b0c47d02c1 0x11f61c9844287f3 0x18722c2c0c70de1)))) (q (q (q (w 0x18760ae82730ea6 0x157604580850ab9 0x19ba2e6c5cd0749 0x139c1bd466f81be) (w 0x5423b437b88fe 0xed200ac1f303ea 0x4066415782ae 0x3360b186248003)) (q (w 0x1c7620182170436 0x97238dc2350e35 0x31c1074737854a 0xd441de474583aa) (w 0x1d4e1e685d886a3 0x7d23b8c3e70ec9 0xb0416846598cb2 0x1dde05180fa8ee7))) (q (q (w 0x130a3bcc0df0201 0x113c049836f06ea 0x17f62fe83528127 0x10fa3bdc3df0ec9) (w 0x9943a3477d84de 0x16c62d882888eff 0x1baa3c0c3f303f9 0xe416546eb84ca)) (q (w 0x83c03680148073 0x1a5c0af81d503ea 0x104c11b86270476 0x163c29f845d094a) (w 0x8ee13685c50a6e 0xe923c1c5f90ecd 0xa1421f478589f6 0x143c29d869707b2)))))))) (q (q (q (q (q (q (q (w 0x140c2fc85070b1e 0x119a3c3c413078a 0x166426447898cf2 0x9b406385c90b2e) (w 0x165e308843c8993 0x1d922ccc7870b59 0x165c29c83e50a0a 0xb2a2cbc2c1087a)) (q (w 0xa9c19740338066 0x145a3c5c08b0c23 0x1b223c6c08b054e 0x17c2364c2a706da) (w 0x17c619081e501c2 0x170a3c7c2690d8d 0x31422a45c385f2 0x8bc21447918182))) (q (q (w 0xb9c1ee4415882a 0xbec17e82d087bb 0x9bc13484848f27 0x1a5634a843e8f2b) (w 0xcfa3b6c3170ed9 0x56c1de401b8036 0xee23cbc217067f 0x1e6e21e879987be)) (q (w 0x113a3bbc04f0eed 0x69c1dc479d8196 0x1e8605580fe8f3f 0x1a923d1c2fb07b5) (w 0xb241a547a5847a 0x1ea63ca847c8f4f 0x120624084e906fd 0xb0c22a86c905bd)))) (q (q (q (w 0xd2c16780f489d3 0xb7a167c317065e 0xe441c984130eda 0x8cc0a181fa8d93) (w 0x1e2e18b878a8f57 0x1abe3cd86af0885 0x9d613a82790311 0xdd412e479b8436)) (q (w 0xf5a046c08d06de 0x16401d42f985f2 0x139c15e847e8077 0x130a02cc2e906fe) (w 0xf7223fc37306da 0x1e8c1b2848105da 0x7ae0f5851c87bb 0x76a03fc07f0119))) (q (q (w 0x81c28e408d8192 0x6036800083b7 0x85a036c1390aa1 0x9ac242420781ce) (w 0x139e2d7876884d7 0x13ba2d7c1350ac1 0xa7a192c14f064a 0xbac1eb47a38b9e)) (q (w 0x158c045854a85d7 0x540c682888ac7 0x8cc242401583e6 0x22c2b247ad8456) (w 0x32c3d347af8aa2 0x1ec61ce83a88f4f 0x155c2a3808f0a91 0x155e09885608a93))))) (q (q (q (q (w 0xeaa3d9c4d10ecd 0x16c03247b5878a 0x25c05180088f6f 0x1540838188812f) (w 0x28e12681170226 0x622089c14f09ad 0x95213fc28104fe 0x24400042558396)) (q (w 0x1eee0a484d68f73 0x1ee2088c1050221 0xabc12e47b98116 0x93434e818884bb) (w 0x1ef62de86108d3b 0x442398c04b0e61 0x72c13e40cf819e 0x1c8e39182a10223))) (q (q (w 0x2239bc2a90e6d 0x1efe07080e781ce 0x1d1a3e0c737065d 0x155c07d474784fe) (w 0x6223e1c079011e 0x1e5a22cc27f08b2 0x17fc144479784ca 0x244227847e8bff)) (q (w 0x1f16197832b0102 0x1a220c9c193028d 0x9fc37247c7838a 0x100c0ff81990492) (w 0xf0420646e583ba 0x158404385508f93 0xffc03a80088f97 0x3840044075873e)))) (q (q (q (w 0x5343df862081c3 0x1f3603c84030c32 0x1f3e31d863d0cd9 0x13ba3e6c7cd0ac9) (w 0xba4240474d8e9a 0x9fc12487ba8fa3 0x8f424142818502 0x2bc073423d8826)) (q (w 0x1afa057c6e5013a 0x9fa057c0af0502 0x1d2073c1dd0332 0xd410c81630446) (w 0x18640ff814d01ce 0x1d620181dd044e 0x39e10a874904fd 0x39c10c815b0e11))) (q (q (w 0x1bc06d80b90c96 0x100c0ee832700ea 0x2203ac0bd015e 0xef206dc0a90132) (w 0xb04073c5c50cfe 0x16f406087c08333 0xe441c983bd0a06 0xb0434686b5018a)) (q (w 0x6660cc83170aaa 0xe7c03983ed07fd 0x135c08980b90292 0x36c0cc824b0c96) (w 0x9940ad81670c42 0x1d435f86a7043a 0x100c0ee87cd064e 0x7743a64073815e)))))) (q (q (q (q (q (w 0x1ce039856480eb 0xcba057c4d10b59 0x16243b440db8f66 0x88e273832e8333) (w 0x1c3a140c4bb0e31 0xab4240439f8b6e 0xc5c273863a87db 0x120e27182ce87ff)) (q (w 0x127425185bd08de 0x6660cc852889a3 0x622273c25f0d35 0x92c39f86730ca2) (w 0x15560bd817f035e 0x1e122dbc13d0531 0x18ec3e784d507be 0x1a6e1bb867f878a))) (q (q (w 0xcbc3d3847d00fd 0x16f4271853b0c76 0x16b428185090a0e 0x1a5a03fc26d0582) (w 0x13c07d80bd0332 0xc5c09887310012 0x8040f082030452 0x1a0a07dc413014a)) (q (w 0x1cc400485df0452 0x50420980a50262 0x158207dc0fb029a 0x3ec18b82a70d36) (w 0x666027876281f7 0x115a07dc0fb0af9 0x1cc434f8009009e 0x15ec098814f0e7a)))) (q (q (q (w 0x182222bc0fb014a 0x1a7c1d983b1033a 0x6760a783c10e2e 0x177e294859d0b89) (w 0x16d20cec19d0af5 0xa5419245b581aa 0x15bc0bf86730272 0xddc11e804b0c7e)) (q (w 0xc5c20985610012 0x264054857b0782 0x3ec22b819d00f2 0x6740a7857a833b) (w 0x92410140fb81f6 0x3ec2be419d814a 0x15bc153807e81f7 0x139c2b383170ac2))) (q (q (w 0xcba03fc20304a6 0xa9c06d40af815e 0x1fc03c80db862e 0x3c049407f8af6) (w 0x18b416a863b0f26 0x13f42c486350bea 0xea406480cb09ea 0xe7416086ff09b6)) (q (w 0x50407782a7062e 0x1cc07d807f0ace 0x1fe2878732801f 0x1552007c00f0af5) (w 0xf0439e8199029e 0x1d9a007c0fb001e 0x154438784e10a0e 0x1cc18b85670582))))) (q (q (q (q (w 0x6341ec4073801e 0x1ce039857a8127 0xecc1d8801f056d 0xfbc1f98201003f) (w 0x3ec1b1840c81f7 0xc9c03983c1029e 0x1d4a007c00f0682 0x6bc0b440738796)) (q (w 0x1c020d7c17b02fe 0x17b419542498372 0x3e0078564856f 0x162a192c2a70cfd) (w 0xb5a1d4c7a70586 0xa9c15b44578976 0x141c3b8820e856f 0x1da427284e1094a))) (q (q (w 0x13742de808289cf 0xa9c18b876909b6 0x5142f54083873a 0xb7c227874309b7) (w 0x15561b6837308fe 0xaf42e4860f0c59 0x9bc2ff458b8726 0x1eac0a284990b93)) (q (w 0x14dc26c845d03f6 0x17b619785170952 0x14441a582f909d1 0x13f427b85890bea) (w 0xe94040809109ea 0xdcc04183df0e0e 0xf1418b82a7085a 0x18d428a44e9846e)))) (q (q (q (w 0x155427e830b057a 0xc5c153842d074a 0xf622ffc3c5046e 0xfc07a46098376) (w 0x7d436c848e81eb 0x17bc0f584ce8c1f 0x1e4416f41eb865e 0x128c27187688bdf)) (q (w 0x9b40ea8317041e 0x12bc22e80148c7f 0x18a41b68736802b 0x5426c85310f8a) (w 0x18fc06580c90b16 0x75411b831704da 0x18fe23d8146802b 0x162423785f5059d))) (q (q (w 0x161c167c48f092e 0x1a0e13f871c8cff 0x19fe04580c70cfd 0x15ea34bc3ef0765) (w 0x56c34544e989d2 0x7cc1d184288d17 0xe8e248858f07d6 0xc2c15e84b70a29)) (q (w 0x10b41ef85550746 0x8dc18b85ff054e 0x32406583c503aa 0x3c2b3857b09d2) (w 0xe8e38286ac857b 0xb0c1d480270b25 0xb0e2f4871a804f 0xcba1d4c03d0f85))))))) (q (q (q (q (q (q (w 0xe6c151821d0d16 0xfae1d883b507f6 0x1582216c1310eed 0xa6434484e98b36) (w 0x4e434185f30396 0x35c2b7841304f6 0x1d0421f4515801e 0x14a43b6853d0ce2)) (q (w 0x137427183930722 0x1da42cb82c10cf2 0x10fa2aac413062e 0x17e42ce83bd0416) (w 0x32439b832f099e 0xb042aa83930722 0x17ce20983170b2e 0x14542b380bd0aa9))) (q (q (w 0x13522ffc00f0c86 0x17cc3e287c30502 0xe4406480cb0e6e 0x165c16085550726) (w 0x159c140c413062e 0x3c32185150bfe 0x17fe16087028a2b 0x1f242bd468b8622)) (q (w 0x1a6e05e84030106 0xd8c34d85550acd 0x2f42098341064e 0x1a1a34dc515001e) (w 0x95434146b58482 0x31c2aa425584f6 0x16bc12a85670aa2 0x15bc2a886b50ac2)))) (q (q (q (w 0x3c18b85150d36 0x95632185a90c86 0xb042bf83df097d 0x70435544bf8b2e) (w 0xffc21083a48a2b 0x13dc1ce82a70106 0x20e18b876909ba 0xb0e0ea82c30d6d)) (q (w 0x1b02255c4ab0515 0xea42e6457f8782 0xe7438343a98e0e 0x1e1c3b345cd878a) (w 0x9542bf857b0c87 0xe8415e469b8ade 0x5600a8566857b 0x52355c3c10811))) (q (q (w 0x15bc34d800f057a 0xa9c1d440158afa 0x20c05e8551078a 0x3c1ce83170582) (w 0x56c35d8568857b 0x175c383870f017a 0xe841ce82c10106 0xcbc26785f90b12)) (q (w 0x540458317054e 0x15ea041c00f057a 0x2f414042bd8afe 0xf6a140c5670aaa) (w 0x6e429186c90a22 0x18dc12285f30e86 0x166c2aa85470196 0xaf4140854b0b2e))))) (q (q (q (q (w 0x3c12a80150106 0x16bc14e41b98826 0x83c114824104ca 0x75406384d10cfe) (w 0x18dc12485428503 0xc5c35a8559048a 0x9542bd857f0502 0x6e40458083002a)) (q (w 0x49c14e4015801e 0x542be408384ca 0x56c3bf843e802b 0x16743b283bd07be) (w 0x5d20dcc2c10bf2 0x1443a3814b039a 0x11dc00882d4848b 0x1c5426a82330976))) (q (q (w 0x9260ea85eb065e 0x9563a1830d05bd 0xb9c16884b907ad 0x1cdc16f832b05da) (w 0xb0427380cb0e86 0x9b400783170102 0xa062de83910726 0xcbc19682a50901)) (q (w 0x107c18b85bd0502 0xa061c88393002a 0x1cdc16882550491 0x83c04687a7068a) (w 0xa0424e84b709ba 0x75418b83930722 0x1bba046c26d001e 0x8cc0a34255862e)))) (q (q (q (w 0xcb20a3c1f503ee 0x16f438d832f07da 0xab412e41f78922 0xcb402c834a84bb) (w 0x16f4271871b065e 0x83c24e84a30922 0x136a02cc1d5062e 0x131c2c04281855e)) (q (w 0xf8c0f585ec854b 0x76412e81eb87ce 0x116c1e38608857b 0x1d7422a844f05be) (w 0x1364119822b08ba 0x97612e832f0e2a 0x17ba1d0c4530f29 0xb4416a830d0082))) (q (q (w 0x1cdc19784d50976 0x3141a280c1062e 0xdfc26287a88753 0x1ef426e43ed8fa2) (w 0x3c04583170b02 0x7dc288825c88ef 0x6fc148425d857a 0x18bc24887950952)) (q (w 0xdfc11a812b0e36 0xabc3c8845309da 0x22c18b832f065a 0xf6a15ec0c50182) (w 0x7d42e1847d050a 0x11742c4859d04b6 0xaf426c84cf09aa 0x304062825d05b6)))))) (q (q (q (q (q (w 0x5420f808b08ee 0xd1a142c317001e 0x10f415785390c1a 0xb6c14283e303d6) (w 0x5420f831704ba 0x314060800f0116 0xe84220428588ee 0x11742ce87ab0eba)) (q (w 0x22c3c584d9099e 0xaf620b80c50182 0xa1415e82a703d5 0x22c18b8477018a) (w 0x8cc32c41eb801e 0x14f419782e907da 0x1374271812b0b7a 0x160434286f1059e))) (q (q (w 0x164a142c08b062e 0x1f0a15ec15f0592 0x99c13542cf81ae 0x91c13e87a284cf) (w 0x9ae09c872304ae 0x1661c8826d00b1 0xa1c272845d0b0d 0x22c2c28581054a)) (q (w 0x15ea152c0c703aa 0x101c153817f0296 0x7341678101065e 0x1ccc2a28051026e) (w 0x1a0c0dc84cf0a1e 0x1352167c31701ae 0xcbc17382ed0dda 0xe4c18b87d10902)))) (q (q (q (w 0xb3c0f487af0722 0x3c00a841f0b52 0x7a43d7831708be 0x3c20f85a9059e) (w 0xe441c983a9002a 0xb3c2a881e90f5e 0x3c00a841f0b52 0x52c1e983ea85b7)) (q (w 0x1a0c12e857b0782 0x2f406080c5068a 0x100c1c88393062e 0xb3c2a881e90f5e) (w 0x3c00a841f0b52 0x6fc1ba817c868f 0x195c311826904de 0xb6c11a812b08d6))) (q (q (w 0xb3c3d78551068e 0x16a400781e9062e 0xb620bec015083e 0xf7417381c1008a) (w 0x96c16f84610c76 0x1d0c22485bd0976 0x18c4013849d0942 0xe4c00a841f062e)) (q (w 0x24404081d50722 0x3c047808d054e 0xc441b58680804f 0x2401e8545019e) (w 0x2f421687c30e4e 0x1cc404682a7004e 0x1e404785610aae 0x5f42b3838f062e))))) (q (q (q (q (w 0x1544007841f0b52 0x43404640cf802a 0x16406480cb04ba 0x159c06783910726) (w 0x5420f85a902fa 0x1c520e0c317001e 0x7042b082350e6e 0x33c02c80cb0192)) (q (w 0x7541c88393062e 0x16a40be8567001e 0x162067c015083e 0x33c04581c1818e) (w 0x16a4007817d0ace 0x137a067c015083e 0x5f61428581082e 0x874132815b0ea1))) (q (q (w 0x19441fd839b0436 0x5f405e86830296 0x15440f5857b0782 0x16a40078403059e) (w 0x5f60678015083e 0x159c20f82550b51 0x33e00a80cf02fa 0x12020bec1050229)) (q (w 0x12d4168832b061a 0x9142a241eb899e 0x1ccc3b385670af6 0x13840ad850f0a0e) (w 0xc5c3b487090cf2 0x14542a242458582 0x1f0c012805104ab 0x22c12280bd0002)))) (q (q (q (w 0x7aa000c00f0122 0xa9c3b382c10bf2 0x42b1857f0aa6 0x5420f81e9062e) (w 0x3c045808f019e 0x7aa000c3910726 0x2341a282a70f06 0x107c18b8001004e)) (q (w 0x3c045808f002a 0x12fa000c3910726 0x112000c001062e 0xb7c16a82d1061e) (w 0x112422a84b708c2 0x1cdc124828103ee 0x32c064834503aa 0xc5c1c9839100b2))) (q (q (w 0x400a841f001e 0xcbc09587d0804f 0x137423885bd01e6 0xc5c3b4869109ca) (w 0xf9c1ce8146808b 0x104229847b076e 0x11742fc84bb05aa 0xcbc26c84cf09aa)) (q (w 0x70415240518e6e 0xa9c0dc871e80b3 0x159c18b857f0af6 0x154c15380ae811b) (w 0xb04046854b0afe 0x314028408d862e 0x23416080450182 0x3c18b83930722))))))))) (q (q (q (q (q (q (q (q (w 0x40678015083e 0x12fa022c317097e 0x1640228317004e 0x400a841f001e) (w 0xd8c2ee4001808a 0x15bc067826a802b 0x44414e40278aa2 0x1d12022c1350c6e)) (q (w 0x13442c882290106 0x22c06782c10cfe 0x1aaa028c00f018e 0x15c41b582290ba6) (w 0x14406d87610cfe 0x3c06780270116 0x14400a856680a3 0xd04067802701de))) (q (q (w 0x32c15e4015864e 0x1460d8851e804f 0x159a02cc05f0311 0x64c2c3405f818e) (w 0x172c32940838ba2 0x2be0958560811b 0x19d2065c6930e19 0x36e13f818903c6)) (q (w 0x18ba088c1bb0f59 0x16c40fa408d811a 0x19ba0a3c1d504da 0x7743a5419386ba) (w 0x70620285fc8373 0xeb401080030571 0xfdc21c83fd067a 0x2cc101838903fe)))) (q (q (q (w 0x10c07b402184be 0x400a412d825a 0x561fa84388003 0x7ae13f86a308b1) (w 0x3ca0fbc6cb0775 0x23414542458256 0x92620b85d8811b 0x31c1cf83e70b25)) (q (w 0x9b4369820c84bb 0x6fc0dd8486841b 0xa06143866284d7 0xa161f783fb0435) (w 0x1262152c0bd0c61 0xae63d581fb028a 0xaf604f83210bcd 0x1e541458111051d))) (q (q (w 0x14c05881168223 0xa7402882a0822f 0x6c60d8818880a3 0x11b2167c30d07ad) (w 0x4b4021831108ae 0xcae0df879485b7 0xae219ec7ad0571 0x1212143c26f050e)) (q (w 0xa42116c22d0472 0xb3a11cc28b0656 0xae60b882df078e 0x44411c81810f59) (w 0x6060eb81f48223 0x8cc0fd818d0521 0x8cc0df81468473 0x8ce15982e4828f))))) (q (q (q (q (w 0x25622484630129 0x22051c1330145 0x7da167c09b0156 0xfa42c9821107ca) (w 0x2da0fbc0c704ba 0x16e43a2421180de 0x165c1f084be84bb 0xa2c0df82668657)) (q (w 0x3243ce42678522 0x99e11682668193 0xb5c16880130561 0xe7e0638712868f) (w 0xe861f28343076d 0xaaa116c07b0459 0x1ec13342ab8082 0xef21d4c12b048a))) (q (q (w 0x10fa105c6790416 0x17e410543ad8ef6 0x17e42ce83ac8417 0x1ec32d8452875b) (w 0xeee06280c100f7 0xfa41d086cb041d 0xe601c82168743 0x110a131c0b504c5)) (q (w 0x85c0e08265071e 0xf76305832c8383 0x2521f3c4030bed 0x113c261847f06e2) (w 0x104c0ea860e812b 0x9cc0ae83a287d7 0x11bc2fa84828747 0xfd627b802a87db)))) (q (q (q (w 0x7da015c2a70055 0x42a164c15f0592 0x1972085c41d048e 0x9720acc1590d3e) (w 0x16943b4424783aa 0x11a423384910b12 0xdea12ec085048a 0x13041ca43fb85da)) (q (w 0x1b8c15f82d0872b 0x107618d832c880f 0x16742e286eb0cf1 0x60c24681c2885b) (w 0x9c613886c68307 0x7aa220c44b0e1d 0xb341d2444981d6 0x1f404484528897))) (q (q (w 0xeac0f7864680fb 0x16f427b858f0c22 0xf841a54089854e 0xf841ef82b683df) (w 0x1e7c36e42b7884e 0x11042c3434b873a 0xde42ec43ab862e 0x2fc03d826687bf)) (q (w 0x1a4182806484cf 0x112182c13d00cb 0x1e6a220c6370f8e 0xc1417244578c4a) (w 0x7ea182c3870706 0x8ca1c1c0850482 0x6340fd4233872e 0x9b4149418d831e)))))) (q (q (q (q (q (w 0x7ee00180b6831f 0xa4e252850506d1 0xda61de815b0859 0x16b21c3c2c505a9) (w 0x14bc2fc84f90896 0xb621dec39d0a52 0xa4c29c42d98082 0x14b2149c43f0a7e)) (q (w 0xfc227442d8806 0x167434a403f8082 0xa436f444b8bf2 0xff410983588053) (w 0x113e2ca82f48427 0x112222cc02d07f1 0x2ac00d44498266 0xfd61fa85108037))) (q (q (w 0x2222fc5d507ad 0x1186395872500de 0x1912003c00703f5 0x7260e481cf0d12) (w 0xd6c19c84610da1 0x163c32341cf863e 0xfd41ec41fb89ee 0xa9c1e2861e87eb)) (q (w 0x1222230c4f70b7a 0x10ac1c9879505da 0x5c42df843f0852 0x123c22e859d0a62) (w 0xbc00441718826 0x16aa00cc06f0032 0x6540d8406f81b2 0x8c42ec41958442)))) (q (q (q (w 0x8861f2875e8363 0x8c61c082dd06f9 0x55613a84ef02a9 0x56216ec0850ead) (w 0x9dc0854159816a 0x55613c81548217 0x7220f5c13303d5 0x6140c341c9827a)) (q (w 0x9de209866c830f 0x2213cc2410b45 0xbd21bec0d301ba 0x93e095826d049e) (w 0xe1a1c0c03f08b5 0x101c26184f1007e 0x88a1c3c3190636 0xe842734223862e))) (q (q (w 0x14ec22743a184da 0x9b42858507094a 0x113e05e82bb0b5a 0x118e2de84f70b75) (w 0x4e407e875906f9 0xc6418d873688d7 0x13c218cc333065a 0xa9c199861105da)) (q (w 0x162432f820e8637 0xc1c01c420f8936 0xc1e01881688073 0x60a061c0c301e9) (w 0x3d61eb83db0322 0x7fa019c3090065 0x15920c1c1e10132 0x94c2b2419189de))))) (q (q (q (q (w 0xc26174849284a7 0xcd633983350405 0x72634481c90f6d 0x27e058809f0011) (w 0x6b20b4c1b302d1 0x9cc0d4815d034a 0x3b40728008834b 0xc4017821681cb)) (q (w 0x3b601b8124805f 0x66a0d4c61b0665 0x42bc419b8456 0xade31e82b6835b) (w 0x13ca1edc3e1087d 0xade1e28377056e 0xe02103c27b040d 0x163c29a4381817e))) (q (q (w 0xcda236c3c509ee 0x1b5219bc31f06b6 0x91223bc5650166 0x1dd407e447b818e) (w 0x110c24f863088fb 0xd3c1aa838f017a 0x167417a434f84da 0x118419480888903)) (q (w 0x15d2044c3c508da 0xa9c0fd41ad835a 0xf9419241fb878a 0xc9629784f9074a) (w 0x185a0ffc1ff0ac9 0x9da194c377010e 0xb42192c3c5064a 0x144425b830b05f2)))) (q (q (q (w 0x1ed4114868e85a3 0xa9c27b81fb08c2 0xbe6153832483f7 0xc961c2838b05c9) (w 0x8860a282210661 0xb92115c22b0c5d 0x16cc3884331872e 0x14cc21f43858852)) (q (w 0xc8619080088717 0xe5e04282410709 0xe962df859f0bc9 0x18ba230c0a10995) (w 0x32a236c1d504da 0x32e0df83c90286 0x1a520abc19702ad 0x1592241c53f0a16))) (q (q (w 0xf2c1a3425184a2 0x5143af4347878a 0x13ac2b24145855e 0xf2404983a68797) (w 0x2ce05985648127 0x1592052c0a50ac9 0x7842b2448d8d7e 0x124e325856483c3)) (q (w 0x8e609580850471 0x128e26c85310c81 0x15920a4c1490ac9 0x8042b241fd83fa) (w 0x54e0a985648403 0x159210fc21f0ac9 0x2b42b242438486 0x80e1018564815b))))))) (q (q (q (q (q (q (w 0x2ea05bc1e9016d 0x2742b240bb83d2 0x26604c8564813b 0x1592050c0a10ac9) (w 0x2d42b240a98152 0x5360a68564816b 0x15920eec1dd0ac9 0x53c2b241df83be)) (q (w 0x97e12f8564829f 0x159225cc4d70ac9 0x18642b244bf8c42 0x92e12585648983) (w 0x1592263c6a70ac9 0x1a7c2b244cb8ce6 0x106e20d856489a3 0x159226bc50d0ac9))) (q (q (w 0x178c2b24035806a 0x1de03b856489b7 0x159226fc70b0ac9 0x1ce42b24227844e) (w 0x16002856489c3 0x1592272c76f0ac9 0x6e42b244e78f02 0x13ae0f487ae8373)) (q (w 0x152203ac0750ac9 0x44c2b244ed83d2 0x6760ce85648227 0x159207dc0fb0ac9) (w 0x5642b240218042 0x8460f4821082b3 0x1592277c5e10ac9 0x7a4003415582aa)))) (q (q (q (w 0x7a61318564800f 0x1592131c3350ac9 0x7ec2b241838306 0xcd6230856483f7) (w 0x118619783e90c99 0x119216ec04305b9 0xeca232c15d0376 0x42be43b389a2)) (q (w 0x6240f1821a8003 0x13e612086a483c7 0xf72285c2bf0631 0x93a1eec4910b7a) (w 0x143613686d707c6 0x167421f86c70491 0x6ec0df830b061a 0xac1fa858309ea))) (q (q (w 0x1b9a288c39d054e 0x85c0ee82650bbe 0x1e1c356815b043a 0x1e6228ac3c50826) (w 0x189c25082930a0e 0x9fc10b44a184da 0x16242ce83488a3f 0x5560aa82168693)) (q (w 0x11740b885310ce1 0x22c09641718826 0x148e18583d6825b 0xec4151814108c1) (w 0x1cca1d7c08b075e 0x13b42a743238646 0x53410144618aba 0x1041ba83868a5b))))) (q (q (q (q (w 0x17d407b84f30c22 0x13f423885f90c6a 0xa9c1ce84ff09ea 0xe841954041810e) (w 0x1d6c2d64087818e 0x9ce13986d8870f 0x17e42ce8799087d 0x18a401380948743)) (q (w 0x8dc209858f0eda 0x20404881d5062e 0xc3c03182d2804f 0x11d42618737025e) (w 0x171c0648391068a 0xa2c14486310f4e 0x127425b84dd0a6e 0x24404080270952))) (q (q (w 0x104c2cd8317046e 0x9e11b83eb0b16 0x18e17082e30719 0x1232040c25303fd) (w 0xec201ac03501c2 0x2a423540958782 0x1392064c57906be 0xd7c3748183052e)) (q (w 0x3262bc80c90012 0x37606e804b0201 0x372070c3c10af5 0x3242bc835f0272) (w 0x2640f082008193 0x4be34c876281bb 0xd7c0c1c4010f91 0xb4e06f84c6852f)))) (q (q (q (w 0x7fa054c0a90a59 0x142ba41ff87ee 0xda2002c0c9001e 0x33c22040c98bf2) (w 0x16209800509d2 0x4ba067c41309f1 0x4e406c806f0dea 0x34c37a406f86be)) (q (w 0x1bc2bc40d386be 0x1ba002c00500df 0x162ba80050002 0x2ac004804b0b69) (w 0x141b082830136 0x1d6437c847c80df 0x141b080ef00da 0xe64198400580de))) (q (q (w 0x1be057855080db 0x15e42be83170479 0x176a04dc575035a 0xb9c1bd40ab83ba) (w 0x4be18d802a815f 0x84a085c1e70215 0x1ac4000413987e6 0x84e029830483cf)) (q (w 0x1722048c0910289 0x4ec0e441458826 0xac21081ec8393 0x88c007839d07fe) (w 0x1da426e84f70f62 0x3e1538001062e 0xe742eb85fb0e9d 0xa640b1868883db)))))) (q (q (q (q (q (w 0x88e075827b042e 0x114a097c2bf025d 0x43a03ec07d083a 0x4c00681f107d2) (w 0x1cd4004400d8022 0x4e027804b02de 0x1cc0ea83670a39 0x69c01683f905fa)) (q (w 0x171421e83b9076e 0x8bc11f859d0bf2 0xe437d402d8846 0x198201cc405063e) (w 0x37c01c410f8782 0xf04015857a82df 0x7c602787a0834f 0xd4211ec6f30df5))) (q (q (w 0x1abc0e0838f02b6 0x40a0e0c5f90b3a 0x1b142254299859e 0xa62170c59d0886) (w 0x1382023c047026e 0x1acc2d64299829e 0x1bec39282bb071e 0xb8425342e38802)) (q (w 0x8f618f823c860b 0xde01b834f0acd 0x1cec0ad85010ae9 0x3440f28013043a) (w 0xf4025804f0012 0x1732009c4030582 0xa9c05e80ff00f2 0x4c000800f062e)))) (q (q (q (w 0x1512068c1b70af6 0x120c2578047051a 0x158410b823504ca 0x2b4053812702ce) (w 0x15bc07f8101059e 0x15ec00982c1000a 0x35c0688575036e 0x14ec0f782f48027)) (q (w 0x1d94284850709c6 0x159c002856f0582 0x11e05e839d0026 0x3fc179804b0641) (w 0x6c00440d183e2 0xaf41c481030df2 0x15f42b08557014e 0x15bc2368237046a))) (q (q (w 0x6e0098567000a 0x29e2bd804701a1 0x3fc09b803d04a9 0xcec15a85a101fa) (w 0x29c1e0866507e2 0x142b7801b00f2 0x40402582ce8037 0x1ae42d040d181fa)) (q (w 0x11c2bd83c10cca 0x49c00d404781a2 0xf0414c401b808e 0x6c05680a7008f) (w 0x53c07d840c8037 0x26c2b040a78782 0x15ea04dc079014a 0x142b780a70b32))))) (q (q (q (q (w 0x6c2ba80010582 0x4040258096814b 0x25c3ac40a781fa 0x155c05380d50b42) (w 0xc5c05282c30ac2 0x159c00d85750002 0x4e002856f0026 0x3542d08151035d)) (q (w 0x3c2bd83c101ae 0xd842ba80bd01f2 0x1e942b0401b8026 0x8ec1d6819d0a52) (w 0x142b7856704da 0x15d40008413030a 0x38204bc01306c2 0x111c20480a58b32))) (q (q (w 0x1404b84030ade 0x41a081ad0582 0x25e00983610aea 0x7840c481650011) (w 0x15bc04d820103be 0x9c000409b800a 0x29e0b180da804f 0xd0404d826d004d)) (q (w 0x15d4002856f01de 0x29c2b3801306c2 0x2940bd409b812e 0x15bc06e80090096) (w 0x15d400082c1000a 0x29604d801306c2 0x4002823b0add 0x29400983610aea)))) (q (q (q (w 0x29428f8566814b 0x25e00d80970136 0x8c00787b90dfd 0x7940a580090af6) (w 0x85c10e827f03ba 0x50418b85670806 0xe74390874e8137 0x8dc0ea857b03e6)) (q (w 0x2960a081490296 0x41408380590011 0x9a02cc123024a 0x18b41c7805904ca) (w 0x15842ab848f0b12 0x8dc0ea82c303e6 0xb04002856f01de 0x1d52013c001062e))) (q (q (w 0x1d3c0f684f50412 0x53c2bd839d001e 0x142b780a5004e 0xd842ba8001062e) (w 0x25c0a0801b0026 0x1f0c37f857a804f 0x29c0a4814b00b3 0x9c2b3809b02d6)) (q (w 0x15d418b80970282 0x9e00d801306c2 0x5040a6815100b1 0x4c1b08575062e) (w 0x6e013804f0036 0xc441cd84bd0ee5 0x55c2a283b10546 0x5fc0ad81cd032e)))))))) (q (q (q (q (q (q (q (w 0x16616083c102f6 0x5ea04bc6430001 0x15ec1e08059014e 0x15d4002856f012e) (w 0x9c027801306c2 0x25c2bd40598036 0x6c02c81af0782 0x15d40138003009e)) (q (w 0x142b7801306c2 0x17e43cb844a8007 0x6e11781808027 0x13c0b980dd0011) (w 0x9fc10f40278096 0x12e0a681490f7e 0x1efc25c84c70495 0x1302027c4030096))) (q (q (w 0x6b4025804f016a 0x442025c4030682 0x114c027c013094e 0x97405e80c50182) (w 0x1544058856100de 0xd040d682c10006 0x1df202cc00b0096 0x1e3c3c8848703de)) (q (w 0x138c287853b0572 0x32c28485f90a0e 0xcac1c982c10ece 0xed421781aa812f) (w 0xf0432e82b50812 0x16404b857b02a2 0x6b400185510016 0x2e02584030682)))) (q (q (q (w 0xe2409981b50145 0x9741dd804e80b3 0x151402c856100de 0x4c233850f0e66) (w 0x1544195838f0f7e 0xb041a081ad0006 0x25e02486da80b3 0x7ac00481cd00aa)) (q (w 0x1ea04dc1330be2 0x974027806b018a 0x26c2b0806f016e 0x1efc2a2801308ce) (w 0x1641c7807905b6 0xb04025800b0656 0xc2a88341035a 0xe7404a857a8017))) (q (q (w 0x6540bb404b8736 0x50c1d3404f8432 0x8fc1e78601079e 0x6240a4817e80b3) (w 0xc60bb81650062 0x52c02a81cd033d 0xf4c0a583b080d7 0x26e0018578812b)) (q (w 0x22052c26b05bd 0xf4c03540a7809a 0x2b6156876a80d7 0x5d2058c42507b1) (w 0x16da05bc215032a 0xbbc18940d583a2 0x1540348065033e 0x1a604d855080cb))))) (q (q (q (q (w 0x22206bc1990201 0x132c00f4089854e 0x38606f821e81b7 0x5ba053c049014d) (w 0x3b416540f986ba 0xfc16a40338066 0xf601e817481db 0x158207ec2670751)) (q (w 0x8dc11a857d0e5a 0x71407584568203 0x58c2a041038396 0x10f414084428247) (w 0x50e0eb822a826f 0x86c10b818b0199 0xd7c06980d6819b 0x88206bc13101b2))) (q (q (w 0x46c3bc4131855e 0x844003823c82af 0x9940668794800f 0x59613f81e2819b) (w 0x1a0b5c3990465 0xc7c1ad86d10672 0x39401b40078802 0x15ec065879505c6)) (q (w 0x1b4419c809f02d6 0xc7c0e7833706b6 0x8c426285750802 0xde086836b083e) (w 0x8dc1d2816b0af5 0x73c19b838f0afa 0xde1b580370aea 0x52096c3230259)))) (q (q (q (w 0x16f42c383af0452 0xf4429f853708ba 0x561c7806d0886 0x9b424d82a505c1) (w 0x5be0c1857a82d7 0x159a035c26100d5 0x47c132827f002a 0x16c17880a7020a)) (q (w 0xe641e88655038e 0x1ac1a6813300da 0x562a8812d0a8a 0x154409684490a89) (w 0xc0c01d8008823f 0x1334178806700a6 0x4840928105014e 0xee02d81c70266))) (q (q (w 0x29c004815102f1 0x71c01d80e301d2 0x1c405d40678782 0xb9408a805d00a6) (w 0x19540c483d1020e 0x4cc033824d0d3a 0x159c250815b0212 0x15140358015023e)) (q (w 0x15ec1e0816f025a 0x561b58551064e 0xf8418a86bd070d 0x3ac0e084cf0c22) (w 0x146c229405d8802 0x123c29f833d094a 0x244106844302be 0x75413684a102d6)))))) (q (q (q (q (q (w 0x1742b34067873a 0x176275855100ce 0x70415383150e3d 0x19e20080eb06a6) (w 0xcf405684c506fd 0x57c0ae848f09ea 0x1c61ce84a102d6 0xd9403880670acd)) (q (w 0x13ac20f805d071e 0x140c29b86ae80e3 0x45408e821a8177 0xac11483c30a4e) (w 0xe3c05d84f70f1a 0x141409785ac8177 0x14dc29c85bd09ee 0x1284048844302be))) (q (q (w 0x2ec2b381d504da 0xd34036813300ae 0xe742758401071e 0x15e2a8812d0a8a) (w 0x29c004801d00c9 0x28c08a8097020a 0x73413081850266 0x1814004401d80aa)) (q (w 0xec07180e9014e 0xf0c32a81c700b6 0x9b4250851102b6 0x4cc00e84490ace) (w 0x1c4096854500ae 0x15441b5810d002a 0x7603f8544802b 0x5601b80d70029)))) (q (q (q (w 0x192433e830b00e5 0x1454355857a806f 0x8ec223856701d6 0x542be84010506) (w 0xee0038574802b 0x85c04a816302c9 0xafc2254057850a 0x2341458395094e)) (q (w 0x7d4009848e80b7 0x86c24481d3057e 0x3ac02d8265019a 0x8d423685670682) (w 0x1584037836f06ea 0xdac01d84ed0802 0x99407c4013802a 0x40423682e30ace))) (q (q (w 0x15ec1af80d1024e 0xce403c837d052e 0xd7c2ba831f0da2 0x2943ca82888077) (w 0x14dc203878f0912 0x145c25484b70a06 0x15ec1ce80cb054e 0xdbc1ba8235052e)) (q (w 0x4c01d8561011e 0xcba009c36b002a 0x119c2de859d07b6 0xfc15480f708d2) (w 0x50c22d80bf0a4a 0x9b40a3858d08ca 0x15ba00ac08b03aa 0x1004009835b0816))))) (q (q (q (q (w 0xfe09a80508077 0x48c21b405b84b2 0x9ec07583f7042e 0x69a036c445085a) (w 0x1441e181270082 0xf042bd84450876 0x1bdc18d81a68083 0x140c27d85f50052)) (q (w 0x1e3424a8497093a 0x158402082290b0e 0x159c0ea809100b6 0xf042bd839d00da) (w 0x15442ba84eb0812 0xdac01d856f088a 0x15ba014c4010026 0x104c1c3403b8026))) (q (q (w 0x1bec15d857d0af6 0xe3c04f87c901d2 0x73c1ad86d1000e 0x1e014840106d6) (w 0x5dc0bf804902d1 0x1744114814101aa 0xb5a020c1d10b0e 0xafc18081c300c2)) (q (w 0x11342ec848b0616 0x14e4309853b006e 0x5f405340378b7e 0x9d40a5806500aa) (w 0x12609e81d101aa 0x151418881bd0cf9 0x1260d086890092 0xee423f82c502c1)))) (q (q (q (w 0x50402586f7076e 0x8bc20a81f90786 0xdac024803703ae 0xddc2b0837306da) (w 0x141429f845d040a 0x14dc2c786710a72 0x1162024c4130b7e 0x1ab411780b10346)) (q (w 0x1242bd83a5070e 0x163c282825b0ce2 0x16fc29b85390a76 0x14aa024c2050826) (w 0x12e1e68671031a 0xf9c0198139042d 0xbdc09a827b01d6 0x1241a08395071e))) (q (q (w 0xddc2b0837306da 0x12c00d80368067 0x104c2df853f08ba 0x148c02186a8806f) (w 0x161c02084250a8a 0xc2c2b383770ac2 0x10c07a4041857e 0x12ec12d827105ae)) (q (w 0x10424784950b3a 0xdc1ca830b057e 0xdcc1b683410782 0x10620985670c3a) (w 0xde209861d006d 0xbf417d845f0b59 0xe1411785d9006e 0x15ec1ce83c500b2))))))) (q (q (q (q (q (q (w 0xcc2b3861d0082 0x13ac209836d06e6 0x1c2a885750afa 0x1e00980290076) (w 0x72200bc0170561 0x4d408b8053009a 0xce09a82228053 0x15ba01bc2a905b1)) (q (w 0x1e0098007000a 0x4e20281030065 0x9ec10b81230535 0x180c388403381d6) (w 0x8bc11f845a8077 0x1bdc16283188083 0x14bc2fc85c1076e 0xda024c3e50a52))) (q (q (w 0x1f201bc2a90352 0x17d424283330552 0x22c247849704e6 0x109c1f2802c809b) (w 0x119c2de858f065a 0x11c4251841308d2 0x12642f4807c805b 0x44414881bf0376)) (q (w 0xcb2028c3dd0952 0x119c2de859d07b6 0x8a4289405388d2 0x117416e81f50a8a) (w 0x15ec27984d908e2 0x11842a885750ac2 0x85a02ac44503aa 0x3ac13d803302da)))) (q (q (q (w 0x1aac1ad80550ace 0x15bc20084450812 0x96422280448067 0x169c12c804480ab) (w 0x142019c0330ade 0x91407b8025001a 0x158411a83dd08d2 0x1bc23085510aea)) (q (w 0x9fc0758056801b 0x1b82012c3c10802 0x129422e851b0336 0x142c241404583aa) (w 0x57c0ae804509b2 0x159c13684a1028e 0x15d42a8808b004a 0x922022c57b06b6))) (q (q (w 0xbd40ea8147034a 0x11742ce85670336 0x133c26a8025094a 0xccc186830b09b2) (w 0x1ac02282a9006e 0x4b42a2808b0af6 0x961ad85750aa2 0x32c00a834b08b1)) (q (w 0x10fa00ac5ad0d5a 0x4dc1438395082e 0x101c05682c5002a 0x12ec27d819b0b5a) (w 0x12bc22e85f90b3a 0xccc26c84cf09aa 0x22c01282a7073a 0x1c1a085510aea))))) (q (q (q (q (w 0x1c019800d06b6 0x30c026400d86b6 0x1a1a00ac08b0106 0x22c12080cf0092) (w 0x4e0098566804b 0x15bc04584130076 0xce012856108a2 0x5430e84790081)) (q (w 0xf34009822f0826 0x22c016803706ae 0x1584228856f05f2 0x19da009c033004a) (w 0x1414199832d059a 0x171429b85390b7a 0xc442a280d504ca 0x158401982290026))) (q (q (w 0x22c228856f004a 0x1c2a885750afa 0x1162006c00d06b6 0x99401c40138f1e) (w 0xb8a00ac0eb05c6 0x1004136834f089e 0x542b34025863e 0x60c2bd856f004a)) (q (w 0x147200ac4010816 0x13c411483c3086a 0x161c37b80ad0056 0x11742fc84fb0186) (w 0x136426784d508e2 0x22c1ce83330262 0x169c2b585710c56 0x13ac31c402b83aa)))) (q (q (q (w 0x5ac267857b0aea 0x60c20585670056 0x19a015c401002a 0x15ec02e84eb071e) (w 0x60c015856f0aea 0x154400a84010816 0xd5a00ac00d000e 0xae1e28277077a)) (q (w 0x542be81830af6 0x64a006c007001a 0x159a00ac0f902ae 0x6641af8015004a) (w 0x15bc14b857b01a6 0xafc1c34015800a 0x18ec27883e10f26 0x12d4267815f078e))) (q (q (w 0x5ac25080910a22 0xa9c1ce81d504da 0x3fc26784d2804b 0x942b380df0382) (w 0x15ec00a8575054e 0x141af80070ade 0x340698199052e 0x36182828e800f)) (q (w 0xaec1c787290b7d 0x5fa00ac35506a6 0x1d02012c177060e 0x91c24783cd05fe) (w 0xdc41bc8279072e 0x9040ea8413010a 0xce16080c8805b 0xe0c0ec801701d9)))))) (q (q (q (q (q (w 0xde426184b304f2 0xba41738582802f 0xb1c1c98386806f 0x127c2e240398826) (w 0xbb401b40418e8a 0x143c1758772806f 0xc3428485f90c6a 0xe4c3a08040808b)) (q (w 0x8e41ef4041847e 0xe441c98629028a 0x119c2ce858f046e 0x21400d846f095a) (w 0x10a200dc4690922 0x126209862907f6 0xa7414f81c50a81 0x17c021868a809b))) (q (q (w 0x14600380690af2 0x12d410b85f9067d 0xb042ff82d7017a 0x1a42bc80430622) (w 0x151409f805104f6 0x14609d8043800e 0x15bc02bc0870acd 0x144003857900d2)) (q (w 0x166005856e80a3 0x10c00385790276 0x4431f405180a2 0x30406280f700f6) (w 0x5c42cc83830096 0x4ec2b7825d0036 0x104c19582c10482 0x15e42b0857d010a)))) (q (q (q (w 0x1c021805100d2 0x1c04d4011824e 0x9ec02640118022 0x31c3c4401b888a) (w 0x6c02c4043873e 0x1a416080430ace 0x9f200dc0070af2 0x1514026851304ae)) (q (w 0x4ac094856f0b4e 0x1c03485610036 0xb401d40118022 0x6e2098241010a) (w 0x12d421585e5002d 0x159c0198529091e 0xe441c981e70036 0xcac16082410826))) (q (q (w 0x1a42bc85610afa 0x1712008c0070022 0x176200bc59d0416 0x8fc0ae85190a46) (w 0xdcc1b68425045e 0x1d841d5859307da 0xb0418b81d5018e 0x9641c4803e8037)) (q (w 0x442b7857d0b52 0x15dc02a856a805b 0x15e40008011005a 0x2c02b402d800e) (w 0x15f40038579005a 0x15e2016c00700d2 0x59c103403b800e 0x84a01fc5f10012))))) (q (q (q (q (w 0xfc0e88029014e 0xc2430a40298be2 0x104c3b983d7068e 0xcac1c983910582) (w 0xfe28784b50a52 0xc34020837b0855 0x104c00b8529007e 0xcac1c983910582)) (q (w 0x1514188803e8083 0x1042b380290066 0xc9c008810d0ade 0x122014c02d0076) (w 0xe441c980330a52 0x44086823b0ace 0xb40148237064e 0x15e419580070af2))) (q (q (w 0x1c0344011800e 0x6c2b340118022 0x15d42bd808b036e 0x1c0778363005a) (w 0x140a00dc03b0022 0x6c3b385750112 0x1a401680110076 0xc2c0524007800e)) (q (w 0x11a008c3d707b2 0x43c034401b800e 0x92c0d9804e8053 0x100c0ee8113006a) (w 0xb600383c1029e 0x16a41298263081d 0xb42b380870ade 0xa40a783c102b2)))) (q (q (q (w 0x1c2be810f0af2 0xee0038476805b 0x181a01fc0070669 0x6540174041841e) (w 0xbe0b3817702f6 0x10e1d882b307a9 0x1f2427383ef0d2e 0xb420f814f0782)) (q (w 0x13440214047800e 0x1c016841f0766 0x12608785788087 0x90c0c881c50061) (w 0x1bc05980428063 0x1c1e0814f0036 0x9425686328037 0x2cc079818708de))) (q (w 0x107c063804300f2 0xa41148049005a 0x11c0a782630036 0x159c00383c10506) (w 0x37 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8322211925),(1,1253463),(2,1581209),(3,53),(5,139100502548545),(6,65289927034717352935948320),(7,55531176370198),(8,13577290076493110059066),(9,115455035503619218621169703),(10,74356907868128915443654754),(11,1860055371419795511),(12,10134659209),(13,125908377059393),(14,27650031681),(15,8560320698774942154901),(16,139102516387892),(19,128103373414452),(21,8389435484),(23,1044939029681045639),(24,8560158548844170240052),(25,227061433081943),(26,104465886642228),(27,55531914633293),(28,68726255444047),(29,117110941712541),(30,96768164659209),(31,14295531667),(32,215422725435855409591183736854),(34,24092794957),(35,15369699541),(39,74357498046830842310082724),(41,1265562078530748436),(49,121510263644316),(52,1753112),(55,85772108046369),(57,4612176960270029504558),(58,1107991623890296884),(59,968358592548855860),(64,1139516820543406132),(73,1657520382720884781),(76,84122639949876),(77,1753241),(78,86321663205428),(80,117107988783156),(82,3320765255824458596401),(84,103364361756724),(85,118209782014004),(87,3431499767861364768796),(90,117107988668468),(91,7047507517102942773384),(109,70126147101300737210228788),(110,90170222338100),(112,9076766462650870865972),(114,118209782145156),(115,68724174864422),(125,9113736533434378256436),(126,6491064339237608266386073052192774),(133,139101174456467),(137,125906699345972),(164,11611185204),(166,11074052148),(167,15369281588),(169,95118292983860),(170,8449478081103512387636),(172,1044961021926613044),(199,454915243773452326),(200,106115557081140),(202,12819341489),(216,309512213530320780489774170141),(220,1031424930250530868),(231,122060556394709),(237,124826092322162295106363431),(238,12282388532),(239,12550823988),(243,391859900852183065),(244,1031441424602669108),(251,391851654179504153),(253,1878069770868924468),(254,103366039732276),(255,138001326964788),(257,103365100077108),(263,15237402456538739040278),(275,125906363514932),(278,19647295278696244109811718),(292,4538250364688819142700),(293,139100905914420),(295,4501298320949949734937),(296,106115556941876),(297,139101174472756),(303,139100905775156),(305,70126147123832480853164084),(312,25636069431),(315,208915598712924),(318,12953575596),(319,12819292332),(329,67074370494502),(331,15369691289),(341,1477236207812550661),(347,563005484463005721),(356,47832447000583),(360,228705666981956),(361,9076766458802043297844),(367,224306412503116),(368,1860105407789449278),(378,210014908719159),(380,68726255485013),(398,188022327025683),(402,139103053660317),(404,37783433354946641343520793),(405,770135),(420,227055460081686),(448,17531453733450004876681225),(453,67077457707070),(464,27716468774),(465,67076987740207),(468,6491064339237608266384423516291078),(478,209464213676113),(485,103366039478324),(506,59380406452272),(525,118208037281844),(544,17181450397),(549,27716534334),(554,224851335888900),(561,1878056575655247892),(569,27716763686),(573,84628017399257081986621460),(576,227057338949687),(582,104465886789684),(585,103366375022644),(597,19647332235236435579535368),(600,1107986125593821247),(604,103366375276596),(607,1107986123714625588),(611,1107986125392363572),(612,4612109404625479065625),(619,126037453125510951858634804),(621,9445872513898734166068),(623,1031422181739896884),(625,3514711),(631,117110606028852),(646,19647258425742142872952854),(648,486444290798002238),(656,17181630677),(659,1139540462862303411),(705,486444291670540356),(711,3416445),(716,68726255304769),(718,3383679),(734,3416405),(738,25636610110),(743,12953534641),(754,208915598712892),(764,3383655),(794,3514697),(801,68726255444033),(807,1860038327513047062),(819,954848893111279751),(820,15571017881),(821,972861642219069576),(829,12544348966810663755796),(833,12282331286),(835,4612068869479717904409),(838,47834259046422),(848,27918090278),(854,24025800742),(864,17181769911),(865,14020088513049668231213),(870,1616826354777866278),(871,1878047779361161236),(872,120960709206164),(894,139102651064513),(902,195720318328868),(917,122060220833927),(919,11806208975238779346969),(928,3320765255824324354092),(946,24025776215),(972,24025980966),(978,14020088513048594620445),(991,12282159236),(996,16510656728),(997,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2652809,get4 s2652809 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2652809 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x56400480310add 0xf04023803f04c6 0x6e00d8007029e 0x44c01f802f0011) (w 0x1c0ee81e9029e 0x56c25840258782 0x6e012801a8053 0x1c00d80db0405)) (q (w 0x96003814f0782 0x111a016c0010af1 0xc6003825104be 0x54a01fc00703f9) (w 0x1c1014043800e 0x1260038098808f 0x2d2025c0070141 0x1c0ee404d800e))) (q (q (w 0x15600381de80a3 0x97a02bc00704a5 0x1c25c4059800e 0x176003848c80b7) (w 0x124a02fc007097d 0x1c0c84061800e 0x19e003824a80cb 0x106a035c007098d)) (q (w 0x1c26b406d800e 0x1ee00383ca80e3 0x1da03ec00709b5 0x1c26f4077800e) (w 0x20e00381b880ff 0x82042c00701f5 0x1c2774021800e 0x226003809c810f)))) (q (q (q (w 0x7ea045c00704a1 0x1c0aa408d800e 0x246003814e811f 0x20201ac0070069) (w 0x1c0ff4081800e 0x25e003814c812b 0xb4a04cc0070291 0x1c06e409d800e)) (q (w 0x9e0038026813f 0x89a050c0070225 0x1c05440a3800e 0x2a600380aa814f) (w 0x38203ac00700e9 0xa5c2a84007800e 0xf8436784a88157 0xed4127872f0546))) (q (q (w 0x16421885610f96 0x941e084090452 0x6c2ba826d0802 0x2b604880ab01de) (w 0x2b42b780570049 0x11cc29440ad8afa 0x5dc21583e502b6 0x158414a83770d0e)) (q (w 0x10241148031088e 0x24420080250782 0x6c2ba841f0156 0x1f22012c0ad0826) (w 0x24400d8363010a 0x96012809b0782 0xc6253846701f9 0xa4c1f186cd0f31))))) (q (q (q (q (w 0x112c00983a0810b 0x942b340138b3a 0x26e075805c804b 0x244041809f0011) (w 0x2240044083804a 0x94051805100fe 0x58c033844680ff 0x2261e086c1009e)) (q (w 0x163c33d83e10f49 0x144044409f8b7a 0x101414180a10122 0x6405b4089804a) (w 0x1440b1806b0432 0x9405180a10122 0x9405080670806 0x11403980108157))) (q (q (w 0xe4c1c8826f04d2 0xe6c07383bf0a1e 0xb04019832b02b6 0x100c1e0804f003e) (w 0x6c2b980ab0aee 0x28c050809100a2 0xb2008c089004a 0x1a82016c0110112)) (q (w 0x172019c55f013e 0x1a3407380bd04ca 0xe6c01983170582 0x13c03f815b003e) (w 0xb420183c1005e 0x14400d80890022 0x28c03c80a10122 0x1d42b74011804a)))) (q (q (q (w 0x4401280a1080a 0x5d400c808e803f 0x15ac03281c502c6 0x28c05080910036) (w 0x156a00cc011004a 0x20c03f854d03ce 0xf0403a802f0ada 0x4400f80190806)) (q (w 0x9404880a10452 0x8a40a0805a8023 0x12c02680088033 0x1014054805f0037) (w 0x57c07e401f81d6 0x21425384670376 0x3613682e1001a 0x11c11280990311))) (q (q (w 0x29c004804900ee 0x24021827e804b 0x144075806d0436 0x13404b8046805b) (w 0x2e2004c0870012 0x154085808100f6 0xb2017c057000a 0x1a0a016c4010152)) (q (w 0x16c03080990f7e 0xdcc05283f48067 0xa9c15f826906da 0x14842ba851105f2) (w 0x15f422383c50b32 0x442bd85790ade 0x73c21980088087 0x14da024c5210e56)))))) (q (q (q (q (q (w 0x10fc03c814108c6 0x149c2088095007e 0x364335404b8872 0x134170801c809b) (w 0x9200ec26d01b2 0x2a4003809d00ce 0x19a4013801d0ace 0xbd2003c40106be)) (q (w 0xbdc29b82710492 0x12c1b5832500e2 0xf0c1e383c902ba 0xa9c1368511010a) (w 0xb402c85750ace 0x76008857b0042 0x193c0af815d0061 0x341c780bd031e))) (q (q (w 0x7c1ad80490ace 0x1bc2b085510af6 0x442b78007003a 0x12ac20c8380801b) (w 0x7e136824f0a1a 0x1c402984a901f9 0x7c114804b06d6 0xf0c1e4815f02ba)) (q (w 0xa9c1368511010a 0x3c404b803c803f 0x2f40728467032a 0x58c03580130432) (w 0xcc02880670342 0x7c2b385110792 0x1bc00685750f96 0x1c2a8801d0ac2)))) (q (q (q (w 0x15e4200857b0ade 0x26a009c0110086 0x7c2b3801304ca 0x1bc00685750f96) (w 0x1c2a8801d0ac2 0x10c2bc857b0ade 0x3a400d40078022 0xc7c1ad86d1002a)) (q (w 0x1d042b3400d8802 0xb42e283bd0d86 0x14dc168858307ea 0x234153836d0ac2) (w 0xdac0068575056e 0xf14209802b006e 0x15ec2be8551073a 0x360088007000a))) (q (q (w 0x1f41ac80630595 0x11c1fb83fd0cce 0x46408d8099007e 0x173c14d82a104fa) (w 0x10040028441005e 0x3437e844500ae 0x11ea002c579000e 0xb24233815d045a)) (q (w 0xb0410781f70082 0xd04034826d018e 0xe001806f0ac2 0xa003c00b0acd) (w 0x1c002857d0042 0x1152001c0050afa 0x138c16f82ab063a 0x142402280230c6a))))) (q (q (q (q (w 0xb0400483930722 0x15bc02b832b0eca 0x15ec2be839d0006 0x44002834100d2) (w 0xea405782768007 0x14a423383910716 0x132413682c9094e 0xe41e283270902)) (q (w 0x141a08069018e 0xc2bd84130746 0xd0c0ed40078022 0x5c1a486ad0b8a) (w 0xc20985f90b3a 0x1a4063857b073a 0x2600880050682 0xec2b083710361))) (q (q (w 0x1c3404980370282 0x13d428782770bca 0x1c2b780090a52 0xe41e284130746) (w 0x15ec1ce8003000a 0xa42e240078022 0xc2fc859d0d5a 0x159c20180510af6)) (q (w 0x1c32004c011000e 0x14a427a85e50032 0xf1400385670012 0xe008857b0006) (w 0xd0403480c7001d 0x1400185750af6 0x190c2b740078022 0x1400185750002)))) (q (w 0xd2004c0110af6 0x1c2b3806104f6 0xca42b080090116 0x418b8413078a) (w 0x15ec03480030aea 0x880050682 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h20 h28 h36 h44 h48 h51 h56 h58 h59 h63 h64 h79 h92 h100 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u84 := (R (R (R Z4025 u20 20) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u124 := (R (R (R Z4138 u48 48) u60 60) u112 112)
  have good : Claims4 f s2652809 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1338 u92 92) u122 122),(R u124 (R u121 Z3028 121) 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z469,(R u79 Z1596 79),Z3519,Z469⟩,⟨(R Z616 u92 92),(R Z1983 u55 55),Z3784,(R Z616 u92 92)⟩,⟨(R u21 Z1044 21),(R Z2355 u48 48),(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),Z3166,(R u65 Z71 65)⟩,⟨Z495,(R Z1658 u92 92),Z3577,Z495⟩,⟨(R u79 Z772 79),(R u121 Z2100 121),Z3854,(R u79 Z772 79)⟩,⟨Z1129,Z2541,Z1129,Z1129⟩⟩,⟨⟨(R u36 Z156 36),Z1519,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u36 Z156 36)⟩,⟨Z516,(R u51 (R u36 Z1773 36) 51),Z3663,Z516⟩,⟨Z883,Z2170,Z3895,Z883⟩,⟨(R u56 Z1202 56),(R u124 (R u84 Z2688 84) 124),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z359,Z1546,Z3351,Z359⟩,⟨(R u79 Z550 79),(R u101 Z1889 101),Z3721,(R u79 Z550 79)⟩,⟨(R (R Z957 u17 17) u20 20),(R u124 Z2265 124),(R (R Z3952 u48 48) u112 112),(R (R Z957 u17 17) u20 20)⟩,⟨(R u121 Z1271 121),(R u57 Z2924 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1355,(R u124 (R (R Z3100 u92 92) u122 122) 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z474,(R (R Z1628 u28 28) u64 64),Z3540,Z474⟩,⟨(R u79 Z648 79),(R u101 Z1997 101),Z3791,(R u79 Z648 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2374,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z102 1),Z1500,(R (R Z3180 u58 58) u64 64),(R u1 Z102 1)⟩,⟨Z499,(R u36 Z1727 36),Z3615,Z499⟩,⟨Z788,Z2124,Z3873,Z788⟩,⟨(R u21 Z1141 21),(R (R Z2565 u52 52) u58 58),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨(R u84 Z173 84),Z1532,Z3317,(R u84 Z173 84)⟩,⟨Z528,(R u51 Z1785 51),Z3670,Z528⟩,⟨(R u84 Z920 84),(R (R Z2193 u44 44) u59 59),Z3923,(R u84 Z920 84)⟩,⟨Z1216,(R u56 Z2766 56),Z1216,Z1216⟩⟩,⟨⟨Z405,(R u63 Z1557 63),Z3433,Z405⟩,⟨(R u79 Z556 79),(R u37 Z1910 37),Z3746,(R u79 Z556 79)⟩,⟨(R (R Z988 u81 81) u115 115),Z2325,Z4057,(R (R Z988 u81 81) u115 115)⟩,⟨Z1288,(R u57 Z2928 57),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1365 u28 28) u59 59),Z3105,(R u1 Z38 1)⟩,⟨Z479,(R (R Z1632 u28 28) u64 64),Z3564,Z479⟩,⟨Z719,(R u56 (R u36 Z2030 36) 56),Z3827,Z719⟩,⟨(R u21 Z1080 21),(R u63 Z2394 63),(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1510,Z3199,(R u65 Z117 65)⟩,⟨Z503,(R Z1737 u33 33),Z3620,Z503⟩,⟨(R u79 Z804 79),(R Z2142 u58 58),Z3879,(R u79 Z804 79)⟩,⟨(R u85 Z1157 85),(R Z2589 u122 122),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u84 Z184 84),Z1538,Z3322,(R u84 Z184 84)⟩,⟨Z541,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3708,Z541⟩,⟨(R u84 Z925 84),Z2218,(R (R Z3931 u48 48) u112 112),(R u84 Z925 84)⟩,⟨(R u84 Z1225 84),Z2796,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u65 Z437 65),(R u63 Z1566 63),Z3439,(R u65 Z437 65)⟩,⟨(R Z587 u44 44),(R u101 Z1935 101),Z3756,(R Z587 u44 44)⟩,⟨(R u84 Z1027 84),Z2339,Z4071,(R u84 Z1027 84)⟩,⟨(R Z1309 u28 28),(R u121 Z2937 121),(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1389 u92 92),(R u63 (R u57 Z3118 57) 63),(R u65 Z63 65)⟩,⟨Z488,(R Z1653 u92 92),Z3570,Z488⟩,⟨(R u79 Z756 79),(R u57 Z2070 57),Z3831,(R u79 Z756 79)⟩,⟨(R u85 Z1107 85),(R u79 Z2426 79),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1514,(R Z3209 u122 122),(R u65 Z130 65)⟩,⟨Z507,(R (R Z1761 u97 97) u100 100),Z3654,Z507⟩,⟨(R u79 Z809 79),(R Z2166 u122 122),Z3883,(R u79 Z809 79)⟩,⟨Z1182,(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z1182,Z1182⟩⟩,⟨⟨(R u79 Z331 79),Z1542,Z3333,(R u79 Z331 79)⟩,⟨(R u79 Z545 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3715,(R u79 Z545 79)⟩,⟨Z929,Z2222,Z3945,Z929⟩,⟨(R u57 Z1245 57),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z459,Z1584,Z3491,Z459⟩,⟨Z600,(R u37 Z1959 37),Z3778,Z600⟩,⟨(R u84 Z1038 84),Z2349,(R (R Z4124 u48 48) u112 112),(R u84 Z1038 84)⟩,⟨(R Z1313 u58 58),(R u121 Z2942 121),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1340 u92 92) u122 122),(R u124 (R u121 Z3029 121) 124),(R u65 Z19 65)⟩,⟨Z470,Z1606,Z3521,Z470⟩,⟨(R Z617 u92 92),(R u101 Z1985 101),Z3786,(R Z617 u92 92)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2362,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z88,(R u85 Z1482 85),Z3167,Z88⟩,⟨Z496,Z1712,Z3578,Z496⟩,⟨(R u79 Z773 79),(R u121 Z2102 121),Z3861,(R u79 Z773 79)⟩,⟨(R u21 Z1130 21),Z2548,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1527,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),(R u36 Z159 36)⟩,⟨Z520,(R u36 Z1774 36),Z3665,Z520⟩,⟨Z901,Z2181,Z3902,Z901⟩,⟨(R Z1203 u20 20),Z2753,(R Z1203 u20 20),(R Z1203 u20 20)⟩⟩,⟨⟨Z370,Z1550,Z3412,Z370⟩,⟨(R u79 Z551 79),(R u101 Z1895 101),Z3722,(R u79 Z551 79)⟩,⟨(R u84 Z967 84),(R (R Z2271 u100 100) u112 112),Z4034,(R u84 Z967 84)⟩,⟨(R u121 Z1274 121),(R u57 Z2925 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨Z35,Z1358,(R u124 (R (R Z3101 u92 92) u122 122) 124),Z35⟩,⟨Z475,(R (R Z1629 u28 28) u64 64),Z3545,Z475⟩,⟨(R u79 Z656 79),(R u56 (R u36 Z2017 36) 56),Z3792,(R u79 Z656 79)⟩,⟨Z1076,Z2375,Z1076,Z1076⟩⟩,⟨⟨(R u1 Z103 1),Z1501,(R (R Z3181 u58 58) u64 64),(R u1 Z103 1)⟩,⟨Z500,(R u36 Z1728 36),Z3616,Z500⟩,⟨Z789,(R (R Z2138 u44 44) u58 58),Z3874,Z789⟩,⟨(R u21 Z1143 21),(R (R Z2567 u52 52) u58 58),(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨(R u84 Z175 84),Z1533,Z3318,(R u84 Z175 84)⟩,⟨Z532,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3680,Z532⟩,⟨(R u84 Z922 84),(R (R Z2194 u44 44) u59 59),Z3924,(R u84 Z922 84)⟩,⟨(R u84 Z1219 84),(R u56 Z2767 56),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨Z406,Z1558,Z3434,Z406⟩,⟨(R u79 Z557 79),(R u37 Z1911 37),Z3747,(R u79 Z557 79)⟩,⟨(R u84 Z1018 84),Z2329,Z4068,(R u84 Z1018 84)⟩,⟨Z1293,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1293,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1381,(R u63 (R u57 Z3106 57) 63),(R u1 Z39 1)⟩,⟨Z480,Z1646,Z3566,Z480⟩,⟨Z720,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3828,Z720⟩,⟨(R u21 Z1081 21),(R u63 Z2399 63),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1511,Z3200,(R u65 Z127 65)⟩,⟨Z504,Z1755,Z3635,Z504⟩,⟨(R u79 Z805 79),(R (R Z2143 u44 44) u58 58),Z3880,(R u79 Z805 79)⟩,⟨(R u85 Z1166 85),(R Z2591 u122 122),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z284,Z1539,Z3325,Z284⟩,⟨Z542,(R (R u36 Z1840 36) u44 44),Z3710,Z542⟩,⟨Z926,Z2219,Z3932,Z926⟩,⟨Z1235,Z2797,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z441 65),(R u63 Z1571 63),Z3454,(R u65 Z441 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1936 101),Z3763,(R (R Z588 u28 28) u44 44)⟩,⟨(R u84 Z1031 84),Z2346,Z4114,(R u84 Z1031 84)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2938 121),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1390 u92 92),(R u121 Z3137 121),(R u65 Z65 65)⟩,⟨Z489,(R Z1654 u92 92),Z3572,Z489⟩,⟨(R u79 Z760 79),(R u57 Z2074 57),Z3832,(R u79 Z760 79)⟩,⟨(R u85 Z1110 85),Z2488,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z139,Z1515,(R Z3210 u122 122),Z139⟩,⟨Z509,Z1765,Z3656,Z509⟩,⟨(R u79 Z811 79),(R Z2167 u122 122),Z3884,(R u79 Z811 79)⟩,⟨(R u56 Z1191 56),(R (R (R u51 Z2618 51) u52 52) u59 59),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u79 Z334 79),Z1543,Z3337,(R u79 Z334 79)⟩,⟨Z546,(R u37 Z1873 37),Z3716,Z546⟩,⟨Z936,(R u124 Z2252 124),Z3946,Z936⟩,⟨(R u57 Z1251 57),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z460,(R u79 Z1585 79),Z3495,Z460⟩,⟨(R Z612 u92 92),(R u37 Z1960 37),Z3780,(R Z612 u92 92)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2351 u48 48),(R (R Z4133 u48 48) u112 112),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2943 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,(R u121 Z3041 121),(R u65 Z21 65)⟩,⟨Z471,Z1608,Z3524,Z471⟩,⟨(R u79 Z645 79),(R u101 Z1988 101),Z3787,(R u79 Z645 79)⟩,⟨(R u85 Z1060 85),Z2365,(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1487 85),Z3178,(R u1 Z90 1)⟩,⟨Z497,(R u36 Z1723 36),Z3579,Z497⟩,⟨(R u79 Z775 79),(R u121 Z2106 121),Z3866,(R u79 Z775 79)⟩,⟨(R u21 Z1131 21),(R (R Z2562 u52 52) u58 58),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R Z162 u20 20),Z1529,(R u124 Z3303 124),(R Z162 u20 20)⟩,⟨Z521,(R u51 (R u36 Z1775 36) 51),Z3666,Z521⟩,⟨Z903,Z2188,(R (R Z3909 u48 48) u112 112),Z903⟩,⟨(R u84 Z1213 84),(R u56 Z2764 56),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z400,Z1553,Z3424,Z400⟩,⟨Z554,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3724,Z554⟩,⟨(R u84 Z968 84),(R u37 Z2278 37),(R (R Z4041 u48 48) u112 112),(R u84 Z968 84)⟩,⟨(R u121 Z1277 121),(R u57 Z2926 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1363 u28 28) u59 59),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u1 Z36 1)⟩,⟨Z477,(R Z1630 u64 64),Z3546,Z477⟩,⟨Z671,(R u56 (R u36 Z2023 36) 56),Z3823,Z671⟩,⟨(R u21 Z1077 21),(R Z2377 u112 112),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1503,(R (R Z3184 u58 58) u64 64),(R u1 Z104 1)⟩,⟨Z501,Z1729,Z3618,Z501⟩,⟨Z794,(R (R Z2140 u44 44) u58 58),Z3875,Z794⟩,⟨(R Z1154 u55 55),Z2586,(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨(R u84 Z179 84),Z1536,Z3319,(R u84 Z179 84)⟩,⟨(R Z533 u15 15),(R u36 Z1819 36),Z3684,(R Z533 u15 15)⟩,⟨(R u84 Z923 84),Z2203,Z3925,(R u84 Z923 84)⟩,⟨(R u84 Z1220 84),(R u56 Z2768 56),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u1 Z408 1),(R u63 Z1560 63),Z3436,(R u1 Z408 1)⟩,⟨Z558,(R u37 Z1913 37),Z3749,Z558⟩,⟨(R u84 Z1022 84),Z2335,Z4069,(R u84 Z1022 84)⟩,⟨Z1296,(R u121 Z2935 121),Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1384,(R u57 Z3112 57),(R u1 Z43 1)⟩,⟨Z481,Z1647,Z3568,Z481⟩,⟨Z721,Z2064,Z3829,Z721⟩,⟨(R u85 Z1104 85),(R (R Z2404 u15 15) u48 48),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1512,(R Z3206 u122 122),(R u65 Z128 65)⟩,⟨Z505,Z1758,Z3652,Z505⟩,⟨(R u79 Z806 79),Z2158,Z3881,(R u79 Z806 79)⟩,⟨(R u85 Z1167 85),(R Z2593 u122 122),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z287,Z1540,Z3327,Z287⟩,⟨(R u79 Z543 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3712,(R u79 Z543 79)⟩,⟨Z927,Z2220,Z3938,Z927⟩,⟨(R u57 Z1239 57),(R (R Z2803 u117 117) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z447 65),Z1580,Z3471,(R u65 Z447 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1937 101),Z3775,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2347,(R (R Z4115 u48 48) u112 112),(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2939 121),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1391 u92 92),(R u121 Z3138 121),(R u65 Z69 65)⟩,⟨Z491,(R Z1655 u92 92),Z3574,Z491⟩,⟨(R u79 Z766 79),(R u57 Z2080 57),Z3833,(R u79 Z766 79)⟩,⟨(R u85 Z1111 85),(R u57 (R u51 Z2490 51) 57),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z141,Z1516,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z141⟩,⟨Z512,(R u36 Z1770 36),Z3658,Z512⟩,⟨Z817,(R Z2168 u122 122),Z3885,Z817⟩,⟨(R u56 Z1192 56),(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u79 Z335 79),Z1544,Z3339,(R u79 Z335 79)⟩,⟨Z547,(R u37 Z1875 37),Z3718,Z547⟩,⟨(R u51 Z954 51),Z2253,Z3950,(R u51 Z954 51)⟩,⟨(R u121 Z1265 121),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z463,(R u79 Z1587 79),Z3501,Z463⟩,⟨(R Z614 u92 92),(R u37 Z1969 37),Z3782,(R Z614 u92 92)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2352 u48 48),(R (R Z4139 u48 48) u112 112),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2944 121),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1352,(R u124 Z3095 124),(R u65 Z25 65)⟩,⟨Z472,Z1609,Z3525,Z472⟩,⟨(R u79 Z647 79),(R u101 Z1995 101),Z3789,(R u79 Z647 79)⟩,⟨(R u85 Z1066 85),Z2373,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1496,(R (R Z3179 u58 58) u64 64),(R u1 Z91 1)⟩,⟨Z498,(R u36 Z1726 36),Z3614,Z498⟩,⟨Z777,Z2117,Z3868,Z777⟩,⟨(R u21 Z1140 21),(R (R Z2563 u52 52) u58 58),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z172,Z1530,(R (R (R Z3314 u112 112) u120 120) u127 127),Z172⟩,⟨Z522,(R u51 Z1782 51),Z3668,Z522⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2191 u44 44) u59 59),Z3918,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1214 84),(R u56 Z2765 56),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨Z404,Z1554,Z3432,Z404⟩,⟨(R u79 Z555 79),(R u37 Z1907 37),Z3742,(R u79 Z555 79)⟩,⟨(R u84 Z970 84),(R u37 Z2287 37),(R (R Z4056 u48 48) u112 112),(R u84 Z970 84)⟩,⟨(R u121 Z1280 121),(R u57 Z2927 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1364 u28 28) u59 59),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u1 Z37 1)⟩,⟨Z478,(R (R Z1631 u28 28) u64 64),Z3563,Z478⟩,⟨Z697,(R u36 Z2024 36),Z3826,Z697⟩,⟨(R u21 Z1078 21),Z2382,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1507,Z3198,(R u65 Z116 65)⟩,⟨Z502,Z1732,Z3619,Z502⟩,⟨(R (R Z799 u15 15) u48 48),(R (R Z2141 u44 44) u58 58),Z3876,(R (R Z799 u15 15) u48 48)⟩,⟨(R u85 Z1156 85),(R Z2588 u122 122),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u84 Z181 84),Z1537,Z3321,(R u84 Z181 84)⟩,⟨(R u79 Z539 79),(R u36 Z1822 36),Z3707,(R u79 Z539 79)⟩,⟨(R u84 Z924 84),Z2217,Z3929,(R u84 Z924 84)⟩,⟨Z1222,Z2771,Z1222,Z1222⟩⟩,⟨⟨(R u65 Z434 65),(R u63 Z1562 63),Z3437,(R u65 Z434 65)⟩,⟨Z565,(R u101 Z1934 101),Z3752,Z565⟩,⟨(R u84 Z1025 84),Z2336,(R (R Z4070 u48 48) u112 112),(R u84 Z1025 84)⟩,⟨Z1305,(R u121 Z2936 121),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1388 u92 92),(R u63 (R u57 Z3117 57) 63),(R u1 Z45 1)⟩,⟨Z486,Z1648,Z3569,Z486⟩,⟨Z723,(R u57 Z2067 57),Z3830,Z723⟩,⟨(R u85 Z1106 85),(R u79 Z2421 79),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1513,(R Z3207 u122 122),(R u65 Z129 65)⟩,⟨Z506,(R (R Z1760 u97 97) u100 100),Z3653,Z506⟩,⟨(R u79 Z808 79),(R Z2164 u122 122),Z3882,(R u79 Z808 79)⟩,⟨(R u85 Z1169 85),(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z288,Z1541,Z3328,Z288⟩,⟨(R u79 Z544 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3713,(R u79 Z544 79)⟩,⟨Z928,Z2221,Z3944,Z928⟩,⟨(R u57 Z1242 57),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z455,(R u79 Z1582 79),Z3488,Z455⟩,⟨(R (R Z591 u28 28) u44 44),Z1958,Z3776,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2348,Z4122,(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2941 121),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1392 u92 92),Z3158,(R u65 Z70 65)⟩,⟨Z492,(R Z1657 u92 92),Z3575,Z492⟩,⟨(R u79 Z771 79),(R u121 Z2093 121),Z3835,(R u79 Z771 79)⟩,⟨Z1128,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z1128,Z1128⟩⟩,⟨⟨(R u36 Z150 36),Z1518,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),(R u36 Z150 36)⟩,⟨Z515,(R u51 (R u36 Z1771 36) 51),Z3661,Z515⟩,⟨(R Z829 u112 112),(R Z2169 u122 122),Z3886,(R Z829 u112 112)⟩,⟨(R u56 Z1197 56),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u79 Z343 79),Z1545,Z3341,(R u79 Z343 79)⟩,⟨Z548,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3719,Z548⟩,⟨(R u51 Z956 51),(R u124 Z2259 124),Z3951,(R u51 Z956 51)⟩,⟨(R u121 Z1268 121),(R u57 Z2923 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z466,(R u79 Z1591 79),Z3517,Z466⟩,⟨(R Z615 u92 92),(R u37 Z1971 37),Z3783,(R Z615 u92 92)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z2353 u48 48),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R u121 Z2945 121) u122 122),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
