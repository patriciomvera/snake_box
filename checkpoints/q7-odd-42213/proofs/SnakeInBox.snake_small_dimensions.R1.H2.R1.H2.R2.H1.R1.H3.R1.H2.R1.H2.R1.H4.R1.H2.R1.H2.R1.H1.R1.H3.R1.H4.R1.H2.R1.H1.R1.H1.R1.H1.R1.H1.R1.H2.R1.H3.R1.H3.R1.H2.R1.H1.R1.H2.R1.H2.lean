import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2695858 : Store4 := (node (node (node (node (node (lf 286727) (lf 169328347856916) (lf 1008927827197329612) (lf 3162411)) (node (lf 7674638256168252833928) (lf 680003) (lf 1892455) (lf 3457383)) (node (lf 122606352326799) (lf 15906480325) (lf 132507192058031) (lf 1597475)) (node (lf 1532077) (lf 119311307530437) (lf 208915598770268) (lf 126458065109076))) (node (node (lf 4630585349) (lf 12819308695) (lf 6375989279) (lf 3408193)) (node (lf 434197) (lf 125907840311429) (lf 16175145191) (lf 3391859)) (node (lf 1859747) (lf 16040730831) (lf 141303419363505) (lf 1925283)) (node (lf 11611185293) (lf 119311441748167) (lf 210014103650366) (lf 131956428636256))) (node (node (lf 2617434119) (lf 12819341499) (lf 193520556802128) (lf 3359055)) (node (lf 2080563207) (lf 5436399685) (lf 1941613) (lf 3473791)) (node (lf 6641602578041397330052) (lf 7583965201) (lf 1666398938913718322) (lf 16912810108)) (node (lf 11745419407) (lf 6376104027) (lf 3350935) (lf 11745419407))) (node (node (lf 92918464454789) (lf 4228243487) (lf 6913040483) (lf 3408225)) (node (lf 153933104447496) (lf 1695939) (lf 132507057627309) (lf 10603749406)) (node (lf 128104447402149) (lf 6107619411) (lf 140753059381432) (lf 15033172035)) (node (lf 132503030833297) (lf 68725987057749) (lf 3522841) (lf 132503030833297)))) (node (node (node (lf 1204357) (lf 103915996995733) (lf 1826911) (lf 3326251)) (node (lf 14161191059) (lf 1728707) (lf 1612349146650951718) (lf 3309933)) (node (lf 8191210140077751713934) (lf 8707854109071898083468) (lf 1076488969238724782) (lf 14228414548)) (node (lf 1925295) (lf 119311307415701) (lf 139105067180221) (lf 138552693194836))) (node (node (lf 13221568645) (lf 12819161239) (lf 123710025162959) (lf 3522881)) (node (lf 5704687637) (lf 1026937276495052932) (lf 132506789388457) (lf 3219847)) (node (lf 10773132750418740527108) (lf 16040845519) (lf 9445818464107210014928) (lf 16912769148)) (node (lf 3288719399) (lf 122609976631495) (lf 141304224686305) (lf 15772450916))) (node (node (lf 11208302727) (lf 12550824091) (lf 123709890961617) (lf 3473749)) (node (lf 10671546515) (lf 180324605132808) (lf 68727060930637) (lf 11275468816)) (node (lf 1368103) (lf 132505178595473) (lf 1859795) (lf 117659824472116)) (node (lf 16040452239) (lf 16846151899) (lf 3514795) (lf 16040452239))) (node (node (lf 9887797121270329483268) (lf 12819325087) (lf 1876069) (lf 3514795)) (node (lf 2080595987) (lf 1925339) (lf 8855504637150434525356) (lf 123155906297886)) (node (lf 128105521225897) (lf 14295916691) (lf 8389615675) (lf 15436636262)) (node (lf 1466419) (lf 8389402717) (lf 3490077) (lf 1466419)))) (node (node (node (lf 1335431) (lf 846777897163571364) (lf 6510338135) (lf 3375413)) (node (lf 7748434236364146507923) (lf 6778626117) (lf 131407143297191) (lf 3342703)) (node (lf 1335331) (lf 5436465167) (lf 1657386792662171728) (lf 15033720928)) (node (lf 1417261) (lf 990909030104334484) (lf 1153060609606910172) (lf 14362173526))) (node (node (lf 13221666949) (lf 104465954029718) (lf 122609976598687) (lf 3424585)) (node (lf 117110136283283) (lf 6912925767) (lf 893035) (lf 3441021)) (node (lf 125905692598437) (lf 6510223439) (lf 9445818464106941382832) (lf 14228455508)) (node (lf 3154436111) (lf 999917878962077846) (lf 3187075) (lf 15772467302))) (node (node (lf 13355901063) (lf 139100905971885) (lf 141302345441441) (lf 3408215)) (node (lf 118208171532423) (lf 876621) (lf 110016382146554406048989228) (lf 117657408552976)) (node (lf 11342766215) (lf 132506252353681) (lf 17248887001) (lf 12080472116)) (node (lf 7583703085) (lf 1810525) (lf 3326223) (lf 7583703085))) (node (node (lf 113810124972175) (lf 21475344432) (lf 1603340847750348836) (lf 3391845)) (node (lf 156132396138508) (lf 6241787981) (lf 62129856897103) (lf 15771877406)) (node (lf 8560118005452542083208) (lf 8043744303020015894674) (lf 16980598971) (lf 1925315)) (node (lf 12550840499) (lf 8389369933) (lf 3178789) (lf 12550840499)))) (node (node (node (lf 873787397950718084) (lf 846777897163456660) (lf 6376087639) (lf 3506485)) (node (lf 5704425491) (lf 55531042086981) (lf 1071984270166769830) (lf 3457393)) (node (lf 811043) (lf 7449731087) (lf 1657386792527724592) (lf 15436374118)) (node (lf 11879686309) (lf 1540282755446358086) (lf 1153060608667254972) (lf 125359358771296))) (node (node (lf 2617319431) (lf 1515689) (lf 1585320401457348688) (lf 3195211)) (node (lf 116560313360516) (lf 127008023109831) (lf 1941739) (lf 3359103)) (node (lf 99517413499013) (lf 7583965261) (lf 1007667) (lf 15436415078)) (node (lf 11879702695) (lf 15101272279) (lf 3260675) (lf 16108052592))) (node (node (lf 73735) (lf 138551150149804) (lf 9445746397716005126304) (lf 3539287)) (node (lf 1543675913) (lf 1695949) (lf 132507057823949) (lf 10603487262)) (node (lf 15503515783) (lf 1728595) (lf 17181769944) (lf 14227767363)) (node (lf 132503030849705) (lf 68725718605909) (lf 3408153) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 2621488) (lf 1062977070778040484) (lf 3539301)) (node (lf 10551960982613777399822) (lf 14832771277) (lf 7449927759) (lf 1376419)) (node (lf 385059) (lf 1531274456545771540) (lf 1711436586065690716) (lf 16913031292)) (node (lf 1482805) (lf 123709890928845) (lf 3211559) (lf 1482805))))) (node (node (node (node (lf 286739) (lf 1387137825643986964) (lf 1135030266232520916) (lf 3195179)) (node (lf 1812127763) (lf 811075) (lf 1612349146651181126) (lf 3506535)) (node (lf 105014032031887) (lf 13758931085) (lf 132507191861423) (lf 1335363)) (node (lf 1925293) (lf 119311307530389) (lf 141304224768237) (lf 14227955796))) (node (node (lf 9463472261) (lf 12416508055) (lf 105784551419033653416149022) (lf 3440961)) (node (lf 696341) (lf 125908377182341) (lf 132506789404841) (lf 3252619)) (node (lf 1351717) (lf 14966972615) (lf 132507057856721) (lf 16107044899)) (node (lf 15906218149) (lf 119311441748119) (lf 1720442135247568958) (lf 138553498501216))) (node (node (lf 4764917767) (lf 12685107355) (lf 123710025212121) (lf 3375445)) (node (lf 5838725143) (lf 5436399625) (lf 68727060930661) (lf 3506559)) (node (lf 8412526040113757855906) (lf 62128917192721) (lf 2056419) (lf 12080144436)) (node (lf 16040452263) (lf 6241869851) (lf 3416479) (lf 16040452263))) (node (node (lf 79174032212100) (lf 516143) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 18790662152) (lf 1794255) (lf 139104127590605) (lf 13087522846)) (node (lf 101716705222823) (lf 5839151123) (lf 2056315) (lf 15033983072)) (node (lf 132503030800529) (lf 6510321749) (lf 3293467) (lf 132503030800529)))) (node (node (node (lf 1335429) (lf 103916265447589) (lf 53332690034775) (lf 3522863)) (node (lf 10403111059) (lf 1859779) (lf 13208364209366475784230) (lf 3342701)) (node (lf 123705863954577) (lf 1695823) (lf 1974385) (lf 14362001443)) (node (lf 1532067) (lf 990910679573217476) (lf 139105067049149) (lf 123159664394326))) (node (node (lf 11074117765) (lf 104465954128038) (lf 123710025162911) (lf 3547567)) (node (lf 3556941829) (lf 1630279) (lf 15638241449) (lf 3375485)) (node (lf 10773348923200854310916) (lf 14966972559) (lf 9445818464107210014896) (lf 12080971828)) (node (lf 4228259887) (lf 999917878962176198) (lf 17248952545) (lf 131956697071716))) (node (node (lf 13355786375) (lf 16845856923) (lf 123709890961569) (lf 3490133)) (node (lf 118208171532435) (lf 180325276237832) (lf 68727060930605) (lf 98965710602256)) (node (lf 1324083581831888902) (lf 132506252353741) (lf 1859763) (lf 123157382692916)) (node (lf 1450033) (lf 14698569883) (lf 3547567) (lf 1450033))) (node (node (lf 112161729912964) (lf 12819226783) (lf 1603340847750594628) (lf 3539297)) (node (lf 10404369013426501148690) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 125354929586206)) (node (lf 6789194545579406164104) (lf 14698602707) (lf 1007707) (lf 876611)) (node (lf 3959857203) (lf 68725718556749) (lf 3522845) (lf 3959857203)))) (node (node (node (lf 1597575) (lf 846777897163571348) (lf 53332690001951) (lf 3391797)) (node (lf 1220629) (lf 6778691653) (lf 1071984270166999238) (lf 3375473)) (node (lf 303139) (lf 6375989319) (lf 1657386792662171696) (lf 15301640227)) (node (lf 3288703013) (lf 990910679573102740) (lf 1153060609606910140) (lf 15772336214))) (node (node (lf 13221798021) (lf 104465551376534) (lf 1008928926708908190) (lf 3457353)) (node (lf 117110136283269) (lf 5839052807) (lf 909419) (lf 3473789)) (node (lf 99517145063557) (lf 7583965263) (lf 9445818463007429755056) (lf 14362673238)) (node (lf 7449468967) (lf 999917328870719638) (lf 3195139) (lf 131956831289446))) (node (node (lf 13356032135) (lf 103916332548268) (lf 9445746397716005191888) (lf 3424599)) (node (lf 14429708439) (lf 876623) (lf 110016824881924623630434348) (lf 123154966773776)) (node (lf 15503532199) (lf 1080987069898670284) (lf 17248886969) (lf 15772057652)) (node (lf 7583703057) (lf 53332555817045) (lf 3227927) (lf 7583703057))) (node (node (lf 927837191354310790) (lf 2621502) (lf 130307766132933) (lf 3424613)) (node (lf 156136825372692) (lf 7315497029) (lf 62129856897071) (lf 131951999451166)) (node (lf 8560118009301034123400) (lf 1744981) (lf 16846119099) (lf 16107044931)) (node (lf 12148170899) (lf 123709890978005) (lf 3227941) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 12416606375) (lf 6376087583) (lf 3522869)) (node (lf 3556941843) (lf 55531042021381) (lf 132506789404901) (lf 3482023)) (node (lf 1351843) (lf 100949364644900102929432590) (lf 141303419363565) (lf 876579)) (node (lf 12685025453) (lf 1540282755446358038) (lf 210014909087838) (lf 126458870415456))) (node (node (lf 4764803079) (lf 12416622761) (lf 193520556818524) (lf 3244363)) (node (lf 1237015) (lf 127008023044231) (lf 1958123) (lf 3383707)) (node (lf 125906229502117) (lf 62128917192781) (lf 811091) (lf 1376363)) (node (lf 12819243183) (lf 15101272277) (lf 3293443) (lf 16912449643))) (node (node (lf 73733) (lf 1564735) (lf 9445746397715736690848) (lf 3211615)) (node (lf 153933104447496) (lf 1679555) (lf 132507057823917) (lf 10940039198)) (node (lf 8486285992611741450374) (lf 5839167571) (lf 17181769912) (lf 14228676692)) (node (lf 132503030849681) (lf 6241869909) (lf 3424537) (lf 132503030849681))) (node (node (lf 7674638247921714299016) (lf 1597507) (lf 1044961022799544484) (lf 3359079)) (node (lf 10551960982613777367054) (lf 15906513101) (lf 7449927727) (lf 12080021539)) (node (lf 10994736881380318609442) (lf 1531270608053633044) (lf 208915598884972) (lf 117661971955796)) (node (lf 29140480991253) (lf 139103322218709) (lf 3227943) (lf 29140480991253))))) (node (node (node (node (lf 9518817198302440767492) (lf 169328347742228) (lf 1135030266232520908) (lf 3244331)) (node (lf 10134659219) (lf 1614019) (lf 1612349146651181094) (lf 3539303)) (node (lf 8191075032088930599054) (lf 15906611405) (lf 131407143362735) (lf 1597603)) (node (lf 1433763) (lf 121510599237829) (lf 141304224768221) (lf 15772319828))) (node (node (lf 10000343173) (lf 12819259559) (lf 123710025195735) (lf 3473729)) (node (lf 3556941829) (lf 954875284410613892) (lf 15638257833) (lf 3449251)) (node (lf 55528894341157) (lf 16040714439) (lf 132507057856689) (lf 16107462768)) (node (lf 15906349229) (lf 122610110881991) (lf 17249050865) (lf 126459138850916))) (node (node (lf 4765048839) (lf 16845873339) (lf 141302345490653) (lf 3391829)) (node (lf 5838659591) (lf 180325276237892) (lf 62129722662989) (lf 3539327)) (node (lf 8412490009117514285188) (lf 132506252353743) (lf 2056403) (lf 13087703092)) (node (lf 12819226767) (lf 14967087323) (lf 3449251) (lf 12819226767))) (node (node (lf 92368171745412) (lf 516127) (lf 15504023779) (lf 3473761)) (node (lf 18790645768) (lf 1925327) (lf 139104127590573) (lf 116558836432926)) (node (lf 128104984289447) (lf 14430150867) (lf 1024123) (lf 15302418532)) (node (lf 797232803100295312) (lf 68725987057741) (lf 3391773) (lf 797232803100295312)))) (node (node (node (lf 1597573) (lf 103916265447573) (lf 6510338139) (lf 3178801)) (node (lf 14161207443) (lf 1613893) (lf 128108608413863) (lf 3211631)) (node (lf 10805821584) (lf 5436465223) (lf 62129856946257) (lf 14362632278)) (node (lf 1925307) (lf 990910679573217428) (lf 141304224653533) (lf 125358687682646))) (node (node (lf 13221601413) (lf 104465954128022) (lf 123710025097375) (lf 3375433)) (node (lf 5704687637) (lf 5839118407) (lf 16175145129) (lf 3391869)) (node (lf 99517413531813) (lf 16040714383) (lf 8892402629997261095088) (lf 1376323)) (node (lf 7449485359) (lf 999917878962176150) (lf 141304157569248) (lf 138553766936676))) (node (node (lf 13355835527) (lf 9224227824150620029082) (lf 141302345474209) (lf 3539285)) (node (lf 14429642899) (lf 180325276221448) (lf 68726792429645) (lf 13087408144)) (node (lf 1324114368157466630) (lf 123709085556881) (lf 1728691) (lf 125356405981236)) (node (lf 7583703087) (lf 16846119067) (lf 3383707) (lf 7583703087))) (node (node (lf 9961593105863934074886) (lf 105015844126878) (lf 1603340847750594596) (lf 3309923)) (node (lf 102265185853586) (lf 1679437) (lf 1957999) (lf 126454441230366)) (node (lf 8560118009301034123428) (lf 14430134419) (lf 1007675) (lf 1925187)) (node (lf 3557187603) (lf 6241820749) (lf 3359007) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 828761849185206420) (lf 6510338127) (lf 3424565)) (node (lf 172051) (lf 5704818693) (lf 1071984270166999206) (lf 3408241)) (node (lf 319523) (lf 7449731143) (lf 13577312605488510795824) (lf 15302156388)) (node (lf 7315267629) (lf 1761367) (lf 1153060609606779068) (lf 131955757547606))) (node (node (lf 1105927) (lf 12416622761) (lf 1843297) (lf 3490121)) (node (lf 98966046916740) (lf 6912794631) (lf 876643) (lf 3506557)) (node (lf 125906229469349) (lf 62128917192783) (lf 1007715) (lf 15033761888)) (node (lf 7449600047) (lf 123709622509781) (lf 3227907) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 138551150198964) (lf 8302034753247350751392) (lf 3473751)) (node (lf 14429642887) (lf 876635) (lf 110016824868412175078228012) (lf 15771762704)) (node (lf 127004935774343) (lf 1080978823360118928) (lf 17248755897) (lf 131953475846196)) (node (lf 11216124826914795126800) (lf 68725987057755) (lf 3277079) (lf 11216124826914795126800))) (node (node (lf 44533509398543) (lf 21475344432) (lf 128108474179749) (lf 3457381)) (node (lf 156136825323532) (lf 7315628109) (lf 7584211023) (lf 138549069316126)) (node (lf 8560118009301034107016) (lf 51132995510293) (lf 1135045110511911098) (lf 16107724912)) (node (lf 1532083) (lf 139103322218715) (lf 3309861) (lf 1532083)))) (node (node (node (lf 872488965) (lf 12416606359) (lf 6376054863) (lf 3350935)) (node (lf 46732801122323) (lf 125908377247941) (lf 15638257893) (lf 3506545)) (node (lf 1368227) (lf 14027448519) (lf 132507192107217) (lf 1925155)) (node (lf 15906250925) (lf 1540278906820018198) (lf 210014909087806) (lf 15033262176))) (node (node (lf 1543626759) (lf 1531963) (lf 1585320401457348688) (lf 3293515)) (node (lf 2080563219) (lf 963883583311200390) (lf 1925347) (lf 3408255)) (node (lf 125905692565637) (lf 7584096337) (lf 811059) (lf 1925288)) (node (lf 16040468655) (lf 123159866687700) (lf 3318163) (lf 16913358972))) (node (node (lf 139273) (lf 4228341791) (lf 9445746396616225063072) (lf 3318163)) (node (lf 153933104447496) (lf 1794253) (lf 139104396091597) (lf 11275583518)) (node (lf 97318121824421) (lf 6107603027) (lf 17181638840) (lf 14362001475)) (node (lf 97318390276241) (lf 8389369947) (lf 3473689) (lf 97318390276241))) (node (node (lf 7674638256168252850316) (lf 565315) (lf 1062975421309026468) (lf 3408231)) (node (lf 88521357615255) (lf 14027432077) (lf 110620845065368920025317422) (lf 12080930868)) (node (lf 1433773) (lf 12544200348022960848916) (lf 208915598884956) (lf 123159530176596)) (node (lf 1387137825643986964) (lf 139103322218701) (lf 3309863) (lf 1387137825643986964))))) (node (node (node (node (lf 1106053) (lf 103915996995749) (lf 1135030266232471756) (lf 3309867)) (node (lf 10403094675) (lf 1630403) (lf 1612345298024710182) (lf 3178861)) (node (lf 8191210140627843072142) (lf 15906480269) (lf 1080995317913600174) (lf 14227767331)) (node (lf 1532079) (lf 121510599237781) (lf 141304224768189) (lf 131955623329876))) (node (node (lf 11074084997) (lf 12013854871) (lf 123710025195679) (lf 3506497)) (node (lf 5704425477) (lf 1026932878448541828) (lf 16175145189) (lf 3187075)) (node (lf 55528894275589) (lf 13893165199) (lf 141303419347121) (lf 16912449571)) (node (lf 1433647) (lf 119311441649815) (lf 17249050849) (lf 15301697636))) (node (node (lf 10134560903) (lf 16845889723) (lf 123710025113761) (lf 3424597)) (node (lf 10256777031044682629126) (lf 1477224662940811272) (lf 62129722662957) (lf 10939924496)) (node (lf 8412526040113556504708) (lf 123709085573265) (lf 2056371) (lf 116560312827956)) (node (lf 16040583343) (lf 14832853147) (lf 3482023) (lf 16040583343))) (node (node (lf 1155085) (lf 4228243487) (lf 8634112179769926238370) (lf 3490145)) (node (lf 1269787) (lf 1794243) (lf 139104127393965) (lf 117658348077086)) (node (lf 101716168335497) (lf 14698586323) (lf 8389615707) (lf 15435874371)) (node (lf 1080961229026328744) (lf 6510321741) (lf 3440925) (lf 1080961229026328744)))) (node (node (node (lf 1204359) (lf 101716973625493) (lf 53332690001999) (lf 3309873)) (node (lf 14161240211) (lf 5704884293) (lf 127008828350631) (lf 3285391)) (node (lf 15033704606) (lf 7449747535) (lf 62129856946225) (lf 15033172003)) (node (lf 1053944579064430754) (lf 972894631594852500) (lf 141304224522429) (lf 126458199326806))) (node (node (lf 11074183301) (lf 101167016493206) (lf 122610245099679) (lf 3408201)) (node (lf 46732801122309) (lf 6912860231) (lf 1080992019110461608) (lf 3416479)) (node (lf 95119098552453) (lf 1712209) (lf 9445818464107209818288) (lf 1597608)) (node (lf 4228243495) (lf 972895731106496662) (lf 3162371) (lf 15435915366))) (node (node (lf 11208417415) (lf 139100906021045) (lf 123709622460577) (lf 3359063)) (node (lf 10671546503) (lf 647245) (lf 68726792429613) (lf 116557896908816)) (node (lf 11745435815) (lf 132505178579089) (lf 137454121795762) (lf 126455917625396)) (node (lf 3288702993) (lf 9224371956933029675162) (lf 3293453) (lf 3288702993))) (node (node (lf 87420906365063) (lf 21475344432) (lf 1603336999258325028) (lf 3375461)) (node (lf 6241345557) (lf 5436448837) (lf 7584211047) (lf 10604077086)) (node (lf 8560081976655523119240) (lf 14698569875) (lf 16980599003) (lf 1597547)) (node (lf 1482931) (lf 8389369941) (lf 3522847) (lf 1482931)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 6510338079) (lf 3473717)) (node (lf 3556941843) (lf 6778560517) (lf 1044962122311188646) (lf 3441009)) (node (lf 417827) (lf 5302181903) (lf 1657386792661942320) (lf 15435874339)) (node (lf 7315234853) (lf 52232641372183) (lf 1139548160517701820) (lf 138552827412566))) (node (node (lf 1543577607) (lf 1515701) (lf 53332690051153) (lf 3162443)) (node (lf 116558232961156) (lf 56630687948871) (lf 1007723) (lf 3539325)) (node (lf 125905424130181) (lf 6510223437) (lf 1007699) (lf 15302197348)) (node (lf 91277957943850287122137102) (lf 14564384981) (lf 3252619) (lf 16107044971))) (node (node (lf 1122313) (lf 138551150198956) (lf 9445746397716005191840) (lf 3490135)) (node (lf 963857191810515078) (lf 12175328519692063703106) (lf 139104396091621) (lf 138548129792016)) (node (lf 15503581351) (lf 1080987069898670224) (lf 15638143161) (lf 138550545711156)) (node (lf 97318524493969) (lf 6510321755) (lf 3375385) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 21475344432) (lf 1062977070778040516) (lf 3506533)) (node (lf 10551960982613777399830) (lf 14027432133) (lf 7584210991) (lf 1376291)) (node (lf 385069) (lf 1531274456545771588) (lf 2072701) (lf 16912449603)) (node (lf 1466515) (lf 139103053766869) (lf 3326245) (lf 1466515)))) (node (node (node (lf 2483101701) (lf 12819308711) (lf 6376054815) (lf 3375425)) (node (lf 172037) (lf 117111747289221) (lf 128108608659625) (lf 3539313)) (node (lf 1466531) (lf 14966989007) (lf 132507192107185) (lf 1335403)) (node (lf 12684992677) (lf 1540282755446259734) (lf 210014908956734) (lf 15772418144))) (node (node (lf 2617368583) (lf 4228341787) (lf 193520556818512) (lf 3342667)) (node (lf 5838659603) (lf 1035941177349128326) (lf 2056427) (lf 3441023)) (node (lf 125906229436549) (lf 6510223377) (lf 679987) (lf 16107503728)) (node (lf 12819226791) (lf 1794139) (lf 3326211) (lf 138554572243056))) (node (node (lf 92918464454791) (lf 516155) (lf 1859683) (lf 3375457)) (node (lf 18790662164) (lf 1925325) (lf 139104396091565) (lf 98966650126366)) (node (lf 101716168335525) (lf 5704933395) (lf 15571026104) (lf 14362894422)) (node (lf 132503030833321) (lf 53332555767885) (lf 3490073) (lf 132503030833321))) (node (node (lf 7674638256168252850312) (lf 581699) (lf 1062977070777794724) (lf 3424615)) (node (lf 105014166282395) (lf 14832738501) (lf 132507192058063) (lf 548899)) (node (lf 1417379) (lf 1531274456545656852) (lf 1711436586065690716) (lf 125358553464916)) (node (lf 169328347856932) (lf 139103053717709) (lf 3326247) (lf 169328347856932))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x198a3e0c2b10731 0x8b23e1c5db0d4a 0x15942cf47c583de 0x1f261ad839a8f8f) (w 0x19242bc853706ed 0x19d42e285c70d62 0x130c14984710ce6 0x1f2e29b859e8b8f)) (q (w 0x1a543e6c6af0ce1 0x1f4628c84710f9f 0x175c2e6864f073d 0xe7a3eac0e30fa7) (w 0x2a410047d78826 0x1f6e35d864e8fb3 0x19843eec6af0d59 0x10ec3f0c5790fbf))) (q (q (w 0x1f9626683e50fc7 0x16723f3c54b0929 0xc415347e989de 0x16441c5838d09ae) (w 0x3b23f5c3670ade 0x1f6c2eb4087810e 0xe6a3f7c39b0fdb 0x15141c647f18a7e)) (q (w 0xd6c1bc47f38b22 0x1fde35d86b88feb 0x15f42cf87f98d56 0x1a523fdc565083e) (w 0x14442bc87fd8fba 0x200605082008fff 0x30c3eb48038a7e 0x173435c85a08faf)))) (q (q (q (w 0x1d5c26b874c900b 0x118424148078eaa 0x198435785e49013 0x9bc402861e8bcb) (w 0x193c35d8642900b 0x185435285e69017 0x7f60fe80f5101b 0x18e2407c6af0c41)) (q (w 0x1aec32f48118d52 0x10fc40ac6b91027 0x20663528614902f 0x206e340869b0ca9) (w 0x191240ec53b08dd 0x2086330881f8d5e 0x199a409c8130c9d 0x209631388238cd2))) (q (q (w 0x10f2413c80f0c25 0x166a414c6c31046 0x1a94323482b8aca 0x3d41be85e7105b) (w 0x20c621583ac905f 0xe64419c5370b35 0x170c3308440906b 0x205c2cf48378c8a)) (q (w 0x20ee35786609073 0x63a41ec5650b39 0x46c09681350f52 0x1560aa8054907f) (w 0x9da0aac6bb0c3d 0x210635c85cd0c3e 0x63a421c6bb0d55 0x104421e4845825a))))) (q (q (q (q (w 0x211e35d8692887b 0x17a2424c4d70b31 0x1abc34a45e98b92 0x181c32e863c9097) (w 0x8ba426c17b05ae 0x7cc109484f82a2 0x2c400c48518162 0xc5c18c883490a7)) (q (w 0x5ec2e08608906b 0x215629e846e8c13 0x174a42bc411087d 0x13bc2d045d38d46) (w 0x216e0cc818e90b3 0x186242ec6af0c25 0x192242fc64b0cd2 0xdec430c6750d36))) (q (q (w 0x54c24c486388de 0x219e0a7823090cb 0xdfa0aac1550d71 0x19a43254837906e) (w 0x21ae11d855a90d3 0x19ea436c54d075d 0x21c6337886f8d76 0x8ba439c56b0b3d)) (q (w 0x14e42cf48758a9a 0x21e62b783ce90ef 0x5ea43dc53f06f5 0x211c35c487d8c0e) (w 0xbaa43fc59d108f 0x117419183c505fe 0x13b42d0488188b6 0x210642087e89107)))) (q (q (q (w 0x1b8e36d86e30031 0x8ba442c3e901e9 0x1ac2443c11d023e 0x1a9435848899032) (w 0x2236444857c9117 0x15f2429c0b310a5 0x17142b2888f8d62 0x224e2b2857c9123)) (q (w 0x1ab244ac61f04e5 0x225e139880f901e 0x7fa44cc5730a9d 0x226e2b283e9111a) (w 0x193c44ec4110731 0x14fc100489f8b9a 0xb5c408868c9143 0x194a346c26309fa))) (q (q (w 0x228e35f86538d4a 0x99413b48a58732 0x22a63528630914f 0x10fc16588ab8cc6) (w 0x22be35185b4915b 0x13aa458c0050c0a 0x22ce23b847b0346 0x22d61278251031d)) (q (w 0x22bc31d48b78426 0x15d2457c2d7000a 0x7dc2a7822d048e 0x22ee12585749173) (w 0xf9445ec7e10871 0x15f245fc5370992 0x230e22088c18fbe 0x22ca422c8450429)))))) (q (q (q (q (q (w 0x7bc10a48c58546 0x227e44f8642918f 0x232632286af0c5d 0x20e2465c8150b3d) (w 0x16fa41cc265082e 0x7cc04845bf8b82 0x233629d846a8b83 0x170c322867106ee)) (q (w 0x9a40cf818e8ce3 0x7bc3e282150426 0x23460fa854e919f 0x63a32bc6690cad) (w 0x197c21d48d383ea 0x23561cc864f0b9a 0x153a46bc5650af1 0x2b41bc48d98ade))) (q (q (w 0x20ec30948db87c6 0x237619e843e9077 0x9ca46fc7df0881 0x238621d8825904a) (w 0x15f2471c8210875 0x209c13948e5912e 0x1102473c201104f 0x138417548e9867a)) (q (w 0xa1c298852b063a 0x2306460843a89c3 0x1f5e37987d70f29 0x676298819d0a51) (w 0x15ea475c3b70ab1 0x23be13c88ed901e 0x15ea478c1530e65 0x1b640bd88f38996)))) (q (q (q (w 0x23d4193810891eb 0x18f412585bd0c0e 0x12cc2a782d70aea 0xd8445f825f04c6) (w 0x1f1c2cd828106b2 0x193c35c86ad0732 0x197c33085cd0b86 0xb8c172830b0646)) (q (w 0xcf415e8839087e 0x15942bb82ab050e 0xfa421d45bd8822 0x153a45fc65f0c0f) (w 0x193c1cc83591176 0xc8c08488bf0b9a 0xa1c15e82e305ca 0x1f5a45dc5770556))) (q (q (w 0x187c29485cd0c9e 0x1f5e47782790982 0x72c45fc5310e7d 0xc9c45d47d78fae) (w 0x16f415e831d0fae 0x104410f82230436 0x14c15582870aca 0x123424888f1091e)) (q (w 0x18d633486348b7b 0x17822dec1530b79 0x1f5e07285e18b96 0x23ac45dc1530e61) (w 0x156a2dec48d0b7a 0xdfa2dec5bd091a 0xa4c1bb48f58526 0x23e605188f491ef))))) (q (q (q (q (w 0xde247dc82d0d61 0x192c47ec57d0a6e 0x18642e285c90d62 0x16d400246158c2a) (w 0x191c1bc464b8b6e 0x804358853f0b8a 0xb1a47fc6150afa 0x392464c37f1192)) (q (w 0x227c1bc49018bb2 0x159447f489f86b6 0x16f4481c0a907c2 0xf361e680908b7b) (w 0x12342ad82370e55 0x23522dec5bd02a6 0x105c37348d58822 0xdac44c49058822))) (q (q (w 0x13640c782eb120f 0x223a484c4b909b6 0x1d32447c6470b8a 0x2a447f490b8526) (w 0x243e1f0872b121b 0x14b2348c6090d21 0x11042bc832f0982 0x171433086b11223)) (q (w 0xf8432286470b86 0x245605d80de9227 0x54c2b28237121d 0x170c356857c921f) (w 0xf842b282770c42 0x1ab43338910922f 0x188431385c30b92 0x245c0e5827307c2)))) (q (q (q (w 0x159421a85770b5a 0x55c469822c8b93 0x12e41d38667823a 0x123423b84db0abe) (w 0x157a488c28d091e 0x244448587c5074e 0x123448685c904b6 0x16b41f085650922)) (q (w 0x1cda2e4c4350aee 0x2422488c1530526 0x4740ab8667044a 0x22e2112c4b909b6) (w 0x6415282dd05be 0x89423b84790066 0xa1c2af83a70742 0x123c2468053023a))) (q (q (w 0x15dc2d683730572 0xcc1544225886a 0x171431882c49173 0x245e22089098cc6) (w 0x24661f0852d065e 0x1f1425f8247031d 0x6640a181ef0a9e 0x24760f782109237)) (q (w 0x247e1f0888f06fd 0x247448f80a90e55 0x91c2a7491f8336 0x4740c7866703ea) (w 0x7bc3a9492182ae 0x248425f854f121a 0xe8448c891b123e 0x123408e82ab074e))))))) (q (q (q (q (q (q (w 0x54c1f0848f0922 0x1594246855f02ae 0x172421a85770b5a 0x91c1364919844a) (w 0x7bc3e288cf0a9e 0x4742af83a702ae 0x1d3248dc48f091a 0x24c339891b08d6)) (q (w 0xdfc2e283590a76 0x15e448986b106ee 0x246425c84c10a4e 0x243c2e48225121a) (w 0x124424684350b5a 0xf842b285bd0aee 0x17143318440844b 0x172c30d45bd8c62))) (q (q (w 0x172e19e88368b93 0x5ea30dc33d1191 0x8dc46348b19162 0x185630a82009193) (w 0x243648680a90a72 0x18140bd490f8e56 0x246629b85789227 0x246e32186ab06f2)) (q (w 0xb5a48fc53508d5 0x203c2c0463b8c76 0x151c1228844901f 0x14dc2be4845897e) (w 0x170c32286ad06ee 0x1a6634d86989247 0xa4c48b49258cca 0x24a639b8927867a)))) (q (q (q (w 0x2342495c2930589 0x6740dc818f0ae2 0x20da496c11d0a62 0x1abc2ec492f87c6) (w 0x67c0a049318c26 0xa9417f85990416 0x18ba499c4770066 0x24de23889358f9a)) (q (w 0x1f42499c4e31265 0x1b2439f81d30686 0x6e4013829300f6 0x63c0a287370382) (w 0x139c26e830705f6 0x12fc091811d0982 0x249c39f41c18ae2 0xf4417c85290e6e))) (q (q (w 0x67c0a143438556 0xd0c2cc81438416 0x12fc17589330382 0xa1c10d854f0ade) (w 0x156c0af8373023a 0x124424685590742 0x1cda0e0c2b9091e 0x198c2e286311256)) (q (w 0x22e4184832f087e 0xd0e1b982ab050e 0x184c322887b0405 0x10fc33087d18b86) (w 0x1cfc395833d0152 0x10241a18477051a 0x88c0c783ad0342 0x123408e8157046e))))) (q (q (q (q (w 0xbac091815f091e 0x15bc2b882870572 0x123c2a784bf0b0a 0x7042d2821b0aaa) (w 0xf4415589288687 0x11dc0a185970e7e 0x15141b680190066 0x14c08e82870686)) (q (w 0x16940af848f091a 0x24dc49541438382 0x1cfc39b833d0526 0x153c1b582eb09c6) (w 0x50c25c84c10b06 0xaac143815f0436 0x169409182b9091e 0xbc10941438382))) (q (q (w 0x22e601380648687 0x4f4499c3e31251 0xf8c051861a926f 0x15bc1758309051a) (w 0x640fb854f0b0a 0xd5c364805d126e 0x10d4155828700ee 0x68c0d081990e7a)) (q (w 0x2e409d89328613 0x3fc048c09106e6 0x640fb822d04da 0x2e60c082ab050e) (w 0x24ac05487d10c5d 0x4e439b89110e56 0x3fe091833d027a 0x8b403981030121)))) (q (q (q (w 0x6405c81f70612 0x1cf40ab892101fe 0x22e42d2811d0556 0x50c2af83a70742) (w 0x123424782b90382 0x84a048c28700a6 0x24439f40b9833e 0x2460a981c10b4a)) (q (w 0x177407fc69b0c65 0x170c322837e8207 0x110423d8661051a 0xcf41f180a31252) (w 0x4f611b891c8273 0x4e20a1c62304ed 0x244247848d0556 0x174364409182a6))) (q (q (w 0x7063e184408273 0x11e2184c2370f89 0xf8c21d435789ca 0x13840cd85988c37) (w 0x1cfc273892d05f2 0x15bc2b882eb031e 0x155410d854f097e 0x1cfa270c11d050e)) (q (w 0x13842ad84e78b4a 0x123c248848d075a 0x1562270c1570572 0xe861d084e789ce) (w 0x139c1d283a709c1 0x54c048848d0742 0xe8640f85d88123 0x13862d885af0009)))))) (q (q (q (q (q (w 0x1d02273c3e306fd 0x246112809102a6 0x227a112c3e306f1 0x153a2d7c3e30556) (w 0x28c2d745b1811a 0x18ce3ed86108b5f 0xc223e8c0bb073d 0x22e605d889f84b6)) (q (w 0x24461bc83a101bd 0xef42af49218176 0x170c35688929253 0x24de35285da9267) (w 0x24ee06f89398c46 0x16bc478493d84ee 0x200c46d40918122 0x23c61de85588b5f))) (q (q (w 0x94a49fc2870579 0x97c3484941834a 0x166c2cf81b509fa 0xaf418e88be89fb) (w 0x12340298395050e 0x197c46e46918922 0x250e02d80e4917f 0x171400285db014a)) (q (w 0x10fc2db86630b6a 0x1cac0bd833d0c0a 0x12cc0c781910dee 0x97c13184bf0ae2) (w 0x1f2c062854f0b36 0xa041ac853706c6 0x193c35c8399073e 0xaac20888bf0b9a)))) (q (q (q (w 0x47410d8237091e 0x1a442dac48d0ab6 0x55c2da45b782ae 0x173430f82788b6b) (w 0xd6444e85c58c9e 0xb9418e873f125a 0xe541558287057a 0x123424781cb00a6)) (q (w 0x16d62da85b70922 0x193c30988030731 0x197c33085cd0b86 0x54c2da45b7887e) (w 0x17361db87328b6b 0x2442da81530e62 0x1f2a2dac48d0ab2 0x1ae444e839f1172))) (q (q (w 0x22ea2edc4110c9e 0x15c07140918122 0x1a461b283ac8c0b 0x12342af82230e66) (w 0x54c2e688b982a6 0x1caa2e6c4090822 0x16de155833d0b6e 0xedc399873f02a6)) (q (w 0x16d404885cd0b4a 0x16dc39f48bb82a6 0xcf4484843e8b6f 0xe2c146873f117f) (w 0x1ccc1d4854f0b0a 0x123c15585b71172 0x16d404885cd0b4a 0x22ec2af821b02a6))))) (q (q (q (q (w 0xfdc17543a9891a 0xd941c7838d05fe 0x16de14382bd076e 0x22da2e6c2370abd) (w 0x176a45bc11d03de 0x104421f865f0d76 0x16dc19e82b90e66 0x214c155873d0e7e)) (q (w 0x54c143811d00a6 0x16d42d280910752 0x16d6151847a8753 0x15e22dbc53f0739) (w 0x3922edc5c30d5a 0x14e42be4853814a 0x184c35688b98402 0x204c21f45c38b86))) (q (q (w 0x40c0714613873e 0x22ee0f4822c9027 0xea60a983a90e81 0x158c496c3e91181) (w 0x86c1d6854f0812 0xedc1b2855f0446 0xea4048848f091a 0x123e05d81068123)) (q (w 0x10ec4a2c4110e65 0xea449982b90cc2 0xda40fb854e928f 0xea41f489469293) (w 0xf541b088d48753 0x251e2b288c091ab 0x25361f4894b8822 0x1caa1d4c1530751)))) (q (q (q (w 0x24415e494f8472 0x24602983a9050e 0xaf635a86191171 0x18521d4c5a50a61) (w 0x209c0ff4615815a 0x22e62b2892c904f 0x153a4a8c4c30af1 0x196a124c24b0492)) (q (w 0x95a125c2d71022 0x61c12b4811833e 0x2341b8495382fa 0x9540c0825892ab) (w 0x96611b855a84ab 0x255e23d830108f1 0x18524acc93b04f1 0x1aec337461587de))) (q (q (w 0x107c132859e92b7 0x23fe1f788fe92bb 0x1fd24afc53d08d9 0x258605683ef111e) (w 0xef24b1c3b70abd 0x21fc28949658572 0x1dc44aa854e90ff 0x1dc625f82e9097a)) (q (w 0x2556158841f073d 0x259e1ce853b0905 0xde24b4c3b90ab9 0x223e2b283ef111e) (w 0xde24b5c4ef0b35 0x256c35c496d87de 0x25be35286be8d73 0x156a4b8c3bb0ab9)))))))) (q (q (q (q (q (q (q (w 0x25d625089738b56 0x25de0be818104d9 0x25e624e8465092d 0x25ee004800701ad) (w 0x15ec445c88b0ce5 0x25fe120825692fb 0x7bc1a1c3430279 0xdac21283aa9303)) (q (w 0x3341b683ae9307 0xa4c40e837a930b 0x261e051888e903b 0x202e3e4880b06f1) (w 0x12142bd88430cf5 0xe7233dc4610986 0x262624488439036 0x6040f881450421))) (q (q (w 0x2636357867c9317 0x263e0288053045d 0xb224c8c3250a0d 0x13ec4264993926a) (w 0xfbc449499589f2 0x26662328494932f 0x121234bc6a50d2d 0x13bc33d499b8292)) (q (w 0x1f3c289467b8aca 0x267e2778482933b 0x15fa4d0c5350905 0x26961be89a391f6) (w 0x11aa339c6a50ce5 0x13042c949a790c2 0x25be4b7867e9353 0x1912340c69b0d01)))) (q (q (q (w 0x26362438645931a 0x26ae1ad890b06f5 0x116a4d6c42b08b5 0x15ea4d7c3450852) (w 0x107c37a49b18986 0x123411749b38f2e 0x2ec117448d875e 0x1a6c33a49b58292)) (q (w 0x1a6e24e855e8ceb 0x85410982411021 0x18c634b86309023 0x1a5e12d80bb0459) (w 0x24c2ca85470425 0x26de1bb837b07a2 0x48c2a389a908e1 0x8aa4d4c2190426))) (q (q (w 0xaac24349b982ae 0x26f645187c89377 0x164a348c3b50d21 0x13bc3c049bf89ae) (w 0xac43ca49c18f0e 0x11bc4ad864e9387 0x11841588293073a 0x216e0dd885a8c9f)) (q (w 0x124adc09312d9 0x56411745bf8b7e 0x271e33e8484938b 0x1fea4e4c24104d9) (w 0xfbc2be47fb84ca 0x273609f82149397 0x8ba4e7c1c30455 0x27460f787c5037e))))) (q (q (q (q (w 0x63a4e9c4ef1009 0xb2a4eac57113a2 0xd0427785170c62 0x275e23084848c63) (w 0x27263e289d11391 0x8c205cc0b90429 0x144a4ecc14904b6 0x153a356c6ad1096)) (q (w 0xfbc3fd484b848a 0x18a631586288ff7 0x118424349db84ea 0x158c2cb49dd8562) (w 0x228c1cd49df8982 0x79a4f0c41f12ba 0x233c4e449e38332 0x27260f7821313a2))) (q (q (w 0x256c32383ef1121 0x13bc15889888c8f 0x256e044854e9123 0x28c4c4c35b111d) (w 0x3c00380b693cb 0x27a6027822a93cf 0x12244f5c96f0b41 0x19fa4f6c2b109de)) (q (w 0xfec1c6467f8d4a 0x27be056896c8d4b 0x2582405c35b1015 0x18ac2f749618aca) (w 0x27c62b2895c8bdf 0x5124f9c2930f59 0x27d608d802b0342 0x14222bac4bf0ae9)))) (q (q (q (w 0xa1c15f45098976 0x119e1458466857f 0xa921b8c28906e1 0xa1415342a5850a) (w 0xaa614282a8854f 0x141a0adc11d02b5 0x12e427445078976 0x13ae25c84ea89d3)) (q (w 0x5020a2c11b0289 0x46c0a341418236 0x216e08d885a828f 0x13524c8c4bb1321) (w 0x12c426944d58962 0x134625884d089a7 0x52a0a6c1150299 0x44c094414b822a))) (q (q (w 0x118e25a84628253 0x2602095c1130255 0x30c4aa4981846e 0x2206142888092ab) (w 0x262a47fc0ad11fd 0xb9c3f5498b8316 0x20d620e88348fd7 0x233a4cac4b31329)) (q (w 0x16ec00248cf93a2 0x16ce2d980048b77 0x5ea002c5b90009 0x180c0bd45b98c02) (w 0x6de30581b682f7 0xb5a300c63705ad 0x18f416b46038c72 0xb5e31f82d68c17)))))) (q (q (q (q (q (w 0x118a18dc6410635 0x1a842a044638cda 0x17b635d85ec8a83 0x150218dc6bb0635) (w 0x19a42ef45418d5e 0x17ae31585ea8bbf 0x16e20dbc62b036d 0x1a9c30045b98d4e)) (q (w 0x16ce35485b28c03 0x180a0bdc6a902f5 0x1a8c2f946038d52 0x17ee35185fa8be7) (w 0x173a002c68f0009 0x19742f145cf8cba 0x16ee32e85ba8bc7 0x1742305c65d0c15))) (q (q (w 0x18742fb45d18c3a 0x17fe30e85fe8bef 0x62170c2e10031 0xa1400c42898512) (w 0x18763808018850b 0x62315c76f0031 0xa1c00c427b84f6 0xa2e1458018850f)) (q (w 0x6216dc2db0031 0x1cbc00c42e785ce 0x18e63b280188c6f 0x6231ec75b0031) (w 0x1dd400c463f8ef2 0x19763af80188c83 0x62334c7690031 0x1d1400c466d8ec6)))) (q (q (q (w 0x6636680188d1f 0xbaa00bc01705d5 0x3417546a18e0a 0x4e00982ea801b) (w 0x119a175c7210d41 0x44430e44678242 0x18ae38f862a8c3b 0xa2a13dc70304f5)) (q (w 0x464231428b8242 0x18de37c863688c7 0x18f231cc7150c71 0x1ca431f463d8e12) (w 0x190639286408c7f 0x19a232ec70d0cb9 0x1c4433646698e32 0x1a3e37e868e8cdb))) (q (q (w 0x8c200cc6c70031 0xb743f546678cce 0x7b40f588b08d43 0x2e401381448d47) (w 0x54c24b46a7842a 0x15c40ef82528d53 0x135c2cc85910a66 0x6942ca46af8952)) (q (w 0xc042a286bb89d2 0xfec3f9838d0726 0x4d40f982148d8f 0x1c06158874e8d9b) (w 0xe7c1b182b30c95 0x13bc3a747038736 0x4cc10a47058eaa 0x1642397c1ef0e43))))) (q (q (q (q (w 0x54c24a46bb8d76 0x185c33a846c8e8b 0x7c401782108eb7 0xd74457475f9316) (w 0xcf4166476386be 0xf8c05188368ecb 0xe861d0837e8ed3 0x16f4166476f81ca)) (q (w 0x1dd6091846e8b7b 0x217440f887b0401 0x1fae1db855c8ef3 0x1d7e0f8875f0425) (w 0xb5a439c40d10e5 0x144219ac3350676 0x15141d7487b898a 0x262e2f0869e9163))) (q (q (w 0x1606380050ba9 0x1756305868909a9 0x103443988150875 0x103421d49f787a6) (w 0xde24fdc3d313f3 0x197c40f87f70f96 0x27e24fec43b0cc2 0xc0c03549f987ae)) (q (w 0x2806059838c93ff 0x267a501c0950b75 0x18a413c4a0588c2 0x28262608510940f) (w 0x44c08c846d0e25 0x2836261846a9417 0x1eea507c3e10881 0x284625884b70af6)))) (q (q (q (w 0x1dfc509c5651361 0x130c46b4a158f12 0x286602b80da942f 0x286e0d581ad0b39) (w 0x12c4300868709a5 0x19c250ec1950c03 0x121a50fc4cd0532 0x6a44eb40438086)) (q (w 0x1040214a21835a 0x288e230846a8087 0x192a512c3310c75 0x166a04ac63b012a) (w 0x11aa513c4b70966 0x11840214a2985ea 0x28b626085909457 0x105421f830f0b35))) (q (q (w 0x28c6267857a945f 0x15ea519c25f04e5 0xcc4165491f923e 0x28de0198284946b) (w 0x160251cc33f0599 0x177c06f4a3b832a 0x28de08d8a36947b 0x31a51fc0d30465)) (q (w 0x12d423540c78ba6 0x15b42ce45d38962 0x182c34484d09483 0x14040ab84949487) (w 0x34009865c948b 0xb32523c793002e 0x9ca455c43f1156 0xd741bb4a498c52))))))) (q (q (q (q (q (q (w 0x24dc31182729497 0x24e649c80e4949b 0xb22527c0a313f9 0x222c2354a51852e) (w 0x295615583b094a7 0xa9a52bc9e702b5 0x29661c6838f05fe 0x101252dc0090162)) (q (w 0x225c449440585c6 0x297652680e4912f 0x51252fc4170de9 0x298611b891d1302) (w 0x28da531c417128d 0x341534a658026 0x23961f488e494cf 0x9ca4ddc9bb0765))) (q (q (w 0x103430548ed91da 0x15944724a69882a 0x1054206863a94d7 0x293e1f18a4e94db) (w 0xe32537c7f70b39 0x10ea538c365076e 0x46c1084a7387c2 0x1f0c21f4a75823e)) (q (w 0xfa43ff4a7781ca 0xcf427785650986 0xf84261867094f3 0x29ae1328a6a8ce3) (w 0x203e265880f04f1 0x119a0a1c9370285 0x9945274467897a 0x20864108378949f)))) (q (q (q (w 0xa22420c5651081 0x9ac4dc4a7b86da 0x28e602e8a389373 0x9da53ec05901c5) (w 0xc041534a219442 0xc3c186848294ff 0x9fc13e82c49503 0x1fc011807c9507)) (q (w 0x73e0e78278950b 0xdfa094c1970251 0xa1a543c29b014e 0xfe41f98085001a) (w 0x2a26028838b071e 0xdc2545c2470ae9 0xb742014a8d811a 0xfa43f14403880e))) (q (q (w 0x2a3e19f843e880f 0x1f403f802300d5 0x1f605d82308047 0x1ffe27785650ffd) (w 0x19ea548c5a70ab9 0x159443f4a938292 0x16a42c8487f8986 0x2a5e1fd8392952b)) (q (w 0x144254cc4d70b21 0x14ec4d24a9b8d32 0x24641be49a58a6a 0x19dc33a88690d66) (w 0x21a41be491988d6 0x15fc23585370cee 0xac4318457f934a 0x19de15888ac8c63))))) (q (q (q (q (w 0x197c54ec7db0735 0x2a861f48740953f 0x56a54fca9f0875 0x2a8e02981c30922) (w 0x8ba552c5a50ab9 0xc8c15f4aa78122 0xdb41d78aa9875a 0x13c415784829557)) (q (w 0x99420b8858955b 0x145c4928440955f 0x251e4a289469563 0x51246fc8df0b01) (w 0x8aa0a2c2150172 0x4ec23c4ab38fce 0x24424a4ab589b6 0x119423c4ab78926))) (q (q (w 0x2aee253855a9573 0x2af624e846508ed 0x18da4e7c1c7139d 0xeba55fc0c9019e) (w 0x2c431b4ac186ca 0x5644bc4ac38166 0x7bc4f48308958b 0x2b1e2d28aba93d3)) (q (w 0x20e432f85371539 0x13c0ad4839887e 0x2140278636953b 0x10ea564c22d0456) (w 0x119455b48cb9196 0x12742ad4acb893a 0x2b3e27a859a959b 0x16fa568c1970c01)))) (q (q (q (w 0xb5c38180bf018a 0x20d418d4ad38c76 0x1fdc3ed84f5055a 0x20d640d84828637) (w 0x130454d4ad5873e 0x28362308a0c9537 0x121a2f9c5f30c75 0x2ec0a4839f1036)) (q (w 0x144256bc22d0456 0x211e277896b108e 0x2b66230829310c5 0x18c256dc0e701e5) (w 0x21bc4b3463180ba 0x6e40ad49678fb6 0x2b761fd85988373 0x224256fc9a706f5))) (q (q (w 0x3545604ae186b6 0x2b96230846c95c7 0x102c54fc361153d 0x1f7c2c04ae787aa) (w 0x16061f284c911d2 0x153a3efca3b04f1 0x28f430c4a3b88ca 0xc41c64a3d8402)) (q (w 0xe8406f4ae98716 0x2bae05183e30743 0x139a576c0a101bd 0x13b456544e78146) (w 0x2bc6208861a95df 0x1162579c85f0401 0x50257ac5a906a2 0x2b41bd4af78346)))))) (q (q (q (q (q (w 0x116a57cc27d0502 0x1fb406f4afb868e 0xeb419183ae95fb 0x2c061db83ac95ff) (w 0x2036100880d01e5 0x20c235cc6b908d5 0xeec35248318772 0xe3417f838e9607)) (q (w 0x2c1e2508558960b 0xeb2584c49d0ab1 0xedc585c3ab00a2 0x16ac2ac4b0d86ca) (w 0xa9423d4b0f8772 0x11ac3e785109623 0xa0c13f899e8f9f 0x2c4e1058478933f))) (q (q (w 0x2d258ac40908a5 0x156258bc007001e 0x11ce3f98a9708e6 0x2c6626b84dd054d) (w 0x227258dc05d01c5 0x21e258ec28104fe 0x2bcc1bd4879884a 0x18ce3198200963f)) (q (w 0xbec1c585450b21 0xd0428b4b2185ee 0x12942af4b2383a6 0x1a0c31a8a82964b) (w 0x13bc141827f0906 0x159447f4a838ece 0x2c9e40b85a091ff 0xeb2594c2bf0755)))) (q (q (q (w 0x2bdc23b4b2b86d6 0x54c0b84af788f6 0x11ac1e88a2c965b 0x2cbe0fd8540945b) (w 0xe2a598c5a50ab5 0x54c1174b3387f6 0x9fc2098398966b 0x128459844138502)) (q (w 0x6860d08140966f 0x231a59cc2350425 0x18f259dc235026a 0x1e14009800d002e) (w 0xeb415d8a7a967b 0x1bc02a4a7b8762 0x6f428340558576 0xf8c47188da80df))) (q (q (w 0xbd41e082d691c7 0x2cfe1dd85588783 0x2d061f085650fc5 0x67c5a1c0330281) (w 0x150c23c8b4588ee 0x169426b88490b22 0x121c0d9814a968f 0x11943544b498906)) (q (w 0x27405785be9697 0x2be1f08922813b 0x21e61fa836b10f1 0x248e017802502d5) (w 0x5ba351c6a30401 0x5be030812f03ba 0x7fa5a5c49f1695 0x27225a6c113022e))))) (q (q (q (q (w 0x27c25a7c71d0222 0x4cc37b4b518fee 0x1c2c06a80cd0c3a 0xd6c3274b539192) (w 0x277440d839e8c9f 0x96c56b481b8562 0x1c5c39182b113da 0x46408a84a5095a)) (q (w 0x24c05d8b4e95af 0x1bda5a7c0e501c6 0x2b5e11b81ef15ae 0x1c9a5a7c237169d) (w 0x8aa5aac4111172 0x96c38b8b5782a6 0x197c3fb859f12d6 0x1bdc391833d087e))) (q (q (w 0x8dc0f78ad71662 0x2cd438b4b598822 0x1f6c1cd87c10176 0x1c8c19e843f0cbe) (w 0x2d6459886f70a6e 0x104411b81ef15ae 0x22d44c04ad796aa 0x8ac064814f0c3a)) (q (w 0x96c36c830913d2 0xe6c29b87cb12ba 0x1c7408887db0fee 0x18725aac23703de) (w 0x22d44c08213010a 0xc244f4822b029e 0x8dc0f7871d0222 0x4d42608a0a96b3)))) (q (q (q (w 0x44445a82110b2e 0x1d413a4b5b8e3a 0x1b6407d807580da 0x17442f78b5b04d6) (w 0xc3c1cd82d70cb2 0x16843e588730ac6 0x1bfc0bc80010b3e 0x96c11b81ef0e36)) (q (w 0xbc4337861f16b2 0x197c21d83d1087e 0x1d25aac41116aa 0xc441e182d70ba2) (w 0x421f843b05e2 0x3dc38d86ff02f2 0x18a42f7882301f6 0x1d620b86c50d86))) (q (q (w 0x1c5a0bcc9230e5d 0x107c38983119036 0x5cc38584ab094a 0x2ec08a804701aa) (w 0x454252831096b7 0x1c3c03a8b548623 0x8dc188855b0b4e 0x1c2c3898075883e)) (q (w 0x187406680850d9a 0x2ec11b817916b6 0x6fc0dd86d90dee 0x96c11b89d104d6) (w 0x9b403a875e82f3 0x1b6405d871304b6 0x187406a870b019e 0x8dc0f78213010a))))))))) (q (q (q (q (q (q (q (q (w 0x1c740bc88b51302 0x91c4ad40758222 0x54c0c7861d08ce 0x1c74088812d02a2) (w 0x8bc37b81bf83de 0x8444c0821300ea 0x44438e8179116a 0x2a4203ac23703de)) (q (w 0x4d437b426d8776 0x5e445a821100ea 0x8dc0f7871d0222 0x1d45ac86f680eb) (w 0x5e652680de80eb 0x1c9c1398b510c3d 0x96c06786d900ea 0x354385823713d2))) (q (q (w 0x1b360cd89228623 0x12b438985c70e45 0x23f236cc1130956 0x37c2ec881f0fba) (w 0x1874059870707de 0x1c9c04980850622 0x1bda188c0bb00ea 0x222c505475f9676)) (q (w 0x1d7c38984c31362 0x1c9c2d587230aca 0x129437b475f80ea 0xac4421848691fb) (w 0x1c1c1ad88fd0e2e 0x9644b489710e16 0x8dc08c81150ebe 0xef41ca8b528ebf)))) (q (q (q (w 0x2ec188875f06e6 0x1c2a421c2370aba 0x210c38387eb15ae 0xc4411b875f0e1e) (w 0x23f438b48438176 0x1bdc25685ac91fb 0x24dc02b8b4e9247 0x9cc42d862302e6)) (q (w 0x1c74115825b0482 0x16c249bc23703de 0x54c30e884508ce 0x4cc49b804f029e) (w 0x248c08886f71676 0x2324109875f1086 0x8dc03a80bb0622 0x2794385431183de))) (q (q (w 0x21bc4dd45b18772 0x224c4fe86ab0812 0x16c43878ad70e16 0x1c1c1f786d90abe) (w 0x46408a80b10112 0x2044049825b0e4e 0x54c38b80750612 0x8dc0f78311045e)) (q (w 0x5d41f786d88b63 0x187405980250e0e 0x8bc39381510b62 0x66c03a81ef1022) (w 0xc24120818f033e 0x8dc18889d10222 0x6fa03ac6f70e3a 0x84411786f7026a))))) (q (q (q (q (w 0x7bc03a82131302 0xc44184823713a2 0x454158848680eb 0xa4c23741118232) (w 0xc460598720837f 0x6fa2d8c0d5109d 0x180230ec1190226 0x96c13946d993f2)) (q (w 0x4cc01281708e3b 0x1d7e0ab89988e43 0x852419c8330735 0x17c02a48438a9a) (w 0x213e196850680ab 0xa92491c9eb0909 0x10442cd49378602 0x2d3437d495b8aca))) (q (q (w 0x266642e897180ea 0x12544ddc325127d 0x282c261872293d7 0x27f625584ad0e26) (w 0x2aca505c2390ded 0x9cc276815304b6 0x25d4387895b0dee 0x188408887170942)) (q (w 0x282c4cc86bd0cfa 0xcf43308856949b 0x26642af83bb0e1e 0x293439187071416) (w 0x215c08888fc90af 0x187242bc9990cfa 0x45c30a48fd90e2 0x185642b80750df6)))) (q (q (q (w 0x7fa42bc2390abd 0x187438949998b92 0x1c4c47e81108c3b 0x44625284ab0e2e) (w 0x23f637b82390ab6 0xe54526c3bd10ad 0x169c37b811106e6 0x44647e86150e4e)) (q (w 0x1c1c47ec5a7167d 0x44630a87270222 0x156a559c3851579 0x17244b84a0b9416) (w 0xcf421f866b15af 0x282c20885a50e46 0x44438786150e4e 0x27744cc86848223))) (q (q (w 0x12ac25287130e2e 0x1bec0898117022a 0x44637b811100ea 0x9ca08bc31f08b9) (w 0x2b5c35b461584ca 0x1c9c1f085650afa 0x12b4587870f0b4a 0x156a4ccc1110e16)) (q (w 0x12b44cc8a0b8472 0x12b442b49998dee 0x1c1c1db86f715af 0x2666088870b1332) (w 0x44438583b710ad 0x23a43874b4d8dee 0xa341c58b3307a2 0x208c4fe846f0e4e)))))) (q (q (q (q (q (w 0x121433e86830f9a 0x1294389871709de 0x45437b8b4d0956 0x266439181190226) (w 0x44438583b706ca 0x45642b86f68227 0x44c38384ab0c39 0x105c0638a6c8233)) (q (w 0x23a406f843f07be 0xee438780a9067a 0x1bfc0018001022a 0x1c2c03a86fb0e36) (w 0x1c1c4cc87230222 0x186441185df0226 0x185c33a86f70232 0xcc152400192e2))) (q (q (w 0x1d614184628007 0x2c02063c23713d1 0x8d4397411186ca 0x45617c8b208227) (w 0xf0202ac0d100a9 0xfdc35041198962 0xf061f58a1e8507 0x1752231c00f1555)) (q (w 0xb6420245d58962 0x185e0e8880e880b 0x20e218dc41d0635 0xda452d461d8822) (w 0x1bde2538b468d43 0xb5a18dc3330635 0x280a1e9c3d307be 0x299237dc001013e)))) (q (q (q (w 0x2cbc1bd46ff802e 0x80e09382028e0f 0x78626f81e10a65 0xf441bc885f0409) (w 0x19144ee470b8b22 0x1c4e18085988e1f 0xa38bc2370ab9 0x1c8e23c871b85fe)) (q (w 0x23dc1bd809d07a5 0x2fc1ce409d8002 0x282a1b1c2b106c6 0x1fb43e44727895a) (w 0x12ac0b6472f81be 0xcc23a82a68fdb 0xcf426188de901f 0x237e15884829073))) (q (q (w 0x9442cc497188c2 0x10424444df89be 0x1d415984ef073a 0xc6c16b860b0b7e) (w 0x443787db0a76 0xe601c814a8083 0xe6405f82b7115d 0xe7203ac0010f92)) (q (w 0x131423548af8562 0x115a4ccc53b0522 0x6cc28b4117822e 0x14dc56749e98352) (w 0x280e1da8b3293fb 0x144428b81950ba9 0x205e40b896a943f 0xec252dc1ef1671))))) (q (q (q (q (w 0x166a027c04f00a6 0x20ca532c56b0832 0x2132555c0c3083e 0x2b3e0008419083a) (w 0x1f62580c9db0d6d 0xbc421d4b2183d6 0x16942ac42f1887e 0x13f600084fc965f)) (q (w 0x13824cac0011329 0x42d944e18002 0x1d8e00087628b67 0x192a2dfc0010b7d) (w 0x42dd464b8002 0x21f6000887c8b77 0x244a304c0010c11 0x42dc49138002))) (q (q (w 0x5ee000817a8b73 0x12381c0010e05 0x442640058002 0x2560008094909b) (w 0x1a8a569c00115a5 0x34c41840018002 0x2ce625588568d47 0x2d1e3c485a50f0d)) (q (w 0x239a5a6c5a50e4d 0x2d3e132841710ee 0x3dc07c803d0b7d 0xb5c05580ef0136) (w 0x10ec21f82f1061e 0x208c30f85ed0966 0xf44538403d8c4e 0x2be421d875d0eb2)))) (q (q (q (w 0x1f6c40f88230826 0x187c3108627007a 0x21cc5a7809304e6 0xf620b82650b42) (w 0x8ba04dc4a510ad 0x127c24a40ab8fce 0x1b5a077c46502a6 0x142429640f9867e)) (q (w 0x104e52486c4861f 0x248a01ec265007a 0x1efa24fc46109de 0x17ec0a545ed8e4e) (w 0x10742d048739226 0x2d461dc8a90969f 0x19b25a9c33d0a2d 0x1e7c00b800d0026))) (q (q (w 0x2d662df82d696ab 0x2d6e19882ad0589 0x2d761b680cd0759 0x100217fc2ff0e25) (w 0x1c4e2c985990ade 0x2d7e0b9802702d9 0x11aa5b0c5470b21 0x30c39749939326)) (q (w 0x5f40c3825296c7 0x2d9611a891c830f 0x2d9e207840b0c75 0x8c4116814f11a5) (w 0xa3c5ac48d38472 0x2dae11a831096d3 0x11e25b6c0b30721 0x12e416f84770006))))))) (q (q (q (q (q (q (w 0x12c49f4b6f897a 0x2dce23f87a896e3 0x1d1625e84bb0e89 0x12ec24a80530925) (w 0x130c48c4b75897a 0x174072491987de 0x2de62b287e896ef 0x13bc43f4b7b8fee)) (q (w 0x2df64b18b6e90ff 0x2ca658683651651 0x213252aca550911 0x1fac2004b7f8996) (w 0x2a741164b8192d2 0xac41624a9d8456 0x8cc15587d09707 0x12e425f85908fa3))) (q (q (w 0x11e45a18476970b 0x2e1e20085969687 0x12e4146829316e5 0x1ea441f847896e7) (w 0x12f425c818d0312 0x20fe1dc893e8313 0x2ba2501c3651405 0xeb25c4c3fb06ca)) (q (w 0x12943a24b8b90ea 0x7bc11547458e7a 0x7bc3b8822e971b 0x28143bc867c8ee3) (w 0x16ac3d487b90526 0x1d143d88a0b16de 0x1dc43a980a90f0a 0x1e4c15887850472)))) (q (q (q (w 0xeec1dc87450f62 0x15c3b287b88ee3 0x48c36a817103c6 0x1f34454846f1472) (w 0x1ec423086210c46 0x34c11846d58e8a 0x9dc378825b1473 0x1ea414986d5114e)) (q (w 0x1e140e583bd16fa 0x1b563b8879f0472 0x8c405d85c5073d 0x1f2c3e045c58396) (w 0x187c5c7c7db0fee 0x8e42e2825b04ee 0xedc3c984110562 0x72c3b8879f0daa))) (q (q (w 0x171642b87450f62 0x1cf233bc4110ced 0xf642bc45c58b8a 0x276c34f46d58ace) (w 0x2d443cf877196a6 0x5a40e5887f0f7a 0x1ee427784ab0f52 0x1ec42e2873d095a)) (q (w 0x28e4378487f8e8a 0x21fc378c25b04ca 0x5a62e2873d02d2 0xfec3c2835b11ed) (w 0x169c5c283d110ff 0x144c3cf84c30f7a 0x21bc40f869316a6 0x11840e588df0cfa))))) (q (q (q (q (w 0x1ee427784ab0f52 0x1ec42e2873d095a 0x21d41d945c58e8a 0x5a43c949db81a6) (w 0x96c03e41698b8a 0x56c0298ae280fb 0x5940ae84788b8b 0x28e60b484bd0972)) (q (w 0x1de25c2c053057d 0x13cc4264b918152 0xa4c2e587b889e7 0x95c3cf83e3169a) (w 0x2243c283710772 0x23242a780930706 0x60c42b81ef027a 0x12f4174818d097e))) (q (q (w 0x5a40b2818902ba 0x277450386848307 0xcf45a687b8831b 0x2a448688370f7a) (w 0x1e145b981830ea6 0x5940ae816312c6 0xe0e1dc879f02d2 0x13bc3bc869516a5)) (q (w 0xf843de8b4d0f72 0xee43cf81cb0706 0x2dcc0c187530152 0x5740b189630f0a) (w 0x1d143d8816902ca 0x1ec40e5818c82bb 0x1ea40b481490e8a 0x5760ae87931472)))) (q (q (q (w 0x5740b4816510ad 0x58e1db85c482bb 0x11e20aec15d0e79 0x1cf20b2c4bd0972) (w 0x60e2ad81698472 0x197c29a886f11bd 0x13bc19e843f102e 0x2adc3d8818d8822)) (q (w 0x16943dc84bd0976 0xe0e0c185a70f3e 0x1ea42e2c2930ed1 0x258c3c28b7d067a) (w 0x16943dc83830f26 0x5a40c185a70f3e 0x2d242dd85fc8707 0x16c43780bf0b97))) (q (q (w 0x19dc32f861300b2 0xcbc21f84610562 0x2adc29684110f62 0x258c3cf85ad0f26) (w 0x12f425c84bb0776 0xe0c0c1815d0eda 0x110449986608cef 0xf842d6852d065e)) (q (w 0x57425c84bb086a 0x1e141c187bd0306 0x124a3a2c55f0cee 0xb9425d8b75107e) (w 0x21c4235476d897a 0x1ec4277846112e2 0x1e4c26182930eda 0x1e7c2d583b90f72)))))) (q (q (q (q (q (w 0x60c33b87850e8a 0x1d162af83830f7a 0x6263a281890e79 0x13bc355886f12e1) (w 0x1ee43c987b11362 0x1e7c2d583b90eda 0x60c33b87851206 0x19de1c187bd0aca)) (q (w 0xcbc21f883b03fd 0x153c296841103d2 0xe043cf85ad0f26 0x12ec25f83bb12c6) (w 0x11dc1c1818302ba 0x59409184b9097a 0x6243a986770f52 0x19dc3d48b6f0abe))) (q (q (w 0x5762af81890ea6 0x5720b2c3d51329 0xac4502415d82d2 0x1afc329895482d3) (w 0x1f0429d88de8307 0x62635f86530cfe 0x1e7a1c1c33d0879 0x207c411838310fe)) (q (w 0xf444b8867d0d06 0x2e043c9443d89de 0xb7c25f8591087a 0x12943d884b905d2) (w 0x12b43dc84ab0f52 0x1f744d842df82ba 0x1ae2174c5650cfa 0x1bc43c28b790526)))) (q (q (q (w 0x275c3c981490fd6 0x130c27782e912e2 0x12b43dc82df0f7a 0x1ec425587a908c2) (w 0x1bc216fc15d094a 0x1fdc4eb85a10292 0x10f621f865f10de 0xa4c25cc33d0ed1)) (q (w 0x10f42048b290f0a 0x13bc25587a905ca 0x15440c68793067a 0x1ee416f85a70f3e) (w 0x1cf425287b1095a 0xb0428842df82ba 0x1b043e6869908d6 0x5243788b790d7a))) (q (q (w 0x28144b889d70f26 0xb7c3de84c305d2 0x1ea43dc846109de 0x129425584ad0f62) (w 0x21320aec15d0e7a 0x9e216fc4c7098a 0x23ec47b42e59272 0x22944b5443d8af2)) (q (w 0x12f61748a048977 0x1afc29d867f11bd 0xac4277896b0976 0x57611c815c8977) (w 0x1cf225fcb011361 0x13415f415d82ba 0x1546149837a809b 0x4a6237812908d5))))) (q (q (q (q (w 0x19de20a84f90b35 0x1ae605482930ef1 0x1bc614983d91495 0x812343c5b90d0d) (w 0x28a4220473d8152 0x29023a2c3370522 0x1f744cb475384be 0x10fc1ea83348ed3)) (q (w 0x3142df476d8876 0x15a42bd4785817e 0x1e4e2b2896a8ad3 0x1e7e28b81950a21) (w 0xeca075c08301d5 0xf7c22047a9857e 0x98c12f887c8f63 0x1ef64d087e88f73))) (q (q (w 0x8c441dc1490911 0x18064fd860090e3 0x25ac43fc5350909 0x6d424248a589de) (w 0xa415241af835e 0x172440f85ae9267 0x24e62dd87b88b5f 0x1542112c35b0449)) (q (w 0x14443db49fb86b6 0x12c425b857a9453 0x292e09282049473 0x2162580c0a90aa1) (w 0x27525b7c8a513b2 0x56424b49d582ba 0xc3418a851096e7 0x2dd60f687d8862b)))) (q (q (q (w 0x97612e82611225 0x8aa015c02b0341 0x3c20d0c11f023a 0x150c23b406980d2) (w 0x98624d847681e3 0x9825bec4e50281 0x5740c7426188ca 0x22060ae8880831f)) (q (w 0x199a462c15d1189 0x574467466782ba 0x22ce0ae88b2919f 0x216a45bc15d116d) (w 0x57445a485b82ba 0x27260ae89c8916b 0x4a006c15d0019 0x57400b401382ba))) (q (q (w 0x299e0ae8a66802f 0x1bfa544c15d1511 0x57446946ff82ba 0xbbe177844082bb) (w 0x8c2469c00d0d1d 0x5c31f4b81819e 0x5c00988d29727 0x4c426d847891a7)) (q (w 0x136c23f4b958952 0x18da5cbc4a90262 0x14425ccc00d002e 0x10c5a442f385e6) (w 0x2e7601d839c9737 0x2e4e00680131725 0x8525cfc0a90e95 0x11ba5d0c11f0236)))))))) (q (q (q (q (q (q (q (w 0x4d45b24ba388c2 0x9ac134818e96cb 0x2e960cf859884d3 0x2d625ccc0131731) (w 0x7bc59a4ba78536 0x1bac56c86ec9753 0x2e060a88b809757 0x19b214ac29516d1)) (q (w 0x16fa5b4c0c9019e 0x16725d6c099014e 0x9ac4334baf89ee 0x21c612d887090cf) (w 0x144a5d8ca1b04e1 0x2cd438c4bb389ee 0x135c0784bb5823e 0x1eba078ca990952))) (q (q (w 0x12cc0a48153090a 0xfbc4d14bb7896a 0x27ac24b49a393de 0x12524f7c4a513d7) (w 0x18bc1644bb99322 0x2ef649285169777 0x119c2a7808d0511 0x2bc41f18820977f)) (q (w 0xd6c5d5482186b6 0x107c4de895c95e3 0x119c2a7856315e2 0x232409181ef1676) (w 0x169c4b2893e92bb 0x129412c855f0932 0xdcc06b808d12ba 0x2d624aec0bb072a)))) (q (q (q (w 0x84074831904fa 0x3dc07d837b0b42 0x17bc40f86c301ba 0x196432886570bc2) (w 0x202c3e483ed07b6 0x5cc2528af1083e 0x273c4ae8035008e 0x204412088b510b6)) (q (w 0xd6c12d822904d2 0x2e41098b3b0176 0x28c464812303de 0x54c4228bbe81d3) (w 0x3a4063822b029e 0x2cec46482130266 0x1b3413440e983de 0x17b2366c2290633))) (q (q (w 0x1e8c57087bf0b56 0x22d44c487b51042 0x8ac0a4814f02a6 0x2dc4c0897b0d9a) (w 0xe541b980e9010a 0x3a605d81ef0146 0x5400580b71741 0x1c9a074c37301d2)) (q (w 0x25bc24445ed8b56 0xdea366c4ef16f2 0x19f440f80bf052a 0x31420c841d0912) (w 0xac444889ed09de 0x20843d185ed0f7e 0x26241ad87770f6a 0x2244ea854e8f93))))) (q (q (q (q (w 0x2d9405b812d08ce 0x1f2445a8981027a 0x96c0a4811d1392 0x2ea418489d1045e) (w 0x7bc051837301d2 0x77c5b8817281d3 0x71c4c88325031e 0x8c425287e70d52)) (q (w 0x1f2611781f50a96 0x1d344d586451409 0x1294255874f0e02 0x169c2f68a0b0eaa) (w 0x2084447874b0eae 0x3a607480a306b6 0x1d3a405c4a50ab5 0x21164b5859b15de))) (q (q (w 0x3a242dc13106ad 0x1ff44d840e98472 0x48c04988628ffb 0x12524aec2110426) (w 0x13bc4d045018a02 0x12b42d5856092cb 0x25ee5bd86aa8ac3 0x268623d893708f1)) (q (w 0x1a7a286c50d0589 0x21844db49ab8c52 0x12b44b949a99352 0x22bc45187e892e7) (w 0x16ec34484d29147 0x11e401889368d13 0x28640b8493788f6 0x7c4096818e936f)))) (q (q (q (w 0x24420f8c2130432 0x13245bf49bd87c2 0x269e4d383768993 0x18b618d862d16b5) (w 0x2b2c55e84ed1411 0x27565168376939f 0x1740e9814301c5 0x27b60e682768287)) (q (w 0xb2a504c2a51165 0x12ac4354a1981fe 0x269e14989a690d7 0x193c328881f0e0d) (w 0x1184149835b115e 0xdec0fd846e8c9f 0x7ee40f87cd0a82 0x2ec22a0c96101d1))) (q (q (w 0x49c000870784c6 0x19342e482051496 0xdec3bc86210d7a 0x28b60e68bb28ef3) (w 0x2bbe062805901c1 0xa4c35c87790bb2 0x26cc5b14af186b6 0x2bc259dc3950dea)) (q (w 0x2d6e07480a90eee 0x186443489f306f5 0xd6c5ad85390402 0x2d6e2a080e90152) (w 0x2b525b8c1530f91 0xb5a15bc41d056e 0x15043d64b7f8f0a 0xacc5ac4b5b96b6)))))) (q (q (q (q (q (w 0x4ae2fa812a96b3 0x11945d5c15313dd 0x576134815c9763 0x259c0a485d7136d) (w 0x1ed427782b115c2 0x33c31f8bb1026e 0x8e40548b3b0192 0x3a405d84ab072a)) (q (w 0x96c29a88a2936f 0x524340823111be 0xd6c4578ae10caa 0xce4020465589de) (w 0xb2416288df00b6 0xdec317867d0c86 0x107420c82951722 0xac427780a906b6))) (q (q (w 0xe6429c86328083 0x2a41ad80410976 0x195405f80c50562 0xe5411c8b710f6a) (w 0x26dc3bb872908d2 0x16ac2a087bf01d2 0x5244c6404196b6 0x19564c782868c67)) (q (w 0x1e8c451c0ad1041 0x10607485410082 0xa34117863306f5 0x11e423f854b08be) (w 0xfac1ec884c8c67 0x26de255855e931b 0x272268c68709a1 0x18b43b282c50076)))) (q (q (q (w 0x1f0429a8834813b 0xa92316c4bb0562 0x192c12e46878696 0x1740e982e484bb) (w 0x2b861a5845c906b 0x1c9a4d1c5651345 0x12ac5054b3b8082 0x2c7c29c8af096b7)) (q (w 0x202a578c0a906b6 0x143456f4bb18472 0x1ed423082b112e2 0x192443780ff1762) (w 0x1eb44f9837b0c86 0x15043df835b16b6 0x1040748b3b0152 0x14364d289188083))) (q (q (w 0x150625684a50f65 0x5b248cc5fb16cd 0x27ca4d2c11b023a 0x238a59dc37b16b6) (w 0x2b407448e386b6 0x2efe4b788589767 0x2e9a42dc54310b5 0x75c0c742998532)) (q (w 0xa4c57841d783ba 0x1de629c877895e3 0x2c7a5d3c1ed0532 0x2e7407042998532) (w 0x2e7606285d90ca2 0xb2419c805b16fd 0xdec32480ff058a 0x2dfe05f835b052a))))) (q (q (q (q (w 0x3a4397c0a90e5d 0xa665d382989783 0x1ee431081d104f1 0x16ec3ec88e710ba) (w 0x2a41ad837b0536 0x2f0457980c5017e 0x6da579c0e90152 0x1ee418b814d039a)) (q (w 0x292c1cc807510fa 0x16ec2e486530bf2 0xa6c36286bf0b66 0x14e40f587790b36) (w 0xa6416784f515e6 0x2fc07480a906b6 0x27ea03acbc1018a 0x24e42cf414d8152))) (q (q (w 0x17243fb8a4b0406 0x2a40a6864d0c86 0x5362b580c5017e 0x1ee40e684f71009) (w 0x131c3ad41b790fa 0x16ec0db8a4b024a 0x14f40f587790536 0x2fc0628075029a)) (q (w 0x3a4054835b1782 0x536161843e80eb 0x274a0dbc26510b1 0x107c5b1429b83a6) (w 0x13d602e8900859f 0x13de05482931722 0x152c0fa8501031d 0x1a7a2d9c2690466)))) (q (q (q (w 0x1394319475b940e 0x1e6c3cc84ab0262 0xe5c5b8815d0532 0xe5405d80bf018a) (w 0x10743b0871106b6 0x7e45cf82390832 0x1042d3841f0dd2 0xfb4567429981d2)) (q (w 0x244412f826303a2 0x2e7c14c817912b2 0x1d8407481f906b6 0x1042d385a50f42) (w 0x96c0a489228533 0x152c22f822d045e 0x1e6c09884ef06ae 0x1cbc05d8b7102ba))) (q (q (w 0xb3c3cc86e90956 0xe5411c8b9f00ea 0x1d8438880e903f2 0x1042d385a50f42) (w 0xe5e20882998532 0x238a319c23916e1 0xa660748299072e 0x282a1cbc4ef0c59)) (q (w 0x18b614c85418a82 0x1cbe1ad8afd115d 0x17f45a4853d0401 0x3fc164805b0b76) (w 0x190c32485c910de 0x1de614a837b0c9a 0x1de2402cb4d0ee5 0xac439780bf018a))))))) (q (q (q (q (q (q (w 0x2ecc074835b0c5a 0x106420e8041100a 0x2d345ad87aa8c5b 0x194440f837b0526) (w 0x18b42a082b10732 0x2ecc14c804106b6 0x1e943b38af08a83 0x3a414c8b5b1762)) (q (w 0x2be4322899e8c5b 0x1cbc05f80c50ef2 0x107420c862d0562 0x15045d980e906b6) (w 0x1e943b380748c5b 0x150414c8b5b1762 0x15041ad862d072e 0x150611c855c80eb))) (q (q (w 0x158c40f87cd13a9 0xd6c457864f0ca2 0x2752316c4610526 0x207c3e681fb0ac6) (w 0x19f42fe8b9a83f7 0x7ec05f80c50b76 0xa4c230862d024e 0xac4054835b15b2)) (q (w 0x191606180de8bfb 0x193e2888925087d 0x7ee230829303f5 0x1f045cd83371231) (w 0x18bc328867d058a 0xc7422c41fb83f6 0xa4c4d443238646 0x24fc0e1897888b3)))) (q (q (q (w 0x264456247798a0e 0x56c042822e900b 0x56e4f3817d016e 0x2ada13ec27d0529) (w 0xa4c56f429589da 0x24c407048e38f4e 0x11dc5be847a9203 0x21bc3fb88a49223)) (q (w 0x6f60de875e914b 0x165a48ccbb9092d 0x13745cc493189d2 0x26a60238062933f) (w 0x21da4e9c4dd0a65 0x664299487782aa 0x11943918abc93ab 0x275423c4723894e))) (q (q (w 0x66423c49d59686 0x97c4ca49e79686 0x1f624cac59f0b36 0xbfc0014a078c22) (w 0x26fc2a1847708f2 0xe25384d70b4a 0xa4006832d00f1 0x48c23f82a5005a)) (q (w 0x14cc385819b03ca 0x112c05181870a52 0x23c41fe83f50892 0x156426b835b072a) (w 0xc2c585a5094e 0x7ea03cc6f706e6 0x1ce4158862d08c2 0xdcc21a88f10942))))) (q (q (q (q (w 0x1cec2d2835b072a 0x123a0f2c2930e5a 0x1b2406f826900e2 0x2e6427f84f7033a) (w 0xfd4224844b0886 0x67605486f907fa 0x102413781ad0b45 0x40858af50f72)) (q (w 0x7b409386c90b76 0x2c7c10284f70a72 0x18a4396873b033a 0x172452586430fee) (w 0x17843228b9d0dba 0x2a41bd881f0c9a 0x12842ac835b0526 0x79439a85fd0e72))) (q (q (w 0x676395872d0b4a 0x1cac0ce80790e6d 0x67624d8ab880f3 0x114a0d6c99d15c9) (w 0x228c39a41e5885a 0x13b4565874c83f7 0xd6c149809c84df 0x22a4330881f067a)) (q (w 0x7ac426409d8cc6 0x123e17d86ba865b 0x164227bc24104a5 0x33c3bc448f891e) (w 0x9ac3af82330a0a 0x2442135c49d02ae 0x56449f4505854a 0x162e28384950926)))) (q (q (q (w 0xb8c1b880090a09 0x61c12988d10b16 0x16442ca84e509c6 0x2e941ab458b88ca) (w 0x3145bf45a389ca 0x10fc04e87368bfb 0xef4208833d1612 0x1cec1ca83730e6a)) (q (w 0x2b6c082409d8e5a 0x2e6432680710bd6 0xfd41fe84430fea 0x63a082c10b07a2) (w 0x168c2a3857104d6 0x9ae232849d0b16 0x9ac1e889210209 0x1b2457887371612))) (q (q (w 0xb3c36e809d106a 0x1cec1ad839506e6 0x27639f872d0df2 0x107420c85fd0e5d) (w 0x27439c82b1072e 0x1cfc396873b06b6 0x169c0fd409d815a 0x1e603c872b013a)) (q (w 0x239a04ec4f109e5 0xf2c1b8410590ee 0x2344126808f811e 0xb44ff41fb83ea) (w 0xf2e0f78b6a84d7 0x2ea2278c3b51711 0xa043b144f3846a 0x168e1db8b288b17)))))) (q (q (q (q (q (w 0x233a0f8ca7503e1 0x12c426445fd9742 0xb7e25882de8993 0x272204ec4b30139) (w 0x289c27e462d9742 0x1aee4c78ac489fb 0x2dc13480850459 0x24744c082130276)) (q (w 0x1542385c1ef046e 0x2982387c35b0e1e 0x8dc4c0821302b6 0x208439a415b83de) (w 0x2ec0a488908e5f 0x22d413489d10456 0x143c13b476384a2 0x14d4238825b0b3a))) (q (q (w 0x1fdc33a81231592 0x260422c895d0c52 0x19343218649123a 0x26e41498551116a) (w 0xb3c24e86dd0e6e 0x1cfc39785a70ab6 0x8dc37c835b166e 0x9a4115445983de)) (q (w 0x1c3c0ad814904a2 0x8dc37c83730e6e 0x1cfa0adc73903de 0x56c563870b0ec6) (w 0x116439c82cf0dba 0xd6c1b9823703de 0xd1c5cc415b8df2 0x1e60ad8078859f)))) (q (q (q (w 0x1d425884b511c5 0x215c2d383bc82b7 0x11661ca83731416 0x11641ad84ab02b5) (w 0x151c119407980f2 0x116634584d282b7 0x2132082c10504e5 0x28c03c44718ad6)) (q (w 0x134e06189e080f3 0x2c1a287c87f0fd1 0x734304456b8b4a 0x7c2387c1d10e17) (w 0xbdc152472f916a 0x1de62a5822c8ec7 0x1fd62328b450339 0x13b4119825b0b41))) (q (q (w 0x2ec24b84990a96 0x1fdc44e839b0556 0x1fba410c4110fb6 0x200a322c6450186) (w 0x28bc34648778b92 0xbc451387cb0b36 0x2272346c66b0d8a 0x18643ed8823029a)) (q (w 0x4143dc8a4b0c22 0x1cb439d87370b76 0x39405f80c500b6 0x13f20a6c41101be) (w 0x81413c85390326 0x189c44e82ad0402 0x177c42e87db0fee 0x12040a685d90bae))))) (q (q (q (q (w 0x53639584110a16 0x13f614085370d19 0xd8427e88770e55 0x142c2088481029a) (w 0x1cc459f8734829b 0x12840a685a500f2 0x2ec3f780de829b 0x1a363e980de89fb)) (q (w 0x292c10281270001 0x1fbe29c8bae8fa7 0x21de39888fd0e69 0x1f4c10087b90fdd) (w 0x1fdc42e85bb1496 0x256430f8621017e 0x1cb402d805904f2 0x1fbe17287370e76))) (q (q (w 0x37c13980bf1271 0x186442e85df0c42 0x186602d80590fa6 0x80415980c50b6d) (w 0x175c42e87db0fa6 0x73430c80e50bb2 0x1cec39687ef03a2 0x534395873f0e6e)) (q (w 0x1bdc55983bc829b 0x1c8a2dbc56b09ae 0x135c37b85b7167e 0x11522dbc49d0b4a) (w 0x14e41004619868e 0x197c2e487f70b36 0xe544a2843f0cd6 0xfdc1ff8b988e47)))) (q (q (q (w 0x1cfc19e87228fdf 0x21dc55b85b709da 0x119403c8395093a 0x10fa0a6c72b029a) (w 0x1f0c06f45b7977a 0xe4a448c43f0e47 0xa8c2da88a3805e 0x22ee12d88ba919f)) (q (w 0x41a471c05b0b75 0x1f22083c42d00e2 0x54c2408239176a 0x2eac02886a891e3) (w 0x68c0a34911894a 0x412490c16d16be 0x14fc27e823304b6 0x63a27ec20103d2))) (q (q (w 0x104427e49398376 0x208227ec14d02a6 0x8ac12d84110f96 0x8e447889110a96) (w 0x1fdc0a98395094a 0x13f60a684fd0c22 0x152c115825b02f1 0x8e43e489110176)) (q (w 0x54c1ca84fd0e22 0x10444484179829a 0x1d543e480bb067a 0x1bf43a58b4d0472) (w 0x5340a9839502f2 0x1fdc276883282f3 0xaac32f84990fb6 0x13f62088613087e)))))))))) (q (q (q (q (w 0x14423e4c5a71761 0x99408249598672 0xd0450c85dc92bb 0x5e21a0cb7700ba) (w 0x1ee20a6c14d0f92 0x1f9c3e8417983a2 0x166c12d84ed0932 0x104441085370f96)) (q (w 0x1aa224cc7f70fb6 0x2cb23e5c28b050e 0x1f2c1108269025e 0x9e2110c0cf0192) (w 0x25620bcc27302f2 0x1f4653282d7098a 0x49c101829710a9 0xd844cc863a9043))) (q (q (w 0x104418d839b0e06 0x84237439b8fb6 0x25660f5820090ab 0x9e24cecbb912f1) (w 0xa124dcc2050326 0xa741758013002e 0xa241c849bf8546 0x4c0068a67002e)) (q (w 0x54c24c49e185d6 0x2d624ffc4a30933 0x286616682cb0522 0xa0613f82810731) (w 0x1f521ccc0510461 0x532159c0590566 0x1bec0bc47d58142 0x3141594a2f818a)))) (q (q (w 0xeec58486c68567 0x2ace1dd856b0b4e 0x1d441cd826f1065 0x1fdc3ed84110e86) (w 0x197c31487cd145e 0xcf421f866b0cc2 0x27c20887430ea2 0x1e43a38ab30e96)) (w 0x9f8126 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6247244621162274576897000062631940),(1,1139543212245549244),(2,25994340227052891329839108),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(17,62871669684270893737582734),(21,98967322140813),(28,161631296610313),(30,6509994015),(32,1135000021944164437),(33,1612345298024325127),(38,126457663250575),(39,999917878961823879),(42,8523364128893101547655),(52,703230943148113448179857489924),(55,131957436039345),(58,92915846799445),(60,16979255381),(62,101166210342935),(67,102265185853589),(71,117661972979867),(72,127006949040225),(74,262470492037476332790708486148),(77,15503917225),(78,279808000370424893023302664236),(79,76473081297097410285568021),(85,8781695141205238923414),(87,1878069770600489028),(92,828761849185280148),(99,12752167047),(116,761166616981053492),(117,10404369013426501148695),(119,130857387729065),(120,77380587593330983257538729),(124,1134986279256858705),(127,3481929),(129,2695449),(130,51681207689236),(131,68009715161141307633746065),(136,122060220833942),(137,99517144924293),(138,9445872495206566863053),(139,9445746396616225054880),(140,15053034108739421585474),(148,107605171299158485925003268),(149,1819509227992162308),(156,11275468809),(158,12617949348),(160,810742502202318980),(161,62126567899153),(162,68915560935102388437680260),(163,1026919682631049348),(165,161631296610310),(166,1139537711398051860),(170,3137857),(173,138001461330070),(174,774712055513211030),(177,8486470664935945076903),(178,2535576054278599099717986134999084),(180,1612350795918647383),(183,8560068465856640852101),(188,222122824573034),(189,1769972931565568044),(193,210563389644831),(195,12685050031),(196,1724939137335410775),(198,62129319977047),(199,102266259734690),(206,1085497268072390820),(208,12752191651),(214,34156213174254881670037540),(215,1612345298024652847),(219,1720437186975481887),(220,1035925232349929606),(222,1044962122512343215),(223,1603336999258464292),(224,154487894016080),(231,21475205137),(235,837766848812695697),(240,77380587593332631719485585),(242,77379554481080115717071007),(248,6936804533563708219540),(253,75566202618122521378521275),(254,3394439627833014910988),(257,11363649242107861958661),(272,574474000741916625953220649096),(274,1531277205459083284),(292,124258908332187),(293,12950091770787864870978),(298,16912982196),(300,17181769909),(302,262463237929012188374643032068),(304,1085497268072390852),(308,105014904504479),(309,13221855373),(310,139103322153144),(317,80273342496835),(318,32039855016569794759639046),(320,188022797295683),(321,9445872508950864920789),(322,887298196832829572),(323,896305396087570564),(324,950348591616016516),(325,124804368744580),(330,1044962122310475873),(332,1157518020081016917),(333,508963389050437649),(338,116561924366468),(339,125358017388676),(340,125358554259588),(345,6308945927),(347,4058747620859629395990),(350,1927609366165757972),(351,126457663250566),(359,8302016732800721682577),(363,15053020595190753755202),(365,923326993851793540),(367,279807395833728110513388732462),(368,932334193106534532),(370,3221389320),(371,986377388634980484),(372,197370726719589),(373,119860593524899),(375,1585320401323008069),(376,193520556818509),(377,13577312605486631723077),(383,1153060606586691772),(388,12752167062),(391,596758434119235748101247860910),(392,7859141737249454235781),(394,1657386792527716423),(396,3874408231249142374174301986398341),(397,227056735150159),(401,9445746396615621009568),(406,2150158270771006118239079124811820),(410,123314603042287727034376258),(416,62127104753681),(417,846777897163571333),(427,9335097462319832473764),(433,188023401275411),(440,981902380739747986),(449,1585329197751697495),(459,508963389050642514),(460,896320791800758407),(464,414377899525849108),(468,9335137999664684073136),(480,1878069770868924493),(485,117110136447109),(486,75868175800576053846638739),(489,123314344747336099095494722),(513,138553499295956),(514,138553499295951),(515,563017030879158366),(521,3137598),(542,37783433354955438108090450),(556,15053101672080754704428),(561,1035946675980648595),(563,15436906723),(568,304565289076457720656460890156),(569,633901773121827542679561085076),(582,576949881743031782161312530582),(583,77380587633869427754893521),(588,15238055567002574790743),(591,4169428086951623770150),(604,62128917225540),(605,549501283859152983),(606,563012082741321798),(607,4612235519711112577072),(612,309519165997544756919495245870),(616,277331515939669825596911108140),(617,67076048437279),(618,13429788191944442740780),(623,9445872508950931742893),(624,1751936540138848260),(627,186923486978116),(628,1080994217999302828),(629,1135039063399170220),(632,1139534415213011077),(633,127005741097110),(634,27917451281),(635,105016045502636),(638,70126220681061416242380822),(640,8892375605650314879142),(642,5132024103121443089840328007811204),(643,131957436039342),(644,131407076245678),(646,309519165960700816065833762836),(647,115465624150921100168511526),(672,17181638825),(680,1531279404348096532),(688,1085491219751436457),(692,208915598770235),(693,139104396042456),(698,138555311210682),(703,940872212773703600151911235604),(704,68727060832333),(709,32039670540121858879045636),(721,1035949974516048078),(727,1950287893336072245),(728,968375086901174407),(729,596757225156261413453569450134),(730,8560320698775009263749),(731,4169459609949992255536),(732,1751958533056086060),(733,1823994134176776196),(734,436899746759081992),(735,1842008532686258180),(736,7748447747163028619411),(737,1878069770264682516),(738,55531847458896),(739,4612194980716792684580),(740,3547445),(741,886396201584064480235101405188),(742,15571026101),(743,3318029),(744,3350799),(745,195720251220036),(746,307042076661112988414421516332),(749,1878069772278399068),(751,3514649),(752,3547417),(753,3318043),(754,2892061),(756,3514653),(757,3547421),(758,16175079593),(759,3547423),(761,10810269458237556883522),(763,3350821),(765,3252519),(766,828761847910023316),(767,3350823),(768,58488547110658666822460959487943000108),(769,14499618272979467206722),(770,18791604246),(771,193522435891294),(772,1842030525603495980),(773,14942340130748496445506),(777,3579091736498750930966),(778,2621471),(779,68727060791341),(780,68010268698602297288294545),(781,193520556818517),(782,436896997979709462),(788,3547457),(789,80273342496875),(790,101167217688724),(792,508963388580560913),(793,1040449173009481878),(794,3514697),(795,92368775725188),(796,1026900988382969956),(797,14610298737421724516418),(798,954843394345042004),(799,1134987379439861884),(800,1080944183911415920),(802,423386199231815700),(803,81922005573714),(805,1787965337157812228),(807,4169459615997507649616),(809,3449175),(810,7342632901535245418628),(811,3514711),(814,963850593599782998),(819,1040435979876663446),(820,1035908187637710950),(822,1008886589873487968),(824,126035128889805808591347780),(825,3449189),(826,3481957),(827,1720442134777831503),(829,563012082741321766),(831,3449191),(832,3481959),(835,8892344070006422151300),(836,2515296122367639844610651296153604),(838,423386198426435604),(839,810728206269186100),(840,1013431976379195542),(843,101167015649303),(844,3481969),(845,127008962707640),(848,1026939476591943827),(849,123709488251039),(850,9335065929974743187604),(851,68915560935102388437680265),(852,1044962122311188649),(854,1715933587817988144),(855,633901773564567414846562664617),(860,229254953082933),(861,1040457420353454215),(867,633901773527669425848832401556),(870,4612194981814827728934),(874,1711436585126027349),(876,7139715223469075539847342918746156),(881,711649014467035166),(888,1531292599561445461),(891,9335137994716076212392),(893,222655533981702),(895,981897982156251301),(896,1035926876180766772),(897,119998505593084561080893444),(898,1080990366486618164),(899,210028196741167),(901,15089945617330315075628),(903,1842034377115516977),(905,77380587570810235804811452),(907,17181638837),(909,121510263562405),(910,2621631),(912,70124486754712069675851909),(913,23689609236),(915,17181843625),(919,76471347307691621823561876),(926,169330495365156),(930,13135667103081949831245),(937,25636487227),(941,3022896),(943,1071984270167023791),(945,116562259910788),(946,1477242806694608904),(948,27985420373),(950,1010265462141191375150966882370),(951,414377899525832712),(952,508967237542461488),(954,1603372183831986244),(956,124807321944214),(962,1842020080779714564),(969,1720443784716410974),(975,1657386792661942317),(980,69521425950599287017750662),(984,1585320400853270605),(988,222108462866476),(990,115465624150921100168577086),(992,1540287703718486098),(993,2892057),(994,104465954152598),(995,210015110283326),(996,139103724904617),(997,70126220694607953212260484),(998,3416421),(999,34156213174253781957345348),(1000,67798376576657329583401236832008650818),(1001,762603104460553606615871422470),(1002,1139537711398051893),(1003,29058301960),(1004,169330495365170),(1005,3383639),(1006,3416445),(1007,1711543788650594349),(1008,1589839396126687324),(1009,4612235516962065334364),(1010,4612235513113774637133),(1011,1071984270166614182),(1012,1720442135448969278),(1013,140751918506168),(1014,8449437544858776813732),(1015,1139532216055480488),(1016,1540282755446104086),(1017,77380587570808037050065044),(1018,596758434119240263244606505128),(1019,3383679),(1020,3137917),(1021,68725315903519),(1022,1661896990164656229),(1023,4612194984565821636688),(1024,20669964338),(1025,20670210101),(1026,8855513642700488687751),(1027,8744567407048492089396),(1028,1612349146651205702),(1029,140752992010409),(1030,414360306131877908),(1031,128106796458149),(1032,9298019301845659697300),(1033,22078996488),(1034,3137889),(1035,4501514517374382620752),(1036,3449141),(1037,3800484194429417340950),(1038,13135613059885548470292),(1039,3416405),(1040,13135468944695324999685),(1041,3514721),(1042,2891838),(1043,34088417640484),(1044,1724931989905834064),(1045,210015110414430),(1046,3449173),(1047,3394583760615424294924),(1048,1013428127752511638),(1050,7583465489),(1051,3579082728199984545812),(1052,563012082607071324),(1053,1612380483202375750),(1054,210015110414398),(1055,1013429226996031622),(1056,563012082741002288),(1057,950360688592978068),(1058,945855407658580835362077917236),(1059,4501514520123564343376),(1060,9445872508951536042172),(1061,1017928977191755954),(1062,262470492037476332793191841836),(1063,131957435777167),(1064,959370087072440467),(1065,153935184723973),(1066,13134536697922050924549),(1067,15571026089),(1068,1720437186975481918),(1069,9335183032362221281449),(1070,3416373),(1071,2793781),(1072,2924885),(1073,30528992889958886600376340),(1074,1071984270166769833),(1075,828758550046302358),(1076,3514709),(1077,140752857768105),(1078,972895730301034646),(1079,3383655),(1080,108205649932928860409086015),(1081,3910970977696532979718),(1082,116010826121366),(1083,1139538260348633172),(1084,1139534415481462938),(1085,13577312605488041033805),(1086,1819512527466643500),(1087,1612356293946564646),(1088,77379554463061318557016224),(1089,210022760693822),(1090,1279091020159680524),(1091,12349366422),(1092,3121461),(1093,3121509),(1094,169882936098908),(1095,68725181661204),(1096,436900846270332948),(1097,25502392412),(1098,3375166),(1099,8389361726),(1100,1017933926403367090),(1101,563003283292438564),(1102,1540284404713799750),(1103,12147933247),(1104,169330361147412),(1105,8117540287062857785477),(1106,1860048775423967270),(1107,21475229727),(1108,3449161),(1109,436900846270709768),(1110,436900846270726152),(1111,1540287703248683030),(1112,1130522268155822230),(1113,76171182117838041390874820),(1114,1139514621721690274),(1115,9334881263145949913236),(1116,8389402718),(1117,101165136601139),(1118,37783433354953239219109968),(1119,508960090515619908),(1120,563017030140936284),(1121,563017030140919888),(1122,623994323909329235074650570885),(1123,101167217803412),(1124,12148048020),(1125,549492487162134590),(1126,1603340847750471748),(1127,70126147164368727669645445),(1128,137454121795771),(1129,981897982156111924),(1130,563003285842878534),(1131,208915598770268),(1132,1139534965237235890),(1133,1531277205324841013),(1134,193521630584926),(1135,1612349146651181143),(1136,53332622934078),(1137,1823994134176800774),(1138,68727664812094),(1139,34088417640468),(1140,193521630584924),(1141,140753059373269),(1142,68727664902206),(1143,68727664902192),(1144,127007955689622),(1145,1711436586065731629),(1146,1531279404817883156),(1147,1531279404817883218),(1148,186923755470933),(1149,3121493),(1150,139103792013525),(1151,8389304373),(1152,169876023050248),(1153,68725986992181),(1154,117658348167263),(1155,1017933926738911410),(1156,194069171585092),(1157,1026919676791791668),(1158,68725651447861),(1159,810740300292784213),(1160,1040455773099204759),(1161,1783483730447679532),(1162,18791718932),(1163,436899746759098436),(1164,8855482117502895767718),(1165,15200680126069894455316),(1166,103366442524836),(1167,14021128846213328445508),(1168,586853704731351957705168593062),(1169,4058747620860099018790),(1170,3023201),(1171,4169419077553211744326),(1172,1044958273215299768),(1173,1477236208819634246),(1174,68727664812126),(1175,436895898468384788),(1176,626473226597592430477972045996),(1177,116561924366473),(1178,2924873),(1179,8560320698774942154901),(1180,860289795288826018),(1181,21542125588),(1182,34088081866772),(1183,117661570228358),(1184,130304812990644),(1185,18790645765),(1186,117659019255903),(1187,963862687623422044),(1188,137454121820307),(1189,68725987049559),(1190,8389402711),(1191,12416614452),(1192,14020088513050473963612),(1193,16912982191),(1194,188023401275423),(1195,1044961022799618212),(1196,169328750534676),(1197,1720443784515035223),(1198,51680603529236),(1199,1603340847750209572),(1200,68725315903541),(1201,127557778972856),(1202,1612356294147891270),(1203,15237506057473788264470),(1204,140752589611192),(1205,1720442135448969310),(1206,1531292598487629844),(1207,3137895),(1208,1612349146651205719),(1209,132506252148905),(1210,132506655137976),(1211,12819210398),(1212,127008962560166),(1213,1715940185089040446),(1214,196271215165548),(1215,138551284441260),(1216,12617949317),(1217,1013430327178879174),(1218,118761685827731),(1219,8389304402),(1220,68725315903508),(1221,3023129),(1222,2535563671855448907461402672087084),(1223,109413756452999),(1224,131957435981998),(1225,3984951637364395507720),(1226,945823066051981443245023969324),(1227,25502392405),(1228,1603343596529541197),(1229,1612380483202375778),(1230,72544109506585374886314150),(1231,9335137999113988718760),(1232,8560320698774942154884),(1233,563009332754137141),(1234,1044936280432255139),(1235,3984951637365872042066),(1236,83022792695940),(1237,3023169),(1238,77379554463065167451390111),(1239,77380144799408473029337248),(1240,1711436586065731685),(1241,1135024764445753439),(1242,101167015452695),(1243,125908578402473),(1244,1441321209106374676),(1245,131406002446470),(1246,4612122914325990129684),(1247,1031444175731146949),(1248,1080990368634101844),(1249,1080981565830127687),(1250,1040432680938946695),(1251,1873557925038669862),(1252,828761848111349908),(1253,208915598884949),(1254,8449437547608159715461),(1255,111229698831740012277276752),(1256,101167217893526),(1257,77380587593332631719747760),(1258,5192893616968946859784893688610984),(1259,1612349146651205670),(1260,101165136601127),(1261,8191322751510926114975),(1262,1612345298226176038),(1263,1139531664621265005),(1264,68916889267328125742186644),(1265,1080961229026295973),(1266,8389320789),(1267,71335183677961894102442152),(1268,1657386790648406055),(1269,8560329705974331129990),(1270,175929444253743),(1271,8523413693228685508742),(1272,210015110225951),(1273,1135032458745126981),(1274,125355601207437),(1275,53332421550142),(1276,23623114843),(1277,1531279404482338836),(1278,1720437186371412047),(1279,15238096099399221125207),(1280,8117540287063797440645),(1281,1139534415213011140),(1282,1612350795918647366),(1283,226505100009522),(1284,623994323909329235074583462020),(1285,17181769897),(1286,13134644792563942072388),(1287,1585335794821406800),(1288,25503432811),(1289,208915598811237),(1290,14020660528483910164564),(1291,1711436585461653596),(1292,446468079719961639672241948649216935002116),(1293,210014908588079),(1294,307042983687519092713074475057),(1295,61147003104704680988997221355635703874),(1296,13209309965288424849455),(1297,1603340847884836932),(1298,119687567288490562035482690),(1299,25636462686),(1300,13577884562641187070032),(1301,1612345298225651719),(1302,202317723697199),(1304,1711436586065633325),(1305,2621499),(1306,1477234009393643528),(1307,108312969494662),(1308,25502392427),(1309,1126026915805282482),(1310,29140413759508),(1311,968378385436033183),(1312,210014103388219),(1313,2271899778577775274351287710793772),(1314,1085495069049110703),(1315,981902380337037398),(1316,3547198),(1317,1387164214124453908),(1318,1044958273215299753),(1319,53332622876703),(1320,1477236207812411397),(1321,1715930838434857028),(1322,886432171481282684980134993958),(1323,8486457132696183562389),(1324,8412688192243149996164),(1325,103366241099924),(1326,4160913416),(1327,1134993975838253151),(1328,1026924081281597608),(1329,68725987049503),(1330,210014103625815),(1331,1026940575633998021),(1332,14942340134597927993410),(1333,8389402655),(1334,14610298741271156064322),(1335,227057339318334),(1336,120960709206164),(1337,1585335794821480533),(1338,103366442524835),(1339,436900846270316552),(1340,563012082741321825),(1341,69823657410009289765077124),(1342,18790662151),(1343,130307430326404),(1344,1612345298024800335),(1345,126451421151299),(1346,7674638256168252850309),(1347,1531279404817883141),(1348,4564077015301645584507787325751447),(1349,138555311210687),(1350,981902380739747991),(1351,193520556818449),(1352,139103322177720),(1353,752169864831754341),(1354,9335178533710866424028),(1355,9335065929974743072916),(1356,9445872513900143747292),(1357,1914160141344555088),(1358,8486358059002610696360),(1359,3579091739248268337174),(1360,138549740183645),(1361,131404995559591),(1362,139104395919544),(1363,8523292079546675937377),(1364,69521204589670402033369222),(1365,1720563081526566943),(1366,1612350795918622799),(1367,1720437186975506463),(1368,4169459609949858037808),(1369,1139537714418983060),(1370,8892375604550803300525),(1371,1071984270166999137),(1373,140753663467704),(1374,129757876101316),(1375,92369648279684),(1376,972895731307823254),(1377,959366237707739270),(1378,127008962560135),(1379,139104396026040),(1380,7010591508208876167300),(1381,130857387728993),(1382,140752992379064),(1384,307042983687519092713074475045),(1385,6936846556150277352341345514569732),(1386,33249260510085932839911446),(1387,16175005865),(1390,9445872506202488479932),(1392,77380144799410672119685280),(1393,972895731307823239),(1394,1603340847884836900),(1395,563003285842878486),(1396,990910679573217413),(1397,53332018757654),(1398,18790916118),(1399,153937466523655),(1403,70126147164355531113824388),(1405,77379554490087314904318097),(1407,972895731106570390),(1408,1531279404348096565),(1409,1139534415078768788),(1410,972894631594926228),(1411,140753663484120),(1412,140752992379096),(1413,999917878962176135),(1414,122060220833927),(1415,132506722246871),(1416,70126147164364328817426564),(1417,71335183677961894706487477),(1418,9445746396616225063007),(1419,12080816263),(1420,1139543212782297220),(1421,18790662161),(1422,188022998622275),(1424,169330495414325),(1425,202317723713553),(1426,127008090030249),(1427,495449291633590334),(1429,999919528296767638),(1430,8560329682881567031432),(1431,139104396050648),(1432,139104396050616),(1433,9335065929974743187652),(1434,1040432680939102358),(1435,139104396042424),(1436,15369699497),(1437,841876607264434112860651143188),(1438,981901280825409620),(1439,140753059455189),(1440,563009333559541845),(1441,71335183677961894102401192),(1443,1157541660789178452),(1445,127008962560169),(1446,16980517033),(1447,1720435536634175550),(1448,139103322169528),(1449,1657386792662081584),(1450,1008926177124515936),(1451,1040435979876712617),(1453,17181745321),(1454,122060287959187),(1455,8560118009301034123397),(1456,1153060608667254963),(1458,125906699329705),(1459,119687567288493311217205314),(1460,1008893737839919200),(1462,8117526774614708363397),(1463,115465624470698664615796830),(1465,1044962122311188615),(1466,169330495365139),(1467,18790645777),(1468,1720443784716410942),(1469,1860055373164896318),(1472,855785095612850311),(1473,1477237308465479748),(1474,126457663250599),(1475,626473226450000462390811525308),(1477,8191327264456402321558),(1478,104465954152614),(1479,1860043277261791294),(1480,229253879201845),(1481,1135026966690889852),(1482,1085493419445690537),(1483,1085493417432424617),(1484,119860593524904),(1485,13209192871697911955479),(1487,1008905279020638229),(1489,1603338098971279396),(1494,1842018981268070406),(1496,17181761705),(1499,196823924138091),(1501,228703116754952),(1503,1616854395545960510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695858,get4 s2695858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d542d287270e55 0x27e3ea814d013e 0xbc421f89f91449 0x9be0e986c8829b) (w 0x16542c881f51281 0x2cca0adc15b0466 0x7dc11942f1854e 0x1f6c3f882008737)) (q (w 0x2bb42ec85d710ba 0x1fd23eac0a10e4f 0x227224dc4d70936 0x2ec40d47f18a7e) (w 0x1fd6115822d0292 0xb2a419c38508ed 0x15bc54c42cb9026 0x2af427f8385137e))) (q (q (w 0x204e2b584d71596 0xe2a1c2c38508fd 0x26d44ee489d8a8a 0xac43ed886f073e) (w 0x25563ed89549283 0xa0c3f984dd13c1 0xfec57482f0936b 0x278604280b485e3)) (q (w 0x212437b85431625 0x129c26b8a99158e 0x21262a282f08def 0x165453f85451665) (w 0x289610680b315ba 0xcac02e807b0d91 0x114c4c98029005a 0x1304292828d14fe)))) (q (q (q (w 0x26d43f98a97068a 0x191436e499387f6 0x114c1ac8409085a 0x137429182f11732) (w 0x14ba141c28307f6 0xb6408a819b0a12 0x15c40c382f104a6 0xa0c56e8a950a8a)) (q (w 0xfec15889930126 0xeec2b5855908c2 0xa0e1dd856b0e72 0x1ea0f2c34503c9) (w 0x114c08680290656 0x7942928a7f04d6 0x1fcc54b8345022e 0x289208bc3fb136a))) (q (q (w 0x137c08b41e587f6 0x123c08a8848822f 0x129c47e426b87f6 0xeec1fd84728657) (w 0xbae175828888e7 0x153a26ec1e302e5 0x27c3a744df951a 0xcdc1f384408a4b)) (q (w 0x1fce0cd81e68c8b 0xe5e25d8537072d 0x1bf225dc89d0b29 0xe5c39c489d94ea) (w 0x14ec5cd839e9327 0x29924dac7c10562 0x19dc31d4a2589de 0x26d429b83610bf6))))) (q (q (q (q (w 0x289c43787db0f82 0x28ac3e943618fee 0x12c42598a28936b 0x29404b85be9453) (w 0x1f6c40187c09457 0x214c0938854945f 0xbec17b847690a7 0x10241cb485586a6)) (q (w 0x294602d8a5094eb 0x172e15883630b95 0x1bee37d89430b75 0x1bea4a1c2351719) (w 0x250a546c0c5017e 0xe5c39f494382a6 0x1cd439c8945152f 0x21bc2e54a99872a))) (q (q (w 0x16c32f85cb8fb6 0xac4456843f00b2 0x7542dc860c915b 0x49412f82630b73) (w 0x1304236827304f2 0x140c4cf460d8b22 0x63c0ed83a90a66 0x11620edc6f903c2)) (q (w 0x288c06f8a4b0f0a 0xe2c1c6828d0126 0x1fd20f0c46110a6 0x76c0f085570e3a) (w 0x15142a385710ade 0x19bc21d83d10c1a 0x187c2eb86110cbe 0xcdc19f83610d92)))) (q (q (q (w 0x251423088ad065e 0x1ce439d87370e5a 0x76e28583950aee 0x2a620f0cb8f1129) (w 0x2a620edc73503b6 0x76e39581db0b4a 0x76c2d482830e6d 0x1e421a88768507)) (q (w 0x76e0ed8283095e 0x1fd44a0825b1129 0x1cdc208823703de 0xa0e39c81db0e6a) (w 0x23f21b0c25f1099 0x9b40f286c7022e 0xa0c1fd81db0776 0x27a08bc2830b4e))) (q (q (w 0x169408b84a104b2 0x55c56188b683b7 0x8dc0f780c70456 0xa0e08b825b013e) (w 0x251419e8825087d 0x1cd414183950e7e 0x79404f41db83b6 0x169c1dd826d1566)) (q (w 0x19c208bc1db022e 0x8d40b641db8526 0x1edc19e8a2883cb 0xea65c282308507) (w 0x288a22cc0b31399 0x5c315450390c2 0xeaa2abc013001a 0x1682306c365076a)))))) (q (q (q (q (q (w 0x8c45c5825b0812 0x1c760aa859c8ce3 0x1cea412cb4d0e75 0x214e2d383b90a82) (w 0xa4c2e948778f22 0x22563ee857a8ba7 0x174e2e9888b1421 0x2edc37782ab13b5)) (q (w 0x18a443786150906 0x8e42bd86b70d56 0x12cc25b84b10e76 0x1af225ac7bb096a) (w 0x99444ac59d112a 0xae41d880d30dde 0x12dc25884b50f5e 0x21dc3dd83b90966))) (q (q (w 0xfcc53344b58f22 0x18ac574829f0546 0x1a443068b0d1512 0xa7e1dc871f06ca) (w 0x12c443bc26511d9 0x225245bc7bb096e 0x2c2c2a6823304b6 0x12c431580d5009e)) (q (w 0x13e5ae84b3096e 0xc1417d855308a5 0x814091847d08f6 0xbee11b87510152) (w 0xec45c5869b1709 0x172417d447d8772 0xa8423e857b0d6e 0x20c459585490aae)))) (q (q (q (w 0x13c45b86ef01a6 0xa7c3c185d30f4e 0x12dc25883b916ba 0x214c25a87910f76) (w 0x18a430a404f8f22 0x168417dc6c5053f 0x1bbc259847d84ca 0x1e4402784090856)) (q (w 0x33406a862a809f 0x1bbc069822c896b 0x289c2ce841704b6 0x58a2a9c4b3096e) (w 0x2744117869b0956 0x7bc11b83b712c6 0x22d45b2873a82c7 0x155e38f823713a2))) (q (q (w 0x34c377841708f9 0x11f63ce84b30aae 0xc443c1829315d5 0x8d40f780bb096a) (w 0x275c4b785528aaf 0x2cd411787af0292 0x1cec11a85570ba7 0x7bc259847d0f4e)) (q (w 0x174a23ec7910f3a 0x2d043c145578966 0x12d43778311082e 0x1cec11a855701a6) (w 0x7bc3c884b10f4e 0xd941518b6c8623 0x2d043f1878307a2 0x34c25a86ef082e))))) (q (q (q (q (w 0x246a25ac4b70962 0x1e0c04987f707c2 0x8dc0b189c90aa6 0x12d40f7871f0962) (w 0x1e7423e87bb0622 0x19fc5db41638f22 0x8bc12d859d0d7e 0x8e425984b7045a)) (q (w 0x1ebc25286a88623 0x2d343db833d102e 0xedc3c189030f76 0x15341d983af0812) (w 0xc4625b83110a96 0xcf440b447d81a6 0x12b43db87af096b 0x22422a9c4b7094a))) (q (q (w 0x1eec5a687b7067a 0x258c3c180a91682 0x105c18880bb0aa6 0x1cec11c847d0dde) (w 0xde2188c7510962 0x1a6450f447d9142 0xb4c47489270cca 0x1dac25982d505a2)) (q (w 0x20941f187b7067a 0x4443c189030f76 0x102420b86ef01a6 0x204a168c2ab0ea2) (w 0x12c420342d38b4a 0x249414142d5896e 0x20943db833d087e 0xc4416882d50f76)))) (q (q (q (w 0xb4605480de8507 0x13c3ce81630505 0x130c5a0404f8f22 0x1e8c2d587be82c7) (w 0xb5621686188507 0xeb41d78431057d 0x101e1f488388623 0x15dc4f887f91429)) (q (w 0xe9c4c7893e896f 0x125424b822f09fe 0x22c12180ec8aa7 0x148c597408b81fa) (w 0x164416e82e306aa 0x3f62b783f501db 0x3b21aac9ab0a29 0x115c08584530ade))) (q (q (w 0x88c24a40ed87ea 0x2cac04585948aaf 0x21e41fa84570ade 0x3f61a880fc8117) (w 0x13bc288829f0d3d 0x13a43ca8b090f1e 0x164426081a501fa 0xb7404586e70b2a)) (q (w 0xfd4229832f0ade 0x21a045c07901da 0xd9c35283cf0486 0x1cc2043c3f50ade) (w 0x1564291848f0956 0x1654043859108a6 0x22c07683f50ade 0x22e0298232810f))))))) (q (q (q (q (q (q (w 0x3b63a380790e91 0x1c2207ec05d0d9d 0x1a92121c70d00f2 0xd941da84f1016a) (w 0xb763e68a22853f 0x18e5af806302e5 0x23321dac2931445 0x1f342cc837b0982)) (q (w 0x1e459e437b903e 0x4c15f43cf948e 0x10a457d448f863a 0x174e21280868a47) (w 0x186606a80cd0509 0x1a96232849d0925 0x1dae4df83f90715 0x162a3d3c3f11099))) (q (q (w 0xdfc1bc80370042 0x121a3f1c0df01ca 0x1a2c26a403b8076 0xcec43d44d58c12) (w 0x1a2e24e847a8677 0x55c33381c70155 0xa54415481382fa 0x209604280d6852b)) (q (w 0x10d41de8ad70e61 0x214e0c68787072a 0xef43c0809b0e61 0x214e4298395086a) (w 0x1e0445a867b0f11 0x1c240a48153029e 0x21e418c822a90f3 0x1c244c081331192)))) (q (q (q (w 0x247218cc1ef0472 0x574117812d10f2 0x21e60f782390e12 0x21e406780c90c79) (w 0x1f243c043198632 0x107c25b83970f12 0x17b43c383190dca 0x1dfc39888530efa)) (q (w 0x8e42528b2c8633 0x270425681708f93 0x118440d8ad50292 0x38a43cc7810562) (w 0x282a07ec1e301fa 0xba40b4487b8b4e 0x1e242f687871123 0x200c457487b90f6))) (q (q (w 0x1a0c2e486571007 0x77c13448958d0a 0x21ec3be48b796be 0x29f42df487b8f02) (w 0xd8c457899905ae 0x10642eb866f0cae 0x2b5415b89670d06 0x12b43c389c102d2)) (q (w 0x1e0c3ac801b10f6 0x1e0415884610176 0x77c256817290f7 0x21e456a81471382) (w 0x33c02386e5083e 0xac443d863d02a2 0x214c3bf878108c2 0x2ec18c87310472))))) (q (q (q (q (w 0x884030863c90f3 0x50c37286cf019e 0x1594261825b10ee 0x152c3c487870456) (w 0x2ec4488809f0b56 0x2ec43c84a502a6 0x214c3be83950e12 0x1dfc18c87310472)) (q (w 0x16c02c85be80c3 0x22bc4cc82d701c6 0x175c337865706c6 0xadc4b386830832) (w 0x1e1c4e0816915aa 0xac423087830eb2 0x1df44b980e38f02 0x107408c41438472))) (q (q (w 0x15ec44987c7056f 0x1b3e20e87d086c7 0x1b0452883970b7e 0x21bc34086350d26) (w 0x1e1c4e081690d06 0x50c05f80c50bda 0x18431987810562 0x1dfc38487830eb2)) (q (w 0x1cc4429877d072a 0x27045a787d080c3 0x50e3c187590f0e 0x2d343c4856506c5) (w 0x1f7434986c10286 0x277433e886f0d02 0x8b4117825b0292 0x7dc11c87590192)))) (q (q (q (w 0x248429541438902 0x13b407ec5d701fa 0x25042d584ad0292 0x107c071881b15aa) (w 0xac40a186e50186 0x1df43bf848108c2 0xc64398823910a6 0x1e1a0a1c06103ee)) (q (w 0x16ac3c486e5096e 0x18cc5d8809f0192 0x29421b1c3950e12 0x1e1425bc6830c6a) (w 0x1d643c380e302d2 0x2e6a071c7810562 0xac42308785096e 0x250407e44b78bfe))) (q (q (w 0x8bc06486e5083e 0x27744b8814909da 0x16ac25684b7112a 0xd8c3c0814301c6) (w 0xc643a3806103ee 0x214c3be87310472 0x1582030c77f0eb2 0xbdc18740e38772)) (q (w 0x1f6c40140fd85b2 0x37c2ec85d710ba 0x48424b41438142 0x16ac583430f823a) (w 0xd8e2538af68633 0x90e1368b510485 0x67225bc49d1339 0x444f5419d89ae)))))) (q (q (q (q (q (w 0x108a2dfc121023a 0xd3422a424b8496 0x48408d84788bff 0x2a0415782c49007) (w 0x214e1af8378858b 0x259a43cc31d057d 0x1fdc2778b7900fa 0x48408d895680fb)) (q (w 0x225623c84eb10f7 0x18da466ca690f71 0x5406988870472 0x105c36d80110016) (w 0x5400584110cba 0x129431b491b8022 0x2c00a84951243 0x220c090811d0022))) (q (q (w 0x220c42c86689107 0x246c21f865f0fee 0xcf4008800b002a 0x246e5bd861e9107) (w 0x47c1328a3f0db5 0x220c08fc25b023a 0x24944f78636924b 0x4400580150e32)) (q (w 0x1c660c68121023a 0x2c38c811f0cb9 0x47e4418011002a 0x225238cc18d0cd1) (w 0x220e090811b02fe 0x80a44ac2e30ae9 0x49c42e87cd12be 0x4742858918824f)))) (q (q (q (w 0x115a090c1850242 0x159425f420385f2 0x544908120897f 0x2272090c0110016) (w 0x5fe0c5817f04ae 0x13bc2b287fd0a25 0x96c520418b8986 0x8e40d088730fee)) (q (w 0x6a40e880450d56 0x19ec0c588091362 0x1c7c17484ef0aca 0x5437c81210cd2) (w 0x48639480110016 0x1c5444184ab0c6d 0x2c00a850b0242 0x8e437c41218022))) (q (q (w 0x48408f87110486 0x48616c8506823f 0x284a0d0c3f308ad 0x74c13c42438fba) (w 0xc8e191893e84af 0xeca38ac3b90755 0x248455b471f81a6 0x6dc2d0866909da)) (q (w 0xcf421f865f0fee 0x1b8c132828b082e 0x169c2a086368ffb 0x12943e548838772) (w 0xb06160846a913b 0x130c5028461108e 0x157c2b284ab0c72 0x1af435f87cd0cfe))))) (q (q (q (q (w 0x8e444e8669036e 0x1024441863f0c6e 0x1ff45aa83b90e2a 0xb8414382e70dc6) (w 0x1ff608f828905b6 0x19a442c89d91149 0x1fdc08f8239113a 0xcf421f865f0c6e)) (q (w 0xecc418840916aa 0xa1c17387fd01a6 0x47c14482db05c2 0x26405385ba8ffb) (w 0x124c0e185068133 0xedc1c741c3892e 0xa4c1f7850c9063 0x7e405a450d8986))) (q (q (w 0x211e25281c2816b 0xb84143828b0a16 0x12ac4594859823e 0x291c42c87189107) (w 0xb9c16d82e10ffa 0x2a4c31c4719823e 0x215c54584ab0456 0x2d5413683bb0c7e)) (q (w 0x19a40f7854f0e32 0x8ec074863d10b2 0x291c144862b0516 0xb9c16d82e10ffa) (w 0x18dc315c1f9023e 0x1c644b0868e8e33 0x1ff452380790c7e 0x47c17382db05c2)))) (q (q (q (w 0x291c448866890b3 0x18e417382e10ffa 0xa1416d85771106 0x211c285828b023e) (w 0xa2c08f82e1050e 0xeec59948478a16 0x27c334818d16aa 0xa2414288470c7e)) (q (w 0xb6c17087fd148e 0x18f438c811f05ce 0x237a16dc63710b2 0x10a4585471989de) (w 0x21662128b0a908f 0x269a1cec5370739 0x15e62bc85370a6a 0x220e23081af1441))) (q (q (w 0xe3e582880f071d 0x11ce1dd84730d8d 0x172a26ec4ad09b9 0x11022e5c05b00b2) (w 0x203e19b86c787ca 0x11da44ec0331145 0x237e25388a389b2 0x184a48cc42f1655)) (q (w 0x26c2309c40f0662 0x1acc0ff89218a72 0x2b9433c86750b92 0xd9441846798986) (w 0xcc0178830924b 0xca41d5402f86ca 0xca41d848318926 0xfcc0064927864a)))))))) (q (q (q (q (q (q (q (w 0x2024a0c89d07f2 0x2b82080c07b0202 0x284102495787f2 0x8cc0b3806492bf) (w 0x25dc007807300f6 0xa7c0c3810d0336 0x2d84440857104a6 0x29fc1fd85910b32)) (q (w 0xc0c17b82d909e2 0x10ac1d78a0305e2 0x2caa039c365075a 0x16ac2294167884a) (w 0x11943454253868a 0x19ac2d7866085e3 0x64e0c982048b5f 0x1a2e1a6834711a5))) (q (q (w 0x10f2440c265112d 0x1ac4339846b0a76 0x21b4119443d92a2 0x121424181490556) (w 0x1d540c68524890b 0x21b63ab8ac70a4b 0x21b408b8b4d0a49 0x253c3ab839501da)) (q (w 0x21b62568b2e8a4b 0x105c08880d30dbd 0x14943a48b270812 0x1d542408705067a) (w 0x14943a483b710da 0x2e04188486d8eae 0x99436f823901a6 0xedc1b2886d04b6)))) (q (q (q (w 0xc4624085250e92 0x3cc06f840d01d5 0x197c2f085eb114a 0x28c1f188e90cd6) (w 0x1ee42f1826504be 0x57411881910292 0x8e45a680d30eaa 0x1bf412d82650dbe)) (q (w 0x14943a487570ea2 0xdda075c3110e8e 0x290429b884d051e 0x197c40f87f70fd2) (w 0x11040e881cd0cc2 0x2c9c20a89f71562 0xf8c2f1c33d09de 0x1d1c3a8874310db))) (q (q (w 0x242a075c0eb0622 0x139a078c28d01e2 0x3c43a684c10a06 0xd2420086af0a66) (w 0x78c3a3843505b2 0xd261a789d281e3 0x78c1a480f111a5 0x242c28188f881e3)) (q (w 0x1d5c26084d7100e 0x61c284434f8eaa 0x3c417187130a56 0x120421a81e30692) (w 0xcfc0e08b7681e3 0xd3c07886cb0383 0x169425680a307c6 0x1d1c3ab80eb0eaa))))) (q (q (q (q (w 0x273c48540eb8622 0x207c34c84e7051a 0xf8c47486610cca 0x3c619e80eb0e9e) (w 0x3c43a383b70135 0x14943a480eb0e9e 0x264405540eb8eaa 0x2c9a078c3a71026)) (q (w 0x2d340754311882e 0x11ca075c72b0eae 0x169c278807313c2 0x1502039cb510772) (w 0x1d2c3ab85a70772 0xe5a1a4c72b01d6 0x12b43aa826b162a 0x3b41dd83fb11fa))) (q (q (w 0x11a439583490e92 0x3ac3a587570b4e 0x1b2c0e9863084d7 0x102404384530d16) (w 0xfec1958755072e 0x169c3a480ed0776 0x1d34075874b0eae 0x12ac39540ed84d6)) (q (w 0x1d3407683b90ab2 0x3ac3a585a704d6 0x129439540ed8eae 0x27c3a483b90ab2) (w 0x1d2c2d380ed0e9e 0x23ba075c75701d6 0x150439540ed8aca 0x9ae47d88f883a7)))) (q (q (q (w 0x1f6244814900f9 0x132195c0d30d21 0xb04404404d864e 0x1aac358886f0ce6) (w 0x1fdc42242c188c2 0x58c21c874d0cbe 0xcf4075856507c2 0x2544422874c8693)) (q (w 0x198432f87dd0fee 0xd3e07585650706 0x1d3414b805b0599 0xc6c454884515a6) (w 0x197c33187db0fee 0xcf42b287510e86 0x3ac1a783d507ca 0x23e0478248859b))) (q (q (w 0x1d1a18dc4a70ab1 0x14ec52943498692 0x242c26188f712a2 0x14c191434f8e9a) (w 0x127423286a5092a 0xe0e3b588d28647 0x192a244c7230881 0xeb2281c05b00b2)) (q (w 0xd941d5450981a6 0xfa43a54525876e 0x21bc3fb87bc8a57 0x9942d0467389de) (w 0x89c1d9468b882e 0xaac24142278a9a 0xeae1ac853b0756 0x10e229dc2630c11)))))) (q (q (q (q (q (w 0xdda21cc4150662 0xeba053c0a70b16 0x33411743778576 0xb7434a469183ee) (w 0x1a964a787ea85bb 0x1caa357c2e91011 0x2ce43a647138136 0x1c5439582ab0d5e)) (q (w 0x1a942d6875506ca 0x1d3c38280eb0aee 0x1f3450646af8e26 0xe2c35e874d051a) (w 0x10a422287930706 0x1d3c3578409084a 0xd943aa85ad0e26 0xe0e35280eb0aee))) (q (q (w 0xe0e1c18ad70e55 0xa1a202c4050b45 0x14945868111010a 0x128c0b785b2884b) (w 0xedc1c1416f82a6 0x128e53481788707 0xedc574842514e1 0x228446d45b386ca)) (q (w 0x1f343ee891e8d4b 0x1c160e385068d5f 0xb7627782dd0a25 0x1c4e01683030549) (w 0x1dae0db896f1409 0x10743dc82f50c15 0x20ac2ce857b0afa 0x17243fb86b714ca)))) (q (q (q (w 0x18f23dec5650c22 0x201e0428025008e 0x66e120819b1271 0x1c84464481382d6) (w 0x4cc0a98235094a 0x75c120813c8e43 0x12940b648458e12 0x54c4a18235108a)) (q (w 0x22864d4816a908b 0x2114450819b0279 0x54c4a182350e12 0x1dea422c72109e6) (w 0x18f406a88a180c2 0x13cc11a81f1010a 0x6ec42281350266 0x6ee38489430336))) (q (q (w 0x1d22070c13901c1 0x34c59a42358142 0xaac41d8a3e908b 0x34c1d683b10a9a) (w 0x2f4060825c9077 0x3061b78898817b 0x7bc10982230b81 0x119409d89a084bb)) (q (w 0x1d7c0e3823286df 0x26ec24b45c182ae 0x22661b6800f08ca 0x7bc120821f0425) (w 0x1f1410589a09153 0x1514004846503f6 0x7ee046836d06d2 0x7ec45488990929))))) (q (q (q (q (w 0x24fa044c4650112 0x8cc19281fb819a 0x91c0078497092a 0x11940f780890a9e) (w 0x1f1410789368417 0x82c12e80b1010a 0x153c1248245048e 0x2260f784650112)) (q (w 0x69410b80b106dd 0x55c0c7813b08f2 0x5400481ef08ca 0x136c382420b8112) (w 0x8bc0c7820f08f2 0x7bc04285c10466 0x125c1928089002a 0x83e232820b092a))) (q (q (w 0x4ec23c81a5042d 0x63c0fd85c0834b 0x1254192820f034a 0x54044820b092e) (w 0x2260f78465001e 0x7ee09f89371399 0x85c0c783711095 0x24fc49b84db05c6)) (q (w 0x82e003813f08f2 0x46c08f819d0e49 0x93c0c7420f8e52 0xa840d2821709d6) (w 0x82c23d8479126e 0x4740ac8287027e 0x119424a84930ebe 0x692105c08903de)))) (q (q (q (w 0x7bc232813b126e 0x125c11b898e834b 0x9260f7846502b2 0x11dc12ec51b04b1) (w 0xa1c17082850386 0x82c04484650492 0x92411b81fa8493 0x11e20fdc1ef08ca)) (q (w 0x46c08f872504ba 0x7ee232820b03f6 0xd9c4df88a30025 0x14411982470a9e) (w 0x63c0f78491127e 0x16fc2328a45156a 0x18da105c4ff03f6 0x9260ac8247827e))) (q (q (w 0x97623d85b50509 0x56412e8b4b0491 0x1194044820b092e 0x972105c1fb0b7e) (w 0x124c0ac8287027e 0x16fc0448465092a 0xb6c320424983f6 0xb8612e813f05b7)) (q (w 0x125c02885c11321 0x7bc23282e102b2 0x9240fd85bf0112 0x91a0fdc2490416) (w 0x1194044825d026a 0x147c0f286368417 0x47c3928803092a 0x82c005811b023a))))))) (q (q (q (q (q (q (w 0x2dca0f2c4650112 0x13fc275420b8576 0x85c23c800d049e 0xa140188a370542) (w 0x91c23d424988ca 0x6940c789070492 0x2d2c249830f02ae 0x79404481ef092e)) (q (w 0x91e23281fb0416 0x55c280858909d5 0x241c1b5818f0a9e 0x24dc1508217001a) (w 0xa1c09f847b08f2 0x79404481ef034a 0x91c15c84650416 0x21ec588408983f6))) (q (q (w 0x794044800b0236 0x22623281fb0416 0x236208fc11f0e49 0xb8c283413f86d6) (w 0x3544e241a58aea 0x7ee06986dc83cb 0x1cca044c49d0111 0x1ea10bc73100f2)) (q (w 0x2af2123c071068e 0x2e62124c3070606 0x672127c3f307f2 0x67626b82610e36) (w 0x138404c835f0aa1 0x16402d85f10bea 0x29e053837e84bb 0x6d63e381b51055)))) (q (q (q (w 0x41a130c42b0655 0xdac42c41078216 0xb862d384728577 0x20c2183c4b109a9) (w 0x119425b430f8572 0x3f618080fc864b 0x5ba195c2ad0c25 0xa04381416f8016)) (q (w 0xdbe05487568503 0x27c21f9c00d05b5 0xcdc3d842fb85f6 0x3c06687a887f3) (w 0x12462d48adc88e7 0x26b225bc4a7161d 0x244a101c42b0406 0x10a422a44d58a06))) (q (q (w 0x2e540c744e1868e 0x1e4a280c54b03ea 0x1d43c445898fee 0x68621381a080eb) (w 0xbe622b82f908b5 0x1eec42b83bb00e9 0x1b3a03ac7970e82 0x1b0452883970f0a)) (q (w 0x21bc34086350d26 0x1eec0b484ef0d06 0x1efc15887ad0eee 0x129425584ad0f6a) (w 0x1d63cb874100ea 0x3a440f80a91675 0x1eec45786510532 0xa6440540e986b6))))) (q (q (q (q (w 0x1d043dd80e90f6a 0x5a63cb80750f12 0x1f443a9853b0b39 0x1a0432b86c1073a) (w 0x12ac3d689710d06 0x10740ae88570322 0x259c34983971366 0x1ca43bb87bb0562)) (q (w 0x2c943da84ef0f2e 0x5a41dd85610f7e 0x1e2203ac0750e82 0x1ed403a80bb01d2) (w 0x3a63cb87411016 0x1d0407483bb0a81 0xf2c0a1875681d3 0x26cc06780c90c7e))) (q (q (w 0xeec59287b5072e 0xa0c03a80bb0e82 0x1d63cb80e9086a 0x1eec03a82990f11) (w 0x1d63cb80e90e82 0xaac13986730c3d 0xee457484450e2a 0x98437a826506ca)) (q (w 0xaac30c83ae81d3 0x1024222876b0716 0x1bd40748a59084a 0x1efc394836504c2) (w 0x2c943da896901c6 0xee42af84ab0f5a 0x252074c74100ea 0x154447b80f70786)))) (q (q (q (w 0xbb42c585ef103e 0x6c13286c50d7a 0x1ff437a81b71726 0x35406984090852) (w 0xebc38a89850176 0xaac15782b51306 0x2561dc87770f76 0x9742c58b010251)) (q (w 0xb24262833300b2 0x18d41da8a511256 0x19f4341881f0f9a 0xdba0b4c4611012) (w 0x37212ec0930226 0x21cc05d89e90586 0xed40a484c710ea 0x19d434c89d70ea6))) (q (q (w 0x19242f0886f0fee 0x9742a8864d0c86 0x15341ac85b10ffa 0xad41558095130a) (w 0x3a43c489f302d2 0x157c25587ad09de 0x1eec3bb80e30f7e 0x1d41dc8b250f6a)) (q (w 0x1d63a082390e82 0x25640f87cd1039 0x70a071c2370c59 0x24ec45340e9927e) (w 0x5a605d80d30dea 0x154a12ec0bb0c09 0x6343da428382a6 0x1eec02087408533)))))) (q (q (q (q (q (w 0xd741af827c8083 0x8ba13ec37f06f2 0xbf4035436f83de 0xbf61f1878880d7) (w 0x1b1a1bfc9050875 0x103c20582d7066a 0xe0c3a343358eda 0xee40e9439d87c2)) (q (w 0xab61568a3483a7 0x1d3c38084bd0e99 0x3ac42b809b0956 0x3aa04dc3bb0e56) (w 0x26c3a3835b130e 0x26c2f687548137 0x16ac0e9409b8e56 0x1caa0e9c09b0e92))) (q (q (w 0x26c3a483b91672 0xd3c47d8a168797 0xf2c1f7874d0aca 0x1d1c07581d30eaa) (w 0x26e04d87490706 0x3aa0e9c4171195 0xd3e04d874b073a 0x76e47481db0cc1)) (q (w 0x15020e9c26503a5 0x3ac2bb8ad70b5a 0x2c221c1c72b0136 0x1044496439d8b5a) (w 0x104416688dc8797 0x18ca166c09b0e96 0x103e37e872b1222 0x197c25087f70529)))) (q (q (q (w 0x1d2c1a48a730eaa 0xa5607587470136 0x1a3a1a4c66107f1 0x57434881df16be) (w 0x1bf4069823902a6 0x82c213c72b0942 0x1d1c0ed87550942 0xa5420b86df01d6)) (q (w 0x1d2c1c183b7069e 0x109c36f453b8136 0x26c3a5820b082e 0x12741c183b7052a) (w 0x1caa14ac53b0e9a 0x1d3414a85ad16b6 0x3ac04d85770a76 0x76c3a34295881e))) (q (q (w 0xe0c07583b7069e 0x1d22207c09b0e96 0x11943a6840f059a 0x1dd40b642cd852a) (w 0x194c14081e3052e 0xcfc35f863b0d96 0x1f1c57387e50cde 0x1594208849909fa)) (q (w 0x2d5c05d825b0656 0x1bf411c81530c66 0x26c3a587430ea2 0x1cac3a484a101d6) (w 0x1d2a140c7550e9a 0x15941a7809b1196 0x2ec4395442781d6 0x1b7c06987788933))))) (q (q (q (q (w 0x3ac1a7889704ca 0x34c553871e89fb 0x109c20484170dbe 0x12642aa84fd04b6) (w 0x15242a5809b0e96 0x119416682810706 0xa0614a854b08be 0x245a14ac3c10691)) (q (w 0x20da166c331055e 0xad45d6876f0586 0x16440f80a68587 0xd2650785bd0cc2) (w 0x17dc16489350251 0x29c16b8059056a 0x1d0c3a88a870de2 0x3ac166829508c2))) (q (q (w 0x5b2053c09b0e96 0x14b42aa84ed1336 0x11bc26081230a66 0x192443786751446) (w 0x12b40f180a70c86 0xcbc19f86cb0e56 0x242c14a82cd0692 0xd3c20787470eaa)) (q (w 0x1d2c1c18751076e 0x1d3423080eb0136 0x3aa053c2810e9e 0x3ac4a5809b0a56) (w 0x1d2414ac09b0e96 0x24cc0ba40a7814e 0x4c45cb81df01fa 0x34c2d6886702ba)))) (q (q (q (w 0x1b7c25582391416 0x15dc37e856503a6 0x29c140809b0e96 0xa543a483b7069e) (w 0x26e39580eb0706 0x2a12053c85b0b2d 0xfa417e40eb8396 0xa561bb82da8503)) (q (w 0x1e2217ec96512d5 0x279a1a4c7970082 0x2404400434f8a3e 0xf061f7888c8707) (w 0x103e06a80cd05b5 0x1dea213c0a10135 0x11c118446f91fe 0x23fc04d40498092))) (q (q (w 0xda406b862c8933 0x5961f2816489fb 0xbc423c829d09d5 0x147e0a0849d08ca) (w 0x1a1a0cec19d0ded 0x240c04d452b8066 0xd561aa82788a5b 0x172432987f103fd)) (q (w 0x7fe4ad86c50d7e 0xa0a0cec2d30339 0x8e459c82d38a02 0x1274522820f0e82) (w 0x2694169420f88ca 0x291411c8b5b0a42 0x2b12169c465093a 0x28dc12d81590732))))))))) (q (q (q (q (q (q (q (q (w 0x26c0f481f7104e 0x24b21ccc1230112 0x140606680c9120a 0x8b412d871d04e5) (w 0xe6435d82850a02 0x11dc23c80330aca 0x2adc276851b0aaa 0x25221ccc49d08ca)) (q (w 0x1bfc1c48381079a 0xbdc2b28501054a 0x11e42998033146e 0x224169834f09fe) (w 0xd3e24e8465156e 0xef2060c0c1002d 0xa14151800d120e 0x136c26c818f0182))) (q (q (w 0x13fc5228435069e 0x30624e8465156e 0xe0451d856311c9 0x14411983bd04b6) (w 0x3040ac820b158a 0xe6424e8465086a 0x1fdc4ad877a8183 0x15ec2a786ab06ce)) (q (w 0x63c2b289070ae6 0x237c26084db001a 0x13b40608abd06c6 0x2adc16984ff148a) (w 0x26c481849d08ca 0x48c44d40c18112 0x7d40c784db08f2 0x119452280c103d2)))) (q (q (q (w 0x306044809b093a 0x30438483b70b7d 0x22404d849d1206 0xc3452140c1841e) (w 0x208c508857b087e 0x9fc1ea83e50fba 0x7fc4a586bd0d86 0x7fe2b2895b0822)) (q (w 0x28ec1d683c90ae9 0x186451b81f706da 0x6440ff87330416 0x46c09180330302) (w 0x146c23b84791686 0x83c0608b391612 0x22404d84690a16 0x12742328ab709da))) (q (q (w 0x46e15187308183 0x231415183051579 0xb6c24e8465119e 0xe720ffc4651292) (w 0x23c2107c0c1086a 0x6944a4427f9222 0x147c0c0817d08ca 0x201416d43058112)) (q (w 0xef428f817d060a 0x2adc21a808904fe 0x83c060849d08ca 0xc362758b42860b) (w 0x7dc2e081211411 0xedc105840f05b6 0x12742328ab7060a 0x1e1a090c20f0182))))) (q (q (q (q (w 0x1d02182c7bf1206 0x1ec182826f01da 0xedc283806f0392 0x2154124820f156e) (w 0x119424e843505b2 0x9c55e84c10182 0x48415082f1026e 0xb6407480890136)) (q (w 0x1c060849d08ca 0x213c55b406f8242 0xd4a107c49d08ca 0x83c03d42498642) (w 0x12742328ab70492 0x240c08d420f886a 0x28dc01487c90e82 0x1274232806f1166))) (q (q (w 0x48400380090182 0x9fa037c0890136 0x54c59c8b4b01e2 0x30624e84650472) (w 0x1452078caa301e1 0x9dc3128699067a 0xe8c137866704b6 0x79c08dca3b041e)) (q (w 0x11e41ab84c10b06 0x13b451b8029005a 0xef41058acd156e 0x141400484350d36) (w 0x127403780c10112 0x278c08d412188ca 0x13942c1802b004e 0x48455e82f10982)))) (q (q (q (w 0xb641948505044e 0x3c424b81c302ae 0x10d434d8acd077a 0x12742328ab709da) (w 0x3c604480c100de 0x83c137833d06a9 0xac01389e30237 0x13b455e82f10982)) (q (w 0x3040448505156e 0x486232849d00de 0xd5c26081e70235 0x28dc014802d08f2) (w 0xecc282836d0242 0x55c11182d90652 0x2adc27684970386 0x3c404480c100de))) (q (q (w 0xb624e84650416 0x46e08483c702b5 0xcf436e82650621 0x46e2aa83a50236) (w 0x197c3fb868b0db9 0x2464204833d087e 0x4fc10e811b1656 0x2d0c2718505001a)) (q (w 0x2644382817d0392 0x13b401682b91546 0x1bc24e8465156e 0x85c07880890182) (w 0x1cfa016c06f0182 0x88c49340f18182 0xb601680f08237 0xb6a078c0c10e65)))))) (q (q (q (q (q (w 0x160c2c68949119e 0xc3c283817d1686 0xedc475820b06ca 0x119424e80890182) (w 0x1bc04f80f08243 0x2adc01681210112 0xb6037849d08ca 0xb42d28b4d0339)) (q (w 0x126c001402d80de 0x28ea001c089169a 0x82c51b81f706da 0x2ce2037c49d08ca) (w 0x1f5c34f40f185a6 0xb6400380e88243 0xbc445981a30282 0x3a624e8465157a))) (q (q (w 0x1cd20abc8ff0ef9 0x22242bd415b8772 0x6760548565040a 0x2c242d680750e62) (w 0x48c260809b02b6 0x2af40d18141005e 0x174a0f3c2f10112 0x1b4a102c5a70772)) (q (w 0x2a403d820f8682 0x8143d0877d10aa 0x63c0de875f0392 0x342b7836b11a2) (w 0x26c08f846509c6 0x504013802f0056 0xbc40448abd0346 0x79c15c82ab093a)))) (q (q (q (w 0x56c08d869a804f 0x9c24b84930386 0xc32013c49d08ca 0x3409f899102fa) (w 0x87411189790572 0x22424e84650d36 0x56c34d8557081e 0x1274232840f0542)) (q (w 0x59c2d6402b804e 0xa84006411b827e 0x2a4080820e8283 0x169c3d0877d0866) (w 0x279c5a181810aea 0x29ec1b683010a9e 0xb6c15280650ec6 0x46c4df87130282))) (q (q (w 0x47c584869b0436 0x9c044809b0416 0xae415584950056 0x56c232849d0926) (w 0x5f44c888b080cb 0x119423c8b4300de 0x2642037c089093a 0x169c18681c302fa)) (q (w 0x249c03783010e6a 0xac032815b1612 0x22424e8465004e 0x268c3984027805a) (w 0x7fc2a783590136 0xc940d28ac50436 0xc340be81811322 0x1a6c23285a700ea))))) (q (q (q (q (w 0x13045848089093a 0x1e2c04f85ac8057 0xae180802a80cb 0x2b1416c81ff1411) (w 0x6044c88507034a 0x11e45a1803302fa 0x119403285a70056 0xae044849d1612)) (q (w 0x3a2019c5390af5 0x169c3c5406f8112 0x2450440e9813e 0x15d42a781ff06e2) (w 0xb64171830d0302 0x124c0ac821b127e 0x3a4037802b092a 0x12742328b090d36))) (q (q (w 0x23fc398402b8112 0x1be044809b0776 0x1cd2074c0750f45 0x9c074802b00de) (w 0x1e43c5402b805a 0x40604f873280df 0x9e04480270056 0x15ac37b88330005)) (q (w 0x127423285a509ae 0xae1dd87348007 0x26a08dc56510ed 0x13040918731033a) (w 0x3a40448abd05e2 0x27520acc02b0006 0xc8a0adc4790a56 0xee4224844f0a3a)))) (q (q (q (w 0x72c47741678b56 0x15cc0a084ff0a62 0x25e20a0c49d0ac6 0xdc410f82e3107e) (w 0x9540a08a3b049a 0x7d426089750006 0x136415280070012 0x136c0c7808f02ce)) (q (w 0x291404485ab02b6 0x11941dc849d0b7e 0x26c015815902ae 0xe00180e90112) (w 0x9c00183190e69 0x3c40604003805a 0x9fa001c00301de 0x8c42a586a9074e))) (q (q (w 0x215c0a982390456 0x13a45c34009894a 0x2d7c0cd89770b5a 0xedc38a89db081e) (w 0x282c42b8153023e 0x1c1419482e305b2 0x152c59a85490a86 0x240e389910d52)) (q (w 0x9e11c84a50006 0x19404f87710f29 0x664498402b8b5a 0xac3978211070e) (w 0x72c08f83bd0b5a 0x1e3455586ea8057 0x1f343ed87f7037e 0x1baa016c5d90bae))))))) (q (q (q (q (q (q (w 0x218a032c78d0ff6 0x218a044c29306b6 0x1e542e383eb0b16 0x16c1498089009e) (w 0xd401680dd00ca 0x48c0cc828b04d2 0x7c41088093010a 0x117c18587210376)) (q (w 0x1d41dd8b350176 0x47c0cd802b0b4e 0x1aa42a1854b004e 0x71c38282d91322) (w 0x215c004825b09da 0x12940018a0b0472 0x1d44b0809a805b 0x1842528a0b0b4e))) (q (q (w 0x18625288570776 0x96c03084bf0f29 0x169c03a81cb0012 0x1dfa030c4a51416) (w 0xeec030878d13ca 0x215c50585a700ea 0xac0168061894a 0x282c11c811f0336)) (q (w 0xb64276825b10ae 0x1aa42a585430e0a 0xc00481c71322 0x7c2013c027094a) (w 0x25dc0c781470482 0x11c3e580c9010a 0x9c5af816d02e6 0x152c59a8153023e)))) (q (q (q (w 0x240e389910d52 0x9e11c84a50006 0x16b404f82351279 0x2412d802b80c2) (w 0x296c2528a0b0396 0x66c05d80d7010a 0xaa016c009023e 0x9a432a80250172)) (q (w 0x72c01680c90442 0x2ec12d8a0b023e 0x215c0048051074e 0x43a015c4a50472) (w 0x3244bb802308a2 0xac5af8063050e 0x282c0a98239023e 0xc9c18e82d90012))) (q (q (w 0x129442b83a7127e 0x219405587e700a2 0xc11c8153004e 0x23ec2bc4023894a) (w 0x49c3178764804f 0xae02d8297014a 0xf7c2518b910c41 0xb6149833d106e)) (q (w 0x5e42a8835f0b75 0x16402d8629103e 0x10fc455866b0cc2 0xb6149833d005a) (w 0x1f4a030c5e11229 0xf441bd406395de 0x196072876f0bb2 0x23e2019c0330401))))) (q (q (q (q (w 0x130c013c3ef004e 0x25dc4bf8a608113 0x8dc06389c5019e 0x9c398408f83de) (w 0x91c1378278804f 0x254c3f984fd0c52 0x1adc4fa802f1282 0x2324109838f0d4e)) (q (w 0x159456186370af6 0xeec350855f011e 0x7bc39b84c3004e 0x15dc0118003046e) (w 0x23e0e68062804f 0x9842f085c90e66 0x284c36e86b711de 0x1cb439d856510ee))) (q (q (w 0xc05087370986 0x2ae013809b0046 0x109c39b850d0e61 0x8c00180270156) (w 0x2ae1a68b98804f 0x2e611b8b51042d 0x42c10181071731 0x37c36e825b0176)) (q (w 0x1764364861504e6 0x1cc435c88350c42 0xee404d84270e6e 0xc05c8217040a) (w 0x9c03a85a70046 0xeec38b80728173 0x2e408b87330b4e 0x8c001802700ea)))) (q (q (q (w 0x2e63108272804f 0x9e01180270e7d 0x1cfa060c40f0529 0x7dc24640ef8046) (w 0x2862060c40f0182 0x90c31740f1855a 0x7b404b8382823f 0xcf408f80f1017e)) (q (w 0x20e41ea84c30056 0x1464385833481e3 0x1f7434c866b0ad2 0x47e2ec85dd0bc2) (w 0x364281832b0c75 0x23c13c4097812e 0xcd433586290b92 0x130c01580df0f0a))) (q (q (w 0x47c42e8a4a8057 0x3c404b802b0bb2 0x130c41c858107aa 0x1ccc19e809f0e82) (w 0xc39d872d0e6e 0x8dc04d80ef0046 0x1cdc01687308057 0x8c00184270e5a)) (q (w 0x13c11b809b01de 0x18da047c02b072a 0x414574825b0736 0xddc20480910fde) (w 0x34c08883af15fe 0x8c050803d0dba 0xd941db82370136 0x1d02015c02b011e)))))) (q (q (q (q (q (w 0xac39b808f880e 0xae07780230006 0x24639b83e103b5 0x102420b81fb0221) (w 0x159457483d1117a 0xd944b180c1067a 0x130c0488731076e 0x1b72048c7370e82)) (q (w 0x2474069809b007a 0x2ba43f7858f15fe 0x1fac4b180c1005e 0x1cc2017c3b706ca) (w 0x24419e802f0b8a 0x3bc01180030e6e 0x45c047402b8056 0x1d02017c7330e6e))) (q (q (w 0xbc10b873102c6 0xc0158737128a 0x9c39a80ef0046 0x5bc3e540238046) (w 0x1ba4369805501a6 0x18842ec861516ee 0x7e43888b9f0d72 0x12844b186910efa)) (q (w 0x2da2013c23902a6 0x2417d86e9116e 0x128401386330f16 0x54c00187990e22) (w 0x1cd411c8b4d01d2 0x21432a40278046 0x14840cd886514b6 0xae279894303de)))) (q (q (q (w 0x11c14580851021 0x13cc141802b02e6 0x1c440a989430e42 0x8dc2af8b3703de) (w 0x26c39a84a104b2 0x2282013c023004e 0x25d4013402f8932 0xbc03a40558046)) (q (w 0x96402a8239042e 0x8c25085ab167e 0x9c58780270006 0x24b2013c0230942) (w 0x2dd4002402f8812 0x193402d80590b92 0xf8c47a83a10ede 0xa4c0548395007a))) (q (q (w 0x2ec401387370e5a 0x8c25082590136 0x2c1c1db87310006 0x40202ac0231762) (w 0x8c5d884a104b2 0x2145d88740810b 0x2ec4399405580aa 0x23e4818730810b)) (q (w 0x2ec40138085076e 0x96404d8055160e 0x1544a680230942 0x12845264055804e) (w 0x2160118027086a 0x82c2908b5f050d 0x8c2508ab70d52 0x8e43488055004e))))) (q (q (q (q (w 0xdcc04287328123 0x96c0698308810b 0x298c44b86dd012f 0x9c04fc3e1121e) (w 0x79414582828183 0x12840f7872110ae 0x8e40a986910046 0x21142a5809081b3)) (q (w 0x9c06c852c81df 0x442042c0850182 0xf436e80d3005e 0x1cc44b182370136) (w 0x159401380230942 0x2042017c733010a 0x5cc02387cb0162 0x36438688a10056))) (q (q (w 0x7bc390894309e6 0x169425080030136 0x54c11c802300aa 0x2445b87ca8057) (w 0x18cc37380c9019e 0x8e401184a10e1a 0x3bc372400982a6 0xf400489630e12)) (q (w 0x128411c81530056 0xbc04280270046 0x5a40e58b5e8013 0x16c459a80a90f96) (w 0x1a442a5809b0f12 0x54c04880d912c6 0x1ca43cb87410472 0x1542d284a10012)))) (q (q (q (w 0x97426e40098046 0x175c32f8a8f0dae 0x8e40a989ff0c66 0x241ca85bf0822) (w 0x8c02a85a50942 0x1542d28741004e 0xf2c00440238046 0x260118565004e)) (q (w 0x9cc011c1550f8d 0xd941db838a804f 0x1f7431387de8057 0x1df2017c5d90bbe) (w 0x1ff41e7405580de 0xfec0068013002e 0x130c21e406f87fa 0x298a042c5650526))) (q (q (w 0x6a4138409187c2 0x36614987308183 0xbaa077c33d125d 0x2274421400d801a) (w 0xfca078ca010166 0x10200bc0170026 0x1efa080c07913ca 0x4c006411f8972)) (q (w 0x102c1eb8a9e801b 0xfdc1ff80168027 0x5063918a0e824f 0x284a0a3c23b0135) (w 0x5563c981538ff2 0x1abc100837511ad 0x20220abc85d0fba 0xfac4c6809d062a)))))))) (q (q (q (q (q (q (w 0x130c46b85690daa 0x5663a98872813b 0x55a043c5a7010d 0x55e26187dd1242) (w 0x56e132891b0c29 0x6b20b1c5a70ab1 0x59e0e884c7024a 0x1b220b4ca750e7d)) (q (w 0x9142ba416f86a2 0x66657486368303 0x67612789bf0715 0x1e4a0d1c41f072d) (w 0xd0c04d41a59052 0xf8c17787e2835b 0x6ee39d80a309ce 0x181a0dec83b0db9))) (q (q (w 0x28c39841c3928a 0x7264ae86dc838f 0x26bc5cc83fd15c1 0x2a1c2f9812883b7) (w 0x4a640f87cd0de2 0xac518829d0e6d 0x224c2cd83d102ca 0x1ce439686b70d8a)) (q (w 0x41412f85650012 0x1b7406981110812 0xd945828093007a 0x2e141194165876e) (w 0x5942e4820103d2 0x444204810504b6 0xb6400480d31582 0x24c3a0803d0dba)))) (q (q (q (w 0x23c1db8365160a 0x220c01c408f8e82 0x18bc33e82c9090e 0x36409482c30c42) (w 0x1cb4253873708c2 0xf8400487390e76 0xb5c2fd85cd0e62 0x22e42068a6d082a)) (q (w 0x4a604d873b0e5a 0x3441f4889f1195 0x168c58284091586 0xbb416c812906ca) (w 0x4a604d85650012 0x5963a08a6b0db9 0x1cc404b83e1112d 0x26c0b28129076e))) (q (q (w 0x692047c741011e 0xcf41f085e3119a 0x1ce439d872d0c2e 0x1cc41f0873f0012) (w 0x1d04176808f012f 0x64c0e680008253 0x16431485c904f2 0x10fc53b866b00b6)) (q (w 0x1cb42d1833d0812 0x24c16c80090e76 0x5961db8365160a 0x696139825b018d) (w 0x10240d285890c3d 0x26c0598ac3084a 0xedc1b28b0502ca 0x1be4047873f0252))))) (q (q (q (q (w 0x23e00487390e82 0x69431388230385 0x192a094c09b1586 0x31405f8b67003a) (w 0x37c0728607110a 0xaf42ec86610bd2 0x5961f480a10b86 0x23c3a0894d0e65)) (q (w 0x19844a28a72811f 0x6963998225103e 0x8a04fc09f0e81 0x8e36e861504ca) (w 0x2bfc2048b99085e 0x7ea0e1c3650222 0x27c39881c314d6 0x26a04fc08f0e82))) (q (q (w 0x198432241c38612 0x4a41f481650b86 0x1cc4399873b0e5a 0x295a094c093034a) (w 0x2411b836f13a2 0x2ec39883e1121e 0x1d04094809f076e 0xbc52185da82cb)) (q (w 0xd7406c83310bb2 0xe840a080df0a6e 0x25c2858165137a 0xf84049873b0e5a) (w 0x4a404f83b70e62 0xcdc41b402f8e82 0x1cc41f0802f051e 0x24c094809f076e)))) (q (q (q (w 0x244398402f8e82 0x1b7406980e28123 0x1d041f0890f0122 0x2422048c731005e) (w 0x25e39f88e9067a 0xf1404fc4311731 0x1d0453186dd080a 0xf4404784350012)) (q (w 0xbe017809114e2 0x512047c1f30135 0x3c4421855f08ea 0x2461c6854d0726) (w 0x6ac4dc832d0401 0x2302071c27304f2 0x251a094c56707aa 0x5063a0802f1542))) (q (q (w 0x1f4a0a2c9810135 0x2ddc15985d910ba 0x98408587330d92 0x257408286dd04c6) (w 0x114c25384090e6e 0x1cb42d58b3f08ba 0x2844dc41658e76 0x4b6096809a834b)) (q (w 0x26a0f2c2110135 0x1f1404d41e7842a 0x7ce109809a83e3 0x26a0fbc2370135) (w 0x2c404d41fb8432 0x7fe106809a8163 0x26a059c0b30135 0x7bc04d41338266)))))) (q (q (q (q (w 0x80e103809a83df 0x26a103c2090135 0x4ec04d4135826a 0x826128809a8277) (w 0x26a105c91d0135 0x7e4487413d827a 0x83e2fe809a841b 0x26a108c8c90135)) (q (w 0x204404d421384b2 0x86645a809a842b 0x26a10dc62d0135 0x44c04d421d93a2) (w 0x87e350809a8227 0x26a110cac30135 0x231c04d40c7818e 0x89652d809a8447))) (q (q (w 0x2e7a0c3c1f9030d 0x2d9404d422783f2 0x8de435809a846b 0x26a11dc1f909ed) (w 0x7e44f042438e2e 0x91e0fc829e848b 0x26a124c62b0135 0x7e4039424d90a2)) (q (w 0x7e60fc8b1680e7 0x26a128c4590135 0x173404d425586de 0x3c6078809a84b3) (w 0x1e02048c0910135 0x32432e409b8012 0x218447c425d819e 0x165426083d1076a)))) (q (q (q (w 0x18a425142778b26 0x14443e7869f0522 0x1e4373427f867a 0x1e43c742838dca) (w 0x222404e42918136 0x19e409285390402 0x2760ab86950cfa 0x17ec06d80390075)) (q (w 0x2c843e989130086 0x2742bd86b70b92 0x2a42618279039a 0x188433c812508c2) (w 0xe60ab867d0bb2 0x15fa01dc1250cf1 0xca021ca231116 0x280a019c85d0fba))) (q (w 0x27624884f11632 0x2584020c0790081 0x217440f847c80f3 0x1fa4520847081b7) (w 0x74419983390fee 0xb743e7866f039a 0x13bc2308293076a 0x2af)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6247244621162274576897000062631940),(1,1892581),(2,25994340227052891329839108),(4,231),(6,981900731069595794),(9,53332421566486),(11,131956026753228),(12,657604719426961424),(17,92369580957790),(19,8389378110),(21,120960709206212),(22,279806489139394928587189952532),(23,138552894881889),(25,1878069771338424340),(28,309519165886922851918052606005),(29,4612194981816908029997),(30,6509994015),(32,8322211925),(33,309517654618958857042269863956),(36,104465953792135),(38,15436669071),(39,876630),(42,1139533865390080096),(48,29059375124),(49,6247675436386975157469714386894868),(50,633901771608636008054615343112),(52,703230943148113448179857489924),(53,114910508982404),(55,9335065932723857768561),(57,76473413554725100413689909),(58,16913277052),(60,5839167541),(62,8377521586991468114625649923776582),(66,563012082607030357),(67,1139534415682822360),(68,68727060865109),(69,896320791397974151),(71,12013690932),(72,66498890031612334110310452),(74,1878056575655247892),(75,8855193813450471555140),(76,1824004582758588422),(77,14227914836),(78,9335137992516717682876),(79,8228229759804418359455),(83,626468995062080377695061254313),(85,8302016732800855900305),(87,1878069770600489028),(88,117107988783156),(89,117107988668468),(90,81923415244853),(92,3407934),(94,32038969473756370651242500),(96,175926021578791),(99,12751790132),(108,116559507660869),(109,1878051627853062164),(112,1261100264304328724),(113,6491133676272589314955955927425044),(116,16912449632),(117,7674566190327676313649),(118,8389492784),(119,508960089911623700),(120,8117540287062052216884),(124,1134986279256858705),(126,72846340956972236466946222),(127,3481929),(128,712789),(129,2695449),(130,51681207689236),(131,8301967182756440096913),(136,122060220833942),(137,92918665748532),(138,9445872495206566863053),(139,1139536064345866327),(140,15053034108739421585474),(141,8389492767),(143,9298239945236414111812),(144,24763334664),(147,1139542661952872654),(148,68725987065947),(149,1819509227992162308),(150,95119098552372),(153,92919806599220),(154,125905424130100),(156,11275468809),(157,125905692565556),(158,12617809972),(159,1139534965237276850),(160,16912810081),(161,56630687735830),(162,12617556020),(163,12416524340),(165,161631296610310),(166,14611406631727425896514),(169,210564866252901),(170,563012082741321822),(171,279807093786799207034005241918),(172,115456474534300154507616262),(173,68727060881439),(174,774712055513211030),(177,139103792013528),(178,4888617853996621024920520414896148),(179,4169459613248996679725),(180,1080986517390549079),(183,1085491219281543184),(188,222122824573034),(189,1769972931565568044),(191,138550814466100),(192,138555311210685),(193,210563389644831),(195,12685008949),(196,1724939137335410775),(197,563012082741321776),(198,62129319977047),(199,102266259734690),(201,1387137825576951828),(204,66498890031626627761455238),(205,105016045478050),(206,567044548113810799563835556008),(208,77379554476576516424859807),(209,62129319895071),(210,175942530408493),(214,846777896961876020),(215,1612345298024652847),(218,210015110283311),(219,1720437186975481887),(220,1035925232349929606),(221,106398017173157751019970638),(222,7261652348774667935533137272823838),(223,1603336999258464292),(224,53332488126481),(225,12751913012),(227,14228455445),(228,756691605125505044),(231,21475205137),(233,67076719607839),(235,837766848812695697),(237,5192923329040788679467652812701856),(240,56631157776446),(242,846777896962129972),(243,828760198978109492),(247,1466420),(248,104465953898548),(249,846777896961998900),(251,1515572),(252,10000326709),(253,846777896022474804),(254,3394439627833014910988),(255,103916265185332),(257,103915862663220),(258,139103322202327),(259,103915862532148),(260,139100905906228),(261,103366442385460),(262,756673463049691189),(263,828749752678121524),(264,11007066164),(265,17181769780),(266,9298019301845458124852),(267,139102583947432),(268,1139514621251829812),(269,101165137297460),(270,101166815035444),(271,1026939476591665204),(272,959359089606967348),(273,101166076821556),(274,103365435621428),(275,1008859098793811989),(282,125906699231284),(283,140752857669684),(285,105016045436981),(289,17181638708),(290,83023128199221),(291,9335065929424986849333),(292,6235657096135562895412),(293,2150173131189928875084353894891550),(294,959370087072161844),(295,1013431426489106600),(296,8449568153646620778548),(297,8892344075504718643407),(298,101166211055668),(299,21475762193),(300,15571025972),(302,963857741566214230),(304,123709488275615),(308,105014904504479),(309,209463743840341),(310,139103322153144),(311,92368641335345),(315,77380587633840832062988373),(317,80273342496835),(318,102762605791365006471888902),(319,2292184664666189835822576289177666),(320,138552692973661),(321,1139528367697281054),(322,887298196832829572),(323,896305396087570564),(324,950348591616016516),(325,124804368744580),(328,1139537163924963430),(332,9298194909241214246999),(333,508963389050437649),(338,116561924366468),(339,125358017388676),(340,125358554259588),(345,6308945927),(347,15053034108739421659202),(349,1013430327178879111),(350,1927609366165757972),(351,126457663250566),(352,14056914439506230026321),(354,13209345994085242626116),(357,43985162911752),(358,463924094107770948),(359,8302016732800721682577),(360,153937332576278),(362,68010194893606652984156305),(363,15053020595190753755202),(365,131951194325124),(366,4169450606049742061616),(367,279807395833728110513388732462),(368,1139542662221308052),(370,3221389320),(371,986377388634980484),(372,197370726719589),(377,13577312605486631723077),(380,9445746397715736666272),(381,8389320735),(382,14094924823110016024646),(383,1153060606586691772),(387,37480722248663321169739820),(397,140753663467736),(405,53332153065494),(413,13577312605488041173069),(420,138552828133500),(426,508967238280806448),(432,262470492037476332793527386156),(447,1585384727182581852),(450,71335183677959147806695588),(459,62129319952471),(468,8486430124843791220886),(469,108207052182773762571952211),(474,1603340847884836949),(480,169882936098901),(489,123314344747336099095494722),(508,193520556744781),(513,138553499295956),(519,131955824976004),(521,3137598),(540,193520556802127),(561,1035946675980648595),(563,15436906723),(567,963886876879142965),(569,8486502191235264528531),(578,886430358055547184898269569122),(580,436899746758705172),(583,1035947775090065607),(591,4169428086951623770150),(593,96718235010765885526343746),(602,549501283859177566),(603,132506520920279),(605,77380587498748243787415740),(606,563012082741321798),(612,309519165997544756919495245870),(616,277331515939669825596911108140),(617,67076048437279),(618,32038969451239472898392073),(623,75566202636138020875944087),(624,68010194893611054184792209),(627,186923486978116),(632,1139534415213011077),(634,27917451281),(641,218257487446025),(644,999917878962176159),(647,115465624150921100168511526),(657,77379554463065167384281233),(658,122060220833990),(672,17181638825),(727,194070312558645),(728,968375086901174407),(729,999920077985456290),(731,4169459609949992255536),(732,33853833920188962826453008),(733,1823994134176776196),(737,1878069770264682516),(738,55531847458896),(740,3547445),(741,15237474529527617568777),(743,3318029),(744,3350799),(745,9445872500154771898583),(746,307042076661112988414421516332),(751,3514649),(752,3547417),(753,279806489213181908731594031166),(754,2892061),(757,3547421),(759,3547423),(767,68010268698602297154076817),(768,58488547110658666822460959487943000108),(769,14499618272979467206722),(772,1842030525603495980),(773,14942340130748496445506),(774,1013431976379195590),(778,2621471),(781,193520556818517),(782,436896997979709462),(788,3547457),(792,508963388580560913),(794,3514697),(795,92368775725188),(796,1026900988382969956),(797,14610298737421724516418),(798,954843394345042004),(799,1134987379439861884),(802,23623114829),(803,81922005573714),(807,4169459615997507649616),(809,3449175),(811,3514711),(814,963850593599782998),(820,1035908187637710950),(822,1008886589873487968),(824,115460385735012014806450286),(825,1860048775423770686),(826,3481957),(827,1720442134777831503),(829,563012082741321766),(831,3449191),(836,2515296122367639844610651296153604),(838,423386198426435604),(843,101167015649303),(844,3481969),(849,123709488251039),(850,12545173132139743846420),(854,1715933587817988144),(860,229254953082933),(870,4612194981814827728934),(876,7139715223469075539847342918746156),(881,711649014467035166),(891,9445872508951536042152),(893,1824111785142272006),(899,210028196741167),(903,1842034377115516977),(908,1612350795918622807),(911,999917328870719647),(915,423386197285584916),(926,169330495365156),(930,13135667103081949831245),(937,25636487227),(941,3022896),(948,27985420373),(949,4169428086951623835679),(951,414377899525832712),(952,508967237542461488),(956,124807321944214),(969,1720443784716410974),(975,1657386792661942317),(979,2535563671855633374902139767603244),(988,222108462866476),(990,93394131746702770099994668),(992,1540287703718486098),(993,2892057),(995,210015110283326),(998,3416421),(1001,762603104460553606615871422470),(1002,51682885410838),(1004,169330495365170),(1005,3383639),(1006,3416445),(1008,1589839396126687324),(1009,841883855432555732500256227348),(1012,1720442135448969278),(1013,140751918506168),(1014,8449437544858776813732),(1015,1139532216055480488),(1018,57430765635211376213082199),(1019,3383679),(1020,3137917),(1023,4612194984565821636688),(1024,20669964338),(1027,954846144130785364),(1028,1612349146651205702),(1030,414360306131877908),(1031,193522435891277),(1033,472950223541155074972583215240),(1034,3137889),(1035,4501514517374382620752),(1036,3449141),(1037,3800484194429417340950),(1039,3416405),(1040,13135468944695324999685),(1041,3514721),(1042,963857191810539654),(1044,1724931989905834064),(1045,210015110414430),(1046,3449173),(1047,3394583760615424294924),(1050,7583465489),(1051,3579082728199984545812),(1053,886432171481282706973655941223),(1054,210015110414398),(1056,563012082741002288),(1059,8302007728900404797575),(1060,76473819383094722090934476),(1062,262470492037476332793191841836),(1065,1531274456545263635),(1070,3416373),(1071,2793781),(1076,3514709),(1078,34156065577780994248294462),(1079,3383655),(1080,108205649932928860409086015),(1081,3910970977696532979718),(1084,126457864577158),(1085,127558718431395),(1086,1819512527466643500),(1087,1612356293946564646),(1088,8389361695),(1089,1612464595372122159),(1091,12349366422),(1095,68725181661204),(1096,563012082741321815),(1097,25502392412),(1098,138555311120570),(1099,8389361726),(1104,125358688600148),(1106,1860048775423967270),(1110,31133455853815995061370946),(1116,8389402718),(1117,101165136601139),(1119,508960090515619908),(1120,563017030140936284),(1121,563017030140919888),(1126,32040113316021723254480940),(1130,563003285842878534),(1136,53332622934078),(1137,1823994134176800774),(1139,34088417640468),(1140,193521630584924),(1142,68727664902206),(1145,1711436586065731629),(1146,1531279404817883156),(1148,186923755470933),(1151,8389304373),(1153,68725986992181),(1154,117658348167263),(1158,68725651447861),(1169,4058747620860099018790),(1170,118211795779732),(1172,1044958273215299768),(1174,68727664812126),(1175,436895898468384788),(1177,116561924366473),(1179,8560320698774942154901),(1186,117659019255903),(1188,137454121820307),(1189,68725987049559),(1190,8389402711),(1192,14020088513050473963612),(1193,16912982191),(1194,227056064061471),(1195,77380144799408472895103136),(1196,169328750534676),(1198,51680603529236),(1199,20669964324),(1200,68725315903541),(1201,127557778972856),(1203,15237506057473788264470),(1205,1720442135448969310),(1206,1531292598487629844),(1213,1715940185089040446),(1214,196271215165548),(1217,1013430327178879174),(1219,8389304402),(1220,68725315903508),(1221,3023129),(1222,2535563671855448907461402672087084),(1225,1035920280856019031),(1226,945823066051981443245023969324),(1227,25502392405),(1242,59489200056007331921831206285685743636),(1243,125908578402473),(1244,1441321209106374676),(1247,1031444175731146949),(1248,1080990368634101844),(1249,1080981565830127687),(1251,1873557925038669862),(1253,208915598884949),(1259,1612349146651205670),(1262,1612345298226176038),(1263,1139531664621265005),(1268,1657386790648406055),(1270,175929444253743),(1272,210015110225951),(1273,1135032458745126981),(1276,23623114843),(1277,1531279404482338836),(1278,1720437186371412047),(1282,1612350795918647366),(1283,226505100009522),(1285,17181769897),(1289,208915598811237),(1291,1711436585461653596),(1293,210014908588079),(1294,307042983687519092713074475057),(1297,1603340847884836932),(1298,1720437186975457367),(1301,1842008535035191302),(1302,202317723697199),(1303,15238397770200477524021),(1305,2621499),(1307,108312969494662),(1308,25502392427),(1310,29140413759508),(1312,210014103388219),(1316,3547198),(1317,1387164214124453908),(1319,53332622876703),(1322,886432171481282684980134993958),(1324,8412688192243149996164),(1326,4160913416),(1327,1134993975838253151),(1329,68725987049503),(1332,14942340134597927993410),(1335,227057339318334),(1336,120960709206164),(1337,1585335794821480533),(1339,436900846270316552),(1340,563012082741321825),(1345,126451421151299),(1349,138555311210687),(1350,1824111786551951383),(1351,193520556818449),(1352,139103322177720),(1354,9335178533710866424028),(1355,1080956276458635351),(1357,1914160141344555088),(1358,8486358059002610696360),(1362,139104395919544),(1364,69521204589670402033369222),(1366,1612350795918622799),(1367,1720437186975506463),(1368,4169459609949858037808),(1373,140753663467704),(1375,92369648279684),(1376,972895731307823254),(1379,139104396026040),(1380,7010591508208876167300),(1384,307042983687519092713074475045),(1386,33249260510085932839911446),(1387,16175005865),(1393,972895731307823239),(1396,990910679573217413),(1407,972895731106570390),(1409,1139534415078768788),(1410,972894631594926228),(1413,999917878962176135),(1415,132506722246871),(1421,18790662161),(1422,188022998622275),(1424,169330495414325),(1425,202317723713553),(1427,495449291633590334),(1431,139104396050648),(1432,139104396050616),(1436,15369699497),(1439,140753059455189),(1443,1157541660789178452),(1446,16980517033),(1448,139103322169528),(1449,1657386792662081584),(1453,17181745321),(1456,1153060608667254963),(1460,1008893737839919200),(1463,115465624470698664615796830),(1467,18790645777),(1468,1720443784716410942),(1473,1477237308465479748),(1474,126457663250599),(1479,1860043277261791294),(1480,229253879201845),(1484,119860593524904),(1489,1603338098971279396),(1501,228703116754952),(1503,1616854395545960510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c412d897b0af5 0x159417489d70292 0x2de214ac4c309de 0x19d45d1415382a6) (w 0xa7610c820a852f 0x361b483670019 0x3ca028c0510115 0x2afa045c43b0bca)) (q (w 0x2e6214fc1f104a2 0x42c22a42a192ae 0xae630a86dc855b 0xab6364832f0559) (w 0xe320d0c1a10541 0xa861c982f7001a 0x66204fc42f013d 0x10c406880cb0fde))) (q (q (w 0xedc1b28525075e 0x1b240e5807a8197 0x21bc3498b2316a6 0x2439c84ef140a) (w 0x11ac0f6868880f7 0x19bc1008a4b1042 0x96c02840d18c22 0x158c06887f70b3e)) (q (w 0x2d842cc859103fe 0x1ec39f85a5154a 0xbdc180873708c2 0x24c1468303137e) (w 0x2c141c580350096 0x1cd43f782bf05da 0x10ac2178431013e 0xd9439c872d0812)))) (q (q (q (w 0x1341558577076e 0xd9428480090196 0xf40fb4035876e 0xedc55280350dba) (w 0x13601e82208097 0x1cfc19e8829036d 0x134538804b07a2 0x1b740048739082e)) (q (w 0x914231404d806a 0x2c0c27882210c6e 0x1461db83650012 0x136028804d0e69) (w 0x994028c33d164d 0x1ce439f84ef00f7 0x13458584090012 0xd436e8365076e))) (q (q (w 0x814423819c813f 0xedc1b2809f0e6a 0xaac571409f809a 0x1cfc04f87370ed6) (w 0xd436e80090e72 0xedc0268b0b0812 0x12e025803586ca 0x1cd404e824703fd)) (q (w 0x2a942538a590096 0xedc1b28035165e 0x1e0268007001e 0x1d0413088810db9) (w 0x1cd437c85b307a2 0x8a007c007005e 0x1d0400784090856 0x1e003802f0e6a))))) (q (q (q (q (w 0x17243de86b711e5 0x104c3f4400f8aca 0x3c4564825b0047 0x7dc00487390122) (w 0xa7c39b403583de 0x1f74139895104b6 0x7dc36286bd0c52 0x254c0a2404b83de)) (q (w 0x96c0f88a9d157e 0xd41e8804b0b3a 0x15dc1dd81f703de 0x2439c84ef0aca) (w 0x144c0758abe806b 0x42c0388347020e 0x2894364825b0992 0x95c38387530b3a))) (q (q (w 0x1acc31487f70d32 0x15f418586b70d56 0x1ccc39683d1049e 0x1ce42778565000e) (w 0xab4288404b8012 0x1acc314869904ae 0x98c264857b0d6e 0x1d4c2ce8a25083a)) (q (w 0x1c399872d12d6 0x1ce427785650776 0x1152026c04b0012 0x42c16a80930542) (w 0x2c8c29e86c90402 0x1b0433f86990e32 0x3c025804d0d7e 0x1cb439d84ef006a)))) (q (q (q (w 0x1c39980090e72 0x40c5bb40358776 0xe341468093058e 0x4e400682b10716) (w 0x42c197834b0d92 0x1ce4129845708a6 0xeec00387330012 0x170c121400d8b56)) (q (w 0x12e2d583bb09ea 0x1b2402580a10485 0x93c1a2845b0216 0x1cfc2d5800d07a2) (w 0x1b2201ac3bb006a 0x1cfc085826f0c62 0x169c1fd800d08ae 0x2439c803500ea))) (q (q (w 0x361dd80070e66 0xd1c15881390595 0x114c19781151732 0x2439c85a7010e) (w 0x1c39980c30776 0x1ce201ac00d0dba 0x1d0439f800902b6 0xd600686dd006a)) (q (w 0x16ac22983510219 0xd600683bb006a 0x1d0400382fb0e65 0xeec01a84570b4e) (w 0x1d0201ac00d0dba 0x1b7401a83fb05f6 0x360038733001a 0x1b2412d80710211)))))) (q (q (q (q (q (w 0x70447080bb01ce 0xf443f786dd0116 0x1bdc01e80a10e4e 0x1cfc25385a50426) (w 0x2439c8117031a 0x1c4a281410e66 0x264a006c00d0e6a 0x1ccc00684090012)) (q (w 0xca42944035800e 0x135c37b87ef063e 0x1cfc2d2800d094e 0x1c3998117006a) (w 0x111c0508164806b 0x1cfc21681a1049e 0x90c17d81550dba 0x1ccc00487390e6e))) (q (q (w 0x1d040068409000e 0xd40a087350776 0x1cd41dd831a8097 0x12e02580350282) (w 0x1cfc3c984ef0311 0x1ccc00487390096 0x1d040068409000e 0x16ac54b404b806a)) (q (w 0xd40a087350096 0x1c399800d0812 0x1af2003c0090e72 0x1c39887930ed2) (w 0xcf40e885b6801b 0x1141dc88730e6a 0x21bc45282fd090a 0x25ac29a87530e76)))) (q (q (q (w 0x1b74069826304b6 0x1ccc27785a1036e 0x34c0e18a07006b 0x168436e853904b6) (w 0x1ccc27781b712d6 0x12e00387310082 0x21cc39a833d13d1 0x120c24280450772)) (q (w 0x1cec29a856d10fe 0x1f62026c73309de 0x1ccc24280718a7a 0x70c00387310082) (w 0xee425a8734810f 0x134043808b8e66 0x19fc36285c909de 0x12c36086990d7e))) (q (q (w 0x3400387310082 0x1ccc06982b8809b 0x18a400387310082 0x21ca043c04b0d8a) (w 0x248c2418091808a 0x169c0288734813b 0x17243a080710486 0x27429a808b0d8a)) (q (w 0x13bc02586bf0cfe 0x1c39880410e76 0x63c09d813c80a3 0x2c840fb821d0432) (w 0x1c39886f9047a 0x1c44f6805080e3 0x18a4043804d04b6 0x1d0402586c50b92))))) (q (q (q (q (w 0x1cf40e1404d801a 0x96c13286dd01a6 0x744289819704e2 0x18a439984ef009a) (w 0x1b0434c86c50b92 0x1c39880410096 0x169437b400d801a 0x12dc0178734809b)) (q (w 0x1ccc1ad87c0805f 0x1cc4329804d005e 0x146006873f000e 0x13040e7816f0a51) (w 0x84c106857b131a 0x13b427c87350b56 0x20ac12f84a70282 0x1040da87c70aca))) (q (q (w 0x1cb439d8733042e 0x1d02038c0070e62 0x1ac40038731132e 0x198c30d408780a2) (w 0x22e003873100a2 0x14c43c81b90a5d 0x10ac06982330766 0x166c36e825b09da)) (q (w 0x15142b186150b3e 0x1cd42d48a9516c2 0x1c404384d70116 0x14431186b10d7e) (w 0x36006873f0902 0x3600680090e71 0x2132028c1d106a9 0x1a74411805107f2)))) (q (q (q (w 0xcf4396873b0a22 0x70a028c0070e62 0xad412d809901b6 0x23a404b85e30cc2) (w 0x182418383d3051e 0x142c396873b10fa 0x5042bb80070e62 0x7443ad8b5280a7)) (q (w 0x1ce4277805100a6 0x105436e805181a6 0xafa029c417081a 0x1c61dc89830576) (w 0x21bc339825b1075 0x42c2ff408789de 0x21c3498b230d92 0x108436e80711732))) (q (q (w 0x13bc204830b0626 0x2aa043c3b90e72 0x42c1df845509c2 0xe5420486dd0846) (w 0xb3c229408b8e6a 0x1d0417685a7040a 0x22c20d84c9109a 0x1b240ca817b0cb6)) (q (w 0x1cec59185170a22 0x1cd41dc84090e5a 0x25e524869e8117 0x25c12d82650379) (w 0xee4277869310de 0x1b740ad8740813b 0x1154229810b0b4e 0x2c8c04586c9065e))))))) (q (q (q (q (q (q (w 0x1cd41dc8087013a 0x34204846900a6 0x14e004873909de 0x1ce427784131481) (w 0x7343b8408784be 0x1ce4045c4ef04c6 0x2c8c1568516813f 0x1b741dc809d039a)) (q (w 0x1cd439c84ef0812 0x240438053013e 0x21042ea40ab801a 0x1cb404e81cd145a) (w 0x1ce4006840908d2 0x1cd419c81770012 0x99c210841b013e 0x2404380530156))) (q (q (w 0x73428b40ab801a 0x1cd4055809d0187 0x13bc0438053013e 0x2439c800d0812) (w 0x1cfc026802e801b 0x6a443f400d801a 0x404399402f9436 0x1c398800d009b)) (q (w 0x3844c58b22801b 0xec429180bb0d92 0x1ce4277848f1732 0xbe422d873f0012) (w 0xb8c03840538772 0x21bc1d540718012 0x15944e589870d56 0x1c402985a70e82)))) (q (q (q (w 0x1cc439c83b909de 0x134004873f000e 0x84a026c0070e62 0x16ac399804112c2) (w 0x134029c4b7094e 0x13600387310146 0x3422284430635 0x1ce40b4873280e3)) (q (w 0x225c3a040878012 0x10a436e806f04ca 0x1c439f80870856 0x1be00683d1078a) (w 0x28c02e81211645 0x1c398810b0d92 0x90c06d80b880e3 0x99400387310146))) (q (q (w 0x13bc03886dd010f 0x11341e880090e72 0x134029873f0896 0x34003873100de) (w 0x1c201800c809b 0x142029c04d0aee 0x10343a986dd0116 0x1ce40258aaf09de)) (q (w 0x1ccc32f87f70012 0x12e00387310082 0x1764071885f0375 0x10e44fc83f90c42) (w 0x1cb439d85af01b6 0xf440038731015a 0x1460268735001a 0x12c3fb84150069))))) (q (q (q (q (w 0x11a439f88e90cbe 0x14c020800d07a2 0x2439c80070e62 0x2b1a006c04d0e6a) (w 0x1d04028800d03ee 0x30c426400d80a6 0xb201ac415086e 0x174c0ed402d8152)) (q (w 0x13600381c68097 0x1cc4020835b111e 0x10ac0e44051800e 0x14e02887330812) (w 0x1d041f784c30085 0x3bc39a83b902c6 0x1cfc06c84af009a 0x1c398800d0e6e))) (q (q (w 0x2439c80510e66 0x14dc1e087d88087 0xaf4434837d0a7e 0x36439887410486) (w 0xee40068737000e 0x10c2d580510e66 0x42c09c876e80df 0x1bc02580870dba)) (q (w 0x1cdc00380d90e62 0x14439983b9001a 0x9e2025c0430b56 0x189c1da82c5143a) (w 0x177c3e6886f01fe 0x3942ec85d70bba 0x14c121406f88c2 0x1bc09c835108a6)))) (q (q (q (w 0x1cdc06c850b0e5a 0xfb41ed83d1001a 0x1cc402583ef0b56 0x1ccc1dc8043000e) (w 0x28c004873900a2 0x1b62025c0070e62 0x19841da81bf032e 0x192440f83370cea)) (q (w 0xb3402688f5106e 0x1cd40a083e30aee 0x1cc439680d90096 0x2439c8461000e) (w 0x10c285800d0e6e 0x9f41858016800f 0x361e883fd07ea 0x5e00482770521))) (q (q (w 0x12ec2ca82ff1091 0xa5c324404387f6 0x8aa025c8f50526 0x1fe44f8404d9026) (w 0x1fdc28740519426 0x1a029c4ef10de 0x2d34003406f846a 0xb64171840080e3)) (q (w 0x1e3409a87ec810f 0x144443f82df0292 0x1a642ce8a41005e 0x19940e5886f0fee) (w 0x23a4558840d0cbe 0x1e2c185833d164e 0x13bc3ae826d024e 0x243c780710f2a)))))) (q (q (q (q (q (w 0xbe1e88007028e 0x1e3c3ae87910bc5 0x1e2c03887950012 0x96c01783d10ef6) (w 0x8740f784de8117 0x1e3423382770432 0x1dec04583f5046e 0x243c7870d005e)) (q (w 0xbe12d8007028e 0x1e4411b81570f19 0x1dec004878f0eba 0x22e00380710f2a) (w 0x1e2c19e80970a21 0x1644260808b04da 0x1c43ca84ef005e 0x1c0a380090f1e))) (q (q (w 0x8c3ca402f84b6 0x96c004878f00e2 0xa72011c02f0ac6 0x7bc115814f02c2) (w 0x1c3401181471416 0x51412e4023800e 0x96c13286e70386 0xb6c0648824805f)) (q (w 0x23a2045c0c70386 0x52c2fc86030786 0x3dc07d81b1062e 0x208c117833b0176) (w 0x52402285ef0d32 0x127c36286c10d86 0x1b9c4828aaf0ed6 0x1e34096808b04d2)))) (q (q (q (w 0x7bc09e8145044a 0x1c343ae8791046a 0x243c7879509de 0x1c038802f028e) (w 0xbe01185a70f16 0x11c03f806b00ed 0x71414d80d70da2 0x43c046825b0336)) (q (w 0x9742a7822b120a 0x80c233814f043a 0x243c7870d026a 0x1ae099878b028e) (w 0x13413480471049 0x51c0a7808b043a 0x940264047840e 0x844103814f008e))) (q (q (w 0x161c104821900d6 0x51c01185a7005e 0x1c03887950e1a 0x19ac32284a28047) (w 0x1784452802f8c4e 0x52406f85d70bbe 0x5740fa822b0176 0x61c050818f0476)) (q (w 0x29a421f40478472 0x1f3441181790e8a 0x1a1433e86830c52 0x12ac3c6846113ae) (w 0x1e440b581750292 0x243c784ef0eba 0x1784017406b867a 0x15c53b80e50bbe))))) (q (q (q (q (w 0x1b4402381dd00d6 0x1d743c8833d106a 0x1b9c004878f0e1a 0x67c11c80a1007a) (w 0x1c343ae8791008e 0xf437380090f1e 0x8c00380710f2a 0x21cc0d780c0805f)) (q (w 0x275c5028753008a 0x1ae4310867d0d7a 0x1e343bd846102ce 0x169c11c8b5b04da) (w 0x1c3c8802f0f16 0x1e3c038879509de 0x1e32017c0230012 0xdcc01683bd1672))) (q (q (w 0xb63c8875d086a 0x11fa022c4e5014d 0xa8c09b85dd1536 0x57405d825d01be) (w 0x1ea023c4ab0e1a 0x11a035c6e7120a 0xb43bd833d0142 0x1e3c277806b0046)) (q (w 0x1c03887950012 0x4c41c28044808f 0x12ac59c804709ca 0x8c016877b005e) (w 0xb60388795000e 0x172443789b501bd 0x19ac32f81cd0bc2 0x11619e88e91562)))) (q (q (q (w 0x13bc32789df102d 0x187c3dc8a6e808f 0x165c2518a690ac6 0x11c13f84c1098a) (w 0x13bc0b38461067a 0xf440508044808f 0x1e44016878d008e 0x1c43ca84ef0eba)) (q (w 0x8c01780090f1e 0x17ac03380f4805b 0x1124225864d0102 0x15c3c883d1001a) (w 0x17436881d700b2 0x15c414980a900ca 0x15041dd877b002e 0x169c5ad878d005e))) (q (q (w 0x1c4011802d0f16 0x275a006c0070e1a 0x1a5435e8a2d02b2 0x16645c884c10cfa) (w 0x1e440328059001a 0x2a42778167005e 0x15041dd877b0526 0x1e2c2d38b5b0f1a)) (q (w 0x1e3c011802d000e 0x3603887950012 0x1a00bc175000d 0x151c0f94023826a) (w 0xbe4db8006805b 0x230a022c171000d 0x243c7404787d2 0x8640a7804c80bb)))))))) (q (q (q (q (q (q (q (w 0x7bc08981ad004a 0x2d42026c133028e 0x1b92032c6f503ee 0x7c41db825b10da) (w 0x134124840f08c6 0x2437680070b62 0x1b6c37086ef03de 0x19437481f70a16)) (q (w 0x634374404d8dea 0x240fb826d0dda 0x1bd402686e70506 0x13403886f2809b) (w 0x12a4003404d8dea 0xeec56b800680cb 0x21ec152406785b6 0xa1403382db094e))) (q (q (w 0xb6a035c0670552 0xaa400383b715ae 0x12b400340778cba 0x15c11c817080f7) (w 0xb6c256811d146e 0x2a3a03fc285000e 0x78c07f80190cca 0xa9c15880fd0592)) (q (w 0xb6c2568185051a 0xa140048669000e 0x1ac336841100fe 0x149c3f6401980ee) (w 0xa1408e8b5b0472 0xb6c00c84a708f2 0x660038a370516 0x1c31f8b4d05b5)))) (q (q (q (w 0x1de069825c80d7 0x134203fc36d08e5 0x159438340818962 0x2360ef80068117) (w 0x1a04bc12f000d 0x12ac003409d825a 0x29e11c8006813f 0x1a055c1e3000d)) (q (w 0x17c00340ad83b2 0x2e6099800680bf 0x1a060c14f000d 0x57c00340c38262) (w 0x3260a88006818f 0x1a065c16d000d 0x5cc00340d182d6 0x35e011847a800f))) (q (q (w 0xb6c03d80c70ab5 0x3864a6806a81b3 0x197406c85ab0cda 0xb6c03d80c712c6) (w 0x35e03280d6818f 0x19b206cc90300d5 0xb6c03d80d9161e 0x6405a892481b3)) (q (w 0x197205ac0d90c7a 0x19c33680b501c2 0x190c2e58bba80cf 0x118414986b90562) (w 0x29c55d863913f6 0x19a4481866d0b56 0xb6c035827b0012 0x1974033863d0152))))) (q (q (q (q (w 0x1ec1094067816a 0x2d603382db0b56 0x19c16d807b04b1 0x2d41b98395077a) (w 0x8ac063813c816b 0xb9c2a78a8b0302 0x7bc0fb817f0512 0x15dc14580b50c7a)) (q (w 0xa1a05ac06700d6 0x1b8c069871f110e 0x10242b283e903a6 0xa4c057866114e6) (w 0x6414580d70c72 0x1ac0fb89630c7a 0x19c03d8b0f0cda 0x6605a865d05b6))) (q (q (w 0x34c00c88870511 0xfa42b281d30dc6 0x1ec0fb8b0f0cda 0x197403382db00d6) (w 0x286c2dc4019816a 0x2524064801880cf 0x1ae05387790462 0x26604c88530b75)) (q (w 0x176407280370009 0x2be04180a901b6 0x740fe853f105d 0x1a9200ec01f0042) (w 0x3cc2f3882d1032 0x1764072801d015e 0x63a00ec0a901b6 0xbf2010c08d015a)))) (q (q (q (w 0x1b2056c6c30d06 0x1ec587403f807e 0x2be30f817880db 0xd945608aff0751) (w 0x31e5548ac0816b 0x19c4204814914a9 0x13bc43787f716de 0x10245df8a0481af)) (q (w 0x36656081110556 0x31a070c0d30dd1 0x3040c740c786ca 0x3e277800e81c7) (w 0x13bc43788710ce5 0x3ae011822281cf 0x7c2040c2f50101 0x2e404e8b6904d2))) (q (q (w 0x87410c40ef8e22 0x1c440778b69027a 0x3d603d8b3081e3 0x3bc07880b30421) (w 0x1e6c1cb841f0dd2 0x15407a87a10012 0x39c0574055872a 0x31405f85bb015f)) (q (w 0x1e743b081430176 0x1e6c15880f50f42 0x3c600d80550012 0x175c0a18a8d015d) (w 0x107c3748b6901ce 0xac43ce8761072e 0x3d43d0805501e2 0x32a02ac0090f36)))))) (q (q (q (q (q (w 0x20f2057c22b0336 0x152078c26309f6 0x4942364055814e 0x3de267897d099e) (w 0xed45d182c515a1 0x8c23f410388c2 0x274105410780ca 0x32406a82548213)) (q (w 0x82408440d583ee 0x1c3c16b410983ee 0x8a40cd80d08217 0x2c0088018821b) (w 0x15c068400b802a 0x6440fa80e28023 0x26e200ac22d0462 0x2c9a02bc6290b92))) (q (q (w 0x34620a833109f2 0x2b02071c5470b2d 0x10fc155866b00c2 0xb92030c33d117e) (w 0x7b40f585030216 0x20c034410f8c76 0x5e406f86fb0b9e 0x18a42f085eb00ae)) (q (w 0x29dc335805900b6 0xcf40508835087e 0x1d4c3cf803480d3 0x187c31287f70d32) (w 0xf9c19e80690946 0x1e0c3ac878707ae 0x2403883e31382 0x9140fc80c6806b)))) (q (q (q (w 0xd941db8a7115d2 0xf440048035018f 0x239c05e8a3c806b 0xfa403087be817b) (w 0x29c4204828d0126 0xf442d9802b076e 0x27c2ad402b8016 0xd4015828080c3)) (q (w 0x96c00a87b88057 0x29c4b140158016 0x63c0fa822c8223 0xa02089c00b04d2) (w 0xd4015807b0222 0xd600480c68057 0x56c37080390dd5 0x31e0538b508073))) (q (q (w 0x45607480350efa 0x34c01782950efd 0x1e1c0ad86e5014e 0x26c3be83b900da) (w 0x19ca01ac035022a 0x9cc125861f055e 0x39c3084105820a 0x182c0f482af0402)) (q (w 0x41412d8015045a 0x1e741ca86e901a6 0x43c47340e78ec2 0x39c132895d0842) (w 0x3a403887a1014e 0x1e6c1ed83ed07de 0x28c004879d0ec2 0x41606380e881cf))))) (q (q (q (q (w 0xf4401a83ef01ce 0x304118402b8056 0x24405640358226 0x64c35640ad914a) (w 0x2b2073c4cb11e6 0x208c2b684c70356 0x193c2db8b270cbe 0x105c277843f102e)) (q (w 0x8fc04184d4815b 0x9e424480e50356 0x28413981a501e6 0x17842e485eb01e7) (w 0xcf4474866b0c52 0x10ec32288cc821f 0x189c33581a504e6 0x17642ef85e110ba))) (q (q (w 0x7b4041880c822b 0x39401b805b000a 0x28401e811501be 0xde0158395000b) (w 0x36c00e85d905a1 0x2c0c7401d8152 0x45e00582188107 0x66a08ec00b04d1)) (q (w 0x2c08641218016 0x860058020821b 0x262005c00b015d 0x7440e6800110be) (w 0x36c310817904f2 0x1764072805900b6 0x1804511400181b6 0xb3433a8661066e)))) (q (q (q (w 0x494324881f106e 0x12e02588f50526 0x16633b88150871 0x1d643c1810f0f0d) (w 0x1f8c25189fc8133 0x207c3fb804f06f2 0x198432f86290bc2 0x20dc220828f0cd6)) (q (w 0x72057c33d1506 0x2640578773007a 0x43d0401d8142 0x743b0879d0efa) (w 0x220c04840018142 0x13bc40489d702ce 0xac1ca8000803b 0x61dc83b70012))) (q (q (w 0x17843b3862901e5 0x19ac2e485eb067a 0x243d787b311d2 0x29c05d80d68133) (w 0xac474865f0912 0x404c80a1067a 0x1dcc01b40998056 0x1faa01bc0990f6e)) (q (w 0x1d4c0484099814e 0x36412d80b48123 0x29c01740af8012 0x2840f480bc805f) (w 0x6c57485850a9e 0x34c20787eb0dd2 0x13bc0b380a7015e 0x1e643b0879d0f36))))))) (q (q (q (q (q (q (w 0x24017846700e6 0x27c03940af86ca 0x2bc3d0407382c6 0x29c548407380e6) (w 0x2d6004879b015f 0x2f63be822711e9 0x17244378b210039 0x2f432686430c52)) (q (w 0x13c548877d0f32 0xe5401780b5014e 0x401b802b00e6 0x7405787a0803b) (w 0x1ffa00ec0370002 0x13bc2618a170582 0x98408d86ec80e7 0x2be3cd87a50986))) (q (q (w 0x1baa04cc5ad0131 0x183415584bd04c2 0x1aac3fb87930812 0x2bc04c889302b6) (w 0x2660748009005e 0x98431486150de5 0x2643d088930d6e 0xdc000802b01d2)) (q (w 0x2143c04099803a 0xe437240af8f4a 0x2de4204825b1076 0x13c43787f70f26) (w 0x224c0ad84ef0d56 0x241ca802f015e 0x74000802b01d2 0x1e1a000c099006e)))) (q (q (q (w 0x3a40158001121a 0x604c8037003a 0x5c23f80fd1265 0x5f404684db0186) (w 0xde2538110803b 0x29c48180f50f69 0xd201cc0090f02 0x7437a811d01a6)) (q (w 0x129c00480a7007a 0xcdc5348014806b 0x29c46188c101a6 0x225c3ac85650dca) (w 0x1c401a8903007a 0xd601b8395009e 0x29c07a890d01d1 0x12dc01b80350efa))) (q (q (w 0xde03d8110806b 0x98c19b840d1099 0x230c46080f704be 0x11842b2889700b2) (w 0xf63ac877f0f12 0x2a43d687770095 0x13c01c803d1206 0xe5401b80710a16)) (q (w 0x1b43be4035806a 0xdc03880e9121a 0x60158001006a 0xac4277886f00f9) (w 0x1a4c1798b828057 0xce4341886f0c6a 0xb5c5158726806b 0x2a3a01bc2b30656))))) (q (q (q (q (w 0x28ba01ccb1b0f86 0xf62ec85d710ba 0x197c02b87b9171d 0x1bec281814d0cd6) (w 0x284208803d01ca 0xf60a180bf018a 0x224c04581a50f4d 0x1fdc3ee8419083a)) (q (w 0x25642ef86270bae 0x12e2ec885d0142 0x9e408c81950c11 0x224c2bd80f11466) (w 0x177c3ee87f70c4e 0x15e2b285d90bae 0x189c4dc87d30101 0x177c42e85c30066))) (q (q (w 0x9e202cc0e50bb2 0x217431387d30356 0x39452e85d90bbe 0xa643df406d8142) (w 0x52038c0090f2e 0xf9c08a88e10df6 0x1ebc3d98069014e 0xf2034c0090ece)) (q (w 0x1a40c687730f6e 0x1f5406280bf0176 0x154000800d0822 0x11a02ac001001a) (w 0x10442b28795067a 0x15400080711172 0x1bec00f812a80d3 0x39c05f80c501ca)))) (q (q (q (w 0x12c00784bd12be 0x15941cb82b10286 0x1e2c07480a109de 0x1e843cd87610f3a) (w 0x24000805500d2 0x7e053855c801f 0xfc455681a906c1 0x54c0c5803b07ba)) (q (w 0x1cc230867b05d2 0x3a41dd846e8077 0x12e21a8001001a 0x1d7401d802f0f19) (w 0x4004878f0f22 0x400680e90096 0x9b4450403b886a 0x169c05380610097))) (q (q (w 0x10d400080e90082 0x172403140558076 0xcc35b81cd0bb2 0x1e942618a1301da) (w 0x1ebc3c083bb005e 0x2002019c0090ece 0x187c30882731176 0x11842e5806c80c7)) (q (w 0x2ec015806280d3 0x1e405380330286 0xce02a803b0142 0xeec01780690f55) (w 0x1dcc03c80630f0e 0x50c06280bb0f6e 0x1e5405380090f66 0x3e00780010066)))))) (q (q (q (q (q (w 0x1e02019c0510dd9 0x343cb403b8202 0x156067801880a3 0x12cc51c89670d55) (w 0x1d741f4800480c7 0x1600080510f22 0x143c585ab167d 0x43bd800f00f6)) (q (w 0x447f8050800b 0x29c2ad4005800a 0x3c036c07b00d3 0x9cc34b80de80f3) (w 0xf203ec6210bb2 0x3a43da87bb0eee 0x3c03c85a50012 0x6c035403d800a))) (q (q (w 0x5411685bb0a8e 0x96c01b80bb017e 0x9c09482b307ca 0x1ebc3cd84111296) (w 0x6e05380090ece 0x1f6c3fb8b1d1329 0x80404186110322 0x8c40f481f50182)) (q (w 0x104434680bb045a 0x15ec0ca8066806f 0x18a43ee86c304f2 0x1964328865700c6) (w 0xac42b2839f0072 0xe6208802704be 0x20c04b8029002d 0x30403583910042)))) (q (q (q (w 0x8c42a3854d03ea 0x24c01c80bb045a 0xf441f2825b006e 0x10444a588d5004e) (w 0x1594053807b0a16 0x16ac01e801b0562 0x860028079001e 0x5447682f5112d)) (q (w 0x16c28185bb0c76 0x106420e805701ca 0x238c02c40278aca 0x784131825f002a) (w 0xadc44b4027804e 0x16ec00a81e111da 0x31401380a51456 0x1e740a180bb017e))) (q (q (w 0x142c00d80210ec2 0x1400780790b56 0x24a401e8565014e 0x1e42d5807b0002) (w 0x42a000c0a7001e 0x1628885130666 0x3e00081f700c1 0x404780b103cd)) (q (w 0x11409080488037 0x406481f70196 0x8c037801b0032 0x40fb81ef04a2) (w 0x149c00b401b813e 0x860208050802f 0x79a013c00103c9 0x40fd40298002))))) (q (q (q (q (w 0xe600080b0806f 0x2ca01ec00103fd 0x40f740458002 0x15e000813c8093) (w 0x83a02cc0010385 0x4108405b8002 0x18e000814480c3 0x45a033c0010429)) (q (w 0x410e406b8002 0x206000821e80f3 0x932045c0010435 0x412a408d8002) (w 0x8e0008022811f 0xb2026c0010099 0x405c402d8002 0x266000809c812f))) (q (q (w 0x3aa037c00100dd 0x4084409d8002 0x29600080ee8143 0x352054c001020d) (w 0x16ac00740018002 0x2c61dc802e801f 0xbe00d83bd005d 0x13bc339809100a5)) (q (w 0x30400540538fee 0x1e1c3c4806500d6 0x29c01180490036 0x297c527409180de) (w 0x90402c80d3009a 0x1efc3d1801d0106 0x27c00580c100d6 0xc024801b0162)))) (q (q (q (w 0x24403780a70046 0x44a048c0910042 0xfa453186e501a6 0x6c058877d003a) (w 0x29c03289530006 0x1df2059c57700de 0x2cc3bd800f129a 0x2ce048801b0f0e)) (q (w 0xc401280170151 0x90402c80cd016e 0x304034801d0106 0x12400d80650016) (w 0x27403780230006 0x16b40344017814e 0x2442bb8017013e 0x7601780178162))) (q (q (w 0x7400789890f29 0x24c04880b3002e 0x16b2007c0a7013a 0x1a400580c100d6) (w 0x14dc4e54017813e 0x7640f87dd12da 0x1bc0118049002d 0x5e007850b014e)) (q (w 0x1e411588070219 0x8c024801b0182 0x96053809d00de 0x1aa00bc0b1002d) (w 0x12012c06f004a 0x98c12f80350992 0x122c349841d0832 0x52422f84ef0d9a))))))))) (q (q (q (q (q (q (w 0x24dc158802b072e 0x943c4809f0016 0x1e0c3ac87810ef6 0x8c00180490036) (w 0x3c053809d00de 0x5c0104005802e 0x744e34025800a 0xec02e401d89de)) (q (w 0x52449b845f003a 0x14012809f0016 0xc024801b002e 0x274049806f0046) (w 0x62001c00f014e 0xa2002c039008a 0x22a005c045012e 0x2c00c8039019a))) (q (q (w 0x3e02480a70002 0x640228097006d 0x1f844074017811a 0x47402c401b899a) (w 0x18c04c8077003b 0x27e4081402380ae 0x21bc07f86750cc2 0x190c324881f066e)) (q (w 0x9605184e7125e 0x27cc3d687770f6a 0xc2858009168e 0x90444a8b848053) (w 0x1c7c2a78059011e 0x1bac1ac80d30046 0x24b4531888f0812 0x119c3bf80a30092)))) (q (q (q (w 0x159414080a70012 0x6440ea402b8006 0x1fdc08e827501e2 0x16400a860f0c52) (w 0x29a419f86b70d56 0x6c023889301a6 0x13c04d87590dca 0x29c2b2892d082e)) (q (w 0x6e1358892802b 0x56140802b002a 0x29c4b1855b0052 0x12014c07b0a16) (w 0x16c017c22f0192 0xc6024800b00ee 0xdfc01888f90ef5 0x1ac435a882d1046))) (q (q (w 0x1443c683e91126 0xa600180a70052 0xc3c489f3023d 0xac03980ae8063) (w 0xa040048031002a 0x5605387eb0006 0x1743c68a790f29 0xa42d6801500a2)) (q (w 0xfbc00d40158006 0x29c03d89630efa 0x6e001878b0f32 0xf641f5810b05b9) (w 0x21414982af04be 0x12f43f5877d02ae 0x6c3d085ad0986 0x1d843ce879b01d2))))) (q (q (q (q (w 0x2400a87990f16 0x3200ac003014e 0x139a00dc015001e 0x1d4c2888307051e) (w 0x199440f87f70d32 0x7340e886610cbe 0xcf41f18ab10882 0x1dfc3d287ab09de)) (q (w 0x29c07a85770012 0x25435e40298006 0x9c3f480930246 0x165c0718563005a) (w 0x1e1c1498024804f 0x72012c7730f66 0x171437280a101a6 0x9419e804f015a))) (q (q (w 0x15dc05380f50052 0x1e0200ec009001a 0x9419e801d0b8a 0x29c07a85770012) (w 0x6e00a801b0052 0x48406e80970021 0x8ac05d840f0bae 0x69c060807900a6)) (q (w 0x1fa008c04900d6 0x9c00c80870866 0x131c00880630046 0x4fc00081570982) (w 0x3c3be80a30092 0x1e743cd80f50f42 0x6c05387990ec2 0x242338015001a)))) (q (q (q (w 0x38402c40018006 0x6c000825b04ca 0x5a000c015001a 0x29c06080c900d6) (w 0x32402f8006801b 0x3e40558067000a 0x12423087f5115a 0x10443d687770f6a)) (q (w 0xc03d80a70012 0x1600080a701ea 0x17bc2e8803f01f5 0xcdc0d9865905ae) (w 0x2b541cf8013067e 0x22b406886f31036 0x8bc12d811d0176 0x3405089c30456))) (q (q (w 0x1ecc3df84610092 0x143b987b70f56 0xe5405380090822 0x1e1a002c0030002) (w 0x84002834901ea 0x160538001072a 0x16002894d0001 0x47405d861d0099)) (q (w 0x284115822f067a 0x1c40538049001a 0x4002850b072a 0x26a003c001129a) (w 0xe540028021031a 0x7a006c0070002 0x1c0008395077a 0x142c00685770b5a)))))) (q (q (q (q (w 0x2da41174005800a 0x25544ee86e90292 0x143cc800110de 0x22a003c0030092) (w 0x1ba2006c049005e 0x187c0068b690c2a 0x243cd800b000e 0x1e0538049000a)) (q (w 0x29c052864700c1 0xd6c2b284d30dd2 0x4003877d0082 0x16ac0364001800a) (w 0x10d408240058002 0x3c3c340078002 0x31c03a888107de 0x1bcc00287950002))) (q (q (w 0x191c3c34011800a 0x984069805b06b2 0x31c05380750d46 0x1400887950002) (w 0xb8401e80428023 0x41dd85a704da 0x27c2009c003000a 0x6406786f30306)) (q (w 0x44005800d0102 0x1d41dd80090f66 0x29c02480010026 0x1e1a009c003000a) (w 0x4400280130202 0x28c3ee807c800b 0xc024877f1396 0x130c2b288ec8023)))) (q (q (q (w 0x2243724013800a 0x96c132805901a6 0x1400780110026 0x1e05380070aca) (w 0x96c476400f80a2 0xba44eb81490456 0x1594261805d09de 0x1e3400280a7001e)) (q (w 0x1e0018049000e 0x3e00388910009 0x10d4020804b01d1 0x29c00383950002) (w 0x68c37540118006 0x2400380050f4a 0x3c00840138006 0x1c00280130066))) (q (q (w 0x152002c0110012 0xeec005800d0102 0x1405380490002 0x40445040018006) (w 0xc0038001072a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  intro h12 h14 h16 h20 h27 h28 h30 h32 h36 h44 h52 h58 h59 h63 h64 h91 h96 h122 h123 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695858 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2377 u78 78),Z3517⟩,⟨Z405,(R u37 (R u1 Z1677 1) 37),Z2594,Z3789⟩,⟨Z759,(R u101 Z1937 101),Z2839,Z3990⟩,⟨(R u85 Z1062 85),Z2145,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4117⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1373 91),(R u63 Z2402 63),Z3615⟩,⟨(R u14 (R u12 Z471 12) 14),Z1757,(R u124 Z2678 124),Z3835⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1987 101),Z2894,Z4008⟩,⟨(R u85 Z1108 85),Z2198,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4137⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1475 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3680⟩,⟨(R u12 Z517 12),(R u36 Z1819 36),Z2753,Z3884⟩,⟨Z930,(R u36 Z2030 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4032 u20 20)⟩,⟨(R u85 Z1167 85),(R u37 Z2278 37),Z3328,(R u85 Z1167 85)⟩⟩,⟨⟨Z179,(R u32 Z1561 32),(R u57 Z2490 57),Z3759⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1894 101),Z2795,Z3967⟩,⟨Z1019,(R u57 Z2076 57),(R u124 (R Z3104 u122 122) 124),Z4085⟩,⟨Z1224,Z2341,Z3439,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1320,Z2382,Z3525⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨Z776,Z1957,(R Z2858 u127 127),Z3996⟩,⟨(R u85 Z1068 85),Z2158,Z3193,Z4122⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1384 91),Z2413,Z3619⟩,⟨(R u12 Z475 12),(R Z1762 u100 100),Z2686,Z3868⟩,⟨(R Z904 u20 20),(R u101 Z1998 101),Z2906,Z4014⟩,⟨(R u21 Z1130 21),Z2207,Z3304,Z4143⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1490 85),Z2472,Z3712⟩,⟨(R u91 Z550 91),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2767,(R Z3900 u20 20)⟩,⟨Z936,Z2047,(R u121 Z2942 121),Z4040⟩,⟨(R u85 Z1171 85),(R u101 Z2316 101),Z3337,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u91 Z1591 91),Z2541,Z3763⟩,⟨(R u14 Z619 14),(R u101 Z1901 101),Z2802,Z3972⟩,⟨Z1033,(R u121 Z2100 121),(R u57 Z3112 57),Z4090⟩,⟨Z1235,(R u14 Z2345 14),Z3456,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1336 u122 122),(R u63 Z2388 63),Z3563⟩,⟨Z455,(R u36 Z1724 36),Z2639,Z3825⟩,⟨Z830,(R u37 Z1962 37),(R (R Z2880 u52 52) u64 64),Z4000⟩,⟨Z1076,(R Z2168 u122 122),(R Z3205 u122 122),Z4127⟩⟩,⟨⟨(R u65 Z70 65),(R (R u91 Z1392 91) u123 123),Z2426,Z3654⟩,⟨Z495,(R u36 Z1773 36),(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨Z922,(R u36 Z2016 36),Z2910,(R Z4023 u20 20)⟩,⟨(R u21 Z1141 21),(R Z2221 u123 123),Z3318,Z4149⟩⟩,⟨⟨(R u65 Z129 65),Z1544,Z2480,Z3718⟩,⟨Z556,(R u37 Z1876 37),Z2776,Z3908⟩,⟨(R u91 Z970 91),Z2057,(R u124 Z3095 124),Z4044⟩,⟨(R u32 Z1197 32),Z2329,Z3390,(R u32 Z1197 32)⟩⟩,⟨⟨Z335,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3776⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R u37 Z1907 37),Z2812,Z3976⟩,⟨Z1039,Z2112,(R u121 Z3138 121),Z4094⟩,⟨(R u121 Z1268 121),(R u14 Z2349 14),Z3488,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1340 u122 122),(R u63 Z2394 63),Z3569⟩,⟨(R u12 Z463 12),Z1729,(R Z2645 u123 123),Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1974 37),(R (R Z2885 u52 52) u64 64),Z4004⟩,⟨(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),(R Z3210 u122 122),Z4133⟩⟩,⟨⟨(R u1 Z91 1),(R u124 (R u91 Z1429 91) 124),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R (R Z511 u76 76) u78 78),Z1808,(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨Z926,(R u36 Z2023 36),(R u57 Z2925 57),(R Z4027 u20 20)⟩,⟨(R u85 Z1156 85),(R u124 Z2255 124),Z3323,Z4155⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1552 u78 78) u96 96),Z2485,Z3724⟩,⟨(R u12 Z567 12),(R u101 Z1889 101),Z2791,Z3961⟩,⟨(R u91 Z982 91),Z2064,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4081⟩,⟨Z1215,Z2335,Z3433,Z1215⟩⟩,⟨⟨Z401,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R Z2589 u122 122),Z3783⟩,⟨(R Z748 u16 16),(R u101 Z1933 101),(R u63 Z2823 63),(R Z3982 u20 20)⟩,⟨(R u21 Z1049 21),(R (R Z2140 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),Z4100⟩,⟨Z1288,Z2366,Z3500,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1312 u28 28) u58 58),(R Z2378 u78 78),Z3519⟩,⟨(R u1 Z417 1),(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u52 52) u59 59),Z3791⟩,⟨Z764,(R u101 Z1938 101),Z2842,Z3991⟩,⟨(R u85 Z1064 85),Z2147,Z3186,Z4118⟩⟩,⟨⟨(R u65 Z62 65),(R u91 Z1375 91),Z2404,Z3616⟩,⟨(R u14 (R u12 Z472 12) 14),Z1758,Z2680,Z3854⟩,⟨Z883,(R u101 Z1995 101),Z2897,Z4009⟩,⟨(R u85 Z1109 85),Z2200,(R u63 (R Z3237 u59 59) 63),Z4139⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1481 85),Z2462,Z3707⟩,⟨(R u12 Z519 12),(R u36 Z1825 36),Z2764,Z3885⟩,⟨Z931,Z2031,(R u121 Z2939 121),Z4036⟩,⟨(R u85 Z1168 85),(R u37 Z2285 37),Z3331,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u63 (R u32 Z1562 32) 63),Z2511,Z3760⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1895 101),Z2796,Z3968⟩,⟨Z1020,(R u57 Z2080 57),Z3105,Z4086⟩,⟨Z1227,(R u14 Z2342 14),Z3447,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1325,Z2383,Z3543⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1704 65) 101),(R Z2620 u59 59),Z3817⟩,⟨Z812,Z1958,Z2859,Z3997⟩,⟨(R u85 Z1069 85),(R Z2164 u122 122),Z3194,Z4124⟩⟩,⟨⟨(R u65 Z67 65),(R (R u91 Z1389 91) u123 123),Z2415,Z3620⟩,⟨(R u14 Z476 14),Z1765,(R u124 Z2688 124),Z3873⟩,⟨(R Z906 u20 20),(R u101 Z1999 101),Z2907,(R Z4017 u20 20)⟩,⟨(R u21 Z1131 21),(R Z2217 u123 123),(R u124 Z3307 124),Z4144⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1493 85),Z2474,Z3713⟩,⟨Z551,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2768,Z3901⟩,⟨(R (R Z957 u20 20) u27 27),Z2051,(R u121 Z2943 121),Z4041⟩,⟨Z1182,(R u101 Z2320 101),Z3339,Z1182⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1596 91),(R (R Z2562 u52 52) u58 58),Z3764⟩,⟨(R Z644 u5 5),(R u101 (R Z1904 u69 69) 101),Z2803,Z3973⟩,⟨Z1036,(R u121 Z2102 121),(R u63 (R u57 Z3117 57) 63),Z4091⟩,⟨(R u57 Z1242 57),Z2346,Z3458,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1337 u122 122),Z2389,Z3564⟩,⟨Z459,(R u36 Z1726 36),(R Z2641 u123 123),Z3826⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1969 37),(R (R Z2881 u52 52) u64 64),Z4001⟩,⟨(R u21 Z1077 21),(R Z2169 u122 122),(R Z3206 u122 122),Z4128⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 Z1393 91) u123 123),(R Z2432 u127 127),Z3656⟩,⟨Z505,(R u36 Z1774 36),(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨Z923,(R u36 Z2017 36),Z2911,(R Z4024 u20 20)⟩,⟨(R u21 Z1142 21),(R Z2222 u123 123),Z3319,Z4150⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1547 u78 78) u96 96),Z2482,Z3719⟩,⟨(R u91 Z557 91),(R u37 Z1880 37),Z2777,Z3909⟩,⟨(R u91 Z971 91),(R Z2058 u100 100),(R u124 Z3096 124),Z4045⟩,⟨(R u32 Z1202 32),Z2330,Z3425,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z352 u69 69),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2579,Z3778⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u37 Z1911 37),Z2813,Z3977⟩,⟨Z1040,Z2117,(R u121 Z3150 121),Z4095⟩,⟨(R u121 Z1271 121),Z2356,Z3491,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1369 91),(R u63 Z2398 63),Z3570⟩,⟨(R u14 Z465 14),Z1732,Z2674,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),Z1983,Z2887,Z4005⟩,⟨(R u85 Z1104 85),(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4134⟩⟩,⟨⟨(R u1 Z92 1),(R u124 Z1435 124),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3665⟩,⟨Z512,Z1811,(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨Z927,Z2025,(R u57 Z2926 57),(R Z4028 u20 20)⟩,⟨(R u85 Z1157 85),(R u124 Z2261 124),Z3325,Z4158⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1553,Z2486,Z3752⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u101 Z1890 101),Z2792,Z3962⟩,⟨Z985,(R u57 Z2067 57),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4082⟩,⟨Z1218,(R u14 Z2336 14),Z3434,Z1218⟩⟩,⟨⟨Z402,Z1659,(R Z2591 u122 122),Z3784⟩,⟨(R Z749 u16 16),(R u101 Z1934 101),(R u63 Z2824 63),Z3983⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2141 u44 44) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4114⟩,⟨Z1296,Z2367,Z3501,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2379 u78 78),Z3521⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u52 52) u59 59),Z3792⟩,⟨Z772,(R u101 Z1939 101),Z2851,Z3992⟩,⟨(R u85 Z1065 85),Z2154,Z3187,Z4119⟩⟩,⟨⟨(R u65 Z63 65),(R u91 Z1378 91),Z2409,Z3617⟩,⟨(R u12 Z473 12),(R Z1760 u100 100),(R u124 Z2682 124),Z3861⟩,⟨Z901,(R u101 Z1996 101),Z2898,Z4010⟩,⟨(R u85 Z1111 85),Z2201,(R u124 Z3301 124),Z4141⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1482 85),Z2464,Z3708⟩,⟨(R u12 Z521 12),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2765,Z3886⟩,⟨Z932,Z2045,(R u121 Z2940 121),Z4037⟩,⟨(R u85 Z1169 85),(R u101 Z2304 101),Z3333,(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u63 (R u32 Z1563 32) 63),(R u121 Z2516 121),Z3761⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1896 101),Z2797,Z3970⟩,⟨Z1022,(R u121 Z2093 121),(R u63 (R u57 Z3106 57) 63),Z4088⟩,⟨(R Z1229 u96 96),Z2343,Z3452,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1326,(R u63 Z2385 63),Z3545⟩,⟨(R u65 Z447 65),Z1712,Z2630,Z3820⟩,⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R u37 Z1959 37),Z2862,Z3998⟩,⟨(R u85 Z1073 85),(R Z2166 u122 122),Z3198,Z4125⟩⟩,⟨⟨(R u65 Z68 65),(R (R u91 Z1390 91) u123 123),Z2417,Z3652⟩,⟨(R u14 Z478 14),(R u36 Z1770 36),(R u124 Z2691 124),Z3874⟩,⟨Z920,(R u101 Z2000 101),Z2908,(R Z4020 u20 20)⟩,⟨(R u21 Z1133 21),(R Z2219 u123 123),(R (R Z3314 u96 96) u127 127),Z4146⟩⟩,⟨⟨(R u65 Z127 65),Z1496,Z2477,Z3715⟩,⟨(R u91 Z554 91),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2770,Z3905⟩,⟨(R (R Z960 u20 20) u27 27),Z2052,(R u121 Z2944 121),Z4042⟩,⟨(R u32 Z1191 32),(R u101 Z2322 101),Z3341,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1603 u96 96) u127 127),(R (R Z2563 u52 52) u58 58),Z3773⟩,⟨(R (R Z665 u69 69) u78 78),Z1905,Z2806,Z3974⟩,⟨Z1037,(R u121 Z2106 121),(R u63 (R u57 Z3118 57) 63),Z4092⟩,⟨(R u57 Z1245 57),(R u14 Z2347 14),Z3460,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1338 u122 122),(R u63 Z2390 63),Z3566⟩,⟨(R u14 (R u12 Z460 12) 14),(R u36 Z1727 36),(R Z2642 u123 123),Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1970 37),(R Z2883 u64 64),Z4002⟩,⟨(R u21 Z1080 21),Z2170,(R Z3207 u122 122),Z4129⟩⟩,⟨⟨Z88,(R u91 Z1422 91),Z2435,Z3658⟩,⟨(R (R Z506 u76 76) u78 78),(R u36 Z1775 36),(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨Z924,Z2019,(R u57 Z2923 57),(R Z4025 u20 20)⟩,⟨(R u21 Z1144 21),Z2250,Z3321,Z4152⟩⟩,⟨⟨Z139,(R (R Z1549 u78 78) u96 96),Z2483,Z3721⟩,⟨(R u91 Z558 91),(R u37 Z1885 37),Z2778,Z3913⟩,⟨Z972,(R Z2060 u100 100),(R u124 Z3097 124),Z4046⟩,⟨(R Z1205 u20 20),Z2332,Z3427,(R Z1205 u20 20)⟩⟩,⟨⟨Z363,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2583,Z3780⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R u37 Z1913 37),(R u63 Z2814 63),Z3979⟩,⟨Z1041,Z2135,(R Z3155 u127 127),Z4096⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2358,Z3495,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u91 Z1370 91),(R u63 Z2399 63),Z3613⟩,⟨Z469,Z1755,(R u124 Z2675 124),Z3831⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1985 101),Z2888,Z4006⟩,⟨(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4135⟩⟩,⟨⟨(R u1 Z99 1),Z1447,(R (R Z2459 u16 16) u64 64),Z3668⟩,⟨(R u12 Z513 12),(R Z1813 u100 100),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨Z928,(R u36 Z2028 36),(R u57 Z2927 57),(R Z4029 u20 20)⟩,⟨(R u85 Z1159 85),(R (R Z2271 u76 76) u100 100),Z3326,Z4159⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1556 32),Z2487,Z3756⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u101 Z1891 101),Z2793,(R Z3963 u20 20)⟩,⟨Z1016,(R u57 Z2070 57),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4083⟩,⟨Z1220,(R u14 Z2339 14),Z3436,Z1220⟩⟩,⟨⟨Z403,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3786⟩,⟨Z751,(R u101 Z1935 101),Z2829,Z3984⟩,⟨(R u85 Z1060 85),(R Z2142 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4115⟩,⟨(R (R Z1309 u28 28) u30 30),Z2369,Z3505,(R (R Z1309 u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1319,(R Z2381 u78 78),Z3524⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3810⟩,⟨Z775,(R u101 Z1941 101),(R Z2856 u127 127),Z3995⟩,⟨(R u85 Z1066 85),Z2156,Z3188,Z4120⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1381 91),Z2412,Z3618⟩,⟨(R u12 Z474 12),(R Z1761 u100 100),(R u124 Z2684 124),Z3866⟩,⟨Z903,(R u101 Z1997 101),Z2900,Z4013⟩,⟨Z1129,Z2205,(R u124 Z3302 124),Z4142⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1488 85),Z2470,Z3710⟩,⟨(R Z538 u27 27),(R (R u36 Z1840 36) u44 44),Z2766,Z3899⟩,⟨Z934,Z2046,(R u121 Z2941 121),Z4039⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3335,(R u85 Z1170 85)⟩⟩,⟨⟨Z247,(R u63 Z1573 63),Z2537,Z3762⟩,⟨Z618,(R u101 Z1898 101),Z2799,Z3971⟩,⟨Z1023,(R u121 Z2096 121),(R u57 Z3111 57),Z4089⟩,⟨(R Z1230 u96 96),(R u14 Z2344 14),Z3454,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1328,Z2387,Z3550⟩,⟨(R u65 Z450 65),(R u36 Z1723 36),Z2636,Z3823⟩,⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R u37 Z1961 37),Z2863,Z3999⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2167 u122 122),Z3200,Z4126⟩⟩,⟨⟨(R u65 Z69 65),(R (R u91 Z1391 91) u123 123),Z2421,Z3653⟩,⟨Z479,(R u36 Z1771 36),(R Z2696 u100 100),Z3875⟩,⟨Z921,Z2011,Z2909,(R Z4021 u20 20)⟩,⟨(R u21 Z1140 21),(R Z2220 u123 123),Z3317,Z4148⟩⟩,⟨⟨(R u65 Z128 65),Z1533,Z2479,Z3716⟩,⟨(R u91 Z555 91),(R u37 Z1873 37),Z2771,Z3907⟩,⟨(R u91 Z967 91),Z2053,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4043⟩,⟨(R u32 Z1196 32),Z2325,Z3378,(R u32 Z1196 32)⟩⟩,⟨⟨Z331,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R (R Z2565 u52 52) u58 58),Z3775⟩,⟨(R u14 Z678 14),(R u37 Z1906 37),(R u63 Z2811 63),Z3975⟩,⟨Z1038,(R u121 Z2109 121),(R u121 Z3137 121),Z4093⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u14 Z2348 14),Z3467,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1339 u122 122),(R u63 Z2392 63),Z3568⟩,⟨(R u12 Z462 12),(R u36 Z1728 36),(R Z2644 u123 123),Z3828⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1971 37),(R (R Z2884 u52 52) u64 64),Z4003⟩,⟨(R u21 Z1083 21),Z2188,(R Z3209 u122 122),Z4131⟩⟩,⟨⟨(R u1 Z90 1),(R u124 (R u91 Z1424 91) 124),Z2437,Z3661⟩,⟨(R (R Z507 u76 76) u78 78),Z1782,(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨Z925,(R u36 Z2022 36),(R u57 Z2924 57),(R Z4026 u20 20)⟩,⟨Z1154,(R u124 Z2252 124),Z3322,Z4154⟩⟩,⟨⟨Z141,(R (R Z1550 u78 78) u96 96),Z2484,Z3722⟩,⟨(R Z560 u76 76),(R u37 (R Z1888 u5 5) 37),Z2790,Z3916⟩,⟨(R u91 Z980 91),(R Z2062 u100 100),(R u124 Z3098 124),Z4048⟩,⟨Z1214,(R u14 Z2333 14),Z3432,Z1214⟩⟩,⟨⟨Z400,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2588 u122 122),Z3782⟩,⟨(R Z747 u16 16),(R u101 Z1932 101),(R u63 Z2815 63),(R Z3981 u20 20)⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),Z3158,Z4099⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2361,Z3496,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1372 91),(R u63 Z2401 63),Z3614⟩,⟨(R u14 (R u12 Z470 12) 14),Z1756,Z2677,Z3832⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1986 101),Z2889,Z4007⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4136⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1461 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3670⟩,⟨(R u12 Z516 12),(R Z1814 u100 100),(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨Z929,(R u36 Z2029 36),(R u57 Z2928 57),(R Z4030 u20 20)⟩,⟨(R u85 Z1166 85),Z2276,Z3327,Z4163⟩⟩,⟨⟨Z173,(R u63 (R u32 Z1557 32) 63),Z2488,Z3758⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 Z1892 101),Z2794,Z3964⟩,⟨Z1017,(R u57 Z2074 57),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4084⟩,⟨Z1221,Z2340,Z3437,Z1221⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3787⟩,⟨Z753,(R u101 Z1936 101),Z2838,Z3989⟩,⟨(R u85 Z1061 85),(R (R Z2143 u44 44) u58 58),(R (R Z3183 u30 30) u58 58),Z4116⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2372,Z3506,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
